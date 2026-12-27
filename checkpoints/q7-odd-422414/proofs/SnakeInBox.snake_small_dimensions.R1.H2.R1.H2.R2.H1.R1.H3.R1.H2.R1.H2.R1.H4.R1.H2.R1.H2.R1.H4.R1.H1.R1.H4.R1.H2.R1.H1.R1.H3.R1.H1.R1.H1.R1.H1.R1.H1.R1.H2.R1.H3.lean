import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s1968179 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 96218677297294) (lf 66526963769429) (lf 3408207)) (node (lf 96216999387271) (lf 3825655833) (lf 1612345848116297766) (lf 3408255)) (node (lf 7969714099905612644488) (lf 499745) (lf 133605898215603) (lf 15704342558)) (node (lf 1466531) (lf 7315529805) (lf 3326211) (lf 126456320278586))) (node (node (lf 11208302727) (lf 133602945179827) (lf 1558296054712647706) (lf 3408225)) (node (lf 3422773267) (lf 1116994424628641944) (lf 8121032777) (lf 16241524850)) (node (lf 102814874558603) (lf 1745091) (lf 139104933028083) (lf 1335386)) (node (lf 100617059377319) (lf 1504246261309063238) (lf 3440927) (lf 15704342595))) (node (node (lf 900812294652502150) (lf 7852236853) (lf 139103053652125) (lf 3457387)) (node (lf 86321931657363) (lf 102816283967642) (lf 130307900334251) (lf 15369175064)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 1693419988130267224) (lf 12483674170)) (node (lf 12416524425) (lf 63228026200147) (lf 3277107) (lf 16912449614))) (node (node (lf 7453250302387237781643) (lf 11437260579666835947558) (lf 8634112179769926238370) (lf 3309941)) (node (lf 10268893319) (lf 139100905971869) (lf 1135037413930598572) (lf 133051376877596)) (node (lf 6509830175) (lf 8560262142083443769480) (lf 1711436585126035516) (lf 12214452278)) (node (lf 129204361715851) (lf 14295916693) (lf 3440961) (lf 15435874405)))) (node (node (node (lf 1597575) (lf 1466419) (lf 66526963769369) (lf 3162451)) (node (lf 114909770817679) (lf 8120639541) (lf 128108608643239) (lf 3539327)) (node (lf 7969822190145161560200) (lf 614467) (lf 133605831098546) (lf 1425443)) (node (lf 1384611) (lf 14832738507) (lf 3514795) (lf 138550948364346))) (node (node (lf 13355835527) (lf 102816619585683) (lf 53332555817045) (lf 3514795)) (node (lf 12013707411) (lf 33539064487963) (lf 128108608430249) (lf 10200793112)) (node (lf 102264984453258) (lf 1876173) (lf 139104664576181) (lf 1335397)) (node (lf 127005875314855) (lf 1712209) (lf 3178789) (lf 16643981379))) (node (node (lf 2885804043) (lf 16443154611) (lf 138553297830044) (lf 3244397)) (node (lf 954862087250813074) (lf 8389107771) (lf 129758144315562) (lf 136349643374616)) (node (lf 18144022454287) (lf 7047159881) (lf 136905641238745) (lf 1425498)) (node (lf 1400875) (lf 16309199059) (lf 3473719) (lf 15435874394))) (node (node (lf 112711552835723) (lf 101717107957927) (lf 827491) (lf 3424633)) (node (lf 819738705199775878) (lf 1135011022429913244) (lf 893009) (lf 1335326)) (node (lf 6509830169) (lf 58829979639883) (lf 139104127525053) (lf 126456051843126)) (node (lf 8633913990596238000266) (lf 16443482325) (lf 3178821) (lf 16643981413)))) (node (node (node (lf 1335443) (lf 32439284424723) (lf 16711885001) (lf 3359067)) (node (lf 936836693155233932) (lf 101717107875993) (lf 127558852821158) (lf 12214992950)) (node (lf 50029859676187) (lf 1663171) (lf 66528306159669) (lf 12482723875)) (node (lf 1482921) (lf 15906513101) (lf 3211543) (lf 1597530))) (node (node (lf 7305658333200028598407) (lf 6863008549520194945170) (lf 68725718605909) (lf 3342691)) (node (lf 14161207443) (lf 11584834534455804051482) (lf 1049465172316979368) (lf 100065759117336)) (node (lf 88521223397525) (lf 56630151028807) (lf 9298276040563618513076) (lf 15704809578)) (node (lf 127005875298439) (lf 5436465225) (lf 3326245) (lf 737358))) (node (node (lf 10403029131) (lf 12685058197) (lf 1585320401323098144) (lf 3408241)) (node (lf 17044108140551) (lf 8389107765) (lf 8389501035) (lf 11678220316)) (node (lf 10551816850933027127310) (lf 15638012103) (lf 136905574121656) (lf 15436464230)) (node (lf 102816082665643) (lf 5973385299) (lf 3391803) (lf 16912449626))) (node (node (lf 112711552966797) (lf 828762948696850582) (lf 1876195) (lf 3375485)) (node (lf 84628054252200188107210760) (lf 516151) (lf 64329148555347) (lf 548894)) (node (lf 10805772432) (lf 99740291233316286277107722) (lf 139104060407996) (lf 138550679928886)) (node (lf 15906218155) (lf 14564352151) (lf 3342661) (lf 136354877866086)))) (node (node (node (lf 4764852231) (lf 92487031301390908245950482) (lf 51133398278219) (lf 3539291)) (node (lf 1543675923) (lf 136901614182553) (lf 1908841) (lf 1179744)) (node (lf 32437673615371) (lf 696393) (lf 68727597867061) (lf 1597603)) (node (lf 1876149) (lf 15906480269) (lf 3490077) (lf 1597541))) (node (node (lf 110511187370119) (lf 4094074931) (lf 68725987057741) (lf 3506535)) (node (lf 7748434236364146507923) (lf 102816351084699) (lf 1630362445917470762) (lf 10201186328)) (node (lf 103914654638229) (lf 13490512007) (lf 2039929) (lf 16644333688)) (node (lf 8486322021408760414342) (lf 14027423944) (lf 3244331) (lf 15435874382))) (node (node (lf 13624270987) (lf 1499191) (lf 63229100089443) (lf 3539313)) (node (lf 10256632912558071889926) (lf 139100906021045) (lf 139104127639757) (lf 10469621788)) (node (lf 2214846493) (lf 14027399305) (lf 68727329235005) (lf 16912859260)) (node (lf 129205167038635) (lf 7852433429) (lf 3277117) (lf 15704342624))) (node (node (lf 43432789794827) (lf 100617260679318) (lf 1892455) (lf 3506557)) (node (lf 101715631349909) (lf 4228309023) (lf 1666395090623021106) (lf 786462)) (node (lf 417827) (lf 1679437) (lf 3195139) (lf 12482986042)) (node (lf 1062952877763674252) (lf 1728663) (lf 3375433) (lf 138554169589866))))) (node (node (node (node (lf 1138823) (lf 11745443982) (lf 53332287332377) (lf 3457359)) (node (lf 79174434898054) (lf 8120639543) (lf 1612345848116068390) (lf 3441023)) (node (lf 7969822190145161576596) (lf 1441185969646010400) (lf 134156727894226) (lf 16241279006)) (node (lf 1859747) (lf 5436448781) (lf 3350935) (lf 128655343566906))) (node (node (lf 13355786375) (lf 102816485367955) (lf 1558296054712582170) (lf 3440993)) (node (lf 5570256915) (lf 1116994424494424216) (lf 13282196222757368004680) (lf 16644178040)) (node (lf 85772310036618) (lf 1679561) (lf 136905641320661) (lf 786467)) (node (lf 96218610196615) (lf 1504246261309063182) (lf 3473695) (lf 15705071722))) (node (node (lf 1138699) (lf 12416622771) (lf 138553297895628) (lf 3506539)) (node (lf 99516339658901) (lf 1548349) (lf 129207851638955) (lf 126454038577176)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 1693419988130267192) (lf 1425475)) (node (lf 15637881001) (lf 63228026183699) (lf 3309875) (lf 786522))) (node (node (lf 86321394720907) (lf 11437260579666835947542) (lf 8929260084949279064226) (lf 3342709)) (node (lf 12282175639) (lf 139100905906333) (lf 1067481769849749676) (lf 136349911810076)) (node (lf 2214830105) (lf 1663051) (lf 139104664527069) (lf 12214550582)) (node (lf 129205167022219) (lf 14832836821) (lf 3506497) (lf 15705350250)))) (node (node (node (lf 1204363) (lf 32439284441139) (lf 12691900403601361141784) (lf 3342675)) (node (lf 720655664502898824) (lf 8120639513) (lf 128108608413863) (lf 10201727000)) (node (lf 1269787) (lf 680003) (lf 2007157) (lf 1425571)) (node (lf 1417379) (lf 15906480331) (lf 3547567) (lf 639043))) (node (node (lf 11208417415) (lf 133603213631667) (lf 53332555817037) (lf 3539297)) (node (lf 14161191059) (lf 33539064422427) (lf 136904835670185) (lf 10200834072)) (node (lf 1286173) (lf 1876181) (lf 134706483601589) (lf 15435874339)) (node (lf 100617059360903) (lf 53331750412365) (lf 3227941) (lf 16644595832))) (node (node (lf 5033287691) (lf 12685090997) (lf 53332555800657) (lf 3342701)) (node (lf 954862087519248530) (lf 68723570860085) (lf 1062978719843958954) (lf 138548666662936)) (node (lf 34636831121435) (lf 99135754527527676485877768) (lf 136905641238713) (lf 1425504)) (node (lf 58827831861259) (lf 16309182611) (lf 3506487) (lf 15704342618))) (node (node (lf 95118293082253) (lf 101717107957911) (lf 860261) (lf 3449251)) (node (lf 1253401) (lf 1135011022429847708) (lf 860241) (lf 1425438)) (node (lf 88521223381137) (lf 50033081278475) (lf 139104597410012) (lf 128655075131446)) (node (lf 8633913991695749628042) (lf 16443416725) (lf 3195205) (lf 16644874360)))) (node (node (node (lf 1597587) (lf 63225878470707) (lf 14564270233) (lf 3391835)) (node (lf 936836693155233928) (lf 136901614297257) (lf 1044962122311188646) (lf 12483428410)) (node (lf 50031738724379) (lf 1728707) (lf 68727329415253) (lf 12483584058)) (node (lf 1876137) (lf 14027432077) (lf 3490073) (lf 786499))) (node (node (lf 1122313) (lf 8929043885775664726162) (lf 68725718605901) (lf 3359079)) (node (lf 12013756563) (lf 11584834534455803985946) (lf 1117020815994978472) (lf 102264782405656)) (node (lf 86322065875085) (lf 56630151012359) (lf 9150688575524852891828) (lf 16241279011)) (node (lf 6715398561535624495238) (lf 6510223439) (lf 3162407) (lf 786510))) (node (node (lf 13624254603) (lf 16443220149) (lf 1585320401323032608) (lf 3457393)) (node (lf 30238650343447) (lf 8389107741) (lf 7315742797) (lf 100066027552796)) (node (lf 10551816850933027094542) (lf 13490512009) (lf 136905573990584) (lf 15704899690)) (node (lf 96218878664843) (lf 7852433491) (lf 3473723) (lf 827488))) (node (node (lf 918828891648401546) (lf 101167352135846) (lf 1908965) (lf 3391869)) (node (lf 84122774184073) (lf 516127) (lf 1666395641519816786) (lf 1597470)) (node (lf 1335331) (lf 129206375243915) (lf 3129406) (lf 12482797626)) (node (lf 12684992653) (lf 1777863) (lf 3162439) (lf 138553901154406)))) (node (node (node (lf 2617434119) (lf 92487031319405306755432466) (lf 51133398278171) (lf 3244381)) (node (lf 1812127763) (lf 833265998702641304) (lf 8121032807) (lf 1179749)) (node (lf 50029859659787) (lf 11953940565911115726914) (lf 112434528969722038816768052) (lf 639011)) (node (lf 1026919682631073954) (lf 8707854109071898132620) (lf 3522845) (lf 1876163))) (node (node (lf 92919001391241) (lf 7852171315) (lf 68725987057693) (lf 3309929)) (node (lf 1220629) (lf 103366643826858) (lf 1630362445917274154) (lf 10201284632)) (node (lf 121508719730837) (lf 15503777927) (lf 66528306077785) (lf 16912449571)) (node (lf 12416524455) (lf 14027423888) (lf 3309867) (lf 15704342606))) (node (node (lf 11476885643) (lf 31339772796951) (lf 106993846205060452603936802) (lf 3391859)) (node (lf 100615582834835) (lf 103916399599773) (lf 139104127639725) (lf 10469720092)) (node (lf 53328528793629) (lf 15638143177) (lf 1711436585663037532) (lf 102266795671606)) (node (lf 129204227498123) (lf 14564368595) (lf 3350935) (lf 16241279072))) (node (node (lf 43432789794823) (lf 1515577) (lf 57731273482311) (lf 3539325)) (node (lf 101715094446217) (lf 516157) (lf 134706483716307) (lf 827422)) (node (lf 811043) (lf 5436448843) (lf 3227907) (lf 12483035194)) (node (lf 96218744414351) (lf 1630359) (lf 3293515) (lf 136355683172466))))) (node (node (node (node (lf 1204359) (lf 11745411214) (lf 66526963769417) (lf 3490127)) (node (lf 79724190736521) (lf 66524279136281) (lf 1612345298024710182) (lf 3473791)) (node (lf 7969822186296669536392) (lf 1597507) (lf 134156727894194) (lf 16643981342)) (node (lf 434211) (lf 7315628109) (lf 3449251) (lf 133053390143546))) (node (node (lf 10134610055) (lf 133603213615283) (lf 1558295504352788506) (lf 3473761)) (node (lf 10134659219) (lf 1531963) (lf 136904835915977) (lf 16912613500)) (node (lf 102265051635858) (lf 1745097) (lf 136905641320629) (lf 1335392)) (node (lf 127005338443943) (lf 1504246261309030414) (lf 3490079) (lf 16241279043))) (node (node (lf 1006739467) (lf 12685058227) (lf 121510263619740) (lf 3539307)) (node (lf 117108525703317) (lf 4094124085) (lf 129758144512202) (lf 128653061865496)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 1693419988130136120) (lf 1597614)) (node (lf 15637749897) (lf 12470404363979179180050) (lf 3359031) (lf 827482))) (node (node (lf 95117487743115) (lf 11437260579666835849238) (lf 8929278099347788546210) (lf 3252619)) (node (lf 12282159251) (lf 851282596235411612) (lf 1135037413527748780) (lf 138548935098396)) (node (lf 53328528777241) (lf 50033081294923) (lf 139104664527037) (lf 12214599734)) (node (lf 6862972516324592599178) (lf 16443449557) (lf 3522881) (lf 16241279077)))) (node (node (node (lf 1335435) (lf 63225610018867) (lf 16711885013) (lf 3178841)) (node (lf 7674566190327676371080) (lf 101717107974297) (lf 127008828350631) (lf 1179678)) (node (lf 17044376608787) (lf 811075) (lf 68727597867123) (lf 12214255651)) (node (lf 1482915) (lf 13758980237) (lf 3383707) (lf 1597518))) (node (node (lf 13355901063) (lf 133602945163411) (lf 68725987057755) (lf 3162467)) (node (lf 10403111059) (lf 32439015923739) (lf 1117020816129425608) (lf 10939990040)) (node (lf 85837127663781805736280084) (lf 1026937276964864194) (lf 139104933028053) (lf 15436374118)) (node (lf 127005875364007) (lf 5436465229) (lf 3260709) (lf 16912449603))) (node (node (lf 2885902347) (lf 12416622741) (lf 53332555800609) (lf 3285391)) (node (lf 1237015) (lf 68723570860061) (lf 129207784521898) (lf 10469228572)) (node (lf 17044242358287) (lf 14027399367) (lf 136905641107641) (lf 1425509)) (node (lf 1342104577679573002) (lf 1089987672217763986) (lf 3522871) (lf 16241279066))) (node (node (lf 112710479126669) (lf 101717107859607) (lf 893029) (lf 3187075)) (node (lf 48932092846103) (lf 1135011022027194524) (lf 202317388120144) (lf 12214255646)) (node (lf 10805805208) (lf 58829174300683) (lf 139104597409980) (lf 133053121708086)) (node (lf 12684992683) (lf 9003002018649834406036) (lf 3227973) (lf 16912449637)))) (node (node (node (lf 873787397950750854) (lf 63225610002451) (lf 16711884953) (lf 3473755)) (node (lf 936836693155217544) (lf 136901614297241) (lf 127558852591782) (lf 1179726)) (node (lf 32437673615379) (lf 1859779) (lf 68727329415221) (lf 1597475)) (node (lf 1482925) (lf 15906611405) (lf 3375389) (lf 1597536))) (node (node (lf 84122371432583) (lf 8929061900174174208146) (lf 68725718605853) (lf 3424615)) (node (lf 14161240211) (lf 11584834533905444192282) (lf 1925227) (lf 10201096216)) (node (lf 103914386186381) (lf 12027736542807803314182) (lf 9298262528114529304756) (lf 16241680498)) (node (lf 8486322024707362447522) (lf 6510223437) (lf 3309863) (lf 827470))) (node (node (lf 10403045515) (lf 16443154581) (lf 1585320401054597152) (lf 3482023)) (node (lf 30238650327059) (lf 11658900734477227950108) (lf 8389501005) (lf 102265050841116)) (node (lf 10551816850382935736334) (lf 14564335817) (lf 136904768684216) (lf 16241770610)) (node (lf 129204361732267) (lf 6241853525) (lf 3506491) (lf 1876064))) (node (node (lf 918828892453707914) (lf 101167352135830) (lf 1941733) (lf 3416479)) (node (lf 101715094462613) (lf 4228341815) (lf 1666395641519816754) (lf 639006)) (node (lf 319523) (lf 112163810721930) (lf 3162371) (lf 13087752250)) (node (lf 15906349229) (lf 1777815) (lf 3211591) (lf 133056611369066)))) (node (node (node (lf 4764917767) (lf 102816619602099) (lf 51133398212635) (lf 3318163)) (node (lf 3422740499) (lf 1116994424628740264) (lf 7047274569) (lf 15436218470)) (node (lf 50031738740763) (lf 1646787) (lf 112434676543674628493180980) (lf 1335374)) (node (lf 1368103) (lf 44535523139655) (lf 3359007) (lf 15435874371))) (node (node (lf 110511187435657) (lf 4094107701) (lf 105181121517887267174711324) (lf 3359083)) (node (lf 29139004497941) (lf 103366643826842) (lf 1630361895557480490) (lf 10201333784)) (node (lf 6936696433977169445004) (lf 1035937878814244998) (lf 66528305946681) (lf 16912769148)) (node (lf 11342766217) (lf 14027391120) (lf 3326251) (lf 16241279054))) (node (node (lf 13624369291) (lf 31339772698647) (lf 106994141352965631956762658) (lf 3424627)) (node (lf 10268893331) (lf 139100906021037) (lf 130307900154029) (lf 10469769244)) (node (lf 2214846489) (lf 14564270217) (lf 1711436585663037500) (lf 12214362166)) (node (lf 102816082649227) (lf 14832804051) (lf 3375425) (lf 16643981408))) (node (node (lf 1216014781350232070) (lf 3825655861) (lf 57731273482279) (lf 3359103)) (node (lf 119309428007061) (lf 499769) (lf 134706483716275) (lf 1875998)) (node (lf 1368227) (lf 6241755211) (lf 3285391) (lf 12483076154)) (node (lf 96218677297294) (lf 118761350283414) (lf 3342667) (lf 138554706460786))))) (node (node (node (node (lf 1335431) (lf 96218677297294) (lf 53332287234073) (lf 3539279)) (node (lf 88520417992841) (lf 3825639449) (lf 128108608643271) (lf 3506559)) (node (lf 7969822190145161576584) (lf 581699) (lf 134156727763122) (lf 16912449566)) (node (lf 160535408967714) (lf 14027432139) (lf 3482023) (lf 136351925076026))) (node (node (lf 11208351879) (lf 133602810945683) (lf 1810525) (lf 3490145)) (node (lf 10403094675) (lf 33539064487979) (lf 136904835915945) (lf 85772107743256)) (node (lf 102265051635850) (lf 1745101) (lf 139104664576213) (lf 1876003)) (node (lf 100616656707719) (lf 1504245711217672206) (lf 3522847) (lf 16241942642))) (node (node (lf 1812062219) (lf 12148170901) (lf 138553297895580) (lf 3178861)) (node (lf 117110136316053) (lf 4094124061) (lf 129758144512170) (lf 133051108442136)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 1693419987324829752) (lf 1425486)) (node (lf 1044936279962468488) (lf 12470512450370236071954) (lf 3424567) (lf 1876058))) (node (node (lf 95118293049483) (lf 11437260579116744491030) (lf 1876069) (lf 3375481)) (node (lf 12282159239) (lf 1135011022429913260) (lf 893033) (lf 286750)) (node (lf 6509830173) (lf 58829174317131) (lf 139104664395965) (lf 12214640694)) (node (lf 8633859947400709554314) (lf 14564368533) (lf 3547567) (lf 16242221170)))) (node (node (node (lf 1597579) (lf 63225878454323) (lf 14564368537) (lf 3211609)) (node (lf 936828446616682632) (lf 136901614297269) (lf 127558852821190) (lf 1425552)) (node (lf 32437673631771) (lf 1630403) (lf 66528306159701) (lf 12215148598)) (node (lf 1417385) (lf 14832771277) (lf 3244303) (lf 737347))) (node (node (lf 13356032135) (lf 133603213598867) (lf 53332555816989) (lf 3309923)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 1117020816129425576) (lf 11678187544)) (node (lf 85837127663781805736280076) (lf 1630279) (lf 139104933028021) (lf 15704342563)) (node (lf 127005338427527) (lf 53331750412361) (lf 3309861) (lf 16913031292))) (node (node (lf 5033385995) (lf 16443187381) (lf 1585320401323098192) (lf 3375473)) (node (lf 17044108140563) (lf 4094074909) (lf 1941613) (lf 10940022812)) (node (lf 10551816850933027127318) (lf 14564270279) (lf 136905574121688) (lf 1876142)) (node (lf 1342130965958639626) (lf 1744981) (lf 3359035) (lf 16643981402))) (node (node (lf 112711552868493) (lf 100617327796375) (lf 958565) (lf 3219847)) (node (lf 31337759285257) (lf 516155) (lf 1990771) (lf 12482723870)) (node (lf 10805805200) (lf 99740291179273090748661770) (lf 139104597278908) (lf 136351656640566)) (node (lf 11611234445) (lf 1777875) (lf 3293509) (lf 16913309820)))) (node (node (node (lf 1543626759) (lf 63225878437907) (lf 1117012018828214424) (lf 3490139)) (node (lf 1204243) (lf 136901614280857) (lf 127008761233574) (lf 1179738)) (node (lf 50029859659795) (lf 630857) (lf 68727597867093) (lf 1335363)) (node (lf 1876141) (lf 14832738445) (lf 3391773) (lf 1876035))) (node (node (lf 92919001325703) (lf 1482805) (lf 68725987057749) (lf 3457383)) (node (lf 14161436819) (lf 103916399648939) (lf 1630362445917470794) (lf 13087473688)) (node (lf 121508719730843) (lf 15503794375) (lf 9298276040562678857908) (lf 16643981347)) (node (lf 8486285992611741450374) (lf 6510223433) (lf 3162411) (lf 1876046))) (node (node (lf 11476787339) (lf 9002857885867424759956) (lf 1859683) (lf 3506545)) (node (lf 30238650327047) (lf 103916399665309) (lf 13429788191944845590604) (lf 13087506460)) (node (lf 1318945) (lf 15638077641) (lf 2072701) (lf 16644423800)) (node (lf 102815948431499) (lf 7852466261) (lf 3522875) (lf 15435874400))) (node (node (lf 1171471) (lf 101167352037526) (lf 2007269) (lf 3473789)) (node (lf 101715631349911) (lf 4228341791) (lf 1666395641519685682) (lf 737310)) (node (lf 352291) (lf 128656485138570) (lf 3187075) (lf 12482887738)) (node (lf 15906218125) (lf 1728711) (lf 3342663) (lf 136355146301546)))) (node (node (node (lf 9597689991) (lf 100617462112403) (lf 1558296054712647754) (lf 3375457)) (node (lf 5570224147) (lf 1116994424628740248) (lf 66527500755017) (lf 15704653930)) (node (lf 102814874558611) (lf 1679555) (lf 112434676557187076642734132) (lf 737315)) (node (lf 1324114368157466630) (lf 44535523139599) (lf 3408159) (lf 15436636262))) (node (node (lf 900812294115631238) (lf 7852204085) (lf 139103053717661) (lf 3391851)) (node (lf 46731190542357) (lf 103366643761306) (lf 130307900334283) (lf 10201374744)) (node (lf 8117288054694580748428) (lf 1646665) (lf 66527500640313) (lf 12215238710)) (node (lf 15637749927) (lf 1728595) (lf 3162419) (lf 16643981390))) (node (node (lf 13624500363) (lf 93694038668630720082395158) (lf 133606435250403) (lf 3473779)) (node (lf 100615582834823) (lf 139100906021021) (lf 139104127393965) (lf 128653330300956)) (node (lf 53328528793625) (lf 15638012041) (lf 1711436585662906428) (lf 13087719478)) (node (lf 129205167055019) (lf 16443416787) (lf 3408193) (lf 16912449632))) (node (node (lf 96216999387275) (lf 66524279136309) (lf 1612345848116297798) (lf 3383707)) (node (lf 6789122479188201341064) (lf 4094107681) (lf 134706483585203) (lf 15435874334)) (node (lf 1400995) (lf 7315497035) (lf 3293443) (lf 15369453626)) (node (lf 11745444006) (lf 1777753) (lf 3359055) (lf 138555109113976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xe82400c46d09ad 0xc3423f48038766 0xd541964805860e 0x18ce33f863286ab) (w 0x1774403c67f0b39 0x1f72405c14f1013 0x1b0a406c7d70936 0x204624d880f8812)) (q (w 0x204e179811d029d 0x179240ac0ad0579 0x102434545e58b16 0x1fc440787d6902f) (w 0x206608582bc901f 0x178440dc66b0cd1 0x205e40b86a2903b 0xcb240fc45f091d))) (q (q (w 0xbc439f48218826 0x19a433586229047 0x1514412c4550cd3 0x20a60b08454904f) (w 0x187a415c49b0a81 0x1a1c2b9482d900e 0x20c62d28589105f 0x19f42b9483382a6)) (q (w 0x199c41bc58d106b 0x20ee33f861e9073 0x20f630f867f0cf9 0x210622a883f8ae6) (w 0x15122e7c67f0b9d 0x161c31b48439072 0x211e0dd8274908b 0x150a415c8391055)))) (q (q (q (w 0x9ec13a48498cce 0x21360df84b29097 0x213e33e867f0c9d 0x20d2428c39b0659) (w 0x169a41ac58d05de 0x199432448538b16 0x135e18d84d70bda 0x9da42ac1df040d)) (q (w 0xaea42bc0df0356 0x58437f48598456 0x15cc2c5868890b7 0x1bac0ef86ee90bb) (w 0x2186066827490bf 0x218e242819d04f1 0x219617782f10eb5 0x584433c11d02a1))) (q (q (w 0x21ae0b0869890d3 0x52436c2ef0e81 0x16fa437c181045e 0xa0c13045bf8cda) (w 0x21ce127853690e3 0x132243ac0210081 0x206243bc20300b2 0x34c0a948198586)) (q (w 0x8c243cc2f902be 0x7c42b6487b8486 0x173c2ee487d83da 0xb2418182af10ff) (w 0x6b4248488182c2 0x221620a85549107 0x189a443c5210a0d 0x222e2f188898c52))))) (q (q (q (q (w 0x1954301488d88a6 0x18163148604911f 0x114a2c2c5850b8d 0x19d42ef45c7905a) (w 0xbd4377482d8ce6 0x47c090801485eb 0x224e33f86109123 0x16242ea48958c3e)) (q (w 0x226633a85d0912f 0x225c30b489b8b3e 0x1e443908014912f 0x227644986708e43) (w 0x1ebe39e87af0029 0x1c9639287950029 0x1c4e3ba87130029 0x16c418d85830be1))) (q (q (w 0x1a0e3418572913f 0x208242ec85d0b99 0x6b40ff4821881e 0x49c00581249143) (w 0x49e33f85c4824b 0x177240ec81d0a89 0x82415848a3824e 0x11d423b856a914b)) (q (w 0x22a62c285a0914f 0x1c3e3af870f0029 0x9e2455c1d30405 0x19d433948ad835a) (w 0x16262c485a4915f 0x66a2d2c4150aa5 0xa0c3ee48b1837e 0x15f42e048b38eca)))) (q (q (q (w 0xc6a2bec5ad0436 0x11dc2b645c18bd2 0x1cf40cd48b588ea 0xbe4375473d8fde) (w 0x61c2c185b08fdf 0x16c602a82068b07 0xaec0598269002a 0x1bb245bc1d1057e)) (q (w 0x14842a948b985e2 0x11dc29288b09177 0x22c60be85530aaa 0x11c445ec4770a09) (w 0xaf402d82ba917f 0x1d2c0ee87249183 0x23160ef81fe9187 0x1d92463c1df0991))) (q (q (w 0x148428248c985e2 0x233622f84c69197 0x187c2ffc67f0bfd 0x234633a8612919f) (w 0x168a469c5210a9d 0x6b424a48d5911e 0x23660d6820691af 0x236e16482c70dc9)) (q (w 0x1baa46ec1dd040d 0xc5424b48df85e6 0x16c415f48e1861e 0x1d1400a45b183ba) (w 0x1c7400a48e38e16 0x1164380471d8f1a 0x11643ec48e58e06 0x23a612380ca91cf)))))) (q (q (q (q (q (w 0x23ae36e81110f85 0x23b623884770a05 0x23be22082e30289 0x15420dbc17d036d) (w 0x9d2478c47308ee 0x194a479c0db0452 0x10d43e148f58b0e 0x132247bc6dd0fbe)) (q (w 0x139247cc1ed03ea 0x18f247dc4750722 0x64414f48fd8cfe 0x19ac32e429f8542) (w 0x197611482bc8543 0xaf247fc4d10ac1 0x80a480c2430496 0x21fc158490383a2))) (q (q (w 0x19b42ba49058606 0x61c00085a9120f 0x151620485449213 0x196a485c50d0e09) (w 0xf9c065465b8cea 0x242e485870687cf 0x15d62bb85750001 0x15de2c6863d0971)) (q (w 0x194231ec63d0975 0x163431e4651915e 0x243633888fe8c7b 0x1774487c2c30605) (w 0xa0c3644911857a 0x5f40da49138502 0x2456141873e836b 0x12da48bc4d10ab5)))) (q (q (q (w 0xa14354491989a2 0x162e2c585d69237 0x1efa2ebc50d0abd 0xa142a2491d8506) (w 0x60c23884628a8b 0x247e2e7867088c7 0x13322c3c5870b91 0x9822e4c05b00ba)) (q (w 0x164266492188fa 0x126c2a3492380ae 0x249e0e48206924b 0x80a494c02f0409) (w 0xb0c2b7492b83be 0xa0c3d5492d8a16 0x182433685a8925f 0x19543204931830e))) (q (q (w 0x174e25e85d31267 0x24d62b882530ad5 0x18da49bc1ed0405 0x84c15845878b0e) (w 0x18fe33a863e8c6f 0xaba1aec35d038d 0xfa42b849398b16 0x17a433686089277)) (q (w 0xd4c1a881c68c13 0x18d63358634927b 0xa8a335c3e30659 0x70c258493f831e) (w 0x12ea4a0c54f0aa6 0x6ec0db49439266 0x1ab400a494584ea 0x19c42b046ad8d6e))))) (q (q (q (q (w 0x241c2f4458d8b1a 0x2422483c31b0002 0x14da105c20b0422 0x52108c56704a6) (w 0x115c28241898312 0x25261158278928f 0x61a4a5c22b0581 0xb0c2b8489f913e)) (q (w 0x11862388460929b 0x111e22383270891 0x66a224c6290cad 0x9e412581d90376) (w 0x8ac15e82c104ea 0x253e1f485028caf 0x12ae25584110a9d 0x25462a781c30aa5))) (q (q (w 0x61a4a9c56f0eb1 0x39c00a457d8afa 0x8ac284495581ca 0x256610f827492af) (w 0x210a4adc6750b3d 0x20fc228495d8a1a 0x2586468868092bf 0x10b44b1c573083e)) (q (w 0x259e22f850292cb 0x22a613188a902a5 0x15ac12581f50335 0xc0a4b4c55312a2) (w 0x2074181496b85a6 0x25b64118572903b 0x25be25e82ad09f1 0x163620f858d0c21)))) (q (q (q (w 0xecc1d188cf089d 0x184e4ad861292e3 0x256e08e84231026 0x25ce1b481110845) (w 0x19044bac6550c29 0x19061b484bd083e 0x69400a81d30335 0x94c15d4977835e)) (q (w 0x43c0a749798492 0x20942a3497b85ee 0x102412c49b0812 0x25f604a8091003e) (w 0x11424bfc42d0845 0x176c2fe4981912a 0xdbe000836f0b02 0x189a2fec8df0ae5))) (q (q (w 0x16bc0c344498892 0x260e11585048b5f 0x261624e83b709d9 0x14da4c3c1610dd5) (w 0x148c259498989b6 0x9a42a984b29317 0x262c281850507b6 0x10924c6c1bf065a)) (q (w 0x13b408e865312ea 0x1d2c32b83b30e82 0x1c2c1df83f90dd6 0x66a4bac7490e9e) (w 0x140c28482491312 0x263419284a512ea 0x125c24c81bf0366 0x1d143a7870b091e))))))) (q (q (q (q (q (q (w 0xc0a4bac4cf08be 0xb0c48a88df02ae 0x1b4432b82bf027e 0x25fc08e81110e82) (w 0x19d433f85df0c22 0x10b42ad86730ce2 0xfac1f487570eb2 0xcb428585230a4e)) (q (w 0xfec37585030e96 0x1d244ba83f7066e 0x14c02e84cf0e8e 0x1334263836306e6) (w 0x117c3a2874f0e16 0x78c295823092eb 0x117c4ba85030a12 0x1aba4c4c00b0e16))) (q (q (w 0x33406983fd081e 0x8242e58262931b 0xf942c985070c52 0x102414283fd01e2) (w 0x263417c86af01d2 0x141a078c73f0dd6 0x1940cd45938412 0x141c260852b00c2)) (q (w 0x217413145cb8a12 0x24542e5820910bb 0x1c2c03b868f0076 0x20cc39f82f90e9e) (w 0xbe4019800b01e2 0x262419e86eb131a 0x1bac0b0873f0e8a 0x233c1d040338e96)))) (q (q (q (w 0x10bc36840f188aa 0x1a3c30f806308a2 0x171403b867f00c2 0x130410482631152) (w 0xf940af85030a0e 0xbe41fe874b07fe 0x142c2c945c581a6 0x1bac07485c48b27)) (q (w 0x1cfc35782850016 0x19fc2ca812c8b8b 0x53c15f859d0586 0x44421784c10462) (w 0xfac36885030a0e 0x1c2c05d80c5018e 0x1b422e5c73f05f2 0x55c0ad8109018a))) (q (q (w 0x2646418814e931f 0x5ac4c9c6d10222 0xbe44c785cb0212 0x82445445cb8e7e) (w 0x22c1f480770a0e 0x264c17c8063027e 0x9ec07a80f702c2 0x1cfc17c800b0b96)) (q (w 0x24922e5c68f0e96 0xcc2e5498f8cce 0x103c37583fd131a 0xcf43a485c50e7e) (w 0x11fa019c7451312 0x172e31c85c58936 0x25024c9c2f104c5 0x1d3c4cac523081a))))) (q (q (q (q (w 0x265c0198756932f 0xb043a040339312 0x266e1d984ec9333 0x167433f864f0936) (w 0x5840a7459d899e 0x26344ca87570b3a 0x1d3c375874b05f2 0x1baa4cec7470ea2)) (q (w 0x267439f499f82be 0x1d1419e80330216 0x259c4ca40339312 0x18c03049898a46) (w 0x10bc34780770da2 0x1674260895f02a2 0x1d044368503023a 0x1c2c1fe865707ca))) (q (q (w 0x1d2c3a486eb0e9e 0x78c4a546578e8e 0xff41ff8656932b 0x1d0408e814f019a) (w 0x2654436859d0dd6 0x195e3a387490e96 0x1abc071840f07f9 0xcf432b815f133b)) (q (w 0x1bac01987450ea2 0x1d3c4c487570e96 0x76c29384e48caf 0x1d3c22f89750a06) (w 0xebc22a4975864e 0x19fc18d861f1343 0x176c33e842b0be2 0x42c0857312be)))) (q (q (q (w 0x8ac06880cf10da 0xf9420785070d5e 0x1d0c06683fd07fe 0x1bac1e7874d0e12) (w 0xf3e3a587490e8e 0x11424d1c59d029d 0x1abc31389a58812 0x157c07186790c52)) (q (w 0x149c16183fd0eb2 0xaec217850b07ca 0x224411586d10a0e 0x1c2c1e789a310da) (w 0x1d2c3a486eb0e8a 0x26721e7c10b0e8e 0x195c02d83cf133e 0x1d2c4c48757067a))) (q (q (w 0x1d4402187450e9e 0x1152019c03312ea 0x19fc30f80438766 0x21b41e7c5730cfa) (w 0x1fbe3f785728caf 0x157433986750d02 0x1cfc11882bf0586 0x51436848918e16)) (q (w 0x156c2ae84350586 0x15cc33e867f0ce2 0x1d64448899510da 0x14ac29383eb07d2) (w 0x1d2428185090a16 0x17c029805d097e 0xce267800b0066 0xb0225fc74f1311)))))) (q (q (q (q (q (w 0x224643785090982 0x25d620780dd07f9 0x53c3a0810b1121 0x25d4357815f1026) (w 0x1d2c17c898d0b3a 0x1bac3a3833d0e92 0x1c2c3a28033002a 0x20c4409459d8ea2)) (q (w 0x25d631084509123 0x1d5a4c4c6810ae5 0x7922cec4bf0b3a 0x1424266886f03e2) (w 0x255419e83fc931b 0x1cfc116850707ca 0x544c6845f0b3a 0xdd438587450066))) (q (q (w 0xce19387450066 0x1d642cec2df0da1 0x254c4c6c42d085e 0x9ec40e4953885a) (w 0x69c46f827302c2 0x14ac16188f90336 0x130428382bb0a16 0x1d3c38589570456)) (q (w 0x19d44c4481d8dd6 0x156c4cfc673133b 0x149c3ac842d1347 0xa4413b49a78a16) (w 0x10b44af49a9834e 0x254e21389529357 0x195a4d6c9870e95 0x23c3474657903a)))) (q (q (q (w 0x8840cd81f70772 0xbc01489a904f2 0x10241fe86af0046 0x25544d6865707fe) (w 0xc9c3a2874f0e16 0x1d2c3a380330006 0x19cc33a86808caf 0x25561d98452903b)) (q (w 0x31c082495392a6 0x189c4a9823110f6 0x141c22b85cb0c52 0xcbc01189a70a06) (w 0x102435780e107fa 0xbe44d683cf07fe 0x1d243a586570e7e 0x14267870b0dd6))) (q (q (w 0xc6a011c7470066 0x40c35740c78be2 0x17c622b85c48b97 0x1d4425f80230ead) (w 0x12fe3a283748047 0xcc0018023064e 0x123c01784908047 0x149c272818f1316)) (q (w 0x8c193845f0a06 0x1aba011c74f0066 0x20b42b0403381c6 0x195e16481690606) (w 0x20b633e883b089d 0xb242b9881d0ac1 0x21ba41dc86d103b 0x2c0f2495383c6))))) (q (q (q (q (w 0x162c344498b8462 0x17f24d3c573056a 0x26a633986750d02 0x257a2e6c5e70b99) (w 0x19e42b049ad82d2 0x26be22886270c52 0x113a4d8c2cd0561 0x15ca4d9c4ed0892)) (q (w 0x26de32a89b58d0a 0x19cc33a868112d9 0x140c285855b1373 0x1a1c4b649bb8eb2) (w 0xffc22786270c52 0x1fba343c74f1282 0x13b432986550d0a 0xecc34387570936))) (q (q (w 0x1cfc4dd84fd0e8e 0x1a1e3ac842d0ea2 0x8ac3a0842d1075 0x13643ac84cf0d0e) (w 0x1d3c3a28023065a 0x142c4d4855a8d0f 0x133c21686870a0e 0x8c19684d90eb2)) (q (w 0x6da343c74f0e8a 0x9cc13a81910056 0x1d24343874a8fdf 0x20ee1d989b28d0f) (w 0xbc0d489531315 0x14dc253848f0922 0x142426682490336 0x1374343845f0a06)))) (q (q (q (w 0x8c196838b09b2 0x8e3a2874f0e16 0xcb2343c98708a5 0x8ac436496d8792) (w 0x213e42785729317 0xc6c316866d0bd1 0x114c0a584208bd3 0x1884308814b8ae6)) (q (w 0x19c433a867f0d02 0x18940a546118ce6 0x194c32a86850c2a 0x25043ab849b09da) (w 0x10b4308855b0a16 0xcb41d984d90eb2 0xfbc37587470e92 0x133c3a2874f0792))) (q (q (w 0x52e3a88023077e 0x14742f7861d0cc1 0x151c1da823f0636 0x199c4c284ed0a82) (w 0x1d2a308c49b0c9e 0x2c413a414b8296 0x18b60dd85548163 0x66a329c4a70922)) (q (w 0xf7c292832d09ba 0x117c32985530cab 0x1d1c24c883a8ce7 0x1242340c3f7091e) (w 0x15ba342c4a70352 0xcb41ed83dd12d2 0xc6a41dc4d90a42 0x1a144dc45ed8bda)))))))) (q (q (q (q (q (q (q (w 0x133c28586550ab6 0x1d64216814b08be 0x1d3c3a280231076 0x133c34046558e16) (w 0x1d64216814b08be 0x1d3c3a280231076 0x13744b646818e16 0x19cc28282430336)) (q (w 0x1a041ff86550ca6 0x1d14011814b08be 0x1d243a5870b0e9e 0x13b4328855a8cab) (w 0x123c42684968ca3 0x19cc1fb80228ce7 0x1d3c0a5845f0caa 0x52e4ce85d08047))) (q (q (w 0x94c15e45d18566 0x1a06290856a8cab 0x19fc30f816108a5 0x21362b9883b8cfa) (w 0x56c4af4969885a 0x250421386d107fe 0x1d6429086810882 0x1d241d988df12d2)) (q (w 0x8c3a586eb0e8e 0x25b63a78745065a 0x12c2046c0350119 0x142c2af499d837e) (w 0x149411085069353 0x26e608e84229367 0x140a2f7c5ef0635 0x92429b49bb88ae)))) (q (q (q (w 0x20a24dec5030a12 0x270641b89bf8c3e 0x1bac216883b0bf9 0x100426b45fd8766) (w 0x193c4df84ed080a 0x20ee24d874d0e86 0x20ea4dfc6690a81 0x1d441bc83b3106e)) (q (w 0x1d242fe88df096a 0x1d5c3a586eb0e8e 0x1d3c3a2832d12da 0x20b641685729077) (w 0x474088859d0e81 0x1826304831a8b3b 0x1a1a30bc6290c2d 0x15cc33e867f0c3e))) (q (q (w 0x19fe4c588228cfb 0x200c301c9b70c05 0x262e4cb883a92db 0xfb24cbc82b0ea1) (w 0x17c1ba43ed818a 0xac24dbc4c7098a 0x17143a8414b8296 0x245414580329387)) (q (w 0x24562b587588067 0x25a24e2c427085a 0x3341fe49698766 0x53c4e4c32f138f) (w 0x179c31c85a71386 0x114c313862b0c52 0x109c1f186d102b6 0x15b42b5843f0b3a))))) (q (q (q (q (w 0x169e1d989690eb2 0x189e2b9883d08a5 0x19fc2d34639885a 0x169e37587570a0e) (w 0x169c29385fd0eb1 0x1d1c3a489b708ae 0x20ec193898b0e96 0x10822d3c0230e8a)) (q (w 0x44c2fec57312c2 0xadc0f681e49077 0xc9c02f84be907b 0x8c22f84c5119a) (w 0x247c2af44bf8b4e 0x1d04164867f055e 0x1c2c253819b03b2 0x82428581c90e9e))) (q (q (w 0x8b40d9491f8492 0xbc1f980150ca6 0x10b448f848f0922 0x140c2b88759137a) (w 0x2334284805f107a 0x1d241c4874b0e16 0x1d3c3a284bf065a 0x169c011845f098a)) (q (w 0x9d40158272897f 0xb0402e83748b4f 0xc54231470b8992 0x20f60de887488c7) (w 0x118243ac0a911d1 0x60411a44618306 0x6ce0be81b2846b 0x14d2299c4770a65)))) (q (q (q (w 0x60c232453588ee 0x8ce0c0823288cb 0x7921e6c3130799 0x5fc0f441e582fe) (w 0x79e0bf81e683d3 0x6e21bac31106e9 0xc3c19e41b982fa 0x14c623b8530867b)) (q (w 0x21ca118c1810461 0x11dc29b487388ee 0x7ae0bf81ea8a6f 0xdda271c47509c5) (w 0x11cc25743778622 0x12b623984ac895f 0x12ca258c4730961 0x11d427244b388e6))) (q (q (w 0x138623a84e089cb 0x84243dc18110f5 0x5dc0e7421187d2 0x1476237851c839f) (w 0xdc219ac3070669 0x11ac25143718612 0x147e237851e8947 0x86a28dc46f0a35)) (q (w 0x5e410c421b82f2 0xf1618583c48433 0x7321e3c30b078d 0x5d40cf41cd82ee) (w 0x11760bd845c833f 0x23ba22dc17b08b5 0xbc443848e980e2 0x23be0bf897690e3)))))) (q (q (q (q (q (w 0x22021b7c30906dd 0xbe4454488185e6 0x22de0c588b69153 0x232bc2ef0cad) (w 0x1604000457f8afe 0x15e62bc80008b03 0x61a000c57b0001 0x16ac0c3457b8b52)) (q (w 0x61e2d681868b53 0xd2a18dc5eb0635 0x1a242b9434b8bf2 0x165e33a85968ae7) (w 0x166a2ccc6290b31 0x19b42f9459b8bce 0x16b633685b28b57 0x15e22d9c66d0b6d))) (q (q (w 0x19bc18d45798cde 0x633280008637 0x17b22d4c6650b51 0x19340c345b78cca) (w 0x179e30e85fa830f 0x17ba2bfc61d0afd 0x176c2de45eb8c3a 0x16062ed85808b7b)) (q (w 0x520bec17d0029 0x60c00a418d831a 0x5ce0b980148307 0x520bfc17f0029) (w 0x62c00a41818302 0x176e38b80148317 0x522f6c7290029 0x1cb400a45ef8dd2)))) (q (q (q (w 0x17e639a80148be7 0x522fdc6cf0029 0x1cc400a461d8e72 0x1e003819a802b) (w 0x66a006c00d0335 0x1c640cd40118022 0x1176186845c8337 0x117222dc30d08b5)) (q (w 0x11a422d445d88d2 0x18a618a846088b7 0x842232c47108c9 0xc540c1421188ee) (w 0x5ce38a81728307 0x17b2182c3050bb5 0x1e6c0cd45db8f32 0x17b637985ee8337))) (q (q (w 0x17e22f7c79f0be5 0x1b5c2fd45f38f4e 0x17ee3d5861c8bf3 0x21a200ac7a30029) (w 0x23444c4461d85ee 0x180646886008c9b 0x21ea332c1131361 0xa419e466d84d6)) (q (w 0x3400381808cdf 0x1a2641b898e8ceb 0x227a367c2c70605 0x7b4176449f893e) (w 0xaf40f681e68daf 0x20dc2ee41e78582 0x1c562bf85c28dd3 0x142238bc3dd129d))))) (q (q (q (q (w 0x54238cc50507be 0x24cc48c472991aa 0x7d4271472d936a 0x1d4a39ac56f0e63) (w 0x45c375472d8e5a 0x1e66449890c8e73 0x2274211479b8846 0x10d408985610f3f)) (q (w 0x213c2764869859a 0x243621a8972909f 0x25ca48fc3bf1375 0x14dc283494f8c9a) (w 0x141c439827492c3 0x4400388e292d3 0xefc2834977801a 0xa8a4c7c2091317))) (q (q (w 0x26c64a482750352 0x212a4a3c209128d 0xcec471484b8412 0x13441b4858c9377) (w 0x270e4c886ea8b1b 0xc0a374c6e90605 0x133c26249cb9012 0x273e16f856e939b)) (q (w 0x274626681f109c9 0x9ec019828b0b95 0x172e013817c8067 0x18ea430c20910c1) (w 0x135444f463b8bd6 0x275626884ec93a7 0x14b439ac7350ad5 0x19962c5866493af)))) (q (q (q (w 0x15bc26d824b12ed 0x14b44a885530ad6 0x10d421049d98e9e 0x143448a49db8222) (w 0x94c29949158a16 0x1cc24eec56b0ae2 0x109c4e2856f0046 0x1d143a7832d0a4e)) (q (w 0xecc3aa882d0e63 0xc6c2fa833493bf 0x200c1d184a10032 0x20bc40d86050a82) (w 0x10a44f0c3b30d06 0x11e41bc87430e9a 0x1d241b48757132e 0xcd418c83c693c7))) (q (q (w 0x28c2c085f70c16 0x107c2118019008e 0x187c2ff88931006 0xda44f1844f12e2) (w 0x277c1d987090e86 0x1d5c4cb84790e92 0x19cc1b989ba8633 0x12fc22f83cb098a)) (q (w 0x265c18c87530046 0x277c3aa87570e9e 0xe8a18cc7470e92 0x1a3c1b4809100ee) (w 0xe6426c83910ea6 0x1814444844f138a 0x142c1c8c3b3105e 0x1d243a389df0632))))))) (q (q (q (q (q (q (w 0x12fe3a789768633 0x1d62304c609078d 0x26342b843198632 0xda44b14971884e) (w 0xcd600c833492c7 0x26361d983a31006 0x1c243a685110b5d 0x26ec20c84f29377)) (q (w 0x18bc4c6836908b6 0x128418d85eb0bea 0x1d0c3a684ed0936 0xa841d984290856) (w 0x193c41786050d06 0xcc42149bb906e 0x27144ee891507d6 0x1d5c27789bb099e))) (q (q (w 0x24563a3874b084e 0x20b24efc889089d 0x1d2c48a882d8766 0x1d2c18c87590e8e) (w 0xcc18143198e92 0x27742b883eb0586 0xce2138757138a 0x179401984cf1375)) (q (w 0x11343ab84ef0ae6 0x642c085f68067 0xe8c4c683c3008e 0xecc20f84231006) (w 0x10fc220832c922b 0x1a1a4f2c57113c7 0x20bc44486878766 0x1b424f4c74713cf)))) (q (q (q (w 0x1d14088859d13ca 0xcc4f4459d8e9e 0x13b2019c7490e8e 0x12dc4c6880308f6) (w 0x20dc31f86050c9e 0x1d4c1b48989105e 0x11ee20284cf0046 0x179418182890b5d)) (q (w 0x11ec2b882c30ae6 0x113421387550e12 0x17ac18d85f50896 0x10043a1874d0856) (w 0xc6401989e9080a 0x1d243a387570e96 0xffc41640338eb2 0x26ec3a543198e96))) (q (q (w 0x27724c6c7470eae 0x263426789c507ca 0x2636213874b09de 0xe44308850b13c1) (w 0x1d643a1874d106e 0x133c011875306d2 0x2332011c7550eae 0x10743a982b30392)) (q (w 0x15cc4f0858b06d2 0x10a421587430e9a 0xda4078461188f2 0xb0c308899681e3) (w 0x27142b887410a16 0x1d54398802312e2 0x109c2158429131a 0x1d1c3ab874b0632))))) (q (q (q (q (w 0x1d2401983ff0eb2 0xce4b784248047 0xe8c1d085f50669 0x1846202844b0636) (w 0x116a398c1690605 0x8f427a85430936 0x17ac31785af0472 0x10042ad855f09aa)) (q (w 0xa8440d88af080a 0x14343418989105a 0x13561fb8672847b 0x10b428689170479) (w 0x184211ec989115e 0xa2427988430832 0x18bc2d7845b0a22 0x13b424d84a10bd6))) (q (q (w 0xa8441786050766 0x10ac4da88f50d06 0x20a437544a18852 0x1d5c11e80228c5f) (w 0x8e3a687430e12 0x1b44357816b0d1d 0x114c22a842f0812 0x1d3426b468f82ae)) (q (w 0x8f4250833f0e86 0x8c3a687430e12 0xecc41788890d1e 0x279c214842b0eae) (w 0x16041e18032847b 0x116425e8049039a 0x200c1d186110666 0x1814384823d06d2)))) (q (q (q (w 0x18fc34182a10c2e 0x16dc2dc80c71312 0xcfc3a1874d0856 0x20bc444868f0046) (w 0x279c21487570766 0xecc41788890c5e 0x8f619b848e8047 0xcd61d183350741)) (q (w 0x1d4a250c45f1379 0x184419b8369103e 0x13b424c849b0ea2 0x20bc4da860511ea) (w 0xc6c2fa844b08f6 0x10ac3a1874d080a 0x270a23dc4cf0852 0x13122fac41b013e))) (q (q (w 0xda43a9868f88be 0x1d343a8861106c6 0x1846214842b0e86 0x1d0c3a685f50c11) (w 0x11c39c85808beb 0xe8c19985f5084a 0x13b440083691006 0x181447a86110936)) (q (w 0x262441789b511a2 0x112c226842d0e12 0x10142db8649018e 0x10a421587430e9a) (w 0x1d5c011875508f6 0x2224317402393ce 0x8e01183b3105e 0x11e29383c90a05)))))) (q (q (q (q (q (w 0x12fa226c5290a09 0x186c21e447b85c2 0x12c1b8443d8b6e 0x135a1b8c3a50742) (w 0x17d627684d7870a 0xdf425b46118936 0x8c3a4461b870a 0xc0c44584508047)) (q (w 0x192628689168c5f 0x124239cc8750209 0x1fba3abc49706a2 0x26da3f7c53710e6) (w 0x20a622f868f0712 0xb0415f82450465 0x245e2e3814e9117 0x25be29482250a09))) (q (q (w 0xafa4c6c4fb0ad9 0x26344db49978242 0x26de4cf855e931b 0x145e28c851713a5) (w 0x157a4ddc5610abe 0x76427249c38a7a 0x1d2a4e2c4cd098a 0x8ac13940238046)) (q (w 0x42405280ca93bb 0x24b418140a5820e 0x198a4f2c84313c3 0x16e40e749e98b06) (w 0xecc31345a98b52 0x27b60b3845293d7 0x27be41788890766 0x6ca251c63b0945)))) (q (q (q (w 0x18ee248848f005e 0x9e413b82430469 0x1044206832c93e3 0x8f6252823c93e7) (w 0xd561f1838f06a9 0x12fa4fac3b31099 0x23e42b849f78496 0x136419649f989b6)) (q (w 0xffc1d989c093f7 0x27f616483029383 0x73428a820f09e9 0x1c243a685bd0b06) (w 0x10dc289855a8a2b 0x261425c8515018e 0x1cb4268836d06ce 0x193c22c87430e9a))) (q (q (w 0x1a0c15088370ce2 0x14563a989890c7e 0x15422dec94d0605 0x8ca4a6c52f051e) (w 0x27fe15d82bf0166 0x279a500c499091d 0x1d2c3a48759085a 0x27361b189cc9407)) (q (w 0x154a502c22904f1 0xefc1fe4a07851e 0xb5c10e82bc9413 0x283612985349417) (w 0x283e26d82e30ae1 0x11ee2b7895108f5 0xcb42ee84d90b79 0x12540b48337106e))))) (q (q (q (q (w 0x9ec14c81bb0d5e 0x14bc25f84a70aaa 0x27643688a0f08f6 0x1d3c3a28427085e) (w 0xecc01187490cfa 0x12fa2dec74b1406 0x12642aa894d0526 0x19f626784db09da)) (q (w 0x13d24ecc2930aa9 0xc0c2d782391242 0x9ec14c86af02d2 0x1cfc2f584990aaa) (w 0x133c33e898509da 0x19f638487430e9a 0x10742d981cf0565 0x2004401864706d6))) (q (q (w 0x12642fa84ed0662 0x1d34181827b0aaa 0xecc214842b0e86 0x17d601d81068b67) (w 0x1d0416189870b65 0xecc33e89710ae2 0x11ec285852f097e 0x10a421786d1141e)) (q (w 0x1d2c25a84270856 0x177450180230aae 0x20bc30288370c9e 0x226434182a10b0a) (w 0x1d443aa87491312 0x11ee3a589e70b7a 0x19422d9c157121d 0x1cb41d984d109e2)))) (q (q (q (w 0x1d24216896306d2 0x13c624c87530eaa 0x1d44247832f12d9 0x1d543ac84f10a2a) (w 0x1d4c1b4874508ca 0x13c63a5874908f6 0x12fe17082e3097d 0x109c21786d10ae2)) (q (w 0x20b41a089148a2b 0x200c27684cf0a2a 0x1d0c23c84a70766 0x1d2c1b480230e12) (w 0x20dc327849909e2 0x1d4c41786170c0a 0x16f63aa874908f6 0xcc0e583c30b01))) (q (q (w 0x10a44b880c70e82 0x1c243a1874d0856 0xce25b84cf097a 0x16ec375811d0399) (w 0x108c1e1804d0afe 0xccc198803312c6 0x1d4422c847f097a 0x18d4150863f0b7a)) (q (w 0x20bc34189890c2e 0xda43aa87090e86 0x1d2c3a4847b0ea6 0x1baa019c49909e2) (w 0x128a2cec4230b3a 0xecc40184ed0686 0x14e43a1874d099e 0x6ec249434388f2))))))))) (q (q (q (q (q (q (q (q (w 0xd0c401832f0a2a 0x124e214842b0aaa 0x1cfc14a87310d5d 0x9ec27a82a70426) (w 0x1d042a785550a16 0x12dc25e84cf12e2 0x18fc249875108b2 0x177432786050542)) (q (w 0x20dc41786831312 0xda43a284650eaa 0x1d2c3a4847b0ea6 0xa9e019802309e2) (w 0x1672249c4df0ae1 0x8f419683790686 0x193c30286170782 0x1d3c41b882f12c6))) (q (q (w 0xda43a284650eaa 0x1d2c3a4847b0ea6 0xcc2a7852d054e 0x26621a1c4f10046) (w 0x142c27a8209055a 0x12f408581c90a9e 0x185c150863f0846 0x116441786831312)) (q (w 0xcc15383430ea2 0x1d4c1b487550046 0x238a019c74908f6 0x12fc2b742a78452) (w 0xab6213842f0da2 0xce37589c10065 0x1d2a1a1c3f3091d 0x10b441640338066)))) (q (q (q (w 0x11ee2928a068783 0x128e11581d90575 0x15ba25fc3f104e9 0x17a422e44f183ea) (w 0x167611582bc8a2b 0x1d241ff83c10e95 0x16f61d989d48783 0x17a629282250a0d)) (q (w 0x257a1e0c3c10eb1 0x109c22086d102ca 0x105426c86af0d02 0x1d2c3a7874513e6) (w 0xcc1e0802307fe 0x129c156882c8c8f 0x8c29083ff0e96 0xe42156c0330782))) (q (q (w 0xc64213856f0b66 0x1d2c156855104f6 0xf04011852107fe 0xab641b85dd0066) (w 0x118418cc3ef0a05 0x1d3c3a289f3055a 0xcc1e080230a42 0x1d2a156c7490c8e)) (q (w 0xe4641b861f0d0e 0x22a1e0c2d10b05 0xb7c222446180d6 0x16ce29086810ada) (w 0x27da323c88d0605 0x109c340856f03ea 0x14844a885530722 0x8c01982ad1406))))) (q (q (q (q (w 0xce0f881e48047 0xab6192852d1281 0x13cc27c823b0a3d 0x14b64eb832c8723) (w 0x114233ec35b0ce5 0xc9422246698cd2 0x13ae27585468d0f 0x146e2f586610a35)) (q (w 0x227a335c3890cd5 0x204a357c3b5076e 0xf5c28d46d190a6 0x148c28147098482) (w 0x1c242ad472d8792 0x8bc16047098ac2 0x1d1611589688e83 0x153a3a5c2270a0d))) (q (q (w 0x824282474d894a 0x13b422484548e9f 0xd1e1a3847e8ea3 0xf320e5c1cb0979) (w 0x19f4247475387b6 0x1d664df84548cfb 0x238e25382990aa9 0x222440d84eb08a9)) (q (w 0x1d1a275c82f0d06 0x21bc15e40238046 0x243e06e81008e8f 0x154a48ac8970565) (w 0x14bc2b749218a5e 0x25c6069895a92d3 0x26ba4c3c6050c85 0x72425c49998876)))) (q (q (q (w 0x26fe0898420935f 0x1b4a4e0c45f0ce5 0x10b4217877105be 0x275e0ee82be93ab) (w 0x1dba4f3c1610dd9 0x10244d549f78516 0x281e22f84cc9407 0x18ba39fc92b0e7d)) (q (w 0x1602317c4090516 0x157a508c1150232 0x284e1688303047e 0x285608b811b0afd) (w 0x285e16282870605 0x140a500c4571401 0x15c21edc3e507b6 0x2041024a1985be))) (q (q (w 0x287622f83da9437 0x3fa50fc4c10405 0x9142b74a2182de 0x289601582049447) (w 0x289e263838b06e9 0x233c1d14a29899a 0x28ae11782bc919f 0x51a516c2f3105d)) (q (w 0x25f2053c143014e 0x25f604a81c506be 0x2746347845f13a1 0x28be11285250a09) (w 0x2462518c53b0ab5 0x6940ff491f923e 0xafc05982ba9467 0x5040f98072946b)))))) (q (q (q (q (q (w 0x4440a84073827e 0x22cc20a86bc946f 0x9241194a398502 0x28ee48c87de8467) (w 0x60251ec19d0409 0x9241184a3f815e 0x150a520c5090a06 0x6ac0fe4a439036)) (q (w 0x291e0ee888a948b 0x9da524c1e10405 0x5f41034a4b835a 0x6fc0d94a4d82fe) (w 0x1aea527c48f092e 0x28e43b24a5182d2 0x294e19b8a4e9473 0xce26680330989))) (q (q (w 0x111252ac3370659 0x295e2b7856d072a 0x98227bc65b09ed 0x159c506465b8426) (w 0x29660fa84e4941b 0x296e0138029092d 0x260a52ec45909e9 0xadc1184a5f8a42)) (q (w 0x15b41c482450996 0x27ca265c4d90ad6 0x140c05b84cb0626 0x8c2530c5210a0a) (w 0x29840cc84750b66 0x140c05b84cb07b6 0x15b2265c5210a0a 0x11cc33a84db05ba)))) (q (q (q (w 0x25442a7887b0486 0xc4c05b84cb0aa6 0x132e29085050a06 0x1332530c18f09c9) (w 0x20ca1c5c4c70716 0xecc34a4a6381a6 0x1d461d9875094cb 0x299e1d988cf08a9)) (q (w 0x812411c8230045 0xdd252dca5b035e 0x131c0fa82bf00ba 0x21ec0ec838b099a) (w 0x25442a982430cea 0x2dc18c854f08e6 0xc6628285030626 0xafa534c3b30745))) (q (q (w 0x29661c584c714b2 0xb2449cc9390ae5 0x7342bf85ba94d7 0x3400385f294db) (w 0x1c3894a6f8fce 0x1bb2538c77f001a 0x18041d142f585ea 0x5fc0be81fe8c03)) (q (w 0x29ce0cd800d000e 0x80c0ff80550b95 0x29c60088a708b97 0x29ca53aca350b95) (w 0x29d415f4a738022 0x29cc53bc1d114eb 0x22e253cc6f30dfa 0x342f648b985e6))))) (q (q (q (q (w 0x1bf400886fd000e 0x29f616e88b694f7 0x1d123cdc3690f35 0x131c3858463064e) (w 0x1bdc21a879b0e02 0x1b34160810b016a 0x29e416182db03ea 0x1a3403f86f50bda)) (q (w 0x6b40d582030de6 0x1c1c53d81d103fe 0x9b413481ab14fa 0x29ec0e886f303fe) (w 0x204346470b8dde 0x1c2a53ec5ed0e8b 0xa5414688df05de 0x290a385c8b90522))) (q (q (w 0x1c644394a438936 0x1e7c2af48738a0a 0x1c2a3cfc4350a16 0x7b415e470b85e6) (w 0x9a414e4a7f8582 0xaea540c1bb0486 0x6ec0ff4a838496 0x2a1e3198480950b)) (q (w 0x14ca544c2dd13fd 0xe54271493b9276 0x138a545c56f0ada 0x13c42b54a8d83e2) (w 0x2a3e26d84c689e3 0x24dc15f4a9183aa 0x90c5414a9383a2 0x2a560dd81fc9507)))) (q (q (q (w 0x1b92298c93b0a61 0x1a9a49dc42d085e 0x1aea54bc6e30812 0x1b5254cc7cf0812) (w 0x117254dc77b085e 0xe8222ec5830c62 0x6ac13c4a9d86d2 0x1b6c21d87d0953f)) (q (w 0x14842b6493b9276 0x24c1c980749543 0xf9c07f43938116 0x6ec10243e7820e) (w 0x1c3c17c85ec9547 0x2a9e0ef8a28954b 0x1d8a4c5c50b1315 0xd6c1ae4aa985e2))) (q (q (w 0x23de49d88f686bb 0x286a49dc4d10e01 0x5fc53d8aab8346 0x2ab637981d103ba) (w 0x204557c07f02f9 0x1bcc556820303fe 0x20403f85ec955b 0x14417682be9563)) (q (w 0x7f40de808b00c6 0x2ace0c7819100fe 0x2ad60d1808103f9 0x2ace55a8ab30bd9) (w 0x28fc512c0251449 0x2ade13b8273156b 0x7d40c7819514f1 0x141c3cf86f69573))))))) (q (q (q (q (q (q (w 0x172c05a86cd0e0e 0xb0c16d82dd0216 0x1bcc11582bb0582 0x154c1ad899c8f3f) (w 0x26742aa4abb8aa2 0x2aec29a83e5064a 0x2af624086fe8a6b 0xeee1dd83230779)) (q (w 0x94c4bc805b0579 0x7c40ff43bd8492 0x1bac556868c957f 0x81402b81e89583) (w 0x6ec0c78a851587 0x2b1e27e8462958b 0xe8a564c03d0201 0x2b2e1b4882f0c0a))) (q (q (w 0x1bda566c2f11359 0xda42114acf86d2 0x213e268884e95a3 0x1bda569c2e10add) (w 0xd3c40f4ad5885a 0x200c37c4ad786b6 0x8b417a89b5111e 0x1a3c1b183730bda)) (q (w 0x287437e89bd09b2 0x117c1c5850912a6 0x2c0194a1d8de6 0x29ec0d481a50462) (w 0x140c284852512a6 0x1242019c45f0de6 0x7843754ad9894e 0x1b3256ec4cd15b7)))) (q (q (q (w 0x21a40fb81f5028a 0x21a638384cf09ca 0x63c0ea84b30c75 0x41448d854295bf) (w 0xdd441b8a1d0cce 0x140c28586f5065e 0x70c0e2870508be 0x7940d284910932)) (q (w 0x246e02f845f14f6 0x75431d835115bd 0x1bb417a891b031e 0x89c11680a9015e) (w 0xbd622f8005016e 0x246e53d81d50dd5 0x17c17a833b0bd9 0xbd4152885e85eb))) (q (q (w 0x217e1e585ec85eb 0xbd42848a1d8676 0x18ea17ac45f00be 0x21a43778ab90456) (w 0x1c5c2638a7b0966 0x1bf41c5832d0e32 0xfac530845f0de6 0xf2402385030a56)) (q (w 0xcb437b837500ba 0xbd4263838b066e 0x117c37e86f306c6 0xc9c02389d085eb) (w 0xbd456e486988be 0x27ec4de4a6188be 0x1bf43798a1d10d2 0x298417a868f08be))))) (q (q (q (q (w 0x21a6047868c85eb 0xca17ac33705e9 0x29ec2538491005e 0xbd422f868f03e2) (w 0x6944a981e48067 0x29ec2538491005e 0x298617a845f0de6 0x18ec017822d0bd9)) (q (w 0x1994303463b8922 0x1be40a288030d9a 0xcbc2f680b30152 0x8c2303c2090dea) (w 0x181c002802d04ee 0x21b431d848b0a96 0x7b40ec81d50dde 0xe3437b8a61031e))) (q (q (w 0xe2c01983630712 0x148c37e86f3065a 0x117c28482f50a4a 0xb63838a1d066e) (w 0x117c0168a1d0a05 0x136c43e88cc805b 0x1414110868514f6 0xce22f85210996)) (q (w 0x76c49182030dd5 0x117c17a8033005a 0xbd4110868514f6 0x17452c460788be) (w 0x8c44a9863b899a 0xc22f86f30a4a 0xbd4019802d0016 0x117c30383190c0e)))) (q (q (q (w 0xe2c52a460785ea 0x181c38c86fd0de6 0xcc0168adb08be 0xc8c4e8402d85ea) (w 0x141429285290966 0x76c5278a7b0442 0x6fc001805f03c2 0xb440f845f092e)) (q (w 0x2dc0d785ec83b7 0x28bc281850503ca 0x6bc0f242f58a4a 0x141405b82250bda) (w 0x6bc42f46078a06 0x14ac29489bd0dd6 0x1bf40ca82f50c0e 0x76c016845f092e))) (q (q (w 0x117c24b81bf1236 0x21a20edc02d103e 0x6bc2f6892300a6 0x12cc1ab835f0dd6) (w 0x207c24b81bf0066 0x117c0ed84cd005a 0x6b455c82308067 0x1414029c6eb032a)) (q (w 0x6fc25983250a6e 0x654016881f092e 0x131c019838b09ca 0x1c6217ac45f03b6) (w 0xbd4252832d00a6 0x207c37e86f309ca 0xe2c263802d092e 0xce019845f03b6)))))) (q (q (q (q (q (w 0x14e19285231381 0x14c4de84a50659 0x89c2818a7b09b6 0x6fc37e86f3016e) (w 0x131c016881f092e 0xcc22f81db0716 0x29ec26d85368067 0x65429484e480a7)) (q (w 0x1c6419684a500a6 0x131c1c580330a0a 0x207c24b81bf03b6 0x1bf4379845f005a) (w 0xba40ca82ea805b 0x14e20486a88067 0x92427f80b70469 0xba61b487f883b7))) (q (q (w 0x7fa175c24904e5 0x2bc11a405780ae 0x41a17ac27704e6 0x21da303c03701c2) (w 0x15c102466583c2 0x1a160df820480af 0x1a32375c2230579 0x77c4bc485f90d6)) (q (w 0x21ae061810890d3 0x2ec104850b04ad 0x22bc09682b10abe 0x2ee16685971132) (w 0x283212bc31508c9 0x11cc4ce446587d2 0x19ae188866a8b2f 0x2a7a33ac0110ce9)))) (q (q (q (w 0xbbc50b487781ce 0x267647689bc9237 0xab2304c30b0c11 0x11bc28d42ad8656) (w 0x26f60bb8a6c8a37 0x274a4e0c8f11575 0x11b428b49d188da 0x274e1778a6a8a2f)) (q (w 0xdd224fc46b093d 0x283626284c700be 0x219a33ac19b0ce9 0x2c52342f785ee) (w 0x18be0b4862e90cf 0x1f24c6c3131319 0x29c2000c0010b1e 0x14dc282407d8efe))) (q (q (w 0x6ac4f8458f8e32 0x28763428a72942f 0x7a2523c4590901 0x29560ff805703e2) (w 0x283251ec0771479 0x29861948a5988ea 0x6b44e04a6b88e2 0x3c2538c27714db)) (q (w 0x1d5c25940f18766 0x16410144b38922 0x131402f81e4953f 0x6ac0be405f898e) (w 0x131c1c584e49577 0x2b760088a4c95b7 0x1c00680110bf5 0xda425e47eb8fd6))))) (q (q (q (q (w 0x2b8603f868c95bf 0x48a334c6690a8d 0x38c13a4ae3815a 0x21ce115887295cb) (w 0xaea573c1f10575 0x154574c1fd04d2 0x34008818295d7 0x19d2576c471000e)) (q (w 0x440be4aef843a 0x61e0c385d895e3 0x29d22ecc49b0a85 0xc7c4e24af383be) (w 0x16024e2c3150622 0xb4c47f4af581a2 0x2ab257bc621115e 0x1bd257cc275043a))) (q (q (w 0x2bdc4f68afb8766 0x17b40d588de93db 0x6b423184c695ef 0x118a57ec8df1572) (w 0x8ac5778adb0352 0x8ac37e855715fa 0xbbc37781e31172 0x1c2c4798af70e02)) (q (w 0xbbc37788b90d52 0x78c0ff88de95ef 0x2bdc13b80df0bda 0x1bbc38588b911e6) (w 0x1aa44f6870105de 0x1c2c45c8ae50df2 0x215c2f649ed8d52 0x6840ff48f391e6)))) (q (q (q (w 0xafc16d8aee95ef 0x1bf45598afd8582 0x5ac0ee81210016 0x22e42ab88df0d1a) (w 0x1b3435482ef0dde 0x23cc45c4ab393da 0x1aa438582ef0dde 0x1c0a479c8df1566)) (q (w 0x12e4324845710e6 0x187c31088fd115e 0xbbc37788b90aae 0x9d2324c4d10e0a) (w 0x2ace11589dd0056 0x21da324c64908a1 0xbbc37788b915de 0x192257fc8df0dfa))) (q (q (w 0x2bfc14987050812 0x7240e881dd0bda 0x1be417786ef1172 0x29f2324c8df11e6) (w 0x2b02479cae915d6 0x192417786ef1506 0x233c4aa46498e02 0x236403b86f50766)) (q (w 0x131c1b1879f08c6 0x2a1453d8ab9118e 0x22e432481df1506 0x237c37c82ef0dde) (w 0x9402c85ec8c93 0x1e7c2318a4b11b2 0x2ae446384c706c6 0x233e17786ef03be)))))))) (q (q (q (q (q (q (q (w 0x118c46cc3f90a0d 0x25e41398275035a 0x2b6c37e8a7b15de 0x1bbc0ef88b9119e) (w 0x2bdc2ab88df05de 0xbbc37788b903be 0x1a32324c64911be 0xbbc37782291562)) (q (w 0x2b402a85ec94fb 0x29f413c82c1004a 0x1bbc46f81d103fa 0x3942f64a7d85de) (w 0x77445c8949144a 0x2ac617786ef11be 0x2402502c0e51409 0x9e451285ed015a))) (q (q (w 0x77437e8a7b15de 0xbbc37788b903a2 0x281445c4ab991be 0x812502c2ef0dde) (w 0x7742f681ab0e8a 0x22e446f82ef0dde 0x1c1413d89248e8b 0x12f456786f4924b)) (q (w 0x724492866711fa 0xbbc37781df0e02 0x220c37f492591be 0x13bc12b88b9124a) (w 0x237c17786ef03be 0x6b43198abc924b 0x151c55c8667033a 0x237c45c84990386)))) (q (q (q (w 0x141255cc70504f6 0x6b453d8629049e 0x22e41158ab10342 0x1bbc46f81d103be) (w 0x2ae44924ab185de 0x7440d08a7b051e 0x22e40d686ff11ca 0x237c17786ef03be)) (q (w 0x102437c492589de 0x29ec1478705124a 0xbbc37781d10342 0x22e438586a911be) (w 0x1c2c50287448e17 0x1d1624d84808e17 0x1e6a492c2c30575 0xb0408586f7086a))) (q (q (w 0x1bbc16d86cd0586 0x237c0e886f505de 0x118a502c2ef0dde 0x23e426383630f3e) (w 0x7440ff81ad03ea 0x1c023cfc2ef0dde 0x7fc134879f140a 0x1bbc1258a7b03a2)) (q (w 0x1bba3cfc8df05de 0x6543cf82ef14f2 0x1c2c3814a0591be 0x155c31488730e17) (w 0x237c17786ef03be 0x2b443b85ec9573 0x77455c81ad04f2 0xbbc37782bb057a))))) (q (q (q (q (w 0x2bbc53d828f11be 0x1bbc37e879f140a 0x2ac4385479f85de 0xbbc37782bb0e17) (w 0x92c16e8a7a940b 0x74447982be9563 0x237c37e822915de 0x1bbc3cf87071562)) (q (w 0x1c1c5588a0505de 0x1e7e17786ef0f3e 0x237c0dd870b03fd 0xcec24a470b8f3e) (w 0x1c2c45c479f8c52 0x2400785ec8e17 0x28162e588de91e7 0xafa558c8f51335))) (q (q (w 0x281651a88f3140a 0x9da55cc2ef0dde 0x17b255ec027004a 0x2bc0fe802515c2) (w 0x237c0d0827304ee 0x2ae416c82dd14f6 0x1c2c45c82ef0dde 0x2b0657081fc9573)) (q (w 0x2b3e46f80570bd9 0x2b861608055126d 0x594324893b1331 0x48436688f713da) (w 0x1bbc46082c10586 0x1be455c870705de 0x9bc57c868c8c93 0x2b3c46f86491333)))) (q (q (q (w 0x1c2c17786ef0bda 0x237a324c3ff1172 0x1c2c3248abd148a 0x2af452246499172) (w 0x291645c870b13db 0x266455ccae10575 0x1c2c17786ef14fa 0x266652285ed1172)) (q (w 0x29ec4bc870b0aa5 0x192417786ef1332 0x192457b88b88c93 0x2b4160464991be) (w 0x1924114899984ea 0x22e438582ef0dde 0x8a438589988c93 0x266617786ef1172))) (q (q (w 0xb044cc88f30b95 0x23ce46f82ef0dde 0x291645c81a11581 0x266452289ed0bd9) (w 0xb7457788b90e16 0x1bbc47988b90dfa 0x2af42f649ed85de 0x22e44cc870b1582)) (q (w 0x21143a241fd83fa 0x233c47284f50cbe 0x6840d68aef0dfe 0x27b448581fd033a) (w 0x1924382870b0dfa 0x8ac38182091332 0xbbc37788b911e6 0xbbc3778a0511be)))))) (q (q (q (q (q (w 0xac05685ec83fb 0x16c15c827304ea 0x22e438582ef0dde 0x197445c40ad83fa) (w 0x2b605682ef0dde 0x19260d58abd0409 0x22e438580ad0bda 0xbbc37788df03ba)) (q (w 0x289413840ad83fa 0x237c45c870b0356 0x1bbc0fe80ad056e 0x39413a427185de) (w 0x1d160d682728cbb 0xadc138865d0bd9 0x77445c870b015a 0xbbc37781fd11be))) (q (q (w 0x7f64cf85d6815b 0x9c6210898b0abd 0x20bc41b86170ce2 0x233e01687008e17) (w 0x237e5418a8515d9 0x2396147829315d9 0x154a479c6551305 0x44356490b8536)) (q (w 0x1b0400386c1001a 0x3400380149317 0x9da4ccc7e30022 0x28d24f6c2910342) (w 0x1c0bf4a0583a2 0x2bb42c74a458022 0x34003871c94fb 0x8a55ec7b70022)))) (q (q (q (w 0x43c36d486d90da 0x2b3e0a882f71583 0x1f0a2a8c5210aa1 0x2b02570c7b306d2) (w 0xda44ad4ac1823a 0x62c0dc805692b7 0x6740e481fe95d3 0x2bde204895e95d7)) (q (w 0x1b1a57cc77b0d66 0x1c9257bc7db15ee 0x2bfe0068011000e 0x1b3232dc2ef0cb5) (w 0x1b52580c113023a 0x57c34c4b038222 0x2bfe3ea8afe960b 0x26d2537c01114dd))) (q (q (w 0xbbc0a54b0785de 0x120428589468297 0x161431a854310e2 0x76454749479036) (w 0x161e2c38480951f 0x2c26140815d0605 0xabc158804d039d 0xe6427241cf85de)) (q (w 0x374070817e9617 0xef440a817c961b 0x9cc13a802b04a6 0x1b7240ac249049e) (w 0xbcc0564b0f92d6 0x11dc239854e9623 0x2c5600582309627 0xc5418983211339))))) (q (q (q (q (w 0xa5c14c8abc962f 0x2c6e11585069633 0x108a49fc195127d 0x6b455f4915922a) (w 0x2c7e0d18204963b 0x1cc2590c5e50e61 0x2044374b238516 0x12ea592c057040a)) (q (w 0x10dc0634b278392 0x142c3a74b298872 0x268620289a08e9f 0x1172595c4ef05e9) (w 0x67a596c50d0a32 0x28c4227401b8036 0x2cbe13f85829463 0xcb255cc1dd1571))) (q (q (w 0x248c5244b318eae 0x2cd649984b89667 0x27364cd89cd14d1 0x2746200840513a1) (w 0x220259bcb2f018d 0x4642ba48818412 0x154c1ad84b09673 0x2b660d28ad89677)) (q (w 0xcb259ec1610dd1 0xbbc4f54b3f807a 0x22bc46882709683 0x2d0e03b820484e3) (w 0x7fa5a2c61f12a9 0x35c2ba4b47833a 0x5c1a289069693 0xe0c02283d90132)))) (q (q (q (w 0x53c22884530abe 0x19c4097812d02a2 0x173c2cc85891112 0x43c21d82b10baa) (w 0x245a022c2ef059a 0x4be177811d085a 0x1d5a1c1c6090841 0x184c4b943d988be)) (q (w 0x147e1e9851e8877 0x196a2ccc0770405 0x2d1e2e681c9168e 0x15ba31bc2ef0c6d) (w 0x133c4cd4b4b8a42 0x2ce608a8b38969b 0x3545a44b4f8af6 0x2d46202844e9693))) (q (q (w 0x147e27a851f09f1 0x8c25a9c45f0995 0x149c5984b55816e 0x4741384b3188be) (w 0xbbc08e88a5085a 0xc6c307840a914b 0x9cc02b8ab48637 0x15b2307c1ad1496)) (q (w 0x2ada55ac24f0496 0x116427c4ab780ae 0x2d2c1ad89e296af 0x2cea1adc8bb0aa2) (w 0x2cc24a6c94d0a5e 0xf5c28e4b3189b2 0x9ca28ec5430a8e 0x11fa59dc2450496))))))) (q (q (q (q (q (q (w 0xa0c1814b598662 0x1c5638a821a96b7 0x2d763ff842d0f9d 0x9e24cbc1dd132d) (w 0x44003800d02fa 0xb025afcaef0336 0x80a36bc2bd0dae 0xecc3e04b6180fe)) (q (w 0x2d96102802296c7 0x1c525b3c077033a 0x8a050c1790142 0x10b434b47158406) (w 0x61e0c382d496d3 0x8a16ac42d0abd 0x117c1c54b6b9622 0x2dbe26e84c896db))) (q (q (w 0x15ea5b8c2d30db1 0x7645b74b7384fa 0xef61de800c96df 0x1a625bac4a70929) (w 0x10b44db4b7782d6 0x2de60408180936f 0x244e48989f70d61 0x29124fbc1a10409)) (q (w 0x154a522c19b001a 0x2bb25bdc52f052e 0x2df629088cb12a2 0x2dfe008800d0245) (w 0x2e0646082dd0019 0x2e0e06c85790b21 0x2e16148828d16bd 0x15b2573c2dd15cd)))) (q (q (q (w 0x9d240ac2d9102a 0x1f9c5374b85970a 0x1a8c141869094df 0x2e260be8272970f) (w 0x229a5c5c007001a 0x2e36194832b088a 0x266a5c7c44912a9 0x1a92224c9550892)) (q (w 0xfac43a4b6996d2 0x2b5656a87069723 0x2e4e33a8a450581 0x10f25cac33d07f9) (w 0x10ec51b443d8f8a 0x29145bf82c08877 0x1e3c4b187a0972f 0xb3c2c14b998616))) (q (q (w 0x2e125cdc303018e 0x8240a54b9d95de 0x2df633a8b7c973f 0x1c1437682830dd1) (w 0x2e8e2c48a369743 0x2e9618a830f091d 0x189c468837b0845 0xafa1bdc42b1312)) (q (w 0x1ac0a141d783ae 0xc0028122974f 0x2e5e33a8b969753 0x19d20ebc2db03ad) (w 0x140944bab8492 0x11042494bad8006 0x6fc17a449385c6 0x2e2a17ac5551176))))) (q (q (q (q (w 0x6045c44b8b8cea 0xa4614885f49713 0x2e122fac59101b1 0xb8c5504b858456) (w 0x8845724aa189b6 0x169c0bf4baf851a 0x1c922d3c2bb1182 0x12425d8c121023e)) (q (w 0x52a5d9c1c30376 0x128c5c24bb58426 0x2d461d78b50970b 0x1eea5dbc0490afd) (w 0xb5c55e4bb989a2 0x24743b04bbb8db2 0x2ef613e8582923b 0x227a5dfc1670db1))) (q (q (w 0x2f063e2871f0f1e 0x2f0e3fc842d0f95 0x2f1617381f3027d 0x2f1e26381ed00bd) (w 0x140c28280b710f5 0x140c5aa850490f7 0xaec27e856c96ab 0x2f2e0fa84c69793)) (q (w 0x25ca4a9c9530715 0x22742ad4bcd885e 0x1e042ec8786979f 0x10bc2e38a3697a3) (w 0xfe41f781028b8f 0x1e2417b870697a7 0x29f633a8a7c97ab 0x2e2a5ebc3ff07f9)))) (q (q (q (w 0x2b925c5c19b0022 0x291239cc0e30e72 0x29865768a2914c2 0x2f660ca85291515) (w 0x2f6e15e88c10245 0x2f760b081690d51 0x1c821a1c3430ca5 0x194e008800d000e)) (q (w 0x2f7e0af815b0d4d 0x2f7c35481650d99 0x1ae420487be97bf 0x194e3e3865297c3) (w 0x11425f1c4090f0d 0xa3c4904817902e 0x281c0f8868e9243 0x1b2c20487fe940f))) (q (q (w 0x2f8e5f186b297cb 0x114422983b317c1 0x1a340af868a97cf 0x1f045dc856097d3) (w 0x205e5b4881697d7 0x1f425eacbd50fa1 0x1a4a5f6c789023a 0x39c0c14bef823a)) (q (w 0x1143714bf181ca 0x1ea439b87e90ffe 0x11cc24740458f0e 0x66c0038af097e7) (w 0xfc42814af1801a 0x27021f8c5211176 0x2a6c3bc49c18a42 0x1b5408887789537)))))) (q (q (q (q (q (w 0x36e06d895897eb 0x25664bd88130db5 0x2e225fbc4d11345 0x2be43c34bf983c6) (w 0x2441ac804095f3 0x7dc58540418116 0x75e09081d686b3 0xaca158c2ef0561)) (q (w 0xbbc15a42b385de 0xabe17782ae856b 0xd0a1dec4770779 0x8744794343894e) (w 0x23ce1788b08843b 0x2b3a584c17b1659 0xbbc48a4acf85de 0x135e23684d6922b))) (q (q (w 0xbd2585c4771661 0x1e3c21e42f58526 0x269e17789a6887b 0x1742105c1790415) (w 0x23c429a45d185de 0x2ba60c78ae88a6b 0x2e8205dc2ef0175 0x11bc5844b2d815a)) (q (w 0xbd60c882f49613 0x171a598c2f31679 0x27145fc415b82b6 0x2cf60f88a448b8f) (w 0x140a5d0c4d10fb1 0x8241584bf98626 0x2ff60d088c497f7 0x12ca5ffc2290301)))) (q (q (q (w 0x271453a4c01835a 0x238430749c583be 0x19a43bd4c03835a 0x2a5c36e46698f0e) (w 0x11602287dc980b 0x26fa603c1d50405 0x173c44982b1131e 0x302e02b8bf09813)) (q (w 0x1d42606c7171339 0x2b0c0ff4c0f8936 0x255444a8ad09587 0x2b42608c113085e) (w 0x8a432e4c138226 0x305e116865c982b 0x102524c07f1491 0x1aca60cc20303de))) (q (q (w 0x8742c74c1b82d2 0x87611589950c52 0x251611589451291 0x2e224cac3c1018d) (w 0x307658b818310e6 0x307e13c80b713e1 0x2dfc0d08a9513b9 0xb0416c82dd00aa)) (q (w 0x2a5611581dd10b2 0xafc15e822902fd 0x1ddc44887b096ff 0x3040b580fe9843) (w 0x309607186ac9847 0x141a28ec9e90a39 0x5ac09e49e98792 0x59c0b086cc984f))))) (q (q (q (q (w 0x30ae0b085ec9853 0x2dfa616c1610de9 0x47c6154c2f85be 0x5c5db4c319852) (w 0x162414481510b5e 0x20bc4c88b310ba2 0x27c3044bb7858e 0x30d660485dc9867)) (q (w 0x30de02d80550405 0x40261cc1610e09 0x269c3884c3b82de 0x279261ec17702f2) (w 0x2dfa4f2c8370bba 0x2dc05849d793ae 0x288e1248a228163 0xd3e1a783530209))) (q (q (w 0x142210ec21d1839 0x30c25bfc0b3016a 0x110a618cc290242 0x58437e4c3f8e2e) (w 0x226416488a48dfb 0xc0c42582b09883 0xaca2f1c5e30baa 0x21cc559484b90fe)) (q (w 0x310e16986d490ff 0x14224f4c52713d1 0x311e1168c458796 0xcf239cc2950e71) (w 0x2fcc33e4c4986a2 0xc7418786728cfb 0x18f60e4863c97e7 0x24960e489250ab9)))) (q (q (q (w 0x29021ecc19d07b1 0x312e18a83130026 0x1fe43e08ad10fa1 0x313e47f87ca989b) (w 0x22bc4688c4d0842 0x284c237893098a3 0xf1e2af83d3078e 0x5438e895b0e41)) (q (w 0xf4e06680e70bda 0x1bdc37a89630e01 0x24c608e842088df 0x1be24adc2c911fd) (w 0x1f6435e8ae112e2 0x2c1437c49718eca 0x1eca582cbe90d7a 0x5843ec4be9985a))) (q (q (w 0x314e0ae86bc985b 0x1be416487991371 0x1e663e187d915c2 0x1bda4fec2ef13f9) (w 0x30b43804c5582c2 0x31660ae86a698af 0xda408982cd1229 0x2b4415588fe859b)) (q (w 0x24cc30b86710976 0xbbc583882f106e 0x5a436242ab89a2 0x1884457895a82d3) (w 0xb24627491588a2 0x19e64ef867892b7 0xf1a4efc95b0766 0x204c49882c9013e)))))))))) (q (q (q (q (w 0x22bc48a87010e5e 0x18842f288531126 0xbbc228862b0c3e 0xecc33c88fe878f) (w 0x277c1e38c570592 0xbbc5cf870a878f 0x23cc069880a8cf3 0x202e2388a588e17)) (q (w 0x110a48acbfb04e1 0x258a4efc323064a 0x22bc4e14a59877e 0x270e4c4895f1662) (w 0x2c1e040822d02fd 0x20a422f8395187d 0x177c2e78914973f 0x284c28d45cf8bba))) (q (q (w 0x22bc1eb83ab075e 0x26dc4d586270bca 0xaca48ac5731312 0x225e08e8931112e) (w 0x2e52509c4571819 0x2faa5fdc005015e 0xb2433c4c0d8592 0x1c041b482aa987f)) (q (w 0x109c4c488af181a 0x47461f42ab85de 0xaae21382ab181b 0x1d3e158874f0abd) (w 0x109c155899f12b5 0x24c42374c3f85de 0x2fdc29d884e98b7 0x145a29dc3b3105a)))) (q (w 0x1be437886e716a2 0x15842af811d0dea 0x22244c488af0cf2 0x145e16482ef105e) (w 0xbbc4c48c410e09 0x145e21385170fba 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,23576488605835282509545478),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,1053922586415644778),(13,161635054706711),(17,1425470),(22,133606435250206),(25,138551150198940),(32,50780788066544879878111366),(33,1585320401054588960),(34,623996740063539188493866762271),(35,139104530219221),(41,684613670324084766),(43,11745411211),(47,8707921672960638042284),(57,544755278406032920444406988938),(62,837768498281513018),(70,62870046267194771252543623),(80,282270278373146871828672757766),(82,534854176828936409132123234440),(83,8117414157133615882380),(86,516126),(88,116010826260627),(93,69289822828910869351608530264234631194),(99,15052993570294320398402),(109,828762948898070675),(120,32342344752917579980914720),(146,12483526811),(147,3383607),(151,309514329630138465305336471574),(165,32989308665882),(173,29319808793398229755731982),(180,1053925882802741281),(185,80273610948643),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,37480390031619712922959900),(196,873791246241448070),(197,873793445264703622),(198,873797843311214726),(205,107214464712872),(207,161635054706694),(217,819750800968704134),(218,1035927981531660455),(219,1035923583082487942),(220,1035927981128999046),(229,13355924648406880313355),(230,163831125205002),(231,11585897409256698110002),(235,102815948316811),(237,134704335896755),(242,837765199746654346),(243,8633918497494601515146),(244,1053944578930204810),(245,1053944579064422538),(254,4612231017210392854588),(261,30225580726326077035724806),(264,136355885326525),(268,11289920813158069854226),(269,11289920815357093109778),(270,5111781311830436381587432015020166),(280,837769598330101906),(281,1103514961828012178),(282,1089973376486105234),(286,136904701657289),(299,16242262243),(312,1032515441575152628765896966170),(328,65288746528717261354746001),(335,136351858475160),(336,3449203),(339,6899906540717149864070),(341,76171292807305278077493307),(342,1139547610359202005),(343,1414163272303001642),(344,1414163272303001626),(345,1414163272302936090),(346,1414162721943142426),(358,309517351981630540618521722909),(362,14020088509750865256508),(372,9298212923638247186507),(373,1103483076057931942),(378,9335174016363987919017),(379,10551947470165694996494),(386,80273610948675),(396,9187577560622870315190),(397,297135835857880420980431011864),(410,100957333674368742474727496),(414,126457260597382),(417,136904701657257),(419,13208332681419164295238),(421,124523196739434889154707464),(423,7416487435122425118868),(426,1026942225639678146),(428,16913375373),(429,626472924476817976968210743453),(430,977391632407404710),(439,262466865186225991416331452422),(440,827043686533867342118183862342),(442,13691871370),(443,15705137290),(445,3579078220201102409754),(449,57491423260008244302130942364726018066),(453,129207784546474),(456,921139219441970303187357958226),(457,51989713904173907562283144),(477,1712272),(478,1103484724587069579),(480,1842040973782655010),(482,1522266157712302098),(483,579393721523715474367573516347),(486,133055135768722),(487,436897547668668448),(489,579411252313379649615890440224),(492,1094503917571088423),(493,133605831155925),(499,455616342022563348727372857480),(502,73752592536779443454320793),(504,9335174031210079256727),(541,2170445636063934506370168323809294),(542,37480131907821365445066780),(547,16913244316),(548,3984965147614998290464),(550,1139544311555596466),(557,194620672491619),(558,4206317070949995151394),(560,6383294111765278867592),(561,16242229475),(562,134706416558269),(567,1053892895843008542),(573,1121529912375042229),(585,139101979648157),(591,299613227610234533880162320418),(592,623996742166823858302160109778),(593,8966176069101918019757),(597,136905573867689),(598,136355080093896),(599,136355080093864),(600,128108541313192),(601,1117019716348870822),(607,977397129965658290),(613,9335174031210683580598),(618,9150625517433354084552),(619,37480722275694266527842370),(624,138554371817644),(625,130307833036972),(626,138554371571884),(629,4464548963384239259680),(632,139104597278893),(635,1878064824006098994),(650,282281160255261593010564563010),(651,9150679556773812854843),(653,297140974714950986839901093940),(654,7626493056676983223133020365422626),(655,921139219441970303187357696050),(662,626472924144776597936163848386),(664,9150688575525389566132),(665,1117027414004367540),(666,76171514204267911373553831),(667,1135043461982617780),(669,37783396456961492038311998),(674,13872496542762679066649),(680,1139547611231748280),(697,3539006),(698,14351864145614343323654),(699,1860046026913366058),(700,14499438098204019736582),(701,213311967100962),(702,34458075469069042502090770),(703,14942159955973048975366),(704,15089733908562725388294),(705,224856839192610),(706,3449143),(707,1400676665629884454),(708,3514655),(709,3547451),(710,37782879880570134554337340),(711,9298276039463032750258),(713,133604756594739),(715,128108541313191),(716,11745443855),(717,3547421),(718,1094478076094898330),(722,136905573728409),(723,58639839069355527435075730),(724,3911160132179350274058),(725,3187015),(726,3186983),(727,222108060123170),(728,846779546028261515),(729,76473745663678468708729019),(731,14647165200672710262850),(734,13577366647034503503951),(735,3186995),(736,14315123807345938333762),(738,1612355193965133894),(739,623992811091645064528771825798),(740,129207784136843),(741,873794546387083410),(742,3547447),(743,794830952076856124832513220634),(744,32989308600346),(745,1418692713071067178),(747,14020088512500852293692),(748,1693419988130259000),(749,80273610948709),(753,1059731987518835362877464117274),(754,3547457),(755,3318091),(756,1121529911972421813),(757,14942313105852063088706),(758,80273610948638),(759,1035908187906162790),(760,1612413469289406534),(761,1089951383434608754),(762,14462490561363849658374),(764,702641815480746012),(765,1116972981198831736),(766,414381199000584218),(767,3383631),(768,1562793056464879630),(769,2744382),(770,3514703),(771,7969822195093433688199),(772,34458075586179676921987090),(775,1040438178900009135),(776,500916249595990120877827675837286534676546),(777,2842911),(779,3514715),(781,1630361895557636173),(782,10551974509357457203214),(787,436899746759032864),(788,15705358563),(790,1121523865060974759),(791,4464548965583262547993),(793,3383655),(794,3449191),(795,11585073225236054728730),(796,4612122917624391122976),(797,9298217483319410770059),(798,1860080661596823626),(799,3416427),(800,32342381650910976496230442),(803,29319845686886379121213472),(804,101167352111239),(806,2842686),(808,4612208495364770857040),(809,98967590600794),(810,1103484725191131290),(811,37782916796576828322414617),(813,11437499272096421175334),(814,101167352135827),(818,129758144094347),(820,614074478373497843486298669088),(821,1026942225639629000),(822,837771247530205330),(823,126457260597391),(825,9150625517433353994438),(826,1026919683100868776),(830,1117019716349272262),(831,133602676686911),(832,1139547611231781084),(833,3440702),(834,128104850071694),(835,121509726724252),(836,544992185666748472),(839,1094504467595583690),(854,684627416971264024),(855,30226724537062932370325538),(871,11806195462790361382941),(872,15975290227836303171606),(875,9298001285247925452954),(884,34088887451680),(885,846779546430816403),(894,15368724513),(900,517249969341432039186687935647780430217282),(901,18740564061031171126149145),(903,819735405792378934),(905,837749804301860922),(906,11409670206),(907,133605831188693),(908,133605831123122),(910,80273610948686),(912,80273610948698),(914,80273610948704),(916,12359597770156563185678),(918,136905506963669),(920,11806353090426855424025),(922,1139544861848600780),(924,75263602219314245438480520),(926,1135006073687965820),(927,1058448728984240182),(928,1094477525197996179),(930,1040432681274720431),(931,73449401725068866288173190),(933,1099011913835520147),(934,1121530463137759433),(935,7708093149182888012823166202634266),(936,3984965147614729855008),(937,133055471313042),(939,127008761258150),(940,36574286156395326617550880),(972,1053911038724636731),(973,37782879880570134352855066),(975,1053969871388590215),(983,1134987379708313724),(1013,1116991675178483832),(1015,623996742240588306150480822446),(1024,1639378441399517260),(1025,1504255607157899334),(1026,196819561537603),(1027,3383583),(1028,2629919),(1029,15772459212),(1030,136354877743200),(1031,1117019161626460249),(1032,8486186887577254764633),(1033,10551947470165694996502),(1034,9335115457474271305909),(1035,106394770402076797124223008),(1036,102816283074587),(1037,3449209),(1038,563009333223735355),(1039,1094503917638443206),(1040,1026940025743884441),(1041,1491118),(1042,36573806509514864780902425),(1043,36574286124865180886564896),(1044,8966180598543021744322),(1045,544999333499174974),(1046,436899747296043070),(1047,3506238),(1048,2351166),(1049,279240771163570190),(1050,3383355),(1051,3383358),(1052,3088446),(1053,3394610782212786184221),(1054,109962371203209),(1055,2891838),(1056,436897547735777312),(1057,544999332492329016),(1058,3481959),(1059,824256599686439062),(1060,1855549574715605048),(1061,1445688469694529562),(1062,436899746759032863),(1063,563008784273375294),(1064,4787213233618450788608549353701516),(1065,3547423),(1066,1058448728514674830),(1067,828762948495417479),(1068,1094478076094898346),(1069,126450683093025),(1070,279253966913945622),(1071,1179681),(1072,101167351095319),(1073,108205613165563492789141574),(1074,12483739711),(1075,8929066404873044705419),(1076,1103511113872875695),(1077,65288783476248604570755208),(1078,1523886),(1079,8965991420966902775942),(1080,1396182408629731366),(1081,76171477315281164759933111),(1082,116560246309013),(1083,100617260753031),(1084,10551974489564368805902),(1085,9003105606937009922230),(1086,139104596893867),(1087,76171477315281164759916679),(1088,54104042550654686162403359),(1089,1044962122311065775),(1090,136904768422041),(1091,1139547611231568050),(1092,3514721),(1093,8929066404872709161106),(1094,1445708812874547232),(1095,3481935),(1096,3357586677029776121878),(1097,3383643),(1098,2892123),(1099,27808651527886044909617183),(1100,3416379),(1101,2580767),(1102,3121499),(1103,30226244885683271100694562),(1104,127005875364010),(1105,2629943),(1106,8458542304514273450104985848602655),(1107,16980418780),(1108,16926990841650492131688462),(1109,96218878427275),(1110,1040432131183337622),(1111,3416445),(1112,9187573042176412975271),(1113,136351656443961),(1114,16980418748),(1115,480377561656164984347566645382),(1116,1491007),(1117,1139547611231617208),(1118,133606032556210),(1119,16309330098),(1120,103366643826827),(1121,842267148361449568),(1122,129205167055014),(1123,1062978718233223343),(1124,12214599743),(1125,1139547611231699122),(1126,1094504467595583658),(1127,133606165790750),(1128,3416411),(1129,1139547611231748312),(1130,2744607),(1131,1044962120432017583),(1132,134156727500951),(1133,138548934582331),(1134,842269348726947979),(1135,8375664084311025746090),(1136,15503745190),(1137,1121523315305160857),(1138,1121521114201645228),(1139,1053905541636317280),(1140,9334975834338937225364),(1141,85768349671451),(1142,16309330130),(1143,571997214079711165617330774162),(1144,16711983288),(1145,1441184869798633497),(1146,3481969),(1147,16912711773),(1148,129206173802669),(1149,138554371612844),(1150,3383659),(1151,1711436585058926652),(1152,102816753819802),(1153,102816082665614),(1154,18740564079058765050282010),(1155,2028448957264014187361744988487686),(1156,30225580694789332557447174),(1157,75264635254996223537774744),(1158,104576695564619044209549341),(1159,7969714099905478418568),(1160,124526259304315772595535904),(1161,136351656902713),(1162,170161124192840888462344167303650151464992),(1163,240188175866973202366140203030),(1164,1630371791766306890),(1165,1441184319908610073),(1166,136351656296505),(1167,109416789780675346681192522),(1168,1139547609419407541),(1169,129207784038539),(1170,114854852747382799903588395),(1171,96218408665131),(1172,109413152178311),(1173,129205167054990),(1174,139102985822269),(1175,136352528539703),(1176,12765561280206010277919),(1177,3481963),(1178,139104060407989),(1179,103915594293390),(1180,279256166205636650),(1181,128651249950750),(1182,905332938857848998),(1183,136351858401432),(1184,9187577553475574890696),(1185,1914089222441615402),(1186,73450729886136376067539078),(1187,1042418959786412277014991396902),(1188,1094477526070509718),(1189,1094477526070542490),(1190,76473745605103084304244904),(1191,32342160285471893941903389),(1192,136905573990569),(1193,601709891823448838970495361158),(1194,1585320401323024416),(1195,1094498968359362743),(1196,10552240204141474078742),(1197,14020579407057715413051),(1198,4612231017210124419128),(1199,436899747295903776),(1200,76171477315273469722001586),(1201,3948017612972844769342),(1202,4612122917624525439038),(1203,1099011915513651410),(1204,1139547609687883957),(1205,11806479191216153165853),(1206,436892599530864702),(1207,1139544311555645621),(1208,579410950118593028835812794400),(1209,104576031414278396255133725),(1210,1873550777474809888),(1211,1026919682765324456),(1212,134702725243050),(1213,10551803340134145040406),(1214,8597119575042276073612),(1215,12765709902292852490266),(1216,1562802403186245664),(1217,1099011914909311159),(1218,1657384043413250121),(1219,2974031),(1220,3407934),(1221,810742502202212376),(1222,76473524271223836979593404),(1223,134156726722611),(1224,279240771163602966),(1225,1396146674501828630),(1226,309515236066230751995881824290),(1227,846779546028187787),(1228,1053941280395296874),(1229,1657384043480358991),(1230,9298276039463033012434),(1231,3121214),(1232,12987052816778052313120),(1233,563013732344234046),(1234,12987052816778924392473),(1235,32438948806682),(1236,1711502556964552764),(1237,4612122917624927993888),(1238,436899747295903769),(1239,1630397080600928354),(1240,5030639290387072949238621306814614),(1241,1121529911972389045),(1242,3473470),(1243,4612208489316584243260),(1244,12765561280205473407007),(1245,7707625170971151912696707281289250),(1246,2435231450148756340742),(1247,12765561280206010277917),(1248,9335174031210347692199),(1249,309521583406471126811574272031),(1250,1135036311331627183),(1251,118761350283287),(1252,118761349242903),(1253,1292567181942784032),(1254,911224822890965289202233237518),(1255,1139544860908806301),(1256,309521583849215517422550155298),(1257,68723436568618),(1258,57128644878783260614418486),(1259,58639839069354977142194310),(1260,1121523865061089449),(1261,12765709898993713274909),(1262,1094477526137757862),(1263,16913244361),(1264,96723400612527874622554144),(1265,9335079443521531822237),(1266,76472675203001665087537184),(1267,100062068129825),(1268,139104530112690),(1269,436899746691924000),(1270,824254950418882710),(1271,436899746691923997),(1272,8929061901822569136274),(1273,1121521666105114818),(1274,436899746691923999),(1275,100617059377294),(1276,1139539913106604205),(1277,76473302905787504613982402),(1278,1441220604195176480),(1279,8929070911221921120426),(1280,127006881423459),(1281,37783396411922195216072729),(1282,846779546028318867),(1283,1094503917571096749),(1284,118760544583763),(1285,842273747780214938),(1286,129758144512204),(1287,1139539913106366621),(1288,123615100291544634567647238),(1289,9298276039462697451619),(1290,122407096840658888262115334),(1291,73146875099735434166681735),(1292,1139540462862295197),(1293,96218408689799),(1294,8597209658031483486350),(1295,1067482319538217102),(1296,55616343775557155709649032),(1297,139102986346675),(1298,11745288327),(1299,1058470170870497418),(1300,129207784259722),(1301,1094478076094660755),(1302,3506207),(1303,1121529913046163637),(1304,7708187196958688130282974519984208),(1305,127005338452137),(1306,103366643761299),(1307,86441553689108172293513230),(1308,119309226213433),(1309,13356577675302262276170),(1310,11744370703),(1311,873796744135131270),(1312,8966135548799832473746),(1313,1896081971361931320),(1314,1026919682631098536),(1315,13208386729564038815782),(1316,129204361502859),(1317,1040432681274695830),(1318,7158124910807975280774),(1319,8523413684433464967302),(1320,83569394008097),(1321,8523413686082732408966),(1322,1067481767030939814),(1323,1139544860371943580),(1324,7785007934849201856574),(1325,127008761045127),(1326,13651113095330943262770),(1327,9335174031210079281335),(1328,1058444880022667402),(1329,2287643980713756401678),(1330,9664471121),(1331,3579064710502537232398),(1332,1504255607157899278),(1333,1925349),(1334,9187577528183787217063),(1335,1089970077414260850),(1336,9187577528183787217046),(1337,1026919682832433320),(1338,873801694353678506),(1339,873801694353678509),(1340,6936818043812901617694),(1341,98967590600734),(1342,76171477315282263801692328),(1343,102816283992218),(1344,136351858450599),(1345,102816753819818),(1346,101716571013289),(1347,1860043827621675046),(1348,76473487157030168680571050),(1349,1139544861848338604),(1350,130307833036971),(1351,1139539913509134509),(1352,1139539913509036205),(1353,842269349196808334),(1354,626471110534501579180253347979),(1355,9150287705671201398812),(1356,1116976276981891161),(1357,102265051127866),(1358,12322906976431257542726),(1359,111612175663243),(1360,9335174031210683146397),(1361,101716571005070),(1362,819735405792378943),(1363,1058470169796796554),(1364,12214550591),(1365,96218610016391),(1366,6899893027717365506078),(1367,58639359363916725167972486),(1368,1914089222240477263),(1369,1094477526137757831),(1370,139104060121269),(1371,873799495061987494),(1372,842270998598623371),(1373,7158160955549590634634),(1374,98967590600782),(1375,130303873360038),(1376,85765866643483),(1377,1053944579131539622),(1378,1053944579802652841),(1379,134705611301043),(1380,65289410570967669760229521),(1381,3948013103325701980174),(1382,436899747295846425),(1383,10552240204141474078734),(1384,12765628834750780792858),(1385,1139544860908757149),(1386,138544975421470),(1387,1094503917571219657),(1388,1121523315976298665),(1389,1135036313881641130),(1390,4624869764775942602002249773301894),(1391,13355924648408021327914),(1392,7181434955),(1393,85772310077578),(1394,101167352135833),(1395,1139541010403442861),(1396,69520392784293127911522438),(1397,11744403495),(1398,124806650757288),(1399,8412557571359201657000),(1400,1026919682631073959),(1401,1058452577677959343),(1402,1012654900665982928595003260938),(1403,73145620441881706022551584),(1404,74960263689500153841401888),(1405,6510223390),(1406,68915671624569631903293594),(1407,98967590600800),(1408,85768014356507),(1409,6862891406993494630427),(1410,10201727009),(1411,4929105909737559610537468450955402),(1412,563016481727365219),(1413,626471715551038917278556504230),(1414,873792346222944394),(1415,96719821516324065497251872),(1416,63),(1417,16711983320),(1418,837769598330101899),(1419,138555110088899),(1420,1121498023584800846),(1421,1099011913835569335),(1422,1067480117562171565),(1423,96218609991815),(1424,15975317251085214089241),(1425,11806461196059500052505),(1426,73449401720560870023807121),(1427,1630397080600928330),(1428,123315045737123898500644930),(1429,6863017558368784269427),(1430,1116992767172804638),(1431,15089981642828732096546),(1432,53330340937759),(1433,129207784300683),(1434,1914089222441812010),(1435,2454419175439955638654474631176226),(1436,117570471193471488694116358),(1437,103916131229862),(1438,1067478468093370536),(1439,68916594056362102688456841),(1440,436899746691899424),(1441,11745411087),(1442,1855536378965254176),(1443,130872676851655803004182571),(1444,117570471175457090184601610),(1445,1139547611231649980),(1446,1657454961980350543),(1447,247607957310049702933336121350),(1448,12987052816778924777545),(1449,9335174031210683621558),(1450,9003105606937009897652),(1451,13651108587333000773682),(1452,13208337187768711635017),(1453,11806461176817912307744),(1454,1135043453593067613),(1455,68915671624575129729958038),(1456,96218677125259),(1457,138546787393617),(1458,11141234750),(1459,4161069071),(1460,138548129570909),(1461,174),(1462,1094503917571121322),(1463,1058458625931436205),(1464,85770296213565),(1465,1747451634826797090),(1466,1121523314097201318),(1467,88521223381088),(1468,58639506973898111863349386),(1469,1139547609419391129),(1470,626472924476817989062301679784),(1471,133605830647955),(1472,76472970648195005167239307),(1473,163424406938721689829441093638),(1474,601709891897159250223108923542),(1475,136351656837177),(1476,7158165463545855164550),(1477,8412544060560386654376),(1478,16980418716),(1479,1661881594988322848),(1480,134702188167317),(1481,8412557569709464420506),(1482,8486475166888049688710),(1483,8412557569709464420508),(1484,1053892895641722942),(1485,435578046712659140037342491049290899914781),(1486,68915671624570731414888598),(1487,9298253517067185266882),(1488,128651249950816),(1489,129660651740331165289259022),(1490,15571148995),(1491,66497856833787026402918545),(1492,10470252679),(1493,1103507265045233832),(1494,12483518599),(1495,133602945179801),(1496,842259452384034912),(1497,127008761127081),(1498,517946946456313882),(1499,1349331213576099316896640056294038815400738834),(1500,128651249950798),(1501,6973711527561803710492),(1502,1842027227001577506),(1503,85768417165345),(1504,405370151052574772),(1505,1135035756072149085),(1506,5111711970866114490478215791067284),(1507,8707921672960839467182),(1508,76473524271219437389439146),(1509,1058470169930997930),(1510,104576031436796394391986205),(1511,1562817797959811164),(1512,113648177664765879021682744),(1513,950360687183601812),(1514,10552672619530864033806),(1515,115462009700441),(1516,1139544312092524725),(1517,846779546229506194),(1518,10201341985),(1519,85772108308513),(1520,1116976276981882958),(1521,9150422813660022513722),(1522,9298275989428407902297),(1523,12987624804168506245152),(1524,639009),(1525,14020660531774391697468),(1526,1135009369000501275),(1527,837748701635272731),(1528,124806851911818),(1529,1117019716483563715),(1530,837755296490446875),(1531,563013732277125182),(1532,134156727894211),(1533,8486475166888049926291),(1534,1058448729051619497),(1535,7158178974346951868550),(1536,9150625516330956480680),(1537,127005942538415),(1538,1116978479696125980),(1539,129204361732238),(1540,8377239354492949303023205873852442),(1541,1022417732472455319),(1542,8965680620359905665055),(1543,36573991003986547637346336),(1544,32342344752912630836101149),(1545,104576031414278396255363101),(1546,102816686727315),(1547,133603012305043),(1548,433331305990408097205903802502),(1549,837753100084658209),(1550,623996742166607659126263726214),(1551,8929174493463661822102),(1552,6862540110277896298518),(1553,55616380669045303061651592),(1554,6752188454795039784984),(1555,56825306493165181198278796),(1556,10469777441),(1557,657601420891791393),(1558,128649974259743),(1559,626456299680560257235109888134),(1560,842258351462817825),(1561,34458075586179676921987095),(1562,6511257670956995624020058755538970),(1563,11745321099),(1564,136347495702561),(1565,65287750332474189107298440),(1566,12482535450),(1567,9298253516516757577787),(1568,126039482375448200147853343),(1569,837755300986986554),(1570,133605830836371),(1571,133605830877331),(1572,128108541304966),(1573,133603750527158),(1574,12766281934764289785882),(1575,14020579407057715413052),(1576,126039814907731136920125466),(1577,83569326432287),(1578,6510297121),(1579,15704342561),(1580,702645106968354844),(1581,104580716887273118682824763)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1968179,get4 s1968179 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1968179 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f242f3833106e1 0x133c28c88290b5e 0x15842af83170762 0x20bc45786051376) (w 0x12d417784271312 0x1ec438f87c50f1e 0x30fc28b87cf0592 0xdc65cf82aa862f)) (q (w 0x145e4a082c91351 0x2d6228ccc0d0de9 0xabc11d851b0692 0x131426484570392) (w 0xb2441689b707ae 0x1be41b18365072a 0x107c22186ff0de2 0x109c1df83dd1262))) (q (q (w 0x145a11dc53905de 0x277c28c823b11da 0x234445786350556 0x15cc4c486830b16) (w 0xbbc277842706e2 0xcbc500423b862e 0x23d454e84b70b7a 0x19c433b85ff11fa)) (q (w 0xda447f84d10766 0xd96057866c8557 0xdc62688bcf15a1 0x250228bc29515c9) (w 0x226445245199626 0xe5c4be45e78b3e 0x121c281466d871e 0xbbc31346778a9e)))) (q (q (q (w 0x1f0c1d9842718aa 0x1c1a11dc23b0f62 0x109c33cc7df13ea 0x8ee11d87c105de) (w 0x3162452c8af12b5 0xf1c3cc494182b2 0x17941408730878f 0x2fa462089748f33)) (q (w 0xbbc41649758dea 0x1ecc4ba87b092fb 0x2d021e3c3c712eb 0x1ec24d4cbdd084e) (w 0x109c1e349bb8766 0xf1e11d83ff09de 0x29c24fac3691231 0x9ec4368275158e))) (q (q (w 0x1c2c2e7876513fa 0x1be4164815d023a 0xa9417787c30d7a 0xffc21389751352) (w 0x2e7c18b841507ea 0x23b433583c7098a 0x110c1ca89df07de 0x267218bc23b07c6)) (q (w 0xf1e3fc862914b2 0x173e0b089811371 0x109c3ef897d0f81 0x8ee18b823b07fe) (w 0x1f643fb89a50d89 0xc5e41789631112 0x19ae3e18a9912bd 0x1f624bac9ad0d71))))) (q (q (q (q (w 0x304c36e416982d2 0x19ae528866a92fb 0x1be24c0c8931689 0x56661486dd02b2) (w 0x1f6457089b90df1 0x29040578508934b 0x28061778c5a9353 0x1bd4304809f12f5)) (q (w 0x1c024bdc7b50db2 0x25ec568839f159e 0x11441bd834507a2 0x2694500842308a6) (w 0x20bc46885891112 0x294658082ef1312 0x7fa563cc350605 0x2bb413c84fd10fa))) (q (q (w 0x38c4f681ad1802 0x29425accb6b175e 0x2802528c4ef084e 0xdec46884011866) (w 0xcfc4c48c2112be 0x1efc37a89e3023a 0x109c3d987b50f6e 0xa9411d82ef09de)) (q (w 0x19344d24a5194a2 0x2d0452849a585de 0x123a528c427134a 0x11c423988ed07ee) (w 0x18c03f808a88e7 0xff406e80e11856 0x26244688a01077e 0x5640ab82ef066e)))) (q (q (q (w 0x26945ee803d16d6 0x3044874bcf90be 0xce402b818a921f 0x41c1fe86751502) (w 0x243c52080e30522 0xefc28185090a52 0x18a44c488d11402 0x278c5b5803d179e)) (q (w 0x109c4d286fd17ba 0x55c152823b05de 0xa46528815910be 0x2edc4c8809d0295) (w 0x1b6c56082c705de 0x1f3c38f87c50f1e 0x1f0a500c6f70f86 0x1ec43e18c551682))) (q (q (w 0x1472148c4270522 0xbbc18182c5101a 0x1f7439187d30aae 0xe5402384448a3b) (w 0x24c2528c82908be 0x259c1df8b418c9a 0xbbc21388290ac6 0xa2c5c14bb78476)) (q (w 0x27c1b5807b0506 0x24c44dc82f70a3a 0x23442c485e50cce 0x20bc2b988371322) (w 0x1be408e8bb71312 0x1e4c39187b30fba 0x8ec17784ef084e 0x1a1a1b5c7c30522)))))) (q (q (q (q (q (w 0xecc4bd451d8646 0x23442c4842107a2 0x2624417837b068a 0x109c580895f0c4e) (w 0x2422343c2ef09de 0xa2403d80790132 0x166c1818acf025a 0x245c31585e510a6)) (q (w 0xb1c56083b312aa 0x1ec43e786db0dee 0x1a1c3c787c50e3e 0x1ec204cc2ef084e) (w 0x224c47a89311336 0x4145f3861f0c4a 0xefc1fc8675048e 0x6fc540849906be))) (q (q (w 0x1d5c40f89670a0a 0xcdc26784db0ac6 0x109c414845f005a 0x1104405843f065a) (w 0x8ec148836b0132 0x3345048930805b 0xbbc41788910c2e 0x27c1cf836e8b37)) (q (w 0x30f41bd804b002e 0x224417b89311372 0x162430b8afb023a 0xa94177882f0c4e) (w 0xa441b58427096a 0x2844325880086df 0x2d9c534815106fe 0x115c23f84810666)))) (q (q (q (w 0x23d44cd84cf141a 0x189442985ff0c66 0x255424d862b0c3e 0x1ec43e787c90dee) (w 0xb41b7878f0e3e 0x109c1b580990882 0x12d411d855705de 0x20ec36e402d8522)) (q (w 0x1fc615409985de 0x2040ce803086d7 0x5fc2408b0d0672 0x2834264845703c2) (w 0xe742f8436f807a 0x133c2b184ed0a06 0xefc1b1880d06de 0x185c31a89311372))) (q (q (w 0x2dac01e890f0c9e 0x1af441b882f0d06 0x1be45db815d0fae 0xbbc21387c30fba) (w 0xcb442f8be902ae 0x110421f82911016 0xdfe11d802d02b2 0x158c43d886b16a9)) (q (w 0xe76414845f16b2 0x133c1b78a4906e9 0x126c32786351336 0x58438288370d06) (w 0xf4487839d10b6 0xcb41bf8bdd16d6 0x564220843f1016 0xb40ab8be910be))))) (q (q (q (q (w 0x8ec15282ef0522 0xa466088700805b 0xbbc3e18b410df1 0x2c041638ac686df) (w 0x56417787c30dba 0xfe41b2888686ff 0x21f40ff8b6a86cb 0xf7452b824b05ca)) (q (w 0x21ec244848707fa 0x11fe33b83fc873b 0xb0c3368a650c8d 0x11fc1ee844514ae) (w 0xdfc1ce829502da 0x14842a782ef084e 0xa9445d836504f6 0x148428e851902b2))) (q (q (w 0x21f40ff886c86ff 0x21ec13482430cea 0x278c25286290a0a 0x254458982a506fe) (w 0xb4290854f1176 0x294428c437f8476 0x1be223fc5210a3a 0x189a2f8c7c30b36)) (q (w 0xbbc2cd864795f6 0xb0c267898c8b37 0x179447a83031336 0x1ec44aa862b0c4a) (w 0x9ec17785f10b36 0x14842a784991176 0x166c5ee836e8b37 0xefc5508b7d16f6)))) (q (q (q (w 0x11044f1835107fa 0x25441b2837f08fe 0x148445d8b130a9e 0x8ec1528427005a) (w 0xdbe58082b0805b 0xdfe3b08acd0d71 0x23443ec897d0f65 0x11fe17784271312)) (q (w 0x166e4af882d177d 0x109c23f83ff05de 0x164c0a5447f805a 0x44c16383bf1056) (w 0x1f7436e80990fae 0x11fc528859b05de 0x8ec1ff82ef084e 0x1a243eb4099805a))) (q (q (w 0x20b44ba459395ae 0x26450045f187fe 0x164c4d2409982b2 0xbbc3ee86bd0516) (w 0xbbc21385f107fe 0x264220882113c6 0xb41f788ed0476 0x164c33587c28b27)) (q (w 0x23b404c84411042 0x8ec177842707de 0xecc5df4099805a 0x10822c9c451089e) (w 0x162c580836f131e 0xdbe30f88930c56 0x183c31483f114e1 0x9ec140876310da))))))) (q (q (q (q (q (q (w 0x114431585e50e62 0xffc15282ef084e 0x14841f18a570586 0x1aec36d81650476) (w 0x26423f87c3082a 0x2c8430c4165805a 0x9ec1b482c3083e 0x1f8c36088b5077e)) (q (w 0x1f1c3db88ed11e2 0x109c0b289e30faa 0x104420a823b05de 0xd2a0b2c02d0132) (w 0x31c1d88331093a 0x2fc181858301de 0x17742ca812d017a 0x1f5c08981631812))) (q (q (w 0x1c8c3d986bd0dba 0xffc17787d30f26 0x2f616184150a42 0xffc05e836f0b25) (w 0xb9205ec2c30a42 0x23e44e087631676 0x1794398827b0502 0xa9417785930c56)) (q (w 0x105435d82c307fe 0xde41c480bd0f86 0x14841f18a57088a 0x109c11d816514a2) (w 0x278a05ec02d0132 0x59405e84411016 0x8ec01680990822 0xc7c1908442805b)))) (q (q (q (w 0xff41ff85ce8133 0xc4c0048c2b07a6 0x1bcc009800f061e 0x1e443d183690f2a) (w 0x2642b184c50f1a 0xc4c1888c4b0a06 0x109c152802d062a 0x260c11587ee805b)) (q (w 0x2fe22b89f4817b 0x250435481630d99 0x44e5b887c081df 0x247a096c99f17d5) (w 0x2fdc4b1863f0a16 0x1c1a0b1c3691312 0x1f0437287f912e6 0x1b644ed86f482cb))) (q (q (w 0x1b7c4ed87008477 0x8ee20f823b06d2 0xd2e36c8a370de9 0x19d21b7cbb90ab5) (w 0x1d1a1e9c22503a2 0x2f841bf43f1932e 0x45c568437f8f66 0x101430b83ab0c12)) (q (w 0x28b431389630802 0x1a7c351869b1356 0x22e434c86950d1a 0xafc1e982bc88ff) (w 0x24fc0ee88de87a7 0x3940718873183a 0x6b443b827913ba 0x2aac1e945638456))))) (q (q (q (q (w 0x270c48a459387e2 0x173e0d78a1a8b2b 0x48408f817f0b95 0x5fc1e585068be3) (w 0x6945198057056e 0x11fe23f86a48c33 0x18220f3c86f03cd 0x39c4a4464b8802)) (q (w 0x47c0bf41b18362 0x19b642c859d00b6 0x19de3ec8b1112c5 0x1ae2343c1610ddd) (w 0x1a6e37a876114c6 0x19c44fa8b090ab5 0x107c30a88931266 0x16f2360c4d106d2))) (q (q (w 0x222432786711462 0xecc268864311fa 0x1b7c50989f48dbf 0x1e1c36083bf0ef6) (w 0x109c3bb87830f12 0x47c0c146c188f2 0x1d1e4cb83f10dbf 0x29f223fc85f08fd)) (q (w 0xb5c16d82110c32 0x11fc23985cf0e8e 0x109c27786c10ac6 0x1c5c26a899c8c33) (w 0x277c5b584730c32 0x252226ac02d088e 0x2c6c0d4861987f2 0x222418089548d83)))) (q (q (q (w 0x117448c46438c86 0xda415582d10c86 0x1e0c3be87890ef6 0x117623c87110eee) (w 0x129c10381d115d9 0x6bc1fe8495004a 0x2e40c142078676 0x13f454283fb03ba)) (q (w 0x129c4a88555092a 0x4ec16d8aed034a 0x17a41038747026e 0x1eec5dc84b88277) (w 0x5a44aa42078f82 0x187c10386410fb2 0x185444982971266 0x7240e8842115da))) (q (q (w 0x115c15e82bb0216 0xb5c16d8aec82d3 0x13ec4a8855302d2 0x109c09d83bf0a02) (w 0x2bb40e881f88277 0x1d1c0d7879f094e 0x12e60d28b7482d3 0x12e457682db02d1)) (q (w 0xfcc1ca83970bd2 0x11c409d89f307de 0x4ee21384ef08ba 0x21bc08f817f0575) (w 0x2e4a0b4c99707e2 0x5a409b82db15b2 0x28bc221832914b6 0x109c22e813b0e2e)))))) (q (q (q (q (q (w 0x111c26a802d09de 0xfc609086de8277 0x1f7a22ec3b30749 0x6a413944d59742) (w 0x1c72321c22b11ca 0x3236fc121023e 0x4ec5b541d783ae 0x1f3c554853a8277)) (q (w 0x1d1c2b187488e8f 0x1de43e884270f86 0x31545c745638f96 0x6bc24a84991336) (w 0x26ba3a3c1690676 0x2b6447e81ff08ae 0x313c3298671034a 0x1d1c16182d705b6))) (q (q (w 0x1f0c3a487cb09a2 0x1ec43e887790ac6 0x111c01684270276 0x163417d89628277) (w 0x109c3bb87830f12 0x5ac040808c85f7 0x2f7418b408d88fe 0x2341bf88b90cee)) (q (w 0x23631484ef10fe 0x2e6433b81610b29 0x22e4237812d078e 0x5a41618137043a) (w 0xf2c2778427011a 0x111c4ce83bf05f6 0x110c1cb838f005a 0x23609d86290e2e)))) (q (q (q (w 0xbec04680bd1045 0x18a438b899d077e 0x2aa2046c02d0276 0xecc328850b1306) (w 0x134424d87c30a76 0x1de43e587cf0f92 0x109c04687b10fa2 0x23609d8629005a)) (q (w 0x1e0c2138b1102c5 0x5fa05ec7890eee 0x2fa44af412d83ba 0x22bc32789850e12) (w 0x1d841788989106e 0x1e2c3e08bb90f72 0xafa10ec7b30f6a 0x156c08586710c7a))) (q (q (w 0xbee268836906e2 0x18e218bc82d0fb1 0x7fa1bfcc2d0766 0x72433a8a851162) (w 0x23f41df84bb0a12 0xb0c16d86710b1a 0xda426882fb0ab6 0x1c0217dc629145e)) (q (w 0x22e417d87d906fe 0xdfe45c867885f7 0xbee28c850b05f5 0xbec1ff8163062d) (w 0xca44ef88b906fe 0x1c5c2218379043a 0x14e401680bd0c52 0x13bc223813b011a))))) (q (q (q (q (w 0xb020b1c823084e 0x21dc3368137025a 0x311c5b581378456 0xb422380bd02c6) (w 0x1c2205ec13b0c52 0x20b442788af093a 0x1f143c78aa91312 0x4da0b1c3b309a2)) (q (w 0x1f0c1bc8163188e 0x111c27784270886 0x1f443d885390e2e 0x2f43bc87c90f96) (w 0x4ec314808d005a 0x1bba046c0bd0e92 0x1dec1d98b11109a 0xb43bb8427017b))) (q (q (w 0x4ee43c86b2826f 0xc0c0b1c2c314e9 0x231a17dc283043b 0x98a18bc3950712) (w 0x1d9445985c51392 0x2fa417d437f8fae 0x217a1cbc8b90ec2 0xe5c4aa8161155a)) (q (w 0x1774417888906fe 0x1a0c31a8585106e 0x5844aa437f9172 0xdfc3df87dd0e0a) (w 0x8bc45c882f1112 0x141c22b8209044a 0xfa438b83e31636 0x2e7c18b844307ba)))) (q (q (q (w 0x4dc046842703be 0xe5e141894686ff 0xca6194832b0885 0xcae1ee83e91635) (w 0x1dda1bfc37f16d5 0x254448540bd817a 0xf1e1ee83e90bd2 0x110c4f983e90a31)) (q (w 0x8a194c32913be 0x109c05e8329062e 0x2345cf837f005a 0x6ac5c440bd9172) (w 0x23945f88c1704ee 0x132443681d503c2 0xca41ca8389098a 0x2f40468b9f06fe))) (q (q (w 0x2acc60a85c68653 0x13142648b6f11ca 0xcac22183950712 0x2f4046837f0652) (w 0x11441d5864a811b 0x28c377816108a6 0x187c30b8b5115a2 0x1e1c4b18837105e)) (q (w 0x1e0c3bd877d084e 0x140a051c8650eee 0x2f63c1862914b2 0x1acc31582c30f31) (w 0xf8c20a845114ae 0x1b540b3842707fe 0xd941ce43298ef6 0x1d6c19488bb0a9e)))))))) (q (q (q (q (q (q (q (w 0x1d321b2c52110ca 0xd9422089e313e6 0x21940518521017a 0x1dfc04684ef084e) (w 0x28e01687770ef2 0x100420285e51735 0x126c4aa86690c56 0x1ddc388842706f2)) (q (w 0x59c3c387730efa 0x29443c0877b0daa 0x112205ec02d011a 0x9142b684cf0936) (w 0x27a41f18bfb0462 0x2f422283dd07d2 0x1b5452881670f02 0x1ddc04684270a3a))) (q (q (w 0xa0c43280a30ef6 0x2f601687870eb6 0x90413083d917a1 0x206c18181870472) (w 0x18ac31185e50b9a 0x278c377816112aa 0x219414180bd0256 0x1dfc0468557084e)) (q (w 0x28c3be87770e22 0xb43bd87870eb6 0x14741948518817b 0x306c22443298a42) (w 0x2ad414b8499099e 0x12ac57688bb0a9e 0x11044f18aa113e6 0x1dfc21388650652)))) (q (q (q (w 0x132c290877b0eb6 0x1ddc05180bd16a6 0x1bb2051c08d005a 0x3541c140bd92e6) (w 0xdec1a2840111a2 0x189c4af89891322 0x1ec06a85808653 0x21ba1b2c0c700f2)) (q (w 0x72456f437f80ae 0x1794499845705f6 0xefc2b989b50a06 0x44419442fb92c6) (w 0x1ec43df86d90dea 0x1be21c1c7b30f6a 0x27ac36e87d9129e 0x2d9c0a8439d82b2))) (q (q (w 0x28ac10d810b10e2 0x7742df817f012e 0x1a5c53a857b0b9e 0x173418182c3059e) (w 0x1d2431585e510a6 0x1bdc3e1828312aa 0x1f1438f86db0f9e 0xe0c1ce815909de)) (q (w 0xb4277842702b2 0x224c05e421b8146 0x1dac0b389550c3e 0x1d8c3b086d30eca) (w 0xe0a05ec4270436 0x86e3d98761177e 0xb3c20284011781 0x179440d83030a8e))))) (q (q (q (q (w 0xa0c4aa862b0c46 0x1f3c3e487c30936 0xde40ac839d0db6 0x2343148047088a) (w 0x109c27780bd0436 0x1b4c4f78764817b 0x13bc213821b017a 0x294404640bd9172)) (q (w 0xb3e24d83968437 0x23140ce858710e1 0x27a422b82090936 0x2dac18b84450e2e) (w 0xe0e3df87610f72 0x33442a866f07f9 0x49c4388263033a 0x77c141821d0bba))) (q (q (w 0xecc2cc815a824f 0x1f3c37187050fba 0x27a41f18209024e 0x77c18b844507ba) (w 0x49e011851d011a 0xecc0ad80770e7d 0x1d8c36987650dda 0x28c0468383024e)) (q (w 0x22e40ac80bd0436 0x49e61c87dc817b 0x2f221c1c9e70ec9 0x2f6400381d1157e) (w 0x6bc52d879f0952 0xe7616f88b502d2 0x164c53243d98046 0x1bd431383290216)))) (q (q (q (w 0x1ed43d887bf0ec2 0x2122194c4ef0f66 0x203417d88370a16 0x1f0c3ec87dd1166) (w 0x278c1ec832913d6 0x2f404682df116a 0x1ac217dc4270146 0xffc20483fd01c2)) (q (w 0x1dac4b1895f077e 0xbec3b1876f0eca 0x278c0b483390652 0x28c05e82df116a) (w 0xbee0118427011a 0x240c4b78b1f000d 0x5a41ce80810c52 0x1be2194c2df116a))) (q (q (w 0x2daa19ccbdd18a6 0x278c17d885f0652 0x2f405182df116a 0xb7c57942fb811a) (w 0x2f405182fb0046 0x131205ec8b9011a 0x11c2228389072a 0x25bc2608ab485f7)) (q (w 0xe761f183c68653 0x140c31484b90045 0x2e5c4a883ef07e6 0xe7452b82d905ba) (w 0x29da1cecb8d0a42 0x25445cb83c785ba 0xe7420a8b7b16d6 0x2f429080a3171a)))))) (q (q (q (q (q (w 0x221a1cec8b9011a 0xadc4a883d987de 0xb741c484c9172e 0x295c222856905b2) (w 0xf8c28c43dd8a42 0x132c238851d07ba 0x1484051839d0436 0x2daa10dc08d017a)) (q (w 0xe7616f8a8d14ea 0x136c26088df1045 0x11041ad839d0996 0x10fc2d982df116a) (w 0x28c05e821b0882 0x180420f40a3811a 0x16c42c40bd86d2 0x2fc4339421b8b3a))) (q (q (w 0x6b454a894907f6 0x2e042b386c086b7 0x26c21cec22b1182 0x39409143dd8456) (w 0x20541ce81e707ba 0x2e340d88b5906b6 0xcac22283950a3a 0x167410d812283cf)) (q (w 0x18a462389830422 0x28c09b808d03ce 0x19b443b8b6a83cf 0x4dc11581e705be) (w 0x2a1a0f3c0a3011a 0x126c0ad861f16ce 0x115c3c083b312aa 0x109c36a82fb14a2)))) (q (q (q (w 0x1ddc3bc81e7011a 0x1bbc0b08b110f0e 0x1d42108c02d0ef6 0x207c2678be30932) (w 0x23419b882916b2 0xb43bd87770146 0x8141168b7886b7 0x115c240819d04f2)) (q (w 0x133c3328a0d17e2 0x18cc47a899b10da 0x126c30f86250d26 0x278c1ad878112aa) (w 0x1bbc0b082110882 0x1dfc3bb87870ef6 0x28c046802d084e 0xb74251421183ce))) (q (q (w 0x25240d3894486b7 0x20540f18b9717e2 0xe541c483170992 0x2e3417d8a51088a) (w 0x234051835b0656 0x69c19482a285f7 0x39c5598949170a 0xb7c405866d10b2)) (q (w 0x79c10882fb0882 0xff20d3c0a3011a 0x2c4418141e7882e 0xb743218aec8423) (w 0x6c40c1821b05b2 0x148458d83cb14be 0x239425f88ba8363 0x2c6c0d8862906b6))))) (q (q (q (q (w 0x4dc2908a5f0456 0x23604680a3034e 0x217442180cd17ad 0xc3c49782f10147) (w 0x3c00989570e1e 0x142c28482090012 0x1eac18a83130a06 0x1dd404c85030a42)) (q (w 0xb404683150626 0x21dc072817e805b 0x114382408d84f2 0x9ec1048904808b) (w 0x2660d68a4b04f2 0x2d7c5778a8304e9 0x6845428276826f 0x2e8c4174137826e))) (q (q (w 0x6c618a8bf8834f 0x2542050c07b0141 0x10ec36a42fb8a46 0xc5e3bc87770f06) (w 0x2c0a194c0270371 0x8a0a7c14f1026 0x18c09f42018402 0x100c20380c68657)) (q (w 0xe26127829a86b7 0x8a1cec42909ad 0xf76181827b0c1e 0xbae14782eb0aa5) (w 0x114a10fc21f0cb9 0x2a2a1f1c3ab0856 0x235453443e98a5e 0x10ee0878150883f)))) (q (q (q (w 0x115221fc0cf0b01 0x252220c8070c3e 0x5521aac10106aa 0xb242e844459062) (w 0x11262e785f0888f 0x108a23fc38706e9 0x20c49b44a3912a 0x12ee03f89028953)) (q (w 0x9d225fc1ad092d 0x1dc5b244c9851a 0x154c125856e8a3b 0x7cc04a45238a5e) (w 0x14be309842483e7 0x151e006800715b9 0x92c4a881ed1489 0xa5c52245638aa6))) (q (q (w 0x82415a45678532 0x161e19783a68ad3 0x5422c9c7290745 0x14bc17b45958216) (w 0x226c159452f823a 0x1dec36786dc8b33 0x25640a787788b67 0x1af4475870a829f)) (q (w 0xe1c50645bf8eca 0xa843414387898a 0x171e0ae870a8b8b 0x17c614981a1156d) (w 0x18063d88b410eed 0x13e2307c2df0575 0x10d413845c58b8a 0x19ec49282068c27))))))) (q (q (q (q (q (q (w 0x81e3e08bb90c8a 0x1572311c28110b9 0x2c444c4455d933e 0x1e8c4b985f88c67) (w 0x262231ec009001e 0x91428344f789ee 0x7545e5464384a6 0x20401a80928cbb)) (q (w 0x19a64a189b48127 0x257a337c27b0dd1 0x2a6c18b467787fe 0x1be414886f68cf3) (w 0xa4636686f50dde 0xe262a783890aa9 0x157233dc9331369 0x2d9c132455d89a2))) (q (q (w 0x1b3e08589908d83 0x1b4e0fa8a8f1389 0xca6101832903fd 0x21144da470983a2) (w 0x10b44aa470b8902 0x15f604e857c8e2f 0xc0c130826505a2 0x1ca62b985e50b9a)) (q (w 0x98413282390af9 0x15cc2f285cd0606 0x1cfe0ef821c8afb 0xfa23a3c49b109d) (w 0x7ec53a43e9832a 0x19a61b486688e93 0x29ca3a6c8330ded 0x10923a8c2db05ae)))) (q (q (q (w 0x1dc0a8477386d2 0xf4402589068eeb 0xdec4df89b9013e 0x16240a880170c2e) (w 0xd140878991105e 0x28a23ccc62712be 0x19ec25e47ef88be 0x19ee1418786897b)) (q (w 0x1b3436d89b90da9 0x202e5b382669003 0x20363b288b304c5 0xa942d982c71095) (w 0x84c4d348158dba 0x20a645189fc903f 0xc2418684b70f41 0xac416285ae9057))) (q (q (w 0x35c03c820b0afe 0x214c4c8815101aa 0x15ea41dc5730b16 0x5345a482b1058a) (w 0x217459c8b729093 0x162c10588491322 0x43c370420b8ae6 0xbe617c80ac821f)) (q (w 0x212617780d31121 0x2b2201cc0390209 0x7fc011484b82d6 0x15bc4bc89fe909b) (w 0x21ae444845290ab 0x1fc5198463154d 0x40a43dc92b03be 0x11fa43fc105010e))))) (q (q (q (q (w 0x47c09e447f80b2 0x1f7c53487c0910f 0x226e1378056912b 0x2c44419815d1849) (w 0x8a403b80cd0bda 0x9bc10282a68453 0xda425e42298452 0x9ac3248228854f)) (q (w 0x23ec1c3422996d6 0x228e47387d68c93 0x8a245ac42f0c4d 0xf7c1e642299136) (w 0x8a61148b6a87bf 0x125a44dc0771065 0xf7c2a948bb87f6 0x2b5437c43df8ea6))) (q (q (w 0x217c090832a8ea7 0x1f52090c15702b2 0x299434c432b8dfa 0x55c045885e8dfb) (w 0x16c62d88b6a91ab 0x10231dc1e30c75 0x131a032c00300ca 0x91426444c783be)) (q (w 0x239e5b1845291bf 0xda42c948f18abe 0x20c417b48fb8fb2 0x15a60e48568920f) (w 0x8a484c1d10045 0x2912485c0771206 0x111248ac1bb1202 0x68456142f985f2)))) (q (q (q (w 0x21840a5444594e6 0x122c2cb48619322 0x8a61148276922f 0x22f248cc1ab0045) (w 0x252c0f6891515da 0x22f612581bb0456 0x1bdc36686130e0d 0x17742ef880702a2)) (q (w 0x22f42ce45df8606 0x1676115827504f2 0x2552309c1951511 0x8a413948bd884e) (w 0xecc30889548453 0x245623a8b3c8c23 0x140a48fc91902f9 0xa3406d49258a42))) (q (q (w 0x10ee177843a81b7 0xb322e3c2f10b8d 0x1b4c26342cd886a 0x1960c78064886b) (w 0x1ce2369c2ef1121 0x2c441a54739882a 0x66e0cd85468697 0x2fea0bbc1770b51)) (q (w 0x2c442b940b7816e 0x16a6177881c8a8f 0x11ba31ec0130c79 0x63c60c446f815a) (w 0x22464b887c2903b 0x178a34dcb110d35 0xbbc04c45e385de 0xbbe17787988133)))))) (q (q (q (q (q (w 0x25322b1cb130ac5 0xbcc4e14799851e 0xaae21682aa85e7 0x2bb24a0c0290409) (w 0x4224a1c2dd05b2 0x107c0a9494582de 0x1f5c45985d8883f 0x252e14186ec928f)) (q (w 0x18ac41385e513c1 0x15ba413c0430766 0x24542b849439286 0x22e0b5808a929b) (w 0x253e03688210201 0xd415e808b0266 0x54403b869702d6 0x10f2099c0e10f22))) (q (q (w 0xd9e4d0840106ce 0x256603b8c070045 0x11d43f3802d0ad5 0x29ac006496f88ee) (w 0xd4448b400d94c2 0x1f6c451870a922f 0x5c4039470b8fae 0x39c072818a92e3)) (q (w 0xc5e18b86ee92e7 0x1b7436c8c050085 0xb1e16182c71696 0x9ec2848c030c51) (w 0x178c181820907f2 0x2c4401682c70562 0xf7431442c782b2 0x2fac3a7895b0c7a)))) (q (q (q (w 0xb1c47b88db189a 0x234445785dd0c3e 0x167c40385891132 0xa4433c8ac1159e) (w 0xb1e5b581591622 0x191a31eca030e09 0x1b345ef842f015a 0x24aa056c6f70df2)) (q (w 0x248c101474f9246 0x296c59981809133 0x259c22f83cb0a0a 0x1d3c553495b8362) (w 0x6340f08ada8e9f 0x14a42508b170796 0x296c53581950a56 0x2c542c744a188be))) (q (q (w 0x75421a8a910fde 0x259e22f800d1802 0x179e16485e70c39 0x283231dc63b154d) (w 0x19fc011497589ca 0x28a4491820312f3 0x283402384e503e2 0xff2272c719064e)) (q (w 0x50407749238052 0x18f438340ef82ae 0x18f635486f70df2 0x25ee35d80d30ec5) (w 0x25f636580d30ee1 0x263651485c9057d 0x1ffc36585450ee1 0x15143b1498f8fbe))))) (q (q (q (q (w 0x151621686bb0f9e 0x1f7414280d310b9 0x15143b289a58d7a 0xa449445458ea6) (w 0x26be07083fd1253 0x21724d8c1dd14e9 0x26fe3ff87710506 0xb543b1880b0e99)) (q (w 0x19c4090880d137e 0x22e42b985cd106e 0xff44d880cd0586 0x2dac4d7833d0302) (w 0x1af2090c0b70412 0x263a16ac76511e6 0x22e441b86670a8a 0x1d364d286f88a8b))) (q (q (w 0x1d92405cbdd17cd 0x1514405874d8e9a 0x290441b861f0242 0x824190802d1172) (w 0x140c1f5850b0e5a 0x1c6405b80470792 0x52a090c3db064a 0x1f0c3bd82c9023a)) (q (w 0x210a405c6f90fbe 0x1aec54c880d8516 0x1b2c5f2880c931f 0x2f9c5ae898f085a) (w 0x2c445ee88370c3e 0xff4494833c901b 0x202c4068b6b01c6 0xf6c19281210456)))) (q (q (q (w 0x142c38c82090e5a 0x48602383c90a06 0x20360d680570301 0x296c38c8321188e) (w 0xa724c7c12116d6 0x814041887f0386 0xbbc372429d8922 0x1eb439d87ed0f12)) (q (w 0x236c62142ef8fa2 0xa44179c2ef05e6 0x55c0b588f7008a 0x2a040828103007e) (w 0x2c057829d034a 0x2dac52d898f1482 0x1c6410483db064a 0xf2428183eb0e5a))) (q (q (w 0xa76090804709ca 0x15141edc83f17cd 0x142c39687190412 0x2c4402383c90a06) (w 0x313214ec29d17ba 0x51a1f5c70717da 0x146094812500a2 0x1e1a2a2cbc50281)) (q (w 0x203241fc6b30516 0xa74623802314b6 0x48438c83211622 0x11c38c82091016) (w 0x2036161855c853b 0x296c48686dd02d2 0x1ecc4178b6b0c2e 0x1be43ef87d90f86))))))))) (q (q (q (q (q (q (q (q (w 0xf24281850b0642 0x8ac45c812109ca 0x263e0238719053a 0x8ac45c8163136d) (w 0x2cc20b1c86f03ba 0x5a416189a58506 0x1ffc3b88bcd0dca 0x58c3e087070ff2)) (q (w 0x8ac45c882f0c2e 0x1f4440689b082c7 0x296c43781630f96 0x140c285872d0642) (w 0x22e409084e50792 0x11c38c829d0456 0x8ac45c8023131e 0x592023c719053a))) (q (q (w 0x2f9c30f88930476 0x256c0eb88f70cd6 0xfdc24b8a4f034a 0x14dc45c886f077e) (w 0x11cc0238b17133a 0x29e2090c22b17ba 0x42c42982030eea 0x2f9c1e98b110c56)) (q (w 0x2f7433a81d105ba 0x694470837e82c7 0xf6a0b1c16302cb 0x2f7423981630cfe) (w 0x102441341638242 0xcb43a78a528477 0x8ac239804712a6 0xcdc33e83fc853b)))) (q (q (q (w 0xb439a832d09fe 0xa14421432188e6 0x1ae41b4896c86ff 0x1d8a1e4c6bb0d8a) (w 0xdfc3b0876b01e2 0xb7c0b440f18812 0x1f3c21786e306ff 0x142c1e4802301e2)) (q (w 0x19cc19783f70a06 0x3a423983210646 0xa74588822f0456 0x58c0908bdd008e) (w 0xc4c18781e681e3 0x3a402380f1063a 0xff2078c22f0456 0x2e940d881218a92))) (q (q (w 0x140a0b1c313061e 0x13fc2a941218242 0x123c14d812107de 0x8bc11580e90686) (w 0xa7602b802283cf 0xfcc45c83890916 0xd0c0b1886f03ce 0x8bc11580e901e2)) (q (w 0x58e01f8c3a81e3 0xfec0eb8b910976 0x2dac5d2848f10de 0xd0c33a8415047a) (w 0xfc4a241e788e6 0x2dac0eb84bb1722 0x10b432843c98cea 0x1c743d784d10766))))) (q (q (q (q (w 0x152c1e480150e42 0x249428581e70932 0x105411e822f0a06 0x11cc1a18675086a) (w 0x58a0f3c0f116d6 0x21bc0eb84bb10ea 0x19d40f3831307f2 0x11c1a1823d082a)) (q (w 0x58e0788b6b08e6 0x2a045e983c71339 0x15c25d887502de 0x2dac023800f03ae) (w 0x2fcc43741e78cea 0x58c078847303ce 0x1a62078cb6b02ca 0x77451986750976))) (q (q (w 0x3c4392847316d6 0x296c4bc40f1845e 0x193421240f181e2 0x1bdc467836902c7) (w 0x242c44a41658dea 0x109430a888f0b7a 0x29fc085849906d2 0x79c2de87d083cf)) (q (w 0x260421041e78932 0x79c3e58bc3185a 0xdba0f3ca7f0216 0x1f042168421113a) (w 0x242c0a843c78f62 0x79c32c885302c2 0x141428588cb078e 0x123c53f810b02ca)))) (q (q (q (w 0x79e28483bf07ee 0xb7616e8ae70ae1 0xf262e481d90fdd 0xb6c4998b270575) (w 0xdc421288f70c2a 0x1f7c5d087d906d2 0x79a1e9c7c30f66 0xf241e982751172)) (q (w 0x42c16e85370a96 0x125c0df8af114fe 0xfe41fb850b091e 0x3c42848505077e) (w 0x3c62398047005a 0x4a452781d30b95 0x4743bb41e7975a 0x19421e4c6f50f62))) (q (q (w 0x2f21e9cbed16d2 0xf4c37b88cf0ea6 0x168a05eca650792 0x5941e381511562) (w 0xe6c267885f017a 0x18403b807f0776 0xc0348a4f153e 0x123c0df8af10932)) (q (w 0x23bc0c58865092e 0x232c28583bf14b6 0x14142a5827503ce 0x11c11e832d07f2) (w 0x11cc24781bf15e2 0xc4c1e583f7092e 0x8c01680f10a12 0x14142a5827510ca)))))) (q (q (q (q (q (w 0x14241fb848f07f2 0x754011406181e2 0x9d4432806116da 0xcb41fc85050a96) (w 0x6fc5788047047a 0xfdc24b8473091e 0x18607885090626 0x1a65b681d516d5)) (q (w 0x13b44fa83b10a29 0x10c430a88f51266 0x1f645708371084a 0x1f7c08e80691742) (w 0x1e4c3e187b30ef6 0xde403086f90fa6 0x13bc11e88cb065a 0xc4c0788479008e))) (q (q (w 0x1264282850b077e 0x11cc24781bf15e2 0x18628483f7092e 0x58a034c8ad16d5) (w 0x1dec3ec811d15c2 0x2f643286f90f86 0x2f020b1c11d0ee5 0x266c13f840109a6)) (q (w 0x1f3c3b185430a82 0xe744cd416582c6 0x5943d087cb1262 0x10ac2148b3683cf) (w 0x1efc300827f8a86 0x1ec43da871b0ec2 0x262446881e70f16 0x20dc32786831036)))) (q (q (q (w 0x1c1413f846e86f3 0x1b9c37d86f70dda 0x2cbc2fb427f8de2 0xda42a183b3066a) (w 0x1df43c187870eb6 0xde43bb87790e22 0x1a0c302881b04fe 0x126423c833f105e)) (q (w 0x2f42ab867310ca 0x1a41df83f7091e 0x2f1c2b8406987f2 0x163c034896709b6) (w 0x125c0df8af100c2 0x14141fb850b091e 0x3c4239802d0a12 0x1a6216862e80c3))) (q (q (w 0x2f624b81ad16d5 0x1841fb83cb0462 0x2fcc190423181e2 0x137c26d84b304de) (w 0x2daa13fc18f08e6 0x9fc2b881ed1142 0x9da13fc02d0a42 0x124424b854b07f6)) (q (w 0xfcc245855486f3 0xf1e090848e873b 0xde41378269073a 0x22ec13b43798a06) (w 0x9fc33a8bb30352 0x11cc02383790a6e 0x9fe118850300c2 0x21940f48a330045))))) (q (q (q (q (w 0x2b042cc8ace86f3 0x1ddc5f18a6687a7 0x2540ab89390ef6 0xe340e480770106) (w 0x1a3c466868506c6 0x15c4161805f070e 0xde458581c510ca 0x82433a81c5020a)) (q (w 0x17e24885211896 0x148402f818f0965 0x17e6258757065a 0x17c04ac1c30965) (w 0xb4248849707e6 0x2c0028473008e 0x9fc52080af0152 0x140c290806101e2))) (q (q (w 0x1fbc1bc405f8462 0xde60c781a503ca 0x244c1818809159d 0x20c148867910fe) (w 0x2a0449b815900ee 0x19cc2b883f30586 0xc8419188e909be 0xde433a81b31522)) (q (w 0x11c016852100be 0x2194625850308e6 0x2a45bf800b000a 0x8c413f8a41015e) (w 0x175202fc06101e2 0xc86157889110d6 0x1de43c482ab0f05 0xc8619087770ef6)))) (q (q (q (w 0x1e0c36a811106e1 0xdc63bb87790f12 0xdc456088db1209 0xde647b81590522) (w 0x15140a2816b0951 0xb414d837900e2 0xa6e13d81b310ca 0xa6c1bcc1d50fdd)) (q (w 0xc5a0d9c1b3073a 0x3bc47b832111b6 0x2240e481ed027e 0x21fc1cd81ff0752) (w 0x81403b808300de 0xddc432802d157e 0x8a037c8650046 0x12442a5806f06f2))) (q (q (w 0xcb41e383f30366 0x26741a1823d0cea 0x2dfc05480af00be 0x290443280050016) (w 0x140c285827f1896 0x3c403082090462 0x273202fc04708e6 0x187c31285ff11ea)) (q (w 0xd64506406192aa 0x10744bd406f80da 0x1964429815102a6 0xd8c26284cf1336) (w 0x25ec2168bec8113 0xecc044841f0b26 0x2be424877a8113 0x3c63e187650d7a))))))) (q (q (q (q (q (q (w 0x22645c87530112 0x1840d9c0f10df1 0xca2044c69b0112 0x222118c00d03aa) (w 0x32a044c63b0672 0x18213fcb91188a 0x18e43e0406196d2 0x2ddc53280610f62)) (q (w 0x41c0ab827f02d6 0x11c0448b0d020a 0x18ec62583191172 0x1a1456d805700ee) (w 0x8c40c781bf038a 0x12642a4854b1046 0x2102030c31900be 0xe34262408994ca))) (q (q (w 0x2240d9429b8732 0xa6c03b8339011e 0x27cc1c581d50c92 0x29ac2aa888507fe) (w 0x8c2044c63b1172 0x20f410243179546 0x155444280890822 0x6ca044c077062e)) (q (w 0xffc19c869b079e 0x18ec45c8555110a 0xf2c05b8508862f 0x51447b8626816f) (w 0xa6c05b80c90252 0x6cc1d989750646 0xa6419c82e70d36 0x2b6c0f083170a9a)))) (q (q (q (w 0x312c0448231031e 0x17c023802d0c76 0x18401183191172 0x18ec01140619172) (w 0x22e4030853716aa 0x239c3ef4061808e 0x201c457861f0ab6 0x2fd40a840898b3e)) (q (w 0x2c4441840b7959e 0x27dc603800c8537 0x2b414d80b700ee 0x2dac31d80611622) (w 0xc662e48128862f 0x512190c65d05cd 0x1be2a2817100de 0x32403780ef062d))) (q (q (w 0x311c18c8047005a 0x1845b5863b0642 0x75444c8a2880df 0x38c4f6800d062f) (w 0x1860308b6b00de 0x1be1e5822f0a11 0x8a18cc8db07a5 0x2c444ee8321888a)) (q (w 0xd0e0308193031e 0x2c4414988730641 0x3ba1acc193031e 0x2daa077c15700a2) (w 0x18644ab43798342 0x14241358342870f 0x9da135c37907f2 0x1841bc826b06b2))))) (q (q (q (q (w 0x814014818a84d7 0xff4187802300ae 0x140c4ce86750a9a 0x2c44623804711da) (w 0xd0e13b827904d6 0x1dc0408971058d 0x15c102818b0252 0x32433a8023005a)) (q (w 0x146414a8b130646 0x311c030805f008e 0xc4c13b826b1622 0xe1c1a181db07de) (w 0xd84428418b84f2 0x7c1dd819703b7 0x60404081e903de 0x8140ff8a5506ee))) (q (q (w 0x62c2578b6b00ae 0xd0c18983ef07ee 0x18402f8047005a 0x9e41c3826b188e) (w 0x15602a81288317 0x514094805b0402 0x4a4039405b9622 0x1ac033807102e2)) (q (w 0x16c0f6884c80cf 0xe1c588802d00ce 0x23b433a8c470192 0x11c1fc850904d6) (w 0xb1a02dc18b01c6 0x38c02d80231686 0x2c4403083870316 0x9bc1fc850880b7)))) (q (q (q (w 0x6ac455817c80e3 0x1424578831316d6 0x16c1358c47117e 0x1ce03082c700ee) (w 0x194c55e836912c9 0x2e2445589990e7a 0xefc40580230356 0xb1c03b8b110626)) (q (w 0x1c4a0c5c2690412 0x1c8438e8015059a 0x7240e985f90f5e 0x19d401181ab0406) (w 0x1dc039818b11da 0x2c446238061058e 0x2e52039c05b04d6 0x1054442835f09fe))) (q (q (w 0x14dc14a87390a2e 0x6ac038805f008e 0x16320c5c05b16d6 0x1f43298abd11b6) (w 0x2d840e989990e7a 0xefc1f7810302de 0x1414281817d04d2 0x2dac0d5818b0362)) (q (w 0x11c47b80cb00e6 0x1c41358c4700c2 0x274c03e407380b6 0x8240e481d30e7a) (w 0x10b43a387c88317 0x1fe41b4852e8403 0x1f0438387d10f12 0x258c30086f484df)))))) (q (q (q (q (q (w 0xb1e5888697085a 0x1c043e585e70f05 0x217c13782c7059b 0x62c101807700fe) (w 0x5f410483bf1016 0x1840d885050a06 0x2dac0d5826b188e 0x31241fe418b80b6)) (q (w 0x145c20a888509fe 0x6ac0c58537052a 0x1c402f804716d6 0x15449b418b80b6) (w 0x4a2137c1470a8a 0x24dc101814503a6 0x17b42f38712858f 0x1fc39287af0e42))) (q (q (w 0x19c163434380ee 0x2c4c1f788ec86b3 0x5c41a1835886f3 0x8c03381ab04de) (w 0xb41bc8af100cf 0x1cc02d826b1622 0x311c023818b0192 0x19e588806684df)) (q (w 0x194c3f582c900d1 0x19c39e898b00fa 0x9bc2c782091016 0xb4039818b0192) (w 0x9ac5888c47008e 0x75c48f406780b6 0x2ae40db40699622 0x2bc403481231752)))) (q (q (q (w 0x255c2ce84770626 0x1c403389830456 0x17c623826b00b6 0x19e49b8a7680b7) (w 0x236c2298c510c41 0xa441b88ac1102a 0xea41dd808b11ee 0x7c40f788d503b6)) (q (w 0x63c45c83290392 0x9ec0c78389032e 0x3142034c02d0aaa 0xdc43108ac111b6) (w 0x299447b80ad08a6 0xb406481b3058e 0xca40f7808f11aa 0xfbc034859706ae))) (q (q (w 0x14dc0028a41077e 0xddc0338b550a16 0x6d4004802f0006 0x84013804700c2) (w 0x63c02f805b0372 0x1f645c862680e7 0x2ddc532808b96d2 0x1cc01c810704fe)) (q (w 0xca40f788d5011e 0x1a42cb83570a96 0x1452083bf07de 0x19c5aa850b0a6e) (w 0xbc00183770056 0x6e40048021004e 0x18402d818f036a 0xc6a010c04700be))))) (q (q (q (q (w 0x120c240834108d2 0x15c5b5402f900a 0x2dda034c02100cf 0xe4083827f0116) (w 0x814034808301c2 0x152c2a4802116d6 0x11c02d8b550a6e 0x17c0c784b106be)) (q (w 0x1b2c42786c48073 0xf2c09040699172 0x2041948ae9161a 0x2dac01c820500fe) (w 0x17c258835100d2 0x312c010818f00c2 0x11c02d8b550a6e 0x21243b840398932))) (q (q (w 0x2f0c42787d10f12 0x3ac0d9807d0ea6 0x16c45c80610072 0x2dfc02a40398932) (w 0x16602c837680d3 0x22bc30f88f109a9 0x1ce2cf88070112 0x236c039851d016d)) (q (w 0x56447b829106e2 0x142c01088b900c2 0x20ca03ec05b16aa 0x2c041408992f6) (w 0x1514064808b800a 0x2a4284412182e2 0xd0c0f683cb028a 0xb4035808103fe)))) (q (q (q (w 0x29945bb418b80d2 0x51407c88850072 0x7fc0f681ef0286 0x1a40c5885f0242) (w 0x14dc010802d040a 0x1f4023805b16aa 0x3240548c448043 0x22e401080228073)) (q (w 0x1d4c313402180b6 0xba43e8407d9172 0x48606989908193 0x2daa0c5c7650d7a) (w 0x17c0c780210e12 0x4c415e402180b6 0x41427f827f0272 0x159c1fe89510c0e))) (q (q (w 0x11c1bc841514e6 0x19a20dac0e116d6 0x1f0c3d987d909aa 0x1f040648894836f) (w 0x1f3c100853a83b7 0x1a5434f83a306d2 0x18140db8a6503b6 0x7c01481b5105e)) (q (w 0x15c03b81c90106 0x18402f820503fe 0x2dac010805b1172 0xda40a483a2803f) (w 0x2da434b862715a2 0x20bc302898911a2 0x52634f88b90d1a 0x8140ff80811185)))))))) (q (q (q (q (q (q (w 0x20cc20a89c6836b 0x30ac189830f162e 0x2ab403b80810312 0x2dac45c820500ae) (w 0x23b433a850884d7 0x2af41b48965077e 0x9ac4cc873d0ca6 0x1845b5801f036a)) (q (w 0x1bc010805b1172 0x1c3c0af8a62803f 0x2ab403b80810d5a 0x8c45c820500ae) (w 0x16c00f806f1172 0x29945b4862682bf 0x16c45c815f160a 0x6d4011401f803e))) (q (q (w 0x16c45c801f0d32 0x2abc101401f80de 0x1e5442f8b6b0346 0x22cc51c88b082bf) (w 0x1f4c0ce84ef0e52 0x7240af87650e46 0x2bfc3ef81bb036e 0xc6a0afc2a51172)) (q (w 0x1ca410081b58502 0xf3c1d985bd093a 0x1f143d887c90ec6 0x10dc21c882b0e3e) (w 0x262431f84d1085a 0x6d2100c8370c9e 0x10a42be83310506 0xf3c1d983e3153a)))) (q (q (q (w 0x1eb439d87ed0ee2 0x8043e087f30fa2 0x20bc44486051786 0xedc1eb8994836b) (w 0x1f041b78beb076a 0x257c3c587b50e36 0x22bc0da895508a6 0x13bc41788891312)) (q (w 0x6d60ce82a51172 0x2bec0a48aad16d5 0x57c0da81610dea 0x18402f806f003e) (w 0xce200fc02100b6 0x2bc40df81bb110a 0x243c30383428293 0xec14c8415040a))) (q (q (w 0xce442f815916d6 0x10b45fb415f82ae 0x6d64cc873d0ca6 0xdba0a4c14902bd) (w 0x26143e4415f92aa 0x15743bc82cb1782 0x10b421b843909a2 0x22bc327815f1786)) (q (w 0x20bc4c488371112 0x1dc45f6883a82bf 0x1eb439d87ed0f12 0x22e40af87c10e0e) (w 0x52645c81b50292 0x1f643bd82c90ab9 0x14dc45c81490fbe 0x7c5aa850b08ee))))) (q (q (q (q (w 0x11c030805b0042 0xa8c5c5401f80be 0x8407182788043 0xc82010caf10cea) (w 0x2c44277801f12de 0x38c4f6405b831e 0xfbc17a406196d6 0x1a040fa86748293)) (q (w 0x178a0afc8cb1696 0x19e405b8ac10b12 0x80c0ff807700e2 0x7b40ac8b6b0522) (w 0x1c658882c305c6 0x29a44aa83670085 0x1f0c3e587b10f9e 0x181444482f70876))) (q (q (w 0x2b2a0dac82f0b12 0x1bdc37c870115f6 0xecc56542018dea 0x1de43c1877704d7) (w 0x50c0ac426f8ef6 0x9bc0da82a382ae 0x2c4403b80690402 0x2da034cb110e2a)) (q (w 0x7dc03441b59062 0x840388571122a 0x13bc4b7805b02be 0x86016801f0aae) (w 0x80202dc3f91351 0x15c403b82e3016e 0x7fa034cabf040a 0x1a6005806903d2)))) (q (q (q (w 0x9843b485d90edd 0x2f740118069033a 0x2dfc05c82090e9a 0x20bc2c4802d0796) (w 0xe402d85730b9a 0x206c2858913008e 0x1484432805f0d06 0x16e00f802116aa)) (q (w 0x206c42188110a85 0x212436440698d06 0x1a43b787050f9e 0x1a0c40d8bd10366) (w 0xb5437c407190ca 0x1c40778bdd0586 0xb401c891300b6 0x15cc2f2850b008e))) (q (q (w 0x7c5aa852100be 0x1f7201cc02110ca 0x290c341405b928e 0x3bc0b0894a81df) (w 0x206c02d885b024e 0x29020f4c8650d06 0x5941df8609012e 0x266c236838509ae)) (q (w 0x79a0b2c4ef12aa 0xba0b2c1650616 0x26841d287f116ce 0x266c1c281650682) (w 0x206c302898911a2 0x20dc32786830c6a 0x25541e783d50766 0xc6a017c82f1112)))))) (w 0x5963d487cf07c6 0x79e235853f0692 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,23576488605835282509545478),(3,1026919682631073927),(6,129204697268392),(8,1026919682631073939),(10,1053922586415644778),(13,161635054706711),(15,138554774405300),(16,8966171586392944468148),(17,1425470),(22,1990877),(23,102033486674276319650081888992890503325146144418496409690926473240),(25,138551150198940),(28,8966171586392944443544),(32,50780788066544879878111366),(33,1585320401054588960),(34,76171477058537498595442720),(35,133605831123124),(40,66497856892333821424468114),(41,684613670324084766),(42,102264984453263),(43,11745411211),(44,15705137295),(45,13873068562593222656096),(47,133606166773940),(48,12282306713),(50,6383294109016499798155),(51,1360011),(52,69518842983038918345605176),(55,133605830910099),(56,614087779583184991650314649632),(57,86749725770268883552796704),(62,9297978721613478363166),(68,55011733008022088624365582),(69,9866182799),(70,58639654561377445085495434),(73,7674633752569162375303),(74,9150634526281876054182),(76,571983612963129055019895357466),(80,18943101413719356199588435142595698698),(81,519994662792565157084885606450),(82,534854176828936409132123234440),(83,8117414157133615882380),(86,10470227998),(87,56218592796800213665964057),(88,116010826260627),(91,86445058993837034822688782),(93,69289822828910869351608530264234631194),(94,127008761233591),(95,13356465095207786602575),(99,15052993570294320398402),(100,1135035757279961163),(109,100617461899411),(119,544999333498961976),(120,6863008534121461055519),(135,8928926755893415239707),(137,138548934721597),(144,2287643980713756409881),(146,12483526811),(147,16643981345),(150,7158178969948368552070),(151,309514329630138465305336471574),(153,26126884308165936393533867258400043554735260950554),(155,68915671624572380950904982),(157,708157923130096676960009969678),(164,9335174013615208849577),(165,32989308665882),(167,86445058993837034822688790),(172,1277985),(173,29319808793398229755731982),(175,626472924476817994562544238760),(177,104576031409769848825667615),(178,479158781126687458714284016657130338910232),(180,73449401725068867697614982),(185,80273610948643),(187,477436539572674570),(190,873790146729820294),(191,873792345753075846),(192,873796743799586950),(193,124804368777350),(195,37480390031619712922959900),(196,873791246241448070),(197,55011733035043686388588570),(198,873797843311214726),(205,8412526041763293757582),(207,161635054706694),(211,3357586662186302021646),(216,16376553667),(217,837769596450373664),(218,6862891391048831197198),(219,1135035755400773674),(220,1035927981128999046),(229,13355924648406880313355),(230,163831125205002),(231,11585897409256698110002),(235,8412557569709195894923),(237,1504340829711335438),(242,837765199746654346),(243,58491062112114732006986952980490879000),(244,9150620990741028962337),(245,1053944579064422538),(249,7674696810111240904840),(254,4612231017210392854588),(259,1069656364903122776641558560846),(261,136123914156996099916325082968517188337670),(264,175925887434784),(268,11289920813158069854226),(269,1094478076094898315),(270,792340264944765192415224463392),(271,101167352160403),(276,102816686727334),(280,8671005642625423630504),(281,1103514961828012178),(282,1089973376486105234),(285,5131994359914743252090901558984729),(286,136904701657289),(299,16242262243),(309,3948040130970780155918),(312,1032515441575152628765896966170),(319,74055672586945935891988629),(328,1053944577855324190),(333,287),(334,11141210174),(335,136351858475160),(336,3449203),(337,990895282450432033),(339,3948044634570407526442),(341,69820078250701754777329724),(342,1139547610359202005),(343,1414163272303001642),(344,1414163272303001626),(345,1414163272302936090),(346,1414162721943142426),(358,73450877455553475715538958),(359,15533252951300259635238),(366,1139531664554606765),(373,1121515066753458342),(375,623978000606386389489444716575),(377,623978000606372878690562605087),(378,9335174016363987919017),(379,10551947470165694996494),(380,247715023680618510),(381,1121529912375287977),(386,80273610948675),(395,129207784300717),(396,76168082285608105293373454),(397,297135835857880420980431011864),(404,1035927981598785704),(405,1876001),(410,100957333674368742474727496),(412,1245217),(414,126457260597382),(417,623995228906350252900345831558),(419,13208332681419164295238),(421,10552240221736747139086),(423,7416487435122425118868),(426,37887480772761607317813633261193232520),(429,123314123386405014953541657),(430,977391632407404710),(434,136126905264829674339568645238185835814927),(437,52895891710510119625957409),(439,14020579407059326042190),(442,13691871370),(445,3579078220201102409754),(447,76473524082046261934661766),(449,12214255649),(453,129207784546474),(456,921139219441970303187357958226),(457,51989713904173907562283144),(459,127248408177052279909048358),(477,1712272),(478,1103484724587069579),(480,1842040973782655010),(482,1522266157712302098),(484,12482887707),(486,133055135768722),(487,436897547668668448),(492,1139547611231625394),(494,96722588838731324974399520),(495,1121529362283692178),(497,12986944727088460570656),(499,455616342022563348727372857480),(500,1139547610627408053),(501,12766281934768450797660),(502,73752592536779443454320793),(504,1022419930287661190),(542,37480131907821365445066780),(543,1012654900665982928595003195398),(544,1292586425275514912),(546,70730573000523566361731244),(547,68723436503066),(548,69822624261714782268383377),(550,1139544311555596466),(557,194620672491619),(558,1504255607157866510),(560,6383294111765278867592),(561,16242229475),(562,134706416558269),(567,128649035137054),(573,1121529912375042229),(575,14027415695),(585,139101979648157),(591,299613227610234533880162320418),(592,74962440815207044082999471),(593,1589821252104175642),(597,136905573867689),(598,136355080093896),(604,1121523314097250473),(605,842269349196734603),(606,481939041164967978),(607,1040455772025577647),(611,1062978719843836079),(612,824258249557745814),(613,9335174031210683580598),(618,138554169466976),(624,138554371817644),(625,130307833036972),(629,4464548963384239259680),(632,139104597278893),(635,522480784197009458),(651,136901480038553),(653,297140974714950986839901093940),(654,11140579343),(655,921139219441970303187357696050),(657,1139547609688113333),(662,626472924144776597936163848386),(664,9150688575525389566132),(665,1117027414004367540),(666,76171514204267911373553831),(667,1135043461982617780),(674,623988277582909994478114914452),(675,432),(680,1139547611231748280),(686,563013732276879420),(689,1121530462130905259),(691,9187505471138766872729),(692,1414228700761120794),(697,3539006),(698,14351864145614343323654),(699,1860046026913366058),(700,14499438098204019736582),(701,213311967100962),(703,14942159955973048975366),(704,15089733908562725388294),(705,224856839192610),(706,3449143),(707,1504311682250915854),(708,3514655),(709,3547451),(713,198094285300995596590237564942),(714,10552235702191114149902),(717,702614874358480958),(722,136905573728409),(723,58639839069355527435075730),(724,68726725247035),(725,3187015),(726,3186983),(727,222108060123170),(728,103366643728523),(729,96720928460580076518834208),(731,14647165200672710262850),(734,13577366647034503503951),(735,450657328015085968661913272351),(736,14315123807345938333762),(738,517967838720802866),(739,270246216292581401),(740,129207784136843),(741,873794546387083410),(742,3547447),(743,127005338247303),(744,32989308600346),(745,1418692713071067178),(747,14020088512500852293692),(748,1693419988130259000),(749,80273610948709),(751,41875610933512341732609801888895025166),(753,129361814882669232803545114),(754,3547457),(755,73446855664506345344983054),(756,1121529911972421813),(757,14942313105852063088706),(758,80273610948638),(759,1035908187906162790),(760,1121502972125503657),(761,1089951383434608754),(762,14462490561363849658374),(765,1116972981198831736),(766,414381199000584218),(767,3383631),(768,6862603171670883024927),(769,2744382),(770,3514703),(771,7969822195093433688199),(772,34458075586179676921987090),(775,1139513522008703133),(776,33618462758565869224769850031196361268526391509024),(777,9335142475223409205418),(779,3514715),(781,1630361895557636173),(782,10551974509357457203214),(785,279253416822382614),(787,436899746759032864),(788,15705358563),(790,1121523865060974759),(793,416),(794,3449191),(795,11585073225236054728730),(796,4612122917624391122976),(798,9298275989424246620190),(799,3416427),(800,32342381650910976496230442),(801,133604757184693),(803,436899745550827550),(805,2454453842597533747582325095989266),(806,2842686),(810,1103484725191131290),(811,37782916796576828322414617),(813,11437499272096421175334),(818,129758144094347),(820,3984978655114472964138),(822,73449401725068868234485894),(823,101708986810400),(825,9150625517433353994438),(826,1026919683100868776),(827,977334451627868192),(828,579412159191833454971675992078),(829,1116994966062047287),(832,1139547611231781084),(833,3440702),(834,128104850071694),(835,102261091418145),(836,544992185666748472),(855,30226724537062932370325538),(864,11437260579666835718159),(871,698092029250625558),(872,15975290227836303171606),(873,409860003831472150),(875,9298001285247925452954),(879,842259452384034894),(884,34088887451680),(885,846779546430816403),(894,1179729),(901,73148646198796656482697254),(903,819735405792378934),(905,837749804301860922),(906,11409670206),(907,12987070831177367150624),(910,80273610948686),(912,80273610948698),(914,80273610948704),(920,11806353090426855424025),(926,1135006073687965820),(927,792352656692724705340506439712),(928,1094477525197996179),(930,1040432681274720431),(932,7158183480145334296719),(933,1099011913835520147),(935,129207784399023),(936,8412566580757211185309),(937,16912195614),(940,36574286156395326617550880),(953,12765628834200420999194),(972,9335174024060367970472),(973,37782879880570134352855066),(975,1053969871388590215),(983,1134987379708313724),(1015,1094503917570834570),(1024,12765984654305782218780),(1025,1504255607157899334),(1027,3383583),(1029,138550948134962),(1031,1117019161626460249),(1033,10551947470165694996502),(1035,106394770402076797124223008),(1036,102816283074587),(1037,3449209),(1038,52896887902249042893193350),(1039,517946396431958042),(1040,1026940025743884441),(1042,36573806509514864780902425),(1044,1400688207548842016),(1046,436899747296043070),(1047,3506238),(1048,2351166),(1049,279240771163570190),(1050,3383355),(1051,3383358),(1052,3088446),(1053,16616952421096962606098820496326123546),(1054,109962371203209),(1055,1116994972370288697),(1056,436897547735777312),(1057,544999332492329016),(1058,3481959),(1059,824256599686439062),(1060,3357573164031870754841),(1061,65289410557456870878118033),(1065,3547423),(1066,76473487305652255388516522),(1067,828762948495417479),(1068,1094478076094898346),(1070,279253966913945622),(1071,1179681),(1072,455617245100933824002987909146),(1073,108205613165563492789141574),(1074,12483739711),(1075,8929066404873044705419),(1076,1103511113872875695),(1078,1523886),(1079,8965991420966902775942),(1080,1396182408629731366),(1082,116560246309013),(1083,100617260753031),(1084,10551974489564368805902),(1085,8929282580403937681553),(1086,139104596893867),(1087,65288783350142316842197135),(1088,54104042550654686162403359),(1089,1044962122311065775),(1090,136904768422041),(1091,56826413324833400558870668),(1092,3514721),(1093,8929066404872709161106),(1094,1445708812874547232),(1095,3481935),(1097,3383643),(1099,27808651527886044909617183),(1101,644048833722179606),(1103,30226244885683271100694562),(1104,127005875364010),(1105,1053968764360220768),(1106,15385638468512222232635),(1107,16980418780),(1108,16926990841650492131688462),(1110,1040432131183337622),(1112,9187573042176412975271),(1113,136351656443961),(1114,3579078221850369851421),(1115,480377561656164984347566645382),(1117,127008760971415),(1118,1585388571379490848),(1120,103366643826827),(1122,129205167055014),(1123,1062978718233223343),(1124,12214599743),(1127,133606165790750),(1128,3416411),(1129,1139547611231748312),(1130,78074721927201),(1131,1044962120432017583),(1132,134156727500951),(1133,138548934582331),(1134,842269348726947979),(1135,851280947034923158),(1137,1121523315305160857),(1138,1121521114201645228),(1141,85768349671451),(1145,1441184869798633497),(1147,16912711773),(1148,129206173802669),(1149,38881866213360008423993362481731026958),(1150,3383659),(1151,1711436585058926652),(1152,102816753819802),(1153,102816082665614),(1155,3357586677029776121870),(1156,102815948431422),(1158,104576695564619044209549341),(1159,7969714102104837218440),(1160,124526259304315772595535904),(1161,136351656902713),(1162,130304208887976),(1163,15637995687),(1164,100616522227774),(1165,1441184319908610073),(1166,136351656296505),(1168,1139547609419407541),(1169,972892978300444807),(1170,1139547611231699154),(1171,96218408665131),(1172,13356097671),(1173,129205167054990),(1174,139102985822269),(1175,136352528539703),(1177,3481963),(1178,139104060407989),(1179,103915594293390),(1181,128651249950750),(1182,905332938857848998),(1183,136351858401432),(1184,109413152374919),(1185,9335151504415446753448),(1188,1094477526070509718),(1189,100063678767134),(1190,9335043396581228634280),(1191,37886933063521479356941617020387041416),(1192,136905573990569),(1194,1585320401323024416),(1195,1094498968359362743),(1196,129204226605071),(1197,1099011915513651375),(1198,4612231017210124419128),(1199,436899747295903776),(1200,76171477315273469722001586),(1204,1139547609687883957),(1205,11806479191216153165853),(1207,16980418674),(1209,873798944634888330),(1211,1026919682765324456),(1212,16308920494),(1213,819738701105192983),(1214,9297978751853000908823),(1215,12765709902292852490266),(1217,1099011914909311159),(1219,2974031),(1220,3407934),(1221,810742502202212376),(1222,1058470169864003754),(1224,279240771163602966),(1225,1396146674501828630),(1227,846779546028187787),(1229,1657384043480358991),(1231,3121214),(1232,12987052816778052313120),(1233,563013732344234046),(1234,544988885252759583),(1235,32438948806682),(1237,4612122917624927993888),(1238,436899747295903769),(1239,972892979978248327),(1240,873801694353678475),(1241,1121529911972389045),(1242,3473470),(1243,4612208489316584243260),(1244,12765561280205473407007),(1245,6510297169),(1246,2435231450148756340742),(1250,1135036311331627183),(1253,1292567181942784032),(1255,1139544860908806301),(1256,309521583849215517422550155298),(1258,57128644878783260614418486),(1259,58639839069354977142194310),(1260,1121523865061089449),(1265,9335079443521531822237),(1266,76472675203001665087537184),(1270,824254950418882710),(1272,8929061901822569136274),(1274,13356005718149586182223),(1275,100617059377294),(1276,1139539913106604205),(1277,76473302905787504613982402),(1278,1441220604195176480),(1279,8929070911221921120426),(1282,846779546028318867),(1283,1094503917571096749),(1284,118760544583763),(1285,842273747780214938),(1286,129758144512204),(1287,1139539913106366621),(1290,122407096840658888262115334),(1291,73146875099735434166681735),(1292,1139540462862295197),(1294,8597209658031483486350),(1295,1067482319538217102),(1296,55616343775557155709649032),(1297,139102986346675),(1298,11745288327),(1299,1058470170870497418),(1300,129207784259722),(1302,3506207),(1305,127005338452137),(1306,103366643761299),(1309,13356577675302262276170),(1310,11744370703),(1311,873796744135131270),(1314,1026919682631098536),(1315,13208386729564038815782),(1316,129204361502859),(1317,1040432681274695830),(1318,7158124910807975280774),(1319,8523413684433464967302),(1325,127008761045127),(1326,13651113095330943262770),(1330,9664471121),(1331,3579064710502537232398),(1332,1504255607157899278),(1334,9187577528183787217063),(1335,1089970077414260850),(1337,1026919682832433320),(1338,873801694353678506),(1339,873801694353678509),(1341,98967590600734),(1343,102816283992218),(1345,102816753819818),(1346,101716571013289),(1349,1139544861848338604),(1352,1139539913509036205),(1353,842269349196808334),(1355,9150287705671201398812),(1356,1116976276981891161),(1357,102265051127866),(1358,12322906976431257542726),(1362,819735405792378943),(1363,1058470169796796554),(1365,96218610016391),(1366,6899893027717365506078),(1371,873799495061987494),(1372,842270998598623371),(1373,7158160955549590634634),(1374,98967590600782),(1375,130303873360038),(1376,85765866643483),(1377,1053944579131539622),(1378,1053944579802652841),(1384,12765628834750780792858),(1385,1139544860908757149),(1391,13355924648408021327914),(1392,7181434955),(1393,85772310077578),(1394,101167352135833),(1397,11744403495),(1398,124806650757288),(1399,8412557571359201657000),(1400,1026919682631073959),(1401,1058452577677959343),(1402,1012654900665982928595003260938),(1403,73145620441881706022551584),(1404,74960263689500153841401888),(1405,6510223390),(1406,68915671624569631903293594),(1407,98967590600800),(1411,4929105909737559610537468450955402),(1414,873792346222944394),(1415,96719821516324065497251872),(1416,63),(1419,138555110088899),(1420,1121498023584800846),(1422,1067480117562171565),(1423,96218609991815),(1425,11806461196059500052505),(1426,73449401720560870023807121),(1428,123315045737123898500644930),(1429,6863017558368784269427),(1430,1116992767172804638),(1432,53330340937759),(1433,129207784300683),(1434,1914089222441812010),(1436,117570471193471488694116358),(1439,68916594056362102688456841),(1441,11745411087),(1442,1855536378965254176),(1443,130872676851655803004182571),(1444,117570471175457090184601610),(1445,1139547611231649980),(1446,1657454961980350543),(1447,247607957310049702933336121350),(1450,9003105606937009897652),(1451,13651108587333000773682),(1453,11806461176817912307744),(1454,1135043453593067613),(1457,138546787393617),(1459,4161069071),(1460,138548129570909),(1461,174),(1465,1747451634826797090),(1469,1139547609419391129),(1475,136351656837177),(1476,7158165463545855164550),(1482,8486475166888049688710),(1483,8412557569709464420508),(1486,68915671624570731414888598),(1490,15571148995),(1491,66497856833787026402918545),(1492,10470252679),(1493,1103507265045233832),(1495,133602945179801),(1496,842259452384034912),(1497,127008761127081),(1498,517946946456313882),(1501,6973711527561803710492),(1502,1842027227001577506),(1504,405370151052574772),(1505,1135035756072149085),(1507,8707921672960839467182),(1510,104576031436796394391986205),(1512,113648177664765879021682744),(1513,950360687183601812),(1514,10552672619530864033806),(1517,846779546229506194),(1518,10201341985),(1520,1116976276981882958),(1521,9150422813660022513722),(1522,9298275989428407902297),(1524,639009),(1526,1135009369000501275),(1527,837748701635272731),(1528,124806851911818),(1530,837755296490446875),(1531,563013732277125182),(1534,1058448729051619497),(1535,7158178974346951868550),(1537,127005942538415),(1538,1116978479696125980),(1541,1022417732472455319),(1543,36573991003986547637346336),(1547,133603012305043),(1551,8929174493463661822102),(1553,55616380669045303061651592),(1555,56825306493165181198278796),(1556,10469777441),(1557,657601420891791393),(1559,626456299680560257235109888134),(1560,842258351462817825),(1563,11745321099),(1568,126039482375448200147853343),(1571,133605830877331),(1572,128108541304966),(1573,133603750527158),(1578,6510297121),(1579,15704342561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1968179 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d6a100c94b0e09 0xf540f3426f8cf6 0x22244aa83cf005e 0x2474100826f105e) (w 0x47441d41e790ca 0x1e743958769058f 0x1a0c40d85d90f92 0x11ac1a4816508d6)) (q (w 0x1a0c40d8bd1005e 0x22244aa83cf07aa 0x1764382402f905e 0x17643df41658dfe) (w 0x59401782cb8f72 0x3ac02d81e903ce 0x206c28585570072 0x1484432805f0d06))) (q (q (w 0x8600f802116aa 0xf8c17b83651025 0x1f243ce872b0ed2 0x206c48e82ca805f) (w 0x59201cc8650d06 0x59643282011072 0x79e3e485d90f9d 0x17644d087e1005d)) (q (w 0x1ea43f4820a805f 0x1e4017876f0e6e 0xf540f3890700f6 0xf3c31385891112) (w 0xecc41c8bd1105e 0xbe0b2803910ca 0x193c20284010c21 0x20bc41b83cf1112)))) (q (q (q (w 0xa0c3b4875d0ece 0x1fa416387ce83cf 0x79c3b787370f52 0x12d42ab802f04de) (w 0x142c0b2803910ca 0x7c0b2816116aa 0x2d54285805f0042 0x1a0c40d805a805f)) (q (w 0x142c02f8865005e 0x1dc4fb402f96aa 0x79e48380230073 0x1f0c3bd86bd02ba) (w 0x303a0aecb110df2 0x1a220f4c7b11532 0x7a40f3883f17c6 0x1ee440783ce83cf))) (q (q (w 0x806145882483d3 0x7a40f38afb0d52 0x79e0ae8bdd1622 0x187c48d83e3113d) (w 0xbda0f4c8070bba 0x100c01181e90072 0x1b24196833f079e 0x1e1c3d487e90f9e)) (q (w 0x1eac39b87050f7e 0x1840ae8bdd03ce 0x283426784db001a 0x248c4fb40399622) (w 0x21dc073841709fe 0xdcc006818900c2 0x15ac2628bc703da 0xc7c1c584d90ae2))))) (q (q (q (q (w 0xbc62380390646 0x8402f8047005a 0x3600f84ef12de 0x2494265814902bd) (w 0x25bc0168021001a 0x2542006c4ef003e 0x1484492815f07de 0x13bc00f896f005a)) (q (w 0xbe59885be8043 0xe60ac8913015a 0x414081803b02dd 0x32c01c8b6b150a) (w 0x15bc16182df056e 0xb458885051306 0x34037801f008e 0xb0201cc3f90042))) (q (q (w 0x2040b740cb8b96 0x68c01b80310202 0x9fc06581dd0312 0xc4c006806f008e) (w 0xe427f83f707f2 0x19a4380414996d6 0x217c0a886f50dee 0x72401880770102)) (q (w 0x133c0d180370216 0x15c40b482bd0576 0x20bc2c4814905be 0xc4c00f802d1622) (w 0x2dac3a783f707f2 0x52601c84ff001a 0x77441b81231221 0x5644898b110196)))) (q (q (q (w 0x5761d985928197 0x1bc58880cb0045 0x1fda065c021001a 0x23444bd87bf0ee6) (w 0x18cc0c5899100d2 0x244c58880230e9e 0x1c1411d86a880d3 0x1a40afc6f50df2)) (q (w 0x42c19c89131622 0x1eca034c2df057a 0x62e37c87c311f6 0xb40a480690195) (w 0x84006801f00be 0x13fc28583bf0626 0x211c4a440698072 0xfe401c84ff00d2))) (q (q (w 0x2a145b54039801a 0x2632034c571056e 0xcf419184e303c6 0x8145b540038006) (w 0xc43780290197 0x34284805f061e 0x526281801f0aca 0x344ab80e1053d)) (q (w 0x78e0a483fd0042 0x2a9428e8c2b1151 0x78c39285ed0e1e 0x255c284820900de) (w 0xff4066827b001a 0x1a42b285b10292 0x63c00f802d0376 0x3401c85030a12)))))) (q (q (q (q (q (w 0x2a9449780a28293 0x1bc43785fb0e1e 0x82400689570042 0x28e281850b0a12) (w 0x80c052807f02dd 0x19c4d881bd05be 0x384051800f03ba 0xe400f804716d6)) (q (w 0x19e1fd8149001a 0x3a4012802b0195 0x1bc01c895700ce 0xa458f4025801a) (w 0xc3c0c7800310de 0x244c01740298ae2 0xae05681591622 0xb401482c305be))) (q (q (w 0x344ab8509003e 0x941fe805f0042 0xe428489790072 0xc494886e8053) (w 0x17c0c7802d0ae2 0x941fe830f16d6 0x7c00680390a12 0xd3c4d7833c8007)) (q (w 0x2dac00182df04fe 0x52401283fd0052 0x17c02380390a06 0x2882001c00d003e) (w 0x7fc10181bd00fe 0x940d180a2804b 0x9fc1f983f503fe 0x1a415b804705be)))) (q (q (q (w 0xfbc28485030aca 0xb400f800d0006 0xb0c16f802b16d6 0x344ab8021003e) (w 0x26c2012c00307de 0x28a014c123001e 0x1f72015c3ef07e6 0x9ec42187bf079e)) (q (w 0xc4040816f01fe 0x56401580370346 0xfcc1fa83ff1622 0x140c13f80210a16) (w 0xa415f81dd008e 0x94037800307de 0x3f40a24029801a 0x12b453a81c70572))) (q (q (w 0xdc0d188210732 0xa44cb802b0012 0x13bc4b7805f0826 0xc1f785090042) (w 0xb400f80250ae2 0xc8c2714029801a 0x11c3a78029082e 0xc0c78021001a)) (q (w 0xb400f80250ae2 0xc1f7850912f2 0x25e416e89768007 0x29143078b968043) (w 0x8ac19440258cea 0x8401282dd03a2 0x7c4b7800d0006 0xe01684ef00be))))) (q (q (q (q (w 0xc576831514ed 0x114a006cb110046 0x7e1b48b690946 0x8642086391531) (w 0x1a64012ca650c4d 0x7fc01381830976 0x2c441178b6b126e 0x13f44a188f7056e)) (q (w 0x3416d8159005a 0x8a006c00315da 0xff42a682750462 0xc9c283833d0a6e) (w 0xdd457183cb0646 0x2c445d4805d0306 0x117c15d82db11f2 0x29fc01682dd03b2))) (q (q (w 0x9e0018aed001a 0x1cc20a81510159 0x141c246850b07fa 0x24dc1e581ff00ee) (w 0xaec0c18ae30586 0x42c01181d11572 0xb7447b80270c52 0x3453f8ba9005a)) (q (w 0xaea014c00315da 0x3401482db1212 0x240a014c00315da 0x30c442f8b6b0102) (w 0xf9429b402b94fe 0xf2c246850707fa 0xb6c0918ae303fe 0xc0e88ab90576)))) (q (q (q (w 0x8c53f802d05ba 0x2bb4006802b0052 0xa600180270c52 0xb0c16d88f70f35) (w 0x42c01181d10576 0x1f7c3d987c314fe 0xa43ec802d05ba 0x9c006800315da)) (q (w 0x103c4b0400d9622 0x117c118402787de 0x162409d875a8053 0x1a02015c82f120e) (w 0xa42017cb4b03ea 0x24dc0ac8077036a 0xa42018cb1105c6 0xd8407981451066))) (q (q (w 0x172c03f82a30776 0x1dc06680dd0306 0x122424681af07fa 0x149c410832d0406) (w 0x24540fb8abf09f6 0xc42b8856f09be 0x2dac5888471062a 0xc5768629001a)) (q (w 0x7c3fc4031805a 0x1f3a01cc7d117da 0x31043bb4047934a 0x7e5f7801e80bb) (w 0x7c02fcc410f05 0x10b4229862100ba 0xe43e0401f8d2e 0x1a3434c8a65003e))))))) (q (q (q (q (q (q (w 0x31c5de89fc803f 0x1e6c32284310bca 0x135425b83b1075a 0xda439187930fa6) (w 0xe63ef82c90fb2 0x80c0e485d30565 0x47401c818b00ee 0x1dec3ec83690592)) (q (w 0x1f0c3d987df0eca 0x5ac5d340399622 0x2b441b488010216 0x224c02e805f121a) (w 0x10b4229861f0c42 0x114c452862080bf 0x50c61b818280cf 0x1a60b5806b014e))) (q (q (w 0xfac02f80670ef1 0x17e229861f1126 0x19e1d9805d0c65 0xe402f89bb16c6) (w 0x1a414888f7003e 0x18a422b801f0b9e 0x5642e78068803f 0x1743e0405f90be)) (q (w 0x17c00f40698f66 0x17e14189fc803f 0xc4314802d003d 0xc576800d16d6) (w 0x1f644fa87b2803f 0x315402f4073885a 0x1f0c3b187790f9e 0x18fc0ed856100e6)))) (q (q (q (w 0x18cc2ee86710c0a 0x17e5888837105e 0x3dc07a85cb0a89 0x153c27d83fd01ba) (w 0xc540168415110a 0x1ce5b5800d0006 0x18140ed84d10599 0x1cc02f882f09aa)) (q (w 0x7fc03b8489091a 0xb0c0f689370066 0x115c3148031003e 0x34588800315da) (w 0xc5b5802916d6 0x1aa41408656803f 0x1bb438387530dde 0xc6383893b0df2))) (q (q (w 0x1f045f680c902b9 0xa0416489ca8067 0x1de44bd86bb02a6 0x27d402e405f8ec6) (w 0x17630f862111fa 0x1744aa85e70eed 0xcc166805f085a 0x115c01880391622)) (q (w 0xc014801f001a 0x28e16485c680e7 0x1d841e487770d72 0x1f2c2688576814b) (w 0x34c398812f0bba 0x1aea064c2c90502 0x1daa065c6c50556 0x32c06487630556))))) (q (q (q (q (w 0x2552064c3b30592 0x1de43c1842d00ba 0x2c4405280c900bb 0x34c3688644814b) (w 0x1e243fc86cb15be 0x2943e087d10ee2 0x80c0e480310072 0x7c22b807300ee)) (q (w 0xc0148629001a 0x7c19c800d10da 0x1ddc42486b88053 0xe637a87b10ec2) (w 0x57a039c40913c9 0x29648983391622 0x1e1c3e788490edd 0xb1c35940c980e6))) (q (q (w 0x1aec35886ab0d6a 0x244c58880c90d7e 0xbc05283390072 0x7c014800315da) (w 0x294078802d001a 0x7c19c8029005e 0x340018aed005a 0x18a4601886c803f)) (q (w 0x20c40a7402989b6 0xa42b882e3015a 0x9d406683391622 0xbc49f84f109fa) (w 0x25642f34029805a 0x1af435d86b30d96 0x3264ac8150805f 0x16ec2e18219039d)))) (q (q (q (w 0x25640a980d10afe 0x246c08a8119096a 0x1f443bc80c90592 0x20dc2ee871f0f1e) (w 0x15cc2c5882f0b12 0x2c444ac89068193 0x1dec38b87888197 0x2c4441b861f0196)) (q (w 0x18cc06480690197 0x96458884ef005e 0xbe31480290672 0x1be4034c7530c8d) (w 0xa419c8b11005e 0x233c16482aa805f 0x1bdc37c87070dde 0x9ec44040c98dea))) (q (q (w 0x7fc55b81c9011a 0x3a643681ad00ae 0xc54074805d0eed 0xca02ec45f08ae) (w 0x8c0d6820500ee 0xce422f8b1100ba 0x6b460540338192 0x47416480230132)) (q (w 0xcc3e187df0ef6 0xce4014802f0192 0xc6433c40299622 0xff434680fd028a) (w 0x7b419d80810546 0x7fc0c081c903de 0x1dc02a856b00ae 0x81427e8501045a)))))) (q (q (q (q (q (w 0x2c740d688ad1496 0x2c4418a802d08be 0x2e52017c0e316d6 0x145c29b8027064a) (w 0x38c1e5822d0a0e 0x3400f8029005e 0x9d2019c00315da 0x1ec202ac0e30cde)) (q (w 0x181453282f7074a 0x20bc405832f0b12 0x154104850107fa 0xd0c33284dd1042) (w 0x6ac03b80330306 0x11c418a81ff0406 0x18a40ea80e31622 0x7c0148b6b005e))) (q (q (w 0xb24006800315da 0x1de4065877680ab 0xa4017862900aa 0xc00f8aed001a) (w 0x1f0406587d080ab 0x18a442f868d00aa 0x3400f8029005e 0x7fa02ac00315da)) (q (w 0x8b402a8a491576 0xbc31481d5062a 0x7c576802916d6 0x15202ec00d0006) (w 0x21dc01981831492 0xbc3148b6b00ba 0x2bb4006801f0052 0x3e40f940338006)))) (q (q (q (w 0x5f404180b901f6 0x9e449b866508fe 0x4942b8827510ee 0x283c26d84fd09f6) (w 0x18a401984f113f2 0xa45b580e3005e 0xb4576800d003e 0x7fa006c003062a)) (q (w 0x27dc5f88279160e 0x3400183150342 0xa649e833c803f 0xa41fe835d082d) (w 0x11040a84029853e 0xbc4218126805f 0x17443bd402f9622 0x5941cd83a9005e))) (q (q (w 0xffc410810b026a 0x308c48780b904f6 0xa401d816b0182 0x1dc0ff81c91556) (w 0x142c2b882c3040a 0x20cc05240298ad6 0xa406680dd0672 0x15ac17284fd0a4e)) (q (w 0x130c03b85710d02 0x7fc10281df0982 0x2c440c78471005a 0x6241e5801f08be) (w 0x292400183151556 0x3746114029801a 0xce44898070805f 0xbc0ac81b48067))))) (q (q (q (q (w 0xb0c59840559622 0x244c019850b0ade 0x15c2019c3390366 0x1541728077143e) (w 0x1a0a019c033005e 0x1bb437f8705059e 0x2c440c7802d0066 0x67418a8aab0312)) (q (w 0x6fc0dd8551037a 0x7c001845f0052 0x1be2019c00d1492 0x1b6202ac6f514ce) (w 0x11444dd842f0766 0x206c30f805b08aa 0x1540a885a1100e 0xc8c19e83fd07fe))) (q (q (w 0x1594463836306ea 0x5640858ae30a16 0x1dc16f87410a0e 0x24ac57981df10de) (w 0x6ec0df85510066 0x7c22f8b110052 0xc5455581890796 0xa60068a490006)) (q (w 0xbb40ac89c50369 0xfc43a040339622 0x2a14611405583be 0xce406681c90076) (w 0xb2448382f90ba2 0x1f7c3b2877b023a 0x22202dcb110f86 0xac3bc405d920e)))) (q (q (q (w 0x176588833900ba 0x29c487806d1041 0x16c02e803b02d6 0xb4019805505ce) (w 0x62400f818f08e2 0x292400183151556 0xe2019c029001a 0xffc02acb11079e)) (q (w 0x2a646208be280b7 0x22c402a863317ca 0xbc19c81b300b6 0x340de81bb031e) (w 0x8242cd880a80ab 0x14dc1fe850707fe 0x2c441918327067a 0xd341dc405b91ee))) (q (q (w 0x1d4410808f07fa 0x5b406e888500b6 0x6ec0de80550726 0x1dc342892b040a) (w 0x117c0c784710066 0x2aac0c483cb003e 0x345248003062a 0x5ac48740338052)) (q (w 0x16e410890e80ab 0x243a02ec40d05f5 0x5645ee83ff0076 0x2bec03e844f02ae) (w 0x1be43a988370c3e 0x2aac0c480290066 0x3418a8a49003e 0x1be200fc0031622)))))))) (q (q (q (q (q (q (q (w 0x12ac4fd402980fa 0xb4290868100ba 0x340018471062a 0xc0c1cb85e08067) (w 0x1a745c3819d0936 0xb0c0ff86910d46 0x117c2b5856f0982 0x1a745c380ee80e3)) (q (w 0x1c4285845f0d46 0xc588802d0066 0x1a92019c01f10be 0x7c42f86990c72) (w 0x7c01986971622 0x1c618a85f08067 0x1a8c34e82010d15 0x1bf442f800308be))) (q (q (w 0xcc030869900e2 0x7c001800d0dfa 0x21040108be4803f 0x25ec31c897c8043) (w 0xa657d80288067 0x7e588801f0045 0x11c44a4844510d9 0x7c31481a9031e)) (q (w 0x2fc2038c00d0006 0x340d48071053a 0xc00f86291622 0x12e41f9855480e3) (w 0xaa45f1407d894e 0x2104598899110ba 0xb1a044c28101a6 0x1afc35d86ab0d6a)))) (q (q (q (w 0xecc04440998d66 0x22405787c28113 0x29401840898132 0xda45a18a668063) (w 0x1d8c3b586b10812 0x2c44044876f0eca 0xe401881a50672 0xce40118ac500fa)) (q (w 0x18a4588800d005a 0xc60388003003e 0x1ec43bb8b43120d 0x10f201ccb110dea) (w 0xf5420282c90c36 0x18cc1e78b310c7e 0x26ec3e786270506 0x241c3e187630f96))) (q (q (w 0x9ac3c140899622 0x4ac044877b0ef2 0xe45888b43036a 0x10a4202889e8113) (w 0x189c1e782c50856 0x2bec3778705165a 0x1b9c37d86f70df2 0xe458880890de2)) (q (w 0x28cc017817e8073 0x2262e7803b00ae 0x1f401c885f02b2 0xc45b58ac5034a) (w 0x18a40068457062a 0xc60388003003e 0x217c0ac80890671 0x27943ee4039834a))))) (q (q (q (q (w 0x22658883cf1166 0x22448e88430f7d 0xff428583ff004e 0x71c1e584870a0e) (w 0x173c01d8b2502fe 0xc40388b11005a 0x15c5198b0d0072 0x18a400681a5062a)) (q (w 0xf9a013c003003e 0x210434c408982de 0x4e415e40998dfa 0xff408281310a02) (w 0x22404c83ff0c0e 0x20c045833b006e 0x28cc1028b0d004e 0x6940188b1100ae))) (q (q (w 0x3400f86290072 0x2a62013c003062a 0x301416185bf02b6 0xde58880ad17b6) (w 0xdc4e78021036d 0xff428084fb0132 0x20c045833b144a 0x28cc10281c900ee)) (q (w 0x2c4401686fd00ae 0xe40d2803100e2 0xc54006801f0c52 0x6da01bc0270006) (w 0xdfc161863d1662 0x244c588831502d2 0x16242ca82bc8113 0x296598882f0586)))) (q (q (q (w 0x2be3ec8ae10979 0x1dc04480ad014a 0x2c9451982050392 0xc458884570b9e) (w 0x7c3148039034a 0x244c0018315001a 0x262013c071004e 0xe4013803707fe)) (q (w 0x18a40068b11062a 0x233a013c003003e 0xde37a86f7054e 0xdc05781590149) (w 0x21bc0c1808300aa 0x1e7c0e4807707e6 0x2a141028057092a 0x9ec0e181c1053e))) (q (q (w 0x2c4422b8315004e 0x340d2803100e2 0x9e001801f0c52 0x177c4038b450225) (w 0x23dc36b810b02a2 0x234c13d8b11015a 0x1dc14c8339094e 0xc40d2807d040a)) (q (w 0x12e41f9895109fa 0x9c006801f0c52 0xe9410340398006 0xc0c2ee85e50bfe) (w 0x1b4161839b0752 0x115c016803902d2 0xcb413d832f1622 0xce402e8315066e)))))) (q (q (q (q (q (w 0x138402c80770532 0x13f4285818f11a6 0x20c25c83f312a2 0x11c403e820500ae) (w 0x9c253879f0062 0x7c314800d034a 0x261c1d340318006 0x1ecc3ec8ae115be)) (q (w 0x72403b80310f86 0x1f41978a85040a 0x115c0d280270972 0xc00f8629001a) (w 0x3621687c08007 0xe58880030045 0x99419c8b671065 0x1be435e828501a6))) (q (q (w 0x1dea00fc6830b0a 0x42c08e814105ae 0x1f0c0b58b6702aa 0x5640a940278186) (w 0x99434c8b67004e 0x56458740278df2 0x51c01a894e8063 0x66401682d702d2)) (q (w 0x5ac00180c316d6 0x1f6405f85088073 0x1fc1a187ef0796 0x82419482030b9e) (w 0x47415982b10392 0x64401c877b0592 0x162c3d986f90f2a 0x3344c4863f0ae6)))) (q (q (q (w 0x161400f8b6b004e 0x1d9441785890d06 0x1774018802d0006 0x1f7c46487c3106e) (w 0x7e3ee88b30d32 0x19b401181ab0119 0xb0c3bd88590436 0x1774181803113fa)) (q (w 0x2c441108795106e 0x9e0018baf0672 0x1d14456824f11b1 0xc601180030442) (w 0x2ebc35e828b004d 0x1f7400187df003e 0x20dc2ee85b2803f 0xfe40ac82751166))) (q (q (w 0x15bc28382e10496 0x288c58885051286 0x644016801f0a52 0xf64291401f8006) (w 0x9e001802d1446 0x2174419811b0141 0xce406988491322 0x9ec14b87650d7a)) (q (w 0x141c1f7855308f6 0x1e4c37c823709de 0xc2928b110f66 0x1af202ac7c3003e) (w 0x1d942d2811d0146 0x89411082430ef6 0x149401387df00aa 0xc37c87c3003e))))) (q (q (q (q (w 0x149429487fe803f 0xe7c3da860880ab 0x10844bf83d1013e 0x53c05b814d06f6) (w 0xd1441786170b12 0x2f4a02cc9ab0c4e 0x15bc283824b04a2 0x176001802d1446)) (q (w 0x1c61f783f90209 0x1f607f83f50211 0x141c1f783f9020d 0xc03e8255048e) (w 0x2c44012801e80fb 0x172012c8f702b2 0xc0b780250a52 0x1ddc3208782804b))) (q (q (w 0x17631389bb112e 0x17454d8ac10ba1 0x6340e481e10522 0x1c443f80350406) (w 0xefc1f783f90796 0xb64125825108ae 0x15bc22685070586 0x7c001802d1446)) (q (w 0x945b581591622 0x19c4dd405d8362 0x77401b862705de 0x63403f82030392) (w 0x56458886290b9e 0x164177406791ee 0x77c31380291376 0x644277895b0652)))) (q (q (q (w 0x564588801f0006 0xa602e88f716d6 0x22600183cb0e95 0x7c001802900cd) (w 0x1740d8802516d6 0xbcc01b40298112 0x81401a81c90372 0x11443f80710406)) (q (w 0x91c12183ef07f2 0x14142818209044a 0x7c00181910052 0x945b581591622) (w 0x11ba014c05d11ee 0xd40c68a4905e6 0x90c1df804500e2 0x140c1048225048e))) (q (q (w 0xc01484570a0a 0x945b58159003e 0x22402e88f70362 0xde14b85a48053) (w 0x1f3a014c0030052 0x191c17782f300b2 0x123410240459622 0x37431483fd10fe)) (q (w 0x1145ed83cb00de 0x93c124802509de 0x257c1ff825304aa 0x14a45b5852511ee) (w 0x2c440ac80030052 0x6e41024045803e 0x2c34082887f006a 0x1142508a490652))))))) (q (q (q (q (q (q (w 0x2c5c47b895f07fe 0x149412782550a52 0x6445b580250052 0x564588801f0006) (w 0x2f944b58a96804b 0x2c4441b895f0bba 0x940ac801f1226 0x244c598402991ee)) (q (w 0xa4294856f0586 0x2b400f8003005a 0x5342104029804a 0x224c0a780b712f6) (w 0xc0c5ed85dd100e 0xfbc2a9827b0496 0x5645888507077e 0x14940448025015a))) (q (q (w 0xa401388f70006 0x90c33b8552804b 0x564588801f004a 0x9c47b80030a4a) (w 0xb4c3c440258052 0x2f6a022c8db0daa 0x941618045044a 0xa42928089004e)) (q (w 0x14a456940258006 0xa602f87d0804f 0x1de4140882904bd 0x1d8c35d897b0fa2) (w 0xb242d2804680b3 0x1d8c3e8877900b2 0x31043ad40599622 0x1e1a02ec8710ee2)))) (q (q (q (w 0x161402e87ff1882 0x17658886330d06 0x1dc45f681210d95 0x16942a983ff1356) (w 0x2c4400f805900ba 0x8240168025004e 0xc12182250492 0xae5b3802a80b3)) (q (w 0x179c586887f0d25 0x2d9c0ff8057040a 0x91c4d583ff0056 0x8c12481b10486) (w 0x89402c819d1622 0x2f52015c01f0006 0x89402c802b16ce 0xb40018025004e))) (q (q (w 0xae588882f0b12 0xa2023c0470ec5 0xb2402385a516ce 0x16401587d10ef2) (w 0x940138b11003e 0x90c1128249005a 0x1440a040298006 0xac0ab80288057)) (q (w 0x8941238245044e 0x1a401680250006 0x914113802b02ae 0x2c4400f8225048e) (w 0xb40018025004e 0x14658880688053 0xe7c4bf813312f5 0x354325405982a2))))) (q (q (q (q (w 0x1d843df837b0bfa 0xd144c887b10f6a 0x1f4202ec95f0c4e 0x1741cf80590846) (w 0x16240a889910c4e 0xecc0104059905e 0x26440668b690072 0x63431988d100b2)) (q (w 0x42c08f88c1162e 0xa402882d7057a 0x9c27781991622 0x7c0168003004a) (w 0x3600687b08043 0x18cc46880590042 0x144588819909de 0x2c5c0c6810b003e))) (q (q (w 0x47c460802d004e 0xa400182d7057a 0xe7c0064021804a 0xcc21281510842) (w 0x2644468858912f6 0x154c14b8633105e 0x14942f483bf07de 0xb5c15e810b0042)) (q (w 0x9c01480511622 0xc00f8025005a 0x154044802a8043 0x17042e889a10586) (w 0x2d24061816b0392 0x1b2c5b480230406 0x21244c8807700f2 0x1fb45f6878917aa)))) (q (q (q (w 0x10ac3b887ad0e76 0x84028842d0852 0x20bc2c488370c3e 0x94013800d1622) (w 0xce00f802d0006 0x9ec29285a50d75 0xb244fe804711e6 0x1443b187d10ef2)) (q (w 0x7c012802d004e 0x1802023c0210006 0x187c28383bf12aa 0x25543bb4055906e) (w 0x26e41cf805c80b3 0x149402c811d120e 0x189c41b861f09de 0x1774023803300aa))) (q (q (w 0x2c44319883711a2 0xb4013802900a2 0x84001801f004a 0xc29280368043) (w 0x1b459f807c8067 0x141c0a3852b049e 0x55c01481990c86 0xcc58b80c310be)) (q (w 0x9401380210672 0xaa014c02d0006 0xf2c5e980390496 0xcc58b802907f2) (w 0x55c42f83390186 0xb401280270042 0x246433640218006 0x92c13c83131622)))))) (q (q (q (q (q (w 0x8411083f904ea 0x29240c640258006 0xf2c189802310ee 0x9d412785050c52) (w 0x2c44001822107f2 0x2c4401880278042 0x2c4431e40298042 0xa40b840338672)) (q (w 0xf2c5d780250056 0xfe413a824b049a 0xb400180210442 0x845888030804b) (w 0x2b0444485e28053 0x9c57c881711b6 0x2b45ed88f70052 0x93c125856f004a))) (q (q (w 0xfe41e5847b04ea 0x88400f802d07de 0xc5d783391622 0x214c0a740258042) (w 0x5c440b802b0c56 0x2ea013c3391622 0x2a645f18be50222 0x201c30f8451152e)) (q (w 0xa647b814f0b3e 0xa403186cf0289 0x3345f88033004e 0x2c5c60b82750b4e) (w 0x142412782550a52 0x9432185071366 0x8845d78b110672 0xb4001801f0042)))) (q (q (q (w 0x131448a84cc8007 0x13e410488ac803f 0x86277845708c6 0xa3406d88571711) (w 0x9e03b8714804b 0xac4157804d02ed 0x1aa414587048053 0xc64cf88fe805b)) (q (w 0xce040803508c1 0xe8a01bc64d15a1 0x934080403986d2 0x2c4441b4047820e) (w 0x1565608bf4809b 0x20ba02cc27b10c1 0xa0435d405d9622 0x24dc46f819a80bf))) (q (q (w 0x1a64f68b9c80cf 0x77c18a83110999 0x1e02038c73f00df 0x28ea03ec78308b2) (w 0x285a044c7d91146 0x13a42d44099800a 0x254248409f8c4e 0x28658889b4812b)) (q (w 0x37c04c40a3908a 0x2b60e482b4814b 0xde3ec80370f65 0x139c27489d10eb1) (w 0x1f343268bcc815f 0x2e648d8b4e816f 0x210421483af018d 0x22241f1835b12be))))) (q (q (q (q (w 0xa0437440bb905e 0xa0c13240bf8eda 0x6fc56140c99622 0x2d9c13040cb831e) (w 0x37e1a48b4c81b7 0x1f6c074c9550f79 0x15c406f80c681df 0x5c03c84270b02)) (q (w 0xdec483862707aa 0xf3c327809d0586 0x269c2e887cd0766 0x1ff43de88371322) (w 0x1e943998785088e 0x37e3ed8b110fca 0x10b42678a190ff9 0x2b4433486e1084e))) (q (q (w 0x2c443de87cd016e 0x77c3fa898911a2 0x1d5458881c901be 0x9c0a840b78fb6) (w 0x2dc588882f0b12 0x4fc213895e816f 0x308c43f808507fe 0x2dc0858b11019a)) (q (w 0x3040b587db02c2 0x1d54040807f0be6 0x2c4410180771066 0x2163ed81610eaa) (w 0x1f6c0b08b111135 0x1e1408e87cc81bf 0x1f6c0b080b701e3 0x1d440d2853481e7)))) (q (q (q (w 0x3cc15e82df05ae 0x99c14182090ff6 0x67408587e704ca 0x1a0c2c28755040a) (w 0x1f6c0b080b701be 0x282c07840f39622 0x3cc3b689f714de 0x2dc085875501be)) (q (w 0xe206fc7db02c2 0x77c01cc7f50766 0x1ef43e689070f0a 0x37c0a689b5111e) (w 0x2dc3aa8b11010a 0xe2042c7db02c2 0x1f34483878515e6 0x5343aa87a70f7a))) (q (q (w 0x26d44478161016e 0x1ba41618b110fb6 0x9ec3ed81611622 0x3c201cc6a1010a) (w 0x81206fc10b1202 0x37c53781bb1136 0x1d5458880850072 0x1a843ed8161016e)) (q (w 0x1b8408887cc8073 0x1f6c0b080b70072 0xffc49087fa8073 0x1f6c588895f15ee) (w 0x25a403987fa810b 0x109c07740739622 0x1b1c0b082fd00e6 0x20dc30f82c30072))))))))) (q (q (q (q (q (q (q (q (w 0x1f32039cb110fb6 0x3a43ed80df885a 0x20dc30f80730ffa 0x1ce3ed81611622) (w 0xd1420183810a35 0x257c57b855f0ac2 0x19c436387a50c4e 0x37c58887db106e)) (q (w 0x1ff406fc7db02c2 0x3a603982370072 0xb64170810f0f09 0x25a459187fa81df) (w 0x23cc3b640f39622 0x17740798427010a 0x1cc07480ef106e 0x1f6c0b080b71622))) (q (q (w 0x2792039c0390d8e 0x2bdc1458409084e 0x21636387db1622 0x34c43c82810d81) (w 0x2143fd85f10eda 0x1a0c41785850b12 0x5843aa8b110f4e 0x29bc01c86c70fb6)) (q (w 0x17c405f408580e6 0x5843aa8b110f4e 0x29bc01c86c70fb6 0x34c31140bf80e6) (w 0xaf44eb82090eda 0x3a63aa8b110f4e 0x1e14164891b01bd 0x1a842ee8aab01d2)))) (q (q (q (w 0x42c3aa8b11106e 0x1b1c3ed8161016e 0x1ff40398a6f0072 0xa2c3744073810a) (w 0x1cc16180bf0ff6 0x58458880390d8e 0x1d443c240398fb6 0x1f9c088811d0dc2)) (q (w 0x58405b87cd0eaa 0x1ce01c818f0fb6 0x1d5401c8a7701e1 0x58405b87a700e6) (w 0x90c45640398fb6 0x2160b388b480e7 0xd6a01cc0390e05 0x8fc37440b7887e))) (q (q (w 0x2ca42c183c10aba 0x180c54e40bf8692 0x3a6286855c81bf 0x7f45da841b09ed) (w 0x1702077c50d0426 0x2eaa078c4290856 0xd1c06f40f388ee 0x26f42dc83330b6e)) (q (w 0x18d41b484bd039a 0xc01c40f58d06 0x3de4818b9c8007 0x1ba207ccb111321) (w 0x754450405980b2 0x84c13e802881f7 0x14e02987048053 0x14ca07ec4ef0469))))) (q (q (q (q (w 0x13bc12b40ff89de 0x42627783cc8203 0x27c2087c4ef08c5 0x13bc433411389de) (w 0x48627784648233 0x14d2091c4ef0a61 0x9c401c412589de 0x4c627789fe825f)) (q (w 0x307a099ca070071 0x312c01c413589de 0x4e627782328073 0x215209dc4ef10f5) (w 0x13bc1ef414589de 0x526277888a828f 0x184a0a7c4ef0e15 0x13bc04c415d89de))) (q (q (w 0x29627780a48133 0x2cd20afc45915bd 0x1d820b2c9b508b2 0x50a0b3c76b0cd2) (w 0x291a053c0a70252 0x6443cc41298936 0xb1421486ae8287 0x5a6374884112be)) (q (w 0x6e131801b04c1 0x240078c2b0f29 0x16e009805a8013 0xaba0b7cb11036d) (w 0x5c6109865b15d6 0x20f2083c035020d 0x1041c980750646 0x1062e78205103a)))) (q (q (q (w 0x1ba203acb5d0fb9 0x1abc31341779622 0x2af445e88a68303 0x1f540cb81930332) (w 0xcac41a861f0313 0xcac04f418b8efe 0x1cf43ea8b11085a 0x64c0cb877f0316)) (q (w 0x16f20c5c7c70332 0x119c1e78955017e 0x193c3ea87970e4e 0x2fe3db8b11106e) (w 0x28b4444832b0311 0x65c0cc819314f6 0x62405f873c8313 0x1f8c53d8a2d1112))) (q (q (w 0x64c23a8471098e 0xcac0c581970332 0x8a05fcb110046 0x2da42294023949a) (w 0x15421041898d32 0x2fc196418b91ee 0x64605f8820831b 0x420c9c0bf0ce5)) (q (w 0x2fc0034011817e 0x65e05f852c800f 0x19d20ccc0bf13c5 0x2fc539419b817e) (w 0x6a605f8aee8347 0x2e720d8c0bf15f9 0x2fc52241b3817e 0x6de05f81d6836b)))))) (q (q (q (q (q (w 0x4da0dcc0bf0acd 0x2fc1aa4137817e 0x70605f8750837b 0x1a20e1c0bf15e1) (w 0x2fc0334069817e 0x3de05f80f680cf 0x287202dc0bf00b5 0xbc441740bf817e)) (q (w 0x1e4c401878a838f 0xc2418381c70c0a 0xc2c18685c4838f 0x8143a141cd8006) (w 0x18d403b8485033a 0xc3418386831066 0x1e4c37881611622 0x218a0e7c0cd0f3a))) (q (q (w 0x73434182090c6a 0xc34183879d039e 0x7360e3875d1622 0x1e4c18483071005) (w 0x13e432f888f0f16 0xc185830d0412 0x214c5a18152839f 0x39402b830482a7)) (q (w 0x6b40e788ad10ee 0x7343a181c70eba 0x1e408d815081cb 0x3940678af48237) (w 0x71e16b86ea819f 0x26b2011c0770045 0x73621386a900a6 0x220e7c62d0409)))) (q (q (q (w 0xb4405741d78026 0x1cbc4db89a30602 0x14345888bf70f96 0x10145e040af81ca) (w 0x3a4141895d05a2 0x10e42168bc30ec6 0x2be58880af086e 0x3a607283010301)) (q (w 0xc45fb82d10a26 0x1fa439b80750fee 0x1c1a018cb11015e 0x10ac2f5407582c2) (w 0x101420085af01d2 0x1d418184eb058a 0x179414187ed0e76 0x3a2057c0e50ae6))) (q (q (w 0x36a074c187085e 0x100407481db041a 0x1fb439d830309d6 0x223c34185850506) (w 0x2bc2b985e5136a 0x1dc403a87ff0fa2 0x66a018cb110062 0xafc549812d038e)) (q (w 0xb0c53b40af857a 0x1e444fe86e90ef2 0x36e58885730bca 0x162074cb11079d) (w 0x2c4442040599622 0x2a9c2e481188303 0x3c41a080de830f 0x37e0728b110896))))) (q (q (q (q (w 0x27640ecc1bf0451 0x2c4401341db8526 0x10b444689fc804f 0x1408f8c2e83c3) (w 0x54208fc00b0026 0x2c440aa41519622 0x78e588826482ab 0x99a0f3cb1104c1)) (q (w 0x2c4441941e99622 0x7d6588882c83e7 0x16020fbcb110d05 0x3942f5420181ca) (w 0x82e07285c0840f 0x15d2063c0e5018d 0x3942bc421981ca 0x8860728a148437))) (q (q (w 0x127a112c0e51379 0x2c44313422781ca 0x7f658881fc8457 0x2ce2116c0e51691) (w 0x2c444db422f81ca 0x8ce5888b668463 0x56a11acb1106f5 0x2c44275415b9622)) (q (w 0x8fe58889e48477 0xf7210ecb110439 0x3941ad42439622 0x946072831a849b) (w 0x12f20d3cb11034d 0x2c4433442579622 0x6072800084b3 0x13da0a7cb11029d)))) (q (q (q (w 0x2c44038425f9622 0x986588890680e3 0x27a01bcb11006d 0x2c4405d409f9622) (w 0x39405c40bb81ca 0x21658880848173 0x3d2077cb1101dd 0x3c207ac0e51622)) (q (w 0x39444f40f181ca 0x2de07280b684c7 0x18e2132cb1116b5 0x2c440b242679622) (w 0x59e588816682cb 0x5a200dcb110035 0x54a072c0e51622 0x2c4408d41539622))) (q (q (w 0x8e58880228237 0x8c20b4cb110399 0x20640bb41cd8586 0x9ae07986548463) (w 0x1f7a137c3ff01d1 0x89456f427180ea 0x28e0518a46844b 0x72a13cc1530a8d)) (q (w 0x8642bd41cb86da 0xa16040836a84ff 0x105407182950205 0x7f45da81270706) (w 0x824097429182ae 0x314148814b0c66 0x1d42168c2917ba 0x1d434382c90d0e))))))) (q (q (q (q (q (q (w 0x24c0318c2a80eb 0x30a45ee81570122 0x293a049c85f050a 0xe40bf412f83be) (w 0x17b408e87208073 0xa5e38981c9103e 0x60c14b80bd0ebd 0x79214bc17f061e)) (q (w 0xe425f81eb0266 0xc441878183052e 0xc3c05e403982fe 0xfa205ec18302fe) (w 0x4ce16c830f025e 0x2f409981830325 0x60c0bf831d061e 0x6fc0e141338072))) (q (q (w 0x293c5d2849703a2 0x5fc0c18133061e 0x1e32099c0bd0072 0x4bc00a84d104b2) (w 0x5fc18781830392 0x1ebc39080bd0072 0x1e340bf40398266 0x1e5405d80d8817b)) (q (w 0x85c10d82010b22 0x474369881f134e 0x57c3d181df0e26 0x5cc0e480a11266) (w 0x2f45b5817f0bb6 0xc39080390bde 0x1bcc05e807b00f2 0x240bf403982fe)))) (q (q (q (w 0x181453440398072 0xe405e836900ba 0x2dac0bf806f002a 0x18742f640158e42) (w 0x54389805d0b12 0x5fc3ca87210072 0xe0c0eb808c802b 0x21dc00980148073)) (q (w 0x15c43a94015811a 0xffc0c0406f884e 0x76417a408d8df2 0xa4c57d808d0aaa) (w 0x5a411f408d8df2 0x234382802d00a6 0x65a016c6f900c2 0x13d2029c101047a))) (q (q (w 0x9f40f3801b08fa 0x47c556401b841a 0xac420d825e811b 0x23437782c5041e) (w 0x160c11b801b0dda 0xd2407880c70b5a 0x15bc267850b09da 0x193c2e6858b0542)) (q (w 0x109c214842b00de 0x1342a381f70d9a 0x1bdc07480850456 0x2dac37386fb0df2) (w 0x155425a80ca8037 0xb43768b2d0052 0x5dc53d86ef04f6 0xb0c17182df05c2))))) (q (q (q (q (w 0x6c1ff86cd0b16 0x2dac07480850a8e 0x1bdc0018afb0d1a 0x6e37d86f90dea) (w 0x6e00d80510df1 0x22ec014c0731495 0x6740f3402d835a 0x1b6436f82bc80a3)) (q (w 0xb0c132406f9776 0x74448e821c80e7 0x6a400a408d8f1a 0x22840d681d103ba) (w 0x32e43e88a0817b 0xc08788e51805 0xc601810e81b3 0xa3403081a2823f))) (q (q (w 0x47c13d823b17c2 0x40407d80d90f7e 0x3663d98003021e 0x3404fc09f0eed) (w 0x2af406588b70f82 0x292c5d980950a96 0x220c161802d1176 0x1e340d6824314b6)) (q (w 0x36402685dd0f66 0x1ae428b8122805b 0x93413481f110fa 0x1dc2c182050406) (w 0xbdc16282350f82 0x1ddc1e480e513fa 0x9ec0bb82c314ee 0x1ec43c6801b0006)))) (q (q (q (w 0x17743d9871b0f6a 0x65402e8589009a 0x15541fa82748197 0x28c27a84990412) (w 0x142c54887bb08b2 0xc0ce8a6d024a 0x6543dc81f70542 0x3941148b2a81cb)) (q (w 0x25ca072c1950006 0x1eea07dc27700ae 0x3ec0ce8129062e 0xc06580e50f7e) (w 0x3640fb86350f1a 0x1eea065c02d0f72 0x27a072c1291666 0x29b43e0800d077a))) (q (q (w 0x1c7407287bf0286 0x6840d581c3043e 0x18d43d98003033a 0xb43dc80d903ee) (w 0x23741e4402d8196 0x28fc0f980f900ee 0x9dc13980cd01ce 0xb63c6801b005a)) (q (w 0x545ff82610eed 0x7fc02b80770102 0x1a543d8878d040a 0x2f8411d40158036) (w 0x9a4264828f0f7e 0x540d0826d0386 0x1ecc065802d04f6 0x77c5458030802b)))))) (q (q (q (q (q (w 0x70c127824b1506 0x872016c1bb011a 0xb458c803183a2 0x78c3bb80d30d72) (w 0x1d843c6827b0cb6 0x7343e0402d833a 0x6540e8815d0262 0x334504825e811b)) (q (w 0x2343bb86d30426 0x169420a89170a16 0xb43b087b1110a 0x17742a385cd002a) (w 0xc00d87b3009a 0x3e40858a7e813f 0x1ae442480d30eee 0x1d843d8801b013e))) (q (q (w 0xa040f140cb802a 0x3662a385cd01a6 0x21a43e0800d06dd 0x6fc28581c316f6) (w 0x1ae444285a5082a 0x6743b0867101b2 0x151c2e68015005a 0x6c3d9804d0bba)) (q (w 0x2dca006c0cb0006 0x5c06a80490432 0x196c17b86d3103e 0x1c6c3da87770792) (w 0x151c2e6805d0b12 0x10142008262802f 0x99411d88710472 0x177438d87b5123a)))) (q (q (q (w 0x1d842a385cd009a 0x12c00040498f7e 0x8d402440018846 0xc3d98017001a) (w 0x1d8400d87b1033a 0x1cc15e4049802a 0x343df80490216 0x67402685dd002e)) (q (w 0x6c3d880150ec2 0x444000400d8006 0x1c6c36c834b085e 0x27c0df80f28003) (w 0x1ae448e88850b4a 0x8240f481e701a6 0xc0ce802d001a 0x1342ee87b30036))) (q (q (w 0x543b085470b9a 0x22c0e2802e801b 0x4e40468abd017e 0x22142d2850b0492) (w 0x1ec4001827b123a 0x90452e40178f66 0x8842da85af033e 0x1c411987bb02a2)) (q (w 0x82400b81e702ee 0x177438d87b50006 0x7dc15085470b9a 0x1d8406b80d50002) (w 0x1742c48617002a 0x6c3d887b3009a 0x9741188150802f 0xb602e85890466))))) (q (q (q (q (w 0x81415e80810dbd 0x1260bb86950586 0x1ee452d88e300dd 0x115c0c387bb0146) (w 0x1264285808d09ea 0x247444285a5082a 0xb4024827b04b6 0x354000812b002e)) (q (w 0x1ec400d800301ae 0x17430b85890f66 0x543b081f70542 0x3400d8279001a) (w 0x1ae45a188788003 0x16243d9801b0002 0x3400a876100ba 0x207c03b89268003))) (q (q (w 0x43bb83c905ee 0x162400a8761001a 0x1ec400d800300ba 0x3650581b68003) (w 0x802000c00116d5 0x7cc07c807b022e 0x1c343b380bb019e 0x5602e85890236)) (q (w 0x17c3b140178502 0x78a00bc0eb002e 0x2dac0698879147a 0x173402e8589002a) (w 0x8cc0f140158a8e 0x544bd876303e6 0x151c2e680eb002e 0x275c05c8778802b)))) (q (q (q (w 0x8440a982c30356 0x42c38f87c50f22 0x1c7c3e2827e802f 0x1e403d8017050e) (w 0x1342ee80f903e6 0x400a8b6b0a8e 0x343bc402d8036 0x43408a817d0db6)) (q (w 0x1e440d5802d012e 0x1dc4fb80f90216 0x400a8b6b03e6 0xfd4175400d8036) (w 0x8a413b802d9656 0x9ec14587cf001a 0x3e45b5807b002e 0x1342ee854703e6))) (q (q (w 0xc00d8001002a 0xe8c1be822a801b 0x5e02e86050756 0x2dc02789bb0745) (w 0x534068871f0f8a 0x187c0a680170086 0x402e8605009a 0x2532024c01b001a)) (q (w 0x10e401387d11242 0x84411582c3084e 0x2a6405b80ed0756 0x2dac4fb804307fe) (w 0x1240a8807700f2 0x1f1438f800d01a2 0x13430f85dd01d6 0x400a805d0b12)))))))) (q (q (q (q (q (w 0x45c10c400d8036 0x33c0f980f900f6 0x5602e85890236 0x5ec0c287170a3d) (w 0x82c330801502f2 0x7dc15080bb040e 0x1024026861f07c6 0x266a00ac4070806)) (q (w 0x54024c46b08da 0x34021804d0c9e 0x6c001804d0c3e 0x124c029400d8002) (w 0xb200ac003141e 0xc0d68a4b0452 0xb2021cb6b005b 0x2daa016cb6b052a))) (q (q (w 0x66419b84a511ae 0xa3c4c586b7002a 0xb400680430526 0x1a2c0328040802b) (w 0x1a9c0ad807716d6 0x6c1d9801502da 0xa3c4c586bb0002 0xb400680430526)) (q (w 0x1acc2f28030802b 0x25540f0862b16d6 0x1b2c21686b70766 0xa3c149898b002a) (w 0xb435d804304f6 0xbd200ac00d0002 0x124c4c5402d83b6 0xab4016833f031a)))) (q (q (q (w 0x10a41ff86a704a2 0x25540748143010a 0xf8c38b86cb0766 0x1afc35b804d0c3e) (w 0x51a016c5390d76 0x105462483fd0162 0x38c14a8857110a 0xc00a802d16d6)) (q (w 0x1f200ac00d0002 0x80c5248055015a 0xfc043816b01ee 0xc941f08103020a) (w 0x2c427c81091712 0xb642b8313077e 0x91c5c481b701f9 0xc941a780a910ea))) (q (q (w 0xb41fe830f067a 0xc57288570412 0xb603080e316d6 0x74c01fc02708b9) (w 0x181408981c302fa 0x106187832f00ba 0x104021c0310365 0xa3413d804d0bba)) (q (w 0x181401f4041861e 0x62201fc32f00ba 0x117403b808f14ca 0x4401f81ef10fa) (w 0xd341a980ff0082 0x187c5b5833d064a 0xa3402e8605009a 0x6ac4a0403f865e))))) (q (q (q (w 0x1a01fcb6b007e 0x38c5b580990062 0x1342ee800300c2 0x10613d80428063) (w 0x1e1c279850f01e9 0x1df43c0807d0f06 0x1742c4811b023a 0x2d5a021c1f70542)) (q (w 0x1f243bc87cb0552 0x54404d81770086 0x1742c481f3002e 0x1f42025c1f70542) (w 0x2da4210405381b6 0xf8c0c58043184e 0x25c05a80ab00a6 0x74c091856d0046))) (q (w 0x9c033891503de 0x13430f804b00ee 0xefc189805d0c2e 0x2dac00181350386) (w 0x47 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,639008),(1,114),(3,98967590600839),(4,13087424545),(6,6509821977),(8,98967590600851),(10,136901479374880),(11,436892599731879950),(13,262174),(15,1058470170803470504),(16,111834013960417611940257874),(17,12455204430959133546569478625332967800433168980676071773175839),(18,7158160958848662446218),(19,1392655),(20,1040432131384664214),(21,66497856892333821558685842),(22,916170538234496304408824061983),(23,6789108968389117878408),(24,58639654570372547295510560),(25,52896887902251792209158279),(27,1053895095537590298),(28,53803656103483601624416289),(31,2765605497463663627000108176210149685531893792),(32,53173055081905237604400480871297237024),(34,138550948626493),(35,7969808679346279465096),(36,202316918300751),(38,413),(40,1396207697464320050),(43,11745411211),(44,6751778579393078878234),(45,7526992244335807979656),(46,428),(48,12282306713),(51,57128497273344510236213390),(52,6899906538517992513686),(56,11806974655902626807840),(58,76170185786419901387513882),(68,109417084888105854285119562),(73,936844939559182369),(74,1117019716349010086),(80,424),(82,6863013050369298194547),(83,66497856892333821558620298),(87,3935252985086934549329900477726854),(94,1040434330542137512),(95,1049437680969285774),(99,1837523629186318408),(100,1396182408629633046),(111,960673812940915499691307376719),(116,53332220174368),(119,37783396492986988374745143),(120,14315123814493904920648),(124,17594266632214),(128,15705333875),(131,65288783381669163635449991),(135,15436898419),(137,6863013045421294633075),(140,6899902034917157068915),(141,10551947481160811274251),(144,134705007009907),(145,9150688572223633391731),(147,16643981345),(150,7158178969948368552070),(154,7785363769252576936051),(155,6899906538517992652950),(157,8670811983992417558643),(162,76472675504797274000932979),(164,6899902032168378056819),(165,32989308665882),(167,8634112117639264075814),(168,1288047087694594062),(169,15975668589028874379286),(170,1288046537603203086),(172,1277985),(175,109412029908202684592807978),(177,104576031409769848825667615),(178,517973337956999210),(179,8633895941007986835498),(183,138554169360426),(184,777520042879117319142489129015),(187,4026990624),(192,53332220182560),(195,8670987630975827435635),(198,116561924391106),(200,119310703411353),(204,1139532215182966941),(205,98968060395688),(209,98967791960232),(211,409845160357371918),(216,6899906535768945041562),(218,98967590625448),(220,1121498023584948377),(222,4482892891504940055132043203412104),(224,851283145655648413),(225,98967590600871),(227,842272646657949843),(229,13355924648407215857675),(231,9187523502579907895438),(243,1396146674501828646),(244,1396146124410372118),(249,17594266599438),(250,53332488683599),(251,420),(254,563016481593065532),(256,1841990940500246534),(261,1747451636638908488),(268,1751918947952836614),(269,1769933346462318598),(270,96721223748140282277199904),(274,7342497225312352008643820904333318),(275,36573880323514957748928546),(277,53332488618016),(278,14351814606019314769930),(279,14351832620417824284678),(281,319503),(299,58830449360938),(300,486447589735653418),(303,63779392602162),(304,409860003831472142),(307,563003285842821152),(309,9039746868765344989338),(311,119303521820704),(312,16912449569),(319,3689583020615439302662),(322,6457018031068129533985),(328,3103575137393509075883569520582682),(333,287),(336,3449203),(337,990895282450432033),(410,100957333674368742474727496),(412,1245217),(449,12214255649),(456,921139219441970303187357958226),(482,1522266157712302098),(497,12986944727088460570656),(502,73752592536779443454320793),(548,69822624261714782268383377),(557,194620672491619),(585,139101979648157),(651,136901480038553),(657,1139547609688113333),(675,432),(689,1121530462130905259),(692,1414228700761120794),(705,224856839192610),(707,1504311682250915854),(708,3514655),(709,3547451),(722,136905573728409),(725,3187015),(742,3547447),(743,127005338247303),(747,14020088512500852293692),(748,1693419988130259000),(758,80273610948638),(762,14462490561363849658374),(770,3514703),(779,3514715),(794,3449191),(795,11585073225236054728730),(834,128104850071694),(835,102261091418145),(914,80273610948704),(932,7158183480145334296719),(1039,517946396431958042),(1061,65289410557456870878118033),(1071,1179681),(1090,136904768422041),(1091,56826413324833400558870668),(1092,3514721),(1104,127005875364010),(1105,1053968764360220768),(1110,1040432131183337622),(1122,129205167055014),(1130,78074721927201),(1141,85768349671451),(1147,16912711773),(1153,102816082665614),(1173,129205167054990),(1174,139102985822269),(1177,3481963),(1178,139104060407989),(1179,103915594293390),(1194,1585320401323024416),(1221,810742502202212376),(1225,1396146674501828630),(1227,846779546028187787),(1232,12987052816778052313120),(1235,32438948806682),(1258,57128644878783260614418486),(1282,846779546028318867),(1285,842273747780214938),(1287,1139539913106366621),(1299,1058470170870497418),(1300,129207784259722),(1306,103366643761299),(1316,129204361502859),(1317,1040432681274695830),(1338,873801694353678506),(1339,873801694353678509),(1353,842269349196808334),(1365,96218610016391),(1371,873799495061987494),(1394,101167352135833),(1401,1058452577677959343),(1407,98967590600800),(1414,873792346222944394),(1422,1067480117562171565),(1433,129207784300683),(1443,130872676851655803004182571),(1461,174),(1469,1139547609419391129),(1496,842259452384034912),(1497,127008761127081),(1498,517946946456313882),(1524,639009),(1534,1058448729051619497),(1537,127005942538415),(1555,56825306493165181198278796),(1557,657601420891791393),(1560,842258351462817825),(1563,11745321099),(1578,6510297121),(1579,15704342561)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1968179 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x7c0ea8b33144d 0x10409a81c30046 0xfc1fe83130062 0xa84016827b051a) (w 0x151c0fb85dd0b16 0x6c001810f009a 0x38c5b580150002 0x2cc613401f80c2)) (q (w 0x44c04180450182 0x48c2b681ef014a 0x228405e820500ae 0x6b400181770586) (w 0x66c58e8a4b04f6 0x38c0148061115a 0x9bc00a801f16d6 0xa242ec401f8002))) (q (q (w 0x100406385830a22 0x1aac35f86c301d2 0x26841f1804d0cce 0x1b2435d805d1112) (w 0x25420c80208047 0x54c6018335019a 0xecc4aa80f10b56 0x7dc15085470c0a)) (q (w 0x11e402e88891342 0x6c0018023035a 0x1b2435f86bb0002 0x2dac0068015003e) (w 0x262c05f81ce802b 0x1b143648a0f0a46 0x1dc10580df1342 0x3e40a8822d16d6)))) (q (q (q (w 0x187c1f186ab0d7e 0x1742c4811b009a 0x1a9c1ff83d5084e 0x864078401f885e) (w 0xe841d180190682 0x7c00cc117083a 0x99c11581810d96 0x1624302811b0766)) (q (w 0x1aec35f86ab00ba 0x46c00c401f8d62 0x8140ce80c88033 0x861ea860d0816) (w 0x9ec0b58b0d020d 0x264c36d8119025a 0x85408687790292 0x8410c822f012e))) (q (q (w 0x1e403d814d0d2e 0x5400f8b6b00ee 0xc00d8001001a 0x42c1ff85470b9a) (w 0x13c10040218f22 0xe8c06b80d5018e 0xf5401081f3002e 0x1742c486050032)) (q (w 0x6c000822b0302 0x84c11981e8802f 0x2fa010c5470b9a 0x22142d2868504d6) (w 0x1de454980270372 0xe9403b814d0042 0x5c4d083410f9e 0x7c5b5810b0032))))) (q (q (q (q (w 0x6c000800d002a 0x187c0c0822b0006 0x1743028589009a 0x40c0b588f6802f) (w 0x169405f825516f6 0x872010cb6b110a 0x240c010827b0372 0x59419a402196d6)) (q (w 0xdf41c281c90f96 0xa0c063821d00e2 0x2dac01087cf1342 0x40068015003e) (w 0x187c2ee80030036 0xf5402e8605009a 0x17dc0c083ff0456 0x15bc3e840218f22))) (q (q (w 0x97c16185590a16 0x843bc82130c6e 0x162c0018697078a 0x8ac1ea84270a8e) (w 0x3e406a80cd0302 0x1742c4815100ee 0x120a010c60b0036 0x10641c8845b0466)) (q (w 0x26841a083490742 0x8413380f101be 0x80410c86310cc6 0x54406b80d500f2) (w 0x6c000801701f2 0x1624026861f0006 0xa8431a805d0c0a 0x60411583d503ee)))) (q (q (q (w 0x77c2678166802f 0x27540a285710392 0x86c2fa4021884e 0x52c496825e8047) (w 0x1d6c011809d0786 0x3e40a8807b0042 0x99c08d80190ee2 0x545b580170ec6)) (q (w 0xc00d8001001a 0x17430285890302 0x1cda00bc22b084e 0x9ec29e850b0b4a) (w 0x5ec38681e709ea 0x66001817902ea 0xa8400c8049002d 0x7dc0c0864f0b9a))) (q (q (w 0x5400f804d0a8e 0x3600d8001001a 0x54440f81c9004d 0x3200ac05d0b12) (w 0x52006c0010766 0x85c13f4015823a 0x9c16281c9134e 0x98402c807900f6)) (q (w 0x1d9408e87d30e46 0x6c00087c3002a 0x343bd800d0006 0x6c14d8150802b) (w 0x2bfc0e881b0802f 0x2ecc0af87d68033 0x2adc08087d90392 0x63c0d08bfd026e)))))) (q (q (q (q (q (w 0x2dac50587950032 0x2840f98933019a 0xc00b810b11d6 0x543e180010036) (w 0x228c12b4017801a 0x8143ec81ad06d2 0x9c5b581c903be 0x4001801700ee)) (q (w 0x5e00a800d0f86 0xdc213893502dd 0x7243ec8259099e 0x71c47540198f86) (w 0x1c9457f80190216 0x95c45185cf034a 0x7440ee87d906d2 0x81449586990392))) (q (q (w 0x663e18077004e 0x6bc0e08749015d 0xda42c3401f834a 0x231408087d9092e) (w 0x89200fc795003e 0x43c0c387d91146 0x35436e810b003e 0x7cc0d3815101ae)) (q (w 0x18141528b6b0032 0x162408d80a11266 0x5c3e1876500ba 0x34000801b0006) (w 0x2ed40014001802a 0x3637c87c3023a 0xbfc2a38b47103d 0x2dac37c811d001a)))) (q (q (q (w 0x3600180010f86 0x18144518449003d 0xda402e801904ae 0x29d457981c918ae) (w 0x2dac3d986f90f2a 0x217c0ac80030f86 0xda400f8088802b 0x315c5d886051266)) (q (w 0x2aac02e80a10032 0x540e082df0276 0x56442f800d0ef6 0x1f0c5b587b30df2) (w 0x49a006c0030002 0x10c42198517044e 0x28a40a78209041e 0x1f5c0ce814b0522))) (q (q (w 0x9c445081ff021e 0x30457f82e303da 0x1dec3928025023a 0x19c0e0808100fe) (w 0x2dac39187950586 0x18407186f902b2 0x217c00187c30672 0x56000800d0eca)) (q (w 0x5541d3801d0045 0x57c0e581c9004e 0x47439187d71146 0x15a4456401786d2) (w 0xf0c00b40199142 0x5e37c8c5702c6 0x28a401281d515fd 0x6408780171492))))) (q (q (q (q (w 0x181430b858b1266 0x1742a380a10b12 0x2dac07587b30f2a 0x1d9442f80030672) (w 0x5e37c87c3023a 0x5c3bd8a7700d1 0x1d940718061002a 0xce45b58795001a)) (q (w 0x30c415e400d8002 0x16a002c0050446 0xec060888700da 0x140da815910be) (w 0x40ab8a35140a 0x1a002cb6b001a 0x217c6158aab0066 0x1e5b5815702b2))) (q (q (w 0x11c0c8806d11a9 0x30ac00480e1006a 0x1c42f828502b2 0x2dac006800102ae) (w 0x265c0ac4005800a 0x165b58001000a 0x260708035008d 0x212c12783ed0319)) (q (w 0x5605a81910206 0x5e00081610019 0x40c13d830102e1 0x162c00485ed01ba) (w 0x7d42a383ff0b9a 0x217c5f48157084e 0x56406180050d0e 0x940008383001a)))) (q (q (q (w 0xc00b8b6b0de6 0x1b406e80148013 0x24053802b0282 0x55c06180170de6) (w 0x442f8159000a 0x68c01d805a8013 0x5640ab806b00da 0x2dac004800710be)) (q (w 0x110a00ac001001a 0x309c0858c5500ea 0x3740de803d0332 0x54053885f0182) (w 0x1c0098157000a 0x400681590012 0x7ec40f8038802f 0xe3c0fc80910392))) (q (q (w 0xec0088017072a 0x29c0de810b0166 0x3740608015184e 0xc00480070026) (w 0x1a1c42f815902ae 0x4002800d16d6 0xf4062818c800b 0x235409e82a3071e)) (q (w 0x18c03f8c370126 0x217c002800f0016 0x34000815702b2 0x7f4138400596d6) (w 0xf42b18199024e 0x3c16188d50406 0xc0028121084e 0x217c03f815900c6))))))) (q (q (q (q (w 0x7d2004cb6b0002 0x109c5f4800907fe 0x6d2004c00d0002 0x80c09f803b0186) (w 0x1fc0ab8c3711aa 0x24dc0ac885f00c6 0x2dac000885f00fe 0x49a004c009000a)) (q (w 0x9c4343838301de 0xb8416b8ae50b4a 0x3154161824504a6 0xc006800502b2) (w 0x10b40fa400b8002 0x6440d1849304e2 0xbc081803b07fe 0x1c00980dd0182))) (q (q (w 0x245b581570016 0x217c0ac8be918aa 0xe0a003c001001a 0x1a1c0d1817100c2) (w 0xb0c5b582df05c6 0x4001800d02b2 0x14003824b04f6 0x175a004c58b0b9a)) (q (w 0x19c40048271085a 0x31541618547009a 0x40068003000a 0x7fc2e680508013) (w 0x1a1c0f685470426 0xa641c181c10346 0x92c0048127052a 0x140ac800704f6)))) (w 0x34000800316d6 0x10672 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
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
  have Z887 := (m.upC 17 0 [16, 25] (by decide))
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
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1178 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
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
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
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
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1455 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1659 := (m.sepC 32 (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1720 := (m.upC 33 0 [35, 41] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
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
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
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
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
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
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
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
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [63, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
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
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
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
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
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
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h24 h32 h55 h56 h59 h61 h79 h95 h107 h111 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u111 Z3251 111) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u112 := (R u127 (R u111 (R u107 Z2414 107) 111) 127)
  have u109 := (R u127 (R u111 (R u107 Z2420 107) 111) 127)
  have u103 := (R u127 (R u111 (R u107 Z2425 107) 111) 127)
  have good : Claims4 f s1968179 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1178 u88 88) u119 119),Z2235,Z3682⟩,⟨Z332,(R u32 Z1400 32),(R (R Z2616 u55 55) u59 59),Z3882⟩,⟨Z613,(R u32 (R u24 Z1620 24) 32),Z2958,(R Z3976 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R u34 Z1917 34),Z3327,Z4059⟩⟩,⟨⟨(R u65 Z117 65),Z1265,(R (R Z2299 u47 47) u61 61),Z3759⟩,⟨(R u1 Z423 1),(R Z1445 u96 96),(R u56 Z2664 56),(R Z3915 u8 8)⟩,⟨Z652,(R u98 Z1732 98),Z2992,(R Z3998 u109 109)⟩,⟨Z948,(R (R Z1979 u47 47) u55 55),Z3463,Z4093⟩⟩,⟨⟨(R Z191 u66 66),(R u18 Z1306 18),Z2375,Z3806⟩,⟨Z486,(R (R Z1499 u95 95) u125 125),Z2733,Z3933⟩,⟨Z720,(R u34 Z1801 34),(R (R Z3092 u59 59) u64 64),(R Z4018 u23 23)⟩,⟨(R u82 Z1010 82),Z2070,Z3559,(R Z4113 u103 103)⟩⟩,⟨⟨Z244,(R Z1363 u59 59),Z2537,Z3848⟩,⟨(R u107 Z547 107),Z1545,(R Z2801 u120 120),Z3958⟩,⟨(R u32 Z787 32),Z1850,(R (R Z3201 u61 61) u64 64),(R Z4038 u103 103)⟩,⟨Z1065,(R u98 Z2152 98),Z3616,Z4141⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1235,Z2242,Z3697⟩,⟨Z388,(R u32 Z1407 32),Z2624,Z3886⟩,⟨Z617,(R u34 (R u1 Z1666 1) 34),(R (R Z2964 u123 123) u125 125),(R Z3981 u23 23)⟩,⟨(R u82 Z901 82),(R u98 Z1936 98),Z3337,Z4064⟩⟩,⟨⟨(R u65 Z127 65),Z1273,Z2330,Z3763⟩,⟨(R u65 Z440 65),Z1453,Z2683,(R Z3919 u79 79)⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1740 98),Z2998,Z4003⟩,⟨Z952,Z2011,Z3488,Z4099⟩⟩,⟨⟨(R u1 Z206 1),(R u82 Z1323 82),(R (R Z2379 u109 109) u112 112),Z3813⟩,⟨(R Z509 u66 66),(R u32 Z1504 32),(R (R Z2750 u119 119) u125 125),Z3938⟩,⟨Z726,(R u34 Z1813 34),Z3111,(R (R Z4024 u23 23) u109 109)⟩,⟨Z1023,(R u107 Z2093 107),Z3577,(R Z4127 u109 109)⟩⟩,⟨⟨Z283,Z1369,(R u34 (R u18 Z2551 18) 34),Z3860⟩,⟨(R Z559 u79 79),(R Z1549 u96 96),(R u56 (R u24 Z2875 24) 56),(R Z3962 u79 79)⟩,⟨(R u32 Z796 32),Z1866,Z3223,Z4044⟩,⟨Z1074,(R u98 Z2160 98),Z3632,Z4149⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1247,(R u107 Z2257 107),Z3733⟩,⟨(R Z403 u88 88),Z1428,(R (R Z2642 u119 119) u123 123),(R Z3901 u8 8)⟩,⟨Z622,(R u98 (R u65 Z1692 65) 98),Z2969,Z3985⟩,⟨(R u82 Z907 82),(R u98 Z1943 98),Z3424,(R Z4084 u109 109)⟩⟩,⟨⟨Z139,Z1282,Z2335,Z3774⟩,⟨(R u65 Z447 65),(R Z1470 u61 61),(R Z2696 u120 120),Z3923⟩,⟨Z698,Z1752,Z3013,Z4008⟩,⟨Z963,(R u56 Z2017 56),Z3496,(R (R Z4104 u103 103) u109 109)⟩⟩,⟨⟨(R u65 Z225 65),(R u82 Z1331 82),(R (R Z2458 u47 47) u64 64),Z3827⟩,⟨Z517,(R u32 Z1513 32),(R u56 Z2755 56),(R Z3943 u23 23)⟩,⟨(R Z748 u47 47),(R u98 Z1828 98),(R (R Z3119 u123 123) u128 128),(R Z4028 u23 23)⟩,⟨Z1051,(R u34 Z2119 34),Z3591,(R Z4132 u109 109)⟩⟩,⟨⟨Z293,(R Z1388 u95 95),(R u98 (R u82 Z2577 82) 98),Z3873⟩,⟨Z590,(R u63 (R u32 Z1560 32) 63),Z2920,(R Z3967 u79 79)⟩,⟨(R (R (R Z828 u79 79) u96 96) u112 112),Z1877,(R (R Z3227 u125 125) u128 128),Z4049⟩,⟨(R u82 Z1109 82),(R u107 Z2200 107),Z3641,Z4156⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1259,Z2281,Z3741⟩,⟨(R u1 Z408 1),Z1440,Z2647,(R (R Z3909 u8 8) u112 112)⟩,⟨Z632,(R u34 Z1720 34),Z2978,Z3992⟩,⟨(R u82 Z914 82),(R u98 Z1950 98),Z3456,Z4089⟩⟩,⟨⟨Z176,(R u18 Z1293 18),Z2343,Z3791⟩,⟨Z455,Z1490,(R (R Z2722 u55 55) u61 61),(R Z3928 u103 103)⟩,⟨Z709,(R u107 Z1781 107),Z3071,Z4014⟩,⟨Z967,(R (R (R Z2058 u103 103) u112 112) u120 120),Z3521,(R Z4108 u103 103)⟩⟩,⟨⟨(R u65 Z233 65),Z1341,Z2499,Z3832⟩,⟨(R Z536 u43 43),Z1533,Z2787,(R Z3949 u103 103)⟩,⟨(R u32 Z780 32),(R u98 Z1838 98),Z3196,(R Z4033 u23 23)⟩,⟨Z1058,(R u34 Z2137 34),Z3602,(R Z4136 u112 112)⟩⟩,⟨⟨Z315,(R (R Z1393 u95 95) u123 123),Z2594,Z3878⟩,⟨Z603,(R u63 Z1572 63),(R (R Z2938 u59 59) u61 61),(R (R Z3972 u79 79) u112 112)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1905,Z3319,(R Z4055 u109 109)⟩,⟨(R Z1126 u88 88),(R u111 (R u107 Z2209 107) 111),Z3652,Z4161⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z1179 u88 88) u95 95) u119 119),Z2236,Z3684⟩,⟨(R (R Z348 u79 79) u103 103),(R u32 Z1401 32),(R (R Z2619 u55 55) u59 59),Z3883⟩,⟨Z614,(R (R u32 Z1629 32) u64 64),(R (R Z2959 u123 123) u125 125),(R Z3978 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1918 34),Z3328,Z4060⟩⟩,⟨⟨(R u65 Z118 65),Z1267,(R (R Z2300 u47 47) u61 61),Z3760⟩,⟨(R u1 Z424 1),(R Z1446 u96 96),(R Z2671 u20 20),(R Z3916 u8 8)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1735 98),Z2994,(R Z3999 u112 112)⟩,⟨Z949,(R (R Z1982 u47 47) u55 55),Z3464,Z4094⟩⟩,⟨⟨Z194,(R u82 Z1316 82),(R (R Z2376 u109 109) u112 112),Z3808⟩,⟨Z497,Z1500,Z2745,Z3934⟩,⟨Z721,(R u34 Z1802 34),(R (R Z3093 u59 59) u64 64),(R Z4020 u23 23)⟩,⟨(R u82 Z1011 82),Z2083,Z3560,(R (R Z4124 u109 109) u112 112)⟩⟩,⟨⟨Z275,(R Z1364 u59 59),Z2538,Z3849⟩,⟨(R u107 Z548 107),Z1546,(R Z2802 u120 120),Z3959⟩,⟨(R u32 Z789 32),Z1852,Z3220,(R Z4040 u109 109)⟩,⟨Z1069,(R u98 Z2154 98),Z3618,Z4144⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1236,(R Z2247 u43 43),Z3706⟩,⟨(R Z400 u88 88),(R u32 Z1413 32),Z2630,(R Z3895 u8 8)⟩,⟨Z618,(R u34 (R u1 Z1668 1) 34),Z2965,(R Z3982 u23 23)⟩,⟨(R u82 Z902 82),(R u98 Z1937 98),Z3339,(R Z4079 u103 103)⟩⟩,⟨⟨(R u65 Z128 65),Z1274,Z2331,Z3764⟩,⟨(R u65 Z441 65),Z1455,Z2693,Z3920⟩,⟨Z671,(R u98 Z1742 98),Z3001,Z4005⟩,⟨Z960,Z2013,Z3491,Z4100⟩⟩,⟨⟨(R u1 Z207 1),(R u82 Z1325 82),Z2446,Z3817⟩,⟨(R Z510 u66 66),Z1507,(R Z2751 u125 125),Z3939⟩,⟨Z727,Z1824,Z3112,(R (R Z4025 u23 23) u112 112)⟩,⟨Z1043,(R u107 Z2106 107),Z3578,(R Z4128 u109 109)⟩⟩,⟨⟨Z287,Z1370,(R u34 (R u18 Z2557 18) 34),Z3861⟩,⟨Z565,(R Z1550 u96 96),(R u56 (R u24 Z2878 24) 56),(R (R Z3963 u23 23) u79 79)⟩,⟨Z814,Z1867,(R (R Z3224 u125 125) u128 128),Z4045⟩,⟨Z1075,(R u98 Z2163 98),Z3633,Z4150⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1248,(R u107 Z2258 107),Z3735⟩,⟨(R Z404 u88 88),Z1429,(R Z2644 u123 123),(R Z3902 u8 8)⟩,⟨Z628,(R u98 (R u65 Z1694 65) 98),Z2971,Z3986⟩,⟨(R u82 Z909 82),(R u98 Z1944 98),Z3437,(R Z4085 u112 112)⟩⟩,⟨⟨Z141,Z1285,Z2337,Z3784⟩,⟨(R u65 Z449 65),(R Z1471 u61 61),(R Z2699 u120 120),Z3924⟩,⟨Z702,Z1765,Z3015,Z4011⟩,⟨Z964,(R u56 Z2019 56),Z3498,(R (R Z4105 u103 103) u112 112)⟩⟩,⟨⟨(R u65 Z227 65),(R u82 Z1332 82),(R (R Z2459 u47 47) u64 64),Z3829⟩,⟨Z518,(R u32 Z1516 32),(R u56 Z2756 56),Z3944⟩,⟨(R Z749 u47 47),(R u98 Z1829 98),(R (R Z3120 u123 123) u128 128),(R Z4029 u23 23)⟩,⟨Z1052,(R u34 Z2125 34),Z3594,(R Z4133 u112 112)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1389 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3874⟩,⟨Z593,(R u63 (R u32 Z1563 32) 63),(R (R Z2933 u59 59) u61 61),(R Z3968 u79 79)⟩,⟨Z830,Z1888,(R (R u63 (R (R (R (R Z3247 u47 47) u55 55) u59 59) u61 61) 63) u64 64),Z4051⟩,⟨(R u82 Z1119 82),(R u111 (R u107 Z2201 107) 111),Z3642,Z4157⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),Z1260,Z2283,Z3745⟩,⟨(R u1 Z417 1),(R Z1441 u96 96),(R u56 Z2652 56),(R Z3910 u8 8)⟩,⟨Z633,(R u34 (R Z1729 u2 2) 34),Z2989,(R Z3993 u103 103)⟩,⟨(R u82 (R Z916 u66 66) 82),Z1955,Z3458,Z4090⟩⟩,⟨⟨Z184,(R u18 Z1297 18),Z2345,Z3799⟩,⟨Z459,(R (R Z1495 u95 95) u125 125),(R (R Z2724 u55 55) u61 61),(R Z3930 u109 109)⟩,⟨Z716,(R u107 Z1792 107),Z3085,Z4015⟩,⟨(R u82 Z998 82),(R (R (R Z2061 u103 103) u112 112) u120 120),Z3524,(R Z4109 u103 103)⟩⟩,⟨⟨(R u65 Z237 65),Z1344,Z2511,Z3835⟩,⟨Z541,Z1534,Z2788,(R Z3951 u109 109)⟩,⟨Z781,(R u98 Z1839 98),(R (R Z3198 u61 61) u64 64),Z4034⟩,⟨Z1059,(R u98 Z2145 98),Z3613,(R Z4138 u112 112)⟩⟩,⟨⟨Z318,Z1394,Z2597,Z3879⟩,⟨Z605,(R u32 (R u24 Z1608 24) 32),Z2946,(R Z3973 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1906 34),Z3321,(R Z4056 u112 112)⟩,⟨Z1167,(R u111 (R u107 Z2214 107) 111),Z3668,Z4165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R (R Z1180 u88 88) u95 95) u119 119),Z2240,Z3686⟩,⟨Z380,Z1404,(R (R Z2620 u55 55) u59 59),Z3884⟩,⟨Z615,Z1659,(R (R Z2960 u123 123) u125 125),(R Z3979 u79 79)⟩,⟨(R u18 Z887 18),(R u34 Z1922 34),Z3333,Z4062⟩⟩,⟨⟨(R u65 Z125 65),Z1268,(R (R Z2302 u47 47) u61 61),Z3761⟩,⟨(R u65 Z434 65),Z1447,Z2681,(R Z3917 u8 8)⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1736 98),Z2995,(R Z4000 u112 112)⟩,⟨Z950,(R (R Z1983 u47 47) u55 55),Z3465,Z4097⟩⟩,⟨⟨(R u1 Z195 1),(R u82 Z1319 82),(R (R Z2377 u109 109) u112 112),Z3809⟩,⟨Z498,(R u32 Z1501 32),(R (R Z2747 u119 119) u125 125),Z3935⟩,⟨Z722,(R u34 Z1810 34),(R (R Z3094 u59 59) u64 64),(R Z4021 u23 23)⟩,⟨(R u82 Z1012 82),(R Z2086 u43 43),Z3572,(R Z4125 u109 109)⟩⟩,⟨⟨Z276,(R Z1366 u59 59),Z2539,Z3854⟩,⟨(R u107 Z554 107),(R Z1547 u96 96),(R Z2805 u120 120),Z3960⟩,⟨Z790,Z1854,Z3221,(R Z4041 u112 112)⟩,⟨Z1070,(R u98 Z2157 98),Z3619,Z4147⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1239,(R u107 Z2252 107),Z3725⟩,⟨Z401,Z1423,Z2636,(R (R Z3897 u8 8) u79 79)⟩,⟨Z619,(R u34 (R u1 Z1669 1) 34),Z2966,Z3983⟩,⟨(R u82 Z903 82),(R u98 Z1938 98),Z3341,(R Z4080 u103 103)⟩⟩,⟨⟨(R u65 Z129 65),Z1277,Z2332,Z3765⟩,⟨(R u65 Z443 65),Z1464,(R Z2694 u120 120),Z3921⟩,⟨Z694,(R u98 (R Z1745 u66 66) 98),Z3003,Z4006⟩,⟨Z961,(R u56 Z2014 56),Z3493,Z4101⟩⟩,⟨⟨(R u1 Z211 1),(R u82 Z1328 82),Z2448,Z3823⟩,⟨Z512,Z1510,(R (R Z2752 u119 119) u125 125),(R Z3940 u79 79)⟩,⟨Z735,(R u98 Z1826 98),Z3113,(R Z4026 u23 23)⟩,⟨(R (R Z1044 u22 22) u23 23),(R Z2115 u109 109),Z3579,(R Z4130 u109 109)⟩⟩,⟨⟨Z288,Z1375,(R u34 (R u18 Z2560 18) 34),Z3866⟩,⟨Z575,(R Z1552 u96 96),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3964 u79 79)⟩,⟨(R (R (R Z826 u79 79) u96 96) u112 112),Z1868,(R (R Z3225 u125 125) u128 128),Z4047⟩,⟨(R u82 Z1107 82),Z2166,Z3635,Z4151⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1251,(R u107 Z2259 107),Z3738⟩,⟨(R Z405 u88 88),Z1430,(R (R Z2645 u119 119) u123 123),(R (R Z3906 u8 8) u103 103)⟩,⟨Z630,(R u98 (R u65 Z1695 65) 98),Z2972,Z3990⟩,⟨(R u82 Z910 82),(R u98 Z1948 98),Z3451,(R Z4086 u112 112)⟩⟩,⟨⟨Z172,Z1286,Z2339,Z3787⟩,⟨(R u65 Z450 65),(R Z1473 u61 61),Z2700,Z3926⟩,⟨Z705,(R Z1770 u43 43),Z3016,Z4012⟩,⟨Z965,(R u56 Z2025 56),Z3505,(R Z4106 u103 103)⟩⟩,⟨⟨(R u65 Z231 65),(R u82 Z1334 82),(R (R Z2460 u47 47) u64 64),Z3830⟩,⟨Z524,(R Z1525 u22 22),(R u56 Z2767 56),Z3945⟩,⟨(R Z750 u47 47),(R u98 Z1836 98),(R (R Z3122 u123 123) u128 128),(R Z4031 u23 23)⟩,⟨Z1053,(R u34 Z2128 34),Z3595,(R Z4134 u112 112)⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1390 u95 95) u123 123),(R u98 (R u82 Z2586 82) 98),Z3875⟩,⟨Z594,(R u63 Z1566 63),(R (R Z2934 u59 59) u61 61),(R (R Z3969 u79 79) u103 103)⟩,⟨(R u18 (R u1 Z833 1) 18),(R (R Z1900 u103 103) u109 109),Z3317,Z4052⟩,⟨(R u82 Z1120 82),(R u111 (R u107 Z2203 107) 111),Z3644,Z4159⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1262,Z2285,Z3756⟩,⟨(R u1 Z420 1),(R Z1442 u96 96),(R u56 Z2653 56),(R Z3912 u8 8)⟩,⟨Z634,(R u98 Z1730 98),Z2990,(R Z3994 u103 103)⟩,⟨Z917,Z1959,Z3460,Z4091⟩⟩,⟨⟨Z185,(R u18 Z1299 18),Z2354,Z3801⟩,⟨Z471,(R (R Z1496 u95 95) u125 125),(R (R Z2726 u55 55) u61 61),(R Z3931 u112 112)⟩,⟨Z718,(R Z1795 u103 103),Z3087,Z4016⟩,⟨(R u82 Z999 82),(R (R (R Z2062 u103 103) u112 112) u120 120),Z3525,(R Z4111 u103 103)⟩⟩,⟨⟨(R u65 Z238 65),Z1349,Z2512,Z3837⟩,⟨(R u107 Z542 107),Z1535,Z2789,(R Z3952 u112 112)⟩,⟨(R u32 Z783 32),(R u98 Z1840 98),(R (R Z3199 u61 61) u64 64),Z4036⟩,⟨Z1063,(R u98 Z2148 98),Z3614,(R Z4139 u112 112)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),(R u32 Z1395 32),Z2598,Z3880⟩,⟨Z607,(R u32 (R u24 Z1617 24) 32),Z2947,(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1910 34),Z3324,Z4057⟩,⟨(R (R Z1176 u88 88) u95 95),(R (R u107 Z2220 107) u123 123),Z3670,Z4166⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1181 u95 95) u119 119),Z2241,Z3688⟩,⟨Z384,(R u32 Z1406 32),Z2623,Z3885⟩,⟨Z616,(R u34 (R u1 Z1663 1) 34),(R (R Z2961 u123 123) u125 125),(R Z3980 u79 79)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u98 Z1932 98),Z3335,Z4063⟩⟩,⟨⟨(R u65 Z126 65),Z1271,Z2329,Z3762⟩,⟨(R u65 Z437 65),Z1452,Z2682,Z3918⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1739 98),Z2997,Z4002⟩,⟨Z951,(R (R Z1984 u47 47) u55 55),Z3467,Z4098⟩⟩,⟨⟨(R u1 Z205 1),(R u82 Z1322 82),(R (R Z2378 u109 109) u112 112),Z3810⟩,⟨Z501,(R u32 Z1503 32),(R (R Z2748 u119 119) u125 125),Z3937⟩,⟨Z723,(R u34 Z1811 34),(R (R Z3096 u59 59) u64 64),(R (R Z4022 u23 23) u103 103)⟩,⟨(R Z1021 u88 88),(R Z2088 u43 43),Z3575,(R Z4126 u109 109)⟩⟩,⟨⟨Z281,(R Z1367 u59 59),Z2541,Z3858⟩,⟨(R u107 Z558 107),(R Z1548 u96 96),(R u56 (R u24 Z2872 24) 56),(R Z3961 u79 79)⟩,⟨(R u32 Z793 32),Z1855,Z3222,Z4042⟩,⟨Z1072,(R u98 Z2158 98),Z3620,Z4148⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1242,(R u107 Z2253 107),Z3726⟩,⟨(R Z402 u88 88),Z1424,(R (R Z2641 u119 119) u123 123),(R (R Z3900 u8 8) u23 23)⟩,⟨Z621,(R u98 (R u65 Z1689 65) 98),Z2968,Z3984⟩,⟨(R u82 Z906 82),(R u98 Z1942 98),Z3385,(R Z4083 u109 109)⟩⟩,⟨⟨(R u65 Z130 65),Z1280,Z2333,Z3773⟩,⟨(R u65 Z446 65),(R Z1469 u61 61),(R Z2695 u120 120),(R Z3922 u23 23)⟩,⟨Z695,Z1746,Z3004,Z4007⟩,⟨Z962,Z2016,Z3495,Z4102⟩⟩,⟨⟨(R u1 Z212 1),(R u82 Z1329 82),(R (R Z2456 u47 47) u64 64),Z3826⟩,⟨Z513,(R u32 Z1512 32),Z2753,Z3942⟩,⟨(R Z747 u47 47),(R u98 Z1827 98),(R (R Z3118 u123 123) u128 128),(R Z4027 u23 23)⟩,⟨(R (R Z1046 u22 22) u23 23),Z2117,Z3589,(R Z4131 u109 109)⟩⟩,⟨⟨Z289,Z1381,(R u34 (R u18 Z2561 18) 34),Z3868⟩,⟨Z579,(R u63 (R u32 Z1557 32) 63),Z2912,(R Z3965 u79 79)⟩,⟨(R (R (R Z827 u79 79) u96 96) u112 112),Z1875,(R (R Z3226 u125 125) u128 128),Z4048⟩,⟨(R u82 Z1108 82),(R u111 (R u107 Z2197 107) 111),Z3639,Z4152⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1254,(R Z2275 u112 112),Z3739⟩,⟨Z406,Z1436,(R (R Z2646 u119 119) u123 123),(R (R Z3908 u8 8) u109 109)⟩,⟨Z631,(R u34 Z1719 34),Z2977,Z3991⟩,⟨(R u82 Z912 82),(R u98 Z1949 98),Z3452,Z4088⟩⟩,⟨⟨Z175,Z1288,Z2341,Z3789⟩,⟨(R u65 Z452 65),Z1478,(R (R Z2721 u55 55) u61 61),Z3927⟩,⟨Z707,(R u107 Z1780 107),Z3017,Z4013⟩,⟨Z966,(R u56 Z2028 56),Z3517,(R Z4107 u103 103)⟩⟩,⟨⟨(R u65 Z232 65),Z1337,Z2488,Z3831⟩,⟨Z529,Z1532,(R Z2778 u22 22),Z3948⟩,⟨Z777,(R u98 Z1837 98),Z3177,(R Z4032 u23 23)⟩,⟨Z1057,(R u34 Z2131 34),Z3596,(R Z4135 u112 112)⟩⟩,⟨⟨Z300,(R (R Z1392 u95 95) u123 123),(R u98 (R u82 Z2587 82) 98),Z3877⟩,⟨Z597,(R u63 Z1569 63),(R (R Z2935 u59 59) u61 61),(R (R Z3971 u79 79) u109 109)⟩,⟨(R u18 (R u1 Z836 1) 18),(R (R Z1904 u103 103) u109 109),Z3318,(R Z4053 u103 103)⟩,⟨(R u82 Z1121 82),(R u111 (R u107 Z2207 107) 111),Z3651,Z4160⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1264,(R (R Z2297 u47 47) u61 61),Z3758⟩,⟨(R u1 Z421 1),(R Z1443 u96 96),Z2655,(R Z3913 u8 8)⟩,⟨Z650,(R u98 Z1731 98),Z2991,(R Z3997 u109 109)⟩,⟨(R (R Z940 u20 20) u23 23),Z1962,Z3462,Z4092⟩⟩,⟨⟨(R Z190 u66 66),(R u18 Z1303 18),Z2374,Z3803⟩,⟨Z472,(R (R Z1497 u95 95) u125 125),Z2732,Z3932⟩,⟨Z719,Z1799,Z3091,(R Z4017 u23 23)⟩,⟨(R u82 Z1000 82),Z2064,Z3553,(R Z4112 u103 103)⟩⟩,⟨⟨(R u65 Z239 65),Z1362,Z2525,Z3839⟩,⟨Z546,Z1536,Z2799,Z3956⟩,⟨Z784,(R u98 Z1841 98),(R (R Z3200 u61 61) u64 64),Z4037⟩,⟨Z1064,(R u98 Z2151 98),Z3615,(R Z4140 u112 112)⟩⟩,⟨⟨Z329,Z1398,(R (R Z2615 u55 55) u59 59),Z3881⟩,⟨Z612,(R u32 Z1618 32),Z2948,(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1911 34),Z3325,Z4058⟩,⟨(R (R (R Z1177 u88 88) u95 95) u119 119),Z2223,Z3680,Z4167⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
