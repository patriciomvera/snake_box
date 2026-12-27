import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1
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
private def s2441721 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 113260167282716) (lf 548871) (lf 548871)) (lf 1417261) (lf 100949364644899552838074382) (lf 1666395641519816786)) (node (node (lf 113809185431687) (lf 131954281152576) (lf 113809185431687) (lf 113809185431687)) (lf 93091568025198314593337364) (lf 16443482325) (lf 3293443)) (node (node (lf 31337759301641) (lf 16913309820) (lf 31337759301641) (lf 31337759301641)) (lf 68723839311925) (lf 123709890977997) (lf 3490121)) (node (lf 12953297041) (lf 13826064583) (lf 1925227) (lf 3309941))) (node (node (node (lf 11208302727) (lf 548899) (lf 11208302727) (lf 11208302727)) (lf 11879669927) (lf 53331750412305) (lf 139104664330421)) (node (node (lf 10035389090457605750796) (lf 13825130574) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 12013854871) (lf 53332287348761) (lf 3244315)) (node (lf 10404224881745549475850) (lf 106115557138589) (lf 6510338127) (lf 3359067)) (node (lf 10773348927599370633250) (lf 15638077641) (lf 1941613) (lf 3539325))) (node (node (node (lf 900812294652559497) (lf 15704809578) (lf 900812294652559497) (lf 900812294652559497)) (lf 62126769446929) (lf 132506252353741) (lf 14020102025498824900668)) (node (node (lf 10403094675) (lf 15704342614) (lf 10403094675) (lf 10403094675)) (lf 12953526441) (lf 12765570287955625001034) (lf 3326251)) (node (lf 120409073868939) (lf 11806208975238779568176) (lf 106993846205060452603936802) (lf 3342691)) (node (lf 1368199) (lf 120410416455883) (lf 139104396091565) (lf 119856431841296))) (node (node (node (lf 13624500363) (lf 15369453626) (lf 13624500363) (lf 13624500363)) (lf 63225878437907) (lf 102157552558725185994768402) (lf 1720445433782452286)) (node (node (lf 99516339626131) (lf 15033221216) (lf 99516339626131) (lf 99516339626131)) (lf 103916399583387) (lf 68725987057755) (lf 3211583)) (node (lf 1237135) (lf 1745097) (lf 13208364209916567371814) (lf 3309933)) (node (lf 8560118009301034123400) (lf 5436448781) (lf 62129722695761) (lf 10201251864)))) (node (node (node (node (lf 1204359) (lf 10469810204) (lf 1204359) (lf 1204359)) (lf 7315234859) (lf 114363102478534) (lf 2007157)) (node (node (lf 1171595) (lf 13825065027) (lf 1171595) (lf 1171595)) (lf 16443154611) (lf 52232775721031) (lf 3449251)) (node (node (lf 48932092846101) (lf 983142) (lf 48932092846101) (lf 48932092846101)) (lf 68723570810909) (lf 139103053766861) (lf 3408207)) (node (lf 15100747921) (lf 5436416071) (lf 59930564976683) (lf 3408249))) (node (node (node (lf 13355835527) (lf 704547) (lf 13355835527) (lf 13355835527)) (lf 96768433111182) (lf 62127843418129) (lf 66528306077785)) (node (node (lf 14026940559) (lf 15369617486) (lf 14026940559) (lf 14026940559)) (lf 101167016493206) (lf 66526963769429) (lf 3522845)) (node (lf 14698127515) (lf 139101174472861) (lf 1843297) (lf 3490139)) (node (lf 1417385) (lf 15638012041) (lf 59930564993069) (lf 3441023))) (node (node (node (lf 1812062219) (lf 1335410) (lf 1812062219) (lf 1812062219)) (lf 16174686381) (lf 8855446076609906966672) (lf 139104127525053)) (node (node (lf 14161207443) (lf 16912449622) (lf 14161207443) (lf 14161207443)) (lf 106115288604825) (lf 121510733439179) (lf 3277107)) (node (lf 10478020865789331144716) (lf 11806492703664571351088) (lf 827491) (lf 3457383)) (node (lf 3825606697) (lf 120410416439435) (lf 7584211051) (lf 128652524994576))) (node (node (node (lf 24740957921293) (lf 12483182650) (lf 24740957921293) (lf 24740957921293)) (lf 12148170899) (lf 119860996235410) (lf 8658067521)) (node (node (lf 1237015) (lf 15033368672) (lf 1237015) (lf 1237015)) (lf 103366643826842) (lf 68725718605901) (lf 3440961)) (node (lf 1286289) (lf 1876181) (lf 66528037642343) (lf 3408241)) (node (lf 10994520700901422022666) (lf 14027432139) (lf 111225898279995991998988336) (lf 15369175064)))) (node (node (node (node (lf 1335443) (lf 131951865233436) (lf 1335443) (lf 1335443)) (lf 7315365933) (lf 113813011087502) (lf 68727329415253)) (node (node (lf 13892706439) (lf 827459) (lf 13892706439) (lf 13892706439)) (lf 12685058197) (lf 12617996333166656798742) (lf 3383707)) (node (node (lf 12416393367) (lf 15704457322) (lf 12416393367) (lf 12416393367)) (lf 106115557187757) (lf 139103322218653) (lf 3539279)) (node (lf 352291) (lf 7047159881) (lf 13355938164155175485482) (lf 3506553))) (node (node (node (lf 7305658333200028598407) (lf 15033172003) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11409866894) (lf 62128917192721) (lf 13872528070710125199448)) (node (node (lf 7674638247921714299016) (lf 13825359950) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 66524279119897) (lf 66526426767385) (lf 3260709)) (node (lf 120407060603019) (lf 9298023808194401697964) (lf 12987084341976450662480) (lf 3375457)) (node (lf 1876141) (lf 58829174317131) (lf 110016824868412175078228012) (lf 83572547584016))) (node (node (node (lf 5033385995) (lf 16912769148) (lf 5033385995) (lf 5033385995)) (lf 12953460881) (lf 50033618231379) (lf 139104060407996)) (node (node (lf 7748434236364146507923) (lf 14630568026) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 33539064487963) (lf 120960977617098) (lf 3211577)) (node (lf 10478164998020038557708) (lf 106115490054320) (lf 1876195) (lf 3342697)) (node (lf 12416524455) (lf 981897982156300426) (lf 7449960527) (lf 138548129792016))) (node (node (node (lf 918828892453732493) (lf 113262583201856) (lf 918828892453732493) (lf 918828892453732493)) (lf 1482805) (lf 7852466261) (lf 8657969249)) (node (node (lf 10268893331) (lf 15704342629) (lf 10268893331) (lf 10268893331)) (lf 35738222026805) (lf 53332555767837) (lf 3547567)) (node (lf 1581209) (lf 56630687899719) (lf 66527500754985) (lf 3506545)) (node (lf 15772000427) (lf 15906513101) (lf 132506990739664) (lf 10201481240)))) (node (node (node (node (lf 2617434119) (lf 12482723875) (lf 2617434119) (lf 2617434119)) (lf 15906218155) (lf 44535523155985) (lf 66528305913909)) (node (node (lf 44533509398541) (lf 16107044931) (lf 44533509398541) (lf 44533509398541)) (lf 1515699) (lf 66526426882133) (lf 3277077)) (node (node (lf 32437539397651) (lf 138554572243056) (lf 32437539397651) (lf 32437539397651)) (lf 139100906021045) (lf 9298154428528259072156) (lf 3424599)) (node (lf 1400995) (lf 14564270279) (lf 129758144512170) (lf 3391869))) (node (node (node (lf 84122371432583) (lf 1876131) (lf 84122371432583) (lf 84122371432583)) (lf 62125695672337) (lf 132505178595529) (lf 2072701)) (node (node (lf 1812127763) (lf 15033172054) (lf 1812127763) (lf 1812127763)) (lf 66524279021593) (lf 119311240331416) (lf 3211559)) (node (lf 12550627467) (lf 174826644299834) (lf 15101272273) (lf 3490145)) (node (lf 1324080283297005574) (lf 58829174300683) (lf 132507057873069) (lf 105562780467216))) (node (node (node (lf 11476787339) (lf 12482953274) (lf 11476787339) (lf 11476787339)) (lf 8855301943827363070096) (lf 63228026216531) (lf 1056831)) (node (node (lf 46731190542357) (lf 14630715482) (lf 46731190542357) (lf 46731190542357)) (lf 11584834534455803985946) (lf 120410617757850) (lf 3506491)) (node (lf 14832607389) (lf 811075) (lf 57731273482311) (lf 3457387)) (node (lf 15637815465) (lf 6241755211) (lf 62129856946257) (lf 102264782405656))) (node (node (node (lf 1215980696489771014) (lf 12885729344) (lf 1215980696489771014) (lf 1215980696489771014)) (lf 4094107701) (lf 14832804051) (lf 3187075)) (node (node (lf 10268893319) (lf 933989) (lf 10268893319) (lf 10268893319)) (lf 33539064504349) (lf 68725718556701) (lf 3293509)) (node (lf 1843393) (lf 56630687883271) (lf 108807751488355205353373736) (lf 3424627)) (node (lf 15772115115) (lf 61028197556295) (lf 1085497268139327664) (lf 10940022812))))) (node (node (node (node (node (lf 548883) (lf 10469687324) (lf 548883) (lf 548883)) (lf 3288703019) (lf 114912858300615) (lf 1666395641519816754)) (node (node (lf 1187983) (lf 12885835840) (lf 1187983) (lf 1187983)) (lf 12416622771) (lf 16443416725) (lf 3326211)) (node (node (lf 48929945346057) (lf 15704342630) (lf 48929945346057) (lf 48929945346057)) (lf 35738221912093) (lf 139103322218715) (lf 3342667)) (node (lf 15100780689) (lf 13423403142) (lf 61030211084363) (lf 3342709))) (node (node (node (lf 13355786375) (lf 1335363) (lf 13355786375) (lf 13355786375)) (lf 11879669903) (lf 62127843434513) (lf 138554908639412)) (node (node (lf 10035389090457605750792) (lf 119860592590926) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 1466535) (lf 66526426882121) (lf 3375389)) (node (lf 10537361555) (lf 139101174472885) (lf 6376087639) (lf 3391835)) (node (lf 1384611) (lf 14027399305) (lf 68727060930667) (lf 3359103))) (node (node (node (lf 1138699) (lf 16107044899) (lf 1138699) (lf 1138699)) (lf 11215908654132547092496) (lf 132506252353737) (lf 14020102025498824769596)) (node (node (lf 14161191059) (lf 16107044950) (lf 14161191059) (lf 14161191059)) (lf 12953526425) (lf 12765570287955625000986) (lf 3211569)) (node (lf 8043618171440365453450) (lf 11806492703664705601592) (lf 106994141370980030466244642) (lf 3359079)) (node (lf 1384489) (lf 129206509478091) (lf 8855504637150434525356) (lf 123154966773776))) (node (node (node (lf 7453250302387237781643) (lf 12483084346) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 11289668610479358230546) (lf 120410819158163) (lf 8658067577)) (node (node (lf 117110136283283) (lf 128657893703776) (lf 117110136283283) (lf 117110136283283)) (lf 102816351084699) (lf 53332555816989) (lf 3350935)) (node (lf 10403111055) (lf 1876169) (lf 13208364209916567142438) (lf 3342701)) (node (lf 1400875) (lf 7315628109) (lf 62129722499121) (lf 119856968712216)))) (node (node (node (node (lf 1335431) (lf 15369207836) (lf 1335431) (lf 1335431)) (lf 4094042157) (lf 936862535504150670) (lf 68727597867123)) (node (node (lf 13892706443) (lf 704579) (lf 13892706443) (lf 13892706443)) (lf 12685090997) (lf 52232641470535) (lf 3482023)) (node (node (lf 48932092846089) (lf 16912449638) (lf 48932092846089) (lf 48932092846089)) (lf 68723570745373) (lf 139103053766813) (lf 3440975)) (node (lf 1008911880117485712) (lf 5973286983) (lf 13355938164705535475786) (lf 3424633))) (node (node (node (lf 11208417415) (lf 1335382) (lf 11208417415) (lf 11208417415)) (lf 11812552870) (lf 62128917192777) (lf 66528306077753)) (node (node (lf 114910844559501) (lf 13825261646) (lf 114910844559501) (lf 114910844559501)) (lf 1515577) (lf 66526426865689) (lf 3178789)) (node (lf 102814874558611) (lf 139100905971869) (lf 106390194929471084095537232) (lf 3539291)) (node (lf 1482921) (lf 8560262142083443769480) (lf 68727060930637) (lf 3473791))) (node (node (node (lf 2885804043) (lf 983075) (lf 2885804043) (lf 2885804043)) (lf 12953460905) (lf 8855446076609906933904) (lf 139104597410012)) (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 864792845361676440) (lf 121510733439131) (lf 3309875)) (node (lf 10478164980977407000588) (lf 12953559225) (lf 860261) (lf 3506535)) (node (lf 7046897705) (lf 129206509461643) (lf 7584211047) (lf 131951059927056))) (node (node (node (lf 42333143965709) (lf 12483231802) (lf 42333143965709) (lf 42333143965709)) (lf 102816485367955) (lf 1744981) (lf 8658034801)) (node (node (lf 47830433718291) (lf 138553498501216) (lf 47830433718291) (lf 47830433718291)) (lf 103366643761306) (lf 51133398229021) (lf 3473729)) (node (lf 1581213) (lf 125358554317000) (lf 62129454243913) (lf 3441009)) (node (lf 10994736873683535806474) (lf 14832738507) (lf 111225898279995991730552880) (lf 10201382936)))) (node (node (node (node (lf 89070240874630) (lf 10469916700) (lf 89070240874630) (lf 89070240874630)) (lf 11879686315) (lf 1712209) (lf 68727329415221)) (node (node (lf 13892706439) (lf 1876035) (lf 13892706439) (lf 13892706439)) (lf 16443220149) (lf 12617996332616565440534) (lf 3244303)) (node (node (lf 12416393365) (lf 138554169589866) (lf 12416393365) (lf 12416393365)) (lf 106115557187741) (lf 139103053717661) (lf 3162451)) (node (lf 417827) (lf 7047028745) (lf 130307900137643) (lf 3187075))) (node (node (node (lf 13745036271623) (lf 15033720928) (lf 13745036271623) (lf 13745036271623)) (lf 1450033) (lf 123709085573325) (lf 13872528070710125199416)) (node (node (lf 1204243) (lf 13825409102) (lf 1204243) (lf 1204243)) (lf 35737953443865) (lf 123709622493337) (lf 3309861)) (node (lf 120409073885339) (lf 9298010295745849426076) (lf 12987084341976316444752) (lf 3408225)) (node (lf 1876149) (lf 43435877294091) (lf 110016824881924623227781164) (lf 85771570872336))) (node (node (node (lf 5033517067) (lf 105565599039546) (lf 5033517067) (lf 5033517067)) (lf 16174817457) (lf 63227757764691) (lf 1139544861982818492)) (node (node (lf 15944596496403) (lf 128657491050586) (lf 15944596496403) (lf 15944596496403)) (lf 32439015923739) (lf 990912328639266970) (lf 3359035)) (node (lf 12684861595) (lf 581699) (lf 1908965) (lf 3359083)) (node (lf 11342766217) (lf 1053955576194228362) (lf 7449927759) (lf 85772107743256))) (node (node (node (lf 1171471) (lf 12885606464) (lf 1171471) (lf 1171471)) (lf 3825639475) (lf 5973385237) (lf 8657969217)) (node (node (lf 10268893331) (lf 15705350250) (lf 10268893331) (lf 10268893331)) (lf 35738222026797) (lf 68725987057741) (lf 3178821)) (node (lf 1843353) (lf 56630687948871) (lf 66528037642313) (lf 3539313)) (node (lf 102815948431499) (lf 15906611405) (lf 132506990739632) (lf 10201530392)))) (node (node (node (node (lf 4764917767) (lf 12483584058) (lf 4764917767) (lf 4764917767)) (lf 12685025453) (lf 53331750412361) (lf 112434528969722038816768052)) (node (node (lf 44533509398537) (lf 933955) (lf 44533509398537) (lf 44533509398537)) (lf 12416508055) (lf 48934106603545) (lf 3162391)) (node (node (lf 50029725442067) (lf 983154) (lf 50029725442067) (lf 50029725442067)) (lf 103916399599773) (lf 9298167940976408625308) (lf 3473751)) (node (lf 1466531) (lf 15638012103) (lf 1062978719843958954) (lf 3416479))) (node (node (node (lf 756688309946753158) (lf 835619) (lf 756688309946753158) (lf 756688309946753158)) (lf 35737416572945) (lf 132506252353743) (lf 68727329366109)) (node (node (lf 3422740499) (lf 827478) (lf 3422740499) (lf 3422740499)) (lf 11511056563710483300376) (lf 123159866572952) (lf 3162411)) (node (lf 14698111115) (lf 1581121) (lf 123709823844560) (lf 3514795)) (node (lf 1384615) (lf 58829979607051) (lf 139104127639757) (lf 9664225296))) (node (node (node (lf 13624270987) (lf 119859250413626) (lf 13624270987) (lf 13624270987)) (lf 1466419) (lf 50033618214931) (lf 909407)) (node (node (lf 10182981059645284720658) (lf 138553095848026) (lf 10182981059645284720658) (lf 10182981059645284720658)) (lf 11584825526706189451290) (lf 1810525) (lf 3522875)) (node (lf 8117414155484147122316) (lf 630857) (lf 61029942616135) (lf 3506539)) (node (lf 12416524425) (lf 7315497035) (lf 62129856946225) (lf 105563317338136))) (node (node (node (lf 9731956875) (lf 15369502784) (lf 9731956875) (lf 9731956875)) (lf 3825639445) (lf 16443416787) (lf 3195139)) (node (node (lf 1237139) (lf 1876082) (lf 1237139) (lf 1237139)) (lf 33539064438813) (lf 68725718491165) (lf 3342661)) (node (lf 10537345169) (lf 98530627489893313900199942) (lf 132506789159081) (lf 3473779)) (node (lf 15771984011) (lf 100949364644900102929465414) (lf 64329148555347) (lf 102265050841116))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 119857237147676) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 4094009387) (lf 114912858300559) (lf 1666395641519685682)) (node (node (lf 13892722831) (lf 12885884992) (lf 13892722831) (lf 13892722831)) (lf 12685058227) (lf 9003002018649834406036) (lf 3350935)) (node (node (lf 48932092846103) (lf 16107044966) (lf 48932092846103) (lf 48932092846103)) (lf 68723839311917) (lf 123709890977949) (lf 3440973)) (node (lf 15101075613) (lf 13826056326) (lf 61030211084331) (lf 3252619))) (node (node (node (lf 10134610055) (lf 13825064995) (lf 10134610055) (lf 10134610055)) (lf 11879637135) (lf 62128917192781) (lf 134705476960436)) (node (node (lf 10035389090457605734408) (lf 123159127523406) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 1466519) (lf 48934106505241) (lf 3391773)) (node (lf 10537361547) (lf 106115557073053) (lf 6376087631) (lf 3440987)) (node (lf 1417379) (lf 15638143177) (lf 62129722712141) (lf 3383707))) (node (node (node (lf 1812045835) (lf 16107462768) (lf 1812045835) (lf 1812045835)) (lf 12953460909) (lf 8265082710607389065360) (lf 14020102025498287898684)) (node (node (lf 10403111059) (lf 933974) (lf 10403111059) (lf 10403111059)) (lf 12416524441) (lf 12765570287955624935450) (lf 3162419)) (node (lf 1286173) (lf 11806492703664705601584) (lf 15302680738) (lf 3408231)) (node (lf 3825541159) (lf 129207314784459) (lf 9298226494919463764140) (lf 15369109520))) (node (node (node (lf 15944059559947) (lf 128655343566906) (lf 15944059559947) (lf 15944059559947)) (lf 11289920812058490978322) (lf 14631469267) (lf 8658067569)) (node (node (lf 954862087519248530) (lf 131956428636256) (lf 954862087519248530) (lf 954862087519248530)) (lf 846779546229620890) (lf 68725718605909) (lf 3375425)) (node (lf 10335993998) (lf 1745101) (lf 13208364209366475784230) (lf 3285391)) (node (lf 58827831877675) (lf 7315496973) (lf 111225898279995991999184976) (lf 123155503644696)))) (node (node (node (node (lf 1204363) (lf 10469818396) (lf 1204363) (lf 1204363)) (lf 3288702989) (lf 114363102478478) (lf 66528306159701)) (node (node (lf 13892706443) (lf 14630469699) (lf 13892706443) (lf 13892706443)) (lf 12416622741) (lf 12617996333166656897094) (lf 3514795)) (node (node (lf 10330573028832560988180) (lf 131957099724906) (lf 10330573028832560988180) (lf 10330573028832560988180)) (lf 95509714816837451367415836) (lf 139103322218709) (lf 3457359)) (node (lf 1335331) (lf 5973352521) (lf 13355938164705535475754) (lf 3449251))) (node (node (node (lf 13355901063) (lf 14630469667) (lf 13355901063) (lf 13355901063)) (lf 11812552846) (lf 53331750363153) (lf 70926621024345)) (node (node (lf 14026940553) (lf 128656685744206) (lf 14026940553) (lf 14026940553)) (lf 35737953542169) (lf 66526963769417) (lf 3195173)) (node (lf 120407060603027) (lf 139100905906333) (lf 12987084341976450695256) (lf 3244381)) (node (lf 1876137) (lf 1663051) (lf 68727060930605) (lf 3506559))) (node (node (node (lf 5033287691) (lf 1335416) (lf 5033287691) (lf 5033287691)) (lf 11879653521) (lf 8855446076609772716176) (lf 139104597409980)) (node (node (lf 14161240211) (lf 14630559834) (lf 14161240211) (lf 14161240211)) (lf 1531963) (lf 121510733373595) (lf 3326259)) (node (lf 10478164998020038606868) (lf 12953559217) (lf 893029) (lf 3211625)) (node (lf 7046766601) (lf 129207314768011) (lf 7584211023) (lf 9664610320))) (node (node (node (lf 918828891648401546) (lf 138550948364346) (lf 918828891648401546) (lf 918828891648401546)) (lf 12550824083) (lf 5973385299) (lf 8658034785)) (node (node (lf 47830433718279) (lf 835685) (lf 47830433718279) (lf 47830433718279)) (lf 102816283967642) (lf 68725718605853) (lf 3506497)) (node (lf 1843357) (lf 1630279) (lf 62129454243881) (lf 3457393)) (node (lf 12550774955) (lf 15906480331) (lf 132507057856721) (lf 128653061865496)))) (node (node (node (node (lf 1105927) (lf 10469965852) (lf 1105927) (lf 1105927)) (lf 12684992683) (lf 53331750412365) (lf 68727597867093)) (node (node (lf 1695887) (lf 835651) (lf 1695887) (lf 1695887)) (lf 9002857885867424759956) (lf 1777753) (lf 3457297)) (node (node (lf 7969822186296669536392) (lf 16107061360) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 139101174472891) (lf 139103053652125) (lf 3359063)) (node (lf 811043) (lf 99135754527527676485877768) (lf 129207851638955) (lf 3219847))) (node (node (node (lf 22541666230281) (lf 1876003) (lf 22541666230281) (lf 22541666230281)) (lf 35737416605713) (lf 132505178595533) (lf 13872528070710125068344)) (node (node (lf 3422724115) (lf 138552290541646) (lf 3422724115) (lf 3422724115)) (lf 66524816023593) (lf 123709622395033) (lf 3326245)) (node (lf 12550627475) (lf 9298023808193998979228) (lf 15101305049) (lf 3440993)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 139104396091627) (lf 10939924496))) (node (node (node (lf 11476770955) (lf 12482797626) (lf 11476770955) (lf 11476770955)) (lf 16174686353) (lf 63228026200147) (lf 1056879)) (node (node (lf 46732801122323) (lf 131956025983066) (lf 46732801122323) (lf 46732801122323)) (lf 11584834534455804051498) (lf 120960977617050) (lf 3391803)) (node (lf 14832345243) (lf 614467) (lf 1941733) (lf 3391851)) (node (lf 15637749927) (lf 1053962173263995018) (lf 1974385) (lf 10200834072))) (node (node (node (lf 43431850270731) (lf 119859653066816) (lf 43431850270731) (lf 43431850270731)) (lf 3557187605) (lf 7852499029) (lf 8657838145)) (node (node (lf 10268893319) (lf 16107044965) (lf 10268893319) (lf 10268893319)) (lf 35738222026781) (lf 53332555702301) (lf 3195205)) (node (lf 1581201) (lf 47834057990151) (lf 66528037642281) (lf 3359091)) (node (lf 129205167038635) (lf 1695823) (lf 132506990543024) (lf 138548666662936)))) (node (node (node (node (lf 4765048839) (lf 12885426211) (lf 4765048839) (lf 4765048839)) (lf 15906250925) (lf 44535523123217) (lf 112434676543674628493180980)) (node (node (lf 10035244958226898321416) (lf 983107) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 1515687) (lf 53332287348809) (lf 3277079)) (node (node (lf 32437539397643) (lf 16912449650) (lf 32437539397643) (lf 32437539397643)) (lf 139100906021037) (lf 6510338139) (lf 3490135)) (node (lf 1859747) (lf 13490512009) (lf 129758144315562) (lf 3441021))) (node (node (node (lf 900812294115631238) (lf 1335398) (lf 900812294115631238) (lf 900812294115631238)) (lf 62126769446953) (lf 123709085573265) (lf 68726792364093)) (node (node (lf 3422773267) (lf 1876054) (lf 3422773267) (lf 3422773267)) (lf 12953526453) (lf 1794139) (lf 3195179)) (node (lf 14698373275) (lf 35738356260921) (lf 1859683) (lf 3539297)) (node (lf 11342766215) (lf 99740291179273090748661770) (lf 139104127639725) (lf 113259361976336))) (node (node (node (lf 11476885643) (lf 123157785346106) (lf 11476885643) (lf 11476885643)) (lf 32439150206995) (lf 63227757748243) (lf 909375)) (node (node (lf 86321931657363) (lf 15033213024) (lf 86321931657363) (lf 86321931657363)) (lf 11584834533905444192282) (lf 53332555817045) (lf 3277117)) (node (lf 1269911) (lf 11953940565911115726914) (lf 61029808365639) (lf 3539307)) (node (lf 15637881001) (lf 6241787981) (lf 62129856913489) (lf 10201096216))) (node (node (node (lf 113809185431691) (lf 12885737536) (lf 113809185431691) (lf 113809185431691)) (lf 7852204085) (lf 14832836821) (lf 3227907)) (node (node (lf 1237127) (lf 983141) (lf 1237127) (lf 1237127)) (lf 68723570860061) (lf 105180088500219139439820828) (lf 3211591)) (node (lf 12953297049) (lf 98531217785703672605851654) (lf 131957033566376) (lf 3506547)) (node (lf 129205167022219) (lf 100949364644900102929465358) (lf 64329148555315) (lf 105563585773596))))) (node (node (node (node (node (lf 1138823) (lf 123155772080156) (lf 1138823) (lf 1138823)) (lf 3020251149) (lf 113813078204559) (lf 1666395090623021106)) (node (node (lf 13892722831) (lf 138551351017536) (lf 13892722831) (lf 13892722831)) (lf 12148170901) (lf 52232775721043) (lf 3416479)) (node (node (lf 31337759285257) (lf 933990) (lf 31337759285257) (lf 31337759285257)) (lf 68723839311901) (lf 139103053766869) (lf 3359055)) (node (lf 12953264273) (lf 1646665) (lf 59930565173323) (lf 3375481))) (node (node (node (lf 11208351879) (lf 13825761358) (lf 11208351879) (lf 11208351879)) (lf 11476983951) (lf 53331750395921) (lf 70926621122649)) (node (node (lf 11879456911) (lf 13825253454) (lf 11879456911) (lf 11879456911)) (lf 1368215) (lf 66526426882073) (lf 3490077)) (node (lf 12550643867) (lf 139101174472877) (lf 6376054863) (lf 3473755)) (node (lf 1482915) (lf 14564270217) (lf 68726792478765) (lf 3408255))) (node (node (node (lf 2885787659) (lf 933923) (lf 2885787659) (lf 2885787659)) (lf 11879686289) (lf 8855378520966094717072) (lf 139104664527069)) (node (node (lf 12013723795) (lf 983126) (lf 12013723795) (lf 12013723795)) (lf 106115288703129) (lf 12765570287405265141786) (lf 3195187)) (node (lf 51129237069837) (lf 11806492703664705568816) (lf 1876069) (lf 3424615)) (node (lf 7046766631) (lf 129207314800843) (lf 9298240007367613317292) (lf 9664512016))) (node (node (node (lf 24740957888523) (lf 131953878499386) (lf 24740957888523) (lf 24740957888523)) (lf 12550840499) (lf 14228807826) (lf 8658067553)) (node (node (lf 954862087519273109) (lf 15033319520) (lf 954862087519273109) (lf 954862087519273109)) (lf 103366643826858) (lf 51133398294557) (lf 3408193)) (node (lf 1286297) (lf 1876173) (lf 1908841) (lf 3375473)) (node (lf 58827831861259) (lf 100344827939109294114947084) (lf 111225898279995991999184944) (lf 10201374744)))) (node (node (node (node (lf 1335435) (lf 128653330300956) (lf 1335435) (lf 1335435)) (lf 7315267629) (lf 114363102445710) (lf 66528306159669)) (node (node (lf 1171591) (lf 15033172035) (lf 1171591) (lf 1171591)) (lf 16443187381) (lf 12617996333166656897046) (lf 3547567)) (node (node (lf 10330573028832560988168) (lf 15704408170) (lf 10330573028832560988168) (lf 10330573028832560988168)) (lf 106115557187765) (lf 139103322218701) (lf 3490127)) (node (lf 319523) (lf 7047094345) (lf 13355938164705535279146) (lf 3473785))) (node (node (node (lf 13356032135) (lf 14631067738) (lf 13356032135) (lf 13356032135)) (lf 11812520078) (lf 62127843385361) (lf 66527500640313)) (node (node (lf 14027202705) (lf 131955220676686) (lf 14027202705) (lf 14027202705)) (lf 66524816023605) (lf 66526963769369) (lf 3227941)) (node (lf 102814874558603) (lf 7084401006900703232156) (lf 12987084341976450695248) (lf 3318163)) (node (lf 1482925) (lf 50033081294923) (lf 110016382146554406048989228) (lf 3539327))) (node (node (node (lf 2885902347) (lf 16912449571) (lf 2885902347) (lf 2885902347)) (lf 16174686377) (lf 1728595) (lf 139104597278908)) (node (node (lf 14161436819) (lf 15369715802) (lf 14161436819) (lf 14161436819)) (lf 33539064487979) (lf 120410684874907) (lf 3391797)) (node (lf 10478164998020038606860) (lf 12953526449) (lf 958565) (lf 3309929)) (node (lf 11879653543) (lf 1053962173398221003) (lf 7449960551) (lf 9664659472))) (node (node (node (lf 918828892453707914) (lf 12885450816) (lf 918828892453707914) (lf 918828892453707914)) (lf 837768498751226002) (lf 6241820755) (lf 8658034753)) (node (node (lf 1252013892092182534) (lf 1876070) (lf 1252013892092182534) (lf 1252013892092182534)) (lf 1548349) (lf 68725987057749) (lf 3522881)) (node (lf 1253521) (lf 56630151028807) (lf 66527500755017) (lf 3482023)) (node (lf 11611234443) (lf 14832771277) (lf 132507057660081) (lf 131951596797976)))) (node (node (node (node (lf 1543626759) (lf 138548935098396) (lf 1543626759) (lf 1543626759)) (lf 11611234445) (lf 62127843434573) (lf 68727597867061)) (node (node (lf 1187857) (lf 15704342595) (lf 1187857) (lf 1187857)) (lf 12416606375) (lf 53332287348821) (lf 3522833)) (node (node (lf 1269787) (lf 16107110512) (lf 1269787) (lf 1269787)) (lf 103916399665309) (lf 8265136760400524181660) (lf 3408215)) (node (lf 1368227) (lf 14027399367) (lf 129758144512202) (lf 3375485))) (node (node (node (lf 40133852274697) (lf 1335397) (lf 40133852274697) (lf 40133852274697)) (lf 62126769446957) (lf 123709085573321) (lf 13872528070709319761976)) (node (node (lf 5570207763) (lf 14630469718) (lf 5570207763) (lf 5570207763)) (lf 66524816023577) (lf 123159866671256) (lf 3162407)) (node (lf 14698111123) (lf 4362592315) (lf 15101305041) (lf 3473761)) (node (lf 1368103) (lf 50033081278475) (lf 132507057873101) (lf 102264245534736))) (node (node (node (lf 10403045515) (lf 113262180548666) (lf 10403045515) (lf 10403045515)) (lf 132504104607913) (lf 63227623530515) (lf 1056863)) (node (node (lf 29139004497941) (lf 14630666330) (lf 29139004497941) (lf 29139004497941)) (lf 11584834534455804051482) (lf 120960977551514) (lf 3473723)) (node (lf 12684861581) (lf 680003) (lf 2007269) (lf 3441003)) (node (lf 12416589993) (lf 5436448843) (lf 62129856946281) (lf 10939990040))) (node (node (node (lf 43431850270727) (lf 123158187999296) (lf 43431850270727) (lf 43431850270727)) (lf 7852171315) (lf 14564368595) (lf 3162371)) (node (node (lf 1253527) (lf 16108003440) (lf 1253527) (lf 1253527)) (lf 68723839311931) (lf 68725987057693) (lf 3227973)) (node (lf 1843345) (lf 56630151012359) (lf 108807456308923179341512744) (lf 3391859)) (node (lf 12550758539) (lf 44535523139655) (lf 132506722107568) (lf 10469269532)))) (node (node (node (node (lf 10134560903) (lf 12886237248) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 62128917192783) (lf 112434676557187076642734132)) (node (node (lf 10035389073414974177288) (lf 16912449603) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 1515671) (lf 66526963769431) (lf 3522841)) (node (node (lf 50031738724379) (lf 16912449656) (lf 50031738724379) (lf 50031738724379)) (lf 139100906021021) (lf 6510338135) (lf 3539287)) (node (lf 434221) (lf 14564335817) (lf 129207784521898) (lf 3506557))) (node (node (node (lf 900812294652502150) (lf 15704342563) (lf 900812294652502150) (lf 900812294652502150)) (lf 62125695639569) (lf 132505178595473) (lf 14020102025498824900700)) (node (node (lf 5570453523) (lf 835670) (lf 5570453523) (lf 5570453523)) (lf 12416622745) (lf 52233044189267) (lf 3244331)) (node (lf 120409073868947) (lf 35738222010417) (lf 63229100089443) (lf 3309923)) (node (lf 11342766215) (lf 99740291233316286277107722) (lf 139104396091597) (lf 9664380944))) (node (node (node (lf 13624369291) (lf 12483076154) (lf 13624369291) (lf 13624369291)) (lf 63225878454323) (lf 63228026183699) (lf 778303)) (node (node (lf 99516071190675) (lf 15369764960) (lf 99516071190675) (lf 99516071190675)) (lf 103916399648939) (lf 53332555817037) (lf 3162431)) (node (lf 1269903) (lf 1679561) (lf 13208364209916567371846) (lf 3244397)) (node (lf 15637749897) (lf 7315529805) (lf 62129856716849) (lf 113259898847256))) (node (node (node (lf 9731956871) (lf 128655746220096) (lf 9731956871) (lf 9731956871)) (lf 7852236853) (lf 16443449557) (lf 3260675)) (node (node (lf 1253401) (lf 1876088) (lf 1253401) (lf 1253401)) (lf 35738221977629) (lf 123709890978005) (lf 3342663)) (node (lf 15100780697) (lf 113812943986823) (lf 128108407095464) (lf 3539315)) (node (lf 8633913990596238000266) (lf 100949364644900102929432590) (lf 64329148424243) (lf 10469531676))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0xfea490c54d0b61 0x248e20f85cd0a42 0x24962e585cd1155 0x249e2e580870f8d) (w 0x24a61a983590abd 0x24ae0c781950ac1 0x1032496c39f06d5 0x1d0a497c411072e)) (q (w 0x15a447449318f4a 0x12bc3f5493391c2 0x24de3d286e4926b 0x245c47284af0fdd) (w 0x1bbe34786ee9273 0x24d6484893511c1 0x1ba449dc78d0f15 0x1e2c3c6876a927b))) (q (q (w 0xd1a4a0c5eb127f 0x1e3439a49438482 0x14c44a3c78b128b 0x18c24a5c6351293) (w 0x1e8c330494d8ad2 0x1e943d1494f8d22 0x254e330873112a3 0x24c43c349558a62)) (q (w 0x25663d286d292af 0x10c43e3495b8e62 0x1cbc359495d920a 0xd744afc1a10df2) (w 0x1d26345874892c3 0x25443c349638aca 0x172c4b2c66112a3 0xf1c2684967929a)))) (q (q (q (w 0x103c1f4892c92d3 0x25ae3d28766925b 0x1e143af496d8f46 0x6842d886af12df) (w 0x16c44b786f692e3 0x7e411845b186ba 0x25064a0894c92df 0x25ce46a84e31021)) (q (w 0x20424bac7ad0cc1 0x10c4298497785ea 0x17242e7890492f3 0x147428f88b692f7) (w 0x22e429188ca92fb 0x24b4208497f92fa 0x138c0b38802925b 0x127c25788b70fc2))) (q (q (w 0x17aa4c0c5310a5e 0x1d9c1a385310c5e 0x1b124c1c6e50e62 0x99435586c58f26) (w 0xe6c2bf42658342 0x17dc1f885f2930b 0xfe010803e930f 0x15a431b893f0bcd)) (q (w 0x26262e786630b46 0x262e116805b0b39 0x263610a82190c99 0x221a4c7c9590dc9) (w 0x264643a88770a06 0x17c24c9c5b50be1 0x1e1437b49958876 0x13f627e835d0e5a))))) (q (q (q (q (w 0x1cca37bc5b50b2d 0x4a396c7990f36 0xcdc1a249979056 0x266e39d87389333) (w 0x267e297899d8dda 0x1c3a4d0c76f0e19 0x1e6c373470f8e76 0x26961a289a38f32)) (q (w 0x269e09681310025 0x1cc44d4c7a50e41 0x1a3634686d89357 0x1ca24d6c79b0da9) (w 0xc7c475468d8d1a 0x269c42d49af90ba 0x20bc00949a79036 0x4cc095812f105f))) (q (q (w 0x26a43cb49a7934e 0x26ce4cf83449363 0x26d646d85231191 0x4a4dbc8510025) (w 0x20cc00949b9903e 0x206e40d80129377 0x68434c87650d61 0x10dc1b540db81b6)) (q (w 0x1ea433046998a02 0x143c286836a8f53 0x26fe04a88a2937b 0x27062928527116d) (w 0x270e29085271171 0x21ca4e2c0951149 0x22824e3c8770a3e 0x27264e2851f012a)))) (q (q (q (w 0x21c44e5c43306d5 0x148c46749cd90f6 0x20e400949cf917a 0x4dc09d80129073) (w 0x149c41588b713a3 0x24f431a49d38a4a 0x15542ab864a93ab 0x27663c6871893af)) (q (w 0x1e1c38ac7a50e29 0x18941f8864a93b7 0x276438549dd86d6 0x2786284836a93bf) (w 0x1e624f1c7150e61 0x2540b249e58f36 0x27a612281b493cf 0x6d24f5c0950459))) (q (q (w 0xd724f6c8bd1056 0x155c32649ef8de6 0x21440da49f18aaa 0xa9c11848519202) (w 0x68434286b493e7 0xd7413d895e8d0b 0x257e1e484d68d6b 0x27a24fac0c909a9)) (q (w 0x26741a249e98496 0x27e609e816493ef 0x27ee42e851f10b1 0x26e24fec1f71375) (w 0x4d441749ff8116 0x8aa500c13d0272 0x2240b24a0383f2 0x21c2503c139140b)))))) (q (q (q (q (q (w 0x94c1a849ff93fe 0x282e39685329413 0x14ba506c1370025 0x1e943834a0f8a3e) (w 0xffc509c7311423 0x1c8e3cd8722942b 0x28662618a178e2e 0x286e33486631109)) (q (w 0x221250ec66f118d 0x23a250fc66b0ce6 0x23a2510c6670cc6 0x2212511c66b0ce2) (w 0x23a2512c8770cda 0x289651286750cde 0x289e2b187490e35 0x277c1ff4a298922))) (q (q (w 0x28b61c1840e9457 0x11644684a2f811a 0xbd440b4a31920e 0x24dc3d14a3385ee) (w 0x20323d1c661068a 0x21a251ac86305ea 0x8c251bc81305ea 0x11644414a3983ee)) (q (w 0x8641154a3b90ea 0x28f621d82490bea 0x21d251fc5690ac5 0x27fc43981370a46) (w 0x174c51549d393a6 0x21cc438887d0922 0x22842e988be9457 0x209e41380129483)))) (q (q (q (w 0x8b2521c53f11c5 0x15fa522c08d03ee 0x291e2fa85f30742 0x29262e785cb1219) (w 0x292e0dd824b045d 0x245a3d6c73b0f59 0x288e51188e50cda 0xc3c526c26705cd)) (q (w 0xe7c1d285f6949f 0x294e345876c94a3 0x201c47584ed1195 0x15541f885c694ab) (w 0xd841b2844c94af 0x26264c488e094b3 0x8cc52dc29d045d 0x23a415584a71312))) (q (q (w 0x149c28f88a5012a 0x297e3d2875294bb 0x24fc31b4a618f0e 0x962532c5e514c7) (w 0x8bc11881d70426 0x1f940b78171053a 0x229404a88e9094e 0x299e2ea85270a3e)) (q (w 0x1f0c4e382411311 0x2626155816f02e2 0x299c4c48a5d0fc9 0x5924c4c51f11d2) (w 0x9540c5829f0252 0x26244728a5b04a6 0x229404a88eb11c6 0x26264bf851f0a4e))))) (q (q (q (q (w 0xb640f1829d0461 0xd0c37286910da6 0x45c09e830710ba 0x59c4e38165100e) (w 0x2544c481710222 0x25fc155865f0cae 0x147c4758527114a 0x296e3c687789313)) (q (w 0x103c20883e907a9 0x299e4c488b894bb 0x16842d185f311c9 0x1e963d2877494d3) (w 0x17dc2f983f10b89 0xf4a535c1ad03ba 0x29b626a84d907d6 0xba2537c29f02c9))) (q (q (w 0x182c4624a7184da 0x1b9c34387990c86 0x200c51984f70686 0x271c09e812913f6) (w 0x195c4bf88c71192 0x299c4c482ab0cbe 0x299c29089c894e7 0x29ce5398a6f14eb)) (q (w 0x29de32189a30685 0x1e7253cc7870c6d 0x1a263c586430d12 0x182c4fd863505fa) (w 0x29ee2aa85c48f17 0x195c2d1856914c9 0x13dc3c54a658cb6 0x59440188c5027a)))) (q (q (q (w 0xaac32b816b053e 0x26245338a7314ea 0xba23c5ca67095e 0x1e22533c2830516) (w 0x1e2c3f04a7593ca 0x25fc53981711312 0x262446389891192 0x262637283428f17)) (q (w 0x1aac539c7930ced 0x18d253ec1a1000a 0x1e6c3bb4a7f8c1a 0x2a0e3d287869503) (w 0x6dc2b24a858c06 0x180412d848b0552 0x196c3a187750c06 0x1d0e4e189c88917))) (q (q (w 0x1dd63bb879b0e89 0x19de33c86770009 0x19e620683970705 0x1c1e487778822) (w 0x3f407d8012950f 0xeb43a9858e9513 0x3243cb84d90d22 0x2a1c54447538c8a)) (q (w 0x2284546c1651517 0x1d0c4bf882b1386 0x2a464f28768951f 0x168c21885e90c8a) (w 0x195c11982531186 0x8540ff4a938cb6 0x2a4c54ac22d06a2 0x13dc46081750f7e))))))) (q (q (q (q (q (q (w 0xbf409e813b1056 0x27ec0b588031192 0x1e2c45c8a8f027a 0x1d4a547c74312fe) (w 0xac0ea89bb14d2 0x4f41878165036a 0x78c10a8a8703fe 0x195c117822d06a2)) (q (w 0x237c419897f0cb6 0x1d4e4e188a511c6 0x1a1c3b489330bcd 0x23942d186450f32) (w 0x195c3a9823304a6 0x13523a9c8e30cb6 0xf0452c851b08ce 0x26ec0168411081e))) (q (q (w 0xba40b28a8704d6 0x5d412989e9027a 0xbbc17e835110ba 0x5ac40388eb11be) (w 0xb420747699066 0x119c4dd8a5914d3 0xba40b284d504d6 0x2a1c0ff813d061e)) (q (w 0x27d40b2426b9066 0x91413549f5826e 0x8bc118825313d2 0x237c0b2802b02ea) (w 0x27d44198a871376 0x2a5e0e082309527 0x94c4f4824504d6 0x27d44dd817511be)))) (q (q (q (w 0x2294543875309b6 0x147c419897f1386 0x136c549813d152a 0x23ac3c587690ea6) (w 0x147c4528833150e 0x1d0c4bf89c3151e 0x1d4e305860484d7 0x7fa3b4c1371375)) (q (w 0x9bc15449e98426 0x239452381ab037e 0x190411985a10b46 0x1b943cb82f7068a) (w 0x4dc34889bb10ba 0x594245813b027a 0x2384305853f1516 0x22e445288e911ce))) (q (q (w 0x20cc46f88eb11c6 0x1d0c3c5865f0cae 0x9ac4e3897f1386 0x78c119822c837f) (w 0x1b4c37382d9068a 0x1e5c3cc86910d0e 0x2314463860b0c86 0xbdc28f865f0cae)) (q (w 0x27a4117448b89ee 0x122c40146d38462 0x45c09e812913f6 0x9ac4e3851f1192) (w 0x2a344bf8743037e 0x6fc28f882b1142 0x6fe3a189c312fe 0x9ae0cb81990461))))) (q (q (q (q (w 0x263c16c46d38da6 0x95c19983508f17 0x2a3e0d481ab13d3 0xdaa549c13d09a9) (w 0x1a3c36d4a958872 0x1b6e30586428d1f 0x146c1f985450b2d 0x119c06782e902b2)) (q (w 0x4f426c84d708f2 0x22f44508859078e 0x147c29081bf12fe 0x2a6607481648a37) (w 0x8bc4e3825314ad 0x2540e0848b081a 0x4dc09489971006 0x146c464811700ba))) (q (q (w 0x6642a285970432 0x148445083c7117a 0x122e0df897f0a3e 0x119c28dc0fb13cd) (w 0x122c26c84d708f2 0x6fc4bf88a1078e 0x167a245c51f0a42 0x20ac45083c70a8a)) (q (w 0x147c29081bf117a 0x15442a2448b8916 0x25643cb4a9b833a 0x2a7e27b863e953b) (w 0x167a245c48b12fd 0x8ba550c05d00be 0x2a8e10c8a570bde 0x10342cf8597005e)))) (q (q (q (w 0x22941e380910822 0x122c0df8a9b1386 0xf1c2084aa592fe 0x167c5518596954f) (w 0x4ec55289ba9547 0x2a964bf848b026e 0x17cc2fa83a10889 0x16402d859e9553)) (q (w 0x122c4e189c49557 0x5940648466955b 0x136426b8479155a 0x2292552c97f154a) (w 0x25fc55283c71386 0x22820dfc1bf0916 0xf1c245c8a50a3e 0x18da552c9c312fe))) (q (q (w 0x18da556c533128e 0x16d42cc4aaf8ad2 0x1c1e4b587069563 0x192a4b5c68b0dd5) (w 0x78c1184ab38c12 0xbc1174ab5836e 0x2ae60fc822c956f 0x193a3b6c96b0ed9)) (q (w 0x17aa4b5c60905de 0x298c2f54abb8862 0x2af62da864a94c7 0x2afe474851f118d) (w 0x4a4e4c3f51391 0x2bc4fa8a87156e 0x16ec1b5844d0a0e 0x165c0cc85550b6a)))))) (q (q (q (q (q (w 0x104420683970b3e 0x278628389e09583 0x2a6c5604ac389a2 0x25fc55281bf1392) (w 0x122e4e1848a9393 0x147c4dd49c39392 0x18924e4c02d132e 0x16845594aa588fe)) (q (w 0x1352560c6011567 0x1dbc3ac4ac5827e 0x1944149864a958f 0x86410e822c9593) (w 0x85410d822c9597 0x2b3e5658651159b 0x8c20e7c1cf0459 0x2b4e3698ad180ba))) (q (q (w 0x2b4a135c26b0025 0x1e6c3aa4ad5805e 0x4f456a899695af 0x27844fa84d70276) (w 0x25fc4e181bf117a 0x122c208840d072e 0x4f456a801295b3 0x27844fa84d70276)) (q (w 0x2b6428f883311be 0x6fc208840d072e 0x2b56245897f1386 0x59409e89c315a5) (w 0x4c4e4802f12fe 0x122c1e4883313ea 0x62a4e4cad512fe 0xc7418a85c3087e)))) (q (q (q (w 0x11ec327864b135e 0x59426a80f508ce 0x237c31c82cd027a 0x17bc11649af93ea) (w 0x87c0ff85c315b3 0xf040df864f0c96 0x20cc4bf8ad50792 0x272420789c311be)) (q (w 0x11ec2334adb8916 0x2b7e160835095bb 0x17042f781ff0459 0x122c56a83c9037e) (w 0x2b864e1883312fe 0x7540ef8a8b0061 0x6d419782570be6 0x6a410d8a4683bf))) (q (q (w 0x237c570865103be 0x188456e84d50252 0x272420789af15b6 0xf2441989f50026) (w 0x25fc2458ad50782 0x77e28f81bf1386 0xcba570cacf037d 0x170a570cae102ea)) (q (w 0x2b843288ae39596 0xd8431081df089a 0x2b7426a812911be 0x272420789af15b6) (w 0xf041e488330026 0x147c0df89c30916 0x77e4bf8ad513ea 0x25fc56a83c115c5))))) (q (q (q (q (w 0x2b864e188df0916 0x2b8432882930c49 0x2b6c0ef836b0872 0x4c4e4840f135e) (w 0xf241e081bf13ea 0x20cc4bf848b15aa 0x77e4e1851f11be 0x2a324d7c439081d)) (q (w 0x147c41981df099a 0x77e56a848b12fe 0x2a32419c5ef0b85 0x20ac4bf848b027a) (w 0x20ac54549c983be 0x2a2e0ef897f0916 0xbbc546c5a10ca1 0x197c32d82d90b1e))) (q (q (w 0x2b2236ac7550daa 0x6f420781b51066 0x2b4c567822d005e 0x1d5641588bd03c6) (w 0x2b4c56781bd13d9 0x163c2d0864b0526 0xb6436b868b0eb2 0x1d5432f865b05de)) (q (w 0xf2441581370026 0x25fc266848b0782 0x27ec5458165022e 0x270c0ef88c11392) (w 0x2b6e0df8ad5075a 0xbc10e8833081d 0x18d415582a906a2 0x1f8455f88bd095e)))) (q (q (q (w 0x96c17a89c702e2 0x1a2c36b82dd05b2 0x1684304858f0eb2 0x1e2456d86510c9e) (w 0x200c3aa86d50d0e 0x4dc09484cd0026 0x27ec5458165022e 0x22e4460882b1392)) (q (w 0xeb41e083c903be 0x195c4bf848b15aa 0x270c0df865f0cb6 0x1de43c68756837f) (w 0x6fa0efc6010b16 0x120432841bf8e86 0x1bcc3c987128917 0x2ab2230c35d08c2))) (q (q (w 0x22d2343c4310ad2 0x283446c468b8c16 0x1a6627f86988dab 0x8ba36bc43b0a75) (w 0x4dc40d47138466 0x197c32b89428e87 0xe741cd81e08eab 0x1de632b8aae83c3)) (q (w 0xbb2415c5a30c89 0x4ec4dc494383c6 0x25fe26884d7019a 0x134a4e1c0950819) (w 0x10cc1b584ff08c6 0x2444e989ff086e 0x271c43d84110812 0x148c43a852710e2)))))))) (q (q (q (q (q (q (q (w 0x25443849c990e6 0x10dc20688730a4e 0x135c27f850106d6 0x21d44e3802f13a2) (w 0x21cc29388710a46 0x272643d881f1392 0x5924e9c651110d 0x7044e8801301f6)) (q (w 0x21c44e483c9103e 0x21cc29188750a4e 0x21cc2938871012a 0x24401581649393) (w 0x27ee267816493a3 0x1d1a506c5a30bd1 0x10dc4e647478f1a 0xbf43fe478d90e2))) (q (q (w 0x21c404889fe939b 0x2a2e017841093ff 0x15fa556c1af04b1 0x2afe2f885f503b2) (w 0x2b5609e83c70da5 0x594438887500be 0x272443985270a46 0x2b8610d832e95b7)) (q (w 0x18d2571c43b0be9 0x25456d4ae59506 0x2b9e0d482ca95b7 0x21c4574c52710e5) (w 0x118c4ff4adb95b6 0x21c420484110f1a 0x2bb64e1887095d7 0x2bb2577c4a70c69)))) (q (q (q (w 0x2b4a574cadb15d2 0x2a8e4e486391546 0xcbc0d58259045d 0x221c325864f043e) (w 0x10ec23d8a9b1546 0x21c43c689ff087a 0x21cc293813d0252 0x272426884d7019a)) (q (w 0x21ca4e4cae915b6 0x14dc4e488750a46 0x21fa4e4c1bf15d2 0x162a4ffc87d0a7e) (w 0x7ec1184aa39582 0x2b6e563858e9583 0x149c43883c91511 0x207c439852310ea))) (q (q (w 0xb4575481f9392 0x207c43a897f09a2 0x271c43985270a46 0x1e344e1497f9392) (w 0x271c291887509fe 0x207c439852710e2 0x10dc4e5481f92fe 0x25fe04a8410886f)) (q (w 0x265a4e3c43b0811 0x4a4e4c82f0a46 0x1e5c32247d78fae 0x29cc37946918d22) (w 0xcc379c35d000a 0x43c06c80d3006e 0x68c00949cb821a 0x29ce221836a8347))))) (q (q (q (q (w 0x270445185231141 0x22f429388a89513 0x209c293899695d3 0x2bb623f864a95d7) (w 0x1ef2578c47709a1 0x22ba579c7bf0a4e 0x216a57ac8c30a4e 0x200a57bc8590a46)) (q (w 0x234257cc8b7023e 0x1f8a57dc8bf0a46 0xe0a57ec7e10a46 0x148c46a41e183c2) (w 0x27dc2964aff9186 0x2c0639d877093ef 0x193a581c3c70811 0xfac26a4b058a06))) (q (q (w 0x254431a4b0789b2 0x2c2630589518cc2 0x1e9a585c9530a59 0x19842608b0d8e46) (w 0x147433384e1161f 0xebc1db86f29623 0x134402f83d29627 0xc1c1a14b1589aa)) (q (w 0x27541a14b178cd2 0xfcc2e249d58cde 0x2c6609e82e88b8b 0xb4e2c882d30c0d) (w 0x1a4626086910e41 0x2c6e2b386090c61 0x2c762e485a30b15 0x2c7e24889e30a61)))) (q (q (q (w 0x114622d84510de5 0x12ce25a84b306d5 0x8cc25ac5670bed 0xadc1a386371643) (w 0x29ce2208a729647 0x17dc2f8821d0b89 0x1d643b78726964b 0x2c9e2c884c10eb3)) (q (w 0x2ca6144829305cd 0x15a425789490c6d 0x2cae27084c49293 0x10320e7c1cf0461) (w 0x14b2596c05f00ae 0x2cc62618b2f9356 0x1ca4300873b0ef9 0x1a0c37187029667))) (q (q (w 0x18da1dec005077a 0x16ec2cb4b35856e 0x1ce259cc3c3166f 0x284c1fd4b019602) (w 0x1eac3304b3b8a62 0x1004386876f0f57 0x1c644a2852c8e1b 0x25162718b0a8e33)) (q (w 0x2c2a59ec4af0a59 0x1eb438e4b3f89b6 0x1e9c33047ad8cc2 0x2d0e27b8b0a9683) (w 0x1e9a5a2c4e11615 0x1e9e33087990f36 0x1bec1ae4b478c7e 0x1e6c399852c8df7)))))) (q (q (q (q (q (w 0x2d2631f87998f32 0x19125a5c08b02c9 0x1cec38e4b4d9346 0x2d3e34787ae8e3b) (w 0x10225a8c4130bc9 0xb5a014c40d0052 0x10ec0144b5385fa 0x1cec3cf864496ab)) (q (w 0xa41c147398e72 0x26ac2974b578812 0x25b64b6866096b3 0x123a5adc5690abd) (w 0x18fa5aec73513b2 0x2d5a5afc5e51522 0x278c2954b618786 0x1be41ae4b638922))) (q (q (w 0x2d9607f80ee8df3 0x15e25b3c9470c61 0x15e62af8565038e 0x2da61fe8a130a5d) (w 0x1ca250aca150a61 0x50426c47298e76 0x2d3e5a7866096d7 0xf42390c9370e41)) (q (w 0x24de2cc859700c2 0xd0a5a7cb4f05ad 0x14ba5b6c637127a 0x2c34261495392a6) (w 0xc4c1744b0d8cc2 0xdcc1fd4b6f824e 0x248e1b9892296e3 0xfa5b9c2b713a9)))) (q (q (q (w 0x66c137403f83a6 0x9be2ab862483a7 0x26120ffc19903fd 0x155c31146258aa6) (w 0x170e2aa85c28c47 0x15f2493c9271249 0x15542e3457d8aa6 0x15fe2a9857e8b8f)) (q (w 0x15124c2c5571549 0x6440f54545833a 0x2536335894c83d7 0x18722bbc54b0aed) (w 0xd541df461d8a9e 0x187e2a7861e877f 0x98a30dc54f0c35 0x63c0dc42638326))) (q (q (w 0x16ce2a685b28373 0x7a22d7c54d0b5d 0xd4c1be41e98322 0xdee1a9837a86fb) (w 0x150a2a0c1950a81 0x15544194543832a 0x2a960448ac09067 0x25e2560c51d1655)) (q (w 0x213436a49798ce2 0x2a1e0458a868dab 0xef2132c19304c9 0x25f44c043bd86aa) (w 0x260628f8b1e92fb 0x27da589c3551625 0x148459d49f78cea 0x2cae28e8b44963f))))) (q (q (q (q (w 0x2d8a228c35708a1 0x14745984b3b8a3e 0x252633689489663 0x27724c1c66f1305) (w 0x207c51549dd93ae 0x1a1e33886869457 0x12340c6810009 0x19ec00246838d06)) (q (w 0x19f633e80048cf7 0x682002c67f0009 0x1ab40d0467f8d56 0x1ab635781a08d57) (w 0x682357c6b10341 0x1b3c14041a18d66 0x1ac637083388503 0xd7219cc6df0671))) (q (q (w 0x1c041ca435d8dea 0xf9e38283e6872b 0x1a92330c7af0cc1 0x1e6c14046a58f36) (w 0x1a563b786948503 0xe52353c73b0d4d 0x1bc434b43958e76 0x1a7e378869e8d2f)) (q (w 0x1a6a354c6f10d51 0x1e4c35b469b8f26 0x1ade3c986ba8d67 0x1b1a19cc7930671) (w 0x1e5435e46bb8f2a 0x19ee3ca867a8d7b 0xd72355c7950d55 0x1e1433e435d8f2a)))) (q (q (q (w 0x1ab63c286ac8cfb 0x1aba002c7650009 0x1cbc34046af8eca 0x1b1e39786f88d03) (w 0x1b32360c6e30d81 0x1b8c34146cd8dc6 0x65e0cb80128d07 0x4a0d3c1a70025)) (q (w 0x634009419d833a 0x6660cc8012831b 0x4a0cdc19b0025 0x208c00941a5834a) (w 0x1b7e41b80128d9f 0x4a370c83d0025 0x211400946e39092 0x1bd63fc80128de3))) (q (q (w 0x4a37cc84d0025 0x1ed400947019082 0x2e00581b48027 0x6d2007c00f0369) (w 0xd642a040118022 0x15061ac8542836b 0x15020dac5490369 0x75431245418a92)) (q (w 0x18961f888328a87 0x28ba382c66d12f9 0x199c595472f800e 0x1d961b684088e77) (w 0x2dc23b7c02f032d 0x1c223c2c5cf076a 0x15fc2fb47938e46 0x1e5653d821d0352))))))) (q (q (q (q (q (q (w 0x18ca3cdc11f16a5 0x1e1c2f38641067e 0x2d044a78a5313ca 0x2a7432047af8f56) (w 0x3c005819a8f6b 0x208e17a83428ff3 0x2c3a419c7231681 0xe344b04837876a)) (q (w 0x21062df8abe907b 0x2582422ca751299 0x1b92424c56f0ae2 0x25b42f4484d929e) (w 0x1b2e34086ca92fb 0x1002517c3c116ad 0x285c2634a9d93be 0x102402d83d4961f))) (q (q (w 0x87453d4b2b881e 0x170a5a2c5f10bee 0xba25a9c64f043e 0xc143424b63824e) (w 0x19144d884c4860b 0x2dc617e84ed023e 0x2dd607e80fb0339 0xd124b6c96d0bc9)) (q (w 0x1e4c2634b77969a 0x2dee372899896f3 0x50a5bec1c904c9 0x168c4be4b7f8012) (w 0x2e06227848e92fb 0xffa5c1c44f09a9 0x2e162e9807706ee 0x1d125c3c7930981)))) (q (q (q (w 0x26c4261474593ca 0x168c1da86909713 0x1304394874a9717 0x2e361da83730abe) (w 0x190a5c7c5a10be9 0x2e4617e811f1712 0x130430085870c7d 0x173c5c6458793ca)) (q (w 0x16c0038a2c971b 0x130a5c9c3d5145b 0x17fe321879b0bfe 0x190a5cac47b0c9d) (w 0x182c2768307134a 0x2e5e10c85c6934b 0x65a5ccc5970b3e 0x1a2431a4b9b804e))) (q (q (w 0x182c27683070d13 0x2e7e5408600973b 0x24da5d0c9df0919 0x1b1c3b04ba38b6a) (w 0x2b1c38d47618b5e 0xdcc29f848d0b16 0x18025d2c459076a 0x298458e4ba78aba)) (q (w 0x2986305853f129a 0x2e425d4c13d09ad 0x16ac4b04b9189da 0xc1c5b945ab8b5a) (w 0x2d4e5a9864a8b5b 0x1e8a5ccc3c71731 0x47c2ff4bab85ee 0x1db42f545ff89da))))) (q (q (q (q (w 0xa4c3284bad868e 0x2ec6149826e975f 0x2ece08b825b05d1 0x1942599cb330981) (w 0x165a5d8c64b1762 0x8cc4cc4bb587d6 0x20de2e88836976f 0xdaa2bbc1cb0aed)) (q (w 0x1d8a28ac5130a2a 0x11f45764bb98d0a 0x18fa5ddcbb115db 0x1d7c2d74bbd8b46) (w 0xe6c1cb85f08ebf 0x17d41d085f2977f 0x18dc13e861c9783 0xf641fd4bc38c62))) (q (q (w 0x5c3414bc587ba 0x2f1e1ff83fb009a 0x135a5e4c3ed07a5 0x15dc31a4bcb8252) (w 0x107c4aa45778c62 0x16dc1e28596979b 0xfec02683be979f 0x107c2984bd187fe)) (q (w 0xf8c1ec858a97a7 0x2f563cc864287b3 0x26761a1899d0a59 0xbaa5dec60b1779) (w 0x2d742964bd7862a 0x2f6617a89f696bb 0x2f6e1cf83a51325 0xbaa5eec3a50be1)))) (q (q (q (w 0x1b941a34bdf825e 0x135c066846697c3 0x17e62d085f897c7 0x17e25f2c3730919) (w 0x2f8c26845f98ace 0x2ec45f3c3ed17c7 0x2fae2df8bb097d3 0x3345f6c3d309ad)) (q (w 0x2fbe58a8467001a 0x2fc62da8a9b126d 0x25ae4a8896b0685 0x165c2cf83f3172d) (w 0x1ab435f81ea972f 0xbf439c852e8d7f 0xeb45514bf389ee 0x2a8e26a84d7089e))) (q (q (w 0xd0a5fac5b70b2d 0xbdc4cc4bf785ee 0xf161e28b3697f3 0x1ade33f86b703d1) (w 0x2cde3d48a5b0c01 0x14ba196c32d0ca1 0xbdc4fb4bfb883e 0x14b44d584c497fb)) (q (w 0x300620985f697ff 0x1eb45f2c45917c9 0x139c37947ad8ba6 0x3016580852e9807) (w 0xdaa603c5a10c99 0xc041a14c0987de 0x30362e0864c9817 0x1d92042c0850819)))))) (q (q (q (q (q (w 0xbf42ff4765875a 0x12343b284c08bff 0x2f8a3b2c7151352 0x303e5cc8b9706ca) (w 0x3046204839916ad 0xdf2609c3ed0c95 0x1a0c1de86ff06b6 0x130c00d80510172)) (q (w 0xd6e247848d0982 0xdf61b6853f0abd 0x165a1dec11702c9 0x9dc30f46ff9536) (w 0x193230fc6010c0e 0x2cbc2604c158b7a 0x305e11d8684965f 0x3066240847b12d1))) (q (q (w 0x303a60dc4310a5d 0x8c08a4c0f878e 0x17a2011c383005a 0x175c31f4c1d9602) (w 0xd6a2ebc60b0c62 0x164206435b88b2 0x279449d85d6983f 0x1cc43998735129e)) (q (w 0xf0c5fa45d78a56 0x308638a848c97eb 0x2c2a4a3c9470a59 0xd7437e4c238b9e) (w 0x8dc11e86848dfb 0x309e18a82e6984b 0x177431f8a750c61 0x175e30585d70bb2)))) (q (q (q (w 0x9922eec4590ec9 0x1e0430d476584e6 0x3a45c0461b8d8e 0x30a61e5840c9703) (w 0x253a615c3ed0be1 0x10d454a4c2d8b9e 0x2d861af8b60952b 0x16d45ed8aed06d5)) (q (w 0x1e561f68794985f 0x2afa615cc2b1689 0x259431b47958f2a 0x1c544d4835a92cb) (w 0x98a1adc52d0e62 0x176432246c98d92 0x1e0636387808bb3 0x1352618c49f0a61))) (q (q (w 0x48c0684c3388c6 0x2d9e5b38530986b 0x2faa61bc71d0ef9 0xfc41b54beb86ca) (w 0x30ee15786849873 0x255261ec3650b85 0x2c042f54c3f8826 0x123a620c43112f2)) (q (w 0x11642464c4388b2 0x311e30589d4988b 0x31262608a170925 0x2caa346c68d05b1) (w 0x312e1af839917b6 0x1b3613186cd0df5 0x1e12626c6091609 0x1d6a627c3b5170e))))) (q (q (q (q (w 0x2e7c38b4c518e1e 0x314e34782d8973f 0x1b5a62ac0cf08cd 0x1ce42964c578a06) (w 0x25e262cc4f70e73 0x2f5260ec431183a 0x15a44a04c5b89ee 0x180c22b82629283)) (q (w 0x1d0436281b50c02 0x115e2d586850cfe 0x317632c860b0d11 0x185630b86150b55) (w 0xbf42ba857308ad 0x18c44a6830b0612 0x182c3218bbd0c7e 0x279439887a50cb2))) (q (q (w 0x115e39a893b0e66 0x19642ba82b90c6d 0x317e08f84c28c2f 0x16725fec4e117f9) (w 0x7dc1754c6183f6 0x9ec05b80da98c7 0x724106810908e6 0x26640a7814d0986)) (q (w 0x1bbc35489a90686 0x2de17a873d0e62 0x8341f084730d69 0x36e0a7814d0392) (w 0x42618384f713ed 0x2fe2106c1f905d9 0x191213dc4e1133e 0x78c11643e185fa)))) (q (q (q (w 0x15cc2ba85aa88e7 0x15d62e48a0c8ae7 0xbb235acb4d17f1 0xadc4ce499f83fa) (w 0xabc605499d895e 0xd0c13e8642941b 0x1e2c5fc4b4d8602 0x138c5ec4c0b85ee)) (q (w 0xbc4156834298cb 0x31a614282ec98cf 0xbd45bd4c6b85d6 0x17bc2074b7b929e) (w 0x31be286865098db 0x305a638c60b0c01 0x138c5984c17846a 0x31d618f865098e7))) (q (q (w 0x8b263bc0830459 0x7e41754c7984aa 0x31f6124822c98f7 0x3c609b80f102c9) (w 0x193a63fc08d0821 0x116450c4c81850a 0x3342684a19988a 0x7fc1154c8389ae)) (q (w 0x321e12a822e990b 0x32260fc812705d5 0x103a645c93b0c61 0x1c5453c4c8d812a) (w 0xdcc54e8be494f3 0x11645878be4953b 0x131c50b848c961f 0x16641f683d0991f))))))))) (q (q (q (q (q (q (q (q (w 0x284c1fe4c918b3e 0x12dc1b084ba9927 0x12ee3c08bc2896f 0x158a3c0c087045d) (w 0x15a44abc63712ae 0x194264ac5cb056e 0xb9a64bc21b043a 0x9ba64cc2eb0196)) (q (w 0xf6c2f24c9b88f6 0x1d2c387841707f6 0x1021edc9310ece 0x278426a441783b6) (w 0x10c4505882a993b 0x1dd63ba86009417 0x327e0d48249148d 0x1112541ca830c01))) (q (q (w 0x261e12985f7130e 0x2662650c3e90889 0xa1419a478b8f16 0xbb2652c21b1947) (w 0x32a61188ca78542 0x3022063c0c70335 0x302626c84d708f2 0x32ae02d80610461)) (q (w 0x2662656c2530315 0x4ec3b44caf85ea 0x32c61b685648ed3 0x104420683971811) (w 0x32ce5638590872f 0x14ce2ba8b010a65 0xdea65ac53f0c01 0x11321bdc3530dfa)))) (q (q (q (w 0x2a0430246fd87de 0xd642a48a7c8c0b 0x32e61d68590996f 0x18ca65dc21f0b8d) (w 0x10c448a4cbd8c16 0x33062fa8866997f 0x592661ca810c0d 0x265a662c1370192)) (q (w 0x135a663c0fd01f6 0x2dae5b5846708f2 0x170a664ccc702c9 0x332e1a8864d043a) (w 0x119a53aca750c81 0xdfc4d74ccd88f2 0x2d141cd840e935f 0x2e5464e4ccf8872))) (q (q (w 0xe0a283c3610a0e 0x14fc2c64b958872 0x3f407d89c899a3 0x334e1f583d49393) (w 0x190266ac39b0705 0xe641c14cd78b46 0x964328879499b3 0xf540eb83eb07da)) (q (w 0xb840fc81ed0552 0xbc118822f05c6 0x103c2068a0106fe 0xadc46c4cdb82ca) (w 0x2bf432f86570686 0x207c57b82f502e6 0x5e40bb8cdb100a 0x6fc0b689cf1512))))) (q (q (q (q (w 0x270429189bf1392 0x964565859899bb 0x6fc29d85191326 0xe6429e83d5045a) (w 0x33542b2835f06c2 0x73c0db8afb0706 0x24c416c81e30462 0x2466e86e512b2)) (q (w 0x336c57b814305ea 0x197c4e48165022e 0x20140bb89cf0cb6 0x6fc0bc881f02da) (w 0x2a24207836d081a 0x14f64e08523137e 0x1844e4c9f302c9 0x26fc206853d00be))) (q (q (w 0x14f62918a891382 0x129c1a3893d0ef1 0x1de632f8657056e 0x5cc57e8afb11b2) (w 0x14f421d8aff0482 0x148c0bb87c11512 0x14f60df8179103e 0x196032806914f9)) (q (w 0x1a608d80d30299 0x167a4dfc53f0c05 0xffa53ec59907da 0x107c3de4acb86e6) (w 0x336e1c0803095ef 0x21d266ec4230bd5 0x324c2984cdf8e76 0x2f4a649c671083e)))) (q (q (q (w 0x13dc2964bd38ce2 0x338e2dc859899c3 0x339629d81550a31 0xbaa673c41f07f9) (w 0x32ee53e85991976 0x19642718b590989 0x9444414b598cbe 0x2c3714ce98f9a)) (q (w 0x2a675c8fb001e 0x1fe2676c24b048a 0x8aa677c24b048a 0x65c007800b0332) (w 0x206a678c00f0016 0x33ce430800f0016 0x1974262879307f9 0x108c66047938cbe))) (q (q (w 0x2241164cc18826 0x127c5984cf583ee 0x8ac02b8b9a99ef 0x11645984b9b845a) (w 0x33ee0088cf299f3 0xbaa67ec1f70331 0x32645cd4cff8272 0x33c60088cf09a03)) (q (w 0x7b4680cd0105d5 0x132c23c84689a07 0x1934240826e88d3 0x2a1431944cb8ca2) (w 0x341600889b8950b 0x21ec0f681f70016 0x2c0078d049a0f 0x23c4dc4d0590f6)))))) (q (q (q (q (q (w 0x86c10a822a9a13 0xa2c162829d1a0a 0xfc453d4d0b82e2 0x5921f8c5f30bee) (w 0x10845ac4d0d826a 0x23c0d34d0f876a 0x8645234d118112 0x13dc24f8c5c9a27)) (q (w 0x5cc3fe887705fa 0x214c439888302ce 0x221468582ab14e2 0x182c5c84d0b82e2) (w 0x21cc4418d1588b2 0x4dc42987fd10ea 0x196468581350246 0x342e0b888850cbe))) (q (q (w 0x8ba684c0891a11 0x345e68482310426 0x5c416282bf1a0a 0x47c6874d0b9a16) (w 0x346e4a386349a33 0x21ca685c29d1a15 0x4e44dc4d1d893e 0x33c26c4d1f826a)) (q (w 0x10841da8b689a43 0x2da632f865d0cb2 0xa642cc821f05cd 0x21ca0fac1f50a8a) (w 0x3412691c87d06e6 0x34960b881f1057e 0x2e42693c5451921 0xa2c1734d2988b2)))) (q (q (q (w 0x16f42a285989a57 0xafc1628d051a4a 0x5c4685888710f6 0x75c0e8822a8a8b) (w 0x221c18e84ca9a4b 0xafc1628d051a16 0x138c6024d2d82e2 0x34c614c82e69a5f)) (q (w 0x221c18e8d2d0432 0xafc1628d051a16 0x24c42b04d0b82e2 0x108424f8a149a5b) (w 0x21f41b9817310ee 0x20c43887b910e6 0x343698073012a 0x197c32e86591a2e))) (q (q (w 0xb1468288850a8a 0xa740b88d0b057e 0x196422c8cf68a8b 0x342e4b1872699ef) (w 0x1b4a245c48b04dd 0xffa68bc23103e2 0xdcc2108ba19742 0x1edc42e8857093e)) (q (w 0x1974435885910c6 0x1a1c47b4d338cbe 0x127c4eb85f309b6 0x23fc3e288df11de) (w 0x27b419a85530aaa 0xbb40f682230022 0x1cc04a8d3314e2 0x44c068844f02ca))))) (q (q (q (q (w 0xa640b3816f02e6 0x151419b81710556 0x3082089c2c5057e 0x170464f4c2186e6) (w 0x7c42de85989a67 0x7b456682ea9a6b 0xffc1b986e09a6f 0x127c29887311422)) (q (w 0x5cc4cb89bb0842 0x25441386f90026 0x1cc04780890106 0x197c32e865902ca) (w 0x34aa088c1110226 0x74411441138506 0x122c3114d2b83ae 0x108421888ae8917))) (q (q (w 0x138427188168c47 0x1fec687885a9a73 0x34ee43288570f6e 0x34f608b81390276) (w 0x45c09a81371a75 0x206c6878a009a77 0x4c38088270dea 0x343e08b8d3d1a76)) (q (w 0x217409c81351375 0x138c60285ea9a77 0x1fec42d85690862 0x21ac43388630f6e) (w 0x196409a8123026e 0x301619b865f0cba 0x17ac3fd8d2f10b5 0x15a421881250276)))) (q (q (q (w 0x219c43187b71036 0x197c32e865910d6 0x9aa697cc05066e 0x34ec6028d2f0272) (w 0x8cc124824702e6 0x151419b8a97045a 0x6c46934c058222 0x11645bc84009a4f)) (q (w 0x2164434886306e6 0x216c6938865076a 0x197409a813710ae 0x22403981170cbe) (w 0xcdc0888c05012a 0x23c04481a50a8a 0x21840084b79980a 0x138c67b4c05826a))) (q (q (w 0x202c46f88cf11f6 0x349e005817311fe 0xed437289a9098d 0x209c64887010692) (w 0x116417780950466 0x1b8c173823119e2 0x66c0ce81971402 0x49c4f68d271072)) (q (w 0x30146798139027a 0xaac32f865916f2 0x44408b8545066e 0x349a41cc2c5057e) (w 0x664679813d024e 0x45c19b8c0513da 0x23c1174b7980ba 0xb145bc82130382))))))) (q (q (q (q (q (q (w 0x20e42a28111057e 0x2de414e8d16980b 0x20e402e82bf058a 0x21b2679c5450222) (w 0x33044c6879309da 0x1edc42b83b50916 0x33cc0398083012a 0x4dc43287fb10b6)) (q (w 0xcdc40d81f10246 0x84c10a805d022e 0xafc1628b790432 0x301441c85450222) (w 0xafc2a28b7903da 0x4460888839058a 0x19644bc8af70a61 0x196463945458cbe))) (q (q (w 0x236425787e28f27 0x263653985f69073 0x197432c84211429 0x10c44a44a158cbe) (w 0x224568816495ef 0x217427187fa95a3 0x30162da85f296f3 0x4a660c3b507f5)) (q (w 0x33ce04780830112 0x592693c2e30461 0x13845984d2f811e 0x228c3c988009a7b) (w 0x4f41754d3f914a 0x19745c384009a83 0x13dc46d4b878cbe 0x1f3a69ccd39100a)))) (q (q (q (w 0x22c26a1c8b30842 0x182c3e6468b8d16 0x182c46b4d458fa2 0x197c32c8d1a9a8f) (w 0x1c6638c8c429a37 0x2d7632f865916b9 0x28526a4c3f30b85 0x7e46484d4b86e6)) (q (w 0x3536015896e9923 0x8c26a7c09504d5 0xd8428c4d51811e 0x34e452a451986be) (w 0x19346a4864e94ab 0xfc26a9c28f1a93 0x8ba6aac22b03f2 0x145a015c0250056))) (q (q (w 0x14541f789bd13c2 0x7c467144818902 0x446abca9b19c7 0xf7441e4d5984d2) (w 0x179410581c904f2 0x19942f386410c7e 0xac425885aa8417 0xd7c22542b98572)) (q (w 0x1640ff44498892 0x7440d48d25045e 0x15a42f341d183ae 0x12344ef83fa8897) (w 0x20f618a83508963 0x2ebe2da8baf1579 0x120632684810ca1 0xed44ba870f07f9))))) (q (q (q (q (w 0x29cc29d4d5b8a4a 0x357e2da864c9abb 0x13526b0c3b50989 0x1dd42af4d638266) (w 0x19942d1896c8eeb 0x14a40df8bfc92db 0x1b16362867e97fb 0x2126b2c3c70819)) (q (w 0x1540374085887a 0xe0c1f58b2a80df 0x19b448f4d6796ae 0x1eaa510ca2111d6) (w 0x1f624b1c53f12c6 0x22e26b4c86b094e 0x21cc46384af02f2 0x5e44424d6b8fc2))) (q (q (w 0x35ac25084a711d2 0x5e43f24d6d866e 0x35b43ed87f3093e 0x317a6b5c3371ad6) (w 0x20c2234d6d88b2 0x129c37c4d6f812a 0x87c5234d718fae 0x7040184d738362)) (q (w 0x1f926bac08f01fa 0x23a26bbc49f094e 0x35e66bb87f30942 0x35ee45c84af0fc1) (w 0x35f61b08365088d 0x65a6bfc97f10e1 0x231a6c0c1370276 0x22826c1cd791af6)))) (q (q (q (w 0x15826c2c7df0942 0x128447347458e8a 0xc9c1a84d878fe2 0x1641154d89848a) (w 0x362e68e888480b3 0x35ac19b817110ee 0x262a6b5cd6b02e6 0x164117498b83f6)) (q (w 0x310c61b860680b3 0x7541174c3788b2 0xd7c6674d8d83b2 0xd7c1ea892e999f) (w 0x13144d58a0e9b1f 0x25fc20783ad0826 0x2f624d5c523012a 0x89c1764a0f866e))) (q (q (w 0x3ec136816517b3 0x65c09c81649b23 0xdcc4c04d0d9a1a 0x14fc68584c69b27) (w 0x342e32f865d076a 0xba417581f7018d 0x136c54685e8818f 0x18841b54a8d8ece)) (q (w 0x26ce17a89b29b2b 0x11a2312c21d0c49 0x15542e24469819a 0x35de6bb8d7a8b8b) (w 0x15d25fcc66917f1 0x443fc45758cca 0x1b6e33186da8ff3 0x310a415c6651055)))))) (q (q (q (q (q (w 0x6c46994c438a46 0x35ee0f88c7c9a67 0x2f923c2c5250f09 0xe7c6254be58a4a) (w 0x28363318a0c873f 0x339a625c33718cd 0x65465b4c678b9a 0x7d60d881f4996f)) (q (w 0x33725fdc67117f5 0x19d41a14cdd8b9a 0x2e763318b9c99cf 0x1eb230dc54f0c35) (w 0xcdc63247ad8a4a 0x302e19b8c0a98cb 0x1a22649c5cd1925 0xda428346898cb2))) (q (q (w 0x259e33589668a0f 0x2d7a584c6631611 0xd7c5174b5f8cca 0x269633189a4945f) (w 0x16aa53bc66914ed 0x149458745ab8a9a 0x9ee28e827a961f 0x323a4cec66d1339)) (q (w 0x19c460e4c8f8a46 0x31262918c48983b 0x15ca54ec5d31539 0x19a45a645738a96) (w 0x365e3338c5a969b 0x2eaa30ac54d0c29 0x19c45054bab866e 0x21262a588489417)))) (q (q (q (w 0x3252299c6650a65 0x17244b64c958cde 0x258e2e7896292db 0x2d9a258c5270961) (w 0x149c5c64b678cda 0x175e32d85d6971b 0x2f4a3d7c6630f5d 0x19bc5914bd38a42)) (q (w 0x2de6b580b69647 0x31121adc51d06b5 0x14846334c458a46 0x2fee2908bfa98cf) (w 0x31925dec66b1779 0x19a46054c658a3a 0x14862908c929817 0x20da649c1b1193d))) (q (q (w 0x199c5f948378a4a 0x2fc61af8bf097e7 0x286213dc67504f5 0x149c54e4a198a46) (w 0x313e2938c4e953b 0x2eaa64fc09514b9 0x149c5d24bab8cd2 0x175e32a85d6974b)) (q (w 0x170a05bc11f016d 0x1443654d998432 0x2e4076827704c6 0x181c30084c30982) (w 0x197c29f84591886 0x17c26683d480a3 0x1b2e4308cfa8173 0x320a67dc30714ed))))) (q (q (q (q (w 0x11643c94d9b8a06 0x1dc1ba83fe9b3b 0x2a621bac65f0cba 0x28544c08d9f80e6) (w 0x136c26a4da18cb2 0x258610889609b47 0x52c0a484f109ea 0xcca08cc11901a6)) (q (w 0x6ac1b283ef13ba 0x324c5548bc10bea 0x57c1164149948e 0x277608f8cf88297) (w 0x19644ee4da589c6 0x14fc2b049dd9ad6 0x2dfe0038b7e9b4f 0x33c26d4c3c7072d))) (q (q (w 0x17dc2fa8553043e 0x197c32c8c589b57 0x7600e81b898b3 0x292c0dd80891909) (w 0xaf419183509b5b 0x36b46d8ccf11b5f 0x1f426d6c5c10b6a 0x20026d9c8b50842)) (q (w 0x31626dac7b30842 0x36cc6da8db785fa 0x8640ff4db99ad6 0x36f62c980611b77) (w 0x36fe04a89c3045a 0x23a43058a750c61 0x159c6b5865911ce 0x201c17e88eb0b42)))) (q (q (q (w 0x36b46df8db911d6 0x17dc2fa85530b42 0xb340ba817902d6 0x35ac6db4a758826) (w 0x8ac02c8dba9b6f 0x36ee15e83509b73 0xaf46784dc199e2 0x14646ae4dc38582)) (q (w 0xd7c53d4b039606 0xd442bf821f1b8b 0x2e944394dc7853a 0xcdc6b5865d1106) (w 0x21d44c884d69b93 0xf4c116815f1b92 0x18e443f82cd03fe 0x3726294833710e2))) (q (q (w 0x372e02e82a702c9 0x37240448dcd845a 0x21f46df85a10b7e 0x104c2fa8db90b82) (w 0x372619b8a75059a 0xea401fc16f007d 0x8b40ff80550162 0x21dc21087b90106)) (q (w 0x36e42e088711b92 0xcdc2fa85f71b7e 0x37261668a750826 0x29ec058835f007d) (w 0x8b410c81ff00aa 0x15fa01fcdb90106 0x1d1436d4dcf8376 0x1ff444182fd0a7e)))))))) (q (q (q (q (q (q (q (w 0x3574442816d09b6 0x21dc6e78361074a 0x21f401f87b90842 0x36fc6dc8871036e) (w 0x19742fb85f50ace 0x21fc166887b0826 0x29d419b8dc9110e 0x21c421087b8807f)) (q (w 0x85c0b4806e8e8b 0x15fc1d480b106be 0x10843dc8083045a 0x6ec2a18c8d10e2) (w 0x20c3a2406f8826 0x1be037822f012a 0x18fc22982fd09f9 0x27942468be50c82))) (q (q (w 0x18c43c387890e2a 0x220c439860b06e6 0x1ee420c841d10fa 0x197c32c822f0106) (w 0x168443c886f1ad6 0x16d44438dbf10e2 0xfc16684130bea 0x158a058ca75066e)) (q (w 0x1e5c439893106e6 0x136c3fe82fd0c8a 0xd845288d5d02da 0x6dc0dd887d0afe) (w 0x16d443888870162 0x21dc2fa85a11b7e 0x104c32e865900de 0x159c01f82cd10f6)))) (q (q (q (w 0x300419b8a75110a 0x1cc0db822e807f 0x24c41ff856300df 0x182c31887871422) (w 0x21f4441887306e6 0x16d44388887110a 0x17dc2fa85671b7e 0x35ac32f865d0cb2)) (q (w 0x2c6166803f066e 0x2f942b287410a81 0x284438a8931178e 0x19642958b3b0e62) (w 0x30d210bc65f0cba 0x26340c540e181c2 0x59406f80e30106 0x38e07d80e101a2))) (q (q (w 0x38c09b8d2910e9 0x221c30580e10ffa 0x291c68285ed0b6a 0x197c32c81bb0546) (w 0x338c05880fb10f6 0x21cc44288831536 0x14dc55440e1866e 0x4dc26c84d50b26)) (q (w 0x27645f28875179e 0x21c41b983ff0e16 0x8ac03980950106 0x197c32e80e1045e) (w 0x2a6c058803f1ad6 0xcdc439888310fa 0x3861b98ba08163 0x594039809510e2))))) (q (q (q (q (w 0x2c4071c44f019a 0x197c32e887d10e6 0x3ec01f83371ad6 0x197c32e80e28163) (w 0x21cc43e80fb1ad6 0xed454e40e3866e 0x21c4536887509fb 0x21fc0b28073012a)) (q (w 0x25427e88708a83 0x344c0ff474180e6 0x1d04117822d0376 0x38c2a0813710ea) (w 0x35ac43e888310e6 0x34166887b007e 0xcdc058887f01f6 0x38e2708cf68163))) (q (q (w 0x25fa2a0cd8102c9 0x26e23a0c9c3172a 0x8bc11681c11b96 0x2c619b80b11a12) (w 0x1d160b282a7045d 0x292c11681b11a25 0x34fc22c88a094eb 0x4dc0bc88b11146)) (q (w 0x45c6b588270246 0x17411781c10162 0x239a59dc745045a 0x11641b98847042e) (w 0x23225d0c3571462 0x30d640188b917e6 0x238447389d917c9 0x2e842618b310e4a)))) (q (q (q (w 0x236a5d0c65f0cb2 0x2e8440288cb17e6 0x197c0a18a550166 0x360408b8d6b059a) (w 0x291c19185a1186a 0x6dc01f865f19e2 0x2c414e83510382 0xd9c2228daa9743)) (q (w 0xd445d081b306c6 0x16040588175053a 0x5e4166805d03fe 0x292c53a8b3b02d6) (w 0x1d14058822f045a 0x2cee06581d28e8b 0x17b62a185ed1919 0x1d042f6859307e1))) (q (q (w 0x8b419981b3148e 0x5ac0e08a751496 0x15542f945ed845e 0xc8c2f64ba18aa6) (w 0x2e846e18cf106a2 0xb343a28a4b14ea 0x2fcc45a45ed8162 0x1cc450883fd1002)) (q (w 0x197c32e86590a62 0xdcc25847459ad6 0x113c3a289c511c2 0x167c1d681a701a2) (w 0x2540398d6b0cba 0x1d1654d8089011e 0x30d43a28dc707e1 0xaa41138a470b42)))))) (q (q (q (q (q (w 0x58419182850522 0xd440bc816b02be 0xfc32f81af057a 0xa460588ba10bda) (w 0x1d162f98bc10afd 0x2e841488d7319e1 0x261e2bf898694eb 0x2fce45a83731215)) (q (w 0x36dc40683731001 0x1cc438a848d17e6 0x35ac32f86590a62 0x271407088e09a27) (w 0x39c068844f1a26 0xa5c4c38361032e 0x36b42dc8c351b72 0x57c0b08c930b42))) (q (q (w 0xd440b8817902d6 0x19741488cf114ea 0xfc6b582cd0cbe 0x2540588ba100e6) (w 0x17b40418089011e 0xccc6d68148807f 0xb041a8817902d6 0x20c01f81ab0352)) (q (w 0x2e842f682cd012a 0x87c649403f8162 0x3860dd8a468163 0x316a0a4cdc50afd) (w 0x1ff2148c65f0cb2 0xdcc6d045ed82da 0x19640748980930f 0x29d619b88731ad6)))) (q (q (q (w 0x30d664f8d8f0705 0x1dda62dcd0503e2 0x138c4ee4d1380c2 0x151431187ca93bb) (w 0x34a632f86590a62 0x1ed632c87b505b5 0x8b40e0805d0335 0x34fe0658d09045e)) (q (w 0x18243108b91110d 0x1e3429c8537090a 0x1e3619b865f0cb2 0x10341b683ad191d) (w 0x21c43c68dab991a 0x220c22c879310ee 0x2f923c6c3371ad6 0x289e32e8373144e))) (q (q (w 0x21cc113878d18b5 0x21c443a81c10376 0x48c06687fd066e 0x8b402e89b90182) (w 0x21d45138871012a 0x35ac0db81c11b02 0x15a44418873022e 0x221401f888110fa)) (q (w 0x276c5f24c5b866e 0x4dc438863710ea 0xaa468480950556 0x220c2b48c5b045e) (w 0x22146b5865910fa 0xfc44088731a7e 0x1745cd49db866e 0x3f407d89b918b7))))) (q (q (q (q (w 0x28a24edc33713b6 0x35fa514c65f0cba 0x15a4514836d06e6 0x8b40db806110fa) (w 0x21cc68489b9045e 0x35ac07480fd01f6 0xfc19b8881110a 0x35fe4ed81651a7f)) (q (w 0x9f40808065013d 0x18c431b861701da 0x1a5c49d87fd0fb6 0x1c44385816d02e6) (w 0x36841ff8a2b10ee 0x21f42b4887306e6 0x35ac32f865d0cb2 0x108c43c886f103a))) (q (q (w 0x1ee419b89e710e2 0x1cc68480830166 0x22144ed8d3f1afe 0x276e01f83371102) (w 0x157a515c0fb0331 0x253469fc48d0bf6 0x1c2c49d89d90e8e 0x22e4211837307fe)) (q (w 0x1f0c4e288e911ce 0x35ac32f865d1266 0x41c0a84d7f80e6 0x319c1f28801013e) (w 0x1b441d689210576 0x1aac2cb84db0ec6 0x1684107864b0d0a 0x153c304827d0392)))) (q (q (q (w 0x24ac31b85e50bd6 0x197432c8569129a 0x18e42c083371ad6 0x352c46341078862) (w 0x41e6b581071166 0x1efc1b9841f07fd 0x294c49d81070f7a 0x1a5c3548a111262)) (q (w 0x1cf439887370e6a 0x197c32e8d7f1a52 0x41e039803f1ad6 0x27741d684d911a1) (w 0x22fc470880d0a42 0x35ac08389071156 0x352c472410780e6 0x1f2c45788c3120a))) (q (q (w 0x74c067810702a3 0x57c15482850666 0x2540b0817902d6 0x1cc01f8d6b0106) (w 0x7fc1778a9b045e 0x8ac4ed8351042a 0x1f3a083c059059a 0x22cc4638c679a96)) (q (w 0x34a439a893b155e 0x35ac32c81791afe 0x2abe03989db007e 0x352e26b89e11215) (w 0x252c1d688d10c16 0x2034218852113ba 0x241c45588bf11c2 0x2abc47789090f8e))))))) (q (q (q (q (q (q (w 0x1cc6b5865f0cb2 0x57c4ed816b02f2 0x112425b83ab02a2 0x25401d838502f2) (w 0xb042be8083011e 0x1cc08382ab0222 0x276c01f8d6b045e 0x5744c388c2820f)) (q (w 0x12420a8c4211ad6 0x19641b9856914f2 0x23c0cd45218cbe 0x2abe32c8d9294f3) (w 0x15a448f4d93883e 0x2b2c4614dad9216 0x2b2e32f865d115e 0x255e32e865912ad))) (q (q (w 0x4dc45c8c451195 0x3ec38e88e713ce 0x1842b181970e96 0x32344e1822d06da) (w 0x1f0c21188a5138a 0x35ac32e893311c2 0x5e408381c1036e 0x36de20989db02ea)) (q (w 0x4dc6e2c4e30f81 0x3ec4cd89e70a5a 0x1842b181970e96 0x32344e1822d06da) (w 0x1ef43d98569012a 0x257420f84310f9e 0x197c32e86591b6e 0x7040db803f1ad6)))) (q (q (q (w 0x276c0ba816b020e 0x277448a4db78826 0x279c09b88c311aa 0x8b403086f101f6) (w 0x1f2c31180951386 0x104c6db881111ca 0x5e408381c1007e 0x36de4ed817502d6)) (q (w 0x2d644d583ad0cf1 0x4dc46188d509c6 0x196404a89e7022e 0xdcc10b467981f6) (w 0x35ac68c84e31186 0x241444c8843036e 0x5940398aca842f 0x22bc10b88d5026e))) (q (q (w 0x70405980fb0cf2 0x5ac4088107120a 0x1cc450881750f96 0x276c0bc88e50a62) (w 0x197c32c8d6b007e 0x5440b246799b6e 0x116c4614acb9b02 0x235408f8793042e)) (q (w 0x7046b588af1596 0x85e3e588e5120a 0x22410b8d130459 0xfc40886790de2) (w 0x5ac0bc81070382 0x116e6db89db02ea 0x236c46b845711b1 0x2d64416888d119a))))) (q (q (q (q (w 0x19e632f86590a62 0x22e44658a1911cd 0x20142ee88128f27 0x14c433c87311006) (w 0x145c5d88a550f26 0xe0c6df835f06c2 0x197c32c836d0806 0x5ac0bc8d6b059a)) (q (w 0x45c22d8db713b6 0x5943bb83ad026e 0x8b4689819701f6 0x1e4e08381c1012a) (w 0x200c40389ab1009 0x26c436d49ab8cb2 0x239c4758acb898a 0x26ac33c88e91196))) (q (q (w 0x2ec41a88a5505de 0x164c28b83631b86 0xfa452c844d03e2 0xeb43c98c8d193e) (w 0x59408b81370eee 0x8b4689819701f6 0xfc6b5865f012a 0x5ac0bc81070382)) (q (w 0x116c6db89db02ea 0x123422986fa8cf3 0x1c741ca88e7178e 0x1d2c1ed81010e1e) (w 0xdcc4ab85631452 0x23843f288a51172 0x24cc418888f11ba 0x197c32e865911d2)))) (q (q (q (w 0x28fa080c0b31ad6 0x368445543958cba 0xe543e38a31026e 0x1cc44988715091a) (w 0xf6e32f86590a62 0xbf43c9c60b1b2d 0x352c4abcd6b0cbe 0x59403983fd075a)) (q (w 0x241c4ee88d1026e 0x3ec32e88ef1156 0x35ac29887311422 0x192a4d5c65f0cb2) (w 0x255c45188b513c2 0x22a445885a113ba 0x15a41b986090bca 0x19741ed89ab129a))) (q (q (w 0x1cd449d873714a6 0x197c32c8d6b0a62 0x2f9436a8da087b7 0x22cc3e7891b06e6) (w 0xeac00683db1212 0xfc2be8449070a 0x12dc0dd81750076 0x40429887310e2a)) (q (w 0x5c422d86790382 0x41c0db89db02f2 0x36dc32f86591ad6 0xff41d9892087b7) (w 0x231403a87630a7e 0x83c30a8cb70d0a 0x15842f585e50562 0xe544a4836f170a)))))) (q (q (q (q (q (w 0x1efc30b894d0ad2 0x1f8445f88a1118e 0xf6c414888b1176 0x28444988a531276) (w 0x14c439887370e6a 0x197432c80b30202 0x41c0db8d6b0cbe 0x276c0ba817102f2)) (q (w 0x40633c845b1b6e 0x1a0437d83e50231 0x265c46280430c1a 0x22841b78b850a9e) (w 0x1b0c36882430576 0x9f40d086850d56 0x179431b820f0392 0xe54494892b0bd6))) (q (q (w 0x28444988a531276 0x1cdc39a854f0d52 0x14c45b3873d0e62 0x35ac32f865d0cb2) (w 0x15a40e081b7066e 0x41c45c88bf118e 0x116c6db89db02f2 0x236208cc1010cf2)) (q (w 0x2abc4ee80e90a82 0x22cc474891b0112 0x7046b589090df2 0x1a04075848e8487) (w 0x209c0d085fb0086 0x72413e87df1162 0xdcc1bc854f041e 0x179431b89291256)))) (q (q (q (w 0xe544a685610bd6 0x197c32e86590ad2 0x294c39889310e2a 0xaee39a893b0e6e) (w 0x36040b28b811939 0x27744ab88d11216 0x23bc37089070112 0x14c439887150576)) (q (w 0x6dc6b5865f0cb2 0x1da40b242bb8382 0x289c51488cb01d2 0x22944738d7f06e6) (w 0x90c15d893311c2 0x4641c284b70756 0xec2be81b71ad6 0x41c0dd81710382))) (q (q (w 0x19e4224845b1b6e 0x276c0bc803f02ea 0xdcc401403f8202 0x14c43988931072a) (w 0x20544068801100e 0x36dc22d8679007e 0x197c32c817902d6 0x41c0db89db1ad6)) (q (w 0x11e4223853a807f 0x28a080c36106ca 0x2444d7410780ee 0x90e13482a88233) (w 0x9aa15dc4e317fd 0xf1c4fa8ad30382 0x277443a8395899a 0xb344f381690ffa))))) (q (q (w 0xcdc43988830106 0x3ec07e826a8767 0xece04183b307b7 0xf9603089f313cd) (w 0x270c1d98447965a 0xcdc3dc88710106 0x270c04a84468767 0x27741ca87c0888f)) (q (w 0xf6c4f3816b0f66 0xb343e687bf088e 0xfc12889c3012a 0x107c1d982510f7a) (w 0xe56209803f0862 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,161632974340135),(17,7969894269181756645524),(20,114363102478471),(21,11812397191),(31,11811676219),(40,2268352339660451890939053325606752926706107787283620184089),(44,11812520075),(50,16616688715103144019930474951534026758),(52,85837127803408787347546131),(55,11811479567),(66,123708951314577),(88,16174784685),(91,480499971768771389965455659907018444259357),(92,1053963822531436699),(99,846779544618852486),(109,25942769225122153660684405521167855167062856146970),(112,1085497267870630055),(113,309521584070576447407985778714),(120,120406792102030),(128,72543851184605551442641040),(131,82209907568657337390530567),(132,309514329740854961845161033757),(136,12416393279),(137,102816753819818),(140,132505044328583),(164,9298226494919799046312),(165,11812552859),(168,4868152196621988501971759696142353),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124804368777350),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(220,161630893957126),(223,1835103),(231,11409891470),(232,128655344214185),(233,102266662445202),(239,287236849790292288171676418122),(240,7342632900436203716742),(244,1342104577746755594),(245,1342130966025822218),(250,129205167136941),(255,1053944578930204810),(261,284383374490713567236819640542284531886791210102628386),(262,129205167079578),(267,326708294806572796421215239967862166085661),(289,828761848379785363),(305,1378133375302656018),(306,34458075442046894512341010),(309,80273879416966),(311,16443408564),(317,37782510941179012280967216),(320,126034796609696959604080660),(328,37783211944479808920453149),(348,170161290326087664951897333753144326504473),(349,316941969976580766938626760730),(361,61484137322088339470216040594304098331),(386,1012672734756945604285477224482),(406,1139540462862180509),(412,213859307085882),(429,1427404240209083502869363181046295735891935266),(430,14499591248083033849922),(442,100948516031621766676881415),(445,247614002861602096447494873094),(446,108206203177625085006381159),(458,508960089643147323),(459,8412701699742960402574),(463,9335137988668561154249),(478,10067492891),(479,12175328519691929477130),(482,1139539913509396685),(492,13355938164155175641165),(493,10134601866),(496,114852675792881974466011165),(498,932356733631840395),(499,126941195970631135958482956),(504,9298244509318241452204),(523,900821640501395593),(539,1026944424327389391),(547,13960339595),(548,1080987069898670224),(549,911162559004888583535338512432),(552,2028466291749516060052333485178886),(555,3936251688831021646868733900778557884997058589),(560,2028463815567242959403672777801746),(564,14832787611),(569,11812323371),(576,9335115476167445512380),(581,134706013634740),(600,272373408220917990300324544582),(601,1026944424662892697),(602,132505111232617),(603,15034163352),(605,4192714342501109059612010883309064809450373186),(613,139104060145844),(638,284758551601751309691831050254),(643,1139531116543705242),(650,1139536064882999453),(652,1135028616763613340),(653,13892796563),(656,2454451367623817491130021256298518),(665,309519165923789313520106602544),(670,14630510679),(673,15637995687),(674,106393072833226210968010815),(697,2535600816102142132265419658395682),(698,13577366650333239574576),(699,7627077366491404415415201427030088),(700,59822521210098784988871188381136650310),(702,16108036264),(703,15638003880),(707,4650209049288385189583074884517069763633700946),(725,2535581007851665260734022372622370),(726,309521584107429388863429386265),(727,13429734148749316948012),(728,2515288693821595292415957181939756),(729,13429788193594314162220),(737,1080994218401956012),(738,1135037413930541228),(739,1135039063399170220),(747,2535600816706752643054070257090622),(748,940873120095311663271275798588),(750,8377150211930636942867534420050007),(758,123707943551004),(764,1085481871217631337),(767,517286693199637728055689100903967705489437),(770,1878064824006098994),(781,297140974714950986839901093940),(782,13724936101522781667380),(783,921139219441970303187357958226),(785,1080977166776803345),(786,130307833077937),(816,1945625415150977086),(827,14351864145614343323654),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,14942159955973048975366),(833,15089733908562725388294),(834,15089887040847405711394),(835,299615645461932318731236999185),(836,309521584107447415906389950520),(837,1135020363916157006),(838,12802319643320634392602),(839,3547451),(840,2596457946921700691196017059119164),(842,3481873),(843,3547409),(844,8412728729038447321295),(845,3186967),(847,3547417),(850,3416349),(851,3514653),(852,3547421),(853,14499591230488700059682),(854,14647165183078376472610),(855,14794739135668052885538),(856,215508574527546),(857,3186983),(858,316950432973831394361021521968),(859,247605539200120032794440384522),(861,3219763),(862,3219755),(863,262473513392650549699564290058),(864,3350827),(866,11326751249810657181730),(867,14942313105852063088706),(868,1801471740275482642),(869,837768498281513018),(870,2028448957264014187374941410058258),(871,80273610948675),(873,1053944578527314058),(874,698133817538314330),(875,1085491220020134095),(877,14020088512500852293692),(879,80273610948709),(880,80273610948710),(881,80273610948722),(887,3547457),(888,1080944184179867760),(889,2028448957264014187361744988487686),(890,702641815480746012),(891,1139543212648317130),(892,80273610948728),(893,15052993570294320398402),(894,8855446083207178027152),(895,15839617226),(896,1053922586415644778),(898,1585386923722809424),(899,3023183),(902,316945898985440463591066550286),(903,3514703),(905,11141234737),(906,3383639),(908,2596433184796368979650289248952342),(910,3514711),(912,2842945),(913,3416411),(916,3514715),(918,3121505),(919,114363102462091),(924,316950432973853928304224698428),(925,4612181467718820233278),(928,132505044336774),(929,8080511659036887793722),(930,132506990280872),(931,3449191),(932,3481959),(937,13651153631026661179442),(938,11806425166163170754577),(940,2974043),(943,14610325769466728251436),(944,2271899778577775247328590166507564),(946,34458075464564892649193490),(948,1008926723457204320),(950,3023169),(951,109412615340170),(954,287236849790274271574143680582),(955,113813010628742),(956,299615645461923308781659619353),(960,113811265994897),(962,100949254004974105169363023),(965,316932297389292601654705995802),(966,2341839612780296263458729791526979608196128794),(969,309521584070576449057320304669),(970,76171219020332837100937416),(972,14056995498251604688984),(973,94905288935628472513347613),(977,38689684934738452953923632),(978,3383667),(979,1715941834155081790),(980,1891582219622531134),(981,1909596618132013118),(982,316947410474810426097557692478),(983,20771641892937597693625762141839040574),(986,2535588435188894700813874719178778),(1003,684627416971264024),(1020,1026919683100868776),(1037,837749804301860922),(1039,12885680192),(1041,96718788228421268221132829),(1043,927821796849270862),(1045,14020088508102268911676),(1047,981864992377716826),(1049,1562819446824484926),(1051,38689574245281106435366974),(1052,981868288160776281),(1054,1139516821147680944),(1056,9335137994165515296968),(1058,14056963983500848717912),(1060,2454431560583041301546289728946210),(1062,1445725856512852030),(1064,1135006073687965820),(1169,100949475365906288218857546),(1170,13825351791),(1171,78622665596944),(1172,1612349146718330947),(1173,1612349146718330915),(1174,8412692695292820635790),(1175,113813011112078),(1176,3383655),(1177,123152886472800),(1178,123155503693913),(1179,8707921672962785788108),(1180,1080987066072694873),(1181,3449209),(1182,3088705),(1183,3088753),(1184,2596448045819939104729267943637040),(1185,102816283836459),(1186,316945899096188491374791213085),(1187,13909421545661928276056),(1188,299615645461932319830211756057),(1189,316949224343182218854134317112),(1190,13872496542763753201752),(1191,1860057022230937662),(1192,316949224343240765649289986104),(1193,38689684948265196768067646),(1194,38689684948265196499632190),(1195,37783396492990287110955037),(1196,3383611),(1197,2892091),(1198,1080943082252017745),(1199,990912328437547147),(1200,18112759891526742782501747786997104674),(1201,316947410622438425180156444710),(1202,316949224121852815167011143736),(1203,36574286196931022201487422),(1204,1058466873409683663),(1205,435603470956614993225089381455210618535992),(1206,37783101309060161110409278),(1207,129205166981262),(1208,2515288693821595256373964144181282),(1209,8855419025868775497821),(1210,1927611016641495102),(1211,8855139778499468304443),(1212,12987016787982040104977),(1213,16107036779),(1214,2596457948433448329080305776836656),(1215,13893189830),(1216,38689205292383034577305622),(1217,68457696234292907224294438300803383344),(1218,16443449524),(1219,3123746123930148178093389633806353),(1220,15200693613227263098936),(1221,129758144102539),(1222,8892375604000980631728),(1223,2629947),(1224,8154325639884241059904),(1225,1139543212648366288),(1226,1085497268139466959),(1227,80273610948694),(1228,11806492703664571375664),(1229,3514721),(1230,299610809426589934044477620249),(1231,1058448728715903115),(1232,3481935),(1233,3121473),(1234,309521584070549411514892550173),(1235,707150362641645626),(1236,3383643),(1238,3416379),(1239,1085481323139809415),(1240,3121499),(1241,21269615559050743809766483858041471005),(1242,138553095848031),(1243,1134987379708313724),(1244,864771402066083904),(1245,1008886590141939808),(1246,1139536065151606984),(1247,13651113095330943262770),(1248,14630510671),(1249,13960339658),(1250,123154899664974),(1251,1085491219147604166),(1252,11409768590),(1253,3122240455364105195389349438561857214248787978),(1254,7084252354570109820987),(1255,15369715807),(1256,113810661916807),(1257,8707854100274663620672),(1258,36574286084320138648584248),(1259,16980418780),(1260,3449175),(1262,34760196392146287500681245),(1263,2810191),(1264,1139536064883155144),(1265,2892119),(1266,3416445),(1267,13892796566),(1268,5111763965556690314089785361506460),(1269,13892976810),(1270,98967590600790),(1271,14315123807345938333762),(1272,16980418748),(1273,11409744014),(1274,120960977100942),(1275,240188780772721979184090939440),(1276,120409073827982),(1277,986404330495197326),(1278,8264983612170240573536),(1279,1053947873639292992),(1280,102814740168794),(1281,129205167063206),(1282,10335993995),(1283,12550586507),(1284,132504104698040),(1285,309519165923789313520106438673),(1286,11806479223652350410805),(1287,240188780772721979183889514525),(1288,3383631),(1289,2892111),(1290,29319698108434588064948238),(1291,2842967),(1292,34760011924706101771681818),(1293,12885958781),(1294,8657748033),(1295,12885958769),(1296,16913268865),(1297,16107962497),(1298,15033958529),(1300,257522661258232982507863982102),(1301,94018378743942),(1302,936862535571275915),(1303,120410483581133),(1304,119853613244499),(1305,1134992872366907451),(1306,837755299443515453),(1307,837755300248821821),(1308,102815478431883),(1309,981890277722185792),(1310,1085491219147366566),(1311,108203325476542386792874022),(1312,13825335382),(1313,8634085096041432768608),(1314,113812004274315),(1315,1085497267870630056),(1316,131957099716711),(1317,12953395342),(1318,103366643851434),(1319,106115422920874),(1320,132505715417264),(1321,3481969),(1322,1135030266030686301),(1323,1135039063399211180),(1324,1080987070167130256),(1325,3449203),(1326,8634058125027579117706),(1327,3383659),(1328,309521584070648513799190675530),(1329,2596448044913134032524009166798896),(1330,2535600816102068336287974356025400),(1331,102816753819802),(1332,936862532081139847),(1333,76171219020309195453202601),(1334,8634062630277010899082),(1335,12416401550),(1336,103366643630227),(1337,1085492869623087313),(1338,58034010695105609688670267),(1339,37783211921949166332772408),(1340,98416089751690),(1341,1135037413930401964),(1342,129207784546474),(1343,113643749955256794804297784),(1344,3416435),(1345,1697920838911410258),(1346,316949224343263289145656016946),(1347,14698537099),(1348,14631419999),(1349,932356184748441735),(1350,8356979211188603014423044617273392),(1351,76171218835662161023672476),(1352,3121521),(1353,120960977617083),(1354,1085492868750647503),(1355,11409670279),(1356,10335928343),(1357,227),(1358,284757342233196325944452268046),(1359,114852675792886373586575389),(1360,129207784136843),(1361,61484137663793039905343291003197284450),(1362,15771943051),(1363,1058466322848465038),(1364,72846488503903778604712080),(1365,129207784038539),(1366,8855301946026721869968),(1367,255044967790932805512935759894),(1368,1139543212648317098),(1369,139102985822317),(1370,9529810983),(1371,109413219287175),(1372,129205167063182),(1373,911162558709727164257830043665),(1374,1139544862318485724),(1375,1085497267870892232),(1376,12765709902292852490266),(1377,9335079442422691348680),(1378,990912328639144083),(1379,3481963),(1380,139104060407989),(1381,2535600816706051581207576631017498),(1382,12684992654),(1383,139102986281102),(1384,11141300363),(1385,1053944578527420558),(1386,66196326490269457293885578),(1387,3416427),(1388,1085497816351326350),(1389,15680227917992938782762),(1390,16443400338),(1391,106115489988777),(1392,7084401006900703273116),(1393,1085497267669557424),(1394,13688060629973029552184),(1395,864792845361717400),(1396,15369617503),(1397,927821796849270879),(1398,139104060383445),(1399,113643749955257344492765209),(1400,990912329109119178),(1401,113259362115600),(1402,131955220676703),(1403,299615645461932319828600889361),(1404,981870486445580315),(1405,14630568031),(1406,119856968753176),(1407,131956025983071),(1408,3023201),(1409,2810221966267267623222123037917913611664670876),(1410,1139544861244612796),(1411,120410617782426),(1412,309521584070634995852476137528),(1413,38689684948265196768133182),(1414,316945898985499019732876509210),(1415,284757342233196325944452268058),(1416,37782990583552574948458558),(1417,2028466290842674116885172300431366),(1418,8634067138824709456076),(1419,11806479192865823457309),(1420,120409141239986),(1421,13873055053439984148568),(1422,13356005721448725102666),(1423,316945899096161463729109155910),(1424,132505110650929),(1425,7626978365443625745080110658600985),(1426,76171219020335037466517712),(1427,2231330005192241800838497230733354),(1428,134702725243050),(1429,8634058125577939419334),(1430,114363102093451),(1431,316941969976585272188461531210),(1432,38689205310399632647012378),(1433,287236849347507371761057022026),(1434,113643749955250747490181145),(1435,316947713149072761414828572734),(1436,1139539913509298381),(1437,102266662445211),(1438,106390195037559124554121241),(1439,66797874395640423181385790),(1440,1873567821113049150),(1441,316950433047640904598794256413),(1442,9298244509318241714380),(1443,316950433269060387975448985662),(1444,316950433269051374728880291928),(1445,113809789468811),(1446,114859759342597481028894773),(1447,316945898985363894700081561626),(1448,111228886720091576758796392),(1449,9335151511563212128460),(1450,1085491219147604103),(1451,114363102478536),(1452,29319808793404828972982298),(1453,108203325476542386793103430),(1454,29319845722928921511976982),(1455,309520072839573508968824930384),(1456,129206576603341),(1457,103366643826845),(1458,1252084810592174086),(1459,36574286156395327020269648),(1460,264948488252807814149484716046),(1461,8080583734224185606283),(1462,316949223900419812743795146808),(1463,106115422896285),(1464,316950432973840415854866948125),(1465,36574286084320138648584217),(1466,15234949258),(1467,316950432973831394361155747888),(1468,8264979100320718872634),(1469,316945898985377406598475284509),(1470,282280554205720108030715330578),(1471,981886983818403975),(1473,120960977158227),(1474,100949106390483070995275783),(1475,227808473316528056540720521230),(1476,14056842373115293614106),(1477,21270183513565901537836806884918157372),(1478,2170475350252355925755882562535503),(1479,132505111232621),(1480,316950433268988321034756644893),(1481,70730204164734479723225288),(1482,1085482423054557318),(1483,9298240006267967611082),(1484,76171182131347190535807180),(1485,96768433021074),(1486,309521584070549424159477661725),(1487,1544798451580813394),(1488,16175112368),(1489,76473450479738995181469900),(1490,2332749483873530079161968570851407),(1491,111829918476953286232129607),(1492,120960977551547),(1493,4612181466067807723568),(1494,2596428236965589632700717736591408),(1495,1139543212648267957),(1496,139104060408020),(1497,103366642786331),(1498,1062978719844114637),(1499,11806713414681264357435),(1500,13466573562360965169186),(1501,139104060408025),(1502,114852565094406983399596124),(1503,132506990485703),(1504,132506990485680),(1505,7627107077052457967525339046019156),(1506,100949364644907249755070534),(1508,1067481768373346442),(1509,120960977551517),(1510,316946806270182060711270277182),(1511,1085496717980950733),(1512,55501962291568291390370549320192196678),(1513,1585329197751664719),(1514,316950433269001833483577524284),(1515,1139516821147566234),(1516,842270998061596815),(1517,1139543212648243401),(1518,1085497267132694729),(1519,846779545692643467),(1520,15200693613227263066160),(1521,120960977633482),(1522,103367400792108542938767439),(1523,1067474072664441037),(1524,1139531666702368973),(1525,139104395952333),(1526,70730278001249820706291850),(1527,8634067138824843673804),(1528,9335137998014477091017),(1529,1135020364117237831),(1530,1085496717980852429),(1531,96718788498638895332155448),(1532,1441220604597854256),(1533,1585329197751697487),(1534,309514329630174497402903814192),(1536,132506721845329),(1537,136128400889713847613745612530153840263174),(1538,1139543212648366256),(1539,139104597016685),(1540,8412701700842472407194),(1541,4611978784841981575194),(1542,1139544862318100653),(1543,9298240006267967594703),(1544,119310971953354),(1545,1139544860908953803),(1546,1139544861915447469),(1547,123616354697173141394046993),(1548,1103511116020621519),(1549,106390195001530327535157265),(1550,279807698323468965197577060369),(1551,936862535503929483),(1552,124825391327876395779637327),(1553,316944992623198221735843004478),(1554,123616834470152191827386402),(1555,1139516821147631786),(1556,1058460275534053515),(1557,9298244509318241714379),(1558,15237587124467178127422),(1559,9335137998015148269772),(1560,106390195037559124554080336),(1561,990912328840200339),(1562,8634058125023820988550),(1563,284755831186615783449415794710),(1564,1067478470241165512),(1565,1012671525831125987456742391842),(1566,1080994218402029740),(1567,63171096936796535657267262),(1568,2596428236965589709277856065257489),(1569,12618090910408166268950),(1570,12618090910408166268998),(1571,309521584070535900716010537016),(1572,27808651550416138681237526),(1573,11806492703664504217625),(1574,1139534415481241717),(1575,264950301641537240492568870991),(1576,2974031),(1577,15975159623998677270554),(1578,14228807859),(1579,9335137992516986142927),(1580,37782916796574629567627293),(1581,96767426314379),(1582,309521584070553927758970847288),(1583,104575551798932480008347677),(1584,129758144315531),(1585,103366643630219),(1586,29319808829428677921341469),(1587,2920964119668687952105982143225870),(1588,851283146058317978),(1589,102816485294234),(1590,8892398110452433166478),(1591,1139540463198052540),(1592,13651153631026661310546),(1593,38689205305894383349112858),(1594,1139540462862295197),(1595,11812552849),(1596,132502560841870),(1597,129205234262170),(1598,132502762373262),(1599,113813011087499),(1600,1139544860908757171),(1601,120960977551507),(1602,8633913992795328397450),(1603,132502292406414),(1604,129205234262173),(1605,15532735037343984844888),(1606,13960339654),(1607,27506309415048039130251290),(1608,8670987648019868377226),(1609,16175169709),(1610,299615645461891774238419107865),(1611,139102986313901),(1612,103366643761299),(1613,16443400372),(1614,9335079442422691332250),(1615,1053962173465280650),(1616,8265082710607321956496),(1617,9298023808193931870364),(1618,9298023808193931911324),(1619,842266600015085719),(1620,842266599142645902),(1621,13624459403),(1622,8892339547161784156304),(1623,11806492703664504176669),(1624,13208765033581938229286),(1625,15680227917442578989098),(1626,13651113095330943262802),(1628,13356357000570392559658),(1629,76171182131347188388020378),(1630,113643749973274493660758072),(1631,1080926589241925649),(1632,826977195650700046106884694086),(1633,1878064273109434418),(1634,120410684416142),(1635,10134569046),(1636,84671925928022),(1637,626471413208890021335142990008),(1638,14832787602),(1639,9298244509316563935374),(1640,109412029921716233327927338),(1641,1053963823470960778),(1642,15637995654),(1643,114852675792886373922201660),(1644,14564253830),(1645,62267059155462897364172935),(1646,111225898279992691517685777),(1647,539799890179948769775022768190),(1648,106390195055573523063570461),(1649,132506923581613),(1650,623989789920938291659305222299),(1651,11806353092076257116216),(1652,97314429992976),(1653,810742502202163314),(1654,1026926829993599111),(1655,8412584591307698479250),(1656,1026919682899542184),(1657,9799065616),(1658,12550799499),(1659,299616249703458678613350015002),(1660,316947410253454002462005059610),(1661,37783211921949166332739613),(1662,102815814008966),(1663,103366643761291),(1664,103366643810474),(1665,103366643810477),(1666,864790096045736000),(1667,7084391996402309595200),(1668,105562915332160),(1669,19109822912278910582534009236425588762),(1670,842264949606695046),(1671,4746593925704502560102323145138234),(1672,12147900559),(1673,932339140640465030),(1674,2596457950851484377201857268244509),(1675,837764649587949706),(1677,36574286124867380446748728),(1678,864757655418904640),(1679,864793943195304000),(1680,986399381082292371),(1681,105558418448448),(1682,12416532649),(1683,842271547750310030),(1684,106394327491063442544721983),(1685,101716235460750),(1686,15237506058024618049574),(1687,10335993991),(1688,103366643884202),(1689,16980517037),(1690,139103993348269),(1691,102815948292238),(1692,1135026963334570077),(1693,1008891537675518010),(1694,38690238350585758518755354),(1695,487341176300930367918697578751252725686342),(1696,120409141239978),(1697,927820696129380433),(1698,1134986279055695888),(1699,981853446364635226),(1700,9335151511563211866284),(1702,1058448726903865479),(1703,113809252499590),(1704,11409866887),(1705,76473413581726355199271084),(1706,76171219011303095710089382),(1707,16175161517),(1708,8892389114796775374995),(1709,316945899465109856002182201358),(1710,8892357587952868196564),(1711,1139544862318485692),(1712,104576031423286146071388186),(1713,990912328639144093),(1714,1058466322915647630),(1715,70730314890235468211355782),(1716,837753099548024890),(1717,5973205051),(1718,856689267271199337875698573341),(1719,1080978823225868431),(1720,5608467799828595417175),(1721,1085471425857691816),(1722,13288669319),(1723,123155503849561),(1724,123155503587415),(1725,132506923147406),(1726,1080981022584717456),(1727,554640664205634258275213500475),(1728,120407731691654),(1729,15033630809),(1730,927825092632322126),(1731,1008889887065841751),(1732,139101174431917),(1733,105559626555456),(1734,15637749902),(1735,8634058125027780444298),(1736,102815545639059),(1737,279805582297415733729370300438),(1738,9335156008563756302517),(1739,37783211944483109133058077),(1740,1080994218401956011),(1741,1139534415481356435),(1742,284755528844466903999616098330),(1743,10334953487),(1745,120410617364573),(1746,316947410253449497213042909213),(1747,108203104102101054196080678),(1748,8670996655768945770638),(1749,515045623493168444301780860954),(1750,138546787524713),(1751,139101174407344),(1752,9335079428126758240424),(1753,9298086833846011830353),(1754,7600761199081552486428),(1756,1067481767030948006),(1757,106115490029744),(1758,130305752514731),(1760,8412584595705543622824),(1762,8043428987816261165072),(1766,96768231587979)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441721,get4 s2441721 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441721 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6dc51485691109 0x8c4074887310fa 0x2cb41b6806113ce 0x108c4388c8d1386) (w 0x35ac43b81770f72 0x2241ca8413066e 0x1f0c21188a48767 0xecc128817908b7)) (q (w 0xe54209803f088e 0x150615e82a88767 0x2b4a30ac459191d 0x232c1e387690382) (w 0xeb44f381170c2a 0x32344e183db06da 0x239c6bf88b908b6 0xb34128817911c2))) (q (q (w 0xe54209803f1ad6 0x74c15446178766 0x9640d581d70cf3 0x70407e8d1702ee) (w 0x21d2361cd091372 0xeb408b81370c2a 0x32344e189e706da 0x5dc3dc842310e2)) (q (w 0x220c43986c301f6 0xb341d9861710ee 0x175401f83371ad6 0x29a21cac3950826) (w 0xe6429d43b38126 0x1b4617e86da8c2f 0x1134490c3c7125d 0xfbc28b86251357)))) (q (q (q (w 0x2964224864f0c9a 0x145e645876a87df 0x239c47585eb0c16 0x197432c893311d2) (w 0xe5401f82331ad6 0x241c4ab880c93b7 0x303c46c4a278ad2 0x205448889dd1453)) (q (w 0x168c513891b118e 0x294c2f585e91b5a 0xfbc4ed85310e6e 0x197432c8449012a) (w 0xfc1198d6b0cbe 0x29a654d83950baa 0xbf42d586110521 0x246c40a856d0ad6))) (q (q (w 0x289c425889d1212 0x17a42d0864d1b5a 0x14c439b8a530bd6 0x35ac32f865d0cb2) (w 0x15ae1ca803f0466 0x270c1e385dd1195 0x22941b98d3e8adb 0x24ec66586310ada)) (q (w 0x136c1f987151262 0x193c32687670ed6 0x239c45c89db0bd6 0x15ac49988e911c2) (w 0x197432c834d14d2 0x17541198d6b0cbe 0x15ae01f8251072a 0x15b62cc8a7d0b8d))))) (q (q (q (q (w 0x171e0b582710ad5 0x177648385691235 0x21da2e3c1790b8d 0x1dc44cd81770a62) (w 0x221412c85690bd6 0x6ac0d785c710fa 0x35ac32f865d0cb2 0x175401f8233066e)) (q (w 0x35b44c845c7872a 0xcbc327461189b6 0x221c3fe8611192e 0x253443b860b02da) (w 0x26a44cd893b0a62 0x17ac3b387710ed6 0x220c44288730ad2 0x197c32e865910fa))) (q (q (w 0x8cc19b8d6b059a 0x9aa3b8c395007e 0x33b400789db8022 0x2bda534c2450496) (w 0x1f1447f8b818562 0x2f1e47788df0fd2 0x1b8437c8b810fad 0x445348cf31376)) (q (w 0x15ac5e38ced001e 0x92c0bc816b02e2 0x197c3b88251048a 0x22122b5c5c7007e) (w 0x197432c887d1282 0xfc11983371ad6 0x19644a045c7872a 0xfc1198d6b0cba)))) (q (q (q (w 0x145c2f54771872a 0x8cc6b5865d0cb2 0x1b8228bc395007e 0x914676800f0022) (w 0x3f415449418496 0x11241d54bc78382 0x112654389e1070a 0x4dc154822502c9)) (q (w 0xec22486e101f6 0x242c4688651178e 0x12dc51389dd0b42 0x5e40b888e1183a) (w 0xa24149816b101a 0x241c45f85171282 0x197c32e87710f8e 0x9442ab82331ad6))) (q (q (w 0x18242e3824b0afa 0x11262ea803f0ad6 0x59447489dd0da9 0xaa440a822502f2) (w 0x3ec008828902d6 0x9142ab8009001a 0x231c48d803f0496 0x33b41448bc6896f)) (q (w 0x261c45945178aae 0x277446c8a870276 0x5ac40a817911d2 0x231c25b85170df2) (w 0x11243e789091236 0x15ac30485c704a2 0x11261ca803f1ad6 0x1f6c361894910ed)))))) (q (q (q (q (q (w 0x197c1a7887d110a 0x175401f8337059a 0x2b4408882ab072a 0xa7e224829d053e) (w 0x35ac32e865914c5 0xe561ca803f0466 0x23bc43e82bd1281 0xaac2b48394896f)) (q (w 0xcdc01f8449096e 0x91415e8010872b 0xa7c1ca88ff110a 0xfc19b844903ae) (w 0x3c00886f8853f 0x1dda1cac8ff0016 0x12de00384498796 0x26022b5c3b5098d))) (q (q (w 0x5e447345c786da 0x231430588c88d87 0x25061da85908ee3 0x5b443b8421155d) (w 0x35ac2ce85b700e2 0x9543dc824910fa 0x21cc01f829f1102 0xf6c1214071866e)) (q (w 0x90e11081fb04d6 0x3a41ed807100c5 0x924682824302ca 0x1d04438803f049e) (w 0x1c619b829f1102 0x14dc2d38aa3110d 0x29d435c88770d56 0x104c1ba81650372)))) (q (q (q (w 0x16841da85f110ea 0x8c40f1858d0b22 0x157c0db81c70ace 0x1d245638a810aca) (w 0x124438d87171342 0x20746b5865f0cba 0x9c412a87b910f2 0x220412782491a0a)) (q (w 0x21cc1b9803f053e 0x2a6419b887d0a7e 0x21c4441807110fe 0xcdc14f88810e82) (w 0x1844f9407194de 0x1c40b2824387b6 0x21d45ac87fc80e3 0x9ac43b81370246))) (q (q (w 0xeb402f84130876 0xa7c440897f191a 0xdd60388117066e 0xcdc14f8b951101) (w 0x196415d437586ea 0x1e3443942bb8cbe 0x30409188750ffa 0x2cb41358137019a)) (q (w 0x924682887106ea 0xfc14f8881049e 0xdd60388117066e 0x21fc3c6cbaf110d) (w 0x28641da84db09da 0x9246828d6b0c2a 0xfc14f8881049e 0xdcc4418981866e))))) (q (q (q (q (w 0x261e43988750ffa 0x21f413581370246 0xdd40388117066e 0x26061b98980944f) (w 0x289c09d8125130d 0x1c408b833710fa 0x26043fe407186ea 0x45c09b812310ea)) (q (w 0x18443274375866e 0x1ff431a860b110e 0x1c540b687230f0e 0x285424688770e2e) (w 0x220c1ba80d1089e 0xa3c1468373110a 0xaa443982ab0516 0x89407d826910e2))) (q (q (w 0x1c40398d09012a 0x21f46b5865f0cb2 0x92468282550f72 0xfc14f8881049e) (w 0x14ec43b4071866e 0x165c44385ef12ae 0x11a42678abd08ee 0xa7c4408add08ce)) (q (w 0xa3619b8883007e 0xdd61c080411ae9 0x2efc6ae83a71ae9 0x11a61b084d10b26) (w 0x1684154825b0f69 0x133434485970556 0x5cc1ba846909b6 0x255c17e860b10ee)))) (q (q (q (w 0x954127887b1ad6 0x78c01f829f1102 0xa3408b88830462 0xcdc44287fd0286) (w 0x1b4c54d80fd02ca 0x23c16680070382 0x165a146c0710012 0x221c5d785b5099a)) (q (w 0x9246828143051a 0xfc14f8881049e 0xb343698009066e 0x1c0e081651536) (w 0xa3603880fd011e 0x21dc67b84e1110d 0x5540b68875175e 0x165a1bac1170252))) (q (q (w 0xf1c5ab84698bde 0xdd40a1828d0232 0x594441888510e6 0x70407e86d31536) (w 0x1c40038009011e 0x2204124824f1a0a 0xa7c01f8337059a 0xf1c1f7802880e3)) (q (w 0x145c1a686d3181e 0x5e43788a9b0382 0xaf4128813b026e 0x94c47b809514d2) (w 0x245c67b88c2851b 0x5e447284e3122a 0x1c401f829f04a6 0xb34408828d11aa))))))) (q (q (q (q (q (q (w 0x1c401f829f04a6 0xa36038816b022e 0xf2446a811f0575 0x1ddc4728811075a) (w 0x3f41ed817902d6 0x35ac04a828d02ca 0xfc0388253053e 0x5440bc88e4851b)) (q (w 0x241412887cb02ca 0x1c4129828d115e 0x2240a8c29f007e 0x441348540866f) (w 0x89437880fb06eb 0x91419b8151011e 0x1c412988f70496 0x1bc20a8c29f007e))) (q (q (w 0x23c112816306ea 0x94c47b824b048a 0xdcc2718a18866f 0x2354408891511ca) (w 0x4dc09181791186 0x22bc4828d6b0de2 0x94c0a88117051a 0xdd6038803f053e)) (q (w 0x68403580350149 0xb6c38182fb077e 0x1a5c34786830d02 0x2c7c39e807501d6) (w 0x277450a87ef155e 0x108440883731a52 0x24540b588c302e2 0x96c0f1858111ca)))) (q (q (q (w 0x2f1c11886d302f2 0xaf41ba80150382 0x196419b8a6904e2 0x8cc6b582cd0cba) (w 0x226442182510f96 0x22bc48288f511ee 0xfc0388253051a 0xd60a88117053e)) (q (w 0x5e44728421042d 0xa3445782510f96 0x2044044805d0462 0x94c0a88035024a) (w 0xd614f803f00e2 0x346a01fc1f91a01 0x251c31b4071895e 0x5461f48794814b))) (q (q (w 0x85e1178543081d 0x38e37180e3136d 0xa36188830f19e1 0x165a14fc1bb0551) (w 0x2b7a16dc5f5080a 0x116430042fb84ae 0x17042458c0c866f 0x12bc27b8d1a86eb)) (q (w 0xdee255837a877f 0x240215cc4ab0571 0xfbe47f88fb0c16 0x1be44db860b19d5) (w 0xfbc005800f0022 0x12ae0fc859887df 0x2c00780110339 0x99c3fc419d8aa2))))) (q (q (q (q (w 0x150600881968a2f 0x18463e684231161 0x1a0648c860b1229 0x1a2640a84ed11b1) (w 0x1ed640984ed11ad 0xc3c527822106a1 0x251e10286b691eb 0x1042357c6af0db9)) (q (w 0x18ca36ec093156e 0x348417449578ad2 0x35c0324981827e 0x1960a7814d01a6) (w 0x306a4c3c13309ad 0x15d24eec65f0cb2 0x145a513c82b1522 0x298e17682eb0636))) (q (q (w 0x29a618b826705c9 0x14b2537c07f0461 0x2c042ba4a7588ae 0x2a6661286fa9523) (w 0x2a12557c1af1aa5 0x196459e4a858cb2 0x12e429d4ab78cbe 0x132c61e826e95a3)) (q (w 0x10c44a54adf9a92 0x2c0632f8659095e 0x1b6a59ec12f14d1 0x116432f84ed1712) (w 0x2b7c10e84ca96b3 0x2e5622c8b8c9713 0x368a0a4c14907e1 0x1e9c36d43f1889e)))) (q (q (q (w 0x1cb436d47a78cc6 0x10ec2fb4bff8a5a 0x306e09f8b9a981b 0xba261ec49f1615) (w 0x9045bb4c8b8632 0x1ec43ed85a3060e 0x333c0bb81790fde 0x136c1e387ed012a)) (q (w 0x14143e9865f0cae 0x14043f484ff06d6 0x270c0df85030fea 0x2dde0df853715fa) (w 0x268e1a289a30db5 0x2ddc3ef85270fc1 0x3ec07e87d696ef 0x85e04a8216996f))) (q (q (w 0x1fa400780110fad 0x1c023f4c7e90016 0x23cc008800f0016 0x33b60f68c989997) (w 0x33de008800b0331 0x21625cac53f1729 0x21a4431885b09fa 0xed446544fd90ca)) (q (w 0x173c5d24d09914a 0x19b42578b0a974b 0x6fc42e87d91a33 0x239c68c87f09a43) (w 0x138c4174d19837e 0x26ea694c6f51376 0x34fe00780110016 0x8b26a5c66d12a9)))))) (q (q (q (q (q (w 0x354e003802703fe 0x163a660c5d11981 0x237c69f4d6b95ae 0x4400586e09a7f) (w 0x33aa6b6c8ef001e 0xd45a74ceb8022 0x71413e81a0969f 0xed4481427d8a9e)) (q (w 0x35fe1ff83fd06e6 0x3686339866f122d 0x31e26dbc173037d 0x174c1ff4dbf8106) (w 0x6bc5734dc386e6 0x1a3634684c495cf 0x231a0dec1bd045d 0x21ca6e3c6450cc6))) (q (q (w 0x1e843778bf902f2 0x5b440182fd1b8e 0x136c1198bbf0b42 0xe6c2fb83991aba) (w 0x22f453989c706d6 0x1b1c213852e938f 0xabc3cf81a11336 0x12b42548a770c86)) (q (w 0x372610786409b8f 0x339a6e5c4ef0d8d 0xc041824ce7856e 0x179c2128960860b) (w 0x12b436349618bd6 0x78c2c74dcf8952 0x187461287829ba3 0x18dc31984a904fe)))) (q (q (q (w 0x16946e7427f8686 0x1eac52985e51a96 0x13cc27786fa8c3b 0x374e1e6859e9b9f) (w 0x18c26e5c4f31b95 0x37564b084a90c1a 0x11826ebc12b05d1 0x98a230c4bf08de)) (q (w 0xad42d544bf8d8a 0x32e60f18cb88d8b 0x15a45ad801d0ac1 0x16c61f185b0803b) (w 0x16326ecc1fb0459 0x17244be4ddb958e 0x37763418dce92fb 0x1b4a6efc4f71005))) (q (q (w 0x7041174de18126 0x32e426b4de38126 0xf242064cb985da 0x379e09a89969bcb) (w 0x1d7a6f4c3c716a9 0x314c33046ad8d5a 0x93c12489ec8ebf 0x2afc5df840e98a7)) (q (w 0x2d5c1b089c69bd7 0x136c36b49c78876 0x1dc46238a77092a 0x2be26f6c8c50c72) (w 0x45c4f34def82da 0x90466e4df181d2 0x37d60bb87be9be7 0x200c27b842112a5))))) (q (q (q (q (w 0x19142c484c49bef 0x28be2198a2e8b13 0x22e421884f712a5 0x28226fcc665037e) (w 0x253a141c2850506 0x2f044f04dfb806a 0x37fe2e588be9bfb 0x19fa700c4e318bd)) (q (w 0x173c45f4e038d66 0x381e0b681be9c0b 0x22fa63bc1e318ed 0x1bf42064c2d985a) (w 0x30140e846fd925e 0x19ac4ab41d183ba 0xd427189529c13 0x38362da85f49c17))) (q (q (w 0x383e17a816d1005 0x216417b803514ed 0x231c6c18c4694ef 0x377e0b38dde9c23) (w 0x1dc470888b914ee 0x232417b8035118a 0x371a53bc8c710b2 0x268c3df8d97046a)) (q (w 0x59c4018ddf02de 0xd441488bb1116 0xbdc45c8675037e 0x1f84462877110b2) (w 0x231c53b82b7056a 0x9542fa49a39192 0x84c10e859c94ef 0xb5405e87649b8f)))) (q (q (q (w 0x32823b2c03505b2 0x268c4394ddf812a 0x27b405883749347 0x1932058c2bf058a) (w 0x93c0e84e118516 0x7c4070822a83a3 0xa3c7084e138492 0x16d470989ed1c23)) (q (w 0x30fc5914e13917a 0x1b9446387e11b06 0x22e433a894f0f0e 0x14fc3034c3f837e) (w 0x321602c8c849c2b 0x173c61f4e178376 0x384c46080b1117e 0x2c642c803503a2))) (q (q (w 0x50a600c2331801 0x5946ac8155099a 0x8841118baf0552 0x331c45e824f18a6) (w 0x20c6ef4d5983f6 0x30145238bc11b1a 0x2ac42cb8d591c1a 0x377e54d88bd0b6a)) (q (w 0x18bc45083f712a9 0xeb44b185610e82 0x36e42c581b70382 0x2d0456b853f0b42) (w 0x23042e787a90e8e 0x384e42c8035117e 0x2f040d5832f0901 0x8cc7098a470bea)))))))) (q (q (q (q (q (q (q (w 0x200c17a8b7b0686 0x253c61f86e502ce 0x34cc6ef88c10b9e 0x231c05888c5117e) (w 0x6fc42c8035117a 0x268c43988b90cea 0x9fc1a340b19186 0x9fe33a86e50f0e)) (q (w 0x7261fc0f3132d 0x8f411b82f11c06 0x1d1c1a383430a7e 0x253c3d486e504fe) (w 0x20a445d88bf0ad2 0x21644638675006a 0xad44b8427f8b92 0xbc41a3844b084a))) (q (q (w 0x1b943b3898305e6 0x19d401a894f0f46 0x160442c88291176 0x1f846c18b349bbf) (w 0x9043c387bf02de 0x172c2b48ddf129e 0x6fc42c8035117e 0x231c31c88b90cea)) (q (w 0x10ac6ea88c4966b 0x222c11987a31306 0x1e1c3b388291176 0x19d42e48035129e) (w 0x12a430489669bab 0x10ac2d089610c9a 0x1e8c4c1844b05de 0x19d44a787670ad2)))) (q (q (q (w 0x21c239876492c3 0x107c00e88a10a7e 0x1aac3df861d0d72 0x8dc120833f0342) (w 0x15a441488bb1116 0x198434782af056a 0x6fc2e487a90e8e 0x22e433a8859006a)) (q (w 0xad41578dd512c2 0x222c45f827f0ad2 0x6fc01a88291176 0x216446386391172) (w 0x21cc59a88c10b92 0x16ca00ec0b11346 0x2b5c2c840b19772 0x1f8213fc53f1682))) (q (q (w 0x37b415b847382fe 0x216417b801d006a 0x59c3f045b390e6 0x1b941a182b70c3b) (w 0x19a401a85cb129e 0x2586439885905ee 0x22dc57c84ed1595 0x23144e383ad078e)) (q (w 0x10ec2d98b611006 0x21cc42c82f7003a 0xf8c10786ac8b67 0x23143b887a70c82) (w 0x1e5c5068343056a 0x29045d5894f0dca 0x20a445d85d50b66 0x232417b8669006a))))) (q (q (q (q (w 0x16ce2c0887310b2 0x1efc15b81890fc1 0x200c12086e5162e 0x172c4b08bab129e) (w 0x7401a85b31186 0x21cc42c88c90cd2 0x5cc3f045b3917e 0x260e1a182b712c3)) (q (w 0x23042e7894f0dca 0x7401a88bf0b66 0x216446482f70cd2 0x17ca2d9c8c710e6) (w 0x88c1548a4703ba 0x45c12d8165044e 0x7ec60582d5198e 0xd445e859903c6))) (q (q (w 0x2a6c439885905ee 0x1ab415786329347 0x291c2f981c30ace 0xf8c4d18233041e) (w 0x24ec36d86410b42 0x1b9c374895913ca 0x20a445e88bb0dca 0x21cc42c82f70cd2)) (q (w 0x17544628581118e 0x19a400e80351306 0x231c439885905ee 0x18cc15c896087c7) (w 0x279449d8641129a 0x22ec44586e70dd2 0x37d215cc5691052 0xae45fc89618482)))) (q (q (q (w 0x743b883e31186 0x216446482f70cd2 0xae645f88c710e6 0x11842af838b0c61) (w 0x97c1ec85a71092 0x1b6c320846f017e 0x279449d8cb5137e 0x1ba44988a5f0f4a)) (q (w 0x14fc32d86e50dce 0x222c46287711306 0x7401a88291176 0x216446482f70cd2) (w 0x22fc2d988c710e6 0x216205fc2b91182 0x10ec6f542b99bde 0xadc239880287c7))) (q (q (w 0xd44cc834705ea 0x16d457144618cde 0x22fc2e58a411186 0x165c7088d5888df) (w 0x230c2da8ab118a6 0x22fc54d85cb08de 0x10ec22083d088e7 0x16d42fa85971316)) (q (w 0x260e4b088c28b67 0x1b9423082330b66 0x7401a8473129e 0x216446388730cde) (w 0x314a239c0bf1536 0x172c23788c3175e 0x5b4197446f917e 0x16d46998baf0ca2)))))) (q (q (q (q (q (w 0x1b9423089830b67 0x11cc281846f129e 0x21cc337801d006a 0x118642c80bf118e) (w 0x230442c80351859 0x11ce30e880288df 0xd41a38b7b056e 0xddc4b1461d8cde)) (q (w 0x19dc04a81b71142 0x98433f822d0456 0xabc0f181e703ca 0xd0c16c82d7056a) (w 0x26b430e82331c1e 0x22ec44585cf1682 0x79e33780351052 0xae423786e5117e))) (q (q (w 0x231c439866f003a 0x11844608859118a 0x2a8c08b81e684c3 0x1b945a08ad71502) (w 0x22fc61685cf0a7e 0x118446082610a06 0x7442c8035118a 0x21cc463866f017e)) (q (w 0x9862bd836a83cf 0x16ca1f1c09507c5 0x22f41f18a890a06 0xf8c5444461803a) (w 0x11ec58a43e3917a 0x192c5f58bb10dae 0x11841f185031776 0x2ad42b043e3803a)))) (q (q (q (w 0x1b944ac893105b2 0x18cc2fe80350686 0x1ba44ac893b05ae 0x383c15b83430dca) (w 0x5cc15c80950fc2 0x21cc42c80351512 0x231432d8657003a 0xf8c46188bf0ad2)) (q (w 0xae646380bf03ce 0x2b3c04184051af9 0x13542688153065e 0x2ec429d829308f6) (w 0x140c5dd86510c96 0x2fc00e83e30572 0x111c1ea429383ce 0x16d42df843b1386))) (q (q (w 0x1d543b6844a8573 0x37d432d86570482 0x168445f82b91186 0x1f8415b8a890526) (w 0x7405f81e702e6 0x2c8a15cc8c710e6 0x1d743ab86ef1276 0x12cc1d687e10b16)) (q (w 0x10ec36b84951822 0x34440b243e3917a 0xcbc0e082a71b02 0x14ec2f7816d1b72) (w 0x118c23d8477160a 0x14fc1f18b1517de 0x16d42df85c11182 0x196c4398859006a))))) (q (q (q (q (w 0x140c14985a1118e 0x79c45f88c5003a 0x11ca05fc0bf0572 0xd1c1a282b705ea) (w 0x258422587730dde 0xd445f80bf1186 0x195c00e887310b2 0x168446381e70cb6)) (q (w 0x182c40b401d8526 0x292448140bf9026 0x174445841e792f6 0x337c4434293921e) (w 0xf8e65282ea8573 0x2f7a010c0210229 0x1084459446183ee 0x11be296852f093e))) (q (q (w 0xba417682150669 0xdcc4b1891088e7 0xd4c1ab84928b67 0x1be119806e8c3b) (w 0xc3233bc23b068d 0x2340e7430d8d5e 0x1db627086428d5f 0x8c24b0c1f914dd)) (q (w 0x127c3e749838126 0x30c2237c46f0a5a 0x30c24c5c8151b6a 0x262c27b891f1b66) (w 0x107c3e549a388de 0x245a311c6230f7a 0x14bc2968431093e 0x13dc22b89dc938f)))) (q (q (q (w 0x291e25087da93bb 0x1384537c4211145 0x1c62551c52d0a62 0x91c1164acb89c2) (w 0x6ec1174acf83da 0x33da59ac24d15f3 0xc6469f4bb9801e 0x34b43984bdf863a)) (q (w 0x30c647d8cea985b 0x11be23784e31315 0x2f222bdc57b0bed 0x2f26030898b8b26) (w 0x2422629c3cd0b39 0x23522d9c91b0b66 0x1f0265ac91909c2 0x1bea66fc7d109c2))) (q (q (w 0x1e9a675c4f509e2 0x152c3184cf7860e 0x30ec1a14d118a9e 0xf5c2624c3b99d6) (w 0x137c5a089530e46 0x3c28b8c8a99d7 0x356627b88129a5b 0x375a6eac4db175d)) (q (w 0x1a840904dd784da 0x116458841218cfa 0x2c461b985648d43 0x3c00580110de9) (w 0x2c00886f09bbf 0x19d45bd4deb801e 0x244c27088d296f7 0x1824177864c9bdb))))))) (q (q (q (q (q (q (w 0x37d622986f29bdf 0x1ff25e1c56f1785 0x84c5dc4e0389c6 0x22ca707c1d90427) (w 0x95c3fc45b38b66 0x95e18a89f115be 0x23221bac32706e9 0x21aa6fbc7bf1bee)) (q (w 0x255e431886712ae 0x20aa709c93319b9 0x2c4174e198f2e 0x37aa70dc011001e) (w 0xdcc4824deb91ee 0x386e4678e1a9c3b 0x1ec270fc4af10d5 0x361421087cf095e))) (q (q (w 0x247a710c52d0a5e 0x1f62711c7f5095e 0x13dc40a4e1f9c3e 0x200427b88b49c4b) (w 0x14b42708db29c4f 0x13dc4084e298a62 0x13847114e2b9232 0x389448f4e2d9c42)) (q (w 0x38b67168e289c4b 0x1f3c48b8a0b1221 0x245c29989109c5f 0x38c625087ea8a67) (w 0x235a719cb091861 0x236c41688d508ae 0x115e44688d9100a 0x232446387710c85)))) (q (q (q (w 0x2d1c2f086309c6b 0x12ea2f0c7a91276 0x6bc1ba44bb88ea 0x38de55584b686eb) (w 0x225448384e106b5 0x38e6468890b1076 0x246446a8acb1229 0xba42838c549597)) (q (w 0x141e099850b1ac6 0x337c46d88391545 0xe5241cce211c5a 0x1f32551c8511c66) (w 0x259a62ac8b10842 0x388646188bf0ee2 0x2452716c8c71b06 0x389a719c9191612))) (q (q (w 0x38ee2968531083e 0x18dc05f84f71b59 0x38cc3d4893b12a2 0x19024a8c52d1c4a) (w 0x6043e74e3d8c16 0x255458584211c4a 0x38cc48b4e3f9166 0xfbc4a688ee9c83)) (q (w 0x99c6f583950a2e 0x1f2c6a2894c9c87 0x1502722c7cf12ba 0x20022a0c00f0016) (w 0x3052723c8a309c6 0x15a44b24c15864e 0x219c57b87b69c93 0x74a725c86b10c6))))) (q (q (q (q (w 0x122c60a4e4d8512 0x216a193c3270b7a 0x1784295448b96f2 0x12ea295c9751336) (w 0x259c3c384250856 0x15a44a78d4b1616 0x1f2c2d1844a8977 0x26fa5bcc7d10f92)) (q (w 0x26fe48a890d0d02 0x241c481860b19ad 0x2c2a60ac9051216 0x253c3988e3b1c56) (w 0x1c0427b8bbc99af 0x26dc37886e30dea 0x268c6fb88a0977b 0x167a6fbc94f0e62))) (q (q (w 0x202c6ef4e3b8332 0x39142188e2a9bbf 0x253c3c38b0b12aa 0x200c6fc88c89c57) (w 0x38ac24f87bf1186 0x127c6cb4df98a52 0x241c40688bf0c16 0x6a44f44d979216)) (q (w 0x36cc27b8db493d3 0x393e58589551b6b 0x1ece3d984311021 0x3946209840f0c45) (w 0x394e3e984a11005 0x1f6272ac60b12cd 0x34844354e4b9c96 0x104c25a86369a43)))) (q (q (q (w 0x2c2c4aa87871c4a 0x182c1df44b5929e 0x21b4434886b0ff6 0x20ba72bc0350fb2) (w 0x3a43718cc70e32 0xfbc0384e5981f6 0x2e2038c7e9072a 0x3dc65b40b987d6)) (q (w 0x9f60c7827c996f 0xb6216bc03505ad 0xd416e42d9806a 0xb5601a82d485bb) (w 0xce2358c0350d61 0xd43cd4339806a 0x370e2938dc28f37 0x3302557c28b155d))) (q (q (w 0x19cc6f94cc18a4a 0x380628e8e009be7 0x2a7a193c1af064d 0x19ac2254a9f8cce) (w 0x2ff601a8bfc8897 0x1ada080c4770201 0x6444a346b78322 0x364609a8d90928f)) (q (w 0x1a323b0c54d0ec1 0x1534356468d806a 0x16c62a685b08d5b 0x175a058c54d0161) (w 0x19b44a5454d8cba 0x252e33a89b28baf 0x35fa4d9c6711881 0xd43af4c418a46)))))) (q (q (q (q (q (w 0x271e28f89c68ebf 0x141a28ec51d0e31 0xd42ff4507863e 0x1c6601a8d0e8bff) (w 0x268a386c5250e19 0x29245bc451f8a3e 0x9fe2e7827e9347 0x14222bc8cd08ad)) (q (w 0x172c5ad4051806a 0x112e2e5844a9493 0x35823b6c6670ed9 0xaf447a45258a4a) (w 0x252e01a894a91eb 0x25f2291c523186d 0x1e4c4db497d8cca 0x1e4e37186f50df2))) (q (q (w 0x14b25adc42107f9 0x2daa5bcc5311b6a 0x15543fc4c3780b6 0x343e527859905ce) (w 0x2a7a565cacb1185 0x21441f78ddf0b46 0x28aa54fcccb1bd6 0x1a2c4a64a2b81fa)) (q (w 0x24126b0c8af1156 0x14ca4dfc917137e 0x3912299c7cf0862 0xd945f64d7f8862) (w 0x2fb6536846708f2 0xd4c44d8c451115 0x230c3408aee9c8b 0xbb272dc7ef122e)))) (q (q (q (w 0x8645dc4e5d8336 0x265c67c86e29cbf 0x45c2948a011a52 0x10c46e24cf98272) (w 0x2c2c4aa89730f66 0x31ce08f8c729b8b 0x30c46ef8da50d95 0x1eda730ce1b13da)) (q (w 0x26ca731c867183a 0x1e940284e658ad2 0x2adc39887151352 0x21ac3ec885b0916) (w 0x215443188691032 0x360c01a886510b2 0x15cc32040518a52 0x24ec4f284f90c62))) (q (q (w 0x1ea45a087a70562 0x182c01a82fd1612 0x232c6848a9c89f3 0x3461b4573914a) (w 0x1c8c5408586956f 0x18c42ac86008b0f 0x1c9449d8a5b1a13 0x399e22c84c31432)) (q (w 0x1e9449d8d091889 0x11643cb879d0e2a 0x39a6160883c9a13 0x27604e8c01013d) (w 0x397c10c82571cd1 0x132c4f88bd705d2 0x30646be4257862a 0x2c144c2826f0a76))))) (q (q (q (q (w 0x35a442c426f8a06 0x300601a883297af 0x306642d84ed0ff5 0x21ac22c8c0118bd) (w 0x205448f88d90d12 0x25945848dac8d13 0x23ac52a87a69803 0xe5262fc8e911ce)) (q (w 0x27b2190c321064a 0xc9655187e9094e 0x2a8e188830f0729 0xe526b4c44f1ac5) (w 0xc9615582bd064a 0x310c734c37311a1 0x168c2254e6b8922 0x39be2118dc29cdb))) (q (q (w 0x259230ec61d1115 0x1fb2738cd771266 0x2532739c8c1094e 0xaa273ac44b127e) (w 0x39e616f8e7782c2 0x292c02c822b03fe 0x92c1a881a90376 0x5ac1994e7b8582)) (q (w 0x6ac0dd822b03f2 0x39f616083510352 0x39ea73fc1bb1405 0x279a73dc24b1cfa) (w 0x7dc51582a905c6 0xa841724e7d8442 0x7040cb8d0d0272 0x39f4740c2311932)))) (q (q (q (w 0xb8c0b24e7d812a 0x7dc11183db0552 0x1cc5b44e838442 0x20bc41387011376) (w 0x3a040448cf3011e 0xd3c73e8e831932 0x146028885c96d3 0x5c40b5803516d2)) (q (w 0x25f430585e096d3 0x346447588e511c6 0x79c1198b691c56 0x360c0b58a5502ea) (w 0x9b40cd45e182e2 0x34fc038832496d3 0xd402840718556 0x38ac7388e3280a3))) (q (q (w 0xaac0388d0300a2 0x39ec2f08dbb06a2 0x5ac52a817503ce 0x19fa028c1711b06) (w 0xc2c184823f0672 0x1f3c2998e2b1c5e 0x23f448f8917102a 0x360c02888e91096)) (q (w 0x5ac0b8817514aa 0x2a42028c1e70676 0x24443e789c70862 0x23a4463891f122e) (w 0x168c3058e7480e3 0x239c47288e311c2 0x168c433430991d6 0xc2e731886510da))))))))) (q (q (q (q (q (q (q (q (w 0x1a1c485860b120d 0xc9668d8d450d02 0xfbc6f58b010fd1 0x36b430585dc8a67) (w 0x1cd42eb893b0c6e 0x32d42f0c9790862 0x27e2192c32519be 0x35040fb82231456)) (q (w 0x79c6fc80350616 0x360c0b582330612 0x3e45de430984a2 0xba415481f7027e) (w 0x2a7c72188f5149e 0x1ccc39a89e51276 0x1a1e0be8351048a 0x13dc48c89790fa1))) (q (q (w 0x1a1c29685310f66 0x94411981e70616 0x2d7a185c17d06a2 0x168c2b484f70862) (w 0x230445f88030f7e 0x127c3b888c91186 0xd4412881e70616 0x3e4154430b82fa)) (q (w 0xb9c47a813f13fa 0x34fc42e851705d2 0xd44122830b11be 0x23843b38e6c8617) (w 0x253c47588e511c6 0x5f418580351bf2 0x1440f38e7b0612 0xc261a882510466)))) (q (q (q (w 0x389460e817d1af1 0x24443e780710b46 0x23a4463891f122e 0xd4411982510612) (w 0x1f145dc407183ce 0x340c6a083098a66 0xaac0f38df91cae 0xbac0f683088617)) (q (w 0xc2601a8e4b0266 0x255471987871afd 0x79c1858309129e 0x377a184cd830556) (w 0xfbc42887e9077e 0x1ec03f81a48617 0xc2c0f68ced045a 0xb0c15e82ab1cae))) (q (q (w 0x253c3988950877f 0x79c1848181077e 0x360c1a782bd0556 0x7b417343098586) (w 0xd4542885d04b6 0x182c58489330a7e 0x239c47288e311c2 0x79c1848d3f11d6)) (q (w 0xb0c6c182bd0556 0xefe0f68d408613 0x1e1c71281811afd 0xd46fd8b0b12aa) (w 0x245c1ca83bf10d6 0xb0c6c1830911d2 0x79c0288071057a 0x7e468740519cf6))))) (q (q (q (q (w 0x1edc732885c80e3 0xd432e886710c6 0x17342e58e388613 0x20443688866877f) (w 0x27941df89151232 0x29546fc852d0e66 0x38b46c1816b0a67 0x239472a88e08d0f)) (q (w 0xc2434388eb11ce 0x127c42e47b39b06 0xd418487d190b2 0x14ce2998e2092a3) (w 0x14cc24f8dff1185 0x345440345339bf2 0x22e447388cb10ba 0x5f4299c53311d6))) (q (q (w 0xd4411989510f66 0x24142e988ae8f67 0x5f46bb4925924a 0x271e3118df712aa) (w 0x23943e18e131149 0x24944a78767138e 0x16044a887b3181e 0x1ece1a882331536)) (q (w 0x254c6bc817d1c49 0xd42e5843112aa 0x231c48b89090f9e 0x1c43d9886b11d2) (w 0x2a6c1a8824504a2 0xd401f8e4a82fb 0x34fc0fa885c84a3 0xc2c0fa8e568f67)))) (q (q (q (w 0xd43d982510302 0xb0c1a782bd0556 0x303c49289c683eb 0x94654d85810d0e) (w 0x239447085cb1611 0x396a185c8eb11ce 0x2c2c39a83bf1276 0x1a1e6c18a550a5a)) (q (w 0x1a1c607892519ad 0x38b418582510302 0xaac54d858103ea 0xd3c01f82c31b06) (w 0x7d60288e7b02fa 0x172c71f873b1451 0x247c48b8909006a 0xfc0fa886b11d2))) (q (q (w 0x5f41a782c31b06 0x1460288e7b1536 0x1fba0bec0050d91 0x30042ee41f5894e) (w 0x129c3f5430b92ca 0x5e40284687917e 0x21441488df880a3 0xc4469f8ddf07de)) (q (w 0x360c0f382ef061e 0x1edc4ee87fa8d93 0x217c42a881910ba 0xd4436886910ce) (w 0x201c27c885c8f67 0x23ac47388e50fca 0x1ecc6fc888f1062 0x1b266c181e70d92)))))) (q (q (q (q (q (w 0x205471585a318b1 0x23a448f89171222 0x5c40ba8d830d92 0x1b260f382ef02d6) (w 0x13dc24f82910a55 0x27b41f788511bd6 0xc3c1888d3f1bbe 0xa42187c2ef0626)) (q (w 0x21743fd849f0c16 0xc3c42c886d10d2 0xc3e17780350cba 0xc4e18881f90ad9) (w 0x201c42e892509f1 0x23ac47388e50fca 0x944607888f1062 0x360c2c08a9b0a66))) (q (q (w 0x5ac187817102ea 0x2fec60788b284a3 0x231c48d8e250d12 0xd44a78731122e) (w 0x24242e5832110d6 0xc4c12888e9122e 0x14473d8a9b0d92 0x57c172405182f2)) (q (w 0x864115822d052e 0xaf43a28ba119e2 0x14417d8a0904a6 0xd472b885c84a3) (w 0x23ac58488e6861f 0xbf442e4313896a 0x266c3208b79100e 0x18d43c4879113ca)))) (q (q (q (w 0x2fcc4b143218c16 0xc8425ac9131216 0xc4e18982931482 0xc3c18985b3118d) (w 0x360c0b58175012a 0x173c483430f836e 0x173c4854313921e 0x381446043219226)) (q (w 0x8ac187822c89f3 0x33c42d082190b72 0xaac15e87451742 0xbec1288a0904a6) (w 0x8aa10cc05102e2 0xa340dd8a4b1cf2 0x1441a6834b1742 0x5243a242518432))) (q (q (w 0x217462c87fa8293 0x8ba146c03510da 0x1da462f430f9cee 0x27941f0452b9c9e) (w 0x1ccc42b88011c4e 0x14ce6cb8b790ba6 0x16ce47085d31149 0x14cc344c5d31169)) (q (w 0x14ac299c5b31b2e 0x164c3a082a702ca 0x239a295c5a1044e 0x393c3cb88eb1c7a) (w 0x8b404a8533129e 0x1ce2295c5a10a56 0x14ce474891f1c4a 0x5d45e3852b061d))))) (q (q (q (q (w 0x2fa187c5a10a66 0x14ae322864109ee 0xa0c0a4828d061d 0x1d142d0821f0666) (w 0x2a3c6c1834d05de 0x14410c834b04a2 0x164c3bb405182d6 0x5c40284219845a)) (q (w 0x247425a88c880a3 0xa0e66a85f684a3 0x191432084ed017d 0x1b8a05fc6411a8e) (w 0x190426d860b1906 0x5e4028428d8c8a 0xc3e04684b680a3 0x3922185c30b1c81))) (q (q (w 0x127c46443338b96 0x35cc0a4434b91d6 0x21942e78862896b 0x20342e7880e896f) (w 0x23442e788d28a67 0x21ac052885c8d93 0x18cc0858630814b 0x1dac34b893b0146)) (q (w 0x42e2118cdd0ee6 0x2342029c0530d6d 0x78c16c46b789c2 0x88c2064739845a) (w 0x12bc2188b668ed3 0x21743db860b0ad2 0x1dae43488630fb2 0x1b42105c5ab0415)))) (q (q (q (w 0xb044f445ab89da 0x174445546d18356 0x1a26344890a8f13 0x132c12b8e5f0295) (w 0x27c441e8dbb0582 0x574154414b862a 0x2e2428b8c8b11ea 0x52c1a782450496)) (q (w 0x52e028831513e2 0xc9c038824b1cfd 0x14454d814b062a 0x94c6998dc080e3) (w 0xc544f8807105f6 0x24cc6d3407180a2 0x239447388e111c6 0xd44a8886a8297))) (q (q (w 0x8fc5c0867e848b 0x1f6442e87b70472 0x219c42f881910c6 0xd419c824510d6) (w 0x8fe0e08d808473 0x25436983db02ca 0x37144aa8623150e 0xd344e2822e848b)) (q (w 0x18245248d4906e6 0x52c4b3853f036e 0x239c47088e911c6 0x1d1c12288b911ca) (w 0x5c46c182390f52 0x362419d817902ea 0x1c40f3805102d6 0x1bf452c8be28297))))))) (q (q (q (q (q (q (w 0x95e04a83c71aca 0x371412b862312a9 0x8e46c1814b02d6 0x1c40bc817502e2) (w 0x301c22546fd8676 0x370a1a6c233069a 0x1cc04a89c508b6 0xd441918d3f1496)) (q (w 0x1d9c3878609069a 0x23a46fd897512ce 0x217445c88e511c2 0x360c0288d890dfa) (w 0x5e40ba81710472 0x218a1a6c33b00e2 0x235237ec8670b96 0x230c48a89731cce))) (q (q (w 0x23423d9c5cb122e 0x22fc518880d18e6 0xc8c14a86090f66 0x23823d9c6fd1cc2) (w 0x1ecc42cc8e50b96 0x45c0a180cb0182 0x95c1ed81651496 0xd344928e37012a)) (q (w 0x5e40ba81711b06 0x2a6c0b58d8900e2 0x23a20a5c0510296 0xaac12288e51ce2) (w 0x5d411c8d8302d6 0x1c40bc814b0586 0x2bdc3e242398676 0xe546788d6d1a7e)))) (q (q (q (w 0x91619387e91bd6 0x14412281e70471 0xb0416182bd0556 0x52c1a7817502f2) (w 0x8e61258e168297 0x27b41ca849f1a7d 0x230c24f88e4848b 0x1f44435424b922e)) (q (w 0xb0e27188d884af 0x2a41f481790889 0x383416d85971782 0x2a6c52582390b6a) (w 0x34cc5d08daf19e2 0x144038814b04a6 0x1c627b8a7480a3 0x268a0a5c1ed1771))) (q (q (w 0x255211cc5691576 0xc9e3d4893b1afe 0x21ac436876b10cd 0x218c72a8868869b) (w 0x1621a7c86d10ce 0x34243b6476b8376 0x1f4603d8dd88f67 0x1e1c3f885691979)) (q (w 0x12bc49a8e231272 0xf8a3f4c30b129e 0x1f5a1f1c13902d2 0x1ff247ac9b9056e) (w 0x2204443888300e2 0x24d64378879103a 0x22044438e551105 0xc6c17249a390fa))))) (q (q (q (q (w 0x73c11882590542 0x4e404481f719ea 0x4e40b2818b138f 0x14419288f50112) (w 0x3052192c5291b06 0x8cc52989e50472 0x151411487370e66 0xf241e682ef0542)) (q (w 0x2dac6a082ed02ca 0x4f432e81f70112 0x23d42f080128473 0x14a46c180510472) (w 0xf243114239864a 0x1bc415b8b6b0bae 0x8e444086810fde 0x360c0288325027a))) (q (q (w 0x1b6c3f842398a52 0xc9615b833d0fea 0x18dc3b88c430bb9 0x279449d83250c6a) (w 0x1ccc39a84570e2a 0x24d452a852d0e62 0x360c0b280e902d2 0x49c67c45458a52)) (q (w 0x15140748aca8e6f 0x14a46c1873702ca 0xa841f182288a8b 0x20c0b281f705da) (w 0x4f40b283db07c7 0x14411c80830a8a 0x3ec6c882a88473 0x1784340454584da)))) (q (q (q (w 0x20c31185d71a8a 0x4d4155816513ce 0x360c11c854501f6 0x271c13542398a52) (w 0x14429481650316 0x1bc447a85e0926b 0x14a46c1808919e6 0x6940d3833493bb)) (q (w 0x24d40b483e3018e 0xf8e02889dd02ca 0x360c1f1813d0e6d 0x17846a243e38a52) (w 0x24943118e410bae 0xaac0b289e70106 0xf8c2a280fb026a 0x8e611c85291b06))) (q (q (w 0x1fac3f8860b1299 0xf8e3c387ef0fea 0x1fea2ebc21f1931 0x21a41a6807102d2) (w 0x219c42f88551032 0x14a46c1803510da 0xadc1f1434d8472 0x14a46c187e9129e)) (q (w 0x235417b87b287c7 0x24644828681122a 0x25ec4928c0f077e 0xd3c4d183e303ce) (w 0x2a6c2948d83069a 0x8e611c8051003a 0x1674206821d14ad 0x7ec1e5808d045a)))))) (q (q (q (q (q (w 0x1bc42e586e0869b 0x1f8c15b8332877f 0x1bd21f1c8d110ea 0x1b3c4db807102ce) (w 0x281c37186df031a 0x1c608880f70a8a 0x17862a28a070de1 0x1c43d9c11101ee)) (q (w 0x281c4cb40718472 0x127c3f4c0f70a8a 0x1c611c811100e2 0x1b8c3708e55136d) (w 0x1e8c17782e4926b 0x1abc56782331c86 0x1ec6b08a45165a 0xc9c5e687870826))) (q (q (w 0x268c0f3894f1a96 0x32ea4eec1f700a2 0x7dc4ee89e99542 0x37c08a49dd9536) (w 0x28fc1cc839d1ada 0x2b3c207836d0706 0xaa404381b70376 0x1d1c15584131ac2)) (q (w 0x352c1938bcd0f0e 0x9b44a787a90616 0x1c44ee893501e6 0x38e445f43278472) (w 0x17340fc859f078e 0x79c4bd89250b96 0x2cda193c3271536 0x136c40888d51ad2)))) (q (q (q (w 0x2c2c5a1873b0a7e 0xe7648281e7121a 0x1bc24bdc1f713d1 0x7e42cc856d0bae) (w 0x1a0448a839d12f6 0x1c454d83271232 0x1ebc3628632864f 0x22fc3b88a0d0ad2)) (q (w 0x362c1a588291116 0x1444a786e50f0e 0x12b4254849f0a52 0xc9c125849f1bfe) (w 0x2542038c52900e2 0x219c0b787b70482 0xc9e294803510a6 0x2eac30585e30c81))) (q (q (w 0xe76485890705ee 0x68461282f30f45 0x259c23a86c70df6 0xe742b489291256) (w 0xabc212842b1a22 0x1e1c3cb8747056a 0x1ea41858d4b1616 0xf1c641439d929e)) (q (w 0x153426d84e111a2 0xd344858907126a 0xe740f389250b96 0x1c419389a3069e) (w 0x1e8a1cec0510472 0x18c43208849041e 0x1e5c15784f309de 0x253c18587a70f0e))))) (q (q (q (q (w 0x1a0448288991086 0x268c48c82f7122a 0x1e643b6454d80a2 0x2e5c64145d789c2) (w 0x175c46a45e3878e 0x24941a686f10bc6 0x1a0417b854d03ce 0xd3c4d1839d1232)) (q (w 0x8e403883271536 0x127c00e423980a2 0x1c40288239064f 0x1edc120830880e3) (w 0x1abc682423982de 0xc6418e81f710e2 0x21cc06389b91b26 0xc260748d1f01f6))) (q (q (w 0xd3e175831d1a59 0xd3a1cec4e30a39 0x234357877700be 0x21c438454d90e2) (w 0x252411787b9083e 0xaa415581d715ee 0x322c68345e38376 0x36743fe468185da)) (q (w 0x4fc09588750d5f 0x178c362c681022e 0xc2450389b904da 0x14443e87db10e6) (w 0x364c0fb854c8613 0x3a407988731372 0x30b22a6c87d10f6 0x138c43f852d0a7e)))) (q (q (q (w 0x17c3fe88750b3e 0x6ec1a7812f0282 0x7dc43d865d036e 0x1ec4d987b8825f) (w 0x4bc02c82310466 0x1b12097c65d03ee 0x9b415488730376 0x21f42a6812f1372)) (q (w 0x375c4dc412f8222 0xc22230c31f08c2 0x14443e8569025e 0x2a6c02888831b16) (w 0x4e40448ca8825f 0x9aa184c1f7140e 0x23d43708af719e6 0x20c0c5454d8fae))) (q (q (w 0xba40b2831f0bc7 0x9b407d86c5826a 0xc2629483090a9a 0x4c2b482411365) (w 0x1514503816f0dc2 0x1974184811101ee 0x360c08887e88613 0xc242a6c529093e)) (q (w 0x4be0388051025e 0x279c6b281230915 0x1840cc8a2b03fe 0x6dc1178231048e) (w 0x32344e1836d192a 0x20c209841f10ae 0xadc72580a51292 0x218c2b485290fb2)))))))) (q (q (q (q (q (q (w 0x214c2948239006a 0x2960288035025e 0x29401a852904ad 0x93411440a5825e) (w 0xd3c18f82a10316 0x4e404480c705da 0x23dc07d86f103ee 0x1bc413686c4825f)) (q (w 0x219c3d9812f140e 0x14a40288035014a 0x7cc69640a580e2 0x9b40cc412f869e) (w 0x1bd20f9c2eb05d2 0x30a211cc135024e 0x28d44fb407d80fa 0x21fa184c4db0a16))) (q (q (w 0x21c403e840b06fa 0x352c25d8bcd0826 0x1d1c2b4887910de 0x48c4b9407d8f52) (w 0x7dc654434f826e 0x12ec64688aa86fb 0x18742488c4306da 0x1e1c38e84131a22)) (q (w 0x253c4ba8d4b179a 0x79c22489248817 0xf8c5c1848e8893 0x2c2c205871d09b6) (w 0x74224863912ea 0x3a407b8d8306fa 0x14a4028808902ca 0x2c2a1bec0a500e2)))) (q (q (q (w 0x20321f1cbcd1c8e 0x6dc1198a3f16f6 0x1841b68231045a 0x122c046840d081e) (w 0x1ea43a3852907c6 0xf8e6a584131616 0x1a143d182110895 0xabc23a86fb184a)) (q (w 0x24ac1998967056a 0x1d1c3b385691252 0x253c3c38d110f52 0x16ec055844c8817) (w 0x8b4206892f00c6 0x7ec1e5859d011a 0x374a055c1e7124a 0x1f46e2444d83f6))) (q (q (w 0xc9c02883e310fa 0x14409c81250276 0x102a03ec05700be 0x352c58584250856) (w 0x1c431c807c87c7 0x112203ec37d014a 0x1f61be807d00ae 0x21c43dc80871669)) (q (w 0x1a046c58bcd12f2 0x253c39889b904da 0x44155829e86fb 0x322c177831d0686) (w 0x22f413681f3187e 0x12bc205c9970fc2 0x1b941be83e3093e 0x30ea1bec051129e))))) (q (q (q (q (w 0x2c2c37282370856 0x10964a787a31a96 0x70c212849f117d 0xc7c18e8bb9101a) (w 0x7cc1768c8b05de 0x21f447786e104da 0xdf441d889511da 0x123400e437d80a2)) (q (w 0xdb452485fb0893 0x21c43dc8087081e 0x352c5e689790826 0x253c39889670976) (w 0x1d1c49489750e3a 0x362c43c85690f52 0x167419383e28b3b 0x124407489e68b3b))) (q (q (w 0x22ac043840f06da 0x2f3438e841312ba 0x14400e89751a96 0x1441be859d064e) (w 0x1f405280710c72 0x7e413682ec86fb 0x17ee28d89248b77 0xdf603e837d077e)) (q (w 0x1a060cd819905d9 0x1b160648b3f1589 0x1b1415482ab16d9 0x265a362c49f04da) (w 0x1b841df83e3093e 0x380c43a43bf9372 0x127c5188b3087c7 0xefa37dc8d1117e)))) (q (q (q (w 0x144052807d026a 0x172c2ce476d86fa 0x138c091880c8b3b 0xefc08b88d10df6) (w 0x1f43b6859d06fa 0x1440388639014a 0x2dec11e84248df7 0xc241208926884b)) (q (w 0x24941e389690eee 0x203451a842503ce 0x33419386fb025a 0x225441d837d077e) (w 0x1674431887d11da 0x1c431c80a500fa 0x135203ec76d00a2 0xc7c0f943098a16))) (q (q (w 0x21d42b5887086fb 0x323445743bf90fe 0x352c1b683730826 0x3a4461824b0922) (w 0x2244ba81650e3a 0x2ae48285290156 0x2494311824b1a95 0x3ec0b289e70106)) (q (w 0x1c429480ab0de2 0x53a038c07d014a 0x2dec70586a30132 0x962055c2f5129e) (w 0x2e6c125c1cf1b8e 0x5bc3e580ab03ce 0x25cc17a899d0fde 0x4ec433881111aa)))))) (q (q (q (q (w 0x15c02e8139024a 0x45c440800d00be 0x109634787388157 0x2494119873d012a) (w 0x2c2c507852d05ea 0xd3c19388671022 0x2ac37881350246 0x14403881171102)) (q (w 0x2122038c07d014a 0x339c625896505e6 0x1f64a786e5056e 0x3dc6c1839d1235) (w 0x14a450388c701d2 0x364c45940a580e2 0x281c0b489c68157 0x1c402880a5102a))) (q (q (w 0xf246c180aa814b 0x231c5b580e901ee 0x2ae0068529140e 0x6ec0978a631c49) (w 0x22cc03d8bfb0452 0x8cc1208a450f9e 0x2ac4a787a30e62 0x29446c82eb05de)) (q (w 0x172c028888511fe 0x7dc03889171212 0x1cc0418c66814b 0x279c0b28d831166) (w 0x151407d88c70222 0xaac2a240ab8a52 0xd3e0f982ef0686 0x144442894f0dca)))) (q (q (q (w 0x1be41cec0ab0df2 0x245c48485cb014a 0x9cc54c40a580e2 0x33ac5a7842b08da) (w 0x382c70083431616 0xbd42718b7b023e 0x25d4394894f0dca 0x360c4bc4273806a)) (q (w 0x14a40b481670f9e 0x205401a894f0e62 0x172c43588d904e6 0x212c44e88fd1212) (w 0x1c444280a5122e 0x5a43e7442b80a2 0x15ae1e4839688db 0x10ac03888ff011a))) (q (w 0xeb4491801c8b3b 0x22cc5fd84db09ae 0x1cc4387842b0b3a 0x172c028894f12ea) (w 0x21ac01a89171212 0x2cec071014a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(14,12886425686),(16,65288783413194361027068039),(17,7969894269181756645524),(20,114363102478471),(21,11812397191),(26,516155),(31,129205234262192),(40,12953059422),(41,30225912763214154443350056),(44,11812520075),(50,3166841946425577600608726120151796729356886022),(52,85837127803408787347546131),(55,3288653839),(56,8855040708107517567070),(62,784728269921743396649922701660475660862659579417106595865),(66,123708951314577),(78,82215848109282772222312456),(82,72542448952789336339521630),(85,56522964326253739293548607),(88,307042983687456028022492430370),(91,480499971768771389965455659907018444259357),(92,128657693171867),(95,7707939637059647722436271950102588),(99,846779544618852486),(109,25942769225122153660684405521167855167062856146970),(112,1085497267870630055),(113,41873643440738937462622829682214035482),(120,120406792102030),(128,8855450582408893153424),(131,82209907568657337390530567),(132,309514329740854961845161033757),(133,21270102391356940924473125724779323406),(136,12416393279),(137,102816753819818),(140,132505044328583),(144,163425615864559321056148537350),(151,9335079424827686338699),(164,9298244509314483323048),(165,1026923531458666664),(168,76171219020332836899610824),(190,163425616528745694349412614150),(198,80273610948643),(203,91819019944070),(204,94018043199622),(205,98416089710726),(206,124806650757288),(208,14905419600110310195234),(209,92918531571846),(210,95117554827398),(211,99515601338502),(218,194620672491619),(220,161630893957126),(222,96768365805703),(223,1835103),(231,11409891470),(232,1139543209359646889),(233,102266662445202),(239,287236849790292288171676418122),(240,7342632900436203716742),(243,16108044399),(244,1342104577746755594),(245,1342130966025822218),(249,846779544618745990),(250,8855121769051915493463),(255,1053944578930204810),(261,19084645202558366046650584384985904132629327306831293183229986),(262,129205167079578),(265,1026919682966642856),(267,128107064975536),(268,8744815150662025330822),(284,842258351731556380),(287,14698209435),(289,13624336526),(290,1008905284121591897),(293,594282250702234285640896348302),(296,623992509560914201652547272742),(299,123157785288762),(304,8892380107599735521449),(305,1378133375302656018),(306,34458075442046894512341010),(309,80273879416966),(311,626470204098562441818228031632),(313,1427401518614721568435510569971207944265809949),(317,37782510941179012280967216),(318,1819518574713471015),(319,316947410622438425180424880170),(320,126034796609696959604080660),(321,1085481872761684102),(326,63142772147656192435127956811182604348),(328,37783211944479808920453149),(329,128656685809775),(335,101167016517782),(348,623987673341045829434878722110),(349,29319808829433625991946266),(353,981850695974756381),(361,61484137322088339470216040594304098331),(362,1414163272303001642),(363,1414163272303001626),(364,1414163272302936090),(365,72846488553454369823391887),(366,1414162721943142426),(381,132504104698025),(386,123617277192009961460531234),(388,1139531116342124698),(389,5111761470029168764548272169140280),(390,2515266397298923014271456770277404),(391,15772278923),(393,15704408175),(400,138554169589871),(402,940910597791879915105853890617),(403,864793391157485657),(406,1139540462862180509),(409,316949224232528776009641082936),(411,13651113095330339184727),(412,26105872447),(421,1135030259722166361),(422,1135039063264977035),(423,6490834109292295287377250965004350),(429,1427404240209083502869363181046295735891935266),(430,14499591248083033849922),(442,139104395731117),(445,20106601897586539520666268628722851846),(446,9334894760749350076550),(458,98967590600824),(459,8412701699742960402574),(462,254556801077636753992533785986373450997854),(463,9335137988668561154249),(473,114363102060679),(478,10067492891),(479,7018293144695921616952871096942618),(482,1139539913509396685),(492,13355938164155175641165),(493,10134601866),(496,114852675792881974466011165),(497,8043645193034236928064),(498,932356733631840395),(499,126941195970631135958482956),(503,1135006073687965813),(504,120406858768467),(517,435603470287359854325447427438245950504984),(523,900821640501395593),(530,15975673079436241494042),(533,72543592650921906331721822),(539,1026944424327389391),(547,13960339595),(548,103370241964496312548868166),(549,13577348635934797389872),(550,129207784661131),(552,2028466291749516060052333485178886),(555,7160314584412432151217942154641471),(557,8265069165717538734161),(560,9334917295240362639424),(564,8892389113699277291697),(566,10537074704),(567,7139918258934993769680541982613591),(569,76169411027718040785748122),(576,9335115476167445512380),(581,8265123232005697019962),(597,129758144512187),(600,272373408220917990300324544582),(601,1026944424662892697),(602,9298244509315355771048),(603,128655343607866),(605,11693395909565141625123068398536539962052809605182),(607,247605539200151558541587791890),(613,139104060145844),(636,15704383574),(638,70730204065589858589425678),(643,139102919286941),(650,1139536064882999453),(651,1026923531391565992),(652,1135028616763613340),(653,13892796563),(654,316947410253454002462005059606),(655,871585957584304634250622935127),(656,2454451367623817491130021256298518),(657,34760233285634986286137366),(658,12765628834750780792858),(661,7707939618320264487228393229393980),(665,128653330341916),(670,14630510679),(672,1026919682631073959),(673,15637995687),(674,12550865043),(678,6899685832444403720255),(693,8412701699739739078795),(694,9298240006267967209642),(697,37222805957337297256416767353769615374),(698,13577366650333239574576),(699,7627077366491404415415201427030088),(700,59822521210098784988871188381136650310),(701,1085481872895901865),(702,16108036264),(703,15638003880),(707,69288605738238080202272175032671887442),(708,517286689427102108695301729244003095109658),(718,72541231400126477098557534),(725,114852565094406981922807837),(726,309521584107429388863429386265),(727,13429734148749316948012),(728,307042076882487431396084695084),(729,123159127646304),(733,129205166882963),(737,1080994218401956012),(738,1135037413930541228),(739,60148782329208219292532758),(747,316950433269001833483510415420),(748,940873120095311663271275798588),(750,7651336297),(752,8855279429676040241264),(753,1008911880117485711),(758,123707943551004),(764,1085481871217631337),(765,131951731302511),(767,63145348290971402350547985950191345693),(770,1878064824006098994),(776,927820695726858321),(778,34759975017706604842237978),(779,1013430876397707463),(781,297140974714950986839901093940),(782,188022797131798),(783,921139219441970303187357958226),(785,1080977169931051089),(786,130307833077937),(816,1945625415150977086),(827,96718788228421268019683345),(828,6863017556718577172626),(829,14499438098204019736582),(830,14647012050793696149510),(831,14315123789751604543522),(832,842257802512646278),(833,15089733908562725388294),(834,15089887040847405711394),(835,83571004719193),(836,138552290541679),(837,1135020363916157006),(838,232760536037143348928926007322),(839,3547451),(840,2596457946921700691196017059119164),(842,3481873),(843,3547409),(844,8412728729038447321295),(845,3186967),(847,3547417),(848,309519770497379584727128293438),(850,3416349),(851,3514653),(852,3547421),(853,14499591230488700059682),(854,277331515939561726010775109666),(855,31904636239491679454744409217612374042),(856,26307199039),(857,3186983),(858,316950432973831394361021521968),(859,981853445089402973),(861,3219763),(862,3219755),(863,262473513392650549699564290058),(864,3350827),(865,12952944736),(866,163892338742187746120092887552214946652344433580163132),(867,14942313105852063088706),(868,128657491091546),(869,837768498281513018),(870,2028448957264014187374941410058258),(871,80273610948675),(872,9298244486775166017692),(873,1053944578527314058),(874,698133817538314330),(875,1085491220020134095),(877,14020088512500852293692),(878,113813010907271),(879,80273610948709),(880,80273610948710),(881,80273610948722),(887,3547457),(888,1080944184179867760),(889,2028448957264014187361744988487686),(890,702641815480746012),(891,1139543212648317130),(892,80273610948728),(894,131953878491194),(895,15839617226),(896,1053922586415644778),(898,1585386923722809424),(899,3023183),(902,316945898874759999148809240590),(903,3514703),(905,11141234737),(906,3383639),(908,579418203821350410168740618303),(910,3514711),(912,2842945),(913,3416411),(916,3514715),(918,3121505),(919,114363102462091),(923,539798380129641045841362559064),(925,4612181467718820233278),(928,132505044336774),(929,8080511659036887793722),(930,132506990280872),(931,3449191),(932,3481959),(937,13651153631026661179442),(938,11806425166163170754577),(940,2974043),(943,38689684934735703973380122),(944,277331515939597768003812868140),(946,6368958896100940945220405467365416),(948,936862535503978667),(949,11812544651),(951,109412615340170),(952,138546586230870),(954,287236849790274271574143680582),(955,113813010628742),(956,299615645461923308781659619353),(960,113811265994897),(962,100949254004974105169363023),(964,113257147621478),(965,316932297389292601654705995802),(966,72846451592393534550802496),(969,5111553501543362306314467254403132),(970,76171219020332837100937416),(972,14056995498251604688984),(973,11585118278274758623261),(977,38689684934738452953923632),(978,3383667),(979,309521584070634995852744572988),(980,1891582219622531134),(981,1909596618132013118),(982,316947410474810426097557692478),(986,981870489063276637),(1000,129204428611723),(1003,684627416971264024),(1020,1026919683100868776),(1037,837749804301860922),(1039,12885680192),(1041,96718788228421268221132829),(1043,927821796849270862),(1045,14020088508102268911676),(1047,981864992377716826),(1049,1562819446824484926),(1051,38689574245281106435366974),(1052,7140032168159245733069956756283486),(1054,1139516821147680944),(1056,9335137994165515296968),(1058,14056963983500848717912),(1060,2454431560583041301546289728946210),(1062,1445725856512852030),(1064,1135006073687965820),(1068,131956428628064),(1146,58034047809302028981575737),(1168,1058466322848489614),(1169,100949475365906288218857546),(1170,16107815023),(1172,1612349146718330947),(1173,1612349146718330915),(1174,8412692695292820635790),(1175,113813011112078),(1176,3383655),(1177,123152886472800),(1179,8707921672962785788108),(1180,1080987066072694873),(1181,3449209),(1182,3088705),(1183,3088753),(1184,109411845440759198718222378),(1185,102816283836459),(1186,316945899096188491374791213085),(1187,30225396254380090508771338),(1188,299615645461932319830211756057),(1189,240188780772685950386870550557),(1190,13872496542763753201752),(1191,1860057022230937662),(1193,38689684948265196768067646),(1194,38689684948265196499632190),(1195,113647882318670430227349560),(1196,3383611),(1197,2892091),(1199,990912328437547147),(1200,1058448727910523015),(1201,316947410622438425180156444710),(1202,316949224121852815167011143736),(1203,36574286196931022201487422),(1204,1058466873409683663),(1205,435603470956614993225089381455210618535992),(1206,37783101309060161110409278),(1207,129205166981262),(1208,2515288693821595256373964144181282),(1209,8855419025868775497821),(1210,1927611016641495102),(1211,8855139778499468304443),(1212,12987016787982040104977),(1214,37783101309054662612598832),(1215,13893189830),(1216,986399381686542483),(1217,113810863341703),(1218,16443449524),(1219,990912328102273181),(1220,15200693613227263098936),(1221,1067466375008968842),(1222,8892375604000980631728),(1223,2629947),(1224,8154325639884241059904),(1225,1139543212648366288),(1226,1085497268139466959),(1227,80273610948694),(1228,11806492703664571375664),(1229,3514721),(1230,299610809426589934044477620249),(1231,1058448728715903115),(1232,3481935),(1234,309521584070549411514892550173),(1235,707150362641645626),(1236,3383643),(1237,4868360204402791544166196729479310),(1238,3416379),(1239,1085481323139809415),(1240,3121499),(1242,138553095848031),(1243,1134987379708313724),(1244,864771402066083904),(1245,1008886590141939808),(1246,1139536065151606984),(1247,13651725653608265285682),(1248,14630510671),(1249,13960339658),(1250,123154899664974),(1252,11409768590),(1253,3122240455364105195389349438561857214248787978),(1254,7084252354570109820987),(1255,15369715807),(1256,113810661916807),(1257,8707854100274663620672),(1258,36574286084320138648584248),(1259,16980418780),(1260,3449175),(1261,68915413320611902811881606),(1263,2810191),(1264,1139536064883155144),(1265,2892119),(1266,3416445),(1267,13892796566),(1269,13892976810),(1270,98967590600790),(1271,14315123807345938333762),(1272,16980418748),(1273,11409744014),(1274,120960977100942),(1275,240188780772721979184090939440),(1276,120409073827982),(1277,986404330495197326),(1279,1053947873639292992),(1280,102814740168794),(1281,129205167063206),(1282,10335993995),(1283,12550586507),(1284,132504104698040),(1285,309519165923789313520106438673),(1286,11806479223652350410805),(1287,240188780772721979183889514525),(1288,3383631),(1289,2892111),(1290,29319698108434588064948238),(1291,2842967),(1292,34760011924706101771681818),(1293,12885958781),(1294,8657748033),(1295,12885958769),(1296,16913268865),(1297,16107962497),(1298,15033958529),(1299,37783101309053563100954672),(1301,11476852874),(1302,936862535571275915),(1303,123709756661965),(1304,119853613244499),(1305,1134992872366907451),(1306,837755299443515453),(1307,837755300248821821),(1308,102815478431883),(1309,981890277722185792),(1310,1085491219147366566),(1311,108203325476542386792874022),(1313,8634085096041432768608),(1314,113812004274315),(1315,7084234324780115484736),(1316,13208413754460270772294),(1317,12953395342),(1318,103366643851434),(1320,132505715417264),(1321,3481969),(1322,1135030266030686301),(1324,1080987070167130256),(1325,3449203),(1326,8634058125027579117706),(1327,3383659),(1328,309521584070648513799190675530),(1329,8412557564211637756058),(1330,2535600816102068336287974356025400),(1331,102816753819802),(1332,842272647530389658),(1333,76171219020309195453202601),(1334,8634062630277010899082),(1335,8043708210992957235217),(1336,103366643630227),(1337,1085492869623087313),(1339,132506990542993),(1340,98416089751690),(1341,1135037413930401964),(1342,129207784546474),(1343,113643749955256794804297784),(1344,3416435),(1345,1697920838911410258),(1347,14698537099),(1348,14631419999),(1349,932356184748441735),(1350,8356979211188603014423044617273392),(1353,120960977617083),(1354,1085492868750647503),(1355,11409670279),(1357,227),(1358,284757342233196325944452268046),(1360,129207784136843),(1361,869298644482064504),(1362,15771943051),(1363,1058466322848465038),(1364,72846488503903778604712080),(1365,129207784038539),(1366,8855301946026721869968),(1367,1139542662825058485),(1368,1139543212648317098),(1369,139102985822317),(1370,9529810983),(1371,986391133067272331),(1372,129205167063182),(1374,1139544862318485724),(1375,1085497267870892232),(1376,12765709902292852490266),(1377,9335079442422691348680),(1379,3481963),(1380,139104060407989),(1382,12684992654),(1383,102815948218510),(1384,8302025741649512562840),(1385,1053944578527420558),(1386,66196326490269457293885578),(1387,3416427),(1388,1085497816351326350),(1389,15680227917992938782762),(1390,16443400338),(1391,9335133493863080427692),(1392,7084401006900703273116),(1393,1085497267669557424),(1394,13688060629973029552184),(1395,105565532823704),(1396,15369617503),(1397,927821796849270879),(1398,139104060383445),(1399,113643749955257344492765209),(1400,990912329109119178),(1401,113259362115600),(1402,131955220676703),(1403,299615645461932319828600889361),(1404,11812544654),(1405,14630568031),(1406,119856968753176),(1407,131956025983071),(1409,2810221966267267623222123037917913611664670876),(1410,1139544861244612796),(1411,120410617782426),(1412,309521584070634995852476137528),(1413,38689684948265196768133182),(1414,316945898985499019732876509210),(1415,284757342233196325944452268058),(1416,108202919603130170765598758),(1417,2028466290842674116885172300431366),(1418,8634067138824709456076),(1419,11806479192865823457309),(1420,120409141239986),(1421,13873055053439984148568),(1422,13356005721448725102666),(1423,316945899096161463729109155910),(1424,132505110650929),(1425,7626978365443625745080110658600985),(1426,76171219020335037466517712),(1427,2231330005192241800838497230733354),(1428,134702725243050),(1429,8634058125577939419334),(1430,114363102093451),(1431,316941969976585272188461531210),(1432,38689205310399632647012378),(1433,287236849347507371761057022026),(1434,11342585998),(1435,316947713149072761414828572734),(1436,1139539913509298381),(1437,102266662445211),(1438,842272647530389643),(1440,1873567821113049150),(1441,316950433047640904598794256413),(1442,9298244509318241714380),(1443,316950433269060387975448985662),(1444,316950433269051374728880291928),(1445,113809789468811),(1446,114859759342597481028894773),(1447,38689684934735703973445658),(1448,111228886720091576758796392),(1449,9335151511563212128460),(1450,1085491219147604103),(1451,114363102478536),(1452,2535600816705940878209742134288410),(1453,826977195281765158035220733966),(1454,29319845722928921511976982),(1456,129206576603341),(1457,103366643826845),(1458,1252084810592174086),(1460,102816350814342),(1461,8080583734224185606283),(1463,106115422896285),(1464,316950432973840415854866948125),(1465,36574286084320138648584217),(1466,15234949258),(1467,121506236194840),(1469,272376128562189969157289017373),(1470,282280554205720108030715330578),(1471,981886983818403975),(1473,120960977158227),(1474,100949106390483070995275783),(1475,227808473316528056540720521230),(1476,9335133493863080427697),(1477,21270183513565901537836806884918157372),(1478,2170475350252355925755882562535503),(1479,132505111232621),(1480,316950433268988321034756644893),(1481,70730204164734479723225288),(1482,284758551638698843234070356047),(1484,76171182131347190535807180),(1485,96768433021074),(1486,309521584070549424159477661725),(1487,1544798451580813394),(1488,16175112368),(1489,76473450479738995181469900),(1490,284758853980834210783664201807),(1491,111829918476953286232129607),(1492,120960977551547),(1493,4612181466067807723568),(1494,2596428236965589632700717736591408),(1495,1139543212648267957),(1496,139104060408020),(1497,103366642786331),(1498,1062978719844114637),(1499,11806713414681264357435),(1500,1026919682631098536),(1501,139104060408025),(1503,132506990485703),(1504,132506990485680),(1505,62481261175213735669967576915233112137),(1506,100949364644907249755070534),(1507,12349489287),(1508,130305953980587),(1509,120960977551517),(1510,316946806270182060711270277182),(1511,1085496717980950733),(1512,55501962291568291390370549320192196678),(1513,1585329197751664719),(1514,316950433269001833483577524284),(1515,102264782659642),(1516,842270998061596815),(1517,1139543212648243401),(1518,1085497267132694729),(1519,9335061411529963667552),(1520,15200693613227263066160),(1521,120960977633482),(1522,103367400792108542938767439),(1523,1067474072664441037),(1524,1139531666702368973),(1525,139104395952333),(1526,8634062628074497917066),(1527,8634067138824843673804),(1528,9335137998014477091017),(1529,1135020364117237831),(1530,1085496717980852429),(1531,96718788498638895332155448),(1532,1441220604597854256),(1533,1585329197751697487),(1534,37782510941183410327478320),(1535,2596457950851484390714305753579580),(1537,136128400889713847613745612530153840263174),(1538,1139543212648366256),(1540,8412701700842472407194),(1541,4611978784841981575194),(1542,1085495068646301872),(1543,9298240006267967594703),(1544,119310971953354),(1545,1139544860908953803),(1547,123616354697173141394046993),(1548,8043618171438351753274),(1549,986391134543888539),(1551,936862535503929483),(1552,124825391327876395779637327),(1553,316944992623198221735843004478),(1555,1139516821147631786),(1556,1058460275534053515),(1557,9298244509318241714379),(1559,9335137998015148269772),(1560,98967590600818),(1561,990912328840200339),(1562,8634058125023820988550),(1563,8080516162087296295051),(1564,1067478470241165512),(1566,316949224121821289969888190526),(1568,827014672461775051055652528142),(1569,12618090910408166268950),(1570,12618090910408166268998),(1571,309521584070535900716010537016),(1572,27808651550416138681237526),(1574,1139534415481241717),(1575,264950301641537240492568870991),(1576,2974031),(1577,1062978719373934731),(1578,927820695726727249),(1579,9335137992516986142927),(1581,96767426314379),(1582,309521584070553927758970847288),(1583,5111721883150033845794891410948156),(1584,129758144315531),(1585,103366643630219),(1586,29319808829428677921341469),(1588,851283146058317978),(1589,102816485294234),(1590,8892398110452433166478),(1591,1139540463198052540),(1592,13651153631026661310546),(1594,1139540462862295197),(1595,11812347947),(1596,132502560841870),(1597,129205234262170),(1598,132502762373262),(1599,113813011087499),(1600,1139544860908757171),(1601,120960977551507),(1602,1053944579198648486),(1603,132502292406414),(1604,129205234262173),(1605,1139513522210095258),(1606,13960339654),(1607,27506309415048039130251290),(1608,8670987648019868377226),(1609,16175169709),(1611,139102986313901),(1612,103366643761299),(1613,16443400372),(1614,9335079442422691332250),(1615,1053962173465280650),(1616,8265082710607321956496),(1617,9298023808193931870364),(1618,9298023808193931911324),(1619,842266600015085719),(1620,842266599142645902),(1621,13624459403),(1622,8892339547161784156304),(1623,11806492703664504176669),(1624,13208765033581938229286),(1625,15680227917442578989098),(1627,10134568984),(1628,7342777036334778768699778717802594),(1631,1080926589241925649),(1632,12322906976431257542726),(1633,1878064273109434418),(1634,120410684416142),(1635,10134569046),(1636,84671925928022),(1637,1053941280395296874),(1638,14832787602),(1639,9298244509316563935374),(1640,109412029921716233327927338),(1641,1053963823470960778),(1642,15637995654),(1644,14564253830),(1645,62267059155462897364172935),(1646,111225898279992691517685777),(1647,9298140877039728304144),(1648,106390195055573523063570461),(1649,132506923581613),(1650,623989789920938291659305222299),(1651,96718530118121073832067097),(1652,97314429992976),(1654,103366643785875),(1655,8412584591307698479250),(1656,1026919682899542184),(1658,12550799499),(1659,2535600816706641886025683743260701),(1661,37783211921949166332739613),(1662,102815814008966),(1663,103366643761291),(1664,103366643810474),(1665,103366643810477),(1666,864790096045736000),(1669,19109822912278910582534009236425588762),(1670,842264949606695046),(1672,1693423836756484184),(1673,932339140640465030),(1675,837764649587949706),(1676,67705454253615875944579134),(1677,36574286124867380446748728),(1678,864757655418904640),(1679,864793943195304000),(1680,67706708771822276411113530),(1681,105558418448448),(1682,12416532649),(1683,842271547750310030),(1684,67707889381477186628796509),(1685,101716235460750),(1687,10335993991),(1688,103366643884202),(1689,16980517037),(1690,139103993348269),(1691,102815948292238),(1692,1135026963334570077),(1693,1008891537675518010),(1694,38690238350585758518755354),(1695,1008905284121591904),(1696,120409141239978),(1697,927820696129380433),(1698,1134986279055695888),(1700,9335151511563211866284),(1701,36574064763939595443896382),(1702,1058448726903865479),(1703,113809252499590),(1704,11409866887),(1705,8633913992795328405639),(1706,76171219011303095710089382),(1707,16175161517),(1708,702630268997738589),(1709,316945899465109856002182201358),(1710,8892357587952868196564),(1711,1139544862318485692),(1713,990912328639144093),(1714,1058466322915647630),(1715,70730314890235468211355782),(1716,990912327095394387),(1717,15385080012813585956906),(1718,98967590600806),(1719,1080978823225868431),(1720,5608467799828595417175),(1722,13288669319),(1723,123155503849561),(1724,123155503587415),(1725,132506923147406),(1726,1080981022584717456),(1728,120407731691654),(1729,15033630809),(1730,927825092632322126),(1731,1008889887065841751),(1732,139101174431917),(1733,105559626555456),(1734,15637749902),(1735,8634058125027780444298),(1737,279805582297415733729370300438),(1738,9335156008563756302517),(1740,1080994218401956011),(1741,1139534415481356435),(1742,284755528844466903999616098330),(1743,10334953487),(1744,16107184193),(1745,120410617364573),(1746,316947410253449497213042909213),(1747,108203104102101054196080678),(1748,8670996655768945770638),(1749,515045623493168444301780860954),(1751,139101174407344),(1752,9335079428126758240424),(1753,9298086833846011830353),(1754,76169927396920719559073873),(1755,1253471),(1756,1067481767030948006),(1758,130305752514731),(1759,16174629009),(1761,12322888959833724805134),(1764,114852675792886370364956717),(1765,122408351372412926619615298),(1766,96768231587979),(1767,123315045737123898500644930),(1768,13356212885382383886410),(1769,1058470171944239243),(1770,1139543212647948381),(1773,15680227917992938979370),(1774,20771215915288153484462596383238602758),(1775,810742502202245148),(1776,8634008573884658434183),(1777,13892976775),(1778,986402681496125579),(1779,842258351731556438),(1780,8892389113150192607367),(1781,1080962878159519856),(1782,9298212975316300472413),(1783,139104059564093),(1784,13891756055),(1785,13577312602188029632529),(1786,156546505898354161178027518096747805097990),(1789,1860057022230937659),(1790,76473450484243694521901232),(1795,1286239),(1796,13872496542763753201720),(1798,1139543212648169648),(1799,1049464069583937707),(1800,139104060121269),(1802,13651108587333000773682),(1803,1053944579198648489),(1804,15200680128819680215100),(1805,981883686357368922),(1806,1080925489059192903),(1807,837753100084912186),(1809,1134990677303369817),(1811,9298086840441269624910),(1812,7140032164530180769848697385869400),(1816,684603224963620951),(1818,14020660473500275490876),(1819,129207784562827),(1821,8670987639219748421766),(1824,623994319481574656452543889464),(1826,188022595977283),(1830,134702658117778),(1832,8855328947281171587153),(1833,702645111263797276),(1836,4421939193200813417894065929420888),(1838,6899847980176219652230),(1839,1067478468093370536),(1844,981834202629136455),(1845,846816877571543629023542894614),(1846,111225787635561995961163824),(1847,100949475365900790123339790),(1849,1053925883809448025),(1855,129205167063209)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441721 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c42ce851b0df1 0x360c03980f08d47 0x22cc20f8bcd1b86 0x25d4387842b0d46) (w 0x24242e58529118e 0x2944358035122e 0x296038859d0df2 0x49440a442b8272)) (q (w 0x227442588d904e6 0x172c09d886b11fa 0x2214052842b1212 0x10ae038891700a2) (w 0x1c421581350df1 0x48c40a459d814a 0x23f444e884b04e6 0x236443589090b96))) (q (q (w 0x1be40288885122e 0x1c42ce80a50856 0x1c421586f9026e 0x4e437c4071814a) (w 0x3dc0c540a5826a 0x14a40fb8a071b7e 0x120c0ad427380a2 0x184654405580aa)) (q (w 0x22c3bb842b82ca 0x155422285f08907 0x3c1b183670aa6 0x33d459e81cf0492) (w 0x5a424181f70112 0x9ce294807104e6 0x308a222c3731161 0x1ff443f849f09c6)))) (q (q (q (w 0x163a241c87d10e6 0xf7c366459d8b42 0x161c5a3860308be 0x38d41a587710602) (w 0x1e5c3d48a5b1682 0x231445d888b129e 0x22b42e788aa8603 0xdb41d683f918fe)) (q (w 0x1c544d48c450982 0xfe622c852d0e62 0x1a8e43e85cf10fd 0x31e237dc061183d) (w 0x295467b407b80f6 0x1cca39cc8db100a 0x1164305852d0b0e 0x21cc43f88871a3a))) (q (q (w 0x30f44cb476d9106 0x1b323d7c5291a52 0x2cdc30383890c1e 0x14fc22c848d0166) (w 0x232448e890b136e 0x344426e84df1bda 0x2c2c6a5873b1c8a 0x296c49d89750e3a)) (q (w 0xc044a947b38f52 0x3852180c4e10a7e 0xc1c3c947e988b2 0x15144db89b90dea) (w 0x594041818b0222 0x14a40288a551cb2 0x221c270876c9053 0x35142108c408edb))))) (q (q (q (q (w 0xc9468d87710d16 0x28444f280730106 0x1cc4399816513ce 0xc9632e852d1cb2) (w 0x22d45f980731429 0x5a428d816519be 0x138446489b701f6 0x1db44148167064a)) (q (w 0x209a192c54d00a2 0x1b84371899717ca 0x20c0c581110a8a 0x1cc40b289e70e2a) (w 0x1db6294852d1cb2 0x15140b281110bc5 0x14a43b68d2901f6 0x9cc192805106fa))) (q (q (w 0x8840a443258a9a 0x16ec0fc8e5c8edb 0x18042ae89029053 0x1c543d28587188a) (w 0x116429687310e66 0xc8418984e10c16 0xc022aec7b309f2 0x22fc46288c109f2)) (q (w 0x12a4256834b10e6 0xc06294855d093e 0x1c02230c4610905 0xd3c256c6e10b9e) (w 0x2c2c296873d0dde 0x2cac15581e0869f 0x20041a1824f0376 0xbbc6ef86ef0826)))) (q (q (q (w 0x322c3308d4b0f5a 0x204c299880d03e6 0x138c5f5826d1006 0x14a41a784db1a52) (w 0xb3418084611a66 0x9cc0388829064a 0xc94180837d00a2 0x14416682731052)) (q (w 0x13e4426840a83c3 0x7841a7c49f095e 0xb34028830108c2 0x7861398829064a) (w 0x1cc0418a150f81 0x22dc451816506e6 0xc962a6851b01f6 0x18c4301856f0d99))) (q (q (w 0x11863058a0d09de 0xb142aec0f30551 0x2c8c00887e30376 0x118446d8d331916) (w 0x2c2c6a583d90826 0x233c466888d059a 0x24ec29f826d0166 0x253c37287a914b6)) (q (w 0x11864688b4115ae 0x1b24230849f116d 0x1c446b882911a6 0x9cc41788d1064a) (w 0x7860f0805110ea 0x21942d0894719a1 0x8d455e85f10692 0x159c2b888490826)))))) (q (q (q (q (q (w 0x1c143db86090c1e 0x5a443686350c6e 0x1bbc56387310f0e 0x122c26f84e1056e) (w 0x1c6c38a84db09ba 0x123c5ae87d90e3e 0x59422c80e901ee 0x21a4044801d04ae)) (q (w 0x217c42a881910c6 0x14401a865d10a6 0x241a139c0430a52 0xc966218491088a) (w 0x211c1bc838908a1 0x241c6218491091e 0x3a450244459886 0x137c688844508a3))) (q (q (w 0x2c2c6a5871d1276 0x127c02189750f52 0x11860b387ec888b 0x173c2c3c1670fd5) (w 0x14c42098b2308c2 0x1c5437787310f0e 0x114424f8c430e3e 0xc4c1fc84e30a66)) (q (w 0x7424f84450d46 0x118615a8676888b 0x1c40f082730889 0x1144192427380a2) (w 0xc3c71487310e2a 0x166a192c01d093e 0xf2c046840d15b2 0x1ec192444583f6)))) (q (q (q (w 0x2a6c13981fb1562 0x9ce0f0807100a2 0x264a192c84106d5 0x136c2098abd1636) (w 0x1ea45858d4b1276 0x166e127876a88a3 0x18744dc818d00f9 0x1c7407480fb196e)) (q (w 0xbdc2eb407d92ea 0x242c33bc60b0c3b 0xcf619e8d1a8d9b 0x21b430584e10bae) (w 0x175e01a885310d2 0x59442b807309f9 0xd440d851b01f6 0x2c8c0b387d689fb))) (q (q (w 0x1e1c37289b90f5e 0x127c4aa8413129e 0x3bc59188708e0b 0x2afa3b5c0b30a36) (w 0xd7c3d7c36707da 0x1daa3d9cb2b0812 0x310c622801b0f5a 0x21f459180ee8ed7)) (q (w 0xe244f7869b0ed6 0x104c6218c450036 0x1fc200dc0b31a22 0x204c591869b82ce) (w 0x3914382801b1106 0x137427184df0826 0x255437287870e3a 0x1c44a789751616))))) (q (q (q (q (w 0x9cc00e849f09fa 0x22b200dc05103c2 0x12b42e785d30a36 0x146c45544df84e6) (w 0x12b426f89030ba2 0x2a7200dc2730036 0x3ec0b2885700e6 0x16d42cb83ad0a36)) (q (w 0x175c431881b10d2 0x137e24f8a9b006a 0x26dc622851b17e5 0x25d439d871d123a) (w 0x19dc4db44fd893e 0x19de4dc881b0dc6 0x3114382c55b0c61 0x1cc439a87151276))) (q (q (w 0x21b430584e10a5a 0x1dae24f886310d2 0x22d4345861d10e1 0x127c33b85d30a36) (w 0x6c26f84fd0ed6 0x14400e827300e2 0x1b3443e461d83c2 0x13f43b5849f0c3a)) (q (w 0x9cc038801b09be 0x18760f08051003a 0x241c2e9851b1161 0x127c27e86770c3a) (w 0x9cc00e801b09be 0x137e028807103c2 0x93c0dd82db045d 0x2fac00883d109fb)))) (q (q (q (w 0x16d42cb8baf13ae 0xfac28d83d08c3b 0x2ac42cb81990c3a 0x6c26f8d330b6a) (w 0x6e54d807104e6 0x9ce1b284350649 0x74c14482850ca5 0x19041078848850b)) (q (w 0xbdc5d58a0d0c62 0x1e1c37284ef0c16 0x2c2c1ee894f0f2e 0x9f2192c03512aa) (w 0x25942b0842d0d8e 0x79403d88490f82 0x1684229858d03c6 0x96c14286070c06))) (q (q (w 0x127c41688cd111a 0x2b5c3d48a5b0e8e 0x14fc42d80351682 0x1ecc451427d91ae) (w 0x6dc4b1836d06e6 0xafc13e80f70552 0x386c46987e304e2 0x236c69984511646)) (q (w 0x136c1ee8413064a 0x2c2c4aa86e50f0e 0x22340288875129e 0x216c01a88d1105a) (w 0x9f62cd849f11ae 0x1b242e984451145 0x2a6c468882f04fa 0x9f60388051003a))))))) (q (q (q (q (q (q (w 0xa1612781bb0455 0xf541b98b571145 0x11945f5896306c2 0x37c15480d1036e) (w 0xa140088269057e 0x7fc46987e301e6 0x236c69984511646 0x1b943c384db0826)) (q (w 0x253c5858955064a 0x233c416888d10ea 0x235c42d803511a2 0x34028801d093e) (w 0x1e045fa806c81bf 0xcc412781bb02b6 0x1b600682690ff2 0x11dc08a817b0079))) (q (q (w 0x3440dd846506c2 0x295406e806d0552 0x1f8c0798bd509b6 0xbdc62382ab056e) (w 0x21d429488db0c16 0x235c42d8035119e 0x132a01ec01d093e 0x96c13482d505de)) (q (w 0x1f8c15f855c80db 0x8cc1108347056e 0x1b427e80110e8a 0x14b439e86ef0d1e) (w 0x16d455884db03c6 0x228c6ab803d0c3a 0x3406f86c90ba6 0x1c400e849f04fa)))) (q (q (q (w 0x2344467805110ea 0x78400d885b006a 0xe242b1401b9536 0x253c372896a807b) (w 0x1840068b6a80db 0x7ca06ecd4103e6 0x78c65940df98c6 0xeb430082850ef6)) (q (w 0xc5c26b844f1a0a 0x1ff426d8d630636 0x37c177829117aa 0x3ce441887f0a7e) (w 0x2cdc3fe84db1ad1 0x14fc0798b431616 0x21f403886a310fe 0x2daa079c0511106))) (q (q (w 0x56e2dd8829079a 0x220c305801b01e6 0x1444438d8b00a2 0x78615b8ae481e7) (w 0x345b5805b0855 0x9a60b083da83e7 0xf4c1af836702a1 0x7cc13489e709ae)) (q (w 0x62c088854482a3 0x20c0a881590f26 0xbbc0f9826902ca 0x1c4294805101ba) (w 0x2fcc24641518036 0x18c42fc86408523 0x163c13689428663 0x182c31d890f0dc6))))) (q (q (q (q (w 0x1e5c56b82330662 0x2d043d184130f0e 0xf465858955129e 0x7b415481bb0ed9) (w 0x32462382ed0556 0xf44256831304da 0x3cc26a84d7075a 0x6c06f82ef00e2)) (q (w 0x2f54305831281e7 0xbbc07984db1616 0x2b5c65c40f381be 0x2d04136853f09b6) (w 0x242c48e89131616 0x7cc0798321136e 0x6c0ad801b02a2 0xc4c5ff832081e7))) (q (q (w 0x2e0c59b41519616 0x23043d3853f09b6 0x22fc46284f90ee2 0x37c177854d0696) (w 0x3cc24f801b0a52 0x20a40fc8dd281e7 0x3ce00d8a9b01e6 0x15ea1a5c6491bf9)) (q (w 0x118c1e9836b152a 0xd2c26a84d717d6 0x3414127859b1372 0x151434043d190f6) (w 0x594041818b0222 0xd2a215c1f304d2 0x27dc119834b9742 0x68a21ac2ef09b6)))) (q (q (q (w 0x102c2b381d50d8a 0x8cc15b85f719e2 0x1e8c03684130dca 0x7cc18c8955129e) (w 0x37c21a89d705de 0x2a54127857a8817 0x12b4231801106d6 0x2fac4eb83d30816)) (q (w 0x7cc21a84d509ae 0xf44294831f0856 0x34cc06f831902b6 0x1c400d805101e6) (w 0xf4421581f3069e 0x37c18f831902b6 0x14a402880f31a66 0x1122079c01b00e2))) (q (q (w 0x13542278b370ab2 0x182c585863109b6 0x1c744298dfb0f0e 0xd843ca415b92ea) (w 0x136c5a4434f86d2 0xf462cb84d70b42 0x1a8c2e98871078e 0x214c01a887d02b6)) (q (w 0x220c6c588870c16 0xcf45ff415b9536 0x7843ec433d8c16 0x1fec22781670c02) (w 0xcf426d84f709aa 0x21b4432860b0a7e 0x78601a886310d2 0xc143428dc90f45)))))) (q (q (q (q (q (w 0x2cdc0ca83591b9e 0x344426a838f089e 0x136c15782b50c62 0x255458487870f2e) (w 0xc16305894f1616 0x2d141d483a50229 0x118c061836b152a 0xf2438081158192)) (q (w 0x23cc3f688ad0782 0x12b21c7c5cf0ba6 0x22ac1e083c9022a 0x23bc48187eb0ba2) (w 0xadc26a84d7071e 0x54462384db0556 0x78418284b705ee 0x6dc01e8dca822b))) (q (q (w 0x78c0f2822b0342 0x18ec31583ad0b1e 0xd0c19884d7056a 0x2b5c26d8413141a) (w 0x1b943c387970e8e 0x2d0458589550466 0xbdc5d5894f0f52 0x226c4238313121e)) (q (w 0x454434890711f2 0xad4058403d83c2 0x183c16781e50686 0x2cdc30385910b16) (w 0x135426b844f075a 0x296c56b84db07ba 0x2c2c4aa853f0dca 0x244c4a787a91682)))) (q (q (q (w 0x213c48e886d0642 0x17540f0803d1216 0x2c7c21087b6807b 0x215c0b4801d06e6) (w 0x135c3fd83ad078e 0x21b419e84db09ee 0xd432e886310d2 0x218c2e988568163)) (q (w 0x24ec382848c822b 0x78637286e90e2a 0x2fe411a817b0f79 0xe1c6e7868503c2) (w 0x209c231801d06d6 0x389c45488250fbe 0x113c2e988a71112 0x6d4541857683c3))) (q (q (w 0xe1c6e5873f0e9e 0x23bc370846306d6 0x113c0f0889511da 0xbdc5ff860b0baa) (w 0xad415b8da3022a 0xbdc5ff8c47055e 0xf441e683c7022a 0x2f3c2c0860b060a)) (q (w 0xf1c0bd8c54836b 0x204c67384d70fe2 0x25545a186e509b6 0xa320bdc94f1616) (w 0x135c2d084db0f32 0x22c41e384450b2e 0x241c17b817b0ba6 0x2c454d81b510d2))))) (q (q (q (q (w 0x720bdc15b007a 0x135c22783c70522 0x2c2c38e84db09aa 0xa0c20441b592ea) (w 0x135c1118479152a 0xf1c1cb84d90b3e 0x24040da85d3116a 0xf4058817b1216)) (q (w 0x6c079815b1536 0xc9a01ec05100e2 0xf6028803d01e6 0xd22058c2891901) (w 0x1bbc15b8aef1bde 0x56e39a893b0e7a 0x5ee50289e707a5 0x8cc0ad87d901ee))) (q (q (w 0x14fc2c585a11782 0x1cc452f83ad10ca 0x28ac111816482b7 0x16d455883cd1782) (w 0x327426d852d02b6 0x127c26a8b0709b2 0x32ac40d415b90c2 0x2fac0bd80c9054e)) (q (w 0x308442b41b589ae 0x132429687410e62 0x786227886309b6 0xa0e55e8baf1935) (w 0x21a40ad81e1036a 0x2a6c01a885310c6 0x1c401e801d093e 0x56e07980510036)))) (q (q (q (w 0x113c24780e902f5 0x136c26a84d717d6 0x25d42288b0b0e3a 0xf400e849f02b6) (w 0x3cc028801b00e2 0xf2428d84ac82b7 0x173c2e988ad036b 0x6d445541e189ae)) (q (w 0x135c0f089030ba2 0x1c401e84d50506 0x29b20dac15b0036 0x28144f384ad0186) (w 0xa8c1538cf1052a 0x2f043238db90376 0x8cc1558ba113c2 0x10d417a8a0f0686))) (q (q (w 0x197435184b70a66 0x14b439e86ef0a16 0x20c55440c389b6 0xf1c51581650446) (w 0x16d4558844d0b2e 0x56c0da85090186 0xf4699801d093e 0x14a40288a9b01e6)) (q (w 0x21c200dc01b00e2 0x1e24481403d9a46 0x3ce09c801a8187 0x4d441780e3132d) (w 0x269c39c40e3822e 0xc0443a88d70d92 0x3cc166852901c6 0xc4a071c01b00a2)))))))) (q (q (q (q (q (q (q (w 0x944270873b07f2 0x7413e87770bae 0x17c00680e300a2 0x17402b8231036e) (w 0x175c42d40f38036 0xc9c079415b806a 0x20ba079c0e300a2 0x28cc0a841b58cee)) (q (w 0xc040918d390906 0x38c07981b502b6 0x216a079c01b00a2 0x235c46d86c9064a) (w 0x21d4446882d11a2 0xc9c071805101e6 0x1ff2071c05101c6 0x1d0a079c88709ee))) (q (q (w 0x2d0c37a4151806a 0x4dc09489b7095a 0xc9c09e813b02a2 0x6c02880e3027a) (w 0x265c22c8d3c81c7 0x78641786e3136e 0xbbc262852b11b5 0x166464c83ad0b42)) (q (w 0x26a44f281f90b3e 0x34e429687310e66 0x2a8408b81e10256 0x127c6f3412b9536) (w 0x2a6c0718aa10256 0x127c5ff412b8036 0x26e44cb830709ee 0x4fc37a86e3136e)))) (q (q (q (w 0x144550812b0266 0x4ae0718a9b0036 0x38c54d8aa10035 0x2c2c0918a5483c3) (w 0x992128c15b0a52 0x1e6c1f081c9041e 0x204c5fe8a0d162e 0x279444188f9123a)) (q (w 0x1ccc22c86ef0d1e 0x34e42968b310e7a 0x56c08b876b0246 0x996128801d0166) (w 0x89c110821901c1 0x18c410188488433 0x1a3c49d8bf905b2 0x19043d0879d0dde))) (q (q (w 0xaa410c85990b42 0xaac15784f309de 0xbdc45189d517aa 0x236c42d85d30c16) (w 0x20b446788d111ae 0x9441328875111a 0x1c40718a9b022e 0x6d406280cb02b6)) (q (w 0x6c028812b03c2 0x56e0958051064e 0x174c41383c71c75 0x1b3c370818d064a) (w 0x206c37189b71372 0x256c16c41b59536 0x2a8409b81b483c3 0x4ac0ad83271536))))) (q (q (q (q (w 0x38e00d805101c6 0x21d435189450ff9 0x4d439b801a8257 0x4e44cb415b8036) (w 0x4d40ad849f0036 0x56e00d813d0036 0x1cc463f89311961 0x14fc2968719036e)) (q (w 0x2194245807b0462 0xd432e886310d2 0x17402b805f0a52 0x1ec4e1846e836b) (w 0x1c4028801d04fa 0x56c0a1805d00be 0x255439884130036 0x6c0a181b5129e))) (q (q (w 0x2e6a03dc15b00e2 0x12dc2998c650466 0x6d4095807b0d92 0x1c4028814300ba) (w 0x1eca02ec15b0036 0x1c74209848d06da 0x25d44aa8459104e 0x12b44cb80350f5a)) (q (w 0x20bc40d86e30dc2 0x1c400d805d024a 0x174c456405d82b6 0x17203dc0c30b9e) (w 0x1760ad8051064e 0x21a442d8d9d0ff5 0x2546c740c3806a 0x1f02095c7b30706)))) (q (q (q (w 0x7fc6df846f14de 0x1cc4209812b1a66 0x74061894f12aa 0x12dc6d285328187) (w 0x7406186c90626 0x38c08b80710246 0x6c02e8327001a 0xaa202ec05102b6)) (q (w 0x13141108e1b1c22 0x1cc427e89a90e8a 0x136c1f5852d126e 0x32c062861d093e) (w 0x324c1d68199003a 0x16d45588aa10b2e 0x6c08b805100ba 0x56c03880e31536))) (q (q (w 0xaac6c082a880bb 0x1f45a7834304b6 0x13c427a82f50dca 0x1b8437a8b0b129e) (w 0x4a40a8881b1372 0x17400d81170276 0x6c09b815b00a2 0x15c3bb407d80ba)) (q (w 0x4dc256405780be 0x6c03e807b00ae 0x56c028832700ba 0x1944096832e80fb) (w 0x324c2668199175e 0x16d45588aa10b2e 0x38c0ad805d00fa 0x6c03880511536)))))) (q (q (q (q (q (w 0x17618488868037 0x21fc438853f1281 0x25d203ec88310ea 0x2ebc01a89110b9e) (w 0x34cc097839510d6 0x136c270871d123e 0x242447f851d1886 0x3dc6c1891b0b36)) (q (w 0x1be450288c701d2 0x6c46c80710a52 0xed43878b5a8187 0x20a4055891112ea) (w 0x2c4a055c5d3001a 0x2d6c5c283ff0716 0x254c4aa870f09ba 0x2ac435803512ea))) (q (q (w 0x174c05988fd1096 0x1f3c210801b1212 0x1cc28d80831166 0x236406180fb02ca) (w 0x11746fa40ab8036 0x123c1bc83710187 0x2c2c38e83dd0922 0xd42e7897512aa)) (q (w 0x7cc226886b1222 0x22744258a9b1236 0x231c021890911fa 0x281407b8d8301d2) (w 0x2ac00d86f90a52 0x174c006839c8157 0x72062c51b1166 0xd44ba870f1b86)))) (q (q (q (w 0x1cc02880c510d6 0x1f3c21089090ba6 0x22cc07d81650106 0x2ae00d80ab0a36) (w 0x6fa062c16d0285 0x3140df40e382ee 0x119a062c009000e 0x4f469741018202)) (q (w 0x32bc4c782d88257 0x8c411981e302b7 0xbd40e0808f045e 0x7429388571002) (w 0x4a40bc8657103e 0x3f469781bf022e 0x962095c0fd0256 0xcbc13741b583ae))) (q (q (w 0x2d5460782590356 0x8bc68b86d3078e 0x5b409e8a9b0382 0x4ac048817902ca) (w 0x1c0df80fd01c6 0x121c24487748257 0x7046f042198cb6 0x8c40eb814a84a3)) (q (w 0xc1c623414b845e 0x157c1bd863684cb 0x1b9437489311276 0x2eb43aa8429085e) (w 0x197c32b85690482 0x1e52137c2b70cb6 0x2d5421d83d504e6 0x363c29f826f15fe))))) (q (q (q (q (w 0x5400381bf1182 0x22ec46389c1139e 0x2bec54480910a7a 0x179c4de8ab284df) (w 0x24ec529837f0c66 0x1ba437588c9081e 0x2eb43aa89a50826 0x197c32b85690482)) (q (w 0x25ba13ec1bf0cb6 0x2bfc21d840f005e 0x231457d826f04fa 0x31440f8803056e) (w 0x33240bc816d15fa 0x38c04887bf02e6 0x273c54488b7118e 0x4ac29e8007037e))) (q (q (w 0x38e09d8b4a818b 0x72095c1f705d9 0x26f429d426f82f2 0x5045b5427d837e) (w 0x13fc2334283801a 0xa260df84d909ae 0xee2be803b0755 0x1e3c6088a5316a1)) (q (w 0x1254530894d075a 0x15a42d1865b0cae 0x87c4c28b04851b 0xa462818bbb035e) (w 0x2a1c04a89f504d5 0xa560df8503018a 0x257a167c1371865 0xd945f343018276)))) (q (q (q (w 0xa2409d8aea860b 0x1de43ef43099906 0x7429388ab0643 0x207c57988290482) (w 0x2bac09b817902ee 0xc1425985c3079a 0x2bd44eb8bbb0522 0x6fc28182950612)) (q (w 0x149c3ef4291818a 0x1d5441482b7003a 0x2bac3b981370dde 0x2fbc2d083cd0bd2) (w 0x2bcc6be82411762 0x5cc0bc8177103e 0xa4429d841307d2 0xc2457a865b0cae))) (q (q (w 0x3140df8503052a 0xc9629388b28523 0xa4614a8291118e 0x1b84371860b0519) (w 0x26dc37886f90e02 0xc9e09b851a851b 0xa4460780c5051a 0x2992146c3011536)) (q (w 0x1c0437088f51ae2 0x26dc37889970df2 0x320c20289f48663 0x104c0b981790662) (w 0x6fc180828d0a76 0x2a6c1488c0f018a 0x14fc10c8844851b 0x182c2d1863f0ad2))))))) (q (q (q (q (q (q (w 0x1be438086e10dc6 0x195c4db86f1132e 0x4ec1e482888433 0x303c06283270432) (w 0xa3426d8a9b0522 0x5dc08084d48433 0x864575813b037e 0xfa45684101818a)) (q (w 0x22ca144c1bf06be 0xa3629388ab0642 0x1f842b487710215 0xa3445f88c71142) (w 0x1cc40f8af30482 0x5940bc817302ee 0x6fc32b80fb026e 0x42e10c8af50522))) (q (q (w 0x6a400e833501b9 0x90401d828d0356 0x3dc40f85350a6e 0xe14148816502f2) (w 0x5dc579850515ea 0x13fc280836b0276 0x42c57581bf0202 0x22410c8ae9018a)) (q (w 0x864062810b15d6 0xa94176801c8077 0x1ddc0b2817900c2 0x14f406281bf00ae) (w 0x9ba080c08b0076 0x265c0df851b026a 0xec080853d018a 0x30aa01dc03b1512)))) (q (q (q (w 0x30aa080c7950aa6 0x30441e38101074a 0x2c9466a8c8c8217 0xa5408586d7018a) (w 0x42e01d81bf0876 0x42a10cc3c70e81 0x31410c8b450aa6 0xec0df8a2f0876)) (q (w 0x30bc3d9410b852a 0x8661cf8cd904e6 0xeb4175815f0eed 0x297c2c6858b03c6) (w 0x192411983470dca 0x2efc29f898d0b42 0x195c3d988c119aa 0x9f457d865b0cbe))) (q (q (w 0xadc00e86d70a1a 0x273c10c8179103e 0x36dc57e81bf0876 0x2ac210cc53d118e) (w 0x5e400e821903f2 0x231401d81bf018a 0x8660858a9b0a7a 0x33541c1835f1689)) (q (w 0xadc5ce426f8f66 0x381c0bc8803103e 0x2bf429e88b7037e 0x273c0df84950966) (w 0xadc67d427d936a 0x2bf426d881f1006 0x5cc36b817902da 0x1dc41378b6104fa))))) (q (q (q (q (w 0x10ec062865f118e 0x14f4462803b037e 0x42e0858219136a 0x8662a985550be1) (w 0x30bc58a847717dd 0x6fc01d850317d6 0x9be0858ae91512 0x200213ec34f17dd)) (q (w 0x22c445a88b304ca 0xaa400e82ab0a4e 0x33c52882250b76 0xb3c4fa84d506d6) (w 0xf3457580fb026e 0x1254574865f04fa 0x314544830904de 0xec0bc881f02da))) (q (q (w 0xa22067c1bf0216 0xc240b980cf06ca 0x42c0df8a89018a 0x16b2067c1bf0a6a) (w 0x22cc3ef88010c16 0x7429388b1116a 0x5cc0b68179103e 0xc92112c1bf0cbe)) (q (w 0x5e4112801d094e 0x17142fa4225837e 0xbb40f682230b76 0x2bac07d826d02ca) (w 0x2ddc0628225027a 0x33c29d850302e6 0x42c54481bf0076 0x9be15282ec84cb)))) (q (q (q (w 0x89409e81f304c9 0x14ec281817316ee 0x42c54481bf019e 0x18409d89c8819f) (w 0xb3c1848aeb00b6 0x2ba40678a7309fe 0x6fc01d8a89018a 0x2cb426b403b8216)) (q (w 0x22c614405b8792 0x33e1208a26818b 0x1f22085c3071055 0x4e437841bf9be6) (w 0xfa41e94225826a 0x33e18380ce84cb 0x59213ec8f706d5 0x2a6c5cc40918122))) (q (q (w 0x19ac33189188513 0xa466dc85f4851b 0xa563318665122d 0x20ca180c03517ed) (w 0x174443f43098076 0xec5d5432190e2 0x21c42e9887c864b 0x228c2e988d08663)) (q (w 0xd3e01d8b8a867b 0x37ea1b8c2410f8d 0xa3448f437b8076 0xe2e01d895286ff) (w 0xe3e451841f11a9 0x37ca1cbc3b51639 0x19bc459439d8ad2 0x19bc43a439f90e2)))))) (q (q (q (q (q (w 0x368444043a591b2 0x16d45e043a9943e 0xf86157867e87a3 0x22ca1f5c1ab065d) (w 0x2c2a1fcc8a50cda 0x25dc44044058076 0x247c33788868817 0xa541bf44299436)) (q (w 0x6f612781bc852b 0xd0c11982ef1a01 0xec4a7437f868e 0x10d601d8b0c8857) (w 0x27c42da8481157d 0x11262f18164888b 0x114645985d11221 0x14c2233c03b0919))) (q (q (w 0xec296446f8076 0x120e01d897888f3 0x130a243c03b0989 0xec26044898076) (w 0x123601d852e8917 0x124a248c03b0921 0xec24744938076 0x12b601d84c6891f)) (q (w 0xffa1fec03b07f9 0xec1fd43ff8076 0x100601d840087f7 0x27da25bc03b0d21) (w 0xec58444c18076 0x131601d89488987 0x1982263c03b1721 0xec3d444dd8076)))) (q (q (q (w 0x13be01d8b4089bf 0x1eaa279c03b12e9 0xec59944f58076 0x13fe01d8bd089fb) (w 0x2dc2280c03b0bfd 0xec5e245278076 0x2de01d80b68a57 0x2c9a296c03b1339)) (q (w 0xec4aa452f8076 0x42601d81088a63 0x258a299c03b12d9 0xec59b453d8076) (w 0x156601d8af68a9b 0x259a2aec03b1295 0xec3d345778076 0x15f601d868c8af7))) (q (q (w 0x16222d6c03b1a95 0xec4be45898076 0x175e01d87a28b8b 0x1d7a13fc03b04fd) (w 0xec5bd45e38076 0x12ee01d84ba8bcf 0xcca185c03b0615 0xec72043338076)) (q (w 0x17fe01d8c5e8bf3 0x338230ec03b1cd5 0xec41c46338076 0x191e01d89648c7f) (w 0x2ffa028c03b00a1 0xec00d46578076 0xefe01d83be8037 0x2f32038c03b00e1))))) (q (q (q (q (w 0xec036465b8076 0x197e01d8b2e80db 0x8c201dc03b0155 0x9b4150819b004a) (w 0x24743348882804b 0x1cc11640ab82f2 0x19de38e84908cc3 0x124a33fc2531741)) (q (w 0x1c6694681889e 0x15f2345cd6716ae 0x3104460457d823e 0x9043e6468d876a) (w 0x1b160998a628d23 0xb2616482c71861 0x31f2204c4091161 0x4e44cf46cd8112))) (q (q (w 0x1c160068c5a8d9f 0x73a38cc6ef09b9 0x284c1ff473583f2 0x246a39bc41f08de) (w 0x49c35747398cda 0x6c07e89e7022e 0x214c43986591b16 0x962357c885006a)) (q (w 0x323c0eb83ad16aa 0x7b4171836d178e 0x25bc4c1822f193e 0x279c08b8d1f0382) (w 0x21cc43a8177140e 0x1cfe04a803510a6 0x3f41ed8d130461 0x1f6a153c095054e)))) (q (q (q (w 0xa9c0b9873f094e 0x21cc22c86af10ee 0x7a2357c88510ea 0x1f45d2804f0412) (w 0x197401a887f077e 0x1c8c38d8ac708b2 0x21d44418be50e2e 0xa94367407d90e2)) (q (w 0x2a6c6488a0703d3 0x21dc0b987da854b 0xa9403e849f094e 0x220c442887d0d5e) (w 0x1af401a885310e6 0x138c43b407d8d62 0x1abe0b481770ffa 0x1ac61b983b51892))) (q (q (w 0x5b43fe811b1805 0x108420e807710ee 0xefc02486b10f72 0x1c8c66084010a56) (w 0x312438d87171342 0x207443c865d0926 0x16041da83f510de 0x27ba03bc373097a)) (q (w 0x1f6c64784a50672 0x21e40b28173022e 0x27a08dc0e910de 0x5cc20987db0206) (w 0x119c0a384950a76 0x1a5c39189d9077e 0x100438887090e16 0x13ac273811b00e6))))))))) (q (q (q (q (q (q (q (q (w 0x12f426d83f50cba 0x127c442409f8bda 0x27c43b84210962 0xdcc2c083b50cba) (w 0x1abc3dc409f80ee 0x291c43b409f813e 0x2764233817702de 0xed404f848b0e4a)) (q (w 0x126c3ed410386e6 0x108443b81730236 0x119c08187b90832 0x313c392807313b2) (w 0x1dc04f848b170e 0x26e203bc373076a 0x27e07d80fd03d2 0x29b2081c1c112dd))) (q (q (w 0x1da064c13f0192 0x6c442407788b2 0x51e28283348237 0x135c53380df0a06) (w 0xce614c82ec83d3 0x17b2114cca50451 0x126e270887709da 0x7dc0e78d37001d)) (q (w 0x1abe25388848bdb 0x26e403b828310e9 0x27c43f80fb01fa 0x1de441803510a6) (w 0x27e38b87230915 0x1ddc438807710f9 0x4ba03bc16101fa 0x122c24d8887039e)))) (q (q (q (w 0x21ec62187170e46 0xd44298d1f01d2 0x1dc03083ad02c2 0x116407d80fd1372) (w 0x3dc3ed86af1106 0x1dc0f9887480ef 0x3ec07e89b91a3e 0x12fa03bc03510a6)) (q (w 0xd4303860104ee 0x9b461b819a825f 0x4f406e821505da 0x1dc0b2808f02c3) (w 0x66e01a8853027a 0x214c09e80771a5d 0x30dc4dc41f3806a 0x4f453385448507))) (q (q (w 0x164c1f6817a8937 0x140c5d482cf1762 0x46c43b816d066a 0xa0c13682ed0936) (w 0x19640cd81f301ba 0x214c09e807702ca 0x2f9203bc875006a 0x34206ecdc313be)) (q (w 0x3432068c46501ce 0x12f403e40e78382 0x14dc207407780ee 0x5ee0af840e80fb) (w 0x10d203bc07710e5 0x1164256419b88b2 0xa0e145864e83e7 0x2e320efc65503bd))))) (q (q (q (q (w 0x2c4ed44358a7e 0x126e6bd8465801e 0x6c468286751a7d 0x323225fc1b3035a) (w 0x86436b89bd177e 0x10a41d48a250876 0x10ec2238d8e8ceb 0x246a223c3a9144a)) (q (w 0x111a357c8830cde 0x1b5c4de8503012a 0x289421d82190852 0x10a433a85b50752) (w 0xf543b444478752 0x23468946758df6 0x12fa358c1ff000e 0x27aa25fc2190876))) (q (q (w 0xeb40f946bd8466 0x2444337887e8e7f 0xe543378d048e87 0xd8404a892c8eab) (w 0x1d7e223839906c6 0x3274512843b02f5 0x111c1e0836b08ee 0x5ee214875f097e)) (q (w 0xcbc0d3802f0da5 0x11dc0a982cf1526 0x101c214847f0c9e 0x11dc2e08c9d02f6) (w 0x12fc4f0836b15da 0xf04214875f088e 0x5ee1d483c70792 0x6940d181a70ea9)))) (q (q (q (w 0x140c5aa805b1906 0x5ec1d48a250876 0x10ec4e1405b8852 0x68e1d48a2502f7) (w 0xea4139843b1725 0x30bc1d441a5944a 0x68c22384290786 0x10a443d81a50783)) (q (w 0x6960d1805b0ebe 0x10ec1e082731725 0x10a451283a911fe 0x19bc0d1805b0ebe) (w 0x19bc3fe405b834a 0x68e08f816d102a 0x2caa0d2ca1d10e5 0x1ca429243c18736))) (q (q (w 0xe7a223c75b080f 0x19bc484447f80b6 0x16845d284bf90fa 0x1d0c23f84951776) (w 0x2c541d281a50d5e 0xd9423b8369185e 0x11de214805b08fa 0x11f6108820905b1)) (q (w 0x122a23fc50317dd 0x16843918bbb09b6 0x2f945d284590e2e 0x69423f83a5076a) (w 0x289424a8429097e 0x1d7e3a1805b073e 0x6cc0d681b10ea9 0x1da62878bea8eab)))))) (q (q (q (q (q (w 0x1d543b48c2f0ebd 0x289435784770852 0xef603983bc88ef 0xea23afca9d161e) (w 0x2e7c233447788ee 0x1db60b987ee8ed7 0x6923b8c4eb0de5 0x1d123b9c6af08b2)) (q (w 0x31bc19781a9192e 0xfa458a85b5175e 0x13445498d5d0a76 0x1d541d2816d0a06) (w 0x11dc02d8429144a 0x16346288dc28ef3 0x113c3b987788f13 0xed427e47738752))) (q (q (w 0x159c21a81a48f1f 0x14fc2c585a10be2 0x1c9c56383a90caa 0x12fc3b983b50916) (w 0x26f429b8bf10e86 0xea43aa805b09b6 0x10d61d28a250852 0x1240d187710241)) (q (w 0x2f41a9837706de 0xff4256848b0326 0x1c3c394860707f6 0x1d5c3ad854f14b6) (w 0x12fc29f858b03be 0x11ac3a185a1076a 0x357455e864b0826 0x1dcc32a84350a76)))) (q (q (q (w 0x11dc1d48a250eaa 0x6920d1c3a50852 0x14ec4d084130f0a 0x1e3c30084db0ef6) (w 0x2a6c5d187430a7e 0x1da43b9847700b6 0xe9421483a9144a 0x68e25f81a30c12)) (q (w 0xd743a4874d0af1 0xe441aa83b10ef6 0x77c300854b0c5a 0xdcc32a87750ed6) (w 0x1cc55a41df8a7e 0x2b1c6e185650b1a 0xdcc32a89a10e92 0x1e0c60b834086df))) (q (q (w 0x1fcc3e7861f020a 0x189c0c98277110a 0x1dec24984670c0e 0x153c1b786eb0e36) (w 0x19641b9853f03be 0x5dc3b985d50c72 0x289421483a902e6 0xbbc3a185a1097e)) (q (w 0x2c1455e864b034a 0x3574209846b08f6 0x12f428187790a76 0x11dc1d487550346) (w 0x4163578a250852 0x64e2818bf11379 0x12220d1c5c10659 0xe7a0d2c58d0eb2))))) (q (q (q (q (w 0x2f8202dc05b020a 0x116424941058856 0xcb60458de483bf 0x21dc42e8823100d) (w 0x1c641a1434180b6 0xe462e788e286df 0x24da1cfc5b50901 0x137a1d2c59707d2)) (q (w 0xadc3ef43a994b6 0xdfe0fc837e8853 0xff221ac2410bd1 0x1814277446b8d1a) (w 0x17d225fc45908ef 0xf1c26c454b887e 0x187e56d84f48c0b 0x14c2313c4e108f1))) (q (q (w 0x87401f462d892a 0x10c4246468d843e 0x1c662e4842a8d5f 0x13ca3a1c4e3090d) (w 0xed430f474d8e1e 0xb1c504461f8ba2 0xefe51d83be858f 0x21f21e0c35f0781)) (q (w 0x1d343c247559492 0x1b943c38b228eb3 0x1dae111840e8ed3 0x56a3b8c09515a9) (w 0x26a4243415b85ea 0x199c27b838a8ee7 0x1d0e08f87428eeb 0x14dc4de85350755)))) (q (q (q (w 0xd2415980648757 0x175a159c4ed060e 0x14d619d82f500b6 0x13ca263c60b098d) (w 0x19de2e983730cee 0xf8232dc5cd0cb5 0xd141a182350476 0x1de629f854c87c3)) (q (w 0x6ec6f5828b0bc1 0x704112477b8382 0xa8e15182ec8f0b 0x1dee3bd82150f0a) (w 0x7b417282970bc1 0x5922f0c77b0382 0x145c1728785844e 0x1dec0dd88f70bc2))) (q (q (w 0x37aa2f0c1c1044a 0xa2c1158d250436 0x16c18a82948ef7 0x1e4e2f0877a8f1f) (w 0xa2c16083111bd5 0x1e5614582ca8623 0xed43af47998622 0x326c60983d28ebf)) (q (w 0x235453681e90a06 0x23940b683350ebe 0x22bc0b2808f0036 0x24143c982e113ce) (w 0x39fc4868917094e 0x230c3cc81a903ae 0x44414587ef0622 0x7a632c8a07122a))))))) (q (q (q (q (q (q (w 0xb7c3c9cd510de1 0x17840f482a904da 0x34c415441e9940e 0x1e6413687928f33) (w 0x1e4e0f48a070bc2 0x9b41718d2f0de1 0x2abc48c479b940e 0x204446a814b173a)) (q (w 0x49c09e84a7011e 0x1fbc1748917044a 0x1e6c15482ab0222 0x2204461879303f2) (w 0x7a42f0891511ee 0x20f20f4c65900a2 0x33bc02882950532 0xa5647b826704da))) (q (q (w 0x2b7c14cca5b137d 0x8ac0f382df09be 0x137a3c9c25b1406 0xa660f38b890532) (w 0x1e6e14c808f12dd 0x1e4c3cd82df1aa1 0xa623c9c25b0352 0x8ac10d821d0b32)) (q (w 0x2a6c3c98deb03da 0x99c12d81e90bc2 0x16c503826d0de2 0x1dec3cc4295852a) (w 0xa662f082950552 0xc4421589891101 0xaac0f482ef0f1e 0x7e40f385e10552)))) (q (q (q (w 0x37aa188c2950532 0x2b7a3bdc2bf058a 0x129c2fc878f955e 0x79c188877b0fde) (w 0x230c14c81f903da 0xa5415482ab122e 0x4aa0f4c5e103d2 0x3ec07e86f1044a)) (q (w 0x224012429583d2 0x7a414a82a10462 0x7a40fb8a2a804b 0x116404f4025804a) (w 0x182c301409f988a 0x6a42e0874483d3 0xd438c890e852b 0x2ac448a429990d2))) (q (q (w 0x241c54d83130b96 0x1786257891a8623 0x76670681d91325 0x33fa18fc31f16c5) (w 0x107c26241fd83fa 0x171e20985c6898b 0x8ac2fcc2490ff1 0x2382301c267050a)) (q (w 0x148c46547199486 0x1ec2291c8e71172 0xfc424747458942 0xfc626f89d9080a) (w 0x148a0efc37303bd 0x28e2247c8e70e32 0x138c1c5408b8116 0x188c22d88e48a47))))) (q (q (q (q (w 0x188e21183fe88b7 0x8bc522802b032d 0x37c4598477b812a 0x196425084590a3a) (w 0xb9456682588f27 0x146628c86168f37 0x323404a83db0e5e 0x336436b4617897a)) (q (w 0x1e8e01a8b7f10ce 0x9425cc4b90dad 0xd943cb810b0f46 0x121c6c783d51352) (w 0x5cc08b8b2d0172 0x25425e861713ce 0x323403b81450c72 0x1e8e2c089c3075a))) (q (q (w 0x2f1c0eb8abf04b1 0xfb411781ed05c6 0x363c1ea81c11306 0x25409e8a01119e) (w 0x1e9e4f38b2d1386 0x1e9c369823f10b5 0x25401a89e7165a 0x1cbc1968518847f)) (q (w 0x16043d1823f07b6 0x32340a28639012a 0x234c19683da8a33 0x2802397c095047e) (w 0x216c4f3896f0382 0x1cbc0628d6507b6 0x25ba397c095006a 0xd8467247a381ce)))) (q (q (q (w 0x2dfc3d3ccd90706 0xf0c1ed89e70f46 0x51431c8095018a 0x1ea625e89c3191a) (w 0x196032823b0565 0x1cac00a86ef0d52 0x4d43f6848704d6 0x281c4f38173022e)) (q (w 0x23c441f88970c2e 0x196401a87a910ca 0xc1c0a28639012a 0x1cbc4e183ad00ee) (w 0xf6c3d142b38a32 0xacc3e487b7018a 0x31604a80350a32 0xace04a830f07b5))) (q (q (w 0xeb432189b10959 0x743bb860908b2 0x2dfc06680c1090a 0x2a6c5cc885b0286) (w 0x218421b8869069a 0x1e8c08b85390a6e 0x196401a82b313ce 0x10ec2198639012a)) (q (w 0x9ac09b8c348a33 0x14de04a83db13ce 0xb8c12c81d7178d 0x260c11786d303da) (w 0x2541ed89e70382 0x33c43345378a6e 0x1e6a067c7b710ca 0x7dc04581cf0542)))))) (q (q (q (q (q (w 0x185e503877b0272 0x146429b800d019e 0xd406284130876 0x1dc1838145012a) (w 0x3404a8616818b 0x741b68680819f 0x25fc26980e90e2a 0x4ec1e480e30ece)) (q (w 0x219c60c82410aea 0x10ec06787b710ca 0x136c03b80350826 0x336436b80ce81c7) (w 0x38c646832d10b6 0x38e26d8035000e 0xf6c29b843b047d 0x3062071c09501c6))) (q (q (w 0x1e8c219843b0512 0x38c2c082b30e5e 0x25401a80c509da 0x28b2062c1450c72) (w 0x33c21d8741199e 0xf6c159816d0ff6 0x18e404a803501fa 0x2d52067c179018a)) (q (w 0x14dc6c7843b0202 0x1e8c09e81350dea 0x279c0b687fb140e 0xd431c80c5019e) (w 0x12e2062c179012a 0x2d541ea80b906ca 0x4d429b8d8f04d6 0x5cc4f387a3027a)))) (q (q (q (w 0xfac58240cf812a 0x13446f48add04b2 0x1b4c68b87710a06 0x240e08b7f045e) (w 0x38e04a816d13ce 0x14e44ab86090909 0x1f449d843b086e 0x12b41b68725191a)) (q (w 0x11641d682b7191e 0x743bb886b17ae 0x54406680c110b6 0x21b443480e304d6) (w 0xd406788610fb2 0x2540b980770cb2 0x1dda03ec9e7022e 0x279c03e800700be))) (q (q (w 0x9ba02fc2a7012a 0x17a03ec13903ee 0x22a02fc179018a 0xf6c09c81f7194e) (w 0x254121408b812a 0x25fc2e389c28183 0x7470f80c10cb2 0x3a407b808b10ba)) (q (w 0x15a045c05f006a 0x17bc12c4057800e 0x1dc40e985970356 0x8bc3698d171aca) (w 0x240e08b7f178e 0x15c54d886b0036 0x196401a811102ce 0x219a060c09513ce))))) (q (q (q (q (w 0xadc32885590b6a 0x1e4c270886b10da 0x704369886310d2 0x5540a9826b10b6) (w 0x1f6409281230252 0x1dc00e80c10316 0x1edc42e809513ce 0xb8c5e340c1806a)) (q (w 0x62c0e089830222 0x281c09a812704d6 0x25404589e70182 0x17e32c805100be) (w 0x22e38280af1659 0x1fec42d8e1f0575 0x7046868d811a76 0x34ea060c117006a))) (q (q (w 0x31632c803500e2 0x11e4398877308ad 0xa2c3d18d4914aa 0x360c1658143051e) (w 0x45c32c8bc70ee2 0x2544f383ad0182 0xf1c0a140cd8012 0x360c30a40cf8d62)) (q (w 0x33445c88cb11ce 0x45c067813d05c6 0x30406280090462 0xdb404a89e7075a) (w 0x2bc12a89c3191a 0x5bc0bb8b35048e 0x254045816902ea 0x1dda045c2a713ce)))) (q (q (q (w 0x8bc0e080c1075a 0x5dc0b781690116 0x25402f82a713ce 0x136c2d081a480bf) (w 0x2e7445a864f1c22 0xa3c29f88b3094e 0x52c03b88ab0fbe 0x14422c82ab0222)) (q (w 0xb8c17088b1178e 0x20040e0823103c6 0x4d409388a304d6 0x197432c8117027a) (w 0x1e8c45688a11152 0x59402f803510ae 0x17cc6b7853a8117 0x3061b283611776))) (q (q (w 0x296c1a48235025d 0x16343ae87570dde 0x34422c80c10b42 0x2094453865d1146) (w 0x14fc17782ab1142 0x78c10688ad1162 0x1ef408880770446 0x11cc1d581c30106)) (q (w 0x6c4e2805102da 0x23c1c286591166 0x299c5dc81dd03b6 0x22a419c8a71042a) (w 0x9b405985451156 0xd402f8857026a 0xb3c4c58bb0818b 0x11cc1d580c51752)))))))) (q (q (q (q (q (q (w 0x7740ed89c502da 0x8544598bb90036 0x29c4028833914ce 0x4d41368545070a) (w 0x1964045808f104e 0xd402f88571152 0xd402f8857140e 0x3ec03e88268117)) (q (w 0x17c42b808b01fa 0x385c678405f806a 0x10441f4840e80fb 0x1440bc8a228117) (w 0x3365108050818b 0x33e0bc83f900a1 0xb04678829d1479 0x38e1298ba1057a))) (q (q (w 0x33c407182951441 0x2e8415e82c100a2 0x36246d840e384a6 0x38c5d080cd02a3) (w 0x16d416d41a584a6 0x1f454d80511442 0x6940d581a91496 0x1f20d2c2531742)) (q (w 0x2e840d586d10b6a 0xe6c58141c384a6 0x2e842bf836114a2 0x5440a4843b181a) (w 0x6142fa821f0386 0x38c50481a50876 0x3141298ba1019e 0x38e5118050819f)))) (q (q (q (w 0x309c5dc82bd1411 0xdd417d89f10a2e 0x31406780cd062a 0x33e21d8218818b) (w 0x21d2062c1790189 0x21f443988830fd2 0x9844c6415190fe 0xdac5288d5c834b)) (q (w 0x8fe18e8c3083a7 0x592121c49f08f1 0xa26047826181fa 0x155472f429d827a) (w 0x8e609c8238854f 0x2faa15ec6670c65 0x19a418042db8a12 0x7be0f786cc8603))) (q (q (w 0x189a196c6710d5d 0xe841e043e98cce 0xf062e686228743 0x17a1f5cb8700bd) (w 0x172c51f43f9942a 0x6e336801a88af 0x322182c3f30609 0xd441140c9801a)) (q (w 0x1186337846087e7 0x131a242c68d0955 0x86455f44b98cc6 0x12064f88480898f) (w 0x179a269c52100bd 0x364c02f4509806a 0xd3e332834e8a33 0x1cda08dc05b0235))))) (q (q (q (q (w 0x64435f45218b9a 0x14d601a85348a6f 0x17a0e1c1a90385 0x25461a45759a16) (w 0x179e33186568b8f 0x17b230bc6731759 0xd5c06145ed8272 0x188e2e887588187)) (q (w 0xc2a05fc663017d 0x19bc036428d851a 0x3060608bb080db 0xc2e19d805b0689) (w 0xcca19dc5d11281 0x19c429043338cd6 0x189e0a08ab68a43 0x17b2319c6710cb5))) (q (q (w 0x87c53d45ed8112 0x3d607a8d2e843f 0x67618e83190339 0x1032095c1410255) (w 0x328232bc92f1872 0x7641e885970152 0x20f419481ff0386 0xbec525859b050a)) (q (w 0x2a6c6d78cf10582 0x3141fa82531a66 0x38c47f80a9819a 0x19b446f80a8818b) (w 0x5e406280e300a2 0x2a6037845680a3 0x31627584e70d8d 0x11ac1ff8e69116d)))) (q (q (q (w 0x388c3ba8e52819b 0x1d3473740e38a62 0x14c46da84048387 0xb06555873483b3) (w 0x3242058c0b10ff1 0x383c2f842c18582 0x29f42db83a50bea 0x1f6415b886a85f7)) (q (w 0xbee17d8ba28653 0xffe19d8c510801 0x21b2235c4e11169 0x13ae51987fb060e) (w 0x17e2235c46b1145 0x174c48445b7849e 0xdcc23345f99166 0x135c66684d88cb7))) (q (q (w 0x198e17b86b489b3 0x88c207839b157d 0x2ac44c98e0d0b6a 0xa9c2cf466590f6) (w 0x10ec37d42a78b2e 0x4ec09b89b88cd3 0x1f6c25088728cd7 0x14c43ba87fd02ce)) (q (w 0x26e2336c07700b6 0x19b2078c0f501e2 0x3d62c084130d46 0x25420683b313f5) (w 0x132463a818a8cdb 0x221c4bf80af0c4a 0x3d4016802b0da6 0x21dc43f89e713a2)))))) (q (w 0x25466289b90cda 0x133c54586d28cdf 0x33144dc866f027a 0x3d402e466f812a) (w 0x2a4c34c88770316 0xac43f86d3015e 0x3c430289d10766 0x17604a887b13ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(7,1026919682631073931),(8,1026919682631073939),(9,657604719695413264),(13,8993579105),(14,12886425686),(16,65288783413194361027068039),(17,7969894269181756645524),(18,16107659376),(20,114363102478471),(21,11812397191),(26,516155),(29,84671388975201),(30,113262583144512),(31,129205234262192),(40,193),(41,30225912763214154443350056),(42,606657118029074885454175879307),(43,13892804747),(44,11812520075),(45,1572993),(46,542281213450343150753355456576),(47,639039),(50,16071121453316716805984916290944938730044289682342652588204038),(52,85837127803408787347546131),(54,626464155263088733883162148920),(55,3288653839),(56,131950388969569),(59,12885426239),(61,15705161839),(62,8634103149477773050028),(66,123708951314577),(69,113813212414094),(72,113809789468807),(78,82215848109282772222312456),(79,34760011924706101771714630),(82,102814740168824),(84,108203325476538536287412239),(85,138553565651058),(88,9335079442970366541992),(91,58654781710054496814330220753939873821),(92,128657693171867),(95,940910600227007776968172994620),(96,76473265998786909582000271),(97,2332724718724998253256490438705158),(98,122407429003680743806222365),(99,846779544618852486),(100,8634062628076712550547),(102,100953939995893229433774094),(103,132506520920271),(104,4422090234580950779851825938088083),(109,25942769225122153660684405521167855167062856146970),(110,284757342233196325944519417870),(111,103366643630214),(112,1085497267870630055),(113,623968933515183348726629007422),(115,102815545606286),(120,66195772867263716568154176),(121,9298023790046486437952),(128,9298244509316631060680),(129,129205166784647),(130,4722861914566945079344),(131,82209907568657337390530567),(132,37782510927659966860230685),(133,114852565058373786924490781),(136,12416393279),(137,102816753819818),(138,113262180819002),(140,132505044328583),(141,105562109648960),(144,163425615864559321056148537350),(149,120409074057355),(151,61479127529774408629106222923300225042),(163,623989790031632255904053100716),(164,9298244509314483323048),(165,8412557572458780344462),(168,13651644576717525745714),(173,38688024570136484945043482),(176,986391134342340742),(189,132506252337354),(190,163425616528745694349412614150),(198,80273610948643),(201,76473450479740095162982606),(203,91819019944070),(204,94018043199622),(205,316947410733069348378386087962),(206,1139535512979595432),(208,14905419600110310195234),(209,1139543211641249949),(210,72846193360505497414140073),(211,99515601338502),(218,8855301948225745158288),(220,161630893957126),(222,132502493708423),(223,911194596387658596399815712833),(225,2596428236965552770745464290156558),(231,11409891470),(232,1139543209359646889),(233,72846193360509895997751472),(236,5111677298569826727292963880894526),(239,103367400792108542871592982),(240,1589803657770385434),(243,16108044399),(244,13651153631026661310514),(245,1342130966025822218),(247,16174653579),(249,12765664862997775466522),(250,8855121769051915493463),(254,129205234262155),(255,1053944578930204810),(261,19084645202558366046650584384985904132629327306831293183229986),(262,129205167079578),(265,1026919682966642856),(267,128107064975536),(268,16175112400),(271,1135037413930401981),(274,1080966725309087856),(276,623979815212848658414684045454),(284,102814740168732),(287,9334903784443024310386),(289,12987084355170791555159),(290,1008905284121591897),(293,594282250702234285640896348302),(296,1053956124741550215),(299,123157785288762),(304,10335928455),(305,1378133375302656018),(306,1053957225595887754),(308,1237130),(309,80273879416966),(311,102815746965655),(313,9335137994165448188104),(317,37782510941179012280967216),(318,1080980472493310064),(319,38689869460746876731506730),(320,126034796609696959604080660),(321,1139544860908789941),(322,16174629033),(324,1261703),(326,76171181617873052548710456),(328,8892384600202501554342),(329,128656685809775),(330,139104395591853),(332,15238064549460066582641),(334,14698373255),(335,101167016517782),(337,102815747072154),(338,129207247683771),(339,1058470170803470504),(345,15772278935),(348,623987673341045829434878722110),(349,29319808829433625991946266),(350,1585335794821431325),(352,8670987648019868377257),(353,981850695974756381),(355,1085473625686319257),(356,869296444452053106),(359,120960977641619),(361,61484137322088339470216040594304098331),(362,1414163272303001642),(363,1414163272303001626),(364,1414163272302936090),(365,139104395944141),(366,1414162721943142426),(381,626470506330030860124707995828),(384,1441220604597854264),(386,15906595021),(388,190773858254910),(389,1441187619047702576),(390,2515266397298923014271456770277404),(391,15772278923),(392,139099630354543),(393,15704408175),(399,139100771729565),(400,1053955575388168256),(402,563010430923399216),(403,14698537107),(404,837753097937174585),(406,1585329197751697425),(408,113262583472192),(409,4464621029226359275576),(411,13651113095330339184727),(412,102816753729690),(413,13355924648408021327914),(414,119860592762970),(416,792349332072929274772731707448),(421,9335137990317962666160),(422,1135039063264977035),(423,309519165923766794971811274812),(429,1427404240209083502869363181046295735891935266),(430,14499591248083033849922),(439,4722861914566945112120),(440,648580475593957425),(442,139104395731117),(445,227057741971515),(446,9334894760749350076550),(447,96722736381128480890798136),(453,4722861932161144586302),(455,8855419053355559501905),(456,1053965465556934752),(458,98967590600824),(459,109412398870107956041179215),(462,111225640025575109828288529),(463,76473450479740094089068732),(464,1053970420540760265),(466,8707921672962785812686),(468,203967997788222),(469,76473118406819921463394440),(478,10066550799),(479,856725237389638869256472363034),(480,12322933991431280402446),(482,1139539913509396685),(488,1139543212648112304),(492,13355938164155175641165),(493,10134601866),(496,64474048483590812123112581257295577105),(497,8043645193034236928064),(498,932356733631840395),(499,126941195970631135958482956),(500,1585335794821455960),(501,27808651527893742229381134),(503,1135006073687965813),(504,4442229027421500668231014859390998),(505,11806492703664504242205),(508,3579064705553996587022),(509,12322920481182758551622),(510,12322920481182758551566),(511,2231330005192131061817913163202574),(512,12322920480632667160590),(514,4722861932161144651838),(515,15827788350986566361114),(516,936859786455957582),(517,8855301932278463569979),(523,900821640501395593),(530,15975673079436241494042),(532,7600743172037384085561),(533,227057741971518),(538,911162558709727166455712587793),(539,1026944424327389391),(546,1139543212648104124),(547,13392818133256905547802),(548,8265006121922577236118),(549,13577348635934797389872),(550,129207784661131),(552,128656685858927),(555,13208413754460270542886),(557,1080987069696835665),(560,11806461178467313852433),(562,1026919682631073934),(563,1540279456911474758),(564,8892389113699277291697),(565,9298140911124588765262),(566,10537074704),(567,1585337444088873040),(569,76169411027718040785748122),(571,38689906390267669997142066),(572,1585337444088905816),(574,1414190210337841178),(575,76473192180282118280691916),(576,1139540462124204220),(577,1585329197751664657),(578,129207784399021),(579,1558296054712582170),(580,1558296054712647706),(581,1558296054712647754),(582,1585337444088905808),(583,70730425570638329830326294),(584,1540279456911376406),(585,1540278906820018198),(589,8892389114796842483854),(597,129758144512187),(598,1558295504352788506),(600,272373408220917990300324544582),(601,1026944424662892697),(602,9298244509315355771048),(603,316950432973831408656149200956),(604,37783396492986989851140125),(605,1427416492866838577285530810368229975433691198),(607,316947713149072757566067949618),(608,29319845722916825541869616),(609,37783396492997435614281784),(610,36574175471427284128694297),(611,132506990543048),(613,139104060145844),(617,299615645461891783584133873686),(620,120410080493714),(622,237503102435390),(623,230906032668734),(629,1135009371148263485),(631,228707009413182),(633,235304079179838),(634,233105055924286),(636,15704383574),(638,35063091961364546388115530),(639,6775141881294957427093696311558214),(640,7708172398800220013494626989596701),(643,139102919286941),(644,4058720581118044012573),(650,1139536064882999453),(651,1026923531391565992),(652,34155954870290006558629910),(653,13892796563),(654,316947410253454002462005059606),(655,871585957584304634250622935127),(656,4169401058206027399182),(657,38689684948263546695172125),(658,12765628834750780792858),(659,38690238400125353480118301),(661,12322920488329584156742),(662,36573585126059736195104793),(663,272379151024434571454303518762),(664,4722861932160876150846),(665,4612194984016132833342),(666,495431697098473501),(667,32040223802813787805122570),(670,38689869460746876463071270),(672,1026919682631073959),(673,15637995687),(674,12550865043),(677,1085497266461343889),(678,38689906390267671071047742),(684,36574175471427282584936465),(686,29319845686888028321480733),(693,8412701699739739078795),(694,9298240006267967209642),(697,37222805957337297256416767353769615374),(698,2332742054721546701964535277076506),(699,4464634545523806371902),(700,59822521210098784988871188381136650310),(701,37783396492997435882717244),(702,27808651491857247890653213),(703,15638003880),(707,10536927256),(708,63145347830456800377835441619514777626),(717,16174620811),(718,13356510122957722959914),(725,114852565094406981922807837),(726,4464607515128942428222),(727,13429734148749316948012),(728,307042076882487431396084695084),(729,123159127646304),(731,1085492866602918065),(733,129205166882963),(737,1080994218401956012),(738,4612194984014522073136),(739,1053962173464789126),(747,4722861914566945112112),(748,940873120095311663271275798588),(750,7651336297),(752,62678673072153),(753,4722861911817964568602),(755,37783396492990289057349692),(758,125356876398731),(764,13825409135),(765,131951731302511),(767,623989487689213115941758943292),(769,8892357567059395428518),(776,927820695726858321),(778,34759975017706604842237978),(779,279807698175818435469571981360),(781,297140974714950986839901093940),(782,103371200875429273300230166),(783,38689611206323248063561770),(785,316944992623171196288982704190),(786,130307833077937),(787,120409073770635),(790,8006463449221898567742),(793,508960090113040446),(799,871585958027251676400141205601),(803,38690090835187110823575608),(811,8744783628215493673102),(813,12618036865563303231567),(815,38689205310399632647012426),(816,11812552719),(817,38690238400125902631952432),(818,626470506330021843029110292544),(820,1085491219147350155),(821,986393881913376832),(822,986404330831208583),(823,4746638510588564811817550538162240),(826,70730204164734479723012267),(827,38689426653311919024750614),(828,6863017556718577172626),(829,14499438098204019736582),(830,14647012050793696149510),(831,16175112385),(833,15089733908562725388294),(834,15089887040847405711394),(835,83571004719193),(836,138552290541679),(837,8634071641874446803144),(839,3547451),(840,648581026087968817),(842,3481873),(843,3547409),(844,8412728729038447321295),(845,10537025560),(847,3547417),(848,309519770497379584727128293438),(849,128655746261056),(850,3416349),(851,3514653),(852,3547421),(853,14499591230488700059682),(854,277331515939561726010775109666),(857,3186983),(859,981853445089402973),(861,3219763),(862,13892927537),(864,3350827),(865,12952944736),(866,8412701688745696755869),(867,14942313105852063088706),(868,128657491091546),(869,837768498281513018),(871,129205167079563),(873,1053944578527314058),(874,698133817538314330),(875,1085491220020134095),(877,14020088512500852293692),(878,113813010907271),(879,80273610948709),(880,80273610948710),(881,80273610948722),(887,3547457),(888,1080944184179867760),(889,2028448957264014187361744988487686),(890,702641815480746012),(891,1139543212648317130),(892,80273610948728),(893,114363102224523),(894,131953878491194),(895,15839617226),(896,1053922586415644778),(898,11812429963),(899,3023183),(902,316945898874759999148809240590),(903,3514703),(905,11141234737),(906,3383639),(908,1053965465825337440),(910,3514711),(912,2842945),(913,3416411),(916,3514715),(918,3121505),(922,129205167005838),(924,8657977441),(925,4612181467718820233278),(927,12766061192959392145434),(928,132505044336774),(929,12765583798203610259485),(930,5608458770086332391440),(931,3449191),(932,3481959),(937,13651153631026661179442),(938,108205944950231299500064832),(943,371416772350995155627658633295),(944,277331515939597768003812868140),(946,6368958896100940945220405467365416),(948,1020135437826175646525613916185),(949,936862535235543211),(950,131956495745048),(951,109412615340170),(954,4612181467718081822749),(955,113813010628742),(956,316947713149072766363234877502),(960,113811265994897),(962,94019452616854),(964,18279075707230089495713284512075300878),(965,316932297389292601654705995802),(966,72846451592393534550802496),(967,9335133493863080468652),(970,864795044720476312),(972,6936818042713054429334),(977,129205166850190),(978,3383667),(979,623989789920902258463635366022),(982,316947410474810426097557692478),(983,1085481873164558536),(985,8892384605701536342214),(986,981870489063276637),(1000,129204428611723),(1003,684627416971264024),(1012,111829881547431942942285874),(1037,837749804301860922),(1043,927821796849270862),(1044,1058448727105159302),(1045,14020088508102268911676),(1047,981864992377716826),(1051,38689574245281106435366974),(1060,2454431560583041301546289728946210),(1064,1135006073687965820),(1068,131956428628064),(1168,1058466322848489614),(1169,100949475365906288218857546),(1170,16107815023),(1172,1612349146718330947),(1173,1612349146718330915),(1175,113813011112078),(1176,3383655),(1177,123152886472800),(1179,8707921672962785788108),(1180,1080987066072694873),(1181,3449209),(1182,3088705),(1183,3088753),(1187,30225396254380090508771338),(1196,3383611),(1200,1058448727910523015),(1204,1058466873409683663),(1207,129205166981262),(1208,2515288693821595256373964144181282),(1209,8855419025868775497821),(1215,13893189830),(1216,986399381686542483),(1217,113810863341703),(1219,990912328102273181),(1222,8892375604000980631728),(1224,8154325639884241059904),(1225,1139543212648366288),(1226,1085497268139466959),(1227,80273610948694),(1228,11806492703664571375664),(1229,3514721),(1232,3481935),(1236,3383643),(1237,4868360204402791544166196729479310),(1238,3416379),(1239,1085481323139809415),(1244,864771402066083904),(1245,1008886590141939808),(1246,1139536065151606984),(1249,13960339658),(1253,3122240455364105195389349438561857214248787978),(1254,7084252354570109820987),(1257,8707854100274663620672),(1259,16980418780),(1260,3449175),(1265,2892119),(1266,3416445),(1267,13892796566),(1269,13892976810),(1270,98967590600790),(1273,11409744014),(1276,120409073827982),(1279,1053947873639292992),(1280,102814740168794),(1282,10335993995),(1283,12550586507),(1284,132504104698040),(1285,309519165923789313520106438673),(1286,11806479223652350410805),(1288,3383631),(1291,2842967),(1292,34760011924706101771681818),(1301,11476852874),(1303,123709756661965),(1304,119853613244499),(1306,837755299443515453),(1307,837755300248821821),(1316,13208413754460270772294),(1318,103366643851434),(1321,3481969),(1322,1135030266030686301),(1324,1080987070167130256),(1325,3449203),(1326,8634058125027579117706),(1327,3383659),(1331,102816753819802),(1332,842272647530389658),(1333,76171219020309195453202601),(1334,8634062630277010899082),(1336,103366643630227),(1339,132506990542993),(1340,98416089751690),(1343,113643749955256794804297784),(1344,3416435),(1347,14698537099),(1350,8356979211188603014423044617273392),(1354,1085492868750647503),(1355,11409670279),(1357,227),(1360,129207784136843),(1361,869298644482064504),(1362,15771943051),(1363,1058466322848465038),(1364,72846488503903778604712080),(1366,8855301946026721869968),(1367,1139542662825058485),(1368,1139543212648317098),(1372,129205167063182),(1376,12765709902292852490266),(1377,9335079442422691348680),(1379,3481963),(1380,139104060407989),(1382,12684992654),(1383,102815948218510),(1384,8302025741649512562840),(1385,1053944578527420558),(1387,3416427),(1392,7084401006900703273116),(1393,1085497267669557424),(1395,105565532823704),(1399,113643749955257344492765209),(1400,990912329109119178),(1404,11812544654),(1410,1139544861244612796),(1415,284757342233196325944452268058),(1416,108202919603130170765598758),(1417,2028466290842674116885172300431366),(1418,8634067138824709456076),(1420,120409141239986),(1422,13356005721448725102666),(1423,316945899096161463729109155910),(1424,132505110650929),(1425,7626978365443625745080110658600985),(1428,134702725243050),(1429,8634058125577939419334),(1430,114363102093451),(1432,38689205310399632647012378),(1434,11342585998),(1436,1139539913509298381),(1437,102266662445211),(1445,113809789468811),(1446,114859759342597481028894773),(1449,9335151511563212128460),(1451,114363102478536),(1452,2535600816705940878209742134288410),(1456,129206576603341),(1458,1252084810592174086),(1460,102816350814342),(1463,106115422896285),(1465,36574286084320138648584217),(1466,15234949258),(1470,282280554205720108030715330578),(1471,981886983818403975),(1479,132505111232621),(1482,284758551638698843234070356047),(1484,76171182131347190535807180),(1486,309521584070549424159477661725),(1488,16175112368),(1489,76473450479738995181469900),(1490,284758853980834210783664201807),(1491,111829918476953286232129607),(1495,1139543212648267957),(1496,139104060408020),(1497,103366642786331),(1498,1062978719844114637),(1499,11806713414681264357435),(1500,1026919682631098536),(1501,139104060408025),(1503,132506990485703),(1504,132506990485680),(1505,62481261175213735669967576915233112137),(1507,12349489287),(1508,130305953980587),(1509,120960977551517),(1511,1085496717980950733),(1513,1585329197751664719),(1515,102264782659642),(1516,842270998061596815),(1517,1139543212648243401),(1518,1085497267132694729),(1519,9335061411529963667552),(1521,120960977633482),(1522,103367400792108542938767439),(1524,1139531666702368973),(1526,8634062628074497917066),(1527,8634067138824843673804),(1532,1441220604597854256),(1533,1585329197751697487),(1538,1139543212648366256),(1540,8412701700842472407194),(1541,4611978784841981575194),(1543,9298240006267967594703),(1544,119310971953354),(1548,8043618171438351753274),(1549,986391134543888539),(1560,98967590600818),(1562,8634058125023820988550),(1569,12618090910408166268950),(1570,12618090910408166268998),(1571,309521584070535900716010537016),(1572,27808651550416138681237526),(1574,1139534415481241717),(1577,1062978719373934731),(1578,927820695726727249),(1579,9335137992516986142927),(1582,309521584070553927758970847288),(1584,129758144315531),(1588,851283146058317978),(1589,102816485294234),(1590,8892398110452433166478),(1592,13651153631026661310546),(1595,11812347947),(1596,132502560841870),(1597,129205234262170),(1601,120960977551507),(1602,1053944579198648486),(1603,132502292406414),(1604,129205234262173),(1605,1139513522210095258),(1606,13960339654),(1608,8670987648019868377226),(1612,103366643761299),(1617,9298023808193931870364),(1618,9298023808193931911324),(1622,8892339547161784156304),(1627,10134568984),(1631,1080926589241925649),(1632,12322906976431257542726),(1633,1878064273109434418),(1634,120410684416142),(1635,10134569046),(1637,1053941280395296874),(1639,9298244509316563935374),(1642,15637995654),(1645,62267059155462897364172935),(1646,111225898279992691517685777),(1649,132506923581613),(1650,623989789920938291659305222299),(1652,97314429992976),(1654,103366643785875),(1662,102815814008966),(1665,103366643810477),(1666,864790096045736000),(1670,842264949606695046),(1675,837764649587949706),(1676,67705454253615875944579134),(1680,67706708771822276411113530),(1683,842271547750310030),(1685,101716235460750),(1689,16980517037),(1690,139103993348269),(1691,102815948292238),(1693,1008891537675518010),(1695,1008905284121591904),(1697,927820696129380433),(1700,9335151511563211866284),(1702,1058448726903865479),(1703,113809252499590),(1704,11409866887),(1705,8633913992795328405639),(1706,76171219011303095710089382),(1708,702630268997738589),(1709,316945899465109856002182201358),(1710,8892357587952868196564),(1711,1139544862318485692),(1714,1058466322915647630),(1717,15385080012813585956906),(1718,98967590600806),(1720,5608467799828595417175),(1722,13288669319),(1723,123155503849561),(1724,123155503587415),(1728,120407731691654),(1729,15033630809),(1730,927825092632322126),(1731,1008889887065841751),(1733,105559626555456),(1734,15637749902),(1735,8634058125027780444298),(1738,9335156008563756302517),(1740,1080994218401956011),(1741,1139534415481356435),(1742,284755528844466903999616098330),(1743,10334953487),(1747,108203104102101054196080678),(1748,8670996655768945770638),(1749,515045623493168444301780860954),(1753,9298086833846011830353),(1756,1067481767030948006),(1758,130305752514731),(1759,16174629009),(1761,12322888959833724805134),(1765,122408351372412926619615298),(1766,96768231587979),(1768,13356212885382383886410),(1770,1139543212647948381),(1773,15680227917992938979370),(1774,20771215915288153484462596383238602758),(1777,13892976775),(1780,8892389113150192607367),(1785,13577312602188029632529),(1796,13872496542763753201720),(1798,1139543212648169648),(1800,139104060121269),(1804,15200680128819680215100),(1806,1080925489059192903),(1807,837753100084912186),(1816,684603224963620951),(1818,14020660473500275490876),(1819,129207784562827),(1830,134702658117778),(1832,8855328947281171587153),(1846,111225787635561995961163824),(1849,1053925883809448025)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2441721 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3d602e813d04a1 0xbf40f181e10919 0x1a64443823110ee 0x2b0c209802f09b6) (w 0x35945538969125e 0x21ec02d80f5078e 0x4f44298117012a 0x17602e81290ffa)) (q (w 0x174335851b1371 0x2d4c2e2888680bb 0x10dc21d847b1102 0x8cc264887f0cde) (w 0xac4bf808b154e 0x1dc4f380f1005a 0x26e4336841310f6 0xae02e8095198a))) (q (q (w 0x2a6c1978b051731 0x10cc12c847b0356 0x22e43d8de9086e 0x75c072862d0045) (w 0x296412c85cb0356 0x104c03b805b1102 0x1bfa011c87710fa 0x22c0c580230bde)) (q (w 0x8bc3698d17015e 0x19b44978411005e 0x19ac09d805d099e 0x25409e81370252) (w 0x8c2b5802a8047 0x21f2011c09510f6 0x1dba015c8810b96 0x92a02ec96f026a)))) (q (q (q (w 0x2cec154408b812a 0x88412c81ab03ae 0x279c057808b03e2 0x19540ad408b80a2) (w 0x3c6201846881cb 0x22ba07ac7b51239 0x14400e415b9c3a 0x2f4c4f1865a803b)) (q (w 0x13c101853683c3 0x36a110c2d705aa 0x172c1b840db871a 0xb562e588ee8497) (w 0xff21b8c5d30fbd 0x14fc524438d876a 0x86412c43b386e6 0x26f21fec1ad0362))) (q (q (w 0xc22201c5111016 0xc2602d83bf0642 0x1b82190c4a70ed1 0x37cc3e643bf8766) (w 0x243a219c883122a 0x10de30f88c1097e 0x11a640a85771019 0x340a21ac4230869)) (q (w 0x6bc265421d843a 0x87618e821d063a 0x11640cd8bb308ed 0xadc02887fc88ef) (w 0xa0e1478282897f 0x81c05a827516f9 0x53c0a68343068a 0x178a05ac6a90dde))))) (q (q (q (q (w 0x20520a6c11f05ea 0x12fc3e9427588da 0x1e5c36d87ce88db 0x1f3422c848b1352) (w 0xc1c27687bf076a 0xf7c2c544bf8f72 0x7142b044c987ae 0x14fc43141c58396)) (q (w 0x127c29841cb90ca 0x133e24f84ba8997 0x2e8a29bcb2d1695 0x1bca2b0c5b5176a) (w 0x115419d804f06ee 0x1004264838908be 0xe3441b853f0a4a 0x13d456389a1076a))) (q (q (w 0xd22027c4f30e52 0x35243e382ef0482 0xadc577860902ee 0x1e44376887d00b6) (w 0x1c3c1c643778baa 0x163c2fb875b0826 0x143406085a10b86 0x78c11181dd06ca)) (q (w 0x322c17682cb01a2 0x1a1c5738b9d1216 0x20340b9865d10fa 0x1514155826d02da) (w 0x12f4483816500e6 0x16ec481805f076a 0x242401a8863026a 0x140c5f4847e81a3)))) (q (q (q (w 0x29b4145833508c6 0x34446881611632 0x4d413681650b76 0x17c1fa86e10a8a) (w 0xd4431816d140e 0x78c2ce85f081a3 0x6f411880410746 0x24141b685671aea)) (q (w 0xadc1bb86150c6e 0x197443e805b0d0e 0x241c0bb81730fd6 0x24ec3938ac70e52) (w 0x59408b84ad0e4a 0xed445f81c11462 0x240c02f829d11a2 0x874068808f0f46))) (q (q (w 0x586484803510c6 0x196276830700c9 0x1aa403281611215 0xed4256872b0dde) (w 0x23445188903022e 0x23c14e87a302ca 0x5b440680d1002a 0x225447681770f8e)) (q (w 0x17c43e805b1076 0x218c0b987eb117e 0x3841174065806a 0x586210853081a3) (w 0x8c43a83e31431 0x128408b888306da 0xdde439816f0fb6 0xddc20780ad1ae9)))))) (q (q (q (q (q (w 0x5a4048817710ee 0x1444dc808101fa 0x14412889b8815b 0x24607e809086ef) (w 0x2b044e94389822e 0x22042098664871b 0xfa4241846f110e 0x12841c689a90e62)) (q (w 0x5b40aa87db10ee 0x279c0a1816702a6 0xeb43dc805b01fa 0x7044c185930b2a) (w 0x26e41e388750712 0x1e321c6c37700a2 0x220a1d1c4db09c2 0x84c25083a31432))) (q (q (w 0x5b412787db10ee 0xdb40a1808b02ce 0x3f44bf89c313ce 0x704117898310f6) (w 0x14443a89b90126 0x144011838d06ee 0x22e02889b90712 0x26e4081c0930205)) (q (w 0x14443980ad0116 0x18ec32588868287 0x2f42d0819b09b6 0xeec563817d0b1a) (w 0x21f4351827f09ea 0xfd402f88830bfa 0x21cc40e886f00b6 0x21d443f82cd002a)))) (q (q (q (w 0x78c13b860900a2 0x54205ec1c11306 0x17c05e86a30752 0x2f6028805b07ea) (w 0x220c43e86a30ef1 0x21fc02d83f500be 0x220c22c80bd00a2 0x8c028887310ea)) (q (w 0x26e4056808b0286 0x242045c05110e6 0xadc19940ad827a 0x23e419b88ba817b) (w 0x50e2a78549119a 0x9dc05dc0bb02f9 0x8bc0f681b482a3 0x14404981c11306))) (q (q (w 0x2474736890e836b 0x24213fc9071236 0x297401682a905c6 0x24c0e089830206) (w 0x6d60da80ad000e 0x34fa014c1010051 0x99c1ca82450b5a 0x16c08282ab0552)) (q (w 0xafc122433780a2 0x62c52a8a19178e 0x244093811705c6 0xcdc18986c909f2) (w 0x17c01484130876 0xfd4004808b00a2 0x8cc4c181ed135e 0xdb40e0822f049e))))) (q (q (q (q (w 0x2b40038a5d005a 0xa60da81030126 0xc646b685cf1995 0x10ec31283370902) (w 0x22c1fa805f0826 0x24611980070012 0x2441fe82730ce9 0x7b44d780510052)) (q (w 0x704117824f1306 0x2b40038a5d005a 0xa60da81030126 0x19d415483670a2d) (w 0xcdc08284130556 0x14402d83f500be 0x2b3c4c180090116 0x2cd40f3822f0466))) (q (q (w 0x1c52e802d190e 0x2040e08961015a 0xd9456840918052 0x24421e86750d16) (w 0x8bc4c180071b1e 0xa404081c112c2 0xafc1544091815a 0x3112081c2130a2e)) (q (w 0x22f447d88cf048a 0xdb40c481030366 0x24407c80390062 0x321c0f384f30e3a) (w 0x258459a822f159e 0xfd402f81c11306 0x204056805100b6 0x2a543d940298052)))) (q (q (q (w 0x20600382508073 0x3182048cd7716e5 0x92411540ad8796 0x31ea0dac1c103da) (w 0x163a128c20d1946 0x6ac556427387ee 0xad4317820a866f 0x3f437a420b855e)) (q (w 0x182c234436581f6 0x127c4014377902a 0xe26403881506ee 0x129c1c6c1730fa5) (w 0xddc40a83891006 0x7e4242856c86ef 0x1914396848c8713 0xe5633385db0bbe))) (q (q (w 0xe8e1da811f03e5 0x49609281230df1 0x31c2f681f718d1 0xb760f182dc818f) (w 0x25ba1d4ce3111c1 0x8342dd8aa514f2 0x3b41db81208797 0x147432f8b3101d6)) (q (w 0x2f94434412188b2 0x1cc438a8bd7003a 0x21742708421091a 0x5a43db816d02ce) (w 0x218c01a805f0cb2 0xec24743fd806a 0x96c15083cb1b06 0xd9c1e743cb81d2))))))) (q (q (q (q (q (q (w 0x8c40e780630a82 0x1b3c172831b02ae 0x29a40b38a050796 0x1c04481f702da) (w 0x49c02f83f50cb2 0x13840b689ba80c7 0xdcc22c83b51892 0x4820abc6e30e02)) (q (w 0x196401d41218942 0xff40938165011e 0x239c6c185728637 0x324418d88e31172) (w 0x59454d807302da 0x12f4031805f07ea 0xc6e1fe812702ce 0x2dd46638c9102ad))) (q (q (w 0xc6c07480fb01fa 0xff4031805f07ea 0x4844834063897a 0x196401a88e109c2) (w 0x20ec44a88bf00be 0x18c0b387eb02da 0x367c6244063828a 0x8ec1a4412187d6)) (q (w 0x12fc034812f038a 0x1bbc354874914b6 0x1cac39387251b7e 0x12dc01281e30412) (w 0x19641a7852f0916 0x1dc18384ed0cba 0x1a602f83b50a7e 0x2b5c3a383970af1)))) (q (q (q (w 0x1b1c384870b0e9e 0x1cc25284a70802 0x14fc32e81650ebe 0x116409084e509d2) (w 0x4be02f83b506e6 0x1c04371845900d1 0x32dc0c686df1922 0x12f43708b75198e)) (q (w 0x3f407d805f07ea 0xbb4150822880d3 0x2240fb813901be 0x1a41b2415781fa) (w 0x1a6031863902ae 0xed43be87290915 0x1b8c38087e908b2 0x96c13686e1132e))) (q (q (w 0x299c3c282a882af 0x32440ab82ed08e6 0x17c1fa84bd1536 0x1b8c5ac86f882af) (w 0x55c08b8135132e 0x13b4034863900c6 0x243a0abc077060e 0x14942448e3508b2)) (q (w 0x1b9437389a913ca 0xaac11782330692 0x1dc02f86590552 0x45c04787a30382) (w 0x1dc18384ed1a4e 0x1a40ab808f0382 0x55c04781650c72 0xe3452a415780d2))))) (q (q (q (q (w 0x18e425e8121025e 0x11641b987ff1012 0x3244407805f076a 0xfd425e8a9b1026) (w 0x17c4068803140e 0x12c30980ba8243 0xcec24986010c0e 0x2b1c4ec8a5b0802)) (q (w 0x12b439387251342 0x203c22c83b50a7e 0x5404787a31026 0xdcc09081170472) (w 0x20343fb87ff1006 0xd40348a0702ae 0x1a6031805f0cba 0x1a4434860b10d5))) (q (q (w 0x5cc5eb40bb806a 0x90c5f2885d0243 0x266c435801d10d2 0x190c3cb879f0e2a) (w 0x218c02f86590176 0x13ac25e80351832 0x1dc031863900d2 0x1c1c66e406380a2)) (q (w 0xce019810680d3 0x6440ca833b107d 0x41e03888e88177 0x6140c186911105) (w 0x55e15b891a825f 0x2ac2e8819186de 0x5b440983070fe2 0xc1c0c84195923a)))) (q (q (q (w 0x5ea0c8c91d1026 0x174c0c8417b878e 0x220c02d8145120e 0xbbc06f41918fe2) (w 0x370c38886ef0692 0x151448388c50556 0x22c43718611026a 0x25404780890106)) (q (w 0x8a6441805b00e6 0x134a11cc26101bd 0x8a2130c2b7094e 0x594114c0830d22) (w 0xbb4441812b1456 0x18c46b803510d2 0x361c505431b923a 0x83427b890f118a))) (q (q (w 0x5c40ba88e70f9a 0xc6c5b7881302f2 0x21a417482ef123a 0x8a40a5431b806a) (w 0x7dc0dd8a2b0552 0x322c18a8bb91106 0xba417682150636 0x8a601a886911f6)) (q (w 0xc5604780890dc5 0x3dc48d82610fe1 0x241c18a816501d2 0x21a4441826d118a) (w 0x8a60288229006a 0x4e43718315152d 0xd443480cb05c6 0x52a130c2290197)))))) (q (q (q (q (q (w 0x2f1c48e87a3155e 0xc5403180fd0382 0x4e409a88d70dc6 0xd443488fb027a) (w 0x8a613082290baa 0x299c1118a6b1861 0xbb42a28cc5042a 0x2c640958a6d17da)) (q (w 0xfd448e806311ae 0x834114891500be 0x35aa095c03510d2 0x370c46b8709076a) (w 0xeac20985a1059e 0x239c2fb85f3131a 0xe1400d81dd03b6 0x23c18a891b0552))) (q (q (w 0x59412781bb00e6 0xc740f18a2b1862 0x322c17482ed0bda 0x83448789070256) (w 0x17c1fa865d11f6 0x21a41148915118a 0x136c223412b806a 0x193c2d0858f042b)) (q (w 0xb841478e11076a 0x8c40a5890f03c6 0x7045e3891d0f46 0xc54371806307b6) (w 0x4f409c813511ae 0x197447d812b022e 0x4ae01a886900be 0xb7c11640cb8196)))) (q (q (q (w 0x99c18a85b70472 0xd443488fb04da 0x8a448a80cb0256 0x4ae19f87648197) (w 0x32c1c5842b1519 0x8a612084310e72 0x172c483423985de 0x5a40fe8a3684c3)) (q (w 0x173445842df85de 0x16f44738229015a 0x28dc3e6825902da 0x73c028888305be) (w 0x7ec04481fd045a 0x8e20fec91505de 0x5a447387cd0622 0x8e648a8a3702da))) (q (q (w 0x31ec09a81c10dc5 0x7f417782310472 0x1f34130822883fb 0x28dc0b6816911ce) (w 0x57c0fe423985de 0xbbc11c81f918f6 0x14444141fd922a 0x25c20fec1fd0473)) (q (w 0x5b447342df87be 0xd3e0478d4c8637 0xd961178c871959 0x31a1c6c0fb0dc5) (w 0xd1444140c791f6 0xf2e12a8914872f 0x31a1e7ca9b1541 0x35d2063c38d0272))))) (q (q (q (q (w 0x7e063801f005a 0x239a016c2b70601 0x220a055c7390156 0x13dc24640c7864a) (w 0x16bc3608762871b 0x11c035858503d6 0x11e0a78645040e 0x13dc473817b0625)) (q (w 0x1ae409891d01ea 0x1b9c35289e5008d 0x78c1168233068a 0x123457188e6808f) (w 0x53c32280990b42 0x8cc353899b0f2e 0xb6407286d912b2 0x245417e80cb008e))) (q (q (w 0x10346de854a808f 0x25463c8255087e 0x235c6d4831281cb 0x1f340238117023e) (w 0x2ac47d806b01ca 0x25448e88691026 0x239a023c239122a 0x32c209843b0eea)) (q (w 0x1b8c08b851a80d7 0x78c37d802f0bc6 0x2ac434822d045e 0xe5a072c095081e) (w 0x39407ac23304a6 0x11c26e86ef00d6 0xbf405580cb122a 0x11e48e88691026)))) (q (q (q (w 0x5e447384f70659 0xc94398888319d2 0x1ae11980cb0856 0xd1424686c31105) (w 0x47c6d488d681cb 0x3920a7c8fb022e 0x39606586e70e66 0x204c055826100d5)) (q (w 0x53c487406b923a 0x90429a8c0b0b92 0x5e40bb88830f9a 0x1764072417b812a) (w 0xe544ac89ad0f2e 0x3862072c5e305b2 0x3940a7890f0532 0x78c0bd88e709ee))) (q (q (w 0x254023806b045a 0x21a440982fd0156 0x10d43e64047923a 0x239c0bc81771106) (w 0x24742d1882b09ee 0x654441406b8156 0x396065817302f2 0x104c62a85a114ed)) (q (w 0x239c27b87750c8a 0x1e5c035891501ca 0x243c149842b0ece 0x22c4055891d0196) (w 0x1d840cf861a80d7 0x106c20a8471095e 0x123415e86430c8a 0x39627b87310f2e)))))))) (q (q (q (q (q (q (q (w 0x10ac0a7c5d3120d 0x22c4065889b01ca 0x3963f8881311ce 0x5ee2e6841f0ee9) (w 0x5bc62a814f0ee9 0x32c473817b01ca 0x396458881305fa 0x5cc0bc80cb0321)) (q (w 0x39440980471162 0xbf4023806b0b02 0x2ac48e88691026 0x32c296869a808f) (w 0x39648d80470636 0x4b609681310dc5 0x1cd2098c1f91651 0x6ac0d4832f02be))) (q (q (w 0xc6411f417b82a6 0x12ac6368c908323 0x1b8c0178a9b0712 0x4f409c8231045a) (w 0x7e40c8815f026a 0x1334564417b82f6 0x6160c28046832b 0xb340cfc16d008d)) (q (w 0x53c2f141eb8c72 0x81e31c80ab05ee 0x18e4166816b008d 0x22c410388830473) (w 0x235c1e38bca840f 0x243c40984db09c2 0x24541ca85c909ee 0x7c60f88312847f)))) (q (q (q (w 0x36a4553802f0259 0x1ab214cc8fb0626 0x19141eb820f0b06 0x2b042708b4d091a) (w 0xe3215ec3430392 0xa646b288130826 0x175415e88d70626 0x1e5c04a822f047e)) (q (w 0x2564394899b0dca 0x8cc16c85e30db2 0x8e44418c0b05ee 0x2ac0f588e7040e) (w 0x2ae06588470c72 0x22c20f5ce0d0625 0x37542464207829e 0x38340ea84131862))) (q (q (w 0x8b40f88313180a 0x7561038095045e 0x7520f8c49f1189 0x32c07a41d59336) (w 0x17d46de840c81eb 0x81c04a843b045a 0x1b9407a81d511ce 0xb3416c86d912b2)) (q (w 0xc4a0eac0ab123a 0x8e647d8439073e 0x8e414983d1073d 0x7ae17788fb03d6) (w 0x2a5428a86210ca5 0x23ec2f782070872 0x8e612782491862 0xc4211fcbaf0625))))) (q (q (q (q (w 0x8fc28a8bbf0ed6 0x924618820711f6 0x16d4189423f849e 0x220c51b8239047e) (w 0x75417781eb04a6 0x756055891d059a 0x7ae48d82b70d35 0x94c4418a37020a)) (q (w 0xa4e06582cd0466 0xa665e084810be9 0x7fc327870500a9 0x25432b822d0a26) (w 0x1562e085b511f6 0x235c285812d09ad 0x32c02a88b10c3e 0x36e46a9890f0b42))) (q (q (w 0x163c1d685b50b82 0xa642d085b5121e 0xbbc14982cd146e 0x2b1c055891d0bc6) (w 0x1560ea80cb09ea 0x193c26d81791a31 0xdd41648c31051e 0x220c504891b03a2)) (q (w 0x7542f182ef00aa 0x2ac48e82cd0196 0x16c39c86c280ab 0x1e2a02ac055025b) (w 0x24740e8c0cb03fa 0x16c0eac0550156 0x133c46242939106 0xadc3f8818911ce)))) (q (q (q (w 0x172408289071236 0x226c12c8293121e 0x245405580cb11f2 0x220c02d823300aa) (w 0xc6c114888284b3 0x1e2c2e48229946e 0x247416680cb121e 0x8cc02a89150156)) (q (w 0x1f3410d888300b6 0x1540e8421b848e 0x86c441805b0466 0x74612c80ab123a) (w 0x220c02d823303a9 0x1724177822883ab 0x1f340ea890f0f16 0x16c44181d1049a))) (q (q (w 0x2ac48e82cd0196 0x1441198055122a 0x17742e585ea83a3 0x5b451b41d5920e) (w 0x172c16688830bc6 0x5e402a8915120e 0x1f342ac891a8437 0xbbc1a882ab02ea)) (q (w 0x7440b887f10bc6 0x15448a89070b96 0x12ea0b8c21b11ce 0x32c47c889b095e) (w 0x241c473891b0b96 0x178c51b869b122a 0x241c2e580ab059a 0x220c10d8055122a)))))) (q (q (q (q (q (w 0x1f3202ac12d02e2 0x1724082824102ee 0x175406581fd121e 0x94c65f40ab8ce6) (w 0x2972096c88319d2 0x363a0b8c41100c2 0x5d61c1877700c2 0x14c40f8c1f11235)) (q (w 0x21a20fec7390196 0x86e065837f0602 0x31ec1758dd1121d 0x18f44c38133075a) (w 0x1cec20288d709b6 0x2fe4409886903e2 0x10ac372891d060e 0x175c17784f5158e))) (q (q (w 0x246a099c7390196 0x84421b4229856a 0x145c46b82c11162 0x141c014860904b6) (w 0x70454d864f0552 0x804102891b0036 0x211c0a28229061a 0x9e417788fb11f2)) (q (w 0x1ce408282ab0bae 0x4cc16686390196 0x2f0c4834201803e 0x68434286c70f06) (w 0x23e444d8847056a 0x175c13c84df1276 0xc0c48d80cb020a 0x175c100881309e2)))) (q (q (q (w 0xf7426d81330c72 0x7f439c80cb080a 0x6ac0d780b08267 0x3e40e086790552) (w 0x7ac51b40b18012 0x1ce408285d70266 0x241a07cc1f10196 0x103c0db836d08ae)) (q (w 0x22c43e680870f02 0x4ce209841f0862 0x22c2013c0270035 0x8b420781e304e6) (w 0x150c4838563004e 0x17d42d084f5158e 0x4cc48a85f70ace 0x1ce426f87471236))) (q (q (w 0x9e0fe84130196 0x104c1b683f70811 0x158c48341af875a 0x8ac0f1858f035e) (w 0x168427a8ac7004e 0x159c706890f0bea 0x246c09989150bee 0x32c39c84df0e8e)) (q (w 0x3e411981fd0826 0xa403f8c54804f 0x6dc148822f0036 0x4cc48a8e0d004e) (w 0x1ce426f87471236 0x8cc0fe84130196 0x12a4202402781f2 0x109c0d08dcb0d8e))))) (q (q (q (q (w 0x28342308235085a 0x6a0d7c42b0dca 0x20c11781eb8382 0x246c0d787cd0466) (w 0x7f407c8027123a 0x226c47c80cb0e72 0x12bc3234027908e 0xd4416382ab0fe2)) (q (w 0x32c2e08c310646 0x159c2fa891b0e72 0x9c441812d0bee 0x346207cc1fd0826) (w 0x32c0c381811ab2 0x246c01388830a52 0x245462a80f9123a 0x3e60fe88b1083e))) (q (q (w 0x17dc07c80831b19 0x22c462a841f122a 0x7f4013812d0826 0x17dc099891481f3) (w 0x21c117840f0a86 0x32c39c84df0e8e 0x246c013812d0826 0x17da099c0f903fa)) (q (w 0x1f342188915042e 0x9c09680f90266 0xf2a013c1fd0826 0x3e61fa8c55083e) (w 0xd12099ca9b0b3d 0x1cc4246812d146e 0x138c39589a90dde 0xeb41e388d70e86)))) (q (q (q (w 0x8cc39c80cb0266 0x2472096c145059a 0x157426d84f7175e 0x93c12488831862) (w 0x3e42e6891504a6 0x8cc013812d1162 0x9a096c0270626 0x1c8456041818626)) (q (w 0xc4448e418797f2 0x220a0c3c027030e 0xf1c46b818702d6 0x6041198133075a) (w 0x7440f1812d1026 0xcac11c823e8267 0x92461880270b6a 0x1784237416b849e))) (q (q (w 0x24745fc86ed1336 0x2454129888302d6 0x4cc45880f90b9a 0x204c0b387f10302) (w 0x1ce40e881e3025a 0x3222099c233004e 0x12540104187862e 0xc540c5810912de)) (q (w 0x3264143891d0dc6 0x14a406582e71abe 0x4c4441801f140e 0x61c40981f90226) (w 0x6440bd82508043 0x95461881870042 0x8cc129824f0492 0x8413089148043))))))) (q (q (q (q (q (q (w 0x860138313004e 0x123402280371bb9 0x266c01980a10146 0x2fe437586ed0d2a) (w 0x5ac44187f1123a 0x2454409825302ce 0x3e42e6812d0f9a 0x22c40398223014e)) (q (w 0x2cc07d89e702ca 0x1ce447c889b108e 0x4cc08b8233004e 0xce0c0802110d2) (w 0x22c201bc14f004d 0xc540b280370566 0x4cc08b81810066 0x152010c02110d2))) (q (q (w 0x7e443481e3022e 0xacc4f3403393d6 0x9c18980210066 0x239a010c027040e) (w 0x31a013c021033e 0xce0238185025e 0x1fc201bc0210635 0x3d45c7404582e6)) (q (w 0x21a202ac91d0c8a 0x239c48e83890066 0xce48a8a9b0042 0xe6c6ae840f0325) (w 0x2ac44c98bdb0446 0x31ea050c3611c1a 0x28426340a382aa 0xe82050ca9b0b6a)))) (q (q (q (w 0x17c456484c70a06 0x93c1248c310876 0x239c21d80a10bea 0x1fc2053c8fb0042) (w 0x23ec24a84b30ed2 0x220c01088e70196 0x293451b40c780a2 0x93c07a86751862)) (q (w 0x1444595839b131a 0x315c4de850d0c92 0x170448d80c70a76 0x10ac37280a70b7e) (w 0x23ec21d80a10626 0x144441805b0196 0x3662053c02111ce 0x21c042822d0b26))) (q (q (w 0x112c11982410f9a 0x239c441850f1236 0x172c21587670042 0x16c48380a7122a) (w 0x21e2d080cb00a2 0x12cc48d80bd0fe1 0x8447380cb11f6 0x12540288883120e)) (q (w 0x2f41f68c10817b 0x8447380870a76 0x112043c0a7122a 0x220c48d8333056e) (w 0x12540658051120e 0x245401088e70a76 0x2d416b40bd814e 0x21a451b811f029a))))) (q (q (q (q (w 0x1374347888311f2 0x204c065805100b6 0x3e60ba8230816b 0x5d407c80b90545) (w 0x12ac014840d081e 0x140c46b80b5012a 0x21c05e84db0a22 0x172c01088e71536)) (q (w 0x21e48380a7122a 0x10f43e6824103a9 0x10ac3b380870826 0x32c05389150b96) (w 0x16c483802111ce 0xdba043c0511106 0x129c03640a78156 0x32c02280ab856e))) (q (q (w 0x22c42e980511106 0x246c4628907010e 0x239c47d8443137a 0x2a46e140458042) (w 0x1d9c387874703aa 0x245421584f309be 0x23141b9891b008a 0x14402d80cb0826)) (q (w 0x241c04388b10ba6 0x239c06580a6808b 0x144441805b0042 0x241c04388b10ba6) (w 0x2a60c487f0814f 0x239c2b482b70866 0x14444189070042 0x246c2ea80871162)))) (q (q (q (w 0x10ac3b380a7814e 0x22c42e9805100b6 0x2e60658907010e 0x2f61af85bf098d) (w 0x14941b983bd0801 0x158448788c5076a 0x21c45885d31536 0x136c394870f120e)) (q (w 0x84473850311ae 0x29c48a401f803e 0x140c46b80b5003e 0x239c29d84db0a22) (w 0x1d9c27980450042 0x32c028805b0856 0x241c04388b10ba6 0x246c05e80c6803f))) (q (q (w 0x14402d842b008a 0x21c45885d30196 0x2e448a801f120e 0xadc05487cc803f) (w 0x246c13f828d0482 0x7c441802111ce 0x172c2158767092a 0x14402d8907122a)) (q (w 0x24542e580330196 0x22c2019c01f120e 0x241c18985d316c2 0xc1c18280be808b) (w 0x131c0bf85a11026 0x31c3b4835f0fe2 0x14444180cb0f2e 0xcc24a801f123a)))))) (q (q (q (q (q (w 0xce48d802111ce 0x5b44f3805d008d 0x12440748c8d012a 0x1ba449d86370ab6) (w 0x12cc3f882b70436 0x22c44628045061e 0x1c5421583130ba6 0x32c47d891b0066)) (q (w 0x16c483802111ce 0x7c48e80511106 0x844738539092a 0x1cc55c806a8067) (w 0xc1c07a88c51b86 0x220c48380371026 0x10ac372801f123a 0x14402d84f30e1e))) (q (q (w 0x10ec45884130196 0x7c013802111ce 0x1b9400f8054804f 0x14402d842b0f2e) (w 0x9c29d84db0196 0xde01088e70066 0x5fc3f883211235 0x231401b83071026)) (q (w 0x16c065842b004e 0x7c48e80511106 0x21a2013c02111ce 0xc1c17b88130146) (w 0x2474028888305de 0x22c436b8313003e 0xcc48380270ba6 0x1fc201bc02111ce)))) (q (q (q (w 0x220c10d817f02ae 0x16c189801f123a 0x84473802700a2 0x9440bd803e808b) (w 0x17d42dc8045008e 0x7c028805b01ea 0x174c458843b0626 0x844738907004e)) (q (w 0x12ac072403f806e 0x1b9c4f286450b42 0x1b5c26d8037007e 0x9c18985d31162) (w 0x2a6c483802111ce 0x2474028888300b6 0x9fa013c033003e 0x2a6c19288690712))) (q (q (w 0x1d9c00f891d1106 0x9c48a85cb0856 0x32c028805b120e 0x60c0858812806f) (w 0x14cc209853b09b6 0x239c1c4890f0bba 0x7c48e8a9b0042 0x172c21587970066)) (q (w 0x1f34065805b120e 0x9c48a80370482 0x4aa010c0511106 0x84434830118ee) (w 0x90411b823d0f9a 0x220c47c80370466 0x10ac372801f123a 0x24542e584dd0d1e))))) (q (q (q (q (w 0x14402d8907004e 0x1a41e0401f8196 0x9e08f87fc8043 0x1cac2fa86ef176d) (w 0x149c08f84870b42 0x15ea019c2f709da 0x9043d8403785fa 0x1161b887ea807f)) (q (w 0x1032023c50309a9 0xe6c01c40558876 0xb5a01cc57f06c2 0x16a02ec2f904be) (w 0x294106405b80a2 0x145c2eb85cf1222 0x2b3411981c11212 0x221404a822d0462))) (q (q (w 0x17c47f82ef1546 0x126a034c05b07ea 0x172c4888917149a 0x1ae48488ff0b9e) (w 0x25fa043caa118f5 0x7144a38591075a 0x244429e853f06da 0x326437c8043010e)) (q (w 0x13d413c8749158e 0x2a6c03581050bae 0x8cc0db81c11212 0xb3447e822d0462) (w 0x14444283f500be 0x10e02d8069003e 0x2340498c990df1 0x73a021c0690086)))) (q (q (q (w 0x2362021c043012a 0x1a602d89111ab6 0x1ae144826d0df1 0x23fc0358c6b0bd9) (w 0x21e0fc806b85da 0x292046c08302c9 0x21e04380a3811e 0x11cc6aa816d020d)) (q (w 0xed420040a780b6 0x366c3ad88d90e1e 0x3042d08bc90b1a 0x29c1be84490756) (w 0xa2c5dc81dd03b6 0x78c111822714e2 0x1ac1c2853f06e6 0x444573801f1212))) (q (q (w 0x9b42a280fb118e 0x22405186f900a2 0x197402f83f5011e 0x21c48888ff00e6) (w 0xdbc1778a70814f 0x28c05385450556 0x1be4043809508a2 0x221402d8089011e)) (q (w 0x189c5f6408780a2 0x2a6031886c8147 0x1ab205ac05b09e5 0x1d5444040b9841e) (w 0x30602d8346817f 0x11ba063c05b0691 0x16c23c40cb80b6 0x3d602d863481cb))))))))) (q (q (q (q (q (q (q (q (w 0x18c207cc05b0c6d 0x16c2f4410780b6 0x42e02d85e48213 0x1232095c05b0c81) (w 0x16c321412d80b6 0x4c602d85ea825f 0x29fa099c05b1331 0x16c202414f80b6)) (q (w 0x5ae02d8b1e82af 0x13720bac05b0855 0x16c26f417b80b6 0x60e02d84ee8303) (w 0x20da0c2c05b09e9 0x16c280418780b6 0x64602d87ac8313 0xdea05bc05b016d))) (q (q (w 0x16c1ad419380b6 0x6be02d8530833f 0x15320e2c05b0a79 0x16c1c541cf80b6) (w 0x75602d870c83a3 0x175a0f8c05b0b11 0x16c2f141fd80b6 0x81602d851e8403)) (q (w 0x1c2103c05b0c7d 0x16c32f407180b6 0xee02d803a841f 0x4120cdc05b0335) (w 0x16c1f9410580b6 0x86e02d83e0842f 0x188a113c05b0ced 0x16c121422980b6)))) (q (q (q (w 0x8de02d83f0845b 0x762071c05b01c5 0x16c0e141d980b6 0x53602d814c8387) (w 0x198a11cc05b06dd 0x16c23b423d80b6 0x13e02d804e847f 0x1e2a0b0c05b02c1)) (q (w 0x16c291424380b6 0x8602d8020848f 0xca126c05b0995 0x102c433403380b6) (w 0x9f416a836a80b7 0x79c49282a70786 0x2f7c162844884a3 0x9b409a831f05d2))) (q (q (w 0x2244dd80fb00a2 0x24cc6f94253811e 0x97e17a823884b3 0x986465806311d5) (w 0xcea139c2c311d1 0x21d443882798a7e 0x824424427d90fa 0x98613085fe8413)) (q (w 0x2d213fc1a914d5 0x174403184ed080e 0xbf40f882d8850f 0x7420f8c11f09da) (w 0xa2e43883310842 0x39411984250e79 0x16fc6ca428d8982 0xa460d986510c9e))))) (q (q (q (q (w 0xa4e0c2853f1bb5 0x2a601a80a910b5 0x2f9214cc5691b4d 0x180402f877d0e3a) (w 0x116443181cb039e 0x5ae20f816a857b 0x602160caf117c5 0xb1e62182c393b2)) (q (w 0x20520bec27702f9 0x7460e8824d04e6 0x21c4400825f10ad 0x9e013887484bf) (w 0x9ce40a811f11b1 0xb262298475039d 0x1f0a16acd851149 0xed441342d78e8a))) (q (q (w 0x280417cc1f30e02 0x206a180c117026a 0x221a182c1370276 0x23ca186c4eb139a) (w 0x154445489370452 0x8a6467855506ce 0x174c12889951151 0x154c1b483630aa2)) (q (w 0x6b40d88d6d0aaa 0x140c4eb43118366 0xc1c028887a8627 0x23fc2bd85051016) (w 0xb44430431589b6 0x11640cd823f0ea6 0xbbc52d8315119e 0x23fc1f7857b0302)))) (q (q (q (w 0x6cc0d881ad10a2 0x23ca11fc01f09b6 0x8fc45e42d18956 0x82c704423f8622) (w 0x279452984990946 0x60c0c285771276 0xfbc6b689ed0302 0x151c18880511a0a)) (q (w 0x214447f8893106a 0x82e0d981b1035a 0x26845f183ad07f5 0xc440c2822906e6) (w 0x6c40d681b31ada 0x17c4209823f06d2 0x33c45485550aa6 0x82e45e820b11ee))) (q (q (w 0xa745f7814701bd 0x233c09e80510956 0x17c031886107ea 0x6cc428820b006a) (w 0xd9c0d881ad0aa2 0x13f20a3c55506d2 0x14fc1da809f0c52 0x23cc1b98b9508b2)) (q (w 0x7c49b8d6d13da 0x15440d9805f07ea 0x15541b381b1035a 0x233c4eb84db11fe) (w 0x22f204fc1470626 0x275c26d818708b2 0x51c189809f119e 0x904185418791e6)))))) (q (q (q (q (q (w 0x1440428d050f8a 0x27b422c848b075a 0x5ec0c186ef0e46 0x22a406788f70b92) (w 0x6b40d988f3030e 0x155c32682ef0362 0x233c4eb84db0aaa 0x2160a38313013e)) (q (w 0x78c2be84ab10c1 0x2141538599075a 0x100c0d685510366 0x155c32682ef06c6) (w 0x233c4eb84db0aaa 0x21600f81470626 0xd8c2a8867f04a1 0x27e0d981ad06d2))) (q (q (w 0x6cc0288159065d 0x15542ab864d0362 0x173c0ab40cf93ae 0x275c26d8d6d048a) (w 0x6cc0d6808511be 0x154406782d10362 0x9ec43040cf8aaa 0x104c11984ab119e)) (q (w 0x17c45d082a7078e 0x174c12888f31152 0xda41b185510b9e 0x21446f85550aa6) (w 0x6c46b680cf10a2 0x233a0a3c1b3035a 0x248c4548b990d42 0xd9c2a882a7075a)))) (q (q (q (w 0x2684428808511be 0x6b40d980cf030a 0x22a20acc8f70362 0x2c741d6841f16ae) (w 0x23dc0ac88f30a7e 0x214404288df06c6 0x60c56b89ed1ada 0x6c40d681b3019e)) (q (w 0x9344f640cf8826 0x6b447f808511be 0x33a0acc1b10366 0x56400f84130432) (w 0x27c0a38d04819f 0x33c0d881ad0366 0x233c122875e813f 0x23cc00d80fd053a))) (q (q (w 0x12ac6b688ff13da 0xd402f8861003e 0x6cc04288df013e 0x15540d881ad0aa2) (w 0x10c41208108810b 0x33e1c888e0813f 0x42643b824d1109 0x51e18684eb10a5)) (q (w 0x56646a85cb11a1 0x420b8c1710461 0x2140074011810a 0x2e042800a801f) (w 0x30220c3c0850a29 0x2146ae41ad810a 0x6ce042898c8363 0x382105c0850a2d))))) (q (q (q (q (w 0x2145dc40e1810a 0x52e042814a8433 0x1192114c0850935 0x214362423f810a) (w 0x94604283aa848b 0x692109c0850425 0x21403e41a5810a 0x9ee042860280fb)) (q (w 0x342153c08505f5 0x21408140d1810a 0x28604280a08207 0x2c20e9c08503a5) (w 0x21401c40b1810a 0x21613f81488073 0x9fe1ab835918e1 0x6b42cf811705b9))) (q (q (w 0x2f6c0d841ad878e 0x21ba0d8c3610a06 0x226444e80511646 0x1e1c06584830826) (w 0x1c7c38a86ef0e62 0x1eec3ee84a108ce 0xd4c32e816902ce 0xb46447888b06ae)) (q (w 0x1f7438e84a108cd 0xfd402f8167016a 0xb76445835706a6 0xd5c1a982c308cd) (w 0xbee66181828587 0x1eea186c49f1139 0xc34258842102d2 0x222c16882dd1112)))) (q (q (q (w 0x223c1ab835506a6 0x7e42c8889685a3 0x1eec5638dbf03c6 0x5ac210871b1132) (w 0x222c18684b108ce 0xd4c01a805f10aa 0xb0c1ab835906aa 0xd5c1ac82fa8587)) (q (w 0xc3416142dd803e 0xd92161c88f1116 0x227215fc2a9057e 0xb4444782bf03d6) (w 0xacc04a85cb1132 0x174c44485cf112e 0x93c57c42bf8586 0x222404a82bf0452))) (q (q (w 0x173c2e98899112e 0x8a644a82c30b96 0x24846b281ad10a9 0x45c256888d027a) (w 0x2224159809513ce 0x2a6c2e785d3112e 0x1df43478729112a 0x8a412d86070efe)) (q (w 0xd5c1ac83550586 0xbcc11c41ad803e 0x1ae435d86ab04c6 0x24a40e381b90c56) (w 0x60413b87470aca 0xd641a982dd039e 0xc00088211122 0x7c028886f06ae))))))) (q (q (q (q (q (q (w 0x173c05088968453 0x22642e988890876 0x2860d688950b96 0x5fc09783070ffd) (w 0x129c36b87dd09b6 0x1c743cb8467092a 0x182c13f877d0f4a 0x222444580a1113e)) (q (w 0xd4c2e585d31132 0x6b4028886f06ae 0x28644a801f113a 0x98a097c1730359) (w 0x6e430786b90d76 0x24a43008607038e 0x1c5c3a48a810aca 0x1f7425384670e36))) (q (q (w 0x8a401a888b025e 0xd641a988950142 0x22741ab80030002 0x4fc0cb4001803e) (w 0xe0e0844d1052 0x219a050c30910e5 0x31ac11f412f804a 0x5fe0fc87351a6e)) (q (w 0x822097c035025d 0x2e942af833b0c1a 0x197443281cb057a 0x2b1c3a483731032) (w 0x17c22c865b0e36 0x6b6000803510c6 0x17a104c561175d 0x1324660422983c2)))) (q (q (q (w 0x82443281cb035a 0x197469986cb04e2 0x2a41b98a9b07ea 0x1c6c56389a1097a) (w 0xd4431805f17ca 0x21740bb87b6835b 0x15a40f08df304c7 0x14403b81ad025e)) (q (w 0x2f9438d8a5308b2 0x21ac01a886300be 0x7ac43541ad806a 0x10843db8083190e) (w 0x17c38a87310196 0x7041824277806a 0xd40418c87011a 0x1a745b2818a84ff))) (q (q (w 0x5c0b280050252 0x1edc1fc807500e6 0x124422e80e904fe 0x206442e827708ce) (w 0x17c01a886306e6 0x317213bc00100a2 0x1bdc13fc86d028e 0xfec27f83ad0a56)) (q (w 0x14402f865d006a 0x31340a342bd8b02 0x3d606380f505de 0x1c4438586ef1276) (w 0x30a15fc05100ee 0x1c0c15e8419083a 0x217c40c805f0d06 0x317215ec001006a))))) (q (q (q (q (w 0x1344436814709b6 0x1d420083ad0dee 0x17c32e844f057a 0x1d6028803510b6) (w 0x1c54377878701e9 0x3d602880770e3e 0x3d4233845d00e9 0x8cc4358329057e)) (q (w 0x540e0822f15a6 0xd442d8165060a 0x136203ac05100ee 0x6dc030c23100c2) (w 0x1c6c0e587490aca 0x5741ed8491089a 0x197403a80e901f6 0x17c43183731536))) (q (q (w 0x5cc0bb87b702da 0x1d601a885b04ee 0xf4c1af84410f5d 0x136c281827e81eb) (w 0x320a0aec051006a 0x206c02f83f501ea 0x3d604780350112 0x74c2008233057d)) (q (w 0x2f3c64182cf075a 0x21ac194815d01ea 0x1cc04780891036 0x9dc0b6817300ea) (w 0xdcc54d80770cba 0xd442d805f10c6 0x24fc6f9407580a2 0x21ac194856901f2)))) (q (q (q (w 0x14403b805f006a 0x5dc0b987b701eb 0x1d4097886302bb 0x62a0e9c035035a) (w 0x1e4077809701fe 0x594349869d0252 0x5c026867d000a 0x5ac22e807301d2)) (q (w 0x21740f085210a32 0x216c03a812f03a6 0x17c32e8373035a 0xd4431881900a2) (w 0x48412b40058002 0x74002804d806a 0x4ec0304005803e 0x140dd800d0112))) (q (q (w 0x1edc120802080c3 0x4dc0b2808d00e6 0x15a403082690cf2 0xdcc42d8075025e) (w 0x7c00e8459009a 0x140dd81ab00be 0x21ac431805100ee 0x3d41314061806a)) (q (w 0x116403a812f098a 0xaac435886300be 0x141628bd70fb2 0x7c030801d006a) (w 0x8a40ae885c80c3 0x4bc431801d009a 0x2a2030c061006a 0x13403a84bd054e)))))) (q (q (q (q (q (w 0xfd400f8a9b003a 0x6a40ff81ab00be 0x1403082850b36 0x4f405189f8800b) (w 0x136002805f07ea 0x1c04026875f105d 0x57c0b988291ae2 0x1b844cb801f00be)) (q (w 0x281c053801b1376 0x13604780050a8a 0x1411882e30551 0x134073804d02ca) (w 0x33f4137404d800a 0x13407e80050a8a 0x2c3c1da870080c3 0x331c3708d71054a))) (q (q (w 0x45c09c813d1402 0x3f407b801f00c2 0x17c1fa8545009a 0x285c180404d800a) (w 0x28044b7801f03be 0x3a407e829b02c6 0x4e4026805f07ea 0x3ac0be4061800a)) (q (w 0x1fa430080170096 0x296c200833b0926 0x1c944d08ac713b2 0x11641da853f0e4e) (w 0x6343eb87010602 0xfd432e80351402 0xdcc00281350272 0x54200bc00100be)))) (q (q (q (w 0x1fa420086010096 0xd41da853f0676 0x116402f83730cba 0x39cc48840358002) (w 0xd203ac04d0222 0x1c944d08ac714b6 0x15d40f9818f0e4e 0x116402f8373076a)) (q (w 0xe0420b8d74806b 0x2c4c471838702ee 0x28645878d9d09ce 0x1fb4407807501d6) (w 0x45c01a88f1107e 0x5c00a8373024e 0x4f409c8a9b1922 0x44402f83f5000a))) (q (q (w 0x5dc4714035809a 0x1d44e584e30f92 0xed41db87ed101e 0x12b42448143075e) (w 0x2b1c3918a810176 0x1c7c38d87170d3e 0xaac22c803503be 0x2a6c6488127022e)) (q (w 0xfd4002813d0272 0x4026811100be 0x13242d483e6806b 0x1aac03383b90a56) (w 0x6e435c867b06ba 0x35c06c80d30726 0x4342b2855f039a 0x26843a48ac7021e))))) (q (q (q (q (w 0x1c7c38d89d90d3e 0x17c1b9865d0c3a 0x2362033c0010a7e 0x13408887e3094e) (w 0x1c4a03ac005027a 0x212203cc1c1011e 0x3e40a783fb0762 0x1d5c3ad893b0e1e)) (q (w 0x78c46c85a10b1a 0x82c00587991c22 0x134155805f0cba 0x4002853f105a) (w 0x2c0d5814a8017 0xc1c18188db043a 0x1e406382ef05fe 0x23c02682ab00ee))) (q (q (w 0x234c02880050382 0xe3c64387c08017 0x25e02f83f50842 0x24ec07c814f1091) (w 0x23642d0858d0eae 0x52c1188e1103c6 0xbfc183830311b6 0x1f0403c8419018e)) (q (w 0x2c04b88cb02ee 0xaac03b805f0cba 0x140e0808f009a 0x234c29f882d00a2) (w 0x12c2c8400b8002 0x1ae433d83b90802 0x15942af81c70372 0x1b94508893114be)))) (q (q (q (w 0x1d403380eb0016 0x20143f188d30a7e 0x5401a882d119a 0x197454d8c91002e) (w 0x13408882ab07ea 0x14093813d0272 0x4030805f06e6 0xaec470400b803e)) (q (w 0x23444068065076a 0x3f404787a31206 0x49c09e811700be 0x1b8200ac051000a) (w 0x5e00281350272 0x3f400a80650751 0x1340888051002e 0x85419d400b8016))) (q (q (w 0xc6414781e30c9e 0x1402f814b0462 0x232446088bf0a7e 0x70403187a3003e) (w 0x265c66388b7011e 0x4e409e81350016 0x2e0268005022e 0x2c0b240158512)) (q (w 0xa6c67e8230802f 0x54002801701f6 0x2740974017809a 0x334120809b0132) (w 0x1bbc34b870f018e 0x22dc19d875d0eb6 0xaac03b805f0cba 0x230404187bf00e6)))))))) (q (q (q (q (q (w 0xce40f18a7105de 0x265c53382cb03ba 0x1400b8089002a 0x13408880510016) (w 0xb3c5e48bb0806b 0x11cc12880351b36 0x7740ed88b902da 0xce446382cb0036)) (q (w 0x2da44cb811114ce 0x14fc02f83f5070a 0x5c04488291182 0x13400280150016) (w 0x5e45f801f00a2 0x17c32e83b507fd 0x108c2fb812e806b 0x1f2473980dd0826))) (q (q (w 0x5c026811100be 0x12c29f80348097 0xd602f801706e6 0x17c12085690041) (w 0x1e22010c05100ee 0x17cc2fb85a10826 0x1f0429f8021025e 0x5c1b9865d11a6)) (q (w 0x94a01ac03500be 0x1340028d550366 0x1d2c38e865a8097 0x1f243d883b3094e) (w 0x118c025812f0042 0xdcc01a8a6d089e 0x5c088805f07ea 0x29c00d808300e6)))) (q (q (q (w 0x299c00881dd002a 0x5e026800b000a 0x6c00b806511c1 0x88c0cc80fb014e) (w 0x7b400a81e300a2 0x7c00281f903ee 0x1345338004802f 0x1400b814b0016)) (q (w 0x1340028339009a 0x2f6468640178016 0x5c14d8297002a 0x160058005009a) (w 0x12b4024852b0de5 0x126458981d50916 0x1400084590946 0x76421082d68017))) (q (q (w 0x22ca00ac00501c6 0x2d200bc005049a 0x140bd4021800a 0x12625080ca806b) (w 0x12e27b82fd0bcd 0x8e2026c209054d 0x17e002888100b6 0x186472893902c1)) (q (w 0x240b9807111c9 0x19615b891680c7 0x18c3f7802500be 0x122033c0511102) (w 0x19c0b688e508b6 0x4dc07d88c3011a 0x219c0c98731064e 0x249403187ef004a))))) (w 0x49864e 0x0 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,67),(1,1058470171944378535),(2,63),(5,258938448252475029042836417497289408705436579908435974),(7,98967590600843),(8,98967590600851),(9,657604719695413264),(10,41875225637054517871645307613066485839),(11,7600554007659499094094),(13,8993579105),(14,1523798),(15,114),(16,3506286),(17,120410416349248),(18,16107659376),(19,8043645193032022056987),(20,13893066887),(21,131954281144384),(22,11806479223652350386201),(25,596749967690269139898234003485),(26,3539054),(27,309521584070634994751219654685),(28,8892384613948544639144),(29,10335862881),(30,113262583144512),(31,5608458778880814489624),(33,113812004225144),(34,113259899117592),(35,1139534415481421978),(36,131956093378672),(37,37783396492990288788676637),(38,9335137998015014060238),(39,1282442590937469822990470116237070287327477774),(40,193),(41,30225912763214154443350056),(42,1085491219147604110),(43,13892804747),(44,11812520075),(45,8855301948774091194429),(46,11585073224685896048666),(47,72542633564357355065163832),(48,594278924311195613229773996049),(49,131951664193648),(50,1080925487582617625),(52,579421829270440983577881985038),(53,102815746965624),(54,626464155263088733883162148920),(55,3288653839),(56,16107225185),(61,15705161839),(62,1053944579467116716),(64,128656753508487),(66,9298244509315087335596),(67,12550529144),(69,113809252499520),(70,10335994001),(72,554643081245630238196222099481),(79,111225344864161881580380177),(80,70730204155719024734879770),(82,102814740168824),(85,626464155263088733333406335001),(86,129758144356491),(88,9335043395481985294471),(91,7159938205905548295122350609023005),(92,277331515939561726011110653986),(94,139104395854029),(95,108207716157422347206836288),(96,1441187619047669808),(97,2332724718724998253256490438705158),(98,122407429003680743806222365),(100,8634062628076712550547),(101,193520556769360),(103,128657893744736),(104,132506990280846),(109,3166841946426044148030950735741819418986127386),(111,103366643630214),(112,132506990280871),(114,193520556802136),(120,72846451619424479909306545),(121,9298023790046486437952),(124,1693419987324829752),(128,9298244509316631060680),(129,463043076006700339415737376918),(130,495431697299865648),(131,1693419988130267224),(132,67706929943587331387162686),(133,13577312605488510992464),(137,102816753819818),(138,113262180819002),(140,132505044328583),(141,105562109648960),(146,86322065752184),(149,1711436585663037500),(150,193520556802128),(152,13577312605488242360368),(153,1441187618913476656),(161,24832065637),(163,1135012671697158205),(164,9298244509314483323048),(166,4058693559520279740445),(171,495449291499438142),(172,131956025974874),(173,1080977167783485511),(176,4058720593763770023953),(184,8634058125027579314318),(186,27716862014),(191,129205166882958),(192,28186624062),(193,27918188606),(194,28455059518),(195,139103053611165),(196,940939013525403965817992208413),(200,34760417753075723381891134),(201,27716862011),(202,9335115471219240378523),(203,91819019944070),(204,94018043199622),(205,34760676011998004210286618),(206,1139535512979595432),(207,156547503123621811077211596800599509188642),(208,14905419600110310195234),(209,1139543211641249949),(210,8892344070006086434985),(211,99515601338502),(215,495449291230937150),(216,9335137998014946959561),(218,132503701921927),(220,161630893957126),(222,132502493708423),(223,911194596387658596399815712833),(225,279807698138956480216125546510),(226,4243233078742872473638),(229,1053944575104409658),(231,4280162599537480450110),(232,554663029812898960733373071422),(236,623984045235574541775027241022),(239,103367400792108542871592982),(243,16108044399),(244,13651153631026661310514),(245,11208171617),(247,16174653579),(248,940939013525403961419945697309),(249,12765664862997775466522),(250,8855121769051915493463),(254,495431697299898416),(255,1053944578930204810),(256,495428948319354906),(258,106394770212927811797917783),(259,106394770266998495654314081),(260,76473450479738995181469877),(261,102816351092904),(262,129205167079578),(263,3579082731499056414794),(265,98967926169768),(267,1441187618846343197),(268,98967590625448),(269,7870367244415686452792808050016273),(270,16980074669),(271,1135037413930401981),(272,6368939089060312379133258705018920),(274,1080966725309087856),(275,3800425643785434152982),(278,1585333595798208599),(283,542264284909772317393349492758),(284,495431697299898424),(286,4612172457769041354800),(287,98967590600846),(289,19647332235251280530194458),(290,986391134141218973),(291,4058720595413104574493),(293,648580476197937201),(294,4464607515128875319358),(299,123157785288762),(300,111229440054850445705224209),(303,510089331487809592899022602296),(304,76170591758937147942109244),(306,1053957225595887754),(308,1237130),(309,80273879416966),(313,981870488727281691),(314,8053293072),(316,109412029908202684592807978),(317,1085470326547366054),(318,896334482500707629042877595690),(320,126034796609696959604080660),(321,139102986379445),(322,16174629033),(323,4612167953620597448730),(324,1261703),(325,62266763696777452650479633),(326,2880342351894699334835348678598682),(328,9335137989766931775669),(329,34760676084064395414978602),(330,139104395591853),(332,886401642377635723551718563878),(334,14698373255),(335,101167016517782),(337,102815747072154),(338,129207247683771),(345,15772278935),(348,623987673341045829434878722110),(352,120960977674442),(355,34760676007492755315474454),(356,34760676039020701486325822),(361,61484137322088339470216040594304098331),(362,1008919576429928526),(364,1414163272302936090),(365,139104395944141),(367,2515288693821595278891962281033762),(380,57493857411620293063866376159171895322),(389,1441187619047702576),(391,15772278923),(399,139100771729565),(402,563010430923399216),(404,837753097937174585),(408,113262583472192),(409,4464621029226359275576),(411,1080969475833340048),(414,119860592762970),(416,792349332072929274772731707448),(421,9335137990317962666160),(422,1135039063264977035),(423,129205166858375),(430,14499591248083033849922),(443,5755947164180303822876),(462,111225640025575109828288529),(465,856689267750810177992959418397),(466,8707921672962785812686),(473,886401642377635721902182555727),(479,59485914384889072778679350120191549519),(482,1139539913509396685),(487,15771852939),(492,13355938164155175641165),(493,10134601866),(497,8043645193034236928064),(498,932356733631840395),(500,1585335794821455960),(517,8855301932278463569979),(532,7600743172037384085561),(546,1139543212648104124),(549,13577348635934797389872),(555,13208413754460270542886),(557,1080987069696835665),(560,11806461178467313852433),(565,9298140911124588765262),(566,702645112874147868),(574,1414190210337841178),(598,1558295504352788506),(602,9298244509315355771048),(604,37783396492986989851140125),(609,37783396492997435614281784),(611,132506990543048),(612,13355938164155175542861),(620,120410080493714),(644,4058720581118044012573),(653,13892796563),(658,12765628834750780792858),(666,495431697098473501),(667,114363102052491),(674,12550865043),(700,59822521210098784988871188381136650310),(701,37783396492997435882717244),(707,10536927256),(717,16174620811),(725,114852565094406981922807837),(728,307042076882487431396084695084),(729,123159127646304),(739,1053962173464789126),(755,37783396492990289057349692),(764,13825409135),(765,131951731302511),(779,279807698175818435469571981360),(793,508960090113040446),(813,12618036865563303231567),(816,11812552719),(820,1085491219147350155),(828,6863017556718577172626),(829,14499438098204019736582),(834,15089887040847405711394),(836,138552290541679),(839,3547451),(851,3514653),(853,14499591230488700059682),(854,277331515939561726010775109666),(857,3186983),(859,981853445089402973),(862,13892927537),(873,1053944578527314058),(874,698133817538314330),(877,14020088512500852293692),(878,113813010907271),(887,3547457),(888,1080944184179867760),(891,1139543212648317130),(892,80273610948728),(894,131953878491194),(896,1053922586415644778),(906,3383639),(908,1053965465825337440),(910,3514711),(916,3514715),(925,4612181467718820233278),(927,12766061192959392145434),(928,132505044336774),(931,3449191),(932,3481959),(950,131956495745048),(955,113813010628742),(967,9335133493863080468652),(970,864795044720476312),(972,6936818042713054429334),(978,3383667),(979,623989789920902258463635366022),(985,8892384605701536342214),(1000,129204428611723),(1043,927821796849270862),(1060,2454431560583041301546289728946210),(1068,131956428628064),(1170,16107815023),(1173,1612349146718330915),(1177,123152886472800),(1180,1080987066072694873),(1181,3449209),(1182,3088705),(1207,129205166981262),(1209,8855419025868775497821),(1215,13893189830),(1216,986399381686542483),(1224,8154325639884241059904),(1225,1139543212648366288),(1227,80273610948694),(1229,3514721),(1232,3481935),(1237,4868360204402791544166196729479310),(1239,1085481323139809415),(1245,1008886590141939808),(1249,13960339658),(1267,13892796566),(1273,11409744014),(1279,1053947873639292992),(1280,102814740168794),(1283,12550586507),(1286,11806479223652350410805),(1301,11476852874),(1303,123709756661965),(1306,837755299443515453),(1316,13208413754460270772294),(1321,3481969),(1322,1135030266030686301),(1325,3449203),(1336,103366643630227),(1347,14698537099),(1357,227),(1360,129207784136843),(1362,15771943051),(1364,72846488503903778604712080),(1368,1139543212648317098),(1379,3481963),(1387,3416427),(1392,7084401006900703273116),(1416,108202919603130170765598758),(1418,8634067138824709456076),(1424,132505110650929),(1434,11342585998),(1436,1139539913509298381),(1460,102816350814342),(1471,981886983818403975),(1491,111829918476953286232129607),(1495,1139543212648267957),(1501,139104060408025),(1507,12349489287),(1508,130305953980587),(1518,1085497267132694729),(1526,8634062628074497917066),(1527,8634067138824843673804),(1532,1441220604597854256),(1533,1585329197751697487),(1541,4611978784841981575194),(1543,9298240006267967594703),(1549,986391134543888539),(1562,8634058125023820988550),(1570,12618090910408166268998),(1571,309521584070535900716010537016),(1577,1062978719373934731),(1602,1053944579198648486),(1603,132502292406414),(1606,13960339654),(1608,8670987648019868377226),(1618,9298023808193931911324),(1639,9298244509316563935374),(1642,15637995654),(1645,62267059155462897364172935),(1649,132506923581613),(1650,623989789920938291659305222299),(1654,103366643785875),(1662,102815814008966),(1675,837764649587949706),(1680,67706708771822276411113530),(1685,101716235460750),(1689,16980517037),(1690,139103993348269),(1693,1008891537675518010),(1697,927820696129380433),(1703,113809252499590),(1704,11409866887),(1714,1058466322915647630),(1722,13288669319),(1724,123155503587415),(1728,120407731691654),(1729,15033630809),(1733,105559626555456),(1747,108203104102101054196080678),(1749,515045623493168444301780860954),(1753,9298086833846011830353),(1759,16174629009),(1761,12322888959833724805134),(1766,96768231587979),(1777,13892976775),(1780,8892389113150192607367),(1785,13577312602188029632529),(1807,837753100084912186),(1819,129207784562827),(1830,134702658117778),(1832,8855328947281171587153)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2441721 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x146a033c1e30d79 0x220203ac9250246 0x19c16c407782f2 0x14377868f0616) (w 0xeb404a877680cf 0x16c033872b095a 0x219c02889251102 0x1d42fd8117044a)) (q (w 0x235400488c308b2 0x85a02dc01f0092 0x5d4372881100ca 0x19e00280511102) (w 0x1fbc033812313cd 0x1d607d805b00c6 0x5b43e5800500c1 0x22bc02d806302d2))) (q (q (w 0x19c3f7406180ea 0x186030805b00c6 0x55c48c831f12e5 0x12446a826d0e76) (w 0x2394030886700b6 0x12600280631272 0xba417780650471 0x4d402d80630fde)) (q (w 0x1dc002806110ce 0x340048b690092 0x302024c06110ce 0x14185405b800a) (w 0x18e002815680c3 0x1cea032c0050985 0x140ba4067800a 0x1de002818080eb)))) (q (q (q (w 0x61203cc0050305 0x41ae4097800a 0x26e000867a8133 0x283204ec0050321) (w 0x1462340a3800a 0x2a6000819e814f 0x212205ac005035d 0x140e240bb8002)) (q (w 0x31e00281ce8183 0x7f2066c0050af5 0x42d840d3800a 0x366002833281af) (w 0x18ca06ec0050c2d 0x1403640e3800a 0x39e00282b880db 0x412075c0050335))) (q (q (w 0x141a040ef800a 0x3fe002846081eb 0x89a082c0050435 0x1411b410d800a) (w 0x31600080c4821f 0x70a088c00503b1 0x1411c4121800a 0x36e00080da825f)) (q (w 0x13a0a5c0051a41 0xdda000c0050002 0x14048404f800a 0x53e00281608123) (w 0x91a055c0050155 0x141214151800a 0x1a6002806882af 0x7420aec0050499))))) (q (q (q (q (w 0x14084415f800a 0x586002825e8213 0xda0b1c0050515 0x141634037800a) (w 0x5d6002829282d7 0xb220bcc0050519 0x14050417b800a 0x2860288d8a800b)) (q (w 0x4820bac5cf02e9 0x172414c41218ba6 0x62e8800082fb 0x4ba0c0c2ab00b5) (w 0x1fc643418385de 0x19e40eb823e80ff 0x5dc19b4185845e 0x345c0c2822f00a2))) (q (q (w 0x704047896f000e 0x17bc1d2418d8012 0xe64018418f8876 0x8f43444191874e) (w 0x33940b2419b822a 0x63c1af83610322 0x23c0c6822f1536 0x10466d41918382)) (q (w 0x345c0c281ab0322 0x240c6807f000e 0x6460e0808f12de 0x1544d78593098d) (w 0x67c0b98190833f 0x6341178a9b031e 0x82404781c10462 0x8bc118818f033e)))) (q (q (q (w 0x2a6c0038d17030a 0x23c4b78009031a 0x140c5d7418f8382 0x164c5ee84c68323) (w 0x1020cfc53b0582 0x110c1c0803102e6 0x1fc0d58231033e 0x345c0c2818f1bd2)) (q (w 0x23c4b78009000e 0xcc2018c18d0382 0x804429419b8336 0x165c2d0819b01a6) (w 0x51c0b28117099a 0x64401884db0a0a 0x63454d818f1bd2 0x345c0048051030a))) (q (q (w 0x8c40f1800712de 0x704047822f0466 0x974140403181fa 0xbc4157861901aa) (w 0x1ae404d80990d56 0x6dc06040998372 0x3560fd8c528137 0x11ac34485d30d6d)) (q (w 0x55e1778156831b 0x136c2708baf10d9 0xcac0c38290831f 0x1b626d806c830f) (w 0x13e40b804f1021 0x3112031c06d00c5 0x116430580a9174e 0x1e9438a84e100ce)))))) (q (q (q (q (q (w 0x3ba033c3e90e62 0x116425c406d8466 0x66e11980d28153 0x67e5fd822d1165) (w 0x1820d4c2b7042d 0x24f408340618dde 0x17c4119856717f2 0x41a0d5c60b0bea)) (q (w 0x1bbc49d8bf91642 0x168409587a10f3a 0x6ae30582f70356 0x140c4c881470db5) (w 0x14a425e84db0a0a 0x1f4177819a835b 0xd8423d81870c9e 0x142c58a81a317de))) (q (q (w 0x11640c7820e830f 0x6f400e8257047e 0xeb4671801b0126 0x2a6c37b83c710b6) (w 0x72049c85d10d6 0x63e15481b71622 0x8842fe80b90255 0x179c24f801c8173)) (q (w 0x45434482f70bf2 0x7412b80668337 0x169c2c640679032 0x14c2c541a383ca) (w 0x369c2d0857102ea 0x217c64281b701c2 0x14e03e827110ca 0x6e431780190219)))) (q (q (q (w 0x14fc1b980c10abe 0x4c410882de80fb 0xabc15a833f0896 0x169408541758ad2) (w 0xa54197410b8992 0x6c40c8844515c2 0x264c1cd84c68323 0x40402a41af8b6a)) (q (w 0x28d2080c43b199e 0x20020d8c40b0b96 0x27fc05f41b38ba6 0x16d41e28aa8817f) (w 0x22942e688e48373 0x4ec1e684d88377 0x127c025400d801a 0x2544d589c28097))) (q (q (w 0x6cc406413b878e 0x1f4c0c487e28367 0x44400a82d48387 0x215c70f814e802b) (w 0x62446c41118f6e 0x1fd20a7c86b123e 0x1ca401041898386 0x394449c80ca8387)) (q (w 0x8bc017816702d2 0x1b94398805b0466 0x2394028807500be 0x84406b402f811e) (w 0x17e0d78c8c80b7 0x17a06bc42301b9 0x90406b40dd8876 0x219c42b87b70ad2))))) (q (q (q (q (w 0x1bc6e140d790c6 0x7160b68814835f 0x71e12081770f9d 0x1ee20e6c1670fb5) (w 0x17bc36e41cf82d2 0xf1c6b287410b2e 0x58c3dc41d1812a 0x7343fe416381e6)) (q (w 0x74e12080ee839b 0x1ec20eac13713cd 0x8c43841d79be6 0x59c3dc83e30842) (w 0x127c03141d982de 0x12bc0f881cc80c7 0x39e44380e710ea 0x3cc4388421039d))) (q (q (w 0x424073822d0046 0x1d43cb873110ee 0x8439480350d1e 0xa0c0c240e7910a) (w 0x353c72681c1178e 0x54c0aa81230c9e 0x46a079c9e7012a 0x14443b802316fe)) (q (w 0x1ddc0578de28047 0x2541e3813b1aca 0x7cc42c81c2815f 0x1c43bb88cb075a) (w 0x7407980af16fe 0x2a6c71b8b391a6a 0xacc4f38117012a 0x345c19b8184815f)))) (q (q (q (w 0x48c6a781c11bc6 0x279c04a805102d2 0x1c442c82608277 0x279c09d814716fe) (w 0x2bc607834d0566 0x5c2057ca9b00a2 0xdb4369897f0792 0x24cc0be855f036e)) (q (w 0x2384474871911c6 0x254040807111ca 0x2bc0f380770e8e 0xb4c0f940af803e) (w 0x1dc52d80210e52 0x4ee22c807915ae 0x2a1c1ed81d504d5 0xca40e94153812a))) (q (q (w 0x214c43386fd0f6e 0x1cfc3bb415580a2 0x2540288875003a 0x45c057803102a6) (w 0x20120b8c2b313ce 0x7cc46c87e30352 0x5c400e8777075a 0xd401086ef0e52)) (q (w 0x45c0b6803102a6 0x5cc0bb815513ce 0x5c604a80af0566 0x7cc12580610e55) (w 0x1ddc6a783ad0092 0x5640d8801d061e 0x1440aa81710056 0x5cc0b6803102a6))))))) (q (q (q (q (q (q (w 0x45c0578177012a 0xae00f82b313ce 0x1ddc2e3805707c9 0xac04a808102a6) (w 0x11140ab80228057 0x3cc0f181170466 0x2b406880930872 0x37402f8ab113ce)) (q (w 0x25454d82b30b6a 0x238a02fc02b1a66 0x33c38c88cb0276 0xeb402b803b10ba) (w 0x20400e8777186a 0x2040a9809500af 0x19a44f9853680c3 0x10ec02a80bd07aa))) (q (q (w 0x17c040815300c2 0xaa02fc0950056 0x19c436406183a2 0x19e435885d10b6) (w 0x212c46c80b71029 0x6c0bc812d11fa 0x232c05488068127 0xca056c8e911d6)) (q (w 0x247c46c88150826 0x8c056801b0126 0x48c1d6814714aa 0xac0288d4f0eee) (w 0x279c1e78117012a 0x184033801d0566 0xfd402f85811536 0x3c422c8daa8047)))) (q (q (q (w 0x1046058d7511b6 0x8cc0b381e31b06 0x6f45bf808b0462 0x7046f1811900fe) (w 0x7403380230012 0x160404a802b07ea 0x2a6c02f8061022e 0x2615989e7079e)) (q (w 0x15464683c30f4d 0x184004843b0062 0x2a6c01582b313ce 0x15a004c05f012a) (w 0x24040810102a6 0x7c04a802b00be 0x54406d80e48013 0x142410b84e3023e))) (q (q (w 0x844cd86a705ea 0x49440a80750dca 0xec47e884b11b2 0x2a43e940238036) (w 0x38a015c7f50fc6 0x14444088710142 0x5bc21440338012 0x127c455845b01b2)) (q (w 0x7400488b3002e 0x16c06940178066 0x1f3c120809f064a 0x95c24b849d02de) (w 0x107c071815d1b06 0x1cc43b3819f002e 0xcc00e800900ea 0x5e00489250b02))))) (q (q (q (q (w 0x1c0e0808f0da5 0x5bc3f7404180e2 0x574017845b056e 0x7ac55286f1124a) (w 0x10400b89170092 0x5e0198009003a 0x35e43f282b701f1 0x96449987c302de)) (q (w 0x14443b802f91d2 0x1d43c38767114a 0x240dd88e5003a 0x5d40774017802e) (w 0x158a019c32501a6 0x1d9c3a4813100de 0x25c2b484230242 0x22143dc803d0326))) (q (q (w 0x144429887110fa 0xca2020c01d0012 0x5c43580d702e6 0x1f7a02ac009124a) (w 0x75a02bc8b30156 0x205202dc5690156 0x15a02fc1c70a6a 0x16e281817300b6)) (q (w 0x13c06981a9007d 0x5c0288173028e 0x1faa01fc1930dca 0x140c0b9805b0156) (w 0x5c0b6805f007e 0x1540c98767003a 0x5dc00489250082 0x5dc020403f802e)))) (q (q (q (w 0x218c1ce87b68083 0x13e004886b10ae 0x15a44958a530065 0x4a019c0970e92) (w 0x6dc0058aa50166 0x77c04e84570032 0x9043de87c106e6 0x26842c080310066)) (q (w 0x24ac01087290e3a 0x2e04b87490ad2 0x10bc1dd83790131 0x4ec524810b0422) (w 0x5f422580d30262 0x228c12080ff0a7e 0x1e400487bd115a 0xd43778ac714a6))) (q (q (w 0x25c3a485691256 0x4c1d981be8027 0x294c00485690016 0x712005c0970e92) (w 0x2c3e782410a6a 0x161c51a400b82ee 0x90407780d3056e 0x13c00589090f8e)) (q (w 0x10404b8a5302ee 0x1dc52d801d0286 0x244928017007e 0x3401886f08017) (w 0x23c37840138092 0x660248059045e 0xcdc07782ab0cf1 0x5c0bb80190466)))))) (q (q (q (q (q (w 0x6602480511102 0x3a407b81f50219 0x243406081b70032 0x5c00e815b0026) (w 0x241400488af124a 0x1db2009c00b122e 0x235400e809d094e 0x22bc48289170026)) (q (w 0x7c00480170016 0x4e100814a8017 0x4c198819b0b65 0x4dc0268a55028e) (w 0x6640b48165022e 0x2402887d11456 0x7046df81e31536 0x954041822f02de))) (q (q (w 0x37340ff40138016 0x5e005822f1a66 0x23413481ef0291 0x8bc0e08b351b02) (w 0x36fc0418255002e 0x8c08d40198016 0x2954130814b0047 0x5c0b481470032)) (q (w 0x8bc0e0801300f6 0x36fc041816f04aa 0x4e005800900a2 0x93c11f819502c9) (w 0x3540dc82231456 0x16d402686f71562 0x5e00580091a66 0xad411a86ad0255)))) (q (q (q (w 0xdc27d860b0146 0x23ac07a87c30266 0x20c443b88e9100e 0x1cc43cb820510ba) (w 0x175400480750dca 0x6602881470016 0x16cc344804b0365 0x7400c81150bf2)) (q (w 0x26ea00cc00902ce 0x108413a40338036 0x594047801b1166 0x514065810f01d2) (w 0xfe03a87310252 0x10617b860b0121 0x21dc47488eb0fca 0x112024c05110ba))) (q (q (w 0x4542fc86890082 0x10600480510662 0x124020803f0029 0x64004801d1b06) (w 0xb43f240158b02 0x217443b88e911d6 0x1443728731040e 0x6340cd402d8012)) (q (w 0xb403a83310b66 0x160400b8019002a 0x4c54d800900a2 0x1f24210815c802b) (w 0x8b200bc911115a 0x144442810903b2 0xaac26d80b08033 0x1cc4031822d0036))))) (q (q (q (q (w 0x6bc060402d80ea 0x1f3c1b985090842 0x21ac4598909102a 0x1cc400b8019005a) (w 0x1ec04b89a100ea 0x1acc03e40198012 0x1f0c17a82b5020a 0x201c47080f511c6)) (q (w 0x20c443b88a511d2 0x7400c885d11ba 0x1d2403a86e500a2 0x59c004807b012e) (w 0x14401f818a8033 0x6a4403402d8012 0x21dc47487e5030e 0x746c1802d10ba))) (q (q (w 0x1b94005805105b6 0x64004807b00ea 0x8c2016c013002a 0x1c0e0808f03fe) (w 0x1440118110807f 0x168407040238012 0x78c2c582330456 0xadc13c83b501de)) (q (w 0x1c643f288cb11c6 0x21dc45288e911c2 0x64016803f0046 0x4c00580511a66) (w 0x2403d8097158e 0x6ac6a14019802a 0x2d407384131b66 0x5c0b38d830222)))) (q (q (q (w 0x1cc40058051040a 0x74004807b00ea 0x5ec05d855e802f 0xdcc36d81a307b2) (w 0x1c6447182f70146 0x229447488e111d6 0x5c42e883110ee 0x1e5c3728051003a)) (q (w 0x25c563874900ea 0x5400c800900f6 0x6a43f640138026 0x4a00ac865101e) (w 0xb6c58a401782ee 0x2c00480510322 0x30c08e847c8033 0x13ec158856f0176))) (q (q (w 0xdc03281070256 0x6444381470c16 0x196c076844f08a6 0x21f400e84a7021a) (w 0x244388879103a 0x1a3c3c381730fb6 0x1ff4010871d006a 0x64c3cb81ad02da)) (q (w 0x4c028888510a6 0x85c317855e8047 0x1f4c1b9853f0cb6 0x2ac02b87d90fd6) (w 0x6400e8015089e 0x2402885030322 0x2c0b9816d0046 0x1d2403a86e50026)))))))) (q (q (q (q (q (q (q (w 0x66010871d012e 0x4ac27d807d0d59 0x8d430580370d66 0x1ec43fa801d020a) (w 0x1f9c3f587d50fbe 0xad415b832908da 0x51c09780d3055e 0x1b943cb87490032)) (q (w 0x240288075012e 0x5b401180170baa 0x66009800b02e6 0x34cc488809b1909) (w 0x242400580510322 0x2e420c8dc2805b 0x3ec0b2818f00e6 0x88437c86d504b6))) (q (q (w 0x17542c08031001a 0x212c47e84bd0016 0x64c3cb80091166 0x268401a868f10d6) (w 0x3600e80970e92 0x15e4037841d1b85 0x34488853f0182 0xdcc3a8802d123e)) (q (w 0xab44848685003a 0x8cc11d82350556 0x14d409789a10e92 0x212c47e85d5012e) (w 0x5c3e780091166 0x5b440a82f50fe6 0x8c009800b02e6 0xcc2006c01910d6)))) (q (q (q (w 0x1a2200cc00900a2 0xbd415b84a7014e 0x6cc022801d0322 0x24028807b022a) (w 0x4c0b6800b02e6 0x242fc800d0032 0x5b4009400d801a 0x221c02680048033)) (q (w 0x21d43fe80270b56 0x2c004805110a6 0x62419440239536 0x51c09782b702e6) (w 0x1a3c0048051009a 0x640118a9b006a 0x1d43cb80210e52 0x9e0058013001a))) (q (q (w 0x3bc119823500a5 0x1edc19488630396 0x25c56387490016 0x1442148160805b) (w 0x129c04e40378012 0x85c51a87d3100a 0xdc03a86e5025e 0x11b41d187e2807f)) (q (w 0xb400e803f056e 0x1b9401380151a66 0x8c00b8173006e 0x1d43cb80210e52) (w 0x3400980190016 0xca401587e0802b 0x540a3812f056e 0x14400c802302e6))))) (q (q (q (q (w 0x3403a87970026 0x420e80c48027 0x19840d0891100d2 0x80c11981c9009a) (w 0x14d410b814f03c6 0x1a3c394805d029a 0x9cc40a86e50f2e 0x6403a80350042)) (q (w 0x21ac0058a9b1212 0x212c028888511fa 0x3446c80091166 0x600b80130f9e) (w 0x1a2425c84590039 0x45419e81b3009a 0x2c0048a9b00f6 0x17e400c8001001a))) (q (q (w 0x600f80010012 0x260f7859b001d 0x2005c2cd0001 0xc64000400d84ce) (w 0x4e18b8000801f 0x200ac1f90001 0x4fc00040178282 0x7609e80008033)) (q (w 0x2011c1390001 0x49c000402785c6 0xb609a80008057 0x201bc2e70001) (w 0xba4000403f85d6 0x11617680008083 0x2024c2e50001 0x7dc000404b83da)))) (q (q (q (w 0x13e1368000809b 0x2029c31d0001 0x2804000405585c2 0x166538800080af) (w 0x2005c00b1a75 0x25bc000405b9922 0x17e089800080bb 0x2030c20b0001)) (q (w 0x33b400040639302 0x19e60d800080cb 0x2034c0df0001 0x1514000406f940e) (w 0x1e6052800080e7 0x203ec2a50001 0x3240004081841a 0x22e12280008107))) (q (q (w 0x2046c7990001 0xa8c0004025804a 0x24e0ce80008123 0x204cc29d0001) (w 0x874000409b84f6 0x2860818000813f 0x2014c0290001 0xd3c00040a3836a)) (q (w 0x1ae0358000814b 0x2043c0870001 0x33f400040438086 0xe0018000814f) (w 0x2054cb690001 0x1e3c154400182fe 0x93c1a584d68157 0x3c16d821907a6)))))) (q (q (q (q (q (w 0x58a056c04d002a 0x21dc119825501a6 0x24c55840af81a6 0x26c54d80028127) (w 0xaa2001c0150102 0x17c0d380a50382 0x18401b8093066a 0x5c00c80670492)) (q (w 0x54142808b0006 0x18c5f6400380a2 0xb6c02680ad07a6 0x66048822a802f) (w 0x5e0018d33002e 0x20c0a48085053d 0x12c0268bed009e 0x23aa01bc0170006))) (q (q (w 0x7ac12d871903d2 0xdc03580450456 0x1ec03b8a5b002e 0x4c05740178006) (w 0x10410982ef015a 0x9241278061008a 0x1ec02880170466 0x1be2001c003003e)) (q (w 0x2a8402d40138066 0xa400d8042802f 0x5c003803a8067 0x1e00a803300b6) (w 0x6c02680871869 0x19200dc0290066 0x3aa008c01100a6 0x138c292403389c6)))) (q (q (q (w 0x1d9c3c3802e806f 0x1d402888771172 0x940388925114a 0x26400e81530006) (w 0x2a6c003801a8007 0x33c6c1816a800f 0x279c00080e901ee 0x1c46588b90016)) (q (w 0x1e04a8029003e 0x200a005c2890075 0x230445b88a1006e 0x228c01988008037) (w 0x62c12780a0805f 0x28c03f8231045e 0x57c017841f004a 0x1ec01087290036))) (q (q (w 0x23c0e0801f00ba 0x8c016801301fa 0x14400581170056 0x224054400b800e) (w 0x60008081011e 0x2742af8629018d 0x7c29f874908b2 0xdcc46588e3012e)) (q (w 0x229403e88b911c2 0x1c00588e90b66 0x99429d40038006 0x9f443f400789ae) (w 0x4e01e80be8017 0x6e38083bf104d 0x21d43fe8287110d 0x692017c87f10e2))))) (q (q (q (q (w 0x3c0088463049e 0x88c2fa400f808e 0x29c0078101043e 0x1a40548045145e) (w 0xc21d8029150e 0x335411185f6801f 0x1ecc014804d186a 0x112008c0030876)) (q (w 0x17dc124803380c2 0x3c00882850072 0x2eea007c0030876 0x140c26b80071792) (w 0x65a003c04d0006 0x27c01940118382 0x11465280188067 0x66028808b007e))) (q (q (w 0xbbc06982330969 0x4e0098884806f 0x8bc15482330301 0xaac0c180588073) (w 0x279c00f80730026 0x1440268a2b014e 0x79c04b87490512 0xee02280138002)) (q (w 0x1bc04482a10461 0xa24009803b0152 0x8bc036802e8027 0x23c01482ab0156) (w 0x28ac05381e7178e 0x54025802700aa 0xac00e811700a2 0x4c011802d0022)))) (q (q (q (w 0xc46a78016802b 0x5e0168023003a 0x8c00e80290b8d 0x5cc69587948053) (w 0x3f40478bc7011a 0x6c4cb402b80a2 0x3544016802300f2 0x79c04b87490052)) (q (w 0x7c0128a9b002e 0x8c0168011002a 0x2a009c0030026 0x2141778007025e) (w 0x1cc11182ab00b2 0x13451580a702ca 0x7c02881e30096 0x1ec04b8ac70512))) (q (q (w 0x1e0008013001e 0x21d43fe84ed0199 0xbbc0b68037110e 0x1ec00f80510092) (w 0x640358001001e 0x1c14280030066 0x2405440018026 0x4c1448001001a)) (q (w 0x29c04780388003 0xb400880271456 0x14408b80050046 0xa403d80350dde) (w 0x400e8a9b002e 0xbe44cb40058006 0x1404d802b00ae 0xa403d80210e52))))))) (q (w 0x8c01680170022 0x7c54d8001022e 0x30026 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H4_R1.H4 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z415 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z441 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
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
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z680 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z807 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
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
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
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
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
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
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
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
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1377 := (m.upC 26 1 [27, 10, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2015 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2018 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2981 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3057 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3083 := (m.upC 59 0 [57, 63, 43] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3088 := (m.upC 59 0 [63, 51, 43] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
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
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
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
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h23 h59 h61 h79 h80 h87 h91 h95 h97 h111 h119 h123 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u27 := (R u91 Z1341 91)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u124 := (R u127 (R u123 (R u91 Z3051 91) 123) 127)
  have u121 := (R u127 (R u123 (R u91 Z3057 91) 123) 127)
  have u115 := (R u127 (R u123 (R u91 Z3062 91) 123) 127)
  have u107 := (R u127 (R u123 (R u91 Z3063 91) 123) 127)
  have good : Claims4 f s2441721 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z3949,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1076,Z1984,(R (R Z2933 u59 59) u61 61)⟩,⟨⟨Z333,Z4075,Z333,Z333⟩,Z1311,(R u98 Z2160 98),Z3325⟩,⟨⟨Z573,Z4152,Z573,Z573⟩,Z1513,Z2357,Z3658⟩,⟨(R u80 Z817 80),(R (R (R Z1793 u97 97) u107 107) u115 115),Z2700,Z3848⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3989,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u87 Z1156 87),Z2020,Z3010⟩,⟨⟨(R Z377 u16 16),(R Z4103 u107 107),(R Z377 u16 16),(R Z377 u16 16)⟩,(R u91 Z1381 91),Z2230,Z3445⟩,⟨(R Z639 u15 15),Z1538,(R u63 Z2390 63),Z3733⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1837 98),Z2753,Z3879⟩⟩,⟨⟨⟨(R Z193 u66 66),Z4008,(R Z193 u66 66),(R Z193 u66 66)⟩,Z1202,Z2051,(R Z3199 u61 61)⟩,⟨⟨(R u65 Z437 65),(R Z4119 u107 107),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u91 Z1425 91),(R Z2297 u61 61),Z3525⟩,⟨Z664,(R Z1627 u16 16),Z2511,Z3774⟩,⟨(R u91 (R u87 Z960 87) 91),Z1880,Z2794,Z3908⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4058,(R u65 Z239 65),(R u65 Z239 65)⟩,Z1254,Z2086,(R u63 (R (R Z3247 u59 59) u61 61) 63)⟩,⟨⟨Z491,(R Z4135 u115 115),Z491,Z491⟩,Z1481,Z2332,Z3608⟩,⟨(R u80 (R u79 Z755 79) 80),(R u98 Z1736 98),(R Z2616 u59 59),Z3816⟩,⟨Z1021,(R u34 Z1918 34),Z2871,(R Z3929 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3953,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z1083 18),(R (R Z2005 u111 111) u119 119),Z2965⟩,⟨⟨(R u87 (R u79 Z340 79) 87),Z4079,(R u87 (R u79 Z340 79) 87),(R u87 (R u79 Z340 79) 87)⟩,(R u82 Z1323 82),Z2175,Z3333⟩,⟨⟨Z581,(R (R Z4156 u115 115) u124 124),Z581,Z581⟩,Z1519,Z2363,Z3682⟩,⟨(R u80 Z821 80),(R u34 Z1800 34),Z2710,Z3859⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z3995 u107 107),(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R u87 Z1176 87) u95 95),Z2027,Z3085⟩,⟨⟨(R u80 Z388 80),Z4107,(R u80 Z388 80),(R u80 Z388 80)⟩,(R (R u91 Z1388 91) u95 95),Z2235,Z3458⟩,⟨(R u79 Z648 79),Z1542,Z2435,Z3739⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),Z2763,Z3883⟩⟩,⟨⟨⟨(R u1 Z205 1),(R Z4012 u121 121),(R u1 Z205 1),(R u1 Z205 1)⟩,(R u87 Z1212 87),Z2061,Z3223⟩,⟨⟨(R u65 Z447 65),(R Z4123 u107 107),(R u65 Z447 65),(R u65 Z447 65)⟩,Z1437,Z2307,Z3559⟩,⟨(R Z692 u16 16),(R Z1632 u16 16),(R u34 (R u18 Z2551 18) 34),Z3789⟩,⟨(R u18 Z981 18),Z1893,(R u63 Z2808 63),Z3913⟩⟩,⟨⟨⟨Z261,(R Z4062 u121 121),Z261,Z261⟩,(R u91 Z1264 91),(R (R Z2115 u97 97) u121 121),(R u63 Z3268 63)⟩,⟨⟨Z512,(R Z4139 u124 124),Z512,Z512⟩,(R (R Z1496 u95 95) u125 125),Z2337,Z3616⟩,⟨(R u80 (R u79 Z805 79) 80),(R u98 Z1742 98),Z2652,Z3827⟩,⟨(R Z1044 u23 23),(R u98 Z1932 98),Z2883,Z3933⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3957,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u18 Z1094 18),(R (R Z2010 u111 111) u119 119),Z2971⟩,⟨⟨(R u79 Z344 79),Z4087,(R u79 Z344 79),(R u79 Z344 79)⟩,(R u82 Z1331 82),(R Z2195 u59 59),Z3341⟩,⟨⟨(R u80 Z597 80),(R Z4160 u124 124),(R u80 Z597 80),(R u80 Z597 80)⟩,Z1528,Z2371,Z3688⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1813 34),(R Z2726 u61 61),Z3863⟩⟩,⟨⟨⟨Z139,Z3999,Z139,Z139⟩,(R (R (R u87 Z1181 87) u95 95) u119 119),Z2031,(R Z3092 u59 59)⟩,⟨⟨Z402,(R Z4111 u121 121),Z402,Z402⟩,Z1410,Z2243,Z3493⟩,⟨Z653,Z1548,(R Z2460 u16 16),Z3758⟩,⟨(R u82 Z912 82),Z1855,Z2778,Z3895⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4016,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u87 Z1216 87),Z2065,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨Z455,(R Z4127 u115 115),Z455,Z455⟩,Z1453,(R (R Z2323 u111 111) u125 125),Z3582⟩,⟨(R Z697 u16 16),(R (R Z1654 u95 95) u128 128),(R u98 (R u82 Z2577 82) 98),Z3800⟩,⟨(R u82 Z998 82),(R Z1900 u97 97),(R u63 Z2820 63),Z3917⟩⟩,⟨⟨⟨(R Z299 u66 66),Z4067,(R Z299 u66 66),(R Z299 u66 66)⟩,Z1288,(R u34 Z2131 34),(R u63 Z3272 63)⟩,⟨⟨(R u79 Z539 79),Z4143,(R u79 Z539 79),(R u79 Z539 79)⟩,Z1501,Z2342,Z3620⟩,⟨(R u80 (R u79 Z809 79) 80),Z1754,Z2656,Z3831⟩,⟨(R u87 Z1053 87),(R u98 Z1943 98),(R (R Z2906 u119 119) u128 128),(R Z3937 u121 121)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z3985,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1109 82),Z2015,Z2981⟩,⟨⟨Z369,Z4095,Z369,Z369⟩,(R u123 (R u91 Z1371 91) 123),Z2226,Z3417⟩,⟨⟨Z624,Z4164,Z624,Z624⟩,Z1533,Z2380,Z3719⟩,⟨(R u82 (R u65 Z862 65) 82),(R u98 Z1827 98),(R (R Z2748 u119 119) u125 125),Z3874⟩⟩,⟨⟨⟨Z172,Z4004,Z172,Z172⟩,Z1198,Z2043,Z3177⟩,⟨⟨(R u1 Z417 1),(R Z4115 u107 107),(R u1 Z417 1),(R u1 Z417 1)⟩,Z1414,(R (R Z2273 u107 107) u124 124),Z3500⟩,⟨(R u79 Z658 79),(R (R (R Z1574 u15 15) u23 23) u27 27),(R u80 Z2479 80),Z3762⟩,⟨(R (R Z938 u23 23) u27 27),Z1868,Z2783,Z3903⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4054 u107 107),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1234,Z2076,(R u63 Z3236 63)⟩,⟨⟨Z472,(R Z4131 u124 124),Z472,Z472⟩,(R Z1471 u61 61),(R (R Z2328 u111 111) u125 125),Z3595⟩,⟨(R u80 Z713 80),(R u34 (R u1 Z1669 1) 34),Z2597,Z3806⟩,⟨(R u82 Z1009 82),(R u34 Z1910 34),Z2862,Z3924⟩⟩,⟨⟨⟨(R (R Z321 u15 15) u23 23),Z4071,(R (R Z321 u15 15) u23 23),(R (R Z321 u15 15) u23 23)⟩,(R u18 Z1299 18),(R u98 Z2148 98),Z3318⟩,⟨⟨(R u91 Z546 91),(R Z4147 u121 121),(R u91 Z546 91),(R u91 Z546 91)⟩,Z1506,Z2348,Z3639⟩,⟨(R u80 (R u79 Z813 79) 80),Z1766,Z2673,Z3837⟩,⟨(R u87 Z1064 87),Z1970,(R Z2911 u128 128),Z3942⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R Z3950 u107 107),(R u1 Z16 1),(R u1 Z16 1)⟩,(R u18 Z1077 18),Z1985,(R (R Z2934 u59 59) u61 61)⟩,⟨⟨(R u87 (R u79 Z334 79) 87),(R Z4076 u121 121),(R u87 (R u79 Z334 79) 87),(R u87 (R u79 Z334 79) 87)⟩,(R u82 Z1316 82),(R u98 Z2163 98),Z3327⟩,⟨⟨Z574,(R Z4153 u115 115),Z574,Z574⟩,Z1514,Z2358,Z3670⟩,⟨(R u80 Z818 80),(R (R (R Z1796 u97 97) u107 107) u115 115),Z2703,Z3849⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3991,(R u65 Z118 65),(R u65 Z118 65)⟩,(R u87 Z1158 87),Z2021,(R (R Z3013 u121 121) u124 124)⟩,⟨⟨(R Z378 u16 16),Z4104,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u123 (R u91 Z1382 91) 123),Z2231,Z3451⟩,⟨(R u79 Z645 79),Z1539,(R u63 Z2394 63),Z3735⟩,⟨(R u82 Z901 82),(R u98 Z1838 98),Z2755,Z3880⟩⟩,⟨⟨⟨Z194,Z4009,Z194,Z194⟩,(R Z1203 u23 23),Z2054,(R Z3200 u61 61)⟩,⟨⟨(R u65 Z441 65),(R Z4120 u107 107),(R u65 Z441 65),(R u65 Z441 65)⟩,(R u91 Z1426 91),(R Z2299 u61 61),Z3546⟩,⟨Z669,(R Z1629 u16 16),Z2513,Z3784⟩,⟨Z970,Z1881,Z2802,Z3909⟩⟩,⟨⟨⟨Z244,(R Z4059 u115 115),Z244,Z244⟩,(R Z1256 u27 27),Z2097,(R u63 Z3265 63)⟩,⟨⟨Z495,Z4136,Z495,Z495⟩,Z1490,Z2333,Z3613⟩,⟨(R u79 Z761 79),(R u98 Z1737 98),(R Z2619 u59 59),Z3817⟩,⟨Z1023,(R u34 Z1922 34),Z2875,Z3930⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3954,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z1087 18),(R Z2007 u119 119),Z2966⟩,⟨⟨(R u79 Z341 79),(R Z4081 u107 107),(R u79 Z341 79),(R u79 Z341 79)⟩,(R u82 Z1325 82),Z2181,Z3335⟩,⟨⟨Z585,(R Z4157 u115 115),Z585,Z585⟩,Z1520,Z2365,Z3683⟩,⟨(R u80 Z829 80),(R u34 Z1801 34),(R Z2721 u61 61),Z3860⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z3996 u107 107),(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R (R u87 Z1177 87) u95 95) u119 119),Z2028,Z3086⟩,⟨⟨Z395,(R Z4108 u115 115),Z395,Z395⟩,Z1394,Z2239,Z3488⟩,⟨Z650,Z1545,Z2456,Z3741⟩,⟨(R u82 Z907 82),Z1850,Z2767,Z3884⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4013 u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,(R u87 Z1213 87),Z2062,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨(R u65 Z449 65),Z4124,(R u65 Z449 65),(R u65 Z449 65)⟩,(R Z1446 u124 124),Z2309,Z3560⟩,⟨(R Z693 u16 16),(R u80 Z1644 80),(R u34 (R u18 Z2557 18) 34),Z3791⟩,⟨(R u18 Z985 18),Z1894,(R u63 Z2811 63),Z3914⟩⟩,⟨⟨⟨Z262,(R Z4063 u124 124),Z262,Z262⟩,Z1267,Z2117,(R u63 Z3269 63)⟩,⟨⟨Z516,Z4140,Z516,Z516⟩,(R (R Z1497 u95 95) u125 125),Z2338,Z3617⟩,⟨(R u80 (R u79 Z806 79) 80),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2653,Z3828⟩,⟨(R Z1046 u23 23),(R u98 Z1936 98),Z2884,(R Z3934 u115 115)⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R Z3958 u121 121),(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R u82 Z1103 82),Z2011,Z2972⟩,⟨⟨(R u87 Z345 87),Z4088,(R u87 Z345 87),(R u87 Z345 87)⟩,(R u82 Z1332 82),(R Z2196 u59 59),Z3385⟩,⟨⟨(R u80 Z603 80),Z4161,(R u80 Z603 80),(R u80 Z603 80)⟩,Z1529,Z2374,Z3697⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1815 34),Z2736,Z3866⟩⟩,⟨⟨⟨Z146,Z4000,Z146,Z146⟩,Z1182,Z2039,(R Z3093 u59 59)⟩,⟨⟨Z406,(R Z4112 u124 124),Z406,Z406⟩,Z1411,Z2262,Z3495⟩,⟨Z654,Z1551,(R Z2461 u16 16),Z3759⟩,⟨(R u82 Z914 82),Z1856,Z2779,Z3896⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4050,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u87 Z1217 87),Z2067,(R Z3229 u128 128)⟩,⟨⟨Z460,Z4128,Z460,Z460⟩,Z1464,(R Z2324 u111 111),Z3589⟩,⟨(R u80 Z700 80),(R u34 (R u1 Z1663 1) 34),(R u98 (R u82 Z2583 82) 98),Z3801⟩,⟨(R u82 Z999 82),(R Z1901 u97 97),(R u63 Z2823 63),Z3918⟩⟩,⟨⟨⟨Z300,(R Z4068 u107 107),Z300,Z300⟩,(R u18 Z1290 18),(R u34 Z2132 34),(R u63 Z3273 63)⟩,⟨⟨(R u91 Z541 91),Z4144,(R u91 Z541 91),(R u91 Z541 91)⟩,Z1502,Z2343,Z3632⟩,⟨(R u80 (R u79 Z810 79) 80),Z1763,Z2664,Z3832⟩,⟨Z1057,(R u98 Z1948 98),(R (R Z2907 u119 119) u128 128),(R Z3938 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z3986,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u82 Z1113 82),Z2016,Z2989⟩,⟨⟨Z372,(R Z4097 u121 121),Z372,Z372⟩,(R u91 Z1375 91),Z2227,Z3422⟩,⟨⟨Z625,(R (R Z4165 u121 121) u124 124),Z625,Z625⟩,Z1534,Z2381,Z3721⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1828 98),(R Z2749 u119 119),Z3875⟩⟩,⟨⟨⟨(R Z188 u66 66),(R Z4005 u115 115),(R Z188 u66 66),(R Z188 u66 66)⟩,Z1199,Z2045,Z3194⟩,⟨⟨(R u1 Z420 1),(R Z4116 u107 107),(R u1 Z420 1),(R u1 Z420 1)⟩,(R Z1415 u27 27),(R (R Z2274 u107 107) u124 124),Z3517⟩,⟨(R u79 Z659 79),Z1606,(R (R Z2482 u111 111) u128 128),Z3763⟩,⟨(R u91 (R u87 Z948 87) 91),Z1872,Z2787,Z3904⟩⟩,⟨⟨⟨(R u65 Z233 65),Z4055,(R u65 Z233 65),(R u65 Z233 65)⟩,Z1235,Z2077,(R u63 Z3244 63)⟩,⟨⟨(R Z483 u2 2),Z4132,(R Z483 u2 2),(R Z483 u2 2)⟩,(R Z1472 u61 61),Z2329,Z3596⟩,⟨Z722,(R u34 Z1719 34),Z2600,Z3808⟩,⟨(R u82 Z1010 82),(R u34 Z1911 34),Z2863,Z3925⟩⟩,⟨⟨⟨(R u87 Z329 87),Z4072,(R u87 Z329 87),(R u87 Z329 87)⟩,(R u18 Z1302 18),(R u98 Z2151 98),Z3319⟩,⟨⟨(R u91 (R u79 Z550 79) 91),(R Z4148 u121 121),(R u91 (R u79 Z550 79) 91),(R u91 (R u79 Z550 79) 91)⟩,Z1508,Z2349,Z3641⟩,⟨(R u80 Z814 80),Z1768,Z2692,Z3839⟩,⟨(R u87 Z1065 87),Z1979,Z2920,Z3945⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z3951,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u18 Z1081 18),Z1988,(R (R Z2935 u59 59) u61 61)⟩,⟨⟨(R u79 Z335 79),(R Z4077 u124 124),(R u79 Z335 79),(R u79 Z335 79)⟩,(R u82 Z1319 82),Z2166,Z3328⟩,⟨⟨Z575,(R Z4154 u115 115),Z575,Z575⟩,Z1515,Z2359,Z3674⟩,⟨(R u80 Z819 80),(R (R (R Z1798 u97 97) u107 107) u115 115),Z2704,Z3854⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3993,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u87 Z1161 87),Z2025,(R (R Z3015 u121 121) u124 124)⟩,⟨⟨(R Z379 u16 16),Z4105,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u123 (R u91 Z1383 91) 123),Z2232,Z3452⟩,⟨(R u79 Z646 79),Z1540,(R u63 Z2396 63),Z3737⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z2756,Z3881⟩⟩,⟨⟨⟨(R u1 Z199 1),Z4010,(R u1 Z199 1),(R u1 Z199 1)⟩,(R u87 Z1210 87),Z2059,(R Z3201 u61 61)⟩,⟨⟨(R u65 Z443 65),(R (R Z4121 u107 107) u121 121),(R u65 Z443 65),(R u65 Z443 65)⟩,(R u91 Z1428 91),(R Z2300 u61 61),Z3553⟩,⟨Z671,(R Z1630 u16 16),(R (R (R Z2538 u97 97) u115 115) u121 121),Z3786⟩,⟨(R u18 Z972 18),Z1886,Z2804,Z3911⟩⟩,⟨⟨⟨Z249,Z4060,Z249,Z249⟩,(R Z1259 u27 27),(R (R (R Z2111 u97 97) u107 107) u121 121),(R u63 Z3266 63)⟩,⟨⟨(R Z510 u66 66),Z4137,(R Z510 u66 66),(R Z510 u66 66)⟩,(R Z1494 u95 95),Z2335,Z3614⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u98 Z1739 98),(R Z2620 u59 59),Z3823⟩,⟨Z1032,(R u34 Z1924 34),Z2880,Z3931⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z3955 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z1088 18),(R (R Z2008 u111 111) u119 119),Z2968⟩,⟨⟨(R u87 Z342 87),Z4083,(R u87 Z342 87),(R u87 Z342 87)⟩,(R u82 Z1328 82),(R Z2191 u59 59),Z3337⟩,⟨⟨(R Z588 u16 16),Z4158,(R Z588 u16 16),(R Z588 u16 16)⟩,Z1525,Z2367,Z3684⟩,⟨Z830,(R u34 Z1810 34),(R Z2722 u61 61),Z3861⟩⟩,⟨⟨⟨(R u65 Z129 65),Z3997,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R (R u87 Z1179 87) u95 95) u119 119),Z2029,Z3088⟩,⟨⟨(R u80 Z397 80),Z4109,(R u80 Z397 80),(R u80 Z397 80)⟩,Z1406,Z2240,Z3489⟩,⟨Z651,Z1546,(R Z2458 u16 16),Z3745⟩,⟨(R u82 Z909 82),Z1852,Z2768,Z3885⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4014 u124 124),(R u1 Z207 1),(R u1 Z207 1)⟩,(R u87 Z1214 87),Z2063,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨(R u65 Z450 65),Z4125,(R u65 Z450 65),(R u65 Z450 65)⟩,Z1447,Z2311,Z3561⟩,⟨(R Z694 u16 16),(R u80 Z1646 80),(R u34 (R u18 Z2560 18) 34),Z3794⟩,⟨(R u18 Z986 18),Z1898,(R u63 Z2814 63),(R Z3915 u121 121)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4064,(R Z296 u66 66),(R Z296 u66 66)⟩,(R u91 Z1273 91),(R u34 Z2119 34),(R u63 Z3270 63)⟩,⟨⟨Z521,(R Z4141 u115 115),Z521,Z521⟩,(R (R Z1499 u95 95) u125 125),Z2339,Z3618⟩,⟨(R u80 (R u79 Z807 79) 80),Z1746,Z2654,Z3829⟩,⟨(R u87 Z1051 87),(R u98 Z1937 98),Z2897,Z3935⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z3959 u124 124),Z88,Z88⟩,(R u82 Z1107 82),Z2013,Z2977⟩,⟨⟨(R u87 (R u79 Z346 79) 87),(R Z4091 u115 115),(R u87 (R u79 Z346 79) 87),(R u87 (R u79 Z346 79) 87)⟩,Z1337,Z2223,Z3395⟩,⟨⟨Z615,(R Z4162 u121 121),Z615,Z615⟩,Z1530,Z2375,Z3716⟩,⟨(R u18 (R u1 Z840 1) 18),Z1824,Z2745,Z3868⟩⟩,⟨⟨⟨Z158,Z4002,Z158,Z158⟩,Z1196,Z2040,(R Z3094 u59 59)⟩,⟨⟨(R u1 Z414 1),Z4113,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1412,Z2267,Z3496⟩,⟨(R u79 Z656 79),Z1552,(R u80 Z2474 80),Z3760⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,Z2781,Z3899⟩⟩,⟨⟨⟨(R u65 Z226 65),Z4051,(R u65 Z226 65),(R u65 Z226 65)⟩,(R u87 Z1218 87),Z2070,(R u63 Z3234 63)⟩,⟨⟨Z469,Z4129,Z469,Z469⟩,(R Z1469 u61 61),(R (R Z2325 u111 111) u125 125),Z3591⟩,⟨(R u80 Z701 80),(R u34 (R u1 Z1666 1) 34),(R u98 (R u82 Z2586 82) 98),Z3803⟩,⟨(R u82 Z1000 82),(R Z1903 u97 97),Z2859,Z3920⟩⟩,⟨⟨⟨Z304,Z4069,Z304,Z304⟩,(R u18 Z1296 18),(R u34 Z2134 34),(R u63 Z3274 63)⟩,⟨⟨(R u79 Z543 79),Z4145,(R u79 Z543 79),(R u79 Z543 79)⟩,Z1503,Z2344,Z3633⟩,⟨(R u80 (R u79 Z811 79) 80),Z1764,Z2665,Z3833⟩,⟨Z1058,Z1958,(R (R Z2909 u119 119) u128 128),Z3939⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z3987,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1115 82),Z2018,Z2990⟩,⟨⟨(R Z374 u16 16),(R Z4099 u124 124),(R Z374 u16 16),(R Z374 u16 16)⟩,(R u123 (R u91 Z1376 91) 123),Z2228,Z3427⟩,⟨⟨Z626,(R Z4166 u121 121),Z626,Z626⟩,Z1535,(R u63 Z2385 63),Z3722⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1829 98),(R (R Z2750 u119 119) u125 125),Z3876⟩⟩,⟨⟨⟨(R Z190 u66 66),(R Z4006 u115 115),(R Z190 u66 66),(R Z190 u66 66)⟩,Z1200,Z2046,Z3197⟩,⟨⟨(R u1 Z423 1),(R Z4117 u107 107),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u91 Z1421 91),Z2276,Z3519⟩,⟨(R u79 Z660 79),Z1607,Z2488,Z3764⟩,⟨(R u87 Z949 87),Z1875,Z2788,Z3906⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4056,(R u65 Z237 65),(R u65 Z237 65)⟩,Z1241,Z2080,(R u63 Z3245 63)⟩,⟨⟨Z486,Z4133,Z486,Z486⟩,(R Z1473 u61 61),Z2330,Z3602⟩,⟨(R u80 (R u79 Z751 79) 80),(R u34 (R Z1729 u2 2) 34),Z2606,Z3809⟩,⟨(R u82 Z1011 82),(R u34 Z1916 34),Z2865,Z3926⟩⟩,⟨⟨⟨Z330,(R Z4073 u115 115),Z330,Z330⟩,(R u18 Z1303 18),(R u98 Z2154 98),Z3321⟩,⟨⟨(R u91 (R u79 Z555 79) 91),(R Z4149 u124 124),(R u91 (R u79 Z555 79) 91),(R u91 (R u79 Z555 79) 91)⟩,Z1510,Z2351,Z3644⟩,⟨(R u80 Z815 80),Z1769,(R (R Z2695 u115 115) u124 124),Z3840⟩,⟨Z1069,Z1982,Z2921,Z3946⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z3952,(R u65 Z24 65),(R u65 Z24 65)⟩,(R u18 Z1082 18),Z1997,(R (R Z2938 u59 59) u61 61)⟩,⟨⟨(R u87 Z336 87),Z4078,(R u87 Z336 87),(R u87 Z336 87)⟩,(R u82 Z1322 82),Z2171,Z3331⟩,⟨⟨Z579,(R (R Z4155 u115 115) u121 121),Z579,Z579⟩,Z1516,Z2361,Z3680⟩,⟨(R u80 Z820 80),Z1799,Z2706,Z3858⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3994,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u87 Z1167 87),Z2026,Z3083⟩,⟨⟨(R u80 Z387 80),Z4106,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u123 (R u91 Z1387 91) 123),Z2233,Z3456⟩,⟨(R u79 Z647 79),Z1541,(R u63 Z2399 63),Z3738⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),Z2762,Z3882⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4011 u121 121),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u87 Z1211 87),Z2060,Z3220⟩,⟨⟨(R u65 Z446 65),(R (R Z4122 u107 107) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,Z1432,(R Z2302 u61 61),Z3555⟩,⟨Z680,(R Z1631 u16 16),Z2541,Z3787⟩,⟨(R u18 Z974 18),Z1892,Z2805,(R Z3912 u115 115)⟩⟩,⟨⟨⟨Z255,Z4061,Z255,Z255⟩,(R u91 Z1262 91),(R (R (R Z2114 u97 97) u107 107) u121 121),(R u63 Z3267 63)⟩,⟨⟨(R Z511 u66 66),(R Z4138 u121 121),(R Z511 u66 66),(R Z511 u66 66)⟩,(R (R Z1495 u95 95) u125 125),Z2336,Z3615⟩,⟨(R u80 (R u79 Z804 79) 80),(R u98 Z1740 98),Z2647,Z3826⟩,⟨Z1043,Z1929,Z2881,Z3932⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3956,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z1089 18),(R (R Z2009 u111 111) u119 119),Z2969⟩,⟨⟨(R u87 (R u79 Z343 79) 87),Z4085,(R u87 (R u79 Z343 79) 87),(R u87 (R u79 Z343 79) 87)⟩,(R u82 Z1329 82),(R Z2193 u59 59),Z3339⟩,⟨⟨(R Z590 u16 16),(R Z4159 u121 121),(R Z590 u16 16),(R Z590 u16 16)⟩,Z1527,Z2369,Z3686⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1811 34),(R Z2724 u61 61),Z3862⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3998,(R u65 Z130 65),(R u65 Z130 65)⟩,(R (R (R u87 Z1180 87) u95 95) u119 119),Z2030,Z3091⟩,⟨⟨(R u80 Z399 80),Z4110,(R u80 Z399 80),(R u80 Z399 80)⟩,Z1407,Z2242,Z3491⟩,⟨Z652,Z1547,(R Z2459 u16 16),Z3756⟩,⟨(R u82 Z910 82),Z1854,Z2776,Z3886⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4015,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u87 Z1215 87),Z2064,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R u65 Z452 65),Z4126,(R u65 Z452 65),(R u65 Z452 65)⟩,Z1452,Z2320,Z3564⟩,⟨(R Z695 u16 16),(R u80 Z1649 80),(R u34 (R u18 Z2561 18) 34),Z3799⟩,⟨(R u82 Z997 82),(R Z1899 u97 97),(R u63 Z2817 63),(R Z3916 u124 124)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4065,(R Z298 u66 66),(R Z298 u66 66)⟩,(R Z1286 u121 121),(R u34 Z2122 34),(R u63 Z3271 63)⟩,⟨⟨(R (R Z533 u15 15) u27 27),(R Z4142 u115 115),(R (R Z533 u15 15) u27 27),(R (R Z533 u15 15) u27 27)⟩,Z1500,Z2341,Z3619⟩,⟨(R u80 (R u79 Z808 79) 80),Z1752,Z2655,Z3830⟩,⟨(R u87 Z1052 87),(R u98 Z1942 98),Z2901,Z3936⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z3960,(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1108 82),Z2014,Z2978⟩,⟨⟨Z353,Z4093,Z353,Z353⟩,(R u91 Z1369 91),Z2224,Z3399⟩,⟨⟨Z618,(R Z4163 u124 124),Z618,Z618⟩,Z1532,Z2377,Z3718⟩,⟨(R u82 (R u65 Z859 65) 82),(R u98 Z1826 98),(R (R Z2747 u119 119) u125 125),Z3873⟩⟩,⟨⟨⟨Z159,Z4003,Z159,Z159⟩,Z1197,Z2042,(R Z3096 u59 59)⟩,⟨⟨(R u1 Z415 1),(R Z4114 u107 107),(R u1 Z415 1),(R u1 Z415 1)⟩,Z1413,(R (R Z2272 u107 107) u124 124),Z3498⟩,⟨(R u79 Z657 79),(R u63 Z1557 63),(R u80 Z2476 80),Z3761⟩,⟨Z917,Z1867,Z2782,Z3902⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4053,(R u65 Z231 65),(R u65 Z231 65)⟩,Z1226,Z2074,(R u63 Z3235 63)⟩,⟨⟨Z471,(R Z4130 u121 121),Z471,Z471⟩,(R Z1470 u61 61),(R (R Z2326 u111 111) u125 125),Z3594⟩,⟨(R u80 Z711 80),(R u34 (R u1 Z1668 1) 34),(R u98 (R u82 Z2587 82) 98),Z3805⟩,⟨(R u82 Z1007 82),(R u34 Z1906 34),Z2860,Z3921⟩⟩,⟨⟨⟨Z307,Z4070,Z307,Z307⟩,(R u18 Z1297 18),(R u98 Z2145 98),Z3317⟩,⟨⟨(R u91 (R u79 Z544 79) 91),Z4146,(R u91 (R u79 Z544 79) 91),(R u91 (R u79 Z544 79) 91)⟩,Z1504,Z2345,Z3635⟩,⟨(R u80 (R u79 Z812 79) 80),Z1765,Z2670,Z3835⟩,⟨(R u87 Z1063 87),Z1959,(R (R Z2910 u119 119) u128 128),Z3941⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z3988,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2019,Z2991⟩,⟨⟨(R Z375 u16 16),Z4101,(R Z375 u16 16),(R Z375 u16 16)⟩,(R u123 (R u91 Z1377 91) 123),Z2229,Z3439⟩,⟨⟨Z628,(R Z4167 u124 124),Z628,Z628⟩,Z1536,(R u63 Z2388 63),Z3724⟩,⟨(R u18 Z894 18),(R u98 Z1836 98),(R (R Z2752 u119 119) u125 125),Z3878⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4007,(R Z191 u66 66),(R Z191 u66 66)⟩,Z1201,Z2047,(R Z3198 u61 61)⟩,⟨⟨(R u1 Z426 1),(R (R Z4118 u107 107) u115 115),(R u1 Z426 1),(R u1 Z426 1)⟩,(R u91 Z1423 91),Z2277,Z3521⟩,⟨Z663,Z1617,Z2499,Z3773⟩,⟨(R u91 Z951 91),Z1877,Z2793,(R Z3907 u107 107)⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4057,(R u65 Z238 65),(R u65 Z238 65)⟩,Z1242,Z2083,(R u63 Z3246 63)⟩,⟨⟨Z488,Z4134,Z488,Z488⟩,Z1478,Z2331,Z3606⟩,⟨(R u80 (R u79 Z752 79) 80),(R u98 Z1735 98),(R Z2615 u59 59),Z3813⟩,⟨(R u82 Z1012 82),(R u34 Z1917 34),Z2869,Z3928⟩⟩,⟨⟨⟨(R u87 Z332 87),Z4074,(R u87 Z332 87),(R u87 Z332 87)⟩,(R u18 Z1306 18),(R u98 Z2157 98),Z3323⟩,⟨⟨Z565,(R Z4150 u124 124),Z565,Z565⟩,Z1512,Z2356,Z3651⟩,⟨(R u80 Z816 80),Z1779,(R (R Z2697 u115 115) u124 124),Z3841⟩,⟨Z1074,Z1983,Z2922,Z3947⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
