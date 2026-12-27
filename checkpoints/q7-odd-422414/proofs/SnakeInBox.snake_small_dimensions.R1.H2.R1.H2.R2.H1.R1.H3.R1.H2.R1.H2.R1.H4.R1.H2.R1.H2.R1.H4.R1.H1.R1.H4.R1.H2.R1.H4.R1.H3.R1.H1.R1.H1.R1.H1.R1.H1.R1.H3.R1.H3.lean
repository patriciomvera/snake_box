import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2088312 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 15906250925) (lf 5839052823) (lf 3473729)) (node (lf 113809185431691) (lf 16443154611) (lf 1135030266232406172) (lf 102264245534736)) (node (lf 119309428072601) (lf 1745101) (lf 68727060930605) (lf 131955220676686)) (node (lf 123708011454621) (lf 13893165199) (lf 66528306077785) (lf 123708011454621))) (node (node (lf 13356032135) (lf 35737416622125) (lf 66526963769429) (lf 3539279)) (node (lf 97317584773257) (lf 106115288604825) (lf 15101206689) (lf 128653061865496)) (node (lf 3959644179) (lf 1646665) (lf 1657386792527921232) (lf 131957099724906)) (node (lf 1324114368224616454) (lf 114912858284177) (lf 16980484317) (lf 1324114368224616454))) (node (node (lf 5033385995) (lf 132503030849705) (lf 136903762026649) (lf 3514795)) (node (lf 14161191059) (lf 12953542837) (lf 127558852591782) (lf 123156980039726)) (node (lf 14832378013) (lf 7181262859) (lf 134706483716307) (lf 14832378013)) (node (lf 11879653513) (lf 1728595) (lf 3211543) (lf 11879653513))) (node (node (lf 112710479126669) (lf 1378164161628233746) (lf 6510321741) (lf 3342709)) (node (lf 1677910023) (lf 864793395117523100) (lf 1925227) (lf 123157785346106)) (node (lf 4362346521) (lf 14832771277) (lf 139104933028053) (lf 4362346521)) (node (lf 129204361715851) (lf 14564368595) (lf 3162411) (lf 129204361715851)))) (node (node (node (lf 9799024774) (lf 1433647) (lf 14564384967) (lf 3178821)) (node (lf 113811198697611) (lf 1482901) (lf 15034138830) (lf 123154966773776)) (node (lf 7969822190145161576596) (lf 47834057990151) (lf 132507057873069) (lf 131955757547606)) (node (lf 123708011454609) (lf 53331750412361) (lf 136905574121688) (lf 123708011454609))) (node (node (lf 92919001325703) (lf 62126769446959) (lf 66526963769369) (lf 3359063)) (node (lf 7674638247921714299016) (lf 864792845361676440) (lf 133606435250403) (lf 1277980)) (node (lf 85772310036618) (lf 14564270279) (lf 132507057856689) (lf 138554572243056)) (node (lf 127005338427527) (lf 123709085556881) (lf 3195139) (lf 127005338427527))) (node (node (lf 13624254603) (lf 106114751766673) (lf 136903761928345) (lf 3391851)) (node (lf 12013756563) (lf 12550840477) (lf 136905372803303) (lf 1687630)) (node (lf 8117288054694580748428) (lf 128656686547147) (lf 134156727894226) (lf 8117288054694580748428)) (node (lf 15637749897) (lf 7718199315) (lf 3522845) (lf 15637749897))) (node (node (lf 918828891648401546) (lf 102266662445202) (lf 8389369885) (lf 3219847)) (node (lf 118207768879239) (lf 1581121) (lf 1630361895557480490) (lf 138550948364346)) (node (lf 6510092321) (lf 14832738445) (lf 1135043461982617780) (lf 6510092321)) (node (lf 1053937981860438154) (lf 14832836821) (lf 3506479) (lf 1053937981860438154)))) (node (node (node (lf 9597689991) (lf 1360113478899384334) (lf 14430036119) (lf 3342661)) (node (lf 927837190414786694) (lf 35737953542169) (lf 1585320401323032608) (lf 136349106503696)) (node (lf 1269787) (lf 127008023060679) (lf 139104396091597) (lf 126458870415456)) (node (lf 1008911880453030032) (lf 62127843434513) (lf 2072701) (lf 1008911880453030032))) (node (node (lf 110512261177481) (lf 35737416572945) (lf 123709622509769) (lf 3473755)) (node (lf 1543675923) (lf 1531963) (lf 1892455) (lf 117658213859356)) (node (lf 10478164982626875818004) (lf 14027399305) (lf 132506990739632) (lf 10478164982626875818004)) (node (lf 126455515504774) (lf 132505178546321) (lf 3350935) (lf 126455515504774))) (node (node (lf 11476885643) (lf 132504104607913) (lf 6241738779) (lf 3309933)) (node (lf 86321931657363) (lf 16980074653) (lf 136904835915945) (lf 1917034)) (node (lf 157232310435854) (lf 1679437) (lf 2007157) (lf 157232310435854)) (node (lf 10994736881380184383498) (lf 133605092909203) (lf 3490079) (lf 10994736881380184383498))) (node (node (lf 3154255887) (lf 3557187605) (lf 139103322218701) (lf 3473789)) (node (lf 117657878806662) (lf 1441187618644951072) (lf 129758144512170) (lf 126456722931776)) (node (lf 53330676293661) (lf 1504246261309063238) (lf 942183) (lf 53330676293661)) (node (lf 7315234859) (lf 14832803989) (lf 3211577) (lf 7315234859)))) (node (node (node (lf 11208351879) (lf 96768768688270) (lf 53332287348809) (lf 3359055)) (node (lf 88520417992841) (lf 11511308765289616048152) (lf 15101305041) (lf 102264782405656)) (node (lf 3959660571) (lf 1035945575865450695) (lf 1080994218401956012) (lf 138553498501216)) (node (lf 1482921) (lf 101553901283135817486237712) (lf 208915598770268) (lf 1482921))) (node (node (lf 900812294652502150) (lf 97318524526737) (lf 119311441666201) (lf 3375457)) (node (lf 5570453523) (lf 1414162721943142426) (lf 128108608413863) (lf 136349911810076)) (node (lf 121506572230805) (lf 8560262142083443769480) (lf 1990771) (lf 121506572230805)) (node (lf 12416524455) (lf 8855378520966094717072) (lf 3383707) (lf 12416524455))) (node (node (lf 9887797121270329483274) (lf 8855301943827497320616) (lf 190221686226970) (lf 3482023)) (node (lf 954862087250813074) (lf 16980123821) (lf 136904835670185) (lf 2064508)) (node (lf 2214830097) (lf 14027432139) (lf 136905641320629) (lf 2214830097)) (node (lf 102815948431499) (lf 7852433491) (lf 3260709) (lf 102815948431499))) (node (node (lf 5301723147) (lf 7852171285) (lf 139103053652125) (lf 83572547584016)) (node (lf 88520954929289) (lf 106115221553312) (lf 1941613) (lf 138551351017536)) (node (lf 106113677893785) (lf 114912858300559) (lf 2039929) (lf 106113677893785)) (node (lf 1417387) (lf 5973401683) (lf 3522875) (lf 1417387))))) (node (node (node (node (lf 1138823) (lf 1417357) (lf 12617969311018801217558) (lf 3506497)) (node (lf 96216999387271) (lf 1515701) (lf 1843415) (lf 105562780467216)) (node (lf 119309428007049) (lf 14228750536) (lf 13429734148749316948012) (lf 136353267253326)) (node (lf 106113677861009) (lf 936862535504150670) (lf 136905641238745) (lf 106113677861009))) (node (node (lf 7305658333200028598407) (lf 35737416622121) (lf 53332287332377) (lf 3211601)) (node (lf 114909770817673) (lf 136902151184553) (lf 1013430876934635680) (lf 131951596797976)) (node (lf 3959644171) (lf 7047028807) (lf 1657386792527921200) (lf 136355146301546)) (node (lf 96218610196615) (lf 123709085573265) (lf 139104597410012) (lf 96218610196615))) (node (node (lf 9597722763) (lf 106114751783057) (lf 136904298930377) (lf 3539297)) (node (lf 10403111059) (lf 12953542829) (lf 127008761233574) (lf 131953073193006)) (node (lf 121506572181645) (lf 12175328513094859710474) (lf 134706483716275) (lf 121506572181645)) (node (lf 15637815465) (lf 5839167571) (lf 3375389) (lf 15637815465))) (node (node (lf 112711552868493) (lf 133603213615283) (lf 8389402717) (lf 3252619)) (node (lf 5838675991) (lf 1135012671697354924) (lf 1630362445917470794) (lf 128655343566906)) (node (lf 6509830169) (lf 15906513101) (lf 139104933028021) (lf 6509830169)) (node (lf 129205167022219) (lf 14832804051) (lf 3359023) (lf 129205167022219)))) (node (node (node (lf 1543626759) (lf 26941189349391) (lf 14564384919) (lf 3195205)) (node (lf 113811198697607) (lf 2007221) (lf 1843297) (lf 126453501706256)) (node (lf 7969822186296669536392) (lf 12027736546106405347334) (lf 139104127639757) (lf 133055269191766)) (node (lf 1008894837687255184) (lf 62127843434569) (lf 136905574121656) (lf 1008894837687255184))) (node (node (lf 110512261111943) (lf 62125695688721) (lf 123709622509781) (lf 3539287)) (node (lf 7674638256168252850316) (lf 1116998273120764072) (lf 15705358563) (lf 102265050841116)) (node (lf 102265051635858) (lf 15638012103) (lf 132507057660081) (lf 138555109113976)) (node (lf 95668787273862) (lf 132505178579089) (lf 3285391) (lf 95668787273862))) (node (node (lf 10403045515) (lf 132504104607917) (lf 8265118743802991411352) (lf 3457387)) (node (lf 14161240211) (lf 16980074677) (lf 132506789404873) (lf 1753174)) (node (lf 1812127759) (lf 113263389532298) (lf 134156727894194) (lf 1812127759)) (node (lf 8560118009301034123400) (lf 12470512451469814947858) (lf 3359007) (lf 8560118009301034123400))) (node (node (lf 918828892453707914) (lf 133052988022930) (lf 68725987057693) (lf 3375485)) (node (lf 83573018345606) (lf 175926222979120) (lf 130307900334251) (lf 113262583201856)) (node (lf 53328528777241) (lf 15906480269) (lf 991347) (lf 53328528777241)) (node (lf 1053944578930204810) (lf 16443449557) (lf 3522863) (lf 1053944578930204810)))) (node (node (node (lf 10134560903) (lf 1360112928808026126) (lf 972895731106496662) (lf 3211591)) (node (lf 927837190347636870) (lf 66524816023605) (lf 1585320401054597152) (lf 138548129792016)) (node (lf 1946378251) (lf 118210990497927) (lf 139104396091565) (lf 128657893703776)) (node (lf 434221) (lf 62128917192781) (lf 1711436585663037532) (lf 434221))) (node (node (lf 110512261243017) (lf 62126769446929) (lf 136904298930391) (lf 3490139)) (node (lf 3422740499) (lf 172627285393450) (lf 7047274567) (lf 123155772080156)) (node (lf 10478164982626875817996) (lf 15638143177) (lf 132506990543024) (lf 10478164982626875817996)) (node (lf 1384489) (lf 132506252353681) (lf 3482023) (lf 1384489))) (node (node (lf 13624369291) (lf 132503030800529) (lf 190221686292554) (lf 3375473)) (node (lf 99516071190675) (lf 12953493661) (lf 136905372803273) (lf 1966192)) (node (lf 157231907782670) (lf 5436448843) (lf 13724918087124272185396) (lf 157231907782670)) (node (lf 102816082665643) (lf 117661972979858) (lf 3522847) (lf 102816082665643))) (node (node (lf 5301739535) (lf 7852171315) (lf 123709890863261) (lf 3506557)) (node (lf 1253401) (lf 12953526449) (lf 129758144315562) (lf 128655746220096)) (node (lf 53328528744465) (lf 1504246261309063182) (lf 942167) (lf 53328528744465)) (node (lf 7315267629) (lf 16443416725) (lf 3359035) (lf 7315267629)))) (node (node (node (lf 13355835527) (lf 96768768655502) (lf 66526963769431) (lf 3408207)) (node (lf 114908697059465) (lf 106115288703129) (lf 15101304993) (lf 105563317338136)) (node (lf 221203) (lf 963883583378350214) (lf 1135037413930401964) (lf 133056342933606)) (node (lf 1482925) (lf 132505178595533) (lf 139104664527069) (lf 1482925))) (node (node (lf 1138699) (lf 132503030849709) (lf 136903762043033) (lf 3408225)) (node (lf 10134659219) (lf 12550824107) (lf 127008828350631) (lf 138548935098396)) (node (lf 14832345243) (lf 1663051) (lf 7852679251) (lf 14832345243)) (node (lf 11342766217) (lf 8855446076609906966672) (lf 3244301) (lf 11342766217))) (node (node (lf 95117487743115) (lf 8855234388183685070992) (lf 190221015138330) (lf 3506545)) (node (lf 954862087519248530) (lf 16980123805) (lf 1080992019110232232) (lf 105565599039546)) (node (lf 4362346525) (lf 14832738507) (lf 139104664576213) (lf 4362346525)) (node (lf 129205167038635) (lf 7852466261) (lf 3309861) (lf 129205167038635))) (node (node (lf 3154239495) (lf 12416622771) (lf 1135030266232471756) (lf 85771570872336)) (node (lf 101715631349911) (lf 178126521466952) (lf 68727060930667) (lf 117661569302606)) (node (lf 123705863938201) (lf 14027448519) (lf 8121131097) (lf 123705863938201)) (node (lf 15906218155) (lf 5973401623) (lf 3350935) (lf 15906218155))))) (node (node (node (node (lf 1204359) (lf 1941677) (lf 14564384979) (lf 3522881)) (node (lf 113809185431687) (lf 12416622741) (lf 1843407) (lf 113259361976336)) (node (lf 6789122479188201341064) (lf 1630279) (lf 139104396091627) (lf 138552290541646)) (node (lf 123705863905425) (lf 1712209) (lf 136905641238713) (lf 123705863905425))) (node (node (lf 1122313) (lf 62125695688745) (lf 66526963769417) (lf 3162451)) (node (lf 6493974569610265067656) (lf 136902151184537) (lf 1859683) (lf 136349643374616)) (node (lf 102814874558611) (lf 5973352521) (lf 1657386792527724592) (lf 138554169589866)) (node (lf 127005338443943) (lf 132505178595473) (lf 3162371) (lf 127005338443943))) (node (node (lf 10403029131) (lf 132504104607919) (lf 123709622395033) (lf 3162467)) (node (lf 12013723795) (lf 12953542813) (lf 1908841) (lf 1523770)) (node (lf 14832345237) (lf 129206509478091) (lf 134706483585203) (lf 14832345237)) (node (lf 12416524425) (lf 7718232147) (lf 3391773) (lf 12416524425))) (node (node (lf 112711552966797) (lf 133602810945683) (lf 6510321693) (lf 3309943)) (node (lf 10256777027746147745798) (lf 1135009372759752860) (lf 1630362445917470762) (lf 131953878499386)) (node (lf 4362346513) (lf 14027432077) (lf 136905641074869) (lf 4362346513)) (node (lf 837765199746654346) (lf 16443416787) (lf 3408175) (lf 837765199746654346)))) (node (node (node (lf 4764852231) (lf 1360113478899417126) (lf 14430134471) (lf 3227973)) (node (lf 927820697673220230) (lf 16443154581) (lf 1585320401323098192) (lf 128652524994576)) (node (lf 7969822190145161576584) (lf 12027736550504451858438) (lf 139104127639725) (lf 136353804124246)) (node (lf 1008911880453062808) (lf 62128917192783) (lf 136905573990584) (lf 1008911880453062808))) (node (node (lf 92919001391241) (lf 35737416605713) (lf 136903762043093) (lf 3359067)) (node (lf 7674638256168252850312) (lf 1116998273120764056) (lf 16242229475) (lf 105563585773596)) (node (lf 102265051635850) (lf 14564335817) (lf 132506789224625) (lf 102265051635850)) (node (lf 126455515512999) (lf 132506252353737) (lf 3293443) (lf 126455515512999))) (node (node (lf 11476787339) (lf 132503030833297) (lf 9150593986187708924056) (lf 3506539)) (node (lf 14161436819) (lf 12550774941) (lf 132506789404841) (lf 1835104)) (node (lf 157232310468630) (lf 128656552321162) (lf 134156727763122) (lf 157232310468630)) (node (lf 1400875) (lf 133605092925651) (lf 3408159) (lf 1400875))) (node (node (lf 918828892453732493) (lf 1482805) (lf 139103322218709) (lf 3391869)) (node (lf 117657945956498) (lf 175926222979104) (lf 130307900137643) (lf 117660629778496)) (node (lf 35736342732817) (lf 8707854109071898132620) (lf 991335) (lf 35736342732817)) (node (lf 1417261) (lf 14564368533) (lf 3178801) (lf 1417261)))) (node (node (node (lf 11208302727) (lf 97318524510375) (lf 1777753) (lf 3342663)) (node (lf 1187857) (lf 66524816023593) (lf 12986944727638820388896) (lf 85772107743256)) (node (lf 3959660571) (lf 127008023109831) (lf 132507057627309) (lf 131956428636256)) (node (lf 160532187676712) (lf 62128917192777) (lf 208915598835820) (lf 160532187676712))) (node (node (lf 756688309946753158) (lf 91882494649641645356941328) (lf 123709622509721) (lf 3539291)) (node (lf 5570224147) (lf 172627285393434) (lf 128108608643271) (lf 128653330300956)) (node (lf 10478164982626875768844) (lf 14564270217) (lf 132506722107568) (lf 10478164982626875768844)) (node (lf 3825606697) (lf 8855446076609906966728) (lf 3514795) (lf 3825606697))) (node (node (lf 13624500363) (lf 132504104607889) (lf 1558296054108602394) (lf 3408241)) (node (lf 99516339658901) (lf 16980123829) (lf 136905372803241) (lf 1982578)) (node (lf 1318945) (lf 7315529805) (lf 139104933028083) (lf 1318945)) (node (lf 96218878664843) (lf 133055269986450) (lf 3178789) (lf 96218878664843))) (node (node (lf 43433863553039) (lf 3825639445) (lf 139103322218653) (lf 3539325)) (node (lf 31337759301653) (lf 12953460897) (lf 1062978719843958954) (lf 131954281152576)) (node (lf 53330676293657) (lf 1504246261309030414) (lf 843863) (lf 53330676293657)) (node (lf 7315234829) (lf 9003002018649834406036) (lf 3391803) (lf 7315234829)))) (node (node (node (lf 11208417415) (lf 96218677297294) (lf 53332287348761) (lf 3457359)) (node (lf 114909770817679) (lf 136902151184565) (lf 15101272273) (lf 113259898847256)) (node (lf 221195) (lf 1035941177416278150) (lf 1135039063399170220) (lf 136354877866086)) (node (lf 12081004712) (lf 114912858316945) (lf 16980549869) (lf 12081004712))) (node (node (lf 1006739467) (lf 106114751783081) (lf 136904298930389) (lf 3473761)) (node (lf 10403094675) (lf 12550758555) (lf 127558852821190) (lf 1425454)) (node (lf 10805813397) (lf 5302231115) (lf 64329148424243) (lf 10805813397)) (node (lf 15637749927) (lf 8855446076609906933904) (lf 3457297) (lf 15637749927))) (node (node (lf 112711552835723) (lf 8855301943827363070096) (lf 1810525) (lf 3539313)) (node (lf 1237015) (lf 16980025501) (lf 1117020816129196200) (lf 113262180548666)) (node (lf 6509830173) (lf 15906480331) (lf 139104664576181) (lf 6509830173)) (node (lf 102816082649227) (lf 5973385237) (lf 3326245) (lf 102816082649227))) (node (node (lf 5301985295) (lf 1482931) (lf 1008927826794610844) (lf 95667175669776)) (node (lf 119307280490633) (lf 1679561) (lf 68726792478797) (lf 123159127523406)) (node (lf 106113677893777) (lf 14027448463) (lf 8121131065) (lf 106113677893777)) (node (lf 1450157) (lf 5839151175) (lf 3375425) (lf 1450157))))) (node (node (node (node (lf 1204363) (lf 15906218125) (lf 119311441748167) (lf 3547567)) (node (lf 113811198713999) (lf 16443187381) (lf 1761487) (lf 117657408552976)) (node (lf 7969714099905612644488) (lf 56630687948871) (lf 132507057873101) (lf 126458199326806)) (node (lf 123708011454617) (lf 53331750412365) (lf 136905641107641) (lf 123708011454617))) (node (node (lf 84122371432583) (lf 35737416622097) (lf 53332287234073) (lf 3277139)) (node (lf 7674566190327676371080) (lf 136901614182553) (lf 194621209362531) (lf 138548666662936)) (node (lf 102814874558603) (lf 14027399367) (lf 1657386792259289136) (lf 136355548954736)) (node (lf 127004935774343) (lf 132506252353741) (lf 3187075) (lf 127004935774343))) (node (node (lf 11476770955) (lf 132503030849681) (lf 136904298930329) (lf 3359083)) (node (lf 14161207443) (lf 16980123835) (lf 66528037642343) (lf 1572928)) (node (lf 14832345229) (lf 113813212455051) (lf 133605898215603) (lf 14832345229)) (node (lf 15637881001) (lf 5839151123) (lf 3490077) (lf 15637881001))) (node (node (lf 774704907479523466) (lf 133603213598867) (lf 8389369941) (lf 3187075)) (node (lf 118207768879251) (lf 1135012671294636188) (lf 1630362445917274154) (lf 136351925076026)) (node (lf 6509830161) (lf 15906611405) (lf 1135041812513849524) (lf 6509830161)) (node (lf 1053944579064430763) (lf 14295916693) (lf 3457327) (lf 1053944579064430763)))) (node (node (node (lf 2617434119) (lf 1360113478899417102) (lf 14430134423) (lf 3293509)) (node (lf 927837190414786698) (lf 1515577) (lf 1585320401323098144) (lf 131951059927056)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 130307900154029) (lf 138552827412566)) (node (lf 1008911880453062800) (lf 53331750412305) (lf 136904768684216) (lf 1008911880453062800))) (node (node (lf 110511187435657) (lf 62126769446957) (lf 119311441764505) (lf 3391835)) (node (lf 7674638256168252833928) (lf 1116998273120665752) (lf 16242262243) (lf 113260167282716)) (node (lf 102264984453258) (lf 15638077641) (lf 132506990739664) (lf 102264984453258)) (node (lf 126455112851590) (lf 123709085524113) (lf 3326211) (lf 126455112851590))) (node (node (lf 13624270987) (lf 106114751733905) (lf 6241804363) (lf 3539307)) (node (lf 7748434236364146507923) (lf 16980074669) (lf 136904835915977) (lf 1884262)) (node (lf 157232310468622) (lf 128656686538890) (lf 133605831098546) (lf 157232310468622)) (node (lf 58827831894059) (lf 133604958691475) (lf 3473695) (lf 58827831894059))) (node (node (lf 1171471) (lf 3825639475) (lf 123709890928797) (lf 3416479)) (node (lf 117657945956486) (lf 175926222913568) (lf 129758144512202) (lf 123158187999296)) (node (lf 53328528777233) (lf 1695823) (lf 991319) (lf 53328528777233)) (node (lf 3288703019) (lf 16443482325) (lf 3162419) (lf 3288703019)))) (node (node (node (lf 10134610055) (lf 96768768688294) (lf 53332287348821) (lf 3244363)) (node (lf 82209907429036952849072136) (lf 66524816023577) (lf 15101305049) (lf 1245208)) (node (lf 237595) (lf 127008023044231) (lf 1135039063399415980) (lf 136354475212896)) (node (lf 1417385) (lf 62128917192721) (lf 208915598835804) (lf 1417385))) (node (node (lf 900812294115631238) (lf 106114751783085) (lf 136903762043081) (lf 3318163)) (node (lf 3422773267) (lf 172627285327898) (lf 128108608643239) (lf 131951865233436)) (node (lf 86322065875085) (lf 15638012041) (lf 1085497268139327664) (lf 86322065875085)) (node (lf 11879653543) (lf 8265082710607389065360) (lf 3547567) (lf 11879653543))) (node (node (lf 7453250302387237781643) (lf 7084346957107568115856) (lf 190221686292506) (lf 3457393)) (node (lf 117108525703317) (lf 12953428125) (lf 132506789159081) (lf 2031736)) (node (lf 2214830105) (lf 5436448781) (lf 136905641320661) (lf 2214830105)) (node (lf 129204361732267) (lf 5973385299) (lf 3195173) (lf 129204361732267))) (node (node (lf 3154239499) (lf 7852204085) (lf 139103053717661) (lf 3383707)) (node (lf 48932092846103) (lf 106115288670369) (lf 129207784521898) (lf 136352327729216)) (node (lf 88521223381137) (lf 1504245711217672206) (lf 1684412238985478230) (lf 88521223381137)) (node (lf 11879686315) (lf 1761367) (lf 3506491) (lf 11879686315)))) (node (node (node (lf 13355901063) (lf 1450033) (lf 66526426882073) (lf 3490127)) (node (lf 114909770817677) (lf 136901614280857) (lf 15101272225) (lf 123155503644696)) (node (lf 483355) (lf 1035945575865442438) (lf 1974385) (lf 138553901154406)) (node (lf 1368103) (lf 132505178595529) (lf 16980549853) (lf 1368103))) (node (node (lf 1812062219) (lf 97318524493969) (lf 123709622493337) (lf 3490145)) (node (lf 12013707411) (lf 102816283967642) (lf 127558852821158) (lf 105564793733166)) (node (lf 10805813389) (lf 7181295691) (lf 7718199347) (lf 10805813389)) (node (lf 12416589993) (lf 8855446076609772716176) (lf 3522833) (lf 12416589993))) (node (node (lf 95118293082253) (lf 1466419) (lf 6510321749) (lf 3309941)) (node (lf 1677910035) (lf 16979959965) (lf 1117024664621220008) (lf 117660227125306)) (node (lf 2214797329) (lf 13758980237) (lf 134706483601589) (lf 2214797329)) (node (lf 129205167055019) (lf 7852433429) (lf 3211559) (lf 129205167055019))) (node (node (lf 96216999387275) (lf 12148170901) (lf 1135030266232471708) (lf 1179664)) (node (lf 101715631349897) (lf 1745097) (lf 68726792478765) (lf 128656685744206)) (node (lf 123705863938193) (lf 13893197967) (lf 8120901689) (lf 123705863938193)) (node (lf 11879686285) (lf 5839151127) (lf 3408193) (lf 11879686285))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1b06344822b0d81 0x1afe11582330d7d 0x1afc33e82290d05 0x1afe1c683708cfb) (w 0x1c32396c32d0605 0x19dc2e5470d8aea 0x17f2397c5fd0b97 0x1cbc17747318cee)) (q (w 0x1c5421486a28e67 0x16dc30246a38e4e 0xbc42da86028c0b 0x12a425e47358ba2) (w 0x1ce633b85e28e6f 0x18e239dc1690925 0x1cfe0a8873d8b96 0x18e42f9c6770be5))) (q (q (w 0x178e39885e28e83 0x1cb23a1c1bd09bd 0x19dc329474586b2 0xe741d083028e8f) (w 0x174e2db85d28e93 0x194a3a5c1df0439 0x8a4178474d8e72 0x179c32c85ce8e9f)) (q (w 0x15b42b787068ea3 0x1d4c386871c8ea7 0x1c7608f814e8e1b 0x15bc36b475382d2) (w 0x1b3a3abc6cb0eab 0x1a223acc6d70ada 0x223adc16902ca 0x199c2f7475d84ce)))) (q (q (q (w 0x9860ca82610baa 0xc0a2eac0150071 0x17be193831d0736 0x13ca3afc23b0a61) (w 0x14243b0c219009e 0x53a3b1c1d70476 0x9ec13447658ea2 0x1da62f985fc8ecf)) (q (w 0x16ae2d585d90329 0x17660bc817b0ddd 0x163a3b5c5050a5d 0x15542a6476d8876) (w 0xbbc39781508edf 0x1be416286e88ee3 0x1dd614d819c8ee7 0x1dcc16d82d10db5))) (q (q (w 0x19b4337863a8ee7 0xb5c150819c8eef 0x18fa3bdc2d30ef3 0x1dfe301877d8c82) (w 0x196430e47818922 0x187e320861e8c3b 0xb540ce47838bd2 0xbe40fe82510f0b)) (q (w 0x1e2639e84908f0f 0x1e2e336866f0bfd 0x1e3609281270011 0x18e43c7c6770c59) (w 0x1e4e2da85f68f23 0x17342fac66f0be9 0x18ce3c986328f2b 0x19aa3c9c4910d99))))) (q (q (q (q (w 0x7f417247978f1e 0x16c4308479985f2 0xc0a3cdc5dd05f6 0x1dd23cec47108da) (w 0x16cc2f347758542 0x4b4003812a8bcf 0x4b612f82b48257 0x18a23cfc0c301e1)) (q (w 0x16dc2f546298cee 0x1e860ea82188bd7 0x1b5a3d1c4470ead 0x106e36686cb0836) (w 0x1742336c66f0cd9 0x10ec2c645d18b6a 0x1e9e0de819c8f4b 0x6542f886690bad))) (q (q (w 0x17c616187748baf 0xbea3d4c2370339 0x15bc37347ab8c12 0x10d43d146df8dbe) (w 0x6542d885dc886b 0x17762aa858c8b63 0x1e9a3d1c23d0f51 0x1e9e2c6858f0ab2)) (q (w 0x13ca3d4c77f05dd 0x175c14c47ad83be 0x16d431f87928533 0x175e2aa854a8b6b) (w 0x18623c9c4a909e1 0x1ec631c87af8cee 0x19bc31747b386ea 0x1ede254854e8f6b)))) (q (q (q (w 0x1ee638f84c90e51 0x173a3ddc5550b11 0x1efe1ba87bd8c3a 0x1f060d284cd0981) (w 0x5423e1c1c30339 0x4e406d47358e6a 0x36a09cc0bd07e2 0x45c35943f184fe)) (q (w 0x1f1e3a881508f8b 0x13722f7c5ef0a69 0x1f262998531065e 0x1c2e2ba85710e15) (w 0x1f2e19683330a69 0x1c622d9c5b30cad 0x13ca32bc6b308d2 0x14723e6c1f9040a))) (q (q (w 0xc041df47cf86c6 0x19dc32343bf85fe 0x1f460e782b68cef 0xab615781990559) (w 0x292157c22705e1 0x191a023c047009a 0xd8c28d47d38e8e 0x71c3eac5350a62)) (q (w 0x191e39886468faf 0xbb23ecc1b90359 0x19dc33547db8f16 0x1f7e14182e48fbb) (w 0xbb23f0c1f70339 0x1da415a47e38bfa 0x7e40f447e585da 0x199c2d247e7857e)))))) (q (q (q (q (q (w 0xfb61f680da8fd3 0xbba19ac335006d 0x23f5c20f0bc6 0x19522d2c5a70b4a) (w 0x7dc0f545a78cda 0xada0fbc21d0436 0xe7c18146558ed2 0x16de2db85f8873f)) (q (w 0x19aa2fcc4f90b31 0x14c27b47698be6 0x13c27b405180a2 0x1d1c30c47ed809a) (w 0x1d1e0ef82188c33 0x168a3f7c6590c95 0x80410c47f18516 0x7f410c47f383f6))) (q (q (w 0x6dc10c47f583f2 0x192633786488fef 0x14ba3fcc23f0435 0x1d3410747fb8996) (w 0x182433386248e9b 0x1b0c113868e8c4b 0x1662361c2090452 0x13ec29247fd89f6)) (q (w 0x20061f483028fff 0x1372401c19b04b9 0x137629785330386 0x10ae21584310605) (w 0xc0a402c1fd05c1 0xca418148078886 0x202e1f183029013 0x16242c782870acd)))) (q (q (q (w 0x203e26281ca901b 0x204626285510b11 0x204e14784c50b1d 0x136a40ac27b0551) (w 0x205e2c4858d038e 0x146240cc1c30b1d 0xbe228cc5a3040a 0x19ac2cc481b8506)) (q (w 0x1fa430445b98b72 0x15a23f4c2fb0002 0x167e2cf881d8516 0xc0a1d6c3ad0605) (w 0x1e6c0ca481f875e 0x20860fe82f88f37 0xc6a411c0310605 0x1ea424748258652))) (q (q (w 0x11fc1808480904f 0x12061cb849288ff 0x152232dc6410cb5 0x64004482987de) (w 0x10dc2c4482b8096 0x71c2c6482d89b2 0x1c433f482f8b12 0xfac2b448318d7a)) (q (w 0x53439e848e9067 0x20de071814c906b 0x130241cc66f0b99 0x168a41dc32f064e) (w 0x8140ce483d840a 0x21061b3851a907f 0x16e622985b90c59 0x1232421c2510a61))))) (q (q (q (q (w 0x21161c683730f62 0x14d2423c4fb09c5 0x47c0a648498992 0x21361fd848e9097) (w 0x212c317c8390c5d 0x1fa241cc11f08b2 0xc0a1e3c3c70786 0x201a222c445087e)) (q (w 0xe9c1d64807887a 0xcfc08b8458875b 0x14bc1008840909f 0x196431848518a6a) (w 0xcfc27484530c96 0x240ea819c8c97 0xc0a429c1a9034a 0x21563e585310a2a))) (q (q (w 0x215e0a7873d0925 0x53242cc073071e 0x56434a485b822a 0x4401c485d8cf2) (w 0x87242fc0af0156 0x5a436347f78fee 0x218e3c8848e90c3 0x196c31f486588ae)) (q (w 0x130c0de81aa8c7f 0x1ec41b8465b897a 0xe3429048678926 0x21ae26684be90d3) (w 0x123a436c3890925 0x7ec0f2486f8c76 0x184630882fa90e3 0x67428e81a710d5)))) (q (q (q (w 0x21ce3c5859890d7 0x124243ac17505da 0x78c3ae4877870a 0x9a400381e490f3) (w 0x21f639e814c90f7 0x21fe321860505d9 0x1242440c38d0a49 0x199c30448838f22)) (q (w 0x163a304c2fb0c8a 0x191626884bf0372 0x164a306c60d05f5 0xc6a442c5210b4e) (w 0x12f4443c4bf0042 0x12f43a184c29113 0x222e15d82688e87 0x168a446c4c90b11))) (q (q (w 0xcec279488f8aaa 0x6f426d4891839a 0x22562a885969127 0x116244bc0d90291) (w 0x183c17d4899823e 0x153c14085688c1f 0xeac299489b8a92 0x197e32f8552913b)) (q (w 0x1cc1b987b10921 0x189631282fa913f 0x18b23d9c7b30925 0x21fc247462d8e62) (w 0x13bc02a834a8e63 0x9340ce48a189e2 0x7e40f248a384a6 0x1da42cb48a58576))))))) (q (q (q (q (q (q (w 0x22a6264852e914f 0x53a455c073029d 0x17523dfc0730f7e 0x2fc1f845d58376) (w 0x167e1f7859e87e3 0x22d6c5ad0001 0x16a400045af8b5e 0x6562ed81948003)) (q (w 0x15da17dc60b05f5 0x19bc2e245778cca 0x16f632c85bc8b53 0x16fa2e2c6410b8d) (w 0x181c2e445bf8c0e 0x172633385e08b8f 0xbea000c6690001 0x198c30642fb8cd2))) (q (q (w 0x16b631b85ac8bb7 0x16ba2f0c6370c1d 0x59c42c45af8bf6 0x181e3da861a8bf7) (w 0x14ca305c1190569 0x18bc0a7460d86ce 0x92c128819c8c1f 0x18de1f188288c37)) (q (w 0xf962a583e50a9d 0xddc320c7bd029d 0x14d4100851a8cb3 0x1e5c22c46638a5e) (w 0x199623481190b32 0x2232333c3050e85 0x11a442746698aae 0x20a625284e28cdf)))) (q (q (q (w 0xf4a42cc87305dd 0x15a42a64873819a 0x22be2d38594915b 0x1532458c5fd05dd) (w 0x22d612f88b38782 0xe44320c64106e5 0x45c41b48b780e6 0x22ee26488509173)) (q (w 0x14d427c821f10b1 0x95a42cc4c90a5e 0x10f433448bd83fa 0x2306266819c917f) (w 0x1734461c66d0b2d 0x13ec19f85b8918b 0xa74151819c8b73 0x23263178456918f))) (q (q (w 0x165c305853d08ad 0x232e27c84ee8a7b 0x233627b81fb0a39 0x140e28185e10ca1) (w 0x7f4328c2d30339 0x94432848cf849e 0x87c29348d18496 0xbe40fe825a91a7)) (q (w 0x235627d852084b7 0x14fc29d88a70c15 0xa0c0ce48a788d2 0x23662b0851891af) (w 0x14f2444c4c91111 0x115a29ec4690232 0x13ba46dc11708d2 0x20a246ec8a106b6))))) (q (q (q (q (w 0x7f40ce482989f2 0x189631283ca91bf 0xc32470c389070e 0x11e418148e3801a) (w 0xcfc43348e588ee 0x239e336859290cf 0x12f2474c4fb0b25 0x12f2475c3110996)) (q (w 0x12a447548ed8622 0x14cc197853091df 0xdcc471837091e3 0x23ce254889a91c7) (w 0x152247ac4a909dd 0x152a47bc55b079a 0x1ddc24748f98aba 0xa040ce48fb8b2e))) (q (q (w 0x23fe140826891fb 0x2406261832b097d 0x12a447a835b1141 0x24163c4814c9207) (w 0x241e07480e70011 0x198a484c0210355 0x36a331c2fd0996 0x2ee086810f0176)) (q (w 0xdca485c2cf0339 0x23240a6490d8f7a 0x243e165890a9193 0xbe2330c5b10cc1) (w 0x15442c5491184aa 0x19b41768597051e 0x1244321863b0c0a 0x21662648859070a)))) (q (q (q (w 0x12f2489c5110b45 0x1632484c4bf1212 0x19144844915882a 0x246628384ee922f) (w 0xc0a48dc4d30605 0x12f248ec437085a 0x133c476491f899e 0x1124220830291db)) (q (w 0x248e15282f89243 0x1cb61f483610e59 0xc0a492c2a70339 0xa942c749278a16) (w 0x24ae26284bc9253 0x1482465c33b1195 0x18f42d985931022 0x163a408c63b0cda))) (q (q (w 0x1354298892d837e 0x13640ce492f8a0a 0x24ce1d6876a9263 0x14d249ac2df0339) (w 0x102425e4937870a 0x1f6e3ed85969273 0x12aa49dc32d0cc5 0x1824253493d8992)) (q (w 0x182616b8650894f 0x1532328c38d11a9 0x152a49fc55904c6 0xc0a439c54910e6) (w 0xc5425e49418a0e 0x250e1a28302862b 0x224a2c28b0339 0x14ca042c0850102)))))) (q (q (q (q (q (w 0xc0a4a3c509049a 0x18fc29248d991b2 0x24661a289189293 0x11f23c2c2d90f09) (w 0x9bc130494b85fe 0x197e2f0865e929b 0x20024a7c5590339 0x19842a9480186b6)) (q (w 0x19862ab85488aa7 0xe6c1cf4951879a 0xe7e06287668737 0x210a4a9c1bf0a69) (w 0x99c15f4955899a 0x2566132854c92af 0x124a405c35b1015 0x1324484495b8c7e))) (q (q (w 0x12f4199874292bb 0x2586153858e92bf 0xc3c48f496389a2 0x25961e88268923f) (w 0x6724b3c63f0a4d 0x18cc15b496985ae 0x25ae2b1858c8c67 0x19324b6c50b0b45)) (q (w 0x183c337496f8c3e 0x25ce307884e92e3 0x14ba4bac2a30b1d 0x25de28885a30b06) (w 0x159a4bcc2c10339 0x2524240497b87d6 0x9240ce4481872e 0x115a4bec24f1293)))) (q (q (q (w 0x12a43a1497f8232 0x260e2a486d49303 0x119436c82d10d51 0x118c413498588c6) (w 0x26262358730930f 0x1b424c5c54d0da9 0xa5c36b498d89f6 0x26460ef82be931f)) (q (w 0x1e06231878105dd 0x1af24c9c4a909ed 0xa5c39847478e8e 0x178c10742978852) (w 0x2656164819c8bc7 0x9dc2cb4997859a 0x1954177427785da 0x46c08e85ac8cab))) (q (q (w 0x12443c884549333 0x11cc237830288ab 0x88411181949337 0x267e1c7867e933b) (w 0x24aa4d0c46510c9 0xf842a4492b894a 0x20c10d49a387d6 0x269e0ae86a8934b)) (q (w 0x268a4d4c2470431 0x8ec10c49ab8952 0x1fcc29849ad833a 0x26be1f083d28fe7) (w 0x26c63fb81af0439 0x6724d9c9a30da9 0x99436a49b5834a 0x26e60d284be936f))))) (q (q (q (q (w 0x114a4ddc3590695 0xd2a4dec48f0f22 0x26fe27b84f106ba 0xbe24e0c7b106e5) (w 0x1a5a4e1c24f0542 0xcdc42f49c582c6 0x6ba4e3c0af0392 0x12a446649c9837a)) (q (w 0x15642a548cd91ea 0x16042c949cb84c6 0x27360d282168b03 0x12424e7c2c312f1) (w 0x7f429949d188c6 0x27561b384dc93a7 0x275e0a4820300d1 0x53a4ecc1190fa1))) (q (q (w 0x1da43fe49db822e 0x73c3a647698fa2 0xd641db474d8ffe 0x7f413e82e693bb) (w 0x153c47f854893bf 0x5b60b682ee91ff 0x13ba4f0c3110cb5 0x1302438c4f710e2)) (q (w 0x18fc24a49e38666 0x73c36844958ffe 0x279e115868093cb 0x13142a888af0a45) (w 0x1472291c58f0b1a 0x6c26148af840a 0xfac2c549e98032 0x12fc48489170372)))) (q (q (q (w 0x27b618789e293d7 0x14ba4a0c7cb1281 0x222c27a49ef89a6 0x142c2d1835b04fa) (w 0x13d448e887289eb 0x15542a58549019a 0x9ec48544f59346 0x13d42c6882f0ece)) (q (w 0x15542a58549019a 0x13c41ae84f689eb 0x222e202887286bb 0x27c603e80710d09) (w 0x8a4f9c2290d8d 0xe4429343198632 0xe344e0849293eb 0x1d6e3ad86c69383))) (q (q (w 0x222e4d1888b0a91 0x123a4fbc1150d5d 0x6fc2c549f988d6 0x27f628484f093f7) (w 0x13c24ffc2290da5 0x1d9c0ed8a01840a 0x20bc2c6827b033a 0x152c2a480cd1116)) (q (w 0x280e1c683729117 0x22be1ae88af09e1 0x1162502c07d0dd5 0x181c1b94a079106) (w 0x86441582168c0f 0x2826161819c9057 0xafa505c1d30339 0x9ec1554a0d83f2)))))))) (q (q (q (q (q (q (q (w 0x240418d4a0f8372 0x284e25484c29423 0x285637883070dd9 0x85a50bc4a9097d) (w 0xf4a50cc1bf0372 0x14342784a1b87c6 0x1c0250fc1d7143b 0x1aea510c38f072e)) (q (w 0x1a52511c46308ca 0x14d2512c6b90852 0x11943554a27875a 0x11943544a298dc2) (w 0x28b63d783729457 0xdc2517c5050a61 0xcfc1b94a31867e 0x28d60dc821a9467))) (q (q (w 0x1b6251bc2cd0339 0x6fc3f04a3988c6 0x2b41b2806a9477 0xfb40824a3d814a) (w 0x77c4df43ed821a 0x29063d1821a947f 0x22ca521c54f0da9 0x118c36648b38aa2)) (q (w 0x195e5118656948b 0x1b52511c2a305f1 0x77c3ea4a4784ce 0x120c1e94a49842e) (w 0x68e0d189a49497 0x74c0ee8009033a 0x293e03f8008949b 0x293652682190106)))) (q (q (q (w 0x86a40fc3a9103d 0x672528c017003a 0x75c4fe4a5383f6 0x1634199889294ab) (w 0xbf41de48938b16 0xc041db43bb8776 0x7ec1008216877b 0x29661c6849094af)) (q (w 0x296e10d804d03d5 0x6fc0dc81971432 0x12b62a184ac94bb 0x198a52fc60505dd) (w 0x982331c2ff075a 0x13242984a618a7e 0x29960df853694c7 0xc0a533c33f08b1))) (q (q (w 0xca439b4a698762 0x134425f4a6b8666 0xc6c00283d294db 0x29c60db890894df) (w 0x9a2539c00504d1 0x29d62a4854b019a 0xc0a27ac4a909e9 0xc0a53bc5070996)) (q (w 0x14c0974a79899e 0x1b5c20f869694f7 0xbfc18083b8883f 0x29fe19f872494fb) (w 0x85a540c3370151 0x3a4086404d809a 0x7843b04a838052 0x136026821a8ec3))))) (q (q (q (q (w 0x1f542c583eb1281 0x6f410d43eb8b1e 0x13543ea49418386 0x2a1e4da84aa950b) (w 0x2fc1f882c504d1 0x2a2e1c686c89513 0x1aa2546c1cd09e5 0x1e4c36a4a8f822a)) (q (w 0x4e00980369523 0x1b22549c0d5021d 0x1cdc36a4a9580fa 0xbf4180844a952f) (w 0x2a6e0c189c29533 0x22e2544c27f1511 0x65c54248b982ae 0x23c0018090950b))) (q (q (w 0x3b400280ee811f 0x3b60ba82968123 0x3be38c815d0d75 0x5d61f285690a95) (w 0xa5e39b84a9110d 0x221e01084b91391 0x1a4a54ec77d091d 0x1aba54fc705071e)) (q (w 0x7aa550c67b071e 0x2a8e10b804d03f6 0x1ff2332c33f0cc9 0x1392552c63b0cda) (w 0xe3443344e589f6 0x12fc48084de90cf 0x13bc02a81e4954f 0xe4437e4aa989e2)))) (q (q (q (w 0xd7428e4aab8d12 0x28442614aad89e2 0x2abe19f845a9423 0x4a2558c33f09d1) (w 0xcfc48640c38186 0x2ace19b8038921b 0x1b4255ac78f109d 0x11a435c4ab7867e)) (q (w 0x107e20f86ca9573 0x13e427d87ad0da1 0x2af624286c89577 0x163255fc0e10b5d) (w 0x169c3ff4895912a 0x16409a45a78ffa 0x12ac18b84c080b3 0xcbc196858e826b))) (q (q (w 0xafc02587f48fff 0x2b0e0fe804c9583 0x13c2562c7ed0e95 0x165a563caad0402) (w 0x163a459c4571166 0xa8c268858b12f6 0x2b260c382f892f7 0x27ac4044acb8542)) (q (w 0x1632404c4c9122e 0x10040a849178552 0x16cc25989f48803 0x1c7408f85cf0f7e) (w 0xeda4f5c0730722 0x2b3629885350a22 0x1ad2567c2d90339 0xacc15a81cf022a)))))) (q (q (q (q (q (w 0x2b4638e85cd0bea 0x162a2cec59d1085 0xcfc37e48438aaa 0x1e1426a859c95a7) (w 0x16763c284d50b16 0x167241cc33f1071 0x1b122cec2d9118e 0x5ac33c48c793ca)) (q (w 0x45c355416f82de 0x1a5c07186ca93cb 0x1b4451986c895ab 0x57c0b1868895af) (w 0x83c3a8871c95b3 0x83c3c1837295b7 0x2b6e0388ada8f07 0x1cfa56ec1cf02ce))) (q (q (w 0x287239fca5900fa 0x8a41774a1d83b6 0x2b861b5851c95bf 0x236a4bac4d112e9) (w 0x1c439a4ae38c5e 0x154448a4ae5844e 0xda573c597091e 0x1bd204dc3310136)) (q (w 0x96233ec6c30cfa 0x1c1344ae9837e 0x29c0e0825895d7 0xa7c4924aed8156) (w 0xc1e183837495df 0x2aa578c63308b1 0x53a579c2070402 0x2b6a57ac11f00e2)))) (q (q (q (w 0x20c3ae4adb839e 0x67257bc04d0436 0x21b257cc239047e 0x16042464425884a) (w 0x108621085e08b03 0x1ff2436c1dd1581 0xbbc2ff866d08c6 0x2bee09280089583)) (q (w 0x86257ec9010605 0x18541864aff83c2 0x232c501430d8b5e 0x15fc54e48cb90d2) (w 0x15fe2cb87db0ce6 0x15fc2be857b0e61 0x15fe264858a8afb 0x29b2398c4470b19))) (q (q (w 0x2a762548a6d834a 0x13ca53bca770a65 0x27d21a2c507068a 0xf941e949f58466) (w 0x87c10c4b018a9e 0x22fc1d64b03839a 0x19b43da88b2960b 0xb4c3bc82f89167)) (q (w 0x2c1e52d89cc8ef3 0x172c584c63914b1 0xadc3ca81529617 0x156414e858c82a7) (w 0xe5e1cb89d0961b 0x1fa24e8c21f05dd 0x2c400587e9864a 0x165c1ab803d07be))))) (q (q (q (q (w 0x53c0a6848f0922 0x1df433581330262 0x17dc2f985c50ba2 0xf608a846b056a) (w 0x2c3e19b83310a69 0x43408780d101e1 0x2c4e317884e9623 0x644e44b159156)) (q (w 0x2c5e232897e9393 0x14ca58cc81f0945 0x2464404487790ee 0xc0a404c4a90e6e) (w 0x246629987cb06ce 0x14ca175c5fd05d5 0x156c57e4b1b8a0a 0xfa448c4afd8952))) (q (q (w 0x2c7615287309233 0x2c7e231811f1165 0x2c7a508c4a91421 0x2262590c11f025a) (w 0x8a45604b23867e 0x14d428a891a9583 0xeac534491b8a66 0x21da48dc91b14d3)) (q (w 0x73c159487789f2 0x64c1398503164b 0x165c1aa83db0cbe 0xc942f9866d0b32) (w 0x1e044c385fd0bfe 0x16620c9c46305de 0x180c336877d10ee 0x2dc4a642738bfe)))) (q (q (q (w 0x2aa05bc2b70566 0x374085432580be 0x21de2858afc8a07 0x132e26583b10a69) (w 0x13a24a6c9ed0895 0x1f438e44e98c92 0x27b60fe8aec8c93 0x6521f5c3eb0a61)) (q (w 0xc1426041959332 0x2bf604384889333 0x2c9e15f81f905cd 0x84a2fcc5f90a65) (w 0x53a3a8c1510ea2 0x13543694b298e5e 0x19b45734b2b833a 0x2b9e2e586390b9a))) (q (q (w 0x21f2118c23105e1 0x2196432848f07fe 0x21941fc83fb1191 0x8cc20a882690fb) (w 0x21640ce86d312c6 0x118c16488c9859a 0x1b3c0bb867f02aa 0x2cb636c87550aea)) (q (w 0x1dc2597c4630b2d 0x12a41ae4b3180e2 0x2cd628784f29667 0x53259bc5730da9) (w 0x2ce643283fb15ce 0x1af259dc4d507d5 0x2cf6037807d0fea 0x1aa423581171671))))))) (q (q (q (q (q (q (w 0x15142a3888a9673 0x1d540aa8b388a8f 0x44c02c4b39965a 0x197c0a685bb04f2) (w 0xd542b983fb0bb6 0x1df424885990b2e 0x180c2e585a90cda 0x106420b85fd0bfe)) (q (w 0x11ac4c482ed03da 0xa7c15386a9033a 0x63c04a8b39051e 0x2cb43aa857902aa) (w 0x8140fe8a6280b3 0x68e11f81a28227 0x246a02cc0590db1 0x76c59a41ed849a))) (q (q (w 0x16602c86c684f3 0x2cc21aac08b0439 0x16436643fb844e 0x123c39e89da80b3) (w 0x106e20d86a91062 0x10542c68975129d 0x1aa4367811710ca 0xb0c32b8575166e)) (q (w 0x16ee0aa8179054a 0x197e36784c90da5 0x1d5239ec2511675 0xe3434745bb8b76) (w 0x264a347ca210d0a 0x45c41a48658676 0x1b342dd8058906b 0x16ee26884c080b3)))) (q (q (q (w 0x1b3a4c4c2630da9 0x118c2474a218aea 0xfa4199844a965b 0x14d2598c58d0b16) (w 0x2cd61d284d504a6 0x74c59cc2390431 0x2a063ff8a809677 0x26624c7c98f0d2d)) (q (w 0x1f40a84999833e 0x13244044b3f81c6 0x158c14f858c9013 0x2d0e2aa88729683) (w 0x2d162aa882f0339 0x2d125a3c94309dd 0x10545a08b37059e 0x261411488269693))) (q (q (w 0xb3c0ce8b350da6 0x55436386bd0596 0xb440c78b490d9a 0x121c3654b4980b2) (w 0x39400085c09697 0x1d545a48b4a81cb 0x20d623288348b83 0x170624385c10d95)) (q (w 0x67426a82530a61 0x17041fb84889693 0x2d3e26b8534969b 0x63a440c2291101) (w 0x8a42914b51859a 0x148e38286eb0e02 0x2206440863f14b1 0x1c8403e833f0cb1))))) (q (q (q (q (w 0x296431f886896a7 0x149c1148a048c7f 0x18f43d785b306ea 0x2d4c1c68a590c72) (w 0x42c05e80da96a7 0x36a5aac2ff005e 0x148a5abc0bd07e6 0x1c1437f870109f6)) (q (w 0x130c2a084ae8a47 0x148c5a983050826 0x28c0d5853309b6 0x8145aa810b004e) (w 0x65c35e815503fa 0x2d5c3b684c50222 0x66c0bb843b0b1a 0xe344b38a5896a7))) (q (q (w 0x1f43b886f492cf 0x148c540821f12ce 0x196c0f684c509b6 0x1af413585430aae) (w 0x9ae2c681970336 0x7f405483851209 0x3e4094805b0096 0x5545a980dd01ce)) (q (w 0x104a07cc1770222 0x28429984db096a 0x66c5aa810b0146 0x32c0738177032e) (w 0x81402984f10252 0x5dc5ab81db0f9a 0x1f44b945238336 0x3e437e86b30e26)))) (q (q (q (w 0x10ec3b6858d0a46 0x4440aa84890cae 0x170435e8b5102ee 0x148e231869281f3) (w 0x1ca2482c22912cd 0x1adc03e89db15ce 0xfcc1f84973920a 0x1bd458589da9503)) (q (w 0x25ce4b98a050d5a 0x3a4073841104d5 0xeac08588a101ba 0x12b4051809f013a) (w 0x25cc12684c90a66 0x131435e81550d92 0x10ec2c68a810eda 0x23144ed40a382ee))) (q (q (w 0x1bf4359807d04d7 0x16342a880a30e32 0x55424486570876 0x14ca051c1770d7a) (w 0x81405144ad9146 0x3e45a88177164e 0x53a051c19b0b82 0x81425640f98b96)) (q (w 0x124452c83850e12 0x11ac17686030efa 0x1bb437d870f0d62 0x3e43f144ad8336) (w 0x1f4363811101f3 0x1bee08b86b68ddb 0x1dfe52c877f0e9d 0x33400481d900ad)))))) (q (q (q (q (q (w 0xcec18284130046 0x27c04e837306ea 0x298c29981ad070a 0x2761028197049a) (w 0x1dfc04e86fb029d 0x2cf43f185cb0f5e 0x12b436486ed164e 0x27e0cd81550d7a)) (q (w 0x18e404e8a590de9 0x276c2e785cb0c3a 0x2c9c04f8a050d5a 0x12b432b86c90dda) (w 0x2760cd86bd02aa 0x1bf43e2807d01f1 0x2d440bb809d0dde 0xa3c08080fb01fe))) (q (q (w 0x2d342e081550146 0x267c248409d8d7a 0x2caa04fc5cb0c72 0xb2435e84c5120a) (w 0x140c1fd40a38d92 0xa2c0ce813d0392 0x13544ca40f982aa 0x28c07c852281f7)) (q (w 0x5543b6843b0b1a 0x122457786c70d7a 0x63c366809d0b82 0x3e618e84128147) (w 0x13144b984d51289 0x2bbc21d876d0b1a 0x1b3424486570d92 0x55404e80a302ee)))) (q (q (q (w 0x219204ec6bd0b82 0x83c1b98ad7039a 0x18e436a85eb0f5e 0x12443ac856b0c86) (w 0x19fc36b838f044e 0x1b243638a3913e2 0x1b5a051c1550d9a 0x195c36386d90afa)) (q (w 0x27405181770d9a 0x27635e85c102aa 0x28e04e82d1031d 0x67207fcb1313b5) (w 0x16cc29384c512c2 0xe3411482ef0c02 0x1db426a86d30d8e 0x1b24167819d054e))) (q (q (w 0x554365843b1682 0xe1c3cd41018d9a 0xf74110838903b3 0xbbc248848f04ea) (w 0x17f431c813105da 0x6cc2e685cb0b52 0x674232811713b6 0x7621c3c07d0d72)) (q (w 0x123c13a83dd0442 0xbb417784250922 0x16a42fe86390262 0x45c0d985cd0b96) (w 0x1aa40ce846513b6 0xb2c363807d070e 0x1b340ecc6bd059e 0x28c0bb81010d92))))) (q (q (q (q (w 0x17040aa86bd013a 0x67c109409d969a 0x4062e989da8147 0x28e413ac11f10f9) (w 0x2b6c36843878d8a 0x288433f84f5044e 0x1b2c35e86c5166e 0x13d613a86c4895b)) (q (w 0x1b343628a2b04e9 0x17060bb85038d96 0x19fc113873315e9 0x27435e81550d8a) (w 0x2740aa85c10c03 0x180c17745c18d8e 0x95e0e182568ddb 0x27723cdc1b70a61))) (q (q (w 0x14142798b1b11e2 0x241624386c890cb 0x17dc177820b056d 0xd5c3f4420b8c06) (w 0x124424783dd0162 0x1df409881331096 0x119410585c50ba2 0x1f403b89f70d5e)) (q (w 0x2982058c48700f6 0x2e4110822304e2 0x2c5c17782b50262 0x17d42d486a908ca) (w 0x172c2fe85cd0f6a 0x1af4058871d023e 0x123c19e84208163 0x1782105c4251132)))) (q (q (q (w 0x1094105846108be 0x55405886c48417 0x18040bb85c1013a 0x163a04ec6c70d9a) (w 0xb4436c40b18992 0xd5e2ba86ca84e3 0xb244c288c90db1 0xd5c0b486cf05a2)) (q (w 0x276a1abc7570cfe 0xf762fe86a90b96 0x108637685d113b5 0x89c03881690d52) (w 0xd5e33f83570d7a 0x106e35484650835 0xe74030850f15d9 0x247c2ab8303168e))) (q (q (w 0xc92212c4a91116 0x2cd44ca8325849a 0xf1c201445f874a 0xe541c986290616) (w 0x118c24784950c72 0xe4c40884908617 0x105420c84170f56 0x16942d786150616)) (q (w 0x21f4368811b09f6 0x1ec0378463084a 0x9c428f86bd00ee 0x2cdc0b486bd0452) (w 0x117c36985751442 0x261443e806f0296 0x8a43b8407782d2 0xbec311839900f7))))))))) (q (q (q (q (q (q (q (q (w 0x105c1fc845306a6 0x18e424784910832 0x5442e685cb0f6a 0x7a44ab414b82d2) (w 0x12a41028081010a 0x2cd44ae88a908be 0x181456f86d3074a 0x1dc0a5884d0c86)) (q (w 0x28844c2887d0222 0x2540b486bd166e 0x119443e40778d96 0x52e0b486a9022e) (w 0x1aa44c2811710f9 0xd5c03b814a85f7 0x1b243ab86cb013a 0xc002812880ef))) (q (q (w 0xc2e1b784888297 0x2774299407780ee 0x14097435391e2 0xe9419243578006) (w 0xe660b48386864b 0x24841ce89ed0155 0x2bcc1b643a580be 0x4e41818a7b073a)) (q (w 0x42401780d701a2 0x1e7c02f83a5021a 0xdb209cc32506ae 0x123c22e8325840a) (w 0x18e408484151242 0x53c09785cb01a2 0x1bc040837f06fa 0x4440b4805f0272)))) (q (q (q (w 0x2bb209cc3570f3e 0x2484097839d0102 0x41408680d1026e 0x4e40ce8b35005a) (w 0x1b2a09bc3570f3e 0x2bb209cc0770732 0x249409b4085810a 0x5a425682dd05be)) (q (w 0xdfe00b80f0826f 0x16342b089310605 0x2121ccc9210b1e 0x522042c39900c2) (w 0x2484472839980c2 0x674016810f0892 0x1632042c08501a2 0xc0c49083a58ac2))) (q (q (w 0x6721cec3a1073a 0xb741ce8085166a 0x4dc16f82dd124a 0x4e43648169095a) (w 0x163a042c077013a 0xc2c042409d89aa 0x14cc12b852e810b 0x4e606b8148826f)) (q (w 0x1dc04281690a05 0x216231827480ef 0xd0a03bc0770ead 0x241403b40418082) (w 0x46c00780e484af 0x1ce40a78211023a 0xbbc3b885fd0b96 0xfdc0b480f3001f))))) (q (q (q (q (w 0x246a072c6bd00fa 0x9b436a8b2b0aae 0xa642b8876d0b1a 0x216417686cf051e) (w 0x118c369867f04e6 0x87c21d816901e6 0x88c11382210452 0x243c51b86ba8237)) (q (w 0x1b641678b2a844f 0x10ec3b6858d0516 0x172c4ed822684e7 0xa7c15382ed0bfa) (w 0x5a408d8273051e 0x95c072822900fa 0xc72072c6bd00ee 0x46e1a584130006))) (q (q (w 0x15f2072c0e50dad 0xb440ec422788c6 0x5a42bc82270db2 0x39603b80e5120a) (w 0xad4176826f0531 0x17342e585f50bfa 0x47c32482210446 0x3cc03e86c5001e)) (q (w 0x39448283f702d2 0x26720ecc6bd00ee 0xad4176820b04de 0x17d43da85fd0c72) (w 0x47c32485cd0b96 0x1b2403e86c5001e 0x3cc24383f702d2 0x1dc07281d90d7a)))) (q (q (q (w 0x6e425f400f8d9a 0x2b4c3894077838e 0x13ec1c6888481cb 0x129427485e483b3) (w 0x272105c19f041a 0x15642c6409d854e 0x141c44e420d853e 0x88e04e819c8443)) (q (w 0x89e37f84fb0e01 0x1c6a12bca210d95 0x9ce38587070ae6 0x1c92185c1cf1561) (w 0x80c0a4434388c6 0x7e4554439d85c6 0x3343b343a189e2 0x15fa066c5490a96))) (q (q (w 0x15642c543c78ab2 0x109643c835c8833 0x1b1a22fc2fd1301 0x574356400f801e) (w 0x13a623286ac895b 0x213a287c5111151 0x81429845a588ca 0x16be3cb85928b53)) (q (w 0x1b3a2e0c1c30fc1 0x178636a85c58ae2 0x2b3a185c30b0d91 0x1b5c21d89751682) (w 0x178459b856b0d96 0x4540a745e5801e 0x76432f460182ba 0x1db42318551098a)))))) (q (q (q (q (q (w 0x1b4436c82a50f4a 0x15ac36586d70d92 0x1784258800f166e 0x17c417c41d98bca) (w 0x57408086348bc3 0x179603e81018b4a 0x76636681d90da9 0x185619f8117116d)) (q (w 0x112453a819909b5 0x16742ee85551086 0xa6c5674623854a 0x1a12314c7870542) (w 0x1802376c6dd15ea 0x1b8c37f86b500fa 0x12ac31187588c03 0x1e12311c00f03b2))) (q (q (w 0x2304566470789a2 0x1c2e16c82d505ea 0x2407383d10825 0x130402b81a70e37) (w 0x10e4188806d0692 0x1c2c0f384cd05fa 0x5e40c182d90f0a 0x3c2ce87570c52)) (q (w 0x5e40c1808f0256 0x188c0ec800f0c52 0x11943c489da80db 0x27c40f3c6a90257) (w 0x60c21cc68f0693 0x10e2311c15502f2 0x1dd40ae82f9049e 0xb6c16c87850d52)))) (q (q (q (w 0x1af4007806d0c46 0x5740b3867a80db 0x3c163806c8873 0x156413e854a80db) (w 0xf1c0ce470b8c36 0x944125870b0956 0x152a1e3c2a51246 0x1ae2385c27d0516)) (q (w 0x1d9e373872313b2 0x1dc620784050211 0xa2c144854d0eae 0x7f4128819d04fa) (w 0x3c0ec83c705f2 0x180442786c8878f 0x190c31c85d30f1e 0x1aa40ae84910f0f))) (q (q (w 0x81429983850cae 0xa6c0ce824b05ae 0x1af400783c70542 0x24f438543c780da) (w 0x5e417a82e50faa 0x1ebc51986008f3f 0x124432186390ba6 0x14cc1c286c90cae)) (q (w 0x7643cf824b040a 0x27c40bc815500da 0x1af400783c70306 0x123c2bd85968c03) (w 0x17d433686390ece 0x11ac4ed85cd0b96 0x18041a48a9f1542 0x5540bc818313e2))))) (q (q (q (q (w 0x1b435e800f078e 0xf1e0b3867e8693 0xb4c24487c30ed9 0x3c152892303fa) (w 0x15643d284888c03 0x7f40ec860105ca 0x1b400782a51246 0x1044204810c8c03)) (q (w 0x6dc3cfc7590982 0x1de430481c10386 0x1b940e787208f57 0x174c1e3814e8fd3) (w 0x1de417987aa878f 0x1e1e3c386a88ef3 0x15ec3d5c5970db1 0x17342fa866d0ece))) (q (q (w 0x80c055806f13b6 0xe14247881b05ca 0x1aa40ae87870922 0xa243b8854c8af7) (w 0x1dd4172827d0516 0x1244347857b0492 0x195c354815d0f0e 0x3c30084890ef2)) (q (w 0x1b41a481d90d7a 0x1af400783490c46 0xd265428a0883b3 0x6742bdc4cd0eb1) (w 0x186c1a482c30faa 0x764036800f0582 0x1a3c4f8812a80db 0x1aa40ae819d049e)))) (q (q (q (w 0x1b42f082c1058a 0xb0c00786bd03b2 0x1b431181d9001e 0x1b636686bd001e) (w 0x1b720ecc1831221 0x279c372434980fa 0x1aa44cf812a8bc3 0x27c446884390c03)) (q (w 0x3c17c86bd03b2 0x4aa0ecc6cd0d92 0x57403e86d3071a 0x1e7a311c2d30d52) (w 0x7040e181b70eda 0x7f42448623033a 0x76400786bd05f2 0x188e0ae885a83b3))) (q (q (w 0x76636681d90d91 0x1674517857b0f09 0xd4c3e6457b85ea 0x27c38e43538a12) (w 0x1aac1c7812a813f 0x1b2432b809f0d02 0x15ec35e89f102aa 0x1b40ec81790306)) (q (w 0x276c355409f801e 0x5540f3457b8e3a 0x1a3c35e89f102f2 0x27c00781d90306) (w 0x76654786c4813f 0x219204fc09f0d99 0x60c17b819d03f2 0x79e14d82a10c52))))))) (q (q (q (q (q (q (w 0x174c354815d13b5 0x1b2403e83730c42 0x1f341c2833b05ef 0x18a63bd87df128e) (w 0xa6c1a9877b05c9 0x27c0f386bd0c52 0xa6c30d800f00da 0x79e366800f013e)) (q (w 0x2941ac802f0769 0x26ec05743538156 0xd4c02780930022 0x60c0ce82030f9a) (w 0x79c14d82a100da 0xbda1a9c00f013e 0x1f3419d86cd0d1e 0xd4c35e819d05ae))) (q (q (w 0x79c14d82a100da 0x27c179800f013e 0x270c4e7406d801e 0x24dc095409f8306) (w 0x27c43ac86a9099a 0x67439e8155013e 0xb0c17c82c50582 0x27e2f886cd058e)) (q (w 0x25e202cc0590d95 0x27c0f3c2510496 0xbce3b2820e813f 0x3c35e809f00d9) (w 0x1b44e7800e813f 0x10bc54482be85ef 0x83c082810d039a 0xa8417c821f0382)))) (q (q (q (w 0x17c6300868486a7 0x149c012819f101d 0x17c411580970422 0x1bec06e835305ea) (w 0x16cc0a781510222 0x18f42f585d30b7e 0x1a3c21c84910c86 0x2a6c4f882a1058a)) (q (w 0x27c24486570d9a 0xb1c35e82f7058a 0xafa036c06d001e 0x1aca04fcaad0a86) (w 0x269c27a42f582b2 0x1b2c3c286090cae 0x1b400786cd090e 0xd4e21c84f485ef))) (q (q (w 0xbde00789cf05ed 0x95a2dfc843166d 0xa8424385bf09a2 0x121c365800f05ee) (w 0x10e420d45bf80da 0xbdc16d8a9b090e 0x1b342df806d001e 0x5e402c82e48837)) (q (w 0x65c0cc825105f2 0x59c1c340598542 0x121c16286cb0cfe 0xbec1a943879536) (w 0x2a6c1c386570872 0x1c41e3864285f7 0x1c243438117072e 0x10e417d86b10e1e))))) (q (q (q (q (w 0x121c02c8a9b070e 0x3c17b86bd00da 0x1a6a007c6cd0836 0x191202cc16902c6) (w 0x38c352406d9272 0x57434a42f78ade 0x10a438142fb82c6 0x10a437343538d3a)) (q (w 0x1a442148678870f 0x123c2488353071e 0x1a540b9867a878f 0x10a4395416f82de) (w 0xe1c34c41738d4e 0x123c2318a9e870f 0x118c0b9441b8926 0x10743874173878e))) (q (q (w 0x5cc20d45bf8d4e 0x93c0be8a2282e7 0x93c0be82f88837 0x1c1403e89da8be3) (w 0xe3435146018d76 0x122c247849106a6 0x59c0b186788c53 0x1c1411385988d0f)) (q (w 0x268c26c844a8d33 0x1ba2351c8430bba 0xd8423d46b1823e 0x1c3e08f86808e13) (w 0x1b9c395803d0d71 0x1d9e03e89c0807b 0x1dd631c838f1459 0x1f523bcc33f0ecd)))) (q (q (q (w 0x65c128877b899a 0x16a612585a88f0f 0x29405583310071 0x1f7e0e48ab28f3f) (w 0x2b8204dc0110135 0x82433e480f840e 0x1b6268806c8413 0xfea33ec19912f5)) (q (w 0x59457243fb82ca 0x18560ac86149023 0x152239ec59d0e79 0x57441a485b8952) (w 0x4ae0ae812a906b 0xef2432c38f06e5 0x4644d043bd85fe 0x21f6182833890f3))) (q (q (w 0xbca442c4fb0e25 0x8ac346489d839e 0x19ea3f4c1cf0fd2 0x217642e815702be) (w 0xc1a45bc5d10e39 0xe443a648c98722 0x234658780368e9b 0xbd621c82f50d11)) (q (w 0x1aca21cc1570d65 0x73415b48f1944a 0xf601e87169223 0x25fa48dc1d70431) (w 0x17cc3c782b5116a 0x1d36115874c916b 0x276a331c6630605 0x1c6355868100e2)))))) (q (q (q (q (q (w 0x1f42492c6371135 0x1f4608f85cd0bea 0xbe2498ca5b042d 0x1e445334937847a) (w 0x24e608c846514b2 0x192249ec11914cd 0x1fc57f49478fa2 0x2b409f80a892c3)) (q (w 0x25ce23188fa827f 0x1faa4bcc38d1461 0x149a3f5c2bf039a 0x5dc082495b92b6) (w 0xf342a6497b81a2 0x12b60b484ac932b 0x1bc24cec1690dd5 0x2abc375499f82d2))) (q (q (w 0xcd408249a18de6 0x2bec25643358212 0x270e01780a6934f 0x26a24e7c18f020d) (w 0xa5411849a980fe 0x1bc42be871e8463 0x208c19c42958ada 0x32c2a7482389ae)) (q (w 0xde41a549d98192 0x12b409389a686f3 0x277631b847a934f 0x9724f3c5f51641) (w 0xfc408349ed837e 0x8740df8a0a93ef 0x156c4ca4a058436 0x1e8c3d0819c8ab7)))) (q (q (q (w 0x26561e8854e8f43 0x1af2512c51706d9 0x21042994a2d8432 0x296e195831c9083) (w 0x182e357860b0db9 0x1d32473c4fb11cd 0x70401a474d80ea 0x1aa01ac5350672)) (q (w 0x1ff436941ff83fe 0x20bc40a854a94c3 0x27d436948158b1a 0x2a12544c6c90cfe) (w 0x257426484bf036e 0x26c60ee89b092bb 0x41c086828501b5 0x1b443b486d2951f))) (q (q (w 0x299c38247698db2 0x1da435e4a9f8e4a 0x2abe2f982b69543 0x14ca559c7b508ad) (w 0x47c3b44acd9546 0x189c0da85aa8ed3 0xf2c177827703de 0xf2e176859707b2)) (q (w 0x1bac37c84fb0cc9 0x16ae37a86ad0de6 0x2acc15a80b90795 0x1cc33f40b9856e) (w 0x19ea332c6c90c4f 0x115a559c16502b6 0xef43844ae1823e 0xb5c12a884095cb))))) (q (q (q (q (w 0x1a3408f88aa9083 0x18e42e9878f1646 0xf1e36683c70c86 0x1bf437f8add0d09) (w 0x1a1c56c869e95bb 0x26764ce86fc8d0f 0x1bca56cc8610d99 0x1a7a573c71302d2)) (q (w 0x672576c6ef02c2 0x2cc1304af3838e 0xad40da822f04de 0x16dc17782ed1096) (w 0x1a6433a86050ba6 0x8be38086eb023e 0x2b4c44c87970ff9 0x2aa130c7150e26))) (q (q (w 0x1e3c533426f8486 0x1e3c3358a608d33 0xcfc08f8af094c3 0x1ab40ab869a95eb) (w 0x2bfe0b0869495f7 0x2c2e19f811915e1 0x261c37a838d0929 0xf6427f8552892b)) (q (w 0xbb45978599036a 0x1ff437a43d984ee 0xcfc229849507b2 0x18e43c786430c0a) (w 0xf66247863b0cda 0x2c8a117c99d045d 0x125624786390f1e 0x2b8415b80b50795)))) (q (q (q (w 0x1254379811f1096 0x174c2db878f0cda 0x190c31c863b0c0a 0x1e4424640b5891e) (w 0x5a437a838d1132 0x122c05a8ae7067e 0xf2e4cc8210816b 0x11ea24ac12d1165)) (q (w 0x12423c8c2fd05fe 0x1dd61c780750eea 0x288a4c3c5591119 0x7140ce499984a2) (w 0x1bf42be8702961f 0x173445586908e07 0x1c0c36689e70afa 0x1c0e3ad86c7023e))) (q (q (w 0x1e3c4f380e51131 0x39617785fd0bfe 0x14cc10f875b0d8e 0x12ac31b847b06ce) (w 0x2b9422e87031176 0x2c4e3178a668e07 0x1c8a58bc4830e05 0x1b342be866b0d32)) (q (w 0x14cc08f84f90b32 0x22ec07286c9043e 0x16d42fb469988ba 0x153412f811f056a) (w 0xd8423d83e307de 0x16d622e8699070a 0xd9c299821f01c9 0x12ac31b847b06c2)))))))) (q (q (q (q (q (q (q (w 0x396241845d0b6a 0x1af41c282470bf1 0x18e433586490922 0x299c31a878f0ba6) (w 0x1bac37786f3023e 0x2c5c241845d01ca 0xd841f1847a81cb 0x154427c85330a9a)) (q (w 0x165c2cc824704be 0x16dc33586bd056a 0x2bc431a878f039e 0x2b9c08f833f14ce) (w 0x3944ce8b1708ba 0xd9c4ee40e58906 0x15322dac9030952 0xf8c1f785b7025a))) (q (q (w 0xd9c2cc847b0cea 0x1252096c45d09f2 0x12562fe85ff0be6 0x4b4299821f05de) (w 0x17ce22e8ae5023e 0x1af42fe85cb0c91 0x17e610f824705de 0x17e435e81930df9)) (q (w 0x64e28f821f048e 0x163412f828f0fc9 0x11ec1f183ef0a9a 0x15e40c9853306c2) (w 0x17cc08f812d0eb2 0x120c07285b50a72 0x4b60b486cc81cb 0x22aa072c48301ca)))) (q (q (q (w 0x1b1a0c9c38f0f12 0xa3c44a40e581ca 0x17e61b0860c8be7 0x183608f863315c1) (w 0x1c22319c4a51249 0x11fa334c8bb0cd2 0x1a663ac87870c12 0x174c45588410d11)) (q (w 0x1bf43898a670c6a 0x1af2384c11f08ba 0x87c12a824515ba 0x1af403e889c8f13) (w 0x87c12a82450d1a 0x1c2436481930bf2 0xd8408f847f08ba 0x1c264cc86088d1b))) (q (q (w 0x11ec346884182aa 0x1a6433484ab0c6e 0x1a36072848308fe 0x1d6234cc36113a9) (w 0x120c34688958b6a 0x227624186cc8d1b 0x64c384817d0cfd 0x1b24420811f08ba)) (q (w 0x39423f868d113a 0x31407c40e58906 0x1a3613480f9800a 0x5f429b8923138d) (w 0xda41b3836104aa 0x39607286d88a6f 0x1c2637b856d0de1 0x1b243688a611645))))) (q (q (q (q (w 0x2252420c0e508ba 0x210642088958906 0x190c31d85b70171 0x2e652c877714b2) (w 0x114c24883890c49 0x17f4301878f0efa 0x9dc0da85528713 0xf6c1c482ed05de)) (q (w 0x13f427f833f07b2 0x23821c4c5990b2e 0x1df4229849107ae 0xe2433586730f1e) (w 0xad21c4c33f07b2 0x212c1c485b70166 0x279c0b486350b9a 0x2ce29c8b23023e))) (q (q (w 0x125405c43898dea 0x1c84379811f02d2 0xc1449540b98a72 0x16cc51884e30ca2) (w 0x19ac33887af0cee 0xcfc3fe84fb071a 0x8bc05c838907af 0xfdc24185b504c2)) (q (w 0x15e4072853908ba 0x16bc533422f9082 0x50c055438989f6 0xe1434e81770212) (w 0x1bc06e80f70d0a 0xe5c248828f043e 0xbbc3a9884b091e 0x12542e6863b05da)))) (q (q (q (w 0x1bac4ce811f13ce 0xf6622e86fd0e02 0xfdc13080b30171 0x47c15b40b38af2) (w 0xd6c2db84f3039a 0x165c23d867506ce 0xf64059855107de 0x394420848308fe)) (q (w 0x8bc420881708ba 0x2ce07284830f22 0x2e63fe879714cd 0x1732059c0b30d8d) (w 0xa744b4422f93ce 0x25a21ecc9750b1a 0x120c23f83d90ab2 0xf6642080b312ea))) (q (q (w 0x288a1edc07d0d79 0x25a424ac2a31032 0x1b340c9867e89fb 0x13fe0be8155023e) (w 0x156436484fd08ba 0x120c23f8791102e 0x210405980e507b2 0x220c44c40b38db2)) (q (w 0xf6619f80e582d2 0x9822d7c15b15fd 0x5a443740b5816a 0x98637b871713ce) (w 0x21ba312c8850e29 0x1c42338c99d13ce 0x15b44cf46858ada 0x9861308685052a)))))) (q (q (q (q (q (w 0x2da14ac6710df9 0x16640da81f3151a 0x18142db866d05da 0x123c41386430c76) (w 0x117420a835b06ce 0x2de36680590d8e 0x1b420f9c23d1445 0x123431d866d0ffa)) (q (w 0x1c0a2b6c6d3071a 0xa5405a8919048e 0x105429c845d07ee 0x1e44226800f0e5a) (w 0x2d605983e9092e 0x67414ac2a1126d 0x5e4338c2d305ae 0x2d42da82608e07))) (q (q (w 0x1174226800f0e06 0x125c3c8847f082a 0x152205ac0b307d2 0x22ec29784ab0b06) (w 0x1c5408f80b884c3 0xcfc42340b98e26 0x1b242b680b88e23 0xfa423d836704c2)) (q (w 0x117420a84050e5a 0x2e60598497016a 0x2d421d8539016d 0xfa424b847b0172) (w 0x192437640b78166 0x27c410785e90ba2 0x1a1c10f82450d7a 0x98615885371232)))) (q (q (q (w 0x1af4037826f0cfd 0x47c324871d0bf6 0x190c2e9816309fe 0x1b4c34b838d091a) (w 0x2dc13086cd0d92 0x10ec05c84f3039a 0x20041b38369016a 0x11fc3c8847b0e5a)) (q (w 0xfa420a845d092e 0x2262059c6d90166 0x1b4205ac16910c6 0x2de3c786a9127a) (w 0x1aa436889390d99 0x98636480b98da6 0x1b1c05b898f0fc5 0x12b625686cc84df))) (q (q (w 0x2bd40378b0305dd 0x9bc08085fd001e 0x1aa436386d1016e 0x120c22e86cd0d92) (w 0x9be12384ca816f 0x239447588290ff5 0x39431883850fde 0x1b1c368833f14ce)) (q (w 0x120c366811f08ba 0x1b441c683d881cb 0x3941ecc6d30d8e 0x120c36486cd08ba) (w 0x39605980b70eb2 0x34606880e7020d 0x120c007826f07b1 0xf660b4870884df))))) (q (q (q (q (w 0x227402c88e504de 0x3944ce875b095a 0x39624180b308ba 0x12a41b388f708f9) (w 0xbf44a5426f9206 0x13fe13787588997 0x2b8229bc48b0166 0x42c31486390f1e)) (q (w 0xf04207819d04fe 0x152c0de8a0f066e 0x166c480873710b6 0x12a447783110a1a) (w 0x11dc181845d1206 0x39444e853708f2 0x1cda2b6c7590166 0x1a1438b45d1864e))) (q (q (w 0x3345498a748d0b 0xf6448184a90b36 0xc0c44e8059005e 0x1d6c256847908ee) (w 0x3942b681550906 0x1dba1ecc0b30562 0x3a23bc40f073e 0x7f42b6c1f9042e)) (q (w 0x12dc14182e10552 0x20bc2c48483019a 0x1bb615885dd0aaa 0x9ec0ce81fd0bf1) (w 0x205c47b854b08fa 0x177426586ed0956 0x1bb62418555105e 0x133c066c4ab0199)))) (q (q (q (w 0x177415886ed11ca 0x2cc1ec85550b12 0xd6c405811a8ddb 0x9bc141819d0f9a) (w 0x155441785dd0996 0x1e3c584411b8906 0x1b4c57086c90e2f 0x1b323f1c3c10d9a)) (q (w 0x2d043f187fb80b2 0xcac20982df168a 0x1bb408d88e509a6 0x17742c4848308ee) (w 0xac422e83d90aaa 0x2a8c298411b8166 0x31420984b50976 0x18dc2ad827d04d2))) (q (q (w 0x120c12285f908fa 0x1aa42f286c887b3 0xf6435e86cd0da2 0x153a1ecc2b10906) (w 0xf6425588ff01f2 0x3e624184cb0562 0x91417a800f078d 0x11f42fc82550f12)) (q (w 0x46c22e80f907c6 0x1a3207cc4830166 0x11f41f1855b05aa 0xac407c826f0d32) (w 0x120c26580b30236 0x1b240ae80b881f3 0x13fc12ac6cd0d52 0xb6c07c80b30906))))))) (q (q (q (q (q (q (w 0x2ca07cc0b30236 0x20bc3c243c785b6 0x2cc08d80f90aaa 0x46e218879c81f3) (w 0xf66265826f0d31 0x23ac10f820b0981 0x239448c83330652 0x1b240e7833f0e5a)) (q (w 0x82e35e87590da2 0x2cc07c811b0d99 0x48c09080008237 0x299c00686130003) (w 0x1ebc3c786bf11c6 0xe34422848d0c72 0x1b2436984b1067e 0x1a12090c7590da2))) (q (q (w 0x2cc05b826f0a6e 0x2de07c8497095a 0x1d62091c98f05e1 0x2dc47280e514d6) (w 0x246205bc0f90166 0x113405b800f048a 0xfa423e83610996 0x95408d848b01f2)) (q (w 0x82a072c11b0916 0x2dc47287cb048a 0x48407c80e50166 0xfdc07288e50642) (w 0x2cc07c841508ba 0x14dc08d40e58236 0x2de05b83c701ca 0x39635481191169)))) (q (q (q (w 0x39431c82fb091d 0x155421984150d9a 0x2dc22e80b30876 0x2dc21b88e501f2) (w 0x1aa2059c0b301f2 0x45c58a40b7822e 0x3e62d78afa81cb 0x1aa208dc48308fd)) (q (w 0x1b12090c6c702b6 0x263c176420b8166 0x1aec427872484ab 0x2b8c03843338e0a) (w 0x1aba038c6e90d56 0x236c35a43c791b6 0xf1e22983c7067e 0x1b4a218c9db0d5d))) (q (q (w 0x1bec4b84477931a 0x89c2c9448b8e42 0x9ae13586a8891b 0x11be23784730cc5) (w 0x1132269c33f0ee9 0x11363c883e91176 0x1dea27fc38f113d 0x2adc27f4537832e)) (q (w 0x16be36686c90cfe 0x15322f2c1a91349 0x13415d800907a2 0x1a0a309c1a5139a) (w 0x134e37586f309a6 0x1f9a331cb13029d 0x11742be46858eba 0x46c23786cd0dae))))) (q (q (q (q (w 0x1132346c6d90d8e 0xfa421d847b06c2 0x46c237868d0cd2 0x218423786cc889b) (w 0x11ea226c11b089a 0x18dc24187910d32 0x28da237c44d0956 0xd844e5885109aa)) (q (w 0x11bc105848308f6 0x113425586370236 0x11be162820a889b 0x1942226c11b089a) (w 0x1df4329866b0b02 0xe3427d864d0cee 0x160431987108b03 0x16e41e084830dc2))) (q (q (w 0x1b8c37486e50dce 0x16ba2c0c45d0dba 0x179430945af8eb6 0x167c0ce85af047e) (w 0x160422e82c9059a 0x1b4c19f89c08b03 0x1dfc369459f8da2 0x1b343638059131e)) (q (w 0x117435e800f0d92 0x46c22684830b02 0xe3439045818166 0x1b941eb86e08b5f) (w 0x16e636e86e30dd2 0x1c5438887dd0ff9 0x872309c7190e26 0x130400b84d11416)))) (q (q (q (w 0x18ce18b81a90826 0x10440ee80cf0011 0x163c26085431432 0x6740d284d1105e) (w 0x18cc09d8145059a 0x20bc4cb40cf927e 0x16ea067c0cf0a82 0x24fc51b8145834a)) (q (w 0x16e406784050812 0x130a067c45d0906 0x6722ddc3170352 0x272c166863394da) (w 0x2cc22e85b9019e 0x46c2c08483089a 0x8a41c685a6819f 0x1b6c37286e10d7a))) (q (q (w 0x169e36e86e30dd2 0xddc1ba833f0b5d 0x16e631287188b5f 0x8244f887eb09a5) (w 0x1f9c15f804700b2 0x150c57481c50c26 0x3c417858f0d92 0x12942d386bd09a2)) (q (w 0x2b5a023c45d0166 0x23ec39246378f5e 0x15340e685511562 0x123c31c8677057e) (w 0x150c0dc858a8cd3 0x102402c86690982 0x10ec3648613080a 0x50409d8047082a)))))) (q (q (q (q (q (w 0xb34164819d09a2 0x46c24184a50b4e 0x160422e80b3089a 0x1ea42694047819e) (w 0x1e34342413b8922 0x272c0368a368283 0x11c22e84830b4e 0x46c0598581019e)) (q (w 0xb143624047889a 0x11c237811a819f 0x134e0b384fe808f 0x85a27fc0470eb1) (w 0x28642c787a70386 0x19dc27381cd033a 0x13ec2c982cd0cd6 0x12ac4e5833f0da6))) (q (q (w 0x139e40b85510da2 0x1544366805912e5 0x105421d84050a92 0x1b243c886d909ce) (w 0x2cc36284830956 0x46c226804709fe 0x239c31d44e788ba 0x1bbc0b08ade8b03)) (q (w 0x169c02c8a588b4f 0x19d433986050efa 0x20522d3c4fb0b26 0x169c2a88549080a) (w 0x1b6436886d30d2e 0x1b2427386bd001e 0x12ac24184ff08ba 0x1b14162844d008e)))) (q (q (q (w 0x1eb2023c11b0166 0x2962226c36706b6 0x225402344e782d2 0x1b4c27386cc89ff) (w 0x27c410744e78d92 0x24fc4178a368b4f 0x11ec48e83e307de 0x20bc48b4613889a)) (q (w 0x19a61f183ef127e 0x9e41b080fb0a5d 0x19a423d836706b6 0x24fc5a4813681f7) (w 0x1cb4202827906ce 0x3c07d8801123a 0x1b143c8811b0c26 0x2cc02384ff0906))) (q (q (w 0x24741f7881681f7 0x259a09bc79108f6 0x5a4114877f1026 0x1b2436386d30d9a) (w 0x14040ca82f287df 0x1f414880e10366 0x67439f88810efe 0x24fc02c82290d2e)) (q (w 0x101436686d90da6 0x73436383ef0d92 0x9e4279800f0d7a 0x4dc1b3835b089a) (w 0x2cc22e86c501f6 0x120c02385b509fe 0x198a023c11b08de 0x1343ae40b380fa))))) (q (q (q (q (w 0x7743ae855a81c3 0x17e410c85e508fa 0x1f433f86bd048e 0x117408084d300de) (w 0x3ee19f86cd0d52 0x1b4c52c8ab50c71 0x1b44363817101f6 0x117436486a90d9a)) (q (w 0x1d64241820b008e 0x11c241826e81f7 0xd2c12389608237 0x141426e87ad077a) (w 0x12402780a4826f 0x13cc0c681c90696 0x67415d800f145e 0xb3c2ad81371146))) (q (q (w 0x137423e83bd0596 0x11c265850507b2 0x1f410f8746826f 0x131c095896700de) (w 0x1b3436786d3071a 0x1b2409b86d70d52 0x3ec08d820b08ba 0x3ee24184ad0906)) (q (w 0x11c07d82d10415 0x3ee023820b058e 0x19fc08dc33f09a5 0x185434441378da2) (w 0x65635987130e2a 0x4ea0eec3e90cd1 0x4ee104816f0d1e 0x67426a8a651085)))) (q (q (q (w 0x2bc09d819482df 0x210c57481c50d92 0x5140c686bd09a2 0x101420485490956) (w 0xda40ce816f105e 0x168416582cf06c2 0x155422e81dd08fa 0x20bc485413b8906)) (q (w 0x4ec21d8b4102df 0x11c07d85550416 0x776202876e8277 0x13cc0ce82bb105e) (w 0x168416582cf06b6 0x9be241855508fa 0xf8c1f4893f02dd 0x1554105813b04de))) (q (q (w 0x82c163804701f6 0x11c10582d1008e 0xcfc3038452808f 0x4ee2b586d681f7) (w 0x6ba0b7c62f08b1 0x253c439420b8032 0x9e64c3819c84df 0xa462e687b508b5)) (q (w 0x20ba1b0c84b023e 0x3fc35543678aae 0x86a07fc6dd0dc6 0xda60d7804d011a) (w 0xf6610b89c90431 0xf8e0a6884b13c9 0x5421f7c7c7041d 0x109c308444d80e6)))))))))) (q (q (q (w 0xa1c15444238846 0x1c7439782ec884f 0x454594816c88df 0x11ee1ac83b482db) (w 0x212223ec51313a5 0x13ca263c8a90402 0xe343d944cb86c6 0x61422284a289bb)) (q (w 0xde61ac837889ff 0x1fd21c0c3810435 0x1fc59d4501811a 0x168630c83728a0b) (w 0x3c2c787ff0895 0x13542988241037e 0x13544fd85348b6b 0x181e141858c8bf3))) (q (q (w 0x80c05745638ac6 0x1274417420383fa 0x127449646138bf2 0x186626a852f0a62) (w 0xd2a334c4830d95 0x8ec3f9435b86b6 0x1a2456d87128ce7 0x1a360fc819c8d0b)) (w 0x1a662c68283105e 0x1ace2c784d512a5 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,216057994502150),(7,15033811097),(9,900812294585450633),(26,4888635183947949998675866315522182),(30,623996741465626865880520867872),(32,12175328513094859710491),(35,133605495595214),(38,96768768655499),(40,129207784136843),(44,105563317608481),(54,1121523315976626345),(56,623978000606476453233373339680),(59,127008761127081),(61,4169256920474808664078),(66,563003285574213664),(71,113261375783055),(72,14362542231),(77,114910240563337),(78,1121528812863299737),(79,5111773884190569820362239156502682),(81,1360178899841269774),(88,1121528813870317752),(89,3948017606373425807386),(90,3579082729848849309755),(91,1277979),(92,72544183261996330292568096),(93,534854176828936409132123234440),(97,85772310077578),(102,9003105611338009231545),(103,12953296954),(104,65289927079803932852248712),(112,73449143430113391803678854),(114,3948017606372419149841),(118,544988887400325145),(119,1135030261869674529),(124,105563586494497),(125,3948017608024908226574),(127,579418204928159529598537957390),(128,481938491744428046),(137,136905372786861),(141,481938492617252881),(144,12886179873),(145,11807033183448947097632),(149,53331682893838),(150,15032918049),(154,8634121186418619629703),(155,1053921484152209487),(156,66498779112442267255906444),(157,2031731),(159,7674638254518985408648),(160,73450877460084016800678022),(162,1121523314097250473),(165,10470252679),(169,265735469504053262),(182,19647221500728798062190606),(183,157786093207578),(185,871585959134056320822714048544),(186,9298276039463032750258),(201,3579082724898228092945),(202,72544183261996334654947407),(209,96218610016391),(236,12483526683),(238,9335174031209475530930),(243,132504104689841),(246,1121528812594897041),(249,1121502421832769696),(251,8633913992245169733770),(255,918831641232777354),(257,936843840987472008),(260,1080969473349263407),(261,126455112851599),(262,1121529912375025817),(272,1085496716571312273),(273,9187564034976889798809),(275,8855491110951476633678),(279,1292666692107509819),(280,11806461178465904492561),(298,1441288230401482784),(299,1884374),(301,72542670448848202592682128),(304,72544183262023823250645024),(309,5755947164728650104846),(311,75264598406561666725937320),(312,12550643836),(313,16242229462),(314,436899747228770336),(315,114859759342597481028821024),(316,75264598474125007253766312),(328,157785422118938),(330,869290946692645017),(331,73450914556265487358607560),(332,4427475311459307946008),(342,136352328261784),(343,11806208971939372072977),(373,226503757856816),(377,1771099123350495248398),(378,123155772473377),(379,136349643104279),(381,85772108308513),(387,12322888959833724805134),(389,13356370509719402930223),(390,30830781564451929039388678),(394,1044962122311327951),(396,4665484109443757495728421985124487),(402,8117504253868195029132),(409,104581381609634146198454364),(410,455612715245090992391564951686),(417,1135035756072149085),(418,1085496716705767594),(420,927843781712404495),(425,9150512885652569923662),(426,932341341542989959),(427,12483518599),(429,121509860958346),(430,129207784546474),(432,369335855334293526),(435,1121529912375287977),(436,69520835479129298840977542),(444,114912589373578),(447,117657878806671),(448,932354536085250214),(451,9150422813660022513722),(452,37783212016547850265157658),(459,12987070839973862440977),(460,66498483964537087903039633),(461,132505379938511),(462,5111711971772808855189187672096916),(463,102266997989527),(464,1062978719843827886),(466,1139547609419653304),(470,132506252378321),(477,1080987069898670224),(478,1008923428546789520),(479,1080987070167130256),(483,104580717400719213216890962),(485,91282459710525253729247246),(491,69820078277728850502451279),(492,1049465168827113642),(493,11677589519),(494,176482085502990),(497,1288131758478589974),(498,133605831123122),(501,76171514199765411257778348),(502,455616342022563348727372857480),(503,1771099123350495215630),(504,116560246309013),(509,35737282199569),(512,1288077326948761614),(524,1121529913448792245),(525,1121502421430018193),(527,136353804386393),(528,292760366205870094),(529,1837521980254421017),(530,73450914529229594131062918),(531,1103487474238554264),(533,123709622509772),(536,10552465437452243566606),(538,15101272217),(540,1008892084880678937),(546,123709622419609),(550,1288072926284922897),(554,29319845695903474919931930),(559,74962367014719950362878150),(567,292766415130460174),(571,131957099831405),(573,8855446076609906958536),(574,139104395853997),(575,138553499295900),(576,34156139337730741036646417),(581,4868357707967505615151549422739470),(582,940906974040069923420387377230),(586,1121515067424448672),(595,4206317070399232901192),(598,123158188490785),(611,1121528813870252205),(613,1058460825156141226),(617,436899746692022289),(622,34155733468823776454246414),(626,13356005721448725102634),(627,12987588814961220747329),(628,864776896872423488),(634,837722863179587616),(638,9187451432341821718685),(639,8302025739450220486801),(640,7600846783420545712262),(641,1008923976758689824),(642,842269349196734603),(647,9335174030110903369933),(652,9335151511563212128460),(657,1134986277444886544),(667,9298244509318174343337),(670,114860719424487788795879453),(675,1121529913650340019),(681,36272091640008663774887976),(685,1139544310817661106),(689,139104932790453),(694,1008903085165428889),(699,1819520227806593110),(701,1288131758478589966),(702,4612231007314788229152),(703,1121530463808970936),(704,13023964329771623342172),(718,139104932995265),(719,72544182690001794220949518),(720,1661872248267030542),(722,1558304301452484637),(723,11142761241211866308650),(724,132506721984685),(725,623994323983012609882535231547),(726,222652312666118),(727,100954161428872561093558286),(728,224853617901608),(729,3481969),(730,616566986052623285076952228009),(731,3547451),(732,9298240005718076661856),(733,1040455773166362759),(734,3481873),(735,9298122867041077305433),(736,128105185681579),(738,1884275),(739,3547421),(740,3186987),(741,3383583),(744,8966176093294126833865),(745,3547423),(746,109962371203209),(747,1139547611231699122),(748,725165861937872960),(749,218258695880776),(750,1139547611231617208),(752,8855274904080005603375),(753,1445681871819456526),(754,1040428282691068039),(755,3481903),(757,3547439),(759,72846340956976084891861126),(760,869295894494945425),(761,14020647011082119643193),(762,3416379),(764,1121530463808782505),(765,436897547668373521),(768,86447494189286429072678944),(770,3547457),(771,136905573990581),(772,12953387165),(773,11585483122077887742002),(774,50583038287914),(775,190767415115790),(776,224306009833544),(777,1121530463808921769),(778,508965587066789905),(780,1121528814205935785),(781,132504104632497),(782,3481935),(783,3514703),(785,1288082823701569558),(786,8855491120847081283680),(787,9664323599),(788,871584749913088801011032358944),(790,2842945),(791,2842911),(793,9187519004478174257324),(795,1860115302789545998),(799,34156139369260889183739936),(800,2951834876848168452110),(802,1121523315976634537),(803,2974017),(804,1288072928097067040),(805,3948044635120364806186),(808,111225787599529900205940815),(810,2398342468351354470426),(811,138553498763357),(812,2914918868503589240846),(813,1040455772025503878),(815,136904834941030),(816,1121529913046376658),(817,3948017606372419125262),(818,13825605647),(819,9150666051479267770439),(820,1843286),(822,3416445),(823,1558314197728223261),(824,869290946088640665),(825,1085495065290580110),(827,3383659),(830,9298280542513239957673),(834,579423643544551059117966745632),(835,123155504037921),(838,12080996520),(839,1080977169931051089),(844,136905573990571),(849,5132066197314019215469570044534936),(856,138550948364315),(857,9187564043775399035049),(864,8264925050529462878257),(865,1080943079768596527),(879,136353804664890),(897,106114617417881),(899,1139547610560651457),(900,136354878455872),(901,16309305525),(902,16644882646),(903,102264245280784),(904,13356005721448725102671),(907,12802549347244810297376),(909,73450213503411346694291590),(910,157234122457102),(920,1121530462734844057),(921,157784281055264),(922,2398328957551801188366),(923,1094503917638443206),(924,3383599),(925,1585320401054597185),(926,9187564022332774514857),(928,2892091),(929,9150666051479267770566),(930,119311240405195),(932,116562259992721),(933,1058448728514674830),(934,37783101309046414865981457),(935,11806425149669892284448),(936,1734183115005916004366),(937,1288082824104468494),(938,2031703),(939,2031830),(940,2031846),(941,123158188392481),(942,1094477525801844870),(943,1085497268139057325),(944,1062978716488294539),(945,1085496714558021771),(946,166578159304718),(947,34155733468823776722804768),(948,9298240005709217882159),(949,1139543212648366288),(950,1121523864993988761),(952,7933050312382290796692),(953,86319984803898),(955,3121505),(956,34156102444242595698040864),(958,3514721),(960,4612122911576070422560),(961,24181431311148993462222862),(962,16980123816),(963,9298244509318174482601),(965,3121473),(966,102814874558598),(967,3383643),(969,1094504467595583658),(970,2580767),(971,3121499),(972,76169447916704787734986908),(973,1085497268139008167),(974,139103322218696),(975,435805674616520401644369838214),(976,7121253956603356496011),(977,106114953126063),(978,1121530462063755417),(979,9187573042176412975271),(980,194068164771872),(981,208924121661532),(982,1062978718233223343),(983,3383631),(984,2892111),(986,3416411),(987,1094503917571162290),(988,9298280537558256320614),(989,1139547611231748312),(990,2744607),(991,2951834874649145196561),(992,1085494517078286505),(993,128105185681580),(994,123155772080155),(996,9150670557827942449320),(998,15772237997),(999,1135039063399211180),(1000,157787099717679),(1001,3023211),(1002,9298244509318241452204),(1003,76171219020309195453202601),(1004,126456253759655),(1005,4612208486566060294176),(1007,128103306305670),(1008,98967926169768),(1010,2398342472749937852442),(1012,594281947880267333963476230187),(1013,463043377573595008880301309966),(1014,129207784038539),(1015,3481963),(1016,139104060407989),(1018,11745468558),(1019,96218677321870),(1020,788222854663643278),(1021,123158188458017),(1023,136903225057464),(1025,8855301946026721869968),(1026,864793395117564060),(1027,136904298930380),(1028,75264598474127207283941550),(1030,9298280542513307254996),(1031,138554573168781),(1032,292764765258956817),(1035,9187577558973267247304),(1037,106115020226720),(1038,138555110105300),(1039,123709286916241),(1040,106115221528736),(1041,4888595568657767060404891605606545),(1042,977398780709625990),(1043,3579082729848245190688),(1045,792729753094414482),(1046,1121530462063894697),(1047,136905573990569),(1048,11678121999),(1049,1135043461982658740),(1050,53332219764758),(1051,1288077324331466777),(1052,3948017606374231113750),(1053,127007620407462),(1054,139104597278893),(1055,15906275496),(1057,1139547611231748280),(1060,1121528813870252208),(1061,157234122457110),(1062,12986944727638752886807),(1063,1558304301116940317),(1065,8523206506205483950226),(1066,8892375597952793968813),(1067,3579064711049474424846),(1068,616566985867709923647262564384),(1069,1099011915513651410),(1070,85772108693537),(1071,515043509127709532471063355532),(1074,12322861933837510909966),(1075,34156102444242595698229280),(1076,13577312604388730871887),(1077,623993417178057513059625566343),(1078,842270998598623371),(1080,8670987639222433071242),(1081,1099011914909532372),(1082,37782916796576828725067801),(1083,76473598089726430331855014),(1084,3579064712150798041117),(1085,6862999541770848927915),(1086,8560262142083443261511),(1087,194068164837408),(1091,15637995687),(1092,75264524642109967228846280),(1093,1121530463943221474),(1094,1121530463808970968),(1095,1139547611231781084),(1096,129758143275051),(1097,9187577558973266985127),(1099,4462655053787590042416666524139660),(1100,190221686227003),(1101,9298276039463033012434),(1102,1761376),(1104,1062978719843991756),(1106,98417969029258),(1107,563013180910428189),(1108,1121528814205984976),(1109,1288072926284955665),(1110,76171477315273469722001586),(1111,1135039063265132714),(1112,226503757791264),(1113,15385679030048141312026),(1115,235849203843086),(1116,157236001480729),(1118,864788446912512144),(1119,9187573055923462873301),(1120,1085495618804547756),(1121,229256563949660),(1122,157788308144220),(1123,128655343083563),(1124,100949475365900790123339790),(1125,7464753749122787689680940827271182),(1126,76171292834334579537576138),(1127,106114751635601),(1128,8892123369431062618246),(1129,1657421977235554384),(1130,13577366650333239771216),(1131,12416549032),(1132,76473745650166570851860680),(1133,190223900885021),(1134,1062978719844114638),(1135,12081045672),(1140,14020088509751939129436),(1141,1085494518957662409),(1142,1121523315976626377),(1144,9150593952648576835612),(1145,76171477315286115515269330),(1146,1094504467595583690),(1147,1139544311555875029),(1148,1139544311555596466),(1149,4612208489316651565088),(1150,134702188298408),(1151,1094498968359354514),(1152,127008761258150),(1153,8966180598543021744334),(1154,1761358),(1155,118207768879242),(1156,1044962122310992040),(1157,139100771745960),(1158,1292591922296774670),(1159,16980074664),(1160,172634801659930),(1161,1139544862318362829),(1162,136905573728345),(1165,1058442681200779406),(1166,136903762043084),(1167,1121523315976560841),(1168,136903761952921),(1169,1121502421899804825),(1171,1139541013624946888),(1172,1121523865061171353),(1175,9335174030111171870889),(1176,8633913992795529773222),(1177,9335137998015416770772),(1178,139100301885597),(1180,34156102444237646553415709),(1181,9298244509318174679241),(1183,1121529911972421813),(1184,128104850071694),(1185,1058462474557808840),(1186,16443080872),(1187,481928594797748256),(1188,869293696008650897),(1190,571996006002594921109507063960),(1192,1121529913046393045),(1194,1085497268072095913),(1195,1094477525197996179),(1196,1099011913835520147),(1197,34155991763778153507848224),(1198,76171514199766513923932334),(1199,9150666051479267909830),(1200,1058442681200550027),(1201,1121523315305160857),(1202,8966086009753687195827),(1203,34155991763780352463994912),(1205,1139547609419415733),(1206,1139544861915709645),(1207,2974031),(1209,563013731606003744),(1210,1121523315305357481),(1211,76473745654662473696542925),(1212,12322934006826255638598),(1213,55616380669045303061651592),(1214,106114953126033),(1215,1558296054108479517),(1216,74962367014719950362837190),(1217,134155586912370),(1218,12550152285),(1220,102816485367922),(1221,134154512908402),(1223,136349642924089),(1224,1058448728716075162),(1225,1094503917571096746),(1226,1094498968694833299),(1227,12550733981),(1228,1121528811319795872),(1229,123709890822301),(1230,1008919579114192929),(1232,104580717400739001540280346),(1233,133605831155925),(1235,7084391982655930638369),(1236,1085463728873414795),(1237,1094503917571219669),(1238,8892141387679607881870),(1239,119311374639250),(1240,8486344543253510054022),(1241,124259378307186),(1242,1040430481714544807),(1243,99517816004722),(1244,1044962122311000233),(1245,114912791191690),(1246,3579082729849386254368),(1247,1058470171071824010),(1248,34155733468823776722681870),(1249,62871558931738411075223692),(1250,10201341985),(1251,70427603630808318149271692),(1253,1121529913046163637),(1254,1040428282691272873),(1255,4543794599349140874029354768793736),(1256,175933739245600),(1259,544755278406032920444406988938),(1260,133605830647955),(1261,157232310493198),(1263,1135012671227568284),(1264,8523413693780588871814),(1265,1040450824424702118),(1267,1878134643665674299),(1268,127008760782983),(1269,34155954789209267729858577),(1270,8855301948225745158288),(1271,1121528814205796553),(1272,113259361722383),(1273,105560699969583),(1274,13577312602188029632529),(1275,534854176644378894203255701640),(1276,12987070831177165439005),(1278,1085496717980573866),(1279,131945757810735),(1280,129207784284330),(1281,12322934001327489499150),(1282,6899915548466227757198),(1283,3579082725450802528282),(1284,106115422912680),(1286,102816283992218),(1287,1116998273120755879),(1288,73450914551752541345202310),(1289,1094503917571063974),(1290,8486466149785069477952),(1291,1094503917638443174),(1292,101716571013289),(1293,121510397894802),(1294,1139539913509134509),(1295,1139539913509036205),(1296,1884247),(1297,1121502421899878560),(1298,5111761502069355881076333819035788),(1299,1085495068646342832),(1300,1008908581582118970),(1301,10469777501),(1302,96768432914478),(1304,1504261104783188038),(1305,1504261104783187982),(1306,833262699832221838),(1307,102816418168989),(1308,16912228445),(1309,101716906614955),(1310,435806883542358030672054009992),(1311,8670987641421523443850),(1312,869293695874416782),(1313,124258908258418),(1314,15033409629),(1315,102816350888050),(1316,623994626140594960057253593254),(1317,123709286932626),(1318,6899893028269067485329),(1319,788210208870621318),(1320,96768768532615),(1321,130304208887976),(1322,1085496717980590253),(1323,130303873360038),(1324,12987016787981905813536),(1325,1049465170840576134),(1326,1053944579802652841),(1327,238048629882912),(1329,1121528814205984944),(1331,1558304301116940314),(1332,132505379938449),(1333,1094503917571219657),(1334,1121523315976298665),(1335,7896161342680993431751),(1336,8560329705971848167591),(1337,102266662445191),(1338,1099011914909302964),(1339,72846451650961772264423600),(1340,1121524415823773900),(1341,111612913737874),(1342,1080981022584717456),(1343,1135035757279961163),(1344,134702188167317),(1345,65289927187896921448718471),(1346,9298280541963685331113),(1347,8634098642579275219111),(1348,13577884615420161097793),(1349,113257281757265),(1351,534854175943384603354314457224),(1352,1062978720179241074),(1353,65288783476248604570755208),(1354,13824811023),(1355,1058473471284658290),(1356,1008925627905581208),(1357,106114214731921),(1358,9187573052624927580329),(1359,104581381609634144050708506),(1360,76171182126814995082076186),(1361,8744810635517526139046),(1362,1589839395522699356),(1363,9150666051479267508390),(1364,8707921672960638042284),(1365,8265069165717538734161),(1366,9298240006267967209642),(1367,227053110902810),(1368,1630361895557521450),(1369,85771571175457),(1371,15704121419),(1372,1116978477884440669),(1373,7453326875124634099821),(1374,1843278),(1375,1841985993033531402),(1376,37783101309056310873284640),(1377,96218878623883),(1378,8670987630975357599883),(1379,9298240006267967250602),(1380,1013416031379914905),(1381,1013416030842986649),(1382,72846414644858892733243558),(1383,139101174399144),(1384,70727916097346673060347918),(1385,1008919573410086987),(1386,14362542103),(1387,1504330932227276814),(1388,15033958433),(1391,1441214007527989280),(1392,190221686292539),(1395,1053965470992777249),(1397,102266662445195),(1398,1008911879848591393),(1399,136901614207129),(1401,128105521250476),(1403,73449143430113391803678865),(1404,98967926202513),(1406,1008923976020402319),(1408,1094498968627724434),(1410,9187573055923462873297),(1411,579425760714622238660811366566),(1413,3948017606374231195677),(1414,1121529912375124149),(1415,101716906573961),(1416,534854781291756142804694270086),(1420,8302025743848803926161),(1422,1121530462734917785),(1423,15385679030048141353019),(1426,1414189110826254383),(1427,76169411027718040785748122),(1428,176473763954702),(1429,1121524412400894064),(1430,1585335794821431328),(1431,208915598835809),(1432,75264635291046463315312792),(1433,1094503917571121322),(1434,1121528812259319953),(1435,1982551),(1436,788225053955334286),(1437,842269349196734606),(1439,10551929466763308433433),(1440,1139547609419391129),(1441,9335174031210079502548),(1442,9335174031209408135340),(1445,1695830),(1447,1085481872895901865)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2088312,get4 s2088312 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2088312 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1b1a0f8c1f1056d 0x8b42d846bf931e 0xdcc3de88aa845b 0x191449784ae8b63) (w 0x1c72373c4d50f76 0xada148c11f0522 0xd6445042b78f2a 0x266c25146ed89de)) (q (w 0x17c057802f0206 0x6260c482f88207 0x240c236859b10e5 0x1bee2548483090a) (w 0x2b143fa870b1369 0x12a44c989bf009e 0x22ca396c1df090a 0x75c59c472f88d2))) (q (q (w 0x1d1e0b088368e7f 0x1c1411386750b29 0x125c4b68806844f 0xffc0a6476f8b1a) (w 0xa2c13e854c87ff 0x1dee0eb8a008eeb 0x1dfe24481871041 0x1e2629684b7042d)) (q (w 0x11143c8c2831525 0x11cc1cc479580c2 0x11ce26685348733 0x10623d9ca2901fd) (w 0x6c18d4419853a 0x1f1e03e814e8f7b 0x109e2c484270b1d 0x8a43a7807d0bc5)))) (q (q (q (w 0x86410582168bc7 0x1d3e1c684928417 0xd523e5c46508b1 0x2a2436347dd8352) (w 0x84c3f485e08fc7 0x1cc2d845e18422 0x1f2e08c87ca8b63 0x26fa39acad50e69)) (q (w 0x47c37247e78952 0x14962d085248fd3 0x77c10c81b70e95 0x42c04c81088b43) (w 0xde602783788133 0x1c123f9c485001d 0x22aa3fec7191406 0x169a399c2330e66))) (q (q (w 0x1f3c37645a78412 0xbbc3c58b2e9003 0x132e1ac84ca8f17 0x202e39482290df1) (w 0x1e2a1d2c43d0749 0x1c1437e86eb0452 0x2aac38a48138e02 0xcbc23d48158d1e)) (q (w 0x1bc41fd868a88f7 0x1a2e0f188ae87f7 0x16e001805b0f3d 0x11a278c1df09e1) (w 0x14cc34746f1890e 0xe343944819870a 0x165c410c4910e0a 0x210619f86409053))))) (q (q (q (q (w 0x1bca422c4630235 0x1484405822909f6 0x1f424548478a4e 0x122e38087290d6e) (w 0x172c08b83ff11b5 0x21462fe83ff8f1e 0x16640fa83df0aa5 0x4cc098859704ee)) (q (w 0x45c1ff85c30cd6 0x6d4234856f0ae6 0x214436382ed05de 0x47c3e8814e8267) (w 0x13ec30b804083eb 0x16642ed845308ae 0xe4c1ca841707f2 0x19d4248848f14b2))) (q (q (w 0x10623186350c86 0xdd213bcb05098d 0x2cec33f43938722 0x1bc03e80730d7a) (w 0xf7e16686a8872b 0x272c31943ff8266 0x187c2008376882f 0x1c44327864d0ba6)) (q (w 0x1b2439686d1067e 0xfdc12b8b37090a 0x544552884c8803 0x1b3423180410ba6) (w 0x9044cb41518802 0x544369865f0faa 0x105c25284a90da2 0x1b5c2c88575166e)))) (q (q (q (w 0x5461fb82570ade 0x15fc147829f0e69 0x2b5420144018ab2 0x138c2c9844f088e) (w 0x1b341d388a909f2 0x24ec1828b2d0606 0x13042a88557082a 0x6fc0db857f0162)) (q (w 0x193c33a8401033a 0x87c52f862b0c86 0x1b5c2c884c90faa 0x12a436884a50ade) (w 0x10061fb8257166e 0x1c44201cabd0d99 0x8a452f864f0082 0x12a436884010da6))) (q (q (w 0xfdc12b8b37094a 0x113e21a89628803 0x1b342278ad500f5 0x1b5c1148a5f0082) (w 0x1ee1fb82570ade 0x19145358809052d 0x134403d86d312ba 0x1af420089cb033a)) (q (w 0x1b5c59b859102a2 0x1ee1fb82570ade 0x20c403e8b350d91 0x90452441518d7a) (w 0x5462688151034a 0x1394200ca5f0c9d 0x874368821f039a 0x6942d084a50436)))))) (q (q (q (q (q (w 0x1b4c0378b37082e 0x1b5c1fb825702a2 0x100a20bc5910ade 0x1b4c1148a5f0082) (w 0x54420b86bd00fa 0x95c2b786d70b22 0x1aa403d899707ee 0x1b14363813307fe)) (q (w 0x1ee4ab86d48083 0x54617c81b704b5 0x5be08f816f0e39 0x14cc03783850255) (w 0x1cbc2e6425b8d5e 0xbb435686f9029e 0x8fc3f043ff9652 0x1ab40ac86828807))) (q (q (w 0x15542a444179566 0x154e0ed89fc889f 0x2c2a1ccc17f0731 0x814278446988d2) (w 0x16e0cb805a89e3 0x64a2e1c2a30e79 0x56c0b6416782ce 0x64e17f882282db)) (q (w 0x1e522dac6190b69 0x65c2e145db82ee 0x64e1d881928b87 0xf5a081c1770205) (w 0x134425543b188c6 0x185e0c7810e87af 0xad230cc4d1121d 0x394391462b8bea)))) (q (q (q (w 0x1cac35c86911572 0x1f448d86bc81cb 0x12c02d463380de 0x2cb43a08b248c9b) (w 0x1be437786f30db6 0x1bbe534808c8d23 0x124c24884630b7d 0x279c54f45bf87ee)) (q (w 0x1c742e686cd0f6a 0x1a7a397c11f0cae 0x3fa21cc2fb0872 0x195c34fc4390e5e) (w 0x1e3c42786d08e6b 0x4c239ec48f0c72 0x10e439e40f581ea 0x12aa098c6a90906))) (q (q (w 0x16b42a485770962 0x2c06f83410782 0x45c41a845908ae 0x1bfc34e86af0862) (w 0x121c29c83f70262 0x1e3c32185d30af2 0x120c21c848f0c72 0x4c63f685a08017)) (q (w 0x864100827d0339 0x6940f087ed0f26 0x152c2dd84c30012 0x216c25483d1081a) (w 0x4c60988a3e8683 0x29540ce84cd1371 0x1f9c575817487ef 0x6740eb84f1143e))))) (q (q (q (q (w 0x13ac50c44318952 0x26ec27944598a62 0x75c3b1823b0a66 0xb5c35a45778a12) (w 0xc0a2bccae702ba 0x134288875d0ab6 0x14dc18883171546 0x9043e081a50a62)) (q (w 0x183c22b45ad899a 0xbbc4f385fe8c1f 0xb34102825a8e7b 0x96e11d81d30432) (w 0x28fa117c22f0ea5 0x147445047418d16 0x14cc2e0852e8ea7 0x1d8e1ae85070dda))) (q (q (w 0x17242f682550469 0x23fc0aa82b103a2 0x124003803b014a 0x7bc4c987e706f2) (w 0x17ac1098211039a 0x1f41ba86210c0a 0xe141db8095120a 0x6ec0db830508e6)) (q (w 0x133450b8737033e 0x3c35e819d0366 0xbfc28f83f70a12 0x13841e6848312a2) (w 0xee18084871142 0xd2c003868b04d1 0x23dc1f2803b119a 0x25443ac8301090e)))) (q (q (q (w 0x25652286d88077 0xaaa052c9510eb1 0x7dc0468099038e 0x15f436c41b3897e) (w 0x195c01ec03d0d8e 0x42401b815502ee 0x6cc0d28a0f0216 0x16ec47f8007018a)) (q (w 0x268c17f8487001e 0x120c4a883e504be 0xec1e6854907e6 0x1b4a0d9c0a511ee) (w 0x1ebc36486d112f2 0x1b620e8c6290c72 0x1afc04a86c70fb6 0x15242a8848312a2))) (q (q (w 0x6cc02c88f7079a 0x7be3588a9e8367 0x74429a88871481 0xc1434383bd011a) (w 0x7e40f542358f46 0x121c34f42558432 0x297417c43b78906 0xedc16b817d033a)) (q (w 0x1e8c11a825500de 0x1a1a0bec483090e 0x1dc0e882fb0be2 0x1f41a942358f0e) (w 0x10e436c873511f6 0x1af411a819d05ae 0x2544243809502fa 0xec2a485510906))))))) (q (q (q (q (q (q (w 0x1c00288f7014a 0x23fc0628413060a 0x268c1e683e50366 0x1c7446286d882fb) (w 0x16bc305425581fe 0x19d433585b70f5e 0x14cc12a80ef0b2e 0x1fd4102809b00de)) (q (w 0x60e0cb8183020e 0x14c436480b90d89 0x290410c84b914a6 0xc140c182f5011a) (w 0x195c0cb800f0f46 0x7ac4e6418385ae 0x3c3d18183033a 0x1c062841302fa))) (q (q (w 0x121c0d988ff000a 0x97c47b89a30906 0x15241f9855107ca 0x1b34052803b079a) (w 0x28dc354417d8906 0x1b4c3c785ad0cde 0x1b2459783b10cd6 0x154436c86d1090e)) (q (w 0x29401d83cd0a92 0x60e44e88f702fa 0x6ce02c82c505f5 0x1a9c352857d0d35) (w 0x3b607686c684ab 0x3b439587db0ded 0x8d21a9c6bf04aa 0xb0c0ce87870cce)))) (q (q (q (w 0x3c0d9809506a6 0x2940be889d0306 0x25442a485510076 0x121c17f83cd11ee) (w 0x3b412a403b8906 0xb0c12d89a901ca 0x1e3c1e38332812b 0x195c04a86290c72)) (q (w 0x214c1a0819d146e 0x1034261865b034a 0x226c2b4875d0782 0x99c01d8483090e) (w 0x70c07040958366 0x242c052c1a51372 0x13343cd84be81c3 0x3961678511033a))) (q (q (w 0xc44181842503a2 0x121c070865b060a 0x38604a81b30076 0x674181813113c1) (w 0xec2438a1d084a 0xc444af841281db 0x1bc428c83030a8a 0x1b443bc86d282fb)) (q (w 0x60e36b84290d92 0x1b2436888670da5 0xb4435c42358852 0xc1434b823508ca) (w 0x121c0be82fd0e86 0xc0a11ac26701d6 0x3b411a88eb01ca 0x38404a81b30076))))) (q (q (q (q (w 0x15242c18412812b 0x10142a2858c81c3 0x12f416182a901c2 0x99c075806d033a) (w 0x204c4f9896681cb 0xbec35e848b0cae 0x132425c8ac30586 0x109a076c551098a)) (q (w 0x152422780ed0586 0x10940728409081a 0x6743ae8303146e 0x121c04a806d11da) (w 0x273a04ac03b0906 0x2a0428280e5806e 0x24a43ae8411146e 0x23b4241800f097a))) (q (q (w 0x3b6036819d0876 0x141454080370c2d 0x67400782c3146e 0x152407685850012) (w 0x1b421d88ed04ce 0x392076c483012a 0xb0c51b850507e2 0x674076840f0eba)) (q (w 0xec03688ed0876 0x3962418095001e 0x283c3b882cf1135 0x141416183f1031e) (w 0x3c01d8a371586 0x2543ae819d0906 0x25400780a501ca 0x70c4e640958906)))) (q (q (q (w 0x25436640a59372 0x17c05440958906 0x169433f86a901cb 0x2b5c3688385071e) (w 0x84c10f81cd0fce 0x1ed42f3861d0422 0x3b636485cd0b9e 0xe5407689db07bd)) (q (w 0x67c24381630d92 0x276c34a40ed8986 0x19e211ac2cd05f6 0x219434a838501ca) (w 0x1a8419f85a506e6 0x84c10f81cd0fce 0x1ed42f3861d0422 0x1f411a85cd0b9e))) (q (q (w 0x27a400180ed0d3a 0x69c0ce86cd002a 0x1af418b84c3033e 0x120c04a85bb001e) (w 0x2cec35e4095890e 0x211c248806f0a46 0xe343fe816913ea 0x2cbc26287b90df2)) (q (w 0x1e3c30e86390cd6 0x44419f845b0c62 0x1c5c22b40e5941a 0x3941a18ae70e42) (w 0x1232072ca0d0222 0x1c1423184570f2e 0x5a41ca814e81db 0x194c2e9878f1342)))))) (q (q (q (q (q (w 0xb0c07680e50cba 0x154425885d70992 0x12f450681110a96 0x120c2a783c1081a) (w 0x76c3f340e5890e 0xb3432b41a780a2 0x1c6438a87130712 0x13240d380e50dfa)) (q (w 0x283408882cf0ad2 0x12f426181bd033a 0x153c2a5840d0aa2 0xec2418487012a) (w 0x8041dd836c812b 0x754022882b0472 0xd5c53d812f0cb6 0x1a0c3c0869281cb))) (q (q (w 0x8062d880ec834f 0x1cc1a184fb0a49 0x84e26986b10fd2 0x1ac410987810dd5) (w 0x1d6c34781a70402 0x1e8410c821f0472 0x1b72100c33b009e 0xeec1924213823e)) (q (w 0x196c100805700fe 0x6f40ce800300ba 0x178202bc4c3097a 0x1ee202ec6870eca) (w 0x118c30e833f0ffa 0x53c30785cf0686 0x5540a482fa8403 0x1f402e80630402)))) (q (q (q (w 0x175c26484b101da 0x118c07d86e280bb 0x1fa403e838d023e 0x175c264805d0d62) (w 0x214c02b80088403 0x175c2a883c10b76 0x23b4181854b01ca 0x6f40ce84c90076)) (q (w 0xf4420684c3097a 0x120c37880950a9e 0x8041094057890e 0x3c35e80d900ba) (w 0x67c2a883c100ae 0x23b4181854b01ca 0x6f40ce84c90076 0xf4420684c3097a))) (q (q (w 0x120c37880950a9e 0x7e45994057890e 0x23b4181805700bb 0x12f40de819d0076) (w 0x15e2a7840d0986 0x1484388838b094d 0x119c31885b30fde 0x1c4c569838908b6)) (q (w 0x1c5408f805d0c4a 0x15c37e86e10e32 0x175c264830306a2 0x120c243853911da) (w 0xf0404a84b10076 0x674262854b0aa2 0x103426184bd037a 0xe1422a40578a9e))))) (q (q (q (q (w 0x11940ae811708fa 0x86202ec2df0d52 0x1af42d9885311a6 0x114c037807d0c62) (w 0x1aa2072c33f01f6 0x80623280fb85be 0x174369838d01ca 0x1b3436886c9067e)) (q (w 0x67426283c1090e 0x103425e84c3037a 0x14341d0405d8906 0x15c0ba805d0862) (w 0x12f426181bd033a 0x121c2a783d1081a 0x1cf436e4057812a 0x2544b2405d8dfa))) (q (q (w 0x12e42c740e580ae 0x38425e42138812 0x55417c8058846b 0x1af436686970306) (w 0x1c72052c1eb014a 0x27020c1c11f056e 0x7ae36e86e5070e 0x95615988b70bed)) (q (w 0x55412a81eb0dc1 0x734037808d015e 0x1e4c4a0833b06be 0x70c55486ed11ea) (w 0x29443b84cd0392 0x13340e181c90216 0x12fc2aa825f033a 0x27c456887b283d7)))) (q (q (q (w 0x29a425682170d7a 0x11f416c81f903fa 0x65c16f8aa70ec6 0xc0c2aa825f03d6) (w 0xb6415541eb9202 0x10240f581c7033a 0x120c24384bf0986 0x2fc00380050076)) (q (w 0x15c04a88ff018a 0x7ae07285490aaa 0x95603b8acf141d 0x6ac23e86ef0fe9) (w 0x13343cd425b833a 0x23ac181851104b6 0x7943f380a484b7 0x1dc0db81a5001e))) (q (q (w 0x263c2374077832e 0x23436387b30132 0xb643fa84ad00de 0xb7c3a1840904aa) (w 0x6ac50f817d05fa 0x7ac12d8077033a 0xec24184870aaa 0x2fc00380050a92)) (q (w 0x25407288ff018a 0x195c1db407780ae 0x120c3fa82d700de 0x1aac08b8388814b) (w 0x1b7437486e30dca 0x6ac05282a882fb 0x47c3f285aa814b 0x7ae32b84ad02fa)))))))) (q (q (q (q (q (q (q (w 0x7ac1ce81770a01 0x120c24380a51252 0x29614781ab0de2 0x1d7a0f5c1d70fcd) (w 0x84c0f580a50a2a 0x102424381ab0972 0x84e0fc8216814b 0x121c0fb808d0472)) (q (w 0x195c3b4817c84ab 0x1b4a12dc483090e 0xdd43d78653108e 0x4fc1c2881300fa) (w 0xb5c0c8815503fa 0xe412d80650292 0x95400786bd0126 0xe63788483090e))) (q (q (w 0x132401c81f90fcd 0xc1405284bf098a 0x23b40ce8303046a 0x31403b889b00da) (w 0x1400389d9017e 0x3942a4855111fe 0x121c04a805704be 0x81445040398076)) (q (w 0x15e0cb84db05fa 0x1c62032c26b0d75 0x18e436488b314b2 0x45c0a785cd0b96) (w 0x8c03786d300ca 0x103c1e8840d0012 0xb9434582bb0a9e 0x1e9c00786570872)))) (q (q (q (w 0x6740e48aad0b06 0xe4445858500ae 0x162032c4870906 0x2bb2036c1551446) (w 0x1b60aa806d1446 0x18f43d785b31195 0x1b2403bca590c72 0x120c366806d0da6)) (q (w 0x203c4504095890e 0x1bc4f880a900c2 0x8ac3c186c8814b 0x202a072c68f0a46) (w 0x39420d878308c6 0x11440a740e5871a 0x13e4434865d0ba6 0x39409fc33b09de))) (q (q (w 0x2943698095120a 0x70c032806d0d9a 0x20040ce81cd0392 0x3c35e8057155a) (w 0x13142418039090e 0x190423186b080af 0x1b4c366838d027e 0x1b3403b86d280cb)) (q (w 0x196241890500ca 0x2560ce81d70415 0x100c56340a580da 0x120c0328687014a) (w 0x2b1a032c4870e82 0x265406d40e58b82 0x47c399413f9502 0x1c542ec86e10d12))))) (q (q (q (q (w 0x8d60bb81550dfa 0x1ba437c823313d5 0x1dc29184630e3e 0x1b9411786f480ef) (w 0x1dc36442558e52 0x5dc0bc823504aa 0x42c0868155027e 0xe401d8065120e)) (q (w 0x121c3a0888b0906 0x7244a0804d00de 0x15c0728095037a 0xe426285830b0a) (w 0xd7c27740579116 0x2a4332407786d6 0x8fc33240a980de 0x67440080770152))) (q (q (w 0x163c48e835d03ae 0x28ec5634077890e 0x2a451a80948153 0x75c0e0819c81cb) (w 0x10dc2ea835d0436 0x163c3b68077123a 0xb8a03bc06f01ca 0x1d0456387a303ae)) (q (w 0x12cc36740e5890e 0x241436686d309ba 0x1db420a8065014a 0xb8a032c4830b1e) (w 0x2540cb80650546 0x121c3a0807701ca 0x178c36940658072 0xa8c03689050d8e)))) (q (q (q (w 0x734241828f0152 0x21ea03bc197155a 0x163c202854f0576 0x3c0cb8aad00ee) (w 0x19603286bd0906 0x241450187b114b1 0x6743468a0080ef 0x26fa02bc05700ca)) (q (w 0x29d43458741114a 0x121c02b81750ad2 0x208438c40578076 0x172c33686390b26) (w 0x1dec17140658b9a 0x121c3a08a74814b 0x29d2054c0570aa2 0x2ab445280e58d16))) (q (q (w 0x15c2a880a90a96 0x15c2a880e48153 0x15c34689be80af 0x15e24380a9032e) (w 0x8c20788a50a9d 0x163c0c987d9011e 0xc0c48e802b0626 0x135401d89bf0072)) (q (w 0x1d8c4508509033a 0x153a054c48700ae 0x28a072c3d104ce 0x27c432180230bd6) (w 0x64c0d98173011e 0xc4c202840f0d9a 0x2a4181889b0056 0x7940e680e50012)))))) (q (q (q (q (q (w 0x14240ce803b137e 0x3c24387631142 0x8e02b86bd0906 0x29d42b485c305c5) (w 0x1d8c4508509033a 0x78c01d848700ae 0x18e40b9402b8046 0xdcc32087af0f8a)) (q (w 0xab41348905058a 0x1a1c24389f102ea 0x47c32040a38906 0xafc482839d00e2) (w 0x28c2e185470322 0xe1429583310396 0x64c4f88687006a 0x1bc41e08405081a))) (q (q (w 0x1c06c80510d7a 0xc0c26b8483001e 0x2284284819d0076 0xcec02b84870ec6) (w 0xe40d8802b09ee 0x17ba015c0230006 0x24742c78413037e 0x135c075802b1136)) (q (w 0x8c00180070606 0xe401d8483001e 0x1d8c4508509033a 0x292011c48700ae) (w 0xec53a85690b86 0x14240ce80230262 0x121c02b87631142 0x267456087008047)))) (q (q (q (w 0x1f437e86ff0e0a 0xd612a87148057 0x872028c04b025d 0xa4202bc1f703aa) (w 0x1c143748725067e 0x1b8c11786f280e3 0x16cc32881ee8147 0x1b4431c863d0f1e)) (q (w 0x29624886d30d92 0x1c2054c1370d91 0x643fa407188c6 0x65c01c81ad035e) (w 0x15e02b86bc81d7 0x2a2097c06f13e2 0x1b340f6812f00e2 0x1c451c80a480e3))) (q (q (w 0x8c24184870d9a 0xec53a856901d6 0x296c0704071898a 0x153c47f8005018a) (w 0xe424380710782 0x1c601d8a750ad2 0x82c35e8adf0d21 0x65c16b81fd03f2)) (q (w 0x195c47481ee814b 0x6441ce40a5814a 0x2154097824b0e6a 0x19b405286d303da) (w 0x18e431d86050f1e 0x1b3424986d10c86 0x120c24384150876 0x3ac01180390de2))))) (q (q (q (q (w 0xec53a85690aa2 0x153c05f825f00e2 0x142052c8ff13b2 0x13c1a740a993b2) (w 0x18e441485b8818b 0x17342e580650cda 0x1bc015805680cb 0x5f42d580650af6)) (q (w 0x1c2015c4ad0cae 0x8ec5668531070a 0x4bc39a800f14ae 0x121c256802b03da) (w 0x154407580230906 0xae01d8a750ad2 0x92c097856d0e69 0x8dc109405783da))) (q (q (w 0x290455040e1801e 0xedc0be811f00de 0x195c015805701c2 0x3ac0118483090e) (w 0xec53a85690aa2 0x23202bc2d70057 0x364070c005000e 0x3ac0fe8212825f)) (q (w 0x36405f89948263 0x109c40c8070817f 0x23fc20281fd040a 0x644366839d13b2) (w 0x65c37884870eb6 0x15c0158a750ad2 0x120c098800f017e 0xe3407641378076)))) (q (q (q (w 0x55436686d300e2 0x1f7c26d832f014e 0x23fc1e08405084e 0x4441ab89d90152) (w 0x65c0118039090e 0x4c400780570aa2 0x29d42b481ed0906 0xac09b805f0076)) (q (w 0x109c20280a48153 0x1b4c409838d00e2 0x2a41ce81550d9a 0x1af405f813703da) (w 0xac02b8131001e 0x121c53a85510ad2 0x65c01d86f10906 0x18e403e86368057))) (q (q (w 0x15e36684910d92 0xe142998a8b0915 0x1b3410586bd00ae 0x10e416189df0576) (w 0x283410282cd0cae 0x8c01c8483090e 0x1a3a02bc02b032e 0x81409485330c9a)) (q (w 0x121c1c282cd03fa 0x1c602b802b01ca 0x2964828ab70c81 0x27c435e81d30439) (w 0x2a5435e40a980de 0x29403780a91676 0x1c41618059014b 0x8c24184870d9a))))))) (q (q (q (q (q (q (w 0x15c088802b01d6 0x1d640f6867e80e3 0x1b341c7838d0da6 0x29424386c90906) (w 0x15c088807102aa 0x8c01c803b090e 0x82a02bc02b01d6 0x3c038c1d303fa)) (q (w 0x120c0cb802b00ae 0x4f41f8402b8072 0x6fc0e0810b021a 0x226c202840f033a) (w 0x15e015803b02ea 0x10ec3b6892913d9 0x15e01580570f86 0x2a0c085813d027d))) (q (q (w 0x10ec0ce8aef105e 0x443ac80e90076 0x15c10d804d011a 0x3c0158039090e) (w 0x10ec11140578906 0xac01c80570eb2 0x29611f8a4c80af 0x15c0ce8483001e)) (q (w 0x1f5202bc0e50056 0x1dc3698b2b04a6 0x1f40b1833f08c6 0x1b2434b87590db2) (w 0x29435e86d1090e 0xac02b819d01ca 0x1b6202bc0390046 0x1de364867f108a)))) (q (q (q (w 0x8c24380570da2 0x23a202bc4830d9a 0x18ec33686d908c6 0xe342a884150926) (w 0x1b4436988930f4e 0x6e43ea87590d92 0x2960ce81bd036e 0x6dc0dc82f90d8d)) (q (w 0x2940ce816902aa 0xe42438057113a 0x1b202bc02b0046 0x6f40db81b90eda) (w 0x293a052c483033a 0x10ec10d80d11506 0x12b4007802d054e 0x120c511806d0eb6))) (q (q (w 0x17c417d406d82aa 0x6fc3b6868700b2 0x294241806d0386 0x118c2c08a5880db) (w 0x1b4c36c86c90da2 0x1b34243819d00da 0x94c03b406d8906 0x1b34368819d150a)) (q (w 0x15a403684870906 0xac02b8a750aa2 0x2d3a011c03b0046 0x223a015c30314d2) (w 0xe43ac403b907e 0xec202882e8073 0x8c3788555089e 0xe3432040238072))))) (q (q (q (q (w 0x1a2455585b08073 0x1b1a01dc6fd0e2a 0x118c059405793fe 0x1b636c86c90da2) (w 0x1b6436483b10da1 0xcfc01d40778da6 0x148a01dc6fd0e26 0x2ce19f8a070b62)) (q (w 0x114279835f0695 0x24540054045840e 0x2fe03b86cc8017 0x8c2558483090e) (w 0x2dc03640e5921e 0x14c43c486bd0d9a 0x121c25580e50a66 0x243c10289df0576))) (q (q (w 0x67416182cd095a 0x1c2205bc4830046 0x1f2435f862910fe 0x1d1429984da81cb) (w 0x16342c5842d086e 0x3c15486cd01ca 0x2dc25487cd012a 0x277c1028657095a)) (q (w 0x150c48782c3059a 0x8c0ce8483090e 0x1a3c3208812816f 0x25442f86bd13e2) (w 0x104c21d818d0d9a 0x153418e85510ad2 0xf4429982fd0602 0x244dd834b0186)))) (q (q (q (w 0x12b40a5833b00a6 0xb340fe82050f9a 0x76c25480450586 0x4441678483090e) (w 0x8c0ce80b7141a 0x1943e38812808b 0x1af4154800b0aa2 0x1140888487001e)) (q (w 0x283424182cf0cae 0x53a005c19d016e 0x1bc2a6855100ca 0x21b400487f507a2) (w 0x11408884870016 0x52c24182cf0cae 0xb340ce80b7141a 0x114255819d0226))) (q (q (w 0x2e0ce82c30046 0x1d6c00780831675 0x283416189a700b2 0x1534419841280b3) (w 0x30c10b83d10976 0x21b416681fd0252 0x2834167802303a6 0x20c03686bc8107)) (q (w 0x120c24380590016 0x2dc1678a0d0222 0x8c02284ab033a 0x2e43d9400b913a) (w 0x1fd4298806f008b 0x121c25b8237040a 0x8c0ce84ab0016 0x60c3d940598906)))))) (q (q (q (q (q (w 0x86c10b806f039a 0x101421788ac80db 0x1b402c86c88107 0x67411b800b090e) (w 0x1660ce82d70906 0x16404ac4a90129 0x166011819d046e 0x193c2e986490d91)) (q (w 0xb5c3d940b78616 0xb5c39740b98692 0x2e405b86ff00fa 0x2c7c36c40b7894a) (w 0x1b34362871d0b9a 0x1af4364848300fa 0x166005848700b2 0x1bf40ae82d70d5d))) (q (q (w 0x1fc25d871a8173 0x1fd410582170032 0x1e64152800f0106 0xbd412481f90016) (w 0x1640aa848305ae 0xb5c21c8023033a 0x1660ce848300b2 0x1ada03fc4830871)) (q (w 0x1b340ae85790762 0x85c25b85310172 0x1fc00780950416 0x3bc12481f9040a) (w 0x120c24382d705ea 0x18aa05cc023033a 0x15ec3d985cd023e 0x1fd4241848700de)))) (q (q (q (w 0x97c0ce8237012a 0x2e402c800b0046 0x1b4c52c890481cb 0xae40e684f30a12) (w 0x172c19d85f50c72 0x195c2bd816f0b9a 0x121c54a811f0906 0x2dc24186cd0d8a)) (q (w 0x120c24380e50d7a 0x16412f8023033a 0x67416b80b90016 0x223a02cc19d05b2) (w 0x11436440b7840a 0x85c03784b70a62 0x7e410287f5095a 0x16424384ab05be))) (q (q (w 0x6740058483001e 0x1160ce81fd0046 0x176382805d0dd5 0x28c27d833f0a49) (w 0x1a3c0d38073006a 0xea05cc75b00ba 0x1c9201dc6e1023e 0x2e4072c6b10166)) (q (w 0x1d6c02e803b0d1e 0xee10f823b0472 0x2ca02ec9e70db9 0x1b8a059c11b0e1e) (w 0x18ec02e80b313ce 0x1c12059c4630922 0x138a059c0b301ca 0x2e636486d1067e))))) (q (q (q (q (w 0x85c25b8531017d 0x11401d81f9040a 0x8c0ce84870956 0x120c00780590016) (w 0xec0fe80948077 0x8c0ce8483001e 0x19fc23181668077 0x116362811f0db2)) (q (w 0x11448240e58d9a 0x116241800b0d9a 0x14c429981f90f11 0xe2074c2390956) (w 0xe638286b114fe 0x3ae271896f06e5 0x18ec33b871100b9 0x8bc375405d8c72))) (q (q (w 0x118c02e8a590dba 0xd436680390146 0x1294241883f01d2 0x8e404a80590016) (w 0x121c0118045033a 0x12dc33980be806b 0x120c01a806f0436 0x67411c80950956)) (q (w 0xd60118487008a 0x1b1401cc22f0d8d 0x1b3436c86c900fa 0x2c24380350d7a) (w 0x120c02c803b0ff6 0x1bc405b8758806b 0x1b140fa86d0808b 0x25635e805d80fa)))) (q (q (q (w 0x10a436282010169 0x1b44363833f0dae 0x1b2402284a90d2e 0x8c0ce80b7090e) (w 0x2c02c803b006a 0x2e24186cd0de2 0x85c275888f0eb1 0x8fc01184a90de2)) (q (w 0x39c4bd40358016 0x6e442187588077 0x8c2548035037a 0x1e344ab40358016) (w 0xe436c404583be 0xb9c02286cd0d8a 0x68c00481970906 0xd4005823f12c2))) (q (q (w 0x15444b986d88073 0x11620a87591126 0x1b3402287a70eb1 0x65c241803b0ff6) (w 0x11600581bb0372 0x63402cc76d0eb1 0x6e40dd8045147a 0xe403789410436)) (q (w 0x2425481970906 0x8fc4b080230346 0x34201ac0350016 0x13ac1ec403982ee) (w 0xd9a022c5330a6a 0xac3ac80a3885a 0x8c25480350442 0x249a015c00b047e))))))))) (q (q (q (q (q (q (q (q (w 0x155444780a3105a 0x1d6401ac00b0de2 0x8c068c4a9016b 0x8cc3d4839681cf) (w 0x1b64369867f0d9a 0x120c3ad80e70d8e 0x12a43ac402b8056 0xfaa076c02301d3)) (q (w 0x8c26a803508b2 0x3b40058241032e 0x734179402b8056 0x1fac3a2811109e6) (w 0x241428380e50a5e 0x163c4f88543123a 0x87c0df82530b16 0x13540118483090e))) (q (q (w 0x39601a800b0146 0x104c06e88110cfd 0xc0c41783270a82 0xa3c5348507123a) (w 0x3941f585350a62 0x1af401181970d8e 0x120c015800f0ff6 0xd400580a309aa)) (q (w 0x190c273403581da 0x1b64366846314be 0x121c3fd86c700ae 0x1f448240578906) (w 0x12a405a805681cb 0xac00786bd0046 0x1b22015c0350906 0x15e243803580ba)))) (q (q (q (w 0x17624187fb0056 0x13440a284090b1d 0x3b63fc867e816b 0x47c4e085fb00de) (w 0x1b4c3628429067e 0x1b5c36686d10d2e 0x2d436481a50ff6 0x121c02e86bd14ba)) (q (w 0xac255800b0906 0x1cc076405d8046 0xe3442040ed80de 0x47c36686d30da2) (w 0x3b636480ed0d8a 0xb4026803b0011 0x12b401dc23f0bca 0x29740d280ed0eb6))) (q (q (w 0x120c243805d001e 0x8c01584ab0016 0x12b401d87fa80bb 0xee0d284830eb6) (w 0x3b6364859f0d99 0xf4425a8413082a 0x179401680090396 0x241c01d8483090e)) (q (w 0x69410d806f009a 0x8c01584ab0016 0x44e0c783ec81df 0x1054541813d0215) (w 0x384014811301da 0x241c03780ef011a 0x120c243804d0436 0xac255803b034a))))) (q (q (q (q (w 0x63a077c0230016 0x1024086810b027a 0x70411f84c10822 0x69424180ef0386) (w 0x8c01584ab0016 0x1b443d78a3081df 0x13a409185fd0d92 0x65437e411b83a2)) (q (w 0xc1405f82d10236 0x17410f81c30982 0xac255803b034a 0x205407780230016) (w 0x1b3208dc4870906 0x48e24188f10256 0x48c098c2d1017d 0x46c10d806f01da))) (q (q (w 0x1742418487102a 0xac255803b034a 0xee07780230016 0x1aa2076c1310955) (w 0x1b3436486d10202 0x86c03780ed01df 0x1742418487047e 0x2c01584ab034a)) (q (w 0x3ba01dc03b0046 0x1024004808d0072 0x134260813500de 0x71c0e282ad140a) (w 0x120c243803b037e 0x12ac00581a500ba 0xffa01cc0230056 0x1eec1478b270222)))) (q (q (q (w 0x120c15387fb09a2 0x69405a8a0500de 0x1024417854300ba 0x2c01584ab028a) (w 0x89a01dc0230072 0x17f430287af06ea 0x1bd41d8877281db 0x3b417686eb0de6)) (q (w 0xec030836d070a 0xa3c18282b10de2 0x1fec05183110606 0x3140378483054e) (w 0x15440cb87bb0a2e 0x2340a28409105e 0x281424381bf009a 0x134409a805d016a))) (q (q (w 0x12ac00581a50072 0xdda01dc0230056 0x1c4c5698ab112de 0x734037803b0dfa) (w 0x2d41828a19140a 0x121c0d28039028a 0x12ac00584a50906 0xe602e80230056)) (q (w 0x8a456b8a5f0c41 0x1b343638487071a 0xac36984830ff6 0x120c01c800f0d7a) (w 0x1af407284870d92 0x16b41ed40398072 0xac01184ab0072 0xbc4363403b8016)))))) (q (q (q (q (q (w 0x28e321860500bb 0x1afc05181730d99 0x94c26084090162 0x14dc10f81bf036e) (w 0x120c3fd84cd090e 0x28c16880ee8147 0x16b42438483001e 0xac01184ab0072)) (q (w 0x1fec01a803b0016 0x16b435e8483001e 0x8c255800b0072 0x121c36484870056) (w 0x25416d82fa8057 0x2b4c07540398d92 0x13e403e80390e26 0xe1416386c90d7a))) (q (q (w 0x25542d68473001e 0x120c24384ab0a6e 0x8c0058251094a 0x8c2e180e90056) (w 0x16201cc02b0016 0x12a40ef8217037a 0x8c381819705ca 0x2c007823d0542)) (q (w 0x36a01dc02b0906 0xa40858413079a 0x2340708083062e 0x13410d89070576) (w 0x12ac54389cd016a 0x65c24382e50076 0xa8401187031536 0xac241800f047a)))) (q (q (q (w 0x2a1c58340298016 0x34401dc1970956 0x3c11e8029058e 0xac011800b0906) (w 0x16619f80ea8053 0xea041c2c70055 0x1fc01a403b847a 0x20c01d86bd05b6)) (q (w 0x2c011848701ce 0x1af203fc0290056 0x8c005803b00ae 0x271436640578056) (w 0x15e241802900ae 0x195c47d80650c01 0x130435e80a5058a 0x105420480b50aa2))) (q (q (w 0x13444ba82a30b16 0x15c36684ab032e 0x2c015803900fe 0x19624384830046) (w 0x19dc19984770171 0x195c31486390f1e 0x1b3403281b3058a 0xa401c84a5090e)) (q (w 0x1fc24180230056 0xa44e2405780ae 0x13cc19d87668053 0x153457b82bb0d7a) (w 0x20bc4498415080a 0x2cbc2cc855109f2 0x65c127841b05ca 0x296431d866d0546))))) (q (q (q (q (w 0x1fc3ac86c90da6 0x121c015800b0072 0xa401180570952 0x33c354400b88c6) (w 0x19fc039812b0e3a 0x296432185d30016 0xa436486d3071a 0xac01c848708c6)) (q (w 0x120c366807f0db2 0x9f40ee85628017 0x90c40d40238016 0x2c16a86d88053) (w 0xe6145800a8057 0xb0402bc9e70d89 0x58c2148b2d0c76 0x1dd2032c6d70d2e))) (q (q (w 0xac0328b0d080a 0x1b2032c00b113a 0x91429a870b096e 0x124452c83850da6) (w 0x1b44337878f0c72 0x1d6436486a90682 0x164432b889d090e 0xb0414d87a50056)) (q (w 0x120c032800f05a6 0xbd2015c00b0072 0xb4c01581550052 0x2c2418065001e) (w 0xa0c14487708053 0x2c13e802b8a9a 0x1d6425480be80cb 0x15743b8889b00db)))) (q (q (q (w 0x15642af8287051a 0x91c005848700ca 0xaa03fc483001e 0x42a015c2630072) (w 0x2a01cc405081e 0xa2401c40838eea 0x2c141800b0106 0x43a03fc07f0142)) (q (w 0x432046c1050816 0x9fc2a68405081e 0x236005808d051a 0x120c03f818f00c9) (w 0x1e2c363407f8052 0x1fc2a8855d0db2 0x87c256889d0016 0x2a03fc0290906))) (q (q (w 0x23ec36c402b8056 0x23442548076812b 0x10540848a5106d2 0xa343b8854f012a) (w 0x66424385510502 0x3c256889d0016 0x63c046865700fe 0x1da04ac0290906)) (q (w 0x121c1b488d10682 0x1de44e800b0332 0x4600a80110435 0x23441a088150165) (w 0x23404a801106d2 0x22740058199090e 0xac03f800f095a 0x560148483031e))))))) (q (q (q (q (q (q (w 0x103c083801100ed 0x9ec142854d080a 0x3c0058015050e 0xa4241818f00fe) (w 0x542ae8064802b 0xa40058483031e 0x1b7432586e2802b 0x984514402b8c1a)) (q (w 0x7340f089130056 0x9c10c83030012 0xf4401c8099005e 0x12941e08405081e) (w 0x153416582830512 0x121c13e88f90ab6 0xa4256800b0de2 0x5403f8483001e))) (q (q (w 0x12dc3ea806c8057 0x12ac2f28009009a 0xd043ac40398336 0x2562026c483001e) (w 0xe2032c00b07a2 0x3c0058487009a 0xac00a807f0906 0x98c01e401580ca)) (q (w 0x2c00a854b04be 0x195c01484ad113a 0x1e9200ac4830056 0xa2c0058015053e) (w 0x1f430740158016 0x216c08b86bd0782 0x1b243ac86a90682 0x227424383530aa2)))) (q (q (q (w 0x195c00a8029095a 0x18b4337402b8906 0x1b1c35486d105da 0x121c01586c90db2) (w 0xa435f8483095a 0x191c05c402b802a 0x1d6436384a905da 0x23e427c86bf094a)) (q (w 0x121c015827d0fe2 0xa4256800b0de2 0x181a00ac0150906 0x2c2ac854d080a) (w 0x15c36c402b802a 0x163420a848f0c76 0x2274015826304f6 0x2c2ac8029095a))) (q (q (w 0x120c00a80230cae 0x8e13e800a802b 0x299c1e087b70da1 0x52015c75908ae) (w 0x11201cc00b0592 0x2b84362403d848e 0x6d407b8298808b 0x7c4176873d0afa)) (q (w 0x47c05c86d90d8e 0x136252826d0952 0x12ac33f803d0da5 0x212c32486bd009a) (w 0x29641c2838f0d8a 0x1fbc31c848f0922 0x18c43c785d30b6e 0x11431680450c6a))))) (q (q (q (q (w 0x152c2a683c10d92 0xa400a82dd0046 0xe4243800b113a 0xac3cb8b2e807b) (w 0x1b2436c86c5023e 0x8c01e85510ab2 0x2c44e801505ba 0x227451c8039090e)) (q (w 0x8e005801505ba 0x35404182830ee1 0x5401181550ff6 0x2e00584830052) (w 0x562778a5309ed 0x2ea011c8dd0945 0x201c2c740298066 0x12a432280148057))) (q (q (w 0xf62ac888a8073 0xa43ce4015802a 0x11d40cc82a1088a 0x1b42022c47108da) (w 0x1b4c354867f0c2a 0x11c42368a78809b 0xa6014819c80af 0xe4c262802510f9)) (q (w 0x16f430e89f5012e 0x9611983910b66 0x1960868285020d 0xa60ce81bf0051) (w 0x11d4021820300d5 0x10e24d849908e2 0x1d5a036c39f13ed 0x237c24b84831682)))) (q (q (q (w 0x126402180af037e 0x3c454740438936 0x2b40ff8003000e 0x11d42418043014e) (w 0x126c24c847108da 0xc0784043892e 0xdfc0cd80a700d6 0x43c08680bb01a6)) (q (w 0x11b423a84830086 0x125c24d849908e2 0x87c31384208087 0x2af40218475082e) (w 0x374032406b8d8e 0x172c22681fd0052 0x105c24b849b08da 0x1abc021867b0f3a))) (q (q (w 0x1ab44588475090a 0x87c23a841700d6 0xa2405d40298086 0x17f41574065821e) (w 0x1de2a68b3680d7 0xa341f880d307a6 0x126c236810f0176 0x120c3658475092e)) (q (w 0x14cc0268abc80ff 0x6e40ce81fb03ae 0x11d424c821b0432 0x82402e4083850a) (w 0x11d420b84990a66 0x1742cd807680bb 0x27c42bd85cb0bfa 0x1b2c23a8417090a)))))) (q (q (q (q (q (w 0x20c35e405d8906 0xa1406d80c100ba 0x176147846d08ea 0xa3c03bc2ed0d8d) (w 0x3741f185cb0bfa 0x1fc036805d020e 0x105c24b849b08da 0x17601484750086)) (q (w 0x14d4289828315e5 0x105c17886c30a66 0x1b1c1ee86bd051e 0x126424286bd13e2) (w 0x235a036c475082e 0x86c10c81b903a6 0xa402e806500da 0x10c24b849b08da))) (q (q (w 0xdfc547402988ea 0x1214021802901c2 0x126c23684750906 0x24cc3724029892e) (w 0x1cc2e780ff004a 0x181403b40439156 0x1aa4362897f0c6a 0x9ec143854d0782)) (q (w 0x1e7419b87bb0556 0x105c24b81c508ba 0x1b2c59b8475051e 0xbc3ce405d8906) (w 0x176014805d00cb 0xcdc01780430d01 0x1b7436d879d022e 0x11d422e84850d56)))) (q (q (q (w 0xa424b849908da 0x8c4149822c8087 0x1c9c176816d0c22 0x5b435a406d8d6e) (w 0x1b429a876b043e 0x17f41e18899067a 0x198c30787b5004a 0x1cc2e685cf0b96)) (q (w 0x117433f83211156 0x11d408f84970932 0x2af4014802f066e 0xa424b83370b1e) (w 0x10c02e84830d96 0x105a012c6c70f3a 0x242a021c47500ca 0x10c012879d0066))) (q (q (w 0x10c01282cb0052 0x1143c240258052 0x1d5a012c0250936 0xb6416a819d092a) (w 0xa6241849b092e 0x120c019cb370d95 0xa3c2ee86be8087 0x1b7c41c8722808b)) (q (w 0x176365856f05ee 0x1eec5a180570955 0x11b422e8abd00ba 0x9401480f9092e) (w 0x11d448584830086 0x172c1758a1480af 0x1af42bd86590412 0x2af43b0805b0c66))))) (q (q (q (q (w 0x11f419d835b009e 0xa407c87cd100a 0x11d448581d9004a 0x67428680230952) (w 0x126c24b84990906 0x8e02b8043090a 0x9402184970089 0x2af2011c0230052)) (q (w 0x20ba022c48300ba 0x120c3ab404f8aaa 0x10c011804f00af 0x16e1658023892e) (w 0x117414185dd0089 0x9401480f9092e 0x96011805b08ea 0x9437d85630e19))) (q (q (w 0x10c01184970906 0x87c4e387e28047 0x1314177897706d6 0x210c24e849f100e) (w 0x121436a888f0bba 0x173c2d980f90046 0xa3c35f85cb0bfa 0x76424186cb106e)) (q (w 0x172c2fe82ed01f2 0x76424186cb106e 0x120c365857301f2 0x1d5a012c6970d8e) (w 0x8c24182e1016e 0x1cc43ab40298086 0x120c014855d0506 0x28b2012c043004a)))) (q (q (q (w 0x1d5a014c06f00fa 0x1af2022c4830aaa 0x1214254803b006a 0x201c027403594ea) (w 0x1b2c01a8a2080b7 0x120c022883d033a 0xd6011802505aa 0x2c74511824f10b9)) (q (w 0x67401a815500ae 0x9416a8045107a 0x120c3658b370046 0xd616d86c6804b) (w 0x120c365811f0e8e 0x1dbc2554045804a 0xe94421887309a2 0x67414787570aaa))) (q (q (w 0x172c2fe82df05da 0x1b1c16e804502c2 0x120c021802505b6 0x142c02d40458d2e) (w 0x1b1202ec023111e 0x1ef42604045808a 0x2bc25581c3036e 0xd8c1b58873014e)) (q (w 0x1cca032c2fd0602 0x59433f406d82ca 0xb7401240778d8e 0x20e5a2804280ff) (w 0x1fc02b844705be 0xb44012c025008a 0x941658082808b 0x174032804c80ff)))))))) (q (q (q (q (q (w 0x1b2c55e8b3700b6 0x7142d1861305a2 0x8c24184850b0e 0x12aa011c49f004a) (w 0x2d0c421876f0c32 0x10c01284830aaa 0x67403f843d0046 0xce2011c0250596)) (q (w 0xebc01880a7093e 0x120c011875680b7 0x17f439c85a68047 0xa3c0e382ed00b6) (w 0xb3c012405b890a 0xd8c42440238046 0x1d744c8402594c6 0xf141e4830c80bb))) (q (q (w 0x299c229800d007e 0x1ebc3c78a3306e2 0x13cc56b400d867e 0x17ac3d7820f039a) (w 0xc0a01fc65d0ca6 0x41a032c9ab14d6 0x256a03fc3e707c2 0x2244d840838452)) (q (w 0x66440140898006 0x2562788aac811b 0x62a04bc4d50d65 0x77c04a4099858a) (w 0x2860a1810e812b 0x1132051c557103d 0x1f4c46a40a582be 0x13ec24040b389ca)))) (q (q (q (w 0x2e60e78152816b 0x68405c80010bbd 0x73c1f78751044a 0x2e62f982ec8003) (w 0x25d205dca130da9 0xc1a05fca23093e 0x29c425f40c18c3e 0x3462548ac6819f)) (q (w 0x2b2a06dc4a909b5 0x131c13c40dd84a2 0x1b6409986ca81cb 0x1aa409080230016) (w 0x2284294821881cf 0xc040f087ed0e86 0x994439800905fe 0x69425484310502))) (q (q (w 0x3a60058a11110e 0x3ae254845f0ea5 0x12a438585531181 0x1aa423486c481db) (w 0x3be36886d9118e 0x205a07bcafd001d 0xebc1d980390146 0x207c02981388073)) (q (w 0x14e1d4834b0092 0x1b6446380b30da5 0x2c143fa86bd0da2 0xb3453a84a50956) (w 0x2c74262819d01ce 0x155c1068589105e 0x2ce011849d070a 0x3e614f85650e61))))) (q (q (w 0x38404d837f020d 0x12bc44482728137 0x121453e82ff0906 0x40645f825681ff) (w 0x121453e848301fe 0x1424531825681ff 0x3e424180ff033a 0x12742428a7d013a)) (q (w 0x26c4d688bc81ff 0x1f84494858907e6 0x29f404e80ff0a5a 0x1284241848501f2) (w 0xa9c46f409b893a 0x8c406858f041a 0x7cc09b093a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,2292177235210831156945385638969350),(5,1990871),(6,1022573233015100677174189482056),(7,15033811097),(8,96768768417927),(9,900812294585450633),(10,9187573052624592257192),(17,2072801),(18,1121528813870227632),(20,96768432398351),(21,1121523865665241272),(25,1982678),(26,16979828800),(28,5050921701201052540461531891400849),(29,70730536138562265601663145),(30,1121529913650462901),(31,913671083216936235473612169230),(32,864759853770817568),(33,1982689),(34,16980385949),(35,133605495595214),(38,1080992563899531343),(39,1139547611231617193),(40,102264984453263),(41,4564086917612886460450525691453585),(43,2031841),(44,3984978658962830909454),(45,21925033667418303760169629349469168509678172586016),(46,73450914353572713774268550),(50,1094503917571219660),(53,15200409881501929570321),(54,508950192964452369),(56,1035930730377879720),(59,12886081569),(61,842266599142613106),(63,7859263322892843270280),(65,279805884528870633537433624608),(66,563003285574213664),(68,1035941726299480203),(70,1080969475833340048),(71,113261375783055),(72,14362542231),(74,9298240006267967332527),(75,1121528812863619241),(76,8265010642565104599184),(77,9187491975735530430608),(78,1121528812863299737),(79,5111773884190569820362239156502682),(80,547234786147519752868272906376),(81,9187582064221826457745),(82,1288072925815160849),(84,7600900826617550602255),(88,1121528813870317752),(89,616567590441750619146371145870),(90,309519165923789311318398599185),(91,1139547611231649965),(92,940931153109909574209830920224),(93,1058472919313989746),(95,9187519003929290866857),(96,15827770333838539612174),(97,85772310077578),(98,128656686538895),(102,9003105611338009231545),(103,1044962122311016622),(104,76171292834334579537354922),(109,73451099037218123720229032),(110,1085491218207809689),(112,113259563843727),(114,75264598474125007254061224),(115,133605763842204),(116,5030639291597696085495107592511622),(117,5111781311830805532668080088989868),(118,8966203116541292896443),(119,9298212957727469723695),(122,703177749711020088149349179415),(123,1008923974544007311),(124,75264192573685694360395920),(125,16979959836),(128,9187573055923060130005),(129,557135888647129120346935074961),(137,37222278560237887437003879249375002760),(144,12886179873),(149,53331682893838),(150,15032918049),(151,64080669308865220405493903),(157,2031731),(160,73450877460084016800678022),(162,1121523314097250473),(168,72542670448848202525573264),(186,9298276039463032750258),(196,1013416031379914897),(243,132504104689841),(245,73450914551748141218373770),(249,1121502421832769696),(251,8633913992245169733770),(260,1080969473349263407),(262,1121529912375025817),(299,1884374),(311,75264598406561666725937320),(312,12550643836),(313,16242229462),(314,436899747228770336),(315,9187573055923462873261),(330,869290946692645017),(331,73450914556265487358607560),(394,1044962122311327951),(396,4665484109443757495728421985124487),(410,455612715245090992391564951686),(418,1085496716705767594),(426,932341341542989959),(430,129207784546474),(432,369335855334293526),(444,14027415695),(448,932354536085250214),(457,12322933991431280402446),(460,8301958157414907936913),(461,132505379938511),(470,132506252378321),(479,1080987070167130256),(485,91282459710525253729247246),(491,1121524965713928361),(498,133605831123122),(503,1771099123350495215630),(509,8486367044206531567638),(511,5111768917014320726633079627792398),(512,199565722910752),(524,1121529913448865973),(527,136353804386393),(529,1837521980254421017),(531,9187523502581048737944),(533,123709622509772),(538,15101272217),(540,123155772538913),(546,123709622419609),(550,1288072926284922897),(567,292766415130460174),(569,1085494517749383337),(573,8855486617253091852491),(575,138553499295900),(586,1121515067424448672),(611,1121528813870252205),(613,129206643695786),(634,837722863179587616),(638,9187451432341821718685),(639,8302025739450220486801),(641,1008923976758689824),(647,9335174030110903369933),(652,9335151511563212128460),(670,114860719424487788795879453),(675,1121529913650340019),(689,139104932790453),(699,1085496716638412973),(703,1121530463808970936),(718,139104932995265),(720,1058448728514699406),(722,1558304301452484637),(723,91282754745906969293742122),(724,132506721984685),(729,3481969),(730,75264524664621368161738921),(731,3547451),(735,106394769969700992501547040),(737,136905372475561),(738,1884275),(739,3547421),(741,3383583),(744,8966176093294126833865),(745,3547423),(749,68008755781826837803540616),(754,1040428282691068039),(757,3547439),(760,869295894494945425),(764,1121530463808782505),(770,3547457),(772,12953387165),(775,414376247842521102),(781,132504104632497),(782,3481935),(785,1288082823701569558),(791,2842911),(799,34156139369260889183739936),(802,1121523315976634537),(810,2398342468351354470426),(811,138553498763357),(813,1040455772025503878),(815,136904834941030),(816,1121529913046376658),(818,13825605647),(820,1843286),(822,3416445),(823,1558314197728223261),(824,869290946088640665),(825,1085495065290580110),(830,9298280542513239957673),(834,579423643544551059117966745632),(844,136905573990571),(849,5132066197314019215469570044534936),(864,8264925050529462878257),(883,9335174030110903435433),(899,1139547610560651457),(901,16309305525),(904,13356005721448725102671),(910,157234122457102),(918,8966176092743968186543),(920,1121530462734844057),(924,3383599),(925,1585320401054597185),(927,1058442131310518414),(932,116562259992721),(933,1058448728514674830),(934,37783101309046414865981457),(935,12987016787981637378080),(938,2031703),(939,2031830),(940,2031846),(954,16309174453),(955,3121505),(958,3514721),(959,7896134311186147942553),(966,102814874558598),(967,3383643),(968,7969808679346547925128),(972,76169447916704787734986908),(975,435805674616520401644369838214),(981,208924121661532),(982,1062978718233223343),(983,3383631),(986,3416411),(991,2951834874649145196561),(997,1558298802350678045),(998,15772237997),(999,1135039063399211180),(1002,9298244509318241452204),(1003,76171219020309195453202601),(1006,1040445325121503367),(1008,98967926169768),(1009,13577884615423382650984),(1017,13892960409),(1018,11745468558),(1019,96218677321870),(1023,136903225057464),(1027,136904298930380),(1035,9187577558973267247304),(1038,138555110105300),(1039,123709286916241),(1042,977398780709625990),(1043,3579082729848245190688),(1047,136905573990569),(1050,53332219764758),(1053,127007620407462),(1057,1139547611231748280),(1060,1121528813870252208),(1067,3579064711049474424846),(1068,616566985867709923647262564384),(1069,1099011915513651410),(1071,515043509127709532471063355532),(1077,623993417178057513059625566343),(1078,842270998598623371),(1080,8670987639222433071242),(1081,1099011914909532372),(1082,37782916796576828725067801),(1084,3579064712150798041117),(1093,1121530463943221474),(1094,1121530463808970968),(1096,129758143275051),(1099,4462655053787590042416666524139660),(1102,1761376),(1104,1062978719843991756),(1107,563013180910428189),(1108,1121528814205984976),(1116,157236001480729),(1119,9187573055923462873301),(1121,229256563949660),(1122,157788308144220),(1123,128655343083563),(1124,100949475365900790123339790),(1126,76171292834334579537576138),(1127,106114751635601),(1132,76473745650166570851860680),(1133,190223900885021),(1140,14020088509751939129436),(1145,76171477315286115515269330),(1146,1094504467595583690),(1149,4612208489316651565088),(1150,134702188298408),(1151,1094498968359354514),(1152,127008761258150),(1154,1761358),(1156,1044962122310992040),(1157,139100771745960),(1158,1292591922296774670),(1159,16980074664),(1160,172634801659930),(1166,136903762043084),(1167,1121523315976560841),(1168,136903761952921),(1169,1121502421899804825),(1176,8633913992795529773222),(1178,139100301885597),(1180,34156102444237646553415709),(1183,1121529911972421813),(1185,1058462474557808840),(1186,16443080872),(1187,481928594797748256),(1188,869293696008650897),(1190,571996006002594921109507063960),(1195,1094477525197996179),(1198,76171514199766513923932334),(1201,1121523315305160857),(1203,34155991763780352463994912),(1205,1139547609419415733),(1209,563013731606003744),(1210,1121523315305357481),(1211,76473745654662473696542925),(1214,106114953126033),(1216,74962367014719950362837190),(1217,134155586912370),(1218,12550152285),(1220,102816485367922),(1221,134154512908402),(1224,1058448728716075162),(1225,1094503917571096746),(1227,12550733981),(1228,1121528811319795872),(1229,123709890822301),(1239,119311374639250),(1241,124259378307186),(1243,99517816004722),(1245,114912791191690),(1246,3579082729849386254368),(1247,1058470171071824010),(1249,62871558931738411075223692),(1251,70427603630808318149271692),(1256,175933739245600),(1259,544755278406032920444406988938),(1260,133605830647955),(1261,157232310493198),(1265,1040450824424702118),(1268,127008760782983),(1271,1121528814205796553),(1272,113259361722383),(1276,12987070831177165439005),(1278,1085496717980573866),(1284,106115422912680),(1286,102816283992218),(1291,1094503917638443174),(1292,101716571013289),(1293,121510397894802),(1296,1884247),(1298,5111761502069355881076333819035788),(1299,1085495068646342832),(1301,10469777501),(1304,1504261104783188038),(1307,102816418168989),(1313,124258908258418),(1315,102816350888050),(1317,123709286932626),(1320,96768768532615),(1324,12987016787981905813536),(1329,1121528814205984944),(1334,1121523315976298665),(1335,7896161342680993431751),(1337,102266662445191),(1338,1099011914909302964),(1339,72846451650961772264423600),(1342,1080981022584717456),(1351,534854175943384603354314457224),(1352,1062978720179241074),(1354,13824811023),(1355,1058473471284658290),(1356,1008925627905581208),(1357,106114214731921),(1358,9187573052624927580329),(1367,227053110902810),(1373,7453326875124634099821),(1374,1843278),(1375,1841985993033531402),(1380,1013416031379914905),(1381,1013416030842986649),(1383,139101174399144),(1386,14362542103),(1387,1504330932227276814),(1388,15033958433),(1391,1441214007527989280),(1392,190221686292539),(1404,98967926202513),(1408,1094498968627724434),(1414,1121529912375124149),(1415,101716906573961),(1416,534854781291756142804694270086),(1420,8302025743848803926161),(1430,1585335794821431328),(1432,75264635291046463315312792),(1433,1094503917571121322),(1437,842269349196734606),(1439,10551929466763308433433),(1440,1139547609419391129),(1441,9335174031210079502548),(1445,1695830)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2088312 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x1b4c36c8abb00b1 0x12dc13480a90da2 0x2af4439854d094a 0x292c24280230906) (w 0x2a60fe825c80b3 0xeb407c81c3054a 0x70c05440ff8136 0x2a43bf89448153)) (q (w 0xeb424184850e62 0x3fc07c81c30136 0x3e624182568153 0x27c4104803f0fc5) (w 0x294407fc6bd007f 0x3fa082c485098a 0xe14082810d0022 0x131425080a91246))) (q (q (w 0x1ffc1dc835906c6 0x26c24e858f075a 0xdc5884011890a 0x2a449180e70022) (w 0x258c3ff84830942 0x43a008c49d01f2 0x159c14681090026 0x1ffc07c89630022)) (q (w 0x128424e80230e62 0x121401f40118136 0x164070821a8027 0x12a425b80130d7a) (w 0xee4439836306b2 0x1214262832f0b0a 0x4e13b83850906 0x1b1c03b846f0d89)))) (q (q (q (w 0x1fd4073806f146e 0x20ec18d403f833a 0x121401f81ab0982 0x1dc178403f8906) (w 0xdd431086050d8e 0x86c35e89f10412 0x121426083050036 0x1dc0354059957a)) (q (w 0x84439c867f0d8e 0x6a435e89f10412 0x4c01f8059033e 0x1214021819d04ee) (w 0x2a4491809b070a 0xa9c14f828f0942 0x1cc2008c0f90022 0x4e02180110146))) (q (q (w 0xf3c16680510165 0x155c06b83f50292 0x14c02f8039103e 0xa9c152819d01ce) (w 0x44021820d0026 0x12742508499090a 0x85c07786bc8027 0xb0c53a8699096e)) (q (w 0x4c154824905ae 0x205c2c48023157a 0x20bc0ce83b3075e 0xfe40f8557093a) (w 0x20bc40b80d10f3d 0xc0c00180550aae 0xe44dd83790092 0xecc1d783a9007e))))) (q (q (q (q (w 0x12742508023090a 0x40453e40398026 0xfe2418039090a 0xfc43983ad01b5) (w 0x120c2c4882f065e 0xd643e6403f893a 0xb3416180e680a3 0xee42e880f880a7)) (q (w 0x155c2428051075a 0x1b1c03b805a80a3 0x1d2c4ab86bd039a 0xc7c513830300d2) (w 0x1400380e1024a 0x285c07381bf090a 0x1f3a02dc4830372 0x275c15e84f3075a))) (q (q (w 0x126401184851376 0x289c04f40698942 0x1ae01181e3024e 0x1ac02d80d900d1) (w 0x39c011801305c6 0x6740df84a1092a 0x155c2c2803900a2 0x17a202dc49d007e)) (q (w 0x169c4f883fb0182 0x13cc3d681cd0d7a 0x16c1d38363157a 0x2b54171806b1376) (w 0x6fc0738a170d96 0x1440ce84950372 0x121401f85570b0a 0x12841c280230906)))) (q (q (q (w 0xfe01c8013093a 0xaf410d812f0291 0x1264250848503d2 0x121402c831880a3) (w 0x286404781410906 0xa3c1c2848500a2 0x1f5407381c50372 0x24401181bf038e)) (q (w 0x1461b282fd0906 0x1440038127112d 0x39c250849906ca 0xee441d825680a3) (w 0x20bc3ea855700a2 0x12540e381b9037e 0x12842418485033a 0xfc01c8013093a))) (q (q (w 0x132028c0530046 0x1361d68abd05ae 0x29f42ab88bf0199 0xfc01c8485009a) (w 0x1cc486403980a2 0x47c036403f814a 0x65c01c82a8809b 0x125417140398026)) (q (w 0x8c0288039033a 0xa0c021849d0942 0xeb42ab82728073 0xe42c684830162) (w 0x13433f4043893a 0x58440f8041009b 0x1b6436386970da6 0x4c01182d70d96)))))) (q (q (q (q (q (w 0x120c0ce8043157a 0x163c07c84d10ab2 0x127401c858d0aae 0x39c16187988027) (w 0x8c2ac819d0026 0x3e4268858d0942 0xcc24e80390b1e 0x216a009c0570906)) (q (w 0xf2019c8f30abe 0x2c3ab40398952 0x1462ac86d48087 0x12ba02cc4a90da9) (w 0x150c36a405b8a72 0x1ae2aa86d480d3 0xf52036c3cd0da9 0xf4436a408f8a72))) (q (q (w 0x27e2ab86d48137 0x1b52051c8f30da9 0xf9436a40a5917e 0x2ce47a86d48153) (w 0x1b52060c8730da9 0x222c36a40cd9302 0x36646686d481a3 0x1b5206dc1750da9)) (q (w 0x14e433e40e1852e 0x3e642186d481df 0x1b5207fc93f0da9 0x2c0436a410191fe) (w 0x4264c986d4820b 0x1b52085ca9d0da9 0x276436a410f8d46 0x11e02386d4822f)))) (q (q (q (w 0x1b5208dc5470da9 0x9bc36a41239686 0x49e58686d4824b 0x1b52097c70b0da9) (w 0x285c36a41318e5a 0x4d620c86d48267 0x1b5209bcb330da9 0xffc36a41398eea)) (q (w 0x4fe33086d4827b 0x1b5205bc0b70da9 0xf436a414183d6 0x13e02786d4807b) (w 0x1b52005c00b0da9 0x19436a4015802a 0x17602e86d480cb 0x1b52072c0e50da9))) (q (q (w 0x3a436a414b841a 0x3ae07586d481d3 0x1b52076c0ed0da9 0x14c36a40e781ce) (w 0xce01986d480a7 0x1b5201cc0390da9 0x4c25140438086 0x5960cb87d682a7)) (q (w 0x1ebc00683231461 0x124427d86390c7e 0x1b2436986d10db2 0x242a006c5710d9a) (w 0x59e1658409028a 0x18e429d878f11b5 0x1b6423589f911f6 0x1aa420a85c502ce))))) (q (q (q (q (w 0x10cc366843b0872 0x9436941678276 0x1b1c4138adf043e 0x123c3218605058e) (w 0x1af420a84650b8a 0x1b340b5891d02ce 0x1aa421d86970866 0x121c54a89da82d3)) (q (w 0x27e432185d30d7a 0x1b340b581690db2 0x105421d84330d2e 0x59e09d81670d52) (w 0x188a0b4c9770da5 0x171c176811501ea 0x123c32186050ba6 0x4ec21d86971456))) (q (q (w 0x1b14354841502e2 0x257207ac89d02ce 0x4562ce8025048a 0x1b2436c87070629) (w 0x1b4c43c8939114e 0x1054368805b022a 0x1b340b581670d8a 0x4ec48e86a90906)) (q (w 0x3d62e280f50d8e 0x1e3c15c88910f95 0x123c32186390b6e 0x46443c84650a7e) (w 0x59c36284150a16 0x1aa424186cd02d6 0x3d607a813b123a 0x16dc3c7866d0a79)))) (q (q (q (w 0x27e432186390c76 0x10540b580f50db2 0x1b340b386c50d52 0x10ec09d40f58906) (w 0x1b2a07ac0f50d2e 0x3d607a81158ae6 0x15ac36b84330229 0x2b7c55d86bc8233)) (q (w 0x21644de86d30676 0x25cc2cc86c70a76 0x4ec2e28463058a 0x18ec33686430c0a) (w 0x8c3664167965a 0x4b401a416b82ba 0x5ac35440358046 0x10d42514035806a))) (q (q (w 0x56434b867f0752 0x5ae354815502ae 0x1aa40b5815d0d99 0x5b600984fe82d7) (w 0x56434b86cd0cfe 0x1aa40b5815702ba 0x57401a847e82bb 0x10e09d804282bb)) (q (w 0x1d5c49181271291 0x120c54d86cb0ae6 0x55c34b81590cfe 0x10d4354815502ba) (w 0x57435481570d2e 0x55c0ad86c682af 0x28425141578d52 0xe6422240a1888a))))))) (q (q (q (q (q (q (w 0x326064898a82b3 0x50e06b81431631 0x266c06b80fd1631 0x19c436340d7805e) (w 0x5543f98485025a 0x55433840fd82ae 0x3c56c812d82ae 0x1840df80a082b7)) (q (w 0x28601680a7015a 0x1c07884350219 0x120c0df823f0126 0x51c0b64093805a) (w 0x3f404980af00c2 0x56c00980a1005a 0x41a049c15502ae 0x29e03084450286))) (q (q (w 0x43426084470eb1 0x29c05781bf0386 0x24c00b801b0032 0x55c0aa802d0142) (w 0x4ca00cc15b0026 0x15d436886cf0ae6 0x1b140e186d30e9a 0x2b2c06e86bd02a2)) (q (w 0x1dc14a82a1058a 0x55c0aa80190cfe 0x120c36580fd0d92 0x6601a86d902b6) (w 0x640ab860900ed 0x147c0fe82588037 0x55c00d88cf0032 0x1d5c2b9814a805b)))) (q (q (q (w 0x1e4203bc6cb086a 0x24e251899b005e 0x56c0ab801b0026 0x32c52540a182aa) (w 0x29c08c8138814f 0x284056c43f02b2 0x1b4c126819d01aa 0x640ad8157005a)) (q (w 0x2b40ad402d8036 0x2860ab80d50036 0xb411c819d0126 0x56c009815702aa) (w 0x2ba016c01b0032 0x128c4cd802f0bb6 0x4c0ab81550142 0x24e016801b02b6))) (q (q (w 0x207400480a70191 0x12c08c843f088e 0x35c4cd81490946 0x2bc055802f004e) (w 0xb4049819d00be 0x56c00980190036 0x660ab803502aa 0x1b1c0c482d7161d)) (q (w 0x6434b815702c2 0x9e0b086c68037 0x18421588070ead 0x55400d8013015e) (w 0x25f4013401b82ae 0x6e00c86970036 0x9e00c81610d2d 0x1a5c00d815f0cfd))))) (q (q (q (q (w 0x13f4363401b8032 0x55400d805702c2 0x6e00c869702ae 0x1a5c00d81630d99) (w 0xb4c36340198032 0x6600c8157004e 0x6e4b181030339 0x9e0ce82d7084d)) (q (w 0xc4016c147015d 0x128c4cd801b004e 0x1442c7801302fe 0x120c12b80570b12) (w 0x9c19b802c804f 0x4c0bf84a31336 0x109c2678256804f 0x8fc11c819d0296))) (q (q (w 0x128c4cd80270486 0x15c241801302fe 0x1b442008710804f 0x4943698039094a) (w 0x8e412386c7033a 0x6410f8243047e 0x17944128144805b 0x15d4367802d10be)) (q (w 0x110c403843d00c2 0x4c0bf8027088e 0x120c36584850d92 0x9e02b80230db2) (w 0x11cc07080c51449 0x271c0558257032e 0x201c24b806110be 0x8c0bf84470886)))) (q (q (q (w 0xb62418013090a 0x6c34b88c5167d 0x16242c7855100a2 0x117424186cb099e) (w 0x1af401684a31336 0x1b2401186d9004e 0x4c0bf8019090a 0x6e241825700ae)) (q (w 0x25f436889470081 0x1624067805100b2 0x64251899b099e 0x6c12b86c90026) (w 0x15c01386bd090a 0x1b2c0bf80230db2 0xb044be402d8906 0x1b4446389470082))) (q (q (w 0x2b541f781cd026e 0x95c0168435100e 0x1af454a801b043e 0x1b2400c8057004e) (w 0x1b6424186cb090a 0x120c36585730046 0x9e2b986688037 0xbbc2ff866d0b29)) (q (w 0x154403586d909f6 0x6c026402d8032 0x1af400086d0805f 0x64268814501c2) (w 0xc1418486090d9e 0x11342e7861d0726 0x10cc3658ad50aea 0x640a984470886)))))) (q (q (q (q (q (w 0x1b1c0c0867f004e 0x1b2400d8665005e 0x183c1fe87be8003 0x1174023811f0d96) (w 0x1b2433283910002 0x9c00c86d3090a 0x600d867f0d8a 0x172c01285fd13a1)) (q (w 0x201c56a844d04ae 0x6c33f8019088e 0x6fc213402f8d92 0x29426480b1144e) (w 0x39412b403184ae 0xbc0188011013a 0x6c00080270d8e 0x289c09a861a8023))) (q (q (w 0x4412b80a50992 0x12142418001004e 0x54a000c6690eaa 0x1043654011886a) (w 0x641628485008e 0x1b6400082b1004e 0x2422008c01108ea 0x1644ba802f812a)) (q (w 0x1b3c02086d1099e 0x1b2c56a8575007e 0x110c55e80470722 0x11d44cd84850db2) (w 0x19fc00082b10032 0xc601386d30d2e 0x2a5c02c84d10029 0xdcc18286cf0676)))) (q (q (q (w 0x187436883931192 0x1cc1c885cf007e 0x1b2c56a8abd089a 0x15c01881530866) (w 0x6c33f80190da6 0x460088697004e 0x95c02081e71091 0x6401180130db2)) (q (w 0x120c00ac6cb0562 0x4602b80110002 0x6402280410db1 0x1b2c0c080010562) (w 0x278a000c0110906 0x257409d40118652 0x6e02d86d30b22 0x15cc09d891d0d95))) (q (q (w 0xe141c68168804f 0x1b2454a811f10ae 0x4ec00c8415090e 0x1af408c86cd0d8a) (w 0x9c07a86d908f2 0x3d436c82d1022a 0x1ebc1e583748063 0x190c31c80750bd6)) (q (w 0xe141d584930cfe 0x141c364821f1152 0x197c00d8487004a 0x1b3400c84150da6) (w 0xc435e80270232 0x1b2c2e285710276 0xdbc54a401b8ae6 0x20c30486c6806b))))) (q (q (q (q (w 0x6420a84c509a2 0x1b1c0778608807f 0x13040cf82110452 0x190c2f586bd006a) (w 0xdd201ac0190e9e 0xfc01a8305152a 0xc42c886bd01ea 0xe341b7813b0b8a)) (q (w 0x1b343a786390f5e 0x105400c801b0232 0xc62b98b4a8037 0x6e018801b0d91) (w 0x1054138801902cd 0xc608c86cd01ea 0xad2012c2470049 0x16dc22d80358a7e))) (q (q (w 0x1d3c31c878f0c86 0x142c48884f2807f 0xfc19d833f0da2 0x16dc36284630db2) (w 0xfe00c874f0c86 0x1e3c01f803515c1 0x1d3c32186390b6e 0x1b2433280250da6)) (q (w 0x171408f8019090e 0x9c01886c5022a 0x6c20a81190d9a 0x1b4c1c689048037) (w 0x18e459686d90a1e 0x1c7442b85cb070a 0x105408f85c50036 0x9c08c86cd0032)))) (q (q (q (w 0x4ec08a80310d8a 0x1b1c00c86548037 0x2043a48382804b 0xe8c0c284a2804f) (w 0xe0c24283be8063 0x7405d8256806b 0xd4180834d007f 0x3c400f80170006)) (q (w 0xd6063808f07a6 0x3c400f808f007d 0x12ac097403f818e 0x90429687e10982) (w 0xe0c0078a5106aa 0x7c00e8003069a 0xd4242803f002e 0xc0404780f10122))) (q (q (w 0x1d5a00bc0c707a6 0x3c5288af90296 0x286c04780170062 0x31c0788091135e) (w 0xd843624017890e 0x1244e18302803b 0x1d240408027068e 0x9e4d980c0803f)) (q (w 0xa0447e805304d1 0xd2c07688708063 0x30417f8301019a 0x121400581050062) (w 0x6a454b81bd00b2 0xd600180050176 0x34424180310209 0x2a5c0de8059006a)))))))) (q (q (q (q (q (q (q (w 0x3a2018c0bb000a 0x16408081050236 0x2a453b80ea806b 0x67410a89b70072) (w 0xd40038141137e 0x4c24280230262 0x6f402c865b0016 0xc601880bb152e)) (q (w 0x28c32280e5005d 0x1c1e981010046 0xc9c19583110696 0x1940848303061e) (w 0xd6018805906ba 0xd4054811b027d 0xc18d403f80b2 0x42403684850696))) (q (q (w 0xd417f803106ba 0x2c18d404580b2 0x2a444fe848510d6 0xd417f803106ba) (w 0xfc022803300b2 0x137c01781008067 0x2a44019851d032e 0x16401a82ff06ba)) (q (w 0xd2a017c045007e 0x4240178007090a 0x1e011805906ba 0x250a017c40714dd) (w 0x160c0704033861e 0xbc4c180a30906 0xbe011803100b2 0xc6c0298a731485)))) (q (q (q (w 0x1914241819d14de 0xbc0188059007a 0xc5c04d8008805f 0xbf401780a314de) (w 0xc402c80331142 0x1c05980550046 0xc0424288a08067 0x21c2019c0590066)) (q (w 0x8429480ed0436 0xc6c070800313d2 0x121417f80310016 0x13b4011830101b2) (w 0x8602c80070066 0xbc051800b14dd 0xbe01080230062 0x289c0db82151211))) (q (q (w 0xbf4480832b01b2 0x13b4011803100b2 0x1e01080070066 0x1e0038485005d) (w 0x8603c811d029d 0x1222017c0df157d 0x13644cd40318016 0x39c223858f0946)) (q (w 0xb43694033854e 0x70c2c586c70da2 0xb610f8241047a 0x95c0d283810289) (w 0xa9c016800b0062 0x2c12b402d801e 0x3c016810b006b 0x39c0bd8032805b))))) (q (q (q (q (w 0x111c2c781c31592 0xb6153802d0026 0x95a019c00101cd 0xf60058033017e) (w 0x65c127800100cd 0xc1a7836d0066 0xd4260802b104a 0x4c01181970a2e)) (q (w 0x125c0db800b090a 0xf40df81c30b1e 0x266400a82e28007 0x70c2c7849f0006) (w 0x65c0cc803d037e 0x95a001c00b0046 0xe0058003000e 0xc54c80650069))) (q (q (w 0xd2009c00b005a 0x20d200ac01312ea 0x25d436686a9082a 0xa8c2f88ad504ae) (w 0xae005802d0006 0x162c04f894d04ad 0xbe424a81510386 0x170c15180310316)) (q (w 0xac005802d0006 0x2640f94035858a 0xb4001802b006a 0xec53682568057) (w 0x1a1437040358332 0x2d201dc7150d82 0x19fc36984150456 0x95c36c86d112ea)))) (q (q (q (w 0x170c01a86bd0076 0xd42f882e4806b 0x65c0cc800b0056 0x5415180030032) (w 0x2a6459885188057 0x54015804f00d6 0xb400582a30b86 0xf5c07c40158006)) (q (w 0xdec244402b821e 0x112c1f488d90bf2 0x13c54c84c10022 0xac0dc81c700d6) (w 0x46005802d0006 0xae00589b30245 0x13c01580110955 0x9a008c04f0026))) (q (q (w 0x13ec43a40278016 0x1b34369869708c6 0x59436386d90da2 0x44001802d0026) (w 0x4e0df828f002a 0x112c369832d13dd 0x1b442a8809f11d2 0x1344032858b0a36)) (q (w 0x2cb431d82570cda 0x65c36686d908c6 0x4c0058a99082a 0x44001802d0032) (w 0x5620e86968027 0x2cb4015c7770b25 0x164322403588c6 0xf600886d88077)))))) (q (q (q (q (q (w 0x13ec368803b04ad 0x107401a800b0da6 0x2c365882f0aa2 0x13e401540358d2e) (w 0x25c1c285b50b7e 0x27c2a88463006a 0x4c00586cb105e 0xf400c802d0022)) (q (w 0x108a005c0030d9a 0x4639d849108c2 0x4e3fa806f0279 0xae2c987770921) (w 0x86010802f0299 0x1b6427c84630055 0x25c3738a63070a 0x2c42138551037e))) (q (q (w 0xae369865f111a 0x2b5a016c28f05d9 0x6740fc87cd0052 0x149c10f87ab12d6) (w 0x154426284d108f6 0x19b4016858d0b1e 0x18ec30287af0b66 0x124432186390c7a)) (q (w 0x147c00d813b0b8a 0x47c5574029871a 0x261417686c50bfa 0x20ec1da84cb039a) (w 0x163c02d828f0372 0xb7c0ce84d10c8a 0x119436c86a90ac6 0x147c482802908c6)))) (q (q (q (w 0x4ec00d82e90056 0x121c01885710b8a 0x42014c0f30906 0x47c2e5877d0042) (w 0xbb436285fd0c06 0xba4015838d130a 0x15c42e2813b0036 0x3cc24184870062)) (q (w 0xb2008c28f120a 0xe3424886430c0a 0xba401589050022 0x15c42e2813b0036) (w 0x3cc24184870062 0x181433680b88023 0x118c24886430c76 0xe3400d813b0db2))) (q (q (w 0x87c03180aa8043 0x4ac4b3806f0cca 0xb7c354818d08ca 0x25ac2b0819d0606) (w 0x131426784d10042 0xa4008858d0b1e 0x2414174802b071a 0x4ec2e2857101e6)) (q (w 0x120c24380310036 0xa64b58ace8023 0x118c24888c30c75 0x15441c680290db2) (w 0x25d4058858d0da6 0xb3436240298036 0xae095871d0d52 0x1f4332873f0d79))))) (q (q (q (q (w 0x190c2e9802b00de 0x147c1c68a59001a 0x16a2006c6d908c6 0x15c400686d30cbe) (w 0x2414014829d033a 0x171400d813b12ea 0xb6424184870062 0x25d4014829d033a)) (q (w 0x4ec00d80110d8e 0x121c01889050b8a 0x2d0449a40118906 0x118c23286d90d52) (w 0x4ec00d85c512c6 0xae24184870062 0x1bc332873f0da1 0x67407d812b0b4a))) (q (q (w 0x17144b1800f1682 0x18ec3da813b0036 0x4434b802b0922 0x121c2418031120a) (w 0x15dc0378ad6805b 0x34369865f0ce6 0x1b1a006c13b0ae2 0x163c014865f0042)) (q (w 0xb4006819d053e 0xac24886390f5e 0x171409d801b12c6 0x4434b800f0ae2) (w 0x120c2438031120a 0xc442485c4801b 0x4ec3698483090e 0x4434b800f048e)))) (q (q (q (w 0x19fc24184870062 0xe343698385071e 0x120c3668905001a 0x4b4007400d8032) (w 0x6e00686ca8023 0x5600d80150d99 0x452010c00d083d 0xcfc00e4029801a)) (q (w 0x6c00383f90da2 0x38c55e800d04ae 0x7600a80290036 0x1b6402081271411) (w 0xac4001801b0046 0x1054010801d0007 0x6434b8029002a 0x760428040802b))) (q (q (w 0x6741548b31016d 0x7436c806b05ba 0x3436688350d52 0xcc021800b002a) (w 0x5600d80e30052 0x85a00dc45d016d 0x5200ec1d303fa 0xf8409c40158032)) (q (w 0x49c09a84cf0896 0x3436585730086 0x117427a86cc8043 0xae36582c7016e) (w 0x1b6404282c30d89 0x674015800d0d96 0x1b2c2b9800b0042 0x1b340068043002a))))))) (q (q (q (q (q (w 0x540068256802b 0x19bc31788b8802b 0x1b4400086c90d52 0x8c00386cb0db2) (w 0x54014800d090a 0x6400686cb1442 0x3428140078d2e 0xa7c028857e802b)) (q (w 0x19ca010c029000e 0x67426384c906fa 0x86014800b0042 0x5dc07b801f03ed) (w 0x12d425b8931011a 0xe422080270b16 0x66c0a58051053e 0xa40188021001a))) (q (q (w 0x1b6200fc007001e 0xa404282750036 0x7c00dc19d0d9a 0x1b14005800d0d96) (w 0x7e01480150086 0x14cc10f811f0049 0xd14283839b039a 0x9c2c584ab09b6)) (q (w 0xa7c22484411242 0x2c003814b00a2 0x7c00d86c50052 0x1b2c021800b0d8a) (w 0x640148031001a 0x5400880068037 0xa4021800b0c12 0x63c19a40118036)))) (q (q (q (w 0x87c10d8015810e 0x1406984b7104e 0x10544d7858b0cae 0x14414f82cb002e) (w 0x3407f812f0296 0x1b1c090800b0022 0x3c02180290062 0x2c4874005800e)) (q (w 0x44400940178052 0x16241478069141a 0x4e01481210b1e 0x4a405e80150fe9) (w 0x1a4506886d0186 0x1814176828f0b16 0x4c20a848f0c86 0x1b1c090801d096e))) (q (q (w 0x2c0ce81d30fba 0x5c32b80290062 0x10c003800f000a 0x1fc09f40138022) (w 0x1c00680f1151e 0x45c03d40158052 0x161c01340178052 0x63c01b80150226)) (q (w 0x6740e9801701e2 0x1c00780290016 0x2cea00ac00d0022 0x4c48f801501ee) (w 0x140ce81d30fba 0x44007800d0062 0xa4021800b000e 0x10c0058011132e))))) (q (q (q (w 0x22409440058052 0xa2c4c8898b0196 0xa409789890956 0x4c038819c8027) (w 0x5600287588027 0x3c01480130061 0x540058011000e 0x265c009c0050052)) (q (w 0x1e3402e40158022 0x5e25585a10116 0x2404582bb0fed 0x22400b800d020a) (w 0x140098031002a 0x1c00780290022 0x291c16880da8013 0x2c04480170012))) (q (q (w 0xb240148031002a 0x3c00880050026 0x42002c6cd000e 0x1d5a004c0050582) (w 0xb0c004819d0016 0x3400880050052 0x260148033000b 0x1dc00082a50f31)) (q (w 0x61c00680230eae 0x60048005000e 0x343ab84350005 0x40028029000e) (w 0x32 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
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
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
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
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z894 := (m.upC 17 0 [21, 25] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1208 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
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
  have Z2173 := (m.upC 42 0 [43, 40, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2186 := (m.upC 42 0 [40, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2602 := (m.upC 50 0 [51, 58, 34] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2915 := (m.upC 56 0 [57, 58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2928 := (m.upC 56 0 [58, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.sepC 58 (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3074 := (m.upC 59 0 [58, 57, 43] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3856 := (m.bitC 58 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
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
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h55 h59 h61 h79 h91 h94 h95 h109 h119 h125 h128
  have u27 := negOk (f:=f) (i:=27) (fun eq => h27 ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u30 := (R u94 Z1500 94)
  have u34 := Z1712
  have u98 := Z1713
  have u123 := (R u59 Z3018 59)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u59 Z3233 59) 63)
  have u47 := (R u63 (R u59 Z3242 59) 63)
  have u31 := (R u63 (R u59 Z3243 59) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u15 := (R (R (R Z3964 u27 27) u79 79) u91 91)
  have u17 := (R (R Z3983 u27 27) u91 91)
  have u81 := (R (R Z3984 u27 27) u91 91)
  have u33 := (R (R Z4036 u27 27) u91 91)
  have u97 := (R (R Z4037 u27 27) u91 91)
  have u45 := (R (R (R Z4040 u27 27) u91 91) u109 109)
  have u50 := (R (R Z4042 u27 27) u91 91)
  have u114 := (R (R Z4043 u27 27) u91 91)
  have good : Claims4 f s2088312 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),(R u82 Z1115 82),(R u59 Z2190 59),Z3617⟩,⟨Z330,(R u82 Z1323 82),(R Z2379 u109 109),Z3902⟩,⟨Z610,(R u98 Z1739 98),Z2768,Z4110⟩,⟨Z819,(R u111 Z2002 111),Z3085,Z819⟩⟩,⟨⟨(R u65 Z130 65),Z1184,Z2235,Z3688⟩,⟨Z396,Z1437,(R u111 Z2470 111),Z3935⟩,⟨(R u45 Z637 45),Z1799,(R (R Z2880 u55 55) u64 64),Z4158⟩,⟨(R (R Z941 u17 17) u27 27),Z2044,(R u94 Z3223 94),(R (R Z941 u17 17) u27 27)⟩⟩,⟨⟨(R u1 Z212 1),Z1215,Z2265,Z3763⟩,⟨(R u65 Z441 65),(R u94 Z1527 94),(R (R Z2645 u119 119) u123 123),Z4025⟩,⟨(R u94 Z713 94),(R u45 Z1872 45),Z2946,(R u94 Z713 94)⟩,⟨(R u82 Z1008 82),Z2064,Z3424,(R u82 Z1008 82)⟩⟩,⟨⟨Z288,(R (R Z1259 u17 17) u27 27),(R u45 Z2331 45),Z3849⟩,⟨(R u15 Z517 15),(R u94 Z1547 94),Z2700,Z4056⟩,⟨(R u15 Z783 15),(R u98 Z1942 98),Z3003,(R u15 Z783 15)⟩,⟨Z1065,(R u98 Z2145 98),Z3517,Z1065⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),Z1129,(R u111 Z2201 111),Z3632⟩,⟨Z342,(R u94 (R u82 Z1331 82) 94),(R u111 (R (R Z2430 u79 79) u109 109) 111),Z3909⟩,⟨Z614,Z1764,Z2783,Z4120⟩,⟨Z823,Z2016,(R (R Z3118 u123 123) u128 128),Z823⟩⟩,⟨⟨Z175,Z1191,Z2242,Z3716⟩,⟨Z402,(R Z1441 u91 91),Z2525,(R (R Z3944 u27 27) u91 91)⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1827 98),Z2898,Z4164⟩,⟨Z962,Z2052,Z3319,Z962⟩⟩,⟨⟨(R u65 Z227 65),Z1222,Z2269,Z3803⟩,⟨(R u65 Z449 65),(R u94 Z1532 94),Z2678,(R (R Z4038 u27 27) u91 91)⟩,⟨Z719,(R (R Z1899 u97 97) u109 109),(R (R Z2959 u123 123) u125 125),Z719⟩,⟨(R u82 Z1012 82),(R u45 Z2083 45),Z3458,(R u82 Z1012 82)⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1282 u81 81) u91 91),(R u45 Z2339 45),Z3868⟩,⟨Z547,Z1606,(R (R Z2726 u55 55) u61 61),Z4064⟩,⟨(R u15 Z787 15),(R u98 Z1949 98),(R Z3017 u114 114),(R u15 Z787 15)⟩,⟨(R Z1072 u81 81),(R u98 Z2154 98),Z3542,(R Z1072 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z1154 u31 31) u55 55),(R u111 Z2214 111),Z3641⟩,⟨(R Z351 u79 79),Z1406,(R (R Z2459 u47 47) u64 64),Z3916⟩,⟨Z618,Z1780,Z2793,Z4135⟩,⟨(R Z828 u79 79),Z2021,Z3177,(R Z828 u79 79)⟩⟩,⟨⟨Z186,Z1199,Z2254,Z3738⟩,⟨(R u1 Z408 1),Z1447,Z2594,Z3950⟩,⟨(R Z694 u30 30),(R u98 Z1838 98),(R (R Z2907 u119 119) u128 128),(R Z694 u30 30)⟩,⟨(R (R Z969 u81 81) u91 91),Z2056,Z3328,(R (R Z969 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z237 65),Z1226,(R u45 Z2285 45),Z3816⟩,⟨Z486,(R u94 Z1536 94),Z2682,(R (R Z4045 u27 27) u91 91)⟩,⟨(R (R (R u15 Z749 15) u31 31) u47 47),Z1905,Z2965,(R (R (R u15 Z749 15) u31 31) u47 47)⟩,⟨(R Z1048 u17 17),Z2106,Z3465,(R Z1048 u17 17)⟩⟩,⟨⟨(R u15 Z308 15),(R u18 Z1296 18),Z2369,Z3877⟩,⟨(R (R Z564 u79 79) u91 91),(R (R Z1631 u31 31) u64 64),(R (R Z2748 u119 119) u125 125),Z4073⟩,⟨Z793,(R (R Z1979 u47 47) u55 55),(R u63 (R u59 Z3029 59) 63),Z793⟩,⟨(R u18 Z1083 18),(R u98 Z2161 98),Z3582,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z1179 u95 95) u119 119),Z2228,Z3680⟩,⟨Z384,(R Z1418 u27 27),(R u111 Z2463 111),Z3924⟩,⟨(R u45 Z628 45),(R Z1793 u97 97),(R Z2802 u114 114),Z4140⟩,⟨(R u82 Z907 82),Z2034,(R (R (R Z3201 u30 30) u61 61) u64 64),(R u82 Z907 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1211,Z2258,Z3758⟩,⟨(R u1 Z426 1),(R (R Z1473 u31 31) u61 61),Z2630,Z3959⟩,⟨Z704,Z1850,Z2912,Z704⟩,⟨(R u82 Z998 82),Z2060,Z3341,(R u82 Z998 82)⟩⟩,⟨⟨(R Z270 u2 2),Z1230,(R (R (R u45 Z2300 45) u47 47) u61 61),Z3830⟩,⟨(R Z509 u66 66),(R u94 Z1541 94),Z2693,(R (R Z4049 u27 27) u91 91)⟩,⟨(R u15 Z779 15),(R u98 Z1932 98),Z2995,(R u15 Z779 15)⟩,⟨Z1057,(R u34 Z2125 34),Z3493,Z1057⟩⟩,⟨⟨(R u15 Z315 15),(R u18 Z1308 18),Z2375,Z3895⟩,⟨Z596,(R (R Z1657 u95 95) u128 128),Z2753,Z4078⟩,⟨Z815,Z1988,Z3071,Z815⟩,⟨(R u94 (R u82 Z1107 82) 94),(R u59 Z2173 59),Z3596,(R u94 (R u82 Z1107 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u94 (R u82 Z1119 82) 94),(R Z2192 u47 47),Z3618⟩,⟨Z332,(R u94 (R u82 Z1325 82) 94),(R u127 (R u111 Z2414 111) 127),Z3903⟩,⟨Z611,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R Z2776 u50 50),Z4112⟩,⟨Z820,(R Z2007 u119 119),Z3111,Z820⟩⟩,⟨⟨Z139,Z1187,Z2236,Z3690⟩,⟨Z397,Z1438,(R Z2487 u128 128),Z3936⟩,⟨(R u45 Z638 45),(R u34 Z1802 34),(R (R Z2881 u55 55) u64 64),Z4160⟩,⟨Z949,Z2046,(R (R Z3224 u125 125) u128 128),Z949⟩⟩,⟨⟨(R u65 Z221 65),Z1216,Z2266,Z3764⟩,⟨(R u65 Z443 65),(R u94 Z1528 94),(R (R Z2646 u119 119) u123 123),Z4030⟩,⟨Z715,(R Z1875 u33 33),Z2947,Z715⟩,⟨(R u82 Z1009 82),(R u45 Z2065 45),Z3451,(R u82 Z1009 82)⟩⟩,⟨⟨Z289,Z1268,(R u45 Z2332 45),Z3854⟩,⟨(R u15 Z519 15),(R u94 Z1548 94),(R (R Z2721 u55 55) u61 61),Z4060⟩,⟨(R u15 Z784 15),(R u98 Z1943 98),Z3004,(R u15 Z784 15)⟩,⟨Z1069,(R u98 Z2148 98),Z3536,Z1069⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1132,(R u111 Z2203 111),Z3633⟩,⟨Z345,(R u94 (R u82 Z1332 82) 94),Z2435,Z3912⟩,⟨Z615,(R Z1769 u33 33),Z2787,Z4121⟩,⟨(R Z825 u79 79),Z2017,(R (R Z3119 u123 123) u128 128),(R Z825 u79 79)⟩⟩,⟨⟨Z177,Z1192,Z2250,Z3724⟩,⟨Z403,(R Z1442 u91 91),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3945⟩,⟨(R (R Z667 u79 79) u109 109),(R u98 Z1828 98),Z2901,Z4167⟩,⟨(R (R Z964 u81 81) u91 91),Z2053,Z3324,(R (R Z964 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z231 65),Z1223,Z2271,Z3806⟩,⟨(R u65 Z450 65),(R u94 Z1533 94),Z2679,(R (R Z4039 u27 27) u91 91)⟩,⟨(R u15 Z735 15),(R (R Z1900 u97 97) u109 109),(R (R Z2960 u123 123) u125 125),(R u15 Z735 15)⟩,⟨Z1021,(R Z2088 u33 33),Z3460,Z1021⟩⟩,⟨⟨(R Z298 u66 66),(R (R Z1285 u81 81) u91 91),Z2345,Z3873⟩,⟨(R (R Z559 u79 79) u91 91),(R (R (R Z1628 u30 30) u31 31) u64 64),Z2733,Z4067⟩,⟨Z790,(R u98 Z1950 98),(R u63 (R u59 Z3019 59) 63),Z790⟩,⟨(R Z1074 u81 81),(R u98 Z2157 98),Z3543,(R Z1074 u81 81)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R (R Z1155 u31 31) u55 55),(R Z2220 u123 123),Z3644⟩,⟨(R Z352 u79 79),Z1407,(R (R Z2460 u47 47) u64 64),Z3917⟩,⟨(R u15 Z620 15),Z1781,Z2794,Z4136⟩,⟨(R u18 Z894 18),Z2025,(R (R Z3198 u61 61) u64 64),(R u18 Z894 18)⟩⟩,⟨⟨Z187,Z1202,Z2255,Z3739⟩,⟨(R u1 Z420 1),(R (R (R Z1469 u30 30) u31 31) u61 61),(R u59 Z2602 59),Z3952⟩,⟨(R Z695 u30 30),(R u98 Z1839 98),(R (R Z2909 u119 119) u128 128),(R Z695 u30 30)⟩,⟨Z970,Z2057,Z3335,Z970⟩⟩,⟨⟨(R u65 Z238 65),Z1227,(R (R (R u45 Z2297 45) u47 47) u61 61),Z3826⟩,⟨Z488,(R u94 Z1538 94),Z2690,(R (R Z4046 u27 27) u91 91)⟩,⟨(R (R (R u15 Z750 15) u31 31) u47 47),(R u34 Z1906 34),(R Z2989 u50 50),(R (R (R u15 Z750 15) u31 31) u47 47)⟩,⟨Z1051,(R (R Z2112 u97 97) u109 109),Z3467,Z1051⟩⟩,⟨⟨(R u15 Z309 15),(R u18 Z1297 18),Z2370,Z3878⟩,⟨Z565,(R u94 Z1643 94),(R (R Z2750 u119 119) u125 125),Z4074⟩,⟨Z795,(R (R Z1982 u47 47) u55 55),(R u63 (R u59 Z3030 59) 63),Z795⟩,⟨(R u18 Z1089 18),(R u98 Z2163 98),Z3589,(R u18 Z1089 18)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z1180 u95 95) u119 119),Z2229,Z3682⟩,⟨Z386,Z1432,(R u111 Z2465 111),Z3925⟩,⟨(R u45 (R u15 Z631 15) 45),(R Z1794 u97 97),(R Z2804 u114 114),Z4155⟩,⟨(R u82 Z910 82),Z2040,Z3220,(R u82 Z910 82)⟩⟩,⟨⟨Z194,Z1212,Z2259,Z3759⟩,⟨(R u65 Z434 65),(R u94 Z1478 94),Z2636,Z3960⟩,⟨(R u94 Z707 94),Z1852,(R u59 Z2915 59),(R u94 Z707 94)⟩,⟨(R u82 Z999 82),Z2061,Z3375,(R u82 Z999 82)⟩⟩,⟨⟨Z276,Z1231,(R (R (R u45 Z2302 45) u47 47) u61 61),Z3831⟩,⟨(R Z510 u66 66),(R u94 Z1542 94),(R Z2696 u114 114),Z4050⟩,⟨(R u15 Z780 15),(R u98 Z1936 98),Z2997,(R u15 Z780 15)⟩,⟨Z1058,(R u34 Z2131 34),Z3495,Z1058⟩⟩,⟨⟨(R u15 Z317 15),(R u82 Z1316 82),(R Z2376 u109 109),Z3896⟩,⟨Z597,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2755,Z4103⟩,⟨Z816,(R u111 Z1989 111),(R u59 Z3074 59),Z816⟩,⟨(R u82 Z1109 82),(R u59 Z2180 59),Z3613,(R u82 Z1109 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u94 (R u82 Z1120 82) 94),(R u111 Z2197 111),Z3619⟩,⟨Z333,(R u82 Z1328 82),(R u127 (R u111 Z2416 111) 127),Z3906⟩,⟨Z612,Z1746,Z2781,Z4113⟩,⟨Z821,Z2011,Z3112,Z821⟩⟩,⟨⟨Z141,Z1189,Z2240,Z3697⟩,⟨Z400,Z1439,Z2488,Z3938⟩,⟨Z650,(R u34 Z1810 34),(R (R Z2883 u55 55) u64 64),Z4161⟩,⟨Z950,Z2047,Z3317,Z950⟩⟩,⟨⟨(R u65 Z225 65),Z1217,Z2267,Z3765⟩,⟨(R u65 Z446 65),(R u94 Z1529 94),Z2647,(R (R Z4034 u27 27) u91 91)⟩,⟨(R u94 Z716 94),Z1881,Z2948,(R u94 Z716 94)⟩,⟨(R u82 Z1010 82),(R u45 Z2076 45),Z3452,(R u82 Z1010 82)⟩⟩,⟨⟨Z293,Z1271,(R u45 Z2333 45),Z3856⟩,⟨(R Z536 u27 27),(R u94 Z1551 94),(R (R Z2722 u55 55) u61 61),Z4061⟩,⟨(R u15 Z785 15),(R u98 Z1944 98),Z3007,(R u15 Z785 15)⟩,⟨(R Z1070 u81 81),(R u98 Z2151 98),Z3538,(R Z1070 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R (R Z1151 u31 31) u55 55),(R u111 Z2207 111),Z3635⟩,⟨(R Z348 u79 79),(R u82 Z1334 82),(R (R Z2456 u47 47) u64 64),Z3913⟩,⟨Z616,(R Z1770 u33 33),Z2788,Z4122⟩,⟨(R Z826 u79 79),Z2019,(R (R Z3120 u123 123) u128 128),(R Z826 u79 79)⟩⟩,⟨⟨Z184,Z1196,Z2252,Z3733⟩,⟨Z404,(R Z1443 u91 91),(R (R (R Z2538 u81 81) u97 97) u114 114),Z3946⟩,⟨(R (R Z668 u79 79) u109 109),(R u98 Z1836 98),Z2904,(R (R Z668 u79 79) u109 109)⟩,⟨(R (R Z965 u81 81) u91 91),Z2054,Z3325,(R (R Z965 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z232 65),Z1224,Z2275,Z3808⟩,⟨(R u65 Z452 65),(R u94 Z1534 94),Z2680,(R (R Z4041 u27 27) u91 91)⟩,⟨(R (R (R u15 Z747 15) u31 31) u47 47),(R (R Z1903 u97 97) u109 109),(R (R Z2961 u123 123) u125 125),(R (R (R u15 Z747 15) u31 31) u47 47)⟩,⟨Z1023,Z2093,Z3462,Z1023⟩⟩,⟨⟨(R Z299 u66 66),Z1288,Z2367,Z3874⟩,⟨(R (R Z561 u79 79) u91 91),(R (R (R Z1629 u30 30) u31 31) u64 64),Z2736,Z4068⟩,⟨Z791,Z1955,(R u63 (R u59 Z3023 59) 63),Z791⟩,⟨Z1076,(R u98 Z2158 98),Z3545,Z1076⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1156,Z2223,Z3651⟩,⟨Z353,Z1412,(R Z2461 u64 64),Z3918⟩,⟨(R u15 Z621 15),Z1789,Z2795,Z4137⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),Z2028,(R (R (R Z3199 u30 30) u61 61) u64 64),(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R Z188 u66 66),Z1208,Z2256,Z3741⟩,⟨(R u1 Z421 1),(R (R (R Z1470 u30 30) u31 31) u61 61),Z2623,Z3956⟩,⟨(R Z697 u30 30),(R u98 Z1840 98),(R (R Z2910 u119 119) u128 128),(R Z697 u30 30)⟩,⟨(R u18 Z981 18),Z2058,Z3337,(R u18 Z981 18)⟩⟩,⟨⟨(R u65 Z239 65),Z1228,(R (R u45 Z2298 45) u47 47),Z3827⟩,⟨Z497,(R u94 Z1539 94),Z2691,(R (R Z4047 u27 27) u91 91)⟩,⟨Z777,(R u34 Z1917 34),Z2992,Z777⟩,⟨Z1052,(R (R Z2116 u97 97) u109 109),Z3488,Z1052⟩⟩,⟨⟨Z310,(R u18 Z1302 18),Z2371,Z3879⟩,⟨Z568,(R u94 Z1646 94),(R Z2751 u125 125),Z4075⟩,⟨Z796,(R (R Z1983 u47 47) u55 55),(R u63 (R u59 Z3035 59) 63),Z796⟩,⟨(R u18 Z1095 18),Z2166,Z3591,(R u18 Z1095 18)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z1181 u95 95) u119 119),Z2230,Z3684⟩,⟨Z388,Z1433,(R u111 Z2466 111),Z3928⟩,⟨(R u45 (R u15 Z633 15) 45),(R Z1795 u97 97),(R Z2805 u114 114),Z4156⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),Z2041,(R u94 Z3221 94),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨(R u1 Z195 1),Z1213,Z2261,Z3761⟩,⟨(R u65 Z437 65),(R u94 Z1481 94),(R (R Z2641 u119 119) u123 123),(R (R Z4017 u27 27) u91 91)⟩,⟨(R u94 Z709 94),(R u45 Z1854 45),Z2922,(R u94 Z709 94)⟩,⟨(R u82 Z1000 82),Z2062,Z3395,(R u82 Z1000 82)⟩⟩,⟨⟨Z283,Z1234,Z2329,Z3832⟩,⟨Z512,(R u94 Z1545 94),(R Z2697 u114 114),Z4053⟩,⟨(R u15 Z781 15),(R u98 Z1937 98),Z2998,(R u15 Z781 15)⟩,⟨Z1063,(R u34 Z2132 34),Z3496,Z1063⟩⟩,⟨⟨(R u15 Z320 15),(R u94 (R u82 Z1319 82) 94),(R Z2377 u109 109),Z3900⟩,⟨Z606,(R u98 Z1735 98),Z2761,Z4105⟩,⟨Z817,(R u111 Z1993 111),(R u59 Z3075 59),Z817⟩,⟨(R u94 (R u82 Z1113 82) 94),(R u59 Z2184 59),Z3614,(R u94 (R u82 Z1113 82) 94)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u82 Z1121 82),Z2198,Z3620⟩,⟨Z336,(R u82 Z1329 82),(R u127 (R u111 Z2425 111) 127),Z3907⟩,⟨Z613,Z1763,Z2782,Z4118⟩,⟨Z822,Z2013,Z3113,Z822⟩⟩,⟨⟨Z172,Z1190,Z2241,Z3703⟩,⟨Z401,Z1440,(R (R (R Z2512 u17 17) u33 33) u50 50),Z3939⟩,⟨Z652,(R u98 Z1826 98),(R (R Z2884 u55 55) u64 64),Z4163⟩,⟨Z953,Z2051,Z3318,Z953⟩⟩,⟨⟨(R u65 Z226 65),Z1218,Z2268,Z3801⟩,⟨(R u65 Z447 65),(R u94 Z1530 94),Z2652,(R (R Z4035 u27 27) u91 91)⟩,⟨(R u94 Z717 94),Z1882,Z2958,(R u94 Z717 94)⟩,⟨(R u82 Z1011 82),(R u45 Z2077 45),Z3456,(R u82 Z1011 82)⟩⟩,⟨⟨(R Z294 u66 66),Z1280,(R u45 Z2335 45),Z3866⟩,⟨Z542,(R u94 Z1552 94),(R (R Z2724 u55 55) u61 61),Z4063⟩,⟨(R u15 Z786 15),(R u98 Z1948 98),(R Z3016 u114 114),(R u15 Z786 15)⟩,⟨(R Z1071 u81 81),(R u98 Z2152 98),Z3540,(R Z1071 u81 81)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R (R Z1153 u31 31) u55 55),(R u111 Z2209 111),Z3639⟩,⟨(R Z350 u79 79),Z1394,(R (R Z2458 u47 47) u64 64),Z3914⟩,⟨Z617,Z1778,Z2789,Z4123⟩,⟨(R Z827 u79 79),Z2020,(R (R Z3122 u123 123) u128 128),(R Z827 u79 79)⟩⟩,⟨⟨Z185,Z1197,Z2253,Z3735⟩,⟨Z405,(R Z1445 u91 91),(R (R (R Z2539 u81 81) u97 97) u114 114),Z3949⟩,⟨(R (R Z670 u79 79) u109 109),(R u98 Z1837 98),(R (R Z2906 u119 119) u128 128),(R (R Z670 u79 79) u109 109)⟩,⟨(R (R Z967 u81 81) u91 91),Z2055,Z3327,(R (R Z967 u81 81) u91 91)⟩⟩,⟨⟨(R u65 Z233 65),Z1225,(R u45 Z2281 45),Z3809⟩,⟨Z455,(R u94 Z1535 94),Z2681,(R (R Z4044 u27 27) u91 91)⟩,⟨(R (R (R u15 Z748 15) u31 31) u47 47),(R (R Z1904 u97 97) u109 109),(R (R Z2964 u123 123) u125 125),(R (R (R u15 Z748 15) u31 31) u47 47)⟩,⟨Z1038,Z2100,Z3464,Z1038⟩⟩,⟨⟨Z300,(R u18 Z1290 18),Z2368,Z3875⟩,⟨(R (R Z563 u79 79) u91 91),(R (R (R Z1630 u30 30) u31 31) u64 64),(R (R Z2747 u119 119) u125 125),Z4070⟩,⟨Z792,Z1958,(R u63 (R u59 Z3024 59) 63),Z792⟩,⟨(R u18 Z1077 18),(R u98 Z2160 98),Z3553,(R u18 Z1077 18)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R (R Z1177 u95 95) u119 119),Z2224,Z3665⟩,⟨Z378,Z1413,(R u111 Z2462 111),(R (R Z3923 u27 27) u91 91)⟩,⟨(R u45 (R u15 Z622 15) 45),Z1792,(R Z2801 u114 114),Z4139⟩,⟨(R u82 Z906 82),Z2031,(R (R (R Z3200 u30 30) u61 61) u64 64),(R u82 Z906 82)⟩⟩,⟨⟨(R Z190 u66 66),Z1210,Z2257,Z3756⟩,⟨(R u1 Z423 1),(R (R (R Z1471 u30 30) u31 31) u61 61),Z2624,Z3957⟩,⟨Z702,(R u98 Z1841 98),(R Z2911 u128 128),Z702⟩,⟨(R u82 Z997 82),Z2059,Z3339,(R u82 Z997 82)⟩⟩,⟨⟨Z244,Z1229,(R (R (R u45 Z2299 45) u47 47) u61 61),Z3829⟩,⟨Z498,(R u94 Z1540 94),Z2692,(R (R Z4048 u27 27) u91 91)⟩,⟨(R u15 Z778 15),(R u34 Z1918 34),Z2994,(R u15 Z778 15)⟩,⟨Z1053,(R u34 Z2119 34),Z3489,Z1053⟩⟩,⟨⟨(R u15 Z314 15),(R u18 Z1303 18),Z2374,Z3881⟩,⟨Z575,Z1649,(R (R Z2752 u119 119) u125 125),Z4077⟩,⟨Z814,(R (R Z1984 u47 47) u55 55),(R u59 (R Z3042 u27 27) 59),Z814⟩,⟨(R u82 Z1103 82),Z2170,Z3595,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1182,Z2233,Z3686⟩,⟨Z394,Z1436,(R u111 Z2468 111),Z3931⟩,⟨(R u45 (R u15 Z634 15) 45),(R Z1798 u97 97),Z2859,Z4157⟩,⟨Z917,Z2043,(R u94 Z3222 94),Z917⟩⟩,⟨⟨(R u1 Z205 1),Z1214,Z2262,Z3762⟩,⟨(R u65 Z440 65),(R (R Z1499 u95 95) u125 125),(R (R Z2642 u119 119) u123 123),Z4019⟩,⟨(R u94 Z711 94),(R u45 Z1866 45),(R u59 Z2928 59),(R u94 Z711 94)⟩,⟨(R u82 Z1007 82),Z2063,Z3399,(R u82 Z1007 82)⟩⟩,⟨⟨Z287,Z1235,(R u45 Z2330 45),Z3848⟩,⟨(R u15 Z513 15),(R u94 Z1546 94),(R Z2699 u114 114),Z4054⟩,⟨(R u15 Z782 15),(R u98 Z1938 98),Z3001,(R u15 Z782 15)⟩,⟨Z1064,(R u34 Z2137 34),Z3500,Z1064⟩⟩,⟨⟨Z329,(R u82 Z1322 82),(R Z2378 u109 109),(R (R Z3901 u27 27) u91 91)⟩,⟨Z608,(R u98 Z1736 98),Z2762,Z4109⟩,⟨Z818,(R u111 Z1999 111),(R u59 Z3081 59),Z818⟩,⟨(R u82 Z1114 82),(R u59 Z2186 59),Z3615,(R u82 Z1114 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
