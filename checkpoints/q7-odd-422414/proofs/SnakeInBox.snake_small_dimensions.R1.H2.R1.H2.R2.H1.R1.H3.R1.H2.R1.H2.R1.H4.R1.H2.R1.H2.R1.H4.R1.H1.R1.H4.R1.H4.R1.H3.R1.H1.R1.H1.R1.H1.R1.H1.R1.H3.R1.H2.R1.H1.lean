import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1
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
private def s2577123 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 11879702699) (lf 67626206978123) (lf 100066027552796)) (node (lf 927837190414786698) (lf 828762948696850582) (lf 66527500754985) (lf 126456051843126)) (node (lf 7969714099905612644488) (lf 1630403) (lf 1135041812513980628) (lf 14362083414)) (node (lf 10773348927599370633250) (lf 13893198023) (lf 3178789) (lf 10773348927599370633250))) (node (node (lf 10134610055) (lf 106114751783081) (lf 139103053652125) (lf 12214255651)) (node (lf 10403094675) (lf 106115288719541) (lf 1941613) (lf 131953878499386)) (node (lf 102265051635850) (lf 56630687948871) (lf 66528440295513) (lf 16912449626)) (node (lf 96218610196615) (lf 1728595) (lf 3318163) (lf 96218610196615))) (node (node (lf 10403029131) (lf 92487031319405306755432466) (lf 53332287299617) (lf 16107462768)) (node (lf 1677910035) (lf 549472143847800858) (lf 1925351) (lf 12885884992)) (node (lf 51679194202134) (lf 15638012103) (lf 2072701) (lf 1876088)) (node (lf 15637815465) (lf 14564368533) (lf 13087408144) (lf 15637815465))) (node (node (lf 918828891648401546) (lf 12416622771) (lf 1876195) (lf 15369355310)) (node (lf 963853893275631750) (lf 35738221912093) (lf 1990771) (lf 16241279043)) (node (lf 53330676293661) (lf 14832738507) (lf 8658067577) (lf 16912449656)) (node (lf 8633913990596238000266) (lf 118761685827734) (lf 102264782405656) (lf 8633913990596238000266)))) (node (node (node (lf 1597575) (lf 1450033) (lf 4501428942933745811482) (lf 113260167282716)) (node (lf 44533509529617) (lf 101167352037526) (lf 1080992019110461640) (lf 12214796342)) (node (lf 7969822190145161560200) (lf 11953940565911115726914) (lf 8121147507) (lf 131955757547606)) (node (lf 1417385) (lf 53331750412361) (lf 3326245) (lf 1417385))) (node (node (lf 13355901063) (lf 132504104607917) (lf 138553297830044) (lf 12886237248)) (node (lf 14161207443) (lf 101717107875993) (lf 139104396091627) (lf 12885450816)) (node (lf 86322065875085) (lf 118210990497927) (lf 4722911483303528431672) (lf 16107044960)) (node (lf 127005875364007) (lf 118211795902611) (lf 3309929) (lf 127005875364007))) (node (node (lf 11476787339) (lf 102816485367955) (lf 4722803383716452892704) (lf 1335416)) (node (lf 47832447000599) (lf 12550815914) (lf 1892527) (lf 14362894422)) (node (lf 1318945) (lf 14564270217) (lf 4722929499900524331068) (lf 133056342933606)) (node (lf 1400875) (lf 1761367) (lf 9664462864) (lf 1400875))) (node (node (lf 5301739535) (lf 16443187381) (lf 1892455) (lf 133052584837166)) (node (lf 1253401) (lf 576496490458251296) (lf 133605898215603) (lf 16913031292)) (node (lf 106113677893785) (lf 15906513101) (lf 8658034801) (lf 106113677893785)) (node (lf 15906218155) (lf 53332287348761) (lf 117657945423896) (lf 15906218155)))) (node (node (node (lf 1335443) (lf 62125695688745) (lf 53332555817037) (lf 15369207836)) (node (lf 6493974569610265067656) (lf 35737953558553) (lf 549498535348551754) (lf 13087752250)) (node (lf 50031738724379) (lf 1679561) (lf 7986896999) (lf 786522)) (node (lf 1876141) (lf 62128917192777) (lf 3350935) (lf 1876141))) (node (node (lf 92919001325703) (lf 132503030800529) (lf 794719) (lf 14362632278)) (node (lf 7748434236364146507923) (lf 864792845361676440) (lf 139104396091597) (lf 12885639232)) (node (lf 720662262378037388) (lf 8486466157489772093634) (lf 8389615707) (lf 15435874405)) (node (lf 8486322024707295297670) (lf 6241853525) (lf 3219847) (lf 8486322024707295297670))) (node (node (lf 7453250302387237781643) (lf 133602945163411) (lf 106994141370980030466244642) (lf 105564793733166)) (node (lf 100615582834835) (lf 102816283967642) (lf 576522881959002160) (lf 1597536)) (node (lf 6509830173) (lf 113813212455051) (lf 16980541660) (lf 133056611369066)) (node (lf 102816082665643) (lf 4353854988144777674774) (lf 131951059927056) (lf 102816082665643))) (node (node (lf 3154239495) (lf 531455546046693414) (lf 531481937547378726) (lf 105565330604086)) (node (lf 88520954929289) (lf 12953518256) (lf 1099011914909499570) (lf 15369617486)) (node (lf 319523) (lf 8707854109071898132620) (lf 8657969217) (lf 319523)) (node (lf 1062946280693907596) (lf 66526963769417) (lf 126454038577176) (lf 1062946280693907596)))) (node (node (node (lf 4764852231) (lf 62126769446953) (lf 68725987057749) (lf 133051376877596)) (node (lf 7674638256168252850312) (lf 35737953542169) (lf 15906726059) (lf 12483035194)) (node (lf 102814874558611) (lf 1876173) (lf 7986798647) (lf 15704342618)) (node (lf 56628540153895) (lf 132505178595473) (lf 3342661) (lf 56628540153895))) (node (node (lf 900812294115631238) (lf 8855301943827497320592) (lf 6376054863) (lf 15435874339)) (node (lf 117108525703317) (lf 67623924949019) (lf 1974507) (lf 126456722931776)) (node (lf 990878240020267148) (lf 1646665) (lf 8255332411) (lf 16108003440)) (node (lf 12416524455) (lf 16443416787) (lf 95667175669776) (lf 12416524455))) (node (node (lf 112710479093899) (lf 8929061900174174208146) (lf 8929278099347788546210) (lf 117659421818926)) (node (lf 118209782161559) (lf 68723570860085) (lf 16175177937) (lf 15704342595)) (node (lf 4362346513) (lf 1053954476615417994) (lf 1056887) (lf 16107110512)) (node (lf 102816082649227) (lf 118211661586583) (lf 85772107743256) (lf 102816082649227))) (node (node (lf 113809185431691) (lf 101717107957927) (lf 15504007335) (lf 117659958689846)) (node (lf 119307280490633) (lf 581699) (lf 68727597867061) (lf 133054732320846)) (node (lf 1368227) (lf 423382350740111374) (lf 3285391) (lf 1368227)) (node (lf 26391433527310) (lf 119311441764505) (lf 10201530392) (lf 26391433527310))))) (node (node (node (node (lf 1138823) (lf 11745452199) (lf 67626206978075) (lf 102265050841116)) (node (lf 927837190414786694) (lf 101167352135846) (lf 66528037642313) (lf 128655075131446)) (node (lf 7969822190145161576596) (lf 1663171) (lf 1135041812513980596) (lf 15369683030)) (node (lf 1384611) (lf 13893165199) (lf 3195173) (lf 1384611))) (node (node (lf 11208351879) (lf 97318524493969) (lf 138553297895628) (lf 12215148598)) (node (lf 12013707411) (lf 101717107974297) (lf 68727060930667) (lf 133053390143546)) (node (lf 102264984453258) (lf 98531217821732469624815622) (lf 66528440164409) (lf 1876064)) (node (lf 100616656707719) (lf 63228026216531) (lf 3260771) (lf 100616656707719))) (node (node (lf 11476770955) (lf 102816619602099) (lf 4722803383716721393744) (lf 16241279011)) (node (lf 1677910023) (lf 549471593488007194) (lf 1925327) (lf 138551351017536)) (node (lf 51679194202126) (lf 13490512009) (lf 4722929499901061333084) (lf 16913309820)) (node (lf 12416524425) (lf 16443482325) (lf 113259361976336) (lf 12416524425))) (node (node (lf 918828892453707914) (lf 12148170901) (lf 1908965) (lf 126455514972206)) (node (lf 963870386017198226) (lf 1581121) (lf 134706483716307) (lf 16241942642)) (node (lf 53328528744465) (lf 15906480331) (lf 8658067569) (lf 53328528744465)) (node (lf 7315234859) (lf 118211594469526) (lf 105563317338136) (lf 7315234859)))) (node (node (node (lf 1204363) (lf 35737416622125) (lf 4501428942383386017818) (lf 117658213859356)) (node (lf 97316511015053) (lf 100617260679318) (lf 1049465172316979368) (lf 138550679928886)) (node (lf 1269787) (lf 1646787) (lf 8121147495) (lf 133055269191766)) (node (lf 1482921) (lf 62128917192783) (lf 3211559) (lf 1482921))) (node (node (lf 13356032135) (lf 132503030833297) (lf 6510338139) (lf 1597603)) (node (lf 12013756563) (lf 106115288703129) (lf 139104127639757) (lf 13087801408)) (node (lf 121506572230805) (lf 127008023109831) (lf 4722911483302723125304) (lf 16241279072)) (node (lf 127005875298439) (lf 133605092909203) (lf 3285391) (lf 127005875298439))) (node (node (lf 13624270987) (lf 133603213615283) (lf 1859683) (lf 16912769148)) (node (lf 3691175955) (lf 12550815898) (lf 1695919) (lf 737347)) (node (lf 2214830105) (lf 8560262142083443769480) (lf 139104664527069) (lf 15436021862)) (node (lf 58827026571307) (lf 65426915254295) (lf 15369109520) (lf 58827026571307))) (node (node (lf 43433863553039) (lf 1098979476296319124) (lf 65427989127267) (lf 11677925422)) (node (lf 84122774184073) (lf 576496490189815840) (lf 134156727894226) (lf 117661569302606)) (node (lf 106113677893777) (lf 14027432077) (lf 8658034785) (lf 106113677893777)) (node (lf 11879686285) (lf 66526426882073) (lf 10201284632) (lf 11879686285)))) (node (node (node (lf 1597587) (lf 35737416622097) (lf 68725987057755) (lf 126454307012636)) (node (lf 7674566190327676371080) (lf 66524816023607) (lf 549498535348551722) (lf 113262180548666)) (node (lf 6107127827) (lf 1745097) (lf 7986896983) (lf 827482)) (node (lf 1876149) (lf 62128917192721) (lf 3178821) (lf 1876149))) (node (node (lf 110511187370119) (lf 132504104607889) (lf 6376087639) (lf 1335386)) (node (lf 86321931657363) (lf 1531963) (lf 139104396091565) (lf 12885688384)) (node (lf 8117288054694580748428) (lf 7896134315035445444742) (lf 8389615675) (lf 15436914790)) (node (lf 3288670247) (lf 7852466261) (lf 83572547584016) (lf 3288670247))) (node (node (lf 86321394720907) (lf 133603213598867) (lf 133606435250403) (lf 11677491246)) (node (lf 118207768879251) (lf 35738222026805) (lf 576522881958805552) (lf 1876163)) (node (lf 2214797329) (lf 129206375243915) (lf 16980476124) (lf 15704457322)) (node (lf 102815948431499) (lf 119311441748167) (lf 133050571571216) (lf 102815948431499))) (node (node (lf 5301723143) (lf 531455546046693398) (lf 531481937547149350) (lf 12214362166)) (node (lf 101715631349911) (lf 12953518240) (lf 133605831098546) (lf 126457662455886)) (node (lf 352291) (lf 1695823) (lf 8657838145) (lf 352291)) (node (lf 1433647) (lf 53332287234073) (lf 128653061865496) (lf 1433647)))) (node (node (node (lf 10134560903) (lf 62126769446929) (lf 68725987057741) (lf 10469965852)) (node (lf 7674638256168252833928) (lf 66524816023605) (lf 130307900334251) (lf 15369453626)) (node (lf 102814874558603) (lf 1876181) (lf 7986667575) (lf 16107044954)) (node (lf 56628540203047) (lf 132505178579089) (lf 3211591) (lf 56628540203047))) (node (node (lf 900812294652502150) (lf 8855301943827497287824) (lf 778327) (lf 15436374118)) (node (lf 954862087250813074) (lf 67623924883483) (lf 1974503) (lf 128655746220096)) (node (lf 990879889489035404) (lf 7047159881) (lf 8255266907) (lf 16241279077)) (node (lf 11342766217) (lf 14295916693) (lf 100065222246416) (lf 11342766217))) (node (node (lf 95118293082253) (lf 8929061901273685835922) (lf 827491) (lf 11677679662)) (node (lf 118209782145171) (lf 68723570860077) (lf 16175177905) (lf 15705071722)) (node (lf 6509830161) (lf 1053955576127045770) (lf 1007735) (lf 138554572243056)) (node (lf 129205167055019) (lf 118761685926086) (lf 10939990040) (lf 129205167055019))) (node (node (lf 96216999387271) (lf 101717107957911) (lf 15503777959) (lf 12214550582)) (node (lf 119309428007061) (lf 614467) (lf 112434528969722038816768052) (lf 13825409102)) (node (lf 1400995) (lf 423381800648753166) (lf 3293443) (lf 1400995)) (node (lf 26391433494542) (lf 119311441666201) (lf 138548666662936) (lf 26391433494542))))) (node (node (node (node (lf 1204359) (lf 11745452175) (lf 4501428942933745877066) (lf 105563585773596)) (node (lf 927837190347636870) (lf 101167352135830) (lf 66528037642281) (lf 131953610063926)) (node (lf 7969822186296669536392) (lf 1728707) (lf 1103514964915290292) (lf 126458199326806)) (node (lf 1417379) (lf 936862535504150670) (lf 3260709) (lf 1417379))) (node (node (lf 13355835527) (lf 132504104607919) (lf 121510263619740) (lf 12483584058)) (node (lf 10403111059) (lf 106115288719529) (lf 62129722712141) (lf 12483231802)) (node (lf 1286173) (lf 118211393167559) (lf 66528305946681) (lf 15435874400)) (node (lf 127005875314855) (lf 102158438002440724053245970) (lf 3309923) (lf 127005875314855))) (node (node (lf 13624254603) (lf 100617462112403) (lf 4722803383716721393696) (lf 16241680498)) (node (lf 3691192343) (lf 102816351084699) (lf 1925295) (lf 13825065027)) (node (lf 51679194169358) (lf 14564335817) (lf 4722929499901061333052) (lf 128658296356966)) (node (lf 15637881001) (lf 14832803989) (lf 117657408552976) (lf 15637881001))) (node (node (lf 1171471) (lf 16443154611) (lf 1941733) (lf 128654538260526)) (node (lf 963870386017198214) (lf 576496490458316848) (lf 134706483716275) (lf 983107)) (node (lf 53330676293657) (lf 13758980237) (lf 8658067553) (lf 53330676293657)) (node (lf 11879686315) (lf 1777753) (lf 13087473688) (lf 11879686315)))) (node (node (node (lf 1335435) (lf 62125695688749) (lf 1810525) (lf 10469720092)) (node (lf 97316510998665) (lf 1515577) (lf 1080992018976014504) (lf 105565599039546)) (node (lf 3959660571) (lf 1679555) (lf 8121147479) (lf 14362280022)) (node (lf 1876137) (lf 53331750412305) (lf 3277107) (lf 1876137))) (node (node (lf 7305658333200028598407) (lf 106114751733905) (lf 6510338135) (lf 13825064995)) (node (lf 14161240211) (lf 106115288604825) (lf 139104127639725) (lf 113262583201856)) (node (lf 121506572230797) (lf 118211393151111) (lf 8389615731) (lf 983136)) (node (lf 6715398561535624495238) (lf 963886882651390098) (lf 3309941) (lf 6715398561535624495238))) (node (node (lf 11476885643) (lf 102816619585683) (lf 63229100089443) (lf 100067235512366)) (node (lf 3691175943) (lf 12550750362) (lf 1080992568866095278) (lf 1597530)) (node (lf 2214830097) (lf 1663051) (lf 139104597410012) (lf 138553901154406)) (node (lf 58827831894059) (lf 4353854988144777773126) (lf 126453501706256) (lf 58827831894059))) (node (node (lf 3154239499) (lf 1499191) (lf 65427989127207) (lf 138550143057966)) (node (lf 101715094462613) (lf 106115288670369) (lf 134156727894194) (lf 13825163342)) (node (lf 106113677861009) (lf 15906611405) (lf 8658034753) (lf 106113677861009)) (node (lf 15906250925) (lf 66526963769429) (lf 10201333784) (lf 15906250925)))) (node (node (node (lf 873787397950750854) (lf 62126769446959) (lf 53332555816989) (lf 128653330300956)) (node (lf 7674638247921714299016) (lf 66524279136297) (lf 549498535348355114) (lf 117660227125306)) (node (lf 6107127819) (lf 1876169) (lf 7986896951) (lf 1876058)) (node (lf 1026919682631073954) (lf 114912858316945) (lf 3195205) (lf 1026919682631073954))) (node (node (lf 92919001391241) (lf 8855301943827497320616) (lf 6376087631) (lf 1335392)) (node (lf 117108257235091) (lf 67624059232299) (lf 139104127393965) (lf 12885729344)) (node (lf 990879889489084564) (lf 8486430125394151096454) (lf 8255332459) (lf 15705350250)) (node (lf 7046897705) (lf 14564368595) (lf 85771570872336) (lf 7046897705))) (node (node (lf 95117487743115) (lf 6863008549520194945170) (lf 8634112179769926238370) (lf 13087653934)) (node (lf 100615582834823) (lf 35738222026781) (lf 576522881690370096) (lf 15435874371)) (node (lf 4362346521) (lf 129206509461643) (lf 139104597410012) (lf 138554169589866)) (node (lf 129205167038635) (lf 119311441748119) (lf 9664659472) (lf 129205167038635))) (node (node (lf 5301985295) (lf 531455546046595094) (lf 531481387455791142) (lf 13087719478)) (node (lf 101715094462601) (lf 12953452704) (lf 2007157) (lf 128656685744206)) (node (lf 417827) (lf 423382350740144198) (lf 3162371) (lf 417827)) (node (lf 26941189316623) (lf 66526963769369) (lf 131951596797976) (lf 26941189316623)))) (node (node (node (lf 11208302727) (lf 106114751783085) (lf 68725987057693) (lf 138548935098396)) (node (lf 3422740499) (lf 35737953443865) (lf 15772442795) (lf 126456320278586)) (node (lf 85772310036618) (lf 1026937276964864194) (lf 66528440393833) (lf 16241279066)) (node (lf 88859811084653856798556166) (lf 132505178546321) (lf 3342675) (lf 88859811084653856798556166))) (node (node (lf 1138699) (lf 1466419) (lf 778319) (lf 15704809578)) (node (lf 954862087519248530) (lf 549472143847866410) (lf 1974479) (lf 131954281152576)) (node (lf 1812127759) (lf 14027399367) (lf 8255266875) (lf 16242221170)) (node (lf 12416589993) (lf 14832836821) (lf 102264245534736) (lf 12416589993))) (node (node (lf 112710479126669) (lf 3825639475) (lf 860261) (lf 11677728814)) (node (lf 118209782145159) (lf 68723570860061) (lf 132507057856689) (lf 16107044931)) (node (lf 6510092321) (lf 1679437) (lf 1007711) (lf 16241328242)) (node (lf 129205167022219) (lf 972895731106496662) (lf 95667712540696) (lf 129205167022219))) (node (node (lf 113809185431687) (lf 101717107859607) (lf 1044962122311188646) (lf 12214599734)) (node (lf 119309428072601) (lf 680003) (lf 139104664576213) (lf 138552290541646)) (node (lf 1466531) (lf 14027448523) (lf 3326211) (lf 1466531)) (node (lf 25841342136334) (lf 119311240331416) (lf 10940022812) (lf 25841342136334))))) (node (node (node (node (lf 1335431) (lf 792729753094504590) (lf 4501428942933745877018) (lf 13087506460)) (node (lf 44532435656719) (lf 828762948696850582) (lf 108807751456828358694338600) (lf 133053121708086)) (node (lf 7969822190145161576584) (lf 1859779) (lf 1135041811574325428) (lf 128657222615126)) (node (lf 1482915) (lf 1712209) (lf 3309861) (lf 1482915))) (node (node (lf 11208417415) (lf 106114751766673) (lf 138553297895580) (lf 12885426211)) (node (lf 12013723795) (lf 106115288719513) (lf 62129722712109) (lf 138550948364346)) (node (lf 121506840682651) (lf 127008023060679) (lf 4722911483303528562776) (lf 15704342624)) (node (lf 100617059360903) (lf 133605092925651) (lf 3342691) (lf 100617059360903))) (node (node (lf 10403045515) (lf 133602945179827) (lf 4722803383716721328160) (lf 983075)) (node (lf 5838675991) (lf 102816283967642) (lf 1892559) (lf 13826023502)) (node (lf 51678791516174) (lf 15638143177) (lf 4722929499901061201980) (lf 131956831289446)) (node (lf 8560118009301034123400) (lf 9003002018649834406036) (lf 9664413712) (lf 8560118009301034123400))) (node (node (lf 3154255887) (lf 12416622741) (lf 2007269) (lf 131953073193006)) (node (lf 963870385950048390) (lf 576496490458316832) (lf 134706483585203) (lf 1597560)) (node (lf 88521223381137) (lf 14832771277) (lf 8658067521) (lf 88521223381137)) (node (lf 11611234445) (lf 66526963769431) (lf 113259898847256) (lf 11611234445)))) (node (node (node (lf 1597579) (lf 35737416622121) (lf 53332555817045) (lf 10469769244)) (node (lf 114910844559497) (lf 66524279136309) (lf 1925227) (lf 12482797626)) (node (lf 6107144219) (lf 1745091) (lf 8121147447) (lf 138552827412566)) (node (lf 1482925) (lf 62127843434513) (lf 3309875) (lf 1482925))) (node (node (lf 84122371432583) (lf 132504104607913) (lf 6510338127) (lf 13825761358)) (node (lf 14161436819) (lf 833265998702641304) (lf 130307900154029) (lf 117660629778496)) (node (lf 121506572181645) (lf 127008023044231) (lf 8389615723) (lf 16912449632)) (node (lf 8486285992611741450374) (lf 1089987672217763986) (lf 3187075) (lf 8486285992611741450374))) (node (node (lf 13624369291) (lf 133603213631667) (lf 106994141352965631956762658) (lf 102266258800686)) (node (lf 5838921751) (lf 102816283967642) (lf 576522881959002192) (lf 786499)) (node (lf 4362346525) (lf 58829979639883) (lf 16980541676) (lf 131957099724906)) (node (lf 58827026554891) (lf 4353854988144777773078) (lf 128652524994576) (lf 58827026554891))) (node (node (lf 5301723147) (lf 65424767508519) (lf 531481937547378758) (lf 102266795671606)) (node (lf 119307280507029) (lf 106115221553312) (lf 134156727763122) (lf 13825212494)) (node (lf 88521156264080) (lf 14832738445) (lf 8657969249) (lf 88521156264080)) (node (lf 15906218125) (lf 53332287332377) (lf 15369175064) (lf 15906218125)))) (node (node (node (lf 1543626759) (lf 62125695688721) (lf 68725718605853) (lf 131951865233436)) (node (lf 7674638256168252850316) (lf 66524279136281) (lf 15906726115) (lf 12482986042)) (node (lf 6107389979) (lf 1745101) (lf 7986798679) (lf 15435874394)) (node (lf 1368103) (lf 114912858284177) (lf 3293509) (lf 1368103))) (node (node (lf 110511187435657) (lf 8855234388183685070992) (lf 778331) (lf 1876131)) (node (lf 99516339658901) (lf 67624059232283) (lf 8855504637150434525356) (lf 15369502784)) (node (lf 990879889489084556) (lf 8486466154191170060422) (lf 8255332443) (lf 16107044965)) (node (lf 11879653543) (lf 14832804051) (lf 10939924496) (lf 11879653543))) (node (node (lf 95118293049483) (lf 8929043885775664726162) (lf 8929260084949279064226) (lf 113261375242286)) (node (lf 118207768879239) (lf 68723839311931) (lf 16175177961) (lf 15436636262)) (node (lf 6509830169) (lf 927853687049044106) (lf 1056891) (lf 133057014022256)) (node (lf 129204227498123) (lf 119311441649815) (lf 138548129792016) (lf 129204227498123))) (node (node (lf 96216999387275) (lf 531454995955236886) (lf 15504007367) (lf 113261912113206)) (node (lf 119309428007063) (lf 106115221553312) (lf 68727597867123) (lf 131955220676686)) (node (lf 811043) (lf 423382350740144142) (lf 3187075) (lf 811043)) (node (lf 26391433527334) (lf 103972048106303450790821912) (lf 133051108442136) (lf 26391433527334)))) (node (node (node (lf 13355786375) (lf 97318524526737) (lf 139103053717661) (lf 11678277678)) (node (lf 3422773267) (lf 66524816023577) (lf 1062978719843958954) (lf 128655343566906)) (node (lf 102265051635858) (lf 1630279) (lf 66528440393785) (lf 983130)) (node (lf 100617059377319) (lf 1080978823360118984) (lf 3211609) (lf 100617059377319))) (node (node (lf 1812062219) (lf 92487031301390908245950482) (lf 53332555800657) (lf 16107044899)) (node (lf 1237015) (lf 549472143847866394) (lf 1974447) (lf 133053792796736)) (node (lf 423355958903881742) (lf 14564270279) (lf 8255135803) (lf 983141)) (node (lf 11879653513) (lf 16443449557) (lf 105562780467216) (lf 11879653513))) (node (node (lf 112711552966797) (lf 7852204085) (lf 958565) (lf 11677769774)) (node (lf 819738705199775878) (lf 35738221977629) (lf 1085497268139327664) (lf 16107724912)) (node (lf 53328528777241) (lf 14027432139) (lf 70376932425822) (lf 138554706460786)) (node (lf 8633859947400709554314) (lf 118761685926038) (lf 100065759117336) (lf 8633859947400709554314))) (node (node (lf 113811198697611) (lf 100617327796375) (lf 66528037642343) (lf 15369420854)) (node (lf 6789122479188201341064) (lf 811075) (lf 139104664576181) (lf 14362034262)) (node (lf 1859747) (lf 14027448519) (lf 3350935) (lf 1859747)) (node (lf 97318524510375) (lf 67626206978131) (lf 95667980976156) (lf 97318524510375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1d8e2e482170cb9 0x1d9610b821b0ca1 0x1d942dc82150b7d 0xe2c21783748ecb) (w 0x1da61a2831c8ecf 0x7e2237c50b08dd 0x66c23a476b80ce 0x1c9423f872c88eb)) (q (w 0x1dbe1fa85f08edb 0x5743b8c1170281 0x1dce38f86a50856 0x1d6439483f50be9) (w 0x1d2c3b787248eeb 0x1dde08582ca8edf 0xc723bcc34507f9 0x14fc2af477b87f6))) (q (q (w 0x1d1c1c985cc8efb 0x1e060dc82848eff 0x9c23c1c50b0abd 0x65c23847858526) (w 0x1e2614682848f0f 0x1e2e1ca83970639 0xbaa3c6c19b03ed 0x105430b478f842a)) (q (w 0xf9c29447918e36 0xe4c0b184488f27 0x1e5606b83e082c7 0x1e5e29d853d0d2d) (w 0x1e66285850d0e09 0x1e643a585170e19 0x1e7608b81428f37 0x1e7e286851b0d11)))) (q (q (q (w 0x1e7c386850f0cf1 0x142c28786808f43 0x1a2428c874a8f47 0x10dc38847a38f46) (w 0x7340fc47a58862 0x5740ac85c88f4f 0x1eae1f384488f53 0x1eb60be82530029)) (q (w 0x15123d7c2690a0d 0xb662b084f905b2 0x846108848509a1 0x13e619e834507c1) (w 0x1ec60158327035d 0x5123d9c47b07c1 0x1ede0ab87b5818a 0x153a3dcc26104a9))) (q (q (w 0xb5c17347bb83d2 0x1aca3dec56502ba 0xaac0ca47bf82d2 0x1b2431880148f83) (w 0x1f1611782f68f87 0x1f1e34b85310d4d 0x523e4c5670e5d 0x46c319c6cd0c66)) (q (w 0x523e5c6970232 0x52314c6ab0c52 0x523e6c6350da2 0x1662312c6910c4a) (w 0x1f3e2c483090afe 0x1f462a981ed05e9 0x1dea3e0c2ad0f81 0x119c2a7477b87f2))))) (q (q (q (q (w 0x2c08f47d388ca 0x18dc00a411f8242 0x18de11e82be8243 0x1f5623284670a99) (w 0x1f5e387850d0ec1 0x1f6637d850f0ced 0x188e33a86230029 0xa2a3edc21d05e9)) (q (w 0xf9c34447dd8352 0x1cb23efc67d0cf2 0x1f8633e86b30526 0x1f8e380850d0e59) (w 0x151a3f2c21d0329 0x15e42c647e78a5a 0x6522bcc5850482 0xc222c2c7030c62))) (q (q (w 0x5f416445938b26 0x1f4c3e0463182f6 0x192c0ca46318c62 0xab4318864b8e86) (w 0x143435247c18556 0x15fc2c447e98d2a 0x1ecc145457f8302 0x1f9611087e48b13)) (q (w 0x1fae17881e50591 0x11843f6c46709d9 0x5e40be828a8fdf 0xc0418283e28fe3) (w 0x1b0428486be8fe7 0x19c428786c08feb 0x19f4287872c8fef 0x1abc28986be8ff3)))) (q (q (q (w 0x15a42b886c08ff7 0x15942b0872c8ffb 0x15a42b7872c8fff 0x1acc2b586c09003) (w 0x15cc2b6872c9007 0x15ac34448039006 0x1f9417a48058cfa 0x18d631a87230cba)) (q (w 0xcda3f2c22905e9 0x14fc38c43378602 0x195a3cbc7970d3e 0x14b42af4807887a) (w 0x187c32a80149013 0x1fcc3f880148c3f 0xf1409580bc8fe3 0x18bc00a412b8142))) (q (q (w 0x1134393462f8d8e 0x2f613180bc889b 0x202e307810f0e21 0x2036392856b0e95) (w 0x203e230846709d5 0x20461fc83a907bd 0x184a0d7c179035d 0x1d62409c69d021a)) (q (w 0x200640087290ad6 0xa1240ac2430591 0x19aa40bc0d1049a 0x1c4240cc65907ce) (w 0x206e307872f082e 0xb0240ec1bd05e9 0xaba40fc2dd039a 0x242410c189031e)))))) (q (q (q (q (q (w 0xb2411c0430092 0x66c38b4825865a 0x7141a548278cf6 0xe4c10b84d29053) (w 0x20b613082ca9057 0x15d2417c2dd0a91 0x60400085810b5e 0x20e7c1cb039e)) (q (w 0x15222bac5770aea 0xa5c13a45778946 0x16be14882748b03 0x9ca418c1e503c1) (w 0xa4c2fc4833847a 0x73433548358522 0x66c13a48378d4a 0x20ee0cd81fc9073))) (q (q (w 0x115e0bf846108ad 0x135241ec29305d5 0x66c138483f842e 0x210e10a84d29083) (w 0x1412422c21703f1 0x66c0fd4847877e 0x212e06282729093 0x4c3bd80d307b9)) (q (w 0x2136132855087bb 0x17b2427c4a10921 0xa9417848518b02 0x215611e827090a7) (w 0x134a42bc3c30aa5 0x84c2e848598412 0x216e0f982150cce 0x6c242ec2970d81)))) (q (q (q (w 0x134a42fc4cb098e 0x1e040d748618946 0x9c01583e28f03 0x21961de831c90c7) (w 0x219e011802b0709 0xf8a434c02b07c1 0x624158486b865a 0x21be11e82c290db)) (q (w 0x8e611d81890471 0x6ba11dc47f09a1 0x1e0414548718372 0x17942ed801490e7) (w 0x21d627a85288bb7 0x21de26484c508a9 0x5243cc0570261 0x6f415741838306))) (q (q (w 0xa2a43dc2f505e6 0x11fc26a487d849e 0x220610b81fa90ff 0x93c16848838b8a) (w 0x221e15282f2910b 0x21fa3e7c7cf0301 0xefc2a64889871e 0x1bfc088860a9117)) (q (w 0x11562308454911b 0x223e2b285730d85 0x10a2199c33f0665 0x1122213c427062e) (w 0x1dec3ca44298726 0x22461e184ea8f2b 0xf7a449c55705cd 0x16ea44ac3e3067e))))) (q (q (q (q (w 0x60244bc64d00ce 0x14fc38d45798af2 0x226e29d871a9133 0x22761b3836f0129) (w 0x5022aec55d0281 0x31c0a0489f8216 0x93c27948a18876 0x2296284855e9147)) (q (w 0x229e21585650abd 0x22a613284e70a09 0x157a455c56d05cd 0x13d429348ad8ae2) (w 0x22c61c58376915f 0x124629784a30921 0x7e00f83430075 0x5a417948b38386))) (q (q (w 0x22de08b8408916b 0x14ec1a7810f0811 0x22ee13282c89173 0x50245ec0690285) (w 0xfd429548bf821a 0x5342ec48c188fe 0xcac1f148c38b66 0x14c42098408918b)) (q (w 0x232612784ec918f 0x13ba465c38b099d 0x502466c4f5047a 0x1a40a248cf821e) (w 0x234e06783d091a3 0x50246ac4150889 0x77444248d7819e 0x236e1fa844491b3)))) (q (q (q (w 0x112246ec4130889 0x103422248df871a 0x238e052887291c3 0xa22450c10b1141) (w 0xc22472c1a30552 0x14cc2af45998b32 0x23a601780fe91cf 0x199c237c47f08dd)) (q (w 0x11fc46548eb8cc6 0x23be298855e91db 0xf7a478c0cf0289 0x1112479c3db0052) (w 0x58422248f582ca 0x23e60e282f691ef 0x23ee479833507b5 0x141a47ec5170abd))) (q (q (w 0x9c0d748ff84ca 0x240e14182851203 0xa0c142818b1201 0x241608b84069203) (w 0x195a465c56f1195 0x19ac23f88cb0986 0x197433184a10cce 0xa9414148cb8972)) (q (w 0x24261c58442920f 0x101a465c4c11195 0xd4c24f490b8216 0xb0e08b82c2921b) (w 0xf6c1f180d907f9 0x165e2cb8308921f 0x244629884370abd 0x23fe27588ff09e5))))))) (q (q (q (q (q (q (w 0x19ac28585691221 0x244e32d86630cce 0x15a422588af09d5 0x199c331847f0a16) (w 0xf94457854e922b 0x195446584c311f6 0x19ac23f850b0ad2 0x244c33686630cce)) (q (w 0xc8448a88ea915f 0x198c40c84c30cae 0x149a489c6590cd6 0x245623f850b0ad2) (w 0x22be45789130cb9 0x1772489c1570889 0xf941fa83df01a6 0x24660348376922f))) (q (q (w 0x22ba48dc413088d 0xf9422248af8972 0x22de29f88b6923b 0x247e29f81110811) (w 0x111a1e3c0b9078d 0x7141784921881a 0x248e19583da838b 0x22ba492c31f0ecd)) (q (w 0xc7c1bc48af8982 0xa4614882ea924f 0x2f222bc30708ad 0x5fc22a40a38146) (w 0x9660be8258817b 0x6c20d6c1790359 0x119c28041b182f2 0xeb618283ac88ab)))) (q (q (q (w 0x1162280c4670a09 0xc04198445982fe 0x95e0be82568663 0x7821d7c305075d) (w 0x5ec0ef41e182f6 0xd5e181835683bf 0xcd212dc17d04b5 0x119c28143358602)) (q (w 0x9560be82548a07 0x141a282c4670f5d 0xc0c1ac450788ce 0x12de23284b686b3) (w 0x12221adc30306b5 0x118c246448988c6 0x118e231848a891b 0x217a245c17d0f71))) (q (q (w 0x119c42347af82f2 0x20c60bd88308f73 0xcca423c17f10ed 0x119c45443338602) (w 0x1ec60bc87b090bf 0xc8a16cc53305b1 0x1174243432385f2 0x13ee22f84fa890f)) (q (w 0x8fa120c1750481 0xbf41d2423f82ea 0x6760b8819c874b 0x1142227c177089d) (w 0x10c43db417782ee 0x1ede069881088a3 0x2392408c4370ee1 0x10ac463487781aa))))) (q (q (q (q (w 0x58e2b781629153 0x10a2108c5690421 0x14cc40f44298ade 0x229e29888a6903f) (w 0xf420b9c173039d 0x14c420241cf885a 0x10b62b9844487a3 0x22f2463c42f0891)) (q (w 0x10ac46e48bd887a 0x24a6218814091cb 0x101a476c56f11d9 0x146c469492b8856) (w 0x23062b588c091a7 0x2496c51b0abd 0x15f4000457b8af6 0x15f62c181808003))) (q (q (w 0xc220c0c5870301 0x16c42be43098b2a 0xc262d883088afb 0x15ea2c1c5ab0b45) (w 0x16842cb457b8b42 0x62c880008b0f 0x520bcc1790029 0x5fc00a4187830e)) (q (w 0x5ee0bd801482ff 0x520bec17d0029 0x18ec00a4185830a 0x165632280148b23) (w 0x522cbc6410029 0x192400a45a18bfa 0x16ae31e80148b47 0x65200ac5b70029)))) (q (q (q (w 0x340ca4007800e 0x460088194801b 0x113a0cac62b0329 0xbfc0bb444f85fe) (w 0x113e22d844e82ef 0x4820bbc45b02ed 0xc1c05e41218da6 0x11662308458817b)) (q (w 0x217a2d8c461108d 0xc1c0bf45b78772 0x656369819482ff 0x16522c8c6d70b21) (w 0x1b7c2cb45958dc6 0x168630385a08b2f 0x16aa2d1c6e70b45 0x170400a45ab8db6))) (q (q (w 0x17062878784802b 0x22c22fec43b11ad 0x10dc45b4607885e 0x18ee0ad88bc8c57) (w 0x234a31ec56511c9 0x142c46046418876 0x19263c1866a8c8b 0xeb2369c5310f05)) (q (w 0x1e16057817d065e 0x5f2423c53b0abd 0x13b242fc00d000e 0x77a458c3ad015e) (w 0x2a443948c1809a 0x13408e48d3800a 0xba2472c2cb11af 0x15ec2c7492f85ae)))))) (q (q (q (q (q (w 0x24ce08785fc9263 0x13ca448c3b71121 0x9ca49ac4ed0772 0xd3c2484937819e) (w 0x24e614f82e68923 0x157a48cc38f1231 0xe84277493b8a1e 0x1e2611e8788927b)) (q (w 0xb2a49fc53d0abd 0xeac1f14941849e 0xf461a783d09287 0x157a4a2c111080d) (w 0x128442c49478a6e 0x252605f83e090b3 0x50a4a5c5371149 0x1a409f494d821e))) (q (q (w 0x253e29a855e827f 0xdd24a8c5390abd 0x31c0a24375869e 0x2556288855e92a7) (w 0xf7a4abc10b0bf9 0x2fc0a049598742 0x257616a82e892b7 0x22d2469c0af11a5)) (q (w 0x941f1495f854e 0x177415382f292c3 0x258e0ae81570ca2 0x199a4b2c1610859) (w 0x6419149679212 0x661c583770ece 0xc8e20f84210639 0xf1a4b4c3a10809)))) (q (q (q (w 0x621e3c4fd074e 0x133a00cc3090b36 0x222a00cc0190906 0x13dc2a1459b877a) (w 0xc7c1d083da9117 0xeba202c767080a 0x25ae1f083db0152 0xbd24b6c3a1080d)) (q (w 0x5244b1496f8466 0x157c287864d088e 0x258e333838b0cd6 0x198a4b8c2a30509) (w 0x19ac2af850b0976 0x13aa4b1c96312e7 0xf824bac4fd074e 0x13fc276497781b2))) (q (q (w 0x624bdc24712f3 0x12844658665069e 0x103c20886530cbe 0x157c286850b12c6) (w 0x25cc333838b0cd6 0x1034209866d0aa6 0xd94049401992c6 0x232e19383da86cb)) (q (w 0x196a4b1c15d05cd 0x28c08240198032 0x25f627a891492e7 0x24024bfc38b0891) (w 0x110a480c5070a0a 0x198c19083cd07fe 0x12e4333838b0982 0x196c29d86650ab6))))) (q (q (q (q (w 0xf3640c86590032 0x154a4c0c32f07c1 0x198c33388ed0942 0x199433684c10972) (w 0x196c298853b0cd6 0x5444ad48ed8032 0xf942ff83e1021e 0xe9c18e84430842)) (q (w 0x19b43308655115e 0x17fe20686690cca 0x774336c11b0599 0xeac3ca861f1307) (w 0xf941fa83db0bba 0xc4418984250886 0x19ac33086550bfe 0x19a4332840d0cb6))) (q (q (w 0x16940bb88ea8bbb 0xfc41f6835d0b0e 0x13041d38967063a 0x197c3308655115e) (w 0x14ec332866b0ca6 0x245a2d2c5370cd2 0x259c4c1861f0756 0xc441898329084a)) (q (w 0xe2c2ee831f0b4a 0x193c33584b90cce 0x14ec33285310a7e 0x6432d85370cd2) (w 0x66476840d079a 0x2c21e6c89f0595 0x14942a345a58166 0x17760ea82cc8a4b)))) (q (q (q (w 0xa0a2ffc0bf0289 0x6432e461f849e 0x193e11982f68033 0xf8232fc38b088d) (w 0x98412c46618652 0x50a457c28b0512 0x3744c048eb8216 0xef41b3876891db)) (q (w 0x245e25685528ed3 0xb2416680ab04ad 0x115e260845692cf 0x41a4c2c24d0515) (w 0x7541644987806a 0x5942164989849e 0x22a608b88a8885b 0x13aa4c5c4b30a9d))) (q (q (w 0x93c48148b19162 0x263e28c855e931b 0x25aa4c8c4ad0a9d 0x222a4b5c313064a) (w 0x2d4058488b8a5a 0x1f9e27b87e69327 0x11c24cac3130849 0xbca0ccc4810332)) (q (w 0x16b427d448182d6 0x256420344fb8b0e 0xeac06d83de8b5b 0x265e067881092b3) (w 0xeba4ccc25305a1 0x294462499b876a 0xc5c25b499d815a 0x26861d183ce933f)))))))) (q (q (q (q (q (q (q (w 0xb2a4d1c79b0abd 0x14ec32449a58f5a 0x130c26386650cc6 0x6632d80190cae) (w 0x192632e856b0cd5 0x153a332c4ff0aa1 0x192400c49a789fe 0x19260f6854e8033)) (q (w 0x13524d4c20905e1 0x112c23849ab8716 0xd1c0e0848c935b 0x9c05481788383) (w 0x26c619683e0935f 0x1a0a4d9c5310cf5 0xa7c34449b58a76 0x249e49383e0936f))) (q (q (w 0x50a2bbc52f0aed 0x85417449b980ea 0x44c08a857a9377 0x45620a89648227) (w 0x188a4a8c51112a1 0x1c33f8011001a 0xefc1da84ea937b 0xb224e0c31d137f)) (q (w 0x19fc4de49c38496 0x8b415682f6937b 0x271e15582f2938b 0xb2a4e4c22705e9) (w 0x28409d49cb84a6 0x2ac16440a1826e 0x144c4d049cd859a 0x273e088881e9343)))) (q (q (q (w 0x26f24e8c34f0811 0x50a4dec2ab055a 0x1caa4e9c10f086e 0x14cc2968699049e) (w 0x275e0e6849293ab 0x2766196807d0709 0xf824edc26504ad 0x13524eec3db135e)) (q (w 0x266c1f049df8eda 0x2786053817c9337 0x13cc275826504a9 0x279619f833493c7) (w 0x17aa4f3c3e307be 0xeac2d249e982ca 0x21ac1da83e08b4b 0xe642e443b5865a))) (q (q (w 0xe6610a82130e52 0x62c0dc82590509 0x10924f5c8af035e 0x27b62a8854f06da) (w 0xa424f7c2170b79 0x66c2394291842a 0x27ce11482f093e3 0x27d61a3834107c1)) (q (w 0x14215ec1cd0579 0x27924fbc1e903de 0x27961f183df004a 0xb2c24c85b70a9d) (w 0xff41ef49f9859a 0x27f6128887293f7 0xbc42a781ed096d 0x28060cd872493ff))))) (q (q (q (q (w 0xcda064c0c90b01 0xb544554581867e 0x280e2b188e69157 0x281603a80670b85) (w 0x1352403c8070031 0x1d40a24a07871e 0x2806500867c9413 0xf3a505c56f12fd)) (q (w 0x16fa1e7c0cf0a36 0x1822506c6b302b6 0x28463498a0f821a 0x26c3d4c7a91419) (w 0x158c2674a0d8292 0x284e03a86ac899f 0x1cf400680070b29 0x88410e8006942b))) (q (q (w 0x88410e885e942f 0x3400386249433 0x1c3194a1b8d36 0x4450d4a1d801a) (w 0x119c18d88b09437 0x28861db83ae943f 0x288e2a783c30a01 0x1c00680110c51)) (q (w 0x24d42824a258d6e 0x131435d4a2789da 0x12b451189169453 0x28ae1db83ac9447) (w 0x40242bc8570a01 0x12fc25b40338066 0x153c0ef836d145b 0xb22517c7bb0aa2)))) (q (q (q (w 0x6e41034a3184c2 0x215c2814a33837a 0xe341c986f68a07 0x104c20a861c90af) (w 0x28de25a854e946b 0x1a5a51cc6450d79 0x13b246ac60311aa 0xfd42ec4a3b8b62)) (q (w 0xfd42f54a3d8c36 0x27d42314a3f8e3e 0x58e1fa81629483 0x113e2bf85a7089d) (w 0x266a521c3ab13cd 0xa2a522c8630056 0xebc4fd4a47834e 0x1c824fdc311062e))) (q (q (w 0x28d651a860d083a 0xef42a84a49888a 0x12e425d80bc9497 0x2641b58062949b) (w 0xdb425b4a4f8122 0x15442a781db14a3 0x29561348a3114a7 0x24f248dc3931235)) (q (w 0xe84205493d89ea 0x206e51a881a94af 0x28d64e580ad09dd 0x29462a78a510aa1) (w 0x37a52aca5505e5 0x109252cc3df11e6 0x296e1e1832306ce 0x40252ec2150475)))))) (q (q (q (q (q (w 0x15cc1754a5f806e 0x298e254855294c3 0x296e2a78a5b0aa5 0x118a4a2c53f1289) (w 0x10b2231c4df0976 0x8bc1784a658f4a 0x29a6254854e94cf 0xc72535ca0503f1)) (q (w 0x289c142439d873a 0x29be206855294db 0x18a538c04f0245 0x26404a816b0086) (w 0x1d82539c3110686 0x1ffe3ff872f0ad6 0x1f2644787c90d65 0x168a40cc8190cb9))) (q (q (w 0x17b2447c5db07d6 0x1cb21f5c3e707d6 0xfae1f585f907d2 0x29d638083f50bd1) (w 0x88453bc2a505ed 0x139c057825894f3 0x29d43864a7b84ca 0xd3c3aa43eb87d6)) (q (w 0x29f63f887c294eb 0xd061ed834111f5 0x96253fc21d05e1 0x2a061448283014e) (w 0xe2541c4b70aa9 0x41c0158a858686 0xe2c33b4a8787c2 0x56c0a14a898d0a)))) (q (q (q (w 0x2a3603a81469517 0xafa547c10d103d 0x422548c2dd021a 0x1d433b4a93816e) (w 0xb540b082e8952b 0x11661838458952f 0x26ba2d8c3070b61 0x2b451049af860a)) (q (w 0x26f615389bc9443 0x271254cc169138d 0x159c4974a9b82da 0x21862b18860925f) (w 0x1f9a42fc01110bd 0x158c2bb47e78ac2 0xf3e21d83ce8aef 0x291a219c4331341))) (q (q (w 0x10d445c4a4781ba 0x1e1618287849173 0x1e721e3c3f9078d 0x143c0cc4437886e) (w 0x1e763d280188333 0x197a478c43b11e1 0x63c511465f8ade 0x2a7e29e89d6953b)) (q (w 0x1e5252ec56914b9 0x203c47f47958012 0x13ee22f84fa91ff 0x229252ac18f14a9) (w 0x15bc2af4aa18ac2 0x246621e89189547 0x254a49cc56b1271 0x15ac224443b8876))))) (q (q (q (q (w 0x2a96287891092a7 0x157a09fc439027d 0x10ac2224aa7887a 0x20400180829553) (w 0x38c00280e48103 0x38e0ca885e8107 0x197a072c41f078d 0x94c51a43c7885e)) (q (w 0x45621581148cbf 0xa4242fc42f1415 0x14b455042918ae2 0x28d62178aa29417) (w 0x24e2550c435108d 0x14444a7493982ca 0x2a962b08aa49547 0x253a555c5710f1d))) (q (q (w 0x2084178494f8a26 0x1cbc0a8861c955b 0x286e34d8a1a8c3b 0x2abe49a850709d9) (w 0xbc24b0c02112c1 0xe342eb4ab18542 0x2b42794ab38dfa 0x231e1c588c6956b)) (q (w 0x2ade3a6847f0ec1 0x1bba55cc20910c1 0x164255dc5c9071e 0x87450b800d0022) (w 0x442d14abd8442 0x2afe3a08007001a 0x2b060de821d0542 0x13de38584f70e1d)))) (q (q (q (w 0x472561c3b907bd 0x29406f4ac5814a 0x2b26093816e958f 0xb2a565c0a50595) (w 0x2b360c788151182 0x1405281af0501 0x2b3e11788528503 0x289a568c0d90509)) (q (w 0x69405e4ad3849e 0x140c4c54ad5955e 0xe3c4304ad78966 0x26340db861e871f) (w 0x2b6e002811c95b3 0x1c006801102fd 0x90c0714add88c2 0x2b86008817895bf))) (q (q (w 0x2b8e30d84170e3d 0x205640a81ff05e1 0xf1a572c4130aed 0x5842234ae7883a) (w 0x115e22b849e95d3 0x2bae113822d15bd 0xb1a576c24f0591 0x9c1424aef8232)) (q (w 0x8da013c24f0c3e 0x9a42764af182d6 0x140e281854e95e7 0x16de2db8a210aa1) (w 0xf8c3f9833f10c9 0x2bb454e4a2187be 0x267c2804af583aa 0x9a44cfca510a06))))))) (q (q (q (q (q (q (w 0x2be6093811c95ef 0xb4257dc4c514a1 0x2941424afd814a 0x140a57fc24d058e) (w 0xa12580c99f03da 0xa0408e4b0381b6 0xa240d28ade960b 0x90c4cf4b07850a)) (q (w 0x101c49e85469613 0x2c2e1f38444927b 0x7a4264849903bd 0x3400885da961b) (w 0x17be2f780070bde 0x4400680070b55 0x7444e64b0f8e6a 0x44003817a9623))) (q (q (w 0xa9456e8aae9627 0x34003862e962b 0x19da58bc6f10022 0x183258cc6f30336) (w 0x50c21b8b1b821a 0x14f40e68494963b 0x1bbc1a78710892b 0xb0629e82c0963f)) (q (w 0x18aa58dc1171635 0x12fc00c4b21869e 0x14e429a869e9647 0x33c06285e8964b) (w 0x2ca62b5855e964f 0x1a642f0856b11b5 0x1c3e648db8f4a 0x19e2595c00d0022)))) (q (q (q (w 0x2c9e59385df018e 0x2cb60a981570b91 0x2caa597c00d0029 0x1c2c84b2b8e46) (w 0x2cc6399800d0022 0x1e9a50ac0111429 0x66c3a54b3380ce 0x19c5454b358d12)) (q (w 0x10f41bd4a8b822e 0x2cde125897886f7 0x11c20fbc1c903ed 0x5ea238c5a702ee) (w 0x7ea2d3c0d301ae 0xefc22a4b3980ea 0x4c402e842288ab 0x20243954b3b826a))) (q (q (w 0x19c0a24b3d8e5e 0x216c3b286bc967f 0x216e0de82348ecb 0x2d062b8856d0eb1) (w 0x8d254fc4a3153d 0x8d604b8093037e 0xc1c182830f11fd 0x2d160e98aec9687)) (q (w 0xf7a5a3c24f09dd 0x12740ef4b49814e 0xc841bc4b4b8b62 0x21b60c7886c969b) (w 0xb92204c53f0811 0xa6e2ac82d30536 0x1342169c4190b0d 0x106c16942e588d6))))) (q (q (q (q (w 0x106612482ca85a7 0xa3e14a828f0afd 0xb2a14ac34d0c55 0x14742a2441b8232) (w 0x14c437f446b89a2 0x147e28f82e68aff 0x147e28f855b0a8d 0xeb25a7c15d0e01)) (q (w 0x17a25a8c4f3126a 0xfac294445188a2 0x246e2b1891a96a7 0x1dc2548c5331521) (w 0x15c417544318862 0x1dc62b98a968ae3 0x1c1a54bc1e90aa5 0x14fc5944b558a7a))) (q (q (w 0x1e8437f87010f4a 0x1c2a5abc6950e1a 0x8544974b598a72 0x2d6e03a81f8925f) (w 0x2d76251834f0929 0x7f21f8c3f10885 0xa3c238444380ea 0x130422c847c851f)) (q (w 0x104c08b893c88e3 0xd3c204493d8a66 0x258e2b989628813 0x14cc08b86371279) (w 0x15cc16b89ba8c6f 0xe6e1cd839c927b 0x1c2a1cec2690a9d 0x15cc4d149bb8a12)))) (q (q (q (w 0x29725afc6950a7a 0x65c0fb4b618942 0x2d8e3d289a283ef 0x1c325b2c7010ae6) (w 0x1304382857310fe 0xe2c2628659042a 0x130c37584b90e12 0x19642648b5e8ae7)) (q (w 0x1a5403a87a690ff 0x1a5429e8b6496bf 0x1bac10a8b5e96cb 0x2d9425d84c70e12) (w 0x1c042b9870710fe 0x10da2b9c6af0f4a 0x2d7e375887f80ea 0x1aba5b2c2a31525))) (q (q (w 0x27242c24b4f969e 0x2d5c2b982a1054a 0x1c625b3c57305e6 0x1c725b4c52f0a62) (w 0x144c3ae4b6b8a5a 0x24c41204b6d8a1a 0x1d84209871e9263 0x2dc603388f096df)) (q (w 0x10ca5b9c1d90cd9 0x17f43444433817e 0x5d404f893096eb 0x11141e58140813f) (w 0x24c61e386848797 0x1d425b5c53116d5 0x1d3a5bbc52f0a5a 0xd7418e4b79878e)))))) (q (q (q (q (q (w 0x2df628d893696f7 0x2dfe3af85370e41 0x215c2e1838b0ba1 0x2dae5b58b7e90af) (w 0x2dfe30d88cf0e3d 0x1a2a5c0ca090df5 0x145c3404b838a5e 0xe343764b858a36)) (q (w 0x2e1e22284490826 0x26de41a89b70bbd 0x20d641a885d0bc5 0x282214ec29d0301) (w 0x34589485d818e 0x3408e4b13832a 0x14ec3a84b898022 0x260c2ca4b8b8a6e))) (q (q (w 0x24da5c6c5371716 0xa4c3c749378526 0xf2e1e5855e8f1f 0x1c9a5c7c80f0e79) (w 0x1cf450a4b918a76 0x2e4e4788684942b 0x1ac25cac8570891 0x14ec37a4b97928e)) (q (w 0x2a843934b998dda 0x23ae03a88ea9737 0x28225cec1790505 0x104c38d4b9f817e) (w 0x104c2e34ba18eb6 0x1d44e94ba38bae 0x185c087871a974b 0x38c58982d0974f)))) (q (q (q (w 0x2e9e5d389b89753 0x1b625d5c9d30e3d 0x186a5d6c6cb1542 0x27c25d5c0751756) (w 0x4340a149f18642 0x18625d8c075175f 0x14cc3904bb38a26 0x2ede0d28a80976b)) (q (w 0x18325dcc7970abd 0x1174293495d92ba 0x21fc388445d88be 0x1804287861a88bf) (w 0x1114201855c8a4f 0x186408783ca8abb 0x14d438e43cb8e3a 0x4da5c5cb8b0e32))) (q (q (w 0xc56d4bbb80b6 0x18cc4a5859495b7 0x174c50585d4977b 0x445974bbf8bae) (w 0x140914b2f800e 0x2dac2af4bc18006 0xdc40508a709787 0x2f1e05c8132978b)) (q (w 0x2e725e4c2131665 0x14fc5da4b9d82fa 0x20de41b8752976b 0x2ce2137c26f1671) (w 0x142437c4bcb8336 0x261e1548986979b 0x2f3e151824715a1 0x1e3a5e8c87f0df5))))) (q (q (q (q (w 0x143449b478f8ada 0x2f4e4ab82ca926f 0x1f3220dc24d0835 0x1c425eac11b0232) (w 0x2f1409b4bd78a7e 0x2f663c18724978b 0x1c325edc19b0b81 0x157a4ddcb6d1376)) (q (w 0xe241f84bdd9716 0x2f7e209874c87e3 0x2da4390853b0ea9 0xef41e2810096d3) (w 0x2f8e44d874e97c3 0xb2a4dac9b50cf5 0x4c2c84be58496 0x14c438d4be7801e))) (q (q (w 0x128c37b4be98eb6 0xa4c37d4beb8dea 0x146433c4bed8cee 0xf1a5c2cb850e0a) (w 0x442d04bef882a 0x182a5f8c00d000e 0x442cb4bb39766 0x18225f9c00d000e)) (q (w 0x1b743e74bf582c2 0x166231fc63f0e6e 0x104c38c4737881e 0x14ec35847cf8eaa) (w 0x2d4405682ca97ef 0x5444994bf989e6 0x2fee3fb855e9267 0x18125fec5370d61)))) (q (q (q (w 0x5445d74bff82a2 0xb0e0e682c29803 0x105445c4c03847a 0x301e08d8628980b) (w 0x2c4a604c4250aa5 0x14443404c0b83ca 0x5443014c0d8a2a 0x286c29e8b0e981f)) (q (w 0x1a8c29e87509823 0x8bc0714b25964a 0x1c1a609c7d3133e 0x157a60ac70b0a6a) (w 0x14d43aa4c17964a 0x306e1a789189833 0x3076071801116a1 0x1bd430a80751801))) (q (q (w 0x54458e4c018d3e 0x157a60fc60d00ea 0x307c3764c218f46 0x73a611c697183f) (w 0x73e067832107ce 0xab44de850f157d 0x143c33d4c258556 0x14f43a94c278e3e)) (q (w 0x56c2da4c298d4a 0x63c5284c2b82a2 0x1d4c29d871e985b 0x30c631d85ce985f) (w 0x30ce3a2853b0e2d 0x30d62da89d30b8d 0xbd2490c9210aa5 0x273c38f4c3782da))))))))) (q (q (q (q (q (q (q (q (w 0x1a943a987610c36 0x30e6299869e939f 0x22f261dc9d31845 0x2341b84c3d821a) (w 0x14bc353408f811e 0x2da42af4c3f8a7a 0x1a2c28787609883 0x311655d88609887)) (q (w 0x2b42623c9bb0abd 0x8da4b9c0d912e6 0x193a624c18b031e 0x1d4349464f82da) (w 0x27be4f786a09897 0x1c3c3058ae70dd5 0x1c5a573c0d90e12 0x85c2e14c4d93a6))) (q (q (w 0x274c34b45c38dee 0x2ed43e34c4f8c06 0x1d6a5dac55f0f8f 0x5445d248e791ce) (w 0x22fe0a888be98a3 0x1d7a61dcc3b0c05 0x1a8a629c5390a66 0x14b662986a70a5a)) (q (w 0x19dc37d850f1651 0x3156613855e98a7 0x30f63078c3d0b91 0x315e337850f0d49) (w 0x1c5a62cc5310b8d 0x31642eb4c5b8a62 0x15fe2bf870e98b3 0x1bea0a6c14d0c1d)))) (q (q (q (w 0x28140a14c5d8a1a 0x1bf4548860898bf 0x2236446869498c3 0x220430b89d30e35) (w 0x1c4261aca05186a 0x26cc3454c638efa 0x1a5454585c49367 0x59435e4c658dfe)) (q (w 0x14fc3514c678bea 0x55c2f14c698a6e 0x1df42f04c6b82ba 0x14e438e4c6d8bd6) (w 0x1782637cc690d2e 0x31c62f385eb10fe 0x31ce2f5853f0bc1 0x31d6342850f0eb1))) (q (q (w 0x31de2ef85190be1 0x31e62f585370bed 0x31ee33d853f0cdd 0x31c2af83e90ab9) (w 0x15760088a1c87d3 0x176250ecc790abd 0x5ba63ec15702a2 0x31fe17982f10466)) (q (w 0x17825f9c73917e5 0x2ec62ec85e71762 0x1bac446c88d1371 0x320e03a843a9903) (w 0x3216375897f0e11 0x321e2f383f50df5 0x27425d3c85f174d 0x217438649d18a76))))) (q (q (q (q (w 0x1c542ae4c898bf2 0x322e1fa86a48abb 0x28fc6438c7110fe 0x17541fa85b298e3) (w 0x11142238c87071a 0x323e58982c8991b 0x324e3e98c9195be 0x32562fd83f50ec1)) (q (w 0x178261dcc4b1875 0x28140a24c8b9916 0x326620e861a992f 0x326e304841d0df9) (w 0x112422284131565 0x2e8c2148ba09567 0x104c64a4ba1888a 0x32643b04c9d991a))) (q (q (w 0x2ace64e8ab29933 0xbda64ec50d0b09 0x32861168c9f82d6 0x1dd2651c3c70e35) (w 0x11142238c870716 0x56c0ab85b2994b 0x32a615287c4994f 0x1bfa62ecc5d0dd5)) (q (w 0x171a655c71f0a1a 0x1822656c6ed00d6 0x2852657c5e702be 0x14343ac4cb19416) (w 0x57c30b4cb38e12 0x2fac2a4415f8bea 0xf1c35e45498dfa 0x4dc1e280ba97d7)))) (q (q (q (w 0x1d0407143c58262 0x5ac11382ee996b 0x30e661f8c38996f 0x1bb242ec85d0dd9) (w 0x25ba65cc6931022 0x322462e4cbb82d6 0x14341e4815701d2 0x32f6263879a9913)) (q (w 0x2502644c3c91912 0xa14070c0e1014a 0x32e265fc24f004e 0x31bc2af4cb99412) (w 0x1d3c29e86a09983 0x12e44f98c109987 0x21761f4885c998b 0x2ee2663c1571912))) (q (q (w 0x331e6448cc70986 0x2b4a56bc18f15ad 0x332625d898d149a 0x24a2665c02110f9) (w 0x31c0ab82cb0216 0x30643af4ccd849e 0x2bac4814b7796ee 0xbcc0938c7e9833)) (q (w 0x2c4c1508acd14c6 0x2b5c56f82c90596 0x55c42e4c7f8fa6 0x21742618bdc90bb) (w 0x21766448cc7199a 0x30e661f8c390ea9 0xac4f34c3f8abe 0x13ca644c28907c6)))))) (q (q (q (q (q (w 0x11ec1f14cc788f2 0x331c1414ccd8512 0x50403a8a10998f 0x10346524a11828a) (w 0xc4c1df88fa999f 0x11dc4df83fc99a3 0x9ec1f183df064e 0x1416668850499a7)) (q (w 0x1bac38483eb12fd 0x335610b886099a3 0x8b40b74cd78726 0x1a5266cc2f305e2) (w 0xbc25afc6ff16be 0x336e0eb849f03da 0x2fcc66ec413078d 0x336c2ae8b170c96))) (q (q (w 0x336e0f9890302fa 0x337e17881eb0271 0x5ba670c22705e1 0x33842118ce399be) (w 0xc4418a80e305e6 0xa2401583e107fa 0x286a672cbc101ba 0x22a62ae864b1152)) (q (w 0x337c673c81b1949 0xd3453884231152 0x33940be8cdb06a6 0x240c12384e90176) (w 0x2d0c26084b903e6 0x4c21a9c3a70756 0x15c0f882ed113e 0x21cc0bf80bf19ce)))) (q (q (q (w 0x5ac59d4a7183e6 0xac1f083e5172a 0x29c45e080dd0516 0x289c58a849d092e) (w 0x29c615080bb0972 0x2fcc55f86450e65 0x5ac62f4b3b81c6 0x317e09c813b0216)) (q (w 0x317c211836d1219 0x127a0ebc05703ae 0x79c02f81ef06ae 0xd5e6678c5e83df) (w 0x13a459d81d703de 0xa8405d8ce714e2 0xeac1d38353051a 0x2d7c26084b901d2))) (q (q (w 0x28fa0ebc15710ba 0x2e540f7cc8b0862 0x2fc1798ce702d6 0x16c67343539912) (w 0xe7c5ca8227012a 0x7c1f283fd062e 0x27941f183df0652 0x13bc56e827b13ce)) (q (w 0xd4c150850509d6 0x12e42608b4303ae 0x55c42e8b5f01d2 0x2c3c1a788a8803f) (w 0x91c4f9855d162e 0x2a820ebc1f31206 0x2c3c55f87330a16 0xd4e071855d162e))))) (q (q (q (q (w 0x2e8c3908a3f170d 0x5ac1cfcc8d1566 0x141611482f50863 0x308c454c1171255) (w 0x1f1c0ab881b1876 0x2ac457882f2921b 0xa0c23c8aaf031e 0x104c45449e58976)) (q (w 0x1f1c2ae864b1436 0x29c61b080509153 0x2040f28423024e 0x15c0b582f118be) (w 0x33940be88a905e6 0x3a44f282470176 0x24341d383ab1686 0x55c42e8b5f0742))) (q (q (w 0x15c1ab408183e6 0x11e414580dd030a 0x12ec5a18a27162a 0x11f24f2c2a10176) (w 0xc743c289f593ea 0xd5c0c8805f00ae 0x13a413c827b1152 0x20415080bb13ca)) (q (w 0xeac5a180e90976 0x2d7c1d0890d074e 0xd4a040c15710ba 0x75c51382a10a0a) (w 0x243404084cd017a 0x55c00f80e90742 0x10c4179408183e6 0x12ec0ab80e919ce)))) (q (q (q (w 0xa840718b1483af 0x141c1df83da86a7 0x334c51384ef08ee 0x2d7c07481d70542) (w 0x75e040815710ba 0x23fc18989bf11f5 0x2d0c04081d7017a 0x55c42e8b5f003e)) (q (w 0x55c074839e803f 0x28144d481fa8103 0xd5e05f8cb883af 0x32841cf443182ae) (w 0x327c66c439f99b2 0xa941cf4505845a 0x7e0ab80e9003e 0xa121cfc1571021))) (q (q (w 0x1c1c1cf80bf1806 0x1f1c37f86950986 0x1d4c66b85d48a0f 0x2e8464a83f50eea) (w 0x286a3c2c15701d2 0x28f2486c55d073e 0x206c2228c8b117e 0x1e144868cb7117f)) (q (w 0x12f42638903048e 0x130c0ab80e903e6 0x1752486c0bf003e 0xfd451f87751236) (w 0x33924d4c0e9192a 0x131c0d783b50176 0xa1412882470512 0x3a40f98507121a))))))) (q (q (q (q (q (q (w 0x7a283c01f10ba 0x2f4513490d898e 0x55c07488be937f 0x27960b589c8917f) (w 0x141c13d890d137d 0x2372486c01f0986 0x3a437f870f07d6 0x12f400f49bf82ae)) (q (w 0x26a64d48ba09567 0x2bc634e850b0d49 0x2922536c0bd14d9 0xe844074b5f93ca) (w 0xf82454c0e31152 0x22ce01d88b30692 0xe5c1ca89c107c1 0x2524e0c7f306fe))) (q (q (w 0x1fc4459807900aa 0x20941a483fc80ab 0xcb41da807d07c2 0x64411389c100aa) (w 0x29b412882791152 0x2acc26380bd0f0a 0x3a4261890d137e 0x141c150801f10ba)) (q (w 0x171c08b85bc80ab 0xed60a2814100ce 0x7c0ab84bd1351 0x3a402a82a50a0a) (w 0x62c56a8906803f 0x141e1508b1480ab 0x141c2608ad905e1 0x1fc612787859312)))) (q (q (q (w 0xf3612780bf0799 0x21f456984790179 0xf34412c24f050a 0x3740bf43cd8fe2) (w 0xf3400f47f181b6 0x2ac200fc15703e6 0x325a454c18f046e 0x32c455f48b382ae)) (q (w 0x2794508490d8c96 0x1d224d4c157121a 0x24324dfc5090a16 0x282437549c196be) (w 0x28462408a1094db 0x65c05f815703ae 0x7cc1418903098e 0x22ce05f88b283af))) (q (q (w 0x55c0a28067177d 0x2b5600f8ab3817e 0x2b5425e80bf1351 0x2b560eb82a1003e) (w 0x1d7258ac9e51219 0x14445014b5f8a22 0xfd43ba876f0eba 0x131c4e08c8b192a)) (q (w 0xa8456a8ab31352 0x7c0ab80e903ae 0x12f445941d7817e 0x29c12c8ab10466) (w 0x5ac45f48b3803e 0x96417988b31152 0x2fc0eb80a704f6 0x1c2a0ebc01f03e6))))) (q (q (q (q (w 0x22ce387870d1416 0x2bc25d84bd13cd 0x22fe457828b000a 0x29124d4c99b10c5) (w 0x22fc25d81af000a 0x7c0eb81f31166 0x2a4430d48bf90ba 0x1c6a4e0c6a50ec2)) (q (w 0xe4c03386a1086e 0x291622284491746 0xf7c1f28a4913ca 0x914057890d1166) (w 0x7c0eb88af0516 0x91645f815710ba 0xff418d8ce101c5 0x2bc1f183df0f62))) (q (q (w 0x24523d8c28504b2 0xfac384870509ee 0x282c3ab44f78e1a 0xe2c64d48b38eb6) (w 0x312a559c4450892 0x8240fd807518c2 0x8f417982f102d6 0x7cc15088a9050a)) (q (w 0x2acc4598c989153 0x282c37e4ab3888a 0x26a427b4ad58df2 0x13040d780050056) (w 0x7c0eb81f3048a 0x91645f80e910ba 0xa240cb88a90f61 0x75c45f81f319a2)))) (q (q (q (w 0x3a40ab885d003e 0x2acc1fa8c9889ef 0xa8448689e5194a 0x7c074815709ee) (w 0x2062638081117e 0x17543a98cd70eb1 0x26fc2af44f78ec2 0x7c59284f71153)) (q (w 0x22fe04088bf048a 0x26a635381cd0ea9 0xbcc0b588a91381 0x2ace5928285047a) (w 0x2e1e22288a91931 0x28f4086881f0ea5 0x2e1c6458c9507ea 0x2acc150890d13ca))) (q (q (w 0x9145928081117e 0x7c0ab80e903ae 0x1d744a8874a8103 0x9164bf86fa83af) (w 0x51245fc18b176d 0x237c375495182ae 0x27ac4698c890b8a 0x7cc5028951017e)) (q (w 0x141445f885d02ae 0xa9454081a301d2 0x12f400f80810316 0x3a42828a4491bf) (w 0x20415288df02ae 0x1dbc4aa875c8a0b 0xa9445f850507ea 0x7c074852d0102)))))) (q (q (q (q (q (w 0x2e044df8bc28103 0x2772282c157017e 0xc6c001802b07fa 0x6542c281af062a) (w 0x27cc144824315be 0x27942ea48df9206 0x1124222838d1932 0x2dda1c6c8a90df6)) (q (w 0xe3448649518972 0x3a428288df0542 0x20425d885d02ae 0x20600f895103e6) (w 0xe364df8b5f0e95 0x2b32040c4bd0101 0x2bac17845058486 0x243656a86fa91bf))) (q (q (w 0x2c5a4aaca09162d 0x1d6251ecbf312fe 0x204486897f1166 0x131c040c157003e) (w 0x24361c6855e9167 0x2a062618a4596ee 0x20600f88b30102 0x2544459c4bb1219)) (q (w 0x2ace284875892a3 0x2f3437d4acd8eae 0x2e5411682f095ab 0x2e1e15284c716bf) (w 0x2e863ab85110e8d 0x2544152815716bd 0x2e1c540801f0102 0x55c00f808112a2)))) (q (q (q (w 0x254600f89508103 0xe2c50480bf124d 0xfac3ac8c8700ea 0xfd41f2815701d2) (w 0xf82493c9510102 0x131c493432b8656 0x1d741c68808924f 0x3a44938c951013)) (q (w 0x7e04083f5003e 0x24aa040c9f312a9 0x3408b84b314de 0x142c34e85910e2e) (w 0x13b41d084670abe 0x20406d827b09e6 0x2e0425d8a6d01ba 0x12f4526897b017e))) (q (q (w 0x249e5aa86948103 0x20625c87970101 0x8a426f84f914b5 0x2afc52089518966) (w 0x25563a0870d0dce 0x304414688751315 0x21d625c855b198a 0x29b6071800710e5)) (q (w 0x1fcc526897b12a2 0x1f4c4a8c4bb1482 0x2044aa887516c6 0x29344bd84bb03e6) (w 0x49c56d4081959e 0x1f94259855310eb 0x234c026817b03be 0x228c16482cb060a))))) (q (q (q (q (w 0x12ec5268081049e 0x2b82040c4b903e6 0x29060068195000e 0x20425c8b251165) (w 0x29be0ab885d003e 0x29bc540cacf18fd 0x55c07481f30102 0x2afa040c01f10ba)) (q (w 0x29344bd89f314ce 0xa945cf895494cf 0x2934643897b14ce 0x30a445984bb097a) (w 0x23ac16548b38972 0x2a0425e824f190e 0x7cc04083f51166 0x7c42e815701d2))) (q (q (w 0x2fc5088b948103 0x1baa475c4c71167 0x27fa4aac70910be 0x25d453d83fd0622) (w 0x11e44aa83e1199a 0x23ac142828908f6 0xd5a23dc4c70982 0x55c6424357898e)) (q (w 0x11dc4ba83fc91d7 0x25561ef83e3067e 0x2e9c37684150c11 0x345ca89e5123a) (w 0x5e43d984ed08ce 0x131c14581ab08f2 0xeac15087f3054a 0xc9c4fa49ff92aa)))) (q (q (q (w 0x15442a7836d063a 0x13a453d8a510322 0x25541d389ff04f2 0x11ec1ab88eb0fe6) (w 0x55c07484c1098e 0xd5e00f808110ba 0x1c5a23dc64914a1 0x2dfc3c18613119e)) (q (w 0x1e5c1da84810c93 0x27d605f88b30986 0x16424ffc92716c5 0x3455f8bf3122a) (w 0x28444f286489423 0x27fc06e8797076a 0x13b446984f508ce 0x10c426180bd09e6))) (q (q (w 0x27d415082a504f6 0x21740ab81f3017e 0x254a324c3570102 0x2c5c65a8bf30716) (w 0x14fc37649f5850a 0x2eac37d49ff8d26 0x299e44c86a09423 0x27d4537c1b705e1)) (q (w 0x32146448a7b1322 0x21740ab81f3099a 0xa241ab801f0102 0x27d63248285048e) (w 0xf7c1f1833f07f9 0x2d563cb89a295c3 0xd644334b5f8986 0x27741fe87790622)))))))) (q (q (q (q (q (q (q (w 0x6ba196c003065a 0x1fcc4ba832d14de 0x27d426180bd16be 0x7c07481f30512) (w 0x1c323bcc64906ae 0x219e38287090c8a 0x29b425689e51811 0x27741fe8311062a)) (q (w 0x21cc001802b172a 0x7cc26687f30516 0x2cec53d899093bb 0x192407483a713ba) (w 0x7cc26682a50542 0x1de41468867003e 0x55c42e808106ae 0x12b42cd83fc93bb))) (q (q (w 0xf7c1f18a6d067e 0x133443389dd101e 0x20442e80e903e6 0xa343248357003e) (w 0xcfe3bc82a50542 0x21ca2cdc9271345 0xcb63f9828b065a 0x55c3bcc8e10aa1)) (q (w 0x25d4570832d14f6 0xcfc26180bd0b36 0x3a40f983570c92 0xa2219fc01f10ba) (w 0x1d40a280bf0f66 0x131c1f283eb190e 0xc9c5bd859286af 0x25541f08575074e)))) (q (q (q (w 0xf405f80c10186 0x256403a8185028a 0x1cfc6438abf11da 0x1d0437386e50c8e) (w 0xd5c15082a507d6 0xf940ab80e9098e 0xd5e1fa83f307de 0x28fa0f7c0bf03dd)) (q (w 0x30a43a9823d0586 0x31c426182851916 0xc7453d8a3687df 0xf7c4ba8325065a) (w 0x1d043738abf07c2 0x25ec1f782a507d6 0x7bc63884c3017a 0xcfc1f283f506ae))) (q (q (w 0x7c0ab80e903e6 0xcb6263843083df 0x63c25b83b70aa9 0x29ec12c89fb075e) (w 0x63c541433f815e 0x2ac67182f286af 0xd5c12c80e30f62 0xc5c1df83c1077a)) (q (w 0x13041ef8ae10636 0xcfc1448285117e 0x7bc07481f3050a 0x7c26088eb065a) (w 0x1de21abc85d0102 0xcfc14587b30f72 0x1ee4525433f8982 0xa8419f83df15c2))))) (q (q (q (q (w 0x55c07488eb06ae 0x7c0f7808110ba 0x31c2196c4c7065a 0xcb4263815701d2) (w 0x23844268258865b 0x22cc1428c8911a6 0x288c60b433f83e6 0xa84152838d147a)) (q (w 0x322a1abcc85067e 0x3a41ab83f503ae 0x20400f885d02ae 0x305a0ebc32d03de) (w 0x14021abc38d0986 0x75a1e0c7b91586 0x75e0f7832d06ae 0x13458688e10aa5))) (q (q (w 0x7be576824f0596 0x234c152802702f5 0x25ec4518b13060a 0x1f4c2668989093a) (w 0x2bb412782cb009a 0x256447685a2865b 0x7bc1f283f507d6 0x55c07481f3065a)) (q (w 0x2bb412782cb009a 0xbd443a817a83df 0xc1446983578aa6 0x77c45181e903ca) (w 0x7bc26184c7017a 0x93c57682cb009a 0x7c0eb808103e6 0xf04510855083df)))) (q (q (q (w 0x9ec2db8c850783 0x12d40f482c9059a 0x2c044cf850305e2 0x7cc26085050fa6) (w 0x9ec2db83de87df 0xbc40f482c9059a 0x2c044cf850307d6 0x130428283ef07ca)) (q (w 0x8b460c43ef83e6 0x7cc1788b9507e7 0xa9464844318fa6 0x133454e84310542) (w 0x10c61f787d303e6 0xa1414481b715bd 0x29b2280c7d305e2 0x2e7c28082a1054a))) (q (q (w 0x10c42668c87153a 0x55c07481f307de 0x75c3e9808110ba 0x157a218c1ef003e) (w 0x16dc1e0838d182a 0x7a416482cd04f6 0x267c28182f1096a 0x1f4c26185051602)) (q (w 0x7bc21881f3098e 0x217400f808103ae 0x7a40568356803f 0x2bb445182cb03ca) (w 0x1e9a040c24f168a 0xf5c19941d7842e 0x2a2c2f541ef8052 0x17ec46e85ea8667)))))) (q (q (q (q (q (w 0x22d45244357803e 0x2a64597435786ae 0xf5e0ad8c2b0b96 0xd5c218c14905e5) (w 0x15560f6823686af 0x185a2bac16905dd 0x10a43ad86a11522 0x19c2ff8285047a)) (q (w 0xf2e28983ca8b27 0x17622cdc8a50ebd 0x335c54785b30902 0x17842fd85f50be6) (w 0x1d6421485d48b97 0x2b3421485d28c93 0x280a3afc6490a12 0x36454347798a12))) (q (q (w 0xe413181048f63 0xeec051425984b2 0x36456883df0206 0x1ee666b870e8777) (w 0x17d42f98cd70b65 0x1ee4384485d8bf6 0x25ca3dcc7070b8a 0x1ec419381690072)) (q (w 0xa241f083a7034a 0x1ee406c88ed07be 0xf9427b83e710ba 0x12ec26085ca8f63) (w 0x2a3c34a45cb803e 0xf9c383860b0e1e 0x5b445a83bb139e 0x7c3d885cb0777)))) (q (q (q (w 0x130425d835707ca 0xc9c05782588b97 0x2b4447683e107be 0x21741f387b901b2) (w 0x96645f83e509ee 0x17d42fc87790bed 0x9641dd85e10bf6 0xf9425d84c10b96)) (q (w 0x20fa12cc01f06ae 0x1e0a1abc47f0726 0x17ec2fc85f10a66 0x27aa1ddc01f0bc2) (w 0xf7c144802b015e 0x13de06c8ad107c2 0x172e12c88b50775 0x11142eb841d0b69))) (q (q (w 0x12e42e58c2b0b26 0xa240cb8c348b27 0x8f44e083e715ce 0x30ac12c81f31206) (w 0x8f41f389c08ef3 0x6dc144828315ce 0xeec261877905e2 0x172c61584b904b2)) (q (w 0x6ec4b945938b26 0x3641ef8289074e 0x14b6296890c8ef3 0x175430d8067175d) (w 0x9641dd47b18d4a 0x20fe11682ee8777 0xeec42ec16d05e5 0x335c2e645938b26))))) (q (q (q (q (w 0x219e3a3874d0e8a 0xa2406c88fd0f71 0x1ee611781b710ce 0x1a743a68a910c25) (w 0x30e43c189c090cf 0x240c11e88670b26 0x172e12c85cb03e6 0x172c61c87b905e1)) (q (w 0x21741dd82590b26 0x30e448642598776 0x279419985b28777 0xa9415085ef0bc2) (w 0xcce00f8259054e 0x17c428588ef0bd5 0x1f9c2fb8aaf08a6 0x43411e881f0be6))) (q (q (w 0x176420e82dd1522 0x17842fd85f90666 0x7c12c82a1054e 0x17c429e878284b3) (w 0x178425c84bb0be6 0x17ca16ec01f0bf2 0x142c2f884c10f4e 0xbc410485e10667)) (q (w 0x17e424085b300ce 0x257c636895f003e 0x19c199441d803e 0x16cc10b8c730abe) (w 0xa942fc85ef13ca 0xb742fa841d0542 0xb7600f895f0bc2 0x17c426389b90bcd)))) (q (q (q (w 0x17640868c7d0a16 0x7c2fc85e105ba 0x31f42618bb08667 0x17ca20ec01f05ba) (w 0x1784199841d127e 0x130c5084333803e 0x164e2638a10883b 0x164c3cd886f15a1)) (q (w 0x156c0f9841d106e 0xa9c352861b021a 0x157a2c9c61b02a2 0x26e437d45cb9852) (w 0x172c30d81510986 0x164c352861b021a 0x17322c9c33305ba 0x142c40986f30c76))) (q (q (w 0x12f425d82a70c9e 0x43449f86148b97 0x172c6278c2b0286 0x12e425e8c2b140a) (w 0xccc15382dd0c9e 0x1d462645cb8b26 0x130426186130de6 0x223462e463b8a16)) (q (w 0xe9c53d89ec8f73 0xa9c06c8ad1199a 0x1ee626387b90fcf 0x2b4440fc1cd10dd) (w 0x1e6434e88130e8a 0xa9c16e863b0f72 0x142c2ad82590666 0xa9c21885930a1a))))))) (q (q (q (q (q (q (w 0x14f4600463b8666 0xe2c3d547b98abe 0x1ee435086930d2a 0xb7426084c70fce) (w 0x172c2c982590666 0x21745ca47ab8c76 0x1ee62e58333054e 0xb743dc83e71901)) (q (w 0x6ba2c9c4c30b26 0xbdc07f822d005e 0xe9c0518c3502da 0x2b441448c89032e) (w 0x28e15381f301b2 0x164a3dcc38b1699 0xccc16e84c30146 0x18ec5dc87ab0b96))) (q (q (w 0x28e19982a70862 0x164e153864f0f61 0xf2c28984150e39 0x31940b68b668797) (w 0x13045928bb30796 0x29ec23d82f08797 0xf2c06c8ad1199a 0xf2e2c984c1054e)) (q (w 0xf2c05184c1182d 0x96416e83330146 0x172e051890d0797 0x1d2437c80750f71) (w 0x312c3dc463b8eae 0x14e4350869d0d26 0x2d6434a463b8c76 0x164c1e585cb0c76)))) (q (q (q (w 0x172e16e83330146 0x172c27b83e5067d 0x164c15381f30986 0xf2c16e83330146) (w 0xf2c1c68c1704b2 0x43443742598146 0x1d4430c8ad1039a 0x2c9428489bb0d46)) (q (w 0xa9c16e84c1182e 0x43612c80a30666 0x43412c8c6f1151 0xccc15384310146) (w 0x43600f85f88147 0x1414663800d135d 0xa1426087410fd6 0x69630f81a5049e))) (q (q (w 0x2c1c2ea80bf167d 0xa9c3a089f30c9e 0xb764a3871a84b3 0xf943d943338eae) (w 0x2b4414488df0c92 0xa9c3a089bb01b2 0x2ddc12c855f0146 0x43415381a50982)) (q (w 0x1520d2c1f30146 0x7cc127898d083a 0x43415388b5034a 0x20243b0410d8146) (w 0x186a086c1a5021a 0x5442fc82a7116a 0x17da086c01f021a 0x4340f983cd1416))))) (q (q (q (q (w 0x69600f85fb0146 0xa8415289e50bdd 0x56c63e85b305e6 0x69600f81a50292) (w 0x187c2828479155d 0x1d7a12cc4c1049e 0xa243d988df07ca 0x26ec39e8ae715a2)) (q (w 0x96445a85090a1a 0x131c25d81f3054e 0xa9c12c8b770abe 0x13040f9810d034a) (w 0x74c336433f8146 0x2b9c1f38b948797 0xbdc26184b902da 0x263456c828500aa))) (q (q (w 0xcfc08681f3049e 0x28c0d282a7116a 0x2dac19f890d021b 0x18445f8410d821a) (w 0xa9c218810c867f 0x1fac589410d834a 0x2bb456c847912f2 0xbc43e9824f0c3e)) (q (w 0x154c09382cc834b 0x2a0411b855503ca 0xbcc0b782f1034a 0x17cc4a783ee82df) (w 0xbcc0a484c1098e 0x7c2fb80a3021a 0x17c41ab85f8879b 0x8bc30f85f5079a)))) (q (q (q (w 0x7cc2d9816f036e 0x28c08682f1003e 0x155442b892082df 0xbc40f984bb098e) (w 0xf3608682f30292 0xb24165828111ad 0xa063e989f315be 0xa0462485550a05)) (q (w 0xbc40f981a5079a 0x28c086816f116a 0x126444f82cc82df 0x140405f85031602) (w 0x6240c582f30292 0x5bc11781b70c3e 0x5be08680a305e2 0x14140ee84c11609))) (q (q (w 0x2bac2f782c90596 0x12040b68227045a 0x7cc17882f302de 0x43405187d3003e) (w 0x72442285f482df 0x17945768081149a 0x1284415418b80ce 0x62c54085030bea)) (q (w 0xa9415085ef03e6 0x5bc153810d0146 0xf1c2f3418b803e 0x17d42a984c7081a) (w 0x20452681e9017a 0x22920d2c5e515da 0x31f40d285f70a6a 0x17cc0c585b313ca)))))) (q (q (q (q (q (w 0xa942f785f915ea 0x4340b782a1054e 0x1cca00fc0a3003e 0x15dc38d40a38a16) (w 0x5be3c1874c821b 0x11140af8a35195d 0x62e285875282bf 0xa945a1818506a5)) (q (w 0x1ac37d41218242 0x7cc3b241858baa 0xd4e3998abc834b 0xdd21e6c4391699) (w 0x29c5654375886a 0x107612182ca87df 0x246a11dc5690475 0x15ac1f844398856))) (q (q (w 0xaf629e82bc87e3 0x20ba1abc56906ad 0xcf453944f78a66 0x32628780c88aef) (w 0x2cfa2c9cb8d18d1 0x14ec16145cb82b2 0x14a62b585288587 0x28222f2c42b119d)) (q (w 0x10ac4d0443d887a 0x147e2ac851e8c77 0x252a31bc42b0c6d 0x10bc1f8442b8856) (w 0x10be21a89d087e3 0x205221ac51713e1 0x5442f246498542 0x193e0a889d28bcb)))) (q (q (q (w 0xb3231bc5650c6d 0x2f0a336c2f103ca 0x944cd4695871a 0x7a458946a392c2) (w 0x1d960718c8e8ebf 0x614035850d0b89 0x14342ea418598ba 0x327455f47ab8b8a)) (q (w 0x1c1c0eb87088f63 0x1d640eb87528f67 0x6143d587b30a1a 0x7940ef41858fd2) (w 0x1ece1168a7683af 0xbd23dcc2a105e5 0xd5c38d47e78412 0xd5e38b85c70e3e))) (q (q (w 0x277a404c4a30e4d 0x1c9c26184c11576 0x204e0f98763127e 0x205600f89bb1679) (w 0x1a644c48507197d 0x14bc29989d50e4e 0x20543f1855f0e5e 0x1d8c0fd4815803e)) (q (w 0xa0c25c81970e52 0x157c29789d50e4e 0xa9c0b685c900ce 0x7cc3f1872f102a) (w 0x14bc2e74815803e 0x7a460988529057 0x1f4c16682cb0ebe 0x14dc388482f8a06))))) (q (q (q (q (w 0x211600f872b0abe 0x214e39384c10e49 0x1fac14682a716a5 0x13451781df09ea) (w 0x1cb41278aed0596 0x1fac49f86988fd7 0x205442281f30e4e 0x10ec2f647eb803e)) (q (w 0x1efc61e48678e02 0x1d434c886702da 0x130426186ef065a 0xb8c0f987eb0972) (w 0x20544228149003e 0x16f429f85c68f7f 0x7c3f187be8fd7 0x205618284ea8f7f))) (q (q (w 0xb244e6811b02f9 0x9345774845859a 0x16d60a985b490df 0x16d243acb6b188d) (w 0xbca2dac8c30296 0x2b7c164488d8f7e 0x140c58084ad0ebe 0x31bc62344ad8fa6)) (q (w 0x223415282f5095a 0x21d63df88750f72 0x32a43f2801f1655 0x21d63df88750f72) (w 0x141a443c7bf110d 0x141e1278aed03ca 0x192c5f98a031435 0x2224349488d8542)))) (q (q (q (w 0x116c227489f8d3a 0x128c54f821105b2 0x1a8444f85bc8423 0x281c37e444f8d4a) (w 0x157c29985d7156e 0x1304261844f11ce 0x8244468227187e 0x1efc17a82f30a0e)) (q (w 0x317222dc875110e 0x1c1c65e8507871e 0x1eac3cd84c10fae 0x1d4c26385068a67) (w 0x13043eb85330a1a 0x89c65987ab0f36 0xa84443845b0f62 0x1efc17982f50412))) (q (q (w 0x8a43d8855e88b7 0xbcc17a8c390542 0x221c22d84b91992 0x116e43a87bf03e6) (w 0x2bb417a81e51925 0x89c40945078f72 0x14ce39486991656 0x21d444385071771)) (q (w 0x6123d5c7bf08b6 0x1e6c3d884c7044e 0x141c3dc82f50f56 0x1efc43a845b110e) (w 0x1c5c44486ec830b 0x1fac29f871f0e36 0x824227879b0abe 0x1efc15287b305ee)))))))))) (q (q (q (q (q (w 0x61426084c3065a 0x113e0f9845b10ea 0x1ee400f853305e9 0x130c196879b0f7e) (w 0x116c43a81850982 0x30720c2c44f03e6 0x1f946548a4d143e 0x21d43df87b9030a)) (q (w 0x113e5bb8c46830b 0x61422784c50031 0x116e2648018889f 0x1722299ca0b0e55) (w 0x187a0a6cc2b029a 0x2b4c324caaf0c92 0x1eae12780190b62 0x157c3d8c4c51871))) (q (q (w 0x1e6c0c287ab0032 0x61400c84c9089e 0x12fc02a8902889f 0x12e405e824f15a6) (w 0x1efe29586a48f57 0x2aba3ebc14b0c1d 0x204e12780bd0a0a 0x204a369c6d30e21)) (q (w 0x1e1634a824f0f0a 0x21d6180830f121d 0x1922443c31f1291 0x2f45228ad3049e) (w 0xeec324c785098a 0x1e163248c3e8777 0xb6c0c082d30e49 0x121424185450a86)))) (q (q (q (w 0x1cc436a86390a3a 0x1c5a0c0c2d90a16 0x1c92169c4f7082e 0x5ac2f885cd02c6) (w 0x604268416382d2 0x824251850b0d3a 0x1c5a0c0c50b0e8a 0x60417842d98826)) (q (w 0x30e43c2850b0e9a 0x1e0c3a341818c92 0x192461c8181082f 0x138416d82108303) (w 0x128c285846b0c72 0x1a743a283530032 0x8243c2850b0e9a 0xa841dd86491872))) (q (q (w 0x58c30941818302 0x142c34e850b05a6 0x1d343a282f50946 0x19240c087850a16) (w 0x58e3248c39082e 0x60630d8ae309ed 0x52439684390e3d 0x2afc4f285d50ec2)) (q (w 0x1a92108c2a1054a 0x1d643a984a30302 0x2ae43b041818ec2 0xbc43ac85d50726) (w 0xb4e179816b0e5a 0x62108c2110eb1 0xbd41048ac11666 0x2afc4f285d50422))))) (q (q (q (q (w 0x60416982a1054a 0x19240b186a50ea6 0x606324852c82c7 0x1c6a108c7c70f05) (w 0x1b4c39242d38c7a 0x142c50142db803e 0x131416d801886a7 0x6400f872f02c6)) (q (w 0x1cb216dc163098a 0x13141ddc019003e 0x14ca0b1c2db02c6 0x2ddc00c859b003e) (w 0x58c26481630982 0x2b745a2812085b7 0x96406e80db155e 0x132441280550a0a))) (q (q (w 0x1c9a02ac4c1049e 0x7c3078699151e 0xb6c26080550032 0x1daa090c44f02c6) (w 0x4843974259842e 0x58c2648019003e 0x17243b1838e8243 0x1cbc39386ef0e52)) (q (w 0xb6e0b5879d003e 0x1bbc394838f0b91 0x54c45e438f8e4e 0xe3c37e85fb0bae) (w 0x79443783c50216 0xa844af823703d6 0x7c17a8209054a 0x130416d82f30032)))) (q (q (w 0xbcc15082a5162a 0x130402a84c705b6 0x1560908163089e 0x1d8c2608b330e4d) (w 0x5ac34c87290b92 0x6400f812102c6 0x3114393423780aa 0xe3e4d481f885b7)) (w 0xc7221cc7a7161d 0x131c16d444f9196 0x640b184c1003e 0x5b7)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,11677712430),(15,7121267441558950232111),(19,1094477526137757831),(25,65289410570967669760229511),(42,5111761489676648632310481866924126),(64,626471110460746133581170401453),(65,117659959230615),(71,71334740848004539675189385),(79,282270278373146871828672757766),(80,990879889489027212),(81,126459206115447),(94,15705358563),(100,544983387358937113),(112,73450139590326015885500550),(113,1026919683100868776),(114,9335146994218279608473),(134,8855000164164052926524),(137,14942272563556993163270),(138,436899197540114461),(143,12483526811),(144,623994322470275993253834596446),(149,121508115734677),(159,3210089270789955305489),(166,10470162465),(175,326705303029424657140298002605847610097752),(177,76171182108811048040530014),(183,76170812714524474612850782),(185,2170465435547780508135207559380998),(187,194621209395299),(188,873790146729820294),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,76171255895787342878736478),(193,873791246241448070),(194,7896075758889675243567),(195,873797843311214726),(197,128650847273063),(202,107214464712872),(204,544992186337779753),(206,10847144907794660253702),(210,1080969473349263407),(214,819750800968704134),(215,1035923583082487942),(216,1035927981531652230),(224,131957033476273),(226,128106058088617),(231,36574359938868021761269815),(235,1053939631262097546),(239,1053937981860438154),(240,1053944578930204810),(247,119310837670039),(251,94019451748399),(264,9297996753057170120798),(282,4868293345967603203088656224075916),(283,5111761489676501017818348718596190),(284,1080969475564880016),(285,544997684567400496),(287,11289920813158069854226),(288,11289920815357093109778),(290,510069986239531879172837933088),(298,837769598330101906),(299,1089971177462849682),(300,62125561430033),(301,1089973376620322962),(311,4390680905253208326191),(320,42041723996923200175137448396003279004),(327,1349355716731938515893365635073846723798679586),(328,4169256924873861890073),(330,111606604980283),(333,4464648029931456340016),(334,1000285777286411091199117246489),(350,481918149437308975),(352,481918149437243418),(353,481935191867539503),(361,8855000166913167523872),(364,1035896640617848925),(365,343044506611137710800005951564540159967280),(366,8855013681011792674910),(370,38690017061723814897672240),(388,14499591248083033849922),(401,9335079443521531822237),(405,1040450275608486038),(406,5132051341127000919071551087108270),(408,1035945575865450695),(409,8929305065962655842398),(410,1035941177416278150),(411,1035945575462789254),(415,810742502202245148),(416,70428415467721786926940354),(425,4612231016111619686459),(427,8855473062466227486767),(428,128656552321162),(429,128656686538890),(434,62871706699349633019265160),(442,481935193277063238),(445,43435675926542),(454,16242229367),(455,76170960549685837710090254),(460,7711671320714378879023),(461,8892357580805304238225),(462,139104060121269),(463,436899195593629718),(466,12470512451469814947858),(470,117661972979858),(471,133055135768722),(474,6862837365446495436822),(477,7121267466849798258782),(480,626470808303172791157879373974),(482,54407565547911714012545164),(483,508960090381475872),(485,102815948316811),(486,463918595744325646),(487,48384350765111),(488,37782879889577884168896591),(491,58337017233056073467568161),(494,68916704763853643288092819),(500,316948316947827720633073270809),(501,14362542169),(503,12550594707),(504,544988887400439881),(505,4665518767835369038365595478114449),(514,35893516906349038996672578884435828810),(516,32342234076958386618327066),(523,72544035255679487509921886),(524,102816485163155),(525,102816619405459),(526,102816619602074),(531,16913244316),(532,4169401061505165950993),(533,576527280475218011),(534,3579091739248066830361),(535,481935743771074586),(536,12953518113),(537,680106771759169623),(538,3837386685927263756335),(539,50031738748942),(540,579410346393877225497950543886),(541,47830903496718),(542,43433863675926),(545,43433863757862),(550,1053905541636317280),(551,571997214891525551191091675330),(552,7895891064023134167054),(554,138554908754137),(555,1090000867967975594),(556,16242262243),(557,15502917678),(558,576527280676577368),(559,432388998896672800),(561,8892393607402695819432),(567,544997684231815238),(568,1089998668676251814),(570,4353895526037841174575),(573,1139544862251368625),(576,106115221397649),(579,13282196222757367775272),(580,131957033582792),(581,837771247731761298),(582,131957033337000),(584,4612194984015730270287),(586,486447588594638895),(598,626470808745768533292324626600),(603,1080994218401956012),(615,563012083076890704),(636,118211527385238),(637,297140974714950986839901093940),(640,76471679376112044857458838),(641,139104463192244),(642,1053945129424298158),(643,76473524077542662844252320),(655,37783396511001936975593504),(658,316950433490470847659435851833),(659,100066028085276),(660,4464643554371925901368),(676,5111761502068839011908662646652988),(682,8855504605810728960144),(686,98967590600794),(696,508942495779258400),(697,117660630597718),(698,869295894964707481),(699,497712046973484638866670493838),(700,2312442300355490579888528234397714),(701,14942159955973048975366),(702,14499591230488700059682),(703,138552827404374),(704,1035947225669755014),(705,3285347),(706,963869287847886934),(707,14942313105852063088706),(708,8523368657783107240086),(712,1035908187906162790),(713,8928931277090262573147),(714,1089951383434608754),(715,1080944184179867760),(716,15052993570294320398402),(720,702641815480746012),(721,80273610948728),(722,601703845423247139973876596883),(723,7932973744041330139274),(725,1053922586415644778),(726,534855082268661278025188073498),(727,4353724365610353369110),(728,1859759),(730,85772108693537),(731,1139543760793133211),(736,544971292731129894),(737,8855364976073895190575),(741,423374102255026193),(749,684627416971264024),(750,129205167038618),(754,53332421091350),(759,810742502202212376),(766,47832447057946),(767,83019436392462),(771,508960089509019662),(782,138548935098401),(783,1094477526137757862),(785,819735405792378934),(786,837749804301860922),(788,864771402066083904),(789,50583642390587),(791,927821796849270862),(792,9334921798841869369497),(793,80273610948698),(794,869293694867210286),(795,8965680623108684742715),(797,4243188036150737166358),(798,563003285842886688),(799,594245071879327059109264850984),(800,48384350666807),(802,4464621029226963206169),(805,1135006073687965820),(807,53332421091342),(815,134156727574675),(816,972895730502123655),(818,139104530170037),(822,869297544769151130),(842,1135040162440413278),(849,8929192488068478787719),(923,1010189298781447905144931418178),(943,1067478468093370536),(945,783705507583754289),(946,1026923531458674856),(947,508960089509019718),(948,1026942225639678146),(949,26391433527313),(950,126451421356128),(951,126454038577241),(952,436884901942657053),(953,837735507898671126),(954,131951596798041),(955,12550815771),(956,601704149019882718219608490137),(957,8412692696941886718105),(958,576525629798441019),(959,8855473062466563088465),(960,69519986937908557633470598),(961,576527830633734238),(963,752166015937077346),(964,100615380738099),(965,8412670175645416308881),(966,463901001410535466),(967,4464621008333423632416),(968,1080949679992873053),(969,38690090871222505516490808),(970,8412683683694915035271),(971,15704998011),(972,126458199482487),(973,15436791927),(974,1425454),(975,12214788183),(976,14362787959),(977,15436529783),(978,95),(979,481917598943272974),(980,12886081569),(981,76171292838835427835601079),(982,8965991420966902775942),(983,113811668656262),(984,138550948782203),(985,869295344739156113),(986,423368603690278926),(987,118211795427475),(988,106115154485408),(989,139104596893867),(990,563003284097818680),(991,56219773510045062809468984),(992,7121285487298574753916),(993,963850593868234838),(994,1085473625417785504),(995,16912957563),(996,16913006721),(997,707150362641645626),(998,80273610948704),(999,1135035756072149085),(1000,1139531664957218976),(1001,2072805),(1002,16980418780),(1003,85768349687833),(1004,113261912449102),(1005,106114617548960),(1006,1040432131183337622),(1007,117659958714422),(1008,105565330866233),(1009,14362271840),(1010,132504104575136),(1011,12953321521),(1012,117660227395642),(1013,102264246067216),(1014,133606032556210),(1015,16309330098),(1016,1022435325195247754),(1017,14430003350),(1018,133053792837696),(1019,105565331054656),(1020,12214788192),(1021,1089988770453708864),(1022,12885958769),(1023,2064513),(1024,1966209),(1025,1572993),(1026,12214870070),(1027,13825851438),(1028,1053911039865626720),(1029,10469769243),(1030,15436095590),(1031,16309330130),(1032,50031738748950),(1033,76171292807310230041321646),(1034,134156727894211),(1035,842274297670213779),(1036,117659421843502),(1037,16912711773),(1038,106115288604832),(1039,6604483876370390573082),(1040,101717040799896),(1041,6494024117452704669832),(1043,1035927975893524519),(1044,65289669010057027776749704),(1045,1053921486031511568),(1046,102816753819802),(1047,626470808524434628204798836890),(1048,1053944579265749130),(1049,806209208243904534),(1050,105563317280823),(1051,1053944579064004651),(1052,4353895502947090292758),(1053,463901001343385614),(1054,4722911454162376327200),(1055,869295894494970001),(1056,4353895502947090317359),(1057,4722875449006535221295),(1058,873801143456866438),(1059,576525630670880859),(1060,463901001410535438),(1061,531455546046693401),(1062,139102986346675),(1063,1067420189077553226),(1064,45943645788899282629476374),(1065,7114375264),(1066,806209208243904550),(1067,1080977169931051089),(1068,1067450427056726096),(1069,8855301948225745174700),(1070,106115221364881),(1071,508960090113040416),(1072,563012083009585200),(1073,118211594215559),(1074,8412710712439907877058),(1075,963853889583710222),(1076,972895728220422279),(1077,968389382498336903),(1078,105565532823704),(1080,1035929630799093894),(1081,8486326530506415587462),(1082,968389382028943543),(1083,100616656593031),(1084,6383294111765882896523),(1085,869294795721539736),(1086,1094477526070509718),(1087,409871000759820320),(1088,508932598966394894),(1089,64682844520629929244934158),(1090,1094477526070542490),(1091,118761684787223),(1092,38690090848697359345778705),(1093,4722929499351238410332),(1095,5608467799828595417175),(1096,133605831188693),(1097,553978492321464352),(1098,118211594494102),(1099,819750799357165583),(1100,131949650640955),(1101,131949650641003),(1102,8154384215269987958920),(1104,85217989885977),(1105,1094498968359362743),(1107,68727396376667),(1109,4464404832252841951261),(1110,549504033309311041),(1111,8929061901822569136274),(1112,1099011914909532372),(1114,106115221397657),(1115,423388948615217211),(1116,481935743771074589),(1117,134702725243050),(1118,43432856993809),(1120,1053937981860438171),(1122,1040449725517127830),(1123,4722875442959758254112),(1124,1099011914909311159),(1126,133604756594739),(1128,423381797829787665),(1130,460560847443929816516740464672),(1131,94018714427538),(1132,8966176068551893532811),(1133,6862873409089941487648),(1137,69519986937908556828139654),(1138,842270998330048658),(1140,55616491349509745386070151),(1144,47832447057934),(1145,118761685926023),(1146,38689205319407381657427993),(1147,38689205319407381657427997),(1148,1049444827861950624),(1149,69521204589670402503540930),(1151,1135040711928479954),(1152,76171366576262230496919726),(1154,4501428942933745877051),(1155,869295345343209638),(1156,38689795628729639025442895),(1157,5719040153687721467986),(1158,1089997562251788382),(1159,7933054830278254051511),(1160,70377133752411),(1161,4722803383716721393689),(1162,544999334170386520),(1163,139103993299117),(1164,62127709175825),(1166,8006463442074871758880),(1167,3468402267055859392541),(1169,1040450275608510671),(1170,896278454763905098),(1172,53328461643798),(1173,4501442453732627988506),(1174,576527828821663799),(1175,4612194960923368480800),(1176,72542264228620327451017248),(1177,436899197472923677),(1178,133605831123122),(1179,544983388030165042),(1180,544988885588344857),(1181,576527830633660471),(1182,37783101264002722010882080),(1184,133603213631642),(1185,1094492920239800467),(1186,3468402267056396263453),(1189,576527280475193435),(1190,423388394899611662),(1192,42041764588987667476736490867946487958),(1193,4464548966684519170080),(1194,76473524248694843658928278),(1195,85217990074400),(1196,1094493471136735379),(1197,83019436392474),(1198,47152829736813112009818144),(1200,118211594018951),(1201,53330676514872),(1202,3579091739248066830365),(1203,1089973926376145066),(1204,7785075489943191248970),(1205,1089989871509561545),(1206,7785075489943191248922),(1207,132504104468625),(1208,824258249557745814),(1210,1139544311555875029),(1211,972895730301067417),(1212,1139544311555596466),(1213,1139544311555612853),(1214,1103448436743397464),(1215,38689795628729638756933664),(1216,1040450275608019079),(1217,129205166907531),(1218,842273746773524627),(1219,65288746528717261354746001),(1220,1094503914618151085),(1221,139104597450925),(1223,576527829425700919),(1224,139104597401773),(1225,64383048328715367900954771),(1226,121509726724252),(1227,409875398806396960),(1228,1094477525197996179),(1230,1040449725315375251),(1231,9335142504363957059756),(1233,1035945570630320222),(1234,8965991420965225054342),(1235,139104530301109),(1237,4722875446808652931120),(1238,1022381993579307046),(1239,116009685147786),(1240,972895730904776839),(1241,138550679920694),(1242,128655075270710),(1243,100065759207481),(1245,16242098295),(1246,869296444452053046),(1247,133056342990967),(1248,1135009371148714034),(1249,133603213615274),(1250,869287647553724561),(1251,106115020095641),(1252,106114483224721),(1253,133603213394067),(1254,12550750355),(1259,4501492001575335845935),(1260,7933036814230610911367),(1261,1103514961828012178),(1264,873796744135131270),(1265,8966135548799832473746),(1266,106114483200145),(1267,8486470663288824971398),(1268,684600475714592801),(1270,139104597213340),(1271,8855274904080005603375),(1273,132504104665261),(1275,8744666513181148037259),(1276,1139539912502501530),(1278,73450729868117028145094790),(1279,113262180917326),(1280,1035927976296177703),(1281,563014832191422523),(1282,113259361722383),(1284,423381798836502550),(1285,68727597850718),(1286,7674710322558048206881),(1287,927827290380263451),(1288,927827293198737440),(1289,927847080649941007),(1290,1089970077414260850),(1291,8412584591307564245127),(1292,564559297937638673671957897362),(1293,837768498281513018),(1294,8928908749195447091224),(1296,8412710711340798935190),(1298,864790096045736000),(1299,1135040711928258738),(1300,105564861186112),(1301,121510397894802),(1302,1067481768238899372),(1303,1139544861848199306),(1304,102816753819818),(1305,833262149740863630),(1306,549504033309335631),(1308,594269251760900024081905549337),(1309,1099011912761753775),(1311,83569394008153),(1312,1026919682631073959),(1313,73450730012249808406995078),(1315,968374537145409671),(1316,76168082596386720312918048),(1318,1974499),(1319,435806883542358030672054009992),(1320,1139544862251368620),(1321,76473561182699992212930731),(1322,76473413397078220452782240),(1323,7785075489943124000794),(1324,7969961829223346929810),(1325,9335115476167445512386),(1326,4464621031976145002543),(1327,65289410570967669760229521),(1328,436884901741330464),(1329,139104396075228),(1330,436899747295928345),(1331,131953878589552),(1332,139104597450987),(1333,927820691297132586),(1336,66800715464475091397607563),(1338,9298212923638247186507),(1340,869295345141883040),(1342,6752183951195412414550),(1343,106115221545133),(1346,896308694488260742),(1348,8855364996965891448886),(1350,423381798836453398),(1353,65288783476248604570755208),(1354,927841582420713487),(1355,139102986281131),(1356,106115020071065),(1357,106114214731921),(1358,139104463184045),(1360,576525630670856271),(1361,576523981403512926),(1362,68727597654071),(1363,70376932425807),(1364,4722803382617142657056),(1365,508942495779250208),(1366,869294795453210776),(1367,1135040711928217778),(1368,106115154485424),(1369,131949382230128),(1370,1094498966211616915),(1373,927820695659610193),(1375,98967590600824),(1378,85772310077578),(1379,819740354534367366),(1380,995384038738034832),(1382,133057014063216),(1383,132504104657065),(1384,968375087236792473),(1385,9298253512116429856951),(1386,133054732361806),(1387,139104463233197),(1389,10470252679),(1390,124806650757288),(1391,8412557571359201657000),(1392,968390482211307670),(1394,4612194984015663161404),(1395,41875550155616336695268997042327437344),(1396,38689205319407381120557085),(1397,68915893003520062491336849),(1398,133603213631658),(1400,126456320417850),(1401,1094498966681591986),(1402,1139539910891856045),(1403,76473598085224479904440492),(1404,995384038737985674),(1405,1139544862250885292),(1406,842270998262898835),(1407,842274297670353043),(1408,9335142504363957059761),(1409,968375087236792467),(1412,626470808745980204674035638444),(1413,38690090776634818378260512),(1415,1053941280395296874),(1416,102816082665619),(1417,1026919682631098536),(1419,927840490828922958),(1420,8486430115490425069607),(1421,10469466139),(1422,702613222875987982),(1423,113256879095883),(1424,481935743771074619),(1425,16174006318),(1427,117659959230487),(1428,549505682912321630),(1429,98967590600800),(1430,9663946777),(1432,1035926881885814886),(1433,481917598943272977),(1434,1035927977906790439),(1435,1139544311555645621),(1436,43433930907686),(1440,16107184193),(1441,16913424579),(1443,1099011913835569335),(1444,972895731106341011),(1445,124806113878154),(1447,117660629778465),(1448,1094498968627724434),(1450,8634112172070592839774),(1451,117660227911766),(1453,43433930907690),(1454,37783101309053013278023727),(1456,8744301688622559010863),(1458,65288746582760457151651976),(1460,16913350779),(1461,16913416315),(1462,16241320023),(1463,138546518958173),(1464,391843407305375761),(1465,102816082534539),(1466,819721108717830170),(1468,72544182730539139542409248),(1470,47832514355250),(1473,1135007169910759478),(1474,126458199982199),(1476,8412526040113757782171),(1477,16242262139),(1479,15369650290),(1480,128651115626587),(1481,8855256872091256094734),(1483,7084126249935675572288),(1484,128656685883470),(1485,8633652752126002815055),(1486,7158165463545855164550),(1488,1090003066655006832),(1490,409870999954391069),(1492,8412557569709464420506),(1494,1053912689468366915),(1498,1135009369269649502),(1500,1053944575976980574),(1501,8117346603139205382289),(1502,73145399157525012705910878),(1504,12483518599),(1505,1135040155595227230),(1506,584374197137547169209099985036),(1507,66498779112442267255906444),(1508,481920898216353809),(1509,463914196019839023),(1511,1094492919233421465),(1512,7600599040355358597152),(1513,842270992692076576),(1514,842259452384034912),(1515,8255176763),(1516,8486078801737027420254),(1517,4464575972337149952047),(1518,1089999761275011166),(1519,9298194897145512566875),(1520,8154420235271450837128),(1521,131957099815024),(1522,133603213615258),(1523,126456924520550),(1524,138554572234864),(1525,72542633163501801642131488),(1526,927841584031473721),(1527,4169401059855294529565),(1529,1080962878159519856),(1530,7600761173241754034209),(1531,105561371533376),(1532,1094498968627798194),(1533,7084369449813581480000),(1534,105561371598912),(1535,864776896872185889),(1538,481938492550144029),(1539,58035339130936131205513280),(1541,1026919682966642856),(1542,126456051982451),(1543,837755299107913761),(1544,8633913994994351669371),(1549,508965587872505873),(1551,62265435531205246819196975),(1552,1035927978444275806),(1553,62266542601563696943284271),(1554,869296444452053111),(1555,12214788186),(1557,85771571437601),(1558,1139544862251368629),(1559,15704481912),(1560,8633724803123037986842),(1561,128658296496230),(1563,106114684493969),(1564,138554170097787),(1568,1135035757548716126),(1569,138550679928951),(1572,1080963428250927248),(1573,927843781712404495),(1576,436899196935987229),(1577,7600878280577236320334),(1578,819725509113659482),(1579,102266796171322),(1580,138548129783824),(1581,126452226809958),(1585,576525629932683323),(1587,8855301930079440609313),(1589,105563317608481),(1591,16241868923),(1593,102264782938136),(1594,131953610121328),(1595,1035927980054863896),(1596,133051108515864),(1597,102266796204086),(1598,85772108308513),(1601,391856601444909081),(1603,927825092632322126),(1606,510077240679960836480355237920),(1609,9334894775044746346664),(1610,1134990677303369817),(1611,7600707128394877501462),(1615,869295894964707473),(1617,8854874055128015036448),(1618,594273484145079397846707044384),(1619,83572548182049),(1620,1085473625350676640),(1621,14362271834),(1622,927820694115704847),(1627,869295894763380881),(1629,132504104444049),(1632,1089973372995944542),(1633,1080992565912625264),(1637,8965959893569615552647),(1642,4612194984014521950225),(1646,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577123,get4 s2577123 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577123 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x85c2e78b5d0b8d 0x131c16d89ef0b86 0xb6e00c81630982 0xb6c2eb8217071d) (w 0x58c26084c7140a 0x82459942db8032 0x1a843a785d105ea 0x58c260801905b6)) (q (w 0x2c5c5ae855c85b7 0x286c5f9864b161e 0x279426382f30542 0x8dc26082db0f66) (w 0x4840b180550032 0x13241dd81630992 0x2fc21e405582c6 0x15425d81808243))) (q (q (w 0x60644888fe82c7 0x6400f8c3917b1 0x1540b184b90f56 0x58e00c801f0e5a) (w 0x8de55f87831661 0x12fc02a84bb02c5 0x61400c405580aa 0x9ec2db83c082c7)) (q (w 0xbc425a875f0592 0x267c2818b010312 0xb6e3e98505105e 0x16e21c7c149192d) (w 0x19ac33186571112 0x2fc1f9838f0cce 0x1f4c10482ed0a02 0x58c16d84c3153a)))) (q (q (q (w 0xa9464942ed80aa 0x2a7417682f11562 0xbb602a816305b6 0x1ee417982a50959) (w 0xbb602a82ed05ea 0x228c1c7c3050101 0x13426180bd03be 0x93c576832d0596)) (q (w 0xa02176c05505da 0x14141508a63024e 0x324c56f87b90596 0xa0656787d315ae) (w 0x13cc026838f03bd 0x93c57680bd0596 0x15417682810972 0xbb61c68bdc8503))) (q (q (w 0xeee140838f898a 0x80c0e889071925 0x93c57680bd12f2 0x15414083bb098a) (w 0xa041c68cc08503 0x1cb42858c628777 0xf0600f86990e4a 0x1a741f9c53f0e2d)) (q (w 0xa041e0801888d7 0x119407184ec8783 0x120e4c8854f15ba 0xcfa242c77d0e2d) (w 0x16d411385ef0296 0x12d62628796895b 0xf043cd84d18abe 0x14f439344f78502))))) (q (q (q (q (w 0xa045dc45018d32 0x1bca28ec3c1098a 0x524296c4cb12fe 0x142c12245338782) (w 0xf040a484cb0a66 0x142c39642458a3a 0x91628e82450e4a 0x112442b816b0f21)) (q (w 0x132c1228729088a 0x8da122c3c10292 0x1ee43ed8a791822 0x13141408245046f) (w 0x29fc07142458782 0xa9c0b48ad10ef2 0x14761f287330ede 0x186c0b589190ba9))) (q (q (w 0x1bec38f834f17de 0x134428587530e5a 0xeec4bd84cb0a3a 0x13dc26280bd0502) (w 0x52412280550782 0x2fcc4bd87568777 0x29fc144819f1546 0x1d3c3ba80d9054e)) (q (w 0x8da268c0bd0e8e 0xa0412284d10776 0x1541e084f7098a 0x1c7c60d86fa846f) (w 0xf02122c7530baa 0x195a11bc237097e 0x199c40c865d118e 0x131c26082db030a)))) (q (q (q (w 0xf8a0c2c23700aa 0x20423b87f109c6 0x58c00c801f0da2 0xb2c02681df145e) (w 0x13040c2824f15da 0x2060a48055046e 0x1a64263845f0ddd 0x5240408019003e)) (q (w 0xa942834081846e 0x1ee417a82f31602 0x1d43f387a682c7 0x214c34c84c70dde) (w 0x2040b18019003e 0x15411b84c108d2 0x8dc25d82370992 0x2061268b0280ab))) (q (q (w 0x21d20b1c44b0f0d 0x2c0a0c2c30b060a 0x11fc3df423784a2 0x13bc1df8ae08503) (w 0xeac4ac825101b6 0xeee3cd8bc285b7 0x176c1dfc29f1555 0x6ba1e0c6290b2e)) (q (w 0x5942f041af8376 0x80c45d41658d1a 0x28ec5698aaf0c3e 0x6ee5a1824f0b62) (w 0x236405e841d155d 0x1e0443e441d849e 0x6ec070845f849e 0x3863cd8bb50776)))))) (q (q (q (q (q (w 0x9341ddc0db10e5 0x107408d8a4889a3 0x28fa27bc3c109c7 0x3254285855f0a62) (w 0xb6c00c84f70ede 0x15434a8c6b0376 0xb5c49c40e181c2 0x14760708bb489ef)) (q (w 0x1d3435c84f70be1 0x15428e8af10a16 0x21c44c240e181c2 0x29f227bc0d1102e) (w 0x46c302451d81b2 0x5743148151083a 0x5fc5698b9c8a67 0xf9c27185439686))) (q (q (w 0x2d4405e84c315ce 0x14cc2a1841d0236 0x6ec22f84f701b2 0x38402a8695049e) (w 0xa2c05788ae81c3 0x1b0c1a9868c815f 0x24f43a641bb8d72 0x6ec2af8af10a16)) (q (w 0x1540dd815d00aa 0x6ee07087c70032 0x1a5a1a9c7830d71 0xb6428f441d8c7a) (w 0x107416b855f0a16 0x1ec41a9815d02de 0xb6602a80e10376 0x1af43ad815d05a5)))) (q (q (q (w 0x229a169c05505b2 0x1b0c35882d98a16 0x1104267441d8d72 0x1d1420984a30a3e) (w 0x142c29082d70e2e 0x10740b7855f15e2 0xb4c3e381bb098a 0x1c6a070c05501c2)) (q (w 0x3843ad874705b2 0x236405e8b5081c3 0x6ee31d86b082df 0xb4e5b9841b0c51) (w 0x1afa16cc1d915d9 0x5ba0ddc6af0376 0x6ee0dd816f849e 0x1aea20dc50b172d))) (q (q (w 0x1e0c46c841d97ee 0x1ac220dc41b0d7e 0x110608d86050bca 0x106e05f86290836) (w 0x36c35783e90d61 0x178c35c850b0836 0x1afc5fe83528837 0x1ac220dc41b08be)) (q (w 0x31ac20d44e38856 0x18a422081ba8837 0x6ee05f80d901a2 0x110622f84e30d7d) (w 0x36422041bb8376 0x6ee0dd83e70d5e 0x5443028119180d 0x1540dd841a8883))))) (q (q (q (q (w 0x5be005816e8377 0xa7c4a0850b1439 0xefc2f8441b9556 0x6ec00c841b09c7) (w 0x17642f285ea8837 0x10ac2fb4533877e 0x10ac3a445438bd6 0xefc2a1442b8e2e)) (q (w 0x14cc05f83bf88be 0xefa299c0190236 0x106c29983c1014a 0x31ac0dd801900aa) (w 0x74c58443bf80aa 0x5bc16682cb03ba 0x5be1df80d901c2 0xe3416681dd17b9))) (q (q (w 0x1b8a0b7c16f08be 0xb2c0bd824f1296 0xf060688633059a 0x117c165824d1779) (w 0x9340bd43c18782 0xf0220dc2cd0596 0x24a20b7c3bf02de 0x2d8422b43c1817e)) (q (w 0x13c00c855f1716 0x117c215804d071a 0x5bc08581bb0782 0x10ae1278b508783) (w 0x474319855f0b26 0x364068879b02fe 0x2bfc0fb82828a67 0x7de10a811d049a)))) (q (q (q (w 0x7dc08c85930f95 0x64555855f051a 0x14cc22f838d0566 0xefc0dd816f0782) (w 0x1be429b86ec82df 0x6ec0ae816e83ef 0x260c5f1855e82df 0x2fc38d85e50c2e)) (q (w 0xb720ddc7470a16 0x6ec22f87570a16 0x1d3a0ddc16f0e8e 0x117c19942dd8a6a) (w 0xf06009841a877f 0x5bc0dd85338b2e 0x117c05f85e48377 0x46c30b871b0666))) (q (q (w 0x165c05283be8667 0x1d1c28581bb0666 0x31cc3c1416f82de 0x1ac20ddcaab053e) (w 0x1a3428583338efa 0x1a722a1c6b9077f 0x1c5a242c1bb090a 0x1214578850b1022)) (q (w 0x5bc00c80550a86 0xccc3464485817e 0x1a4c3be86ec8667 0x164e26187968a8b) (w 0xccc5048545115a 0x2fc24280d90f36 0xcce0b7801900aa 0x111400083910e6d))))))) (q (q (q (q (q (q (w 0xe461fa80c10892 0x6427181bb0031 0x121626189fe8377 0x22b43cb84d50716) (w 0x138e23f850b042a 0x8d401b83231775 0x59c02985458126 0x3c1c3877f00f2)) (q (w 0x11241c586f30e66 0x101a2cdc1150c26 0x10fe34e853f087e 0x8542af852109a9) (w 0xf7c1d0843f0b6b 0x166c1f283e70ae6 0x1a7438b853f022e 0x1542a181bb09c6))) (q (q (w 0x3840b783330032 0xc8c5e3831c8667 0x1e42a28397072a 0x150a21fc053001e) (w 0x5bc02a833302ba 0x1ae402a83be8667 0x18ca1dfc16f00aa 0x3fa2a2c6250a7e)) (q (w 0x25722cdc0b302ce 0x6bc2cd88d50a7e 0x151412880d1050e 0xa7c63787eb18e6) (w 0x6be5558429051a 0xa1e00c8783042a 0x15cc63789590a89 0x1e0c14383e507ce)))) (q (q (q (w 0x9442d2428780aa 0x1e644df80db05b6 0x169638b869d0efa 0x1e644df83e512b1) (w 0x169430988ad022a 0x1a742c883f30e2e 0xefc199816f050e 0x1ac2143c3bf02ba)) (q (w 0x7b404743338a7e 0x24c11a8323063a 0x59c1c28325012e 0xe1c1c5877f0de6) (w 0x1e644df844901ca 0x45430981bb0abe 0x104027800f0e2e 0x150c3c18733008e))) (q (q (w 0x5bc0708055050e 0x38640f8872811f 0xe2c37984c30e8a 0x1dbc2da857301b2) (w 0x1e0c34e808f07ce 0xa1c2a1810b0032 0x11aa047c05502de 0x150c00c808f09c6)) (q (w 0x15ca047c05502de 0x3961f283e707be 0x164408ac0ab11c5 0x6ee04782870f06) (w 0x29405680e5035d 0x6ec00c82150a8a 0x5bc1438543011e 0x1542a1815d00aa))))) (q (q (q (q (w 0x59c21f408f82de 0x1a8444c8782835f 0x23e047874702de 0xe3a0b7c4c51715) (w 0x6ee0ec82d1049e 0x45c0a080c30721 0xa1e01a800c8187 0x173459881671775)) (q (w 0xa341448429033e 0x26fc5e7850b05d6 0xa1c048438f8f32 0x173402981671776) (w 0xa1e39982090436 0x2f3c2858065071e 0x17c421b8799137e 0x104420a86130186))) (q (q (w 0x45c4ad8445081a 0x1b5431c803d0e2e 0x1732061c50b0e62 0xbac10d828700ee) (w 0x241420684150c26 0x3645e780e50742 0x1c5c06185230ede 0x1e644df8af10a16)) (q (w 0x6ec02a83530abe 0x1a3429e8a288187 0x6ec25a80c2850f 0x132c37940c3811e) (w 0xe3459441bb8716 0x13e404b438f85b2 0x17342658167066a 0xbac08f82090436)))) (q (q (q (w 0x3641f0855f0a46 0xf941f3876f0ae6 0xd4c3c181bb12a6 0x1040478055071e) (w 0x13ba061c0c3008e 0xb640b741bb874e 0x23c06184b505b3 0xd4e28e85da8187)) (q (w 0x8dc16d80fb0161 0x26fc12883ab12b2 0x16444d180db0abe 0x16521c7c0c30f06) (w 0x5fc31985370856 0x61c07482b08723 0x6141a98b9d0306 0x15141c881858792))) (q (q (w 0xcce199868c86a7 0xe3c1a983c10969 0xe3e061808f00aa 0x1c121c8c7830b21) (w 0x24741ef43bf9616 0x1c5c3098415077e 0x2b405281190f06 0xefe1c780c30722)) (q (w 0x2b405280e50a59 0xefc3c1838f0722 0xe4602a808f0186 0x2b40b785b11145) (w 0xa2c0b184f2877f 0x11ac2ad847f18de 0x2ac05280ad077e 0x30c1c7839106a6)))))) (q (q (q (q (q (w 0x2ffa061c08f00aa 0x574169416382ba 0x57435642d382c6 0xe3e0ae86b886a7) (w 0x57422043918f06 0xfce0ae86288783 0x10a606180550721 0xa1e169815d050d)) (q (w 0x10a2169c15d0665 0x23c02a80c3050e 0xa1e16c8a668187 0xa1c2cb83bf14cd) (w 0x10a601b8092850f 0xb7220bc0c3082d 0xb441278757098a 0x299a168ca6703b2))) (q (q (w 0x23c20b82d10a66 0xa1c20b42d18186 0x23e061808f05a2 0x30e2af89410719) (w 0x1dc2143c92f0ec1 0xb46352866b042a 0xe1216ec46d03f5 0xc8c1928397052a)) (q (w 0x6bc05d8139081a 0x7e42ea806500a6 0x20dc4ba897b1666 0x1b9c3a080bd0ea6) (w 0x1b043ac866b042a 0x1a941c6879b0016 0x157c168861b0986 0x15436086a5050e)))) (q (q (q (w 0x21fc37d87590cd6 0x30c38f866b0d4a 0x36c4fe40bb811e 0x168c2af879b071a) (w 0xe3205dc08f0176 0x2ec0ec855f110a 0x7440cf80108273 0x2044cc887d105a)) (q (w 0x157c3cd838d01b6 0x23c3a081390b46 0x132c05d40818176 0x406083f68273) (w 0xce418485990b3e 0x2fc03983e1066a 0x11241f28773086e 0x1b0439f86e50c8e))) (q (q (w 0x1d2c28b803d00aa 0xf1c20784110716 0x157c3cd81390df6 0x1c7c3ac80810d4a) (w 0x3ec158403d811e 0xa2c058819f04ce 0x9441d5823712b2 0x168c4d1890d01b6)) (q (w 0x23c02a80bb007a 0x14fc20d86a4807b 0x1bea039c6e70e3e 0x23643ae4081878e) (w 0x30bc29f85370d4a 0x14fc38f40bb8e3e 0x2ec03940c18d4a 0x228a01ec08f007a))))) (q (q (q (q (w 0x130c040407392da 0x157c1c68073017a 0x46c30d871f082a 0xf4085808f0eb2) (w 0x21cc11e82c280e7 0x1a943358773017e 0x1b04039871f0ea6 0xf7a040c08f00aa)) (q (w 0x1dcc1f280bf14ae 0x1c7c1a7838b0892 0x1d4c04084cb0df6 0x1b0403989a30216) (w 0x23c01e875900aa 0x1a942618bd08103 0x131433541398e3e 0x23c03980810272))) (q (q (w 0x1cc08a85a280e7 0x2f2040c03d011e 0x157c1c684f3098a 0x168c05680ab0102) (w 0x1ce047803d00e6 0x46c2618a110cd5 0x13da040cc2f05b2 0x17e404085a3077e)) (q (w 0xf42ad870d07d2 0x45604780730e3e 0x2042d183bf09a1 0x23c01e8073022a) (w 0x57404780730182 0xf602a808f0d82 0x1e0c38b4073897e 0x3641cf85f08103)))) (q (q (q (w 0xb5c28f408f817e 0x12f443f86f2822b 0x157c578850b007a 0x16b2061c0c30032) (w 0x12fc0614139822e 0x2e2a061c081007a 0x12e43cb41af8972 0x6bc4a0803d046f)) (q (w 0x1d32061c0c3007a 0x2bc428586b9022a 0xa1e25c803c822b 0xa5601e84b905d9) (w 0x2bb2168c1850f85 0xeb40c282ed809a 0x93c4518935015a 0x2f414a80c300aa))) (q (q (w 0x2ee219ccb550613 0x23c07043978612 0xe5c578850b0e8a 0x6419c80c30216) (w 0x23e18487970102 0x142c08a8bdf0e2d 0xf425f808e8187 0x3860558ab4811f)) (q (w 0x157a047c287011d 0xc26285811585a6 0xe3c28589410229 0x45614a808f00aa) (w 0x4541c783c10611 0x1ada047c08f00aa 0x2ec486411582ba 0x18da05dc08f0b46)))))))) (q (q (q (q (q (q (q (w 0x12f45e8430985ae 0xf438f89410d4a 0x19ac02a86c102ba 0x1ce03980bb011e) (w 0x1e6c38683e90bf1 0x268a05dc4d109ee 0x1cc14a82510776 0x1c7c05d86a50a7e)) (q (w 0x15404786c102ba 0x1e2415f407380e6 0x12fc03940bb85ce 0x2b4c0134073807a) (w 0xce600286a2852b 0x13ca0ddc4fd0375 0xf6a1cbc2510756 0x250a1cfc3050602))) (q (q (w 0xeee22c817f0fe2 0x1d1a1dfc2291625 0x199c1e0c68517b6 0xedc1e184f087ef) (w 0xc1400989e28823 0x143c3414417860e 0x10fe3d2893a8837 0x19c2220c7a50abd)) (q (w 0x15843ad4459906a 0x10bc390446d8ad2 0x1c62217c7550dfa 0x841f0410d821a) (w 0x2c843904025804a 0x1d6225ac7550dfa 0x1cd2271c5610ac6 0x2412278c6f11642)))) (q (q (q (w 0x1a42eb44f78f4a 0x147e2878aa08a3b 0x148e37d850b0de5 0x2fea296c3a109ed) (w 0x146455045338f4a 0x1c9c58f862a8a87 0x8bc10484388b33 0x329c59685ec8873)) (q (w 0xd4e1a986ee8b3f 0x1c9c2d2c15d0d75 0x16e60ae86b08b6f 0x152635682d70a91) (w 0x19f22ccc5990e21 0x8543d345c3931e 0x17be0a7860c8bb3 0x17c63d284e318a9))) (q (q (w 0x1ac231bc7a51405 0x1e94222463993d2 0x1ac416b810c8c77 0x18ec59085b6821b) (w 0x106c3a94649821a 0x19763d280550837 0xf1a331cb210e35 0x148c2af466782ba)) (q (w 0xd3c45b46958976 0xc4418984228d47 0x1cc63fb8aa08da7 0x103425d852d11f5) (w 0x1cce36982b30f8e 0x1e94222852512c5 0x13ec12f87bc8a4b 0x11142a383890766))))) (q (q (q (q (w 0xd743d282d7088e 0x12ec05e88910846 0x1c4436586ed0a4a 0x138420682d70e66) (w 0x97e3e482b30f8e 0x1ac43568b210d75 0x16da12fc40d04be 0x97c1a9840d0d46)) (q (w 0x16e438843898f4a 0x12e412f83890767 0x1e94159821084bf 0xe261598bb48423) (w 0xf7a27dcb210e4d 0x112c0c0452592d2 0x224429688fe8303 0x1f1c20684bb017a))) (q (q (w 0x8f442545478566 0x1d40e6883a8d47 0x12fc02a88070cf6 0x1c6437684bb0e2e) (w 0x146433d47378f4a 0x1f1c3c1871e8e97 0x159439b84c10e2e 0xacc12f87330e22)) (q (w 0x103425a425f8f4a 0x10ba12fc25f0972 0x8443a6442f881a 0x1ffc3b0842f0982) (w 0x113a108c721022e 0x1e941e8442f901e 0x113e296842e87a3 0x12d6360850b0d71)))) (q (q (q (w 0xe263d284e30711 0x133a296cb210835 0xc242cc44cf8a42 0x133c3244521881a) (w 0x1b0435d838b0946 0x148435686b30d7a 0x434271840d0712 0xe22086c25f081a)) (q (w 0x18dc33144cf84be 0x1f6400f845a8a43 0x1e9427186ef0a46 0x1d1231bcb2108b7) (w 0x7c28580190992 0x14b431b87270ea6 0x138c206838908b6 0xe263d2810d04be))) (q (q (w 0x1e9427180550be1 0xacc3e3810d0712 0xe3c061410d84be 0x1f1c220850b0e4a) (w 0x1b02061c4e30566 0x30c184c72d0612 0x30e086825f0982 0x21221c4c3ab04a9)) (q (w 0x1e8c267445b842e 0x97c27180550982 0x30e3d280c3021a 0x110428584c10e2d) (w 0x1c7c27182b30f8e 0x1c5c28584ce8be3 0x434061871f0982 0x1bcc28c86768187)))))) (q (q (q (q (q (w 0x133e03a8b1c821b 0x1a1231bc157078d 0x16ea331c7470a32 0x1e9420246f38a32) (w 0x13043aa834f080b 0xacc3e3840d0e5e 0x30c3ad87210dfa 0xe84482425f84be)) (q (w 0x1f1c20686d311f6 0x97c06187210566 0x11b43b040c38f4a 0x2a6c54c864a84bf) (w 0x142c488446d93ca 0x1cde02a8c208e67 0x15223aac7d90abd 0xacc3e3840d0976))) (q (q (w 0x16622a4c4c10f92 0x10342a484bb0c92 0x30c26087c907ca 0x192640487288a93) (w 0x13da3b7c50b0e8d 0x11123b8c2b30f8e 0xe843b887110b72 0x1f241f280bd11fe)) (q (w 0x1ccc39247718f4a 0x1ccc1c8863c8e67 0xf9418487a50f92 0xc2425c85f08613) (w 0xacc3e3840d0ee2 0xc262a480c3077a 0xe4635688f50bcd 0x1fe22a4cc6b0889)))) (q (q (q (w 0x18aa2f8c7a500aa 0x1bbc393834f081a 0x1d523b8c7110e67 0xc243b8856500aa) (w 0x1dce3d282b30f8e 0x14b451a85210e9d 0x159402a87730a8e 0xacc3e383090ee2)) (q (w 0x26a290c7a5081a 0x171c1198463006a 0x28d4222871b02b6 0x5a429086ed184e) (w 0x1f1c20683fd00aa 0xd9c369842707ca 0xef4211836f06da 0xc2406187710aca))) (q (q (w 0x179a061c7a50566 0xe2c38d45219226 0x1ffc39b452d8dda 0x151e3d282b30f8e) (w 0x15963d285c30e49 0xc2406184c10a8d 0xc2628c84408187 0x1c5a290c7a50a41)) (q (w 0x30c10845478e96 0x84628c868a8187 0x1bd416a81cd0581 0xb063568a0f0c12) (w 0x1e942e1c2b31771 0x101e3d284068e97 0x2c8a3b8c7a30e95 0x62160c7a50582))))) (q (q (q (q (w 0x133e3d284bf099e 0x10220c5c18b0e89 0x102630d87530222 0x1dce3fe8b410d79) (w 0x149a3bac3290f29 0x1de63fc87f702c2 0x1e943888a3f0889 0x10b621685e68f03)) (q (w 0x31d42938bef0ff1 0x183c58f891e8f0b 0x1ac23c3c7a50e4e 0xf1c3fc45ef8bde) (w 0x18e43c0478998ea 0x1c9c45c860e8c73 0x133c0b187868f23 0x20438f42c18582))) (q (q (w 0x1e5c20684bb0582 0x2063d288030566 0x1f642f380d90271 0x182416a855f1272) (w 0x200c37786ad0df6 0x1e9465241398f4a 0xb0406c85ac8583 0x1e5c3c284fb0f4a)) (q (w 0x200c3a581170566 0x1acc0a7860e8583 0xb0409c416382c6 0x4e60b182b30f2e) (w 0x1bb4160cca30e21 0x103404081630272 0x1e9440186948103 0x278c05384f28273)))) (q (q (q (w 0x200c2e144cf87be 0x2c840c544fb8f4a 0x103427d84bb0b5b 0x4e615987970272) (w 0x110428584bb0e2d 0xacc3cb81390e3e 0x1e5c22741399006 0x30c210841f0566)) (q (w 0x16b4291444f881a 0x113e206874b089e 0x113a27dc15d0fed 0xf1a040c0811006) (w 0x1c442e1c71b0b72 0x103409c80810dda 0x4e63d281408103 0x4020a0c76f0eb1))) (q (q (w 0x18ca34ac0b301a6 0x1e943be476f80a6 0x1e9e25c87728f0b 0x2f62203c53f080d) (w 0x200c04087ab8982 0x1ec629f87a50e5a 0x1c423d9c0bf0271 0xc444ca47b18f62)) (q (w 0x101e08b84068f7b 0x1efe37684b91945 0x1ef447d83a1080e 0x1ec4040840d0982) (w 0x10343c287be8fcf 0x1efe04087b11006 0x1982051c0a30e81 0xc8c143866181ba))))))) (q (q (q (q (q (q (w 0x13043df87a30146 0x200c04080c30fce 0x1d62143c7a50f62 0x251430747bf878e) (w 0x12d42af47e78f4a 0x1e9c0ae87a50a7e 0x20414387b10982 0x20614387b10b72)) (q (w 0x307a143c5190cf9 0x2c843ec47a78f4a 0x16643d3874b0cba 0x1bec59087528cbb) (w 0x16642b5871f0ad6 0x2f44ba89ec8f4f 0x11023d8c0c30976 0x1ff640087f18ff2))) (q (q (w 0x952404c7890abd 0x203e1ef84ef01a6 0x1e9402a840d0cb9 0x23ec1c48a3a8cbb) (w 0x15432e80190992 0x1ec461682b31002 0x19763d280c30102 0x205e38f85690e35)) (q (w 0x2f451d838909d5 0x29c06f43898992 0xf7c47984ef101e 0x1bb458d8a8c814f) (w 0x1e94159879709ee 0x2f419383e1017e 0xe841d5825509da 0xacc1c48019014e)))) (q (q (q (w 0x2f2053c7a5185a 0xc44275842f885e 0x13dc40b480f8626 0x29c02a880f0742) (w 0x30c20687b10cba 0x1e9415980810f2e 0x7c25d8770814f 0x12fc00c85990f4e)) (q (w 0x16663d28081081a 0x16640538801089d 0x113c4eb8718889f 0x95400c84ed0896) (w 0x30b440080550712 0xc8c40783ab0b32 0x29c2a784650942 0xacc04087970186))) (q (q (w 0x15ac37d40a78f4a 0x71426f43898dde 0x15ac55f41c588c6 0x8a421c444f9656) (w 0x1d2c1c481c500ea 0x119c52d84bb0f46 0x6405384ff0a96 0x1e9404080c3097e)) (q (w 0x20442ae44398f7a 0x296c0e28229095a 0x36405f84ff0a96 0x119c25f8acf12a2) (w 0x10e40618081014e 0x1e943aa44398f7a 0x1e240a88526895b 0x20043fe84ad0882))))) (q (q (q (q (w 0x200402a82b30f2e 0x10e4040840d0f4a 0x10be21784ce8873 0x73441b856b0e4d) (w 0x7363d282b30032 0x166638f856b0e21 0x1d40cd81cd03f9 0x1d2c4068389100a)) (q (w 0x12fc25d80190f46 0x101c376465d8f4a 0x1dc66138a348e97 0x1d2c27b87110e36) (w 0x103421783a10cba 0x108427e82b30f2e 0x10be05380c30872 0x38c32ec22909bd))) (q (q (w 0xf6c2798341067a 0x13dc2cc43418976 0x293456783410742 0xc8c21780551002) (w 0x119c2a584ff0872 0xacc2068797014e 0x29e3d280c30102 0x1c421a0c8010f09)) (q (w 0x13043d183411846 0x29c26280190972 0x120a1a0c7a50566 0x10be0c9818d08ce) (w 0x1c7c38d846f0e2d 0x133c18f844b0f0a 0x12e440082b307b6 0x10e605384c10f46)))) (q (q (q (w 0x1e943d188010ef9 0x9542458a928897 0x27940de855c84ab 0x9544bc82f505e6) (w 0xd5c0b48037135a 0x18dc0cd847f0bd6 0x1c4438d867b0e2e 0xeac22586ed0e3e)) (q (w 0xc7426087a30872 0x108420f84b9085e 0x131400c840d0682 0xacc0618081014e) (w 0x12e440042558f4a 0x29c12a80550683 0x1f62040c7a50102 0x1fe420d8527180a))) (q (q (w 0x9560628138814f 0x1112217cbf50d59 0xf94206878702c6 0x10e63d280811006) (w 0x1ac438888f70c19 0x103440184b90872 0x112e3d2808107ca 0x11be3938aa10ddd)) (q (w 0x11bc28584bb0e49 0x179a241c8030e5a 0x1cd227bc6ad14ca 0x15222a5c6f11542) (w 0x10841f2840d0ef6 0x120c27887a51006 0x112c04080c3081a 0x1c443bd86388907)))))) (q (q (q (q (q (w 0x12e424184f18e2a 0x103422584211006 0x185a225c0810186 0x10bc51a86bd02c2) (w 0xafa217c7a5088a 0xb541d08915119a 0x1ca43f387250222 0x14fc39686b30c1e)) (q (w 0x50448485228223 0x1304088842f057f 0xf94206853f0872 0x1e94040844b0ee6) (w 0x1c444b2860c8223 0xf9420681110d62 0x21fa088c7a50102 0x1c94264801902aa))) (q (q (w 0x17b4377846f0a16 0x1dec3d587a50e5a 0x204391872d0d66 0x444210844b0ee6) (w 0xb563d2853f0186 0x319c51a842d0d59 0x152c222877b085b 0x31d2217c7a507ca)) (q (w 0x10e63d287d91212 0xe463d287730721 0x1112237c4c90b59 0x1e943b9840d02ba) (w 0xd3c50986068907 0x6424186bb0d7a 0xf94206839108de 0x45422243918f4a)))) (q (q (q (w 0x103421783910ef6 0x112c3b9808107ca 0x14fc06181110842 0x11121c8c7a505aa) (w 0x1e943b983e5085a 0x1bc451a8738885b 0xafa216c42d0ef6 0x1dcc1f2840d0982)) (q (w 0xb541c8842d0f4a 0x112c040840d0a7e 0x13c406181110842 0x112c3b981110842) (w 0x44604080c3081a 0x1eaa15fc4b30cb9 0x12e4400872d0a7e 0x30aa16ac7a50e66))) (q (q (w 0x1034222814912de 0xb54040811107ca 0x10241c443918f4a 0xb5420683910ad6) (w 0x28d430b43918f4a 0x14fc22281510c12 0x200402a80a70f4a 0xf9420683910f4a)) (q (w 0xe4616a81110102 0x10260a4896f0b3d 0x1e941f2840d088a 0xb54040840d0f4e) (w 0x1f4c210877b0222 0xe4604083910186 0x200429f84390abd 0xe4440080550f4a))))) (q (q (q (q (w 0x44404083e5081a 0x1cda16ac7a505aa 0x130425c87a51002 0x44616a853f0222) (w 0xf9420681510889 0x183438f87110ad6 0xb563d280810222 0x15ac1c8c1570f01)) (q (w 0x1dec2f5871f0e22 0x1c5420682d50842 0x20608880c30102 0xc04187890f082d) (w 0xacc040830b060a 0x30e3d28c208103 0x12ec088caf11541 0x2324127890085ab))) (q (q (w 0x1812216c0c3082f 0x10be35686bb1172 0x117a21cc4171841 0x7e2225c87d10d2) (w 0x22e2237ca05034a 0x1a7c3498697081a 0x137a241c0810c06 0x1d4a231c46311f2)) (q (w 0x138c12f44df9542 0x138e0a5825484bf 0x13c639085670d61 0x15262e6819b0b75) (w 0x159e12581d101c5 0x26922cccb4914b1 0x35c4c045ad96e6 0x1bbc64384f68c0b)))) (q (q (q (w 0x1c9c3fc8aa089ef 0xb342b382ca8c13 0x50e3d281428acf 0x1a4c34f851f0cdd) (w 0x16c0ef460f8d4a 0x1e94292463980a6 0x6ac06e887c8a4b 0x13408c817a8357)) (q (w 0x315232ecaed1282 0x6ac32e46f18f4a 0x1bc634b86f10e67 0x1cde346815d0d31) (w 0x44634981110d3d 0x10b63e480bd0859 0x10b2256c7c90959 0x1f2425f811116d2))) (q (q (w 0x12ec05e88910102 0x1c942a1867c8223 0x13c42af442d8e4e 0x1e9438b871f0a16) (w 0x4465b484bb0222 0x1a9c352856105a9 0xb5604086930d3e 0x150e3d187ff0abd)) (q (w 0x2da416a84bb1026 0x1c9216ac7a5097e 0x32b44244287850e 0xdb40e282090466) (w 0x19ec369842306ce 0x224425f865b1026 0x1a5c25d80bd0e2e 0x446088808105aa))))))))) (q (q (q (q (q (q (q (q (w 0xf441d081810921 0x1a4c34f86a70d42 0x4640bf4181881a 0x1f2439886ba85ab) (w 0x12463c484408847 0x1824211815d1011 0x1ccc3d287c9095a 0x109c040840d0302)) (q (w 0xb220c0c11116d2 0x108e3d6811902f6 0x1eb2256cb730b5a 0x16b616482cd0236) (w 0xb56165811b05a9 0x108a304c6490e5d 0x1e9422344238236 0x192621189a4888f))) (q (q (w 0x6042788b690de1 0x183a0c0c4270102 0x30942a544f184be 0x20b40e9887b001a) (w 0x6f421189a5059a 0x1d02211c2f505e6 0x7c278454b8a1e 0x1e9412f86990032)) (q (w 0x1e9412f875489e3 0x12460a484908c1f 0x183c248865d0845 0x13c432e825f081a) (w 0x2045b481110992 0xff2211c4270302 0x23cc1f183bd01ae 0x10345b4890a8923)))) (q (q (q (w 0x1b4c19784910742 0x5a415744918f4a 0x6240f282f50cda 0xb3416581df0496) (w 0x13c40d580030922 0x60421384c90102 0x1dc2157c4230222 0x1c44264865b003e)) (q (w 0x97c15786ed0e36 0x1e940c0811116d2 0x1a7c1e886a68303 0x30a157c40d0d26) (w 0x97c25680bd052a 0x44447f83a1055e 0x2244040842716d2 0x97c21c8181017a))) (q (q (w 0x224447f83a1055e 0x2da40888181017a 0x3102061c7a50102 0x1e9438f850b04be) (w 0x60408880c30e2e 0x157a088c4c50187 0x1304061418195e2 0x1a942b087c70302)) (q (w 0x6063d280810d4e 0xa5634c816511b5 0xabe36186670e5d 0x23ea1e8c4b90185) (w 0x150a211c3b7077a 0xabc37e44398f4a 0x103421c853117d2 0xabe1e880c30982))))) (q (q (q (q (w 0xf1c248c15b18b1 0x22d417a87c1044e 0x1cbc31b85fb02d2 0x10e42988be90dfa) (w 0x30c26083d1081a 0xabe2138181055e 0x105c1e8c49d15d9 0x30c26086d30846)) (q (w 0xedc1e18b46882f 0x44420b82ae8873 0x8545e541118302 0x1d1c0cd86848303) (w 0x105e29086ee855f 0x170a278c3c70d41 0x30c376840d0972 0x17aa290c1110e22))) (q (q (w 0x2a642ae45439096 0x17ac4f2885d055a 0x196c38d863706ae 0x1c4437684c50972) (w 0x109c20685210982 0x2ee2061c1110186 0x1a942b5866f0a1e 0x4463d280810d32)) (q (w 0x1a340ae84b909e1 0x1a640888693081a 0x312c32743578102 0x1a6434b84c50032) (w 0x4443d280810c06 0x13c60768130884f 0x26c04884f9008e 0x14c0fd820905de)))) (q (q (q (w 0x16f401b86950c4a 0xfec3ba83c702b6 0x312c31b85e102d2 0x1a84260869d0336) (w 0x103426284b90032 0x1a64088866f0d26 0x20434d83230842 0x1e940618357084e)) (q (w 0x7ee21786b08223 0x1c7a1abc0750285 0x2a8435d442789be 0x234226fc6b1085f) (w 0x166427945218f4a 0x183e3d287b48b87 0x314a312c7a51651 0x196e3d286ef1732))) (q (q (w 0x2a843a783c70e4d 0x1c9a336c803081a 0x19b4550861502c2 0x30bc2af466d9006) (w 0x1c441c58ae88d4f 0x1034336860d0e36 0x200c26f87a51006 0x137c3bc878889bf)) (q (w 0x137e25d840d0cb6 0x157a336c7a5108d 0x1e8c401855f9732 0x58435d46d38f4a) (w 0x2a8434141618c2a 0x1852398c67b0de3 0x5ca399caa1174a 0x32c17381fd05be)))))) (q (q (q (q (q (w 0x20f421e820f019a 0x1c5c14980750336 0x1c4c30687190e3e 0x1cc40b181fb0e66) (w 0x12fc00c86d3175a 0x137c20687a31006 0x200c21641738f4a 0x7ec5508b7883f7)) (q (w 0xb0616087a31006 0x200c550816103f5 0x196c16085ef0f46 0x58620684df02e6) (w 0x1bda0b9c0c50879 0x18fa0fdcbed1556 0x11141f882df07da 0x83c10587a505ce))) (q (q (w 0x185c3948293107a 0x7ec1ae840d0eb2 0xf1c396420b9006 0x1034105878f0583) (w 0x24c433e420b83f6 0x12e40fd820b06bb 0x108c26284250032 0x1ef40b084c1081a)) (q (w 0x2faa105c1630f4a 0x1acc356840d0972 0x584105816307db 0x1cb43c7872882c3) (w 0x1c6c550874e8417 0x1efc28783c707e3 0x103432d84bb0416 0x1e9426480191006)))) (q (q (q (w 0xe2c2da885e8417 0x1a0c29d84bb0d0a 0x19ec33b86890cfa 0x200c26480190416) (w 0x1e8c2af420b8f4a 0x2e6c38844458f4a 0x26c029864889bf 0x17cc0b380370eea)) (q (w 0x2fc06285cf09f2 0x20f421e82090426 0x157e3d284bf0032 0xeac3ba876f0135) (w 0x28842f58167006e 0x2fc06285c709f2 0x20f421e82090426 0x200c210855f1542))) (q (q (w 0x6406187d30646 0x111421387a5097e 0x82c3d181611006 0x1dd425642138222) (w 0x11160fd84f70cae 0x200c2068ca509bd 0x1e3c1f844f78f4a 0x1dd425680190d4e)) (q (w 0x1034109844509ee 0x1f4c19188030842 0x1e8c06181610222 0x19da109c7a50416) (w 0x1e8c109867b0de2 0xf02105c8030416 0x77408d82cf047a 0x17d41d587750b2e))))) (q (q (q (q (w 0x10f405f80c51442 0xb043ac42138f1e 0xb04109835c8583 0x131400c84c103f6) (w 0x1084206820b0972 0x58408887d30646 0x137a0fdc7a50186 0x82e1a9850f02ba)) (q (w 0x19f2109c15d0e59 0x200c10542c182ba 0x82e0fd82c10426 0x57439281810e51) (w 0x12e426280190982 0x7ec1a982c10416 0x10bc35641818f4a 0x1fdc358880307da))) (q (q (w 0x260c35d41fb8302 0xdc34a86290cda 0x1ea463583fb0eea 0x1fdc19181fb0292) (w 0x60435b86b10d66 0x58440181110842 0x5cc2f641618186 0x7ee21687108303)) (q (w 0x5ea105c1730be5 0xb2416581d915b6 0xbd2167c3ab09ce 0x94c50c82f101fa) (w 0xb3c47d84f307fa 0x16c42118b3713da 0x4440b087d30992 0x321c0af40fd8186)))) (q (q (q (w 0x20043778b990fb2 0x11ec556415f8f4a 0x14ec2f542cf94a2 0x8a43b2435d8be6) (w 0xd9c1b681c5045e 0x108c2668b37084a 0x71606187d3017a 0x52465287910e21)) (q (w 0x57c16784ff10f6 0x1bba0afc7a51002 0x18521e0c7110f22 0xf021f6c66d18a2) (w 0x29c1f643f19946 0x20041e0865b07e2 0xbcc4e48630814f 0x29c0a4814d0783))) (q (q (w 0x640e284bb02be 0x4440b0840d01fa 0x1492053c7a50186 0xd2c10583d9069e) (w 0x136c07182f10386 0x153c4c584ed09ae 0x3f605e8b370fa6 0x29a0afc8e50591)) (q (w 0x13942a740a78f7a 0x82e24e84970592 0xfb61d584e702bd 0xbc4104822d14d5) (w 0xfb447d83fd0f82 0x127c0e481d51626 0x10944f6836d06c2 0x82c59b89750f7a))))))) (q (q (q (q (q (q (w 0x29c26084c50032 0x58408887d30a82 0x11f2053c7a50186 0x166406f834710c6) (w 0xb2c27284e712aa 0x13fc43d81271396 0xd8625d8327059e 0xbd431881e50b59)) (q (w 0xd840b488b50eea 0xd863e983230842 0x1bbc1c48c87082d 0xfb464681fa87db) (w 0x3f42a141fb8f4a 0xa340fd8557100a 0x153c26c84db05e2 0x5243d185c309ce))) (q (q (w 0x8f405e8b3710f6 0x1e9425f801907da 0x6042b585f881fb 0xa340fd88051096) (w 0xafc071822f05e2 0x6407e8769068e 0x1e8c3e98323097e 0xb2c11e816b0292)) (q (w 0x2f459b887b024e 0x444053836107da 0x1e9420680c302c2 0x109c29484de81fb) (w 0xbc42cc828d07ca 0xb3c10084f509ce 0xfb407e84cd1002 0x21ec09382cd0596)))) (q (q (q (w 0x2f459b87a3081a 0x30c0b080a706c2 0x79442240fd8222 0x22d43ba82f50c62) (w 0x17fc510418182d2 0x49c0b589f9140a 0x6459b887b0292 0x60407e84c50416)) (q (w 0x1f4c05384210646 0x1e94061811102c2 0x3f611783be814f 0x1e9433084bb011d) (w 0x4441fd82948223 0x1a64352868d0ada 0xfec0b283c68223 0x1a6408886a1080a))) (q (q (w 0x120c191869f069e 0x1a6c34b86930f2e 0x29c0618081081a 0x5163d281448223) (w 0x235c5764161940a 0x59652683971282 0xb440c0c2ed1281 0x4441e481ab03f7)) (q (w 0x291c0fd420b814e 0x93c1e4820b099a 0x596053811102ca 0xe5c1dd847713cd) (w 0x2c16d83ab01a2 0x5960538165000a 0xc740ef877510d9 0x1f4c0c08a47004e))))) (q (q (q (q (w 0x594210865d15da 0x30c088824f0872 0x53c4a64111814e 0x180c34686971896) (w 0x20408884c50032 0xa7c14040198f4a 0xf9425c85e10d42 0x1a7457886610eea)) (q (w 0xc8c34c84c1011e 0x29c06180190842 0x1a342b6869b0222 0x663d280810d4a) (w 0x112c06e81810309 0x117a0a7c2db07fa 0x2f3c56882a9000e 0xc64262814f01b2))) (q (q (w 0x93c3de84c1084a 0x6408889890872 0x244237414f814e 0x21f442d801d0046) (w 0x37401381c9100e 0x19745768127025a 0x12e40a784c51282 0x29c08880191312)) (q (w 0x762b586988033 0x643d286a500aa 0x712088c081014e 0x200425d84bf0f7a) (w 0x64053811100aa 0x49c283412d8f4a 0x1544008acf025a 0x444053824f0596)))) (q (q (q (w 0x49e3d280c30032 0x76c25c84c10659 0x444093824f0592 0x6605380c30032) (w 0x13145f38bdb0ca9 0x15b428f86db0982 0x4c45186230d56 0x13cc11e8009001e)) (q (w 0x29e3738307060a 0x10941fe80f71169 0xc3c185839f0fe6 0x1b1c34880a7061a) (w 0x6604080190d9a 0x20628785150eb9 0x20434385090d11 0x291c06d817a814f))) (q (q (w 0x1e9422440c38516 0x49e3d281468223 0xdda096c7a50815 0x1e941bc41478f4a) (w 0x5963d28a0a829f 0x252a0c2c7a51259 0x1e944a941c58f4a 0x82e3d285ca83f7)) (q (w 0x22b2140c7a507d1 0x1e943c142958f4a 0x7e3d2801e857f 0x152167c7a50769) (w 0x1e9404740558f4a 0xf63d2803c811f 0x1ca168c7a50b69 0xc1c40a40738f4a)))))) (q (q (q (q (q (w 0xbb60cd827685b7 0xc363758b7d0ced 0x1a0a187cb7d0bbd 0x19c0a24319869e) (w 0xd864248704865b 0x2ea21bbc0670b89 0x8419c43799712 0x8541378aaa8673)) (q (w 0xed6443814e84df 0x4421ddc4c90f39 0x1d41dd43bf8ab2 0xfb63d983de87d3) (w 0x1e721f8c10b0271 0x13241c643fd8996 0x102e26386f8880b 0x51220bc4bb0719))) (q (q (w 0x85435f43b5876a 0x2043438559003e 0x3744d844238e56 0x10b603a814e884f) (w 0x1afc00f84050f39 0x1cac04086870ab2 0x10bc0ae872a885f 0x11165b6870a8873)) (q (w 0x72c25382e50925 0x1c720e5c55b0ab2 0x44e32186e10226 0x44c55582990539) (w 0x1c421786430e76 0x3642fb84050cd2 0x10e40408687088a 0x2fc21181cb0272)))) (q (q (q (w 0x1be426187510872 0x206202866900ea 0x1d2404084bd0ead 0x101433480750df2) (w 0x19a403a86f9098e 0x10e405f8145080a 0x44e1df872a8103 0x2db438583e50769)) (q (w 0x72e202866900ea 0xa665b6832b0e15 0x156414ec2d10221 0xe2c20542d18ab6) (w 0x105c3ab872b0226 0x1cac1c581ca8227 0x72e08984170eae 0xf940e582990df1))) (q (q (w 0x5741c680810226 0x10a2040c72b085e 0x44e20f83230736 0x72e040856f0881) (w 0x24465b822d1429 0x3ae07580ed016e 0x1afc11981cb0ead 0x24407a85748397)) (q (w 0x11c08d8c6f0396 0x174c2fb86bf00a6 0xa661558a148397 0x1da4113822d0212) (w 0x3ac04980910276 0x2172172c6e30e7a 0x16c1168a150556 0xab414c43b58c32))))) (q (q (q (q (w 0xed41dfc2ef0533 0x8400d82e500b6 0x1afc05281cb0b2a 0x6e30c85d30bee) (w 0x16c14c84810c31 0x3ac09841cb8c32 0x422075c6190396 0x4c20e5c1330ed2)) (q (w 0x8b450a82e5816e 0x32da045c3bf0116 0x3ac045805b09e2 0x17dc2e986190036) (w 0x5240ab815b02a2 0x285200dc15d0d7e 0x2852045c0b7107e 0xa6407f80351532))) (q (q (w 0x26a045c2990116 0x22a075c1010ed2 0x5442e9861913ca 0x57435f814902b6) (w 0x55c2fb401b8036 0x1d4093401b8036 0x6e00d872a8117 0x115a14cc5630881)) (q (w 0x12642a943b586d2 0x13143ce43bf859a 0x1be41ab8668880b 0x42c00d84c3098a) (w 0x31bc5b58b8b077e 0xdee03a837a877f 0x1d72205c56f0501 0x93457e44178ad6)))) (q (q (q (w 0x108e04786c0849b 0x11021a6c34d0259 0xd3c096442f8a6e 0x111651889668873) (w 0x1b22224c9b708b1 0x52421b444b873e 0x31ac0aa86b288af 0x11be401844088b3)) (q (w 0x1d3223dc5170881 0x14c4553448398b6 0x125e3d084408927 0xaac2f481570e01) (w 0xbd2253c14905e6 0x27242538585045a 0x1c02253cb4f0292 0x129e25385c502b6))) (q (q (w 0x22d2256c5690e19 0x103431d44d7855a 0x4a4010810089b3 0x1396017809b0132) (w 0xd2a042c4bf0109 0x146c341434b8052 0x18e41e244f18e0e 0xe4e1c98446878b)) (q (w 0x1e8427bc66d0dfd 0x13e6383870d0ad2 0x13e2283c0ad0759 0x8c0d845178982) (w 0x147e1f882ca8363 0x5b43058b270bc9 0x1c1a292c2f302d6 0x1abc14a853b0986)))))))) (q (q (q (q (q (q (q (w 0x1bac1bb87a10a4a 0x2aaa14ac65900ea 0xa5437f4525894e 0x85442442958e02) (w 0x150e32c86790d5e 0xbcc380816d08a1 0x220c14a86790a86 0x196433c819b052a)) (q (w 0xa5428b8704852b 0xa342928658852b 0x5ac40e4451852a 0x20b42ee860b1626) (w 0x1c0c085810f059a 0x1f040b689c88a4b 0x182c0b583c48a87 0x1494166882d1396))) (q (q (w 0x129c09c810b021e 0x11443578543164e 0x43e5ab82950a82 0x14dc3d084ad0881) (w 0x140a087c10f0e16 0x145c1b0429583d2 0x43c2e28377042e 0x43e37f86590cf2)) (q (w 0x43c3878563092d 0xd84087857e86c3 0x43c26284f8821f 0xd8645d854e821f) (w 0x23021bbc39d0a05 0xe74518882d0952 0x1c042b584f6878b 0x1c343d084b90e0e)))) (q (q (q (w 0x28aa087c10f0e12 0x11462a884ef0cbe 0xb22256c24b09fe 0xeb227bc2cb1182) (w 0x13e616584f301c2 0x1afa281c3b70a0d 0x6f4605450797fa 0x11ba28bc2f505e6)) (q (w 0x132401e452585c6 0xb6453f846e8abf 0x165c13c8adf1742 0x1ce44e682c915da) (w 0x9e60d381a9033e 0x200c0a08be30881 0x7440ff8b131562 0x67c39c827903b6))) (q (q (w 0x10bc38d419f8352 0x9e65d0844083ff 0xb6608c811b0b2d 0x1d5a2b1c80100a9) (w 0x9e20ffcba103fe 0x1d5c3a785350992 0x67c2b1880310fa 0xaa45f9419f898a)) (q (w 0xa9423742798546 0x1314264814117c6 0x5540a242a597e6 0x15d60ec8a308553) (w 0x1c240aa88a11059 0x1af42ba8a310186 0x9f436f82a50542 0x9e42fa819f04f6))))) (q (q (q (q (w 0x30c0e882c88187 0x11ba061c19f04f6 0x1b7c02382071432 0x9e616682c90e72) (w 0x81c50b880303fd 0x14d413c89e10042 0x2b3426484c50e9e 0x2bb4121827f0eae)) (q (w 0x1ce436f824d0592 0x2f445141ff833e 0x76c30f81a9135e 0x124c38d424d83b2) (w 0x90c4cf875b04be 0x132c10182830dee 0x76c0e8824d159a 0x30e061819f03fe))) (q (q (w 0x67e06d80dd0b2d 0x7fe38d81170d41 0x80e3ff8ad71001 0x1102121c0651091) (w 0x1264517424d8a2a 0xbd452a8c4884f3 0x9fe033845a84fb 0xba2141c3e70c75)) (q (w 0x155c03a81f9056a 0xd7c1b242a1842a 0xad60b38a5e854b 0x276a174c401028d) (w 0x7da1b2c54f003e 0x116e03a84018986 0xe2c0fb84c31715 0x111c0d7872b0eae)))) (q (q (q (w 0xefc206872b0aae 0x312412b401b8036 0x7de1b2801f0952 0x111212bc7c11169) (w 0xd96637855700aa 0x3fc081834910c9 0xefe08c81308693 0xdda1c8c5570721)) (q (w 0xdde5c58b6b0932 0x1e74062845b0289 0xbcc0a48b8b02de 0x1dac2e3445b86ee) (w 0x1e7422d8c7902da 0xbc410481c902de 0x14dc33d837705e6 0x7c38843778036))) (q (q (w 0x6c29b855706ee 0x1c421bbc16f0f3a 0x1e745c5855703ee 0xddc4e682c902de) (w 0x6c29b8c6f16d6 0xd961bb836483ef 0x183463c84e30cf5 0x7dc240816d15d6)) (q (w 0x42c1b282f105e6 0x31bc1bb82c9059a 0x7de00d85370e2a 0x100410a85571355) (w 0x1c44260871708fe 0x6bc38d8b8b0e3e 0x7dc283801b0a6e 0x217a00dc16f0f3a)))))) (q (q (q (q (q (w 0x5b404d416f87ca 0x1cbc30386fc835f 0xd9600d844083ef 0xdde63584590bd9) (w 0x1c92200c07510cd 0xd7c1da444d889a 0xed60e981f086bf 0x1ca208ac1150e45)) (q (w 0x25c222cc8571576 0x52431d4247848e 0x120626f86ee88b7 0x7641b81cd0039) (w 0xaf20e6c3191231 0x1ffc02a42bd847a 0x1f943dc844e8633 0x12f42b1444f9952))) (q (q (w 0x1bbc1c4801e8927 0x158c25f879d0926 0xe2625e8388803f 0x12cc2a9801909f1) (w 0x21f2249c24f126a 0x332a015c02b0052 0x2b743f640238046 0x5fc18288a289bf)) (q (w 0x2bb41f7850782f6 0x16c423c845e8a2b 0xfbc145894101c2 0x2f21f7c24f000a) (w 0x93c145847907a2 0x154c2108ada87a3 0x10ac1588aaf0f2a 0xfbc0158aed0ebe)))) (q (q (q (w 0x119c14581b91282 0x93c14284ed04d2 0x10ac0c081788857 0xc1414583ef003e) (w 0x5e612783d11146 0x93c0c48b4b17f1 0x2bca1e8caed0302 0xfbe43682b11696)) (q (w 0x9c06a80dd07a2 0x5e40c08aed0a2a 0x259a0bcc01f049e 0xa3413843d1831e) (w 0x11e60c085148857 0x13b65c58027050a 0x77a28acaed1715 0xc0c789790b62))) (q (q (w 0x16c45a845359716 0x2e2c002800303be 0x154a29bc51501ba 0x7a4436851715f2) (w 0xc27685370322 0x2da429a80d5000a 0x2c4a28ac2cb0a2a 0x145423c44df89be)) (q (w 0xf9c29445159716 0x1e7422181788a6b 0x21f457681c9032e 0x25e229bcb8b0a2a) (w 0x7440d484df017a 0x2e2c28a887d0372 0x2bb429b8b6909da 0x1c4226fc7971716))))) (q (q (q (q (w 0x14ec2db44ed9722 0x14de27685158b72 0x75c28b822514a9 0xbd43e982cb009a) (w 0x1e5c0a485370592 0x14268457596d2 0x15fe2ac85f089a3 0x200a1c9c56f0725)) (q (w 0x15ac047444f889e 0x15be1888774811f 0x23ea2afc4bf0abd 0x144c2174585873e) (w 0x108e4018422885f 0x1392289c50d0c49 0x146417644e582ce 0xf160c783c485db))) (q (q (w 0x13e2140c1570501 0x200c29944118822 0x44e0b3811289f3 0x1102074c0e90721) (w 0xc542b743918ada 0x14ce2b482be862b 0x102a2b0c5611115 0xaac003440b82ae)) (q (w 0x2e0c341456d855a 0x1d4c29787608adf 0x166629d87448b2b 0x3221acc36306b1) (w 0x7945a543638336 0x1b3429d86da8b5b 0x16e629a8b748b6b 0x2f4a10dc21b0ae1)))) (q (q (q (w 0x137c4da87970aea 0x1e5c1d5815e8b87 0x67423480bd09e6 0x15e42c5827103ea) (w 0x43c270855b0afa 0x6765c584df0b86 0x6640bb84bf1135 0x30ca0bbcb8b09c2)) (q (w 0x16342c181770992 0x83c2e0879d0482 0x3340ce81b30432 0xb8409c81430196) (w 0x155c17382eb05be 0x4945c5857509c2 0x5de2ad855708ba 0x26d20ccc5751155))) (q (q (w 0x5de26f819902ee 0x170c087857507d9 0x5de0bb83e509be 0xeac3cb812502bd) (w 0x137c2e1810f02ee 0x170431041259716 0x137c092817502e2 0x137c14989b4824b)) (q (w 0x1832092c12502e3 0x13ca0bac6150a76 0x5de3cb8b8b05aa 0xeac2d5811b0595) (w 0x137c2e1810f02ee 0x77a0bbc7971716 0x1ec6184199952e 0x824530419d8a76))))))) (q (q (q (w 0x173c1b484e48367 0xca40d988bd063a 0x35c018819d005a 0x14a41f283f506ba) (w 0x68429d86db0ab6 0x1c27684cb1732 0x154c2a884f509fe 0x15d40cc81d10596)) (q (w 0x170c08787ef0376 0x1e5c0b88b8b09be 0x14ec0bb800316d2 0x1e5c164812502ea) (w 0x66612a835c82e3 0x5dc0b88323062a 0x2da42ba853b0db6 0x2e2c2e1810f0fde))) (w 0x4940ba84df136a 0x2e3 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,15089733908562725388294),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,133605495595214),(13,1982587),(14,1053944579064078379),(15,12953509966),(17,1094477526070321287),(18,118761685377159),(19,1094477526137757831),(21,1094484123408851079),(25,65289410570967669760229511),(30,8855473083909187567713),(42,12953510016),(57,8486326517309591519329),(64,16241320050),(65,117659959230615),(66,1085480769491648646),(69,43433863626774),(71,1035928528602734689),(79,282270278373146871828672757766),(80,990879889489027212),(81,15436914807),(83,16241836151),(87,8929174493463661822102),(93,3712052378170168827653900531400730),(94,15705358563),(96,12483256440),(97,1080966727188471920),(100,544983387358937113),(112,133605830647955),(113,1026919683100868776),(114,63475689917244338323857497),(116,553996086655270937),(117,310374242490502703344517289643383903584392),(126,8892357570357997478059),(134,1035941176207663182),(135,14362787926),(136,576514084523606048),(137,42041723991979902756866033048003657868),(138,15369502753),(143,12483526811),(144,83018429882400),(146,70728728042355326303051802),(147,1745010702),(149,121508115734677),(150,549489187821797402),(156,2147696662),(159,3210089270789955305489),(160,131956831346800),(161,2147696654),(162,2147663886),(163,43985767317518),(166,10470162465),(167,43985767284750),(175,102816283852946),(176,927820691229900822),(177,12886179873),(178,8389599347),(183,977343248056573984),(184,70728728042355328048177178),(185,355814610286411801),(186,128653330440220),(188,133603213631566),(189,873792345753075846),(190,873796743799586950),(191,124804368777350),(192,133603213631627),(193,873791246241448070),(194,70376932171831),(195,873797843311214726),(197,128658296463466),(202,107214464712872),(204,8633760841263086829594),(207,8855405529915917942896),(210,1080969473349263407),(213,8966158069546815512711),(214,819750800968704134),(215,62871263855890825760309384),(216,1035927981531652239),(224,131957033476273),(226,70376865292379),(229,310372248648528833011484091986929035346056),(230,70728875571255427971072017),(231,36574359938868021761269815),(235,1053939631262097546),(239,1053937981860438154),(240,1053944578930204810),(247,119310837670039),(251,9298086822850157166606),(253,544988887132012576),(255,131953878499355),(257,16241762433),(261,35737282199569),(264,1135007169977966695),(265,8053596193),(269,508942495779127313),(282,4868293345967603203088656224075916),(283,16174760059),(284,1080969475564880016),(285,544997684567400496),(287,11289920813158069854226),(289,644071375254192175),(290,1053955572167016561),(291,1094475326912929942),(294,70376932401207),(298,30238717460505),(299,7121285480150742540412),(300,62125561430033),(301,1089973376620322962),(303,16913399937),(311,35969712453515984687718432),(316,1139544862049525898),(318,76473413397078220452659344),(319,508963386433069073),(320,4722897960958096498713),(321,4722911471757045719072),(323,126456051982432),(327,1349355716731938515893365635073846723798679586),(328,4169256924873861890073),(330,1139543758712709291),(332,68727664984177),(333,4464648029931456340016),(334,2596450523211174891448663126958112),(336,37178638273130614130860064),(338,7564079388915934544008),(340,35735805804558),(343,8855473083357954695207),(346,65289410557456870878118033),(350,806203161198420015),(351,70376932450407),(352,100059920646177),(353,481935191867539503),(359,837748698682490902),(360,299617459219596615550576746528),(361,864793391291703329),(364,8855279414832968810608),(365,16376553667),(366,4390798024131817627662),(370,6678442016945235763340),(372,4538317926931043573774),(374,463901001544753174),(388,70376932302903),(390,7896134305131719491634),(391,6715299437806151417880),(394,118210990121095),(396,16913014967),(401,9335079443521531822237),(405,1040450275608486038),(406,25840670916625),(408,1035945575865450695),(409,105565599522880),(410,1035941177416278150),(411,1035945575462789254),(412,133055336538247),(415,810742502202245148),(416,1925249),(420,4624936620792319960538468557439124),(421,70125667467947568205463687),(422,914297800673083418),(425,113262583201825),(427,43433863675930),(428,130307833028746),(429,128656686538890),(430,128653062004760),(431,1090000316467355818),(432,1139540460647653546),(433,4464575984431777832985),(434,16241393782),(442,481935193277063238),(443,12886147105),(444,8412557569709464420508),(445,43435675926575),(452,16174293070),(454,16242229367),(455,1035933474257379361),(456,67078330433601),(457,508960090381090833),(459,1094498968694874259),(460,7711671320714378879023),(461,8892357580805304238225),(462,139104060121269),(463,14497276099),(466,12470512451469814947858),(470,117661972979858),(471,133055135768722),(473,12885639201),(474,8707705472689860870283),(477,1892398),(479,6899802945829347680396),(480,9334921798840191492241),(482,9335137971623983227054),(483,508960090381475872),(485,102815948316811),(486,463918595744325646),(487,48384350765111),(488,1089973926376087722),(491,58337017233056073467568161),(494,68916704763853643288092819),(500,15502794767),(501,14362542169),(503,601696894358133357827086024842),(504,10402136086),(505,7084207325725359611937),(507,594280738807008908822534692914),(510,1695790),(512,7895891063472908525600),(514,1925166),(515,50583642456123),(516,132504104402977),(517,4353940561485768613913),(520,8966135554849025515698),(523,133049564938337),(524,102816485163155),(525,128655075237994),(526,128655746359360),(529,8486367065649156202560),(531,972895730905047175),(532,62871558931738411075223692),(533,833230805940977702),(534,43985767284783),(535,70376462442583),(536,12953518113),(537,680106771759169623),(538,3837386685927263756335),(539,50031738748942),(540,4501487489178541875226),(541,47830903496718),(542,43433863675926),(543,70376932450359),(544,8590934134),(545,43433863757862),(546,1089973926577488042),(547,576514084792041504),(548,105565331324985),(549,14497112150),(550,1053968764360220768),(551,132503433379969),(552,9335151513211137122482),(554,138554908754137),(555,88516793425934),(556,131955220938833),(557,725149915261141080),(559,73450729886136376067539078),(561,72846488431842885293703328),(565,126456320450662),(566,9298028294199628144764),(567,12885901430),(568,1089998668676251814),(570,4353895526037841174575),(572,1094477526070386822),(573,70376932302935),(576,1053955571093258336),(577,138553901146214),(578,129205099520078),(579,13282196222757367775272),(580,131957033582792),(581,837771247731761298),(582,131957033337000),(584,1134986279189749793),(585,626471111014292578127358386349),(586,486447588594638895),(587,117659959033978),(595,14362001441),(598,1139544310750339253),(602,126456723071040),(603,1080994218401956012),(615,73450582442805770187129014),(616,8486470650642897944723),(619,106114214764697),(620,995365892903338016),(623,128655142830203),(625,30238516133913),(630,15704481888),(632,1053959972763656298),(635,1053945129088696492),(636,105565331079232),(637,864791192000012321),(640,128655343706208),(641,121510397894811),(642,1053945129424298158),(643,73449143448125039587704966),(649,67078330261591),(650,1053947874176147489),(651,1026926829993549984),(654,1134986279256711183),(655,102816282837014),(656,43432856961041),(657,126457662595150),(658,8188248129),(659,100066028085276),(662,1080977166776877137),(665,67078330392679),(666,4464643554371925893176),(667,128655746359329),(673,7121285487297299619964),(674,837749804301860987),(675,126456051982426),(676,8486322008206566809616),(677,15368904759),(682,8855504605810728960144),(686,98967590600794),(687,824254948069867617),(688,563016481593196636),(689,16107708599),(690,1035927978444275808),(691,8966144543353965183130),(694,8412584594056007590023),(695,1135035761172635702),(696,508942495779258400),(697,117660630597718),(698,128654806835233),(699,497712046973484638866670493838),(701,14942159955973048975366),(703,12952985696),(704,1035947225669755014),(706,8486475169637500305608),(707,14942313105852063088706),(708,8523368657783107240086),(712,1035908187906162790),(713,13893058683),(714,138554169581688),(715,1080944184179867760),(716,1053968764897116251),(717,55616380669045303061651592),(719,10201727009),(720,702641815480746012),(721,80273610948728),(722,1053947873035296801),(723,7932973744041330139274),(725,1053922586415644778),(726,124806449422474),(727,4353724365610353369110),(728,1859759),(730,15705071739),(731,128655746220065),(732,450645841891638573720920129562),(736,544971292731129894),(737,128654806835287),(748,4169446081556575019022),(749,684627416971264024),(766,47832447057946),(770,1040450275608043655),(772,1135039063197065312),(775,30238717452302),(782,138548935098401),(785,819735405792378934),(788,864771402066083904),(789,50583642390587),(791,927821796849270862),(792,9334921798841869369497),(793,80273610948698),(794,869293694867210286),(795,508960090381475865),(796,8633859946850014077069),(797,576514084792107040),(798,563003285842886688),(800,48384350666807),(802,4464621029226963206169),(805,1135006073687965820),(807,53332421091342),(817,1080990366620901488),(818,139104530170037),(819,508960090381475905),(842,65289927079803932852248712),(849,806209208243904537),(889,819734305005428752),(923,105565598990369),(945,783705507583754289),(946,1026923531458674856),(947,508960089509019718),(948,1026942225639678146),(950,126451421356128),(955,12550815771),(957,8412692696941886718105),(959,8855473062466563088465),(962,70376663769147),(965,8412670175645416308881),(966,463901001410535466),(967,4464621008333423632416),(969,38690090871222505516490808),(971,15704998011),(972,126458199482487),(973,15436791927),(974,1425454),(975,12214788183),(976,14362787959),(977,15436529783),(980,12886081569),(982,8965991420966902775942),(983,113811668656262),(987,118211795427475),(989,139104596893867),(990,14832705692),(992,7121285487298574753916),(993,963850593868234838),(994,1085473625417785504),(995,16912957563),(997,707150362641645626),(998,80273610948704),(999,1135035756072149085),(1000,1139531664957218976),(1001,2072805),(1002,16980418780),(1003,85768349687833),(1004,113261912449102),(1005,106114617548960),(1006,1040432131183337622),(1007,117659958714422),(1008,105565330866233),(1009,14362271840),(1010,132504104575136),(1012,117660227395642),(1013,102264246067216),(1015,16309330098),(1016,100064149061728),(1017,14430003350),(1018,133053792837696),(1019,105565331054656),(1020,12214788192),(1021,1089988770453708864),(1023,2064513),(1024,1966209),(1025,1572993),(1026,12214870070),(1029,10469769243),(1030,15436095590),(1032,50031738748950),(1037,16912711773),(1040,101717040799896),(1041,6494024117452704669832),(1043,1035927975893524519),(1044,65289669010057027776749704),(1045,1053921486031511568),(1046,102816753819802),(1048,1053944579265749130),(1049,806209208243904534),(1052,4353895502947090292758),(1056,4353895502947090317359),(1057,4722875449006535221295),(1060,463901001410535438),(1061,531455546046693401),(1062,139102986346675),(1063,1067420189077553226),(1064,45943645788899282629476374),(1066,806209208243904550),(1068,1067450427056726096),(1069,8855301948225745174700),(1071,508960090113040416),(1072,563012083009585200),(1077,968389382498336903),(1078,105565532823704),(1081,8486326530506415587462),(1083,100616656593031),(1084,6383294111765882896523),(1085,869294795721539736),(1086,1094477526070509718),(1087,409871000759820320),(1088,508932598966394894),(1095,5608467799828595417175),(1097,553978492321464352),(1098,118211594494102),(1099,819750799357165583),(1102,8154384215269987958920),(1105,1094498968359362743),(1112,1099011914909532372),(1114,106115221397657),(1117,134702725243050),(1118,43432856993809),(1122,1040449725517127830),(1124,1099011914909311159),(1132,8966176068551893532811),(1140,55616491349509745386070151),(1144,47832447057934),(1145,118761685926023),(1160,70377133752411),(1162,544999334170386520),(1163,139103993299117),(1164,62127709175825),(1169,1040450275608510671),(1170,896278454763905098),(1173,4501442453732627988506),(1177,436899197472923677),(1179,544983388030165042),(1184,133603213631642),(1195,85217990074400),(1200,118211594018951),(1203,1089973926376145066),(1205,1089989871509561545),(1207,132504104468625),(1210,1139544311555875029),(1211,972895730301067417),(1213,1139544311555612853),(1214,1103448436743397464),(1217,129205166907531),(1219,65288746528717261354746001),(1220,1094503914618151085),(1221,139104597450925),(1225,64383048328715367900954771),(1227,409875398806396960),(1230,1040449725315375251),(1235,139104530301109),(1241,138550679920694),(1242,128655075270710),(1245,16242098295),(1246,869296444452053046),(1248,1135009371148714034),(1249,133603213615274),(1250,869287647553724561),(1251,106115020095641),(1252,106114483224721),(1260,7933036814230610911367),(1264,873796744135131270),(1265,8966135548799832473746),(1266,106114483200145),(1267,8486470663288824971398),(1273,132504104665261),(1275,8744666513181148037259),(1279,113262180917326),(1280,1035927976296177703),(1282,113259361722383),(1286,7674710322558048206881),(1289,927847080649941007),(1292,564559297937638673671957897362),(1298,864790096045736000),(1299,1135040711928258738),(1301,121510397894802),(1302,1067481768238899372),(1304,102816753819818),(1305,833262149740863630),(1306,549504033309335631),(1308,594269251760900024081905549337),(1311,83569394008153),(1312,1026919682631073959),(1313,73450730012249808406995078),(1315,968374537145409671),(1318,1974499),(1319,435806883542358030672054009992),(1320,1139544862251368620),(1321,76473561182699992212930731),(1324,7969961829223346929810),(1326,4464621031976145002543),(1331,131953878589552),(1332,139104597450987),(1336,66800715464475091397607563),(1338,9298212923638247186507),(1343,106115221545133),(1346,896308694488260742),(1348,8855364996965891448886),(1353,65288783476248604570755208),(1354,927841582420713487),(1356,106115020071065),(1357,106114214731921),(1360,576525630670856271),(1362,68727597654071),(1364,4722803382617142657056),(1365,508942495779250208),(1366,869294795453210776),(1367,1135040711928217778),(1368,106115154485424),(1369,131949382230128),(1375,98967590600824),(1378,85772310077578),(1379,819740354534367366),(1380,995384038738034832),(1383,132504104657065),(1386,133054732361806),(1387,139104463233197),(1389,10470252679),(1391,8412557571359201657000),(1394,4612194984015663161404),(1398,133603213631658),(1400,126456320417850),(1402,1139539910891856045),(1403,76473598085224479904440492),(1405,1139544862250885292),(1416,102816082665619),(1417,1026919682631098536),(1420,8486430115490425069607),(1423,113256879095883),(1427,117659959230487),(1429,98967590600800),(1432,1035926881885814886),(1434,1035927977906790439),(1435,1139544311555645621),(1436,43433930907686),(1448,1094498968627724434),(1453,43433930907690),(1458,65288746582760457151651976),(1460,16913350779),(1463,138546518958173),(1464,391843407305375761),(1470,47832514355250),(1474,126458199982199),(1477,16242262139),(1479,15369650290),(1481,8855256872091256094734),(1484,128656685883470),(1486,7158165463545855164550),(1504,12483518599),(1506,584374197137547169209099985036),(1508,481920898216353809),(1512,7600599040355358597152),(1514,842259452384034912),(1515,8255176763),(1520,8154420235271450837128),(1521,131957099815024),(1522,133603213615258),(1524,138554572234864),(1529,1080962878159519856),(1541,1026919682966642856),(1542,126456051982451),(1543,837755299107913761),(1555,12214788186),(1559,15704481912),(1561,128658296496230),(1563,106114684493969),(1569,138550679928951),(1573,927843781712404495),(1579,102266796171322),(1580,138548129783824),(1589,105563317608481),(1594,131953610121328),(1595,1035927980054863896),(1597,102266796204086),(1598,85772108308513),(1601,391856601444909081),(1615,869295894964707473),(1621,14362271834),(1629,132504104444049),(1633,1080992565912625264),(1642,4612194984014521950225),(1646,4612194978517702271008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577123 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xc5427680e906b9 0x3a6366840d0646 0x154c16481e909ed 0x2e2c3f780e90996) (w 0x4943cb817102ea 0x137c2e1810f16d2 0x88c05b8c0a81d3 0x5de0b380910276)) (q (w 0x4a402e877b0201 0xbc16482cb02ee 0x1d42e3879d02ce 0x1b340a188bd00ca) (w 0x3a45cc801901ae 0x2e2c2e1810f0fde 0x5c412a835d02ea 0x49426f89b50f2e))) (q (q (w 0x1f2c16540e98aea 0xacc0ba817101d2 0xd72074c1250f2e 0x154c0f487c109c6) (w 0x23142d6801905e2 0x2b141d580e1017a 0x15043e586330c1a 0x26d45c585c3021e)) (q (w 0xb2c02682b309be 0x10745b487970592 0x5a428b412581d2 0x6640af81299532) (w 0x1fbc2ba8125000a 0xb2426f89b51716 0x4963cb80e9083a 0x1f020afc12915b5)))) (q (q (q (w 0x64178855303d2 0x38405e88c50b5a 0x169c0af85ab0756 0x170c08787ef0a82) (w 0xb2c0268b8b09be 0x1b6c5b487970592 0x26d42ba825482bf 0x14ec0af835d09be)) (q (w 0x30bc074841d024a 0x28b2074c7970eee 0x2b3c595412594fe 0x29344bd85530966) (w 0x213c2a9415f8632 0x12e42268727163e 0x7c1b9815f0e56 0x12ec18c80550aae))) (q (q (w 0x57e02a88010ad6 0x19ac38f807508ad 0x15422786a5097e 0x2f42494171803e) (w 0x7c1b98ad715ea 0x66625c850482eb 0x5c45678175157e 0x158c18c84bb097e)) (q (w 0x12e400e81f882e3 0x172403582090566 0x1e7400f8ab10466 0x1540b8856b097e) (w 0x66434c406b8ac6 0x1542b584bf00d6 0x1002035c56302e2 0x80c4f982a70032))))) (q (q (q (q (w 0x57c00f83731656 0x1ac3ce844f0292 0x5c402a856b097e 0x7e2b18acf0ac6) (w 0x15626f824f0f2d 0x1ae3ce84bf1001 0x17b20afc7d30ec9 0x38a0b8cc7d0fae)) (q (w 0x14c43454175909a 0x47c020813a8333 0x5b401c411f8246 0x1f6a082c1050206) (w 0x21ec635419d82d2 0xfd442f41a18292 0x1bb408b86928367 0x7d608b84388377))) (q (q (w 0x48a0fcc6f30b99 0x29d43904203808e 0x86612f8480841f 0x1bf43ad820f03ed) (w 0x83e108874c83ef 0x8460a4813702c5 0xbc2109c2130d81 0x178a111c55310b2)) (q (w 0x1acc35c86c11472 0x19bc28c869c8483 0x97e069859a84ab 0x1bf2153c77b0d29) (w 0xa442f342d58826 0x1d437b42df8cee 0x1c44298872e85c3 0x2c606980b085cf)))) (q (q (q (w 0x120c0cd8199104d 0x47e08f81348333 0x2da216ac2d50dd9 0x131c61943198aa2) (w 0x139c18c43ed8336 0x1cd218cc01b01d2 0x209a1fac7150a76 0x1542200c19b0b32)) (q (w 0x136c266443989ce 0xa4c20e812505e2 0x3a412789b5051a 0x9cc092c7970036) (w 0xc9c1928c2f0aa6 0x93c4da823d0ab6 0xc641ed83df017e 0x6c3cb80e916d2))) (q (q (w 0x25d423b80bc889b 0xc641ed844d063a 0xfd400d8b690b6a 0x13341f6879c8633) (w 0x6c074824f136a 0xfb413b444d8f2e 0x156c2c284cb0f3a 0x2fc12789b5047a)) (q (w 0x6c3cb80e907be 0xa4c111841c889f 0x2e641c58273051a 0x2f8c05f844f098e) (w 0x30bc27384b107be 0xc6418885510aa6 0x2da411e855b0aae 0x6c074824f136a)))))) (q (q (q (q (q (w 0x248a111c4ed0f2e 0x153a139c0bd09d2 0x139c192831d06da 0x9dc05f83df07c2) (w 0x26d411e85b50ab6 0x25d41fa8797049e 0x3a4111801904e6 0xff2139c01b16d2)) (q (w 0x88c00c827307da 0x6c074824f136a 0x1e3c61742238f2e 0x88a18ccbe304e7) (w 0x13b45cc836d82de 0x12fc1b68be287db 0xbd21b6cb9909da 0xdb40a485151432))) (q (q (w 0x3a412582530b6a 0x13b41fa801b0f2e 0xbcc156887a86db 0x52428a87d101c6) (w 0x3a4127824b16d2 0x113e1fa87970036 0xbcc17a81bd01c5 0x10044da44578fa2)) (q (w 0x1e5c00d80e9049e 0x12ec1f68be28803 0xdb43ce844f0802 0xdb6276801b0032) (w 0x131c26584bd0899 0x25f4617436d86da 0x10aa200cb690aa2 0x93c4da823d0ab6)))) (q (q (q (w 0x10ae3cb801b01d2 0x1034215845b05e5 0x30cc5f185570802 0x107428a82728803) (w 0x6c074824f136a 0xfb2139c4ed0f2e 0x13b428a827307fa 0xe2c227811084e7)) (q (w 0x10042638b990032 0x6c2ab8be304e6 0xdb411183e509da 0x12c409282708447) (w 0x8f42ad8553185e 0x12ec1b6824f136a 0x2da411184bd0032 0x49600d879701d2))) (q (q (w 0x43a111ca990299 0x1a6a138c573003e 0x11ca139c7150a7e 0xe2c356436d8ab6) (w 0xe2c35043ed8d7a 0x1c00885448803 0x9c22f442b801a 0x113e10282cc889b)) (q (w 0xefa22dc01f10f5 0x7342dd43bf8166 0x107422041cd8d0a 0x41c133810088bb) (w 0x65654d819488bf 0x11ba22ec80308b9 0x7c23744738a76 0x12060028a4288ef))))) (q (q (q (q (w 0xb2c166824b0a2d 0x94405287dc8927 0x114e22980e084a3 0x13361d383f907bd) (w 0x43c2fe87df0221 0x1a243ef891489bf 0x137c3bf85fd0d0a 0x19f226fc801021e)) (q (w 0x42c26f84e38bfa 0x122e087848b059a 0x1abc401847b0d71 0xe8c20344df883a) (w 0x4b608b812c8747 0x1742272c3e703f5 0x15400d450580ce 0x14a60aa85f880ab))) (q (q (w 0x21aa2abc4b900a9 0x2f5c34c456381ba 0x15ce26180548ad7 0x119c00d88c904e5) (w 0x2b44a0427388c2 0x15d612788a316a2 0x15e62f585310bf5 0x15f613684bb0f45)) (q (w 0x1cb22c1c26d0f45 0x161633e85ed0192 0xd3c48c84bf0eb1 0x1dc37d85d50e3e) (w 0x1d4c1cb85a300fe 0x10da03bc75d017a 0x1754352871f02b2 0x19403b807b0046)))) (q (q (q (w 0x1de3ae801f0d82 0x87c2ea81590ae1 0x81c519820901c6 0xa3413086c10e82) (w 0x1b040ac821a80ff 0x154c0bb89c08437 0x86c2ea802f113a 0x21b418a84cd063a)) (q (w 0x20c40f081e903ce 0xa3425f875900fe 0x291c144887d047a 0x1b9c00181a701ba) (w 0x1cb203fc01f0e82 0x5de00f88030abe 0x13840bb807700fd 0x1fe14b86a280ef))) (q (q (w 0x1cac040841706c9 0x5de0df82f68103 0x19420d3c129058d 0xcb20dfc01f0992) (w 0x11020a9c5bf02a6 0x2bdc52841e1970a 0x212c09f85ba83cf 0x2c9c187830d00f6)) (q (w 0x42c023823d0f5a 0x43c102844f0592 0x13245c284cb0292 0x12dc1888330808f) (w 0x10440c18553005a 0x2cdc0af82c501c2 0x43c21d830e827f 0x16ec03486768307))))))) (q (q (q (q (q (q (w 0x524087818316fa 0xb41988577003e 0x4fc165823d0f5a 0x7c17a828d0106) (w 0x70c0dc85410f82 0x7641788b3702be 0x57c0dc8047040e 0xbc414685410f82)) (q (w 0x12fc26584c505ea 0x7c26485b1166e 0x11e2818438805b 0x11c27584f50915) (w 0xb3416488210a86 0x16c401681d11622 0x150400f84c9097e 0xb617a814905e2))) (q (q (w 0x5240c489570acd 0x1b7a023c01f0cea 0x12fc16d86d712fa 0x11c3e0888f0992) (w 0x2400780130dce 0x43c17882f5005a 0xb63e98541003e 0x57c4e184ff14a5)) (q (w 0xb41128221043a 0x11e1128afa805b 0x57c02382011175 0x12fc0f340478442) (w 0xbc400f844503b6 0xf42023c02d008e 0x7c016804703a2 0x7c14a83d0805b)))) (q (q (q (w 0x7945564047831e 0x63c22d4083803e 0x154c2aa8aac827f 0x138a0c1c189003e) (w 0x56c39641d18b72 0x2df433e41e78baa 0x7440f3879303d3 0x20042a7823d09ea)) (q (w 0x7b408582c90f42 0x124c4e48517051a 0x43c17982f50fca 0x7c023818f0fa6) (w 0x80644b8142808f 0x11c0a481d1021d 0x74600f87a1051a 0xb2c11e853503d1))) (q (q (w 0xa3408781d10216 0x138a0e8c01f0f42 0x2004166810b0506 0x15444c587bb081a) (w 0x7c08781d109ea 0x17520e8c0470292 0x43c0e8868916e2 0x524016801f0f3a)) (q (w 0x8020e8c04702da 0x42c0f4c01f0bfa 0x74417881e5059a 0x43c023814902da) (w 0x60a023c02d003e 0xbc44f982271592 0x20c166813f005a 0x7c0238821008e))))) (q (q (q (q (w 0x17542a480c8808f 0x7c0a280670b66 0x1c6c299871e8107 0x204217801b0e2e) (w 0x9a4130880108a2 0x43c179887b078a 0x1fc209fc02d003e 0x2134206801b0c76)) (q (w 0x12b400f88010a3e 0x5241f5801f164e 0x28042c24183827e 0xbc41468b7c83a3) (w 0x19ea041c083045a 0x20c34285df0816 0x4fc0a487a1047a 0x744023818302be))) (q (q (w 0x43c016879d164e 0x524593851f003e 0x2c9a041c01f027e 0x214433e4183803e) (w 0x1e743d0872d1402 0x7460c1802d003e 0x1bea0f2c4bd0105 0x1e740f28b190192)) (q (w 0x796016801f021e 0x5240f2843d0f39 0x7960c1802d027e 0x51403a84bd0bcd) (w 0x20c3ce814903ca 0x20e0c1802d027e 0x20142ef82810cf5 0x7c3d081d1021e)))) (q (q (q (w 0x10bc33d40838106 0x19dc2638082827f 0xf1413e4183803e 0x14820e8c2f310f6) (w 0x60c00f8149164e 0xb400f85bb03a2 0x2042b4813e83a3 0x21ec4b784ad0d0a)) (q (w 0x74400f8689021e 0x524593843c827f 0x7c3268183027e 0x20cc27b413f805a) (w 0x8b417884c1051a 0xb2c26c81748307 0x1f4c09c810b1016 0x60c023880107d6))) (q (q (w 0x20c09f8149164e 0x11c00f802d0f42 0xf14178413982d6 0x60c0af81390466) (w 0x1e84023802d164e 0x4e609f8083003e 0x281459381490289 0x7c3ce8083098e)) (q (w 0x9e2041c02d0272 0xe74518882d009a 0xbcc00f887b04d2 0x5240f4404d8106) (w 0x42c00f810f05e6 0x18c401682f302da 0xd82041c047009a 0x136c0af84f7058a)))))) (q (q (q (q (q (w 0x9da09cc22f0972 0x51450284c70a92 0x4fe2dd851b019e 0xcb406782590d09) (w 0x7243ce801f027e 0x4fe165823d059a 0x1ef407383bd0209 0x12c40eb8003084a)) (q (w 0x924131854f14d2 0x8bc07e817504ca 0x20c16682cb027e 0xbc4179814902da) (w 0x11c02682570c62 0x7c08787d3005a 0x7cc00e402d8a82 0x27cc09c82f0803b))) (q (q (w 0x200c00f8804808f 0x200c02382cc809b 0x12ec420880c808f 0xb2411e8047051a) (w 0x200402685590ffe 0x7600e81f30392 0x202023ca270101 0x66c221404d89e6)) (q (w 0x7c40284bb101a 0x2004401801d0712 0x20e3c68724803b 0x7603583410039) (w 0x125a035c5fd021d 0x7422040fd803a 0x20209cc7a3020b 0x74488413f8902)))) (q (q (q (w 0x17cc29785fa82eb 0x1bf429786f48307 0x75e00e81e083a3 0x6120f0c3cd0905) (w 0x7426a4185803a 0x5640aa85b283cb 0x9c42ba810e82b3 0x80600e824c83d3)) (q (w 0x1b1a102c5310df9 0x7421f420780ea 0x87e12580808437 0x202110c4ef0101) (w 0x13a404042258f5a 0x93600e82ea8497 0x44212cc4e1075d 0x7431d4111803a))) (q (q (w 0x99627e808084c7 0x20213cc01d0a55 0xeac040427d874e 0xa2627380808503) (w 0x111a14ac01d09a5 0x138412d42c5803a 0x93e127808084b7 0x1fea129c2530101)) (q (w 0x13843fa42c789c2 0xbae451808085b7 0x202186c8d90101 0x25d4040430f90fa) (w 0xcc600e8aa0865b 0x2020e2c01d0389 0x13844b543419162 0xe2600e8aa886c3))))) (q (q (q (q (w 0x2b5a1cbcaaf0101 0x9c04043a789c2 0xeae4648080804f 0x2021d7caed0101) (w 0x743c243bd93c6 0xf3627089ba878b 0xe3215fc01d057d 0x138456a438d89c2)) (q (w 0xf600e803c87a3 0xce205dc01d0175 0x1384057433989c2 0x1ce00e8072815f) (w 0x29a070c0e10101 0x6404040a789c2 0x6ae0d580808033 0x2021f5c4cf0101))) (q (q (w 0x262404041818302 0x104627084708817 0x11ea20bc4e112cd 0x25040404425803a) (w 0xa0e00e8282885f 0x6a0bcc1790101 0x138422a401b89c2 0xfbe1f780808873)) (q (w 0x20221fc5070101 0x13841af444188f2 0x110e2708b8a86bf 0x202011c0230101) (w 0xac04044458fde 0x111e33280808057 0x1592227c4930101 0x11340404451803a)))) (q (q (q (w 0x11565f28080889b 0x202238c9c30101 0x74184445388a6 0xa7600e829c8613) (w 0x20203bc0770101 0x9440404479899a 0x11ee00e884284a3 0xd92240c5750101)) (q (w 0x20200ec01d09c2 0x91c0404365934e 0x2060f48080848f 0x30663d82930181) (w 0x4120f4c5110209 0x48c09b448b814e 0x122a249c0a10247 0x3e404944978036))) (q (q (w 0xbcc4f289bc81f3 0x18042ef85bb095b 0x5440ab815b0ce2 0x13360a4867d0582) (w 0x19f2267c1510cf9 0x12b433844d382b6 0x133c30042c18582 0x133e26985ba895b)) (q (w 0xb02269c9b30209 0xb0626784ad0292 0x62256c9b50209 0x72053c7a1014e) (w 0x5ac22744cf981a 0x41442a85c289ab 0x136613687e11402 0x43a26dc57d0209)))))))) (q (q (q (q (q (q (q (w 0x12ec26c44e191e2 0x13663ce84b90afa 0x12fc26c85150209 0x1f9425c810f0afa) (w 0x41226cc26d0292 0x12f400c44e38a8a 0xe9e25983a70aa6 0x4c259c3f30da1)) (q (w 0x1362273c009001e 0x24cc34c43a7874e 0x9b408786030d2e 0x136e11b84da89b3) (w 0x12ca1c7c38f0e49 0x10ca259c009001e 0x2a4c2cd84a707ca 0x5241ce836504be))) (q (q (w 0xcc42db4365806e 0x4c153443386a6 0x12a43cd8432854f 0xdc15383b306ca) (w 0x1ea400981150646 0x12ec21083770292 0x16c04d4365897a 0x21404c422b8456)) (q (w 0xd9411580110462 0xc8c1cd8037097a 0x5243d4811506ee 0x107c0058013000a) (w 0xaac1568010810b 0x1f4c08ac0130692 0x1840598131014a 0x13341d3896f0b3e)))) (q (q (q (w 0x5242108085003e 0x54430840618016 0xdc0d740858e46 0x296119839b063a) (w 0x180c0d7c3a30441 0x34c054860b005a 0x2c009800513c2 0x88405a81148443)) (q (w 0x18c05283c30c1a 0x8860058013081a 0xc44258836708c5 0x6bc26c43498466) (w 0x278406984a7005a 0xedc1e18711022a 0x8840528151016a 0x4c002840d02e2))) (q (q (w 0x5341a48063010a 0x13341d3800b0292 0x1860308163003e 0x2d615582ad0019) (w 0x5442d0411585ee 0x8452741af8f9a 0x2401780a517c2 0x5c408a8063035e)) (q (w 0x8cc1a484cd074e 0x58c0a68085003e 0x52031c0610292 0x136a00ac7cd02b6) (w 0xe9c2a0806304ae 0x216204801f099a 0x8415a83fb09bd 0x264097805307e6))))) (q (q (q (q (w 0x52425d84b9141a 0xddc01b806300c2 0x129a052c15d0f52 0x12e41fd841d0a26) (w 0x41208ac15d06ee 0x9a41308a6901d2 0x4545b2810909f6 0x8c451280b70426)) (q (w 0xdc115815d014a 0x52403187a906ee 0x40406b87cc814b 0x80a08ac12f00a6) (w 0x117c09880d717aa 0x44c1188b2b016e 0xdc1158115141a 0xe6c052814906ee))) (q (q (w 0x184259831d0f52 0x214031841f0842 0x39c26e834a8227 0x2d9422f8a93073a) (w 0x8ac03082311656 0x4560a48063006e 0x14c08080210f99 0x4545068099025e)) (q (w 0xddc01b81490226 0xc743d4839b014a 0x107c21080610966 0x11ba089c08500c6) (w 0x12e41fd84ed0fc6 0xc741cd80a50226 0x2143d483770966 0x18c210841f00c2)))) (q (q (q (w 0x130c00c40618fa6 0x6f4133800c80c7 0x802042c2f505e6 0xc407f40a58a72) (w 0x44e5b7872c8063 0x119c23081c50681 0x4563a087150636 0x4943a180630fa9)) (q (w 0x41438a801b0a62 0x7243c64115822a 0x66c2e08740825f 0x130411e879d1662) (w 0x9cc22284c50cfe 0x64c0c68a250036 0x11bc0b8c3f50322 0x8865988511035f))) (q (q (w 0x6440c681750c95 0x1d02115c7150326 0x8ae11582318a12 0x63425d83091661) (w 0x19fc0b881910326 0x119c230822b0756 0x8ce15e84448457 0x64c0c681910441)) (q (w 0x63451282d70466 0x1e7434d81910326 0x12fc25c84bb0e6a 0x64c0c6864b0456) (w 0x1c52110c7d30322 0x119c2a6840d080e 0x2e3c1d0869b08ca 0x5c411881048457)))))) (q (q (q (q (q (w 0x130405141718456 0x2b9438a40a3835e 0xb5c11087390e46 0x63451281710c96) (w 0x1cd434d81910326 0x8c41d540a38146 0x28e051846708c2 0x28c0b8c54b0cfd)) (q (w 0x7c0b840a3835e 0x1f32051c1150146 0x1ea403c811587e6 0x1e43c5838482e3) (w 0x1acc1cc8860831b 0xf439787270e52 0x1e741dc83b70aa2 0x132c1c3878b0986))) (q (q (w 0xc1425e8385098e 0x6460518427003e 0x1e431482a90bb5 0x2a405f819100ca) (w 0x3641ea8427003e 0x16cc14f85d480cb 0x2fc0ac824d0416 0x64600f81a501b2)) (q (w 0x6440a9c1530bc5 0x19425e84cb0f3a 0x19606c801f017e 0x5e20a9c01f02a5) (w 0x82c2e682cf03d2 0x131c3ce815302b2 0x3642b983730996 0x2aac0cf4153817e)))) (q (q (q (w 0x55426584bd0f3a 0x7c05486290bb6 0xa3406c83d5084e 0xe741b0804682b3) (w 0x2540e182b10076 0x2f443684b710b6 0x132c26384bd06fa 0xd4403c8427003e)) (q (w 0x3641ea804506aa 0x1940ac815304f6 0x1cb415f87248077 0x131c213857300e6) (w 0x2e7403283d5009e 0xc141ea84270076 0x1e6c082403b8152 0x131c01d8573008f))) (q (q (w 0x13e051818c8077 0xeb418984c7066d 0xec1ec80a90052 0xee051844e8053) (w 0x2e142a88b690209 0x28ac01484c70986 0x19605483ad0772 0x412039c1570bc1)) (q (w 0x2a66068095824a 0x130c09284c70271 0x252014c02900ca 0x10a418e40658986) (w 0x1e40278351008a 0x8d2022c0a30f16 0x14c027c05103a6 0x46c0a4803b0f52))))) (q (q (q (q (w 0x59c26a804e8077 0x13e051811b00a6 0x46c4fb80570769 0x198c1c981f880af) (w 0x4dc2068105050e 0x10c16640798236 0x10e08d812500f2 0x15c0718489038d)) (q (w 0x3cc07881690472 0x87c52c804f0086 0xe7c02682250076 0x28c05e83eb11e6) (w 0xe0449184c30996 0xf6c192837f0706 0x2a401488f30f5e 0xee01489230986))) (q (q (w 0x10e05181290599 0x39c25e801f0075 0x4c201dc01f0006 0xef2027c05902d2) (w 0x131c26184cf017a 0x3bc3bd804f0236 0x39c00780290076 0x28c00f800301be)) (q (w 0x15e00c811e8077 0x6c03cc01f0271 0x6dc26481ac8153 0x7c17781c10822) (w 0x46c02b80a90006 0x13c3bd405782d2 0x3dc02b80a3001e 0x37c07381ef01de)))) (q (q (q (w 0x13e01d801f0006 0x6202bc16902ed 0x3d445a40a984b2 0x3be00f800301be) (w 0x3bc08488790169 0x7c00180df02d2 0x4da027c0a3009e 0x22d202cc05914e2)) (q (w 0xc06f804f01da 0x160c082404f803e 0x47c00e801881df 0x46c0b488b501da) (w 0x39c06f803b009e 0x47a073c01f0006 0x46c0b480ed014e 0xc06f803b009e))) (q (q (w 0x37c45a80e7003e 0x1f1201dc01f0006 0x1f9405a404f855a 0x37c0b4803b116a) (w 0xee051801f0006 0xe22053c3170151 0x28c18e40a98f9e 0x37e051877a816b)) (q (w 0x42073c0a307b9 0x28c00640118146 0x1e0518006801b 0xc8a076c0a30ed1) (w 0x28c07140f18146 0x3ce0518ade81c7 0xe6a07ac0a31625 0x28c07540f78146))))))) (q (q (q (q (q (q (w 0x426051837881d7 0x145a0a9c0a30395 0x28c60541598146 0x636051878a82cf) (w 0x4a20c8c0a31481 0x28c2b641298146 0x696051842a8327 0x69a0d6c0a308ad)) (q (w 0x28c15341a78146 0x2160518084835f 0x1142051c5010209 0x6de276801f0992) (w 0x1b2a0e0c3d30b01 0xa419541c38a76 0xbe41bd40299246 0xbec09641cb85f6))) (q (q (w 0x72c362412d85fa 0x4b629f812c83df 0x146417f82f908e9 0x70c36c420b8daa) (w 0x1b14263820a8387 0xbe43b341cb8396 0x72c329420b85f6 0x4140e184c50397)) (q (w 0x146426486d48387 0x19ca0e1c1cb0386 0x19ca0e5c1c308ee 0x1b92110c1c30aae) (w 0xe420e5c1cb0a16 0x7c35486e50a16 0x1b540e186730442 0x143408242218976)))) (q (q (q (w 0x8c626486528457 0x88436e820b0d9d 0x70e0e1867302f2 0x1b2c0e1812d0d1d) (w 0x4b636a81cb0036 0x4b411881ef098e 0x70e26085b4825b 0x12020e5c3c50d61)) (q (w 0x7be00d8055093a 0x37414581a307dd 0x10fc013824f03de 0x3d206ec01f0036) (w 0x9c06e88770546 0x6c02a843f03aa 0x3d60aa843c81bb 0x12ac24d832d0169))) (q (q (w 0x37626880dc83df 0xc541ef828102f5 0x82e18880df0b4e 0x1af40a4844702b1) (w 0xb8400c80f5028a 0x17d45f4801b0dee 0x82c2fa80c50986 0x76c3ce86850dbe)) (q (w 0x130406e81dd0036 0x154a06ec1db03ba 0x6c5f481ef0032 0x37626186df01ba) (w 0x14b207ac3a91325 0x5661318111082a 0xb220f7c85f0fb1 0xfc418640f381e6))))) (q (q (q (q (w 0x5540cf80bf14ce 0x3642fa801f0d7a 0x93c661419f8036 0x3ca105c44301d2) (w 0x21cc0d180dd0816 0x130412780c3061e 0x6c533820b033e 0x67e06e82c881e7)) (q (w 0x279a0d1c4c317c5 0x49c2a880bf0512 0x1e7417082cd0216 0x3745f484c1098a) (w 0x2f8c0d1819f0032 0x5cc2fa420b8036 0x1e7408e814902d2 0x1a1426282cd035a))) (q (q (w 0x8f407983f6823b 0x47435e8759033e 0x6437b8be901e6 0x13140018253043e) (w 0x3740d1819f0416 0x2f8c2608be30036 0x37463a810481bb 0x212208ec1ab01e7)) (q (w 0x4743ce87470a0a 0xb3420b821d05b2 0x2a64094820917e6 0x1a140b482f509ae) (w 0x75420b4129803e 0x67e1708b9282d3 0x4120d1c6630209 0x37453341ab9566)))) (q (q (q (w 0x6b663a810501bb 0x15ea058c2810161 0x4b4000420b825a 0x87609685868003) (w 0x6b204fc12d013d 0x504082412d803e 0xae01581a2843f 0xdcc01481790345)) (q (w 0xae08e802a8347 0x886394815d0d79 0x16220d1c0dd0345 0xcd40828c75049e) (w 0x68e1f081a301ba 0x3740d18327043d 0x3741f0802b07c2 0x37408e821e8057))) (q (q (w 0xb6421780f281bb 0x88439481590c2e 0x37401583e5025a 0xdcc0bc81ac8057) (w 0xaa2015c02b01bb 0x3643ce85f505c2 0x2fc06e81ad0186 0xae09686bd0056)) (q (w 0x5a201dc00b0075 0x7c07240c3831e 0x3961c6810481bb 0x1332079c4430209) (w 0x217c3ad411d8402 0x57423686c2825b 0x175c0ab85fb0c3a 0x1cba0acc72f02b6)))))) (q (q (q (q (q (w 0x1cba0b4c6c302ba 0x7a20c7c5d702b6 0xb740f241a38036 0x9c2208284835b) (w 0x8742d441e9849e 0x14342394201890e 0x87e05f8276843b 0x8c6266821b0bf1)) (q (w 0x5243f2804f07ad 0x56c2e8404f8b3e 0x87e10f87f28467 0xc2c23e84bb0919) (w 0x65c0fe42358602 0x6242638207046a 0x5ec264879d0392 0x13040ef418982fe))) (q (q (w 0xc220c4c4c90312 0x4120cbc6330a62 0x188c28c84c50b6a 0x5ec0c48591087e) (w 0x18c21a87c2840f 0x18bc2cb855308fe 0x16d426184b90932 0x1b9c103879d0612)) (q (w 0x10fc31181970dd2 0x68c0c4859102f6 0x1b9a0cbc1890b22 0x138c2c881a38a16) (w 0x6260c4817b032e 0x6220cbc4c50b69 0x12ec37b41898026 0x35c017845e840f)))) (q (q (q (w 0x7c05284cc846b 0x8c600f8230814b 0x130c0d08019088d 0x55c00f857906ba) (w 0x143c00e81570462 0x55c00f84cd0bf2 0x6862bc810482af 0x6de0ab84c5036d)) (q (w 0x9d2118c14905e9 0x93626082399402 0x21602980850261 0x2f5404284190f99) (w 0x94e113822d1656 0x95e39681c50e21 0x7240ef84c10105 0x94c001825708e2))) (q (q (w 0x8b43ce8b2b0412 0x7c11c4083844e 0x1cb20efc57f0f3a 0x17b400f84cd052e) (w 0x1304051423982ae 0x20c11c857f03be 0x13340a48231018a 0x6dc0ab85ed003e)) (q (w 0x130441c86128107 0x13340a580c50a4e 0x20c0ab85ed003e 0x2520dbc1b70f3a) (w 0x17b40a5801f0a4e 0xa5c04181b702ae 0x52c00f84cd0c36 0x167c0ab85ed0106))))) (q (q (q (q (w 0x2a644f281948107 0x5244e280828297 0x65661b808282af 0x157455f8aa50c95) (w 0xf04113801f099a 0x35c47441b78292 0x61c08d808483bf 0x6dc15580b703be)) (q (w 0x89c0ab81490296 0x69a042c083032a 0x21408c80110492 0x65411381570106) (w 0x130c05e80e0810b 0x9ac21c8019098e 0x28409884210156 0x97c081808d01be))) (q (q (w 0xef2046c0b701a6 0x11426180bd0382 0x2861fc8019098e 0x28412d843904d5) (w 0x40c09d83fb01e2 0x2340c3803b00a6 0x7c15580b703be 0x151410d8abe811b)) (q (w 0x23400680070022 0x1334041814b010a 0x89c0ab8149003e 0x5445954085832a) (w 0x5244e4408d867e 0x2140418a9b011a 0x2141558430810b 0x20c11180858106)))) (q (q (q (w 0x3c0098014811b 0x56c2e740a18012 0x64c01880068157 0xec00a403181ae) (w 0x2140a6808301a6 0xc40f582f48077 0xab40bb80fe81c3 0x6bc54280e68207)) (q (w 0x2b4081801100be 0x104070803b002a 0x20c0a481350276 0x1060468085029a) (w 0xce1fd80d70065 0x17e1fd834307c1 0x17c01c82ad00ad 0xec042814d0106))) (q (q (w 0x8a40278b2a8073 0x1c942638018809f 0x1ca434c8533014a 0x4c40f38bd50ad6) (w 0x28408080df06de 0x8c4027814d0082 0xec01c80ff055a 0x21404680830292)) (q (w 0x59451a86fc80af 0x8cc03280190036 0x143c118804f00ae 0xab41fd81e701e2) (w 0xec01c80ff0202 0x20c00f84cd0292 0x23404280a1029a 0x218405540398082))))))))) (q (q (q (q (q (q (q (q (w 0x15e00c84590186 0x15c2b080c30c11 0x79c28780650032 0x8a40988bc10252) (w 0x7c266820903d6 0x5640468031081a 0x1040a4803301e2 0xe4042814d0142)) (q (w 0xc60a482f50106 0x52019c22f009d 0x133200ac007001a 0xcc11840398436) (w 0xea019c085011a 0x53201dc08301ae 0x1060418085116a 0x143c08285410921))) (q (q (w 0x21400f84cd03ce 0x28041b68104809f 0x1c9c26087250eda 0x6743ce876310c2) (w 0x7c26681e70a1e 0x13c1f0831f0e52 0x23405982ad002a 0x3ec042814d0066)) (q (w 0xec04180310082 0x1c9442483fc802b 0x116404380890052 0x13c2e4801f099a) (w 0x10407d80850066 0x5600a80830062 0x57c021812b0fa1 0x9fc2e4403b89ae)))) (q (q (q (w 0xec05184c10e4a 0x2340188015031e 0x143c0a48083029a 0x21400f84cd03ce) (w 0x52431a80330e52 0x1fac0824033811a 0x13340f3850f02b6 0x234019803b003e)) (q (w 0x21400a818f029a 0x5604180310292 0xc60bf817d072d 0x242019caf10209) (w 0x49201dc09906d6 0xca441440418982 0x17402d80b5000e 0x9404940438012))) (q (q (w 0x543d48149005e 0xdda027c01506ee 0x2e40214057802a 0xbc11a81070202) (w 0x13c02b80d70f52 0x540b180150292 0xc01181228087 0x1740a48093000a)) (q (w 0x412011c7a902c6 0x143c121838f0082 0xce40538023099a 0x824109800512c2) (w 0x1f403d879d0136 0x1740a4802f0126 0x1ea40b1800901be 0x541bb8043002a))))) (q (q (q (q (w 0x10600a87a88047 0x54020802f06ed 0x92c16484928083 0x21842db835f093e) (w 0xe1c001855302b2 0xda41b582a511e6 0x41c0de81670412 0xc5405a803b046a)) (q (w 0x2e407b8221004a 0xddc02080d70202 0x1ea4011800902c6 0x2d40538149002a) (w 0x634002831511e6 0x52406b81010172 0x1ea40b183770082 0x960118009002a))) (q (q (w 0xe201dc2d30ad5 0xcbc1f1825903d2 0xecc2988533071e 0x35c002855302b2) (w 0x3dc11083690426 0x4ec07d87a907f2 0x37c1b5814901da 0x940b180230012)) (q (w 0xdac249801506ee 0x58c01280ed01be 0xc004802306ee 0x2d2002c0150292) (w 0x16da011c7f3112a 0xecc1c383750982 0x1419a831f06a6 0x84a012c015067a)))) (q (q (q (w 0x12541dd40418436 0x13042db834f0946 0xe3c00a81690766 0x5410982210a66) (w 0x1ea407b80ed0aa6 0xddc06f836907f2 0x541a98737002a 0x25dc02084cc8087)) (q (w 0x54273804306ee 0x7141094025804a 0xb0406c84788083 0xe3c08285190a22) (w 0xe540c680df0052 0x541bb87a909ce 0xafc1094025804a 0x1b02021c015071e))) (q (q (w 0x34c09f404f8a52 0x640b2821280af 0x540788169098e 0xad202fc0430026) (w 0x94401c406587f6 0xdc425084950f3a 0x114c2db835b069e 0x7141a983b30016)) (q (w 0x267439b83b30426 0x2d402f805d0266 0x9400a814900ca 0x10c3db80d30026) (w 0x58c00a87a90166 0x540204039802a 0xa400a83b30032 0x52408f40298086)))))) (q (q (q (q (q (w 0xa400a81630072 0x2d40f68bc48083 0x25c01a8037001a 0x2e410882030126) (w 0x14c0148041016e 0x112c0b187a9022a 0x1400a81490792 0x3e2014c039004a)) (q (w 0x524108813b0406 0x6201bc7a902c6 0x9401b84c7038a 0x14c10983b30086) (w 0x58c0028039022a 0xddc00a80290f52 0x9600a803b002a 0x89408c80b30161))) (q (q (w 0xddc0128005022a 0xa600a84e702c6 0x1440b880190421 0x9408d800b000a) (w 0x1ea40b1802900a6 0x2d6c1a9400b802a 0x6f40a980b9031a 0xd441180930412)) (q (w 0x764024879d001a 0xb9427381c903a6 0xa408d87a900a6 0x9400a837702c6) (w 0xc9405a40378292 0x16400c80b9008a 0x2c02581370262 0xa408d8053006e)))) (q (q (q (w 0x58c1bb80250292 0x2e00a84e70f52 0x16c1df83cb0229 0xddc01280050292) (w 0xa600a87a902c6 0x261a01bc2cd0049 0xda01cc11d01b2 0x9400a81630236)) (q (w 0x5241a28038806f 0x2c00a87a906ee 0x2d41b382108073 0x6f40a980b90072) (w 0x12441184430126 0x3401a803703ba 0x940a4811b05ca 0x139c3d4816306ee))) (q (q (w 0x2e014800b002a 0xd412f81bd01d5 0x2cc17281330022 0x2c08a811901a6) (w 0xddc01280050292 0x5427387a902c6 0x92407a400b8052 0xad401a80b50022)) (q (w 0x6bc08c80d30166 0x14c02e811501be 0x1ea427380290016 0x540a4837702c6) (w 0xc2002c025000a 0xb45b4400b830e 0x16dc3cb8005001b 0x1400f84f1020a))))) (q (q (q (q (w 0x7c20d40118b4a 0x2a200ac125020a 0x5438c8011005a 0xa64cb869e804b) (w 0x1c1c01283e70ea5 0x343cb4025802a 0x1c640128028801b 0x1a0c00a87070022)) (q (w 0x4940064011803e 0x1cba00ac105001b 0x13b4082402582ea 0xc6006841c8053) (w 0x943884035820a 0xde0088726804b 0x1bea01cc0bf0175 0x1bb2020c3c70506))) (q (q (w 0x6142534043840a 0x1260e286a4808b 0x1bea025c0af01b9 0x12434b4051838a) (w 0x2acc2ec87528093 0x14403a81050a12 0x14626084c90f3a 0x9c406c81a90095)) (q (w 0xa742728a3f0f3a 0x1c6c388838b10be 0x12e00d86ed0e3e 0x12a029c3d10209) (w 0x6c25d804900a2 0x126263801b0916 0x12e00283cd0039 0xb6c00e40498092)))) (q (q (q (w 0x21fc1dd40498092 0x12ec38d86a100a3 0xeea02cc4bb0dee 0x1a641c5805b853a) (w 0x17e2ad86930d4a 0x17a032c0510df5 0x82c2c7407b80a2 0xb0c14d809d047e)) (q (w 0x13243ce821500da 0x204400b84c10dea 0x19403d862d086e 0x315a00bc26d00be) (w 0xe940fa405f9022 0x103c03780010b3a 0x1d4c1a7862b028e 0x17c26080cd0196))) (q (q (w 0x1e7c2ad86470d12 0x315c3ec87f90716 0xf9449283e08003 0xd3c42f8811017e) (w 0x143c260868300bf 0x1f643d08c570002 0x16a000c0170ff2 0x438f87110a5a)) (q (w 0xba433340018ab6 0x13043cb40179896 0x164000805b820a 0x626384bb0092) (w 0x1a34358887f037d 0x419986ad09f2 0x1fa402d4001898e 0x1f8a024c001000a))))))) (q (q (q (q (q (q (w 0x14fc082815d000a 0x16a024c0010092 0x400280491956 0x16600280fc8093) (w 0x124199822b0d81 0x60008005094e 0x10614180410eb1 0x400ec38d0039)) (q (w 0x16e00080328093 0x1c7c032c2bf0e2d 0x1b6000805b022e 0x1e5c1e384c30d25) (w 0x1a5c201823703fe 0x1012037c69900da 0x304449407b8542 0x6ec03d871a80fb))) (q (q (w 0xadc03e8573046e 0x1b43cb806f0a7e 0x1a4c1c5801680db 0x1a843cb8697080a) (w 0x1e5c25c85930d32 0x2f4438f401780b6 0x16e25f84bd0f3a 0x2f443ce84c500ed)) (q (w 0x27641ac855280df 0x1d4c5e485d5031a 0x24ac3ce840d0986 0x158c1d0827d0996) (w 0x1c7c373803d0006 0x16c38f806f0e5a 0x43b08139008e 0xf600b806d0092)))) (q (q (q (w 0x142c291887f0e2d 0x12f425f879d020a 0x1d420240498002 0x50c082852300b7) (w 0x1c5c02f872480df 0x142c0a085230316 0x124000806f020a 0x11c0368017007a)) (q (w 0xd344ec405f8002 0x1e7416883870efe 0x23c2b184cb0742 0x1c9428581410f32) (w 0x4082850b0e2e 0x1b400b803d0092 0x5e000813900be 0x50c3cb805b13fd))) (q (q (w 0x5c2c9806d002e 0xe601c8810802f 0x5c16b85410f8e 0x4e4352871f022e) (w 0x400b85410f8e 0xce3e38032807b 0x45c03240498a82 0x1262a087c70092)) (q (w 0x142c38b82d70071 0x15043e38033020a 0x400b803d0092 0x15043e380010272) (w 0x12d40e54017802e 0x5e00080170d1a 0xec0008005008d 0x10043494001802e))))) (q (q (q (q (w 0xce06d813e802f 0x5201cc2550209 0x144337403b8982 0x14b201ec67b0cee) (w 0x51a023c1110c7a 0x13043a9834f07d2 0x1f646138c750716 0x7c2bf857d0a1e)) (q (w 0xee00f803d0076 0xea008c0110a01 0x14022403b898e 0xee02c803a807b) (w 0xea008c53d0021 0xee260801f0f2e 0x7c3d180110209 0x140eb40118076))) (q (q (w 0x1262628010808b 0x10da028c03b01dd 0x1e74261867b152a 0x7c02880110092) (w 0x4f441381fc80a3 0x17e176846a80b7 0x14fc15c82bb00b6 0x130c1ab86ec80b7)) (q (w 0x1e74028805b0a7e 0x7c01d80110092 0x14600f805118f6 0xec028801f0089) (w 0x12402f879c808b 0x1425380cf0076 0xae4028801f099a 0x1d42424049808a)))) (q (q (q (w 0x1425380cf024e 0x1e74024801f099a 0x440288045098a 0x4400f80388023) (w 0x97404f40398076 0x66c038827704ea 0x1314006403b807e 0x5bc1f0403f8072)) (q (w 0x312c0a7831f008b 0x9c42618693002e 0x1a8434c80bf019e 0x7c337803f0f3a) (w 0x10f434940178022 0xfc3ce80170986 0x5e01c800d0022 0x2a6c4f28a990349))) (q (q (w 0x303c0ad85bd00e6 0xe40088699002e 0x4601c800d0972 0x5e33d81cd0ced) (w 0x44c1f380470259 0x1e7201cc04105aa 0x291c3ce403f83b6 0x11e0f986388083)) (q (w 0x1132024c1f30361 0x65c3ce405183e6 0x24007818880b7 0x19600284a680bf) (w 0x1b636181750d61 0x127a037c1b90321 0x17e183830300be 0x1c61f2831f07c1)))))) (q (q (q (q (q (w 0x1f32000c0110001 0xacc0004011811e 0x1de104829480e7 0x203dc1d50001) (w 0xfc000407d83ba 0x20e1128000807f 0x2042c11b0001 0xb2400040878232)) (q (w 0x23616680008113 0x2047c24f0001 0xbac00040918c62 0x25e18780008127) (w 0x204cc9830001 0xb2c000409b875e 0x27e0c08000813b 0x2050c1090001))) (q (q (w 0x5e400040a3885e 0x29e21f8000814b 0x2028c0510001 0x11c400040a988aa) (w 0x2b624080008157 0x2016c02d0001 0xf040004027804e 0xae0158000815f)) (q (w 0xea000c3cb0001 0x154082403b80e6 0x4600885a280e7 0x49461981cf0101) (w 0x4e44da8c2f1732 0x2f41fe84cf0f46 0xcc43884081807e 0xfc04086ef0e4e)))) (q (q (q (w 0xfe04683fd0f46 0x4144da812500d5 0xfc08587a3080a 0xf9c1908640807f) (w 0x194109838f06a6 0x4e4202800c80d7 0xff401f84cd00d6 0x10143d18028807f)) (q (w 0x10140394029807e 0x4201fc38d0052 0xdcc0208033013e 0xfc052808f015a) (w 0x460148405017a 0x23c4034882b0a39 0x24da014c1d10ade 0x52019c10f047a))) (q (q (w 0x337433e403f8f46 0x461dd80108083 0x1a659a8b390df5 0x42035c16d015d) (w 0x10433d4073887a 0x10633b868b0d0a 0x217c21680bf00e1 0x72038c38b087a)) (q (w 0xb1c082401d8982 0x7c35686b300e2 0xcec10040718886 0x7941d884a5036a) (w 0x2aac08882c508f6 0x1d4c39f872d0716 0x85422181050a12 0x394221805308d2))))) (q (q (q (q (w 0x110c008849700e2 0x7422181ab003a 0x72029c4bb003b 0x14c1c680f30972) (w 0x15cc07284c7003b 0x1aca00ec497003a 0x72029c01f0846 0x16bc2f3401d8096)) (q (w 0x2aac120404b9632 0x112400e802b0982 0x67a038c01106ee 0xddc22482411556) (w 0x44038810f0982 0x5cc35640718972 0x9a040c5e30ce2 0x9e0298241051a))) (q (q (w 0x142029caab0021 0x44029828d0242 0x1c22028c01d014a 0xac17085f50876) (w 0x441bb802700a2 0x42c0514027803a 0x4403a801d0286 0x9a028c01d014a)) (q (w 0x9e03884b90982 0x14e1bb80810021 0x179c33b8291040d 0x9c04a8b2700e6) (w 0x1c602983770022 0x1fe43448a8905a1 0x74015801104de 0x74008802b05be)))) (q (q (q (w 0x2a540a240818976 0x2040878b270a36 0x14c1bb801100e2 0x2060e8810480e3) (w 0x1c43d180270129 0x27e2b78104812b 0x19da056cb2700e5 0x2c9c5c280ad0096)) (q (w 0xddc0088071012a 0x14028404b80a6 0x7405140538096 0x1abc063808a80e3) (w 0x7405280110bc6 0x12c02980710216 0x17cc10e85ea80a7 0x1440328155009e))) (q (q (w 0x9e02980270096 0x322025c6450d81 0x1a142fa8759055e 0x1ae41b186c0809f) (w 0x112455585e30ce2 0x131c0134053821e 0x1acc02586b880e3 0xdcc05284490bc6)) (q (w 0x44555801d004e 0x9c1b980a50892 0x740158071003a 0x13a025c027097a) (w 0x43c008807100a6 0x9c1b980a50096 0x12f4013404b803a 0x582013c3770096)))))))) (q (q (q (q (q (q (w 0x2fc5638adb02d6 0x23404482890046 0x12ac24c826508b6 0x642a98551088e) (w 0x7c00e802d0022 0x6cc33e4023804e 0x12e33b85df0d12 0x143c03a860f0bf1)) (q (w 0x3400f81050fb2 0x4425d802b0096 0x9c016801d003e 0x9c00f803f0046) (w 0x86c00b40238046 0x1cc0214017848a 0x12e08280c50046 0x151c14384130c6d))) (q (q (w 0x7c025810d041e 0x12e401584c10046 0x682025c01d004e 0x8c00f804b18ee) (w 0x7e2025c0270982 0x82410b82f502d6 0x134c32781ad0c02 0x1a0433e867b1512)) (q (w 0x8c00f804b152a 0x12e401580110982 0x10a025c01d004e 0x42027c105087a) (w 0x4140d080431906 0x9c00f8b85021e 0x12e260804b0046 0x17ec2f68cdd0bd5)))) (q (q (q (w 0x7425d802b02e6 0x4403a84e10022 0x14e0138023003e 0x7c02987d90101) (w 0x1040258023004e 0x9c25d8023003e 0x3a403f81828083 0x7c3d181050b2a)) (q (w 0x12c011809f004e 0x9c00f80410f46 0x32020c4c70047 0x41401380230986) (w 0x9c00f80410f46 0x1c8466a85c68047 0x2ac104812e8083 0x13340a4801d05ea))) (q (q (w 0x44013801f0046 0x12c24181048097 0xb40a484c108b6 0x1334032851b000a) (w 0x16013801f0046 0x1334032851b0029 0x9c0118005003e 0x4401d85fc800b)) (q (w 0x114200ac0cf003a 0x2fc022402385ce 0xfb40a7831f028a 0x442618a130d5a) (w 0xf3c1ff8282804f 0x414013810f07ce 0x19c435986c10d62 0x1a2013c4c10f46))))) (q (q (q (q (w 0x4426182150f1e 0x79201dc0270982 0x11fc26182151512 0xec33e86810d12) (w 0x9e2608011004e 0x1d1c087801511e1 0x1e8c00e802b0d0a 0x12e402884c1004e)) (q (w 0x43c067804e802b 0x9e400e828e804f 0xee28d80110336 0x83411d81e30f19) (w 0x441f3847f0076 0x12a403085528077 0x130401d838e808b 0x123c31386b50d66))) (q (q (w 0x114110821300ca 0xa4c126403b802a 0x146c067803b02ba 0x541098065099a) (w 0x12e4110403b8022 0x133428d806c808b 0x12e01d801500ca 0x5a428d82e70531)) (q (w 0x57426680650076 0x5402280150096 0x34406a80a6802b 0x1ba01dc005003a) (w 0xec04b8285048e 0x23c04d807d00f6 0x5600a8005003a 0xee00a87f708b9)))) (q (q (q (w 0x31d413784c70fb1 0x4401d83190a4a 0x131c544403b802a 0x1a2434289b5053a) (w 0x4401d86710cfa 0x3a201dc4bb002a 0xce61781250066 0xec3d180150069)) (q (w 0xd40198104806b 0x12b401d87a3002a 0x14401d87a3002a 0xcc00a85368067) (w 0x194266851b020a 0x143410940358066 0x154082803300ca 0x5a00ac015006a))) (q (q (w 0x12ec260802b001a 0x74002806b003e 0xbc2006c015005a 0x245c250809100ee) (w 0x116401580630aa6 0x1ac016801d0972 0x3401f8005002a 0x1e2006c015003e)) (q (w 0x3426184c70062 0x412006c01505c6 0x1e84087800d0052 0x122200bc015003e) (w 0x840e38107068e 0x7c00280110092 0x327c5274021802a 0x64c003822d0042)))))) (q (q (q (q (q (w 0x540b68003005e 0x271c0504003800a 0x540b68a9b1392 0xf1c0214021800a) (w 0x1e8c0068025020a 0x3440d8015003e 0x1ec25781f0804b 0x4ec05b8003044e)) (q (w 0xc5423c80b500ba 0x9404c800b01ae 0x7402b802b0032 0x34260800502da) (w 0x342698027002a 0x7c26087a30022 0x7840824003802a 0x7c3d1838b004b))) (q (q (w 0x10c01e4027802a 0x1d1c5f484248053 0xbc0138022805f 0x194006801100ea) (w 0x13340148015003e 0x7c260800d0006 0x32ec0104003802a 0xe00a80030047)) (q (w 0x4462c81991101 0x414013c015003e 0x1e8c502801d0056 0x3400884c10006) (w 0x134c2708015003e 0x1e8c0088a05001a 0x5400f84c10006 0x13340128028805f)))) (q (q (q (w 0x13043d1802f00ca 0x3400a801f08b2 0x12e40088003140a 0x23402381368007) (w 0x54002816d0022 0x4141f281ee804b 0x214043800b0c0a 0x140158019004a)) (q (w 0x745b48015003e 0x2c01c810e8017 0x5400f800d0006 0x15fc10c400b8042) (w 0x5400680030016 0x2da400a801f0272 0x52005c00d0006 0x16400540198046))) (q (q (w 0x2da400a801f0032 0x102005c00d0006 0x6622c81f702ea 0x310c3ec8cdd184d) (w 0x5c01580190afe 0xdc006801f003a 0x4450280150006 0x12ec09c400b8016)) (q (w 0x2da400a801f0016 0x162005c00d0006 0x2da400a800b003e 0x12001c00d0006) (w 0xa005c015138e 0x2c0034017898e 0x540b68a9b1392 0x38c04e4007800a))))) (q (q (q (q (w 0x7404280010152 0x224043817a8003 0x1c00e8083013a 0x540108a9b0002) (w 0xf940fd4001800a 0x2fa40338026800b 0x4006801118b2 0x1e400a4001802e)) (q (w 0xa000c0170002 0xc1c000c001097a 0x1e00480008007 0x2004c3050001) (w 0x4c000400b801e 0x3e0e18000801b 0x1b241cf80050dcd 0x41c5818500ca))) (q (q (w 0x1aac14e86e6800b 0x1433a801f0966 0x165c36386d10716 0x2c0068001001e) (w 0x2002c3bb000e 0xb4355400f8346 0x8f43738a5d043e 0x19d4250804d0336)) (q (w 0x14c4049805f0dd2 0x3c2cb801b0b6a 0x436680050dae 0x3400580090006) (w 0x1b5c0078105000e 0x412001c001000a 0x1b5c007800300b6 0x16d2001c001000a)))) (q (w 0x1600080030972 0x12ec36b800f0209 0xe00080050006 0x1600085b50986) (w 0x41400784c70dad 0x8003000a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1.H1 := by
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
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
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z815 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z817 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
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
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1350 := (m.upC 26 0 [27, 18, 58] (by decide))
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
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1689 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1692 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1694 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1695 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1731 := (m.upC 33 1 [32, 37] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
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
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2053 := (m.upC 39 1 [37, 55, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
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
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2596 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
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
  have Z3073 := (m.upC 59 0 [58, 57, 51] (by decide))
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3079 := (m.upC 59 0 [58, 51, 43] (by decide))
  have Z3081 := (m.upC 59 0 [58, 43, 27] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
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
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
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
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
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
  intro h15 h31 h79 h94 h95 h109 h112 h119 h123 h124 h128 h136
  have u15 := posOk (f:=f) (i:=15) ((cell (p:=z) (x:=14) (s:=0) (by decide) (by decide)).mpr h15)
  have u31 := negOk (f:=f) (i:=31) (fun eq => h31 ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u55 := (R u119 Z2806 119)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577123 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u119 Z1159 119),Z2284,Z3944⟩,⟨(R Z350 u79 79),(R Z1388 u95 95),Z2656,Z4044⟩,⟨Z613,(R u98 (R u65 Z1689 65) 98),(R Z3012 u124 124),(R Z4115 u112 112)⟩,⟨(R u18 (R Z900 u2 2) 18),(R u119 Z1996 119),Z3488,(R u18 (R Z900 u2 2) 18)⟩⟩,⟨⟨(R u65 Z125 65),Z1213,Z2375,Z3983⟩,⟨(R u65 Z437 65),Z1421,Z2753,Z4061⟩,⟨(R (R Z668 u79 79) u109 109),Z1763,Z3079,(R Z4132 u109 109)⟩,⟨Z949,Z2064,Z3756,Z949⟩⟩,⟨⟨(R u65 Z225 65),Z1260,Z2453,Z4010⟩,⟨(R u15 Z513 15),(R (R Z1471 u31 31) u157 157),(R u127 (R u119 Z2843 119) 127),(R Z4077 u124 124)⟩,⟨(R (R (R u15 Z747 15) u31 31) u143 143),(R u98 Z1828 98),Z3177,(R Z4150 u124 124)⟩,⟨(R u82 Z1009 82),(R u98 Z2158 98),Z3905,(R u82 Z1009 82)⟩⟩,⟨⟨(R Z296 u66 66),(R u82 Z1316 82),(R u98 (R u82 Z2577 82) 98),Z4027⟩,⟨(R Z560 u79 79),Z1514,Z2912,Z4097⟩,⟨Z793,(R u98 Z1936 98),(R u63 Z3265 63),(R Z4167 u124 124)⟩,⟨Z1074,(R (R Z2221 u111 111) u123 123),Z3924,Z1074⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1182,(R Z2300 u173 173),Z3949⟩,⟨Z373,(R (R Z1392 u95 95) u123 123),(R Z2694 u124 124),(R Z4048 u124 124)⟩,⟨Z617,(R u34 (R Z1729 u2 2) 34),(R u63 Z3019 63),Z4120⟩,⟨(R u82 Z906 82),Z2016,Z3496,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z129 65),Z1223,(R (R Z2379 u109 109) u112 112),Z3988⟩,⟨(R u65 Z447 65),Z1428,Z2781,Z4065⟩,⟨Z702,Z1781,(R Z3094 u188 188),(R Z4137 u112 112)⟩,⟨Z961,Z2094,Z3799,Z961⟩⟩,⟨⟨(R u65 Z232 65),Z1267,(R Z2460 u176 176),(R Z4014 u124 124)⟩,⟨Z522,(R (R (R Z1495 u94 94) u95 95) u125 125),(R u127 (R u119 Z2850 119) 127),Z4082⟩,⟨Z777,(R u98 Z1840 98),(R Z3201 u190 190),Z4155⟩,⟨Z1023,Z2170,(R Z3909 u112 112),Z1023⟩⟩,⟨⟨(R u15 Z309 15),(R u82 Z1329 82),Z2594,Z4031⟩,⟨Z565,(R (R Z1630 u31 31) u160 160),Z2958,Z4102⟩,⟨Z815,(R u98 Z1943 98),(R u63 Z3269 63),Z815⟩,⟨(R u82 Z1109 82),Z2230,Z3929,(R u82 Z1109 82)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1189,Z2331,Z3954⟩,⟨Z400,Z1400,(R (R Z2721 u55 55) u181 181),Z4052⟩,⟨Z628,(R u98 Z1735 98),(R u63 Z3029 63),(R (R Z4124 u109 109) u112 112)⟩,⟨(R u82 Z912 82),Z2028,Z3613,(R u82 Z912 82)⟩⟩,⟨⟨Z175,Z1227,(R u63 (R u15 Z2392 15) 63),Z3996⟩,⟨Z455,(R Z1446 u124 124),Z2793,(R Z4069 u109 109)⟩,⟨(R Z718 u94 94),Z1793,(R u63 Z3127 63),Z4141⟩,⟨Z969,(R u34 Z2128 34),Z3868,Z969⟩⟩,⟨⟨Z244,Z1277,Z2513,Z4019⟩,⟨Z541,(R (R Z1499 u95 95) u125 125),(R (R Z2881 u55 55) u184 184),(R Z4086 u112 112)⟩,⟨(R u15 Z781 15),Z1882,(R (R (R Z3226 u94 94) u125 125) u128 128),Z4159⟩,⟨Z1051,(R Z2195 u171 171),Z3914,Z1051⟩⟩,⟨⟨(R u15 Z317 15),(R (R Z1363 u31 31) u155 155),(R (R Z2616 u55 55) u179 179),Z4035⟩,⟨Z596,(R (R (R Z1654 u94 94) u95 95) u128 128),(R Z2962 u123 123),Z4107⟩,⟨(R u18 (R u1 Z833 1) 18),Z1955,(R u63 Z3273 63),(R u18 (R u1 Z833 1) 18)⟩,⟨(R Z1126 u94 94),Z2240,Z3934,(R Z1126 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),Z1200,Z2341,Z3958⟩,⟨Z404,Z1406,(R u119 Z2730 119),(R Z4056 u112 112)⟩,⟨Z650,(R u98 Z1740 98),(R u63 Z3036 63),(R Z4128 u109 109)⟩,⟨Z926,Z2047,Z3641,Z926⟩⟩,⟨⟨(R Z190 u66 66),Z1232,(R u63 Z2399 63),Z4005⟩,⟨Z498,Z1466,(R u127 (R u119 Z2834 119) 127),Z4073⟩,⟨(R Z722 u94 94),Z1799,(R u63 Z3137 63),Z4146⟩,⟨(R u82 Z998 82),(R u98 Z2151 98),Z3900,(R u82 Z998 82)⟩⟩,⟨⟨Z282,Z1286,Z2539,Z4023⟩,⟨Z548,Z1507,(R u119 Z2888 119),Z4093⟩,⟨(R u15 Z785 15),(R Z1903 u109 109),(R u63 Z3233 63),(R Z4163 u124 124)⟩,⟨Z1063,Z2211,Z3918,Z1063⟩⟩,⟨⟨Z330,Z1369,(R u119 Z2633 119),Z4039⟩,⟨Z606,(R u34 (R u1 Z1663 1) 34),Z2978,Z4111⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z1983 u55 55) u167 167),Z3324,(R u82 (R u65 Z859 65) 82)⟩,⟨(R (R (R Z1153 u31 31) u55 55) u151 151),Z2253,(R Z3938 u124 124),(R (R (R Z1153 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u119 Z1168 119),Z2286,Z3945⟩,⟨(R Z351 u79 79),(R (R Z1389 u95 95) u123 123),Z2664,Z4045⟩,⟨Z614,(R u98 (R u65 Z1692 65) 98),(R Z3013 u124 124),Z4117⟩,⟨(R u82 Z901 82),(R u119 Z2003 119),Z3489,(R u82 Z901 82)⟩⟩,⟨⟨(R u65 Z126 65),Z1214,(R (R Z2376 u109 109) u112 112),Z3984⟩,⟨(R u65 Z440 65),Z1423,Z2755,Z4062⟩,⟨(R (R Z670 u79 79) u109 109),Z1770,Z3081,(R Z4134 u112 112)⟩,⟨Z951,Z2076,Z3771,Z951⟩⟩,⟨⟨(R u65 Z226 65),Z1262,(R Z2456 u176 176),Z4011⟩,⟨(R u15 Z517 15),(R (R Z1473 u31 31) u157 157),(R u127 (R u119 Z2846 119) 127),Z4078⟩,⟨(R (R (R u15 Z748 15) u31 31) u143 143),(R u98 Z1829 98),(R Z3198 u190 190),Z4152⟩,⟨(R u82 Z1010 82),(R u98 Z2160 98),Z3906,(R u82 Z1010 82)⟩⟩,⟨⟨(R Z298 u66 66),(R u82 Z1322 82),(R u98 (R u82 Z2583 82) 98),Z4028⟩,⟨(R Z561 u79 79),Z1606,Z2946,Z4098⟩,⟨Z795,(R u98 Z1937 98),(R u63 Z3266 63),Z795⟩,⟨(R u18 Z1083 18),(R (R Z2222 u111 111) u123 123),Z3925,(R u18 Z1083 18)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1184,(R Z2302 u173 173),Z3950⟩,⟨Z382,(R (R Z1393 u95 95) u123 123),(R Z2697 u124 124),Z4049⟩,⟨Z618,(R u98 Z1730 98),(R u63 Z3023 63),Z4121⟩,⟨(R u82 Z907 82),Z2019,Z3500,(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z130 65),Z1224,(R u63 Z2385 63),Z3992⟩,⟨(R u65 Z449 65),Z1432,Z2787,Z4066⟩,⟨Z704,Z1789,(R Z3096 u188 188),(R Z4138 u112 112)⟩,⟨Z963,Z2106,Z3823,Z963⟩⟩,⟨⟨(R u65 Z233 65),Z1268,Z2488,Z4016⟩,⟨(R u15 Z524 15),(R (R (R Z1496 u94 94) u95 95) u125 125),(R u127 (R u119 Z2852 119) 127),(R Z4083 u109 109)⟩,⟨(R u15 Z778 15),Z1850,Z3220,(R Z4156 u124 124)⟩,⟨Z1027,Z2180,Z3911,Z1027⟩⟩,⟨⟨Z310,(R Z1337 u94 94),Z2596,(R Z4032 u124 124)⟩,⟨Z593,(R (R Z1631 u31 31) u160 160),(R (R Z2959 u123 123) u125 125),Z4103⟩,⟨Z817,(R u98 Z1944 98),(R u63 Z3270 63),Z817⟩,⟨(R u82 Z1114 82),Z2233,(R Z3930 u109 109),(R u82 Z1114 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1190,Z2332,Z3955⟩,⟨Z401,Z1401,(R (R Z2722 u55 55) u181 181),Z4053⟩,⟨(R u15 Z631 15),(R u98 Z1736 98),(R u63 Z3030 63),(R Z4125 u109 109)⟩,⟨(R u82 Z914 82),Z2031,Z3632,(R u82 Z914 82)⟩⟩,⟨⟨Z176,Z1228,(R u63 Z2394 63),(R Z3998 u109 109)⟩,⟨Z486,Z1447,Z2794,(R Z4070 u112 112)⟩,⟨Z719,Z1794,(R u63 Z3128 63),Z4142⟩,⟨(R u18 Z971 18),(R u34 Z2131 34),Z3895,(R u18 Z971 18)⟩⟩,⟨⟨Z275,Z1280,Z2525,Z4020⟩,⟨Z542,Z1501,(R (R Z2883 u55 55) u184 184),Z4090⟩,⟨(R u15 Z782 15),Z1888,(R (R (R Z3227 u94 94) u125 125) u128 128),(R Z4160 u124 124)⟩,⟨Z1057,Z2198,Z3915,Z1057⟩⟩,⟨⟨(R u15 Z318 15),(R (R Z1364 u31 31) u155 155),(R (R Z2619 u55 55) u179 179),Z4036⟩,⟨Z597,(R (R (R Z1655 u94 94) u95 95) u128 128),(R (R Z2964 u123 123) u125 125),Z4108⟩,⟨(R u18 (R u1 Z836 1) 18),Z1958,(R u63 Z3274 63),(R u18 (R u1 Z836 1) 18)⟩,⟨Z1129,Z2241,Z3935,Z1129⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1202,Z2343,(R Z3959 u124 124)⟩,⟨Z405,Z1407,Z2733,Z4058⟩,⟨Z652,(R u98 Z1742 98),(R u63 Z3037 63),(R Z4129 u109 109)⟩,⟨Z935,Z2053,Z3644,Z935⟩⟩,⟨⟨(R Z191 u66 66),Z1233,(R u63 (R u15 Z2401 15) 63),Z4006⟩,⟨(R Z509 u66 66),Z1467,(R u127 (R u119 Z2837 119) 127),Z4074⟩,⟨(R Z723 u94 94),(R u34 Z1813 34),(R u63 Z3138 63),Z4147⟩,⟨(R u82 Z999 82),(R u98 Z2152 98),Z3901,(R u82 Z999 82)⟩⟩,⟨⟨Z287,Z1287,(R u34 (R u18 Z2551 18) 34),(R Z4024 u109 109)⟩,⟨Z554,Z1509,(R u119 Z2889 119),Z4094⟩,⟨(R u15 Z786 15),(R Z1904 u109 109),(R u63 Z3237 63),Z4164⟩,⟨Z1064,(R (R Z2217 u111 111) u123 123),Z3921,Z1064⟩⟩,⟨⟨Z332,Z1370,(R u119 Z2639 119),(R Z4040 u109 109)⟩,⟨Z607,(R u34 (R u1 Z1666 1) 34),Z2989,(R Z4112 u124 124)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z1984 u55 55) u167 167),Z3325,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R (R Z1154 u31 31) u55 55) u151 151),Z2258,Z3939,(R (R (R Z1154 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u119 Z1171 119),(R Z2297 u173 173),Z3946⟩,⟨(R Z352 u79 79),(R (R Z1390 u95 95) u123 123),Z2665,Z4046⟩,⟨Z615,(R u98 (R u65 Z1694 65) 98),(R Z3015 u124 124),Z4118⟩,⟨(R u82 Z902 82),(R Z2006 u111 111),Z3493,(R u82 Z902 82)⟩⟩,⟨⟨(R u65 Z127 65),Z1217,(R (R Z2377 u109 109) u112 112),Z3986⟩,⟨(R u65 Z443 65),Z1425,Z2756,(R Z4063 u124 124)⟩,⟨Z671,Z1777,Z3087,(R Z4135 u112 112)⟩,⟨Z952,Z2088,Z3773,Z952⟩⟩,⟨⟨(R u65 Z227 65),Z1264,(R Z2458 u176 176),Z4012⟩,⟨(R u15 Z518 15),Z1490,(R u127 (R u119 Z2847 119) 127),Z4079⟩,⟨(R (R (R u15 Z749 15) u31 31) u143 143),(R u98 Z1836 98),(R Z3199 u190 190),Z4153⟩,⟨(R u82 Z1011 82),(R u98 Z2161 98),Z3907,(R u82 Z1011 82)⟩⟩,⟨⟨Z300,(R u82 Z1323 82),(R u98 (R u82 Z2586 82) 98),Z4029⟩,⟨(R Z563 u79 79),(R (R Z1628 u31 31) u160 160),Z2947,(R Z4099 u124 124)⟩,⟨Z796,(R u98 Z1938 98),(R u63 Z3267 63),Z796⟩,⟨(R u82 Z1103 82),Z2223,Z3927,(R u82 Z1103 82)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1186,Z2329,(R Z3951 u109 109)⟩,⟨Z391,Z1394,(R Z2699 u124 124),Z4050⟩,⟨(R u15 Z621 15),(R u98 Z1731 98),(R u63 Z3024 63),(R Z4122 u124 124)⟩,⟨(R u82 Z909 82),Z2020,Z3559,(R u82 Z909 82)⟩⟩,⟨⟨Z139,Z1225,(R u63 Z2388 63),Z3993⟩,⟨(R u65 Z450 65),Z1437,Z2788,Z4067⟩,⟨Z706,Z1790,(R u63 Z3125 63),(R (R Z4139 u112 112) u124 124)⟩,⟨Z964,(R Z2112 u109 109),Z3848,Z964⟩⟩,⟨⟨(R u65 Z237 65),Z1273,Z2499,Z4017⟩,⟨(R u15 Z529 15),(R (R (R Z1497 u94 94) u95 95) u125 125),(R u119 Z2855 119),(R Z4084 u109 109)⟩,⟨(R u15 Z779 15),Z1852,(R (R Z3224 u125 125) u128 128),Z4157⟩,⟨Z1038,(R Z2191 u171 171),Z3912,Z1038⟩⟩,⟨⟨(R u15 Z314 15),Z1341,Z2603,Z4033⟩,⟨Z594,Z1649,(R (R Z2960 u123 123) u125 125),(R Z4104 u109 109)⟩,⟨Z820,(R u98 Z1948 98),(R u63 Z3271 63),Z820⟩,⟨(R u82 Z1115 82),Z2235,(R Z3931 u112 112),(R u82 Z1115 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1191,Z2333,Z3956⟩,⟨Z402,Z1403,(R (R Z2724 u55 55) u181 181),Z4054⟩,⟨(R u15 Z633 15),(R u98 Z1737 98),(R u63 Z3031 63),(R Z4126 u109 109)⟩,⟨(R u82 (R Z916 u66 66) 82),Z2041,Z3633,(R u82 (R Z916 u66 66) 82)⟩⟩,⟨⟨Z184,Z1230,(R u63 Z2396 63),(R Z4000 u112 112)⟩,⟨Z489,Z1456,Z2799,Z4071⟩,⟨(R Z720 u94 94),Z1795,(R u63 Z3135 63),Z4144⟩,⟨(R u18 Z985 18),(R u98 Z2145 98),Z3896,(R u18 Z985 18)⟩⟩,⟨⟨Z276,Z1282,Z2537,Z4021⟩,⟨Z546,Z1503,(R (R Z2884 u55 55) u184 184),Z4091⟩,⟨(R u15 Z783 15),Z1894,(R (R Z3229 u94 94) u128 128),Z4161⟩,⟨Z1058,Z2200,(R Z3916 u124 124),Z1058⟩⟩,⟨⟨(R u15 Z320 15),(R (R Z1366 u31 31) u155 155),(R (R Z2620 u55 55) u179 179),Z4037⟩,⟨Z599,(R (R (R Z1656 u94 94) u95 95) u128 128),Z2965,Z4109⟩,⟨(R u18 (R u1 Z838 1) 18),(R (R Z1979 u55 55) u167 167),Z3317,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1135,Z2242,Z3936,Z1135⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z1210,Z2345,Z3960⟩,⟨(R u1 Z420 1),Z1411,(R u119 Z2739 119),Z4059⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 (R Z1745 u66 66) 98),Z3073,(R Z4130 u109 109)⟩,⟨Z940,Z2056,Z3706,Z940⟩⟩,⟨⟨Z194,Z1235,(R u63 (R u15 Z2402 15) 63),Z4008⟩,⟨(R Z510 u66 66),(R (R Z1469 u31 31) u157 157),(R u127 (R u119 Z2840 119) 127),Z4075⟩,⟨(R u15 Z735 15),(R u98 Z1826 98),(R u63 Z3139 63),Z4148⟩,⟨(R u82 Z1007 82),(R u98 Z2154 98),Z3902,(R u82 Z1007 82)⟩⟩,⟨⟨Z288,(R u18 Z1290 18),(R u34 (R u18 Z2557 18) 34),(R Z4025 u112 112)⟩,⟨Z558,Z1510,Z2898,Z4095⟩,⟨(R u15 Z787 15),Z1905,(R u63 Z3239 63),(R Z4165 u124 124)⟩,⟨Z1069,(R Z2218 u111 111),Z3922,Z1069⟩⟩,⟨⟨Z333,Z1375,(R Z2644 u123 123),(R Z4041 u112 112)⟩,⟨Z610,(R u34 (R u1 Z1668 1) 34),Z2997,Z4113⟩,⟨(R u82 (R u65 Z864 65) 82),(R u119 Z1987 119),Z3327,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R (R Z1155 u31 31) u55 55) u151 151),(R (R Z2275 u112 112) u124 124),Z3942,(R (R (R Z1155 u31 31) u55 55) u151 151)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1176 u95 95),(R Z2299 u173 173),Z3948⟩,⟨Z362,(R Z1391 u123 123),Z2671,Z4047⟩,⟨Z616,(R u98 (R u65 Z1695 65) 98),(R Z3017 u124 124),Z4119⟩,⟨(R u82 Z903 82),Z2011,Z3495,(R u82 Z903 82)⟩⟩,⟨⟨(R u65 Z128 65),Z1222,(R (R Z2378 u109 109) u112 112),Z3987⟩,⟨(R u65 Z446 65),Z1426,Z2757,Z4064⟩,⟨Z701,Z1780,(R Z3092 u188 188),(R Z4136 u112 112)⟩,⟨Z960,Z2093,Z3774,Z960⟩⟩,⟨⟨(R u65 Z231 65),Z1265,(R Z2459 u176 176),(R Z4013 u124 124)⟩,⟨(R u15 Z519 15),(R (R Z1494 u94 94) u95 95),(R u127 (R u119 Z2849 119) 127),Z4080⟩,⟨(R (R (R u15 Z750 15) u31 31) u143 143),(R u98 Z1839 98),(R Z3200 u190 190),Z4154⟩,⟨Z1021,Z2166,(R Z3908 u109 109),Z1021⟩⟩,⟨⟨(R u15 Z308 15),(R u82 Z1328 82),(R u98 (R u82 Z2587 82) 98),Z4030⟩,⟨(R Z564 u79 79),(R (R Z1629 u31 31) u160 160),Z2948,(R Z4100 u124 124)⟩,⟨Z814,(R u98 Z1942 98),(R u63 Z3268 63),Z814⟩,⟨(R u82 Z1108 82),Z2229,Z3928,(R u82 Z1108 82)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1187,Z2330,(R Z3952 u112 112)⟩,⟨Z398,Z1398,Z2700,Z4051⟩,⟨(R u15 Z622 15),(R u98 Z1732 98),(R u63 Z3025 63),Z4123⟩,⟨(R u82 Z910 82),Z2021,Z3560,(R u82 Z910 82)⟩⟩,⟨⟨Z172,Z1226,(R u63 Z2390 63),Z3994⟩,⟨(R u65 Z452 65),(R Z1444 u124 124),Z2789,Z4068⟩,⟨Z715,Z1792,(R u63 Z3126 63),(R Z4140 u112 112)⟩,⟨Z966,(R Z2115 u109 109),Z3866,Z966⟩⟩,⟨⟨(R u65 Z238 65),Z1274,Z2512,Z4018⟩,⟨(R u15 Z531 15),(R (R Z1498 u94 94) u125 125),(R (R Z2880 u55 55) u184 184),(R Z4085 u112 112)⟩,⟨(R u15 Z780 15),Z1866,(R (R (R Z3225 u94 94) u125 125) u128 128),Z4158⟩,⟨Z1039,(R Z2193 u171 171),Z3913,Z1039⟩⟩,⟨⟨(R u15 Z315 15),Z1350,(R (R Z2615 u55 55) u179 179),Z4034⟩,⟨Z595,(R (R Z1653 u94 94) u95 95),(R (R Z2961 u123 123) u125 125),(R Z4105 u112 112)⟩,⟨(R (R Z825 u79 79) u112 112),(R u98 Z1949 98),(R u63 Z3272 63),(R (R Z825 u79 79) u112 112)⟩,⟨(R u82 Z1121 82),Z2236,Z3933,(R u82 Z1121 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),Z1192,Z2339,Z3957⟩,⟨Z403,Z1404,(R u119 Z2727 119),(R Z4055 u109 109)⟩,⟨(R u15 Z634 15),(R u98 Z1739 98),(R u63 Z3035 63),(R Z4127 u109 109)⟩,⟨Z917,Z2044,Z3639,Z917⟩⟩,⟨⟨Z185,Z1231,(R u63 (R u15 Z2398 15) 63),Z4004⟩,⟨Z497,Z1457,Z2802,Z4072⟩,⟨(R Z721 u94 94),Z1796,(R u63 Z3136 63),Z4145⟩,⟨(R u82 Z997 82),(R u98 Z2148 98),Z3899,(R u82 Z997 82)⟩⟩,⟨⟨Z281,Z1285,Z2538,Z4022⟩,⟨Z547,Z1504,(R u119 Z2886 119),Z4092⟩,⟨(R u15 Z784 15),(R Z1900 u109 109),(R u63 Z3232 63),Z4162⟩,⟨Z1059,Z2205,Z3917,Z1059⟩⟩,⟨⟨Z329,(R (R Z1367 u31 31) u155 155),(R u119 Z2632 119),Z4038⟩,⟨Z601,(R (R Z1657 u95 95) u128 128),Z2966,Z4110⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z1982 u55 55) u167 167),Z3318,(R u18 (R u1 Z840 1) 18)⟩,⟨(R (R (R Z1151 u31 31) u55 55) u151 151),Z2247,Z3937,(R (R (R Z1151 u31 31) u55 55) u151 151)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1211,Z2374,Z3982⟩,⟨(R u1 Z423 1),Z1413,(R Z2751 u125 125),Z4060⟩,⟨(R (R Z667 u79 79) u109 109),Z1746,Z3075,(R (R Z4131 u109 109) u124 124)⟩,⟨Z948,(R Z2058 u112 112),Z3726,Z948⟩⟩,⟨⟨(R u1 Z205 1),Z1259,Z2446,Z4009⟩,⟨Z512,(R (R Z1470 u31 31) u157 157),(R u127 (R u119 Z2841 119) 127),Z4076⟩,⟨(R (R u15 Z746 15) u143 143),(R u98 Z1827 98),(R u63 Z3140 63),(R Z4149 u124 124)⟩,⟨(R u82 Z1008 82),(R u98 Z2157 98),Z3903,(R u82 Z1008 82)⟩⟩,⟨⟨Z293,(R u18 Z1303 18),(R u34 (R u18 Z2561 18) 34),Z4026⟩,⟨(R Z559 u79 79),Z1512,(R Z2911 u128 128),Z4096⟩,⟨Z790,(R u98 Z1932 98),(R (R u63 (R (R Z3247 u31 31) u55 55) 63) u191 191),Z4166⟩,⟨Z1072,(R (R Z2219 u111 111) u123 123),Z3923,Z1072⟩⟩,⟨⟨Z342,Z1381,Z2652,Z4043⟩,⟨Z612,(R u34 (R u1 Z1669 1) 34),Z2998,(R Z4114 u109 109)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u119 Z1990 119),Z3328,(R u82 (R u65 Z866 65) 82)⟩,⟨Z1156,Z2282,Z3943,Z1156⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
