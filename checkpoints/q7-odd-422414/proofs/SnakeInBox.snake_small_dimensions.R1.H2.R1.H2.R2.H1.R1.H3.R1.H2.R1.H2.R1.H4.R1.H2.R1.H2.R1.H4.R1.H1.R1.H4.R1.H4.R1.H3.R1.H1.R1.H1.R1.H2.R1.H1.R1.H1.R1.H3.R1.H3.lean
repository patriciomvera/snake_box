import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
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
private def s2577926 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 837765199746654370) (lf 423381800648753166) (lf 9298262528114529304756)) (node (lf 25840603750411) (lf 102816485367955) (lf 4353854988144777773126) (lf 3342661)) (node (lf 10805780631) (lf 103366643761306) (lf 123709890863261) (lf 131951865233436)) (node (lf 123708011454621) (lf 1646787) (lf 8855486620552901755048) (lf 117659958689846))) (node (node (node (lf 10134610055) (lf 16913309820) (lf 10134610055) (lf 10134610055)) (lf 1433647) (lf 62127843385361) (lf 8255332459)) (node (lf 1187857) (lf 16443154611) (lf 53332287348809) (lf 9663922192)) (node (lf 12550627475) (lf 106115557187765) (lf 4722803383716452892704) (lf 15435874334)) (node (lf 1859747) (lf 118211393167559) (lf 139104127393965) (lf 126456320278586))) (node (node (lf 900812294652502150) (lf 62125695688721) (lf 132505178546321) (lf 139104060407996)) (node (lf 14161240211) (lf 12282290327) (lf 15101272265) (lf 85772107743256)) (node (lf 2287540397372235497486) (lf 7084401006900703232156) (lf 1089996469384528034) (lf 14362632278)) (node (lf 88859811120682653817520134) (lf 14564335817) (lf 16175177961) (lf 138551351017536))) (node (node (lf 7453250302387237781643) (lf 132504104607913) (lf 6241853525) (lf 8657969249)) (node (lf 47832447049751) (lf 1581209) (lf 68725987057741) (lf 133051108442136)) (node (lf 53330676293663) (lf 4722659250934311682080) (lf 15638257863) (lf 13087653934)) (node (lf 11342766217) (lf 6241755211) (lf 134156727894226) (lf 16912449603)))) (node (node (node (node (lf 1597575) (lf 126458870415456) (lf 1597575) (lf 1597575)) (lf 4094042157) (lf 14027448519) (lf 7986798679)) (node (lf 96216999387275) (lf 133602945163411) (lf 4353854987594686316566) (lf 3318163)) (node (lf 7969714099905612644488) (lf 35738222026805) (lf 9298167940976408625308) (lf 1335326)) (node (lf 123708011454609) (lf 1876169) (lf 549498535348551722) (lf 126456051843126))) (node (node (node (lf 13355901063) (lf 138553901154406) (lf 13355901063) (lf 13355901063)) (lf 279249018239107086) (lf 114912858316945) (lf 68727329235005)) (node (lf 7674638247921714299016) (lf 16443220149) (lf 123709622509781) (lf 102264245534736)) (node (lf 51131384569883) (lf 103916399665309) (lf 123709890896033) (lf 16912449566)) (node (lf 1482921) (lf 127008023109831) (lf 1974503) (lf 138550948364346))) (node (node (lf 5033385995) (lf 106114751783085) (lf 8855378520966094717072) (lf 1056863)) (node (lf 117108257235091) (lf 1499317) (lf 8265118743802991411352) (lf 100065759117336)) (node (lf 3468267126628559273998) (lf 4362592311) (lf 958565) (lf 15435874339)) (node (lf 100617059360903) (lf 14564270217) (lf 16174948529) (lf 14362894422))) (node (node (lf 95118293049483) (lf 8855301943827497320616) (lf 16443416787) (lf 3187075)) (node (lf 118207768879239) (lf 67624059232299) (lf 15101305045) (lf 95667980976156)) (node (lf 35736342732817) (lf 12953460897) (lf 15503777959) (lf 11677769774)) (node (lf 1908905) (lf 13758980237) (lf 2007157) (lf 15369617486)))) (node (node (node (node (lf 1335443) (lf 138553498501216) (lf 1335443) (lf 1335443)) (lf 15906218155) (lf 936862535504150670) (lf 16443580633)) (node (lf 113811198713999) (lf 8929043885775664726162) (lf 118211661586583) (lf 3211625)) (node (lf 32437673631771) (lf 68723570860077) (lf 6376054863) (lf 12885426206)) (node (lf 1008911880453062800) (lf 1026937276964864194) (lf 68727060930667) (lf 138550679928886))) (node (node (node (lf 84122371432583) (lf 133057014022256) (lf 84122371432583) (lf 84122371432583)) (lf 11745419407) (lf 132506252353743) (lf 4722929499901061201980)) (node (lf 1812127763) (lf 65424633159703) (lf 15101272279) (lf 117657408552976)) (node (lf 121506840682651) (lf 139100906021021) (lf 123709823778976) (lf 12215148598)) (node (lf 1876149) (lf 8486466154191170060422) (lf 1892527) (lf 117660629778496))) (node (node (lf 11476770955) (lf 97318524493969) (lf 118211795902611) (lf 1007679)) (node (lf 954862087519248530) (lf 12282306713) (lf 14161633435) (lf 13087473688)) (node (lf 18144022470673) (lf 4228341807) (lf 2007269) (lf 16107462768)) (node (lf 8486322024707362447522) (lf 58829174300683) (lf 1990771) (lf 15435874371))) (node (node (lf 112711552966797) (lf 63225878454323) (lf 14564368533) (lf 3178789)) (node (lf 819738705199775878) (lf 4501284809600976371738) (lf 16980353237) (lf 10469531676)) (node (lf 53328528744465) (lf 614467) (lf 62129454243881) (lf 131953073193006)) (node (lf 58827026571307) (lf 15906611405) (lf 16980549875) (lf 133054732320846)))) (node (node (node (node (lf 9597689991) (lf 16107044965) (lf 9597689991) (lf 9597689991)) (lf 12684992653) (lf 62128917192783) (lf 16376463576)) (node (lf 927820697673220230) (lf 7852236853) (lf 118761685827734) (lf 3187075)) (node (lf 10537361555) (lf 68723839311901) (lf 4722803383716721393744) (lf 14362001438)) (node (lf 811043) (lf 56630687948871) (lf 68727060930605) (lf 113262180548666))) (node (node (lf 92919001391241) (lf 35737416622121) (lf 123709085556881) (lf 139104127525053)) (node (lf 10403111059) (lf 531458844581478422) (lf 14564384921) (lf 9664544784)) (node (lf 8117414157133615939732) (lf 139101174472877) (lf 63229100089443) (lf 1335363)) (node (lf 56628003282983) (lf 14027399367) (lf 576522881959002192) (lf 126456722931776))) (node (node (lf 13624270987) (lf 106114751766673) (lf 14430134419) (lf 576527830432333886)) (node (lf 30238650343447) (lf 1581237) (lf 14765605018) (lf 15369175064)) (node (lf 35736342749209) (lf 4228243487) (lf 531481937547378726) (lf 100067235512366)) (node (lf 7046766631) (lf 13758980235) (lf 4501528034770401509426) (lf 16107044931))) (node (node (lf 1171471) (lf 63225878437907) (lf 1761367) (lf 3309885)) (node (lf 963870385950048390) (lf 102816351084699) (lf 16980353181) (lf 123155772080156)) (node (lf 106113677893785) (lf 1663171) (lf 15638257833) (lf 105565330604086)) (node (lf 102816082665643) (lf 1695823) (lf 139104664576181) (lf 15369683030))))) (node (node (node (node (node (lf 1138823) (lf 138552827412566) (lf 1138823) (lf 1138823)) (lf 783720904639398026) (lf 114912858300615) (lf 7986896999)) (node (lf 25840603750407) (lf 133603213615283) (lf 3468384250458863616022) (lf 3211591)) (node (lf 10268876937) (lf 846779546229620890) (lf 139103322218653) (lf 133051376877596)) (node (lf 106113677861009) (lf 1745091) (lf 59930565173323) (lf 123157516910646))) (node (node (node (lf 11208351879) (lf 15435907174) (lf 11208351879) (lf 11208351879)) (lf 279249568330498086) (lf 62128917192721) (lf 8255332411)) (node (lf 114909770817677) (lf 1548469) (lf 53332287348761) (lf 10939924496)) (node (lf 12550627467) (lf 106115557187757) (lf 4722803382616941264928) (lf 868382)) (node (lf 10773348927599370633250) (lf 113812943986823) (lf 1135039063399366860) (lf 12483117114))) (node (node (lf 900812294652559497) (lf 62126769446957) (lf 132506252353681) (lf 1139544861982818492)) (node (lf 14161436819) (lf 100617260679318) (lf 123709622395033) (lf 10200793112)) (node (lf 3468132018089646800910) (lf 9298023808194401697964) (lf 827491) (lf 15033172003)) (node (lf 100617059377319) (lf 15638077641) (lf 16175177937) (lf 13825065027))) (node (node (lf 86321394720907) (lf 132503030800529) (lf 7852466261) (lf 8657969217)) (node (lf 100615582834835) (lf 1384601) (lf 68725987057693) (lf 138548666662936)) (node (lf 18143888220177) (lf 576496490592469024) (lf 15638257831) (lf 113261375242286)) (node (lf 15637749927) (lf 14027432139) (lf 134156727894194) (lf 16913031292)))) (node (node (node (node (lf 1204363) (lf 15033253984) (lf 1204363) (lf 1204363)) (lf 11879686315) (lf 13893198023) (lf 7986798647)) (node (lf 113809185431691) (lf 133603213598867) (lf 119311441748167) (lf 3162467)) (node (lf 1269787) (lf 35738222026781) (lf 6510338135) (lf 11677319198)) (node (lf 864779649611399312) (lf 1745101) (lf 549498535348355114) (lf 12214681654))) (node (node (node (lf 13356032135) (lf 16107044970) (lf 13356032135) (lf 13356032135)) (lf 11879702699) (lf 123709085573321) (lf 68726792364093)) (node (lf 7674638256168252850316) (lf 1499191) (lf 14564384981) (lf 105562780467216)) (node (lf 51131384602653) (lf 139100906021045) (lf 123709622460577) (lf 11677319203)) (node (lf 1876137) (lf 118211393151111) (lf 1974479) (lf 12885450816))) (node (node (lf 5033517067) (lf 97318524526737) (lf 1728595) (lf 1056831)) (node (lf 99516339658901) (lf 12953510057) (lf 14832787659) (lf 102264782405656)) (node (lf 3468267126078467915790) (lf 4362592303) (lf 1876195) (lf 15436374118)) (node (lf 127005875364007) (lf 15638012041) (lf 132507057856721) (lf 15033172035))) (node (node (lf 95118293082253) (lf 8855301943827497287824) (lf 14295916693) (lf 3195139)) (node (lf 118209782161559) (lf 4501284810151336230954) (lf 15101305037) (lf 100066027552796)) (node (lf 53328528777233) (lf 106115489988768) (lf 1044962122311188646) (lf 15369355310)) (node (lf 15637749897) (lf 14832771277) (lf 68727329415253) (lf 126457662455886)))) (node (node (node (node (lf 1597587) (lf 15435874405) (lf 1597587) (lf 1597587)) (lf 12685025453) (lf 1712209) (lf 2007273)) (node (lf 113811198697611) (lf 8929061900174174208146) (lf 118761685926086) (lf 3309929)) (node (lf 32437673615379) (lf 68723570860061) (lf 6376054815) (lf 548894)) (node (lf 1008911880453030032) (lf 1630279) (lf 62129722712141) (lf 105565599039546))) (node (node (node (lf 92918464454791) (lf 138554572243056) (lf 92918464454791) (lf 92918464454791)) (lf 792729753094504590) (lf 123709085573265) (lf 4722929499900524331068)) (node (lf 3422740499) (lf 279253416822489110) (lf 123709622509721) (lf 123154966773776)) (node (lf 121508719763613) (lf 106115557138589) (lf 123709555343520) (lf 12483584058)) (node (lf 1026919682631073954) (lf 1646665) (lf 1695919) (lf 123158187999296))) (node (node (lf 13624254603) (lf 132503030849705) (lf 16309199059) (lf 974943)) (node (lf 1237015) (lf 1499305) (lf 14765670602) (lf 113259898847256)) (node (lf 35736342749213) (lf 4228341791) (lf 1892455) (lf 16241279011)) (node (lf 8486285992611741450374) (lf 12175328511995280900106) (lf 4501537042520553046098) (lf 15436636262))) (node (node (lf 918820095555379338) (lf 63225475784723) (lf 16443482325) (lf 3326245)) (node (lf 963853893275631750) (lf 103916399648939) (lf 14832803997) (lf 13087506460)) (node (lf 53330676293657) (lf 680003) (lf 13282128667113555558440) (lf 133052584837166)) (node (lf 32438747488267) (lf 14832738445) (lf 16443662549) (lf 138552290541646)))) (node (node (node (node (lf 10134560903) (lf 16108003440) (lf 10134560903) (lf 10134560903)) (lf 15906349229) (lf 53331750412305) (lf 8389615731)) (node (lf 927837190414786698) (lf 1482931) (lf 118211594469526) (lf 3219847)) (node (lf 102814874558603) (lf 68723570810909) (lf 3579091739248066953248) (lf 15033171998)) (node (lf 1368227) (lf 47834057990151) (lf 139104396091597) (lf 117660227125306))) (node (node (lf 110511187435657) (lf 62125695688745) (lf 132505178579089) (lf 139104597410012)) (node (lf 12013723795) (lf 4353710854812276670486) (lf 15101272277) (lf 131951059927056)) (node (lf 8117414157133615939724) (lf 139101174472861) (lf 106994141352965631956762658) (lf 1597603)) (node (lf 30239724199943) (lf 14564270279) (lf 576522881959002160) (lf 12885770304))) (node (node (lf 11476885643) (lf 132504104607917) (lf 133605092909203) (lf 8658067569)) (node (lf 47830836387863) (lf 1482905) (lf 14094516378) (lf 126454038577176)) (node (lf 53328528793625) (lf 1581121) (lf 531481387455791142) (lf 102266258800686)) (node (lf 7046832169) (lf 13893197963) (lf 4501537041969656250418) (lf 16107724912))) (node (node (lf 25840603766799) (lf 92487031301390908245950482) (lf 65426915254343) (lf 3350935)) (node (lf 1253401) (lf 846779546229620890) (lf 139103322218709) (lf 15369207836)) (node (lf 123705863938201) (lf 1728707) (lf 16175145161) (lf 12214362166)) (node (lf 96218878664843) (lf 423382350740144198) (lf 16980549845) (lf 126458199326806))))) (node (node (node (node (node (lf 1204359) (lf 15033213024) (lf 1204359) (lf 1204359)) (lf 837765199679471754) (lf 14027448523) (lf 7986896983)) (node (lf 43432789794823) (lf 102816619585683) (lf 4353854988144777773078) (lf 3342663)) (node (lf 14563877013) (lf 102816283967642) (lf 139103053717661) (lf 138548935098396)) (node (lf 123705863905425) (lf 1679561) (lf 67627280850987) (lf 12214640694))) (node (node (node (lf 13355835527) (lf 131956831289446) (lf 13355835527) (lf 13355835527)) (lf 279249568330498062) (lf 123709085573325) (lf 8255266875)) (node (lf 6493974569610265067656) (lf 1482901) (lf 53332287332377) (lf 95667175669776)) (node (lf 837755303000948874) (lf 106115557187741) (lf 123709890961617) (lf 16107044894)) (node (lf 1417379) (lf 127008023060679) (lf 1080994217999302828) (lf 131953878499386))) (node (node (lf 1138699) (lf 62126769446953) (lf 8855446076609906966728) (lf 1056891)) (node (lf 7748434236364146507923) (lf 12953510069) (lf 15101272217) (lf 10939990040)) (node (lf 3468267126628559306774) (lf 9298023808193998979228) (lf 860261) (lf 15033720928)) (node (lf 96218610196615) (lf 14027399305) (lf 16175177905) (lf 13826023502))) (node (node (lf 95117487743115) (lf 132504104607889) (lf 14564368595) (lf 8657838145)) (node (lf 118207768879251) (lf 864791196094234776) (lf 68725718556701) (lf 10469228572)) (node (lf 35736342732825) (lf 12953559217) (lf 15504007367) (lf 117659421818926)) (node (lf 1450153) (lf 14832738507) (lf 134156727763122) (lf 117661569302606)))) (node (node (node (node (lf 1335435) (lf 131956428636256) (lf 1335435) (lf 1335435)) (lf 12684992683) (lf 113813078204559) (lf 7986667575)) (node (lf 96216999387271) (lf 6863008549520194945170) (lf 119311441748119) (lf 3309923)) (node (lf 17044376608787) (lf 68723839311931) (lf 6510338127) (lf 12214255646)) (node (lf 1008894837687255184) (lf 1876173) (lf 549497984988561450) (lf 131953610063926))) (node (node (node (lf 7305658333200028598407) (lf 16241279082) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 11745452199) (lf 132505178595529) (lf 4722929499901061333084)) (node (lf 7674638256168252850312) (lf 30239992635415) (lf 119311441764505) (lf 13087408144)) (node (lf 51131384569877) (lf 103916399599773) (lf 123709823844560) (lf 11678277678)) (node (lf 1482925) (lf 127008023044231) (lf 1974447) (lf 13087801408))) (node (node (lf 9597722763) (lf 132503030849709) (lf 14430150867) (lf 1007735)) (node (lf 117108525703317) (lf 12953510041) (lf 14832787611) (lf 105563317338136)) (node (lf 1318945) (lf 4362592287) (lf 1908965) (lf 1335402)) (node (lf 127005875298439) (lf 8560262142083443769480) (lf 132507057660081) (lf 15033983072))) (node (node (lf 112710479126669) (lf 1466419) (lf 14832836821) (lf 3326211)) (node (lf 118209782145171) (lf 4501284810151336230938) (lf 16980386013) (lf 102265050841116)) (node (lf 53330676293661) (lf 1597507) (lf 1908841) (lf 126455514972206)) (node (lf 1400875) (lf 15906513101) (lf 68727329415221) (lf 13825294414)))) (node (node (node (node (lf 873787397950750854) (lf 15436914790) (lf 873787397950750854) (lf 873787397950750854)) (lf 11879686285) (lf 53331750412365) (lf 2007257)) (node (lf 113811198697607) (lf 1482805) (lf 972895731106496662) (lf 3309941)) (node (lf 32437673615371) (lf 68723839311925) (lf 6375989279) (lf 1597470)) (node (lf 319523) (lf 47834058006599) (lf 62129722712109) (lf 12482797626))) (node (node (node (lf 110510650499207) (lf 138554706460786) (lf 110510650499207) (lf 110510650499207)) (lf 1450033) (lf 132505178595473) (lf 139104664527069)) (node (lf 12013707411) (lf 531458844581576742) (lf 14564384969) (lf 15369109520)) (node (lf 6936696433977169445004) (lf 139101174472885) (lf 1013430876934635680) (lf 12885426211)) (node (lf 1368103) (lf 5973352521) (lf 131956832059566) (lf 12885729344))) (node (node (lf 10403045515) (lf 106114751783057) (lf 14295916691) (lf 974911)) (node (lf 17044108140563) (lf 1499289) (lf 120960373571738) (lf 117657945423896)) (node (lf 53328528793629) (lf 4228309039) (lf 65427989127207) (lf 16241680498)) (node (lf 8486322021408760414342) (lf 13893214411) (lf 4501537042520553046066) (lf 868419))) (node (node (lf 918828891648401546) (lf 32439284424723) (lf 14832803989) (lf 3326247)) (node (lf 963870386017198226) (lf 103916399648923) (lf 16980353229) (lf 113260167282716)) (node (lf 53330676293649) (lf 811075) (lf 16175145191) (lf 138550143057966)) (node (lf 58827831894059) (lf 15906480269) (lf 16443662517) (lf 123159664394326)))) (node (node (node (node (lf 11208302727) (lf 16242221170) (lf 11208302727) (lf 11208302727)) (lf 15906218125) (lf 62127843434513) (lf 8389615723)) (node (lf 927837190414786694) (lf 12685058227) (lf 1777753) (lf 83572547584016)) (node (lf 10537361547) (lf 68723570745373) (lf 4722803383716721393696) (lf 827422)) (node (lf 1400995) (lf 56630151012359) (lf 139104396091565) (lf 123157785346106))) (node (node (lf 110512261177481) (lf 35737416622097) (lf 132506252353737) (lf 139104597409980)) (node (lf 14161207443) (lf 12282388647) (lf 123709622493337) (lf 133050571571216)) (node (lf 8117414155484147122316) (lf 139100905971869) (lf 1035953273856082082) (lf 13825761358)) (node (lf 56628540203047) (lf 15638012103) (lf 576522881958805552) (lf 131954281152576))) (node (node (lf 13624369291) (lf 132503030833297) (lf 16309182611) (lf 8658067553)) (node (lf 47832447000599) (lf 12953395353) (lf 1810525) (lf 10201415704)) (node (lf 35736342749201) (lf 576496490592567344) (lf 15638257891) (lf 105564793733166)) (node (lf 11879653543) (lf 927853687049044106) (lf 134706483585203) (lf 16241279043))) (node (node (lf 43432789811215) (lf 102816619602099) (lf 65426915254295) (lf 3195205)) (node (lf 396334361072533512) (lf 103366643826858) (lf 123709890928797) (lf 126454307012636)) (node (lf 106113677893777) (lf 1859779) (lf 16175145129) (lf 13087719478)) (node (lf 102815948431499) (lf 423382350740144142) (lf 16980549813) (lf 14362165334))))) (node (node (node (node (node (lf 1335431) (lf 15369764960) (lf 1335431) (lf 1335431)) (lf 1417261) (lf 114912858300559) (lf 7986896951)) (node (lf 43433863667727) (lf 133603213631667) (lf 4353854988144777674774) (lf 3342667)) (node (lf 14563877001) (lf 1548349) (lf 139103053652125) (lf 286750)) (node (lf 123708011454617) (lf 1745097) (lf 549498535348551754) (lf 15369420854))) (node (node (node (lf 11208417415) (lf 133056342933606) (lf 11208417415) (lf 11208417415)) (lf 279249568330465294) (lf 132505178595533) (lf 2072701)) (node (lf 7674566190327676371080) (lf 2007221) (lf 53332287234073) (lf 100065222246416)) (node (lf 1286173) (lf 139101174472891) (lf 123709890961569) (lf 16241279006)) (node (lf 1417385) (lf 118210990497927) (lf 1135037413527748780) (lf 133053390143546))) (node (node (lf 2885902347) (lf 62126769446929) (lf 8265082710607389065360) (lf 1056887)) (node (lf 86321931657363) (lf 12282405017) (lf 14564270233) (lf 95667712540696)) (node (lf 3468267126628559306766) (lf 4362592315) (lf 893029) (lf 1876131)) (node (lf 100616656707719) (lf 15638143177) (lf 16175145169) (lf 14362001475))) (node (node (lf 112709673787531) (lf 7084346957107568115856) (lf 14832804051) (lf 3162371)) (node (lf 100615582834823) (lf 1531963) (lf 68725718491165) (lf 10940022812)) (node (lf 53328528777241) (lf 12953559201) (lf 15504007335) (lf 123156980039726)) (node (lf 1384585) (lf 15906480331) (lf 133605831098546) (lf 123159127523406)))) (node (node (node (node (lf 1597579) (lf 133055940280416) (lf 1597579) (lf 1597579)) (lf 11611234445) (lf 13893197967) (lf 13798700558169410289718)) (node (lf 113809185431687) (lf 8929061901273753084066) (lf 119311441649815) (lf 3342691)) (node (lf 17044376608779) (lf 68723570860085) (lf 6510338079) (lf 12482723870)) (node (lf 1008911880453062808) (lf 1876181) (lf 1941613) (lf 133053121708086))) (node (node (node (lf 22541666230281) (lf 16912449642) (lf 22541666230281) (lf 22541666230281)) (lf 11745452175) (lf 114912858284177) (lf 4722929499901061333052)) (node (lf 7674638256168252833928) (lf 65424633258023) (lf 123709622509769) (lf 113259361976336)) (node (lf 103914654638235) (lf 139100906021037) (lf 123709823844512) (lf 12214255651)) (node (lf 1876141) (lf 8486430125394151096454) (lf 1892559) (lf 113262583201856))) (node (node (lf 10403029131) (lf 106114751783081) (lf 133605092925651) (lf 1007711)) (node (lf 954862087250813074) (lf 1581239) (lf 14832722075) (lf 10201096216)) (node (lf 18144022470681) (lf 4228341815) (lf 1941733) (lf 16107044899)) (node (lf 6715398561535624495238) (lf 1663051) (lf 1085497268139327664) (lf 1876163))) (node (node (lf 112711552868493) (lf 32439284441139) (lf 16443449557) (lf 3350935)) (node (lf 118209782145159) (lf 4501284810151336165402) (lf 15101304989) (lf 105563585773596)) (node (lf 35736342700049) (lf 581699) (lf 62129454243913) (lf 11677810734)) (node (lf 32438747504683) (lf 14027432077) (lf 13724904574675183108148) (lf 131955220676686)))) (node (node (node (node (lf 2617434119) (lf 1876074) (lf 2617434119) (lf 2617434119)) (lf 15906250925) (lf 53331750412361) (lf 1908953)) (node (lf 783705509597364358) (lf 7852171315) (lf 118761685926038) (lf 3342711)) (node (lf 102814874558611) (lf 68723839311917) (lf 1843297) (lf 13825064990)) (node (lf 417827) (lf 56630151028807) (lf 68726792478765) (lf 13087752250))) (node (node (lf 110511187370119) (lf 62125695688749) (lf 132506252353741) (lf 139104664395965)) (node (lf 14161191059) (lf 531458844581576726) (lf 119311441666201) (lf 126453501706256)) (node (lf 8117288054694580748428) (lf 106115557073053) (lf 1859683) (lf 12886237248)) (node (lf 30239724216359) (lf 7047159881) (lf 1974385) (lf 15369502784))) (node (node (lf 11476787339) (lf 132504104607919) (lf 16309215443) (lf 778303)) (node (lf 17044108140551) (lf 12953493657) (lf 14765670554) (lf 123155503644696)) (node (lf 18144022437905) (lf 4228309023) (lf 531481937547378758) (lf 16912769148)) (node (lf 8486322024707295297670) (lf 113813212455051) (lf 4501537042520552914994) (lf 1597546))) (node (node (lf 918828892453707914) (lf 63225878470707) (lf 9003002018649834406036) (lf 3162419)) (node (lf 963870386017198214) (lf 103916399583387) (lf 14832738461) (lf 117658213859356)) (node (lf 88521223381137) (lf 1630403) (lf 15638257865) (lf 102266795671606)) (node (lf 58827026554891) (lf 8707854109071898132620) (lf 139104664576213) (lf 14362124374)))) (node (node (node (node (lf 13355786375) (lf 16912449637) (lf 13355786375) (lf 13355786375)) (lf 8707709976289488486540) (lf 62128917192781) (lf 8389615675)) (node (lf 927837190347636870) (lf 12148170901) (lf 53332287348821) (lf 85771570872336)) (node (lf 12550643867) (lf 95507501207548606221221916) (lf 4722803383716721328160) (lf 1875998)) (node (lf 1466531) (lf 98530627489893313900199942) (lf 132507057627309) (lf 15369453626))) (node (node (lf 900812294115631238) (lf 62126769446959) (lf 123709085524113) (lf 139104597278908)) (node (lf 12013756563) (lf 12282388631) (lf 14564368537) (lf 138548129792016)) (node (lf 8117414157133615890572) (lf 139100905906333) (lf 8929260084949279064226) (lf 14362001443)) (node (lf 56628003266567) (lf 13490512009) (lf 576522881690370096) (lf 133053792796736))) (node (node (lf 13624500363) (lf 106114751733905) (lf 8929188018558074372242) (lf 8658067521)) (node (lf 47830836371463) (lf 1581225) (lf 68725987057749) (lf 131951596797976)) (node (lf 53328528793617) (lf 576496490592567328) (lf 128108608643271) (lf 11677491246)) (node (lf 1384615) (lf 1679437) (lf 133605898215603) (lf 16241942642))) (node (node (lf 43433863553039) (lf 133602945179827) (lf 65426780905495) (lf 3293509)) (node (lf 88520954929289) (lf 103366643826842) (lf 139103322218701) (lf 10469851164)) (node (lf 123705863938193) (lf 11953940565911115726914) (lf 15638012073) (lf 113261912113206)) (node (lf 102816082649227) (lf 423382350740111374) (lf 139104664330421) (lf 131955757547606))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d9a41bc4570925 0x1d7241cc6b30482 0x1aaa41dc241048e 0x20ee41d86a5047e) (w 0xfee20c850d07f5 0x89241ec3c10721 0x8f41b1483f80f6 0x156e0de855a9083)) (q (w 0xd8a421c057012d 0x12dc1c84845848e 0x5842878520896f 0x212612385be908f) (w 0x1ada425c34d0291 0x20f2426c8250846 0xf5c00a484f87c6 0xf5e1d083ab0722))) (q (q (w 0x2146214842f0721 0xd8a429c3930901 0xc2c3804855847e 0x108c0b8852090af) (w 0x1de41ab871090b3 0x2176074849890b7 0x22c026826b043d 0x340d980570126)) (q (w 0x217e0fa822484d7 0x1aca430c70b0e1e 0x52431c16102ba 0x19da432c19f0516) (w 0x8fc11146778d32 0xee41e0849890cf 0xebc213839090d3 0x3640a4486b8772)))) (q (q (q (w 0x21be1ab815b10db 0x18f2438c29b0519 0xd7a439c20d0422 0x13b43e04875861a) (w 0xcec09d48778f66 0x14c4232884e90f3 0x21ee26c84d70a5e 0xd8243ec5f10bc9)) (q (w 0xb5c0d9487f869a 0x220e21885329103 0x52442c57b0c31 0xd82443c7c90e82) (w 0x10f42994889868e 0x223633287109117 0x199436b488f8e36 0xd3c38748918d9a))) (q (q (w 0x46408e80149127 0x1e4c332879c912b 0x226632f8810912f 0x47c3cb87331129) (w 0x1d5c3f180149137 0x1eb439b8014913b 0x1d143e68014913f 0x1e5c39980149143)) (q (w 0x228e21583908e67 0x14bc29984ff09f6 0x228e27588a2914b 0xe4427f84250a61) (w 0x229e45284c3097a 0x22a627f84fb0721 0xce4320821706d5 0x220616e88809157))))) (q (q (q (q (w 0x22b627a83d509b1 0x18f225bc4ad096d 0x6c42a785510682 0x16cc3ae48af835e) (w 0x10941c848b18f5e 0x22d63db87af1167 0x22de39485131005 0x22e638b85130fc9)) (q (w 0x22ee00780130249 0x22f638885130f61 0x22e428a85110e31 0x1d1e3a380149173) (w 0x22fe1bc837b09a5 0x23062a785510c75 0x230e1a383530e21 0x23163d8860d0ef1))) (q (q (w 0x231e386860d0e31 0x1cc63be87310029 0xce4464c24906d5 0x23360e582c29197) (w 0xe42467c4f50721 0x1d5c44048d189d2 0xc8c19388d39042 0x1dd412481b291ab)) (q (w 0x1dd246bc8210eae 0x6ca46bc8d7049e 0xbf23a0c7f90e82 0x18f246cc19d033e) (w 0x220446dc54f0aa2 0x1d5c0d9488191b2 0xb7444087579042 0x19bc339488185ae)))) (q (q (q (w 0xf6c26c466f8346 0x23661a4870c8ce7 0x2376289850b0e35 0x152c46fc5510bc5) (w 0x238e19382fe91c3 0xb0a472c459092d 0x126a473c19b033e 0x1efa474c37706f6)) (q (w 0x178a475c7b10c0a 0x10f445448ed8be2 0x23be38f87290e4a 0xdaa478c5f10c31) (w 0x196c36f48f384b6 0x52438548f58dc6 0x1c2c289876491ef 0xec61bb83b091f3))) (q (q (w 0x23ee38f85130ff1 0x23f638583530eb5 0x23f41ac83510e1d 0x1d8c28a870a91ff) (w 0x240e1ed84d29203 0x241638a85130f91 0x241e186830b0e09 0x1e9a484c61b0cb1)) (q (w 0x1c2a485c7030616 0x1d72486c7110696 0x2436486834d06b2 0x1cb639687610029) (w 0x239e47488e70029 0x1cf63e2873d0029 0x23743fa850f0e31 0x20242878720921f)))))) (q (q (q (q (q (w 0x1c9c29c87229223 0x203c29c880a9227 0x34248ac9130a1e 0x143c4034917853e) (w 0x143c38449198e3e 0x15442f047458e8a 0xd64113491b8a96 0x141c19f813c923b)) (q (w 0x12b42288496923f 0x74e0cd81d2895b 0x248630486031001 0x1e8439081110df9) (w 0x249618c835e9247 0x249e18981f505dd 0x2102494c2ff0f39 0x136a495c6570c92))) (q (q (w 0xbb2496c3cf0896 0x15c052492f84ee 0x16442c4493180a2 0x99e0f282669267) (w 0xb20e8c1df03a1 0x12dc24a49358756 0x24e622585d2926f 0x175249dc5910c59)) (q (w 0x7a41e6493d84da 0x250612085bc927f 0xbfa4a1c31305dd 0x1d024a2c29b0546) (w 0x834101494783ca 0x199a4a4c2ff060a 0x68c00086710d32 0x202c28787229297)))) (q (q (q (w 0x19a43338000929b 0x19a621185bc8ccf 0x18ba4a7c5910c65 0x119c28449518bd2) (w 0x255613682b692a7 0xae24abc30706bd 0x2e400a4959837a 0x6f4114495b8042)) (q (w 0x6842a5853e92bb 0x108c12085be8a7f 0x17a42ea495f8c92 0x1c5a4b1c63d12c3) (w 0x1c6a4b2c50d0a1e 0x25964b287e70a2a 0xd7a4b3c5e90c75 0x9dc15a49698616))) (q (q (w 0x1b0c28786d692d7 0x1e0c287870c92db 0x25c62c785bc92df 0x8924b9c8390449) (w 0x13c446749758482 0x1d9a4bcc4d312ef 0x25724b9c65712e6 0x143c38a495d8cae)) (q (w 0x1d163a280151142 0xada4bdc1bd044d 0x9dc15b497d81b2 0x174c2c7896692ff) (w 0x260e26683009303 0x26163b3850f0e15 0x135a4c3c07b0d65 0xaa431d49898242))))) (q (q (q (q (w 0x6d415a498b8c82 0x263e234845e931b 0x19022e6c5cd0b49 0x9b415a49918b1e) (w 0x265618383609327 0x136a4aec07912b9 0xada4cbc37906f6 0x13a4451499981ba)) (q (w 0x266e29785331147 0x25224cec4310a59 0x267e1828949833a 0x18fa4d0c3c9015d) (w 0x8f435d49a3864e 0x88411f89a58ee2 0x269641d89a4934f 0x75a4d4c1ed0b15))) (q (q (w 0xe424d5c5b30b5e 0xe424d6c4af07aa 0x126c24b83a10952 0xf5400a8459135f) (w 0x1cdc3db87ad07b6 0x3b41ed889e9363 0x1c424d8c8bd1362 0x26d63d789b38a2a)) (q (w 0x143c38849b19362 0x26e61d08498936f 0x26c43d949bb895e 0x11944d649b1936e) (w 0x22f401584990936 0x1edc3d689b1004e 0x26c64db87b2935b 0x26b64d987af135a)))) (q (q (q (w 0x104443488b51361 0x8c4d687ad07f2 0xac24c849b08ca 0x26f64da8027117a) (w 0x16f24dfc45709b5 0x10ac45a49c18b22 0x14b24e1c7af0f5a 0xe84245839109d6)) (q (w 0x12bc1e649c5889a 0x13ac0f181e10722 0x24c2d784d903a6 0x78e22689c50822) (w 0x154208848b0a59 0x227c4e181e3099a 0x1edc3d68459089a 0xe841c841e38f5e))) (q (q (w 0x240c02a84eb0822 0x13ac1c849c589b6 0x12a4274852c938f 0x26bc27584d29393) (w 0x27244e2801501da 0x22540c5852e938b 0x12a427480eb09aa 0x109421989c3135e)) (q (w 0x143c3d981e3138a 0x26f44d987af0e22 0x1cdc3db87ad135a 0xc4c3774895917a) (w 0x270c27484d2935b 0xac24d49bd87f2 0x11b41c849c5804e 0xfac43484971397))))))) (q (q (q (q (q (q (w 0x26f64de89b0939b 0x225439b85b303ad 0xac20841d78b5e 0x26f40eb89cf8046) (w 0x26ec3d741d7936a 0x75c22688bc937b 0x270c4e781e293a3 0x27440eb88bd0f5e)) (q (w 0xe420ebc9b11366 0x143c3d983d51392 0x1eb420183a10e22 0x26d40eb88bd0f6e) (w 0x14544d587ae83af 0x78e39b88950e22 0x12644db84b10f65 0x9c0eb8895917a))) (q (q (w 0x193c4a141d783c6 0x11bc1c841e38cae 0x12a425783909287 0x26de1d5849a9357) (w 0x12641f183b90721 0xf2449a49d18a5a 0xf5c1c8889f0932 0x1edc3d6844d08b2)) (q (w 0xf5e1ea83db0e6e 0x1eb41eb89af1361 0x1ebc1ea81d70f6e 0x13041c841d79366) (w 0x75e0eb88bc87af 0x132c45e89ab0929 0x75c20687b70f5a 0x30c26b440d87aa)))) (q (q (q (w 0x14b44d588bc926b 0x1edc3d683d5081a 0x75e4d881d7080e 0x26d2203c3e509ad) (w 0x26cc4e141d783ae 0x7d43c9440d8a5a 0x274e25884989367 0x275630c82a70c01)) (q (w 0x1c4445e85151379 0x1eb427484eb0722 0x7d40f149bd8f6e 0x275e14e834083c7) (w 0x14b4269848b1179 0x75e44a81d7137a 0x26ba44ac4e9138d 0x1ebc4e18425089a))) (q (q (w 0x1eb438888bd0a2a 0x75e4d881d70f6e 0x15b44dec1bd0ab1 0x3fc07583cd0ef2) (w 0x14e400a808b0316 0x1ee401085330f76 0x16bc20887bf1162 0x124c05e84cb08ae)) (q (w 0x194c1fc842b0742 0xe4427781d70e6e 0x26c427589ab09d2 0xc1207fc7ad0f6e) (w 0x3fc4da49c384da 0x26d61ea841081ff 0x12bc25489ab116a 0x2e444f80290926))))) (q (q (q (q (w 0x1cdc3db87ad12b6 0x100c24947378f5e 0xf544d5852d116b 0x14543d7873709aa) (w 0x75c3db87ad0e22 0x135a39bc0ff1362 0x174269495b81fe 0x1cde07f873712b6)) (q (w 0x10324adc9810b0d 0x3fc39b848d089a 0x160207fc1d71362 0x62a0ebc61903d2) (w 0x22f2206c11f01d2 0x16442dc40ff81fe 0x22f60f1876a8e6f 0x217a459c42b1165))) (q (q (w 0x77c0e949818cae 0x524ecc2c31363 0x124a362c6d10d8a 0xa8c1b549db8812) (w 0x277e2d8853c93bb 0x278613782751295 0x278e24b84670a5d 0x27524f2c43d0721)) (q (w 0xb0a4f3c6190aa2 0xfac29749e9850e 0x90411349eb8a66 0x27be143830493db) (w 0x1fb24f8c3230601 0x14ba4f9c22503ea 0x13b44fac5310782 0x27e6183864093ef)))) (q (q (q (w 0xe444fdc46f0c75 0x1d924fec4370b86 0x18ea4ffc7630a22 0x8f43b14a018be2) (w 0x280e4d285ab0d5e 0x14f2502c57f0c31 0x19943e0453d8a96 0x108c2904a078cba)) (q (w 0x282e22b84969413 0x178242ec4b710b9 0x114c26b8a0d88e6 0x28461858888941f) (w 0xd7a509c6210edd 0x147250ac6510c8a 0x285e32786450946 0x186250cc4ed0c7d))) (q (q (w 0x101c26d41e983d2 0x2fc17a8124880f 0x144c06d81449437 0x287e14385e6943b) (w 0x28860c484390a61 0x2872511c65d0cb1 0x12c424b4a258222 0x134c02e83dc944f)) (q (w 0x197c4924a2989ae 0x14bc0bf8448924b 0x28ae1c583870a5a 0x19622d3c3f10b4d) (w 0x10641fe4a2d8cc6 0x18742c88586945f 0x7c1df80409463 0x12f41c84a3383ce)))))) (q (q (q (q (q (w 0x12ec1eb4a358986 0x279621b89e487af 0x28de15082a905f9 0x51251cc07d028d) (w 0x28f61a98a3b8222 0x28fe34e81510d81 0x2bc05580190081 0x29061d4849a8033)) (q (w 0x178a521c83b06c5 0x106c1fe4a45850e 0x1f40a44a4780fa 0x292e03e884a9493) (w 0x512526c15b1439 0x1472527c35701c2 0xc1c3174a5189ba 0x2956271851c94a7))) (q (q (w 0xdfa52bc10b1439 0x187c32c46818d02 0x296e1ab875894b3 0xd7a4bec35712f9) (w 0x61c4534a5d82e6 0x29862e5861894bf 0x125a531c1531429 0x2a2532c4930052)) (q (w 0xebc24940338066 0x17a43164a6794ca 0x29ae20c85bc94d3 0x1962536c49d0a31) (w 0x15b42dc4a6f8c12 0x29ce25881d694e3 0x1d6253ac4b10a59 0x29de47f8357050e)))) (q (q (q (w 0x29e61f883e709a5 0x75a53dc2d50d8d 0xfb42964a7d88d2 0xf5c53e4a7f87e2) (w 0xc9c47f4a7d8722 0x106428c4a81921a 0x17d413f85e29507 0x128c53d8758950b)) (q (w 0x15d430c4a878c1a 0x2a2e23486189513 0x1482536c41914d9 0x2a3e3ae8a8d82e6) (w 0x2802548c0d90289 0x19843ba87671152 0x2a4e3b0876b0cb6 0x179254ac9771401))) (q (q (w 0xdfa54bc5f504fe 0x5941af467f8cfe 0x2a6e53787649533 0xff254ec4b114cd) (w 0x127428e4a9f80fa 0x2a8e09184da9543 0x1c2a552c3990aad 0x296c3854a7794ee)) (q (w 0x2a9e454863a94b7 0x2432554c3a90925 0xdf429f4aab8312 0x245e05a89168a7f) (w 0xa4a29ec1a10a79 0x66c0e74293833e 0x18062a88600839f 0xa422a0c1a10a81))))) (q (q (q (q (w 0x6741004291833e 0x80e0ce82028403 0x75222fc37b08bd 0xddc1d741d58336) (w 0xa3e0cf828e875f 0x812146c19f0519 0x153c2d24205833a 0xf761bc83dc8b4b)) (q (w 0x1602427c379109d 0x153c2d145818a9a 0x21c60cf88708b47 0x7424d2c35b1349) (w 0xdec4c741d18336 0x277e0d089de931f 0x211a556c35b1219 0xdc41e948478cca))) (q (q (w 0x15ce2a2857287a7 0x9ea2a4c5490bdd 0x6540e0427b832e 0xe7e1b7839e8383) (w 0x21ba0ccc1990a75 0x394256453b8a1e 0x17be038891e895b 0x280a2e6c54f0b99)) (q (w 0x198442c486f86b6 0x21ae1bb886a90b3 0x23ba440c8d51101 0x198450448ef8e2a) (w 0x273647489cc923f 0x28aa493c61f124d 0x23fc4304a0389fa 0x26be47489ae90c3)))) (q (q (q (w 0x121a504c357056d 0x14944fe4a2b8a16 0x28961a98a2493fb 0x1482557c6650a39) (w 0x145451c4ab18a1a 0x2ace28781449473 0x196255ac6610b71 0x240447b4ab78c1a)) (q (w 0x23de47c88f69573 0x2336c66d0001 0x19c40d140018cd6 0xdfe33e837e8347) (w 0x1a2a307c6970c1d 0x1a6c000466b8d32 0xdfe34d837e8003 0x19d2338c6890cfd))) (q (q (w 0x19ec33646758cf6 0x66e0cd80148cdb 0x520d0c1a10029 0x67c00a419d833a) (w 0x6960d28014833f 0x5233dc7390029 0x1d2c00a467d8e12 0x1a263aa80148cff)) (q (w 0x52345c7510029 0x1d3400a46978dce 0x5635180148d33 0x6ca003c0070365) (w 0x440d9400d801a 0x6ce39d81b28023 0x6662a183750331 0x14f22a1c7cf0e8d)))))))) (q (q (q (q (q (q (q (w 0x152c2a0469b86fa 0x1a8e2a589de8a83 0x19ea0d0c37d0341 0x1f3c0d9467b86da) (w 0x17361f685cc8367 0x19fa33ec7150cf9 0x1f7c344467f8fa6 0x1a2e3ed868a8d13)) (q (w 0x1a6234bc6f30d2d 0x1ab400a46998fae 0x1ab62898a4e802b 0x28ba1a8c351124d) (w 0x10f44fe46e78a1a 0x1ce60a78a248e13 0x21c239dc15f1471 0x10142964747857e))) (q (q (w 0x134c514846f0e97 0xe4422984e90bc2 0x1d363b0853d0ed6 0xb0a0e9c01d03a5) (w 0x1c0cf47518046 0x10942da4755801a 0x16c10147cf886e 0x1405e89d8924f)) (q (w 0x2c060899e93bf 0x2896186888893fb 0x29ba3e7c7cf0a59 0x1dd43b289ff0c3a) (w 0xf541f185f114ea 0x17842f384d314ee 0x1dbc3b687610a7a 0xf6426c4a2f89d6)))) (q (q (q (w 0x29be51c870a949f 0x28623e7c4eb0f9d 0x3742424a77864e 0x121406d870a9577) (w 0x1b1c47c8abd8c12 0x1d943e7849d098a 0x1db4517844b08ae 0x2a4c3b847cf8e9a)) (q (w 0x1a517c3ed086e 0x1d742e7825b04c2 0x67c549865f0ee2 0x18441ec83e70eea) (w 0x134c05f85f50be2 0x1d8420385e10bce 0x1f43b14abf8ed6 0x13640bf83d50d4a))) (q (q (w 0x52451e810b0dd2 0x53427580db143a 0x2afc2258abc9583 0x127426287650d8e) (w 0x1924517852d14ea 0x1d8429e876d0f9e 0x28323a6c74d09d6 0x11a42f347cf88ce)) (q (w 0x3845044a0d8bc6 0x13a41fc8a28957b 0x2afe3b0876b0722 0x2afc561c5af0ec5) (w 0x36c51e4abf8e9a 0x18fc10d85a4958b 0xe442298abe958f 0x19ba55fc7610ed6))))) (q (q (q (q (w 0x17cc5444317862e 0x2b2e19b836a9593 0x2a7a566c5a90ee1 0x19b43474a9f883a) (w 0x5fc298468f8332 0x80a567c5010872 0xc641b04ad180ae 0x44003872c95a7)) (q (w 0x53c50e4ad5801a 0x2b660ac8a1c95af 0x7344f480d30285 0x1cb4374815100fa) (w 0x42c091811f0e16 0x28843528a5b11fe 0x117426c85af0ec6 0xff256dc4eb09a6))) (q (q (w 0x1f420e8adb079e 0x1a942d787630e16 0x1d742d487711442 0x2ab63a684eb155a) (w 0x52256dc3270c81 0x189432c4add81c2 0x2b8630e865895bf 0x1d62571c055012d)) (q (w 0x187432c860d059e 0x26944e04ae58ede 0x104c21c84370ee2 0x1dd2573c7750ede) (w 0x1362574c76f15c2 0x295c2034aeb94ae 0x25244f74a57829a 0x2b043ad8949850e)))) (q (q (q (w 0x2bac1ec8a5709a2 0x2ba430687590e16 0x1b1c2758531029a 0x1d74573852d098a) (w 0x295e3ba84eb15ca 0x115c560c3e309a5 0x1c2a572c4eb14ea 0x1b1c0a6810b143a)) (q (w 0x1364298852d098a 0x295c50083e707da 0x13ac5568ae50eca 0xeb424d4a57957e) (w 0x134c1ea8900955b 0x295c27588f908ae 0x12ec5644a57957e 0xfc45498acc9593))) (q (q (w 0x2a4e52b8abf0e9a 0x1d742f883670c7d 0x14c432d86630eea 0x295c55f8a2f1526) (w 0x174a3a6c74d159a 0x24ec3b74a2f8a72 0x2a4e29c8aa494af 0x1dac16c82df15a9)) (q (w 0x1d843b588d0957f 0x2b9e2c785b891a3 0x1262575c4690c7d 0x17a42e94aed81a6) (w 0x2bc6338869295df 0x50a579c44b0901 0x188432c4af580fa 0x1cb257cc76f15ef)))))) (q (q (q (q (q (w 0x2bee24b8a650172 0x135c05c805d0e59 0x2bf624b8a6509a6 0x188c32c4aff889a) (w 0x96c191836a9603 0x12ec468852e9607 0x2c163b0876b0722 0x28a4583c5c71515)) (q (w 0x2c2625d852d0892 0x16bc2028a7d09a5 0x14b4584899d14fb 0xe4425d88d11556) (w 0x2aae58287610ed6 0x1962582c0db0291 0x1962584c7650c0a 0x2c363b68b0b8c06))) (q (q (w 0x17ec587cac70c75 0x2c4e08584d89623 0x2aac57c4b15879e 0x12ec57f87650c0a) (w 0x1d843b5839111a2 0x14b2555c74d0ee6 0xe4425d899d14fa 0x2c5e2fd863a94fb)) (q (w 0x125a58cc10b0d59 0x290c3ae4b1b8896 0x12ec57f89fe9487 0x29f43b0876b0722) (w 0x234455587610ed6 0x277e06189de91a3 0x2b524ffc0250935 0x5b45574a7d8ed6)))) (q (q (q (w 0x141428383909557 0x141e23689fa8a0b 0x29f24fdc1730d8d 0x178a56ac2dd05ae) (w 0x4743964b1d8bf2 0x2c7e26984d908b2 0x2ab2590c3e9014d 0x115c57e4aad81de)) (q (w 0x2c8e0b0835e95fb 0x80a592c4190a41 0xc02593c305065e 0x47c17f4b29864e) (w 0x2cb630e876e9657 0xa42597c3ad0931 0xc141808b31853a 0x1364060845e9667))) (q (q (w 0x2cde4f28530966b 0x117c4fec0c313f9 0x10f421b88d09673 0x34c58d4b3b8a5a) (w 0x2cf61e784d89637 0x12bc29983b9106d 0x2d061ee84d8967f 0x28a422f800b0182)) (q (w 0x2d161978a7c9687 0x27525a3c4e30a3d 0x13cc1c84b49870e 0xef44ea4b4b89ee) (w 0x2d3e20c851e969b 0x15ca5a8c3a70931 0x166c31d4af195e2 0x112c1e7895a96a7))))) (q (q (q (q (w 0xa4a4adc4d709b2 0x2b325aac2c30536 0x12d424c4b578832 0x12ac1c84b59874a) (w 0x3bc5974b5b896a 0x131c25f839096bb 0x2d7e23989d4897f 0x20f623683eb1079)) (q (w 0x2d861c3857b13a9 0x2d2c5b1c57713a9 0x1d840aa86e909e6 0x2d9626e851f0ed6) (w 0x29f259acb3509a5 0x76c5784b678546 0x13842dc85bd076e 0x1da428f852109be))) (q (q (w 0x1dd420c85530ebe 0x76c0ad8a7a83b7 0x1dc432c86070eb2 0x135a0edc7730b52) (w 0x1cb422c8b698232 0x76a58fcb1f07b2 0x1dd42d487710b22 0x2dae24e8ab083b7)) (q (w 0x56c36384b91611 0x16a43b884190a42 0x76c3b74b09893a 0x1c2c3b38773161a) (w 0x77c16081ce83b7 0x73e24c856b004e 0x134c26b83d915f5 0x9c413c894a95f7)))) (q (q (q (w 0xffc2c180850bb2 0x9c62ca841907f6 0x3ac0c780410149 0x91413883930932) (w 0xcbc3ae883b0eb6 0x17f453e83390432 0x8d431d86410bd2 0x1da42dc85bf0b1e)) (q (w 0x1d9c20c872b0ebe 0x1141ec84d900aa 0x2bec22584590e5a 0x15dc2bc8391163e) (w 0x2bfc3b587610ada 0xcbc149427196ba 0x116424886410586 0x15a41c88afb0b42))) (q (q (w 0x73c1698a7d074a 0x1dc41388619054e 0x1db43ac8aff0b52 0x181430186070eca) (w 0x1c2c3b9876b0cb2 0x76c3b085410ede 0x76c5848b0c83b7 0x76e38587670ee6)) (q (w 0x1dcc5868b5716c9 0x9e65ab851884e3 0x9c4586849d09ba 0xe940e742718ee6) (w 0x1db45ad85770b07 0x196430286030eca 0x76c138897709ea 0x1dcc3b587610a82))))))) (q (q (q (q (q (q (w 0x18fa0edc70b0ece 0x2a2138c5fd0656 0x2fc148459580ee 0x76a2ecc2fd0602) (w 0x27520edc7731426 0x2752395c3870786 0x1cac468838b14e2 0x164429684130ed6)) (q (w 0x2cec3b887750ede 0x2c2c3b9494b83b6 0x13ac4688b630eda 0x1dac0ed894b09d2) (w 0x13640858a6e9297 0x53421c83e30d4a 0x252c276852d0a5e 0x73c5864a6f83b6))) (q (q (w 0xe1c1e183b91686 0x14b42a08a6f11a2 0xfe43b0894b09da 0x1dcc50981db0ee6) (w 0x1d943028af891a3 0x1dcc0ed88d10962 0x234614282c283b7 0x1d724a5c2a90c01)) (q (w 0xf9453a49fb93f6 0x6a43004a1387c6 0x3743ac46018b02 0x29be16982e30d8e) (w 0x15d43b884190e6d 0xcf419f8a7c95f7 0x2c361de84929613 0x2ad258fc45d0bcd)))) (q (q (q (w 0x2aba55ac4190b22 0x9742e74b5782e6 0x18fa5b2c59f16c7 0x5b43ae4b6d8436) (w 0x2c2453e86e90672 0x2b9c31e4b098546 0x1dc42ba853c95cf 0x15b43088ab50bc2)) (q (w 0x14f255ac76f0ec2 0x29f25b7c5e10b52 0x173c352826316ca 0x14645b8c4130836) (w 0x2a0c3b88b6f0bea 0x2d6c53c849d156a 0x76c22b87610ed6 0x2ad627a8a009507))) (q (q (w 0x2d6c53c8a830eea 0x76c3b5876108ae 0x1db45368acc9507 0x1d9c54187650c12) (w 0x2a0e0698ab294db 0x178429e855f0936 0x1b1c0ad87610c22 0x17d45b84b738972)) (q (w 0x2dac20c877116de 0x42c385815b16e6 0x12e426b8a790d8e 0x1dac3b0845716b6) (w 0xb3c54786c696d7 0x18343ac849d05aa 0x29b426e8b6b0eca 0x2b343b3841903b6))))) (q (q (q (q (w 0x2dac3b286090eda 0x29b426e876703b6 0x115c53c8b5a94db 0xef457d8a66951f) (w 0x1dbc1fc87610ada 0x186257dc4930eea 0x2bf426e8b6b94d2 0xe425b7c7750b22)) (q (w 0xafc3ac4b7187d6 0x1db429e860b0bce 0x2bec5b787710b52 0x19343b08457092e) (w 0x128c5464afb8ede 0xb5416786c70eba 0x2dbe14382fe951b 0x18343ac84191519))) (q (q (w 0x2b340ed8afb0eca 0x2bec3b286090eda 0x2c344bb4a8d83b6 0x1dac3b08afd08ae) (w 0x25dc5b68a00959b 0x1db4164857714fa 0x1d9430686090eb2 0x17c430c81e9159a)) (q (w 0x1dac3b08a6d151a 0x1dba536c76703b6 0x29b45744a8d95c2 0x2d6c5478ab495d3) (w 0x127413c8766951f 0xb8c52e86c684f3 0xa8c55f8a7d0eba 0x280431f83070436)))) (q (q (q (w 0x17c43b3827909ba 0x178213cc1db15d2 0x1db429e839915e6 0x17c4547876504f2) (w 0x1dac3b0849d15d2 0x27ea13cca6d03b6 0x27ee53e8abf05b6 0x2b9c1838b0906bd)) (q (w 0x128c36382e10eba 0x106456687650a32 0x18642b681e90ece 0x2ba40ed82790be2) (w 0x2ad62ce863c94db 0x2802566c2a31689 0x114c4bb83910b36 0x15ec29e85e115cf))) (q (q (w 0x1d8453687710aea 0x2ba42f886190ed6 0x2d9a536c1db04f2 0x1374500863f0436) (w 0x2ba42f881e914da 0x2a6a13cc1db04f2 0x1db41de84c1106e 0x76c13c874d0aee)) (q (w 0x1dd2536c775165a 0x29b430c85e914ae 0x9e40ed874d0982 0x290a52bc775165a) (w 0x1962521c14d0302 0xafc536c7590c16 0x130422b84970bce 0x2ba613c81db0e9a)))))) (q (q (q (q (q (w 0x2a6a579c3690b9d 0x18743b6853d15d2 0x295c3b8876f0b52 0x290a52bc7750ec2) (w 0x290e296852f087e 0x2ba63a684c11675 0xb5457dc2cf0315 0x19643068759161b)) (q (w 0x10fc3b7861d1486 0x2bf4296852f0eca 0x295c26e8ae90ee2 0x76c3a684c10eea) (w 0xc0784a4384f2 0x2ba6276852c94af 0x13042f886190786 0x290c13c81db0e9a))) (q (q (w 0x9e60ad870a83b7 0x155a521c3d51669 0x17ec0eb4afd8a72 0x22c3964b2d870e) (w 0x17ec1c84b3b811e 0x2d9e2d7876c968b 0x2dce0ed87630c06 0x2b0a55dc4a31575)) (q (w 0x2c441c84ac383b6 0x2dd61c58a429623 0xe425bbc3c30c31 0x2be258bc977162e) (w 0x136257cc77316e6 0x3240624b739696 0x2de620184d28193 0x2dee19c833514f9)))) (q (q (q (w 0x15225bec32705f9 0x29ea2a4c6710d2a 0x1db4536869584f2 0x76c3b18a6d8b5e) (w 0x1dd428e876f0c3a 0x8740534a7b8ece 0xf2c22d863d1676 0x75c2f089fb1612)) (q (w 0x12e429e861903d2 0x108c36385af0d4a 0x14640a682790826 0x1d8c3b587610a3a) (w 0x29ec2f8877103b6 0x28024fdc76715f2 0x17c41ea84cb158e 0x2b1c4298410958f))) (q (q (w 0x178c22580c31676 0x1db429e86090bc2 0x104c21186a51586 0x17c44fd87650a32) (w 0x76c3b1876114f6 0x14663b88af90ece 0xa6614c84630a91 0x18b2231c5f30bc1)) (q (w 0xed420f86330532 0x1dbc2c886950a3e 0x1da4326860b0eb2 0x1db43b885d10ebe) (w 0x1d9c3ba8ac3151a 0x126214cc51915f2 0xef42f18759057e 0x1db40eb853d0c16))))) (q (q (q (q (w 0x1d8454387651586 0x17c430c87670ed6 0x146424e8af90532 0x2b344c1863e876b) (w 0x21cc32c86250eb6 0x17842f1829b14fa 0x1dbc1da8ac30a7a 0x1d8414c85f103d2)) (q (w 0xa6628c849d15f2 0xa640ed85ab0ec5 0xed614e828c8533 0x1d8c5b3861b1615) (w 0x107e3ba877303b6 0x1c2c3968a83136d 0x240c26b810b0232 0x138c37484dd08ae))) (q (q (w 0x1dd420f81db0ec6 0x2da228cc7670532 0x1824546454988ba 0x14643b28ac30eda) (w 0x2e452045198eea 0xfb41c846338182 0x1cb60cc858c8d2b 0xbd43ad862505d9)) (q (w 0x9b42d288ad0216 0x18fc2f183070436 0x1dbc0ed87630c76 0x2b0c29e85ab0be2) (w 0x1d8428c875b95f2 0xa6426e81db0ec6 0x1dbc30e8a6c8a33 0x14640ed87630eea)))) (q (q (q (w 0x22ac56a47698ece 0x53438581610eba 0x14643b482790d8e 0x9e63b3829909ba) (w 0x290a14cc0db11ed 0x13043a6451989d6 0x124a3b4c279083e 0x2a6c429c4570742)) (q (w 0x187420f874d0ed2 0x1dd42d7876f0eda 0x107e0ed876304f2 0x9e420f84ed0eb5) (w 0x76e3b081db0ec6 0x18f213cc5fd0c7d 0x18441c88b7b07e2 0x1dac3b083c70afa))) (q (q (w 0x166c5a2441f88da 0x15f45bd86410c7e 0x1d6e3b587610af6 0xfac31e84730721) (w 0x172c2be875b16f6 0x1da63b587610786 0x2dec47bc6130c79 0x2afa2e0c57d0b82)) (q (w 0x167455f498384b6 0x18ec41e861893f7 0x14c426088a89483 0xb7c5bd4a6d8a66) (w 0x260c4fd85ce94f7 0x260a3adc75b1307 0x19943ae875b083e 0x19743ba86610ee2))))))))) (q (q (q (q (q (q (q (q (w 0xe442328a28883f 0x112c5174a838b36 0x17a4269876d0ede 0x18ec1f185a90ee6) (w 0x20f45418b171402 0x1dc43ba841f0782 0x1dac3b086610cba 0x107e0ed86470c8a)) (q (w 0xa66385807d0531 0x1b1c59b86a5029a 0x12ec2758a210eca 0x1d741eb84b1098a) (w 0x1d8432d865f0ee2 0x2a7c3b84a838ed6 0x6243ad870b0d4a 0x1a9414c87648eb7))) (q (q (w 0x173c1098a7d04c6 0x1d6c3ae86630ee2 0x190431d85fd0c22 0x2cd436383cf07ce) (w 0x12c426284bb0e9a 0x1dac3b084c107ae 0x1dd42768531029a 0x1d9c0ed87631506)) (q (w 0xf8c59a4299883e 0x1d341eb84b10976 0x1dd427682990782 0x1d8c20f87671506) (w 0xa660ed876b0ec2 0x196c20fc5ab0ee1 0x107e330841e8eb7 0x12ec276874d1485)))) (q (q (q (w 0x1d9c26083d70962 0x1d843ad8775083e 0xa6614c81db0ed6 0x260a3a6c42507ad) (w 0x1d743b887750b82 0x170633286610cba 0x1f4167886d0eb1 0x61c38586a50d8e)) (q (w 0x1dd432f875d0312 0x14b429984ed029a 0xa640ed85c10ece 0x36c55c45c18ec6) (w 0x1f457f87650e16 0x5340c3870b0d8e 0x110c27486a50a5e 0x1d9c3b8875d13ca))) (q (q (w 0x1dd432e865b0cbe 0xa640ed876b0ec2 0x19024c1c5c10ec6 0x124a4fdc9fb14f6) (w 0x24e63b983b91272 0x24e43b284a30a35 0x1db43b787730a72 0x1b1c2d485e90be2)) (q (w 0x191c32282e10c32 0x5ac26e87690826 0x110435284f90dd2 0x19943ae89fb12ee) (w 0x1d843b589830532 0x76c33087710b82 0x36455c451b8ece 0x1b1c0a682cf0eb2))))) (q (q (q (q (w 0x1d8c385807d030e 0x198c3ae81890d4a 0x260c276852f0ee2 0x1a9628d81db0532) (w 0xa8c53e8a6f0911 0x1db451483990896 0x2a2450c87650b3a 0x10f42fd8aff162e)) (q (w 0x13b435289e5086e 0x1dac3b089830a36 0x1d8c14c81db0c8e 0x1134514451b8b82) (w 0x13b43ad87748b83 0x1a9620f87670a5a 0x1dc432d8b110ee9 0x22cc215843109d2))) (q (q (w 0x107c3b386a5084a 0xa6428d876b0ec2 0x85c31e41db83b6 0x1d61f480748533) (w 0x136220fc3ab0931 0x7fc180451b94a2 0x1ba62718aae8d4b 0xd823adc61d129d)) (q (w 0x4543364761847e 0x13f41c847638226 0xc241af47678a02 0x1da63018b008613) (w 0x1dae180829d0609 0x1e1c008800d0e61 0x1dbe27d86408edb 0x1db23b8c11f0601)))) (q (q (q (w 0x11942f0476d800e 0xa7431f477588de 0x253e23689c69273 0x260e26c80c109a5) (w 0x271e20383dd09b5 0x1e1c3b649fb817a 0x290e21985308edb 0x1c32528c1610e19)) (q (w 0x9645654a6f82aa 0x2a0e0ad870c94f7 0x62543c28b05fd 0x7ae05781eb0796) (w 0x2a3610982170c81 0x2a6e047808b0e61 0x1df43988865163d 0xa0c2fa85e29573))) (q (q (w 0xc8c190876c957f 0xc0405f82fc9587 0x2b2e189875a958f 0x2b3616b82dd0ed9) (w 0x2d6a56ac0550e89 0x243c48c8af987aa 0x2bfe287871512ca 0x10e08381e70085)) (q (w 0x27042e989670e51 0x41e32786530c92 0x25ba4b3c16b0dc9 0x27345bc4b018586) (w 0x1d6c4a649cd8936 0x1d14091870f0626 0x2e453287290dca 0x137423689771696)))))) (q (q (q (q (q (w 0x1c9432484d309b6 0x1c541c8844d139a 0x273648c890f12ca 0x100c57fcaff0925) (w 0x113438d8965139a 0x243c38a89190722 0x2594214842f086a 0x273605c87448807)) (q (w 0xeac4db80210821 0x4840f1870e9613 0xd4438741e38216 0x42c0f187450246) (w 0x2d2c37284db129a 0x1ca42d9898509a6 0x2c2438a891912f2 0x78e48789650806))) (q (q (w 0x104404589cd09b5 0x2c240f183a10936 0x78e2018965121e 0x163c4e6c1f50b11) (w 0x133409183f70e1e 0x24cc3944b0b8c9e 0x2c2c03088ad03da 0x26144a6891500ce)) (q (w 0x10441d085b30722 0x1c5448c864f0116 0x100c4b285af1222 0x78c22b844d0e4a) (w 0x23c2084067921e 0x11640f14b458756 0x16ac03341e3921e 0x243c5a281e30e8a)))) (q (q (q (w 0x2592033c40312ca 0x25dc26b41e38b56 0x2d9e5ad84928807 0x259403383d5121e) (w 0x1d125b4c7151232 0x2de648780ed01de 0x243c4b283a116d1 0x193c329895a96d3)) (q (w 0x16bc488891512b7 0x134422b84cb0e4e 0x25344b2890f16d2 0x2bfc4874b6980ce) (w 0x2e4255849695ff 0x135c57f83ab0e8a 0x2da41c88977089a 0x1c6c38a890f1232))) (q (q (w 0x259403383db07aa 0x2dee5ad849696d3 0x2dfe22c87150172 0x283c5c0c9151461) (w 0x14f43a2839116fe 0xea41d583a11222 0xf3c38a890f1232 0x1ca44b283db07aa)) (q (w 0x25340f1872516d2 0x20dc5c0453d80ce 0x1c54487891916b6 0x25344b283d5079e) (w 0x1ca40f1872500ce 0x2592033c53d16d2 0x19c488453d8b5e 0x2c2457140678a7a))))) (q (q (q (q (w 0x134c26d883d0822 0x186229ec4930b66 0x12742914ae396be 0x275430081d68a47) (w 0x261412089c08c03 0x108c4b286490b66 0x1ca438d80670d42 0x2d7e0f18725129a)) (q (w 0x21825b4c2a10521 0x2bbc5204b7f8482 0xf0c38a864f0ca6 0x2dfe5bf80790822) (w 0x17f417f82bf0521 0x2d6c30c84990c6e 0x176a5c0c7150ada 0x2e044af49c39386))) (q (q (w 0x257c4b88b7e92bf 0x1924266897709ea 0x1c9c22c844b0e2a 0x257e120842308ae) (w 0x19244af8971020d 0x108c22b87270896 0x2bbc30c495f8482 0x1c944af898492e3)) (q (w 0x259448c85ab0b66 0x253403386a10e36 0x2d7c4878457122a 0x1c94120810692bf) (w 0x2c2c209886b07da 0x1a8426c804f0896 0x2454393894d00ce 0xeac3a2855308ae)))) (q (q (q (w 0xe445af897708b2 0x11344b2895f0742 0x41e38a8919121e 0x259408385b31309) (w 0x1344265895a820f 0x115c3938915020e 0x41e5af894d121e 0xf5457f83a11621)) (q (w 0x2594487891909a6 0x41c38a8b5f0e36 0x124c0b5852290d7 0x25dc27c83a10dca) (w 0x1c94211886b09ba 0x243c48c864903c6 0x1a8438d871512ca 0x19e0838b5f00ce))) (q (q (w 0x259403385af0e41 0x41e23684d680cf 0x1d120f1c1f50b19 0xd443ce81230242) (w 0x20440858b4b0df2 0x102c4bc84db09a6 0x246424d89b70742 0x19c28787cd121e)) (q (w 0x25944a685b3130a 0x2c2441e8a648a47 0x133c05c81230e8a 0x1f344b2890f1232) (w 0x21ae29180670a1e 0x101c26d840b16cd 0x25943e6890f1232 0x1d12205c0670a1e))))))) (q (q (q (q (q (q (w 0x1044584895b8116 0x2464247883d0a7a 0x143c3e68965121e 0x133c29180b900ce) (w 0xd44408448f8816 0xe845a589770df2 0x21ac3ce848f0926 0x143c3e6890f1232)) (q (w 0x25342d9898500ce 0x123e205810b12ca 0x1d141ea8b5b14c9 0x2e4247890309a6) (w 0x243c48c85230816 0x19c28787cd12ca 0xb7c49580fe8817 0x1acc0ab82a3000e))) (q (q (w 0x18fc1f685a1168a 0x16cc4c284d10c76 0x24645ad89650816 0x25b4033850f0f9a) (w 0x194c577890f0972 0x2454407844b0c9e 0x16bc488840b08ae 0x243c033850f12ca)) (q (w 0x6d40de8b00891f 0x16cc4c285af1222 0x176c136855912ca 0x203c225864f0ca6) (w 0x115c48a80670a1e 0x16bc488890f0816 0x7c42c4452392ca 0xa5c2f586810cde)))) (q (q (q (w 0x15c42b785db0ba6 0x123c40885910a46 0x193c3298b5b07be 0x20143e687cb1232) (w 0x143c407844b0e86 0x16cc4c2848d00ce 0x102c22b8915129a 0x25942d78911121e)) (q (w 0x1acc41c883e852f 0xf040fa83910852 0x15409184110f3a 0x26144a682970e8a) (w 0x259448c86570b66 0x1164033850f0f9a 0x1344487848b089a 0x2be426c42978816))) (q (q (w 0x1f344b28919052e 0xa5e48780670a1e 0xa5c247c5ab1019 0xa5e033850f12ca) (w 0x148e2c789cd0f39 0x193c32983c312e1 0x102c22b880f0896 0x14f648780670a1e)) (q (w 0x21ae208802115a9 0x25941d084990a7a 0x14f6487840b08b2 0x11644b2849110d5) (w 0xfda435c90f0816 0x1d1402781230a46 0x193c43584990756 0x14f41c8898508b2))))) (q (q (q (q (w 0x24444a68457122a 0x25942d984d90b5e 0x243c205844d052e 0x19c28787cd1232) (w 0x1be40a8814087ef 0x1ec4c0879d023e 0x1264359883901a6 0xe441fb84090852)) (q (w 0x253408589150a7a 0x13644068911130a 0x195c2d585af0b66 0x143c3e689651232) (w 0x102c226845700ce 0x10140a0c297121e 0x24544de43f792ca 0x16cc2b68911130a))) (q (q (w 0x25bc1fb83cd0b5e 0xe8424c8b790036 0xf541ed83910e8a 0x246432982970282) (w 0x113422c87cd12ca 0x143c487840b08ae 0x2ccc3ce414180ce 0x25942d9898503ea)) (q (w 0x115c22c80670a1e 0x102c0a084cd121e 0x2574208429783da 0x1f3448c89770742) (w 0x16cc4c280670a1e 0x132c4b285af1222 0xf36487840b0282 0xa5c1e689331021)))) (q (q (q (w 0x16ac40682ab0c9e 0x202c4b280670a1e 0x9aa14bc0670a1e 0xb4c5bc86350c6e) (w 0xb2424c8619059e 0x1334456856d16b6 0x24644bb83a10816 0x243c4b281410f9a)) (q (w 0x1562135c0670a1e 0x102c22b89150ca6 0x176a1e6c911121e 0x7dc337800104e6) (w 0x1f2c327865303e2 0x203c2258743100a 0x102c22b8915129a 0x6e4033850f121e))) (q (q (w 0x256a000c911037e 0x102c22c8965011e 0x44b981b9921e 0x155c1cf86830d0a) (w 0x261413583cd037e 0x16ac2d98079101a 0x25dc1d983a10822 0xfe446e89190ca6)) (q (w 0x1f3448a829712de 0x244422b80670a1e 0x50426589650b5e 0x1e72000c90f0816) (w 0x25cc0f681f51386 0x203c225864f0ca6 0x24544a68141099a 0x102c22b80670a1e)))))) (q (q (q (q (q (w 0x1e44c28911121e 0x123c4b285af0372 0x6e6033850f12ca 0xe8424585ab0c01) (w 0x113448c81b90822 0x132c4b285af08ae 0x4487840b0282 0x25c2000c9650b66)) (q (w 0x203c225864f0ca6 0x115c48a83c3107a 0xfac1c885af1222 0x102c22681410002) (w 0x19c28787cd1232 0x111a000c965121e 0x41c1c8406787c6 0x50614e8344820f))) (q (q (w 0x2ec0cf41b98426 0x13642338b70837f 0xa8414641f189b6 0xeba135c5e70bc2) (w 0x9ce24d84970776 0x115c2f3429788b2 0x178415085e6873f 0xa342f343cd88ae)) (q (w 0x2cca1fbc457079a 0x101c083440983fe 0x102e1238a24820f 0x2842214c1f51015) (w 0x119424c448b82d2 0xae2247c3ab136e 0x1632287c6530cae 0x10a43ce4523879e)))) (q (q (q (w 0x14f627c86f68853 0x2d522abc3a50721 0x8fc44446839362 0xa44150863c8d0b) (w 0xf1c1de84988e87 0x20162b2869a8e8b 0x7a4151836705c9 0x237631b894a90d7)) (q (w 0x182487c1f505d5 0x2d52488c211043a 0x41a48ac6830046 0x23a424d8497074a) (w 0x2466308863a820f 0x1362495cb2705fd 0x24ce551845f08ce 0x117a4a5c3cf0b15))) (q (q (w 0x6f4404494d88ce 0xe44229840292b7 0x13c4575840292bb 0xbaa4afc997070e) (w 0xc3c175496584da 0x22ca137c34f04de 0xd3e297853309fa 0x29b24b6c5a10c81)) (q (w 0x8f41ae496f8e9a 0x14bc3a6853092e3 0x194c51749738002 0xef41d849818c9e) (w 0x26f61dd83b0930b 0x21224e1c5f11489 0x196c52c4849883a 0x1fc04386a09423))))) (q (q (q (q (w 0x1c5c03d86ae95ab 0x24040ed4ad595aa 0x425888b895d7 0x2be620e85be95df) (w 0x2bfe1ac83550e19 0x1e0a580c0870291 0x1984592495b92b6 0x38430684849613)) (q (w 0x1c440af86aa9617 0x13ac26c4b258f66 0x2aee3068aba964f 0x1e6438b81110de9) (w 0x1c94088870096bf 0x1ab43924b678f4a 0x2de6331883296e3 0x1c425bfc4570bc1))) (q (q (w 0x1a225c0c7af010e 0x2e0e40e800d000e 0x2e1612782490ea9 0x1cca5c3c71f0021) (w 0x2e263cf800d000e 0x1c7c00680070cf9 0x1db41ab8b87970e 0x224e449870c9717)) (q (w 0x75611985b103a9 0x147a5c6c1210cf9 0x28a25c7c6570c96 0xd4c3bb4b918b66) (w 0x2e221a9c89306ae 0x2bfc52d4b898022 0x216c1a688d894b7 0x2366090830490b7)))) (q (q (q (w 0x1c57fc011113d 0x2e4e3db81f903fe 0x1edc003800d15fd 0x72407382c295ff) (w 0xb8416a885a972b 0x2e6606184da972f 0x2e6e3dc83990f61 0x17625cec2a305f9)) (q (w 0x16b42d24b9f865e 0x18fc31e820307e2 0x16b41014ba190e6 0x11cc32082110b4a) (w 0x18ea5d1cba10716 0xa6c5ce4b6d96da 0x7940ef8232973b 0x106c21187ee974b))) (q (q (w 0x2ea632b83fe974f 0x10a5d5c6a30bc5 0x10e24c802d096a 0x2eb624b86150bc1) (w 0x140429883ef027d 0x2ec622d8272975f 0x271a5d9cba503a9 0x7241614bb58186)) (q (w 0xb6416f8006976f 0x251414882fe9773 0x2ef62d4869a9777 0x2efe3c083550ec9) (w 0x1dfa5e0c5f10c79 0xfc42d24bc38732 0xa9c5e2c63f0c7a 0x2f2619582fc978f)))))))) (q (q (q (q (q (q (q (w 0x2f2e39883570cf9 0x2f3638d83570f05 0x2f3e3c683570e49 0x18ba5e8c5370b11) (w 0x1c8a5e9c6510c96 0xb6442d4bd58b22 0xdac16f8ac297af 0x2e2a561c35710b6)) (q (w 0x2f5c5618249049e 0x2f1a561c85b14b6 0xb645c54bd78642 0x296c42d8249049e) (w 0x125c53280f097b3 0x234044867c97b7 0xc8416f8b8697bb 0x2b0c5ec836b0646))) (q (q (w 0x2341194ac390b6 0x71612881c517b3 0x2f7e21c843f0721 0x2f86129824d170d) (w 0x1c6c394876f13c9 0x1c7c38a86650cbe 0x2f8e4bb86408edf 0x1c9a5f2c11d09b1)) (q (w 0xe2c2234be78bae 0x2b86570872297d3 0x2fae045808f0cf9 0x2fb638f87151129) (w 0x2fbe3018bc10e4d 0x2fc612e8263170d 0x1dc25f9c03b0211 0x15ec2e74bf58662)))) (q (q (q (w 0x16a43908bef0426 0x17c45204bef8b3a 0x1c7c38a86030e4e 0x2fe62d4872097ef) (w 0x16745f783c317ee 0x2fde3018bf897df 0x2fe62f889650bc5 0x1c9c385872303ea)) (q (w 0x1c3c5fb85ad177a 0x193432a8307065e 0x167438f871517c6 0x199428f4bef97de) (w 0xb840c6836a97ef 0x147c38d86650e22 0x1a84372816b0002 0x2fdc3884bfb8e36))) (q (q (w 0x1b940b58bfb04b6 0x167432084dd09f2 0x10f438d80010826 0x217a5fbc4410d42) (w 0x1c2c3918ad5047a 0xce438787110b5a 0x1a842168bf7065e 0x13e40c6442d8882)) (q (w 0x19041b58b9717ef 0x2a062d68a81121a 0x2a04126825b1219 0x167421e8441085a) (w 0x18ec2348a28849b 0x93445489e5086e 0x10b638a871f0b3a 0x1c6c3328adf0e45))))) (q (q (q (q (w 0x230c5f7842d0002 0xce4388832f0e1e 0x1c7c2ce824d17c6 0x109c58b442d8e2a) (w 0x93421687150e3e 0x174092424d8b3a 0x17f4195863c884f 0x2e744938944885b)) (q (w 0x45ab4a818b5a 0x2d5c3884adf8a2e 0x7942e74b578d86 0x23bc2608a050c6a) (w 0x189c38f87151152 0x1962477c57d0b6e 0x173c31086070ede 0x1c9c388885b0e1a))) (q (q (w 0x18dc16f82d303ca 0x7a439185f10c6a 0x1dbe47780010afa 0x137416f82e316ad) (w 0x1274477871b0002 0x2794296476f8ede 0x2fbe57b872296af 0x1b0c52ec66514b9)) (q (w 0xb4c183871110b6 0x2fee31f82df05c6 0x2d6c38a85ab1685 0x18545fd4bfd8b36) (w 0x62c5364bfb8ede 0x190456d8bf10662 0x131421b859b0b9e 0x1c545fd871b07ae)))) (q (q (q (w 0x2fee3b7857d0e3e 0x2fbe393860717dd 0x2d5c000871b0cca 0xb4c388870d10b6) (w 0x7a42f885fb05be 0x2a045c3876f17f6 0x2fba540c71f0e2a 0x7a42f882df111a)) (q (w 0x224c38685170002 0x7a2446ca8105a6 0x1c7c38a8b570bf6 0x2236446871b11de) (w 0x18fa449c5fd0c31 0x25a437248ef9152 0x19940b9863f0a0a 0x230c36188ef0e36))) (q (q (w 0xa8c16c82db0e22 0x15ec2fe871f0e2a 0x1c3c4468b871126 0x224e30b888d9502) (w 0x166c1eb8adf0e35 0x1c5438f84dd093a 0xb6c36182d90e22 0x2b7e2fe82a30c7a)) (q (w 0x223456f876f170d 0x1c444618a5c8edf 0xf5c361871b05be 0x18ec183859b097e) (w 0x1c3c38f87150c7e 0x1c545fe85ce95bf 0x2b541124bef8e3e 0x7d45f7823517e2)))))) (q (q (q (q (q (w 0x16b42d5870b11fe 0x17c42fd870f0e46 0xb7c388470b95be 0x1b0c0b885210cca) (w 0x10ec3508b350972 0x1c6c500884f0722 0x1c242e1850715de 0x1c2c20983c10b56)) (q (w 0x2a0438f8715170e 0x1dbc449888d093a 0x17f4151863e8e17 0x285a385c76f0e16) (w 0x11041c8476f82e6 0x224e08f84d6911b 0x18fa39bc65b0e6d 0xbc07e48ff867a))) (q (q (w 0x1c8a017c12d0256 0x19bc34084211382 0xc6c26286c3005e 0x1c1c27384e5063a) (w 0x1c9432d871d0e26 0x187c394402f893a 0x22643d940fd8e1e 0xb9c1a9412b940e)) (q (w 0x17740618292825b 0xe2c224431b8542 0x27542968421870e 0x239c443489995c6) (w 0x124c1de839091cf 0x14b44e484cd09d6 0x124c1de8a669393 0x202c25186dc940f)))) (q (q (q (w 0x1b84251880e9503 0xfe1e2803e95bf 0x2fbe1c28a351115 0x2fc616f82d9170d) (w 0x1c8a5fdc2470b79 0x53c5484bfd86ae 0x153426486189523 0x2ffe1c48551071e)) (q (w 0x30063c083490f61 0x15141b7839515e1 0x1a840ba871a872b 0x96c3b6454590c6) (w 0x10643bf486384c2 0x13bc43d4af18f1a 0x30164d585329807 0x1dfa603c11105d9))) (q (q (w 0x17fc1c84c09810e 0x302e257894e8bff 0xfd403683410c81 0xe141c584c8981b) (w 0x15061be8540981f 0x1732351c37d0d45 0x11cc46e45cd842e 0x1d6029807491bb)) (q (w 0x2cea2d3c54f0b4d 0xb3456640918122 0x2c962a28b24959b 0x2d92512c65f1449) (w 0x196c4e04b3b8876 0x1d5600887549383 0x1d6a137c61f04dd 0x144c585475b8cb6))))) (q (q (q (q (w 0x2d960778bb69617 0xc225b0c38916c1 0x144c56e4309868e 0x2d3e3308b4e95bb) (w 0x21724e6c6251399 0x22fc514485d8012 0x2cb61c78b2c976f 0x102a573c37b15cd)) (q (w 0x265c0f8440b8cc6 0x30461a4885483e3 0x2f5a4afc38f12bd 0x5b43744bd7835a) (w 0xe561cc83948dd3 0x2a7a609c6610cb1 0x197c3184a9f8a2a 0x305e1a58224982b))) (q (q (w 0x296260cc34906c5 0x144c5824347868e 0x2bd62888af494b3 0x2152582c8bf1685) (w 0x1bc6064b438696 0x274647489d0981b 0x26e04d80030139 0x27607a800501ed)) (q (w 0x2aea07ac1b30ea9 0xd5c56e40f78a16 0x1d562868b4e8a17 0x1022286c50d1611) (w 0x198c60844098016 0x2c2632e8b469577 0x2bda1a3c65f068d 0x198c5a14b478c06)))) (q (q (q (w 0x2d3e1f98c0c9687 0x169257bc60515ed 0x5543824c0d8422 0x1e7c5c44c119022) (w 0x27fe01089fe9713 0x49260dc1c916a9 0x305260ec003000a 0xd344924c1f8632)) (q (w 0x14b40a684ed0f52 0x5fc3c986ed0e1e 0x30861dc83bb0312 0x308e32b864b14a9) (w 0x30963f983991051 0x2ac2096c2cf0259 0x4b44614c278832 0x1c6c0c486a0825b))) (q (q (w 0x30a620c841d1187 0xdaa615c02101e5 0x25dc5274c2d8432 0x14b24aec00f12ba) (w 0xe1c1c584670892 0x1acc20e87e6949f 0x1eec4e087c0985f 0x30ce27c863e9863)) (q (w 0x1da61ac9770c7d 0xaf417e4c3787ea 0x30ee05c82fe9873 0x16b461ec2cf14b5) (w 0x249e49382fe987f 0x2f4a620c59d0c81 0x13b43204bd3860e 0x311620e89c09887))))))) (q (q (q (q (q (q (w 0x87a623c0db0285 0x8ca039c5a300e6 0x312602a8c399872 0x1c00680110341) (w 0x9f407a4c4b8a96 0x313e008819a989b 0x314635e841d0fe1 0x1e2a2edc5390bb5)) (q (w 0xd5c3754bfd97fa 0x19a43504c538dca 0x5f461f8bcf0c96 0x2b0c42d8181179a) (w 0x19a43534c5586a6 0x6045e68c5506ae 0x166418e8c5302fa 0xd4c561864b0412))) (q (q (w 0x82642d8c3f179e 0x115c18f82950521 0x224c33c82ff0186 0x13843c08671023e) (w 0x128c25384a509ba 0x195c32588590a3e 0xc1c561814d025a 0x1b2421187850ef6)) (q (w 0x30fc5e7835b0d4e 0x2f340bc817d0412 0x2b0c42d8c530302 0x5345c7420986a6) (w 0x8241ab86a10846 0x314c0c08bcd02fa 0x30fc5e783531586 0x11ac5c8420990b6)))) (q (q (q (w 0xa7c05a80cf0716 0x13641bc8075027a 0x47c18082ff03f2 0x5f40bc820909ba) (w 0x2b0c52d885b18a6 0x252a03ac30706a6 0x194418084d903da 0xe64244420986a6)) (q (w 0x1c842d980dd0e2e 0x195422b85b10e32 0x61c3618a5b0cae 0x2b0c225870d10b6) (w 0xd4c03a84e3179a 0x1954328826d17ce 0x2ee214ac44b0c52 0x7e418ec85b0e3e))) (q (q (w 0x2f2c52d829505fa 0x2ff410481230242 0xd4c18384dd0c56 0x18ac32889a8852b) (w 0xf8c45983dc863f 0xa8414f852d08ee 0x137411a8b85005e 0xfa410f402f8e3e)) (q (w 0xbc5c8831d07ce 0x134c1e7831f05fa 0x30fc52d86a1052a 0x2f2c45f885b0312) (w 0x2ff410481230242 0x18ac2718bcd1586 0x1d41a9830709ba 0xfa410f8bb8805f))))) (q (q (q (q (w 0x1e0214ac3dd07ce 0xa542698457188e 0x2e743bf829100fa 0x2b0c0a686570b66) (w 0xd5c3c381210246 0x16c43c4429585fa 0x1e3c2ea8539053f 0x9b414a8b850506)) (q (w 0x2ff432a865105fa 0x6243538121117e 0x1e1c56181870d92 0xf5c296429586ae) (w 0x7e45dc431d87aa 0xbc1ab8787052a 0x82409181211796 0x4a426e830714b6))) (q (q (w 0x2ff442d862b0c52 0x1d42718bcd06a6 0x1d62d98a5a805f 0x8263bf83570e2d) (w 0xda45f881f900e5 0xa56239860080e7 0x1944325893b17f9 0x216c0178c3f179e)) (q (w 0xd5c353431f8bd2 0xd4c5618c29083a 0x11ae42d8c3f179e 0x1b243c0807d188d) (w 0x11de32b83570d4e 0xbc328864b0c59 0x17562c88bfc8b33 0x1c6439089131549)))) (q (q (q (w 0x112c24446298caa 0x1a8c39085e10732 0x1c3438c80dd0b62 0x42c14884770d86) (w 0x27c42f482fd158e 0xb645c5859903f2 0x61c0a686570caa 0xb7c61f8bcf0baa)) (q (w 0x2b0c0c48a5b060e 0x27c223bc85b06a6 0xe041e181f91392 0xb642a685811716) (w 0x12c418f86190b62 0x30fc1a9820908ee 0xc7e42d8a5b05be 0xd4c5c581f90bb1))) (q (q (w 0x16cc18f447794b6 0xd5c3c4431f94b6 0x2e6417f45998e42 0x5343aa462b8242) (w 0x30fc5e783531586 0xc7c5e6802f10b6 0xbc2d98208805f 0x17545e7402f94b6)) (q (w 0x2f3218fc85b187e 0x2b0c20c846b0312 0x216c61f8bcf06a6 0x14e41ab878e88d7) (w 0x1d6a2eacbfd1226 0x30fc5e78bfd005e 0xc943b8466990b6 0xc0233cc85b06a6)))))) (q (q (q (q (w 0x216c1a98ac306ce 0x2f3c32585b88ee3 0x11ac18f885b187e 0x121a2dcc0750412) (w 0x29d438c80dd072a 0x195c32a85b90ae2 0x1d41048c3f179e 0x139427384dd0e1a)) (q (w 0x138c5e681870d86 0x216c33c8c530cd2 0x1c821cac3531586 0x14b424e83950b62) (w 0x13742718bcd14b6 0xe5633c8c530cd2 0x75a039c36700e5 0x16c4039838512a2))) (q (q (w 0x296c31386510c96 0x48c38f831f005e 0x6241ca852b0ee2 0x314c33484e3179a) (w 0x30fc1a98ac30cf2 0x115c532407390b6 0x1a9c03e8ba8872b 0xe6414f45b986ae)) (q (w 0x11ac52d87810b72 0x216c1a98ac30312 0x1cc1ab80750412 0x43c086866c853f) (w 0x50c06989d2821b 0xe5c1ce8681021a 0x1cbc0a686570726 0x624353807d0f0a)))) (q (q (w 0x1d410483531586 0x16c42cc84e509ce 0x216c33c8c53053e 0x296c03983570ef6) (w 0x1f4235865707fe 0xd4c56181890d4e 0xd5c42d80750412 0x30fc5e7875b00e6)) (q (w 0x1ce5fe802f10b6 0x2f34086c4e30ea9 0x82433c8c5300e6 0xd4c561814d00ea) (w 0x1ce42d8c3f179e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1835103),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(12,515043509127709532471063355532),(23,100063947251773),(25,62870636635062723996123271),(31,941344690761965702),(33,64987068462619518303322247),(51,8265082710607321956496),(57,100066967658559),(72,932325396946477102),(77,113261375783055),(78,117659959230615),(100,64383048328715367900954771),(122,1026919683100868776),(123,436896998114123801),(126,138550948356126),(127,12885680192),(131,8523422700980447428758),(134,4612194978516896579613),(149,138553499058305),(150,516155),(160,9298023808193931870364),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14315123789751604543522),(210,873793445264703622),(217,107214464712872),(220,9298023808193931911324),(223,873796744135131270),(224,10847144912192706764806),(226,788223404620783751),(231,70126220951342823417364654),(232,126456052433063),(233,1035923583082487945),(234,55012618834602977764950150),(235,9003092098339969892552),(237,95663820357678),(241,4501487493026295537711),(244,16376332457),(245,70427603630808318149271692),(248,1026935627563204762),(256,102266259734699),(257,95669055742090),(258,102266259726474),(260,113261912113215),(294,1139543210903052318),(307,864788446912544912),(309,8966135548799832473746),(311,562982392705753130),(312,139102986395829),(313,8486470663288824971398),(316,139102986404021),(317,11289920813158069854226),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,1089973376486105234),(330,5111773883888338342963127003054280),(331,8486470661086043594886),(332,1139544858761240749),(388,576496490391183392),(395,1012672734756945604285477224482),(397,134704335896755),(398,68917073743773313380475074),(399,100063947628607),(419,563014830916116539),(423,68917073725758364242411677),(424,4612167936026263920666),(425,12483739711),(447,14499591248083033849922),(458,133605160050823),(463,133605831139506),(471,1035941177416278150),(472,1035945575462789254),(474,851282596369686674),(486,133605831139509),(489,1486246156249423882),(491,1026944424662892738),(494,113263389532298),(507,8966135551548611543186),(509,508960089509019718),(513,9335079437474217869466),(515,14094540954),(516,8929066404873044705419),(517,4612194960923368357905),(518,532372252231862468736674037895),(527,972895730904776839),(528,1080981022584717456),(531,914332989407846546),(532,1008908577555210283),(534,139104060137653),(559,1089988771796639890),(561,133605831123154),(571,8929070908473007734847),(581,4722659249284238778385),(583,968391031765778567),(598,118211795427475),(603,8412692696941886718105),(607,1026940025743884441),(642,9335079443521531822237),(643,139104060383445),(645,391843406298734606),(646,508960090113040416),(647,52230493618198),(652,8929237559253554290893),(653,61056436064227560790884384),(657,914297801746956330),(669,436879402505281550),(670,1139532216121606172),(671,16242229475),(672,1982691),(673,125903880405126),(674,123154966519841),(676,133605428011155),(683,69823878766432928203858114),(685,4353895526037841174575),(697,1621353597059530792),(704,1080992019110232232),(705,70126220951342823417389230),(714,4219246330294658328979492876402824),(716,126456051843135),(721,138554573168844),(722,131957301805228),(723,138554371711148),(736,8117535783463901823170),(742,15906513073),(746,1089971172294811711),(748,8929070911221921120426),(749,36876591447820373215297586),(759,9334975834338937225364),(767,76473598022154291630325941),(768,623994928667391452267931140296),(775,15053079155181659799606),(788,73148498552786471627513886),(789,111063292403859),(793,1040449725315375251),(819,14351864145614343323654),(820,100063947489343),(821,3187043),(822,15089733908562725388294),(823,15089887040847405711394),(824,14942313105852063088706),(825,120960171851915),(826,3350823),(827,3186995),(829,80273610948675),(830,80273610948638),(831,1035908187906162790),(832,15052993570294320398402),(833,599232499111764944048062873734),(834,38689795484595757036986400),(836,1089951383434608754),(837,1080944184179867760),(839,282281160218219458583758716934),(842,8744783628215627874498),(843,702641815480746012),(844,80273610948714),(845,1884387),(849,1859759),(850,846779546028163211),(854,391843406298734618),(866,684627416971264024),(883,508960089509019662),(884,4612122919274195460125),(900,76473450448213247966978242),(901,139104395558942),(917,9298249009618260467913),(918,106994436554917855330123818),(920,819735405792378934),(921,837749804301860922),(923,563012083009781840),(924,391845605254864921),(925,3579024168757156331537),(926,927821796849270862),(928,963869287847886934),(929,76473487377709849090875538),(930,128107534688406),(931,102266595106962),(933,1013430876934627531),(934,8412728726838752960706),(936,824256598411174023),(938,508960090381475872),(939,1135006073687965820),(941,563012083009683516),(944,38689795484596856615723040),(945,123615100291544634567647238),(947,8412728729037172129949),(948,4722884453457950392379),(949,102816485294234),(950,819754099772031030),(951,4538335941879778517017),(954,133605831155925),(999,133605831188693),(1026,1859783),(1051,133605160050886),(1052,8264925050529462878257),(1053,864786795631353905),(1054,1026942225639678146),(1055,2287612463763440263185),(1056,4722659250933439135761),(1057,783720353071489158),(1058,4722875425365826994193),(1059,436897547735801887),(1060,4722875446807444856849),(1061,3468280637427441385486),(1062,8855473062466563088465),(1063,1026940026280878283),(1064,8412670175645416308881),(1065,1094493471136932041),(1066,4722875425365827117088),(1067,8855139778499468304443),(1068,4169401061505165893649),(1069,12886392895),(1070,8412683683694915035271),(1071,3947882487389555646478),(1072,6862972480582209224718),(1073,8892199938323725557814),(1074,8965991420966902775942),(1075,4169256928722152669222),(1076,118211527385238),(1077,9002983989405837172888),(1078,28412044404924499361996814),(1079,783705505234690097),(1080,102266796662930),(1081,139104596893867),(1082,4722929468561355661344),(1083,995401079087431744),(1084,76472675527300427052957836),(1085,8412728728487013384346),(1086,139104530088114),(1087,4722659249833994616863),(1088,869297543963680892),(1089,1085491219751624864),(1090,134156593594569),(1091,963850593868234838),(1092,4722659249834732945440),(1093,1085491219751575712),(1094,72846193301957052991029393),(1095,123158188269598),(1096,1008911879848861720),(1097,120960373448861),(1098,1026944424931295426),(1099,1008911882130563130),(1100,5111766455643344563960134810321040),(1101,86322065752122),(1102,1134987379708313724),(1103,864771402066083904),(1104,1008886590141939808),(1105,8412728729037776216258),(1106,76472970819351584162988192),(1107,76472970819346635487969433),(1108,9335079445721964413122),(1109,1139531664957218976),(1110,139102114128026),(1111,1139536612692541596),(1112,105558351282222),(1113,8412728724089973891266),(1114,7969961829225159319755),(1115,138552827412575),(1116,14362984543),(1117,107214867234971),(1118,567029130878025358091177140250),(1119,1802435),(1120,16980418780),(1121,869283245211238416),(1122,963875885588340800),(1123,117659958960158),(1124,869298093920985248),(1125,1139516820342284448),(1126,1040432131183337622),(1127,9335079443522337177794),(1128,842273746773524627),(1129,1135013220513423484),(1130,869298644481941628),(1131,9298028306845622304814),(1132,102816283967635),(1133,16980418748),(1134,134706416558269),(1135,133606032556210),(1136,16309330098),(1137,1139516821147631770),(1138,118761685434515),(1139,6752183951195412414550),(1140,14430003350),(1141,1089988770453708864),(1142,139104530219186),(1143,76473561128677689083314364),(1144,139104530268376),(1145,1085473625686253728),(1146,1135039057694302232),(1147,139104060514492),(1148,117659421892654),(1149,15369683039),(1150,102266258841646),(1151,1139544860908757149),(1152,113261375381550),(1153,120960373612683),(1154,14362894431),(1155,1134992872366907451),(1156,4722929497701970853950),(1157,8929061886975671803965),(1158,12886327359),(1159,36876185380734129878220847),(1160,8744666513181148037259),(1161,133047819984926),(1162,599232499111764944048062873743),(1163,116560246309013),(1164,1139540463734980825),(1165,16309330130),(1166,216198623187427342),(1167,4169401061505165950993),(1168,133055269232743),(1169,1035930179346415643),(1170,562985691710226461),(1171,6936818042713322913963),(1172,8264988119618695200826),(1173,9334894772295564476554),(1174,10335445067),(1175,36876480528639309231087642),(1176,6494024117452704669832),(1177,73147908202978552159813771),(1178,120958292803731),(1179,564565645425489045818807885974),(1180,1139544860908757171),(1182,6604483882421530288226),(1183,7969930299079226892424),(1184,4722875449006535073809),(1185,9039931536143424225474),(1186,12550840474),(1187,963869288183464022),(1188,8965959893570152513674),(1189,914297801814138922),(1190,1089992620221554834),(1191,8412728729038313029826),(1193,9298167940976341516444),(1194,806209208646557718),(1195,851250702679785504),(1196,4353895506245625176086),(1197,8486511180284925698087),(1198,9335147001364232749195),(1199,139102516641946),(1200,9039454100151123853362),(1201,626468993438284957968499490866),(1202,6604483851631446155306),(1203,702614870398582801),(1204,4722659250934244442141),(1205,4353949549441422123046),(1206,1139531665762648237),(1207,76472970819352133918802080),(1208,4722659250934311673873),(1209,8412706203342050951263),(1210,4169243409676597600270),(1211,1139536064882999490),(1212,9335079437474352136386),(1213,3800308532600855977998),(1214,531454995955179545),(1215,4353949549441422123030),(1216,4280162597888548659282),(1217,14765605011),(1218,1049465171377447046),(1219,8264789916147932979215),(1220,120960373448851),(1221,139104060407989),(1222,752166013118111794),(1223,1103514963975757970),(1224,139102986403949),(1225,806209208646557734),(1226,6973445756352802979872),(1227,1597594),(1228,4353823448651587272729),(1229,8412728726288862822560),(1230,1085491220020134095),(1231,842270998531358858),(1232,65591900464948588764602508),(1233,1139544860908855483),(1234,1080959577744744497),(1235,1080943079768596527),(1237,8412728726839155589314),(1238,7084252354570109820987),(1239,68917073721256414755258518),(1240,126455515504774),(1241,7084387452663326171179),(1242,936862535705477262),(1243,968389382498336903),(1244,972895730905194646),(1245,1013428127551529110),(1246,1035947225669755014),(1247,133605092835482),(1248,563012083009585200),(1249,1139544311555645623),(1250,118211594215559),(1251,115462546604170),(1253,8412710712439907877058),(1254,486447590205251631),(1255,936862535503896711),(1256,564568668109027016408521334934),(1258,9298249011818089087188),(1259,7084401006900636123292),(1260,8486326530506415587462),(1261,972895731106586831),(1262,106115020226720),(1263,1035943925054292115),(1264,16616688732438838669006218255830958086),(1265,8302007728900605739158),(1266,8892357587952331268290),(1267,1135040162575352020),(1268,1094477526070509718),(1269,123709555318944),(1270,4169243409676329164814),(1271,1094477526070542490),(1272,869297544030929050),(1273,62262557681484516899020814),(1274,123709823721632),(1275,139103322054816),(1276,139104060407869),(1277,927826195768303754),(1278,116011027513491),(1279,118211594018951),(1280,139104530301148),(1281,8855450584058294812829),(1282,134154915750057),(1283,70428415467721786926940354),(1284,531454995955179542),(1285,133605160050838),(1286,133605831123122),(1287,133605831123098),(1288,4612217505312133333051),(1289,123709488210123),(1290,67624327675936),(1291,4538335941879778246681),(1292,139104597319868),(1293,851278746333962378),(1294,3210012709596625584153),(1295,1094498968359362743),(1296,1013430876196315281),(1297,4612235522459623473214),(1298,562985691509030944),(1299,123709488251030),(1300,990907380568522946),(1301,4353868498943659786262),(1302,4501537040869876047934),(1303,36876591452328371157786706),(1304,563012083009732682),(1305,13355909257),(1306,8412728726838417309849),(1307,134702725243050),(1308,2914864804417272758289),(1309,28412044422938897871511574),(1310,3468253615829677219862),(1311,5756068777307792465944),(1312,76473561164710336272146626),(1313,1013430876330262673),(1314,1099011914909311159),(1315,3579091732100301447185),(1316,28412671625748202878320657),(1317,28412671639259001760432145),(1318,3579060197554175295513),(1319,72543851184605551442641040),(1320,819708462857895969),(1321,6973445789342178902124),(1322,38690238350587407785787421),(1323,819738705199775883),(1324,3210012709596625575950),(1325,12215238719),(1326,436884902144081945),(1327,76472970819346635488239769),(1328,1099010816136118481),(1329,553978492321259549),(1330,118761685926023),(1331,69521204589670402503540930),(1332,9039481125597648617564),(1333,4722875449007676186672),(1334,9335079445721091948704),(1335,819708462119526429),(1336,1049409089505689680),(1337,73753330469601033963888840),(1338,123709823836368),(1339,1139544861244399803),(1340,15906521293),(1341,869289846577012881),(1342,810743601982406702),(1343,130307229155533),(1344,1008889886528970839),(1345,819708462119526425),(1346,133605830877365),(1347,1094478076094660755),(1348,134156593717464),(1349,127557846081747),(1350,139102986313901),(1351,9335147001365374099650),(1352,28412044404923949471973401),(1353,35667554911710855496917071),(1354,9335147005764158685378),(1355,133604757135541),(1356,4722659250934311526425),(1357,7637771781922016583734),(1358,69521536631063729275470018),(1359,508950193568473105),(1360,8006463442074871758880),(1361,115462278439051),(1362,4353900032388126924879),(1363,76473561164708137047490754),(1364,1040450275608510671),(1365,3579091739248066830365),(1366,1040449725516931207),(1367,3579091739248066830368),(1368,4722803380417381130272),(1369,3578947591070816616470),(1370,1139544862318100653),(1371,4722915973707069898807),(1372,73450582312183234219262006),(1373,508942495712141344),(1374,531472588476923935),(1375,133605830910133),(1376,120960373629133),(1377,102816552321087),(1378,28412966760142583349092377),(1379,103366643761299),(1380,1094507216106168533),(1381,38690238422652148917952541),(1382,106114416058422),(1383,123708816728209),(1384,95669055742095),(1385,38690238206454624839532573),(1386,113259361722383),(1387,3210012709046735552537),(1388,3210026236888182112281),(1389,1139540462862344379),(1390,3210012722241076453390),(1391,8929233021562488823895),(1392,4722929497700561305630),(1393,9298249011818089128152),(1394,133605764030669),(1395,9335147008512937844936),(1396,139103322177744),(1397,113261375111214),(1398,118761685827607),(1399,14564311135),(1400,8855364996965891448886),(1401,8892393620597372362913),(1402,26297051306314062910111761),(1403,4722884455656973852734),(1404,4722875446807444717585),(1405,824247252965064848),(1406,4353949574183454040134),(1407,864790096045736000),(1408,28412671625756449282711574),(1409,1085473625619144864),(1410,8929215041255417430220),(1411,1085486271748006097),(1412,4612122919273658318877),(1413,396364601467789343),(1414,100616119746704),(1415,1139544862251253964),(1416,76473413554722350896316610),(1417,14765604891),(1418,14764564507),(1419,9335115476167109968066),(1420,698105774689484831),(1421,118761684885527),(1422,1139544311555596466),(1423,133605830836371),(1424,62871706699349633019265160),(1425,4722803367771789295647),(1426,123158188392481),(1427,123708817096858),(1428,1139516821147566234),(1429,103366643826845),(1430,1139542662556877013),(1431,1040450275608019079),(1432,1089975025887764626),(1433,8929066404872709161106),(1434,1089992070465749194),(1435,72846193360509895997669536),(1436,8929188018558074314926),(1437,1085495067303846033),(1438,14765211723),(1439,1094498418939207840),(1440,990905181410640010),(1441,62126769430560),(1442,7933036814230610911367),(1443,4722884455657577889854),(1444,9298249011818089087177),(1445,1026942224498704541),(1446,76171255886792789954470087),(1447,76472122120488911333630093),(1448,972895730502123655),(1449,1139544862318362829),(1450,8929061901822569136274),(1451,72846193360509896266252482),(1452,127008023060630),(1453,1026940026482163906),(1454,1040450275608289415),(1455,927843788289327131),(1456,1135040163179331785),(1457,8892393620597372199057),(1458,968374537145409671),(1459,1080966175620202523),(1460,1103514961828012178),(1461,70125667107617814627582044),(1462,139104597278893),(1463,1094478076094898330),(1464,8854941606371297329178),(1465,8412625134700467560602),(1466,1089992070465708237),(1467,134154915815625),(1468,1135039056150757441),(1469,8412683686993852907670),(1470,1139516821147631786),(1471,134156727894231),(1472,927847080649941007),(1473,8929034874177625145458),(1474,564559297937638673671957897362),(1475,98967590600734),(1476,837768498281513018),(1477,819754099772031039),(1478,842258351731556382),(1480,990907380434223279),(1481,58035339234529919429312576),(1482,824256600088977543),(1483,1253439),(1485,8486466149785069477952),(1486,12550840490),(1487,76473487157030168680571050),(1488,1139544858761191562),(1489,1139527816330961034),(1490,96218677321870),(1491,1080977166776803345),(1493,1099011912761753775),(1494,1094498968695095446),(1495,8301958174457740894356),(1496,73450730012249808406995078),(1497,6715407572583371096198),(1498,927839939864977546),(1499,120960373604556),(1500,125357278986375),(1501,8929070911221920907410),(1502,1974499),(1503,963870387493060671),(1504,139104530301116),(1505,7600878270131204579382),(1506,1139544862250991788),(1507,1139542659738017964),(1508,1139513522210095274),(1510,123157516910655),(1511,131953610063935),(1512,1022384192871030826),(1513,851249056835272767),(1514,68727060930590),(1515,1139542660073611445),(1516,6494042137350181625991),(1517,7969961829223346929810),(1518,788210208870621214),(1519,8412728724089973784721),(1520,1085466478122491934),(1521,9335115476166841483452),(1522,120959836332171),(1524,8265100726655300206736),(1525,932325396946477086),(1526,123709890822174),(1527,72846193360499449428967577),(1528,12953419806),(1529,65289410570967669760229521),(1530,139100771664029),(1531,9335061429120404750480),(1532,626471110460421802381464264746),(1533,4722875449006535221265),(1534,12214681663),(1535,125909115519128),(1536,963875885588070463),(1537,8412728714191080497306),(1538,68917073721255315042222240),(1539,36874525164759746403885085),(1540,7600878243190485016591),(1541,8412728729038313152706),(1542,131957301805227),(1543,1008925627905581208),(1544,9298167905236373741599),(1545,4501537040870077612094),(1546,4612235521359776063548),(1547,292760367212609550),(1548,576496490122706976),(1549,73146875099735434166681735),(1550,102265051635847),(1551,4612235521359776063517),(1552,68009493840759113550798906),(1553,4612122915973982584861),(1554,9298194954321929101383),(1555,4722875442959758254112),(1557,963853893275631759),(1558,869291496716894349),(1559,8265069165717538734161),(1560,9298023766405845352496),(1561,139104597016733),(1562,9335151504963860447420),(1563,1067447680156934282),(1564,56826413428426639160983694),(1565,846779546229465235),(1566,12953436223),(1567,16174817343),(1568,1139543211641372845),(1569,139104060448956),(1570,4612194984014454849553),(1572,465521978805671028006778527883),(1573,124806650757288),(1574,8412557571359201657000),(1575,564559297457987292910505246854),(1576,8929151952371149840465),(1577,100066027626524)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577926,get4 s2577926 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577926 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12740f4829b1715 0x108c31785e90a42 0x5f408f86a705fe 0x19a42718c53064a) (w 0x53432b86510c96 0x216c61f8bcf1586 0x1cc0fc831f005e 0x19b2017ca5b06a6)) (q (w 0x252c26c407581ae 0xc7c328866909ba 0x43e0398bfd03da 0x82214fc5d50b11) (w 0x296c0a685b315ea 0x43c08581890d4e 0x2f340c386c901b6 0xd4c561885b005e))) (q (q (w 0xe7c14f402f8e1a 0x2ff40f6831f0ca2 0x16c434d859905f2 0x1cc087802f0f02) (w 0x1362017ca5b06a6 0x2fc442d410f823e 0xd5c104ca5b03f2 0xbe0398353005e)) (q (w 0xc12039c3190eb5 0xcb4180429f8246 0x1d6c391431f989a 0xc7e18f8304872f) (w 0xbf21cecbd50e49 0x45c17d446b850e 0x13961648b8685f7 0x1a8411a864b15f1)))) (q (q (q (w 0x2f8448644e78496 0xb3c4864599987e 0x92c57c86a08b73 0x139c38b45d5846a) (w 0x1d1431444e78b66 0x19f2314c56d057e 0xc1401080b900aa 0x291431486698586)) (q (w 0x160427382330d46 0x7e42d985b10e2e 0x4b4387856d0b72 0x1c3a273c1a70e4a) (w 0x1ca22dcc12d0cd2 0x107412386299382 0x22418086a1065e 0x4b438781f900aa))) (q (q (w 0x23442486a08cd3 0x16e414286690cfa 0x8cc16787230e22 0x16cc38b81f90c96) (w 0x192c2ea812d0e1e 0x17562d987170e4a 0x19444e089630e51 0x1c8c29c87250caa)) (q (w 0x1c5c136841d0cf3 0x16c42d982fd0e42 0x16643928217046a 0x1c9c12586a1035a) (w 0x7e4124885b08d6 0x1666096870f0426 0x8c42dc826d0cf1 0x16f42c785b7045e))))) (q (q (q (q (w 0x270439489c30e4e 0x2434351885b0e46 0x192c20e8711048e 0x1392118c12d0e1e) (w 0xeec4e544e585a6 0x19e624b849b11d2 0x1c3c272c1f909c9 0x1dc6167890d025a)) (q (w 0x8ca424ca5308d5 0x192c42445b98b72 0x1644096870f0ca2 0x21262d687250e46) (w 0xbf249dc59117a5 0x1c9c489893b127a 0x1c3c32a86511092 0x1c8c2d68725025a))) (q (q (w 0x212648685b10e42 0x23435082471889 0x16641198c490cfa 0xbf41808ac7057a) (w 0x1c94388812d0e1e 0x16cc38b87230b5a 0xf7c1eb4913921a 0x2461186810e36)) (q (w 0x15c433e849d0cde 0x175433486190ade 0xa1415e823309ce 0x1c7438387130e3e) (w 0x1c84486812d0e1e 0x1b0c0b282070e4a 0x2e32103c711172e 0xc142dc81c90246)))) (q (q (q (w 0xcb410986e5040e 0x1c9c2f585ed1226 0x2e1c42485e9148a 0x1c8c38b8771173a) (w 0x16b435185b10b66 0xb3c486812d0e1e 0xa8c1978b86840f 0x23411886a087bf)) (q (w 0x1c9461c8c490cfa 0xc0439085ad0b32 0x16cc0fc85b10e2e 0x243438f8285189a) (w 0x81c39483df059e 0xbf2118c12d0e1e 0x1ca41ef823109ca 0x1c3c167890d040e))) (q (q (w 0x824103c2d3025a 0x1782104c12d0e1e 0x1a8c118c63f099a 0xbf456382910be2) (w 0x296c1048b9d0602 0x1ca442d8ac306ce 0x4b43878207005e 0x82605c8304840f)) (q (w 0x2e1a1efc2410d41 0x139619183210596 0x2b82273c3990e2d 0x81c2d487210c16) (w 0x197400084e50e1a 0x139619387290e36 0x139439284e3072d 0xc9437283070e36)))))) (q (q (q (q (q (w 0x312a1cbc3270e52 0x312a272c2df05b2 0xbfa2b7c2c905a6 0x17c4df45718656) (w 0x13bc360459980b6 0x17562f489808b73 0x1b6400680110d89 0x5222f5c6d9000e)) (q (w 0x1a6223fc65508fe 0x205c008800d000e 0x19a60fc8ac68bdb 0x19be00880070339) (w 0x4400680070e79 0x6f43bf47078fd2 0x4b4177471d8fd6 0x212647e81da8ee3))) (q (q (w 0x273247ec12d10bd 0x213c59a49138a72 0x24f631282ee9277 0x2eda497c623125d) (w 0x16ac5db494b88ca 0x1864292863a92a3 0x15442fd89e492c7 0x2a9a4b1c5cf12c6)) (q (w 0x153430989818af6 0xce41b281b312c6 0x14ca4d4c2df05b2 0x173a4e4c3690b92) (w 0x19044e4836b0a52 0x26a447b863d0c2a 0x17ec31a8b568a53 0x153c2cd83d70c32)))) (q (q (q (w 0xb7c294859d0366 0xd9c29a48f785b2 0x15ec2e588ef1152 0x6cc1eb88f70c26) (w 0x14a42a7859d0b36 0x29f2294c2df05b2 0xb642ce85358b5a 0x2df45c445cb85be)) (q (w 0x172c2d4867f1226 0x17b44768689033a 0x3407a8011000e 0x163c2ce8c4b0366) (w 0x172e16f82d90a9e 0xd5430581bd12d5 0x2e0c5be8b8911df 0x67c0ce867f11da))) (q (q (w 0x6cc62582cf0eda 0x2e0a47bc2d905be 0x25ae43888ed11de 0x312c167876d05ce) (w 0x18f24d4c2d905be 0x26a43cf89c9864e 0x23dc0038551102a 0x23de2e582df05b2)) (q (w 0x20544e4896b1711 0x172c47b800d0aa2 0xb7c62582cf0eda 0x2dfc40e48f785b2) (w 0x312c167876d11de 0x18641c784c9102a 0xb8429483890a9a 0x442a889c91712))))) (q (q (q (q (w 0xb6416f85cb11ee 0xb7c16c85350b52 0x16b423b81da8a6b 0x416f82cf05b2) (w 0x14d419c8bc10a52 0x293444348f78b96 0x265c4508bdb0216 0x241bd80130da2)) (q (w 0x110410f897703fa 0x30fc0c6824d0146 0x6bc29482e1059e 0x184c2e786151606) (w 0x96c2e583390c7a 0x1fc2126c4f90a6a 0x18843d1496b80fe 0x182c41349a98c46))) (q (q (w 0x38406c86d49397 0x25dc007820493a7 0x2fdc0518441043e 0x18f430985cf06d6) (w 0x96c0d7852905c2 0x8842e585350672 0xada051c24d11ee 0x1e2a126c2770c0e)) (q (w 0x1902294c77703ea 0x172c29a83390146 0x4400388a08147 0x59c34e4535801a) (w 0x36c3c045cb82d6 0x1aca47bc9d30d92 0x892529c15702b6 0x3400a4a7d825a)))) (q (q (q (w 0x14d64038534954f 0x3400880070cfd 0x445c14ae1902a 0x2be60de891c95eb) (w 0x29f25c1c07b10bd 0x432c4a7d80f6 0x29f60fa8a7c971b 0x115c203867909ad)) (q (w 0xef41e38836971f 0xee41e088369733 0x100628a84009753 0x2a42508c12d1421) (w 0x4b41764bcb8222 0xd7611f835c979b 0xd7a5e7c2831639 0x5641af4bd382a6))) (q (q (w 0x15540ec857297ab 0xb6c16480f083b3 0x4aa2b9c00b0006 0x21c3f34be18bfa) (w 0x2fde03d884a97cf 0x81a5fec34d040d 0x30cc37b4c2386b2 0x18344004c299006)) (q (w 0x153430c4c478c0e 0x20ec3de4c498aa2 0x794134483b934e 0x314e12a836a934f) (w 0x80a62ac0bb092d 0x9641b54c578d46 0x316e1cc83fe98b3 0x317609688f70289))))))) (q (q (q (q (q (q (w 0x19c262fc07b0e31 0xc5418b4c6189be 0x20044908908862b 0x138426f8680862f) (w 0x24262708c6089bf 0x1782630ca250f35 0x138c37b4c638186 0x319618383250eb6)) (q (w 0x16361778b150b19 0xd7a333c1150ccd 0xc3432f8b15825a 0x31a65ea86d498cf) (w 0x44437b4c6b825a 0x31be096865898db 0x10cc2994c718c3e 0x31d62d988b898e7))) (q (q (w 0x14cc29784fd17bd 0x31e65678a3518ef 0x1bda63dc15d0815 0x54c3fa86b118f2) (w 0x1fe40a6816102ba 0x31f60ac86d50f92 0x1d0263fc10b1799 0xb743a04c81866e)) (q (w 0x32161b583371907 0x1bdc277818110f5 0x1f243fc810b0222 0x1fec3058c70990f) (w 0x1ffa644c7810b62 0x322432d8c8b8b5a 0x5e416b8c849913 0x31d4644879a990b)))) (q (q (q (w 0x13bc0c089729913 0x277416f8c80991b 0x1d02647c18106d6 0x321416b824f0492) (w 0x14661c58518990b 0x1b52640c3331901 0x5540ad86f7190a 0x3246189875a990b)) (q (w 0x2f325c6c65b1719 0x2f7c2994c938626 0x10962128a34992b 0x325e19e833f0e81) (w 0x18fa4cac12d1329 0x326e4018c998be2 0x1ff264eca350a5d 0x1a8c4764c9f8c4a))) (q (q (w 0x328e64488031943 0xd8a619c5f11865 0x22cc2964ca58cc6 0x32a62cd83d6994f) (w 0x20043118c4718dd 0x22e40bd88a69957 0x229e3e487f90002 0x322a655ccab0f01)) (q (w 0x229c6558cad8cc6 0x1e6c64488030f62 0x1d02655cca3114f 0x1c62657c2e30b3a) (w 0x9dc311812d180e 0x1ec418587811002 0x1bdc1858c069963 0x1c643d8812d1956))))) (q (q (q (q (w 0x328c40082770c46 0x325a603c79b0f02 0x229c2f8863f05c6 0x275a453cc891006) (w 0x280431f89d78436 0x229c37b8cb10be2 0x1e6c6448c071006 0x9dc6518800914f)) (q (w 0x301e3c0879b04da 0x4b46358647056d 0x31ae3c0871911ee 0x328e4008c4712fd) (w 0x1ec463583071935 0x1e6c6448c07114e 0x4b445388f71946 0x229e38c87810f36))) (q (q (w 0x1ec2603c4ed0001 0x31ae3d88cad162a 0x1ec4635830b0a79 0x3224401879b114e) (w 0x14f63d8871918fa 0x14ba453c5f11755 0x4fa5d5cb370976 0x4b4497447188e2)) (q (w 0x14c425e8bde925f 0x275c5004c6b8a5e 0x18d430c49d7914e 0x4440968a909937) (w 0x2f2e5e586d49947 0x9243a0833504f1 0xb7c3a04279849e 0x31ba655c3350672)))) (q (q (q (w 0x28c3ff8c470cc2 0x32ac64c88010c46 0x14f43c080010fea 0x32ae3cd8c891006) (w 0x229c14686a318c5 0x1f2449788010be2 0xcd418387810f36 0x44429e8c891006)) (q (w 0x1c646558c8f0dee 0x1e6c644880304f2 0x31d462e48a78a7a 0x229c1b582e1029a) (w 0x323c37b87190222 0x322440182791956 0x1d0213cc53d0f36 0x28ec37b48a78672))) (q (q (w 0x321417088f709f2 0x14f43cd812d0fea 0x200c13c8c070e32 0xb845e54a3b9912) (w 0x301c51d85030dee 0x1e043cd812d0e32 0x9e429e8c891006 0x14f611f8a2484f3)) (q (w 0x88c51dc2af05d5 0x31762d487fe9797 0x321629e8c638ff6 0x32125e5c12d1795) (w 0x31f43c083470c16 0x1d9440187190f62 0x2892642c2790f36 0x16ac3ff4c8998fa)))))) (q (q (q (q (q (w 0x22e4644823f191f 0x1d943cd8719190a 0x32163d8880304f2 0x2822644c61f1795) (w 0x4b41754cab91ee 0x1e6a658c277195b 0x31c6401865d18e2 0x187c0968a3b0451)) (q (w 0x27841754a3b9006 0x1f1c64782370476 0x187c096873f0fee 0x20c0438c890fca) (w 0x9e43b28a3b0102 0x1e04638879b1006 0xbc40898666846f 0x44e15781b70346))) (q (q (w 0xabe114812d0376 0x4b439f87f70f8e 0xc443c0861f0eca 0x278415942eb861e) (w 0x323c170823b11ee 0x1cfc3fb87c70446 0x44a111c781025a 0x4b439f87f70f8e)) (q (w 0x1f9411180830c3e 0xbac0408083010e 0x31c411b8311061e 0x200c13c87650f02) (w 0x1ff2040cc850f36 0x1e6c040808383ea 0x1fd400082790eca 0x44e62386588103)))) (q (q (q (w 0x318a040c0810e31 0x196c111c229037a 0xf5a11bc7810cb2 0x1ac411dcc73159e) (w 0x8dc043807b0fca 0xbbc18986f70302 0x187c09687c90ff2 0xaba11bc719190e)) (q (w 0x4b43b88311061e 0x16bc3f242af8c3e 0x182c3fd82af010e 0x1cfc3fb87c7046e) (w 0x8de38c8c870f02 0x25cc157c4eb07ad 0x88a159c18918e6 0x1ac403d82250482))) (q (q (w 0x1fe411b88b90566 0x1c643c0812d0f92 0x6ec0db89e08447 0x88a0f7c1ef03e6) (w 0x20440187650106 0x2063cd8279190a 0x14ca0f9c3d71115 0x1404459822387ae)) (q (w 0x14041eb423789fa 0x2702159c5310a66 0x199463742eb8826 0x464f860b061f) (w 0x1e6c3c087b10fea 0x2f2c11f8c5c8623 0x1e0463787fd03ea 0x1fd433283138ff6))))) (q (q (q (q (w 0x1e6c13c87650002 0x1ec43cd8311193e 0x4b461981128623 0xc1c3fa86650002) (w 0x2002333c30b0dee 0x199c3118c290be2 0x1ec418883070616 0x20431387810f36)) (q (w 0x199e19a88a68623 0x1e6a453cc6f0f35 0xce42724a3b993e 0x2f042c789cc9797) (w 0x23b44e6c5371796 0x4b44b24bcb8ffa 0x1d943cd87fd03ea 0x2041888bcb04f2))) (q (q (w 0x44c3cd82790eca 0x43c0879b025a 0x20405187ff0cc2 0x1e6c64f87f50622) (w 0x2596061828c8227 0x169447685e1035a 0x28c60987fe9797 0x4040879b025a)) (q (w 0x2f2a609c3110fea 0x32643fe83f1139a 0x1d943cd85f11782 0x28c089830704f2) (w 0x304c62383110102 0x44e3cd8c9f0f02 0x1ffc358817f166d 0x1f243fc823f047a)))) (q (q (q (w 0x273647b87188623 0x20e096808305e1 0x2c4c0f483e707ad 0x30a42818c971402) (w 0x1f243fc81110dee 0xc4a178c5f10c4e 0x61463988b90ab2 0x17c426286190ada)) (q (w 0x4b44b886b118d2 0x140c37b45598e32 0x25c6183830b1932 0x1f1c2ac81ef05dd) (w 0x1e04096873f0fee 0x14dc4b8871905e2 0xc4a0f7c26d11da 0x1e040f786530c16))) (q (q (w 0x32bc4c041ef92e2 0x1fe426282db0c32 0x512177c5f10f92 0xbbc36a88f702b2) (w 0x7bc32486630ffe 0xbb438c82f1025a 0x1ec409682f112e2 0x5ec43d41ef8e32)) (q (w 0x42c08886f70a06 0x21ea177c7c90ff2 0x9dc65542f18a06 0xbbc04143138f02) (w 0x1e0413b87190626 0x1e6c0f78801188e 0x20413c87650f02 0x22a429740838226)))))))) (q (q (q (q (q (q (q (w 0x9e6276852e83df 0x17c416f86671431 0x20604181130102 0x44e0c4843314d9) (w 0x1c6417088f712fd 0x15aa177c781025a 0xc1c49743138a82 0x200462382ee8ab3)) (q (w 0x1e043cd80830102 0x2c8a040c79b193e 0x199458a40838cca 0x5843cd8803061a) (w 0xb4c3a042ef8fea 0xbbc38c46678592 0x223621d888c85df 0x1d92342c6850ffd))) (q (q (w 0x4b43b4492f8a7a 0x26064908c6e92ff 0x1c62177c2ef0f61 0x22243cd4b1382c2) (w 0xa9c151863c962b 0x38e07188869647 0x2f123b4c7691001 0x2f2e0d685fd053a)) (q (w 0x1da258ec27f1639 0x1bdc6198769825a 0x8fc3fd88890616 0x16a43424c138ffe) (w 0x217c04387188d0b 0x2041698c9690bf 0x1ff4312830e9853 0x1fd43d880010f36)))) (q (q (q (w 0x30ce26e8754861f 0x30a4187892113ae 0x16cc3f287fb0f92 0x1ffc3fa82ef0b62) (w 0x19943b4430f8b5a 0x32623b4c7fb0f36 0x1f9418787691866 0x16b42d885b30ffe)) (q (w 0x1ec417780010fea 0xc1c0968bf8861f 0x19943fd869b1302 0xc3c3b281f50c4a) (w 0x1fd417787fd0f36 0xc1c34287b10002 0x1e6c18787650cca 0x199a342c7b10fea))) (q (q (w 0x304c4c085f1156a 0x1e6c31280810ff6 0x21543ff47698ffa 0x1d9434287690b52) (w 0x43cd812d061e 0xbbc3d887f50cca 0xbbe3d887f51626 0x14b2187cc610f61)) (q (w 0xc3c4014685946a 0x1ac41888b82861f 0x21ec26b817f08a6 0x42c08886f709de) (w 0x4b43e487f9127a 0xa2458f431183ea 0x21564c7863a8ed3 0x2024c0c59d0ccd))))) (q (q (q (q (w 0xf5c65346678cce 0x329a55ac5190bf6 0x16ac45c4b13965a 0x22e42d9892e963f) (w 0x2e0e1eb852e925f 0x197c0968311062d 0x1fec3fe8719061a 0xbbc2d685a90eca)) (q (w 0xc463cd87b11006 0xabe29882af0a65 0x2f7c1eb84e90a5d 0x9ea157c2af0872) (w 0x68c17680b30cee 0x1bdc1848111147a 0x4b439f87f702fe 0x187c17780810556))) (q (q (w 0x1ec43cd830d0cbe 0x200c3cd83470c06 0x16c43fd8243048a 0x1f24157823f0eca) (w 0xc3c12386b10ff2 0xbbc18887ff0f62 0x31d43b240b38e32 0x24bc3ff4243847e)) (q (w 0x1e6c40180b3163e 0x10fc45440b38f62 0x198c4ca8c12848b 0x614635427b8ffe) (w 0x14e42918b3485db 0x18940fa88010bf6 0x1fec3fe8a010c76 0x16b42d489810eca)))) (q (q (q (w 0xc2627680810f36 0x199a187c6631629 0x19042fd8b050b42 0xc3c18389711432) (w 0x13b43d8879b0b66 0xbbc05983090ffe 0x16bc42f87e4861f 0xc3c3b287fd04f6)) (q (w 0x1ec43cd812d0612 0x14b213dc0b305de 0x258c31d85c70c22 0x3262184c7c91302) (w 0x1894453892113ae 0x16c40bf87fb0ffa 0x8fc3588765055e 0xc243ff8663048e))) (q (q (w 0x1fe4276827b046a 0x1ec4040879b0f92 0x305a13dc0b305de 0x2ad450c407f80fe) (w 0x22241838971055f 0x22e427687c90ff2 0x2cc17787b10f36 0x1ffa059c27b0c92)) (q (w 0x9ec0598b1f0486 0x279415940b38f62 0x31f438c424389fa 0x2ce059827b8f62) (w 0xb2c6408c590e81 0xb1604080b3058a 0x3132177c07b0a15 0x47c18f430983f2)))))) (q (q (q (q (q (w 0xc141068344861f 0x8f443f431185fe 0x187430d882c862f 0xd1e18c86f4863f) (w 0x156a291c7551055 0x16a441446678732 0x17a460a46779066 0x1fde3068abc8e7f)) (q (w 0x1e4285485f84da 0x1abc20c86ba914f 0xd5c3c8492f974e 0x202a017c02f040e) (w 0x18743c849638c3a 0x260632d880c92e3 0x265630686090f11 0x1b0a4ebcc090e19))) (q (q (w 0x2ad623c88f701ba 0x19be0d9800d0cdd 0xbbe3bc82ef0d55 0x2af612e826301e9) (w 0x1fc258ac91b1039 0xbf258fc7ed0c42 0x207457a4927924e 0x29ae11f8a6a95eb)) (q (w 0x205a03fc23d00fd 0x19943d84ba78c42 0xcfc6204bf98fea 0x24662cd89189813) (w 0xd8a609c1ed182d 0x30a60b08665069a 0x4ea620c1fd0601 0x31342b84c6180d6)))) (q (q (q (w 0x48439e4c63801a 0x445534c698246 0x138c3814aa7800e 0x31c6183821e98d7) (w 0x4da630c33f18c1 0x29a63ac4f3019a 0x18843934c7d80c6 0xfce1f980a69903)) (q (w 0x32160b681750d3d 0x321e34d81cd0341 0x3226419861d1055 0xbfa333c60d0ccd) (w 0x4c33f4c8f8506 0x16443f74c97801e 0x182c3c04c9f8fda 0x2e22655c9950ff6))) (q (q (w 0x209a657c33f067a 0x248649087fb0c0a 0x1902659c34b06c1 0x443454cb589f2) (w 0x31f265bc00d000e 0x7840e94cb98076 0xd0c10c813683a7 0x178c061887083c3)) (q (w 0x14e433343438bc2 0x32ee0aa86ee8ccf 0x19ba65ec11b113d 0x181c3444cbf8416) (w 0x1db4003800d0022 0x1c9c303870c9983 0x181c30187889987 0x33144e5878e998b))))) (q (q (q (q (w 0x331e0aa86ec9397 0x33265c486250bd9 0x26a43d386251059 0x200431087fc9997) (w 0x333e310882e999b 0x334641780a31055 0x334e19c83351895 0x335639186250e1d)) (q (w 0x335e0aa815f0d3d 0x33660d683351789 0x1c9266dc0f5124d 0xaa42f143df87be) (w 0x337630f87a28553 0x1ea266fc1111471 0x20ca670c6250c3a 0x1e62671c6610cba))) (q (q (w 0x304439449f393e6 0x1ddc312878a9823 0x1e940fa882a99cb 0x1c8c30e872899cf) (w 0x335c4b386a099d3 0x1e64043870e92cf 0x1ca44e0872499af 0x33b6301882299d7)) (q (w 0x33be3f782410d5d 0x33c65c4861f0ead 0x1e6a679c1510df1 0xc8c62c4c6d98da) (w 0x33de356871a99eb 0x33e60b0815b0d99 0x33ee0b081730d85 0x33f6364860b0db5)))) (q (q (q (w 0x56c34e82590bd5 0x5543604cff82be 0x59c3724d0182b6 0x32da680cd010d86) (w 0x21c52c4cb79036 0x320664087229a07 0x2a9a682c66f16f9 0x5c434f46b58d6a)) (q (w 0x1fca2e5c5cb0d82 0x200a553c6f509c6 0x1b0a683c6e30946 0x1a720b8c15f02e2) (w 0x5c60b886a102b6 0x342640186091051 0x1fca685c4a30db5 0x11d40674d0d993e))) (q (q (w 0x3372687c1350276 0x308c32c4cdd99c2 0x344e07a88ec9a23 0x27a268ac5af1241) (w 0x333c41a4d178042 0x3374417431f863e 0x21c5af4ccf99c2 0xb125afc149028a)) (q (w 0x1a409e42c582fa 0x33860be8a7a99bb 0x10451983c90931 0x346e2b3869a9a33) (w 0x1af25afcc2316bd 0x20ba68ec7f10836 0x1a0a68fc7a903ea 0x12644ef8b550056))))))) (q (q (q (q (q (q (w 0xf9c26c4d21892e 0x349630188249a47 0x180c3f84d279062 0xea424c4d298fd6) (w 0x34ae30188288753 0x34b607a800713b1 0x340d98007189d 0xa6614c8bc4989f)) (q (w 0x1b72697c2210b69 0x1d5a698c6cb0c4a 0x254c26d4d338c36 0x181438c495389b2) (w 0x208c30487fc9a6b 0x2a0654087fc9a6f 0x34e641286090ffd 0x34ee37e86090ded))) (q (q (w 0x29405583c50081 0x23ce19b88f28083 0x30da4b5c96b0d79 0x16b452d4c37843a) (w 0x20ee110883a9a7b 0x32ba55ac2ab1569 0xb140594caf8662 0x24f6096893c858b)) (q (w 0x30ea288c51118b5 0xd5c5484c3b8176 0x2fbe1c08bee9523 0x11fa62dc34917a9) (w 0xd2c420447f8ca6 0x33fe67f8cf89083 0x1caa487c625121d 0x1194527472b8712)))) (q (q (q (w 0x31e60bb8c78949f 0xc5a4bdc35512f5 0x5745fb431782ba 0x2dce4cb8b7297ef) (w 0x2552c6091549 0x65c4f04c8d991a 0x278628a8b00832f 0x16321aac3550575)) (q (w 0xe245f7458d8c4a 0x936096824c9603 0x1caa487c12d121d 0x198c535472b8782) (w 0x2fbe1ac8d0294d7 0x2782041c34d0105 0x4b42c6434d86b2 0x34fe02c89328b1b))) (q (q (w 0x2d025f4c38717d1 0x271c22f84670716 0x2d06108866e88bf 0x23f2682c0f51a09) (w 0x82c1014d418482 0x351626686789a87 0x20426a3c5911015 0x139c390496392c6)) (q (w 0x1b8c30e86dc89cf 0x352e30e87fc9a93 0x17826a6c2411889 0x11c42974d4f86f6) (w 0x55c34f447189fa 0x28fe51f86c289fb 0x3546394814f0e09 0x354e392814f0e01))))) (q (q (q (q (w 0x28f249dc93b0a61 0x28d42994d55829e 0x28fc0a784fc9aaf 0x14bc25e8b3689fb) (w 0x356645d8996966f 0x1e8a6adc41d0a21 0x626aec7a90eb6 0x22aa4d0c5331342)) (q (w 0x13b429848ab89da 0x358627688c09abf 0x1c026b1c285033d 0x359636f8725158a) (w 0x1b8c3f9807d14b1 0x359e40187290d7e 0x259c3598cf30e35 0x1bf4562872092cf))) (q (q (w 0x2b163fd87a10db6 0x33ce3ff8d650f49 0x1b7a464c3371191 0x53c37c4d539aa6) (w 0x209412086b69acb 0x35ae08f89f09ad3 0x134a576c39315d9 0x10746754d6d88ae)) (q (w 0x1c8c1ef86a10e2e 0x35be120883e99d7 0x35c6370814f0e05 0x278a6b9c08711f9) (w 0x10e44748bdf1356 0x35d6069834c93c7 0x1a82430c8610e45 0x13f451f86e502c6)))) (q (q (q (w 0x13f631187a482c7 0x28fe3ce86251015 0x28f63908a3d0df9 0x190262cc33918b1) (w 0xcec298836b0b9a 0x7e43374d778a06 0x239607688e49af3 0x35ee67c8cfb0e21)) (q (w 0x2b40548063031d 0x35fe4d889e89afb 0x360614280ed13b1 0x360e16180c316a9) (w 0x23426c2c11d16e5 0xcbc63149b19362 0x7fc14f4d878602 0xa14090892a853f))) (q (q (w 0x361c0fe8c629b13 0x1bbc08b8cbc98c7 0xe4265ec71102aa 0xc126c3c3a1115a) (w 0xa140ce4c139826 0x20726c5c30105fe 0x3ac0714ba7974e 0x3636090868a81c7)) (q (w 0x18943dd4d8f8246 0x32ee65d87109b23 0x1e4a6c9c6250d71 0x3b44684d919b22) (w 0x1eec31087be91a3 0x5b40b086e49b2b 0x58433e4cbb9976 0x366627c84d69b2f)))))) (q (q (q (q (q (w 0x1c826cdc869075d 0x365a6cec7b902c2 0x32f665d8cbd022e 0x2a26cbcd97113d) (w 0x277c2f34d9f8072 0x2c4994da18512 0x1a946c54da380be 0x362c6d183008d4b)) (q (w 0xa8449c4d8b932e 0x2e6e5cd87ae9273 0x368e36e86210dc1 0x369641386211045) (w 0x369e3e084e30ddd 0x1ee43c989130f7d 0xa8c1a04da98f76 0x2fc06085e69b57))) (q (q (w 0x5d40b9869c9b5b 0x36c61df83b09b5f 0x32f665d811b1979 0x3214377816b0d55) (w 0x1c7c0b087b682d7 0x36ce1e78400990b 0x2d726dac0ed171d 0x22da6dbc0010962)) (q (w 0x22e26dccc99144a 0x1ca26dbcdb70b5e 0x8f40a68a25055e 0x13bc4b9817f0d42) (w 0x23ec64680ff0002 0x323407f823d1b72 0x25cc0bf86a1029a 0x400488fb09de)))) (q (q (q (w 0xabc0978972855f 0x1c3c60e88f909de 0xabe000800911f6 0x273a4b9c42b0a59) (w 0xb0c50684d11166 0x434d80090bce 0x192456949cf9b6e 0x15444e74ad38cae)) (q (w 0x273e6db869b0bc6 0xabc64685130165 0x242d988fb183a 0x22cc20842af9172) (w 0x283426880210052 0x241438a1f139e 0x22e4000869b11f6 0x2b4a4e7cdb7055e))) (q (q (w 0x301c5894ad3847e 0x2c4e45c88fb0002 0x30763728ad30e49 0x144c37b8ad30ffd) (w 0x266c0004c1d983a 0x307416780fe9337 0x2c4c45b899b029a 0x16ac4e7851907ae)) (q (w 0x23ec45c85b311f2 0x400482af023e 0x29fc5f142af9b6e 0x45ab83910c02) (w 0x32360028b54939f 0x273c64682f50585 0x113401583a71892 0x125c1ca8499099a))))) (q (q (q (q (w 0x2415780ef0962 0x1ff2157cdb70002 0x1362646c7230a26 0x1bda18ec001063a) (w 0x144c636879b06a2 0x1c3c64887248f37 0x13bc45b879b0dca 0x22cc18e84dd09da)) (q (w 0x23ec0008009141e 0x1d2c26c431d9172 0xb3c07f8c1d09de 0x2c4c4cd88b7029a) (w 0xc743a5c51907ae 0x2434d85ab191a 0x16cc47c88fb055e 0x22e42d780011172))) (q (q (w 0x1c9420586a0863b 0x3074289817f0e1e 0x23e416780ff0166 0xf5c4cd814d116e) (w 0x2c4e00088fb1172 0x16ac47c89490e95 0x23ec45c85af0b66 0x40048003063a)) (q (w 0x284c593431d855e 0x312422683a70722 0x3bc25884970932 0xabc0008009063a) (w 0xc760c08d76855f 0x1d2e38f85150fd1 0x252639085150fd5 0x2c9e39285150fdd)))) (q (q (q (w 0x3ca636c6170ad5 0xabc6d08c9185aa 0x14b26bbc69b0b66 0x1544598411137a) (w 0x448184d908a6 0x36de1ed88fb120a 0x1c943878acb0dc9 0x13b427788b70f36)) (q (w 0x27640cf8db709ba 0x192447c8d7f1b42 0x16cc48282af0002 0x22e46bb869b191a) (w 0x115c15f85e68f37 0x67c27589029597 0x456588e9135e 0x179c3b4891b055e))) (q (q (w 0x145439e4acb88ae 0xafc1394d778cfa 0x115c15785e71596 0x1ca428a87f29597) (w 0x1e6c34d8aca9b43 0x36de2f98a728f37 0xa26144845b0bcd 0x80a6dcc3411789)) (q (w 0x36ee6c583050646 0x146447d890507ad 0x19f26dec0011172 0x1c826dfc8870a26) (w 0x1c926e0c7fb0a26 0x3fa6e1c7ff0a26 0x5345898c1d1b76 0x22e428c88fb1336))))))))) (q (q (q (q (q (q (q (q (w 0x1e6c6de8905037e 0x135c27688b709de 0xabc6df80b9017a 0x22e42d988f90002) (w 0x135c2768b12983b 0x27644ef89b1017e 0x22e428c8905055e 0x22e42d980010f36)) (q (w 0x26c61578dbf183a 0x240c4efc98f161d 0x445c8519180e 0x48c4994c078016) (w 0x16cc34149338016 0x24146038b12983b 0x16cc49980010a32 0x22e44d8879b07b6))) (q (q (w 0x2cb44598a749363 0x26c41578d770962 0x427688c1117e 0x9cc1ea89ae9627) (w 0x2c4c07684591306 0x26c415784ed1182 0x123465349838002 0x445f84d3089a)) (q (w 0x22d645a84d2935f 0x22fc53a88b3089a 0x242589c0010962 0x62c20880ff15a6) (w 0x3ac26582cf029a 0x26ec21584931336 0x180434b83bd0702 0x2c4c27484ef15c6)))) (q (q (q (w 0x150c6bb889d0962 0x1e6c15780010d16 0x2392048c9831362 0x26c400080910962) (w 0x13640918c1c8123 0x2c15783db135e 0x150e00084ed1182 0x3408e833f19b9)) (q (w 0xb24169818b019e 0x2f7c4c1c00b059e 0x2bbc5968a750a5e 0x13b4460800f01d6) (w 0x26c404885430002 0x366c24c4ad38f36 0x150c5698aef14ea 0x1e6c157800109da))) (q (q (w 0x22f22a1c0911362 0x20843cf86fb0b66 0x136408589af102e 0x1364091811d183a) (w 0x2c4d8879b055e 0x22f604883db0a86 0xe84208808b15f5 0x312445983911336)) (q (w 0x2441ed800f0962 0x22f427784e909d6 0x266e4d880eb0002 0xe444d7c4b11891) (w 0x13ac274899b1376 0x3c4d88001117a 0xf6426948bd8122 0x424689ab1337))))) (q (q (q (q (w 0x14543f84ad3801e 0x1c8c28a87ec95f7 0x2bee57d8726980f 0x180460ec44d14cd) (w 0x1d2c000852d0e56 0x337625880008c03 0x24400789b10c02 0x180645e879b0a86)) (q (w 0x366e32786490c59 0x3403281fb00c1 0xb3c0c585730112 0x133426580eb0b6a) (w 0x281c3a2857f0a66 0x26ac2778ae30e56 0x24400784eb0722 0x18043a5800109d2))) (q (q (w 0x22f44d885430f36 0x150e32485ba8123 0x15ce1bd83770925 0x15fe1c583e71669) (w 0x1122300c1f5182d 0xc1c659479b8e56 0x26c62d58090917b 0x3b414b4dbb9172)) (q (w 0xf6409184d8852f 0x2b4c4d586831b7b 0x3c3a580010a5a 0x16b415782971aee) (w 0x26c40488bbd1596 0x2d841c84ad39b76 0x13b427584e91356 0x2445de8acb15a6)))) (q (q (q (w 0x35dc007874b0002 0xabc4d88dbb052e 0x27944d58c1c9597 0x1d2c14b8d77001e) (w 0x10f46dd89b1055e 0x40488acb086e 0x22e44d8c5af0123 0x33bc47e87989597)) (q (w 0x301c5938ceb0a2a 0x11644c44ad395aa 0x33ae6de8d77183b 0x33be00780131aed) (w 0x36ee3cc85150e1d 0x2b8a4cdc99b176d 0xe441d28577106e 0x15cc27684eb09d2))) (q (q (w 0x42588c4914ea 0x242565cacb0122 0x14543504dbf8b52 0x11345db4dc58d5e) (w 0x2f7c4a08dc49b8f 0x301c4cd8591089a 0x23942d88d771202 0x24400086490a56)) (q (w 0x1d2c45c8acb0826 0x36fc59382af19de 0x33ac56949419b42 0x240425489ab17be) (w 0x24400085b10a5e 0x1d2c45c8dbf1596 0x2464a082af19de 0x11345ef82d51305)))))) (q (q (q (q (q (w 0x14ac4728d771336 0xabc6778acb0e96 0x24645c80910002 0x244254c4b10a5d) (w 0x1caa048c8b90002 0x13ac27483911752 0x1d2c677809109da 0x2b2c15780011172)) (q (w 0xf7c28986b08123 0x2aa2157cdc30482 0x26c4048452b889a 0x1c3428a877e8123) (w 0x2467745158122 0x25060c480fe9203 0x22e44c1ca750001 0x2b065608a289363))) (q (q (w 0x2b2e6e28ad51a81 0x2bac2d885db1291 0x194c32b82771596 0x301c28a8afb0c9e) (w 0x27945938bdf0896 0x445c8ac1089a 0x176e3a589b11202 0x16445778a711131)) (q (w 0x301c20986490c4e 0x11345ef89e5164e 0x26c43a588b91582 0x2cba329c0011202) (w 0x33ac26c8adb081a 0x14bc45c83e314fe 0xf0c0e7440d8002 0x16c42068391074a)))) (q (q (q (w 0x24043a58bdf1172 0xb8c003440d8002 0x2b6c198832f0316 0xe1453f8ceb139e) (w 0x26c4258852f17be 0x445c874b1202 0x175430c489984e2 0x252444c83910786)) (q (w 0x194c6d084b1081a 0x301c57d85db1b76 0x2b04226844b0a82 0x24044d8874b1172) (w 0x144c3c0440d8002 0xf5a289c0910e1a 0x260c28c88fb117e 0x42968001081a))) (q (q (w 0x33746248b128a33 0x230458845d5881a 0x194e1ed89328bb7 0x134a44cc5af0819) (w 0x260e2068519080a 0x260c22a898f03ad 0x22cc218842b1132 0x103445f85190e9a)) (q (w 0x103600085d511f6 0x273228cc07b170d 0x22d456045d5956a 0x422b84b114ea) (w 0x6f42874899917e 0x24428985d511f2 0x13142d785b31b82 0x103444c88b90a5a))))) (q (q (q (q (w 0x16bc0eb45138002 0x10ac459874d0be6 0x22e447d85130862 0x103445f80011132) (w 0x2eec1268dba881b 0x366c2f4810110d6 0x164422c84cd01a6 0x2c9c2bb8a070e8a)) (q (w 0x2442998b6113aa 0x368428a8afb09ba 0x26ac2748391180e 0x13b427589010e96) (w 0xd8a289c40d0002 0x6140c380ff10de 0x16cc208802101e2 0x26ec24984590996))) (q (q (w 0x15cc62483910742 0x13ac04886570c92 0x14cc0a683f909d2 0x4206851319ba) (w 0x144e0808bda81ff 0x2441cf886f8176 0xe4459f89ab0cf2 0x115c48d84e909d6)) (q (w 0x2baa048c001081a 0x24428781bd0d46 0x145433c80d30cae 0x26ac41b83a51292) (w 0x13a427589010722 0x115c48d8001081a 0x214c1c8409181fe 0x143e22b891b1356)))) (q (q (q (w 0x143c28ac4b10ae5 0x13a427580ff0122 0x1caa048c001081a 0x13ac480839109da) (w 0x1d2c000840d09d2 0x312445140ff8122 0x3fc00085250ae6 0xe4207fc091081a)) (q (w 0x115c5d485731236 0x13ac048852501fe 0x246000840d09d2 0x2daa07fc5d50571) (w 0x22dc26e864f0c92 0x23ec27583d709da 0x2440008905081a 0xabc11f89408a1f))) (q (q (w 0x370c45183d70a66 0x13ac48288fb0b56 0x16cc47c8001081a 0x1042157c0911172) (w 0xabc2a146498996 0x370c2c8850f0ada 0x13b445b8c8d0b56 0x24445c8001081a)) (q (w 0x24614a81d68003 0x206a14ac59114d1 0x114c5db42af9686 0x133c208440d8716) (w 0x20dc2b98556899f 0x6c40d582e48a1f 0x155e32484928a87 0x3262324c4b30a5d))))))) (q (q (q (q (q (q (w 0x29ca327c5f110d6 0x312423384731552 0xee424944738962 0x1d2e1f183dc8caf) (w 0x21ae40d87db0721 0x9aa44cc8950819 0x22d61be837b0026 0x33a45bc3ed1401)) (q (w 0x432c40b7816e 0x9401084988cb3 0x5740a9869e9173 0x23ee205871091f3) (w 0x24063bc860b0f71 0x5c436b8a530e35 0x202c0b087ba82e3 0x21d60968874920b))) (q (q (w 0x1c424a0c9050e45 0x252637786cd029e 0x28424c1c1590d81 0x455049b18002) (w 0x1476000851c939b 0x1aca4e7c1590f59 0x27566d786d702de 0x14d2508c00118dd)) (q (w 0x45114a5393ba 0x29a621f85329447 0x1dfa538c24112f5 0x1e2a550c7eb0c16) (w 0x1d1a55ac8230c16 0x31240eb47478176 0x196c32f87bc83af 0x18642af85e09583)))) (q (q (q (w 0x2b2e0ad87548abf 0x1e32569c1810565 0x1a9a575c8250c16 0x33844694aef8c16) (w 0x260e0a9898291a7 0x196257dcd471019 0x6142994b138c16 0x86431e4b27887e)) (q (w 0x21761d3885c967f 0x1ecc37c81530e35 0x2ec2f34b6b9976 0x5125ddc49704d6) (w 0x39408441458002 0x34c0a24c07818e 0x1c5c20c872498df 0x2d460778b50991b))) (q (q (w 0x32ee33086650f79 0x29a266ec60b0f05 0x215c3de4a698312 0x20ec62286aa90af) (w 0x1b0c0b286e499d7 0x1fca4a4c9491306 0x20ec1124347868e 0x54c3e0498395aa)) (q (w 0xd2c3b04cef8e0a 0x20cc55d87908ec3 0x196c3164d418f82 0x6f43534d478b22) (w 0x7e407a4d778d6e 0x31545ed4d9b8506 0x291e0008a4698ab 0x366e1808d9b05fd))))) (q (q (q (q (w 0x51a6d0c10b1471 0x1ac10141478002 0x3bc4f44daf80c6 0x33744044dbb839a) (w 0x1f9c32e87f299bb 0x2bee57d88109b7f 0x51a28fc0010a3d 0x2de43e04dc18216)) (q (w 0x7fc0ce4ac19582 0x119c2368a6696f3 0x338c4c088109b87 0x2a460008a909303) (w 0x179a525c0011495 0x44364c5598aa 0x338e06c89e090db 0x371637281690d41))) (q (q (w 0x1b72528ca510f05 0x344a6e4c72319c6 0x16c2354d139896 0x23e46e24dcb96de) (w 0x2d94076819c91f3 0x40a44dc58586 0x120600084808293 0x50a290c0010a41)) (q (w 0x40a541438002 0x216600088588297 0x1222243c001090d 0x424244898002) (w 0x120e0008482890b 0xffa1fec00107f9 0x442543ff8002 0x2abe0008aae9097)))) (q (q (q (w 0x2ada48fc001123d 0x45844ab78002 0x25fe000897e9613 0x1ba20edc00103b5) (w 0x45a346e98002 0x2bde0008af6968f 0x2122555c0011555 0x465148498002)) (q (w 0x2fde0008bf69947 0x28b2524c0011491 0x46794a2d8002 0x2b160008ac499e7) (w 0x29526aac0011aa9 0x46884a558002 0x2d7e0008b5e9a23 0x28f228dc0010a35))) (q (q (w 0x28c41a40018002 0x28f6330865d1062 0x2bd26e6ca590e4d 0xa8c57a4dcf83ca) (w 0xe442fd81e90c7e 0x1f7c40e859b0b3a 0x29d45b088949ba3 0x1f7c40e88010962)) (q (w 0x23cc16c8af49ba7 0x374431d4dd585be 0x4440a34dd78bf6 0xb3c671878e9bb3) (w 0x35c26edc7730c96 0x1b846ed814d1baa 0x16b42d587f105c2 0x10f40f74dd58e4e)))))) (q (q (q (q (q (w 0x20d20f7ca6d0e12 0x37543df865f09da 0x98c4b58dcc8e13 0x200410986e115ea) (w 0x29d44c58641098a 0x192c2e485c50a5a 0x5342d687730b56 0x1efc32f883503de)) (q (w 0x1c2440e87df1baa 0x2d5c65485ce83df 0x12ec6eb45c993ca 0x24641eb496b870e) (w 0x7bc4b58b570b92 0x1efc32f88350e12 0x7be40e87df1baa 0xe442e4c37d1a9d))) (q (q (w 0x230450085f10b36 0x24665de85e08e13 0x1c324b5c6470909 0x1ec22eac8f70baa) (w 0x121247bc8030cbe 0x26643c34ca98baa 0x191c4f287f90db2 0x2bcc2a14d4f8c96)) (q (w 0x167c2e74dcd8a9e 0x23da2cfc3691772 0x36f40cf859f1952 0x353c2988dcd07ae) (w 0x1274323861710e2 0x167e258826d098a 0x353e3c8865f0ef1 0x3736366865f0dc5)))) (q (q (q (w 0x3756414865f0f71 0x2e6a6ebc6470901 0x23dc6eb8c250cbe 0x16a42d5859f059e) (w 0x112c5de85e30186 0x12c424e85c91232 0x1eda2cfc4c10e12 0x1eb248cc8210cbe)) (q (w 0x12025cdc7e30cbe 0x3742434dd78896 0x6f41aa44878c8e 0x377622584849bb7) (w 0x1ca26efc5d50291 0x378632587f31a06 0x2d5a2cfc6150b3d 0x167e2cf8c49117e))) (q (q (w 0x22162f888850e11 0x378e3f9865f0f5d 0x3796394865f0e21 0x36c6a782d51b99) (w 0x12ec2964de781c2 0x171c30c4de98b3e 0x167c25d85f31bd2 0x197c417459f83de)) (q (w 0x23dc6f38b5e9bd3 0x5342ee84971bcf 0xe7c6f34deb9bca 0x2ef42d681db1bd6) (w 0x37940a6864b0b56 0x1fdc24b88029bcf 0xbf46a7826d0bba 0x2d0410d8deb88d6))))) (q (q (q (q (w 0x37aa6f6c7571232 0x37b42e782130416 0x169c2e74deb8eae 0x1ec22d3c1a703ca) (w 0x17746a787f7092e 0x353e17e846b04da 0x353a6f6c2130416 0x37b42e78b410436)) (q (w 0x379c6f5865f15fe 0x379430c85f51232 0x379e1cc84889a9f 0x21c6a780d30291) (w 0x169c0a6864b1bca 0x16ac2d68de303b6 0x130421e857b1116 0x2e6c48c84ef112a))) (q (q (w 0x169e2cf81ef0c96 0xb8422b8bbd18a9 0x192c0a44c55859e 0x353c15b870c9a9f) (w 0x9b456a864b0c8e 0x12226a7c5d50bce 0x2040a4864709ce 0x353c22585dd05fa)) (q (w 0x17542e78ad51682 0x76c2d58bbd0b52 0x16b40a6836706d2 0x3124325888b14d2) (w 0xb3c170843d05be 0x31542bd86190bea 0x7bc2cf84ed0b4e 0x2ae43fb871486d3)))) (q (q (q (w 0x22ec0078009059e 0x15cc3e485e704da 0x13bc44a899706f6 0x169c1b48bbd1892) (w 0xda60f7859f09da 0x13044a786150b91 0x218c06e896a8fef 0x1b642e782cf0896)) (q (w 0x15342a7891b0ff2 0x131429287f70362 0x169c1b4849d0962 0x7be0f7859f09da) (w 0xb3c1cc84870f0d 0x20543fc86d90fd2 0x185c10d85ce86d3 0x6ca243c25b06d6))) (q (q (w 0xda44a7848705b2 0x12c426085270a4a 0xb7c2d485ab093a 0x2a4c64b436985c2) (w 0x15cc3e487c50fae 0x2d8444a856d0012 0x191c1b48c4915c6 0x174405185a90b56)) (q (w 0x2a2c5db436983de 0x2d5c296838b0b8e 0x121e45f85ab1892 0x10dc49d861715e5) (w 0x2cd458283e7071a 0xda424384bb0962 0xda60f785d10b56 0x134c292c3cf07f9)))))))) (q (q (q (q (q (q (q (w 0x1c8439c87a08b3f 0x5222e3c6db0dfa 0x218e0ed87f780f6 0x8924b5cc5f0d61) (w 0x196c3ab4a8b8c96 0xb7c16c8a93996e 0xc9c16c85d895e7 0x314403e851098ab)) (q (w 0x200441887f1104e 0x1d02288c7270d7a 0xb7c62a82d903f2 0x236c6bc4c519006) (w 0xc9c16f8c5505b2 0x29de2f88a7698bf 0x325e15585af1395 0x1b8464b8acb0fe1))) (q (q (w 0x6240c1880f1986 0x3644254d4f8556 0x37ae63c87029af3 0x5740a9880f0d7a) (w 0x20c43ef8b4302c2 0x272c2d887730b52 0x207417087bf0556 0xe4c1ff4ded8e4e)) (q (w 0x2bb657683fe9bdf 0x272a6f8c24710fd 0x212a6f9c2ab0b62 0x37cc3b98df5810e) (w 0x56406c8c970fe2 0x1a026f9cded0dc2 0x1482252c4a5094e 0x191c1b144a78c8e)))) (q (q (q (w 0x21d43d34df78caa 0xaac6f98cc29bf3 0x1f40ab81489be7 0xaac2d489ca9bf7) (w 0x37fe44a852e9bfb 0x1f7c40e84450312 0x37cc3df8dfd192e 0x56c32a81489c03)) (q (w 0x5f46358d4e9c07 0x353e2d881da98d7 0x203c7018e05810e 0x19543958e010872) (w 0x1b8406c8c970fe2 0x272c35e8cc31bda 0x7ac5a44e018556 0xb6466041eb8032))) (q (q (w 0x20740f58c2d1693 0x7ae15582df1bda 0x20740f582591691 0x1efc35e82ab05be) (w 0x624635880e83d7 0x20c441a8e0103d6 0x1af46f987bf1bfa 0x16c44f0877283d7)) (q (w 0x1fc44e58655029a 0x37b437080d9192e 0x203a5a4c2ab1986 0x2d2413c8e050a76) (w 0x1fc44e5865503d6 0x330c6f686e1192e 0x56c61341eb8556 0x7ac24e84b1101e))))) (q (q (q (q (w 0x325c3f88c470c8e 0x37f44188ded0dc2 0x19546fd82ab1986 0x330c06c8c970fe2) (w 0x7ae6f686e10556 0x10213cc755101d 0x14ba027c235009e 0x13b453a453b89de)) (q (w 0x309e2d489211693 0x30b621e8437162d 0xb2457a859d184e 0x1e3c16987df103a) (w 0x113454e4c2783d6 0x1f7c40e843113ca 0x24842588c2716c2 0x225453a4c478b52))) (q (q (w 0x309c6238dd298d7 0x309e2d488270c12 0x1a22623c2d50315 0x7ac3c7808b11ca) (w 0x1e3c58684b11172 0x11a44ed4b0d83d6 0x207421588b314e6 0x16bc2588c270fbe)) (q (w 0x2074454809093b7 0xe842ab4c978fbe 0x276c2588a75192e 0x155e6138b0d0b5e) (w 0x1af24edc4ef14e9 0x5fc3df8845908a 0x191c0a685570302 0x155e61388310caa)))) (q (q (q (w 0x10ae21584731165 0x12c42ab852f0a66 0x11ce61387df103a 0x34522abc7611a9d) (w 0x11fc1ff447388e6 0x325e16a86e0961b 0x1fc40f5878f17de 0x2004660c72708e6)) (q (w 0x54c6f586e09987 0x1f7c40e8cc302b2 0x5746604cc38e4e 0x1c9c4008cc30d7a) (w 0x330e27787029983 0x34560a681530a5e 0xe4c200804b0449 0x35c06a84990cda))) (q (q (w 0x21c32a884b01a6 0x1e3c3a987dd192e 0x20c411f84730fe2 0x7ac23c860f184e) (w 0x33042588d150aa6 0x12e32a8d4f0e4e 0x12c307c2cf0f7d 0x1e3a025c1eb0f1e)) (q (w 0x1f760f58753859e 0x1e3c16a8bd50dc1 0x1954323872703d6 0x325e18387dd0f7e) (w 0x13bc41a89250e05 0x325c32a86131432 0x1e3c16a86e102b2 0x1f743df872703d6)))))) (q (q (q (q (q (w 0x33042768ae29983 0x12c49084b1103a 0x1af40698a4a9983 0x2112525c43f10d2) (w 0x2a74539846917be 0x5646608a751496 0x1f743df82d50dc2 0x11cc3f8804b1242)) (q (w 0x191c3ef881d0e4e 0x20c40f5878f0caa 0x5bc420404b984e 0x1954576814888e7) (w 0xb3c11f87be8fbb 0xc22422c1eb0f1e 0x2d945aa823305a6 0xc2600280ef0392))) (q (q (w 0x8cc05482c11a31 0xb5457a81fb00ca 0x7ac3c783090592 0x1ac0c74a4b903a) (w 0xb543c74a738152 0x2a760258adf03d6 0x29220fc0ef083d 0x19541b14adf831e)) (q (w 0x191c16787bf02c2 0x203c39381eb0f1e 0x21c1ff4c278096 0x34562d681da9983) (w 0x248268cc0d31095 0x183c3c74dd38b62 0x104c28f460f83d6 0x3bc07686889bdb)))) (q (q (q (w 0x1f7c40e8b7a9be7 0x1e3c15f82bd1b06 0x29725bdcdd303d6 0x2d45bd85ef1216) (w 0x203c32a8293017e 0xb2457a860f0096 0x1e3c16a86e105a6 0x37cc6e940b583d6)) (q (w 0xa4e0f5878f0586 0x1af22c0c7450b01 0x16cc14b45ef848e 0x72c0e4819b1242) (w 0x1e3c3ef80b50526 0xc1c52e40b583d6 0x30e404686bc8397 0x20c41b18235048e))) (q (q (w 0xcbc33485ad0d12 0x195432380b503f2 0x5cc16982c915ea 0x7ac3c782d50dc2) (w 0x2d6307804b101e 0xfb416088690889 0x1945258233043e 0x8d412386bd0112)) (q (w 0x191c2d6883106c6 0xb5437081730caa 0x7ec307804b101e 0xb4c1648af5016a) (w 0x16c449081eb0f1e 0x1b8432a81cb0b66 0x203c0f5878f05aa 0x249205ac60f0096))))) (q (q (q (q (w 0x12c40781730caa 0x16cc68e41cb8c1e 0x92c525421f8142 0x203c209821f0d7a) (w 0x2bd42d889210096 0x7ac3c782d30592 0x33c109813c843f 0x124c160844d0466)) (q (w 0x1a40fd800b0932 0xe1c5a640cf823a 0x1841ed80cf075e 0x147c24e84dd023a) (w 0x5cc323881d0a42 0xc307804b101e 0x24840e5870300d2 0x2d441a81fb0b62))) (q (q (w 0xb2457a82d50dc2 0x87c0f5878f05a6 0x1c0c1838d0e80d3 0x1954323892506be) (w 0x12c40786e102e6 0x15402681930c1e 0xd6c00580690112 0x7ac3c782d50592)) (q (w 0x2d441a860f0096 0x33e123883080d3 0x1af20c9c28505f5 0x1a2404685ad019e) (w 0x1e9c18381f90326 0x249443a835f0e06 0x2bd432a864706c6 0x1b840b982d30592)))) (q (q (q (w 0x203c0f5878f05aa 0x2d441a860f0096 0x30e43d3406980d2 0x191c1b18875046a) (w 0xb5437081730caa 0x12c40781eb0f1e 0x1a405a88350c1e 0x7e46fc4069992e)) (q (w 0x191c05a883500d2 0x5cc16982c915ea 0x7ac3c782d50dc2 0x1a6307804b101e) (w 0x1c9a05ac20b1b9d 0x2c07940cf82c2 0x33c40741738006 0x183a0c9c60f0096))) (q (q (w 0x64c03487731686 0x72c2d588308397 0x1a43b980870fe2 0x34c32a81490e4e) (w 0x203a0c9c7270326 0x2a20e5c04b094e 0x12641d7801f004a 0xb2430b8af500d6)) (q (w 0x15f41af81290e06 0x1e3c32a86470af6 0x24840c9860f03d6 0x3482012c2350b52) (w 0x2cec10d8b5b0602 0x1f7c40e8b411a5a 0x1e3c164892100d2 0x173c169819303d6))))))) (q (q (q (q (q (w 0x1e3c2d480250253 0x1474085823503d6 0x72c68e84130c8e 0x1e3a012c04b101e) (w 0x4a62d481eb0252 0x21c32a8025028d 0x963f880690ee6 0x19b20e5cdf70c1d)) (q (w 0x8940588017008e 0x21c4f08147044e 0x16ac01281ca802f 0x29cc05640258e4e) (w 0x1542bd8128808f 0x11c45c809f075e 0xb2416a8af51466 0x64c1ad804b0932))) (q (q (w 0x8d40f5878f05a6 0x1a43b9823d0d7a 0x16ac54e88010c1e 0x16a46138025093a) (w 0x200424e87dc8163 0x1a43b98087153a 0x16ac3f884130e4e 0x309a012c0b1004a)) (q (w 0x1dcc0128831108a 0x1274290402580d2 0x183c067802480d3 0x1964012c04b101e) (w 0x2c633086588097 0x29ec16e82d715e9 0x57c0aa86bd0e06 0x33c3df814d0e4e)))) (q (q (q (w 0x42441e80ae819f 0x1b840ad87268253 0x29a43b340cf819e 0x207456783d70a5e) (w 0x33c407814d0fbe 0x1af40ab87268327 0x26820c9c6e10326 0x35c439341cb8432)) (q (w 0x225429841938326 0x64e170819283f7 0x33c40781691985 0x87e35e81930f7e) (w 0x37aa149c08b18f9 0x64c3df872702a6 0x203c40e821f0fbe 0x2074176421f819e))) (q (q (w 0x87c067880f0fbe 0x1af40ae8726819f 0x33e0c987bf019e 0x33c37081590e4d) (w 0x28b2067c1930f7e 0x36cc26941938696 0xbee0438400843f 0xe1c3ef881d1621)) (q (w 0x129e23685b70716 0x129c418846512a1 0x1d82253c38b08da 0x13b413c460f8632) (w 0x185e6118d6e84f3 0x2762336cd5b0f79 0x19b43dc47458ea2 0x50a336c5b10b5a))))) (q (q (q (w 0x1aac085815700fa 0x8cc109824b0602 0xb4c57f8b931162 0x4b43c980db0592) (w 0x216c4868c230e22 0x8220a1cb970d9a 0x2e4c1874209850a 0xa1417c845e8ea3)) (q (w 0x211609089fa8fbb 0x243243ac41d07fd 0x7240cd88d9045a 0x4b43c987ad0586) (w 0x2432116c85b121a 0x2343d786ab0cda 0x24340a18079012a 0xa143d6819f057a))) (q (q (w 0x8b4096879310b6 0x19b63db8750812b 0x10c03e841d1bdd 0x1ef4003824b0d56) (w 0x16b445882d30612 0x1eb40cf8c230e22 0xa1c13e82bd050a 0x1e4c486885b045a)) (q (w 0x2543d887b7025a 0x1ecc42c87bc8087 0x1b3448684b10b5a 0x1aac184c49d172e) (w 0x1ec402188b9011a 0x8b4142819f012a 0x243409687930f5a 0x4390b6))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,8486204891527316242454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,8295701142369303929583004123660319),(12,515043509127709532471063355532),(18,16241320050),(23,16912924735),(25,62870636635062723996123271),(31,941344690761965702),(32,435805674616520401644369838214),(33,864773601088766015),(35,4543774792309250267780996622565512),(37,1089941486756053054),(39,3407841001077535926276414782881841),(51,8265082710607321956496),(52,977351494393790496),(57,4612194984015327404061),(58,1012654900665982928595003260938),(63,355820107844632593),(64,117660227911766),(65,53330676514847),(72,623994928667391452268266717384),(77,113261375783055),(78,117659959230615),(81,16980517057),(88,549504033309335614),(89,117660630597718),(90,1089970077749829746),(91,954879131560116373),(100,64383048328715367900954771),(103,16241279009),(113,6752197464743073595478),(122,1026919683100868776),(123,436896998114123801),(126,138550948356126),(127,64684246648837509831122982),(131,8523422700980447428758),(134,4612194978516896579613),(135,120959836577949),(137,76472970819346635488239761),(148,310374242490502703344517289643383903584392),(149,138553499058305),(150,516155),(160,9298023808193931870364),(161,7084297399913775890495),(162,279240771163602966),(163,279240771163602958),(164,279240771163570190),(165,279240221072211982),(177,85772108693537),(181,864776900026572833),(184,123155504037921),(185,117657945956491),(201,549504033309073455),(203,2028404386284037923462673126735878),(204,194621209362531),(205,873790146729820294),(206,873792345753075846),(207,873796743799586950),(208,124804368777350),(209,14315123789751604543522),(210,873793445264703622),(217,107214464712872),(220,9298023808193931911324),(223,873796744135131270),(224,10847144912192706764806),(226,788223404620783751),(229,4564057201006207573502769092558993),(231,70126220951342823417364654),(232,126456052433063),(233,126455515504777),(234,55012618834602977764950150),(235,1099010265910542536),(236,1621361293842251815),(237,11677450286),(240,41875144472763757057525538908229812372),(241,4501487493026295537711),(244,16376332457),(245,133048893849655),(247,132506251698290),(248,1026935627563204762),(249,72846193360501099166449824),(253,8412728721890346549408),(256,102266259734699),(257,95669055742090),(258,102266259726474),(259,516126),(260,842273747041968275),(271,8117513191789357686798),(273,8412728721890614984864),(280,9335151513211942437019),(283,68917073748276362379264157),(285,68917073685218818488770705),(289,72846193360510444545245341),(290,76472970819354333076275345),(294,63225878470678),(307,864788446912544912),(309,8966135548799832473746),(311,562982392705753130),(312,139102986395829),(313,8486470663288824971398),(316,626470808044463457229750263840),(317,117660629778465),(324,1094498968694874259),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,62871780292669494613074056),(330,74051429380895937810751580),(331,8486470661088258187398),(332,1139544862250991793),(335,102816284008587),(340,1094498966950027442),(343,1080989809012760608),(345,8412728721889943617693),(354,963872585375948886),(373,941321049181347888),(374,8412728728487013326993),(375,475423986523432632772171399199),(376,76472970819339486380662938),(381,355825057190502431),(388,8006855307467241807889),(391,8412557571358597644445),(392,76169411027718040785748122),(393,1089998668676251814),(394,123617277192009961460531234),(395,4722659249833927499793),(397,134704335896755),(398,139103321989277),(399,16913416315),(417,1099011914909302966),(419,9298086840439994327101),(422,355810211233259542),(423,68917073725758364242411677),(424,4612167936026263920666),(425,12483739711),(426,4353679326865904680982),(430,4722875425365827223599),(436,132506252222593),(447,14499591248083033849922),(458,133605160050823),(459,1008912432088178718),(462,131949784834078),(463,133605831139506),(468,1040450275608486038),(471,1035941177416278150),(472,1035945575462789254),(474,851282596369686674),(486,133605831139509),(489,1486246156249423882),(491,1026944424662892738),(494,113263389532298),(495,1080943078694838302),(505,66800826302568819349110920),(507,8966135551548611543186),(509,508960089509019718),(510,43985767317518),(511,43985767284750),(512,355825057190371342),(513,9335079437474217869466),(515,14094540954),(516,8929066404873044705419),(517,4612194960923368357905),(518,133605428469966),(527,972895730905047175),(528,1080981022584717456),(530,68917073730263064254103705),(531,914332989407846546),(532,1008908577555210283),(533,594280135930730812713012420802),(534,139104060137653),(559,8929188015255713890442),(561,133605831123154),(565,1094478076094898346),(568,8301994203254759858316),(569,576496489585647633),(571,8929070908473007734847),(575,4390716941745265041422),(576,531473140380483654),(577,396364601467912214),(578,531473140380483606),(579,132506252443864),(580,531472590289027094),(581,4722659249284238778385),(583,968391031765778567),(594,123314123386405014953541657),(595,1139543761196064882),(596,123709823836320),(598,118211795427475),(603,8412692696941886718105),(607,1026940025743884441),(615,8154397743114857177230),(623,123315045737123898500644930),(626,15235293356),(627,1035941169831927838),(638,1080966173405634672),(642,9335079443521531822237),(643,139104060383445),(645,391843406298734606),(646,508960090113040416),(647,73450766964290252902662348),(648,73148867559786021519491186),(649,65289927304997658653024402),(650,15101255875),(652,6641602578033477296143),(653,7453178230496528367648),(654,576514084792107040),(655,576514084792041504),(656,576514084523606048),(657,8854914590273574658080),(658,111605799575566),(660,837769589873303595),(661,1040450275608535247),(666,1008905284121591904),(669,123709554950301),(670,4612194960923368480800),(671,16242229475),(672,1982691),(673,125906967773336),(674,123154966519841),(676,133605428011155),(683,69820188958170200666505248),(684,851243555451494426),(685,4353895526037841174575),(687,9003105609687802462407),(695,15235211436),(696,1139513522210095258),(697,14497276099),(703,1090001416717254861),(704,8855486620552029077654),(705,70126220951342823417389230),(710,8117049331472428130346),(714,4219246330294658328979492876402824),(716,133605092581515),(719,990907372111781902),(721,138554573168844),(722,131957301805228),(723,9298244504367754387570),(732,1013431422394007576),(736,8117535783463901823170),(739,8486340029209193005143),(740,16376553667),(741,702645114417979425),(742,15906513073),(746,117659959230487),(748,8929070911221921120426),(749,9335133486167572938946),(757,810742502202212376),(758,98967590600810),(759,8928872712701510950961),(767,76473598022154291630325941),(768,3947895998188437757966),(775,38690238422629056153649181),(779,508932599234945041),(788,9297667978736748068894),(789,111063292403859),(793,1040449725315375251),(804,1013430876867133593),(807,76473524199155795634692248),(809,1089988771460898955),(811,972895731106586825),(812,70376932425790),(819,34760565381070958293868591),(820,846779546028318867),(821,3187043),(822,475425499119972084604346802240),(823,1026919682631098536),(824,14942313105852063088706),(825,120960171851915),(826,3350823),(827,138546787516518),(828,8412710711340798935190),(829,80273610948675),(830,80273610948638),(831,1035908187906162790),(832,15052993570294320398402),(833,599232499111764944048062873734),(834,68917073743773313179074713),(836,1089951383434608754),(837,1080944184179867760),(839,282281160218219458583758716934),(842,8744783628215627874498),(843,702641815480746012),(844,80273610948714),(845,1884387),(849,1859759),(850,58639839069354977142194310),(854,391843406298734618),(858,810742502202146832),(866,684627416971264024),(883,508960089509019662),(884,563003285641371677),(899,927840490828922958),(900,9335147008512400982216),(901,139104395558942),(910,8486430115490425069607),(917,138554707157193),(918,106994436554917855330123818),(920,819735405792378934),(921,837749804301860922),(923,563012083009781840),(924,391845605254864921),(925,3579024168757156331537),(926,927821796849270862),(927,9039467613147485446204),(928,963869287847886934),(929,76473487377709849090875538),(930,8486326530506415587471),(931,12483715223),(933,114912791191690),(934,8412728726838752960706),(937,133053859905590),(938,508960090381475872),(939,1135006073687965820),(941,563012083009683516),(944,4722875425365692899360),(945,123615100291544634567647238),(947,8412728729037172129949),(948,133605830877331),(949,102816485294234),(950,819754099772031030),(951,4538335941879778517017),(952,549472143847800858),(954,133605831155925),(973,76171255940832136789590160),(999,133605831188693),(1006,599227664146374267828004282506),(1019,2287607951916737413137),(1026,1859783),(1051,133605160050886),(1052,8264925050529462878257),(1053,1080969473349263407),(1054,1026942225639678146),(1055,2287612463763440263185),(1056,576496489585704977),(1057,783720353071489158),(1058,927844337710162058),(1059,436897547735801887),(1060,12483674158),(1061,292751570045681678),(1062,8855473062466563088465),(1063,1026940026280878283),(1064,8412670175645416308881),(1065,1094493471136932041),(1066,76473487377727443424665746),(1067,8855301932278463569979),(1069,12886392895),(1070,8412683683695116361863),(1071,98412129607711),(1072,837765191424000014),(1073,6419746178422087532561),(1074,8965991420966902775942),(1075,4169256928722152669222),(1076,118211527385238),(1077,1080980472493310064),(1078,2287643980713756401678),(1079,65289927304997659861065879),(1080,102266796662930),(1081,139104596893867),(1082,508950193299922958),(1083,995401079087431744),(1084,76472675527300427052957836),(1085,8412728728487013384346),(1086,139104530088114),(1087,4722659249833994616863),(1088,869297543963680892),(1089,1085491219751624864),(1090,9335147008512401014996),(1091,963850593868234838),(1092,4722659249834732945440),(1093,1085491219751575712),(1094,8892357580805304238225),(1095,123158188269598),(1096,1008911879848861720),(1097,120960373448861),(1098,1026944424931295426),(1099,1008911882130563130),(1100,73450656270313361891721410),(1101,86322065752122),(1102,1134987379708313724),(1103,864771402066083904),(1104,1008886590141939808),(1105,8412728729037776216258),(1106,76472970819351584162988192),(1107,644062579161038879),(1108,9335079445721964413122),(1109,1139534413736288416),(1110,139102114128026),(1111,1139536612692541596),(1112,105558351282222),(1113,8412728724089973891266),(1114,133603750527158),(1115,1139544311153172685),(1116,118761685377159),(1117,107214867234971),(1118,6973445756351863447584),(1119,1802435),(1120,16980418780),(1121,869283245211238416),(1122,963875885588340800),(1123,117659958960158),(1124,869290946961080477),(1125,1139516820342284448),(1126,1040432131183337622),(1127,9335079443522337177794),(1128,968376736504135827),(1129,9298028294199628144764),(1130,869298644481941628),(1131,9298028306845622304814),(1133,16980418748),(1134,134706416558269),(1135,133606032556210),(1136,16309330098),(1137,1139516821147631770),(1138,118761685704851),(1139,6752183951195412414550),(1140,14430003350),(1141,1089988770453708864),(1142,139104530219186),(1143,517970585956311087),(1144,139104530268376),(1145,1085473624679514269),(1146,1135039057694302232),(1147,1135024766727495766),(1148,85771571175457),(1149,58033051536459823407415313),(1150,481917598943272974),(1151,1139544860908757149),(1152,1035933479626268736),(1153,120960373612683),(1154,1008911876761067551),(1155,1134992872366907451),(1156,122408351372412926619615298),(1158,12886327359),(1159,481918149437308975),(1160,8744666513181148037259),(1161,4243237584543737667631),(1162,599232499111764944048062873743),(1163,116560246309013),(1164,138553834602625),(1165,16309330130),(1166,216198623187427342),(1167,508960090112655377),(1168,133056343752823),(1169,1035930179346415643),(1170,562985691710226461),(1171,846779546229653676),(1172,8264988119618695200826),(1173,9334894772295564476554),(1174,10335445067),(1175,1080977169931051089),(1176,6494024117452704669832),(1177,1089988771125354635),(1178,120958292803731),(1179,564565645425489045818807885974),(1180,139102986346675),(1181,599231896087867831312828760224),(1182,481918149437243418),(1183,7969930299079226892424),(1184,123158188081185),(1185,9039931536143424225474),(1186,12550840474),(1187,963869288183464022),(1188,105563586494497),(1189,990911229328998604),(1190,1089992620221554834),(1191,8412728729038313029826),(1193,9298167931629888307354),(1194,806209208646557718),(1195,851250702679785504),(1196,4353895506245625176086),(1197,8486511180284925698087),(1198,9335147001364232749195),(1199,139102516641946),(1200,9039454100151123853362),(1201,138553498493024),(1202,950361788171845811),(1203,123155772473377),(1204,4722659250934244442141),(1205,963849490866233359),(1206,1139531665762648237),(1207,76472970819352133918802080),(1208,1135007169910759478),(1209,1013430876934627529),(1210,4169243409676597600270),(1211,1139536064882999490),(1212,9335079437474352136386),(1213,463901001410535438),(1214,531454995955179545),(1215,70376462540859),(1216,138554573062273),(1217,72543150100206416271106090),(1218,1049465171377447046),(1219,8264789916147932979215),(1220,120960373448851),(1221,139104060407989),(1222,752166013118111794),(1223,1103514963975757970),(1224,139102986403949),(1225,806209208646557734),(1226,126456051982423),(1227,1597594),(1228,4353823448651587272729),(1229,120960373604491),(1230,1085491220020134095),(1231,842270998531358858),(1232,557135888315051691075982991500),(1233,1139544860908855483),(1234,1080959577744744497),(1235,1080969475564880044),(1236,12483256435),(1237,8412728726839155589314),(1238,7084252354570109820987),(1239,15369773271),(1240,68727396507707),(1241,7084387452663326171179),(1242,936862535705477262),(1243,968389382498336903),(1244,972895730905194646),(1245,1013428127551529110),(1246,1035947225669755014),(1247,133605092835482),(1248,563012083009585200),(1249,1139544311555645623),(1250,118211594215559),(1251,115462546604170),(1252,1139544861982597307),(1253,133056343490679),(1254,977351494393888800),(1255,878307482668359705),(1256,564568668109027016408521334934),(1257,963853886832238615),(1258,1008889889078911009),(1259,927841582420713487),(1260,8486326530506415587462),(1261,123709488234653),(1262,106115020226720),(1263,626470808745917169124538679442),(1264,2914864812663677116438),(1265,68917073721255861844885649),(1266,8892357587952331268290),(1267,1135040162575352020),(1268,1094477526070509718),(1269,123709555318944),(1270,4169243409676329164814),(1271,1094477526070542490),(1272,869297544030929050),(1273,62266542250263681467539470),(1274,123709823721632),(1275,139103322054816),(1276,139104060407869),(1278,116011027513491),(1279,118211594018951),(1280,139104530301148),(1281,8855450584058294812829),(1282,134154915750057),(1283,70428415467721786926940354),(1284,531454995955179542),(1285,133605160050838),(1286,133605831123122),(1287,133605831123098),(1288,70376932425787),(1289,123709488210123),(1290,67624327675936),(1291,4538335941879778246681),(1292,139104597319868),(1293,851278746333962378),(1294,3210012709596625584153),(1295,1094498968359362743),(1296,1013430876196315281),(1297,563017031550246974),(1298,562985691509030944),(1299,123709488251030),(1300,990907380568522946),(1301,4353868498943659786262),(1303,36876591452328371157786706),(1304,563012083009732682),(1306,8412728726838417309849),(1307,134702725243050),(1308,2914864804417272758289),(1309,117660227428438),(1310,1089977221353717857),(1311,123157785567328),(1312,76473561164710336272146626),(1313,1013430876330262673),(1314,1099011914909311159),(1315,436892599530545169),(1316,2914864804417272725521),(1318,3579060197554175295513),(1319,8855450582408893153424),(1320,1008906376451637281),(1321,67706967134359789363265632),(1322,4722929486155286315037),(1323,819738705199775883),(1324,3210012709596625575950),(1325,12215238719),(1327,76472970819346635488239769),(1328,1099010816136118481),(1329,553978492321259549),(1330,118761685926023),(1331,69521204589670402503540930),(1332,1013428676904624273),(1333,4169450602749730758703),(1334,9335079445721091948704),(1335,819708462119526429),(1336,4169428061659701846030),(1338,123709823836368),(1339,1139544311488585915),(1340,15906521293),(1342,3947868970543292342289),(1343,130307229155533),(1344,1008923974476578905),(1345,819708462119526425),(1346,133605830877365),(1347,1094478076094660755),(1348,134156593717464),(1349,580990743364321294),(1350,139102986313901),(1351,9335147001365374099650),(1352,247715023881977881),(1353,9298239976027773534337),(1354,9335147005764158685378),(1355,133604757135541),(1356,4722659250934311526425),(1357,7637771781922016583734),(1359,508950193568473105),(1360,1035941176207663182),(1361,115462278439051),(1362,468430992672743503),(1363,9298086840441269624910),(1364,1040450275608510671),(1365,436899747295928349),(1366,1040449725516931207),(1367,436899747295928352),(1368,4722803380417381130272),(1369,3578947591070816616470),(1370,126456051982442),(1371,576527828351696951),(1372,73450582312183234219262006),(1373,508942495712141344),(1374,8892357563211104788625),(1375,133605830910133),(1376,138554572800129),(1377,102816552321087),(1378,69521130672060028032958496),(1379,103366643761299),(1380,1094507216106168533),(1381,4169401060405050335257),(1382,106114416058422),(1383,123708816728209),(1384,95669055742095),(1385,8412728721889943888029),(1386,113259361722383),(1387,3210012709046735552537),(1388,3210026236888182112281),(1389,1139540462862344379),(1390,3210012722241076453390),(1391,4543735173391551892811294102880392),(1392,1035926881885814886),(1393,9298249011818089128152),(1394,133605764030669),(1395,9335147008512937844936),(1396,139103322177744),(1397,1080990366620901488),(1398,7969961757748177854478),(1399,819734305005428752),(1400,8855364996965891448886),(1401,1135039060446118017),(1402,1089970077414260850),(1403,576523981403381822),(1404,3800277003555106447374),(1405,1135039062525976672),(1406,4353949574183454040134),(1407,864790096045736000),(1408,1085491218744606873),(1409,1085473625619144864),(1410,8929215041255417430220),(1411,1085486271748006097),(1412,563003285104230429),(1413,396364601467789343),(1414,35968753227335446456164366),(1415,1139544862251253964),(1416,76473413554722350896316610),(1417,576527829425438775),(1418,15369650290),(1419,9335115476167109968066),(1420,698105774689484831),(1421,118761684885527),(1422,1139544311555612853),(1423,133054732394574),(1424,62871706699349633019265160),(1425,16980476085),(1426,123158188392481),(1427,1013428676904296593),(1428,1139516821147566234),(1429,103366643826845),(1430,1139542662556877013),(1431,1040450275608019079),(1432,1089975025887764626),(1433,8929066404872709161106),(1434,1089992070465749194),(1435,72846193360509894789431449),(1436,8929188018558074314926),(1437,1085495067303846033),(1438,14765211723),(1439,1139544861982433421),(1440,1067478468093370536),(1441,62126769430560),(1442,7933036814230610911367),(1443,576523981403512894),(1444,139103322169552),(1445,1026942224498704541),(1447,76472122120488911333630093),(1448,972895730502393991),(1449,1139544862318362829),(1450,8929061901822569136274),(1451,72846193360509896266252482),(1452,127008023060630),(1453,1026940026482163906),(1454,1040450275608289415),(1455,62266542601536204991356950),(1456,1135040163179331785),(1457,8892393620597372199057),(1458,968374537145409671),(1459,1080966175620202523),(1460,1103514961828012178),(1461,123158188490785),(1462,139104597278893),(1463,1094478076094898330),(1464,8854941606371297329178),(1465,1026931779137937562),(1466,1089992070465708237),(1467,134154915815625),(1468,7158178969948368552070),(1470,1139516821147631786),(1471,134156727894231),(1472,927847080649941007),(1473,8412728728487684751520),(1474,564559297937638673671957897362),(1475,98967590600734),(1476,837768498281513018),(1477,819754099772031039),(1478,8264704362053429502014),(1479,1094500068206264470),(1480,990907380434223279),(1482,824256600088977543),(1483,1253439),(1484,133606300901577),(1485,138551552901249),(1486,12550840490),(1487,76473487157030168680571050),(1488,1139544858761191562),(1489,1139527816330961034),(1490,96218677321870),(1491,16242221179),(1492,133605092892873),(1493,8892357587952868016288),(1494,1094498968695095446),(1495,8301958174457740894356),(1496,73450730012249808406995078),(1497,6715407572583371096198),(1498,927839939864977546),(1499,120960373604556),(1500,125357278986375),(1501,73450582442805770187129014),(1502,1974499),(1503,963870387493060671),(1504,139104530301116),(1505,7600878270131204579382),(1506,1139544862250991788),(1507,1139542659738017964),(1508,1139513522210095274),(1509,139104328523955),(1510,549472143847866394),(1511,1139544311555645621),(1512,1022384192871030826),(1513,4722659250934311542813),(1514,4722659250934311542809),(1515,1139542660073611445),(1516,6494042137350181625991),(1517,7969961829223346929810),(1518,788210208870621214),(1519,8412728724089973784721),(1520,1103505066894467201),(1521,9335115476166841483452),(1522,120959836332171),(1523,8265069139324829949967),(1524,1008923428546789520),(1525,932325396946477086),(1526,123709890822174),(1527,3210089279036695240729),(1528,12953419806),(1529,65289410570967669760229521),(1530,139100771664029),(1531,292759816382890001),(1532,1008923977161121878),(1533,4722875449006535221265),(1534,532543),(1535,125909115519128),(1536,963875885588070463),(1537,8412728714191080497306),(1538,68917073721255315042222240),(1539,65289927079803932852248712),(1540,1139543211641249949),(1541,8412728729038313152706),(1542,131957301805227),(1543,1008925627905581208),(1544,1135030261869674529),(1545,56523849801464234482458638),(1546,4612235521359776063548),(1547,292760367212609550),(1548,576496490122706976),(1549,73146875099735434166681735),(1550,120960708993171),(1551,4612235521359776063517),(1552,68009493840759113550798906),(1553,516143),(1554,9298194954321929101383),(1556,53330676416543),(1557,963853893275631759),(1558,76473450484243694790254786),(1559,8265069165717538734161),(1560,9298023766405845352496),(1561,995357646566055968),(1562,9335151504963860447420),(1563,130302598029450),(1565,103366643605651),(1566,12953436223),(1567,16174817343),(1568,846779545893945483),(1569,139104060448956),(1570,4612194984014454849553),(1571,864791744574881936),(1572,1876184),(1573,124806650757288),(1574,8412557571359201657000),(1575,1026919682631073959),(1576,599227663666758921361531306070),(1577,869298093920878737),(1578,9335142478522279706794),(1579,124806113878154),(1580,1139516820207960209),(1581,4722659249834464370713),(1582,127007955222614),(1583,9335142478522279706799),(1584,76472675437228434505547921),(1585,76472970648196653763477643),(1586,4340913557165266249597701724053590),(1587,68723839295520),(1588,927844337978490958),(1589,8412728725739174166722),(1590,1040455773300768934),(1591,680077630741143578),(1592,8707655931444491026493),(1593,1013428677307007121),(1594,7859033637662647066764),(1595,68917073725751215135105169),(1596,8412728714190879137937),(1597,4612194960923368349713),(1598,62870046285209169762017416),(1599,698125016478736434),(1600,16241352734),(1601,7896075757243361075286),(1602,125906967076897),(1603,1022417731935420554),(1604,138554572234864),(1605,117659489140822),(1606,1080977166776803358),(1607,1094478076094881946),(1608,963870935705862278),(1609,4612235490020875804698),(1610,68917073725761113021481105),(1612,139104530170044),(1613,1139541013423694040),(1614,68917073743771113484451993),(1615,1080977168656080974),(1616,139104529825967),(1617,265742616665235481),(1618,508942496181911584),(1619,68917073743777711762563266),(1620,64684246648837511576215634),(1621,126458199982199),(1622,549472143847866410),(1623,1139514620849135674),(1624,4501523500931586908202),(1625,4722659249833994739744),(1626,139104060145821),(1627,1080962878159519856),(1628,515043810768819082324989821067),(1629,131954281291873),(1630,7084391982655930638369),(1631,1026919682966642856),(1632,360331405596942367),(1634,126456051982451),(1635,6862891410292029530143),(1636,837768498281513083),(1637,16241868923),(1638,133055269265494),(1639,16912957563),(1640,106111194497130),(1641,1139535513248047272),(1642,12483256350),(1643,927843781712404495),(1644,1139544862251032757),(1645,68915708536077675792793768),(1646,1035951071812313184),(1647,23878572599384038466363409),(1648,106114483200145),(1649,23878572581377886361215001),(1650,102266796204086),(1651,1080966172666880043),(1652,16912441374),(1653,4868253717377428188883566316748847),(1654,126451824091242),(1655,9298023790048297885727),(1656,9297996781647895527547),(1657,72543445221096600969805856),(1658,869297544030847121),(1659,8264573738418553749530),(1660,864774697848676383),(1661,83569393803297),(1662,1035927980054863896),(1663,54408192786748712834834463),(1664,85772108308513),(1665,26297051441430848226975769),(1666,76472970675220451356410024),(1667,9298122867041077305433),(1668,1135033564296872055),(1669,8486186877131357364311),(1670,1135039061318017102),(1671,465519862336850895076083253388),(1672,70376932425775),(1673,9335147001362890719400),(1674,16173744174),(1675,8965959893569615552647),(1676,680079280008585230),(1677,1859751),(1679,1135009369000632363),(1681,130306893521050),(1682,1080990362393010288),(1683,1090003066655006832),(1684,1089997567486255182),(1685,1135033558257033331),(1687,131956832059439),(1688,102264782938136),(1689,9297969755651815989363),(1690,117655731068958),(1691,126458199466090),(1692,1080990368768385136),(1693,1035945572509343772),(1694,16174727231),(1695,73147908135406415270502539),(1696,76171181937668210926411808),(1697,97318457401482),(1698,8412710711340395880598),(1699,4612235521361185693788),(1700,138548666654744),(1701,117656133787734),(1702,4612194984014454841361),(1703,15502655534),(1704,1134992876326101017),(1705,1080949682677350433),(1706,265729422391451670),(1707,68917073689727917956006041),(1708,13087752348),(1709,4169428079254035374094),(1710,9297996744808886403130),(1711,139103322112160),(1712,16980418785),(1713,7158178974346951868550),(1714,8264843959342521901081),(1715,623986464931924225894860177440),(1716,8855473062466562695215),(1717,869297544030929053),(1718,133605428486346),(1721,3947959048583220944927),(1722,680086977596620831),(1723,8486322008206566809616),(1724,2398324445156013711374),(1725,105563317608481),(1726,4543774792309250173201555955736712),(1727,73450729886136376067539078),(1728,69521167570066619963170950),(1729,8929174493463661822102),(1730,1026931779137937547),(1731,626466576583175281590834577562),(1732,9334894775044343488650),(1733,73147908139928159322849414),(1734,8855279413732316332144),(1735,1080966725309087856),(1736,105565599522880),(1737,79173092073488),(1738,133053792870464),(1739,7084207325725359611937),(1740,139102315061402),(1741,73450656103665879947215002),(1742,1035933474257379361),(1743,62870636635067122243977356),(1744,5718846481307531468817),(1745,133051108515864),(1746,133056343007334),(1747,9298023790046486437952),(1748,73148498453752361748267055),(1749,864795044787617948),(1750,133605830647955),(1751,783720353943920781),(1752,1035945575395172486),(1754,8966144558747664728211),(1755,601711403128400909682379235528),(1756,626471413208700860254316232860),(1757,8966158069546815512711),(1758,120960037904523),(1759,1135030265225158734),(1760,698092029250625550),(1761,69521389057112788866498754),(1762,532372856547274895651708911754),(1763,990910129817370828),(1764,45943092210917994177880096),(1765,1094478076094898315),(1766,1135012669415235608),(1768,626470808782887221764493475954),(1770,1135033562820517990),(1771,950324398467506246),(1772,2287661995112265916430),(1773,4353895502396998934550),(1774,950324398467506198),(1775,64684246648806721492082702),(1776,623984044239360277154424422425),(1777,1135020368680984654),(1778,138551351058462),(1779,4353895519991332724758),(1780,138547123011649),(1782,941322697374924832),(1784,38689795484595755224915985),(1786,2914878323462559227926),(1787,65425304322080),(1789,2914864803867114258449),(1791,8412728726288393060512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577926 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13642c0830915c5 0x2c2d685b11a7e 0x318c04486ab00b2 0x24340ff89ef05a6) (w 0x10c02a87b710b6 0x8ca04ac12d0f26 0xc1435282bd0372 0x1edc091866d18c6)) (q (w 0x2e94001885b0f5a 0x10c0ff8b9d012a 0x10e0968793121a 0x2e5c23c8c2b0285) (w 0x25642d80430582 0x2344077829f113d 0xafc160812d0f26 0x50e486885b0086))) (q (q (w 0x1ec40b988450129 0x2e5c02185b30286 0x10e0968793121a 0x143204ac13309b1) (w 0x69c0ea41338946 0x2ba0a0c1410372 0x359a0a1c2130432 0x16ac26284b10c96)) (q (w 0x10dc1598acf029a 0x2b0448c8b9b07ae 0x16ac56041d58256 0x16b46f081da845b) (w 0x75438281650c96 0x2b043e084c51b9a 0x8b409584b111ee 0x21c2d6875c83ab)))) (q (q (q (w 0x378c0ea865f14b2 0x2254298814d0b56 0x13146e684370982 0x2e6c1eb84b111ee) (w 0x192c0958ac11232 0x37a43dd41d59bca 0x246457184868583 0x2b042d381d50ba2)) (q (w 0x15b455243098256 0x375416085390612 0x23dc1168de30b52 0x8b60958ac10b4e) (w 0x22545ab8b070a59 0xb062d585a914ce 0xb02184c64b1491 0x8b42d385d116c2))) (q (q (w 0x2b0448c8b9b03aa 0x199429a412b8256 0x18645f081d595fe 0x203433187b2845b) (w 0x22cc57445a79976 0x4ac2d385731892 0x16bc596465f8b56 0x23bc3bc466d8256)) (q (w 0x1e0a3a8c7b90f7e 0x2166404880f11de 0x1d4642c86650ea1 0x197c336c5ab0cd9) (w 0x21662d585a68cbf 0x75232fc65f0962 0x216e0d881ab035e 0x23463e686650f59))))) (q (q (q (q (w 0x10b431e832f03a9 0x15f62be88d98256 0x23de40486650f71 0xb6e17182db0cdd) (w 0x242e40586650f75 0x203a486cb9d0bb1 0x16246d485390cca 0x242c0fa88f70c8a)) (q (w 0x19943bc4919912e 0x198c57f49518f06 0xcbc18049fb996e 0x28ce15189fa945b) (w 0x13b429688bf1165 0x312433685ab0b4e 0x1754244466d8256 0x19943df4a4b8726))) (q (q (w 0x13042d34a5d901e 0x4be097818a94e7 0x169c27688c107ad 0x19b41bc83d50b56) (w 0x4bc64c4a7b8256 0x23044598b350a62 0x13b425d84d9117e 0x19b432f85a7098a)) (q (w 0x4be2d58a7b0256 0x1d4416982c903a9 0x1edc3d683908cbf 0x1c42336c86b0cc6) (w 0x1b323a8c7250cc6 0x22b2435c6df0cc6 0x1ffa53dc12b0216 0x287254ec7b10cc6)))) (q (q (q (w 0x1d444358a9d14f6 0x130425d85ab0cda 0x14c40a681850962 0x2164097864b0a5a) (w 0x10d421985a694f7 0x13b442c412f825e 0x4be097812b14f6 0x4bc3d786650fcd)) (q (w 0x21661738918886b 0x80c48cc05f1265 0x17c431a8b0494f7 0x7541698870954b) (w 0x23b42f0829b0186 0xb4c0ea4ac18256 0x16a4560865e95d3 0x169c2d681db177a))) (q (q (w 0x2e8232fc8970c96 0x2ba42ec49199232 0x2c1431c8919173a 0x4bc2d38aa50b3a) (w 0x375c2f04ac18256 0x1674552865f1582 0x1274097812b0c8e 0x23dc5fc8399177a)) (q (w 0x2a9621a85a70b52 0x185446cc1e511b1 0x84c32f4ac1954a 0x21642f88bc115d3) (w 0x2a942e78ac1112e 0xe141c383c7096a 0x16b40ed85a90256 0x197a42cc64b0b4e)))))) (q (q (q (q (q (w 0x216c095897716da 0x244c52e465f91a2 0x4ac44b865f0be2 0x76c48585a911ee) (w 0x216432585a70b5a 0x169c2e288d88cbf 0x169c2be85ce8b8b 0x11b6236894a8afb)) (q (w 0x17142be859b0722 0x4ac42c865f0c2a 0x169c468885b025e 0xf1c467863a8afb) (w 0x234442d85cf0c22 0x15f42c785070b4e 0x2ba431e43c78256 0xf1c30a812b0b8a))) (q (q (w 0x252a1e3c57d0b1e 0x169c097888d0876 0x216c46883c7107a 0x112c2f48a2e8877) (w 0x1914269863b1216 0x111c1f680670c8e 0x4bc5f4870914ba 0x23dc033c12b0b4e)) (q (w 0x20f42d3843b0b52 0xf1c1e0885b11a2 0x4bc1c5846c878f 0x111e2768b048877) (w 0x12c421d812f0256 0x18545a9443b878e 0xf1c095843b09fe 0x10ec2e881ee8877)))) (q (q (q (w 0x5645f7443b878e 0x141e6ee8a7888db 0x131443580db1bb9 0x12742588a9d0ea2) (w 0x1d422bec3c70c8e 0x192c203810b143a 0x534262886b153a 0x19b41c684ff1276)) (q (w 0x12c409584bb14e6 0x10ec2be83c70876 0x15762ae869a871b 0x28043a880db0a0d) (w 0x2a7424e8647071a 0x13fc262886b0962 0x10ec53984bb0cda 0x1fba1c6c12b078e))) (q (q (w 0xf1e09787af0cc6 0x10ee281817f0a5d 0xff225dc0d31491 0x1edc5ef86ab00fa) (w 0x14b41e784130f5a 0x4ac3138cbb10ee 0x28ca283c38d0b4e 0x17ec4af8b6d03d2)) (q (w 0x21dc26c838d0a0e 0x141e09586271976 0x14bc0a6864b0289 0x4ac3138cbb10ee) (w 0x141c08585a7071a 0x171616a87788afb 0x15f406d80e10d9a 0x28e4355457d953a))))) (q (q (q (q (w 0x192c269844d17be 0x53429687ad0f6e 0x189c65d88770a5e 0x42c2d3838d0256) (w 0x227a308c57d0a0e 0x134424b8a650172 0x141c2be861100ba 0xc22283c751071a)) (q (w 0xcbc4fd430981b6 0x15f609582710c7e 0x1492308cda109b1 0x1d44308865f80fa) (w 0x14bc0a684130c96 0x14b440d8bdf0d76 0x141c33187db0b4e 0x15f46d54507871a))) (q (q (w 0x17ec50c8b6d03d2 0x4bc09585071406 0x169c27685a7071a 0x15cc3e445078256) (w 0x2a2450386188afb 0x18461f18bb68b4f 0x173a336c59b176d 0x16a410988f700ce)) (q (w 0xe1427a8b3b0c82 0x18dc30c40678256 0x1c262768b568c6f 0x1d4600780130029) (w 0x199635986650d55 0x3452243c4ed090d 0x192c243888f010e 0x121e283838d0256)))) (q (q (q (w 0x80242ccc9b0b9d 0x98c116420194f6 0xe442bd885904ba 0x234442d84f509e2) (w 0x4ac1c6850709da 0x15ec1338858845b 0x216c27a84f10722 0xe3428384ed11a2)) (q (w 0x23f2116c22d0256 0x3704180425d890e 0x18dc105825d112e 0x121c32581db045a) (w 0x242c27c8b6b111e 0xe442bd8859046a 0x234442d84f509e2 0x4ac276838d0a0e))) (q (q (w 0x2fe2116c5070b5a 0x278406980e110d2 0x126212ec88f0c96 0x22441848bf90976) (w 0x76c12e895105aa 0xee4447864b0b5a 0xe3428384410cca 0x2dac1c8822d04bb)) (q (w 0x13e4278885b11a2 0x8b609584ed09ea 0xe141c388851609 0xe34116812b025e) (w 0x19c1c842638a0e 0x18640ea85fb0b3a 0x8b446088bf0592 0x141c1c682d30256))))))) (q (q (q (q (q (q (w 0x297457e890a80cf 0x19c2b6821f15ce 0xe64285895104c6 0x191c23c85a911ee) (w 0x8b446084870a0e 0x2d4a131c88f0256 0x281c22683910c26 0x22fc09780670aea)) (q (w 0x141c1c6822d1182 0x9742e740678256 0x7542ce86410426 0xb4c033857b0592) (w 0x2fe4116812b0a0e 0x7a40ea406784c6 0x9761c6812b16da 0x16a447b85391215))) (q (q (w 0x191c32285d304cf 0xa8c12e43098a0e 0x141a12ec12b0c7e 0x2c6c2eb426784ce) (w 0x26245ed44879412 0x7542e982e30896 0x9dc44b832f04ce 0x25443238645090e)) (q (w 0x17a41c6888f00ce 0x9742f88a5d0bfa 0x4ac116826317f2 0x19b4225830880cf) (w 0x17c452e80670c82 0x141c097825d0bd2 0x1eca033c12b045a 0x224412ecd7b02b2)))) (q (q (q (w 0x2f8447f4263911e 0x302413182e303aa 0x4ac283806716d6 0x298458b4067845a) (w 0x2d5c21b843d0bf6 0x22fc46080670a5a 0x141c1c6812b045a 0x1f14616852c80cf)) (q (w 0x10d41c6812b0fd2 0x170c03383c7025e 0x19c1e384350a5a 0x13b421a412f871a) (w 0x19e0958067025e 0x1962095c07b028d 0x188432c412f80ce 0x8b6344869903ab))) (q (q (w 0x10a131c6090cb1 0x25a437c426797fa 0xc2603387b30f3a 0xe362e589d50f65) (w 0x19621e3c4730d5d 0x306221ac12d0c46 0x196c3f9443782b2 0x121e32d865888e7)) (q (w 0x196225dc32f12d9 0x1c62283c06704ce 0x1bdc16e86d5029e 0x53c16686d48b87) (w 0xb1438c86f70102 0x1bdc08f8944858b 0xb5c36a8719029e 0xc942e142cd858a))))) (q (q (q (q (w 0xb343a0825f06d6 0x9ec0a682c519ea 0xb16192830084f7 0x1ac43fa815f0e31) (w 0x14ec26282cd84f6 0x1c62166c2cd029a 0x1ac416686f702a2 0x55c38c42cd84f6)) (q (w 0x9ec35882cd0daa 0x2c043b38b3684f7 0x170e26e8aae859b 0x172e13d8079028d) (w 0x2f02068c47501a1 0x163c2c88803065e 0x174e13d836288eb 0x147a2ebc27b1bed))) (q (q (w 0x10b43a046378846 0x163c2c884751006 0x16bc4f087e488eb 0x199617085d504f6) (w 0x175c3d885b103b6 0x175e38c86551956 0x1c6242cc5b11955 0x175c11f87b10cca)) (q (w 0x1954655885903b6 0x16222ebccab18ba 0x2f140f688030c3a 0x17d40d685b705fa) (w 0x1ff423a85370506 0x6a604081a9157e 0x200c23ac61d0cb1 0xc8419580671802)))) (q (q (q (w 0x175c04087fd0352 0x14de30e84868353 0x195619385f59006 0x195403387610f61) (w 0x16c45df87650ffa 0x2042eb827b060e 0x19962f88bc48cab 0x19643fe861d1006)) (q (w 0x19c60081a70b6e 0x216616f86550bae 0x216e5df85d70a6d 0x1b543c08a910e31) (w 0xb84098810b0dee 0xa64439836b0602 0x216c40185f11932 0x19542db80810ffa))) (q (q (w 0x4c60d488590e82 0x19c3d8823f0ba5 0x16c45df87650262 0x6a62eb86588263) (w 0x2d0a21bc23f086d 0x333432c45d384f6 0x1fd242cc5d10cab 0x9ec26e84ed0eaa)) (q (w 0x21ae061829090b7 0x22a443bc4c3164d 0x174c3b2488585da 0x22040c18cf48ba7) (w 0x2c605887f4911f 0x25ac5df827b0291 0x25ac4f648918eca 0x3fc313888f0d62)))))) (q (q (q (q (q (w 0x1e0409887fb037a 0x1ec43b28bbf0bae 0x2c2447c0810ba6 0x32fc1b58189199a) (w 0x175444882df05b2 0x24345df85d70ff2 0x174c3d88327111e 0x174c3d882e10102)) (q (w 0x85c5e0890c8163 0x2c438c42178416 0x174e5df81a88163 0x223e05888030cb6) (w 0x223a448c2d71905 0x2c605888031a96 0xad4400826d11d9 0x1ff434d84751006))) (q (q (w 0x300403385d70f02 0x2162447c8010262 0x21662eb80671802 0x14b431f85fb1165) (w 0x216642c888e912f 0x6a63fe86210351 0x204058865b18a1 0x233e1ab8718911f)) (q (w 0x319440148d18f02 0x233c0d448d9864e 0x21643c085d1111e 0x232c5eb89468353) (w 0x264c5be48cf86d6 0x634401888103f2 0x22060508803119e 0x16dc440861d1719)))) (q (q (q (w 0x49e09385170ffa 0x1e04629818301fd 0x216446880b10bae 0xb7c08f8d9a81ff) (w 0x3fc35881270dee 0x20042eb87f90f02 0x6a446880810162 0x1ff404088d910b2)) (q (w 0x29dc40140ff90b2 0x20043fe85d70a6e 0x21640d488d10102 0x172a07fc0ff0fea) (w 0x1e0438c83570216 0x4c434d88ec824f 0xd5c3fe85d70bea 0x8ca0d4c7810e32))) (q (q (w 0xbe405f8283170a 0x2c43fc87c90352 0x49c07f81b50102 0x3fc447865481ff) (w 0x175c3c0871906ae 0x22444be86d481ff 0xbfc13685d70f02 0x2c407f830103f2)) (q (w 0x19ba07fc7190102 0x7e45e282a105be 0x3fc193802e824f 0x196c30e86590102) (w 0x1ff407f83271006 0x2f1a07fc0810bae 0xbd469141a9835a 0x17c464c8a01161e))))) (q (q (q (q (w 0x16cc3f2885b0543 0x187440185b711da 0x1954098869b0cb2 0x175c07f80671802) (w 0x2c63fe80810162 0x3fe1958a370c79 0xb32098c0b11915 0x4c42e942cd82f6)) (q (w 0xda43fa45cb999a 0x200a2e9c0670cba 0x2c43ff85d30146 0x1ffa2e5c5cb00ce) (w 0x249a2fac0b10146 0x2042eb87811326 0x1fec0de89571802 0x9ec09887650b52))) (q (q (w 0x19c05887ff0f02 0x4c62fa87b11802 0x17d617f84cd0bcd 0x4c4197859d1781) (w 0x2042e580b10ffe 0x175c23a87fc8103 0x1ffc04088030ba6 0x2c43ff8d3d0162)) (q (w 0x2ef415489268103 0x1dda058c283035a 0x1a02098c12d1586 0xa42154c49f0942) (w 0x32fa24fc45908ae 0x2952250c36b03ca 0x174e3c885cb8cba 0x4ba2ebc0a30f21)))) (q (q (q (w 0x109c26b463d86b6 0x54c4b4442789a6 0x48c345468197fa 0x7243ed86a5158e) (w 0x1ac40ff8d8c8d63 0x7243ed86a50d63 0xcac1978cb68dab 0x1b560e186d50def)) (q (w 0x1d960e182a3196d 0x1c9413381531249 0xc8c3de86d51066 0x1b563b2832d0e02) (w 0x1b540e487db0d49 0x1d9616780668d4b 0x72435286d50d61 0x349c0ea882a8d4b))) (q (q (w 0x27a43b288310b62 0xb3c13341d58d4a 0x5220eac1d50d4b 0xb4c65b46b182b2) (w 0xc1c5ea46d58592 0xafc17e872504ce 0x19c36a81f903aa 0xb5436f82cf0f7a)) (q (w 0x3b4077868a83ab 0x1d960a981448dab 0x31cc1768877129d 0x216667c87b28f03) (w 0x1f5242dc4571395 0x161e1b883750b0e 0x29c2440c6030049 0x2b743c7488f80f6)))))))) (q (q (q (q (q (q (q (w 0x233e07084889123 0x234632d81ef1061 0x23664078a3d0cb1 0x21c11282e91111) (w 0xd5c10342e98c8a 0x23fe32285bc91ef 0xba6096823f05d1 0x2c82485c0cf06c1)) (q (w 0x104c1fe491387c6 0x33c51c43fd8a5a 0xe4453486bd0e4e 0x20743ef844d1356) (w 0x1d4a492c10b0fe2 0x197c26c475391ee 0x104c35e8753124a 0x26ac1c8852d14d2))) (q (q (w 0x13b43f887df103a 0x190232fc44d0e4e 0x13b42978a7f06ce 0x197c26949258962) (w 0xf724a3c92509da 0x251e4a3892500ba 0x24944a3865f09ad 0xf3c1fe465f89da)) (q (w 0x1f40518a4f166a 0x1fc429781890d7a 0xff632f84ed0e4e 0x197c1fe8465088d) (w 0xff62768a21176e 0x4b406782cf1121 0x1dcc39380870f4e 0x11962d787f10b62)))) (q (q (q (w 0x1194400865f11b1 0x4b466585af004a 0x27f44e344658f4e 0xa4232fc00b0242) (w 0x1af46d082ff059e 0x137456548018fe2 0x60c10886e115b6 0x176414884a1124e)) (q (w 0x20041fe880f059e 0x6a43938c230cbe 0x16bc3f88465064e 0x33c40e85b10ee6) (w 0x43a1fec0a31062 0x5dc5f9446589f2 0x111650184449003 0x2da2448c3311969))) (q (q (w 0x38a46cc9c9059e 0x45c09a40e381ce 0x19446e08c12924b 0x19144204947847e) (w 0x252e32283629083 0x14324a7c6510291 0x60c0574951893a 0x198c0ae8df092af)) (q (w 0x264e1ac814892d3 0x1c6a4e4c8810cb1 0x260a4e5c7250cc2 0x97438d498384ce) (w 0x27566bd825d8dae 0x1ca44018d030dc5 0xd343f349ed9846 0x29346d149fb8e36))))) (q (q (q (q (w 0x28be11f89c09407 0x28ce371861b0dc1 0x1964526c6050049 0x2b3c0bf8b82949f) (w 0x25bc4524a558ece 0x22cc3a68b2c914b 0x13fe27f84ba92df 0x29765ad84bf01e5)) (q (w 0x19c32c834b0085 0x1c943b0871094c3 0x29c6642880694cb 0x24be4978c2f1019) (w 0x29ce0a680a51649 0x1ada53dc9c91011 0x19c3dc8721062e 0xc03280409513))) (q (q (w 0x9f416980f480cb 0x11ee23d83fe953b 0x3252552c65d0e51 0x25143374aaf9892) (w 0x5fc11d4ac183be 0x2b0e3fb86a88477 0x194a565c8f70295 0x16cc3bf46538ba2)) (q (w 0xd641ab86a50eb2 0x2bf632c8ae9840e 0x203441c891d0e35 0x24762f882989073) (w 0x1fba487c26d121d 0x17f466c447388e6 0x234646888349603 0x249c583c2111885)))) (q (q (q (w 0x184c2e74b1b96fa 0x11ac1088cbf1643 0x2c9e14381a70bc6 0x2c9c10d82131641) (w 0x1c1a590c2870bc6 0x2c45908b2785a6 0x2ef450689e50b5a 0x16ac3e287e9050e)) (q (w 0x16742fa86409643 0xf1a2fac287065e 0x84465f85cf111a 0x2ba40ed806708d6) (w 0xb3c3d787e90f8a 0x1b4c2f18613141a 0x69c0588bbd05aa 0xf1e2d585ad050e))) (q (q (w 0xc1c1968aa71829 0x17d43f9861d078e 0x1ebc59087e70fda 0x178c2f482cf0b56) (w 0x2bf21e3c287177a 0xf1c59345f580ce 0x2c62d585ad0162 0xf1e015802913d1)) (q (w 0x30ea011c0231a2d 0x1c5a3f4c209041a 0x1c423b2c6f50eca 0x237a590c35f028a) (w 0x83456088df9896 0xa8c0ef828713de 0xd7c0a387109583 0xdec50f4b2d80ce)))))) (q (q (q (q (q (w 0x30ec0cec19d0342 0x33ec38d4b3788d6 0x2996033871114ca 0x2f43f48c57143d) (w 0x2dba3f4c00b0412 0x2b0614382c31582 0x36b435185671afd 0x143f482c31582)) (q (w 0x346c1614567850e 0x128c37447e9850e 0x1a7435f869f0947 0x141a34fc6b30d56) (w 0x1ec3908ce90c12 0x1ef234fc96b0d3e 0x214441d8cb31862 0x25242da84110826))) (q (q (w 0xcbc19682d509a2 0x28345608067060e 0xf1c0ed8a1f06f6 0x154400381cd0046) (w 0xb0c0ef85e3054e 0x1a7c112496b850e 0x214445982d51076 0x47c26886410822)) (q (w 0x287c1bd8a0d099a 0xf1c14385e30aa2 0x115c23581ed0046 0x25ac2358b410b6a) (w 0xb0c0ef8ac1039a 0x178c1538551143e 0x66a4b5c1db050e 0xb3c574896b0246)))) (q (q (q (w 0xb0c56085670162 0xa1c3f48a1f06f6 0x7242d98c688fd3 0xa1c1618ac10fd2) (w 0x2ba43b287ae8fd3 0xa1c19683110216 0x1d9616781ad065e 0x1c6c36184a30e31)) (q (w 0x25240a287110dca 0x1f0442587288947 0x2144459869f0946 0x8c07784d10822) (w 0x283408580d3078e 0x1a6c50f837b050e 0x2acc4c343c79292 0x104442888b314ca))) (q (q (w 0x17402a8491165a 0x25241e381a501e6 0x287c506837b05aa 0x16cc2d781db0d36) (w 0x34c2b38ae90eca 0xc4408581af060e 0x6b41978287065a 0x54c43f44a3859e)) (q (w 0x47c0ed8697047e 0x1a2c33e873d0b66 0xb3c0338ae9113e 0x2c418381230ace) (w 0x1c443fb86aa89a3 0x22cc41d817106c2 0x3cc248841110a2 0x19bc16880d300ce))))) (q (q (q (q (w 0x287c2f18a0d0aa2 0x7fc34d81db0b6a 0x67402b805f001e 0xb3c57484d113de) (w 0x1fa425183070ace 0x134614382a30162 0xd763f7835d0f5d 0x13442d885af03b6)) (q (w 0xc1c167806715d2 0x2ba41ae44d18162 0x1a1aec2cf00ce 0x1a6c2f1855105a6) (w 0x2ba40ed835d0b5e 0x16cc593435d850e 0x128c26882a306ba 0xd763f480b1060e))) (q (q (w 0x1c5c3698ad90fc9 0x8842d988b10947 0x2dbc08582cf15d2 0x372c59b80ef01ce) (w 0xf1a268c7e906ba 0xf1e07385af023e 0x2f041e384a30f5d 0x76c49381af0422)) (q (w 0x2cdc07380ef09a2 0x2dbc6e5846b0216 0x2ba414387e906ba 0x293c3f2435d859e) (w 0x2c7c57482cf00ce 0x276405c822c878f 0x22ca116c92100ce 0x252453982b308e2)))) (q (q (q (w 0x10bc3594471829a 0x25dc26784ed142e 0x2fdc251c64109ba 0xc7c6d18d95199a) (w 0x8423886591902 0x19c069801b0052 0x134600485af1242 0x368c66688410945)) (q (w 0x16bc4908659063e 0x1a7e6ca86588947 0x248403384710946 0x1d1400e802b0b5e) (w 0x8b400484d10586 0x83c1e385af05aa 0xbf402d820b0422 0x76c1ae82cf05fe))) (q (q (w 0x17d200ec1af15d2 0x2b64666402b9242 0x42c0158c811b46 0x1014055402b95d2) (w 0x136c0c786b9081e 0x36c4c784ed17ee 0x188448c88910c82 0x1964640831f1b46)) (q (w 0x16e2d7892100ce 0x21442768035008d 0x22b45d186410722 0x196403c86bd063e) (w 0x1c9c06d884b0fee 0x6bc033805b0dc2 0x2400185af1242 0x195410782110416))))))) (q (q (q (q (q (q (w 0x11e2d7892100ce 0x11c0a68d0f1291 0x2ba40158301041e 0xb5434f85af035a) (w 0xa14167806715d2 0xae1ae85af1242 0x2d441698c6311cd 0x11e23c839116b6)) (q (w 0x13d426c83e70c81 0xa1415f804680b7 0x76c0158200808f 0xc3ee83f90b66) (w 0x257c02d80471b16 0xbfc18f8ba7132e 0xae328830116de 0x13b41eb8897088d))) (q (q (w 0xf5c4b98446808f 0x2bd202dc39109da 0x42c501422d85a6 0xcbc0158c8105aa) (w 0xc7c32882c9045a 0x16c4078ccd1996 0x340a1e3c31f174e 0x28dc66d44058ca2)) (q (w 0xa6412c8d4304be 0xae2132c32704ca 0x103e3c7864d0ca2 0x368a238c4f516e9) (w 0x24e414844a39522 0x27f402f892b09a3 0x2e7a32ac4d709b2 0x19146f6469f835a)))) (q (q (q (w 0xcbc116473d819e 0x332c18f82710056 0x8b432a8b32845b 0x16b42d5865f063e) (w 0x21c0678dc11996 0x76c2d58b1f1902 0x1a22116c6510b5a 0xac5a887458246)) (q (w 0x332c2d685ab0cbe 0x176405a85ce8ecb 0x237431a87650e7a 0x15ec40786190bfa) (w 0x13d44bb84ed16b6 0x332c5d3822d09ba 0x87a05ac31f0fbe 0x1f7c4bb8dd110aa))) (q (q (w 0x1e3c07089e0845b 0x8b41c28387078e 0x33c18f87df174e 0x32040438ccb0cbe) (w 0xe6432885ad03b6 0x16ac58f80b5199a 0x87a116c5a91b4a 0x2ce437084bf09ea)) (q (w 0xe6411684a7080a 0x2e9c18f80b5199a 0x369406787df1996 0x2c7c64080870b52) (w 0x19442d681db0b56 0x1b8442e8080816b 0xaac1c280d901c2 0x8b4067894e845b))))) (q (q (q (q (w 0x10b4148422d974e 0xc7c599892b181a 0x1400180b51996 0xe1406786ad0216) (w 0x1da253c2210556 0x2a4486817d041e 0x1efc193826506d6 0x20442e8da3086e)) (q (w 0x1af44288035094e 0x1e4043807b163e 0xc7c3228221045a 0x20c43ef8ccb174e) (w 0xe1c1c28003016a 0x8ac2ca420f8556 0x169407f422d83f2 0x3fe0e2869f15ea))) (q (q (w 0x8b403b843f15bd 0x119411581f9070a 0x1af401a80ff18be 0x16cc58f83dd00fa) (w 0xe1400180b5063e 0x194410781db0556 0x3640a480791996 0x33c5d3885d1b46)) (q (w 0x169207fc651070a 0x202116cc0d0d3e 0x203a07fc2ab01fe 0x117c223810b1566) (w 0xc067831f0b66 0x194410781db070a 0x1407f847901c2 0x1f7c1e340ff870e)))) (q (q (q (w 0x3fc3c78387070a 0xf1e5ad8b50841f 0x2e9c07f878f041e 0x3fe39383850fbe) (w 0x83e08586ad1901 0x3fc4bb80b51621 0x10de3ef831f174e 0xcbc17b81c515e9)) (q (w 0x2dd4107845e838b 0x1400180cf086e 0xc7c5d380ff12ee 0x83e666878f0fbe) (w 0x1af442883ab1369 0x1e4043807b163e 0x129e1c587df174e 0x36544a38b310c81))) (q (q (w 0x1656665831f15b6 0x33c21b84a7028d 0x320432881db041e 0xf9c2ca44378216) (w 0x13642268391094e 0x76c64084370806 0x33c05a88310ca2 0x2e9c07f8977000a)) (q (w 0x10de10787df063e 0x1f42cac0330d79 0x203c117822b0dce 0x2da42b88af51426) (w 0x7e41f483e3079e 0x320431d80051666 0x136445683e7163e 0x3fc4bb80b51062)))))) (q (q (q (q (q (w 0x83c3ef831f174e 0x190239ecccb086e 0x25dc1384765838a 0x1f7c18f8ba701fe) (w 0x17bc48547dd9996 0x16520e2c307038a 0x203c20c88ff048e 0x30dc1f68b4114ea)) (q (w 0x1904117822b0b1e 0x1f740e280030bb2 0x20c43288645163e 0x2e9c07f8977016a) (w 0x10dc10787df063e 0x3654665873d023e 0xc7c66585b318be 0x25dc05a8b11086e))) (q (q (w 0x1f7c18f8ba701fe 0xb4c25d8af4838b 0x3fc4bb8b6504fa 0x7143ef831f174e) (w 0x262c3b2420f9996 0xf3c6408a9f0d7a 0x83c22f857f166a 0xc05a88310716)) (q (w 0x2e9c07f8977000a 0x2c7c66587df063e 0x11344ef420f8b66 0x1405a8391176e) (w 0xc7c5d380ff12ee 0x83e10785b30fbe 0x31b2117c2cf0389 0x16d45ae81cd075a)))) (q (q (q (w 0xbd40438946886f 0x117c2bf86411902 0x20c42a08b1f086e 0x1400180cf016a) (w 0xc7c5d380ff12ee 0x76c66581c50fbe 0x8bc6ca8651041e 0xbd430a863e886f)) (q (w 0x107c64084a7128e 0x20c421b8b75115a 0x3fc4bb80cf016a 0x7143ef831f174e) (w 0x194410781db1996 0x25dc588822f1b2a 0x2d45d387df01fe 0x362434440ff863e))) (q (q (w 0x48c1698c62838b 0x332c5d3831f038a 0x2812107c22101fe 0xa4457a892711ba) (w 0x25dc1168b5b085a 0x7f4100865509ea 0x8063ef800b1666 0x13b44078c291901)) (q (w 0x80434489fd1312 0x88407f8ccb174e 0x83c05a8831047e 0x4843a24201863e) (w 0x3fc6658201041f 0x6f406e840e8403 0x125c6d28da3199a 0x21cc30a83fd05c2))))) (q (q (q (q (w 0x80c0df89fd0f1e 0x8843ef8689038a 0x1efc19382ff1652 0x3fc107831f0402) (w 0x18d446c41bf9996 0x17c0fe84d9178a 0x2ca417f81bf0016 0xc7c10087bf064e)) (q (w 0x332c07f820f016a 0x20c426e8278837f 0x1645d241c5819e 0x16cc58f81c509b2) (w 0xc7c20481ff18c6 0x3fc10780b5174e 0x332c32881bf03b6 0xe644678c80838b))) (q (q (w 0x112c32685b11b4a 0xb4c3c78c1d199a 0xbfc197857115ea 0x19440df81db063e) (w 0x2c7c34484d70186 0x332c07f820f038a 0x203c07b8da28403 0x804456805b05c6)) (q (w 0x1f7c5d382d30f1e 0x307466684550896 0xbfc197857115ea 0x71434484d70186) (w 0x332c18f80ff041e 0x16cc3aa8b1e80b7 0x76c06780b51062 0x203c26e8651037e)))) (q (q (q (w 0x16e02d831f09da 0xc9c594812705fd 0xe1c2fd8c34816b 0x3fe16985ec81ef) (w 0x49e1c3844d0805 0xc1c32886451531 0xcc437f83271b2a 0x16c310831f1996)) (q (w 0xcbc17185ec837f 0x1b74665831f0656 0x6fe02d8621037e 0x42c3288a1d1b45) (w 0xb1c0e2cccd1902 0x1a640d6892716ca 0x6fc17f81230242 0x80602d86211996))) (q (q (w 0x19e466684050039 0x19040ed84f5099a 0x19442f68b4103f2 0x368c17f8c8105fa) (w 0x16c31081bf05aa 0x7618f8ba71996 0x71c4938dc50389 0xbf43eb801d034e)) (q (w 0xbfc09181210d32 0x18840df820105aa 0x32046378ccb00b6 0x6fc32882ff0216) (w 0x714015401d9996 0x7160df8ccb01de 0xe420e3c4f51a89 0x71c4b68201878e))))))))) (q (q (q (q (q (q (q (q (w 0x287466641c781ee 0x320416985ed038e 0x368c0e2802b0216 0x1f5c5d3831f0ca2) (w 0x9f40df805b0c42 0x71616a8ccb003a 0x71434c81230055 0x1884665801d050a)) (q (w 0x1bfa00ec1bf00b6 0x54c276887b023e 0x740a68c81120a 0x2e9c18f82cf1b2a) (w 0x16c31087d71996 0x11bc258893a803b 0x12cc251402b8a5e 0x1bfc085801d0f16))) (q (q (w 0x320402d8621023e 0x10cc2e041c59996 0xeac51441c797be 0x2d5c1164203892a) (w 0x62c0748203089a 0x71453f852d038e 0x1a6408f835b003a 0x332c32081210246)) (q (w 0x1f5c0df863f0056 0xc7c5d3805b0c42 0x7163568ccc8057 0x42c00e878b0056) (w 0x188408f86ff02a6 0xae6658c8100b6 0x42c00e81c50f15 0x320408f86ff02a6)))) (q (q (q (w 0x71602d86211996 0x71e2d68dc903b5 0x743c5865110ba 0x18843eb844d0722) (w 0x2c7c3368ba700b6 0x48409186990b56 0x190464086ff02a6 0x332c08f831f037e)) (q (w 0x8b40e2805b0c42 0xc7c0df8641003a 0xc40c741c59996 0x28e2101c0ab0152) (w 0x8ac101420f8ca2 0x2c7c10786b9011a 0xfb417e89270b66 0x2da401581c50b42))) (q (q (w 0xc7c320863f186e 0x42c1ad801d037e 0x54c09081230d32 0x16c310811f0dfe) (w 0x24da015cccb1902 0x38436e8081074e 0x1e2c3eb80d301b2 0x7164bb84cd028a)) (q (w 0x1a640a9802b09ea 0x47c0918c810dfe 0xc7c328810b0242 0x18843eb8ccb174e) (w 0x117a015c01d00b6 0x1400183a70746 0x71a107c9770932 0x1064415820f096e))))) (q (q (q (q (w 0x13d400e878b0ca2 0x202c0b687d7174e 0xc7c27c86ff09da 0x117c58f805b0c42) (w 0x147c001802b000a 0x202c0b684dd0c8a 0x188427c86ff09da 0x71a107c31f00b6)) (q (w 0x188400e878b0ca2 0x83c074852300b6 0x13740158b1f08be 0x1bfc276880b02da) (w 0x16c310831f09f2 0x1d0a0e3c0050006 0x16ac107c2ff045a 0x74665800509ea))) (q (q (w 0x71c18f81bf0056 0x202c0b6894a838f 0xc7c27c86ff09da 0x5b6328805b0c42) (w 0x5b411f85ab1055 0x19440ed805b0c42 0x2ed434c416d8b66 0x5b432f840905fe)) (q (w 0x6fc00e802b038e 0x5b6665805b0c42 0x332c0df802b05fd 0x71c14d8290838f) (w 0x13420b6c01d02da 0x5b426b82ff0186 0x6fc665831f0056 0xb7c5a0402b803a)))) (q (q (q (w 0x268c1538adb0bb2 0x740df8ba7063e 0x16c310802b0f76 0x1f5c0e2416d9996) (w 0x484091869909ea 0x42c3288ba7003a 0x1bfc6658c8102aa 0x5b4276880b09f2)) (q (w 0x71602d8621063e 0xbfc14080a3041d 0x1eec00e81bf038a 0x5b427a8ccb0056) (w 0x71e02d8621063e 0x36940ed81bd0569 0xf742d585af016a 0x9b4148800b0c56))) (q (q (w 0x1e2c326865105fe 0x7418f816d09ea 0x1eec0df81c7174e 0x332c02d86210056) (w 0x2b64391401d838a 0x83416480fe8057 0x298c16787ba80b7 0xc1c08f86ff0e46)) (q (w 0x16e00e805b13de 0x371436e802b0ff9 0xb2c0e182d10f76 0x1f5c32881f90bda) (w 0x42c2358dcb0592 0xae00e805b16de 0x42c3288ad90f75 0x39c3fe82cf0dba)))))) (q (q (q (q (q (w 0x2dbc59b872301de 0x1fb205ac01d1b96 0x8a441580870b56 0xb3c3dd865110ce) (w 0x2d44f481b503da 0x194401581db08d6 0xae391801d00b6 0x227a02dcdcb166d)) (q (w 0x19f434b832717a6 0x191444d8123113a 0x2d618382e70ca2 0xc1c19389491641) (w 0x200c56b86e281ff 0x191407f8ce90e0a 0x47c015861d0ca2 0x42c05a80ef01ce))) (q (q (w 0x7423589ef0412 0x2d6069802b0c3a 0x287207fc2d30ead 0x200c371811f1aa2) (w 0xac30e865119d2 0x5b608580e701de 0x2f040dfc54f1681 0xbdc0b682c905a6)) (q (w 0x3fa0b6c0b5003a 0x25144cf820d1942 0x74001816d16de 0x3fe05a802b0c3a) (w 0x3fc0ff85670339 0x5ca0b6c0b5003a 0xbdc0b6899f0b32 0x7407f805b016a)))) (q (q (q (w 0x67646f866e82db 0x8340ce82d102d9 0x2d407f805b0546 0x27b43f4405b803a) (w 0x76c34d839f05aa 0x1f040e481cd02a6 0xb3c382819b19d2 0x1f8c08f81230242)) (q (w 0x27a4015861d0ca2 0xae00e805b1582 0xcbc2358b410c81 0x13342a8819b000e) (w 0x287c2f18bcf06f6 0x2b040918121190e 0x7402d89e903be 0x285c184402b8056))) (q (q (w 0x1934242405b8ca2 0x21f207fc0db016b 0x333c00e80ff0896 0x21f207fc02b19aa) (w 0x3fc059816d88ae 0xac6988ccf003a 0x2db42bb897681ff 0x23c4624837d0d36)) (q (w 0x127447685f10ade 0x333c00e82cf01fe 0x2daa015c2d50056 0x18943ce40ff9b32) (w 0x66e6c8890502c2 0xf5a0cecd930d51 0x14bc45f88c1116e 0x716667801d09da))))) (q (q (q (q (w 0x2db41f68bbd0b49 0x7447685f11402 0x57c66a41c7999e 0x189437f419d833a) (w 0x55466a41df8dda 0x77c27c81c68413 0x71451f8ccf0412 0x40c09f41c5829a)) (q (w 0x332412c821d12ae 0x190431f85f905ba 0x333c27c801d0676 0x40c0cd8cd48207) (w 0x8240ef8517029a 0x56c66a4103833a 0x28fa081c1031a62 0x333c0e281031abe))) (q (q (w 0xcc45954103829a 0x6761938b6a8337 0x2dac6298c59124d 0x357c0cd819d12ce) (w 0x9941b541c5829a 0x48c4b38b6b18a6 0x71e46d814d05fe 0x1aaa0e2c1c50205)) (q (w 0x23e4377871102a2 0x23044a482ed041f 0xc9c0ce84ed117e 0x17dc34a419d8336) (w 0x27d450c8641117e 0x67446d81c709da 0x7140a6801d0336 0x314c0b1419b8206)))) (q (q (q (w 0x82c08f82d7124e 0xdac17f82fd0942 0x18742f6419d829a 0x71611088d7049e) (w 0xb7436e814f19d1 0x1b8a0e3c6ff0bda 0x87619288d51aa2 0x66c10e861d038d)) (q (w 0x40c19283230642 0x6c40e28926838f 0xdac17e819d0416 0x40c0cd814d038e) (w 0x7160a98728833b 0x20443718c790d7d 0x33a40b0815902ba 0x20843e081c50e0a))) (q (q (w 0x7160ce819b0fc6 0x47c6748c031209 0x205c0cd8103029a 0x6740e2861d0fae) (w 0x1bfc0a98ce88207 0x71430e87bb0206 0x2272081c19d0336 0x20420cdc6990c3a)) (q (w 0x241430e87c102c2 0x71661f8266833b 0x19a0e3c60703d5 0x17c42f041eb947a) (w 0x8761b480668417 0xa5a117c0051b01 0x198c3b04265800a 0x9f6579806684f3))))))) (q (q (q (q (q (q (w 0x376214bc6610c6d 0xe3c07b42b5825a 0xb1e481899a81ef 0x183a165c38510b9) (w 0x2c42242f78cc6 0xc7e0c287808613 0x219a1b4c1591af1 0x69c03243c78696)) (q (w 0x49e1c7812680cb 0x2b8a1eec57314cd 0x15cc50343fd9892 0x101646d8be28807) (w 0x892204cae913e5 0x354c679440f86b2 0x10de32e8630885b 0x361a22ac3871b6d))) (q (q (w 0xd5c0a2449586ee 0x128e1c38dc286af 0x376a253c3590fed 0x84c10b44bb8c16) (w 0x8b611685a2842f 0x1112268c6630aad 0x31240484445870e 0x148e2b988948123)) (q (w 0xd822abc9770b3d 0x3da2b7c35b00ce 0xe2416540f78706 0xe3e1c784548597) (w 0x11121c1c3830945 0xd6400b44458716 0x11562598394802f 0xe7c24d83ad0d35)))) (q (q (q (w 0x51404080d308ae 0xac00e86510d5a 0x12e41ca44a38206 0xac251878a8ae3) (w 0x48c090819b0216 0x128c3c8457f999e 0x42c015857f0c3a 0x333c09181210336)) (q (w 0xb7416b80068aff 0x66c08584a28b2b 0x1e2a251c1230242 0x16c44cf459f92e2) (w 0x24c22d2cccf0b47 0xbfc2d2805f012a 0x2dca04acccf060a 0x169402f8095007a))) (q (q (w 0xc4204acccf060a 0x20843ab809505be 0x333c18282ff041a 0x21c2d787f2812b) (w 0xc843e089470bc7 0x76c2d48c89012a 0x40c32885a503fe 0x333c2bf830505fe)) (q (w 0x19442d88862812b 0x17be4b48c888b4b 0x40c04a85a50d7d 0x256015859f01c2) (w 0x191419083610f81 0x8d41838ccf0ca2 0x1f042f786be86c3 0x94e127825104a6))))) (q (q (q (q (w 0x19440ed85e31325 0xac2cf80e10206 0xd8412987568b4b 0x2542d2820d060e) (w 0x15fc18282ff0206 0x8ac1824095999e 0x1f02129cccf0afe 0x129c65986bf04be)) (q (w 0x191411a825303b6 0xc1c07081030ca2 0x25434d8abf0eae 0xc1417f820d003a) (w 0x333c015859f0afe 0x10446d880a884a7 0x1ec3f986bf10a2 0x14402f8993010e))) (q (q (w 0x76c4cf8ad10006 0x38423c81030ca2 0xbfc10687e31042 0x1a6c5078ccf060a) (w 0xac2cf857f012a 0x3092106c253003a 0x112c10684890b66 0x193404a869b0bce)) (q (w 0xac2cf801d01c2 0x191445e82fe812b 0x8362bf8ccf0206 0x40c2d5834d0fd9) (w 0x1874015859f01c2 0x83411f8c89012a 0x83604a861d0f76 0x2a4208803d0761)))) (q (q (q (w 0x136c2d7845310a2 0x97c56e80870fda 0x15c028805f001a 0x267c19183210006) (w 0x194410682ff060a 0x11e46678103003a 0x205c015859f0afe 0x88404a861d0fae)) (q (w 0xf43fb86b8807b 0x167c07080950c3a 0xf608186510056 0x1fb2028c6511a9e) (w 0x112c32685b31bce 0x1a6c411801d0bce 0x25430e80e100a2 0xf40ed802b0b3e))) (q (q (w 0x1a8c1cf403d8ca2 0x17c4cf4051803a 0x333c00e89bf060a 0x167c66784a300a2) (w 0x33a4015803d0102 0x1f543128794807b 0x25607080b480a3 0x2a54151821b1991)) (q (w 0x23c40f48577186a 0x1a6c2258095093a 0x17c445a88e10bca 0x746728cd511da) (w 0x312a04ac03d0056 0xc0a05ac32f0656 0x2f0426683f1181a 0x1a6c2ba80b50c7e)))))) (q (q (q (q (q (w 0x23b42f888f103d2 0x40e04a803d003a 0x83631f84cd05fd 0x2f02081c49d0205) (w 0x2d41c8863f07e2 0x94e2f885790aee 0xf404a85f10419 0xb8c654420d803a)) (q (w 0x40c476820d016a 0xac00e864d0896 0x21f404a8479007a 0x18fa04ac03d003a) (w 0x1ec20740b5816a 0xb5c0bc84a08207 0x2040b6803c841b 0xae00e802b012a))) (q (q (w 0xad201ec1810a5d 0x34c4c9416d80fa 0x36e06d84a68607 0xd8619388db1a09) (w 0x128e382865b0e01 0x341a253c6091589 0x1e722bac5211446 0x1c622bcc8110c3e)) (q (w 0x2a222bfc7210c12 0x11b436d45a58c12 0x1d1c2f2446d8fd6 0x3bc07681a48bc7) (w 0x157e2f9855e8bdf 0x17de6808d650dad 0x23220f0c1e10271 0x2b54207417982f2)))) (q (q (q (w 0xb7c6bd45f99076 0x183c16f825c8c1f 0x183e57786b684bb 0x179a310c0d91325) (w 0x1e0a22dc45b0516 0x1c6a315c8091626 0x3641a64635954a 0x280410d80f48c6f)) (q (w 0x2daa32ac8ed1932 0x203209dc14d0276 0x25f436f46639686 0x99c167802e8cdb) (w 0xd4e16783528d13 0x182c3d0469584ce 0x86c50046998eee 0xda436b421b9932))) (q (q (w 0x1c9412386a08e33 0x12dc603473d8e22 0x1c6638c87828e87 0xffa3a2cbe70e35) (w 0x21c3f743ff8832 0x39406247618e4a 0x1bb418c87a8818b 0x163c53546ed920e)) (q (w 0x16ec20c8d0c8ecb 0x253426d47818b7e 0xf6c6c247dd89b2 0x1e2407087208fd3) (w 0x1ddc311878e9083 0x21560ad8bee908b 0x69242ec5d50699 0x1dbc51d486396a2))))) (q (q (q (q (w 0x12d46c88a3f1a62 0x28c27688f1098e 0x333c2bd84dd003a 0x2cc16780808edf) (w 0x25dc2a58b7e8167 0x13e4457897690cf 0x333c2f880a30b92 0xd023b7c01d0ede)) (q (w 0x6bc5ff88db05c2 0x13e44bb88670362 0x742f885c909da 0x2cc22b867890cf) (w 0xe2426e8747142e 0x82443383850056 0x742768a3f03be 0x1a6c10541df9a62))) (q (q (w 0x23c4146857708ba 0x6a40ef84c705aa 0x74433876f0056 0x13e41a041df89f2) (w 0x7468982df0413 0x16a3b7c6391646 0x16e25a80b30982 0xe360a681430719)) (q (w 0xe3402d835f0d99 0xf243b7833f0672 0x191426383c10982 0x219c1c484dd0ca2) (w 0x364202dc1df060e 0xe36328864506be 0x1be43d981690d65 0xe340a6814302d6)))) (q (q (q (w 0xf2c1e1830709da 0x344c19c833f11e2 0x2c8c2f8805b03d2 0x7443383890c72) (w 0x10643d7405b83be 0x16c66741438f7a 0x1f8c30f879680b7 0x77e20c87a482d7)) (q (w 0xe36354861f0d7d 0xb4c43885490681 0xac49c80f505be 0x230400e8c990436) (w 0x210202dcccf00b6 0x12142408b0b1786 0x137a1e4c48109ce 0xf2e28e8521082e))) (q (q (w 0x1c8a20bc11f1805 0x121639282070a6e 0x225226fc0730dc9 0x152617684e790ee) (w 0x295230fc7150e3e 0x1962159c2b3087e 0x21dc0fd4639803a 0x1946063892483f7)) (q (w 0x11165ef84430889 0x140c21d89f51285 0x26ac21984448877 0x1c42222cacf180a) (w 0x1c342f482cf183e 0x1b94390860b0c32 0x1ca42578b990a1e 0x225427584e909de)))))))) (q (q (q (q (q (q (w 0x137438a871f09da 0xa54394476f8c9a 0x13742bb88f10c32 0xa56391864d0c8e) (w 0x22a43b384df0e51 0x1c4426e87150e3e 0x130414a44df859e 0x15fc463872309be)) (q (w 0x31ca14ac7250ede 0x23e44a484df898a 0x13b4546476f829a 0xa9615281089083) (w 0x140c37d86f31151 0x21ee0708aca90cf 0x7a243ec5771151 0x54c3d6487f8be2))) (q (q (w 0x57435348918de6 0x21fc68948978ef2 0x1c940a98700915f 0x2c441eb88629163) (w 0x17ec45f8123008e 0x16745b684ff035e 0x19041088301158e 0x11aa023c4ed065e)) (q (w 0x11e1978047160e 0x2ec227fcceb0f79 0x17445b04863800a 0xc0414184a0916f) (w 0xfe457e42ff85fe 0x74141802a917b 0x23561db85be919f 0x21fc62482a31a25)))) (q (q (q (w 0x197431642a39932 0x32644e183408c5b 0x1e0a1a0cb1d0436 0x115c4ff48d799ee) (w 0xa8e10d82a291b3 0x1ada46ec321191d 0x5940b486db09ce 0x20920b2c8150fa6)) (q (w 0x5a641185ab0eb6 0x13740b444e79052 0x1bf427688290632 0x20a40b282f682d3) (w 0x59627786fd09da 0x2094445814d06bd 0x1bf41eb831902ca 0x13bc27588951052))) (q (q (w 0xd2c40a87d309da 0x1c920b2c35b00ce 0xd2e3de86bb02ba 0x1ee244bc8970e19) (w 0x239e30488df8b5e 0x1ec616787b1059e 0x18e247cc2cf13a9 0x1ec403383f915d2)) (q (w 0x364432c48ff859e 0x19c1fc8ae906ba 0x1ec63d888ff059e 0x23fe16783f90be9) (w 0x248400e82cf0be9 0x17d61fc835d0b5e 0x240e35d807b0e49 0x24163d0853d1051))))) (q (q (q (q (w 0x241e0598d390c12 0x1e74406853d1021 0x17d402d88fe9217 0x24660028c1a91ff) (w 0x171a492c4b1083d 0x40c35b82ed0476 0x76c0fa823f02ca 0x34dc3d088150b66)) (q (w 0x2ba4304857f1a72 0x1ec432c80b307f2 0xb3c03385af0012 0x17d402d83f915d2) (w 0x23fa081c5ab124a 0xb54685423b9242 0x16bc24e841f0166 0x213416780670a42))) (q (q (w 0x107a2e3c5af0b56 0x21342e385f500d2 0x16bc2d582cf00ce 0x171e1fc835c80d3) (w 0x2cc0778457136d 0x1a430488810b8e 0x16c1ae801c80d3 0xfe457480690cb2)) (q (w 0x26d2034c2cf00ce 0x220440a8b5b10a2 0xeac247801d117a 0x19c004841f01de) (w 0x1a404785af059e 0x34e211dc5af0476 0x16bc2d588ff1686 0xd7c11a8c708beb)))) (q (q (q (w 0x1bc5a283e706c6 0xabc0038b5b10a2 0x3bc247835d040a 0xb4c11d85f5083e) (w 0xc1fc8ae90592 0x16ac16780670012 0x2722034c0690442 0x19c1fc8ae9003a)) (q (w 0x3bc4db8457059e 0x40c03485af1012 0xfe457485b303b6 0x1fd430488fe80df) (w 0x40c034880900de 0x16cc1fc8ae903b6 0x2d1435540698b5e 0x14841ea84130846))) (q (q (w 0x1ecc2d587bd00ce 0x107c5ad849d0206 0x1ec400482cf0f6e 0xb5447c406980d2) (w 0x72034c10300d2 0x3342037c05b0b8e 0x1bea081c0670cba 0x2fb43db820582a6)) (q (w 0x21dc299852f13c6 0x2524259820f029a 0x81438f423b96d6 0x3ac11d42058f6e) (w 0x2daa11dc2cf1292 0xb3c107894910ee 0x8145b58013112a 0x252400982ed059e)))))) (q (q (q (q (w 0xb3c1078b6b040a 0x123e0a98696855f 0x2418f45c78f62 0x171c007831e8beb) (w 0x25245b582af0bea 0x8ec1678205041e 0xabe247889e8477 0x1bb2247c8771bfd)) (q (w 0x14ba2e3c3071b96 0x1c92212c531084a 0x29d449745f591f6 0x2ec1da471f8826) (w 0x182c0aa87208f63 0x1fd634d8bba8f6f 0x1fd2426c4b10a65 0x2ec431487788ae))) (q (q (w 0x115c34d826b0bce 0x181c012860d0102 0xf72440c2ab05ce 0x279421e88bd889e) (w 0x12ac45e443d8962 0x195c1ee48bd870e 0x1bf43db85ca8caf 0xf544148d6d1696)) (q (w 0x127425a8b5b151e 0x2054173888110ee 0xaac30680810fa6 0x182c4048607004a) (w 0x1edc25887f48f6f 0x94306808108ae 0x1ede15582e70c0e 0x2274345853d113d)))) (q (q (q (w 0x21de2d887b68feb 0x220619983370021 0x2d6c1c8855f0925 0x227624e891e8abf) (w 0x99a222c17f0889 0x12e02587538ea6 0x7ac31c48f9803a 0xb1231cc753004a)) (q (w 0xf5a106c325041a 0x128247dc52f1442 0x229441a48ff85b2 0x20740f5865b101e) (w 0x62440749258fbe 0x24c603d886c9257 0x1e3c3a98ce30e4d 0xb8406786e1059e))) (q (w 0x7cc44a49378ee6 0x24c20f9cbab09d6 0xb3c3c787730ea6 0x2492067c727019e) (w 0x20c432c81eb1256 0x16ac00e8753004a 0x24dc3f880cf0d7a 0x19f)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8486204891527316242454),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,657604719695413264),(11,1012658830855564870146263875615),(12,515043509127709532471063355532),(14,1982587),(17,1094477526070321287),(18,16241320050),(21,1458299),(23,16912924735),(25,62870636635062723996123271),(30,1013430876934512797),(31,941344690761965702),(32,435805674616520401644369838214),(33,12885426239),(35,1139534413333717165),(37,133049497895026),(39,3407841001077535926276414782881841),(40,12483256387),(45,1523835),(50,53199119357152700186869899),(51,1572993),(52,13893034119),(55,13893034107),(57,4612194984015327404061),(58,1012654900665982928595003260938),(63,355820107844632593),(64,14362787926),(65,53330676514847),(72,76171255940843682668413128),(74,11946385495),(77,113261375783055),(78,117659959230615),(81,16980517057),(88,1094507213153034318),(89,14362820694),(90,9335151504415446753448),(91,954879131560116373),(98,64987511238522682488291475),(100,64383048328715367900954771),(103,1089977224373616665),(104,995394484165582994),(109,3209945155602215018513),(113,824242854582894678),(122,1026919683100868776),(123,16980287676),(126,138550948356126),(127,9335061423075171188769),(129,70926017052769),(131,8523422700980447428758),(134,4612194978516896579613),(135,120959836577949),(137,76472970819346635488239761),(147,1139528917520498842),(148,310374242490502703344517289643383903584392),(149,2287607951916737445905),(150,516155),(151,105561304514622),(152,100066296062006),(153,4169401057656271274009),(157,67707963330606158870315041),(160,41874576557865098696580131602163679366),(161,8855365002463449587776),(162,279240771163602966),(163,279240771163602958),(164,279240771163570190),(165,279240221072211982),(177,85772108693537),(178,8486515705325432610863),(180,69521536658083674416005185),(181,138551552852091),(182,2914851293618390671377),(184,123155504037921),(185,117657945956491),(188,869290946961055897),(201,549504033309073455),(203,2028404386284037923462673126735878),(204,194621209362531),(205,1134987379708313723),(206,9298167925027515932703),(207,873796743799586950),(208,124804368777350),(209,14315123789751604543522),(210,873793445264703622),(212,139104328581301),(217,107214464712872),(220,9298023808193931911324),(223,130304208887976),(224,10847144912192706764806),(226,1974335),(227,16241319991),(229,4564057201006207573502769092558993),(231,70126220951342823417364654),(232,126456052433063),(233,126455515504777),(234,1080966727188471920),(235,1099010265910542536),(236,1621361293842251815),(237,11677450286),(239,8855274878243026100282),(240,5111711971772808855189187672096916),(241,4501487493026295537711),(244,16376332457),(245,133049564938337),(247,132506251698290),(248,1026935627563204762),(249,1085492869622939808),(253,68917073689722418116108433),(256,68916704772860842274644103),(257,4543774792309250191215954465226887),(258,125906967560225),(259,516126),(260,76472712416300919709663404),(261,139104530219218),(262,8412584595154512593049),(263,105563586428961),(267,1139513522277195949),(269,139104530170029),(270,16175079553),(271,8117513191789357686798),(273,8412728721890614984864),(278,8929305125891811532982),(279,8486470650642897944723),(280,9335151513211942437019),(283,68917073748276362379264157),(285,932345738648887327),(289,72846193360510444545245341),(290,76472970819354333076275345),(294,63225878470678),(297,5132051339011417727331982628110523),(302,123156644954145),(305,576527829425643582),(306,1035946125621125267),(307,1572927),(309,8966135548799832473746),(311,562982392705753130),(312,139102986395829),(313,8486470663288824971398),(316,508942496047685664),(317,14362001441),(318,138554572636289),(324,1094498968694874259),(326,837769598330101906),(327,1089973376620331187),(328,1089971177462849682),(329,62871780292669494613074056),(330,8966198607443301163038),(331,508960090381090833),(332,1139544862250991793),(335,102816284008587),(336,9335147007962644963507),(337,139104530170072),(338,7969808679346279465096),(340,123314123386405015691821122),(343,58034195383254618657267743),(345,8412728714191080497297),(346,265729972281516046),(352,72846193360507697175789762),(354,869297543829495962),(355,14765670539),(357,118210990121095),(358,8892357587951122882713),(365,125355869692057),(372,304567404733485990960005644319),(373,941321049181347888),(374,8412728728487013326993),(375,475423986523432632772171399199),(376,76472970819339486380662938),(379,4612194960922563051549),(381,355825057190502431),(383,73450656126184428645122202),(385,680069384403935246),(388,113262248255635),(391,8412557571358597644445),(392,76169411027718040785748122),(393,1089998668676251814),(394,123617277192009961460531234),(395,4722659249833927499793),(397,134704335896755),(398,139103321989277),(399,8412728721340187746449),(416,76473524226179593093439644),(417,1099011914909302966),(419,9298086840439994327101),(421,1080969473349779489),(422,355810211233259542),(423,68917073725758364242411677),(424,4612167936026263920666),(425,12953534527),(426,4353679326865904680982),(427,247715573772009494),(430,133603213631566),(432,9334921798841533825192),(436,292764214429425678),(447,14499591248083033849922),(449,1035949424760234190),(454,1135009370343432208),(455,8966198610192349454549),(458,133605160050823),(459,1008912432088178718),(462,131949784834078),(463,133605831139506),(468,1040450275608486038),(471,1035941177416278150),(472,1035945575462789254),(474,851282596369686674),(483,508942495175229478),(484,69520835506119555154632786),(485,8275540068722560238990303989088288),(486,133605831139509),(489,1486246156249423882),(491,1026944424662892738),(494,8486475169637500305608),(495,1080943078694838302),(505,66800826302568819349110920),(507,8966135551548611543186),(509,508960089509019718),(510,1135040162575392984),(511,508960089508986894),(512,355825057190371342),(513,8597218685024632193230),(514,1139540461520175292),(515,14094540954),(516,7600896270783201271822),(517,4612194960923368357905),(518,133605428469966),(519,216198623455862798),(523,8412728714192892461213),(527,972895730905047175),(528,1080981022584717456),(530,68917073743772762751893657),(531,990907379225952402),(532,1008908577555210283),(533,594280135930730812713012420802),(534,8855401027965893673072),(538,70376663965755),(539,4612235521360111829052),(541,5132056289260196125301374752891025),(542,4929222290307938822878600227307714),(546,8412728725738234290321),(547,76473487328184548854448332),(554,1094498418938814599),(557,1094498968694907027),(559,8929188015255713890442),(561,133605831123154),(562,139101778436253),(565,1094478076094898346),(566,569514683359254693258908262431),(568,1139543760994689229),(569,1135039061318180942),(570,576529479699882046),(571,8929070908473007734847),(573,4390725957743834423310),(575,4390716941745265041422),(576,531473140380483654),(577,396364601467912214),(578,131949784907806),(579,563017031550378046),(580,531472590289027094),(581,4722659249284238778385),(583,68917073725751215135072401),(586,76472970774313388866068634),(591,968389930576674995),(592,8412584595705812050080),(593,1135039057962737692),(594,123314123386405014953541657),(595,569517102465515749647137300512),(596,123709823836320),(598,118211795427475),(603,8412692696941886718105),(605,463901001544753174),(607,1026940025743884441),(615,8154397743114857177230),(616,8522904704549994856480),(623,1013423726350508177),(626,15235293356),(627,9298194954870208561212),(638,1080966173405634672),(639,594269252609549336162911911983),(642,9335079443521531822237),(643,12885901430),(645,391843406298734606),(646,508960090113040416),(647,73450766964290252902662348),(648,73148867559786021519491186),(649,65289927304997658653024402),(650,15101255875),(652,6641602578033477296143),(653,7453178230496528367648),(654,576514084792107040),(655,576514084792041504),(656,576514084523606048),(657,8412728729038246043848),(658,111605799575566),(660,837769589873303595),(661,1040450275608535247),(666,1008905284121591904),(667,563014832191529022),(669,123709554950301),(670,4612194960923368480800),(671,16242229475),(672,1982691),(673,125906967773336),(674,123154966519841),(676,1026944423118971025),(683,626466576398653790503398137870),(684,851243555451494426),(685,4353895526037841174575),(686,1908963),(687,601708682971461245429666611394),(691,133603213631635),(695,292768064666468384),(696,133605092434055),(697,14497276099),(698,41875022679252493524460950886373900320),(700,1135030263882932320),(702,14497112150),(703,126458199466014),(704,8855486620552029077654),(705,70126220951342823417389230),(707,8188166211),(710,8117049331472428130346),(714,1026926829456531591),(716,133605092581515),(719,138550679920694),(721,1040434330206421130),(722,69520318826149255135592495),(723,73753367300031638767517890),(732,1013431422394007576),(736,8117535783463901823170),(737,995348849868939296),(738,105563384447030),(739,76171292577585963893006397),(740,16376553667),(741,563003285641101341),(742,15906513073),(745,76169041687462014273978397),(746,117659959230487),(747,1085473625283199030),(748,8929070911221921120426),(749,9335133486167572938946),(753,1099011913835561111),(757,810742502202212376),(758,98967590600810),(759,7932973750639742083210),(762,72542633289584446112251921),(763,1008892088638775327),(764,72543150100206415264432159),(767,76473598022154291630325941),(768,3947895998188437757966),(775,1035927979517992976),(776,990907380769865931),(779,508932599234945041),(783,123705326968862),(784,2029353534884803715086),(788,9297667978736748068894),(789,69521499588911708538404926),(790,4612235521360850067548),(793,1040449725315375251),(794,138553498542110),(795,2914833287466285522969),(796,16241279073),(798,67078128672830),(804,1013430876867133593),(807,76473524199155795634692248),(808,56826413324833400894414988),(809,963884132261257331),(810,76473524235190092762087592),(811,8486475169637500330190),(812,70376932425790),(815,113262248444051),(817,8855446014478036361248),(818,1139544312495177900),(819,34760565381070958293868591),(820,846779546028318867),(821,3187043),(822,72541157518562490558332959),(823,1026919682631098536),(824,14942313105852063088706),(825,120960171851915),(826,3350823),(827,138546787516518),(828,8412710711340798935190),(829,80273610948675),(830,80273610948638),(831,1035908187906162790),(832,576496490391003165),(833,599232499111764944048062873734),(834,68917073743773313179074713),(836,2064447),(837,1080944184179867760),(839,282281160218219458583758716934),(842,1523775),(843,702641815480746012),(844,1035930181091385402),(845,1884387),(847,9335142475223409205418),(849,1859759),(850,1499199),(854,391843406298734618),(856,2398355969803246813198),(858,810742502202146832),(866,684627416971264024),(874,8855405529915917942896),(883,508960089509019662),(884,563003285641371677),(886,1135009371148263485),(891,9335133469124001595504),(899,927840490828922958),(900,76473450448213247899893954),(901,139104395558942),(908,67706561197861988341112846),(910,8486430115490425069607),(911,8855428065509931876433),(917,138554707157193),(918,106994436554917855330123818),(920,819735405792378934),(921,837749804301860922),(923,563012083009781840),(924,391845605254864921),(925,3579024168757156331537),(926,1080969473349263390),(927,9039467613147485446204),(928,963869287847886934),(929,4624921765511848427887129443590280),(930,1008919572671488015),(931,12483715223),(933,114912791191690),(934,8412728726838752960706),(936,107212048482320),(937,16241279039),(938,508960090381475872),(939,1135006073687965820),(941,563012083009683516),(944,1080977167783157775),(945,123615100291544634567647238),(946,8744265651027836411951),(947,8412728729037172129949),(948,133605830877331),(949,102816485294234),(950,819754099772031030),(951,8301967183855749701665),(952,549472143847800858),(954,133605831155925),(960,623994322949643617549666754608),(973,76171255940832136789590160),(984,851282596369686679),(987,126451823632439),(999,133605831188693),(1006,1089988771125084306),(1012,1026934527917006987),(1018,5111761489372904341708802294669344),(1019,2287607951916737413137),(1024,65289410557456870878118033),(1026,1859783),(1051,133605160050886),(1052,594278925122996459962341048334),(1053,1080969473349263407),(1054,1026942225639678146),(1055,2287612463763440263185),(1056,139103321858221),(1057,783720353071489158),(1058,1089973376619864118),(1059,436897547735801887),(1060,12483674158),(1061,292751570045681678),(1062,123709488234656),(1063,1026940026280878283),(1064,8412670175645416308881),(1065,1094493471136932041),(1066,3579060206901097914393),(1067,8855301932278463569979),(1068,8265006119717513207839),(1069,1035946125956661367),(1070,64684246648816068347559967),(1071,98412129607711),(1072,837765191424000014),(1073,8966153565948462940307),(1074,8965991420966902775942),(1075,1139534415615557660),(1076,118211527385238),(1077,1089987120515678387),(1078,2287643980713756401678),(1079,65289927304997659861065879),(1080,102266796662930),(1081,139104596893867),(1082,508950193299922958),(1083,96215253868599),(1084,76472675527300427052957836),(1085,391843406231584782),(1086,76473155313820517300674754),(1087,139104530137257),(1088,8412584596254762442899),(1089,1085491219751624864),(1090,9335079445720152088721),(1091,963850593868234838),(1092,4722659249834732945440),(1093,1085491219751575712),(1094,8892357580805304238225),(1095,4169428061659701960721),(1096,878307490922766367),(1097,120960373448861),(1098,1026944424931295426),(1099,864791193677381665),(1100,73450656270313361891721410),(1101,86322065752122),(1102,977343248056188945),(1103,864771402066083904),(1104,1008886590141939808),(1105,8412728729037776216258),(1106,9335079445721024839840),(1107,644062579161038879),(1108,9335079445721964413122),(1109,1139534413736288416),(1110,139102114128026),(1111,9335147001365306704044),(1112,1080949679992610849),(1113,8412728724089973891266),(1114,133603750527158),(1115,1135039611745673331),(1116,118761685377159),(1117,107214867234971),(1118,1094501167718375630),(1119,1802435),(1120,16980418780),(1121,869283245211238416),(1122,963875885588340800),(1123,117659958960158),(1124,869290946961080477),(1125,1139516820342284448),(1126,1040432131183337622),(1127,12550840443),(1128,1135040162104877170),(1129,9298028294199628144764),(1130,4722875438561174822960),(1131,8264961052936457420826),(1132,133605092352135),(1133,16980418748),(1134,1094480824873951386),(1135,113812339212352),(1136,16309330098),(1137,1139516821147631770),(1138,118761685704851),(1139,932350683968626752),(1140,14430003350),(1141,1089988770453708864),(1142,139104530219186),(1143,517970585956311087),(1144,139104530268376),(1145,1085473624679514269),(1146,1135039057694302232),(1147,516151),(1148,16241393778),(1149,68917073743765615859204241),(1150,481917598943272974),(1151,1026926830530420896),(1152,1035933479626268736),(1153,1080943082922696719),(1154,623991299897157257984005759008),(1155,5111761500860208601406340132626464),(1156,122408351372412926619615298),(1157,623994323613987603633131610144),(1158,1089974476467519658),(1159,806203161198420015),(1160,8744666513181148037259),(1161,7564079388915934544008),(1162,599232499111764944048062873743),(1163,116560246309013),(1164,8929061901823173116039),(1165,16309330130),(1166,1139544312495177905),(1167,508960090112655377),(1168,133056343752823),(1169,1035930179346415643),(1171,846779546229653676),(1172,8264988119618695200826),(1174,10335445067),(1175,1080987069696835665),(1176,18740379557561637011660817),(1177,1089988771125354635),(1178,120958292803731),(1179,1089977224373616719),(1180,139102986346675),(1182,481918149437243418),(1183,7969930299079226892424),(1184,123158188081185),(1188,105563586494497),(1192,977343248056573984),(1193,9298167931629888307354),(1194,806209208646557718),(1196,4353895506245625176086),(1197,8486511180284925698087),(1198,9335147001364232749195),(1200,9039454100151123853362),(1201,138553498493024),(1202,950361788171845811),(1203,123155772473377),(1204,508942496047554577),(1206,1139531665762648237),(1207,626470203914108515179959017666),(1210,4169243409676597600270),(1211,1139536064882999490),(1212,9335079437474352136386),(1213,463901001410535438),(1214,531454995955179545),(1215,70376462540859),(1216,138554573062273),(1217,8855365002466603425834),(1218,1049465171377447046),(1222,752166013118111794),(1224,139102986403949),(1225,211686776753012750),(1226,126456051982423),(1227,1597594),(1228,4353823448651587272729),(1230,1085491220020134095),(1231,842270998531358858),(1232,557135888315051691075982991500),(1233,1139544860908855483),(1234,1080959577744744497),(1235,1080969475564880044),(1236,12483256435),(1237,8412728726839155589314),(1238,7084252354570109820987),(1239,15369773271),(1240,68727396507707),(1241,7084387452663326171179),(1243,968389382498336903),(1244,972895730905194646),(1245,1013428127551529110),(1246,1035947225669755014),(1247,133605092835482),(1248,563012083009585200),(1249,1139544311555645623),(1250,118211594215559),(1251,115462546604170),(1253,131956428775454),(1254,977351494393888800),(1255,878307482668359705),(1256,564568668109027016408521334934),(1257,963853886832238615),(1258,123158188458017),(1259,927841582420713487),(1260,8486326530506415587462),(1261,123709488234653),(1262,106115020226720),(1265,68917073721255861844885649),(1266,8892357587952331268290),(1267,1135040162575352020),(1268,1094477526070509718),(1269,123709555318944),(1271,1094477526070542490),(1272,869297544030929050),(1274,123709823721632),(1275,139103322054816),(1276,139104060407869),(1277,8265069139324829958166),(1280,139104530301148),(1284,531454995955179542),(1285,133605160050838),(1287,133605831123098),(1288,70376932425787),(1290,67624327675936),(1292,139104597319868),(1293,851278746333962378),(1294,3210012709596625584153),(1295,1094498968359362743),(1296,1013430876196315281),(1297,563017031550246974),(1298,562985691509030944),(1299,123709488251030),(1301,4353868498943659786262),(1302,1139513521673158810),(1303,4612194984014522097711),(1304,563012083009732682),(1305,1135040157205880856),(1306,8412728726838417309849),(1308,2914864804417272758289),(1311,123157785567328),(1312,76473561164710336272146626),(1313,1013430876330262673),(1314,1099011914909311159),(1315,436892599530545169),(1316,2914864804417272725521),(1317,64684873973262700233023570),(1318,16241320023),(1319,1089941486755831870),(1320,1008906376451637281),(1321,67706967134359789363265632),(1323,819738705199775883),(1324,3210012709596625575950),(1325,12215238719),(1326,68916778523802839649763462),(1327,76472970819346635488239769),(1328,105561304514607),(1332,1013428676904624273),(1333,4169450602749730758703),(1334,9335079445721091948704),(1335,819708462119526429),(1336,125909115338785),(1338,123709823836368),(1339,1139544311488585915),(1340,15906521293),(1341,73148498597835664926703678),(1342,3947868970543292342289),(1343,130307229155533),(1344,1008923974476578905),(1345,819708462119526425),(1346,133605830877365),(1347,1094478076094660755),(1349,580990743364321294),(1351,9335147001365374099650),(1352,247715023881977881),(1353,9298239976027773534337),(1355,133604757135541),(1357,7637771781922016583734),(1358,1026923531660058796),(1360,1035941176207663182),(1361,115462278439051),(1363,9298086840441269624910),(1364,1040450275608510671),(1365,436899747295928349),(1366,1040449725516931207),(1367,8302007727250063229073),(1368,4722803380417381130272),(1369,3578947591070816616470),(1370,126456051982442),(1371,576527828351696951),(1372,73450582312183234219262006),(1373,508942495712141344),(1374,8892357563211104788625),(1375,133605830910133),(1376,1094477526070411414),(1377,460557218231325088671806513174),(1378,69521130672060028032958496),(1380,1094507216106168533),(1382,106114416058422),(1383,123708816728209),(1385,8412728721889943888029),(1386,113259361722383),(1389,1139540462862344379),(1392,1035926881885814886),(1394,133605764030669),(1395,9335147008512937844936),(1396,639039),(1397,1080990366620901488),(1398,7969961757748177854478),(1400,8855364996965891448886),(1402,1089970077414260850),(1403,576523981403381822),(1404,3800277003555106447374),(1405,1135039062525976672),(1406,70376932425806),(1407,864790096045736000),(1408,139104328622261),(1409,1085473625619144864),(1410,8929215041255417430220),(1412,563003285104230429),(1414,35968753227335446456164366),(1415,1139544862251253964),(1416,76473413554722350896316610),(1418,15369650290),(1419,9335115476167109968066),(1420,698105774689484831),(1421,76472859994756559324725422),(1426,123158188392481),(1428,1139516821147566234),(1431,1040450275608019079),(1434,1089992070465749194),(1438,14765211723),(1439,1139544861982433421),(1441,62126769430560),(1443,576523981403512894),(1444,139103322169552),(1445,1026942224498704541),(1447,76472122120488911333630093),(1450,8929061901822569136274),(1451,72846193360509896266252482),(1452,127008023060630),(1453,1026940026482163906),(1454,1040450275608289415),(1455,62266542601536204991356950),(1456,1135040163179331785),(1457,8892393620597372199057),(1458,968374537145409671),(1459,1080966175620202523),(1460,1103514961828012178),(1461,123158188490785),(1464,8854941606371297329178),(1465,1026931779137937562),(1467,134154915815625),(1468,7158178969948368552070),(1470,1139516821147631786),(1471,134156727894231),(1472,927847080649941007),(1475,98967590600734),(1476,837768498281513018),(1477,819754099772031039),(1479,1094500068206264470),(1480,990907380434223279),(1482,824256600088977543),(1486,12550840490),(1492,133605092892873),(1493,8892357587952868016288),(1494,1094498968695095446),(1495,8301958174457740894356),(1497,6715407572583371096198),(1499,120960373604556),(1500,125357278986375),(1502,1974499),(1504,139104530301116),(1506,1139544862250991788),(1508,1139513522210095274),(1509,139104328523955),(1510,549472143847866394),(1512,1022384192871030826),(1516,6494042137350181625991),(1517,7969961829223346929810),(1518,788210208870621214),(1519,8412728724089973784721),(1522,120959836332171),(1525,932325396946477086),(1526,123709890822174),(1527,3210089279036695240729),(1528,12953419806),(1530,139100771664029),(1531,292759816382890001),(1533,4722875449006535221265),(1539,65289927079803932852248712),(1540,1139543211641249949),(1541,8412728729038313152706),(1543,1008925627905581208),(1544,1135030261869674529),(1547,292760367212609550),(1548,576496490122706976),(1552,68009493840759113550798906),(1554,9298194954321929101383),(1561,995357646566055968),(1565,103366643605651),(1566,12953436223),(1568,846779545893945483),(1570,4612194984014454849553),(1571,864791744574881936),(1572,1876184),(1573,124806650757288),(1574,8412557571359201657000),(1575,1026919682631073959),(1578,9335142478522279706794),(1581,4722659249834464370713),(1583,9335142478522279706799),(1584,76472675437228434505547921),(1585,76472970648196653763477643),(1587,68723839295520),(1589,8412728725739174166722),(1593,1013428677307007121),(1594,7859033637662647066764),(1595,68917073725751215135105169),(1596,8412728714190879137937),(1597,4612194960923368349713),(1598,62870046285209169762017416),(1599,698125016478736434),(1604,138554572234864),(1606,1080977166776803358),(1608,963870935705862278),(1609,4612235490020875804698),(1612,139104530170044),(1614,68917073743771113484451993),(1615,1080977168656080974),(1617,265742616665235481),(1618,508942496181911584),(1619,68917073743777711762563266),(1621,126458199982199),(1622,549472143847866410),(1623,1139514620849135674),(1624,4501523500931586908202),(1625,4722659249833994739744),(1627,1080962878159519856),(1628,515043810768819082324989821067),(1630,7084391982655930638369),(1632,360331405596942367),(1634,126456051982451),(1635,6862891410292029530143),(1639,16912957563),(1641,1139535513248047272),(1642,12483256350),(1643,927843781712404495),(1646,1035951071812313184),(1647,23878572599384038466363409),(1648,106114483200145),(1651,1080966172666880043),(1652,16912441374),(1654,126451824091242),(1655,9298023790048297885727),(1656,9297996781647895527547),(1658,869297544030847121),(1661,83569393803297),(1662,1035927980054863896),(1663,54408192786748712834834463),(1664,85772108308513),(1668,1135033564296872055),(1670,1135039061318017102),(1672,70376932425775),(1673,9335147001362890719400),(1674,16173744174),(1676,680079280008585230),(1679,1135009369000632363),(1682,1080990362393010288),(1684,1089997567486255182),(1685,1135033558257033331),(1687,131956832059439),(1689,9297969755651815989363),(1690,117655731068958),(1692,1080990368768385136),(1693,1035945572509343772),(1696,76171181937668210926411808),(1697,97318457401482),(1699,4612235521361185693788),(1700,138548666654744),(1702,4612194984014454841361),(1704,1134992876326101017),(1705,1080949682677350433),(1706,265729422391451670),(1707,68917073689727917956006041),(1708,13087752348),(1709,4169428079254035374094),(1710,9297996744808886403130),(1712,16980418785),(1713,7158178974346951868550),(1716,8855473062466562695215),(1717,869297544030929053),(1718,133605428486346),(1721,3947959048583220944927),(1722,680086977596620831),(1723,8486322008206566809616),(1726,4543774792309250173201555955736712),(1729,8929174493463661822102),(1735,1080966725309087856),(1739,7084207325725359611937),(1742,1035933474257379361),(1743,62870636635067122243977356),(1747,9298023790046486437952),(1750,133605830647955),(1751,783720353943920781),(1754,8966144558747664728211),(1756,626471413208700860254316232860),(1757,8966158069546815512711),(1758,120960037904523),(1759,1135030265225158734),(1760,698092029250625550),(1763,990910129817370828),(1765,1094478076094898315),(1773,4353895502396998934550),(1775,64684246648806721492082702),(1786,2914878323462559227926),(1787,65425304322080),(1789,2914864803867114258449)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577926 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x7ac4078a5f11a1 0x207406786e111f2 0x33e49b87f10fbe 0x136a35ecb3d0dcd) (w 0x23e2292cdc10a4a 0x33e067877380ce 0xb3c47c8c5f11a1 0x4bc31c880f019e)) (q (w 0x1fc63a98025003a 0x7ae0f588d1101d 0x209e06785b1104d 0x1092025c1eb0095) (w 0x28c0334925830e 0x7e4023869e9257 0x209e2a98826926f 0x316a0f5c1eb0cb1))) (q (q (w 0x18f249dc35b00ce 0x101231ec753004a 0x2bd44e08835066a 0x95c12782491062) (w 0x8d42e6863d0f7e 0x20b400e80cf0fbe 0x317c067424f8826 0x1b846aa87a684af)) (q (w 0x95c2e6c7030e4e 0x1b8406c88f911a2 0x203c0c081870e4e 0x2bd212bc2ab0c72) (w 0x33c4ee88cb05be 0x1d4c012825703d6 0x94097824f003a 0x23e2067c01d0ea6)))) (q (q (q (w 0x93e31c880f03de 0x14b445484871069 0x1d4c01287df103a 0x33c00e8639101e) (w 0x7aa12bc24f1062 0x943ef881d1152 0x7431c880f0ea6 0x12e00e804a83d7)) (q (w 0x12c41eb84710a21 0x1f7c40e81890096 0x14c412b824f104e 0x18e440780cf03d6) (w 0x743a98025025e 0x12e0c38d56804b 0x1c9c06c87f10b99 0x19c17086e10302))) (q (q (w 0x27dc31c880f11f2 0x203c01288f911a2 0xb3c3b940258c72 0x1862012c0250f1e) (w 0x18bc2f487370ada 0x164430e835b00ce 0x16c43ae40cf8632 0x55c3fb412f859e)) (q (w 0x227a0f5c0430d56 0x93e16780ef01da 0x1b2212bc23f1ae5 0x1962238c8f70d4a) (w 0x113c32b44879466 0x113e4ce852d16ae 0x29d45ab844d0cad 0x144625886d10db2))))) (q (q (q (q (w 0x1b4c2d6834d0d8d 0x12c450580d3029a 0x148c5b0888b0d86 0x16ac25886d90a22) (w 0x1b6438485118b52 0x155a2e6c4b10da2 0x1b442e04557889a 0x173427d899d0716)) (q (w 0x9227dc4b10a22 0x21f44784511937e 0x2ea444a45c18546 0x18e6281852e8b9b) (w 0x12c40a6853b1291 0x9403384348c7b 0x16c453e86c68d4b 0x13ec36f82470d86))) (q (q (w 0x111434e86dd0d9a 0x1342370c6d10db2 0x18f437086c10616 0x1b7c35286030db6) (w 0x94366847109f6 0x1b642e046a58d96 0x1b8625886a50da2 0x8fc3708a250dc5)) (q (w 0x1b2c36685b10d8e 0x1b1e27d86df0c7a 0x1a6c5058747073d 0x1a9635286c70962) (w 0x13ec36f875b0db9 0x16e2363c6e309ba 0x1b3437186c70632 0x1b642ab45b989da)))) (q (q (q (w 0x11a458745578da2 0x21c0ed85b10cae 0x10fc21c86d30aae 0x1b4436c843317be) (w 0x104c361847109f6 0x10fe25885b90a5a 0x104c5fd83311321 0x14b4297869d0316)) (q (w 0x16e43668067087e 0x12c427d86df0d4a 0x111406786c0887f 0x13ec36f86d10db2) (w 0x104c21f86e30d9a 0x1b7425885b90a5a 0x33c5fd869c819f 0x13ec36f86dd0b22))) (q (q (w 0x104c37186cd00ce 0x12c42dc843f0a5a 0x22ac5ce8360819f 0x10fe19388ff05be) (w 0x2b6c3278a7f0459 0x1b6421f84ed059e 0x8b606784fb0962 0xb3c36481c7090d)) (q (w 0x8b4371865b08e2 0x71e06784fb0dbe 0x282c5ed83671875 0x33c16784b108ae) (w 0x33d42f5443f838e 0x10ac2e6879b05b2 0x10fc29989eb05be 0x13ec25886d10db2)))))) (q (q (q (q (q (w 0x2922116c22d019e 0xe3a21fc07d15da 0x195a243c8b30b5e 0x2b94287455788ae) (w 0x71c24384210aae 0x8b4297852d0312 0x13ec25886d10db2 0x337c36141c7819e)) (q (w 0x5340c486c10d3a 0x1734116c52f007a 0x11c425886d10db2 0x1b4c0e386cb019e) (w 0x11c4258822c890f 0x71c36580cf0da6 0xfac276879a845b 0x155c53488948aaf))) (q (q (w 0x1b4436c8487045a 0x8b627d80cf0962 0x1b0434e816d0d85 0x14cc569814d0312) (w 0x1b4436c86d3045a 0x71c36580cf0962 0x324c27686e282db 0xb3c364802504ee)) (q (w 0x1b0c088852d00b6 0x1b4456986c10962 0x71c36580cf0db2 0x17c434d8342845b) (w 0x19621a1c2cf0b82 0x1b8c32d85af19fa 0x1b4436c822d0686 0x11c427d86df0962)))) (q (q (q (w 0x71c02d80cf059e 0x9dc649422d82da 0x25bc1c786e3004a 0x22cc02d82cf0d92) (w 0xf436086c30222 0x13ec0b6822d0856 0x33c25886d90da2 0x22cc29581c70d96)) (q (w 0x1b4436c816d045a 0x32ac32c416d8962 0x11c61ad8a60845b 0x21e2243ccfb0dad) (w 0x2d6c28744fb89f2 0x92279c4f709e6 0x28c36f439f873e 0xb64366452b8cc2))) (q (q (w 0x33fc1b545b9890e 0x1b0c2dc814d05be 0x16e636b84870d9a 0xcdc19982df0bd5) (w 0x340424386cd0b72 0x14ac37143338dae 0x1f43bf44878cba 0xc9c332452b8d4e)) (q (w 0x133410545b98b5a 0x17744d1464f9932 0x193c4f84665899a 0xc9c35185b903f2) (w 0x1e0a2dcc2cf18be 0xadc327c78d0cc2 0x740408a4d0cb2 0x16e452d88e304da))))) (q (q (q (q (w 0xb8405182cf0baa 0x121e24386d68d4b 0x1b0632786ad1395 0x76a363c66116e1) (w 0x193a36cca5b13f6 0x1b6432c82cf0d8e 0x2045268a5b0baa 0x53400e85b90146)) (q (w 0x6b417088db0942 0x1a7c352810b064e 0xd5c38d45b9859e 0x175432c864f0d8e) (w 0x2ba41678081149a 0x1a9408585b907f2 0x12840a6801d0146 0x1a7c0d682e111b6))) (q (q (w 0x2b6c2768327059e 0x6b6167869f0422 0xdaa250c5f110e5 0x85e19382cf042e) (w 0x18622dcca770359 0x236c2788253139a 0x1a6c36085c909ba 0x3264332820b0be2)) (q (w 0x16e44f8810b0146 0x128417e8217029a 0xb3c0408327035a 0x27c40a6810b11ae) (w 0x6b42dc84a1042e 0xd820d6c2cf0102 0x2f142fe81ad05be 0x6b60518327035a)))) (q (q (q (w 0x85e36f80dd0f19 0x256c359807b1071 0x339c330842884a7 0x24d2214c8490146) (w 0x13b449c828d017e 0xbc437f44a18056 0x5240858111029a 0x52e40b87d70296)) (q (w 0x1ec3f681130d71 0x44e40b87d7010e 0x202a081c6610205 0xbc64158103043a) (w 0x12c42ec84ed0545 0xb3c19381ad0352 0x44c06c814a8b73 0x1e8c167878b0c96))) (q (q (w 0x16dc32d882f0b72 0x7b4081880b05e2 0xb8436e872300ce 0x197468f411380ce) (w 0x88403384290f3a 0x2cd20a5c11303ea 0x12c442783ed1402 0x27d429784210892)) (q (w 0x229453684ed11f6 0x19c3cb879f0146 0xd82178c11303ea 0x243414181e51082) (w 0xbc41938b7d06d6 0xbc60f68067059e 0x16a406e895915c1 0x191c58185eb0eda))))))) (q (q (q (q (q (q (w 0x131403382cf0c96 0x10a64aa82fc8843 0x192c323878d042e 0x10a22dbc067059e) (w 0x196c3c886e301ba 0x108454983230b6e 0x192c32384c505be 0xb3c2588081173a)) (q (w 0x10860f682f100ce 0x2b822dbc2df00cd 0xb3c16c876d0cce 0x7bc0338b0300ce) (w 0x17f416c87068bfb 0x2c0c08985b70b52 0x17f6210888300ce 0x14bc4458c490a45))) (q (q (w 0x19c16785fd0102 0x33d413e45238842 0x312421585cd0f36 0x15f429989eb0a5e) (w 0x10ae03382cf0102 0x1aea2fec3231525 0x1e32332c6bf0cb6 0x19c16787910cb6)) (q (w 0x191c4cc86e28ccf 0xb84333842b0c96 0x85c15b469f80ce 0xbf4136869f0cb6) (w 0xb7c549832305c2 0x148c215866705b2 0xb3c32586470842 0x85e17881ed00ce)))) (q (q (q (w 0x347c32d81f30f49 0xbc410b87970f3e 0x1d5a0f9c11303ea 0x85e16c85350cba) (w 0x19c58180a305be 0xdac48e85d885e3 0xbc44c083270352 0x19c16781f30296)) (q (w 0x157447841f383da 0x17241f88b5b0462 0x17642f88bc11932 0x6b459481a911b6) (w 0x19c1678981064e 0xbc62dc80668463 0xfc63f1865b0fb5 0x1b7c392890310d9))) (q (q (w 0x1b8a210c64b0cb6 0x192c21087291262 0x207a210c6650cce 0x1c92215c8190cb6) (w 0x2be2291c7290cb6 0x1ec41988290482 0x53417884208abb 0x7b41188189030e)) (q (w 0x1c3a178c1f300ce 0x62436586a91262 0xbc4294814b030e 0x7d403382cf0c96) (w 0xbc60f9814d0226 0x192c0a581891585 0x53408981f500ce 0x1974414442183e6))))) (q (q (q (q (w 0x61c0e345299012 0x191c1b38428838f 0x7b421080670c96 0x19742eb436783e6) (w 0x19c167821d0f06 0x19c17086e28843 0x197417086d68853 0x28c214c0670852)) (q (w 0x38404080d9038e 0x7cc178842106ce 0x1b2a0e3c067059e 0x3640e3814b030e) (w 0xbc4210806706ce 0x44e08981f503e6 0x18d20a5c21d05e1 0x19c08982f10146))) (q (q (w 0x121c03341138296 0x40e081880a8297 0xb3c3c1865d0f21 0x98410b41c780ce) (w 0x19c051806704b6 0x85e11a8a8a83e7 0x5b20f9c21d03e5 0x192c41f425b81b2)) (q (w 0x964332852304c3 0x44c11a806704fa 0x2c6a142f183e6 0xa640d485d916d2) (w 0xa6648e8067059e 0x247414c81a9051d 0x7cc1108067059e 0x2f4410541f385e2)))) (q (q (q (w 0x6fc11888710186 0xa6c3228bc10b1e 0x19c16f82cf0206 0x21cc30a84968207) (w 0x6b462a83611876 0x40c147829110d6 0x44c167892b05be 0x289a081c0670536)) (q (w 0xa4443581ad1876 0xa6c03382cf051e 0x6fc2dc83428523 0x32645e085c90a4e) (w 0x19b20dfc2df0be2 0x19a130c2610482 0x17440f788db037e 0xdac14d81030522))) (q (q (w 0x1992081c1f300ce 0x874333852304c2 0x19c32381870312 0x71c323897c83df) (w 0x7bc170814b0c6a 0x40c03381f306d6 0x8a2081c11304da 0x5b42ea41f38c96)) (q (w 0x61c4c9826181b2 0x199c03382cf029a 0x5444c942918a46 0x13144d042998cca) (w 0x209214dcaaf17be 0x2202178c8290cb6 0x30c16f84a31236 0x19c16783b50532)))))) (q (q (q (q (q (w 0x27c02042998a46 0xa64002800b05c2 0xc8c10c83b50522 0x204070827d034e) (w 0x199c1108067059e 0x16bc2398523010e 0x17742b086188083 0xa462588a270932)) (q (w 0x2a4c14883230f61 0xa7403382cf05be 0xb7c2fe40418082 0x19c1678041051e) (w 0x3841aa4041853a 0x9f2148ca270102 0xa4214cc0670646 0xa641da80bb0186))) (q (q (w 0x148c02082f1037a 0x19c16786470cce 0x3d2020c10304da 0xa3c061891b05be) (w 0xa3e1938339076a 0xa7403382cf0082 0x40c03383650206 0x13b426b4041843a)) (q (w 0x21c2d58dbe8523 0x36421442998c6a 0x9b42d485290976 0x24ac31a8041038e) (w 0xa3c4c043438082 0xa3e14e8067059e 0x10608180410686 0x32c2081ccb10049)))) (q (q (q (w 0xa6411443438c8a 0x71c2d48529037a 0x71e10e81130c96 0x920f9c11303e5) (w 0x28c0e3421d8bce 0x44c10b41c780ce 0xa6627688be842f 0x238a1aac8990049)) (q (w 0x2c6c03343678216 0x2c441dc81ce876b 0x329c53f85b5088e 0x185430985410a5a) (w 0x190415381bf01ee 0x236c2768a191ab2 0xed4033831d06d6 0x8840e38041076b))) (q (q (w 0x53431089ca8843 0x19c16781c70c9e 0x1084170836b0296 0x19843ce442180ce) (w 0x198437c44298f4a 0x85c21044478e02 0x20bc32d882a8843 0x7cc1568148890f)) (q (w 0xdac0a6852303de 0x10843338981042e 0x71c08980670c96 0x7ce16f8cb683df) (w 0x19c156c3230642 0x9dc13a868e8643 0x6ec0ca83210f4a 0xf443ec8667037a))))) (q (q (q (q (w 0x32b415687a484eb 0x19142c5858904ea 0x121c183811300ce 0xc8213ac1c708e6) (w 0x12439642ad838e 0x68c0cb82770cd6 0x1e941378771195a 0x20cc13a8597055a)) (q (w 0xc1c08986450fb2 0x654243842b03de 0xbc42d781bb036e 0x25d40e38667037a) (w 0x71c33281130c96 0x23ec274829a8093 0xb7c13e81af0432 0x19c0248189042e))) (q (q (w 0x71c4c083f103de 0x126089864b0452 0x65665b86610a69 0x23b4081419785be) (w 0x16dc5c48cd30eda 0x10408982cf0c8a 0xcd419c8327060e 0x12603381ef0092)) (q (w 0x40e332807b0a45 0x40c58085190d69 0x1240e380670312 0xc1c1a141a38b6e) (w 0x9438388a511b6 0x312c5c388ed010e 0xd845c4876d0366 0x44c03382cf1602)))) (q (q (q (w 0x16dc02481c70082 0x44e0e3827d0346 0xdac17084330395 0x21c0c4825908e6) (w 0x69c03385230206 0xce411083b48207 0x44c081804100ce 0x40c42081c70092)) (q (w 0x40e02481c70226 0x1ec35986611205 0x97c0ca41139396 0x24a20d1c06704b2) (w 0x3641ab810b0222 0x60c0be814b088e 0xb3c327836b029a 0xce40cb41a780ce))) (q (q (w 0x68c4e58041034e 0x260458080490226 0x65e0e3810300ce 0x2604033833903e5) (w 0x1e941b38356834f 0x60c0a588ef01b2 0x940d3836b029a 0x16bc34d882511da)) (q (w 0x68c0cb86610fde 0x1044e580870226 0x2c04167864f0092 0x19c0e381031302) (w 0x29b412288fa8083 0x139447640498312 0x1e9432d87a88207 0x65e25883dc8227)))))))) (q (q (q (q (q (q (q (w 0x274a0d1c37b0702 0x236c0df41a784b6 0x6de03382d90146 0x192c02085b303b5) (w 0x22e401382328377 0x2e44434845901e2 0x8442968391160a 0x3dc32086150b42)) (q (w 0x6dc14c84ed1432 0xb8416788cb0492 0x1040ed81bb11b6 0x1362013c0670c96) (w 0x3c422f84ed13a2 0x344c2fd8615024a 0xd845e2800d0022 0xb3c0dd80271772))) (q (q (w 0x2c0446d82e105be 0x9e033831d0146 0xb840a58ca30851 0xb3c05180270c9e) (w 0x7e411840f780ce 0x496325804103b6 0x13e410d824d0049 0x49421480f7088e)) (q (w 0x654170814b01b2 0xb3c013864f1602 0x9e03380a305be 0x3de03380a31396) (w 0x1c8429c89611432 0x1c8c32386450b62 0x9449b870f04ee 0x76c465870d036e)))) (q (q (q (w 0x9c07b864b0082 0x2e1a07bc067059e 0x9c05182df0352 0x356a013c0f700ce) (w 0xd9401340f780fa 0x264119412580ce 0x313c00680070092 0x16cc27688c10cde)) (q (w 0x494325804103b6 0x9c19a83390366 0x26603382df00ce 0xce408185590049) (w 0x9c04c80a3051e 0x4444e5410380ce 0x26405184470206 0x26603380270676))) (q (q (w 0xcd419c82df0ed9 0x19c01382cf0132 0xce416f8b888133 0x9c1938099066a) (w 0x16b4291802780ce 0x266325804103b6 0x40e32580411a29 0xc8c2518ca30225)) (q (w 0xb8413e88f51192 0x192c02081db06d6 0x40c333809900ce 0x37ec2394113804e) (w 0x192c02081db0b66 0x2640c381a711ea 0x44c0c486650cce 0x9c081898100ce))))) (q (q (q (q (w 0x9c124827c8133 0x76c03380990206 0x1964013c64b0082 0xac432801c8083) (w 0x92033c00b000a 0x1314247409990c6 0x8143d68103829a 0x44e5b58949041e)) (q (w 0x252410782050205 0x123a092cb6b0207 0x2244247414b8966 0x814107894916d6) (w 0x1c542474187829a 0x83c102814d030e 0x7ea0c3cb6b1292 0x53438a819597be))) (q (q (w 0x61c25e820f040a 0x6520d3c94916d6 0x61c25e81a71122 0x25241078205029a) (w 0x18743f6418796d6 0x69e1a681958fe6 0x30940d9c61d1045 0x17da0dbc1950732)) (q (w 0x6ee0a688591192 0x2ada0dfc0270459 0x5bc2fa41c7804e 0x1c4439486a10e1e) (w 0x56434e41cb8d86 0x57436141ef8d42 0x2c220b7c1ef02de 0xd4441141ef82aa)))) (q (q (q (w 0x25e44148aa30f42 0xf6c1c38815089a 0x25dc58841f38fa6 0x202439081ef1052) (w 0xec420884130866 0x1f4c1c3838b03e6 0xf6c0458003102a 0x7be2d981db0b56)) (q (w 0x1fec31288f1149d 0x23c449941f3804e 0x1fac1ed81f30f42 0xd4409187a083e7) (w 0x7cc37e882912a6 0x261441185b303b6 0xc1d88385137a 0x1bf40f788510822))) (q (q (w 0x22c1ed87d3102a 0x5a43dc41f38fd6 0x26f40f98a69194e 0x214420880030762) (w 0x1f4c40a86fd03de 0x5a63f5808b07b6 0x1afa0f7c0270869 0x21c3e241f39382)) (q (w 0x9c57e42118e2a 0x8b622b8024842f 0x92118c27f0049 0x178401242458506) (w 0x96e2f28024849b 0x1502137c8650049 0x177c01242758ba2 0x9f6013836284ef)))))) (q (q (q (q (q (w 0x147213fc0270a41 0x17c40124283804e 0xa6e2298024851f 0x92156c45d0049) (w 0x9c2de42f18bba 0xc8601385ba863b 0x147a191c0270c5d 0x9c3184335804e)) (q (w 0xa1e14380248673 0x921a1c5f30049 0x9c1af428b8516 0xd7e01385be86a3) (w 0x23aa1b1c0271111 0x174429f43658ba2 0xe662e889e686cf 0x921daca1f0049))) (q (q (w 0x9c55843d1941e 0x1086500802487e3 0x92214c9e90049 0x2b94012442b952e) (w 0x111e5648024886b 0x92229c0271421 0x20dc01244578f9e 0x11ce547802488bb)) (q (w 0x92243c5d10e55 0x9c4bf44a395ce 0x12f63ba80248977 0x92272c8530049) (w 0x174434143f787ee 0xf361e6802489d3 0x9228cc5d116a9 0x9c60c451d9386)))) (q (q (q (w 0x148655f80248a3f 0x2452245c0270915 0x2ae401245238ba2 0xff62e883fc8a53) (w 0x2d1a29ccbad0049 0x2a1c012453f804e 0x156647680248a83 0x922b0c02715ed)) (q (w 0x2dfc0124395872a 0x162e4ae80248b13 0x9223bc5d108ed 0x11ac0124597948a) (w 0x16de5e0802488d7 0x92135c26b0049 0x2ea401245998b32 0x16ee5c780248b73))) (q (q (w 0x922decc990049 0x9c18b45bf950a 0x175e0138cb2862f 0x34a22ecc5d11241) (w 0x9c68845dd8ba2 0xe3e1c780248bbf 0x92144c2890049 0x9c28d45e18ed2)) (q (w 0x17962e88d828a37 0x922f3cdb50049 0x36ec01245f19b5a 0x103620680248be7) (w 0x922facd6d0049 0x143c01245fb9b96 0x17f645a80248a1f 0xc4a048c5d10121))))) (q (q (q (q (w 0x27bc01243138ba2 0x117e2e8845e8c27 0x92310c5d11219 0x1724012420b8416) (w 0x18be47880248b93 0x92318c0270d01 0x9c13142a18542 0x11d6013847484c7)) (q (w 0x18d62e8802714f5 0x19162e88027149d 0x921aec35d0049 0x9c2ba40b18162) (w 0x191e56080248aeb 0x9200ec5d10039 0x159c01245718ae2 0x8e01180248acf))) (q (q (w 0x92325c8e10049 0x17443ee446388c6 0xa5614a80248c9f 0x9210dc21b0049) (w 0x19540124659915e 0xbfe17f80248cab 0x9232dc5d11089 0x9c1e5465d90fe)) (q (w 0x18ae013862a8797 0x1e0222dc45b0049 0x9c46a4661804e 0x171e2e38024804f) (w 0x92332c8dd0049 0x10f4012455f8abe 0x199e2e88918887b 0x922f1c5e30049)))) (q (q (q (w 0xa8c012445588aa 0x19ae50580248547 0x921a0c3410049 0x2364012466d917a) (w 0x113e22780248d03 0x922e6c5cd0049 0x17442ab45c18b82 0x9627980248aaf)) (q (w 0x1eca279c8570f49 0x180c02045d19216 0x10a347cae10d07 0xc02021c0410692) (w 0x1021a4c54116f2 0x181c0204541803a 0x1a9666280408d3f 0x32359c22d138d))) (q (q (w 0x17fa360c2510496 0x6c4320863f0b36 0x1e8c29f87a08b37 0x17fe26e82828a7f) (w 0x1b1e37f81550e45 0x149c36cc2830f05 0x4c40a6849d09ba 0x1b860d682668a4f)) (q (w 0x99c19382df08ed 0x1ddc293827108ef 0xba096c689025a 0x1e1c5ad402f8dc2) (w 0x221435342718efa 0x12c432280808a4f 0xbe01786948dc3 0x12c4017801d0dc1))))))) (q (q (q (q (q (q (w 0x1b2417087788d2b 0xcd2370c15b02c2 0x8b430846f989ba 0x338456646118bea) (w 0x1c0e27c86ea8dff 0x13b43c1416782ce 0x1e0a0b3c6c902ce 0x1e1c0aa81510a4e)) (q (w 0x1c0c0b3870d0efa 0x1e0c370870c82cf 0x149e3be8787110a 0x1b24375814f0e19) (w 0x10ec31f46e18a4e 0x1e0c3bc8acf0676 0x1b84386815b02b2 0x1df43c385270d92))) (q (q (w 0x2eba21dc167029a 0x1e0c2978a35020a 0x55c0af833b0d92 0x1df43c3870d112e) (w 0x10ec3538167029a 0x1bac0a8870c82cf 0x59e21d86a702ce 0x1a9a19dca6f0f05)) (q (w 0x544364878305da 0x1e1c386814f02aa 0x1baa176c6eb0efa 0x20f4247433b8676) (w 0x1a9c0a6877d0f0e 0x7ec0a786c902a2 0x544353878705da 0x1bac386814f0d92)))) (q (q (q (w 0x7ee0a6833b0efa 0x5343be87870565 0xcee52882ed83f6 0x7ec19d86ff0ef1) (w 0x57c64e87828677 0xcdc09f80710e1a 0x5343be8787159a 0x1c619d86a703f6)) (q (w 0x91c09fc9c10f15 0xb34298878d0826 0x1c43bc81750f06 0x1e440a6877d0f0e) (w 0xcec35381fb02ce 0x5d4277878280e3 0xcec35381fb0ef2 0x90409f417580e2))) (q (q (w 0x1e3456681790eb2 0x5d40fd81670f22 0x4fe209833b0d4e 0x53409f88f31599) (w 0x1c3209fc17503f6 0x12a0b3c78302be 0x5d409f81670a02 0x7ec3be878700e2)) (q (w 0x14ea038c33b0d4e 0x1c340af8783029a 0x41419d86a703f6 0x534298407180e2) (w 0x1a9c0ab870c820b 0x4fe17680710d92 0x1b2409f8a830f05 0x5fc63b407180e2))))) (q (q (q (q (w 0x1df40bf82b2827f 0xfe410b41678f0e 0x4c40c0826682eb 0x5e600e86a50263) (w 0x16a43c682471949 0xf43bc81fb80e2 0x4c40b384ef0d4e 0x29220bcc1790d2a)) (q (w 0x31ec38642178baa 0x1e340b386a705db 0x2b4c3a6834e866f 0x29d40df433b8302) (w 0xcdc3c8850312de 0x1e1c2d7833b0ef2 0x16c3bb81310efa 0x16f41838968837f))) (q (q (w 0x1c3417687910a06 0xbb60b386a702f2 0x14bc26284b1042d 0x604353813100e2) (w 0x1c340b382ed0ef2 0x1e340df84ef0efe 0xb346ef41bf8eee 0x4c4038877d0f0e)) (q (w 0x1c340b3852b037e 0x2d5c223844e85db 0xbb419bc4b109de 0x6fc0bc877d0f0e) (w 0x1d9a0dfc1bf0b56 0xbb6212834f0986 0x6fc3be8787082d 0x1dfc19b8216869f)))) (q (q (q (w 0x1c34038877d0f0e 0x5ec0b386a70262 0xcde2d58179069e 0x12c40fd838f194d) (w 0x2fda0fdc77d0f0e 0x1d6427781fb0baa 0x5e4098870d0b66 0x6043bc81670d4e)) (q (w 0x60619b834f02f6 0x1c3403884b1087d 0x6043bf841d0262 0x59c35383370f1a) (w 0x5ec0c0877f042e 0x1c40b386a7069e 0xbfa098c1310e1a 0x32aa0b3c17d064a))) (q (q (w 0xa3c2c441818962 0x1834040860703f7 0x173a10bcbbd0556 0x84c58b857b1482) (w 0xa3c2db84f50b92 0xbfe2ce81af0436 0x10e10b80a30085 0x10a10bc44116c5)) (q (w 0x190a021c2ff003a 0x15ec10b42ff90ce 0xc942828c08864b 0x9fa19bc59d035e) (w 0x13b410d434f893a 0xe3e6ce88088437 0x240078d970f99 0x10ee0098742884b)))))) (q (q (q (q (q (w 0x110645081550d2d 0x1a7a223cd010e35 0xa4407f444f8c46 0x17c405d85ba81ff) (w 0x9c205dc3f7073e 0x2a2138c22d080e 0x106c3c686a7157a 0xcd41fbc7870832)) (q (w 0x144c111441b80e2 0x164029841b0f06 0x139439883bf0efe 0x16e4138839508ba) (w 0x1444203839109ba 0x8b43be83d109ae 0x2ec1cf828b079a 0x174a138c7870d36))) (q (q (w 0x1c444986eb03f6 0x12c43c1849d045a 0xf463c380bb08ba 0x101c5ad850f04e1) (w 0x1e1c116877d0b76 0x127425886d884e3 0x1c40918529072a 0x106e26e87870176)) (q (w 0x9c620d845704e1 0x1e0c1f483f707e1 0x12c442783910efe 0xeac00f849d097a) (w 0x14a43408395074e 0x17d426b83d10246 0xe7c1e680bb04e2 0x8b43c3877d00e2)))) (q (q (q (w 0xf46038814484e3 0x34c1e885b114b5 0x9c434d83ad0936 0x8b438684d70216) (w 0xf542b283ae87a3 0x96c1dd846f0722 0x2e405f849b0cd6 0x135c02e83d10e62)) (q (w 0x8b43c3877d0bea 0x302c36c425b84e2 0x1274038877d0f0e 0xce212dc25b09ba) (w 0x201422e433989ba 0x1e3212dc27104b6 0x9c63bf84190b52 0x1274038827f0b5e))) (q (q (w 0x10466286950f06 0x1f02096c12d003a 0x205a1ddc6ed135a 0xfc63ab83d18c3a) (w 0x20821fbc2cf1715 0xc1c186830b05fe 0xbfe2a785510712 0x1ad21c4c5b11029)) (q (w 0x8d411e85cf0886 0x15340d781ab0362 0x106e11f881b0a9e 0x2b8430489af0ff1) (w 0x34cc42f864a8887 0x1040d881af0356 0x99c3068d61170e 0x6c40d789af0e82))))) (q (q (q (q (w 0x158440b44578356 0x165c4d7874104ce 0x115c3c3854b0aa2 0x115e0d781ab0362) (w 0x15ba237c4ef1125 0x2bfc3cf82ff04ce 0x6ac22b81b1035e 0x16c41318ae085ff)) (q (w 0x33c417f841b03b6 0x26bc3a084571ac2 0x6bc0d881ab15fe 0x6c422142ff84ce) (w 0x16c4221c1af0356 0x110c02044578a0e 0x81417f444384ce 0x14c41758816840b))) (q (q (w 0x1d5c17f814d1036 0x99c0ed841b1ac2 0x6bc0d881ab15fe 0x110c2d4820509de) (w 0x35843ab83d108ae 0x8160d781b10356 0x127426e8aab0df5 0x16dc3178421195e)) (q (w 0x6ac57f854f0a9a 0x741028807035e 0x187441086250362 0x71c3a042eb902e) (w 0x6c42cb85890f0e 0x6bc2a881ab0a96 0x141a17fc2eb04ce 0x16a434743d185d6)))) (q (q (q (w 0x6ac17f82eb04ce 0xf42175c1b1035e 0x2c5217fcae10c06 0x106e0d8864b12ca) (w 0xbfa221c90f0c95 0x110c0d881ab035e 0x6c40d58aff061a 0x99c0ed879f035e)) (q (w 0xbac2d685a9102e 0x6bc0d881ab0eae 0x236c10488c085ff 0xbfc104c1af0362) (w 0xbac3cf42ff85ce 0x3bc33342eb85fe 0x312425c854285ff 0xe2630183888887))) (q (q (w 0x182422bc5890ff1 0x6ac2a8854b15c2 0xf441c481af0362 0x183422187f8891f) (w 0x16c424744438f0e 0x76c538853c891f 0x1e7c1048757091e 0x6bc0d881ab15fe)) (q (w 0xbac40d820504ce 0x8161028a708413 0x6c40d58b4315fd 0x814175881b035e) (w 0x110a102c26703b6 0x152c10283890b2e 0x8161e882090aa2 0xd843cf81ef0835))))))))) (q (q (q (q (q (q (q (q (w 0x6c40d78205059e 0x181c20d42098356 0x6ac0d883610412 0x8141678787035e) (w 0x6c40d781ab07e2 0xfdc10242098082 0x6ae0d881af0356 0x152c303860d08ad)) (q (w 0x81416787870aa2 0x6bc0d58208835f 0x22ec27788be8357 0x6c60bf853a835f) (w 0x22c102cd971141 0x1cf43144209964a 0x1bc02042eb8e4a 0x15fc1b0c3f915d2))) (q (q (w 0x3ce03480f28713 0xe22190c23f0641 0xf4622683898b5e 0xfc634d82bf0ab1) (w 0x123420f83db0cf9 0x72a1fbc389017a 0x72e167835d07e2 0x1c840e586030a0d)) (q (w 0x16ac075806f0b5e 0x72e1fc8389059e 0xfc604588510821 0x19f41e883f70396) (w 0xe24246841f0922 0x72e0d580bd06f6 0x2144217846903ad 0xdec2d584110b5e)))) (q (q (q (w 0x1ac436243898356 0xe2403c808b113e 0x2f406983f915d2 0x3ac246841f059e) (w 0x2ba40b7827c8713 0xb3c41d80eb07f2 0xf440f586cc87a3 0xe242d585b303b6)) (q (w 0xb3c06983f915d2 0x1b520f5c0eb0396 0x16cc2d581db1686 0x2ba444f86c502b2) (w 0x72c16780bd07f2 0xf6c075848d083e 0x98c33f41cb83d6 0x3cc05e80e701c6))) (q (q (w 0x2f403783f915d2 0xbb2071c5af0396 0x17409b40e78356 0x6ac1f8405380a6) (w 0x72c16a817280bb 0xa464840e381c6 0x38e0718491017a 0x15ba079c9030291)) (q (w 0x150414d41cb934a 0x132c1ea868483d7 0xbb60d5837b0822 0xbb445181010a5d) (w 0xa404e837b098a 0x38c05e80f90042 0x32ac0ba42ed8356 0x7cc4814389803a))))) (q (q (q (q (w 0x1020f9c14900f6 0x157435f43d199d2 0x208c447882a87e3 0x7cc1fbc78b0d72) (w 0x2c940ed883b07a2 0x106e015804083e7 0xeee1dd86ed0f25 0xbb404e82e11649)) (q (w 0x7ac428441f81c6 0x6ac1bd83f915d2 0x6ac2ca89a683d7 0x2f407c809d085f) (w 0x7ac05380ad042a 0x8400d814d083e 0x16cc2d580bd01f2 0x107e07185af1956))) (q (q (w 0x29c0568215085d 0x8400d809d03d6 0x16ac2d980bd01f2 0x6e07185af1956) (w 0x6a0f5c2190151 0x6e071809d0202 0x406178802b02e9 0x1e2c35c888f1045)) (q (w 0x5d430e86be82eb 0x2c3c0f980f30846 0x94c020802b05e2 0x132c1fc8ae903b6) (w 0x5d62d585b30b5e 0xac17886f9161d 0x104420981f30082 0x16bc1298cab02ea)))) (q (q (q (w 0xfe457485b303b6 0x40431d41758b56 0x104c1f683eb03e6 0xe240ba83d50822) (w 0x16ac2d983f915d2 0x167a080c5af1956 0x187443881ad07e2 0x4041fb80410056)) (q (w 0x2ba42d981db0b56 0x4062d78cab07f2 0x40438689590e41 0x76c655841f0036) (w 0x2ba417685b30b5e 0x8401480d307f2 0x6e07180bd01f2 0xa6387815b0d95))) (q (q (w 0xfe457485af0d49 0x6c116801d01c6 0x2f66a387288037 0x2fac0ed83df12f5) (w 0xfe457480790126 0x5340298b6a8127 0x3e63db869880a7 0x2ba4020860909cd)) (q (w 0x2c243e0410187f2 0x2c3a0bac6ef0f66 0x147c3e0421587ce 0x2aec3dd42198f22) (w 0xbb6644859f0c3a 0x216c65543899a82 0xfc60e3808087cf 0xac66789390519)))))) (q (q (q (q (q (w 0x8360d5820c851b 0xe4220fc1ab0889 0x6ac25b43918356 0x110e0d58976885f) (w 0x26aa222c1ab1165 0x6ac4f244578356 0xf5e0d583d688d3 0x32008c1ab0021)) (q (w 0x6ac003400d8356 0x12360d58b5a800f 0x20f2239c1ab08e5 0x6ac251448f8356) (w 0x12de0d58b4a8947 0x141225ec1ab097d 0x6ac0f844bf8356 0x3d60d580f483e3))) (q (q (w 0x41a261c1ab12f1 0x6ac5ef41078356 0x14060d58b5689cf 0x3132281c1ab1145) (w 0x6ac2c545058356 0x144e0d586788a0f 0x8da28fc1ab0b75 0x6ac63c42378356)) (q (w 0x14c60d5866e8a4f 0x2dca2a0c1ab13c5 0x6ac63145438356 0x15360d585e68a97) (w 0x143a24ac1ab0929 0x6ac44a450f8356 0x15460d587668a9f 0x223216dc1ab05b5)))) (q (q (q (w 0x6ac094455d8356 0xb060d582c08253 0xb32187c1ab061d 0x6ac18f42cd8356) (w 0x15960d58c6a863f 0x2a722c5c1ab10a1 0x6ac62745958356 0x16ee0d58a5c8b2f)) (q (w 0x1962100c1ab0401 0x6ac32a45c98356 0x105e0d584168b9f 0x1fa2159c1ab0565) (w 0x6ac2af45d38356 0x10f60d5843c8abf 0x23ea2f3c1ab1249 0x6ac5d546238356))) (q (q (w 0x17060d585c08c53 0x1522024c1ab0091 0x6ac1aa45498356 0x52e0d5814a86ab) (w 0x88a012c1ab0049 0x6ac2e642238356 0x90e0d582428b9b 0x1b02025c1ab0095)) (q (w 0x6ac09f46438356 0xcee0d5833a827f 0x10ea0b3c1ab02cd 0x6ac05d443b8356) (w 0x6ae0d58c0a8177 0xfc2325ca3f0081 0x337432543f191ee 0x16c4315464b859e))))) (q (q (q (q (w 0x18ae167878311ee 0x18ac00e81fb12c5 0x258c131462b8d46 0x192c3158081035a) (w 0x1e0c47b85b11012 0x1a6c1cf462b859e 0x8cc305898c8c97 0xbf45ee872104da)) (q (w 0x2fc40fc86690b62 0xb3c386820704aa 0x7e46b54207872e 0xe5c1b58bf1031a) (w 0x2c04394418d840e 0x8d41248c45170e 0x16b43928723031a 0x1c5c10386a105be))) (q (q (w 0x63638782e10b66 0x185c0ec85850081 0x164c1bf8691044e 0x118418e835f0a8e) (w 0x247c19a8241004e 0x1f1c44e83a8804f 0x9044bd850b0fa2 0x81c034877a840f)) (q (w 0x884050809b00f2 0x2d0c3d540218042 0xdc451887e11652 0x15447e879506ea) (w 0x9c01080971086 0x904050822106b2 0xac4020402180f2 0xcbc16980f4804f)))) (q (q (q (w 0x1dec18083050ed6 0x2ca43d5884b004e 0xd646e0402786b2 0x101c217850e812f) (w 0x1f44367849f024e 0x142c0de83690f8e 0x7446782870ef6 0x2ca401387ab0056)) (q (w 0x1e54113836d012e 0xd6411281ed11fa 0x9c51887e0804f 0x2122013c37506e2) (w 0x1441ba837103c6 0x6c1d440978f2a 0xdbc17d409b9552 0x156a050c7c306e2))) (q (q (w 0x1f44305837506de 0x16b42ad875e840f 0xdbc2d487d10c16 0xbec389422586ea) (w 0x1f0c120c37106de 0x1f0c2d782068493 0xfea103c75f0482 0x1f2a12ac37106de)) (q (w 0x16cc10342b187f6 0x1e5402d8452863b 0xdbc27682b086b3 0xa8401542b186e2) (w 0x1f5430e87e10562 0xc743e182250fb2 0x741ac88f70082 0x1f42112c8f70082))))))) (q (q (q (q (q (q (w 0x81c112860b0b62 0x17d41ea8248840f 0x1d7c1b684570356 0x19ec2a782c6844b) (w 0x89422e88e5074a 0xdb41168aad0b62 0x1f62112c2070ef6 0x13b42d487e11462)) (q (w 0x9263ea837506e2 0x1e54378830b06c5 0x1eac091811d030e 0xa86103877b059e) (w 0x136402f8613012d 0x14043ec823f0542 0xdb412482c70536 0x81c3bd82cf0f56))) (q (q (w 0x25a150c7d50ebe 0x21c01342b185ce 0x267c08f8713030e 0x1e541ae8287004f) (w 0xb3c3d5823f0562 0x1f543af82070ef6 0xe1c1aa42a18542 0xa843ec8501133a)) (q (w 0xdbc24042a186da 0x36f401342b186e6 0x8fc3ea835d050e 0x81c3bd82cf0f56) (w 0x78c3ca40278ebe 0x1d7c1ba8371004e 0x1f62013c64d0faa 0xac41eb80270b52)))) (q (q (q (w 0xdb412482a1093a 0x9e2d882250f8e 0x14742c780510b0d 0x28c43f084ed0842) (w 0x81c3bd837506e2 0x1f64013869b0faa 0x2c2028c5ad004f 0x81c3bd80970482)) (q (w 0x9c3ea80510ebe 0x1dec12a835c804f 0x14601387cb040e 0x1f0c3ea85b3012d) (w 0x9c3e5805104aa 0x14627885da804f 0x16ac013c0270fb1 0x21c2d6875e812f))) (q (q (w 0x9c1b8836f0802 0x9e04b87c30e26 0x1f443018041003a 0x1dec1678267004e) (w 0x2842d78027840e 0x16c43af40978e26 0x2eda013c027012e 0x35403a40978a12)) (q (w 0x84c1344075804e 0xb4c00340198032 0x2c61258bd88143 0x356226838309ad) (w 0x139a0f1c44d0721 0x11440644207889a 0x1aac0ab87108193 0x1b420b7c16f0d9a))))) (q (q (q (q (w 0x1092112c715139e 0x288422b42418026 0x204420f86be8493 0x1ca46a8815b02ae) (w 0x12e436f41578fc6 0x2f14153847684ab 0x714167862103f2 0xd4c61e8689064e)) (q (w 0x23dc12d802e838b 0x202017c1c5059e 0xbc13341338266 0x28616480a0805f) (w 0x1020e2c02f04c5 0x248c0a34263805e 0x11ec13f4267805e 0x221a134c02f0082))) (q (q (w 0x9bc294839f0bc2 0xe7c144819e8543 0x182c15080b304b6 0xada144c6090c06) (w 0x14145e442a1805e 0x12e404d42a7800e 0x5ec0f38c068563 0x23340ed42b78966)) (q (w 0x2a4431987610f1a 0x1e94380842d056a 0x2fc017872501f6 0x3ee08c810b0242) (w 0x24f2185c6ad0ffd 0x1e94085882b19ce 0x76c08c812109e6 0x18c43de431d805e)))) (q (q (q (w 0x4843d28725059e 0x102193c1190e02 0x2bac090835389fa 0x192a1aac02f064e) (w 0x1c94085830b017e 0xc2e1aa83270f1a 0x54440685490d75 0x1c043928d5302aa)) (q (w 0x4c08c830b02ab 0xc9e30383528617 0x2fe01780bf0835 0x1ffc07d82550cd5) (w 0xc2c05c80bf0c1a 0x1e34009811902aa 0xb3c3c68327059e 0x19aa05cc02f0242))) (q (q (w 0x16c418e40bf8972 0x41a05cc30b0172 0x3ee3ff84590daa 0x34e45758d250a99) (w 0x3ec3c641078172 0x2e400586070c0a 0x16bc4e340fb820e 0x41c05c800b055a)) (q (w 0x13bc40640fb81f6 0x41e392815502b6 0xbc02d80fb0081 0x8742d1869a8083) (w 0x104009800504de 0x10600580b9055a 0x203205cc02f0c89 0x1c940aa816108de)))))) (q (q (q (q (q (w 0xc2e00e826284ab 0x1c02020c04101f6 0x39428940fb856a 0xc9e6928262863b) (w 0xd4e3d2830d1275 0x39a0e3c02f038d 0xbc0a2417b82f6 0xd560728496828b)) (q (w 0x8a2113c02f044d 0xbc13e4229805e 0xd66017856e84fb 0x51a0a4c02f0291) (w 0xbc15c4147805e 0xd4601783508573 0x287215dc02f0575 0xbc39d4363805e))) (q (q (w 0xdae0178ab286d3 0x28e21b6c0270ce1 0xbc0ed436f805e 0xdc6013876283b7) (w 0x15821b9c02f14b1 0x9c4844375805e 0xe0e01784d086ff 0x5a1cbc0270949)) (q (w 0xbc0954017804e 0xea601785368257 0x11d2154c0270551 0xbc5114401805e) (w 0x108601786348837 0xf2a216c02f0ae9 0xbc2924027804e 0x5a601781688797)))) (q (q (q (w 0x37ea21fc02f087d 0xbc0794451805e 0x11d6017868281e7 0xf4223bc02f0d3d) (w 0xbc29f43d1805e 0x72e01781ca88f7 0x113a0f9c02f03e5 0xd340ed402f805e)) (q (w 0x120608f8612889f 0xc12252c0410d15 0x13462528d8f0b32 0x3c44f882dd196d) (w 0x9141458d8f0b32 0x91616784d1094a 0x914268cd8f0a3d 0x17d41f583f2848b))) (q (q (w 0xda435d81831226 0x1f6c22a842f101a 0x26dc3f783950d02 0x7e116849b003e) (w 0x1e3400f8a910dbd 0x51200fc245059e 0x1c040aa801f01a6 0x1c9408f810b0fb6)) (q (w 0x20340838282803f 0x3a426e81ab0dbe 0xe5428f84d7093a 0x1f6c122801f045a) (w 0x8b42ff84d6803f 0x41e0b08395093a 0x55614380ef0585 0x92c12883cd196d))))) (q (q (q (q (w 0x1d84101869b03b6 0x130c35d821f07d2 0x20cc1b484f50c22 0x1ba43f78393075a) (w 0x3a421789b70936 0x1c0454886df0596 0x1f6c083810b023e 0x1a04406801f0f7a)) (q (w 0x5543c68395093a 0x41e392822d138a 0x76c3b586431765 0x95452386bb069a) (w 0xf6c30987ef0e4a 0x34c2cc83cf00b2 0x363c268868b09b6 0x1ef43ed880d020e))) (q (q (w 0x41e020822d003e 0x184c14f81410691 0xd342cc805903b6 0xe54272868b0fde) (w 0x135c14881ab0a9e 0x54c02087db09b6 0x8b4083846f0e02 0x5120aac01f0f7a)) (q (w 0x54c0aa81838216 0x11bc380801f0f7a 0x1c94069822d020e 0x54e258866a803f) (w 0x3e200fc107003e 0x17dc22340f98556 0x5561678870820f 0xaea101c1a30ac9)))) (q (q (q (w 0xb3c1a0421f8c1a 0x90e1218628848b 0x10f2125c9950791 0x2e43ff42518862) (w 0xa4669c826284ab 0x5a46b4848b0d6d 0xfe43d087b90dfa 0x76c08e810b059e)) (q (w 0x2cc30485af0b66 0x98c11683f906ba 0x98a0b4c5ab00de 0x7143d043419a76) (w 0xd060598341056a 0xd041b4c57f04c5 0x239c1b04341830e 0xd741ed85110166))) (q (q (w 0x32e21d6c2cf07f2 0x15144ea82090b16 0x5340c385d309de 0xf26005800f0006) (w 0x16cc0ed890704c5 0x16ac288806f0b5e 0x13e416783ad0792 0xf6c26d829b09b2)) (q (w 0x18ba1f4c3f906ba 0x16bc1a043eb8786 0xd7403782cf00f2 0x2cfc03043f387f2) (w 0x8c46dc88731222 0x16bc2d989d90636 0xfe41ae82cf0006 0x16ac1ed84db01c6)))))))) (q (q (q (q (q (q (q (w 0xe141f4850907e6 0x136426d829b0a22 0x22c0e5406187b6 0x10442d783b081c7) (w 0x174c2d983bb01c6 0xc030850703e2 0x16ac28883f906ba 0x136c14d83ad0792)) (q (w 0x18616783db09b2 0x137403785af0201 0xfe41ae85110166 0x13b41d684ef0b8e) (w 0x1861ed84d900c2 0xb545e68c210315 0x13b426783bb0446 0x1bc167800f088a))) (q (q (w 0x2c08e84270216 0xe1c1c283f906ba 0x16bc34d821d04da 0x38e030816900aa) (w 0x1a6c071820b0a11 0x109c1c283870b5e 0x1840b4800b023a 0x1e92071c3f906ba)) (q (w 0x8741368bcd1aba 0x42c037869b0b56 0xeec005842709ba 0x5a41ed80e30986) (w 0xfe41ae82cf001e 0x1862d78061023a 0x180c2d789051a49 0x16ac030806f04c6)))) (q (q (q (w 0x237a071c5b303b6 0x1e4c3e089b10c06 0x16ac03080e30f7a 0xc7c4a440e3859e) (w 0x3c0718b6b041e 0x2e405940e3859e 0x40600d84e88173 0xf6c005800309b6)) (q (w 0x72e2d7816980c2 0x98a0b4c11d02d1 0x16bc0b441f18bb2 0x34aa071c0e30b66) (w 0x5a619382630eb6 0x5a60b48ced04c5 0xc1c18081fd0b29 0x276426e806f02d2))) (q (q (w 0x5a62d7801b0006 0x5a20fec9bb0a9d 0xf6c26c8aa30b56 0x16cc03080e30246) (w 0x1254246849881c7 0x2a8c45681270036 0xf6c00786530246 0x72c093c0e300c2)) (q (w 0x133c1e0849282d3 0x72e26684430742 0x16bc0e5810109a5 0xf6c005800f0006) (w 0x15409380e300c2 0x18403780b902d2 0x1b92030c5b3024e 0x38e388872905ee))))) (q (q (q (q (w 0x9b403d8d77043d 0x167c04a850b01c2 0x83c040826319d2 0x6c27684ef03fa) (w 0x16bc26d84d907ce 0x16cc0ed806107b6 0x100435f4101801e 0x3cc12983f70846)) (q (w 0x1842d783d103e6 0xf42079c5b303b6 0x3ce30680f301c2 0xf9c093c59f04c5) (w 0xf6c2d784db01e6 0xc2a079c10100c2 0x16bc2888169998a 0xf6c07980810397))) (q (q (w 0x3ce0808b2500c2 0x6c24a88690821 0x40626c84db08ce 0x193c4de89850c5d) (w 0x10441e083ea83e7 0x110c080864f03e6 0xc07984d90b5e 0x3ce1ed800b001e)) (q (w 0x3ca080ccc504c5 0xf9c18540f38b56 0xf6c26d80610b5e 0x26f4247841083e7) (w 0x76c129871a8463 0x75c1de861884a7 0xbc419a84130822 0x8c41298263012a)))) (q (q (q (w 0xc0f9822d0102 0x136426e85ab0b66 0x18400785af07ce 0x98a0ebc3db09b6) (w 0x13e4106831b999e 0x3cc0eb817112ce 0x1842d783e709b2 0x2020ebc3db09b6)) (q (w 0x7f4208804b1496 0xf9c0eb850309d6 0x13642d7844b0036 0x3c03083db09b6) (w 0x11dc03840f381e6 0x31cc149895283af 0xe142c584d90462 0x144400183b1077e))) (q (q (w 0x136c14d805d0b5e 0x3c1ed80f303e6 0x98c1768218841b 0x18c0be80a9046a) (w 0x5f60a68081132a 0x1424534838904c5 0x76c106814d02fa 0x2044ca85b30b56)) (q (w 0x162c26c823100c2 0xc1d883bf070a 0xa6c02e85af0a22 0xf6c07981f309b6) (w 0x1744c2862f001e 0x13642d7829b0462 0x3cc0f9851109b6 0x1761ed800f0006)))))) (q (q (q (q (q (w 0xe3407e815f0af1 0x183402b82c504c6 0x13ec03080710102 0x259c00580030412) (w 0x53402e804d0116 0x39c19d816e809b 0x53402e808b001e 0x13ac0254057809a)) (q (w 0x83c0b185e70a06 0x22c007804d00ae 0x181c185404d80ba 0xf6c026851100af) (w 0x49a026c06100e2 0x32ac040814901c2 0x1c34049872081cf 0x18400585ab01ce))) (q (q (w 0x16bc276804d00f2 0x7f2049c05d0ce6 0x19cc04984db0036 0x72a049c3db001e) (w 0x82073c06107b6 0x1a9c3c6878b0846 0x1c9414b86a08043 0x3cc453802081e7)) (q (w 0x76c2d585af04a6 0x13402e808b0b66 0x39c03080810126 0x861ed84d909ba) (w 0x98a026c9a904c5 0x13413584cd051a 0x8409180610016 0x2ec655400b8d36)))) (q (q (q (w 0x1a6c005805d998a 0x2e03080210246 0x863878cd508a5 0x98a005c5af0015) (w 0x34c0a4406180b6 0x24e11684d68117 0x27aa073c45b0175 0x5340ab86e30966)) (q (w 0x58446987c081e7 0x1afc0ad86e31822 0x1ca4079881102be 0x3f64698c1081e7) (w 0x1f8c07e85410095 0x2042025c0f3029a 0x1f046778161027e 0x1b8c21787290096))) (q (q (w 0x12e3f180f302ae 0x1f0440884ef0079 0x5440ae815f0e0a 0x1b8c217804b0d7e) (w 0x1ca43f180f302ae 0x1a6c13b8aac807b 0xd7c2aa82268097 0x3f6085814681e7)) (q (w 0x204435f87e30565 0x5340b0818702ba 0xd420a8c2cf0f82 0xd443e04157860e) (w 0x19da0bec307059e 0x98c40186091686 0xb3c3e087e30bde 0xa1c01585fb03b6))))) (q (q (q (q (w 0x5f416482d30eae 0x8a4043835c8397 0x7b40e58429036a 0x5f60ed817d08d6) (w 0x1d5c0fc815705f9 0x1f0414382c905a6 0x55e394817d059e 0x5460ab81510e51)) (q (w 0xdaa0abc36d0d25 0x3dc355417d8216 0x3de3dc87bd0e22 0x1b7a0e5c25703b5) (w 0x5840ac880d0a4e 0x1c943ed88b10696 0x26cc3dd41ed8f7a 0x1e4c0b0870e83e7))) (q (q (w 0x1ca40b087c083fb 0x82607082ba82c3 0x21c106c4190795 0x15cc25980f08433) (w 0x180c185422791d2 0x5ae0b582628463 0xe043048197110d 0x98a0cbc67f06f6)) (q (w 0x182c13142579956 0x6be0d7899684d7 0x35620b5c29902d5 0x166a13bc8bf09f2) (w 0x76a146c33d097e 0x8fc1af42938b62 0x3a401882a4852f 0xbb6663870e858b)))) (q (q (q (w 0x2fc20b3c11f02cd 0x34040b8831f99c2 0xc8e2f483228677 0xccc28b815b0675) (w 0x5b436b43338a2e 0xcee66e826282db 0x294a1a5c6070099 0x974199814d19c2)) (q (w 0x24009822684bb 0xb3c12e8227883e 0x89e167822684bb 0x96411382d90a69) (w 0x89e199825d04be 0x12bc22b8bed1441 0x29a45f642598e2a 0x153a12cc2590a5e))) (q (q (w 0x41c12c814f0de6 0x89c199816d029a 0x97e2578a6884bb 0x1bcc12e82490a5d) (w 0x97c0a68259029e 0xccc0b68227020e 0x5c42778162829f 0x53c0b884a9029e)) (q (w 0x12cc29d414f829a 0x53e170814e82db 0x150a113c6c71015 0x12e445c424987b2) (w 0x97607c826284b3 0x2b605683ef0149 0x27545b582cb096d 0x14ca12fc009029e))))))) (q (q (q (q (w 0x240a6825f0356 0x12e44ea4105820a 0x24fa0d5c105029e 0x1ac1c88007074e) (w 0x29a12fc00900da 0x424066825f04b2 0x3a401881ab058a 0x4144ea8b6b164a)) (q (w 0x1e72082c14f029a 0x107c0b741ab83fa 0x14ba12cc94903fb 0x2c9410784b30aa2) (w 0x240a7814d02de 0x252212fc105078a 0x97c01889d5083e 0x96212fc009029e))) (q (q (w 0x5b412cc009029e 0x344297416d829a 0x12cc152810902da 0x140a6825901d2) (w 0x27044a0400584be 0xfb42098641007a 0x7940038213046a 0xb2c1c880ad058a)) (q (w 0x3342ae81ed1172 0x275412f80e90212 0x2c94082800916d6 0x13dc002814d029e) (w 0x42406682cb0722 0x275412f814d01d2 0x240a7800516d6 0x140a789d50972)))) (w 0xb 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,8486204891527316242454),(2,14429511713),(5,1695883),(6,98967590600843),(8,98967590600851),(10,657604719695413264),(11,123615579857358102141861919),(12,326705636228948679571119993354664251891852),(13,14161666199),(14,1007731),(15,1080982120619196528),(16,12483215390),(17,842273745229897842),(18,8523391175781982118002),(19,123315045737123898165157920),(20,837753100084658209),(21,1458299),(23,7718002743),(25,62870636635062723996123271),(30,1135025313664696353),(31,941344690761965702),(32,16107331696),(33,139104395567159),(35,1139534413333717165),(36,1139534413803561105),(37,8375790184001348624498),(38,12483215475),(39,3407841001077535926276414782881841),(40,9335133482319282241730),(41,67707963380147953391984673),(43,942135),(45,1523835),(46,1035952171592892535),(48,1523830),(50,53199119357152700186869899),(51,106665178456187),(52,13893034119),(55,13893034107),(56,12214255649),(57,4612194984015327404061),(58,15089589791725851959306),(63,355820107844632593),(64,14362787926),(65,53330676514847),(69,83015275634702),(72,76171182108826443418501235),(73,120960708722802),(74,11946385495),(75,76170591731945243435171996),(76,8486470661086043594866),(77,127008090284239),(78,117659959230615),(80,12282331271),(81,16980517057),(88,6457139642003507781767),(89,14362820694),(90,9335151504415446753448),(91,954879131560116373),(92,117660227420275),(93,1017931725769457778),(94,76166828163755309500432414),(95,118207768871026),(98,64987511238522682488291475),(100,64987621918987124745617555),(103,1013428126544494616),(106,1035946126091075738),(109,3209945155602215018513),(113,76169410888069609905455134),(115,1017931725500735602),(121,35969712561610621612056590),(122,98968060395688),(123,72544035543921956007567424),(124,126456320417847),(125,72541305065464343868727310),(126,85214298890254),(127,1139526167331815457),(128,126456052007027),(129,1013416581672435745),(131,123155772538913),(134,4612194978516896579613),(135,120959836577949),(137,105563585773601),(146,106665514074145),(147,138550679879734),(148,36723858606824665919647665611294736520),(149,211686776753045521),(150,119309226369078),(151,127005874454574),(152,123707273224246),(153,64684246473185580632244249),(157,67707963330606158870315041),(159,1013428676434567313),(160,41874576557865098696580131602163679366),(161,8855365002463449587776),(162,17594266632214),(163,17594266632206),(164,17594266599438),(165,8302003213752549449873),(167,14429986849),(168,1135009922716500082),(169,123709487759474),(170,106115355795602),(171,1625854446699905096),(176,1135012667535925281),(177,85772108693537),(178,8486515705325432610863),(179,869297542956982386),(180,15436529779),(181,123708145877110),(183,105563317993505),(184,123155504037921),(185,117657945956491),(186,76170591641843555616948256),(188,1013409982253522998),(189,1013423728632242329),(190,698111270704111638),(192,1035951623917453431),(193,85214298890262),(195,12886179873),(198,1008912431147597854),(201,549504033309073455),(202,138552290533454),(203,569520427749565089913957826679),(204,194621209362531),(205,1134987379708313723),(206,9298167925027515932703),(207,873796743799586950),(208,124804368777350),(209,1035951623783432387),(210,873793445264703622),(211,76169927248248601179316246),(212,139104328581301),(213,1008911882129981473),(214,139102583791803),(215,15101092026),(216,123709554925713),(217,126452226809958),(219,9298194954321861992519),(220,9298023808193931911324),(221,67706303038051334840655903),(223,1013412182954844214),(224,10847144912192706764806),(226,8188125271),(227,8187994167),(229,52592442599325622658883615),(231,70126220951342823417364654),(232,126456052433063),(233,126455515504777),(234,1080966727188471920),(235,100063746351137),(236,1621361293842251815),(237,1425454),(239,8855274878243026100282),(240,5111711971772808855189187672096916),(241,968389932053233858),(244,16376332457),(245,62871116281949231200190600),(246,131954281152545),(247,7919788091),(248,126458199490675),(249,864793387331870763),(253,139103389278322),(254,68010010327078477547896865),(256,7933054826979316392071),(257,8486515702034012422344),(258,8265006116423945207841),(259,8302003223101686956177),(260,4353823444802960932895),(261,139103389237362),(262,63472774930821286742712334),(263,105563586428961),(264,113262784274447),(266,9335151511563413455051),(267,8892393620596902437009),(268,63472774930821287749353503),(269,139103321825394),(270,124258908258418),(271,391843407506751510),(273,1013424279059447968),(274,107215269855265),(275,123155772162081),(276,25841342136334),(278,14430134386),(279,8486470650642897944723),(280,942183),(283,8302030242499421012125),(285,932345738648887327),(288,123158390112289),(289,1085491218274844829),(290,9335070435771380105330),(292,923347885311082635),(293,8486430115491096485970),(294,134155586912370),(295,968374535333167168),(296,72846267147483441855479922),(297,72544035688058040643354720),(298,1080981566501314672),(299,126458199982202),(301,118209714733110),(302,126456320442423),(304,8301854571868054609943),(305,999542),(306,1035946125621125267),(307,69520097519254216609357838),(308,36875816558453642829758478),(309,8188125239),(311,7158178972145177116786),(312,8523323603639119519798),(313,8486470663288824971398),(314,1859699),(315,16980140218),(316,508942496047685664),(317,14362001441),(318,4362469408),(319,53332220182560),(321,53332488683552),(323,102816619585650),(324,8338802095519723085927),(325,102816350888050),(326,9335137978771412787357),(327,16980549746),(328,1080990368768409712),(329,1892398),(330,8855450586800764895262),(331,508963937866752047),(332,16980385987),(333,14295916658),(335,102816284008587),(336,64874877435926),(337,139102986633330),(339,76471457997162163891142791),(340,15052993577442018517068),(342,14161174642),(343,58034195383254618657267743),(344,127008023109785),(345,1013416579524960401),(346,265729972281516046),(347,8302003200008452776083),(348,64874877337622),(349,531454995955236886),(352,8892344072205848084674),(355,14765670539),(358,1085491218274820249),(365,11544125593),(372,304567404733485990960005644319),(373,76171181937647319064903710),(374,837755299107913761),(375,475423986523432632772171399199),(376,134704335839346),(379,4612194960922563051549),(381,355825057190502431),(383,7932937721842857205875),(385,680069384403935246),(388,113262248255635),(389,966771),(391,842273747042107549),(392,76169411027718040785748122),(393,1044962120431878259),(394,123617277192009961460531234),(395,292766964282286097),(397,16912957558),(398,8154429269961918849171),(399,106113409359902),(400,508966138500620335),(401,1103450636370673724),(402,1085497266058666129),(403,1080990362594336880),(410,53332488618016),(411,9335137975471468421265),(412,995364245313847356),(413,1035951071812337760),(416,69521130699098118740197390),(417,16443416690),(419,9298086840439994327101),(420,58639839069350577686233202),(421,12483190839),(422,355810211233259542),(423,119303521828896),(424,4362567712),(425,594267438519785069531676008473),(426,972895731106128019),(427,247715573772009494),(428,35738154827808),(430,102816619053134),(431,62129386946608),(432,13893034102),(433,391830761847865369),(434,963875881360449600),(435,15436898419),(436,126458199490590),(437,436866758121570326),(439,355801964828901393),(440,15089702383366206349318),(441,391830761847857166),(442,7718395991),(447,14942425704640249831496),(449,1040393640692121632),(455,1035951072483262497),(456,116561924391106),(458,118761685311602),(459,15052993577442018426905),(460,1135034663943438451),(462,131949784834078),(463,124259243802738),(468,68727396507755),(471,1035941177416278150),(474,1017928977057505394),(477,1135012671697158205),(483,508942495175229478),(485,7747992842361058353166),(486,124259243827314),(488,16912400414),(489,1486246156249423882),(491,123709622419650),(494,8486475169637500305608),(495,1080943078694838302),(499,126457998655607),(504,117659958984759),(509,508960089509019718),(510,1135034664279015539),(511,508960089508986894),(512,8389574763),(513,8597218685024632193230),(514,1139540461520175292),(515,14094540954),(516,7600896270783201271822),(517,4612194960923368357905),(518,120960574931058),(519,216198623455862798),(523,1013416581336924317),(525,68727664984161),(527,1013428126678753425),(528,1035951067785748576),(530,1008913531800797217),(533,115461003321458),(534,623986462939540743649944535072),(535,977399330331181209),(538,123709488210034),(539,4612235521360111829052),(541,64987289796530653948436616),(543,65289926719473073588002833),(544,67705601940171652054917151),(545,139103053611202),(551,783669768019501078),(552,355801414670401553),(557,1017931725836279922),(558,118761685827698),(559,7896134289743120777331),(561,124259109847154),(562,139101778436253),(564,1085491219483205826),(565,846779546565165170),(566,569514683359254693258908262431),(568,67078128672815),(569,1139530017166344306),(570,8188223591),(571,8188223543),(573,126456320385082),(575,4390716941745265041422),(576,842273747042017394),(577,396364601467912214),(578,131949784907806),(579,138552492499059),(580,531472590289027094),(581,292766414593564689),(582,119311441690818),(583,121510599205058),(591,968389930576674995),(592,1139534413266600059),(593,1139543211037491314),(594,131950657454192),(595,569517102465515749647137300512),(598,118211795427475),(603,121509458231453),(605,7718363195),(606,119310703411353),(609,1139526168003281090),(623,1013423726350508177),(627,1013426478418247825),(633,8855301948774091194429),(639,594269252609549336162911911983),(640,8892344074404938547394),(642,842273747646120104),(646,508960090113040416),(647,8523368657785053610098),(648,118211057238130),(650,15101255875),(652,6863013045421294633075),(653,909811793634459680),(654,1139534963089530994),(655,118207835979890),(656,124257364779122),(657,569508639874179046496250486899),(660,68311208710241123220471862),(661,7600878292668978028559),(664,98967590625448),(668,1017931727379808370),(670,4612194960923368480800),(676,123708078497937),(677,9334894775043940892811),(679,123709890822338),(683,72543851207121350220185715),(684,139103388975218),(686,1085484072456175761),(687,69823399128564615303676018),(691,102816619323506),(696,118207768748146),(702,14497112150),(703,126458199466014),(704,8855486620552029077654),(705,70126220951342823417389230),(708,134155586953330),(710,8117049331472428130346),(715,98967590600871),(716,118208976740466),(719,138550679920694),(722,69520318826149255135592495),(723,73753367300031638767517890),(731,139104060145778),(732,118211527385202),(733,8006805768976691511430),(734,139102986403954),(735,124257096343666),(736,9335092956520510931058),(737,995348849868939296),(738,105563384447030),(740,1139529465061539954),(741,563003285641101341),(742,8302030246898474434674),(743,9335070435771178877042),(744,623994323614014674710999457824),(746,117659959230487),(747,292766964349526048),(748,126458199466099),(749,9335133486167572938946),(750,1035941171979771982),(751,8188248111),(752,124257096065138),(753,1098993770282803314),(754,7785363769252576936051),(757,810742502202212376),(758,98967590600810),(760,124255217016946),(761,8523364138790316728434),(762,120960709116018),(764,72543150100206415264432159),(765,846779546564911218),(766,107214867447922),(768,3947895998188437757966),(775,1035927979517992976),(777,842273747041992818),(783,123705326968862),(785,8302025731752900952209),(789,123158255755360),(790,4612235521360850067548),(791,139103791939698),(795,2914833287466285522969),(796,1139534415279685789),(798,1013428126544494625),(801,810745251450986635),(803,842273745968218226),(804,1013430876867133593),(807,963881381267652723),(808,56826413324833400894414988),(811,8486475169637500330190),(813,837769594504372278),(814,139102717812850),(815,113262248444051),(816,76171182000680671216672816),(817,8855446014478036361248),(818,869297544567668850),(821,118761685434482),(822,1035946126091075698),(826,3350823),(830,80273610948638),(831,1035908187906162790),(832,118207097659506),(837,1080944184179867760),(842,123709622239347),(844,1035930181091385402),(845,1884387),(849,1859759),(854,391843406298734618),(857,968387179918213234),(862,8117261008903734943758),(874,8855405529915917942896),(883,508960089509019662),(891,9335133469124001595504),(899,927840490828922958),(901,139104395558942),(908,67706561197861988341112846),(910,8486430115490425069607),(911,8855428065509931876433),(920,819735405792378934),(921,837749804301860922),(924,391845605254864921),(927,9039467613147485446204),(930,1008919572671488015),(931,12483715223),(933,114912791191690),(936,107212048482320),(938,508960090381475872),(941,563012083009683516),(944,1080977167783157775),(946,8744265651027836411951),(951,8301967183855749701665),(952,549472143847800858),(987,126451823632439),(1018,5111761489372904341708802294669344),(1024,65289410557456870878118033),(1053,1080969473349263407),(1059,436897547735801887),(1061,292751570045681678),(1062,123709488234656),(1066,3579060206901097914393),(1070,64684246648816068347559967),(1072,837765191424000014),(1079,65289927304997659861065879),(1082,508950193299922958),(1083,96215253868599),(1085,391843406231584782),(1096,878307490922766367),(1101,86322065752122),(1103,864771402066083904),(1110,139102114128026),(1115,1135039611745673331),(1119,1802435),(1121,869283245211238416),(1122,963875885588340800),(1123,117659958960158),(1127,12550840443),(1138,118761685704851),(1140,14430003350),(1150,481917598943272974),(1152,1035933479626268736),(1154,623991299897157257984005759008),(1163,116560246309013),(1171,846779546229653676),(1174,10335445067),(1175,1080987069696835665),(1181,292766964819157017),(1184,123158188081185),(1188,105563586494497),(1192,977343248056573984),(1201,138553498493024),(1202,950361788171845811),(1206,1139531665762648237),(1217,8855365002466603425834),(1231,842270998531358858),(1236,12483256435),(1243,968389382498336903),(1244,972895730905194646),(1248,563012083009585200),(1251,115462546604170),(1258,123158188458017),(1259,927841582420713487),(1261,123709488234653),(1272,869297544030929050),(1276,139104060407869),(1284,531454995955179542),(1290,67624327675936),(1292,139104597319868),(1293,851278746333962378),(1298,562985691509030944),(1299,123709488251030),(1301,4353868498943659786262),(1302,1139513521673158810),(1303,4612194984014522097711),(1311,123157785567328),(1313,1013430876330262673),(1323,819738705199775883),(1328,105561304514607),(1332,1013428676904624273),(1333,4169450602749730758703),(1338,123709823836368),(1340,15906521293),(1344,1008923974476578905),(1357,7637771781922016583734),(1360,1035941176207663182),(1361,115462278439051),(1363,9298086840441269624910),(1366,1040449725516931207),(1367,8302007727250063229073),(1370,126456051982442),(1373,508942495712141344),(1378,69521130672060028032958496),(1383,123708816728209),(1386,113259361722383),(1392,1035926881885814886),(1400,8855364996965891448886),(1405,1135039062525976672),(1407,864790096045736000),(1412,563003285104230429),(1414,35968753227335446456164366),(1415,1139544862251253964),(1420,698105774689484831),(1426,123158188392481),(1431,1040450275608019079),(1438,14765211723),(1441,62126769430560),(1444,139103322169552),(1447,76472122120488911333630093),(1452,127008023060630),(1454,1040450275608289415),(1455,62266542601536204991356950),(1458,968374537145409671),(1459,1080966175620202523),(1461,123158188490785),(1467,134154915815625),(1468,7158178969948368552070),(1472,927847080649941007),(1475,98967590600734),(1476,837768498281513018),(1482,824256600088977543),(1499,120960373604556),(1502,1974499),(1506,1139544862250991788),(1509,139104328523955),(1517,7969961829223346929810),(1522,120959836332171),(1527,3210089279036695240729),(1530,139100771664029),(1539,65289927079803932852248712),(1543,1008925627905581208),(1547,292760367212609550),(1552,68009493840759113550798906),(1561,995357646566055968),(1568,846779545893945483),(1570,4612194984014454849553),(1571,864791744574881936),(1584,76472675437228434505547921),(1587,68723839295520),(1594,7859033637662647066764),(1598,62870046285209169762017416),(1599,698125016478736434),(1604,138554572234864),(1606,1080977166776803358),(1615,1080977168656080974),(1621,126458199982199),(1627,1080962878159519856),(1630,7084391982655930638369),(1632,360331405596942367),(1639,16912957563),(1642,12483256350),(1643,927843781712404495),(1648,106114483200145),(1651,1080966172666880043),(1652,16912441374),(1654,126451824091242),(1658,869297544030847121),(1662,1035927980054863896),(1668,1135033564296872055),(1670,1135039061318017102),(1676,680079280008585230),(1679,1135009369000632363),(1682,1080990362393010288),(1687,131956832059439),(1690,117655731068958),(1692,1080990368768385136),(1700,138548666654744),(1702,4612194984014454841361),(1713,7158178974346951868550),(1722,680086977596620831),(1726,4543774792309250173201555955736712),(1743,62870636635067122243977356),(1747,9298023790046486437952),(1751,783720353943920781),(1758,120960037904523),(1763,990910129817370828),(1773,4353895502396998934550),(1786,2914878323462559227926),(1787,65425304322080)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2577926 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e22c811909a9 0x140038be50409 0x6aa003c14f16d6 0x474288814f03de) (w 0x53c5b58005040a 0x1c40758b58815b 0x2b43018607071e 0x81425b811d0a22)) (q (w 0x2dac4ea8005084a 0x2002056c007029e 0x39406384b7085e 0x1c27b80ad0026) (w 0x53c5928b6b13aa 0x46407f803c800f 0x2dac4ea80e508b2 0x584408403d829e))) (q (q (w 0x77418985b4815b 0x15741e183b90c86 0x3401d80a7014a 0x32c0668c610722) (w 0x47402c83d90126 0x13e403180530016 0x53401e80ad040a 0x2c945b589d5000a)) (q (w 0xf60038379029e 0x157411a89c103d9 0xec05380a50826 0xf6463a89410722) (w 0x27540a6806300b2 0xde40a78b2516d6 0x12dc01d843a80a7 0xa740f040a589ee)))) (q (q (q (w 0x116406280a50272 0x5340298205018e 0x2c945b589d5000a 0x14e3138379029e) (w 0x14c08e81190409 0x53c5b58007007a 0x12cc0d84007800a 0x5740ac8015019e)) (q (w 0x140a7889f0cfa 0x13bc0a68648807b 0xf400781fd000e 0x152201ec007029e) (w 0x53c4a4820f001e 0x14c157867c80a7 0x1c002814f007a 0x4c0a78102807b))) (q (q (w 0x14bc259816e80a7 0x4c02984ef083e 0x53c0a68007007a 0xf6007841e800f) (w 0x53460382b7007d 0x227a01fc4b3000a 0x5633e801502ba 0x14e19f833d0019)) (q (w 0x124a052c23303b5 0x16463e40a78036 0x12dc102803b0b72 0x24c2888407063a) (w 0x140a6811f045a 0x9045928b6b13aa 0x4d201dc007029e 0xe42062c0cb0652))))) (q (q (q (q (w 0x46c62040cb8742 0x1ac1968651040a 0x27540038005029a 0x1ae0a78b2516d6) (w 0xec00e82d103ad 0x2dac08d80c5001a 0x534003814f13aa 0x794094403b80d6)) (q (w 0x31409b80110072 0x81408b80e5018e 0x1c002814d0076 0x9045928b6b13aa) (w 0x32201dc06b029e 0xe41c880110502 0x45c07280c71002 0x1b4102842f0876))) (q (q (w 0x904035803b00c6 0x5344ea8b6b164a 0x460038005029e 0x2aba01cc8910e29) (w 0x11e42be814d095a 0x4fc157403b8966 0x11e42be803b0cfa 0x442598005029e)) (q (w 0x5401f85328077 0x534259803b041e 0x18f40088005029e 0xf4002c011029e) (w 0xee0a781870022 0x4401d8417041d 0x5340038005001e 0xb742f64005829e)))) (q (q (q (w 0x1ae436e8ce105ae 0x1c8c113815f02b6 0x1e28b89410a2e 0x3c2008c5ad03b5) (w 0xc2c335839501ce 0xb3c2d886a3156a 0xb8428b8a81093a 0x14342d6882a8077)) (q (w 0x16cc3f6803b000e 0x16bc55a82628077 0x127c4db403d859e 0x1e2c06980dd0ffa) (w 0x74005826f0576 0x1b7402d88cf0fae 0x76c41181bd05c2 0x16bc55a878b0076))) (q (q (w 0xf4015826d059e 0x1c31b8722807b 0x76c36e82cf0f16 0xb8401e87ed0076) (w 0x157c1c3850e8077 0x3641b5403d891a 0x1ae0fc81da807f 0x110a062c1230a95)) (q (w 0x31e151862f0aee 0x118a064c7f503b5 0xc341c140cd8536 0x37601d880a81a3) (w 0x2ca072c3070705 0xc1c1ac40e9838e 0x40e0e2838e81ff 0x9ea082c47d04fd)))))) (q (q (q (q (q (w 0x91c13e4117838e 0x105427083348233 0x4a61cb80268237 0x47426b824903c5) (w 0x4de24885e4826b 0x52209cc2a9004d 0x290c0b7413f88fa 0x18fa0a7c14d02f6)) (q (w 0x67a0acc30705e2 0x76a0b0c21d058e 0x17a421b408d811a 0x10bc4dc839082db) (w 0x67e0e280b282f7 0x44426b84ef0ddd 0x11dc3bb41d78216 0x3443f941dd80b6))) (q (q (w 0x77e0ef879881a3 0x1b4a0f0c30704f1 0x177413141ed9276 0x266076809883df) (w 0x3b611f80f304c5 0x3b2079c7a519ae 0x1a6413140ed810e 0x12742b681ce83f3)) (q (w 0x3304423835f0726 0x1e642d881db047e 0x81651781da83fb 0x77c3d2827503f9) (w 0x7f602d80b90b52 0x1e5c107c951018d 0x16c410242278f32 0x7f43d182270f52)))) (q (q (q (w 0x77e2d487a503be 0x1042b183030a31 0x16c40ed80870832 0x158c6ba851883fb) (w 0x21c0fe83cb08b2 0x7f62d485b103b6 0x13e4102cb67028d 0xcfc0c78018844f)) (q (w 0x176c5a785a10c82 0x96625a85828033 0x24bc20c8019196d 0xcfc10240198826) (w 0xb4c65b85a10c82 0x96422185db0592 0x4da12fc2770b62 0x16844fc41378ad2))) (q (q (w 0x4dc2b585970bae 0x641e5825f047e 0xb2412c84430bb6 0x21c13a82d303fa) (w 0x9dc2d881db05aa 0x12dc10240198b52 0x1b540e68518826f 0x81409a8041094a)) (q (w 0x76c0438577026e 0xa5a0fec5a90b62 0x16c40ed81fd0832 0x319c41941fd8ada) (w 0xe4c24e81ce84bf 0x97c20c8cc10a1a 0x73e13a85b103b6 0x4c064c5b10191))))) (q (q (q (q (w 0x73c0fe8009001e 0x2e42d481df0032 0x1684383401980b6 0x176c07281a90c82) (w 0xb4c3e287ef0886 0x3942bb825881cb 0x1fbc06882750b62 0x16c2d480190172)) (q (w 0x11cc063401983be 0x97a0e7c27701cb 0x143a0fec1cf1866 0x97e1c28387096a) (w 0x129410680870525 0x2ab42d481fd058e 0xb5426441fd845a 0xa060638443081a))) (q (q (w 0x2c3c26e8755044d 0x76c0438281070a 0x4da113c28f0b62 0x47412441379866) (w 0x2bc0558031013e 0x104c5f786df02ee 0x1aec11a806d04d2 0x339c102807f182e)) (q (w 0x9a2018c1db010e 0xe44018809f8832 0x76c0438137081a 0x16a4059805b0b62) (w 0xc60ef801903fa 0x21c131813f0505 0x1a340cc858c8157 0x20cc673830d06fe)))) (q (q (q (w 0x2ac26e88191056 0x16c40ed8087013e 0x16a411380310766 0x7f4059855300b6) (w 0x322018c1df0032 0x3c00985a904ee 0x7842de409f8012 0x16c424e81db0b86)) (q (w 0x16a43f780d1018e 0x77c00c809f0062 0xcdc1698ae08033 0xad437e4031851a) (w 0x21c03f86b70062 0x76c67681f50c06 0x1fc35b40318b5a 0xb24570859d042e))) (q (q (w 0x7d4018857b05a6 0x16b40ed860319da 0xc623d805b04c6 0x27e22684ab07b9) (w 0x2a2055c4b5116d 0x3bc291851903a6 0x157425b81350cfe 0x1adc11a839100da)) (q (w 0x7d4133807f182e 0x27c132860319da 0x98c0ed80870156 0xc423d805b0b5a) (w 0x4e441440318032 0xc40f8406d9026 0x99a018c01900b6 0x42c35e407f89f2))))))) (q (q (q (q (q (q (w 0x180c692807f028e 0x2a66338828813f 0x8ca04fc603013e 0x4f402f80530386) (w 0x63c08e806309b2 0xb54032844d016e 0x30cc321800d058e 0xbfc33f8d250592)) (q (w 0x1adc05482d30c06 0x11ec04f807900fa 0xc400c860304ca 0x4541f083d2801b) (w 0x23f437386870eaa 0x21c11f8017028e 0x34943a4800d03b6 0x64018847b0c06))) (q (q (w 0x16c0f8805b04c6 0x12ec3cc400d8032 0x3600c800d0fd6 0x1f4c018c60300c1) (w 0x35f2006c019001a 0x117432b8643077e 0x3ac2dd86b30722 0x26428f840701de)) (q (w 0x14e116842b0cda 0x1a6c1b580d30a71 0x1aa4029805f8216 0x8b4106807900fa) (w 0x1e843d286090166 0x1d1c1cf40538b5a 0x17c031c51f0d36 0x17e00c800d045a)))) (q (q (q (w 0x367a032c1050291 0xfd41f68c0f03ca 0x1a6c1518b0f0b9e 0xa3c1648c330c76) (w 0x9b463f40998b5a 0x9fa04fc21d09ae 0x21604283710552 0x1adc04c8c671a11)) (q (w 0x1064032807900fa 0x17c0598d390c12 0x342d6801900a6 0x1f6a029c05b04c6) (w 0x16b402988bf1866 0x3f43a3851e80a7 0x67c116869b043a 0x17e043805b0f42))) (q (q (w 0x8b414784730b4d 0x3f46ba851e80fb 0x173a054c0870133 0x1a6c122833d05a6) (w 0x1fe147807f0c7e 0x13745de816d0499 0x3f426b40af861a 0x120a057c087015e)) (q (w 0x1b41b8839b01be 0x19420a8749027e 0x112c0a38609010e 0x34e403f8d09015e) (w 0x16c30480650832 0x2a4059805f010e 0x14c0ed805b04c6 0x1862029c00d0032))))) (q (q (q (q (w 0x8b414784730806 0x27c2f4833880bf 0x1fcc116869b0b12 0x1fcc18687c500be) (w 0x1e643e2805b00be 0x3402987eb033e 0x202a006c05b0032 0x76c3a2823f0c02)) (q (w 0x1e742d4880d0b62 0x2022029c00d0033 0x343ce80530976 0x1d1404c87e680a7) (w 0x3402985ad03b6 0x64404805b033e 0xc8c2c4406d801a 0xc3402d869b15f6))) (q (q (w 0x1e743e6805f1022 0x2024036819f0032 0x16c00680530032 0x14e02e82628033) (w 0x16c2d4806d86ce 0x640ee407f8032 0x1e2c2d881ca813f 0x98c303877f0f1a)) (q (w 0x1fc00c805b013e 0x1b600c805b00da 0xd0c287817d080d 0x8b433580d30bc6) (w 0x101c06c817c80ff 0x1fc25c848d0d96 0x27e12d822d0bfa 0xb1c2f184dd0e7d)))) (q (q (q (w 0x16c33583950342 0x20cc1868041045a 0x24ec36f40a9839e 0x20cc18680a90972) (w 0x254403f40a9839e 0xc8c2f140a98152 0xc34116805b0cd6 0x2bc25c81ec815f)) (q (w 0x2a43f9830d193e 0x2ec0e785a9013e 0x27e036801904b6 0x2141b5847d0a19) (w 0x1cbc3c2875509c2 0x17f43c6820f0f22 0x2bc405980650eee 0x71c02d82630efe))) (q (q (w 0x16c04f80b30b52 0x95a042c06d0032 0x153a04fc05b04b6 0x333a054c52f14d2) (w 0x62405440af8942 0x8b421a803c8153 0x1bac4eb82b4807b 0x71c0df8777016f)) (q (w 0x6bc0ed803d0166 0x32602d82cf0b62 0xdbc35340d18696 0x1ddc37580a90222) (w 0x5e434a877d0efe 0x32616780c901a2 0x9c2068c62b03b5 0x110c59e40df859e)))))) (q (q (q (q (q (w 0x3ae1c983a505f6 0x1b7a01dc03b147d 0xe4c2d486d707fe 0x8b4335849b0972) (w 0x34c07080d90166 0x16c40ed80870192 0x76c04381490696 0x2fc36940fd8b62)) (q (w 0x34c07080d90166 0x157c0c18406817f 0xb3c2fe822d04be 0xd2c07e80bf01d2) (w 0x33040ed40bf80b6 0x1dfc24c83930b62 0x34c05c80df059e 0x3243c1812d0cb6))) (q (q (w 0x113a05cc0bf059e 0x2fc167877f0b62 0x19413140b98172 0x37c2d881db13ae) (w 0x2e412d80b300b6 0xb3c06480bf0f06 0x1408b40b98b5e 0x32605c8071017f)) (q (w 0x13042a740df859e 0x202a07ec0a90c46 0x189401d4007800e 0x2e2206fc0df0077) (w 0xbb467082d705ba 0x1e740af86a90052 0x322014c0df0172 0xa601482cf015e)))) (q (q (q (w 0x14a05cc0af04c5 0xec014869b059e 0xb640dd85ea80a7 0x3261ad82e105be) (w 0xa402982cf03f1 0x37e0de82b880a7 0xe8421780a702f5 0x16c02940a78722)) (q (w 0xb3c34d805d0172 0x13bc26a40298052 0xdec08581110de6 0x30c0aa405386f2) (w 0x335202ec5590416 0x16bc07c40b98052 0x1c3205cc0b904c6 0xb3c05c80c38052))) (q (q (w 0x45622c8354820b 0xbe014802f0e1d 0x3a202ec69b00b9 0xa466a805d039e) (w 0x2ec0cf405d805e 0x76c2d886a30e42 0x1b9418f86a11a9a 0x1c9464687291612)) (q (w 0x41401482cf0e2e 0x17466780dd005e 0xda202ec0290e36 0xb3c05d802919aa) (w 0xbc02e85a90d36 0x76a017c2cf0186 0x2594105405d8b66 0x353414940bb8ab2))))) (q (q (q (q (w 0x3a602d825c81bb 0x8607c80290041 0x82082cccf04b9 0x2b5443040218b52) (w 0x76a08bc1db07be 0x7fc0ed41378392 0x22604481da8273 0x74209ec22b03b5)) (q (w 0x1a8c0ed413f8442 0x57e5ca81da82ab 0x21820b6cb6503b5 0x88411741778442) (w 0x5ee110899e82f3 0x76a0bec2211b5d 0x88449341418282 0x6860ea81da8333))) (q (q (w 0x76a0d7c2210cbd 0x21dc0ed41bb853e 0x70e5bc81da837f 0x76a0e4c34903b5) (w 0x2c40ed418d831a 0x72e11082528163 0x76a0e8c22104b1 0xbfc0ed40c98192)) (q (w 0x45e110811683a7 0x98a0eac00504f5 0x1834014870f0076 0xb3c061802f03aa) (w 0x14540e387c8805f 0x2e401481168077 0xbc02480e90526 0x3f406e86a08093)))) (q (q (q (w 0x30e39487250e46 0x1ca406180dd1185 0xa439187170e4a 0x12407480b90a2e) (w 0x2bc01d8021005e 0x87a010c02f059e 0x12ec3bb402f836a 0x84386403b8f12)) (q (w 0x61a010c2cf0052 0x2522014c14d0c72 0x13141eb816f159e 0x131411240498052) (w 0xaca014c0490052 0x121c048404982fe 0x246258884d0a5e 0x2e60a68237029d))) (q (q (w 0x843c9806d0e1d 0x1eb405c81128187 0x2143ce40dd8042 0x142089c0210f26) (w 0x32c2494051870e 0x130a065c48d00a2 0x32e065838507aa 0x126208ac4b90229)) (q (w 0x176a0a7c49d0726 0x2ea0dac443115a 0xaac05dc5591796 0x12c41f841c78696) (w 0x2bc0e3869b0b82 0x2be3cb834b0556 0xaac03082930d31 0x44e2d7811283b7)))))))) (q (q (q (q (q (q (q (w 0x1d942db41dd8e1e 0x1a6a0efc279060e 0x9720eec1c703ba 0x1c3c0ee8ccf0226) (w 0x64a0eec0af0227 0x843c98ccf01f2 0x183401e808081f3 0x77466780f904c6)) (q (w 0xd2c15581db0226 0x6ac07cc7a50f2e 0x183418d80af0042 0x1b32057c0f903aa) (w 0x8404240f9807e 0x6ae0aa81c68227 0x44c13181cf1189 0xaac01085af00b6))) (q (q (w 0x73e1a581c70d36 0x840e786630f65 0x16bc34d41cf8356 0x77c38b41c7838e) (w 0x76e388871b0e4a 0xd2c01081cf038e 0x6ae02d80bf0356 0x42c07c4105820a)) (q (w 0x9403f80930972 0x50c0ba80210f5a 0x3e6462826280ff 0x16bc03f41c7800a) (w 0x1ecc0828263118a 0xaac1a581ab199e 0x71c01087110042 0x6ac66782ab0042)))) (q (q (q (w 0x71e0d5831a80ff 0x7620dfc0af037e 0xedc23083c702ae 0x29ac28687550b26) (w 0x347c2d787f30cc2 0x4140d5882f103e 0x71c0df807f047e 0x1fc057823f144a)) (q (w 0xd4c3924157837e 0x20cc03f82b10dbe 0x44c39241c78356 0x29843068081038e) (w 0xaac010810502ae 0x6fc03f81ab199e 0x6ac01081bf0ba2 0x6ac66780be80ff))) (q (q (w 0x1214394407f80fe 0x20428a803c817f 0xaac030860d0f6e 0x1fe03f80af0696) (w 0x1fe03f85a901d1 0xe2c028403b8076 0x2be01081f280a3 0x2ea074c4010f81)) (q (w 0x1e4402d869b0202 0x1de429e85af00fe 0x1e3401080710eee 0x2ee2d5805d00fe) (w 0x84080c4750f71 0x3fc2de410580b6 0x55e25d87b88227 0x180c06584590cfd))))) (q (q (q (q (w 0x64c00580690bb2 0x1a4252805d00b6 0x32e082800b0176 0x32c03086031209) (w 0x1a4252805d020a 0x1fd2065c00b0176 0x32c009879704ee 0x1a402e80210016)) (q (w 0x9dc14440cb8176 0x1784399867f0fea 0x1a402e80210016 0x184065869b0176) (w 0x4161dd82788197 0x752065c5af0195 0x842d781938206 0x1d420d5c0cb00b6))) (q (q (w 0x2e40ae822509be 0x8411d81ab01ba 0x32c0a680bb00d2 0x6ac05c876e8177) (w 0x32c05d87110e2a 0x1f0205cc5ab0042 0x2ee3de87bb0752 0x843bc806d0e19)) (q (w 0x27a065c0b900fe 0x1de43868783010a 0x21605c807f0042 0x2cc06ec22d0419) (w 0x55a032c26300ca 0x7420abc021025e 0x154027415d8aee 0x63c26c840f0bf2)))) (q (q (q (w 0x2bc44f813507b2 0x2e043de820d08b2 0x110c05c87af0f66 0x1eb438880510722) (w 0x3bc28c404f8042 0x83422c804f039a 0xb541698b810f5e 0xd9430187b902ba)) (q (w 0x55c4d487bd04c6 0x32c05c80c30f66 0x13e13a80210e22 0xe5a02ac0750291) (w 0x1b3402280550236 0x239416a8b5d0fea 0x13c3e0850d093a 0x98c30183650f72))) (q (q (w 0x1ebc3d981571702 0x1cd43da87bd0e22 0x30c06589a90042 0xa4c39040458172) (w 0x11400c804d0c06 0x2d0c06580210172 0x32c02280190e4a 0x2ca022c0b90042)) (q (w 0x2e4131860900be 0x4bc3dc87ad00b6 0x6405d404d8042 0x11404280210172) (w 0x4741278538809f 0x64097822d00c6 0x182405980b90042 0x1a6c0268175009e)))))) (q (q (q (q (q (w 0x1ecc0a1812f0f72 0x21405c80210032 0x16242bf404d808a 0x13e147829302aa) (w 0x13c02acc670e51 0x1c3c3888cd504c6 0x1360228021009a 0x1ecc0a18b8100c9)) (q (w 0x6402d87bd0f5e 0x11404280b90042 0x76c394404f809a 0x1c3c38887250a7a) (w 0x84022804d009e 0x12c0b640458172 0x12e11682730a72 0xebc1dc8b490731))) (q (q (w 0x289c2c08499089a 0x107c000404d8962 0x11405c87a10346 0x422886b68003) (w 0x34c01887210fd6 0x8416a80cf009a 0x2e401d81d305a6 0xd8c3684001808a)) (q (w 0xacc262871500a6 0x2b12018c17f0362 0x1f4c05980310a92 0x40f840318f42) (w 0x1fc04f400180b6 0x12c15f839e8077 0x1314151404b82aa 0xec025819e809b)))) (q (q (q (w 0xee02d80b90002 0x1bf441484ef0225 0x1adc123848b0816 0x1ee43d0804b0062) (w 0x1fc010803b0f12 0xc602280010172 0x1e3402d804b0521 0x405c807f0062)) (q (w 0x139c21f86b68003 0x29d432b8413089a 0x1c843dc81650962 0x18430185d90bba) (w 0x405c80450042 0x8b40eb81468063 0x2e043dc86090166 0x2e401087930e22))) (q (q (w 0x1aa420e80f28077 0x2e43d287990f42 0xc1c2d2404b8002 0x8402f85bd0166) (w 0x13e02484ef0172 0x8b4029c65714e9 0x13c41440638962 0x18c0598609144a)) (q (w 0x13bc024883b0096 0x18401d864d0042 0x11405c80010062 0x12c4610845c809f) (w 0x104c0598203109a 0x1e8402580ed0c12 0x19343d2870f0f32 0x401880610076))))) (q (q (q (q (w 0x412025c0450172 0x19605c802100be 0x21603284a70165 0x405c876101f5) (w 0xd02025c04b009e 0x194042854915aa 0xec32680210096 0x2e4000803100c2)) (q (w 0x15fa01dc04f008a 0x18401d829500c6 0xc602280b90062 0x1f140cb82e904c5) (w 0x1eb43cb87db0e2a 0xc4004800f0026 0x402280b90042 0x1c32018c2930003))) (q (q (w 0x1fc3bb8131016e 0x10e46e3403b8172 0x2e42a78a7509ce 0x413a815d008a) (w 0x18430280b30062 0x1aa420e843e8097 0x1814059870f0f32 0x155c297404f8172)) (q (w 0x1fb2032c4b1109a 0x23f439186b9087e 0x1940c584ef0e3e 0x12c41d8ad5009e) (w 0x181405984b105aa 0xec03080b90042 0x2025c0450062 0x13e0258045007a)))) (q (q (q (w 0x1c4436687390ddd 0x19613c80210f26 0x2cc01085c10776 0x4018804b009e) (w 0x16f41dd4085808a 0x153c0328021060e 0x1242a480850982 0x114018804f0166)) (q (w 0x2c34204404b8096 0x20ec02780b3022e 0x12c05c8ad50042 0x311a032c0610062) (w 0x104c299852d09de 0xc401d802100ca 0x1aba01dc04b008a 0x19605c86d301b6))) (q (q (w 0x11fc5f788750d39 0x5dc05c8ad500ca 0x20ec56a803b098a 0x18405c80210096) (w 0x114018804f0166 0x2d9c27987708077 0x193402280210092 0xec67380610f4a)) (q (w 0x8467389830062 0xc605c803b0062 0x9e4105830d0fc5 0x145405982630c0a) (w 0x1e5c3ed829300b6 0xc41be837b0f5a 0x601080450002 0xc615982d51291))))))) (q (q (q (q (q (q (w 0x1c401082d502dd 0x275201dc07f0002 0x8403f807105aa 0x8401d80310002) (w 0x1fc0008071029a 0x5426281b08063 0x841208039044a 0x24009800f0002)) (q (w 0x1b404f40018062 0x2e403f80210032 0x660088000802b 0x1fc01080150b89) (w 0x32ac0c2814a8063 0x44409582630d4e 0x16c03f87770dd6 0x177a01cc001059a))) (q (q (w 0xb5401c403b80b6 0xff2018c0190062 0x8453040398af6 0x2e0404c87ae808b) (w 0x1ee402d80450c06 0x2e400c80150042 0x1141b980b2808b 0x8400a8b810d9a)) (q (w 0x5605c80190062 0x140410184ed0071 0x405c844d08d2 0x59402940398962) (w 0x1ee425880b90072 0x2d7a01cc6030042 0x9444ed866b01a6 0x425880610072)))) (q (q (q (w 0x5600a80b90032 0xec304846d0f71 0x2cc01880190172 0x15200ac021002a) (w 0x1c3c030860300fa 0x1c8405c80210e22 0x1c2a00cc001002a 0x641b440318436)) (q (w 0x200ac05b002a 0x46c09440198b52 0x5600c80148073 0x61c12185a90205) (w 0x16c00a814d03aa 0x1fca00ac0010042 0x663f386f50b96 0x2e4120800d0e29))) (q (q (w 0x843d6807f0efa 0x5aa006c0150f9a 0x2405c800d032e 0x16a400a800f0026) (w 0x3617380018002 0x200ac15b0191 0x9bc00040218656 0x11609180008077)) (q (w 0x2025c1210001 0xbe4000404f823e 0x15617a800080a7 0x202dc2fd0001) (w 0xcc400040618602 0x1b6182800080cb 0x203fc2870001 0x4e4000406b80d6))))) (q (q (q (q (w 0x2661458000810b 0x204fc2850001 0xcbc00040af85e6 0x2de19680008167) (w 0x205cc00d1135 0x27c400040bb876a 0x32628e80008187 0x2065caa30001)) (q (w 0x14a400040cf8a42 0x3b65fa800081b7 0x2077c5050001 0x33d400040f388d6) (w 0x40e0bc800081f7 0x2082cdbd0001 0x17ec00041118be6 0x45e18880008227))) (q (q (w 0x208ec17b0001 0x184c000410f821e 0x4861848000823f 0x2091c30f0001) (w 0x68400041298332 0x4be0d780008257 0x209ac35d0001 0x191c00041398376)) (q (w 0x8e01180008287 0x2023c0470001 0x105c000414b919e 0x2d605a800082af) (w 0x20adc45b0001 0x6b400041658cca 0x19e033800082d7 0x20baccbd0001)))) (q (q (q (w 0x72400041778386 0x36006818c82f3 0x20bdcd630001 0x1194000417f8902) (w 0x6365168000830b 0x20c7c2a70001 0x159c00041978dee 0x5460a880008333)) (q (w 0x200fc01f0001 0x59c00040c5818a 0xec156821c8003 0x14c359416782ee) (w 0x2bc5e24177873e 0x95a057c28f0ab2 0x67e34d808502ee 0x271c24e82f103d1))) (q (q (w 0x6dc07080531456 0x167c4b18ce90056 0x33c29880af033e 0x1740bb80811956) (w 0x5a434d806b010a 0x5a402f825680a7 0x5a402f417780ba 0x1274125419f80ba)) (q (w 0x112c03080b30b92 0x16f20d0c69b0416 0x68402ac055099a 0xac0cf80810416) (w 0x5a434d81770296 0x3d20a5c05d00a6 0x25c05bc0b705c6 0x147c203800301e2)))))) (q (q (q (q (q (w 0x25e11680610d66 0x6619d850d0031 0x35244b1803f19d1 0xe542b8849d0032) (w 0x42c02780450076 0xe7c1e680cd012e 0x1a6c00f825b01ce 0x52c02e805302d2)) (q (w 0x122201fc2570033 0x2c6407083fb125a 0x258c0ca8ce9036e 0x32ac01f859f1912) (w 0x1740a580190102 0xb7c20080ac8033 0x1c0358531015e 0x540684007819e))) (q (q (w 0x2dc036400d801a 0x61c4ea804f00c2 0x32ac0678007001a 0x1a6c0b48019000a) (w 0x7403f802a800f 0x56059818e801b 0xb4c03582c90a61 0x227a01fc0070033)) (q (w 0x14e167867d0106 0x54058892f0859 0x28409b816d02be 0x5618382d300a6) (w 0x1764301816d0cfd 0x1b409c804b002a 0xfc02e800d00b6 0x341314015800e)))) (q (q (q (w 0x20a202dc00700a7 0x1ada041c18d021a 0x5ec09b80b10232 0x1ee437e8083008a) (w 0x3bc02d86030bba 0x48c09582cf002a 0x1c01f805d05a6 0x56003800d0842)) (q (w 0x84c09b80230149 0x8e09c8345034a 0x3242f080f30b7e 0xfc091801500fe) (w 0x1c167869b05a6 0x1c00682cf0326 0x9ac39040078022 0xfe0428166802b))) (q (q (w 0x16e26c874b0a59 0x4431d821509b1 0x1ab42cf408389da 0x1ab429540a184c6) (w 0x29e45db40ad828e 0x286c50c864105e2 0x2be2768045009e 0x14c205bc61d0f81)) (q (w 0x3260b2806b05be 0x59406182df01e9 0x30e0b480c900da 0x1562ac80550415) (w 0x32606981530ba9 0xa82068c4b10729 0x98c015859f04da 0x324061815500aa))))) (q (q (q (q (w 0x39e003816905c2 0x32ac0c083e717b5 0x5542f882e101ce 0x30e0b480c3000e) (w 0x1274258824b0101 0xa3c02a808281cf 0x21bc111408382aa 0x8b428f839f0b9a)) (q (w 0x3c603184b1086a 0x4e422482f116ed 0x135c26c805b07c6 0x5e202dc05d0022) (w 0xc04280590282 0x186417884db138e 0x13bc2a781170786 0x33c02e84e700b6))) (q (q (w 0xe0418155019a 0x4f429880770065 0x5540358085007e 0x6e401a81ea8067) (w 0xcc0308141068a 0x23401d4033822e 0xce08b80330112 0x29201ac06b05b5)) (q (w 0x1840dc826d005e 0x1e442580f6805f 0x6542cf80e1005e 0x62c01a80bf04c6) (w 0x13ac2a781170066 0xc296853309de 0x20c06780110186 0x5540788cab0102)))) (q (q (q (w 0xe003816900ba 0xf5c203844b01cd 0xe003805d0006 0x139c05682eb0e45) (w 0x18c29680810826 0x32ac0508080805f 0x133410e803b01a2 0x334041810b005e)) (q (w 0x554061801100ba 0x1c0b48003008a 0x33a405e87248067 0x9342f480330e46) (w 0x30c01784dd099a 0x554066805d0022 0x42c00381690106 0x33a40e2402f8006))) (q (q (w 0x20406481450e42 0x42c01784b1098a 0x1c0b480830006 0x3f417081628007) (w 0xbe0a68157030e 0xce4a4804902dd 0xe003802f0005 0x16041cc40198032)) (q (w 0x29201ac4b101aa 0x193c22f8059057a 0x3bc0238213006a 0x184036809f057e) (w 0x1c00c811f05a6 0xd6008805d0006 0x19fa01fc0530005 0x180c0b6804b008a))))))))) (q (q (q (q (q (q (q (w 0xd4001803f0bb2 0x5fc2f88022807f 0xfc07980cf0ab2 0xc01a869b059e) (w 0x2440f840238032 0x1140bd80b10316 0x6400682cf009e 0x11c15e82d5006a)) (q (w 0x1c03f82d301de 0xa4c00880230006 0xc07584988007 0x462d48168800f) (w 0x133439881050bb5 0x2cbc24b80070182 0x9d40ae877f025a 0x1814040808b0006))) (q (q (w 0x442d7801d04c6 0x1e02b870d02d2 0x275c04d83750101 0x15c096878b000e) (w 0xa003c1690006 0xf7c6224011869a 0x1baa00cc7250d42 0x138c1e784dd021e)) (q (w 0x1e343bf86e70eaa 0x2a421f86a68047 0x29d420982f70ef2 0x1814040815d0a9e) (w 0x1e0c09886eb04c6 0x1dfc30d812d0046 0x1e443c682750006 0x5a400189d70b52)))) (q (q (q (w 0x1e00380570e1a 0x26c04083750f15 0x5a402b812d000e 0x3304069814e800f) (w 0x8e20c834d0a1a 0xd63de87af0f66 0x8c01fc36504c5 0x7416787af0f66)) (q (w 0x1264b682008047 0x8fc00e8df704c5 0xc00380230006 0x110c02484a48047) (w 0x6a465b80c500a2 0x34bc169815d032e 0x1c12a82750006 0xfa011c023003a))) (q (q (w 0x1c1678b43006a 0x1b7a01ac01d0006 0x2064013839705aa 0xd443de4027901a) (w 0x46c0134049859e 0xc540244027901a 0x20cc3a78819004e 0xc16787bd0472)) (q (w 0x5c01340498fde 0x1fbc3a780030092 0x1c01180351066 0x21c68c82c28047) (w 0x8457f87070b2e 0xb3c02380ef0252 0x29d410382c6804f 0xc097854f113e))))) (q (q (q (q (w 0x12c40ae8b5d09fe 0xc16980270f82 0xb3c01f82cf0f76 0x1c011801d04ea) (w 0xb1c08281e2806b 0xff453a403f8a9e 0x28bc19084130ada 0xc5a180348093)) (q (w 0x1262588048806b 0x343413186050fca 0xd43f987af0fda 0xc16782d3004e) (w 0x34bc0038023003a 0xfc34540278006 0x1ffc258815d16ba 0x9d400182630c0a))) (q (q (w 0x9c1938041003a 0x8e00e80070046 0xb2432080b3170d 0x1d5453584dd0b1e) (w 0x1c9400182cf0e22 0x1ca2013c00705a6 0x1c6c6468027145e 0xb3c38887230e2e)) (q (w 0xc0118725000e 0x8601081a8804f 0x34d201ac047170e 0x1ca413185910092) (w 0x1c8c00e82d3006a 0x8c39282cf0e22 0x8e01380070006 0x8a013c2310e41)))) (q (q (q (w 0xb3c080403f8b52 0xc942024041803a 0xb2457080b30b3a 0x180c11e86b705a6) (w 0xfc01180410616 0x10413e8003000e 0x8a2023c007007e 0x19d403a81c103ee)) (q (w 0xd3411c803901ae 0x5c01c4049810e 0x202416a86db0092 0x180c3a488131052) (w 0x7bc155830b19da 0xb0200bc01d0082 0xc2c2ec80ab0962 0xc01f8047002e))) (q (q (w 0x9a00bc023000e 0xd8400bc017007e 0x16bc00b4023800e 0x40c005867e804f) (w 0x8c30180270bb2 0x1c00b80690006 0x754302830a800f 0x13c0924007800e)) (q (w 0x8e2718072802f 0x1eba013c71d0571 0x1b3438887790c6e 0x34c08581428073) (w 0x4d4001834d028e 0x4d40018087000e 0xe4001403f800e 0x1065a1801e8073)))))) (q (q (q (q (q (w 0x1c6201cc9d50071 0x1c03e801f03be 0x1fba023c003010e 0x11c3bf8abb00fa) (w 0x173a024c003000e 0x16a43f7404b816a 0x1754008877f1576 0xe44ea80030092)) (q (w 0x14600380e48093 0x15e30689d70291 0x10202cc19504c5 0x1062d48003000e) (w 0x147c359812114ad 0xe44ea804080b7 0xd340ca84708083 0x175402b805d8006))) (q (q (w 0xc02480410102 0xe2024c03913aa 0x16a023c9d5008e 0x364030c3570216) (w 0x1c02386d30efe 0x3524131404793aa 0x49c0018df501b2 0x96c06c8df480c7)) (q (w 0x1c001806319fa 0x166550805880c7 0xe44ea804700c6 0x175400840478092) (w 0x18c013877e80c7 0x12402385d51956 0x17a013c9d50006 0x9c1e88041000e)))) (q (q (q (w 0xc03e81da8083 0x29ac00f4047800e 0x1260038003073a 0x1c8402387290b52) (w 0x1c5c4ea80410c16 0x9c01c870d0e36 0x17e021870a8083 0x231c55d83d10e4a)) (q (w 0xe4013870d0082 0x42013c00313aa 0x1de43d7803984c2 0xe412d4041804e) (w 0x9840304039800e 0x9c00380390efe 0x186130834c8073 0x2bc50a815909ad))) (q (q (w 0x174238809509da 0x9c00180070082 0x15c01c85d50102 0xc01c80810baa) (w 0x1c9201cc0270066 0xc0038abb0062 0x1c82018c3d10e1a 0xc4463860b007a)) (q (w 0x1c44019870d000e 0x14c013c0270072 0x275401f80268063 0xe44ea80468073) (w 0x15fc2d481da8083 0x1c00180390082 0x4d2020c03113aa 0xe7a023c0070092))))) (q (q (q (q (w 0x11c024c07f177a 0x11e00381510e36 0x16a41ce8a6b0e49 0x1c4438d80470afe) (w 0xc402081510072 0x1c01381350006 0x9c002803e8063 0x10600380488073)) (q (w 0x44a01cc0390e21 0x34bc088867d01fe 0x7c01f823f0332 0xc00280070082) (w 0x472002c0270072 0x1fc001814302e6 0x5c01f4039800e 0x5e01380050072))) (q (q (w 0xb4c01a804f01c5 0xda201ac0030e4a 0x3401980350b52 0x5c01380390062) (w 0x5e2d78005800a 0x9e3bc826b0f71 0x1c00283f9026a 0x5c34d81fa8063)) (q (w 0x146c0e54035800e 0x1974016849d011e 0x132c09f82e503ce 0x6d41d18b0f09da) (w 0x2c02a803b115a 0x8414785590416 0x5c34d809d0006 0x1c00283f9026a)))) (q (q (q (w 0x16ac0024035806a 0xa44ea4035806a 0x32242384029806a 0xd630680031576) (w 0xf54208848f0be9 0xec24683ab0d02 0x8b40ad839f17b6 0x2c00383f9026a)) (q (w 0x1eec05b80308073 0xd409340318052 0xe40408cab0062 0x141fc81350d36) (w 0x16ac00b8029000e 0xcc4ea4005800a 0x1440b54005800a 0x28c0024017800a))) (q (q (w 0x5e00180171a5e 0x16a014c0d90021 0x1416780070306 0x36400282cf07e2) (w 0xa60148017032a 0xc043800701b9 0xc600282cf07e2 0x1b7c01880610dad)) (q (w 0xb3c01486d31a92 0x142d48003002e 0x8b44a88bda8053 0xc00282cf025e) (w 0xb3c0998717000e 0xc638b86c3000a 0xb7c16c80fb170d 0xc438d80190312))))))) (q (q (q (q (q (q (w 0x1c5c39187290e4a 0x142d480170006 0x215412d80808033 0xd32018c0070006) (w 0x1b2401887830192 0xb3c00c80290efe 0x6600380050006 0x8b42c4861517b5)) (q (w 0x1a6c003815b059e 0xb3c42e80050032 0x20a2014c003000a 0xa402c40318366) (w 0x6400b8005059e 0x1c84674826a8053 0xb3c00c80290e1a 0x16bc00bc017000a))) (q (q (w 0x5ac34d80388033 0xa600c8017000a 0xc2019c26d1411 0x352406c826d1bb6) (w 0xc3268ce90056 0xd613180290032 0xd401cc0391955 0x1400b869b059e)) (q (w 0x1416781270032 0xb3c34d80390052 0x5e00c8017000a 0x41c0b880070001) (w 0x5a000c005002e 0x1d52000c001005e 0x42002c7af1b4e 0x37c001401181c2)))) (q (q (q (w 0x13d4025401781c2 0x31c14784bd05c6 0x6600080070042 0x3e2002c0050f79) (w 0x1f0430e80050562 0x16a43dd80010032 0x1c0128092800b 0x640744021809e)) (q (w 0x8446285a90f76 0x87a002c7b3000a 0x1624136808101c2 0x1a6c003828f0ab2) (w 0x9600187b9037a 0x943e0861d0835 0x128a012c9010f76 0x10c10585c9098e))) (q (q (w 0xa600380cf0002 0x34c070851f0101 0x1ecc0028024806b 0x9610c8002800b) (w 0xd1c553875b0fe5 0x8b400f80250fda 0x6400080070562 0x16bc07081a6803f)) (q (w 0x183413180190006 0x37da00fc01f0102 0x258c4068263047e 0x7e0018019003e) (w 0x9630684710005 0x65200fc5a9003d 0x64001834d0b5e 0x13c01a860d04c6))))) (q (q (q (q (w 0x7c0108081000e 0xd4019401f8b52 0x1564105805507ce 0x1422010c69b000e) (w 0xce0b080cb07ca 0x42b8822d0336 0xe60338007019a 0xe401fc2090101)) (q (w 0xac018826d037a 0x84001869b0c9a 0xcc01d4039803e 0x15c41168115073e) (w 0xce00380cd0002 0x8434d803904ae 0x18b43f94039803e 0xd343f38d0d032a))) (q (q (w 0x101c2f484dd014e 0x411685890126 0x1c34d80cd0006 0x98c00b80308083) (w 0xd402080811956 0x1c0108039009e 0x166404b4017803e 0xcc05c803b0016)) (q (w 0x42b88115073e 0x1c34d80cd019e 0x98c00881948043 0x840408cab0b56) (w 0x7c34d80170052 0x16bc5784005800a 0x1e3400c8791145e 0x1de42d480030f16)))) (q (q (q (w 0xb454d81908023 0xe8c01b813f0212 0x6d400d80db098e 0x26448b877f0016) (w 0x1564105805503be 0xc37580230f22 0x1e2c3c187790002 0x1e34003869b019a)) (q (w 0x19427c85bc8017 0x5c1d48790802f 0x32ac3c5878d0016 0x18ba005c00704b6) (w 0x82c25184c70af6 0x2c0938001000e 0x96c008869b1956 0x1600380050f06))) (q (q (w 0x231c1588a6b0e2d 0x33a43948263073a 0xc00087250032 0x16a4002871b0e22) (w 0xc5a187108017 0x17c1e840118e4a 0x2c390860b0022 0x2002c0050e1a)) (q (w 0x16002800b85aa 0x13e409d817d01d9 0x674032804f0023 0x1459281870006) (w 0xc0328010802f 0x140c3804f164a 0x183400b82628023 0x5e00281d500e2)))))) (q (q (q (q (q (w 0x183400b801107a1 0x2c00281d500e2 0x4003804c800b 0x5e002801189da) (w 0x9f200cc0b70f75 0xc2a485a91076 0x5c00c80050002 0x66c02280f08033)) (q (w 0x421a8571014e 0x1c34d80cd00ce 0x9b43268005007e 0x6401881bd0056) (w 0x6600180170b3e 0x1400c801119d1 0x6617780808023 0x1bac3c88319062d))) (q (q (w 0x6401281310d4e 0xc01e85490102 0x400380170022 0x15240004019800a) (w 0x44013401b800a 0x8f46fb401f8032 0x6c00f82630c1e 0x6600180190022)) (q (w 0xa54158871f1381 0x16a43928263118e 0x187c350823d000e 0x1ca400a80030002) (w 0x64388870d0e46 0xe0028011002e 0x2c001802f0009 0xc17080008007)))) (q (q (q (w 0x2001c37d0003 0xdec00040058012 0x261bb8000800f 0x2005c00f0001) (w 0xde4000400f8026 0x1f34220820c8023 0x1400384db009e 0x44000800b001e)) (q (w 0x428a87c88027 0x136c085871510f6 0x560008011000e 0x1df416780730f59) (w 0xa643f187d7002a 0x1a2c3e282110026 0x1bcc45f84dd0e2a 0x1400784db009e))) (q (q (w 0x4400380010016 0x2ec3be40138526 0x1c301860b002b 0x66a00bc0010006) (w 0x126c3e440198532 0x11041b580d301c2 0x136c0c2877d0216 0x1c3e6819b001a)) (q (w 0x3c00280010012 0x5c13180110016 0x438a80130fa6 0x2c00c8000801b) (w 0x66131800f000a 0x4c3e98017001a 0x74105400d8002 0x1400780070336))))) (q (q (q (w 0x98a009c0030016 0x16a400dc7d3002e 0x360008013001a 0x430686050029) (w 0x23a2001c003000e 0x1f240ea87150116 0x11040a340158002 0x1426d810b009e)) (q (w 0x1c008800b001e 0x1ab200ec0010e2a 0x136c0b5810b02ea 0x11e4037877d0336) (w 0x4400380050002 0x98c006800f0016 0xc00c801c800f 0xd3c2be4003802a))) (q (w 0x5c003800103aa 0x104c21987d30f9a 0x1ec20887510b5e 0x438a800300f2) (w 0x440048005001a 0x4149801a8007 0x30026 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1.H3 := by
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
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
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
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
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
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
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
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z687 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z690 := (m.upC 13 0 [9, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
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
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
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
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z833 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z864 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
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
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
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
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1361 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1426 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1740 := (m.upC 33 1 [37, 49] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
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
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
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
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2064 := (m.sepC 40 (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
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
  have Z2178 := (m.upC 42 0 [43, 34, 58] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2190 := (m.upC 42 0 [34, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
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
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2603 := (m.upC 50 0 [51, 58, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2709 := (m.upC 52 0 [53, 60, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2937 := (m.lowC 56 0 [57, 60, 48, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3042 := (m.lowC 58 0 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3126 := (m.upC 60 0 [61, 62, 52] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3135 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3139 := (m.upC 60 0 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3857 := (m.bitC 58 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3956 := (m.pairC 13 0 52 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4021 := (m.pairC 22 0 32 1 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
  have Z4025 := (m.pairC 22 0 47 0 (by decide))
  have Z4026 := (m.pairC 22 0 49 0 (by decide))
  have Z4027 := (m.pairC 22 0 49 1 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4029 := (m.pairC 22 0 52 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4074 := (m.pairC 31 0 52 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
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
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  intro h79 h92 h95 h109 h111 h117 h123 h124 h125 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := posOk (f:=f) (i:=109) ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mpr h109)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u45 := (R u109 Z2276 109)
  have u60 := (R u124 Z3071 124)
  have u63 := Z3230
  have u127 := Z3231
  have u119 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u123 123) u125 125) 127) u128 128)
  have u206 := (R u136 Z3392 136)
  have u211 := (R u136 Z3395 136)
  have u213 := (R u136 Z3397 136)
  have u215 := (R u136 Z3399 136)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u171 := (R Z3724 u216 216)
  have u214 := (R u213 Z3763 213)
  have u176 := (R Z3764 u216 216)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u212 := (R u211 Z3830 211)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3839 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u55 := (R u119 Z2806 119)
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have good : Claims4 f s2577926 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R Z1071 u117 117),(R (R Z1984 u55 55) u167 167),Z3016⟩,⟨Z314,Z1267,(R Z2191 u171 171),Z3641⟩,⟨(R u92 Z597 92),(R (R Z1497 u95 95) u125 125),Z2370,Z3957⟩,⟨Z819,(R u98 Z1730 98),Z2696,Z4039⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4152,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1129,Z2030,(R u63 Z3135 63)⟩,⟨Z353,(R u82 Z1323 82),Z2228,(R Z3897 u79 79)⟩,⟨(R u109 Z663 109),Z1527,(R Z2460 u176 176),(R Z3975 u79 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1777,Z2799,Z4059⟩⟩,⟨⟨(R Z191 u66 66),Z1192,Z2056,(R (R Z3227 u125 125) u128 128)⟩,⟨(R u65 Z450 65),(R u92 Z1375 92),(R u124 Z2266 124),Z3918⟩,⟨(R Z745 u143 143),Z1547,(R Z2539 u117 117),Z3996⟩,⟨Z941,(R u98 Z1836 98),(R u119 Z2886 119),Z4078⟩⟩,⟨⟨Z244,Z1226,(R u34 Z2128 34),(R u63 Z3272 63)⟩,⟨Z531,(R u124 (R u92 Z1439 92) 124),Z2343,Z3937⟩,⟨Z787,(R Z1630 u160 160),(R u119 Z2626 119),Z4021⟩,⟨(R u82 Z999 82),(R u34 Z1910 34),(R (R Z2959 u123 123) u125 125),Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4135,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z1087 18),(R u119 Z1990 119),(R u63 Z3035 63)⟩,⟨Z329,Z1277,(R Z2196 u171 171),Z3756⟩,⟨Z613,Z1501,Z2381,(R Z3962 u79 79)⟩,⟨Z823,(R u98 Z1737 98),(R (R Z2722 u55 55) u181 181),Z4044⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4157,(R u65 Z129 65),(R u65 Z129 65)⟩,(R (R Z1155 u55 55) u151 151),Z2041,Z3196⟩,⟨Z402,(R u82 Z1332 82),Z2250,Z3902⟩,⟨Z681,Z1532,Z2476,(R Z3980 u79 79)⟩,⟨(R u82 Z907 82),Z1789,(R u127 (R u119 Z2837 119) 127),Z4064⟩⟩,⟨⟨(R u1 Z212 1),Z1210,Z2060,(R u63 Z3235 63)⟩,⟨Z489,(R u124 (R u92 Z1424 92) 124),Z2271,Z3923⟩,⟨(R Z749 u143 143),(R u63 Z1560 63),(R u34 (R u18 Z2561 18) 34),Z4005⟩,⟨Z960,(R u98 Z1840 98),(R u119 Z2895 119),Z4082⟩⟩,⟨⟨Z281,Z1230,(R u98 Z2151 98),Z3318⟩,⟨Z547,Z1456,(R u109 Z2356 109),Z3943⟩,⟨Z791,(R u92 Z1649 92),(R u119 Z2639 119),Z4026⟩,⟨(R u92 (R u82 Z1011 82) 92),(R u98 Z1938 98),Z2965,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4140,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z1109 82),(R Z2006 u111 111),(R u124 Z3111 124)⟩,⟨Z336,Z1285,Z2211,Z3794⟩,⟨Z621,Z1509,(R u63 Z2399 63),(R Z3966 u79 79)⟩,⟨(R Z827 u79 79),(R u98 (R Z1745 u66 66) 98),Z2755,Z4049⟩⟩,⟨⟨⟨Z172,Z4162,Z172,Z172⟩,(R u119 Z1174 119),Z2045,(R Z3200 u190 190)⟩,⟨(R u1 Z417 1),Z1361,(R u124 Z2255 124),Z3907⟩,⟨Z701,Z1536,(R (R Z2485 u111 111) u128 128),Z3984⟩,⟨(R u82 Z914 82),Z1796,(R u127 (R u119 Z2850 119) 127),Z4068⟩⟩,⟨⟨(R u65 Z226 65),Z1214,Z2094,(R u63 Z3240 63)⟩,⟨(R Z510 u66 66),(R u92 Z1428 92),(R u109 Z2320 109),Z3927⟩,⟨Z779,(R u63 Z1568 63),(R u98 (R u82 Z2587 82) 98),Z4010⟩,⟨Z965,Z1868,Z2912,Z4091⟩⟩,⟨⟨Z293,Z1242,(R u98 Z2158 98),Z3488⟩,⟨(R Z559 u79 79),(R Z1473 u157 157),(R u109 Z2361 109),Z3947⟩,⟨Z795,(R u34 (R u1 Z1666 1) 34),Z2654,Z4030⟩,⟨Z1027,(R u98 Z1948 98),(R u124 Z2992 124),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4145,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u82 Z1119 82),Z2019,(R (R u124 (R Z3118 u123 123) 124) u128 128)⟩,⟨(R Z348 u79 79),(R u18 Z1306 18),(R (R Z2221 u111 111) u123 123),Z3866⟩,⟨(R u109 Z651 109),Z1516,(R Z2456 u176 176),(R Z3970 u79 79)⟩,⟨(R u18 (R u1 Z840 1) 18),Z1763,Z2768,Z4053⟩⟩,⟨⟨Z184,Z1187,Z2052,Z3223⟩,⟨(R u65 Z443 65),(R (R Z1366 u28 28) u155 155),(R u124 Z2259 124),(R Z3913 u117 117)⟩,⟨Z720,Z1541,Z2499,Z3991⟩,⟨Z924,(R u98 Z1826 98),(R (R Z2880 u55 55) u184 184),Z4073⟩⟩,⟨⟨(R u65 Z233 65),Z1222,(R u109 Z2103 109),(R (R u63 (R Z3247 u55 55) 63) u191 191)⟩,⟨Z518,(R u124 (R u92 Z1433 92) 124),(R (R (R u109 Z2326 109) u111 111) u125 125),Z3933⟩,⟨Z783,(R u63 Z1573 63),(R (R Z2616 u55 55) u179 179),Z4017⟩,⟨(R u18 Z974 18),(R u109 Z1887 109),(R Z2937 u185 185),Z4095⟩⟩,⟨⟨Z300,Z1254,Z2170,Z3603⟩,⟨(R Z564 u79 79),Z1490,(R u109 Z2365 109),Z3952⟩,⟨Z815,(R u98 (R u65 Z1692 65) 98),(R u124 Z2682 124),Z4035⟩,⟨Z1051,Z1958,Z2998,Z4117⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4123,(R u65 Z24 65),(R u65 Z24 65)⟩,(R Z1072 u117 117),Z1985,(R u63 Z3029 63)⟩,⟨Z317,Z1268,(R Z2192 u171 171),Z3644⟩,⟨(R u92 Z605 92),(R Z1498 u125 125),Z2371,Z3958⟩,⟨Z820,(R u98 Z1732 98),Z2706,Z4041⟩⟩,⟨⟨⟨(R u65 Z126 65),(R Z4153 u117 117),(R u65 Z126 65),(R u65 Z126 65)⟩,(R (R Z1151 u55 55) u151 151),Z2031,(R u63 Z3137 63)⟩,⟨Z394,(R u92 (R u82 Z1325 82) 92),Z2230,Z3899⟩,⟨(R u109 Z664 109),Z1528,(R Z2461 u176 176),(R (R Z3976 u79 79) u117 117)⟩,⟨(R u18 (R Z900 u2 2) 18),Z1779,(R Z2800 u117 117),(R Z4060 u117 117)⟩⟩,⟨⟨(R Z193 u66 66),Z1197,Z2057,(R Z3229 u128 128)⟩,⟨(R u65 Z452 65),(R (R Z1393 u95 95) u123 123),Z2267,(R Z3919 u79 79)⟩,⟨(R Z746 u143 143),Z1548,(R u34 (R u18 Z2551 18) 34),Z3999⟩,⟨Z948,(R u98 Z1837 98),(R u119 Z2888 119),Z4079⟩⟩,⟨⟨Z275,Z1227,(R u34 Z2131 34),(R u63 Z3273 63)⟩,⟨Z541,(R u124 (R u92 Z1440 92) 124),Z2345,Z3939⟩,⟨Z788,(R (R Z1631 u28 28) u160 160),(R u119 Z2627 119),Z4022⟩,⟨(R u82 Z1000 82),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z4102⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4136 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u82 Z1103 82),(R u119 Z1996 119),(R u63 Z3036 63)⟩,⟨Z330,Z1280,Z2198,Z3765⟩,⟨Z618,Z1503,(R u63 Z2388 63),(R Z3963 u79 79)⟩,⟨(R Z824 u79 79),(R u98 Z1739 98),(R (R Z2724 u55 55) u181 181),(R Z4045 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4158 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u119 Z1159 119),Z2042,Z3197⟩,⟨Z403,Z1341,(R u124 Z2252 124),Z3903⟩,⟨Z687,Z1533,Z2479,Z3981⟩,⟨(R u82 Z909 82),Z1790,(R u127 (R u119 Z2840 119) 127),Z4065⟩⟩,⟨⟨(R u1 Z213 1),Z1211,Z2064,(R u63 Z3236 63)⟩,⟨Z497,(R u92 Z1425 92),(R u109 Z2307 109),Z3924⟩,⟨(R Z750 u143 143),(R u63 Z1562 63),(R u98 (R u82 Z2577 82) 98),Z4006⟩,⟨Z961,(R u98 Z1841 98),Z2897,Z4085⟩⟩,⟨⟨Z287,Z1233,(R u98 Z2152 98),Z3319⟩,⟨Z548,(R Z1469 u157 157),(R u109 Z2357 109),Z3944⟩,⟨Z792,(R (R Z1656 u95 95) u128 128),(R Z2644 u123 123),Z4027⟩,⟨(R u82 Z1012 82),(R u98 Z1942 98),Z2971,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4141,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z1113 82),Z2011,(R u124 (R u92 Z3112 92) 124)⟩,⟨Z342,Z1286,(R (R Z2217 u111 111) u123 123),Z3799⟩,⟨Z630,Z1510,(R u63 Z2401 63),(R Z3967 u79 79)⟩,⟨(R Z828 u79 79),Z1746,Z2756,Z4050⟩⟩,⟨⟨⟨Z173,Z4164,Z173,Z173⟩,(R Z1176 u95 95),Z2046,(R Z3201 u190 190)⟩,⟨(R u1 Z420 1),(R (R Z1362 u28 28) u155 155),Z2256,Z3909⟩,⟨Z713,Z1538,(R (R Z2486 u111 111) u128 128),Z3986⟩,⟨(R u82 (R Z916 u66 66) 82),Z1799,(R u127 (R u119 Z2852 119) 127),Z4070⟩⟩,⟨⟨(R u65 Z227 65),Z1215,(R u109 Z2096 109),(R u63 Z3242 63)⟩,⟨Z512,(R u124 (R u92 Z1429 92) 124),(R (R (R u109 Z2323 109) u111 111) u125 125),Z3928⟩,⟨Z780,(R u63 Z1569 63),Z2594,Z4011⟩,⟨Z966,(R Z1877 u45 45),(R Z2933 u185 185),Z4092⟩⟩,⟨⟨(R Z295 u66 66),Z1245,(R u98 Z2160 98),Z3496⟩,⟨(R Z560 u79 79),Z1478,(R u109 Z2362 109),Z3948⟩,⟨Z796,(R u34 (R u1 Z1668 1) 34),(R Z2671 u60 60),Z4031⟩,⟨Z1037,(R u98 Z1949 98),(R u124 Z2994 124),Z4113⟩⟩⟩,⟨⟨⟨⟨(R u65 Z116 65),Z4146,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1120 82),Z2020,(R u63 Z3125 63)⟩,⟨(R Z350 u79 79),(R u92 (R u82 Z1316 82) 92),(R (R Z2222 u111 111) u123 123),Z3868⟩,⟨Z652,Z1519,(R Z2457 u176 176),(R Z3972 u79 79)⟩,⟨(R u82 (R u65 Z859 65) 82),Z1764,Z2793,Z4054⟩⟩,⟨⟨Z185,Z1189,Z2053,(R (R Z3224 u125 125) u128 128)⟩,⟨(R u65 Z446 65),(R Z1367 u155 155),(R u124 Z2261 124),Z3914⟩,⟨Z721,Z1542,Z2512,Z3992⟩,⟨Z934,(R u98 Z1827 98),(R (R Z2881 u55 55) u184 184),(R Z4074 u117 117)⟩⟩,⟨⟨(R u65 Z237 65),Z1223,Z2106,(R u63 Z3266 63)⟩,⟨Z519,(R u124 (R u92 Z1436 92) 124),(R (R (R u109 Z2328 109) u111 111) u125 125),Z3934⟩,⟨Z784,Z1606,(R (R Z2620 u55 55) u179 179),Z4018⟩,⟨(R u18 Z983 18),(R u109 Z1893 109),(R Z2938 u185 185),Z4096⟩⟩,⟨⟨Z308,Z1259,Z2178,Z3613⟩,⟨Z565,(R Z1494 u95 95),Z2367,Z3954⟩,⟨Z816,(R u98 (R u65 Z1694 65) 98),(R u124 Z2690 124),Z4036⟩,⟨Z1052,(R (R Z1979 u55 55) u167 167),(R u124 Z3003 124),Z4118⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),Z4133,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1075 u117 117),(R u119 Z1987 119),(R u63 Z3030 63)⟩,⟨Z318,Z1273,(R Z2193 u171 171),Z3651⟩,⟨(R u92 Z607 92),(R (R Z1499 u95 95) u125 125),Z2374,Z3960⟩,⟨Z821,(R u98 Z1735 98),Z2709,Z4042⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4154,(R u65 Z127 65),(R u65 Z127 65)⟩,(R (R Z1153 u55 55) u151 151),Z2039,(R u63 Z3139 63)⟩,⟨Z400,(R u92 (R u82 Z1328 82) 92),Z2236,Z3900⟩,⟨(R Z665 u79 79),Z1529,Z2472,(R Z3977 u79 79)⟩,⟨(R u82 Z902 82),Z1780,(R Z2802 u117 117),Z4061⟩⟩,⟨⟨Z194,Z1200,Z2058,(R u63 Z3232 63)⟩,⟨Z455,(R u92 Z1421 92),(R u124 Z2268 124),Z3921⟩,⟨(R Z747 u143 143),Z1552,(R u34 (R u18 Z2557 18) 34),Z4000⟩,⟨Z949,(R u98 Z1838 98),(R u119 Z2889 119),Z4080⟩⟩,⟨⟨Z276,Z1228,(R u98 Z2145 98),(R u63 Z3274 63)⟩,⟨Z542,(R u92 Z1441 92),Z2348,(R Z3940 u79 79)⟩,⟨Z789,(R u92 Z1643 92),(R u119 Z2632 119),Z4023⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z4103⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4137,(R u65 Z29 65),(R u65 Z29 65)⟩,(R u82 Z1107 82),Z1997,(R u63 Z3037 63)⟩,⟨Z332,Z1282,Z2200,Z3773⟩,⟨Z619,Z1504,(R u63 Z2390 63),(R Z3964 u79 79)⟩,⟨(R Z825 u79 79),(R u98 Z1740 98),(R (R Z2726 u55 55) u181 181),Z4046⟩⟩,⟨⟨⟨Z139,(R Z4159 u117 117),Z139,Z139⟩,(R u119 Z1168 119),Z2043,(R Z3198 u190 190)⟩,⟨Z404,Z1355,Z2253,Z3905⟩,⟨Z690,Z1534,(R (R Z2482 u111 111) u128 128),Z3982⟩,⟨(R u82 Z910 82),Z1792,(R u127 (R u119 Z2841 119) 127),Z4066⟩⟩,⟨⟨(R u65 Z221 65),Z1212,(R u109 Z2091 109),(R u63 Z3237 63)⟩,⟨Z498,(R u92 Z1426 92),(R u109 Z2309 109),Z3925⟩,⟨Z777,(R u63 Z1563 63),(R u98 (R u82 Z2583 82) 98),(R Z4008 u117 117)⟩,⟨Z963,Z1850,Z2901,Z4086⟩⟩,⟨⟨Z288,Z1235,(R u98 Z2154 98),Z3327⟩,⟨Z554,(R Z1470 u157 157),(R u109 Z2358 109),Z3945⟩,⟨Z793,Z1659,Z2647,Z4028⟩,⟨Z1023,(R u98 Z1943 98),Z2972,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4142,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z1114 82),Z2013,(R u124 (R u92 Z3113 92) 124)⟩,⟨Z345,Z1288,(R Z2218 u111 111),Z3848⟩,⟨Z632,Z1513,(R u63 Z2402 63),(R Z3968 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),Z1751,Z2757,Z4051⟩⟩,⟨⟨⟨Z174,Z4166,Z174,Z174⟩,Z1182,Z2047,Z3220⟩,⟨(R u65 Z440 65),(R (R Z1363 u28 28) u155 155),(R u124 Z2257 124),Z3911⟩,⟨Z718,Z1539,(R Z2487 u128 128),Z3987⟩,⟨Z917,(R u34 Z1810 34),(R u119 (R Z2855 u117 117) 119),Z4071⟩⟩,⟨⟨(R u65 Z231 65),Z1216,(R u109 Z2097 109),(R u63 Z3243 63)⟩,⟨Z513,(R u124 (R u92 Z1430 92) 124),(R (R u109 Z2324 109) u111 111),Z3929⟩,⟨Z781,(R u63 Z1571 63),Z2603,Z4012⟩,⟨Z967,(R u109 Z1880 109),(R Z2934 u185 185),(R Z4093 u117 117)⟩⟩,⟨⟨(R Z296 u66 66),Z1247,(R u98 Z2161 98),Z3506⟩,⟨(R Z561 u79 79),Z1479,(R u109 Z2363 109),Z3949⟩,⟨Z797,(R u34 (R u1 Z1669 1) 34),(R u124 Z2678 124),Z4033⟩,⟨Z1038,(R u98 Z1950 98),(R u124 Z2995 124),Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4148,(R u65 Z117 65),(R u65 Z117 65)⟩,(R u82 Z1121 82),Z2021,(R u63 Z3126 63)⟩,⟨(R Z351 u79 79),(R u82 Z1319 82),Z2223,Z3895⟩,⟨(R u109 Z653 109),Z1520,(R Z2458 u176 176),(R Z3973 u79 79)⟩,⟨(R u82 (R u65 Z862 65) 82),Z1765,Z2794,Z4056⟩⟩,⟨⟨Z186,Z1190,Z2054,(R (R Z3225 u125 125) u128 128)⟩,⟨(R u65 Z447 65),(R u92 Z1369 92),Z2262,Z3915⟩,⟨Z722,Z1545,(R Z2537 u117 117),Z3994⟩,⟨Z935,(R u98 Z1828 98),(R (R Z2883 u55 55) u184 184),Z4075⟩⟩,⟨⟨(R u65 Z238 65),Z1224,(R u109 Z2109 109),(R u63 Z3267 63)⟩,⟨Z522,(R u92 Z1437 92),Z2329,(R Z3935 u117 117)⟩,⟨Z785,(R (R Z1628 u28 28) u160 160),(R u119 Z2621 119),Z4019⟩,⟨(R u82 Z997 82),(R Z1901 u117 117),Z2948,Z4097⟩⟩,⟨⟨Z309,Z1262,Z2180,Z3633⟩,⟨(R (R Z591 u28 28) u140 140),(R (R Z1495 u95 95) u125 125),Z2368,Z3955⟩,⟨Z817,(R u98 (R u65 Z1695 65) 98),(R u124 Z2691 124),Z4037⟩,⟨Z1057,(R (R Z1982 u55 55) u167 167),(R u124 Z3004 124),(R Z4119 u117 117)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4134,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1076,Z1988,(R u63 Z3031 63)⟩,⟨Z320,Z1274,(R Z2195 u171 171),Z3670⟩,⟨(R u92 Z611 92),Z1500,Z2375,(R Z3961 u79 79)⟩,⟨Z822,(R u98 Z1736 98),(R (R Z2721 u55 55) u181 181),Z4043⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4155,(R u65 Z128 65),(R u65 Z128 65)⟩,(R (R Z1154 u55 55) u151 151),Z2040,Z3177⟩,⟨Z401,(R u92 (R u82 Z1329 82) 92),Z2241,Z3901⟩,⟨Z671,Z1530,Z2474,(R Z3978 u79 79)⟩,⟨(R u82 Z906 82),Z1781,(R Z2804 u117 117),Z4062⟩⟩,⟨⟨(R u1 Z211 1),Z1202,Z2059,(R u63 Z3233 63)⟩,⟨Z486,(R u92 Z1423 92),(R u124 Z2269 124),Z3922⟩,⟨(R Z748 u143 143),(R u63 Z1557 63),(R u34 (R u18 Z2560 18) 34),Z4004⟩,⟨Z951,(R u98 Z1839 98),(R u119 Z2891 119),Z4081⟩⟩,⟨⟨Z277,Z1229,(R u98 Z2148 98),Z3317⟩,⟨Z546,Z1447,Z2349,Z3942⟩,⟨Z790,(R u92 Z1644 92),(R u119 Z2633 119),Z4025⟩,⟨(R u92 (R u82 Z1010 82) 92),(R u98 Z1937 98),(R (R Z2964 u123 123) u125 125),Z4105⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4138,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u82 Z1108 82),(R u119 Z2000 119),(R Z3042 u60 60)⟩,⟨Z333,Z1283,Z2205,Z3774⟩,⟨Z620,Z1507,(R u63 Z2392 63),(R Z3965 u79 79)⟩,⟨(R Z826 u79 79),(R u98 Z1742 98),Z2753,Z4047⟩⟩,⟨⟨⟨Z158,(R Z4161 u117 117),Z158,Z158⟩,(R u119 Z1171 119),Z2044,(R Z3199 u190 190)⟩,⟨Z405,Z1356,Z2254,Z3906⟩,⟨Z700,Z1535,(R (R Z2484 u111 111) u128 128),Z3983⟩,⟨(R u82 Z912 82),Z1795,(R u127 (R u119 Z2849 119) 127),Z4067⟩⟩,⟨⟨(R u65 Z225 65),Z1213,Z2093,(R u63 Z3239 63)⟩,⟨(R Z509 u66 66),(R u124 (R u92 Z1427 92) 124),(R u109 Z2311 109),Z3926⟩,⟨Z778,(R u63 Z1566 63),(R u98 (R u82 Z2586 82) 98),Z4009⟩,⟨Z964,Z1852,(R Z2911 u128 128),Z4090⟩⟩,⟨⟨Z289,Z1236,(R u98 Z2157 98),Z3328⟩,⟨Z558,(R Z1471 u157 157),(R u109 Z2359 109),Z3946⟩,⟨Z794,(R u34 (R u1 Z1663 1) 34),Z2653,(R Z4029 u117 117)⟩,⟨Z1025,(R u98 Z1944 98),(R Z2989 u60 60),Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4144 u117 117),(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1115 82),Z2016,(R u124 (R u92 Z3117 92) 124)⟩,⟨(R Z347 u79 79),(R u18 Z1297 18),(R (R Z2219 u111 111) u123 123),Z3857⟩,⟨Z650,Z1515,Z2435,(R Z3969 u79 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z1752,Z2762,Z4052⟩⟩,⟨⟨Z176,Z1186,Z2051,Z3222⟩,⟨(R u65 Z441 65),(R (R Z1364 u28 28) u155 155),Z2258,Z3912⟩,⟨Z719,Z1540,Z2488,Z3988⟩,⟨Z922,(R u34 Z1813 34),Z2859,Z4072⟩⟩,⟨⟨(R u65 Z232 65),Z1217,(R u109 Z2102 109),(R u63 Z3246 63)⟩,⟨Z517,(R u92 Z1432 92),(R (R (R u109 Z2325 109) u111 111) u125 125),Z3931⟩,⟨Z782,(R u63 Z1572 63),(R (R Z2615 u55 55) u179 179),Z4016⟩,⟨Z969,Z1882,(R Z2935 u185 185),(R Z4094 u117 117)⟩⟩,⟨⟨(R Z298 u66 66),Z1248,Z2166,Z3553⟩,⟨(R Z563 u79 79),Z1481,(R u109 Z2364 109),Z3950⟩,⟨Z814,(R u98 (R u65 Z1689 65) 98),(R u124 Z2681 124),Z4034⟩,⟨Z1039,Z1955,Z2997,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u65 Z118 65),Z4151,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1126,Z2025,(R u63 Z3128 63)⟩,⟨(R Z352 u79 79),(R u82 Z1322 82),Z2224,Z3896⟩,⟨(R u109 Z654 109),Z1521,(R Z2459 u176 176),(R Z3974 u79 79)⟩,⟨(R u82 (R u65 Z864 65) 82),Z1768,Z2795,Z4058⟩⟩,⟨⟨(R Z190 u66 66),Z1191,Z2055,(R (R Z3226 u125 125) u128 128)⟩,⟨(R u65 Z449 65),(R u92 Z1370 92),(R u124 Z2265 124),Z3917⟩,⟨Z723,Z1546,Z2538,Z3995⟩,⟨Z936,(R u98 Z1829 98),(R (R Z2884 u55 55) u184 184),Z4076⟩⟩,⟨⟨(R u65 Z239 65),Z1225,Z2114,(R u63 Z3268 63)⟩,⟨Z530,(R u124 (R u92 Z1438 92) 124),Z2341,Z3936⟩,⟨Z786,(R (R Z1629 u28 28) u160 160),Z2623,Z4020⟩,⟨(R u92 (R u82 Z998 82) 92),Z1905,Z2958,Z4098⟩⟩,⟨⟨Z310,Z1265,Z2190,Z3639⟩,⟨Z596,(R (R Z1496 u95 95) u125 125),Z2369,(R Z3956 u117 117)⟩,⟨Z818,(R u34 (R Z1729 u2 2) 34),(R u124 Z2693 124),Z4038⟩,⟨Z1063,(R (R Z1983 u55 55) u167 167),Z3010,Z4120⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
