import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1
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
private def s2574522 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 126458199326806) (lf 90119) (lf 90119)) (lf 32438747488267) (lf 15906513101) (lf 8121147495)) (node (lf 43433863553039) (lf 132503030833297) (lf 5704933397) (lf 3293443)) (node (lf 30238247673863) (lf 1116998273120764056) (lf 16980353229) (lf 126454038577176)) (node (lf 990895282651824268) (lf 106115490054320) (lf 1941613) (lf 105564793733166))) (node (node (node (lf 10134560903) (lf 16912449637) (lf 10134560903) (lf 10134560903)) (lf 11879686315) (lf 114912858300559) (lf 16712114409)) (node (lf 113811198697607) (lf 1089973376486105250) (lf 14430134471) (lf 3350935)) (node (lf 31337759285257) (lf 35738222026805) (lf 106993846205060452603936802) (lf 10469810204)) (node (lf 35736342732817) (lf 47834057990151) (lf 7449960495) (lf 14362001462))) (node (node (lf 900812294652502150) (lf 4058562945234340462606) (lf 132505178595529) (lf 576529479565541436)) (node (lf 936845489248256136) (lf 12685058197) (lf 2040009) (lf 3285391)) (node (lf 32437673615371) (lf 139101174472891) (lf 127558852821190) (lf 119857371365406)) (node (lf 1482921) (lf 1646791) (lf 132506990739664) (lf 12483117114))) (node (node (lf 24740957921293) (lf 62126769446957) (lf 50033618214931) (lf 974943)) (node (lf 46731190542357) (lf 66524816023607) (lf 14698504347) (lf 126453501706256)) (node (lf 120409073868947) (lf 4362592287) (lf 136904835915945) (lf 14362001443)) (node (lf 3825541159) (lf 113813212455051) (lf 66528306159669) (lf 14630469699)))) (node (node (node (node (lf 1138823) (lf 136353804124246) (lf 1138823) (lf 1138823)) (lf 90068884478223274941366282) (lf 15906480269) (lf 7986896983)) (node (lf 113809185431691) (lf 132504104607889) (lf 14832804051) (lf 3178789)) (node (lf 118207768879251) (lf 279256166205636650) (lf 139103053652125) (lf 136349643374616)) (node (lf 10671571094) (lf 581699) (lf 110016382146554406048989228) (lf 119858445107246))) (node (node (node (lf 13355835527) (lf 136354877866086) (lf 13355835527) (lf 13355835527)) (lf 12685025453) (lf 936862535504150670) (lf 2072819)) (node (lf 1187857) (lf 4094074931) (lf 118211594469526) (lf 3342661)) (node (lf 10268893333) (lf 68723570860085) (lf 827491) (lf 133051376877596)) (node (lf 352291) (lf 127007486189767) (lf 1974385) (lf 868406))) (node (node (lf 9597722763) (lf 96218744414351) (lf 132505178595473) (lf 16980549821)) (node (lf 10134659219) (lf 31339772796967) (lf 1117010369560772760) (lf 3219847)) (node (lf 102815008792731) (lf 106115557138589) (lf 127008761233574) (lf 131951999451166)) (node (lf 30239724216359) (lf 15638077641) (lf 1085497268139327664) (lf 138550948364346))) (node (node (lf 112709673787531) (lf 62126769446929) (lf 118211795902611) (lf 778303)) (node (lf 99516339626131) (lf 66524279119897) (lf 68725718605901) (lf 136349106503696)) (node (lf 33537050976269) (lf 4228309039) (lf 1117020816129196200) (lf 15436374118)) (node (lf 12416524455) (lf 119860459298954) (lf 139104933028083) (lf 16643981379)))) (node (node (node (node (lf 1335435) (lf 131956025983066) (lf 1335435) (lf 1335435)) (lf 6862972516324592599178) (lf 44535523139599) (lf 7986667575)) (node (lf 96217938927759) (lf 1466419) (lf 16443482325) (lf 3309861)) (node (lf 118208171532435) (lf 12685107379) (lf 6376087583) (lf 10940022812)) (node (lf 18144022470681) (lf 11953940565911115726914) (lf 131957301805228) (lf 131953073193006))) (node (node (node (lf 7305658333200028598407) (lf 16643981418) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 15906349229) (lf 1712209) (lf 1990843)) (node (lf 97316511015053) (lf 7852236853) (lf 1761481) (lf 3277139)) (node (lf 12416393353) (lf 68723839311925) (lf 1892455) (lf 10940039198)) (node (lf 1400995) (lf 118211393151111) (lf 4722875450107926216752) (lf 16912449590))) (node (node (lf 10403045515) (lf 96218677297294) (lf 14027399313) (lf 139104664395965)) (node (lf 10403111059) (lf 4353710855362368126998) (lf 423388948615282714) (lf 10939924496)) (node (lf 102814874558603) (lf 139101174472861) (lf 66527500754985) (lf 11677319203)) (node (lf 88859811120682653817520134) (lf 15638012041) (lf 531488535422451762) (lf 126456722931776))) (node (node (lf 112711552966797) (lf 106114751783081) (lf 120410953375891) (lf 8658067521)) (node (lf 117110136348821) (lf 106115288703129) (lf 14832853205) (lf 10939990040)) (node (lf 103914386186381) (lf 35738222010417) (lf 61030211084331) (lf 16107462768)) (node (lf 15637815465) (lf 7315497035) (lf 139104933028053) (lf 126457662455886)))) (node (node (node (node (lf 2617319431) (lf 868453) (lf 2617319431) (lf 2617319431)) (lf 3288703019) (lf 4058707078566841499662) (lf 576527280676700264)) (node (lf 113810124955787) (lf 92487031301390908245950482) (lf 531476438915366982) (lf 3326251)) (node (lf 963853893275631750) (lf 12550824107) (lf 1810641) (lf 105563585773596)) (node (lf 35736342749209) (lf 14228750536) (lf 7584211023) (lf 12482723894))) (node (node (node (lf 92919001325703) (lf 138554572243056) (lf 92919001325703) (lf 92919001325703)) (lf 61026049810471) (lf 14027448525) (lf 70926889558077)) (node (lf 114910844559501) (lf 12148170901) (lf 16711868569) (lf 3342691)) (node (lf 50029859676187) (lf 95509714830349899516968988) (lf 4353927054535982596134) (lf 105563719991326)) (node (lf 1384611) (lf 1035941177416278150) (lf 132507057856721) (lf 117660227125306))) (node (node (lf 13624369291) (lf 35737416622097) (lf 1728595) (lf 1056879)) (node (lf 14161240211) (lf 35737953558581) (lf 14832853195) (lf 105562780467216)) (node (lf 120407194820755) (lf 9298010295745849426076) (lf 136905372803303) (lf 12482723875)) (node (lf 783718705347707014) (lf 50033081278475) (lf 16309313747) (lf 136352327729216))) (node (node (lf 1171471) (lf 132504104607919) (lf 1089988771796639890) (lf 3162371)) (node (lf 30238247673875) (lf 136902151184553) (lf 121510733455517) (lf 105563317338136)) (node (lf 990878240020267148) (lf 4722659250934311682080) (lf 495455339820105802) (lf 16644333688)) (node (lf 1400875) (lf 14832738507) (lf 1117027414004367540) (lf 136353267253326))))) (node (node (node (node (node (lf 155655) (lf 14362165334) (lf 155655) (lf 155655)) (lf 58827831894059) (lf 14027432077) (lf 8121147479)) (node (lf 43433863667727) (lf 106114751733905) (lf 7852499029) (lf 3350935)) (node (lf 47832447000599) (lf 1116994424494424216) (lf 14832738461) (lf 10201415704)) (node (lf 1302559) (lf 12953551032) (lf 68727060930667) (lf 11677491246))) (node (node (node (lf 13355786375) (lf 15435907174) (lf 13355786375) (lf 13355786375)) (lf 12684992683) (lf 114912858267791) (lf 16712114361)) (node (lf 113811198828687) (lf 1089970077883973778) (lf 14430134423) (lf 3178821)) (node (lf 144128933447761928) (lf 35738222026797) (lf 106994141352965631956762658) (lf 126454307012636)) (node (lf 35736342700049) (lf 98531217785703672605851654) (lf 7449927759) (lf 14630469686))) (node (node (lf 900812294652559497) (lf 97318524510375) (lf 114912858284177) (lf 576529479028670524)) (node (lf 936845489248239752) (lf 16443220149) (lf 1646745) (lf 3342709)) (node (lf 50031738740763) (lf 103916399665309) (lf 127558852821158) (lf 10604027934)) (node (lf 1482925) (lf 15638012103) (lf 132506990739632) (lf 131953878499386))) (node (node (lf 42333143965709) (lf 62125695672337) (lf 102158438002440724053245970) (lf 974911)) (node (lf 10182981059645553156114) (lf 66524279136297) (lf 990912328639266970) (lf 9664544784)) (node (lf 120409073868939) (lf 4228341815) (lf 136905372803273) (lf 14362632278)) (node (lf 3825606697) (lf 120410282221707) (lf 68727597867093) (lf 15435874371)))) (node (node (node (node (lf 1204359) (lf 138552827412566) (lf 1204359) (lf 1204359)) (lf 102816082665643) (lf 8707854109071898132620) (lf 7986896951)) (node (lf 87420906365063) (lf 7084346957107568115856) (lf 1810645) (lf 3195173)) (node (lf 87421443301511) (lf 279256166205636634) (lf 9298154428528259072156) (lf 138548666662936)) (node (lf 10671571086) (lf 614467) (lf 139104396091597) (lf 11677769774))) (node (node (node (lf 11208417415) (lf 138553901154406) (lf 11208417415) (lf 11208417415)) (lf 11879686285) (lf 114363102478478) (lf 2072795)) (node (lf 44532435656719) (lf 3557187605) (lf 1761493) (lf 3162439)) (node (lf 10268893321) (lf 33539064438813) (lf 860261) (lf 136349911810076)) (node (lf 417827) (lf 113812943986823) (lf 62129722695729) (lf 16107044918))) (node (node (lf 10403029131) (lf 96768768688294) (lf 16174948557) (lf 16980484317)) (node (lf 10403094675) (lf 65424767508531) (lf 1794139) (lf 83572547584016)) (node (lf 120407194837147) (lf 139101174472885) (lf 1908841) (lf 133051511095326)) (node (lf 30239724199943) (lf 14027399305) (lf 1990771) (lf 113262583201856))) (node (node (lf 112710479093899) (lf 106114751783085) (lf 133605361361107) (lf 576525630872207422)) (node (lf 117108525670547) (lf 66524816023593) (lf 51133398229021) (lf 138548129792016)) (node (lf 3394471143134332141588) (lf 4228309023) (lf 1117024664621220008) (lf 868387)) (node (lf 15637749927) (lf 119860593516682) (lf 136905641320661) (lf 16912449603)))) (node (node (node (node (lf 1335443) (lf 133055537627226) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 44535523106831) (lf 2039929)) (node (lf 113810124972175) (lf 32439284441139) (lf 1761367) (lf 3326245)) (node (lf 118208171532423) (lf 103916399583387) (lf 6376054863) (lf 95667980976156)) (node (lf 18144022470673) (lf 1679561) (lf 138554371571884) (lf 133052584837166))) (node (node (node (lf 13745036271623) (lf 16912449642) (lf 13745036271623) (lf 13745036271623)) (lf 15906218125) (lf 62127843434573) (lf 1794235)) (node (lf 114908697059469) (lf 7852171285) (lf 2040023) (lf 3318163)) (node (lf 828746454143238280) (lf 35738221912093) (lf 57731273252903) (lf 95668115193886)) (node (lf 1466531) (lf 127007486173319) (lf 4169459615997977296944) (lf 105565599039546))) (node (node (lf 11476787339) (lf 1450033) (lf 132505178546321) (lf 139104127525053)) (node (lf 12013723795) (lf 4353710855362368028694) (lf 423388948615217178) (lf 95667175669776)) (node (lf 120407060603019) (lf 139100905971869) (lf 66528037642313) (lf 11678277678)) (node (lf 96218610196615) (lf 1663051) (lf 531488535422320690) (lf 12885770304))) (node (node (lf 774704907479523466) (lf 97318524493969) (lf 133605092909203) (lf 8658034801)) (node (lf 954862087250813074) (lf 136902151184565) (lf 14832853197) (lf 95667712540696)) (node (lf 121508719730837) (lf 2398355985748246003744) (lf 59930564976683) (lf 16241279011)) (node (lf 12416524425) (lf 7315628109) (lf 139104933028021) (lf 13825294414)))) (node (node (node (node (lf 4764803079) (lf 16107044965) (lf 4764803079) (lf 4764803079)) (lf 3020251149) (lf 4058707078566841466894) (lf 4722911483303528562744)) (node (lf 113811198697611) (lf 92487031319405306755432466) (lf 531476438915366934) (lf 3162419)) (node (lf 963857191877664902) (lf 12550758555) (lf 1802448) (lf 113260167282716)) (node (lf 35736342749201) (lf 1630279) (lf 7584210991) (lf 12885426230))) (node (node (node (lf 110511187435657) (lf 136355683172466) (lf 110511187435657) (lf 110511187435657)) (lf 4058562945784431853606) (lf 132505178595533) (lf 68727329366077)) (node (lf 792713258540826760) (lf 12685090997) (lf 2040021) (lf 3342697)) (node (lf 50029725442067) (lf 106115557187765) (lf 4353927053985891008550) (lf 10603749406)) (node (lf 1417379) (lf 1035945575462789254) (lf 132507057856689) (lf 119859250413626))) (node (node (lf 13624500363) (lf 62126769446959) (lf 50033618231379) (lf 1056863)) (node (lf 14161436819) (lf 31339772813337) (lf 121510733373595) (lf 113259361976336)) (node (lf 102815008776331) (lf 4362592315) (lf 132506789404873) (lf 12483584058)) (node (lf 1035920284480454790) (lf 58829979607051) (lf 1099011914909499570) (lf 138551351017536))) (node (node (lf 43431850270727) (lf 132503030849681) (lf 1089990970819895442) (lf 3187075)) (node (lf 47830433718291) (lf 136902151184537) (lf 121510733389981) (lf 113259898847256)) (node (lf 990895282651873428) (lf 4722659250934043246624) (lf 495455339820105770) (lf 16912769148)) (node (lf 32438747504683) (lf 15906480331) (lf 1135041812513849524) (lf 138552290541646))))) (node (node (node (node (node (lf 286727) (lf 131955757547606) (lf 286727) (lf 286727)) (lf 58827026554891) (lf 15906611405) (lf 8121147447)) (node (lf 87420906365067) (lf 132504104607913) (lf 522468140014780436) (lf 3178773)) (node (lf 47832447049751) (lf 1116998273120665752) (lf 16980353181) (lf 131951596797976)) (node (lf 87421577519247) (lf 12953551024) (lf 68727060930637) (lf 113261375242286))) (node (node (node (lf 10134610055) (lf 131956831289446) (lf 10134610055) (lf 10134610055)) (lf 11611234445) (lf 113813078204559) (lf 16712016057)) (node (lf 7600770206283894702214) (lf 1482805) (lf 14430036119) (lf 3195205)) (node (lf 252219172996694036) (lf 35738222026781) (lf 15436898466) (lf 10469851164)) (node (lf 10625612834976808763408) (lf 98531217821732469624815622) (lf 7449927727) (lf 827446))) (node (node (lf 1138699) (lf 97318524510351) (lf 16174948559) (lf 563013732344234044)) (node (lf 1204243) (lf 16443154581) (lf 2039961) (lf 3252619)) (node (lf 87421711769747) (lf 103916399599773) (lf 1044962122311188646) (lf 126454441230366)) (node (lf 98967590600866) (lf 13490512009) (lf 132506990543024) (lf 133053390143546))) (node (node (lf 86321394720907) (lf 35737416572945) (lf 120410953392339) (lf 909407)) (node (lf 86321931657363) (lf 66524279136281) (lf 1810525) (lf 131951059927056)) (node (lf 8043618171440365453450) (lf 4228341807) (lf 136905372803241) (lf 14630469667)) (node (lf 7046897705) (lf 120410416439435) (lf 68727597867061) (lf 868419)))) (node (node (node (node (lf 1335431) (lf 126458467762266) (lf 1335431) (lf 1335431)) (lf 96218878664843) (lf 1695823) (lf 7986798679)) (node (lf 96216999387271) (lf 8855234388183685070992) (lf 2007253) (lf 3227941)) (node (lf 118208171548823) (lf 279256166205571098) (lf 6376087639) (lf 86871887822876)) (node (lf 10671538318) (lf 680003) (lf 139104396091565) (lf 126455514972206))) (node (node (node (lf 13355901063) (lf 16107044970) (lf 13355901063) (lf 13355901063)) (lf 15906250925) (lf 114363102445710) (lf 2072763)) (node (lf 1771031555610981269512) (lf 4094107701) (lf 16711868629) (lf 3211591)) (node (lf 12416393367) (lf 68723570860077) (lf 893029) (lf 138548935098396)) (node (lf 811043) (lf 127008023060679) (lf 70926084186161) (lf 16241279030))) (node (node (lf 11476770955) (lf 96768768688270) (lf 14027432081) (lf 16980484285)) (node (lf 12013707411) (lf 65424633258023) (lf 50033349713947) (lf 85771570872336)) (node (lf 102814874558611) (lf 106115557073053) (lf 66528037642343) (lf 136350046027806)) (node (lf 56628540203047) (lf 1908937) (lf 64329148424243) (lf 117660629778496))) (node (node (lf 95118293082253) (lf 97318524526737) (lf 120410819158163) (lf 8658067577)) (node (lf 99516339658901) (lf 66524816023577) (lf 68725718605853) (lf 85772107743256)) (node (lf 3394471143134332141580) (lf 4228243487) (lf 61030211084387) (lf 1335402)) (node (lf 12416589993) (lf 1679437) (lf 136905641320629) (lf 117661569302606)))) (node (node (node (node (lf 89070240874630) (lf 136354072559706) (lf 89070240874630) (lf 89070240874630)) (lf 783720904639398026) (lf 61028197556295) (lf 66528440393785)) (node (lf 113811198713999) (lf 32439284424723) (lf 52232641470487) (lf 3162407)) (node (lf 711652314142883974) (lf 12685107371) (lf 6376054815) (lf 10469425180)) (node (lf 35736342749213) (lf 1745097) (lf 7584211051) (lf 136351119769646))) (node (node (node (lf 40133852274697) (lf 133057014022256) (lf 40133852274697) (lf 40133852274697)) (lf 1433647) (lf 62127843434569) (lf 138554707230906)) (node (lf 97316511015049) (lf 12416622771) (lf 1761433) (lf 3162467)) (node (lf 1269787) (lf 68723839311901) (lf 61029808136231) (lf 10603642910)) (node (lf 1859747) (lf 127008023044231) (lf 4722875450107926020144) (lf 12482797626))) (node (node (lf 13624270987) (lf 62125695688749) (lf 16174948497) (lf 1139544861982818492)) (node (lf 14161207443) (lf 4353710854812276670486) (lf 423388398255423514) (lf 9664118800)) (node (lf 120409073885339) (lf 139100905906333) (lf 66528037642281) (lf 442403)) (node (lf 127005338443943) (lf 50033081294923) (lf 531487984525656114) (lf 131954281152576))) (node (node (lf 918828891648401546) (lf 132503030849705) (lf 1089990970954121427) (lf 8658034753)) (node (lf 954862087519248530) (lf 136901614280857) (lf 16980353243) (lf 10200989720)) (node (lf 121508719730829) (lf 4722659250934311747632) (lf 61030076801067) (lf 16241680498)) (node (lf 15637881001) (lf 7315496973) (lf 136905641074869) (lf 131955220676686)))) (node (node (node (node (lf 4764852231) (lf 16241279077) (lf 4764852231) (lf 4764852231)) (lf 7315234859) (lf 4058707078016750108686) (lf 576527280676700216)) (node (lf 96217938911367) (lf 102816485367955) (lf 531476438915268630) (lf 3277107)) (node (lf 963857191810515078) (lf 846779546229620890) (lf 1859683) (lf 117658213859356)) (node (lf 18143888220177) (lf 47834058006599) (lf 7449960551) (lf 548918))) (node (node (node (lf 110512261177481) (lf 138554706460786) (lf 110512261177481) (lf 110512261177481)) (lf 4058562945784431853582) (lf 114912858316945) (lf 576529479565672540)) (node (lf 936828446616682632) (lf 12416622741) (lf 1745049) (lf 3244397)) (node (lf 50031738724379) (lf 106115557187757) (lf 128108608413863) (lf 113260301500446)) (node (lf 1482915) (lf 1646665) (lf 132507057660081) (lf 12483076154))) (node (node (lf 7453250302387237781643) (lf 62125695688721) (lf 47834460741651) (lf 1056831)) (node (lf 7748434236364146507923) (lf 35737953558569) (lf 120410684874907) (lf 117657408552976)) (node (lf 120407194820747) (lf 4362592311) (lf 132506789404841) (lf 12886237248)) (node (lf 1035923583015338118) (lf 99740291179273090748661770) (lf 2007157) (lf 13825065027))) (node (node (lf 25840603766799) (lf 106114751766673) (lf 1744981) (lf 3195139)) (node (lf 30238650343447) (lf 136901614182553) (lf 16980353237) (lf 117657945423896)) (node (lf 990895282651873420) (lf 106115557171377) (lf 495455339819909162) (lf 11677384750)) (node (lf 58827026571307) (lf 13758980237) (lf 1135043461982617780) (lf 119861129461846))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 133055269191766) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 58827831861259) (lf 14832738445) (lf 7986896999)) (node (lf 96216999387275) (lf 132503030800529) (lf 1745107) (lf 3326241)) (node (lf 87421443301523) (lf 1531963) (lf 139103053717661) (lf 133051108442136)) (node (lf 87421510402190) (lf 12953518256) (lf 68727060930605) (lf 117659421818926))) (node (node (node (lf 11208351879) (lf 133056342933606) (lf 11208351879) (lf 11208351879)) (lf 15906218155) (lf 114363102478534) (lf 136905574121656)) (node (lf 7600842263877932630150) (lf 3825639475) (lf 118211661586583) (lf 3293509)) (node (lf 252219172996694024) (lf 68723839311931) (lf 16242204834) (lf 131951865233436)) (node (lf 319523) (lf 118211393167559) (lf 7449731119) (lf 15435874358))) (node (node (lf 2885787659) (lf 97318524477583) (lf 14027448465) (lf 16980549869)) (node (lf 5570453523) (lf 9002857885867424759956) (lf 16711753881) (lf 3187075)) (node (lf 87421711769739) (lf 139100906021021) (lf 127558852591782) (lf 10604068894)) (node (lf 1368103) (lf 1712329) (lf 132506722107568) (lf 136351925076026))) (node (node (lf 95117487743115) (lf 62126769446953) (lf 133605092925651) (lf 909375)) (node (lf 99516071190675) (lf 66524816023605) (lf 68725718605909) (lf 133050571571216)) (node (lf 1286173) (lf 4228341791) (lf 1080992019110232232) (lf 14631067738)) (node (lf 11879653543) (lf 113263389532298) (lf 112434676557187076642734132) (lf 16107044931)))) (node (node (node (node (lf 1204363) (lf 14630600794) (lf 1204363) (lf 1204363)) (lf 102816082649227) (lf 44535523139655) (lf 7986798647)) (node (lf 113809185431687) (lf 8855301943827363070096) (lf 1745045) (lf 3260709)) (node (lf 118207768879239) (lf 279255615845777434) (lf 6376087631) (lf 10469269532)) (node (lf 87421510402190) (lf 811075) (lf 138554573168812) (lf 11677810734))) (node (node (node (lf 13356032135) (lf 16241279082) (lf 13356032135) (lf 13356032135)) (lf 12684992653) (lf 113813011087502) (lf 1990875)) (node (lf 2951695242168969052168) (lf 7852204085) (lf 14430150809) (lf 3342667)) (node (lf 12416393365) (lf 68723570860061) (lf 958565) (lf 10603487262)) (node (lf 1368227) (lf 127008023109831) (lf 4722875450107926216784) (lf 16643981366))) (node (node (lf 13624254603) (lf 96768768655502) (lf 16174948553) (lf 16980353213)) (node (lf 14161191059) (lf 4353710855362368127014) (lf 423388948615282762) (lf 86871082516496)) (node (lf 120407060603027) (lf 139101174472877) (lf 66527500755017) (lf 138549069316126)) (node (lf 88859811084653856798556166) (lf 1646729) (lf 531488535422451794) (lf 119859653066816))) (node (node (lf 112710479126669) (lf 132503030849709) (lf 133605361377491) (lf 8658067569)) (node (lf 117108525703317) (lf 66524279021593) (lf 68725718556701) (lf 86871619387416)) (node (lf 103914386186389) (lf 1581121) (lf 61030211084363) (lf 16107044899)) (node (lf 11879653513) (lf 6241755211) (lf 134706483601589) (lf 119860592590926)))) (node (node (node (node (lf 1105927) (lf 138553095848026) (lf 1105927) (lf 1105927)) (lf 837764100167843978) (lf 4058707078566841499718) (lf 66528306077753)) (node (lf 96217938911371) (lf 63225878470707) (lf 65426781003847) (lf 3211559)) (node (lf 963857191877664914) (lf 12685107355) (lf 6375989279) (lf 102265050841116)) (node (lf 18144022437905) (lf 1745101) (lf 7584211047) (lf 138550143057966))) (node (node (node (lf 84122371432583) (lf 136355548954736) (lf 84122371432583) (lf 84122371432583)) (lf 61026184060971) (lf 62127843434513) (lf 2072701)) (node (lf 114910844559503) (lf 12685058227) (lf 16711868617) (lf 3309923)) (node (lf 32437673631771) (lf 68723570745373) (lf 4353927054535982596166) (lf 102265185058846)) (node (lf 10773348927599370633250) (lf 963883583378350214) (lf 4722875450107657584688) (lf 113262180548666))) (node (node (lf 11476885643) (lf 62125695688745) (lf 8855378520966094717072) (lf 1056887)) (node (lf 12013756563) (lf 1515577) (lf 121510733439131) (lf 102264245534736)) (node (lf 102815008776339) (lf 9298023808194401697964) (lf 108807751456828358694338600) (lf 1335350)) (node (lf 127005338427527) (lf 58829979639883) (lf 16443662563) (lf 133053792796736))) (node (node (lf 918828892453707914) (lf 106114751783057) (lf 981902380739747986) (lf 8657969217)) (node (lf 1237015) (lf 106115288604825) (lf 14832853149) (lf 102264782405656)) (node (lf 846763051944411276) (lf 4722659250934311747616) (lf 58830516477995) (lf 16643981347)) (node (lf 15637749897) (lf 14027432139) (lf 1135043461982863572) (lf 133054732320846)))) (node (node (node (node (lf 9597689991) (lf 16643981413) (lf 9597689991) (lf 9597689991)) (lf 7315365933) (lf 114912858300615) (lf 576527280676601912)) (node (lf 113810124955783) (lf 837768498751226002) (lf 4353854987594686316566) (lf 3244349)) (node (lf 1253401) (lf 1548349) (lf 63229100089443) (lf 119857237147676)) (node (lf 35736342732825) (lf 56630687948871) (lf 7449960527) (lf 13825065014))) (node (node (node (lf 900812294115631238) (lf 138555109113976) (lf 900812294115631238) (lf 900812294115631238)) (lf 4058562945784431820814) (lf 14027448521) (lf 576529479565672508)) (node (lf 936845489248256140) (lf 16443187381) (lf 16711852185) (lf 3260781)) (node (lf 32437673615379) (lf 106115557187741) (lf 127008828350631) (lf 117658348077086)) (node (lf 1417385) (lf 14027399367) (lf 132506789224625) (lf 126456320278586))) (node (node (lf 15944059559947) (lf 35737416605713) (lf 63228026216531) (lf 974959)) (node (lf 15944596496403) (lf 35737953558553) (lf 14698569883) (lf 119856431841296)) (node (lf 120409073901723) (lf 4362592303) (lf 136904835915977) (lf 13825761358)) (node (lf 1384489) (lf 120410416455883) (lf 68727597867123) (lf 14362001475))) (node (node (lf 43432789811215) (lf 132504104607917) (lf 7852433491) (lf 3285391)) (node (lf 47830836387863) (lf 1116998273120764072) (lf 14832803997) (lf 119856968712216)) (node (lf 8117414155484147122316) (lf 106115490054320) (lf 495454789460115498) (lf 102266258800686)) (node (lf 58827831877675) (lf 14832771277) (lf 8121147507) (lf 14362124374))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x210612e82690f01 0x2104369825b0db1 0x165c2cc87f09083 0x1e3404a86e09087) (w 0xe62422c5970b36 0xefc2154847878e 0x166c3c64849885e 0x16943c8484b904a)) (q (w 0x8f2425c84b0b2e 0x9641bd484d80fa 0x25421e842a909f 0x214e134837a90a3) (w 0x21562a686010c31 0x215e1af835d0ef9 0x21661ae82e1059d 0x211a42dc1eb0ad5))) (q (q (w 0x217e216885d87ee 0xec41cc83e10029 0x110c1cc4861874e 0x73411d443d887a) (w 0x218e12d837a8887 0x21963cd836b0e71 0x219e1ad835d0f31 0x21a62ca859d1049)) (q (w 0x21ae3ca86030f0d 0x21b630186110f5d 0x21b440486050f41 0x217e42f842e90db) (w 0x21be30086050f4d 0x21bc3d7860f1051 0x21ce101823c90e3 0x21d636e83af0dc1)))) (q (q (q (w 0x1a2434dc6c70d35 0x15a243bc1b70532 0xdd243cc3c30a7a 0xafc2fe487b864e) (w 0xd9412d823a90fb 0x1794194863e90ff 0x10042e148818cda 0x153430f48838b8e)) (q (w 0x221e300866d110b 0xdda444c2b5053d 0x13d43ed488b864e 0x15642e1488d8f9e) (w 0x2246243885c911f 0x224e3ed833f0f91 0x1eca44ac2f10389 0x224e4498351068e))) (q (q (w 0x62244bc10d0319 0x28c0c54899821a 0x22763b180149137 0x28c3cf489f812e) (w 0x25c00a48a18efa 0x22963be87571147 0x228e3bd88a30f2d 0x1d02453c35b06f1)) (q (w 0xd8c39b48a98a1a 0x53c0a980149157 0x22be3ad87bb115b 0x5443b3c7670029) (w 0x5564578155029a 0x22be40b850d1015 0x52458c77b0029 0x1d6c00a48b38eba))))) (q (q (q (q (w 0xe1c1148358916b 0x1a0c35448b78706 0xe6245cc6930722 0xebc21348bb887e) (w 0x22ee27988ba917b 0x140445fc4390a35 0x130c25e88c18732 0x140427e83989187)) (q (w 0x225617b8894918b 0x231e3c480a30fdd 0x232628785130ff9 0x143428788c30fd9) (w 0x1d9c04c87ee9197 0x233e16b82d2919b 0x1f2c468c4390731 0x1d3c28a880a91a7))) (q (q (w 0x1cf428a87ec91ab 0x1ce428a87cc91af 0x145c289873e91b3 0x14343d148d791ae) (w 0x57400a48db8f42 0x1d8c3fe88dd82b2 0xb5246fc50f0a26 0x18143cf48e1852e)) (q (w 0x18443cd48e38ff2 0x184439f48e58f9a 0x1d5c00a48e78e6a 0x23ae135838491d3) (w 0xb8440448ed869e 0x712477c7cd0f42 0xe62478c33b04e2 0x23c43be48f389e2)))) (q (q (q (w 0x23d611487990eae 0x1ee43b188f10f0d 0x2640c548f18452 0x9ac0e248f782b6) (w 0x225247cc77b0f2e 0x23ee3cc8757067a 0x1dfa47ec0a30499 0x1e6444a836904d6)) (q (w 0x19fc34e48958eb6 0x1e5a14dc68f0536 0x71233fc8f904e2 0x1a8c1c847638ec6) (w 0x1dee3bd81c491f3 0x23fe17882f70c5a 0x1f240e2834f0709 0xbc417b875b112a))) (q (q (w 0x1ec41b4867e8eb7 0x12d4262886c9203 0x1cd4302874c9207 0x1d242cc873c920b) (w 0x6dc3418692920f 0x1a4e1ae87348d07 0x1e04484c0970315 0x1e6c459836902b6)) (q (w 0x41c0c4490b8f66 0x242c487c157121b 0x243c00a490b8f66 0x22ca3abc7990eae) (w 0x55c3b349118132 0x63a489c15f02b6 0x24443e54915812e 0x245e1b487809223)))))) (q (q (q (q (q (w 0x24663e5879b0146 0x24641af835d1141 0x22cc1ae88e89233 0x5248dc15b02ae) (w 0x63a48ec15b02ae 0x17fc3eb491f8146 0x18143ec49218fb2 0x9e41c049238f36)) (q (w 0x249e0ac8188924b 0x1d3a494c44f1189 0x19b43ec492b8cda 0xebc216492d8ce2) (w 0x24c622f84d0925f 0x20e2499c6751011 0x20e249ac7fb088a 0x1f6249bc79704f2))) (q (q (w 0x200249cc6730cee 0x1d0249dc8050ab2 0x151a49ec74b08be 0x146a49fc1d50aba) (w 0x10e4215894187f2 0x9fc1c249438146 0x1c124a3c34f128b 0x1e1a4a4c70b0cde)) (q (w 0xe624a5c7330a2a 0x253628d842707f2 0xd9c3bf494f8872 0xd9439b49518e66) (w 0x3d24a8c95106da 0x1cca4a9c0cb02de 0x1cfa4aac7850a2e 0x14443fe48a99152)))) (q (q (q (w 0x1d1a454c8a90a2a 0x1cf24abc7490b2a 0x20324acc7450b46 0x1d1a4adc82708be) (w 0x1cb24aec73d0b3e 0x24f24afc327064a 0x1f5a49ec6330c62 0x18c44b0c7cf08be)) (q (w 0xcd441949638c66 0x144440a49658e4a 0x145c3fc49678e9a 0x145440449698e9a) (w 0xd841bd496b8e9a 0x1d4e3a9801492db 0x1f340ac850d0f9d 0x5246fc8df1222))) (q (q (w 0x147c3a3475f8ebe 0x83c126496f8e96 0x15a24b9c09b12e3 0x25d62e285c30792) (w 0x25de2ce85971059 0x25e61e383cd0b8d 0x25ee41685a10f21 0x25ec2cd85950f1d)) (q (w 0x25f62ef861c92f7 0x10b24bfc10305a5 0xcd41bb49818766 0x2616101830c9307) (w 0x7041804987865e 0x70c1814301860a 0xffc2c94305837e 0x164a4c4c5c70b86))))) (q (q (q (q (w 0x262e2e385c30802 0x15342d7498d83ea 0x70c17f498f8b06 0x7b41454991837e) (w 0x26561d880309327 0x20324cbc3350c81 0x173a4ccc7a3039a 0x160c31e499b88b2)) (q (w 0x267e14b85d0933b 0x524d0c2bb06b1 0x263a4d1c1130222 0xc324c7c6650cb6) (w 0xcbc32149a5865e 0x26a61018240934f 0x19e24d5c6690cca 0x1c34489ad8d8e))) (q (q (w 0x7f410289af836e 0x26ce2a5861a9363 0xb424dac5df0e99 0x125633485d3092a) (w 0x1f4a07ac48f01e9 0x1d3a4dbc83105c2 0x19e400349b5936a 0xefc1dd46798cf6)) (q (w 0x26e62ef86408cf7 0x10b24ddc5830c85 0x10c42da49bd805a 0x177c1728494937f) (w 0x270e2ef85d29383 0xb4a4e2c6690619 0xb7c16949c785ca 0x10bc33d842a9393)))) (q (q (q (w 0x272e11082168cf7 0xde24e6c251049e 0x71c16949cf84a6 0x274e129837a93a3) (w 0x275616f82e10e11 0x1e524ebc51f0afd 0xb4a4ecc7c70406 0xb9430e49db839a)) (q (w 0x277e220839893bb 0x27863348297061d 0x6324f1c5810c85 0x177c24a49e5813e) (w 0x27a6170837a93cf 0x196c4f5c32506ed 0xa5c16749ed8cd2 0x27c6170873893df))) (q (q (w 0x17e24f9c0790479 0x73411f45f9891a 0x27de07e82d093eb 0xa5c16849f985ca) (w 0x27f60e689aa93f7 0x9324ffc0f705a5 0x932500c2230452 0xa0c05d4a0383ce)) (q (w 0x281e220842c940b 0x15fa2dec5bd0b21 0x16042e04a098cca 0x28362ef87fa9417) (w 0x1d4a45dc4f11175 0x187a507c09f0146 0xf3c0614a118a96 0x19a432d88529427))))))) (q (q (q (q (q (q (w 0x2364051878090a7 0x1e4412c86e4942b 0x286611a825b142f 0x221250bc841142d) (w 0x138a50dc6610cb6 0x10e41cc84f108da 0x27c46f8911087e 0x1f2c46c842f084e)) (q (w 0x1f3428687cf0a26 0x287642085b491bf 0x237450fc48709c5 0x1d7446c88df005e) (w 0x28863e6850d0f9e 0x2852511c5c10fa9 0x3540c780791352 0x19942718a2108f2))) (q (q (w 0x144c3e581c70cd2 0x237c01788dd0fa6 0x1ecc317875d11b2 0x1f3428687cf0c66) (w 0x1e44d58a1491bf 0x13cc1cc843f0856 0x18cc3d988df09e2 0x1f3c28987cb038e)) (q (w 0x237e3e987cd0a1a 0x1f624d4c2e50fb1 0x12f425d86f91382 0xf7c33083a90732) (w 0x144c3e5850d0f9e 0x27c015818e9383 0x27040f585409443 0x1d7429381dd03b2)))) (q (q (q (w 0x1384510862b0fb6 0x236428987cb11be 0x18bc3eb879b052e 0x14343e786330f66) (w 0x3dc16a49c18f9a 0xa5c4e080a3031e 0x71c33486610f36 0x18bc3eb86330f66)) (q (w 0x237c28687cf09c2 0x23643e685130f96 0x2706255839891bf 0xee2512c4a9074e) (w 0x289e25483b98782 0x16d2514c4dd031d 0x18cc3d94a2b8b06 0x28be1d7842e945b))) (q (q (w 0x234e3e5843f11a5 0x28c646984a1084d 0xe62519c3a70731 0x13cc28d4a3589e6) (w 0x28e61978718946f 0x280a51dc54d0c35 0x12ac4694a3d80ae 0x290620688df147f)) (q (w 0x290e015802f0951 0x109a522c48b0731 0x12ac27184f31466 0x291e051842a9467) (w 0x102c31588830b1d 0xe6445684f300e6 0x14443e784ab1466 0x1ce404d8095074e))))) (q (q (q (q (w 0x79c0f5842b084e 0x7740ed8a47037e 0x237c52088bd0eba 0x9c017842880e7) (w 0x237a039ca4100e6 0x13cc479840b8962 0x1f3c52188dd09c6 0x1f2c28b850f0e72)) (q (w 0x1ce46f875d00e6 0x22cc4d580970f01 0x128c0c78079004e 0x145c39c88df038e) (w 0x1ecc3e984df08e2 0x26ae46f80730c66 0x237c4d58a310f95 0x27c0ee49ab80e6))) (q (q (w 0x1ce421588bd148e 0x143c28887cb11a6 0x237c3ae89ab0f9e 0x1f2c04f89109357) (w 0x28c602b824c9223 0x7740ed8a3d031d 0xbc1d784a71166 0x1f2c39c8911085e)) (q (w 0x11a43e7850f0a22 0x237c3ae89ab08ca 0x27843eb407380e6 0x63c48e8216894f) (w 0x1d74126805b1346 0x270248ec07311be 0x14443e789ab87be 0x6fc0f3891d0e72)))) (q (q (q (w 0xebc1d381dd03b6 0xbc03988df0eba 0xbc46e818e923b 0x23843d949e18eba) (w 0x3dc31786330fae 0x143c39c87cf13c2 0x198448e87cb0a2e 0x23863cd81c70cd2)) (q (w 0xee601784250771 0x12ac42e89410731 0x237c47083b9075a 0x26ac3e543ad80e6) (w 0x44439c85170773 0x1cc46f84710952 0x149c2a048e1875a 0x76425481eb08e6))) (q (q (w 0x1f2c39c80a31346 0x23843e7850f0a22 0x1cc02a8015075a 0x237c25888df0eba) (w 0x145c1dc87ce923b 0xee603988df0a22 0x143c470c8e10f9d 0xee439c80a30f96)) (q (w 0x5448e81dd0816 0x776039875d00aa 0x10b21dcc159031d 0x143c3e5891d947e) (w 0x237c4d183b90f9e 0x1d7400a81dd075a 0x1ce428888e08773 0x12c43ae80150772)))))) (q (q (q (q (q (w 0x70c14743b991be 0x237c206891c91c3 0x7760ee83ad875a 0x143c3e783e31381) (w 0x1cc1dc840b11be 0xee40ee87ca8773 0x77401383ac83bb 0x237c5148a42875b)) (q (w 0x774015802700e6 0x143c3e785170e72 0x288a039c3ad0f96 0x77630f8a1b0a96) (w 0x15a21d6c2510f01 0xee62e085c503e2 0xe62205c6691349 0x129c3cd48df891a))) (q (q (w 0x129e3d981350c52 0x247625584b10731 0xeb60fc82030759 0x1ecc3e98073094e) (w 0x2506172879a894f 0x4d403983ad0815 0x1f6c38c87b30fa6 0xec425443ad894e)) (q (w 0x52c45688d9094f 0x146a456c75d09ba 0x26961f483f907ee 0x22b439c85170f95) (w 0x22b602c89a50296 0xfac28b815f0e71 0x22ca1f5c0590f96 0x57c0b088d9094e)))) (q (q (q (w 0x10b226ec05909ba 0x1f3439c815710c2 0x1434288839707ee 0xfac26e87cf07d2) (w 0x1643ae88ad075a 0xfae0c78738875b 0x265226ec3ad0a2e 0x11c41cc88b3079e)) (q (w 0x28941ef83e508ca 0x13743e583df00e6 0x19a433089c689bb 0x22b622285c490c3) (w 0x23624cac4c10731 0x13761d684dd031e 0x13743e7851107d5 0x177c2e743ad875a))) (q (q (w 0x1ecc31687db07d7 0x15243e8851f13fa 0x11cc3eb85270f36 0x12cc3ec84a908b2) (w 0x1cc3ae86610fa6 0x14343e6842500f2 0x28c3c0840d1222 0x1f3c1d685110e72)) (q (w 0x15244eb87d089bb 0x199431787d70a4e 0x10941e980730eba 0x269626e87d3075a) (w 0x28544d282031459 0x13741ef87d3123a 0x25f43ed43ad875a 0x18ac4a087d709bb))))) (q (q (q (q (w 0x12cc37c87d90c5e 0x2696330865b096a 0x144c3e6850f0f9e 0xeb61d687cb1357) (w 0x196c4a0862b09b9 0x1f6437c87d70cc2 0x12a423784b50966 0x237404f842e89bb)) (q (w 0x11b448849c189c6 0x1f2c213842f11a6 0x144c3e589c108db 0x1d7426e87cd11b2) (w 0x234c21344dd875a 0x10bc4888469138f 0x1f2c1d6850d0f9a 0x1f3c28887390a1e))) (q (q (w 0x14343e684a909ba 0xe6226ec4dd0f9e 0xffc25483c70912 0xeb43e5842709ba) (w 0x2786279891c93af 0x13744eb850f0f9e 0x1f3c27889c693af 0x1f34289850d0f96)) (q (w 0x13761d684dd13ae 0x28d2205c2030815 0xf0426e49c789e2 0x1f3c27884f30732) (w 0x196c30e49d78a36 0x196c0ee49fd8cc2 0x1be43ec89410cc2 0x247425a84b3080a)))) (q (q (q (w 0x1f2c1d688bd0fa2 0x14343e6851b0a1e 0x102c3c041dd93ae 0x102e51f81dc875b) (w 0xeec00489cd0759 0x1f4c3d980730eba 0xeb41d988dc875b 0x52c38c862b0fb6)) (q (w 0x1f3c0c7813502be 0x108c20587cd0a1a 0x7741df875d0f96 0x20411e43ad89ba) (w 0xeb64d583ac8817 0x234c21c84651449 0x144428b87cf0f96 0x7741d6873911b2))) (q (q (w 0xeb60e6853883bb 0x218226ec3df1239 0xf842144539839a 0x268c3e584a5123a) (w 0x44428789110eba 0x26943e785110e72 0x196c2db486183ba 0x94c2db49418cca)) (q (w 0x143c51f88609347 0x62a430c9a50f9e 0x1364270851b0842 0x14343e785130f96) (w 0x108643088d90f9a 0x152c4d2c5830b5d 0x10c422285430faa 0xe54016842b0776)))))))) (q (q (q (q (q (q (q (w 0x35423c846d1222 0x77403986650cb6 0x108428987cb11b2 0x1f6c3ae862f0a4e) (w 0x14343e787d30c56 0x2372039c8610f9a 0x11b627189c1005a 0x234c1cc83c1084d)) (q (w 0x1cc23684f109e6 0x14343e587cf0842 0x21843e688d90a26 0x2342039c75d03ba) (w 0x199443941dd887e 0x24c21444218cd2 0x28c217446d888e 0x1d76222842688f3))) (q (q (w 0x21863b3850d1139 0xe12378c6f10029 0x2f2469c3870576 0x21405f82830082) (w 0x1c4d686a291b3 0xd401986a38722 0x49409380e101be 0xadc1c140e1833a)) (q (w 0x26ba14fc889053e 0x17f214ac293052a 0x2052444c6510586 0x5246ec7f90a1e) (w 0x143c3af41b98372 0x7b418149ab8ece 0xe624d6c3850706 0x2140c549c1889e)))) (q (q (q (w 0x1e8c287879e939b 0x1bec28786fe93af 0xe4c1cb84c8942b 0x1fbc28687ec9447) (w 0x3440c64a259192 0x187a516c18b1453 0x28d63308a338cb6 0xe0a45cc8b9036d)) (q (w 0x200a51ec3870452 0x17743204985930a 0x29061e3851a947f 0x144c4014a4989ea) (w 0x144c36d4a4b8fe6 0x144c3c34a4d8dba 0x144c3fa4a4f8f0a 0x14343dd4a51900a))) (q (q (w 0x14e440a4a538f72 0x14e63c486ff101a 0x29563fe813d0e39 0x295e400850d1019) (w 0x29663c3850d0f11 0x296e37e850d0dfd 0x160c52ec4ed0c85 0x2042530c65b14bf)) (q (w 0xe62531c8050a1a 0xf041db403d807a 0xa6e14d81b694cb 0x299e1b383270615) (w 0x19aa534c44d0a35 0xf643514a6b8bfe 0xefc2a343d587aa 0x4dc18643d98792))))) (q (q (q (q (w 0x260e338898294db 0x164a537c67506ed 0xa142e14a71880a 0x16542c1857894e7) (w 0x8c1e2804094eb 0xf162ac85c68047 0x1a8a53bc14309a5 0xe6222dc46108b6)) (q (w 0x171a351c4c3097a 0xdec30f82530a96 0x12ec4ca4a7985da 0x270622589c0932b) (w 0x29ee1eb813909a5 0x171c2e0822d14e1 0x29fe1eb857e94fb 0x75400a820d0389))) (q (q (w 0x64c3764a8183ae 0x7c0204a838d96 0x12a2542c0c3017e 0x280c1284a87875e) (w 0x164028842a9407 0x2a2e2d3866a9513 0x62a546c0930859 0x41424e4a8f8296)) (q (w 0x2a4e14183869523 0xe0a4a8c9510cd5 0xe7c24e4a9586a2 0x2a6619f8382952f) (w 0x602354c6a90721 0xdac3be42338466 0x215642a87909537 0x187a4fbc36b13ed)))) (q (q (q (w 0x21543c64a9d85ca 0x2a7e1cf841690ab 0x2a86197813d0615 0x109a533c14314cd) (w 0x186a551c42b0052 0xb5c1c34aa585ae 0x2aa60fa8386954f 0x2aae2138aa30775)) (q (w 0x1272556c60d0cd5 0xc9c1844aaf81fe 0x50c2684ab186b6 0x2ad61cf84989567) (w 0x2ade3bf815f0e65 0x15042a1802f076d 0x2aee1d985489573 0x216e2a0885b0a91))) (q (q (w 0x2ada55ec3d31555 0x1e5a55bc36306d6 0x2b063378abf8c52 0xe42561c1eb0acd) (w 0x1fc20c46a78d4e 0x2b1e03f841a958b 0x134a564c39f0a6d 0x2a6c3994acb827a)) (q (w 0x2b361b1877e9537 0x1702567c48b0a35 0x19bc3354ad18ab2 0x2b561cd841a95a7) (w 0x149256bc2df06f5 0x6bc0ec4525836a 0x149e0da852683b3 0x842151c1b30545)))))) (q (q (q (q (q (w 0x6c410942118362 0x85e0d882168427 0x76a10ac1b10429 0x6cc15041db835e) (w 0x211642288428543 0x283a50bc36f142d 0x6c44e54a0f8132 0x124624888889397)) (q (w 0x822444c369156d 0xe241d242098352 0xf761c583dc874b 0x179a2abc52b0aad) (w 0x6ac14c45e78a5e 0x162629685888533 0x742231c38d08c5 0x69c0e741d1834e))) (q (q (w 0xe8e1c483a2839f 0x1482291c1ad0a45 0xd6c43d4521835a 0xa7e0d9829e90f7) (w 0x125243bc1ab10ed 0x180c4f344958c16 0x2a060d88a8093cf 0xb52485c90b10c9)) (q (w 0xdac4fc4ab786c6 0x26c60d489b095b3 0xf5256dc36b05a1 0xd9c53643d58716) (w 0x116e1c6845a94db 0x2b1a548c6111521 0xe4c4a74ac78a2e 0x2b76308866a929f)))) (q (q (q (w 0x1a340c681000d 0x1a240db40078cfa 0x1a2634581b68cfb 0x6da345c68d036d) (w 0x1a440db468d8d1e 0xe463528390836f 0x1aaa347c6c70d69 0x1b1c34a46918d8e)) (q (w 0x1e36480068d2b 0xe42344c6c90d11 0x1b1434543918d92 0x1a9636086be8d17) (w 0x1a02346c6c10d19 0x1acc35346818d66 0x1a1e35086868d4f 0x5234cc6a10d31))) (q (q (w 0x6f400a41af835e 0x6d60da8014837b 0x520d8c1b10029 0x6ec00a41b38366) (w 0x1a8639880148377 0x52355c7690029 0x1dc400a46b38eea 0x1afe38880148d6b)) (q (w 0x52360c7790029 0x1b4400a46c58eda 0x3600681c4802b 0x712008c0110389) (w 0xe3c29140138026 0x14861c78520838b 0x14820e2c5290389 0x7ac43c45218a52))))) (q (q (q (q (w 0x14a620085bc8a47 0x21622dec67110f5 0xd944c346c78c0a 0x1b462888a768d93) (w 0x2a42388c59b10fd 0x143449847318a2a 0x1db61eb8a9e8ed3 0x15342d78583157d)) (q (w 0x1db23b8c78f0b3a 0x11143c2876d8b3a 0x146c21887710f22 0x15a42e347758f1e) (w 0x1de62c9822d037e 0x122c3ba48598772 0x29643c483990f2a 0x1df23bac78d0f0e))) (q (q (w 0x12ec3ba487986c6 0x1dc43c847758732 0xe6425587748ee3 0x19b425d87948eeb) (w 0x18a43cb877510f7 0x19b455f47758732 0x1dd6317877490ff 0x18c443cc8790efd)) (q (w 0x4400681b2930f 0x10c4225877094ef 0x2a8438985030a36 0x18c43cb877f0522) (w 0x1dd429285db0c52 0x1dc63c689870f12 0x2a463c7859d0cd5 0x4f43894a9f8c02)))) (q (q (q (w 0x2b7e272850309a2 0x10b254fca9f0f29 0x1ccc21c8a0f0942 0x2964288878508e6) (w 0x1e543b88a9f0a1e 0x261c3c487750f1a 0x2a7e1eb84ce8ee3 0x12cc3c38a591559)) (q (w 0x1e3c3c6859d0ee2 0x10142e24771930e 0xe0c15b8358955b 0x29f42e2862504fe) (w 0x146c22584050a06 0x1e443ca87810896 0x1e5c337866d0ce2 0x2b862ed86290c62))) (q (q (w 0x1e442258adf0a35 0x18c43cb877f0cde 0x196c57084590c52 0x1e243ba85250ee2) (w 0x2b7e22588548ee3 0x139c2a785511171 0x18fc31e8619065a 0x21541dc85810c02)) (q (w 0x17f43bf82a515be 0x1e5431486310f2e 0x1e343a887830f16 0x1e243ba83ed072e) (w 0x19aa2a7c7710bba 0x2964306855190f2 0x153c31884b30f0e 0x153e3c7878d0b3a))))))) (q (q (q (q (q (q (w 0x1e522fec327114d 0x15cc322487f90fe 0x4f4197830d09a6 0x1e3c27285030e26) (w 0x1e5c32e865b0bba 0x112c318851b0efe 0x17a43cb866f0f22 0x13522f4c77510fe)) (q (w 0x17a42a7464587ae 0x153e31787890ee2 0x17a62258ac10f21 0x1dc619f814902f5) (w 0x2b6a3bac58b0771 0xf5c53a487f820a 0x2b862cf866a95bf 0xfa2571c97b0cd5))) (q (q (w 0x10b42138ae580aa 0x171c116859295cf 0xbb41bb4ae98b82 0x2bb628e8a7495d7) (w 0x287621884471439 0x63252ec32f14b9 0x2bbe5328029005a 0x19aa578cae10f1d)) (q (w 0x1240bc4af390d6 0xe1257ac1470316 0x261c3354af7869a 0x167c255899510d6) (w 0x2be61cc878f0f0a 0x190a57dc56f0c85 0xe14354831f09d2 0x154c12982630d06)))) (q (q (q (w 0x16bc2da86d30aaa 0x146c2188447143a 0x28763a887830f16 0x1e444bd85831102) (w 0x1dfc31487970f1e 0x1e5431787890c62 0x2bfe222851a95fb 0x2be4245899515fa)) (q (w 0x296257cc39908fa 0xe643178af90956 0x21ae4358af095f3 0x2bca57ec4ed14f5) (w 0x2bce21c83f9117a 0x2b12580c0d508ed 0xb040794ac5886e 0x6240bc817d0192))) (q (q (w 0x147628e8ade9607 0xde256fc50314d1 0x274c2e24b05866a 0x2c26302866a960f) (w 0x44009800d0ea5 0x2c362258ae29617 0x2bca587c00b02c9 0x13941eb878515f6)) (q (w 0x134c2818713065e 0x140c389813d09ca 0x1e5c3c78af90a9e 0x261c318877f0c52) (w 0x2bc4302877c95e7 0x1e5457c84390f0a 0x261e579851b130e 0x1e1c58686110ef9))))) (q (q (q (q (w 0x18c44c388790966 0x156453e4af395f2 0x2c362c18a5c95f7 0x140c3898afb0f22) (w 0x2bcc3cb878f0a36 0x18a4318877f130e 0x1e224c3caf90a9e 0x12a24c3c9870c5e)) (q (w 0x10b4507811108e6 0x1e143998439075e 0x1e2452c850f0a22 0x153c57c89870c5e) (w 0xe6443d8abe930f 0x2bec3ca487b930e 0x2b043cb87910cda 0x21ec2f4854f118a))) (q (q (w 0x21ec2f4851b130e 0x147c2e745e9930e 0x261e18f838490f7 0x4440d84abf84a6) (w 0xbcc17c8b0a9583 0x190c2c085c495e7 0x4f42684af984a6 0x2b262ce8ac89623)) (q (w 0x126a589c5cd0c81 0x13b44cb4b1581fe 0x2ae43c649978bbe 0x21562ef8854962f) (w 0x25f258cc027035d 0x117c55a4b1b8bfe 0x2c76045818c956b 0x18fa58fc51f0af1)))) (q (q (q (w 0xf5c20b4b218b06 0x3dc0c64b238b3e 0x62409a84d4964b 0x3fc07d873307aa) (w 0x126c1d0839d01ee 0x17fc3a8878b0932 0x11f43c2878708be 0x12ac25e86f30f2a)) (q (w 0x3ee2f487930732 0xf562c385851171 0xba41778553143a 0x1e0c3c5861d0c32) (w 0x146c22287910ea2 0x1e542ff847d0bbe 0x1e4c1cc84bd0de6 0x199c52280fb0bd2))) (q (q (w 0x185c4d1838685d3 0x8a4146458585ae 0x187a2c3c3870706 0x21e22c2c6190b0a) (w 0xba617487970c5a 0x25ec3c98a6b0f29 0x17a407d844505d2 0x154207dca450a36)) (q (w 0x1e4c2ff87850b3e 0x1d4a174c7950bd2 0x25442a8c15d02b2 0x216c20f83b309c6) (w 0xba4222897b10aa 0x18ac3c785270f2e 0x146c07d87890c66 0x1e4c3ca85ff148a)))))) (q (q (q (q (q (w 0x3ee1cc84870bd2 0x18fa174c6330f11 0x154427145718ae2 0x215442d841f0766) (w 0x18ac22285270f2e 0x121c52c894b149e 0x17a43c9851b0956 0x3ec3ca8a450732)) (q (w 0x1546293885a81f7 0x185e13f833d0709 0x3ea399c5591571 0x298207dc3990976) (w 0x13b42684751866a 0x4a40bc47838272 0x32c079478b8312 0x12a24a5c18102fa))) (q (q (w 0x17fc57849518052 0xe924d1c7930f2a 0xf5c58f401d803a 0x141c2848398874b) (w 0x14262ef863c8a0f 0x150235ec6bd0b11 0x152c5054a1d8ab6 0x298614483849417)) (q (w 0x2c7e1e183bf0b81 0x7620c801d082d 0xf9a593c253114d 0x18ac3cb43e787f6) (w 0xfcc1f785789653 0xfce34186ba87df 0x150a35dc5df1339 0x146a595c5490786)))) (q (q (q (w 0xf345744b2d9382 0x99c17585bc965f 0x2cce2558b2c9663 0x2cd61c9855b15d1) (w 0x21ac4d184b10bd1 0x268e1eb841890d7 0x13e627d84f90731 0x150c2a0802f03b1)) (q (w 0x12dc256839889f7 0x2ce62af8540966f 0x2cee2a083c11571 0x12fe26384bf0731) (w 0x211a263c2fb070d 0x2bc2423c48b07fe 0x2bc625987870c12 0x3ea59ec2c30bf5))) (q (q (w 0x2ad259fc395072e 0x2bc43c94b418c0e 0xf1c59a4af190d6 0x2d1627286429687) (w 0x17a25a3c33d0701 0x21ae4358af10982 0x1502578c0930315 0x117c24c4b49875e)) (q (w 0x109c1e08aaa9697 0x2d3e28f8536969b 0x2c2a5a8c06d02ed 0x1a0a5a9c34f0696) (w 0x762133c26104ce 0xfe45224b55804e 0x2d5e1fd85c0948b 0x2d6621d8559117a))))) (q (q (q (q (w 0x10b221dc43b13bd 0x277e1d788bd15ca 0x2b9621780590315 0xe4c5adc3a715cd) (w 0x1de61fd877896bb 0xe125afc27f0b89 0x2d8613f85c50462 0xee25abcb5715d1)) (q (w 0xf0c57447798ef2 0x11041c9862f15ce 0x2d962ac8b4896c7 0x11ea05ac0b5007d) (w 0x3445434b67890e 0xf3442d4b6981b2 0xea459c4b6b8a82 0x2db60f381d89673))) (q (q (w 0xac61bb82b10c35 0x126a5b7c3ab0859 0x5140c34b7188be 0x2dd61e08ae696e7) (w 0x77428d4b778726 0x21ac3c28b3f16f3 0x2df62ef89dc96f7 0x3ec1e084f715cd)) (q (w 0x2cfc0ee8b7b0a06 0x21525bdc86b0f0a 0x12cc1d787950772 0x21ac3c28b3f03ba) (w 0x2dfe3048b4a90ab 0x10141cd88550f0e 0x146c2858393129e 0x21ac3c28b3f03ba)))) (q (q (q (w 0x21565bd87970f12 0x2b8e3c3860915c5 0x17fc45e8a910f19 0x12cc48e879507be) (w 0x21ac3c28b3f03ba 0x3ea548c85515c6 0x28dc59f81dd165e 0x1e1459f81dd1522)) (q (w 0x146a07dc85510d6 0x1e1459f81dd0a16 0x17a41c98b7b10d6 0x1e4c31780fb0f26) (w 0x231428d40fb81f6 0x3ec59f88c090ab 0x7745bb886b0f0a 0x18ac4358785167e))) (q (q (w 0x2d4c1c140fb81f6 0x12cc5a0878690d7 0x15642a787930f1a 0x1e4433687950ac6) (w 0x1e143c480fb0cde 0x149c55a8b168a9f 0x12cc2f687870f26 0x2bcc58586270982)) (q (w 0x153c2e3827f050a 0x1e443c287890cae 0x1e0433687950cde 0x153e3cb80fb0ce2) (w 0x2702460c13d0ed1 0x19b43ca8a918976 0x1e5c33787910a9e 0x1304462454f81f6))))))))) (q (q (q (q (q (q (q (q (w 0x153c571c51b156b 0x2c5e07d86730f2a 0x19545a981f1070d 0x1e325bdc6250c42) (w 0x1e142938ab91682 0x2dec3c6c7930f0e 0x12cc42385e90802 0x1e0458b83c7132a)) (q (w 0x1e4433986770f2a 0x2c5e2a780fb0f12 0x146a5bdc3cd10a9 0x153c5bd85c10c96) (w 0x2aa45a94b7b962e 0x1e342df85b90caa 0x12ac3ca86750f02 0x112c07d8995091a))) (q (q (w 0x113c2f489c109fa 0x1e242a78b1716f6 0xe6420285c08a9f 0x1e3607b82d08bd3) (w 0x2c5e2028ad11699 0x2654259851b07f2 0x1e44222866d0f2a 0x1e5c2a780fb0cde)) (q (w 0x265446288be96a7 0x2d4c2a788bf8982 0x19cc57f879096f7 0x3ec5bd87950a9e) (w 0x1e442228b77118a 0x3ec5bd87950ce6 0x2ada2a7cb530a9e 0x13cc5964b53852e)))) (q (q (q (w 0x1e545bdc9950976 0x2ca4337866d0f22 0x265207dc54f01f6 0x10e44ca454f946e) (w 0x2ca631085c0946f 0x189c2fdc48d0bf5 0x2e0e16186269703 0x26e25c2c12f0301)) (q (w 0x7c42b54b878cba 0x178c1ea4b89879a 0xbbc30f4b8b8bca 0xbbe331865d0aaa) (w 0x2bca5c6c54b0b6d 0x1e7a5c7c879067a 0x23a25c8c7a90b3e 0xbb43d74b93828a))) (q (q (w 0x2e5e19a87b0972b 0x129c1d8848710bd 0x154c2aa83d48763 0x2e662ca8a2a894f) (w 0x9325c9c1471725 0x96c1bc49cf939e 0xddc15786409737 0x13fc1cc42af8662)) (q (w 0x4447443318a06 0x2e5c38a4b9d8026 0x2e7e2818501172f 0x149a5d0c59f0f51) (w 0x16743d385410c52 0x2e8e1e083cd0f52 0x2db6013824716d9 0x1eac3d38ba31685))))) (q (q (q (q (w 0x2e8e3d485950b3a 0x92a5d2c473150d 0x70c1504ba784f2 0x138408d859301ba) (w 0x123c243862b0c66 0xe6457386a3123a 0x15245b685c507f6 0x16543d58ba30a4e)) (q (w 0x23a4450859d0f4e 0x1542d0877d0142 0x167c3cf842d084e 0x18bc57340558f52) (w 0x19642fe4ba9872e 0x1e640cd85c504a6 0x1e6c31486310f62 0xe641fd85c504f2))) (q (q (w 0x1cd436a80551752 0x109c21688a1012a 0x1eac2d0877d1746 0x1ea42cf879f0b2a) (w 0x2ea60068b9c80ab 0x9325d5c08d049d 0x4444744bad84de 0x1e7a5d7c4a90226)) (q (w 0x16543d5859f088a 0x10ba02ac0550f52 0x11142154bb18136 0x1ea25dac09b1767) (w 0x2ed45dbc7ab0b2a 0x2ee62438476976b 0x2d2e3148b4b0f59 0x2eee50181db04a1)))) (q (q (q (w 0x2ba25dec445176d 0x1e84128853d1696 0x16743d587a7075e 0x16c3d187a90b2a) (w 0x2ed420f83e507c2 0xe6c332865f0136 0x16843d4441f80aa 0x1c5220fc41f0efa)) (q (w 0x2abc37a4b4b89da 0x197c48e86a30f42 0x1cd402a839b0cca 0x177c2b8830c976b) (w 0x131438a87af065e 0x138c37a8135029e 0x126424e845901fe 0x199432f86670cb2))) (q (q (w 0x23a41d787a10736 0x1542ce87a70766 0x1ec431787ad083e 0x1cd431987990c56) (w 0x11142d0877d148e 0x15c63d485950f56 0x2efe12789cb04a1 0x10941ef8ae90a7a)) (q (w 0x18ac31989c70ae2 0x107c02a8ba3088a 0x16543d585a10efa 0x1563d4859d0f4e) (w 0x64c3cd8b9f06f1 0x1c5436a825304f2 0x1cd428188510b8a 0xe6420283f9148e)))))) (q (q (q (q (q (w 0x199c32c848b108e 0x1eac2d0877d1746 0x2cb22b8c7a90b2a 0x16543d58851872e) (w 0x2ed22b8c5710f52 0x15420f83e9148e 0x1563d485a10efa 0x85a20fc2170495)) (q (w 0x15c402a4b9f8c5a 0x15c62c5899480ab 0x150a02acbbd00a9 0x1545c84ba383aa) (w 0x2ed60a4818a80ab 0x2c025dec0a30859 0xfdc1f44b01890e 0x56c0ab88e89783))) (q (q (w 0x2f16223851a9787 0x2e725e3c2f7070d 0xe0a5cec34d0692 0x2f2e1a48bc985e2) (w 0x19aa57bc27d15ed 0x2b7c3514bcd86ca 0x2f461a48382979f 0x2f405f81ef0045)) (q (w 0xd341a48ba897a7 0x5f4065818097ab 0x7dc1e88a848197 0x7ac0ed417d8186) (w 0x2f5e331861c87a3 0x2ea25ecc1d50495 0x17125edc33d0676 0x18245b84bdd8452)))) (q (q (q (w 0x5ec117807496e3 0x4f43644bdf82f2 0x2d0c57d84c897c3 0x10dc36a4be38916) (w 0x2f8c0488be58f56 0xe7c21887a70a36 0x41c20e84190f42 0xf5c2cf850f0222)) (q (w 0x1e401288a1114a 0x134a5f1c7a90efa 0x2fa63cf8be787ae 0x2fae0688a8911d1) (w 0x2fb617882f71751 0x2fbe334865b06ed 0x151a5f8c2690b6d 0x149c2a44bf393a2))) (q (q (w 0x2fde4e8854897eb 0x2fe606980250365 0x151a5fdc2030afd 0xb7c1bb4b8d971a) (w 0x2ffe06981b297fb 0x11e45e0cbc10859 0x14ee28f853a9803 0x300e1288057177d)) (q (w 0x249a448c8910859 0x98c0db49278222 0x301613485fc84c7 0x942603c1c705a9) (w 0x2eea604c1b1035e 0x10b421583af00b6 0x19a432d8ad69817 0x198433489c8981b))))) (q (q (q (q (w 0x2b9604c8ae49393 0x303e08981110ecd 0x15042a481eb03b1 0x204422486de9823) (w 0x214a609c25b04b2 0x4440c448538346 0x305e1e68546982b 0x306637e81110de1)) (q (w 0x110a60dc3af0a91 0x5740c54c1d8406 0x30861d78c10983f 0x16c2611c25d0dad) (w 0x22445434c258a96 0xc22448c3af145e 0x160c2be4c278406 0x9c01485489853))) (q (q (w 0x2400781189857 0x279e14b89e6985b 0x10b21d5c3ab140d 0x11062208ae90786) (w 0x3032503c5590a85 0x42c3b34c0d8346 0x140c28d4c2f820e 0x30c625e86a303ba)) (q (w 0x30c438f81a11609 0x303437f88c3102e 0x143451286690cb6 0x24c617818c960b) (w 0x296c08189c89867 0x22a458286df1866 0x8a4e4c50d144a 0x171c060842d03ee)))) (q (q (q (w 0x1b7c53180931866 0x94c12c825b1826 0x143451288a91392 0x7de06888608047) (w 0x6340c5842d005a 0x8fa4e4c8a9144a 0x199433489c900f2 0x1612582c38704a6)) (q (w 0x196c51b88150a9a 0x10c428686610cca 0x304e512844514c6 0xecc0c681f70315) (w 0x295c2a381f78846 0x161c0f381f11826 0xe1c5828445088e 0x289445480230f9e))) (q (q (w 0x22a2011c2350a1a 0x294a0fbca2503ee 0x7dc5c64b058c62 0x97421886650cb6) (w 0x298c28684470dbe 0x73452b8a25088a 0x26020fbc023038e 0x291428d4981813e)) (q (w 0x10ac21683a91827 0x30de364880e986b 0x231440b8189026a 0x22a44878a530a36) (w 0x295c4c08861185e 0x22a45128023039a 0x122c1cc85030e3e 0x218628681f70a36))))))) (q (q (q (q (q (q (w 0x30e612e8421101d 0x149c2c18c250a85 0x30e45298631101e 0x13245688a6304ba) (w 0xe6440b840510c2 0x71c332865b118a 0x30d404986df00f2 0x289401181cd14ae)) (q (w 0x146c245850d1152 0xea460b41f783ee 0x73452b81c703ee 0xde2011ca250046) (w 0xac0c641f784b2 0x143401187a290c3 0x305e28f857a8047 0x205a4f6c1a113d9))) (q (q (w 0x1c7a61ac8130bbe 0x244c0a28a5313da 0x6340c4809f119a 0x27b651288c91152) (w 0x27b46178c0d14b5 0xb5c28688a904b2 0x27b603988db0046 0xfe42038bd30851)) (q (w 0x30cc28d8301132a 0x27b436f8093088e 0x8c2868a251152 0x24c22389c88853) (w 0x10ba4f6ca251152 0x10e43b3802d07d2 0x6340c589c901a2 0x2726454850d144a)))) (q (q (q (w 0x149c3148b99102d 0x286c52b885b101e 0xb5c32d8a37102a 0x298c21f850d0862) (w 0x298c12e8a25088a 0x295e51284450846 0x13ec2938c391609 0x8d428682f90c4a)) (q (w 0x294c09a86c8960b 0x288c617890f0312 0xe4c4a783bb160a 0x2324466871f0a16) (w 0x203c2458a25013e 0x272403c8a570a36 0x22a421489ed0dbe 0x2c1628688170046))) (q (q (w 0x2b9c07b83a90a71 0x62435189950732 0x8d458281450a06 0x289404f88c9119a) (w 0x272452b851b0916 0x22a428689ed0dbe 0x4a29cc02311b6 0xe64178840516be)) (q (w 0x18941e681f50992 0x233429c8a6314fa 0x122c512809f1192 0x1b7c4e48a570a36) (w 0x22a4214850d13da 0x2dd446244298046 0x295c28d84290a02 0x28944f686df1392))))) (q (q (q (q (w 0x25f2011c0230a1a 0x146a214c6610cb6 0xfe41f44539946e 0x25f6616818c919b) (w 0x28940118099023e 0x2f4c23649c99152 0x244c61b8a5293db 0x205c004818b026a)) (q (w 0x289445480991186 0x8c28689c90dfe 0x294e0a3818a9393 0x8c04c89c90e3e) (w 0x8e2868a251152 0x28944e4c4390d45 0x1d9c0168c0094af 0x62c0688a5712fa))) (q (q (w 0x8c4638a59031a 0x289428688c91152 0x2a24016876692fb 0x62c068897d085a) (w 0x232428688c7031a 0x8e51280231152 0x26ba463c31b04a1 0x5aa02fc05f00c2)) (q (w 0x1742030c13b01be 0x10dc5f840df8a3e 0x1b3a09dc5990cee 0x1b6a4bec0810106) (w 0x25f64be873d00fa 0x16da4aac95501f5 0x245c3cd49af886e 0xda439a491790ae)))) (q (q (q (w 0x184424d4a5786da 0x5240c44a59820a 0x1d2409b8726960b 0x7b43134b5f8f86) (w 0x303633b883897e3 0x30be37382770fad 0x30ce008800d0d65 0x30de138826b0019)) (q (w 0x30e6138826b1865 0xd9c47d88eb17d9 0x6c41254c3b86d6 0x340d78011001a) (w 0xbdc1788c3d8022 0x4400688b4987f 0xda461f8b0a9883 0xbc417b8ba90026))) (q (q (w 0x310e1b188b4987f 0x62c0858097114a 0x632622c2350312 0x31260858c47813a) (w 0x1e8a621cc4311d1 0x310a625c7bb06c6 0x31166228c4902ba 0x2432455c8ab0e69)) (q (w 0x22ac6228c4d82b2 0xda45664c459876 0x23ec1b2877c959b 0x19a42694c4f959a) (w 0x31441eb87a898a3 0x1ec445084ed027a 0xd3c1a688fb0e2a 0x313c111824d046a)))))) (q (q (q (q (q (w 0x314247dc385067a 0xf5c3e04c5387ae 0x624276813518a2 0x41c3ad87170f6e) (w 0x25c47d8c4306c6 0x312c624824d0146 0x313c61d8c451156 0xe1419e834d0446)) (q (w 0x23ee0098c3c8eb7 0x2c623adc75b187d 0x2c66126824b00a2 0x2f6c19e83691615) (w 0xdac1b387989877 0x30f60098c4086cf 0xd945f6826b0ef9 0x6cc18e4c3f86c6))) (q (q (w 0x31240c58245012e 0x314c3af4c45921e 0x13b460486c50146 0x56c09a89130d7e) (w 0x243c6228c490292 0x4400986a0988b 0x23fc1b58c45186e 0xbdc178826b1752)) (q (w 0x1d6c61f889506fa 0x295e52b8a9a91ff 0x2a6e18e86310545 0x283c2768c530f09) (w 0x18b40c6867f0f1e 0x1e243a987130216 0x4d40af815b0292 0x8844878a571536)))) (q (q (q (w 0x1aea507ca571616 0x24043d487ad09da 0x1c5432e862d0c62 0x2a6c0af81490f46) (w 0x88430b87ab121e 0x283c1b48bed0f5e 0x30fc44a88ff14ae 0xbec178875b06fa)) (q (w 0xd9c455475b85ee 0x21941b08692912b 0x174e22f85d28d27 0x135e26b848908f5) (w 0x219600680110d41 0x2e62455ca3b0e89 0x4c43248ff886e 0x283e00988b290cb))) (q (q (w 0x28ee105820f001a 0x283e0068011141d 0x23fa61fc62d0f65 0x1d6c34948ff8cba) (w 0x313e04e88b2988b 0xd5c628c3150495 0x245c17f899103da 0xd5e31b875b0576)) (q (w 0x1d6c1ab81e905fd 0x27450043578576 0x26440ed824a9323 0x245c50782230452) (w 0x1d6c15d835705fa 0x23fc3ea4357988a 0x9b413789190db2 0x28ec125825104a6))))) (q (q (q (q (w 0xd8c3d98917141e 0x243c0d849918f36 0x92c127820f013a 0xd8c3d98917188a) (w 0x28ee3ad81ed0f36 0x314e0838157031d 0x1e6c1b188c70f65 0x42c0c7875b122e)) (q (w 0x2644128820f037a 0xd8c3d98c451476 0x31563ad89170f36 0x315e04b809d0379) (w 0x28ec4c8891718aa 0x29fa62ac75b188a 0x1f3c48c8a7f8a3e 0x18c4319818f0fae))) (q (q (w 0x41c0ab831d03f2 0x28ec4c882b518aa 0x199c3cd83630f66 0xd5c3ad87d1188a) (w 0x264604b8c4e86af 0x93c106809d0361 0x1eca51dc26f0496 0x31240ed4c4f8c62)) (q (w 0x7a43ad8c45122e 0x56c459435786ae 0xd8c4854c5582ae 0xd5c48b879b03ae) (w 0x2cac1db43578eb6 0x245c04e890a98b3 0x1e6a485c75b188a 0x1d6c4858c5b86c6)))) (q (q (q (w 0xd8c10787b29217 0x245c3cd88b304a2 0x242c0c6810b020e 0xd5e622875b06ae) (w 0x3112485c4ed170d 0xd5c3e94b878312 0x7a412543578eb6 0x152262fc1ed18bb)) (q (w 0x199c20e4c618736 0xd8c61f4c638cd2 0x1d6c1ab87db0f36 0x41c452818a86af) (w 0xd7c6228b870216 0x215a3adc35706ba 0xd6c3cc8bc31892 0xd5c1ae875b188a))) (q (q (w 0x19a4333841a86af 0x215e04e824e8eb7 0x171a5c3c66909a1 0x316c3d94c3f9382) (w 0x25c6214c5b90ce 0xd8c5d44c65813a 0x88c1c24c419882 0x21e41b2879898cf)) (q (w 0xfb40704c69959a 0x1d543d2879d123a 0x9dc36a871501ee 0x310c0228057049a) (w 0x62c08881131726 0x1bd462d82d7031a 0xd8c1b2877d06ae 0x10dc56a8bae808b)))))))) (q (q (q (q (q (q (q (w 0xaec1c282790f56 0x1e462d86690cce 0x62406c88a1012e 0x1b5404e88a50222) (w 0xd943be80450122 0x85c62e4ad586c6 0x25c56a830304e2 0xd5c1828c5b008a)) (q (w 0xd8c1b2877d0966 0x2740f481da808b 0x38256ac24d0496 0xfb448e41018202) (w 0x98e3538262975f 0x197417785531732 0x9e44c48b3285df 0x1ef43da82ee9313))) (q (q (w 0x712177c4310eb2 0xbba621c6830d72 0x72177c7c1175e 0x1edc356843707ae) (w 0xfe41f68a470722 0x154c177851b123a 0x1f044c487c30a9a 0x178c3e2862f1896)) (q (w 0x199c31b85e50bbe 0x1ed418284930cd2 0x2b341ab86f70f7a 0x152c30e8c5b0f32) (w 0x1f1c16b86630c3e 0x7632e84b3008a 0xc0c20082bb0ca9 0x150c46281e90a36)))) (q (q (q (w 0x18a429384b1123a 0x13f461f42ef8a96 0x15343e182791666 0x743e482ef0f7e) (w 0x187c30e854b0bba 0xd5c16b86630cba 0x1e6456684b30f8e 0x305200ecc5b008a)) (q (w 0x100c0c042ef828a 0x85a1c8c5030a36 0x28c445a46ad80ae 0x6340c581110226) (w 0x7436b82770122 0x316c0228799159a 0x9341898384803b 0x541ae8c5504ee))) (q (q (w 0x444089815b1786 0x11600e818d0316 0x523dec1571829 0x262604e8091012e) (w 0x11600e87bd008a 0x28c63e9835d0f51 0x2b3617982f90019 0x2744c8835d1149)) (q (w 0x44c48d48a5846a 0x1ef4452818d0316 0x91418a83849237 0x62a60ac91b175f) (w 0x305600e8c150636 0x62c089815b1811 0x317600e87bd031a 0x1ad2635c1af0495))))) (q (q (q (q (w 0x31ac129827911fe 0x11431688b10d8a 0x274051875f182a 0x743de8c5d012e) (w 0x2a6a022c01d1236 0x245a48dc31d056a 0xda45794c15808a 0x2bce17c82f31752)) (q (w 0x12a4243863108f5 0x44c0c6802908f7 0x1d4a62ec6330f7a 0x56c62e8bc306d2) (w 0x1ef41c282211536 0x114579833d05e6 0x1e8a635cc15003a 0x23a2636c78906d2))) (q (q (w 0x1fda3a9c75306d2 0x18b400e4a0d941a 0x1e54485879298df 0x72638c7130f2e) (w 0x242c3d64c5d98ba 0xda438a87af0f62 0xc7c19f890b98e2 0x18c46358c6f182a)) (q (w 0x11400e863318da 0x56c0c580531236 0x1143de8c5d0ea6 0x85418e401d803a) (w 0x305615a81c31237 0x2df6331865d16f9 0x31763d583690f21 0x31ae3d083690f0d)))) (q (q (q (w 0x1eb4276845f170d 0x1e4a637c7150f62 0x1bcc3ca879716fa 0x18b43188c6f06d2) (w 0x4d40af814918da 0x31ac48b82f3182a 0x305600e8357185a 0x52438984ed170d)) (q (w 0xc72637c797026a 0x31bc5fcc18b17f2 0x7b422f8b0b0442 0x18b431883850f26) (w 0x746168c6b122e 0x31b2639c357182a 0x31ce6398c758c66 0x1ec43d684ed1261))) (q (q (w 0x52438a862d0c62 0x18cc6368bf9026a 0xe140f68ba90442 0x19a460a8c7306d2) (w 0xd5c6168c6b122e 0x34c54d4931803a 0xe7c6314c15863a 0x1ea42a483d70f4e)) (q (w 0xa43cf86310a4e 0x6344f28079004e 0x2f0c00e8c6b1262 0xa652b815f0f46) (w 0x2e1c230805f02d9 0x1e943aa879d033a 0x100c03b4017802e 0x1b5404580bb0182)))))) (q (q (q (q (q (w 0x1ebc5eb85e5002e 0x2b340ef81f309da 0xd0419e8bdb0f62 0x1e8c014831f06fa) (w 0x2f0c0a4815f0e2a 0x245c32e813502b6 0x295c00e8c6b05ae 0x242a00bc3570dea)) (q (w 0xd0419f831f0c62 0x624498833d15e6 0x31d452b8917002e 0x1e4c22f8c6e802f) (w 0x31ac1b486310c5a 0x22246368a57003a 0x18c46384029802e 0xc7c5c7833f0682))) (q (q (w 0x295c48b81891262 0xba4014801706d2 0x30ea00bc01706d2 0x1ea2014c9170676) (w 0x17e32e871514be 0x2cfc3ca8b3d0c4d 0xda4379879316fa 0xa140f88c5d00be)) (q (w 0xcfc19d80291202 0x18b41c38383063e 0x245c32e81070c62 0x1d4c3198c6d002e) (w 0x17e52b818914ae 0x62a174c18914ad 0xba652b82e9004a 0x1b543cf88ff0f51)))) (q (q (q (w 0xa0c0c5809918ba 0xd044808029050a 0x5c1c382530676 0x295c174805f122e) (w 0x1e1447f878e88c3 0x26423083690da6 0xa141418c5d0316 0x295c1c382531202)) (q (w 0xd04174805f002e 0xe0c01489170676 0xa618b8017122e 0x42c01c80f50265) (w 0x5c01483828073 0xcec1c14017922e 0x1c0c5f386fa8053 0x1c2c01684ed1802))) (q (q (w 0x4d40af86ff0dda 0x19a40c58c49031a 0x18b400b809d0012 0xe0c47a838680bf) (w 0xba637a8c4501eb 0x1a4c00b8235060e 0xa461b446180be 0xdac3778c45070e)) (q (w 0x5c02f869308c2 0x31141c3869280bf 0x1b4e014886488c3 0x3114230827104d6) (w 0x118634980170dde 0x1a4c230836b05d1 0xba600b8235060e 0x62a230c0970ead))))) (q (q (q (q (w 0xc1c00b84611786 0x1186174805f0dea 0x30243a9c15b0315 0x1e3e6298757802e) (w 0xd0445188ff0d89 0x94c13c86b50706 0x28c3af8989046a 0x23d61c38889812e)) (q (w 0x243c00b8357114a 0xa7418e478f8f1e 0x9ac13880130676 0xc5462f4901848a) (w 0xaec19e80131217 0x55c4808387070a 0x1be400b80970de2 0xba4230835d0f1e))) (q (q (w 0x55c0c5446180be 0x1e3c3a986f09263 0x24c4230805f05d2 0xe1202fc2e908c2) (w 0x27404b86f11202 0x1be40a4833f0316 0x1bd41b5835d0dde 0x243c230c05f002e)) (q (w 0x222419f837e8ea7 0x5c04e8753114a 0x1d4e230835700be 0x1e3e432836b1751) (w 0x17c3a98a990d25 0x1d23a9c46106ae 0x26260bb817b080e 0x17c3a98bb505d1)))) (q (q (q (w 0xba6452818a80bf 0xdfa3a9c149002e 0x6221bfc09d1112 0x2741bf801d0232) (w 0x5243a9833f0316 0xdfe02f811f002e 0x62408c804511e9 0x17c08f8017013a)) (q (w 0xd7438c40458316 0x114174405f8e2a 0x30045f44045802e 0x28c4016815b0cd2) (w 0x4d40af87a3031a 0x1ec2174c0171786 0xba427687538c5a 0x231a174c15f0f46))) (q (q (w 0x5c444c18d0056 0x17c174835d1166 0x56c1bf8017114a 0x27444442e9808a) (w 0x1140ad80170d8a 0x274444804486ff 0x6143ab4889802e 0x228a3abc0451112)) (q (w 0x28c3af88ff0c5a 0x9e400a86b5031a 0x5c11a825304ee 0x56c444837f05d2) (w 0x23ea1bfc757008a 0xc4c19e833b18be 0xba41bf8387070a 0x4a022c017008a))))))) (q (q (q (q (q (q (w 0xba619d838703d2 0xc4e3d1835d0f9d 0xdfe3ed835d0f61 0x1e8a3abc9310089) (w 0x258c54f488997c6 0x22241ae87cd0f9e 0x24643de82350cd2 0x18cc31b80170eae)) (q (w 0x1140ab81891462 0x2f7c201851a9147 0x32445184e502f2 0x1140ab800f0312) (w 0x228e00b87570122 0x228e451862d06fd 0x22961c983950a15 0xd743e68963099d))) (q (q (w 0xc4c1eb84ed1112 0xdfc31981891462 0x19a4451805f0c5a 0x1143de8157046a) (w 0x17e00b87571232 0x92a267c8a51481 0x2fe419e890105d2 0x17c00b8757001e)) (q (w 0x2ebc02281570312 0x11600b875700be 0x17e3d5836b0e91 0x1d1a174c2f9070d) (w 0xc1c07a47578b06 0x1143498017046a 0x139435d488986d6 0x228e4df865d0a36)))) (q (q (q (w 0x18c43d487ad0b06 0xbcc3d786670cba 0x1a4c13c805f04a6 0xdac3a98045002e) (w 0x1a4c19d83851112 0x242c5ed4753808a 0x1143498017070a 0x8d418380f506d6)) (q (w 0xdac0228693002e 0x9ac138878e81eb 0x1a4c00b875301ea 0x197445140f5808a) (w 0x18c43a585830cce 0x1d34316874f0e8e 0x1e3c19d838305e6 0x9e402f826b04e2))) (q (q (w 0x3d412980170d26 0x75c127405f808a 0x21923c7cc2b0ea7 0xe1c19e833b1216) (w 0x1a4c07a805f070a 0x150a00bc017008a 0xe62022c6310a4e 0x93a02fc44d08a2)) (q (w 0x2b0a349c0250056 0x22262fd8627079a 0x85a451c59b0b6d 0x317c452c24f00a6) (w 0x23d60f681e9037e 0x2cb2480c60b0e69 0x24662b184bb118a 0x246442385710b81))))) (q (q (q (q (w 0x171c3238bf09263 0x17c44e046478b82 0x191e32381ed0c4e 0x219432385710b85) (w 0xaec31346479232 0x15c44dfc5f30caa 0x191e48c89310c8e 0x1d1a48cc5590e89)) (q (w 0x2692518c50f0eda 0xf342b549a58cde 0x297e31281f514af 0x11da54fc5610a85) (w 0x16c223bc3b70016 0x2542154af384ba 0x19bc5904b3d888e 0xeec1fc8ae69643))) (q (q (w 0xd5432a4b3f9556 0xf242b545078a0e 0x2e1e118897496fb 0x138a5c7c3d71065) (w 0xe021f1c4f307c6 0x23ea5d7c26b069e 0x14c1254bd78462 0x13f42c8865497c7)) (q (w 0xd244324be9872e 0x26c6054bf1869a 0x2f8e5f1824e97f3 0x2192605c3930d45) (w 0x246261dc28504fe 0x246639a89050c1e 0x3116222845512f9 0x314e17c82f310c9)))) (q (q (q (w 0x31760f881eb049d 0x2122220c3930881 0x262a631c39307d2 0xbec1c14c6f8aca) (w 0x4400986c498e3 0x31ce17c82f3159a 0x1f3263ac1d511f5 0x1aba63bc7a106ba)) (q (w 0xbec54c46998d32 0x2c5e5228b168d5f 0x31e6142827f1751 0x2ea2027c04f00ed) (w 0x77263dc27d0506 0x31fe28d8c7d8956 0xc2a640c86d0cd5 0x32161978c83826e))) (q (q (w 0x21ca643c5a10cd5 0x27843d048738b42 0x3226206851313ae 0x322e083810b11d1) (w 0x14a2011c4930045 0x128c5804529845a 0x3d607a83669603 0x17f21b3c0d909ad)) (q (w 0x19bc5cc44d78ce2 0x29de0098a768bfb 0x26ea4dcc66d1371 0x145452c49bb8cde) (w 0x2dc62868b7094b3 0x2252646c10b1639 0x4c6204c6598ca 0x29ee2878a7a9883)))))) (q (q (q (q (q (w 0x1e0a3b6c50f0ed9 0x143c57e47838a22 0x2d062878b40991f 0x26ba5bbc3c716ed) (w 0xe5c4a749af8b32 0x2c6e3368b1a929f 0x30125fcc00917f1 0x18444ee4c058cee)) (q (w 0xe60e080389923 0x2362637c1bf18dd 0x19b453548d98012 0x265e33689969927) (w 0x2c52562c5171589 0x19c43204b158a2a 0xf5629683d4992b 0x129a64bc50d09a9))) (q (q (w 0x19c415744a78a56 0x2e2e2968b8a855f 0x2b5a64cc35f0479 0xd6c3354ad786ba) (w 0x2abe28a8aae86b7 0x126229dc59d0a75 0xd7c43144998a26 0x161633985849937)) (q (w 0x29e2583c675160d 0x18145fb4a798cea 0x45c005811a97ef 0x46e2868b7e822f) (w 0x1aea23dc63308f5 0x2c01c450d8ce6 0x1aee2878ae08073 0x2c52562c5991589)))) (q (q (q (w 0x28c6004b158c06 0xd6e338835a96ff 0x326a29dc6070a75 0x89c2c84c018cee) (w 0x16426d83e89937 0x25460128950993b 0x1f2464fc3351929 0x328e2a685849943)) (q (w 0xaec652c8f511f5 0xe1c1c28357060a 0xd943be8c5b04f2 0xf52653c61306c6) (w 0x1c543d889b909de 0x91c5c643d58696 0x2e36333865d04a6 0x130452f85271571))) (q (q (w 0x28c2d48b8d070e 0x1e9c1cd84930b96 0x316c03c875b073e 0x22541b2877d1142) (w 0x1502654c363060e 0x32a43d585590a4e 0x1d6c1cd839f0f4e 0xd8c1b288a100f2)) (q (w 0x32a618388950b96 0xd8c65484b30f41 0x32ae27689b89953 0x4c38a834b0f62) (w 0x9ac138831f1726 0xe1c1c187a30312 0x32b600e89270222 0xd5c18282bb18e9))))) (q (q (w 0x152c1c383850a8e 0x329c3d58585171a 0x1d6c1cd839f0f4e 0x32a43d78cad0f42) (w 0x1e462d86670cc6 0x225404e8c651142 0xd8c1b2877d060e 0x1ea42c187b08b0b)) (q (w 0x9e43d585b50c52 0x1d6e333865d04a6 0x1ec44dd8b9d1695 0x18a43d187a911ea) (w 0x5a5c31f0c5e 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,1531967),(14,118209916428351),(17,14630510679),(20,106115422945461),(28,6789163014883785252999),(30,954875282531164297),(34,127558852501670),(39,918845935957803149),(42,909366),(47,14228791441),(48,27808651428791457931272211),(57,12885680192),(90,7379494858986439647366),(101,990895282651816076),(111,4353954082181329248306),(112,16616891573866337339903824486547464202),(122,516127),(125,95663820357678),(128,136125575773113041835537168627384866390023),(139,117658348617879),(141,63228026216518),(157,508963937799643153),(170,707150362641645626),(190,8597119583838369095820),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,14905419600110310195234),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,194621209362531),(231,10847144907794660253702),(232,10847144912192706764806),(236,95668787273862),(237,126455112851590),(238,14228791503),(251,38688024583653881232490513),(260,10994736874783114616842),(264,837765199746654346),(265,102266259734699),(266,95669055742090),(267,102266125508746),(281,8744747586222053105812),(305,153824246902122092289668271055942659096593),(307,123616834470152191827386402),(330,16616688732438838669006218255830958086),(332,11289920813158069854226),(333,2312442300355490579888528234397714),(335,106115355795602),(336,133053390684339),(337,133052988022930),(343,4612100385331395076128),(344,2596448046424069770458730391314464),(372,136902151110825),(375,118208171581587),(384,136352328261784),(386,136351858401432),(393,119859653066815),(408,14832697501),(427,12416393279),(429,4612217503662865915963),(435,133055739748507),(447,138551351017535),(456,112712559599764),(465,12027736546106405347334),(466,34760676084064395415216207),(469,1085481323139809415),(470,35667370430758769427669039),(472,968387729405624455),(476,9150670557827942711496),(482,1121528813870252208),(488,128108541042822),(490,1183228000673884330613332824273957821406397455818763337762),(492,127007620407462),(494,12175328513094859710474),(497,986403780873633931),(499,130305953980554),(501,4612231018861204095058),(503,495454789460271181),(505,13318999609771288756258),(517,33248374904215516744073233),(527,6862981525173181923466),(528,3948031106177258872846),(532,563016481593090104),(541,132505379938511),(542,116562259992721),(544,1135039611141693582),(545,33249260347934903160397866),(557,2028466291749516060052333485178886),(560,102814538260504),(561,12470512451469814947858),(566,932356186828955793),(571,65894353330339971014918343),(572,932356186829086879),(573,968382784086392978),(584,136355885326525),(586,35063091947850996377903154),(588,531472590289100870),(595,2535600816102142132265419658395682),(607,16711778457),(611,136902151110809),(615,138553096478876),(619,562985691509030944),(622,120410953343179),(636,121510733349021),(637,1044962122310992040),(643,9335151509361906786461),(644,4722929499351238410332),(646,4612231017211802509404),(654,8375384821547146109007),(656,194620672491619),(657,136355079839911),(658,1884387),(659,1982691),(660,15906513073),(668,16711909583),(669,517972787932479526),(679,16711901392),(680,9150675063626660380870),(683,13282196222757367775272),(696,139104932995309),(706,644077974001803323),(707,8855306451275415355536),(708,13429734148749316948012),(734,562985691509096496),(745,4353954082180255375410),(755,13724936103172250435636),(756,8892375600151817486536),(764,136355885498548),(765,138554908754100),(766,563012083009585200),(779,132504104689837),(802,3948026620172099510298),(803,9335174030106943537182),(828,14351864145614343323654),(829,8486466158039661658246),(830,14315123789751604543522),(831,9298028306845622304814),(832,14942159955973048975366),(833,15089887040847405711394),(835,3350817),(836,14499591230488700059682),(837,14647165183078376472610),(838,14794739135668052885538),(839,3187043),(840,3187015),(841,96768768532615),(842,3186983),(844,2711851),(845,3186995),(848,711649014735487006),(849,1671321),(850,3285357),(851,14942313105852063088706),(852,15052993570294320398402),(853,1035908187906162790),(854,102266125508763),(855,1121502422637977753),(857,1089951383434608754),(858,1080944184179867760),(861,4722897966455654572094),(862,14610325769466728251436),(863,702641815480746012),(864,1116972981198831736),(866,80273610948714),(867,544971292731129894),(868,4612167936026263920666),(872,414381198463688735),(873,58337570707446325763620894),(888,684627416971264024),(904,4169256927072885227558),(920,47833453879327),(921,75264524642109967228846280),(936,37783101309055213106634781),(937,1040428282691043463),(939,711637468185468958),(941,73449364782034520931557430),(942,132505044336838),(943,927821796849270862),(945,963869287847886934),(947,981864992377716826),(948,517964540790104090),(950,3948067152569081397327),(952,8117436689975294009492),(954,76473708761179823231574216),(956,76171477306276165937881288),(957,1135006073687965820),(961,562999986703556637),(965,8117283551094953418892),(966,5571448169104933314610),(967,1040455770549117063),(990,118210050646163),(1056,864786795631353905),(1057,126457662546031),(1058,1035906536960811024),(1059,1810641),(1060,113813011112078),(1061,131956831797359),(1062,33247747651866065744683025),(1063,38688024583651682209234961),(1064,16175038669),(1065,4169392038360845066257),(1066,16980246728),(1067,792729752826011783),(1068,76171477306276165937889480),(1069,9150666051479267770566),(1070,14228791499),(1071,116562125701262),(1072,91819892392071),(1073,38689795484596856347287584),(1074,810742502202261534),(1075,12482781247),(1076,131956831281259),(1077,9334921797191863697454),(1078,16644751479),(1079,15436030071),(1080,16644882551),(1081,3947882487389555646478),(1082,7637848342013284106256),(1083,282280554095039643588122443794),(1084,102266258841646),(1085,4353954082181329248338),(1086,1135043461982617785),(1087,4353823445353052389407),(1088,563016481123033141),(1089,132506722082992),(1090,4722911483303327227960),(1091,563016481458937912),(1092,623997044361407791257462669479),(1093,38690238206454625577926688),(1094,995401079087382592),(1095,1121528814205984944),(1096,1040449725315334286),(1097,851266649557827642),(1098,12483543103),(1099,118208171548814),(1100,118208171557017),(1101,113811198828698),(1102,963850593868234838),(1103,64683988425961073888247894),(1104,716150961068228654),(1105,4722875446807511826479),(1106,6862981525173181964454),(1107,4722659249834732945440),(1108,119861130018911),(1109,4665345436582389248897242509017118),(1110,132506990534832),(1111,1135026967227105375),(1112,1134987379708313724),(1113,864771402066083904),(1114,837749804301860922),(1115,9298028310144627409052),(1116,2028448957264014187371642338213922),(1117,121510733422799),(1118,1040449725382910154),(1119,16980582607),(1120,4243165518152532975645),(1121,16980238489),(1122,16980353224),(1123,842269348727054478),(1124,119861129502799),(1125,1139528363737342043),(1126,121510666264714),(1127,6825826766117115576342),(1128,116562259992776),(1129,12953493680),(1130,1135024764445753439),(1131,117661569892447),(1132,515043509754858294182025461899),(1133,119861129502774),(1134,1117012568180719711),(1135,16443343048),(1136,8855301946026721869968),(1137,136353267245134),(1138,117660630048832),(1139,117658348347422),(1140,80273610948662),(1141,106115489980589),(1142,139101174358189),(1143,1117010368217661497),(1144,64684652643872754857623598),(1145,121510733381832),(1146,102266997956777),(1147,113812004135051),(1148,14315123807345938333762),(1149,810744701695393960),(1150,932341891634380959),(1151,37783101309046415134425105),(1152,86869405491230),(1153,1253495),(1154,136350046019614),(1155,1080977170870689822),(1156,96217939001483),(1157,851283146326794409),(1158,87421510426771),(1159,102815008759955),(1160,7084265876919165763648),(1161,842260551895662682),(1162,788217356300238987),(1163,12886327359),(1164,1085495613905100830),(1165,56826413405907541311045770),(1166,1761484),(1167,932341340804694166),(1168,1117025761380720704),(1169,136352327721024),(1170,1085473625686343855),(1171,120410952949907),(1172,139104395960529),(1173,1134993976173994014),(1174,136352327803005),(1175,1040449725382910094),(1176,139104932995293),(1177,1117010363989803073),(1178,1135022013384884302),(1179,9298028305192797995054),(1180,136352327802993),(1181,9187528005075795230806),(1182,842259997576028190),(1183,1085494517078286505),(1184,508963938873507888),(1185,113813212225695),(1186,132504104698029),(1187,139104395731117),(1188,1135039057694302232),(1189,66498742345067553988214924),(1190,954877484105007302),(1191,13893214406),(1192,118211594018951),(1193,954867036932235413),(1194,927837191353647150),(1195,131951999442974),(1196,1035941174596984862),(1197,8929260079443331440723),(1198,113260301770782),(1199,1134992872366907451),(1200,8929206021953145167936),(1201,864793938631483456),(1202,1134992875118403645),(1203,1117012564959494239),(1204,1117005967889727583),(1205,1117010365936238687),(1206,4722659247634971361311),(1207,1089957978155278366),(1208,842269899086741643),(1209,932347939015483531),(1210,9150670557827942449320),(1211,16107036775),(1212,16174882992),(1213,16107552879),(1214,927828394320977935),(1215,35666521691354353029660697),(1216,1040445877024710791),(1217,4611978786491785805853),(1218,64680704468619505095270426),(1219,12953452605),(1220,56825859908998741122744458),(1221,1135039612819210412),(1222,9298244482376448442537),(1223,37783396483988588099002448),(1224,7084337941660231131200),(1225,7084382987553988771984),(1226,2040012),(1227,4612231017210325770269),(1228,1035947767102824487),(1229,950324400346783842),(1230,4722929496602325114972),(1231,4353954082180724908087),(1232,9298010295746184970396),(1233,33249408066022474269712398),(1234,4612194985665601798224),(1235,4722929492202868924445),(1236,9150449786876590481433),(1237,8043708237934213775455),(1238,1116998823077904536),(1239,4722875446807444717585),(1240,2170465435547780508135207559380998),(1241,8596759265629327753272),(1242,9298275992726473170974),(1243,1116998267818156087),(1244,563016481593065532),(1245,563012083009683516),(1246,936862532081139847),(1247,9335174027362191507637),(1248,16174973137),(1249,4612231018861203963954),(1250,427874953908797466),(1251,14832853192),(1252,14027448473),(1253,102266461053066),(1254,87421510361227),(1255,433330398336668531378723717152),(1256,6161743979463638966294),(1257,6530723898583773806624),(1258,1116976274834137143),(1259,119860592631862),(1260,9150422825756194070571),(1261,35667111987164711735386134),(1262,4722911483303528161305),(1263,8523377664984039940300),(1264,14832853207),(1265,1067423488820346940),(1266,113810125013127),(1267,309521584070567438007828676663),(1268,38690090632502035633012768),(1269,38688024583653332080656413),(1270,515045625707084013109853143180),(1271,35667554709024130099240998),(1272,7084261359569871495198),(1273,5276264235128024588330),(1274,33249260347934903160397838),(1275,4353683833214512390169),(1276,36574359754197344811474969),(1277,35667554709024130099240982),(1278,66528238886968),(1279,5571448169104933314598),(1280,103915594293390),(1281,96218677321870),(1282,7121204400513036157064),(1283,1121528813870399654),(1284,481939042574352426),(1285,132505110683753),(1286,9298248997517256466510),(1287,864790096045736000),(1288,1049409090042642488),(1289,936859235224002700),(1290,981897978665754648),(1291,1080959577744744497),(1292,1080943079768596527),(1293,544997684231790648),(1294,1085494518957547718),(1295,990912328840593562),(1296,932336942758183047),(1297,136353804820632),(1298,119861130412127),(1299,8486470663288824971398),(1300,87421577486478),(1301,38690238422653799192199216),(1302,10671513742),(1303,1040449725315760270),(1304,47756370313932436784406558),(1305,545000433077968952),(1306,66527433580600),(1307,16711819471),(1308,7084252354570109820987),(1309,8892118868581690892434),(1310,12953518253),(1311,1103452285839310908),(1312,1802441),(1313,118211594215559),(1314,14832722120),(1315,936862535503962271),(1316,16980336841),(1317,117661569466463),(1318,963883579619401744),(1319,963883581632667694),(1320,1080981572138434655),(1321,87421711663243),(1322,8043744272225300602907),(1323,136355549880488),(1324,47834259185695),(1325,981902376712265752),(1326,4722929492202801815581),(1327,16108036281),(1328,132504104698001),(1329,1080983771698561119),(1330,117661570228358),(1331,4612095881731566354463),(1332,14765629585),(1333,4722911481653858385982),(1334,270248416054075421),(1335,4464404833902378024992),(1336,138554371711148),(1337,1085497268139204777),(1338,563012083009732682),(1339,98968060395688),(1340,596749967542816779550492721177),(1341,3948017612972643049501),(1342,1135039612819579088),(1343,34760676079558595959185450),(1344,8523206506205483950226),(1345,5756068777307792465944),(1346,62871522110316104501043340),(1347,1040449725517127830),(1348,114363102093451),(1349,4722897959308023545903),(1350,936862535235395729),(1351,120407194837134),(1352,16712081617),(1353,106115221495953),(1354,139101174431901),(1355,4353895523839958966294),(1356,106115422945437),(1357,6936818043812565958802),(1358,4722911483302722854937),(1359,1121523315976249510),(1360,4612095880082298912797),(1361,114363102478471),(1362,6825871834553210798184),(1363,12953452601),(1364,128106058088617),(1365,8486466158589753508040),(1366,1085489020191482032),(1367,531472589483401241),(1368,562985691509047338),(1369,3468402267056396263455),(1370,16980582621),(1371,4353697344013394558998),(1372,8560329705974331457736),(1373,1040455772629418119),(1374,8486466158589753491531),(1375,12952510513),(1376,7932870154652696526982),(1377,1080992019110232231),(1378,508950193568473105),(1379,4058644027621698166801),(1380,35667259750294327170621519),(1381,3468402267055859392541),(1382,1121502422503882887),(1383,1745104),(1384,1121528814205984976),(1385,4612217505313207337022),(1386,8486335536606225973407),(1387,4722659247085215547417),(1388,4464643520833666670617),(1389,4353683833214512390166),(1390,4722861930511541452855),(1391,13758603409),(1392,4722897966455855898686),(1393,16980582608),(1394,113812742332555),(1395,981899081869263046),(1396,1135039612819472588),(1397,38690090632502035968426009),(1398,1022385842474016842),(1399,117661570228383),(1400,113810125045905),(1401,38689795687284131567624209),(1402,990879339733221515),(1403,106114483200145),(1404,72845455053845548904185905),(1405,9298280541963484373200),(1406,37782879889577333607358493),(1407,16175038671),(1408,14631461015),(1409,66498742214450520209424524),(1410,102815008792726),(1411,596758433233301061579059953696),(1412,4722911478904005312567),(1413,810743601982406702),(1414,38690238422652148850843677),(1415,8043618171440365387911),(1416,3468402267056396263453),(1417,38690238431651101231513651),(1418,544983389170819097),(1419,616566985499175923570521514184),(1420,792729753094414482),(1421,68727597850680),(1422,87421241925767),(1423,132506990485703),(1424,563013732679901244),(1425,3948026620171965292614),(1426,10671472663),(1427,6530723898583639613472),(1428,1121531013564825808),(1429,127008761258150),(1430,16175038676),(1431,1135039611208827081),(1432,4612231016109069262889),(1433,16175038679),(1434,1135039612752363721),(1435,16711868620),(1436,1121523315976560841),(1437,1044962122311319758),(1438,113813010899089),(1439,569519219266552935536223912070),(1440,517970588104056911),(1441,138554640228553),(1442,995365894782550076),(1443,869297544769175725),(1444,1044962122311327951),(1445,4929103435671128068654088907006006),(1446,1035945575999725770),(1447,35667554925223303713710150),(1448,6936754980772325261457),(1449,4353949547791886106646),(1450,95668787273871),(1451,1135039612819472587),(1452,9187564043225576104141),(1453,8043748804420351656137),(1454,981902930227093705),(1455,8855274911783164182555),(1456,132505111371949),(1457,1135040712935071945),(1458,9187564043226314367183),(1459,133055538421906),(1460,1040449725315375251),(1461,1117024664487215302),(1462,11879637135),(1463,936862535436583047),(1464,63228026216470),(1465,716158662482223246),(1466,981899081869263049),(1467,14631428297),(1468,14765686991),(1469,16712081627),(1470,1117024664621293736),(1471,8043712770123626700938),(1472,9298280542513306992820),(1473,1121523863249158325),(1474,8117414170877511278732),(1475,74962293182682366792278184),(1476,136355549880497),(1477,2535600817311215543840439949131810),(1479,1134975281925840971),(1480,13825335350),(1481,716158662817660982),(1482,1116928445541433369),(1483,1134992872366907446),(1484,4722929494952654798896),(1485,38689795484596856615723040),(1487,139099765039242),(1488,7449731126),(1489,1044962122311000233),(1490,8966158069548157419667),(1491,1085473624813813926),(1492,98967590600758),(1493,792729752825897095),(1494,1085463729074946190),(1495,1139516820946280621),(1496,932356186829086859),(1497,132505044336782),(1498,102815008792718),(1499,16107036726),(1500,119861130453138),(1501,1035924132972314758),(1502,936862535235526815),(1503,837765749099577482),(1504,8043712772873949134986),(1505,842260551895662646),(1506,14765645969),(1507,106114684625049),(1508,106115490029721),(1509,106115020071065),(1510,4722897968105123176495),(1511,10537345169),(1512,106115221594269),(1513,7674741834561635860620),(1514,869298643206905910),(1515,8744607970235759583400),(1516,1040428282691272873),(1517,869298644482064438),(1518,1085497266528559277),(1519,66498447057536491931697290),(1520,4612167953619255418909),(1521,96768768655499),(1522,1080943080842584118),(1523,3948026620722459303962),(1524,9335151511561802580140),(1525,7674777865008324853814),(1526,869296444452053046),(1527,427877702755090464),(1528,7121294485151041167390),(1529,574474000999941304421664088086),(1530,133056410730662),(1531,571996609764109536384279568406),(1532,968388282986913931),(1533,4058765635257266298927),(1534,38688024583653881769361433),(1535,98416425255046),(1536,508942495779250208),(1537,837765749099683982),(1538,4612194960923368357905),(1539,6161743979463571816470),(1540,788210208669253766),(1541,1646745),(1542,1135039056150757441),(1543,8043748777478558138458),(1544,1040455772025503878),(1545,13960306888),(1546,6936818043812565958807),(1547,4243246592293017018410),(1548,48060409819999336426815512),(1549,1040455773166624934),(1550,272379151208766886608579723311),(1551,120407194714251),(1552,8523413693780991524998),(1553,6862837375892594237487),(1554,8596759261230744305712),(1555,3947882487940049682479),(1556,4612194985665601552426),(1557,127008760782983),(1558,117657945956491),(1559,8929021365024385925136),(1560,13892821145),(1561,8929034874177625145458),(1562,9298249004114326233178),(1563,869293696008708231),(1564,73147133340642768407642226),(1565,8892199937224012447774),(1566,837768498281513018),(1567,132506722140336),(1568,837768498281513023),(1569,282281160255261575416230772770),(1570,1085482419764977679),(1571,96217938968711),(1572,96217938993287),(1573,119859250413631),(1574,120407194804371),(1575,133603548201018),(1576,851283145722814630),(1577,9187347845151808798750),(1578,7084391984856363483200),(1579,815247750492995727),(1580,69823804974949734867583110),(1581,12886425663),(1582,128104850071694),(1583,101716571013289),(1584,127008760971335),(1585,981898531710288010),(1587,106114684657835),(1588,12483674175),(1589,117659421818943),(1590,119858445107263),(1591,1135044011469701289),(1592,136902151209113),(1593,1121502422503882858),(1595,117660629778495),(1596,1085473625149415478),(1597,869293696008462390),(1598,14430118095),(1599,14765711567),(1600,9150548901256321810494),(1601,2287666513556575346717),(1602,4611965274043233591325),(1603,4722897966455855759407),(1604,121502410858550),(1605,716156463526002742),(1606,87421443252359),(1607,4612167953620597465117),(1608,4722911482202070376473),(1609,4612231017211601076286),(1610,563013731270271036),(1611,409875400350056474),(1612,4058576456583313965070),(1613,131957301805227),(1614,121509726740635),(1615,563013731270271005),(1616,76169189346985196632096797),(1617,58335135439958581210570832),(1618,6863022060318875836588),(1621,4612231017210325729309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574522,get4 s2574522 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574522 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x8c45c6c6250b85 0x1eac47a83031882 0xe141ab82bb1696 0x16143d6875b070e) (w 0xd8c1b2877d013a 0x16161838c5b112a 0xe141268a010d59 0xac5a546ad84f2)) (q (w 0x94c1c38385049e 0x18a43d487b10bfa 0xd943be86ad0f56 0x316c0c6818b06c6) (w 0x1ab62c28307112a 0x1e7418f834907a9 0x4621eac2a50eaa 0xe1c12783570056))) (q (q (w 0x9e43adc387003a 0x2d2e0c6818b01a2 0x6340c580d10eb5 0xf523adc89518b6) (w 0x189c3d785530aaa 0xf562a583830586 0x4640eb802d0a8d 0x1ebc2a687a7003a)) (q (w 0x152c1ea835705e6 0x9c42db85b51882 0x1eac3ad825304d6 0x34435687ad1696) (w 0x199c32e818d0316 0x22541b183650efa 0xf562c2830718b6 0xd2407481451311)))) (q (q (q (w 0x245874585801e 0x1ab618283808b6f 0x2626128805b1395 0x2c3e218842b049e) (w 0x2d2e13b827917c9 0x316c587879f049e 0xd8c18383650efa 0x2d2c3ad4b0f87aa)) (q (w 0x316c1b2877d07aa 0xf423adc363060e 0x62a5cec02f0a7a 0x10b4017818d17d6) (w 0x2254587875b0f3e 0xf542188363060e 0x171c0fa8bd68eb7 0xe1c1c288d30b8a))) (q (q (w 0x2d2c36a84370f56 0x10c43ad88a10122 0x316c44a877d07aa 0xd8e1b18365060e) (w 0x92c5f18227042d 0xf561c9859286cb 0x93a3adc32f1371 0xe7c4154895838e)) (q (w 0x108c2a448a18ff6 0xf561ea8568961f 0x325a5a5cc630775 0x2c625ebc42b07a6) (w 0x2cac2b54be580ae 0x198c54b456b8a86 0x153441f4a978cd2 0x25c5294beb9056))))) (q (q (q (q (w 0x31d627689ba98cb 0x155a03dc07b015d 0x94c2fe43f387e6 0xeae04f83aa8aaf) (w 0x63264bc45f192d 0xd2c1c14ca78122 0x209c2a6883a9953 0x32be0098c08995b)) (q (w 0x9ac1388c370022 0x4400986c09963 0x31642a44cb3801a 0x32d604b8c1e98b3) (w 0x32de31382c30705 0x32e640385df1015 0x249265dc4451779 0xf5c2be4cbd98a2))) (q (q (w 0xd8c00b8736997f 0x330e18f89249983 0x3302662c3650b89 0xcec47d4cc181ea) (w 0x34448d4cc7867a 0x140c48e491b801e 0x309661286269993 0x4e43b4c4ed0ed1)) (q (w 0x333621b85fc9997 0x3400880130369 0x334600981ae999f 0x1fda5a3c26b168d) (w 0x20d2669c6e7086e 0x20b266ac8390bbe 0x20443fa8727191e 0x205266bc7491072)))) (q (q (q (w 0x204a66cc72b09da 0x1eba66dc72909da 0xe0266ec7ad0bbe 0x26ea66fc2f904e2) (w 0x1d5c3a44ce1866a 0xcfc0a6831c8eaf 0x339618f89ba99c7 0x1d3a673c6310e6d)) (q (w 0x9743674ce98c5a 0xf561ea898a99d7 0x33b6029805b0855 0x1d32677cb710e81) (w 0x58458c4cf19372 0x33d65c5864099e7 0x2e0617c85611701 0x189a4bfc2e512fd))) (q (q (w 0xbcc6674cf785f2 0x1c0a67bc62719ee 0x1ef412e86f70842 0x24c38286f10d96) (w 0x10ac1dc80790132 0x291c37988bd1546 0x291420285110dde 0x285452d84b1123a)) (q (w 0x2bca210c5190dfe 0x1c14365854d0b06 0x2ef453e80930de6 0x19b431b8701085a) (w 0x1c0c28a86ef0cca 0x2bce37e85130df6 0x211c45e83f91239 0x136626c842699f3)))))) (q (q (q (q (q (w 0x13c427983990752 0x33e64238cf914b6 0xf041e68af30e11 0x13c41cc8cf9132a) (w 0x2bce27a870b09e6 0x2bca67dc31f1371 0x296a579c4f3123a 0x2bcc2108af30966)) (q (w 0xac02b81ae8843 0x93c0c6818b145a 0x97437980a3049a 0x1bbc2a6894104a6) (w 0x296c25985110e12 0x22ec38286cb0dfe 0x10842188445088e 0x2852210ccf90e02))) (q (q (w 0x1bec28986fd13c2 0x44c60c44218842 0x4c37849418926 0x1b12579c00d0022) (w 0x30660098011001a 0x33e6009800d0361 0x4c008800d0ebd 0x33fe1b1830c99fb)) (q (w 0x34062d285a11045 0x1c7a43cc87901f5 0x147c5644d03826e 0xd8c4394ac98c0e) (w 0x341e2ac84fa9a0b 0x342614b8363184d 0x30646848ba71615 0x6c41a08c3d063e)))) (q (q (q (w 0x340d786291866 0xd2c1a780130022 0xd2c1a78ba90706 0x19243134b0b8706) (w 0x2c2e58583830aca 0x20325d3c64d0b85 0xda43cc4d098a3e 0x50c6814d0b86c6)) (q (w 0x2c2c1be8b8c9a07 0x195428c85c0971b 0x2c2c5c686250c46 0xf5c36845718ae2) (w 0x71c0fc824a9617 0x343604087f6971b 0x343e08280fd0df9 0x344614b860b05a1))) (q (q (w 0x344e3cc82030f51 0x15c432a82bf0bf1 0x12c03a4d158c52 0x146a68bc18102f6) (w 0x182c4f74d198a52 0xd8c4f74d1b86c6 0x4f40a1870c93df 0x143c288873c9a3b)) (q (w 0x1bd407f87a09a3f 0x268c3cf4d219a1e 0x34641c24d238f52 0xdf45d34d159a2a) (w 0x349600880149a33 0x345432589290b81 0x3435549299a32 0x27ba68ac0110026))))) (q (q (q (q (w 0x2e9c1c04d19839a 0x30744064ba79252 0x342c40787bb0f46 0x32a460c4c1d9a02) (w 0x30ce0098c329953 0x349e1018d1d0619 0x28b40c5801102c9 0x80c693823d00f2)) (q (w 0xc7c1a8834b187a 0x18ac4358d010706 0x94c142827f04f2 0x32a43168929174e) (w 0x13ec4358d0b183a 0x18a4293862b0c5a 0x9fc14282531252 0x1072435cba704f2))) (q (q (w 0x41416949298a2e 0x30761b1830a974f 0x62243ec48d10f9 0x6641bb4ca9804a) (w 0x8e41694d2785be 0x201a694c66b061a 0x1f52695c60b0c22 0x208a420ca191082)) (q (w 0x8fc43987a9039a 0x20cc2de87d29433 0x169c2d087f29a5b 0x19dc33a88369a5f) (w 0x34ce28186a29a63 0x1d1269ac4b50e3a 0xe1269bc7010332 0x5c3db4d3984ee)))) (q (q (q (w 0x9f41c24d3b86c6 0xe7c2d1841a9a7b 0x77404f8b6e9a7f 0x19bc21b8a2a96df) (w 0x6e00d81269457 0xd8c3d08d211a21 0xe641de8cf49a83 0x29cc27284ff100a)) (q (w 0x844064809117be 0x62c0128c2d113a 0xc1c3b087df0312 0x84633681df0b02) (w 0x31241dec1471139 0xef61de818a99eb 0x310e2ef85e51885 0x2ed255dc1d71575))) (q (q (w 0x31742b54d438122 0x16543354c5d8a86 0x351e0a48af09a8b 0x1b426a4c14d1139) (w 0x5144864d4b87a6 0x201c65c899e921b 0x3536048818a933f 0x25c26a7c1430ff9)) (q (w 0x26c1264087810e 0x35460f384fa92e3 0x18fa6a9c1471399 0x27444e4d559972) (w 0x35660ab889c9aaf 0x135a6adc1410cf1 0xd8c3354d5d84a6 0x35862ac86269abf))))))) (q (q (q (q (q (q (w 0xdda54fc1d5153d 0xc9c3388d6386c6 0x1af634586bc9acb 0x359e44782271315) (w 0x1d8a6b4c4550b89 0x1c726b5c27504de 0x30726b6c6dd179e 0x6546b64d4f9a9e)) (q (w 0xddc6b6c6fd0336 0xc9c33883631a4e 0xb7c26286fc9adf 0x35bc6b9c8ef1ae3) (w 0x35be3d0873f0f9a 0x35b2165c2cb0615 0x353c39f4d6d8332 0x35be6b787b89a9f))) (q (q (w 0x68437e890d0e39 0x25c36e889d0346 0x2272486c091013a 0x41c5b94d7580ae) (w 0x25c626889c96e7 0x4d460e4d77813a 0x35ee1708d649af3 0x19c43d08d7306ed)) (q (w 0x1a4c6ba4d7d8f9a 0x16f26bac0d1049a 0x62c6ba82531ae6 0xd8c6be890d031a) (w 0x35ce3e683270f42 0x35f6321857309a5 0x68437e8cf50e39 0x6340c580d10346)))) (q (q (q (w 0x35cc3dc490d921a 0xd343b14cf59ade 0xd3417b87629adf 0x35ce5e58385070e) (w 0x22960ea88a517b1 0x20226bfc1c70495 0x171c2a585590c3e 0x1fb432f8659088a)) (q (w 0x9e42ce88010b3e 0x2a9c4018595100a 0x200c2ca880504f2 0x17b41798c24954f) (w 0x19bc2c18ad310da 0x9c413588050ec6 0x2b4e1b1825304f2 0x35ba612c4450789))) (q (q (w 0x36061c288d305d2 0x1fb44dd8c251009 0x360438e8c8f09da 0x1e84436860f1002) (w 0x2d8c2228abc9b07 0x13b43f686d1184a 0x20146c0871d191e 0x19ac336866f1012)) (q (w 0x18dc1b18ad31b06 0x18bc3fe8aa71006 0x19bc1798c80957b 0x9c413588050ec6) (w 0xc7c1c2838304f2 0x18bc4548aa7157a 0x1cfc67a87b906c6 0x2af614b8c1c954f))))) (q (q (q (q (w 0x320c38e4ad38f42 0x9c4135876296c7 0x2012640cd731796 0x19ac16b866f124a) (w 0xcbc38e8c811a82 0xd8c4548d4f063e 0x320e3d082970e7e 0x9e440285951005)) (q (w 0x35be1a48d6e9a9f 0x171440485811aa9 0x20144008445184a 0x167c2ca859d0fda) (w 0x196431b8d4f1006 0x360e16b83829aab 0xcbc38e8c811a82 0x201c39f8d55063e))) (q (q (w 0xaf40bd4c818f72 0x1c746b784f70706 0x1d8c1858135026e 0xa5c1b1827104d6) (w 0x23d46b74d558f42 0x35fa6c2c385070e 0xb5c4d082cf0446 0x2d8a6c3c385070e)) (q (w 0xa5c1b18d551b0a 0x2d8e3dc87a1100e 0x235c15e84391a2d 0x13dc33583830a36) (w 0x9ac40287630cde 0xd8c13c827104ee 0x3614197871d063e 0x320c5b1832f0e3a)))) (q (q (q (w 0x2a9c4038d2b1902 0x1cfc67a87b90f42 0x18dc1b18d86954f 0x29546bb818a96c7) (w 0x31d44014c81826a 0x1c74197862f0ffa 0x9e440287b91796 0x33d4138826b0ec6)) (q (w 0x35560158bbe9907 0x62c0c681470232 0x26ea6bbc58518ae 0x297438e4d85865e) (w 0x1ff440185831aee 0x2a9c3dc8c830c5e 0x9c4135876304ee 0x33d413c88050cde))) (q (q (w 0x353e6a78cf49907 0x35de0e380f7156d 0x19ac1cc8b6f1449 0x2a3c68b811909fe) (w 0xaf462b8a23031a 0x35bc5e8858505e6 0xcbc60e4b6f8ec6 0x32065e5871d1902)) (q (w 0x28c4018a2b0fd9 0xcbc60e81350316 0x353c6408b6f0e3a 0x320c4038d2b052e) (w 0x201436e87630cde 0x9e4138827704d6 0x1ee43d0836304a6 0x190a515caa719ea)))))) (q (q (q (q (q (w 0x3240bc84e50422 0x514511818900ea 0x24404e866d113a 0x7d45f1824f1012) (w 0xd340f482f918be 0xe1418f83871ade 0x201c14b8b628423 0x2d8e6958d730f72)) (q (w 0x2f9a108c2111b0d 0x13b405187ed144a 0x1d8c38e8a551402 0x1ff440188f51ade) (w 0x8425b7c7b90c5e 0x201c6958b63052e 0xe141c388d316de 0x18dc3d083631456))) (q (q (w 0x8465538cf50f72 0x1bf2515c32f18e9 0xd8c6424aa797fa 0x50c31787fc96c7) (w 0xd4c1aa876296df 0x844314880a97fb 0x3206115817698bf 0x200a641c02707a1)) (q (w 0x754642c8010b3a 0x19d4262880899eb 0x179e23f85e69a9f 0x357a6b9c59f1005) (w 0x235c6b98d4f1a56 0x202c3d088c30fda 0x317c10887b90f9a 0xa5c62f88069a9f)))) (q (q (q (w 0x27ea6b9c7a10f72 0xb7c62f88071a56 0xd8c6a786fd1a42 0x1cfc3e687a10f72) (w 0x361e31488069a9f 0x3940bd4d89852e 0x25c67a889d17fa 0x7e4126824b013a)) (q (w 0xd8c1858309026a 0x353c6b98b271016 0x2c9e3dc82110f9a 0x6240c58107113d) (w 0x34ac593866a913f 0x18ac3fe88cb18be 0x202c3d087b906c6 0x1ee41b18aa70422))) (q (q (w 0x2cb2465c7cd0f42 0x20244028aa78976 0x5ea593c6750cee 0xdd2076c0ed1af2) (w 0xa5c07686fd05be 0x9cc4038bfd0ec6 0xd8c129862904da 0x3b648686dd164e)) (q (w 0xef65b98c490779 0x329c5b9cd750315 0x3b448686dd0122 0x1f346a78b271196) (w 0x1ee43d082111016 0x25c0a2889c81db 0x353c62483bd113e 0x2c9c1b189d2877b))))) (q (q (q (q (w 0x63244fc6fd05be 0x5146ab48cb96e6 0x5ea4e9c189031a 0x22744e981450192) (w 0x227c465809d012e 0xc7c6a787a1077a 0xef63dc87cd01da 0x2e444fc48f0301)) (q (w 0x1b744e9c51b00be 0x1b7404888cb121a 0x3b418f83bd121a 0x17a076cd4f0f9a) (w 0x29521dec51b097a 0xa5c60e88cb8c56 0x1e8462f8807164f 0x1c7419282111016))) (q (q (w 0x1f343dc80ed16e7 0xb2e165837681db 0x3b410885051015 0x136c544816481db) (w 0x10ac0c6818b01a2 0x1ee40768b7289b7 0x35046c340ed8f9a 0xd2c39f8d831792)) (q (w 0x2dce13582710ec6 0x2ff628d85290ca9 0x20141b18d451005 0x28c21f84da98bf) (w 0x14144628c5f144a 0xe0c15f862b17fa 0x1d8c339834b16e6 0x9e4138826b100a)))) (q (q (q (w 0x3b4108880b0f72 0x1d8a26dc86d1012 0xe1c1c2834f11ea 0x3b4108880b11a6) (w 0xbcc1c144db89b6 0x9ac3b1834b16e7 0x18ac3fe4c5f84e2 0xba41a7876299eb)) (q (w 0x202c62f88d3070a 0x3b626d80ed0422 0x1e1c108c5a11005 0x24ec25d8c3e89b7) (w 0x10141cc4c5f900a 0x35162e289791a83 0x11546a7cacf165a 0x94c12c86dd1aaf))) (q (q (w 0x73438888050b7a 0x1c4640182031016 0x17145678d411659 0x201436e8b4308aa) (w 0x16f4129825b04b2 0x1e8447787111002 0x3b440587cd0f0e 0x35c42de47118f72)) (q (w 0x35d60be85c89ae7 0x26542628405080e 0x201436e84550a36 0x35e6129825b04b2) (w 0x1e843e687111ae6 0x1ee440580ed0f0e 0x35ce1b182ce8e23 0xa5c6c3c3630611)))))))) (q (q (q (q (q (q (q (w 0x356e09f8d5a9b17 0xb340e4867d061e 0x363612083630396 0x2af26c7c2031005) (w 0x364e1978d91826e 0x1ee439f8b6f19fd 0x3b426d8d5e9b2b 0x202c404866d10da)) (q (w 0x17f44014d978f72 0x201436e825d1b33 0x146c2188445088e 0x235c4548d9b89ee) (w 0x3654197871d1b2e 0x202c07687870f72 0x1ee407687871b1e 0x94c0e68c5e9b2b))) (q (q (w 0x19ac337823d0482 0x2b7c4ca4d978f42 0x365c03e86dd1b3b 0xd8c186832f0e3a) (w 0x36326cbc73f16de 0xd8c67f832d0652 0x146c1fc89949b1b 0x1fb436e84470856)) (q (w 0x363403c808300fa 0x1d843ff87df1b2e 0x2dbe39f8b6f0f42 0x14e46c6c4f31329) (w 0x367e46b88a91b2f 0x72414a4b6f96de 0x36860fd82010396 0x136c6ca8d8f16dd)))) (q (q (q (w 0x3b43c387b91016 0xcbc6cd871c96df 0x357c46b88a91b16 0x201c695880b0cda) (w 0x1c7427b8aa69b2b 0xc3c0a181370ffa 0xa5c39f8363100a 0x367c6af4d9b8f42)) (q (w 0x36544048d9b0cde 0x1e844038d2b1016 0x1ee426d8b6f1b1e 0x19aa5b7c0ed0f0e) (w 0x1d8a6cac3630422 0x9fc6b78d9b96e6 0x321a6b7cd81050a 0x2dd41cc4d9f86c6))) (q (q (w 0x288c5ef84ff03ba 0x26444e80c9020e 0x29546ca8a2515e2 0x62401288090cda) (w 0x368e31781350316 0x6341c380f7119d 0x90411d807904a6 0x36961b18984919f)) (q (w 0x1ee41b18da31309 0x21b4076878716de 0x11145be49859016 0x227401689810a8e) (w 0x6340c58a2d028e 0xf6c06286789b47 0x26404f8a09113a 0x1ff451281c51b46))))) (q (q (q (q (w 0x200433e862f0d1e 0x71c0e681cb0392 0x200c1018d5f0476 0xe0c38e825303da) (w 0xcbc1968329070a 0x21b43368985063e 0x1d843ff87df1012 0x1ee440587a106c6)) (q (w 0x2dbc38882110b96 0x233a0e2c0ed0f0e 0x200c1edc20306c6 0x33da467c211039a) (w 0x24ec13f85430bae 0x357c337880518be 0x200c10883db038e 0x26521edc8cf1002))) (q (q (w 0x14e452a88cf8a06 0xf6c3178a251b4a 0x19bc6ca43db9016 0x261646785389277) (w 0x201449d862f144a 0xf6c197871d1ade 0x8405d43db9016 0x97408c822f0dba)) (q (w 0x317c0c68a2d1342 0x36041c284c7070e 0x8ec120825300f2 0x200c101821106c6) (w 0x1e840e283db0c1e 0x1e1c3dc8b6f0e22 0xd8c18482cd01da 0x7141ed88030406)))) (q (q (q (w 0x1ee45b787110f42 0x146a166c0ed0f0e 0x10c42fe4309919e 0x94c6b788050612) (w 0xc7c19783850e3a 0x202c0e28803059a 0x361a0e2c7110f72 0x1e8440382971b1e)) (q (w 0xc7c6c189ee859b 0x14821edc8071a56 0x34ac1b1899f190e 0x289249dc80b0cda) (w 0x52c0a2889d013e 0x1e340c4818d00a2 0x72434186b91276 0x360c38e8d1907b6))) (q (q (w 0xc7c197832d0652 0x1d843ff8809059a 0xa5c695880b06c6 0x200a1edc7a1100e) (w 0x714166493b984e 0xb363dc80ed0f0e 0x19bc2e8863b0b69 0x2e6418484310a42)) (q (w 0x7340e4867d0d1e 0x2014218866f13de 0x94c16b8d6f0612 0xca41c283830e3a) (w 0xb3418f832f065a 0x34ac14b83db09b6 0x1c445b781c5100e 0x1ee43b087ff1016)))))) (q (q (q (q (q (w 0x71607687870f42 0xd8c1ba42cd8c52 0x17442f385d48653 0x1a3c361852107b7) (w 0x174226dc67d0d06 0x1adc0db85210bc2 0x179e22a851a8bc3 0x18ee0e68d890d8d)) (q (w 0x1ee43d08d890389 0x1e1c1b1893b0d1f 0x289235bc7b901da 0x1414402862b15fe) (w 0x15ac0e085f88e23 0x1cfa49dc5050caa 0x8cc2c8499f9a42 0x100435184c9091e))) (q (q (w 0x16a449d851b1482 0x200431485270e22 0x141436381c70c76 0x16846af87a11012) (w 0xc9438e868f1006 0x1f3433a86b7063e 0x71407687870f72 0x3512119c86d1012)) (q (w 0x50c67a45918916 0xd8c6c7830e8c77 0x1c4639f863b0d6f 0x94c1c283511195) (w 0x4d40c58079047e 0x1e8249dc21106c6 0x19aa504c86d1ae6 0x230c3f6862b1192)))) (q (q (q (w 0x171a464c21106c6 0x3e43404b6f888a 0x8040fd82d10bc2 0x1ffc3ef8d870406) (w 0x20243d083630ec2 0x3e637e880710da 0x23141e683c10a8d 0x7b43b182bf17fa)) (q (w 0xc7c1c18385060a 0x72440088c901f2 0x28240e381cd0396 0x3e63c3886d0f42) (w 0x6222f0c93b1839 0xc2c1b181350f1a 0x1c4443687a106c6 0x232c35b430b8f0e))) (q (q (w 0x1d8c15f8bfd0a0a 0xe0c1c281ed04fe 0x19cc402830b063e 0x3e6404878701f2) (w 0x18ac52a831f1839 0x3e416b8a951b06 0x1ee4119868f059a 0x1b7207cc1c501da)) (q (w 0xdcc0d18ae308aa 0x19542f980f28467 0xe4420184010196 0xc244ca84c50976) (w 0xc7c192871d0a0a 0x131411986fc8197 0xd8c1948677100a 0x35c406587871af2))))) (q (q (q (q (w 0x3b43d087b90f9a 0x2b4a065c0f9038a 0x27ea079c73f0c76 0xc7c6388d211b06) (w 0x1e841b1873f01e6 0x8ce3118bfc81e7 0x201c3d08351164d 0x8cc1ec88c48617)) (q (w 0x200418583850706 0xa5c2f081c7039a 0x1e8469580f315c6 0x151c40040f3900e) (w 0xefc4f781c7039a 0xe0c11988c50792 0x2b8c079831f070a 0x3ce40387a11a56))) (q (q (w 0xe0c465831f1579 0x201c07982d7152a 0x1ee407c80cb059a 0x71407687870f42) (w 0xa1c14087628197 0x3ce5f1841e81db 0x171a07cc5ff100d 0x146a0e2c55b08a6)) (q (w 0x11344ca423389ee 0x2312143c51b0503 0xb36571828708a2 0xc2e27f89c10611) (w 0xc22194cd991015 0x4ac05e437380be 0xf660d0871c8257 0x107e43489771045)))) (q (q (q (w 0x1fda226c2e106ed 0x20ea229c82f0b3e 0x127a2f0c6030c12 0x1d4a2f9c389071a) (w 0x117c52c463b8142 0x1a3e19a871a8d03 0x21fa35bc5a10e49 0x8a444747118c22)) (q (w 0x28412847538462 0x1ffe51f8d608f1b 0x1fd2434c5951021 0x1eaa464c59f0b2a) (w 0x1fc2465c7a70ab2 0x15842a3493b8b4a 0x184430687a68ac3 0x19ac545893a93df))) (q (q (w 0x82c136824c9277 0x27545ca86f493f7 0x27544d486f89413 0x348408186ee9353) (w 0x167c38149d58926 0xd7c3794a3f8df6 0x4467c4a558df2 0x27d62d289f49517)) (q (w 0x218a54ac2e110fd 0x166c3fa4ad385c2 0xb8436a4b278b4e 0x16c1f34b958dd2) (w 0x1f2c04086d887cf 0x1c9c09c88109733 0x1f8435d87e4984f 0x1cd4226874c98bf))))))) (q (q (q (q (q (q (w 0xc3411b88a6889b 0x4f438d42378286 0xc9c11b430d8fde 0x181439542378cd6) (w 0x4143d148a78e2a 0x5446a44c878ffa 0x340098d2499eb 0x34660a1879899f3)) (q (w 0x1fda4ecc9d91061 0xe2c4944d258bfe 0x19d45694d458712 0x129e25388a295a7) (w 0x8de1b08671046d 0x3e62f080f91011 0x21922f0c6090d75 0x1fd2451c3450686))) (q (q (w 0x5e26a4c7f30b06 0xb843fc4d6f908e 0x183c3d04d718f3e 0x1afa400c9ef1002) (w 0x35e6008800d0026 0x36063a686010e89 0x4400680130d69 0x206c3f388b89b13)) (q (w 0x8c44c5476f8ede 0x248c33548b98b86 0x36562f686269b1f 0x170a6ccc58b15a1) (w 0x8845454da38462 0x3696480874a8443 0x369e30586070f4d 0x13362bf84cd0ba9)))) (q (q (q (w 0x15fe1a7834b199d 0x1e8a2eac6bb1029 0x1d226d4c8150c0a 0x21cc3f94ceb99d6) (w 0x80c41648738f6e 0x181441f4dab8f86 0xd2c5e44dad8f62 0x7040e1828c9b5f)) (q (w 0x308e61187c29b63 0x21e26d9c6071045 0x1f1a685c0171a16 0x34f26dac7990c0a) (w 0x181441b4db7867a 0x343b34db98f56 0x34f26ddc0130022 0xa246c44dbd869e))) (q (q (w 0x17f460c4dbf84fa 0x1cac301871c9b83 0x32061a68c809b87 0x277c45e83fb0b89) (w 0x17fc30088269b8b 0x3726303883a9b8f 0x20d26e5c15309c5 0x2daa6e6c8391926)) (q (w 0x80c4194dcf875e 0x37244144dd18f92 0x373441b4dc79b8e 0x349669287f89b93) (w 0x3346008800d19a1 0x1d026e6c3af10bd 0x15744c54dd38c5e 0x375e0df82851bab))))) (q (q (q (q (w 0x29926ecc3fb15cd 0xa32532c02d094a 0x2d8c3934ddb845a 0x166c25385b49bbb) (w 0x20b466a80de894f 0x26ec40840df906a 0x307e0428c1e9bbf 0x368e13f8da30709)) (q (w 0x2ec05f83cb0081 0x25161a689448797 0x378637480810ff1 0x3272686cd0d0dcd) (w 0x8d44204c9d87f2 0x250608689409083 0xc3a6dfc2831b7d 0xd8c550430f86c6))) (q (q (w 0x34fe2898d3e9543 0x246a591c50f1645 0x70c2c2491b81a6 0x2e9e3088ba68b0b) (w 0x2e026f1c6030c39 0xd746934b818382 0x218e33b88629a4f 0xfca427c35f109d)) (q (w 0x6b462143f38a56 0x1af629686bc835b 0x27d2621c1ab1b41 0xda456949f586d2) (w 0x36862d3823c95a7 0xdd250cc3631431 0x19b430d4de586be 0x27a61ae89e89bcf)))) (q (q (q (w 0x37a14ac1ab0529 0x330422640df8c02 0x129e33684a6889b 0x342a694c3691a51) (w 0xdac5d34d0b8cd2 0x34461b18d10974f 0x6b26f4c50f17cd 0x340450c41ad8a5e)) (q (w 0x27a633a89e89433 0x37e41b80df1049 0x2a2a6f5cb6712a1 0x180c3744ded844e) (w 0x16844174def8dba 0x37ce2d087029be3 0x18bc39b8be10e81 0x9746664df58c62))) (q (q (w 0x37e62d087469bef 0x13226fdc0811a7d 0x288c22b8dfd959e 0x37fe1978caa88af) (w 0x1c5a700c13d0e59 0x29a701c7bb09da 0xf3453e4e0580a2 0x2faa703c51b1bfa)) (q (w 0x227a5f5c61f1926 0x65c37f489f89fe 0x1b32704c7410dbe 0x2a0c3774e0b832e) (w 0x1d3c0c8872c9507 0x1d240c887269c1b 0xcf419d8cb29c1f 0xcf419d8c329c23)))))) (q (q (q (q (q (w 0x2a0c0c88e0a9c27 0x385625e8b2c9c17 0x38160c68e050311 0x37f270bc5f917f9) (w 0x10dc69f4b7596ea 0x2dd65118b749c33 0x2032509ca131509 0x146a542c723027a)) (q (w 0x168c3fa4e1b89ea 0x32b2421c843104a 0x209a5f5c61f17d6 0x20aa656c82f0b3a) (w 0x25d270ec8330b3a 0x2fac6e443d587aa 0x2fae46988fa92eb 0x1efa475c34d11d5))) (q (q (w 0x1c926e4c7c10b3a 0x203a70fc7230b3a 0x1c12710c80d0b3a 0x38343854e0f9c1e) (w 0x388e0cb86e89c1b 0xe02712c31f0705 0x1ca2713c34d04d6 0x33fa714c7070322)) (q (w 0x24bc4be4e2b863e 0x333a497c079188a 0xa242c84e2d8692 0x24be622892f0a36) (w 0x13c42798b430731 0x1d3c6fa87469c5f 0xc0e84df58e1a 0x6ac34488770d2e)))) (q (q (q (w 0x1624352869c8007 0x7ec1fa82b30532 0x5ac03086430c82 0x2d8c2768cff02da) (w 0x20cc3928703065e 0x5ae2cf87f080c3 0xace3a488ab0e99 0x2a0c386819d0d9d)) (q (w 0x9c41c343f59c16 0x347468187408b13 0x1a7609e8de88d13 0x3682352c0811a09) (w 0x385c1c248ab8102 0x3002541c50506a2 0x1440c44c0185da 0x56c0a8870c9c17))) (q (q (w 0x55c0a486be9c2f 0x1f3c32287ca9c63 0x18c46e346458fa6 0x176c314887c9c67) (w 0x55c0ad86c090fb 0x38de1cf87f69c6b 0x38e63e8859d0fa5 0x1aae355859d0d89)) (q (w 0x2dc424e8e37104d 0x38ee3ba83989c6f 0x109c1c983fb0771 0x5ac41143fb95ce) (w 0x21de10c887682d7 0x5ac2ce85a30fe5 0x1d142ce874682d7 0x2f065e0842e9c7b))))) (q (q (q (q (w 0xf7c4ca4e3f805e 0x1d0428b87ee9c83 0x66437d4d1f9a3e 0x1bbc28b86fa9c87) (w 0x203428887449c8b 0x203428787f09c8f 0x37ae0058dea9c93 0x392e408850f0fe9)) (q (w 0x30d2726c50f0dbd 0x187461aca0d0a1e 0x328665087169c9f 0x1cda728c0a31811) (w 0x257c64a4e538b7a 0x1d3c28b87fa9cab 0x328672a8ca09caf 0x395640885110e91))) (q (q (w 0x12ac25281dd084d 0x1d2c28b87f69cb3 0x202428987f89cb7 0x397e67080729cbb) (w 0x12cc25584b11c75 0x101442c4e61888a 0xe9e1fd83a70772 0x1eea42cc5dd1941)) (q (w 0x1fea650c7b70a1e 0x1eda731c8170a1e 0x39963f7871b14ba 0xe62733c4f51c5d) (w 0x192c5744e698752 0x38bc28d4ae9880a 0x11bc25085509cd7 0x1e1428787888aa3)))) (q (q (q (w 0x393672686da8f0b 0x1c7a732cd491cc9 0x1cda736c71b0a1e 0x1e7a3dcc7b90a2a) (w 0x391228bc7350a2e 0x12d44b485df13ba 0x235c330865b0966 0x18ac72b8e5b0a2e)) (q (w 0x235e07e870c8a2f 0x34424b4c2d71a21 0xb9424a4e4581fa 0x26d43a686ef052e) (w 0x28dc35187350e96 0x31f406587b90a2a 0x18ac28b851b0872 0x14543d044958c66))) (q (q (w 0x14543a545178e6a 0x145646a8cb90bbe 0x1ee64f382e100e5 0x144639a85110f45) (w 0x235668f8c7f1151 0x27544cf4495892a 0x12563178494933f 0x23524eaca1b1c8d)) (q (w 0xb944ea4495892a 0x278424a48d5917a 0x1a8c4ee842093ab 0x145c50dc6610cb6) (w 0x14544ea849509e6 0x14564ea849509ea 0x13cc28a899512d5 0x145631789d5092a))))))))) (q (q (q (q (q (q (q (q (w 0x145e45e83f913bd 0x125422283a7874e 0x25ae28a8d1f1152 0x25ac462850116b5) (w 0x145468f88a9092a 0x291446a842092d7 0x259c2888d1f096a 0x12544b58e551152)) (q (w 0x347c4548b5d0a2a 0x12cc24a85190a2a 0x40224ac5151152 0x68436540018002) (w 0x14460898b1c8203 0x5145814515892a 0x198432d8e4e9153 0x51c0358b0291ab))) (q (q (w 0x9c2a34967892a 0x125408983b5031a 0x19a40cf898292d7 0x2756644879e9307) (w 0x23524efc50f101d 0x12d421088dd05ca 0x146c4ea89e1118a 0x196c62f87dc91ab)) (q (w 0x28ca58ec6610cd2 0x3812519c66105ca 0x2d6e24a800b0222 0x10842e0854b1465) (w 0x247420289d5096a 0x19a42a58bf296bb 0x15347248bf38cc2 0x28ce07b84a51466)))) (q (q (q (w 0x12541728051031a 0x28cc0c44c5f9c96 0x392c24a82e518be 0x6ac6b987589467) (w 0xcdc32141ab8cc2 0x73c0d58b8b036e 0x179429782e50cb6 0x6ac00280008357)) (q (w 0x154c47c86a70d2a 0x178c29782e50aaa 0x25ac4d58b5b046a 0x28d42a5854d1c92) (w 0x24741f68e4d1466 0x27f47258b1d1cda 0x1b243dd400585ca 0x1b243db41ab901e))) (q (q (w 0x1e140d5850f0fe6 0x4440c48ca7026a 0x1446c85151356 0x139446a863116ba) (w 0x398c46e84b50842 0x140c7368407118a 0x146c4ea89e1123a 0x260c73641ab892a)) (q (w 0x6ac039891d0a06 0x237417288c51cc6 0x275425a842113c2 0x277c3f941ab8a36) (w 0xcde03c8d04836f 0x146a287c5130ff5 0x6ac5128515938e 0x67c0d186cc8357))))) (q (q (q (q (w 0x35c42c85da8aab 0x14940c4809902ca 0x22f472c842b0942 0x1254522894d0662) (w 0x6ac3188acf09ca 0x67c60087968d4f 0x12d45228421148e 0xe9c19888390e5a)) (q (w 0x10860d584950d4e 0x176c43e84910705 0x62404c816501ae 0x396421584a10a4a) (w 0xcc4522894d117a 0x12543188acf0356 0x1086210807301af 0x35c41b8e5f0e55))) (q (q (w 0x20fc41883a70662 0x18a427281ab0842 0x24c5e940d78a36 0x1b12210c49508da) (w 0x1acc45886b50a1a 0x2a8c04c86350f7a 0x13941d38a450856 0x35c0d584950a36)) (q (w 0x2a8c04c86c081af 0x2f843e387bd0856 0xcc4523872b0f2a 0x20fc418851b148a) (w 0x6ac24a80d7102a 0x327421540d790aa 0x40608086ec874f 0x11b637281a30e09)))) (q (q (q (w 0x227206bc51501ad 0x12542158aa30132 0x37f428d890f148a 0x8c06581ab092a) (w 0x18b406540d781ae 0x35e28a80d68357 0x15aa248c10b13c9 0x6d44c081af0372)) (q (w 0x12c406b46a79302 0x2dd23c2ca250eb3 0x1e1406b84c30eb2 0x143e287880a8f0b) (w 0x215638e85130e35 0x2f4060822b00ed 0x2356317878490b3 0x260e40385130fed))) (q (q (w 0x177c1c98a1b13a9 0x35c52088d51306 0x29243ac850f1cba 0x523acc78501ae) (w 0xf0426c48d58346 0x146c3ac878501ae 0x1e84289879e81af 0x1bec28986fc89b3)) (q (w 0x1b5409d87aa8eb3 0x156459d47858f3e 0x1f0c67087c893ab 0x202a4efc7170f82) (w 0x79c63749fd8c5a 0x341c2ac85431437 0x161c31284fa9467 0x298c3a880731702)))))) (q (q (q (q (q (w 0x18c4555852715f6 0x22bc06588030ffa 0x108424a8a47117e 0x13045228995080e) (w 0x2894467871d098a 0x35c25980230a36 0x10842a780d68843 0x2892210c51901af)) (q (w 0x12ac02f454f9666 0x35c4298e4d0ea3 0x29264eb82e5144a 0x271410380010cf1) (w 0x26ac0c480c5026a 0xb945128495181e 0x23e43b2832f13ae 0x12945f940018fc2))) (q (q (w 0x19e651289d701ee 0x433c8e0b0319 0x14ac2a5855312d6 0x1451a84ed09de) (w 0xfb4650849502ce 0x6dc4c78e49123a 0x392c4eb82e50862 0x2894255805f1c9a)) (q (w 0x297c1c3400181ae 0x5144d5896b1712 0x473689671606 0x24744c784031c92) (w 0x292403986310956 0x35c2188495023e 0x153c72588dd144a 0x2852000c1b70842)))) (q (q (q (w 0x28940008005896a 0x196c4ee40019cc6 0x30d400289d70cc2 0x646e8a250002) (w 0x214a0dbc1c71a35 0x2f62295c9d705ca 0x2faa33ccb7d1712 0x19e42a18b6d03aa)) (q (w 0x381402888ed042e 0x12941da818d0312 0x19e606b849516d6 0x1cc33c8ca31c91) (w 0x17c3168e4d0a56 0x199431485270956 0x289406b84310cc2 0x10842a78e4b11ba))) (q (q (w 0x12cc51280050002 0x31f406b4001944a 0x1a8c52d40058002 0x236c21c82e110a6) (w 0x111c36e844514c6 0x14ae06b80230002 0x13b438e848f0ee1 0x22bc403850d09ca)) (q (w 0x14ac039862d0c62 0x32c4018a6303ba 0x125400288090ffa 0x35c00084450046) (w 0x55c0ad86b4800b 0x14361078bba8047 0x14ae51681190319 0x35c0008a370009))))) (q (q (q (q (w 0x2cca002c62f0003 0x113e06b844f138e 0x138c1da815d0d69 0x217406f855116d6) (w 0xa5c2108a410956 0x113c3d588350f86 0x149c49380d70c66 0x113e00084950c5e)) (q (w 0x153e37388530e0d 0x10a437488530e11 0x153e2a784299412 0x12d450484ab00be) (w 0x19e6002844f01ae 0xed4271815d0d65 0x221c4138b6b0aa2 0x1eb441d870705ca))) (q (q (w 0x290425a85270b52 0x108425580d710ba 0x15460008495124e 0x187416b8557070d) (w 0x35c21886610cb6 0x1ea44ee87028aaf 0x198432d85df0aae 0x44c4a8818c8cc3)) (q (w 0x138c0ae86c10ecb 0x6223fec495124e 0x1ff426fc4df0946 0x12ac42e85510cc2) (w 0x19e40398421096a 0x113c00080d7092a 0x1d944584005800a 0x125449384e302ba)))) (q (q (q (w 0x1084255885d09be 0x406b8495000a 0xe1418289a0800b 0x18ac0024421870e) (w 0x22ec06b40058002 0x162598004889f 0x32c28989e70f6d 0x1a8c3ac82e50c66)) (q (w 0x112c72e84d90a1e 0x406b862f1306 0x137e000862b000a 0x144c2ab87b90f6d) (w 0x18cc4c180cb0bbe 0x292c26c80010c5e 0x137c5288e5d000a 0x18ac28744df800a))) (q (q (w 0x137e002800109be 0x1a8c4f382e50e09 0x18bc31988350f86 0x35c22287ab0872) (w 0x20142068001126a 0x137c2228837000a 0x1546000862b01ae 0x35c26f84470a9d)) (q (w 0x137a2a7c2e10aa2 0x18bc2a780d71392 0xecc295454f8002 0x40c4138bf70846) (w 0x19a44178707131e 0x1406b8431092a 0xece293855109be 0x177c4f385570f81))))))) (q (q (q (q (q (q (w 0x1406585510766 0x1c1c2ef85568767 0x15441d982e50e06 0x10e42a780730d46) (w 0x18cc31780d709be 0x155c03943b38002 0x1eb466e86a30852 0x111c21c83b30f52)) (q (w 0x18bc2a880d709be 0x23d418143b38002 0x234c1c387950a9f 0x1cc2fe825304ba) (w 0x1ba441d86a30852 0x10e421883b31062 0x154406b84df088e 0xece00086330c5e))) (q (q (w 0x1c2c17281031a21 0x1ec441e87c90d46 0x18cc06583b3107e 0x10e400280010c5e) (w 0x431580d709be 0x68c1408a4c8767 0x1edc16f832717de 0x144c26c87590a1e)) (q (w 0x35c1d980050196 0xa0422785388503 0x14e2140c3b30002 0x35c1d980011176) (w 0x21546c28a508853 0x139427884f71382 0x14525800101ae 0x33f41118ad4889f)))) (q (q (q (w 0xe1c1c28a4f1676 0x9742a588d305d2 0x196c2da85af04a6 0x293424a84310cca) (w 0x35c1d984bb00be 0x43178527000a 0xecc25d8b2d14a2 0x12ec5968d49000a)) (q (w 0xecc28787b7089e 0x1cc00280cb0a26 0x431984290502 0xeca000c0010c56) (w 0x2732000c001098a 0x27c0c7400582b6 0x35e2aa810080e7 0x40637b819f0e2d))) (q (q (w 0x357a140c6050f51 0x433543b38cda 0x113e4d4879a8853 0x1c521d9c6050765) (w 0x12563d887a90d92 0x1366339866d1071 0x20cc3fd8de9102d 0x143e700881689bf)) (q (w 0x1c643e9869d0f95 0x20b2289c7b30f9e 0x203a2a8c8c90b32 0x80c6d045579bbe) (w 0x137c26885568b5f 0x78c34645578002 0xabc10c852f0d62 0x190423f846309ae))))) (q (q (q (q (w 0x143c26f41e386ee 0x1f4c51587da8433 0xabe3ea87190f9e 0x1d1c3868a2b0e91) (w 0xa5455044638e82 0x351440c880f0e4a 0x72c0e481fb0402 0x8fc11e88731a0a)) (q (w 0x6a406381e28403 0x19c467f8557183a 0x78e2318d0312be 0x1edc3e08a7b0e2d) (w 0xaba14ac7370f76 0x34746f441e383c6 0x19b4030880e88ff 0xd8c4aa89d90406))) (q (q (w 0x19bc41b40619a06 0x65436645578cda 0x19bc3fa465b8336 0x2c3437f46619cca) (w 0x118c0c88e0f0e06 0x19a60008ab28ccb 0x19e61938af90b79 0x222a335cda90cd5)) (q (w 0xd245b9468d86c6 0x1b3655f89ba8d63 0x1a323acc5830b6a 0x1fe437d868d85da) (w 0x1f2c25984b50ce2 0x27a441f47658ff6 0x94c28984d70f62 0x12cc25885910662)))) (q (q (q (w 0x18c431484e50a32 0x44408986be8f2b 0x4d409e81891212 0x285c3fecde90f73) (w 0x36e45e6485389ae 0x2fc048887904b6 0x101c26b825310a6 0x1544272850b055e)) (q (w 0x122c1988001125a 0x214e25884b30a32 0xcc449c895f15d5 0x20e43ed883f0e16) (w 0x12cc1b1885310ab 0x1c7a429c4b1096a 0xcc44968583134e 0x139442988171022))) (q (q (w 0x1a32429c4b10966 0x1f4c4188703125a 0x12cc25a88531066 0x18a43b286310c52) (w 0xd8c0f1468d8f2a 0xd8c42a84e50662 0x124c25984b50962 0x1e5434686290b96)) (q (w 0x1bec0cf871a83c7 0x1f2c25a84b10662 0x19e649686788d1b 0x20fc6d686750c3d) (w 0x67c39246798cf2 0x144c50486788ecb 0x12c453e83310a96 0x139428c84b3096a)))))) (q (q (q (q (q (w 0x3412289c6310c52 0x1c9c43c807904b6 0x4d409e87b90316 0x1c7a33ccde90002) (w 0x19e633c86ff033e 0x139433c85030731 0x19e625884b50916 0x1d92157c331055d)) (q (w 0xabc33c87030662 0x18a428984b50962 0xabe0f1868d0c62 0x144e3a081950e3d) (w 0x64439c447f88fe 0x1c9233cc7190df2 0x19e423f8747032a 0x139425a84b10662))) (q (q (w 0x664376447f8d1a 0x78c157847e8d1b 0x1fe41d9879e83c7 0xabe0008d2f0ff6) (w 0x1c521d9c0011595 0x1cac37688a7153a 0x1e8c6d48a9c88ff 0x11fc34e88150dfe)) (q (w 0x205434e872a88ff 0x37a223fc47f0cda 0x11fc3b2c8170a1e 0x1e563028a9c88ff) (w 0x20c438187a90cda 0x21e4157847f1066 0x1644198854b04f2 0x12cc25a84b114fa)))) (q (q (q (w 0x18c431484e50a32 0x1fea157c1e30002 0xd8c335447f8cc2 0x30a2330c0010aae) (w 0x4f443c87270406 0x19841eb8de90ffa 0x1ea2335c7650002 0x20cc41885571612)) (q (w 0x11fc2a8866b0ecb 0xe0a335c00106c6 0xcc433547b999ca 0xabc27284b30962) (w 0x182157c6310c52 0x37d411e8dd10402 0x15a44aa892f1a5e 0xcc4129828504f2))) (q (q (w 0x12d42588a7d0b22 0x18a42e585190966 0xabc0f183630c62 0x37a433040618b52) (w 0x8062a884631a06 0x80440b8b0b0e9d 0xd8c23f85510eca 0x12cc25883310002)) (q (w 0x18c4314806109ca 0xa241fa4061855e 0x12d425885910662 0x199439244638a32) (w 0x11fc70685570402 0x12cc25a84b10662 0xabc030846309ca 0x186318862903c6))))) (q (q (q (q (w 0x17f20f1c2811061 0x27a43cc42018d9a 0x1f1c423859104a6 0xcc425a81010966) (w 0xcc44ef86310962 0x18c431484e50962 0xa0631880610f66 0x1bdc33687950f31)) (q (w 0x1f2425984b50f8e 0x18a43188a7d0a96 0x167c3ac42af908e 0x2bb427d44638cde) (w 0x10845c482770506 0x1efc23184370dae 0x1bdc3cc82e5110e 0x12d425883310f8e))) (q (q (w 0x1f0c1eb84e50966 0x18a43dd82af0f92 0x1edc14086310f82 0x2fda030c63100c2) (w 0x46af428185ca 0x118e6ae85c4855f 0x1f4a23fc28505d1 0x1fba330c7cb0b3e)) (q (w 0x2ab2332c80f0b3e 0x168c3e8466b87fe 0x18043e846cd8f96 0x15443f947598fb2) (w 0x2f9c41647659192 0x19c43ea47958002 0x101c0be47fd8cde 0x136441f417d87fe)))) (q (q (q (w 0x1a360ca868c90a7 0x162242ac27105d1 0xad41c1485d85ee 0x134600084d090e7) (w 0x221e3e586750ff1 0x222e40a86750f9d 0x22be49c8d310fa9 0x2f245dc0011b1d)) (q (w 0x9ec0e248c9810a 0x236e1928d62838b 0x23763fc86730fe9 0x23e641886731059) (w 0x24be40a86731021 0x24e63a686730e91 0x255641486731049 0x23124b3cd1d1839))) (q (q (w 0xb84583496b8962 0x1e5609e87949307 0x1f6a4c7c28305d1 0x24b6496883f0cea) (w 0x68437880050d95 0x27342aa49ab833e 0x26ac37686bf1c2e 0x67c38645558306)) (q (w 0x22c06b49ab8dde 0x1ef42aa8113031a 0x19e434689aa8aab 0x1a3e34787fa8cf3) (w 0x2e6a4d5cce10e91 0x155c42949c586be 0x205c33887ce90a7 0x20b457e874893af)))))))) (q (q (q (q (q (q (q (w 0x6fc6ea49dd8002 0xc61da803093bf 0x2c624f3c1d71755 0x28560a8814d0362) (w 0x158250bca091bc9 0x75c2a4456183aa 0x5343af4a25876a 0x30343ed4a2b82a2)) (q (w 0x83c0d847fd8ffa 0x24ee000893a946b 0x1b3a524c26912d9 0x196e32d870d0342) (w 0x20ea525ca0d0ff1 0x1eba526c6050c16 0x293e52687ad0bfe 0x29463fc859f1061))) (q (q (w 0x296e3fd859f1065 0x1272269c00109a5 0x424f449d8002 0x126e000849a893f) (w 0x106226ac00109a9 0x420d44198002 0x105e00084168837 0x324a20ec0010839)) (q (w 0x456e4a638002 0x29ae0008a6a94f7 0xd6a07dc00101f5 0x4588435b8002) (w 0x2a860008d22953b 0x34a243cc00110f1 0x46be4aad8002 0x2afe0008d9e9567)))) (q (q (q (w 0x2b822f9c0010be5 0x411b4acb8002 0x25d60008974846f 0x19124d1c0011345) (w 0x471b46458002 0x35842c685fa8003 0x16742144ad5911e 0x2b8609c84d295bb)) (q (w 0x2652575c3d309a5 0x146c22284b3162e 0x1eb2576c4c1088a 0x2b4440980010206) (w 0x13142c587070c56 0x195c2598807132a 0xcec31a400195da 0x170461986250706))) (q (q (w 0x271c202828504fe 0x146c4ca84c10b22 0x441e86710fae 0x25143588c328003) (w 0x2a440004af988fe 0x92c01381da8003 0x2c2632b849a95fb 0x267e690899f0e69)) (q (w 0x2c2e40586710f99 0x1be43cd81030935 0x39045a64b0d8cae 0x1c2a588c4b3088a) (w 0xeca58bc6f90ce2 0x40c24e43b389da 0x12725adc657163b 0xf5c1d94b5d8736))))) (q (q (q (q (w 0x1ea4647879e9717 0x2e6e38a87a30f62 0x1a741e98aab0f95 0x244664bab8766) (w 0x1eca466cb3f1556 0x1f6c3e987191756 0x19c410c87c8967f 0x18c457d88cd167e)) (q (w 0x2a9c27280010662 0x158c53e421993ae 0x33fa10ccaa70432 0x12cc10c4563827a) (w 0x172210ccaa70a32 0x2cfe0df81ed14e2 0x8665538d8d0431 0x2c702899f1611))) (q (q (w 0x176c22c8bb91602 0x32c1c188b7056e 0xe1c14482790662 0x2d3429286210c4a) (w 0x18c457d8a7d148a 0x12cc00086290432 0x2a9c28c84c50982 0x2f360818b089757)) (q (w 0x2eae000862f1755 0x2d6a5e9c6590831 0xbcc47d4b5b873e 0x320c1264be185f2) (w 0x117c24f4be78496 0x3624337877a97df 0x300617c82f317e7 0x2cda4eec9dd1021)))) (q (q (q (w 0x12cc5264c0d87be 0x2f3c3944a4d9a56 0x198c32b82ca9853 0x30d61cd8b228597) (w 0x63408981110d65 0x286c0224c5f94a6 0x112c6cc4a1b8ab2 0x320e52687ac98fb)) (q (w 0x2cea427c1a3109d 0x11c45434c898a4e 0x2f762c68bdc9927 0x8b6568822d0789) (w 0x1aca0f2c1e507e5 0x10a21f9c08b010a 0x320c2144ca18b36 0x42c08386b29947))) (q (q (w 0x5c45028c3299bb 0x30ca0b8c34d0692 0xbc46194a058506 0x211c0614ce585ee) (w 0x348e65087929a3f 0xfca694cb5d084d 0x34c60c68189028a 0x2bdc5e88a05070d)) (q (w 0x2c41be8176940b 0xda433784288163 0x179c0ba80c29a8b 0x351441a4d4988aa) (w 0x30cc41e81f31a92 0x2c41c288d306a2 0x1fdc06485a70f5a 0x24404983f30f26)))))) (q (q (q (q (q (w 0x281457b8c83030a 0x352633984289a8b 0x34e441a87930b36 0xd8c0b8883b14c2) (w 0x1acc3e28021159a 0x35140c58a2d176a 0x354c57b8d31140a 0x602010cc830e96)) (q (w 0x348a0b8c51b0172 0xa246ab4a0584ee 0x5d469c8d2295ef 0xf3c5028c830186) (w 0x3d46418dfd0a36 0x2bdc41a86730042 0x2b7c4ca883b123a 0x1fdc2cc842882eb))) (q (q (w 0x320c0ba8447140b 0x2bdc41a867301ea 0x8456f89951076 0x3d61b18d228043) (w 0xcfc0bac2af0f89 0x2ed40ba4d239906 0x26b46d8858518ae 0x13646418d23070a)) (q (w 0xc2441d85050b52 0x1b9c0cb874b0a36 0x1fda0bac7070042 0x166c2cc80fb177a) (w 0xcc41e081750cce 0x1b9c0cb874b0a36 0x32c20bac7070042 0x46468b86930692)))) (q (q (q (w 0x348e516818d091e 0x28c21c81dd18be 0x166407d87f711d6 0x65c3a586670b36) (w 0x211c38380210dce 0x348c0ee4d3182ea 0x23ac42380a30872 0x1ac442a8c329a47)) (q (w 0x348c22b4d4591d6 0x22a43594d23878e 0x12ac04b809d0806 0x35146918c5f123a) (w 0x8437381970e96 0x5d442385a90e0e 0x52c6f586b29153 0x100c5818145028e))) (q (q (w 0x1d2c62f891d0956 0x5d44238707032e 0x20ea62fc0210dce 0x34c46418d239a92) (w 0x1f14682882e9a63 0x100c6868b030292 0x1d2c4ca84bb146e 0x5d44238707032e)) (q (w 0x1b9c454879304ba 0x1dc43e248a98042 0x1324698848f06c6 0x211c1e38c5f1152) (w 0x1b9c0cb874b02ea 0x29ea0bac7070042 0x3ea454c3630b4e 0x1eb40f488a910ae))))) (q (q (q (q (w 0x1acc142866d070e 0x5141b18c33107a 0x2f7c3e2834906a2 0x2bd43b88d170fee) (w 0x201c511848f088a 0x25145998b2d0a36 0x5d441a8af91076 0x8437381970e96)) (q (w 0xa142c847718e0e 0x22a62d3842890af 0x19b457acc830fee 0x2b943594c5f86d2) (w 0x9e43c98c5f0756 0x215c619858511a6 0xcc441e83c10f5a 0x20ec3b885190a0a))) (q (q (w 0x5d441a8af9128a 0x8437381970e96 0x151c41340218e0e 0x26bc20d81c70a66) (w 0x1b9c12e8d0d047e 0x1f120bac7f70b32 0x10a411fc363002e 0x1fdc2cc83ab9906)) (q (w 0x20ec166883c8a67 0x1a9a3b8c6730cde 0x22144138dcd185a 0x320c41d87ad05ca) (w 0x27b2353c5a90e0e 0x1a9c4ca83f9080e 0x2f14516818d159e 0x1dc42998093088e)))) (q (q (q (w 0x6743738e290e96 0x1a9e38380210e52 0x284a442c6530b91 0x234c42b8c33045e) (w 0xa2422a85e714c2 0x67437386a7106a 0x8638380210e52 0xfc04c8cdd0265)) (q (w 0xb0457a84910856 0x1e4c0c9874b0706 0x9e43738ce51866 0x1714144827f050a) (w 0x1ca441e866d047e 0x2914462883b080a 0x146c26286a30662 0x2eb2353c0211816))) (q (q (w 0x2bd43c949af812e 0x2be625e89c093db 0x348a353c0210d4e 0x320c353883505f6) (w 0x281262fc02106ae 0x20ec33983571906 0x1a9c41a802105f6 0x1fda502c0211392)) (q (w 0x166c2cc80fb148e 0x130c28d8a4518be 0x841ab86a7106a 0x146a502ca3d140a) (w 0x17f42c18431168a 0x94c41e882f168b 0x33941c1831f070e 0x20d43398021140a))))))) (q (q (q (q (q (w 0x30e44f64c5f8d4e 0x19cc62f88c30696 0xe1c35388351076 0x41c5028ce50706) (w 0x842628021047e 0x4cc00f80b493db 0x4ca00fcc330582 0x7c0e081ef12a6)) (q (w 0x6340c484c3097a 0x33941c3838313da 0x2bd200fc021140a 0x5cc05ac51b0872) (w 0x20ec1b687290ce6 0x1a8c3c981330326 0x9c40f786e7098a 0x1a9c41a80210506))) (q (q (w 0xe0c1c3801f0e96 0x19bc61780f482e7 0x1f14394883d0326 0x30cc70983490696) (w 0xe1c1c1822902e6 0x1a9c41a836f1906 0x1ca207ac01f0e96 0x9f41c886e70326)) (q (w 0x4bc3518ce506fa 0x347c1de41738042 0xd3439481930dce 0x4c40b98385045e) (w 0x3d4672801f0e96 0x4b401040f58042 0xdb465040f581ea 0x1b9c61787710f26)))) (q (q (q (w 0xdbc64187290326 0x7c3a586a7106a 0x2d200fc0f5070e 0x19bc35187930a06) (w 0x30cc41e836304e2 0x2a645e583510f8a 0xe1c1c18229003e 0x1a9c41a802101ea)) (q (w 0x8626188c4803f 0x8441e86710755 0x2d62cc801f0fae 0x1f5c0d08d330e51) (w 0x4aa07ac6e7003e 0x62c0c68cdd0096 0x2d43fb8093088e 0x65461440b581ea))) (q (q (w 0x7c3eb80b50e96 0xb843d640b581ea 0x1f5c262883b0257 0x37943c9412d803e) (w 0x4b42e2825304f6 0x1ca43518335080a 0x2d441a8455179e 0x8441e867101ea)) (q (w 0x2f9205ac01f0fae 0x2d41de40f5801e 0x1d2c201878a825b 0x1b9c0d087290336) (w 0x1f5c05a86a3025a 0x5ce05a851b003e 0x106c2a5839b02e9 0x2c9c3fb8d0d0276))))) (q (w 0x112c21c8675106a 0x10c426286a31076 0x1f141b180b50a36 0x1acc62487930292) (w 0x1ca40b98145028e 0x1b9c0cd874b0342 0x2d600f87d7025a 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1121529364296507506),(1,2312447264809442618846977190068263),(2,102815008694411),(3,14499438098204019736582),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,1531967),(13,2619689877639753023495),(14,118209916428351),(15,133053859905569),(16,16980353177),(17,8855279415932480438384),(20,106115422945461),(24,69823398930376540992635015),(28,6789163014883785252999),(30,954875282531164297),(34,127558852501670),(39,918845935957803149),(42,909366),(47,14228791441),(48,1094496220117393614),(57,932332544376094855),(61,24181431194046605044023303),(67,842269899086766219),(88,477900774514168514617399189647),(90,133051175551009),(101,14362820694),(107,702645114417717281),(111,76171477310785264599040050),(112,16616891573866337339903824486547464202),(118,8892294512816187121750),(121,837766299459616934),(122,96768768565387),(124,136355683942519),(125,11677450286),(128,6862891440529069260833),(139,117658348617879),(141,63228026216518),(149,1089937637928083513),(170,707150362641645626),(181,15436726383),(184,8117414166479464726673),(190,8597178146578054185105),(213,16980295766),(214,37783396502000237560561704),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,752164363649351735),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,1085494517279613073),(231,10847144907794660253702),(232,10847144912192706764806),(236,95668787273862),(237,126455112851590),(238,14228791503),(241,16643973226),(242,297137347494716231541116469282),(251,38688024583653881232490513),(256,7121006224534896607312),(260,10994736874783114616842),(264,117655193960495),(265,102266259734699),(266,95669055742090),(267,102266125508746),(268,9298280541960866373746),(272,98967926169768),(278,1121528813870252205),(281,14698545309),(283,309520676490623888115099762719),(287,16241279039),(305,153824246902122092289668271055942659096593),(307,123616834470152191827386402),(320,571996609764109536384212213782),(323,16711909521),(330,65894058065312060935995450),(332,11289920813158069854226),(333,2312442300355490579888528234397714),(335,106115355795602),(336,133053390684339),(337,133052988022930),(343,70376663924795),(344,2596448046424069770458730391314464),(345,5030631862443535623164970937024542),(357,35967941480513217115717658),(358,16980582545),(372,136902151110825),(375,118208171581587),(384,136352328261784),(386,136351858401432),(388,16711811229),(389,136905372704925),(390,8043708243427744768027),(391,32438948806682),(393,119859653066815),(404,9298122845598050287664),(408,14832697501),(411,644073574545883183),(427,12416393279),(429,563014831989858363),(433,516155),(434,1067455378080784550),(435,133055739748507),(441,136903426023569),(447,138551351017535),(456,112712559599764),(465,12027736546106405347334),(466,34760676084064395415216207),(467,995409880750973070),(469,133049497829486),(470,35667370430758769427669039),(472,968387729405624455),(473,562999986166915101),(476,9150670557827942711496),(478,14765203601),(482,1121528813870252208),(485,53198934853679317580349574),(488,128108541042822),(490,76171477306276163790143656),(492,7895909072372920229905),(493,921064870356481043704182112306),(494,12175328513094859710474),(497,986403780873633931),(499,130305953980587),(501,4612231018861204095058),(503,495454789460271181),(505,8928940284290255675506),(506,711654513233231905),(509,74962293182698311858643142),(517,33248374904215516744073233),(523,495439944778072134),(524,495439944778072078),(525,495439944778039310),(526,495439394686681102),(527,16108011631),(528,76171477090079192420417688),(532,70376663924798),(541,132505379938511),(542,116562259992721),(544,1135039611141693582),(545,33249260347934903160397866),(550,74959230563730791508213790),(551,1116998270905221177),(553,133054732320879),(555,74962256217145972794523792),(557,2028466291749516060052333485178886),(560,102814538260504),(561,72846488431801645016768544),(566,8855121781696299016225),(571,65894353330339971014918343),(572,932356186829086879),(573,968382784086392978),(575,136905372475561),(584,113810125037703),(586,9297861607130701094938),(588,531472590289100870),(589,64877025181718),(590,64877025083414),(591,531472590289027094),(595,20771641885501191638727450233615540258),(607,16711778457),(611,136902151110809),(614,2393609092689340831525873215946779),(615,138553096478876),(616,50583642456090),(617,50583642390554),(618,50033282596890),(619,562985691509030944),(620,138554572284025),(621,1382809557453466362643725646629494470992003106),(622,120410953343179),(623,9298140911126400696346),(636,121510733349021),(637,1044962122310992040),(643,9335151509361906786461),(644,4722929499351238410332),(646,8486344543253510054022),(647,9298140883638609731611),(648,118208171483271),(649,8043492070646436339745),(650,14698545352),(651,8523391177432659263695),(654,8375384821547146109007),(656,194620672491619),(657,136355079839911),(658,1884387),(659,1982691),(660,15906513073),(661,963857741633405062),(665,1089984368112189553),(668,16711909583),(669,517972787932479526),(679,9150422831807535112344),(680,131955220668495),(682,64986662602727998372716577),(683,136355549028477),(688,1121523314097250473),(689,409860555399315485),(693,9150666051479267508390),(696,139104932995265),(703,1139535513248047272),(706,7121258451406152687760),(707,8855306451275415355536),(708,106115221545129),(712,132505983910064),(727,32341680539510592244146190),(731,981886983818403975),(734,562985691509096496),(745,4353954082180255375410),(746,614084150665624593343284109374),(752,38689869460740280534294590),(755,16175038609),(756,8892375600151817486536),(761,64877025058838),(764,136355885498548),(765,138554908754100),(766,563012083009585200),(779,132504104689837),(797,1040445325188653191),(802,8043708263219222544410),(803,9335174030106943537182),(813,711654512695713825),(816,113262583472192),(818,119860592762970),(820,414381199000559647),(821,132505983885488),(828,864778000343957537),(829,8486466158039661658246),(830,14315123789751604543522),(831,9298028306845622304814),(832,517963990765592607),(833,15089887040847405711394),(835,3350817),(836,981871590654828571),(837,14647165183078376472610),(838,702645109115854879),(839,9298086840439994327101),(840,3187015),(841,96768768532615),(842,3186983),(844,2711851),(845,3186995),(846,3948017612972643278877),(848,711649014735487006),(849,1671321),(850,3947959048583220944913),(852,15052993570294320398402),(853,1035908187906162799),(854,9150454358653925695640),(855,1121502422637977753),(856,136902151151773),(857,1089951383434608754),(858,1080944184179867760),(859,85769356435484),(861,4722897966455654572094),(862,277331515939561726010775109666),(863,702641815480746012),(864,1116972981198831736),(866,80273610948714),(867,544971292731129894),(868,4612167936026263920666),(870,1035941176878686272),(872,414381198463688735),(873,58337570707446325763620894),(888,684627416971264024),(904,391843957598208031),(920,47833453879327),(921,75264524642109967228846280),(936,14430118033),(937,1121528813870096557),(939,1080950780377014302),(940,1117019164310954048),(941,4612231017210392829981),(942,132505044336838),(943,927821796849270862),(945,963869287847886934),(946,16107815023),(947,981864992377716826),(948,4612203982418153283610),(950,3948067152569081397327),(951,594245071879327059109264850984),(954,76473708761179823231574216),(956,76171477306276165937881288),(957,1135006073687965820),(961,562999986703556637),(962,8855364976075640152118),(966,932341341542989959),(967,1040455770549117063),(970,72539681661931460221165597),(988,7121271943510384009308),(990,118210050646163),(1022,138554572800129),(1023,616566985867975653069922467900),(1024,15436791927),(1056,1080969473349263407),(1057,131956832059503),(1058,1035906536960811024),(1059,1810641),(1060,113813011112078),(1061,131956831797359),(1062,33247747651866065744683025),(1063,4722659247634904195089),(1064,16175038669),(1065,138555110064257),(1066,136902151102633),(1067,1085489020191383721),(1068,62871669594184056575180936),(1069,9150666051479267770566),(1070,106114617516185),(1071,116562125701262),(1072,91819892392071),(1073,4169256928722756689952),(1074,810742502202261534),(1075,12482781247),(1076,1080983764786307162),(1077,139104396050625),(1078,16644751479),(1079,15436030071),(1080,16644882551),(1081,106115490029747),(1082,7637848342013284106256),(1083,2312442299146564760276648040136722),(1084,12483674158),(1085,4353954082181329248338),(1086,9150679559528296947890),(1087,4353823445353052389407),(1088,563016481123033141),(1089,132506722082992),(1090,76473450466225446849061040),(1091,1117005970171502670),(1092,623997044361407791257462669479),(1093,1117012567241269338),(1094,995401079087382592),(1095,1121528814205984944),(1096,1040449725315334286),(1097,851266649557827642),(1098,96768768458791),(1099,118208171548814),(1100,118208171557017),(1101,113811198828698),(1102,963850593868234838),(1103,117110606110860),(1104,9298194954321929101383),(1105,6973711525362110013470),(1106,8523233528353272463529),(1107,136349911801884),(1108,576525628791570479),(1109,2914864813214439653393),(1110,132506990534832),(1111,136355549544577),(1112,1134987379708313724),(1113,864771402066083904),(1114,837749804301860922),(1115,9298028310144627409052),(1116,1135039612819316912),(1117,9150449822064519413822),(1118,1040449725382910154),(1119,16980582607),(1120,4243165518152532975645),(1121,16980238489),(1122,16980353224),(1123,842269348727054478),(1124,7674561686727914774664),(1125,1121524407836917814),(1126,69521389070624137638699208),(1127,16711917725),(1128,116562259992776),(1129,12953493680),(1130,44131105699797613446176793),(1131,5829873719072537124887),(1132,515043509754858294182025461899),(1133,4722659249284775673885),(1134,1117024662808698958),(1135,16443343048),(1136,8855301946026721869968),(1137,136353267245134),(1138,117660630048832),(1139,117658348347422),(1140,80273610948662),(1141,106114617548957),(1142,139101174358189),(1143,1117010368217661497),(1144,64684652643872754857623598),(1145,121510733381832),(1146,102266997956777),(1147,113812004135051),(1148,136355549028458),(1149,810744701695393960),(1150,932341891634380959),(1151,37783101309046415134425105),(1152,86869405491230),(1153,1253495),(1154,136350046019614),(1155,1080977170870689822),(1156,96217939001483),(1157,851283146326794409),(1158,64683988425928083304095761),(1159,102815008759955),(1160,7084265876919165763648),(1161,842260551895662682),(1162,788217356300238987),(1163,12886327359),(1164,1085495613905100830),(1165,6936818040514165268627),(1166,1761484),(1167,932341340804694166),(1168,1117025761380720704),(1169,136352327721024),(1170,1085473625686343855),(1171,120410952949907),(1172,4058639521273291726862),(1173,1134993976173994014),(1174,138555109671041),(1175,1117024663614005338),(1176,139104932995293),(1177,1117010363989803073),(1178,1135022013384884302),(1179,9298028305192797995054),(1180,1117024659587473438),(1181,8486430085806295597103),(1182,842259997576028190),(1183,1085494517078286505),(1184,968361341193633816),(1185,113813212225695),(1186,132504104575133),(1187,139104395731117),(1188,1135039057694302232),(1189,66498742345067553988214924),(1190,954877484105007302),(1191,13893214406),(1192,118211594018951),(1194,1117024664419311718),(1195,131951999442974),(1196,1035941174596984862),(1197,8929260079443331440723),(1198,113260301770782),(1199,1134992872366907451),(1200,8929206021953145167936),(1201,864793938631483456),(1202,1134992875118403645),(1203,5829873738865894187058),(1204,833229156942012438),(1205,16980353239),(1206,4722659247634971361311),(1207,1089957978155278366),(1208,932341891634380939),(1209,932347939015483531),(1210,343045836833112708383660386761758109843512),(1211,16107036775),(1212,16174882992),(1213,16107552879),(1214,927828394320977935),(1215,36574359866791184122036249),(1216,1040445877024710791),(1217,596758433233301061579059945504),(1218,16711803037),(1219,12953452605),(1220,7490215860775293337742),(1221,1135039612819210412),(1222,9298244482376448442537),(1223,136902151053457),(1224,7084337941660231131200),(1225,7084382987553988771984),(1226,2040012),(1227,4612231017210325770269),(1228,1035947767102824487),(1229,950324400346783842),(1230,4722929496602325114972),(1231,117658348617751),(1232,9298010295746184970396),(1233,4058765631409378418702),(1234,4612194985665601798224),(1235,4722929492202868924445),(1236,1116998270905163831),(1237,594258976039025263973394268189),(1238,1116998823077904536),(1239,8892118868581959327883),(1240,2170465435547780508135207559380998),(1241,8596759265629327753272),(1242,9298275992726473170974),(1243,1116998267818156087),(1244,563016481593065532),(1245,563012083009683516),(1246,936862532081139847),(1247,9335174027362191507637),(1248,16174973137),(1249,4612231018861203963954),(1250,4722875425365692899360),(1251,14832853192),(1252,14027448473),(1253,102266461053066),(1254,87421510361227),(1255,433330398336668531378723717152),(1256,6161743979463638966294),(1257,990895283994075281),(1258,9187564043226314358990),(1259,1135026965750751322),(1260,1116994973847191595),(1261,35667111987164711735386134),(1262,72543592668931355964989469),(1263,1135039612752101545),(1264,14832853207),(1265,1067423488820346940),(1266,113810125013127),(1267,1040428282691068039),(1268,544971292731113504),(1269,38688024583653332080656413),(1271,15436013655),(1272,7084261359569871495198),(1273,5276264235128024588330),(1274,463901001410535438),(1275,4353683833214512390169),(1276,36574359754197344811474969),(1277,842269349196734606),(1278,117660294545494),(1279,5571448169104933314598),(1280,103915594293390),(1281,96218677321870),(1283,1121528813870399654),(1284,136349642924089),(1285,132505110683753),(1286,9298248997517256466510),(1287,864790096045736000),(1288,1049409090042642488),(1289,7674638260566769148044),(1290,6899875013319594303622),(1291,74959009202801906993725487),(1292,1035860353109843982),(1293,9298280541963484094633),(1294,1085494518957547718),(1295,990912328840593562),(1296,932336942758183047),(1297,136353804820632),(1298,1040455773166362759),(1299,8486470663288824971398),(1300,87421577486478),(1301,7600900817820719300686),(1302,10671513742),(1303,1040449725315760270),(1304,47756370313932436784406558),(1305,9298280541963484414126),(1306,842269349062525062),(1307,16711819471),(1308,7084252354570109820987),(1309,8892118868581690892434),(1310,12953518253),(1311,113259899117592),(1312,1802441),(1313,118211594215559),(1314,14832722120),(1315,936862535503962271),(1316,38689795484593556201660433),(1317,9298276038911934242894),(1318,16241319991),(1319,16644980855),(1320,136353267253359),(1321,87421711663243),(1322,864786796167815192),(1323,136355549880488),(1324,47834259185695),(1325,138552290541679),(1326,4722929492202801815581),(1327,16108036281),(1328,132504104698001),(1329,563016481593212990),(1330,13826056343),(1331,4612095881731566354463),(1332,14765629585),(1333,576527280475324478),(1334,270248416054075421),(1335,4464404833902378024992),(1336,138554371711148),(1337,1085497268139204777),(1338,563012083009732682),(1339,98968060395688),(1340,596749967542816779550492721177),(1341,576521231281930295),(1342,1135039612819579088),(1343,34760676079558595959185450),(1344,8523206506205483950226),(1345,9335169527058481447069),(1346,8486484144393913065499),(1347,1040449725517127830),(1348,114363102093451),(1349,98967590625448),(1350,936862535235395729),(1351,120407194837134),(1352,16712081617),(1353,106115221495953),(1354,36574359866792833389576223),(1355,463918595677085718),(1356,106115422945437),(1357,6936818043812565958802),(1358,414381199000559645),(1359,1121523315976298665),(1360,7600554004360494235662),(1361,114363102478471),(1362,6825871834553210798184),(1363,16712081628),(1364,128106058088617),(1365,8486466158589753508040),(1366,2596440601252749426262078562451478),(1367,531472589483401241),(1368,562985691509047338),(1369,316950432936937920507253448730),(1370,16980582621),(1371,4353697344013394558998),(1372,8560329705974331457736),(1373,1040455772629491847),(1374,517946946456313882),(1375,576525630670594095),(1376,7932870154652696526982),(1377,1080992019110232231),(1378,508950193568473105),(1379,4058644027621698166801),(1380,4243233079294843084879),(1381,576525630670757950),(1382,1121502422503882887),(1383,1745104),(1384,1121528814205984976),(1385,4464621008333423632416),(1386,616567288468577138173910843565),(1387,4722659247085215547417),(1388,4464643520833666670617),(1389,4353683833214512390166),(1390,576525630670954558),(1391,13758603409),(1392,414381198463459357),(1393,16980582608),(1394,113812742332555),(1395,981899081869263046),(1396,1085497817895248080),(1397,111606604980250),(1398,16712081615),(1399,117661570228383),(1400,113810125045905),(1401,810742502202212376),(1403,16174817425),(1404,16174948505),(1405,9298280541963484373200),(1406,8486295003659488264335),(1407,16175038671),(1408,14631461015),(1409,66498742214450520209424524),(1410,102815008792726),(1411,596758433233301061579059953696),(1412,70924339134486),(1413,1135024766727495766),(1414,7084234342372167270464),(1415,8523413690482456576143),(1416,1121528813803233487),(1417,38690238431651101231513651),(1418,544983389170819097),(1419,1135012669415235608),(1420,792729753094414482),(1421,68727597850680),(1422,531472589483597849),(1423,132506990485703),(1424,563013732679901244),(1425,481935193277063238),(1426,10671472663),(1427,131955220668463),(1428,1121531013564825808),(1429,127008761258150),(1430,16175038676),(1431,1135039611208827081),(1432,4612231016109069262889),(1433,16175038679),(1434,1135039612752363721),(1435,16711868620),(1436,1121523315976560841),(1437,1044962122311319758),(1438,113813010899089),(1439,76171219011321789555351721),(1440,517970588104056911),(1441,138554640228553),(1442,4722929494952654635056),(1443,869297544769167533),(1444,1044962122311327951),(1445,569518312424582741825109966982),(1446,1035945575999725770),(1447,35667554925223303713710150),(1448,6936754980772325261457),(1449,4353949547791886106646),(1450,95668787273871),(1451,1135039612819472587),(1452,9187564043225576104141),(1453,4759723889612741337113),(1454,109409326522390),(1455,8855274911783164182555),(1456,132505111371949),(1457,562982392370028573),(1458,9187564043226314367183),(1459,133055538421906),(1460,1040449725315375251),(1461,1117024664487215302),(1462,11879637135),(1463,132506722099376),(1464,63228026216470),(1465,136902151209141),(1466,9150566962940408881304),(1467,14631428297),(1468,14765686991),(1469,16712081627),(1470,1117024664621293736),(1471,8043712770123626700938),(1472,9298280542513239957673),(1473,1121523863249158325),(1474,8117414170877511278732),(1475,74962293182682366792278184),(1476,136355549880497),(1477,4612167953620597694493),(1478,96768767647783),(1479,1134975281925840971),(1480,13825335350),(1481,716158662817660982),(1482,1116971876787626000),(1483,1134992872366907446),(1484,7600923328665922953231),(1485,9298140911128547868703),(1486,15637995687),(1487,139099765039242),(1488,7449731126),(1489,1044962122311000233),(1490,8966158069548157419667),(1491,391843957598109727),(1492,98967590600758),(1493,136905371951218),(1494,1085463729074946190),(1495,1139516820946280621),(1496,932356186829086859),(1497,132505044336782),(1498,102815008792718),(1499,16107036726),(1500,119861130453138),(1501,1035924132972314758),(1502,936862535235526815),(1503,837765749099577482),(1504,981898531508961418),(1505,842260551895662646),(1506,14765645969),(1507,106114684625049),(1508,106115490029721),(1509,106115020071065),(1510,581012186189979673),(1511,10537345169),(1512,106115221594269),(1513,581008337698111502),(1514,869298643206905910),(1515,62871780211568413543907354),(1516,1040428282691272873),(1517,869298644482064438),(1518,1139543210836074669),(1519,66498447057536491931697290),(1520,9187347845152077373612),(1521,96768768655499),(1523,1049465168827113642),(1524,9335151511561802580140),(1525,869291496851210408),(1526,869296444452053046),(1527,4353949565386219896854),(1528,7121294485151041167390),(1529,9298239976027773534337),(1530,133056410730662),(1531,571996609764109536384279568406),(1532,968388282986913931),(1533,4058765635257266298927),(1534,1139544860908814513),(1535,98416425255046),(1536,76171514195240371220742273),(1537,837765749099683982),(1538,4612194960923368357905),(1539,6161743979463571816470),(1540,788210208669253766),(1541,1646745),(1542,1121516718168596683),(1543,8043748777478558138458),(1544,1040455772025503878),(1545,13960306888),(1546,6936818043812565958807),(1547,4243246592293017018410),(1548,98967590600810),(1549,1040455773166624934),(1550,32989308665882),(1551,120407194738827),(1552,8523413693780991524998),(1553,8855274904080005603375),(1554,1121528813870244016),(1555,8855419025868774957083),(1557,127008760782983),(1558,117657945956491),(1560,13892821145),(1561,1089970077414260850),(1562,896275155826376783),(1563,869293696008708231),(1565,8892199937224012447774),(1566,837768498281513018),(1567,132506722140336),(1568,837768498281513023),(1569,247607957310063223079140941863),(1570,1085482419764977679),(1571,96217938968711),(1572,96217938993287),(1573,119859250413631),(1574,120407194804371),(1575,133603548201018),(1576,851283145722814630),(1577,9187347845151808798750),(1578,7084391984856363483200),(1579,815247750492995727),(1580,8523413693231168536710),(1581,12886425663),(1582,74962256293718159898493070),(1584,127008760971335),(1585,981898531710288010),(1586,96217939026059),(1587,106114684657835),(1588,12483674175),(1589,117659421818943),(1590,119858445107263),(1591,1135044011469701289),(1592,136902151209113),(1593,1121502422503882858),(1594,4612194984015260254237),(1595,117660629778495),(1596,1085473625149415478),(1597,869293696008462390),(1598,1139547611097522381),(1599,14765711567),(1600,7121240444704224657556),(1601,16241320050),(1602,126458199400534),(1603,981902372550991895),(1604,1089998668676382926),(1605,716156463526002742),(1606,87421443252359),(1607,4612167953620597465117),(1608,4722911482202070376473),(1609,8523382168583599734931),(1610,563013731270271036),(1611,517963990765748250),(1612,4058576456583313965070),(1613,131957301805227),(1614,14832722075),(1615,563013731270271005),(1617,1089941486219149374),(1618,6863022060318875836588),(1619,96217938968721),(1620,87421510344839),(1621,4612231017210325729309),(1622,133056342933615),(1623,54408119017795615619891334),(1624,869293696008708238),(1625,1116991675178483832),(1626,120408268595339),(1627,1121523863517593781),(1628,9298249001915302977622),(1629,1085481322938753183),(1630,72844901917268156863602854),(1631,4058770143805837008938),(1632,1294399),(1633,1085473625417834557),(1634,8892267494516890919078),(1635,7121294495597609738408),(1636,14832820381),(1637,4612203982418153299997),(1638,4612194984014454849553),(1639,124806650757288),(1640,98967590600871),(1641,8929151952371149840465),(1642,9298249016208954138736),(1643,76171182054774997660172400),(1644,9150566931049000927325),(1645,8929206002164486258781),(1647,1121502422705234089),(1648,4612194984015327404061),(1649,7121285483450149871763),(1651,133601266450462),(1652,102814941413406),(1653,8855148803289835233310),(1654,114363102224523),(1655,8043492048106246357014),(1656,74959230550247482564509726),(1657,8080516174183870578843),(1658,7896048723000072126550),(1659,9187577554575019221164),(1660,810742502202146832),(1661,851249057170874460),(1662,927840490828922958),(1663,32989308600346),(1664,15435948079),(1665,981870484633411611),(1666,481917598943272974),(1667,9187564043226314031272),(1668,8486484121854260568154),(1669,1425471),(1670,8929151952371149299727),(1671,963853886832238615),(1672,517946396499173398),(1673,102258205646891),(1674,1035926881885814886),(1675,66498447197157976588845200),(1676,837719562094108699),(1677,517946396499173414),(1678,711654509138894875),(1680,117657944973335),(1682,1117025762320244814),(1683,4722659249834464370713),(1684,7674777890844633128982),(1685,133055269232695),(1686,9298023762556145303600),(1687,13825335343),(1689,14832345241),(1690,121506303229980),(1691,8486213926217247629345),(1692,106115489980561),(1693,13825065023),(1694,106115489964177),(1695,463918595744325646),(1696,130306960687304),(1697,842269348257308817),(1699,932347937874485393),(1701,914281307998478367),(1702,96217939001489),(1703,16174940336),(1704,8560329705971848167591),(1705,87421711687819),(1706,6862977008377401524359),(1707,16174678161),(1708,64684431147823790384267350),(1709,117570471193471488694116358),(1712,1121530463808970936),(1714,562985691509096480),(1715,76171514199765414411894955),(1716,132506990280849),(1717,8892294512816187367510),(1718,963817603619627039),(1719,941338644119191692),(1720,1117005962520567865),(1722,72846488431829688402452620),(1723,6161892629037869097010),(1724,810742502202245148),(1725,4612230989720387510304),(1727,96768768688167),(1728,1117019162029252638),(1729,12953550905),(1731,32989308665898),(1732,1080962878159519856),(1733,517946946456313898),(1736,4243021385370123362333),(1737,4612203964823819771933),(1738,1121529913448792245),(1739,16711901391),(1741,75263528346772307533168726),(1742,16711393425),(1744,2914864813214439653390),(1745,132506721984685),(1746,133051511136286),(1747,15436013683),(1748,136354072551514),(1749,1080966172666880043),(1750,138555109113975),(1751,139101174407321),(1753,126451824091242),(1754,136351925067834),(1755,106115422855313),(1756,136355548946544),(1757,981883686357368922),(1758,139101174341777),(1759,869293696008462448),(1760,54408008319293133406470192),(1761,1117010365802012700),(1762,72846304009446391815987376),(1763,136355684073591),(1764,126456320352314),(1765,8117553796212875042955),(1766,1040449725651345550),(1767,9150666051479267893455),(1768,1135009369000632363),(1769,133601266712606),(1771,1135039612752240809),(1772,8744738590020196720838),(1773,8855504605810728960144),(1774,72541305124040277894774815),(1776,9150512881256066572303),(1777,576527280542244920),(1779,4612231018861271253048),(1780,481935743771074586),(1782,130304208887976),(1783,1117010364996706320),(1784,133048558280751),(1785,83570333179928),(1787,4612194984014454841361),(1788,86868868063262),(1789,3800421136337515962385),(1790,1117010369292337304),(1791,4612231017210325721117),(1793,8043618171438351753274),(1794,7600842272124739649670),(1795,9298276038362716045464),(1796,8043492068451037167649),(1799,8855148809893817745441),(1800,9150454359204419666040),(1801,8929093430319905046642),(1802,16175038617),(1804,4169428079254035374094),(1805,16980336848),(1806,138553901154415),(1807,126454307086364),(1808,126458467835994),(1809,9150233644879191466009),(1810,12953518141),(1811,869295894897729693),(1813,103907808591898),(1814,8375691108107611865245),(1815,1135039612752470235),(1816,6899798441129537486876),(1817,136354878414967),(1818,9150427321111833264248),(1820,126456723005504),(1821,76473708761179823500034248),(1822,126454441304094),(1823,8043712753078981705863),(1825,7600743148397011410975),(1826,4243016880121228550169),(1832,7637740263871517638790),(1833,56220880346193240149852190),(1840,1139543212312682703),(1843,132506655105243),(1844,1040448076048335047),(1845,1135039612752453840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574522 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd7c3e28d430f25 0x1a4c359412d86c6 0x1d2c6538d4d01a2 0x1c1c0d186e70332) (w 0x7c3eb8253016a 0x96c6ab88348277 0x1b9c129813b0f26 0x1f5c05a87070346)) (q (w 0x7e418e413b803e 0x1e41f980d3047a 0x1f140a48bb5160a 0x4b41ba85bd063e) (w 0x68c373819f0e52 0x2d438381990e96 0x5ce00f87d70ce2 0x5cc2d38a8d0fed))) (q (q (w 0xc241e0883b05da 0x1d2c27f833100be 0x1ca40d186e70332 0x1f5c05a8707033e) (w 0xbb40b94175803e 0x20d44ca859b1076 0x1b9c56f81750bce 0x1c1c0cf87290346)) (q (w 0x5ce00f87d7016a 0x16d418f85810ca9 0x166c41d82ed06ea 0x17c24689950cee) (w 0x179c28d88350862 0x4b40b9883d0a0a 0x1b9c56f81990e96 0x1c1c0cf87290346)))) (q (q (q (w 0x5ce00f87d7016a 0x5d6282835313a5 0x35340688d550d65 0x3ec0488ca71a86) (w 0x1ca4096813b02e6 0x1d2c0d186e7033e 0x1f5c05a87070332 0x194464412d803e)) (q (w 0xcc428c83cf025a 0x68c373819f0e52 0x2d438381990e96 0x5e209dc01f0fae) (w 0x123c0968065028e 0x1ca409d851b00be 0x68c0cf874b0dce 0x1f5c05a87070332))) (q (q (w 0x344359401f803e 0x1e3404d81b2816b 0x4ee0cb86f8825b 0x268a0b9c4370835) (w 0x32ac38c4179886e 0xe6c24f43f38f9e 0xd8c00b87b28837 0x63e463818e8b6b)) (q (w 0x8b2353c1570311 0x81c22d4771888a 0xe742758cff09aa 0x1fc4948de90742) (w 0x81e1eb81390cb2 0x24b21cec39b155d 0x46a22dc7fd15da 0x10144eb8ad11142))))) (q (q (q (q (w 0x2c2c2608219138e 0x24b44ca844b0966 0x112c28d845b0ffa 0x116e3fe892d132a) (w 0x2dc4275c1030f35 0x116c33884c5162e 0x1ff410c84b31616 0x14544eb4219925a)) (q (w 0x2654260844b0432 0x32ba10cc92d0ffa 0x20ea22dc011001a 0x2e7a28ac7d70cea) (w 0x19dc3eb478b99da 0x4145f747fd906a 0xbf417a8a8a9143 0x20c433a87d285fb))) (q (q (w 0x2ddc31582189193 0x254e22f8bcc925b 0xeb24e9c6290431 0x14521d6c6590cae) (w 0x111456749d78c52 0x20424f6c4bb115e 0x2342502c7cf0cee 0x1be2468c9ed125a)) (q (w 0x2012496c7050cee 0x1f324f6c7cd0cee 0x234428d49339266 0x8643158b77118a) (w 0x93403c841891a3 0x196453f4aed8cb2 0x23264ca88c894ff 0x2bd64688995110d)))) (q (q (q (w 0xf5c53f81f915d9 0x6000851494ff 0x1f4433a89951051 0x29fc4ca888a8a2b) (w 0x18ac31488c90002 0x112c57a84310432 0x1ebc5e6870894ff 0x32c22f8b0d0cea)) (q (w 0x1564445891d0d46 0x18a453f80010a2a 0x8642e1862d0c56 0xe7c28a4a7f8896) (w 0x149c22f8b3b0932 0x18a4065888b0002 0x221c48e862d0c56 0x112c46882190cae))) (q (q (w 0x126653f85bf1522 0x275c46885cb1911 0x864548891d0b72 0x24ca24cc44b0932) (w 0x274c00089339682 0x18ac44584990a2a 0x86457a8a91123a 0x378420c44998896)) (q (w 0x106233ac6590cea 0x222c1eb86751732 0x12ec57a88c90c56 0x10c446882190cb2) (w 0x126407d84550896 0x1be224cc9c10cba 0x126456744eb89d6 0x87c10e8cfe8ceb)))))) (q (q (q (q (q (w 0x87e504844e843b 0x2cea227c3251579 0x23261cc891d079a 0x23244ebc5010a35) (w 0x86424c867511a2 0x12c449985149193 0x222c4648e3b0726 0x126410c862b0a4e)) (q (w 0x234444380010cea 0x135233ac9950a2b 0x256c1eb8353150a 0x345440688230f7e) (w 0xd4e46882190fe2 0xe7c5a08b4f101d 0x1e7a443c6590cae 0x1fbc37d845f179a))) (q (q (w 0x2f741a988d1110e 0x152c0f886210caa 0x14042c585c50b82 0x32c293867513aa) (w 0x12cc262862d0c56 0x234410c80010a2a 0x610c86290932 0x274c3fe845f1611)) (q (w 0x445784b313da 0x1eac33b84ea86a7 0x12cc4f683530206 0x445784c5125a) (w 0x126602f851a86a7 0x41a9862b1409 0x1fc20c40018432 0xf5c04084188433)))) (q (q (q (w 0x13ae16f8d1086a7 0x135228ac62d0f7d 0x421446758286 0x221e48b80fa8ffb) (w 0x2b5a445c0091781 0xefc2a048af8332 0xb845d343bf9572 0x23466b887ca9193)) (q (w 0x8261ee86990411 0x159a1eec66f0ff5 0x65438d46998982 0x24ce6608428925b) (w 0x18b4194495b8002 0x1f32194c0cb086e 0xf6619d834307b2 0x6743e68bc90df9))) (q (q (w 0x215c2f349d38342 0x36dc469876308aa 0x1cfa42bc0cb0512 0x1444e49ed9ada) (w 0x1639f890f191a 0x215c3e680cb032a 0x5d45978dfc940b 0x11545e7830915be)) (q (w 0x1bf2076cd5701da 0x3b438e819f140a 0x129a076c8570f9a 0x37f41cc843108fa) (w 0x20243ef8761099e 0x2014316880b1446 0x1e1c12982a501da 0xbcc17888d304ee))))) (q (q (q (q (w 0x32c19d86330706 0x2ed40a480b082eb 0xe0c15e88d302ea 0x2672058c0cb0676) (w 0x200c65c880b09ca 0x19cc318862d02e2 0x2c439f81910e3a 0x3b440288d3057a)) (q (w 0xbcc40482f10dfa 0x2c6065833b0706 0x2c9c5318631100d 0x62c6a680930f0e) (w 0x202c0768809002e 0xba40c8873f0682 0x1bf41c2833f0e3a 0x1d8c141838705ee))) (q (q (w 0x5c60658db70162 0x1dc44e808b0175 0x288c0b8815b02ae 0x1c7437e81910e7e) (w 0xe1c19f82f703e6 0x1d8c14182e9070a 0x2c60658db70162 0x67c0ca80050df9)) (q (w 0x1605887cd0196 0x2ee3c3831f142d 0x32405d8b511235 0x22c4ca825b113a) (w 0x27345828adf0f0e 0x20146a18bcf176a 0x1f34065800101da 0x27b4002871d0162)))) (q (q (q (w 0x27b205dc0b10f9a 0x1f3406580bb0292 0x16002871d0162 0x42c0c481490195) (w 0xcfc5c28a988163 0x34d428d84030196 0x10a205dc1670d46 0x2ec3e640ed90da)) (q (w 0x1b74058873f0336 0x22a43f640b1800a 0x9fc40286730177 0xbdc404886d0ec6) (w 0xe141c18c711792 0xe20b8c0cb002e 0xf6419e876305ee 0x31243c380cb02e2))) (q (q (w 0x64c3e6873f0922 0x1b74058871d0342 0x32a45da4039800a 0x1c7439f80cb0292) (w 0xe437e819d032e 0x27f201cc0050dba 0x622058c0cb0cde 0x1cfc0a48171982a)) (q (w 0x8840ce81970e3a 0x1b7417d82f30dfa 0xe0c0f680cb000a 0x56c54d4175870a) (w 0x32c01c890f113a 0x32040668a9a83e7 0x64c38e8cf5063a 0x1d8c11081f30e7e))))))) (q (q (q (q (q (q (w 0xe400286dd135a 0xe141c181ed0196 0x161408c417582ea 0x65c67a873f0312) (w 0xbc44e986fd0e3a 0x1436e838302ea 0x2ea0bac0cb0072 0x56c429818b0132)) (q (w 0x23c414284c51206 0x1bf44878bc7113a 0x1d8c0c9819d0e7e 0xf6419e83410e3a) (w 0x5c1838175067e 0xe400286dd0196 0x302c1988e148177 0x5d4194880482eb))) (q (q (w 0x2643c387ed04b2 0x243c5da890d113a 0x66c37e871d0e7e 0x32c3e681a30342) (w 0x1436e80390176 0xe60598d6e800b 0x2e0a059c55d0b8d 0xbcc6ca40bb8576)) (q (w 0xcec19e876283e7 0x1e843188d2a84b7 0x165421442f78196 0xf6617b84288653) (w 0xf6236ecafd0499 0x36c151471d98d6 0x1fb601083bc8ec3 0x11429381e909f5)))) (q (q (q (w 0x22762cb842890af 0xf62454c1d70f19 0x32a1ecc8030b2a 0x2c605883d9002e) (w 0x93c2e384230a89 0x35ac2ae81d507b3 0x144f447638ec6 0x13f42ad8c3e91e3)) (q (w 0x56c6ac455b918a 0x90c457831d0e7e 0x262c00087cd04a6 0x70c05d82f3056a) (w 0x82c211824c921b 0x15046b58763078a 0x1bf23b1c8090ab2 0x2cec3b182f5121a))) (q (q (w 0x150c2a0802f0c4e 0x10aa17ac8090ab2 0x10ec4c58b5716da 0x2cec2fd848d0386) (w 0x6ac3d080cb05ea 0x201440485590a86 0x27a43e642f58162 0x143b1c25304f2)) (q (w 0x243605888050f42 0x184c17b88ef0c35 0x249248dc66d11df 0x246c4cec25b154a) (w 0x32c405866d05ee 0xefa48dc0b1100a 0x152c2e385410846 0x20141268bd91236))))) (q (q (q (q (w 0x1e8400287630162 0x93a3b1c0b1100a 0x148e0518b7f0a46 0x262c2a5899d11dd) (w 0x1d8c105890d13be 0xbdc17a866d1972 0x202c05888050196 0x26cc4c542f58356)) (q (w 0x9e4405866d0416 0x2f9c0df898a8ec7 0x246e13c890d8dba 0xf541728bc70df9) (w 0x9e448d820b0ec6 0x201406582f70f42 0x23ba1eac6130162 0x32c105898b0a96))) (q (q (w 0x202c33680b1100a 0x1bf60588805121a 0x1f3437e825311e1 0xbd40d587a107aa) (w 0x31dc642842887ab 0xbd417b86fd8002 0x2f8412d83808ec7 0x246c13c820b18de)) (q (w 0xf5440487630f43 0x6ac05888050196 0x1e8406543d585ea 0x202437e80b1100a) (w 0x202c17a83d50bbe 0x149c40382f70356 0xbd61708a6e8357 0x1e1c10881ab0e39)))) (q (q (q (w 0x2db421641ab8356 0xbde2d084288423 0x185c23f825b1b35 0x27f4000866d1012) (w 0x2c440280cb0356 0x32fa058c0cb0c62 0x15bc26941ab8b3e 0x1694221425b8c86)) (q (w 0x110e495874c87ab 0x1bf61a2834311f5 0x191238ec7850f35 0x5c3cc464592c2) (w 0xfe4213476386c6 0x1e1e33684288f0b 0x10ce21a84330d51 0xe141c181ed0441))) (q (q (w 0x10d62fe87b08443 0x10a23d0c36f0ff9 0xf0452248ef8b46 0x2436215842d11e3) (w 0x13944e384d31021 0x12c424e88049237 0x1fd420984111236 0x146c07b8135121a)) (q (w 0x195c218818d0316 0x7a4545441180f2 0x93c1c388d31402 0x1e4413b8d39049a) (w 0x403f80830dca 0x23c428d441380f2 0x1fd4478c42b085a 0x10443a480790826)))))) (q (q (q (q (q (w 0xc2442944118862 0x214a209c51b0a0a 0x246e27a89c70982 0x24ae259896b10a5) (w 0x2654382839d129d 0x2bac213439d898a 0xe7442988c50782 0x24ac4088c27100a)) (q (w 0x146c20984e51236 0x309c269439d8cae 0x258627284f51022 0x195c557840f0a36) (w 0x214c218839d0fea 0x214a207c4310826 0x103c382851b0042 0x246c4ee440f8862))) (q (q (w 0x1c9c57188390a36 0x10c41ce87f50306 0x10c42078309081e 0x103e495851a873b) (w 0x20945a68b5b0fe9 0x22dc3d580451257 0xbe417481e703e2 0x24cec8050002)) (q (w 0x24ac40249d3947a 0x215e31888569257 0x1f0c4eecd051059 0x9ac3c8892b10ae) (w 0x1eac52f800104a6 0x291c6f487f49257 0x4f441686c90f22 0x24ac1c2833d0f86)))) (q (q (q (w 0x103c4ce8d8913a6 0x104c39384e50002 0x2b8c41c891b1022 0x26541fc84c50e0a) (w 0x1e543fa492b8a36 0x26541fc84e5148e 0x20d23cac91b1022 0x27743c8499d96e2)) (q (w 0x1f0c46982530f2a 0x417983830676 0x104c393851b1256 0x40c314899c8827) (w 0x140435187050f56 0x246c408841310a6 0x20141ce87490a36 0xe762088431081e))) (q (q (w 0x862091c0ff0245 0x6544f5421987ae 0x10a2207c1831982 0x54435a4411883e) (w 0x144c3e74413829a 0x111c04a890c8a27 0x1c923c8c4470a36 0x1f4a3cac83309da)) (q (w 0x1d0248dc725032a 0x46e08d849d190e 0x24ae3e382e10f65 0x26762618a451789) (w 0x27761de84c3138d 0x20c43928997105d 0xbdc40787d31066 0x27ae660800101f2))))) (q (q (q (q (w 0x27b63ec81950e55 0x144f686030ff9 0x276464c49ed9982 0x131430187d90c62) (w 0x12d44ad86310196 0x1f024feccc101f6 0x1d1c0ca82370c62 0x168440787d31066)) (q (w 0x27ac4fe865f0d6e 0x2f3c4ee82531186 0x3ec03c84c5096a 0x10ac3c880931982) (w 0x10a235bc99d088e 0x1cc43a449eb9a16 0xe6c4f5859b00aa 0x3ec2158093084e))) (q (q (w 0x214c68589030162 0x1adc14484b5098a 0x230c2238791133a 0x8c43298a708d6f) (w 0x2276337889c8ca7 0x320a4f5c27517b1 0x41424f46078c0e 0x2816229842893fb)) (q (w 0x19b441a8bab1075 0x12403b4a178cde 0x1642024c0c10186 0x9bc53b4077908e) (w 0x28f63048c828b23 0x20e43758ac50ff5 0x28f651e842894ef 0x16d2027c3fd009d)))) (q (q (q (w 0x4214835f86be 0x2403383ca94ff 0xf2e0b5842880cf 0x8b2542c3d30765) (w 0x7741844a919522 0x9dc1c34a998f3e 0xf1424689c0954b 0x60c4994ad79ac2)) (q (w 0xd8c00b87ba9267 0x56401688b495d7 0x18cc44d818d02ba 0x2bb623c80a306c6) (w 0x2c0465585db0f89 0xb0c1a587c70f92 0xa7c1c1831f0176 0xd742da82f106c6))) (q (q (w 0x2e7429f8a2f0232 0x1c5c65882511776 0x302452980f500ae 0x226c0c680d1005a) (w 0x11e4051835d0b6a 0x33041b18aed15d6 0x11e65f083808587 0x1f22161c0170585)) (q (w 0xac45a4aeb8bfa 0xd8c44d818d00b2 0x262605189890146 0x28a60518a291135) (w 0x26260518a2d1311 0x288401784e116fd 0x16c1278363116a 0x28b40518989049a)))))))) (q (q (q (q (q (q (q (w 0x330405182c3002e 0x18c43168a0c8587 0xb0e1618d3a89c3 0xda41b180170efd) (w 0x134a161c7630586 0xb0c214477f826a 0x10bc1fb842c9313 0x111c4868bc4941b)) (q (w 0xe1c0f385869443 0x36243398cb295db 0xf761ee87f495eb 0x32cc57ec66d0ef5) (w 0x285e50b883c9613 0x386c28d8b771189 0x19b43fc4b0b888a 0x2c5e13c8386961b))) (q (q (w 0x3842561c53d1585 0x1cf257ec33b15fa 0x58c3594b2f9c86 0x15942e34b4f82c2) (w 0x1ce40c986d88acb 0x15425a8c65b0e32 0x56c7184551881a 0x271633b89c496ef)) (q (w 0x26ba5c1cc010001 0xda41ea420d841a 0x5ce2cc817287ab 0x286a4d7c5ff1385) (w 0x18444fe49c38c5a 0x19e0df806693fb 0xb0a50dc34115f9 0x2a5c16148ff91fe)))) (q (q (q (w 0x8f61b6823c952f 0xb4a57ec36d0481 0x19dc524436b86d6 0x29260fa8b3e8cef) (w 0x10a22d7c3630b5d 0xdb44264b3f8c12 0x2e16304849c86db 0x46a477c60d11dd)) (q (w 0x94c1c3411b8926 0x22ee00088ba9733 0x10aa26cc4d912e9 0xde24bac4470126) (w 0xd845cfc36f0002 0x2e0e5c1885286c3 0x19da50dca1b0001 0x70c56a46778336))) (q (q (w 0x1426336850895ab 0x46a5e6c5ff1639 0x16d445d411b8c12 0x136630984d89177) (w 0x262a5eec08301f5 0x27c439a4be58ab2 0x2fbe22c89fc93e3 0x3732600c1c706d5)) (q (w 0x902614cc211856 0x117c3344c2f8102 0x205433688168cd3 0x1bac33686e89873) (w 0x9ac500838498bf 0x8bc1188d7498d7 0x1f1c33687c898ef 0x143c336872a9903))))) (q (q (q (q (w 0x20c2287cc39027a 0x94c2d74c858cda 0x1d3422f89ae9913 0x64c38f4c8d8e82) (w 0x1cac33987269933 0x1f0c33987c69943 0x2b0e1e18ac29953 0x32ae396866f0e4d)) (q (w 0x202c41580811c31 0x2092405c66f0dd6 0x1b941ce88051bf6 0x1d4c5f24caf9016) (w 0x1d14306873e97cb 0x7640f389de8c1b 0x32e6302842883b3 0x2e8e5d181f117b1))) (q (q (w 0x1cf43f781430f6d 0x2c00780a497b3 0x2e3e5c7881699bb 0x1e624f8c9f10e99) (w 0xb8441b492b9256 0x1f22672c7ab0faa 0x257e4af8717066a 0x20a22c8c2750b21)) (q (w 0x94267ac7f90b46 0x106c3ae412d825a 0x111c60989748837 0x11146764c13899e) (w 0x5740ac88b29a3f 0x34ae2da87fc9a47 0x34c63ea85970fa1 0x17a266dccdb1079)))) (q (q (q (w 0x15922f4c48b108e 0x9cc432456584ea 0xd1c33c426d84da 0x298c3a642738682) (w 0x5ea1a3ccc106e6 0x25741a384ff01d6 0x18cc56f83e9167a 0x19e40a686310e96)) (q (w 0x374a075c00f1a72 0x26d43a589bb09da 0x1d243a787471642 0x219417c81f51316) (w 0xcf413b8aa50e1a 0xdce18f833b067e 0x262c44489b51335 0x2543a5896f144e))) (q (q (w 0x9b43a2824d0c62 0x74c1a281e9062a 0x7543a2860f03d6 0x267c1a188a30e6a) (w 0xb7c30782d301ee 0x71c0ea87350e8a 0xdcc39c88a31982 0xd0c1368c510dde)) (q (w 0x74e13983730cf2 0x1d3422a82ed09b1 0x1ce41a38d9d159e 0x34e43a586070e9e) (w 0x1d1471e86310c5a 0x9ce0e986ef1982 0x1a84075c0eb19d1 0x74c13989e7010e)))))) (q (q (q (q (q (w 0x3ae0e980ea810f 0x19418e82b902ed 0x10a2032c151041e 0x9443a681d710de) (w 0x2344ab8cc11b3a 0x9ce3ab8ce8811b 0x25bc2a585430e89 0x1d1c293857b0b62)) (q (w 0x7e412182730c62 0x3ac03286a1011a 0x9b43a489570002 0x21c129827b04ee) (w 0x34e433c406583a6 0x2192032c1d300ca 0x21741c2833b067a 0x1394678408784ee))) (q (q (w 0x267459e408d8e96 0x1d244f18d6881d7 0x1d1c19a84ed1376 0x1ce40008ce90e82) (w 0x1943868633010e 0x31d44ee874083a7 0x1d3c19a87490e8e 0x9ec31680870e72)) (q (w 0x9b60eb8250810f 0x74a139c4e50779 0x21e032870d010e 0x1960438bcf00c9) (w 0x21e2828a4111bd 0x23320e9cadf1239 0xae6588851b0966 0x191c176ca710a35)))) (q (q (q (w 0xae41a3cad1045a 0x2ca432a42b98982 0x2b245d583ca86e7 0x17a439f860d0a96) (w 0x1d1c66084c10966 0xd1c28d87450e7a 0x2ba42e042b98572 0x13fe5d58442868f)) (q (w 0x1ce22e0c4b31209 0x1704473460d993e 0x1d3c27289aa8b83 0x1ce4198870d118a) (w 0x21be2ac85e88c8f 0x16041298d690cb5 0x4321837506ee 0x237e48c85e89113))) (q (q (w 0x222416b87ff13e1 0xdbc33883350c8e 0x23143a784e51982 0x191e3a383310e1a) (w 0x19ac6628b9d15cd 0x25742d080fb04f2 0x25742228a7d1982 0x237c3188737055e)) (q (w 0x172c46289c709fe 0x191e32387390e8e 0x1d5c33789a719cd 0x1d3c27286470e92) (w 0x191e198870d118a 0x369466089570851 0x1d3c3a4866f0c8e 0x2a7439b466b918a))))) (q (q (q (q (w 0x21bc046475788be 0x23143a7866b0c8e 0x3ec6fc8a62811b 0x1d34660838504f2) (w 0x22264d985c68fff 0xc7c19a87ff0e71 0x1d2c335886f011a 0x1c34462874f0c8e)) (q (w 0x16041dc408d8662 0x33ec1c245098a12 0x31144fa46478e9a 0x94c13c850901f6) (w 0x1d142728cc10c8e 0x1d34462874f011a 0x1c32284c7350e96 0x142415946478c1a))) (q (q (w 0x139437782e50c8e 0x1d14303874f0662 0x26d4221874d011a 0xace39a874b118a) (w 0xcd430d8d830e71 0x1d2c2a689b9063e 0x30ec1c245098c0e 0x2f1c432454d9792)) (q (w 0x185c2a6833b1876 0xacc28487490c1a 0x1d042728dff0e6e 0xcc4386874f138e) (w 0x110c3a6808d0e8a 0xace3a588c5136a 0x1d3c660889d0e91 0x2343a28607118a)))) (q (q (q (w 0x142671e84288887 0x11fc30b8c530da5 0x1cfc22f8a9d0e6e 0x271c3a084e50966) (w 0xacc3a583310e1a 0x428444438886 0x1d1466086070886 0x28c439e4443811a)) (q (w 0x1cfc15c8431088a 0x1d144e387410966 0x256421442b9811a 0x172c46284ff1982) (w 0x23415c8d810886 0x2b3c6a083b88887 0xae40468443088a 0x23444e87448573))) (q (q (w 0x3304462874f0e92 0x1c8a046c2b90b82 0xae63a2880d15c2 0xae42cb89610e91) (w 0x23143258b1e8573 0x11145734443883e 0x110c27a850102d6 0x141427282b889ff)) (q (w 0xf4c4258bbd09ea 0x110c462843f084e 0x195215cc4ff1086 0x16fc2b3443f8c46) (w 0x16543e043c98792 0x347438b44438f86 0x13fe68187bb0272 0x142637181930e49))))))) (q (q (q (q (q (q (w 0xf6141803d0091 0x12638d83250f95 0x26b2059c2850165 0xb7c3e7454d86a2) (w 0x66c36a45c18dfe 0x66c36f46078f36 0x34643d1460d8f9e 0x1d240ca87268c47)) (q (w 0xe8c34886848c8f 0x1204155803501c6 0x2c540638125024e 0x184407e89f70036) (w 0x15d41ed401b85ca 0x1a7c19c82e10f42 0x784341868b0d86 0x344416a82ad03fe))) (q (q (w 0x1c3c3908967061e 0x1c7c526863706c6 0x1c94386862b09fe 0x1c5c3148729052e) (w 0x49659787ca81c7 0x68438487ed0dd1 0x18c46414127833e 0x82c5d642ab8c16)) (q (w 0xce61798028855b 0xe8e44784010789 0x12063e0851f0f7d 0x9445dd802f1115) (w 0x43c45944ff8146 0xcc428d41098212 0x43308428821f 0x1b940cd87488aeb)))) (q (q (q (w 0x181c39a464b8faa 0x1b640ba813a8c0f 0x66c0ba86ca8277 0x262209dc13b0332) (w 0x168453f466b881a 0x1c0c2ce87008d0b 0x1a461e685688d17 0x1d32306c60d0e81)) (q (w 0x149a34fc7090332 0x2e40bb46d38c62 0x3fe07f8b708173 0x2032387c0251379) (w 0x27bc0654237846e 0x8de11b87448e43 0x14321fdc43b07f5 0x2f8a286c0090136))) (q (q (w 0x85c4c5800907a2 0x9e463786dd0446 0x10142e4473d924a 0x33b402e473f87fe) (w 0x22454483e100d2 0xdc35b80c080bb 0x29fa01bc447011e 0x1cc2034c71b0b4e)) (q (w 0x27b2047c4270736 0x3ac26280fb0b36 0x1a3432d82c30926 0x30638d870d06de) (w 0x1c6a1f0c1c111c1 0x26e439644278b3e 0x30ac0eb8c5c8cb7 0x150c0fa856a8d1b))))) (q (q (q (q (w 0xdd42d5863e8ad7 0x16ae531872a86eb 0x16ac3ffc5950e49 0x20364e4851a8b57) (w 0x293c2ac8ad51315 0x1b72425c5cb1b4e 0xb5c0fc8c6f15ae 0x18bc3d1488b8c6e)) (q (w 0x185431f857309aa 0xa64063888b0f5e 0x1eac34d884b1906 0x99413482d70cfa) (w 0xddc0ff82a704a6 0x1d5467f8c1d09ae 0x7dc07d86370f4a 0x19c41578363064e))) (q (q (w 0xc9c33882af0596 0x44c08886c083ef 0x182c3178c8283ff 0xa9e6f488308533) (w 0xb2e0a381450d81 0x336451782a70ff1 0x44c0ff82cb00b2 0x36a40c5818d026a)) (q (w 0x18a46d686050532 0x2c43058c8310e2 0x18a464142a78c22 0x5e437442cb8c16) (w 0x7fc5d286c082f3 0x2cca26ac09f0132 0x21c415384d500c2 0x1844058860b1906)))) (q (q (q (w 0x107230ac2990c0a 0x1b0423984a90736 0x197c045808503fe 0x13543fc83d700f2) (w 0x182c6418871054e 0x36a441886110162 0x20dc0bc86050532 0x1e426a87f90c2a)) (q (w 0xa646d48831054e 0x181432f874d10e2 0x182c64186110162 0x1b8c13487d282f3) (w 0xa66259817883ff 0x2c2153c6110162 0x135630884738966 0x281a30ac3a3166d))) (q (q (w 0x150a338ccd1199e 0x16fc108469b9aa2 0x8461d78b491836 0x212e3088b330161) (w 0x30845aa802b0761 0x28341cc43b19836 0x22762228dc49117 0x211c46fc51700c1)) (q (w 0x1844058884b0c5e 0x21c2425c60b1906 0x212e42588e189aa 0x17640da8111150d) (w 0x17666e6809f0132 0x2c4482c1830531 0xebc44549198c22 0x256615e817e9117)))))) (q (q (q (q (q (w 0x4a033c08500cd 0x3162042c349069a 0x944016820f1582 0x5c62d49618a92) (w 0x242404e88b492cf 0x10c4505496f8316 0x26764dd87c29337 0x6324d5c8eb1879)) (q (w 0x1cfc4ce49b38226 0x265418f8e030f82 0x3104475826b070a 0x259c68582f905e6) (w 0x26724dec3630996 0x1f0425d89bd165a 0x132c1b188eb1c06 0x31041358385063e))) (q (q (w 0x259c68582f905e6 0x88c3a98be6933b 0x2676312899c937b 0x18dc0e18e27116d) (w 0x22de4ce89671a16 0x1f022c4c5891881 0xd8c4b3899d0f72 0x22dc2c486b11c06)) (q (w 0x342c4b383630996 0x22e449249c9933a 0x18dc4e487c304f2 0x26744b38d0b06c6) (w 0x1cf62ac873c9393 0x16243588e030f71 0x272439e87c3116e 0x259c31b84cb133a)))) (q (q (q (w 0x16261b187c11a16 0x1b5a39ec38712cd 0x1ee6129827711fe 0x1f0468589670e7a) (w 0x2c5c3e1473d86c6 0xd8c4b38d0b0e7a 0x9e4508898a8e7b 0xc0a45bc2d70c6e)) (q (w 0xd5c68588f511a6 0x1ee439e858912ce 0xd5c18288b70f86 0x1f042c487c70e7a) (w 0x259c331865d06c6 0xcc03d45899a16 0x1ee00b85888067 0x234c30b81f511f5))) (q (q (w 0x30041254663870e 0x1ee62ca82ae8e7b 0xd8c2d485570851 0x155e3e388310b2a) (w 0x1ba245bc09b0d81 0x2bf247fc69f179e 0x145c5ba499d80fa 0x272628d833b1792)) (q (w 0x21c44f806d17d1 0x141428d8adf00be 0x21e2a9826280db 0x1aea131c5951945) (w 0x25c35949e380f6 0x37c421449e7813a 0x8824f6c23f1906 0x285c1d549ef96e6))))) (q (q (q (q (w 0x20f24fbc62d13eb 0x19cc337883b117e 0x28464f687929417 0x2844513c62d142d) (w 0x29365858a169463 0xe1c61981f510d5 0x34342d74a7d91a6 0x29f43fb82530512)) (q (w 0x1f1450b8a4d128e 0x29365188793105e 0xc7c1a885630e51 0x1f14409882f0406) (w 0x158e50b8a310f26 0x36f43fb8d0d1911 0xbcc6198a0b070a 0x20bc2b1838305f2))) (q (q (w 0x293441a86731076 0x28c43e28793142e 0x38522b1c79313da 0x285a505cc0b138e) (w 0x158c3c989ed0c56 0x158c0008a108ac7 0xef435b80768ac7 0x20d4108811c8f27)) (q (w 0x20bc2938cad0b2a 0x75413a83d8823b 0x90c4c543d98aba 0x15142df88348abb) (w 0x114c65685950e1e 0xac016882f0a4e 0x1fda2a2c5630d26 0x285c6478429023a)))) (q (q (q (w 0x320c07a862d107a 0x204c2b1800f105e 0x1d2c0a88729169e 0x472349c23f02b6) (w 0x114c4b8809b0316 0x1a4c2b1820f001e 0x14f45ab411d93ee 0x28c5bf8a4704a2)) (q (w 0x160466d86428d27 0xd8412985c50dfa 0x11143eb86930e96 0x16545d188351c26) (w 0x285c4fb8453195a 0x18b4319831f107a 0x149c00f8563063a 0x1acc0688bff105e))) (q (q (w 0xbb42e24693823a 0x2cb2176c445048a 0x10ac1f4839707f2 0x165441a844505da) (w 0x82c08e882f08a6 0x18cc31685630d26 0x8fc3168a170852 0x289c1d585451906)) (q (w 0x16541ec8834823b 0x149c41784531866 0x30ca176c5630416 0x165441a83d904de) (w 0x158c293882f08a6 0x20d42ca882e87b3 0x11c03182088a8b 0x5b467f84d30436))))))))) (q (q (q (q (q (q (q (q (w 0x18e2228452808f 0x32b42c5853d15cd 0x171c662862b08a6 0x18e2b180630b8a) (w 0xaba0b6c8d31865 0x32b2104c83b0ce6 0x16c5e0421b85da 0x16c63142ed885e)) (q (w 0x359a33dc3bb0cf6 0x2e7421646938ab2 0x204e2e38729849e 0xf142ac84230a81) (w 0x22441238c1a8847 0x260e4c1883a93db 0xdec09584b31075 0x8fc13c80010fae))) (q (q (w 0x94c403801f0ac6 0x9dc5a48cd28257 0x135c2d887d70a96 0x20bc2ca85fd0b06) (w 0x7c2b187c50a4e 0x4ac41a8253100e 0x20d22d8ca17107a 0x14ce0958a170a66)) (q (w 0x91c2598b890a8d 0x47429983af1122 0x4ac40385630b62 0x320c25982088a67) (w 0x20bc3e285950b63 0x4ac41a85330c5a 0x16c43e2412b900e 0x20d42ca88070c5a)))) (q (q (q (w 0x156c5994533905e 0x14ce09588070a66 0x152c30f82e50f59 0x12cc38388831076) (w 0x4ac64184b5123a 0x15144038533142e 0x4ac29989f48257 0x8fc131882e8257)) (q (w 0x11e197804684c7 0x14ce1b780011a4d 0x131441d45458f5a 0x15143838d6505c2) (w 0x1516193801f0f5a 0x98e1b7800104c5 0x15641e28b6f077d 0x320c03182ae8ab7))) (q (q (w 0x20f4183836f0002 0x18e13188350a8a 0x99412f82b10535 0x25456d896d0dce) (w 0x1eb4394810505c2 0x11142a586b3018a 0x1dcc5b7863b12e6 0x7c11f8c83103a)) (q (w 0x18c3e2836f0002 0x124c293855b1076 0x1e82031c5630256 0x114c12fc23f1906) (w 0xca441a406380c6 0x20bc11f8c8300c6 0x2d2031c36f0002 0x6340c5856301ea))))) (q (q (q (q (w 0x75c031874b0492 0x23f450240b58ac6 0x158c11f8c83016a 0x18c3a5836f0002) (w 0x93c0518a04816b 0x158c11f8c83016a 0x18c3a5836f0002 0x85c08e86a680c7)) (q (w 0x92c5f189e70446 0x18c3eb8385049e 0x285c50240b58ac6 0x30cc11188ed11fa) (w 0xe1446980b503aa 0x1f5c2b1823f1906 0xb5c5d340b580c6 0x2d43a581c7070e))) (q (q (w 0x18c3eb87ad0256 0x18c0b687d6823b 0x92c03187d718ce 0x20d2031c563023a) (w 0x1274339839b127e 0x85c41d821b0852 0x320c0e081bf153e 0x1d2c0828527047e)) (q (w 0x4745f1824b0f5a 0x18c05a812b0ac6 0xd2c50b842880c7 0x28f205ac23f1906) (w 0xe0c179883b0ce6 0x30cc095823f016a 0x20d42ca827104d6 0x20bc031856304f2)))) (q (q (q (w 0x21bc5388982816b 0x1114585851b1686 0xf6422988350386 0x20bc00f823f0b2a) (w 0x1eb405a87d700c6 0x7e05a87d704be 0x18b44df82090f89 0x30cc2fe883d118a)) (q (w 0x9c413588350ace 0x14a412f87d704f2 0x7c2b18c8304a6 0x30ca031c431105e) (w 0xe14476834111ea 0x2d62b1838711a6 0x187c26c854b1171 0x201c47787f6823b))) (q (q (w 0x47441d84b3146e 0x7c413823f1906 0x285c1c382d7070a 0x320c3fe8063016a) (w 0x23144fa4063847e 0x25e2031c0630a36 0x20ec339883504f2 0x285c000856315c6)) (q (w 0x32b403183ab078e 0xe4c3ba401f803e 0xaa412b800280c7 0x33fc1878d050482) (w 0x4fc00340038406 0x74400186970282 0x8f457e825704aa 0x4f438c40038406)))))) (q (q (q (q (q (w 0x1c0c2ce8988800f 0x398438286730c02 0x1c0425987090df6 0x4763c3870a816b) (w 0x1c0c2ce82c3016a 0x12cc38487010c02 0x4ae531870a816b 0x373c60d8b6d1b89)) (q (w 0x373425985cb0a4e 0x77405a88bd07be 0x4fe48e86fb0956 0x1c2433686290e15) (w 0x5b659987048283 0x18140a089890b2a 0xfe409f801f0dea 0x247438180b5117a))) (q (q (w 0x1bec0ee84b30e12 0x19b430c40b58956 0x118437b413f8bbe 0x4ac00f414186c6) (w 0x12cc38486310c5a 0x50405a87030b3e 0x167c0a084288257 0x74605a87030283)) (q (w 0x17fc104c62f003d 0x746259870903a2 0x744336862b0e15 0x216a0e8c4b30e12) (w 0x86e2d48437186a 0x1b2c314852702da 0x1c0c259891d14d2 0x23140e886ff016a)))) (q (q (q (w 0x1d6c00f416d8962 0x139419888df0dda 0x12ac25889c11666 0x4ac37b84b30e12) (w 0x8fe0b6870b03a2 0x74c365851d0435 0x1c142c18a5d0dda 0x5b4385866d047e)) (q (w 0x4ac37b81d10dfe 0x1c0c25987090962 0x50405a412b816a 0x1c2438286730c02) (w 0x1c0c09587010966 0x1c04300811c8283 0x4ac37b83630e12 0x12cc38180b50b3e))) (q (q (w 0x12cc095891d00c6 0x47625581411382 0x7c37f85810749 0x167c31886330772) (w 0x2d425887030e02 0x12ac0a089c10256 0x262a05ac4b3023a 0x47613c88b90d5a)) (q (w 0x1c0a095c3c7138d 0x25040c441418b2a 0x4ae095806082db 0x7a0a2c1450de1) (w 0x1fc3cf41d18c52 0xb5c388421b8daa 0x1c1408187aa847f 0x95e5b886fe84ab))))) (q (q (q (q (w 0x195c6e884db03a1 0x7ec0e481cd0c26 0x1f9440c8c430352 0x3ec1838d130406) (w 0x17445d5425f8cba 0x97c33786391b56 0x1ae46ad8521183a 0x6a432b86830cfa)) (q (w 0x7340e581c903f6 0x80c3f288191886 0x197407d83071a26 0x2adc08180b08393) (w 0x1c0c41181cd0966 0xa5c29384c51466 0x195c2b88bab0b96 0x20b400087a9046a))) (q (q (w 0x7ee4b58b328397 0x1ea40fd89530161 0x97c315880e84bf 0x231470a425f83a2) (w 0x97c38182639816 0x72c4ec866d1ba2 0x97e41682350f82 0x185c60c8c730051)) (q (w 0x20cc336883108fe 0x4416825f0c5a 0x72616d81c884bf 0x1f043d4829703a1) (w 0x97c33788330c5a 0xb540e482d084cb 0x197432b80fd04ca 0x18b43e087a9046a)))) (q (q (q (w 0x16a447c866f1066 0x12cc57741c984be 0x1b8c0408a190a8e 0x306414181e703e2) (w 0xe1c4e983830696 0x23e445f87f31732 0x433788330b52 0x376c28c843e84cb)) (q (w 0x31cc1a78dbd070a 0x7243a3826505f2 0x18b43e082350e06 0x16a447c8ae30002) (w 0x131412f866f1066 0x72612f85a911f2 0x139427a85050529 0x11541a986d684bf))) (q (q (w 0x1edc32c851b0862 0x99631587bb1616 0x62c6168025014d 0x34408c42958312) (w 0xaa614a85b71c0a 0xac653082891109 0xf3415882a904bd 0x141446285190d46)) (q (w 0x7ec31582650a02 0x411a8ca91616 0x1eea12fc1c90406 0x1b5c040862b1346) (w 0x1edc2188519050e 0x196412f88bf15c6 0x97e31681c90406 0x44c52189510061))))))) (q (q (q (q (q (q (w 0x1fe464782b31c6a 0x272426f866d0e56 0xc741dc813506ce 0x286c0218383056a) (w 0x171414282891612 0x13cc20284e51872 0x24744e08b330a06 0x12ac42986170c62)) (q (w 0x425984b50962 0xc612f81c903f2 0x1324021c3cd068d 0x122c000833b1792) (w 0x29241c342658a32 0x185c1328b09050a 0x99628c800110a6 0xac61a3854b0759))) (q (q (w 0xac2159cb711b75 0x31e45688d150a3e 0xac60008bab08fe 0x335c1eb877f0529) (w 0xd4e408823507ba 0x271c1a980451199 0x146427281c90cde 0xc413284c1098a)) (q (w 0x41c1833f04be 0x202c55583dc86a7 0xd4c02283679072 0x79c0f88283148a) (w 0x274c53882b117e6 0x146400081c9070e 0x97c01882650982 0x189411a885686a7)))) (q (q (q (w 0xd4c12f803104ca 0x9540708caa874b 0x206c3f387050dca 0xeac30b82b08757) (w 0x6a41f68503080a 0x146405881c9040a 0x97c0188265098a 0x46df835305ae)) (q (w 0x994260848b0732 0xd9a158c25f0062 0x19bc5f98db7148a 0x14641d282b10b52) (w 0x41a982f90982 0xac612f803104ca 0xcf432985c91705 0xd4c31282b1070a))) (q (q (w 0xc413285190002 0x4132833904be 0x20a2132c03104be 0xac63fc8de11a7e) (w 0x19b449a8dfb1055 0x16a462f88570562 0x10c422284550b7e 0xe0c28d82f31706)) (q (w 0x40e1833b11a6 0xa144c642b1846a 0x442986171612 0x40c4ed8d1486a7) (w 0x333c5798ba91466 0x432e86570c2e 0xf721b3c4c5046a 0x215c65743a58a72))))) (q (q (q (q (w 0xd9c5f98db7074a 0xb5c1a9862505f2 0x2c413282b1046a 0xd9e12f80010062) (w 0x7942d985730831 0x2bc070803505b6 0x20421b819d07da 0x1c2c37589950206)) (q (w 0x19bc41087eb0f62 0x8140fe81a90cb2 0x117424241e58c26 0x48401a876f09de) (w 0x7f401980af1362 0x67404087e71036 0x9541f680e105b6 0x1eac382839d0dca))) (q (q (w 0x20e41cc881b0fce 0x14c431385dd03ca 0x7c414183a5195e 0x6a45f98cab03be) (w 0x94c00080b1040a 0xce25d84c1098a 0x34545ad8aff19f9 0x31e46678af31466)) (q (w 0x8d4262803308fe 0x2c413282b10392 0xe1c4e9825f0062 0x41b38383067e) (w 0x214c1428b088067 0xd9c1c389d30066 0xc405882650562 0x1fea018c25f0002)))) (q (q (q (w 0x19bc3724033961a 0x19bc3d540358dd6 0x172c31a40af8f62 0x2dec090cbab01c3) (w 0x3744640866f0f86 0x724101825f0062 0x726318801e8063 0x79640d866f1041)) (q (w 0x7f63a7866f0e91 0x1eba101c0fd0169 0x1eba102c7ab0ce6 0x1c2a12fc7b10cda) (w 0x22ac1d242658cde 0x17c2628a128507 0x8fe11f83868563 0x2c2216dc3971329))) (q (q (w 0x2f1c26388d3170e 0x26321b3c5310002 0x1e7a1d5c303060a 0x1c543d18b8b115a) (w 0x1ec45ea8b7b0462 0xbe40e58d8b1752 0x16a401883ab1756 0x72e15d8001063e)) (q (w 0x32045bd81211901 0x41c383670396 0xd9e03b8aa68243 0xeae32c899d10c9) (w 0x90403c83170315 0x2f6c67c81cd0756 0xcf432e865905f2 0xc409083870676)))))) (q (q (q (q (q (w 0x30bc01942418002 0x317c0e681f516de 0xe1c120825f1436 0x197432c8121067a) (w 0x20a2090c0310002 0x375c120c82b0cda 0xeae000833d1436 0x11fc68a8ccf1465)) (q (w 0x419e833b0756 0x1efc6c587a68757 0x2eac2e585271466 0x4841d5831f0062) (w 0x11146a743ad846a 0x282c2878cfe8773 0xf6664080010842 0xf641a4834d1611))) (q (q (w 0xeac1d682411bae 0xc411a80010242 0x2f1c0e54121863e 0xdbc1a688930ef6) (w 0xeae000838711a6 0xd4e0df835306b1 0x41a98b611611 0x11fc63b877a875b)) (q (w 0xe1c1d583ad098e 0x48422a800111a6 0xd9e1b38b088757 0x35a21d6c8d30001) (w 0x4841d683670462 0xe1c23f83528243 0x8c609083ad0002 0x11fc5e381cb0f8d)))) (q (q (q (w 0x4841d5866d070e 0x4860008231067e 0x4840e5c3850001 0x1fc41e98bb28243) (w 0x34145c583b300f2 0x1efc1c183490e46 0x3454179882b1046 0x484129827f050a)) (q (w 0x2eac2e585271466 0x266401482350002 0xa1468a82f316f6 0x172c2938a3304fe) (w 0x409082351756 0xf4c03c8bb28463 0x2e2c1d98d050f3e 0xcec1a487990e2a))) (q (q (w 0x2dec17989990706 0x7343d48c790f62 0x28cc09082530462 0x45d585cb0a4e) (w 0x197432c823b046a 0x736018812104a6 0xca118cc851065 0x16fc6fe83b10816)) (q (w 0x197432c8b4310ae 0xa24129838318be 0x149c5848bc90062 0x9fc1428a1b0c62) (w 0x73411a80010242 0x8ec1ea82408477 0x97c09082530062 0x1964205423b839a))))) (q (q (q (q (w 0x317c01882530cba 0x73400081210512 0x146c19b890c8483 0x32041208033088a) (w 0x94c0e682310476 0xf3443540338242 0x4860198001118a 0x736019886b0001)) (q (w 0x16e415483510ca9 0x2cb431684bd091a 0x179c0fd851b0c56 0x38ac32a42318002) (w 0x12342dc8bd90f6e 0x146c3158b2d0c5a 0x48401882350462 0xcc58581cd0066))) (q (q (w 0xe541e183fa839b 0x19642be42318ad2 0x21ac2df83848477 0x146a120c0330002) (w 0xaa2090c2410242 0x2cb43158b33097a 0x8d453688650bce 0x9066bc8c3d081a)) (q (w 0x139427a869d1b75 0x306461e8d790482 0xd041a8834f0696 0xcc0188121063e) (w 0x21aa090c1cd0002 0xcc09082851552 0x19bc41640338002 0x2a4c5f941219066)))) (q (q (q (w 0x419e833b1706 0x9063378810839b 0x97e09083d7171e 0x2bc12a810304c9) (w 0x99645f81fc84ab 0x99403e88bf0069 0x1f40fe426592fa 0x271c2db407d806a)) (q (w 0x131425984c10a56 0x161c358833b050e 0x62c5c18bf30706 0x1334187427f8002) (w 0x10fa19bc6590cae 0x7b60f68ddb156a 0x38a1a9c13d061d 0xdb2071c6ed11ae))) (q (q (w 0xe0a1b3c6d71846 0x416681cb03da 0x1e7a0f6c033046a 0x1b5412e88bf0d4a) (w 0x1ea43d58799059a 0x40f683410066 0x12cc31582a884bb 0x41a88341098a)) (q (w 0x9946824351917e 0xd443a38ceb0e6e 0x7b41a08033046a 0xc46c542658002) (w 0x18a400f825d063e 0x19641b3425d83da 0x7b41a080330062 0xb34132825d0002)))))))) (q (q (q (q (q (q (w 0x4f4315892e83db 0xa5c0188ca1061e 0x8140e8862d1952 0x704541803303da) (w 0x7442e581ed0002 0xa5c28f833684bb 0x13ec654892f12aa 0xc411a862d0c56)) (q (w 0x172c29388f9040a 0xcc0f68a5703a2 0xd2c57a41ed84ba 0x1f0a12ec001069e) (w 0x60c41c8b5f0d92 0x19bc53687c884cb 0xd3419e8cab04ca 0xba41c28bf3063e))) (q (q (w 0x214c018800111a6 0x99601981ed0242 0x1e40418a2107b9 0x196442680351a0a) (w 0x7b409080310cba 0x20e13282530066 0x734166cb830705 0x8f20e6c00104fa)) (q (w 0x1f2403ec1cd00fa 0x7b401886590106 0x99412981830066 0x20c03e87c2839b) (w 0xc432c81cd0cde 0x94c0c1803303da 0x1464141407d84ca 0x19741c382530612)))) (q (q (q (w 0xcc0f688530062 0x22ac1ee40838002 0x94c115889f03ba 0x2e0c1a68309070a) (w 0xc4000865d0106 0x20e01981ed10a6 0xc432e82531b41 0x149c55c8cae839b)) (q (w 0x72c19e82a90c5e 0x28dc1d28081039a 0x290428d84b30c4a 0x2a403e81fd046a) (w 0x442982fb0106 0x73601981ed1706 0x271c12a8d290551 0x130428c8a450162))) (q (q (w 0x214c11a86570966 0xcf411ec03303da 0x20c054807d03fa 0x2e0c000885305f6) (w 0x9560e6803303da 0x2a403e823d03f9 0x20c42982fb039a 0x8f600081ed0066)) (q (w 0x2a8c42b8caf07b9 0x6ec25985190c4a 0x5c40ab8c9d02b6 0x73412a89ef047a) (w 0x8d40008b8305e6 0x7b403e81fd10a6 0xa520b8c0a90066 0x1f40fe84c5062e))))) (q (q (q (q (w 0x274c041838306b2 0x8d40b885870382 0x214c25980010152 0x2aaa0e6c03303da) (w 0x146452281cd008a 0x7c457688530966 0x20c1c18359070e 0x5c42c381c113a6)) (q (w 0x405482350066 0xcc42984c103da 0x28dc0e6408383da 0x7b442980830a36) (w 0x27cc13f40838066 0xc411a865d0cb2 0x94c429807d03fa 0xcc0008b83070e))) (q (q (w 0x5940c5417183da 0xecc40841cd945a 0x8ec2d688390f86 0x97c0e680791b42) (w 0x114422389c707ba 0xbec11780671426 0x274c69e827d1b6e 0x484018865d02e2)) (q (w 0x36746558001050e 0x1f40fe8083006a 0x263c0f6803310a6 0x214c0008083006a) (w 0x1f22018c03303da 0x205a019c7c30cde 0x10dc1ce40678482 0x2c2418189d280fb)))) (q (q (q (w 0x1c2433987048107 0x7b64b4838682e3 0x291a117c285178d 0xf4c1eb88dd03ba) (w 0x134c32e803101f6 0x13942828ca1027a 0xe0c15f8be917fa 0x32a4135827115ea)) (q (w 0x18ac49788f90c5a 0xc407d81cb04f2 0x344211dc0010cba 0x8ec49c80fd1b06) (w 0x18b46548629003e 0x81457a8daf02e2 0x72c13c827104d6 0x432e803101f6))) (q (q (w 0x80e1018d0e82e3 0x8162598b710161 0x211dc1b70495 0x197401880fb11da) (w 0x18ac08182b2847b 0x2bcc5d484b30162 0xe0c31482f3003e 0x3ec66f8c71047a)) (q (w 0x40b8865d0062 0x12cc62c83c882e3 0x189c6688c37117e 0xdf432786490a36) (w 0x9e4138857f04ba 0xd3c32e803101f6 0x8f600081710696 0x197401888fb01f5)))))) (q (q (q (q (w 0x40b8834b069e 0x95647a83868483 0x3ec12081710682 0x8f4000865d0062) (w 0x214c13c825482e3 0x432e803101f6 0x198c45c423d82e2 0x2f1c08e4241870a)) (q (w 0xc407d885304f2 0x4760b880010cba 0x4740fa81eb1979 0x214c0008279047a) (w 0x197401880fb02e2 0x9e44698082823b 0xc407d817110a6 0x20e08e80010cba))) (q (q (w 0x234c5848af916c1 0x214c00082790106 0x197401880fb02e2 0x4762628083823a) (w 0x9e413b807d0069 0x432e803101f6 0x97c5e9407d82e2 0x138a11ec1710996)) (q (w 0x146c0c483f701aa 0x8f403389c702b2 0x28c62b83dd00fa 0x2fcc260899500f2) (w 0x3ec13c827104d6 0x5c4000865d0062 0xac128423d8106 0x12cc11e818d0a56)))) (q (q (q (w 0xc407d827903fa 0x20c0b880010cba 0x195c4e8402b823a 0x92c0b8865d015e) (w 0xb5c25980b10206 0x3ec4a480af070e 0x5c4000865d0062 0x476015811d0106)) (q (w 0x11fc5f087530db9 0x411ec387070a 0x3ec08e802b0106 0x8f2015c65d0062) (w 0x197401880fb04f2 0x1cf208ec0830002 0xe1c26382d70406 0x197401880fb0cae))) (q (w 0x2bc01580830002 0x20a11ec171023a 0x9ac5f98b83196e 0x8f4138811d02e2) (w 0x197401880fb0002 0x4ab 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1572993),(1,698902533322591721500543180241388787850634619462269124614),(2,14362001441),(3,7084252335878412132379),(6,98967590600839),(8,98967590600843),(9,98967590600851),(10,657604719695413264),(11,1531967),(13,164713615011443249617939263883297801052177),(14,118209916428351),(15,1982578),(16,16980353177),(17,8855279415932480438384),(20,106115422945461),(21,11409563678),(24,1056815),(25,1135039059976003642),(26,1135039057157431312),(27,113809722318983),(28,7711446172624418381967),(30,524949448326762068645235622033),(33,132505983910089),(34,127558852501670),(35,170158797597620394066337302841755204534289),(36,7600923335263932358715),(39,111611974221965),(42,909366),(46,936862535705043083),(47,14228791441),(48,1094496220117393614),(49,9335169526511208890573),(50,6899870500373311791134),(51,1135039062123487322),(52,7600923335266616598556),(54,1139542659737821329),(57,932332544376094855),(59,16175046832),(61,8389353535),(62,97315436765263),(65,2031745),(66,869298643206906003),(67,1349348909589096857882681025443643410027397137),(70,121509457936414),(71,7674777890842552492063),(87,138554572283958),(88,1753174),(89,1085494517749522601),(90,14429650968),(92,63173310847859545213141137),(93,136904768463029),(96,391236204690501154117192523804),(101,14362820694),(107,702645114417717281),(111,76171477310785264599040050),(112,138553096355955),(113,76471420991075228485869596),(117,113811198779537),(118,1117010363922890814),(121,837766299459616934),(122,96768768565387),(124,136355683942519),(125,11677450286),(127,517963990765395993),(128,6862891440529069260833),(132,7932964726946336424000),(135,13960282269),(139,117658348617879),(141,981871587903594566),(142,16174628993),(144,138554572284010),(145,3209877601057645953032),(146,7600923336368410181665),(147,9335169459979681013789),(149,1094496219916017870),(150,7637758287067730985106),(157,8892195420977785741343),(159,563016481794580584),(160,83570467921944),(162,48060594305462168882036760),(170,707150362641645626),(181,15436726383),(182,968361341394960408),(184,2072705),(185,508950193299922958),(186,16174522521),(188,136347428249630),(190,8597178146578054185105),(199,6899870504772298784910),(213,486447589735653418),(214,37783396502000237560561704),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,752164363649351735),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,1085494517279613073),(228,1532018),(229,12617908353),(230,8043618173089699971210),(231,10847144907794660253702),(232,2072690),(233,14429692049),(236,9298244507665081622662),(237,126455112851590),(238,14228791503),(241,16643973226),(242,138554572284005),(246,7121235909212182601750),(249,1121529913448865973),(251,309518259229280469214449319953),(253,16980517079),(254,1135039058096955422),(255,864770300876505137),(256,7121006224534896607312),(257,83566574952471),(258,136896915922966),(259,1438543722775463216302242200692544242888974353),(260,1794162),(262,1085463729074856075),(264,8892371099301170503857),(265,102266259734699),(266,95669055742090),(267,102266125508746),(268,33249408052505628006146065),(269,927820691699654671),(270,59927343505434),(271,136352327991353),(272,106115490021547),(278,1121528813870252205),(279,132504104542361),(280,74962293196215708481609896),(281,14698545309),(283,38219726835336763110071001809206763552),(285,53199193189144644561600567),(286,11812552833),(287,7121235893818751336479),(288,9298244486775233183919),(298,15570649217),(299,8043465026508482084886),(301,316950433084579427643176747034),(305,16980517017),(307,123616834470152191827386402),(310,1040427732599685255),(313,10268844125),(320,571996609764109536384212213782),(323,16711909521),(330,64685132191654785854931088),(332,118205486391326),(333,2312442300355490579888528234397714),(335,106115355795602),(336,133053390684339),(337,133052988022930),(339,7986405406),(341,12550332471),(342,1085470326278955150),(343,70376663924795),(344,9187433408596657971340),(348,139103657762927),(353,639039),(357,16979517495),(358,9298239983175672889473),(365,2040021),(372,136902151110825),(374,981898531509198990),(375,118208171581587),(378,4464404833902378016800),(379,576525630670618671),(382,1121498023584948377),(384,136352328261784),(386,136351858401432),(388,16711811229),(389,136905372704925),(390,8043708243427744768027),(391,32438948806682),(393,119859653066815),(404,576525631073640510),(408,14832697501),(412,136902151200949),(419,132506722214096),(425,409860005039521821),(427,12416393279),(429,563014831989858363),(431,12885418031),(432,292766964349403167),(433,516155),(434,1067455378080784550),(437,4353683833213707083798),(441,76473745654671269990891708),(442,2596457949340253365232576533856312),(447,138551351017535),(456,112712559599764),(465,1121528813870227632),(467,995409880750973070),(472,8523413693780991525032),(473,562999986166915101),(476,16174932144),(478,14765203601),(479,8560329705974331482318),(482,1121528813870252208),(485,1035941172583776318),(488,128108541042822),(493,921064870356481043704182112306),(494,1135039061318180942),(496,1080969475833340048),(497,986403780873633931),(499,130305953980587),(501,4612231018861204095058),(503,495454789460271181),(505,539799891323714469535376998460),(506,711654513233231905),(519,4722659249284775665693),(520,1080990362997014590),(521,8855279414832968810608),(523,495439944778072134),(525,72845418493619925284438038),(526,495439394686681102),(527,16108011631),(528,76171477090079192420417688),(529,75264524642109966758838415),(531,927827292595249180),(532,70376663924798),(537,123314603015258981840576578),(538,9297667978736748118064),(541,132505379938511),(542,116562259992721),(544,1135039611141693582),(545,131953878491194),(550,74959230563730791508213790),(551,4243043903368260198426),(555,74962256217145972794523792),(557,810744151738220686),(561,72846488431801645016768544),(566,8855121781696299016225),(569,2039894),(571,65894353330339971014918343),(572,9187347846801344815276),(573,968382784086392978),(575,136905372475561),(576,1035930176594927674),(584,113810125037703),(586,9297861607130701094938),(588,14765686929),(589,64877025181718),(590,64877025083414),(591,531472590289027094),(595,20771641885501191638727450233615540258),(607,16711778457),(615,138553096478876),(616,50583642456090),(617,50583642390554),(618,16711082039),(619,562985691509030944),(621,1382809557453466362643725646629494470992003106),(622,120410953343179),(624,927844335696650318),(629,4243043903368260165654),(636,121510733349021),(637,1044962122310992040),(639,8486484172436359430303),(643,9335151509361906786461),(644,702640713820807199),(646,1035941726299480203),(648,118208171483271),(649,8043645194137707954209),(650,139103656788026),(651,8523391177432659263695),(657,614088687458253926528391045258),(658,1884387),(659,1982691),(660,15906513073),(661,963857741633405062),(665,292766964819157017),(668,16711909583),(669,517972787932479526),(678,9335169500119573962904),(679,9150422831807535112344),(680,16107036751),(682,64986662602727998372716577),(683,9150422798818159280241),(686,76171219011296498371879079),(688,1121523314097250473),(690,1121528812326477993),(693,9150666051479267647654),(696,139104932995265),(698,927847084273958974),(706,7121258451406152687760),(707,8855306451275415355536),(708,102262970736703),(712,1085466478256726191),(725,74959156763271189135605788),(727,3947959048583220944910),(730,12885426239),(731,981886983818403975),(734,562985691509096496),(736,8043645190834743615543),(745,4353954082180255375410),(746,614084150665624593343284109374),(748,73450766959786103318110367),(752,38689869460740280534294590),(755,16175038609),(756,132506722214088),(761,64877025058838),(764,136355885498548),(765,138554908754100),(766,563012083009585200),(771,864777999537848353),(774,8043645194136902647841),(778,1121528813870309552),(785,981886976972283931),(802,73148055794948284627812378),(803,8855148809891133005857),(805,8855301933380123099169),(813,76168082564871418391527452),(816,113262583472192),(818,119860592762970),(820,4243165518152532975647),(821,113808044376174),(824,9187564043223227007144),(826,409872651033993247),(827,508942495779119121),(828,864778000343957537),(829,569518312424582741827056156806),(830,14315123789751604543522),(831,9298028306845622304814),(832,517963990765592607),(833,15089887040847405711394),(834,105561035989039),(835,3350817),(836,981871590654828571),(837,126454038650904),(838,9150666051479267565703),(839,9298086840439994327101),(840,136355080093864),(841,9298280541963484004523),(842,3186983),(844,1121528264248836264),(845,1044962122311016622),(847,9150296712871999447073),(848,711649014735487006),(849,1671321),(852,15052993570294320398402),(853,1035908187906162799),(855,1121502422637977753),(856,136902151151773),(858,1080944184179867760),(859,113811332997265),(861,4722897966455654572094),(862,277331515939561726010775109666),(863,702641815480746012),(864,1116972981198831736),(866,80273610948714),(867,544971292731129894),(870,1035941176878686272),(872,414381198463688735),(873,1859771),(878,1035924683063902376),(888,684627416971264024),(894,6973711529761297465501),(903,114363102060679),(904,391843957598208031),(910,8855365002466603892790),(912,126458200014967),(920,47833453879327),(921,75264524642109967228846280),(927,1085495068377850032),(936,14430118033),(939,460561451427201758267407843357),(940,1117019164310954048),(941,4612231017210392829981),(942,132505044336838),(943,927821796849270862),(944,133055068405939),(945,516150),(946,16107815023),(947,981864992377716826),(948,4612203982418153283610),(950,3948067152569081397327),(952,1121528813870244013),(956,76171477306276165937881288),(957,1135006073687965820),(961,562999986703556637),(962,995409880751382726),(965,1139525068826968235),(966,932341341542989959),(967,1040455770549117063),(968,13892968593),(969,132505043935377),(970,1134992875118633051),(976,64878568546366),(988,576525631073640507),(990,118210050646163),(1014,16979796113),(1023,85769491177500),(1024,15436791927),(1030,14765645977),(1033,8892267506061763010702),(1056,1080969473349263407),(1057,131956832059503),(1058,1035906536960811024),(1059,1810641),(1060,113813011112078),(1061,16174211127),(1063,4722659247634904195089),(1064,16175038669),(1066,136902151102633),(1068,62871669594184056575180936),(1069,9150666051479267770566),(1070,106114617516185),(1071,116562125701262),(1072,91819892392071),(1073,4169256928722756689952),(1074,810742502202261534),(1075,12482781247),(1076,1080983764786307162),(1078,16644751479),(1079,1121528813870358728),(1080,16644882551),(1081,106115490029747),(1082,7637848342013284106256),(1083,2312442299146564760276648040136722),(1084,12483674158),(1085,4353954082181329248338),(1086,9150679559528296947890),(1087,4353823445353052389407),(1088,563016481123033141),(1089,132506722082992),(1091,12886327342),(1092,596749969572003694444901466168),(1093,8523364152535823220878),(1094,995401079087382592),(1095,1121528814205984944),(1096,1040449725315334286),(1098,96768768458791),(1099,118208171548814),(1100,118208171557017),(1101,113811198828698),(1102,8892371094903123992752),(1104,35667554839643913395298335),(1105,6973711525362110013470),(1106,8523233528353272463529),(1107,136349911801884),(1108,1040445325121503367),(1111,4722659247085215539225),(1112,1134987379708313724),(1113,864771402066083904),(1114,837749804301860922),(1115,74961038556363733322481784),(1117,136352327647296),(1118,1040449725382910154),(1119,16980582607),(1120,4243165518152532975645),(1121,16980238489),(1122,16980353224),(1123,842269348727054478),(1124,4464503914743111925791),(1125,1121524407836917814),(1127,16711917725),(1128,1117005970171084857),(1129,12953493680),(1130,44131105699797613446176793),(1132,515043509754858294182025461899),(1133,4722659249284775673885),(1136,15436013623),(1137,136353267245134),(1138,117660630048832),(1139,117658348347422),(1140,80273610948662),(1141,106114617548957),(1142,139101174358189),(1144,13960339598),(1145,121510733381832),(1146,102266997956777),(1147,113812004135051),(1149,810744701695393960),(1151,74959230694365417607274512),(1152,86869405491230),(1153,1253495),(1154,118208171270199),(1155,1080977170870689822),(1156,96217939001483),(1157,851283146326794409),(1158,121509995208846),(1159,102815008759955),(1160,7084265876919165763648),(1161,842260551895662682),(1162,788217356300238987),(1163,12886327359),(1164,10671284279),(1165,864776897475911711),(1166,1761484),(1167,932341340804694166),(1168,1117025761380720704),(1169,136352327721024),(1170,1085473625686343855),(1171,120410952949907),(1172,4058639521273291726862),(1173,1116998273186873401),(1174,7600761162795520892959),(1176,139104932995293),(1177,70376663924767),(1179,9298028305192797995054),(1181,8486430085806295597103),(1182,842259997576028190),(1184,968361341193633816),(1185,113813212225695),(1186,132504104575133),(1187,139104395731117),(1188,1135039057694302232),(1189,66498742345067553988214924),(1190,954877484105007302),(1191,13893214406),(1192,118211594018951),(1195,131951999442974),(1196,66497856887841766803456140),(1197,105563720433774),(1198,113260301770782),(1199,1135009371148263485),(1200,4685796229607872440474244247380110),(1201,864793938631483456),(1202,1134992875118403645),(1203,1572927),(1205,16980353239),(1206,4722659247634971361311),(1207,6862977012776253407290),(1208,932341891634380939),(1209,932347939015483531),(1210,113813010768017),(1211,16107036775),(1213,16107552879),(1215,36574359866791184122036249),(1216,1040445877024710791),(1218,16711803037),(1219,12953452605),(1221,1135039612819210412),(1224,7084337941660231131200),(1225,7084382987553988771984),(1226,2040012),(1227,4612231017210325770269),(1229,132498466873425),(1231,117658348617751),(1232,9298010295746184970396),(1234,4612194985665601798224),(1235,4722929492202868924445),(1236,1116998270905163831),(1237,58337533795945429102469178),(1238,1116998823077904536),(1239,563016481592983602),(1241,118208171458695),(1242,9298275992726473170974),(1243,1116998267818156087),(1244,563016481593065532),(1245,563012083009683516),(1246,75264524651096822968082605),(1248,16174973137),(1249,1121528813870080169),(1250,508942496047685664),(1251,14832853192),(1253,102266461053066),(1254,87421510361227),(1255,433330398336668531378723717152),(1258,9187564043226314358990),(1259,16980246733),(1262,14698094737),(1263,1135039612752101545),(1264,14832853207),(1265,4722929497701433958479),(1266,113810125013127),(1268,544971292731113504),(1269,1085494515534741673),(1270,69823804979453882774446230),(1271,136902151209131),(1272,1116998271307816990),(1276,36574359754197344811474969),(1277,842269349196734606),(1278,391858252256043039),(1279,5571448169104933314598),(1280,103915594293390),(1281,96218677321870),(1283,1121528813870399654),(1284,136349642924089),(1285,16175030425),(1286,113813212414094),(1287,864790096045736000),(1290,6899875013319594303622),(1294,1085494518957547718),(1295,990912328840593562),(1296,13892722830),(1297,136353804820632),(1298,1040455773166362759),(1300,113811198828691),(1301,7600900817820719300686),(1303,1040449725315760270),(1305,9298280541963484414126),(1306,842269349062525062),(1307,16711819471),(1308,7084252354570109820987),(1309,8892118868581690892434),(1310,1089941485950525502),(1311,113259899117592),(1312,1802441),(1314,14832722120),(1315,936862535503962271),(1317,9298276038911934242894),(1319,16644980855),(1320,136353267253359),(1321,87421711663243),(1322,864786796167815192),(1324,47834259185695),(1325,138552290541679),(1327,16108036281),(1329,563016481593212990),(1330,13826056343),(1331,4612095881731566354463),(1332,14765629585),(1333,576527280475324478),(1334,270248416054075421),(1335,4464404833902378024992),(1336,138554371711148),(1337,1085497268139204777),(1338,563012083009732682),(1339,76171182000697714988892191),(1340,596749967542816779550492721177),(1341,576521231281930295),(1343,105561036013615),(1344,8523206506205483950226),(1346,914299449940336669),(1347,1040449725517127830),(1348,114363102093451),(1349,98967590625448),(1350,936862535235395729),(1351,120407194837134),(1352,136905372786861),(1354,36574359866792833389576223),(1355,56630687817750),(1356,1121512865984528438),(1357,6936818043812565958802),(1358,414381199000559645),(1359,1121523315976298665),(1360,7600554004360494235662),(1362,106115221545105),(1363,16712081628),(1366,2596440601252749426262078562451478),(1367,531472589483401241),(1368,562985691509047338),(1369,316950432936937920507253448730),(1373,1040455772629491847),(1374,517946946456313882),(1375,576525630670594095),(1377,131957033328807),(1378,508950193568473105),(1379,4058644027621698166801),(1381,576525630670757950),(1382,1121502422503882887),(1383,1745104),(1385,4464621008333423632416),(1387,1121528813870055600),(1388,4464643520833666670617),(1389,4353683833214512390166),(1390,576525630670954558),(1391,13758603409),(1393,16980582608),(1394,113812742332555),(1395,981899081869263046),(1397,76169189333482645093826608),(1400,113810125045905),(1401,810742502202212376),(1403,16174817425),(1405,9298280541963484373200),(1408,14631461015),(1409,66498742214450520209424524),(1410,102815008792726),(1411,596758433233301061579059953696),(1413,16980517071),(1415,8523413690482456576143),(1416,1121528813803233487),(1417,38690238431651101231513651),(1419,132504104665263),(1420,792729753094414482),(1421,68727597850680),(1422,531472589483597849),(1423,132506990485703),(1424,563013732679901244),(1425,481935193277063238),(1426,10671472663),(1427,131955220668463),(1429,127008761258150),(1430,16175038676),(1432,4612231016109069262889),(1433,16175038679),(1434,1135039612752363721),(1435,16711868620),(1436,1121523315976560841),(1437,1044962122311319758),(1438,113813010899089),(1439,576523981604708414),(1440,517970588104056911),(1441,138554640228553),(1442,4722929494952654635056),(1443,869297544769167533),(1444,1044962122311327951),(1445,569518312424582741825109966982),(1446,1035945575999725770),(1448,864778000343892001),(1449,4353949547791886106646),(1451,1135039612819472587),(1452,9187564043225576104141),(1454,109409326522390),(1456,132505111371949),(1457,562982392370028573),(1458,9187564043226314367183),(1459,133055538421906),(1460,1040449725315375251),(1461,1117024664487215302),(1463,132506722099376),(1464,63228026216470),(1466,9150566962940408881304),(1467,842260551895662620),(1468,14765686991),(1469,16712081627),(1470,1117024664621293736),(1471,8043712770123626700938),(1472,9298280542513239957673),(1473,1135039059909247105),(1474,63227757641750),(1477,4612167953620597694493),(1478,96768767647783),(1479,1135026961186938955),(1480,13825335350),(1481,716158662817660982),(1482,1116971876787626000),(1483,1134992872366907446),(1485,9298140911128547868703),(1486,15637995687),(1487,292768064666468384),(1488,7449731126),(1489,1040455770481967273),(1491,391843957598109727),(1492,98967590600758),(1494,1085463729074946190),(1495,1139516820946280621),(1496,932356186829086859),(1497,132505044336782),(1498,102815008792718),(1499,16107036726),(1500,119861130453138),(1501,1035924132972314758),(1502,936862535235526815),(1503,837765749099577482),(1504,981898531508961418),(1505,842260551895662646),(1506,14765645969),(1507,106114684625049),(1508,106115490029721),(1509,106115020071065),(1510,4464630027628312977433),(1511,10537345169),(1512,106115221594269),(1514,869298643206905910),(1515,62871780211568413543907354),(1516,8043708259925788049435),(1518,783669770032766991),(1519,66498447057536491931697290),(1520,9187347845152077373612),(1521,96768768655499),(1522,9298280541963484111024),(1523,1049465168827113642),(1525,869291496851210408),(1526,869296444452053046),(1527,950307354829053983),(1528,7121294485151041167390),(1529,9298239976027773534337),(1530,133056410730662),(1531,571996609764109536384279568406),(1532,968388282986913931),(1533,4058765635257266298927),(1535,98416425255046),(1537,837765749099683982),(1538,4612194960923368357905),(1539,6161743979463571816470),(1540,788210208669253766),(1541,1646745),(1542,1121516718168596683),(1543,8043748777478558138458),(1544,1040455772025503878),(1545,9298140911678505844881),(1546,6936818043812565958807),(1547,4243246592293017018410),(1548,98967590600810),(1549,1040455773166624934),(1551,120407194738827),(1552,8523413693780991524998),(1554,1121528813870244016),(1555,8855419025868774957083),(1556,8523413693781327339694),(1557,127008760782983),(1558,117657945956491),(1560,13892821145),(1563,869293696008708231),(1567,132506722140336),(1568,837768498281513023),(1571,96217938968711),(1572,96217938993287),(1573,119859250413631),(1574,120407194804371),(1575,133603548201018),(1578,7084391984856363483200),(1580,8523413693231168536710),(1581,12886425663),(1582,74962256293718159898493070),(1584,127008760971335),(1586,96217939026059),(1588,12483674175),(1589,106114617548942),(1590,119858445107263),(1591,1135044011469701289),(1592,136902151209113),(1594,4612194984015260254237),(1596,1085473625149415478),(1597,869293696008462390),(1598,1139547611097522381),(1599,14765711567),(1603,981902372550991895),(1605,716156463526002742),(1606,614084151772451754113384202270),(1607,4612167953620597465117),(1608,4722911482202070376473),(1609,8523382168583599734931),(1610,563013731270271036),(1611,517963990765748250),(1612,8043483027159472398353),(1613,131957301805227),(1618,6863022060318875836588),(1619,96217938968721),(1621,1135039057962737692),(1624,869293696008708238),(1625,1116991675178483832),(1626,120408268595339),(1627,1121523863517593781),(1628,576527280139386935),(1629,1085481322938753183),(1631,4058770143805837008938),(1632,1294399),(1633,1085473625417834557),(1634,8892267494516890919078),(1635,7121294495597609738408),(1636,14832820381),(1637,4612203982418153299997),(1638,4612194984014454849553),(1640,98967590600871),(1642,9298249016208954138736),(1644,9150566931049000927325),(1646,927828394523099279),(1648,4612194984015327404061),(1649,7121285483450149871763),(1650,1117024661869035577),(1655,8043492048106246357014),(1657,8080516174183870578843),(1658,1117019165250486383),(1659,9187577554575019221164),(1660,810742502202146832),(1661,851249057170874460),(1662,927840490828922958),(1663,32989308600346),(1664,15435948079),(1666,481917598943272974),(1667,9187564043226314031272),(1668,8486484121854260568154),(1669,1425471),(1672,517946396499173398),(1675,66498447197157976588845200),(1677,517946396499173414),(1679,132505044082827),(1680,117657944973335),(1681,8080538682834816122944),(1682,1117025762320244814),(1685,105561036013632),(1686,9298023762556145303600),(1687,13825335343),(1688,1080990367291924544),(1689,14832345241),(1691,8486213926217247629345),(1692,106115489980561),(1699,932347937874485393),(1701,914281307998478367),(1702,96217939001489),(1703,16174940336),(1705,87421711687819),(1712,1121530463808970936),(1714,562985691509096480),(1720,1117005962520567865),(1723,6161892629037869097010),(1724,810742502202245148),(1725,4612230989720387510304),(1727,96768768688167),(1731,32989308665898),(1732,1080962878159519856),(1736,4243021385370123362333),(1737,4612203964823819771933),(1739,16711901391),(1742,16711393425),(1745,132506721984685),(1747,15436013683),(1748,136354072551514),(1750,138555109113975),(1753,126451824091242),(1754,136351925067834),(1755,106115422855313),(1756,136355548946544),(1757,981883686357368922),(1760,54408008319293133406470192),(1761,1117010365802012700),(1762,72846304009446391815987376),(1763,136355684073591),(1764,126456320352314),(1765,8117553796212875042955),(1767,9150666051479267893455),(1771,1135039612752240809),(1772,8744738590020196720838),(1774,72541305124040277894774815),(1777,576527280542244920),(1779,4612231018861271253048),(1782,130304208887976),(1783,1117010364996706320),(1785,83570333179928),(1787,4612194984014454841361),(1790,1117010369292337304),(1791,4612231017210325721117),(1795,9298276038362716045464),(1796,8043492068451037167649),(1799,8855148809893817745441),(1800,9150454359204419666040),(1802,16175038617),(1804,4169428079254035374094),(1806,138553901154415),(1807,126454307086364),(1808,126458467835994),(1809,9150233644879191466009),(1810,12953518141),(1811,869295894897729693),(1814,8375691108107611865245),(1815,1135039612752470235),(1817,136354878414967),(1818,9150427321111833264248),(1820,126456723005504),(1822,126454441304094),(1823,8043712753078981705863),(1826,4243016880121228550169),(1832,7637740263871517638790),(1833,56220880346193240149852190),(1843,132506655105243),(1844,1040448076048335047),(1845,1135039612752453840)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2574522 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe0c19d8b530065 0x2fcc5c180af0cae 0x3ec11e827104d6 0x12cc690865d0062) (w 0x20c0b8811d098a 0x86212ec0010056 0x48450683dd00fa 0x97400f862f00ce)) (q (w 0xd40158659132a 0x91c0b8811d04ee 0x8f432e803101f6 0x71c12a8001173a) (w 0x2e0c014407d8106 0x4740b8826b17e6 0x3ec000823d04e2 0x2c2014c65d0062))) (q (q (w 0x29dc0b48c1b0246 0x149c00c8577015a 0x1a5436181cf07b6 0xcac33e868309b6) (w 0x4dc6c98abd061e 0x79404186130cae 0x9ac5f982a504a6 0x94403c853104e2)) (q (w 0xa4019829700fa 0x25240cb80af003e 0x411e8277006a 0x47432e803101f6) (w 0x660d3802b02e2 0x9ac5f98b8317a1 0x8f4138811d02e2 0x197401880fb0002)))) (q (q (q (w 0xb540f0801880fb 0x31c414b865715b6 0x4dc0578abd063e 0xa4019807d1956) (w 0x5c408e801f0056 0x80c000865d0106 0x4dc55e831f18e2 0x20c00f80290066)) (q (w 0x47403e8cab015e 0x66000802b02e2 0x411e826b0599 0x47432e803101f6) (w 0x81c1ee402982e2 0xc7c536894f0352 0x48431880330052 0x25240588aaf0736))) (q (q (w 0x19c26284b3132a 0x20c32b80190c5e 0xd403e8cab03ca 0x3ec000823d04ee) (w 0x5c408e865d0062 0x1a640f940198056 0x5c41358bf30106 0x411e8271023a)) (q (w 0x6432e803101f6 0xcec6c880328033 0x9ac5f980af063e 0x7c015807d1956) (w 0x8f413881710032 0x197401880fb0002 0x9ac5c18383023a 0xc407d8001047a))))) (q (q (q (q (w 0x660b8811d0cba 0xe1c1c2822317c1 0x413c80190106 0xa632e803101f6) (w 0x732015c3870001 0x7f401ac18d185a 0xcec655803314da 0x640fc831f0692)) (q (w 0x5c404184c50002 0x2e0c11181ca80cf 0x640b880290056 0x272c65a81fc8053) (w 0xd240338cab14da 0x7e40198383063e 0x641388a8b048a 0x20c259826b1706))) (q (q (w 0xc407d802904f2 0xae0b880010cba 0x2a2c015833b13dd 0x64014827104d6) (w 0x401880fb0106 0x2d1460c40018cba 0xc7c19d877b1b12 0x4135827104a6)) (q (w 0x28c1d3889a8033 0x33342188cfd0a36 0x362467c8c190bfa 0xb45e040298ef6) (w 0x226c295818d02b6 0x18cc26784570146 0x641c1802905e6 0x94c138826b04ee)))) (q (q (q (w 0xa600080ec8033 0x405886311479 0x5c00c80fb164e 0x20c200cc11f02ce) (w 0x9e4015c8370652 0x184416981c70496 0x4b2018c0010f5e 0x38444924033980e)) (q (w 0xca441b406793d6 0xb5c418806700fb 0x43d786110062 0x1b0402c8bb08063) (w 0xc2033cb69075e 0xc603380b10636 0xc405081d7118d 0x167441840319982))) (q (q (w 0x103416184290107 0x3ac37440ad8002 0x1cac0c881930e12 0x14c471980ac815f) (w 0x325c1e9841a81db 0x165441b81c908be 0x21b408284291062 0x20a45b488090f5e)) (q (w 0x5843a6881501da 0x1034161813502ae 0xccc14d40ed8002 0xb7416c845f018e) (w 0x1f6416a849f06f2 0xe6c082836b0062 0x10bc3d7886d038e 0x2bc40a872b04a2)))))) (q (q (q (q (q (w 0x54404d80591012 0x1b04033874d02c6 0x1ddc40f88a91c6a 0x94c20682c3060e) (w 0x273a018c0011632 0x1f6418f840d0586 0x1e0a02cc0011c22 0x20fc40a8cd91626)) (q (w 0x71c16a862d0c66 0x7c37e824b0e56 0x1d341b0863104a6 0xb0c3d780590146) (w 0x38443ec831f081a 0x20c41440598002 0xb541378d7e80cf 0xb0c2148595106e))) (q (q (w 0xa746598001081a 0xc7414888310f5e 0x1034161803300b2 0x16418e82910f5e) (w 0x28471f878c8067 0x22a4056882880b3 0x2c6412380311776 0x942018c03301da)) (q (w 0x3b4018878d116e 0x11420840318066 0x7c413a840d0586 0xaa019c0010496) (w 0x91c0f5862d1316 0xb0c0df8a030066 0x19aa015c001081a 0x41401840338002)))) (q (q (q (w 0xebc1a18809015e 0xac5008bc11966 0x10ec6e240838c66 0x202438489ed095e) (w 0xc407b810501fa 0x1ba42ca819b106e 0x1ebc04180950066 0x3c0158e110fb2)) (q (w 0x18c429388310c66 0x2ba041c0ad1052 0x1f64018819b11fe 0x32cc4048b47020a) (w 0x2ffc06d829d150e 0x20a4041831d0f5e 0x3c005802b015a 0x2022018c18301da))) (q (q (w 0x9ac36e8a870e22 0xa743d78cb305fe 0x2c1488bff01b6 0xbfa041c2d7001e) (w 0x20c18e8e110576 0xc6076802b0062 0x3b4018889b0e99 0x16602c86c08063)) (q (w 0x11141e98a75106d 0x14ec1cd8bb1085a 0x20e04d88290a3e 0x150421685bf16f9) (w 0x17f42228836815b 0x1644b882530862 0x18b441f88310062 0x2d5c03e40af8c66))))) (q (q (q (q (w 0x2b45ce80af0856 0x25c412881c70106 0x20c429380590136 0x18cc318883f003e) (w 0xb0c01580310c5a 0x293a015c001081a 0xae01580318c62 0x205202cc0010851)) (q (w 0x18b4319883f00f6 0x20e018805880fb 0x1f60158cf500fa 0x1752056c00113c5) (w 0x20c43d781790c66 0x28c3fc8183002e 0x456540af8002 0x294400b8082818f))) (q (q (w 0x36e56e88288107 0x36a076c1050f5d 0x20c407688091836 0x924057874d002e) (w 0x149c01880830056 0x127a06dc0010c62 0x202440a845f18c2 0x20a400f86331836)) (q (w 0x149c41880310b3a 0x36c01582490c62 0x5c01884290106 0x255c4ad40318002) (w 0x934112804e81b7 0x2cf422386b7017e 0x19e2027cb51012a 0x13c3e540ed9206)))) (q (q (q (w 0x33042cd859901f6 0x1f54214804f8cf2 0x48600082ae823b 0x13c3ea87930cc1) (w 0x3b433c8b510242 0x3b625a88e6809f 0x65425a84c51b85 0x313a076c67901da)) (q (w 0x3b60768123809e 0x1d3c1398ce10e8d 0x1c3439c87490fda 0x1f2a09bcb510cf2) (w 0x2341de4169925a 0x191c3ff842882e3 0x4dc08e8001032a 0x47600080ed1982))) (q (q (w 0x19e45a88c0b02e1 0x9ec03480fa826f 0x1a8c20285c50d6e 0x330409b8195077a) (w 0x47422a80ed0cf2 0x96a034c12316a2 0x16243e440ed8002 0x1f4208ec3631896)) (q (w 0x1d3a091c6e10336 0x29ea09bc7391ca6 0x13c3d941718002 0x8ac114894a809f) (w 0x6042018d16834f 0x1b2a0d4c2bd0576 0x1bba0e5c6cf0332 0x72e0e581a30336))))))) (q (q (q (q (q (q (w 0x1c920e7c3271579 0x449941e19bfe 0xf9427c8dca83cb 0x81e00087b883fb) (w 0x24ea112cc751af1 0x465c423d8002 0x96e237801e84ab 0x7a12ec5ed003d)) (q (w 0x176c00f425f8bde 0x9ce2e585f684cb 0x7a13ec5cb0a4d 0x41bd427f8bae) (w 0xa6e2e582a28507 0x187a151c0010c39 0x430d42a98002 0xace233801e855f))) (q (q (w 0x11d215fc46b003d 0x431e42cd8b96 0xbee000864285b3 0x190217fc0010c7d) (w 0x172c15043298002 0xcae2f5801e8543 0x2482199c00106ed 0x44b643378b96)) (q (w 0xd3e2e585f88683 0x32421a8c0010d75 0x453543678002 0xdde2e58cd486db) (w 0x2e021bcc0011bc5 0x4556437b8b96 0xe562e585fa86fb 0x2afa1cec0011565)))) (q (q (q (w 0x422643a58002 0x3e62e580f8874f 0x34921d5c5cb1b8d 0x172c06f43ad8b96) (w 0xef600089a681bf 0x293a1e1c87d003d 0x18400f43c98b96 0xf562e58a4a80c3)) (q (w 0x22ba1ecc001167d 0x442743db8002 0xfb6000840e87bb 0x17821fbc00111b5) (w 0x7cc00f43f98002 0xfee2e58b6683e7 0x19121e5c0010795 0x444444058b96))) (q (q (w 0x103e2ec801e8817 0x1d821bac00106e9 0x417b44118b96 0x4ae095801e8003) (w 0x7a17bc5cb17e9 0x2e5436c401f80d2 0x1066051889080d3 0x15c413c8be51249)) (q (w 0x10a604e89b28837 0x2c0c7802f08f5 0x1ec1bf418f8226 0x2740c743138626) (w 0xd761ae85b4831f 0x90631682790481 0xdfe3d1807b0f61 0x1ef4474876504a9))))) (q (q (q (q (w 0x25c05180af002e 0x2be120818f0316 0x2ba217c60b00b1 0x1ec41940af8966) (w 0x18b4458443f901e 0x2f0c226c60b015a 0x39443af86c51226 0x2bc0ab818f02b6)) (q (w 0x369c02c40af8392 0x115e307805888a7 0x1b145e1844d0391 0x56c4898e510ebe) (w 0x31a226c18f02ae 0x39443af80af06ba 0x2be0c786c5031e 0x2ba22ec253173d))) (q (q (w 0x23a2057c2ab0f7a 0x2be0c780af0f7a 0x63e057844d1211 0x13b4197839d19fd) (w 0x51c48a42ab827a 0x113625a80b4873b 0x1edc230c59f0f81 0x3d44ff891488cf)) (q (w 0x182c1ae828304a6 0x346c08040f5838e 0x3d40c68c65021a 0x3d60e38097031e) (w 0x3d412880571211 0xb7c22640f5812e 0xb7c378836f01ea 0x4060868111144a)))) (q (q (q (w 0x40407a8d111169 0xdbc08880f7144a 0x6ac3cf40f5831e 0x2fe2226ca2f0203) (w 0x6ac127879f0a52 0x16040e0844d03b6 0xf62226c7a90012 0x1134058846b80aa)) (q (w 0x11363cc87a306c6 0x5ac3f88c170fe5 0x6ac684857a88df 0x1ec1b4893688eb) (w 0x245c636837f0702 0x18b4660801d031e 0x7e42c0847488f7 0x2f8c1e8898a88eb))) (q (q (w 0x1f421e8c00904f2 0x120441583d106b6 0x84c2c7857b0a3e 0x11d4319862b042e) (w 0x369c11381f90b02 0x16040fc846f02d6 0x18b421f825488eb 0x12cc41844818c66)) (q (w 0x11d40b587a90902 0x12145a08802890b 0x7e42378633101e 0x11be23a88230b02) (w 0x36cc23781210f81 0x1c92237c16b08ea 0xd4e4078c6506a6 0xd4c3a38143061d)))))) (q (q (q (q (q (w 0x84c3e087a9052e 0x203c11381f90c5a 0x28cc240883086a7 0x3ec697827d0f52) (w 0x3842c7843f041e 0xd4e237822706a6 0x29221fc0e902fd 0x93c62c80af14d2)) (q (w 0x9f42a185bb0f1e 0x18b42c9858f14e2 0xd4c1138215042e 0x1e5416c40af88de) (w 0x37b441885df087e 0x7540eb81af0d26 0x20cc20480af0486 0xc5453885930b1e))) (q (q (w 0x85c10a862d0636 0x89c2c0880f06a6 0xb5c66140af88de 0x1a4c4d7883086a7) (w 0x102614b883304f2 0xa5c2048ab10fa5 0x15c27184590f52 0x1f04538858f1066)) (q (w 0x18cc31582170426 0xf9c11381f9015e 0x90c34940af88de 0xd6c3e34409940e) (w 0xbfa1adc3c914a2 0x11d61b7892b064e 0xaba240c55d0a85 0xf241ad85df08ea)))) (q (q (q (w 0xd6c52d805886b7 0x4821adc3c910ce 0xbfa23ac7c914b6 0x1621a9c2af06a6) (w 0xa5c4d744858792 0x12142cf8a510f3e 0x1ecc2ef8352891b 0xd4e1e4848d0f8e)) (q (w 0x11d41a9818b1981 0xf24240854b06b6 0x163c27184590812 0xf9c2c080e114e2) (w 0x15c057846f04fa 0xd4e113821300a6 0xd6e3db81ab0f75 0x249416b8d1b0899))) (q (q (w 0x84c02983e703f2 0xd4c326862b044e 0x1f3c0d587ca87cf 0x71c540835b07ce) (w 0x3c05781f90b02 0x84c23783530c56 0x16ec2a143e7844e 0xf24063436586ca)) (q (w 0x3c6078817e889b 0x11343cf8d711a35 0x16041f3886706b6 0xd4c31580af03f2) (w 0x84c13e8365038e 0xefa1f3c46f044e 0xf9c2ac83c5166e 0x9f42c583650486))))) (q (q (q (q (w 0xd4c113821308de 0xf6423c8c5a86cb 0x84c12184b30196 0x1d941a9864d044e) (w 0x12cc62c43bf86ca 0x11bc13e83bf07cf 0x741c043bf8012 0xedc2428cc118b6)) (q (w 0xefc62e885b0486 0xd943b28c9b0726 0x14c004846f04fa 0xd4c32682270426) (w 0x3ec697805886a7 0x7641e48c5908f6 0x24237827d1466 0x16a410783150c66))) (q (q (w 0x89c1a9862d0b1e 0x199c2d080fa83b3 0x3ec03d878886a7 0x1024242407b8f2e) (w 0x163c237827d042a 0x89c0ec82170c5a 0x177c4688de686cb 0xd9452d859f14a2)) (q (w 0x152c20483c9015e 0x11bc13e82150902 0x76410b862d0b1e 0x177c2054365844e) (w 0x2e3a1dbca5b14a2 0x18b415784e10bbe 0x6ac40a43bf8c66 0x15f41df87f90817)))) (q (q (q (w 0xd941c082d7076e 0x18cc05781f90b02 0x152c20483c90802 0x9f410a84810b76) (w 0x18b42c9858f08de 0x89c0ec8217062a 0x89c0ec8217002e 0x7661ad87c0815f)) (q (w 0x13b43ca81ab0e35 0x36a4090435b85f6 0x1621b2c6650f76 0x74408e86651b52) (w 0xede05781c90412 0x162080c1010f51 0x72410481d1023a 0x78c65f88e2877f))) (q (q (w 0xaa2237c3bf089b 0x16042a5846f0cbe 0x11be1db80af03f2 0x6ac3fd85bd0f95) (w 0x9e40ecc1d91a5a 0x1604237898b04a6 0x724109820903f2 0x2bc11381d10b1e)) (q (w 0x197c22643b7876e 0x23440d587d2889b 0xefe05783be8357 0x37b452d834906b5) (w 0xc7c1e880b3077e 0x40417081ab124a 0x163c10981f90b02 0x89c2c98401042e)))))))) (q (q (q (q (q (q (q (w 0xedc16b81c903a2 0x7e42c0844d015e 0x2bc0e4820906ca 0x1fe420588308167) (w 0x8240fc85810166 0x2ec4ac40b3815e 0x2002080c5591ac2 0x1c5408081ab8966)) (q (w 0x1ec43d4879f1716 0x13402b8a711096 0x15946f6825d042e 0x164c20081c90426) (w 0x89c0e8858f0166 0x12cc065404d815e 0x1343cc81018c22 0x13605780b30392))) (q (q (w 0x33dc12982d703b1 0x10242ac86931ac2 0x84c2b28ded04ba 0x163c05985930802) (w 0x72410481d1044e 0xf2c2c081f9015e 0x7440e4811d009a 0x162026c0af0412)) (q (w 0x19943d180b39096 0x7442c7811d009a 0x89c05781c90412 0x29c44288592809b) (w 0x4f422740af844e 0x85c68f804c83b3 0x2be11380af0c5a 0x326c2c784010f15)))) (q (q (q (w 0x136113804d015e 0x742057c869101d 0x1eec1b180af085e 0x18ac3d1862b0c5a) (w 0x89e20f80588427 0x16200ec01d1981 0xd963b1835b80aa 0x2c21dbc97b00b1)) (q (w 0x160417f43bf87b2 0x12cc1e4836487a3 0x2c43b1846a8803 0x18cc3cc44018802) (w 0x240c02c440b865e 0xe642018b02889b 0x30b401c8bde88d7 0x11ac1cb84ab091e))) (q (q (w 0x290428d818b0312 0x74201cc14b09ee 0x154226446f8802 0x82427687a288eb) (w 0x10c43d587a90402 0x1ec428d8b2d0802 0x11e638a839708de 0x12ac23dc86d06c9)) (q (w 0x1bd2143c2870932 0xa1c36a819d0d46 0x30a143c4790e2a 0x129a061c3870262) (w 0xc7c19485e30866 0x1eac1528bc90efa 0x94c1448c7b04ee 0x101c26287af0186))))) (q (q (q (q (w 0x1a1c3cf86a307fe 0x47c4ee81a51826 0x1ec43ce87550f4a 0xa1c272836f08de) (w 0x1252054c0a90306 0x643be8799027a 0x1e8c37a828904ee 0x13cc609840100c2)) (q (w 0x1c54054846f050e 0x6417482b08033 0x304c20080611446 0x11bc1cb84f3080e) (w 0x265400cc0a9050e 0x26e409580288187 0x2b3c22a87ab0b32 0x11bc3d887630a16))) (q (q (w 0xc7c00c828709ca 0x1e7c06187af070a 0x13c4228803c823f 0x304c08f403d938e) (w 0x30c1828303007a 0xa1c237838711a6 0x129a01ec0190152 0x142c23e8acf0862)) (q (w 0x11bc3d8879d0eaa 0x1eac1298019050e 0x1df463d82a50512 0xf63d7803d04ee) (w 0x1ebc20589b90411 0x139401e846f0f62 0x644ca8715050e 0x1bd43b184748033)))) (q (q (q (w 0x6436a819d007b 0x11d437a40198e2a 0x1c5400c87350322 0x67c01e40198ec6) (w 0x6638a80190f36 0x1bc351403d979e 0x30e6fb87a88153 0x5d440687ab0f3e)) (q (w 0xe0c5ea885d0efa 0x1b5400c846f0f62 0x1c4351411f807a 0x47c5f6834d0302) (w 0x17f43d4411f8032 0x146c3d5843104d2 0x1ec408f879b02ea 0xf436a801908de))) (q (q (w 0xe0a08fc0191a66 0x62408f816f025e 0x1ea2095c0191916 0x4ac3cd82591a0a) (w 0x322c0c481490f32 0x1b54624877d0102 0x394474879f007a 0x622040c019023e)) (q (w 0x6404081470252 0x30c3be4081823e 0xe0c5ea885d0187 0x181c0ba87ab025e) (w 0x11bc3d8879f0102 0x6408f803d0daa 0x47c0778b78807b 0x64699803d0032)))))) (q (q (q (q (q (w 0x74c6ce847a807b 0x1e62077c0190103 0x1ec42de811f8392 0x3324014412988de) (w 0x4ae02a80190ec6 0x11bc3d882010f51 0x4bc53987aa825f 0x11bc3d882fb0b02)) (q (w 0xa2097c51b0862 0x4ac02a87631666 0x641c28bd505d2 0x1bd436a81a30f36) (w 0x22040434131807a 0x1ea42c189a50bfa 0x1e9409784e909ce 0x1e6c02a879d0eaa))) (q (q (w 0x6401c87a30346 0x1ebc0ef846f0f62 0x65c39a851b0862 0x4c43d5803d0dea) (w 0x7d417487990256 0xe1c18f8bd5067e 0x1b540d1879b070a 0x21e00c803d0dea)) (q (w 0x3412095c46f0869 0x1df43d4812b0156 0x2f5419f82710f32 0x1eac1298019135a) (w 0x68c3cd808718f2 0xf437a80ef0daa 0x2ea413880c28157 0x12ec19881a71532)))) (q (q (q (w 0x31e43d580ab0982 0x1b540d1879b010e 0x6423787b101de 0x162043c03d0dea) (w 0xd241c240ab8b36 0x3be436835a8187 0x2f4415e8391123a 0x643b183490d62)) (q (w 0x87c094412b810e 0x1e6c0d186d51b3a 0x1bd400c82530256 0x3ba094c401007a) (w 0x68c36a81d31b3a 0x1bd400c87630f36 0x6409480c3007a 0x8243d14019810e))) (q (q (w 0x21e6648c7e807b 0xce02a803310da 0x11aa061ccdd0229 0x2544061810f030a) (w 0x44c5c9818a8187 0x1ea43d182190e6a 0x30c28d84310412 0x1e7c04086d50952)) (q (w 0x332420080550066 0x30e43684ab0962 0x1ea41eb8675023d 0x1e8c22c80330f3e) (w 0x21b420080c304b6 0x10c403c8aa081df 0x3bc39a810f031a 0x30c12d8b010f46))))) (q (q (q (q (w 0x12c420080550066 0x15420e40c390da 0x1e7c1eb80c30736 0x2e4c0c340ef8066) (w 0x1fe03c807f0e6a 0x10043d480ef0079 0x30c1da84a500fe 0xcc3cf886d10e2)) (q (w 0xf61b280810daa 0x1fe43683c900c1 0x1d8c02a844d0079 0x30dc56683868187) (w 0x1e6c3be86b111d6 0x1e643d48c051bee 0x2c0c00c8b930292 0x2a643d581d10f62))) (q (q (w 0x12ec423844b0806 0x20436a84c5132a 0x30e20080c30612 0x114c077c59d0f51) (w 0x1c7208fc7a70ec6 0x1ec2094c54b0ab2 0x6426b412b83a2 0x1b54200812b04d2)) (q (w 0xc3d4412f8102 0x1d543d285610efa 0x252a001c7a70f3a 0xe0c1798ba900e2) (w 0xe6c1d0800317aa 0x12ec0588e1902e6 0x1d8c26284b3132a 0x4bc3cd86d50802)))) (q (q (q (w 0x30c39a80810436 0x125c56340038f3e 0x1640a180b109a2 0x139427b87a300c2) (w 0x26143cf84370006 0x1d8c39a87ab176e 0x1b543cc84010186 0xb5c1a040038102)) (q (w 0x9740f98d610f36 0x30fc12981e71752 0x232c25d8a910a8e 0x641cd839f0f4e) (w 0x1c605885a90e6a 0x2004193845d0745 0x1bd40e88aaf0f62 0x1d8c00c84c5132a))) (q (q (w 0x1e7c39a80710162 0x1e643cd80c30802 0x7cc63c40718006 0x1c8425d8559187e) (w 0x10043b1807100b2 0x1e7c2598ba10006 0x1c60198003930a 0xf600184b50079)) (q (w 0xf443680c70f51 0x1c43cf80030ec6 0x21c2001c4010392 0x119c02c403d8356) (w 0x1f64093872a80e3 0xf1c1a386548103 0x16342838355079a 0xe62061c1c3069e))))))) (q (q (q (q (q (q (w 0x211c24585010086 0x49e2a582a88087 0x10c32a82290b86 0x70c1a780c30102) (w 0x7444a382cb0b1a 0x251c13189a88087 0x24c455340438086 0x27041b940438086)) (q (w 0x163428286550be2 0x9bc683408186aa 0x30a097c1bf111e 0x2c7c50e40818102) (w 0x20604081d08187 0x1f02098c3a5110d 0x5be39287d307ee 0x4d4344889b0619))) (q (q (w 0x16455e859f06a6 0xd4c051804882e7 0xd740c580590b3e 0x7e4137823a8093) (w 0x4d41d2830f110e 0x5cc19280e30092 0x18b40b7835d0596 0x18ac0218081128e)) (q (w 0x251c10f81d1052e 0x170c29185748093 0x1ce4443826f041a 0x1f6437c89f9074a) (w 0xb2c2c682970092 0x74410f816f06ba 0x10c04089470c5a 0xb2c03840438c56)))) (q (q (q (w 0x18b4021894706ba 0x4c2021c2631616 0x7643e0404984de 0x18ac40787250fa6) (w 0x74431689470102 0x1884423865480e3 0x170c2e28043137a 0x251c16581310b1a)) (q (w 0x251c165804900e2 0x372402c404980e2 0x9f4021812f0092 0xb2c2c6862d03a2) (w 0x1b72021c94706ba 0x1f3a024c1bf0416 0x1a2455e4007800e 0x2061b1851480e3))) (q (q (w 0x38e20f8b0b02d5 0x4be3d3859d00b1 0x792098c35314fd 0x19a438b41738b36) (w 0x64412b41818e3e 0x1423782030302 0x247427a84e50c5a 0x1f4a0c0c5050a02)) (q (w 0x1f2a0c2c5b506a2 0x247407c8185151a 0x1b6402f89950782 0x1be4462888d033a) (w 0x13f433c86370e32 0x21620c2c5050a02 0x6966538091185a 0x2f4616804b030d))))) (q (q (q (q (w 0xd7c1ec418790b2 0x24438d87130b4e 0x12c0c541a78126 0xf620d5c859017a) (w 0x1bec52a86f30b4e 0x24c04881a7033e 0xf3c02f80050356 0x231448e80d70cf2)) (q (w 0x141427e8501030a 0x21e469783d8830b 0x143168d0b0126 0xf3c48e81a5030e) (w 0x13f428288c500be 0x67437f405f8a02 0x1b5a0c3c6df0e3e 0x674002862d1182))) (q (q (w 0x61c28084e5123a 0x189a0d2c50509ea 0xe0c39586510abe 0xae468882d705ca) (w 0x40c38b8363085e 0x23144b580050c5a 0x17c0c2846f034a 0x2a7437b41858a0a)) (q (w 0x1bb4002862d08be 0x17c0c38185016a 0x17e27a850509ca 0x2474002862d0ead) (w 0x140402f87410e1a 0x14140c084e509ea 0x606593805880bf 0x5ca010c02100bd)))) (q (q (q (w 0x169c695405f8c16 0x1e6c0c182a70f02 0x369a0b9c9111322 0x121c16641859852) (w 0x69e15b82a0834b 0xdfa0d5c0ad0d89 0x177c1b341df86d2 0x8660818b848403)) (q (w 0xb3210dc5df0545 0x75c51d423b8912 0x9b2006c00b001a 0x28c62c4257813a) (w 0x165402c425998ba 0x1b141eb875e84bb 0x4d40ab8913192e 0x9b65148c0884c7))) (q (q (w 0x9ca143c15b1211 0x9f455d4273872e 0x9b6051828704da 0x9f413181d712c1) (w 0x62c0c680b1050e 0x9e41c2428784da 0xa946eb8cc6854b 0x9f412c42a584f2)) (q (w 0x23ec04e837b03aa 0x370212cc33b054a 0x33f467c8d89086e 0x96412982710cfe) (w 0xa94048826d0676 0xe1212cc62d050e 0x27413e8c59048e 0x966136828704b2)))))) (q (q (q (q (q (w 0x274136827d18b1 0xa962a582ae850f 0x98c18e829d035d 0x2c41248097013a) (w 0xb4c5b885c0854f 0x6bc06e80f7020e 0x98c05d8129034a 0xb040588609038e)) (q (w 0x2ee15b86330626 0xbd2094c3f30fb5 0x1ec439686eb0342 0x1e542768426834b) (w 0x19944dc826394b6 0x20c02c831f14b6 0x1bf431983130176 0x2c43048cd1054e))) (q (q (w 0x24414381d5048e 0x18b4136809d012e 0x18cc189408384b2 0x199205dc3d9012f) (w 0x18242e7845f0c66 0x294452d85df0ada 0x294452d85df05fe 0x177c30482a2850f)) (q (w 0xa1c3d489b714a2 0x2c413680bb14b6 0x25e04b83be8177 0x2ed44b2859f0d1d) (w 0x9b405d80970cc2 0x20e31682590106 0x9f404b89d50ec9 0x964316826d0106)))) (q (q (q (w 0x25e319807a8107 0x1bda041c62d0106 0x2ee1b187c70402 0x22d2100cc4d12dd) (w 0x1f6a12cc15902ba 0xf12136c95f1472 0xc944e2428784f2 0xac627b880c854f)) (q (w 0x9b6136895f0f65 0x1d2439c89f110c5 0xae624381dc856f 0x130c28d89c71771) (w 0x1c3c25180d50232 0x149413242b98572 0xe4c1988b2c8583 0x32941c342d3872e))) (q (q (w 0xc264a2830591a6 0x11a186c2531999 0x11e27682ab0d12 0xc4e1c6838f07d5) (w 0x18140e4862d0fd6 0x309459187dc8653 0x1f8414382790862 0x72413e86331a0e)) (q (w 0x1fa42b88dd70712 0xd4c5fd42878652 0x1ed41c7838b10f2 0xd1e47583048653) (w 0x1cec1a7c1050be5 0xd6e13c83b886ab 0xca41ad80c70fb9 0xa1c3da83631096))))) (q (q (q (q (w 0xd742cf80b2850f 0x221a059c7dd050e 0x2d6459b41318262 0x181430887e90fbe) (w 0xc4e18987e886bb 0x1cec05182ad0105 0x2cc1ae8493069e 0xc4a156c2350392)) (q (w 0x1fac15687df16ca 0x9f4059835d0c5a 0xd7414381310392 0x28c59241318166) (w 0x17cc05981310652 0xd741aa80b306ba 0x13743ae42878166 0xe341c586750fc2))) (q (q (w 0x1f7c1d781310f6a 0x1cea156c0b3050e 0x1f7c1d782ad1976 0x2cc0988329050e) (w 0x13e40a7817a8167 0x2ce05987e48263 0x14dc20b899b0af1 0x16741c7838b0712)) (q (w 0x1f9405987e30c1e 0x1674161845682f7 0x5ec05987e30fca 0xd8c00b87b48167) (w 0x1642ca87e482f7 0x2ce0bd80b30fce 0x1fa430884b30fbd 0x93a059c0b30c0a)))) (q (q (q (w 0x211c45e417b84ea 0xebc255885e850f 0x2ce059879c855b 0x792189c4a108ed) (w 0x7540bd43298b2a 0xd3e20287cc82f7 0xd5608981111161 0x1d7c3508c0917b9)) (q (w 0x65c39c435d80f2 0xd7e0e586f90db2 0xe6c1d787310161 0xda6534891c86cb) (w 0x20e21b7c19f07ed 0x12b4445437383a2 0xe261ab8b1686ff 0x234c1c388f51881))) (q (q (w 0x153a1c5c279128e 0x9e4469838716f6 0x5c1c4838b023a 0x1ee0ef807a8713) (w 0x18b41c48c690c66 0x31020efc38918d2 0xe1c1a5838984e2 0xbfa1a5cbaf0706)) (q (w 0x160c25987c70bbe 0x77c3e1831f0f82 0xd8c319862b0f92 0x4721c5c01d0706) (w 0xe2c634801d0696 0x1ea1c6c62d003b 0x741c68cc1031e 0x9ac1c4401d8716))))))))) (q (q (q (q (q (q (q (q (w 0x23b4620407b98d2 0x18b403d8c6905d2 0x2ebc1ab830284d7 0x22940404389837e) (w 0x2f1c37b8103152e 0x1ec13583891882 0x18b43cc8c690162 0x234c135c363003a)) (q (w 0x1a34123852a8713 0xe24660827d0ad6 0x1bdc0818a970102 0x18b463480b10f32) (w 0xd2c0ef8363003a 0xd2a040c62d18d2 0xd2a1abcc6906ae 0x9ac1ab808105e6))) (q (q (w 0x2bac040c62d18d2 0xd8c3e182c3086e 0x9dc36b87c103be 0xd8c634838704a6) (w 0x20405d87c884d7 0xd8c3cc801d0162 0x1b7452f8b3a8177 0x1ec62083850446)) (q (w 0x9f405d82f305f2 0x77c63482c3081a 0x96200ec26b003a 0x47400e82011892) (w 0x204660836318d2 0x82408e401d802e 0x74200bc017003a 0x25a00bc017003a)))) (q (q (q (w 0x259a00ec18f0c5a 0x1ee1fc8017802e 0x162040c01706a1 0x5c0b84097802e) (w 0x47600b84528177 0x192a0b8c01705a1 0x12e46e741df979e 0x364c31588388403)) (q (w 0x1f0c393874904d7 0x1eac0ac8161029e 0x182c3d5414f8412 0x1bc0bb41598412) (w 0x5de00b83d880df 0x4cc01d81311bb9 0x3c5ff80cd0522 0x25a01dc7490016))) (q (q (w 0x4c60ac87f50aa2 0x132c10984b301bd 0x2ffc09882911926 0x37e104800b001e) (w 0xb0e3ea8ce50665 0x2541f08c0701e5 0x5c0e18749020a 0xf6c01d870485a3)) (q (w 0xb441268253051e 0x7040e182b5042e 0x1d243d581a70542 0x1f541d280fb123e) (w 0x2ffc148820902b2 0x20b43e1800b001e 0x37c402814f0262 0x5c26582131072))))) (q (q (q (q (w 0x69c43982a08077 0x60201dc2090076 0xe9441640df802e 0x5c07d87c302b2) (w 0x56424d88048303 0x247c3a4810508b2 0x11c440280d5029e 0x69e6038bbe81ab)) (q (w 0xeda06ac0d50f55 0x35600b80d502b2 0x247c05180f7034d 0x6040a78159001e) (w 0x5c10487c3052e 0x138c1ef84be834f 0x16420f8b3909f2 0x9f4688801719ca))) (q (q (w 0x13ac38242a18f86 0x8240ac80f70542 0x1f0c0a780d50faa 0x1c1416f8e4482b3) (w 0x1f540ac80dd01ca 0x69c3a487c30412 0x5660a780d50076 0x3f43e18d110411)) (q (w 0xec06e80e50e0a 0x69c3a4814f01aa 0x389c42a8d888543 0xa8416b82e5106e) (w 0x37407480e50e0a 0x56401d80d5029e 0x3034271403b8302 0xb9441b84b709f2)))) (q (q (q (w 0x53c06a8705022e 0x21206ac03b034e 0xb5c06a838310ba 0x3dc68881590302) (w 0xee3e182090076 0x1f0a042c41f012d 0x1d2401d872704d6 0x18cc3d58209034e)) (q (w 0x1d9404b403b8262 0x396514876481ab 0x25ea098c2df07b9 0xb7c1fb40e581ca) (w 0x56616f836e829f 0x39402c84b31b71 0x2ec4024181802e 0x3963d580e50302))) (q (q (w 0x18446dc84b31009 0x69e00b80590303 0x2fa135c01705e9 0x2a622386b70152) (w 0x32c44bf81f3106d 0x2f041a381c71586 0x21c4028017177e 0x65c51086e48543)) (q (w 0x60400782a0856b 0x724382876512f6 0x2252007c03b034e 0xb7c1a0836b04a6) (w 0x80c15a800f0faa 0x25ec3b281810e0a 0x3e0728749034e 0x3c40688471219)))))) (q (q (q (q (q (w 0x6a007c1a70eca 0x201458e897f0a6a 0x233c664801b906e 0x5c0cb840d02ce) (w 0x28dc48e801a8543 0x65c150851b0872 0x2543728c310e0a 0x1d94206897b001e)) (q (w 0x3943a48181034e 0x3e3d5801702ce 0x6e3e183270a65 0x1c120b3c32706e5) (w 0x1d220c0c19903be 0x117c3d580e514b2 0x201401d8811001e 0x31c41641a7896a))) (q (q (w 0x332428d84390fea 0x3c00b860b123a 0x3fc40241df8f56 0x3c01d881103be) (w 0x3943a481a70e0a 0x1f0c14b8170801f 0x2dc440840ff8c16 0x389467241a78076)) (q (w 0x1f0c07f8abd05ae 0x3c61386130c5a 0x77e07287490076 0x77c150c4b3106d) (w 0x20b20efc1a7100a 0xddc15042b58ade 0x13b426982b505b2 0x1c9c40881df1072)))) (q (q (q (w 0x3c613860b00b2 0x201407287490076 0x89a007c017034e 0x80a02cc0170c16) (w 0x3c0828805096a 0x1eac007c0e50e92 0x77e4eb891c834f 0xa0a113c0170585)) (q (w 0x5c5cf4283802e 0xad600b83328543 0xb52161c017059d 0x5c53742cf802e) (w 0xb5600b8a6285a3 0x1aa216cc017160d 0x5c1b640b38166 0xcce00b8a7885eb))) (q (q (w 0x2fda07dc01701f5 0x5c063434b802e 0xa0600b8280818f 0xf2a1a8c0170f41) (w 0x5c12a4357802e 0xd8e00b837484ab 0x21b5c0170b55 0x5c15b4001802e)) (q (w 0x2ae00b80aa856f 0x4ba11ec0170479 0x5c014412f802e 0x69600b81a48053) (w 0x10ba12ec01704b9 0x5c1ae436d802e 0x5e00b848486bb 0x2c721b7c1a10e4d))))) (q (q (q (q (w 0x184416743738c06 0x6a60e181a886eb 0xe92185c30b154d 0x180c19943778c16) (w 0xe2e1fd8a868713 0x25a09dc13b16a1 0xeac04b438d9a02 0x76e0df81da871f)) (q (w 0x3ae5a880eb0cf1 0x28bc00480571775 0x138a1cfc09b07ca 0x21244e381dd08ca) (w 0xe7c1f2809b0856 0xe864ab8096873f 0x2edc1d1c10516a5 0x2ecc4ab86090886))) (q (q (w 0x5740b183e5012e 0xe7c05882090c12 0x15c04d8251038e 0x255c0828bb6873f) (w 0x271c50f81dc876f 0xf941cf842b1092 0xd1c1ac439f8136 0xd6613b8d3911a6)) (q (w 0xafc1dfc1770161 0x25ec27884e308ca 0xafe1cf83e51766 0xf9415f81dd0855) (w 0xf0608e8208857f 0x20c208ecd010239 0x1ea43e987c11af6 0x364c39243cb9066)))) (q (q (q (w 0x20cc3d487c10e8e 0xf3e04b83cd86a6 0xe7c1ecc38d01f5 0xe321eec80107b7) (w 0x119413e8c21030a 0x8241cf80fb0012 0x138c143811c830b 0x3ec1f28209030a)) (q (w 0x6161ee811d873e 0x1ea43a38bef03f9 0xe6c0bb8353079a 0x9f40c28c110752) (w 0x2431586330412 0x2c415f8099073e 0x369c1044009823a 0x4820c2c3db023b))) (q (q (w 0x7f63d4879906a6 0x54c1cf862b079d 0x824304815d02c6 0xf940c28a2f0162) (w 0x25a004c00900a2 0x94c14140519c3a 0x616697809682a7 0x1f543a481810c8d)) (q (w 0x182c4bb80968303 0xb7c07e80fe850f 0x3fe143882481fb 0x3fc100876506a1) (w 0x3f4382827d0c16 0x1f0c14b87110196 0xcb410e82fa81fb 0x1fe417286fa81ff))))))) (q (q (q (q (q (q (w 0x171c0fa8302843b 0x7d613c838711a6 0x33e2143c8611ca1 0xb3a15fc34d0692) (w 0x76c5df432d820a 0x2d7414041db842e 0x85e305810304fa 0xa063e588d10505)) (q (w 0xc3a1a6c29715b1 0x1fe43e586c7171a 0xb0a1a8c79f052e 0xe0412582d7038e) (w 0x2af4187831f03f2 0x9ac09442c3852e 0xe061d680968253 0x3ea1cfc8e1012d))) (q (q (w 0x5e404b40ab8156 0xeb64b583688753 0xf3e3e382d50f91 0xeb4210828901bd) (w 0x73404984b302f2 0xddc36241cd8306 0x6449382590412 0xf6c0e981cc87b7)) (q (w 0xe1a0e6c5110032 0x128c25983c3016e 0x2de04980610a36 0xa7c28881b506da) (w 0xdb410443c38222 0x24c3af85a70786 0x7340c4818b0222 0xa6a0e6c5110032)))) (q (q (q (w 0x1ef40e4831110e6 0x182c06386c48537 0x24c3af829b016e 0x18cc0da81890316) (w 0x6aa05bc5110f7a 0x304c3af81c90c16 0x18cc3b3862d1162 0x144405b81490f7a)) (q (w 0x236205bc019039a 0xeb402584cf0ea2 0x2dc6a98c1f139a 0x1b5c0ce87168097) (w 0x60c14c8096816f 0x12ac6648b028357 0xa660438d2e839b 0x1b6c43a894f1239))) (q (q (w 0x169414c8725033a 0x8d424985a706a6 0xa1445e86908533 0x12c425985e9148a) (w 0xa162228b331a9e 0xa6e372819d0e4d 0x2d400c82990355 0x674396404b8096)) (q (w 0x67437441ab8dd6 0xc341c342998e56 0x1534181877b1832 0x1d7c0de81b9002a) (w 0x247416984290d6a 0x319404382ef0966 0x37fc1b5430d91d6 0x278414d8061030e))))) (q (q (q (q (w 0x77c28d81f50356 0x12cc14c818f016e 0x24744a180b5061a 0x95205bc04b01f6) (w 0x250c05b844b0eca 0xc34259891d0532 0x12c07d80b50032 0x2684111824c816f)) (q (w 0x9dc04881d3075a 0x63c05b8aa51a72 0x1082025c04b01f6 0x2460e982770966) (w 0x36dc0c8890b1af1 0x12c05a809100ca 0x74c5528d390576 0x23ac0794065875a))) (q (q (w 0x9c41c381e9067e 0x332468b4091857e 0xaf41c8891c816f 0xe141c1827119f2) (w 0x2d447581970122 0x61e025806507ea 0x219415e8391016d 0x23ac1c2838304e2)) (q (w 0x241c03b8b32816f 0x9c41748179012e 0x21c0c380b717e2 0x12c00c806507ea) (w 0x24740468a6880cb 0x194055408d8962 0x12c0468191114e 0x23625981d3016a)))) (q (q (q (w 0xa2448e817d0e7d 0x74c1b4808d1c1e 0x33241fa408d8096 0x1d3205bc04b011a) (w 0x181406f41799c46 0x2dc59984b302f2 0x3ec04683f5010e 0x6405a804b00ca)) (q (w 0x71c167404b896a 0x236165809680cb 0x1ba205bc3fb0951 0x87c15487d90346) (w 0x151c05a84b30a96 0x182c0c6808b004e 0xed425a804b0032 0x15540b940278226))) (q (q (w 0x12c0c681890292 0x22e25a81130016 0x24443d985af0fa5 0x1b8a06fc84100f2) (w 0x68c36b86db0b5e 0x2ccc07d884101be 0x18403c809d016a 0x12c28889e5031a)) (q (w 0x22c25a81130016 0xed4254825b0017 0x8f2013c0270226 0xeac04e80fb013e) (w 0x1c62013c0270966 0x1e606b86d9033a 0x9e08980270319 0x2e01382090016)))))) (q (q (q (q (q (w 0x19e4013c1d306bd 0x2c045c04b096a 0x27625a835e8017 0x9a06fc1d30cf1) (w 0x2d42013c04b096a 0x9c025867913ba 0xf8c06b88b2804f 0x12ac48e89e10932)) (q (w 0x43401c89270016 0x8220b9c04b0312 0x96435f8019089e 0x4d40ae814b1a46) (w 0x249c005804b02e6 0x1afc227801882e7 0x5740a58d2304b2 0x249c005804b026a))) (q (q (w 0x5b20a5c17304b6 0x249c00586bf033e 0x226460f80d682bb 0x307c36c415d82ba) (w 0x22cc44c80b5033a 0x2c025815d0e32 0x11ac087415d924e 0x57444c84f71482)) (q (w 0x9c0b984650296 0x2fc0f78040804f 0x2043e04041817a 0x2d2040c7b70f76) (w 0x1ac0e6407980f2 0x22ca035c4b5028e 0x12d405a806b11aa 0x1ae005804b05de)))) (q (q (q (w 0x2f602584b500f1 0x247203cc04b00f1 0x146a035c0bd00d6 0x1d6c3ed40bd80c2) (w 0x2fe3d987190fb2 0x2fc0cf865b0e55 0x146c2728cc904da 0x2f4259804b03be)) (q (w 0x10205ec4b5016a 0x2c258891d07fa 0x12d405e809312ea 0x10603580270ea2) (w 0x1ae020804b01bd 0x1c438b81950e6d 0x7c027826d0032 0x12c03587ed03a6))) (q (q (w 0x20fa013c041004e 0x3c35a404f8aae 0x104013809c80d7 0x66c37140278096) (w 0x166417a40418e8e 0x24e438809680e3 0xb0204ec597012d 0x3ea05ec2b30656)) (q (w 0x1a7c3ec40bf812a 0x51e1b182ae81bf 0x1a6034819b13e1 0x25c04589050031) (w 0x22c0c780fb164e 0x225c579414b804e 0x6f40dc81bb0346 0x22cc0c78015014e))))) (q (q (q (q (w 0x12c013808b0f7a 0x74c2aa40158016 0x22c3de88b3096a 0x54005804b004e) (w 0x1e4169891c802b 0x56c4e68189021a 0x9c045814b002a 0x351c46a8940802b)) (q (w 0x5447b88b3160a 0x12c013808b0f7a 0x12d42aa40798016 0x5447b88b300f2) (w 0x22c3de800b0096 0x34bc00b400b804e 0x1bdc1bb8702802b 0x12e51480fa804f))) (q (q (w 0x1e605182b90319 0x9e420484230499 0x52e13780fa8117 0x620aec20b01f5) (w 0x158407d416d8176 0x5e6665871482e7 0x2054418807b0ff1 0x257416a874e82fb)) (q (w 0x63e4ae8096830f 0x1220cecbad01f5 0x1ec3d1404984de 0x5e43d1419f8f52) (w 0x6ae221809682f3 0x20ca0e6c7ff0e4d 0x32a0efc8390b2a 0xc9c1d341ef8176)))) (q (q (q (w 0x1ea412e87aa83eb 0x88e1cd834a8417 0x1d3a11ec0bb0161 0x3ea0fac73903ea) (w 0x2ec002424d849a 0x95617a87c68177 0x95612a83c90241 0x1f643d781cf107d)) (q (w 0xf5c1d988a6839f 0x7446d681e30006 0x25c12a884b1b6a 0x14145a1833084ab) (w 0x4ec00f84550a36 0x25c12a8da884b3 0x1c0a12dc46104ab 0x26dc1a6816f02ea))) (q (q (w 0x197c2068a511722 0x73a0b7c2550b3e 0x9b415a41cf8286 0x5be0b7825a84df) (w 0x115412dc27b1a9d 0x3ec0c1816f0276 0xf2a0b7c2550b4e 0x5bc12a859f03a2)) (q (w 0x5be0c1816f04b2 0xe0212acd7b102d 0x2cb212ccb0b02de 0x9de22284ab0a2e) (w 0x1fea12cc25901c1 0x1edc3fc879f1af6 0x34bc07d427b8f96 0xd4412982808533)))))))) (q (q (q (q (q (q (w 0x1edc5ec8d2f01f6 0x2272140c16f0306 0xabe13e829b8422 0xabc065868100a9) (w 0x306a12cc2590502 0x1e145734281835e 0x96612c81d08567 0x9ee12c816f04f5)) (q (w 0xe2437b427784ee 0x24ac222826f02ea 0x9ec12c87b30f8e 0x5d438542b98196) (w 0x1ec4170838904de 0x15bc17d426f907e 0x1c5427683b30242 0xaee19387a90006))) (q (q (w 0x28240768c3119b1 0x359409089b705c2 0x50c13783270576 0xe5c1cd8ae684df) (w 0x5d437c84c906e6 0x1f643e982ab0e32 0x2d0c137879b0fb6 0xae443680cb04b2)) (q (w 0x9ec222827b04ee 0x118c2ef83d084b3 0x2d22137c445064e 0x1c440654127824e) (w 0x5bc3f7827d024e 0x1f3c40a82e11b52 0x9643dd87a3052e 0x20543d1825503a2)))) (q (q (q (w 0x95612c87bb0f9e 0x60c092817502d1 0x11243c98b74824b 0x954005813b024a) (w 0x1f0a0b4c18302de 0x5be3db87c700e2 0xf2441b85990241 0x1eac67280fc84ab)) (q (w 0x95403880fd82d2 0x32a038c16902de 0xd3438886fb096a 0x1fe43cf88d1052e) (w 0x5a41e4816f00e2 0x5be14b84da80e3 0xc840b782dd0505 0x14c413482a10646))) (q (q (w 0x1ddc40f83c9040e 0x5c20b7c7af0f8e 0x95610f81718406 0x18dc0b786e90fda) (w 0x1f1c3d781cf052e 0x2284065416f8792 0x25421682ad0736 0x3ec33b86d7088e)) (q (w 0xf243cc892b15a6 0x73e03880fd02de 0x5be0b782e10801 0x100425a829702e1) (w 0x100414b887e82e3 0xf240b781710196 0x204207ec0fd039e 0x321c688416f8cee))))) (q (q (q (q (w 0x5bc36f8095055a 0x1e8c1708ad301f6 0x3f43dd88151022 0x1aa07ec16900e2) (w 0x1c1405480370112 0x2aa01bc64b0c8e 0x1bdc044c0a9012a 0x1a468840ab8dae)) (q (w 0x2545eb40698032 0x17c07d8069088e 0xdc06080ab0286 0x60c22f8019020a) (w 0x6540cd800502d2 0x3f400580f90332 0x1bfa01bc071081a 0x2044289860d0112))) (q (q (w 0x66407c8071006e 0x5a40c180fd0016 0x17e34080ca806f 0x484034c5950fa5) (w 0xcdc3ea87b300e3 0x36b201bc169006e 0x87c6b2808983a2 0x2ae01b8db51206)) (q (w 0x30605581690355 0x48207cc2071061 0x89a07ec2e1176e 0x30401b816902ce) (w 0x1b40ff828282cf 0xad40e68833063e 0x4841f685951aca 0x3040b380f901fa)))) (q (q (q (w 0x1c2036c0ab02d2 0x1b43d987d51246 0x2f3c06f406d82d2 0x2c00286031bde) (w 0x25c0cd8183003e 0x1b401b81690eca 0x2ae005802880e3 0x2ac054809512f5)) (q (w 0x60c00f864b0e0a 0x25405440c18332 0x2ae055806c812b 0x25ec02080950e05) (w 0x1c406080ab0b2a 0x1b400f81690332 0x1f4a01bc0370306 0x1f643ea860304ba))) (q (q (w 0x1b40058005006e 0x179c09d403782d2 0x1d9400b40418306 0x1c6315803680db) (w 0x1f2204ac13f0f91 0x165441b40ab8436 0x42410f40c19062 0x1f6400481271926)) (q (w 0x36d404b40df866e 0x106717804081f3 0x5a07ec4451cd5 0x9ac5c841098b3e) (w 0x1c4136801714a2 0x25c6888466827f 0x10040ba821f0406 0xf2406a83c9027e)))))) (q (q (q (q (q (w 0x22ea09fc0370412 0x2aa09fc13f0cc2 0x1c41e487c71256 0xf7c04780ca8157) (w 0xf2412a86a3096a 0x10040558297088a 0x82a047c13f006e 0xf3a055c08f0792)) (q (w 0x1c404781678886 0x3394170804e82d3 0x4140b48d11009f 0x23c6e780cb0156) (w 0x1c409f827d0792 0x77a047c0370412 0x1f52055c0c11af6 0x88c5c2416984ba))) (q (q (w 0x41413e8175043e 0x1f542ca88ba82df 0x32c5b1871902de 0x3ec55d88b301be) (w 0xa5c03887db074a 0xdc09f800904fa 0x1e6c3e987d90f66 0xdc104808f1246)) (q (w 0x13c688816680e3 0x2c002810510da 0x1c431580410032 0x5a43e9408f806e) (w 0x18ac020808f01bf 0x1c4005886d006e 0x30c45e2835e8083 0xdc020820880e3)))) (q (q (q (w 0x1f1c6e482f4806f 0x23e6808a7e8083 0x25a097c12f0f51 0x4fe01b83ab00ce) (w 0x1e9a0b3c037071d 0x5d438040ef81de 0x111419941698e46 0x18c351868b02d6)) (q (w 0xeac0b3816b088a 0xeac028813f006e 0x107c0b34051806e 0x14601b805100c7) (w 0x5aa0b7c2a516dd 0x4fc020816704de 0xdc0318051006e 0x10471c81668083))) (q (q (w 0x1460e88041806e 0x2cf2031c7791765 0x1104031413f87a6 0xdc0494063888a) (w 0x14bc29682fe82cf 0x59c01b8dc882e3 0x59c0288e1c839f 0xdc0b54051806e)) (q (w 0x169411b41ff82ce 0x21dc26b42038cbe 0x3145338cff02e2 0x1aac17582e105ce) (w 0x50c04d80a11aca 0x7fc0338e2100c6 0x3ec19386370082 0x59c0e780510406))))) (q (q (q (w 0xdc20f8183006e 0x106020820902ce 0x1d643d98e390241 0x5a2020c0370082) (w 0x65442181250b46 0x211441240518332 0x5a43918d370152 0x6540cd81830246)) (q (w 0x96a050c0510332 0x2a61af8705088e 0x107c0c187930275 0x165c2d280fb0152) (w 0x60c0b380510142 0x1460208199006e 0x28617385e5028d 0x1124054c25b01f5))) (q (q (w 0x1b342d2813b018b 0x1443e881671a62 0x1060c180370082 0x1712028c36d0801) (w 0xda43744123809a 0x36e46d483d7158a 0x212c0f1860511c6 0xa400b8061012e)) (q (w 0x74464787b0824b 0x1e7c00187a90e2a 0x5c09281478f46 0x49400b8208824b) (w 0x80c0970202 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,7919722543),(1,1286198),(2,14362001441),(3,8043645193032022056987),(4,14698537099),(5,1761313),(6,72846303838287613058605191),(7,1080944732391997495),(8,98967590600843),(9,98967590600851),(10,136353267212335),(11,16643940462),(12,442401),(13,594267438519785069531676008473),(14,118210050646062),(15,864778000343646241),(16,139103052914721),(17,8855279415932480438384),(19,6862873405788923486232),(20,16644751470),(21,9150517408498885935224),(24,1116995523670302840),(25,136353334665270),(26,65894353213217790045126798),(27,1117019714067316767),(28,120407194837144),(29,131956093378672),(30,1884279),(32,136352328269855),(33,139104395567159),(34,127558852501670),(35,296752479372340502913974793120419743506449),(36,1085493966584275117),(37,113810124988462),(38,1941675),(39,5111781310922340059787518479376439),(40,942190),(42,909366),(44,131956831313975),(46,936862535705043083),(47,7896044196306404958239),(48,995415378846400626),(49,9298276038363789779086),(50,752166012648308758),(51,136354877866095),(52,105560700477504),(53,8855058725804159402039),(54,136355549659251),(55,7564011833272860573841),(56,8117499743118789156897),(57,932332544376094855),(59,16175046832),(60,116012369698975),(61,517972787127312463),(62,9150620991290315456632),(63,1117014218254172279),(64,981897980947644474),(65,69823362131476081516896302),(66,16108011638),(67,14430101661),(68,136347764318322),(69,623997044324473768515917586607),(70,16979443767),(71,126456723062831),(72,7121294488999264649232),(73,16644882542),(74,76169189369517491775930426),(75,966766),(78,7919771751),(80,37783396506509882220314677),(84,132505110978606),(85,623996742055584856235301068832),(86,563014831788744783),(87,131956025974874),(88,1753174),(89,1837523629186318408),(90,14429650968),(91,8043748798918967836787),(92,63173310847859545213141137),(93,117655126597665),(94,9187514494833447551090),(95,113809185431598),(96,136355548954735),(97,1085497268072366281),(98,132505043869742),(99,7919722575),(101,14362820694),(106,16107815030),(107,702645114417717281),(109,1080969474289352734),(111,131954281201728),(112,138553096355955),(113,16980426863),(114,131952066846832),(117,7637816833862081413153),(118,37783027522077269000945690),(119,15435948086),(120,66498779238556251163148428),(121,837766299459616934),(122,4685796232327512740683547532599351),(124,136351924994106),(125,1425454),(126,1135039612752453839),(127,563000534915981338),(128,927843785202130975),(132,136347160240207),(135,13960282269),(139,117658348617879),(141,981871587903594566),(142,15436832887),(143,15435980854),(144,7919747131),(145,132505111232683),(147,69823804979453879015882808),(148,5111707020011544643286541965647904),(149,8322433078),(150,7637758287067730985106),(151,15436005430),(152,292764215503167505),(155,76169411023202338342305822),(157,8892195421527541555231),(159,113811198713931),(160,83570467921944),(162,48060594305462168882036760),(163,981897976115281951),(165,132503030833198),(167,2398342472198974054425),(169,97311141593120),(170,707150362641645626),(172,292766415063326745),(174,102815948431406),(181,15436726383),(182,7382687777),(183,72845418376527986320900152),(185,1121523314097201198),(186,16174522521),(187,7718420567),(188,65892213116161468580413471),(189,1085494515534733454),(190,9150566958536456036439),(192,1080969474289303585),(194,13825392687),(195,9298086841542392045598),(199,113260301828126),(206,1085462629361762350),(207,981847946524483638),(210,76168082668459159569571900),(211,131951261278320),(212,8117508746471296704656),(213,131953878548538),(214,37783396502000237560561704),(215,91819019944070),(216,94018043199622),(217,98416089710726),(218,124804368777350),(219,752164363649351735),(220,92918531571846),(221,95117554827398),(222,99515601338502),(226,1085494517279613073),(228,1532018),(229,711652313672458273),(230,131951865225244),(232,2072690),(233,14429692049),(236,4243161000257375363101),(237,69520097604860550063407238),(238,14228791503),(239,138554572243055),(240,47152719195987749146157115),(241,16643973226),(242,7919747103),(246,7121235909212182601750),(247,117660227321911),(249,1121523863517569138),(250,76171477085560191777505310),(251,309518259229280469214449319953),(253,16980517079),(254,102266259292214),(256,8855477611153751400601),(258,136896915922966),(259,64878770217019),(260,1794162),(262,1085463729074856075),(264,8892371099301170503857),(265,16980508762),(266,95669055742090),(267,8522940760836482195481),(268,517961790601486361),(270,9150512885651294593079),(271,136352327991353),(272,106115490021547),(274,3651259630811455218102576257654844),(278,1121528813870252205),(279,132504104542361),(280,74962293196215708481609896),(281,14698545309),(285,995415378779332723),(286,14362198071),(287,7121235893818751336479),(288,132504104689839),(294,96768432914478),(298,74960485050443331537354783),(299,1040427732599824519),(302,7919771755),(303,134704470073458),(305,9298086840442209149019),(306,1099002567986659442),(307,123616834470152191827386402),(309,544971293066715168),(310,1135012671697158205),(311,596749665458949366769749811232),(313,1135043461982560371),(318,1859699),(319,16443531378),(320,69823804979453880693768326),(321,35737886392352),(322,132505581248705),(323,62568368277671416878448778),(330,64685132191654785854931088),(332,13825851503),(333,8892371099301371896015),(335,106115355795602),(336,35738154827808),(337,66528373276728),(339,4169256927072885145629),(340,66528373178424),(341,563008783400787997),(342,127008023109774),(343,8892371094903123992691),(344,120410416062617),(345,995415378376646854),(347,74962256118040382444666910),(353,477898054357111743575000277018),(358,981902380739747955),(359,531454995955236886),(360,544971293066723360),(362,68727597850734),(364,72846488431799445993488416),(365,2040021),(372,136902151110825),(374,981898531509198990),(378,8121114734),(379,127006881923187),(382,1121498023584948377),(384,136352328261784),(386,869296994476482732),(388,8892199940522480361629),(389,16712081565),(391,32438948806682),(393,8043735295270669844679),(404,64878770216991),(406,4353823444802960932895),(408,14832697501),(412,136902151200949),(416,292764765326147615),(419,869296994476482717),(422,36574359992890324420911129),(423,65894353303307921782210586),(425,11677851755),(426,9298127374490807648380),(427,15436726390),(428,9298028310144023363729),(429,132505044263087),(430,7600770207383070752783),(431,864778000075456545),(432,292766964349403167),(434,1040445326731173919),(435,544999332425162777),(438,7718420535),(439,8855139778499468075025),(442,391843407506751510),(444,66528238821432),(445,9298280536463375671411),(446,292171985335611996830397841430),(447,9187518998432672448654),(453,69823509831548701609443443),(454,15436005423),(458,138554908246131),(462,788217356501565579),(463,15435939895),(464,131951999500318),(465,35667554821614120716255263),(468,136346824269854),(472,8523413693780991525032),(473,562999986166915101),(475,1080950779437309975),(476,16174932144),(478,563009333223710749),(479,14362239086),(480,15436832878),(482,1121528813870252208),(484,16643973235),(485,9298276011422801281056),(486,76169189608230265010675823),(490,9298276019114752237646),(492,15436464246),(496,1080969475833340048),(499,9187519004479919014022),(503,495454789460271181),(506,711654513233231905),(507,292766415130460189),(512,942134),(516,76171514199764864320528555),(519,69823841872944780985753714),(520,116010557792371),(521,8855279414832968810608),(524,8523364149784896331926),(525,9187564043224099520687),(527,16108011631),(528,76171477090079192420417688),(529,75264524642109966758838415),(541,132505379938511),(542,116562259992721),(543,66497856869814173953056908),(545,131953878491194),(557,810744151738220686),(563,113262180819002),(566,8855121781696299016225),(567,2072630),(569,2039894),(575,136905372475561),(584,113810125037703),(589,64877025181718),(590,64877025083414),(615,138553096478876),(618,16711082039),(619,562985691509030944),(637,1044962122310992040),(639,8486484172436359430303),(644,702640713820807199),(646,1035941726299480203),(665,292766964819157017),(668,16711909583),(696,139104932995265),(706,7121258451406152687760),(707,8855306451275415355536),(712,1085466478256726191),(731,981886983818403975),(745,4353954082180255375410),(755,16175038609),(756,132506722214088),(778,1121528813870309552),(785,981886976972283931),(816,113262583472192),(818,119860592762970),(824,9187564043223227007144),(828,864778000343957537),(829,569518312424582741827056156806),(832,517963990765592607),(834,105561035989039),(839,9298086840439994327101),(845,1044962122311016622),(848,711649014735487006),(855,1121502422637977753),(858,1080944184179867760),(859,113811332997265),(862,277331515939561726010775109666),(863,702641815480746012),(864,1116972981198831736),(866,80273610948714),(872,414381198463688735),(873,1859771),(878,1035924683063902376),(894,6973711529761297465501),(903,114363102060679),(920,47833453879327),(921,75264524642109967228846280),(942,132505044336838),(946,16107815023),(948,4612203982418153283610),(950,3948067152569081397327),(952,1121528813870244013),(957,1135006073687965820),(961,562999986703556637),(968,13892968593),(970,1134992875118633051),(1024,15436791927),(1030,14765645977),(1033,8892267506061763010702),(1061,16174211127),(1070,106114617516185),(1078,16644751479),(1079,1121528813870358728),(1080,16644882551),(1085,4353954082181329248338),(1089,132506722082992),(1100,118208171557017),(1101,113811198828698),(1105,6973711525362110013470),(1107,136349911801884),(1108,1040445325121503367),(1112,1134987379708313724),(1117,136352327647296),(1118,1040449725382910154),(1119,16980582607),(1121,16980238489),(1123,842269348727054478),(1124,4464503914743111925791),(1127,16711917725),(1136,15436013623),(1138,117660630048832),(1140,80273610948662),(1141,106114617548957),(1142,139101174358189),(1144,13960339598),(1145,121510733381832),(1147,113812004135051),(1152,86869405491230),(1158,121509995208846),(1159,102815008759955),(1161,842260551895662682),(1164,10671284279),(1165,864776897475911711),(1166,1761484),(1167,932341340804694166),(1170,1085473625686343855),(1172,4058639521273291726862),(1173,1116998273186873401),(1182,842259997576028190),(1185,113813212225695),(1186,132504104575133),(1187,139104395731117),(1190,954877484105007302),(1191,13893214406),(1195,131951999442974),(1198,113260301770782),(1201,864793938631483456),(1202,1134992875118403645),(1209,932347939015483531),(1213,16107552879),(1216,1040445877024710791),(1218,16711803037),(1219,12953452605),(1221,1135039612819210412),(1225,7084382987553988771984),(1226,2040012),(1227,4612231017210325770269),(1231,117658348617751),(1232,9298010295746184970396),(1237,58337533795945429102469178),(1238,1116998823077904536),(1242,9298275992726473170974),(1245,563012083009683516),(1248,16174973137),(1249,1121528813870080169),(1251,14832853192),(1254,87421510361227),(1262,14698094737),(1263,1135039612752101545),(1266,113810125013127),(1268,544971292731113504),(1269,1085494515534741673),(1272,1116998271307816990),(1277,842269349196734606),(1278,391858252256043039),(1280,103915594293390),(1281,96218677321870),(1283,1121528813870399654),(1285,16175030425),(1287,864790096045736000),(1290,6899875013319594303622),(1297,136353804820632),(1298,1040455773166362759),(1300,113811198828691),(1301,7600900817820719300686),(1305,9298280541963484414126),(1306,842269349062525062),(1311,113259899117592),(1315,936862535503962271),(1320,136353267253359),(1321,87421711663243),(1325,138552290541679),(1327,16108036281),(1330,13826056343),(1331,4612095881731566354463),(1343,105561036013615),(1346,914299449940336669),(1347,1040449725517127830),(1348,114363102093451),(1349,98967590625448),(1351,120407194837134),(1352,136905372786861),(1354,36574359866792833389576223),(1357,6936818043812565958802),(1359,1121523315976298665),(1363,16712081628),(1373,1040455772629491847),(1383,1745104),(1387,1121528813870055600),(1388,4464643520833666670617),(1389,4353683833214512390166),(1391,13758603409),(1393,16980582608),(1394,113812742332555),(1400,113810125045905),(1401,810742502202212376),(1403,16174817425),(1405,9298280541963484373200),(1413,16980517071),(1415,8523413690482456576143),(1416,1121528813803233487),(1420,792729753094414482),(1421,68727597850680),(1424,563013732679901244),(1429,127008761258150),(1430,16175038676),(1432,4612231016109069262889),(1433,16175038679),(1434,1135039612752363721),(1435,16711868620),(1436,1121523315976560841),(1437,1044962122311319758),(1441,138554640228553),(1444,1044962122311327951),(1445,569518312424582741825109966982),(1446,1035945575999725770),(1448,864778000343892001),(1451,1135039612819472587),(1454,109409326522390),(1456,132505111371949),(1457,562982392370028573),(1460,1040449725315375251),(1461,1117024664487215302),(1463,132506722099376),(1464,63228026216470),(1466,9150566962940408881304),(1467,842260551895662620),(1469,16712081627),(1471,8043712770123626700938),(1477,4612167953620597694493),(1480,13825335350),(1483,1134992872366907446),(1485,9298140911128547868703),(1489,1040455770481967273),(1491,391843957598109727),(1492,98967590600758),(1497,132505044336782),(1499,16107036726),(1501,1035924132972314758),(1502,936862535235526815),(1504,981898531508961418),(1505,842260551895662646),(1509,106115020071065),(1510,4464630027628312977433),(1516,8043708259925788049435),(1520,9187347845152077373612),(1523,1049465168827113642),(1525,869291496851210408),(1532,968388282986913931),(1535,98416425255046),(1537,837765749099683982),(1543,8043748777478558138458),(1545,9298140911678505844881),(1546,6936818043812565958807),(1548,98967590600810),(1549,1040455773166624934),(1552,8523413693780991524998),(1554,1121528813870244016),(1557,127008760782983),(1558,117657945956491),(1560,13892821145),(1571,96217938968711),(1572,96217938993287),(1578,7084391984856363483200),(1584,127008760971335),(1586,96217939026059),(1589,106114617548942),(1591,1135044011469701289),(1594,4612194984015260254237),(1598,1139547611097522381),(1606,614084151772451754113384202270),(1609,8523382168583599734931),(1610,563013731270271036),(1612,8043483027159472398353),(1619,96217938968721),(1627,1121523863517593781),(1634,8892267494516890919078),(1637,4612203982418153299997),(1640,98967590600871),(1649,7121285483450149871763),(1655,8043492048106246357014),(1657,8080516174183870578843),(1661,851249057170874460),(1663,32989308600346),(1664,15435948079),(1667,9187564043226314031272),(1675,66498447197157976588845200),(1679,132505044082827),(1687,13825335343),(1701,914281307998478367),(1702,96217939001489),(1703,16174940336),(1712,1121530463808970936),(1714,562985691509096480),(1723,6161892629037869097010),(1725,4612230989720387510304),(1731,32989308665898),(1732,1080962878159519856),(1739,16711901391),(1742,16711393425),(1745,132506721984685),(1747,15436013683),(1748,136354072551514),(1754,136351925067834),(1755,106115422855313),(1757,981883686357368922),(1764,126456320352314),(1767,9150666051479267893455),(1771,1135039612752240809),(1772,8744738590020196720838),(1785,83570333179928),(1790,1117010369292337304),(1791,4612231017210325721117),(1795,9298276038362716045464),(1796,8043492068451037167649),(1802,16175038617),(1806,138553901154415),(1807,126454307086364),(1808,126458467835994),(1814,8375691108107611865245),(1818,9150427321111833264248),(1820,126456723005504),(1822,126454441304094),(1843,132506655105243),(1844,1040448076048335047)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2574522 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x4963f982ab0e35 0x8240288101028d 0x51c0808400828f 0x51e1fe817e8203) (w 0x2220b3c1b50501 0x1c543d480898556 0x8243d181210066 0xce3cc80510202)) (q (w 0x4aa0b4c0510411 0x261438a87a90556 0x14408081690f46 0x229a019c0330f32) (w 0x36a40f180870112 0x1440b48029012e 0xca014c0f90202 0xa601484b303de))) (q (q (w 0xe8c0e38b5d05ed 0x32c02a81050cbe 0xd4a019c2090052 0x1f04221808986b6) (w 0x59a019c0330052 0x1f1a07cc0091926 0x3dc1678297012a 0xec4512862b01f2)) (q (w 0x2d240e3854b03d6 0x15432f827d1836 0xce10480290066 0xa5c07d8279047d) (w 0x1d942338b911a5e 0x25606580330052 0x126c56d85cd06f1 0xa207cc2e5020a)))) (q (q (q (w 0x399c59941018532 0xcc10480950eca 0x25ec01440338052 0x230c0ba83cc812b) (w 0x20c414b8ad9004e 0xd4c07d865f0f82 0xa404a80550306 0x11140ba8b74804f)) (q (w 0xfc417186bc8257 0x1b4407f829306fa 0x1e545b1832f077a 0x1c940a1876b1066) (w 0x1f04065812b020a 0x352a07fc80f1062 0x3fc04388bd0f2a 0x1f04407844503a2))) (q (q (w 0x25ec07d859b0cbe 0xa41a980270f52 0x373c02f40278066 0xcc02a80af04fa) (w 0x9c1ad80558052 0x345c7168b6a80bf 0x1464398848f0736 0xd645ba827103ba)) (q (w 0x30c4511834711d6 0x32c0148bb703a2 0x3fe02f80270066 0xaac368813f0dc5) (w 0x60c0e6804709da 0x11e0578235081a 0x9c0e881df01fe 0x3fe014805f0066))))) (q (q (q (q (w 0x3fc0ef8087008d 0x17c019802703a2 0x17e01484430052 0x171429e8dd90eb9) (w 0x9e42228b6f198a 0x9e019802700be 0xa202fc0290eca 0x199207fc0271722)) (q (w 0x9c01980290d02 0x251c5f5413f81fe 0x2d413c822f01c2 0x2944697834d01f6) (w 0x3fc09f80cb0cbe 0xa4019802700be 0x17e013802908ce 0x1b4409284150939))) (q (q (w 0x2cca05ac65f020a 0x2d4065806180c2 0x74452d834704c6 0x2e4469780fb04f2) (w 0x17c3b2866508ce 0x9e0148033004e 0xa5c4c28b630399 0x18ac2218bb703be)) (q (w 0xa43b280270052 0x2bc3408bb68067 0x12cc06580330052 0x22c5194033804e) (w 0xcc02fc57104fa 0x2f82045c101004e 0x22c20d82791b46 0xce01380330ab2)))) (q (q (q (w 0x110c1048985008d 0x9c04a81d103be 0xa43b280290066 0x375c5488c18808f) (w 0x15640f9857106a6 0x22c13c8c248117 0x9c02380330052 0x9e45488be08067)) (q (w 0x11c01982990836 0x2ea013c029004e 0x271c29c40338016 0x2c0b68004808f) (w 0xac410b87028117 0x6444ee8702816b 0x165405a81cd0a12 0x140608abb00d6))) (q (q (w 0x2404a80190016 0x1ae014802704fa 0x9f40358b39008d 0x2c3408004808f) (w 0x30c438b406b8032 0x1b5c0cb81930dee 0x1b7c4c28c98816b 0x11c3c8805500d6)) (q (w 0x22a023c027012a 0x11e02380270eca 0x1c5c42e8bcb1355 0x1560cb81930dee) (w 0xa8a035c62b01f9 0x282c3fc83d5043a 0x2ee315861116f6 0x169c07d827903d9)))))) (q (q (q (q (q (w 0x1403580ba8183 0x1c7a035c0190016 0x205c7048b631862 0x2c2c1dc828916e2) (w 0x2c00281050306 0xc3a05dc019052e 0xa5c30883a30472 0x3ec13c82c281fb)) (q (w 0x1ac05d8bd901fa 0x18440c1808b0182 0x2c0028019020a 0x8ca035c047004e) (w 0x64436b871708aa 0x22e50586f7032e 0x2d605a82890771 0x1546a784550dad))) (q (q (w 0x1edc2d380fb04f2 0x11c0358029016a 0x16543724047804e 0x1560e685090326) (w 0xd24048819715e5 0x14640d4406b91d6 0xe0c4c28b75135a 0xd1c618827100d6)) (q (w 0x2c3c8802900aa 0x11c04a8209004e 0x1543b281e480ab 0x2c00280190c22) (w 0xd944a64055804e 0x11145858acf166a 0x184407d81850032 0x9c00580050032)))) (q (q (q (w 0x167c092406b80aa 0xa4284866514b6 0x26845b0844508aa 0x9e41a38387070a) (w 0x9c035820903a2 0x202014c055008e 0xa402a808b016a 0x2c00280190c22)) (q (w 0x249407d4027804e 0x9c08e80848053 0x2dec3158e06808f 0x1562228a0b050a) (w 0x2dbc409824917cd 0x11140138279198a 0x9c08e804707b2 0x11c0b583c0808f))) (q (q (w 0x9e42104047804e 0x20601e809680d7 0x4aa045c027083e 0x2d32043c30b010e) (w 0x146c159890d084a 0xe7a048c445050a 0x11c045809102d6 0xf40904095804e)) (q (w 0x2440b580950f32 0x9e01380470116 0x28c51482871805 0x13fc02b803d9136) (w 0x5ec5f540479136 0x15e051827918d6 0x368c33882f3196d 0xc12045c47f0ab2))))) (q (q (q (q (w 0x9c1d4409584f2 0x2ee52380fa816b 0x1d12060cabb0d69 0x154048409d813a) (w 0x3fe470835701fb 0x29a080c1d701f5 0x92c07d40a7846a 0x49612780fa823b)) (q (w 0x3ea095c27501f5 0x8d410a413f84f2 0x5a611a828a82cf 0x3ea0b6c25101f5) (w 0x92407d4171841e 0x60e12380fa82f7 0x3ea04dc09b01f5 0x91407d40a38146))) (q (q (w 0x64e0ea80fa8323 0xa320cac24301f5 0x25cc07d4197846a 0x6a611a897a8333) (w 0x3ea0dac2351325 0x280c07d41cf9402 0x75e11a858683ab 0x3ea0f1c23509f5)) (q (w 0x2fe407d41ed9776 0x7ce5bf80fa83df 0x3ea0ffc2351841 0x231c07d42039892) (w 0x83e58c80fa8417 0x3ea10ac91f01f5 0x329c07d4217977a 0x87611a8d068437)))) (q (q (q (w 0x3ea111ccf301f5 0x23b407d422793f6 0x8ce11a8a32845f 0x3ea11bca1501f5) (w 0x289407d4239953e 0x7160e280fa847f 0x3ea121cbe701f5 0x83407d424588b6)) (q (w 0x91e37e80fa841b 0x3ea124c89b01f5 0x27ac07d424b8dba 0x94645480fa849f) (w 0x3ea12ccc6b01f5 0x164407d412d825a 0x98e5d180fa84b7 0x3ea134c2350761))) (q (q (w 0x143407d427189fe 0x9de63280fa84eb 0x1a6a13ccd4d01f5 0x1f407d427b846a) (w 0xc601880fa80fb 0xa52015c02b01f5 0x28d407d4281846a 0xa2620c80fa850f)) (q (w 0x3ea145cabb01f5 0x12407d40f581ea 0xa3620480fa8093 0x3ea006c00d01f5) (w 0xe7407d425784ae 0xa5618480fa8527 0x3ea14ccc0301f5 0x3cc07d42418482))))))) (q (q (q (q (q (q (w 0x7f611a81fc81e7 0x3ea075c0eb01f5 0x311c07d41db83b6 0xa8e4a180fa846b) (w 0x3ea03cc07901f5 0x25407d406b80d6 0x15e02b80fa812b 0x3ea01ec03d01f5)) (q (w 0x11c07d40c18182 0x160058004808f 0x11e02380090079 0xd207dc1070265) (w 0x4fc03b403594a6 0x251403540779c2a 0x12cc11e4107812a 0x9c4ab40b5816a))) (q (q (w 0x110c05a4133816a 0x24744618034847b 0x18ac15180a3007a 0x4cc05a81a90eca) (w 0x3dc0e38374806b 0x63414c80b10547 0x9f405182491b9e 0x8f414b81a90eca)) (q (w 0x8f605a8133083e 0x14fc0ee825f04c9 0x2b94544819319a2 0xf414c8259053e) (w 0x28c124804b00f2 0x12e20f81a90eca 0x8f43b28d9701c1 0x2d409980350096)))) (q (q (q (w 0x1d1c044895c806b 0x12e01a80b5004e 0x20ca03cc0fd02d5 0x203c3e0883103c2) (w 0x2c2c02a85a1010e 0xd4025807900ae 0x1dc0354055816a 0x4fc04a8295045e)) (q (w 0xd405a80551a5e 0xbc407380fa80ab 0x243460c8099037a 0x2dd45b085a1007e) (w 0x15c14289810a36 0xfe03c8af7088a 0xfc6978077020d 0x7441048b431bae))) (q (q (w 0x2d4025805500f2 0x21bc553403f806a 0xfc04580fe8097 0x21c40974035806a) (w 0x1db43d1403f806a 0x12cc31584310162 0x1e9c45f8ae30f3e 0x15601a87a9007e)) (q (w 0x824035cc750f45 0x1e64197840100ef 0x1543d880030e2a 0x15601a87a90f56) (w 0x1e7c3d88b8b0f45 0x15407e857116f6 0x1c543cc803f0f52 0x11ba01fc0350006))))) (q (q (q (q (w 0x1dc3d44055806a 0x1ec419784010f56 0xc38a879900aa 0xcbc03b4055806a) (w 0x21b40fe40778f62 0x9c39a8057050a 0x9e01a803f00aa 0x1e7c030886d0159)) (q (w 0x8243d887a3004e 0x1ea402a840103a2 0x74403b4027806a 0x22c3d587a90802) (w 0xc38a803f004e 0x1cb2013c0350f32 0x23c201ac2e107ee 0x1ad201fc4450146))) (q (q (w 0x68436d40558406 0x2b7c33c40578e36 0x186262899506be 0x7c038c8cf00e1) (w 0x1c3c2db8072803f 0x1de616829280e7 0x9e461680d102c9 0x1e600580d70436)) (q (w 0x72c22a81c51bf9 0x9b416840898016 0x282c10f8b1a812b 0x1c643ed8dff0f9e) (w 0x62411a81448133 0x2d613b80f70206 0x288c2f381c511e5 0x1e600580d700f2)))) (q (q (q (w 0x3aa06bc45f13f9 0x564392407180e2 0x367437140e78e06 0x3de3a3891b0336) (w 0x182c06fc02701bd 0x73454780ae81f7 0x1c0c081814f16e2 0x1dc0e640ff8162)) (q (w 0x3c38280c1029e 0x28c46180ff0b2a 0x9c01b8dcf12ae 0x1d9407d805904fa) (w 0x732007c36d0886 0x3c4c2821303b2 0x3ec1b687650886 0x255c0308040801f))) (q (q (w 0xa8c14c4037804e 0xdc0518249031a 0xdb43b28443052e 0x1f52007c00f000a) (w 0xec060403780d2 0x38426281410012 0xdc6b2804f05be 0xdb43b281df0886)) (q (w 0x16413e860b004e 0x1c40204009801e 0x3e013876512ae 0x9240c68d770531) (w 0x110c14b800f0146 0x182c004836d0eca 0xee0d480968013 0x744004c60b0012)))))) (q (q (q (q (q (w 0x18442398db4809f 0x9dc02a40598356 0x9c02083a880ab 0x156072805480c3) (w 0x22ea00dc01b0e09 0x239201bc027006e 0x9c01b80df0966 0xf613b803c806f)) (q (w 0xdc02c80ab00c1 0x14cc3814069809e 0x6c0ef83270b2a 0xe8404b84c503be) (w 0x16401b804f00d2 0x131407680e68037 0x2bc0e6813d09da 0x77c104803d064e))) (q (q (w 0x16400d80970eca 0x1a4004804f006e 0xada00dc06909aa 0x1a600d80270082) (w 0x1a200dc03b0035 0x6c30880b10966 0x1a448c801a80d3 0x1b8c0d087248037)) (q (w 0x2cc2a982a880d3 0x99c24181ad07de 0x26ec29882611642 0x4dc59883270142) (w 0x1cbc3a1874f013a 0x1d3439c87490e8e 0x9c02c804113e2 0x1de00d80050c22)))) (q (q (q (w 0x18443e983290e71 0x3da04ec181000a 0x1dc0c0809d040e 0x184402c8027001e) (w 0x3e027801b000a 0xdba019c0330035 0x165423686e500aa 0x82401e8c1300d2)) (q (w 0x3c01b80330eca 0x2600d8009009e 0x2600481a90065 0x230c00381fb069d) (w 0x2f32003ca0b02ea 0x111410b80b10736 0x18471c8661024e 0x9f4003821f0df2))) (q (q (w 0x1f643d980091096 0x74401380410e72 0x212c01387d30d0a 0x3d414440078012) (w 0x1845858466801f 0x6dc079401b8012 0xb8400d80090086 0x1c1708153000e)) (q (w 0x2c2c4ae82f48067 0x2401380410e9a 0xf41fb8e1e806f 0x10e033816b05c2) (w 0x199405880b516e1 0xe60ba803903f6 0x1c24058839b0431 0x1114461800f042e))))) (q (q (q (q (w 0x184021803314a2 0x6c13e80070012 0x84596400f806e 0x5ac01c8079097a) (w 0xdc007803f012e 0x74400480071096 0x1845858d2e800f 0x2b5a003c009000e)) (q (w 0x150c10e827b03d2 0x38c046400f8ab2 0x6c63e89948037 0x19a003c0070012) (w 0x38e40038e1d1af6 0x76a00dcdc9004e 0x2ec138807300b6 0x299c71e803d0146))) (q (q (w 0x387400d8b111c42 0x34040138e39000e 0x5ac2228dc9052e 0x38f200dc009073e) (w 0x31400d803f0276 0x9c1cf8d0102d6 0x1154054401b8012 0x1040238e3c8043)) (q (w 0xe7c0b58d01004e 0xde00d82088067 0x135c1298c6f0495 0x38840a18cff03f2) (w 0x1c70e8327006e 0xcc0138e391b92 0xde004839f1a02 0x76c05e843b03dd)))) (q (q (q (w 0xa4410a802d0cf6 0xc9c67f8d87026a 0x38e46e480071c3a 0x9c417681f9004e) (w 0x3404104816b0146 0x6c0198009073e 0xde1cf80371c7a 0xcc01b803f003d)) (q (w 0x6c1cf8d0102d6 0x2d4200dc009004e 0x12c030401f82ea 0x24003801b1686) (w 0xde6bd8a508067 0x25201cc5a10795 0x1f1c4958737007a 0xcc00387b308ce))) (q (q (w 0xd2021c0270082 0x296c41f874f007a 0x10401980070fb6 0x257201ac043004e) (w 0x11e3a6873904de 0x19843ec803d0131 0x1c0218035008e 0x9c00480330082)) (q (w 0xb8401f8a50809f 0xd4023804f1aca 0x9c02080330086 0xfc39b40358012) (w 0x9c020803308ce 0x1c0fa40438012 0x11e02180270082 0xf45d98a850e31)))))))) (q (q (q (q (q (q (q (w 0x19843ed87cf0146 0xcc0038009004e 0x31413681a4809f 0x9c52d883f007a) (w 0xf60048033000e 0xdc01fc03f0011 0x11c104804f007a 0xe401980350086)) (q (w 0xd60038033004e 0x2244ae817501d5 0x167c02b40378e72 0x68c381403980d2) (w 0x68c37d403d8dc6 0x5d401e859f0db6 0xdc01f86610072 0x10400d80090042))) (q (q (w 0xde01a8033004e 0x43c6fe86b700d1 0x34bc3e984450772 0xd400580370b42) (w 0x6c00380271686 0x12a005c0330012 0x6c00580339686 0x7b2003c009000e)) (q (w 0xe4c1bf400983b6 0x2d2c5e0400b966e 0xd600384008037 0x744104806b0f61) (w 0x1c5419287a9006a 0x1e6c3cc87ab0006 0x47a01bc007004e 0x8243114039800e)))) (q (q (q (w 0xe40e887b103ee 0x1e6c01b80c50daa 0x3bc3d48799004e 0x1cc004403d800e) (w 0x9c422280031a3e 0x1cd405180390412 0x2601b8007007a 0x12ec0e88afb1659)) (q (w 0x9c39a8041088a 0xd40048007006e 0x2ecc54287148013 0x7443d187b10006) (w 0xd400480a30412 0x6401b80070f32 0x16940494009800e 0xe600480070f4e))) (q (q (w 0x9c02080070e69 0x2400381fc807b 0x27c20781fe807f 0x180c06582ad0956) (w 0xf401c80090bfe 0xe600387af007e 0x10f4216805d1cd1 0x1e9c2d28080807b)) (q (w 0x1c5201fc009000e 0x1e643d58003054e 0x2400380270f36 0x79c13f8a068083) (w 0x179c0da81691ac2 0x1dc41e280350bd2 0x130402084450ab2 0xe40048027007e))))) (q (q (q (q (w 0x2e42004c0070032 0x82200cc009000e 0x2ccc4364027806a 0x64013812100fe) (w 0xdc00480070f32 0x7441d987b08033 0xf5c18587150f32 0x1e7c01387a30f52)) (q (w 0xd400c80070012 0x261838007806e 0x1a00cc62d000d 0xa7400340278c66) (w 0xde19d8006806b 0x1a01cc343000d 0x584003403f82c6 0x10e0af80068083))) (q (q (w 0x1a023c15b000d 0x544003404b862e 0x1560a48006809f 0x1a02bc31b000d) (w 0xcfc003405982ae 0x1760a6800680b7 0x1a030c31d000d 0xc5400340678392)) (q (w 0x1ae0ae800680d3 0x1a039c171000d 0xc640034077867a 0x1fe1a2800680f3) (w 0x1a004c00902a9 0x66400340819226 0x23649e80068113 0x1a04ac963000d)))) (q (q (q (w 0x2f0c0034099921e 0x2861058006813b 0x1a054cc55000d 0x2a6c00340ab982a) (w 0x11602280068167 0x1a05ac6af000d 0x1b4c00340bb99c6 0x3061118006817b)) (q (w 0x1a062c227000d 0x36dc00340cb9146 0x38671a800681bf 0x1a071cb77000d) (w 0x8dc00340e59456 0x8e011800681cf 0x1a075c9c3000d 0x104c00340ed848e))) (q (q (w 0x3ce13a800681df 0x1a07ac339000d 0xc4003407d80fa 0xae01580068063) (w 0x1a07bc287000d 0x7400340498092 0x3ee47b8006803b 0x1a041c083000d)) (q (w 0x75412240078482 0x40e43d874681ff 0x94c50789e91751 0xa82083c12b027e) (w 0x107c049410f866a 0x124121898a823f 0x24e0b580928093 0x486027805d0379)))))) (q (q (q (q (q (w 0x852062c0bf0189 0x6c017802d0142 0x6e05180f303e6 0x111403181910245) (w 0xd5c050c019023e 0x4fc024412390e2 0x27a43ed41278032 0xd0471c412f85aa)) (q (w 0x12d410f812f1c7a 0x8c45ab8401169a 0x94c0958357088a 0x47c09380190092) (w 0x9c438812300fa 0x1c5408787b08093 0x19a03ec79b0006 0xbc0b640498092))) (q (q (w 0xbe07981ed1782 0x1d144da808d0205 0x21c4003841f03ca 0x2360248019000a) (w 0x2d441af81750109 0x234050802f017e 0x19c0248871004e 0x8400f835e805f)) (q (w 0x860178092803f 0x814710402f8966 0x2c46d38105012e 0x1244cf8cee8093) (w 0x840138401098a 0x86033802f0162 0x20041ab801d0035 0x6e0108027003a)))) (q (q (q (w 0x1f2c3e780ad0fb5 0x2b43d840218fa6 0xbe3d187a90f3e 0x5c1db8b71015d) (w 0x6c6e780b1004e 0x126036806704fa 0x1dc668406d80ce 0xe46684037806e)) (q (w 0x35c5db408580fe 0xedc1ba408d815e 0x1b2049c097176e 0x5ec17640a1800e) (w 0xbb206bc3af1836 0x2c3a079c1250a7a 0x262c2e280f302f6 0x16fc47840f380d6))) (q (q (w 0x3cc0c88195008a 0x9f400c8027009a 0x277a022c01b00da 0x294404b40f38256) (w 0x4160cf879e8207 0x10fc163827300e9 0x74c0ba83310602 0x1a402680c301d2)) (q (w 0x1ac0798a8b00e6 0x9f400c823f01ee 0x43e050801b00da 0x4a44b281090d1d) (w 0x64013810f0042 0x4261e480a1008a 0x20c43fc80ad1029 0xbc08480ad907e))))) (q (q (q (q (w 0x9c02280190792 0x1f3c03d87ca8213 0x1d4078407b8fa6 0x1ec16c844b1382) (w 0x5d4198821f0bce 0x31c34740758162 0xbc063c12912ca 0x2c40be80750042)) (q (w 0x13403480c30212 0x640798a8b004e 0x1ac1e4806d0036 0x114050827d00e6) (w 0x1c00f404580f2 0x1160368045003f 0x5b2026c2af0035 0xe40e98011014a))) (q (q (w 0xba03ac07f010a 0x8fc18f80750252 0x134081827d0036 0x6c12780070792) (w 0x94c1b08a0e809b 0x1fc07680cb0072 0x2543c14075863e 0x9c3ed87190f9e)) (q (w 0x1ec2042c26b00f3 0x216013808502f2 0x26d438684ed1929 0x25639c87410e9e) (w 0x254042802b02f9 0x1c02680b100ea 0x640308027063e 0x11400d806d049e)))) (q (q (q (w 0x30e14d801a809b 0xf240ba82550005 0x32c0c3874c8197 0x9c06182910032) (w 0x1b413e804d0142 0xbc06380ac8197 0xf2406180cb0042 0x284013827d0032)) (q (w 0x87c5d340c380da 0x4740e381750006 0xa063c0b104b6 0xd409681c7065a) (w 0x2c414883c9018e 0x31c646874e818f 0x2e5a063c0b10522 0xf240428079152a))) (q (q (w 0x1c3419a80948197 0x32c04ac7390e9e 0x2c4148802b018e 0x3b654a8104818f) (w 0x3b43a089b50ba5 0x2c4063817d00f6 0xa4405080270186 0x1b400c83c9009a)) (q (w 0x19c036801f008a 0x77c3b480ae808b 0x15c022404d812e 0x34406c84a880db) (w 0x6f40dd810680f7 0x944020803f0182 0x1da438a403f8036 0x1065d387b10f46))))))) (q (q (q (q (q (q (w 0xb5c02089b502dd 0x1f2014c3c90052 0x21403c837105c2 0x106058802b0082) (w 0x2c40258029012a 0x83c07381c716d2 0x6c1288135023a 0x1240158019007e)) (q (w 0x1002014c04500da 0x1e402082830592 0x106058802b0196 0x1d3c38689970e71) (w 0x84409080410e82 0x94c09f814b020e 0xac01f80190052 0x124022813504a2))) (q (q (w 0xa613e801b00da 0x1ec29e88831239 0xae00d820f023a 0x1c01088c9031d) (w 0xc4017802b0162 0x11408e824d038e 0xa402483c900da 0x2b2003c019004e)) (q (w 0xf24017802113d2 0x640038253027e 0x1e0248029004e 0x19c003801f0091) (w 0x7e08d80b0800f 0x35c0398bc10736 0x8613e801b004e 0xb1c06e85f50599)))) (q (q (q (w 0x23404b4029806a 0xe6c30483a10c12 0x840bd802b8a92 0x9f401380d70162) (w 0x33c16340218036 0xefc01a84a90c42 0x9f411c8a8b0a82 0x6c003806900d6)) (q (w 0x2cec25080dc805f 0xbc29e8627058a 0x9f411c8a8b006a 0xbe035801b000e) (w 0x6c13e86210a81 0x3241638a65000e 0x2a2c0348035005e 0x1ac00d827d0472))) (q (q (w 0xbe0108765000e 0x150201fc76502ed 0x11a4189804194be 0x102022c4b701ba) (w 0xfc058804514ca 0x9c01a802f057a 0x6c13e82391516 0xbe010800700d6)) (q (w 0x1063058b9b1201 0x4940528d9d01aa 0x1cc0138021005e 0x8600380f70032) (w 0xf82017c03f0161 0x17d405a839900de 0xd401482c7022e 0x51c1f4402981d2))))) (q (q (q (q (w 0x2e406e842b0476 0xbcc17e83e1022e 0x9c01a80e90052 0x4e4026402980d2) (w 0x7344ab803f8c12 0x9c0148177015e 0x2a2c07b801900e6 0x654595806b0472)) (q (w 0x1c00580b104fa 0xf9c00d80210322 0x1c13e8021032a 0x8fc017400b8036) (w 0x2c13e801b0516 0x80408a400b80ae 0x16c03a40218716 0x73c04d81ba8053))) (q (q (w 0x1dec1128dba808b 0x1146c480499832 0x64059831f0052 0x9c00580bd04c6) (w 0xfc0e640458036 0xa3c16d803c807f 0x6f4044809b01ea 0x2f413180450386)) (q (w 0xf6005801b000e 0x1840558411150d 0xebc0b9801300fe 0x12e0e38092808b) (w 0x19408e4057823a 0xcc44cf817f0456 0xa440668c310006 0x2ce4009802900c2)))) (q (q (q (w 0x2c4304827d04c6 0x2c00d8007008a 0x12cc0034003807a 0x25c01f80ae8053) (w 0xde304803701b6 0xdc030829100ad 0x5b201fc609023a 0xaa022c6090096)) (q (w 0x18414880450306 0xa4058803f0452 0x2c13e82630026 0x9c001801b0032) (w 0xdc2a44003807a 0xa4058801f0736 0xd405e80610072 0x6401e80030382))) (q (q (w 0xe013800b0036 0xc3b28029077d 0x4e02080968007 0x23a4362860b04b9) (w 0xc02e804f01de 0x865b48020803f 0x25c304804d0399 0x7c01080b10c12)) (q (w 0x6c00c827d004e 0x24a200fc003026a 0x1b141ae83d718c2 0x2407281af0d42) (w 0x4c00d805d009e 0x7c00c827d0eca 0x30aa001c003004e 0x26080816d017a)))))) (q (q (q (q (q (w 0x4e06280bf01fd 0x4c4c284c507e9 0x1430480d5000e 0x6c00580090006) (w 0x1c07a80708027 0x4c002860901aa 0x6c00580090006 0x1854399400380ce)) (q (w 0x52c0ce83c70846 0xa340758671045a 0x6c00c806704fa 0x640198002800b) (w 0x2aa001c01b000e 0x1e0518215039e 0x6c03582570375 0x260018059008e))) (q (q (w 0x24003801d005d 0x7404181c300d6 0x2e033801b0006 0x177c1b38099147d) (w 0x2c417a8b9114b6 0xc40e180070032 0x74041806b033a 0x24002800d0376)) (q (w 0x20c0e181bf041a 0x2c001801d0036 0xe54313400380ce 0x369c1c68002800b) (w 0x182c0c28002800f 0x182c01d80028013 0x2d240f582688017 0x3e4418400d9836)))) (q (q (q (w 0x282c04b85a11be6 0x2c400c82330c16 0x1c004827d001a 0x1c92009c00b0006) (w 0x1684419880f1996 0x4c043860b012e 0x2c13e800d0162 0x1c00480190006)) (q (w 0x1d1c2d0836c800f 0x1e2008003000e 0x2da004c1a70d69 0x6cc030400b876a) (w 0x9c5e0400d8362 0x3e00780028027 0x2a009c02d0025 0x2e08980590086))) (q (q (w 0x3d405580770021 0x7c400240118312 0x14c00882e905f2 0x2ea002c18b01ea) (w 0x4602d85850442 0xc69784b3002d 0x5e0018d2f077e 0x1b1200dcd2f077d)) (q (w 0x4c43d440018002 0x16843e987030dc6 0x5c578800300a2 0x43400d401d800e) (w 0x7400180070312 0x7c07d8000803f 0x43408580b10c12 0xc00e80990312))))) (q (q (q (q (w 0x31d435f4001800e 0x44460783550d8a 0x16c57b83bf0012 0x59c0308027063e) (w 0x37c6978bff0032 0x940018af1139a 0x2600381890316 0x9405380050029)) (q (w 0x160c581890032 0x6f4259830303ad 0x1407d82850372 0x62c01280030222) (w 0x1600480070312 0xdec0f1862503ad 0xeec4a78994802b 0x642678003002a))) (q (q (w 0x5402f80fc802b 0x111401d401584fa 0x44013801516ea 0x464140860901a6) (w 0xc00480050162 0x1c0c4818b004a 0x1b042728cfa800b 0x3ec406800d1162)) (q (w 0x226400c84c50036 0x62c01280050132 0x400380030312 0x2c4005809c8003) (w 0x163048da70c16 0x400181a914fe 0x3c0474009800e 0x1c0008003000a)))) (q (q (q (w 0x261a005c27d0012 0x6e40118049032e 0x16402a80470376 0x1c00080430006) (w 0x27c00989e4801b 0x5c6098047001a 0x407a804300aa 0x22c048400d800e)) (q (w 0x4021800b001a 0x2e00c8017000e 0x111404f898100c5 0x22c44cb80e0801b) (w 0x3404080e30152 0x402c80470012 0x2c00c8017000e 0xa142228dfc8013))) (q (q (w 0x64267800b002e 0x402a80430012 0xc002803b000e 0x1b12002c0070002) (w 0x12d405881770b42 0x16400b80050922 0xc0038001008e 0xce)) (w 0x0 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H2_R1_H3_R1_H1_R1_H1_R1.H2 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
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
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z601 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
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
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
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
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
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
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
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
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1296 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1345 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1526 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1627 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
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
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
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
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1970 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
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
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2184 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2310 := (m.upC 44 1 [45, 36, 60] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2321 := (m.upC 44 1 [40, 60, 12] (by decide))
  have Z2322 := (m.upC 44 1 [36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2402 := (m.upC 46 0 [38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2719 := (m.upC 52 0 [48, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z2955 := (m.upC 56 1 [60, 48, 40] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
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
  have Z3075 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3475 := (m.bitC 15 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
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
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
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
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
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
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4051 := (m.pairC 28 0 32 0 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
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
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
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
  intro h80 h91 h95 h97 h108 h112 h114 h117 h125 h128 h143
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := negOk (f:=f) (i:=117) (fun eq => h117 ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u143 := posOk (f:=f) (i:=143) ((endpointIff z 14 (by decide)).mpr h143)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u48 := (R u112 Z2435 112)
  have u61 := (R u125 Z3124 125)
  have u63 := Z3230
  have u127 := Z3231
  have u123 := (R u127 (R u125 Z3253 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u205 := (R u143 Z3460 143)
  have u208 := (R u143 Z3462 143)
  have u210 := (R u143 Z3463 143)
  have u212 := (R u143 Z3464 143)
  have u213 := (R u143 Z3465 143)
  have u215 := (R u143 Z3467 143)
  have u216 := (R u215 Z3620 215)
  have u167 := (R Z3688 u216 216)
  have u170 := (R Z3715 u216 216)
  have u171 := (R Z3724 u216 216)
  have u173 := (R Z3741 u216 216)
  have u214 := (R u213 Z3763 213)
  have u179 := (R Z3791 u214 214)
  have u181 := (R Z3808 u214 214)
  have u211 := (R u212 Z3830 212)
  have u184 := (R Z3831 u214 214)
  have u185 := (R Z3840 u214 214)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3863 u214 214)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3878 u214 214)
  have u206 := (R u205 Z3881 205)
  have u191 := (R Z3885 u214 214)
  have u2 := Z3893
  have u66 := Z3894
  have u136 := (R Z3392 u206 206)
  have u140 := (R Z3432 u206 206)
  have u142 := (R Z3451 u206 206)
  have u151 := (R Z3540 u211 211)
  have u155 := (R Z3575 u209 209)
  have u157 := (R Z3591 u207 207)
  have u160 := (R Z3614 u206 206)
  have good : Claims4 f s2574522 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4118,(R u1 Z8 1),(R u1 Z8 1)⟩,Z1037,(R u98 Z1943 98),(R u63 Z3023 63)⟩,⟨Z310,Z1224,(R u34 Z2126 34),Z3325⟩,⟨Z520,(R Z1443 u91 91),(R u112 Z2369 112),Z3934⟩,⟨(R Z723 u80 80),(R (R Z1654 u95 95) u128 128),Z2753,Z4019⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4151,(R u65 Z116 65),(R u65 Z116 65)⟩,(R u82 Z1103 82),Z1988,(R u108 Z3111 108)⟩,⟨Z345,(R Z1283 u91 91),(R u108 Z2198 108),Z3613⟩,⟨Z579,Z1501,Z2511,Z3953⟩,⟨Z791,Z1764,(R u63 Z2821 63),(R Z4039 u91 91)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1155 u151 151),Z2043,(R (R Z3200 u61 61) u190 190)⟩,⟨(R Z404 u80 80),(R u82 Z1331 82),(R u112 (R u108 Z2266 108) 112),Z3823⟩,⟨Z632,Z1530,(R (R Z2641 u119 119) u123 123),Z3971⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1827 98) 108),(R (R Z2906 u119 119) u128 128),(R Z4060 u117 117)⟩⟩,⟨⟨Z261,Z1197,Z2077,(R u63 Z3242 63)⟩,⟨Z472,Z1401,(R u125 Z2322 125),Z3912⟩,⟨Z663,(R u63 Z1563 63),Z2682,Z3995⟩,⟨(R u18 Z972 18),Z1882,Z2969,Z4083⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4122,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1046,(R u98 Z1950 98),(R u63 Z3030 63)⟩,⟨Z330,Z1228,(R u98 Z2148 98),Z3488⟩,⟨Z542,(R (R Z1469 u61 61) u157 157),Z2375,Z3938⟩,⟨(R (R (R Z773 u80 80) u95 95) u111 111),(R u34 (R u1 Z1663 1) 34),Z2776,Z4024⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4156,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u82 Z1113 82),(R Z2006 u111 111),(R u127 (R u125 Z3151 125) 127)⟩,⟨Z353,(R u18 Z1293 18),(R (R Z2222 u111 111) u123 123),Z3641⟩,⟨(R u108 Z595 108),Z1507,(R u34 (R u18 Z2551 18) 34),Z3958⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2859,(R (R Z4045 u91 91) u117 117)⟩⟩,⟨⟨(R u65 Z221 65),Z1167,Z2047,(R u125 Z3210 125)⟩,⟨(R u65 Z434 65),Z1343,(R u108 Z2273 108),Z3868⟩,⟨Z647,Z1538,(R (R Z2646 u119 119) u123 123),Z3977⟩,⟨Z922,(R u98 Z1837 98),(R Z2911 u128 128),Z4064⟩⟩,⟨⟨Z277,Z1202,Z2094,(R u63 Z3246 63)⟩,⟨Z491,Z1410,Z2337,Z3916⟩,⟨Z688,(R u63 Z1571 63),(R Z2697 u114 114),Z4006⟩,⟨(R u82 Z998 82),(R (R Z1903 u97 97) u117 117),Z2992,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4129,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1070,Z1962,(R u63 Z3037 63)⟩,⟨Z334,Z1235,(R u98 Z2160 98),Z3495⟩,⟨Z551,(R u125 Z1480 125),(R u63 Z2398 63),Z3942⟩,⟨Z778,(R u34 (R Z1729 u2 2) 34),(R (R Z2802 u114 114) u117 117),Z4030⟩⟩,⟨⟨⟨Z139,(R Z4160 u117 117),Z139,Z139⟩,(R u82 Z1120 82),Z2011,(R u127 (R u125 Z3163 125) 127)⟩,⟨Z382,(R u18 Z1306 18),(R u112 (R u108 Z2254 108) 112),Z3703⟩,⟨(R u108 Z611 108),Z1513,Z2594,Z3962⟩,⟨(R u82 (R u65 Z862 65) 82),Z1790,(R Z2881 u184 184),(R Z4049 u91 91)⟩⟩,⟨⟨(R u65 Z231 65),(R (R Z1181 u95 95) u119 119),(R u112 Z2055 112),Z3222⟩,⟨(R u65 Z443 65),(R Z1364 u155 155),(R (R Z2299 u61 61) u173 173),Z3899⟩,⟨Z652,Z1542,Z2656,Z3981⟩,⟨Z941,(R u98 Z1841 98),(R (R Z2934 u61 61) u185 185),Z4073⟩⟩,⟨⟨Z293,Z1213,Z2103,(R u63 Z3268 63)⟩,⟨Z504,Z1432,(R u112 Z2356 112),Z3921⟩,⟨Z705,Z1617,Z2704,Z4010⟩,⟨(R u82 Z1009 82),(R u34 Z1911 34),Z3003,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),(R Z4143 u117 117),(R u1 Z91 1),(R u1 Z91 1)⟩,(R u18 Z1077 18),(R Z1982 u167 167),(R (R Z3092 u44 44) u188 188)⟩,⟨Z341,Z1259,(R (R Z2191 u44 44) u171 171),Z3525⟩,⟨(R Z562 u91 91),(R u125 Z1491 125),(R u112 (R u108 Z2472 108) 112),Z3946⟩,⟨Z783,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R u63 Z2814 63),(R Z4034 u91 91)⟩⟩,⟨⟨⟨Z175,Z4164,Z175,Z175⟩,Z1142,(R u112 Z2039 112),Z3190⟩,⟨Z395,(R u82 Z1322 82),(R u108 Z2259 108),Z3774⟩,⟨Z622,Z1526,(R Z2616 u179 179),Z3966⟩,⟨(R u82 Z901 82),(R Z1795 u97 97),Z2897,Z4054⟩⟩,⟨⟨(R u65 Z238 65),Z1190,Z2064,(R u63 Z3234 63)⟩,⟨(R u65 Z450 65),Z1395,(R u125 Z2310 125),Z3903⟩,⟨Z657,Z1551,Z2678,Z3985⟩,⟨(R Z964 u91 91),Z1867,(R u125 Z2955 125),Z4077⟩⟩,⟨⟨Z300,Z1217,(R Z2114 u97 97),Z3317⟩,⟨Z515,Z1438,Z2362,Z3925⟩,⟨(R Z719 u80 80),(R Z1630 u160 160),(R (R Z2721 u61 61) u181 181),Z4014⟩,⟨Z1023,(R u98 Z1936 98),(R Z3015 u114 114),Z4112⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R Z4119 u117 117),(R u1 Z9 1),(R u1 Z9 1)⟩,Z1038,(R u98 Z1944 98),(R u63 Z3024 63)⟩,⟨Z320,Z1225,(R u34 Z2134 34),Z3328⟩,⟨Z522,(R Z1444 u91 91),(R u112 Z2370 112),(R Z3935 u117 117)⟩,⟨Z724,(R (R (R Z1655 u80 80) u95 95) u128 128),Z2755,Z4020⟩⟩,⟨⟨⟨(R u65 Z118 65),(R Z4153 u117 117),(R u65 Z118 65),(R u65 Z118 65)⟩,(R u82 Z1107 82),Z1991,(R u108 Z3113 108)⟩,⟨Z346,(R Z1285 u91 91),(R u108 Z2200 108),Z3632⟩,⟨(R (R Z587 u44 44) u140 140),Z1502,Z2512,Z3955⟩,⟨Z794,Z1769,(R u63 Z2823 63),(R Z4040 u91 91)⟩⟩,⟨⟨(R Z193 u66 66),Z1156,Z2044,(R (R Z3201 u61 61) u190 190)⟩,⟨(R Z405 u80 80),(R u82 Z1332 82),(R u112 (R u108 Z2267 108) 112),Z3849⟩,⟨Z634,Z1532,(R (R Z2642 u119 119) u123 123),Z3973⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z4061⟩⟩,⟨⟨Z262,Z1198,Z2088,(R u63 Z3243 63)⟩,⟨(R Z484 u2 2),Z1403,(R Z2324 u111 111),(R Z3913 u117 117)⟩,⟨Z664,(R u63 Z1566 63),Z2690,Z3996⟩,⟨(R u18 Z981 18),Z1887,Z2977,Z4091⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4123,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1051,Z1955,(R u63 Z3031 63)⟩,⟨Z331,Z1229,(R u108 (R u98 Z2154 98) 108),Z3489⟩,⟨Z543,(R (R Z1470 u61 61) u157 157),Z2380,Z3939⟩,⟨(R (R (R Z774 u80 80) u95 95) u111 111),(R u34 (R u1 Z1666 1) 34),Z2793,Z4026⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4157,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u82 Z1114 82),(R (R Z2008 u111 111) u119 119),(R u127 (R u125 Z3153 125) 127)⟩,⟨Z362,(R u18 Z1296 18),(R u112 (R u108 Z2250 108) 112),Z3642⟩,⟨(R u108 Z600 108),Z1508,(R u34 (R u18 Z2557 18) 34),Z3959⟩,⟨(R u18 (R u1 Z838 1) 18),Z1779,Z2872,(R Z4046 u91 91)⟩⟩,⟨⟨(R u65 Z225 65),(R (R Z1177 u95 95) u119 119),(R u112 Z2051 112),(R u125 Z3211 125)⟩,⟨(R u65 Z437 65),Z1345,Z2276,Z3895⟩,⟨Z648,Z1539,Z2647,Z3978⟩,⟨Z934,(R u98 Z1838 98),Z2912,Z4067⟩⟩,⟨⟨Z282,Z1210,Z2096,(R (R u63 (R Z3247 u61 61) 63) u191 191)⟩,⟨Z492,Z1412,Z2338,Z3917⟩,⟨(R Z694 u142 142),(R u63 Z1572 63),(R Z2699 u114 114),(R Z4007 u117 117)⟩,⟨(R u82 Z1000 82),(R (R Z1904 u97 97) u117 117),Z2994,Z4101⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4130,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1071 u117 117),Z1965,Z3071⟩,⟨Z335,Z1236,Z2170,Z3496⟩,⟨Z556,Z1481,(R u63 Z2399 63),Z3943⟩,⟨Z779,(R u98 Z1735 98),(R (R Z2804 u114 114) u117 117),Z4031⟩⟩,⟨⟨⟨Z146,(R Z4161 u117 117),Z146,Z146⟩,(R u82 Z1121 82),Z2014,(R u127 (R u125 Z3166 125) 127)⟩,⟨Z383,(R u18 Z1308 18),(R u112 (R u108 Z2255 108) 112),Z3756⟩,⟨(R Z612 u80 80),Z1514,Z2604,Z3963⟩,⟨(R u82 (R u65 Z864 65) 82),Z1791,(R Z2882 u184 184),Z4050⟩⟩,⟨⟨(R u65 Z232 65),Z1182,Z2056,Z3223⟩,⟨(R u65 Z446 65),(R Z1366 u155 155),(R (R Z2300 u61 61) u173 173),Z3900⟩,⟨Z653,Z1545,Z2664,Z3982⟩,⟨Z949,Z1852,(R (R Z2935 u61 61) u185 185),(R Z4074 u117 117)⟩⟩,⟨⟨(R Z294 u66 66),Z1214,Z2106,(R u63 Z3269 63)⟩,⟨(R Z509 u66 66),Z1433,(R u112 Z2357 112),Z3922⟩,⟨Z716,(R Z1627 u160 160),Z2710,Z4011⟩,⟨(R u82 Z1010 82),(R u34 Z1922 34),Z3004,(R Z4109 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z92 1),Z4145,(R u1 Z92 1),(R u1 Z92 1)⟩,(R u18 Z1082 18),(R Z1983 u167 167),(R Z3093 u188 188)⟩,⟨Z342,Z1260,(R (R Z2193 u44 44) u171 171),Z3553⟩,⟨(R Z563 u91 91),(R u125 Z1493 125),(R (R u112 (R (R Z2485 u80 80) u111 111) 112) u128 128),Z3949⟩,⟨Z785,Z1746,(R u63 Z2815 63),(R Z4035 u91 91)⟩⟩,⟨⟨⟨Z185,Z4165,Z185,Z185⟩,(R Z1151 u151 151),Z2040,Z3195⟩,⟨(R Z400 u80 80),(R u82 Z1325 82),(R u112 (R u108 Z2261 108) 112),Z3800⟩,⟨Z625,Z1527,(R Z2620 u179 179),Z3967⟩,⟨(R u82 Z902 82),(R Z1796 u97 97),Z2898,Z4055⟩⟩,⟨⟨(R u65 Z239 65),Z1191,Z2065,(R u63 Z3235 63)⟩,⟨(R u65 Z452 65),Z1397,Z2311,Z3906⟩,⟨Z658,(R u63 Z1557 63),Z2679,Z3986⟩,⟨(R Z967 u91 91),Z1872,(R Z2962 u123 123),Z4078⟩⟩,⟨⟨Z307,Z1218,(R Z2115 u97 97),Z3318⟩,⟨Z516,Z1439,Z2364,Z3928⟩,⟨(R Z720 u80 80),(R Z1631 u160 160),(R (R Z2722 u61 61) u181 181),Z4016⟩,⟨Z1025,(R u98 Z1937 98),(R Z3016 u114 114),Z4113⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z4120,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1039,(R u98 Z1948 98),(R u63 Z3025 63)⟩,⟨Z328,Z1226,(R (R Z2140 u44 44) u170 170),Z3412⟩,⟨Z531,(R Z1445 u91 91),(R u112 Z2371 112),Z3936⟩,⟨Z761,(R (R (R Z1656 u80 80) u95 95) u128 128),Z2767,Z4022⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4154,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u82 Z1108 82),Z1997,(R u108 Z3117 108)⟩,⟨Z348,Z1288,(R u108 Z2205 108),Z3633⟩,⟨(R (R Z588 u44 44) u140 140),Z1503,(R (R (R Z2537 u97 97) u114 114) u117 117),(R Z3956 u117 117)⟩,⟨(R Z802 u48 48),Z1770,(R u63 Z2824 63),(R Z4042 u91 91)⟩⟩,⟨⟨Z194,Z1158,(R u112 Z2045 112),(R (R Z3202 u61 61) u190 190)⟩,⟨Z406,(R u82 Z1334 82),(R u112 (R u108 Z2268 108) 112),Z3854⟩,⟨Z645,Z1534,(R Z2643 u119 119),Z3975⟩,⟨(R (R u82 (R Z916 u66 66) 82) u114 114),(R u98 Z1829 98),(R (R Z2909 u119 119) u128 128),Z4062⟩⟩,⟨⟨Z275,Z1199,Z2091,(R u63 Z3244 63)⟩,⟨Z486,Z1404,Z2329,Z3914⟩,⟨Z669,(R u63 Z1568 63),Z2691,Z3997⟩,⟨(R u18 Z985 18),Z1893,Z2978,(R Z4093 u117 117)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4127,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1052,Z1958,(R u63 Z3035 63)⟩,⟨Z332,Z1231,(R u108 (R u98 Z2157 98) 108),Z3491⟩,⟨Z545,(R (R Z1471 u61 61) u157 157),(R u63 Z2394 63),Z3940⟩,⟨(R (R (R Z775 u80 80) u95 95) u111 111),(R u34 (R u1 Z1668 1) 34),Z2794,Z4028⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4158 u117 117),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u82 Z1115 82),(R (R Z2009 u111 111) u119 119),(R u127 (R u125 Z3154 125) 127)⟩,⟨(R Z374 u136 136),(R u18 Z1299 18),(R u108 Z2252 108),Z3644⟩,⟨(R u108 Z601 108),Z1509,(R u34 (R u18 Z2560 18) 34),Z3960⟩,⟨(R u18 (R u1 Z840 1) 18),Z1780,Z2874,(R Z4047 u91 91)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z1179 u95 95) u119 119),(R u112 Z2052 112),(R u125 Z3212 125)⟩,⟨(R u65 Z440 65),Z1356,Z2294,Z3896⟩,⟨Z650,Z1540,Z2652,Z3979⟩,⟨Z935,(R u108 (R u98 Z1839 98) 108),Z2922,Z4068⟩⟩,⟨⟨Z287,Z1211,Z2097,(R u63 Z3265 63)⟩,⟨Z497,Z1413,Z2339,Z3918⟩,⟨(R Z695 u142 142),(R u63 Z1573 63),Z2701,(R Z4008 u117 117)⟩,⟨(R u82 Z1007 82),Z1905,Z2995,Z4103⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4131,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,(R Z1072 u117 117),Z1970,Z3075⟩,⟨Z336,Z1247,Z2183,Z3498⟩,⟨(R Z559 u91 91),(R u125 Z1482 125),(R u63 Z2401 63),(R Z3944 u91 91)⟩,⟨Z780,(R u98 Z1736 98),(R u63 Z2808 63),Z4032⟩⟩,⟨⟨⟨Z159,Z4162,Z159,Z159⟩,Z1129,Z2017,(R u125 (R Z3175 u117 117) 125)⟩,⟨Z385,(R u82 Z1316 82),(R u112 (R u108 Z2256 108) 112),Z3765⟩,⟨Z618,Z1516,Z2613,(R Z3964 u91 91)⟩,⟨(R u82 (R u65 Z866 65) 82),Z1792,(R Z2883 u184 184),Z4051⟩⟩,⟨⟨(R u65 Z233 65),Z1186,(R u112 Z2057 112),(R Z3229 u128 128)⟩,⟨(R u65 Z447 65),(R Z1367 u155 155),(R (R Z2302 u61 61) u173 173),(R Z3901 u91 91)⟩,⟨Z654,Z1546,Z2665,(R Z3983 u91 91)⟩,⟨Z950,Z1854,(R (R Z2938 u61 61) u185 185),Z4075⟩⟩,⟨⟨(R Z296 u66 66),Z1215,(R Z2111 u97 97),(R u63 Z3271 63)⟩,⟨(R Z510 u66 66),Z1436,(R u112 Z2358 112),(R Z3923 u91 91)⟩,⟨Z717,(R Z1628 u160 160),Z2713,Z4012⟩,⟨(R u82 Z1011 82),(R u34 Z1924 34),Z3007,Z4110⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4147,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u18 Z1083 18),(R Z1984 u167 167),(R (R Z3094 u44 44) u188 188)⟩,⟨Z343,Z1267,(R (R Z2195 u44 44) u171 171),Z3559⟩,⟨(R Z564 u91 91),(R Z1494 u95 95),Z2488,Z3950⟩,⟨Z788,Z1751,(R u63 Z2817 63),(R Z4036 u91 91)⟩⟩,⟨⟨⟨Z186,Z4166,Z186,Z186⟩,(R Z1153 u151 151),Z2041,(R (R Z3198 u61 61) u190 190)⟩,⟨(R Z401 u80 80),(R u82 Z1328 82),(R u112 (R u108 Z2262 108) 112),Z3813⟩,⟨Z628,Z1528,Z2630,Z3969⟩,⟨(R u82 Z903 82),Z1799,Z2901,Z4057⟩⟩,⟨⟨Z244,Z1192,Z2068,(R u63 Z3236 63)⟩,⟨Z455,Z1399,Z2320,Z3907⟩,⟨Z659,(R u63 Z1560 63),Z2680,Z3988⟩,⟨(R Z969 u91 91),Z1875,Z2965,Z4079⟩⟩,⟨⟨Z308,Z1222,Z2117,Z3319⟩,⟨Z518,Z1440,(R u112 Z2367 112),Z3929⟩,⟨(R Z721 u80 80),Z1643,(R (R Z2724 u61 61) u181 181),(R Z4017 u91 91)⟩,⟨Z1027,(R u98 Z1938 98),(R Z3017 u114 114),Z4114⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4121,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1043,(R u98 Z1949 98),(R u63 Z3029 63)⟩,⟨Z329,Z1227,(R u108 (R u98 Z2145 98) 108),Z3475⟩,⟨Z539,Z1447,Z2374,Z3937⟩,⟨(R (R Z772 u80 80) u111 111),(R (R (R Z1657 u80 80) u95 95) u128 128),Z2768,Z4023⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4155,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u82 Z1109 82),(R (R Z2005 u111 111) u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨Z349,(R u18 Z1290 18),Z2211,Z3639⟩,⟨(R (R Z590 u44 44) u140 140),Z1504,(R (R (R Z2539 u97 97) u114 114) u117 117),Z3957⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,(R u63 Z2826 63),(R Z4044 u91 91)⟩⟩,⟨⟨(R u1 Z200 1),Z1161,(R u112 Z2046 112),(R u125 Z3208 125)⟩,⟨(R u1 Z426 1),Z1337,(R u108 Z2269 108),Z3866⟩,⟨Z646,Z1536,(R (R Z2645 u119 119) u123 123),(R Z3976 u117 117)⟩,⟨Z917,(R u108 (R u98 Z1836 98) 108),(R (R Z2910 u119 119) u128 128),Z4063⟩⟩,⟨⟨Z276,Z1200,Z2093,(R u63 Z3245 63)⟩,⟨Z488,Z1407,Z2335,Z3915⟩,⟨Z671,(R u63 Z1569 63),(R Z2696 u114 114),Z3998⟩,⟨(R u82 Z997 82),(R (R Z1901 u97 97) u117 117),Z2991,Z4095⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4128 u117 117),(R u65 Z28 65),(R u65 Z28 65)⟩,Z1063,Z1959,(R u63 Z3036 63)⟩,⟨Z333,Z1234,(R u108 (R u98 Z2158 98) 108),Z3493⟩,⟨Z547,(R (R Z1473 u61 61) u157 157),(R u63 Z2396 63),Z3941⟩,⟨(R (R Z776 u95 95) u111 111),(R u34 (R u1 Z1669 1) 34),(R (R Z2801 u114 114) u117 117),(R Z4029 u117 117)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z4159 u117 117),(R u65 Z130 65),(R u65 Z130 65)⟩,(R u82 Z1119 82),(R (R Z2010 u111 111) u119 119),(R u127 (R u125 Z3162 125) 127)⟩,⟨(R Z378 u136 136),(R u18 Z1303 18),(R u108 Z2253 108),Z3670⟩,⟨(R u108 Z607 108),Z1510,(R u34 (R u18 Z2561 18) 34),Z3961⟩,⟨(R u82 (R u65 Z859 65) 82),Z1789,(R Z2880 u184 184),(R Z4048 u91 91)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z1180 u95 95) u119 119),(R u112 Z2054 112),(R u125 Z3213 125)⟩,⟨(R u65 Z441 65),(R Z1363 u155 155),(R (R Z2297 u61 61) u173 173),Z3897⟩,⟨Z651,Z1541,Z2655,Z3980⟩,⟨Z940,(R u108 (R u98 Z1840 98) 108),(R (R Z2933 u61 61) u185 185),Z4069⟩⟩,⟨⟨Z288,Z1212,Z2102,(R u63 Z3266 63)⟩,⟨Z498,Z1414,Z2348,Z3919⟩,⟨Z703,Z1606,Z2703,Z4009⟩,⟨(R u82 Z1008 82),(R u34 Z1910 34),Z3001,Z4104⟩⟩⟩,⟨⟨⟨⟨Z88,Z4132,Z88,Z88⟩,(R Z1074 u117 117),(R Z1979 u167 167),Z3086⟩,⟨Z340,Z1248,Z2184,Z3500⟩,⟨(R Z561 u91 91),(R u125 Z1483 125),(R u63 Z2402 63),Z3945⟩,⟨Z782,(R u98 Z1739 98),(R u63 Z2811 63),Z4033⟩⟩,⟨⟨⟨Z172,Z4163,Z172,Z172⟩,Z1133,Z2021,Z3177⟩,⟨Z389,(R u82 Z1319 82),(R u108 Z2257 108),Z3773⟩,⟨Z621,Z1520,(R Z2615 u179 179),Z3965⟩,⟨(R u18 (R Z900 u2 2) 18),(R Z1794 u97 97),(R Z2884 u184 184),Z4053⟩⟩,⟨⟨(R u65 Z237 65),Z1189,Z2060,(R u63 Z3233 63)⟩,⟨(R u65 Z449 65),Z1394,Z2309,Z3902⟩,⟨Z656,Z1548,Z2671,(R Z3984 u91 91)⟩,⟨Z962,Z1866,(R u125 Z2943 125),Z4076⟩⟩,⟨⟨(R Z298 u66 66),Z1216,(R Z2112 u97 97),(R u63 Z3273 63)⟩,⟨Z512,Z1437,(R u112 Z2359 112),Z3924⟩,⟨(R Z718 u80 80),(R Z1629 u160 160),Z2719,Z4013⟩,⟨(R u82 Z1012 82),(R u98 Z1932 98),(R Z3012 u114 114),Z4111⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4149,(R u65 Z115 65),(R u65 Z115 65)⟩,(R u18 Z1094 18),Z1985,(R (R Z3096 u44 44) u188 188)⟩,⟨Z344,(R Z1282 u91 91),(R Z2196 u171 171),Z3601⟩,⟨Z565,Z1500,Z2499,Z3951⟩,⟨Z789,Z1763,(R u63 Z2820 63),(R Z4038 u91 91)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4167,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1154 u151 151),(R u112 Z2042 112),(R (R Z3199 u61 61) u190 190)⟩,⟨(R Z403 u80 80),(R u82 Z1329 82),(R u108 Z2265 108),Z3814⟩,⟨Z630,Z1529,Z2636,Z3970⟩,⟨(R u82 Z906 82),(R u98 Z1826 98),Z2904,Z4059⟩⟩,⟨⟨Z249,Z1196,Z2076,(R u63 Z3241 63)⟩,⟨Z460,Z1400,(R u125 Z2321 125),Z3908⟩,⟨Z660,(R u63 Z1562 63),Z2681,Z3994⟩,⟨Z970,Z1880,Z2966,Z4081⟩⟩,⟨⟨Z309,Z1223,(R u34 Z2125 34),Z3324⟩,⟨Z519,(R Z1442 u91 91),(R u112 Z2368 112),Z3930⟩,⟨Z722,(R (R Z1653 u80 80) u95 95),(R (R Z2726 u61 61) u181 181),Z4018⟩,⟨Z1032,(R u98 Z1942 98),(R u63 Z3019 63),Z4116⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
