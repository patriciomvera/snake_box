import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2577932 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 531458844581478422) (lf 893029) (lf 113260167282716)) (node (lf 12013723795) (lf 1679555) (lf 7584211047) (lf 12214362166)) (node (lf 18143888220177) (lf 936862535504150670) (lf 576527280676601944) (lf 15704342618)) (node (lf 1433647) (lf 136903762026649) (lf 3195205) (lf 1433647))) (node (node (lf 13355901063) (lf 1384601) (lf 127558852821190) (lf 1597470)) (node (lf 47830836387863) (lf 1035937878814244998) (lf 132507057856689) (lf 12482986042)) (node (lf 417827) (lf 132505178595533) (lf 8255135803) (lf 16107044965)) (node (lf 96218677297294) (lf 68725718605853) (lf 3285391) (lf 96218677297294))) (node (node (lf 13624270987) (lf 1126003273486385306) (lf 9150666052579048063176) (lf 12483584058)) (node (lf 50029859676187) (lf 129206375243915) (lf 134706483585203) (lf 1876163)) (node (lf 56628540203047) (lf 1728595) (lf 1056831) (lf 136355548954736)) (node (lf 32439284441139) (lf 6376054815) (lf 123154966773776) (lf 32439284441139))) (node (node (lf 96216999387271) (lf 4228243487) (lf 130307900137643) (lf 102266258800686)) (node (lf 8117414157133615939724) (lf 61028331806795) (lf 1103514964915290292) (lf 133054732320846)) (node (lf 15637815465) (lf 16443416725) (lf 8658034801) (lf 15637815465)) (node (lf 8929061901273753084066) (lf 123709890896033) (lf 10201251864) (lf 8929061901273753084066)))) (node (node (node (lf 1597575) (lf 1499317) (lf 1941733) (lf 15369207836)) (node (lf 14161436819) (lf 1876169) (lf 7449960527) (lf 12214550582)) (node (lf 88521223381137) (lf 1712209) (lf 16712016089) (lf 1015898)) (node (lf 2287612463763440320526) (lf 1117015867454554312) (lf 3162443) (lf 2287612463763440320526))) (node (node (lf 84122371432583) (lf 1116992775226982552) (lf 127008761233574) (lf 15033171998)) (node (lf 47832447049751) (lf 15638012103) (lf 132506990739632) (lf 126456320278586)) (node (lf 1466531) (lf 132506252353743) (lf 138004951548090) (lf 1015909)) (node (lf 62125695688721) (lf 123160135106716) (lf 3219847) (lf 62125695688721))) (node (node (lf 112710479126669) (lf 68723570860077) (lf 1925227) (lf 1335382)) (node (lf 32437673615371) (lf 1679437) (lf 1126034063570387122) (lf 16107724912)) (node (lf 127005875314855) (lf 50033618214931) (lf 1007679) (lf 16644014200)) (node (lf 63225610002451) (lf 1843297) (lf 131951059927056) (lf 63225610002451))) (node (node (lf 783705509597364358) (lf 1450145) (lf 1126029664987136170) (lf 11677646894)) (node (lf 3468132018089646800910) (lf 4058644027621966921742) (lf 8121147479) (lf 15033172054)) (node (lf 58827026571307) (lf 4353854988144777773078) (lf 3187075) (lf 58827026571307)) (node (lf 1482931) (lf 1013431976714698912) (lf 126454038577176) (lf 1482931)))) (node (node (node (lf 1335443) (lf 1499289) (lf 4353927054535982596166) (lf 133051376877596)) (node (lf 10182981059645553156114) (lf 1026937276964864194) (lf 7449731119) (lf 128655075131446)) (node (lf 123705863938193) (lf 53331750412305) (lf 8389615723) (lf 128657893703776)) (node (lf 4058562945234340462606) (lf 67626072694811) (lf 3211601) (lf 4058562945234340462606))) (node (node (lf 900812294652502150) (lf 4501284810151336165402) (lf 136905372803303) (lf 16107044894)) (node (lf 1253401) (lf 14564270217) (lf 1085497268139327664) (lf 136351925076026)) (node (lf 1482915) (lf 123709085556881) (lf 4722929499901061333052) (lf 133056342933606)) (node (lf 11879702673) (lf 6510338139) (lf 10939924496) (lf 11879702673))) (node (node (lf 25840603766799) (lf 103916399665309) (lf 4501501009324950700106) (lf 15436374118)) (node (lf 102814874558603) (lf 15906480331) (lf 68727597867123) (lf 1597564)) (node (lf 6715398561535624495238) (lf 133055068520594) (lf 909375) (lf 6715398561535624495238)) (node (lf 102816485367955) (lf 4722803383716452892704) (lf 85772107743256) (lf 102816485367955))) (node (node (lf 114909770817679) (lf 680003) (lf 1941613) (lf 15369355310)) (node (lf 3468267126078467915790) (lf 114912858300615) (lf 7986896951) (lf 15704342614)) (node (lf 129205167055019) (lf 53332287348821) (lf 3277077) (lf 129205167055019)) (node (lf 1482901) (lf 63229100089443) (lf 136349643374616) (lf 1482901)))) (node (node (node (lf 9597689991) (lf 16711606425) (lf 128108608643271) (lf 11677319198)) (node (lf 117108525703317) (lf 56630687883271) (lf 4722875450107926216784) (lf 12214829110)) (node (lf 15100813465) (lf 62128917192777) (lf 8255332443) (lf 15033401440)) (node (lf 96218744414351) (lf 1810525) (lf 3342691) (lf 96218744414351))) (node (node (lf 10403029131) (lf 138001260044443) (lf 136904835915945) (lf 11677319203)) (node (lf 14563877001) (lf 58829979639883) (lf 4501537042520553046098) (lf 1597526)) (node (lf 125356406538402) (lf 132505178546321) (lf 1056891) (lf 133056611369066)) (node (lf 16174686377) (lf 6376087639) (lf 13087408144) (lf 16174686377))) (node (node (lf 25840603750407) (lf 4228341807) (lf 138004616012003) (lf 16644333688)) (node (lf 121508719730829) (lf 15906611405) (lf 136905641320629) (lf 15369617486)) (node (lf 11879653543) (lf 16443416787) (lf 2048222) (lf 11879653543)) (node (lf 133603213631667) (lf 123710025179345) (lf 100065759117336) (lf 133603213631667))) (node (node (lf 7674638256168252833928) (lf 1728707) (lf 131957302051044) (lf 133052584837166)) (node (lf 53328528793629) (lf 113813078204559) (lf 2039929) (lf 1015894)) (node (lf 1053944579064422562) (lf 66526426882073) (lf 3162419) (lf 1053944579064422562)) (node (lf 65424633258023) (lf 8634112179769926238370) (lf 95667980976156) (lf 65424633258023))))) (node (node (node (node (lf 1138823) (lf 4353710854812276670486) (lf 958565) (lf 10469687324)) (node (lf 14161207443) (lf 1745091) (lf 7584211023) (lf 13087719478)) (node (lf 53328528777241) (lf 999913480378728590) (lf 136905641238745) (lf 16107044954)) (node (lf 61026184060967) (lf 136904298930377) (lf 3227973) (lf 61026184060967))) (node (node (lf 13356032135) (lf 2039977) (lf 127558852821158) (lf 13825064990)) (node (lf 47832447000599) (lf 7047028745) (lf 132507057660081) (lf 123157785346106)) (node (lf 811043) (lf 114912858316945) (lf 16846315755) (lf 16108003440)) (node (lf 1450033) (lf 68725987057693) (lf 3309941) (lf 1450033))) (node (node (lf 11476885643) (lf 1126002723126591642) (lf 8855486620552901755048) (lf 1597603)) (node (lf 50031738724379) (lf 129206509461643) (lf 133605898215603) (lf 15436636262)) (node (lf 96218610196615) (lf 50033618231379) (lf 1007735) (lf 16107143280)) (node (lf 63225610018867) (lf 6375989279) (lf 15369109520) (lf 63225610018867))) (node (node (lf 113811198713999) (lf 1548465) (lf 138004481728715) (lf 11677491246)) (node (lf 8117414155484147122316) (lf 61028331806735) (lf 1117027413064843444) (lf 136353267253326)) (node (lf 1384585) (lf 9003002018649834406036) (lf 8658034785) (lf 1384585)) (node (lf 8929043885775664726162) (lf 123709622460577) (lf 10201284632) (lf 8929043885775664726162)))) (node (node (node (lf 1204363) (lf 12282405017) (lf 2007269) (lf 126454307012636)) (node (lf 7748434236364146507923) (lf 1745101) (lf 7449960495) (lf 123157516910646)) (node (lf 10805813401) (lf 53331750412365) (lf 136905574121688) (lf 15033213024)) (node (lf 4058562945784431853606) (lf 1008925627771322520) (lf 3195211) (lf 4058562945784431853606))) (node (node (lf 110511187435657) (lf 1531963) (lf 1908841) (lf 1875998)) (node (lf 100615582834823) (lf 14564335817) (lf 1085497268139327664) (lf 128655343566906)) (node (lf 1859747) (lf 123709085573265) (lf 68727329366109) (lf 1876092)) (node (lf 11879702697) (lf 123160135041180) (lf 83572547584016) (lf 11879702697))) (node (node (lf 112159850864778) (lf 68723570860061) (lf 61030211084363) (lf 1335386)) (node (lf 50029859659787) (lf 5436448843) (lf 1099011914909499570) (lf 16241942642)) (node (lf 127004935774343) (lf 133604958691475) (lf 974959) (lf 127004935774343)) (node (lf 92487031319405306755432466) (lf 4722803383716721393744) (lf 133050571571216) (lf 92487031319405306755432466))) (node (node (lf 927820697673220230) (lf 12617908384) (lf 1062978719843958954) (lf 11677679662)) (node (lf 3468267126628559306774) (lf 4058707078566841499662) (lf 8121147447) (lf 827478)) (node (lf 58827831894059) (lf 4353854988144777674774) (lf 3326211) (lf 58827831894059)) (node (lf 12685058227) (lf 1013431976446263456) (lf 128653061865496) (lf 12685058227)))) (node (node (node (lf 1597587) (lf 2039991) (lf 4353927054535982596134) (lf 136349911810076)) (node (lf 86321931657363) (lf 1630279) (lf 110620845065368920025317422) (lf 131953610063926)) (node (lf 15100813469) (lf 62127843434513) (lf 8389615707) (lf 131956428636256)) (node (lf 97318524510375) (lf 4501428942933745877066) (lf 3318163) (lf 97318524510375))) (node (node (lf 1138699) (lf 4501284809600976371738) (lf 132506789404873) (lf 16241279006)) (node (lf 396334361072549908) (lf 15638012041) (lf 1990771) (lf 12483264570)) (node (lf 1482921) (lf 132505178579089) (lf 4722929499901061201980) (lf 136354877866086)) (node (lf 16174686383) (lf 6510338135) (lf 95667175669776) (lf 16174686383))) (node (node (lf 43432789811215) (lf 12685058205) (lf 4501501009324950700074) (lf 15704809578)) (node (lf 85772310036618) (lf 14832771277) (lf 68727329415253) (lf 13825130574)) (node (lf 8486285992611741450374) (lf 7852433429) (lf 778303) (lf 8486285992611741450374)) (node (lf 133603213615283) (lf 123710025212121) (lf 10200793112) (lf 133603213615283))) (node (node (lf 114910844559501) (lf 811075) (lf 68727060930667) (lf 126455514972206)) (node (lf 1318945) (lf 122609573945543) (lf 7986798679) (lf 16107044950)) (node (lf 129204361715851) (lf 53332287348809) (lf 3293461) (lf 129204361715851)) (node (lf 2007221) (lf 106993846205060452603936802) (lf 10201563160) (lf 2007221)))) (node (node (node (lf 10134610055) (lf 1482905) (lf 128108608643239) (lf 12214255646)) (node (lf 117110136348821) (lf 127007486189767) (lf 4722875450107926216752) (lf 13087752250)) (node (lf 15100813457) (lf 62128917192721) (lf 8255332411) (lf 15435874405)) (node (lf 96768768688294) (lf 53332555817037) (lf 3309929) (lf 96768768688294))) (node (node (lf 11476770955) (lf 846779546229620890) (lf 136905372803273) (lf 11678277678)) (node (lf 7969714099905612644488) (lf 99740291179273090748661770) (lf 4501537042520553046066) (lf 1597530)) (node (lf 1368103) (lf 132506252353681) (lf 1056887) (lf 136355146301546)) (node (lf 132503030800529) (lf 6376087631) (lf 113259361976336) (lf 132503030800529))) (node (node (lf 43433863667727) (lf 4228341791) (lf 130307900334283) (lf 1015843)) (node (lf 6936696433977169445004) (lf 14832738445) (lf 134706483601589) (lf 126457662455886)) (node (lf 1384615) (lf 14832836821) (lf 8658067577) (lf 1384615)) (node (lf 133602945163411) (lf 123710025179297) (lf 102264782405656) (lf 133602945163411))) (node (node (lf 3422724115) (lf 1859779) (lf 130307833233612) (lf 136351119769646)) (node (lf 18144022437905) (lf 122609439694991) (lf 4722911483303528562776) (lf 15033172058)) (node (lf 1053937981793255562) (lf 66526963769369) (lf 3309875) (lf 1053937981793255562)) (node (lf 279253416822489110) (lf 8929260084949279064226) (lf 100066027552796) (lf 279253416822489110))))) (node (node (node (node (lf 1204359) (lf 12282388647) (lf 1876195) (lf 10469720092)) (node (lf 12013756563) (lf 1679561) (lf 7584210991) (lf 113261912113206)) (node (lf 53328528777233) (lf 999913480378695822) (lf 16712114409) (lf 16241279066)) (node (lf 61026049810471) (lf 123709622395033) (lf 3260741) (lf 61026049810471))) (node (node (lf 13745036271623) (lf 2039961) (lf 1044962122311188646) (lf 704542)) (node (lf 47830836371475) (lf 14027399367) (lf 132506789224625) (lf 12483076154)) (node (lf 1368227) (lf 123709085573321) (lf 16846315707) (lf 16242221170)) (node (lf 62125695688749) (lf 123709890928797) (lf 3252619) (lf 62125695688749))) (node (node (lf 13624369291) (lf 1548349) (lf 9150634525732254580904) (lf 13825761358)) (node (lf 32437673615379) (lf 927853687049044106) (lf 1126034063570518226) (lf 15705071722)) (node (lf 127005338443943) (lf 63228026200147) (lf 1007727) (lf 136355683172466)) (node (lf 32439284424723) (lf 15101321423) (lf 126453501706256) (lf 32439284424723))) (node (node (lf 113811198697611) (lf 1548449) (lf 138004481728683) (lf 13087653934)) (node (lf 8117414157133615890572) (lf 61028197523471) (lf 8121147507) (lf 13825441870)) (node (lf 1908905) (lf 65426915254295) (lf 8657969249) (lf 1908905)) (node (lf 8929061900174174208146) (lf 1013431976714764496) (lf 123155503644696) (lf 8929061900174174208146)))) (node (node (node (lf 1335435) (lf 16711606453) (lf 1892455) (lf 128653330300956)) (node (lf 15944596496403) (lf 1876173) (lf 7449927759) (lf 15369420854)) (node (lf 123705863938201) (lf 53331750412361) (lf 2056315) (lf 15369764960)) (node (lf 4058562945784431853582) (lf 1117012018828214424) (lf 3244363) (lf 4058562945784431853582))) (node (node (lf 110512261177481) (lf 4501284810151336230954) (lf 66528037642343) (lf 15435874334)) (node (lf 100065759912082) (lf 15638077641) (lf 132506990543024) (lf 131953878499386)) (node (lf 10773348927599370633250) (lf 132505178595473) (lf 68726792364093) (lf 128658296356966)) (node (lf 97318524493969) (lf 121510263619740) (lf 85771570872336) (lf 97318524493969))) (node (node (lf 1171471) (lf 12685107381) (lf 59930565173323) (lf 15033720928)) (node (lf 50031738740763) (lf 14027432139) (lf 1126033512673722546) (lf 16644595832)) (node (lf 127005875364007) (lf 133055135768770) (lf 974911) (lf 127005875364007)) (node (lf 102816619602099) (lf 4722803383716721393696) (lf 136349106503696) (lf 102816619602099))) (node (node (lf 1187857) (lf 581699) (lf 1126029664986939562) (lf 123156980039726)) (node (lf 3468267126628559306766) (lf 4058707078566841466894) (lf 7986896999) (lf 1876054)) (node (lf 58827026554891) (lf 4353854987594686316566) (lf 3350935) (lf 58827026554891)) (node (lf 16443154611) (lf 1013430876934635680) (lf 131951596797976) (lf 16443154611)))) (node (node (node (lf 873787397950750854) (lf 12282306713) (lf 4353927054535982366758) (lf 10469998620)) (node (lf 99516339626131) (lf 56630687899719) (lf 1974385) (lf 133053121708086)) (node (lf 10805780625) (lf 62128917192781) (lf 8389615675) (lf 133055940280416)) (node (lf 97318524510351) (lf 4501428942933745877018) (lf 3228003) (lf 97318524510351))) (node (node (lf 5033287691) (lf 138001394393259) (lf 132506789404841) (lf 16643981342)) (node (lf 396334361072549896) (lf 8560262142083443769480) (lf 67627817787443) (lf 13826023502)) (node (lf 1876137) (lf 132506252353737) (lf 4722929499900524331068) (lf 15436054630)) (node (lf 132503030849681) (lf 6510338127) (lf 100065222246416) (lf 132503030849681))) (node (node (lf 43433863553039) (lf 103916332548252) (lf 4501501009324950503466) (lf 16107462768)) (node (lf 1286173) (lf 15906513101) (lf 112434676543674628493180980) (lf 13825163342)) (node (lf 8486322021408760414342) (lf 14564368595) (lf 4722915986902753198142) (lf 8486322021408760414342)) (node (lf 133602810945683) (lf 123710025212113) (lf 10939990040) (lf 133602810945683))) (node (node (lf 7674638256168252850316) (lf 1630403) (lf 110016382146554406048989228) (lf 128654538260526)) (node (lf 18144022470681) (lf 114912858267791) (lf 7986798647) (lf 16241279062)) (node (lf 129205167022219) (lf 66526963769431) (lf 3178789) (lf 129205167022219)) (node (lf 16443220149) (lf 106994141370980030466244642) (lf 10469228572) (lf 16443220149)))) (node (node (node (lf 11208351879) (lf 2039989) (lf 128108608413863) (lf 12482723870)) (node (lf 1237015) (lf 127007486173319) (lf 4722875450107926020144) (lf 113262180548666)) (node (lf 1008894837687255184) (lf 101553901283135817486237712) (lf 8255266907) (lf 15436914790)) (node (lf 96768768688270) (lf 68725987057755) (lf 3244397) (lf 96768768688270))) (node (node (lf 10403045515) (lf 1126003273486450858) (lf 136905372803241) (lf 12215148598)) (node (lf 1269787) (lf 129206509478091) (lf 4501537042520552914994) (lf 15033172035)) (node (lf 30239724216359) (lf 8265082710607389065360) (lf 1056879) (lf 15704490090)) (node (lf 16174686353) (lf 6376087583) (lf 9664380944) (lf 16174686353))) (node (node (lf 96216999387275) (lf 4228309039) (lf 130307900334251) (lf 1335420)) (node (lf 8117288054694580748428) (lf 15906480269) (lf 136905641074869) (lf 128656685744206)) (node (lf 15637749927) (lf 16443449557) (lf 8658067569) (lf 15637749927)) (node (lf 133603213598867) (lf 123710025113761) (lf 13087473688) (lf 133603213598867))) (node (node (lf 14161191059) (lf 11953940565911115726914) (lf 131957302001868) (lf 11677958190)) (node (lf 53328528793625) (lf 122609439662223) (lf 576527280676700264) (lf 1876058)) (node (lf 1053944578863022218) (lf 136904298930389) (lf 3350935) (lf 1053944578863022218)) (node (lf 531458844581576742) (lf 8929278099347788546210) (lf 102265050841116) (lf 531458844581576742))))) (node (node (node (node (lf 1335431) (lf 100617260679318) (lf 1908965) (lf 123155772080156)) (node (lf 14161240211) (lf 1745097) (lf 7449960551) (lf 12214517814)) (node (lf 53328528744465) (lf 999912930287337614) (lf 16712114393) (lf 16643981402)) (node (lf 61026049777679) (lf 136904298930329) (lf 3293509) (lf 61026049777679))) (node (node (lf 40133852274697) (lf 16711491737) (lf 127558852591782) (lf 737310)) (node (lf 47830836371463) (lf 14564270279) (lf 132506990739664) (lf 15369453626)) (node (lf 1400995) (lf 132505178595529) (lf 16846250171) (lf 16644874360)) (node (lf 62125695688745) (lf 123709890863261) (lf 3187075) (lf 62125695688745))) (node (node (lf 13624500363) (lf 68723570860085) (lf 9150666052578913616040) (lf 704547)) (node (lf 50029859659795) (lf 1053954476615417994) (lf 1126034063570518194) (lf 16107044931)) (node (lf 100616656707719) (lf 63228026216531) (lf 1007711) (lf 16241361010)) (node (lf 63225878470707) (lf 15034212558) (lf 128652524994576) (lf 63225878470707))) (node (node (lf 113811198697607) (lf 12685025441) (lf 1126029664987136202) (lf 113261375242286)) (node (lf 18144022454295) (lf 4058707078566841499718) (lf 8121147495) (lf 737366)) (node (lf 1400875) (lf 4353854988144777773126) (lf 3162371) (lf 1400875)) (node (lf 7852171315) (lf 1013431976714764448) (lf 15369175064) (lf 7852171315)))) (node (node (node (lf 1597579) (lf 1499305) (lf 61029808136231) (lf 131951865233436)) (node (lf 46731190542357) (lf 1876181) (lf 7449927727) (lf 126456051843126)) (node (lf 10805813393) (lf 62128917192783) (lf 8389615731) (lf 126458870415456)) (node (lf 4058562945784431820814) (lf 67626206978075) (lf 3342667) (lf 4058562945784431820814))) (node (node (lf 756688309946753158) (lf 4501284810151336230938) (lf 108807751488355205353373736) (lf 15704342558)) (node (lf 100065759912070) (lf 15638143177) (lf 132506722107568) (lf 133053390143546)) (node (lf 1384611) (lf 132506252353741) (lf 4722929499901061333084) (lf 131956831289446)) (node (lf 132503030849705) (lf 1826911) (lf 9663922192) (lf 132503030849705))) (node (node (lf 17043571204103) (lf 12685107357) (lf 59930564976683) (lf 15435874339)) (node (lf 102814874558611) (lf 14832738507) (lf 2007157) (lf 1015875)) (node (lf 127005338427527) (lf 116562394103954) (lf 909407) (lf 127005338427527)) (node (lf 133602945179827) (lf 4722803383716721328160) (lf 9664692240) (lf 133602945179827))) (node (node (lf 88520417992841) (lf 614467) (lf 1126029114627145898) (lf 11677769774)) (node (lf 3468267126628559273998) (lf 4058707078016750108686) (lf 7986896983) (lf 15435874390)) (node (lf 102816082649227) (lf 1777753) (lf 3178773) (lf 102816082649227)) (node (lf 1548469) (lf 1859683) (lf 133051108442136) (lf 1548469)))) (node (node (node (lf 2617319431) (lf 16711606441) (lf 4353927053985891008550) (lf 1335326)) (node (lf 117110136283283) (lf 56630687948871) (lf 62129856946257) (lf 136351656640566)) (node (lf 123705863905425) (lf 53331750395921) (lf 8255332459) (lf 136354475212896)) (node (lf 97318524477583) (lf 4501428942933745811482) (lf 3309923) (lf 97318524477583))) (node (node (lf 5033385995) (lf 138001260109995) (lf 136904835915977) (lf 1015838)) (node (lf 10805780617) (lf 1663051) (lf 64329148424243) (lf 704579)) (node (lf 1876149) (lf 123709085524113) (lf 4612235521360850026556) (lf 131957099724906)) (node (lf 11879653521) (lf 6510338079) (lf 102264245534736) (lf 11879653521))) (node (node (lf 25840603750411) (lf 4228341815) (lf 4501501008774590709802) (lf 16241680498)) (node (lf 33537319477275) (lf 14027432077) (lf 136905641320661) (lf 123159127523406)) (node (lf 7046766631) (lf 14832804051) (lf 2056415) (lf 7046766631)) (node (lf 102816619585683) (lf 123710025212065) (lf 95667712540696) (lf 102816619585683))) (node (node (lf 7674638256168252850312) (lf 1663171) (lf 132507057873101) (lf 131953073193006)) (node (lf 18144022470673) (lf 122609439695047) (lf 7986667575) (lf 16643981398)) (node (lf 837765199679471754) (lf 53332287348761) (lf 3326245) (lf 837765199679471754)) (node (lf 1499191) (lf 133606435250403) (lf 10940022812) (lf 1499191)))) (node (node (node (lf 13355835527) (lf 16711590041) (lf 127008828350631) (lf 548894)) (node (lf 30238650343447) (lf 927851487757353094) (lf 132507057856721) (lf 12482953274)) (node (lf 352291) (lf 123709085573325) (lf 8255266875) (lf 15705350250)) (node (lf 96768768655502) (lf 53332555816989) (lf 3211631) (lf 96768768655502))) (node (node (lf 11476787339) (lf 1126003273486450842) (lf 132506789159081) (lf 12482723875)) (node (lf 32437673631771) (lf 113813212455051) (lf 4501537041969656250418) (lf 15033983072)) (node (lf 30239724199943) (lf 8855378520966094717072) (lf 1056863) (lf 133057014022256)) (node (lf 1466419) (lf 6376054863) (lf 9664413712) (lf 1466419))) (node (node (lf 113809185431691) (lf 4228309023) (lf 138004616011947) (lf 100067235512366)) (node (lf 8117414157133615939732) (lf 1695823) (lf 1117027414004498612) (lf 131955220676686)) (node (lf 1450153) (lf 16443482325) (lf 8658067553) (lf 1450153)) (node (lf 6863008549520194945170) (lf 123709890961617) (lf 113259898847256) (lf 6863008549520194945170))) (node (node (lf 10403111059) (lf 1646787) (lf 7584211051) (lf 102266795671606)) (node (lf 53328528793617) (lf 999913480378728646) (lf 576527280676700248) (lf 15435874394)) (node (lf 7315365933) (lf 123709622493337) (lf 3178821) (lf 7315365933)) (node (lf 531458844581576726) (lf 827491) (lf 13087506460) (lf 531458844581576726))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d2e24084830db5 0x10423a6c2ab0521 0x1214339474f89ce 0x123c33b47518e5e) (w 0x6323a8c7510902 0x50420b475380a2 0xc8e19183028eab 0x334351475780c6)) (q (w 0x1d6e1fb84208eb3 0x1d7621684e709f5 0x1d7e37f80cd0d51 0x15523b0c5210aa9) (w 0x57422347638902 0x1d9e27584fc8ecb 0x1da618282cd0e99 0x62a3b5c1710341))) (q (q (w 0x5c430e476d8282 0x10ac27d476f8c32 0xc6c08383d08ee3 0x147428f86a08ee7) (w 0x139c27486ee8eeb 0x11fc243872e8eef 0x1ccc27986f68ef3 0x33407647778eee)) (q (w 0x19ec27486688ef7 0x13a427b86968efb 0x1bdc27586868eff 0x1da418347818efe) (w 0x139c275868e8ed3 0x1a5c27a87328f07 0xedc31347838f06 0xef431447858762)))) (q (q (q (w 0x6323c2c7850df6 0x77400a478782d6 0x169c2bc47898252 0x1e2e0f984e28af3) (w 0x1e3625782d50951 0x156c3c7c42d0a01 0x104236479189ce 0x27c0774793833a)) (q (w 0x1e5e12f80fd0f2b 0x129a3ccc1e903bd 0x534211479b8652 0x1e7e12786b28f3b) (w 0xfaa3d0c21b0271 0x192400a47a38652 0xcd41f547a58d72 0x1ea61dc86268f4f))) (q (q (w 0x1aca3d5c2570c39 0x523d6c6a10a26 0x52325c6bb0c96 0x523d7c65d0da2) (w 0x52326c64d0d7e 0x1e82320c69b0c82 0xc7c14847a18442 0x1ece0df822e8f63)) (q (w 0x1ed630d84f70c49 0x18f6341863d0029 0x1a5a3dbc14d040d 0x1ee6345868706ea) (w 0x1976395865d0271 0x19f23ddc50f0a65 0x4e23dec65d0356 0x9f2324c6ed0c92))))) (q (q (q (q (w 0x13a435847bf8afe 0x13a431a47c18d3e 0xe1c3c047c38c4a 0x186c27586348f8b) (w 0x18c424186228f8f 0x4b42b685768f93 0x15de01e81a08adb 0x1f2e202840b098d)) (q (w 0x1f3611f80430479 0x1f3e293817108d9 0x1f4634584eb0e2d 0x15623e9c3f708d1) (w 0x156c31b47d5878a 0x1b9419487428faf 0x1bcc21886ee8fb3 0x157c2ad87168fb7))) (q (q (w 0x15842b287168fbb 0x18cc1a386268fbf 0x51421a84268fc3 0x19cc21886768fc7) (w 0x17cc2ae85ec8fcb 0x18641e086688fcf 0xbfc02080688fd3 0x9d415047eb860a)) (q (w 0x9dc16782908fdb 0x1c023f7c3e905fe 0x1dd63ba86ab0a42 0x1fc636184810d91) (w 0x1fce30c825b0cc1 0x1fcc13082590c39 0x1ea63d4862484b3 0x1ea41e083bd0dcd)))) (q (q (q (w 0x18c423f862e8f53 0x1fde0a681a08feb 0x1fe6316848d0c45 0x1fee39883470dfd) (w 0x1ff631184890c5d 0x10a23f0c5250fc1 0x1f223ffc27504f6 0x902400c7f90862)) (q (w 0x15de2ab816f0aee 0x200e31d86650029 0x2016369848d0ddd 0x191635a86450029) (w 0x201e30380c10df5 0x2026202840b0989 0x202e032816f0339 0x54a406c261031d))) (q (q (w 0x5742574153824a 0x12a41568444901f 0x120439b4811895a 0x13b437a4813890e) (w 0x2fc305481589e6 0x206635488178c5a 0x1f7c38985630e81 0x9340e6823c8fbf)) (q (w 0xaac15784ae9037 0x1cdc2458676903b 0x121423f8674903f 0x11b41fe481f903e) (w 0x19ea410c00f008a 0x1c42411c66906ea 0x1bea412c66d0916 0x209e30387190742)))))) (q (q (q (q (q (w 0x20a620482d508f9 0x13fa415c0a30401 0xa74182482d89a2 0x20c61bc84fe905f) (w 0x11ea419c1c7045d 0x59425784a905aa 0x10b424c4835826a 0x20e61bd84fe906f)) (q (w 0x12ea41dc4730a5d 0x7bc12a483d838e 0x20fe204847a84ab 0x21060f481ef047d) (w 0x642421c24b0a69 0x169c2b3484582d6 0x4b40008575108f 0x5a60b4816d1093))) (q (q (w 0x18d2425c42b09f9 0x1eea426c63709a2 0x159c000484f8496 0x11cc29a45698ad2) (w 0x214e184849c90a3 0x7fa42ac1c70459 0x4ec1004857837e 0x216e0a0820090b3)) (q (w 0xfea42ec3270521 0x11ba1fdc12b080a 0x11ba42fc043008a 0x7f2430c03f0082) (w 0x5040c74863838e 0x219e04f81fe90cb 0x672434c1c703fd 0x169c2c4486b82b2)))) (q (q (q (w 0x21be05181fe90db 0xf92438c4d10dc9 0x10ac28048738652 0x21de0b3845490eb) (w 0x54a43cc4730939 0x10b427e487b82b6 0x21fe1ad829090fb 0x129c25681610889)) (q (w 0x220e19484ac9103 0x12e2442c3830521 0x11c4297488789a2 0x1382445c4a71113) (w 0x13f2270c50b03e6 0x1540c6488d89a2 0x22460e384bc911f 0x110e28581650885))) (q (q (w 0x1ec2449c3ef08a1 0xca417f47b1864a 0x225e2938466912b 0x5243dc87b040d) (w 0x9aa2eac5dd0baa 0x211c2bf489983de 0x94423c27d0002 0x2d4047808d004e)) (q (w 0x2122012c1010166 0x52013c1c1038a 0x57c114408d825e 0xcd4148408f84d6) (w 0x142c20584e0825f 0x7160ec82068383 0x21261f582d307cd 0x226e142828b071a))))) (q (q (q (q (w 0xf9a44ec1d90485 0x80a44fc3e90556 0xab41f548a18282 0x22961d085349147) (w 0xa7a1fcc40507f1 0xa2c1d548a7854e 0xc6c1e843a98752 0x7bc0ad81388757)) (q (w 0x22a60ec823f040e 0x19aa455c35f0989 0x59428548ad8a42 0x151e2a380ea915f) (w 0x3aa458c4eb1071 0x22d61e088b38142 0x22de29281d90999 0x22e608d833107d1))) (q (q (w 0x155245dc4e50aa9 0xd1c1ca48bd8abe 0x109a460c521117f 0x1312461c2ad054a) (w 0x2fc45a48c587ee 0xf9c088833e918f 0x2326145828707ca 0x12a223dc2d908f5)) (q (w 0x11cc22848cb8372 0x2252466c51108fe 0x10c42574895878a 0x234612d80ea919f) (w 0x3341cb48d3819a 0x13c23f831c91ab 0x16242c880010576 0x16042d385a90ace)))) (q (q (q (w 0xb2c01a827d0afe 0xd0c423403585c6 0xdfc148404f8692 0xdf444242e3870a) (w 0x4be197812e863b 0x147415c80c1072d 0xd2623d84a68687 0x8f22b3c2b908ad)) (q (w 0x3b22bfc1ed03ea 0x2fc075458180a6 0xdec280458984b6 0x15622d3c42d0b23) (w 0x3dc2e848478a4a 0x6401848858b56 0xe5a018c07900ea 0x68246bc513073a))) (q (q (w 0x743f5486b90d6 0x12442aa48d9860a 0x15ac2be858e91b7 0x1552000c0010576) (w 0x15ae3a8867309ce 0x19aa2bec1d9098d 0x12bc23e458f8a26 0x1334102815102b2)) (q (w 0xaa4152834f0846 0x148c234829f050e 0x136c09c48dd87ee 0x237c10284c691bf) (w 0x23860ae85230522 0x138a471c665069d 0x239626284cd03da 0x2384143843711c6))))))) (q (q (q (q (q (q (w 0x1084214815d02a2 0x148c33286710c76 0x144c29748e187ee 0x237447048e3873a) (w 0x18ec23782c30582 0xfdc29186650ce2 0x136c0ef42c18016 0xb0426284cd02ea)) (q (w 0x2c291863b07ee 0x2386051836a91bb 0xdaa473c09d06d5 0x14c17748e986f2) (w 0xa5c47442ef8b66 0xebc30c809f0cd2 0x175c27588dd0ce6 0x30407548e98cbe))) (q (q (w 0x23b602980ee91d7 0xc2418984af0ced 0x19c431d87a091df 0x4e2474c66711d2) (w 0xdaa478c8af03d2 0x197c27a88f3875e 0xe0405185d691eb 0xdbc334829711ea)) (q (w 0x18ec26b84c911e2 0x19cc32f85230ce2 0x23de2ad867c91eb 0x19ea47cc0a906d5) (w 0x237433388f511d2 0x23ce479866891d3 0xf3447ac39d0cf9 0x175c47ec0fd11f7)))) (q (q (q (w 0x1324478836f0702 0x148c338863b09ae 0xf14336866b075e 0x169c33b48ff8c32) (w 0x19b402f8301065a 0x13c1b4405f878a 0xf4405483af062e 0xa5414c805f0b66)) (q (w 0x18e433180fd11e6 0x13d401983af0cde 0x2a41e2866d0cd6 0x175a019c6690c32) (w 0x208c019804f8f42 0x19c431d88ff0cf6 0xce1e2866d0ce6 0xcc02fc55f0cf9))) (q (q (w 0x23a41e282a10cda 0xce46e865f0cca 0xe042eb80fd1169 0x18ec26b84c911e2) (w 0x97c14ac5230ce2 0x16cc19688288533 0x3f4027431781fe 0x97c05480ea8b4f)) (q (w 0x237607e86188f43 0x1554474c5130cf9 0x19ac30c825f11e7 0x148c0ba889c91ff) (w 0x240e21a84229203 0x136c09c847d0292 0x19c431d83f7098a 0x1d82482c28b0a46))))) (q (q (q (q (w 0xf32483c66104b2 0xa5430c490986f6 0xf3214ac3c50cda 0xebc47d490b873a) (w 0x23ee33583c50cda 0x3f4486c2110bad 0x33414a882311f6 0x19ac30c82590cda)) (q (w 0x24043308669078a 0x23ee12c8554852b 0x198427983af115a 0xa543348667091a) (w 0xcc48286731202 0x175c46e88b2852b 0x23c40ec838104b2 0x19c431d84d70992))) (q (q (w 0x186405e83af0a46 0x19b41d783d0915b 0x208c18b8309078a 0xc0430c866d115a) (w 0xc5e01e8669078a 0x132426d820f0271 0x19ac483852303b2 0x13cc1d786710c76)) (q (w 0x19cc3348667091a 0xa8414a8317120a 0xce01989050cca 0xc7402fc05f0cd9) (w 0x19ec26b84c911e2 0x18ec019829591ee 0xa2c29186650ce2 0x90412285308067)))) (q (q (q (w 0x175a18bc63b03be 0x240447d48ad81fa 0x23dc2738513062e 0x135c246867b0cfa) (w 0x133433984cf09b6 0x199c33582c1098a 0xb0c023804508b6 0x11c4291800b0066)) (q (w 0x33414c4033875e 0xa2c18e866d0c32 0x135c26488f10cca 0x18ec33886690a46) (w 0xb0614b836a8533 0x1e2433082990cd5 0xcc29184d70992 0x117412142998cca))) (q (q (w 0xc5e2918789099a 0x19b405485a711a5 0x18ec1e2866b0c32 0x22ce33483af0ce2) (w 0x199c24687610cd5 0xc5c33082571166 0x19ec2758665075e 0xe7429748b38ce6)) (q (w 0x19ac471866c91bb 0x19aa480c471078a 0x123447f48e391c6 0x133c33e89010cce) (w 0x19cc45980850992 0xcc00a83af0a46 0x19ec275863b0cca 0x1e240bb42998532)))))) (q (q (q (q (q (w 0x148c266846f1167 0x19c431d829491ff 0xa5614585230cca 0x19941d78317120d) (w 0x1fc43d431789ce 0x199c335848d062e 0x19f4471866d078a 0x132426784d70cf6)) (q (w 0xa5414c865f03b6 0x148c47f83f70ce6 0x1994019801508e2 0x237433642998c76) (w 0xc5e28a83c50cd6 0x19cc471c48d0aa9 0x23dc18b82c491ff 0x1e2433d867d0cc2))) (q (q (w 0x131426684cf09ae 0x1994019829908b6 0xce14584710a46 0xebc33588fd0c31) (w 0xc741c0866d0bae 0x135c26488f106de 0x148c33286710c76 0x169c1e642998516)) (q (w 0x1864336882311ea 0x19c431d83c50cd6 0xebc4794317875e 0x51c46f48f389ce) (w 0x148c0ec81c50992 0x237e28a8554828f 0x19c431d88e7028d 0x241a473c4e7120e)))) (q (q (q (w 0xde42eb80ab028e 0x139c338863b11ce 0x97c47940ab8cd6 0x19ac30c80ab0cbe) (w 0x199c2468669052e 0xebc14c867b062e 0x197a055c6730066 0x52c481414784be)) (q (w 0x108a0a5c13908fa 0x136c0a542998046 0xa2c29183f7098a 0xc5c14a80aa862f) (w 0xce338863b0066 0x1562055c75d0ced 0x10b43a742958a46 0x1d7633b8751062f))) (q (q (w 0x4e2019c0330529 0x11c446e48e7915e 0x23ce33e8513099e 0x219a3aec75d0ce5) (w 0xc241e7486784be 0x24061ce83ca91fb 0x16cc482c0ff07a1 0x243e2898554920f)) (q (w 0x5da488c1750f11 0x1552489c1df0016 0x2ac339491584be 0x245e14b82e68157) (w 0x246612580c3045d 0xa5c333491b8bf2 0x7c17f491d8eba 0xc241e5491f8606))))) (q (q (q (q (w 0x17e41d083969243 0xbfc48f82a09247 0x249e3a88914924b 0x1552150c2a10601) (w 0x24ae12c892989e6 0x5da496c42b0931 0x23ea497c03f1222 0x144c48a493183b2)) (q (w 0x2454498865e922b 0xdaa498c6190a26 0xdbc1c385d70142 0x97c0ec865e9267) (w 0x1574498493584b2 0x19cc27987510cee 0x136410b81389263 0x132448a865f0f16))) (q (q (w 0x186433484f31262 0x148c31d8295075e 0x19cc33e86770aba 0xcc14884770ea2) (w 0x245633586710cca 0x8c0a489111225 0x138c21c84210846 0x133423781ed0272)) (q (w 0xb4448a83f7098a 0x19c431d80330522 0xe52019c5230cca 0xd642214913819a) (w 0x157c1d889208887 0x37c2fc4915873a 0x3cc12280bd01ae 0xa4418e844281af)))) (q (q (q (w 0x24c615b83928887 0x24de33984f30cd1 0x96412f88a90cbd 0x186429186710c76) (w 0x144c04180870aaa 0x1994335834f1153 0x1d4414a83af0066 0xa2c33b8565126e)) (q (w 0x19c423e49398cfa 0x22a433e49399272 0x22a6332828b069e 0x24dc3a883af0066) (w 0x16ca49dc2950cd6 0xc2447783ed022e 0x126c0d183c50cce 0xd9c1bc85d70932))) (q (q (w 0xd5c33d8441085a 0x24ec148844306aa 0xd0423886650ce2 0x1d4433b83af0066) (w 0xf143338297126e 0xa5449c866d0cd2 0x157433e44418ce6 0x110633b84410933)) (q (w 0x18ec24dc21d11cd 0x11dc148835906aa 0xcc33886650882 0x19c431d85a691cf) (w 0x1864477c3cd0b4f 0xe7447389379046 0x19f43358295075e 0x24e6279836691cf)))))))) (q (q (q (q (q (q (q (w 0x19ec49c8379009d 0xf1433382970936 0xd0431d88e70cda 0xd641aa8295075e) (w 0x110423b82910cd2 0x19cc01986710cca 0x239e41183cc809f 0x13c47b849b0cf5)) (q (w 0x11dc148835506b2 0x1994338863b0882 0xa2c23e404f8066 0x56c2114441869e) (w 0x4e249cc4390937 0x5dc237493b89b2 0x160e2c1827c927b 0x23cc26380890881))) (q (q (w 0xcc02783f70a46 0x24ea479c6710cca 0xa7c26384210872 0xfdc29180050112) (w 0x23cc33683c50882 0x19c43328033009e 0x110633582950c76 0x10842118023053d)) (q (w 0x10843b284289277 0x23ce479866a8ecb 0x4cc1a7828b0295 0x24ec14f8447000a) (w 0x199431d8295078a 0xfdc22087650066 0x23cc3368671009e 0x23ce218850a8883)))) (q (q (q (w 0xb0c237892f0605 0x24be1fb8523002a 0xa74214801d0609 0x24f2497c3f7125e) (w 0x544214493d858a 0x74c49e8003053e 0x24ec21a8139039e 0x245249ec3f70a46)) (q (w 0x21cc497866d1046 0x245633e86650c76 0x19b41ce882311dd 0x24f448a83c50c32) (w 0x19ac3f484c711e6 0xd2c1aa835906ae 0x110423b867d0522 0x148c33286710c76))) (q (q (w 0x110602783f70066 0xc7414883590a15 0x19dc33684770862 0x19ec33e855d0abe) (w 0x19c4027844111ee 0x1862019c0330cca 0x27c075404f915a 0x22b615e89248883)) (q (w 0xe5a477c2910f62 0x1d442aa4915817a 0x24f633984f3125f 0x132249fc1110b65) (w 0x249a4a0c4d9039e 0x249e289867309e6 0x249c4a1c2130cbd 0x19a433b84990c32))))) (q (q (q (q (w 0x24fc1f64927875e 0xa5249fc3090626 0x249e33e866b124e 0x15524a2c39d0cd5) (w 0x97c4a3c513077a 0x1d763ae867a9293 0x13ea3a7c2970e9d 0x13ee21684e70ac2)) (q (w 0x252e2738561128d 0x197c0ec878b0991 0x18644a5825904be 0x19ec33985230ce2) (w 0x249c3a886770cfa 0x3f41e649278cd6 0x105c0ab842e9297 0x7543cc41578822))) (q (q (w 0x13644a084c903a6 0xc84253843d0272 0x199414889270a46 0x105e31d86710066) (w 0x16ca217c05305d5 0xf2c1888941837a 0xebc49083af095a 0x19f4336839d0abe)) (q (w 0xfd40ab43118066 0x161c2c985970b36 0xc441b9837104fa 0x123433484f3052e) (w 0x198c33684170cce 0x1124259866f0c72 0xa5424a82c90ce6 0x1994148892709f2)))) (q (q (q (w 0x87409c41578ce2 0x55c19784a7087a 0x199414880330c76 0xf3a0abc9270ce2) (w 0x19f433d8563073a 0x16cc1d7861901fe 0xc2409783330cda 0xcc14a81571102)) (q (w 0x249c33886650522 0x16cc02982ec82af 0x55e0ab866a8623 0x23521fac0ff1281) (w 0x252c2eb44178a42 0x1864478836f0702 0x1324338863b073a 0xebc291815709ae))) (q (q (w 0xa5c2084587852a 0x199c215848d0823 0x19b418e83c50a16 0xa2c33286710b0e) (w 0x55c26b84c507de 0x19a427982950a46 0x30c1cb45878ce6 0x161c33e45978a42)) (q (w 0x19b418e88f08b0f 0x1994338863b0abe 0x19f426b84c90516 0x166c2c3866a8b37) (w 0x22022c3c1570a46 0x15aa055c0ab1242 0x24d430c456b8a26 0x1d3e216874e8b37)))))) (q (q (q (q (q (w 0x119c46ac0470589 0x35c29948f188d2 0xe7428983cd11ae 0x51e0a3861881af) (w 0x18642cd89470cf9 0x19ec47b84e70cd6 0x13243338673091a 0x19f42738946924f)) (q (w 0x24d647b86730ea2 0x2204184832d120d 0x166c3368823126a 0x249c1e2866b0c32) (w 0xebc29186710992 0x161c33d88f7052a 0x247433949078066 0xcec1848310923b))) (q (q (w 0xfbc48e88810623 0x23c430c848d052e 0x199433883c50cce 0x24761d786730cf6) (w 0x208c335839d0155 0x133c33e891d0cda 0x148c3388669120e 0x23dc14a83af0516)) (q (w 0xcc0ab85870cf6 0xfa41ad83ea8157 0x161e127823e82af 0x1d9446a829d1165) (w 0x1334262828b09ae 0x199416248b3808e 0xf1443948d5808e 0xd7c45988d5120f)))) (q (q (q (w 0x19c431d828b06ba 0x4e2459c4c50cca 0xaf4472893b0872 0x199433888b30522) (w 0x133423384c503da 0x148c05587d307ee 0x35a31dc63b0066 0xec426284cf1046)) (q (w 0xd7c26b867d0cd6 0x119c15b84c506c2 0x2ac291803307ee 0x24ea06bc63b0cda) (w 0xaf426288e50a0a 0x19c433280d70522 0x148c01983f708ce 0x10c425340d78156))) (q (q (w 0x23942ae867706c3 0x22cc14882cd0cfa 0x35c02f86650ce2 0x2ac1fb87d308ce) (w 0x155202fc0330a46 0x166c2aa40ab8aba 0x18ee060839481af 0x19f428985f90776)) (q (w 0x19c4221875c9167 0x1d7633982970cca 0x1d7418882131101 0x186414b825f0cbe) (w 0xfbc2ac83c50cce 0x148c2a8859b098e 0xa441ac86730066 0xc4602f86710cca))))) (q (q (q (q (w 0x144c33984f311c5 0x199c439892e8ebb 0x19cc33484f30eba 0xa441ab83550fd2) (w 0x19ac28986710cca 0x186424689468ebb 0x19f43ae83c50cce 0x19a4279805f0622)) (q (w 0xc463f4866b0ce6 0xfe21fdc27b07f5 0x4a40f243f98256 0x546092815083cb) (w 0xff21a7c279069d 0x9d414f43fd8256 0x78e09481e2853f 0x5e20bbc12702ed))) (q (q (w 0x49c0be4179824e 0x5ee093817a82fb 0xd32162c2770589 0x9e41a8434d84f2) (w 0x556092815486a3 0x78226fc40b09bd 0x4a40ef41e18252 0x1d76205878a83bf)) (q (w 0xb1a271c40b09c5 0x101c22342c784ee 0x11f6204847c888f 0x111223cc40908f1) (w 0x4a43cc4445880e 0x1e6613a88a68f17 0x13523e9c5230fa5 0x9bc15d44038806)))) (q (q (q (w 0x48609081ca8577 0xfca0e5c40108e9 0xedc3cb41238246 0x10062b188b087e7) (w 0x235a23ac3bd11a5 0x15943b944d58762 0xeae2b283aa8ee7 0x23cbc3a51191)) (q (w 0x4ac410400184de 0x5a608f816884df 0x231a410c25f03fd 0x144c1c9487384b6) (w 0x16061e18580914f 0x3aa458c3b11215 0xec41ca43b7876e 0x232627b88f8918f))) (q (q (w 0x23823f7c3c50fdd 0x13dc2aa48d386ee 0x235e1e0893291ab 0x11d20a5c0070295) (w 0x15d409648e181f6 0x9f62c2827c825b 0x162a249c59f0925 0x16942ca45758b52)) (q (w 0x160e2d285828b0b 0x15ca13ec5a104f9 0x49400a45738b26 0x4c60988014824b) (w 0x52095c12b0029 0x4a400a4127824e 0x162e30b80148253 0x522c9c6510029))))))) (q (q (q (q (q (q (w 0x195400a45958cae 0x16862fb80148b3f 0x522d2c6590029 0x16c400a45a98ca6) (w 0x1e0038138802b 0x4e2006c00d0271 0x190c09c40118022 0xffc13981228273)) (q (w 0x9ce13d83f88247 0x4aa1fec40507f9 0x1b0409c412b84f6 0xffe310858a8273) (w 0x16522c5c6c30b25 0x1b242cf45938d96 0x167e2ff85a08b2b 0x16a22d0c6cd0b49))) (q (q (w 0x16e400a45a58d8a 0x16a61e087a0802b 0x9ba20bc3bd082d 0x3fc2c0426f8086) (w 0x17de2af88b08b63 0x23022ffc3c11191 0x13dc46946178772 0x52e204814a8c87)) (q (w 0x197c14b80a306d9 0x89410986670bae 0x157433d8677120e 0xd5c1a083110ab6) (w 0x19a427987e906aa 0x17c148867d0ce6 0x22a4188c6710cca 0x194633984f300be)))) (q (q (q (w 0x19aa329c29305fd 0x199c24683af0ca2 0x19cc14a8669078a 0x197c054836c8ca3) (w 0x5840a982070cab 0x19dc19784ad094e 0x22414b86510932 0x186427980050106)) (q (w 0xf14334834f0cce 0xd040198295075e 0xc44145867300be 0xc46044834e82a7) (w 0x22426385050eb9 0x24ec162828b069e 0x119c0238295078a 0x17c0a983f70fa6))) (q (q (w 0x54e33285230066 0x1552328c2b9122d 0x19ac28e84870fd2 0x194624386508caf) (w 0x147432cc4870aa9 0x19a427981530cea 0x194433347a18ce6 0x2202328c3090652)) (q (w 0x121c47d48a9907e 0x54c33a866b0a3a 0x19cc33484f30fd2 0x19941fc84c50a4a) (w 0x21bc33448c182a6 0x84c112865f0bae 0x14ec2a0855b0cf6 0x132c0df867d1182))))) (q (q (q (q (w 0x23060a9866507f2 0x195a464c84704b1 0x19f42ad867309ce 0x230426b867b1192) (w 0x19d433286710522 0x1944221465782a6 0x23243d088f70cf6 0x19d4335867307ca)) (q (w 0x19a41aa835702a6 0x19c414886570fd2 0x149412c44438cca 0xfe42cd84c70ca3) (w 0x4a232bc1530cca 0x22d2094c00d000e 0x1e862eb8619019a 0x1552460c3bd0c31))) (q (q (w 0x30c2fc48d38a3a 0x23e61cc83a7072a 0x121c33487e91251 0x19d4335851d0ce6) (w 0x12b247dc65702a6 0xf94134891785b2 0xd2248ec32f1092 0x24a619789278a12)) (q (w 0x24a41f481131235 0x19dc33d832f123a 0x19f4330855d0ab6 0x13142658525037e) (w 0x246e33a851d0ce2 0xe8420b82b90ccd 0x44c2fc86190fd6 0xcbc47c88b907d2)))) (q (q (q (w 0x19f4330855d0cee 0x2243f684c70a4a 0x246c1a0834f000a 0xfe432b88fb0a7e) (w 0x1474221828b0cca 0x195e0a986750cd6 0x149433487e91255 0x147433984870ab2)) (q (w 0x1fae0a986750cd6 0x21ea47cc04302f5 0x90a43dc0050106 0x23ee005808702f6) (w 0x14da48dc0cd045d 0x14741188397089e 0xe9c2fc80c30496 0x14fc26786750732))) (q (q (w 0x113e330867d0a82 0x19a407981190f41 0x198422783e90a6f 0x157433b832f108e) (w 0x150422181530cfa 0x110e33586570fd6 0x113e19784990ced 0x22aa29fc0c10b51)) (q (w 0xd64266465786ae 0x121c06b8359898e 0x17e206bc51d09e6 0xe641d387a18686) (w 0x18641e28667075e 0x23ec1a747eb8cd6 0x22ae2cd8259099a 0x19941fc80d70aaa)))))) (q (q (q (q (q (w 0x13cc2ab83af090e 0x19ac28e86730cd2 0x35e0a986750886 0x197c47dc0a91041) (w 0x6fc47b867b0426 0xfe4338829106b2 0x13cc30c85570cca 0x54c22186730cd2)) (q (w 0x1fac33a491d81ae 0x247422181531253 0x19c427c88e49257 0x46c177492f8516) (w 0xbbc46b83ec85df 0x19941fc892f0cf6 0x18642ab83af090e 0x19d433582b909e6))) (q (q (w 0xf14333829702a6 0x113c33984430cd2 0x35e49580d7123a 0xd3c044887b0ca9) (w 0x247414580d70682 0x199c30c84f3052e 0x110c1d783c50cd2 0xae446640d78ce6)) (q (w 0x110e24488d285df 0x155232ac81f0aa9 0x104163487b8912 0x155248ec30505fe) (w 0x20fc253492b8efa 0x207c4698674925f 0x24b6496850a91a7 0x19dc466c3ef1199)))) (q (q (q (w 0x92c45249338cea 0x21ee43d8674926b 0x1e5c18e877d04b2 0x19dc23989350bf2) (w 0x19f433586670cc2 0xa442ac850d0a4a 0x54c33a86650ce2 0x18641d084168f2f)) (q (w 0x23ca4a0c1130bf2 0x2324495894789ae 0x253632885549297 0x1e5c4a5831d0efa) (w 0x54c33a86670912 0x1994338829101ae 0x19da3cbc5590a1a 0x252e33a824b10a2))) (q (q (w 0x232420c87b30995 0x252c1948895125e 0xd5c1af8399056e 0x17e4061867d0496) (w 0x17e40618397074a 0x14da4a5c399074a 0x14de4a583e71192 0x14340a9881f1299)) (q (w 0xca443a892e9193 0xc7433d877d1192 0x54c3cb853706de 0x1994338829101ae) (w 0x19ac29286610a1a 0x1e8229bc7e90ab2 0xd623cbc399074a 0x1e8615c859b119a))))) (q (q (q (q (w 0x24b243ac77d10f5 0x11cc244887509ae 0xd0a43ac6750cee 0x24fc2fc83438742) (w 0x19dc3cb87a110ea 0xebc33286710522 0xf1433386190aae 0x19d429b866b0a3a)) (q (w 0x93c491479782a6 0x59c121823d017a 0x115e1f7851d08ae 0x122412c859b06b2) (w 0x1df42aa86750572 0xa4406b8797128e 0x155c1d786650ce2 0x14741e286670912))) (q (q (w 0x54c33a85370cd6 0x14b41cb47978cfa 0x1984066822f0cfa 0x235432f845103b2) (w 0x13241f781bf0b36 0x1e5c1aa835d098a 0x19ac24482b90a3a 0xf1433486670c32)) (q (w 0xa4429b83af0aae 0x54c33a86710cca 0x16cc217861888a3 0x22ac22b8258885f) (w 0x4441f644578b36 0xbac02985b30662 0x1fac1a185f9127e 0xae4244861908a2)))) (q (q (q (w 0x19d42ac83c50cce 0x122422b42eb82a6 0x115e0a986750572 0x175c2d980a111d9) (w 0xd0c2fc810d0222 0x115c49483ed01e6 0x18641758677065e 0x15641e286690cce)) (q (w 0x54c33a84510516 0x199c1f782ee85d7 0xa2c2ac83c51156 0x54c33b867508a2) (w 0x14b628e892a88af 0xfa229bc675103e 0x166e1d383310222 0x24ea3cbc03f02f5))) (q (q (w 0xae433285091266 0xf1433385370cea 0xbac0a980d708ae 0x8441c644578ab2) (w 0x186412f865f0426 0x1e8600388028a6f 0x13223f5c00d0022 0x11c444948038682)) (q (w 0x21d621884a71276 0xae443a852d0ce9 0x15641e286670912 0xbac22b832f0a6e) (w 0x114414580d70cca 0xbae0a986750a3a 0x207c33382b9085d 0xc24198832f063e))))))))) (q (q (q (q (q (q (q (q (w 0x10be22881530cea 0x17e422bc0c11169 0x3cc08c81130bae 0xbae175867c8a5b) (w 0x112c29a45378ca2 0x92c1cc851d1256 0x14741cb83a70bf2 0xe9c2fc80c30732)) (q (w 0x19f40a9867508a2 0x14dc17585250cc2 0xa2c08c838c8897 0x10bc1f483e508a2) (w 0x112e22582eb0aae 0x24d229ac4310691 0x17e429a867708e6 0x147433883e9074e))) (q (q (w 0x186229bc67d0cea 0xc0c02680f30ef6 0x19d415b82b90cce 0x10bc29b89410a6e) (w 0x19f4330844b04b2 0x54c17585570a4a 0x3ba175c45101ae 0xbac335442f8152)) (q (w 0xdf44a342eb8fd2 0x156c33b867b0897 0x19c4148867d0aba 0x114606b82eb0cca) (w 0x19dc2ad85350cf5 0x54c33884990cfa 0xbac228844f01ae 0x194647b82ea8a6f)))) (q (q (q (w 0x19da24cc49905d5 0x194433d849910ea 0xf14333866b0572 0x54c33a86650ab2) (w 0x113c29e853901ae 0x186206bc2eb08a2 0xfa433586690a5a 0x113c29b80d70aae)) (q (w 0x35e175854108a2 0x18ea0a9c519117d 0xe643348619068e 0x19ac28c83a50bf2) (w 0x199433882910cf2 0xbae33588c101ae 0xe52227c3ef0971 0x13c42aa44518a32))) (q (q (w 0x14b61f884108933 0x19c410e82230fd5 0x186422b85d68a6f 0x1982328c0f30232) (w 0x92c23986750a4e 0x14ba43ac5330a5e 0x11361c984b9089a 0x1042449c0c30729)) (q (w 0x1fb41824411890e 0x10616380410006 0x9aa455c5190aa9 0x1ce12780e100e6) (w 0x17e408983ed067e 0x2f406680c10cc2 0x15641e284510c32 0x35c33c834705d6))))) (q (q (q (q (w 0x2306050836881c3 0x175c30c88c986f2 0x1e8247bc10d119b 0x344067820902be) (w 0x93c039865f04d6 0x96430c867104be 0xcfc33384831176 0x23dc1f383ed078a)) (q (w 0x19f407083a10bf2 0x146433d84e505d6 0x35c33c83470cee 0x38646485d680e7) (w 0x1552039c0730cd1 0x139433387a18906 0x24a63b286729247 0x2332495c8c10c31))) (q (q (w 0x233627283470232 0x19e4495c4e51255 0x492496c66901ae 0xdbc4964933803a) (w 0x19a41a3837f0bae 0x19e433286710522 0x1394416492d81ae 0x24fe28c88ba926b)) (q (w 0x1ce039892d0cf5 0x97c32f821101c1 0x24ea070c6190cd2 0x113c496c8f1093e) (w 0x123424486730cea 0xfbc26784b8889f 0x251e07b80ec9283 0x19f4268844f127d)))) (q (q (q (w 0x199c334834701c2 0xbac332890707da 0x19e428c867b09ca 0x24aa039c07301ae) (w 0x19e4334834706de 0x1cc1bf85d701ae 0x19ec33286710522 0x386443867c80e7)) (q (w 0x19e4227c8cd0cd1 0x1ce33d807301ae 0xda2443c4d109f5 0xa5c49448cd8682) (w 0x19da494c6710526 0x13943d049239246 0x253607d88b49297 0x14c2039c0730cd5))) (q (q (w 0x1fa4039494f88e6 0x3a606080e880e7 0xb9e24482b905cd 0x149c33a83430cf9) (w 0x14c06080ed04b2 0x44c2d985f90c32 0x155c1f380f30236 0x96633382eb00e6)) (q (w 0x143426883a110e9 0x19dc08985f90cfa 0x19e433d8259120e 0xbac2ab83e701ae) (w 0x213a039c66b00e6 0xd1c49542598742 0x175c1b7867b0cd2 0x19c4148807306fe)))))) (q (q (q (q (q (w 0x1ce06b86790cca 0x19aa427c8bb0cf5 0x250a039c7e900e6 0x19da43ac61904be) (w 0x1464333892b8f42 0x250449649518cd6 0x1464277866511e6 0x23fc334866b068e)) (q (w 0xf1433383ed12a2 0x19a4335851909de 0xf9c43a80d70cf2 0xa44039837d05d6) (w 0x19d2496c6650ce2 0x13bc43a892d0886 0xf1433486670cd6 0xbac06b867907ce))) (q (q (w 0x19c4148807306fa 0x304228492d8cca 0x186408985f90742 0xd1c33449418cd6) (w 0x24b406b86791282 0x12e2496c67d0cd6 0x2840774941868e 0x254e218893a92a3)) (q (w 0x11024aac4ef0cd1 0x17e430c89430182 0x3cc08c81130bae 0x24b42ab83e710ea) (w 0x19c4148837d05d6 0x1fa433580730cca 0xe9c31d85f880e7 0xd1c28c80730732)))) (q (q (q (w 0xe52175c0d70cf2 0x38231dc0c10742 0x119c1f784e50a32 0xae449482e881c3) (w 0x1994070867507fa 0x19e433483470cf6 0x120c30c85b300a6 0xb5419786670cee)) (q (w 0xfb41848331059a 0x155c334861905d6 0x38606b80731092 0xba627285190f41) (w 0xbae2fc83a11165 0x35c33c844f0cf5 0xe4a070c66b01c2 0x84432f444f8a32))) (q (q (w 0xe343d0c61904be 0x21d607080730516 0x19dc3b8c771094d 0xb64169893f0906) (w 0x22ce268836f09ca 0xfa4197894b0ced 0x1cc33388b30a32 0x1dc2459c0d70cf2)) (q (w 0x24a626884e508ee 0x22cc1ec892310f6 0x139428c866700e6 0x19ec06b867906de) (w 0x38433588750cfa 0x1fae33887ea90eb 0x15541c982e10795 0xba6174867a9167))))) (q (q (q (q (w 0x1862427c519109d 0xd1c45943f587ea 0x24b61a083929247 0x72a49fc4d10a5d) (w 0x5fe29787bb02fe 0x12ea0e5c1ed047d 0x6f413544bb87de 0x160c1a283929297)) (q (w 0xc34185817f0b3a 0xf2c268848905c2 0x19ec331866f0cfa 0x23d4411884f05d2) (w 0xb8614288f082ff 0x2392174c1bd095d 0x23fc185c52307ee 0x19e43388033050e))) (q (q (w 0x208c459834102fe 0xfdc339430d90f6 0x17c14288f111c6 0x19e416f86650a46) (w 0xc3443d88b30682 0x5fe3be882302fe 0x5fa186c3f708cd 0xa1c02f417f91ea)) (q (w 0x20ea1a2c6710616 0x5fc335459d89a2 0x20ee286855882ff 0xc34019828508f9) (w 0x10a415484228067 0x9040f581e2909f 0x34412048b38486 0x5fc474866a91c7)))) (q (q (q (w 0x23a609783e882ff 0xdbc1c288c10bad 0x199409783ed11e3 0x19a40bf866d0ce2) (w 0x186449582870efa 0x17e447b82df10ea 0xd1c33e84d104b2 0x19b4334877d0cd6)) (q (w 0x186212cc67b02fe 0x9641cc8451019a 0x19e4334866b068e 0x7cc26342598cc2) (w 0x12bc0ac80890022 0xd14219884f069e 0x148c143867107ee 0x4bc3be88ff08a3))) (q (q (w 0x35c14386710cca 0x21ec0bf866d04b2 0xadc49642598efa 0xd162918033068a) (w 0x23d6162800b069d 0x9663be82591255 0x1562445c4331115 0x21ec12c892d8a4e)) (q (w 0xf6c07042598efa 0x23dc17540e190ea 0x1df40bf866d0cf6 0x19ca175c669068e) (w 0xe64455848d1116 0xcd447882eb07da 0x1864335834701c2 0xb7c33c84d104b2))))))) (q (q (q (q (q (q (w 0x1df4334867d0cf6 0x23fa070c17f0cda 0x114449742598efa 0xa1419a82590866) (w 0x5fc33680e101ae 0x19f42c7877d1256 0x5fe23e889681c3 0x9661428433125d)) (q (w 0x11f2175c3a3079d 0xf3a1edc46705b2 0x8c0a84451861e 0x7922c7c4230842) (w 0x1faa0f2c20703d2 0x11dc233487582be 0x1084153893a9117 0x23cc1af84e0912f))) (q (q (w 0xb4c3a648f18862 0x10ec270474d86b6 0x11dc25348f7850e 0x90404281e292af) (w 0x89c3f54959847a 0x10c447984e109ba 0x123424186730cee 0x175c07085550ce2)) (q (w 0x19f41ce892306ee 0x19e4335851909de 0x22ac33c495b8cda 0x9440e6823e9157) (w 0x256e4ad866892bb 0xa2c270843111fd 0x146433888f700e6 0x19e427780e112b6)))) (q (q (q (w 0xa2c03944e18cd6 0x138449548ff850e 0x19ac33c84ef0a32 0x123424187e489c3) (w 0x138627086688fcb 0x19e428c89230cd1 0x19ac1ce84e106de 0x19b433e867912aa)) (q (w 0x1f963f2855492b7 0x38433484ef0a32 0x255a4afc66b0cf2 0x14644958957825e) (w 0x1994338831d11fe 0x3844ad866909de 0x257c335867909c2 0x146433484ef10f6))) (q (q (w 0x163a270c6790cd6 0xaac12c487b9272 0x256e06684d49257 0x13dc32f821301c1) (w 0x1f94070495f8cd2 0x13223f2c95f0a26 0x15524b0c4d903a6 0x21ea4afc51312be)) (q (w 0x19cc33a83f70426 0x1f944af848d0912 0x19ac33e80e109c2 0x138643a84ae81c3) (w 0x1f962628311098d 0x194a43ac2690961 0x194e1b38393056e 0x10c4339495f86de))))) (q (q (q (q (w 0x258e33a8487103e 0xd9a027c04f0cd9 0xa9c4924965868e 0x24844af496785fe) (w 0x146433484ef068e 0x19e433680e10cce 0x19e24afc66b06de 0x21b415d495592aa)) (q (w 0x39c30c47bf8f7e 0xadc17f829306da 0x199c1e78393072a 0x12e2073c3470a32) (w 0x48c18c858309a6 0x16342ba85850926 0xe5416580370576 0x1464331866f0726))) (q (q (w 0x11241a380e101ce 0x175a073c67d081a 0xf2c1bb82bb844a 0x19e407383090cda) (w 0x19b44aa86691156 0x23dc498892481cf 0x38433386710cca 0x1d4433c83470a32)) (q (w 0xaea18cc6691156 0xcb42d983cf020e 0x1d4418c84938612 0x199c4aa88ab01ce) (w 0x39e336895f01c2 0x8642eb837706cd 0x19cc210887b0526 0x19d41fe8963090e)))) (q (q (q (w 0x19a41a388ab01ce 0x19e4336866512aa 0xc6610c887a81cf 0x19aa269c5170cb1) (w 0x196433a40e781ce 0x160e1a386528aeb 0x139433686691046 0x38433380e70cf6)) (q (w 0xf2a2c2c6790a32 0x19b42c283091046 0xc0a073c66b01ce 0xb0c2378585807e) (w 0x21b6287893e8b1b 0x160a445c2bd1115 0x13443dd48ab8a32 0x196632c86728f77))) (q (q (w 0x13441e584970a5d 0x24c614a80e6892f 0x195449fc4f71285 0x19a433a85110cf6) (w 0x21fa498c67d1262 0x144c1a2487f859e 0x19ac3be88d30cfa 0x234e073893109f2)) (q (w 0x19f4469856b0cd5 0x86432f456b9262 0xddc2eb855509ee 0xc8e15e832291a7) (w 0x19b2498c2d1094d 0x8640274943879a 0x19a427b865f1286 0x14342918574809f)))))) (q (q (q (q (q (w 0x16cc196892e8433 0x175c1c581070516 0xfd43c645758cda 0x250c2ba83810522) (w 0x19c433285231256 0x19b407380e10cce 0xe062ac856b0862 0x8662ac82190ce5)) (q (w 0x8621fac32110b9 0x13e073804f0702 0xa44193843b125d 0xe0614288ac8433) (w 0x142c270c4d909c1 0x144c32986688aeb 0x10ec02f83410cd6 0x38433389210aea))) (q (q (w 0x10c427088f28f1b 0x19d4288865909c3 0x19a449f878d10bb 0x19b402789210cfa) (w 0x2172027c56b01ce 0x19a449f867d052a 0x13c249867b06de 0x38433380e70cda)) (q (w 0x12ba027c56b0cf6 0xa2c1c440e782be 0x2a423a4493850a 0x1e36168883e8ad7) (w 0x24ba42ec4f9126d 0x1e3444048ad9262 0x232e21a88ca9243 0x19b2495c1dd0485)))) (q (q (q (w 0xe52027c04f10ba 0xf3c18a87bf006e 0xdc41b985130cde 0x198c22483cd114e) (w 0x3843358669068e 0x19dc33c867d0cda 0x208c24b8554806f 0x19a427785130cf6)) (q (w 0x144c01b8654862b 0x19f433c866909de 0x3f415d40378cd6 0x19b433b8315006e) (w 0x19e433e866b0c32 0x32c1658000806f 0x3b41c980a7014a 0x31c01a400181de))) (q (q (w 0x60008393072a 0x243c289866f079e 0x18e41e6837306e2 0x13bc1a384490cc6) (w 0x19ac33e86790cd2 0xd633680e10c32 0x175c32c84310631 0x19d41fe83cd06ee)) (q (w 0x144c3368665006a 0x19ac33c84ef0cfa 0x17da01ac0370cd2 0x19f433680351046) (w 0x186433685a70cd6 0x229c1a0805e806b 0xcc18c82b7086e 0x175c49e867d07ee))))) (q (q (q (q (w 0x19a42ab83cd06ee 0xce335867d0a26 0xcc40f88d30799 0x19ac33e85130cd2) (w 0x42aa403391ce 0x15d421d805f0682 0xdc449f83cf0612 0x11241e6836f06e6)) (q (w 0x38431c86630cde 0x862000c67d0a26 0x19cc26b84e10642 0x19944b184870a16) (w 0x24fc2aa86750ce2 0x19a4000894306de 0x19ac33e85130c32 0xd401980e10cce))) (q (q (w 0x19b4473866d009e 0x15541a287508003 0x2019c67d0a26 0x630c866d0b4e) (w 0x433689450cf9 0xd60ac81508003 0x186201bc34706d1 0x160a027c66912a2)) (q (w 0x447f87b1078a 0x199433880e10cce 0xcc33c405f8a26 0x19ac48e82e900be) (w 0xabc15386690efa 0xdbc039831d0732 0xf141f5859b07d2 0x38433388ff0f62)))) (q (q (q (w 0x44433e86650ce2 0x1e2411f40338002 0xc14153838c80bf 0x447f87b1078a) (w 0x38433386650ce2 0x19a427788d6814b 0xa9c06b8679014a 0x1ec41e283050526)) (q (w 0x384333800111fe 0xda052c6650ce2 0x19a2053c4ef0142 0x294063c04d12a2) (w 0x3cc08686190bae 0x1ec41e283e507d2 0x384333800111fe 0x175a052c6650ce2))) (q (q (w 0xc1402682e3009e 0xe9c03983eb054e 0x23fc3d883c5014a 0x19c407086670002) (w 0x3ec30c42198cca 0xfac17185d70432 0x199c47f87b1078a 0x16cc332867101c2)) (q (w 0x405283a70066 0xd1c42386788067 0x19a420b86610726 0x1ec41e28303056e) (w 0x19c4070866711fe 0x19f428980010cca 0x43430c85d7018e 0xe64335803301e6)))))))) (q (q (q (q (q (q (q (w 0x194a019c001014a 0xdbc334834709de 0x23fc3d883c507d6 0x19c407086670002) (w 0x19ac1d0850f0cca 0x29601985f90cfa 0x19ac05286510cd1 0x29601985f90002)) (q (w 0x175c182804d009d 0xfa41c282a701e6 0x1ec41e283ad07ca 0x19c4070866711fe) (w 0x35c14280330cca 0x600080a50cf2 0xa42019c2a71239 0xe7c1cb404f86be))) (q (q (w 0x156c29b867a814b 0x185a000c67d0002 0x3042c040c78186 0x3861a3844e81af) (w 0x86614882d9094d 0x12ba15dc2690959 0x10c421042cb84d2 0xc5618f831c85d3)) (q (w 0x1272175c31b05d5 0x104a18cc5510a82 0x1504416434587de 0x15043dd43718a9a) (w 0xabc0b0844686e7 0x3f4486865e8827 0x15041e6444984be 0x150422483cc889f)))) (q (q (q (w 0x11264a286190002 0x19ec1bd87a10bad 0x19b400084490a6e 0xfdc3b244498cfa) (w 0x14de1ce869889c3 0x15d634884890d09 0x1a522d3c90b0d31 0x5c412145b38992)) (q (w 0x19461bd85f68c73 0xeaa329c3f708dd 0xe74344465586f6 0x198623f88788cb3) (w 0x16ce26784d10b65 0xa42331c51110a1 0xf94332c3a7074a 0x9040f582428cdb))) (q (q (w 0x44006863c8cdf 0x6cc40e46718d1a 0x197c24186930efb 0x14f427f47a18922) (w 0xdbc27f47bf8a96 0x1a5c268854b0a7a 0x16d407f83aa9047 0x214632c86988757)) (q (w 0x18c2da831b0795 0x153c29e84850cbe 0x740cb803490bb 0x12bc42e8692806b) (w 0x1a3c2138685006a 0x197c0d88076832f 0x3cc07f84850b6a 0x186c25383cd0d26))))) (q (q (q (q (w 0xdbc0cb830108b6 0xac4155854f0a7a 0x108442887a10d0a 0x65e34782a7055e) (w 0x197a42ec1b3095d 0x11fc349848b0efa 0x197a0cbc1970d22 0x1204247869310ba)) (q (w 0x65e15582af032e 0x1a3c24781b30cbd 0x129c01a845b084a 0x1a141e282ff095e) (w 0x21e605386948efb 0x1204347861b0eb6 0x153c344877d0d26 0x17643438769123a))) (q (q (w 0x65c3458385078a 0xa9c15587a10d0a 0x1a0c1428287055e 0x109a0cbc36f0d1a) (w 0x11fc34984af006a 0xaae34884870d1e 0x24723b4c2d11239 0x6cc256477d8516)) (q (w 0x1df414882d10f43 0x65c346868305fe 0x11fc349848b0cbe 0x1df634884890d0a) (w 0xaac25382d10601 0x11fc34984930862 0x1df41e284870d1e 0xaae34884890d0a)))) (q (q (q (w 0x229e2a7853d1215 0x18c2da80ff0d32 0x11c0d9819c91a7 0xaac4698301058e) (w 0xf1430d868b0d12 0x197c34986850efa 0x1a44245847f0912 0x1c33842ab86de)) (q (w 0x9ac12982210ce3 0x17642da85fb037a 0x1a3407e80ff01f2 0x229c30d877d81e6) (w 0xb8c46085d8914f 0x1a1c30d83471252 0x1a0c34b88a70d16 0x152c29e836f0d1a))) (q (q (w 0x1a3a460c2ab0a9e 0x1a144ab848d0862 0x1a0c1e2837d063a 0x1df41e648d38d1a) (w 0x234c345839d0c36 0x153c29e836f1182 0x1a6434486950556 0x248c2c186849183)) (q (w 0x14f446e4583873a 0x186a469c4d10a8a 0xb8c2ec8687014e 0x11dc34c88d30d16) (w 0xdbc346868308e2 0x234e34a82ab0a9e 0x1dc646984d10ee1 0x15142a8853d0b05)))))) (q (q (q (q (q (w 0x160e34c854f0a96 0x1a3c1c0848d0d09 0xdf418e89570862 0x1a3434185830d16) (w 0x230434a82ab06de 0x1dc434b45838d0e 0x14f41b786990b06 0x160e34486950a96)) (q (w 0xd761ae83550989 0x1dc615582950b05 0x153c29e836f0b4d 0xf1434588c18efa) (w 0x1a3c24686850c36 0x197a3b8c6890ee2 0x1f4c34281930922 0xa4423b888b095a))) (q (q (w 0x1dc41fb842906ba 0x1a3434185830a46 0xeaa2c1c2ab032e 0x121432f854f00c6) (w 0x1a141e2868b0c36 0x2e403b43ab8906 0x3f42da85d90362 0x21441e680f301fe)) (q (w 0xf1430d868b0756 0x121432f854f0a7a 0x1a4c241868506de 0x242a05cc5590b06) (w 0x16d41be868b01fe 0x18c30d82910eca 0x1a6434482bd08c6 0x2e42ab82ff060a)))) (q (q (q (w 0x120c347865f0d0a 0x160c3498481090a 0x14f41b7868d0d06 0x2e615581970a9e) (w 0x16c2155c061033d 0x24021d5c551019a 0x1a24184854f0a7a 0x1a241d5861a88c7)) (q (w 0x16d434587cf0cfe 0xccc16a82cd065e 0x197c24186930172 0x118c34c43338922) (w 0xdbc1ec868b0757 0x12a2231c5590172 0xcf22c1c42108b2 0x10c41be8583036a))) (q (q (w 0x148c34c86951046 0x1a3c16f80b908c6 0x197c2418693091a 0x65c19982910922) (w 0x902199c6830d1a 0x21441e5446382e2 0xf2e2a7853d06de 0x1a1c2ec829510f1)) (q (w 0xdbc1e287b106fe 0x1a0c34680b90a9e 0xcce30d83330d0a 0x2e41e5c3090795) (w 0xd72199c3330d16 0x11d433f458387ee 0xcce19986888b63 0x153c29e836f1209))))) (q (q (q (q (w 0x16d4194868b0612 0x2e423f8693065a 0xccc34884890d0a 0xd541a740b98c36) (w 0xd564b286948667 0x153c2a5836f07ee 0x1dc605c86870526 0x5cc3b8882908d5)) (q (w 0x120423f868f0d22 0x1a2a3b8c6890d26 0x6821e5c3290796 0x1dc2411c86b02aa) (w 0x1dc603283030796 0x1a241b788a70d31 0x21463b883c50d16 0x5cc237841f0341))) (q (q (w 0x2144349847f0d22 0x1dc42ab82f30542 0xc05c81970d06 0x107449742a180ca) (w 0x121c349868f0342 0xb0c023869108fe 0x19415082f1057e 0x1df42d342a18172)) (q (w 0xf14344861b0d16 0xb0c2a7853d0606 0x259434442bf8d22 0xfdc2d3c69505e7) (w 0xa4c2a7854b0b1a 0x1a1c15f82fd0d22 0x121434980b90d1e 0xa8432f848b091e)))) (q (q (q (w 0x148c2d342bf86de 0x153c2a5836f057e 0x1a1c24586910526 0xafe05c82a10cbe) (w 0x152c1b7858306a9 0x1a3c05c82930a9e 0x163429183548b1b 0xafc19082910d12)) (q (w 0x121434886930d0e 0xa8432f848b091e 0x152c1b7868d0d06 0x2e414981970a9e) (w 0xdbc4b286868543 0x2e4149854f0a96 0x1a242918695057f 0xc8423b87a086ab))) (q (q (w 0x120424786930cbe 0x1064253458d8d1e 0x169e445832108ee 0xfdc34a82f30d0d) (w 0x51400842f38526 0x1f9428184d90846 0x1a2424989650d2a 0x152c1b7868d078a)) (q (w 0x1a1c14582930a9e 0xa8405c829d0c7a 0x153c2a582f30ab2 0x169c34984850cbe) (w 0x2e41aa836f0b1a 0xbce23081a08543 0xafe34a82bf0d11 0x1a3c24088c10d25))))))) (q (q (q (q (w 0xa4434482bf0b06 0xa84341868d032e 0x8c179458d86aa 0x249444087ed05f2) (w 0x2e41e2831d0652 0x123c32f84810d26 0xd5415f85830d1e 0x1a340cb82a10522)) (q (w 0x163430d42a18d06 0x251a150c2a10d16 0x17ec02685b50182 0xf141d383030eae) (w 0xb3c30d83610712 0xd6c3a6829105b2 0x153c2a8868d0d06 0x1a4c245865f032e))) (q (q (w 0x1a44243868f08fe 0x23a215fc6890542 0x124c1c683c50232 0x65c34686830516) (w 0xa84348847f0d26 0x20fc25642bf857e 0x122c32f82bf0366 0xa84348847f0d26)) (q (w 0x11fc1e58692857f 0x2172179c2a10d22 0x1a3c17982bf0862 0x11fc243865f0d26) (w 0xa8615086910916 0xafe1be89570639 0x197c23b81b30951 0x123434784310922)))) (q (q (w 0x122434884830d26 0x67a179c2a10d0a 0x6821c4c33d036a 0x8c1c4836108ba) (w 0xbcc14f893b003e 0x1a343418431057e 0x122434880b9032e 0x120c349848d0d1e)) (q (w 0xa8434284910cbe 0x1a5426887be8173 0x1234347836f0b06 0xa4434c80b90d2e) (w 0x122434886830d1a 0xbce1508685032e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,95663820357678),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(18,16617134987543404260205553924482146314),(19,16616688732438838669006218255830958086),(24,515043509127709532471063355532),(25,70730351779220016003121353),(26,100067437764751),(27,35667554853156912508887062),(32,579425459811477041093015068872),(39,9039931538342447481026),(47,619043469044415206315850285190),(57,8301953677456122576942),(70,873791246241448070),(71,9150431837357522288792),(82,36875816589984887199735834),(83,34760085711682396609568793),(85,37783433399998032659595326),(92,1121515616441589814),(99,4243165518152532975645),(107,27505977261037230997348369),(112,4243174525901812195402),(115,132506722107561),(116,28413114212497433196412942),(144,11289920815357093109778),(145,194620672491619),(146,873790146729820294),(147,873792345753075846),(148,8412589094907325776018),(149,124804368777350),(150,14315123789751604543522),(151,8892357587952331268290),(152,873797843311214726),(156,13087703208),(163,100067235586094),(165,8744797146710755672199),(168,819750800968704134),(169,4243174525901812195354),(170,1035927981128999046),(171,1013431976244936864),(180,2170465435547780508135207559380998),(187,102266259726474),(188,128655344124075),(189,128654538793098),(190,128655344099466),(191,8855495625551522644155),(203,977391632272711734),(224,1121529363693240532),(226,1094477526070509718),(229,9224475522130125430938),(239,837769598330101906),(240,1089973376620331187),(241,1089971177462849682),(242,8929061901822569136274),(268,596757225045801650684908077250),(298,12685099164),(300,1085496168560591049),(311,75566793013020870462103691),(313,15705358563),(318,14794739153262386675778),(330,16309379294),(332,1044962122311196807),(335,113263121064070),(336,977394930807595062),(341,792729752825897095),(349,132506990543009),(351,616566986015765833424005963970),(352,35667112131297494145032214),(354,113263389532298),(355,128656552321162),(357,132506722107553),(368,75566571647587285399576770),(369,8412728726838417309849),(371,3948026620171965292614),(372,1121528813870399686),(373,316950433158321369037293199377),(375,4612194984015730270287),(377,9224349430136315961398),(389,74962366992199753001500882),(390,9224466541322371391690),(392,14228807859),(394,75264044999737504878420162),(395,4464621033075656900678),(396,508966136889991216),(398,9187505493132019597506),(401,8670969627573977489550),(409,14564352146),(417,37782879889577333607358493),(418,8375353294700285845542),(420,8892384613399460028624),(422,16242082003),(423,14228807826),(424,16242073746),(426,9261323990223853314102),(428,1126033512673747122),(430,1126033512673779925),(432,1121528814205984976),(440,563016481593032767),(441,4612231017210392862780),(448,71032878404546850786484418),(468,15034196124),(469,7711558738972179628086),(475,3578947591070816616470),(493,9224453029973129404618),(505,436879402505281550),(506,8892357580805304344770),(508,128658297348290),(509,16242229475),(510,133056612294850),(511,80273610948638),(512,544999333096251417),(513,13724936101522781667380),(520,35667259750294327170621519),(521,1117024664621359281),(523,414381198463688735),(535,28412966773666026682048526),(544,28412044404924499362005017),(545,38689980141206372327481406),(546,1117020816129196200),(547,1117024664621220008),(548,123156980023342),(549,9187573055923462873301),(550,174245343525700793161629064354865668120658),(551,3579091739248066813984),(552,38689795628729639025369120),(555,27506272408942410350174233),(561,9224430486133851676826),(570,409860003831472150),(572,16108069098),(573,130307833233629),(574,16108069068),(587,174245343525708220499559552772610842132568),(588,38690127751196555317067831),(589,127558852821161),(605,8375371313497647243314),(617,38689980177242316977455166),(618,563003285842771994),(623,136355885498548),(624,614091710584585833374241325254),(625,136355885252788),(637,544999334170386520),(662,292188609947429304022713688143),(666,75264524655623515829674192),(667,819708464737247286),(671,3357699264821437128733),(675,4538178282903713300502),(691,36876296263881448235851818),(692,14351864145614343323654),(693,3357699267022003896351),(694,15089887040847405711394),(697,3318037),(698,1053955574717079606),(699,8228094636420488282251),(700,3186995),(702,9224471048769685119159),(703,1126034609567867050),(704,2914864804417272758289),(705,9224466540772347027669),(706,8191291231262544846987),(707,1126002723126485146),(708,3468253615829677219862),(709,1035908187906162790),(711,8560329705972183711912),(712,4722911483302723199001),(713,1089951383434608754),(714,1080944184179867760),(715,3468402267055859392541),(717,1013431975707648145),(718,316950433490470860305430569052),(719,702641815480746012),(720,1116972981198831736),(722,1053922586415644778),(724,391843406298734618),(728,56221765636780341953028118),(729,619033494963636457772780789814),(746,684627416971264024),(763,563003285842886688),(767,396364600662482975),(779,4243165518152532975642),(796,9224430485583491883162),(797,37783433291899545095233565),(798,819735405792378934),(800,837749804301860922),(801,3579091736498079719449),(802,927821796849270862),(804,12080971862),(805,80273610948698),(806,1008886590141939808),(808,4612231007314720849945),(809,9224466540772346904746),(810,36574175444404033942659089),(811,1126033512673812693),(812,819723858168487990),(814,12080971900),(816,4722929494952654798896),(817,4722929494952654897212),(818,8412728729037172129949),(822,564568668182813988854263464093),(823,1126002723327918234),(824,1026920782679572534),(933,126457662546031),(934,1026942225639678146),(935,36574175502955781330493519),(936,131956831797359),(937,33247747651866065744683025),(938,35667370426252419142180911),(940,8264979067335235330075),(941,1094503917638443206),(942,16645005524),(943,1035930175721955355),(944,38689980154717171209453627),(945,38690127764709004070862910),(946,74962256293719262832951494),(947,576527280542384183),(948,71637488888306755050234054),(949,1058448728514674830),(950,33249260347934903160397866),(951,1058439924568932382),(953,4169401061505165893649),(954,15704998011),(955,16644882551),(956,131956831281259),(957,28413114347620815381717006),(959,136351656632407),(960,16644489335),(961,136354878374007),(962,1835103),(963,33249407921889691860066318),(964,8965991420966902775942),(965,102266796662930),(966,15906717899),(967,4722911483303327227992),(968,563016481458937944),(969,75566571647559795528253579),(970,28412044404924499361996814),(971,128654538793103),(972,119310837670022),(973,1085497268139466959),(974,1044962122311065775),(975,103914385932346),(976,132506990543023),(977,8892344075504450134176),(978,80273610948694),(979,8892344075504450085024),(980,95),(981,102258809692190),(982,12483256378),(983,80273610948732),(984,8412728724089973891266),(985,6604483851631446155290),(986,12214788126),(987,1040432131183337622),(988,1117015865104736310),(989,4722929499351238279228),(990,98967925784622),(992,136351925067834),(993,16643973150),(994,1013429225385042039),(995,136351656632350),(996,131955220668446),(997,137455262802098),(998,1126003273486450827),(999,1062978718233223343),(1000,1117015865104982112),(1001,1094504467595583658),(1002,16779059407),(1003,8658034718),(1004,1013424823445880910),(1005,1121524407836917846),(1006,136354475286653),(1007,136355549806721),(1008,1130506316646342686),(1009,1085494517078286505),(1010,1126034063570518228),(1011,131951596937240),(1012,11677720622),(1013,98967724818478),(1014,126457260597382),(1015,564568667813843078033297686688),(1016,131956831969391),(1017,102266258841646),(1018,131957099716638),(1019,1040432130981970062),(1020,126457662529566),(1021,1089997560506671187),(1022,128656685785118),(1023,15503745190),(1024,1121524414145224734),(1025,1126034063570124883),(1026,126457662529622),(1027,1008892084880662555),(1028,137455262802130),(1029,932347939015483531),(1030,4058499894839288782862),(1031,1085481871218122919),(1032,74962293209726508034556072),(1033,131957099716711),(1034,16241320039),(1035,1035913683047768091),(1036,1035930179346415643),(1037,1126002723462226090),(1038,132505715417264),(1039,131957100232815),(1040,531454995955179542),(1041,8486322025257252274310),(1042,1053965469784858720),(1043,123155772080221),(1044,16108069073),(1045,4353823448651587174425),(1046,4722929499351439794264),(1047,8523395675534191083655),(1048,4722911483303528423449),(1049,36876480528639309231087642),(1050,132506856063145),(1051,38690090848701209583083600),(1052,4722911483303528505369),(1053,1818747),(1054,36876591452328370553446455),(1055,15906717900),(1056,137451504312474),(1057,38690238463185095320100893),(1058,33249407921889691792883726),(1059,16309272763),(1060,1013431976446238880),(1061,1049409090042642548),(1062,136347294523422),(1063,127008761258150),(1065,7711315545692685828144),(1066,36876480528639309231087658),(1067,806209208646557718),(1068,752166013118111766),(1069,4353895506245625176086),(1070,132506722107567),(1071,1126029114626760843),(1072,1126029114626662539),(1073,4353949549441422123046),(1074,33249260347934903160397838),(1075,531454995955179545),(1076,4353949549441422123030),(1077,96218677321870),(1078,4722929499351238410332),(1079,4353823448651587272729),(1080,927808051544481870),(1081,3209999198797743497241),(1082,1085497268139327649),(1083,6309335972843594014794),(1085,9187523510829667762350),(1086,4722911483303528636519),(1087,8412710712439840768194),(1088,74962293209726508034818248),(1089,1085497267669557424),(1090,5756068777307792465944),(1091,4612231017211802476632),(1092,8744333220418295857244),(1093,9224457533572756660429),(1094,4722929499351439794280),(1095,33248374904215516744073233),(1096,36876591452328369479704631),(1097,36875705900513246224801821),(1098,1085491219147604166),(1099,8560329705974532784322),(1100,12148146336),(1101,9150598492535645274264),(1102,9224466514380846350490),(1103,1013431976714641568),(1104,35667111987164161644027926),(1105,8597196170325097259168),(1106,38690238463185095253000221),(1108,614091105900292577526392914120),(1109,36890296136771818839529418221750517847),(1110,1085496168627699915),(1111,136905573990569),(1112,4722929486155488100384),(1113,75566792792319196128297106),(1114,3210012709596625584153),(1115,1094498968359362743),(1116,1013431976714674321),(1117,38690127778220902934364222),(1118,37783433399996382519738430),(1119,36876480672772091640733722),(1121,127007620407462),(1122,9224471048770289459410),(1123,4501442453732627988506),(1124,36574359898330127220858905),(1125,132506990731433),(1126,7785057475544413298710),(1127,1121528813870252208),(1128,3468253615829677195286),(1130,38690127728669760617431095),(1132,67103057766500568564818064),(1133,38690127764698557099524143),(1135,38690238445171796456489019),(1136,3357573150837261385745),(1137,9224218816400468451467),(1138,75567014405474952301674706),(1140,596756016009306079611418329248),(1141,28413114347605971907616790),(1142,28412671625748202878320657),(1143,4766935778193287577336769307803842),(1144,75264561580636860640370904),(1145,1121530463808970968),(1146,954879133305372875),(1147,9187568552323634102473),(1148,128654538793115),(1149,531472588476923935),(1150,7711315536895518933024),(1153,1085494518957285542),(1155,1085491220020134095),(1156,38690090776634818377809945),(1157,38690238350587407987572768),(1159,38690238445171796456726590),(1160,73450914385104509913620614),(1161,36875705900513246224801823),(1162,5719040153687721467978),(1163,1085489020191482032),(1164,37783433278372801751171101),(1165,36875595084923771172569119),(1166,8634076139976448901318),(1167,999913480378728583),(1168,614091105900292577526392905928),(1170,69521425919072440090689730),(1171,75264524655621866092437712),(1173,9224466514379973804179),(1174,15772401851),(1175,1085496168627699916),(1177,873790146729861258),(1178,576529479901274200),(1180,136904701657257),(1181,8560329705973794537666),(1184,36876591452328370553708631),(1188,38690238445171796255105055),(1189,132503768924305),(1190,3210012709046534217745),(1191,38690238463189494776291388),(1192,28412966773653382231171086),(1193,75264524642109966691926210),(1195,596758131887771846590951170242),(1196,75566792796825545340256426),(1197,4612122917623988445215),(1198,9224214310602556022938),(1200,9224493566766748229813),(1202,35667554853156912508887110),(1203,69521425959605386828398786)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577932,get4 s2577932 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577932 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a421c4c1450845 0xa84342848906aa 0x12b2179c2f306ab 0x1a44241869308ee) (w 0x124432f81b30912 0xbcc1d584830d26 0xbce1b782a10d0a 0x197c2ac83d90f41)) (q (w 0x1a4c179868b0922 0xbce15086850906 0x1a642c1882d0d29 0xd5417984770522) (w 0x1a3c34980b90d2e 0x122424684830d22 0x152c0cb82a10d0a 0xdbc34686830a7a))) (q (q (w 0x65e16682c68173 0xb12150c3a10d31 0xbce237846905a2 0xfa21aac68d0ce1) (w 0x77411f43ab8656 0x124e2cd82e28797 0xd522c6c0cf01bd 0x2542c645a784a6)) (q (w 0x19c60ae81548b1b 0x131a3abc47d0619 0x13fa3b8c1d309b2 0x5140cd477d8a9a) (w 0x1efe12683548f43 0x20b612080850479 0x37201bc4ef006d 0xc4c2da40dd8096)))) (q (q (q (w 0x8841aa48518d26 0xef407648798436 0x145420148a78182 0x79c2bd85a30242) (w 0x41608285f48807 0x77a2bdc8590851 0x168e26684c503da 0x22ca0cbc1970609)) (q (w 0x1344200485982de 0x49c09281a09183 0x10a40ae815091a7 0x95413548d78842) (w 0x23760bb846e84ab 0x6fc0e382430d39 0x23fe157842691cf 0x10a2480c47308a9))) (q (q (w 0xc12482c01d003e 0xc9e193892f0552 0x8b2486c4310845 0xe943d84923837e) (w 0xa6c47f492987d6 0x24c615487ec91ff 0x24de23482d108dd 0x1f9246fc55d11bd)) (q (w 0x16c2d7493d86ba 0x1442dd493f80aa 0x186a49fc93f0c46 0x3ba4a1c26104ba) (w 0x13dc1b4494580b6 0x28c10149478152 0x188c05f860092ab 0x2fc307495f8d3a))))) (q (q (q (q (w 0x243a4b1c6ad0c62 0x7a4094496989ee 0x9e42638089115e 0x131449e850b080e) (w 0x154c2a480a492d7 0x340038592814b 0x6ac003496d8e4a 0x25c60d5812892df)) (q (w 0x19024b9c62b0021 0x1906353800d000e 0x25d600680070c95 0xe5a3d5c7ab0c35) (w 0xae44bbc5530a92 0x49c092819a92f3 0x25ee09c800d000e 0x25f61ff862b0019))) (q (q (w 0x25cc4be862b000d 0x25f61aa825f12e7 0x25fe110821b0422 0x26062a98541079d) (w 0x6740cd803d1265 0x97c12d867e9267 0x261600886409307 0x51a3d5c9830f55)) (q (w 0x14940f141479286 0x24ca0f1c2410476 0x444bd4943905a 0x250e4a1824092f7) (w 0x18b225ec3470979 0x213427e498790fa 0x150443e49898c66 0xe84297498b8a9a)))) (q (q (q (w 0x131c1ac875c931b 0x12bc16a883e931f 0x213c14f49918952 0x152425d84689327) (w 0xfdc21444bb8a9a 0x265e1fb8422932b 0x66a4ccc1ef0479 0x26624cdc15f02b6)) (q (w 0xe7c30a499d83d2 0x15241ca499f873a 0x4bc25749a18aa6 0x190412b83549347) (w 0xd5412b86a68c83 0xdec3b942578022 0x111c20988a28ee7 0x8a40f7826b0366))) (q (q (w 0x88c003441382ca 0x149c17948a3843a 0xf2e29283ca934b 0x267c30283a30e11) (w 0x21c643886e0933f 0x269e2e784d10b95 0x26a62a6854109fd 0xeb24d5c37b06e1)) (q (w 0xdc2424c3e71092 0x974334437186f2 0x154c22749ad8d0e 0x26be4bf85d8889f) (w 0x26ba4d8c97f0ba5 0x266a4d7c9b104be 0x97c1ff49b1846a 0xb6c025463d8c7a)))))) (q (q (q (q (q (w 0x26ce06d80df05b7 0x113a4d2c1711349 0x155c4ce444f86ee 0x26de0b8846e936b) (w 0x25ea401c4cf1005 0xeb24dcc24d1336 0x209a4ddc285050e 0x26ec44f4827933e)) (q (w 0x18a412f868a933f 0x1a4c12f8630937b 0x27060b8899a937f 0x23362a9854d1199) (w 0x1a524e1c3a10d11 0x1df41b985b303ba 0x2841bc88cd1386 0x263a1b9c25f0a82))) (q (q (w 0x2c00980050f12 0x26c41b986868b67 0x97c34c85fb0d2e 0x93c12289af028e) (w 0x9ac126897d0446 0x26444a789be86e7 0x21344cd81710c5e 0x18dc2a485410c66)) (q (w 0xfbc229477d82ca 0xcdc4dd83ec919b 0x1ac14f8799078e 0x142ac842705fa) (w 0xfe42d949c58016 0x266c0cf8171138a 0x5940ad89b1049e 0x25f411183730efa)))) (q (q (q (w 0x51c1358245049a 0x21c26443738026 0x26ca1e5c3cb0a4a 0x18921fcc00b019e) (w 0x18cc42684ff06f2 0x8740f986350796 0x15342a081d1049a 0xdcc0d5897d135e)) (q (w 0xa8429745b3828e 0xa86348868908e6 0x15242a0882d02e2 0x1df612f869909a2) (w 0x13443be85270541 0xf2c1fc86950bf6 0x8740f981f10d2e 0x9344df85490a82))) (q (q (w 0x16cc12f869903a2 0x6c40d981ab12fa 0x20ba150c14706e6 0xc241898685078a) (w 0x15043c8868f093a 0x1a1a1b9c4730aa2 0x1954345837306f2 0x5bc0ca81270d22)) (q (w 0x26bc2a9899d02e2 0x87434b86830542 0x26fc0d885b50346 0x1672150c1470366) (w 0x15242a083e90732 0x1954345837390a6 0x1494348869508e6 0x150415085570a4e))))) (q (q (q (q (w 0x1a5c4d785530aa2 0x6c42da81a3043a 0x1a640a381b3137e 0x51c0d885b501f6) (w 0x934135825f135e 0x66c0b889908543 0x1a444e1866287f3 0x9142a0899b02e2)) (q (w 0xfe44df824f0bf6 0x9ac3df815b02ca 0x97c34c825f028e 0x12740d5897c893b) (w 0x263a150c1470542 0x11cc2a88549119a 0xdc4312449d8c6e 0x18d431b849d0c66))) (q (q (w 0x15442a0837286e3 0x7a41b8437388e6 0x18bc0b389af043a 0x6cc4df81ab12fa) (w 0x18ca1b8c2a1028e 0x155c1b9c52506e6 0x18bc3b9862906e2 0x25f410e86350c6e)) (q (w 0x16bc0d989bf0356 0x26bc0d181470362 0x8f21b8c2a10aa6 0x18a41b889b506e6) (w 0x26bc2a9862f0ee6 0x26fc0d885af0346 0x18d40f481b30c6e 0x6ac4be824d043a)))) (q (q (q (w 0x8f21b8c2a1028e 0x7a41b8876f0a4e 0x93415081810456 0xdc60a381ab12fa) (w 0x24141b9c14f033d 0x198c1d08626893b 0x9142a081710c5e 0x26fc0ad819b0c6e)) (q (w 0x17d40ad816507f2 0x9ac127824d12e6 0xdc60a382a106e2 0x149c29283fd0845) (w 0xcc419b82908b67 0x1dce0d789728cab 0x11b4235852307f5 0x18dc28986268efb))) (q (q (w 0x67c01f817c905f 0x57c0ad899b10a7 0xae01580ba919b 0xa1c13f812f04b1) (w 0x26c61ac8290935f 0xf92449c5211125 0xf2c06949b3825e 0x74c11e823f0086)) (q (w 0x2716218862c9387 0x111a4e3c3c51259 0x27262848165055e 0x1d6a4e5c39d0c4d) (w 0x23724e6c2af054e 0x5240a281df0016 0x13644888973139f 0x148c31084c5099a))))))) (q (q (q (q (q (q (w 0x22419949d187ee 0x13dc3d483668667 0x13644b981490c36 0x27441a08333098e) (w 0x18941fb893706de 0x148c2c18291057a 0x24f20a4c6210c56 0x52421143338a46)) (q (w 0xa4c1fb83330a06 0x25ca0a4c29b053a 0xcce1fb84d91272 0x148c1fb828b0fc9) (w 0x2241ff82c30eae 0x52419984c711e6 0x52614e83f70a46 0x25cc281c4390845))) (q (q (w 0xa4449b82bd13a2 0x52426284d709b2 0xfdc291862b0c42 0x17d20a4c29b053a) (w 0x189c0718513131a 0x133c27181f5010e 0x23941a7807d0fca 0x11c416c82dd0c6e)) (q (w 0xaf4318830d0ac2 0x148c315828b1116 0xd9a03ec63507ee 0x1d5c483862906ea) (w 0x1ea41ff82c30a46 0x195c31283410696 0xd2e1fb85230b06 0x25cc21a89cf0845)))) (q (q (q (w 0x188423787571222 0x12aa1b3c3f70a46 0x5dc3b98973086a 0x222423444ab88c2) (w 0x241c314839d0956 0x12ae16185130ab6 0x22262118161033d 0x1f4c4b98177028a)) (q (w 0xb0c3c484ab08fa 0x18dc1b382f905e2 0x131426784db0c4e 0x195c2c183590696) (w 0x18d43e1807d0522 0x188414e829b0292 0xa4c1fb85230c56 0xa2c18888e480fb))) (q (q (w 0x11c291862b058a 0xd3a0a4c3f700fa 0xb84188c29f000a 0x11840a484cd06b2) (w 0x1f41fb85230c42 0xa1c47a88e48293 0x52449b807d0c56 0xa7a170c3f70a46)) (q (w 0xd9e162834b8006 0x148c0a4893705c2 0xd2a0a4c07d07ee 0xc4447242e180fa) (w 0x5da1a5c3f70a46 0x52c25081d3033e 0x2414237830d0eae 0xfdc29183590516))))) (q (q (q (q (w 0x24ec14f841d0696 0xfdc315862105c2 0x1f9203ec14900fa 0x148c03e82870eba) (w 0x526199807d87ee 0x25aa102c205109d 0x1f41fb85230292 0x11dc219829080fb)) (q (w 0x111c14287568293 0x131c1ac84d90292 0xc3446b8973039e 0x1884001804702e6) (w 0x10a40ae85230c56 0x73e03e875b07ee 0x74c1ff814f02ed 0x7cc26284c70112))) (q (q (w 0x73c03e83f70852 0x10a40ae89730a46 0x73e03e875b07ee 0xb8649b847d08d1) (w 0xcce1fb8523039e 0x25cc1a5c1e906b1 0x18ac31083330292 0x1f43ad842902ba)) (q (w 0x148c1fb81cf08d2 0xcac031830280fb 0x145431b41cf878a 0xb3c48e43338c3a) (w 0x12ae2ab89250fda 0x1f7438c85630e91 0x1ac41bc85da89b7 0x1a5c1bc85d88fbb)))) (q (q (q (w 0x23d615684469117 0x179249ec22b0f55 0x1c5a4c6c37506f2 0x273e4c685f106ee) (w 0x2746374837b0bc1 0xcfe143828b067d 0x273e4e789d10ded 0x17aa4e9c2b90e79)) (q (w 0x66a4eac71106ee 0xbac2fa403f807e 0x3cc08a810b0b5e 0x275e129897285d7) (w 0x67a3c9c1730f25 0xb8c3d3403f807e 0x6e44b949d9850a 0x1f1c27a89c493b7))) (q (q (w 0xcec49f49c58c36 0x8744b9493f8652 0x1f431949dd8446 0x25aa4f0c62d13bf) (w 0x5740cf496b8a46 0xa1419349e382c2 0x279621e8990864f 0x11024f3c25f0c5d)) (q (w 0x442d2444181ea 0x87438f88a3001a 0x8244bd49e98446 0x5144bd49eb841e) (w 0x142a4f6c40504e6 0x102c14784070716 0x6e41aa438b8512 0x27c60db835493df)))))) (q (q (q (q (q (w 0x14544f9c7810aa9 0x92c05f822e93eb 0x27de02d8684845f 0x1e1a4fcc48b0aa9) (w 0x9ec1fe47878916 0xa86150898287fb 0xc3223dc40908f5 0x148c2c1430d8a46)) (q (w 0x260e10888788b07 0x21fa4c6c98d13a1 0x1574330487f84ee 0x24ae292892a8cc3) (w 0x4a22c6c2510b19 0x14943b841298022 0x100e25a84028ee3 0x198a25ac55b0f75))) (q (q (w 0xf044a346638aba 0x251e1dc80368f77 0x9ba12bc2570c81 0xef431d426f880a) (w 0x190628989188c77 0x1dea1a1c3bb0685 0xa2447b477b877a 0x2466277896491ef)) (q (w 0x112222bc0f508ad 0xf0421744498f0a 0x11462b28450885f 0x151a0a4c4090291) (w 0x202447245478a92 0xece1d9864291cb 0x24d20a9c3b902a5 0x145c2ce46438ab6)))) (q (q (q (w 0x1d5e29187568b3b 0x22ea49ac4f71061 0xf1447748bb8ab6 0x23261e088c891df) (w 0x29a4b2c3b1079d 0xf044a840a7877a 0xf062758948877b 0x125a175c56505d5)) (q (w 0xf0c2aa44978a9e 0x15ee275857a8a9f 0x2ba4a4c3b10799 0xb12056c0ad000a) (w 0x2be2338469008e 0x18ea094c1390251 0x96c3bd463b8a26 0x24661dc89188ef7))) (q (q (w 0x11424a8c25f085d 0x7741e543b5876a 0xf2e2b0859c83bb 0x22ea228c00b10b1) (w 0x12242b3459d8a1e 0x110e1dd84428acf 0x134a42cc4e91191 0xee407044d389da)) (q (w 0xf062ad83c081c3 0x22aa24bc53d092d 0x1a9c4c243b98772 0xd6427184c69157) (w 0xc5e240831689c7 0x1d6c1fb8299053d 0x6c40d988508533 0x8c20e867090a3))))) (q (q (q (q (w 0x1184023817c9177 0x214e429819a9193 0xb124c2c285107d 0x10ac4c849d1859a) (w 0xa3420480ae93f7 0x1faa4ffc40513fb 0x12a23f5c20f0412 0x1cd2500c4070812)) (q (w 0x20fa501c6e5052e 0x281616a83dd052a 0xff24c2c9850889 0x213c2234a0788ca) (w 0x8244b94a098846 0x24f412d8a0b841e 0x154c2a682c084b7 0x18a408d85ae8583))) (q (q (w 0x5da187c30f0626 0x24f62348467008e 0x2836033806507fd 0x234a507c9470c4d) (w 0x25bc00688d38022 0x162a508c1ab0272 0x6ac4b7800d0022 0x16824b7c71d0412)) (q (w 0x1c9c003800d0022 0x57c10482131427 0x264e4c98428942b 0x1bd450bc4d10df1) (w 0x286e25184669433 0x6cc50eca0113d5 0x28861ee8558943f 0x67401e800907fd)))) (q (q (q (w 0x5c41208943105a 0xdec4d443ff8a4e 0x288e21585909353 0x15044ee89910c6a) (w 0xffc4bf85d30a9a 0x6cc12d861d04ca 0x14944c44a25937a 0x96c30e854d0a82)) (q (w 0x15044c44a278c6a 0x289c4e186350a9a 0x10ac0b2897b03e6 0x44c1ff8a011322) (w 0x287c1328a2513ba 0xffe0d9825b0c3a 0xdc24c4c2b908a9 0xffc0d98a0113d6))) (q (q (w 0xa821ffc25b0c3a 0x28960d98a0113d6 0x6cc0a1816507f1 0x15042c84a278f56) (w 0x222c34345918a9a 0x28a621585011117 0x1a5c2a6854107f2 0x25fc0d98a011146)) (q (w 0x28ae1ff825f0f56 0x6cc50089851021 0x6740b881b31322 0x228c515814f003a) (w 0x1eac51381b31402 0xcb4194811c9147 0x289c51484ae944f 0x25fc512854d0a82)))))))) (q (q (q (q (q (q (q (w 0x2804008821d0d2e 0x228c0b7863d0366 0x28a61ff825f0f56 0x44c4c88a230d15) (w 0x4410e86971452 0x6cc500854d0a82 0x97c4bf85d9144a 0x1eac0b7863d07fe)) (q (w 0x6cc41a4a239146 0x1a22511ca231453 0x1a1412f86990686 0x97c2fd83ff04be) (w 0x288c3488a2b87fe 0x1642511c3ff04be 0x4410e869713f6 0x288c0898a290d16))) (q (q (w 0x6cc500816f0c7a 0x25fc2ec87ab144a 0x164645183ff04be 0xf40f181e90475) (w 0x113a4fdc7ab0016 0x1a643448687073a 0x289407981130d16 0xffc12f897f0bb2)) (q (w 0x22ec3c68894889f 0x289c08e84af095a 0x113c51581b300c6 0x1a442c8819b033a) (w 0xffc512825f0366 0x5743df459192fe 0x1c431e84af105a 0xffc512825f00ba)))) (q (q (q (w 0x6740cd85271146 0x6cc3d5859102e2 0x57450284ae80bb 0x27ec22887930f7e) (w 0x66c293825f007a 0x17408e81b3033a 0x1eac2c88171089e 0x1c64bf83ff144a)) (q (w 0x20b4513880f0f7d 0x174038863d00d6 0x5c40cd819d089e 0x25fc45185910a4e) (w 0x289412f81b30f56 0x1760d98a1d07fe 0x51a038c24d12f5 0x12a21ffc05d0412))) (q (q (w 0xe8425a444f88ba 0x1fac13089728b23 0xffc02e8147041e 0xffe292823c80bb) (w 0xb023c6c1d9131d 0xe840a942c186f2 0x19ac451c0c1101f 0x25fe3f581468cd7)) (q (w 0x28424fdc26913d5 0x2816135823d032a 0x27ec502826300e1 0x14943c68405140b) (w 0x83c109820903b2 0x27ae20289ea8f1b 0x1c9c39284d10e55 0x1ebc268896c9423))))) (q (q (q (q (w 0x1c00680110b42 0x84c10487af9422 0x1e364bf878d041e 0x1504391887d0e39) (w 0x262c2ca454d8a9a 0x3400885a10b16 0x1534393487d800e 0x84c104805d10fa)) (q (w 0x4aa2a6c78d041e 0x1014003800d0022 0x21f60a68a088f1b 0x84c4bf805d0a9a) (w 0x1536104820f0f1a 0x1cfa4bfc0110249 0x1a424c5c74309a2 0x97c2fd49e793ce))) (q (q (w 0x19641e74a1d8bea 0xdc407985530a82 0x1744df85b50636 0x287408989bd021e) (w 0x260232cc7ab06e2 0x97c2d7831b01e6 0x44c4de810f0cb2 0x26fc3d58371143a)) (q (w 0x196412f89cb00ba 0xdc450e8113137a 0x97c34446598f56 0x152443b49818c4e) (w 0x12ec31948778aa2 0x97c25d86949447 0xe844c044bb9446 0x1a5a512c6591447)))) (q (q (q (w 0x18ca514c69509a2 0x28a6514825f109a 0x188a428c8510d09 0x51c428825f061e) (w 0x1744df87ab06e2 0x5c448089e690a3 0x114069490182ce 0x2404515c82d0482)) (q (w 0x26fc0a385510a92 0x196406a824500ba 0x1892480c2b70f56 0xe5c1c980c10fc2) (w 0x1eac4c085530a92 0x28b6514852e872f 0xadc51283970cb1 0x97c31143979202))) (q (q (w 0x150451649018d0a 0x11cc2928a250a92 0x26fc3d5852713ce 0x22fc3434a2d80ba) (w 0x152412f80c10d2a 0x149451286590aa6 0x28b2517c7ab1302 0x16d2516ca2f13ba)) (q (w 0xdc4187831304be 0xc3e02e89bf0f56 0x11c423987cf13cd 0x88c10e897c8627) (w 0x259c13a82fe945f 0x28c61e283e312cf 0x28ce316825f0d1d 0x21de4c082b910ed)))))) (q (q (q (q (q (w 0x18d431280a30581 0x20da160c5d30c36 0x1744df85510a82 0x279a41bc25f0d2e) (w 0x26844bc8341118a 0xf144c089010182 0x25c44a148c58ab2 0x9040e980d3001e)) (q (w 0x1f44f38877047a 0x46431582c10c5a 0x51c3d581dd06e2 0x231441b8a328583) (w 0x9142678a290582 0xc4c512865901aa 0x28bc02e89bf072e 0x28b43ea8901061e))) (q (q (w 0x1eac1b8811b028e 0x15041cb83130a5e 0x26fc3d581470a92 0x250a160ca2500ba) (w 0xc4e293830f82e2 0x1eac1b880f30769 0x26f4512805d137e 0x270c4be43978582)) (q (w 0x283431e819f0286 0x1eac405852503ba 0x27742678a29028e 0x196406a83971202) (w 0x15242a0852f048a 0xbac08e4397944a 0x51c2a983970362 0x1744df87ab06e2)))) (q (q (q (w 0xb044de865901aa 0x17641bb868685d7 0xf3c18d85b5022a 0x1504175825f079a) (w 0x1eac1b880f30aa6 0x26f4512805d137e 0x28ac3e742c18582 0x11cc4f3852702e2)) (q (w 0x196406a82c108e2 0x26fc0a387ab048a 0x53c1fd42c180ba 0x25c403381d30342) (w 0x8f441689430c7a 0xbae20281470f56 0xfec31e89151255 0x66c3d081430742))) (q (q (w 0x93c133897d143a 0xb0c4c082eb049a 0xadc1b885530a92 0x5c423487cf04ee) (w 0x279c3d5852708e2 0x51c02e89bf08e6 0x26f40528980872f 0x18f4495811b017a)) (q (w 0x1e840a183fb00d6 0x28740ce819b0f26 0x934127826712fa 0x149c0b8846906e2) (w 0x51c3d587cf056e 0x14ac4bb8980814b 0x2f44b881d30976 0x20b41208943037e))))) (q (q (q (q (w 0x10141cb80a5047a 0x1f3c23482b704ee 0x11cc4f3852702e2 0x26fc3d5814708e2) (w 0x214418c40a580ba 0x29402e89bf0346 0x9dc140817e8287 0x9941b8417f84f6)) (q (w 0x149c0a3817f1286 0x50e0a1805d0f56 0xc06414841f0601 0x19413783fb0342) (w 0x90417581d30586 0x99c170897d047a 0x5fc29383710356 0x9be3d5805d028e))) (q (q (w 0x93c50e88a51301 0x5fc0a1826f1286 0x51c2a485410a4e 0x294160805d0f56) (w 0x50e1d08662814b 0x279c160805d137e 0x198a137c981014a 0x287408989bd073a)) (q (w 0x1eac1b8898104de 0x279c160805d137e 0x198c4df40a5814a 0x5c44f382c100ba) (w 0x2960a387ab014a 0x9be052839d1301 0x44c50e8a230149 0x1eac1b8826f137a)))) (q (q (q (w 0x9be2938468814b 0x251a160c3f108a5 0x29431b42eb86f2 0x66a1cbca0b0633) (w 0x12d4319441f8ee6 0x14ae430876a8977 0x26422a4c3a10795 0xde43214553930a)) (q (w 0x190e2fb86268c7b 0x14ca32cc37909f5 0x220a3b9c3951006 0x83c4b947938372) (w 0x12d431a4803849a 0x21460d587a0906f 0x1fd4242876f0c32 0x8842e948778c62))) (q (q (w 0x25cc12785f50206 0x12043164883849a 0x21de3188877114b 0x18643178171083d) (w 0x10d4316848f090e 0x23f4257441f82ba 0x220c43b81b9083e 0x1e1412689730456)) (q (w 0x18dc31483a30abe 0x188a20fc24f0bea 0x1e1447e4877852e 0x17d431b83a30abe) (w 0x220e3148883049e 0x2714462c90f0c4d 0x200c1cb8883095e 0x107c31b855f0f0a))))))) (q (q (q (q (q (q (w 0x18a412689730372 0x157c1cb88c49107 0x107c31b86290f0a 0x18b4401861b09ea) (w 0x23f603e862e918b 0x143c28889158c66 0x1f4331862e92e3 0x126431943a38746)) (q (w 0x18c446289710746 0x18a42af841f1106 0x17d412283970f0a 0x200c30d8637049e) (w 0x107e0b888508747 0x12664ce899b0f19 0x198e111821d0f19 0x12d2401c43110f5))) (q (q (w 0x442ea4883848a 0x179c00385e7001a 0x3400385a48bab 0x49a462c71f0022) (w 0x138a4b8c011000e 0x1c32249778f1a 0x191636c8011001a 0x1cb24bcc25b0461)) (q (w 0x24bec48f0916 0x2fc30247f38fe6 0x13b41f884109303 0x1e1e12d87868823) (w 0x20324c2c4310b1d 0x146c41949a180a2 0x260606689809067 0x17824deca0112f5)))) (q (q (q (w 0x10524dfc0a9013e 0x7fa20ac14109ea 0x1a424e1c1c709e2 0x24224e2c67f02d6) (w 0x1e1438a85ef0ac6 0x44003864c9213 0xe402549e7801a 0x218a01cc0e501be)) (q (w 0x5f40ce40df84b6 0x30c06685f490c7 0x287606085fc941b 0x26fc2ec80a10d0d) (w 0x3ec07e85c09447 0x28a612d818c944b 0x279a516c00d0029 0x1c2c549e78e1a))) (q (q (w 0x28be38e800d0022 0x25b23f4c7e90fe5 0x144453496d8022 0x28d61bc80a69467) (w 0x122c0b580511451 0x1ce42e586331453 0x28e619684ae946f 0x116e1a4845b094d)) (q (w 0x80246fc25b11bd 0x5044154a3b8152 0x124402d880c947b 0x1c4c2ae8718901b) (w 0x1bec2898718947f 0x22461a388909483 0x1bd2521c261072d 0x142a522c4f109ee))))) (q (q (q (q (w 0x1b72523c40b080e 0xb8a524c4910916 0x1bb430183a70d72 0x96c2a6869c9497) (w 0x9aa480ca431202 0xa0c4724a4d8362 0x1322141c27b04f2 0x123417644c983b2)) (q (w 0x288c07548e5852e 0x1440764a4f84b6 0x44c1f54a51819a 0xa9c13483ea94a7) (w 0x225414882a9095e 0x1bb435c812f078a 0x295e50c84fc94ab 0x1e9252cc5190dcd))) (q (q (w 0xadc20b4a5b819e 0x1bd450c883c94bb 0x1bba41ec6f90a2a 0x13d45228a5f87ee) (w 0x298e06686e694c3 0x672532c47f11bd 0x24144c94a6780ca 0x29ae0ac858e94d3)) (q (w 0x50437783f71205 0x3242b449038276 0x215642a86f48193 0xfdc281c1450a05) (w 0x29be0a484ac94db 0x29c61fb8a6d09c5 0x1552539c1af0c91 0x29de28a8a7584b6)))) (q (q (q (w 0x256e15b895b0dcd 0x11b253cc7d50dd1 0x155253dc477057a 0x246c3734a7d8f52) (w 0xf1419583ea9237 0x124e1e2849314ff 0xfac1f383a50ca9 0x2a0e2cd82e31503)) (q (w 0x2a162668359069d 0x178451188e10dcd 0x2386087810b0b7a 0x1782543c2210c91) (w 0x86c54343f387e6 0x2a2e19488ce9513 0x13fa546c2230c91 0x2a245274a8f939e))) (q (q (w 0x189437387a9019a 0x94c3244a4f8d3e 0x44c13588cd1523 0x3fc53c86d29527) (w 0x6c437985bd0906 0x2a242f04a798366 0x12243784a9581fa 0x18c5388804952f)) (q (w 0x2a44549815b033e 0x3ec07a85bd0c06 0x9ac44c8a890bc2 0x2a5437480f314f2) (w 0x2a2420984ae94e3 0x1bbc0d983291516 0x11fc24386d30de6 0x155c29186f10912)))))) (q (q (q (q (q (w 0x2a5437480f314e2 0x3ec10d85e08827 0x6ac0d885bd0c92 0x2a24511886894e3) (w 0x96c2a584130dea 0x293c312869f0d0e 0x1e042ad8a7c8827 0x145412d82250dee)) (q (w 0x25e2209c4130d3e 0x1454531819b02ce 0x3d43018a9102b6 0x91434f84130bc2) (w 0x3cc3128a7104d6 0xc7c1714413949e 0x145412d822e863f 0x21a60f48648845f))) (q (q (w 0x246a538c26b0356 0x293c0798a71048a 0x1a7c28a825b0c4a 0x10a2209c413037e) (w 0x19c248dc19f05fa 0x96c3b04a4f803a 0x120452f86f08ec3 0x121c3774a5f88fe)) (q (w 0x29e621d89a294e3 0xf9a209c4130df1 0x20ca545c8e906fa 0xdfc32a483384b6) (w 0x8b232ac3e707d2 0x2a4e0c58a9183f2 0x21ea54ac5230fa9 0xca43ea836108b2)))) (q (q (q (w 0x1bc437787db0da6 0x122c24784910de6 0x2a4a54cc669090a 0x112c4d14a9384b6) (w 0x1ae437686f30fb6 0xfdc4014a9b8dde 0x2a4e28a8a929007 0x207454ec2d90521)) (q (w 0x96c0fe481d895a 0xfdc291898e953f 0x145412d89231543 0x122c37886f90d3e) (w 0x104c334848f0dde 0x1454343825b10aa 0x194a42ac6f90d3e 0x1be44ad86538a46))) (q (q (w 0x248c06f86f49247 0x59c0c2854b12b7 0x1ba434f868710aa 0x123c377848b0de2) (w 0x215631284130cd2 0x21a2410ca231041 0x1bcc34381891206 0x62624586f1090a)) (q (w 0xcb403a803b02ed 0x1442de8923037a 0x96c5508189009a 0x1bc424286f30dd2) (w 0x1b4c24786ef0916 0x92c30188e10922 0x19a431286f910aa 0x20f203ac69f0826))))) (q (q (q (q (w 0x1bac2b685990246 0x123c245854b0c8e 0x48e37c82470492 0x71c091813d03f9) (w 0x1a7c12d80750dea 0x104c334854b0d0e 0x256a03ac8550dee 0x1a7c03a8167030a)) (q (w 0x152c37486250d0e 0x123c377848b0de2 0x2a7a03ac4130cd2 0x1a7c3438aa1037e) (w 0x1bbc24586f10a96 0x48e2098669091e 0x1bd40c1854b01bd 0x1a1c03a81830246))) (q (q (w 0x1d620986690d3e 0x37e0e3825b0459 0xfca091c1bd1471 0x16f43348051044a) (w 0x1f6c34386e90246 0x124437986d300ea 0x104c3348485091e 0x157c4fa40758c4a)) (q (w 0x96c3c286f90dd2 0x1a7a0c1c0750d3e 0x61637c855f14ee 0x145412d8a910321) (w 0x1f6c51c41898df2 0x9c11643f38de6 0x68c1f981a5034e 0x96c32386eb0d6e)))) (q (q (q (w 0x16f454986d30a2a 0x15c02c805b00a2 0x1be420986690312 0x1a1c0c284f50d3e) (w 0x8cc06280c88313 0x3160fc813d025a 0x3260c8825b027e 0x96c32386eb0d6e)) (q (w 0x92434385150cd2 0x9c0fd412d848e 0xfcc11281a71446 0x1bac35b818b0346) (w 0x9e343825b0c8e 0x191c37586b70189 0x9c02c851504b6 0x16c02886d30b7a))) (q (q (w 0x91c096805700b2 0x61427a81890492 0x1be420986690d0e 0x157c53b40278d3e) (w 0x1a7c3c286e90df2 0xa4421b887a80af 0x1bbc4b584d7126e 0x148c02b84f514c2)) (q (w 0x9c0b3816b0de2 0x1a1c34f86b90dda 0x1ba43c284130cd2 0x9c5228554804f) (w 0x1ba42af80750306 0x1454343825b0f0a 0x9e312869f0df2 0xa6c22d88d90849))))))))) (q (q (q (q (q (q (q (q (w 0xe3452a81bd0866 0xfa452583a7103a 0x180c089815707d6 0x123c37786b90dda) (w 0x12443698329078a 0x15e33484850de6 0x16612580bf1065 0x1bd431286f900ae)) (q (w 0x1bc43698a951532 0x19a4343848b0922 0x1e042098a7700af 0x1a7c37c86f70ab6) (w 0x29da03ac7a9004e 0x2a6a062c7a90ab6 0x6340c881a30282 0x4b634385550aba))) (q (q (w 0xf1453f859b0639 0x16c02886d30b7a 0x92c3018113025a 0x96c35c86ed0462) (w 0x4b63128a630a2a 0x25e412482470191 0xc72064c51504b6 0x29fc18183e9059e)) (q (w 0x16f41e2811b0656 0x13402d80510da6 0x1bac35b812d0192 0x1a1c35c86470dda) (w 0x3263d4862514c6 0x96c07882251445 0x1d4312812d94c6 0xc7453f41838d3e)))) (q (q (q (w 0x16f41e2811b0646 0x13402d80510da6 0x60a0c2c6b90dda 0x5ac37881850f52) (w 0x1be433480750192 0x104c01380570c4a 0x31437c40758d3e 0x298c11940c5948a)) (q (w 0x189437c851504b6 0x32637a8687038e 0x4b20c1c3c50f45 0x1a1c06286f7030a) (w 0x15c064816b0de2 0x1d43d486690c4a 0x9e209869f004e 0xfaa02bc25b13f1))) (q (q (w 0xe941d387b1063a 0xfac1d3831c80eb 0x2240ef40c587d2 0x4b651186248193) (w 0x20720c2c11b0755 0xca4257418986b6 0xe740668772831b 0xfdc4c941a58a2a)) (q (w 0x3343d981a4834f 0x1bd20d2c51504b6 0xce425741f989ca 0x10fc14841fb8866) (w 0x8c618e83e6845b 0x312123c1170ca9 0x2942124c3a5025e 0x83c324432384b6))))) (q (q (q (q (w 0xeae01383398412 0xfce3bc88130e59 0x104e39c84890dc1 0x10fe28885130e01) (w 0x1d1222dc50f0e09 0x1c1a2b6c4e909de 0x1a222ccc7490bee 0x1444a846478bee)) (q (w 0x1bae0b788e28cab 0x16a434a47738aae 0x10d451c47798c66 0x9b4138836c8f0b) (w 0x9c602885be84db 0xdca3d1c43d095d 0x1f4452437380ce 0x3aa3d9c7f50c62))) (q (q (w 0x1eea1b2c3cd06ca 0x204e1a387bb86de 0x116a40ec03b01c5 0xa5c3aa445b8a26) (w 0x1ff403e87f88eab 0x1304261896a9067 0x130e27b88fa8983 0x1c2241ec53f0e11)) (q (w 0x3ba42ac7470a32 0x19c0d0486980a2 0x229623f870290f7 0x16b246cc27112a1) (w 0x238629f895100a2 0x1ee41e648d991b2 0x209c26d800111b2 0x122423f86de91b3)))) (q (q (q (w 0xc6412f869891c7 0x116c42a40a5814a 0x116e24786da8633 0x123438e48558922) (w 0x101c36086d91276 0x1f3247dc4050512 0x10e421347cd8aae 0x13dc279868e9207)) (q (w 0x155446d845a9247 0x10f40dd84ae88b7 0x27dc30d48db865a 0x27d6242870292b7) (w 0x27de51180a30ba5 0x27e62ef84890bd5 0x292e38480a70e8d 0x1552528c90b0e09))) (q (q (w 0x344b849f593ea 0x3406949718272 0x147439c4a558022 0x123c4324a618a32) (w 0x5d4161846c90cb 0xd942aa4a638aae 0x2026404872486cb 0x5ea53bc51d0e21)) (q (w 0x2a462ab823d0f9a 0x1b7a4b6c72512d9 0x2592549c491090a 0xe742df4965873a) (w 0x272c31b4a958b9e 0x183c06087029397 0x155c12881ca9533 0x4a44b882428397)))))) (q (q (q (q (q (w 0x25c452a82429537 0x14841b24a9f8aae 0x25a43594365819a 0x188a4b4c67f0d42) (w 0xdd43214aa18922 0x1bea321c6350c6e 0x10c437f4aa38ad6 0x152c2a284bc954b)) (q (w 0x9c454a8364954f 0x2454316427180a2 0x2aa628a8708922b 0x184a555c2f70851) (w 0x1a22556c5fb09d6 0x173a557c6e70152 0x1082558c5bf0a26 0x151a559c27b04ea))) (q (q (w 0x17dc34c438f871e 0xe3e1c783cc8a8f 0x2ad637385130df1 0x298438085170e09) (w 0x25762ab895c94c3 0x17da52dc0d114b5 0x4a454f4ab786ea 0x1c0088a2c953f)) (q (w 0x2ae60f68128945b 0x2aee3a883f7103d 0x19fa55ec5a90d09 0x261438e4abf819a) (w 0x14845544ac1880a 0x1a8455b86b09553 0xe741b24ac38d66 0x1eb2562c7070e92)))) (q (q (q (w 0xdbc4a347ad9552 0x6ee0dd8784958f 0x183224dc1650935 0xbca3c2c6010572) (w 0x155c4ac42f38aae 0x15b40fc86f69593 0x13d427889e083f3 0x1c2428e873c8adb)) (q (w 0x13dc3aa443f887e 0x1d0c28987028eab 0x184c1ba860293c3 0x1bbc27a86869597) (w 0x442cf49239246 0x1cc22cfc00d000e 0x2b3640a86ef09de 0x2b3e31a84e70c59))) (q (q (w 0x3400380110b29 0x2b4e1a384be95a3 0x1f425d4ad5838e 0x189c316862f073a) (w 0x1c0225dc48f0916 0x24f256bc73d073a 0x2243c54ad98aae 0x2262ab84c5098e)) (q (w 0xfc624883f10ea9 0x13345428087047d 0x2b6e07c853e8eab 0x203256ec28509c1) (w 0xadc26a480d8346 0x18cc278861a89ab 0x13c4276868e95bf 0x2b8e07c85fc95c3))))) (q (q (q (q (w 0x1cf2572c0a90405 0x25c2573c50f0a2e 0x86c2c78ac9080e 0x2a12564c24f0442) (w 0x542574c1290022 0x1a22575ca09000e 0x1872576c70709d6 0x16b2577c62f0a3e)) (q (w 0x1c1a578c0f901fe 0x9aa579c73b0a3a 0x4a45424af5822a 0x15e02b88aa95ef) (w 0x155c0f581f5098d 0x15e02b88c4898f 0x263c044840b0251 0x1d0a044c5570f1a))) (q (q (w 0x2224c7c5650abe 0x25da57cc21b0442 0x280411089778252 0x155c4bb4afb8aae) (w 0x2bf60fc855492ef 0x41657881050b5d 0x162a578c4ed0e59 0x1c008800d0b1e)) (q (w 0x2c0628d863295ff 0x25c2581c7ad0aa9 0x3e42c44b058812 0x15b62b6861a960f) (w 0x2c2645585150cb9 0x2c2e28d85150e8d 0x2c2c359850f0d5d 0x10242508afe9617)))) (q (q (q (w 0x28041278a9e95ff 0x6f4110821b04d6 0x42c1354b0d822a 0x27f44b84b0f849e) (w 0x27f63c6855705e6 0x181a588c5130dfd 0x13a43714b1381ee 0x284c3d784fc962b)) (q (w 0x10ac3c084db15f6 0x45451c82251132 0x236646c86429473 0x284c2c9848b0b39) (w 0x3400388c50022 0x89410d8af90cba 0x98c0a380011402 0x263c11289f295f3))) (q (q (w 0x2aa57dc77513e7 0x1a2c389871909ee 0x51c57c881f15f6 0x28da57cc775004e) (w 0x2314044848b0b3a 0x6f4509865d1156 0x42c13582250346 0xdd456240898436)) (q (w 0x136c56183cd0c86 0x9c135822501e6 0xd9455780ee8c87 0x9c6082896904e2) (w 0xd96138821b12e5 0x1acc31b8a290b9d 0x6f41b2855f0e7a 0x22441386430346))))))) (q (q (q (q (q (q (w 0x2a45834969804e 0x18bc34886ab0c1a 0x9c04489690916 0x25a610d89e68113) (w 0x2be40a380010112 0x1c6427b8a648113 0x1c4434586a30e26 0x51c044881f15f6)) (q (w 0x22f432e4089804e 0x51c10d85a709ee 0x6f451c48bd8f5a 0x9c42b68b029453) (w 0x18dc470870884e3 0x414138855f0d32 0x51c00088bd104e 0xf1c0448a29004e))) (q (q (w 0x544555858a84e3 0x34003801108de 0x1e3456c840912e2 0x9c424785570436) (w 0xf1c04481470002 0x2bfc49e415192d2 0x136c2aa878d091e 0x42c13582250f02)) (q (w 0x51c00085570436 0x42e0a880890f5a 0x1a6430a883d0c6d 0x6f408283650abe) (w 0x9c641380270c86 0x18dc31a824b0975 0x192a1b2c61d0bea 0x1c008859f15b6)))) (q (q (q (w 0x1e3449e8409001a 0xd9410d85571306 0x51c0008271044a 0x42c0a88089004e) (w 0x1e34575408992d2 0x1f7c3c08b028217 0x1d44391810a82a3 0x86c1128151090a)) (q (w 0x22604481470002 0x144c18c86fd12ed 0x1e0426d865d0aaa 0x2a7a0a8c21b044a) (w 0x28cc2de42718436 0xd9630186250dce 0x12ee082814711b1 0x2b220a8c14702a1))) (q (q (w 0x8942e185c512ee 0x19522b6c21b0f1a 0x276c324856d01fe 0x410d8b0f13de) (w 0x2b04138456d828e 0x51c000848f0ada 0x190e0448b0d02a2 0x41432184bb06c9)) (q (w 0x2c340a8848f0ada 0x22604481470002 0x1bf20a8c14713e6 0xc6432e89770a26) (w 0x546112821b02a2 0x1c8c10d82250215 0x2240a884850ea2 0x2264b481470002))))) (q (q (q (q (w 0x222085c5a90c51 0x1f3406940898442 0x3fc19140d3847e 0x226108808882a3) (w 0xc8e34485210cfd 0x2842aa8377071d 0x443c68af686cb 0x12ee0088974871f)) (q (w 0x17422b6c0fd0ba9 0x17d2321c0fd01f2 0x40e32185d30206 0xef2321c72315a1) (w 0xdec371464b80b6 0x33435846558bbe 0x1bf425d47cd8e0e 0x1f7e2e18a2c8977))) (q (q (w 0x152c2748ac50f81 0x20f610484ba8f83 0x22f62ef895f1169 0x174a2b6c56d12e5) (w 0xddc37c48d986ee 0x6f432148e18be6 0x12ec1ce865c92bf 0x82410989cf079a)) (q (w 0x83c1e481810112 0x824107856c92d3 0xf240c0808912d2 0x25a651384ac8adb) (w 0x174a4bac4e90c91 0x16aa083c0ff020e 0x41e08385af01fa 0x25b24f9cb150da5)))) (q (q (q (w 0x84c3e04a278b3a 0x28a612984ba8f83 0x1f0652180fd0f81 0x28de34e84750da9) (w 0x252a434c0fd10d1 0x21a454a8a39821e 0xf2441380a11486 0xe744138a2913ea)) (q (w 0x290c3d687c10792 0x211c528874690d3 0x13bc1bb80fd0ada 0x251451b47c18f82) (w 0x21a438449f59486 0x1aaa514c365079a 0x28de245870108ea 0x1f0407e8a431451))) (q (q (w 0xa5451b4a2986ee 0x28407e856d1452 0xf344348a4a9453 0x21a61bb8a2901fa) (w 0x712514c56d108d 0x28a4434401b8036 0x1bfc4588734838b 0x1c0401b87389163)) (q (w 0x15b42aa848b125a 0xdc39f456d8632 0x7142b64a298e06 0x1f0405083771486) (w 0xed20e2c20f10d2 0x33438443b5873a 0x273c485456d8d66 0x2c41e486e70df2)))))) (q (q (q (q (q (w 0x71610981c501fa 0x1442df80cd0b6d 0x284a3e0c0ef01d6 0x1cc2434c65d144e) (w 0x1d12485c4e509ce 0x286427d4a2789da 0x1bdc4e786f30dde 0x1acc0b5873c89f7)) (q (w 0x242c5138732946f 0x1b6c27686e09217 0x5d60ba846e89db 0x3409c800712fd) (w 0x7160e28a0a92ff 0x6e4513c4351321 0x170c10d8a2c9497 0x8242ea4a2d81fe))) (q (q (w 0x7160e28211041e 0x29462c484750c09 0x108a446c88d0bdd 0x143c32e4a6582c2) (w 0x18242cf4a9592da 0x1826515846e8b3f 0x1bc2555ca751155 0xddc34f49d593aa)) (q (w 0x26ac3584ac18bb6 0x96c2ed86b30d5e 0x173402a86e29357 0x284c3d789a89587) (w 0xf144804ac58baa 0x2261d780889203 0x27da1d7c5250991 0x6dc4af44c983ee)))) (q (q (q (w 0x8ce12d823292bf 0x26ba320c25b0c81 0x14942be49af8512 0x258629289608afb) (w 0x2392295c5270a55 0xeec17343bf877e 0x6161e2818485cf 0x255a1ddc51d0acd)) (q (w 0xa041c04567851a 0x110612f84408703 0x28ea472c27f13b1 0x13a4418495789ee) (w 0x210e28a88429063 0x1532408ca011021 0x13ac415454d9486 0x224628c889093b3))) (q (q (w 0x542249c1090925 0xa1c53c41518762 0x28ee0848a8293ef 0x2b52432c25d10c9) (w 0x158c27f4a798a32 0x2b262ad84fc9507 0x23aa03ac3c500e9 0xf0c4a248eb8762)) (q (w 0xde1d880368787 0x21124a2c25d0405 0x13bc1dc48458916 0x2ae28780aa8773) (w 0x159a0d2c3b10349 0xa2447243b18502 0x239612f89568acf 0x22424abc25b1385))))) (q (q (q (q (w 0x9fc4fb489189ee 0x192e130864a84ff 0x125a4e1c4f714f1 0x28040c444978a8a) (w 0x23ae07c88ea8313 0x229a1e1c2610785 0x157c0d249f781f2 0x8f42048128834b)) (q (w 0x1732234c81b08d2 0x284a40dc5bd09d2 0x143c226497592ea 0x1cd4407860a889b) (w 0x18b2407c8190dfe 0x14842df481990ee 0x11d435148778b6e 0x1541df4a798df6))) (q (q (w 0x2b5652c86f495a3 0xe32262c2790989 0x1a7a56cc3eb02ae 0x92c2c84aeb8fba) (w 0x284c41886488497 0x18522c8c5d50f5e 0xe842fe4af78186 0x7e45554af98d42)) (q (w 0x8242c84aab9616 0x3ec2f14591841e 0x16b257dc6270b7e 0x83c5554aff81f6) (w 0x221644285d29607 0x25b2583c24d1425 0xb8c1f54b0d849a 0x2c561048868961f)))) (q (q (q (w 0x2bfe44280f515fd 0xdfe1f3837f11d1 0x164610982110b21 0x226c1f5803315b1) (w 0x8244ba80568067 0x83c14a88470eea 0x9b435b40578b22 0x1f743c786a884db)) (q (w 0x4409289928b23 0x1e3409c8007001a 0x1bc41bc85ea8f1f 0x279c5628b14962f) (w 0x1752562c21107e6 0x1c5a58ac7af1352 0x82456245998b32 0x83c1fe887d041e))) (q (q (w 0x11a2562c0570892 0x22c2234c52702e2 0x28451448b18902 0x2bf445886310bda) (w 0x13ec4e78b0b01e6 0x1a7c1ba86a289f7 0x1cbc24686de9163 0x5fc4a1474b8e96)) (q (w 0x24b4351417f82e2 0x28a449689aa9453 0x5fa4d5c21104b6 0x12042ce417f8a4e) (w 0x1c6438a87130e1e 0x5fc10889ab09f6 0x15c2248ac504d2 0x3cc10889cf0b32)))))))) (q (q (q (q (q (q (q (w 0x1194134819a82ff 0x11960a685591412 0x15c2248ac502fe 0x134432c417f841e) (w 0x19a433985d709f7 0x19e433b867b0cfa 0x7e42a685548b33 0x221a32cc3f314c2)) (q (w 0x1abc35686a90fba 0x155412d869f0d66 0x19ce1f98a6103f2 0x19643398a750d61) (w 0x4640fc8a6107e6 0x1534000465982fe 0x13ec354467388d2 0x1a7c35986af0d5a))) (q (q (w 0x1bba27dc6b10bb6 0x2c2c3b18731101e 0x258c4a686308fbb 0x1f7437985c90bda) (w 0x19cc27d81f904b6 0x83c02b83fb0cb2 0x5fc08d81190226 0x19f433585f889f7)) (q (w 0x21f433486190cf2 0x11943f945f987fa 0x44c27d85f9125a 0x5fe107805702fe) (w 0x1196293817105c1 0x1ebc32e894f0c85 0x2984122824d118a 0x5fe132817e89f7)))) (q (q (q (w 0x17e639c84870e61 0x186639e84870e69 0x204232cca710de1 0x123436b45538aa6) (w 0x287c000466b8e1e 0x5fe0bf805700ba 0x279a1dec0530779 0x28541f98869162a)) (q (w 0x6ac1fd84690412 0x13ee23284fa88d3 0x11a61fd81ab08d2 0x284c1f98b1510d1) (w 0x2264232820f13ce 0x112410883fb08d2 0x16cc0b28a0888d3 0x5343ff855907fa))) (q (q (w 0x5fc2348673925a 0x190a234c0570892 0x25bc55587dd8902 0x1e323ffc1ab0412) (w 0x203e0d5887d0412 0x4142e08b130c51 0x1ffe40787fe9023 0x21a6240871d12f5)) (q (w 0x27ac581864310fa 0x11a43ff8899041e 0x11260bf80570892 0x1e42234c0570b31) (w 0x1754321864906f2 0x82450a896f0f7a 0x11a602b84690356 0x1cc44f83990795))))) (q (q (q (q (w 0x19e433b867b0cfa 0x11a449686730cea 0x11240bf80571136 0x27ac27d40738422) (w 0x1cc135820f0fd6 0x1fca039c17f00ae 0xf2e02b80730ffe 0x83c58188690c85)) (q (w 0x226402b80730fe6 0x66a224c17f0796 0x21f40a68559140e 0x1fcc1e5820f0892) (w 0x26f2039c05700e6 0x1fac1e5c1b31132 0x5fc0398449841e 0xa541f9407380ae))) (q (q (w 0x1a7c2c886ac82ff 0x15543bb825b0d62 0x1ddc423883b0422 0x534429417f82fe) (w 0xa540bf880f08d3 0x1cc02b88470fe6 0x154c0ae885282ff 0x121c38044fb9322)) (q (w 0x6cc27d45538dfe 0xa5402b88470fe6 0x11a227dc07302fe 0x13ec42387f30366) (w 0x1cc0bf829500ae 0x1ce07a860680af 0xc0a0bfc0fb0b99 0x125a234c77d032a)))) (q (q (q (w 0x28cc35044fb873a 0x18422c8c5fd0b6e 0x3a22ccc5ef01ea 0x17f42ed86a101ea) (w 0x19ce24486da81d3 0x3c13b8069060d 0x18d233ac00904ea 0x16ba33bc631130e)) (q (w 0x2bfc44285f50202 0x1ab424086a88cf7 0x1a7e580861c8cfb 0x1d0437983750e25) (w 0x1e4645886b08db7 0x1ef6351851f0e21 0x28ba2c8c5910c39 0x149444e47dd8fba))) (q (q (w 0x11e02385848fe7 0x16162c584870b49 0xa1414682d11101 0x1a722c5c91d05fe) (w 0x1cb23ffc6a9091a 0xfd417f46738ce6 0x121c24686dc8e5b 0x121c31746738ce6)) (q (w 0xe6452e480f8c5a 0x9d413b82fe90d3 0x248420388ac910b 0x24bc20388a8910f) (w 0x101c20484a69137 0x4b6264812c913b 0x2822264c04d0f0d 0x225a046c125011a)))))) (q (q (q (q (q (w 0x5644f241258862 0x1e1e4c284310846 0xd7e1ab835f0995 0xa4244fc16f1045) (w 0x255a454c7230d92 0x4c2d148b18146 0x1d0a490c27b04f2 0x1c22497c5610ab6)) (q (w 0x120c39b494d95ee 0x1ea4528494f91c6 0x156c2ae874092af 0x1ea42ab805712c7) (w 0x244e3d4891292df 0x41c2f28a250c51 0x165e3d48596930b 0xf3246fc7a911bd))) (q (q (w 0x96c48743cd8f52 0x27c23a49878f52 0x26f626c88f29357 0x279638084890da9) (w 0x27ae257843d12e5 0x245a50ac7a914e9 0x123437f491785a6 0x28e42da4a1f8daa)) (q (w 0x6f444c45a78b4e 0x238c4a786dc9453 0x238e08980c48dbb 0x1e32497c92f0e91) (w 0xe52519c21b0442 0x45c1f543958f52 0x101c2c74a51866e 0x3aa538c405026a)))) (q (q (q (w 0x6d40fd40eb8f52 0x1d863d4876083f7 0x2342290c5211225 0x11d431448d18f52) (w 0x29d627a868a9227 0x2aae37185610dbd 0x2b160798a4d1309 0x29f257bc10f1499)) (q (w 0x258c4974afd887e 0x1a5c0608440925f 0x1ea42f886130c6a 0x11cc2ae852e92c7) (w 0x17140a085b495ff 0x2c0e0e981289603 0x8fa02fc6eb00bd 0x53c1554b039606))) (q (q (w 0x33c09389328557 0x1ea40764b0b81a2 0xe4e3d4839281db 0x1b9253aca750e1d) (w 0x4aa589c6d70abe 0x5144814b15819e 0x33c093823c9207 0x17e375805f0f12)) (q (w 0x109a375c0d11629 0x1ea41e74b1582b6 0x2c660b78126879f 0x28fa22dc7a908b5) (w 0x14c2db498f931e 0x11063d48440947f 0x23aa3cac7a90f29 0x2bcc2aa4b1b813e))))) (q (q (q (q (w 0x14742f145558f52 0x21c4371451d8bd6 0x13ac278874490e3 0x1a54272869689d7) (w 0x122439d44eb89d6 0x122439e4b1d8dc6 0x1ea40774b1f8dca 0xf463d483d081df)) (q (w 0xdaa078c7a901e1 0x1ea41b6436b8f52 0xda63d4836886db 0x1672176c7a905d9) (w 0x1ea42c4459d8f52 0x23563d488d48b13 0x224a000c7a90001 0x1ea426948938f52))) (q (q (w 0x243e3d4890e89a7 0x23b2055c7a90155 0x1ea41b248ed8f52 0x7163d481c486cb) (w 0x22fa3b1c7a90ec5 0x1ea407448bf8f52 0x1f063d487c081d3 0x9b24fac7a913e9)) (q (w 0x1ea4226426d8f52 0x15e3d48056889b 0x1023d4c55f0e8d 0xca4256892505a2) (w 0x2c8651180ea8083 0x25b2591c5990c65 0x3b2592c223043a 0x9ec26240bf817e)))) (q (q (q (w 0x288c096861a898b 0x1a32511c369025b 0x4bc37685e710de 0x21d2437c5410a76) (w 0x198c3f248758812 0x180c31d8624964f 0x1ae437388e90226 0xb2a594c6ed0df2)) (q (w 0x14ec51142cb87c6 0x2ca4109838706de 0x2511cb270aae 0x21bc1f44b298366) (w 0x14243c582cb0026 0xd0426581bf070e 0x155c13982131446 0x21be59385250a46))) (q (q (w 0xca43c681390249 0x292c165821d07d2 0x148c2ab886f0862 0x9d409242cb964e) (w 0x1014097412585d2 0xe842cb42e984f6 0x21be051836a8b2f 0xb2a4a2c1411289)) (q (w 0x4b407742cb8a0e 0x165e15c85969447 0x1f9400784d913f9 0xf9c1f682e9025e) (w 0x2c9e2918907148e 0x131426684d90251 0x1336291827b04f2 0x2cae523826904fd))))))) (q (q (q (q (q (q (w 0x2cac14884770575 0x148c5938a21099a 0x2ba215dc223148e 0x1e32266c7e509b2) (w 0x155c2668273137a 0x136409c49b39366 0x1882262c223098a 0x44c50680150b02)) (q (w 0x1aec34d80f30236 0x13142ab852507ce 0x2400780130d6a 0x241c52385411366) (w 0xaee16582bb0446 0x142c26c815f071d 0xb2e523827f0876 0xf942ab821d071d))) (q (q (w 0xdf426b88af051e 0x155c1c744c58576 0xb9c31349b3851e 0xb9e31786231032) (w 0x22f44ab8a3f01d1 0xa54292802705ce 0x3cc089812d0ab2 0x89410989b307ce)) (q (w 0x22bc2258541043a 0x131419d8309120e 0x2c9415d837d09ae 0xb2c291834881d3) (w 0x11ec25842bb8876 0xcd415d42cb82be 0xaee5928a4701d2 0xa444248269122d)))) (q (q (q (w 0x4a409c835f0cca 0x88c52385570f1a 0x2c94074821d0576 0x8741118a47071e) (w 0xf4c2ac4269964a 0x249a15dc0e904d2 0x2c9415d8523113a 0x3a6074826907be)) (q (w 0x25ea0aac01d02a9 0x2804134c223043a 0xcbc24f80ae8577 0x66c527819c85cf) (w 0xd1c1d0889286bf 0x189c2fa86370c3a 0x181443985e287a7 0x44c08c80e907a6))) (q (q (w 0x11d450e444b81e6 0xf4c2a084c581d6 0x135e079811301d2 0x17ca225c44b0d41) (w 0x135c05085d10c76 0x44c1e9844b068e 0xd421e9c0e90232 0x84c01340838106)) (q (w 0xe8452e43d387a6 0x135e02880ee8897 0x21d240cca551535 0xf8e2038a4707c6) (w 0x25c40948a550475 0x88c10e826507c6 0xaea1e9c3d30226 0x157432e43e38366))))) (q (q (q (q (w 0x874439c6431093 0x228c37948758446 0x22f62ae87469147 0x1822493c8ed0dbd) (w 0x3ec077460982e2 0x110250ec0531367 0x2f407544418182 0x291410986949443)) (q (w 0x6241f54a3f83f2 0x293e1ce8746948b 0x18ca52ac05b05d9 0x10ec2574a5d8ef6) (w 0x2ba62428a7c9537 0x29f2592ca3f14f9 0x2cae3708b278922 0x2cb6110821b12d9))) (q (q (w 0x2cb42f780fd0c65 0x2cc65748678965f 0x6241f44b338362 0x2cde0de833b166b) (w 0x1e406c8a4d1661 0x2f40784b31947e 0xc645998b309673 0xac656c83e90562)) (q (w 0x1d1439f85611649 0x158402b82a10632 0x1b8424187450e7e 0x3cc540831d0656) (w 0x1b2c59787150b36 0xa84158873f0e4a 0x2cdc39f856100ae 0x18cc540831d0e8a)))) (q (q (q (w 0x28fc36587250b36 0xa86597871501e6 0xa842e580fb0c65 0x29f2150cb230bde) (w 0xc6453e42b18906 0x2cbe06687049647 0xda2150cb2d0541 0xb8c1f64b318142)) (q (w 0xdec1e64b33822e 0x12145218364966f 0xd1c1b645658aca 0x65e0cb83069677) (w 0xeea31cc5270c71 0x53421443bb87de 0x65e0118196967b 0x182228cc51914f9))) (q (q (w 0xf142ab89a50ee6 0x39e21e80e68c13 0x1dce21882bf11e5 0x5d259fc2cf0589) (w 0x1c46941758a4e 0x26744ac48d3801a 0x2d0e0e384c29683 0x3725a2c1c70d59)) (q (w 0x10c455940dd8016 0x38615c80e0968f 0x14b215cc40b025d 0x24ea296c53d0a76) (w 0x13143504b499566 0x121c38844c592ae 0x119c16680ae92af 0x96c28d8a7c859b)))))) (q (q (q (q (q (w 0x2d2e3398a7c8a37 0x1b92588cb110e69 0x2aac4f986d5121e 0x1a12555c3c51202) (w 0x1d2c5a6c14d11ca 0xa942104b4f8276 0x21c425c4b519276 0x2d3609d8b4c96a7)) (q (w 0x14ac26381450019 0xf141fb82f30c12 0x2ce4473452b82e2 0x13453483ef15a6) (w 0x5c437089f30ed6 0x1b4c34280a90aae 0x28d42ef8211169e 0x240436c852b0dc2))) (q (q (w 0x1b8c31186d30daa 0x199c3a586dd0a8a 0x18261e28aab1526 0x59c1f78a690341) (w 0x80c11984bf0276 0x3344808347038e 0x188c36980a90daa 0x29a444444bf878a)) (q (w 0x2d3436948899412 0xfdc44483c50c46 0x27cc34284bf0dc2 0x199c3a586dd0a8a) (w 0x182434e8aab1526 0x27cc5a944bf878a 0xfdc370834707de 0x22241e286d50da6)))) (q (q (q (w 0x1d2c33384bf029a 0x2aac2a28a930dba 0xfdc3a544bf878a 0x87432246098dba) (w 0xf1425f82230ccf 0x22262ae8a7c897f 0x1eac10782091155 0x153405247ab84b6)) (q (w 0x13bc2a7454d8f56 0x120c324838f12da 0x12ec28986430aba 0x1f94566854e91cf) (w 0x102c14784071276 0x157428988e70512 0x1e3409c89730906 0x153a473c6430976))) (q (q (w 0xef42e8454f8a26 0x3cc08d81190b5a 0x24ee1278af69203 0x5c40d989b91285) (w 0x27ce3c08a7c9373 0x5c453987a10c91 0x2b4e110807094d3 0x8842f080f50c49)) (q (w 0x93c3248b398c06 0x3cc0de894b1132 0x243c3734b4d8756 0x12141e086f8969f) (w 0x1bdc37981b10cd2 0x226434386250dce 0xce4079821d169a 0x9ac1278b388673))))) (q (q (q (q (w 0xeac19c8649036e 0x2c9c369433981e6 0x178407d86248757 0xce619c85bd1512) (w 0xf062b3866506fd 0x12ba59cc04d01d9 0x13dc3484b4d886a 0x93c1204b538de2)) (q (w 0x11ce23986f896ab 0x1e0200fc01f053d 0x1e0410e86490446 0x2d66126864896af) (w 0x114a5adc21d1519 0x8f40b386f90a22 0x297c1f781d30a4a 0x1dc41fb86f108e6))) (q (q (w 0x144453e4453804e 0x114a52fc6f908e7 0x11ca229c027049a 0x114c546447388fe) (w 0x2a36288888888a7 0x18925aecb5714f9 0x2d863438b5f84be 0x1bdc2b08b5714bd)) (q (w 0x114c5b086f108fe 0x219c54385e094bf 0xfdc29284e3037e 0x74c2638754950f) (w 0xa5454384c78a4a 0x2d5c343862507ee 0x114e0138a5f08a6 0x1d560a28a650f41)))) (w 0x5560ce81550335 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,11677450286),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(13,8965959893569615552647),(15,113263121064079),(18,16617134987543404260205553924482146314),(19,12483739734),(21,65289410570967669760229521),(24,515043509127709532471063355532),(25,614088989948030818806362538136),(26,100067437764751),(27,4243188036150737166358),(28,66498447197151379519078544),(31,96768768655499),(32,4888640139939974792727217346986160),(35,999913480378474635),(39,9039931538342447481026),(43,136354341511296),(44,4612203964823819771933),(46,1974335),(47,619043469044415206317259726982),(56,8412566580757278351528),(57,8264843959342521901081),(58,616563056637867653262143127709),(62,133606435250206),(65,16242073751),(68,123160269013145),(70,614090803558139176332473483398),(71,9150431837357522288792),(82,1491007),(83,4243161012903637934105),(85,4612217506412920422462),(86,12215058583),(87,9224435015574619799756),(92,119309226336310),(95,2287661995112265916430),(98,616563056637872157411526312093),(99,4243165518152532975645),(100,950361788171845811),(105,75566091820550744108662930),(107,27505977261037230997348369),(110,544755278406032920444407013520),(111,4501523500931586908202),(112,4243233072696968011855),(115,136905372598441),(116,1121528813466951794),(117,279240771163602966),(118,279240771163602958),(119,279240771163570190),(120,279240221072211982),(129,85772108308513),(130,85771571437601),(131,83572548182049),(133,8264573738418553749530),(144,11289920815357093109778),(145,132506722099345),(146,9187564043226314383566),(147,873792345753075846),(148,125356406628520),(149,124804368777350),(150,12215058455),(151,8892357587952331268290),(152,873797843311214726),(156,13087703208),(161,4612194984015260254237),(163,12215238719),(164,72846525446946367144100034),(165,8744797146710755672199),(168,3579078210304491118609),(169,517964540790104090),(170,8486322025807343861928),(171,1013431976244936864),(180,2170465435547780508135207559380998),(186,1058470170803527819),(187,102266259726474),(188,128655344124075),(189,128654538793098),(190,128655344099466),(191,9150233644879191466009),(193,1085491219751624864),(194,123709823770769),(196,8892326058356624605360),(198,1085495068646301872),(203,70730351734161475378430087),(210,619043466498354643794974433311),(211,8966176092742692946054),(221,1085494517682217105),(224,1121529363693240532),(226,100613904670767),(229,9039909001651069100186),(231,1013423729169260689),(238,1099011912359174291),(239,837769598330101906),(240,1089973376620331187),(241,56826413423925238221193362),(242,8929061901822569136274),(252,16644980855),(253,1085494517279613073),(258,1040455772226904243),(268,596757225045801650684908077250),(278,72846377841457033391915177),(279,562982392370028573),(280,616563056637872164009267445920),(281,549471593488007194),(291,68917073752787108832157841),(292,5050916747325275241643025536123037),(293,4612231017210325721117),(298,102266393854108),(299,837769598330011711),(300,1085496168560591049),(301,516155),(308,136904499921071),(310,7919394838),(311,1062978719843836074),(312,8412719703144071921817),(313,15705358563),(318,14794739153262386675778),(319,9187564041576979701936),(321,137455598461123),(330,16309379294),(332,8966176093294126809288),(335,113263121064070),(336,133055806062625),(341,1040428282691068039),(344,4722915986902954401854),(348,9039990087337163497666),(349,136905372336303),(351,616566986015765833424005963970),(352,36876480744838482845556778),(354,113263389532298),(355,128656552321162),(357,8892384613398990160041),(358,9224435015574619824334),(365,121505699700874),(368,1126031864010391722),(369,8412728726838417309849),(371,619042866094341096473919889614),(372,1085492319867273425),(373,4464630029828476837910),(374,495439944778039310),(375,4612194984015730270287),(377,8670987650768647307402),(384,594282856235212891712417751182),(389,74962366992199753001500882),(390,1094504467595583690),(391,75566534569430661262082223),(392,954879133305340103),(393,8670843516337842946223),(394,75264044999737504878420162),(395,544997684231815238),(396,1982587),(398,9187505493132019597506),(399,68917073730263064254103705),(401,102266796204086),(403,8892384607900492439694),(409,12483256350),(412,704545),(415,1080981022584717456),(417,4612167953620597465117),(418,8375353294700285845542),(420,8892384613399460028624),(421,1126033512673747125),(422,16242082003),(423,14228807826),(424,16242073746),(426,100067639099446),(428,1126033512673747122),(430,1126033512673779925),(431,8597218666330316988586),(432,1121528814205984976),(434,21270041529268013315179522645159043097),(435,927853687049093319),(436,531473140380483606),(437,531473140380385302),(438,531472590289027094),(440,102816552321087),(441,1040445325188653191),(447,596756016009306079610210091161),(448,8671005664617535496397),(452,1044962122311000233),(453,136904567423128),(455,1126033512807694504),(457,549489738181656650),(458,549489738181656602),(459,516126),(465,123157987418142),(468,15034196124),(469,62264402626140303639691311),(471,1099011913835569335),(472,8892389116998885998797),(473,436896997308817433),(474,4612194978517702271008),(475,3578947591070816616470),(476,549708249222798813828840357975),(477,1022375945392742442),(478,26297051441422601822609425),(479,463918595744325646),(480,596756016009306065314277204121),(481,355810211233259542),(485,132502896574624),(486,576514084792107040),(487,576514084792041504),(488,576514084523606048),(489,1121528813467213953),(493,9224453029973129404618),(497,16712081583),(504,34760565381070958293868591),(505,131957100691567),(506,8892357580805304344770),(508,8892375581457703624870),(509,16242229475),(510,16242262243),(511,1094478076094857386),(512,544999333096251417),(513,14905523218638552064018),(520,4243233079294843084879),(521,1089999766509469807),(522,4058752127206894788655),(523,414381198463688735),(527,1058472918575866025),(535,3210012722241076453390),(543,1917051),(544,409857804741091353),(545,4722897966455654572094),(546,1117020816129196200),(547,1117024664621220008),(548,132503433379886),(549,7489941093911238008861),(550,2596457949944827000563421409927250),(551,8892389116999019921579),(552,75566792792319196463841419),(553,1094501715258777686),(555,3357699268669660700697),(557,69520835262927376312942639),(561,9224430486133851676826),(562,1080993118353318063),(564,4787230567801684267853193982386351),(569,4722929497701836742718),(570,409860003831472150),(572,16108069098),(573,15906717917),(574,16108069068),(585,68917073685218818287411345),(587,309521584070648515997811310680),(588,1126024713963167914),(589,15503999145),(590,1040455770549117063),(597,5091464235976343859963705400246406),(602,563016481593065532),(605,12080971866),(606,36876591452328370083913778),(607,131956496654414),(608,1121529913650340019),(609,47832447205407),(610,6862891391048831197206),(611,1094498969231777973),(612,644073574545883183),(614,75567051298963099720777896),(617,576523981403512894),(618,914299450343251994),(619,2287607951916737413137),(621,16644833409),(623,136355885498548),(624,614091710584585833374241325254),(625,9224489063168194543794),(629,136355683680375),(630,1089997567486255182),(637,309521584070648515997811302488),(641,1121523315976298665),(652,4722897970854976249918),(653,576525631207882811),(654,128653062004760),(656,414381199000559647),(661,601709892008019879543866613935),(662,38992100915651085727359055),(666,75264524655623515829674192),(667,819708464737247286),(671,3357699264821437128733),(675,6715051742027816812576),(676,37783396492999086157029405),(678,63),(679,316950433342847354923431477279),(681,128658296397914),(682,74962034468860235822776382),(690,2393604136999584430883083731066905),(691,8892344075503443116185),(692,14351864145614343323654),(693,3357699267022003896351),(694,102262903136283),(697,3318037),(698,1053955574717079606),(699,8228094636420488282251),(700,3186995),(701,69823804902845402390650902),(702,1099011914909311159),(703,1126034609567867050),(704,2914864804417272758289),(705,1094503917571219669),(706,8634112134683976319087),(707,1126002723126485146),(708,265729972281516054),(709,614091105900292574227858055366),(710,8117409665079062012051),(711,8560329705972183711912),(712,56220806644783689098453024),(713,1089951383434608754),(714,1080944184179867760),(715,4612167953620597694493),(716,8928926776787827171359),(717,1013431975707648145),(718,563016481593212990),(719,98967322066972),(720,1116972981198831736),(721,75566829861463123251609746),(722,1053922586415644778),(723,8892150391029698576400),(724,391843406298734618),(728,56221765636780341953028118),(729,9261310487122358526118),(746,98967322034200),(763,563003285842886688),(764,1089999768120082543),(767,396364600662482975),(772,1094506666081763439),(779,4243165518152532975642),(780,128658296504431),(796,1058448728716075162),(797,562999986703556637),(798,563016481593024537),(800,562999985160208413),(801,131953476305008),(802,113261778632782),(803,6715177846115918069792),(804,12080971862),(805,3210089279036695240729),(806,1008886590141939808),(808,4612231007314720849945),(809,1094503917571096746),(810,9150512885652569923662),(811,1126033512673812693),(812,128658296397910),(814,12080971900),(816,563012083009585200),(817,2040035),(818,8412728729037172129949),(819,136903023460430),(821,1035951073422860384),(822,564568668182813988854263464093),(823,1126002723327918234),(824,1049465169229701254),(825,128658297176175),(826,999912929817378960),(827,74962256289160680375746590),(829,85772108693537),(830,1080990366889271354),(847,133053390217246),(877,1117024664016519257),(878,131957100494959),(885,1022419930287661190),(918,596756015898580572025390678210),(933,131956832059503),(934,1026942225639678146),(935,36574175502955781330493519),(936,131956831797359),(937,33247747651866065744683025),(938,1040455770481967273),(939,8966198612941531087050),(940,8264979067335235330075),(941,1094503917638443206),(942,16645005524),(943,1035930175721955355),(944,576525630872182843),(945,4722915986902954598462),(946,74962256293719262832951494),(947,576527280542384183),(948,71637488888306755050234054),(949,1058448728514674830),(950,33249260347934903160397866),(951,1058439924568932382),(952,1121529913046163637),(953,616567892931504985728752558274),(954,15704998011),(955,16644882551),(956,8929043849485605928986),(957,409860003831472142),(958,1062978720112394410),(959,136351656632407),(960,16644489335),(961,136354878374007),(962,8634004053787322966044),(963,75264524655623515695136942),(964,8965991420966902775942),(965,102266796662930),(966,15235186856),(967,1040456872074051752),(968,1117015865373171770),(969,1085497267669557417),(970,2287643980713756401678),(971,128654538793103),(972,119310837670022),(973,1085497268139466959),(974,1044962122311065775),(975,103914385932346),(976,1040428282691272873),(977,1121528812326486185),(978,80273610948694),(979,8892344075504450085024),(980,133049564938337),(981,1523775),(982,1523835),(983,1117025760575815797),(984,8412728724089973891266),(985,133606769811486),(986,12214788126),(987,1040432131183337622),(988,1117015865104736310),(989,977328953398583327),(990,1053965470590263392),(991,851283146125410358),(992,56220363553622502542663702),(993,16643973150),(994,1013429225385042039),(995,136351656632350),(996,131955220668446),(997,137455262802098),(998,1116994970222583835),(999,1062978718233223343),(1000,1117015865104982112),(1001,1094504467595583658),(1002,16779059407),(1003,8658034718),(1004,1013424823445880910),(1005,1121524407836917846),(1006,1080990366487085167),(1007,98967321968656),(1008,1130506316646342686),(1009,1085494517078286505),(1010,1126034063570518228),(1011,131951596937240),(1012,12483674158),(1013,12282347566),(1014,126457260597382),(1015,564568667813843078033297686688),(1016,131956831969391),(1017,1094477526070542490),(1018,131957099716638),(1019,1040432130981970062),(1020,126457662529566),(1021,1089997560506671187),(1022,128656685785118),(1023,1035941176476033082),(1024,1121524414145224734),(1025,75264598474127207283736750),(1026,126457662529622),(1027,1008892084880662555),(1028,137454323122290),(1029,932347939015483531),(1030,797180567908302879),(1031,128658296397854),(1032,123155772473377),(1033,8006404891980710993951),(1034,16241320039),(1035,1035913683047768091),(1036,9224398960386234450076),(1037,136349106495504),(1038,66497856824778177679360139),(1039,131957100232815),(1040,6715299454848514539551),(1041,8486322025257252274310),(1042,1053965469784858720),(1043,15033663581),(1044,16108069073),(1045,4353823448651587174425),(1046,1126003273486385299),(1047,1007646),(1048,576527280542244889),(1049,133604488110110),(1050,132506856063145),(1051,9150148073741452017694),(1052,4722911483303528505369),(1053,1818747),(1054,12282298458),(1055,15906717900),(1056,137451504312474),(1057,4722929492202868924445),(1058,3947882487389488463886),(1059,16309272763),(1060,98967321845873),(1061,1049409090042642548),(1062,136347294523422),(1063,127008761258150),(1064,127005338452137),(1065,1053944579198673062),(1066,126457662529583),(1067,806209208646557718),(1068,544983389170819097),(1069,4353895506245625176086),(1070,132506722107567),(1071,1126029114626760843),(1072,1126029114626662539),(1073,8633913992795529527434),(1074,463901001410535438),(1075,531454995955179545),(1076,995407124186488863),(1077,96218677321870),(1078,4722929499351238410332),(1079,4353827965996116664345),(1080,1117025762320228430),(1081,131953476305025),(1082,16712073345),(1083,102264246067216),(1084,12215066678),(1085,932341341542989959),(1086,74962256293718160435437736),(1087,1026942225639629000),(1088,74962293209726508034818248),(1089,851249057170874460),(1090,122059751022787),(1091,74962293200719307437859016),(1092,4612235522460697346110),(1093,1116992773347287094),(1094,599208922918198908311254663192),(1095,33248374904215516744073233),(1096,4280162589091381600311),(1097,414381199000559645),(1098,1085491219147604166),(1099,8560329705974532784322),(1100,12148146336),(1101,74962293200719307437867208),(1102,16175112400),(1103,69520134529876093897367686),(1104,35667111987164161644027926),(1105,72540161380871713776197661),(1106,131948845293658),(1107,3357586662186302021646),(1108,1080980472493310064),(1109,102266662355002),(1110,1085496168627699915),(1111,136905573990569),(1112,517961789863288857),(1113,75566792792319196128297106),(1114,3210012709596625584153),(1115,1094498968359362743),(1116,1013431976714674321),(1117,128106460790951),(1118,133049564938353),(1119,4501523518525920698394),(1120,4612231017210728341529),(1121,127007620407462),(1122,128654941421674),(1123,4501442453732627988506),(1124,130305752514731),(1125,132506990731433),(1126,128655344132265),(1127,1121528813870252208),(1128,265729972281491478),(1129,8412589094907057340558),(1130,4722915982503162921015),(1131,8523413684433464967302),(1132,684600475647664158),(1133,1121528812259319953),(1134,75566534713553545852207242),(1135,563014832191553595),(1136,83571206004825),(1137,75264044999740253590274205),(1138,47832447107103),(1139,619042562792736313868672426046),(1140,596756016009306079611418329248),(1141,3579078211952684802070),(1142,2914864804417272725521),(1143,581901340111485294469973606594),(1144,75264561580636860640370904),(1145,1121530463808970968),(1146,1117024664621293736),(1147,1121529364297220297),(1148,128654538793115),(1149,15369617519),(1150,133606165790750),(1151,1040450824827379878),(1152,557121682698436620128719462428),(1153,1121523314097250473),(1154,127008760782983),(1155,1085491220020134095),(1156,73148276912643758413807648),(1157,136355684073591),(1158,1121528813870399654),(1159,4722929497701635285054),(1160,73450914385104509913620614),(1161,8264573740617845440534),(1162,62679277158430),(1163,132505983885488),(1164,517963990832963654),(1165,69823805015482679726301350),(1166,8634076139976448901318),(1167,999913480378728583),(1168,1126033510593151158),(1169,15436529783),(1170,69521425919072440090689730),(1171,594273482669042598636180127761),(1172,4624946529753796700167508703051933),(1173,1094477525197996179),(1174,15772401851),(1175,16644964481),(1176,128108541304966),(1177,7158129430352400441490),(1178,4722911482202070376473),(1179,1126029114627170474),(1180,136904701657257),(1181,102816082534545),(1182,9224435015574619635886),(1183,1085491219280551951),(1184,36876591452328370553708631),(1185,75565021909394468820607146),(1186,4353895502396998934550),(1187,517963990832963606),(1188,4722803382617142657056),(1189,132503768924305),(1190,85770228949019),(1191,1080992567254704207),(1192,391843406298734606),(1193,75264524642109966691926210),(1194,35666521691353802938302489),(1195,1053965465556934752),(1196,75566792796825545340256426),(1197,927841582420713487),(1198,8228090130622240235674),(1199,98967925956720),(1200,1121529911972421813),(1201,9150404801464227528795),(1202,4722929486155488034848),(1203,8486502192334641946826),(1204,72846488427326089379152024),(1205,1121530463943221474),(1206,133052987932786),(1207,1130539862019465341),(1208,125356406562984),(1209,12080971806),(1210,136351522816119),(1211,9150679560628680949928),(1212,549472143847800858),(1213,1026919682899566760),(1214,128658296397871),(1215,125356406538407),(1216,85765866643483),(1217,1253430),(1218,123155504037921),(1219,4722929497701635285051),(1220,36876296268389995665547306),(1221,1090003059340124272),(1222,123155503849561),(1223,16107962497),(1224,132506856521904),(1225,1040455772562309254),(1226,1094503917571063974),(1227,1094503917638443174),(1228,1126002723327983786),(1229,11745444009),(1230,137451504312490),(1231,1013431975439237276),(1232,4058499894839288782865),(1233,72846340947976033335263408),(1234,8670987641421523443850),(1235,1089950282781990928),(1236,544999333096316953),(1237,3357573164031870754841),(1238,100067235774527),(1239,1085496168560730313),(1240,619043470298964949462876176562),(1241,2287535890473804767246),(1242,122608097337514),(1243,9224430507025579335855),(1244,75566756115029121201299631),(1245,14832705692),(1246,9187573055923462799541),(1247,83566574952471),(1248,129205167055017),(1249,4243192539750297198647),(1250,8633913996085943459883),(1251,129207717454011),(1252,16108036313),(1253,6510321694),(1254,1094503917571219657),(1255,136354475475033),(1256,114912791191690),(1257,1053910488633172043),(1258,1053965468308422745),(1259,103915124400158),(1260,4464503913093844484121),(1261,132503232192542),(1262,2039838),(1263,129208119345182),(1264,16107135088),(1265,128104850071694),(1266,128656685785178),(1267,123157383282784),(1268,16712024170),(1269,9187564030578843320350),(1270,8634098642579342352551),(1271,1085467577835462710),(1272,819754100107386934),(1273,9150404786069051392062),(1274,7600896253739697168406),(1275,3579078211952684802062),(1276,1053955572703813656),(1277,125356607922337),(1278,8670974130622171512970),(1279,137454725931214),(1280,16175112368),(1281,1035941172315086919),(1282,619038935314314712579694780584),(1283,138004951490731),(1284,9150666051479267508390),(1285,1499166),(1286,85768014356507),(1287,517962341497946134),(1288,136355684065397),(1289,136351522816120),(1290,576527830432464955),(1291,66528306159702),(1292,133049028091990),(1293,75566756115028022696427697),(1294,2914864803867114258449),(1295,126457662529626),(1296,698092029250625558),(1297,6715299424060645302286),(1298,1008885483583037465),(1299,1085496168560328873),(1300,132503299162257),(1301,9224286370945775779996),(1302,6198795138680744058911),(1303,126455918166118),(1304,8486515703133456908449),(1305,1859737),(1306,4464630029828476887065),(1307,1053944575707963435),(1308,132503768899729),(1309,68917073752772812697968785),(1310,35667112099758000954531865),(1311,16241320050),(1312,15033393248),(1313,516143),(1314,596755109204256393999374745760),(1315,16711983320),(1316,128656685785135),(1317,132506856513705),(1318,103365838373009),(1319,1089933788496765019),(1320,8302034751047320412305),(1321,1013431976446263453),(1322,4058644027621698297887),(1323,8928800658956099584086),(1324,8255332438),(1325,842259452384034902),(1326,8928737592064681967630),(1328,16242262139),(1329,8707921671312779993227),(1331,932341891634380939),(1332,72846451641930381606117462),(1333,70126220951324129169359015),(1334,9187573052624927580329),(1335,596758131924678838390158278832),(1336,127008962429102),(1337,1085466478122491990),(1338,1035951071812313184),(1339,1053965466362183771),(1340,8264979067331275907094),(1341,9224457533571481575594),(1342,576527830432464958),(1343,1013428677307007121),(1344,564568668182813981154997411985),(1345,545000433883291736),(1346,1126033512673460370),(1348,1253462),(1349,616566985757479887895810031776),(1350,4612217505313207443518),(1351,74961665642069550936539252),(1352,8634080632579617603758),(1353,131955220668463),(1354,133052987932795),(1355,128650310238287),(1356,1080949679992332315),(1357,1121528812326690992),(1358,8744783633163631526082),(1359,8412719703144877326492),(1360,113257147129886),(1361,67703388065126992882958367),(1362,1121528814003601498),(1363,4280162600086766542898),(1364,1007675),(1365,9150666048180530823246),(1366,1116992773615968284),(1367,100061598179351),(1368,9664684048),(1369,15571148995),(1370,1007702),(1371,4612231007314721300512),(1372,134705476690088),(1373,1094506666081501295),(1374,62266394716852283456610330),(1375,6863008500583537827867),(1376,837753100084912186),(1377,9150512881256066572303),(1378,1008909682369298465),(1379,977344347165614102),(1380,563016481794588776),(1381,1116978476005138460),(1382,16242229367),(1383,136354877857822),(1384,3800421136337515962385),(1385,8412566580757278351513),(1386,16241352790),(1387,128649974784093),(1388,74961702850853658038632600),(1389,3579078225698190778397),(1390,614091710584585833374241366214),(1391,133053121749022),(1392,126456051982451),(1393,6862891410292029530143),(1394,35666521691353802938302495),(1395,15704481907),(1396,4722915986902954262575),(1397,1116994972370542650),(1398,136351656632410),(1399,128655343706142),(1400,1053968764628787306),(1401,136355146326136),(1402,103365905424529),(1403,103365838348433),(1404,837755300987248698),(1405,83572548124705),(1406,1053912689468620862),(1407,4612235521361185693788),(1408,8486322008206566809616),(1409,75566829870458227945439386),(1410,130304208887976),(1411,1116996623987441784),(1412,102266662355067),(1413,58639802126322834567553158),(1414,1089975026223218802),(1415,564568668182777957857818312857),(1416,15436046438),(1417,123159127793742),(1418,127558852591785),(1419,1053925883809448025),(1420,7158178969948368552070),(1421,29319808712329588172365849),(1422,1117021364273741935),(1423,128656685891695),(1424,6715299424060645302298),(1425,1089941486487584830),(1426,8928800659505587011646),(1427,4722915986900672561199),(1428,132503029923886),(1429,599225243416750193356694863919),(1430,16241598578),(1431,1089933785946120219),(1432,4353827965996921774105),(1433,564568668108990981562980049041),(1434,596755109204238379600865263776),(1435,4722911471757045268505),(1436,644048833722179610),(1437,4353949565386219896854),(1438,1040455772025577647),(1439,121509860958346),(1440,9224462011331243327658),(1441,517961789863288863),(1442,8855274888140710928435),(1443,136905372786883),(1444,1044962122311254216),(1445,70730646877541613284802622),(1446,1085494517749383337),(1447,4722929497701635244094),(1448,8560329705973995913410),(1449,128655075237994),(1450,1126002722589614234),(1451,12214788182),(1452,103916399558742),(1453,2039894),(1454,6715191370660172185662),(1455,5771878455),(1456,12214517823)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577932 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1bbc240855d169d 0x2d7c2298b570df2 0x146437344538d0e 0x297e37a89ad16ae) (w 0x163a528c38514a1 0x149c2d983fd02b6 0x12144d68b5c8b67 0x2ad437c855d0cd2)) (q (w 0x2a1e22986f494cb 0x2d7255ac14f10f5 0x145e378851708fe 0x145a5aec55d0df1) (w 0x145e3438b5d16be 0x2a1a546c47f1519 0x107c1fd45178a2e 0x149c0b88b5905c2))) (q (q (w 0x15dc1808a62883f 0x296c3d28a2b00ca 0x18942c086d3156a 0x2f441683390ab2) (w 0x250c0d885bd08c6 0x149c0b8849505c2 0xb841fd80a50d72 0x114c20f81710a4e)) (q (w 0x9c24a8a650a2e 0x12bc17a842485c3 0x10d40a282f5833e 0x7a180c64914e6) (w 0x2d340cf8425054a 0xc0220fc435028a 0x1ae44798897043a 0x254a229c6f70862)))) (q (q (q (w 0x141c0f988f70602 0x1bcc22986f70d72 0x2174379430185c2 0x10ac564445385c2) (w 0xbdc5a8450796ae 0x1ae42ac842108a6 0x9c0b8852708de 0x6cc37944538a0e)) (q (w 0x4341e0450785c2 0x145e42589908783 0x156c50c84530a0e 0xb843798b570602) (w 0x5c428b43018df2 0x114e0d986f90ab6 0x114c0d9899b02a9 0xb84379802716ae))) (q (q (w 0x149c4ce43018602 0x6cc376826888a7 0x1bcc18086f70a2f 0x145c379430185c2) (w 0xc0426886f705c2 0x29a2180c6f50df2 0xb8437983fb08a6 0x9c18083fd02e2)) (q (w 0x1bdc0448a8e8603 0x4b41e186d288a7 0xce410d87d50c4a 0x156422980270a4e) (w 0xd8437b8a190ab6 0x1bcc180866916ae 0xff429383fb05c2 0x2d02229c0270df2))))) (q (q (q (q (w 0x9c1fe852708ba 0x86c4e78a828a2f 0xeaa27cc4f90dd2 0x28642ad84f90652) (w 0x1bda27ccad50df2 0x145c22984f9043a 0xc0433489ad16ae 0x1922229c2e10de6)) (q (w 0x114c4ac845d1196 0x149c1fd82e10de6 0x14c2229c02707fa 0x11c437b8a190ab6) (w 0x9145ac88cb0446 0xb84379802708a6 0x114e56a86f907f6 0x19a44d68b570755))) (q (q (w 0x259437343ab8602 0xca437483090672 0xb8437983ab0df2 0x29f21d5c6f514b2) (w 0xc0452f44f995aa 0xc040dc858e8a2f 0xb8437984af08a6 0x19a428b848f0dde)) (q (w 0x29f21d5c3ab0602 0x2d5c52b44538916 0xeac21886f70856 0x13e21d5c2e10de6) (w 0x2d5c1d586ef091e 0xc061808669135a 0xeae2ad8b5b0ded 0x8f2180c3010df2)))) (q (q (q (w 0x114a27cc23f11f2 0x5945ac44538a22 0x114c3344511804e 0x114c3784517935a) (w 0x8a451088408a63 0xce43128a89025a 0x2d8401383010a4a 0xd144b5457782ca)) (q (w 0xd1426c8648868b 0x10f4215830116ae 0x1a1c0a0848f0de6 0x14c417085770fb6) (w 0x2d8437c83ab16ae 0x19241398770868b 0x10c41a28001061e 0x1bcc35c8577087a))) (q (q (w 0x9c180852505c2 0x1db2187cb610a22 0xd14594443d891e 0xb843798b61061e) (w 0xeac2838516861f 0xd163788b570df2 0x10f437783f70b1d 0x19240e9823d02ce)) (q (w 0x149434381b916b2 0x9c17086f30602 0x19a44d681a3061e 0x2d3a1a2c3450a0e) (w 0x97437c8b570756 0x2642283c687091e 0x1446099858f07ee 0x1d6c1fb82a51361)))))) (q (q (q (q (q (w 0x149437686b90a62 0x12a416a86f90756 0x244423742a5895e 0xfdc5a8814b05e2) (w 0x1ae415289910eb6 0x974013852516ae 0x12bc25482d50d0e 0x60428386ef0a22)) (q (w 0x1bcc180830f068a 0x27044c8414b85c2 0xd1417086f3061e 0x554013814b0cd2) (w 0x1bcc187899102e2 0x52c334834505c2 0x27dc3014155804e 0x1ba412180cf0dce))) (q (q (w 0x1e243d28625014a 0x74026880b031a 0x26440b8819b033a 0x1ae41808525061e) (w 0x19a41a282e10de6 0x2d42013c0270296 0x2644013815507ee 0xc041878345095e)) (q (w 0x9e35c82e10de6 0x1f8c0cf88c3003d 0x189a00fc97b13da 0x1f5c31a414b81de) (w 0xa96128897a82ab 0xb8612d83710cfd 0x25c2180c2cf05fd 0x29f2187c26b02be)))) (q (q (q (w 0xa9c43f4371891a 0xeae1818305054f 0xc141f482a707d5 0x14942d942a78606) (w 0x6405b802e8a0f 0x109c182815b00de 0x10dc14d83eb056a 0x15a00cc3c50706)) (q (w 0xeac53f402f8426 0xfa41e2832b00c6 0x1832037c3c50656 0x29f205bc73d0742) (w 0xf141f442b58fea 0xe1443f85118656 0x86c40c451794fe 0x1d441c08afc8a63))) (q (q (w 0x15c0a387c505c6 0x15de1c383c5125e 0x1eb22d9c14714f9 0x16a2298c50d0a62) (w 0x1c0c18689190542 0x207c05c86311532 0xa4c29885b3090a 0xd14000857705fe)) (q (w 0xb6402b81470f8a 0xdbc1c382e3125e 0x6140db81bd14fe 0xf1403785170926) (w 0xa844a8406f8656 0x1ab20a3c6950c66 0x1d8a0dbc703019a 0x6bc3d043458aba))))) (q (q (q (q (w 0x145e1bc886e8927 0xdaa298ca3f164d 0x2a437a436b85ca 0x1cfc07487448aef) (w 0xe5a2d9c55d0ab6 0x6e44b645bd84be 0xae084802a8cd3 0x5c40ce81590ed5)) (q (w 0x1a1e0f4830e8213 0x10523b6c20f1079 0x1d340c44415885a 0x10b613080ee8313) (w 0x1dc62ab88290599 0x18b438780fd0bd1 0x1c3c1b285e88f4b 0x1bbe37f862d0dde))) (q (q (w 0x29f43ebc4ef147d 0x1f8e50786248fb7 0x19942cd81110461 0x166e14b8b3a8463) (w 0x18a23ebc7d71645 0x5c413748199396 0x20e2416c71f04df 0x284c3d785d509ca)) (q (w 0x844107896d13ce 0x84c0e681d909b6 0x20e62b181c4839b 0x1d8a41ec1b31401) (w 0x1c7441e87231352 0x2a543f584e50f3a 0x158c0e2896d0f5e 0x1c9c38685e70afa)))) (q (q (q (w 0x84c202840b080e 0x158e10782090422 0x83c10485571409 0x284c41c87ea8ec7) (w 0x1d8c107820913ce 0x7360e685630426 0x284a0e2c4db0389 0x22aa2b1c209041e)) (q (w 0x139c240865d11be 0x1e34321887d145e 0x3cc10782090892 0x2cdc2ea47638fd2) (w 0x83c32e839d0422 0x136c4c683cc8f3b 0x1d8c3ce820b0ac6 0x1fae0e684db0ac6))) (q (q (w 0x3341db80a10df1 0xe7410d85f30c6e 0x1d8c3ce825b0fd6 0xede0e684db0ac6) (w 0x136c2b187630799 0x7341db86b3073a 0xede0e683b70f22 0x279a3b1c7751695)) (q (w 0xeda3cec20f0412 0x60410784bb0426 0x279a1dbc2090f3a 0x1fa410981c5041e) (w 0x8240e2c3b7039a 0xede2af8636839b 0x1a1425f87b10189 0xbbc348479d8d06))))))) (q (q (q (q (q (q (w 0x1d7410b84cc85df 0x15f62be83590816 0x16da3f4c1d90a4a 0x16f407847eb89ae) (w 0x15c55581c49073 0x15442a082130412 0x29f402ec0a500ba 0x217607d877a838b)) (q (w 0x284c437c55b0cb9 0x84c44bc20910fb 0x16cc3a3402f805e 0x15e26d80568b67) (w 0x1b8a017c20f005d 0x83c32248c38ab6 0xbc0e683c50412 0x9344378b06805f))) (q (q (w 0x6e00e801a90df 0x2a0a00ec22d1345 0x29dc37d422d86ea 0x23e616f894e91bf) (w 0x118a1d8c28b0761 0xc9400c44638a4e 0x244629389b68033 0x295213fc28904fd)) (q (w 0x97421e49198922 0x2fe12d80be84bb 0x17a12dc25b1089 0x1494581405f8a4a) (w 0x1dce5a38772887b 0x622037c11700dd 0x22741a441899402 0x211644e88808693)))) (q (q (q (w 0x1f02440c8851249 0x97c07547c184c2 0xb2e0b282ca84bf 0x135a28cc4ef0a31) (w 0x2acc5a8426184c2 0x250e09c88d2924b 0xdc24a2c4f51289 0x3f41b2437189e6)) (q (w 0x253e29389b886cb 0x1e7220fc1af083d 0x290c2c8479d8d1a 0x153e244854e8b23) (w 0x24ba377c7a50ddd 0x156c436487590ea 0xb9e19482e690db 0x153a2b2c0fd0ac9))) (q (q (w 0xf14020454f89de 0x254e2d486968083 0x6424acc11307cd 0x73402b419180aa) (w 0x44c480860280af 0x206c53e41cd8a9a 0xef42df481b9562 0x7321dec6e70bc6)) (q (w 0x7362a680f3114e 0xbc1de881b00a6 0x282c08d811901e6 0x27ea40dc0570a9a) (w 0x124400082df11f6 0x206e2a6802f1036 0x184c39d83430e0d 0x14c07849018e92))))) (q (q (q (q (w 0x173406b8706931b 0x35c2e749a98c26 0x26a42ad87090c2a 0x46c08980f3005e) (w 0x206c2a08a0b00ae 0x1c1c2ad870880af 0x173c2ad85cc81af 0x12ec51a85d49037)) (q (w 0x7341de49a98c92 0x3cc08c854d0236 0xef64d4896c839b 0x26a6358855b0d65) (w 0x30c4a6855b0c25 0x261c45540c381ae 0x8243b6865d12ea 0x15c2248491041e))) (q (q (w 0x1fa41de4449805e 0x158c4ed878d077b 0x15c107826b0412 0x1e341de897280af) (w 0x112402b824d160e 0x83c44b8211041e 0x27f44ff800c80af 0x153447342118aae)) (q (w 0xbc16f865d12de 0x3dc302402f80ae 0x824107802e80af 0x8262a68a7c805f) (w 0x183a107ca070851 0x1bea1dec6150aba 0x13cc3124449819a 0x84c01744f38c5a)))) (q (q (q (w 0x158e02289d0805f 0xddc470839d0bc5 0x17921e7c3d1079e 0x18d2039c10300e6) (w 0x218408443d18ca2 0x8843d2476d934a 0x225e23e80ae8fd3 0x189c31483d10c6d)) (q (w 0x33434e43d18ba6 0x97a470c6230daa 0x2c03548e7813e 0x274c384406b800a) (w 0xede1db8628929b 0x17b2069c55701a5 0x13d4354496f90ce 0x77406949758cfe))) (q (q (w 0x4a2069c1d3049a 0x123439941dd835e 0x86c4c249ad8dc6 0x119c16780ae9363) (w 0xca4023446787da 0x6402783e4936f 0xca41d88773057e 0x286a027c431078a)) (q (w 0x2a4316477385e2 0x4b41e149b98d1e 0xd6c3a682189383 0x272e01780268433) (w 0x25aa3d1c1af0f45 0x8844c249d189b2 0xe5c546862e93a7 0x27de3fe8a7c93db)))))) (q (q (q (q (q (w 0x23a4fdc0f31499 0x27b431b408f805e 0x1f1e318802f0f8e 0xfe43e3876f1335) (w 0x25cc111815b02ca 0x8ac0c0824d0362 0x1f1e3fc8a7c8edf 0x31606283370461)) (q (w 0x20da118c76f13f5 0x21fa3b7c6330732 0x73c53f824714a2 0xf4c53e41cf878a) (w 0xe5c0748a7c906f 0x18b430d84f50a1a 0xe1c09687e293db 0x219459447e386de))) (q (q (w 0x245c18181a3009a 0x155c1cb83e5059e 0x1f8e30d87e30c5a 0x18cc4f68523101d) (w 0x29f23f1c7e313db 0x27ee2868397101e 0x149c30e81c70c81 0x19b42fa862713f6)) (q (w 0x18dc4f684b311ee 0x1f8c18e818307a6 0x1884315861b09ea 0x13d6017862d0aae) (w 0x13d4467821d13b5 0xf94331812489eb 0x13d42ab836108f6 0xfa42798836824b)))) (q (q (q (w 0xd862868557072e 0x18cc07485250ec5 0x1894279842b0822 0x18ac1cb83830432) (w 0x18b4311862f0c42 0x14342798a7c8823 0xd8420883eb07a6 0x1ff41cb8557024a)) (q (w 0x3a40aa412589ea 0x104601787b486c3 0x13d6218821911e1 0x9340e981b309f1) (w 0xf5423d8973095a 0x261a0e9c5250ab2 0x24723b1c3c50ffa 0x6cc48b88531176))) (q (q (w 0xe5c419848b0002 0x29f441983290692 0x1ed40e9861d0ec6 0x20bc1cb83611496) (w 0x12cc01786370c4e 0x222203ec07d11fa 0x74e31887b30822 0x18dc417839700fa)) (q (w 0x20bc1cb82b480fb 0x1574017807d15be 0x187215ac6370c62 0x18944e383471126) (w 0x24b430e44118bea 0x189c1cc84108ec7 0x188403e86330cca 0x1f2453e44118c56))))) (q (q (q (q (w 0x20bc1cb82b50822 0x1574017807d15be 0x1dba15ac6370c62 0x18dc15a807d09ea) (w 0x188a208c62b0c42 0x122c248862f138e 0x9ac0d9800114fa 0x212c257476f872e)) (q (w 0x174c49a80268fc7 0x1044122876f0232 0x554426824b0c3a 0x2b7c15a84f50c6a) (w 0xbc30d807d0c66 0x17d431b8627105e 0x1f631586210cca 0xad643684711089))) (q (q (w 0x1f431b839907c2 0x9aa208c6330c6a 0x219227ac6351106 0x6cc15a8001127e) (w 0xe5c20884f50346 0x18dc03e862d0732 0x19dc30d86330c6a 0x55403e862d102a)) (q (w 0x9aa15ac633109a 0x8844b9441193b6 0x277401782b489eb 0x19de0c187c6856b) (w 0x1dbe1eb82950569 0xb2c3f284d912e5 0x1dbc13981250cae 0x1dbe15a807d07c2)))) (q (q (q (w 0x49613981250fc9 0xa2c09288ef0f8d 0x18841b0882f072e 0x18ac27982b50966) (w 0xc7433b412580fa 0xd844178397024a 0x13cc15a84b30c42 0x49603e862b0ede)) (q (w 0x136429982450821 0xca43e34273899e 0x1dbc2798273024a 0x18dc4178399072e) (w 0xad4259836100fa 0x20bc1cb87c6824b 0x2b3c15a84b306c2 0x2112139c07d024a))) (q (q (w 0xf141948157153a 0x1f4310862b04e6 0x210c3b14273824a 0x19942fa86370732) (w 0xf5c15a84b306c2 0x211416c889b08e2 0x18ac310807d024a 0x74c03ec27307c2)) (q (w 0xe5c4178637056a 0x1ab423f86aa824b 0x9ce060839483a7 0xb660608a0d0bf9) (w 0x1a821b0c8bf0d5d 0x183216cc98105b2 0x20e21ebc5c701ee 0x1d3c38343e18152)))))))) (q (q (q (q (q (q (q (w 0x7c25744118dfe 0x421a8389035e 0x7e0998a490ce6 0x2c52099c3ef1385) (w 0x10d418489190526 0x13121c4c1b9169a 0x27c42da44c58f56 0x7e00f86dc89e7)) (q (w 0x191410884891189 0x2ec04183628a67 0x2afc34440838132 0x229c4a885fa8177) (w 0x18d41bc85d28cef 0x1d8e08c85668e9f 0x272a045c0ad0115 0x12cc47b40ad8b52))) (q (q (w 0x76c03f87b68edf 0x268c0af8a2e83b7 0x1364361871d050e 0xe0c47b843b0a16) (w 0x14861a385208f57 0x1f1e26881c7154d 0x160e2c189cd0521 0x20562e480510c61)) (q (w 0x1c1c2f880a70c69 0x247a053c6f70e8a 0x2b1a167c2d3059e 0x123c3b042d38142) (w 0x162a41bc7350e12 0x7642be484387ea 0x178c28985f283b3 0xb0c023846c8afb)))) (q (q (q (w 0x11b62af873c8587 0x21160018065113d 0x2aa425c2930765 0x2b2c30340ab89ca) (w 0x21b424b8a7c90db 0x13942b08607104e 0x184a24bc6130a1e 0x1f1c30240ab8156)) (q (w 0xbc2fd44e58c06 0x183449685fd09ca 0x2ac241847f097e 0x2ae3098495092e) (w 0xc7e1f4831f07cd 0x125e4bf878d1219 0x13960fb84f7004d 0x5da2b0c52314f5))) (q (q (w 0xaf423b84ad08d2 0x38a234c3210ac2 0x8dc103456183e2 0x264c002802103ca) (w 0x1c2010ca07041e 0x86c4bd407184ce 0x9aa103ca0103cb 0x2134226420f95a6)) (q (w 0x149431787e10c66 0x26440b2820684cf 0xf4405e8b20840f 0x8a40f4854d0b0e) (w 0x26440b2802f040e 0x1c542688766889b 0x181e26d868b0e2e 0x17bc268822d004d))))) (q (q (q (q (w 0x273c01b422d8ca2 0x1a5c3a2809f004e 0x13ac303822d0be2 0x18d432885d28c0f) (w 0x113429286070c52 0x2644215802f023a 0x280413480f3040e 0x22640b2897a823b)) (q (w 0x194444642079402 0x34c423444d92c6 0x179440388e681a7 0x13ac22686290d16) (w 0x25ec26d81f301a6 0x10ac500802f04d2 0x47408a893b01e6 0x34e4c88165040e))) (q (q (w 0xca08ec0a9004d 0x93410d8b410a4e 0x524235444d878a 0x1fbc43f82190832) (w 0xfa40c1852911fe 0x8661e2832902ae 0x86449685350899 0xd443287310faa)) (q (w 0x60c1f483ab009a 0x1b2c39283c50652 0xd633486950346 0x86601785bd0d29) (w 0x2c9220cc9090e89 0x11ae18c844d8432 0x17ba29ac09f04c1 0xa742c94607965a)))) (q (q (q (w 0x1cfc242846a8ecf 0x87418747c78cf2 0x1cfc45e87c6861f 0x1f861278a388f8f) (w 0x1944135811b0e29 0x6ec3a38745161a 0x11ac24787310862 0x6f431987e10b32)) (q (w 0x11ae38285ef0246 0x18cc2ccc0510f29 0xbc34a821901e6 0x1f1c23585cb0bde) (w 0x1062328c679165a 0x93c1358669043a 0x10663288b2d0f8e 0xbc34a82191635))) (q (q (w 0x18cc38a87050bde 0x293c59684190c22 0x1e5a20cc7050e2a 0x6241d58035125a) (w 0xf1419483e907d6 0xbc33c86cb0e4a 0x106201ac7c70ca2 0x11ac01a8715020e)) (q (w 0x2cac3e38b2d0cf2 0x19e410c8a3f0632 0x1ea42d98714806b 0x1bd201ac035020f) (w 0x15dc41c44198ef2 0x1a5431980cd00a2 0x1abc2e58705005e 0x14c2235c679006a)))))) (q (q (q (q (q (w 0x2972298c3190432 0x61415083ab009a 0x1b8419583c514fe 0x1c94235811b0a62) (w 0x1c1401a86af0cf2 0x454116446b820e 0x25b43a287471132 0x6f419681bb119e)) (q (w 0x1214247873f0e62 0x29f4150802f147e 0x4563708219147e 0x43c44c843512d9) (w 0x18440de81230e62 0xd9456d873f091e 0x2242f786f50aca 0x19e410c8a3f022a))) (q (q (w 0x41c18c802f0d2a 0x18cc370846b0e2a 0x5442e5410f8e0a 0x1abc33c8633021e) (w 0x11ac38a8705006a 0x28fc0838679164e 0x60a01ac2190632 0x29141f4410f966a)) (q (w 0x29fc0378188822b 0x1be1e28117048e 0xbd208bc1f30a15 0x6ee21a8145035e) (w 0x2642069c1b301a5 0x5c44ce422d8326 0x41c22642f58aae 0x11fc0dd873e889b)))) (q (q (q (w 0xff439c841312da 0xc7a0ddc03502e2 0xfaa235c3c50232 0x1062298c3c50756) (w 0xca41534419805e 0x93c3438586854f 0x41c591456596aa 0x181a083c219147e)) (q (w 0xa94357421981fa 0x1c9406080cd0c22 0x7442c942a5806a 0x8fc2fc81bb06e6) (w 0x202c36583130482 0x6ec2fc4313806a 0x17e20ddc03502e2 0x1e8417d83fb1222))) (q (q (w 0xa9412881bb033a 0x41c2ab80350626 0x1abc0608611017a 0x1e8415241bb819a) (w 0x123423181710e62 0x1abc0dd86e10826 0x2f40838035019a 0x124c21a844e8377)) (q (w 0x6ec38242a5883e 0x104c3b384288377 0x118c0c981d107fa 0x2574120823f08a2) (w 0x33430886af04a2 0x41c2ab80350182 0x1c14120c1bb017a 0x6ec01a81af12da))))) (q (q (q (q (w 0x58417e84268627 0x1abc4b6810902b2 0x1ce438280cd0482 0x1cfc241847f0dc2) (w 0x6ec08380350626 0x1abc128846282c3 0x1c1406080cd0c22 0x120439f81af12da)) (q (w 0x6ec0b087310bf2 0x5860838035017a 0x6ee38a82190831 0x1cc424686e1078a) (w 0x1062120c161020e 0x1c5410c82fd82c2 0x3cc44c4219878a 0xa9429982fd0627))) (q (q (w 0x1b8420984830e7e 0x90408380350432 0x8640d980348433 0x120c25f81ba8433) (w 0x41c0b082190e7e 0x5860d782a4820f 0x51a083c1070c65 0x10c44c84147809a)) (q (w 0x67c45d83048377 0x1062120c4af0433 0x18cc08382a1165e 0xa86083892d0d5e) (w 0xbf60c487a70cc9 0x1bd4319813b11c9 0x67a209c02f0d2a 0x1bd40178413028e)))) (q (q (q (w 0x1132083c035020e 0x6cc39f847f14c2 0xa8439c8107006a 0x41e08c8b0e806b) (w 0xd7c230893105fd 0x9040c684ad00ce 0x3ec26b41478366 0x17c42ad85f28543)) (q (w 0x104e0d9899085ff 0xd214ac2950069 0x248c53e4419932a 0x109e2af85f2883f) (w 0x29342f684850bad 0x8742ea44299296 0x69401a444d8446 0x16d40298684834b))) (q (q (w 0x9ec13b8910889f 0x109e21385e488c7 0x15de2f680a30d25 0x1cf42ad89e90e75) (w 0x1a8c2af8a368b27 0x1b322d9c59302d6 0x21f22e5c6d10ab6 0xd222ebc137026a)) (q (w 0xd6c10d838d055e 0xb2c43e42af87be 0xabe1ef892f055e 0x175405189470975) (w 0xbc074822313de 0xe36111865c8597 0x17242bb80250779 0xbc39086c70bda))))))) (q (q (q (q (q (q (w 0x47c16483a70596 0x9c1b7859302da 0x257c1578387005e 0x9416588a8804b) (w 0xd6c017802706de 0x21241578383070e 0x21d2012c2af0446 0x1424012847b0962)) (q (w 0xabc10e82af07be 0x2b0c1df8732804b 0x2b4439a411f8dc6 0x141c08f855b0fb2) (w 0x12942e584951036 0x21d418483290676 0x26d41f4821d133a 0x47e0c0802f1132))) (q (q (w 0x21f40b6c1b91069 0x216c51742af925e 0x17541aa87870146 0xbc2a0853b0f1a) (w 0x88c43983870302 0x9c012811f055e 0x1b92012c167005e 0x38401a42c99186)) (q (w 0xe644ce852501ae 0x60c43e82c9023e 0xd541f88a2e81c3 0x3a408fc02f043a) (w 0x12cc1fe87870cce 0xbc0b680e101d2 0x60c2c981670302 0x960178027004a)))) (q (q (q (w 0x3862e7855d0b91 0x4fc0e481c302d1 0x14ec10081ff027a 0x1574349413d8a82) (w 0x21ca09fc02f0d32 0x9443a41698446 0x150429d882a804b 0x8942ed416d8282)) (q (w 0x5ac35489a902da 0x12cc1fe8787004e 0x26a42ae86ad01d2 0xbc01289c5146e) (w 0x962c9816b0302 0x5b64f3855f0cb9 0x136c0e1c223043a 0xd2012c0250393))) (q (q (w 0x4f609e81bf07fe 0x17b431888150f29 0xd2165c5410aba 0x16642f9435b8a4a) (w 0x4fc2a082cb0c6e 0x150426b42cb81c2 0x18dc2ae8630877b 0x46407982ca87e3)) (q (w 0xb2e012898f0236 0x15042d9811b0fd5 0x94079859302d6 0x1c3c2af873482d7) (w 0x1b3c2af86bc87ff 0x157c38544b187a6 0x211c01a44d78e52 0x136c08c82fe8a13))))) (q (q (q (q (w 0x9407983bc8b67 0x17062af85c0877b 0x14ec132813d03fd 0x12c426b85930a82) (w 0xb2c0b3816b09b6 0x17042e7413d804a 0x996126816c82d7 0x4f408d83d31035)) (q (w 0x4f61658025077a 0xef634b855b0d31 0x1a62258c02f07a6 0x12c426bc68b0abe) (w 0x47409e44b1805e 0xbc01282cb0962 0xb2c1e98154827b 0xeda012c13d004a))) (q (q (w 0x1c42012c025027a 0xbc26b413d88da 0x102e2058ab88597 0x21f43c3825d145d) (w 0xbc0f489ef0f1a 0x6e40d180250302 0x98404f83bc88db 0xf4c2d981551036)) (q (w 0x17ca258c02f01e6 0x14f43a944d78aba 0x11b443a45938a82 0x164c0d4896e88db) (w 0x16cc43383bc8353 0x164e017853b02aa 0x4fc1f881a901c1 0x46408d859307a6)))) (q (q (q (w 0x14ec43341a98a76 0x89421383b70596 0x9413581a909b6 0x10b20d4c46d037e) (w 0xb642d44427825a 0x7ac0b4892e885b 0x30412f41698352 0x25cc25d812d01ea)) (q (w 0x8943df85d50b3e 0x12cc0f0824f0446 0x6a40f5802f01d2 0x7ac43e416982d2) (w 0xef20f0c1690352 0x14ec41043bd805e 0x55411083bd005e 0x5a60b481e1037e))) (q (q (w 0x2c4c0b588db02d9 0x136c1db805b00a2 0x5ae0b481a903d6 0x786351855f0d65) (w 0x292c1ff811d1289 0x6a40df802f04ca 0x5b208ec1690596 0x96c0a083ff1496)) (q (w 0xb2c1db811d03c2 0x4f40d481eb02d6 0x4760b4898f02d2 0x21f209ec53901bd) (w 0x88411281699132 0x8a20b5c1c90232 0xd520b6c02f106a 0x5b40748223027a)))))) (q (q (q (q (q (w 0x9140e48025005e 0x14b434e413d83de 0x9fc21580270082 0x1aac206802f1322) (w 0x4f44d480e90d36 0x2a2a020c16b0392 0x98209eca010312 0xbc4b9816b825a)) (q (w 0x167c3ef85d50202 0x93412782250446 0x64416441018082 0x206c0a08165031a) (w 0x10408083bd10de 0x72401285410a7a 0x1cd42ad87328083 0x5b64378a4b0203))) (q (q (w 0x88c517878d0f0d 0x5b6017824d02da 0x4f61e2813d0305 0x1e1c35480df0d1d) (w 0x14e407484b307fa 0x5b41228025005e 0x37e0c081c90082 0x43e1e28329021d)) (q (w 0x2fe02880f7017d 0x26a429c80c312f1 0x30c129887c8187 0x5b406f81011496) (w 0x91401281810082 0x191408f80268083 0x2314074813d119e 0x46c017813910fa)))) (q (q (q (w 0x2262061c1c90676 0x10406180df8236 0x88c15740c38392 0x30c0e4804101be) (w 0x30e08d84b08083 0x10602081c904d6 0x18b206fc3290605 0x68c2a0853d0ea6)) (q (w 0xff43c380250082 0xbc0e480e90966 0xff43c38b010302 0xbc0e480e90966) (w 0x47e02081bd0302 0x47c0a087530c35 0x68c2a0853d1602 0x1e1c0128041037a))) (q (q (w 0x72407484b307fa 0x14f40c58181005e 0x9402081a30a82 0x1cf42ad873a823f) (w 0x141c2528ad8827b 0x12c42e5802f135e 0x21f40e4821b037a 0x6e443784f91522)) (q (w 0x47c08e81810082 0x47412e8100823b 0xef402081a3004a 0x14f4447411d823e) (w 0x206c01281a30a82 0x9608f8041037a 0x60c1f484c90755 0x9416483c50652))))) (q (q (q (q (w 0x175c09e811d1352 0x68c0de84b1023e 0x1ad2012c1c90082 0x10613a8277112a) (w 0x111414382a91085 0x16d405f85fa823b 0x15dc05184d6817f 0xfc208fc13f005e)) (q (w 0x21d2070c0e100a2 0x3ec29a4025804a 0x1ab42ae86b2827b 0x150429d895482db) (w 0x940c088dc8313 0x62e13b800f04f6 0x11bc09c824d061d 0x9dc360827b0446))) (q (q (w 0x9a0c5c0250316 0x1b0c0e381410312 0x148c46b869b006a 0x1a0c2ee818b0a4e) (w 0xbc13d800904ea 0xe520c4c0250302 0x2a2c3328399102e 0x1c7437f87fb0f56)) (q (w 0x28c0e388a10a72 0xd42ab85410a76 0xbc01380250a46 0x92406385fa8317) (w 0x1a343448a8b0732 0x148c01a85570316 0x31e0178027004a 0x1a7435480a30b35)))) (q (q (q (w 0x14ec063867f0d42 0x148c01a85270312 0x31e0178027004a 0x29c415f88f11515) (w 0x155c0c0802f0862 0xc720c5c0250a46 0xca40c18381113a 0x62c2ab8025018e)) (q (w 0x14ec0ff40c78312 0xd409f81c70a82 0x31c0b68027023e 0x9401785270a46) (w 0xf1410e8210818f 0x5b61118559023f 0x47e111811f0049 0x31e01280c702d9))) (q (q (w 0x9242ed88930ba1 0x5b454585270732 0x9c2f385e3068e 0x9408f80e9005e) (w 0x31c3f380c70312 0x16ac0b585d2818f 0x31c08d80f3005e 0x3843ca83f081d3)) (q (w 0xf4c08d80f30a82 0xf4c09f80e9018e 0xd2c10840c7818e 0xfdc2c780af0292) (w 0x155c0128181005e 0xb2402d81cc81c3 0x3a60638155078a 0x5042a0853b0401))))))))) (q (q (q (q (q (q (q (q (w 0x11dc233411f877a 0xdbc1c480e1065e 0x941fb83c50aae 0xd04145830a827f) (w 0x14ec1c4836901c2 0x554497802f004e 0xf144ff82c90b96 0x24bc09f8557004a)) (q (w 0x5541e282c90b96 0xbc096811f0202 0x206a070c0c701d2 0xbcc07d89711452) (w 0x108c001843512a2 0x24bc01780271326 0xf144ff83bd02aa 0x4f440d411f8aae))) (q (q (w 0x5a41de892f037a 0x24bc012845d1196 0x5541c4892e827b 0x50408083c50592) (w 0x8a209fc0c7077a 0x217440d4149805e 0x22644da81bd1352 0x47c09e813f0292)) (q (w 0x9409d81410202 0xb2402d83bd125e 0xbfc0748155078a 0x226202dc0c701ae) (w 0x4041c48149101a 0xd1c02d836d052e 0xb2407480e1006a 0x4b4497815501ae)))) (q (q (q (w 0xbc29d83c5004e 0xa9c164405b818e 0x206c0c7804d00aa 0x14f444c81a3037a) (w 0x24bc09b805b0a82 0x16640aa4055818e 0x154079811b1036 0x31c2a083bd05fe)) (q (w 0x211c1fb893c80ab 0x22c401340e18a46 0x452074c3bd005e 0x45208fc1bd0676) (w 0x163a09ec49f0942 0x26644d4413f805e 0x7fc1de81bf038e 0x150429d80270146))) (q (q (w 0x31c17f83bd005e 0x30c09e813e82d7 0x16c0c0816b08ba 0x50408080250b96) (w 0x30e0638055077a 0x4f407989ab02a9 0x11642c789a901ae 0x60401780c30a4e)) (q (w 0xbfc01285cb00b6 0x1541de81410202 0x9402d8295018e 0x31c07482fe8187) (w 0x38401a892d1352 0x16c1de81410202 0x15406380250302 0x8a4063892f0186))))) (q (q (q (q (w 0x452012c0c7005e 0xa8202ac33b0236 0xef42a08155013e 0x6e402a881b05fe) (w 0x16c2e5892f004a 0x4641bf4025818e 0x88410d887c80ab 0x960128225004a)) (q (w 0x9601284db0386 0x16e1b78947004d 0x1a22061c12d128d 0x35e30d80c78b62) (w 0x3ba070c5a9004d 0x81c4c840e9937e 0x13407980e88203 0xf1410c813d02aa))) (q (q (w 0xbc194818d0f26 0x136c11083bd0b96 0x94000892f0366 0x26fc50e40e98a82) (w 0x12bc19d881b02aa 0xbfc07482c902ca 0x6cc1de84db0442 0x15040128001125e)) (q (w 0x6cc44c814881d3 0x15040128001125e 0xf14120413d81d2 0x13402982c90652) (w 0x24bc0d984db005e 0x3bc2a080250002 0x4f4079811b1036 0x15041de84db137e)))) (q (q (q (w 0x4f408c8168827b 0x449781b309b6 0x5540748541004a 0x941f1800081d3) (w 0x9643a80e90a82 0x9453e40e993e6 0xb7c02e8b38827b 0xbc411413f8c6a)) (q (w 0x2f42068005027e 0x1c5c0e785cc827f 0x3d407c80f70be2 0x184c366872701e6) (w 0x33c31a813f0293 0x1edc4a986f6827f 0x18d40a4813f0e66 0x2f403f8085019e))) (q (q (w 0x2f40178952810b 0x65c43d413f8dee 0x130c37b415580ce 0x5a60df81d70d2e) (w 0x266c0b48b070475 0x284a0b4c635010a 0x5b64cd816b8cde 0x284c1288149027d)) (q (w 0x7a4509413f9336 0x5b409f823d1336 0x5542d0413f8c6a 0x174269873282ab) (w 0x23d20b6c02505be 0x6262108305094a 0xc2433081b30e81 0x5a40aa8a670346)))))) (q (q (q (q (q (w 0x155c3a485270e76 0x11cc3a0418b827e 0x22ec0c58303115a 0x6840b6814d0312) (w 0xff40aa806514ce 0x149c3a480350e76 0x5a409f85570a4a 0x9416f805d1336)) (q (w 0x1fcc3fb890a827f 0x55609f80650f02 0x13ac55a892b0b41 0x5560aa813f0f06) (w 0x5540b4c7f303f1 0x2ad43bb4155827e 0x1ddc0a6878082db 0x5b42d080650342))) (q (q (w 0x19609f8155010a 0x1fdc27586531201 0x34401e80650dc6 0x1163bb8635008a) (w 0x7e40ed801b0b41 0x1e0402287770fee 0x1140b48780808b 0x2160128208808b)) (q (w 0x126209fc43f0411 0x5aa0aac1710a4e 0x5c44cd852702e2 0xf40aa89a482d3) (w 0xf60b4817100ca 0x5562de802f0d2d 0x12720b5c2210be1 0x242c0b78127032a)))) (q (q (q (w 0xf41fe86cd008a 0x5bc00d812682db 0x6e36680450efe 0x1bda0c4c0250aa9) (w 0x1b4035816d0036 0xf458e81550312 0x6641dd89928037 0x184022877702ce)) (q (w 0xf439d87070dc6 0x55453e801b0b9a 0x9401e8af3163a 0x85410589708037) (w 0x2a405086970be2 0x19431a86f70e4e 0x3ec0b540458036 0x18d407785cd0c6a))) (q (q (w 0x524128826a80db 0x1b44b880ef01e6 0x1940318195008a 0x1c9c0aa86350036) (w 0xb6c2c6401b809a 0x33c128809501b6 0x114107867a808b 0xd8a022c13701e6)) (q (w 0x25c337857f010e 0x25e4de849680db 0x36e0128483121d 0x243a0a4c82f14f9) (w 0x5c43374155804a 0x5b654b86d282d7 0x2c9a0c4c6390001 0x12840ce418b804a))))) (q (q (q (q (w 0x5cc4308765015e 0x1f9409882870516 0x27fc10881ed03aa 0x22ec0a283f70aae) (w 0x2b7444b4131834e 0x5ce1fb855713fe 0x131c2ab8435071d 0x3f44ee418f87ee)) (q (w 0x28b44b94191889a 0x4fe012813e832f 0x6860448063078d 0x23520d3c025083d) (w 0x88c1c741a9804a 0x70e1ec8a470aae 0x23120e4c3c50f1d 0x197425d89730a9e))) (q (q (w 0x9c32281cd8422 0x15341e2802f0446 0x70e01281c3006a 0x942a683c50399) (w 0x1d0c2a78702839b 0x942a686310e6e 0x70e10e81c283af 0x7bc07282d70071)) (q (w 0x18ac09740e583e2 0x73436c41db8c42 0x7361e28137026a 0x1a0c02980cd07c1) (w 0x1ad435d85b90d36 0x272c1e281cd025e 0x1f920e6c1db005e 0x73401a82830572)))) (q (q (q (w 0x7360e1855705d2 0x155c3f2860914f9 0x1e043d6854d078a 0x70c3ae81cd005e) (w 0x1eb410441db804a 0x70c017878103c3 0x4cc34941eb804a 0x120c16687030d5a)) (q (w 0xf142ab81eb0dba 0x20a425f802f1396 0x4ce0ed8035039a 0x940e187c303c1) (w 0x25cc07285f4839b 0xd400081610496 0x20cc24887f90ffa 0x188c313861d039a))) (q (q (w 0xf542a686350c6e 0x4cc19f81c307ba 0x21c06e41cd878a 0xe40fa836306a2) (w 0x17a2043c28b0136 0x20c4dc89ad05d6 0x6bc0b188cd054a 0xf5404384df0a66)) (q (w 0xcfc0e183dd07b2 0x424683c50266 0x272c01a854d0922 0x376054898c8107) (w 0x33412585fb0b5a 0x1a5c02c861283b7 0x153401a808303b6 0x1660e689cb0386))))))) (q (q (q (q (q (q (w 0xcfc1ee81b304a9 0x25da041c3c50266 0xf1400fc01f01ca 0x70c1ee83d50a9a) (w 0xd620edc133051e 0x67c22e806b03be 0x5940ad899b0952 0x155c0728977035e)) (q (w 0xa3c0e183dd07aa 0x77e1e28133067e 0x7861fb82e70531 0x16404181df03b5) (w 0x1662a684910002 0x78442a81df0001 0xcfc143854d0aae 0xf1400f83c50266))) (q (q (w 0x70c1ee83d50a9a 0x14fa00fc133051e 0x16ec00f860101ee 0x73402c89cb0d0a) (w 0x26401c401f878a 0xd443888908107 0x70c02c8685003e 0x181200fc3c51396)) (q (w 0xd404381c7045e 0x1bfc0b081e10976 0x2794248848d0002 0x155c00f86d50d12) (w 0xf741ec83d50a9a 0xf14099833f050e 0x15b406e401f839a 0x7c34c86e50b9e)))) (q (q (q (w 0x7341e289cb0a9a 0xb6457c8360803f 0x5840f088ab010e 0x124424480010d56) (w 0x1acc34e86a10ffe 0xf641ea854d0aae 0xa1c3d689cb07ba 0x7341e28133067e)) (q (w 0x164017801e80b3 0x7c01789f2803f 0x940e1854d0f5a 0x1660d98100803f) (w 0x1e041044099929e 0x3760128ab10386 0xd1c043863b0b59 0x7840b080350fbe))) (q (q (w 0x17142e38335025e 0x123424485c90002 0x16e406e84830922 0x170c2e785bf0b5e) (w 0x15341e285570b76 0x9c1ee83d907aa 0x128c2b187ce810f 0x155c036866f1266)) (q (w 0x118c1ec83d5078a 0x266c299406d82e2 0xf1447d812f00da 0x12e206ec17108c6) (w 0x14ac1f780351316 0x7c06e872f08ca 0x23ec2a281c30f02 0x1b1404c4101878a))))) (q (q (q (q (w 0x7c1ee81010dba 0x123424183c511f6 0x153424880010912 0x23ec04c86dc8203) (w 0x3743a54133878a 0xd414181330a56 0xf742ab8101068e 0x23ec013801f0386)) (q (w 0x15342488001078a 0x4bc03689428203 0x1d0400d873b02c2 0x408087330d9a) (w 0x120c248848d0912 0x70c2a683c511f6 0x784588401b803e 0xefc53e83350632))) (q (q (w 0x1e0404380530036 0x153418480270386 0x1b60128557078a 0xf1418c81731621) (w 0xa4c03683bf14fa 0x21c029801b05da 0x153418481c30f02 0x6c57e8025004e)) (q (w 0x940e187810a9a 0x2f42b286048037 0x155c0a5883901ee 0x1a2455786fd0a9a) (w 0x7c04380530036 0x374000401b87ba 0xf1409e87c90922 0x1e0400f882f0a9a)))) (q (q (q (w 0x20bc4fb801b0386 0x1e042a683c50036 0x26200dc0250386 0x1ad425f801f07ba) (w 0x1b61e2801b0db2 0x188c013842f0d09 0x1b4000893f078a 0x1b600d84bf0a9a)) (q (w 0x177c300824f0105 0x4bc03680fb01ee 0x1b6431184bf065e 0xf14043801b0d6a) (w 0x6e00f83dd07aa 0x15342c0401f805e 0x20e01282b080db 0x21e012854d0291))) (q (q (w 0x7c19d83c50ee1 0x376012854d15fa 0x1ddc492849b088d 0xcdc19d81c3078a) (w 0x1dc436e4101803e 0x4ce00f833b078a 0x376099810101b9 0xc5a080c4110dcd)) (q (w 0x144c37c87491406 0xfdc58885450202 0xfbc18c843f13c2 0xcec25f89f30203) (w 0xf142a681c3003e 0x4ce017802501ba 0x1d0401a898b1281 0x120c30486f30e06)))))) (q (q (q (q (q (w 0xfbc08081330a96 0x7c19d84bf01ba 0x167a00fc3c50386 0x1f4c01a40dd8286) (w 0x4ce012851a8203 0x7120a1c3f713a1 0x9422d4149804a 0x70e4388a828297)) (q (w 0xd20e2c1d50069 0x132c01a41cd89b2 0x76e291803483ab 0xd20efc3f70069) (w 0x12cc1fe41e18f12 0x7b601283cc83d7 0x14020fac02509fd 0x9427e41ff804a))) (q (q (w 0x826259834c840f 0x14a2105c0250a5d 0x12cc1fd420f8966 0x70625981c0842b) (w 0xd210cc8b70069 0x1d6c01a423d8616 0x96e012844284a3 0x285212ec0251269)) (q (w 0x195c01a4261804a 0x9ee1ac803484cb 0xd2141c4b311e1 0x1f9401a428f861a) (w 0xa9627080348543 0x2522153c35d0069 0x25ac01a42af804a 0xae63ab80348563)))) (q (q (q (w 0x269a15fc4b308a1 0x138c01a42c98966 0xa6614c80348597 0x262a166c4b31421) (w 0x12cc3d742d78966 0xb9e012883085b7 0xd2174c3af0069 0x168c01a42ed92c2)) (q (w 0xc2e542803485ff 0x1d82186c8030069 0x194c01a430f804a 0xcbe5368034862f) (w 0xd219fc8330069 0x2aec01a434b8f66 0x7e625981f8869b 0x2b321a8c02506c9))) (q (q (w 0x12cc27643598966 0xd86259869e86bb 0xd21b1c4b309d5 0x10f401a405f80be) (w 0xdfe490803486cb 0xd21c4c025130d 0x12cc43843958982 0xede0128518875f)) (q (w 0x2d021c7c38f0069 0x133401a43bb8966 0xefe2638034877b 0xd21e6c52b0069) (w 0x941b843d3932e 0xf56012845286e3 0xf6625980250fb5 0xc621e7c025079d))))) (q (q (q (q (w 0x12cc45943198966 0xf8601286ee87bb 0x1f8a1f8c7cb0069 0x12cc3eb43f7804a) (w 0x12cc15a43fb804a 0xff60128836856b 0xd21ffc02512c9 0x94574440d8b06)) (q (w 0x29e25980a68823 0xd2133c02504cd 0x76401a441f88d2 0x86259802083b3) (w 0x9601284b31645 0xd204bc0970069 0x5cc01a41318262 0x63e0c7803482e7))) (q (q (w 0x70a01ac1430069 0x6c1f641438966 0x19cc09e401b87ce 0x10be3a5813c8387) (w 0x21221ac4f10279 0x2b8409e443d8912 0x1b7421886728887 0x11462fb85f2888b)) (q (w 0x114e34e84890d55 0x8222cc0431039 0x19cc0a44021829a 0xb0437f414986ba) (w 0x59c28684711312 0xfc3388990829b 0xb06001802f0366 0x117c0a486730299)))) (q (q (q (w 0x2bc404241498a1a 0x117c0a4850d0ce6 0x25604a80e28293 0x6ea0a6c4d11591) (w 0x108a0ddc90d0326 0x117c107422d845a 0x26e04d80e2841f 0xd8c071c50d0279)) (q (w 0x4524813c86bb 0x14343c383630a9a 0x11e40b7814903d6 0x2107c45f041e) (w 0x222dc5510916 0xbc107445d8a9a 0x840dd835c841f 0x11e40a481eb02f6))) (q (q (w 0x2c721aec45f041e 0xd8c1ae8b1f029a 0x8b421580210376 0x11e40a481eb02f6) (w 0x862a6845f041e 0x1aac34e84531311 0x1804556825a8293 0xe4a05bc3a1016e)) (q (w 0x7541a088930f0a 0x104c05b803f0836 0x52401782c10366 0x11e40b384710a1a) (w 0x20fc145875d0a9a 0x11ec0f8845903d2 0x233458281ef02fa 0x841ad845f02f2)))))))) (q (q (q (q (q (q (w 0x1b944a68454807f 0x143401f8b1f0e7a 0xfe22f816708e2 0x27940178aed0279) (w 0x153422f850d007e 0x17ec0f78560807f 0x1a6434886850b2e 0xec021847b09ca)) (q (w 0x1e8c582820d02fa 0x20fc16a835b02f2 0x117c0108479007e 0xec272867e8077) (w 0x5e43d18b05041a 0xfc41f82d506b6 0xee22f802108f2 0xfc0bc86630375))) (q (q (w 0x117c010835b08f2 0x1534286803b0386 0x139409e403b88be 0x83401d89e50d12) (w 0x153401f87a3160a 0x5e441f847905aa 0x117c286802106b6 0x1cb414287ec8043)) (q (w 0xa0448f84090516 0x155c41f832105a2 0x19da01dc45f0042 0x3bc301809d0f6e) (w 0xe84133403f914e 0xfc31b85f50c4a 0x2aba01fc35b03f2 0x189c077809d0f6e)))) (q (q (q (w 0x2c1404a8045007e 0x7ac01d81bb144e 0x8e41ad8235046e 0x1340318195024e) (w 0xc0c48f817d02f6 0xc8416882dd008e 0x155c23d883f0502 0x8416f805d08be)) (q (w 0x1c02010c45f08f2 0x11fc349403b914a 0x207c09e403f8d22 0x2e41db86888087) (w 0x4f2022c027014a 0xb8409e40478f8a 0x27607e861a812b 0x1a241c482710cfd))) (q (q (w 0xfb411080b90f8a 0x17642da83311172 0x1a3430d80f501ee 0x2962fd869901e6) (w 0x25205bc1550d31 0x186a093c51301e6 0x17ec052868b01f2 0xb840aa8688814b)) (q (w 0x5263c080b90d32 0x16d4599801f048d 0x3e407b85d90d16 0x1a34052861b01ea) (w 0x2961d485fb0d06 0x36c0a6c2250f01 0xcec34286930d12 0x1a6407982e10656))))) (q (q (q (q (w 0x3d42ec80f70b6a 0x5ee110827082f3 0x7920a6c14d0711 0x12443498001037a) (w 0x5ec33f814d0906 0xfac53f82210d0a 0x5e4344869905c2 0x176407b85b50d1a)) (q (w 0x17ec07980a501ea 0x2e4023414d8c36 0x17643448513029a 0x2942fd861b01ea) (w 0x11e07982e10d32 0x29634c81270d11 0x522093c16306a9 0x7c0798149818a))) (q (q (w 0x536023868d0d06 0x12418e87810149 0x1a34093814d00f2 0x2e402380f30d06) (w 0x3ec30d40a593e2 0x176405281278b6a 0x3ec27940a590f2 0x53630d88790bb2)) (q (w 0xfac3328337024d 0x3cc341868d07ce 0x49e43c85d9008e 0x12fc344878101b5) (w 0x1a6407982e1024e 0x169a093c495014a 0xfb41d383a5003a 0x1a3407d85b50676)))) (q (q (q (w 0x176402380f30d06 0xd5200ec61b10f2 0x7434981270446 0x1a2a00ec0a5029a) (w 0x21e42ec801d013a 0x3a204ec313003b 0x144c079821d05c2 0x1a4c24286990d12)) (q (w 0x2bdc32f809d037a 0x186c12980fb0b6a 0x11c00e88790bb2 0x144c0888094803b) (w 0x11e3c086990d12 0x1a3c00081fb0cc9 0x123424883ed0d26 0x1a0c34680b90906))) (q (q (w 0x1a1400f811105c2 0x6d454d4095878a 0x2961138354813b 0x1e446680d900bd) (w 0xaac1aa802d065e 0x7c08883ed0cca 0x142c0e6868d0d06 0x36a016c095008e)) (q (w 0x1a64170802d1246 0x1a4c34483c50d0a 0x4441f68665013a 0x254023868d0d06) (w 0x17c33f402d803e 0x13403080d90ef6 0xb4159807700f2 0x1994344861b003a)))))) (q (q (q (q (q (w 0x1a0c00f811107da 0xbba016c1b10d1a 0xef4349803507de 0x1a340d681b506aa) (w 0x1e64481405f8d12 0x1a3c02f80310556 0xc741be804906e2 0x1a3401683870706)) (q (w 0x155c08882e10d06 0x9c1e28685003e 0x11c34c86890a26 0xe1c4e0402d812a) (w 0x29432585d88063 0x9c21b850b039a 0x197c01883ed0cca 0x186c1e28685005a))) (q (q (w 0x1a0c00f8111003a 0x12604a80470d1a 0x12434789230689 0xfb4332827f0d26) (w 0x74341868d0062 0x186c00f811105c2 0x1a6434485130d0a 0xb432f8095008e)) (q (w 0x7344f84031878a 0xfb433284370a16 0x248c00f86830d1a 0x2540238031027a) (w 0xb8434486990a26 0x1f1421340318222 0x197c4ad813d0062 0x444170801d005a)))) (q (q (q (w 0x1a2428983c50c36 0x2541ec80950d32 0x1a6434480270a26 0x2a02016c11105c2) (w 0x4440a440318222 0x1a34341802d0062 0xb7c02e80b6805b 0xf144ac40478d12)) (q (w 0xc9452940498172 0x1a3405c80490cca 0x11a024c3c50d06 0x186a023c0490f02) (w 0x44c170404980a6 0x7430d8a2300a7 0x1a1401685b50092 0x24a400d4049808e))) (q (q (w 0x1a4c240802480bf 0x186570868f00a6 0x1a1403cc48d0279 0x18418c81130306) (w 0x114029868f15c2 0x256029802480c3 0x1a343368019008d 0xf1403080450d06)) (q (w 0x25427780268033 0x27609688ec812b 0x74341868d0782 0x1a4c01685b500a6) (w 0x186c04a86850906 0x2f40b5867e81b3 0x1a2429985810ef6 0x113c06c855702c2))))) (q (q (q (q (w 0x1a4432f802d0b6a 0x120c24484910d26 0x14c30d801d0d0a 0x62030c09500c2) (w 0x2ea00cc0610652 0x43409680eb125a 0x1a0c346802d00be 0x114029861b003a)) (q (w 0x6401f8061078a 0xc5402f4019812a 0x1861e2811311c6 0x25601686830d1a) (w 0x254227877b0d11 0xb433f861b003a 0xb42274095808e 0x19fc30d801d0ef6))) (q (q (w 0x2da04ac689012a 0x14c00d80b90f8a 0x1a4205bc689005a 0x29ac1e940d984b6) (w 0x10cc1e681df095e 0x1e0406c80790d1e 0x4bc34486990a26 0x1e634286830d1a)) (q (w 0x60c03c821f0149 0x6404a80530782 0x2dc3328385074a 0x1a1203cc68d0d06) (w 0x89402387810106 0x1a6428980790d26 0x288a03cc68900a6 0x1e40244083889e)))) (q (q (q (w 0x2de232858e814b 0x1a0c34680750105 0x20e029861b003a 0xdf409688ed0f39) (w 0x7405280830036 0xb42da80530c36 0x113c077408380f2 0x1a0c3468a8b078a)) (q (w 0xd52052c61b003a 0x10ec28580e7039a 0x2943328383066a 0x1a0c0168053025a) (w 0x20c03c80190d1a 0x1f52024c0790092 0x1e604a801906b6 0x43403c809d0d09))) (q (w 0x7401685b50092 0x4f2016c0530c36 0x2b6c30e40498f5a 0x9c2fe86a10d46) (w 0x5383ee 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,11677450286),(3,125356406538375),(6,125356406538379),(8,125356406538387),(10,657604719695413264),(12,1013409982253522998),(13,8302025743846790660240),(14,12214255649),(15,15101321425),(16,16846266539),(18,64878904459326),(19,1491030),(21,65289410557456870878118033),(22,123707273224246),(23,183),(24,68917073752784909808935057),(25,614088989948030818806362538136),(26,1121525515335147634),(27,4243188036150737166358),(28,66498447197151379519078544),(29,131957099716698),(30,9150643509288452087928),(31,1080992565644091446),(32,132506252238926),(33,8855491093359089336382),(34,119309226369078),(35,9150598484287764537398),(36,102262501130302),(39,616566986015761329824378511554),(41,1008908581581832247),(42,72846193360510996046168217),(43,702611022107893777),(44,132506856054944),(45,977381182415790102),(46,639039),(47,37887561971741591078397766289935540368),(48,616563056637804595719729029264),(50,9150517408498885935224),(53,113259563843727),(54,355801964828901393),(55,72846193360502747963793553),(56,8412566580757211185313),(57,1008892088638775327),(58,616563056637867653262143127709),(62,1085491220087111710),(66,8188248174),(67,7919747102),(68,123160269013145),(69,63475320946336268217909395),(70,614090803558139176332473483398),(71,1116996073761800344),(75,75264524642111066874380402),(76,8892357570908223037600),(77,66498779238556251163148428),(83,1116976278525599832),(85,74959156763271189135605788),(86,30238717501466),(87,9224435015574619799756),(91,594282251809214597388112937128),(92,119309226336310),(93,837769589873172507),(95,55011880825167410387869727),(97,6715299453201663328343),(98,616563056637872149712663191697),(99,6863008480241096318998),(100,950361788171845811),(105,72846414716917036459466843),(107,837769589873180694),(110,445709194783107876469412159548),(111,8892344075503846113422),(112,819685370898931738),(113,137996629033022),(114,8117508744270864162960),(115,136905372598441),(116,1116992771334193214),(117,279240771163602966),(118,279240771163602958),(119,279240771163570190),(120,279240221072211982),(128,1062978720179241074),(129,85772108308513),(130,85771571437601),(131,68917073752780512433815705),(132,1058448728514699406),(133,8264573738418553749530),(135,8892344067256636276896),(138,72846082666528056580374688),(139,136904768684213),(142,41210956509473238913669927639585407144),(143,8892344075502973354129),(144,11289920815357093109778),(145,132506722099345),(146,123709890822174),(148,125356406628520),(149,124804368777350),(150,12215058455),(152,2765612308761154117743727331276905291602509938),(153,64878904459323),(156,13087703208),(158,67078129041470),(159,15704440942),(161,614080523629902323574633070670),(163,4888642615820053363488317370712239),(165,8486430082507760713775),(168,3579078210304491118609),(169,517964540790104090),(170,563014831990071358),(171,1013431976244936864),(176,8892389116447854813353),(180,9150643509288452178040),(182,128656685785174),(185,614090803705735662867232374898),(186,1058470170803527819),(187,102266259726474),(191,9150233644879191466009),(193,1085491219751624864),(194,123709823770769),(196,8670811985640677687342),(197,549504031027347503),(198,1085495068646301872),(199,596758131924678847187257876594),(200,136899399000097),(203,6641584555395140821025),(208,1008928922346332303),(210,619007802780847642612710465567),(211,1035927978041524286),(212,549499633517707319),(219,1080966172666748955),(224,1121523865061326963),(226,99517816004722),(228,8523422706478878195880),(229,9039909001651069100186),(231,564568667629312569306548215953),(233,1080992565912526906),(235,8855491060922824974415),(236,1126024164207419506),(237,16846250098),(238,8892357563211104788655),(239,129208120270962),(240,7158178972145177116786),(241,56826413423925238221193362),(245,15705333875),(246,53332488683552),(250,66528373276760),(252,16643973235),(253,1085494517279613073),(255,66528373178456),(258,1040455772226904243),(259,66528373276776),(260,14228807795),(261,563017031416119388),(264,1058468521804464296),(266,15436898419),(268,1017928977057505394),(279,562982392370028573),(280,842269347316768798),(281,549471593488007194),(286,74962071826278524797993074),(288,596754201993319784273983955086),(292,5050916747325275241643025536123037),(293,4612231017210325721117),(296,1058473471284658290),(298,102266393854108),(299,837769598330011711),(300,1085496168560591049),(302,544999332425162777),(303,247715573772009494),(304,67078129041467),(306,1126024166489366642),(308,136904499921071),(310,7919394838),(311,1062978719843836079),(313,4501419935184130924573),(317,1126024165952209010),(318,14794739153262386675778),(321,75264524642111067210317939),(327,1062978720179503218),(330,15772401778),(332,8671014676764458287218),(335,113263121064070),(336,1126034062429552754),(338,614090803705735665615608791154),(339,1126024166220931186),(341,1040428282691068039),(343,436899747497443360),(344,1121530463406276722),(346,1013431425615945758),(348,8855495628300301713522),(349,136905372336303),(351,75564763627949240576204915),(353,75566571647585086510588043),(354,113263389532298),(355,128656552321162),(356,648584874647511056),(357,9224489053819258683506),(358,136354810732659),(359,999920627204333703),(361,8006404891980710797337),(363,1080930438875078768),(364,102265050619931),(365,1116991674909630579),(369,8412728726838417309849),(371,66528238821401),(372,1098993770350174322),(373,4464630029828476837910),(374,1121511768487010418),(377,8670987650768647307402),(378,1058468520529404079),(382,4888625283148235408670441767960733),(383,75566202600093828680663154),(384,8191349778607792300230),(389,1126024163603136626),(390,75264524660127112369651826),(391,64878568759355),(392,954879133305340103),(395,1058472919582457970),(396,1007731),(398,9187505493132019597506),(399,564568668182832002702614200473),(401,102266796204086),(403,8892384607900492439694),(409,12483256350),(412,704545),(415,113257348980766),(417,4612167953620597465117),(420,1085496168627806416),(421,131949046652958),(422,1080988716816547951),(423,14228807826),(424,292187098310467372877158277145),(428,15436013683),(429,16845856882),(431,8597218666330316988586),(432,102262836715550),(433,136351656632435),(434,8412562077157113938034),(435,927853687049093319),(436,531473140380483606),(437,35667407252180525440483343),(438,531472590289027094),(440,549495785227149374),(441,1040445325188653191),(447,1126007121710071922),(448,8671005664617535496397),(452,563014831990071355),(453,136904567423128),(454,16711581820),(455,1126025263249162354),(458,1121525513992953970),(459,516126),(465,123157987418142),(469,68916963067817418620002446),(471,1117005965138223182),(472,1085496718383653069),(473,436896997308817433),(474,4612194978517702271008),(475,517974436394754110),(476,549708249222798813828840357975),(477,9224218816401273864307),(479,1017936123883069554),(480,72846193360510994301034649),(481,355810211233259542),(485,132502896574624),(486,581901642342940204173238853746),(487,684600475513389088),(488,1117015863091003422),(490,563014831788507183),(491,8633778867209890963487),(492,549502383840485438),(493,9224453029973129404618),(494,75564763627946491797192819),(496,69521499453798221353893950),(497,16712081583),(504,137454322860146),(505,131957100691567),(506,8892357580805304344770),(507,8892267489015641325684),(508,8892375581457703624870),(509,63229301284926),(510,1035896091935465519),(511,563003285842821152),(512,544999333096251417),(513,14905523218638552064018),(517,16443138216),(518,71032915325061543570718834),(520,549504033309048879),(521,132506856521903),(522,36574175502955779451183151),(523,414381198463688735),(524,1058472919313989746),(527,4888642615819942615468230025756786),(532,6936696431227786092568),(534,6862891404794270056479),(535,8855473096552765898814),(538,549502383840280631),(542,67078129016911),(543,1917051),(544,409857804741091353),(545,8486321996116502888510),(546,1121524965713756271),(547,1117024664621220008),(548,1008859097048801307),(549,7489941093911238008861),(550,16711352344),(552,5608247097605243535384),(553,1053955574985515066),(555,3357699268669660700697),(557,11677851755),(558,1425454),(562,1080993118353318063),(565,8412728728487886078105),(570,409860003831472150),(574,16108069068),(585,1085494515534741673),(587,9187564043226448298152),(588,1126024713963167914),(589,15503999145),(590,1040455770549117063),(597,5091464235976343859963705400246406),(602,563016481593065532),(605,12080971866),(606,36876591452328370083913778),(607,131956496654414),(609,47832447205407),(610,837755294745616406),(618,914299450343251994),(626,974903),(634,12080848926),(637,309521584070648515997811302488),(641,1121523315976298665),(644,14899699826),(648,1013430876330262673),(651,4464643538427195088921),(654,128653062004760),(656,4243165518152532975647),(664,68917073748276913007493262),(665,1004415978682253423),(667,819708464737247286),(675,6715051742027816812576),(676,37783396492999086157029405),(678,63),(681,128658296397914),(691,8892344075503443116185),(692,14351864145614343323654),(693,3357699267022003896351),(697,3318037),(698,1053955574717079606),(700,3186995),(701,69823804902845402390650902),(702,10201554968),(706,8634112134683976319087),(707,1126002723126485146),(708,265729972281516054),(709,614091105900292574227858055366),(711,8560329705972183711912),(712,6862891436130552897568),(714,1080944184179867760),(718,563016481593212990),(719,98967322066972),(722,1053922586415644778),(724,391843406298734618),(734,516151),(746,98967322034200),(763,563003285842886688),(767,396364600662482975),(779,4243165518152532975642),(780,128658296504431),(796,1058448728716075162),(797,562999986703556637),(798,563016481593024537),(800,562999985160208413),(801,131953476305008),(802,113261778632782),(803,6715177846115918069792),(804,12080971862),(806,1008886590141939808),(810,9150512885652569923662),(812,128658296397910),(814,12080971900),(818,8412728729037172129949),(821,1035951073422860384),(823,1126002723327918234),(825,128658297176175),(826,999912929817378960),(829,85772108693537),(830,1080990366889271354),(835,1026924081147371680),(877,1117024664016519257),(878,131957100494959),(885,1022419930287661190),(933,131956832059503),(934,1026942225639678146),(935,1116976276444995614),(936,131956831797359),(938,1040455770481967273),(940,8264979067335235330075),(943,1035930175721955355),(945,1085491220154228889),(948,71637488888306755050234054),(949,1058448728514674830),(950,75566534713555744942579881),(951,1121528812863561843),(953,619042866094309561929471418545),(954,15704998011),(955,16644882551),(957,409860003831472142),(958,1062978720112394410),(959,136351656632407),(961,136354878374007),(963,75264524655623515695136942),(965,102266796662930),(966,15235186856),(968,1117015865373171770),(973,1085497268139466959),(975,103914385932346),(976,1040428282691272873),(978,1035951069798907937),(979,8892344075504450085024),(982,1523835),(984,8412728724089973891266),(986,12214788126),(988,1117015865104736310),(989,977328953398583327),(990,1053965470590263392),(992,6862837339606965542934),(996,131955220668446),(998,1116994970222583835),(1000,1117015865104982112),(1002,16779059407),(1006,1080990366487085167),(1007,98967321968656),(1008,132503701790865),(1012,1035951070939758625),(1014,126457260597382),(1015,564568667813843078033297686688),(1016,131956831969391),(1018,131957099716638),(1020,126457662529566),(1022,128656685785118),(1023,1035941176476033082),(1024,1121524414145224734),(1026,126457662529622),(1028,137454323122290),(1031,128658296397854),(1032,123155772473377),(1033,8006404891980710993951),(1036,15033147422),(1039,131957100232815),(1042,1053965469784858720),(1043,15033663581),(1046,8707894651362940936298),(1047,1007646),(1050,132506856063145),(1053,1818747),(1054,16175112367),(1056,137451504312474),(1058,8486434621845811880075),(1061,896269657999597593),(1062,136347294523422),(1063,127008761258150),(1064,127005338452137),(1065,1053944579198673062),(1066,126457662529583),(1067,806209208646557718),(1068,544983389170819097),(1071,1126029114626760843),(1073,8633913992795529527434),(1074,463901001410535438),(1075,531454995955179545),(1076,995407124186488863),(1077,96218677321870),(1083,102264246067216),(1084,12215066678),(1088,8486502187386772472008),(1090,122059751022787),(1091,74962293200719307437859016),(1093,1116992773347287094),(1098,1085491219147604166),(1100,12148146336),(1105,72540161380871713776197661),(1109,102266662355002),(1110,1085496168627699915),(1111,136905573990569),(1114,3210012709596625584153),(1119,4501523518525920698394),(1120,4612231017210728341529),(1122,128654941421674),(1123,4501442453732627988506),(1124,130305752514731),(1126,128655344132265),(1127,1121528813870252208),(1128,265729972281491478),(1129,8412589094907057340558),(1131,8523413684433464967302),(1132,684600475647664158),(1134,75566534713553545852207242),(1135,128657893843040),(1136,113262180548635),(1140,596756016009306079611418329248),(1141,3579078211952684802070),(1145,1121530463808970968),(1148,131957099716687),(1149,15369617519),(1154,127008760782983),(1155,1085491220020134095),(1160,1058470170803527855),(1161,8264573740617845440534),(1162,62679277158430),(1165,69823805015482679726301350),(1166,8634076139976448901318),(1169,15436529783),(1171,594273482669042598636180127761),(1174,15772401851),(1176,128108541304966),(1179,1126029114627170474),(1180,136904701657257),(1181,102816082534545),(1185,1026919682832400526),(1187,517963990832963606),(1189,132503768924305),(1191,8892389114797782163631),(1192,391843406298734606),(1195,1053965465556934752),(1197,927841582420713487),(1203,8486502192334641946826),(1204,72846488427326089379152024),(1208,125356406562984),(1209,12080971806),(1210,1035930181091385402),(1212,549472143847800858),(1213,1026919682899566760),(1214,128658296397871),(1215,125356406538407),(1217,1253430),(1218,123155504037921),(1224,132506856521904),(1225,1040455772562309254),(1231,1013431975439237276),(1232,4058499894839288782865),(1233,72846340947976033335263408),(1234,8670987641421523443850),(1237,3357573164031870754841),(1238,1117019165250486383),(1239,1085496168560730313),(1240,123157450194977),(1241,2287535890473804767246),(1243,8892344075503845859467),(1245,14832705692),(1247,83566574952471),(1252,16108036313),(1253,86),(1255,136354475475033),(1257,123156644888609),(1258,1053965468308422745),(1259,103915124400158),(1260,4464503913093844484121),(1262,2039838),(1263,129208119345182),(1264,16107135088),(1265,128104850071694),(1266,128656685785178),(1267,123157383282784),(1269,9187564030578843320350),(1274,7600896253739697168406),(1276,1053955572703813656),(1280,16175112368),(1281,1035941172315086919),(1284,9150666051479267508390),(1287,517962341497946134),(1291,66528306159702),(1295,126457662529626),(1298,1008885483583037465),(1302,6198795138680744058911),(1303,126455918166118),(1304,8486515703133456908449),(1305,1859737),(1306,4464630029828476887065),(1308,132503768899729),(1309,68917073752772812697968785),(1310,35667112099758000954531865),(1312,15033393248),(1315,16711983320),(1316,128656685785135),(1317,132506856513705),(1318,103365838373009),(1335,596758131924678838390158278832),(1338,1035951071812313184),(1340,8264979067331275907094),(1343,1013428677307007121),(1345,545000433883291736),(1349,616566985757479887895810031776),(1350,563014832191529022),(1353,131955220668463),(1356,1080949679992332315),(1359,8412719703144877326492),(1360,113257147129886),(1361,67703388065126992882958367),(1362,1121528814003601498),(1364,1007675),(1369,15571148995),(1370,1040445325121503367),(1371,4612231007314721300512),(1374,62266394716852283456610330),(1376,837753100084912186),(1378,1008909682369298465),(1379,977344347165614102),(1387,128649974784093),(1389,3579078225698190778397),(1392,126456051982451),(1393,6862891410292029530143),(1394,35666521691353802938302495),(1395,15704481907),(1397,1116994972370542650),(1399,128655343706142),(1402,103365905424529),(1405,83572548124705),(1407,4612235521361185693788),(1412,102266662355067),(1413,58639802126322834567553158),(1416,15436046438),(1419,1053925883809448025),(1420,7158178969948368552070),(1422,1117021364273741935),(1432,4353827965996921774105),(1438,1040455772025577647),(1439,121509860958346),(1441,517961789863288863),(1442,8855274888140710928435),(1444,1044962122311254216),(1449,128655075237994),(1450,1126002722589614234)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577932 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1e609e81ff1639 0x32041c42b040d 0x5204ac21b0442 0x10d200ac64d01fe) (w 0x40c314409d8b7a 0x3663238698814b 0x97206dc4830d59 0x1674383410389a2)) (q (w 0x44605189470e12 0x124437183af04b9 0x120c34941118222 0x4be1ab8208824f) (w 0x126c3d0817103d5 0x584108414982be 0x5860a7876a829b 0x120c4f2814d0e05))) (q (q (w 0x23cc0f98496829b 0x10dc0e04163835e 0x1e6c36c416b850e 0x5ee41e872282f3) (w 0x20bec5bd0d19 0x121c247871f04de 0x1c8a0d6c409080a 0x101c240848d02f2)) (q (w 0x101c3cd41798812 0x144c39541bb8812 0x108c38e41c38dfa 0x5e6203840502f2) (w 0x1b6421085270ee5 0x129c500871d0e3e 0x10140d6845b0922 0x6b60008409080e)))) (q (q (q (w 0x4dc1f880c91011 0x80c054862a8193 0x73621186490276 0xbc34684f70dd9) (w 0xbc12b80e303ab 0x116a071c135026e 0x1c7c071847f02f6 0x123c51740e383b6)) (q (w 0x101409b80010b1e 0x5ee0178407026a 0x1c8c24081cd0e39 0x101c202817b107a) (w 0x4d409b825703aa 0xbc34680e3038e 0xbc12b813d0d4e 0x7542868137026a))) (q (q (w 0x20f40d6815481c7 0x38c37e854d03aa 0x55609b81350cba 0x179c2fb80fd0c55) (w 0xb6c523822506de 0xe740aa872315fe 0xd6c29386fd0e3e 0x4d432e850d01c6)) (q (w 0x11fc41640e3826e 0x556204840502f6 0x5540d6c1c30279 0x5560ea854d0e46) (w 0x7361e482250715 0x75437e84bd0c91 0x71c09a81371612 0x73416686a70d1a))))) (q (q (q (q (w 0x38c01781550192 0x28040de833c8193 0x101c1468289094e 0xb7c06483c90812) (w 0x5044d0897281c7 0x42c7817b145e 0x28042e181a30366 0x38c02e86d90246)) (q (w 0x4d420281370192 0x176017868d080e 0x70c017817d0279 0x6ec391847f0193) (w 0x38e0ea805d0e1a 0x1922064c1d50191 0x3240bc813b15ca 0x24b43538295038e))) (q (q (w 0x5f434680e30e3e 0x17438683c5005e 0x4dc09a897303aa 0x326127826a80bb) (w 0x1740ea88fb0359 0x19ea02ec02f02fa 0x1c3a071c05d020e 0x10fc09e413592ae)) (q (w 0x50602e846a826f 0x55638184810dfd 0x5e630e80fd0bb5 0x18c20bdc5850279) (w 0x17404a417d8822 0x6b618c8442812b 0xaba0ddc05d12f5 0xa420e1c70115ae)))) (q (q (q (w 0x1743f741cd80ba 0x79602e87b083ab 0xb8a0f9c05d0639 0x17411e420780ba) (w 0x4602e80108413 0x1a006c05d0019 0x174141400780ba 0x8b602e88e8841f)) (q (w 0xa9211ac05d0e99 0x174094423d80ba 0x91e02e83f48253 0x1d212bc05d1345) (w 0x17451d407580ba 0x99e02e8a9e84b7 0xd92135c05d12e1 0x174332426f80ba))) (q (q (w 0x9fe02e88d284e3 0xe3a141c05d1285 0x174134428980ba 0xa3602e83c084d3) (w 0xeaa148c05d0799 0x1744a742a580ba 0xb0602e897e8567 0x312027c05d009d)) (q (w 0x1740ee40c580ba 0x73e02e81ce83bb 0x1032166c05d0a61 0x17424b42d180ba) (w 0x1c602e807085ab 0xc7a037c05d00dd 0x17434342db80ba 0xb8602e8a8a85bb)))))) (q (q (q (q (q (w 0x47202ac05d00a9 0x1740c7411d80ba 0x72602e81c8831f 0x262171c05d05f9) (w 0x17404b409980ba 0x92602e8248812f 0xc2083c05d020d 0x17402f403180ba)) (q (w 0x18602e806080bf 0x8b202ec05d02c5 0xa04145828504e2 0x226446681ba82c7) (w 0xa0606986fa845b 0xbbe10e822313cd 0x11fc34585bd026d 0xbc3e887110e26))) (q (q (w 0x97a09bc05905de 0x86c2f2809f0892 0xa0438c42fd93ce 0x18a417e868a8503) (w 0x20d409b802f01e6 0x4de14086a30366 0xbc34585bd1519 0x4dc38c87110e26)) (q (w 0x4de017868b09ca 0x422d848f1229 0x86c27a4281872e 0x187c054826c85fb) (w 0x6ea136c6b709ca 0xc4e0d982210436 0x9b6136802f0d01 0x156218ac1af033d)))) (q (q (q (w 0x63c46e431d803e 0xa1c145823d058a 0x1564185840b0542 0x5740ef81db0faa) (w 0x1420c814f04a2 0x102c185423d8006 0x77c0ed823d0562 0x1064002825102ba)) (q (w 0xc2c1ca8130800b 0x76c1bf81df05fe 0x9ec53781728263 0x8440c981c5006a) (w 0xdfc098800b05e6 0xa5400f83c50522 0x5740ef81db11ae 0xbc002841904a2))) (q (q (w 0x24dc10281cc800b 0x2da01ac1df03b6 0xbfc1048939012e 0x2c185834f006a) (w 0x73414d82a9058a 0x77c49b82d1062e 0xd6002827503b6 0x40423e890706cd)) (q (w 0x9d449b82d1062e 0xd41328287000a 0x73201ac1df03b6 0x25e13a829b057a) (w 0x76c15085050531 0xc4410440b783be 0x2bc14280b7816e 0x140ef81db012e))))) (q (q (q (q (w 0xbc41f24097851e 0xa9c13280af078a 0x76c14780970516 0x237204bc00503be) (w 0x8c250818f033e 0xa7c14c8003120a 0x241c143800507ca 0x25c230828b0572)) (q (w 0x76c1538265006a 0xe0ed831d03be 0x8e00180b70009 0xc2c0ec800b02ed) (w 0x5640c9840b0b1e 0xaa415c82570542 0x77c0ed8285109e 0x25c230800504ea))) (q (q (w 0xa52001c003006a 0xe0018023078a 0x7aa002c0cd04bd 0xc52011c35b0a4e) (w 0x19bc1414035828a 0x69a04bc1710212 0xd4438c40af8a9a 0x4f205bc5130afa)) (q (w 0x9a080c54d0cfa 0xb2a098c2930bfe 0x215c165415983be 0x151405b863682bb) (w 0x1c2405883c90a86 0xe340ae40b78df2 0xc642a1850d077e 0x57637c80a30f5a)))) (q (q (q (w 0xd043a482ed0719 0xc642a1836d0a2e 0xf1450180a30f5a 0x77c37c80b70e32) (w 0x1db205bc319087e 0x2444144810905f6 0x2dc0ae4109877e 0x5762a68370816f)) (q (w 0xafa0b9c6730109 0x63e2ab89a510be 0xb7c24886730002 0x6b2000c54d042a) (w 0x2f404b41938a9a 0x25e4a885a9009a 0xf620d3c48f0109 0x153421741ad8a9a))) (q (q (w 0x10e2a68042838b 0x153447c84910311 0x73616b87408313 0x190a0ecc3f30109) (w 0x1d42102c2210436 0x9c2104c81f0006 0x6a4379423d870a 0x153451e42518d26)) (q (w 0x97e4f0808484af 0x97e12f84f70de5 0x9963a580030db9 0xc419582a50309) (w 0x17b44d580fb0b92 0x1ab413280130e06 0x9ee318825f0a12 0xb6c02f82350599))))))) (q (q (q (q (q (q (w 0x7dc009827b039e 0x8d612f820904ca 0x26ca11ec23d05b5 0x17c11e85ed137e) (w 0x8d402680630b92 0x7dc12f82650412 0x8d62a686310026 0x1a4a12fc8b50de5)) (q (w 0x79211ac235005e 0x7961f583e7074a 0x97c318423d847a 0x18c40db85ed0a9a) (w 0x142411a810d01e6 0x6a62a681a8846b 0x27841e2826504a1 0x8d6017854d046a))) (q (q (w 0xfea11ec10d0479 0xac13842518a9a 0x1eec318402b87da 0x8d41a3802f0d26) (w 0x624356425f8e06 0x20403f8521027a 0x97c1f6802b0732 0x1c0c25f801f0de6)) (q (w 0x1a4c27883190c62 0x4340498235005e 0x4c12d854d0026 0x1fe12f86f28057) (w 0xbc36f84bf00bd 0x434015807f0026 0x161c16e8b5480bf 0x17c0eb8527049e)))) (q (q (q (w 0x17e0868235019e 0x1c0c11a83990c2d 0x18c402f81b70d5a 0xac086802f0036) (w 0x249a015c6f300fe 0x1d0c081874100ea 0xbc34989bf0026 0xac2f685c901f6)) (q (w 0x153411a86f30c62 0x17c169801a80bf 0x17b411a87030de6 0x17e01786310056) (w 0x85203ac527012d 0x40c1ed874102d6 0xfb43a18271167e 0x1b7c2ab801f03ae))) (q (q (w 0x4c12f8a7f0062 0xbc34982350016 0x1bcc02f802b0bda 0x228c3a1400b8226) (w 0x2c318860f0e06 0x9940e782088057 0x16a407b85c9027a 0x46434984f713c2)) (q (w 0x183c00986f3005e 0xac318800b1532 0x115c379402b8a9a 0x17b4318860f0e06) (w 0x2e015854d0016 0x8142f680fd0b51 0x2c38986310de6 0x3aa015c02f0d26))))) (q (q (q (q (w 0x153407740318a9a 0x1fe2a680ec80bf 0x802040c54d01e1 0x15340fe40938a9a) (w 0x3ae2a68202812f 0x9f2076c54d1169 0x9b42b440ef84da 0x4f62a6857a81e3)) (q (w 0x23aa0c4c54d13b1 0x15341a841cf8a9a 0x7f62a683b683af 0xf82100c54d07a9) (w 0x153420842038a9a 0x2ae2a680aa840b 0x62a012c54d0049 0x15340be418b8a9a))) (q (q (w 0x52e2a6814a82fb 0x3a20bdc54d02f5 0x153408840e98a9a 0x1e62a680788223) (w 0x2da024c54d0091 0x1b7404240b78a9a 0x8d61e289b68413 0x1262052c0730149)) (q (w 0x13a428b425b8046 0x3ae27b80ea84bf 0x422124c24905c1 0x139c12b41098aae) (w 0x9b6240841484af 0x1b5213dc4e90109 0x13940bd414d829a 0x9f64be808482f7)))) (q (q (q (w 0x1fd2142c47f0109 0xfa143c0850062 0x214145c7f50152 0xa1e01384ef050e) (w 0x212147c47f0c19 0x2b84042429195ce 0xa6e3ba80848533 0x18ba14fc77f0109)) (q (w 0x2bbc13042018402 0x251c00142618c3a 0x11dc161841e8543 0x123404242a58642) (w 0xac63fc8084854f 0x21215cc7ff0109 0x6dc07042c39492 0x12dc46340e18d26))) (q (q (w 0x100c09080cb0736 0x15cc2bc80f101de 0xd4c048856f0ae2 0x2cc151801700f6) (w 0x24c0f380fd016a 0x27c433840103fe 0x22640dd401786f6 0x12bc0b2822880f7)) (q (w 0x12d2048c1b31132 0x91431b86351032 0xcfc3e48a3907c6 0x6c41e4819f00c6) (w 0x28e40a289d68167 0x1ea05ac7c90ff2 0x242065c1b1028a 0x18c4196889913d6)))))) (q (q (q (q (q (w 0x2d406587a50902 0x29401781b10166 0x2c41e480f3130a 0xfdc31a40a581fa) (w 0xcb40de88cf109a 0x261431186310f4a 0x1244058854b0502 0x29422e848f090a)) (q (w 0x65a052c3c901fa 0xf244c2821b0442 0x2ce12987de8163 0x1b2205ac48f08b9) (w 0x32e23f84890082 0x3be1d784830399 0x1c0a078cb450d25 0x219a090c6d50906))) (q (q (w 0x4ec04b4165838e 0x71c11981670336 0x6c451682fc812f 0x736571861c832f) (w 0x65c079822100f5 0x21203dc0890442 0xccc0424197814a 0x7fe278802483cf)) (q (w 0x29d40424233803a 0xb1612580aa8547 0xb2e31080fb0b71 0x59c4bc80cd0b7d) (w 0x21dc2db82450336 0x2cc0d5815b049e 0x56e0bf86348167 0x2ae30a80ab0c1d)))) (q (q (q (w 0x1a841ce879f15e9 0x25cc07c89e682cf 0xe24313417f8b3e 0x4c00a86208337) (w 0x279a00ac009001e 0xdbc0fa42d18162 0xb4e0dc82d083eb 0x2120acc1db02b1)) (q (w 0x69c22e42d789ca 0x1c4c2408084834f 0xb76031845c85b7 0xbb6026886508b9) (w 0x23120dac1b508b9 0x17aa178c2210436 0x2d4c21f82f1032e 0x34c22e4197805e))) (q (q (w 0x70e0cb81c285e3 0x70c1ba82250e75 0x27540e142f38de2 0x97a0e1c2f30792) (w 0x57c32242f38526 0x12fc00f84af078a 0xfb41cc820a82bf 0x1b9402083b1040e)) (q (w 0x12fc00f84a708e2 0x4361e28601021a 0x7ac33989af1691 0x28d42ef420b878a) (w 0x188c372863b021a 0x1b8c36986d5068e 0x82c2a283c5075e 0x7cc08b410d897e))))) (q (q (q (q (w 0x57c10583b1021a 0x702086c4bf0082 0x273a08bc50b09ba 0x21042ea415f8426) (w 0x273c1b78557115e 0x7040e585d48383 0x174423a8ac1017a 0x4b42f280310182)) (q (w 0x88c2e985e302be 0x17944e78191139e 0x3041bb89ca8183 0x57e12883388183) (w 0x30606082ef139d 0x155c0c8c21d0511 0x7e401241c18446 0x7ce23a87068397))) (q (q (w 0x7cc1bc856b0bc5 0x1d3c017888b025a 0x1baa0f9caeb1396 0x63c0b4803d02c2) (w 0x1104248861308ba 0x1c1c58e86e3135a 0x2c5a01ec02706f2 0x1244244845d00ea)) (q (w 0x1d3c01e85f10bbe 0x7cc017888b004e 0xf606083c50396 0x58618c81ad1395) (w 0x6dc22980e70421 0x5a624180ed019a 0xf1410b820d0a65 0x63e0b0803d0182)))) (q (q (q (w 0x3340db84310ffd 0x4820d6c48301da 0x6b624681ad154a 0xf140d688e11579) (w 0x11740a686fe835b 0x45c248848d02d2 0xf1400f81ad021a 0x45c07382d4821b)) (q (w 0x53640087c90ff2 0x1174549843110a9 0x45e08b844505ea 0xf1422284390421) (w 0x2d240a4878c82d3 0x422e816b02d2 0x53408681170922 0x5844e5818f003e))) (q (q (w 0xdbc06083c5007a 0x12fc07385328003 0x63c08681170002 0xf40b0814d1396) (w 0xdbc060801f078a 0x17a402e88ce8003 0x124424685ed08ba 0x58400085df0906)) (q (w 0xf1400f836f007a 0xf60af80018182 0x1d0422e81fb04e1 0x3d424184910c26) (w 0x26b4366815b0dc6 0x12fa02ec3790e9e 0x14ca073c4950906 0xf1402e8223043a)))))))) (q (q (q (q (q (q (q (w 0x407983ed0672 0x30401e836f003e 0x4361cc852080bb 0x26457541178ba6) (w 0x11742f4820f022e 0x178c2ef8491091a 0x39c02e85ed0bba 0x3cc19c83ed007a)) (q (w 0xf1400f836f0002 0xbc14f40018182 0x1c1c3a48513007b 0x21202ec9cb06f2) (w 0x1a6204cc02f0f6a 0x117205bc513016e 0x17208bc3c300ea 0x17c202ec0010382))) (q (q (w 0x15f40a4c5e104f6 0x17600081c100ba 0x53658e80031359 0x56e0b680031009) (w 0xde40a682230321 0x56e1e2815b0aae 0x12242f480030bd5 0xf140ad85df091a)) (q (w 0x602e80010182 0x1bdc3748a171505 0x4053405d83f2 0x56e00089468183) (w 0x56c0b0c63d0e11 0x5a6060800100ba 0x5a4050884d1505 0x304000805d03f2)))) (q (q (q (w 0x18a41a38b308183 0x1740fc80c10df6 0x1ca400b405d8002 0xd0417440c18cb6) (w 0x5a642c82e7099e 0x3a20b5c8df0109 0x5b63d680e9805e 0x63e38381d70c69)) (q (w 0x77c0c8c84b0279 0x77c09e41ad8146 0x28c00286348383 0x9c38386970d62) (w 0x187406a8016800b 0x19fc31f86a500a6 0x356207818880a7 0x11d44ef862d04be))) (q (q (w 0x7ce01380d700a6 0xa4c0e080d50dfd 0x4b406b81f30766 0x1dfc02e8005004e) (w 0x160b6802f004e 0x1c1c35884750c69 0x14c23a881881ab 0x7e620d885283e7)) (q (w 0xa4c0d9813d0826 0x1c042a983b308b6 0x35c0f681f30076 0x1dfc000812d01aa) (w 0x140b6802f004e 0x1a240eb861a800b 0x1c6c327801681ab 0x1174140848f039e))))) (q (q (q (q (w 0x77c084845c802f 0x30431b40d78922 0x782060c39d073e 0xa7417b815902ea) (w 0x4f60ef81c1077e 0x11720acc075004d 0x4f4101815904ae 0x3541e881d70d76)) (q (w 0x1741e3812d031e 0x1401780270efe 0x5662fb874881ab 0x9c3bf80d5027d) (w 0x42a340d5805e 0x5c424c416d805e 0x8ac2ab80170212 0xa4c0e080270146))) (q (q (w 0x5640b680a30766 0x9c3bf805d0002 0x5e06a8005005e 0xfc34c80d308b5) (w 0x34c3a041098d22 0x1cec23f845b0e92 0x34c06081ec81a7 0x1dfc00080170212)) (q (w 0x14115802f004e 0xacc381401781aa 0x1bfc247848108ba 0x1aec013805d035a) (w 0x30601786890e0e 0x1c413783731615 0x292c41380590366 0x1c042a981ed08b6)))) (q (q (q (w 0x1aec06089e50076 0x400280d5002e 0xe44085400580ba 0x5e05186fb06d2) (w 0x1a8a060c2f30381 0x1a2c05186fb1226 0x35c36b40d3804e 0xacc38940d58cd6)) (q (w 0x1c3c247848108ba 0x21435f80d5027a 0x9c3bf87170d16 0x35e09b882481ab) (w 0x5c04280d301aa 0x4002868b0146 0xbc013877f00ba 0x9c3bf8086800b))) (q (q (w 0x1407e80a5005e 0x1c4c1968090802f 0x34e247848108ba 0x261406980c10e1d) (w 0x290404280f3078e 0x7400b87170146 0xbc013877f000a 0x35c0b5400580ba)) (q (w 0x9c3bf8017000a 0x251c0b04005805e 0x44e58017814e 0x28431e863680bb) (w 0x44e580a700ba 0x1ccc289815c80bb 0x29e38387490dc6 0x1a1434780b702b9)))))) (q (q (q (q (q (w 0x21a060c3c50d12 0x2382069c04902d2 0x5a4076805f06d6 0x406080d3067e) (w 0x21a060c003078a 0x29c06080a1067e 0xf1402e80030eee 0x5a043c0051396)) (q (w 0x44e580870146 0x20bc08b86d4802f 0xf140428049016e 0x28605184f703ee) (w 0x1d447082e504bd 0x215422e80ed00be 0x28c1e280a1067e 0x5c00180a70006))) (q (q (w 0x141e289cb010e 0x11740488740802f 0x1a5c0e5811101ce 0xf1400f8001005e) (w 0x1d619c80f3000a 0x117404880ef04b9 0xbc00e81cb0222 0xf1400f800100ea)) (q (w 0x1d619c80f3000a 0x24ec4f0826d08b9 0x3d414b86050fc2 0x1eb45888afb0daa) (w 0xce41e280b7105e 0x24422e4087803a 0x21c042826510aa 0xc3bb80a7005e)))) (q (q (q (w 0x5c079833900ea 0x5e00283c5003e 0x10fc1e2814d0079 0x17400280171396) (w 0xf63fe8084803f 0x1e203ac5750109 0x292422e84130856 0x10fc1e2808504ca)) (q (w 0x272c00f84e900ba 0x160028001002e 0x142f1800108a1 0x57415085e8802f) (w 0x1784000812d078e 0x15f42f182df005e 0x4061401f800a 0x1401785e30bc2))) (q (q (w 0x93c0d285da80bb 0x26140428429048a 0x174402e85f701e6 0x178c2be85d315b6) (w 0x7c2ef83c50bca 0x155c01785d90be6 0x17842f884e90002 0x10f42ef4001800a)) (q (w 0x13a400b85e5078a 0x14742f585e10be2 0x52200bc001000a 0x7e00280010a3a) (w 0x2441e2832d1309 0x122422d85ed0bbe 0x42f5801f08fe 0x5c079802f000a))))) (q (q (q (q (w 0x1601b86a08003 0x57436b40178d46 0xde10e8000803f 0x17611185570512) (w 0xbc096815b004d 0x1e401b84ba80f3 0x1c4201bc0010446 0xdc02e40798386)) (q (w 0xf8c22e40018002 0x1763ac86fa806f 0x1b6c1ba847f0e75 0xa2c4a3803a810f) (w 0x15ac01d4087810e 0x28e013803f0143 0x212053c537118d 0x121c39d40b7826a))) (q (q (w 0x121c34840c18e66 0x34e18980008187 0x35601788790001 0x39e10d82211155) (w 0x9c00080d50ad6 0x28cc23240d5805e 0x88425d40ed8002 0x407680d50436)) (q (w 0xb044c940d581a6 0x86c5198221000e 0x68444c8282800f 0x3b600082210362) (w 0x411089b105a1 0x35606a80f301da 0x408c82210795 0x3be10d800081db)))) (q (q (q (w 0x407ac2210392 0x28c0e940d581aa 0xbc0138251005e 0x99a051c0d301aa) (w 0x9ac1dd40d381de 0x155c069821b049e 0x246a069c02f0002 0x28c06981450356)) (q (w 0x1ec06a81eb078e 0x1ee06a8001026e 0x1ec1e280ed0411 0x9c27780d515ce) (w 0x3d4044407b805e 0x22203dc00100f6 0x1a3a051c0010626 0x22aa069c6930902))) (q (q (w 0x8843ee84bb061e 0xbc01384ef0436 0x356051800100f6 0x22410a846503b1) (w 0x1ec06a80a30002 0xbc01384ef0632 0x13bc07681c48113 0xf1403d802f004e)) (q (w 0x1172051c0890632 0x9c27780a30296 0xc641e2807b005e 0x1ee00082fd0112) (w 0x1c3a044c28f0c1d 0x11fc39e40a385b6 0x88414440d58e86 0x403d855701de))))))) (q (q (q (q (q (q (w 0x1ee28a82a68003 0xce2076c19d08b9 0x414a40ef8352 0x42612e89ca81eb) (w 0x2b2085c0a91395 0xc0448e4111819a 0xcb433a41178002 0x54a09ec001110a)) (q (w 0x13404041458732 0x52e00085588293 0x1172093c1270d09 0x11fc3a0414d967a) (w 0x30c34741538e76 0x5661f982908187 0x102041c0830319 0x2adc4e5415b891a))) (q (q (w 0x5a6000883a82c3 0xc9c000888701bd 0x220206fc0010652 0x89c16a416b856e) (w 0x2ec036416d843e 0x1aca036c5b50d0a 0x2120bac6a107fe 0x4dc22e418f92ea)) (q (w 0x31e01780c6833b 0x3120d0c1c30f79 0x18600080610226 0x316074802f0645) (w 0xbc074c2250259 0x1eb416b80c7018a 0x31e06d869c818b 0xf2401787b901b1)))) (q (q (q (w 0x36e4e58b4301b3 0x1ab40d2c4fb0d65 0x36c35886a10f22 0x178a0d6c3c9018a) (w 0x2a43e680cd0322 0x36414a80a08323 0x40d680c51396 0x70414a81d28383)) (q (w 0x6b600080c5035a 0x1a2405d8347014d 0x12053c9cb005e 0x29c05480db0f22) (w 0xf2406285451396 0x178c4608708800b 0xa540e140a78e0e 0x400280c508b6))) (q (q (w 0x16a40fc819081b7 0xa540d983130826 0x40d6800501b6 0x176a06cc9cb01b2) (w 0x1aac22d831300a6 0x36435886a101ea 0xf24062854b005e 0x27d2002c005035a)) (q (w 0x14e24886850216 0x17b44e5810d0281 0x1c0c35686c902ca 0x152c01787130d26) (w 0x31422e8485000a 0x241c0a289ca81b3 0x2e434586890176 0xb3428840b9805e))))) (q (q (q (q (w 0x13402881130b7e 0x1624194805f0c0a 0x1174054856b0df6 0x31400280d90172) (w 0x1bc2c840519396 0x1acc08185db051a 0x1ac435189cb0002 0x36409e80b900a2)) (q (w 0x14622e8005018a 0x1be34580030d21 0xca414681130065 0x44435540b98002) (w 0x116c028806f0e02 0x3660178005018a 0x364001810b14f1 0xbc22d805100de))) (q (q (w 0x1a62028c005018a 0x11c037c5fb0496 0x19fc34b868b0d12 0x2d0c4e54047805e) (w 0x36e002804701b3 0x506000823d0989 0x5042ed81030d65 0x1ac435189cb0152)) (q (w 0x1402380db0d36 0x1a2c001803e808f 0x36c55189ca81b7 0xbc0628005008e) (w 0x40c00180a08207 0xbc00280db1396 0x1a8a06dc0c5008e 0x31406d81d30006)))) (q (q (q (w 0x225206dc047000a 0x214c256841d0ed2 0xa5409b8329031a 0x14402380db0366) (w 0x482023c001000a 0x14601781270222 0x31406380c5008e 0xc4c2f240db808e)) (q (w 0x1a2c248816508ba 0x3142a5802f0dae 0x40e06d8047000a 0x1a5c344801900dd) (w 0x9fa00cc103005e 0x44c0268899006a 0x6cc46882d900be 0x15ac4fa86bb08ba))) (q (q (w 0x40c06d80470152 0x176a00cc9cb0032 0x19fc12e80358626 0x1acc4e584d1005e) (w 0x1ac434e849108ba 0x11c06280db0032 0x414a80d68033 0x35e089822c80df)) (q (w 0x279422981110ae9 0x11c00c806f0006 0x16062802f000a 0x6622e848501c1) (w 0x1a641ce88bf1395 0x151434586890176 0xf3a023c02f018a 0x16fc25d831b0436)))))) (q (q (q (q (q (w 0x29e405484750e06 0x272c05482690362 0x31400c8223008e 0x22aa00cc005005e) (w 0x2a400b8ac10436 0x1a8c017867f1396 0x5e00282230032 0xbc34480e908e9)) (q (w 0x1842c486048033 0x2a42b5802f0d76 0x1400b89cb0032 0x19fc030842c8033) (w 0x5c4e580190d36 0x14400bc005005e 0x31400b80c7018a 0x89409687c0802f))) (q (q (w 0xf8c22e8123005e 0x6600280170862 0x6401b802f00a5 0x5e00280c5002e) (w 0xbc01f80a103a5 0x40628017052a 0x292c46240199396 0x874017845b061a)) (q (w 0x6400b80c507c6 0x3bc00e4005800a 0x660178005002f 0x12023c4f70265) (w 0x62028c02f0466 0x61c07540538f5a 0x3c40db80a90102 0x7419c8053090a)))) (q (q (q (w 0x1be22e802f000a 0xce401780470039 0xb440d881ba808f 0xce2040c21b0442) (w 0xbc00e81c70986 0x1ab40d286a28143 0x28435886a10f22 0x6ea062c00500a2)) (q (w 0x88c10e8ac504c6 0x1bc00280c5044a 0x61419582cc818b 0x3dc05540db80c6) (w 0x1aec57d85bf047a 0x88409c40e18002 0x3a6000823d0436 0x3be00e88130671))) (q (q (w 0x3a40f282cb0bb9 0x6a078c00101e6 0xce407980ef021a 0x8f42fe401b805e) (w 0x16dc07d80f70bb6 0x382081c0010d36 0x1bc06d81030036 0x38600280c501e6)) (q (w 0x1aec2df806100ad 0x89433d4057805e 0x15c07780f10223 0x1bc06280db01c2) (w 0x15e002802f01e6 0x7419c84f7012d 0x4341f3406f805e 0xce4079812101de))))) (q (q (q (q (w 0x15c0628047005e 0x176a023c001000a 0x942062c0fb01ce 0xce402b8047018e) (w 0x65c4124047800a 0x284002405788b6 0x31e11287908143 0xcb40b383b90d41)) (q (w 0x31c02884910d3a 0x2042db845d037a 0x1a8c0e6817901fe 0x11c00283390142) (w 0x8f430240c78002 0x251c3848afb045e 0x60c087836f037a 0x71c19c80a901e6))) (q (q (w 0x386000802f003a 0x43a04bc1b3012d 0x1a6c0798103037a 0x45419d85b6821b) (w 0x124422e81b3018a 0x1a6c028810d0d3a 0x3cc02380c70142 0x1c42023c001000a)) (q (w 0x147c0d04051832e 0xc2a00cc0190143 0x76c0db802b0f16 0x11741a6881f090a) (w 0x1652062c047005e 0x6c415585ed012a 0x3f4058847f0056 0xec09b8051019a)))) (q (q (q (w 0x1402980c5052a 0x62015c001008e 0x660008047052a 0x11c002829500ad) (w 0x8b200cc0010032 0xac00c81b3052a 0x4023800501e6 0x1a8c07381788033)) (q (w 0x29fa00cc019000a 0x13dc021402b86de 0x1dd40028339003a 0x1dd400b4043805e) (w 0x172200bc005005e 0x2241eb80f708fe 0x2cc07d85d480a3 0xf7c072405384a6))) (q (q (w 0x2acc0308033011e 0x3c40d580531392 0x5c02880d701d2 0x14079802f01b6) (w 0xce00080190086 0xc01986dd002d 0x75200bc019008e 0x55c12c836f0262)) (q (w 0x7407983290306 0x11741618001005e 0x1419c801d09ee 0x640178775002e) (w 0x640d9822c8033 0xa5400b800501e6 0x764002c001008e 0x1449140178142))))))))) (q (q (q (q (q (q (q (q (w 0x113200bc02f002e 0x2b840994019844a 0x5c14a8005005e 0x3340aa80338002) (w 0x2b40694043800a 0x140198043005e 0x10e01780ae8067 0x6c40374047800a)) (q (w 0x1d440aa80cd052a 0x1400b80470162 0x248c05180010066 0x5e554802f000a) (w 0x14066855305ad 0xbc05d4033815a 0x21415d878280a3 0x1401780330186))) (q (q (w 0x902019c0170366 0x14e000832d00c6 0x144037c45b05ad 0x11740a885b48113) (w 0xcb426a8302811f 0x1dec000804d12b6 0x2243448699011e 0x1e4019845d00de)) (q (w 0x29a019c017005e 0x5c066831307c6 0x1be0008033052a 0x1bc2728097002d) (w 0x1be0008033052a 0x260c096405180a2 0x1440378031005e 0x1be247875e80a3)))) (q (q (q (w 0x14272808508ba 0x226085803100a2 0x1174347848f0531 0x140288089052a) (w 0xce0008033005e 0x1a2c002813505ad 0x176019805c80a3 0x1a2c0028a75012d)) (q (w 0x17400b8033005e 0x1c3c0178a75034e 0x2da02ec0050066 0xcc028408994ea) (w 0x402e8295005e 0x14c0ae85de8067 0x6ec3f489d30442 0xce407981b31132))) (q (q (w 0x1bc0234051805e 0xcc07e805108ba 0x1fb202ec005002e 0xc1403b82a90052) (w 0x17140de832d0246 0x52400080f30f4a 0x1740218855091e 0x3fc07e805108ba)) (q (w 0xce40548017000a 0xa60178033003a 0x1445128053003d 0x1c3c01783390366) (w 0x117424782a2803f 0xcc014870f003e 0x20ec00b8005005e 0x25d408040178002))))) (q (q (q (q (w 0x7e00b802f000a 0x5c014c005031d 0xbc0144033805e 0x19fc04f80348053) (w 0x123c22e801f005e 0x5c00286a90066 0x9041848174806b 0x6cc01a805f009a)) (q (w 0xcc24787ff08ba 0x1a8c01780050d52 0x7e000801f002e 0x7c0bc8081034d) (w 0xbc00289750d52 0x441d80170d46 0xbc085867e802f 0x19f441d8028803f))) (q (q (w 0x212014c001000a 0x364014403381a6 0x140178ae10066 0xa63d68001052a) (w 0x4194802f028d 0x5c35481a70067 0x140178ae10052 0x41c017812c806b)) (q (w 0xa416f80410652 0x2ea021c001002e 0xc2028c02f01b2 0xc601a80510086) (w 0xcc3be823502ed 0x140188477057a 0xb32018c029002e 0xfa404881a305da)))) (q (q (q (w 0xbc0898061022a 0x416f80410652 0x19fc00f84c5006b 0x5c002802f0d52) (w 0x1bfc4348966803f 0x44c01a818307d2 0x2252021c0010652 0xd7c03388c91262)) (q (w 0x43c0c6824112d2 0xca4002802f0366 0x400b82df0082 0x28c422583fc80a3) (w 0x4194890707d2 0x26ec0b5841680bb 0x1bfc305805d0732 0x10c028845d091e))) (q (q (w 0x41c00f84e5010a 0x1401881db054a 0x5c16f80410652 0x2d2021c0010052) (w 0x1a24491830f00a2 0x7c021868f005a 0xc40ed82a5020e 0xbc16f83290082)) (q (w 0x40148017000a 0xbc57082b8803f 0x287a014c01f000a 0x272c04280050ad6) (w 0x1a1403d86988063 0x2b8401840418d1e 0xa40208005005e 0x7c002802f15c2)))))) (q (q (q (q (q (w 0x7e3d68001052a 0x1a84081802b128d 0x6a014c33901e6 0x2743a8815501b6) (w 0x3cc00b80050052 0x7c00e83390152 0x1449181c5005e 0x384086401b805e)) (q (w 0x952014c01f002e 0x3bc0d983e705c6 0x21442a8a1f08ba 0x3cc00b801b0052) (w 0xbc00f80051246 0x6e00082950002 0x1fc200fc001023d 0x6c361804702b6))) (q (q (w 0x6e0b48017000a 0x634120819906bd 0x1401781b310a6 0x400b83290036) (w 0xae00d829a8053 0xaa018c3a115fd 0x141f9802f1246 0x1dd416b402b8036)) (q (w 0x92405c40418036 0x13940b980010226 0x6c3ba8005005a 0x10e0158017005e) (w 0x45c16682f912cd 0x4194818307d2 0x11c33980ae808f 0xbc00d8775000a)))) (q (q (q (w 0x19fa023c02b002e 0x11744be8041017e 0xbc00d80050052 0x11c08d80430056) (w 0x1040364029802e 0x3cc08d80290ce6 0x5c002802f008e 0x5ec34140178036)) (q (w 0x5c004800f0026 0xbc002801b0eea 0x18c0d88862800b 0x23340f7800c802f) (w 0x5e22e8017149a 0x6e00281610c4d 0x272c157822511b1 0x18dc313801b0c6a))) (q (q (w 0x143148819000a 0x1b8c32a81428037 0x87416a402989e2 0x189a020c2230057) (w 0x212021c5f50496 0x11e0028aef101e 0xf9a028c0010609 0x41f4405d8002)) (q (w 0x1b6000830680c7 0x2202037c0010a11 0x43d340778002 0x206000838080f7) (w 0x24b2047c00112cd 0x44cf40918002 0x25e0008566812b 0x162a04fc00102ad))))) (q (q (q (q (w 0x414640a18002 0x29e00087628147 0xb82056c001059d 0x402a40af8002) (w 0x2ce000811c80ab 0x92205ac0010229 0x407140b78002 0x2ee00081628173)) (q (w 0x79a000c0010479 0x18c4316848109ca 0xd41d640bf800a 0x27c0318081040e) (w 0x11a01ac3290306 0x254092404789ca 0x1172040c0b7015e 0x13940cd848f0066))) (q (q (w 0x1431b862d0c3a 0x1eb427280050562 0x6c05f8033808e 0x408485d2808f) (w 0x189c04e82c50f92 0x18c430e8637109a 0x144ef83610c6a 0x236095808c812b)) (q (w 0x117204fc17108b9 0x53c22e406780ce 0x1a60c08068815f 0x117205bc19f08b9) (w 0x6cc22e40bf835e 0x3160b7845c8187 0x1172063c19908b9 0x60440f40cd832a)))) (q (q (q (w 0x35e435845c81a7 0x117206cc2bf08b9 0x269422e40e187f2 0x3964f1845c81c7) (w 0x1e1a073c25b08b9 0x214c22e40e98302 0x3c6281845c81df 0x117207dc35f08b9)) (q (w 0x18e422e40ff8506 0x40e159845c8203 0x1172083c49308b9 0x8c422e4109956a) (w 0x4360ee845c8217 0x117208ac75508b9 0x127422e407180e2 0x46e422845c822f))) (q (q (w 0x117208ec46508b9 0x2c6422e406580ca 0x16602c845c823f 0x15a090c85108b9) (w 0x60409e40578302 0x14e029845c8247 0x2c206dc0db08b9 0x1431480f3002e)) (q (w 0x29417e85d2802f 0x1431483390352 0x29607a83190036 0x6a400280170ff9) (w 0x29421f801b0672 0x29402b8260802f 0x6c19c84f7000a 0xddc0134017802e))))))) (q (q (q (q (q (q (w 0xbc00b861a8037 0x7fc0014017800a 0x262001c047002e 0xe0028003087e) (w 0xc19c84f70091 0x12604a80168007 0x1842fa86410c6d 0x71c31680490c4e)) (q (w 0xd2c3fa87c90902 0x14017861d0c62 0xd2024c003002e 0x174a01ac62d01e6) (w 0x18c12e8125012e 0x140178329004e 0x17202bc049002e 0x2d419a807d03ea))) (q (q (w 0x15c31184910186 0x124001854b002e 0x44c0214057800a 0x5c31b884d00ae) (w 0x10e00286350c3a 0x4ec2e981890c49 0x30c08780ef0232 0x1431787fd0916)) (q (w 0x15e0248003002e 0x277c19f8035008d 0x1431a80570086 0xd60248003002e) (w 0x10e01b804f1541 0xcc0218a4b0055 0x5c0028049006a 0x186c00286210006)))) (q (q (q (w 0x18a001c02f000a 0x6d40294005859a 0x600085ea802f 0x202015c0cb0d89) (w 0xca400240338c42 0xd62778204800b 0x42a021cae102b1 0x11e001810501f2)) (q (w 0xa00cc0fd0031 0x934001404983a2 0x14e2938002809f 0xa02bc09f0005) (w 0x8e4001405d81a2 0x206127800280fb 0xa04ac0cf0005 0x90c0014097847e))) (q (q (w 0x27e11d80028133 0xa052c35b0005 0x8dc00140b5818a 0x32e10c8002818b) (w 0xa037c06f0005 0x36400140918122 0x3460708002819f 0xa06cc1e30005)) (q (w 0xe8c00140e181c6 0x39e073800281c7 0xa077c1010005 0xf7400140f58206) (w 0x3f63f0800281f3 0xa038c0710005 0x46c001410185e2 0x41608e80028207))))) (q (q (q (q (w 0xa085c66f0005 0x47c001406580ca 0x32606480028227 0x3fa001c0230005) (w 0x640ce402381ae 0x1e0c012401993ba 0x4140ec40d787e6 0x14c42f80e081ff)) (q (w 0x46e0fe86268233 0x33e08c80cf01c1 0xc6410a8ae101fd 0x85406740e180de) (w 0x3ec4c840cf80a6 0x466048813e81ff 0xdd432c411d8f06 0x17dc2a940c18182))) (q (q (w 0x24408e86190182 0x10fc04480e1006e 0x3cc02c40898122 0x22604880e10112) (w 0x222012c6730049 0x7bc04f4089805e 0x43407d818c8183 0x33c077810b020a)) (q (w 0x38610a805300ae 0x1e0c18c808903b2 0x33449880d081f7 0x37c0508067018e) (w 0x22407080fb0652 0x38418c878302e6 0x23c48340a18112 0xca40598349115a)))) (q (q (q (w 0x3fc05f8025011f 0x22407080a101f6 0x52a012c06f0f06 0x96012807d80fa) (w 0x35c07f80bf011d 0x9601280890122 0x9405287d50111 0x19cc3c1813e804b)) (q (w 0x10a012c091004a 0x2b416340438122 0x1dbc48384ab00ee 0x16c2a940778652) (w 0xc6457080a9010a 0x4b4507405b804e 0xdbc022838700b6 0x9408187d500ee))) (q (q (w 0x24401380430112 0x33c3398192804b 0x96017806f004a 0x3bc021c363027d) (w 0x674043808480b7 0x3bc0138363087e 0xbac00080aa80ef 0x11fc1a380d50c76)) (q (w 0x54c3fa828b0076 0x2c077802700b6 0x394223400180ee 0x19c0288425055a) (w 0x408980af053a 0x1bc077802503d6 0x436e80428003 0xb02000c06f01de)))))) (q (q (q (q (q (w 0xc08a8a09009e 0x940008099013e 0x4062814a8003 0x42c00880f88017) (w 0x3aa01dc0250242 0x6fc042803f0516 0x4ec0138ae706c6 0x401281151412)) (q (w 0x1bc04881eb0016 0x26c097808a8003 0x25a419082470096 0x25c01080b5002e) (w 0x15d424480288017 0xcec0ce8079010a 0x27e200bcae706c6 0x2142ba8b1d0312))) (q (q (w 0x1ac05b813b004e 0x45c089800b002e 0x25c0f88021095a 0x9ac038821b03d2) (w 0x9452580590186 0x2b9c0f583630002 0x14c01d400b80ae 0x1c402c40178016)) (q (w 0x940008107013e 0x4a200bc0170016 0x94000810703d2 0x603780170016) (w 0x2005c7f50235 0xa142ca401780fa 0x2b9c1b181090b4a 0x1a22010c09500ba)))) (q (q (q (w 0x1a4c34886990a92 0x84055800b0b52 0x2f40128065004e 0x8604880170002) (w 0x9404a805d0119 0x2b9c01082088053 0x402010c3630122 0x189c31b884d0106)) (q (w 0x3b4026836300fe 0x840328091017a 0x840618001002e 0x9c4a8803c8077) (w 0x5c076804d00ea 0xec0488ae706c6 0x173a010c0210186 0xb241eb85c90062))) (q (q (w 0x67407b80db0b7e 0xa405580470016 0x244573833901e6 0x5c012810900ca) (w 0x412000c0010042 0x822005c01701ce 0x2c1b18ae70002 0x407a80588003)) (q (w 0x6037802101e6 0x2005c0030295 0x8741354001805e 0x7ac012800101e2) (w 0xed4345401780ae 0x197406e84ba8043 0x9140408643118a 0xc08a805301b2))))) (q (q (q (q (w 0x874012801701f2 0xd1c13940038002 0x7ac08a80108053 0xc00b80250122) (w 0x4402480c08023 0xa1a001c0170006 0xc05e809115ce 0x4616e80228007)) (q (w 0x4400c80610221 0x24457382090002 0x5c001833909de 0xc10e80008007) (w 0xbc000803700de 0x4048827c8003 0x24a001c31915c2 0x46278809d030e))) (q (q (w 0x5e02a80a70569 0x2a4573801100bd 0x460008091004e 0x4431b80910401) (w 0x62a008c00109e2 0xb4010401986c6 0x1a4c34483430bf6 0x24434886850d32)) (q (w 0x8407480188043 0x4342809103d6 0x1a64287861b0006 0x81434940198022) (w 0x13bc34c850f0002 0x1762010c011004e 0xabc34b801b02da 0x1a2c344839d156e)))) (q (q (q (w 0xa200dc0270d32 0x241c2fd86890732 0x1a64287801b005a 0x640108045004e) (w 0xbc00180110c36 0x24452482908007 0x34a008c3590002 0x57c00140198122)) (q (w 0x860008a930037 0x6f4110889902fd 0x8e079881100e6 0x3f406489b105a5) (w 0x19ea011c0f30046 0x2b1c03d4007800e 0x2bec0f8803904e2 0x28c05d81b90452))) (q (q (w 0x7c00380810192 0x2a407980410046 0x840018339003a 0x6a003c02f0022) (w 0x1a2008c0010032 0x19ec056821b001a 0x3cc03180010172 0x28c4a38afa801b)) (q (w 0x2a40dc836f001a 0xca40028183003e 0xbc011801d021e 0xce407980070022) (w 0x143c01a40058006 0x252a003c3390c6e 0x1c31880b101c6 0x5f2003c0f30c52)))))))) (q (q (q (q (w 0xce427780f30066 0x1400386370a1e 0x1a006c0010006 0x40018005002e) (w 0x9742e940018022 0x3431a884d0002 0xce4002802f003a 0x24000c06f0006)) (q (w 0x1613c80008007 0x2003c2750001 0x4c0004009801e 0x3e13b8000801b) (w 0x13dc27780cb0d05 0x1600580050002 0x460b489cb010a 0x1ad404886c50912))) (q (q (w 0x48c00040138002 0x121408c40178026 0x272c00280170b2a 0x5e004800d0006) (w 0x3c003806d0025 0x663108000801f 0xb7200dc04d001d 0x3e0078013002e)) (q (w 0x16140a689510d05 0x6400a86b90022 0x5c00380010036 0x24400180090016) (w 0x2001c00f001a 0x600180910056 0x462001c0051395 0x30002)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z305 := (m.upC 6 0 [7, 2, 14] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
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
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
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
  have Z671 := (m.sepC 13 (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z909 := (m.upC 17 1 [19, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z953 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1271 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1356 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1362 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1573 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1961 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1981 := (m.lowC 38 0 [39, 36, 34, 54, 6] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.upC 42 0 [43, 58, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2539 := (m.lowC 48 1 [49, 52, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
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
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3232 := (m.upC 62 0 [63, 60] (by decide))
  have Z3233 := (m.upC 62 0 [63, 58] (by decide))
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3241 := (m.upC 62 0 [58, 54] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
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
  have Z3962 := (m.pairC 14 0 16 1 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3967 := (m.pairC 14 0 32 0 (by decide))
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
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
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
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
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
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
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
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
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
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
  intro h79 h86 h92 h95 h96 h107 h109 h119 h123 h126 h128 h136
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u136 := posOk (f:=f) (i:=136) ((endpointIff z 7 (by decide)).mpr h136)
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u28 := (R u92 Z1394 92)
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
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
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3436 u212 212)
  have u143 := (R Z3460 u205 205)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have good : Claims4 f s2577932 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R (R Z1366 u28 28) u155 155),(R u34 (R u18 Z2560 18) 34),Z3949⟩,⟨(R u65 Z446 65),(R u98 Z1731 98),(R u63 Z2811 63),Z4036⟩,⟨Z788,(R Z2007 u119 119),(R (R Z3096 u28 28) u188 188),(R Z4128 u109 109)⟩,⟨Z1129,Z2265,Z3633,Z1129⟩⟩,⟨⟨(R u65 Z129 65),(R u96 (R u92 Z1437 92) 96),(R (R Z2641 u119 119) u123 123),(R Z3968 u79 79)⟩,⟨Z519,(R Z1796 u107 107),Z2898,(R Z4055 u109 109)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2040,(R u63 Z3140 63),Z4145⟩,⟨(R (R Z1181 u95 95) u119 119),Z2339,Z3823,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1497 u95 95),Z2694,Z3986⟩,⟨Z622,Z1888,Z2948,Z4090⟩,⟨Z935,Z2064,(R u63 Z3236 63),Z4163⟩,⟨Z1236,(R u63 Z2401 63),Z3909,Z1236⟩⟩,⟨⟨Z332,(R u63 Z1573 63),Z2736,Z4018⟩,⟨Z721,Z1961,(R Z3016 u126 126),Z4111⟩,⟨(R u82 Z1009 82),(R u98 Z2163 98),(R u63 Z3269 63),(R u82 Z1009 82)⟩,⟨Z1283,Z2476,(R Z3929 u107 107),Z1283⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R u96 (R u92 Z1421 92) 96),(R u98 (R u82 Z2586 82) 98),Z3954⟩,⟨(R u65 Z452 65),(R u98 Z1737 98),(R u63 Z2820 63),(R Z4040 u109 109)⟩,⟨Z814,Z2011,(R u92 Z3117 92),(R (R Z4132 u109 109) u126 126)⟩,⟨(R Z1150 u151 151),(R Z2270 u107 107),Z3661,(R Z1150 u151 151)⟩⟩,⟨⟨Z172,(R u92 Z1444 92),(R (R Z2646 u119 119) u123 123),(R Z3972 u79 79)⟩,⟨Z531,(R u98 Z1828 98),(R (R Z2907 u119 119) u128 128),Z4059⟩,⟨(R u82 (R u65 Z864 65) 82),Z2045,(R (R Z3175 u109 109) u126 126),(R Z4151 u126 126)⟩,⟨Z1192,(R (R Z2378 u109 109) u126 126),Z3868,Z1192⟩⟩,⟨⟨Z288,Z1509,Z2700,(R Z3996 u107 107)⟩,⟨Z632,Z1905,(R Z2961 u123 123),Z4096⟩,⟨Z952,Z2077,(R u63 Z3240 63),(R Z4167 u126 126)⟩,⟨Z1251,Z2435,Z3914,Z1251⟩⟩,⟨⟨(R Z347 u79 79),(R u96 (R u92 Z1649 92) 96),(R Z2748 u119 119),(R Z4023 u107 107)⟩,⟨(R Z746 u143 143),(R Z1981 u167 167),(R u63 Z3024 63),(R Z4115 u107 107)⟩,⟨Z1027,(R Z2193 u171 171),Z3318,Z1027⟩,⟨(R u92 (R u82 Z1316 82) 92),(R Z2485 u128 128),Z3934,(R u92 (R u82 Z1316 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u96 (R u92 Z1426 92) 96),(R Z2615 u179 179),Z3958⟩,⟨(R Z484 u2 2),(R u98 (R Z1745 u66 66) 98),(R u63 Z2826 63),Z4045⟩,⟨Z818,Z2020,(R u63 Z3126 63),Z4136⟩,⟨(R Z1155 u151 151),Z2295,Z3690,(R Z1155 u151 151)⟩⟩,⟨⟨(R Z191 u66 66),(R Z1471 u157 157),Z2678,(R Z3977 u79 79)⟩,⟨Z565,(R u98 Z1840 98),(R Z2911 u128 128),Z4063⟩,⟨(R u82 Z903 82),Z2052,(R Z3199 u190 190),Z4155⟩,⟨(R u96 Z1216 96),(R u63 Z2385 63),Z3899,(R u96 Z1216 96)⟩⟩,⟨⟨Z308,Z1532,(R Z2721 u181 181),Z4006⟩,⟨Z652,(R u98 Z1937 98),Z2966,(R Z4102 u126 126)⟩,⟨Z964,(R (R Z2116 u107 107) u109 109),(R u63 Z3245 63),Z964⟩,⟨Z1267,(R Z2460 u176 176),Z3918,Z1267⟩⟩,⟨⟨Z388,(R u34 (R u1 Z1668 1) 34),Z2753,Z4027⟩,⟨(R Z750 u143 143),Z1985,(R u63 Z3031 63),(R Z4119 u107 107)⟩,⟨Z1064,Z2224,Z3417,Z1064⟩,⟨(R u92 (R u82 Z1328 82) 92),Z2499,Z3938,(R u92 (R u82 Z1328 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u92 Z1430 92),Z2623,(R Z3963 u79 79)⟩,⟨Z498,Z1766,(R Z2880 u184 184),(R Z4049 u126 126)⟩,⟨(R u96 Z822 96),Z2028,(R u63 Z3136 63),(R Z4140 u126 126)⟩,⟨Z1167,Z2329,Z3774,Z1167⟩⟩,⟨⟨(R u65 Z225 65),Z1493,Z2682,Z3981⟩,⟨(R u92 Z611 92),Z1866,(R Z2933 u185 185),(R Z4082 u107 107)⟩,⟨(R (R u82 (R Z916 u66 66) 82) u86 86),Z2056,(R u63 Z3232 63),Z4159⟩,⟨(R u96 Z1226 96),(R u63 Z2394 63),Z3905,(R u96 Z1226 96)⟩⟩,⟨⟨Z317,(R u63 Z1568 63),Z2731,Z4014⟩,⟨Z717,(R u98 Z1948 98),Z2995,Z4107⟩,⟨(R u82 Z997 82),(R u98 Z2151 98),(R (R u127 (R (R (R Z3263 u95 95) u119 119) u123 123) 127) u128 128),(R u82 Z997 82)⟩,⟨Z1274,Z2466,Z3923,Z1274⟩⟩,⟨⟨Z405,(R u98 (R u65 Z1694 65) 98),(R (R Z2801 u86 86) u126 126),Z4031⟩,⟨Z781,Z1997,Z3071,(R (R Z4123 u107 107) u126 126)⟩,⟨(R Z1071 u86 86),Z2233,Z3553,(R Z1071 u86 86)⟩,⟨Z1356,Z2537,Z3943,Z1356⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1367 u155 155),(R u34 (R u18 Z2561 18) 34),(R Z3950 u107 107)⟩,⟨(R u65 Z447 65),(R u98 Z1732 98),(R u63 Z2814 63),Z4037⟩,⟨Z790,(R Z2008 u119 119),Z3111,(R Z4129 u109 109)⟩,⟨Z1136,Z2266,Z3635,Z1136⟩⟩,⟨⟨(R u65 Z130 65),(R u96 (R u92 Z1438 92) 96),(R (R Z2642 u119 119) u123 123),(R Z3969 u79 79)⟩,⟨Z522,(R u34 Z1815 34),Z2901,Z4056⟩,⟨(R u18 (R u1 Z840 1) 18),Z2041,(R u127 Z3161 127),Z4146⟩,⟨Z1182,Z2345,Z3848,Z1182⟩⟩,⟨⟨(R u65 Z237 65),(R Z1499 u95 95),Z2696,Z3992⟩,⟨Z628,Z1894,Z2958,Z4092⟩,⟨Z949,Z2065,(R u63 Z3237 63),(R Z4164 u126 126)⟩,⟨Z1239,(R u63 Z2402 63),Z3911,Z1239⟩⟩,⟨⟨Z336,(R u96 (R u92 Z1643 92) 96),Z2743,Z4020⟩,⟨Z722,Z1968,(R Z3017 u126 126),Z4112⟩,⟨(R u92 (R u82 Z1010 82) 92),Z2166,(R u63 Z3270 63),(R u92 (R u82 Z1010 82) 92)⟩,⟨Z1285,Z2479,(R Z3930 u109 109),Z1285⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R u92 Z1423 92),(R u98 (R u82 Z2587 82) 98),Z3955⟩,⟨Z455,(R u98 Z1739 98),(R u63 Z2821 63),Z4041⟩,⟨(R u96 Z815 96),Z2013,(R (R Z3118 u123 123) u128 128),Z4133⟩,⟨(R Z1151 u151 151),(R Z2271 u107 107),Z3663,(R Z1151 u151 151)⟩⟩,⟨⟨Z185,Z1447,Z2647,(R Z3974 u79 79)⟩,⟨Z546,(R u98 Z1836 98),(R Z2908 u119 119),Z4060⟩,⟨(R u82 (R u65 Z866 65) 82),Z2046,Z3194,(R Z4152 u126 126)⟩,⟨(R u96 Z1213 96),(R (R Z2379 u109 109) u126 126),Z3895,(R u96 Z1213 96)⟩⟩,⟨⟨(R (R Z296 u66 66) u86 86),Z1510,Z2703,(R Z3998 u109 109)⟩,⟨Z633,(R u34 Z1906 34),(R Z2962 u123 123),Z4098⟩,⟨Z953,Z2100,(R u63 Z3241 63),Z953⟩,⟨Z1260,(R Z2456 u176 176),Z3915,Z1260⟩⟩,⟨⟨(R Z348 u79 79),(R (R u96 (R Z1656 u95 95) 96) u128 128),(R Z2749 u119 119),(R Z4024 u109 109)⟩,⟨(R Z747 u143 143),(R Z1982 u167 167),(R u63 Z3025 63),(R Z4116 u107 107)⟩,⟨Z1038,(R Z2195 u171 171),Z3327,Z1038⟩,⟨(R u82 Z1319 82),(R Z2486 u128 128),Z3935,(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u96 (R u92 Z1427 92) 96),(R Z2616 u179 179),Z3959⟩,⟨Z486,Z1746,Z2829,Z4046⟩,⟨(R u96 Z819 96),Z2021,(R u63 Z3127 63),Z4137⟩,⟨Z1156,(R Z2297 u173 173),Z3756,Z1156⟩⟩,⟨⟨Z194,(R Z1473 u157 157),Z2679,(R Z3978 u79 79)⟩,⟨(R (R Z588 u28 28) u140 140),(R u98 Z1841 98),Z2912,(R Z4064 u126 126)⟩,⟨(R u82 Z907 82),Z2053,(R Z3200 u190 190),Z4156⟩,⟨(R u96 Z1217 96),(R u63 Z2388 63),Z3900,(R u96 Z1217 96)⟩⟩,⟨⟨Z309,(R u96 Z1538 96),(R Z2722 u181 181),Z4008⟩,⟨(R (R Z666 u79 79) u109 109),(R u98 Z1942 98),Z2971,(R Z4103 u107 107)⟩,⟨Z966,(R u34 Z2137 34),(R u63 Z3246 63),Z966⟩,⟨Z1268,Z2462,(R Z3919 u79 79),Z1268⟩⟩,⟨⟨Z395,(R u34 (R u1 Z1669 1) 34),Z2755,Z4028⟩,⟨Z777,Z1989,(R u63 Z3035 63),(R Z4120 u107 107)⟩,⟨Z1065,Z2228,Z3418,Z1065⟩,⟨(R u92 (R u82 Z1329 82) 92),Z2511,(R Z3939 u126 126),(R u92 (R u82 Z1329 82) 92)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u96 (R u92 Z1432 92) 96),Z2624,(R Z3964 u79 79)⟩,⟨Z504,Z1778,(R Z2881 u184 184),Z4052⟩,⟨(R u96 Z823 96),Z2031,(R u63 Z3137 63),Z4141⟩,⟨(R (R Z1177 u95 95) u119 119),Z2331,Z3799,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z226 65),(R Z1494 u95 95),Z2690,Z3982⟩,⟨Z613,Z1875,(R Z2934 u185 185),(R Z4084 u109 109)⟩,⟨Z917,Z2057,(R u63 Z3233 63),Z4160⟩,⟨Z1227,(R u63 Z2396 63),Z3906,Z1227⟩⟩,⟨⟨Z320,(R u63 Z1569 63),Z2732,(R Z4015 u126 126)⟩,⟨Z718,(R u98 Z1949 98),Z3001,Z4108⟩,⟨(R u92 (R u82 Z998 82) 92),(R u98 Z2154 98),(R u63 Z3265 63),(R u92 (R u82 Z998 82) 92)⟩,⟨Z1277,Z2468,Z3924,Z1277⟩⟩,⟨⟨(R u1 Z414 1),(R u98 (R u65 Z1695 65) 98),(R (R Z2804 u86 86) u126 126),Z4032⟩,⟨Z782,Z1999,(R Z3092 u188 188),(R Z4124 u109 109)⟩,⟨(R Z1072 u86 86),Z2242,Z3560,(R Z1072 u86 86)⟩,⟨(R (R Z1362 u28 28) u155 155),Z2538,Z3944,(R (R Z1362 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u92 Z1369 92),(R u98 (R u82 Z2577 82) 98),(R Z3951 u109 109)⟩,⟨(R u65 Z449 65),(R u98 Z1735 98),(R u63 Z2815 63),Z4038⟩,⟨Z792,(R Z2009 u119 119),(R u92 Z3112 92),(R Z4130 u109 109)⟩,⟨Z1142,Z2267,Z3637,Z1142⟩⟩,⟨⟨Z146,(R u96 (R u92 Z1439 92) 96),(R Z2643 u119 119),(R (R Z3970 u79 79) u107 107)⟩,⟨Z525,(R u98 Z1826 98),Z2904,Z4057⟩,⟨(R u82 (R u65 Z859 65) 82),Z2042,(R u127 Z3163 127),Z4148⟩,⟨Z1186,Z2368,Z3854,Z1186⟩⟩,⟨⟨(R u65 Z238 65),Z1500,Z2697,Z3994⟩,⟨Z630,(R Z1900 u109 109),(R Z2959 u123 123),Z4094⟩,⟨Z950,Z2070,(R u63 Z3238 63),Z4165⟩,⟨Z1247,(R u127 Z2416 127),Z3912,Z1247⟩⟩,⟨⟨Z342,(R u96 (R u92 Z1644 92) 96),Z2744,Z4021⟩,⟨Z723,Z1977,(R u63 Z3019 63),(R Z4113 u126 126)⟩,⟨(R u92 (R u82 Z1011 82) 92),Z2180,(R u63 Z3272 63),(R u92 (R u82 Z1011 82) 92)⟩,⟨Z1286,(R Z2482 u128 128),Z3931,Z1286⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),(R u92 Z1424 92),Z2594,Z3956⟩,⟨Z460,(R u98 Z1740 98),(R u63 Z2823 63),Z4043⟩,⟨Z816,Z2016,Z3124,Z4134⟩,⟨(R Z1153 u151 151),(R Z2273 u107 107),Z3665,(R Z1153 u151 151)⟩⟩,⟨⟨Z186,(R Z1469 u157 157),Z2652,(R Z3975 u79 79)⟩,⟨(R (R Z561 u79 79) u107 107),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),Z4061⟩,⟨(R u18 (R Z900 u2 2) 18),Z2047,Z3197,Z4153⟩,⟨Z1214,(R (R Z2380 u109 109) u126 126),Z3896,Z1214⟩⟩,⟨⟨Z300,(R u96 Z1527 96),Z2706,Z4000⟩,⟨Z634,(R u98 Z1932 98),(R Z2964 u123 123),Z4100⟩,⟨Z961,(R (R Z2111 u107 107) u109 109),(R u63 Z3243 63),Z961⟩,⟨Z1262,(R Z2458 u176 176),Z3916,Z1262⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1663 1) 34),(R Z2750 u119 119),Z4025⟩,⟨(R Z748 u143 143),(R Z1983 u167 167),(R u63 Z3029 63),(R Z4117 u107 107)⟩,⟨Z1039,(R Z2196 u171 171),Z3328,Z1039⟩,⟨(R u82 Z1323 82),(R Z2487 u128 128),Z3936,(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),(R u92 Z1428 92),(R Z2619 u179 179),(R Z3960 u126 126)⟩,⟨Z491,Z1754,Z2859,Z4047⟩,⟨(R u96 Z820 96),Z2025,(R u63 Z3128 63),Z4138⟩,⟨Z1158,(R Z2299 u173 173),Z3769,Z1158⟩⟩,⟨⟨(R u1 Z207 1),Z1482,Z2680,(R Z3979 u79 79)⟩,⟨(R (R Z590 u28 28) u140 140),Z1850,Z2919,Z4080⟩,⟨(R u82 Z909 82),Z2054,(R Z3201 u190 190),(R Z4157 u126 126)⟩,⟨Z1218,(R u63 Z2390 63),Z3901,Z1218⟩⟩,⟨⟨Z310,(R (R Z1551 u86 86) u126 126),(R Z2724 u181 181),Z4010⟩,⟨Z671,(R u98 Z1943 98),Z2990,(R Z4104 u109 109)⟩,⟨Z967,(R u98 Z2145 98),(R (R u63 Z3247 63) u191 191),Z967⟩,⟨Z1271,Z2463,Z3921,Z1271⟩⟩,⟨⟨Z403,(R u98 (R u65 Z1689 65) 98),Z2776,Z4029⟩,⟨Z778,Z1991,(R u63 Z3036 63),(R Z4121 u107 107)⟩,⟨Z1069,Z2229,Z3488,Z1069⟩,⟨(R u82 Z1332 82),Z2513,(R Z3940 u79 79),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u96 (R u92 Z1433 92) 96),Z2630,(R Z3965 u79 79)⟩,⟨Z512,Z1791,(R Z2883 u184 184),Z4053⟩,⟨(R Z825 u79 79),Z2034,(R u63 Z3138 63),Z4142⟩,⟨(R (R Z1179 u95 95) u119 119),Z2332,Z3813,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z231 65),(R Z1495 u95 95),Z2691,Z3984⟩,⟨Z618,Z1881,(R Z2935 u185 185),Z4085⟩,⟨Z922,Z2059,(R u63 Z3234 63),(R Z4161 u126 126)⟩,⟨(R u96 Z1228 96),(R u63 Z2398 63),(R Z3907 u107 107),(R u96 Z1228 96)⟩⟩,⟨⟨Z329,(R u63 Z1571 63),Z2733,(R Z4016 u126 126)⟩,⟨Z719,(R u98 Z1950 98),Z3007,Z4109⟩,⟨(R u82 Z1000 82),(R u98 Z2157 98),(R u63 Z3266 63),(R u82 Z1000 82)⟩,⟨Z1280,Z2470,Z3927,Z1280⟩⟩,⟨⟨(R u65 Z441 65),(R u34 (R Z1729 u2 2) 34),(R (R Z2805 u86 86) u126 126),(R Z4033 u126 126)⟩,⟨Z784,Z2002,(R (R Z3093 u28 28) u188 188),(R Z4126 u109 109)⟩,⟨(R Z1074 u86 86),Z2261,Z3613,(R Z1074 u86 86)⟩,⟨(R (R Z1363 u28 28) u155 155),Z2539,Z3945,(R (R Z1363 u28 28) u155 155)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1393 u95 95) u123 123),(R u98 (R u82 Z2583 82) 98),Z3952⟩,⟨(R u65 Z450 65),(R u98 Z1736 98),(R u63 Z2817 63),(R Z4039 u107 107)⟩,⟨Z795,(R Z2010 u119 119),(R u92 Z3113 92),(R Z4131 u109 109)⟩,⟨Z1148,Z2268,Z3639,Z1148⟩⟩,⟨⟨Z159,(R u92 Z1440 92),(R (R Z2645 u119 119) u123 123),(R (R Z3971 u79 79) u109 109)⟩,⟨Z530,(R u98 Z1827 98),(R (R Z2906 u119 119) u128 128),Z4058⟩,⟨(R u82 (R u65 Z862 65) 82),Z2043,(R u127 Z3165 127),Z4150⟩,⟨Z1189,Z2370,Z3866,Z1189⟩⟩,⟨⟨(R u65 Z239 65),Z1507,Z2699,(R Z3995 u107 107)⟩,⟨Z631,(R Z1903 u109 109),(R Z2960 u123 123),Z4095⟩,⟨Z951,Z2076,(R u63 Z3239 63),(R Z4166 u126 126)⟩,⟨Z1248,(R (R (R Z2430 u79 79) u107 107) u109 109),Z3913,Z1248⟩⟩,⟨⟨Z345,(R u96 Z1646 96),(R Z2747 u119 119),Z4022⟩,⟨Z725,(R Z1979 u167 167),(R u63 Z3023 63),(R (R Z4114 u107 107) u109 109)⟩,⟨Z1023,(R Z2191 u171 171),Z3317,Z1023⟩,⟨(R u18 Z1297 18),(R Z2484 u128 128),Z3933,(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),(R u96 (R u92 Z1425 92) 96),Z2613,Z3957⟩,⟨Z472,(R u98 Z1742 98),(R u63 Z2824 63),Z4044⟩,⟨(R u96 Z817 96),Z2019,(R u63 Z3125 63),Z4135⟩,⟨(R Z1154 u151 151),Z2286,Z3670,(R Z1154 u151 151)⟩⟩,⟨⟨(R Z188 u66 66),(R Z1470 u157 157),Z2673,(R Z3976 u79 79)⟩,⟨(R (R Z563 u79 79) u107 107),(R u98 Z1839 98),(R (R Z2910 u119 119) u128 128),Z4062⟩,⟨(R u82 Z901 82),Z2051,(R Z3198 u190 190),Z4154⟩,⟨Z1215,Z2382,(R Z3897 u79 79),Z1215⟩⟩,⟨⟨Z305,(R u96 Z1529 96),Z2710,Z4005⟩,⟨Z650,(R u98 Z1936 98),Z2965,(R Z4101 u126 126)⟩,⟨Z962,(R (R Z2112 u107 107) u109 109),(R u63 Z3244 63),Z962⟩,⟨Z1265,(R Z2459 u176 176),(R Z3917 u126 126),Z1265⟩⟩,⟨⟨Z384,(R u34 (R u1 Z1666 1) 34),(R Z2752 u119 119),Z4026⟩,⟨(R Z749 u143 143),(R Z1984 u167 167),(R u63 Z3030 63),(R Z4118 u107 107)⟩,⟨Z1063,Z2223,Z3412,Z1063⟩,⟨(R u92 (R u82 Z1325 82) 92),Z2488,Z3937,(R u92 (R u82 Z1325 82) 92)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),(R u92 Z1429 92),(R Z2620 u179 179),(R Z3962 u79 79)⟩,⟨Z495,Z1763,Z2862,Z4048⟩,⟨Z821,Z2026,(R u63 Z3135 63),Z4139⟩,⟨Z1161,(R Z2300 u173 173),Z3773,Z1161⟩⟩,⟨⟨(R u1 Z212 1),Z1491,Z2681,(R (R Z3980 u79 79) u126 126)⟩,⟨(R u92 Z608 92),Z1852,Z2922,(R Z4081 u107 107)⟩,⟨(R u82 Z914 82),Z2055,(R Z3202 u190 190),Z4158⟩,⟨(R u96 Z1225 96),(R u63 Z2392 63),Z3902,(R u96 Z1225 96)⟩⟩,⟨⟨Z314,(R u63 Z1566 63),(R Z2726 u181 181),Z4012⟩,⟨Z674,(R u98 Z1944 98),Z2994,Z4105⟩,⟨(R u18 Z974 18),(R u98 Z2148 98),(R u127 Z3255 127),(R u18 Z974 18)⟩,⟨Z1273,Z2465,Z3922,Z1273⟩⟩,⟨⟨Z404,(R u98 (R u65 Z1692 65) 98),Z2782,Z4030⟩,⟨Z779,Z1995,(R u63 Z3037 63),(R Z4122 u107 107)⟩,⟨(R Z1070 u86 86),Z2230,Z3496,(R Z1070 u86 86)⟩,⟨Z1341,Z2525,Z3942,Z1341⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u92 Z1436 92),Z2636,(R Z3967 u79 79)⟩,⟨Z518,(R Z1794 u107 107),Z2897,(R Z4054 u107 107)⟩,⟨(R u18 (R u1 Z836 1) 18),Z2039,(R u63 Z3139 63),Z4144⟩,⟨(R (R Z1180 u95 95) u119 119),Z2333,Z3820,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R u65 Z232 65),(R Z1496 u95 95),Z2692,Z3985⟩,⟨Z621,Z1882,(R Z2938 u185 185),Z4086⟩,⟨Z934,Z2060,(R u63 Z3235 63),Z4162⟩,⟨Z1235,(R u63 Z2399 63),(R Z3908 u109 109),Z1235⟩⟩,⟨⟨Z330,(R u63 Z1572 63),Z2735,Z4017⟩,⟨Z720,Z1958,(R Z3013 u126 126),Z4110⟩,⟨(R u92 (R u82 Z1007 82) 92),(R u98 Z2160 98),(R u63 Z3267 63),(R u92 (R u82 Z1007 82) 92)⟩,⟨Z1282,Z2472,Z3928,Z1282⟩⟩,⟨⟨(R u65 Z443 65),(R u98 Z1730 98),(R u63 Z2808 63),Z4034⟩,⟨Z786,(R Z2005 u119 119),(R (R Z3094 u28 28) u188 188),(R Z4127 u109 109)⟩,⟨(R u18 Z1094 18),Z2262,Z3632,(R u18 Z1094 18)⟩,⟨(R (R Z1364 u28 28) u155 155),(R u34 (R u18 Z2551 18) 34),Z3948,(R (R Z1364 u28 28) u155 155)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
