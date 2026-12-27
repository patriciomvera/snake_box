import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1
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
private def s2577738 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 1745091) (lf 134706483585203) (lf 133055940280416)) (node (lf 1269903) (lf 62128917192721) (lf 139105067180253) (lf 1269903)) (node (lf 15906349229) (lf 123709890863261) (lf 1335320) (lf 15906349229)) (node (lf 16711688377) (lf 8855486620552901755048) (lf 136351119769646) (lf 16711688377))) (node (node (lf 11476885643) (lf 126457663250626) (lf 139104933028053) (lf 138554572243056)) (node (lf 10773348927599370633250) (lf 8855446076609772716176) (lf 1056831) (lf 10773348927599370633250)) (node (lf 1450033) (lf 4722803383716721393696) (lf 95667980976156) (lf 1450033)) (node (lf 1126003273486385306) (lf 1941613) (lf 12885606464) (lf 1126003273486385306))) (node (node (lf 13892706443) (lf 50033081278475) (lf 4722911483303528431672) (lf 13892706443)) (node (lf 1035923583082487970) (lf 4353854988144777773126) (lf 8658034801) (lf 1035923583082487970)) (node (lf 132504104607913) (lf 1876195) (lf 12483584058) (lf 132504104607913)) (node (lf 139101174472885) (lf 7449927727) (lf 16107724912) (lf 139101174472885))) (node (node (lf 50031738724379) (lf 4058707078566841499718) (lf 8255332411) (lf 50031738724379)) (node (lf 102815948431499) (lf 51133398278219) (lf 85771570872336) (lf 102815948431499)) (node (lf 12685090997) (lf 1071984270166769830) (lf 16644333688) (lf 12685090997)) (node (lf 4722659250934043246624) (lf 132507057856689) (lf 15435874390) (lf 4722659250934043246624)))) (node (node (node (lf 22541666230281) (lf 1745101) (lf 1099011914909499570) (lf 16108003440)) (node (lf 53328528777241) (lf 132505178595529) (lf 139104664527037) (lf 53328528777241)) (node (lf 4058562945784431820814) (lf 1135030266232471756) (lf 1597464) (lf 4058562945784431820814)) (node (lf 1116998273120764072) (lf 16040960171) (lf 113262180548666) (lf 1116998273120764072))) (node (node (lf 112709673787531) (lf 14564270279) (lf 9150688575524852891828) (lf 112709673787531)) (node (lf 1417385) (lf 50033618214931) (lf 1007679) (lf 1417385)) (node (lf 62126769446929) (lf 123709890961617) (lf 113260167282716) (lf 62126769446929)) (node (lf 68723839311931) (lf 16175177933) (lf 126456722931776) (lf 68723839311931))) (node (node (lf 1187857) (lf 13893197963) (lf 136905641107641) (lf 1187857)) (node (lf 15637749927) (lf 1777753) (lf 8657969217) (lf 15637749927)) (node (lf 8855301943827497320616) (lf 1892455) (lf 704547) (lf 8855301943827497320616)) (node (lf 139100905971869) (lf 16175194319) (lf 13825130574) (lf 139100905971869))) (node (node (lf 102814874558603) (lf 114912858300615) (lf 16980598971) (lf 102814874558603)) (node (lf 11745452171) (lf 4501428942933745877018) (lf 105562780467216) (lf 11745452171)) (node (lf 16443154581) (lf 66528037642313) (lf 105564793733166) (lf 16443154581)) (node (lf 12953551032) (lf 1085498367919587504) (lf 16912449622) (lf 12953551032)))) (node (node (node (lf 13423149193) (lf 1630279) (lf 68727597867093) (lf 16912449637)) (node (lf 35736342700049) (lf 132506252353741) (lf 1139548161054703804) (lf 35736342700049)) (node (lf 97318524477583) (lf 6510338135) (lf 15033171992) (lf 97318524477583)) (node (lf 4501284810151336230938) (lf 16040878251) (lf 15369453626) (lf 4501284810151336230938))) (node (node (lf 43433863553039) (lf 15638077641) (lf 8121147495) (lf 43433863553039)) (node (lf 1876141) (lf 14564368595) (lf 778303) (lf 1876141)) (node (lf 132503030849705) (lf 15101264080) (lf 15369207836) (lf 132503030849705)) (node (lf 106115557187757) (lf 139104396091597) (lf 138551351017536) (lf 106115557187757))) (node (node (lf 936845489248256136) (lf 15906480331) (lf 136905573990584) (lf 936845489248256136)) (node (lf 12416524425) (lf 53332287348761) (lf 3326245) (lf 12416524425)) (node (lf 12550840499) (lf 4353927054535982366758) (lf 15033720928) (lf 12550840499)) (node (lf 9298023808193998979228) (lf 1958063) (lf 126457662455886) (lf 9298023808193998979228))) (node (node (lf 121506572230797) (lf 1071971074416656526) (lf 2072701) (lf 121506572230797)) (node (lf 11879686315) (lf 53332555817037) (lf 9664413712) (lf 11879686315)) (node (lf 1466535) (lf 132506789404841) (lf 11677646894) (lf 1466535)) (node (lf 680003) (lf 1990771) (lf 16107044954) (lf 680003)))) (node (node (node (lf 10403029131) (lf 47834057990151) (lf 136905641320661) (lf 136354877866086)) (node (lf 1368227) (lf 123709085524113) (lf 1056891) (lf 1368227)) (node (lf 1071953480082866342) (lf 6376054863) (lf 16241279000) (lf 1071953480082866342)) (node (lf 138001394393267) (lf 1071986468854513834) (lf 136351925076026) (lf 138001394393267))) (node (node (lf 11745239183) (lf 15638012041) (lf 7986798679) (lf 11745239183)) (node (lf 11745435815) (lf 16443449557) (lf 8658067577) (lf 11745435815)) (node (lf 106114751766673) (lf 8929260084949279064226) (lf 136349911810076) (lf 106114751766673)) (node (lf 139100906021045) (lf 7584211047) (lf 1597530) (lf 139100906021045))) (node (node (lf 396347555681869844) (lf 15906611405) (lf 8389615731) (lf 396347555681869844)) (node (lf 1400875) (lf 136904298930389) (lf 3285391) (lf 1400875)) (node (lf 7852204085) (lf 128108608413863) (lf 16107462768) (lf 7852204085)) (node (lf 1581121) (lf 1974385) (lf 138552290541646) (lf 1581121))) (node (node (lf 990878240020267148) (lf 53331750412361) (lf 4722929499900524331068) (lf 990878240020267148)) (node (lf 12685025453) (lf 68725987057693) (lf 133050571571216) (lf 12685025453)) (node (lf 66524279021593) (lf 136905372803241) (lf 15369355310) (lf 66524279021593)) (node (lf 1859779) (lf 4501537042520552914994) (lf 15033213024) (lf 1859779))))) (node (node (node (node (lf 1335435) (lf 1679561) (lf 1126034063570518226) (lf 136354475212896)) (node (lf 1261710) (lf 123709085573325) (lf 139105067180221) (lf 1261710)) (node (lf 1433647) (lf 139103322218653) (lf 11677319192) (lf 1433647)) (node (lf 16711622825) (lf 9150634525732254580904) (lf 138550143057966) (lf 16711622825))) (node (node (lf 13624369291) (lf 1646665) (lf 139104933028021) (lf 136355683172466)) (node (lf 1384611) (lf 1728595) (lf 1007735) (lf 1384611)) (node (lf 35737416622097) (lf 4722803383716721328160) (lf 102265050841116) (lf 35737416622097)) (node (lf 1126002723126591642) (lf 68727060930637) (lf 12885639232) (lf 1126002723126591642))) (node (node (lf 113811198697611) (lf 13893214411) (lf 4722911483302723125304) (lf 113811198697611)) (node (lf 11879653543) (lf 531476438982516818) (lf 8658034785) (lf 11879653543)) (node (lf 132503030800529) (lf 1908965) (lf 12886237248) (lf 132503030800529)) (node (lf 106115557073053) (lf 7449731119) (lf 16241942642) (lf 106115557073053))) (node (node (lf 50031738707987) (lf 4058707078566841499662) (lf 8255135803) (lf 50031738707987)) (node (lf 12550774955) (lf 67626206978131) (lf 10939924496) (lf 12550774955)) (node (lf 16443187381) (lf 1071983720075411622) (lf 16912449571) (lf 16443187381)) (node (lf 106115557171377) (lf 132507057660081) (lf 16107044950) (lf 106115557171377)))) (node (node (node (lf 40133852274697) (lf 1876173) (lf 1126033512673722546) (lf 16242221170)) (node (lf 35736342732817) (lf 132506252353743) (lf 139104664395965) (lf 35736342732817)) (node (lf 97318524510375) (lf 1008927826794610844) (lf 13825064984) (lf 97318524510375)) (node (lf 1531963) (lf 16846266595) (lf 12482953274) (lf 1531963))) (node (node (lf 918828891648401546) (lf 15638012103) (lf 9298262528114529304756) (lf 918828891648401546)) (node (lf 1482921) (lf 14228807874) (lf 974943) (lf 1482921)) (node (lf 106114751783085) (lf 123709823844560) (lf 10469687324) (lf 106114751783085)) (node (lf 68723570860061) (lf 16175177901) (lf 131954281152576) (lf 68723570860061))) (node (node (lf 792713258540826760) (lf 927853687049044106) (lf 136904835801273) (lf 792713258540826760)) (node (lf 12416589993) (lf 66526426882133) (lf 8657838145) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 65427854647335) (lf 1335382) (lf 8855234388183685070992)) (node (lf 139100905906333) (lf 16175194287) (lf 13825163342) (lf 139100905906333))) (node (node (lf 12550627467) (lf 114912858300559) (lf 2056435) (lf 12550627467)) (node (lf 12550758539) (lf 4501428942933745811482) (lf 13087408144) (lf 12550758539)) (node (lf 12416606375) (lf 66528037642281) (lf 11677491246) (lf 12416606375)) (node (lf 12953551024) (lf 1085498367919390896) (lf 15033172058) (lf 12953551024)))) (node (node (node (lf 1138699) (lf 47834058006599) (lf 68727597867061) (lf 16913309820)) (node (lf 53328528744465) (lf 123709085556881) (lf 1139548161054572732) (lf 53328528744465)) (node (lf 131403519221927) (lf 6510338127) (lf 1875992) (lf 131403519221927)) (node (lf 4501284810151336165402) (lf 16846184619) (lf 126456320278586) (lf 4501284810151336165402))) (node (node (lf 9731956875) (lf 14027399305) (lf 8121147479) (lf 9731956875)) (node (lf 1876149) (lf 14832804051) (lf 4722915986902753198142) (lf 1876149)) (node (lf 106114751783057) (lf 123709823844560) (lf 126454307012636) (lf 106114751783057)) (node (lf 106115557187741) (lf 139104396091565) (lf 13826023502) (lf 106115557187741))) (node (node (lf 936845489248239752) (lf 14832771277) (lf 136904768684216) (lf 936845489248239752)) (node (lf 15637881001) (lf 48934106505241) (lf 3178821) (lf 15637881001)) (node (lf 16308936883) (lf 131407277777123) (lf 1876131) (lf 16308936883)) (node (lf 4362592315) (lf 16040911055) (lf 131955220676686) (lf 4362592315))) (node (node (lf 121508719730843) (lf 1071971074416623758) (lf 4722929499901061333084) (lf 121508719730843)) (node (lf 12684992683) (lf 68725987057755) (lf 123154966773776) (lf 12684992683)) (node (lf 12349489318) (lf 136904835915977) (lf 11677679662) (lf 12349489318)) (node (lf 1630403) (lf 65428794531891) (lf 16241279066) (lf 1630403)))) (node (node (node (lf 10403045515) (lf 56630687883271) (lf 136905641320629) (lf 138553901154406)) (node (lf 1400995) (lf 132506252353681) (lf 1056887) (lf 1400995)) (node (lf 1071953480082866318) (lf 1843297) (lf 16643981336) (lf 1071953480082866318)) (node (lf 846779546229620890) (lf 1126030764565676202) (lf 138550948364346) (lf 846779546229620890))) (node (node (lf 13892722831) (lf 8560262142083443769480) (lf 2039929) (lf 13892722831)) (node (lf 127005338443943) (lf 14564368533) (lf 8658067569) (lf 127005338443943)) (node (lf 132504104607917) (lf 860261) (lf 138548935098396) (lf 132504104607917)) (node (lf 139100906021037) (lf 7584211023) (lf 15033983072) (lf 139100906021037))) (node (node (lf 396347555681869832) (lf 14832738445) (lf 8389615707) (lf 396347555681869832)) (node (lf 102816082665643) (lf 136904298930377) (lf 3277173) (lf 102816082665643)) (node (lf 12416622771) (lf 1071984270166999238) (lf 16241279011) (lf 12416622771)) (node (lf 4722659250934311747632) (lf 62129856716849) (lf 737366) (lf 4722659250934311747632))) (node (node (lf 990895282651873428) (lf 62128917192783) (lf 139105067245805) (lf 990895282651873428)) (node (lf 11879686285) (lf 139103322218709) (lf 136349106503696) (lf 11879686285)) (node (lf 12953526453) (lf 132506789159081) (lf 126455514972206) (lf 12953526453)) (node (lf 11953940565911115726914) (lf 138005152948403) (lf 15369764960) (lf 11953940565911115726914))))) (node (node (node (node (lf 1597579) (lf 1745097) (lf 1126034063570518194) (lf 138553498501216)) (node (lf 18143888220177) (lf 132505178595533) (lf 139105067049149) (lf 18143888220177)) (node (lf 61026184060971) (lf 139103053717661) (lf 12482723864) (lf 61026184060971)) (node (lf 136902151184565) (lf 9150666052578913616040) (lf 105565599039546) (lf 136902151184565))) (node (node (lf 13624500363) (lf 5436416071) (lf 136905641074869) (lf 138554706460786)) (node (lf 1417379) (lf 50033618231379) (lf 1007727) (lf 1417379)) (node (lf 62126769446959) (lf 4722803383716452892704) (lf 105563585773596) (lf 62126769446959)) (node (lf 1548349) (lf 68727060930605) (lf 123158187999296) (lf 1548349))) (node (node (lf 13892968591) (lf 113813212455051) (lf 136905641238745) (lf 13892968591)) (node (lf 12416524455) (lf 531476438982516806) (lf 8658034753) (lf 12416524455)) (node (lf 132504104607889) (lf 1941733) (lf 1597603) (lf 132504104607889)) (node (lf 139101174472877) (lf 1974511) (lf 16644595832) (lf 139101174472877))) (node (node (lf 10537361547) (lf 4058707078566841466894) (lf 16980599027) (lf 10537361547)) (node (lf 102816082649227) (lf 51133398278171) (lf 95667175669776) (lf 102816082649227)) (node (lf 12685058197) (lf 1908841) (lf 16912769148) (lf 12685058197)) (node (lf 106115490054320) (lf 132506789224625) (lf 16241279062) (lf 106115490054320)))) (node (node (node (lf 11275468937) (lf 1876181) (lf 2007157) (lf 16643981413)) (node (lf 53328528777233) (lf 123709085573265) (lf 139104127525053) (lf 53328528777233)) (node (lf 97318524510351) (lf 1135028616360984732) (lf 704536) (lf 97318524510351)) (node (lf 33539064487963) (lf 16846266571) (lf 12482986042) (lf 33539064487963))) (node (node (lf 918828892453707914) (lf 13490512009) (lf 9298276040562678857908) (lf 918828892453707914)) (node (lf 1876137) (lf 1744981) (lf 974911) (lf 1876137)) (node (lf 132503030849709) (lf 15101296856) (lf 10469720092) (lf 132503030849709)) (node (lf 68723839311901) (lf 16980484301) (lf 133053792796736) (lf 68723839311901))) (node (node (lf 936828446616682632) (lf 14027432139) (lf 136905574121688) (lf 936828446616682632)) (node (lf 11879653513) (lf 48934106603545) (lf 3162371) (lf 11879653513)) (node (lf 8855301943827363070096) (lf 4353927054535982596166) (lf 1335386) (lf 8855301943827363070096)) (node (lf 7084401006900703232156) (lf 1958119) (lf 123159127523406) (lf 7084401006900703232156))) (node (node (lf 102265051635850) (lf 1071971074416656582) (lf 16846315707) (lf 102265051635850)) (node (lf 6862972516324592599178) (lf 1810525) (lf 113259361976336) (lf 6862972516324592599178)) (node (lf 1515699) (lf 136905372803303) (lf 13087653934) (lf 1515699)) (node (lf 12953518256) (lf 1085498367650955440) (lf 1876058) (lf 12953518256)))) (node (node (node (lf 2885804043) (lf 56630151028807) (lf 112434676543674628493180980) (lf 131956831289446)) (node (lf 53330676293657) (lf 132505178579089) (lf 1139548160517701820) (lf 53330676293657)) (node (lf 131403519221903) (lf 6376087639) (lf 15435874328) (lf 131403519221903)) (node (lf 103916399648939) (lf 1126030764565872842) (lf 131953878499386) (lf 103916399648939))) (node (node (lf 96216999387275) (lf 15638143177) (lf 7986896999) (lf 96216999387275)) (node (lf 1026919682631073954) (lf 16443416787) (lf 2056431) (lf 1026919682631073954)) (node (lf 132504104607919) (lf 1859683) (lf 131951865233436) (lf 132504104607919)) (node (lf 139101174472891) (lf 9298240007367613317292) (lf 704579) (lf 139101174472891))) (node (node (lf 29139004497941) (lf 15906513101) (lf 1121530463204868280) (lf 29139004497941)) (node (lf 15637749897) (lf 66526426882073) (lf 3260741) (lf 15637749897)) (node (lf 16308986035) (lf 128108608643239) (lf 15435874339) (lf 16308986035)) (node (lf 4362592303) (lf 16040911023) (lf 133054732320846) (lf 4362592303))) (node (node (lf 121508719730829) (lf 1071970524325265550) (lf 4722929499901061333052) (lf 121508719730829)) (node (lf 11611234445) (lf 53332555816989) (lf 15369109520) (lf 11611234445)) (node (lf 1515577) (lf 136904835915945) (lf 123156980039726) (lf 1515577)) (node (lf 1663171) (lf 64329148555347) (lf 16643981402) (lf 1663171)))) (node (node (node (lf 11476787339) (lf 113263121064130) (lf 139104664576213) (lf 133057014022256)) (node (lf 1466531) (lf 8265082710607389065360) (lf 1056879) (lf 1466531)) (node (lf 1071953480082833550) (lf 4722803383716721393744) (lf 16912449560) (lf 1071953480082833550)) (node (lf 1126003273486450858) (lf 1126029664382959786) (lf 13087801408) (lf 1126003273486450858))) (node (node (lf 113811198713999) (lf 1663051) (lf 4722911483303528562776) (lf 113811198713999)) (node (lf 15503532199) (lf 16443482325) (lf 8658067553) (lf 15503532199)) (node (lf 132503030833297) (lf 893029) (lf 11677319203) (lf 132503030833297)) (node (lf 139100906021021) (lf 7584210991) (lf 1876163) (lf 139100906021021))) (node (node (lf 1269787) (lf 1695823) (lf 8389615675) (lf 1269787)) (node (lf 96218878664843) (lf 123159866671304) (lf 3187075) (lf 96218878664843)) (node (lf 12685058227) (lf 1071984270166999206) (lf 16241680498) (lf 12685058227)) (node (lf 4722659250934311747616) (lf 132507192074449) (lf 15033172054) (lf 4722659250934311747616))) (node (node (lf 990895282651873420) (lf 53331750412305) (lf 139105067245789) (lf 990895282651873420)) (node (lf 15906250925) (lf 123709890928797) (lf 138548129792016) (lf 15906250925)) (node (lf 16711622837) (lf 136904835670185) (lf 131953073193006) (lf 16711622837)) (node (lf 1646787) (lf 134706483716307) (lf 126458870415456) (lf 1646787))))) (node (node (node (node (lf 13020446858) (lf 1876169) (lf 1126034063570387122) (lf 15436914790)) (node (lf 35736342732825) (lf 123709085573321) (lf 139104664527069) (lf 35736342732825)) (node (lf 4058562945784431853582) (lf 139103053652125) (lf 12885426200) (lf 4058562945784431853582)) (node (lf 136902151184553) (lf 16040960227) (lf 13087752250) (lf 136902151184553))) (node (node (lf 86321394720907) (lf 14027399367) (lf 9298276040563618513076) (lf 138555109113976)) (node (lf 1482915) (lf 63228026216531) (lf 1007711) (lf 1482915)) (node (lf 62125695688721) (lf 4722803382616941264928) (lf 13087506460) (lf 62125695688721)) (node (lf 35738222026781) (lf 16980517101) (lf 15369502784) (lf 35738222026781))) (node (node (lf 927837190414786698) (lf 13758980235) (lf 136905641238713) (lf 927837190414786698)) (node (lf 11342766217) (lf 531476438915366982) (lf 8657969249) (lf 11342766217)) (node (lf 7084346957107568115856) (lf 2007269) (lf 13825761358) (lf 7084346957107568115856)) (node (lf 139101174472861) (lf 16175194343) (lf 16913031292) (lf 139101174472861))) (node (node (lf 12550643867) (lf 4058707078016750108686) (lf 2072827) (lf 12550643867)) (node (lf 12550791339) (lf 4501428942933745877066) (lf 102264245534736) (lf 12550791339)) (node (lf 16443220149) (lf 66528037642343) (lf 102266258800686) (lf 16443220149)) (node (lf 106115490054320) (lf 1085498367919587536) (lf 16643981398) (lf 106115490054320)))) (node (node (node (lf 13422952585) (lf 1026937276964864194) (lf 68727597867123) (lf 16644874360)) (node (lf 53330676293661) (lf 132505178595473) (lf 1139548161054703836) (lf 53330676293661)) (node (lf 131403519221931) (lf 6510338139) (lf 737304) (lf 131403519221931)) (node (lf 4501284810151336230954) (lf 15906463915) (lf 123157785346106) (lf 4501284810151336230954))) (node (node (lf 1171471) (lf 14564335817) (lf 8121147507) (lf 1171471)) (node (lf 1482925) (lf 7852433491) (lf 909375) (lf 1482925)) (node (lf 106114751783081) (lf 15101296848) (lf 123155772080156) (lf 106114751783081)) (node (lf 106115557187765) (lf 16980484269) (lf 136352327729216) (lf 106115557187765))) (node (node (lf 936845489248256140) (lf 14832738507) (lf 136905574121656) (lf 936845489248256140)) (node (lf 15637815465) (lf 66526963769431) (lf 3350935) (lf 15637815465)) (node (lf 1466419) (lf 4353927054535982596134) (lf 15033172003) (lf 1466419)) (node (lf 9298010295745849426076) (lf 1958095) (lf 15369617486) (lf 9298010295745849426076))) (node (node (lf 1286173) (lf 936862535504150670) (lf 2056379) (lf 1286173)) (node (lf 1417261) (lf 53332555817045) (lf 9664380944) (lf 1417261)) (node (lf 1515687) (lf 132506789404873) (lf 113261375242286) (lf 1515687)) (node (lf 614467) (lf 1085497268139327664) (lf 15435874394) (lf 614467)))) (node (node (node (lf 9597722763) (lf 56630687948871) (lf 139104933028083) (lf 133056342933606)) (node (lf 53330676293649) (lf 132506252353737) (lf 1139544861982818492) (lf 53330676293649)) (node (lf 792729753094504590) (lf 6376087631) (lf 16107044888) (lf 792729753094504590)) (node (lf 103916399648923) (lf 1126030764565872810) (lf 133053390143546) (lf 103916399648923))) (node (node (lf 113809185431691) (lf 14564270217) (lf 7986896983) (lf 113809185431691)) (node (lf 1368103) (lf 14832836821) (lf 2048238) (lf 1368103)) (node (lf 132503030849681) (lf 16309346531) (lf 133051376877596) (lf 132503030849681)) (node (lf 103916399665309) (lf 1957999) (lf 1597526) (lf 103916399665309))) (node (node (lf 14228553877) (lf 14027432077) (lf 2056315) (lf 14228553877)) (node (lf 8560118009301034123400) (lf 66526963769369) (lf 3342661) (lf 8560118009301034123400)) (node (lf 1089973376486105250) (lf 131407277777063) (lf 15436374118) (lf 1089973376486105250)) (node (lf 4228341807) (lf 16040714415) (lf 136353267253326) (lf 4228341807))) (node (node (lf 846763051944411276) (lf 1712209) (lf 4722929499901061201980) (lf 846763051944411276)) (node (lf 15906218155) (lf 68725718605853) (lf 131951059927056) (lf 15906218155)) (node (lf 66524816023577) (lf 136905372803273) (lf 11677769774) (lf 66524816023577)) (node (lf 1728707) (lf 4501537042520553046098) (lf 16912449626) (lf 1728707)))) (node (node (node (lf 13624270987) (lf 126457260597442) (lf 139104664576181) (lf 136355548954736)) (node (lf 1859747) (lf 8855378520966094717072) (lf 1056863) (lf 1859747)) (node (lf 1071952929991475342) (lf 3579091739248066953248) (lf 10940022812) (lf 1071952929991475342)) (node (lf 1126003273486450842) (lf 1126030763894587562) (lf 113262583201856) (lf 1126003273486450842))) (node (node (lf 11745222795) (lf 50033081294923) (lf 4722911483303528562744) (lf 11745222795)) (node (lf 15503581351) (lf 14832803989) (lf 8658067521) (lf 15503581351)) (node (lf 106114751733905) (lf 958565) (lf 11678277678) (lf 106114751733905)) (node (lf 106115557138589) (lf 7449927759) (lf 15436636262) (lf 106115557138589))) (node (node (lf 50029725442067) (lf 44535523139655) (lf 8255332443) (lf 50029725442067)) (node (lf 11745468587) (lf 136354006204616) (lf 9663873040) (lf 11745468587)) (node (lf 16443154611) (lf 1044962122311188646) (lf 16643981347) (lf 16443154611)) (node (lf 4722659250934311682080) (lf 132507057856721) (lf 1876054) (lf 4722659250934311682080))) (node (node (lf 990895282651824268) (lf 62127843434513) (lf 139105067245757) (lf 990895282651824268)) (node (lf 12684992653) (lf 139103322218701) (lf 10469212184) (lf 12684992653)) (node (lf 12953526441) (lf 9150666052579048063176) (lf 133052584837166) (lf 12953526441)) (node (lf 1679555) (lf 134706483716275) (lf 131956428636256) (lf 1679555))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x18a627981270ae9 0x49e09381290ad1 0x49c272812509d1 0xeec1898260824f) (w 0xeec2e8462b84f6 0x8bc107462d8772 0x18c6218834c8c5f 0x18ce30a83bd0af5)) (q (w 0x18cc1dc83c10af9 0x18d609181e08c67 0x18de2fe83670c05 0xd6a31cc12903c1) (w 0x10c421e463b866e 0xee4259463d86ce 0xe52320c4310c7f 0xe12321c1f503f2))) (q (q (w 0x93431746458192 0x83a324c2730c8f 0x39c08f464b848a 0x193e09281e08c9b) (w 0x19462f882f50a69 0x10f2329c1a70a69 0x24c192465586ca 0x75c2b446578502)) (q (w 0x10c421985e08cb3 0xc3c18885da8cb7 0x186421c85e68cbb 0xc542f5465f8cb6) (w 0x15c232ec65d0bba 0x9d2330c5810866 0x74c2b346498c92 0xd641c1466383aa)))) (q (q (q (w 0x6a40ed46658456 0x19a60b1842c8ccf 0x110a335c36706a1 0x10c425c866d86ce) (w 0x3cc07b84908cdf 0x19ce1d383e68ce3 0xcc233ac0bf06b9 0x152c00346778516)) (q (w 0x74c0ef46798b6e 0x19f60a081ec8cf7 0x1fa33fc2970661 0x166a340c303038e) (w 0x1812341c58d08b6 0x15340034685897e 0xc542f4454d8b72 0x171c00346878bee))) (q (q (w 0x150c00346898aca 0x16ec00345438b3a 0x150400345518aa2 0x1a2e03285418b0e) (w 0x7a40f680f9039d 0x7ec26784d68d1b 0xa1c10744cf89a2 0xcb419882ff05f6)) (q (w 0x135e141832e89a3 0x1a3e17f82fb041d 0x172a348c0fd03d5 0x176a349c573008a) (w 0x172a34ac3170632 0x12da34bc54d0082 0xf5c2b4469987ae 0xa0c107469b8b3e))))) (q (q (q (q (w 0x177c18a85ec8d3b 0x154e2a980068d3f 0x1a861a28347091d 0x7aa351c0dd0235) (w 0x1a9e0e286a58256 0x2d2354c0410105 0x15942c186ab8256 0x11408d46ad8c26)) (q (w 0x1ac622c84768d5f 0x1ab6356812f0b05 0x152e2ef854b0169 0x159630985650169) (w 0x5ac003801b023d 0x1ace06d81a1033a 0x114235ac03f0105 0x4bc35546b7882e))) (q (q (w 0x20c00e81a28d57 0x1aee02085428d73 0x1af6020803f0add 0x167a35fc06b0a99) (w 0x10dc2d646bb8d76 0x105c20246c18b42 0x1b1619b83968d87 0x1b1e25f84b90b5d)) (q (w 0x1882364c2a705d1 0x1882365c5d90516 0x1132366c583026a 0x13242d746cf882e) (w 0xa4419746d18982 0x16c42d5820f0d1e 0x1782369c59d0b4e 0x180a36ac5e306da)))) (q (q (q (w 0x180a36bc4bd0972 0x15f236cc4c1098e 0x7aa36dc57b06da 0x1b7e0e286dd8276) (w 0x1b8604c809d02e5 0x83a371c1f3043d 0xcbc13681f5049e 0x1b9e0ae81728dcb)) (q (w 0x1ba637086ab0226 0x1bae2df83b90b81 0x1b8405f86e70d55 0x1b8605f811e8d57) (w 0x1b9e0d481a70a75 0x14ca376c4590965 0x165a377c593034e 0x16b2378c537034e))) (q (q (w 0x160a379c5a3054e 0x167a37ac521035a 0x7e41b146f78786 0x11ac37946f983e6) (w 0x14fc2b680068de7 0x17241df85e08df7 0x16cc2a380068dfb 0xd041a384028a8f)) (q (w 0x30604c80c08dff 0xfac1f482310705 0x57c1fd81568e03 0x10e421a85e487f7) (w 0x17fc261861e8e07 0x5440ce46d98db2 0xd1c2274705835e 0x8d41f647078686)))))) (q (q (q (q (q (w 0xb3c2c04709845e 0xbdc2f5470b8ae2 0xe6a386c52f0c0a 0xed2387c0f30202) (w 0x1102388c34504aa 0x3c40a64713881e 0x1c5e16a84408e2b 0x73a38cc0cb028d)) (q (w 0x1374266471b82c2 0x13760d586b0899b 0x9d413882270dc5 0x1c7e09081de8e3b) (w 0x83a390c1cf03cd 0x6ac23b47238512 0x27c1a083388e4b 0x1c9e1d383968673))) (q (q (w 0x46a394c1a703b9 0xe9c247472b81ce 0x1cbe01781068e5b 0x1cc6010801d0105) (w 0x46a399c2b90851 0xf9a39ac0f301f2 0xa04193436f86de 0x1cde0d281de864f)) (q (w 0x125239cc3a107cd 0x103c2ec473b857a 0x1cfe145832a8e7b 0x14a3a0c0450df5) (w 0x127c31c4743846e 0x6d424946398962 0x15f409184f68e8b 0x1d2616a84428e8f)))) (q (q (q (w 0x1d1e08181250e8d 0x149221fc40d087d 0x84041474b8356 0x1d3e15b820e8e9b) (w 0x1d4602283d704e1 0xf9c1f580cf0705 0x1d5615c820e8ea7 0xfda3abc2db041d)) (q (w 0xacc1074759881e 0x114c0b1842a8eb7 0x34c1c0475d889a 0x114a3afc44d08a2) (w 0x1d3408f4761819e 0x1a76143869c8ec7 0x1d96146803b04dd 0x1a4638881010d21))) (q (q (w 0x1d9e1eb804504e9 0x1da61e4828b04d9 0x19e23b5c46f0729 0x1a3b6c54d062a) (w 0x1102280c5090a02 0x5840f5476f881a 0x44026477183da 0x1dce019804f027e)) (q (w 0x7ec00084cd09a5 0x13360ae81e88003 0x134e24581670859 0x1dd60da81b30619) (w 0x1a3bbc2b30659 0xa5c10740a38146 0x11341a3875c8ef3 0x1df601980828ef7))))) (q (q (q (q (w 0x1dfe19882530659 0x1e06101820905be 0x1a542e583150b91 0xcb23c2c3cf0f07) (w 0x68a323c32f0c8e 0x1e2625a878782aa 0x2d40e7817f03d1 0x28626780a08f17)) (q (w 0x7b4267c0f903d1 0x1e3e20684768f1b 0x1e46197822f0659 0x52a3c9c2b9091d) (w 0x113c3cac78d019e 0xc642b8479783da 0xc542c647998ade 0xc542b9479b8b16))) (q (q (w 0xbdc23c479d8ae2 0x178c18a85f08f3f 0x122c0b381d08f43 0x12f426585b08f47) (w 0x1e9e114821c8f4b 0x7723d4c2810649 0xc823d5c4a90932 0x1eb6253849905a2)) (q (w 0x1ebe22680d308a1 0x1b123d8c4630be1 0x55420546c5879a 0xa4c19747b388da) (w 0x1ede21784b28f6b 0x1ee618784bd0965 0x23ddc4630d91 0x772120c23f0482)))) (q (q (q (w 0x132425947bd898a 0x1f06206843c8f7f 0x5041f447c386ca 0x8b611680108f8b) (w 0x23e3c36d07d9 0x1d5a000c2a9054a 0xa443bc42a585b2 0xd9c16b84428553)) (q (w 0x1de623684b68eaf 0x14a3e4c465091d 0x6c13847cb8022 0xf0c25947cd8046) (w 0x1f460bb84428f9f 0x9ca3e9c4310965 0x55420247d58076 0x1f6622d85728faf))) (q (q (w 0x1f6e10b82d50589 0x2d23eec3a70b05 0x1d7c0ad87df8756 0x15f23f0c4510f5e) (w 0x1f7626084b90fba 0x1e1a3f1c45b0b05 0xc823c3c46b01d6 0x30c06047e585e6)) (q (w 0x1fa60e381e88fcf 0x11ca3f5c2170589 0xbe419047ed85e6 0x1fc61df84b28fdf) (w 0x6f429047f38af6 0x1fd617982f50b06 0x103420e87ed0b05 0x7a23f1c41d0fc6))))))) (q (q (q (q (q (q (w 0x117425947ed8366 0x1fe631e857c8fef 0xf3c3fdc46b096d 0x1ffe1e784b68ffb) (w 0x15f431983670c61 0x1ebc3ef875e9003 0x2006400857a8fbf 0x1132401c2770645)) (q (w 0xbcc18e480587be 0xe1c25b48078b06 0x1f82405c4031013 0xd323f0c57505b2) (w 0x11ac405480d86ce 0xcb23f1c3a10fc6 0x202c15c880f857a 0x15cc3f1857508d6))) (q (q (w 0x202e21c84b28fc7 0x6423fcc7f90af5 0x15ba408c1ab00c2 0xc72409c801042e) (w 0x15e43af481584ee 0x20660ba81ec902f 0xcb240dc0d303d9 0xa942ba481d8592)) (q (w 0x15e42be875f098e 0x12f43f0481f8ada 0xcdc40f83a70b06 0x160420c8403080e) (w 0x14fc10487e30fba 0x11ca3eec46b0af2 0x11ac20187e1881a 0x9b23f1c5830976)))) (q (q (q (w 0xb2418e421f843e 0x11ac40487e29043 0x116c1d4857d0742 0x83c1d6858305e6) (w 0x1f8e2bc856d0fba 0x20862bc88210ebd 0x9543f1832f0ae9 0x15e42b6820f04b2)) (q (w 0x3040b947dd8fba 0x1f763ee85728fc7 0x1c2c411c27b0639 0x131c2008820904b) (w 0x131c3f044018afa 0xe1c20084048fc3 0x15bc13d87e1096e 0x1f741d0846b0ffa))) (q (q (w 0x6a40c743878afa 0x116c1798386831f 0xe1e18783ad0b06 0x83c15882b50ebd) (w 0x1f742b68579070e 0x100610b82c0870f 0x10c42b8870b0585 0x1f7415183870b02)) (q (w 0xe1e2ba830f0af6 0x14fc228817d0fbd 0xc3c40a47df8af2 0x15ba3f0c2f3097a) (w 0x1c2c3f0821f0802 0xad42b884390fbe 0xea42c1820f0562 0x15e41c383c5074e))))) (q (q (q (q (w 0x15ec3ee82a30ada 0x205a1c3c575061e 0x1f7e3ee82b50562 0x10042b78249000d) (w 0xa8c29f87df0e16 0x83c2b88439061e 0x1f742bc856d04a2 0xbcc17347df8af6)) (q (w 0x1f7c1d3858308b6 0xa8c1878387047a 0x87a1c3c5750fba 0xe1c2b947df879e) (w 0x96412a832a870f 0x95412c832e8fc3 0x8f41734817870e 0x1dde15887769043))) (q (q (w 0x15b42bc8817041e 0x12da1c3c3870fba 0x208c2b747dd878a 0xf343fd481785e6) (w 0x114a1c3c387104f 0x20a61ba835d018a 0xd6a415c0bd06b9 0x19141b1482d843a)) (q (w 0xdb4226464586b6 0x20c6176831c905f 0x201c419c4170f91 0x15d43478832900f) (w 0x15e425d84c70b06 0x25c27248358ada 0x9ec188831c906f 0x1a74121821e9073)))) (q (q (q (w 0x12ca41dc20f079e 0x3241c0483d8c66 0x140a420c453107f 0x15bc41c884385a2) (w 0xe1c2be88350ffa 0x21162b982f30ae2 0xe1c2be88351079 0x20f622d857b0872)) (q (w 0xe440d1806b000d 0x211e23587b302aa 0x212620d8153080d 0x15a40c0878d0f15) (w 0x15e429f88470cc6 0x11ac25b88490ada 0x1e3a3c5c4710602 0x6040f48797034a))) (q (q (w 0x211c14986630ad2 0x12dc2b6853f065e 0x15f441a878b08d6 0x15c03c478b870e) (w 0xcbc12b800700ca 0x1e2c17682f70a42 0x2124107853f107a 0x15d441d879908d6)) (q (w 0x15c42bc856d108a 0x15ba29fc57308b6 0xb243ef85751072 0xbb4127825305fe) (w 0x160c20b88330ebe 0x15e42b6820f0a7e 0xe1c2be88350ae2 0x9ec260831c8a7f)))))) (q (q (q (q (q (w 0x1e3e17985728f17 0x100c205815f0859 0x90c40a87de8f2f 0x1c2c179878b0ade) (w 0xc542c084c10ada 0x85c318478b8ae2 0x1e2c2ba883b0ade 0xd9c319856d041e)) (q (w 0xcd42bd857d0b02 0x11ac29f84710f2e 0x18c62b985710af2 0x11ac19a87c10805) (w 0x15ec1b384310982 0x15bc10b88010afa 0x16042bd870b0ffe 0x10f23c5c46b0ae2))) (q (q (w 0x1e661b384310982 0x1f24206881d0b02 0x160c3c585750d1e 0x15b42bd83870c62) (w 0x14fe2be853f0af2 0x1fea318c80b0ae1 0x14fe29f878b878a 0xc823e0c4c30639)) (q (w 0xadc40348018592 0x207c3af827b0592 0xf3c1e2856f0afa 0x106410483870af2) (w 0x201e2ba879d0ff6 0x201c15287dd0ebd 0x1064104856d0af2 0x201e2b9846b0a7e)))) (q (q (q (w 0x9dc2be83c50ea5 0xbcc38587c10c7a 0x16042bd83870af2 0x10742c1840d100e) (w 0x15d231ec5730a7e 0xaf415c863d065a 0x204a31ec79d0a7e 0xcd42bd83cf078a)) (q (w 0x15c425b846b0806 0x11ac31e88070b02 0x202e0aa86628c7b 0xc82150c03b0541) (w 0x941254813811a 0x1f2240ac397072a 0x160c2ba841d05f6 0x160a3e4c4b90986))) (q (q (w 0x207617682f3091e 0x1f2431e481f8f82 0xe1c29f88070b02 0xcbc15b83308a7f) (w 0x19c0d9819e8c7b 0x1d4c13b881e8f93 0x20b43858654900f 0x207e2c0856d0cc2)) (q (w 0x14fc41ac3cd096d 0xdb41f3453f88d6 0x20f625d84b29073 0x15b415587770a7d) (w 0x5dc3de47778a7e 0x211e0c98566908b 0xce2424c18108a1 0x31c008433983f2))))) (q (q (q (q (w 0x55e04e8156818f 0x10a2155c1f70555 0xd1c2154429868e 0x8860f982208857) (w 0x3b210ec1f30439 0x7d412540ed8136 0x19961a186648497 0x19a2213c347084d)) (q (w 0xd1c2164669868e 0xdfe1a1837e885b 0xe121c0c3430701 0xd141da43858686) (w 0xe0e1a18382876b 0x1d021fdc09d07f5 0xd1c39947418082 0x1e9e0f987a68e67))) (q (q (w 0x134a362c46b0d89 0xcfc20a44d3857a 0x1d8e01f8762882b 0x199a32bc4c70cad) (w 0x131c3d4466783a6 0x191e0fa86469097 0x1ee2355c1e30d55 0xc4416247b988b6)) (q (w 0x9060f78240909b 0x1f92427c4cb0641 0x7c400047e5861e 0x214618782e88003) (w 0x1d5a359c0a50d65 0xb3c3e047578986 0xc9e26383268f83 0x7ee26c84d503f5)))) (q (q (q (w 0x1a04cc099000d 0x27c00340a7814e 0x26e04d8006813f 0x1a04ec09d000d) (w 0x155c00340a5814a 0x13662ae800689ab 0x1a2abc559000d 0x1584003451f8a3e)) (q (w 0x1e27180068ab3 0x2d2001c0030169 0x16f42a940b58a8a 0x326064866489c7) (w 0x27a269c34709a5 0x16f405a409f83f2 0x15161e88762816b 0x136226ac5bf09a9))) (q (q (w 0x17042ab44d98b86 0x147e293851e8aa7 0x1a2abc5c50ab1 0x12fc333400789d6) (w 0x15660f186e889d7 0x1eea2aec4bd0fc9 0x10c43ab4561862a 0x199e18c87c08ccb)) (q (w 0x15a2374c21104d9 0x119425b47578302 0x1eee001809c8ec7 0xc0417480610a41) (w 0x1f9c0b947c185da 0x21560d4867a90a7 0x215e20282b50815 0x12da42cc3c7096d)))))))) (q (q (q (q (q (q (q (w 0x5dc0ee485b87a6 0x217e033819e90bb 0x194041801700f1 0x218e0e181ea90c3) (w 0x15a432c28b065d 0x219e03c807d02ca 0x1bea3dac3010f69 0xa8c20348698006)) (q (w 0xdb438f83ec90d7 0x21b60da84948e3f 0x15f43cc82d50a05 0x160c2b8840f0af6) (w 0x15b42bc820f05f6 0x16043ee87770afe 0x21c61e484b690df 0x21ba439c33507ed))) (q (q (w 0xadc3af486f906a 0x15b42bc820f057a 0x205243ac83510de 0xce4145880507ba) (w 0xaf42268777105e 0x15b42bc820f056e 0x83c15b88750662 0x21be437856d0af2)) (q (w 0x15e40c2818710d1 0x11e41d083ea90eb 0x1d5e331875690ef 0x159c43cc06105d1) (w 0xbb423782a708be 0x15cc17e85710a42 0x83c43787770afe 0x12ca437c56d0af2)))) (q (q (q (w 0xeac1f5487b88be 0xcb43ce886e90fb 0x21fe1dd84b290df 0x19b2440c09103c1) (w 0x15ea441c57b02ee 0xe9c40a48858802 0x10061538400910f 0x21fa444c40f0f31)) (q (w 0x12ca445c581085e 0x33c40d488d88c2 0x137617b84dc911f 0x15c4153842f0585) (w 0x15fc43782c90b02 0xe8c05048918eee 0x3e40a543a3874a 0x16021d2c1ed03d2))) (q (q (w 0x22442b948938f6e 0x6c40f548918f3a 0x21fc2be48958276 0x224416c886e912f) (w 0x21be2b68579041e 0x12ca448c3bf0af5 0xb641964899886e 0x22763bf886e9137)) (q (w 0x10a244fc1670929 0x1e0443748a182ce 0xea432a83e69147 0x125232ac40f085e) (w 0x119c450c48f1142 0x10741c3881c914b 0xc742b68579041e 0x10762be827b0afe))))) (q (q (q (q (w 0x15fc19b83cd103d 0xe523fcc5810ff2 0xf34247881f849e 0x10c42bd8387066e) (w 0x10743fc840d112e 0x15fc2b9856f0b02 0xa5441b867a883b 0x1fe61f483e70242)) (q (w 0x1fd40e580ed072d 0x207424a852107fa 0x201a41bc2ed05ea 0x16042bc833707fa) (w 0x201e1e2853f070e 0xe5412388371041 0xf141518807102a 0x15cc2b683870a7e))) (q (q (w 0x21a2123c5830afe 0xdc43fc48078af2 0x72c2b38569100e 0x107c0d287f5038e) (w 0xf1c1d8881d092a 0x1fe617a852105da 0x201a41bc08f109d 0x94c396486981f2)) (q (w 0xf1419b83fd0ea6 0x22a64108394914f 0x91e2c182470839 0x107617687f50929) (w 0x201a3fac8230af9 0xf9c3968371083e 0x93412780e30ea6 0x15b440a8395072e)))) (q (q (q (w 0x1d4e1e283870af2 0xff4453875b0e59 0x14fc20e87f50ea6 0x91c2318567070e) (w 0x15cc2b785790ada 0xc72123c57f0b06 0xff616082e704be 0x117c43f87dd0af9)) (q (w 0x1d4e2b78581085e 0x91a1fec2a707f9 0x91e2b985750ea6 0xc161828307041d) (w 0xcdc1e682a31151 0x1c2c12343078a7e 0x72424842478aea 0x10f4047840d0a42))) (q (q (w 0x5141b288070ad2 0xfac1f38143027a 0x9dc13e84e5078a 0x10bc2c18321063a) (w 0x1d6e15b87928ea7 0x91a3c9c0950a05 0x15ea123c58308ce 0xe9c3a94823906a)) (q (w 0x1ce23a9c58308ce 0x103c21e847306ca 0xc7413b842f0ea6 0x15f42c0870b078a) (w 0x5140f544739116 0x139429081c70e73 0x25404980890ad2 0x91c10288a48ea7)))))) (q (q (q (q (q (w 0xfc418d825d074e 0x11cc179858305da 0xfa2123c88b0afa 0x18ea239c3eb0462) (w 0x1e2c2bf463b879a 0x209612388250afa 0x222e23583370f2d 0xb12452c7eb0af5)) (q (w 0xcdc1ca48a78432 0x19ea455c3cd1153 0x56420a48ad8242 0x18aa20ac43d0886) (w 0x15ea315c2c105c2 0x85c2bf88af8c76 0x7ec26d841506ca 0x15dc31582110426))) (q (q (w 0xbbc17982f10ad6 0xf1c19b888683f7 0x9742b6857b0ff2 0x7ec2be857f08ca) (w 0x1604123870b0ae2 0xbbe41282f30b06 0x125420e81a5108d 0x9e40008015074e)) (q (w 0xb94453826104ce 0xefc10b82c105c2 0x15c40fd857d05de 0xbb42c0853d0aee) (w 0xbcc2c1846505e2 0x1c2c123857f104a 0x7ee20f8404802b 0x140a00ac6610029)))) (q (q (q (w 0xf1433942478112 0x222c102853e84f3 0x542b942e18af2 0xd8c115835c802b) (w 0xb9613d83248457 0x682177c7890ef1 0xdec4344415836a 0x9e424a8473083e)) (q (w 0x9ec2be83a70e5a 0xe9c20e866704ee 0xc721bdc573078a 0x15ec10b82c105c6) (w 0xdec2be827b106a 0x159c25184570a7e 0x160c22f857f08c6 0xb02171c57308b6))) (q (q (w 0x115c41a437b8946 0x85c2bd441d802a 0xb8c151837b083a 0x1c2c2b880150b02) (w 0xdee3ee87f485c7 0xbb400a870b08ae 0x93c40a401585c6 0x9e2171c3371152)) (q (w 0x68220ec22f046a 0x1952034c0eb00d2 0xf14148889d0592 0x542ba886f0b02) (w 0xcba20fc661112e 0x1e4420f44db8552 0x107e00a85750b06 0xfe4174818d08ed))))) (q (q (q (q (w 0x15cc153841f05da 0x15fc20786610ae2 0x6362b385810b06 0x1fcc10282ab05c1) (w 0x15d40c687770cc2 0x2164448418d802a 0x1984237857310f6 0x2212170c18d0afe)) (q (w 0xf143bc441f8546 0x198444b82e1031a 0x21ba0c6c5830fb2 0xb8619582970522) (w 0x19fa2b5c7911145 0x864120462b883a 0xb0c16382cb0433 0xa9c17482e700be))) (q (q (w 0x1604217853d0aee 0x15cc2b8845f0446 0xbb434783030a42 0x6342bc856d0ad6) (w 0x17e2bf80150aea 0x15d402f862b0eed 0x225c111c18d002a 0xb2e0aa81728483)) (q (w 0x7841a88175016e 0x13942b481270116 0x10fc248453d86ce 0x5d4065814b075e) (w 0x10fe3ba81eb03d2 0x10fc29e82170ae1 0x89c31d857b06ce 0x80c23282310532)))) (q (q (q (w 0x1e441818521040a 0x10fe2be83bb0eee 0x110a29ec8830af9 0x15a43ba81e902ea) (w 0x18ec2bd83670a7a 0xb2411482350a06 0x118c2b3843f0662 0x81410185810482)) (q (w 0x17c3bb87910ae6 0x15f40c680150aea 0x201a00ac6610446 0xbe4191405f8376) (w 0x88e0ba81dc831b 0x1c7a120c14503d9 0x9ec191443f9006 0x15ec21a87f08a7b))) (q (q (w 0x15de0c081e68ad7 0x18ae1ad82291059 0x20bc31dc2bd0eb9 0x94c317465586da) (w 0xddc3ae462f856e 0xea41f34661840a 0x19ce21584508ccf 0x113a38fc161100d)) (q (w 0x12523bac42302fa 0x124a3c4c3af0376 0xce23f8c4230372 0x8c43ae47f3879a) (w 0x210c1fe47f5840a 0x117c21b858305e6 0xff62ba857f0ae6 0x11423fcc87b0afd))))))) (q (q (q (q (q (q (w 0x59c215482582fa 0xff61fe8570908f 0x119c1d781cb0929 0x201c19a882890d3) (w 0x20a6206842307ee 0xdd443dc18308a5 0x221623388349107 0x32c22943fd87fa)) (q (w 0xe9c1e2837907d2 0x222e2118806910f 0x15aa3c9c7930ad1 0x15fc2b9845f07fa) (w 0x15ae17682e087fb 0x1dac2b387c105c1 0xce42b582e7047a 0x8241d4875d06da))) (q (q (w 0x15e41e2866110de 0xa9c00a83fd08be 0x21ba170c5730afe 0x225a2b5c2050412) (w 0x15fc21b845f05c2 0xeec36d42e18ae6 0xb842b846db877e 0x3cc19a839685c3)) (q (w 0x123c206882907ee 0x21bc34783ad092a 0xf3423385790ada 0xebc19a88148ebb) (w 0x1134206882907ee 0xf343ae820306e6 0xff422f825d0ada 0x10dc1708467002a)))) (q (q (q (w 0xb862b9857f054e 0xebc437837d100d 0x85c16343f7875a 0x10dc15382e10af6) (w 0xb862b8857f0ae6 0x7260e481cb100d 0x15c21fec46f096d 0x119c25b475d886e)) (q (w 0x205621a84008f83 0xa9c21b82c90585 0x15cc2bf82e10ae2 0xa9c21b82c285c3) (w 0x199e15486669053 0x22461c3846b060d 0x225e2bd84390ae1 0xf3431548919122))) (q (q (w 0xdea44ec56d066e 0xbcc17082c908d6 0xe1c183437b8ae6 0xbcc23584a306e6) (w 0x106c41243078b06 0xfac09e84e4904b 0x225a451c27704fa 0xc1e1708015060e)) (q (w 0x159c0aa80e30339 0x201c23b81a50352 0x11ac0c081830ad2 0x1134229840d0836) (w 0x5417983070946 0x15cc2c1837b05c2 0x207444843078aea 0x11ac2518235070e))))) (q (q (q (q (w 0xdec44e889686f7 0x20ca1bdc41704ba 0xf341b9838705c6 0x225c171c46b0ada) (w 0x15d412e837b089a 0xb841838573082e 0x6a421f4307802a 0x714047856886f7)) (q (w 0x5840e488070a42 0x15f43c582e08393 0xe1e183845b10fe 0xb8412e889d1149) (w 0x15ca21fc3070592 0x14fa1c3c583070e 0x97411a82e3083e 0xe1c21f85710592))) (q (q (w 0x15c41708015060e 0x10fe43a8792883f 0x128e1088217115d 0x20cc24881bd0615) (w 0xc8a29fc465082e 0x81429f83af087e 0x159c171875f0406 0x15d42bc857308c6)) (q (w 0xf6420b844d08a2 0x15d412e827b0966 0x105c22686db060e 0x541c382e1083e) (w 0xc1e1d9849085c7 0x17a0e4c43f0392 0x228c38f405f82c2 0xc8c1d383c50922)))) (q (q (q (w 0x15d4171857d0392 0x105c22887af08ca 0x54170841f070e 0x124c080871e8393) (w 0x11440e482ed1066 0xe1c20b84650f5e 0x72600a82e1083e 0x79a171c2ab0805)) (q (w 0x5543f143878362 0x10fe23582e0883f 0x10fc2b884391045 0x160c3ec83bb0966) (w 0x10fc33f857c887f 0x724170877705b6 0x1b6c318443f802a 0x105c22683730af6))) (q (q (w 0x54170877705b6 0x101229fc43f0392 0x12441fb815b1012 0x14fc231856700be) (w 0x15cc3d7845108ca 0x1ddc16d8417089a 0x10fc0e4801505c2 0x17e11e86e8802b)) (q (w 0xb9a0e4c03b0105 0xe0202fc2c100be 0xea410742e1819e 0x10fe15382c087ef) (w 0x87a29fc0930a05 0x15fa318c26d0452 0x103435846e98eba 0x1d7607b80ec8e3f)))))) (q (q (q (q (q (w 0x1d7a212c42508a1 0x1f023c9c2050842 0x84416347d9876e 0x1084107481d84da) (w 0xb9c11e881c9047 0xedc153845f0ade 0xebc248481d802a 0x15d4421831c90ff)) (q (w 0x1fe42bf881d04ee 0x1132374c6e90ae2 0x1ba42b947f98462 0x207620786b08dd3) (w 0x22460e281c1100d 0x124a44bc2050615 0x1ff4374489d9122 0x7a2374c0150ade))) (q (q (w 0x93c3a748a38302 0x22961e787628e9f 0x1c8a453c24904e1 0x90c3ef4723850a) (w 0x1d6c10747df8406 0x20a454c3a7083a 0x22c613a88af8046 0x140a459c16703d1)) (q (w 0xdcc22647538ea6 0x15d43c78582916b 0x20a42b846e98dd2 0xfe245bc57f0ae6) (w 0xec445043f9881a 0x210c45b48a18412 0x1ba43b185750ae2 0x1ba600a856f079e)))) (q (q (q (w 0x12ca421c7130afd 0x1a7419748b78cbe 0x542b786e90ad6 0x9ca45cc56d0af2) (w 0x21bc19882290e82 0x15ac34e88b90602 0x15e400a856f0dd2 0x10dc02f47418ada)) (q (w 0xcc41648571054e 0x15bc374856b0d3a 0x11642b68579002a 0x14842c1857305ee) (w 0xc34197405f8e82 0x542b7856b0d3a 0x80c3a0856d0af2 0x1ba402f857f0eee))) (q (q (w 0x17e00a856f079e 0x16023a0c2db0661 0x20d441d48b985aa 0x15e42b5805f08ce) (w 0x1ba400a856f0ada 0x17a45dc6e905b6 0xedc44948bd8f82 0x22ec45e857f08be)) (q (w 0x121c22648938ae6 0x1a7444983309177 0x15e400a856f0ad6 0x15bc45286e90ada) (w 0x7a200ac05f002a 0x33c225805f9122 0x7a2374c3eb07ce 0x120e1d9848310ea))))) (q (q (q (q (w 0x160425e85830dd2 0x15f426585690986 0x108c22846e9898e 0x201c37488751127) (w 0xfac1f380cf0276 0x160426585690906 0x160c263857d0986 0x224424846e9897a)) (q (w 0x9e41d38379088a 0xde4222889c914b 0x22442118492913b 0xfb41d98141100e) (w 0x124244ec89d07ce 0x1114107889104b2 0x15e42b6823506f2 0x21d422748bd856e))) (q (q (w 0x22f41f384870766 0x16042658569113a 0x160c263857d0986 0x208a44ec6e9097a) (w 0x224424a84930762 0x15e42b6837706f2 0x201c21184549047 0xfb41d9814110ea)) (q (w 0x4ec44548bd87ce 0x222e44883eb0922 0xecc1f0887503cd 0x22f41bc88911116) (w 0x15a4374889d07c3 0x15f426185810996 0x1ba625e8583098e 0x112c1bc889103cd)))) (q (q (q (w 0x108c24b488b87ca 0x1f1409d8891100e 0x15b4317888b07d2 0x7aa445c4830af2) (w 0x22761f283791122 0xfa4229813b10e9 0x2276241888b113a 0x22fe24a87c51121)) (q (w 0x113a200c4010afd 0xecc10788750572 0x18bc41188bf0762 0x15a42bc856d045e) (w 0x15f426185810996 0x1ba425e8583098e 0x230615e820e917f 0x208c44882530922))) (q (q (w 0x15b411883df06f2 0x108c24843df8af2 0x1f1409d8891100e 0x12240f347c587d2) (w 0xf8c1d9887508aa 0x227445f83df0f8a 0x160426585690dd2 0x160c263857d0986)) (q (w 0x15f41e28575097a 0x15c21efc575098e 0x15fc2bd82c9102a 0x16041bb836d0eee) (w 0x5425d857d0972 0xf7c2b785730662 0xb6433346e9802a 0x21d422987c5854a))))))))) (q (q (q (q (q (q (q (q (w 0x15b437483ed0276 0x12ec2be83df0af2 0x12fc2b484b90b02 0x1582374c583002a) (w 0x6c42b8856700c2 0x14840f581ed10ea 0xf9419682ed05fa 0xb6425f85690ae6)) (q (w 0x16042bc856d0552 0xa5c3bb857f0972 0x12ec2be83df0dd2 0x1132411c0150b06) (w 0x1604407c2d9101e 0xaa441180150972 0x160c25d857d0dd2 0x541ef85790ada))) (q (q (w 0xcbc16d868e8dd3 0x15e42b688238662 0x22fe06781ec913b 0xcb2461c8150af5) (w 0x1f0437448c58d1e 0x22a623388a88dd3 0x231e15482fb0659 0x15c2464c5790ada)) (q (w 0xb2416d87770802 0xcc425c85810936 0x12ec2be83c70af6 0x22742c14401802a) (w 0xf142be44018802 0x1ba420085810982 0x15cc2b7801507be 0xaa41ee880e8803)))) (q (q (q (w 0x12ec25c857d0b02 0xf7600a85790ada 0x15c42bf83cd1185 0x203e164822f0eee) (w 0x1fe63bb84170ff1 0x15cc2b7880f0659 0x541ef86e90802 0xce4410839c913b)) (q (w 0xa9c25a8499079a 0x7ac07885730afe 0x15c4243848b10ea 0x1a3c118844d08a6) (w 0x15a43fc889d05da 0x15b4464857d0992 0x203c1ee85830af2 0x541ef86e90802))) (q (q (w 0x15f23fcc5730ade 0x1fe42c084c1118e 0x10041ee8583101e 0x15b42b783df0dd2) (w 0xf762b980150af2 0xf9a1efc4671149 0x15a2200c20f04b2 0x130c2c084cb07be)) (q (w 0x131c2be84bd0b06 0x148417a831e87bf 0x1d4c2108493038e 0xa24317888b041e) (w 0xb241ef8277050a 0x15a42b985790ada 0x160c26185810996 0x131c2be83c9097a))))) (q (q (q (q (w 0x21d44498806863f 0x120c1bc83eb0276 0x21221efc3e1117a 0xa14144820f0842) (w 0x160c1e4831f07be 0x12f42b485810afa 0x15b426584c3098e 0xa161ee80150af2)) (q (w 0xc7e12c88390c61 0x15b4152832f049e 0xf2425c85810af2 0x5425d857d0516) (w 0xcc4142857507ba 0xf7425d857d0516 0xa142ba80150b06 0xa9434784d687bf))) (q (q (w 0x15e42b683e185b6 0xf7c142857507ba 0x1304432857c8907 0x54241858107ba) (w 0x107434782850aea 0x120c2c084c10afa 0x15d400a85790ada 0x15e426883df050a)) (q (w 0x15d41ee856d07be 0xdb41ad4015850a 0xf7614182a4850b 0xe621efc18708a5) (w 0x20c1da80230042 0x1bec16e80330412 0x5740b9835706aa 0x3e41c08807074a)))) (q (q (q (w 0x8d40f681e9019e 0x223c1c244838896 0x10aa241c483046a 0x1ba622784d78572) (w 0x5ca3a9c167089d 0xbe440947f982ae 0x1fe40d9880f8a42 0x201c061813f09ca)) (q (w 0x160c25081ed01f2 0x204e00a87530592 0x1af2410c2f908ed 0x194041884d0946) (w 0x208429085710df6 0x694409844f081a 0x12b425484a103d2 0xb242ba8583002a))) (q (q (w 0x195c27244838906 0x6c428181eb0272 0x54241875710ea 0x120e16485750afa) (w 0x1fe2409c8170ae5 0x6fc40388178186 0x1ac2410c0f90366 0x103c410852105f2)) (q (w 0x69400a84a10afe 0x1ac43fe88128d63 0x540f682c90942 0x14fe29f884a8d63) (w 0x16042ba86b103d1 0x14fc27246b18afa 0x1c4a409c8070272 0x204a389c4ad0942)))))) (q (q (q (q (q (w 0x7ac06582c902f6 0x12b425084429027 0x5d416480151043 0x222e123832090cb) (w 0x5840e1817f100d 0x224e250881c911f 0x21941b388270af5 0x148417c88930afe)) (q (w 0x5440981a5111e 0x120c2c086b10afa 0xe8a241c5750b06 0x110a208c4130822) (w 0x12b4250836b02f2 0x91e12385208827 0x139409f8807037e 0x1284190831d0502))) (q (q (w 0x540f481ed01f2 0x59c3b088068d63 0x7a40f680f908a2 0x15f43c786b10e16) (w 0x120e2c185750906 0x4e4358c17b100d 0x32c18e828109ca 0x204e00a84a103d6)) (q (w 0x1d5e3ab81b110e9 0x204c447888b0a41 0x15f43c780150942 0xa0404983229027) (w 0x21d409c850309ca 0x7ac3c780150942 0x54409870b0eae 0x15d42c184830afa)))) (q (q (q (w 0x1d5e07281a08907 0xe7a3c7c0e70345 0x5dc2754813866e 0x21d616b884a90cb) (w 0x1caa445c12503bd 0xbf4107403d807a 0xbd441b472b8602 0x229621a888c913b)) (q (w 0x22f615c82b10805 0x2152461c1370235 0xf8c08d48c78246 0x232e096811a9193) (w 0x1252466c15d0925 0x119c39648cf88d2 0x234e033808291a3 0xaaa46ac2290dc5))) (q (q (w 0x94412542b18562 0xcba46bc39f072e 0x4e443148d9851a 0x236e0df81e890c7) (w 0x13402780cd0459 0x35411c87ca845b 0x2dc08448dd80a6 0x18ee31d844c91bf)) (q (w 0x742470c24d0539 0x2152471c0f902ba 0x26408f48e58252 0x7d43b348e78136) (w 0x10445848e983e6 0x52c06581e89163 0xe7c3ae839491d7 0x23b61e787c08ebb))))) (q (q (q (q (w 0x124c24882590615 0x23c6092867a91df 0x183a479c3cf07f9 0xa3c0a348f58e0e) (w 0x23e6018810891ef 0xed247dc3c50eb9 0x2740b948fd8202 0x24061b6835c91ff)) (q (w 0x2ac05480c30e41 0x1b8a390c1730182 0xbf434e49038512 0x1ff43c149058662) (w 0xf861f084d0920f 0x119c2f9840f0bed 0x8b413749098ffa 0x242e152824f04b6))) (q (q (w 0xfac1fbc70907ed 0xcb41ee832e921b 0xa1c371490f8cba 0x92432e827104ea) (w 0x1b8c1374911879e 0x197415282db048a 0x244e3c180410d3e 0x127c16a89090881)) (q (w 0x1142255c3150956 0x604484c3dd057a 0x12dc25585f5121e 0x1e1404187cd0d3a) (w 0x1a7c32e86390b46 0x1e0c3b680410b72 0x1a72255c085062a 0x91415246399212)))) (q (q (q (w 0xf4c31c833104e2 0xcc2122c65d121e 0x91431c865d1226 0x10434f865d121e) (w 0x11940ab42458f06 0x1afc0e784b702e6 0x20c07c80ab0186 0x1e140f481ed074a)) (q (w 0x9142fa81770b46 0x16e41ec84ab02ea 0x1db40208103062a 0x126024806f0f06) (w 0x9c415b82290c95 0xa2c1398331065e 0x1e82122c65d0792 0x1a7c2dc82450092))) (q (q (w 0xc543c1876d0082 0xa3411687648093 0x8c00c804909e2 0x10418a865d0106) (w 0xc5428787830eda 0x91603280828093 0x1db402080490a5a 0x1b8a024c3150f06)) (q (w 0xf5c45880210dc2 0x1e742a684ab8106 0xc5434a80490d26 0x18e63c1865d050e) (w 0x20c31c87cd0a99 0xf5c34a83150d26 0x1263c180490f3a 0xf2431cc37707cd))))))) (q (q (q (q (q (q (w 0xe5c128839e8c97 0x1a4e25d87f684a3 0xb9234ac21704c9 0xeac1cb42e5898e) (w 0x132431046e3878a 0xe5c47e81a08f0b 0x11740c7479d84a2 0x1e86234886c831f)) (q (w 0x21b6305800309b1 0x1eea47ec12f0256 0x1502484c12f0256 0x1532489c5910006) (w 0x26408c49158006 0x245e05a80030136 0x46c08c801b0131 0x214615388509233))) (q (q (w 0x246e1a3820d05c5 0x1aca48ec9190341 0xaf421446b381f2 0xc2a1491f8922) (w 0x215c33449218b4e 0xf2c08c4669880a 0x249617c88929247 0x150a493c03f014d)) (q (w 0x1ac2a14929807e 0x196632c85849257 0x1682496c22b0439 0x672497c5a9042e) (w 0x31408c493182c2 0x247c3c440c58196 0x247e0dd83af08ce 0x24c239dc73b0851)))) (q (q (q (w 0x1cec213415b82b6 0x9f414085d2884f 0xbcc17a853a8e77 0x163c03585509263) (w 0x24d6258884a9267 0x24de25884a905d1 0xfb232cc6630cb1 0x9fc13249398552)) (q (w 0x15d4332857c9277 0x24f62c085030af6 0x7aa49fc6650b29 0xb5c32b494181e6) (w 0x250e1d383e88caf 0xc04197825700fd 0xe401f8006928b 0xf4423788d6928f))) (q (q (w 0x24840ea880691af 0x252e1e683609293 0x24c429682f90bed 0x1cf639e85d49263) (w 0x13e24a6c9310641 0x11024a7c4fd081e 0x1c4a4a8c4ad0942 0x740d0471385ae)) (q (w 0xc324a9c06b0106 0x67a4aac32d0efe 0x105c2484957813a 0x256e018826492b3) (w 0x7a24aec95312ad 0x1ac041495f835e 0x258e09780b492c3 0x193246bc0e711ad))))) (q (q (q (q (w 0x39c1cf464d87a2 0x21ae206886a92cb 0x259e10182050619 0x1e42386c9310e19) (w 0x61c0f6493192ce 0xa4c14c820e92d3 0x94c347830a92d7 0x232a129c2bd060a)) (q (w 0x11ac19c48cb87a2 0x20fa4b6c39b0732 0x25be2278451046a 0x10ac15c82051081) (w 0x82414e442b92de 0x21060da81e6853b 0x1cb61d3889f0e59 0x12521b7c3c706dd))) (q (q (w 0xfa2129c49104a6 0x21e244fc36d078e 0xf1c1c1487988c6 0x21e24b8c3eb07de) (w 0x5842274973854e 0x25524bac423092e 0x2824aac32d057a 0xe1a004c00b0012)) (q (w 0x130c313400b8302 0x1692050c6d70c0a 0x1b0a342c7a50d0a 0x6040b946c388ca) (w 0x1c2e38585748daf 0x1e962cc82d50a09 0x45a4bbc03f0cf1 0xa7a4bcc1ed02de)))) (q (q (q (w 0x844bc81350266 0x20c33c84ab12f7 0x12ac473497d92ee 0x1b24bfc3d711d2) (w 0x20c4bf897b00e6 0xb24196877f0662 0x140416a855680e7 0x4d40f6818112f7)) (q (w 0xfc0228039053e 0xb243bf833100e6 0x114255897a80e7 0x4d40998181053e) (w 0x25f403981eb03d2 0xb243bf83310316 0x12ae06e897880e7 0x7a40df81c112cd))) (q (q (w 0x604229497982f6 0xc4bd854a92fb 0x7a40f680f912f2 0x4ac2554979840e) (w 0x19e2255c03f0006 0x25e40bd84ab12f6 0x1cc103823112fa 0x1ce1648331065a)) (q (w 0xc255c09911fd 0x59c07c8979816a 0x1c1c22881e903da 0xb3c47a497f8302) (w 0xb5428849818bf6 0xb443014983859e 0x14324c1c9830a36 0x260c2f385dd05ae)))))) (q (q (q (q (q (w 0xb24039897f1307 0x26160bf81ec80e7 0x1ce0398987825e 0x5bc4c4c5450a85) (w 0xcb411888c09317 0x114422983310efe 0xb5416885af0b4a 0x1674283898b0b42)) (q (w 0x74c16480730b4e 0x814104829e80e7 0x26363b3859e9317 0x263e28582d10b91) (w 0x1b824c8c15f02e5 0x4bc08b46e187aa 0xb4430049938172 0x7140f349958a32))) (q (q (w 0x7408c49978256 0x26661e887c0803b 0x25f42c082d50ae1 0x1dfc198820f0462) (w 0x15e42b682c90ad6 0x15d416885708eff 0x1cc32c85030efe 0x472039c1d70316)) (q (w 0xae41fb401d803a 0x5ca1fbc453089e 0x25620ccc7f90332 0x114c4c1477f88ca) (w 0xb7422649598592 0x81c1a3820d0686 0x26447485469337 0x267e1ea84b6933b)))) (q (q (q (w 0x52a18fc74f063d 0x20fa4d0c2a912d6 0x11ac455483f8686 0x1b6e1e186da9157) (w 0x20e23f8c4690fe1 0x7d43a74839878e 0x1a623780688e9f 0x1e224d1c4bf10a9)) (q (w 0xf143e0478988ce 0xa26144864a934b 0x20a2325c4b91039 0x37c465481d862a) (w 0x250e1e28942934f 0x2042396c4670e59 0xc5c40a481188b6 0x19861038660862f))) (q (q (w 0x120a40ac437087d 0xc4c17244838cba 0x14f6263853c85cb 0x1e5a48fc0af123d) (w 0x8343c946ff8dfe 0x1e5e1e287c48f27 0x25ba3e2c4c911c9 0x12e43db48e58e0e)) (q (w 0x25be25f84768f6f 0xe8a333c3c50ccd 0x130c42e43a3867a 0x26a6187832290bb) (w 0x63a19ec33d0821 0xf2c25b418f83a6 0x26ae18c82c08823 0x193a4d6c4c30649))))) (q (q (q (q (w 0x74c1bd464f83aa 0x26be187832086f7 0xe541cb80250495 0x1eee05a87ba9363) (w 0x205220ac4690829 0xc4c29e4815862a 0x14f6187889c8627 0x1eda44ec4bf118d)) (q (w 0x12f40c647b788b2 0x21562658854918f 0x10fa42ec09510b9 0x13243274315862a) (w 0xdee265837a887f 0xc4410b827d12b5 0x215c21684048623 0x193e0308850885b))) (q (q (w 0x12a4327495b85ea 0x40448b88068c9f 0x26ce1f683eb0686 0x1394198827d0ae9) (w 0xfbc4b888dd046a 0x201c2b780ff0202 0x6044d983cb0792 0x7b40f5877102fe)) (q (w 0x16024dac27703ae 0x12840ba81810886 0x7040f349b7895a 0x5ec0f349b982f6) (w 0x5fc0bd89169377 0x26fe1528848937b 0xcc24e0c0050a85 0x6ac32549c3854a)))) (q (q (q (w 0x271e0748542938b 0x19641e589290236 0x26d60e9818b136a 0x272625884ad0fd5) (w 0x2fc4e5c5a900e6 0xf2c08e85a1139b 0x74c0c586591252 0x1d444818766939f)) (q (w 0x1d444e7859e8ea3 0x46c05f8543004a 0x19641e58929023a 0xb12481c1d30316) (w 0x7b24e7c4b1095a 0xf2c08e890302de 0x177446385e893a3 0x5fc35848c78a56))) (q (q (w 0x128412383248d63 0x75c4da80730962 0x274e0eb82478aea 0x223e0f6888f03d5) (w 0x27563c0830d09b5 0x5fc0c080051122 0x15ac0f681eb0df6 0x27442bc888f13a6)) (q (w 0xfa24e8c90303ae 0x240a4e9c343068a 0x6040f649d78ee2 0x11cc05f838313b3) (w 0x3cc080811907d2 0x240c4e989d7122e 0x176410b861a8707 0x240c1c181ea93af)))))))) (q (q (q (q (q (q (q (w 0x21ba1c1c903130a 0x6044d98781052e 0x7b40f5877102fe 0x91c1c1890303ae) (w 0x240c0eb8383111e 0x15bc34a8570848f 0xf1c1e583c90af6 0x12bc4e8802f048e)) (q (w 0x91e4da81d70962 0xf2c05f80b90e01 0x1a5605f88e48707 0x1962447c2171275) (w 0x240e0e9818b1252 0x196448189cd0239 0x74c2d081d30316 0x26ce012871c9277))) (q (q (w 0x74c49d859f0a86 0x240c08e80bf0236 0x240e4ec818b0cb2 0x15c42b982f50c9d) (w 0x75c29085750afe 0xc05a80988c9f 0x62c1e886589277 0x240e4ec8903136b)) (q (w 0x272a4e6c7eb0b41 0x1a6c0c5865907aa 0x14924e5c1d303ae 0x85c4c649d18112) (w 0x942d489cf0422 0x150c08e811b017e 0x196403985a11252 0x26360e989b50316)))) (q (q (q (w 0x8ae1ae822b0709 0x4641c2c01d0135 0x1eea4dac3d50df2 0x3c0f280d701e6) (w 0x138c0fe803906fe 0x4740b98153013a 0x26f2007c01d0232 0x19b426a40d789c6)) (q (w 0x12b425085570aa6 0x5d4481824700e6 0x744818247001e 0x19b2007c98d136a) (w 0x47603984ad0942 0x35c08c89411319 0x79206bc01d131a 0x35c0b987f902ba))) (q (q (w 0x3e4c6818b001e 0x3a06bc0731269 0x1d3c197400f87a2 0x2086039882086ff) (w 0x24d630d83670c4d 0x26324a0c03f0489 0x3e007816f03da 0x19ae25784ad0cd5)) (q (w 0x15f24dac0730f31 0x3c2c08247023a 0x263208ec1d71206 0x75c23882470906) (w 0x209c2bf4247801e 0x21bc3c882ed1126 0x91c0f581a50f02 0x16044c6811d0af6))))) (q (q (q (q (w 0x4760eb8903001e 0x7b40f581c50d61 0x3c4c6811d0b06 0x94076400f83ae) (w 0x3a012c397072a 0x7a2007c98d1032 0x4e4448811d8d62 0x91e18d8483027e)) (q (w 0x139403984b10a7d 0x15a4007824703ae 0x91e1ec81d703a6 0x1cc25688271085) (w 0x12840c0858102ea 0x14fe0eb81d30ad2 0x12b4232876f0921 0x6042c0817500e6))) (q (q (w 0x74c2b484a103d2 0x119c248476f83ae 0x14fc2c1876f0852 0x3e407e81e90302) (w 0x74c2b4800f015e 0x75c12385750ad6 0x14fe41387f88853 0x3c44881c10186)) (q (w 0x74c2b4818b03d2 0x64026476f83ae 0xa9c2b848198efa 0x75c258852110f2) (w 0x224606181989087 0x211c227864b0b01 0x6942b588270afe 0x1ac43b7858303d2)))) (q (q (q (w 0x211e0eb81d30ad2 0x7fc4d080ab102d 0xcbc3c8877710de 0x10a4358884705da) (w 0x3c12385750ad6 0x15e40e985690316 0x2752123c36503ae 0x6fc22786fb000a)) (q (w 0x15ac02f81e902ce 0x201c35883650af2 0x91c2be813b0282 0x75c00781d30ad2) (w 0x1b340df880e8853 0x12c4250805f03d2 0x1ac40a284e500e6 0x15f409d8141100e))) (q (q (w 0x3c0e98569048e 0x91e0eb84290aea 0x73a214c0190ee5 0x3c0f480f90ede) (w 0x75c0e985690316 0x15a403989b68d9b 0x193a3b7c1d703a6 0xdb4227464f904e)) (q (w 0x15fc4218572901f 0x268419782ed104e 0x15ac00786fb000a 0x1b3405580af0af2) (w 0x91c3b781d70c9e 0x120c3b787e88c9f 0x193c12381d30ad2 0x218437d46cd83ae)))))) (q (q (q (q (q (w 0x33c423805705da 0x236c0f480f9100e 0x74c2b4864f001e 0x1dbc0eb86cd0ad6) (w 0x236c4034247848e 0x91c09d81410d62 0x74c2b4800f0c9e 0x574390424783ae)) (q (w 0x91c02fc05f03d2 0x1ac40a0880711b6 0x74c2b4800f0276 0x17a327c1d70316) (w 0x17e055817b11b6 0x23b42b784a31019 0xb8c22783350b02 0x15ac3bb87910916))) (q (q (w 0x15f42bd84af095a 0x11940f48571019e 0x193c02f80c30ff2 0x3c0e98569048e) (w 0x1ddc498818b03ae 0x140c04280d70aea 0x4fc06184e50ff2 0x91c327805f0afa)) (q (w 0x62c00781d30ad2 0x201a06bc1d70a42 0x91c02f80d7099e 0x75c00781d30ad2) (w 0x223c35e40d78316 0x1942b88083005e 0x4fc06184e511fe 0x35c0f480f9100e)))) (q (q (q (w 0x15b42bd84b1095e 0x91c327805f0afa 0x75c00781d30ad2 0xd9c3b7405f8316) (w 0x15a402f81810b02 0x15f4123857b03a6 0x23fa02fc1d70c9e 0x35e0418023133a)) (q (w 0x91e279827f0b99 0x54c20d869502e5 0xe5c12883b48917 0x185c1b386228947) (w 0x2d400188e6899f 0x10f2272c12b025e 0x15ae03984ad0942 0x4ac327c00309a9))) (q (q (w 0x16a40bd86cd825e 0xc2ab476f8c0e 0x5ec0c087778c1e 0x47a406c0cb0256) (w 0x168402f816f1396 0x17c078892903a6 0x3c065817d1242 0x24b41b1484383a6)) (q (w 0x1bce37989aa908f 0x74c40688430b5d 0x1c72421c05f001e 0x23a4255486f8492) (w 0x23a406b871c911f 0x75c34d859f008a 0x12da06bc1d300be 0x168410b83d10de6))))) (q (q (q (q (w 0x1cc256834901ae 0x1b8206bc1d300be 0x1a6e01f81d78e9a 0x2fc379c6f911fe) (w 0x74c06b85a907aa 0x154206bc84300be 0x24dc17682f5065e 0x147c0308679054e)) (q (w 0xa7c24588db09b2 0x7fc47480b50a9a 0xf642ab84ab03fa 0x4bc09581331086) (w 0x1d36007805f01ae 0x1772459c8b3089d 0x7a2481c5eb103a 0xc45983810d56))) (q (q (w 0x4bc3a6812b0e0e 0xf6406b8843001e 0x8d43a948b380be 0xc459897f03d2) (w 0x4bc09588430e0e 0x1d34007805f01ae 0x188c23584069167 0xbdc49b82a3054e)) (q (w 0x5740e080610c4e 0x236c0f4853902ce 0xc2f385f51086 0x1d3409588b30c1e) (w 0x3c02f80d7025e 0x1d36266800281af 0x17a421c2111099 0x16b2459c1d31312)))) (q (q (q (w 0xa8c1fa83350812 0xd9c20682c3069e 0x2fc0b885a9136a 0x12b42d088b3016e) (w 0x74c03984b1095e 0x1752459c0d700be 0xcd41fa84091162 0x12bc10b834f133a)) (q (w 0x17c0078113016e 0x84416182a302e2 0x1cc25884ad058a 0xa8e06b856b081a) (w 0x84c17b83a308f1 0x7042e889d70bde 0x7a44588533034a 0x155420984e511b6))) (q (q (w 0xa8c28a84d50c0e 0x15ac41082af02b2 0x22cc06b84a90942 0x3c08980bf0222) (w 0xb0c0f8816f00be 0x12c425682c50422 0xcf423c415980e6 0x275c2f782f708ee)) (q (w 0x22c429981a50382 0x155427288db03d2 0xda41b584d50c0e 0x7c4108815906ce) (w 0x12a425082c3058a 0x35c03984b1095a 0x44c05f81111166 0x5660b7805f001e))))))) (q (q (q (q (q (q (w 0x176c10a833d0f3d 0x6940e085c90bd2 0x236c0f488b10a56 0x20840bc866b0422) (w 0x16d42f089b506ce 0x152c33c850d0a92 0x2fc089816f02b2 0x35c25484a1016e)) (q (w 0x17c459812f0256 0x103c2f44159801e 0x133445941798bca 0x35c410817502e6) (w 0x26cc2e741f182b2 0xb1401f8217023e 0x1eec2a584ab0c0e 0x12c425681f1016a))) (q (q (w 0x22cc097812b00e6 0x5d40b9800f00be 0x1bcc0ac80d71042 0x35c410817500be) (w 0x7c602f83d102b2 0x1dbc303855903d1 0x17c45981d307aa 0x35c0f88367001e)) (q (w 0x4ac303874c8427 0x1dbc0b988b3025e 0x13540ac81d3001e 0x35c0f8836700be) (w 0x8562a2809e83e3 0x56410981f10456 0x35c21d88b3025e 0x35e02f800f07b2)))) (q (q (q (w 0x56634d81350aa5 0x4c409680a71241 0x3c02f80d70b56 0x1be40ac854503a6) (w 0x35c02f800f017e 0x7c623281fa82b3 0x17c3b3802311cd 0x7ee04181d31382)) (q (w 0x16ac0ac82690ea1 0x7ec0e9805f01ae 0x7ec3e688e683f7 0x74c4e0805f0b3e) (w 0x12c425689cd0106 0x74c0ac85a900e6 0x7ee0e9805f1252 0x223a109c3e30729))) (q (q (w 0x182402284e502f6 0x3c02f80d7026a 0x8c38e42a383f6 0x17c02281590546) (w 0xa8e02f80450106 0x178a157c2170629 0x185415185d30fd6 0x12b40ac81fb026a)) (q (w 0x17c00780730962 0x5ec0f4407381ae 0x264c2a9800302b3 0x18242ac8115021e) (w 0x3c0e985ab0256 0x17c03983cb01ae 0x17e06f8922801f 0x2a039c2390021))))) (q (q (q (q (w 0x24942c1400b8276 0x192a06bc5210aea 0x11b40ce410f85ee 0xecc2138306822b) (w 0x7ee16a89c883a7 0x8e620f80c30595 0xa8e1a083d11379 0x183c305840f0c25)) (q (w 0x1a24207886c860f 0xc1e18380030aae 0x27a18ac80d1379 0x1eea19ec3410006) (w 0x4ac1c3434f82a2 0x1884207861c86d3 0x14e417b85f486d7 0x1c1408581e6870f))) (q (q (w 0x7cc136410b835e 0x2f419c43a38c62 0xe6c3f9839c87c7 0x4560aa81148737) (w 0x12421fac9830641 0x11bc1cb441388d2 0x11e62138412883f 0x6c40718115123d)) (q (w 0x133616a881c8963 0x1526118822f08a5 0x155625180fd072d 0x1e622b5c0bf02e5) (w 0x21ac23b457585aa 0x1ba44be45b585d2 0xc82335c3790c63 0x135c229469b859e)))) (q (q (q (w 0x61c1ba86e9889e 0xa1625a82848de7 0x3160ad80c50679 0x56e0be81830679) (w 0x1c7623481b9033d 0x1d3628980030a01 0x6040bf833d0859 0x173c0018546885b)) (q (w 0x64e00781928ea3 0x1d9e00a800f0acd 0x672393c4670e4d 0xf14393479f88d2) (w 0xc19e809b0e4f 0x71405a843b11ea 0x113a3f5c1e90382 0x5044b447f3882e))) (q (q (w 0xcca3f5c7eb1043 0x6d43cf43338d1e 0x21ae0da84128f3f 0x245a3f5c1810fd5) (w 0xbd42a648b193a6 0x1542459c51f0aa2 0x22426f491f8006 0x640154925811a)) (q (w 0x1a015c07f00f6 0x17ec48f407b8006 0x193e303864e80ff 0x1a4a48fc1c103d1) (w 0x3c0c84693801e 0x24b609281da8323 0x12ca49bc0e30229 0x1974259497f801e)))))) (q (q (q (q (q (w 0xd1c1a1844c9313 0x1d1c09385aa931b 0x13ac3c281da8e8f 0xcb423e89549327) (w 0x2556065814888fb 0x267626484c50c3d 0x7e40fb82010dfd 0x26ae00e88fe8dff)) (q (w 0x7aa461c0391185 0xefc13249b38272 0xf3c13949b5842e 0x83c1148330936f) (w 0x177c2db82a90ed2 0x2706033895c937b 0x1bb62f287030dd9 0x234a4e4c3f10ff1))) (q (q (w 0x268c2f448d38072 0x2736074811a9397 0x12ca4e7c0650ef9 0x4844d146fd8dfa) (w 0x12fc00781dc93ab 0x11744bf49db8352 0x87c10289bc93bb 0xcc24dec28b0b6e)) (q (w 0xbf44b549df851a 0x278e19889e1865a 0x19e24f2c3d1096d 0x215c15549e78042) (w 0x279c08d49e98816 0x27ae048850c93cf 0x152a4f6c46b13c9 0x11424f7c1bf0386)))) (q (q (q (w 0x11024f8c41b030a 0x61446d49f39306 0x27de4b5833093eb 0x1f161e587c50bc5) (w 0x20c277813713cd 0x22b24fcc97713d6 0x250a456c5dd0996 0x118c2ed494386e2)) (q (w 0x27f626581de93f7 0x25fa4ffc00f0bba 0xddc49c4a0188c2 0x226e44d84da9273) (w 0x124a4f3c9e70105 0x1bf2501c465082e 0x119c24946fd8f06 0x281e23085e4940b))) (q (q (w 0x12ca504c1c50a95 0x4944d14a0b8782 0x88e0078222941b 0x1b5444f83c707ed) (w 0x17842db85df0bc6 0x18f4486833087ef 0x178c27783c50536 0x177c09081250246)) (q (w 0x96410746d58b6e 0xfba486c3eb0e12 0x96412d88dd91ba 0xa6c198832f054a) (w 0x49409185e309de 0x283e2db85df0242 0xa92409c46b1025 0xc0619783310602))))) (q (q (w 0x2822508c4210e45 0xf141f54a098382 0x13bc14d8a13874e 0x48409281230bc6) (w 0x285e14d832e942b 0x178a486c2b71219 0xa2c1f64a198276 0x125c211805687db)) (q (w 0xa9416c894504aa 0x14ac1818301065a 0x16dc2ef81a5034e 0x3c42e850c9437) (w 0x179c2c581a90bba 0x2876413865e90bb 0x192a42ec85d0bd1 0xa1f85e6))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2028466291749516060052333485178886),(1,1026919682631073931),(3,9664806928),(4,16617053857904990317674203731435069449),(5,1121528811319943341),(7,516155),(10,95663820357678),(14,1071953480082833547),(18,75566645439067178522755244),(21,66498447197157976588845200),(30,8781582527024762052753),(36,778327),(47,1085464278965002406),(52,103366643654795),(57,15637741705),(61,8412526040113757683728),(63,1008905284121591904),(76,13020487818),(77,13020520586),(78,13020586122),(79,1859722),(80,138555109933185),(81,13020504202),(82,13020536970),(83,13020602506),(90,107214464712872),(96,126455515512999),(98,619041959104621292196482875562),(99,13423141001),(100,136355079839911),(107,5111721869851849879584009670328366),(118,837765199746654346),(133,75564985011401072842236071),(135,4612231017210325729309),(138,133603280773290),(142,869298093853868078),(147,864786795631353905),(171,133053390684339),(172,12953551029),(173,136904432885932),(188,1135040155125456982),(198,38690238350587407248916509),(199,562985691509047338),(200,549472143847866394),(201,549472143847800858),(204,9261355500028216901798),(228,13892796561),(233,626473226892803397595906343085),(235,127005338222731),(248,1139544311555596466),(253,4464575984433388576793),(265,75566756128538821578539185),(266,15235145894),(268,16617195862012337906097615703833329682),(270,13826064583),(271,71939572706206877792927938),(272,15436726471),(273,6825871803762992439328),(277,74962256325246109491724454),(278,936858133631975564),(284,8966153550553823977646),(288,132504104665233),(290,10537255051),(291,8265069165717538734161),(293,113263389532298),(296,1126030763894612138),(297,626473226450018471840713294012),(316,139104396050640),(322,9261387053816065310918),(324,1121528814205788361),(334,8265100726655300206736),(336,72543814259588907627249807),(337,8375691105908857102508),(338,9187505493132019597506),(340,8892357587952331268290),(341,1736915),(343,35667554893689309155221583),(344,1777875),(357,133603213639846),(368,1080992019110232241),(369,1126034063570518228),(370,508960090113040416),(375,133603213525146),(384,9187505493131415535773),(386,9335079443521531822237),(387,76171477310752275358351477),(392,33249260505578484384784401),(393,508960090381475872),(394,71939498851664492104089720),(395,4243215057748501389391),(399,338961285274405783328362387993319444119746),(403,4169401060405654323217),(409,76472970819351584230146242),(412,16242229475),(414,124806650757288),(423,1026923531391565992),(436,869297544769167533),(437,9298249016208954138736),(439,1085497268072218825),(445,338961285274413181949950697472589518299168),(447,8412728726838685819080),(448,1080992019110232232),(449,74962293209725405033259175),(450,8781523974182225141926),(451,1116978477884440669),(461,1126032963588931754),(465,8781686126311013736650),(466,8855306451275415355536),(474,1135039063399170220),(494,75264044999737504878420162),(495,1121523865061171369),(496,9335174022963675128002),(497,133056142057639),(502,8892402627797768069296),(506,74961665533966115637264416),(507,9187307307803333148758),(508,9039454100151123722290),(509,138005152481459),(510,1949883),(512,4888650044064862661540323073261762),(520,16779190447),(521,1139544861982556347),(522,1139516821147566234),(526,139104395927753),(527,1071986468854390954),(530,1121515068766748853),(531,75567014414489848808702132),(532,7674746360701922713739),(533,5111783787408652626005323712725159),(534,623997346629544489140408959148),(543,508942495779250208),(569,1085498367919333552),(572,626473226892803394847127330996),(574,1130538211745661084),(577,9298240000218438680622),(581,9187573055370552582319),(593,76171551088753260402933930),(597,13020627082),(600,1139547058120122541),(614,544998782938046489),(615,9150675058121249792105),(616,9335079445721628926146),(617,136355885326525),(618,15436169318),(619,1135041812513890484),(620,16241475698),(621,8892357587952868163778),(622,38690238436167345779466269),(625,1876106),(626,71939498851661743459262606),(629,562985691509096496),(640,1130520),(655,10470113308),(670,436899197540114461),(671,1040433780853473446),(672,12483379258),(673,12886032448),(674,11745411211),(675,13825556558),(676,136903225057464),(677,98967590600790),(678,1130586),(680,15033516128),(681,16107257968),(682,76171551088753260402974890),(683,16644128888),(684,8818570594063763251375),(686,563003285842886688),(688,4243165518152532975642),(690,1135006073687965820),(693,127005942497455),(698,4464634545523806363673),(699,136902151209136),(730,340322745831896290166501745284304586899482),(788,8264925050529462878257),(789,71939646596776410427801794),(790,126457662546031),(791,1026942225639678146),(792,76171514204269011489194164),(793,131956831797359),(794,38688024583651682209234961),(795,9150621011627119288416),(796,9187564047075276095689),(797,76171514204269013838307544),(798,15101239504),(799,38690127764709004070862910),(800,38690127778219802952974398),(801,137454927315139),(802,614090803816416130059610947782),(803,1026944424864284875),(804,589328375478400849638631948430),(805,563016481593065532),(806,102816082608270),(807,1035926881885814886),(808,1080949679992873053),(809,8855139778499468304443),(810,623997044361412295409798979800),(811,4464621025928226742289),(812,105565599940671),(813,15436030071),(814,1835103),(815,16644882551),(816,9298280542513911234761),(817,102266258858047),(818,4464621029226963206169),(819,72846340947976033335353538),(820,76171551124784806201073842),(821,623997044361412274516124926121),(822,38690090871220856651710520),(823,4612231016111619637304),(824,1139548161054187691),(825,76171514204260216671240372),(826,1071984270166999215),(827,132506252411087),(828,1130582),(829,4722659249834732945440),(830,132504104665257),(831,132506252411081),(832,9335065917326600863884),(833,138550948356154),(834,138553499058305),(835,16912449631),(836,16912564348),(837,102265118744634),(838,9298028310144627409052),(839,9335079445721964413122),(840,1135039063399211201),(841,4612217505313207337019),(842,9187577558970179903655),(843,9597304910),(844,16778911919),(845,38690090776634818378260512),(846,8412728724089973891266),(847,1876063),(848,139105000005852),(849,8781442908839042203787),(850,106115489980589),(851,139101174358189),(852,13892796555),(853,8523422688884410425519),(854,9298028306845622304814),(855,1071970522580246698),(856,869296444586426414),(857,619041957887136183331786711213),(858,11745312907),(859,1139547611231617208),(860,1126002723126460555),(861,105562713473088),(862,78624410157102),(863,12550627418),(864,133053792837696),(865,1139547611231699122),(866,133606502359210),(867,136352327803005),(868,36876480672772091640733722),(869,9298172437973059895374),(870,69521647212432485109850214),(871,1139547611231748312),(872,136352327802993),(873,68009899673635630839889984),(874,1013357199520833583),(875,136902151127206),(876,136355549806721),(877,1121524411997741135),(878,132504104698029),(879,139104395731117),(880,127005338452110),(881,1126032413161791658),(882,589328375773548755368344617158),(883,1134992872366907451),(884,9298280542513306992820),(885,131956831969391),(886,599201669252533192202323148862),(887,8486340029205837258813),(888,8929061886975671803965),(889,76171514204268461733347497),(890,9297942725251046023214),(891,927847083804196911),(892,130857387450534),(893,11678072878),(894,69520835262927376313139262),(895,1135044561695826115),(896,614091106047893552814687125672),(897,16241320039),(898,1126006022265544874),(899,16711983288),(900,1085498366644265136),(901,1117015864567865390),(902,138553498763357),(903,1126030762283868333),(904,1135039063399211180),(905,37783396492990287110930457),(906,8855301943827295961232),(907,38690090871222504845148185),(908,7084382987553988771984),(909,9298010295746184970396),(910,1139513522210095258),(911,9039481125597178724412),(912,623991300155740482876298608796),(913,8892357580805304344770),(914,38690238463189493366611997),(915,139104396001450),(916,38688024583653332080656413),(917,8412728729037172129949),(918,139104395952309),(919,5276264235128024588330),(920,1400971),(921,1117027414004408500),(922,1071960626908471438),(923,6973445756352802979872),(924,132504104698001),(925,1080977166776803345),(926,9298248997517256466510),(927,1085491220020134095),(928,136904298856649),(929,8006823787225169404044),(930,9335178535359059861691),(931,8855301942176215605295),(932,38690090871215907775381529),(933,7084252354570109820987),(934,98967590600728),(935,1026942225639629000),(936,927840490828922958),(937,1121523863249158325),(938,9039931536143424225474),(939,9224218816400803971211),(940,37783433413511580656353362),(941,1139548160517677269),(942,75566645394017988109516938),(943,75264635363109006095352008),(944,1121515066820534441),(945,16980533486),(946,1013423729169449105),(947,102266259095598),(948,1085491219147604166),(949,1071986468854513851),(950,1130591),(951,8486335537155981230144),(952,12953493680),(953,7674746360701251584139),(954,139104932921525),(955,1116991675178483832),(956,16309403835),(957,9298280542513307254996),(958,10335953035),(959,1139547611231781052),(960,16644841677),(961,1687647),(962,1135039056150757441),(963,133603213394059),(964,139102986395821),(965,1990897),(966,12953518253),(967,1126002723126632602),(968,15101296841),(969,9335174029561080512725),(970,72544146228911994165379216),(971,75264524646614667106132162),(972,544999334170386520),(973,12483027002),(974,623997346519066709221841387674),(975,1139516821147631786),(976,1139540462862344379),(977,9039899997201130422428),(978,1116994968142667834),(979,14564311239),(980,38689795628729638756548625),(981,553978492321464352),(982,4538335941879778246681),(983,136905573990569),(984,131949650640955),(985,133605831098555),(986,123708816728209),(987,4612231017211601076286),(988,4612217503663067455550),(989,1026919683100868776),(990,4464404833902378024992),(991,36876591438814822623879230),(992,2072814),(993,9039954005207722934360),(994,591788233895093275161604128785),(995,9187564047074940551344),(996,1126006022265520285),(997,7674746351356946292876),(998,1071971074416271499),(999,38690127764698557099524143),(1000,38690090871215907842564121),(1001,38690127778218153685532734),(1002,1071971074416623761),(1003,1126034063570518203),(1004,2072687),(1005,36574359938866372493828121),(1006,2048241),(1007,1035942277397717186),(1008,130307229155533),(1009,1035929081311772840),(1010,4722929486155488100384),(1011,126455716888743),(1012,139101174431901),(1013,139104932995265),(1014,106115422945437),(1015,38690238350587407785787421),(1016,1139547609687875765),(1017,1139547611231748280),(1018,76171514204266814009647305),(1019,38690238445171796456489019),(1020,1089973376754548902),(1021,1990894),(1022,1990863),(1023,2048207),(1024,8006463442074871758880),(1025,7711315536895518933024),(1026,9187577559523492823249),(1027,810743601982406702),(1028,16779157731),(1029,1094473127419191359),(1030,869296444787777656),(1031,1121530463808970936),(1032,4612095880082298912797),(1033,1094505566838538410),(1034,517963990832963654),(1035,8929061902373264695465),(1036,936828446616674440),(1037,128106058088617),(1038,63228026224727),(1039,9224444023323630477517),(1040,136905372475561),(1041,9335174022963675136194),(1042,136905506881717),(1043,1990887),(1044,517965640301740119),(1045,1071984270166999209),(1046,71939646596776409689555138),(1047,1121530463808970968),(1048,8154037394664548139088),(1049,1139547611231781084),(1050,2048231),(1051,3579091739248066830365),(1052,1121528814205984976),(1053,69521647356565267385221314),(1054,37783433399998032659595326),(1055,1080992019110232231),(1056,1139516821147680944),(1057,896281203543048279),(1058,4464404833902377828377),(1059,1071983720075477158),(1060,136905573990593),(1061,4169401061505165950993),(1062,531478088249958470),(1063,3579091739248066830368),(1064,36876480686282890522845210),(1065,1035929081311797422),(1066,4612122903329330561056),(1067,1126033512673747122),(1068,16779190503),(1069,16779108559),(1070,9298276029014987161665),(1071,1126003273486450845),(1072,120956816359563),(1073,106114483200145),(1074,4612230989720387452953),(1075,990908476791406732),(1076,139102986281117),(1077,1139544861982597307),(1078,1089970077414260850),(1079,1071983169044070539),(1080,16779190479),(1081,8375371313497647243346),(1082,36574175444404033942659089),(1083,4888650036809388863586282358145084),(1084,3468402267056396263453),(1085,136904768684201),(1086,1085498366040080557),(1087,1139548161054310573),(1088,38688024583651682276286481),(1089,136904701575337),(1090,2072807),(1091,1139547611097399465),(1092,4612231017211802476632),(1093,38689795484596856615723040),(1094,38689980177243965640654907),(1095,113811802939530),(1096,75869024256231152859619497),(1097,4612231017210392862780),(1098,132504104689837),(1099,1008927826257715356),(1100,38690127751196555317272638),(1101,9187564041576979857602),(1102,4611978784841914384401),(1103,1121528814205984944),(1104,76473782579687914745856205),(1105,16711688380),(1106,38689869474257676955795515),(1107,1071971074416165003),(1108,9335137994166119268546),(1109,133606502359242),(1110,67706376433166633073598496),(1111,13624262795),(1112,72846562092705195218010280),(1113,123155772424285),(1114,1121530463137759433),(1115,74961886894908745120989246),(1116,9150368735829206351897),(1117,9335174027911947329752),(1118,1126033512673779925),(1119,128106058154153),(1120,9039931538342447481026),(1121,1085498363825438865),(1122,9335079445721628868802),(1123,76170591479679884573933600),(1124,72846562349428515919970446),(1125,1085463729074946190),(1126,9335178535359059763379),(1127,1139540462862303419),(1128,139104597450972),(1129,102816082534545),(1130,15436816583),(1131,1017926778034184330),(1132,123709823770769),(1133,106115221594269),(1134,8892393607401084952716),(1135,6161707950666083065870),(1136,8265082710607321956496),(1137,9298023808193931911324),(1138,9187577558973266985127),(1139,1071963375687286922),(1140,13893132463),(1141,72542670466864250772357264),(1142,2072783),(1143,76473782561663618685304988),(1144,38689795484595757036986400),(1145,1695931),(1146,15369437304),(1147,596750272947444991838423187624),(1148,33248374904215516744040465),(1149,75566756074482430366826634),(1150,8929093425371431690354),(1151,106664977285258),(1152,9187564047074940698790),(1153,123153020616792),(1154,68917073748281311054282909),(1155,1990751),(1156,68915929924028158407221423),(1157,41376846315334957961766277215939600526),(1158,596759038434531075377449156784),(1159,9187505490382569357407),(1160,1035941723279286367),(1161,837768498281513018),(1162,1026919682631073882),(1163,71939498793112749145948328),(1164,8781523974182225133723),(1165,137455262802146),(1166,619041957887140688030858600618),(1167,139101174431925),(1168,864790096045736000),(1169,1085464278964977830),(1170,79171347030045),(1171,106664776032399),(1172,105564861489216),(1173,105565666893888),(1174,38689795484596856615796783),(1175,1035933472713662528),(1176,138553566240924),(1177,123155704971322),(1178,9298276032309361516649),(1179,133603280773293),(1180,5050916750347700484649892280025264),(1181,1026919682631073959),(1182,74962256289213460691484718),(1183,594267438372170602137740836889),(1184,11745337483),(1185,1139543212379472041),(1186,1013422628717961364),(1187,11745222672),(1188,7084360467906450227263),(1189,127558852591782),(1190,76168082596386720312918048),(1191,9298248963432396005392),(1192,544999332492337208),(1193,137451571470475),(1194,8855301948225745174700),(1195,9224245838549129314442),(1196,127558382714969),(1197,36876480686282340498366493),(1198,1126006572088516762),(1199,106115422945461),(1200,12550520971),(1201,7195099482442733838508),(1202,9224444017824461447343),(1203,138553297805468),(1204,136902151110825),(1205,8412728724089973784721),(1206,1071986469122949290),(1207,4612235521359776063548),(1208,74962293209714411527602344),(1209,34760085716187645504610333),(1210,9335174027362191507637),(1211,11745222742),(1212,1026921882191233192),(1213,136348703596631),(1214,136904768684225),(1215,4722915986902753198139),(1216,1031447472318914647),(1217,16644833369),(1218,12953452713),(1219,12953444521),(1220,8264717872852311588926),(1221,1080981022584717456),(1222,16711983320),(1223,113256207949902),(1224,134702523916454),(1225,623994317747364522048088375344),(1226,1089994262777110615),(1227,1139516820946280621),(1228,2072751),(1229,16711983328),(1230,136355549028417),(1231,16779108527),(1232,4624946526731039330177480918401192),(1233,562985691509030944),(1234,2072817),(1235,132502896615566),(1236,4722803382617142591520),(1237,8781523978580338794662),(1238,4464548966684519170080),(1239,4722803382617142657056),(1240,9224444023323630354636),(1241,106115489964177),(1242,3800452665383265624078),(1243,114363102445710),(1244,139101174407344),(1245,106115490029744),(1246,596759038508336060572970336342),(1247,75264635309063060177043649),(1248,1126006572088516765),(1249,9187505493131415617730),(1250,4612231017210392829981),(1251,105564861718592),(1252,837770697841623155),(1253,9297546358455655596064),(1254,1071953480082636939),(1255,10537279627),(1256,7084252339176946802713),(1257,132507124932784),(1258,797205857883873312),(1259,9298194954321929101383),(1260,16711688368),(1261,562985691509096480),(1262,4722929497701635309627),(1263,123709555335313),(1264,68917073725759463754014865),(1265,8412728726287990104209),(1266,2048175),(1267,1071953480082636886),(1268,137455262777522),(1269,47283362340881),(1270,1990831),(1271,869298643206905942),(1272,1121529912375124149),(1273,74961665533979311387607096),(1274,136902151151773),(1275,8412728726289198366865),(1276,8892402596452357382177),(1277,8255094843),(1278,3578961118364319481888),(1279,67703019031166876914155552),(1280,4722897970854976274491),(1281,1139547611231649980),(1282,139104597278908),(1283,133049162055739),(1284,1139516821281767510),(1285,38690127764703505908482095),(1286,4612194960923368480800),(1287,9187491905906877538351),(1288,626472924550663518751311913154),(1289,139104395854000),(1290,9335065858496553951279),(1291,132506252443793),(1292,869292046472314966),(1293,76473745582531202177802299),(1294,16644989047),(1295,4612231017210728636476)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2577738,get4 s2577738 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2577738 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1432510c4cb12fd 0x6a450f4a2382ee 0x5f40c1854a943f 0x17742658222944b) (w 0x88e2c585e90352 0x200a513c1530fc5 0x215409088770996 0x132c32e85db05e6)) (q (w 0x17a40d4845d0bba 0x4f42a548038b16 0xf1440141438286 0x21de04a850c9007) (w 0x152a401c5dd1006 0x251c05c811b01ba 0x4a424589ab0956 0x7744d181750242))) (q (q (w 0x6a4265800f0b6e 0x217440185e30b16 0x15c206ec5e90bba 0x162c06e848b941a) (w 0x37640185e30bd2 0x20c514c0650955 0xe446381dd02ea 0x1f142e484ef04f6)) (q (w 0x197400785b707ae 0x17a40d485dd0996 0x37440185e30b16 0x178c2c585e90916) (w 0x3762ee88771006 0x162c2f481a91159 0x25b402288e08f8b 0x46c44f83eb08e6)))) (q (q (q (w 0x37e06f83ab1186 0x152c49389cd0955 0x37c51289ab0172 0x15c442e85b70f8a) (w 0x17a40d489fe81bf 0x1c7c34a48038b16 0x88c40181211356 0x132c2db85db05e6)) (q (w 0x162c2f481a90bba 0x15c406e85e510ba 0x2fc4d540df81be 0x200e45285e08e3f) (w 0x22923e2c7c50b41 0x1f1411183f70782 0x1774265865d001e 0x3742f2885d0b16))) (q (q (w 0x132c47885a101be 0x162c2f481a90bba 0x229206fc5a101be 0xfde2658223801e) (w 0x197400783d51005 0xedc2f285dd0996 0xf1c1fb85e08f8b 0x17942ee865d0bc6)) (q (w 0x1f142b88a0d076e 0x3742f4858b01be 0x17742d088770b42 0x132c33d858a81bb) (w 0xfde0b0849081bf 0xfda1c1c3831245 0x10bc44643f782c6 0x10bc2f247c58bca))))) (q (q (q (q (w 0x21763e080dc9007 0x1adc3f9823505c1 0x280c11a830485c3 0x1792446c6b70fe6) (w 0x8d422848a5914a 0x22b63ba84230702 0x7c2069c0d31055 0x28820f8c33702a6)) (q (w 0x2292415c65f13f6 0xedc41548a5911a 0x5d4452482b879a 0x6940d3852b03c2) (w 0x1784092882b01be 0xf141e685710bc6 0x3c2db85df07a2 0x37e1db84cb0b16))) (q (q (w 0x37a415c2ed0625 0x3742d085dd0cba 0x16842ee887710ba 0x3c51187bc81bb) (w 0x37e2d0858b0352 0x5ca3dec00f0c7d 0x17a242ec15d02c2 0x1c7a06fc5e701be)) (q (w 0x268c0ee812102ea 0x21de0d484bf001e 0x3c25f86d503bd 0x16842c581a901ba) (w 0xe344de46d58bd2 0x16dc14587df07d6 0x117400787dd0dfa 0x178438185e9097e)))) (q (q (q (w 0x3743fd89cb0242 0x16dc43b858b0b42 0x21de2d0858b0bd2 0x4a4277803913cd) (w 0x21dc2f189a30242 0x21de2d0858b0bd2 0x1b5643b86d50ae1 0x21de2b88a0f1345)) (q (w 0x13140078a2303c1 0x1b563e086d4914b 0x1bf23e0ca151149 0x2e43fc46fd8cbe) (w 0x21de1e58876914b 0x1ed418082a513c1 0xa4c152832c8f6b 0x178c1e8848a9187))) (q (q (w 0x17a436a80dd10ee 0x37e06f85a10b16 0x1bf2245c8c3065d 0x118c00783d507ae) (w 0x1bf62f384c50bb6 0x1bf42b887c10bcd 0x37c36a80dd0b42 0xf1436a46fd8b16)) (q (w 0x122c14c868e8f83 0x132433d48779046 0x1bf43e085e31436 0x37c06e85a10b16) (w 0xf44507857081bf 0x3742d080df0dfa 0x1fec2f240df8daa 0x6a42f3867b8c96)))))) (q (q (q (q (q (w 0xcbc176858b0bd2 0x1b562d080dd0516 0x96412788390745 0xa2c19786d5054a) (w 0x3742db85df0cee 0x1b564f584ee8747 0x6a433d46fd942e 0x178233dc5a10b16)) (q (w 0x162c25f800f0dda 0xdb43cb86548ddb 0x16dc2ef87fb0dda 0xf0c06e86fd0bd2) (w 0x168406f89f90ae2 0xc021d1c3a30b92 0x179a376c2fd0552 0x1bf4176867b0746))) (q (q (w 0x16842f480df01ba 0x1f06043850c8747 0x231e18188c38a56 0x3742d083a30dfa) (w 0x21c29543a381be 0x20c33c850d00ca 0x219428646fd92ee 0x16842f4858b0bce)) (q (w 0x177c24586d490cb 0x37c432848b8b6e 0x15c409285a101ba 0x178c06f85a10dfa) (w 0xbb433d46d58746 0xbf44b583008cf7 0x24404384ef0a56 0x21962db85df0a1a)))) (q (q (q (w 0x1b54432867b0bcd 0x17a406f80dd0b42 0xef43b187c48cf7 0x1bf424585710bce) (w 0x37c06e858b001e 0x16841d185e30992 0x168433d88c70cf6 0x1e0a1d1c0df01ba)) (q (w 0x143404884ef051a 0x8b4324467b865e 0xec17e81c900e2 0x13bc295828d13be) (w 0x1e0c2868091010e 0x16dc2ef83a30cf6 0x1c606f80dd0b42 0xaec29588610cf1))) (q (q (w 0x122c28682df010e 0x168406e8791065a 0x494275422d81be 0xf441e285710bc6) (w 0x25ac18085e702ee 0x14ac18182fd0bd2 0x1434048808709de 0x162c2db85df045a)) (q (w 0x37c2d0807101ba 0x27bc4d9854a80e3 0x376038817b02fe 0x7a40f6813f13dd) (w 0x1f8a06ec07101ba 0x37e0c0836d026a 0x5fc2a58a091365 0x2822116c07102f6))))) (q (q (q (q (w 0x8b40f481ed027e 0x11642f9422d80e2 0x10cc21b86228747 0x189c17985f48917) (w 0x19262ae854c89d7 0x11da2dac45b0b69 0xe8a33dc2f308b6 0x10344b743a388b6)) (q (w 0x40407c889e8dab 0xfe61fc84508dfb 0x117c2fb47c58592 0x9ec27b48658c4a) (w 0x219239dc73b09da 0xf042e843a38746 0xdd41b048658786 0x231e25d85fe86c3))) (q (q (w 0xb72470c2d10a0d 0x114422782b7046a 0x141c0ea850291e3 0x2d4001809a924f) (w 0xd1c1a2841292df 0x26ae20b82e28827 0x26f622f806909b1 0x174a4e5c73b0649)) (q (w 0x13a24e6c3c3077a 0x1a824f0c59f0062 0x7542a149e78616 0xbcc4d449f98df6) (w 0x188417985f09353 0x13f417984f093f7 0x172c030852893ff 0x283e22e85f69413)))) (q (q (q (w 0x10f250ac0bd0ff1 0x1fe219dc33f0676 0xdb4229433f87c6 0x7e40f9835a87c7) (w 0x288617a85369437 0xd3c3f14a238be6 0x28ae167855c944b 0x1c72516c3a30965)) (q (w 0x283a38ec003069e 0x10bc2ea4a0f88c6 0x28c623185ea945f 0x1afc26c86c90cf1) (w 0x122c40185e69467 0x200e001851e8917 0x1c0c2f084370c2d 0x28de0018552946b))) (q (q (w 0xe5a51cc08f0a51 0x106c2274a3b8202 0x28fe22f85a2947b 0x1f4a520c81d0b45) (w 0xbd42924a438782 0x291e1d88838948b 0x25ba524c4610b09 0x29360678a4b81e2)) (q (w 0x27a20e9c1c503a5 0xc442734a4f8f76 0x70419e43118b26 0x12f43104a51838a) (w 0x2bc0a54a53898e 0x283c3414a558156 0x1892507c4b30d07 0x165a52bc46108ba))))))) (q (q (q (q (q (q (w 0x295e52b859b08b2 0x26ca52cc3bd0aa5 0x2542d54a5b8362 0x118c2cb4a5d8a2e) (w 0x11842f94a5f88be 0x1412530ca5f0b1a 0x1462531c50f08c6 0x293a532c50f08be)) (q (w 0x1fcc3fc4a67867a 0x28da534c0bd06ea 0x122c2594a378c12 0x24562f6891494d7) (w 0x29b61a7896f0f3d 0x24c2774a6f8826 0x13d403d4a718a1a 0x13fc04984e080f7))) (q (q (w 0x2244014925924a 0x7144d94a738e9a 0x204c07b88aa94eb 0x27fc42589fa9027) (w 0x147416885e89157 0x4e40a28a3693f7 0x1c34400884894ef 0x29ee219854a94f3)) (q (w 0x25a253ec70d0c95 0xb2c3184a7f827e 0x5fc05580c3019e 0x2a0e38683f49503) (w 0x186a33ec17f0cf9 0x1452542c5e90872 0xc42784a8785a2 0x5ac1154a898b96)))) (q (q (q (w 0x143c179851c82d7 0x1cec18e89ff0126 0x21b218ec31b1306 0x19c0d049ff8f6e) (w 0x1d3404485309517 0x21743fc4a7394e6 0x179c0bc8476951b 0xafc02b41798bd2)) (q (w 0x1eea15fc07700fa 0x4e40f2447791ea 0x70c0df891483cb 0x1b0e3dd86c2951f) (w 0x1adc45e837d05b9 0x2bc0e948bd8fe6 0xf141d3802483a7 0x21640e983391523))) (q (q (w 0x6c449b41d388ce 0x17bc3f2861a926f 0x2a4e1e683fc8fcb 0x22f219fc0ab067d) (w 0x70c0f248bd88ca 0x7a40df893a952b 0x5ec2164a97952a 0x15944ff8776885b)) (q (w 0x10bc218861693ff 0x2a6e21a86229533 0x9f62ea827d09f1 0x289250ac0ab1429) (w 0x2e0c087070016 0x1862512c55d1229 0x187254cca991536 0x8d43394a9b8626))))) (q (q (q (q (w 0x5443188381040a 0x12ca339c1810fc6 0x66442c4a9d9532 0x5040f380ab017a) (w 0x2ac335419982fe 0x28bc2eb466b82fe 0xd4c1588402945f 0x119420b87f30d6e)) (q (w 0x21fe0e2887e86a7 0x2a7e2c484630b95 0x2392550c7b10b29 0x24fc2c94aa3882e) (w 0x109c43f493f8b32 0x109e23381c5075e 0xe443d981f70135 0x11a40aa819f0042))) (q (q (w 0x19a21c8c1b5022a 0xef43db416b82d6 0x2a96335800a8cd3 0x52a553c0990dad) (w 0x192c29b4aa981fa 0x59c4514aab8a72 0xdb44078631155b 0x1464334851a955f)) (q (w 0x12ca334c51d0a2e 0xdb44be4ab194ae 0x29540b385769567 0x1c1c21587f8956b) (w 0x2ae640b81ec956f 0x1e3409f8a27039d 0x1f8a513c1e903da 0x4fc401415782ae)))) (q (q (q (w 0x2af617a85f29577 0x792401c5311005 0x6c455d41e58362 0x14c40f481ed035e) (w 0x2afe18d8a829577 0x10c43034ac1924a 0xc4c088289587 0x21b405a84ab13de)) (q (w 0x236c0f481c3151e 0xe2c14249818636 0xb742a4822906de 0xdbe559880f0572) (w 0x2a3e0fa82490955 0xc6c42c836f1505 0x1e2c0cc8981124a 0xfec4928a788333))) (q (q (w 0x19ac0ab87e311b6 0x6643c5831b0206 0x5040ab436f8fba 0xdbc56088db03da) (w 0x6660cc878b0206 0x139c2cc86570b29 0x178a1b7c00f0a0a 0x14d21fdc51705a2)) (q (w 0x218232bc4e10502 0x7f410188ff0612 0x25f420c82dd00ae 0xc92184c8db089e) (w 0xc2418ec73b063a 0xc6c06189590ffa 0x6641d281ed019e 0x19435443098206)))))) (q (q (q (q (q (w 0x185421c85e28cd7 0x14cc21c852a9303 0x162c188858894f3 0x6643fe89ca8623) (w 0x29e2541c309124a 0xb442c5418d831a 0x6342594a798a0a 0x2a0c4fd8a7908ba)) (q (w 0x66439d89250c66 0x40c41383090ffa 0x6340078310831b 0x40c0cc88270c66) (w 0x1fbc32b418d8ffa 0x1ea43104309864a 0x14aa184c30909fa 0xc22188c4ff05a2))) (q (q (w 0x195e492831b1306 0x2ac2398c73101d9 0xdbc0818a990c66 0x236c1d28a15156e) (w 0x6660c681990206 0x1034188872514f1 0x253416489fb08a2 0x1c340c6892514ae)) (q (w 0x1c341fa81990636 0x6360cc89250636 0x6663188ab5089d 0x2d2184c9250611) (w 0x12ac0f688db027e 0x1c82188ca95139e 0x4e40e78153104e 0xc4408181e903da)))) (q (q (q (w 0xcc457436f831a 0x29fc46d80b487eb 0x2a5c1af4725952a 0x10f426a8365142a) (w 0x1c942ab840f0f32 0x3740f9843705a2 0x154c04f84d90956 0x14044e784e30482)) (q (w 0xdbc0c689cf0d12 0xed41fa83988483 0xb7410082090956 0x113c1b9835506ae) (w 0x21740b3872108a2 0x5140e7873102ba 0xd5e45181ed0272 0x155c390c2f90c95))) (q (q (w 0x1c9626c86890a3e 0xc840448aab0a75 0xc6c38689830cd2 0x148c087858c8cd3) (w 0x166c2cb85990f33 0x6940a28669001e 0x9041ab81e903da 0x40c18d818d06de)) (q (w 0x147c0d58724831b 0x1922120c5410d12 0x1c34482d70126 0x6340c085010aae) (w 0x12d44e9831c86af 0x78c0e1842d0006 0x10400b8983057e 0xc6c032808302da))))) (q (q (q (q (w 0xd5c0bf818102f6 0xcdc0b5431d831a 0xd5e49f850482d7 0xdbe4928181157d) (w 0x5aa18ec18d063a 0x420b5c46b079a 0x12e025804f0466 0x6040bf878b02d5)) (q (w 0x25fc2a0416b831a 0x15945398a248467 0x20c00c804b0272 0x18cc1198033139e) (w 0x5ac4c1865f0f16 0xc6c081831d0d06 0x6340bf818102f6 0x1a2400787b682d7))) (q (q (w 0x8ce26c85570a82 0x166c2cb87130b31 0x11a18ec00f0a0a 0x70c36e401f803e) (w 0x8440b78362808f 0x260c2a58915102a 0x5ec023833d10da 0x19261e3817f0302)) (q (w 0x19241b7c36f0319 0x19a60b5818d0636 0x27fa36eca590465 0x27340e18913001e) (w 0x20c00b8041057e 0xc24389c6dd00ca 0x5ec18d89830cd2 0x5ac0c6817f0302)))) (q (q (q (w 0x12cc1e0864e8613 0x5ec0238913001e 0xc2454c8a5702fe 0xdbc0c6818102d6) (w 0xc2438986568613 0x6340bf818102f6 0x1be4052430982d6 0x12c019836f82de)) (q (w 0xf1c324871b01fe 0x5ac0c6817f0636 0x192618481450e72 0x8cc334c3c109a9) (w 0xedc1194725939e 0x40402587010066 0x1c9438d80b101fe 0x60439c81450c92))) (q (q (w 0xc240b5818d02fe 0x29dc1de89fe8c93 0x20c00c804b0272 0x1c4c18e82410066) (w 0x5ec0bf83090c92 0x6340ba818102d6 0x19e4414854c82d7 0xf141fe418d89b2)) (q (w 0x1ce06a80728483 0x204a06ac1030e8d 0x4fc53b4309879a 0x1926233887e863b) (w 0x19e2380c00f1021 0x181c3664725800a 0x1d1e23687d68d9b 0x26d233ac3d50ce9)))))))) (q (q (q (q (q (q (q (w 0x2bc21343198632 0x199e1058666884f 0x21ba3d4c1ff0fbd 0x10cc38b47d7879e) (w 0x1bce05586f28e2f 0x1c7a062c3d10189 0xde406f471f87aa 0x18d60ea863481bf)) (q (w 0x1fd23efc4671521 0x11a423c47f5840e 0x2046007899288f3 0x297a409c2051271) (w 0x60c5344815937a 0x1e76237879c90df 0x18c2187c30f1051 0x1c1c21546318302))) (q (q (w 0x20a622c883c8857 0x20f619b846b0805 0x19ea333c1ff0ccd 0x8bc3fa467b897a) (w 0x204e0fe88128feb 0x42a437c0ab10dd 0x274c486410b82f6 0xdee1e3837a90ff)) (q (w 0x22be0c08aaf1549 0xa72486ca9302d5 0x1c84401429d840a 0x5042b2886d0eee) (w 0x7b40d281b3035e 0x27ca390c89503d2 0x5fc0bd8777060e 0x243454c872102ea)))) (q (q (q (w 0x40c18d878b115e 0x2242390c16b112a 0x7a40f683a5035e 0x6643ca81ec9123) (w 0xcc4c1818c8333 0x147a0c6c31b0106 0x20c01985010112 0x24940cc8abe8f2b)) (q (w 0x5ac39087ed0206 0x155c34d86788333 0x28ca0c6c18d00d6 0x6343ca805d00d6) (w 0x1a6e18d870d0746 0x20d40f68a810ce5 0x11bc3f681990d36 0x666390816b0206))) (q (q (w 0x12ac339c06b0f0d 0x7b234dc46d0dfe 0x40c0cc8a930472 0x3ec0a5419982d6) (w 0x19c0d982bf03d6 0x195c37fc17b02fe 0x6640c087210206 0x296c539465782d6)) (q (w 0x5fc18d870d031a 0x5ac0cc818102f6 0x5b43e4418d8cae 0x6640b5846f031a) (w 0x55449b842c831b 0x5ac0cc818d08da 0x63654c8a2c82d7 0x212c27882f509c1))))) (q (q (q (q (w 0x25ba0ccc3210ca2 0x214426c40f781ee 0xc6c35f88b30cf2 0x29b2328c06b00ba) (w 0x228c0bf817b0962 0x5ac0da841303d2 0x200c4ad89128caf 0x1c3648a854b10da)) (q (w 0x5ac08181d30331 0x1fa409f89248333 0x25fc489472183da 0x1fa409f81988f2b) (w 0x1184386419982d6 0x109c0cc891310da 0x260c0f687e90cae 0x5ac0f481c10636))) (q (q (w 0x6643908a728333 0x109c3f481e90382 0xef4500419982d6 0x1c3651b891310da) (w 0x109c0cc817f02f6 0x74c245865702d6 0x66632b816b0206 0x1c860e08a551375)) (q (w 0x7143fc80c312f1 0x228c0f681c10f93 0x195c0cc81810e0e 0x29ec3bb419982d6) (w 0x20d609f89848caf 0x2492428c17b123d 0x20c443447e98fd2 0x24940e381eb0296)))) (q (q (q (w 0x1cec4e587e902fe 0x6644d289830ffa 0x1cee081831b02d6 0x3c25984631229) (w 0x1cec53a88351226 0xedc413865f0722 0x5ac42881990ec6 0x7b41a982e08e77)) (q (w 0x1d8c39d81810fd6 0x10f20b5c16b0332 0x103c54986030c6e 0x163a0ccc6030c0a) (w 0xc418c435392fe 0x173412385fd087b 0x91e27988ed110a 0x1c5a31bc4dd0a1d))) (q (q (w 0x118c278473b82ea 0x221431944f189ce 0x20c60fb84028fd3 0x260c0b581990bfd) (w 0x6660b586010916 0x181422c848b1311 0x3c2ff83bd0c02 0x6660b581990b1e)) (q (w 0x21a629789cf0aa1 0x1fc457c17b12bd 0x14ba459c67d112a 0x1fc46d85eb09ba) (w 0x103c0f481ed01f2 0x22cc2c7867d0c0a 0x664288873b02d6 0x17743008605081e)))))) (q (q (q (q (q (w 0xe6a0ccc16b0c06 0x65c04188f3003e 0xed40818173032a 0xe940d880c30f02) (w 0x40c44881e903da 0x224c3db401f8332 0x200c3bb891505ee 0x92a0cbc1a50362)) (q (w 0x11bc479839b12a6 0x7ac0a580f11552 0x6643c08633032e 0x7c37f817b02fe) (w 0x24d43a441978206 0x189c28e8621076b 0xb5426784428e77 0x65c28c86230c3a))) (q (q (w 0x122c00f81750e76 0x14ac17b8178803f 0xe8c0f487ed034a 0x18f20cbc5db0bd2) (w 0x24c410787ff053e 0x177c23781970dfe 0x6643c0801f0b6e 0x18f416f401f8206)) (q (w 0x7a16fc331032f 0xa7c16f401f9526 0x17da267c7810887 0x192c37fc51d099a) (w 0x1894349861c8e77 0x295440b47498b2e 0x40c00f81ed074a 0x205e4bf859a8fdb)))) (q (q (q (w 0x924135806d0105 0x52c078826b8732 0x3cc1354891879e 0xf3c44881eb0e36) (w 0x24c416f829f0d22 0x92a135c17f0f02 0x1a461cd8397079e 0x12d41cc81f50149)) (q (w 0x3c415f80650d22 0x7ac0a58aa901f6 0x3c3db85648d23 0x1a440e189130eee) (w 0x7c0cc878104d6 0x5fc08186330672 0x165a135c7ed02f6 0x18cc135869192fe))) (q (q (w 0x7c52b81030916 0x1c6e50a83a484d7 0xdbc49880410885 0x5ec3c08083057e) (w 0x13fa1b7c1eb01f6 0x110416a87a50c6e 0x110e37f8441881e 0x166431bc3bd12fd)) (q (w 0x110e22187b78c3e 0x295c36e817500ca 0x178c31b858a8dbb 0x295c245836f0dba) (w 0x5fc0f5814b079a 0x66400f826b0e36 0x6ac087436f8206 0x110622087b68dbb))))) (q (q (q (q (w 0x110a3dbc6ff0c4d 0x14aa221ca570e26 0x176c4f78713821e 0x6943f6c5e90bce) (w 0x122c1b784431123 0x1c6c0bd817f02ea 0x9ae00f826b0206 0x9ac2cb86370c39)) (q (w 0x7e245801f14ae 0x15943bb810f1229 0x6bc55d810f90da 0x7940f481a50366) (w 0x1ddc38b854a83cb 0x5ec135c74d060e 0x20d40f2836f82ea 0x14ea0f2c01f14b6))) (q (q (w 0x21740ab444380c2 0x273c25546378182 0x148a449c1cf016a 0x25fc459c58d05ee) (w 0x166239dc73b121b 0xe1e2fa838712e6 0x1cee3db873b0a72 0x27343a481a51122)) (q (w 0x236c49882df051a 0x295c41a848b1126 0x7b407c801f03ca 0x1e523a4c19903d2) (w 0x1ede52b87958916 0x7ac4d9831d077a 0x218c2208816863b 0x224452b848b0f6e)))) (q (q (q (w 0x1d240ba817b063a 0x110600f81e5106a 0x28dc01d80ff0095 0x1a42025c3bd139a) (w 0xc740f1804b0882 0x79452b874902f6 0x7e245801f106a 0x6cc0d7810f1005)) (q (w 0x22541b781e9034a 0x4ec135404b8cfa 0x7a40f5817502f6 0x152a087c01f0cfa) (w 0x1d343bb8915099a 0x7960f680f90cfa 0x9ae37f890d0c95 0xc7629c83870c4d))) (q (q (w 0x9ae18e81a504d5 0x172c39e84dd0a51 0x175c2ec836f8b12 0x295c245826b0786) (w 0x179c38985da84d7 0xb7c145826b0bd2 0x6940f288db1262 0x66400f804b021e)) (q (w 0xa2c3e785d483cb 0x236c135c93105be 0x7942cb886d001e 0x19f424581ed01f2) (w 0x66400f804b14ae 0x11c39d41e5821e 0x69452b848b0f6e 0x1b2c1b785d6870f))))))) (q (q (q (q (q (q (w 0xf6449882df0516 0xa2c384819686df 0xdbc02387510cee 0x1fb41c383b70786) (w 0x11c1354197834a 0x65c2cb886d001e 0x19f4245817b03c6 0x66400f804b14ae)) (q (w 0x29aa00fc1e5021e 0x29f4302404b94ae 0x1eda087c6030c02 0x6bc3bb419782fe) (w 0x2a0403f41998362 0xef41a980f9035e 0x18142ff843708b2 0x7b40b585dd0c02))) (q (q (w 0x79600f88a30302 0x2d423b8003154d 0x1c1c21d81af1502 0x18c2135c0f90302) (w 0x1fe21a9c0ab019e 0x1dca1b7c1cf152e 0xa64df896b0052 0xb6438385870a82)) (q (w 0x19e21c3c18108a2 0xb6438385b70052 0x3c44c818108a2 0xdcc0f28a57070e) (w 0x5743f18167089e 0x3e413583a506de 0x7b41a988a30e0e 0xa600f81030302)))) (q (q (q (w 0x13644b584290ef9 0x2a3c3b243878b86 0xb641c38029139a 0x113c228835906e6) (w 0x5740b3885d0fc6 0x40c0f283a506de 0x228c13580f90e0e 0x7c0c081ed06a6)) (q (w 0x59c06f844e8053 0x55a06fc18102ba 0xa406f863106da 0x228c0f6826b06a6) (w 0x7e081801f0302 0x7a40da88511571 0x207410b85ee8053 0xa400f41e5858a))) (q (q (w 0x7a40da81c50e1a 0xa6245801f10a2 0xebc07b834f0f3d 0x1e521b7c41308f2) (w 0x1ccc502438794c2 0x109c1c34441865a 0x2144014817f06de 0x28044894387803e)) (q (w 0xe1c0da81c510da 0x40c014817f0fd2 0xa6245801f10a2 0xa9c53788791225) (w 0xbb418189151006 0x21b40b5807f0882 0xe1e428867d0dbe 0x152c1c381b503a5))))) (q (q (q (q (w 0x40c01486df0cfa 0x1f22014c01f10a2 0x1c1c45181ed036a 0x7c42880290302) (w 0x454078842c803f 0x164a014c15508da 0x1e9441381d38cda 0x3c2c585990b2a)) (q (w 0x74e3d281d2870f 0x11062c585990b2a 0x147222cc27f0631 0x17a431383b5876a) (w 0x1882318c4b308ba 0x1104318864b8fee 0x5d40148387104e 0x287400f81eb03d2))) (q (q (w 0xedc3fd4387803e 0x1e2c00f83870c63 0x2a4c11c4387803e 0x19b601884588473) (w 0x165427385930b12 0x197c34946918b16 0x1bfe00f88270d97 0x13f430d866d0bb1)) (q (w 0x20d434886ff0bd2 0x78c11c88270ffa 0x192c081801f070e 0x8e441a8691001e) (w 0x1ff4081838703c6 0x192e00f88270cbe 0x192c1d28311144d 0x40c0f18239104e)))) (q (q (q (w 0x10b20f1c387003e 0x8e60aa846d0362 0x197c2c581d30b31 0xcc43a187ca83a7) (w 0x1b2c1da85e88623 0x1a4c31343b58cbe 0x8e40ba81d3076a 0x197c1c381e303da)) (q (w 0x16520e9c01f104e 0x197c0e9862113ba 0x78c0f68239104e 0x7c3188387003e) (w 0x91a0e9c01f0f16 0x17742ff807f0272 0x17bc3ed85ca83c7 0x298c23185db0bea))) (q (q (w 0x197c3b183b712fe 0x1ff41c888350d22 0x74c00f88270ec6 0xe1e32f8440848f) (w 0x118c2ed87170be9 0x192420688b714c6 0xed600781030296 0x119450282fb05c5)) (q (w 0x10b41a38a4e885b 0xe1c1da8139067a 0x7a40f5817503c6 0xedc428846502d6) (w 0x7c41387630722 0x246a0f1c24703a6 0x191c1ce438788ca 0x215c202848909a6)))))) (q (q (q (q (q (w 0x1fc1c3896f0f76 0x91c0f181c514a2 0x214400f846502d6 0x74c3b183c503a6) (w 0xc9c1b5401f803e 0x74e4558951129e 0x78e05f83d50455 0x163a123c3b90fc9)) (q (w 0x174a193c58b059e 0xe1e3168615077e 0x15ec281840f0ae9 0x15f42c085830ae2) (w 0x1e9444443b58afe 0x166c2cb85950b26 0x128a202c00f0b16 0xf4423781b101ce))) (q (q (w 0x6bc0d88806885b 0x1be438f44418ece 0x52269c0bf07aa 0x173206bc57f01ae) (w 0x17622c1c5fd077e 0xee451b458b877e 0x7640bd876f0f6e 0x562316c12b025e)) (q (w 0x78c1a0833d0d56 0x245a323c12b025e 0x192e1db83b90c0e 0x19ba1dac01f0769) (w 0x1d3451b854b05aa 0x5ec406876f0d5a 0x4bc0ec81e902ea 0xce41da842d0256)))) (q (q (q (w 0x10b21daca93003e 0x7b40d886b10546 0xa8e00f83b503d6 0x1d9c32384050095) (w 0x239a025c2a3003e 0x1bac1c380450fae 0x73c05985590096 0x191c31681e90256)) (q (w 0x12e151801f0ece 0x12c311831d0bcd 0xc1c2ba404b8546 0x1b343a68a370eee) (w 0x7a402581bf13de 0x191c095812f0c5a 0x12e00f82a30ece 0x1cd2183c0430fad))) (q (q (w 0x12cc1db8387008a 0x73c2028a570916 0x65c3258a36863b 0x1ef42cc419782fe) (w 0xc741dac61f0c32 0x295c24581970386 0x1dc400f82a30ece 0x65e02581ed03d6)) (q (w 0xf5425b83930231 0x5fc0cb81e3017e 0xa8c3b3804b03da 0x110408e404b803e) (w 0xf2c3b888b0823b 0x47633e811d026a 0x1d9c08080f30705 0x2c409d889503d6))))) (q (q (q (q (w 0x12e00f804b023a 0xa60f4802903d5 0xa601482390d35 0x1a920cbc45713c9) (w 0x27b43b341e38386 0x12c00f80290473 0x12e1e883fc8053 0x139a151c2f30bdd)) (q (w 0xc76282858f10ea 0x79a1c1c0ab1149 0x28521c9c1c30256 0x5ec46d440582fe) (w 0x156609088de885b 0xe0a2bac58b0c35 0x5fc1b7458b82fe 0xa40da88af03d2))) (q (q (w 0xdbc1c8877886df 0x7c3b3436f8052 0x118c2f7401f86de 0x1184300436f8b26) (w 0x11842ca43918b1e 0x188c23085988c5b 0xb3c50383268c8f 0x1662323c3910c8e)) (q (w 0x266400f4327864e 0x261c51b401f8052 0xc742ca464b8d4e 0x22242cb431d8b32) (w 0x19be2cd85950b26 0x10fa348c09b0945 0x154c280869382ee 0x5dc280469b8a86)))) (q (q (q (w 0x212c27446a58a86 0x24f2356c1d50b56 0xc6c356856902ee 0x1fbc29246ad924e) (w 0x1bd406b46b18b62 0x1ab44e786b103aa 0xcc27440d78636 0x35c04980950106)) (q (w 0x35e4fc892700d6 0x1ab62d888890b59 0x260c06b86330319 0x13a206bc01f0636) (w 0x1ab42d546b18126 0x196455846ad8b52 0x197c00f80d70c66 0x1b2e01f896081af))) (q (q (w 0x260c00f81d30d4a 0x19420e9c0d70636 0xe4254808300ce 0x251a0e9c0d703a6) (w 0x1402328c929012e 0x1ac49586cd812a 0x1e72328c6510106 0xce40c683b701ce)) (q (w 0x39c2aa89188dff 0x6341db86eb08de 0x19440e983390dfe 0x8ca06bc0d7003e) (w 0xc743f78523139e 0x260c00784af0b36 0x19ea0c6c0d70636 0x18841b585f10352))))))))) (q (q (q (q (q (q (q (q (w 0x19bc3568a9d048e 0x7c18d8983031a 0x14120c6c0d714ae 0x14520e9c585012a) (w 0x1ab404a8a9d0772 0x63452e81d3001e 0x260c00f80d714ae 0x19cc4fc40d78636)) (q (w 0x8ce06b801f031b 0x8cc00a86730d35 0x35c00f877907a2 0x14140bb86648467) (w 0x3c2c285950b26 0x18cc5074247803e 0xc7632f8233048e 0xc740cb86310965))) (q (q (w 0x35c32f8233048e 0x140404a8542832f 0x283a123c6730467 0x74c00786310cbe) (w 0x7c0cb80d7048e 0x65e167807081af 0x16b42d1830f0b41 0x168218ec01f048f)) (q (w 0xc7600f831d059e 0x7c25687d1124d 0xc740ea857b06ce 0xc6c18e81d50e16) (w 0x1c720c6c01f031a 0xc7623481a10376 0x1404352866509a9 0x63600f818d0d96)))) (q (q (q (w 0x3c282817706ad 0x7c007818d0b0a 0xd5e3658552831b 0x16ac2ca81d50afa) (w 0x63600f800f031a 0x24ac2a18787048d 0x1c72123c50705ae 0x91a16bc31d01c2)) (q (w 0x5dc26f4247803e 0x143a18ec43f1096 0x5dc2868519061e 0x63400a8787087e) (w 0x1a4c28a430f848e 0x7c187869a86cf 0x1a6a187c18d002a 0x5400f830f00d6))) (q (q (w 0xc3e18d8983031a 0x14241b5c1bd1381 0xc3c047809509fe 0x91e12380d708d2) (w 0xc3e2ea845f0b95 0x1e1c30e84cd0be1 0x154c12385170bc6 0x1ac2a944af848e)) (q (w 0x1f4a123c247095e 0x24bc42644af88c6 0x13a401987d70b3e 0x1f4a266c0711096) (w 0x155621f817714c6 0x15542f7853d0a65 0x260c266831d139e 0x18cc18d801f0cbe))))) (q (q (q (q (w 0xc76123818d002a 0x12be2c284af0b45 0x52266c6330b52 0x541b3853d8aaa) (w 0x9241e7827086cf 0x1df426f4037806e 0x13342aac097012a 0x194635885068c63)) (q (w 0x18c418e46658efa 0xc76123818d003e 0x7c2d4801f095d 0x12be1238633031a) (w 0x18c62a084630a99 0x19be21f817714c5 0x91c319853d09a9 0x1b340c684af063a))) (q (q (w 0x168a18ec31d095e 0x22428344af88c6 0x133229ec0650a4a 0x634319801f06ce) (w 0x19427f4367848e 0x19ee04a808f0ce7 0x63412384cd06ce 0x135234dc31d003e)) (q (w 0x19060c6869b0c82 0x25432086730c61 0xc742668367011e 0xc76123818d003e) (w 0x63431987b10fa5 0xc7430a82470b2a 0xc941ed81e0831b 0x6344cc80d6848f)))) (q (q (q (w 0x636257858481af 0x168a18ec4610b11 0x91c2594367948a 0x187c0ea863e848f) (w 0x197c2c0801f0b5e 0x155c36580d70c32 0x197c06b83b501ae 0x16643c38622876b)) (q (w 0x155c2fa846308be 0x17d21edc3b501ae 0x155a257c59908c6 0x35c1ed84cd80d6) (w 0x35e06b83b5095e 0x35a1dac2170ba9 0x1f4c2f743db8482 0x1a6e1e482748c83))) (q (q (w 0x207416283b50c2d 0x86c1128000876b 0x207416282c30ab6 0xbc419d881d0c2e) (w 0xb3c0098321135a 0xf6c54c801f00e2 0x9c446483988003 0x3a41e582490086)) (q (w 0x7c0cb855c8027 0x282c30d404387b6 0xf6c00f86590ece 0x1f0c13c40438086) (w 0x26b4176827711a2 0x10c0cb821b8642 0x196c1ed801f01ae 0x600089ed0087)))))) (q (q (q (q (q (w 0x1a220cbc00f0a81 0x150c2a084d9143e 0x86c1ed801f0002 0xf6c00f8071059e) (w 0x166a10dca9901ae 0x157434442258aba 0xf2c10d87630002 0x1c4167804301ae)) (q (w 0x17ba000c3db003e 0x10e2c6800f1486 0x86e2c6800f0c81 0x86c1df80130b95) (w 0x1d9c19c85ef0a9a 0xf6c00080d70086 0x10c40078a0a8027 0x4c2f782390b1a))) (q (q (w 0x1a0a000c3db0002 0x10e06b8013934a 0x86e39380f30fbd 0x35c00082410085) (w 0x10e3ab89568003 0x8e62c983bf0b11 0x64a178c15f1199 0x24bc2cf433b834e)) (q (w 0x16c417c85248733 0x25c04a84de85f3 0x8cc2aa866487b7 0x14f22aac001003e) (w 0xa3c01b453d8cf6 0x155429e8232806f 0x64a000c001003e 0x1a8c00142338352)))) (q (q (q (w 0x3411d453d89ca 0x7cc0fa826c8aab 0x28c0c484aa8ab7 0x1044884189814e) (w 0x196e36e86868c83 0x1e0c02486410cf1 0xd0c1a283e68c83 0x7f40f986448ccb)) (q (w 0x19ee04f84e30312 0x1db4351c041114d 0x1ab63c1864107a6 0x196a069c0d31429) (w 0x14ac035879b08ce 0x176c02088610106 0x83c19682bb0bca 0x243c2f38283050e))) (q (q (w 0x1974320885b0b6e 0x12434f87830d5a 0x5e22edc0490cf2 0x1e6c03881ab1092) (w 0x127c020808300d6 0xaf419482ed094e 0xbf4295868f0d0e 0xa1c2db820f0bb6)) (q (w 0x1ab43c182830d3e 0x12433c80490cba 0x22c26f4049920e 0x21c04884e08117) (w 0x22e04584fe82f3 0x6ae27b80910a2d 0x8aa141c0a50d21 0xa0a24fc0990146))))) (q (q (q (q (w 0x3ec0164283813e 0x1132028c04d00a2 0x15400440fb8daa 0x18aa004c05900b6) (w 0x1704107405586da 0xe9c4d840598c12 0x22e0bc808a80b7 0x5e628280870a45)) (q (w 0x1882253c0490965 0x17da259c4c10972 0x115c07d44438886 0x12e425d861e81f7) (w 0x143c043852c89bf 0x176e024880089c3 0x1caa190c0490641 0x48c42a462b8cfe))) (q (q (w 0x244279464189da 0xfaa1edc3db0a22 0xefc2d4465b93aa 0xefc2f7465d8b3e) (w 0xde443d45ef8b96 0x16bc21885a88d0f 0xa6614c83308d23 0x1d7a34fc04912fd)) (q (w 0x12fc2d546ad931a 0x1d844b446b18976 0x12cc31346cb830e 0xc8e02483228d9b) (w 0x21fa36ac049003d 0x4bc4b446eb878a 0x124050801e8dff 0xba602482e8803f)))) (q (q (q (w 0x1c262cf84c50bad 0x1b46368899d0b55 0x11ca385c0330099 0x225a239c3a7078a) (w 0x2b0c307470d8406 0x168c047852c8e27 0x131c26585aa8e2f 0xf6c32885a48e3b)) (q (w 0x175c26085d28ca3 0x17d426085f08e77 0x1fc26187768e7b 0x1864260861480ff) (w 0x130413f84fa8e87 0x1d3651c859e8e93 0x16c2329c6530b55 0x1b1e3638627098a))) (q (q (w 0xfba3abc1d51115 0x1b321f7c9711036 0x12fc2d144df89be 0x12417346cd8bee) (w 0x1d7e4e7850085cf 0x2ee1ea80bb06c1 0xd8635887850b61 0x2472358c0e50135)) (q (w 0x1d860ee8121034a 0x1db652988c70c09 0x17323b0c76103c1 0x32c170474d8e9a) (w 0x1b0e19e86c28edf 0xc92160c0490581 0x12417543258092 0xb1602482c485d7))))))) (q (q (q (q (q (q (w 0xb0a163c049058d 0x12413142c38092 0x996024826484c7 0x99a130c04904c1) (w 0x12442742678092 0x1e0e024884a8ef3 0x88a1bdc04906f5 0x12400a42238092)) (q (w 0x1e160248878802b 0x20da3cac0491359 0x1243b3479b8092 0x16d602485b48ecf) (w 0x1efa3cec0491051 0x1243e947a58092 0x5ae024816a8f63 0x1b2231fc0490c7d))) (q (q (w 0x1240f246c98092 0x476024811c83cb 0xa2220c0490881 0x12400040298092) (w 0xed602483b48003 0x91a06bc04901ad 0x1fac31240498092 0x91e26384bd0c3a)) (q (w 0x1ede12c8839043d 0x182c33b831f0549 0xcbc14583c90b86 0x22ec39f431f8516) (w 0xb6c31c83770cc2 0xc7e1e4828b063e 0x114c21180cb10d9 0x18e41bb80fd089a)))) (q (q (q (w 0x18e630582db1026 0xcce30585c30665 0xec441c83b50be5 0x179419982c9054a) (w 0x170c305849b0c72 0x1cc44b6431f863e 0x21b422581e9035e 0x4d409d83e71072)) (q (w 0x21fc3a782590282 0xcc419782a505b6 0x12fc2d685c30c16 0x21b218fc31f0c4a) (w 0xcce410804713ea 0xa5c347842111a1 0xc7c2e1860b0552 0x12fc4ec85ac8763))) (q (q (w 0xf7a1dac3b10c4a 0x61421243df86f2 0x21b409d83b4884b 0xaa416c83df084a) (w 0x16b42e1860b063e 0xf141d88625097e 0xec60fc8830863f 0xed62f484bf0b41)) (q (w 0xf7e30d84bf0b51 0x11da160c49b0581 0xac4204442582a6 0xa140f980548813) (w 0xd041544285896a 0x12fc2d3444b83f2 0x12fc2ce46398c26 0x54c20447bd8b8e))))) (q (q (q (q (w 0x176401884fc8f7f 0x167a3e1c9e1097e 0xc7a3e4c5d9097e 0x85c163431f8f16) (w 0x88611085548f97 0x18da2aac49b0589 0x85c162400b8016 0xa9c17b87848c6f)) (q (w 0x1f4617985f28f9f 0x20423e9c1a50ead 0x49422887db82ea 0x4f444084f88fcb) (w 0x14641d5889f0242 0x16b40ba816310da 0x2acc229882f0d0e 0x1e5c1b684ad0936))) (q (q (w 0x4f61b685c30c16 0x28d21d5c291148d 0x1c7c00a413d827a 0x216a3f4c1750242) (w 0x6b4378862508d2 0x1fa40ee47ed8a6e 0x11423f4c1df0eae 0x8723f7c17d1322)) (q (w 0x2ee44180bb05b6 0x228c0f680f910d9 0x9aa10ec181106a 0x60438d87f7836a) (w 0x1b843ab857e8e37 0x1ac01080870de2 0x273c3be80330a6e 0x28d409e861d0936)))) (q (q (q (w 0x14da378c51909b2 0x268c0d6859700d2 0x1892034c1a509b2 0x126c3ab8069110a) (w 0x4f430e8129146a 0x146437884f90122 0x7438a86e080d3 0xf5405f80bb007e)) (q (w 0x7643788069002a 0x136451a813d095a 0x26fc149877280d3 0x59c0e080bb9262) (w 0x273c3be821d0032 0x228c0f686ab0e36 0x136403485ad0302 0x28d409e85c30c16))) (q (q (w 0x20c14687cc80d3 0x12ac35580410e36 0x182c0c088a303da 0x15fa0e0c3d30b86) (w 0x1b8423e84d10fca 0x843f683dd0b2e 0x136412287cd00d6 0x18742e1860b0106)) (q (w 0x7042d683d310b6 0x8609e8a3500d2 0x1a4010804109b1 0x18d42bf40218916) (w 0x4f643f833080d3 0x1c7c0e0c6ab1145 0x5ac00a85c30c16 0x12b401086010936)))))) (q (q (q (q (q (w 0xa4e51a85ad0302 0xa4c24d86d50b59 0x5f44c8880e8527 0x180404a851888fb) (w 0x288a31ac2930042 0x1e0c19084f9139e 0x1bc601086010936 0x1bc20b4c16911e1)) (q (w 0x17944ca84d90c6a 0x5f40b446f18042 0x1de15f807d00ee 0x5940de886f10d9) (w 0xbb43e880790c4a 0x9c03b86fd0ef2 0x28d4149860100ca 0x122c01085e5132a))) (q (q (w 0x14dc55e877880ef 0x265431a82930c02 0x9f203ec0210bca 0x8430082770d46) (w 0x1f403b8325078e 0x136431a86010936 0x187401085e5132a 0x1f1a010ca350de2)) (q (w 0x10844174077878e 0x20e407e807680fb 0x5a61de84a682cb 0x84253427d8c3a) (w 0x13e404985188527 0x1462049c4d9139e 0x24e04985370112 0x165a192c9cf09b1)))) (q (q (q (w 0x12cc36a44218d3e 0xc04311830307b2 0x1804197860b0b86 0x91447344b38126) (w 0x21b231ac3d7008a 0x78e0f189f50dfe 0x78c1178635099d 0xf6419280930c02)) (q (w 0x1b520f1c5c30966 0x25b231ac6230982 0x21b41cd86f3096a 0x251434081c30e62) (w 0x95c433806700ae 0xa9416c824d04aa 0x18bc049860113ea 0x78c30585c30966))) (q (q (w 0x19f443641c38c6a 0x1e0415d802b037e 0x11c2e1860b09b6 0x18040e1861d0666) (w 0x1baa015c3250126 0x12e436a41bf8282 0x188c01583030c4a 0x18040e1861d0666)) (q (w 0x25f436a402b8126 0x8c430e84bb0387 0xc0c395862b0c4a 0x182c015832d0662) (w 0xae04986010b86 0x10820f1c2d90da9 0x840c281e9035e 0xe8c36a821d0776))))) (q (q (q (q (w 0x14dc04284f908e2 0x8762ea802b0a32 0x170c30588230da9 0xcb2192c0930c02) (w 0xc944b582fb03c6 0x24c30085c30c16 0xac29b808509f2 0x78e10e86250a32)) (q (w 0x12ec31188770c49 0x18042e1860b0982 0x242c36a421d8126 0xec14689df11b2) (w 0x170c305821d03c6 0x21427c80930c02 0x78e28c802b0a6e 0x6fc43680ff0621))) (q (q (w 0x285c39c87710662 0x78c30e81450536 0xac29b808509f2 0x24c30085c30a32) (w 0x1ac23786b88057 0x165c469857e83c7 0x187210ec00f03aa 0x841818a170f4a)) (q (w 0x13e40498601043a 0x146404385370122 0xc961db802b0b5a 0xc9431284bf094d) (w 0x14dc10e8021076e 0x146404884f9010e 0xa4a192c02b0b5a 0x13e40438537043a)))) (q (q (q (w 0x16b425f85190122 0x1f542ea43338056 0xa6411483330786 0x182c17e872b12d6) (w 0x13e404986010b86 0x146404385370122 0xbf6192802b0b5a 0x285c30e83bd0665)) (q (w 0x13e4049860105fa 0xac2d685190122 0x1874264816885fb 0xbf43128303142e) (w 0x24c300821d0042 0x21c29b809109f2 0xbf601585ad0a32 0xbf400a803911cd))) (q (q (w 0x14dc10e85c3064a 0x146404884f9010e 0x1c2a10ec02b0b5a 0x8dc1d1821d004e) (w 0x278c181872b0652 0x24427c80870a6e 0x180401585ad0a32 0xbf630585c30126)) (q (w 0x9e013806500f1 0xe8c24981bd14c1 0xae4013821d08ae 0xbf4197896b0576) (w 0x21c27c853713c6 0xac2d685190122 0x170c30580930c02 0x170c22b89c0804f)))))))) (q (q (q (q (q (q (q (w 0xac0de83a28057 0x266400a402b94c2 0xaee0ea87a4843b 0x146217ec2370021) (w 0x188c2bf80270d26 0xcce16785e4864b 0x7542cb87450b59 0xac5104421801e)) (q (w 0xb2401084a70ef2 0xadc21083bd0992 0xae04985f30572 0x14640d2817703b5) (w 0x180416c84930c46 0x108426481250056 0x1872015c2b9056e 0xadc15c802b11a2))) (q (q (w 0x21b44a183388057 0xa3c0dc81bb1362 0x284c239829504a6 0x13e430e83c5074e) (w 0x182c0908123024a 0x29841d184570b86 0xa561de82ba8127 0x91e26182470c45)) (q (w 0xb2416a83f90b5d 0x53c28384ad0952 0x168c15381e302da 0x24ac3c385ad0b42) (w 0x16b42d1881d0a86 0x168449585430f0e 0xaee3c185aa8573 0xb121fcc2a7058d)))) (q (q (q (w 0xbdc2da442185aa 0xd8e1ea83628927 0x1e3a08bc8e3022d 0xa9c17344b388de) (w 0x3c15c85848b6b 0x18ae16a8a408573 0x13a2133c23d04cd 0xaec274463588b2)) (q (w 0x1a0613b87948577 0x14a35cc45f094d 0x1b22375c0f901fe 0x1fc42a546f185ee) (w 0x1e5c41746f380e2 0x2ac26b46ff86da 0x136c12787b68e17 0xa4416c82db0792))) (q (q (w 0x18e436387bd054a 0xb0238ac68506c2 0xb2418f86cd054e 0x1a141b086c7076a) (w 0xb0638a83b513ae 0x1ef4160836d0f2d 0x1a1436383610c72 0x20ec18b87c88583)) (q (w 0x1e5c366836d0b52 0xb6416d82c9063e 0x18e436387bd076a 0xb0425f868506c2) (w 0x18e431d873e8583 0xb04363831f07e2 0x16d231dc68506c2 0xddc10f86cd047a))))) (q (q (q (q (w 0x1cfc17686550c76 0x1ef424c828b0792 0xd8418f83f10c72 0xed416086850d8e) (w 0x92e127824a843f 0xdde2c284bf0b35 0xc7c15387850a49 0x16d634286c706c2)) (q (w 0x16d425f87850a75 0xd8418f86cd054e 0xdda25fc6850d8e 0xcac17684bf07fa) (w 0xdde34283b50582 0x1ef41bb86610e55 0xc7c1f886390656 0x1b1c1b082c10d0a))) (q (q (w 0x12fe18c83de86ef 0x9dc10f87c9076a 0x21cc41645b5805e 0x12642da882f081a) (w 0xb04363831f0936 0xd841bb8297043e 0x1b32206c6850f7a 0xd8418f840d054e)) (q (w 0x10361da86850d8e 0xbc206836d097d 0x87c3e483b50d8e 0x10361b0837704ee) (w 0x25b44d3817d12dd 0x9843e1823d002a 0x1ebc40284510632 0xa6c13b84a1093a)))) (q (q (q (w 0x85c15482bd081a 0xb041f8865507be 0x18e43de821f0f92 0xd8418f83b506ee) (w 0xb0419686850d8e 0x87e1b083c50d0a 0x1c742ff84c90b49 0xd86476821e8583)) (q (w 0xdde30e84c90b59 0x1c8c10788390f51 0x269410f42898512 0xf7e19c8726876b) (w 0x103651b84c91241 0x12fe36882db0581 0x16d63bb84c51241 0x18e62ab84c50a85))) (q (q (w 0x83a201c4650805 0x16426485a70b3a 0x168c26485f08c77 0x168426485e28cc3) (w 0x167c26585cc8d0b 0xed416046c786c2 0x1c56233821e8d9b 0xd842d982a50e11)) (q (w 0x16fc15247098d9a 0x1b342d484c50c32 0x111426285c48e37 0x1d6c24784db0da6) (w 0xca41ec821f08e2 0x18e2247c6cd052e 0x119c2474639800a 0xf2c10f89d307d2)))))) (q (q (q (q (q (w 0x87c39685b487d3 0x193a247c6cd0652 0x1a841428915055e 0x112c3a880b5054a) (w 0xc7c16c89750de6 0xf940968131091e 0xd8410f849b07d2 0x1b3414883290592)) (q (w 0xa141d3821e850b 0x83410088a8850b 0x8063668291043e 0xabe31c860f09b5) (w 0xf961b683c71435 0xc41f283190e35 0xaa400285b7000e 0x5414d82770e12))) (q (q (w 0xabc14884a1050a 0x87c23886d3098a 0x1b3419483d9052e 0x51c25a89d28523) (w 0x87c05680b10d42 0xabc1008290855f 0x1b34194829b050a 0x2b405885b48403)) (q (w 0xbfc45042858166 0x1c5414288a90523 0xabe366821f0c72 0xd0c222868f11a1) (w 0xe9c13c83c50c86 0xabc16d8201043e 0xabe10f84670d9a 0x8063668201065d)))) (q (q (q (w 0x8041f4c41d0d1d 0xfc418f8639050a 0x806366821f055e 0xb0a142c4c90c29) (w 0xa142d442af854e 0xb0e4b5832e850b 0xd842cf84c90ba5 0x112e4428284888b)) (q (w 0x20cc1bb8661062e 0xbfc34282c9075a 0x12fc36882d90c76 0x804222821f0d9a) (w 0x27844f280148403 0xd84250849d04ca 0x3644f0810686ef 0x27941cd8015024e))) (q (q (w 0x119c1b084a1093a 0x52083c5ab043e 0xcb416041278cea 0x121c45a448f8402) (w 0x80410f848f0d1e 0x16742d382c10da2 0x87c23d8376890f 0xdda23dc4e904fe)) (q (w 0x1134118832b0902 0x1e4c1cc863b08f6 0x87c08387e1090e 0xb04368820106c2) (w 0x41e2d584e904fe 0x9fc1b0839906ed 0x87c23285ab09d2 0x41e10f8107110a))))) (q (q (q (q (w 0x41c1bbc2991189 0x80416085a70b3a 0x85c1304107843e 0x13a413f8685093a) (w 0x8f42d5820106ee 0x87c16085a70b3a 0x41e10f844b020e 0x127413280310439)) (q (w 0x17041bb84f70942 0x87c10082c10c12 0x112a10ec1070992 0x87c342821d042e) (w 0xcd41a68284843b 0x1b3c4d5836506e6 0x1b4424e849b08ca 0x18242e082fb0d1e))) (q (q (w 0x123c08384c90402 0xe7211ec21f0582 0x1fe2130c49d04ce 0x98433880e3088e) (w 0x2dc3f7840d075e 0x279400a803106a2 0x13dc250849d0936 0xce4142820106ee)) (q (w 0x1a3c368837d06ca 0x1704160821f091e 0x119c08384c90c12 0x60c1104261843e) (w 0x9dc10083770da2 0x18242e0868f043a 0xb0424781070992 0x9842298361043e)))) (q (q (q (w 0x221410086d1047a 0x3440064221843e 0xa141b984530476 0x9dc1108211042e) (w 0x1b441008377043a 0xb0410f848f0d1e 0x41c26486090b82 0x2312006c3b50d0a)) (q (w 0xd1c15440d18cfe 0x41e417807d1072 0x173c36380d10889 0xd84100800d0b66) (w 0x1ac16b400d843e 0x163c394852e8403 0x2842108c00d0b4a 0x190c129421d868e))) (q (q (w 0xf6c2d2421f874e 0x9344d84221924a 0x1184253423b872a 0x89c1ad423d801e) (w 0x12ec2ec4227905a 0x9860478322849b 0xa2133c5b71381 0x7b40c085e70972)) (q (w 0x1c411681450bd2 0x285c0df83308053 0x143404485dd0536 0x1dc40d9854b0a56) (w 0x16dc0a28a5b0e72 0xf1409e41b38052 0x2542ee829b142e 0x14340d985a10b6e))))))) (q (q (q (q (w 0x6dc2378266837f 0x230c01481bf0286 0x1432014c1b30b42 0x22606e852b0112) (w 0x59c3be80190175 0x228c0c0868d0cf2 0x12ec04485dd0daa 0x16dc06e822d0bd2)) (q (w 0xa601485e30bbe 0x296c41a88af0a95 0x1f042d040298052 0x1df433c40898052) (w 0x14ac014807100ce 0x29c42ee40298112 0x130450c40898052 0x2ee2f386d50a96))) (q (q (w 0x114c194898b10cd 0x5c02086d50602 0x19e425d82450036 0x21429581c70bd2) (w 0x13bc2ef85b70a1a 0x19f42f180890052 0x6e0bf81ed019e 0x27bc29580850a19)) (q (w 0x6e01484ef0036 0x228c0bf817b0175 0x6e00d81eb03d2 0x13bc00d89eb0b41) (w 0x34190401b8052 0x2260b087528053 0x247205dc2810645 0x36e06d81b10256)))) (q (q (q (w 0x1d8206ec1851479 0x11bc0a1c0e707a2 0x11e431788868367 0x2ac1d3846f092a) (w 0x6de19c837104f2 0x6fe40784d707c5 0x7a423483a707ed 0x99e0da81ea845b)) (q (w 0xcea142ca3f0b59 0x21fc19742c180c2 0xca61df84a685af 0xf4c19888d5136d) (w 0x9cc114874e8677 0x97c175434d84e2 0x178c39e855504bf 0xb24176849905b6))) (q (w 0xb1424c825e85d7 0x1742f885e304bf 0x9dc19d80830ba6 0xcee16482ed0936) (w 0x1704181830109bd 0x1a8c32f0c12 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1117019160016003169),(1,1026919682631073931),(3,9664806928),(4,1115157053278122909712430984547847744784637969),(5,5050919227134547062969875196919976),(6,1572993),(7,516155),(9,16174760059),(10,11677450286),(13,704545),(14,1071953480082833547),(15,138555109933249),(16,16241320050),(18,75566645439067178522755244),(19,16241279009),(20,864744460943818784),(21,626473226671329863322577674287),(27,132505043869835),(30,8781582527024762052753),(33,9224245838549129486490),(35,132504104575133),(36,21270122678718304475071195484671901728),(37,1532079),(40,62871669594184056575180936),(42,616566986126441793166587314370),(44,1080980472493310064),(45,76473782548160517324259532),(47,1085464278965002406),(52,599215572010157218385327554577),(56,12886425686),(57,1908873),(59,1121528813870252208),(61,810742502202146832),(62,9335174030110903435477),(63,9150593965844059193473),(68,136904768463029),(69,85771571175457),(73,8928778137106114813999),(76,13020487818),(77,13020520586),(78,13020586122),(79,1859722),(80,138555109933185),(81,13020504202),(82,13020536970),(83,13020602506),(90,107214464712872),(93,4722875442960026304529),(96,126455515512999),(98,75566239389998634444882090),(99,13423141001),(100,136355079839911),(104,9335137994166656237762),(105,8929296115395498295465),(106,1080969473349263407),(107,1117024664419303521),(109,75566645249897852298453165),(110,1121529913448865973),(111,9187564022333110132913),(118,837765199746654346),(123,1067478468093370536),(125,621521163913794005111881080892),(131,626472924403067049813839904962),(133,9224241334399343648935),(135,76171477310776463539830844),(138,133603280773290),(139,5111642646223656232253289531670670),(142,132504104566830),(147,1044962122310074414),(158,72846562295391919676080304),(161,5071082778171899337439676534816800),(171,73148498426729669305155752),(172,12953551029),(173,136904432885932),(178,1121528813870252205),(180,4722915986902954262575),(181,106111462809647),(188,837755296960430113),(196,136352462536842),(198,105565599522880),(199,562985691509047338),(200,549472143847866394),(201,549472143847800858),(203,12483379263),(204,9150454359204419666040),(213,1080943082922844193),(217,480377258981731452863713312800),(219,5132048865549080110814505742065833),(223,76171514204273961841655988),(224,9187519005578558316719),(225,127557845917824),(228,13892796561),(233,864793389546553377),(235,127005338222731),(241,12550815883),(242,8486033761890248351823),(248,139104530260149),(253,4464575984433388576793),(256,1139536062601035915),(264,554655172902083275097735888928),(265,75566756128538821578539185),(266,15235145894),(268,16617195862012337906097615703833329682),(269,9335137993064728445102),(270,76473745672688416541237442),(271,626473226634530959020047007932),(272,1008911880117420065),(273,576523981604839483),(274,76169189261416255499747360),(275,71939646596776409890930882),(277,74962256325246109491724454),(278,9335137974922719486133),(281,4612235493320014774298),(284,1035941176476033082),(285,9224444023323630379214),(286,576525631207882811),(288,1974459),(290,10537255051),(291,1089977221353717857),(293,121509860958346),(294,1135020364452995150),(296,1126030763894612138),(297,626473226450018471840713294012),(303,2616723020528988389356559166726170),(304,4722803382616404271133),(305,495439944778072078),(306,495439944778039310),(307,139101174456496),(309,9298280515572386455729),(316,139104396050640),(318,599235519286216917704679866415),(321,9298285045013825470602),(322,133053792870464),(324,75264524664629064743116994),(328,76473782579687914745897165),(329,8928800659505587011646),(330,549504033309073455),(332,123709555286161),(334,1008923428546789520),(336,72543814259588907627249807),(337,1035896640617848925),(338,9187505493132019597506),(340,8892357587952331268290),(341,1736915),(343,531487984055943255),(344,1777875),(348,12885426239),(349,72542633375173733511594016),(351,846775696529506444),(352,4501415417289308979229),(353,8412728728488221622417),(354,64877092331590),(355,64877025181766),(357,133603213639846),(363,72846562295389720652824752),(367,136354543042760),(368,76473745663680668939780273),(369,1126034063570518228),(370,508960090113040416),(371,549489738181656650),(372,549489738181656602),(373,39881403962943386818983918639348572186),(375,133603213525146),(376,1139548159443640499),(380,9298023790046486437952),(382,14563999881),(384,9187505493131415535773),(386,9335079443521531822237),(387,126457730162827),(388,133606166577325),(391,133054732394574),(392,8301971678660090011788),(393,508960090381475872),(394,71939498851664492104089720),(395,4243215057748501389391),(396,463918595744325646),(398,927843786075037774),(399,1121528813466951794),(400,576514084792107040),(401,576514084792041504),(402,9150675027334924214337),(403,1117015865373171770),(404,4722915986902283313214),(409,1089937637928345689),(412,16242229475),(413,4868370108225411105081405911990353),(414,124806650757288),(415,1089995916877168809),(422,71939498977782876071387278),(423,1026923531391565992),(424,8855450579656489574512),(425,9298280542510689689769),(427,131953946124400),(433,1040455772025512102),(435,864776896872423488),(436,869297544769167533),(437,1139548157698859165),(439,126456320450662),(443,9335079445721628819601),(445,5050916748228279694518374927654944),(447,8412728726838685819080),(448,1080992019110232232),(449,1089973376754507945),(450,8781523974182225141926),(451,131956832059503),(456,1089994267609227360),(457,869295894897729693),(460,1035941176878358592),(461,1126032963588931754),(465,16913416315),(466,8855306451275415355536),(469,9335174030110903509197),(472,137455330025667),(493,123154966519841),(494,75264044999737504878420162),(495,1139543762806816938),(496,9335174022963675128002),(497,1121528813870317752),(498,136905372786883),(500,76473450448213248235479234),(502,8892402627797768069296),(503,74962293209714411527741616),(506,13624287371),(507,1139548160517415093),(508,531487984055935046),(509,131948912320601),(510,1949883),(512,4888650044064862661540323073261762),(513,1139544862452629714),(514,1089998116370202793),(516,1099011914909556914),(520,16779190447),(521,139103590383803),(522,1139516821147566234),(526,139104395927753),(527,1071986468854390954),(528,545000431936913433),(530,8965946380572113043576),(531,1139547061408506029),(532,7674746360701922713739),(533,623997044361407791257462669479),(534,12953493661),(542,3800421136337515962385),(543,508942495779250208),(544,869298643609649198),(545,1134992876326314011),(556,4169428079254035374094),(569,139104395796656),(571,6789212565475876470904),(574,1121528813870031014),(577,9298240000218438680622),(581,16644980855),(585,5071204093573932203134266942660634),(591,74962256325246109491937418),(593,76171551088753260402933930),(595,576527830432464958),(597,13020627082),(599,136351925100664),(600,1139547058120122541),(601,102816284008602),(614,136351992471672),(615,9150666048179390709904),(616,9335079445721628926146),(617,127005942481071),(618,15436169318),(620,16241475698),(622,38690238436167345779466269),(623,138555110064257),(624,85767947296801),(625,1876106),(626,71939498851661743459262606),(629,1135043453593067613),(632,102264246067216),(640,1130520),(655,10470113308),(670,589328374592813001318297878667),(671,1040433780853473446),(672,12483379258),(673,12886032448),(674,11745411211),(675,13825556558),(676,136903225057464),(677,98967590600790),(678,1130586),(680,15033516128),(681,16107257968),(683,16644128888),(684,6530899563708252807182),(685,130855844044995),(686,563003285842886688),(688,4243165518152532975642),(690,1135006073687965820),(693,127005942497455),(698,1135033563760001135),(699,136902151209136),(705,1035951073422860384),(709,1089977225179422889),(749,977351494393888800),(759,126457662529626),(788,8264925050529462878257),(789,7084094723087137243161),(790,1080966173405634672),(791,1026942225639678146),(792,12483379323),(793,131956831797359),(794,475412500584520231465588883470),(795,531481386784841807),(798,15101239504),(799,4722915986902954598462),(800,4178532942866069179476275097886752),(802,614090803816416130059610947782),(803,9150675054827546828889),(804,139104597057709),(805,9335133471322555146352),(806,102816082608270),(807,1035926881885814886),(808,123158188392481),(809,8855301932278463569979),(810,623997044361412295409798979800),(811,1116991675178483831),(812,105565599940671),(813,596759038729620383174513614880),(814,1035941176878686272),(815,16644882551),(817,102266258858047),(818,132507124932816),(819,1085495068646342861),(820,126453099126831),(821,13892821131),(822,4169428079254035619857),(823,56219589056120070854795296),(824,1139548161054187691),(825,85221479514136),(826,127558852821167),(827,132506252411087),(828,1130582),(829,9150666055327893946506),(830,16174817449),(832,941318849084194848),(833,16912957563),(835,136905372663977),(836,16912564348),(837,102265118744634),(838,9298028310144627409052),(839,9335079445721964413122),(840,1117019164310954048),(841,4464621008332886638617),(842,9187577558970179903655),(843,9597304910),(844,16778911919),(845,1085481323207377038),(846,8412728724089973891266),(847,576527830432464955),(848,139105000005852),(849,130855844044939),(850,105562378281017),(851,139101174358189),(852,13892796555),(853,8523422688884410425519),(854,9187577558973267247304),(855,1071970522580246698),(856,106665178685611),(857,619041957887136183331786711213),(858,11745312907),(859,1139547611231617208),(860,4722897970854976249918),(861,105562713473088),(862,78624410157102),(863,12550627418),(864,133053792837696),(865,76473745663674068514472104),(866,133606502359210),(868,4501523518525920698394),(869,136903694753961),(871,1139547611231748312),(874,16644579456),(875,136902151127206),(876,136355549806721),(877,1121524411997741135),(878,4612231017210325721117),(879,139104395731117),(880,127005338452110),(881,1126032413161791658),(882,589328375773548755368344617158),(883,1134992872366907451),(884,9298280542513306992820),(885,936852637952909448),(886,75264524628598619060584605),(887,8486340029205837258813),(888,37783433386475137605541914),(890,9297942725251046023214),(891,927847083804196911),(892,130857387450534),(893,11678072878),(894,1121528813870096557),(895,75264635367613155478610114),(896,562999985160208413),(897,16241320039),(898,1126006022265544874),(899,16711983288),(901,1135041812513890473),(902,123160135016604),(903,1126030762283868333),(904,1135039063399211180),(905,136354878759031),(907,864776896872398881),(908,7084382987553988771984),(912,9335133471322622247056),(914,1597526),(915,139104396001450),(917,8412728729037172129949),(918,139104395952309),(919,5276264235128024588330),(920,102266259734699),(921,1117027414004408500),(922,1071960626908471438),(923,6973445756352802979872),(924,132504104698001),(925,1117024662808698958),(928,136904298856649),(929,1117024664419311718),(930,9335178535359059861691),(931,134156727894203),(932,9150233649832362909775),(933,7084252354570109820987),(934,8265069192108703334433),(936,927840490828922958),(938,9039931536143424225474),(939,4722875425365692899360),(940,37783433413511580656353362),(942,75566645394017988109516938),(943,10537279512),(945,16980533486),(946,1013423729169449105),(947,12483674158),(948,1085491219147604166),(949,1071986468854513851),(950,138554573062273),(951,76473745663680668939722921),(952,12953493680),(953,7674746360701251584139),(954,139104932921525),(955,1116991675178483832),(956,436899747295928352),(957,9298280542513307254996),(958,10335953035),(959,1139547611231781052),(964,139102986395821),(965,1990897),(966,12953518253),(968,15101296841),(969,9335174029561080512725),(970,544988887132012576),(971,75264524646614667106132162),(972,56220806559247735596744762),(973,436899747295928349),(974,4612217506412920422462),(975,1139516821147631786),(976,1139540462862344379),(977,9039899997201130422428),(979,14564311239),(980,126457797533901),(981,553978492321464352),(982,4538335941879778246681),(983,136905573990569),(984,4722915988552020713534),(985,133605831098555),(986,9187505493130475708561),(988,4612217503663067455550),(989,1026919683100868776),(991,1099011914909556917),(994,616549754653358691810852618290),(997,531481386717691983),(999,4612203982418153529373),(1001,6973445782741283364896),(1003,126457729892491),(1004,2072687),(1005,76171181906078687809724464),(1006,2048241),(1007,9335137993064527020204),(1009,1035929081311772840),(1011,126455716888743),(1012,571986935774972421884195864608),(1013,139104932995265),(1015,136903694655654),(1016,1139547609687875765),(1017,1139547611231748280),(1018,1135044011537080521),(1019,1121502422772441265),(1020,1089973376754548902),(1021,1990894),(1022,1990863),(1023,2048207),(1028,16779157731),(1029,1094473127419191359),(1031,1121530463808970936),(1034,1089974474453770331),(1036,936828446616674440),(1038,63228026224727),(1039,9224444023323630477517),(1041,9335174022963675136194),(1042,136905506881717),(1043,1990887),(1045,995357646566055968),(1047,1121530463808970968),(1049,1139547611231781084),(1050,12953395345),(1052,1121528814205984976),(1054,134156727935186),(1055,1080992019110232231),(1056,1139516821147680944),(1057,896281203543048279),(1058,4464404833902377828377),(1059,1071983720075477158),(1060,136905573990593),(1064,16980123829),(1065,1035929081311797422),(1068,16779190503),(1070,12685058214),(1071,1126003273486450845),(1072,120956816359563),(1074,126457662529583),(1075,990908476791406732),(1076,123155033882652),(1077,1139544861982597307),(1078,1089970077414260850),(1080,16779190479),(1085,136904768684201),(1086,1085498366040080557),(1087,72846562277375322143342768),(1090,2072807),(1093,38689795484596856615723040),(1094,626472924476817976968210743453),(1095,113811802939530),(1098,132504104689837),(1101,9187564041576979857602),(1102,4611978784841914384401),(1105,16711688380),(1108,9335137994166119268546),(1110,76473745650164369412497576),(1113,837755300987248698),(1116,9150368735829206351897),(1118,76473745663672971955732649),(1119,128106058154153),(1120,9039931538342447481026),(1125,1085463729074946190),(1127,1139540462862303419),(1130,15436816583),(1131,1017926778034184330),(1132,123709823770769),(1134,8892393607401084952716),(1135,6161707950666083065870),(1136,864744460742484032),(1138,9187577558973266985127),(1139,1071963375687286922),(1140,13893132463),(1141,72542670466864250772357264),(1142,2072783),(1143,76473782561663618685304988),(1145,1695931),(1146,15369437304),(1147,596750272947444991838423187624),(1148,33248374904215516744040465),(1149,75566756074482430366826634),(1150,8929093425371431690354),(1151,106664977285258),(1152,9187564047074940698790),(1153,123153020616792),(1154,68917073748281311054282909),(1156,68915929924028158407221423),(1162,98967590600794),(1163,71939498793112749145948328),(1168,864790096045736000),(1169,1085464278964977830),(1171,105564793724952),(1172,105564861489216),(1174,38689795484596856615796783),(1176,138553566240924),(1177,123155704971322),(1181,1026919682631073959),(1184,11745337483),(1187,11745222672),(1188,7084360467906450227263),(1189,127558852591782),(1193,137451571470475),(1194,8855301948225745174700),(1196,127558382714969),(1198,1126006572088516762),(1201,7195099482442733838508),(1202,9224444017824461447343),(1203,138553297805468),(1204,136902151110825),(1205,8412728724089973784721),(1207,1026919682631098536),(1211,11745222742),(1212,1026921882191233192),(1213,136348703596631),(1216,131956831346800),(1217,16644833369),(1219,12953444521),(1221,1080981022584717456),(1222,16711983320),(1223,113256207949902),(1226,1089994262777110615),(1227,1139516820946280621),(1228,2072751),(1229,16711983328),(1231,16779108527),(1232,4624946526731039330177480918401192),(1233,562985691509030944),(1234,2072817),(1236,4722929486155488034848),(1239,4722803382617142657056),(1243,114363102445710),(1244,139101174407344),(1247,75264635309063060177043649),(1249,9187505493131415617730),(1250,4612231017210392829981),(1251,105564861718592),(1252,837770697841623155),(1254,131955220668463),(1255,10537279627),(1256,7084252339176946802713),(1257,132507124932784),(1260,16711688368),(1261,562985691509096480),(1263,123709555335313),(1264,7600923328665922953231),(1267,76473782494109624274878620),(1268,137455262777522),(1270,1990831),(1272,1121529912375124149),(1275,8412728726289198366865),(1276,105564794339391),(1277,138546787393625),(1278,3578961118364319481888),(1281,1139547611231649980),(1284,927827290380263451),(1286,4612194960923368480800),(1289,139104395854000),(1291,132506252443793),(1293,130857454854339),(1300,106664977211547),(1301,4612231007314721300512),(1303,1117025762320244814),(1304,123153557487675),(1306,16242229367),(1307,1080962878159519856),(1309,9224444017823588917418),(1312,864754356280025152),(1316,864793391291850816),(1317,1026919682966642856),(1318,1049464069583937707),(1322,1080963428250927248),(1323,138554706968699),(1328,16241868923),(1330,16241352728),(1331,9224466536920633409704),(1335,76471679380617293550944424),(1338,139101174341777),(1340,102261091672122),(1346,138553901154423),(1347,1035883995898519639),(1348,927820694115704847),(1349,1126003273486385309),(1350,1089975026156241062),(1353,1892539),(1355,68915892990001016466546833),(1356,136355684073591),(1357,73148867037304135663345696),(1359,113262180917326),(1360,131953878589552),(1361,76473745663680668939780263),(1364,8855504605810728960144),(1366,136905640911029),(1371,623997044361407791257596919988)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2577738 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a3c1e782eb0ba5 0xcc430485c1065e 0x6d44ae42eb84ee 0xbac02e80610b2a) (w 0x14d425a800d0b82 0xbae13b85f106a2 0x6c451b826b12d1 0x342e0895d035e)) (q (w 0x174a0d8c4df096a 0x165403083cf04be 0xb24176849b0362 0xd442f185f10a6a) (w 0x9dc19882eb065e 0xcc4197833b0102 0x1a32040c5ff04ee 0x6c6006818707fa))) (q (q (w 0x60412fc78d0019 0x340d88a3705d7 0x18242e0882306a2 0x15843fd861c8363) (w 0x178c2f882ed00c2 0x6140f481af0b2a 0x14d419781b1001a 0xcfc1cb418586a2)) (q (w 0x12140da848d0e62 0x214451b817f03d2 0x1ccc19786490ec6 0x192c3b1833110a2) (w 0x2040c284df10a2 0x2062ff800d04ee 0x5320c2c3d1083d 0x7600e811f006a)))) (q (q (q (w 0x1a5201ac4b5023d 0xd344ef414d82ce 0x228c13581ec8363 0xc1c447426b8302) (w 0x8d41c0433b82fa 0x2adc22780ab067f 0xa261d4828886c3 0xc821b2c2cf0641)) (q (w 0x1252199c0270666 0xc7c31143718fa6 0xc7e25d84b90c3a 0xce41dc87270c39) (w 0x50443643738c2e 0x58c436437d8276 0xe5e0f581e90196 0xe7650980cf04f1))) (q (q (w 0x19c4ae88150b71 0xed653081bd08ae 0x1036436845f1229 0x83c0d283ad119d) (w 0x115c049802b03be 0xe8c53084a90932 0x1d520efc5c30c16 0x107e3d08745075a)) (q (w 0xcac20f81df0509 0x182c53084570d1e 0x77e01383a30b86 0xb6c31180270d25) (w 0xe8c20e861d14ca 0x10740a1857e883b 0xb6c3118a6502ee 0x2984254849908ae))))) (q (q (q (q (w 0x15fa0a1c0270b86 0xc0c197441d9332 0x11164cc83a2883f 0x1b520efc14303bd) (w 0x170c17f8499054a 0x111e19883a30c16 0x111c14281430661 0x182c2e183a30d1e)) (q (w 0xf3c1fe8a608287 0x77c0a1832a888f 0x188a225c28503bf 0x10fc0ba817708a6) (w 0x8c428c843f804e 0x170c305868f0c5e 0x112c30e82850746 0x8bc118843e889b))) (q (q (w 0xa7c1d68370887f 0x18741d1849908ae 0x25ac015837686e3 0x115c532843f06e2) (w 0x9c1d185c30c16 0x112c22684470c3a 0x1cdc10f402b850a 0x12a424c8457052e)) (q (w 0xe8c1e280930c16 0x9c142802b03be 0x50e0a1832e8057 0x94c31782310385) (w 0x182c24c84570f42 0x298401581b50b86 0x7aa0e1c1430746 0x77e17d896b11d6)))) (q (q (q (w 0x77c129c3970e89 0x1f740a181c3075e 0x115c081802b036a 0xe8c2e1860b14c2) (w 0x46c061864c8057 0x67208dc0e707a2 0x10720a1c1b905e2 0x28a015c3a30056)) (q (w 0x29842e1811b007e 0x29843c4840c8147 0x39c05181430746 0x28e1d18a6108ae) (w 0x1cb43f883250c39 0x28e05183a314c2 0xbd418987ff061d 0x115c01383b50a6e))) (q (q (w 0xac30085f30746 0x50e17a82608237 0x125413b81bd0a6e 0x46c30e83a7073a) (w 0x126422b80e312de 0x17cc30583a314c2 0x46e051802b0c02 0xe7429b82770285)) (q (w 0x1e2424a886d037a 0x298424c8457074e 0xac30085f30746 0x9ec479830e8287) (w 0x298401586010373 0x28e05181430c3a 0xc8a0a1c1bd1515 0x14dc17a808f0146)))))) (q (q (q (q (q (w 0x126422b811b0286 0x18042f983a314c2 0x115c12940a38056 0x28c1428789036a) (w 0x2982051ca610746 0x15fa08dc3a304ce 0x46c1428093007a 0x9ec27c830f079e)) (q (w 0x9dc509861d0502 0xac30083a314c2 0x180424c83230242 0xf605182ed0056) (w 0xac30084990645 0x9c2049c0a305da 0xc3c04982770e5e 0xe3c1c4861d0626))) (q (q (w 0x18041d184a5074e 0xf405182ed0056 0xf606c84a9002a 0x92c3b581b71535) (w 0x170c3058447061e 0x3ac176802b0c02 0x28c1d1803d14c2 0x1874189830e807b)) (q (w 0x180401e83c5079e 0xf605182ed0056 0x9dc50981b90c39 0x29841d1802b0c02) (w 0xac30084990646 0x15fa08dc0a305da 0x115c0b5870511fa 0x46c01586010932)))) (q (q (q (w 0x13e20dbca61050a 0x25bc30e813f0176 0x28c176860b06fa 0x29840db80e30236) (w 0xa1401586010932 0x6d41cb886a8177 0x29840db80e30746 0xec13841b9850a)) (q (w 0x24c13b827b061e 0x52c0dc838f0712 0x46c015860107b2 0x29840db80e701c6) (w 0x1872049c0bb0156 0x6d405d8093045a 0x24e1d18a61050a 0x298407585c30135))) (q (q (w 0x1f419986228177 0x93c45481430616 0x2ec393839b0672 0x182c530849908ae) (w 0xbb401586010b86 0x1f61d183a70146 0xaf412781430615 0x38c1d784910736)) (q (w 0xe8c53084570376 0x23fa05dc0a30056 0x115c01e81a100d6 0x30c4aa85c314c2) (w 0x76403e80bb0292 0x115201ec11b0126 0x6f43d187790592 0x18041d18a61007a))))) (q (q (q (q (w 0x255405182ed0056 0x1f405d8149019e 0xc9408d809303b2 0x12c049807d0c3a) (w 0x26a015c02714c2 0xdac296403d81d6 0x217a03ec5b9010e 0x12644454093837a)) (q (w 0x26942f840a38952 0x115c532807d0146 0x111400a802b08be 0x6d414281a50952) (w 0x153203ec3a314c2 0x1f44a9802b08be 0x129a015c45714c2 0xf444b2407d8e06))) (q (q (w 0xa9c3e2881c8147 0x5b40a784370a9a 0xac33c815509b2 0xac25340bb82aa) (w 0x46e31984a681c7 0x129c0a1c4370041 0x52e10b83f88293 0x16b40dbca410b41)) (q (w 0xf2410e83e68373 0x77e1e389008387 0xae210ec46f0dc5 0x38410e41d583aa) (w 0x6fc1bc83390f76 0x1c1c0a881550dd2 0x129a0dfc0bb02da 0x252c1ef421d83aa)))) (q (q (q (w 0x68424481c30f4e 0x1a1c22780eb08d2 0x1ac0df820106f2 0x5c40b681550e0e) (w 0x17fa0dfc0bb000a 0x20742e541c387f6 0x8742be41e583ca 0x1f2c2bd4201801a)) (q (w 0xa9c00a84ad1526 0x15c42b987ff0ade 0x1d5a10ec46f0afe 0xac14a81430036) (w 0x342378953034a 0x1f140dc421d843a 0x168436085a3054e 0x6e6015821d0b5a))) (q (q (w 0x22141cd870f0e21 0x18cc4e686a30492 0x15f40a18201076e 0x3ac01581b90bc6) (w 0x9aa0dcc46f12a6 0x3ac2a281b9082a 0x5c40b68155029e 0x2ee05d806b037e)) (q (w 0x17741e181430d71 0x6e62e686010bd6 0x7b20c2c0e70309 0x23d44bc41338266) (w 0x1fe20dfc43b0302 0x16ca100c0c30ede 0x26344fb421d8ab6 0x93e34e8300845b))))))) (q (q (q (q (q (q (w 0x54c20d84091049 0x3c479856684a7 0x2ec45c881c84c3 0x986130856e84cf) (w 0x30452a83590ec9 0x2ac42e80df0112 0xf8403280230d1a 0x1fdc2c385890a82)) (q (w 0x3c49988a303da 0x1b540c0843b11ea 0x1aa42a040238942 0x6d413542818b12) (w 0x3c140826b9146 0x5ac01184a10daa 0x8e13081d50942 0x23a447381d7060d))) (q (q (w 0x1b52022c3d7008a 0x11401141d78676 0x175c16a81e484c3 0x47c25a81a30176) (w 0x175428585c9095a 0x394370806b05de 0x151c35e800f0b12 0x47e13080230206)) (q (w 0xb2416a84510bad 0x172c3a88167103a 0x68c0cd84b50e6a 0x47c05c817102de) (w 0x1ac07282ef0baa 0x17242a3850b0d7a 0x8c08182610b12 0x4ac0f64023801e)))) (q (q (q (w 0x1d4208fc6d50302 0x60405c8695155a 0x228a08fc11f0daa 0x1c1c484819b90ba) (w 0x1b5436b85b30302 0x1b540c0811f03da 0x11fc0b38ab6823f 0x79c4f68a8d0d2a)) (q (w 0x1a6436a818109a6 0x2fc0eb8ab683cb 0x228a0ebc6d50302 0x6040eb8261951a) (w 0x60413041d78daa 0x108c27242618daa 0x75c13086950222 0xf5c36a81810e0e))) (q (q (w 0x44420d84e483af 0x75c21286d70d2a 0xf5c0f2812f0256 0x604383843b023e) (w 0x7d413a411f8daa 0x3e445141d783e6 0x60438380c31276 0x1b540c081ed0daa)) (q (w 0x1b540c083a483cb 0x50c2ee42618156 0x212422783550812 0x9cc1ee84a70302) (w 0x59c044884906b2 0x1b540c087071146 0x75c25b845702d6 0x6c446c4273877a))))) (q (q (q (q (w 0x98413985ff051a 0x1c1c0f280ab0182 0x540b586d50302 0x1f9c0f641b182e2) (w 0x1b540c083d303cb 0x7960c081e484c3 0x7940c080bd0749 0x7b407c893a83cb)) (q (w 0xec0f24273906a 0x6c636a82610362 0x4e445184251519 0x60421d81ed027e) (w 0x1ff4546413f8dae 0x1b540c081b11146 0x79607c84768363 0x9860f680c30749))) (q (q (w 0x9d6146863d0dc9 0x7b441a815d03c9 0x7960c0843b1146 0x95c0c8805d00f1) (w 0x73c395845d0602 0xb6c15280570bb2 0x33c36587f305b2 0x9840d28a8d01f2)) (q (w 0x60438388a3074a 0x6c42e685890b66 0x8c08f801502d6 0x276452a814f0daa) (w 0x1b5a03cc11f0daa 0x1b540c0807904c2 0x1ae42e54079823e 0x10242ea85c90286)))) (q (q (q (w 0x59c044884906aa 0x79407c88530ea2 0x228c0f6813f106a 0x540d889cd00f2) (w 0x8c36a8181023e 0x214413988a280f3 0x174c25d85d9023f 0x9d20a1c1810e0e)) (q (w 0xb6c04483d306b2 0x7b44ef827310a6 0x60438381331146 0x1c1c08f41338dae) (w 0x50c099876d0302 0x1dda08fc0790dae 0x29d4099ca370982 0x50e26f883510a2))) (q (q (w 0x4e60e281390aed 0x1e40a181e5023d 0x47c05c8260823f 0x22fc3f9419182fe) (w 0x5fc05581910ff2 0x6c612685d28323 0x7962e0869d06a1 0x79425d85c7049d)) (q (w 0x1b2c34682d90362 0x2ac03c81910eda 0x137a0c8c17f015a 0x6440d8c73b11da) (w 0x6c403c419180f2 0xe940a6885c8363 0x6041758a371146 0x6c40c8811f00f2)))))) (q (q (q (q (q (w 0x64408f83a4829b 0x1fe20f2c1b10302 0x26640f2424d9276 0x60412f856483cb) (w 0x1b5c11a883e849f 0x3760a989f101ba 0x54e0c08aad11c9 0x1b5c3f7815f06c1)) (q (w 0x60412780dd02a6 0x54c0e084d282a7 0x7941d281810e0e 0x6c40c0814d0976) (w 0x1e603c811f0322 0x1b5c0cd825f08ed 0x7a208fc43b0302 0x15920a6c17b10ba))) (q (q (w 0x6463bb81538972 0xcbc43f813b029a 0x284145821d0cee 0x47e03c83c9023e) (w 0x5340f6813b08ed 0x1b5421d81810dae 0x24ea08fc079023e 0x2a0cdc7e30dfa)) (q (w 0x66c23b86fd0ffa 0x604383843b0aee 0x2c09d893a8017 0x7b2005c1810e0e) (w 0x60400588a301be 0x9641ac83e68017 0x10b4498830d0dca 0x18f419787e71276)))) (q (q (q (w 0x4ec1e4828b0cca 0x66e00586d50142 0xfac064838d04d9 0x284145819b07da) (w 0x21c408f800b0daa 0x1892005c0790792 0x19f400540c9863e 0x214403f400b80f2)) (q (w 0x1fe3f5867d0dbe 0x1e400587eb0daa 0x13441f4832e823f 0x66e1e4828b0cca) (w 0x2c08f828b043a 0x1d42005c0790792 0x1e433e86df10a2 0x12e42eb411f8016))) (q (q (w 0x4ec3a841b18daa 0x19f445181ed01be 0x47c2ec81b10302 0x7b2005c00b00f2) (w 0x47e03c800b026a 0x6c448b86df0bb1 0x47c0bd818102fe 0x2c1e5813513a6)) (q (w 0xa2c43e411f80f2 0x274c0bd817f122e 0x109a0d8c3cb026a 0x245c0d880a10ec6) (w 0x5ec0c0817f0daa 0x7b41e5813513a6 0x1e40058135023e 0x5ec54988528017))))) (q (q (q (q (w 0x193203cc9b902a2 0x1ddc3cf810b021a 0x183c420812f069e 0x13042e283d701b6) (w 0x1b5426f846906ae 0x183c2e280db062a 0x137c26083d708d2 0xd5c13586d50e76)) (q (w 0x12c409940a18016 0x137c0a1872102fe 0x6d405081e90daa 0x28600586d509be) (w 0x28206dc0bb0dad 0x2a050c00b04d6 0x54c0cc410b84d6 0x6440ac810d835e))) (q (q (w 0x1d4405a819a823f 0x225408f885100fe 0x28400586d50cfa 0x7dc3d9400b8216) (w 0x5ca050c09b013e 0xd1407b40b58176 0x12a43d6821081ef 0x47e123800c8217)) (q (w 0x100a097c2090ccd 0xf5c3574135882e 0x54e143874082a3 0x254a049c4690125) (w 0x11bc051415988de 0x50e0a1800c8147 0x14020bfc3cf0d45 0x13243ab41998ce6)))) (q (q (q (w 0x1fe03f800c835f 0x1bfa000c4c30001 0xf9408341b187ca 0x4fe135813e820f) (w 0x8a086c1b50219 0x119c02d41c183f6 0x79621b86b880b7 0x18da0fdca1b044d)) (q (w 0x13243f442118872 0x1262658048844f 0x277a004c0850011 0x9bc13883d311aa) (w 0x21ea123c28d0076 0xd741e9835f0f4e 0x2127c375017a 0x43400640018876))) (q (q (w 0x16e1e2805a821b 0x15212cc17d1159 0x119c10f405587ca 0x98620d87be843f) (w 0x1b5400f807f0db1 0x5ec09d8190803f 0x1fe26f81e903d6 0x13da0bdc7490101)) (q (w 0x17da0f4c4fb0982 0x13ea136c5f50972 0x1b2137c4fd0972 0x4340e380830032) (w 0x13c3b880ff0322 0x20d414d81450e72 0x1ea036c01f0286 0x474018826f10a2)))))))) (q (q (q (q (q (q (q (w 0x19f4017806d0016 0x3cc465801480f7 0x1b7c137807f0062 0x1284005867d00f6) (w 0x4ca03dc02f00da 0x214400a89870d4e 0x1ec0f484df0062 0xbc00584a100da)) (q (w 0xcc016407b8daa 0xc44036807504b6 0xa6c33e8a170daa 0xb60a28739003e) (w 0xb407f810111b9 0x7c14d81450e72 0x11c49883ee805b 0x4ec0f581010dbe))) (q (q (w 0x166425c859a80db 0x18436485e680ff 0x1b242f440ff8a72 0x32407f84b90886) (w 0x1fc13686830f16 0x1b7c44a86d505da 0x14ea03fc01f008e 0x158c308851d0012)) (q (w 0x146c004853881ff 0x3fc25c855f0c1a 0x2a004c1ef047e 0x1b413b807b04c6) (w 0x3fe36a801f093a 0x2615482ad0011 0x3bc05884b90b8a 0x1b4057868d02ea)))) (q (q (q (w 0xcb4164802d04de 0x11c44a801f00fe 0x1b7c36a826d01fe 0x171c004410d8016) (w 0xcb416480ff021a 0x1b54137826d00fe 0x3bc058802d0016 0x2bc36f868d02ea)) (q (w 0x7c0368047112a 0x1dc42ac814c8013 0x1ec36a84a10322 0x2408e83c30cfa) (w 0x6d4537402d8016 0xb4428833d0fbe 0x2408e81030cfa 0x5e00b82be8013))) (q (q (w 0x22143a183190bcd 0x7c18d814302f6 0x2426f800b00f6 0xb636a84c10daa) (w 0x1d0c01683190bc5 0x5ec26f807b110a 0x2c00f831b0286 0xbac004c0090daa)) (q (w 0x240c08200803f 0xb84126802d8156 0x23d413581ed10a2 0xd2400481810876) (w 0x59c472814c808f 0x11c13588a30d1a 0x240c08349003e 0x237c00a401f80de))))) (q (q (q (q (w 0x1a3409086ab029a 0x23d413588a303da 0x127400481810876 0x12ec30d806f0942) (w 0x1fcc202401f803e 0x11e004818106ea 0xb2036c1bf0011 0x2144036802d808e)) (q (w 0x7c135807b83da 0x60412f80090302 0x60403d401f8012 0x96c161407b8012) (w 0x2684063807f809a 0x1a5411a82d9074a 0x59c0448849137e 0x171c34680ab029a))) (q (q (w 0x7b412f807b0c0a 0x60421d88f51146 0xbc25d84c70012 0x1bc004801f04d6) (w 0x128424e8108803f 0x31c017807e818f 0xbf400a83a51342 0x21244df869505b2)) (q (w 0x2ac0a68167016e 0x48403d876d0d1a 0x9ac45181ed04be 0x23d4037801f0b82) (w 0x128400481810876 0x14ec25d8534803f 0x1ec036842d00ff 0x9ac0f6825f0186)))) (q (q (q (w 0x31e00f80090302 0x1fe40f38aa90efd 0x2a40e289970272 0x2406d8181015e) (w 0x2a606d807b80f6 0x1ec3b640ef8012 0x1ee00480c701b6 0x2a600480c70151)) (q (w 0x13f42f4866d0c35 0x10f430a40ff8976 0x3fc27b80810bc6 0x113c00a83ff049e) (w 0x128400580cf130e 0x4fc0f6831b0dae 0x2a403f842d0ff2 0x31c06d807b003e))) (q (q (w 0x1b203dc0090302 0x1fc216807b04be 0x240c0801f0152 0x12ac4d08428803f) (w 0xbc0a485b70106 0x1b6c00f843b11ea 0xe9416c82350016 0x23941aa82610d2a)) (q (w 0x59c4248089029a 0x6040f680f900da 0x295c08480091146 0x1104472835504c2) (w 0x59c34a86db1092 0x1b40a680b70112 0x7b409088a301f2 0x2c004826b0302)))))) (q (q (q (q (q (w 0xa9412d877280f7 0x161c16184ab1342 0x9ac21d88f5001e 0x212416c8089046a) (w 0x7b407c806d02ce 0x1ec00488a30302 0x5340b38695074a 0x6040f680f900da)) (q (w 0x12aa03dc0091146 0x1cac004818110c2 0x23d410885bf00ff 0xb6c16481810876) (w 0x1fa040c00b0012 0x10ec47a80810b6e 0x2ac02b82db0d1a 0x113c1ff824f05b2))) (q (q (w 0x30c1a986d7019e 0x1ec365818103da 0x2202bc00904d6 0x265c0ab407b93b2) (w 0xb84016825900da 0x9ac016c0090302 0x1fe004805700f6 0x15a040c26b0011)) (q (w 0x23e202bc07f110a 0x1f203fc4f30c52 0x163c2fe8391001e 0x1d9c077816b1546) (w 0x11c1c38057003e 0x26e42bb81c500da 0x97400481811082 0xb2023c9990016)))) (q (q (q (w 0x92a016c047110a 0x3f43d0839b02b2 0x1e4525806d022a 0x11a406184b70226) (w 0x11c01680b5036a 0x10ec47a800b04ba 0x1542016c0090302 0x15c016848302d6)) (q (w 0x1be404e4047803e 0x60405f83d50ad6 0xcfc22740798012 0x2adc2c5815f0fde) (w 0x11c03c802d0302 0x1f600480db0dae 0x12ac0f6812b12c5 0x240c0807d01ba))) (q (q (w 0x1a3203ec04700f2 0x374036839306d2 0x2e401680090302 0x2a6023807900fa) (w 0xb40548aad0855 0x2403c818111ca 0x842023c04700fa 0x33c2fe85dd12b2)) (q (w 0x1ad424183a502d6 0x604005806503da 0xb402b801f0012 0x59c29e4079808e) (w 0x1f9c08981110186 0x1f621d88f511ca 0x4fc0a68079039d 0x228c0f680f900fa))))) (q (q (q (q (w 0xb4004818104d6 0x4fc0044079808e 0x60452a853e80fb 0x1f400480db00f2) (w 0x15dc4138a8c80fb 0x36c03c818100fa 0x11e02385450012 0x2c1e180b700fd)) (q (w 0x5ac2c7800f0bfe 0x1e402380bf0906 0x1f602b801f005a 0x240c088270dd1) (w 0x113c5568079005a 0x6e203fc0090302 0x163c007825d04c2 0x2fc241801f02d6))) (q (q (w 0x15c023802d00f2 0x59c42480090016 0x1fc1aa88a30d1a 0x23d405e807d152e) (w 0x11c00481810876 0x2e040802d00f2 0x50403680df1145 0x2c004807b0276)) (q (w 0x2e0e9858e8013 0xf9a00fc0bf06c5 0xea411d83eb149a 0x5dc2cc402d84a2) (w 0xc4c2cf40478a0a 0x16ac2d185b105e6 0xb6016805a80af 0x1b650181011065)))) (q (q (q (w 0x166a03cc2f30bb1 0x1ee3738523035a 0x186203cc0790b95 0xe7a03ec5d7077e) (w 0x150a03fc39501ee 0x20612e86bb048a 0xa34123837f13bd 0x230419540a99262)) (q (w 0x4bc0d8879702a6 0x149205bc36d0516 0x1694274808d0102 0x16ac1dc85a88103) (w 0x30e1348212811b 0x31e2c384610b85 0x33e15b862f0801 0x1642038c00900e1))) (q (q (w 0xe0206dc5ed08c6 0x2ae055808903e2 0xc1406ec0090399 0x2ac20b83b101b6) (w 0x37e015801308ae 0x63435682c90f35 0x37c33886490d8a 0xbb423185eb0a5a)) (q (w 0x36c34783050026 0xac22b84170762 0x23c2ed40df891a 0x1924362818d0d5a) (w 0x105c24c84570ce2 0x148c2c780dd0056 0xbb424680ab01be 0x36c34783050026))))))) (q (q (q (q (q (q (w 0xac22b84170762 0xacc41e879281bb 0x1a3c06e88ef056e 0xec400980db060a) (w 0x4e0158457082e 0x1adc3d7817d0d85 0xec438683af054a 0x80c0158457082e)) (q (w 0xac3bf8013040e 0xebc0ad82e281bb 0xec43bf80dd111a 0x8140158457082e) (w 0x1eaa06ec013040e 0x1d40c6805307b6 0x1b0c0c380cb039a 0xfdc0ba81a50056))) (q (q (w 0x42a029c457091a 0x1d603882db02ea 0x141a065c6eb0441 0x714065807503ba) (w 0xb6c11b80530396 0xbb42548499045e 0x5d40d28013040e 0x208c386405381ba)) (q (w 0x1ebc11886c30396 0xec41fb80530d9e 0x81c0158457082e 0x14e06e848d0026) (w 0x1fcc03ac2350d6d 0x4e015801300a6 0x14e2d5827b0b3d 0x22f2009c0130d05)))) (q (q (q (w 0x1ebc15281831012 0x115c20b83b10d42 0xac3418833075a 0x1d405540cb8026) (w 0x32c36181610112 0x20cc50186a1074e 0xac009868300da 0x1d6257801388ae)) (q (w 0x181a00ec0e90039 0xefc28540898772 0x16742d3868e8157 0x14c4293868e8197) (w 0x105c3d740dd8606 0x14a40d3859e81bf 0x3de104828881df 0x37c4c681610d85))) (q (q (w 0x141a06fca030d6e 0x3e627f8511011e 0x37a07ec0870a5d 0x207c02d406d80da) (w 0x16e1e28467074e 0x1e5206fc2cf0d01 0x283430240ff859e 0x17fa080c58f0bfe)) (q (w 0xaec2d2410b852a 0x446518858e821b 0x44e47688f30d05 0xd1c015874701b5) (w 0x5544f441158682 0x4ae04a8198823b 0x4be29c842f0f39 0x14a41de80450a41))))) (q (q (q (q (w 0x77a097c12f0776 0xa0a099c93b067a 0x2a1c2fe41398492 0xf5405f88468277) (w 0x46435980c4827f 0x165c47f846f01ce 0xf5405f83370a8a 0x15fa062c1f9001e)) (q (w 0x3160ea80c5066e 0x19642bf846d0239 0x974423411983aa 0x2fc1ea81418046) (w 0x31409f81188287 0xd3a062c02304ba 0x78c0ac80eb1476 0x11bc2bc80bd0df6))) (q (q (w 0x50c32c83cd0282 0x99c0f140bd83aa 0x19642b886fb0a06 0x852062c0c503aa) (w 0x2f605e80c5017e 0x31625985450139 0x1a2a075c6b50a81 0x1ad40cb4119801e)) (q (w 0x19c35a41198232 0x50e0a584d88283 0x11b401184ad0cf2 0x19e408e8142828b) (w 0x8c2568145013e 0x50426a81190282 0x235a08cc0bd0232 0x8c12e8141813e)))) (q (q (q (w 0x68c0b881168287 0xfc072806b0086 0x4642388143000a 0x27b42cb40e588de) (w 0x116c075805d0d92 0x39403881191166 0x52c2b840e5801e 0x7542bd8023095a)) (q (w 0x45e05e80e501d7 0x15b42bf803d05dd 0x45c01ec65903aa 0x11b4249411781ca) (w 0x1484250857f1016 0x45c02e82b90dea 0x75407284710cb2 0x46436485708233))) (q (q (w 0x148417b811700ba 0x45e07281d508b6 0x45c03380eb0079 0x2405e80e50cb2) (w 0x2f625e89a8807b 0x3962f9803d0c49 0x1ac42bf40eb88d2 0x68c07281b503aa)) (q (w 0x165c07585c3033e 0x10c2bf4117801e 0x3c2cb85c303aa 0x165c07581950012) (w 0x1362021c117001e 0x2e4062403f807e 0x6ec0ea886d0afe 0x10c0d0841502ba)))))) (q (q (q (q (q (w 0x3c2cb80eb0b86 0x1362021c0e5022e 0x10c007859700d6 0x3405cc2930087) (w 0x16b404a8028818b 0x269431240298012 0x9f42f9802905e6 0x342bf80430042)) (q (w 0x1792014c02b0012 0x146418d8029132a 0x31600480c48053 0xf8c13c870b028d) (w 0x1dc1b68165101e 0x16b40ba81770c46 0x15fc1e086170012 0x244006806881cb))) (q (q (w 0x242d6851909f2 0x3ae08984a680d3 0x84145806901ca 0x2428c800d0086) (w 0x3aa034c0290c02 0xef400680430042 0x242bf80690c3a 0x17541e180e280d3)) (q (w 0x10c010806901c7 0x1a6004857f001a 0xcba072c2d70ced 0x91c07140eb827a) (w 0x8403484d907ea 0x1804006857f0086 0x312014c0090052 0x47c05c40698056)))) (q (q (q (w 0x266401440c58056 0x45e442837281c7 0xa208cc63f0c39 0x324300413d8096) (w 0xca42ea40c9823e 0x4840ba84d2823f 0xa402189a303ba 0x165c31281a90192)) (q (w 0x50e1a683308193 0x129a0a2c2330b59 0x240a2414988ba 0x11cc10f414588ba) (w 0x38c312414d9426 0xee405c4145828a 0x7ea05cc61d0c2e 0x165a0a9c16506da))) (q (q (w 0x10c2e181b313b6 0x20abc0270052 0x45c312415b817e 0x45e06280271346) (w 0x48408b80090b59 0x20a08bc14501b2 0x165c08b805d007e 0x136201fc029027a)) (q (w 0xfc014815101d2 0x2fc1c28922822f 0xfc1db80290b86 0xefc30b83bb0c3a) (w 0xfe08b80c50baa 0xa6014846f133d 0x9c00480c90b59 0x2e4013c029110a))))) (q (q (q (q (w 0xa60158009001a 0x185c1df87a90ba9 0x182c1528069004e 0x2e601f86010b86) (w 0x188c28c817702ad 0x242d6800d0172 0x47a05cc0e30c4a 0x8405c80290516)) (q (w 0x185c01f86010086 0xac004800d004e 0xefc33b85d48053 0xa4013861700d2) (w 0x185c08c803f0c02 0x84004800d004e 0x1b82010c02b0086 0x244e380091252))) (q (q (w 0xb12013c0090ad2 0x20a014c2d50866 0x9c0464017802e 0x257201fc3d9077a) (w 0x10e03381bd08d2 0xf6c0ec875f01f1 0x20e055851480d3 0x82046c46b0041)) (q (w 0x2428340ab8f16 0x7d405140b980d2 0x11b401040a383f2 0x36004800c818b) (w 0x82064c28b01c9 0x1da42d940e38816 0x1642072c1f303ea 0x209c01040f98826)))) (q (q (q (w 0x4663fd8020822f 0xc3208fca8908b1 0x2a446c820b041a 0x4f600684a68153) (w 0x141a0a2c00d0291 0xf42cd414980d2 0x55e006892c82a3 0x17a0aec2a70eb1)) (q (w 0x3411e405f825a 0x344e6823c82bf 0x596203802082c3 0x7820b3c3370041) (w 0x340ed416b801a 0x606006832082f7 0x820c3c4650041 0x3423a418d882e))) (q (q (w 0x65600683228323 0x820aac1550041 0x340ee41978832 0x67e1f883388333) (w 0x820d0c3f10ef5 0x3426e41ad8f66 0x6ce006869e8363 0x1fd20dac3f10ca9)) (q (w 0xb8c01041b987e2 0x6fe00682228377 0x26ba0e2c7fd0041 0x1d1c01041c7801a) (w 0x73616580208397 0x122a0e7ca030041 0xfc451a41d387e2 0x76e184802083b3))))))))) (q (q (q (q (q (q (q (q (w 0x2a620eec00d0f61 0xfc451741e187e2 0x43e1f8810e83cf 0x295a0f4c9ed0041) (w 0xfc41c141eb87e2 0x7be1f8839083db 0x34a06bc00d01ad 0xfc432340d387e2)) (q (w 0x8061f8829083e3 0x820f2c00d03c9 0x4d4010420394ce 0x8261f88a60826b) (w 0xaa108c00d06c9 0x284010402b87e2 0x84e12980208143 0x5a2063c3f1018d))) (q (q (w 0x3408d4169801a 0x1b60368020801b 0x532010c11d0041 0x194c2ca411b878a) (w 0x40608085a4823b 0x90c02c8089041d 0x4f202cc38700fe 0xedc09e4089886a)) (q (w 0x83e1c3813c829b 0x163210ac02b0279 0x1a20a8c00f02a2 0xe840c84069812a) (w 0x57e21b815e8323 0xc041ee89050659 0x88606e8496843f 0x1614291808f0b1d)))) (q (q (q (w 0x149c0438508811f 0x25448142238b3a 0x8642e641b7836e 0xb9c02e80630392) (w 0x17e42a782c705d2 0x17ac2d282a707b6 0xac16882d3059a 0xbb400d80b9086e)) (q (w 0x2e40db83030012 0x2400583030012 0x56404e400b8606 0x6f404980690b76) (w 0x10a031c3030016 0x2400580630b3a 0x10e04a80fc8017 0x52402189d10b49))) (q (q (w 0xc5c44285a88087 0x167c01d89b680c7 0xb24114801b00c6 0x214274829912d6) (w 0x149428380cb0b46 0x10c17d82230b4e 0x21c29840638016 0x7540f240938a26)) (q (w 0xe429485210786 0x206402840b98076 0x140c1e181e480a3 0x2e4043850b124e) (w 0x6c028803b0072 0x24c1bb823712d6 0x138404580430446 0xbfc03180930d1e))))) (q (q (q (q (w 0x2c111804305f6 0xf1c02a400b8012 0x1561dd859480a3 0x1c2a880970a85) (w 0x18e4c785cc800f 0xf8c41781630265 0x16c2049c131025a 0x17b205cc07b0e96)) (q (w 0x6142c840cb903a 0xd141a0800f1292 0x3e05880b3015a 0xac007814d07f9) (w 0x2cc058854b086e 0xd041a381cb015a 0x2c4065854a81fb 0x263416480ad0166))) (q (q (w 0x69c11086128197 0xd1c10381a50352 0x2340dd412d868a 0xd1c1a080cb0263) (w 0xd0409840cb841a 0x532098c20d068e 0x3c09e414d801e 0x58e33a860682b3)) (q (w 0x5641de83b9002a 0x3c0dbc3430682 0x8860ba84aa8433 0x4840a3817b1282) (w 0x18241f389d30536 0x159436e85310432 0xd0c0a684b708ce 0x4b400785bd068a)))) (q (q (q (w 0x183c32b81311242 0x3f42c880db0196 0x17b405680b30162 0x36e0ba817a8197) (w 0xd041e081850029 0x4540ac40fd868a 0x2f404b84f4825b 0xf9c4e98277026e)) (q (w 0x24841a283430796 0x2b42b280cb0bf6 0x25e2f680b30162 0x173c1ad846f0185) (w 0xf0c1f389d30c0e 0xd0c1a083b701fa 0x157205ec015068a 0x183c0d082c900d2))) (q (q (w 0x83405e812d085e 0x17ec00789210686 0x2c405685650196 0x72c04b85ed0166) (w 0x173a034c3470682 0xf0c1f389d311ee 0xd0c05880ad076e 0x3c04b8015068a)) (q (w 0x10bc3dc85ec817b 0x32c2fd800f0c1e 0x2cc05880ad0aca 0x30c06d87068187) (w 0x159449081a9001e 0x23405980b1015a 0xd044e98121004a 0x2c40348591068a)))))) (q (q (q (q (q (w 0x1a61e280bd012e 0x4f404bc4370bbd 0x1f7a05ec115001e 0x62c05e81870822) (w 0x2f603480b10682 0x3e423481bd13cd 0x83410580bd0b22 0x1a43ec80690196)) (q (w 0x1641de812680d3 0x81c1a080b3076e 0x16f41a1820d015a 0x1660348609001e) (w 0x8341a383410375 0x25c0a640bd830e 0x2f625b80bd022a 0x2f2061c43502c5))) (q (q (w 0xee40df40bd88ce 0x2b403486090c9e 0x36e2c880b10166 0x3c00a83bd0289) (w 0x2f42b280690c12 0x164405880b3015a 0x36c1a183410cea 0x23402c813c81b7)) (q (w 0x16608a800f01b6 0x941e6899b0e25 0x32c1a28341011a 0x23d2012c0b100b2) (w 0x494012842f0fb6 0x1a4304800f002a 0x248405e85650352 0x164405880b3015a)))) (q (q (q (w 0xd04061402580b2 0x3a427140ad8686 0xf44056808d0946 0x1a40588341004a) (w 0x72a012c059017a 0x941a38341012e 0x1a40db8608804b 0x2408a800f004a)) (q (w 0x164c21a8168801f 0x1ec2c240258b2a 0xa42d740598172 0xad435640298a0e) (w 0x1a615882ab040a 0xa9203dc00f0c89 0x3c0014097801e 0x2b600781b48007))) (q (q (w 0x1e5a058c00f1151 0x3c4b540b3801e 0x2f600783008173 0x80a061c00f0e55) (w 0x3c06840cb801e 0x33e00780ce81a3 0x1ed205bc00f016d 0x3c07b40db801e)) (q (w 0xb6007802c81d3 0x4ca07bc00f0285 0x3c44d40f9801e 0x45600789c281fb) (w 0x1bb208dc00f0235 0x3c10f4127801e 0x3e0078092825b 0x1b616482ed00d9))))) (q (q (q (q (w 0x4f2049c08d02c9 0x273c2a1413188c6 0x36081800c8267 0x2415c89990cc5) (w 0x16e02d872c8287 0x2a4c0a1c14302a1 0x50c0b881e2828b 0x249a0a3c00913f2)) (q (w 0x51c05a85810842 0x15c410b8143095a 0x51400481d50af6 0x12cc0a141478046) (w 0x5020a6c171028e 0x8c12e814d00d6 0x13520a0c143028e 0x133433c85010382))) (q (q (w 0x50c05a814500d6 0x20742dc414d8282 0x2d404e867912f6 0x5040b98143039a) (w 0x2d60a3814d0d6a 0x1a24234814b0041 0x12b404f86bf007a 0xf60a1806b0046)) (q (w 0x50c0ea8a930af5 0x13520a0c03d0012 0x8c12e809f027e 0xf40a0814300d6) (w 0xf60a1806b0cf2 0x5b435880350345 0x16dc01e814302de 0x2405a81d50ae2)))) (q (q (q (w 0x240ea857112ee 0x39e0738142806b 0xb540a286370af5 0x249c01a8023095a) (w 0x8e073800903aa 0x16040c1817d0005 0x240ea80e10046 0x1bec07380b50286)) (q (w 0xe073800903aa 0x2d4237816d0345 0xe01e81430006 0x4ec2f04023827a) (w 0xb602d802c806b 0xc2d5811d0331 0x16e1e08022807b 0x165430a8387037d))) (q (q (w 0x386001820e816b 0x422073c0030261 0xc0b541098006 0x4c6001817a823b) (w 0x5209dc0030331 0xc0ee40158006 0x1260018048827b 0x89a09fc00303c9)) (q (w 0xc4fe41418006 0x51600181688287 0x2112097c003025d 0xc0ab41478006) (w 0x2260018088829b 0x920a8c0030429 0xc00640258006 0x36004803e8007))))))) (q (q (q (q (q (q (w 0x4ca010c0c50041 0x49c07e403f8012 0x49e21a814a818b 0xb2099c0090311) (w 0xf1c0a9402d88ce 0x54e219815c8297 0x720abc0090cf5 0x10dc011401d87a2)) (q (w 0x5764c0802282b3 0x8a0b1c1e10045 0xf0c01141658026 0x5ae341802282d3) (w 0x11f20b7c02b0111 0xd2c1324171817e 0x5d409d41098212 0x3de07b832e8277))) (q (q (w 0x154a0b9c8650045 0x147a0bdc5470776 0x64c02e82bf00c2 0x1a2400485430352) (w 0x3d407984670a9a 0x3b41e6875d015e 0x27c06c80c7003e 0x150404d81f503e6)) (q (w 0x7c0ed80ec80bb 0x7d40f9809f00ba 0x54202eca930136 0x13540508435076e) (w 0x18c416040c780ba 0x35c2dd80dd0a9a 0x63c2e38135092a 0x38c004814f0a86)))) (q (q (q (w 0x15040fb81fd013e 0x23ec1c480f3037e 0x31c2a083d101da 0x27c06c84b5076e) (w 0x17426a809b03ea 0x3660898022818f 0x135400a83c102dd 0x2843ae40dd80ba)) (q (w 0x374046809f03ea 0x6ca050c09b018e 0x16ca063c5410c62 0x376050809b11d2) (w 0x38e26a84390cf1 0x8a051c0a30c61 0x10e439240ed81c6 0x3741df802309aa))) (q (q (w 0x284051805d09aa 0xeec2ec405d8136 0xefc15140a18c42 0x8a03cc0790aea) (w 0x4bc29a40a3939a 0x5142ff40dd8a76 0x13a4042852481e7 0x33400840858116)) (q (w 0x1612008c04d009e 0x16c2027c4e70122 0x161429285af138a 0x3d609b8014819b) (w 0x54201ac3bf0069 0x74c011412f83a6 0x5060d48140826f 0x8920a7c2e50639))))) (q (q (q (q (w 0xe7a0b7c58d064e 0x163a02ec1f500ba 0x2c4068416f82de 0x276a058c4670402) (w 0x64432d40d182ee 0x1c20c2c40f0352 0x3fc0384187859e 0x476094811c81ff)) (q (w 0x52094c3bd027d 0x22742ec418983d2 0x63e0f580228317 0x720c8c1870bad) (w 0x8844e481ed015e 0x2fc0c8804902ea 0x176200ec1e70ba6 0x7c00a4049830a))) (q (q (w 0x2be1ea8014803f 0x187a0c8c02b02c5 0xf2c00a4199852a 0x47608e84e68367) (w 0xf628b81770079 0x1c620bbc3bf0a51 0x14403b83e3001e 0xdb41e381fb0296)) (q (w 0x1460ac8070801f 0x1c9c3ef80f10235 0x60c0f640778436 0x6c41f9870081e3) (w 0x17341dd85fe8237 0x15602a85888297 0x7e40fe81f300f5 0x181436e852e80f7)))) (q (q (q (w 0xcbc3c8829e8363 0x176002805c836b 0x15320dbc21100e1 0x6520ddc5571456) (w 0x75a036c2e500da 0x7f41e7855b0542 0x5dc299419583fe 0xd601a806282ef)) (q (w 0x18e14580e90229 0x5208ac09f093d 0x2fc00a41bd87a2 0x7060818632817f) (w 0x30201cc0390029 0x151400a40c18206 0x73647380148397 0x520eac9470029))) (q (q (w 0x12c00a41d78cea 0x76e4cc80148097 0x5203bc10300ed 0x250400a4045808a) (w 0x17e02f80148207 0x520adc15b0029 0x3c400a417182e2 0x5600e801481e3)) (q (w 0x17200ec0410fad 0x6c42f5404183f2 0xc4084405d8c06 0x6c655080228063) (w 0x157208ec11d0b29 0x16c2d441dd94f2 0x974072806280b7 0x796315850680c7)))))) (q (q (q (q (q (w 0x16920f3c1450b29 0xbcc1bd405780ae 0x7b614a859483d3 0x73a05bc3e5016d) (w 0x73e0d781a51056 0x22c26783030f21 0x13f4048851c83eb 0x6d412a849483f7)) (q (w 0x14120dac303083e 0x3d4075404f809e 0x142a075c1b30536 0x77a07ac4ed0122) (w 0x180a0efc09f0132 0x1bc209ec5fd027a 0xa2c07b406180c2 0x44c0e0816281ef))) (q (q (w 0x740994163808a 0xf3c0b1808d0082 0x58e34581788083 0x1120bcc8690ca1) (w 0x44c004869100b6 0xf240f0811880b7 0x66c0c2861a83fb 0x42fe828b0232)) (q (w 0xf042c985bf0c32 0xf2402281fd01b2 0x16e02d81130082 0x155a06cc01d0a81) (w 0x742a140018002 0x4c43528556830b 0xec09081fb0352 0x39407b80c90336)))) (q (q (q (w 0x36400081850aa2 0xf2412e8009003a 0xd9a000c05b0082 0x6dc0c3810d007e) (w 0x3fa01dc0090b4a 0xef42a9817f04ee 0x11408580450046 0x201dc03b0226)) (q (w 0x6642d74041822e 0x44c02280090076 0x4ca01dc04103a6 0x1c406f804182fe) (w 0x140dd85c680b7 0xec03889a500b6 0x6a40a3851080b7 0x2402d85a50c0a))) (q (q (w 0x16e01d89a502de 0x180c2758983038d 0xec4d2805b0bea 0x8ac33580988077) (w 0x1b7419a852501a6 0x242d185b102a6 0x41e9807b0226 0x1884068851680b7)) (q (w 0x1c40f3805b052a 0x2664768113008a 0x147428786dd09fd 0xa2c07280408193) (w 0xec12e80990083 0x155a04cc001022e 0x283430f828b02fe 0xec02288ed0c4e))))) (q (q (q (q (w 0xee00485af0b32 0x10cc03840998132 0x10a01dc03b0132 0x452040c081007e) (w 0x87204cc3d30cd6 0x1c0ab8133051e 0xf4c12e80430cd6 0x1643cc859a81a7)) (q (w 0x21c06440d98012 0x37400d80d900b6 0xf4c03d8099022e 0x16e000803b11da) (w 0x16c2fa81290c3d 0xec08b801b008a 0x34c12e80410002 0x600480010076))) (q (q (w 0x11400080130049 0x7040b28000804b 0x6fc2d4403b808a 0x4c0f680448083) (w 0x1a2202dc071086e 0x76401d4087941a 0x70c0e3403b838a 0x5142f8862105e6)) (q (w 0x221402281010026 0x266004803b0002 0x264064c43700e1 0x93c09c807e8133) (w 0x2640b3808d0426 0xf4c0008195110a 0x23840e3403b8076 0x16c42d182f300e2)))) (q (q (q (w 0x46203fc8ed0012 0x4c01d83c900a2 0x11400e86690002 0x166c0ee858c8133) (w 0x17dc4fd82ae81a7 0x210c34d40d9886e 0x97434b854d0492 0x3640f4850f05a2)) (q (w 0x23b403f809901a6 0xf2408c8071086e 0x13ca03fc0010076 0x18142a88037113a) (w 0x23b403f858f0b4a 0xde01d80450012 0x161201dc3e503bd 0x154a03fc0090082))) (q (q (w 0x1fc476801d010e 0x71401280450382 0x16a41e0807e803b 0x23fa012c0450012) (w 0x25c34380c10276 0x1dc0bf805901d2 0x31414580450012 0x9740728025033e)) (q (w 0x71401b801d0002 0x16ac0068022803b 0x10dc0098009004b 0x202cc00100e2) (w 0x14d202dc05900b6 0xa5431085f100c2 0x16c02c8013008a 0x4038843711da)))))))) (q (q (q (q (q (q (q (w 0x170450685c680c3 0x23b402d8061025a 0x1640008037008a 0x2dc01b4059838a) (w 0x7602c8001003a 0x1c2a8812b0391 0x10c040806f0cd6 0x4b4054808a800f)) (q (w 0xdc0a285c0806f 0x7144768437004a 0x4c02280070036 0x18c00e80010012) (w 0x24000801d000e 0x3401380408003 0x1e00485850b56 0x409b81f1029d))) (q (q (w 0xeec03d8014801b 0x6f400684a5070e 0x3600380010012 0x56c00ac1cb0aa5) (w 0x502006c00d0c3e 0xe1c1dd80a10b66 0x1c421b816500aa 0x34003800103b6)) (q (w 0x1c00080b4800f 0x3405f8014801b 0x7bc0284007800e 0x1e00080070296) (w 0x4003802b0145 0x15a003c071086e 0x14c2cf800700da 0x622006c0090002)))) (q (q (q (w 0x3406b401d800e 0x174421c8144801b 0x28a012c0130002 0x268c2c940378002) (w 0x73c01b8439150a 0x4c0068125004a 0x74003807101ae 0x960038116801b)) (q (w 0x45c06b400d801a 0x340ae4041800e 0x4c000801d139a 0xa006c0250082) (w 0x180c218801d0222 0x3ca001c00d0bfa 0xc009801d001a 0x7621c80708007))) (q (q (w 0x45c00685fd0006 0xe1c0c84003800e 0x49c2a340078002 0x7640b2400d8a9a) (w 0x1c0008387004b 0x10600080e0800f 0x622022c1030265 0x11c08e4007800e)) (q (w 0x1c41cc8028808f 0x1d2014c0010012 0x187a028c2950cde 0x4cc4e78051007a) (w 0xf600380290012 0xdbc231811f09e1 0x11c0388041153e 0xf40d880070002))))) (q (q (q (q (w 0x59400083870052 0x197c01ec001070e 0x11e37781ae8083 0x1c44c084390b52) (w 0xf4003800901b6 0x422020c0030082 0x16a427489e104fe 0x41c385ab0b3e)) (q (w 0xc2028c00901aa 0x16242c984e704fe 0x6d430d40318002 0x2340d781a50352) (w 0x354018805103b2 0x1041c380070012 0x4001803d003a 0x740208051008e))) (q (q (w 0x7430a8007007a 0x18c414a4003807a 0x142ce85c101c6 0xe00480070006) (w 0x2fc05781cb0229 0x211a003c1650006 0x2bc0008103013e 0x72c2a3401d817e)) (q (w 0x2fc00080070776 0xc05f80150006 0x5600080a3000f 0x161400a8461022d) (w 0x1c14a80030012 0xc644281ea802b 0xc401ec1170005 0xf200ac003002a)))) (q (q (q (w 0x1c00a80370c5a 0x1ea003c03d0192 0x560018007079a 0x6bc09a81a90b8d) (w 0x4c0388295086e 0x161c2e0801f002a 0x7e40fb81f30b3a 0xe0048003000e)) (q (w 0xe1c06b81110279 0x39c27040078002 0x4cc3be89cf02c6 0xc32f8001070e) (w 0x40fa40158052 0xe1c0b580030052 0x1c00a865f0002 0x564e78132800f))) (q (q (w 0x2fc01c81cb0399 0xc40114029815e 0x6c08b8031886e 0xc0038029139a) (w 0x56400d40378002 0x9c022808a8073 0x2734018801a807b 0xc003803d0002)) (q (w 0x1e0038117006e 0x5e2018c0130071 0x10c037803f012a 0xde00486510292) (w 0x4c00083870071 0x13201cc003000e 0x114403982d90172 0x24c4008403d889e)))))) (q (q (q (q (q (w 0xf40cb818d0172 0x12ac019877d0032 0x1124116401181b6 0x5b40494019832e) (w 0xe4008801900d2 0x460018007006e 0xa44e68031022d 0xc00380010022)) (q (w 0x95c51488668023 0x262c2a4829f0186 0x6ac2d54019817a 0x167c31a85a88053) (w 0x6940a680010012 0x1941228017005e 0x6c04680cb014a 0x640be818302ea))) (q (q (w 0x2401480390312 0x1c01b80010022 0x2402740078006 0x10dc0b0801c802f) (w 0xc00880170036 0x1c08b80070002 0x22c0428506800f 0x240088007002f)) (q (w 0x5ec06340078006 0x10cc0038001000a 0x1c2e280030036 0x6600280ec8023) (w 0x4c00c815f022d 0x4002817b0022 0x1c001801b0b0e 0x3c402f833c8007)))) (q (q (q (w 0xdb40eb8171017e 0xecc07c40078006 0xeac04b8687020e 0xb2008c36d0eea) (w 0x6600181b30002 0x1f42ba80d10105 0x4004865d0472 0x640f581e10046)) (q (w 0x1dc0c74019833e 0x21940f0819f0006 0x4ca00cc0190002 0x7600c80bf0396) (w 0x242d282f90199 0x22143134029910a 0x16642fa85390236 0x4140a1402d885e))) (q (q (w 0x162450480ef0326 0xa401681510786 0xac00e80010012 0x43a014c019002a) (w 0x169429781a7110a 0x2400a80290b1e 0x19042ec40198032 0x1bdc1e189a50b12)) (q (w 0xc0008009025e 0x1812014c019003a 0x13cc09189a3134a 0x64014858f0b4a) (w 0x660018009003a 0x2401f80b10199 0xa60018a1705da 0x175a016c2090045))))) (q (q (q (q (w 0xf0c4d285890092 0xa40e9802d076e 0x4075829b0412 0x197200cc0030032) (w 0x9e0008009004e 0x162427688850315 0x7443286f70786 0x40048019025e)) (q (w 0x75404885008033 0x2408181cd0a86 0x8a00ec0030366 0x74c0048a49004e) (w 0x740048042804f 0xa4075808a8053 0x64001801d004e 0x240f285ae803b))) (q (q (w 0x3d2013c0190036 0xac00a81370786 0x7400c80270002 0x17409f8716802b) (w 0xf0c00d8003134a 0x23c00e80010e9a 0x6e00a80090032 0xa6c005893105bd)) (q (w 0x2400b8003142e 0x2e00d80150032 0x5600580070049 0x76c03c80350301) (w 0x400380150b06 0x2c00180c5006e 0x5e0008172802b 0x660098071086e)))) (q (q (q (w 0x6e414e82dd0341 0x3c1c588851072 0xdb442c803b139e 0xc06280090032) (w 0x3e00a80010016 0x76400ac1650015 0x15d43e785ee8033 0x640bb823903b6)) (q (w 0x1c038800f0002 0x4c00b80078016 0x3ea009c1d90016 0x7a417b85cd0166) (w 0x14a407785d90b96 0x1bdc1e188850b12 0xdb40008009002a 0x3c003801310b2))) (q (q (w 0x1e06480030016 0x440568967019d 0xf1c003803701fa 0x2c007801306da) (w 0x2ac00140078006 0xefc0634007800e 0x42d985bf0872 0x2e003800500e2)) (q (w 0x16cc0f98169003d 0x10cc00081f90c62 0xc00583e50b8a 0x6003800500e2) (w 0x1ac000400388de 0x2e0338000800f 0x2007c19d0001 0x55400040118346))))))) (w 0x560d680008027 0xbc8f30001 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,186),(1,251),(3,1269899),(4,193),(5,1286299),(6,927817397259001943),(7,137451571396778),(8,137450900242586),(9,1466482),(10,15168323698),(11,207),(16,15168135282),(17,8188248174),(21,1007731),(37,1531950),(68,67077927714919),(77,13020520586),(78,13020586122),(79,1859722),(81,1080977168454828079),(82,13020536970),(83,13020602506),(93,16711639219),(233,16643973235),(241,12550815883),(288,1974459),(618,15436169318),(675,13825556558),(828,1130582),(1023,2048207),(1090,2072807),(1353,1892539)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2577738 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (w 0x200cc2410001 0x12c000401b9526 0x7e0f18000803b 0x2012c0bb0001) (w 0x3426a40018042 0x26c008400d8cf2 0x74c0514011813a 0x4400f80250032)) (q (w 0x5c001802b003a 0x29c0e8800e8023 0x1c04e80a50136 0x1352005c0110016) (w 0x2c1e188850112 0xac003801d0a8e 0x5c00480030022 0x7c04f80008007))) (q (q (w 0x7e4000c0030026 0x1e0fb80008007 0x52002c0050001 0xc002801b001a) (w 0x10dc00a4009800e 0x22001c003000e 0x19e2003c4570ffe 0x6c2df4005800a)) (q (w 0xc01180010782 0xe8007000a 0x0 0x0) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H4_R1.H2 := by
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
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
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
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1076 := (m.sepC 21 (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1159 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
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
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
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
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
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
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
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
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2614 := (m.upC 50 0 [58, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2826 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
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
  have Z2916 := (m.upC 56 0 [57, 58, 24] (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2945 := (m.upC 56 1 [57, 60, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3035 := (m.upC 58 0 [62, 50, 42] (by decide))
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
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3208 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3209 := (m.upC 61 1 [60, 57, 45] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3211 := (m.upC 61 1 [60, 53, 45] (by decide))
  have Z3212 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3213 := (m.upC 61 1 [60, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3237 := (m.upC 62 0 [60, 58] (by decide))
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3242 := (m.upC 62 0 [58, 46] (by decide))
  have Z3243 := (m.upC 62 0 [58, 30] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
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
  have Z3328 := (m.conC 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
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
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4066 := (m.pairC 31 0 32 1 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 56 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h75 h79 h80 h91 h95 h109 h111 h117 h123 h128 h184
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u11 := (R u75 Z512 75)
  have u76 := (R u91 (R u79 (R u75 Z544 75) 79) 91)
  have u73 := (R u91 (R u79 (R u75 Z550 75) 79) 91)
  have u67 := (R u91 (R u79 (R u75 Z555 75) 79) 91)
  have u107 := (R u91 (R u79 (R u75 Z557 75) 79) 91)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u210 := (R u184 Z3828 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u209 := (R u210 Z3861 210)
  have u188 := (R Z3862 u212 212)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u140 := (R Z3434 u209 209)
  have u151 := (R Z3536 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u167 := (R Z3680 u205 205)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have good : Claims4 f s2577738 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R u98 Z1732 98),Z2948,Z4138⟩,⟨(R u79 (R u75 Z761 75) 79),Z2031,Z3211,(R u79 (R u75 Z761 75) 79)⟩,⟨(R u82 Z1120 82),Z2370,(R Z3921 u76 76),(R u82 Z1120 82)⟩,⟨(R u91 Z1427 91),Z2696,Z4032,(R u91 Z1427 91)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1798 u67 67) u107 107),Z3003,Z4164⟩,⟨(R u18 (R Z900 u2 2) 18),Z2063,(R u63 Z3236 63),(R u18 (R Z900 u2 2) 18)⟩,⟨Z1182,(R Z2458 u176 176),Z3943,Z1182⟩,⟨(R Z1497 u95 95),Z2753,(R Z4068 u107 107),(R Z1497 u95 95)⟩⟩,⟨⟨(R u79 Z341 79),Z1867,(R Z3094 u188 188),(R u79 Z341 79)⟩,⟨(R Z966 u67 67),(R Z2191 u171 171),(R u63 Z3269 63),(R Z966 u67 67)⟩,⟨Z1226,(R u98 (R u82 Z2577 82) 98),Z3986,Z1226⟩,⟨Z1539,(R u63 Z2824 63),Z4096,Z1539⟩⟩,⟨⟨Z628,(R Z1979 u167 167),(R u63 Z3137 63),Z628⟩,⟨Z1057,Z2281,Z3896,Z1057⟩,⟨(R u82 Z1325 82),(R Z2645 u123 123),Z4014,(R u82 Z1325 82)⟩,⟨(R Z1631 u160 160),Z2898,(R Z4118 u107 107),(R Z1631 u160 160)⟩⟩⟩,⟨⟨⟨Z158,(R u98 Z1739 98),(R Z2962 u123 123),Z4146⟩,⟨Z790,Z2043,Z3221,Z790⟩,⟨(R Z1154 u151 151),(R Z2376 u109 109),(R Z3927 u76 76),(R Z1154 u151 151)⟩,⟨(R Z1446 u76 76),(R u117 Z2730 117),Z4053,(R Z1446 u76 76)⟩⟩,⟨⟨Z277,(R u98 Z1827 98),Z3015,Z277⟩,⟨(R u82 Z906 82),Z2077,(R u63 Z3240 63),(R u82 Z906 82)⟩,⟨Z1202,Z2472,Z3949,Z1202⟩,⟨Z1504,(R u117 Z2782 117),Z4073,Z1504⟩⟩,⟨⟨Z353,(R u117 Z1894 117),Z3113,Z353⟩,⟨(R u82 Z1000 82),Z2223,(R u63 Z3273 63),(R u82 Z1000 82)⟩,⟨Z1230,Z2594,(R Z3995 u107 107),Z1230⟩,⟨Z1545,(R u127 Z2840 127),(R Z4103 u107 107),Z1545⟩⟩,⟨⟨Z652,Z1985,(R u127 Z3154 127),Z652⟩,⟨(R u117 Z1065 117),(R Z2299 u173 173),Z3903,(R u117 Z1065 117)⟩,⟨(R u82 Z1334 82),Z2664,Z4019,(R u82 Z1334 82)⟩,⟨(R (R (R Z1655 u80 80) u95 95) u128 128),(R Z2907 u128 128),(R Z4123 u107 107),(R (R (R Z1655 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z191 u66 66) u67 67) u76 76),Z1746,Z2977,Z4151⟩,⟨Z794,Z2051,(R Z3225 u128 128),Z794⟩,⟨Z1161,(R u63 Z2388 63),(R Z3931 u76 76),Z1161⟩,⟨(R Z1470 u157 157),(R u117 Z2739 117),Z4058,(R Z1470 u157 157)⟩⟩,⟨⟨Z310,(R u98 Z1837 98),(R u63 Z3023 63),Z310⟩,⟨(R u82 Z912 82),(R u98 Z2145 98),(R u63 Z3246 63),(R u82 Z912 82)⟩,⟨Z1215,(R (R (R Z2486 u80 80) u111 111) u128 128),Z3954,Z1215⟩,⟨Z1528,Z2793,Z4078,Z1528⟩⟩,⟨⟨(R Z404 u80 80),(R u98 Z1937 98),(R (R Z3120 u123 123) u128 128),(R Z404 u80 80)⟩,⟨(R u82 Z1010 82),Z2230,Z3496,(R u82 Z1010 82)⟩,⟨(R u91 Z1262 91),(R Z2619 u179 179),Z4000,(R u91 Z1262 91)⟩,⟨Z1552,(R u127 (R u117 Z2847 117) 127),Z4108,Z1552⟩⟩,⟨⟨Z706,(R Z2008 u111 111),Z3177,Z706⟩,⟨(R u82 Z1103 82),Z2331,(R Z3908 u109 109),(R u82 Z1103 82)⟩,⟨(R u91 (R u75 Z1381 75) 91),Z2680,(R Z4023 u107 107),(R u91 (R u75 Z1381 75) 91)⟩,⟨(R u34 (R u1 Z1668 1) 34),Z2912,(R Z4129 u109 109),(R u34 (R u1 Z1668 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z225 65),Z1764,Z2994,Z4156⟩,⟨(R u82 (R u65 Z859 65) 82),Z2055,(R u63 Z3232 63),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1177 u95 95),(R u63 Z2399 63),(R Z3937 u76 76),(R Z1177 u95 95)⟩,⟨Z1480,(R u117 Z2749 117),Z4063,Z1480⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1841 98),(R u63 Z3035 63),(R u79 Z334 79)⟩,⟨(R u91 Z948 91),(R u98 Z2157 98),(R u63 Z3265 63),(R u91 Z948 91)⟩,⟨Z1222,Z2538,Z3959,Z1222⟩,⟨Z1533,(R u63 Z2811 63),(R Z4084 u109 109),Z1533⟩⟩,⟨⟨(R (R Z588 u11 11) u140 140),(R u98 Z1948 98),(R u63 Z3125 63),(R (R Z588 u11 11) u140 140)⟩,⟨Z1023,Z2261,Z3823,Z1023⟩,⟨(R u18 Z1303 18),Z2630,Z4010,(R u18 Z1303 18)⟩,⟨Z1606,Z2859,Z4113,Z1606⟩⟩,⟨⟨(R Z719 u80 80),Z2016,(R Z3201 u190 190),(R Z719 u80 80)⟩,⟨(R u82 Z1113 82),Z2345,Z3915,(R u82 Z1113 82)⟩,⟨Z1414,Z2691,Z4027,Z1414⟩,⟨(R u98 (R u65 Z1695 65) 98),(R Z2935 u185 185),Z4133,(R u98 (R u65 Z1695 65) 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R u98 Z1735 98),(R Z2959 u123 123),Z4139⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),Z2039,Z3212,(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨Z1129,Z2371,(R Z3922 u76 76),Z1129⟩,⟨(R u91 Z1429 91),Z2697,Z4033,(R u91 Z1429 91)⟩⟩,⟨⟨(R u65 Z238 65),Z1799,Z3004,Z4165⟩,⟨(R u82 Z901 82),Z2064,(R u63 Z3237 63),(R u82 Z901 82)⟩,⟨Z1190,(R Z2459 u176 176),Z3945,Z1190⟩,⟨(R Z1499 u95 95),Z2767,(R Z4069 u109 109),(R Z1499 u95 95)⟩⟩,⟨⟨Z342,(R u117 Z1881 117),(R Z3096 u188 188),Z342⟩,⟨(R u82 Z997 82),(R (R Z2193 u11 11) u171 171),(R u63 Z3270 63),(R u82 Z997 82)⟩,⟨Z1227,(R u98 (R u82 Z2583 82) 98),Z3988,Z1227⟩,⟨Z1540,(R u63 Z2826 63),Z4098,Z1540⟩⟩,⟨⟨Z637,(R Z1982 u167 167),(R u63 Z3140 63),Z637⟩,⟨(R u117 Z1058 117),Z2282,Z3899,(R u117 Z1058 117)⟩,⟨(R u82 Z1329 82),(R Z2646 u123 123),Z4015,(R u82 Z1329 82)⟩,⟨Z1643,Z2901,(R Z4120 u107 107),Z1643⟩⟩⟩,⟨⟨⟨Z159,(R u98 Z1740 98),(R Z2964 u123 123),Z4148⟩,⟨Z791,Z2045,Z3222,Z791⟩,⟨Z1156,(R Z2377 u109 109),(R Z3928 u76 76),Z1156⟩,⟨Z1447,(R u117 Z2731 117),(R Z4054 u107 107),Z1447⟩⟩,⟨⟨(R Z296 u66 66),(R u98 Z1828 98),Z3016,(R Z296 u66 66)⟩,⟨(R u82 Z907 82),(R (R (R Z2112 u73 73) u107 107) u109 109),(R u63 Z3242 63),(R u82 Z907 82)⟩,⟨Z1210,(R (R Z2482 u111 111) u128 128),(R Z3950 u107 107),Z1210⟩,⟨Z1510,(R u117 Z2783 117),Z4075,Z1510⟩⟩,⟨⟨(R Z400 u80 80),(R Z1900 u109 109),Z3117,(R Z400 u80 80)⟩,⟨(R u82 Z1007 82),Z2226,(R u63 Z3274 63),(R u82 Z1007 82)⟩,⟨Z1231,Z2614,(R Z3996 u107 107),Z1231⟩,⟨Z1546,(R u127 Z2841 127),(R Z4104 u109 109),Z1546⟩⟩,⟨⟨(R u79 Z658 79),Z1988,(R u127 (R u117 Z3161 117) 127),(R u79 Z658 79)⟩,⟨(R u117 Z1069 117),(R Z2300 u173 173),Z3905,(R u117 Z1069 117)⟩,⟨(R u91 Z1369 91),Z2665,Z4020,(R u91 Z1369 91)⟩,⟨(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z2909 u128 128),(R Z4124 u109 109),(R (R (R Z1656 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨Z194,Z1751,Z2978,Z4152⟩,⟨Z795,Z2052,(R Z3226 u128 128),Z795⟩,⟨Z1162,(R u63 Z2390 63),(R Z3933 u76 76),Z1162⟩,⟨(R Z1471 u157 157),(R u117 Z2744 117),Z4059,(R Z1471 u157 157)⟩⟩,⟨⟨(R u79 Z328 79),(R u98 Z1838 98),(R u63 Z3024 63),(R u79 Z328 79)⟩,⟨(R u82 Z914 82),(R u98 Z2148 98),(R (R u63 Z3247 63) u191 191),(R u82 Z914 82)⟩,⟨Z1216,(R (R Z2487 u80 80) u128 128),Z3955,Z1216⟩,⟨Z1529,Z2794,Z4080,Z1529⟩⟩,⟨⟨(R Z405 u80 80),(R u98 Z1942 98),(R (R Z3122 u123 123) u128 128),(R Z405 u80 80)⟩,⟨(R u82 Z1011 82),Z2232,Z3632,(R u82 Z1011 82)⟩,⟨(R u91 Z1265 91),Z2621,Z4004,(R u91 Z1265 91)⟩,⟨(R u63 Z1557 63),(R u127 Z2849 127),Z4110,(R u63 Z1557 63)⟩⟩,⟨⟨Z707,(R Z2009 u111 111),(R Z3198 u190 190),Z707⟩,⟨(R u82 Z1107 82),Z2332,Z3909,(R u82 Z1107 82)⟩,⟨(R (R (R u91 Z1389 91) u95 95) u123 123),Z2681,(R Z4024 u109 109),(R (R (R u91 Z1389 91) u95 95) u123 123)⟩,⟨(R u98 (R u65 Z1689 65) 98),Z2916,(R Z4130 u109 109),(R u98 (R u65 Z1689 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z231 65),Z1766,Z2995,Z4157⟩,⟨(R u82 (R u65 Z862 65) 82),Z2057,(R u63 Z3233 63),(R u82 (R u65 Z862 65) 82)⟩,⟨(R Z1179 u95 95),Z2435,(R Z3938 u76 76),(R Z1179 u95 95)⟩,⟨(R Z1494 u95 95),(R u117 Z2750 117),Z4064,(R Z1494 u95 95)⟩⟩,⟨⟨(R u79 Z335 79),Z1850,Z3071,(R u79 Z335 79)⟩,⟨Z950,(R u98 Z2158 98),(R u63 Z3266 63),Z950⟩,⟨Z1223,(R u34 (R u18 Z2557 18) 34),Z3960,Z1223⟩,⟨Z1535,(R u63 Z2814 63),Z4086,Z1535⟩⟩,⟨⟨(R (R Z590 u11 11) u140 140),(R u98 Z1949 98),(R u63 Z3127 63),(R (R Z590 u11 11) u140 140)⟩,⟨Z1051,Z2266,Z3847,Z1051⟩,⟨(R u82 Z1316 82),(R Z2641 u123 123),Z4011,(R u82 Z1316 82)⟩,⟨(R Z1628 u160 160),Z2869,(R (R Z4114 u107 107) u109 109),(R Z1628 u160 160)⟩⟩,⟨⟨(R Z720 u80 80),Z2019,Z3208,(R Z720 u80 80)⟩,⟨(R u82 Z1114 82),Z2367,Z3916,(R u82 Z1114 82)⟩,⟨(R u91 Z1421 91),Z2692,Z4028,(R u91 Z1421 91)⟩,⟨(R u34 (R Z1729 u2 2) 34),Z2945,Z4134,(R u34 (R Z1729 u2 2) 34)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R u98 Z1736 98),(R Z2960 u123 123),Z4140⟩,⟨Z788,Z2040,Z3213,Z788⟩,⟨Z1133,Z2374,(R Z3924 u76 76),Z1133⟩,⟨Z1433,Z2699,Z4050,Z1433⟩⟩,⟨⟨(R u65 Z239 65),(R u34 Z1800 34),Z3007,Z4166⟩,⟨(R u82 Z902 82),Z2065,(R u63 Z3238 63),(R u82 Z902 82)⟩,⟨Z1191,(R Z2460 u176 176),Z3946,Z1191⟩,⟨Z1500,Z2768,Z4070,Z1500⟩⟩,⟨⟨(R u79 Z346 79),Z1882,Z3111,(R u79 Z346 79)⟩,⟨(R u82 Z998 82),(R (R Z2195 u11 11) u171 171),(R u63 Z3271 63),(R u82 Z998 82)⟩,⟨Z1228,(R u98 (R u82 Z2586 82) 98),Z3992,Z1228⟩,⟨Z1541,(R u127 (R u117 Z2834 117) 127),Z4100,Z1541⟩⟩,⟨⟨(R u79 Z646 79),(R Z1983 u167 167),(R u127 Z3151 127),(R u79 Z646 79)⟩,⟨Z1063,Z2283,Z3900,Z1063⟩,⟨(R u82 Z1331 82),Z2647,Z4016,(R u82 Z1331 82)⟩,⟨(R (R Z1653 u80 80) u95 95),Z2904,(R Z4121 u107 107),(R (R Z1653 u80 80) u95 95)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u76 76),(R u98 Z1742 98),Z2965,Z4149⟩,⟨Z792,Z2046,Z3223,Z792⟩,⟨Z1158,(R Z2380 u109 109),(R (R Z3929 u76 76) u107 107),Z1158⟩,⟨Z1453,(R u117 Z2734 117),(R Z4055 u109 109),Z1453⟩⟩,⟨⟨(R Z298 u66 66),(R u98 Z1829 98),Z3017,(R Z298 u66 66)⟩,⟨(R u82 Z909 82),Z2117,(R u63 Z3243 63),(R u82 Z909 82)⟩,⟨Z1212,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z3951 u109 109),Z1212⟩,⟨Z1516,(R u117 Z2787 117),Z4076,Z1516⟩⟩,⟨⟨(R Z401 u80 80),(R u98 Z1932 98),(R (R Z3118 u123 123) u128 128),(R Z401 u80 80)⟩,⟨(R u82 Z1008 82),Z2227,Z3317,(R u82 Z1008 82)⟩,⟨Z1234,(R Z2615 u179 179),(R Z3998 u109 109),Z1234⟩,⟨Z1547,(R u127 (R u117 Z2843 117) 127),Z4105,Z1547⟩⟩,⟨⟨(R (R Z669 u73 73) u109 109),(R Z2005 u111 111),(R u127 Z3163 127),(R (R Z669 u73 73) u109 109)⟩,⟨Z1070,Z2329,Z3906,Z1070⟩,⟨(R u91 (R u75 Z1370 75) 91),Z2678,Z4021,(R u91 (R u75 Z1370 75) 91)⟩,⟨(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2910 u128 128),(R Z4126 u109 109),(R (R (R Z1657 u80 80) u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z206 1),Z1752,Z2990,Z4154⟩,⟨Z796,Z2053,(R Z3227 u128 128),Z796⟩,⟨Z1165,(R u63 Z2394 63),(R Z3934 u76 76),Z1165⟩,⟨Z1478,(R u117 Z2747 117),Z4061,Z1478⟩⟩,⟨⟨Z329,(R u98 Z1839 98),(R u63 Z3029 63),Z329⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2151 98),(R u127 Z3254 127),(R u82 (R Z916 u66 66) 82)⟩,⟨Z1217,Z2488,Z3957,Z1217⟩,⟨Z1530,Z2805,(R Z4081 u107 107),Z1530⟩⟩,⟨⟨Z471,(R u98 Z1943 98),(R Z3123 u128 128),Z471⟩,⟨(R u82 Z1012 82),Z2233,Z3637,(R u82 Z1012 82)⟩,⟨(R u91 Z1274 91),Z2624,Z4005,(R u91 Z1274 91)⟩,⟨(R u63 Z1562 63),(R u127 Z2850 127),Z4111,(R u63 Z1562 63)⟩⟩,⟨⟨Z717,(R Z2010 u111 111),(R Z3199 u190 190),Z717⟩,⟨(R u82 Z1108 82),Z2333,Z3911,(R u82 Z1108 82)⟩,⟨Z1394,Z2682,Z4025,Z1394⟩,⟨(R u98 (R u65 Z1692 65) 98),Z2920,(R Z4131 u109 109),(R u98 (R u65 Z1692 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z1794 u67 67) u107 107),Z2997,Z4162⟩,⟨(R u82 (R u65 Z864 65) 82),Z2059,(R u63 Z3234 63),(R u82 (R u65 Z864 65) 82)⟩,⟨(R Z1180 u95 95),(R Z2456 u176 176),(R Z3939 u76 76),(R Z1180 u95 95)⟩,⟨(R Z1495 u95 95),(R u117 Z2751 117),Z4066,(R Z1495 u95 95)⟩⟩,⟨⟨Z336,Z1852,(R Z3092 u188 188),Z336⟩,⟨(R u91 Z952 91),(R u98 Z2160 98),(R u63 Z3267 63),(R u91 Z952 91)⟩,⟨Z1224,(R u34 (R u18 Z2560 18) 34),Z3981,Z1224⟩,⟨Z1536,(R u63 Z2815 63),Z4090,Z1536⟩⟩,⟨⟨Z618,Z1958,(R u63 Z3128 63),Z618⟩,⟨Z1052,(R (R Z2271 u76 76) u107 107),Z3866,Z1052⟩,⟨(R u82 Z1319 82),(R Z2642 u123 123),Z4012,(R u82 Z1319 82)⟩,⟨(R Z1629 u160 160),Z2891,(R Z4115 u107 107),(R Z1629 u160 160)⟩⟩,⟨⟨(R Z721 u80 80),Z2020,Z3209,(R Z721 u80 80)⟩,⟨(R u82 Z1115 82),Z2368,Z3917,(R u82 Z1115 82)⟩,⟨(R u91 Z1424 91),Z2693,Z4030,(R u91 Z1424 91)⟩,⟨(R u98 Z1730 98),Z2946,Z4135,(R u98 Z1730 98)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u73 73),(R u98 Z1737 98),(R Z2961 u123 123),Z4142⟩,⟨Z789,Z2042,Z3220,Z789⟩,⟨(R Z1153 u151 151),Z2375,(R Z3925 u76 76),(R Z1153 u151 151)⟩,⟨Z1438,(R u117 Z2727 117),Z4052,Z1438⟩⟩,⟨⟨Z275,(R u98 Z1826 98),Z3013,Z4167⟩,⟨(R u82 Z903 82),Z2076,(R u63 Z3239 63),(R u82 Z903 82)⟩,⟨Z1192,(R Z2461 u176 176),Z3948,Z1192⟩,⟨Z1503,(R u117 Z2781 117),Z4072,Z1503⟩⟩,⟨⟨(R Z349 u67 67),(R u117 Z1888 117),Z3112,(R Z349 u67 67)⟩,⟨(R u82 Z999 82),(R (R Z2196 u11 11) u171 171),(R u63 Z3272 63),(R u82 Z999 82)⟩,⟨Z1229,(R u98 (R u82 Z2587 82) 98),Z3994,Z1229⟩,⟨Z1542,(R u127 Z2837 127),Z4102,Z1542⟩⟩,⟨⟨(R u79 Z647 79),(R Z1984 u167 167),(R u127 (R u117 Z3152 117) 127),(R u79 Z647 79)⟩,⟨(R u117 Z1064 117),(R Z2297 u173 173),Z3902,(R u117 Z1064 117)⟩,⟨(R u82 Z1332 82),Z2652,Z4018,(R u82 Z1332 82)⟩,⟨(R (R Z1654 u95 95) u128 128),(R Z2906 u128 128),(R Z4122 u107 107),(R (R Z1654 u95 95) u128 128)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u76 76),(R u98 (R Z1745 u66 66) 98),Z2966,Z4150⟩,⟨Z793,Z2047,(R Z3224 u128 128),Z793⟩,⟨Z1159,(R u63 Z2385 63),(R (R Z3930 u76 76) u109 109),Z1159⟩,⟨(R Z1469 u157 157),(R u117 Z2736 117),Z4056,(R Z1469 u157 157)⟩⟩,⟨⟨Z300,(R u98 Z1836 98),(R u63 Z3019 63),Z300⟩,⟨(R u82 Z910 82),(R u34 Z2125 34),(R u63 Z3245 63),(R u82 Z910 82)⟩,⟨Z1213,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3952,Z1213⟩,⟨Z1527,(R u117 Z2788 117),Z4077,Z1527⟩⟩,⟨⟨(R Z403 u80 80),(R u98 Z1936 98),(R (R Z3119 u123 123) u128 128),(R Z403 u80 80)⟩,⟨(R u82 Z1009 82),Z2229,Z3328,(R u82 Z1009 82)⟩,⟨Z1235,(R Z2616 u179 179),Z3999,Z1235⟩,⟨Z1551,(R u127 (R u117 Z2846 117) 127),Z4107,Z1551⟩⟩,⟨⟨Z671,(R Z2006 u111 111),(R u127 (R u117 Z3165 117) 127),Z671⟩,⟨Z1076,Z2330,(R Z3907 u107 107),Z1076⟩,⟨(R u91 (R u75 Z1375 75) 91),Z2679,Z4022,(R u91 (R u75 Z1375 75) 91)⟩,⟨(R u34 (R u1 Z1666 1) 34),(R Z2911 u128 128),(R Z4127 u109 109),(R u34 (R u1 Z1666 1) 34)⟩⟩⟩,⟨⟨⟨(R u65 Z221 65),Z1763,Z2992,Z4155⟩,⟨Z797,Z2054,(R Z3229 u128 128),Z797⟩,⟨(R Z1176 u95 95),(R u63 Z2396 63),(R Z3936 u76 76),(R Z1176 u95 95)⟩,⟨Z1479,(R u117 Z2748 117),Z4062,Z1479⟩⟩,⟨⟨Z330,(R u98 Z1840 98),(R u63 Z3030 63),Z330⟩,⟨Z917,(R u98 Z2154 98),(R (R u127 (R (R (R Z3263 u95 95) u111 111) u123 123) 127) u128 128),Z917⟩,⟨Z1218,(R u117 Z2525 117),Z3958,Z1218⟩,⟨Z1532,Z2806,(R Z4082 u107 107),Z1532⟩⟩,⟨⟨(R (R (R Z509 u66 66) u73 73) u76 76),(R u98 Z1944 98),Z3124,(R (R (R Z509 u66 66) u73 73) u76 76)⟩,⟨Z1021,Z2242,Z3641,Z1021⟩,⟨(R Z1286 u73 73),Z2627,Z4006,(R Z1286 u73 73)⟩,⟨(R u63 Z1568 63),(R u127 Z2852 127),Z4112,(R u63 Z1568 63)⟩⟩,⟨⟨(R Z718 u80 80),Z2011,(R Z3200 u190 190),(R Z718 u80 80)⟩,⟨(R u82 Z1109 82),Z2339,Z3914,(R u82 Z1109 82)⟩,⟨Z1413,Z2690,Z4026,Z1413⟩,⟨(R u98 (R u65 Z1694 65) 98),(R Z2933 u185 185),(R Z4132 u109 109),(R u98 (R u65 Z1694 65) 98)⟩⟩⟩,⟨⟨⟨(R u65 Z233 65),(R (R Z1796 u67 67) u107 107),Z2998,Z4163⟩,⟨(R u82 (R u65 Z866 65) 82),Z2060,(R u63 Z3235 63),(R u82 (R u65 Z866 65) 82)⟩,⟨(R Z1181 u95 95),(R Z2457 u176 176),Z3942,(R Z1181 u95 95)⟩,⟨(R Z1496 u95 95),(R u117 Z2752 117),Z4067,(R Z1496 u95 95)⟩⟩,⟨⟨(R u79 Z340 79),Z1854,(R Z3093 u188 188),(R u79 Z340 79)⟩,⟨(R u91 Z961 91),(R u98 Z2161 98),(R u63 Z3268 63),(R u91 Z961 91)⟩,⟨Z1225,(R u34 (R u18 Z2561 18) 34),Z3982,Z1225⟩,⟨Z1538,(R u63 Z2823 63),Z4092,Z1538⟩⟩,⟨⟨Z625,Z1959,(R u63 Z3136 63),Z625⟩,⟨(R u117 Z1053 117),(R (R Z2273 u76 76) u107 107),(R Z3895 u76 76),(R u117 Z1053 117)⟩,⟨(R u82 Z1323 82),(R Z2644 u123 123),Z4013,(R u82 Z1323 82)⟩,⟨(R Z1630 u160 160),Z2897,(R Z4117 u107 107),(R Z1630 u160 160)⟩⟩,⟨⟨(R Z723 u80 80),Z2021,Z3210,(R Z723 u80 80)⟩,⟨(R u82 Z1119 82),Z2369,(R Z3918 u76 76),(R u82 Z1119 82)⟩,⟨(R u91 Z1425 91),Z2694,Z4031,(R u91 Z1425 91)⟩,⟨(R u98 Z1731 98),Z2947,Z4137,(R u98 Z1731 98)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
