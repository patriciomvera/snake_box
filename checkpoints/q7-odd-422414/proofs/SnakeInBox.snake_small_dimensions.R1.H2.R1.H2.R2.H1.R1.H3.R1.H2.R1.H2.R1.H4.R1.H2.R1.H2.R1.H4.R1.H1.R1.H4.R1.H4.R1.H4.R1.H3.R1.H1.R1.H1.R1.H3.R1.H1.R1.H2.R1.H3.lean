import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1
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
private def s2576098 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 13087752250) (lf 90119) (lf 90119)) (lf 100066833784994) (lf 15906611405) (lf 3178761)) (node (node (lf 43431850270727) (lf 827482) (lf 43431850270727) (lf 43431850270727)) (lf 106114751733905) (lf 118211594469526) (lf 3457359)) (node (lf 100615582834823) (lf 136901614297269) (lf 1585320401323098192) (lf 9664225296)) (node (lf 157232243359758) (lf 12953526449) (lf 133605831098546) (lf 10604036126))) (node (node (node (lf 1543626759) (lf 12885639232) (lf 1543626759) (lf 1543626759)) (lf 15637815465) (lf 62127843418129) (lf 3473695)) (node (node (lf 86871083442310) (lf 1876080) (lf 86871083442310) (lf 86871083442310)) (lf 6863008549520194945170) (lf 123709622509769) (lf 3514795)) (node (lf 48932092846089) (lf 9150418326558640242840) (lf 1876195) (lf 100065759117336)) (node (lf 15100797073) (lf 1745097) (lf 2039929) (lf 14362001443))) (node (node (node (lf 92918464454791) (lf 15033983072) (lf 92918464454791) (lf 92918464454791)) (lf 3288702989) (lf 133605092925651) (lf 3440943)) (node (node (lf 12013723795) (lf 138555109113976) (lf 12013723795) (lf 12013723795)) (lf 12685058197) (lf 6241869899) (lf 3244397)) (node (lf 50031738724379) (lf 846779546229620890) (lf 136904835670185) (lf 86871887822876)) (node (lf 1008911880117485712) (lf 5436416071) (lf 942171) (lf 12482723886))) (node (node (node (lf 13624270987) (lf 1876046) (lf 13624270987) (lf 13624270987)) (lf 1360113478899417126) (lf 14564368533) (lf 3440961)) (node (lf 30238247673875) (lf 100617260679318) (lf 68725987057741) (lf 3449251)) (node (lf 1286173) (lf 139100906021037) (lf 1657386792527921232) (lf 136349911810076)) (node (lf 1482921) (lf 8560262142083443769480) (lf 139104597278908) (lf 105565330604086)))) (node (node (node (node (lf 1204359) (lf 123157785346106) (lf 1204359) (lf 1204359)) (lf 3825541159) (lf 43435743043599) (lf 3457297)) (node (node (lf 25840603750411) (lf 16241279066) (lf 25840603750411) (lf 25840603750411)) (lf 105564995911824) (lf 53332287348809) (lf 3359063)) (node (lf 118208171532435) (lf 101717107875993) (lf 193520556769360) (lf 9664413712)) (node (lf 10671579279) (lf 680003) (lf 139104933028083) (lf 138549069316126))) (node (node (node (lf 9597689991) (lf 12885737536) (lf 9597689991) (lf 9597689991)) (lf 8560118009301034123400) (lf 123709085524113) (lf 3227941)) (node (node (lf 10035389090457605750792) (lf 16644874360) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 4094074931) (lf 119311441666201) (lf 3309923)) (node (lf 14563877013) (lf 4094124075) (lf 57731273252903) (lf 13087473688)) (node (lf 15100780697) (lf 1876181) (lf 1693419988130136120) (lf 15033720928))) (node (node (node (lf 1138699) (lf 917571) (lf 1138699) (lf 1138699)) (lf 7315234829) (lf 6241820755) (lf 3277107)) (node (lf 14161436819) (lf 1499191) (lf 6107521051) (lf 3375473)) (node (lf 50029859659787) (lf 35738221977629) (lf 1941675) (lf 102265050841116)) (node (lf 811043) (lf 7047159881) (lf 2072701) (lf 639022))) (node (node (node (lf 15944059559947) (lf 16643981390) (lf 15944059559947) (lf 15944059559947)) (lf 1450033) (lf 1761367) (lf 3547567)) (node (lf 30238247673863) (lf 35737953558569) (lf 123709890928797) (lf 3342715)) (node (lf 12684861595) (lf 139101174472861) (lf 1990771) (lf 10603577374)) (node (lf 1876149) (lf 12175256454401242972170) (lf 3187075) (lf 117659958689846)))) (node (node (node (node (lf 1335435) (lf 12483166266) (lf 1335435) (lf 1335435)) (lf 7046897705) (lf 1504245711217672206) (lf 3424537)) (node (node (lf 43433863536647) (lf 15033221216) (lf 43433863536647) (lf 43433863536647)) (lf 102816619602099) (lf 66526963769429) (lf 3359067)) (node (lf 118209782210711) (lf 136902151184565) (lf 123709823844560) (lf 133050571571216)) (node (lf 10671595673) (lf 1728707) (lf 139104664576181) (lf 12215148598))) (node (node (node (lf 11208351879) (lf 138551351017536) (lf 11208351879) (lf 11208351879)) (lf 12550774955) (lf 123159329702032) (lf 3309863)) (node (node (lf 3422724115) (lf 16241279078) (lf 3422724115) (lf 3422724115)) (lf 7852204085) (lf 136903762026649) (lf 3457383)) (node (lf 17044376608787) (lf 3959775259) (lf 1612345298024710182) (lf 123155503644696)) (node (lf 12953264273) (lf 56630151028807) (lf 136905574121688) (lf 1335408))) (node (node (node (lf 2885804043) (lf 16643981379) (lf 2885804043) (lf 2885804043)) (lf 15906218155) (lf 5973385237) (lf 3424567)) (node (lf 29139004497941) (lf 1396146124410372118) (lf 53332555817037) (lf 3506545)) (node (lf 102814874558611) (lf 68723839311901) (lf 1663147) (lf 10469621788)) (node (lf 1859747) (lf 14564270279) (lf 8389501021) (lf 827438))) (node (node (node (lf 86321394720907) (lf 14362124374) (lf 86321394720907) (lf 86321394720907)) (lf 35737416622097) (lf 1540278906820018198) (lf 3342661)) (node (lf 30238650327047) (lf 66524279136281) (lf 139103053717661) (lf 85771570872336)) (node (lf 14832345229) (lf 1581121) (lf 7718330419) (lf 10603749406)) (node (lf 56628540153895) (lf 6241755211) (lf 3293443) (lf 15369420854)))) (node (node (node (node (lf 873787397950750854) (lf 12885450816) (lf 873787397950750854) (lf 873787397950750854)) (lf 11342766217) (lf 62128917192783) (lf 3522845)) (node (node (lf 87420906365063) (lf 138553498501216) (lf 87420906365063) (lf 87420906365063)) (lf 102816619585683) (lf 66526963769369) (lf 3375457)) (node (lf 1253401) (lf 136902151184537) (lf 827491) (lf 86871619387416)) (node (lf 10671562897) (lf 1646787) (lf 9298276040563618513076) (lf 12886237248))) (node (node (node (lf 13356032135) (lf 14362894422) (lf 13356032135) (lf 13356032135)) (lf 4094009387) (lf 47834460741651) (lf 3244331)) (node (node (lf 3422773267) (lf 16643981424) (lf 3422773267) (lf 3422773267)) (lf 12148170901) (lf 136903761928345) (lf 3228009)) (node (lf 32437539397651) (lf 102816351084699) (lf 66527500755017) (lf 10201464856)) (node (lf 864778000343957648) (lf 98531217821732469624815622) (lf 1121530463204868280) (lf 16644333688))) (node (node (node (lf 10403029131) (lf 14362001486) (lf 10403029131) (lf 10403029131)) (lf 15906349229) (lf 16443416787) (lf 3277117)) (node (lf 954862087519248530) (lf 828762948696850582) (lf 51133398229021) (lf 3342709)) (node (lf 711654513434574986) (lf 106115557187741) (lf 68727060930605) (lf 10469810204)) (node (lf 1384611) (lf 15638077641) (lf 139104664395965) (lf 16241279022))) (node (node (node (lf 1171471) (lf 133055269191766) (lf 1171471) (lf 1171471)) (lf 35737416572945) (lf 972895731106496662) (lf 3244363)) (node (lf 118207768879251) (lf 66524816023593) (lf 1135030266232471708) (lf 9664053264)) (node (lf 17044242358287) (lf 175926223011888) (lf 133605898215603) (lf 10603937822)) (node (lf 88858040197222780681601030) (lf 14027432139) (lf 3482023) (lf 136351656640566))))) (node (node (node (node (node (lf 155659) (lf 12482887738) (lf 155659) (lf 155659)) (lf 92370185240710) (lf 14832738445) (lf 3326217)) (node (node (lf 25840603766799) (lf 1876058) (lf 25840603766799) (lf 25840603766799)) (lf 105564995944616) (lf 1777753) (lf 3490127)) (node (lf 118207768879239) (lf 106115288719529) (lf 1585320401323098192) (lf 13087408144)) (node (lf 157232243326990) (lf 106115490054320) (lf 2007157) (lf 10604118046))) (node (node (node (lf 4764852231) (lf 123158187999296) (lf 4764852231) (lf 4764852231)) (lf 12416524425) (lf 53331750363153) (lf 3490079)) (node (node (lf 86871016292486) (lf 16241279077) (lf 86871016292486) (lf 86871016292486)) (lf 8929043885775664726162) (lf 136904298930391) (lf 3539297)) (node (lf 10330573028832560988180) (lf 9150449853405433495704) (lf 1908965) (lf 102264782405656)) (node (lf 15101075615) (lf 1876169) (lf 66527500640313) (lf 14362632278))) (node (node (node (lf 92919001325703) (lf 1876163) (lf 92919001325703) (lf 92919001325703)) (lf 7315267629) (lf 133605092909203) (lf 3457327)) (node (lf 14161207443) (lf 16443220149) (lf 6241869851) (lf 3309933)) (node (lf 32437673615379) (lf 102816283967642) (lf 128108407095464) (lf 10940022812)) (node (lf 319523) (lf 7047028807) (lf 942139) (lf 12885426222))) (node (node (node (lf 11476885643) (lf 835662) (lf 11476885643) (lf 11476885643)) (lf 1360113478899417102) (lf 16443482325) (lf 3473729)) (node (lf 17044108140551) (lf 1515577) (lf 53332555702301) (lf 3539321)) (node (lf 10478164980977407000588) (lf 139100906021021) (lf 1657386792527921200) (lf 138548935098396)) (node (lf 1876137) (lf 1663051) (lf 139104060407996) (lf 12214362166)))) (node (node (node (node (lf 1335431) (lf 12483076154) (lf 1335431) (lf 1335431)) (lf 2751782921) (lf 1504246261309063238) (lf 3490065)) (node (node (lf 43432789794827) (lf 16643981402) (lf 43432789794827) (lf 43432789794827)) (lf 1466419) (lf 66526963769431) (lf 3424599)) (node (lf 118209782145171) (lf 136901614297257) (lf 1585320401323098192) (lf 123154966773776)) (node (lf 10671546511) (lf 811075) (lf 136905641320661) (lf 376867))) (node (node (node (lf 11208302727) (lf 12885819456) (lf 11208302727) (lf 11208302727)) (lf 1400875) (lf 123159329734856) (lf 3260709)) (node (node (lf 10035389090457605734408) (lf 16912449637) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 7852171315) (lf 136903762043033) (lf 3342691)) (node (lf 14564139161) (lf 4094124059) (lf 1612345848116297798) (lf 10201186328)) (node (lf 12953297041) (lf 1026937276964864194) (lf 1693419987324829752) (lf 835619))) (node (node (node (lf 1812045835) (lf 1597552) (lf 1812045835) (lf 1812045835)) (lf 11879686315) (lf 5704933397) (lf 3309875)) (node (lf 7748434236364146507923) (lf 1396146674501828646) (lf 12765561280206010400794) (lf 3441009)) (node (lf 50031738740763) (lf 68723839311925) (lf 15906660555) (lf 105563585773596)) (node (lf 1368227) (lf 5973286921) (lf 8389566573) (lf 14362001454))) (node (node (node (lf 24740957921293) (lf 16912449614) (lf 24740957921293) (lf 24740957921293)) (lf 35737416622125) (lf 1540279456911474758) (lf 3178821)) (node (lf 47830433718279) (lf 35737953558553) (lf 139103322218701) (lf 3416479)) (node (lf 14832345243) (lf 139100905906333) (lf 7852679251) (lf 100066161770526)) (node (lf 1026919682631073954) (lf 13758980235) (lf 3227907) (lf 12214550582)))) (node (node (node (node (lf 1597579) (lf 133053390143546) (lf 1597579) (lf 1597579)) (lf 7046766601) (lf 1712209) (lf 3522841)) (node (node (lf 43433863667727) (lf 15033303136) (lf 43433863667727) (lf 43433863667727)) (lf 133602945179827) (lf 53332287332377) (lf 3391835)) (node (lf 118209782145159) (lf 136901614280857) (lf 1859683) (lf 136349106503696)) (node (lf 10671595665) (lf 1859779) (lf 139104933028053) (lf 12482723875))) (node (node (node (lf 13355835527) (lf 639043) (lf 13355835527) (lf 13355835527)) (lf 12550758539) (lf 1728595) (lf 3326247)) (node (node (lf 1812127763) (lf 16643981414) (lf 1812127763) (lf 1812127763)) (lf 7852236853) (lf 136904298930377) (lf 3506535)) (node (lf 17044376608779) (lf 103916399648939) (lf 1908841) (lf 10201374744)) (node (lf 15100747921) (lf 56630687948871) (lf 136905574121656) (lf 16241279011))) (node (node (node (lf 5033287691) (lf 16644595832) (lf 5033287691) (lf 5033287691)) (lf 12685025453) (lf 7852433429) (lf 3473719)) (node (lf 46731190542357) (lf 101717107957927) (lf 68725987057755) (lf 3539313)) (node (lf 102814874558603) (lf 95509714816837451367415836) (lf 129757540335786) (lf 117658213859356)) (node (lf 434221) (lf 15638012103) (lf 8389500989) (lf 1876014))) (node (node (node (lf 112710479126669) (lf 15369683030) (lf 112710479126669) (lf 112710479126669)) (lf 62126769446959) (lf 119311441748167) (lf 3162439)) (node (lf 47832447049751) (lf 35737953542169) (lf 139103053652125) (lf 86871082516496)) (node (lf 14832607389) (lf 35738222010417) (lf 134706483716307) (lf 13087522846)) (node (lf 30239724199943) (lf 7315529805) (lf 3326211) (lf 12214648886)))) (node (node (node (node (lf 1105927) (lf 13087801408) (lf 1105927) (lf 1105927)) (lf 15637749927) (lf 53331750412305) (lf 3359007)) (node (node (lf 711647915559436422) (lf 835685) (lf 711647915559436422) (lf 711647915559436422)) (lf 133603213631667) (lf 123709622509781) (lf 3440993)) (node (lf 48929945346069) (lf 136901614182553) (lf 860261) (lf 10200834072)) (node (lf 12953313433) (lf 1679555) (lf 9150688575524852891828) (lf 1597603))) (node (node (node (lf 7305658333200028598407) (lf 737347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3020251149) (lf 63228026216531) (lf 3309867)) (node (node (lf 10403094675) (lf 16912449648) (lf 10403094675) (lf 10403094675)) (lf 16443154611) (lf 8265118743802991411352) (lf 3309929)) (node (lf 50029725442067) (lf 103366643826858) (lf 66528037642281) (lf 133051108442136)) (node (lf 1008893188419813520) (lf 118210990497927) (lf 1024115) (lf 16912449571))) (node (node (node (lf 13624254603) (lf 737358) (lf 13624254603) (lf 13624254603)) (lf 15906218125) (lf 14295916693) (lf 3350935)) (node (lf 954862087519273109) (lf 101167352135846) (lf 68725718605853) (lf 3252619)) (node (lf 837756402579759250) (lf 139101174472891) (lf 13429788191944442740780) (lf 10469818396)) (node (lf 1417379) (lf 15638143177) (lf 139104127525053) (lf 16643981358))) (node (node (node (lf 17043571204107) (lf 136353804124246) (lf 17043571204107) (lf 17043571204107)) (lf 62126769446953) (lf 118761685926038) (lf 3342667)) (node (lf 87421443301511) (lf 66524816023577) (lf 1135030266232406172) (lf 100065222246416)) (node (lf 1288046537603203086) (lf 175926222979120) (lf 134156727894226) (lf 123155906297886)) (node (lf 88859811120682653817520134) (lf 14832738507) (lf 3514795) (lf 138550679928886))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 117660227125306) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 100066766635142) (lf 15906480269) (lf 3293453)) (node (node (lf 43432789811215) (lf 835674) (lf 43432789811215) (lf 43432789811215)) (lf 97318323159184) (lf 53332287348821) (lf 3539279)) (node (lf 118209782161559) (lf 106115288719513) (lf 193520556802136) (lf 9664315408)) (node (lf 1288046537603203086) (lf 581699) (lf 66528306159669) (lf 133051511095326))) (node (node (node (lf 2617434119) (lf 12885729344) (lf 2617434119) (lf 2617434119)) (lf 15637881001) (lf 62128917192721) (lf 3522847)) (node (node (lf 1187857) (lf 16242221170) (lf 1187857) (lf 1187857)) (lf 8929061900174174208146) (lf 123709622509721) (lf 3162467)) (node (lf 12416393367) (lf 9150449853405299277976) (lf 1941733) (lf 105563317338136)) (node (lf 10537345169) (lf 1745101) (lf 1693419988130267224) (lf 737315))) (node (node (node (lf 92919001391241) (lf 835651) (lf 92919001391241) (lf 92919001391241)) (lf 4094009357) (lf 963886882651390098) (lf 3506479)) (node (lf 12013756563) (lf 16443154581) (lf 6107586635) (lf 3342701)) (node (lf 50029859659795) (lf 1548349) (lf 1941731) (lf 10469359644)) (node (lf 352291) (lf 4899528713) (lf 745531) (lf 548910))) (node (node (node (lf 13624369291) (lf 917582) (lf 13624369291) (lf 13624369291)) (lf 1360113478899384334) (lf 14832803989) (lf 3506497)) (node (lf 30238650343447) (lf 35737953558581) (lf 68725987057693) (lf 3187075)) (node (lf 10478164998020038606868) (lf 139101174472885) (lf 1657386792527724592) (lf 10603487262)) (node (lf 1482925) (lf 50033081294923) (lf 1139544861982818492) (lf 13087719478)))) (node (node (node (node (lf 1597575) (lf 15369453626) (lf 1597575) (lf 1597575)) (lf 3825606697) (lf 1504246261309063182) (lf 3522833)) (node (node (lf 43433863536651) (lf 16912449626) (lf 43433863536651) (lf 43433863536651)) (lf 32439284424723) (lf 53332287348761) (lf 3473751)) (node (lf 100615985488007) (lf 136901614297241) (lf 15101305049) (lf 9664512016)) (node (lf 87421577519247) (lf 1630403) (lf 136905641320629) (lf 1335342))) (node (node (node (lf 13355786375) (lf 133053792796736) (lf 13355786375) (lf 13355786375)) (lf 10994520700901422022666) (lf 114912656949392) (lf 3309861)) (node (node (lf 11879456911) (lf 16913309820) (lf 11879456911) (lf 11879456911)) (lf 4094107701) (lf 136904298930389) (lf 3359079)) (node (lf 7969822186296669536392) (lf 3959840811) (lf 1612345848116297766) (lf 117657945423896)) (node (lf 15100780689) (lf 1630279) (lf 136905641107641) (lf 1335398))) (node (node (node (lf 2885787659) (lf 16241279043) (lf 2885787659) (lf 2885787659)) (lf 12684992683) (lf 6241853525) (lf 3326259)) (node (lf 1220629) (lf 1396146674501828630) (lf 1810525) (lf 3457393)) (node (lf 85232590957988797898440714) (lf 35738221912093) (lf 15906660523) (lf 10469531676)) (node (lf 1400995) (lf 7047028745) (lf 8389566557) (lf 737326))) (node (node (node (lf 42333143965709) (lf 14362034262) (lf 42333143965709) (lf 42333143965709)) (lf 62125695688749) (lf 1540279456911474710) (lf 3227973)) (node (lf 47832447000599) (lf 66524816023607) (lf 123709890863261) (lf 3383707)) (node (lf 121508719730843) (lf 7084401006900703232156) (lf 7852679219) (lf 102265185058846)) (node (lf 1368103) (lf 112163810721930) (lf 3260675) (lf 123157516910646)))) (node (node (node (node (lf 1335443) (lf 136351925076026) (lf 1335443) (lf 1335443)) (lf 11879653543) (lf 53331750412365) (lf 3244315)) (node (node (lf 81605370651179753903570950) (lf 133055940280416) (lf 81605370651179753903570950) (lf 81605370651179753903570950)) (lf 102816485367955) (lf 66526963769417) (lf 3539291)) (node (lf 6715326495144419672198) (lf 106115288604825) (lf 13060808269526108487714) (lf 138548129792016)) (node (lf 12953313437) (lf 696397) (lf 139104933028021) (lf 12483584058))) (node (node (node (lf 11208417415) (lf 1597518) (lf 11208417415) (lf 11208417415)) (lf 837764100167843978) (lf 50033618231379) (lf 3162411)) (node (node (lf 3422740499) (lf 16912449638) (lf 3422740499) (lf 3422740499)) (lf 12416622771) (lf 123709622395033) (lf 3539303)) (node (lf 32437673631771) (lf 103916399648923) (lf 66528037642343) (lf 15369175064)) (node (lf 15101075609) (lf 47834057990151) (lf 136905573990584) (lf 16241680498))) (node (node (node (lf 2885902347) (lf 16912449603) (lf 2885902347) (lf 2885902347)) (lf 15906250925) (lf 14564368595) (lf 3506487)) (node (lf 10182981059645284720658) (lf 101717107957911) (lf 53332555816989) (lf 3178869)) (node (lf 102815008776339) (lf 106115557187765) (lf 1941613) (lf 10469720092)) (node (lf 827437) (lf 13490512009) (lf 8389369917) (lf 835630))) (node (node (node (lf 918828892453707914) (lf 14362132566) (lf 918828892453707914) (lf 918828892453707914)) (lf 62125695688721) (lf 119311441748119) (lf 3211591)) (node (lf 87421443301523) (lf 66524816023605) (lf 1135030266232471756) (lf 9663963152)) (node (lf 8117414155484147122316) (lf 1441187618913452080) (lf 134706483716275) (lf 10603839518)) (node (lf 56628540203047) (lf 5436448781) (lf 3350935) (lf 12214730806)))) (node (node (node (node (lf 1543577607) (lf 12885540928) (lf 1543577607) (lf 1543577607)) (lf 12416589993) (lf 62127843434513) (lf 3408159)) (node (node (lf 79174434898054) (lf 1876070) (lf 79174434898054) (lf 79174434898054)) (lf 133602945163411) (lf 136903762043093) (lf 3473761)) (node (lf 31337759301641) (lf 7084382990303170461848) (lf 893029) (lf 10939990040)) (node (lf 15100797081) (lf 1745091) (lf 9298262528114529304756) (lf 639011))) (node (node (node (lf 1122313) (lf 1597530) (lf 1122313) (lf 1122313)) (lf 7315234859) (lf 50033618214931) (lf 3326251)) (node (node (lf 12013707411) (lf 136355683172466) (lf 12013707411) (lf 12013707411)) (lf 12685090997) (lf 9150593986187708924056) (lf 3342697)) (node (lf 32437539397643) (lf 103366643826842) (lf 108807751456828358694338600) (lf 136349643374616)) (node (lf 1008911880251736216) (lf 109964519030918) (lf 1024091) (lf 16912769148))) (node (node (node (lf 10403045515) (lf 15033172046) (lf 10403045515) (lf 10403045515)) (lf 8707709976289488486540) (lf 14832836821) (lf 3375425)) (node (lf 1237015) (lf 101167352135830) (lf 68725987057749) (lf 3375481)) (node (lf 837756402579759242) (lf 139100906021045) (lf 16980484301) (lf 10469900316)) (node (lf 1482915) (lf 14564270217) (lf 139104597410012) (lf 16912449582))) (node (node (node (lf 25839664226315) (lf 138552827412566) (lf 25839664226315) (lf 25839664226315)) (lf 62126769446929) (lf 972895731106496662) (lf 3359055)) (node (lf 100615985504407) (lf 106115288719541) (lf 1135028616360984732) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 12953559225) (lf 134156727894194) (lf 10604027934)) (node (lf 100616656707719) (lf 14832771277) (lf 3547567) (lf 105565599039546))))) (node (node (node (node (node (lf 1138823) (lf 12482986042) (lf 1138823) (lf 1138823)) (lf 1384489) (lf 44535523139655) (lf 3244303)) (node (node (lf 43433863553039) (lf 917594) (lf 43433863553039) (lf 43433863553039)) (lf 105564995944592) (lf 48934106603545) (lf 3342675)) (node (lf 100615985488019) (lf 136902151184567) (lf 193520556802128) (lf 117657408552976)) (node (lf 10671579287) (lf 614467) (lf 112434676543674628493180980) (lf 136350046027806))) (node (node (node (lf 4765048839) (lf 15369502784) (lf 4765048839) (lf 4765048839)) (lf 15637749897) (lf 123709085556881) (lf 3178789)) (node (node (lf 10035389090457605750796) (lf 16643981413) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 3825639475) (lf 136903762043081) (lf 3228003)) (node (lf 14563877015) (lf 1531963) (lf 2007269) (lf 10201096216)) (node (lf 12953297049) (lf 1876173) (lf 1693419988130267192) (lf 1335386))) (node (node (node (lf 110512261177481) (lf 1597542) (lf 110512261177481) (lf 110512261177481)) (lf 7315365933) (lf 1089987672217763986) (lf 3522863)) (node (lf 14161240211) (lf 9002857885867424759956) (lf 6107586587) (lf 3285391)) (node (lf 32437673615371) (lf 35738222026781) (lf 1941707) (lf 100066027552796)) (node (lf 417827) (lf 5973352521) (lf 1702428836518117434) (lf 1597486))) (node (node (node (lf 7453250302387237781643) (lf 16241279054) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 1360112928808026126) (lf 16443416725) (lf 3522881)) (node (lf 47830836387863) (lf 31339772813337) (lf 139103322218709) (lf 3219847)) (node (lf 10478164998020038606860) (lf 139101174472877) (lf 1657386792259289136) (lf 10940039198)) (node (lf 1876141) (lf 50033081278475) (lf 3162371) (lf 12214452278)))) (node (node (node (node (lf 1204363) (lf 12483084346) (lf 1204363) (lf 1204363)) (lf 3825541129) (lf 1504246261309030414) (lf 3293461)) (node (node (lf 25840603750407) (lf 15369764960) (lf 25840603750407) (lf 25840603750407)) (lf 92487031319405306755432466) (lf 66526426882073) (lf 3539287)) (node (lf 118208171532423) (lf 106115288703129) (lf 15101305041) (lf 9664593936)) (node (lf 87421510402190) (lf 1663171) (lf 139104664576213) (lf 12214255651))) (node (node (node (lf 10134610055) (lf 136352327729216) (lf 10134610055) (lf 10134610055)) (lf 102815948431499) (lf 123159329734800) (lf 3326245)) (node (node (lf 7674638247921714299016) (lf 917606) (lf 7674638247921714299016) (lf 7674638247921714299016)) (lf 3825639445) (lf 123709622493337) (lf 3424615)) (node (lf 1269787) (lf 3959840795) (lf 1612345848116068390) (lf 10201284632)) (node (lf 15101075613) (lf 47834058006599) (lf 136904835801273) (lf 917539))) (node (node (node (lf 1812062219) (lf 16241942642) (lf 1812062219) (lf 1812062219)) (lf 11611234445) (lf 7852466261) (lf 3359031)) (node (lf 15944596496403) (lf 1396146674501730326) (lf 53332555817045) (lf 3482023)) (node (lf 102815008792731) (lf 68723839311917) (lf 1859755) (lf 13087506460)) (node (lf 1466531) (lf 14027399367) (lf 8389566525) (lf 15033172014))) (node (node (node (lf 9887797121271134789642) (lf 123159664394326) (lf 9887797121271134789642) (lf 9887797121271134789642)) (lf 35737416622121) (lf 1540279456911376406) (lf 3293509)) (node (lf 30238650327059) (lf 31339772715033) (lf 139103322218653) (lf 83572547584016)) (node (lf 12684861589) (lf 9298023808193998979228) (lf 7718330451) (lf 105563719991326)) (node (lf 30239724216359) (lf 1679437) (lf 3285391) (lf 12214640694)))) (node (node (node (node (lf 1597587) (lf 138550948364346) (lf 1597587) (lf 1597587)) (lf 12416524455) (lf 53331750412361) (lf 3391773)) (node (node (lf 87420906365067) (lf 136354475212896) (lf 87420906365067) (lf 87420906365067)) (lf 133603213615283) (lf 53332287234073) (lf 3318163)) (node (lf 7895918115861830975622) (lf 136902151184553) (lf 1089996469384528034) (lf 85772107743256)) (node (lf 15100797085) (lf 11953940565911115726914) (lf 139104664330421) (lf 12885426211))) (node (node (node (lf 13355901063) (lf 14362001475) (lf 13355901063) (lf 13355901063)) (lf 3288703019) (lf 63227757764691) (lf 3195179)) (node (node (lf 5570224147) (lf 16241279088) (lf 5570224147) (lf 5570224147)) (lf 12685058227) (lf 136904298930329) (lf 3211625)) (node (lf 50029859676187) (lf 103916399583387) (lf 62129454243913) (lf 10201382936)) (node (lf 15101075601) (lf 56630151012359) (lf 136904768684216) (lf 16643981347))) (node (node (node (lf 5033517067) (lf 16913031292) (lf 5033517067) (lf 5033517067)) (lf 12684992653) (lf 14832804051) (lf 3522871)) (node (lf 117110136316053) (lf 101717107859607) (lf 51133398294557) (lf 3309941)) (node (lf 102815008776331) (lf 106115557187757) (lf 68727060930637) (lf 123155772080156)) (node (lf 10773348927599370633250) (lf 14564335817) (lf 139104664527037) (lf 917550))) (node (node (node (lf 918828892453732493) (lf 14362214486) (lf 918828892453732493) (lf 918828892453732493)) (lf 62126769446957) (lf 118761685926086) (lf 3162443)) (node (lf 100615582834835) (lf 35737953443865) (lf 1008927826794610844) (lf 10939924496)) (node (lf 1302559) (lf 175926223011896) (lf 134706483585203) (lf 117658348077086)) (node (lf 56628540137479) (lf 7315628109) (lf 3449251) (lf 133053121708086)))) (node (node (node (node (lf 2617319431) (lf 117660629778496) (lf 2617319431) (lf 2617319431)) (lf 11879653513) (lf 62128917192781) (lf 3440927)) (node (node (lf 86871083442314) (lf 917605) (lf 86871083442314) (lf 86871083442314)) (lf 133603213598867) (lf 119311441764505) (lf 3490145)) (node (lf 48929945346057) (lf 9150449853405433594008) (lf 958565) (lf 10200924184)) (node (lf 12953313425) (lf 1679561) (lf 9298276040562678857908) (lf 1335374))) (node (node (node (lf 9740205152083657170950) (lf 15033172035) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 4094042157) (lf 102158438020455122562727954) (lf 3359023)) (node (node (lf 10403111059) (lf 138554706460786) (lf 10403111059) (lf 10403111059)) (lf 16443187381) (lf 6241869907) (lf 3178861)) (node (lf 50029725442059) (lf 103366643761306) (lf 108807751488355205353373736) (lf 138548666662936)) (node (lf 1008911880251736208) (lf 1646665) (lf 1024059) (lf 12214255662))) (node (node (node (lf 11476787339) (lf 827470) (lf 11476787339) (lf 11476787339)) (lf 26941189316623) (lf 16443449557) (lf 3408193)) (node (lf 17044108140563) (lf 101167352037526) (lf 53332555767837) (lf 3424633)) (node (lf 837755303000948874) (lf 103916399599773) (lf 16980484269) (lf 133051376877596)) (node (lf 1417385) (lf 15638012041) (lf 139104597409980) (lf 102266795671606))) (node (node (node (lf 25839664226311) (lf 15033172058) (lf 25839664226311) (lf 25839664226311)) (lf 106114751766673) (lf 118761685827734) (lf 3440975)) (node (lf 118208171548823) (lf 101717107974297) (lf 1843297) (lf 105562780467216)) (node (lf 157232243359766) (lf 12953559217) (lf 134156727763122) (lf 15369224222)) (node (lf 819747502366670982) (lf 15906513101) (lf 3383707) (lf 12482797626))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x230e38582750f9d 0x1f0a462c51d0ab5 0x1bfa463c27504fa 0x231e46386f904e6) (w 0x14b2464c4190815 0xeaa465c1c30392 0x231c2b348cd87ae 0x23460418262919f)) (q (w 0x1974469c6ed0d59 0x235e376861a91ab 0x236e0bf88d98cba 0x1abc46ec6e10c81) (w 0x224429a889691bf 0x238e24c873691c3 0x1bb432e48e58a6a 0x224c24c873891cf))) (q (q (w 0x52c0bf48e99172 0x23b602f809a91d7 0x199a477c0bf0679 0x1ad41bd88f18bfa) (w 0x1abc370861e91e7 0x22cc471889091eb 0xdec2fd866491c7 0x1b8436f48f78c46)) (q (w 0x169c47dc66111f3 0x1b7c37086ca91fb 0x240625483aa91ff 0x1a6a481c6ed0c7d) (w 0x241e36f89058dc2 0x242e2d489098a12 0x1a62486c5350b49 0x24460c1890f91ae)))) (q (q (q (w 0x171440a49138a12 0x17143b649159116 0x1bb436e49178ef2 0x246e37686989233) (w 0x1b7248ec90f0a11 0x2434295891f91a6 0x171440849218a6a 0x17144074923910e)) (q (w 0x10943864925910a 0x10943794927915e 0x1a5c31649298f06 0xe5c495c1d70cde) (w 0x16a447d837a925b 0x24c62fc86b0925f 0x18fa499c91d02fd 0x2464327463f91ce))) (q (q (w 0x246637686c891cf 0x17fc49ac6990a11 0x24e62fe8624926f 0x1b6c360493b8302) (w 0x75c2ad8629127b 0x156c49e866c927f 0x1a84305493d872e 0x25060fa82608c17)) (q (w 0x1b224a1c29b05b9 0x4bc19f49459206 0xa6c19d49478302 0x252e139837a9293) (w 0x253644384d50eb9 0x18824a7c66106f5 0xcf24a8c6430d9e 0x20224a9c29f02aa))))) (q (q (q (q (w 0x171444249558b8a 0x25662e2888692af 0x14224adc5c510fd 0x40c23f495d884a) (w 0x25860a5818092bf 0x159a467c535119d 0x1b241bd85090b46 0x622d1c65d0d32)) (q (w 0x63a4b1c1cf053e 0xbb416549658222 0x25a615f859e92cf 0x25ae1e783d708fd) (w 0x25b62b089190d59 0x60a4b7c9510301 0xad4150497181ca 0x93412885de92e7))) (q (q (w 0x69c0d4882292eb 0x17e4321826492ef 0x60c4bdc62112f3 0x25fe25585b692fb) (w 0x60a4c0c5890afd 0x7aa4c1c37911b2 0xd8c19e4985861e 0x20e43d18018930f)) (q (w 0x2626350869e9073 0x1b3c340498b8cca 0x1a0e3508682931b 0x17dc328498f8c8a) (w 0x264648785068bef 0x205a348c6ed0d21 0x624c9c8070b7a 0x54c3d3c83d0f4e)))) (q (q (q (w 0x624cac80702a2 0x624cbc7bd10ae 0x623ccc81b0f32 0x623d4c7a91082) (w 0xeaa3cac8010f2a 0x2612420c4eb09ce 0x127c4804985862a 0x24064c58378893f)) (q (w 0x198a321c5f90c85 0xdb42ef497992f2 0x79c0f485250a4e 0x266e17182ce9333) (w 0x56e0ae800f02b5 0x16a20aec6ed0c9d 0x23c41bc499d91f6 0x26860ae865c933f))) (q (q (w 0x17ec32a49a3859e 0x269e31182cf134b 0x26a629285270bb9 0x187c4d5c6e10d15) (w 0x1a224d7c46f135b 0x26ce36e89b18dda 0x159c30dc9190c35 0x26de2fb861e936b)) (q (w 0x26e62b385fd0da5 0x269416846678cce 0x1e4400c49a58c46 0x17f432347918fca) (w 0x1fa424587f88bfb 0x26c434c49bb8fda 0x26fe283846f137b 0x7aa311c5fb0c45)))))) (q (q (q (q (q (w 0xbb444b49c18436 0x141a4e1c7ed1046 0x26122fdc5fb0d3e 0xd5c1ad88ad0f7a) (w 0xa3c2f78648938b 0x1e8c0f545ef8c56 0x19ac1cb47a390e6 0x7340e7833a938f)) (q (w 0x149429385de9393 0x26164e489851397 0x1ef645687bd03d5 0x27261878315130a) (w 0x17d60eb85f50c5d 0xabe1cb82af1255 0x16d2317c67d081d 0x92c19d492b8b12))) (q (q (w 0x27024e6c3570706 0x16d42db85270b1a 0x149c2be49c18396 0x27461ad833c939f) (w 0x1a624e9c05f0685 0xb824eac2651206 0x1e9a4ebc1cb039e 0x12024ecc15702aa)) (q (w 0x18ba4edc38d0722 0x1c622ffc6990bfe 0x16242be462f8346 0x277e4bc837893bb) (w 0x1a644f0c6ed0cf9 0x1a4e375869293c7 0x16c20bdc9b702f5 0x263431049e58b12)))) (q (q (q (w 0x19424f4c40f13cf 0x27a40c1465191ba 0x60a46ec7690f92 0x1da43e589eb935e) (w 0x27be370867e93db 0x27c640783470eb5 0x60a4f9c5350a5d 0x1f1c00c49f591ee)) (q (w 0x275c00c49f78f1a 0x1e7c00c49d793b6 0x149c2bd479f906a 0x72c10149f98a42) (w 0x148c29385b293f7 0x3dc14c82dc93fb 0x28062fc86cc93ff 0x280e3e5848b0fb5))) (q (q (w 0x1d5c44c84db10fd 0xc8c0f0831e89b7 0x77c0f28320863f 0x2816138837a8647) (w 0x2212503c2170401 0x282e3f58a0983ea 0x2836115828b0675 0xcf2507c9070a15)) (q (w 0x99a508c2b5057a 0x1b942f346518ca2 0x75c00286271427 0x276404c8708942b) (w 0x286624c85a8942f 0xde250dc1890ef1 0x18fc1bc4a1d8cba 0x179c0024a1f84c6))))) (q (q (q (q (w 0x239c2d545e78bd2 0xd141bb45e9859e 0xbac176873c9443 0x8060e582009447) (w 0x28963df82ed0f85 0x2862513c2f10b51 0x12645078a1985e2 0x28a60fa8530941f)) (q (w 0x145e0e885210a2d 0x992515c5f90ca5 0x26844b34a2d928a 0xbb41bd4a2f86f6) (w 0x142c48385aa9463 0x109413a85668a17 0x28d629a85aa9467 0x198a48cc9190cf9))) (q (q (w 0x160c2ee45f98bf2 0x17e62fc86cc946f 0xd142f04a3986f6 0xbb43b74a3b8b06) (w 0x28fe22f859a947b 0xddc520c9a10599 0x3940bd82cc9487 0xaec2f0417b85e2)) (q (w 0x28de2aa8a36948b 0x177a358ca2b0d61 0x178a515c5550b06 0x7d41654a478aaa) (w 0x292e23185e29493 0x142e21285350a15 0x19da526c5330a55 0x3b439846778dca)))) (q (q (q (w 0x29461ad85e0949f 0xf561ea83d30451 0x294e3eb82710e1d 0x231c5294a5584e6) (w 0x295e4d886c894a7 0x1aba52cc2f1105d 0xe42404a5b8dc2 0x11741d54a5d806a)) (q (w 0x298622f83aa94bf 0x298e24d84a10755 0xc92532c4b30755 0x115c1d54a6783be) (w 0x29ae24785a894d3 0xa1e14481df050d 0x16da144c15d0d91 0x150a536c2e30a66))) (q (q (w 0x29be2d885b5044a 0x191a538c5830b4d 0x85c4fd46479372 0xb84539c2dd1373) (w 0x1ca438e801894eb 0x29de36585668e3b 0xe5c0028a130cd5 0x1764161859e9427)) (q (w 0xd6c1ac84fc94f3 0x7660ec801894f7 0xb8253ec5130af9 0xa6c1a14a7f8536) (w 0xbf410182da9503 0xd5c19f4a8383c2 0x2a1e22f85dc950b 0x2a263df82eb0e3d))))))) (q (q (q (q (q (q (w 0x2a2e2ec82c306dd 0x11e0f180470755 0x13ea480c9010a09 0x1b4227cc4f9074a) (w 0x85c0f544fb8d42 0xb7417082bd0462 0x2a3614d833d0686 0xeb43ed84a308fd)) (q (w 0x19f4366840f119e 0x197433186ed0d9e 0x1f5c529841d06f6 0x3b43e587c90faa) (w 0x2a3403c87bf1512 0x17043e087d9031e 0x1c7c3e187cd0b8a 0x6840ce81a30df2))) (q (q (w 0x2a3606e878d0fa6 0x24aa4afc49f12bd 0x2a2417687db096e 0x1efc3e18a4305c6) (w 0xa2c14d834506b6 0x1f641198343067e 0x2a342de87dd0b82 0x2a3e2468504951b)) (q (w 0x2a462a084a70b61 0x8962d882250b69 0x2a4e24083d108f5 0x2a563df80830df5) (w 0x75a54bc5e10fb9 0xaac2b685ef8bde 0xff420180ae9533 0x5fc4d6846c8807)))) (q (q (q (w 0x2a76124892c9537 0x243e0bf890f0a09 0xd0a54fc29b0b01 0xf9c50945518aa2) (w 0x26dc0c14aa187ca 0xd441bb4aa3859a 0xaec2bb859a954b 0x26764ce8376954f)) (q (w 0xe8428881ad0859 0x26f42844aa9874a 0x10d450949bd88de 0x12b45324aab887a) (w 0xaec161833a94cb 0x2abe48e8180955b 0x16aa558c13502fd 0x242629a84991212))) (q (q (w 0x15f227dc4fb0d3d 0x16f43e64ab38536 0x2ade2e287c0956b 0x163c55cc5bd0fb9) (w 0x14244f1840a9577 0x2afe4db82cc957b 0x24de29589370d59 0x241634589050a09)) (q (w 0x1a240bf84c708d9 0x1a6433486ed0c4a 0x26b40c146258d46 0x10642b049ad88da) (w 0x3cc4d7817e9583 0x2b0e1198a80935f 0x2ada562c4170a11 0x8544fd4ac78536))))) (q (q (q (q (w 0x1aa428a852a9593 0x2b3655a87dc9597 0x13543ee83630e89 0x134c54b8acf89a6) (w 0x7f418482de952f 0x2a5e2668a9695a3 0x2b4e28284fb0ac1 0x5fa338c671072d)) (q (w 0xbec3e14ad5825e 0x14ac48f85aa95af 0x2b663ea87d70a6a 0x1414327c91b0c9d) (w 0x246e3df8a25059a 0x60a4b6c96d0a55 0x10644b64adb81e6 0x8cc4b1496d8a6a))) (q (q (w 0x14440d0842c95bb 0x2aec2a2857a95bf 0x6cc2164ae18f9a 0x3cc46e4ae38a22) (w 0x104c37c8769010a 0x1f2428881b3033a 0x243447f856095cb 0x23fe3ea87d70a6a)) (q (w 0x2b9e35188f11549 0x1c7a32bc6690cad 0xdc23d4ae595ca 0x2b9c2824ae988ee) (w 0x1f5c20c88fe95cf 0x1b8430f817e91ff 0x123c572468b8d16 0xef423b4ae58906)))) (q (q (q (w 0x10642834aeb95d2 0x2bbe20c856495db 0xeac578c55d1571 0x2b863e987c715c2) (w 0x1442579c4a314dd 0xd44fd4af58946 0x2be616d82dd15ef 0xb6c16e81e115ed)) (q (w 0x2b8657087cc95ef 0x29ba57dc4250a0d 0xeac22a8afd88b2 0x2b843e387d315e2) (w 0x1b3c34e850695ff 0x11aa580c5610d9a 0x10641d9856114ae 0x1b3c34e850894af))) (q (q (w 0x1f22366c5610d9a 0x11043e58a0314ae 0x1f6c29a8af10756 0x1f1c3e987d715fe) (w 0x1f5457084330aaa 0x3cc0bf4af18f9e 0x2bc657887cc95ff 0x2c0e20083ff0a21)) (q (w 0x2bf2582c55d1599 0x2bc458283ab14ca 0x2bf63e987c715c2 0xe5c35286e50cd5) (w 0x4dc345846a8cd7 0x1d141d9848f01ce 0x2aa43e487690e3e 0x1f1c1d58adf15c6)))))) (q (q (q (q (q (w 0x115c3e687cb0fa6 0x2c141d5844108aa 0x2b8421987c70fa6 0x1f5457e87db15e2) (w 0x19bc34b86d68d17 0x14aa554c3970b0e 0x2b862898adf8a6a 0xe5a571c5891599)) (q (w 0x1a64282466d8cda 0x162455c4af18dda 0x2a241bb4afd8af6 0x1e34150835b0f86) (w 0x199456382b7068a 0x1334280869f0d42 0x16242ee857f0bbe 0x106434585bd0fba))) (q (q (w 0x12ac24187d70f92 0x1f02563c7c715d6 0x1da41a189330296 0x3740608109017e) (w 0x2b1c00483bd0902 0x1f2457584190906 0x1f1c57e87d70a9e 0x2bf62c485dc958f)) (q (w 0x2bca563cac70f99 0x1f4c56387cf15c6 0x2b8e2d682dc958f 0x1a2446484c508d5) (w 0x140434c86ed0cfa 0x1f3c3e483b30832 0x133427584830f9a 0x1f742c48afd14de)))) (q (q (q (w 0x1f4c3e383ab156a 0x1a2c3eb8ac70f96 0x1a5c5654ac78faa 0x1455585f10a6e) (w 0x11bc1f3843d0042 0x1a24464840f08d6 0x1a8437686b30cfa 0xecc280869f0d32)) (q (w 0x86c2a1443d8832 0x11bc073871e8a6f 0x120408284bc8cfb 0x19bc1cb468988ee) (w 0x160415d859e872f 0x1304464466f8af6 0x1b8434c867f0a02 0x106435686af0dda))) (q (q (w 0x1a861218a768d3f 0x1afc36f855b0dc2 0x160c37285a511fe 0x144c28a857b0d4a) (w 0x15a43e8878b0f8a 0x1f5c20c87d50a6a 0x1f5429a89368ab7 0x1402376c7d70832)) (q (w 0x1b7c56786e10d36 0x160c2ba85a50676 0xa2c1ad891a91ff 0x23fc2bf8a970bbe) (w 0x17143e082330aa6 0x40c07c801907d6 0xeb4240868901ba 0x120c25e855b0dda))))) (q (q (q (q (w 0x1f3c3e48aeb0832 0xeac1f7868b0f1a 0x1f6c29a87d30f8e 0x1f743ea87d7158e) (w 0xbec1bb48ff956a 0x17143e0835b0f86 0x1c7c36f86e10cc2 0x2bac24184a50b4a)) (q (w 0x17742f18583068a 0x1f1c34588ff1082 0x2b1c3ed85350fa6 0x2ad43ee87d50fae) (w 0xecc2ad86ec91ff 0xfbc3ea8a030f92 0xdda2adc7cb0fb6 0x1b8454f8661144a))) (q (q (w 0x169449086df0a26 0x1b7e3e183450a6a 0x231c46785f906f1 0x144420984271237) (w 0xd6c3e186df0906 0x160c1a285c50f82 0x1f242ee85e30766 0x1f2c2ad87cf1082)) (q (w 0x2ad43ee87cd11fe 0x1f1c1d587d50d16 0x1f5c56387db0fa6 0x1b7e121893c8ab7) (w 0x15842b384950922 0x1f443e286c9126a 0x128c57548ff8a6a 0x11ec07c871e9243)))) (q (q (q (w 0x141a49ac4830932 0x106c042840d13c6 0x29de260840c926f 0x18840c04a978a0e) (w 0x103c340c6810d9e 0x17fc2844aab810a 0x7ac1b08ab6958f 0x177c22e82b7044a)) (q (w 0x1e342de87dd15fa 0x162c2bf868b0fa6 0x3cc1664acb8ab6 0x2b2e56587cc960b) (w 0x2aee3e68abb0ab5 0x1a2c22e85dd1599 0x1bb2583cabb0ab6 0x177427387cf1406))) (q (q (w 0x144c3ed85bd0fba 0x1f243e583b30af6 0x1f1c57587cd0faa 0x2aec565855b0d16) (w 0x126c575455b960e 0x1ab657886ac8ddb 0x1f5a55dc2fb1211 0x1aba565c7d515be)) (q (w 0x13ac55c46af93de 0x2bc642085dc93df 0x2b32583c3b31191 0x1a2c2ad857315e2) (w 0x233a584c7d30f8e 0x154455b4b0b836a 0x11642bb8445018e 0x154c55a87dd15e2)))))))) (q (q (q (q (q (q (q (w 0x156c34587c70fa6 0x80a2a8c7cd1612 0x80e16e82e1042e 0x16ac4d9c9b308d5) (w 0xd6c3df8a2515ca 0x3c06182350406 0x1f6c22285350012 0x2bf422c8577049a)) (q (w 0x1f744208af10bc6 0x1f2c1d98551156a 0x1a2c3e387d30f1a 0x1f5c3ea855b0866) (w 0xbec4ce42038f92 0x27bc1d542358f86 0x80c3e987c70882 0x6022a8c55b0f9a))) (q (q (w 0x2bc455c478d810a 0x1f4c3e387cd0aee 0x2ad61d6840e93df 0x1f0a55bc2eb06f5) (w 0xd6c1a287db1236 0x1f743e085e315fa 0x104c21385bd0b8a 0x1f343eb87d50a22)) (q (w 0xd6c1a282349237 0x17143ee87c10bc6 0x12943ed871f0b7a 0x160c48d84830946) (w 0xeac2a889ef0afa 0x1f4c3e682030882 0x2c242ad868b0f8e 0xb7401a82da8407)))) (q (q (q (w 0x154618385b4846b 0xa9228bc3930a2d 0x72c0ff42a5839e 0x8160e5820483ff) (w 0x166a222c3910889 0x149c2ce459b8a4e 0xa8e0e782a28b3b 0xfb2223c391088d)) (q (w 0xe341de43ed871e 0x16662938598877b 0x25a2150c1cf0541 0x149c2cf491b8a4e) (w 0x150e29185428b3f 0x294a4b4c1cf12e5 0x72c503497386e2 0x281e2938a3e93df))) (q (q (w 0x29e251fc527154d 0x147c2c34a5388c6 0xee61c283b88b0f 0x8b21f4c38707d1) (w 0x146c29e422d838a 0x14fe28d853e8a7b 0x7e2147c1c7051d 0xe2421f41f98386)) (q (w 0x7ee0e181fa887f 0x2b4228ac1c90a29 0x27144e44a798202 0x27260ee8a82938b) (w 0x2a62541c1571519 0xe1c5504a8d8a3e 0x17c62f880049533 0x122f9c5f30009))))) (q (q (q (q (w 0x17b400245eb8bd6 0x17b631381d6800b 0x75a313c62903ad 0x18b40eb46298c56) (w 0x171e37485c683af 0x184230bc6eb0c2d 0x1b3c30446118dc2 0x1836334860c8c13)) (q (w 0x1862309c6690c25 0x1b9435246198cd2 0x18b637286728c57 0x18da31ac6e50c69) (w 0x1b6c35346378dce 0x19ce36d86b88cd3 0x189a2f5c6db0bd5 0x1b6c33646278db6))) (q (q (w 0x1636380048cdb 0x1812314c6c70c51 0x1a5c30746058d2e 0x17c634b85f08c1f) (w 0x180a1cbc697072d 0x196c31946038cb6 0x18f632d863c8c67 0x17ca326c65b0c99)) (q (w 0x72c00c45f38cb6 0x7760ee80188397 0x620e8c1d10031 0x73c00c41cd839a) (w 0x76e0ed8018839f 0x6232dc7670031 0x1ed400c46978f5a 0x1a9e3d880188d4b)))) (q (q (q (w 0x6235cc7430031 0x1bdc00c46c78f72 0x2e00581ea8033 0x7aa008c01103d5) (w 0x1e6c0f54015802a 0x14641c5851483d7 0x1b3e22c8a3e8a2b 0x74236dc52714a5)) (q (w 0x210c0f541d18726 0x196e3b9865a83d7 0x1a9234bc8470d2d 0x212c35346a5909e) (w 0x1ae63a786b88d4f 0x62363c8530d8d 0xd6c4c240198e06 0x1b960e38a8c8dc3))) (q (q (w 0x169a373c9b31219 0xac4fd46e986e6 0x4400581ce8057 0x1114064857c8dd7) (w 0x240618a748def 0xcf403181588e07 0x1d3e2f8864a8e87 0x1d9e2be84590b01)) (q (w 0xcf23cdc6810821 0xd3c2fa47ad829e 0x43408381d0869f 0x1ed650085648f63) (w 0x30c22247b9883a 0xdec47d85aa9087 0x5400589f691f7 0x1a0420649858022)))))) (q (q (q (q (q (w 0x26ce042841d0d03 0xb7251fc28b14f9 0x178a529c29d020e 0x85416d4a7d86b6) (w 0x2a860738a9a951b 0x20604083b7081d 0x1f32553c8f106ed 0x80c55cc7d90b82)) (q (w 0x2b9646c837695a3 0x2c262b089190815 0x1782586c17f0ed1 0x37423f4b0f86c6) (w 0x2c4e2aa85609623 0x2c561da83af1531 0x26b235dc3970d75 0x16a24d6c48f01ce))) (q (q (w 0x28ee36e83771476 0x1c0a333c66706f5 0xb0c2cd47038192 0x2c660198480962f) (w 0x2c5e2ee8b170bc5 0x199458dc9890a11 0x26163e98984963b 0xeaa011c0230771)) (q (w 0x24fa58fc4f109e6 0x159c12182b1041a 0x243429a8ad30b56 0x2a1e22e8a869643) (w 0x3fc23f4b23962e 0x1034011840a964b 0x2c9e134837a8047 0x2ca62d582b10b0d)))) (q (q (q (w 0x2cae2c784410af5 0x11fa594cb290b49 0x16442be4b2d820a 0x14c01085f2965f) (w 0x1a1c598c40f0816 0x11ac23780b7087e 0x102c02983e8816f 0x1064284443f881e)) (q (w 0x37407f8b0c8d0f 0x159c1fb86de961b 0x11fa36fc5350ac2 0x17d435e4b33875a) (w 0x2cd64c585048d7b 0x2a9c3514b3786ee 0x2cee2b5890c9673 0x2cc621f8b310cf5))) (q (q (w 0xdda59ec3e30819 0xd6c19f4b3f8b9e 0x167c48d8af69683 0x2d0e1a3890095ef) (w 0x10d428089071651 0x10d62de85c1097e 0x1a6c2f28acf0a01 0x295c4d585830aaa)) (q (w 0x1b5421a846b0dce 0x1a7c29585150c56 0x10643ea83b30a6a 0x17042e287c10fae) (w 0x10d63e685bd0fba 0x1a6c20584c10a01 0x11ac34689ab131a 0x1f2c21a87da8d3f))))) (q (q (q (q (w 0xf9458344359406 0x1a644f087d5087a 0x1f443eb84190a02 0x280c3e5878b0f8a) (w 0x10d426687cd0b82 0x10f615b82a2886b 0xeec23f46d5867e 0x23141ca8b288dcf)) (q (w 0xac42fa86c50db2 0x24342d58243041a 0x1a6c50088f90ace 0x14d42808ad30d3a) (w 0x1b164c8817e8563 0x10643c587d10561 0x2ca2501c7d70faa 0xe5c36586d711f2))) (q (q (w 0xac426884cf0dbe 0xf9433546d78a6a 0x14d44b68b090a2a 0x23f41bb466b8832) (w 0xd6c3e18a2512db 0x17742f18583068a 0x4143358555144b 0x11dc23d871f075a)) (q (w 0x1b5c24184910932 0x1f543eb85350832 0x1f143e8855b077e 0x1f643ee87cd0f16) (w 0x13041d88abc94af 0x1f143e882b10dae 0x10642de85c10f16 0x2b3e0828a24957b)))) (q (q (q (w 0x2b2c4628a5b0d41 0x11fc1d6866b0d43 0x1aa43618515159e 0x124424c83970e3e) (w 0x14d455e8483092a 0x1a2c1d587d507de 0x1f143e887d30f8e 0x295c3eb84190882)) (q (w 0x16f43ee87db086a 0x17143e085c10fb2 0xa5c2be468b8f9a 0x130c5864abd8b22) (w 0x1b4449c89890a0e 0x28942aa85610da6 0x17143e0847f020a 0x120c3e685bd0fba))) (q (q (w 0xd0a512c4990e3e 0x15cc2bb855300ca 0x27dc2aa85dd0466 0x28941d683bb0cd6) (w 0x1f5429a86d70922 0x1f5c20c868b077e 0x1f143e88a570886 0x1f0421a87db0f16)) (q (w 0x1f742e087d90b8a 0x2c32345c7cd0b7a 0x1da447f813711ae 0x1d1423f871f01fe) (w 0xfbc27984830932 0x11043ea83ab0562 0x1f443e987c70ab6 0x1f643ee87db0f16))))))) (q (q (q (q (q (q (w 0xcfa36bc7d7099a 0x27dc47fc23302a6 0x11dc38f844312be 0xd8c15884830932) (w 0xe7c1d084f70faa 0x1f443e987c70dae 0x13343e687db0f16 0x13fc3ec87dd0fae)) (q (w 0x1b0c28a86a08563 0xfbc33583970d52 0xeac29a84950922 0x156c22087d51406) (w 0x1f143e887d30f8e 0x17043ec85bd0fb6 0x23fa335c7d70832 0x110c49a46a186c6))) (q (q (w 0x13dc50186a113ee 0x19ac1cf83a10776 0x1f5c20c82b1075a 0x17143e084ff0fb6) (w 0x17043ec85bd0fba 0x1a2c26684350f9a 0x10d632e837a8563 0x19ae24184b50cf9)) (q (w 0x19f61ab8231067d 0x7e2345c29b05b5 0x18cc13d80ed01d6 0x1aac1bd846f0a5e) (w 0x145447889b111a6 0x16ac56c86e30dba 0x1f5c3ea853505f6 0xd844c240eb891e)))) (q (q (q (w 0x1c7c07587c283f3 0x2c2a075c19d0346 0x39c4f0871f0d92 0x1da404288dd081e) (w 0x1f6c3ea83b301d6 0x1be420987d70ad2 0x1f3c55c82030852 0xac43e785110562)) (q (w 0x2a0c08789f681d7 0x291a350c5c50f82 0x2804467856106b6 0x1da404281830c42) (w 0x110c3ea85350d42 0x1be423b80dd0f82 0x10a41e7896b0b8a 0x1f2c28887cd0826))) (q (q (w 0x1f3c10187db01d6 0x1f5c5668ab90562 0x16a451b856481d7 0x198433188f91402) (w 0x231c20e82fb06f6 0x6840d186f90f86 0x16ac0db8ad68d43 0x26c404286dd0df2)) (q (w 0x14d41d9866b13da 0x120c350876901ce 0x1f2c3ed8acd0fae 0x3ac25a871f0942) (w 0xac43e78ab90406 0x233c3ea40eb8faa 0x10741bd86631402 0x68437c87d712e6))))) (q (q (q (q (w 0x1f6c0d187c305f6 0xac43e7819d0e3e 0x1f5c20e88ce8cd7 0x1be43c686211402) (w 0x1a863ea81b50366 0x161c11f85f50db1 0xdec0f882a9089e 0xb342d385ab06ee)) (q (w 0x17dc47c865d059e 0x3940bf861f11ae 0x22c50a41f185f6 0xd2413d80df01c6) (w 0xdec0bf8181047e 0x22e478893906ee 0x158436182431189 0xf9420383970ace))) (q (q (w 0x10cc28984cb1596 0x160c227857f0afa 0x1b4c37185a70b56 0xa6c04586950d6a) (w 0x1f4417d81f10f7e 0x15a42e4878b0f8a 0x1a8438f84cd077e 0x1da42778745026e)) (q (w 0x1f543eb85350cd6 0x1f342e287c10406 0x2ae415887cf01d6 0x29c2045c7db159a) (w 0x15541c185df05c6 0x28042b3856104d2 0x107430f862111f2 0x6dc53d86f90f1a)))) (q (q (q (w 0x1f5c29a808b0f86 0x19ac3b481370faa 0x1d143e685c50f82 0xe7c1d080eb09de) (w 0x1f3c5668ab90406 0x271a045c7db0562 0x14f2075c43f0cee 0xc1c1c141f18d76)) (q (w 0xb7c15a82a4847f 0x1e455a42a985c2 0xeaa158c18f08fe 0x140224ec4a7093a) (w 0xeaa2b0c4dd090a 0x2332335c4b90962 0x2612350c45d07fa 0x47c0c146bb857a))) (q (q (w 0xc042d946c38152 0xd842f146d78b2a 0xd742f047dd8abe 0x31415148cd8b2a) (w 0x175c467c33b067e 0x17cc33d45d78a92 0x24d614c82e091bb 0x16d24f6c5330a5d)) (q (w 0xc2c2db49f78602 0x289607687be9407 0x157c56885411309 0x295e20c87d6930b) (w 0x27da53dcae30af9 0x8c419d49f78b1a 0x5fa565c29b1507 0xa6c19e4acf81ca)))))) (q (q (q (q (q (w 0x163414b857e95a3 0xb8c4a18a8895af 0x1f041ad87c306ee 0x141435188f10b8a) (w 0x1f3423a84cd068a 0x15742ad8afd0bbe 0x1f1c24e84a70956 0x162424187cf0fa6)) (q (w 0x1f0e55c8acd0116 0x12e438f829b1449 0x26fc219855b0afe 0x171434f87c1097e) (w 0x295c3ea83b30906 0x2b3404585890f9e 0x1f343e187cb1572 0x10e446e83e88973))) (q (q (w 0x11ac0298021072a 0x26c4464840f016e 0x14044df869913c2 0xd8c27b40538832) (w 0x156e2c48afd0bbe 0xe842ad85551601 0x17143e08a6f073e 0x14cc3e787d30f9a)) (q (w 0x1f3c20c85890b62 0x22c5668ab90972 0x7e615e81f88d3f 0x1aea34fc69f0fad) (w 0x133457e85e104b2 0x162411285b50d3e 0x22c55c84b9159a 0x1a7e37b857a8973)))) (q (q (q (w 0x14ae1d9852b0a26 0x2be235dc3570705 0x18ac2f646f78536 0xad42a2857c8c57) (w 0x1f040fc85df130a 0x1f3411285b50b8a 0x80c25985890b62 0x2b3425c808b1572)) (q (w 0x7e611085428117 0x12e61d0859314dd 0x266a3e0c55f0bbd 0xf642d847c381e6) (w 0x237627d85648fa7 0x26161d5855d162d 0x13da483c9070a09 0x9ec2fa499b8742))) (q (q (w 0x42c23d49bf84ee 0x110c23d4a258886 0x2a2614f834294af 0x16aa534c3fb14d1) (w 0x122c2844ab9920e 0x2b8e22a844695b3 0x2574580c4fb0acd 0x10ec2364b07884a)) (q (w 0x2c2624f8b248877 0x2612585c5350acd 0x22c3e449859082 0x2c362ca85b48117) (w 0x178258bc0e51545 0x117c2ce4b258b22 0x25725a2c5b31653 0x142246ec42511ba))))) (q (q (q (q (w 0x15d42a94b479602 0x2d2e4e185a69693 0x2d3601a80c30395 0x1faa5a7c10f031d) (w 0x18d41164b518b7a 0x17143f54b538bda 0x8cc19f4b558fbe 0xfd422882ae96af)) (q (w 0x59c0b2820d0482 0xabe252847e8483 0x1fea1facb510ff5 0x139457344518b7a) (w 0x2d4617d87f895cf 0x2ad64f08ab508fd 0x1f7a5acc0630399 0x8cc1a14b5b8b7e))) (q (q (w 0x126417d8b3696bb 0x2d7e31f8262966f 0x5160a281490be1 0x52627684e90755) (w 0x1fc400a80110f21 0x11542bd4b618016 0x11542224b6388be 0x27ae07389ea96cb)) (q (w 0xcea421c4551085 0x278c2064b67852e 0x2d863f88b6096d3 0x23ea5b5c29f0679) (w 0x14ba47dc2730a6a 0x15f248fc5ab123e 0xcea5b6c2970b1a 0x6025b7c33f018a)))) (q (q (q (w 0xa6c44a4b71826e 0x2dce2df85bb1012 0xbac4e184ab0e61 0x2dde0f6826496eb) (w 0x11fa5bcc2bb0545 0x14c25a6c477169a 0x17f413146b18d62 0x191e323826496f7)) (q (w 0xdea5bec2eb1485 0x2b8c23f49a39346 0x2dfe06081ce95c7 0x11ec5c0c3d10779) (w 0x8e450a4b838902 0x2e1e09584bc970b 0x268a285c4990a15 0x14d444549a385d6))) (q (q (w 0x2dd65ba87ec9713 0x1c725c5c8e11125 0x16ca5c6c72d0212 0xa9416e4b8f8a86) (w 0xaa44fd81e1042e 0x177c20084f69723 0x9d437e4b938bc2 0x2e5e4fe88a8972b)) (q (w 0x17b2285c2f10a15 0x9cc55b4b998c6a 0x2e6e31f8260956f 0x2e761ed83d308fd) (w 0x2e7e32e815d0595 0xc725d0c08704c9 0x16d411282bd06fa 0x11ec0198b809747))))))))) (q (q (q (q (q (q (q (q (w 0x120c5994b818902 0x152436785de9667 0x287a5d2c33f067a 0x41c41c4ba7868a) (w 0x2eae0c78ba9821a 0xb7c16d810d16fd 0x2ebe0fa8890975b 0x1e9a5d8c1ed04c1)) (q (w 0x285207dc0f501f6 0x592034c06900d6 0x2aca035c13b019e 0x127434f413b8b12) (w 0x154c19982a0942b 0x17742ef83fb056e 0xe4450a4bb38aba 0x15f42bd80c91766))) (q (q (w 0xc7250acb630b12 0xd6c34f855b094a 0x14945cb82a10bbe 0x2d8c50a81e903c6) (w 0x15ec0648bb30b42 0x177a50ac5890afa 0x148c375855f06c2 0x8942d88969056a)) (q (w 0xe440648a150b6a 0x28562c4857d0af6 0x1bca5d9c41d1555 0x1c125dac0870126) (w 0x2ede5da87750106 0x1a7c25184ab0379 0x2edc5b180af00e6 0x16f4418407380f2)))) (q (q (q (w 0x16f443f4bb99042 0x10645dec8991777 0x98c48186c90ace 0x216a5dfcbb904e6) (w 0x2efc5e0c86b0b7a 0x103a5e1c4a3177f 0x2f0c34f4bc58766 0x89c11080730a66)) (q (w 0x2d8c1ed83ab0a86 0x1ce291857b0722 0x159c21284190e09 0x2f1e20e85669787) (w 0x221a039c0730115 0x1cc5e4c8bb0b7a 0x2f2e087884280e7 0x1fb44118ab70e61))) (q (q (w 0x2f0c34f84a30956 0x98c481865d0d92 0x1e42998bc9118e 0x2d8c5e5818f0132) (w 0xe0c039808b0af6 0x8ac19c8add0666 0x8841c885af142a 0xf6c2a181e10542)) (q (w 0x1ce2be857b0192 0x2ef42d7c4190d99 0x1b362aa8bc11792 0x1fb25e5c5bd1041) (w 0x2da42844baf975e 0x2f245de8b698832 0xec03c84831782 0x154c1f183eb039e))))) (q (q (q (q (w 0x128c23a84730d9a 0x14cc2418a150d3e 0x3242a182270a6e 0x2d8c1ed83ab0afa) (w 0xfae291857b0722 0x1b36072827313e9 0x11b25e6c3b313d5 0x1cc1f54bcf81e6)) (q (w 0xfae524808a80e7 0x2ef45e086871791 0x120c1f586551312 0x19f418b86ea87d7) (w 0x16f445a4687856a 0xfd41f58a49910a 0x16cc171869f0946 0x15f41458a1500e6))) (q (q (w 0x4d43a8407396c6 0x1d725e8c8030eea 0x2f4e4088783026a 0x22bc3c086cd0e6d) (w 0xfac41480790132 0x27bc1fa86870076 0x128c255828b05c6 0x20ac17583ea8d0f)) (q (w 0x2efc3fa88af0e72 0x88401d838300f2 0x1a1c2d985330a6e 0xce411886eb0082) (w 0x28545b68add0666 0x15f406483910516 0x15ec23984750956 0x154c11583a70862)))) (q (q (q (w 0x128c21583ff07f2 0x1cc1eb8b630d3e 0x25a40f08b8e8083 0x10404543eb8542) (w 0x32403983d707d6 0x2a8a020c57d0af6 0x231c5e1407381e6 0x27d21f5c82b1046)) (q (w 0x188450083eb12e6 0x16f43bc43eb8306 0x2edc1f583ff8f12 0x1a1e03283ec8857) (w 0xc640578bb707d5 0xb8c0ed811500ba 0x1fb20edc08b01ba 0x2a8c3f387f51582))) (q (q (w 0x2edc0c086211402 0x22c0ed802f015e 0xffc09780dd05c6 0x14440b584fc83b7) (w 0x76e14581da87d7 0x76c0ab810f039d 0x155412c833f07d6 0x10ac04541db92d2)) (q (w 0xc740578af501fe 0xd7c1ab806109fa 0x76c2a9825d07da 0xe7c29982e3142a) (w 0x3741ec83df0742 0x25a41188a6f173a 0x8942da82b50dd6 0x15f42bd83910192)))))) (q (q (q (q (q (w 0x76e02085b10a46 0x94c2a98687067d 0xfb21f5c23104aa 0x76c12d855300b6) (w 0x8c4537839f07d6 0x16d415a86eb12d2 0x15ec1c880c9044a 0x1042d885230afa)) (q (w 0xfae20c840c83b7 0x29bc1d081db0d3d 0x10602085b10a46 0x76e40e80930edd) (w 0x2294008800b0d49 0x15542668a7c8857 0x4400587948d0f 0x2ad434c46cd901a))) (q (q (w 0x1b3600a86cc92d3 0x111a55ac157067d 0x4432d4b6d88ae 0x1dfc00a877f0016) (w 0x177c231859a971f 0x246a5e1c5e3177f 0x63a48dc57d0ece 0x16a207ac0f502aa)) (q (w 0x55c3cc4907920e 0xecc40f4bd582aa 0xaf419d4bd79052 0x157c5df87dc97b3) (w 0x278c2844bbf86c2 0x2f6e1b088ce93c7 0x166a5eec4570889 0xad45ec459b9496)))) (q (q (q (w 0x16662cd85989497 0x166e20d842510c9 0x2f6626984d50ec5 0x2f7e44584990e5d) (w 0x1d225f0c4251211 0x2e0a5f1c80909aa 0x67c37e4be58886 0x297401c8ae297cf)) (q (w 0xc4418b800a94bb 0x2fa60c4833e95c7 0x2fae5bf809d031d 0x2f643aa84e51119) (w 0x2fb62c485de97b3 0x1bea482c9050875 0xd7419d4bef810e 0xe7c1d084fc97e3))) (q (q (w 0x136e5ec84da97e7 0x2fd65b580c70afd 0x4525fbc49911b9 0xeaa574c47b15d2) (w 0x13da213c4270852 0x118c58f83fd1082 0x16fc118876c87fb 0x16d41ed853697f3)) (q (w 0x14dc2db4bfb8b66 0x2fec2ce845f0742 0xf2c00f803e97fb 0x10bc1cf8430803f) (w 0x1dcc42083fe8797 0x14d42b1442f8efe 0xe0a3bfc2730863 0x17043bc4bff86b6))))) (q (q (q (q (w 0xff42f14c018f0a 0x170c3c243fd8bbe 0x16541ae85de9807 0x301e18b8bfe980b) (w 0x992604c49d16c9 0x13342f14c0b931e 0x122c2db8786981b 0xc1c35d4c0f8906)) (q (w 0x205424787229823 0x1fe424787209827 0x305e18385b6982b 0x3066245848f0e61) (w 0x306439e848d112d 0x21bc24c872c9833 0x307624c87189837 0xaec2bb80c90549))) (q (q (w 0x30865008bc6983f 0x306660c8c1b10f5 0x306e395848d10b1 0x2baa611c9d71071) (w 0x14b2612c47707a6 0x3041524c279262 0x1442614c2df05b6 0x5546114c2b8826)) (q (w 0x30b6088896502ae 0x30be23b83d30b6d 0x1592618c9390305 0x1a6436485010ba2) (w 0x17442804c3393c2 0x8b431e867a8ba3 0x16fc02b8c3587d2 0x1a8c2fe82630b7a)))) (q (q (q (w 0x15942ab85590ba2 0x18f40ea822c8ab3 0xfa433c867b0cda 0x1584280805709c2) (w 0x262413185bd0b7e 0x156436986d10bfa 0x10342078387075e 0x7c20eac4191866)) (q (w 0x7c628d8385075e 0x13342acca470ac9 0x17462ae85e28ac3 0x18f63fa84190fcd) (w 0x19ee13f828116c1 0x12ea523c0930fcd 0x210a619c39f074a 0x31c5b6484388ea))) (q (q (w 0x14de291853696db 0x7a5d4c1111751 0xe44534401f8416 0x1bae00a86ea8417) (w 0x2eaa534c37116e9 0xe446044b7592ca 0x2efe0f28bbe9757 0x257a604c4a7185d)) (q (w 0x27e4337495f801a 0x12e61d484b88cdf 0x7c25fdc9fd17f5 0x1c05041f18766) (w 0x7ac375409f813e 0x1bae14f8bf48143 0xecc20d8087081d 0x1b3640686cc97eb))))))) (q (q (q (q (q (q (w 0x167e3b3859f0af9 0xe0a58cc02f1631 0xbf41c143238646 0x30de5328550985f) (w 0xfb261cc3b30a5d 0x244fd43f987f2 0xecc45a4c3b854a 0xef423f4c3d90d6)) (q (w 0x310601782de987f 0x310e00881eb0395 0x31161d98419081d 0x311e3bd81b70de5) (w 0x2302624c419083a 0x14f2625c8b50a6a 0x67c14246bd8d7a 0xb0e16185b2989b))) (q (q (w 0x313e385841d10b9 0x314645885351179 0x2c00880150d8d 0x2ea44ed4c539152) (w 0x4525d4c00d1072 0x101403a4c55817e 0x2fc4fd82d8880b 0x41416e4c578012)) (q (w 0x246e14d891a98b3 0x2f1a276c4ed14c5 0x8543454c5b8a6a 0x540e84c5d8dee) (w 0x317e290800b0022 0x72a630c2910141 0x10744334c63802a 0x18a432c4c658e22)))) (q (q (q (w 0xcfc03281588c53 0x30543f4465996de 0x31a629a85a698cf 0x59406780d100d1) (w 0x145c2a9416782ce 0x3182635c3e30a2f 0xb72636c27f0502 0x31be14d868b006a)) (q (w 0xd40fe8c6105b9 0x31c615f857c806b 0x12044ed83d114bd 0x25245df4a5f88f6) (w 0x16d2639c3570462 0x310263ac59308ba 0x12dc08b4c418062 0xa442ce4c778946))) (q (q (w 0xa6419d459d8536 0x31ee13a86f298f3 0xffa63ec10b05b9 0x16ec3c24c7f86b6) (w 0x320e29a852c9903 0x1dd25a2cb45182d 0xecc05b4c858766 0x16cc59485b6816f)) (q (w 0x123c07685e89653 0xc2c62f45e985e2 0xd7419e4c878602 0x322e0d086ee9913) (w 0x2e36234810f1719 0x1cd400880150e39 0x732646c7350016 0x167a647c0150016))))) (q (q (q (q (w 0x3246183830318be 0x54008800b0f3d 0x7d43f3486190c2 0x237c1324c9390c6) (w 0x325e09a8754992b 0x1b3264cc18112c2 0x16242d94c9b8b86 0x325e0a58c96993b)) (q (w 0x177a64fc35b0675 0x21c4334ca186b6 0x3cc072872c9947 0x1ea426a87a6994b) (w 0x2c3d44ca78d72 0x1d02654c011002a 0x20120a0c1410296 0x1d06391876d01ce))) (q (q (w 0x329439080e70fd1 0x7d407287369957 0x32a64478ca8995b 0x25f2215c0150855) (w 0x263c2064caf83ea 0x25ec5b8498f84c6 0x1fe40fa88b292f7 0x2bb404989109963)) (q (w 0x104604984109223 0x1dfa659c0f3059d 0x28fa65ac2731472 0x169c4b3852d0b06) (w 0x28fe47c85f714b6 0x1c2c51cca39178d 0xbec47d4cb790ba 0x32ee3988c191973)))) (q (q (q (w 0x32f644a85c110fd 0x268a65fc27306f1 0x269c5674cc181da 0xdda661c0e505e2) (w 0xc1c16d4cc585d6 0x3e408181cc998f 0xc4c180811481f3 0x2172081c00f000e)) (q (w 0x24c4be4cc98126 0x333604981829997 0x2252667c5c31129 0x27d2668c8990b76) (w 0x1b62669c2710106 0x148c2d8464d8c9a 0x231c41545238a4e 0x87414148c794aa))) (q (q (w 0xe441ce866e94ab 0xa6c2bf466f8726 0xbac5208ab699ab 0x335e060847a9483) (w 0x21b2533c1e514cd 0x20c0c04cd98b8a 0x3376041877699b7 0x337e43e85bd10d9)) (q (w 0xd3a670c65712cd 0x1704436434b8696 0x67c383434f90f2 0x1cb2672c27519c7) (w 0x26fc36c4ce78366 0x26fe028822c8db3 0x137627084dd0ce1 0x26fe13089bf04c9)))))) (q (q (q (q (q (w 0x2012562c4951589 0xfdc49e4cd999b2 0x33a62e18878927b 0x1d4a675c1ab0ea5) (w 0x6a44374ced832a 0x33c625b85b499df 0x2f1a679c1350ea5 0x1d9c2224cf584fa)) (q (w 0x6d44374cf78b02 0x163418885b499f3 0x33f607885e699f7 0x159428385551819) (w 0x198c3328a011312 0x235c32e8cc499ff 0x33a44024cc5959e 0x340615b8a4499d3))) (q (q (w 0x1782681c4250ac9 0x10644844d058b12 0x17742098b129a0f 0x2c4e24185830a22) (w 0x14b429883c30a7d 0x20c0db87068a7f 0x33f60778cfc9a13 0x2e82685c4950a01)) (q (w 0xa244b34ba183ea 0x992144c1f50efe 0x2242f84d0d84d2 0x32ac3bb4d0f811e) (w 0x68c68487769a23 0x344e4a882629a13 0x3744818b7705bd 0x2dde1bc89830cba)))) (q (q (q (w 0x345615f82bd0bbd 0x33fa68bc4d510d9 0x3dc41c4d19884a 0x32741ed81f89a37) (w 0xf6c58f41f99256 0x34764958c9d1a0a 0x16542a183db0b69 0xa4c59746d78dae)) (q (w 0x16ac2278586965f 0xb8c59c444f8b4e 0x347e04989609673 0x1ba629a86e90861) (w 0x3486138808704c5 0x222a691c2ed06ed 0x2222692c8c10b7a 0x22fa693c5bd0b76))) (q (q (w 0x22fe693888d0b82 0x222a3a7c74f051d 0x2672694c8c109a6 0x9c451845cd8b9a) (w 0x267e1a2899e9463 0x34ae284833f0d46 0x1c22696c5bd0f4d 0x16ec3884d2f8b7a)) (q (w 0x34be69787149a63 0xb824dbc9b71965 0x5400580110396 0x34d66308d3383d6) (w 0xcf41a1824d06dd 0x17ac30a814c9a6f 0x18564a88266829b 0x34ee1158d398306))))) (q (q (q (q (w 0x22f269ec43319a9 0x20c4be4d3f8b76 0x2ae01f80aa9a83 0x11c26a1c8d90301) (w 0x1d3a1c4c3850712 0xdea05cc1c70172 0x2bfa13cc2e904f2 0x24023a7c0f3157e)) (q (w 0x18a41a94abf8906 0x18a625f8a9a86a7 0x28a26a2c3510ea1 0x1140964d478766) (w 0x15dc2bc80409a93 0x122420b89bc8083 0x122c3894579875e 0x1c1420c870e9a97))) (q (q (w 0x92c542459b8b36 0x4dc4874d4d8d76 0x51604781449a9f 0xcf26a8c48b1115) (w 0x1e226a9c17302d6 0x23026aac7850b76 0x3b45214d3f9a7e 0xf6c25d4a4385d6)) (q (w 0x355e2da85b308ba 0x1c82523ca470ed5 0x1c925a8ca2316a2 0x1c62511ca2314b2) (w 0x29662348cab01da 0x356639785bd0e7d 0x33326adc5bb0e75 0x356c39f4d5d81ce)))) (q (q (q (w 0x7ac0088c8e9abf 0x165418985b4991f 0x358e2e0882c9ac3 0x359600a801102b1) (w 0x1a926b3c2731201 0x1a926b4c5c111fe 0x16f443e46a58b82 0x22467e89c69ad7)) (q (w 0x35be2fc85629adb 0x353a6b1cd631041 0x22942154d4f89aa 0x22dc2e088868857) (w 0x216c2e088669ae3 0x35d62e088209ae7 0x287a6bbc4d51201 0x1c426bcc271010e))) (q (q (w 0xbb437d4d7b8b82 0xde41bb82710e26 0x106467f894a9afb 0x9cc5774d7f84e6) (w 0x36060e582da95df 0x14225bbc27316ed 0x13ec5764d838d46 0x2b026c3caef1b0b)) (q (w 0x36227dcaed09f6 0x2bb205dc0bb08ce 0x9cc233c4191602 0x5d626681749b13) (w 0x362e3ae83511175 0x221a6c6c05d02b1 0x252a6c7c75d026e 0x3646576898b9316)))))))) (q (q (q (q (q (q (q (w 0x29da23ec3bd08f9 0x8241a94a778d0a 0x19c26c9c2ad0472 0x17d226fc4e309be) (w 0x36561bb86710692 0x141a6bdcd7b0e11 0x36663518d9794ee 0x21fa6cdc3611595)) (q (w 0x16fc446495592aa 0x367e4c98d9d8b8a 0x1c226d0c5bf1011 0x302c5e24da38b8a) (w 0x17144104c0b83ea 0x146c2d24da58ffa 0xb8c16f451f8a3e 0x9941bd81ed1b4f))) (q (q (w 0x21b407987ea9b53 0x179c10785ec9b57 0x26864d08cb2841f 0xdea314c4c30c51) (w 0x17542e64dad9342 0x189431485048b9b 0x18a60e88cf68c4b 0x5626d7cc6115f1)) (q (w 0x362a6d8c0070012 0x1e9a6c5c3771296 0x31846444db38d4a 0x7d44574db58022) (w 0x34c669887149b6f 0x36026dcc34504b9 0x237c1334d81839e 0x157c1b58bec91bf)))) (q (q (q (w 0xbfc1498c589b77 0x2c9e32e8b269b7b 0x260a328c65105a1 0x16742da4dbf81ba) (w 0x37065fa88b28b3b 0x16d2685c4171a15 0x2da6e1c3130b1a 0x30e205bc9e11362)) (q (w 0x5c34b4c3983ea 0x29342db4dc58026 0x371e176888a949b 0x37263f382ed10d1) (w 0x2d865b082ed18a5 0x4400580150d4d 0x227c424892c9b97 0x1124235492d8f5e))) (q (q (w 0x159c36489b1016e 0x122c20c853500a6 0x86401540538766 0xcec14582d08057) (w 0x112626a874a8433 0x323a6e6c4f70bc5 0x2f143c04dcf8496 0x24c5b84dd18eea)) (q (w 0x26ce09b89b29ba7 0x216c3bc80931931 0x31a440a4dd5900e 0x317a6ebc80f1022) (w 0x2dc26ecc36706ca 0x314a6edc4d51322 0x1dda6eec36706ca 0x24e44f081811ba2))))) (q (q (q (q (w 0x1e0a6efc6a30d32 0x9940c08c7b98f6 0x37526f0c5fd1272 0x7941424de396e2) (w 0x24c3b64de583c2 0x2e544084de79006 0x2c6e58d8644972b 0x1d4c42c84e51221)) (q (w 0x374082887710fa 0x219413a870489cb 0x41427287769bd3 0x37ae20c8dda89cb) (w 0x37526f1cde30e91 0x3dc0e54ded8b8a 0x8d616e82db046a 0x37be37e81350de1))) (q (q (w 0x20125e9cbd304ea 0x376c3844cf399e6 0x376c4434df18de2 0x2f8c2834df38eba) (w 0x188c4c48dd51932 0x37cc13a82650c8a 0x2edc2cd89171be2 0x1e1c2458b0697c7)) (q (w 0x31ec3c186f30eee 0x1e0402987869be3 0x1d943b887830eee 0x49c16f4df38eea) (w 0x37de6ab85e09beb 0x204e2e085c51025 0x37e639785c50e45 0x204c40385c31111)))) (q (q (q (w 0x1c8c68f87189bf7 0x1cea6fec72b0e5e 0x18926ffc72f0b82 0x1e9a312c0e7091a) (w 0x5600a80110016 0x372a700c0e710e9 0x106448e4dcb9142 0xecc457491d9aba)) (q (w 0x38166ef85089c07 0x21a2703c0930832 0x1412704c72b0932 0x24c6f54e0b929a) (w 0x38366398b8e9bd7 0x14ba601cc030ed9 0xecc29a825f84be 0x234c3c08dd11be6))) (q (q (w 0x142434c85c313c2 0x1db43ba87830832 0x1592297c7770f0e 0x347c3844dd184ea) (w 0x347c4434df38dfa 0x220c00a4e0f9022 0x384636685c5002b 0x347c709c4991029)) (q (w 0x37f65ef8e091bfa 0x106c38984990ddd 0x385628285071c12 0x1b0a70bc535160d) (w 0x327a361c9390c1a 0x386e6308e19991e 0x14d44144e1d9396 0x1cfc24c88c09c3f)))))) (q (q (q (q (q (w 0x1db46f38de29c43 0x384e70987229bc7 0x388e39f848d10f9 0x336e3838cdb0eed) (w 0x16ec3c28bf91291 0x3896198826697f3 0x389e3b18dd310d5 0x38a65ef85bd1c41)) (q (w 0x141c704841911d1 0x1c22715c4ff0a0a 0x992716c85b010e 0x221c3848e2d04ea) (w 0x21945f088629c5f 0x38c639588690e0a 0x37063898dc110f5 0x282719c6251041))) (q (q (w 0x166c4894e35972e 0x2844ee4e37976e 0x2d8c2a084ba93bb 0x2a7a71ccc9d1256) (w 0x1c0c05f8a890a9e 0x31bc16e81171513 0x37645b14e3b8536 0x355c1ed8d050976)) (q (w 0x2d8e2c48c9d1256 0x123442d891d110d 0xd5c565491d8c4a 0x38fe0178a7e9c7b) (w 0x2be2720c0931799 0xe45c14e4398da 0x2f42722c2df0902 0x391e0c1817f0126)))) (q (q (q (w 0x15442d984a70a85 0x9d47074e49860e 0x17f449c82651be6 0x166c71885090d46) (w 0x341c44e4df3976e 0x2844308dcb18a6 0x38c62e2885a9c1f 0x391410d8c1f0b65)) (q (w 0x12f2725c2dd05be 0xbf46484e4d874a 0x24e456a8a809923 0x141454f86a30a9e) (w 0x11d606e848308ea 0x1a8c561893915a9 0x305c3378e2b0396 0x42c1ac84db08ea))) (q (q (w 0x317471d83830436 0x31bc34584ff0dee 0x38f464882dd01ba 0x4646cf84758536) (w 0x22ec2dd88b695ab 0x2da60498b689c9f 0x244e04984191225 0x1aea728c87710b2)) (q (w 0x310a35dcc6118da 0x1aee35d82db139a 0xd642fe8d0d0705 0x166c28481bb0d46) (w 0x22fa621c4ff176e 0x2846994ad595aa 0x7ac0058c629a1b 0xd9452241eb8022))))) (q (q (q (q (w 0x210c2bd4a45854a 0x216c6a7875098c7 0x1414284894d0832 0x6ac72388d70d32) (w 0x24aa699c0dd1c6e 0x2212631c58918c6 0x381a729c75b1a9e 0x201442c886d0296)) (q (w 0xd9c3e04e0790ee 0x38c671888028f83 0x37ac3b04e558832 0x37ae43488b91116) (w 0x1a8c49c8ded1bc5 0xda44918e550a12 0x1f0470882150706 0x24747038e45183e))) (q (q (w 0xb7414982df15aa 0xf4425e4de39a66 0x2fea6f6c47b0902 0x341c43d4e078b12) (w 0x384643a887710b2 0xd9c2af81ab1b99 0x12f41cf83a31a1a 0x1c01c8df3169a)) (q (w 0x13fc1708a7503da 0x307c3e04b4d93b6 0x4642208b4d1c1e 0x2b5418182fd1a66) (w 0x378c17183071c22 0x2a1c25e4b4d923a 0x120468683d10abe 0x38445a689f908f6)))) (q (q (q (w 0x2b5448e811909fe 0xc1c17e82e31a66 0x2f7a4fccde30606 0x10640c189391b32) (w 0x24ac4748e090126 0x2d3606e848309fe 0x314c488855f1819 0xc0c4748e091bba)) (q (w 0x13fc5a682fd060e 0x8541c14b4d81ba 0x37f2606c2db15f2 0x24c20c83ad13d2) (w 0x23a460c8e0908fe 0x120c27f892b13d3 0x314c18389e898a7 0x12645a6848309fe))) (q (q (w 0x27a656a811913f2 0x2be472482bb0549 0x34cc7258e450e06 0x379c2e18c5093f3) (w 0x17f450082650ac6 0x1554351869d1246 0x13342ef82690a0a 0xa945228365185e)) (q (w 0x39140f68703183e 0x27e469982dd05be 0x157c2cc87c093f3 0x326c2154a4586ce) (w 0xbf41838303148a 0xa925a6cce913f2 0x86c4fd8af90012 0x305c2da85951852))))))) (q (q (q (q (q (q (w 0x384c2e188bc983f 0x314c1838c1e98a7 0x4645a684830932 0x27a64f48ad5123a) (w 0x2d364448d4f0ebd 0x1c0c1818c6f0399 0x2cbc54f8c8f0722 0x18c4e58e3d0a9e)) (q (w 0xd6c4a4829b067a 0x307e56a89e9165f 0xb7c63681ed1885 0x272435d4c4385ba) (w 0x44c085828118da 0x310c06e8e511c6e 0xd6c4e58307047e 0x27261408e428d77))) (q (q (w 0x2ffc62180dd1c6e 0x386a621c35b1396 0x2efc62182fd0606 0x1aee35d835b1396) (w 0x6ec3ee816b0cf9 0x88457c8c6d18c2 0x272c183823f182e 0x17045ef4c4386b6)) (q (w 0xb7c10a8c6098a7 0xd6c4e58bff05ba 0x34361818d0c9937 0x12646218c531179) (w 0x46427f86bb0906 0x307c56a89e9123a 0x2d6248ec9170d77 0xcf419d82dd017e)))) (q (q (q (w 0x1dcc14d8c6f18fe 0x1e2448e8c810ee7 0xd5c5fc49e98d76 0x27a417e8303171e) (w 0x27a648e86bb0f12 0x1aec48e87731801 0xc1c1818e0c95ab 0x24744f48ad505fa)) (q (w 0x95414246bb8d76 0x27a66798cda923b 0x28ca56ac4db0a0d 0x3245c84a338a6a) (w 0x11fc23d82df0072 0x27ea5c8c10518b2 0x1b242b34bf98072 0x2be461d8c28983f))) (q (q (w 0x1aec0d38df89877 0x314e35d8df89887 0xc144958e071be9 0x314c6218deb1903) (w 0x122c4f14d339b3e 0x166c5db8e0493c7 0x38da5e8cbd10362 0x17f47124d998362)) (q (w 0x373628486a31bbe 0x7b46e681b10b35 0x24c6cc80dd05be 0x314c1828c4317a2) (w 0x188450086de97a3 0x24c6ef818115da 0x21c442c88750832 0x122c6798877106e))))) (q (q (q (q (w 0x17245e88491092a 0x2f466cf8d331886 0xb7c0f681b117c5 0x2f8e18284ff020a) (w 0x201420c89e31789 0x20444018de7101e 0x314c6218be317a2 0x9d458349e39a66)) (q (w 0x2ac44758754960f 0x219c0498c4491d7 0x31125e8c8b71162 0x204440788031bce) (w 0x9925e8cbd10b86 0x6c45db818117a6 0x391c06e82df03da 0x2f4e18285fd1272))) (q (q (w 0x2f4c3428bd119d1 0x2f466218c5313c6 0x2f445c8848313f1 0x367c62989e3060a) (w 0x122c5f1877693c7 0x2f8c29749f98f0e 0x367c64089f90b8a 0x278c3b68c531886)) (q (w 0x356a297c9e31806 0x14bc35d873f08ea 0x49c60b8dea88eb 0x1a2c37b82dd0436) (w 0x11d418281a70536 0x14b24f1c8bf0a5e 0x122c71b46ad8d5a 0xb7406e81b109ca)))) (q (q (q (w 0xc140d389e30536 0x11d645f852f08ea 0x2ffa4b7c96f04c5 0x5ac5a049e398ba) (w 0xa1448e824b14fa 0x37fa4fcc1bb17fe 0x27e410a868b0d76 0x14bc23a8bff09fe)) (q (w 0x2e4632c851693f3 0xa145e8c91d0496 0x69c1ad8bff13c6 0x278e297847513f2) (w 0x60431087b51299 0x166c5db812f0d8a 0x2f0c2aa85491682 0x326c06e8127182e))) (q (q (w 0x7840d3835b04d2 0x854345822103be 0x14bc5ff89e313f2 0x315c0ac47b588ea) (w 0x31b464f833d0466 0x2ffc3da81ab0502 0x11d4297835b1396 0x278e13a896e8f6b)) (q (w 0xc1c1818c731919 0x11d43da82fd060a 0x35523dac52f0d76 0x1aec38c83050ee6) (w 0x2e3a4fcc7b50a5e 0x2e3e6f2835b17a2 0xc1460b81271935 0x37c40828c9a97a3)))))) (q (q (q (q (q (w 0x8845e887870a6a 0x1e0c3c08b8f03be 0x6c44fc8bff034e 0x1ed438c83050ee6) (w 0x2dd2297c6bb0a5e 0x27ec0038c4102be 0x294c234811105be 0x57e003815e8d77)) (q (w 0x1dce39c848d10ed 0x1ed670985c517bd 0x27e6389808710d1 0x10125bacca30e21) (w 0xb1405d425b84b6 0xb1607f8b8c8177 0x2ea2202c2c914b1 0x11a46164a598026))) (q (q (w 0x29160f28a44971b 0x1af2477c0c111dd 0x147449e46bd8a36 0x204e6b48812927b) (w 0x2ff25a2c3071689 0x5c52c4b8f93fa 0x2ea66e0886894b3 0x12ec1cc8ac31b01)) (q (w 0x31bc4e08bfb0b16 0xa6c19e83570d16 0x2f442a7859e97a3 0x61c19e834306aa) (w 0xa6c0cd82dd14a6 0x32441be8aca97a3 0x2f4614d8bd117a7 0x14bc6cf84ff117e)))) (q (q (q (w 0x43408381cc97c7 0x300e0ab8ac297fb 0x294c637866f1b02 0x62452e8b8c985b) (w 0x2f4c16e4a5d8222 0x2f8c08888bf0536 0x1a9a5e9c52f1b3e 0x1c7400c86c717ee)) (q (w 0x2fde2a48bc297c7 0xd6c5a0833d0522 0x10c44454c4397a6 0x1bc2622c885110e) (w 0x326a629c70909aa 0x14bc621818718e6 0x8cc5d64c4397a6 0x16dc2c984bb0732))) (q (q (w 0x323c10a82210b66 0xd6c4e58b411a9a 0x145a25dcbff0336 0x178c63a84f707f6) (w 0x61c64d82550496 0x2ffc6218de50976 0x6545e9835b09fe 0x323a25dc52f033e)) (q (w 0x2efc630459384a2 0xc1c5e185930676 0x272c25d830305fa 0x386225dcbd306b6) (w 0x9d470b45b38142 0x203c40a86fd177f 0x12ec6fd4c439022 0xd946f28c2e8977))))) (q (q (q (q (w 0x5542a78cf698af 0xd6c14d8949067a 0x328e1d683e0991b 0x2f141d9825f00a5) (w 0x1bd438687050a6a 0x166c383870f0e02 0xca4198816680a7 0x103c13184cd076a)) (q (w 0x218c2aa80870bc6 0x1cdc42287ab0eb6 0x28cc583853b11ba 0x278435186190bfa) (w 0x142434e8a010d32 0x22bc5fa886484bf 0x1a644f0825f076b 0x28cc43a425f8a12))) (q (q (w 0x8a46ec453b90ee 0x7b4115803d0aa6 0x99413180a907c6 0x14cc2aa8087081a) (w 0x2c1c13a88dd10c6 0x1a8c30685fd1466 0x1a74500869913c2 0x97c1be837f0a12)) (q (w 0x14c29d83b504ea 0x280447c8ba90a3e 0x1a6c2e289e111a6 0x166c28486990d3a) (w 0x15a427f8c191886 0x32340cd819f032a 0x14e2978bd30976 0x355c71c854515f9)))) (q (q (q (w 0xc1c12fc58916c6 0x14bc27f819b00a6 0x326a029cbd30976 0xd6c4e58c731a1a) (w 0xed6519888686fb 0x12ee44287091116 0x142434e8a010b8a 0xdf43da859b1886)) (q (w 0x14c0888bd318ae 0xdf6297819b033e 0x326c14c8a5d1a99 0x14ee08882df05ba) (w 0x2400780c517d5 0x11a452c853b054a 0x315c088830705ba 0xc1c16f8e07033e))) (q (q (w 0x14c0888bd306fa 0xa9666880538a5e 0x2f121bec1a319a1 0x1bd62b3852f9232) (w 0x313c44888e1010e 0x224c38588c310ba 0x14c0d1819f10de 0x38f46488e3a8f57)) (q (w 0x16fc5b988090f6b 0x14c45f87ab1132 0x224c461897c94b3 0xb7416d80dd03da) (w 0x6c4385808316e6 0x1dec44c8a59060a 0x1e0252cc7ab00a6 0xa6c3da4b63990a)))))))))) (q (q (q (q (w 0x203c1d988028f6b 0x11bc61e85bf0f6a 0x2edc0c1861f1356 0x16fc3da874096e7) (w 0x1cfa3a0c0e70e7e 0x304c2df88c1091e 0xffc3a08b730f6a 0x22fc52c81b7036a)) (q (w 0x1ed440247418f56 0x1eac3a0887d0b7e 0x1d0652c81b5117e 0x14d4624852f178d) (w 0x31ec3c18775176e 0x1e1c0db86f30f02 0x1eac02987770ef6 0x1ed60298cbc8a5f))) (q (q (w 0x1c4c3868b3b0e1d 0x9a45ff4a598e22 0x8ac2c982630606 0x169259dc35b1396) (w 0x158c45c88b70ad6 0x18cc21086708ad7 0x22bc0fd84370aca 0x146c1e185291162)) (q (w 0x11b452c80270ad6 0x188450088f913d6 0x60c30f89ab0712 0x1704445402781ce) (w 0x994013848f117a 0x81c1818bff04d2 0x190c59d8c9f18c2 0xb2407381830c42)))) (q (q (w 0x315c5e185551396 0x20c6bd402786b6 0x14bc1a78dff004e 0x6d40db8741148a) (w 0x1cc2013cdfb0f6a 0xf0e4378c1913d6 0x313c3ab81351555 0xf0c0d889770e16)) (w 0x2cbc04983b31012 0x21bc448889310ba 0x9c297805306e2 0x3c38e82))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,98967590600794),(12,657604719695413264),(15,1188999232510689289),(17,827042477460455760500823244872),(19,9150675049330458943535),(21,1368201),(26,68915671629080378624761991),(32,1121529912039489715),(35,7822338328240803946633),(41,106115153797167),(52,16616688715103144019930474951534026758),(53,85837127803408787347546131),(57,3209985700644520189966),(64,12322888955985366491143),(69,46),(79,10604380303),(80,1026919683100868776),(85,45199106610914672441202857689368068102),(91,562165413741641321675455296180960576946210),(92,282270278373146871828672757766),(93,134700644655253),(117,55497297287835200326191574136708972610),(122,842260551761551502),(124,7932973744041330139274),(125,716156463526002778),(129,9187311814154826997899),(157,9335174031210079281335),(160,711654509138894875),(162,1002758937318736161087940681743),(164,8412728729037172129949),(166,1825580289944514897476308764278790),(173,102265185861787),(174,3383607),(175,837755303000948871),(179,3166841946425577600608726120151796729356886022),(186,6936682921528617173085),(189,36572035410387666129330190),(229,873790146729820294),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(234,2535581004225035443403865492676622),(235,14905419600110310195234),(236,873791246241448070),(237,864777994169081871),(238,873797843311214726),(245,1026919682631073959),(248,297137346941367964621597106216),(252,1139547611231355057),(253,10847144912192706764806),(255,100066833784966),(256,12215189671),(257,133605763907630),(258,12215181446),(261,1026942225236975816),(263,16616688727486171559200521059907477510),(268,93698687838172068329078806),(274,136905573990569),(278,1342104577746755594),(282,7158165463548002771082),(287,1121502422705299632),(288,25942769225122153660684405521167855167062856146970),(301,130302598029450),(303,626472924476799973565153083544),(316,1441187618577784849),(323,12886352016),(324,299615645646426766220475121711),(327,11289920815357093109778),(336,837769598330101906),(337,1089971177462849682),(338,9298249007417693495343),(340,8929061901822569136274),(343,1013428126947156118),(344,827009236169709322316370542671),(353,1121523863249158325),(354,968361341193633816),(399,1116998273120780440),(401,74960522106096258035064984),(421,123617277192009961460531234),(423,16242098262),(425,2515266397298923014271456770277404),(446,1135040159957639264),(452,188022327369750),(459,14942313105852063088706),(474,111225639980535815757750289),(476,12027736550504451858438),(478,13423403142),(481,9150593984537166274607),(485,15034097808),(490,7416487435123968778406),(500,1486237360156401674),(501,12322934001327489499150),(502,13691871370),(506,16912924726),(508,14027415690),(510,76473265980763713637466300),(511,16912728094),(513,8154384215269987958920),(514,711652309847171095),(520,12322780866295170981919),(531,8412728724089973784721),(533,1089970077414260850),(535,1013431425616298014),(536,13577348635934797389872),(538,226503757856816),(541,12618090910408166268950),(542,1089975025887764626),(543,100957481194278136622710854),(546,117661972979858),(547,133055135768722),(548,7084252339178893434944),(551,931043344219167655751412285492),(552,138550679658550),(563,4169432588352093806640),(570,76169447903179689630752799),(574,7969961829224554872966),(590,9187505488733838868674),(591,8412692696941886718105),(604,139104932790485),(605,13577920610129165369391),(621,138553498763357),(622,123315045737123898500644930),(623,123314123386407213708361757),(626,5111620353932925344077932810387503),(630,68917073748281861346967709),(636,138553499295900),(637,4169450606599229636687),(645,299615645461932318729022152721),(650,23757471843),(651,133056746307754),(655,206716307021912),(657,16711983320),(661,7261706826296608980219839304622159),(663,9150548936995348275230),(667,15638003879),(669,626470807823458353403903008927),(670,13282196222757367775272),(671,891425031574052344718489354278),(673,15638003880),(680,1121530462130938039),(684,111230510447942460804562992),(685,626472924476854022259514900667),(688,111230510303786039700488240),(700,436896997912944662),(707,13724936101522781667380),(713,1067478468093370536),(716,9150688575525389566132),(717,9664471121),(718,623997043402050974995499638963),(719,9298276039463032750258),(721,124523824041332732282282032),(727,4169450606599229603919),(729,76472970675220451356410024),(739,1837536825339232314),(742,4612231005115496538168),(744,139102986543292),(747,76473598085222827482857652),(755,14351864145614343323654),(756,4464580488031405129753),(757,14647012050793696149510),(758,14315123789751604543522),(759,2312442300355490579888528234397714),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3449143),(764,3023169),(765,235851754471504),(766,3547439),(767,1589814654229069838),(769,3350793),(770,3318029),(772,3481873),(773,3514641),(774,3547409),(775,3318037),(776,3449113),(777,3547417),(778,1292558934397468686),(779,3416349),(780,3547421),(781,3023135),(785,3514655),(786,436899197472727065),(787,14647165183078376472610),(788,8966081488009433268358),(789,13097638680886774136866),(790,3187015),(791,1013416029231235096),(794,3186987),(795,3219755),(798,100062068351030),(799,2629935),(801,3481903),(803,34155991687194967395319822),(806,3055923),(807,2892087),(808,16624574905800796888285198),(811,3547447),(812,7490224873471770607772),(813,711649014735487006),(819,4169432579004432842800),(820,3252579),(821,9187505488733100589209),(822,14647165200672710262850),(823,138555110088899),(824,15052993570294320398402),(825,3252585),(827,3187019),(829,7121262966551994310710),(830,106115422855322),(832,2951834876848101343246),(833,3514703),(835,1139516821147066461),(836,614085967264501865862003212471),(837,1094477526137757862),(840,3383643),(841,3416411),(843,80273610948710),(847,1099011914909532372),(848,1026942225639678146),(850,1089951383434608731),(851,80273610948720),(854,31435871780665638680985638),(855,2941263),(856,1400676115538296870),(860,702641815480746012),(861,601703845718516658287093735580),(862,297137347494716228791800496162),(865,1072082975572320985181528924174),(866,3579082725447916797974),(867,1116972981198831736),(870,837768498281513018),(871,136355885244595),(874,73146911988722182323912850),(875,9335173998771600531624),(876,112736502093620529255030818),(877,136355885326525),(879,500916249596007452038377671161135122415682),(880,9334921798841869369497),(882,4316799350066922192914),(883,972895730502123655),(884,7627097171416228316220263823319101),(885,1099011912359174291),(886,8302003224201265742018),(890,279805884750227058823260405774),(891,1094477526137757864),(897,14161469587),(910,684627416971264024),(928,9298276023517899579439),(929,56826413405905891104096402),(935,3209985700644520189978),(947,133605831123122),(953,963853890657984601),(959,111225640025577860217970735),(966,1288072926217846801),(968,819735405792378934),(970,837749804301860922),(972,864771402066083904),(973,2914918868503522131982),(975,80273610948686),(977,963869287847886934),(979,80273610948698),(980,1008886590141939808),(981,9150548936995349192751),(982,846779546229530781),(984,1022417731398590602),(986,1089994268079480879),(988,15680241428789941633041),(990,1135006073687965820),(992,139104597057709),(993,11437814539463432650783),(1001,1121530462131069129),(1006,139102986395821),(1033,8929070894726830407771),(1052,963850593868234838),(1056,9335079445721964413122),(1057,14564352151),(1072,98967590600782),(1119,2064626),(1121,1008885488952279089),(1122,1639378441399271468),(1123,105562780344367),(1124,12322934001327489499206),(1125,196819561537571),(1126,1139547609687875765),(1127,8929070911221921120426),(1128,11142049619144025038865),(1129,3383655),(1130,2941249),(1131,3383583),(1132,2629919),(1133,176473696845846),(1134,4169450602750334599185),(1135,1616818107568144398),(1136,1117015860474355808),(1137,1117015863091576921),(1138,5608355196092069716057),(1139,3088695),(1140,1117015863091658841),(1141,1288115259294605334),(1142,770202407363797126),(1143,103366643605651),(1144,3547457),(1145,197366699720752),(1146,2941215),(1147,157784281120816),(1148,3449209),(1149,36574175471422335386845231),(1150,1445722008624889912),(1151,103366643654795),(1152,3579082729848245289008),(1153,3383599),(1154,34760196396652087829258262),(1155,4464634536726975152184),(1156,36574175471427284195803161),(1157,4464634536726706651192),(1158,13872496542763753201752),(1159,3579082729845963309078),(1160,34155733486838173420216342),(1161,34155733468823774910734358),(1162,16644522104),(1163,12483543070),(1164,3023183),(1165,76171477315281164759933111),(1166,130304007536784),(1167,36573843430029008950460454),(1168,9187491976835109552322),(1169,1523824),(1170,1523814),(1171,79171683098705),(1172,711647912471961630),(1173,1139547611231617208),(1174,33853022344527157685223464),(1175,4464634531777360625712),(1176,3481959),(1177,3579064711049407315990),(1178,842273746773524627),(1179,3579082724901046706193),(1180,3547423),(1181,238046348001294),(1182,37480722217142522764345388),(1183,307042076661049923723839471650),(1184,11142297321521979711530),(1185,1094477526137757846),(1186,3023151),(1187,10552384389707555135502),(1188,1094478076094898346),(1189,1441214007528063023),(1190,85769423954013),(1191,230901804367920),(1192,2482463),(1193,1094478076094701715),(1194,15033909344),(1195,835643),(1196,917563),(1197,15033172027),(1198,1585329197751664657),(1199,8412683683694915035271),(1200,1288079525166702606),(1201,8965991420966902775942),(1202,968374535870169230),(1203,11437526296992653131814),(1204,106695673542787255820214286),(1205,118211527385238),(1206,4464634540573453680696),(1207,1771099123350428139534),(1208,1288059732078305294),(1209,9664208945),(1210,139104596893867),(1212,1445681871819423758),(1213,27504833495353965129474062),(1214,1771099121151404851214),(1215,1121523864993988761),(1216,1139547611231568050),(1217,2398346971950243561486),(1218,626472622208469602207538938050),(1219,1139513522008596634),(1220,3514721),(1221,1589832795231289391),(1222,3481935),(1223,24181431311148993462222862),(1224,157786428899408),(1225,16912957498),(1226,707150362641645626),(1227,1134987379708313724),(1228,1139536612692541596),(1229,1008927826257715356),(1230,4464634531777360658488),(1231,238056951521328),(1232,11843201539279130247199),(1233,2398324453952576495638),(1234,1292563332980850710),(1235,1292563883072208918),(1236,16980418780),(1237,3449175),(1238,4464503924087350042638),(1239,3247018808627060531226),(1240,3383639),(1241,34155512067359743896952849),(1242,1292595222442278960),(1243,10588822942266880737311),(1244,12416508038),(1245,9150593984536427307062),(1246,3579064714900986707990),(1247,91284893901607603404111910),(1248,9187573042176412975271),(1249,9150593972441799458873),(1250,7121285487298574753916),(1251,14315123807345938333762),(1252,68915893003520612515586193),(1253,16980418748),(1254,869297544769192109),(1255,133606032556210),(1256,1139516821147631770),(1257,842270997189091467),(1258,1589797059895279630),(1259,7932924192900087103622),(1260,842260551895662682),(1261,14430003350),(1262,626472924476817994559859818664),(1263,2398346971951317434382),(1264,3383631),(1265,34153888587224431408062478),(1266,1139547611231748312),(1267,2744607),(1268,5801299041202072369854832013860895),(1269,3247018808625449869326),(1270,1612416766616059942),(1271,12416630951),(1272,837755299443515453),(1273,13208413754460270542886),(1274,2398328957551734079502),(1275,1121529912375042229),(1276,1116971880478531599),(1277,11275657350),(1278,16711983288),(1279,842274297670213779),(1280,3481969),(1281,1121523865061089449),(1282,1441187618644942865),(1283,1117027414004408500),(1284,49481714622503),(1285,100061598310439),(1286,103366642786347),(1287,36574286124867379909812249),(1288,102816753819802),(1289,2028448957264014187361744988487686),(1290,1139547611231699126),(1291,6899798441129872670736),(1292,13872496542762679066649),(1293,85221748457502),(1294,226503757889584),(1295,2398346971951317467150),(1296,175934544551992),(1297,1116998270905163831),(1298,1094493471136735379),(1299,13872496542762075086873),(1300,13208332681418425950255),(1301,139100838338669),(1302,1661854653933207566),(1303,36572404372303933834919974),(1304,11806461178466844139537),(1305,111225640025575111036100625),(1306,13872496541113814548536),(1307,139102985822317),(1308,34155991682700714220847121),(1309,1020159315771765876592269074488),(1310,7084261359569871495198),(1311,8539496118570289373311757392994342),(1312,34154552728568326877552662),(1313,3210026235790281293849),(1314,1139547061408506029),(1315,819741997224288271),(1316,2064486),(1317,102816753819818),(1318,108208048306936699987705926),(1319,8264825944947636494359),(1320,1139544860908855483),(1321,1094475876803010707),(1322,105565532856492),(1323,1094493471136465043),(1325,3449191),(1326,599227965676834873488390185106),(1327,8412710711340798935190),(1328,9039931536143424225474),(1329,8412728726839155589314),(1330,9187505493132019597506),(1331,1116998273120706712),(1332,67707852753721205614714937),(1333,13872496542762007986201),(1334,136903694032953),(1335,1121530462936432840),(1336,1693488158186733624),(1337,824256599552082054),(1338,100617260548230),(1339,15938405764483546472462),(1340,100616656593031),(1341,75264598406563314047271062),(1342,1139540462862344379),(1343,1094477526070509718),(1344,1094477526070542490),(1345,103366643826861),(1346,869297544030929050),(1347,139104060383445),(1348,1094477526070386835),(1349,9039899997201130422428),(1350,828762948696940713),(1351,1585320401323089945),(1352,1121530462063894697),(1353,118211594494102),(1354,819734300642762767),(1355,106397794988027802357981198),(1356,2028466290842674116885172300431366),(1357,3247018815222519644182),(1358,18112759891526742782501742838389424141),(1359,1094498968359362743),(1360,3247018815222519644185),(1361,2066283061724846407694),(1362,1441220604597829661),(1363,238048629981240),(1364,2515308503280075497729613917339700),(1365,2951834874649078087697),(1366,134702725243050),(1367,3579064711049407315982),(1368,1288061931101593622),(1369,1099011914909311159),(1370,846779545692659851),(1371,11806425149669825175577),(1372,4464580493531446706232),(1373,36574175471427284195876889),(1374,1139544311555645621),(1375,8006323827735697784880),(1376,13577312604388730871887),(1377,1094477526070411403),(1378,1585333595798102089),(1379,3579064711052628901902),(1380,11879637126),(1381,1094478076094898349),(1382,2064430),(1383,1288059732078313497),(1384,1094478076094898330),(1385,34156139369260889183813712),(1386,12987642858153393791056),(1387,1121529911972421813),(1388,1585333595798167632),(1389,1288077325875011598),(1390,8965991420966903046278),(1391,13208413754460270772294),(1392,13208891140419489685574),(1393,9187505475537685807239),(1394,157784281153592),(1395,4612122915974116999197),(1396,65289927304997658451706002),(1397,972895731106513090),(1398,1585329197751697487),(1399,111225344855148633803726895),(1400,76473561164708137047490754),(1401,9187577552375861928136),(1402,1121520017039089872),(1403,9298276040561604878514),(1404,101167352135848),(1405,1585329197751697425),(1406,1139547611231781084),(1407,1288077325875011610),(1408,1589832797848731696),(1409,130307229155533),(1410,11437373169657520209951),(1411,4169432588351825109009),(1412,68916704736828746720600217),(1413,13577348635934461657136),(1414,1139547609419415733),(1415,1139544860908806301),(1416,118761685827607),(1417,911200341774156197037389709401),(1418,2028466291749552967052931537059858),(1419,2066283061724846432270),(1420,118211594018951),(1421,166582521888848),(1422,176478126538832),(1423,9335079443521531822237),(1424,34349391983192909070833691958862412966622522867746),(1425,9335169527061367455961),(1426,1139544311153000629),(1427,226511274123320),(1428,9298280542513306992820),(1429,1139544311555875029),(1430,972895730301067417),(1431,1139544309341053111),(1432,55497094438978851718890720393313837074),(1433,118207567044679),(1434,176478126571608),(1435,4464548965583463874585),(1436,194076217974844),(1438,1504313881341321230),(1439,1441220608087564344),(1440,1139516821147566234),(1441,29319845722916825340444701),(1442,76171514204269011489185972),(1443,4169432588351825379376),(1444,9039999100583060857002),(1445,7626800096939443895885715120914528),(1446,73145767984299752189845526),(1447,968361341394993287),(1448,1116992773347090489),(1449,247605539200120032794440384522),(1450,12483739702),(1451,103366643630219),(1452,873792346357121158),(1453,102266796220470),(1454,102816283836555),(1455,1445681871819456526),(1456,74960116241692341310070841),(1457,86867257647134),(1458,119311374639250),(1459,1094478076094881962),(1460,34155733468823776722804767),(1461,1094478076094660755),(1462,133055739748507),(1463,103366643761299),(1464,1288079523287638030),(1466,1089950282311655439),(1467,455617246982524238070261473294),(1468,1103514961828012178),(1469,1950085030084952078),(1470,2398346975799809351702),(1471,873796744135131270),(1472,118211594076303),(1473,118211594076294),(1474,16616688737389691836617105506075492358),(1475,9150593986187708924089),(1476,1116954837042126938),(1477,136354475090016),(1478,7932942225441410891910),(1479,9298280542510085734567),(1480,73148719796667401670738076),(1481,9335151502765642449052),(1482,837748699420827695),(1483,15369437304),(1484,11031603344631304355874),(1485,1445681871819456550),(1486,128107534688406),(1487,1445686270402904102),(1488,91277699765998297211592721),(1489,9187577545776375971992),(1490,9335169510015715729562),(1491,6973162020229423120398),(1493,9187505488733570433170),(1494,7158165463547197513866),(1495,1008906378531954727),(1496,1360178899908419626),(1497,4169319983513908494353),(1498,711647911263723535),(1499,86871082655759),(1500,16913006656),(1501,15033409632),(1502,16913268832),(1503,36574175471427284732600337),(1504,2064462),(1505,9335169527061367193780),(1506,12322888959833724805134),(1507,13577312602188029493265),(1508,2064496),(1509,12885925952),(1510,31133086873890274500878350),(1511,12617969311018801094687),(1512,623995230308478468729081356447),(1513,1135013221251162159),(1514,7084391984856363483200),(1515,963875878675734592),(1516,138548934877277),(1517,76473487157030168680571050),(1518,121510397894802),(1519,1116976276981891161),(1520,36574175471427282584936465),(1521,5030413959608662720540103985078320),(1522,1094492917018550406),(1523,869296993334673424),(1524,846779545692659855),(1525,58639506901844915804782726),(1526,1139547611231781052),(1527,6715263404610951700495),(1528,1139513522210095274),(1529,138553297805468),(1531,9335169527058145902763),(1532,13356040359),(1533,136905573728423),(1534,7158160953350030549130),(1535,1139516821147680944),(1536,16241639454),(1537,1094477526070452363),(1538,1139547610761617589),(1539,9335174003719671251113),(1540,1121514518809747640),(1541,255041945181199821217651351566),(1542,869298094525046962),(1543,70124486651089690659840030),(1544,9187347846252058771629),(1546,9150404799260976144438),(1547,1121523865061171383),(1548,1117015867252736089),(1549,963853889651286094),(1550,5829855740962542395422),(1551,1855545175863590960),(1552,15680241426590918377489),(1553,6752183951195412414550),(1554,1049457474863251650),(1555,1914087023150120998),(1556,8929061902373466046630),(1557,123709823844433),(1558,76171477315259724081848479),(1559,869298094457921712),(1560,238046347968526),(1561,1008925627905581208),(1562,27203635184230221125869578),(1563,616567892451844588970341572791),(1564,108202698242195238399959087),(1565,8929061902373466046632),(1567,972895730435014790),(1568,101167351849095),(1570,1657461009562681392),(1571,869281595943796752),(1572,7121154843320854896670),(1573,1135043453861634153),(1574,869292046405664927),(1575,1008885488952279121),(1576,1117025756146180201),(1577,702640713217318928),(1578,6715326496793754263686),(1579,1139516820879220880),(1580,968375087236792473),(1581,111225640025575109828149265),(1582,1094477526137757873),(1583,124806650757288),(1584,8412557571359201657000),(1585,9335174031210079256727),(1586,1089950282312196177),(1587,9150548930945954291766),(1588,13872496542763753201720),(1589,133056746045515),(1590,68915893003520062491336849),(1591,1094477526137757831),(1592,1094498966681591986),(1594,1139547609755197624),(1595,75263934283211826116313222),(1596,846779546565165203),(1597,711647909250457630),(1598,968375087236792467),(1599,869298644481982494),(1600,9335174031207864656025),(1601,13208413754460270772262),(1603,1121521114201645228),(1604,1139513522210095258),(1605,1013397337533513744),(1607,1026919682631098536),(1608,76171292622637906039029932),(1609,100060793004071),(1610,1616818657659502606),(1611,85765866643483),(1612,1288115259294605326),(1613,76471679376112044857458838),(1614,1139547611231748280),(1615,1139516821147631786),(1616,1139544861982597307),(1617,8560262142083443261511),(1618,963853886832238615),(1619,8264843986837359870045),(1620,1008905284121591904),(1621,963870386016215063),(1622,5608057922228349820951),(1623,31131869213123432016953358),(1624,1116992771199459367),(1625,11437373169657520111647),(1626,36574175493948579860906031),(1627,554640663098789077605622939696),(1628,36574175471422335386771481),(1629,41210611658967890494102125845338923055),(1631,1441214007528095791),(1632,3210026233041032364057),(1633,4464359784710018383897),(1634,2398346975798534291481),(1635,1121502422369714342),(1636,1008859096243494927),(1637,2914801762269296582678),(1638,1288072927291629590),(1639,133055940132923),(1640,138554707279968),(1641,2398328957001978265617),(1642,1099011913835569335),(1643,972895731106341011),(1644,14362820694),(1645,86446092020557445413068826),(1646,7895918079570966880271),(1647,16913186902),(1648,15975425339125202829350),(1649,963876433800380432),(1650,64684652508729581664346159),(1651,1013427573634023448),(1653,963876432860856348),(1654,963876433800380444),(1655,963856642188509270),(1656,1121530462734844057),(1658,13577312602188029632529),(1659,1094498968627724434),(1660,963876433397809238),(1661,1121529912375124149),(1662,117570471175457090184601610),(1663,97025631923314147166126128),(1664,139102986346675),(1665,13577312604388260708369),(1666,1139547611231649980),(1667,36574175471427284128694297),(1668,8301998709598199341071),(1669,12987052816778924777545),(1671,122406174417886809864421391),(1672,7896026205551489368087),(1673,1292559484488859662),(1674,139104060121269),(1675,963823652813062173),(1676,97025631923314147165863953),(1677,64684283546847403920375894),(1678,626472924476817976968210743453),(1679,10551947481162623344671),(1680,11142189240628413808657),(1681,1441218405574606903),(1682,16913465464),(1683,1982589),(1684,1135043453593067613),(1685,463040959722099916802475171888),(1686,80273610948733),(1687,16912613392),(1688,138554706624528),(1690,68915671624575129729958038),(1691,76169411027718040785748122),(1692,1734183115005848895502),(1693,6308998163283954548750),(1694,1099011912292032595),(1695,138555110080632),(1696,1771099121151404851217),(1697,176473696845838),(1698,702630266581557309),(1699,108202661326189092844003375),(1700,65288783422201560281809041),(1701,9150233632238566301712),(1703,3579078226246335963158),(1704,1116946039942357079),(1705,121508585685149),(1707,75264635291046463315312792),(1708,16912678936),(1710,10551929466763308425241),(1711,138554706690072),(1712,1139547609419391129),(1713,16241918016),(1714,68915413320611903885770907),(1715,34155733486843122430738479),(1717,138552827142230),(1718,136126905203972540194504757103782497804303),(1719,1445717610041507888),(1720,1982576),(1721,1982542),(1722,12885844032),(1723,29319808829428677988450333),(1724,2914878330610391531537),(1725,16241524752),(1726,96723215973965195295293487),(1727,626454483561325359927453483055),(1728,7158165463545855164550),(1729,237501021880400),(1730,1661890391416995919),(1731,34156139337732942140547119),(1732,34155991763780352464134191),(1733,11807051200046479900719),(1734,711654513434574991),(1735,85769423413275),(1736,34155733486838174628380719),(1737,2515266397298923036788905084207132),(1738,3568255358670103675185909797356260992454246429),(1739,130576975463107039395962894),(1741,1139544308938367149),(1742,2064443),(1743,2064570),(1744,123157785583712),(1745,9664159760),(1746,12886425664),(1747,100616455241785),(1748,792372905794208187097280798734),(1749,963870381855465495),(1750,26296534905579585715617823),(1751,8412557571909225906344),(1752,86871888846983),(1753,133050705985670),(1754,626466575550026989830371754123),(1755,61576342528039),(1756,8707655931444491026493),(1757,1139547611231264925),(1758,1094492919233421465),(1759,5571209477224633982990),(1761,1121529912375025817),(1762,13087326310),(1763,1116942189973676087),(1764,1116992768381034553),(1765,98967590600816),(1767,1026919682966642856),(1768,13577312604387119849489),(1769,10551947481161817907229),(1770,10552375366564442751023),(1771,13873068538399537184824),(1772,1139535513248047272),(1773,3579078221848289452046),(1776,130872049792955087795208206),(1778,12148154512),(1779,837756396002205711),(1780,79170072092719),(1781,9150287688079015010335),(1782,74961665925842512922214550),(1783,6862891436128740794384),(1787,626472924513693461712236642456),(1788,12483493912),(1789,1982650),(1791,16241590296),(1792,963826397430882327),(1793,61578490273863),(1795,1139547611231355047),(1796,1116976276981882958),(1797,1585352838258368600),(1802,12987624804171660402780),(1803,36574175471427284732608529),(1806,626455997486016870419141066920),(1807,864757656492777536),(1808,9298275989428407902297),(1809,9298122867041077305433),(1811,86447493964088853303517215),(1812,1135043455740551257),(1813,1585403418477600860),(1814,79170877382671),(1815,1360166258343272486),(1816,1523790),(1817,7083986621301373788185),(1818,6789212565475876470904),(1820,5132066197314019215469570044534936),(1821,73450139590326567721746584),(1822,1094480824873967789),(1823,8965959893569615552647),(1824,31133086873890275574669337),(1827,86445059002895912130568214),(1830,9150593986187239162008),(1831,16913416304),(1833,5755843571491591675926),(1834,102262165479505)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2576098,get4 s2576098 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2576098 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2a844d680831bdd 0x368c37e4421891e 0x200c26289b2886f 0x13163a488071022) (w 0x216c13a8b89178d 0x13142e28887110a 0xecc43444c5886e 0x131421084711166)) (q (w 0x187c31089ab1402 0x2eca210c0e71c8e 0x1ce439581350766 0x1c5c37787370e46) (w 0x9d461041358842 0x21d442c86210a6a 0x21ec38389e910ee 0x6dc0da8b2f026a))) (q (q (w 0x14bc01383c3035e 0x38ea013c7410f56 0x27344e0812717a2 0xc1c14d868b05ba) (w 0x9c3da88991b42 0x320412f413580a6 0x9c18387b5026a 0x31ec5e38774826b)) (q (w 0x68c600425f8de6 0x45c6d88b408787 0xb7c13182990456 0x18840f68643198e) (w 0x37fc073818312fa 0xd3c1838bff04d2 0x6d40db81af176e 0x4d445f83c30346)))) (q (q (q (w 0x38ea1e1cdfb004e 0x26345e24421860e 0x6d42108d9e898b 0xf0c09a81a3004e) (w 0x14be1c8857a8843 0x17742ae854514ca 0x108449585890a1a 0x9c18389fd0786)) (q (w 0xfb428b4027826a 0x1d7c0418b70826b 0xf0e3c287111112 0x10860f082211689) (w 0x11bc21d83b31109 0x15ae20e8bc48877 0x18ce402848b1011 0x20223a0c0270115))) (q (q (w 0x224a3d5c8151572 0x1ed60cf81a31186 0x60c054811d0b55 0x24e430686c311f2) (w 0x10745e386d30d96 0x1c446288867023b 0x21aa361c73b0f0a 0x312c3c48715023a)) (q (w 0x34fc36185bb0e7e 0xa940db8bb71c9e 0x393c13a8d308b77 0xdf42dd8cd1036e) (w 0x14d412f437d80a6 0x97e3c187870f02 0x2a42d381210b49 0x1b4c365860d11f2))))) (q (q (q (q (w 0x22a090c41d178e 0x9d4697437d86fa 0x9d438645bb9792 0x16ec4be4805915e) (w 0x2edc6f086d304be 0x2b340298bbd036e 0x7b406e8ac3025e 0x30b463e82dd0396)) (q (w 0x38f46488c6f0d16 0x1d041be829b0cde 0xe341ce868884bf 0x1a2629a812086fb) (w 0x29c040813100d1 0x24e430689e102fa 0x48436986c90b0a 0x1a6042841d0ace))) (q (q (w 0x22a040c3ad1621 0x27ec01c82af054a 0xc1408282df042a 0x22c23a8cd08263) (w 0xe0c0cd81b518fe 0xc1462c829b0262 0x4c66cf874104be 0x1ea212fc08312dd)) (q (w 0x6ee0dd88ff17c6 0x2edc45e86c3116d 0xa942e08c44854b 0x30040c186211402) (w 0x14d403442a5976e 0x1f243b487450df2 0x1f143ea87d90e3e 0x1f5c3ed87d10f16)))) (q (q (q (w 0xa140d78207054a 0x315c5e185550376 0x414089810b1392 0xe0429d8c9b01ba) (w 0x29141ad89cb04d2 0x3872034c1310e82 0x1a45ff8c2f0606 0x2cbc098835b148a)) (q (w 0x333c40440698262 0xa960348dfa8377 0x1aea23aca8d15f1 0x4440ca82df042a) (w 0x161602989548a77 0x19c1c881131b01 0x85403b857b05be 0x13ac2a485450a8e))) (q (q (w 0x17842ef828502b6 0x1dd203bc3830f82 0x1e0438c86f30d12 0x200a0adc7830f0e) (w 0x151e40a88110d12 0x222c443868910b5 0x2494345c5470b8a 0x160c5db8df9086e)) (q (w 0x6d40db809f00ee 0xa7429d8585035e 0x4c41c1826908ea 0xa94034808b004e) (w 0x21c2c18120804f 0x32a438588e10f82 0x224c44b885d0e62 0x1de0d1819f0f6a)))))) (q (q (q (q (q (w 0x1b8c49c8d1f10fd 0x23843e085830b4e 0x225c42e877b1952 0x15f204fc8091126) (w 0x177c62f85250142 0x31ec0ad41218f82 0x151c37e415b976e 0x1a2a292c723172a)) (q (w 0x171421b888704ea 0x2edc49285251bf2 0x27c0db81210b06 0xbf4182830300ee) (w 0x22c029802705c6 0x9e09882a500d2 0x1de02981a312a9 0x1bf440185350239))) (q (q (w 0x203c391876d172a 0x27e5db88151022 0x221c42d827518b5 0x28042e284371116) (w 0x245c08ecc990c42 0x27c4ab809f176e 0x1dc4aa81b5036e 0x22c029802706d2)) (q (w 0x30ba013c13100d2 0x1ec2f9406986ca 0x1dec70b86f280ef 0x122c449407b8f0e) (w 0x1da04fc8b910ee 0x31f203bc0e301be 0xe441be42a58532 0x117c6f643058732)))) (q (q (q (w 0x289414e810b0afe 0x32e438e437d8886 0x149634b87990d4e 0x23e44a58e1f0b55) (w 0x1424351869b11e2 0xa6c5398a7e8a77 0x149460181168a8f 0x9c04585471512)) (q (w 0x161645f84ff1832 0x1a2e2de85bf100d 0x29d22c2c5851b3d 0xffa35dc2990216) (w 0x1414351893902fe 0x2b0c097815317b2 0x4440458e290a4a 0xa6c1be8a7501ba))) (q (q (w 0x161401384ff117e 0x26e449a45859b3e 0x308a361c0f713fe 0x246c6c046f9820a) (w 0x2ee23a0c66f03a2 0x54c26d8bc91ace 0x18c4a4834509fe 0x139424587411586)) (q (w 0x22c3a08ac302a6 0x22fc2a386c301fa 0x13966cf8585004e 0x36d22c2ca731269) (w 0x24123a2c33f06c2 0x20b4410876989aa 0x1d2c561878b903e 0x41c08887990326))))) (q (q (q (q (w 0x20b23d4c0dd17aa 0x20823e4cd751586 0x1f460a9874b1a9e 0x1c9424c87990f92) (w 0x207a3e4c76f01ba 0x1dbc3e4810b1c66 0x14d458386ff0f52 0x22c39284991052)) (q (w 0x1f262a38d628f53 0xac440e47a98f52 0x120c24589e1103e 0x10945198b070d92) (w 0x2f5407e81990dfe 0x1d2a3eac8290a6a 0x1f44561878b034a 0x37408280f70f32))) (q (q (w 0x14d458386ff0f92 0x20a404587d50ede 0x1f461848d488f17 0x8be3a2822f1b69) (w 0x122c40f81050f91 0x1d1601387a90f16 0x23ec58382fb0ddd 0xbec29d478b8a6a)) (q (w 0x1ea63c58737124e 0x1cb439d87690e5d 0x1f2647d82fb0e2e 0x21d43ad87691109) (w 0x64c56187c91162 0x9c06e81110f52 0x63c04b87a88ed3 0x1d1404580270ed2)))) (q (q (q (w 0x1e0417d8cd28ed3 0x1e2e3c587370e1a 0x24c2d188d70305 0x1c5a3d4c2730832) (w 0x37fc6a7829b130e 0x23ec17d87190e5e 0x3340ba47c981ba 0x48c282836300e2)) (q (w 0x199430889891ca6 0x1e0417d894b0cc2 0x3743c587c90e6e 0x3362aa85e480e3) (w 0x5d647d82fb1bfd 0xbec29d841910c5 0x1c42a381750e6e 0x139404580270ed2))) (q (q (w 0x41c0de40718e8a 0x63c0de410789fe 0xd8c50f8079020e 0xd0c19e822b068a) (w 0x9c03885250532 0x1d1413984e509fe 0x353c39740718116 0x1e02083c7190e2e)) (q (w 0x41c17d88fb1ca6 0x22142e088b0820f 0x37fc17d88fb02eb 0x54c08380dd0a8e) (w 0x1e0229dc08b02ae 0x37fc17d88fb1c02 0x5440aa8547020e 0x14ec29286bb017e))))))) (q (q (q (q (q (q (w 0x1d14045802700e2 0x12645618dfe80e3 0x235c1a28a1c820f 0x18c0bf8dff1292) (w 0x44438c8107025e 0x306424c827301ba 0x27842d1410789fe 0x10640498525881e)) (q (w 0x151c24c8dfe8a77 0x306435d871d020e 0x22c27f80710932 0x166c69540718e8a) (w 0x8ac5d3410780be 0x1e2e1a1833d0ed3 0xa6434b8bbf0031 0x66403c81070f16))) (q (q (w 0x22c13980fd031e 0x2d342e0885a8033 0x2b0c083cc010f52 0x1d1406e80710032) (w 0x2b0c6bd81a50116 0x22c29a8b0700e2 0x1dfa3e4cac302ea 0x23e4500890d146e)) (q (w 0x24043308663099a 0x9cc5ab834506f2 0x1f242a3808b02ea 0x213a3e4c74509ca) (w 0xcf40e6829b0b82 0x353c35c8363067e 0x37407b865b0f4e 0xcf414c8db28cb7)))) (q (q (q (w 0x24043618ca68d73 0x13fc35c834506c6 0x196c2a3808b04e6 0xcf414c81cc8cb7) (w 0x1b0c6c046b9867e 0x196a3eac8fb05c6 0x1d1427280190f92 0x10643ba401980e2)) (q (w 0x235c4c4817f0a12 0xd141bc865d0cca 0x9cc06e81071292 0x15542d78d72820f) (w 0x18c03285350a2e 0x18c083854702ea 0x1d14045815702a6 0x33da032c019025e))) (q (q (w 0x1e9c1b188130536 0x3f407b81d102b2 0x1a944ec4107820a 0x1b0c0ac465b82aa) (w 0x54440989948d4b 0x41c2a383270d4a 0x56400b87d48d4b 0x196c0ba86a506c6)) (q (w 0x19404581070a8e 0x1c43a284e50032 0x414561834e8033 0x41e20c8d7280cb) (w 0x198c29a8a010ace 0x2d5c1a2837902ea 0x1d1413980650a8e 0x6424580710116))))) (q (q (q (q (w 0x6fe3e881be80cb 0x2ec232dc1051a35 0xc2432e82d91206 0xd841158c8f06f2) (w 0xd0c6448873068a 0x5c14c86bb0d72 0x1394032865b1846 0x1c4045874504e6)) (q (w 0x2162032c0190916 0x37408287770f52 0x27ec6d38cb48d4b 0x116c2f281bf0aaa) (w 0xcd42238b6d0d9e 0x5d41a78a7508f6 0x55c0a986a50a8e 0x22c27f8027001e))) (q (q (w 0x308c35d834e82eb 0x1940ba865b0a8e 0x139400c84830916 0x35c200cc0710e8a) (w 0x151c6b840659586 0x19600c806480e3 0xde20bac94d166d 0x1b0c39c41bf9736)) (q (w 0x1ae41a2836302ea 0x139403286a7002e 0x19600c80271056 0x353c4748105013d) (w 0x221c6b8854701ba 0x55c0a987830eba 0x2fc038434f89fe 0x64032834f0d4e)))) (q (q (q (w 0x19617d898a8033 0x14d41398e55168d 0x245c29d8e3080e3 0x122c66c847f075a) (w 0xd3e13980710906 0x116e3ca85c50f4d 0x10dc2cd80870a49 0x11fc1d681991c62)) (q (w 0x33646fc8105069e 0x1c4241848b0932 0x36940458273124a 0x248a038c0270032) (w 0x2bb200cc0710032 0x1c6436875309aa 0xdec15986d9089d 0x15a417185a706ee))) (q (q (w 0x7b428c82a905be 0x14d446589f315be 0x1b2c47888d311f2 0x15fa154c6d30d92) (w 0x1be438e434f8882 0x77408c8324889f 0xc142278d8103b2 0x1124410430588d2)) (q (w 0x113e1b186b88893 0x22f2272c3cf0779 0x17142e088151586 0x30646bb45199116) (w 0x1f6c361876104e6 0x230435c844f068a 0x222c2e285bd102a 0x1464363885309fe)))))) (q (q (q (q (q (w 0x9c00c882f1172 0x1b1c35d8914889f 0x113e00c844f0a32 0x14660aa81570d8d) (w 0x14960a98deb0fb5 0x1cf429286c30d8d 0x14643c3887b0c4a 0x14ee00c888b089e)) (q (w 0x14ec29286bb0d8d 0x6422785190f0e 0x30fa00cc019122a 0x113e22383a108aa) (w 0x2e0a22ac2990b09 0x2b0c3a0444f889e 0x14965eb881c8a33 0x11fa29dc91b18dd))) (q (q (w 0x157457845858072 0x2fcc29b465b873e 0x14de0d78c17198e 0x2bca1a7c58f069d) (w 0x110c2c0458b8b16 0xe3423b429d853a 0x3f4192438d8722 0x72c0e78d8105c2)) (q (w 0x25e20e5c1dd03b2 0x274a0eec94b04e6 0x1a965c6829b02ae 0x199a361c22b0a2d) (w 0x12844c246c784fa 0x10162028d108d97 0x2eda367c5551969 0x128c1c646d9836e)))) (q (q (q (w 0x4944958bf28df3 0x7d44b341258352 0x4e409e85e68e83 0x4f6247872a8273) (w 0x1d063fa8741115d 0x1f5a3a2c10914ad 0x14cc64e47958e82 0x200c67a88108f53)) (q (w 0x33d43fa47c98dfa 0x34123e8c7e70df6 0x1a9a3eac5891746 0x11da3ebc15502ae) (w 0x212c1d547db879e 0x9cc33348739142 0x232e11981cc9143 0x21aa482ca230fc1))) (q (q (w 0x32bc3f049278126 0x24d63b781db1052 0xce019802f08fd 0x4444b2847f077a) (w 0x25de0878b7e92af 0x261e1cf83a109e9 0x11f600480c108f9 0x2fcc4ab815f0779)) (q (w 0x167a0afc11108fe 0xa822cfc1e90a42 0x38ac42e49578886 0x26561db8a989317) (w 0x29ba4d6c30d18b1 0x262457649b38a46 0x272607289109373 0x15ec2be831112ad))))) (q (q (q (q (w 0x12f22dac5510b6a 0x10644434957834e 0x14d467a49d390b6 0x257e1dd895e93d3) (w 0x10da4ffc9a702fd 0xbec333841d0342 0x22c397853504e6 0xc9c0ce8885110e)) (q (w 0x1e3421b4a1d90b6 0x37e432e81b311ae 0xc9c1768cc506ee 0x46c0d98df8946f) (w 0x23ac0b285ab086e 0x235c30b88f90f1a 0xddc32e865f0cc2 0x46e64b8347064e))) (q (q (w 0x11fc20e83ad1555 0x37e40d98105086e 0x221c29a811b05f6 0x325c4428a370fd6) (w 0x1d541a38a1d0ef2 0x222c410887f09de 0xc9c26685c510b6 0xe7c4cd411b9b3a)) (q (w 0x1dd420c87828f1b 0x266e139808a91d7 0x2214443853508ce 0x171442d888b1042) (w 0x1b9a08dc11b099a 0x101c57046e78226 0xc742a28d14943b 0x2ac251bc111142a)))) (q (q (q (w 0x1d543bc834715ca 0x49451b85c51042 0x148c4208b9d01ba 0xb8c2c482250b62) (w 0x1e344d943479256 0xd1e2c4834714af 0x29664118cb71125 0xdda537cb09146d)) (q (w 0x1b1435188f10656 0x221c3bc841915da 0x256c2e2885b1042 0x2e7453780dd05c6) (w 0x13bc2798b1f07a6 0x148c49584cd068e 0x46c2c485b1044a 0x39469c411b9b3a))) (q (q (w 0xf4e0d1811a868f 0x216c04983270239 0x6dc2e28779110a 0x47608d808b07a6) (w 0xf4e25d89451c5d 0xf4c0cf89911ba9 0x1fac442841903ea 0x171442d887f110e)) (q (w 0x46c04584cd023a 0x2b7c3c0411d864e 0x1cba1e9c7870f06 0x1de43f589c9034e) (w 0x171442d887f110e 0x133408e84ef032a 0x9c6ce811b0116 0x1f0462f411d8236)))))))) (q (q (q (q (q (q (q (w 0x8942da84bb8622 0x46c08e85891256 0x210208dcd9d064e 0x16d64cc811d8942) (w 0x221c362c99b1685 0x1714410887f0eaa 0x367419384cd0b6a 0x22124a2c11b0906)) (q (w 0x106439782fb1212 0x208443f8887093e 0x1714441885b1116 0x36744a284ef09e6) (w 0x2d441bd49098236 0x22141f78b2092b7 0x1e9444085c909ee 0x1a6c47c869d1402))) (q (q (w 0x133442d84190a02 0x28ac569499190fe 0xda44428535121a 0x140434d88f91322) (w 0x47443f88870832 0x1714441885b1116 0x120c6ce84cd1212 0x592484c11b08ba)) (q (w 0x10fc06883b70272 0x1afc36086770c4e 0x2b042338243118a 0x18644f08a010a66) (w 0x1a8c34c869d193a 0x10645768207062e 0x1f041b28887002a 0x1cbc3aa8885128a)))) (q (q (q (w 0x22043d2885b10fe 0xfbc1a285c51076 0x172426684f71726 0x36742c484a308ba) (w 0x4e608d89090956 0xda40458d67104d 0x223c4e58873068a 0x129c09c84f3163e)) (q (w 0x120c22e89090946 0x46e2668d9d0236 0xe7433786f909e9 0x5c22d41398736) (w 0xc9c08d800d0026 0x2acc14d8af68237 0x10fe6a2886a876f 0x151a337c4570dd9))) (q (q (w 0x28e22c2ca7f0b0a 0x68439f8d2f05f6 0x28742b346ed833a 0x296c50085530996) (w 0x187c310822b0d26 0x24c713896f0c3a 0x9cc376842f026e 0x230441888b51896)) (q (w 0x16f45e4886b0ec6 0x13342868aeb0866 0x13f420083fb0406 0x1bb65f984f90cde) (w 0x169c0d982fb0e5d 0x10c467a85cb0e12 0x198433188f91402 0x80c1398535197e))))) (q (q (q (q (w 0x20841a88885110e 0x216c446888b0eaa 0x172e27c8bf30dda 0x1bb62e581a309f1) (w 0x1fe437cc137159d 0x223e39e87610f0e 0x16ec6f086d3178d 0x7d45e481b71a5e)) (q (w 0x312c3fd8093026e 0x10bc4358763116a 0x80c37685bd1792 0x172c27c8bf30262) (w 0x107413a8c1e885f 0x216c71787091206 0x7d40db85bb910e 0x221c3f585350406))) (q (q (w 0x4c4217888b110a 0x4c627c8bf30b96 0x11a408886a51845 0x172e0fa89de885f) (w 0x1a9638681f50df5 0x1bb61a88d79037e 0x57e0af81110b09 0x216c3aa86ed1041)) (q (w 0x25e2376c8c70b7a 0x1c540fa8ab7010e 0x22d445d87fb0e7e 0x57c376886b1062) (w 0x80c0ce81a1118e 0x34da0afcbf309f2 0x57c4c9823302b2 0xd1a0afc22b0236)))) (q (q (q (w 0x1ce43c187f51b6e 0x1fac0fa85ba868f 0x278a376c5bd110a 0x1d8c3c48715026e) (w 0x14cc1a386ed111a 0x8c40e68ae30b6e 0x14dc5db89930466 0x57c0d181b7036a)) (q (w 0x15cc2a9822b0406 0x10044d9858d0aee 0x19bc221820b09fa 0x4c425185231242) (w 0x4c608d8bf309f2 0x7320afccd715d1 0x2524568806302a2 0xd1e4218a7a8417))) (q (q (w 0x296227cc15103a1 0x2ada27ec82314d2 0x21943f3872b166a 0x13e229bc85d103a) (w 0x39466644f982a6 0xa6c1a38a9e8b1b 0x19be0a78b4e868f 0x28fa376c9630685)) (q (w 0x19844a5490985da 0x7d417689219212 0x22d43fd88c11896 0x22c2de8bc91062) (w 0x1462460c131035e 0x52451286e709f2 0xa6c2cf83b709da 0x367c09884e91182)))))) (q (q (q (q (q (w 0x115c22e8aea876f 0x9cc625846689d3 0x2f2443588311132 0x22c1db84cd0b7a) (w 0x1e244e4873e89db 0x98a28cc8990ff6 0x69c39f459f976e 0x22643fd87891392)) (q (w 0x13342de8bc910d6 0x13b40ca808b076e 0x118c66a43b78262 0x354c09844ed88ae) (w 0x367c1db88c18536 0x6a455b873e876f 0x24c13289030cba 0x1fec3c4827303ea))) (q (q (w 0x2f244358831116a 0x4c404581970b7a 0x7324a2c131035e 0x82c0b68a811586) (w 0x251451286e71b3e 0x4c425185230292 0x5cc477420b876e 0x53c337818f039a)) (q (w 0x22bc0fa87f4928b 0x26ca4c8c27312f3 0x19124c9caeb0ae6 0x8ac13089999372) (w 0x9cc43589930aa6 0x26e61758d909337 0x26e439f84ab1335 0x22d444c87fb03ea)))) (q (q (q (w 0x16f45e4886b1062 0xfec20083b7099a 0x261c27484f50116 0x1464435499b8416) (w 0x69c04585bd1792 0x4c4266899b032a 0x3944d145198416 0x44c46585529337)) (q (w 0x232e2c28993144a 0x153c4a4816d1501 0x261c09888cb068e 0x13b427a83fb0802) (w 0x367c1db820b0a32 0x82e46f852c82db 0x19740d48ab70e5d 0x9cc04982651206))) (q (q (w 0x7d40cb88870ef2 0x216c09888850f9a 0xd1e0b688210fd6 0x24c6c385d313bd) (w 0x26e439781910ef2 0x7d4443882104e6 0x21fc44284cd0f9a 0x223442d8131068e)) (q (w 0x6bc1a3c16d0fd6 0x272444343b78262 0x1cbc1db887f0f9a 0xd1c0ca81a70ef2) (w 0x216c09884cd0fd6 0x46c40388c102da 0x24244a7413182da 0xd1e29a892082db))))) (q (q (q (q (w 0x22c40781f51022 0x1ff43ef881505da 0x2bc46b8b26876f 0xcc09b8acf04b6) (w 0x6e43b68bed0206 0x28dc5d1831d022a 0x309422181250e46 0xb8c5ce83df07b2)) (q (w 0x16244958a910b62 0x1f7c40387fd076e 0x1d24406811d1082 0x40e08d813109de) (w 0x2e5429a8a2d178d 0x1bf404388151022 0x96e045811b1006 0x28544958a910975))) (q (q (w 0x203c0fa825b0b12 0x47408181b70116 0x1f7c40681311082 0xbac55341038236) (w 0x2e4c39186a3068a 0x120c22e84ab0a0a 0x365212dc809099a 0x9ec248849511e2)) (q (w 0x119c3d586a304ee 0xfbc408853515da 0x202c4018793099a 0x20243a488150ffe) (w 0x13ea1dbc11b101e 0x177c2aa88110a6a 0x117423e82a1056e 0x13dc22b8463069e)))) (q (q (q (w 0x13343c6880f076e 0x40c40488030262 0x20543ef87fd05da 0xacc1a942a18236) (w 0x23c447c83771bae 0x1a8c34d827704f6 0x204429a8aed08ce 0x202c40187930b92)) (q (w 0x20543ef87fd05da 0x4c4266880f02c2 0x46c08188090542 0x119c0cf8b9484ef) (w 0x379c6ed427b9022 0x106429a827b0eda 0x201c266808b1022 0x1d2440488151006))) (q (q (w 0x9dc081811b101e 0x2bb406e896884f7 0x1c8a150c4191222 0x6543b689c9034e) (w 0x200c266808b1022 0x46c08188090fbe 0x26ca13bc27704f6 0x1ff42c4878d04b6)) (q (w 0x155427d881084b7 0x24ac2d88d150a66 0x36ec24e8a9118be 0x133412d84f3163e) (w 0x162440487df101a 0x3440b2425b942a 0x1b042f38627027e 0x90c46281f70d7e))))))) (q (q (q (q (q (q (w 0x14cc23385af0a5a 0x1ac1038317193a 0xd146ec861911a6 0x1c8c1f786a30d32) (w 0x12ac24e85011726 0x1d244d9848308ba 0x20342e484cd0f1a 0x1ffc40588070f26)) (q (w 0x106440785130b12 0x482068c8091022 0xda45488d1d0622 0x285412d80d1163e) (w 0x1f7c08182770b12 0x4c408d880d1006 0x40e4d38ccc81a3 0x48629a827d1471))) (q (q (w 0x4fe042827d13e9 0x284a0fbc15f0b01 0x24404680b50922 0x259c16785390a0a) (w 0x574484898904ca 0x197433086651206 0x24617681f506f6 0x14d43f38c931241)) (q (w 0x21a46e4886510c6 0x5b212dc81d0487 0x9cc5b081f50a6a 0x78c0f3889d1152) (w 0x13ac420887303d2 0x2e84387416d89ce 0x18dc33a41e7915e 0x7cc1f383b9045a)))) (q (q (q (w 0x10342078263047a 0x1074043856504ca 0x14d448441e98e1a 0x9dc4fc826484ef) (w 0x28040f381e903ea 0x1984331890313c2 0x288c4b9837b0cba 0x22c234819d0342)) (q (w 0x25cc0f3427b877e 0x188439c86430366 0x24c0818b7101ca 0x22bc3c182ed03ea) (w 0xace04588b90eba 0xade3ad8dd30f01 0x235c15b81f504ed 0xbb44a5865d0cc2))) (q (q (w 0x32c4049897a84ef 0x9cc13b87610f0e 0x9de045827b0566 0x221c17681f5068d) (w 0x5b413b888b110a 0x4c4045825b0236 0x1074043864682db 0x20ac37f88c704ef)) (q (w 0xace072810284f7 0x68451187250ede 0x7d429a827b0366 0x5b4414882f1056) (w 0x1bea0b6c08b04b6 0x6740d08b511472 0x1f440d9895a856f 0x188446b8a010cba))))) (q (q (q (q (w 0xadc3b5809316e2 0x1f843fa853504e6 0x1fac3fc87470fe6 0x5b6045825b02da) (w 0x342c1a484911259 0x198434d83770a0a 0xb4019840284b7 0x16a215bc47f077a)) (q (w 0x2d415b84830dca 0x17dc3a082cf01ba 0x9bc135825b11f2 0x7d40488269118e) (w 0x1d74457889305da 0x22e444f87af1092 0x24612183ef099a 0x238433081f51211))) (q (q (w 0xbb46c8894b1122 0x6646f5878684b7 0x1a8c2fe826513f2 0x32c46c88aed1446) (w 0x244139825b112e 0x90c3c6811b099a 0xade29a8d888123 0xd1e3f687f30fea)) (q (w 0x22c12180910ff2 0x1e3426684e909ee 0x19a4360409182da 0x14b45608515118a) (w 0x1a7413688d31402 0x14d457684670d32 0x22c1f781f51056 0x15a426684e909ee)))) (q (q (q (w 0x20743c681310b92 0x1f84411882f1052 0x119a048c16d0122 0x2c644a2416d8a6a) (w 0xcf447f8add174a 0x9b61b1814f067e 0xa2c28a86b10e81 0x54c2f883410d52)) (q (w 0x1a9c1d680490466 0x110c254895f08fe 0x3c40778a5f0e72 0x7d408180dd01ca) (w 0x1ebc42488af0f06 0x15a426682ed04b6 0x2bb404989d484b7 0x225c658878704e6))) (q (q (w 0x96c1a343699172 0x22c121826d06d2 0x2c7c27784f3099a 0x24406883631396) (w 0x12a439242438262 0x1dbc0ed89c90542 0x2074266826d1056 0x209c58f84ef1046)) (q (w 0x1f84068808b0262 0xaca048c0910486 0x2f7c485424383ea 0x1cac09b8cc284b7) (w 0x1d443f38c930eea 0x40a136c85b10d2 0xd1e07282a185e2 0xda61ad8743193d)))))) (q (q (q (q (q (w 0x151464f85751941 0x312432343b78a9e 0x1e0c63d81f50a6a 0xb2a1efc7870f02) (w 0x7a223ecaa3195a 0x9a413281e703ea 0x263423e82e317fe 0x18842fb8a010c86)) (q (w 0x79e1ef81810c3e 0x1dac3fa8bb30df5 0x222c0bd872e83d3 0xeb40f483df03ce) (w 0x36c4145811508fe 0x110c5d28369025e 0xd6c234826d03ee 0x6d40458bb7076e))) (q (q (w 0x4741df81b70346 0xd6c4e5811b1082 0x5ee09880d10122 0x2194395850b0e09) (w 0x217443487e710c6 0x1ed4344870a83cf 0x67c44888930e62 0x38ac2cd85fe83d3)) (q (w 0x7dc0f4889683ef 0x283c37d41e9833e 0x27e438586ef0b36 0xeb40f381e9010e) (w 0x2bac5d2818708fe 0x66c1ad84bd033e 0x110c2bb836883d3 0x1d5c5b8877a83ef)))) (q (q (q (w 0x188c4c4850510fe 0xa045db82630c8a 0x12f44e28bff04d2 0x7a40fb8aeb0906) (w 0x154c1158231191e 0x2e4c20083fb0b06 0x5ec595878d09ee 0x133404583b7157a)) (q (w 0x3441ad89cb0b92 0x2e2a0bdc1310122 0x23e434c85a51c2a 0x3334658861f11ae) (w 0x160c06e815b1a72 0x57c2bd8a5f0906 0x2e940f38bb70456 0x5ac0d58b41067a))) (q (q (w 0x6540d383b70116 0x13340bd84f309de 0x344048835b1396 0x8740fc40918262) (w 0x5ee62f89dc82b7 0x4542a68db10681 0x4945d18a3717da 0x30945ce84430082)) (q (w 0x210449585b1044a 0x14842c480d10946 0x4960988091142a 0x13f448084671055) (w 0x79e2418537118e 0x25c0c480990dd9 0x89c0f381e98806 0x7020f3c4cd0a66))))) (q (q (q (q (w 0x79c64e822303d2 0xd14045815b0a9e 0x317c11284ab09ee 0x13a45c9835d06c2) (w 0x285406881250f1a 0x6f404881310b12 0xd8462f82250956 0x1e342748b9306ba)) (q (w 0x28542c480d1024a 0x2e72092c1310122 0x68c4208db1022a 0x164c5a08b6f14ae) (w 0x16c411283110632 0x272c200849d1256 0x344092835b1942 0x49609880910b12))) (q (q (w 0x317c14b816b0681 0x2a4450a855f0a9a 0xd8c4e58b1f0b12 0x13cc27884ef0ab6) (w 0x4c40688091024a 0x25243738b588123 0x1b6c420811d15a2 0x34614e8ab30a4e)) (q (w 0x219439580651315 0x2522032c81d10d2 0x36fa031cad100c6 0xeb41544125868a) (w 0x4440d0847f0f92 0x1c8a0f3c8110a6a 0x1f241bd81b305f6 0x188446b8a010cba)))) (q (q (q (w 0x1db46f381370302 0x2044139853503ce 0x17242da8a25101e 0x20543fe88070262) (w 0x46c048808b0e92 0x203c15b881083cf 0x133404581e71012 0x46c3fe88151006)) (q (w 0xbec29a87aa83cf 0x257c24187231022 0x202400c880f0dce 0x79c27984ef163e) (w 0x20340488131099a 0x79e08d88150ffa 0x5fc0f4c8d9197d 0x7de40e877510ca))) (q (q (w 0x1ce466682fb15c9 0x159a10ec8b90f06 0xf4c29a84cb080e 0x33343c387810ef2) (w 0x235c34888d31402 0x9cc65f865d0cc6 0x34c4ca421d843a 0x59403584cb15be)) (q (w 0x187c30b869314b6 0x1dbc3928ccd0c3a 0x20bc3a5882b1052 0x87441287971042) (w 0x3354045843303ee 0x4bc21780dd020a 0x1b9c2c283450bb2 0x252454083bf144a))))))))) (q (q (q (q (q (q (q (q (w 0x14842a78841023a 0x4c426680d10a26 0xb72035c09103ce 0xa6c0888585170e) (w 0x24c1a2898281a3 0x224c3bd806304e6 0x44c00c83051046 0x12f4032858501ba)) (q (w 0x196068808b06fa 0x3164184800b0a8d 0xe9c03281051b7a 0x1334035878d09ee) (w 0x4c46cd84ed0536 0x2b42032c09103ce 0x79c032836302d6 0x24401381310122))) (q (q (w 0x1db46f389f480cb 0x204406e811104e6 0x24ac2d882e3173a 0x20342c485b51082) (w 0x9cc55f406b8ffa 0x2e4c1a288111366 0x1ac404878d09d2 0x46c3fe8589099a)) (q (w 0x4c403280910116 0x2a444fb86cc80d7 0x13cc6dd8b1f093a 0x46c035880d0b12) (w 0x1ae09880650122 0x321c495884305b9 0x4ec14d8cd51b36 0x14c04540d18b12)))) (q (q (q (w 0x1ac2a8811d1012 0x1942c480d1101a 0x19608d81310122 0x259c24188e71219) (w 0x1f1c0fa838d1096 0x2a7c3c8881b1b8a 0xa2c0068013002e 0xe442bd85830b02)) (q (w 0x13da035c8530726 0xe641c6850d12ae 0x1624035839b073a 0xe4440081390af6) (w 0x19608d80650726 0x34d46308a4b05b9 0x2461c9852e80d7 0x34665584050ed5))) (q (q (w 0x1c52069c1f50ca1 0x1cc3ba411b810e 0x1fca08ec8590fce 0x4c643a878100e6) (w 0x21d209ccb170fd5 0x5963bb87e9195e 0x233a0f3ccdd0e0d 0x8765ff835b0622)) (q (w 0x103a111c0850305 0x125c33840818102 0x6dc38842278926 0xa76171866684db) (w 0x1b2428383f70ac9 0x103a154c41f0d32 0x109405442b78126 0xda64f383ea860b))))) (q (q (q (q (w 0x60a1beccff06f5 0xe7604183999a26 0x12c122801d041d 0x29c05481810166) (w 0x12e15680830306 0x15401282091709 0x60413282630166 0xab449c85fd0306)) (q (w 0x9402a85f2841f 0x60413282630166 0x24c46b8903199a 0x243818b82804b) (w 0xede10886bc848b 0x23c41bd820f06f1 0x23c42fe8da8841f 0xc54187842a877f))) (q (q (w 0x98c1f186c2861f 0x1c4413a8b75081a 0x55c5ae431590ce 0xf7e20c8b1c87a7) (w 0xcfa1fbc65d1475 0x364c1bc44018a92 0x190c32e826506f6 0x6044b7862111ae)) (q (w 0x2252201c2730126 0x281c2eb84b300a6 0x10162a487d9155a 0x101e24c81990e75) (w 0x262428284d51111 0x1cec17d894b0cca 0x1f640c981990ebe 0x101e45e8407117a)))) (q (q (q (w 0x5840a784030f09 0xc9c09787b31146 0x25bc26488888807 0x15541f185170456) (w 0x132419885c6883f 0x24e401282630302 0x159436986c90bfa 0x10343d9884d083e)) (q (w 0x229425186ca804b 0x1064563441f909e 0x107e24d841e885f 0xde457783450199) (w 0x1a8c34e88f11402 0x33620c82730a12 0x15943c281a118c9 0x198c46b8a011aba))) (q (q (w 0xa3a233c3750cba 0x22c223ec5870c9a 0x219a249c2fb11f6 0x120c22f845d019a) (w 0x125e0d08784819b 0xd1417d846710cd 0x21e445e873b0aaa 0x12b42578b230bc2)) (q (w 0x9cc066889514c6 0x11741d2884f114a 0x32fa066c8b708be 0x263418a445f86a2) (w 0x155463543158c86 0x12a613988b688cf 0x2342256c3630ebd 0x26c423644af84ea)))))) (q (q (q (q (q (w 0x24c456f44bb8866 0x13ae48c840c89d3 0xb7a276c5831a79 0x43c0aa8c6f14ba) (w 0x13d617f82dc89e3 0xfb227dcccd0115 0x292c46743ed87f6 0x1c9407687e089fb)) (q (w 0x14665a889048a03 0x2072117c157045d 0x39c236452f9b92 0x9f42b24551891e) (w 0x16161b1833a8ab7 0xd34104806d127d 0x9940538565055a 0x1b2422f894b06f2))) (q (q (w 0x278447885fd0c1a 0x117c462406d8d0a 0x189c30286c100de 0x9241bd82ad03ae) (w 0x117e269850480df 0x3622c3c8f70301 0xd6419f40d988ca 0xb0e15e82c288cb)) (q (w 0x164e0f081e50505 0x9cc4a5809316bd 0x16c606384448b5f 0x16d619e85810ece) (w 0x35aa2e3c2731335 0x364404a45d397fe 0x2942f584d50c0e 0x704028875310da)))) (q (q (q (w 0x240c0c78261029e 0x197406e80e901c2 0x1cb455b82eb1346 0x13fc03c88370f42) (w 0x1766139837102ee 0x664383808710b1 0x1f2c3f481f50bb2 0x135467645d999b2)) (q (w 0x21ea2f3c4250a0e 0x159c43c887d0f52 0x28042e085bd1466 0x9d421285e70d3a) (w 0x176440f886d19c6 0x33ec43c45d98f96 0x353c2418c190b82 0x6ac0d8875301a2))) (q (q (w 0x13fc140827f0f46 0x174e66c85d30eee 0x26fc16581d3051d 0x252c32e890302ba) (w 0x24c42c45e784e6 0x17663e585d90eee 0x179a2ffcd090f95 0x17c42f3c63b0c96)) (q (w 0xbac4d180e10b82 0x1fc436819d0e5a 0x1e8438381e700fa 0x207c1398327106e) (w 0x1ddc2e38ce68c0b 0x17fc40f86050342 0x7d466c85d910de 0x33f22ecc7cb0fd2))))) (q (q (q (q (w 0x1ddc0b281810266 0x17fe3f488370f42 0x1d4c1a685ed0332 0x19143968623034a) (w 0x277c17582e905ca 0x207c13981dd04ca 0x1fa40fa87a110e2 0x174c436460d8f96)) (q (w 0x18340db886f033e 0xf3401f45d38bb2 0x109418286470426 0x9d413286450c16) (w 0x75c17281dc807f 0x207c4ef8279069a 0x240c32e87a110e2 0xfc67c827504ca))) (q (q (w 0x17fc09986010be2 0x336c05988370f42 0x7d413286450c46 0x59407280f101a2) (w 0x174c38382750bb2 0x2ce3bb87e90f96 0x277c025842519dd 0x1d4c0d3881f03ba)) (q (w 0x1ddc0b280d10166 0x182c41b87a110e2 0x9d413286450c46 0x1fa40fa85d30e0e) (w 0x207a025c5d90f96 0x6743968ab70346 0x19c2099c7cb0167 0x47c226803f0c06)))) (q (q (q (w 0x191c283801d079a 0x1094154830512ba 0x20dc438813310de 0x197432289890c16) (w 0x1c1c13a82651206 0x2a7200ec7cb03ea 0x29c10983cd089a 0x257432385650a0e)) (q (w 0x182c21282a9060a 0x240c36486451312 0x21ba01fc27504ca 0xb44153803f0166) (w 0x1974025801d059e 0x99432089030bee 0x17642e9870704ea 0x20dc3d0887103ea))) (q (q (w 0x7643a87cb0fd2 0x21d40fa860504c9 0x240c13983710fd2 0x74171894b0cba) (w 0x1d4a025ccd90f96 0x2bec1be83631a2e 0x1c1c025886f084a 0x19944c4827319b2)) (q (w 0x1f2c00e82e31296 0xd8c03880948097 0x2d42f5833b0c0e 0x8ac02880210516) (w 0x183413082cf0596 0x20dc3d0887503ea 0x240c13983710fd2 0x19944c4865d02ba))))))) (q (q (q (q (q (q (w 0x1f2c00e82e31296 0x33640bb804b014a 0x840d0886e8043 0x17042f340218096) (w 0xb3c077886d1a1e 0x20dc3d081f50c1a 0xdc466c83270fd2 0xb8c4a5865d02ba)) (q (w 0x1ddc43a87cb003a 0x33aa010c04b0042 0x21d40fa89ff026e 0x34417187cb0fd2) (w 0x74010881f0362 0x79c0b2404b82ee 0x1f2c383827502ee 0x23e453887c080e3))) (q (q (w 0x7d429a82650c82 0xc644e2887b10ea 0x79c13a807101a2 0x1f2c3f4804b0e0e) (w 0x207c2e4801d05c6 0x21b40bb8cd90042 0x840cd881e8097 0x1c1a038c04b0eee)) (q (w 0x68c0cf886f17c2 0x21ec39682e310ea 0x12c3bb8071003a 0x13f2038c021103e) (w 0x256125825517da 0xd6c5f6823109f9 0xc5c18887a319b2 0x34142c48a56814b)))) (q (q (q (w 0x94446e821d0906 0x68c43780a50aaa 0x67c3838095032a 0x1c418b83110f46) (w 0xd6c025877719ca 0x1f2c66c8021103e 0x159200eccdf003a 0x862128afb0d0e)) (q (w 0x2bea025c5551941 0x1ba2038c4250ac2 0x177a04ac5830aaa 0x2f0a052c35d155a) (w 0x19ac2dc40b39a2a 0x4ce1a58376823f 0x2f7200ec01d10ed 0x596528857f0dd6))) (q (q (w 0x16c20f3c60309bd 0x1f443f0421388ae 0xba40e28b98843b 0x7d41bd8941137e) (w 0x12142448670860b 0x1fe451a87f2879b 0xe5421c8b3088af 0x27844d880b708d6)) (q (w 0xecc28486990b8a 0x146406889f4816f 0x157c5a487c0872b 0x5440a986a68873) (w 0xbfc1848dca88d7 0x122624789ea890b 0x4bc2b0c8db06ed 0x42c08986a68b63))))) (q (q (q (q (w 0x205417687fc8ba7 0x221c0a588108bb3 0x22f4176894a8bcf 0x1b522ffc7f7105a) (w 0x982300c3d30466 0x1064433460584e6 0x17e62fc8aee8c0f 0xeac02383d7015d)) (q (w 0x278459e8516808f 0x32fc6bc865d0456 0x287a306c5e3068a 0xde2195c96f0656) (w 0xca419886199a86 0xca613980930656 0x1592195c1ab0e21 0x17e465f44eb89d6))) (q (q (w 0x53c1b184008bf3 0x7f416f44019bf6 0x7345bc8bfd0616 0x19040048bea8c83) (w 0x8c415d8c8f0b32 0x10040c98527067e 0x37ec1b1814f067a 0x5c409883c8327)) (q (w 0x64c2ef4599801a 0x37ec1b184010b32 0x10ac2e080148327 0x1de46d5839c8803) (w 0x14c5bc45998e12 0x2bb410786a28c83 0xfaa325c09304e6 0x24e44f081810992)))) (q (q (q (w 0x22dc57686a30d32 0x19366b980930b82 0x145c11584af04d9 0x1c446328dd084db) (w 0x28041368555036e 0x8245a946718c86 0x98c13283490472 0x358c254837906f6)) (q (w 0xc9c1f183e70ce2 0x24c45187b31bf6 0x197431086431ae6 0x22fc277875f11ae) (w 0x56419f46718b82 0x35455b87f718f2 0x13426581630896 0x8b4024800300ae))) (q (q (w 0x17b40eb86350c1e 0xd141a482390412 0x185c32e837906f6 0x99430e88d70d2a) (w 0x37ec1938b71041e 0x8ac451884d0f66 0x1d7c09b81770952 0x24c6b9404d8b82)) (q (w 0x2dc44a8804c81ab 0x1d7c26688b701aa 0x1362e088bf09de 0x58e049849716e9) (w 0x75e17580e513e9 0xde41d583450ba1 0x229445f84a9019a 0x1574530444b909e)))))) (q (q (q (q (q (w 0xc522e8ca7d14a2 0x1e1445b81a118ca 0x12dc46b8dff1aba 0x261432e86630aba) (w 0x358c066844b0756 0x144420f88790ba2 0x213c4528dfb1082 0x124a066cd73117e)) (q (w 0x37fc25988bd0906 0xc563ec88b7096a 0x12a43af813704bd 0x6746b181a91802) (w 0x2224115808b036a 0x1ba12fc1b30e22 0x29c2b283e507ce 0x228c3d98c65131e))) (q (q (w 0x191430587111af2 0x98c48186c90cba 0x1b4206406f96ea 0x1c4445187b316ea) (w 0x145c1f187d918ca 0x6741e143e59ae6 0x1b4c49c808b083f 0x358c1f285550aca)) (q (w 0x22dc63284ef0ebe 0x332225c8bf0366 0x10142e840cd862a 0x3346b18a7d14a2) (w 0x22946fd85110116 0x1a0218ac8bf109e 0x30041e181370ce2 0x22240db8c650346)))) (q (q (q (w 0x22dc6b981630ebe 0x4dc026896e880b 0x240c17b8434809b 0x1fda037c26300de) (w 0x61c4788ab7077e 0x176c2b2833f0da6 0x1bc11583e50aaa 0x1343c281a118ca)) (q (w 0x22dc2028d630952 0x22246fd8d7302c6 0x1320b1c8bf0ebe 0x1d7c254888901aa) (w 0x22fc066851109de 0x6740b18dfe809b 0x1444277804d0f0a 0x1366b188bf019a))) (q (q (w 0xb8c17d85b71179 0x159436988f11296 0x1bc11583e50aaa 0x2dd46b984a91112) (w 0x1cec12f844a819b 0x1d7c21383d9019a 0x13bc27388410d42 0x12a445f884f114a)) (q (w 0x13420988b71ac6 0x6a449c841e84bf 0x18342aa85650da6 0x22fc0d9871116ea) (w 0x35cc20988b70952 0xd8c201833e85ef 0x1bc066822b0ebe 0xf5c1ec842916ea))))) (q (q (q (q (w 0x22fc4448d271bf6 0x1be6b984130952 0x2dd4216855d0c19 0x104c45b88bf0e22) (w 0x1a1401240cd9ae6 0x21343d98093041e 0x1bc06684971146 0x349c6b982f71bfe)) (q (w 0x97c20988b70952 0x9b2012cd63009a 0x25bc321822b0cb2 0xf0c04181370c42) (w 0x1d7c1ad88891802 0x22fc6fd8a7d09de 0x68c0db871104ea 0x1be0db8024809b))) (q (q (w 0x6546ff81630629 0x24e40c08785036a 0x159427586d30992 0x9d46b98c6516ea) (w 0x22242aa806f0e22 0x22dc0268025116e 0x143c53e404d804a 0x13445f8dfb004a)) (q (w 0x6bc30d83c280df 0x68c38882750aca 0x104c0378555036e 0x1f6401288b7009a) (w 0x1361768a2e804b 0x178a037cb7504c5 0x2bb42aa86a3133e 0x1d7c26a8d731b0e)))) (q (q (q (w 0x225444488bf0326 0x1e1404584a9004a 0x33645b8dfb0466 0xd140838559117d) (w 0x1a744788a0106f2 0x12a401288950d46 0x22520b1c8b70116 0x97e45b8025020e)) (q (w 0x9b61b1814f067d 0x58c17bc25f0a0d 0x334136875f09aa 0x222445f8dfb0f0a) (w 0x22da066c025112a 0x22da0b1c5550aca 0x12b42f14315820e 0x1b4c283816309aa))) (q (q (w 0x222445f8dfb0d46 0x9444a808b0952 0x35410743c384be 0x22c25480cd0786) (w 0x336451884d0f66 0x6040bf8077044d 0x6ac6008dff0e22 0x13543af8195034e)) (q (w 0x141c28484c309a2 0x1ecc0b186d11312 0x225444488a3109a 0x3346b18a7d004a) (w 0x22540838dfb117e 0x159203bc8b7004a 0x1dc3108a01020e 0x29f42aa8025112a)))))))) (q (q (q (q (q (w 0x22fc0668d63116e 0xcac3af40779bf6 0x241c48584d5084a 0x10ac60388bd0932) (w 0xb8c18782bf1bfe 0x160c03b82690706 0xd6c52887dd116e 0x22fc6fd80cd1ac6)) (q (w 0x1de01288951112 0x1c4437c819f0f09 0x22dc0b582750ebe 0x9a41ad83831422) (w 0x10ac6038bf6819b 0x8c41878dff019a 0xe0c02987f709fa 0x22c2548d6306b6))) (q (q (w 0x97c28386a31272 0x222445f8dfb04d2 0x1dc2668025112a 0x1a745008162819b) (w 0x301c2838bc302c7 0x225445f8dfb04be 0x33403b84cd004a 0x58c283430f83c2)) (q (w 0x1dc2668025112a 0xfbc49f4163819a 0x1d7c27b8349069a 0x1e1467f819306f2) (w 0x35cc3268d870832 0x349c2ef8463116e 0x222445187b3117e 0x1dc2668025112a)))) (q (q (q (w 0x37ec119808b019a 0x358c0c9c549040e 0x8d439d430f861e 0xdf467f82fb0bfe) (w 0x9444a884f117e 0x41c45e8371019a 0x8cc0458025112a 0x345415d88b71bf6)) (q (w 0x22fc2a48c050bbe 0x37ec118830f191e 0x58c68a4107914a 0x41c6b1838304be) (w 0x229445f830f191e 0xbda083cdfb0462 0x8d61bc86651312 0x41c1a2835b1ac6))) (q (q (w 0x3342668025112a 0x41e6fd88bf00ee 0x9444a83450469 0x8d60668077099a) (w 0x159c123821106a5 0xab40b088b70aca 0x118c1bc837b09ee 0x177c4788a0107f6)) (q (w 0x58c351869d0a2e 0x349c11a825f0a0e 0x1ecc6fd8327117e 0x133401288951146) (w 0x8d608380cd00ee 0xd6c1c1805309f9 0x22c08382351ac6 0x9444a88bf1bf6))))) (q (q (q (w 0x29418a8162820f 0xd6c0128895119e 0x58e6fd8d63117e 0x22540b180530fb1) (w 0x1ba0b1cd63004a 0x1c4457d86a30bfa 0x229464788b70502 0x41c0668077099a)) (q (w 0x58c04582310456 0x358c01288951bf6 0xbc424c890680df 0x160c45e81b11bfe) (w 0x1dc2668ca1180a 0x22c02987f7117e 0x358c01288951bf6 0x41c142854900de))) (w 0x7846fd81630462 0x6f80de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,1026919682631073927),(8,1026919682631073931),(10,98967590600794),(12,136351723864161),(14,14362787926),(15,1188999232510689289),(16,7464798320403150999799123879002129),(17,827042477460455760500823244872),(18,16242188402),(19,16644579511),(21,1368201),(25,118761685377159),(26,68915671629080378624761991),(31,18777373921602618687869157904683769870),(32,1121529912039489715),(35,37887399687702333822171507468845301900),(37,1139544859096866925),(38,4464404830053416173606),(41,106115153797167),(49,1094478076094898315),(50,16309264599),(52,1139516820879220912),(53,68915671624570731549229206),(54,455997149047937053395895111328681188007950),(55,16241279040),(56,911230263721065209849025265681),(57,3209985700644520189966),(59,16242147442),(61,5030592226601097161536542526013470),(64,100953275899579284265820174),(69,46),(72,16376553667),(74,7627097208897392872371151748735037),(79,1117015867252408409),(80,1026919683100868776),(82,1139540460647653546),(85,45199106610914672441202857689368068102),(89,9335169527061367193785),(91,155185875094005305429377127046689518272535),(92,282270278373146871828672757766),(93,134700644655253),(102,16241279025),(104,963870386419859479),(105,31131869222130632009891854),(106,133044061331471),(108,995394484165582994),(117,55497297287835200326191574136708972610),(122,842260551761551502),(124,7932973744041330139274),(125,716156463526002778),(129,23878351220449002249248790),(131,16241786994),(141,9297807599670978273295),(142,64684246675837116960096270),(143,616567892599432052358900023449),(144,36574175471417387584520209),(146,6973549339143292837902),(152,64684246675850311099629582),(153,1012731670813146649329471389730),(154,1090000865887338634),(156,55009445458627964172443662),(157,9335174031210079281335),(158,684613669787197518),(159,34155069282441684479819793),(160,711654509138894875),(162,1002758937318736161087940681743),(164,8412728729037172129949),(166,1825580289944514897476308764278790),(173,1139547611231297705),(174,3383607),(175,65289927304997659861041304),(178,626471413319480407737203384498),(179,3166841946425577600608726120151796729356886022),(182,36574175471427285001297968),(186,47152571581492864467042329),(189,76473745663674068514472104),(201,8929070902424955142209),(221,133055940870240),(223,2398346971951317467174),(229,614076899472173896322188918918),(230,873792345753075846),(231,873796743799586950),(232,124804368777350),(234,2535581004225035443403865492676622),(235,2398324453952106733582),(236,873791246241448070),(237,864777994169081871),(238,4169256925423617753102),(243,80095025335184220712615965),(244,1292595219824869423),(245,1026919682631073959),(248,297137346941367964621597106216),(251,58034268863943252042268694),(252,1139547611231355057),(253,10847144912192706764806),(255,100066833784966),(256,12215189671),(257,133605763907630),(258,12215181446),(261,31435871780638147534438414),(263,8782530966338704686193726175043598),(265,121510397894811),(268,93698687838172068329078806),(270,13577668429443907780662),(273,1288072926217814033),(274,136905573990569),(275,123314123386405014953541657),(278,1342104577746755594),(279,76472970648196653763518603),(287,1121502422705299632),(288,25942769225122153660684405521167855167062856146970),(289,31132754692872166214721561),(290,118209782136979),(301,614064203131328508985445318712),(310,1139513521471742109),(315,34155991682691367767949329),(316,1441187618577784849),(317,58033752472213224987942950),(323,12886352016),(324,299615645646426766220475121711),(327,11289920815357093109778),(334,6825804271210400849968),(336,299605367821352953635127107606),(337,1089971177462849682),(338,968376736571383955),(340,1855545175393804336),(343,1013428126947156118),(344,827009236169709322316370542671),(345,23878351220449002249248793),(347,12322785372643577421855),(353,136904768463029),(354,968361341193633816),(386,435611610104977910638485384727580027248684),(399,1116998273120780440),(401,74960522106096258035064984),(404,4169319980767008645151),(419,36572920876629999223037977),(421,123617277192009961460531234),(423,1139544310817661106),(425,2515266397298923014271456770277404),(436,10588940058398791647246),(452,188022327369750),(454,14497276099),(458,41210408780411560557722944942106730510),(459,14942313105852063088706),(460,1771099123350428106766),(462,1771099123350428106769),(474,111225639980535815757750289),(475,297137347494716231541116469282),(476,12027736550504451858438),(478,13423403142),(479,130872972157190267312922638),(485,15034097808),(486,123314123386405015691821122),(489,102816283877515),(490,7416487435123968778406),(495,1445717609303179343),(500,1486237360156401674),(501,12322934001327489499150),(502,14832722058),(506,16912924726),(507,124528694463666546408955960),(508,14027415690),(510,76473265980763713637466300),(511,16912728094),(512,133052987965608),(515,614091405364353001480388354113),(520,12322780866295170981919),(528,76171514204247570341306537),(531,8412728724089973784721),(535,4169401058206027399182),(536,13577348635934797389872),(539,12483428368),(540,76473524118078357757075626),(541,12618090908758831652886),(542,1089975025887764626),(543,1134992873239355453),(546,117661972979858),(547,133055135768722),(548,864776896872423488),(551,1089989317391171718),(552,138550679658550),(554,842273745699758214),(555,113648177448552962854420534),(557,102264380407942),(559,1585335794821455960),(562,869297543829495962),(563,133052316360779),(565,842259452384034928),(570,101167352135857),(574,307044495029234019142147137554),(578,833266547921461360),(580,4464503917490280275982),(590,9187505488733838868674),(591,8412692696941886718105),(599,11142342353119804121105),(604,139104932790485),(605,1860102650487037974),(610,15680196381248863199246),(621,138553498763357),(622,123315045737123898500644930),(623,123314123386407213708361757),(626,14027382918),(628,15680277460337350688838),(630,1094477526070108243),(632,64986662715332832934453383),(634,824258249557745814),(636,1022419930287661190),(637,157235464626198),(638,8929070911222122463402),(640,7084369463005371957271),(645,299615645461932318729022152721),(650,23757471843),(651,133056746307754),(652,1116998272919207993),(655,206716307021912),(657,16711983320),(658,117660629655616),(661,7261706826296608980219839304622159),(663,1116998272918601785),(667,554655172754491305912271749167),(669,76171477315281164759916679),(670,13282196222757367775272),(671,891425031574052344718489354278),(673,15638003880),(675,1094477526070378630),(680,12618117929806504124441),(685,13577312604387119996945),(688,2398346976348290105366),(693,100949475365900790123339790),(700,436896997912944662),(706,1139513522008703133),(707,2398328957551734112270),(709,75264598415574913496293576),(710,10551893424772149927961),(713,12886384817),(716,529893348768754918404078821418),(717,9664471121),(718,623997043402050974995499638963),(719,11142545068429752524842),(721,124523824041332732282282032),(727,34155069282441685553725471),(728,5718783429814847266838),(729,76472970675220451356410024),(730,8966135550998989988018),(733,648575526986178598),(739,34154552728566677006180377),(741,31132238202052500923998222),(742,4612231005115496538168),(745,968374535333167216),(747,76473598085222827482857652),(748,9150449853946866901047),(755,102262097829915),(756,4464580488031405129753),(757,14647012050793696149510),(759,2312442300355490579888528234397714),(760,14942159955973048975366),(761,15089733908562725388294),(762,15089887040847405711394),(763,3449143),(764,34156139337725794375401519),(765,235851754471504),(766,3547439),(767,792356587472548405811358867503),(768,73146911988711186133827723),(769,3350793),(770,11142342363015744405542),(771,1089933789570539601),(772,3481873),(776,3449113),(777,3547417),(778,1292558934397468686),(779,3416349),(780,2398346971950243594254),(785,3514655),(786,436899197472727065),(787,14647165183078376472610),(788,8966081488009433268358),(789,13097638680886774136866),(790,3187015),(791,1013416029231235096),(793,8265105217604838694970),(795,3219755),(798,100062068351030),(799,2629935),(800,74055635544820856545615919),(801,3481903),(803,34155991687194967395319822),(805,18777373921610477701906416211834716191),(806,8928661031422920089631),(807,2892087),(808,16624574905800796888285198),(811,3547447),(812,7490224873471770607772),(813,9335151504965538259138),(819,4169432579004432842800),(820,3252579),(821,9187505488733100589209),(822,14647165200672710262850),(823,7932942212247137140871),(825,3252585),(827,3187019),(829,7121262966551994310710),(830,106115422855322),(832,2951834876848101343246),(833,3514703),(837,1523837),(840,3383643),(843,80273610948710),(847,1099011914909532372),(850,819734300173066256),(851,80273610948720),(854,31435871780665638680985638),(855,2941263),(860,58639839069354975732777094),(861,968376736503980166),(866,34155733486843122430730269),(867,4169432579004432842769),(870,837768498281513018),(871,71633319433196003417063471),(875,9335173998771600531624),(876,1013416029634027535),(879,500916249596007452038377671161135122415682),(880,9334921798841869369497),(890,279805884750227058823260405774),(891,1094477526137757864),(910,684627416971264024),(930,1094493471136538771),(935,3209985700644520189978),(948,6973639411135840378894),(953,963853890657984601),(959,111225640025577860217970735),(965,56523849801464234482458638),(966,123160135016604),(968,819735405792378934),(970,11437801047360073637938),(972,864771402066083904),(973,2914918868503522131982),(975,80273610948686),(979,80273610948698),(982,846779546229530781),(984,1022417731398590602),(988,15680241428789941633041),(990,1135006073687965820),(992,139104597057709),(993,11437814539463432650783),(1001,1121530462131069129),(1002,76473745663669672883962008),(1003,842260551895662704),(1005,972895731106586825),(1006,139102986395821),(1026,79171682705455),(1052,963850593868234838),(1056,9335079445721964413122),(1057,14564352151),(1072,98967590600782),(1095,708176662587380121594640662619),(1104,4169432579004432842799),(1119,2064626),(1121,1008885488952279089),(1123,105562780344367),(1124,12322934001327489499206),(1126,1139547609687875765),(1127,8929070911221921120426),(1129,3383655),(1130,2941249),(1131,3383583),(1134,4169450602750334599185),(1136,1117015860474355808),(1137,1117015863091576921),(1138,5608355196092069716057),(1139,3088695),(1140,1117015863091658841),(1141,86867928817694),(1142,770202407363797126),(1143,103366643605651),(1144,3547457),(1145,197366699720752),(1146,2941215),(1148,3449209),(1149,36574175471422335386845231),(1150,1445722008624889912),(1151,103366643654795),(1152,3579082729848245289008),(1153,3383599),(1155,4464634536726975152184),(1156,1042418959786412277015595376678),(1157,4464634536726706651192),(1158,13872496542763753201752),(1159,3579082729845963309078),(1160,34155733486838173420216342),(1161,34155733468823774910734358),(1162,16644522104),(1163,12483543070),(1164,3023183),(1165,76171477315281164759933111),(1166,130304007536784),(1167,36573843430029008950460454),(1169,1523824),(1170,1523814),(1171,1134975278972657679),(1172,711647912471961630),(1173,1139547611231617208),(1175,4464634531777360625712),(1177,3579064711049407315990),(1178,58035154667948959380922390),(1179,3579082724901046706193),(1180,3547423),(1181,238046348001294),(1182,37480722217142522764345388),(1183,307042076661049923723839471650),(1184,11142297321521979711530),(1185,1094477526137757846),(1187,10552384389707555135502),(1188,1094478076094898346),(1189,1441214007528063023),(1190,85769423954013),(1193,1094478076094701715),(1194,15033909344),(1196,917563),(1197,11807033199947460124720),(1198,1585329197751664657),(1199,8412683683695116361863),(1200,1288079525166702606),(1201,8965991420966902775942),(1202,968374535870169230),(1203,11437526296992653131814),(1205,118211527385238),(1206,4464634540573453680696),(1207,1771099123350428139534),(1208,1288059732078305294),(1209,9664208945),(1210,139104596893867),(1211,7932973748439779303562),(1212,100063074705447),(1214,1771099121151404851214),(1215,1121523864993988761),(1216,1139547611231568050),(1217,2398346971950243561486),(1218,626472622208469602207538938050),(1220,3514721),(1222,3481935),(1224,819690869598052391),(1227,1134987379708313724),(1228,1364652816010543183),(1230,4464634531777360658488),(1232,11843201539279130247199),(1233,2398324453952576495638),(1234,1292563332980850710),(1236,16980418780),(1237,3449175),(1238,1121514516997619865),(1239,3247018808627060531226),(1240,3383639),(1241,136905573990600),(1242,1292595222442278960),(1243,10588822942266880737311),(1244,279803768724178326555627741209),(1245,9150593984536427307062),(1246,3579064714900986707990),(1248,9187573042176412975271),(1249,9150593972441799458873),(1250,7121285487298574753916),(1251,14315123807345938333762),(1253,16980418748),(1254,869297544769192109),(1255,133606032556210),(1256,1139516821147631770),(1257,6510297169),(1258,1589797059895279630),(1259,7932924192900087103622),(1260,842260551895662682),(1261,14430003350),(1263,2398346971951317434382),(1264,3383631),(1266,1139547611231748312),(1267,2744607),(1268,111225640025575109828288529),(1269,3247018808625449869326),(1270,1612416766616059942),(1271,12416630951),(1272,837755299443515453),(1273,13208413754460270542886),(1274,2398328957551734079502),(1276,1116971880478531599),(1277,11275657350),(1278,16711983288),(1280,3481969),(1281,1121523865061089449),(1282,1441187618644942865),(1283,1117027414004408500),(1284,49481714622503),(1285,100061598310439),(1286,103366642786347),(1288,102816753819802),(1290,1139547611231699126),(1291,6899798441129872670736),(1292,13872496542762679066649),(1293,85221748457502),(1295,2398346971951317467150),(1296,175934544551992),(1299,13872496542762075086873),(1300,13208332681418425950255),(1304,11806461178466844139537),(1305,111225640025575111036100625),(1310,7084261359569871495198),(1312,34154552728568326877552662),(1313,3210026235790281293849),(1314,1139547061408506029),(1315,819741997224288271),(1316,2064486),(1317,102816753819818),(1318,108208048306936699987705926),(1319,8264825944947636494359),(1320,1139544860908855483),(1321,1094475876803010707),(1322,105565532856492),(1325,3449191),(1329,8412728726839155589314),(1330,9187505493132019597506),(1331,1116998273120706712),(1333,13872496542762007986201),(1334,136903694032953),(1338,100617260548230),(1339,15938405764483546472462),(1340,100616656593031),(1342,1139540462862344379),(1343,1094477526070509718),(1344,1094477526070542490),(1345,103366643826861),(1346,869297544030929050),(1347,139104060383445),(1348,1094477526070386835),(1349,9039899997201130422428),(1351,1585320401323089945),(1353,118211594494102),(1354,819734300642762767),(1355,106397794988027802357981198),(1357,3247018815222519644182),(1359,1094498968359362743),(1361,2066283061724846407694),(1362,1441220604597829661),(1364,2515308503280075497729613917339700),(1367,3579064711049407315982),(1370,846779545692659851),(1371,11806425149669825175577),(1372,4464580493531446706232),(1373,36574175471427284195876889),(1376,13577312604388730871887),(1377,1094477526070411403),(1378,1585333595798102089),(1380,11879637126),(1381,1094478076094898349),(1384,1094478076094898330),(1386,12987642858153393791056),(1387,1121529911972421813),(1388,1585333595798167632),(1389,1288077325875011598),(1391,13208413754460270772294),(1395,4612122915974116999197),(1396,65289927304997658451706002),(1397,972895731106513090),(1398,1585329197751697487),(1400,76473561164708137047490754),(1401,9187577552375861928136),(1402,1121520017039089872),(1404,101167352135848),(1405,1585329197751697425),(1406,1139547611231781084),(1407,1288077325875011610),(1408,1589832797848731696),(1409,130307229155533),(1410,11437373169657520209951),(1411,4169432588351825109009),(1413,13577348635934461657136),(1414,1139547609419415733),(1415,1139544860908806301),(1417,911200341774156197037389709401),(1418,2028466291749552967052931537059858),(1419,2066283061724846432270),(1421,166582521888848),(1423,9335079443521531822237),(1426,1139544311153000629),(1428,9298280542513306992820),(1429,1139544311555875029),(1430,972895730301067417),(1433,118207567044679),(1435,4464548965583463874585),(1436,194076217974844),(1439,1441220608087564344),(1440,1139516821147566234),(1443,4169432588351825379376),(1444,9039999100583060857002),(1445,7626800096939443895885715120914528),(1449,247605539200120032794440384522),(1450,12483739702),(1453,102266796220470),(1457,86867257647134),(1458,119311374639250),(1459,1094478076094881962),(1460,34155733468823776722804767),(1461,1094478076094660755),(1463,103366643761299),(1464,1288079523287638030),(1467,455617246982524238070261473294),(1468,1103514961828012178),(1469,1950085030084952078),(1470,2398346975799809351702),(1472,118211594076303),(1473,118211594076294),(1478,7932942225441410891910),(1479,9298280542510085734567),(1480,73148719796667401670738076),(1481,9335151502765642449052),(1483,15369437304),(1484,11031603344631304355874),(1487,1445686270402904102),(1493,9187505488733570433170),(1494,7158165463547197513866),(1495,1008906378531954727),(1498,711647911263723535),(1499,86871082655759),(1500,16913006656),(1501,15033409632),(1502,16913268832),(1504,2064462),(1505,9335169527061367193780),(1507,13577312602188029493265),(1508,2064496),(1509,12885925952),(1510,31133086873890274500878350),(1511,12617969311018801094687),(1513,1135013221251162159),(1517,76473487157030168680571050),(1518,121510397894802),(1519,1116976276981891161),(1520,36574175471427282584936465),(1522,1094492917018550406),(1523,869296993334673424),(1524,846779545692659855),(1526,1139547611231781052),(1527,6715263404610951700495),(1528,1139513522210095274),(1532,13356040359),(1533,136905573728423),(1534,7158160953350030549130),(1535,1139516821147680944),(1536,16241639454),(1537,1094477526070452363),(1538,1139547610761617589),(1539,9335174003719671251113),(1540,1121514518809747640),(1541,255041945181199821217651351566),(1542,869298094525046962),(1543,70124486651089690659840030),(1544,9187347846252058771629),(1546,9150404799260976144438),(1548,1117015867252736089),(1549,963853889651286094),(1550,5829855740962542395422),(1555,1914087023150120998),(1556,8929061902373466046630),(1557,123709823844433),(1560,238046347968526),(1561,1008925627905581208),(1562,27203635184230221125869578),(1563,616567892451844588970341572791),(1564,108202698242195238399959087),(1565,8929061902373466046632),(1568,101167351849095),(1571,869281595943796752),(1573,1135043453861634153),(1574,869292046405664927),(1575,1008885488952279121),(1577,702640713217318928),(1578,6715326496793754263686),(1580,968375087236792473),(1582,1094477526137757873),(1583,124806650757288),(1584,8412557571359201657000),(1585,9335174031210079256727),(1587,9150548930945954291766),(1588,13872496542763753201720),(1590,68915893003520062491336849),(1591,1094477526137757831),(1592,1094498966681591986),(1594,1139547609755197624),(1595,75263934283211826116313222),(1596,846779546565165203),(1597,711647909250457630),(1601,13208413754460270772262),(1603,1121521114201645228),(1605,1013397337533513744),(1607,1026919682631098536),(1609,100060793004071),(1610,1616818657659502606),(1611,85765866643483),(1613,76471679376112044857458838),(1614,1139547611231748280),(1615,1139516821147631786),(1616,1139544861982597307),(1617,8560262142083443261511),(1618,963853886832238615),(1624,1116992771199459367),(1625,11437373169657520111647),(1626,36574175493948579860906031),(1628,36574175471422335386771481),(1629,41210611658967890494102125845338923055),(1631,1441214007528095791),(1632,3210026233041032364057),(1634,2398346975798534291481),(1635,1121502422369714342),(1636,1008859096243494927),(1637,2914801762269296582678),(1638,1288072927291629590),(1641,2398328957001978265617),(1644,14362820694),(1648,15975425339125202829350),(1656,1121530462734844057),(1658,13577312602188029632529),(1659,1094498968627724434),(1661,1121529912375124149),(1664,139102986346675),(1665,13577312604388260708369),(1666,1139547611231649980),(1667,36574175471427284128694297),(1671,122406174417886809864421391),(1674,139104060121269),(1676,97025631923314147165863953),(1678,626472924476817976968210743453),(1680,11142189240628413808657),(1681,1441218405574606903),(1682,16913465464),(1683,1982589),(1684,1135043453593067613),(1686,80273610948733),(1687,16912613392),(1691,76169411027718040785748122),(1692,1734183115005848895502),(1693,6308998163283954548750),(1696,1771099121151404851217),(1697,176473696845838),(1699,108202661326189092844003375),(1701,9150233632238566301712),(1704,1116946039942357079),(1707,75264635291046463315312792),(1708,16912678936),(1710,10551929466763308425241),(1711,138554706690072),(1712,1139547609419391129),(1713,16241918016),(1714,68915413320611903885770907),(1718,136126905203972540194504757103782497804303),(1719,1445717610041507888),(1721,1982542),(1724,2914878330610391531537),(1726,96723215973965195295293487),(1727,626454483561325359927453483055),(1729,237501021880400),(1730,1661890391416995919),(1731,34156139337732942140547119),(1733,11807051200046479900719),(1734,711654513434574991),(1735,85769423413275),(1736,34155733486838174628380719),(1739,130576975463107039395962894),(1741,1139544308938367149),(1743,2064570),(1746,12886425664),(1749,963870381855465495),(1750,26296534905579585715617823),(1751,8412557571909225906344),(1752,86871888846983),(1756,8707655931444491026493),(1757,1139547611231264925),(1761,1121529912375025817),(1763,1116942189973676087),(1767,1026919682966642856),(1773,3579078221848289452046),(1776,130872049792955087795208206),(1778,12148154512),(1779,837756396002205711),(1780,79170072092719),(1782,74961665925842512922214550),(1787,626472924513693461712236642456),(1788,12483493912),(1789,1982650),(1791,16241590296),(1793,61578490273863),(1795,1139547611231355047),(1796,1116976276981882958),(1797,1585352838258368600),(1808,9298275989428407902297),(1809,9298122867041077305433),(1813,1585403418477600860),(1814,79170877382671),(1815,1360166258343272486),(1816,1523790),(1818,6789212565475876470904),(1820,5132066197314019215469570044534936),(1823,8965959893569615552647),(1824,31133086873890275574669337),(1830,9150593986187239162008)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2576098 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x13dc136864d1801 0x177c28b846307f6 0x37ec1b082310abe 0x9444a8889117e) (w 0x58e0458077099a 0x9444a864d1111 0x8d60458077099a 0xcfc46781571759)) (q (w 0x37ec0c982350f0a 0x85452a8593109e 0x1bc1b881630506 0x120c2dc4235820e) (w 0xd141b18a8b1202 0x225445f8dfb046a 0x33403b84cd004a 0x58c141822114aa))) (q (q (w 0x8d6083806f06e2 0x97e33286070bf5 0x101c00c81a51b61 0xbec0c9873b067e) (w 0xde41bd85ff068a 0xa0c11a88bd04be 0x22c45b828702c6 0x133401288951bf6)) (q (w 0xdc408380cd00ee 0xd84200402580de 0x1be45f8dfb06ba 0xb7a03bc0c51b19) (w 0x3943f58c610606 0xa8a066c8830732 0x21fc083c0531bca 0x27145ff81b50362)))) (q (q (q (w 0x73401780cd1bfe 0x942e0883d1a4e 0x8ac45f80790116 0x37fa0b1cdfb0466) (w 0x23bc47680cd0362 0x2d0411581630012 0x942e080770cfa 0x37ec1ad80790116)) (q (w 0x1faa066cc01117e 0xe6443f80e500a6 0x8ac0d38dff035e 0x22c01285c108ca) (w 0x291403541639bf6 0x220c27e83070606 0x37ec1ad80250b82 0x19042f0406b917e))) (q (q (w 0x3140d7816b10fe 0x170460080cd02c6 0xd6c03c808b004a 0x221a066c8bf1bf6) (w 0x240c4c486c900e2 0x21fc11582630c8a 0x6240d187091682 0x22c01285c1033e)) (q (w 0x22fc6fd835b00f2 0x221a066c0cd00e3 0x17040cf870904ea 0x4e20b1c08b004a) (w 0x1b842008dff0606 0x942e088bf1bf6 0x5ac03b413985c6 0x300409c867d0fba))))) (q (q (q (q (w 0x9a41c182b502c6 0xd6c03c828b019a 0x282a066c8bf1bf6 0x17044418c8f0606) (w 0x37ec118808b004a 0x28640db887e8273 0x2c5c13a856d0e12 0xc443f588871116)) (q (w 0x190c133813900d2 0x60430f862111f2 0x942e0838112de 0xcf4097822b0116) (w 0x1b846ff82e306b6 0x37ec45f8c9f0462 0x942e08a1b00f2 0x37ec45f835b067a))) (q (q (w 0x6244b78c008273 0x4bc09c8bff04d2 0x22c64f833d0456 0x22fc6fd835b00f2) (w 0xcfc0a980768273 0x2b403888ed0136 0x37ec1ad8bff04d2 0x4e40668031117e)) (q (w 0x85c16981fe80e3 0x4e4066803100e2 0x1e450481dc80e3 0x22c0388d630fd6) (w 0xb8c01285c1110e 0x145c1f685e28137 0x100411782310abe 0x170444188bf00de)))) (q (q (q (w 0x37ec04d82b5004a 0x221429a8666815b 0x2643848d73083a 0x358c13980250b82) (w 0x1592066c08b00e2 0xefc20e85550da6 0x25c03087090a2e 0x3340e5885b0466)) (q (w 0x1e4045883d04e6 0x222c6fd80711ac6 0xc2c44380250b82 0xb8c01285c1015a) (w 0x26c16a8dfb0532 0x8b411e877e815b 0x17c4318863b03f6 0x240c0c0826300aa))) (q (q (w 0x1b4c07180df11ae 0x7741df89f50cba 0x222c44382731296 0x1e9441d82070616) (w 0xfb2066c2c905c6 0xcfc2f1851700ba 0x1bc20082310abe 0xc9c45f8dff019a)) (q (w 0x1e404580250b82 0x37ec15a80711ac6 0x2b4600809b05aa 0x4bc6a1894a81bf) (w 0x1004118833f110e 0x300406f830900de 0xb8c15a809b015a 0x22c01285c11bf6)))))) (q (q (q (q (q (w 0x26e0388d6300f2 0x2b602e8c410f4d 0xcfc1a28b77110d 0x31040e640ad815a) (w 0x37e14c883d0466 0x37c03c80ad1801 0x1c46b1809b0532 0x37ec01285c10116)) (q (w 0x221c3dc8662815b 0xd14138855506f2 0x18419f87090a2e 0x1e9c42d89d9012e) (w 0x22c01285c11bf6 0x2b462080711ac6 0x17046fd829901be 0x2fa2030c09b004a))) (q (q (w 0x257443f4097887a 0x2b60d281a90e12 0x120c0568077067d 0x83c6ff86a3025a) (w 0x20ec4408dfb03ae 0x1fac04d80790f4a 0x10f460080250b82 0xbc03082a30572)) (q (w 0x1c46b182730052 0xbac58b40778116 0x1e9c02e833e815b 0x17044438dfb00ee) (w 0x1de030843d004a 0x1dc004800f0145 0x57450482ca80ef 0x222c17683770cba)))) (q (q (q (w 0x1fac1458d630116 0x942e0807100c2 0x37e6fd8b6f068a 0x38e2408c090779) (w 0x290c6ff81990139 0xd1406f80e310da 0x3c06480c116de 0xa2c0388d630012)) (q (w 0x170403087eb0136 0x25c6fd8077004a 0x3e0308dfb00ee 0x21fc3848a09007d) (w 0x37fc172819d0332 0x240c32e8ab71296 0x20ec440827304c6 0x358c03c808b0f4a))) (q (q (w 0x3c11580610fd6 0x221c01285c100e2 0x28a01fc0250b82 0x37ec00782330012) (w 0x371c4a54077807e 0x240c6d5865d0956 0x4b413982630732 0xae40178029110e)) (q (w 0x37fc03b82a3039a 0x8cc01f8c01015a 0x1843f5800f0456 0x20f46fd828b0136) (w 0x1e404580250b82 0x25ba007c0711ac6 0x1e2c19d812f0456 0x3c03c8dfb0053))))) (q (q (q (q (w 0x1c46b182731802 0x4bc3c5402f8116 0x32fc32e88d70302 0x37ec139802f068a) (w 0x1c46b180790116 0x17044438c01001e 0x7a40c0402f804a 0x1e2c014812f068a)) (q (w 0x9c43c5403f84e6 0x22c0aa81990e12 0xf140f3801e80c3 0x103c05485070a12) (w 0x2784304898904ca 0x197433186651206 0xb643f5401f8836 0x9c40c4878a80ef))) (q (q (w 0x1843d380990e12 0x37ec00783d300f2 0x22c01285c1005e 0x1eb2030c0711ac6) (w 0xbac03b409786c6 0x240c32e837b05c6 0x8ac018827104c6 0xcec4ec8a17031a)) (q (w 0x159203bc079067a 0x35cc20e840d08ce 0x285c19b89e11402 0x32fc3c5865d0cc6) (w 0x1dc1a2888704e6 0x3c01780611bfe 0x37ec03c80711ac6 0x3e04580250b82)))) (q (q (q (w 0x15c1f8823b1869 0x221a017c40d014e 0x59c6b9802f083a 0x198c4f086170c12) (w 0xde450f865d0cbe 0x20ec440832704e2 0x1d541a2808b0f4a 0x4bc037820706c6)) (q (w 0x358c6ff89d90036 0x22fc01285c106b6 0x1594443402f9bf6 0x10341f185170aaa) (w 0x21fa030c0250b82 0x221c038c4190342 0x27845008d7300c2 0xd141bc865d0cc6))) (q (q (w 0x22fc1ad8d63066e 0x942e0802f0e12 0x9cc443402f9bf6 0x35cc0388e2c80c3) (w 0xecc240886c80e3 0x111c2058187075a 0x4d41f183a51ae6 0x5542b285550a2e)) (q (w 0x198c500865d13c2 0x22c0308379110e 0x22fc1ad8d63068a 0x17044428dfb066e) (w 0x17040384077804a 0x221c03b808b004a 0xd6c6b18061005e 0x942e0808b1bf6))))))) (q (q (q (q (q (q (w 0x1094443402f917e 0x92430180aa80e3 0x159c1e4893d09be 0x141c22688870aca) (w 0x18244c480710a12 0xde433186651402 0x67443f81990e12 0x6c030802f0232)) (q (w 0x20ec4408d2713b2 0xd8c3aa83450116 0xd6c6b180250b82 0x1bc10388bf1bf6) (w 0xbe07d818e8037 0x20f40c78bfd1415 0x9cc11581bf0b82 0xf4c00d8343110e))) (q (q (w 0x3c04580250b82 0x37ec1ad8d63068a 0x15bc526401b917e 0x120c24784711116) (w 0x22146b9843b0766 0x259401285c110da 0x374060843d05aa 0x26c419a800f031e)) (q (w 0x37fc1bc865d11a6 0x22c00d8061068a 0xd6c6b180250b82 0x1802030c8bf1bf6) (w 0xbc07a818f01fa 0x170400d833500c2 0x6e6fd800f004a 0x360a030c2331569)))) (q (q (q (w 0x9c4043841b077e 0x358c0ce887f1ae6 0x1c2404580fb0336 0x942e080610332) (w 0x16ea038cdfb0036 0x16dc16f853303da 0x7c5024077861a 0x13c46b98e2d05c6)) (q (w 0x1dc445848b10da 0x20ec44080710906 0xbc0a787550232 0x358c138819d10fe) (w 0x1c2404580fb0336 0x6c03087a70332 0x17046fd800f01ea 0x11fc4364071804a))) (q (q (w 0x4b4445802d0916 0x222a03bc4831ac2 0x15544788c051462 0x9c44ae88dd0d46) (w 0x13f415c888700ee 0xcec03887eb0546 0x358c0ce887f117e 0x1c2404580fb0336)) (q (w 0x6c03087a70332 0x17046fd800f01ea 0x122c4364071804a 0xb4223888b08f2) (w 0xb1c09685970b2a 0x35c5c9402d8906 0xb643f802d0176 0x4b405d80d90bc1))))) (q (q (q (q (w 0x22fc01684010086 0xb624180250b82 0xb8c5028d19110d 0x9c401285c1117e) (w 0x38b413140438116 0x137a03bc65d1206 0x262428285090846 0x17d444283050c8a)) (q (w 0xde413c82e5069a 0x20ec440807706f6 0x1de38482710f4a 0xc9c03b80430059) (w 0x67443f814f0eaa 0x22c07d819b1ac6 0x3d43d381990e12 0x1c419c82310456))) (q (q (w 0x37ec00d8061005e 0xb601285c1001e 0xb7418482ff0029 0x8c419c802d0fd6) (w 0x170401780fb00e2 0x6c030800f004a 0x8c46d7400f9bf6 0x942e088831bf6)) (q (w 0xb640fe89d8805b 0x7f45d6402f867a 0xbc19c86b90087 0x170441e8bfd005a) (w 0x37ec00d8061004a 0x1e9c41e8042805b 0x942e0802d18f2 0xbe6fd801b00c2)))) (q (q (q (w 0x145c09a83fb0fb9 0xbc00a80438abe 0x22fc016833b0522 0x6c03080250b82) (w 0x2e7c55b402d9bf6 0x31345ff402f85d6 0x358c504802e80e3 0x7840f2888700e2)) (q (w 0x22fc19d88cf0516 0x37fc00d8dfb0116 0x170401687eb001e 0x18fc302402f804a) (w 0x26647174077956e 0x358c0d1819f10fe 0x178c6b984cd00ee 0xbc115800f1bfe))) (q (q (w 0xb43f5808b03ea 0x170445f801b110e 0x1b24681409b804a 0xa0413087091206) (w 0x2ffc038887f04d2 0x155403b8d630346 0x22140fa88870136 0x3c6ff808b117e)) (q (w 0x8c4115802d0fd6 0x37ec01285c1005e 0x358c6bf8d72805b 0x22c00d802d05c6) (w 0x942e08887117e 0x2f1c294840e805f 0x1c247168e2f083a 0x240c44388850342)))))) (q (q (q (q (q (w 0x198c500865d13c2 0xbc43f82e31296 0x22c6b1888704e6 0x35cc01285c1005a) (w 0xc5c12d888a805f 0x3c2c182bf0802 0x1c2420d802d05c6 0xbc0d1887f033e)) (q (w 0x3e6b980250b82 0x133413a8d850ac9 0x177c2f088870aaa 0x21fc384841b001e) (w 0x942e081a3033e 0x22fc017801b0116 0x3e6fd82311ae6 0xcec27e82d500d5))) (q (q (w 0xb400d8dfb00d7 0x243a007c00f005e 0x1524059401b97be 0x22fc1ad8401062e) (w 0x3452016cdfb0462 0xb645f802d0a92 0x22c07280d50731 0x9a4115800f1802)) (q (w 0x22fc6fd802d17fe 0x240c36483b4805f 0x21fc0418263110a 0x37fc0d881b50e12) (w 0x3c600808b005e 0xb45ff82690456 0x17043f588bf1bf6 0x3946ff402f804a)))) (q (q (q (w 0x1c242cc839d12fe 0x300404582210502 0x2ffc134822b001e 0x1fac45f8dfb005a) (w 0x942e0802f1116 0x6dc63a8b9280e3 0xa142ca88cd0356 0xbc4458071002a)) (q (w 0x2ffc11880250b82 0x22fc6fd835b005a 0xe7406e8c9a805f 0x14c43f81b70e12) (w 0xb45ff8269005e 0x942e0822b0462 0x37ec0078c010116 0x10746b9402d917e))) (q (q (w 0x145c2aa88870aca 0x3c01285c10cb2 0x37ec45f835b005a 0xbc49d86d2805f) (w 0xd6c016833f025e 0x300404188bf1bf6 0x21fc0d7808b001e 0xcec0458269020e)) (q (w 0x22fc1ad802d16de 0x942e087091bf6 0xd6c016806a805f 0x6a035cdfb117e) (w 0x2e4c266845d161a 0x233c5bc80e51a02 0x31b443f8dff0fd6 0xbc0d581b70362))))) (q (q (q (q (w 0x2dbc097806b17fe 0xd6c016833b067e 0x170444188bf1bf6 0x6e0078c01004a) (w 0xa8a016c593119d 0x394520402f8b26 0x6cc22e8b9280d7 0x1ac6ff812d034a)) (q (w 0x22fc2f08887050e 0x300404580250b82 0x1c600d8d63001e 0x21fc6d589131ae5) (w 0x120c50381b312fe 0xa1c0358dff025a 0x17043f5808b110e 0x358c0078c01004a))) (q (q (w 0x88410f80710036 0x23bc14a80bd1b9e 0x1fac441828b005e 0x6c01680250b82) (w 0x354014402f9bf6 0x358c0078c010116 0x6c6fd802f04d2 0x6c016823114aa)) (q (w 0x28244ef40299bf6 0x1fac600808b0126 0x9a400780250b82 0x6c6b18029068a) (w 0x350438440299ae6 0x8a44bf80451b56 0x16c1f6402d8636 0x157c3ee825d0a2e)))) (q (q (q (w 0x157408f402f8462 0x1161898c050b2a 0x114037802f0801 0xa444385c71bfe) (w 0x22c0fa800f1802 0x20f43f5801b1ac6 0x22fc01285c11106 0x32546a3402f9bf6)) (q (w 0x15c46b981f50126 0x25fc4368dab05a2 0x171c6ff802f0636 0x3c600888704e6) (w 0x22c0fa801b1ac6 0xbe01285c10fd6 0x394022c2eb059d 0x14b461886b480b7))) (q (q (w 0x1ae0fa82d10ae2 0x36ac037c4ab08fd 0x35cc049806b01ba 0xbc299805b1bfe) (w 0x6c6b1800f1802 0x17043f5808b03ea 0x1bc6ff402f804a 0x300406e8dab01ca)) (q (w 0x942e087eb001e 0x22c6668d7280b7 0x1954311800f1802 0x221a017c05b005e) (w 0x6c6b1808b1296 0x57432e80250b82 0xbb404581f5059e 0x17043f5801b1ac6)))))))) (q (q (q (q (q (q (q (w 0x14d4443405b804a 0x12441f98d6c80d7 0x32d40ee8667092a 0x21fc443827311f6) (w 0x1e9441d8881055e 0x1ac0fa82ed01ba 0x16c6d580e51bfe 0x3004045802f1116)) (q (w 0x1fac00d8d63001e 0x170444280250b82 0x3544ef402f804a 0x22c0fa8273068a) (w 0x358c443800f1802 0x942e087eb0036 0x2f0c17686ce80b7 0x1ad44f6406f9116))) (q (q (w 0xe4107806f005a 0x7846b983bd0126 0x1e9441d8881117e 0x9cc01783ad0052) (w 0x22c0fa85c71bfe 0x358c443800f1802 0x221402d87eb0036 0x2f6a014c0250b82)) (q (w 0x27ca00ac0150462 0xbc1d682ed11e6 0x221c04581f504e6 0x17043f5801b1ac6) (w 0x15044bf402d804a 0x358400a80290636 0x37fc45f8dfb0956 0x300404581f50b8e)))) (q (q (q (w 0x6c6b18887001e 0x2214016888b0fd6 0x35ca00ac0250b82 0x7d400a8dab1996) (w 0x221c13987eb110a 0x6c6b180250b82 0x560078c010116 0x10ba014c1b30e11)) (q (w 0x221c6b983b30126 0x12ac43f886d110a 0x942e08483096e 0xb60078c010116) (w 0x83c017c6d30acd 0x35cc13980930832 0x220443f888700b7 0x942e087a51076))) (q (q (w 0x358c0078c010116 0xb42db85330036 0xa2037c015061a 0x9cc10786d3178e) (w 0x24c3d2883b1102 0x22c6b985b70a66 0x54186802d00de 0x3c600801b1ac6)) (q (w 0x170444380250b82 0x2f1c6b94029804a 0x14d4041820f0da6 0x22040d988850e12) (w 0x3c60087a51076 0x221c13980291116 0x6c6b180250b82 0x14d402d402d8116))))) (q (q (q (q (w 0x2204016887f110a 0x3c60087a51076 0x170444380291116 0x22c00d8d63004a) (w 0x8e41568b528053 0x25f44c189f50412 0x5840ac402d8732 0xab4024833f06a6)) (q (w 0x8ac10483450472 0x25f44c189f5005a 0xb7a016c3270732 0x10a02dc1fd019a) (w 0x1e9c02d8c610462 0x3744418327117e 0x24c01f8299005a 0x22c00d8d6304e6))) (q (q (w 0x37ec69388810f4a 0xa46ff800f1802 0x10e00a80250b82 0x21b40218007089d) (w 0xa6401680dd01ce 0x22046938093007e 0x5401285c10f4a 0x30040148dff1bf6)) (q (w 0x6c6b18273001e 0x17044438d730116 0xf6c2ce400f804a 0xa6c59485430742) (w 0xa6c00740158522 0x96463859e8037 0x21d444886250e6d 0x224a014c8850f02)))) (q (q (q (w 0x8cc5c8402d8ee6 0x22ec13988308087 0x33344f3841080b7 0x1c6049878080df) (w 0x1de2cd8c4f1125 0x26e0458bd31779 0x30a204ec29309e9 0x25f2051c21502b6)) (q (w 0x107420740a7976e 0x85c5088c8e8157 0x2ee076846e8167 0x25f43bd40bd891a) (w 0x30da060c8931186 0x21ac2c480c98cb6 0x20d42e185bf10ce 0x9c18389fd1006))) (q (q (w 0x336045805310ba 0x37a40d180a70ee9 0x68c63b40a790ba 0xa4417e847481ab) (w 0x14c42e40d780d2 0x108400a40d98116 0xc1c11f8c0d18ba 0x37e00d8cc6802b)) (q (w 0x29a071c01b0199 0x13fc07182dd01ba 0x3640db83070116 0x33401380df03da) (w 0xe401b8a7e814f 0xc60188e3e806f 0x9340598c5f139d 0xaf410b829b1502)))))) (q (q (q (q (q (w 0x7441c88a9e8167 0x252447780cd839a 0xb840598ad081b3 0x151a059c29b05ba) (w 0x2f02071c0091512 0x153c5258c5f1b36 0xa6c17082dd042e 0x16b423f8cf681cf)) (q (w 0xdc07183610a76 0x15f415f85270016 0xa6c17082dd042e 0xb8410b800b1596) (w 0xb742be82bf0a4e 0xd845e040f58536 0x39c07a854681f7 0x2a0460180cc81cf))) (q (q (w 0x3d40ab862881eb 0x38c14d810d0222 0x7dc04540f581ce 0x3d41a280dd014e) (w 0x332083c0e7025e 0x38c0838a811586 0x26742768550820f 0x21a432e848f1362)) (q (w 0x2164139830b06ea 0x207443087750e56 0x22c17180a710ca 0x40408982bd18de) (w 0x3ec07a810718de 0x16d2053c0e7068a 0x3d64a4829b0a9e 0x3ee192854f18e1)))) (q (q (q (w 0x18c06c811301e9 0x252a053c0e7014e 0x7945ed40e791fa 0x41e245890c81eb) (w 0x252a08fc093007d 0x122c282412d973e 0x4e6049820e826b 0xc2c0b0c01b05b5)) (q (w 0x18c06c416383fa 0x59e2c4857a81b3 0x196a0c4c0090d75 0x2422a418d874e) (w 0x79e1cf895e8327 0xff20f4c38d15d5 0xe842c541f79396 0x11e0f1804683f7))) (q (q (w 0x7a021c8ff0085 0x168400c401f810e 0x6361cd818c83c7 0x7ea0f3c3a303cd) (w 0xc0436b41fb8752 0x81e085824483ff 0x1862021c0610085 0x11f2104c08304e2)) (q (w 0xb3415584530162 0x3b41788a270246 0x1a3c32b8613091e 0x17a2058c9b10dba) (w 0x8d60fa822f8a6a 0x241a0b2c35b02c9 0xd7462f423b8916 0xda40c1424586c2))))) (q (q (q (q (w 0x93651e876a8493 0x96e26c84d7072d 0x16ca12ec3651649 0x28a12fc35b1396) (w 0x28e0f08027060e 0x2e5c71a81eb05b5 0x9e601383070b42 0x30a42c480910191)) (q (w 0x1a418385a1172e 0x21c38740c9804e 0x2bf40328d568507 0x30a42c48c630a8a) (w 0x49c013830705be 0xc1c16f8c291256 0x9e206fc02701be 0x9c608823f06aa))) (q (q (w 0x367c00a8026824f 0xb7407180d4802b 0x6c5c7821b1406 0xd5c1aa8127006a) (w 0x367c0b0801506fe 0x9c18385a1172e 0x356703800e802b 0x541838bff0192)) (q (w 0x7fc61d40c9804e 0x9c18381f90146 0x2d046d88ac88147 0x8540d185951b9e) (w 0x324051816117f6 0x6bc18385a1172e 0x6ea00ac027002a 0x22c06f80531c0e)))) (q (q (q (w 0xc1c5ff8069002a 0x1a60518053804e 0x29f428b804307d9 0x373c13c894904aa) (w 0x5841ad821501ae 0x16845cb805300d2 0x5404d8027060e 0x1cbc07287ea802b)) (q (w 0x1c8c17d8814804f 0x216c0a588028087 0xa7c2c040538eea 0x23845a540698886) (w 0x1e1a04dc893112e 0x17643ef40a3849a 0x20ac17688b88193 0x31a43c340d78fea))) (q (q (w 0x341c41540df8f02 0x2074414882f0e4a 0xbc45f041279046 0x1c643c186f30297) (w 0x1dec3c0876b0f0e 0x341412c8afc8377 0x10341f58c4e83ff 0x8fe1ea83bc8437)) (q (w 0x32e2126ccc90ef5 0x219439588691c12 0x134c435427990c6 0x1e0c04988648523) (w 0xa561788d068527 0x29240fa84511415 0xa46148885a8533 0x259c176815d07ed))))))) (q (q (q (q (q (q (w 0x103c35789f28547 0xae67018864855f 0x203215dcb5b0ff5 0x1ab2163c8830b8a) (w 0x120c64e82cd8a66 0x249428981f5062e 0x2d540458c5f1366 0x133400a8365142a)) (q (w 0x244163884110fe 0xb0a169c00f0b12 0xdb216ac1e10a86 0x2441638b1f05a6) (w 0xb4e00782d50b12 0x36944d984830d89 0x21fc3aa82d30f82 0x2c7c26685c5110e))) (q (q (w 0x162404882c71082 0x2ce428242d3801e 0x26cc2a18483193a 0x16240ef87c11b4a) (w 0x7d416642d9801e 0x327424189250a26 0x89450a8b550116 0xdb43668015062e)) (q (w 0xb54169880905b2 0x210458f84cd068a 0x3c2c48091058e 0x2e4c22e84b8859b) (w 0xb1c58f8841059a 0xb1e00785890122 0x3c18085451429 0x24ac166c22502f6)))) (q (q (q (w 0x2443c6855f14ca 0xe8c1cf800f0b12 0x3b439b42d3858e 0x3c1698bec85b3) (w 0xe8c1668d1c85a7 0x157c2c48091058e 0xb360078bed05a6 0xb3425385450d3d)) (q (w 0xe84007858917da 0x5cc1b642cd858e 0x3454007817b062e 0xdac27b41738bb6) (w 0xe841cf84b302e6 0x5ce16682c70746 0x194718852b19b1 0xddc32e88d3001e))) (q (q (w 0x5ec1b38da5124a 0x5cc4f282250a66 0x3c2c482e31a2a 0xd1416383a30742) (w 0x24aa0b9c2cd0bb6 0x5cc64e82cd87b6 0x20720b9c00f058e 0x367a163c82b0832)) (q (w 0x1064408417382e6 0x31c062898085a7 0x197425d8980818b 0x3b452183770516) (w 0xc2c6fc8b551b4a 0x34141a282e3062e 0x127466c866b0906 0x24457e855d044a))))) (q (q (q (q (w 0x5cc4d4800f0b12 0x151471c42f79b3e 0x19ac24e8a6505ee 0x162404889a9044a) (w 0x3c6cf8afd0aba 0xb3416a42f782e6 0xbdc0bd82bd0586 0x367c0ff8d051352)) (q (w 0x1a320b9c00f02e6 0x302c45742c389d2 0x10c443442cd90ca 0xb562b2841910c6) (w 0x137217bc1731229 0xbf62828509082e 0xc0e38c82fb0f0d 0xb8c16e8c590222))) (q (q (w 0x9061e38240860b 0x1bd2183c30d19e1 0x302c382430f8a6a 0x302a188c6fb0e1a) (w 0x20ba189c08704ea 0xc5641588291616 0x1bba18bcbed001d 0x107418a431b884e)) (q (w 0xc5641586ff103a 0x2ac299803d1945 0x18244c68cf50152 0xcae13e841d1402) (w 0x201c09b81410e91 0x16241124137992e 0x8962478e408283 0x5ea19cc569001d)))) (q (q (q (w 0x156a1a6c00f0282 0x9cc2b24353883a 0x1e1c247871886bb 0x95c127894886cb) (w 0x9061208504849f 0x5ea12bc00917c9 0x24ac0a08523057a 0x1d3c3bd417b9a0a)) (q (w 0x131431043698fda 0xdae111841b010a 0x2d9a0bdc1ff02f5 0x56c60341ff86aa) (w 0x16240b281ff0142 0x29e053800e8143 0x56e1388083041d 0x7fe45a83510eb5))) (q (q (w 0xd4638780830f05 0x21d44598ad91121 0xdb6637800e86ab 0xdec1bb82691b71) (w 0xdd61398b4686e3 0x33dc06380c30165 0x1e1a063c29b153e 0x225c39e888b0c4a)) (q (w 0x2fe423f437d90f6 0xe5e14b800e86ff 0x141435188f1167d 0xf7c4a5439b8476) (w 0x104c57a80768747 0x7a63ed81e8874b 0x225a1d3c919178d 0xed63f687310bd2)))))) (q (q (q (q (q (w 0x25221e1cb010a0d 0x275457d43c586c6 0xfcc49f43c784ea 0xf5e17882ce87ab) (w 0xb7205dc48f0175 0x41f443d9861a 0x18b433b83b90046 0x138c36f89c701d6)) (q (w 0x14242838ac50922 0x19944f08a011312 0x620c865d0cc6 0x1e62011c3a70155) (w 0x3ae00a81130216 0x632085c55d1ab1 0x1b8c2d28d590b06 0xd142f18d58874f))) (q (q (w 0x9cc1d388f106f2 0x298c241810b0116 0x1cf429a87350e52 0x42e39280650946) (w 0x1bbc0fa827504ed 0x540db87210406 0x14d439584a10216 0x42e39b84a30e7a)) (q (w 0x1ca439a89851abd 0x128c24d84a10216 0x1d14007410b8e72 0x21c03680aa8407) (w 0x1c6c1d6872b083a 0x11fc39282730e66 0x1c5c38f810b0e72 0x80a036c2c5029e)))) (q (q (q (w 0xcc38e42038216 0x42c036818f0406 0x172a019cc8b058a 0x1c9419f8737068a) (w 0x1b639282730e42 0x1b41df86850561 0x62c02f872b083a 0x55c392827300f2)) (q (w 0x1b4043872a80bf 0x17c5c682330e72 0x1c0ab81a10dde 0x1ce4085871f0066) (w 0x19400740339bf2 0xd3c09f831a80bf 0x1cd423d815f01ba 0x1c6439287390e52))) (q (q (w 0x146439585110066 0x1b6085805f02f6 0x9f433385350e6d 0x1b422084270dde) (w 0x1c9439487350a32 0x1cf439c85110826 0x1b6085805f02f6 0xd8c1e285490bc5)) (q (w 0xa6c1a784270372 0xcc394873500da 0x17c08585111bf2 0x191a019cd59001e) (w 0x14d4042841d04ea 0x1cdc395871f03ea 0x1ce401980150e42 0x6dc019406d8e7a))))) (q (q (q (q (w 0x1bbc036862e827f 0x175a036c033027e 0x29f452887d5119a 0xcc085805f002a) (w 0x88a036cd5900da 0x37e2085c0850102 0x2854007413f80da 0x1b2434c80208317)) (q (w 0x84c2bb8a508043 0x9de342840e8407 0x3d600a823101e9 0x25d412585890645) (w 0xc8a14dc35b002a 0x5453e8d05123a 0x10e2158c1df06b6 0x6dc158816b0cb2))) (q (q (w 0xd6c14d8a850676 0xb160d181b501ea 0x24e418dca950301 0x16a449486e30e9e) (w 0xc8e1b4848b1216 0x74191828b1505 0x6c40cd82c506b6 0x1ca191c01505c6)) (q (w 0x1fb4385877b0106 0xa2c53e84cd0476 0x4bc5a089d104a2 0x22c162801d0646) (w 0x5417181b10336 0x9463a7831a80e7 0x1bcc18dc8dd0f05 0x1a8c49c825118f6)))) (q (q (q (w 0x4bc1b481350916 0x1554266828b150a 0x3284528816512ea 0x3d400e80730b06) (w 0x66c00a808b058a 0x32ca039c2e30362 0x60c30f85f71962 0x1e1c38980f30106)) (q (w 0xb8c18c80730ff2 0x66c00a808b003a 0x19645a440738362 0x92c12a82518bbe) (w 0x69c03989cd17fe 0x1ce07a835b0336 0x15d427b83fb0aa5 0xac42ef816b0b1e))) (q (q (w 0xb145ff827f04aa 0x1cc14d833b150a 0x1f020b5c35b01ea 0x1cc0b583210b12) (w 0x540f281df01ea 0x28542a680a080e7 0xd6c4e5801517da 0x3d600780a180e6)) (q (w 0x1c2c449831310b9 0x1dc3e788910fda 0xe645068aa282d7 0x1a94117870c8497) (w 0xd4404186ef0e26 0x7d4178873684ab 0x9544be824b1962 0x1e1c11a87808497))))))))) (q (q (q (q (q (q (q (q (w 0x1c643b582358f06 0x7d42fb87c28537 0x9a4402861f0706 0xa6c12a824b0306) (w 0x160c025424b802a 0x28042d285630097 0x9d430f862111f2 0x1fd43f981830a6a)) (q (w 0x305454a87f90df6 0x22c068829b0496 0x3d41ad801d0346 0x17dc10c4255802a) (w 0x60c69c861f0456 0x6dc12a421983ea 0x1cac649822e84ab 0x21943f3886310d2))) (q (q (w 0x164414b8164845f 0x14d41da4165801e 0x225c5d788911126 0xac631287ea852f) (w 0x131c50582d10fd5 0x195c4d8817f08da 0x141435186991272 0x222a162c29b052e)) (q (w 0x57426186dd0b52 0xe0c1718b050e9e 0x5414d824b0502 0x92c15887208497) (w 0xb142668a510b06 0x97c60c835b0516 0x95414b807302ca 0x3d4045829b01a2)))) (q (q (q (w 0xae20b2c015003a 0x41c443424b9226 0x29442c1802906fa 0x1a6428284cd097e) (w 0x2a6c30f88d711f2 0x59419e812f02fe 0x30641ad80d10536 0x3d412a808b052e)) (q (w 0x1fd2014c015003a 0x1cda083c73901da 0x59639e86ef1466 0x1fe43f98a330df5) (w 0x41e083816501da 0x2014513804b05a9 0xecc0b287f31166 0x23e408389bd0572))) (q (q (w 0x142434e869b1402 0xa40cf822f00ee 0x5400e808b052e 0xa612a80f51832) (w 0x26f2025ca4f0fd9 0x141207ac3b30836 0xc6a083c95d18a6 0xeac1f08483155e)) (q (w 0x5ac2bd83110b1e 0x157403b83cb176e 0x742aa808b0a8a 0x1ea0b2c12f1396) (w 0x1e043c1877b181e 0x69c0b2825080f7 0x87c110819b04d2 0x233c19d8203050a))))) (q (q (q (q (w 0x6c45ff8de5002a 0xd6c03986e1036a 0x20c06041658052 0x1fb45d7870b01e6) (w 0x20c6a589ae8183 0x843524203952a 0x235c321826512f2 0x30410181810c42)) (q (w 0x9a4045801500f6 0x84382407b97fe 0x263415b885d10ca 0x1dc0c0862111ae) (w 0x5941d6807a8183 0x5400e88cf0142 0x3794097819b036a 0xd6c0d882850442))) (q (q (w 0x1cc01486e117fe 0x1a8c607850280f7 0x5ac5bd84cd12de 0x152453e8077176e) (w 0xa14110807b0456 0x9a400a808b003a 0x66c0d881b517fe 0x4bc01480730dc2)) (q (w 0x4c00b815880f7 0xa40cd81a700f6 0x12bc481802080f7 0x3cc5db83988143) (w 0x2843f641658df6 0x5941ce80f30fea 0x240c2cf40a1802a 0x1bcc3c1877b0042)))) (q (q (q (w 0x8ac134808b0142 0x6c40cd807b1682 0xa43708bff036a 0x1ce00a801d00e6) (w 0x7bc659820d04c9 0x1884321861f0bee 0x1c3c04382cc80f7 0x39403640a18fea)) (q (w 0x2e040c7406d81a2 0x7be072813e82cb 0x144c101c581001d 0x68c3b5420d8866) (w 0x9464c0800e845f 0x2192032c06515f9 0x7bc65240a18142 0x216042856a83df))) (q (q (w 0x543f3867b17dd 0xa1620e831284ab 0x3a14dc949001d 0x70c328425784ae) (w 0x1032158c1c5038e 0xa0437e42b7962a 0xd9c40186cd010e 0xa0412f42c586b6)) (q (w 0x2f9a13fcbb704fe 0xb364018de7010e 0xa544fc81f9001d 0x1bbc386870b0e1e) (w 0x142c4fc4311810e 0x233c71681f909aa 0x8448182610456 0x1cac3a8870510ca)))))) (q (q (q (q (q (w 0xc44431885d1926 0x6540cf819b0346 0xe0412a8269002a 0x8616282cd04fe) (w 0x7e635280871925 0x1e1a12ac28310c9 0x15fc007427f983a 0xb164b1800e8507)) (q (w 0x3a166c573001d 0x163c00743118b12 0xc66220800e8627 0x3a18dc443001d) (w 0xa7c00743218aee 0xc8e4a9800e853f 0x3a1a8c9c1001d 0x2b0c0074367953e))) (q (q (w 0xdf657e800e86d3 0x3a1c0ca7f001d 0x294c00743839656 0xe9e34f800e873b) (w 0x3a1dac6f7001d 0x2dac007413b8276 0xf1648d800e8773 0x3a1edcad7001d)) (q (w 0x341400743df9596 0xfae495800e87cb 0x3a1f6c547001d 0xd3c00741fb83f6) (w 0x18e031800e869f 0x3a1f7cdbb001d 0x242400743f39b36 0x106020800e87ef)))) (q (q (q (w 0x3a1fdca81001d 0x244007416782ce 0xff667d800e8123 0x3a200cad1001d) (w 0x33400740fb81f6 0x2ce059800e819b 0x3a06cc0d9001d 0xc400740e381c6)) (q (w 0xde01b800e8063 0x3a062c0c5001d 0x504007425d84ba 0x1a6034800e8283) (w 0x3a201c943001d 0x5ec007424f849e 0x31e063800e82f7 0x3a032c065001d))) (q (q (w 0x27400744059b86 0x27611e8940801f 0x12f423983dd0075 0xb0406d403b9bda) (w 0x32c094846102de 0xa7c1dc831b08f6 0x354443f40cb8212 0x4a64d2818481b7)) (q (w 0x39320b7c1b503dd 0x23ec3fa4185873e 0x1fcc3fc87e10a32 0x7be24181af0f7e) (w 0x42e46b89e10215 0x19744ad827d0fe9 0x1f7c3f5896111ae 0x1dac0d68a950df6))))) (q (q (q (q (w 0x5cc0d787e1032e 0x42c32e42c18352 0x7bc4ad83950773 0x6a41608b0f0622) (w 0x2a540d787e104fa 0x1f9c20e81970ed6 0xb060d686fb0fea 0x1dac0f783b912b5)) (q (w 0x1f8413e81a9032e 0x1fd43f3841d035e 0x8720f7c1ad0df6 0x1974364837b14da) (w 0x1dac0f784a30216 0x6bc3f0827d032e 0x1bec3fa87e7083a 0xb04228410b835a))) (q (q (w 0x143c19541ef8fd6 0x7bc31081490a1a 0x2a5408580d10446 0x6a43f087f50fce) (w 0x1fc40d686fb035e 0x42e0cb876b0fca 0x20720a4c2711815 0x6a6297886912da)) (q (w 0x7be65f82731add 0x217210ec64f0269 0x8f411642239836 0x22b402f89a884fb) (w 0x14841d388830b7a 0x2bb2160c3a90a4e 0x11644d9432b899a 0x30c42184450742)))) (q (q (q (w 0xe5616083aa8187 0x298a1d3c2c1093d 0xb0457943a98582 0xee61608a648757) (w 0x2a008c2c10021 0xb04578400b8582 0x101e160849c87bb 0x109a20bc2c10cd5)) (q (w 0xb045d5441f8582 0x108e1608c608843 0x359201ac2c10069 0xb0464744258582) (w 0x7ae16081ea884f 0xf5a160c2c10699 0xadc207434d81da 0xc0401a8160856f))) (q (q (w 0x16f441d442983ca 0x16f442a442b90aa 0x10d62e287fe885f 0x10e61c583851451) (w 0x1c040cc8ab70e4d 0x99420880870ee2 0x1acc47885fd0d06 0x20cc0fa84390d6a)) (q (w 0x9cc1c38385108a 0x10ee42487c51032 0x23243b881a3107d 0x10e4422443d8822) (w 0x20ca21cc67f14b6 0xe1c1c28439087a 0x10e63e2843b1092 0x10ba21dc06f0ee1))))))) (q (q (q (q (q (q (w 0x10e43f1830b048a 0x35427c836e885f 0xb6c1b681e103be 0xa6c1fd842f15f2) (w 0x6c41d80c70a9e 0x10be21c87e3002a 0x4440f68ccb0ee1 0x6c16e82db01ba)) (q (w 0x20643e28273014e 0x212421c87e3002a 0x2b9c41f42db885e 0x21543a684830946) (w 0xfcc1ef835f08fe 0x27ec01c81eb05ae 0xb8c21780151032 0x1f8c16d83010616))) (q (q (w 0x44421d40398872 0x10bc01c82e101ba 0xe1c1c280a70f8a 0xe621c87e30036) (w 0x4443b8806f0f89 0x10e43f18387070a 0xb0c1c4406f81ba 0x21441c58385108a)) (q (w 0x374419806f106e 0x20fa037c0391092 0x120c464840b1856 0x14d4359891f0d06) (w 0xe1402f884515be 0xe4428838b070e 0xb74171838103da 0x10e43f1801b00de)))) (q (q (q (w 0x153c14d40399092 0x10ac01c80c7048a 0xe0400d82dd042e 0x20cc21c87e300de) (w 0x109a01cc83b086a 0x2bd2037c42902c6 0xa4429b41eb883e 0x58e0b1800a8523)) (q (w 0x3ea161c54f018d 0xb0c08982e103fa 0x334037836d0036 0x109a037c0150462) (w 0xdb40378a7905fe 0xa6a037c0cd0462 0x54403780fb82d2 0xd40e6415182a6))) (q (q (w 0x7a01ac2330462 0x7041388a050232 0x5441888ab0e2a 0xe444c876310d6) (w 0x5a604c818e82a7 0xb7a038c0711925 0xa9411980350ba6 0x15341c18394854b)) (q (w 0x62403742c38aba 0x11ec18d81cc80df 0xe7c1d380f903ce 0x1a62a7806881f3) (w 0x1e0c11582931a71 0x44c08789790313 0x1a40e6808b01ba 0x622089c84b0466))))) (q (q (q (q (w 0x3e439c878301ca 0x22c4bc87f51096 0x1dc58d41898466 0x224c03c809904ce) (w 0x2ffc02381c083cf 0x27bc1008075042a 0x6240f3803b0cde 0x22c118822b12f2)) (q (w 0x120c07c83a11792 0x120423f84210752 0x8cc0e683bb0226 0x1bc1cf80691096) (w 0xb8c152403b8466 0x197469183770fea 0x1e0c1498b7111ae 0x1d74415884b0116))) (q (q (w 0x2646bc870e808f 0x32c0e6810f031e 0xd141b18337008e 0x212c04582330456) (w 0x22e42f1882b10ca 0x17c53e8065110e 0x212c01d8bc90586 0x13442678aa88077)) (q (w 0x5140bf40478072 0x1c3a032c0390306 0x2c1c3df4069835a 0x1be29a8499052a) (w 0x2fc203ac42902c5 0x22e204cc00b0846 0x2f242b080d505f6 0x18c1b48345025e)))) (q (q (q (w 0xb5c49180151056 0x4443c185d301ba 0x16c2065c1050e72 0x5841b4834505c6) (w 0x174c06e892300c6 0x5441581110f06 0xfcc04c40638196 0x29d40fe8bc90076)) (q (w 0x248c031801b0702 0xde4120837680c7 0x235c30b865d0d32 0xa4c5b88ddb0c3a) (w 0x1c3c0d98893129a 0x363c66282090e72 0x22c1a283630eba 0x221c44f87af0682))) (q (q (w 0x327c41583d30f06 0xd2469140cb8072 0x19cc31385150a7e 0x9ac11686390cd2) (w 0x1974132826704de 0x188446b8a5b0c86 0xa4c06acb710c3e 0x11ac3ae808b12f2)) (q (w 0x221c64f80cb1056 0xf4c11987831792 0x1fd444f87af0092 0x32e457832700c6) (w 0x25e41498d3b0685 0x42405f87830116 0x32c353825701ba 0xd0a05fc0630672)))))) (q (q (q (q (q (w 0x16140ac40cb8076 0x2fc004800701f3 0x5d444941059792 0x212c21083a91172) (w 0x16a42c183dc8213 0x15741be88b9030a 0x198447c8109073e 0x212c39c82eb06ee)) (q (w 0x7c6be41098906 0x12ac449870f12e6 0x42408c819d0332 0x22c3ae8481068a) (w 0x53c087847f0676 0x18c3fa889f020a 0x32c43280bf0012 0x2f2464f882b00be))) (q (q (w 0x96c265401f8072 0x154c354843307c6 0x14e428985150406 0x1a4446983f70a62) (w 0xd14691865d0cc2 0x227c0a7833b0eba 0x25e409788af0fea 0x3e401c80630116)) (q (w 0xe542ae837d1172 0x20ac00f83ad0776 0x221c02f834f193e 0x24003884b1792) (w 0x7e01d80cb017e 0x60205fca2100c1 0x1e0c14984110992 0x1d7205fc865017e)))) (q (q (q (w 0x11ac3c1829316e2 0x2fc4158b410fae 0x5744c686230cba 0xa2c16586530caa) (w 0x3043c140bf8116 0x84140812f0fae 0x35c11f8b4104d2 0x444bc80bf05c6)) (q (w 0x1f74288808b040a 0xef41e883cf02f6 0x1fd45e48887064e 0xe5c02f803b00c6) (w 0x7c14f884b039e 0x1d72008c3ad0672 0xcfc415836301aa 0xc9c44f87af1682))) (q (q (w 0xc845c140218f06 0xcd409485e101ba 0x1e0c1498021025e 0x73c024828b0fea) (w 0x25e4457829f1096 0x2df439c404980c6 0x18c3fa80dd01fe 0x120c15188b8817f)) (q (w 0x2fc5c1847f0082 0x1845a083451056 0x22c4bc80490fae 0x221c42581cf0022) (w 0xec03187f51792 0x7c14f828b00be 0x9544ef40118672 0xd6c0b4882b12e6))))) (q (q (q (q (w 0x1260458345066a 0x6844748e0b1125 0x1fd402689730332 0x19544c488b900c6) (w 0xec5e4826d0f2a 0x22e4031808b12f2 0x66c0d18dec817f 0x20ac52883210626)) (q (w 0x25e402483e5017e 0x18c42589770116 0x7c145805f1792 0x12600880070672) (w 0x25e40d383470e71 0x1fd45a0808b02b2 0x188c4a340bf8f06 0x22c3ca82930caa))) (q (q (w 0x1e0c00f828b00c6 0x2fc41583e51172 0x2f2403183e51172 0x1c14f805f10ca) (w 0xce401d801f0022 0x12ac06b40078092 0xeb42fb847f0596 0x1e6c39c80dd0c3e)) (q (w 0xf9c056812916e2 0x84415875d1b1e 0x1c19a835b06c6 0x1243c189790526) (w 0x1fd45e48887115e 0x22c145886500c6 0x1e19c803b003e 0x46449802d1c15)))) (q (q (q (w 0x7e4ac80071021 0xa2010c1f50699 0x1e5e48923000e 0x141422f82ab008d) (w 0xf0447c86990b52 0x24cc3a7861f11ae 0x35c0798aff135e 0xa645c87f5113e)) (q (w 0x12016c0390bd5 0xe42f840058072 0x11e01c85f28077 0x343a024c0390cd9) (w 0xe449e40638072 0x2fe01c814c815b 0x83a05cc0390171 0xe411340c18072))) (q (q (w 0x35601c864a8197 0x2da07cc0390799 0xe409c40b78072 0x41601c82fc81ff) (w 0x2084c03902b5 0x3ec1fd40018072 0x3ee0bb81368073 0x72a036c17700d9)) (q (w 0x1234720410f802a 0x46618587bc8227 0x205c1e2854f1495 0x22c04980a6826f) (w 0x197446b81398302 0x1ef41ef834506ee 0xb8c00a8831026e 0x2cc0978381042e)))))))) (q (q (q (q (q (w 0x6640a94137902e 0x53c171801514ce 0x14c20a2c0b30116 0x234c13384cb0812) (w 0x1a6443585fd0d22 0xa0c28284330d46 0xbfc15f822b1c42 0x22c0a287bd1496)) (q (w 0x1e240a7888d09b6 0x144c00d88b5026e 0xe0410b81ed078a 0x13fc40b80b3025e) (w 0x21ac08f88ba826f 0x205c00a88310036 0x46c0ee41458116 0x29c04588bb0342))) (q (q (w 0xe0409b81ed1132 0x5143c483d30f62 0x20c440b801b078a 0x226208dc2e3002a) (w 0x2bc20981a115aa 0x9c404389de826f 0xac0f681370e2a 0x43443583810116)) (q (w 0xf4c0aa89970062 0xfec00a88310036 0x4e43c440318072 0x199446b89890062) (w 0x94c09783770cba 0x8c41ef83fb068a 0xc612780151062 0x197446b89270301)))) (q (q (q (w 0x20c41da82e306ee 0x34dc097808b002a 0x6c0f281df06be 0x46209bc345002a) (w 0x6fa08cc11b057a 0xe4115805b80b6 0x7b44fd81e106de 0x4dc08c816106da)) (q (w 0x22c00a8831068a 0x36416e4119864e 0x1ef209bc01b06da 0x46c180830b07be) (w 0x46608c8137064e 0xc0418580310f79 0xc617183270236 0xd0c115805b0115))) (q (q (w 0x7b44cb834502ae 0xe740b0836d026e 0x6c08c87890062 0x3d2018c0151062) (w 0x1cfc076887d1c46 0x21c0a4405b90fa 0x106c0cd88310116 0xdaa02dc87d00b6)) (q (w 0x21f402d878901e6 0x16c01887fa80b7 0xc46cf405b9b3e 0xb4447385a48063) (w 0x276c1c680dd0906 0x1e6467086b481eb 0x17c41c80731872 0x1e7c35385e30a6a))))) (q (q (q (q (w 0x214c04581f50a92 0xccc696885702ce 0x33410187910516 0x1a5c0e6839103a2) (w 0x12344f540cd88b6 0x5c06641198766 0xafc15a8282819b 0x4e60fa88048237)) (q (w 0xe520a2ca0b1c5d 0xdf20a4c9db1526 0xa2c106414d8aba 0x54e0fa8d4705a2) (w 0x8ea05bc0b71379 0xbec2e68b370b9e 0x56e0cf8d2e82b3 0x58e0e281c304cd))) (q (q (w 0x218c43485350351 0x5d64db8ada82d3 0x11e28a80470d55 0x61620a84e10a0d) (w 0x17d4065c0cb0209 0x2b62082c18505e6 0x106433280011312 0x146c28e8ac08003)) (q (w 0x70c30287ae8313 0x16e02d87148353 0x10c42b3824707a9 0x14d417a82f906e6) (w 0x1ccc38d8737037f 0x16aa0e0c2fb0e72 0x23e45008c691626 0x14d41bb86610cc6)))) (q (q (w 0x178c04a85e08387 0x10dc0d28722812b 0x200c20c89371576 0x13242f3892505ee) (w 0x69607d88070986 0x22c67a81090da5 0x1bf43c9880b1006 0x249417b8535035a)) (w 0x3ec2f381a51012 0x696194808a8213 0x4242e28053110e 0x5382ee))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,6510960528476104438311728630587421),(2,1805962143481282566),(3,12953256048),(5,98967590600839),(7,100617461899414),(8,12987516751866269728880),(10,1581239),(12,136351723864161),(13,12550856883),(14,14362787926),(15,1761392),(16,93696215596118192817561625),(17,34155991682703462462791694),(18,11142698198520106967082),(19,819738701105192983),(20,337592013149150625783680413238704514261018),(21,1368201),(22,1787947744971800582),(23,1945617168411000880),(24,16912932988),(25,1013428126544494616),(26,58639802162356030572650642),(27,109413957820551),(28,102816619511965),(29,1823976541990764550),(31,56523849616816649693028366),(32,136903359119539),(33,9150422813657874776121),(34,11437274089914821189654),(35,4206303523861793161222),(36,1787984033285242952),(37,8264961083723387428887),(38,4464404830053416173606),(41,102258943713307),(45,76170222490771708669861967),(47,1810647),(48,103366643671179),(49,14942074387581001416719),(50,122414291183444772698447894),(52,123705595133968),(53,66527500755034),(54,68008977255345157205909527),(55,450646748475349847347409657873),(56,6715326467649648779279),(57,139102583791803),(58,1121499123834781831),(59,15033565265),(61,86743637538542289527496718),(64,100953275899579284265820174),(66,100949475365900790123454481),(69,46),(72,1999043),(74,62481180355089347576196937524238098493),(75,1139513522008613021),(76,76471457997162163891142791),(77,113648177637747584222003296),(78,91277921235013572783104045),(79,1117015867252408409),(80,55011437959209848190402607),(81,9150449851754554531870),(82,1139540460647653546),(83,12550856782),(85,12322933991431280402446),(86,4575283473772280610860),(88,849264348114804446113095409689),(89,102816619380886),(91,18943588268311194510422012579210027042),(92,34456525915544701768908806),(93,12618117929805699014681),(94,12618009843414642122777),(95,222846737750257574251306500102),(96,1072086299564922611997169934350),(97,136903560683671),(98,139104932290707),(99,124259176767671),(100,9150449853955188408377),(101,1010265462141132823406800633881),(102,107213860454534),(104,963870386419859479),(105,31131869222130632009891854),(106,2292159902540341516345447108853791),(107,1116998272918880313),(108,846779546565009542),(109,1117015858930720855),(111,113648177340468222742691870),(113,12550856851),(115,36574286196931570010882095),(117,968374535333167168),(122,532373156491054271951672852518),(124,15052993577442018517068),(125,102265050619931),(127,1072086300081508007805330931743),(129,23878351220449002249248790),(130,479138343840596640478417246265181223534617),(131,12987210468605815431256),(133,123707273224246),(135,74960558977053760920043654),(137,31133418915283602346598425),(140,31133418915283601272807438),(141,14094377141),(142,64684246675837116960096270),(143,56523849616824347482513439),(144,36574175471417387584520209),(146,6973549339143292837902),(147,9150593972439785930808),(148,16624574865262352122691598),(150,34154552733074675485499430),(152,64684246675850311099629582),(153,1012731670813146649329471389730),(154,1585333595798208599),(155,103366643876023),(156,648548586199834663),(157,1139547610090528951),(158,684613669787197518),(159,123709487775768),(160,139104932790441),(162,1360187152688431151),(164,968390482211733654),(165,36574175471427282517827601),(166,139104932823245),(168,102816619405467),(169,7261870192064704909931283600498710),(172,37783396411920547626623001),(173,138551418413072),(174,3383607),(175,65289927304997659861041304),(176,102816686727334),(177,166029410197518),(178,968389379277144214),(179,139104932872402),(180,74960485185550224739385404),(181,1008906381753581655),(182,36574175471427285001297968),(183,1013416022721683479),(185,2039994),(186,3209985700643714883598),(189,139104932823256),(194,1585335794821357645),(196,1657386792058101839),(197,139104932872374),(198,139104597319885),(201,102816619348115),(210,508950192964722719),(212,1360122824748253219),(221,74961665777194034512658462),(223,61147003124512628422653508916955521058),(224,111226783773257170386657337),(225,5132006769236935738216188605857848),(234,2535581004225035443403865492676622),(235,2398324453952106733582),(236,873791246241448070),(237,864777994169081871),(238,4169256925423617753102),(241,100614307520609),(244,118761685926097),(245,75263934296753965173850257),(247,4169450606597081890863),(248,297137346941367964621597106216),(251,9335115465721481019580),(252,819734300173066255),(253,136904298914005),(255,1134992874849968189),(257,15168323762),(259,14429905043),(261,31435871780638147534438414),(265,121510397894811),(268,465521975853646970280265039886),(269,100953570727747032017616910),(270,1400686011076018263),(273,1008923974476439630),(274,36573806464478318147395609),(278,1342104577746755594),(279,1013416031244697630),(282,74959230379077708355452953),(287,7342632900436203716742),(289,31132754692872166214721561),(290,1139535512979595432),(292,34155733428288628411514894),(293,240186967199484587404115042326),(294,1008893184392421391),(295,102816619536525),(296,139104932741298),(302,139102986444981),(303,9334921798841533825192),(310,1139513521471742109),(315,1945599024791339022),(316,9150269661034846887983),(317,58033752472213224987942950),(318,1342132616232787978),(319,9150296712870456139806),(322,34155954825249060334985233),(323,12886352016),(324,299615645646426766220475121711),(327,11289920815357093109778),(328,5111721875292975438143368374894639),(329,86868935172111),(330,36574175471427284128686105),(331,74961665777190732219211823),(332,138550679298087),(333,103366643867818),(334,6825804271210400849968),(336,299605367821352953635127107606),(340,1855545175393804336),(343,299615645461855750389538013198),(344,247723820377620494),(345,23878351220449002249248793),(347,55497297290311987246705503494408912910),(348,7516905543),(349,138550948839478),(352,1139547609419382956),(354,873801144060690566),(355,105559626489920),(358,16443531475),(361,837722862441324602),(362,13577920593087473393712),(364,684603224292253719),(379,1523832),(385,9150296712868308394014),(386,74961333740315296645193758),(387,1121530462734835865),(391,299615645461887276137289482254),(392,16980582645),(393,16980549845),(394,13577920636520598339632),(395,139104932954300),(396,14430150867),(397,14430134419),(399,1116998273120780440),(400,16443400371),(401,103366643671187),(405,1585388572453380175),(412,115),(421,123617277192009961460531234),(423,139102651064498),(424,1121515066820493479),(425,13577312604387052888081),(426,12987624843758776664144),(430,13577312604387119996975),(434,9150296712869919252510),(435,124258908332215),(438,102816686727303),(440,96722773211589328304087096),(442,34155991763778153507987503),(446,139104932954332),(447,972895728287670422),(448,102816619479190),(458,116561924391106),(459,12550840499),(460,1771099123350428106766),(461,309521583406471141107037642808),(465,34155733468823776118898735),(466,1121517267923894353),(467,977399330331181209),(468,1013429227600052418),(469,1121530462735098056),(474,102816686727336),(475,297137347494716231541116469282),(476,1121520016837673154),(479,130872972157190267312922638),(481,4169432588352093814832),(482,9298276030114566709431),(483,34155733486820580630077454),(485,15034097808),(489,102816283877515),(491,11437526291493953937430),(492,1121496924475826326),(493,136903292051637),(495,103366643867821),(498,139104932823228),(500,1486237360156401674),(501,139104932790456),(502,102816619348102),(503,139104932438173),(505,139100771770541),(506,16912924726),(507,127243907094936548807204902),(508,14027415690),(509,102816619511962),(510,136903694753973),(511,16912728094),(512,103366643867802),(513,102816686727318),(514,136903694655641),(515,1121515618656944322),(523,1121515617918664857),(527,1013426478418247825),(530,6641602578040927518875),(539,12483428368),(543,1134992873239355453),(548,864776896872423488),(552,138550679658550),(555,113648177448552962854420534),(570,101167352135857),(578,833266547921461360),(580,4464503917490280275982),(599,11142342353119804121105),(621,138553498763357),(626,14027382918),(636,1022419930287661190),(637,157235464626198),(640,7084369463005371957271),(650,23757471843),(652,1116998272919207993),(655,206716307021912),(658,117660629655616),(663,1116998272918601785),(667,554655172754491305912271749167),(670,13282196222757367775272),(700,436896997912944662),(707,2398328957551734112270),(710,10551893424772149927961),(721,124523824041332732282282032),(727,34155069282441685553725471),(739,34154552728566677006180377),(742,4612231005115496538168),(759,2312442300355490579888528234397714),(762,15089887040847405711394),(763,3449143),(764,34156139337725794375401519),(766,3547439),(770,11142342363015744405542),(772,3481873),(776,3449113),(778,1292558934397468686),(787,14647165183078376472610),(789,13097638680886774136866),(793,8265105217604838694970),(795,3219755),(798,100062068351030),(801,3481903),(803,34155991687194967395319822),(811,3547447),(819,4169432579004432842800),(832,2951834876848101343246),(837,1523837),(850,819734300173066256),(851,80273610948720),(867,4169432579004432842769),(876,1013416029634027535),(880,9334921798841869369497),(948,6973639411135840378894),(984,1022417731398590602),(1001,1121530462131069129),(1006,139102986395821),(1026,79171682705455),(1095,708176662587380121594640662619),(1104,4169432579004432842799),(1123,105562780344367),(1129,3383655),(1130,2941249),(1131,3383583),(1136,1117015860474355808),(1137,1117015863091576921),(1138,5608355196092069716057),(1141,86867928817694),(1144,3547457),(1146,2941215),(1148,3449209),(1149,36574175471422335386845231),(1152,3579082729848245289008),(1153,3383599),(1160,34155733486838173420216342),(1161,34155733468823774910734358),(1163,12483543070),(1169,1523824),(1170,1523814),(1175,4464634531777360625712),(1178,58035154667948959380922390),(1180,3547423),(1184,11142297321521979711530),(1189,1441214007528063023),(1194,15033909344),(1205,118211527385238),(1208,1288059732078305294),(1212,100063074705447),(1214,1771099121151404851214),(1215,1121523864993988761),(1217,2398346971950243561486),(1220,3514721),(1222,3481935),(1224,819690869598052391),(1232,11843201539279130247199),(1233,2398324453952576495638),(1237,3449175),(1238,1121514516997619865),(1242,1292595222442278960),(1244,279803768724178326555627741209),(1245,9150593984536427307062),(1246,3579064714900986707990),(1249,9150593972441799458873),(1257,6510297169),(1259,7932924192900087103622),(1263,2398346971951317434382),(1264,3383631),(1268,111225640025575109828288529),(1269,3247018808625449869326),(1272,837755299443515453),(1274,2398328957551734079502),(1276,1116971880478531599),(1280,3481969),(1282,1441187618644942865),(1285,100061598310439),(1300,13208332681418425950255),(1312,34154552728568326877552662),(1315,819741997224288271),(1316,2064486),(1320,1139544860908855483),(1325,3449191),(1333,13872496542762007986201),(1339,15938405764483546472462),(1340,100616656593031),(1342,1139540462862344379),(1347,139104060383445),(1351,1585320401323089945),(1355,106397794988027802357981198),(1361,2066283061724846407694),(1362,1441220604597829661),(1367,3579064711049407315982),(1371,11806425149669825175577),(1372,4464580493531446706232),(1373,36574175471427284195876889),(1389,1288077325875011598),(1396,65289927304997658451706002),(1398,1585329197751697487),(1402,1121520017039089872),(1404,101167352135848),(1407,1288077325875011610),(1409,130307229155533),(1415,1139544860908806301),(1430,972895730301067417),(1433,118207567044679),(1440,1139516821147566234),(1443,4169432588351825379376),(1450,12483739702),(1457,86867257647134),(1458,119311374639250),(1460,34155733468823776722804767),(1463,103366643761299),(1464,1288079523287638030),(1481,9335151502765642449052),(1484,11031603344631304355874),(1495,1008906378531954727),(1498,711647911263723535),(1499,86871082655759),(1500,16913006656),(1501,15033409632),(1502,16913268832),(1504,2064462),(1507,13577312602188029493265),(1508,2064496),(1509,12885925952),(1510,31133086873890274500878350),(1511,12617969311018801094687),(1518,121510397894802),(1535,1139516821147680944),(1541,255041945181199821217651351566),(1546,9150404799260976144438),(1548,1117015867252736089),(1555,1914087023150120998),(1561,1008925627905581208),(1564,108202698242195238399959087),(1571,869281595943796752),(1573,1135043453861634153),(1578,6715326496793754263686),(1583,124806650757288),(1587,9150548930945954291766),(1601,13208413754460270772262),(1603,1121521114201645228),(1609,100060793004071),(1615,1139516821147631786),(1624,1116992771199459367),(1628,36574175471422335386771481),(1629,41210611658967890494102125845338923055),(1631,1441214007528095791),(1632,3210026233041032364057),(1637,2914801762269296582678),(1638,1288072927291629590),(1641,2398328957001978265617),(1644,14362820694),(1658,13577312602188029632529),(1667,36574175471427284128694297),(1680,11142189240628413808657),(1682,16913465464),(1684,1135043453593067613),(1687,16912613392),(1692,1734183115005848895502),(1696,1771099121151404851217),(1708,16912678936),(1710,10551929466763308425241),(1726,96723215973965195295293487),(1731,34156139337732942140547119),(1733,11807051200046479900719),(1736,34155733486838174628380719),(1739,130576975463107039395962894),(1746,12886425664),(1750,26296534905579585715617823),(1752,86871888846983),(1776,130872049792955087795208206),(1779,837756396002205711),(1780,79170072092719),(1787,626472924513693461712236642456),(1788,12483493912),(1813,1585403418477600860),(1814,79170877382671),(1815,1360166258343272486),(1816,1523790)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2576098 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x252084c6990269 0x6fc1bc4095868a 0x161c46b86d30cba 0x379c13981810182) (w 0x202c0bb88110116 0x30640788150f26 0x252c0e5c3f70cc1 0x14e02980c0839b)) (q (w 0x224439b81b30e19 0x38c40d289228183 0x14e6d2868b00a6 0x60a0d2c2d31005) (w 0x278435189390102 0x101c0bd40818d32 0xec402441cf829a 0xfa44c68679081e))) (q (q (w 0x1260c182490c42 0x452029c17300a5 0x45623f84770636 0x185209ec13d10d1) (w 0x4a6094817d065a 0x82a023c1c9008d 0x248c17b8a0b0a6a 0x3c40bc8047124a)) (q (w 0x194c0238c2681e3 0x34c29a82d1011e 0x249449182f71416 0x50c197833101e2) (w 0x34e2e285c3028e 0x24c1578b33155d 0xbdc505885b13a6 0x3364492892312aa)))) (q (q (q (w 0x34c2e280dd01e6 0x11a078c0150116 0x14b40478089051a 0x282c29a812905a2) (w 0x296c492892305ee 0x3c40bf861f0bee 0x170c045801501a6 0x34e00a8b550b8a)) (q (w 0x38c450580930251 0x2e2078c5c516aa 0x23c16882cf054e 0x201a027c04f03ea) (w 0x120c5b48aaf0992 0x379c15783ad08fe 0x3cc66c8803034a 0x2054404817701ba))) (q (q (w 0x22c0fa881102e6 0x34c40780150fbe 0x5fc0278182811f 0x12205cc9390cae) (w 0x11341f880570982 0x24444898d390492 0x23c40181a51bce 0x2044404880b02ee)) (q (w 0x543ef808b03ea 0x5bc024c0d3101e 0xf5a047c0150fbe 0x6d430f87230bee) (w 0x1454354880700ca 0x7d405c86b50a5a 0x1e4c02483390116 0x205429a80150fbe))))) (q (q (q (q (w 0x2044047880f02e6 0x540b78b5480cb 0x6dc37d408f8092 0x6bc07d80f081a7) (w 0x23c02480150116 0x320c443404980ca 0x245a032c8851116 0x7d4132408f8092)) (q (w 0x1bc43ad808704ea 0x203a078c7510eba 0x1c8c37e88150296 0x2de1d980b681f7) (w 0x24946fc806f086d 0x3ec2e28e311116 0x23c0cf819b002a 0x5cc047819b000e))) (q (q (w 0x68c04740fb92aa 0x4c066408f81f6 0x155c0f840cd801a 0x1fd403787f28253) (w 0x1bec3f3819b0e42 0x1fb4024876b033e 0x1fe2037c01501f6 0x3ec00a806f02e6)) (q (w 0x1bc047822e80df 0x1ff2024c0150092 0x12416480c9039a 0x1be0fa88150a6a) (w 0x1c2a047c0491b49 0x2da064c0770d8e 0xcb409640fb8916 0x9cc0fa806f1282)))) (q (q (q (w 0x24944a5865d1206 0x23c17689230116 0xd140e1406f85ee 0x200c09086fc8287) (w 0xb02090c80f1022 0x73a0a3c3ef080a 0x13cc0a6414b80be 0x1ba0a3c147082e)) (q (w 0x3342a9406f82e6 0xdf2066c393071e 0x19942aa89890656 0x361a0bcccbf0bf2) (w 0xf9418b84cd0aaa 0x1dd40bcc179068a 0x5f63b7877b0f06 0x22420cfc06f16a9))) (q (q (w 0xefa0d2c8931976 0x2f740bd41c981fa 0x1bc15d41cd96ca 0x1240298916839f) (w 0x7461df827680a7 0xb7a0f2c3a304f1 0x29e424182e306fe 0x14d46fc83751142)) (q (w 0x249417b84191576 0x44400c808f1c62 0x5cc0458053033e 0x73c0bc89ba83cf) (w 0x1f9c31e87f3016e 0x1243f087df0f1e 0x3364045833900de 0x3ec417406f83ce)))))) (q (q (q (q (q (w 0x1e5c40e82c71052 0xdd207dc0490ffa 0x122c29a819900ee 0x73e434827910c6) (w 0x18cc407853506e9 0x6644fc41f1902a 0x1eda100c48b1832 0x80405b83750a6a)) (q (w 0x9cc08683b303a2 0x16fc0e040b78832 0x280465f89f10322 0x1a8c34e83a311e2) (w 0x2dc45983550916 0x3ec0e7841903e2 0x336404583390032 0x5cc029806f03ce))) (q (q (w 0x1bf2037c9551246 0x2054401880f13d2 0x7ec02f81ea816f 0x1bc0d0805281f7) (w 0x10c04381c880df 0x2dc09086fd0da6 0x14c40888151006 0x12404588c7033e)) (q (w 0x33d41df86d28087 0xbdc21b806b1c5a 0x44471889250b8a 0x22c0298049118e) (w 0x8a029c19f0086 0x10dc1d985351c5a 0x38c449285c505ee 0x231c021805319b2)))) (q (q (q (w 0x1bc49180490116 0x32a011c173011e 0x17c2884043830a 0x14e02d88b48093) (w 0x8a02dc3270045 0x8c4011406b872e 0x23e162802280df 0x8a05bc1570045)) (q (w 0x53c01140cb866a 0x53e0aa80228243 0x8a0aac3590045 0xd0401141578676) (w 0x61619e802282e7 0x8a0cfc3630045 0x16c11641c18686 0x73e02d828e8393))) (q (q (w 0x8a00dc01b0045 0xd5c01141d186b6 0x7ae1b0802283cf 0x8a0f8c35f0045) (w 0xd9c01141fb8dc2 0x8161c080228403 0x8a104c3b50045 0x4ec011420b8fba)) (q (w 0x8365b780228277 0x8a107ca7d0045 0x2ffc01142159682 0x89e1e28022842f) (w 0x8a116c29b0045 0xf6c011416182c2 0x8c61ef8022845f 0x2fa119cc9f0045))))) (q (q (q (q (w 0xfb401140bf80b6 0x64e0c980228477 0x8a120c4f90045 0xf4c011424787f6) (w 0x956528802284a7 0x8a052c0a50045 0x1004011425784da 0x186030802284b7)) (q (w 0x8a053c0a70045 0x2cc0114245848a 0x36606c80228167 0x8a136c05b0bdd) (w 0xfc0114097812e 0x2c602d80b0807f 0x8a08fc11f0045 0x97c01140e381c6))) (q (q (w 0xde01b802284bf 0x8a13bc4030045 0x2c3c011424f849e 0x31e06380228503) (w 0x8a039c0730045 0xfcc011406d80da 0xa361b680228507 0x9f210cc2190045)) (q (w 0x1d4011427d80b6 0x5460a8802280eb 0x8a01cc0390045 0x2640114035806a) (w 0x4de09b80228133 0x13a011c3230045 0x16c05c404f80b6 0x2e60f5809880b7)))) (q (q (q (w 0x14e44c805310d5 0x2ea0f5c18910bd 0x107c05740b18162 0x2ee3e983aa815f) (w 0xdda147c3050eed 0xbb40ba429b9342 0xa8e447888a853f 0x1814131894100e1)) (q (w 0x154340407184e6 0x9f41a9405780ae 0xec000863b0182 0x15405f8a011136) (w 0x324c0fa81f301de 0x7744fa85870cc6 0x7142e482ed1296 0x6045827303ae))) (q (q (w 0xee11e8b9904f9 0x1e5a02ac15308e1 0x72205fc1c50352 0x69444b40c18c76) (w 0x6960d6843e82a7 0x9ac13781050265 0x197434c81058086 0x6a60d681fe8267)) (q (w 0x6b600a80191045 0x2bb20e2c30d02c1 0x75e40e88230892 0xb1c0f9c48d1379) (w 0x208c29287250a02 0x75c41541ff88d2 0x324c022872a83af 0x9ae1d98054808b))))))) (q (q (q (q (q (q (w 0x20a437f82851055 0x1fd2137c7e1103a 0x2a8c08e87ed02f2 0xa2c047806700f2) (w 0xb8c2a5854d02e6 0xa046fb85df02e2 0x5f418881bd033e 0x7fc068818b0116)) (q (w 0x37da033c14b003a 0x9444a580cb05c6 0x197434c81cd0022 0x314120817f11ae) (w 0x5f41888067025e 0x740ff818b0116 0x6f2033c14b01a2 0x44c390408f833e))) (q (q (w 0x24c55181310fda 0x13340a084830a6e 0x37dc2f082e3063a 0x344045817d0622) (w 0x944145822f003a 0x240e6814b011e 0x8ea004c14b00ce 0x38c0a58075022e)) (q (w 0x84c0b940678506 0x177c035822f0a9a 0x5040bd8245063a 0x1ae0c5831107d6) (w 0xee2004c0670011 0x1ac0048075831a 0x2618880670296 0x23e450082d50135)))) (q (q (q (w 0x9cc4a586610cc6 0x178c2c18555024e 0x7c28c808b0bc2 0x7bc16a88e080cf) (w 0x2394497408f84e6 0x17742c1809b01ce 0x67c151808f0aaa 0x9cc02f8067068a)) (q (w 0x198447c865d11ae 0x49c4a586631402 0x22c0048519003e 0x1fd44bc817480cf) (w 0x9e41d187830526 0x306428c8127052e 0x240458067003a 0x2074121882880cf))) (q (q (w 0x452047c76f0fc2 0x171a04dc51109ca 0x37c062c58d1926 0xea422b818d0b06) (w 0x23e432e88d70906 0x32e045894b0cc2 0x107c2f1819f0371 0x7a41ae83190aaa)) (q (w 0x280406585110826 0x23c02f894b0cc6 0x2428c80670066 0x1c92033c01f0116) (w 0x26444fa408f811e 0x4f460a80930206 0x24c02240cb86ca 0x19744fa815d148e))))) (q (q (q (q (w 0xa7a022c94b04e6 0xa4c45c87f512f2 0x23ec3c34045808a 0x32c02287830f02) (w 0x740688519011e 0x116004808b00ce 0x6b409382e30519 0x1dec13f83a280cf)) (q (w 0x8ac09782468197 0x32c04985af0b0e 0x32e0458273014e 0x9dc09b80930249) (w 0x32c06fc2e30606 0x32e053808b04e6 0x1ce443b8119115d 0x7c3c182931126))) (q (q (w 0x29c04580670196 0xa0420f81b880cf 0x169c24185830a22 0x4bc05940cb8b56) (w 0x22c666818101ba 0x17405740e7814e 0x3ac13d824700b2 0x11d40f680350056)) (q (w 0x32c171816104ee 0x14d4073861f11f2 0x1dbc41781db1052 0xd3c07180a70116) (w 0x19c02f801f0036 0x39a015c0450012 0x166053808b0126 0x1e043c385350195)))) (q (q (q (w 0x198446b88f900b2 0x37c045894b0cba 0x7c02f802b04e6 0x22c053801b069e) (w 0xae004804500ce 0x20bc0ed8489103d 0x1763b787250a4a 0x1ce443b8225115d)) (q (w 0x6c049803f1172 0x23ea01fc08b014e 0x1ddc1b287870606 0x17401f87830f02) (w 0x22c00480450056 0x1cac17587e68013 0x24c14c81dc8057 0x1cac06287e6807f))) (q (q (w 0x252c32e88d7007e 0x22c004808f07fe 0xa64665403f803e 0xbac22840458116) (w 0x9cc0228d59004e 0x9e015801f0116 0x17638c82eb0ed5 0x2401f8bb9004e)) (q (w 0x8dc2fa8042804f 0x235c49a8d390d32 0xbbc17380e503ea 0x76c414808f12e2) (w 0x1f8440e87251062 0x1dbc3cb88251046 0x226c08288b4807f 0x40c5d781f50e6e)))))) (q (q (q (q (q (w 0x1a6432e809313ea 0x1fea021cccd11ae 0x1fbc3f68721020a 0x197434c81630086) (w 0x333431088d70c86 0x4ca021c09313ea 0x19e4d182cf02ba 0xa6c35185d5151d)) (q (w 0x324c431886b00b6 0x10c42e872b0fce 0x19a021c08b0672 0x1dac3c0878903ea) (w 0x1df438c87750ef6 0x10e04580430eca 0x22c175826b0e6d 0x19e52d89ab0bee))) (q (q (w 0x1fb439081130fe5 0x22c666861f00ce 0x344021802b00ba 0x22c01f8027003a) (w 0xc0e440278012 0x189c168863904da 0x187c69c82370bee 0xb9c2c681f5126a)) (q (w 0x20a404782ef00da 0x1f8440e872503b6 0xce43b78797104a 0x2a943a340038116) (w 0x1a9201fc7fb0216 0xfc08181f50352 0x334c46b865d06ee 0x1b41fa403f999a)))) (q (q (q (w 0xfe045803f0087 0x1c1432e81a506ed 0x1b41678cd302ba 0x2401f87e71926) (w 0xffc01380030116 0x4fc396403f8012 0x187c1fa82eb00ce 0x24021808b199a)) (q (w 0x9c001803f0056 0x9c001803f00ba 0xc5e580308007 0x1d6409940278012) (w 0x96c0a887570e2e 0x2a941bb837b068a 0x190c0b188d70cba 0x29c04980590c42))) (q (q (w 0x8ac01c402b8116 0x77c0f6836f04ce 0x8240b0813703c2 0xb8c015403f8116) (w 0x1643108643007e 0x22c05380310126 0x24001802707fe 0x28140348d8a8057)) (q (w 0x197401f82e31296 0x16431088d70c86 0xffc053808b0126 0xc0158009004e) (w 0xb8c0f681608007 0x22c139894b04ca 0x188446b86430cba 0x29c04580590126))))) (q (q (q (q (w 0x9e0a58bb88013 0xae0138519024d 0xae01581ff0039 0x9c00e81a104dd) (w 0x9e01580030116 0x7d429a81a104f5 0xc415808b1052 0x20bc01587e1103a)) (q (w 0x1ec413b4027804e 0x94c141813b190e 0x10e5dc802b8036 0x49a02ec0270006) (w 0x444033c2dd05c6 0x174013801b0006 0x31c3d8806680d3 0x6c001825300d2))) (q (q (w 0x9ea02ec05d004e 0x19e10281a103da 0x14d440e808b0222 0x10c417882b1052) (w 0x31c3d8806680d3 0x20ac414853500d2 0x6c40e808b04a6 0x9c02e8043105e)) (q (w 0x268c1fa40278006 0x374021c2991ab2 0x1e43b4405d84e6 0x22c0c781850382) (w 0x2ef44dc83f480cf 0x1a609084db1ab2 0x9cc0b2804100cd 0xc0458027003e)))) (q (q (q (w 0x9c045805d00d2 0x2f04001814b003e 0x95c27b405d8296 0x153c6198a8706fa) (w 0x19e0c5806b0a8a 0x9c04582730085 0xfd460582d88087 0x63c03c804b0832)) (q (w 0x22c139804301ba 0x10e5e480270006 0x12e42e82230521 0x12c02180691791) (w 0xc02e801d00ce 0x1fe2021c08b004e 0xf2447280ad013a 0xb5433388e3089a))) (q (q (w 0x9cc71584190746 0x198c500865d1206 0x12e4a586651312 0x224444b88e107ed) (w 0x17604587ed175e 0x172402e804b04f1 0x22c00f894b0cc2 0x9e46838d2880cf)) (q (w 0x1745248d591c56 0x1984332898900ce 0x22c013801f1296 0x22e2033c0430a32) (w 0x1ce4034c2b90162 0xce413c804b0fea 0x22e2025c08b052e 0x12c0f2873902b2)))))))) (q (q (q (q (q (q (q (w 0x19c00e8c19052e 0x22c01380430a32 0x18140fc82628087 0x15541fc85530456) (w 0x104166856504a6 0x2ec0f489031402 0x2bd41d2865d0cc6 0x3ec02f8ab704e6)) (q (w 0x9c01984a3003e 0x12e001808b0086 0x19e188807500d5 0xa646ac82731981) (w 0x74033806b9792 0x22c02180270096 0x1b60a583f48097 0x12c036806707e9))) (q (q (w 0x317c2a9404b8086 0xf41f180a50452 0x103411585330aaa 0x34845e383530152) (w 0x7b4352841d010e 0x1c3201ec08b04e6 0x21c14581570286 0x774096822b13f2)) (q (w 0x240c139803d04c2 0x1824500865d13c2 0x82c045894b0cc6 0x21a404a81c2807b) (w 0x684143803d10c6 0x198c500866111f2 0xf6045801f1296 0x19429685bd1895)))) (q (q (q (w 0x3840748051008e 0x29244d1826103ba 0x240c469803d0532 0x7c139894b0cba) (w 0xcc19c805f0116 0x146402180270006 0xada019c04b063e 0x114c20e8087019e)) (q (w 0x123c28f875b0246 0x29ac0d086a5012e 0x7d44f088f90c22 0xa2c6498cb11416) (w 0x268c32e8661038e 0x1a4139894b1482 0x1724045833901da 0x252c46a8c38807b))) (q (q (w 0x1cf439c87370a6a 0x22c035803d0e56 0x10c0138033003a 0xce02580030a32) (w 0x120c63384130091 0x22c29a8cb91142 0x1fcc3fa87f90e42 0x9c02585190066)) (q (w 0x8ac30240338086 0x7f432e80991206 0x275c102894b03da 0x4441828207003e) (w 0x6c12981770116 0x179201ec02b0506 0xafc08d854d17ba 0x7f41928099048a))))) (q (q (q (q (w 0x6410282dd0326 0xf406381530f62 0x22c12982830056 0xcc00d80270006) (w 0x136c6c88bba8087 0x2cc16e812105c6 0x6c0458111003e 0x2eea023c031014e)) (q (w 0x19944c4801115da 0x48417184db1b16 0x6c04580b305ba 0x10c0238031014e) (w 0x4600180270066 0x31c00882530f61 0x9c0018043008e 0x2e2008c0330036))) (q (q (w 0x153c102822d03fa 0xf408780c7021a 0x38c00d82530056 0xae01980270006) (w 0xb8c0ee85bd1c59 0x81416e81a103da 0x6c0458111003e 0x240c2de8e2e807b)) (q (w 0xb8c6c581a10cba 0x8140cb82dd03da 0x94c01e80c70f62 0xac018808b0036) (w 0x4401980270006 0x2abc10c88908007 0x6ac0dd8bb700ee 0x120c06e8c551b62)))) (q (q (q (w 0x4bc1908ae90292 0xc4c10a8233041a 0x83c12a855d0a92 0x52c0e8808b00be) (w 0x46001801500e6 0x9e5b484c9155d 0x1fb43f5863d0932 0x291c3f387210ff2)) (q (w 0x5404580110ed6 0xc039814b003e 0x8546d8809a8023 0x83c2ae85490752) (w 0x1cc00a81af00be 0x452008c0110006 0x7042128db1047e 0x8ac0aa81e706a2))) (q (q (w 0x34e410c826905c6 0x2f0404980450566 0x4400a8a490532 0x39400183fd0116) (w 0xce020815e8057 0xae00180150056 0x120c5e089131779 0x7c04580e50056)) (q (w 0x446ac801107fe 0xc008801507ea 0x2f041508d248057 0xf604580e50532) (w 0xac020c0111ab2 0x1dea021c003002a 0x1dd43c08787052a 0xac00f80430e32)))))) (q (q (q (q (q (w 0x44001801507ea 0x123412580bc8057 0x10e6ae861f1356 0x296c021826b1121) (w 0x357430f85f71356 0x746ac8bc10116 0x7ca021c003002a 0x1c645b1877b11d6)) (q (w 0x1fcc08c87ec808b 0x10c52387e70e42 0x74008808b008a 0xc00a802b01a2) (w 0xe6409c8d388057 0x8ac1ff83f502de 0x26c5db8db10382 0xcc02f80fb035e))) (q (q (w 0x22c00880150946 0xffa019c0030056 0xcc1fa8015007a 0x440018015027e) (w 0x4a42b240338056 0x201420e80ab0ace 0x22c24381b70e1a 0x18dc35b403d915e)) (q (w 0x159402b853d04fa 0x201420e84af0ace 0x27ac1d781b70e1a 0x168445a88af007a) (w 0x26343218a010126 0xf60458d5d0c42 0xf4021c26b0115 0x1ec2fb89ab14b6)))) (q (q (q (w 0x22c6ae80930c3e 0x25f40db8de8807b 0x11600a8c930db2 0x17dc4d58a5b0085) (w 0x13ec01e861f0e6e 0xac0458011008a 0x5401980d1003a 0xa1462340118006)) (q (w 0x443ba87810f06 0x7401584ff0116 0x4600180150066 0x18844c6808501a5) (w 0x1f9c3f987f50306 0x22c008876b148e 0xcc068801d0056 0x102008c003002a))) (q (q (w 0xae0088003002a 0x22c01582350e31 0xc00a8033003a 0x319c5e6402b8022) (w 0x291c3f387210fe6 0x74008802b0ed6 0xc00a808b0066 0xae13a815a8023)) (q (w 0x9944a0808d0075 0xbbc173802b0aca 0xb441678189038e 0x1a742fe86571402) (w 0xae20c8aed0d46 0x56c019c087078d 0x2f0414c84db177a 0x54045814b003e))))) (q (q (q (q (w 0xf60018011032a 0x1c5de80ed0055 0x2f046ac829909b6 0xf4039801d1492) (w 0x440ca80150116 0xc84240402b8006 0x8cc0ec83bb030e 0xc4c12f8395042a)) (q (w 0x974105855d0a92 0x8c2f1806104aa 0x8e00181d100be 0x14d417884991571) (w 0x34946ac84db177a 0x65400380231492 0x1e008802b0006 0x136c5de821d0041))) (q (q (w 0x745248d251ab2 0x54045800700e6 0xac0018011032a 0x1e00180110346) (w 0x44003802307e9 0xfd2008c003002a 0x54003801100e6 0x157c18b40038006)) (q (w 0x10140a082c1048a 0x9cc4be40078006 0x208c5d7824d1126 0x24c64940118ef6) (w 0x28a2010cdad13ea 0xae44578adb11ea 0x26d2011c7830526 0x18aa015c4fb0832)))) (q (q (q (w 0x40c28a823705ca 0x2b6c03d8d391996 0x25e444f802301e6 0x20ac14987af10ca) (w 0x8e04583390f06 0x1a3c35a85f700a9 0x149456d805b0c3e 0x22c0ed881d1052)) (q (w 0xe6a01ec0f30672 0xeda020c48b0b9a 0x260c1cc8c0b0472 0x10642bc802b0562) (w 0xb9413980f30126 0x5740278afe8057 0x3cc19c808b11ae 0xd2c07c85048087))) (q (q (w 0x19741548cbf0baa 0x25f402d86a30086 0x218c42f879d10d6 0x84174802b1926) (w 0x8c01e801104e6 0x1684045833901e6 0x24040084021803a 0x8c01e80f304e6)) (q (w 0x1fd2008c01d0116 0x1f843f687e701aa 0xd14008878f0fde 0x15740be84cd062e) (w 0x120c2558417029a 0xc045818b000e 0x3fc0408d968023 0x223443580930832))))))) (q (q (q (q (q (q (w 0xae13988ab0f76 0xa6457685d513bd 0x9cc04984190102 0x12ac045802b1782) (w 0x2ef400f8bb90006 0x841fa402b87fe 0x4600883ff0056 0x8648884c10491)) (q (w 0x37423f8483004d 0xb1c15783ad0042 0x20a40fa81db103a 0x12fc09a40218116) (w 0x16c34786a3179e 0x8400e80f30916 0x208c41788291042 0x4404583390fc2))) (q (q (w 0x32c466588688043 0x57464982ce804f 0x252c4fa865d0126 0x9e139802705da) (w 0x29dc06a402b8116 0x21a4049841901fe 0x229c3db88971116 0x24c000403d84e6)) (q (w 0x352000c08b10b6 0x7742c38c930986 0x198c50081eb04e6 0x18c06040459296) (w 0x8f400080450112 0x280405f807105aa 0x1984331890300ba 0xf4176894b0cba)))) (q (q (q (w 0xac077808b04e6 0xba000c0210022 0x9cc3f3863d01fe 0x1fe429a87ef0f1e) (w 0x8400087ed0fe6 0x72a000c0110116 0x252c0fa80218a6a 0x1dac05187810f0e)) (q (w 0x22c00880010ede 0x130c02181088003 0x25e400e802902ea 0x221c44980d7115e) (w 0x7c3fa88b9013e 0xa604583390f06 0x252c14c80211491 0x2ee40458d2505da))) (q (q (w 0x44014800107ea 0x26b406182508003 0x4600d800307b2 0x208c41082c7152d) (w 0x29c04580930012 0x235c34c8621131a 0xa340f1400980b2 0xc45c8893090a)) (q (w 0x14d414e828c8043 0x1e1c47582730032 0x243b7877b0f02 0x414180110042) (w 0xe41b740098116 0x2be401a81e103be 0x71407b810101b2 0x6c00183d9061a))))) (q (q (q (q (w 0x7c41b881d68023 0x15142a7824f0462 0xc2417f822718be 0x197434c803f05c6) (w 0x24c31088d70c86 0x29c001808b00b2 0x400483ff0022 0x1e003818a8003)) (q (w 0x191c171853312fd 0x17c04983a503ba 0x9cc0018bc101f6 0x34ba004c08b1792) (w 0x740798d410366 0xa645e482730012 0x22c00184b7000e 0x12dc0038bb907ea))) (q (q (w 0x8a004c0010006 0x66079808b004e 0x86415853504f5 0x20bc001881d0366) (w 0x441481f50012 0x5a2011c08b0fc2 0x160c1908345023e 0x10b4581818d03ee)) (q (w 0x7a401380dd12d6 0x129402f8511003e 0x9e00181b30116 0x401380190039) (w 0x77200cc0230012 0x34945e082ed0126 0x9e045801f0532 0x34945e08093053d)))) (q (q (q (w 0x64013801d0532 0x6601180090116 0x1bec50281bf0fe9 0x280432e81b31afa) (w 0x2dc42de862111ae 0x42c3f98a470e8e 0x1e3c3f787eb0ff2 0x4001808b0032)) (q (w 0x1a004c0230012 0x72200cc003096e 0x192431c81cf03a6 0x1f405a8005005a) (w 0x9944a082cf00fe 0x13432e890302ba 0x640518787140a 0xc0d986f304e2))) (q (q (w 0x7d43b787650002 0x243b583390f02 0x1600483ff0116 0xd1406e89830629) (w 0x7b41168205038a 0x190c01282650456 0xc02c86211402 0x22c46380a7176a)) (q (w 0xc18883068013 0xc3c14786668033 0x107400c87870a6a 0x1dbc3c087830de6) (w 0x6cc5da88c70012 0x29c000801b0006 0x2ee2000c08b000a 0x1bc118825906e2)))))) (q (q (q (q (q (w 0xbfc1138c5f049e 0x197401f82e30612 0x24c31088d70c86 0x22c053800300b2) (w 0x1400083ff0022 0x160a380028003 0x2600081990005 0x231c137890102d5)) (q (w 0x2e4c26683450332 0x105c258801d029a 0x14003814b0906 0xc4400080030116) (w 0x20740fa8020800b 0x1e3f08829105e 0xab401d83e70435 0x98c16a852f0422))) (q (q (w 0xde44a580bf028a 0x23c42fe89e11402 0x1a8c34c869d0a36 0x1dc4638107168e) (w 0x23840644011800e 0x135401940199386 0x21a43b0888b0e26 0x2bb443140219962)) (q (w 0x199429a84d51312 0xbb44a5866701e2 0x5b2011c5a31206 0x1f9c3a387f309aa) (w 0x168c48181450046 0x64400f80190042 0x1dc46380010006 0x1fca00cc08b000e)))) (q (q (q (w 0x2d1c71685350046 0x231c010848b0022 0x740b5800700ee 0x2404580050032) (w 0x460c88002800f 0x6400e80070141 0x22c00488c700ee 0x160008011000a)) (q (w 0xb8c4bf40079772 0x1a8c29988f11b16 0x64404585070786 0x136c5de80030002) (w 0x231c00080030322 0x1c04580050012 0x38b4605885a800f 0x14c2de83f5110a))) (q (q (w 0x22c4638007003a 0x1e002800900ee 0x1c00f80a10039 0x22c00488c700ee) (w 0x38b40ea885a800f 0x5ac05085bd01b6 0x1dc00c801d00a6 0x1c00488c7000a)) (q (w 0x4001819d0116 0x222c020886c800b 0xc45dc85bd10fe 0x6740958b2d0506) (w 0xc24087800b006e 0x3c05b814f05c6 0x3f405982dd07b2 0xc00080050036))))) (q (q (q (w 0x324c05586a48003 0x1b4c3648de113c2 0x9a41f08565075a 0x85c110821f025e) (w 0x97c1d38395042a 0x15542ae854903f6 0x83c105825d0626 0xf2c00f805f04aa)) (q (w 0x2edc039801500ee 0xc00081b10116 0x1600080030336 0x1e00081b10005) (w 0x34bc14c8083078d 0x5404583ff177a 0x1c5e480050002 0x40d3800509b6))) (q (q (w 0x4001819b0006 0x60018001036a 0x3400040038726 0x1e1c88000800b) (w 0x2004c0130001 0x1cc40d400b802e 0x214c29a828901ea 0x59c0fa85830516)) (q (w 0x1f942aa80910406 0x16f410080cd10ae 0x441e88470d4e 0x2c00480070006) (w 0x8b000a 0x0 0x0 0x0))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1.H3 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z302 := (m.upC 6 0 [7, 4, 14] (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z517 := (m.upC 10 0 [11, 14, 2] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z541 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z544 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z643 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z709 := (m.upC 13 1 [15, 9, 29] (by decide))
  have Z712 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z745 := (m.lowC 14 0 [15, 12, 10, 6, 30] (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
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
  have Z896 := (m.upC 17 0 [21, 49] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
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
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1260 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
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
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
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
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1456 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1457 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1465 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1466 := (m.upC 28 0 [24, 12, 60] (by decide))
  have Z1467 := (m.upC 28 0 [20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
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
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1877 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2068 := (m.upC 40 0 [41, 42, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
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
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2918 := (m.upC 56 0 [57, 60, 40] (by decide))
  have Z2919 := (m.upC 56 0 [57, 60, 24] (by decide))
  have Z2929 := (m.upC 56 0 [60, 48, 40] (by decide))
  have Z2930 := (m.upC 56 0 [60, 48, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3128 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3137 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3149 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3182 := (m.upC 61 0 [60, 57, 53] (by decide))
  have Z3183 := (m.upC 61 0 [60, 57, 45] (by decide))
  have Z3184 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3185 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3186 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3187 := (m.upC 61 0 [60, 45, 29] (by decide))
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
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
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
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3968 := (m.pairC 14 0 32 1 (by decide))
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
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
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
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
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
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
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4141 := (m.pairC 49 0 50 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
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
  intro h55 h59 h61 h80 h95 h109 h117 h119 h123 h125 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u16 := (R u80 Z777 80)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u120 := (R u127 (R u119 (R u117 Z2834 117) 119) 127)
  have u115 := (R u127 (R u119 (R u117 Z2843 117) 119) 127)
  have u103 := (R u127 (R u119 (R u117 Z2846 117) 119) 127)
  have u87 := (R u127 (R u119 (R u117 Z2847 117) 119) 127)
  have good : Claims4 f s2576098 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z4052,(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z965 u87 87) u115 115),(R u98 Z1948 98),Z3351⟩,⟨⟨Z307,(R Z4125 u109 109),Z307,Z307⟩,Z1225,(R (R Z2222 u111 111) u123 123),Z3684⟩,⟨Z546,Z1424,(R (R Z2456 u47 47) u64 64),Z3904⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u80 Z1649 80),(R (R Z2964 u123 123) u125 125),(R Z3975 u115 115)⟩⟩,⟨⟨⟨(R u1 Z99 1),(R Z4069 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,(R u82 Z1009 82),Z2027,Z3464⟩,⟨⟨(R (R Z351 u87 87) u103 103),(R Z4146 u120 120),(R (R Z351 u87 87) u103 103),(R (R Z351 u87 87) u103 103)⟩,Z1282,Z2254,Z3763⟩,⟨Z585,Z1444,(R u98 (R u82 Z2577 82) 98),Z3923⟩,⟨(R u80 Z812 80),(R u98 Z1736 98),Z3071,Z3995⟩⟩,⟨⟨⟨Z173,Z4086,Z173,Z173⟩,(R u18 Z1088 18),Z2093,Z3539⟩,⟨⟨(R u65 Z446 65),Z4167,(R u65 Z446 65),(R u65 Z446 65)⟩,(R u82 Z1331 82),(R u61 Z2284 61),Z3813⟩,⟨Z628,(R Z1498 u125 125),Z2693,Z3940⟩,⟨(R u80 Z829 80),(R u34 Z1800 34),(R u63 (R u61 Z3136 61) 63),(R Z4018 u87 87)⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4107 u103 103),(R u65 Z233 65),(R u65 Z233 65)⟩,(R (R Z1151 u31 31) u55 55),(R u98 Z2158 98),Z3616⟩,⟨Z515,(R (R Z1393 u95 95) u123 123),Z2343,Z3861⟩,⟨Z671,Z1535,(R (R Z2880 u55 55) u64 64),Z3959⟩,⟨(R u82 Z907 82),Z1850,(R (R Z3226 u125 125) u128 128),Z4035⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4056,(R u65 Z25 65),(R u65 Z25 65)⟩,(R u18 Z972 18),Z1971,Z3395⟩,⟨⟨Z314,(R Z4130 u109 109),Z314,Z314⟩,(R (R Z1233 u87 87) u120 120),Z2228,Z3716⟩,⟨Z551,Z1428,(R (R (R Z2460 u16 16) u47 47) u64 64),(R Z3908 u109 109)⟩,⟨(R u80 Z752 80),(R u34 (R u1 Z1668 1) 34),Z2992,Z3980⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z4073 u115 115),(R u65 Z115 65),(R u65 Z115 65)⟩,Z1021,Z2055,Z3491⟩,⟨⟨(R Z378 u16 16),Z4150,(R Z378 u16 16),(R Z378 u16 16)⟩,(R u18 Z1293 18),Z2258,Z3773⟩,⟨(R u80 Z604 80),(R u61 Z1456 61),Z2604,Z3927⟩,⟨(R u80 Z816 80),(R u98 Z1742 98),(R (R Z3094 u59 59) u64 64),Z4000⟩⟩,⟨⟨⟨Z194,(R Z4095 u120 120),Z194,Z194⟩,(R u18 Z1095 18),(R u34 Z2122 34),Z3559⟩,⟨(R u65 Z452 65),Z1341,(R u61 Z2296 61),Z3826⟩,⟨Z633,Z1512,(R u119 (R u117 Z2730 117) 119),Z3945⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1813 34),Z3177,(R (R Z4022 u87 87) u103 103)⟩⟩,⟨⟨⟨Z249,(R Z4112 u103 103),Z249,Z249⟩,Z1182,Z2170,Z3620⟩,⟨Z520,Z1399,Z2368,Z3872⟩,⟨(R u80 Z700 80),Z1542,Z2912,(R Z3963 u87 87)⟩,⟨(R u82 Z914 82),(R Z1877 u53 53),Z3318,Z4039⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),(R Z4061 u120 120),(R u65 Z29 65),(R u65 Z29 65)⟩,(R u18 Z985 18),(R (R Z1984 u47 47) u55 55),Z3434⟩,⟨⟨Z319,(R Z4135 u115 115),Z319,Z319⟩,Z1262,Z2235,Z3733⟩,⟨Z557,Z1433,(R (R Z2482 u111 111) u128 128),Z3915⟩,⟨(R u80 Z804 80),(R u98 (R u65 Z1694 65) 98),Z2998,Z3984⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4078,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u117 Z1058 117),(R (R Z2062 u103 103) u120 120),Z3505⟩,⟨⟨(R u1 Z414 1),(R Z4155 u115 115),(R u1 Z414 1),(R u1 Z414 1)⟩,(R u18 Z1303 18),Z2265,Z3789⟩,⟨Z619,(R u61 Z1467 61),(R (R Z2620 u55 55) u59 59),Z3931⟩,⟨(R u80 Z820 80),Z1752,(R (R Z3118 u123 123) u128 128),(R Z4010 u120 120)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4099,(R u1 Z206 1),(R u1 Z206 1)⟩,(R u82 Z1109 82),(R u34 Z2132 34),Z3575⟩,⟨Z471,(R (R Z1367 u31 31) u59 59),Z2331,Z3831⟩,⟨Z650,Z1516,(R u119 (R u117 Z2742 117) 119),(R Z3949 u103 103)⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1827 98),(R u61 Z3185 61),(R Z4026 u87 87)⟩⟩,⟨⟨⟨Z275,Z4116,Z275,Z275⟩,Z1190,(R (R Z2196 u47 47) u59 59),Z3641⟩,⟨Z529,Z1404,Z2374,Z3896⟩,⟨(R u80 Z712 80),Z1606,(R u61 Z2930 61),Z3967⟩,⟨Z926,(R u34 Z1910 34),Z3325,Z4043⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4065,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,(R u82 Z999 82),Z2019,Z3458⟩,⟨⟨Z331,Z4140,Z331,Z331⟩,Z1273,Z2242,Z3758⟩,⟨Z565,Z1439,(R u34 (R u18 Z2551 18) 34),Z3919⟩,⟨(R u80 Z808 80),(R u98 Z1730 98),Z3013,Z3988⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4082,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1081 18),Z2068,Z3521⟩,⟨⟨(R u1 Z423 1),(R Z4163 u120 120),(R u1 Z423 1),(R u1 Z423 1)⟩,(R u82 Z1322 82),Z2269,Z3795⟩,⟨Z624,Z1490,Z2655,(R Z3936 u120 120)⟩,⟨(R u80 Z824 80),Z1770,(R Z3123 u128 128),Z4014⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4103 u103 103),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u82 Z1120 82),(R u98 Z2151 98),Z3602⟩,⟨(R Z510 u66 66),(R Z1388 u95 95),Z2338,Z3849⟩,⟨(R Z666 u109 109),Z1529,Z2768,Z3953⟩,⟨(R u82 Z901 82),(R u98 Z1837 98),Z3222,(R Z4031 u87 87)⟩⟩,⟨⟨⟨Z300,Z4121,Z300,Z300⟩,Z1199,(R Z2218 u111 111),Z3665⟩,⟨Z542,Z1412,(R Z2378 u109 109),(R Z3900 u87 87)⟩,⟨Z735,(R (R (R Z1630 u16 16) u31 31) u64 64),Z2958,(R Z3971 u109 109)⟩,⟨Z938,(R u98 Z1932 98),Z3335,Z4048⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4053 u103 103),(R u1 Z12 1),(R u1 Z12 1)⟩,(R (R Z966 u87 87) u115 115),(R u98 Z1949 98),Z3359⟩,⟨⟨Z308,(R Z4126 u109 109),Z308,Z308⟩,(R (R Z1230 u87 87) u120 120),Z2223,Z3686⟩,⟨Z547,Z1425,(R (R Z2457 u16 16) u47 47),Z3905⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R (R Z1654 u95 95) u128 128),Z2965,(R Z3977 u120 120)⟩⟩,⟨⟨⟨(R u1 Z101 1),Z4070,(R u1 Z101 1),(R u1 Z101 1)⟩,(R u82 Z1010 82),Z2029,Z3465⟩,⟨⟨(R (R Z352 u87 87) u103 103),Z4147,(R (R Z352 u87 87) u103 103),(R (R Z352 u87 87) u103 103)⟩,Z1285,Z2255,Z3764⟩,⟨(R Z588 u16 16),Z1445,(R u98 (R u82 Z2583 82) 98),Z3924⟩,⟨(R u80 Z813 80),(R u98 Z1737 98),Z3091,Z3996⟩⟩,⟨⟨⟨Z175,Z4090,Z175,Z175⟩,(R u18 Z1089 18),Z2106,Z3540⟩,⟨(R u65 Z447 65),(R u82 Z1332 82),(R u61 Z2286 61),Z3816⟩,⟨Z630,(R (R Z1499 u95 95) u125 125),(R (R Z2696 u115 115) u120 120),Z3942⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1802 34),(R u63 (R u61 Z3137 61) 63),(R Z4019 u87 87)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4108 u103 103) u115 115),(R u65 Z237 65),(R u65 Z237 65)⟩,(R (R Z1153 u31 31) u55 55),(R u98 Z2160 98),Z3617⟩,⟨Z517,Z1394,Z2344,Z3864⟩,⟨(R Z693 u16 16),Z1536,(R (R Z2881 u55 55) u64 64),Z3960⟩,⟨(R u82 Z909 82),Z1852,(R (R Z3227 u125 125) u128 128),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4057,(R u65 Z26 65),(R u65 Z26 65)⟩,(R u18 Z973 18),(R (R Z1979 u47 47) u55 55),Z3397⟩,⟨⟨Z315,(R Z4131 u109 109),Z315,Z315⟩,Z1235,Z2229,Z3719⟩,⟨Z554,Z1429,(R (R Z2461 u16 16) u64 64),Z3909⟩,⟨(R u80 Z755 80),(R u34 (R u1 Z1669 1) 34),Z2994,(R Z3981 u87 87)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4075 u120 120),(R u65 Z117 65),(R u65 Z117 65)⟩,Z1023,(R (R Z2058 u103 103) u120 120),Z3493⟩,⟨⟨(R Z379 u16 16),Z4151,(R Z379 u16 16),(R Z379 u16 16)⟩,(R u18 Z1297 18),Z2259,Z3774⟩,⟨(R u80 Z610 80),(R u61 Z1457 61),(R (R Z2615 u55 55) u59 59),(R Z3928 u103 103)⟩,⟨(R u80 Z817 80),(R u98 (R Z1745 u66 66) 98),(R (R Z3096 u59 59) u64 64),(R Z4005 u115 115)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R Z4096 u120 120),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u82 Z1103 82),(R u34 Z2126 34),Z3560⟩,⟨Z455,(R (R Z1363 u31 31) u59 59),(R Z2298 u47 47),Z3828⟩,⟨Z634,Z1513,(R u117 Z2732 117),Z3946⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1814 34),(R u61 Z3182 61),(R Z4023 u87 87)⟩⟩,⟨⟨⟨Z261,(R Z4113 u103 103),Z261,Z261⟩,Z1184,(R (R Z2191 u47 47) u59 59),Z3632⟩,⟨Z521,Z1400,Z2369,Z3875⟩,⟨(R u80 Z701 80),Z1546,(R u61 Z2918 61),Z3964⟩,⟨(R u82 (R Z916 u66 66) 82),(R u117 Z1888 117),Z3321,(R Z4040 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4062,(R u65 Z30 65),(R u65 Z30 65)⟩,(R u18 Z986 18),Z2011,Z3439⟩,⟨⟨Z320,(R Z4137 u120 120),Z320,Z320⟩,Z1265,Z2236,Z3735⟩,⟨Z558,Z1436,Z2488,Z3916⟩,⟨(R u80 Z805 80),(R u98 (R u65 Z1695 65) 98),Z3003,Z3985⟩⟩,⟨⟨⟨(R u65 Z127 65),(R Z4079 u103 103),(R u65 Z127 65),(R u65 Z127 65)⟩,(R u117 Z1069 117),Z2064,Z3506⟩,⟨⟨(R u1 Z417 1),(R Z4156 u115 115),(R u1 Z417 1),(R u1 Z417 1)⟩,(R u18 Z1306 18),Z2266,Z3791⟩,⟨Z620,Z1478,Z2647,Z3932⟩,⟨(R u80 Z821 80),Z1763,(R (R Z3119 u123 123) u128 128),Z4011⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4100,(R u1 Z207 1),(R u1 Z207 1)⟩,(R u82 Z1113 82),(R u34 Z2137 34),Z3577⟩,⟨Z472,Z1369,Z2332,Z3832⟩,⟨Z652,Z1525,(R (R u117 Z2751 117) u125 125),Z3950⟩,⟨(R u18 Z894 18),(R u98 Z1828 98),(R u61 Z3186 61),(R Z4027 u87 87)⟩⟩,⟨⟨⟨Z288,Z4117,Z288,Z288⟩,Z1191,Z2198,Z3642⟩,⟨Z531,Z1406,Z2375,Z3897⟩,⟨(R u80 Z713 80),Z1617,Z2946,Z3968⟩,⟨Z934,(R u34 Z1917 34),Z3327,(R Z4044 u115 115)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4066,Z88,Z88⟩,(R u82 Z1000 82),Z2020,Z3460⟩,⟨⟨(R Z347 u87 87),(R Z4141 u115 115),(R Z347 u87 87),(R Z347 u87 87)⟩,Z1274,Z2250,Z3760⟩,⟨Z569,Z1440,(R u34 (R u18 Z2557 18) 34),Z3920⟩,⟨(R u80 Z809 80),(R u98 Z1731 98),Z3015,Z3992⟩⟩,⟨⟨⟨Z139,(R Z4083 u109 109),Z139,Z139⟩,(R u18 Z1082 18),Z2076,Z3524⟩,⟨⟨(R u65 Z437 65),(R Z4164 u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,(R u82 Z1323 82),Z2271,Z3799⟩,⟨Z625,(R (R Z1495 u95 95) u125 125),Z2665,Z3937⟩,⟨(R u80 Z825 80),Z1781,(R u63 (R u61 Z3125 61) 63),Z4015⟩⟩,⟨⟨⟨(R u65 Z227 65),(R (R Z4104 u103 103) u109 109),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1121 82),(R u98 Z2152 98),Z3613⟩,⟨(R Z511 u66 66),(R (R Z1389 u95 95) u123 123),Z2339,Z3854⟩,⟨(R Z667 u109 109),Z1530,(R Z2778 u53 53),(R Z3955 u115 115)⟩,⟨(R u82 Z902 82),(R u98 Z1839 98),Z3223,(R Z4032 u87 87)⟩⟩,⟨⟨⟨Z302,Z4122,Z302,Z302⟩,Z1200,(R (R Z2219 u111 111) u123 123),Z3670⟩,⟨Z543,Z1413,(R Z2379 u109 109),Z3901⟩,⟨(R (R Z745 u16 16) u31 31),(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2959 u123 123) u125 125),Z3972⟩,⟨Z941,(R u98 Z1936 98),Z3337,Z4049⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4054,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R (R Z969 u87 87) u115 115),(R u98 Z1950 98),Z3378⟩,⟨⟨Z309,(R (R Z4127 u109 109) u115 115),Z309,Z309⟩,(R (R Z1231 u87 87) u120 120),Z2224,Z3688⟩,⟨Z548,Z1426,(R (R (R Z2458 u16 16) u47 47) u64 64),(R Z3906 u103 103)⟩,⟨(R (R Z750 u31 31) u47 47),(R u34 (R u1 Z1663 1) 34),Z2969,Z3978⟩⟩,⟨⟨⟨(R u1 Z102 1),Z4071,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u82 Z1011 82),Z2031,Z3467⟩,⟨⟨Z353,Z4148,Z353,Z353⟩,Z1286,Z2256,Z3765⟩,⟨(R u80 Z597 80),Z1446,(R u98 (R u82 Z2586 82) 98),Z3925⟩,⟨(R u80 Z814 80),(R u98 Z1739 98),(R (R Z3092 u59 59) u64 64),(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z184,(R Z4091 u115 115),Z184,Z184⟩,(R u18 Z1093 18),(R Z2112 u109 109),Z3542⟩,⟨(R u65 Z449 65),(R u82 Z1334 82),(R u61 Z2293 61),Z3817⟩,⟨Z631,Z1500,(R u119 (R u117 Z2727 117) 119),(R Z3943 u87 87)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1803 34),(R u63 (R u61 Z3140 61) 63),(R Z4020 u87 87)⟩⟩,⟨⟨⟨(R u65 Z238 65),(R (R Z4110 u103 103) u120 120),(R u65 Z238 65),(R u65 Z238 65)⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2161 98),Z3618⟩,⟨Z518,Z1395,Z2345,Z3866⟩,⟨(R Z694 u16 16),Z1539,(R (R Z2883 u55 55) u64 64),Z3961⟩,⟨(R u82 Z910 82),Z1854,(R Z3228 u125 125),Z4037⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4058,(R u65 Z27 65),(R u65 Z27 65)⟩,(R u18 Z981 18),(R (R Z1982 u47 47) u55 55),Z3399⟩,⟨⟨Z316,(R Z4132 u109 109),Z316,Z316⟩,Z1247,Z2230,Z3721⟩,⟨Z555,Z1430,(R u80 Z2474 80),(R Z3912 u115 115)⟩,⟨Z761,(R u98 (R u65 Z1689 65) 98),Z2995,(R Z3982 u87 87)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4076,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z1048 u53 53),(R (R Z2060 u103 103) u120 120),Z3495⟩,⟨⟨(R u80 Z387 80),Z4152,(R u80 Z387 80),(R u80 Z387 80)⟩,(R u18 Z1299 18),Z2261,Z3784⟩,⟨Z615,(R u61 Z1465 61),(R (R Z2616 u55 55) u59 59),Z3929⟩,⟨(R u80 Z818 80),Z1746,Z3113,(R Z4006 u115 115)⟩⟩,⟨⟨⟨(R u1 Z200 1),Z4097,(R u1 Z200 1),(R u1 Z200 1)⟩,(R u82 Z1107 82),(R u34 Z2128 34),Z3561⟩,⟨Z459,(R (R Z1364 u31 31) u59 59),Z2329,Z3829⟩,⟨Z643,Z1514,(R u117 Z2733 117),Z3947⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1815 34),(R u61 Z3183 61),(R (R Z4024 u87 87) u109 109)⟩⟩,⟨⟨⟨Z262,(R Z4114 u109 109),Z262,Z262⟩,Z1186,(R (R Z2193 u47 47) u59 59),Z3635⟩,⟨Z522,Z1401,Z2370,Z3881⟩,⟨Z707,Z1547,(R u61 Z2919 61),Z3965⟩,⟨Z917,(R (R Z1900 u103 103) u109 109),Z3323,Z4041⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4063,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u82 Z997 82),Z2013,Z3445⟩,⟨⟨Z322,Z4138,Z322,Z322⟩,Z1267,Z2240,Z3741⟩,⟨Z559,Z1437,(R Z2513 u53 53),Z3917⟩,⟨(R u80 Z806 80),(R u34 Z1723 34),Z3004,Z3986⟩⟩,⟨⟨⟨(R u65 Z128 65),(R Z4080 u103 103),(R u65 Z128 65),(R u65 Z128 65)⟩,(R Z1070 u87 87),Z2065,Z3517⟩,⟨⟨(R u1 Z420 1),(R Z4157 u115 115),(R u1 Z420 1),(R u1 Z420 1)⟩,(R u82 Z1316 82),Z2267,Z3792⟩,⟨Z621,Z1479,Z2652,Z3933⟩,⟨(R u80 Z822 80),Z1764,(R (R Z3120 u123 123) u128 128),Z4012⟩⟩,⟨⟨⟨(R u1 Z211 1),Z4101,(R u1 Z211 1),(R u1 Z211 1)⟩,(R u82 Z1115 82),(R u98 Z2145 98),Z3578⟩,⟨(R Z483 u2 2),Z1370,Z2333,Z3842⟩,⟨Z656,Z1527,Z2753,(R Z3951 u109 109)⟩,⟨(R u18 Z896 18),(R u98 Z1829 98),(R u61 Z3187 61),(R (R Z4028 u87 87) u115 115)⟩⟩,⟨⟨⟨(R Z298 u66 66),(R Z4118 u115 115),(R Z298 u66 66),(R Z298 u66 66)⟩,Z1192,Z2200,Z3644⟩,⟨Z539,Z1407,(R Z2376 u109 109),Z3898⟩,⟨Z722,(R (R Z1628 u31 31) u64 64),Z2947,(R Z3969 u103 103)⟩,⟨Z935,(R u34 Z1918 34),Z3328,(R Z4046 u120 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),(R Z4067 u103 103),(R u1 Z90 1),(R u1 Z90 1)⟩,(R u82 Z1007 82),Z2021,Z3462⟩,⟨⟨(R (R Z349 u87 87) u103 103),(R Z4142 u115 115),(R (R Z349 u87 87) u103 103),(R (R Z349 u87 87) u103 103)⟩,Z1277,Z2252,Z3761⟩,⟨Z573,Z1441,(R u34 (R u18 Z2560 18) 34),Z3921⟩,⟨(R u80 Z810 80),(R u98 Z1732 98),Z3016,(R Z3993 u103 103)⟩⟩,⟨⟨⟨Z141,(R Z4084 u109 109),Z141,Z141⟩,(R u18 Z1083 18),Z2077,Z3525⟩,⟨⟨(R u65 Z440 65),Z4165,(R u65 Z440 65),(R u65 Z440 65)⟩,(R u82 Z1325 82),Z2275,Z3800⟩,⟨Z626,(R (R Z1496 u95 95) u125 125),Z2671,Z3938⟩,⟨(R u80 Z826 80),(R (R Z1795 u103 103) u115 115),(R u63 (R u61 Z3127 61) 63),Z4016⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4105 u103 103),(R u65 Z231 65),(R u65 Z231 65)⟩,Z1126,(R u98 Z2154 98),Z3614⟩,⟨Z512,(R (R Z1390 u95 95) u123 123),Z2341,Z3858⟩,⟨(R Z668 u109 109),Z1533,(R u117 Z2787 117),(R Z3957 u120 120)⟩,⟨(R u82 Z903 82),(R u98 Z1840 98),(R (R Z3224 u125 125) u128 128),(R Z4033 u87 87)⟩⟩,⟨⟨⟨Z303,Z4123,Z303,Z303⟩,Z1202,(R Z2220 u123 123),Z3680⟩,⟨Z544,Z1421,(R Z2380 u109 109),Z3902⟩,⟨(R (R Z746 u16 16) u47 47),(R u80 Z1644 80),(R (R Z2960 u123 123) u125 125),Z3973⟩,⟨Z951,(R u98 Z1942 98),Z3339,Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4055 u109 109),(R u65 Z24 65),(R u65 Z24 65)⟩,Z970,Z1959,Z3385⟩,⟨⟨Z310,(R (R Z4129 u109 109) u120 120),Z310,Z310⟩,(R (R Z1232 u87 87) u120 120),Z2227,Z3706⟩,⟨Z550,Z1427,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3907⟩,⟨(R u80 Z751 80),(R u34 (R u1 Z1666 1) 34),Z2990,Z3979⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4072,(R u1 Z104 1),(R u1 Z104 1)⟩,(R u82 Z1012 82),Z2052,Z3488⟩,⟨⟨(R Z377 u16 16),Z4149,(R Z377 u16 16),(R Z377 u16 16)⟩,(R u18 Z1290 18),Z2257,Z3769⟩,⟨(R u80 Z598 80),Z1447,(R u98 (R u82 Z2587 82) 98),Z3926⟩,⟨(R u80 Z815 80),(R u98 Z1740 98),(R (R Z3093 u59 59) u64 64),(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z186,(R Z4092 u115 115),Z186,Z186⟩,(R u18 Z1094 18),(R Z2115 u109 109),Z3543⟩,⟨(R u65 Z450 65),Z1337,(R u61 Z2295 61),Z3823⟩,⟨Z632,Z1503,(R u119 (R u117 Z2729 117) 119),Z3944⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1810 34),(R u61 (R Z3149 u53 53) 61),(R Z4021 u87 87)⟩⟩,⟨⟨⟨Z244,(R Z4111 u103 103),Z244,Z244⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2163 98),Z3619⟩,⟨Z519,Z1397,Z2367,Z3868⟩,⟨(R Z695 u16 16),Z1541,(R (R Z2884 u55 55) u64 64),Z3962⟩,⟨(R u82 Z912 82),Z1867,Z3317,(R Z4038 u103 103)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z4059 u115 115),(R u65 Z28 65),(R u65 Z28 65)⟩,(R u18 Z984 18),(R (R Z1983 u47 47) u55 55),Z3418⟩,⟨⟨Z317,Z4134,Z317,Z317⟩,Z1260,Z2233,Z3724⟩,⟨Z556,Z1432,(R u80 Z2476 80),(R Z3914 u120 120)⟩,⟨(R (R Z776 u95 95) u111 111),(R u98 (R u65 Z1692 65) 98),Z2997,Z3983⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4077,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1057,(R (R Z2061 u103 103) u120 120),Z3496⟩,⟨⟨Z402,(R (R Z4154 u115 115) u120 120),Z402,Z402⟩,(R u18 Z1302 18),Z2262,Z3787⟩,⟨Z618,(R u61 Z1466 61),(R (R Z2619 u55 55) u59 59),(R Z3930 u109 109)⟩,⟨(R u80 Z819 80),Z1751,Z3117,(R Z4009 u120 120)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4098,(R u1 Z205 1),(R u1 Z205 1)⟩,(R u82 Z1108 82),(R u34 Z2131 34),Z3572⟩,⟨Z460,(R (R Z1366 u31 31) u59 59),Z2330,Z3830⟩,⟨Z647,Z1515,(R u119 (R u117 Z2739 117) 119),Z3948⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1826 98),(R u61 Z3184 61),(R Z4025 u87 87)⟩⟩,⟨⟨⟨(R Z272 u2 2),Z4115,(R Z272 u2 2),(R Z272 u2 2)⟩,Z1187,(R (R Z2195 u47 47) u59 59),Z3639⟩,⟨Z524,Z1402,Z2371,Z3895⟩,⟨(R u80 Z709 80),Z1552,(R u61 Z2929 61),Z3966⟩,⟨Z922,Z1905,Z3324,Z4042⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4064,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u82 Z998 82),Z2016,Z3452⟩,⟨⟨Z328,Z4139,Z328,Z328⟩,Z1268,Z2241,Z3756⟩,⟨Z560,Z1438,(R Z2538 u115 115),Z3918⟩,⟨(R u80 Z807 80),(R u34 (R Z1729 u2 2) 34),Z3010,Z3987⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4081,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1077 18),Z2067,Z3519⟩,⟨⟨(R u1 Z421 1),(R Z4162 u120 120),(R u1 Z421 1),(R u1 Z421 1)⟩,(R u82 Z1319 82),Z2268,Z3794⟩,⟨Z622,Z1481,Z2653,(R Z3934 u115 115)⟩,⟨(R u80 Z823 80),Z1765,(R (R Z3122 u123 123) u128 128),Z4013⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4102,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u82 Z1119 82),(R u98 Z2148 98),Z3579⟩,⟨Z501,Z1375,Z2336,Z3848⟩,⟨Z658,Z1528,Z2767,Z3952⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1836 98),Z3221,(R (R Z4030 u87 87) u120 120)⟩⟩,⟨⟨⟨(R Z299 u66 66),(R Z4120 u120 120),(R Z299 u66 66),(R Z299 u66 66)⟩,Z1197,(R (R Z2217 u111 111) u123 123),Z3661⟩,⟨Z541,Z1411,(R Z2377 u109 109),Z3899⟩,⟨Z724,(R (R (R Z1629 u16 16) u31 31) u64 64),Z2948,Z3970⟩,⟨Z937,(R u34 Z1922 34),Z3333,Z4047⟩⟩⟩,⟨⟨⟨⟨(R u1 Z91 1),Z4068,(R u1 Z91 1),(R u1 Z91 1)⟩,(R u82 Z1008 82),Z2025,Z3463⟩,⟨⟨(R (R Z350 u87 87) u103 103),(R Z4145 u120 120),(R (R Z350 u87 87) u103 103),(R (R Z350 u87 87) u103 103)⟩,Z1280,Z2253,Z3762⟩,⟨Z574,Z1443,(R u34 (R u18 Z2561 18) 34),(R Z3922 u87 87)⟩,⟨(R u80 Z811 80),(R u98 Z1735 98),Z3017,(R Z3994 u103 103)⟩⟩,⟨⟨⟨(R Z165 u2 2),Z4085,(R Z165 u2 2),(R Z165 u2 2)⟩,(R u18 Z1087 18),Z2089,Z3536⟩,⟨⟨(R u65 Z443 65),Z4166,(R u65 Z443 65),(R u65 Z443 65)⟩,(R u82 Z1329 82),(R u61 Z2282 61),Z3810⟩,⟨Z627,(R (R Z1497 u95 95) u125 125),Z2673,Z3939⟩,⟨(R u80 Z827 80),Z1799,(R u63 (R u61 Z3128 61) 63),(R Z4017 u87 87)⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4106 u103 103),(R u65 Z232 65),(R u65 Z232 65)⟩,Z1135,(R u98 Z2157 98),Z3615⟩,⟨Z513,(R (R Z1392 u95 95) u123 123),Z2342,Z3860⟩,⟨(R Z669 u109 109),Z1534,(R u117 Z2788 117),Z3958⟩,⟨(R u82 Z906 82),(R u98 Z1841 98),(R (R Z3225 u125 125) u128 128),Z4034⟩⟩,⟨⟨⟨Z306,(R Z4124 u109 109),Z306,Z306⟩,Z1222,(R (R Z2221 u111 111) u123 123),Z3683⟩,⟨Z545,Z1423,Z2435,Z3903⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u80 Z1646 80),(R (R Z2961 u123 123) u125 125),Z3974⟩,⟨(R Z964 u87 87),(R u98 Z1943 98),Z3341,Z4051⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
