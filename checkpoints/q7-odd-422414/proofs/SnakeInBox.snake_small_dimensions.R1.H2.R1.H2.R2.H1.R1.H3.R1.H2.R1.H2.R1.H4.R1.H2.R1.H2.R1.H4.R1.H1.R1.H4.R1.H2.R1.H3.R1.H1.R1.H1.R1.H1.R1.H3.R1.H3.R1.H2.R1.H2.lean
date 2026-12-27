import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1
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
private def s2456446 : Store4 := (node (node (node (node (node (node (lf 548871) (lf 14630559834) (lf 548871) (lf 548871)) (lf 101717107974297) (lf 105181121517887267174711324) (lf 3342661)) (node (lf 10330428900450345598984) (lf 1581121) (lf 15503777959) (lf 3375481)) (node (lf 6715398561535624495238) (lf 6241755211) (lf 1666395090623021106) (lf 102265050841116)) (node (lf 32439284441139) (lf 1744981) (lf 1056893) (lf 123157516910646))) (node (node (node (lf 13356032135) (lf 15704342629) (lf 13356032135) (lf 13356032135)) (lf 9150449853405433594024) (lf 8265136760400524181660) (lf 3359067)) (node (lf 10478164998020239958036) (lf 581699) (lf 1925227) (lf 3383707)) (node (lf 15637881001) (lf 12322848423588720623686) (lf 68727597867093) (lf 12214255651)) (node (lf 8929061900174174208146) (lf 1540282755446358038) (lf 3482023) (lf 126456320278586))) (node (node (node (lf 1695889) (lf 138554706460786) (lf 1695889) (lf 1695889)) (lf 35738222026781) (lf 15101305041) (lf 3195235)) (node (lf 53330676293649) (lf 56630687948871) (lf 8389501005) (lf 119856431841296)) (node (lf 4094042157) (lf 53331750412305) (lf 9298262528114529304756) (lf 1876131)) (node (lf 1499191) (lf 15101141145) (lf 3211559) (lf 138551351017536))) (node (node (lf 14161436819) (lf 139100906021045) (lf 1876195) (lf 3408241)) (node (lf 1876137) (lf 1663051) (lf 7315726417) (lf 10201096216)) (node (lf 11745452199) (lf 63228026216531) (lf 68726792364093) (lf 14362722390)) (node (lf 1515577) (lf 53332555817045) (lf 3522875) (lf 15369617486)))) (node (node (node (node (lf 1204359) (lf 133055537627226) (lf 1204359) (lf 1204359)) (lf 136902151184567) (lf 123709890977949) (lf 3408207)) (node (lf 1286291) (lf 96718788228421268288241712) (lf 7047274569) (lf 3473785)) (node (lf 3288670247) (lf 100344827939109294114947084) (lf 134156727894226) (lf 117658213859356)) (node (lf 92484965266054652776169490) (lf 7852433429) (lf 8658034785) (lf 128655075131446))) (node (node (node (lf 110512261177481) (lf 16643981413) (lf 110512261177481) (lf 110512261177481)) (lf 34638710399019) (lf 6510338139) (lf 3490139)) (node (lf 14832607389) (lf 11953940565911115726914) (lf 1630362445917470762) (lf 3506559)) (node (lf 58827831877675) (lf 14027448523) (lf 112434676543674628493180980) (lf 12885426211)) (node (lf 7852171315) (lf 15101255893) (lf 3490065) (lf 138550948364346))) (node (node (lf 1695919) (lf 68723570860061) (lf 106993846205060452603936802) (lf 3408231)) (node (lf 417827) (lf 127007083520135) (lf 139104127639757) (lf 126453501706256)) (node (lf 12684992683) (lf 5436416017) (lf 1693423836756607080) (lf 15704809578)) (node (lf 34638441930791) (lf 1117015867118911640) (lf 3162411) (lf 15033172035))) (node (node (lf 46731190542357) (lf 139101174472885) (lf 1892455) (lf 3506545)) (node (lf 1026919682631073954) (lf 58829979639883) (lf 7047094321) (lf 123155503644696)) (node (lf 4362477613) (lf 102157552558725185994768402) (lf 14020102025498287898684) (lf 1876142)) (node (lf 35737953558569) (lf 68725718605909) (lf 3350935) (lf 136353267253326)))) (node (node (node (node (lf 1105927) (lf 15369764960) (lf 1105927) (lf 1105927)) (lf 106115288703129) (lf 139103322218709) (lf 3162451)) (node (lf 14698127507) (lf 96718788228420168508112928) (lf 8121032777) (lf 3375485)) (node (lf 7046832169) (lf 14832771277) (lf 1099011914909499570) (lf 15369207836)) (node (lf 133602945179827) (lf 1810645) (lf 8657838145) (lf 105565599039546))) (node (node (node (lf 24740957888523) (lf 128658296356966) (lf 24740957888523) (lf 24740957888523)) (lf 1414164371814629418) (lf 6376087631) (lf 3375457)) (node (lf 35736342732825) (lf 1745101) (lf 15772442827) (lf 10939924496)) (node (lf 102816082665643) (lf 13893198023) (lf 136905641320629) (lf 13825761358)) (node (lf 93091568025198314593337364) (lf 16711950551) (lf 3522845) (lf 119859653066816))) (node (node (lf 14027202705) (lf 68723839311901) (lf 1053968771944571042) (lf 3342697)) (node (lf 1466531) (lf 1646665) (lf 1067481769849749676) (lf 138548129792016)) (node (lf 15906250925) (lf 123709085573265) (lf 16712114409) (lf 16644333688)) (node (lf 11437260579666835947542) (lf 1558297154291458130) (lf 3391797) (lf 15704342595))) (node (node (lf 47830433718291) (lf 139100905971869) (lf 1612345848116297766) (lf 3424627)) (node (lf 10846928731713944436742) (lf 99739700883462732043010058) (lf 1657395038596497456) (lf 128653061865496)) (node (lf 4362477585) (lf 133605361361107) (lf 139104597278908) (lf 16644423800)) (node (lf 66524279136281) (lf 68725718605853) (lf 3473729) (lf 14362124374)))) (node (node (node (node (lf 1122439) (lf 136354475212896) (lf 1122439) (lf 1122439)) (lf 136902151184553) (lf 139103322218653) (lf 3424599)) (node (lf 1794235) (lf 12953551032) (lf 136904835915977) (lf 3473789)) (node (lf 15637749927) (lf 14832738445) (lf 66528306159701) (lf 136349911810076)) (node (lf 133602945163411) (lf 14832803989) (lf 3293443) (lf 119859250413626))) (node (node (node (lf 112160656195725) (lf 133056611369066) (lf 112160656195725) (lf 112160656195725)) (lf 103366643826858) (lf 12987084341976450695248) (lf 3490145)) (node (lf 53330676293661) (lf 1630279) (lf 8389501035) (lf 105562780467216)) (node (lf 1417261) (lf 5436465229) (lf 139104933028021) (lf 14631067738)) (node (lf 12685090997) (lf 16711868569) (lf 3260709) (lf 126456722931776))) (node (node (lf 5570453523) (lf 106115557187765) (lf 827491) (lf 3506539)) (node (lf 1417379) (lf 1646791) (lf 1892559) (lf 11678187544)) (node (lf 97318524510375) (lf 1728595) (lf 2072701) (lf 12483674170)) (node (lf 101167352135846) (lf 14832853203) (lf 3522871) (lf 117661569302606))) (node (node (lf 47832446984199) (lf 4362592315) (lf 15638257831) (lf 3277173)) (node (lf 127005875314855) (lf 119860593524939) (lf 64329148424243) (lf 10469269532)) (node (lf 106114751766673) (lf 133605361344659) (lf 1056831) (lf 12214362166)) (node (lf 66524816023593) (lf 53332555702301) (lf 3195205) (lf 133055269191766))))) (node (node (node (node (node (lf 548875) (lf 15369715802) (lf 548875) (lf 548875)) (lf 136901614297269) (lf 123709890978005) (lf 3162443)) (node (lf 12416393365) (lf 35738222010417) (lf 1044962122311188646) (lf 3408249)) (node (lf 8486285992611741450374) (lf 6241787981) (lf 134706483716307) (lf 105563585773596)) (node (lf 63225610018867) (lf 6241820755) (lf 8658067553) (lf 12214640694))) (node (node (node (lf 13745036271623) (lf 15705350250) (lf 13745036271623) (lf 13745036271623)) (lf 9150418326558640242840) (lf 9298167940976811344028) (lf 3391835)) (node (lf 12684861589) (lf 614467) (lf 59930565173323) (lf 3408255)) (node (lf 8560118009301034123400) (lf 1504253957957607498) (lf 68727597867061) (lf 12215148598)) (node (lf 1482805) (lf 1540282755446259734) (lf 3547567) (lf 128655343566906))) (node (node (node (lf 13892968593) (lf 138555109113976) (lf 13892968593) (lf 13892968593)) (lf 68723839311931) (lf 15101296848) (lf 3309923)) (node (lf 10625756950164750401552) (lf 47834057990151) (lf 8389500973) (lf 123154966773776)) (node (lf 7315267629) (lf 5436465169) (lf 9298276040562678857908) (lf 15435874339)) (node (lf 34638441930803) (lf 16711950489) (lf 3260711) (lf 13825065027))) (node (node (lf 15944596496403) (lf 139100906021037) (lf 1908965) (lf 3441009)) (node (lf 1482925) (lf 50033081294923) (lf 7315726385) (lf 113259898847256)) (node (lf 1433771) (lf 50033618214931) (lf 14020102025498824900700) (lf 14631157850)) (node (lf 35737953558581) (lf 53332555817037) (lf 3244349) (lf 126457662455886)))) (node (node (node (node (lf 1335431) (lf 136354072559706) (lf 1335431) (lf 1335431)) (lf 101717107875993) (lf 139103053766869) (lf 3440975)) (node (lf 1532061) (lf 96718788228421268288241696) (lf 7047274537) (lf 3506553)) (node (lf 3825541159) (lf 14027432139) (lf 134156727894194) (lf 119857237147676)) (node (lf 92487031301390908245950482) (lf 1745107) (lf 8658034753) (lf 133053121708086))) (node (node (node (lf 900812294115631238) (lf 16644874360) (lf 900812294115631238) (lf 900812294115631238)) (lf 11584834534455804051498) (lf 6510338135) (lf 3539291)) (node (lf 121508719730829) (lf 1679561) (lf 1630362445917274154) (lf 3539327)) (node (lf 58827831861259) (lf 14027448523) (lf 112434676557187076642734132) (lf 12886237248)) (node (lf 4094107701) (lf 16711868629) (lf 3211543) (lf 12885450816))) (node (node (lf 113261375783046) (lf 68723839311925) (lf 106994141352965631956762658) (lf 3424615)) (node (lf 811043) (lf 127008023109831) (lf 139104127639725) (lf 128652524994576)) (node (lf 15906218155) (lf 6510223377) (lf 13872528070710125199416) (lf 16241279011)) (node (lf 34638441930775) (lf 1794139) (lf 3244331) (lf 827459))) (node (node (lf 86321931657363) (lf 106115557073053) (lf 57731273482311) (lf 3539313)) (node (lf 1368103) (lf 50033081278475) (lf 1657395038865129552) (lf 10201374744)) (node (lf 3288702993) (lf 102158438020455122562727954) (lf 139104664395965) (lf 15436464230)) (node (lf 35737953558553) (lf 51133398294557) (lf 3375425) (lf 138552290541646)))) (node (node (node (node (lf 2617434119) (lf 126458870415456) (lf 2617434119) (lf 2617434119)) (lf 136902151184565) (lf 123709890928797) (lf 3277139)) (node (lf 14698373277) (lf 106115557171377) (lf 8121032745) (lf 3391869)) (node (lf 7046897705) (lf 15906513101) (lf 133605831098546) (lf 126454307012636)) (node (lf 133603213615283) (lf 2007253) (lf 3162371) (lf 12482797626))) (node (node (node (lf 95118293082253) (lf 133056342933606) (lf 95118293082253) (lf 95118293082253)) (lf 103916399648939) (lf 6376054863) (lf 3408225)) (node (lf 53328528777241) (lf 1876173) (lf 15772442795) (lf 11678122000)) (node (lf 129205167038635) (lf 1695943) (lf 139104664576213) (lf 14362001443)) (node (lf 12416622771) (lf 15101255833) (lf 3293473) (lf 123158187999296))) (node (node (lf 936845489248239752) (lf 68723570810909) (lf 1089997568963535010) (lf 3359083)) (node (lf 1859747) (lf 7047028807) (lf 1925351) (lf 85772107743256)) (node (lf 12684992653) (lf 123709085556881) (lf 16712114361) (lf 16912449571)) (node (lf 11437260579116744491030) (lf 1558297154291458122) (lf 3359031) (lf 16241279043))) (node (node (lf 30238247673863) (lf 139100905906333) (lf 1612345848116068390) (lf 3473779)) (node (lf 10847144904496058220550) (lf 120410416455883) (lf 1990771) (lf 133051108442136)) (node (lf 106114751783085) (lf 133605361377491) (lf 139104060407996) (lf 16912859260)) (node (lf 35737953542169) (lf 68725987057749) (lf 3522881) (lf 15369683030)))) (node (node (node (node (lf 11208302727) (lf 138553498501216) (lf 11208302727) (lf 11208302727)) (lf 136902151184537) (lf 139103053717661) (lf 3473751)) (node (lf 14698373267) (lf 12953551024) (lf 136904835915945) (lf 3506557)) (node (lf 12416589993) (lf 8707854109071898132620) (lf 66528306159669) (lf 138548935098396)) (node (lf 133603213598867) (lf 1761367) (lf 3326211) (lf 123157785346106))) (node (node (node (lf 112161730035853) (lf 136355146301546) (lf 112161730035853) (lf 112161730035853)) (lf 1548349) (lf 12987084341976450695200) (lf 3514795)) (node (lf 35736342700049) (lf 47834058006599) (lf 7315742797) (lf 9664225296)) (node (lf 3288703019) (lf 53331750412361) (lf 9298276040563618513108) (lf 15033172003)) (node (lf 16443187381) (lf 16711950549) (lf 3309861) (lf 128655746220096))) (node (node (lf 1220755) (lf 106115557187757) (lf 860261) (lf 3178861)) (node (lf 1482915) (lf 1712329) (lf 1892527) (lf 100065759117336)) (node (lf 11879702695) (lf 50033618231379) (lf 68727329366109) (lf 12886327360)) (node (lf 12349530290) (lf 14698569931) (lf 3359035) (lf 119860592590926))) (node (node (lf 10256632912558071889926) (lf 4362592311) (lf 15504007367) (lf 3309941)) (node (lf 100617059360903) (lf 128656686547147) (lf 1666395641519816786) (lf 10940022812)) (node (lf 106114751733905) (lf 981902380739747986) (lf 778303) (lf 113261912113206)) (node (lf 66524816023577) (lf 68725987057693) (lf 3227973) (lf 136353804124246))))) (node (node (node (node (node (lf 548883) (lf 126458467762266) (lf 548883) (lf 548883)) (lf 106115288719529) (lf 123709890977997) (lf 3375437)) (node (lf 12416393353) (lf 35738221944865) (lf 1908841) (lf 3424633)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 134706483585203) (lf 10469531676)) (node (lf 32439150206995) (lf 7852433491) (lf 8658067521) (lf 15369420854))) (node (node (node (lf 22541666230281) (lf 16241279077) (lf 22541666230281) (lf 22541666230281)) (lf 9150449853405299277976) (lf 9298167940976811278492) (lf 3440987)) (node (lf 14832345237) (lf 680003) (lf 59930564976683) (lf 3441023)) (node (lf 1400875) (lf 1504253957957607494) (lf 66528305913909) (lf 12482723875)) (node (lf 3825639475) (lf 12617996332616565440534) (lf 3383707) (lf 133053390143546))) (node (node (lf 1433735) (lf 68723570860085) (lf 1859683) (lf 3342691)) (node (lf 319523) (lf 56630151012359) (lf 7315497005) (lf 9664503824)) (node (lf 7315365933) (lf 6510223437) (lf 2039929) (lf 15436374118)) (node (lf 31339772796967) (lf 1117015867253227720) (lf 3309863) (lf 14362001475))) (node (node (lf 46732801122323) (lf 139100906021021) (lf 1941733) (lf 3457393)) (node (lf 1876141) (lf 58829174317131) (lf 8657936465) (lf 117657945423896)) (node (lf 1433767) (lf 63227757748243) (lf 14020102025498824900668) (lf 15033811040)) (node (lf 31339772813337) (lf 68725987057755) (lf 3211583) (lf 128656685744206)))) (node (node (node (node (lf 1335443) (lf 138553095848026) (lf 1335443) (lf 1335443)) (lf 136901614297257) (lf 139103053766861) (lf 3457359)) (node (lf 1794205) (lf 96718788228421268288176160) (lf 66527500755017) (lf 3187075)) (node (lf 7046766631) (lf 14832738507) (lf 134156727763122) (lf 123155772080156)) (node (lf 102816619602099) (lf 14832804051) (lf 1056865) (lf 136351656640566))) (node (node (node (lf 900812294652502150) (lf 16912449637) (lf 900812294652502150) (lf 900812294652502150)) (lf 1414164371881812018) (lf 6510338127) (lf 3244381)) (node (lf 990895282651824268) (lf 1745097) (lf 1630361895557480490) (lf 83572547584016)) (node (lf 10994520700901422022666) (lf 14027448519) (lf 139104933028083) (lf 1335363)) (node (lf 7852204085) (lf 14430150809) (lf 3424537) (lf 113262583201856))) (node (node (lf 10035389090458612408328) (lf 35738221912093) (lf 106994141370980030466244642) (lf 3457383)) (node (lf 1368227) (lf 127008023044231) (lf 130307900154029) (lf 133050571571216)) (node (lf 12685025453) (lf 123709085573325) (lf 1693423836756607032) (lf 16241680498)) (node (lf 30239992635415) (lf 51133398278219) (lf 3162419) (lf 1876035))) (node (node (lf 954862087250813074) (lf 139101174472877) (lf 56631493189671) (lf 3359091)) (node (lf 56628540153895) (lf 58829174300683) (lf 1657395038865129520) (lf 15369175064)) (node (lf 35737416572945) (lf 120410953392339) (lf 139104597410012) (lf 15704899690)) (node (lf 66524816023607) (lf 68725718605901) (lf 3408193) (lf 119861129461846)))) (node (node (node (node (lf 4764917767) (lf 128657893703776) (lf 4764917767) (lf 4764917767)) (lf 136901614280857) (lf 139103322218701) (lf 3359063)) (node (lf 1532051) (lf 106115490054320) (lf 7047028777) (lf 3416479)) (node (lf 11879653543) (lf 14027432077) (lf 2007157) (lf 128653330300956)) (node (lf 102816619585683) (lf 1745045) (lf 3187075) (lf 113262180548666))) (node (node (node (lf 112710479126669) (lf 136354877866086) (lf 112710479126669) (lf 112710479126669)) (lf 12685107379) (lf 1843297) (lf 3440993)) (node (lf 35736342732817) (lf 1876181) (lf 1062978719843958954) (lf 100065222246416)) (node (lf 837765199746654370) (lf 1712209) (lf 139104664576181) (lf 14362632278)) (node (lf 12685058227) (lf 16711868617) (lf 3178789) (lf 12885729344))) (node (node (lf 3422740499) (lf 68723570745373) (lf 1089999767986790562) (lf 3391851)) (node (lf 10773348927599370633250) (lf 4899528713) (lf 1925327) (lf 10200834072)) (node (lf 15906349229) (lf 123709085524113) (lf 16712016057) (lf 16912769148)) (node (lf 101717107957927) (lf 1558297154224275530) (lf 3408183) (lf 16643981379))) (node (node (lf 47830433718279) (lf 7084401006900703232156) (lf 1612345298024710182) (lf 3506547)) (node (lf 100617059377319) (lf 129207314784459) (lf 64329148555347) (lf 136349643374616)) (node (lf 106114751783081) (lf 120410953375891) (lf 1139544861982818492) (lf 102266795671606)) (node (lf 66524816023605) (lf 53332555767837) (lf 3547567) (lf 126458199326806)))) (node (node (node (node (lf 1368199) (lf 15435874405) (lf 1368199) (lf 1368199)) (lf 136901614182553) (lf 139103053652125) (lf 3490135)) (node (lf 119859250954386) (lf 12953518256) (lf 1049465172316979368) (lf 3539325)) (node (lf 11879653513) (lf 1695823) (lf 68727329415253) (lf 1425443)) (node (lf 6863008549520194945170) (lf 52232641470487) (lf 3350935) (lf 12483076154))) (node (node (node (lf 1187975) (lf 138554169589866) (lf 1187975) (lf 1187975)) (lf 35738222026805) (lf 106390194929471084095471648) (lf 3539297)) (node (lf 53328528744465) (lf 56630151028807) (lf 7315742765) (lf 113259361976336)) (node (lf 4094009387) (lf 5436465225) (lf 9298276040563618513076) (lf 15033720928)) (node (lf 12685058197) (lf 15101239449) (lf 3326245) (lf 133053792796736))) (node (node (lf 1466515) (lf 106115557187741) (lf 893029) (lf 3285391)) (node (lf 1417385) (lf 1908937) (lf 1695919) (lf 102264782405656)) (node (lf 11879702695) (lf 63228026200147) (lf 68727329366077) (lf 1425475)) (node (lf 12349530278) (lf 120960977617098) (lf 3391803) (lf 123159127523406))) (node (node (lf 1253401) (lf 4228341815) (lf 15504007335) (lf 3342709)) (node (lf 127005875364007) (lf 1679437) (lf 1666395641519816754) (lf 11678220316)) (node (lf 797232803100295312) (lf 1089988771796639890) (lf 210015311609918) (lf 117659958689846)) (node (lf 66524279021593) (lf 68725718556701) (lf 3260741) (lf 138552827412566))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 128657491050586) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 106115288719513) (lf 139103322218715) (lf 3359055)) (node (lf 101165338624136) (lf 35737953509409) (lf 8121032807) (lf 3449251)) (node (lf 1384489) (lf 7315628109) (lf 133605898215603) (lf 113260167282716)) (node (lf 63225878470707) (lf 7852499029) (lf 1056889) (lf 126456051843126))) (node (node (node (lf 40133852274697) (lf 16242221170) (lf 40133852274697) (lf 40133852274697)) (lf 1531963) (lf 9298154428528259072156) (lf 3473755)) (node (lf 12684861581) (lf 811075) (lf 1630362445917470794) (lf 3473791)) (node (lf 32438613270539) (lf 1504253957890457670) (lf 112434528969722038816768052) (lf 12483584058)) (node (lf 4094074931) (lf 14430126278) (lf 3375377) (lf 136351925076026))) (node (node (lf 1695879) (lf 68723570860077) (lf 63229100089443) (lf 3359079)) (node (lf 352291) (lf 56630687883271) (lf 110016824868412175078228012) (lf 15369109520)) (node (lf 11879686315) (lf 6510223433) (lf 66528306077753) (lf 15704342563)) (node (lf 31339772796951) (lf 1117010369560772760) (lf 3326247) (lf 14630469699))) (node (node (lf 29139004497941) (lf 106115557138589) (lf 2007269) (lf 3482023)) (node (lf 1876149) (lf 58829979623499) (lf 7315529777) (lf 119856968712216)) (node (lf 1450033) (lf 63228026183699) (lf 14020102025498824769596) (lf 1425509)) (node (lf 66524279136309) (lf 53332555816989) (lf 3309887) (lf 133054732320846)))) (node (node (node (node (lf 10872832134) (lf 15033213024) (lf 10872832134) (lf 10872832134)) (lf 136901614297241) (lf 139103053766813) (lf 3490127)) (node (lf 12550643859) (lf 96718788228421268019740704) (lf 66527500754985) (lf 3219847)) (node (lf 3825606697) (lf 15906480331) (lf 1099011914909499570) (lf 10469810204)) (node (lf 100617462112403) (lf 16443416787) (lf 1056833) (lf 138550679928886))) (node (node (node (lf 5033517067) (lf 16913309820) (lf 5033517067) (lf 5033517067)) (lf 1414164371881812010) (lf 6376087639) (lf 3318163)) (node (lf 18143888220177) (lf 1876169) (lf 15906726115) (lf 85771570872336)) (node (lf 10994736873683535806474) (lf 1712335) (lf 136905641320661) (lf 13825064995)) (node (lf 7852236853) (lf 15101255881) (lf 3522841) (lf 117660629778496))) (node (node (lf 11879456905) (lf 68723839311917) (lf 133606435250403) (lf 3506535)) (node (lf 1400995) (lf 1035941177416278150) (lf 139104127393965) (lf 136349106503696)) (node (lf 11879686285) (lf 123709085573321) (lf 1693423836756508728) (lf 16643981347)) (node (lf 11437260579666835947558) (lf 12765570287955625001034) (lf 3277107) (lf 15435874371))) (node (node (lf 954862087519248530) (lf 139101174472861) (lf 1612345848116297798) (lf 3391859)) (node (lf 56628540137479) (lf 58829979607051) (lf 1657395038864932912) (lf 126454038577176)) (node (lf 4362477609) (lf 133605092925651) (lf 139104597409980) (lf 16241770610)) (node (lf 66524279136297) (lf 51133398229021) (lf 3440961) (lf 123159664394326)))) (node (node (node (node (lf 4765048839) (lf 133055940280416) (lf 4765048839) (lf 4765048839)) (lf 106115288604825) (lf 123709890863261) (lf 3408215)) (node (lf 1794195) (lf 106115490054320) (lf 108807751456828358694338600) (lf 3441021)) (node (lf 12416524455) (lf 15906611405) (lf 68727597867123) (lf 133051376877596)) (node (lf 133603213631667) (lf 16443482325) (lf 3195139) (lf 117660227125306))) (node (node (node (lf 112711552966797) (lf 138553901154406) (lf 112711552966797) (lf 112711552966797)) (lf 12550824107) (lf 53332555735073) (lf 3473761)) (node (lf 53328528777233) (lf 125358554317000) (lf 1941613) (lf 102264245534736)) (node (lf 1053937981860438178) (lf 53331750412365) (lf 139104933028053) (lf 14630469667)) (node (lf 16443154611) (lf 14430052505) (lf 3195173) (lf 15369502784))) (node (node (lf 5570224147) (lf 95507501207548606221221916) (lf 1876069) (lf 3457387)) (node (lf 1384611) (lf 7047094345) (lf 1925295) (lf 10939990040)) (node (lf 8707709976289488486540) (lf 941365585509941392) (lf 136905574121656) (lf 12215238710)) (node (lf 101167352135846) (lf 121510733439179) (lf 3424567) (lf 16912449603))) (node (node (lf 47832447000599) (lf 9298010295745849426076) (lf 15638257891) (lf 3178869)) (node (lf 100616656707719) (lf 129207314800843) (lf 64329148555315) (lf 138548666662936)) (node (lf 106114751783057) (lf 133605092909203) (lf 1056863) (lf 105565330604086)) (node (lf 66524279119897) (lf 68725987057741) (lf 3178821) (lf 128657222615126)))) (node (node (node (node (lf 1630343) (lf 15436914790) (lf 1630343) (lf 1630343)) (lf 7084382990303170461848) (lf 9298167940976811344076) (lf 3539287)) (node (lf 1286173) (lf 106115490054320) (lf 1117020815994978472) (lf 3359103)) (node (lf 15637815465) (lf 44535523139655) (lf 68727329415221) (lf 1425571)) (node (lf 8929043885775664726162) (lf 1540282755446358086) (lf 3449251) (lf 15369453626))) (node (node (node (lf 1433745) (lf 136355683172466) (lf 1433745) (lf 1433745)) (lf 35738222026797) (lf 12987084341976450596896) (lf 3162467)) (node (lf 53330676293657) (lf 56630687899719) (lf 68726792478765) (lf 117657408552976)) (node (lf 7315234859) (lf 6510223439) (lf 9150688575524852891828) (lf 1876003)) (node (lf 16443220149) (lf 16711950537) (lf 3162407) (lf 136352327729216))) (node (node (lf 1728659) (lf 139101174472891) (lf 958565) (lf 3375473)) (node (lf 1482921) (lf 1646729) (lf 128658297176238) (lf 105563317338136)) (node (lf 1450159) (lf 63227623530515) (lf 68727329235005) (lf 13825851470)) (node (lf 12282380454) (lf 1810525) (lf 3440955) (lf 13825253454))) (node (node (lf 10330428900450345598996) (lf 1432179870104240182) (lf 127008828350631) (lf 3252619)) (node (lf 127005875298439) (lf 5436448843) (lf 1666395641519685682) (lf 100066027552796)) (node (lf 1466419) (lf 1089990970819895442) (lf 8658067577) (lf 119858981978166)) (node (lf 106115288719541) (lf 68725718491165) (lf 3293509) (lf 123159932829786))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x211635981710eb5 0x211e19f842d0641 0x212615082a708dd 0x212e06280cb08e1) (w 0x13c2426c2db056d 0x1a84323484f908a 0x204c243881890a3 0x215635085ea90a7)) (q (w 0x1a122f9c5a30be5 0x21662f788578d0e 0x216e34286870cc5 0xada42ec171051d) (w 0x121c3b5485f876e 0x218e13d875690c3 0x219634286870c69 0x121c2a44867887e))) (q (q (w 0x169434f857c90d3 0x21b6350868090d7 0x1a7a437c6a10c61 0x15f431888718d42) (w 0x1a0243ac43f10e7 0x21a4237887790a2 0x1a842ed4879890e 0x21ee1a586c88bb7)) (q (w 0x3542ff862f0b75 0x1684326487d8552 0x76a440c47510ff 0x21c43404883822e) (w 0x2216434857d10e3 0xf72443c86d0ba5 0x7840ed488985ee 0x2236185884c9117)))) (q (q (q (w 0x1a7c447c6a10cbd 0x16a631d85a89123 0x1c62449c6a90af9 0x2f421f48958482) (w 0x9ec3ba48978696 0x121c427489984f2 0x226e13c8758909f 0x3a44ec631087d)) (q (w 0x173244fc0d10336 0x62c2da85cd8d1a 0x90c144418b81aa 0x228e0dd85429143) (w 0x15fc29182450ac9 0x13ac4478646914b 0x153c42d84ec914f 0x22a62bf84b9090e))) (q (q (w 0x15ba455c1b30339 0x17aa456c1490296 0x101c3e048af8bb6 0x1432458c7b10f66) (w 0x84407448b38a5a 0x1a4c34a8632916b 0x22e639a800e916f 0x1d5c45dc0490ef5)) (q (w 0x22fe391800e917b 0x1a42460c755001d 0x9e414648c38b4a 0x231e31d8638918b) (w 0x183a464c6670c19 0x167c2eb460f8c76 0x1a4c34a85ec8baf 0x1882466c28d1197))))) (q (q (q (q (w 0x234631888cf8d42 0x1772469c26f0159 0x16443cd45dd8d2a 0x1ce400748d58f22) (w 0x235e46786908e73 0x3a46cc72b001d 0x1c9c00748db8e7a 0x9da46fc08911bb)) (q (w 0x238614c829d029a 0x238e202834f056d 0x110a472c6a50af9 0xadc20a88e7869a) (w 0xada474c3c1077a 0xa6a475c4150822 0x23b6136857302a2 0x217a45ac2171169))) (q (q (w 0x10cc3f6485f875a 0x23a43ec48ef8862 0x119c13a856e91e3 0x23ce07280e708ca) (w 0x1eb447ac4dd0eb5 0x23e61a682b691ef 0x23ee3be842f0efd 0x23f63f9842f1005)) (q (w 0xadc47fc741001d 0x240e04b800e9203 0x10c421987350fda 0x174e35085d2920b) (w 0x17aa483c8590a99 0x5fc11649098ba6 0x1194233856c9217 0x110c1ee888d121b)))) (q (q (q (w 0x1a1c30c490f880e 0x244e35086149223 0xc4c2b649158d02 0x246615b853f122f) (w 0x21a48dc6670d4d 0x2444305491d840e 0x24860b9829a923f 0x7b43fd492384da)) (q (w 0x77a492c7af0efa 0x103415b492781fa 0x24ae48986309253 0x2062496c6950d25) (w 0x24be3c087b303da 0x97c41787551169 0x5cc074493184b6 0x20bc3aa87731267))) (q (q (w 0x1c8c12d88b4926b 0x1d6249bc7750f0a 0x1c9c3cf88b502e6 0x24d40ba87729273) (w 0x1fcc39a80e8926b 0x24ee2fb82a88e6b 0x24f606780d10471 0x24fe23284670add)) (q (w 0x3a245ac93d116a 0x22d43aac82f0eaa 0xa6a45ac211042e 0x1ea4074893d84da) (w 0x85c393879f1272 0x16742de47278422 0x25446c459d81aa 0x24ca4a0c7910b7b)))))) (q (q (q (q (q (w 0x119c285493382ea 0x254007494388c2 0x77a391c723128b 0x1ce24a3c0cd01a2) (w 0x3a4a4c099012a 0x17524a5c1db00ba 0x14b428545d58bba 0x253e4618606929b)) (q (w 0x18c44a8c6a10c0d 0x188a4aac32512a7 0x256630b89578d2a 0x15fc3df495b87a2) (w 0x163c3df495d8b0a 0x163440c495f8b0e 0x16243df49618b0e 0x162c40c49638f66))) (q (q (w 0x24f24b1c9630b22 0x206c3b280e91266 0x76239ec73d1022 0x76249ec0cd01a2) (w 0x24f4499815d036a 0x16c051806e9267 0x24741ca81bd127b 0x20124b2c2070532)) (q (w 0x25a6419896786c2 0x25ae12182410e35 0x15f414688550d3d 0x1e84120871290ab) (w 0x1bf4128877292db 0x25c6243847292df 0x3a4b9c71f001d 0x2940374975928e)))) (q (q (q (w 0x3a052c05b0732 0x111c40a43998e62 0x118423385088e63 0x25e6066810292ef) (w 0x8e24bdc63b0d51 0x155a4bec259031a 0x76a4bfc46308ce 0x16843324981832a)) (q (w 0x206c1f887fe9307 0x1a8432949858e1a 0x37407182228ca7 0x19c63438670930f) (w 0x1a8433645df8bbe 0x1d7a4c5c5eb1313 0xa2a4c6c399008a 0x230c33648cb9196))) (q (q (w 0x263e0dc82769187 0x1a5a4c8c6810a9d 0x167e34285670b3e 0x158c4c9c92d0d05) (w 0x22bc11649958a96 0x1ffa4ccc28b132f 0x164a4cdc7dd0862 0x14642a6499d8d1a)) (q (w 0x268634a866e933f 0x268e27e89890d01 0x19b42d286810a99 0x221c2a6466d8aee) (w 0x19b427f839d03a2 0x19221cec57b0aee 0x21a336c66f0d2a 0xb7c015466f809e))))) (q (q (q (q (w 0x20ec0f687ba910f 0x269e0bf81d6934b 0x164e2ca8593000d 0x13fa2cac92d0cc1) (w 0x25c46d49a98a2e 0x7ac0f686f49357 0xa2c457822e935b 0x22be2bd85770486)) (q (w 0x26be3ab81ed0eb5 0x266c214842d0fb5 0x168e2d185e09337 0x114a4d8c1f10dcd) (w 0x1a42229c0d308c2 0xfec2b149b38bb6 0x61c28b839c936b 0x26de0f6828e873b))) (q (q (w 0x181a4dcc4870a9d 0x16842f8488f911e 0x26ee28a856c8b43 0x15ec2bb82411331) (w 0x16862d08664937b 0x26fe28a823b0ae1 0x24a24e0c1871379 0x270e1ee89298816)) (q (w 0x7424e2c3930a7d 0x15c2484c28b1212 0x199c32b49c78a2a 0x15cc0df856c8caf) (w 0x15b40df853e9393 0x61c11649cb8ae6 0x195634a8654939b 0x273e46d842d0731)))) (q (q (q (w 0x8aa4e8c4b70ae5 0xe5c2b949d38b46 0x1846346861093ab 0x180a4ebc5150a99) (w 0x145c3f546038d1a 0x238e20188e293b3 0x276e023804912e5 0x21724eec2df00a5)) (q (w 0x26e242ec57b0aee 0x12e42b449df8aee 0x278e489865e93c3 0xb3a4f2c1f10f7d) (w 0x27a61d389e785b2 0x13ba4f5c88d0885 0x1a1c32549ed8972 0x220e441897893df))) (q (q (w 0xf724f8c405056d 0x92438149f3880a 0x8601083a693eb 0x240a4fbc391056d) (w 0x21b430349f98e56 0x21b61c982b68c0f 0x27ee1c982df056d 0x27f61d483af056d)) (q (w 0x8924ffc3bf056d 0x1143ad4a0181ba 0xe9c1ba8a0391b2 0x10cc3d784310f62) (w 0x240a502c8f50f5a 0x1ec43958a05003e 0x1cae47a87ad0862 0x27c247ac1b504e9))))))) (q (q (q (q (q (q (w 0x135c3ad49f18806 0x1ee422387ba940b 0x23e61a788f8940f 0x124504c09712e5) (w 0x45c4bc4a0b808e 0x283e44181de941b 0x200a36bc6d7001d 0xa6a508c7e10862)) (q (w 0x5f4509c29d0372 0x13c250ac0df01c6 0x1a442b44a178cc6 0x10c43b145a58b4a) (w 0x1c4ce85f69433 0x9c01185f78552 0x1fc040806900c6 0x28643af4023815e))) (q (q (w 0x6740da8298933b 0x135c2284a199156 0x6fc2a14a1b89b6 0x10c44054a1d8ad6) (w 0x286c2854a1f8fd2 0x142a510ca15036a 0x288e50d89451432 0x289612f825d084d)) (q (w 0x17c513c0d7001d 0xa6c1d381b90446 0x136c0af82cf053a 0x27f41a9804b0766) (w 0xcbe19782db1422 0x17c1bf80d71445 0xe9c0dc82231146 0x57c167829d0536)))) (q (q (q (w 0x10c41cc40d789b6 0x10c43af4a238e72 0x23ac06b899c9453 0xecc22183911422) (w 0x25ca06bc32f075e 0x137419983a700be 0x5944bc40d781ae 0x8141d381df0902)) (q (w 0x251c4a5805f00ba 0xec406b432f92ea 0x57c14d40d7865e 0x24640258277065f) (w 0xb6c47c83b106a6 0x36c3a0844313fa 0x23448183d901b2 0x251e1b683730132))) (q (q (w 0xa6c14c811b0445 0x261c0a6829c9457 0x35a516ca2b04ee 0x1d044814947928e) (w 0x35c20289fd0e83 0xb6c1d489009207 0xf74221830b012e 0x35e06b89471206)) (q (w 0x240e51681a103bd 0xec44fe8a15121a 0x246448149478766 0x110c4a382b3142a) (w 0x264046837307b2 0xebc1d983b10716 0x251e13580ac9207 0x28b63bf84310ef5))))) (q (q (q (q (w 0x28be37184310dcd 0xf41d389031339 0x240058045003a 0x35e06b8047003e) (w 0xf1a481c19703bd 0x28ce1558a318562 0x23bc3ed842f0fb1 0xe4c268856c91df)) (q (w 0x13743b04a35856e 0x28e606b8a3791de 0x28e421784dd0ec5 0x1f8251cc0d711de) (w 0x1d8251dc7f30866 0x135c51ec75f0866 0x290604b8a38947f 0x290e1cc84331171))) (q (q (w 0x3a413b82050531 0x291e0a68298948b 0x1143b04a49853a 0x35c526c8b91497) (w 0x10cc4c640d79482 0x110a06bca4101ae 0xe4c2b6498d85b6 0x292408f817c9483)) (q (w 0xf72527c29d0aae 0x282c06b4a518716 0x10cc3fb40d79472 0x10cc35e4a398fca) (w 0x10bc3b14a538d7e 0x10bc3734a558ec2 0xfc42b44a578dca 0x114252cc5770972)))) (q (q (q (w 0xa415b445188c2 0x10b43b2402981c2 0xac42124a5b8ebe 0xd2c21f44238846) (w 0x297631d8668884b 0x25ca52fc3970a11 0x2312530c05d003a 0x101c2b84997932e)) (q (w 0x299616c83a694c7 0x144a533c5710ee5 0x63c0ed4a69832e 0x29b61a9844294d7) (w 0x21c62be88710a99 0x21cc21d4a6f8a2e 0x29ce4ab86a294e3 0x17da53ac57d079e))) (q (q (w 0xf7253bc2e305d6 0x94414542fb85f6 0x241c1454a798b0a 0x163c2be49078b16) (w 0x16943104a7b90c6 0x254c21c45a5879e 0x129a310c33f0646 0x24ac21f4a7d8972)) (q (w 0xd6c2fb492b8746 0xef415b4a7f86c6 0xeec4ff4a818782 0x6dc0df823893ff) (w 0x121c433854e9507 0x14c00c802c90cf 0x2a1616583a6805b 0x2a1e1e888d10875)))))) (q (q (q (q (q (w 0x142a52eca5d0c71 0xd1c2754a89832e 0x5fc2864a8b8912 0x10fc4a98320951b) (w 0x2a3628a8a8c951f 0x2a463ad821901d1 0xa62549c33f09d5 0x25ec30e4a9584de)) (q (w 0x1a8c2be497b8afa 0x2a661fd8a70952f 0xf9c3b982650df9 0xf945338a9b87ca) (w 0x97414c4a6787be 0x1a4c34a86a2953b 0x158c550c57d153f 0x180630082a89547))) (q (q (w 0x11bc2be891b0c99 0x21dc2a7491b890e 0x2a963b5848708de 0x1422453c8a708dd) (w 0x24aa553c393095e 0x10e2495c077017e 0x1872437c69f10de 0x2a7c2b44aa98c76)) (q (w 0x168c3554a9f8afa 0x8c62be82311557 0x121c434885b09d5 0x97c3ac4aad8ed6) (w 0x15f4557c75b04fa 0x1762558c75714f6 0x74435585d98bea 0x1dc0f88ab38afa)))) (q (q (q (w 0x2ade12486fc956b 0x29c255cc4d50ebd 0xf43594abb817e 0x2afe124822c957b) (w 0x10e2560c33f1559 0x1d6a561c4eb14ba 0x1a1c3124ac590c6 0x1d62563c3d30d0a)) (q (w 0x2b2611d82490472 0x1da42c689ff0ec9 0x1d7c19f84389597 0x1a4c34a863309aa) (w 0x1424566c5150ac6 0x1aca567c7730b02 0x12bc5674ad18082 0x1dcc1f28429096e))) (q (q (w 0x1da455382b70992 0x6cc53d8a90959f 0x121431d85570d52 0x1c7c21c8ac30c72) (w 0x12145614a7b8ed2 0x1d92548c20d0aae 0xc5c1898acf0886 0x2b3e5538769056e)) (q (w 0xc3c56783dd0ec5 0x1da455382b7062e 0x16342828a7a954f 0x2b362c68acc94f7) (w 0x2b342578a7b0a15 0x12dc26a875f067e 0x2a440744a7b954e 0x2a462c685050322))))) (q (q (q (q (w 0x1a4c34a86330871 0x2a4428585150ac6 0x12bc26a875f067e 0x2a9c25b87690e3e) (w 0x234421e46938b1a 0xf943498a7a91a3 0x10a426484cd0ee6 0x1a4e1c582b6899b)) (q (w 0x13365538769099a 0x1994333862707a1 0x13543af833f09d6 0x1dcc1f2858d0852) (w 0x2a9c1ac84b70992 0x1d942668771090e 0x278c1cf46658ed6 0x163419f82c109d6))) (q (q (w 0xadc1b787611572 0x13343b884870cca 0x2a9c1ac84b70ed2 0x13363b284290ed6) (w 0x1864343860b0649 0xcfc215839f0ccb 0xd6426a875f0582 0xdcc3b0876b154e)) (q (w 0x1d9455384cd0ec6 0x278e04c8758899b 0xc5c53dc3130885 0x2246448857c9523) (w 0x13324a2c03d1289 0x2a9c3b486931522 0x1a4e14d875a899b 0x762548c48708dd)))) (q (q (q (w 0x6442854aa7840a 0x17ec1544acd8a62 0x133626984cc8bf7 0x3c567c01f074d) (w 0xb3c1d34ad38e3e 0x2b4e26a8ad30012 0x278a56ac52d0ad9 0x226c3ad49e384fa)) (q (w 0x2b662a981da95af 0x1dcc3b288eb15a9 0x2b6e3b485810b1a 0xcfc4aac9550871) (w 0x1dac26a875f0582 0x21ba56ec7610856 0x255256fc33f0856 0x2b8619f82c10856))) (q (q (w 0xc9256ec3e515b9 0x10ac35386670c1a 0xb0419f857d15c7 0x1d8c4f184d50ebe) (w 0x1dac3b0842b15ba 0x29dc1e94add8eae 0xd8c1ad807915cb 0x1c743ae839f0746)) (q (w 0x1a8c34a86230ece 0xb0435286870c32 0x1bf203cc33d0ed6 0xf7c1f8831b006a) (w 0xcd41a186b300f2 0x2b9e1608324806b 0x2ba635386670c1a 0x27aa575c76b0afa)))))))) (q (q (q (q (q (q (q (w 0x2bac03c803507be 0xd63b482b70afa 0x1c7c1a189450d65 0x1dc33283a280f3) (w 0x1e416083c30db2 0x1dac01a827d0eb2 0x28f43af87570ec2 0x2b4c56e876509aa)) (q (w 0x27ca01ac4cd15b6 0x19963b1807985ea 0xadc56e8765006a 0x133456d8ad30ed2) (w 0x1d7c56f8ab0806b 0x105426a8a550eca 0x2b542b783df1252 0xadc01a87730a5a))) (q (q (w 0x2b6c56987610ed2 0xb045714035899a 0x46424e4945867e 0x27ce570875e8233) (w 0x1dac2668adb09aa 0x77256ec3e50ec2 0x8240ed8adf94c2 0x15f404c889b0eb6)) (q (w 0x1d7c4a287610856 0x1d8456e876309aa 0x1dac2668adb15a6 0x1d45724945806a) (w 0xe8c36c836306b6 0x1d7419e83c3073e 0x1a5431187670e3a 0x1a9434386190d46)))) (q (q (q (w 0x1dac2be82c115d2 0x110a311c4cd15b6 0xf341cf46a3866a 0x188c1ef86a30642) (w 0x1a1c33386190c1a 0x2b6c2be86a50d4e 0x18363b582c1099a 0x18660cb8ad90a19)) (q (w 0x188e29881910a19 0x1d6c1048a491489 0x1da438f86191136 0x188e2ac84170c46) (w 0x5f4522c11503b9 0x82414e8a4915bb 0x18641a9889b0eb6 0xadc30686230886))) (q (q (w 0x13543af8a3d006a 0x1d843b489450eca 0x25143b2866515a6 0x1d9201ac769056e) (w 0xf7c20a84d513e6 0x1dac01a877315aa 0x2b4c3b08769056e 0xaa201ac4cd15b6)) (q (w 0x18bc15e860d8bfe 0x35422285bb08de 0x1484291810f0a12 0x21a42a784f10a2a) (w 0x18ec345864f0cd2 0x2b0c21c84c30c72 0x43e19f84870b0e 0xf943b182f507b9))))) (q (q (q (q (w 0x1d7c52d810f07be 0x1c743ae876509aa 0xadc17e876b0ece 0x186601a87710ed2) (w 0x1422311c1fb0db1 0x11bc28a8639888a 0x1a1c340864b10d2 0x161c34f86a50d42)) (q (w 0x6dc2a14665890e 0x7724a2c5090a26 0x7c43ab894b0042 0x161c38f8aa503c2) (w 0x15644a284450ee2 0xae41d3494b8ed2 0xecc36c894b13e7 0x1d5a30cc0350c32))) (q (q (w 0x2b4e530894b83ba 0x78428a81cb0a1a 0x161c55288790746 0x1934333861b0ec2) (w 0x1dac3b8848708de 0x193433386a70afa 0x13543af82c108de 0x1dc42438587085e)) (q (w 0x15644a284450ed6 0x18643b08769006a 0x1d7c51e810e8397 0xf7c20284d50eca) (w 0x72c3b182f507ba 0x1d9c38e875d0c32 0x1da415b82fd0ed6 0x285a0e5c0350ee2)))) (q (q (q (w 0x1a1426386870286 0x1a342a48ac10cb6 0x1134284863f0a2a 0x1d9c38e875d088a) (w 0x121c2c384a109e6 0x15b20a1c33f0ed6 0x1a84318843907be 0x11bc43c86470a2a)) (q (w 0x10a43b584870b0e 0x7c16744c7867e 0x2c41454619874e 0x135430c465b83f6) (w 0x270e17a89c28c33 0x1d7c1608143098d 0xbf43b584cd09aa 0x270c3b087630ee2))) (q (q (w 0x1ea0a1c7690ee6 0x16ac1b1801300fa 0xe7c1d184731466 0x190430a86470d1e) (w 0x1a0422681c10d42 0x19942a488791562 0x13cc3b3871d0eba 0x1dc424385870942)) (q (w 0x15cc16085150ec2 0x1354475875f0ada 0x1d8452a81430eca 0x1dcc4e187630c32) (w 0xadc3b584cd0396 0x2b4201ac0350ed2 0x21bc2be407b8182 0x1dcc1f28ae08287)))))) (q (q (q (q (q (w 0x1d7c565839115aa 0xac43b584cd09aa 0x131e31d86288397 0x27fc3b281cb0ec1) (w 0xd415887690756 0x12c41c883dc8397 0x1866555857c8b57 0x14240e585ab0ec5)) (q (w 0x1daa0e5c0350a5e 0x22143b545ab9236 0x191e1c980348c83 0xf9408784c11585) (w 0xf7419f84870ec6 0x1d9c38e875d0962 0x1d9426a875f021f 0x1dac0e587710752))) (q (q (w 0xe442b687730a12 0x19962668647006a 0xef436c81f115a5 0x43c552876503c2) (w 0x1dac26a875f0582 0xe4428484450a1a 0x15b43b986650ec2 0x1dc401a84cd0722)) (q (w 0x1d62087c6470396 0x19963ab864784fa 0x135452d83a91479 0x218a087c035021e) (w 0x8b2437c89b032e 0x2a443b546198c32 0x246e04c889a90f3 0x14cc4e1c4110ad9)))) (q (q (q (w 0x16243b98765142f 0x15b43b94a5b8afe 0x2aae1ef83e5154b 0x43a558c23b052d) (w 0xd40e5877114b6 0x29cc1e84035899a 0xe44221410f8afa 0x296e20188888397)) (q (w 0x29ce3ab8863155d 0x1a2c2a781c908e1 0x23ac2b641c98c9e 0x2b061608320955f) (w 0x2b0e11981490269 0xe2c01ac4d30069 0x2b4e02f837a9597 0x18ec0ef81c90ead))) (q (q (w 0x1d8c1e88629003a 0x10c4243871f001e 0x72626a875f0ec6 0x722314c0eb08e1) (w 0x1d6404586fd07e2 0x740ef875704fa 0x1c7c00787630b02 0x1dcc283844506b2)) (q (w 0x1da42668503155e 0x3c20e4c03506ee 0x18bc0fe81f10b8a 0x192c2ff854f08e2) (w 0x1a8434382a90d02 0xaf434f86a50a42 0x7242d5857d0c82 0x3c00883b30db2))))) (q (q (q (q (w 0x1d9c38f871d0eba 0xadc17e876b090e 0xddc26a875f0862 0x1604565876315a6) (w 0x13342818aaf0ee6 0x72601a84450ed2 0xe7a2e2c1db0ead 0x21e432686670c36)) (q (w 0xdcc3b08a3d0582 0x1d7c3b583590392 0x72601a844509aa 0x1d5c104891b0eb5) (w 0x2b4c2be85ff93c6 0x193c23784850aae 0xe7c30e863b0d52 0xe2c3b08a3d0582))) (q (q (w 0x16040e487710762 0x11142818aaf0ee6 0xd41ac84cd0ed2 0x72626a875f0ed6) (w 0x40a281c30d13d5 0x40e0ed81df022e 0x187601a8acb15a5 0x12d231dc915073d)) (q (w 0xadc0e484cd0a06 0x1da401a861d06de 0x192e11b809c8a07 0xdbc15b841706ee) (w 0x76c562464d8ed2 0x287445186410532 0x142c28a83b10ee2 0x10c40e484150c9a)))) (q (q (q (w 0xadc26a875f0ec6 0x1da401a861d06de 0x2b0c056464d8a06 0x110c325806d062a) (w 0x21bc3ad8a6d142a 0x1574275464b8e3e 0x1acc3ac83430456 0x7c43ab8a6d032e)) (q (w 0x197c34085e10a9e 0x1a7c35586a10bea 0x1b64325857d0c82 0x1dcc3b884870766) (w 0x5fc2828aaf0762 0xddc3b184310ed6 0x4943b4836f056e 0x40c07b81de8abb))) (q (q (w 0x150c0a48a7301d2 0x213c0b38a150536 0x110c19a835309e2 0x1dc424387690e3e) (w 0x1a1434386630ed6 0x14541d8877110d2 0xec43b886410ed6 0x19342ae850b0a2a)) (q (w 0x18741b782b70a06 0x13343b487630862 0x72426a875f006a 0x8c443786928207) (w 0x2b0c3ac8135028e 0x49438f817f046e 0x21a456c87708463 0xe7c30a86a10d02))))))) (q (q (q (q (q (q (w 0x145416089e30eae 0x140e4bd839e846f 0x12d4118850b046e 0x28f415b82c105ea) (w 0x40c1b983710ec2 0xd41ac84cd0ed2 0x72426a875f0ed6 0x7262c387708207)) (q (w 0x1334081823195b6 0x8de06984508207 0x4020d0c0d10341 0x3340824101819a) (w 0x1146233853a820b 0x150229dc4670a7d 0x34c22a453f88ce 0x67e068819e88ab))) (q (q (w 0x4da09ac0cf0269 0x119c29e4137819e 0x676068819c8a7b 0x150a2a0c4671145) (w 0x1194268454388ce 0x1276231849c89a3 0x22aa231c463093d 0xa04422449f81a2)) (q (w 0x178623389fa8abb 0x286a30ac4671389 0xe5c50e461d81a6 0x4be063812e8c97) (w 0x14a2326c58710d1 0xa8c178452988be 0x125e22d849685e3 0x149a295c45f0a55)))) (q (q (q (w 0x3240c4452788be 0x3c606280f08313 0xda21b5c2a506d5 0x31c0964369854a) (w 0x3ce06280f2825b 0x1122225c0cb0895 0x32c22644498196 0x199e1038936889b)) (q (w 0x2282342c58d112d 0x24c445a469384f2 0x1a860688a188d3f 0x62a212c58d0849) (w 0x163431040c98192 0x18861518a768317 0x29fa352c42d151d 0x10a454346a9854a))) (q (q (w 0x219e2c488668e3f 0x2462434c58b1139 0x36c5104879921a 0x16662cc8006912f) (w 0x1a2cdc59b000d 0x16d406a40078b2e 0x16d62db80d48b2f 0x3522dbc5b901a9)) (q (w 0x17440d840d58b76 0x16e62f2827e8363 0xaa213fc5e704fd 0x17f415445bb8bf2) (w 0xc2630283088553 0x15f22e8c6ab0af9 0x1a540d8457d8d4e 0x16b634385ac8363))))) (q (q (q (q (w 0x16c22d7c5f50b5d 0x1a3431f45b18bea 0x16fe34685be8bcb 0x1a2e4c68d0b91) (w 0x1a3c2da40078d1e 0x16ee34785ba8b6b 0x170a2f3c67f0bf5 0x19742db45c38cba)) (q (w 0xaa632e82a88b6f 0x16622d9c62f0b65 0x18bc30645998c5e 0x171e2f485c68beb) (w 0x3a2cdc5e90b35 0x36c00740cd819a 0x34e069800e81b7 0x3a067c0cf001d))) (q (q (w 0x36400740d181a2 0x17a6396800e81b3 0x3a2fcc745001d 0x1bec00745fb8e9a) (w 0x18163a8800e8bfb 0x3a306c749001d 0x2c074400f8d62 0x3600680e88017)) (q (w 0x1122074c2a70895 0xa9c2264449854e 0x3a622c80e88897 0x112a224c4590891) (w 0x118422a444b88b2 0x1156230861c889b 0x134230ec4670c95 0x1614349462f8626)))) (q (q (q (w 0x192e14989328c7f 0x213a0c5c42d0315 0x6fc44b465d8b0e 0xcd41a9865c8cff) (w 0x18ee31d864c8cbb 0x2b02081c4d30205 0x1a363af868785d2 0x8dc347c3930a11)) (q (w 0x1da415b838b0206 0x18264ab86088d27 0x1d6c34ac2090ead 0xa0c2a546a784fa) (w 0x24b434084ed0aca 0x15f454b886b1306 0x40c11b85088d57 0x1bee030850a8d63))) (q (q (w 0x8dc37d89db09bd 0x342358c1030d62 0x1bec1bd472d8016 0x1a044dc46fb8a12) (w 0x276c3af474590d6 0xa2a3a4c7630862 0xd34346474d8482 0x1bf420b8443066a)) (q (w 0x2a5c46485dd157e 0x255c54b468d8afa 0x213e1748a748ea3 0x110c44bc34d09bd) (w 0xd345148640913b 0x251420a889c9143 0x1a4c15882370ed2 0xa643ad48a38206)))))) (q (q (q (q (q (w 0x123c43e48ab9136 0x8d413b448d891a 0x1d6c20b8a490532 0x14c4437889d0aa6) (w 0x12fc25348b58a5a 0x17d435480d505de 0x794077846d057e 0x74c1d1835b0216)) (q (w 0x1d5c03b83a11566 0x195455485d9032e 0x2a5c44985d10eb2 0x1d8452a86d90d1a) (w 0x5fc45a83b10786 0x1c743ae87670a26 0x1a4c17e876b046e 0x1dcc081876d0ec6))) (q (q (w 0x74e35888a30a5a 0x7963ac827d0b89 0x105c236cab70acd 0x38c09b45c587be) (w 0x23ac30e85430472 0x228e0048a0e8d1b 0x23ac346854103c9 0x2b4a0f2c4430ed2)) (q (w 0x40c44b81e50762 0x74c28286930562 0x21ac2f541e58d62 0x1a363b4868c912f) (w 0xf5245ac89109dd 0x13ba48aca9712ae 0x246612188c50b42 0x141415881030d19)))) (q (q (q (w 0x1dc445081d30886 0x1d8c358851503ca 0xddc3a4468d8d26 0x1714348886b14aa) (w 0x110c3b488eb0ee6 0x1dc4450868d0eb2 0x74c28a87630d26 0x1d5a346c1e50d62)) (q (w 0x2aa41d080771146 0x29541bd86d91126 0x1a341d883c30ec2 0x74c1ac850503ca) (w 0x74e35886930562 0x14b40f2c5810ee5 0x74e35881d30392 0x1a4c20281031139))) (q (q (w 0xc4c11841d383a6 0x1a4e42b854e8d1b 0xf4c14c862503c2 0x247c1934625846a) (w 0x1d264f187568d63 0x144a44ec38d14bd 0x1dc21c7c50b071e 0x14cc29787730afe)) (q (w 0x196430783228a5f 0x2324191493194fa 0xba449bc57d1267 0x27ee26c875e938b) (w 0x1dcc50cc8ed1469 0x1d6c22183351262 0xadc1c8876d10de 0x143250dc1030ed2))))) (q (q (q (q (w 0x1d8c1748a1b0726 0xadc1c8831d05f6 0x286e081876d0ed2 0x12dc4e18a7d0ee5) (w 0x11142be8657094e 0x1d8c50d839305d2 0xe443b6831d05f6 0x11140818769056e)) (q (w 0x29f432b857c9437 0x286c4fd4a1d8eda 0x1da415b868f03a6 0x1a3e3b482b70716) (w 0x15c450dc15509a1 0x1d8a4e1c9c31443 0x28f4218836f05f6 0xe4434784d90ebe))) (q (q (w 0x1da415b81d30206 0xd4442284ee8d1f 0x93c2ce4a29866a 0x15a446b83d294bf) (w 0x33253ac24907e2 0x29de0ef808901fe 0x2c53fc26b0535 0x224644884ea950f)) (q (w 0x129a31cc3590c71 0x1a444a28653088a 0x25bc2d2856906b2 0xac43b483df082e) (w 0xba41e94a8f8ab2 0x1424030837a956f 0x111409285151592 0x29f425585690ac6)))) (q (q (q (w 0x189c46786570d22 0xf2c1588ab71583 0x1bf41ef82e90972 0x12543124ac3882e) (w 0x2b2424ac5f50b3a 0x6bc29086430c8a 0x158c074812504aa 0x1a4453e84ab0ad2)) (q (w 0xf4c31388cf0cae 0xec43b88a8f0eb6 0x1bf453a87591586 0x1d743b383df082e) (w 0xbf423484f30e3a 0x1d7c17484b90d1e 0x40c3b681d309b2 0x251422289308c4b))) (q (q (w 0x254221837b066a 0xac4081876d0ed2 0x13643af85590d1e 0x2adc3b6493183a6) (w 0xac456083f1151f 0xba41f8868f0796 0x12e40e984d90ebe 0xf4a560c1030eda)) (q (w 0x12543ad4ac387e2 0x148432186451592 0x4941288255035e 0x12ac2b4856301d2) (w 0x233c32b869114fa 0xec43b88ac30c4e 0xfc453a87591582 0x13cc38e875d0ece))))))))) (q (q (q (q (q (q (q (q (w 0xba425c82fd08d2 0x1a3c0e984d90ebe 0x29da0d7c1030eda 0x1d6c3ab820715be) (w 0x24c43ac889b04fa 0x74c34782b1078e 0x24c607f81dc892b 0x9f43ad87570412)) (q (w 0x2243ac889b12e6 0x4842314ac18116 0x2984283848303ba 0xb343ab8a77074e) (w 0x2243ac897304fa 0x1bf456084950116 0x1d7c1748625035e 0xf2c0e9876d09b2))) (q (q (w 0x105c53641af8206 0xa6411d8568892b 0x2acc54b81e1125a 0x5fc0cb875700ee) (w 0x11141bd89448c4b 0xac43b48a1d012a 0x156408183cb0d1e 0x1d441e94a61835e)) (q (w 0x6bc3b682e907e2 0x4442ce4a778206 0x13bc27586450252 0x197c07484ab114a) (w 0x28743ac8655125a 0x1dc45308a9710d6 0x11a4279871d0ece 0x40c3b684b903a6)))) (q (q (q (w 0x16542b241af835e 0x59c28a84ef14c3 0x2c10c829d149e 0x1b4056823b04d6) (w 0x2ec48c4a15942a 0x25cc50a875b108a 0x1b6404580890eb2 0x246635987690786)) (q (w 0x1826191860907a9 0x25cc16683a706b2 0xc5448c81af0112 0x105c35184950886) (w 0xac40e98a770dfa 0x1db417484b90d1e 0x225c14741af8206 0x74c0d789fa912f))) (q (q (w 0x340058972835f 0x28561ac850c9233 0x259456b4a4f82fe 0x12c07f80191206) (w 0xd4c189857314e6 0x28c426c84150886 0x2b52518c1d30d1e 0x10545188a7794f6)) (q (w 0x27143af4a318d1e 0x2b263b68335069a 0x1a3c20a81030886 0x28c60d787731462) (w 0x2b2e26c83430ebd 0x3fc1d3850503bd 0x15cc539804b059a 0x1da41a98313155e))))) (q (q (q (q (w 0x110c0e984d9082a 0x7c44384505882a 0x12c004809c94e7 0x2b661e5825f04de) (w 0x17ac56dc9510645 0x1d6c42280bb051a 0xba41d986d915b2 0x1acc2b9875f0476)) (q (w 0xcd41a98313069a 0x141420a81030eda 0x1a3c0d787731462 0x28c620a84428a0b) (w 0x1a3c20a85050885 0x21f20d7c1af0ee6 0x12e454f45058252 0x6640ed4a9f8eda))) (q (q (w 0x5f406f827695b3 0x2b060a683531582 0x29d2445c17f1115 0x81c4984adf8972) (w 0xde43a48a3312e6 0x2b8e20283dd06e6 0x65c0ec80ff12e5 0x22ac560829c95cb)) (q (w 0x2b8c56a820915ca 0xc2c18983dd06f2 0x1d6c22184050e92 0x1d2620281d31236) (w 0x21c42b281e11561 0x12442ce86010a42 0x13ac0b3816b0222 0x24b425c88a509de)))) (q (q (q (w 0x22ae435865f152e 0x1540d284930191 0xe844388549038e 0x224c554886b0d02) (w 0x8bc116812900ab 0x2abc2b985150476 0x2a5c2ee88ab0ee6 0x1d9c3b480990eb2)) (q (w 0x1db4279871d0eba 0x1d2420282fd0206 0x71e34781af0ec6 0x145411d80550459) (w 0x12f43b98aaf0ae6 0x177432f84ef0972 0x2643ac8a9710d6 0x1d9c3b481c7108a))) (q (q (w 0x1014081876d09e6 0x1a3c0d787630e92 0x12e445a40558d66 0xdcc02a8760838f) (w 0xc2c18983dd06b2 0x1d8c202833506a6 0x1563b8868f035e 0x22ae1d382cd12e5)) (q (w 0x22d628a823b120d 0x1d8c560c4050885 0x15602a868f035e 0xa72571c08d0df9) (w 0xe8436c80770d2a 0x2aa427781670786 0x12e443588930cbe 0xcd418583dd06b2)))))) (q (q (q (q (q (w 0x101422184050eda 0xa34046896e8d2b 0xf0c36c4ae58176 0x13bc33585f315ca) (w 0xd4c359855d0972 0x2b043b9876d066a 0x15763b986950eb6 0x157234ac30b07b9)) (q (w 0x1541d8876114ee 0x6bc3b184050e92 0xe9a02ac68f0206 0x10c44fd41af86ee) (w 0x136451e455d8ec6 0x1d2616683a68d1f 0x1a3c1b980971155 0x1560e980550aba))) (q (q (w 0x1dca2aec41103c9 0x14bc2ae85811386 0x1540818769056e 0x40c18b82308207) (w 0x40c346844300aa 0x8ec14d405580aa 0xd9c310410382ce 0x14be49686488463)) (q (w 0xe822aec5f30515 0xf3a346c3d112b2 0x12e4174856311ae 0x134c26c876d0ebe) (w 0x158c4a783208d1f 0x1db24a7c4b905d2 0x1da44fb4a7789a6 0x12e417485a49583)))) (q (q (q (w 0x84c10c89188b4b 0x17d413f4ae58ed2 0x1d6444d86a684ff 0x1a742f982908d4f) (w 0x2afc27c83d08523 0x1a7c14c44f98ace 0x15b425b84ea8d3b 0x186c3b9898315d3)) (q (w 0xb0431d839f0a2e 0xfc43474aeb890e 0x50443e4aed8a2e 0x159445284910926) (w 0x197c34884eb09de 0x2bbc46783d495df 0x1bf41f6808b0eb2 0x145c25c8aed0d1e))) (q (q (w 0x1db41748a190ee6 0x1d7c575876b09a6 0xe0438e875d0ece 0xd843b482b70726) (w 0x12e45564af1866a 0x1db450c87730a2e 0xcd457884d509b2 0x2b0402a876f0886)) (q (w 0x1da415b83a90ec2 0x25400e80cc955b 0x262427f817f03be 0x1d7a578c54d0d02) (w 0x134c26a876b15d6 0x15c42b68155146a 0x226c57885170ee6 0xcd43ad81fb10c6))))) (q (q (q (q (w 0xe4c5608443155a 0x1d841b083bd0db2 0x1dbc3b482b70752 0x5fc0ed4a3580aa) (w 0x26840f0875709fe 0x145c54b8a6f14e6 0x134c43084ea94e7 0x1dcc2b68a19096e)) (q (w 0xe4c4358a730cbe 0x29ba430c769056e 0xc8a50cc75b03f6 0x1d7c03880750c42) (w 0x13ac51483a10922 0x224c32f860f1552 0xd8438e876710d6 0x1dcc2b684b7066a))) (q (q (w 0x110c19a88611432 0x1b641c98ac10702 0xea43b08361077a 0x1543b78769056e) (w 0x1532430c771146a 0xfc4128859f8b3e 0x26e43b54a198a2e 0x1882514c4d310ae)) (q (w 0x195c30d4a358576 0xb04223839f094e 0xc82539c36105d2 0x181e160864d0c0e) (w 0x181c556c4d30ed5 0xf74170875f05f6 0xcd41ee85170652 0x296c01e83568653)))) (q (q (q (w 0x23b404b84d112e6 0x110c19487730ada 0x1d841c980550ede 0xe2c48d875b0752) (w 0x1dc45608769056e 0x1902194c8610ec6 0x24da303c51709a6 0xf74170875f0d46)) (q (w 0xcae1958442926f 0xca41c583dd126e 0x1da415b88610ec6 0xcac51e43299582) (w 0xea41c58a5507ba 0x2b043b482b70652 0xcae49986268653 0x218626184c110f9))) (q (q (w 0x151c14e816709e1 0x5340be493383c2 0x153a49bc29d0532 0x152432f86811266) (w 0x8ec14c49338d02 0x241a560c56514b7 0x13aa578c1fb0486 0xeec1944af38972)) (q (w 0x15b2194c769056e 0x2bd629b8a219442 0x13e257bc24310a9 0x168427844f987e2) (w 0x233452c4af9851e 0x2a92466c57b04a2 0x228a52cc5150a2e 0x6fc29d48a380c2))))))) (q (q (q (q (q (q (w 0x1dac160863a954b 0x18ee28b83610d1e 0x3b4347c9f308e5 0x16ec2fa85b901aa) (w 0x1d743b3835906ba 0x13c419e83d10e3a 0x94c3ad829b02ce 0x159c261823b12de)) (q (w 0x24b44c185c50ac6 0x1a0c34488cf10a2 0x1dac243864d0d02 0x145c2ac82fd09a6) (w 0x18ec3b084170dfa 0x16e63b7877107be 0x12440fd81f104fd 0x1a5c42b85490a9a))) (q (q (w 0x2bb453a856306ba 0x1db426f82e90972 0x1d841d986d90b72 0xbf43ae87670c76) (w 0x1dc43b785170ebe 0x9fe20b86fd07be 0x18222dcc2070531 0x134c2e2c76d05d2)) (q (w 0x1d841b08aeb0ed6 0x182622183350ee2 0x159c32e810309e1 0x1a0c344892d1306) (w 0xcd428b84870c9a 0xd644f9894e8c77 0x1dac2698aed0eda 0xcd428b83f10c76)))) (q (q (q (w 0x9ac12e81348c77 0x197427881670536 0x193425a86891306 0x134c3b58453090e) (w 0x1b232ec313066a 0x22aa4a7c0ad00b6 0x197426f808906fe 0x27ac304863b0dfa)) (q (w 0x1d7c3b4827f0886 0x1dc43b785170ec6 0xca4158855908a2 0xc4c4e5427f80aa) (w 0x9fc3b984150886 0xca415880550ed2 0x53408e817c84ff 0x25941038299053a))) (q (q (w 0x18261ef810e88a3 0x7ec2b38a5b0eb5 0x2a5c537892d03c2 0x1d841d986d90a2e) (w 0x18261ef860906c2 0xca445084d31591 0x1db425c8ac08c77 0x18ec221465d8c0e)) (q (w 0x1543b786090a2e 0x2a942b946098ee2 0x105453d463b8ada 0xac43b489cb0652) (w 0x1dcc194841500aa 0x9fe3b1827f0c12 0x29dc304c33f1389 0x22ae17483229143))))) (q (q (q (q (w 0x10e455584c90eda 0xcfc449860f118e 0x24663b48918938b 0x29ee1ef8a9b0ae5) (w 0x10e254dc2e907a9 0x231c1cf83cf063e 0x2a5c449891112ae 0xcfc1914aa591ca)) (q (w 0x8ec09d822e9583 0x299c2b880d50eb2 0x1c743b385150a36 0xf3427d4a6787be) (w 0xba42248a671593 0x12442fa86431582 0x13ac27784870926 0xf841f1875d0ece))) (q (q (w 0x19c42e885a3067e 0x197c449860f11ca 0xcfc0a14a6790d6 0x2a5c4ab8ab68287) (w 0x106c20e82b695d7 0x2bee1ac83d095db 0x182626686090ed9 0x1d9257ec1430ec9)) (q (w 0x299e3af877114ce 0x12dc55583930c75 0xf7c3b284f314ce 0x1826304876e94cf) (w 0x190257fc2e914ed 0x182455585151142 0x1dc43b28afd14ce 0x2902304c7730ebe)))) (q (q (q (w 0x1d8a450c63b0722 0x2fc14546098c12 0x299e25c85629483 0x21c2580c3e50285) (w 0x17d406a851b03ea 0x13bc249849102d2 0x15f44c1833f09d6 0x1822581c3e107c6)) (q (w 0x2c041e58435063a 0x2c1e137829a960b 0x13bc58181670eb6 0x260c279863b096e) (w 0xcfc58282ad0afa 0x50c1f386fd07be 0x1c743b88b010ee6 0x1db2581c7670eba))) (q (q (w 0x84448c4b0585d2 0xf4a585c2171613 0xe8c23a80130c42 0xcdc2fa86430896) (w 0x27bc4ab88c70872 0x239454b88931222 0xb04552835b06c6 0xb0c19343378ed6)) (q (w 0x1dac57f8322961b 0x6b42944b0f867e 0x121c3268b118a9e 0xb441548679161e) (w 0x224c42b860f0c12 0xc743ae876711ca 0xf8c1e584350ee2 0x2c0c0a183e507c2)))))) (q (q (q (q (q (w 0x14cc1b785088c13 0x2c3e58885489607 0x211a14fc26f053d 0x142a588c39f079a) (w 0x15c1b54b138a6a 0xc9258ac39f0746 0x18b42f38b178576 0xcec58b4b198802)) (q (w 0xd416882a88677 0xe7c58a83590c26 0x2c5e3b7875d0ece 0x2c6e27781410ac9) (w 0x2c76275855b0a91 0xa1c0d5814104ad 0x145c537856515de 0x354452812c84af))) (q (q (w 0x287425482ed0276 0x12e4277825701d2 0x1d743b38aad0eda 0x24b432a886b0e3a) (w 0x190c2be8983152e 0x17d42e585e3090e 0x2c7424984910bce 0x1d9c1fd83f707e6)) (q (w 0x260c47288570eba 0x224c463843f0afa 0x5ec48c4257867e 0xa6414e82690b97) (w 0x2dc3ad86b311da 0xa7c3ad45e38172 0xa7e2778167050e 0x1bf458c8aef860e)))) (q (q (q (w 0x1d743b381e10bc6 0x2c763b9833f07be 0x1d6c36c81391615 0x2e405985e301aa) (w 0x1d743b38b190bea 0x2c663b983df0e3a 0x2c6458fc3010645 0x153c28d84930922)) (q (w 0x239442b8b1d10e2 0x10fc2be89830c1e 0x2c6619f8893118e 0x10062f3862d0801) (w 0x179e2f186fd15de 0xf7c3ae876703c2 0x23b448c462d8ee6 0x1d6c36c81a3042e))) (q (q (w 0x2e405985e30a52 0x1d9c2fa84010cf6 0x2c7c3b983df0eba 0x2c6419d862d10e2) (w 0x10fc2be89830c1e 0x95c19f8893118e 0xcee30487710ec2 0x7744d780ff1411)) (q (w 0x78454a81e1135e 0xe1c37e864110e2 0x95c3b9833b07ea 0x95e30487630ee2) (w 0x13f427d805906d1 0xda61fd8ae28677 0x26be304862d8ec6 0x15240f084910bcd))))) (q (q (q (q (w 0xf7c3ae876710e2 0x15f44c188e510ae 0x224c463843f0ee6 0x1d6c58586d88bcf) (w 0x2bbe05c80b30bc6 0x12445778b1f0801 0x15c425b815509d6 0x1d9c2f3851514b2)) (q (w 0x260c30783df0eba 0xcfc21f87730afa 0xa7a200c893118e 0x18ec37e81e1096e) (w 0x10041c083f5133e 0x1dc4279833f087e 0x231c472885707be 0x1dcc2be89831126))) (q (q (w 0xc8214fc609135e 0xf74170833f13e6 0x183c14f876f06e6 0x1d8c12b83df1126) (w 0xc0425342578c12 0x1674328429f860e 0x95e12b81428603 0xc1e2b388b70875)) (q (w 0x299a09ac1490269 0x3fc0ef41498a2e 0x15040ed440192e6 0x18262f5828e8bcf) (w 0x1e4328c05f06f9 0x181c3b848b78562 0x26be02e81da933f 0x267e3b9899f0edd)))) (q (q (q (w 0x244158837d07b9 0x263422183290616 0x12e42b282490dfa 0x24b43b8876f0a2e) (w 0x95c3b2876d152e 0xf7c204846c8123 0x145c12b87650122 0x2a5c49687710ede)) (q (w 0x11b617489148123 0x1db4048876306c2 0x1dcc3b78761133e 0x242c28640918eb2) (w 0x5bc0fc863e9217 0x267e4c68054922b 0x16aa4f9c2570eca 0x134c2d5c76b0582))) (q (q (w 0x14842fa86430896 0x24b42b485670982 0x92454f84a1152e 0x27cc1ef84090dfa) (w 0x1dcc3b8875d0ece 0xb4427987590ec2 0x95c3b2809100aa 0x25141ac839e93e7)) (q (w 0x1dac2d582c1088a 0x1d843b8876909a6 0x1d940488055055a 0x2a3c472891104ae) (w 0x2a5c4ab89f30ec6 0x27cc1ef898c93e7 0x95c3b2809100aa 0xa640f088708123)))))))) (q (q (q (q (q (q (q (w 0x2966160839e93e7 0xc2c1ee809b06f9 0xca415884050886 0x95c3b2831d04fe) (w 0x181c3b6409b8122 0x1dcc4c683df0292 0x26c3b78a97125a 0x26e3b882570eca)) (q (w 0x26a13fc62314dd 0xdf612b8765133e 0x181e37e896f0cb5 0x24b44f9823b0acd) (w 0x51c09b4623952e 0x8ec31282390536 0x18963b68a9f0972 0xb0458b83390649))) (q (q (w 0x148431284d30ed6 0x1b64303875b0c46 0x1d843b987710782 0x24442e885f30122) (w 0x13cc449860f11ca 0xf2c1ef809b00aa 0x95c3b2837d0812 0x188e2f280e88c0f)) (q (w 0x93c1748597143a 0x218426985690eda 0x124c29185210ed6 0x7ec2a78871090e) (w 0x1d743b383c10db2 0x215c3b987710e3a 0x13cc54b892d11ca 0x95c3b2805505a2)))) (q (q (q (w 0x2ab4312424f8eb6 0xf042a786d9090e 0x78402a88e510ae 0x1dc4127825d0532) (w 0xf7c04887610ee6 0xaac156837d084e 0x95c3b2809b00aa 0xa22048c6070ec6)) (q (w 0x148443081f902de 0x26e2b485670a46 0x9fa127c4c109d5 0x95c3b280910766) (w 0x1dc43b9876f0eb6 0xdf61d7805484ff 0x95c3b2809104fe 0x29bc0f0865c84ff))) (q (q (w 0x9fc54b892d0a2e 0xdf43b9876f0ee2 0x24612b87650122 0x9fe18982b10c75) (w 0x181e4c684430652 0x1d82312c361021d 0x101c3b18625075e 0x1da430383df11d6)) (q (w 0x1dbc12b87650122 0x189632882fa8c0f 0x196e28a823b14c5 0x7c403a85c701e1) (w 0x11cc1d1864503fa 0x121c160844b0a9e 0x1284269876b0b56 0x244430384f30ee2))))) (q (q (q (q (w 0x2a3c472885713de 0xebc1e087610db2 0x1d8c1ef8a9712ae 0x181c02a898d080e) (w 0x24604882570eca 0x246212bc19703b1 0x26fc14545ab84c6 0x2e457145c790e2)) (q (w 0x231c1b4843c8c0f 0x19763b9833f1126 0x23437e80b71579 0x10f232ec65d1412) (w 0x27ce19f899f90e6 0x10fa32ec65d0ec9 0x282644988c7067e 0x2bbc5728a950df9))) (q (q (w 0x2824303875b11da 0x50a303c0910ec6 0x1d9432e860707be 0xcfc21e46078ec6) (w 0x7740d981a08cbb 0x2a3e07f8a6783be 0x1d6a54fc8c7087d 0x2af657780b911da)) (q (w 0x2b8e1da83ab056d 0x2132577c21b0539 0xf72426c3910622 0x90c14546518ca2) (w 0x2c5e12188c49617 0x2ba258cc26f0ae5 0x155a2a8c4850aa2 0x1d5a574c5390406)))) (q (q (q (w 0x8343ad86d91256 0x67a495cae5043a 0x246258ec23900ba 0x134c229492b9256) (w 0x165c2e4812c963f 0x239433884fa825b 0x27ae4f586509643 0x1da44ff84050776)) (q (w 0x181c04883b10ec6 0x2c8e0ca81de8c0f 0x2c9615682b10651 0x87436c80770ead) (w 0x9cc48c4b27841a 0xd9c2cd427184e2 0x18043ac83d50256 0x1d9c1f183e114f6))) (q (q (w 0x12dc256871d0eba 0xd741184273894e 0xd7658086068463 0x131c3b0836107a9) (w 0xd9e3b786071126 0x27143ad85531529 0x10fc1f380bf0dfa 0xee436c833f0286)) (q (w 0x21ac318836715c6 0xd743b986070ed2 0x1d943038aff0122 0xd9e580876486bb) (w 0xd8452c459b8c0e 0x1d6c58c86fc94b3 0x10e405f80b307be 0x1dcc264833f087e)))))) (q (q (q (q (q (w 0x21ac31887650b36 0xee436c876915c6 0x224c5548a590ec2 0x1dbc303835d0ed6) (w 0xaf41394aff8122 0xc9c22382e9058a 0xba42cd877315fa 0x131c32a8aff0eda)) (q (w 0x1dac4498a970c1e 0x1dbc303876506ba 0xd764bd8a58858b 0xb141d88761155a) (w 0x166e048876f0c0e 0xd842cd846d0ed9 0x181c16283b10ec2 0x159a162c0910ede))) (q (q (w 0x4cc11c446d9196 0xde4289459b832e 0x13344948ad48c0f 0x9c437e44cd8ed2) (w 0x232e1ef83e70ae2 0x10f24bdc1550ae1 0xc3c1ee4aad94ba 0x103456a4aff862e)) (q (w 0xdcc57f8ae29603 0x19a42f18a9e9633 0x9c419f85510dfa 0xcda138c5550936) (w 0x128401a84d305a2 0x13cc38e875d0ece 0x1d945528359058a 0x1d941b48142866f)))) (q (q (q (w 0x2bca1b3c3670ec6 0xd9c3b94369867e 0x1bf40598a7086cf 0x1b6456a83df083a) (w 0x1da457183b90992 0xb141b380910eca 0x183c5548b108aa3 0xb043b28893066e)) (q (w 0x15443b084d30ed6 0x132c0dc892a866f 0x25541ef8ad50ae2 0x155c269876b0582) (w 0x1d8c26682dd067e 0x1d942a88761066e 0xb141b380910a5a 0x14b44e28764866f))) (q (q (w 0x133616283670122 0x2aac46580dd09a1 0x14b43b284cd15fa 0xcdc16283670122) (w 0x2b8c58c8b00899b 0x74452783a08aa3 0xa2c2f585d31226 0x83436c8757017e)) (q (w 0x24643ad821d164e 0x155c0f081b915ca 0x15c411d815504e2 0x1d9457e83df15aa) (w 0x1d8c2a887610a5a 0x2441628367099a 0xd6428142718ed2 0x1dac11b82c10a12))))) (q (q (q (q (w 0x1d8c2a8876104e2 0xd9c2968337099a 0x9c604882c50ed2 0x2b542b782650841) (w 0x6e42d543378a5a 0x133612d829686cf 0x152281c19703b5 0x9c41628551877e)) (q (w 0x92427c40918122 0x22241c5865084e3 0x13e60488ab8858b 0x22222d5c11f0939) (w 0xbcc32845d38716 0x14040d4852a8bc7 0x2bd415b488989f6 0x24ae15885e29197))) (q (q (w 0x10f24aac09113f5 0x1d6a4e2c34b016e 0x2974277407b80f6 0xadc264863a953f) (w 0x174e1c885d2954b 0x10ea555c5170acd 0x4ec254486590ca 0x42c06a84bd09da)) (q (w 0x146c2a784710bea 0x121c1a383450a32 0x1c743ae87670c82 0x21ac340865f088e) (w 0x2a5c32a88e513de 0x9a448c413b8ed6 0xab42104af384da 0x5a40b7859c95eb)))) (q (q (q (w 0x1a7612f869c95fb 0x123e24780ed08e1 0x149a580c2090531 0x1bea588c5f50cf6) (w 0xd2c5684b198a2a 0x2443af88730872 0x13543b648738eca 0xaac15883c4964f)) (q (w 0x2cae0da819c9653 0x19ea584c1791611 0x297421f4b2d8bea 0x13c0154b2f89d6) (w 0x13e09584ac8057 0x1dcc316c3e50c59 0xdfa598c76510e6 0x17c5424b338716))) (q (q (w 0x11c400b846e950b 0xf34253827309c2 0x1564223813b1112 0x195444984c70ed6) (w 0x23944f78a971342 0x1d9c1a385f50cf6 0x1d941f183e10eba 0x18c421f8b2710e6)) (q (w 0x1d7c3b28b3110d6 0x1d8c3b789550122 0x9ce34085488277 0x286a080c1150201) (w 0xf362b8856d0626 0x2443af8a0b0275 0x14b432087708277 0xac426843e18a2a))))))) (q (q (q (q (q (w 0x153c274828e87c7 0x231c42b85eb087e 0x13a644988e510d6 0xd2c2128a5d09e1) (w 0x8d430c87588cf7 0x15c4285823b02fe 0x255427c823707c2 0x21cc1ef8b310276)) (q (w 0x13e61b083a08277 0x5f24aacb090db1 0x9bc14c829b042e 0x30436c875b11da) (w 0xe7a50dc6b3017a 0x6ec2e54b0986c2 0x23b414c829b0ae2 0x2af437e807b04de))) (q (q (w 0x2cc455e86fd1436 0x1d9443983df0276 0x190203dc0910ebe 0x145c483413b8a2e) (w 0x147403885f68b97 0x13ec1d08015057e 0x1d8436c83611612 0x1d743b383b10786)) (q (w 0x19c417782e70e3a 0x224c4728a1d1552 0x1dac03d876f088e 0x1d7c26a876d09b2) (w 0x1ec2a887730122 0x2b2450e42bf8ec6 0x1d8c22385170292 0x2a5c49688e50ce2)))) (q (q (q (w 0x13643b582bf0ee2 0x2443af84d50eda 0x2c6432042e78ee6 0x136411b8b25075e) (w 0x1dc4048875f09aa 0xb9c3b78055057e 0x101432842bf80f6 0x1dc2173c9ff0762)) (q (w 0x2c943b482e70276 0x287417082bf00f6 0x13643b5876f088e 0x1d7c3b984d50eda) (w 0xde44ed413b8122 0x2c943b483bf128a 0x1d7c26a84d9046e 0x4ec02a82bf0122))) (q (q (w 0x23ac221413b80f6 0x23e42fbc3bf057f 0x1da4048875f164a 0x2a92320c07b0276) (w 0xafc09d487391d6 0x1d7c3b48b2511f2 0x1d5a50dc07b0122 0xd840f88501134e)) (q (w 0xebc1e087610db2 0x153c07581e11436 0x215c223848708e2 0x1db43b589ef0ce2) (w 0x1dc426a84d911ca 0x1ec048875f0c82 0x1bea320c7630ede 0x135426c823707c2))))) (q (q (q (w 0x2c94048875f075e 0x1ec32080550276 0x1ee048875f1416 0x15b2048caf30531) (w 0x16343b2413b909a 0x190629a857087c3 0x17da50dc58100f5 0x72450d87730ed2)) (q (w 0x8ba50ec07b07c2 0x187c0928aa58b46 0x1dac2298a59096a 0x1d642e2876f09a6) (w 0x15cc1b0823b04be 0xec4189830b0ec2 0x163c3b8875b13fe 0x213402a876f0b0e))) (w 0xcd403d876905b6 0xf8450e8a1b0ee6 0xf863b1875f00f6 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14499438098204019736582),(5,1026919682631073927),(6,1026919682631073939),(7,80274013601808),(16,118211594215559),(17,381132867843024945416319464148066944294922),(20,954875282531164297),(21,900817243528568966),(22,62871522110316104501043340),(26,1094503916161794222),(39,13355924648406880313355),(42,133605763907758),(60,1058469622188753101),(61,95666102321214),(72,1139516820946272424),(77,34714232180086052712413970953356943354047679135778),(82,14832533653),(100,282280554095039643588122443794),(102,11208376454),(103,11476811910),(104,12013682822),(105,15234908294),(106,14905419600110310195234),(107,15101075551),(108,11611029638),(109,12147900550),(116,194621209362531),(120,1324087979945549830),(121,1324114368224616454),(128,819752450638798982),(129,12952510513),(130,1035927981531652230),(135,4722789871818260496446),(140,1049465172316979367),(150,247605539200120032794440384522),(151,1342130966025822218),(154,103916332499115),(155,128654538801323),(157,1139544861982884049),(161,4722803383716721319998),(164,114852675792889122835488860),(196,11289668611578937106450),(197,53332488609866),(206,837769598330101906),(207,1089971177462849682),(208,1089973376486105234),(215,133605092802707),(216,126034796609696959604080660),(227,38690238395623403522867248),(228,16644423809),(229,15101239504),(233,1094501168389357742),(242,16912859265),(280,2332724719933924086383570313297926),(283,15705358563),(295,13577380167728990126157),(299,1094477526137757862),(312,517286693199637728055689100903967705489437),(313,1855553423341944936),(319,9335169527060293624013),(328,115154906977543263422382112),(335,1630361895557636173),(340,14794739153262386675778),(351,1139536065151500488),(354,73148683047312037466726602),(371,75264561522086766345617610),(376,12175256455500821782538),(381,8634067138824709456076),(384,13318999609771288756258),(387,316950433269001833483577294880),(388,124523344331401877609070604),(404,1013422079767593088),(405,1562800753113423946),(407,12953551023),(411,5132066197314388150353245138157755),(413,916177787583101432530488442964),(430,316947410474823938545707245630),(435,9334903784443359903912),(436,111225898334037537991696463),(437,12470512453668838203410),(446,133605764030638),(455,133605831123122),(460,113259496652878),(462,309521584070567438007828676663),(486,1139544861848600785),(496,981897980142141502),(497,130307833110700),(512,1040432131183329426),(529,1135030266232520860),(530,1585320401456857105),(548,194620672491619),(549,194621209395299),(550,16242262243),(552,869295345074643088),(554,1859759),(561,136355079848104),(566,2596457949339478421835846236176416),(582,20106703344301110340738612848971055138),(583,13208413748962376736809),(586,123708816728209),(587,13282196222757367775272),(590,128108541313192),(591,837771247731761298),(611,3514715),(614,869297544769175725),(616,130307833036972),(628,316949223642192417309625614368),(636,12618090912057635037206),(641,133603213639863),(642,145657470096019569166547312004427082432546),(659,13724918087124272185396),(660,13724936101522781667380),(661,13724936103172250435636),(663,3121511),(669,1117027414004367540),(670,1135043461982863540),(671,1135041812513849524),(672,1135043461982617785),(673,1135043461982617780),(680,136905506955438),(686,130870942632534542473691168),(702,233105055793214),(713,14351864145614343323654),(714,3121521),(715,14315123789751604543522),(716,14942159955973048975366),(717,8966176069101918019757),(718,15089887040847405711394),(719,38690238458685893739249720),(720,3023169),(721,3547451),(722,2596457946619469236292359765483580),(724,3514641),(725,128108541313201),(726,3449113),(727,3547417),(728,3547421),(729,3318049),(730,14499591230488700059682),(731,14794739135668052885538),(732,106115490046105),(733,14499591248083033849922),(734,105565666721856),(735,3186983),(737,3285287),(739,53174251825758666165099970095967830048),(740,3186987),(741,309521584070432316275179323424),(742,3186995),(744,237503102304318),(745,129207314849999),(746,2580791),(747,3449143),(748,3547447),(749,3383611),(750,3416379),(751,3039547),(752,16443342985),(753,73148129640483477639520461),(754,3187043),(755,9298276040561604878514),(756,9798991939),(761,3547457),(762,14942313105852063088706),(763,1139547610225058000),(764,126453636186214),(765,133050705952882),(766,85771705958428),(767,1121516716155060287),(768,15052993570294320398402),(769,3187019),(770,136349240836216),(771,1094498968963268755),(772,124524082079557739037982752),(774,128652659441770),(775,3514703),(776,3187027),(778,136355885498548),(780,4722789855323505516594),(782,136355885326525),(784,2028466290842674116885172300431366),(785,213862662848611),(786,599233709292125307270466224332),(788,1612380482799722594),(790,95665901019229),(791,130307833077932),(796,134156726853715),(797,9335169527061367455956),(799,11806479192865622130736),(800,1139544311153000629),(803,102266258841655),(805,8412584596255769239727),(806,206716307144807),(808,8929215044004330766538),(809,3383659),(810,3416427),(811,3481963),(813,1139534415480660029),(814,106390194929471084095463456),(818,102266796621887),(819,7121294494496553648182),(822,3039591),(823,828759648484098193),(824,3449203),(829,38689463587336309300264977),(831,8966144546653439697040),(834,1585320401456799761),(835,826976288808761382545797021775),(838,3468402267056731996182),(839,13208837146151624695846),(841,1896085819988181048),(842,990912328639324365),(846,9334921798840996798588),(847,7121285487298574753916),(848,869296994879168658),(849,15101296721),(850,38689205256349839109177376),(851,1121498574213201983),(852,2028466291749516060052333485178886),(853,2596457950851521333747546765926462),(856,1544786354536792134),(875,83572682702872),(893,9003105606939157643476),(911,4722803382617142607904),(913,102816552108086),(915,7121280983697672077370),(917,12885680192),(918,8412526043962317013138),(920,8634085096041432768608),(922,963869287847886934),(924,119856566419546),(926,8265010638717283434592),(928,15369724038),(930,4722911475055714615352),(932,127008023134343),(934,792320313167227029267520159773),(936,190773858123838),(938,1135006073687965820),(1058,105564794388529),(1059,1504255607157899334),(1060,196819561537603),(1061,196819561537571),(1062,15302631633),(1063,316944992291134308760995618878),(1064,3383655),(1065,1117019166458323040),(1066,38689094508322055652769824),(1067,3449209),(1068,3088705),(1069,3088753),(1070,11806344084876599492625),(1071,125358755643545),(1072,2535571101611267883558907536539682),(1073,100067235602495),(1074,13909421545661928276000),(1075,36573806509522562973106208),(1076,124523823969273488976912416),(1077,227057741840446),(1078,134705476894920),(1079,1094473127419191359),(1080,4722911482202540195896),(1081,626472622208501129055070486728),(1082,4722803383715915874336),(1083,3088743),(1084,626472622208433566263493066932),(1085,1035907085978312785),(1086,2028448957264014187371642338213922),(1087,3481959),(1088,1914086473058533414),(1089,8486326530506415726726),(1090,4722911482203144437822),(1091,92368641532038),(1092,921139219441970303187357958226),(1093,12281389107),(1094,125358554357963),(1095,3023183),(1096,4722852928810314760254),(1097,235304079048766),(1098,9150287688076867641403),(1099,38689094508322055384334368),(1100,102266795728959),(1101,102266258858047),(1102,133605831188693),(1103,133603213598854),(1104,1139547061408858332),(1105,1035943925054292115),(1106,14020088512500382261301),(1107,38689611192819047526432838),(1108,4612231012813084491824),(1109,12322906978081263190095),(1110,139104596893867),(1111,37782437037097581654917152),(1112,8154325639884241059904),(1113,1139547611231568050),(1114,74053679865627192362205216),(1115,8929282601297611768013),(1116,117657543163990),(1117,100067302817846),(1118,12214452278),(1119,100065357119542),(1120,138548264091772),(1121,3121523),(1122,96718788228420168709439520),(1123,3514721),(1124,3481935),(1125,76473745623141674552754376),(1126,2596457946619506125262611623968797),(1127,3383643),(1128,104879037654952797627088928),(1129,9335043399328464011404),(1130,1008911882130563130),(1131,3121499),(1132,105562915258432),(1133,123155101302880),(1134,102264380375098),(1135,102265118572602),(1136,9298028310144627409052),(1137,8412728729038447321295),(1138,230906032537662),(1139,123709823770829),(1140,1139536065151492249),(1141,1139536065151606984),(1142,139102986444973),(1143,119861130412127),(1144,76472970819350481026596942),(1145,1139536612692541596),(1146,7084401006900636123292),(1147,12885540928),(1148,1026944424327389391),(1149,981902378725531702),(1150,125908712865887),(1151,15369126022),(1152,954875284611547270),(1153,133603213631654),(1154,117656737538127),(1155,36574285980735697817370656),(1156,2596309380213084979248401463115798),(1157,94909679945346522808811579),(1158,16980418780),(1159,1139534415481438418),(1160,3449175),(1161,3383639),(1162,11806479223652350386217),(1163,1139544860908986573),(1164,98967724851368),(1165,120408200716351),(1166,869295343665315976),(1167,2810191),(1168,106115489980589),(1169,139101174358189),(1170,9150548936445525671993),(1171,127005875388591),(1172,1139536064883155144),(1173,8929215044004330725581),(1174,3416445),(1175,9150593972441799458873),(1176,127005942538375),(1177,15200986381841618239568),(1178,1135013221050491004),(1179,869295894830579856),(1180,7121280983699282927674),(1181,14315123807345938333762),(1182,116560917594261),(1183,16980418748),(1184,105562109378618),(1185,16309330098),(1186,76171477315282266889027794),(1187,8117436682278578323596),(1188,12550455386),(1189,101166748057654),(1190,1139547611231699122),(1191,66498742345067553988214924),(1192,3383631),(1193,2892111),(1194,58337496888945933045342232),(1195,3416411),(1196,2842967),(1197,1544786355409346642),(1198,136352327803005),(1199,16644571265),(1200,16644833409),(1201,136354475802753),(1202,106115154256008),(1203,8486484121853924925523),(1204,8929260079443331440723),(1205,1134992872366907451),(1206,8486340029205837258813),(1207,1135002774078496829),(1208,1612355193964904486),(1209,11678138502),(1210,12282118278),(1211,16309330130),(1212,1035923583082487942),(1213,1139544862049927341),(1214,869297544702107818),(1215,16711983288),(1216,102816686727315),(1217,3481969),(1218,9298167939323382202461),(1219,1116994424628682904),(1220,3383667),(1221,3039553),(1222,15101296841),(1223,9298010295746184970396),(1224,1855553423341846584),(1225,3121529),(1226,316950433453554850310979813432),(1227,316932297389292601654840262688),(1228,316932297389292601655242932256),(1229,123159933730911),(1230,119860593279071),(1231,38689205319407381120532512),(1232,3416435),(1233,1697920838911410226),(1234,9150639008432972570679),(1235,101167352037427),(1236,13651153631026661179442),(1237,123160000249952),(1238,1116976274834137143),(1239,12349530259),(1240,8043465029807218565175),(1241,3121467),(1242,114852675792886373586575389),(1243,792320315233275877971072516128),(1244,1693423836756500536),(1245,139104060407925),(1246,28714386558320192837124125),(1247,139102985822269),(1248,284754923422195783419971239965),(1249,76473561155699288189870284),(1250,106390194929471084095053841),(1251,139102986403957),(1252,139104060407989),(1253,76473708765686722736128212),(1254,11585073226335633498167),(1255,1008919576027643999),(1256,139102986403949),(1257,15975159623998677336106),(1258,1139545411738575036),(1259,1693488158656634936),(1260,9298086821201158496334),(1261,1695890),(1262,936859235224002700),(1263,1693419987257778232),(1264,14020102025498220789820),(1265,120408200699959),(1266,9150449786876590481433),(1267,126457663250566),(1268,1035946125889749126),(1269,73148424815413553761272020),(1270,13577380167729191452720),(1271,3449191),(1272,1026944424931451080),(1273,38689205319407381053423648),(1274,7084252354570109820987),(1275,125359158296776),(1276,120409409241152),(1277,15503573070),(1278,125359426822348),(1279,136904500322508),(1280,9150449853405299318936),(1281,12886097984),(1282,15772155968),(1283,8634112159971199967296),(1284,4722803383715848765472),(1285,1794255),(1286,1035929630799093894),(1287,1035928531555958918),(1288,125908712800351),(1289,12953493680),(1290,134156727500883),(1291,1139544312227045589),(1292,316950433453550337362886066205),(1294,114360887001150),(1295,1117012568180719711),(1296,1139544861848600780),(1297,981897978263421023),(1298,66801195268999683409158331),(1299,11342594182),(1300,15533216951641977069624),(1301,9150454358654328406168),(1302,981897980679020598),(1303,981897978665754648),(1304,139103322112205),(1305,136353804820632),(1306,16617195862012337906097615151594356742),(1307,119861129502806),(1308,1053959974374162527),(1309,125908444364895),(1310,117661570023519),(1311,129206979248223),(1312,792320314347832162433349648409),(1313,963883579753939039),(1314,101167352127657),(1315,106115221561517),(1316,12953518253),(1317,14362402902),(1318,14362493014),(1319,134156726722611),(1320,120960977641674),(1321,963883579619401744),(1322,119861130149983),(1323,981902376712265752),(1324,103367400792110192407535695),(1325,12953518141),(1326,3023201),(1327,1012672734756945604285477224482),(1328,13614273655877214765116),(1329,1139544861244612796),(1330,14430126281),(1331,1089973376687325330),(1332,1094498968359362743),(1333,101167352160403),(1334,123709823754385),(1335,38690238458685344117669944),(1336,4722803383716721180704),(1337,284758853980834212433132970063),(1338,316950432973840415854866948125),(1339,15503573098),(1340,96718677547956825762299933),(1341,76473265796096880548749403),(1342,1630371791766306890),(1343,106114684657821),(1344,125359426732185),(1345,134702725243050),(1346,127008023109779),(1347,68915892971991016070684807),(1348,1099011914909311159),(1349,13577380158383074320457),(1350,133604756594739),(1351,8929264565456209068167),(1352,1612355193965133894),(1353,13577380158383141429327),(1354,139101174431901),(1355,228707009282110),(1356,38690238350587406040956957),(1357,12765628835850292445263),(1358,106115422945437),(1359,1589841044454375472),(1360,209465555796030),(1361,38690238436163497690366014),(1362,1950092727538901034),(1363,869295345343209638),(1364,3514711),(1365,114852675792889122835365948),(1366,111528129662833258087972896),(1367,9335151509363786260680),(1368,106115221553213),(1369,38689094494807957900247062),(1370,316949223531480426020239458329),(1371,12765628835850359627855),(1372,15772008526),(1373,38689205319407380113899545),(1375,11585118262331840020509),(1376,1504255608164573258),(1377,12765709900643585048605),(1378,105565331505215),(1379,1697908742739943498),(1381,127005270614033),(1382,1121529913046130869),(1383,14430126215),(1384,13892960272),(1385,119861130461395),(1386,1139547611231781084),(1387,105565599940671),(1388,133603012305043),(1389,1860038328519876682),(1390,6789226075175381205136),(1391,316950432936946927707447844893),(1392,4722830406963753050191),(1393,136904500240588),(1394,1121502422503899308),(1395,12322888963682485272655),(1396,1139547610493149365),(1397,38689574254288856049901630),(1398,1139536064882999453),(1399,136902151110809),(1400,309521584107325804422531121177),(1401,1139516821281816744),(1402,8265136760399987286172),(1403,316950432457200961457880432672),(1404,316944085080139150590644453408),(1405,1558361475855908955),(1406,15089887047994768236578),(1407,130306826453197),(1408,136902151209143),(1409,1139544311555875029),(1410,1053937976423866443),(1411,139101174366365),(1412,12618090912057635037254),(1413,792320315380849830561017430048),(1414,12322848427437011320839),(1415,931043344366755122988932989012),(1416,2434178864865468816033824912195636),(1417,1139544311555596466),(1418,846853145309238580850876645446),(1419,96718788498638895130738720),(1421,940945655755223051409396727853),(1422,8929070911221921120426),(1423,16242270435),(1424,38689906390261073732845630),(1425,102816619479187),(1426,123709353738368),(1428,136354475983053),(1429,851282596369686674),(1430,13761721485134651785282),(1431,38689611192815748723114016),(1433,133055538421906)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2456446,get4 s2456446 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2456446 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ea229c58d00f5 0x23ac47341e583ca 0x1da42e2c3bf13fe 0x794229876507c2) (w 0x110a0f2c07b0392 0xc2c32843e1880e 0x7244ff83b10776 0x101c50e82db00aa)) (q (w 0x114c3b285810ee6 0x1ee0f2807b0ed2 0xa620e4c34d13fd 0x5442b741e58376) (w 0x1d5c23c81d888a7 0x9640da875904fa 0x47c0a6849d1232 0x155416e829d0532))) (q (q (w 0x239e0b3829688f3 0xa7223cc47900f5 0xb74231811f0242 0xe4c29f447988f2) (w 0x2a7c212453f8aae 0x6fc2ab4a1b8696 0x1d6413e894a943b 0x2af61fd8306953f)) (q (w 0xc1e1fd80b7060d 0xc1c37e825d153d 0x246408a817b0d66 0x155c28a829d029a) (w 0x15e414c823b143a 0x11e43b2877300f6 0xd41da8760860f 0x67c38f835915c2)))) (q (q (q (w 0x2543b5875f0ec6 0x134c11c84d50bfe 0x96c10985790266 0xd610486a715ca) (w 0xd41f285ff0ec5 0x2f450d84b90eda 0xa6c0b381790d66 0x2b9410d825b0db2)) (q (w 0x1ec2bc83070d4e 0x10e201ac7650ee6 0x13c433488c70c5a 0x1d7c3b5833f090e) (w 0x59c2bc84d509a6 0x252a183c07b053a 0x1d6448c827d022a 0x53403d825d04ce))) (q (q (w 0xcfc4fd876a88f3 0x260c27684ef090e 0x1bf41fd85690d32 0xc1c3b684b908f2) (w 0x1ec2bc829d02ce 0x1dc43b282990476 0xd7c0e18188860f 0x173422484fb09fa)) (q (w 0x21842ce85970c8a 0x9f404587588387 0x2b21afc1ff0eae 0x10e436c83df0106) (w 0x53c359834b0d0a 0xd7e1af891902f2 0x1ec14d811b0af2 0x11e4514863488f3))))) (q (q (q (q (w 0x11e60f0807b0af2 0x260c277833f13f5 0x1dac25c85790c6e 0x1db41af85cd9152) (w 0x59c0f0857908f2 0xd7e03d829b0236 0xcfc1a58ad10ebd 0x1a244c184f108f3)) (q (w 0x78403d85790a9e 0x2cc4aa86b28bff 0x1db42e6843b016e 0x17fc243876b09a6) (w 0x46c1af86fd07f6 0x1ec2bc829b02ce 0x8143ab435f83c2 0x9ac3ac891904fa))) (q (q (w 0x167a2e6c1b904ba 0x10e2316c5790a2e 0x24b4463856909ce 0x153c2ff86830d16) (w 0xfec0f0807b0af2 0x231c23c84388bff 0x1db425c85690d36 0x17fc243876b09a6)) (q (w 0x8ec2e686fd07f6 0xc1c03d857906be 0x1d943b980350ee2 0x148c2908860806b) (w 0x124c24881c2860f 0x193412a82530492 0x5242b1854d0a92 0x26242bc85170ace)))) (q (q (q (w 0x215c319892d0c62 0x7f42a741c38c6a 0x1db20fec5790926 0xfc3ab42539572) (w 0x11e604488be86bf 0x15a22e6c1fb0f19 0x124c43045ff8492 0x16844f646338922)) (q (w 0x105c20982b68d17 0x1e1400688be8d37 0x740ad81009297 0x56e1f3871e8203) (w 0x14224aac00b1295 0xdea50dc3930716 0xd844ad4a1d8716 0x164064495b9612))) (q (q (w 0xb1617b82c48193 0x296217bc9131321 0xe7a358c2c10d62 0x2c3a514c3d512b2) (w 0x1e144aa4a9f965a 0x2ae61a8844292ab 0x252a564c2170539 0xa624a5c26b04ce)) (q (w 0x2b861338ad18422 0x1d5a587c17914fd 0x99c14c4b1982ee 0x9ac1338954964f) (w 0x153c43b8472965b 0x21de0fd848708e7 0x1932598c05b0159 0x14c42854b3590ae)))))) (q (q (q (q (q (w 0x18e453e41938326 0x18e602e82388a63 0x1ad459bc0410ef5 0x1ad259cc34b067e) (w 0x17240974b3b8686 0x84410b8954825f 0x24bc1dc86e88b93 0x19b427d4b3d83d6)) (q (w 0x206a59fc4750cdb 0x7ac4844b4194fa 0x2426120857b0aee 0x144c28481b70339) (w 0x2d1625f85649687 0x266c0228097139d 0xdd61ba89e89337 0x144a4e7c3730a25))) (q (q (w 0x2d1e1b98509036e 0xdcc5a3819d0a25 0x266e26e899a968f 0x2c5a5a4c16b01a9) (w 0x772345c1710d16 0x2fc3734b4b81fa 0x2d3e4cd8762969b 0x217259ecb3d0f01)) (q (w 0x10a43b2485d8176 0x1d92214c99b169e 0x7fc0d04b4f9336 0x10a25a8c1df03ba) (w 0x10b44cd875f1416 0x6840ed4429969e 0x25e406f81171337 0xc5c2104a0b94ce)))) (q (q (q (w 0x8d45a7c5710ade 0x61c27f4b538a16 0x2d5e4bf882a96ab 0x73a5acc9a109fd) (w 0x136440f4b5b830e 0xe9c00f89e696bb 0x282c00e8a6696bf 0x2d864d085009417)) (q (w 0x13ba5b1c52d0a11 0x264c2b24b65866a 0x604122822a96cf 0x133c2b9422b84fa) (w 0x10a40e48442848b 0x2dae0c3890896d3 0x277a5b6c4b90ac9 0x15dc0fd828f10b2))) (q (q (w 0x137452a48598af6 0x2825b8c8ef16df 0x111c27e406380c6 0x2dd62968a8896e7) (w 0x6d425a82330339 0x13242b6856f061a 0xf5c11984b4861b 0x15c2119c56d0ade)) (q (w 0x155c24f83d9046a 0xadc57182dd0df6 0x142c2848061061a 0x87a1ebca1b0a5a) (w 0x97c37d83370766 0x2d5c0ce856f0466 0xf5c07380e108ca 0x18418685451436))))) (q (q (q (q (w 0x8ce296850b0a12 0x13c2186c33f0d79 0x15421443378686 0x163419f8b2e87af) (w 0x2dde128870c965f 0xa5c5bccac500f5 0x18406f819d046a 0x155424e811f0a16)) (q (w 0x2dee28482dd09ae 0x10a41d880990df5 0x37c0ce8b7b16fb 0x142403082dd093a) (w 0x2df25bdca1b0a16 0x135c0e94a1b9436 0xd456241d3877e 0x8cc0e984d700f6))) (q (q (w 0x2dec2ab849f1436 0x134c285850900c2 0x8ce2c084ea83a7 0x174250dc58d1525) (w 0xf4a4e9c24313a6 0x15ec2bc83e711a2 0x209c00585fa91a3 0x5d40b9800a9527)) (q (w 0x3404a879e96f7 0x15ec561871096fb 0x2b0c2fe4b7f84ba 0x9745bf857b0016) (w 0x85c108829b0d3e 0x1e7c00588dc9587 0x15a425c860c96ff 0x2c2fe83f109ae)))) (q (q (q (w 0x8d42884b818af2 0x2aac1d98a1d104e 0x119c415871107e2 0x233c3488b8108c2) (w 0x86c2bc83cb1586 0x97434f89190476 0x255413e8b7d16fe 0xa6c1088217040e)) (q (w 0x1a7e04c8802846b 0x1a7c00580990e71 0x9f45be8b7f046a 0x85c108820712aa) (w 0x22fc13e88dc846b 0x1e6413e877e9587 0x2b0e0228ac29703 0x2e161038b83812e))) (q (q (w 0xf4a332c2070cc9 0x2b7a195c57b0656 0x22f426b878905d2 0x15e433386ff0f1e) (w 0x81c136826b0af6 0x2b7e14d825b0cca 0x1e8c17483430655 0x1adc1f88b8789ae)) (q (w 0x9f439387010f2a 0x2e04024803f15be 0x96c1358665170a 0x18325c2c29b040e) (w 0xba44a44b89808a 0x2e240228b8b8732 0x2df45bf84d709ba 0x255411a827d1232))))))) (q (q (q (q (q (q (w 0x85c1088207170a 0x2e2c05b88d0846b 0x18342fe833f1292 0x135c12e8399001e) (w 0x236c14d8049007e 0xbea468c095008a 0x8d44684b8589ba 0x2e2e12d891891a3)) (q (w 0x85c10888d10536 0x2b0c332c66511a3 0x2e025c6c20711a2 0x17245c6809715be) (w 0x1ada56fc20711a2 0x12401f8795170e 0x2b0c1fd80971702 0x2e1e14d826b0e02))) (q (q (w 0x2e1c5c6c00d16fd 0x9f43cf879b0e4e 0x8d4468866515be 0x8d610b8211040e) (w 0x9f42e481730ead 0x34411c4665840e 0xa4c04a8045019e 0x1c9e11a86651272)) (q (w 0x1532468c3c100a9 0x10f428a863510ae 0x29ec1a580b70ade 0x67c4688765006a) (w 0x22c3b186fd0472 0x1dc42bd85790132 0x5440bc86b3012a 0x24e43938919028e)))) (q (q (q (w 0x78411a82930cca 0x85c10d8211040e 0xf641c6837e846b 0x27b444783228ccb) (w 0x2782393c34305d2 0x94405a83f10522 0x23464d1854a8523 0x24e62bc8b670a95)) (q (w 0x268e005800d11b1 0x268a53dc7b70262 0x15e439349a38f6e 0x121c49c47278af6) (w 0xe3c2a049398972 0x2e1e3de8adf8a16 0x280a5c7c04511b1 0x24e25c8c1df0332))) (q (q (w 0x2e445c9c7bd0a2e 0x2e463df823b0f72 0x2e440ea8adf1725 0x8dc3dc855903c2) (w 0x8d43df823b0942 0x250602289409723 0x2e4e562877704fa 0x16f25c8c2351722)) (q (w 0x83c5c94b95808a 0x2e3a5c8c2351722 0x9f43c88ac50c72 0x2b1453d8b938eee) (w 0x2e5e3bb827d0f22 0x2b145c881631725 0xfc44ca4163846a 0x121c3d887030a2e))))) (q (q (q (q (w 0x26404587bd0972 0x15640f0857915be 0x1efc25082370f72 0x11406d4b93846a) (w 0x2e6e243854a9733 0x111c27e89890d02 0x5fc0cc87bd0a2e 0x1efc3dc81e10af2)) (q (w 0x77c11a8163041e 0x1740ef416382c6 0x8d40b18a02973b 0x15640ea8ade82c7) (w 0x8d428b87bd0a8a 0x8840d98ade9407 0x156428b87bd1406 0x45c2508237046a))) (q (q (w 0x1e42501c54502c6 0x88413e81b31726 0x58c08b82350eee 0xd8459f4b938a8a) (w 0x195c53e4b3f8582 0x279a5cfc4fb0ce6 0xd64010c3a70042 0x111c59f87af173e)) (q (w 0xba418e80eb0f72 0x2e4c0ea8545170e 0x128411b8a0302c6 0x15324f3c559046a) (w 0x1244bc486590ca 0x45c4f387ad008e 0x2e3a4f3c23502c6 0x1ec400e8979012e)))) (q (q (q (w 0x58c08b823513ce 0x83c10a8b9693cf 0x58c08b89e70f7e 0x1d6a0b1c2351722) (w 0x58e0b1823509b6 0x1d6a10ac4db1589 0xb043d749e7846a 0x135c4f34a038f72)) (q (w 0x8d40b187bb13cf 0x2cfe0dc823882c7 0x1c7a4ebc85713ad 0xdea5c3c57906c2) (w 0x275429d4b91871a 0x2e4e456814b13ab 0x133c1c88a810841 0x268c30a85710ade))) (q (q (w 0x1edc0cf820f0416 0x67e11a81630f82 0x15c42b7831709a1 0x13425cfc8ad172f) (w 0xac41cb85730296 0x29ec5624ba1973e 0x2e8429d820f043a 0x22c0cf8239173e)) (q (w 0x58c3e08099012a 0x8e20cfc9e7046a 0x67c0d981bb173e 0x279c11a81630f82) (w 0x82c5ca8ac4833f 0x67c0dc82631346 0x58e11a81630f82 0x2b140cfc01d1205)))))) (q (q (q (q (q (w 0x8d40b185bd008a 0x8764bd856c82c7 0x11446c81651739 0x16f613e87770eb6) (w 0x58e11a81630f22 0x1e8a11ac4db0f41 0x134c226497b89ae 0x6cc59f49e78906)) (q (w 0x1c7e1ac871e94f7 0x218c3ba80450e45 0x1c8e0b1827b04f2 0x1c6a29ec9d50a79) (w 0x236a431c3e507ce 0x13c24eac79b012a 0xd2c06083e7155a 0x1adc3808799090e))) (q (q (w 0x22404b87a70f42 0x9e42bd8579012a 0x2ab413c88dc955b 0x182c4f78970955b) (w 0x2d7c3cb82c1064e 0x15ec07580fd0f42 0x1e54391820f0f4e 0x77c0b182790092)) (q (w 0x1e6426b87a305d2 0x17404b805f0f2a 0x9e43918049012a 0x25c602280d902c6) (w 0x1dcc1b384cf0add 0x2c9429d8a811432 0x1bf43b880e503c2 0x1d245af43678ede)))) (q (q (q (w 0x2e1c3b0871f1433 0x1dbc1b3876507ce 0x743598903016a 0x8042bc8047007a) (w 0x1d8c391820f0416 0x1bf404a89731236 0x25c40b1889b0116 0x1c7e022897486cf)) (q (w 0x25d448dc0451231 0x58c13c836716fa 0x58e391820b0402 0x272100c01d03bd) (w 0x1374167420b86e6 0xb6402e81df01fa 0xb3e4ba805f074e 0x77c1678481141d))) (q (q (w 0x25d402f83a700ba 0x1bf405986d8859f 0x1b74059870086cf 0x25c622a850a8e47) (w 0x27a20adc57902b5 0xd2c4334b3f89b6 0x48416e846296fb 0x77c283848308c7)) (q (w 0x2a3c07f8749059a 0x6cc0ef4b878012 0x58c56b822501f6 0x2e7e0228ad6972b) (w 0x2f45be4ba1840a 0x1acc3b5876516fb 0x2a1a5d1c7710db2 0xdf40b183c9055e))))) (q (q (q (q (w 0x54425a84de950f 0xabc17c800b028e 0x2a1c1be83c90556 0x141c1b9836f013a) (w 0x2d4402380451432 0x2e1c004816303be 0xb3c5d08b9503fe 0x14221b7c2cf003a)) (q (w 0x8245cf4a878aa6 0x1dda167c2cf06de 0xdbe44c879104fa 0x2d465bf827d12a9) (w 0x1e7a5bfc2cf1585 0x2e1e006895504fa 0x12426d805f16bd 0x2cfa5bfc6a716fe))) (q (q (w 0x11445f804900be 0x2cfe13e82cf0eae 0x3a25a4c5f51691 0xc825cfc59d0c8a) (w 0xc540564ba585d2 0x27a25d3c4170886 0x1145618ba986ee 0x12e43d488eb0c76)) (q (w 0x1a244c184eb096e 0x15e41d783a90a9e 0x135c3d1879f03c2 0x1e9c26d87a1090e) (w 0x13743ca834316fe 0x2cfc16787750c8e 0x2eac5be879a9757 0x7842bd84db0f42)))) (q (q (q (w 0x2dfc3d381630dba 0xb3c59f87750c8e 0x2df401f86b696fb 0xb3c59f87750c8e) (w 0x11401f800e859f 0x2df61678095167f 0x2a5bfc0fb03bd 0x22fa5d5c2130432)) (q (w 0x2eb60228b8f04f6 0xfc44604baf812a 0xa6c1a1825f0656 0x18345d8c2e902be) (w 0x22c4a485fd09ae 0x114024839916fa 0x2eba5bec2cf012a 0xb3c04a8b7d0e3e))) (q (q (w 0x25400e89748e3f 0x2df638f8ac5059e 0x28625d7c03d12e9 0x25d450cc0471666) (w 0x2df459189030132 0x2df6167871f158a 0x137a4c4c98909fd 0x8e428381d30906)) (q (w 0xe2c2a9855506fe 0x11c080801f074e 0x51c4b98099012a 0x96c10480950536) (w 0x2df4167871f15ca 0x1c2c1fd880c8203 0x27643f341d390c6 0x1b4428b86cc90c7)))))))) (q (q (q (q (q (q (q (w 0x2ed628b88089767 0x21962bd857910c9 0xdfc481898702f9 0x7404c83a70716) (w 0x46c04a803d003e 0x58c12f829b12e6 0x2540808b7d0e3e 0xdf401a4101859e)) (q (w 0xe9c1c5837f06fb 0x1c7c00f80990af6 0x404167809516fa 0xb3c04a871f12e6) (w 0x4062bd868c803f 0x46c11185510069 0x2b140b1857b0536 0x24642968452859f))) (q (q (w 0xb3c14d811b0446 0x15ba167cac502c6 0x111c3c345518a5a 0x1884023875e8d1b) (w 0x2041d183d305aa 0x18c42d78913119e 0x10ec1b1835b0c7a 0x15ec2bc83670202)) (q (w 0x1dc38e876703c2 0x7c3b081630db2 0x444f187630116 0xb5604a875712e6) (w 0xf416780e302f9 0x2634512829b0236 0x2544b980550556 0x15e45928ac513c6)))) (q (q (q (w 0xd8408042cf8eae 0x1b6403b82cf0ede 0x1d8c00f876102c6 0xb543b2875713c6) (w 0x2b940dd86148203 0x97c4768571059e 0xfc41f387730eca 0x1d8c37e810107be)) (q (w 0x1d5c56289e30116 0xb3e12c8b8a8203 0xb4c27842d5958a 0x16a44a88669064a) (w 0x15e4013804d0b4e 0x1d82026c3430af6 0x8c4354876f06fa 0x1c743b38ac50af6))) (q (q (w 0x1882118c2e305d6 0x18c05085670712 0x18ac46785b10d22 0x2bc026823107a2) (w 0x1bc19580870db2 0x1d7c1f88b250686 0x1c7437e80350d66 0x15ec2bc80470ece)) (q (w 0x24d40b380110ec6 0x4740bd8ac5053a 0x25cc0458101053a 0x97c11d8099012a) (w 0xa6416a8ac504b2 0xa62026cac50202 0xb8c354406384b2 0x114026406f85d6))))) (q (q (q (q (w 0x40608e80868143 0x8c64d1827b12a9 0x2852169cbad0099 0x135c5c442d58a2a) (w 0x2ec41cc42e3809a 0x26439c8049167e 0xb4c17180a10bfa 0x1ec2026c04d0116)) (q (w 0x1ae2050c77f04f6 0x109a169c6b504f6 0x132171c2ab055a 0x74c4c2404d812a) (w 0xd9e171898c8657 0xada1bec2190539 0x10821c4c35306aa 0x2bb418888eb1252))) (q (q (w 0xb7408c4397872e 0x121c27641198aae 0xe7c48f83208b4f 0x15bc1cb85728b53) (w 0x16c6336846e872f 0x19a62c084b91121 0x118a336c8eb1195 0xf7c2b944638aaa)) (q (w 0x9c012887c8aab 0x9e10481d8804b 0x1c7e22388810af9 0x2206024803f06ad) (w 0x772448c64b0531 0x81414e4985819a 0xd5a50ac17513c7 0x1592512c2ad0562)))) (q (q (q (w 0x14bc23848c39186 0x2b960b281dc8a5f 0x2df60b9826d052d 0x15d25c4c15d03b1) (w 0x2e2e158841109a2 0x3325d6c21b0531 0x5ec4aa4bb1812a 0xea447c4bb782f2)) (q (w 0x5f25ddc4431773 0xebc4f84bbd8712 0x10cc516877d177f 0x2f062148785063a) (w 0x18ba5e1c39b16e1 0x35c214462f82a2 0x199602f866481af 0x2c5a2e4c2070b91))) (q (q (w 0x16044f64b178b0a 0x1cb6006872c93db 0x2782555c57f1555 0x10bc27c4bc58b02) (w 0x2d465c38b5089f3 0x2962343c4310d0d 0x10a401a4a598862 0x2cf61408b3c806b)) (q (w 0x1972597c42d165d 0x1644520465d8b1a 0x25164bb89449483 0x2c42547c009151d) (w 0x16341b44b1188be 0xd76218835c86d3 0x2daa345c58f0d15 0x2c44844b6b8162)))))) (q (q (q (q (q (w 0x167e2bc859e9213 0x2e1208cc97f0231 0x161c4424b8589ae 0x19fe073867e910b) (w 0x2c32537c57f14dd 0x16340a14b0d8866 0x23362c088cc8287 0x2182236c58508d9)) (q (w 0x10c4358486188ba 0x28a62178a288d63 0xc1a319c45b0c65 0x9e457b430788ba) (w 0x274e13c89d295ef 0x21da246c45b0919 0x10a45d148778b16 0xa462c78290970f))) (q (q (w 0xb9a2d4c4330b51 0x164455d42e78776 0x24ce2c389329577 0x2a2a355c57f0d55) (w 0x10bc5844a8b8b1a 0x2b062168ac09613 0x52232ec42d0cb9 0x10b40a141498b0e)) (q (w 0x10b6218884e8287 0x2bda427c42f12b5 0x16144e9495b8b0a 0xa460b8829093a7) (w 0x2152539c43314e5 0x261c2664af78482 0x2e363cf8b8c9747 0x2f1e1c785430a15)))) (q (q (q (w 0x11b25e4c0fb14cd 0x25c5c04bcb84a2 0xc9430589111612 0x136c3c34bcd8af6) (w 0x2f345e8c2c1179f 0x1d5c56188bd179b 0x1df25e9c22704fa 0x2f4e13e8bd30762)) (q (w 0x9a43c783f11555 0x8ec23c800d0dfe 0xa643bf817302ea 0x1e1400f8097053a) (w 0x2f545e6877c97ab 0xdbc3488bd30f1a 0x89c0228ac3117a 0x252a5e6c27d0eae))) (q (q (w 0x58c14e829902ea 0x2f405b86db0dfe 0xdbc2bd8579087e 0x1d5c01f86b5008a) (w 0x144a4a5c27d044e 0xba42d4835900ba 0x1e2404b82c10efe 0x136c26b84550f0e)) (q (w 0x7c3be827d0eae 0x2f343c5815f053a 0x22f4561894b0f02 0xdbc318827d0eae) (w 0xd840ad494b844e 0x9f40af875682b7 0x15ec5e88324979b 0x1df445e894b12a2))))) (q (q (q (q (w 0xdbc5e6829d003e 0x252e13e8757044e 0x1d5a5e6cbcf0ead 0x134c3c44bcf89b6) (w 0x2f4e26b875697a3 0x2cea5eac44708e1 0x1d5c4a588bd007e 0x5c078427d84fa)) (q (w 0x252e1748a74802f 0x1dc259dc2e90d61 0x2f5e0f082090a9e 0x2f6610281ff1231) (w 0x2f6e14e829b04d6 0x2f763f582c1106d 0x2af62bd85791579 0xa7208cc0fd0231))) (q (q (w 0x7725efc27d0412 0x1745c74be18232 0x9e45ef85bc97c7 0x7745d08b948b7b) (w 0x2e5604b88d901f6 0x23dc13e82e90f62 0x89c56b84d70f76 0x9e45ca4ba184f2)) (q (w 0x2e561138ad704fa 0x1ef41ac8be30a25 0x2e543d886b11452 0x136c3dc82c108aa) (w 0x9e447b822715ae 0x7c5724a299742 0x2b5c13e8a290f5e 0x1c0a514c279044e)))) (q (q (q (w 0x16f45144b958166 0x121c17b83a29453 0xbde2bd85790582 0x2e740ef804501a1) (w 0x128c5484ba184fa 0x2f8e1ef86a297bf 0x210a535ca6b0019 0x2e825f2c837090e)) (q (w 0xb0458a4ba182ca 0x24ec26a86110ebe 0x2f1429084c10eda 0xf7c555859f0ad2) (w 0xb441b3898d0796 0x8ec3b08a330652 0xa6c5ed8163003e 0x28a413e857b053a))) (q (q (w 0x244c2ac875d0ece 0x153c341892d0d02 0x16f45d08771090e 0x2e8451480350af2) (w 0xd451444c18ab2 0x129a489cba10ab2 0x179430080e905ca 0x215c0fe85970b3a)) (q (w 0x1d7c34886970ca6 0x1db426c84b9178a 0x18b4291852109a6 0xb444c683df0b3e) (w 0x1b6409c8a330652 0x58c5ec801f0476 0x1dac489829d0536 0x28a413e85790982))))))) (q (q (q (q (q (q (w 0x1dc43ae87670e3a 0x2f62074c5bd1742 0x1dcc14e829b04da 0x2e84514827d01d2) (w 0x3a40f0829c81d3 0x27b453b40e99452 0x296a0fec0e902ce 0x291457942e583c2)) (q (w 0x1d6c0f082990983 0x7f43b9827d04f2 0x10e407486371306 0x15ba0fec5790af6) (w 0x15ba2cfc4b70982 0x12dc13e859f0526 0x153418387730a2a 0x260c277863510ae))) (q (q (w 0x59c2bd84390c6e 0x1d7438e857901d2 0x12440fe82790eb6 0xc0424b41fd8926) (w 0x77407c80908603 0x7f43b886a7006a 0x9f413c875b044e 0x2f6414c4091886a)) (q (w 0x7f60bd817915e6 0xd2c3598497806a 0x10d424b459f886a 0x1d6c5ec8adc892f) (w 0x16f613e80e904f2 0x5340a885550069 0x167c04884970b7a 0x1d6c074827d086a)))) (q (q (q (w 0x188c254409184f2 0x22940a482290b2e 0x1984329892d0ad2 0x15e425c89ed0cbe) (w 0x1d9c38e80e902ce 0x11a4269876d1596 0xca44c683df0ee2 0x8240b1801f1466)) (q (w 0x9e43ad857904fa 0x15341748ac68453 0x15bc26c85150ebe 0x7842bd84d30eda) (w 0x101c3b183df0ee2 0x7c5198329131a 0x9f414c820902c6 0x1dcc13c875b0af2))) (q (q (w 0x8243b884930452 0x5e40a882990d66 0x9f40748139029a 0x2443b282790eb6) (w 0x9f426080e88453 0x125e13c875b0532 0x6d40ec847d0a15 0xd0c359817b1232)) (q (w 0x18745ec84d90ebe 0x2f6414c8055077e 0x25ca260c3350886 0x260c27784c1151e) (w 0x1db425c8bc50d32 0x26bc2bc80e902ce 0x1dcc11382990476 0x9e43ad8bd9092e))))) (q (q (q (q (w 0x2ef2260c4d304fa 0x13041ef8443148a 0x1d94592822917b2 0x1d6c07485790122) (w 0x24613e876904f2 0xa640a6849704ed 0x9e43ad822701d2 0x9f42bc8bd68453)) (q (w 0x76a24bc2790eb6 0x155614c84c1836a 0x9f413c875b0452 0x260c19b89fa8453) (w 0x125c0bc86890d66 0x15e4114859f97b2 0x9e43ad80e902ce 0x2462114c09104fa))) (q (q (w 0x2c9c14c814d148a 0x1d6c114827d01d2 0x9f42bc859f04f2 0x1d6c04880e902ce) (w 0x7fc2aa409184f2 0x9f452280e88453 0x155452389188aab 0x3a413c875b0452)) (q (w 0x6644ed455584fa 0x14f41e883590a26 0x8dc25c87730ade 0xf7c3af84d50eda) (w 0x260c4c684ed066e 0x1a043448329119e 0x1acc5c384971466 0x1dc40bc8151090e)))) (q (q (q (w 0xa4c1048bd9003e 0x8a42aa81e102c6 0x59c13e857b0af2 0x1dac13c875b01d2) (w 0x2e1a2aac7630122 0x9f40f081630412 0x167e04882790eb6 0x4544bc80091335)) (q (w 0x155c29685bd83ba 0x1214243877115d2 0x109431b898309e2 0x167c54a86fd016e) (w 0xd40fe86b30696 0x9f42bd85790eca 0x1d6c11380e902ce 0x7f6048876b04f2))) (q (q (w 0x15443c83b10ca1 0x9a4221898d111a 0x9da2cfc769080e 0x167c114814d011a) (w 0xcdc12942298532 0x1a243b989831152 0x1acc4c68497080e 0x1dc40bc8329090e)) (q (w 0x8245ec801f1466 0x2c9411481e102c6 0x9f42bc855503fa 0x1d6c11380e902ce) (w 0x246048876b04f2 0x774074c0fb0199 0x1b0c1a187dc83fb 0x94e1248aaa8453)))))) (q (q (q (q (q (w 0x20fa13cc1911711 0x20ea13ec833090e 0x17e224bc831090e 0x5d40b98b7b001a) (w 0x207c3dc81ff0aab 0x2c00686048b3f 0x7fc10485e59056 0x242311c11b02e6)) (q (w 0x13743f440919742 0x18de17484ac8c5b 0x25f234cc01f03b5 0x2b7a353c0e3026e) (w 0xd8427d4879832e 0x21961fd88649227 0x15924bcc41713f9 0x15e425c84470a5e))) (q (q (w 0x209c28b882e8a5f 0x145c549499b9056 0x2c00686051182 0x3406949db9336) (w 0x1cb24fdc4610016 0x34066418d831a 0x13360b984cc9453 0x291636683430fcd)) (q (w 0x291e38c83f11015 0x9644be8159052d 0x4f609e812c82b3 0xa5a4bec5170f19) (w 0x8da53bc21902ea 0xdcc2844ac789b6 0x271256ec5151597 0x27b24e2c57b0af2)))) (q (q (q (w 0x27b22cacbc50b2a 0x2c7c25a4af39306 0x2c7e0cb8238962b 0x2e1e07b818d03b5) (w 0x180252eca5d13d9 0x14f42b74b8995fa 0x23462bc88d08a7b 0x27de1d382d913ed)) (q (w 0x2e5c29e83e30a75 0x2e8600e81dc87c7 0x14ba5dec3430b29 0x14f2297c517090e) (w 0x6321f1c3e302a2 0x2f5e0ed81dd01f2 0x2a862bf8aa11555 0xb561e882d50acd))) (q (q (w 0x224c43584c70d22 0x2f6e10c85569557 0x13f25f3c18703a1 0x84c4fd48c39186) (w 0x27ea5edc55717b6 0x230a5f4c203041a 0x2fae2c28243030e 0x2fb6048804d0db9)) (q (w 0x28ba5f7c4dd0db1 0x1b9421486ed177e 0x2fbe5f786e30866 0x2c376800d0dad) (w 0x2c3064bf18dda 0x33a5f9c823001a 0x2f1a5fac00d0016 0x2fde104820513f6))))) (q (q (q (q (w 0x1f84006800b0731 0x1ec048875897f3 0x2ff6296855697f7 0x1e843cc8b3b0f2d) (w 0x1ffa5ffc7a30f4a 0x8e2600c7dd05d2 0x97c2b74c0384be 0x301e2c4899e980b)) (q (w 0x10a43cd858914e1 0x236c1f387389813 0x2c46d4c0b8bfa 0x2dc0074c0d801a) (w 0x2cc3564c0f8bfa 0x162443a4c11816e 0x2d6e0488b5a9827 0x22ae3c488ab0ef5))) (q (q (w 0x17e2606c8111819 0x207c60ac00d0016 0x30661348298982f 0x15f2549c00d1525) (w 0x186260dc0910b02 0xe4c2a046198122 0x2d561b08b54983b 0xc8c16082e91061)) (q (w 0x18fc3dd4c1f864a 0x163c1444c21907a 0x225e0f688969847 0x1e52612c1770535) (w 0x1432613c091009a 0x12cc09b4c29832e 0x5e414d4c2b88aa 0x28060718a00985b)))) (q (q (q (w 0x30be2c08343038d 0x17d2520c5f31481 0x92c52f4c3187e6 0x93e1a2824e94bf) (w 0x1802619cafd0cf9 0x149a61ac3f707e6 0x30c2619c1ad1866 0x148c5cf43f787ee)) (q (w 0x4c0794b9f8a2e 0x7bc0f3859c8027 0x30c607a873481e7 0x151e27685470ac9) (w 0x121c548801708e1 0x30de32b84a8802f 0x306a55ec0b31579 0x174261cc4b9186e))) (q (q (w 0x12545404aa5954a 0x2442ed822c9877 0x5c419b4c3d830e 0x2d40448708987f) (w 0xfc02286bf1172 0x310e28a8b6c9883 0xa2c2f68971125a 0x1ebc12185850122)) (q (w 0x310426b87f70f2e 0xf0c2144c458f5e 0x12e42b2869110d6 0x135c4b887f70a2a) (w 0x312618f846e988f 0x24940f58c470dc9 0x16143be8091188a 0x31163cb87af0486))))))))) (q (q (q (q (q (q (q (q (w 0xdee289838f06f5 0x90c2c280911331 0xe3e3be87f9030e 0xf0c2428b2f0fdd) (w 0x111c5f585150aae 0x135c3ec87f70972 0x24940f586e509ba 0x1fe43d7838f03c2)) (q (w 0x31043fa87970efa 0xe3e62284db0f5e 0x12962b484a507a5 0xb56496895705a9) (w 0x1fda2abc26b0e69 0x24b426b89711886 0xfdc06a4999952e 0xac420285e297d7))) (q (q (w 0x155e13385568bc7 0x26662c080d71331 0x310e1c787970122 0x2e62622c9831835) (w 0x9243848b998112 0x5cc39a87971886 0x2c9a621c38f02ea 0x2e6439a4c478426)) (q (w 0x312e2c086189733 0x35c3848249030e 0xe3c0ba81731732 0x1e5c3be8c430ff2) (w 0xa6c11d89989733 0x2e641c787970122 0x8ec06b8c4a9333 0x26643fc81870536)))) (q (q (q (w 0x2e641c787970efa 0x11402e88b8871f 0x136c3fa438f871e 0x2e225ccc4871333) (w 0x6c4434b89868a 0x6e0dc81bd010e 0x21aa621c95715f5 0xc4c5404c4b8122)) (q (w 0x313e0488854989b 0x165a295c3850a55 0x111c4cc4c518b7e 0x6d40db85709333) (w 0x23d60aa88f4836f 0x8b2629c52d12e1 0xfc35f4c558122 0x316604488b898af))) (q (q (w 0x10a44384c5b808a 0xe561ca80ac98bb 0xe224e6c0911399 0x2bda62fc443077a) (w 0x23d456a4c6182e2 0x1a4c2f748f598a6 0x1fec49284870516 0x24426d87f511ea)) (q (w 0x1c24120838f0ffa 0x23d63d7879718b6 0x1864214890511e1 0x1862478c7f3008a) (w 0x23c437281eb1382 0x1df447a87f9030e 0x1c24120838f0ffa 0x23d63d7879718b6))))) (q (q (q (q (w 0xa2c2f788571735 0x145429687fb124a 0x24426d85710fea 0x1c24120838f0ffa) (w 0x23d43d7879718b6 0x241661e85ea91eb 0x1b92492c0910516 0x61c49281eb11e2)) (q (w 0x1ff43be88f50ff2 0x316c3848241071e 0x15c2478c7af0f2e 0x163c3d748f58a5a) (w 0x249462088f0924b 0x27cc3ec48f18f5e 0x10a43f780b909ba 0x21aa4f9c7af0122))) (q (q (w 0xf7c4f94c3d91de 0x1e5c62d870911e2 0x13744778c6093e7 0x101c01f86bf016a) (w 0x24462d870913e6 0x1ebc1c787fd0f2e 0x23c63d7858f11e2 0x6ec2b784d709a1)) (q (w 0x9a456882991466 0x1ff40ba81730e6a 0x15c24f9c8f1071e 0x9a414b8c538376) (w 0x1f6419f886698c3 0x10a426d84dd0fea 0x1b9405987fb03e2 0x318413687351592)))) (q (q (q (w 0x9bc38489f30efa 0x1fbc478838f0ffa 0x31864f988f10536 0x2202631c5871735) (w 0x9b439a8ac91466 0x284c14d898d0886 0x23c41c787fd18c2 0x2e642a7488193e6)) (q (w 0x2cc21d863510ae 0x1c2456486e503e2 0x9a4136826f0e6a 0x1fbc2c4842907be) (w 0x1ff43be829b0ff6 0x22044f988f1071e 0x1bec0c387f88c6b 0x8ec3be84550c32))) (q (q (w 0x23c42b5858701ae 0x1e5c20384110ff6 0x22041c787fd0c6a 0x18d647889f30536) (w 0x220604883e7133d 0x9a4136837d0e69 0x2e66136873493e7 0x9b44f981750e69)) (q (w 0x84c14c49f384d2 0xa6c53b81730e6a 0x1ff4478863513e6 0x10144ff438f871e) (w 0x112e22584708c6b 0x23c6221841713fd 0x14021c7c38f0ec1 0x2e62295c4fd0a56)))))) (q (q (q (q (q (w 0x146c27e49f384d2 0x112632180d50892 0xab4158889d1195 0x2e66030819c8c87) (w 0x2282630c5330ae1 0x31362038443189a 0x90447a84190e11 0x14e40364c658476)) (q (w 0xc541898b310aea 0x27fc1e183bb174e 0x904384841911e2 0x76a18ac7f30476) (w 0x83439a4adf95be 0x2441174b318406 0x31a601f876098cf 0x31b60608c6b8d7e))) (q (q (w 0x772637c4470a01 0xb742d54c319862 0xb7424e45ab97fa 0x644589449d95d2) (w 0x31c633e852a95d3 0x31ce10680f503b9 0x1e5c2c8809110e9 0x10a426e87d9067e)) (q (w 0x31b43b087ef0f5e 0x762636c7af0fde 0x11ba63ac1b50372 0x6940644c77857a) (w 0x244117822d0252 0x25c5e488b88193 0x316c384422d871e 0x181e0cc8606845f)))) (q (q (q (w 0x14b43f986430df5 0xe3c5988c308c87 0x2c5c2d085a69863 0x5c462b45a18b0a) (w 0x1fd43fb84b90b42 0x1e5c3d784db09ae 0x16863fe87fb0ec2 0x1afc62bc49513fd)) (q (w 0x29d4384895b02e2 0x1f643fb82e90972 0x16143f984dd09ae 0xd4e1a989fe98b7) (w 0x31b43f68c5b0ec1 0x16843d787970ffa 0x18d631a844298b7 0x256c3d74c7986a6))) (q (q (w 0x110a63dc7fd0f2e 0x31e435f4c7d86a6 0x316c63d8c7982e2 0x168463687af0fe6) (w 0x27b419a863498b7 0x1d843f984d70fee 0x28dc58b85f11306 0x168462d8a3718f2)) (q (w 0x1ebc3cb87f30ffa 0x10642b945a198da 0x8ec3848635896e 0x215432f8af709da) (w 0x13743fa8c3d090e 0x1fec2c5809109b6 0x168463687af0ec2 0x18d42534c5b8f2e))))) (q (q (q (q (w 0x2bdc32a823b0e12 0xba44cc8a9710aa 0x1f643fb858f0ff2 0x115426e84d70c86) (w 0x23aa31ac7ed0122 0x31ee2fb8c7d06aa 0x1e5c62d86350ec1 0x18d62d08c6d0f5e)) (q (w 0x5c22380c907a9 0xa2c0fa85970b7e 0xe3c0e087330fe2 0x168c31a816902de) (w 0x27bc44984c70ba2 0x1e5c04887ed11ca 0x271a00bc7af0b16 0xa0c384854b0832))) (q (q (w 0x1a0400b823b0482 0x1fdc24382e90bd6 0x135c3fa87d9187a 0x31b404884db09ba) (w 0x18d43cb87ed0b42 0x1d843d787fb0b16 0x129c2738322802f 0x224c54b860f0caa)) (q (w 0x163c3fc82e91332 0x135c32187d90fee 0x1d843f6845509ba 0x1e5c0488635002e) (w 0x169a00bc5a10f5e 0x215432f823b13a2 0x24426d87f510d6 0x1e5c3b087fb0b16)))) (q (q (q (w 0x16846368017080e 0x196c2a540c98f5e 0x317c37281fb0516 0x21ac35f85eb0d02) (w 0x136c3fa8171090e 0x162c20380910fe6 0x1e5c06487610ff6 0x168463680170f5e)) (q (w 0x163c62787968193 0x18942678c308b7f 0x298c2b985370a72 0x135c2df823b18ca) (w 0x101c3d7879709ba 0x31b42d080170192 0x5c0648c790ec2 0x5e63687af0fe6))) (q (q (w 0x8ba064c6a309e1 0x19ac2f9828d0482 0x136c3fa84870192 0x101c3b085770122) (w 0x1e5c3d78017146e 0x2cc2117c5a118da 0xa362968bfd043a 0x1214146822d0ec1)) (q (w 0x23142f889830192 0x101c11787fb062a 0x1ebc1c78797146e 0x5c2bb85a118da) (w 0x5c0b88c6a802f 0x31043b040178f5e 0x8b657985f08193 0x5e3d780c9002d))))))) (q (q (q (q (q (q (w 0x6d406f801b03ad 0x1c5c28b871a8037 0x5b60b6828e845f 0x2fe2146c34b0619) (w 0xd2c21e430d8582 0xfec0e189c4862b 0x26b42e686da8387 0x26b44f286de890b)) (q (w 0x168629686fa8a6f 0x2a4a2dfc977104d 0x7b435a45cd904e 0xf9436045f18d9e) (w 0xfd430046358da2 0x10b43e8464387f2 0x186232dc2a50f8e 0x116c2a4466b82fe))) (q (q (w 0x297c61a473388be 0x2c006800e8f2f 0x231616b8b108fe7 0x1aba4ccc1870c31) (w 0x11d24d6c0b90182 0x12e43f249c58582 0x25540f685e4938f 0x2c00685fc93a3)) (q (w 0x28de05c870693cb 0x2a4e0c383610a01 0x2bce2c880b915ed 0x2c4641e83e5100d) (w 0x158a598c3e70e05 0x51c5fa456391ae 0x1e845cd87a697fb 0x9b413489fa9863)))) (q (q (q (w 0x38c1348b96987b 0x2b461348ad09883 0x1ce2627c04d17f5 0x316e401800d0016) (w 0x634632cbf51805 0x2f435f4c6b927e 0x1b1c3f94c6d8dca 0x1b4c05e86ae8fe7)) (q (w 0x2cc4f24c119822 0x9b46164c7997e2 0x32061fd871898ff 0x320e38383fb0fd5) (w 0x14fa640cc811085 0x37c08a811f04ae 0x2cc3834115840a 0xf9437b411f8dc6))) (q (q (w 0x14fe31a80bd0dce 0x1c4231aca6f0b99 0x31e663c8bf10166 0x2532642cb570e59) (w 0xe1c54f4c878e5a 0x322e12d859a9913 0xf22010c02103b9 0x7fc5fb43c98562)) (q (w 0x1d5431a85e497ef 0x21ec5d9864c8c6b 0x2c514487b8d9e 0x264643589909453) (w 0x140a229c453172d 0x12cc5748bf5040a 0x2c7c49f84df1916 0xd1c64444b384be))))) (q (q (q (q (w 0x29c44428681068a 0x3226243886b1826 0x2db20bec15102f9 0x20dc41988310a2e) (w 0x32360bd89e496db 0x2792647c4b91545 0xd2c43d49e58e22 0x1514435868110ea)) (q (w 0x96412d8c8c90f7 0x2a743888299053a 0x32361a586ae953b 0x2612648c87507f6) (w 0x32445384c939742 0x325656c8c929923 0x2212498c9311309 0x141c2414c978a2e))) (q (q (w 0x12c54289749933 0x121c0488990950b 0x17e430288dd1937 0x1c0428b8864993b) (w 0x2443d487a50f4e 0x2afa391c0910e46 0x207c2aa4abf8122 0x2b9e2198ae68aab)) (q (w 0x30fa5d2c4311749 0x16041274c3f8b1e 0x26d62c189b4849f 0x270a2d3c5870b4d) (w 0x116c18049c38822 0x4b6063812c8603 0x219209ec0c70279 0x32c5cf445b8166)))) (q (q (q (w 0x6e0dc801a90cb 0x307a33dc58d0cf5 0x9ec44b442f885e 0x2a960488aa4912f) (w 0x9c218ac42b0629 0x24457b42718122 0x242e048890a8857 0x26a54fc733153d)) (q (w 0x113c284409b8b1e 0x2e7e2bd8c4e95ef 0x2ada5f3c09117cd 0x14cc4e14ab78862) (w 0x219622f88648a67 0x225a0acc1ff02b1 0x16040e348978b16 0x279425c89b4838f))) (q (q (w 0x26d65f9875513b6 0x13b41a584b90d95 0x52c5fa49c389e2 0x307e3968c6497eb) (w 0x1b72627c4870cf5 0x8da632c6b7017a 0x5ec4f144af895e 0x30660ff8c1893c7)) (q (w 0xa6a64fc9af1925 0x12e440a417d82fa 0x152431985649943 0x7dc42b892d07fa) (w 0x29bc4728a971542 0x328e28b80910492 0xf1a031c1ff00c5 0x28cc1ab8ca58396)))))) (q (q (q (q (q (w 0x2c5426a82f8994f 0x32a6048875085f3 0x32ae3cc83f10e01 0xd84654cca907a1) (w 0x32b64058a470f4e 0x276c2f2809110e1 0x32b44214caf971a 0x26445378be4995b)) (q (w 0xe5620983949963 0x104e0f08205195d 0xa6c0ff81790bc9 0x1792659c9e30532) (w 0x173265ac25b04b2 0x179265bc25b04b2 0x2c3e5878cb984ce 0x2c00680cd004d))) (q (q (w 0x151412c8115190a 0x9e0a6820912fe 0x13e4066c2c11009 0x63460141158746) (w 0x14f41f184cb17ea 0x18542b84bf5927e 0x2c7c0a38bf69977 0x12e42d34cbd832e)) (q (w 0x33061a18ae6997f 0x330e0cb825b17ed 0xb2662c8531321 0xffc2fa402d93ba) (w 0x51c63549dd81aa 0x306412f8b1f0536 0x2c0068c9c828f 0x3ac4d388c2998f)))) (q (q (q (w 0x14bc28b84b9088e 0x1db43b9876b0a5f 0x230e3b7807b0ee2 0x216e2d3885b0c99) (w 0x29724d3cb670c99 0x20ec36783150696 0xc5640c87fb1086 0x204c25c851710b5)) (q (w 0x216e40d8817102a 0x1d545f8845b13c9 0x313c3cd445b93b6 0x297604887a10d6e) (w 0x206c40b8c971025 0x313e65f855496cf 0x325e4c88cb104f9 0x2fea658c4dd0f29))) (q (q (w 0x2af443d4cbf89ae 0x27944ed875517e2 0x8ec12c825b181a 0x1adc0e18700957b) (w 0x1e743c987250f36 0x70e04887a90f4a 0x1ba43868ca30f35 0x1f2439d881b102e)) (q (w 0x2af655e81c310f6 0x320432e84d50fd1 0x1e9c048886b0c62 0x215c3268c169947) (w 0x1d5425c85650d2e 0x96412d8bf313b6 0x145c4d3464d8476 0x1ea43d287a10972))))) (q (q (q (q (w 0xb3c5fd49a78f46 0x244391879a859f 0x15941f8822e8e47 0x2ed62b28bb50ad2) (w 0x188c31a845b1819 0x5d414c81e103fe 0x193465a4cc982e6 0x5d46648ccb89ae)) (q (w 0x179422d86349993 0x96c0f08205181a 0x3324509829b053a 0x155459a869688b7) (w 0x30344da85e513b6 0x13340ba825909ae 0x116c103829d0532 0x22a45f9445b806a))) (q (q (w 0x5cc2cf893509ae 0x7fc08d862302ce 0x97414c829b03c2 0xd414084db08b6) (w 0x7840ff8cae88b7 0x216a266c17302ea 0xc5231acabd1822 0x320438c86f50166)) (q (w 0x21ea18ac6351032 0x70e0e18b671822 0x70c40c8c111945 0x59c2668299062a) (w 0x9da0e1c17702ea 0x70c10382990036 0x6e0bb817309b6 0x210c41d8c8113c1)))) (q (q (q (w 0x21ac3488c971032 0x136c391823b09ae 0xa6c14e81e1040e 0x244442401b8036) (w 0x2e342f289db0aaa 0x133414c81c384ce 0x136c0b981750036 0xa741358412862b)) (q (w 0x6c18a8a130536 0xd9a00dc03508b6 0x28cc18ac3290132 0x22a449a43298036) (w 0x7fc311859f17e6 0xa0414c84d703c2 0x332c0b9817502ce 0xc52194c32902ea))) (q (q (w 0x6c519832909b6 0xb3c4f18450862b 0x169a194c2070532 0x135c5f984b914c2) (w 0x5d411d81670aaa 0x276c26d814d04b2 0x24d41948175196a 0x81c14c814d04b2)) (q (w 0x193218ac08b062a 0x2f642f284db09ae 0xa6c14e825b040a 0x192a18ac3151426) (w 0x5cc13b832981ce 0xc545fd84cd0532 0x5d426682990386 0xc545fd84db02e6)))))))) (q (q (q (q (q (q (q (w 0x24426b89a68387 0x2e121b3c23b192e 0x28cc4c683c70716 0x135c41d8bc507be) (w 0x244656886b0d22 0x20fc3fd88430f4e 0x6c209826b06ce 0x8ec509831517f6)) (q (w 0xa7410381e10536 0xc545fd84db0386 0xa6465e829a8037 0x70c66185028387) (w 0x2f1c0ac82568387 0x24d46488c0c82b3 0x2fec0b9817702ea 0x2fec0bb8a5d04f2))) (q (q (w 0x9e60b3801b0386 0x1e8c25c8b2f1961 0x224414e431589ae 0x2f8c27543678f3e) (w 0x24b44c1823b178a 0x59c34186890536 0x121c25c88a90a9e 0x104c0f083668827)) (q (w 0x135c3d187a90f4e 0x2e321b3c0910f42 0xa6c3808a1304d6 0x3194059817713c6) (w 0x121c1b3879b062a 0x1ea43d38bfb0f42 0x6c0e180910dba 0x6c0e18bfb09b6)))) (q (q (q (w 0x9e613c829c862b 0x1d146628a990e25 0x9e618a827903c2 0x9e440c8c8114e1) (w 0x121c4e14279862a 0x5cc1338c0d0aaa 0xa640b3817502ee 0x4e406a4367853a)) (q (w 0x207c53883f7198e 0x124c24887430f9e 0x153c3a28cc50a46 0x7840ff820518ba) (w 0x1a0432f873306ce 0xcfc316445190d6 0x9e4228881910ea 0x6c0e18bfb09ae))) (q (q (w 0x322441b4279862a 0x1f5c41688431036 0xc5400d84f304f2 0x114601f8c1084f3) (w 0xa7440c81e11989 0x214c25c84ed02ce 0x116e435865f102a 0x167c266ca7f198d)) (q (w 0x8143a28503903e 0xa041b381e103fe 0x2c3a1b3c86b0cbe 0x1a143678cb313c6) (w 0x116c22883670dea 0xd9e435863117f6 0x20dc3a281e11929 0x2fec26b83671086))))) (q (q (q (q (w 0x9e418a801b0386 0x5cc33f827684f3 0xd9e14e829902ee 0x114600d81c317f6) (w 0x331c2ff813913b9 0x207c3d08713060e 0x148c29087430f9e 0x15343a284930922)) (q (w 0x7840ff82050a9e 0x1a44340873308a2 0xc5400d81c310d6 0x242c1c583c688b7) (w 0x15941ef8515131a 0x1c6425c82490bfe 0x135c22d87a71076 0x2a5c2ee886b0d22))) (q (q (w 0x6c0e18bfb062a 0x7843a2427984f2 0x9e4421883708a2 0x313c5f94279862a) (w 0x5d40b9826708a3 0x116e14e829902ce 0x7fc0f082810a05 0x116c0f08745040a)) (q (w 0x140e435865f17f6 0xa640ba81731971 0x188c2664555853a 0x15540f081ff040a) (w 0x99c49a44cd9056 0x26440f0829d0532 0x9e4266850317ca 0x6c0e18bfb09ae)))) (q (q (q (w 0x9ac4904279862a 0xa741948298862b 0x260c22d4329840e 0x179413b8b8d1836) (w 0x5d40b98329126a 0x9e4103829d0532 0x70c5fd84d709b6 0x18a40ec401b8036)) (q (w 0xbc0d5813c8387 0x12a42b2854b0216 0x24b442b8471094e 0x198433188510ca6) (w 0x111c28b84ed0cbe 0x1dbc3b684870972 0x1d9c3b887730ed6 0x230a13cc22702ce))) (q (q (w 0x1ec00f83299562 0x2cca13cc01b04f2 0x6c04a8b5f0132 0x9e613c84d508b7) (w 0x65c11b86a7178d 0x322c5fb81da899b 0x9e613c8197099a 0x1a6400f819503f9)) (q (w 0x9e4024845a899b 0x5d40b3845088b7 0x121c60b445182e6 0x562281c9db0a96) (w 0x8dc22d8879032e 0x16f20acc27909ae 0x9e619482990982 0x2e3449a8c4508a1)))))) (q (q (q (q (q (w 0x299a194c17302ea 0x564194818f02ba 0x63e0ac827903b6 0x1b3c0488c2f0c59) (w 0x63c42187a71076 0x56413c816702ee 0x1e8c29787a0831f 0x1a3a13cc0910f4a)) (q (w 0x7740d080eb00c2 0x121c0ed81a1836a 0x8ec13c88e513de 0x9e4435869116da) (w 0x6840e142798476 0x111c04888e513de 0x20f441b8be50f52 0x122443e41a19082))) (q (q (w 0x77407584710916 0x147c28e829f0252 0x195c2b285690952 0x12e4223869110fe) (w 0x1e9c41d8c4b1836 0x1d3c3ea8829106a 0x8ec0d08279107e 0x63c00d8159052e)) (q (w 0x5641948bfa831f 0x70e0c781a183fe 0x63c0e186230ee1 0x424017812c8387) (w 0x11c425384a90b4e 0x69c42886531306 0x30c446886810d12 0x12e422389390272)))) (q (q (q (w 0x1e845c68517090e 0x1ea43d2879d0f46 0x7840ac8c970122 0x69e0c7820503fe) (w 0xa7c1c3851f10f9 0x9e612485ff0aca 0x122413c8a7f0e31 0x20a43ea874f0916)) (q (w 0x1a4409c84470972 0xa7e60d86571896 0x19a4237831f0c59 0x21fc32b84a7053e) (w 0x24460d84b9088e 0x1e9c41d87710bca 0x69c41f8843106a 0x63c0ff82050386))) (q (q (w 0x2b2c655418f82b2 0x69e2b285690a2a 0x5645fd83290539 0x70c0c886988387) (w 0xa720e1c01b031e 0x6440ed429f82ce 0x1ec14e83290323 0x70e0c781590386)) (q (w 0xfc42b28add1009 0x70a18fc2490bfe 0x9ac0d341a18342 0x8dc00d829b0476) (w 0x2e3425c81a1031e 0x5640e1820503fe 0x69c3498696834f 0x326c24381c303c2))))) (q (q (q (q (w 0x1e8a0d3c1c303c2 0x7840ac81a71936 0x326c3d441a78386 0x70c0f08159034e) (w 0xa6c1358c14834f 0x21ac348831f0e26 0x1e8441880910972 0x6c0d38837103e)) (q (w 0x7fc0c78159046e 0x6860d081c3040a 0x9ac14d817317f5 0x159456e8a46834f) (w 0x70e38c82490bfe 0x179218fc55517f5 0xc7c0ff8205034e 0x6c43586910386))) (q (q (w 0x20ec25c87a70122 0x8dc0c781a11086 0x5660ac8cbf02b2 0x233c62a8a4f07a1) (w 0x1e44fe418f8bb6 0xa5a0d3c3730343 0x1ea0e1c26b02e6 0x136c5fd4297803e)) (q (w 0xca61b983dc863f 0x53449b80e117ad 0xb3c0bd8299053a 0x2fec0ac829d0532) (w 0x114414b801a88a3 0x241058ace8037 0x11fc60e850e8417 0xddc5ce8199074e)))) (q (q (q (w 0x6a105c20b12ea 0x77a00dc15909b6 0x3fc16684631932 0x327c0448975159e) (w 0x94a0accc9f0416 0x8145fa420b87e2 0x97c14d80630532 0x3740a342538036)) (q (w 0x2c7c25984d5026e 0x4de00d825f04a6 0x97c14d806307c5 0x94e00d813709ae) (w 0x5840988aa718d5 0x65c58f82371626 0x97c09b825309ae 0x94e5fd81378036))) (q (q (w 0xa5e129815f0539 0x2e342f28c9b182d 0x7840ff82051246 0x94c09b801b052e) (w 0x94e0ba829c826f 0x51a14bc4dd0fc5 0xa6c14c83e3040a 0x51e5fd8c1904be)) (q (w 0xf8e20c826f1975 0x110c14d862f0ae5 0x51a228c41904de 0x136c00d813709a6) (w 0x7c64f4137826e 0x23640fd86d6828f 0x11fe05e86b888b7 0x122e5c780c1167d))))))) (q (q (q (q (w 0x2fc36e44b3812a 0x283448144c18f22 0x2a0a287c97315b2 0x21e45e3825702c2) (w 0x95e0cb845512e2 0x2ab228ec1fb0e89 0x1e4401f86b702e2 0x155601f828c8a5f)) (q (w 0x167e0ca88831645 0x29ea2dec09512e5 0x76c07a822502c2 0x4dc46c81951646) (w 0x58c4c088d882c3 0xe620b0c13702c2 0x17e4433833f09ba 0x19ea112c09508b6))) (q (q (w 0x17e4007848702e2 0x8940b18981007e 0x4dc2de81610966 0x5842978ad682c3) (w 0x1ec0b0c091026e 0x25404585fc844b 0x12ce23f86de88b7 0x169a297c09712e9)) (q (w 0x2bf42ce8855028a 0x7e40fa83870c02 0x21244258745110a 0x23944f7865f090e) (w 0xd1c43586810e66 0xd166098a71068a 0xd161a28a0911ed 0x1ec214bca09052d)))) (q (q (q (w 0xd1414b45db9662 0xa5e09b8161044a 0x1eec3d88a9b0f59 0x4dc2458224868b) (w 0x18a644380868c47 0x75c07a803f1822 0x188c02e805b0112 0x89414b874503c2)) (q (w 0x22438940f582c2 0x3d43dc85f90172 0x29c207ac137052e 0x18120b0c09107ce) (w 0x1c620ebc0f5012a 0x202c3d381610112 0x25c07a81d70c0a 0x18120ebc0f50c0a))) (q (q (w 0x2e438c82258112 0x4dc07a87bf03ae 0x75e1b08c6e81eb 0x1ee43de871f0f75) (w 0x18b659989e88c47 0x171a0b6c1f902d9 0x76a2e3c86b0bd6 0x280c3d6463580c2)) (w 0x17402f85128c97 0x30405f86ac8c9b 0xcc3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,14499438098204019736582),(5,1026919682631073927),(6,1026919682631073939),(7,80274013601808),(9,1324114368224616471),(11,117660630597718),(13,9298276011972355948638),(15,14429921343),(16,8486470663288825249975),(17,381132867843024945416319464148066944294922),(18,16617053857904990317674203731435069449),(19,76171513983568989845381297),(20,954875282531164297),(21,900817243528568966),(22,7674638260566769148044),(26,138553499066542),(38,12550848575),(39,13355924648406880313355),(42,133605763907758),(49,106115422937269),(55,2028466291749516073564784185065478),(60,1058469622188753101),(61,11677712446),(72,516155),(77,4237577169922119051442187765099595662447050786),(80,981890284097585215),(82,14832533653),(100,117653516066849),(102,8486484108109022879815),(103,11476811910),(104,12013682822),(105,15234908294),(106,14905419600110310195234),(107,1581151),(108,11611029638),(109,12147900550),(116,100617059360914),(120,1324087979945549830),(121,123617129618052973334986786),(122,74961887142613322904117342),(128,828759649557880980),(129,12952510513),(130,1035927981531652230),(135,4722789871818260496446),(138,846820508149126330985944309782),(140,9187577528183787217063),(143,7600761203479598972961),(150,30225285546889652440727562),(151,1751958532116537354),(154,103916332499115),(155,1116998822741934174),(157,1139544861982884049),(158,30225396254380090508771338),(161,53332488609854),(163,14429904959),(164,14020088512500852416604),(172,76171477315283915418058935),(173,34760196392146287500460061),(176,38689205319406829955186717),(177,12416393279),(182,792320315233275877970132860945),(190,8744625989032181301392),(196,11289668611578937106450),(197,53332488609866),(198,8412557571359201657000),(199,1022612225890261608217790873659),(200,133603012305077),(201,1121529913046163637),(206,837769598330101906),(207,133603213631623),(208,8670996659068286460114),(211,8966176091094701007063),(215,133605092802707),(216,126034796609696959604080660),(219,139102986346675),(225,869295894897729693),(227,4612167955269932269616),(228,1121521666642026703),(229,15101239504),(233,1135026963334570077),(235,111829881547431942942285874),(242,134703127953589),(254,101167352111250),(256,12282380423),(261,114852565094406981922807837),(266,127006479401023),(270,139104597278893),(274,136349979033720),(276,1008919575893114961),(277,11585118260682304167978),(278,1445724207043969072),(279,9298248970029465772060),(280,7084369478404239851583),(281,1657393389597687888),(282,102266326270010),(283,15705358563),(290,1139531665762648237),(295,1657393389329195085),(297,106115221545129),(299,9298276039460415529135),(312,63145348290971402350547985950191345693),(313,1855553423341944936),(316,19084608424911073897227272737965378333444705984738815713230877),(318,1117025763930816617),(319,9335169527060293624013),(326,113259362132049),(328,37782879876052239530565649),(331,5030607089436986091373690085949472),(335,12953518129),(340,14794739153262386675778),(351,1139536065151500488),(354,8929282598548832698575),(359,869298643609649246),(361,864791193677455376),(362,8458366497383761163935109322858556),(369,1135028616763613340),(370,12952510521),(371,9187568545176607219914),(376,12175256455500821782538),(379,36573806464478319221342230),(380,8929287110394730086570),(381,8634067138824709456076),(384,297137347494716228791800496162),(387,309521584144417456451582492706),(388,124523344331401877609070604),(390,62266321312731439733334087),(394,106114617548957),(399,15503671390),(404,1094495670428688586),(405,1135030266030686301),(407,12953551023),(411,13577380156182440050705),(413,916177787583101432530488442964),(418,856725237389638869256942272576),(425,1121521666642026641),(430,38689869442725882024812606),(431,12215001142),(435,76171292622638455861928092),(436,13577366647034503503951),(437,12470512453668838203410),(439,105565600006207),(442,8486488680436113498246),(445,8966135553199758000274),(446,136902151110825),(452,1026944424327389329),(455,117660227911766),(458,1013427026764472460),(459,9335115476167445512380),(460,113259496652878),(462,309521584070567438007828676663),(484,1117015866649149592),(486,1139544861848600785),(491,133604085973087),(496,139103322202320),(497,76473708765680673073037469),(507,122408351372412926619615298),(512,1040432131183329426),(521,557131353072147028912986972216),(529,1135030266232520860),(530,1585320401456857105),(532,1835103),(533,38689094508320405579890717),(534,38689574245281106435366974),(535,100953940049925980071526479),(548,549957784193497929607120731413282958934050),(549,108211921663782136115421222),(550,16242262243),(552,1139539363686260893),(553,1139544861848338609),(554,1859759),(557,12550455324),(561,1908921),(566,309520072064607570598071566368),(569,38690090808164962095530022),(572,100066095317046),(575,7084198295981418356761),(578,1116992773347090489),(581,864787345521254433),(582,2454431560583041301546289728946210),(583,13208413748962376736809),(586,123708816728209),(587,1117021365884239977),(590,9335174024060367970472),(591,837771247731761298),(594,63145347830456800377844449370605846571),(599,15906685155),(601,7084234350619175419937),(608,7084387477404552478753),(611,3514715),(614,968376736504209471),(616,130307833036972),(628,316949223642192417309625614368),(636,1540294300586926102),(641,511826555561595488103416499110964175511608),(642,145657470096019569166547312004427082432546),(647,8966153550553756844166),(654,38690090803656414330339353),(659,13724918087124272185396),(660,13724936101522781667380),(661,921139219441970303187357696050),(663,14698340486),(664,109416789780675346681192522),(665,9335147004664445837516),(667,1116998270905163831),(669,1117027414004367540),(670,9335169527061367193780),(671,76170370100764090078830625),(672,1135043461982617785),(673,1135043461982617780),(675,7708226811946787259663774789345328),(680,1139547611231781052),(682,113261442506833),(683,7896075762190894997590),(686,130870942632534542473691168),(689,12802616916633994494044),(702,233105055793214),(713,14351864145614343323654),(714,4612167954170420625456),(715,14315123789751604543522),(716,14942159955973048975366),(717,8966176069101918019757),(718,15089887040847405711394),(719,8486344547653704114310),(720,76473745663672971553325268),(721,3547451),(722,2596457946619469236292359765483580),(723,1657391190574424112),(724,3210102807980673679430),(725,9335174031210347692209),(726,3449113),(727,3547417),(728,35063091988392191936053318),(729,3318049),(730,14499591230488700059682),(731,14794739135668052885538),(732,106115490046105),(733,14499591248083033849922),(734,12550783110),(735,15369650290),(737,3285287),(738,1139547610225057999),(739,5131994362031248947687684754047008),(740,869296444452053046),(741,309521584070432316275179323424),(742,1089970077414260850),(744,237503102304318),(745,129207314849999),(746,2580791),(747,3449143),(748,3547447),(749,8043645193034236928064),(750,3416379),(751,3039547),(752,16443342985),(753,8929237562002467578061),(754,1116991675178483832),(755,9298276040561604878514),(756,9798991939),(760,9150404794861318774800),(761,3547457),(762,14942313105852063088706),(763,1139547610225058000),(764,126453636186214),(765,133050705952882),(766,85771705958428),(767,114852675792881974466011165),(768,15052993570294320398402),(769,3187019),(770,136349240836216),(771,1094498968963309715),(772,124524082079557739037982752),(774,128652659441770),(775,3514703),(776,3187027),(778,136355885498548),(780,576512433376944178),(782,136355885326525),(784,2028466290842674116885172300431366),(785,40213893525851410879625655606084878374),(786,599233709292125307270466224332),(788,6789158507985086054534),(790,73148498570861901555843206),(791,130307833077937),(793,309521583849251543470790049826),(794,116010826260627),(795,13355924648408021327914),(796,103366643761299),(797,9335169527061367455956),(799,11806479192865622130736),(800,1139544311153000629),(801,123314123386407213708361757),(803,102266258841655),(805,8486466157489234174016),(806,16309305491),(808,8929215044004330766538),(809,3383659),(810,3416427),(811,3481963),(813,70730203804383279225266238),(814,1585320401323024416),(816,684626314707607585),(818,16242155731),(819,7121294494496553648182),(820,4612167960768430080062),(821,806214708352221243),(822,76473745623141674888298696),(823,828759648484098193),(824,3449203),(835,100949254004974105169363023),(837,37782879826512643830841361),(838,8486321992267675230262),(842,990912328639324365),(844,118209782366271),(845,1026944424931295389),(846,9334921798840996798588),(847,15369461850),(848,869296994879168658),(849,15101296721),(850,38689205256349839109177376),(852,2028466291749516060052333485178886),(853,309521584107519482298601316414),(856,4243215057748434214986),(875,83572682702872),(893,9003105606939157643476),(911,316947410622438425180156444710),(915,37782879876059936581877777),(917,12885680192),(918,1026919683100868776),(920,8634085096041432768608),(921,206716776947813),(922,963869287847886934),(924,119856566419546),(926,8265010638717283434592),(928,15369724038),(930,4722911475055714615352),(932,127008023134343),(934,792320313167227029267520159773),(936,190773858123838),(938,1135006073687965820),(971,20771215915288153484462613428554760226),(1017,810742502202146832),(1058,105564794388529),(1059,1504255607157899334),(1060,196819561537603),(1061,196819561537571),(1062,15302631633),(1063,517964540790104134),(1064,3383655),(1065,1117019166458323040),(1066,38689094508322055652769824),(1067,3449209),(1068,36573806500499418652082201),(1070,11806344084876599435281),(1071,125358755643545),(1072,309517956149306867213540851746),(1073,9298248997517256466510),(1074,37783396502000237560561704),(1075,36573806509522562973106208),(1076,124523823969273488976912416),(1077,227057741840446),(1078,134705476894920),(1079,1094473127419191359),(1080,4722911482202540195896),(1081,626472622208501129055070486728),(1082,4722803383715915874336),(1083,4464575975086600011801),(1087,3481959),(1088,316941969976580762539573641245),(1090,544999333499224126),(1092,921139219441970303187357958226),(1093,12281389107),(1094,125358554357963),(1095,3023183),(1097,235304079048766),(1098,9150287688076867641403),(1099,4464535439940503601184),(1100,102266795728959),(1101,102266258858047),(1102,133605831188693),(1103,133603213598854),(1104,1139547061408858332),(1105,1035943925054292115),(1106,14020088512500382261301),(1107,38689611192819047526432838),(1109,827014676003959744623006056502),(1110,139104596893867),(1111,37782437037097581654917152),(1112,8154325639884241059904),(1113,1139547611231568050),(1114,74053679865627192362205216),(1115,8929282601297611768013),(1116,117657543163990),(1117,100067302817846),(1118,12214452278),(1119,100065357119542),(1120,138548264091772),(1122,2434178864865653283477311055216692),(1123,3514721),(1124,3481935),(1125,76473745623141674552754376),(1126,309517352092310997363459358749),(1127,3383643),(1129,9335043399328464011404),(1130,1008911882130563130),(1131,3121499),(1132,105562915258432),(1133,123155101302880),(1134,102264380375098),(1135,102265118572602),(1136,9298028310144627409052),(1137,8412728729038447321295),(1138,230906032537662),(1139,106115490054193),(1140,1139536065151492249),(1141,1139536065151606984),(1142,139102986444973),(1143,119861130412127),(1144,1121521666642018461),(1145,1139536612692541596),(1146,1139547611231649980),(1148,1026944424327389391),(1149,981902378725531702),(1150,125908712865887),(1151,15369126022),(1152,954875284611547270),(1153,133603213631654),(1154,1445718706331541559),(1155,36574285980735697817370656),(1156,235228254685754516121892102166),(1158,16980418780),(1159,1139534415481438418),(1160,3449175),(1161,13651113095330339184727),(1162,11806479223652350386217),(1163,1139544860908986573),(1164,98967724851368),(1165,98967590600839),(1166,869295343665315976),(1167,2810191),(1169,139101174358189),(1170,117660630130774),(1171,127005875388591),(1172,1139536064883155144),(1173,8929215044004330725581),(1174,3416445),(1175,9150593972441799458873),(1176,127005942538386),(1177,1855589157469749328),(1181,14315123807345938333762),(1182,116560917594261),(1183,16980418748),(1184,105564860842042),(1185,16309330098),(1186,9298276039463033012434),(1187,8117436682278578323596),(1188,12550455386),(1189,2596457946922180315549132560752669),(1190,1139547611231699122),(1191,66498742345067553988214924),(1192,3383631),(1193,2892111),(1194,819754099772031030),(1195,3416411),(1196,2842967),(1197,4612109392530448449568),(1198,136352327803005),(1199,16644571265),(1200,16644833409),(1201,136354475802753),(1202,106115154256008),(1203,8486484121853924925523),(1204,8929260079443331440723),(1205,1134992872366907451),(1206,8486340029205837258813),(1207,1135002774078496829),(1208,134156727500975),(1209,11678138502),(1210,12282118278),(1211,16309330130),(1212,1026944424931418269),(1213,102266326302778),(1214,9150404784419448447030),(1215,16711983288),(1216,102816686727315),(1217,3481969),(1218,101167351873670),(1219,1116994424628682904),(1220,1860050425496617010),(1221,3039553),(1222,15101296841),(1223,9298010295746184970396),(1224,4722911475605470429240),(1225,3121529),(1226,316950433453554850310979813432),(1227,316932297389292601654840262688),(1228,4722884448507866341431),(1229,1135043461781430389),(1230,119860593279071),(1231,38689205319407381120532512),(1232,3416435),(1233,864790096045736000),(1234,9150639008432972570679),(1236,13651153631026661179442),(1237,123160000249952),(1238,702640713217089569),(1239,12349530259),(1240,8043465029807218565175),(1241,3121467),(1243,792320315233275877971072516128),(1244,1693423836756500536),(1245,139104060407925),(1246,28714386558320192837124125),(1247,139102985822269),(1248,284754923422195783419971239965),(1250,13208332681419566997542),(1251,1053955570891857998),(1252,139104060407989),(1253,76473708765686722736128212),(1254,1414193508939948087),(1255,1094498968963571890),(1256,74960116241692341310070841),(1257,4612109392530448465962),(1258,123154295685178),(1259,1896150141888307256),(1260,9298086821201158496334),(1261,76171477310752275358351477),(1263,1693419987257778232),(1265,106115154387089),(1266,810742502202245148),(1267,1089998668676251814),(1268,1035946125889749126),(1269,73148424815413553761272020),(1270,1657393389530382384),(1271,3449191),(1272,1026944424931451080),(1273,9335016377732847435862),(1274,7084252354570109820987),(1275,1026942225505468620),(1276,120409409241152),(1277,124806650757288),(1278,125359426822348),(1279,136904500322508),(1280,1116998273120706712),(1282,15772155968),(1283,8634112159971199967296),(1284,4722803383715848765472),(1285,8929260061856581927058),(1287,1035928531555958918),(1288,125908712800351),(1289,12953493680),(1290,106115154436265),(1291,1139544312227045589),(1292,1089990971020689543),(1293,1657384043480358991),(1294,119861130453138),(1295,1117012568180719711),(1296,1139544861848600780),(1297,981897978263421023),(1298,117112015798416),(1299,11342594182),(1300,1026919682631073959),(1301,9150454358654328406168),(1302,981897980679020598),(1303,981897978665754648),(1304,139103322112205),(1305,136353804820632),(1306,16617195862012337906097615151594356742),(1307,7600761173241754034209),(1308,1053959974374162527),(1309,125908444364895),(1310,117661570023519),(1311,129206979248223),(1312,130869798934401972481490969),(1313,963883579753939039),(1314,1089984369185931345),(1316,12953518253),(1317,14362402902),(1318,14362493014),(1320,120960977641674),(1321,963883579619401744),(1322,119861130149983),(1323,981902376712265752),(1324,12618090917005437362255),(1325,12953518141),(1327,123617277192009961460531234),(1329,1139544861244612796),(1330,14430126281),(1331,1089973376687325330),(1332,1094498968359362743),(1333,8412544060559849750675),(1334,123709823754385),(1335,4612231017210527072312),(1336,4722803383716721180704),(1337,34760602292582301121044559),(1338,316950432973840415854866948125),(1339,1121502422705234089),(1340,96718677547956825762299933),(1341,102816753819818),(1342,1630371791766306890),(1344,125359426732185),(1346,8523364136590689566854),(1347,1121529913046352057),(1348,1099011914909311159),(1349,1657384043413250121),(1350,133604756594739),(1351,1089998115900416135),(1352,1612355193965133894),(1353,111829881506892948957519927),(1354,139101174431901),(1355,228707009282110),(1356,38690238350587406040956957),(1358,869297544768921628),(1359,62476312257366017395436917140472004674),(1360,37783396492988639789695036),(1361,38690238436163497690366014),(1362,576512433376944170),(1364,3514711),(1365,4929066279031579845472555744346172),(1367,9335151509363786260680),(1369,38689094494807957900247062),(1370,316949223531480426020239458329),(1371,1558304301117038671),(1372,123709823770769),(1373,3579091739246523301913),(1375,1414199006430904349),(1376,183624952045642),(1377,837769597994287167),(1378,105565331505215),(1379,15705333935),(1380,106114684625049),(1381,1099011914909573335),(1382,1121529913046130869),(1383,14430126215),(1384,139101174407321),(1385,119861130461395),(1386,1139547611231781084),(1387,105565599940671),(1388,133603012305043),(1389,1860038328519876682),(1391,9298276039463032774834),(1392,106115020071065),(1393,136904500240588),(1394,12349530287),(1395,1504258906229702735),(1396,1139544311555612853),(1397,38689574254288856049901630),(1398,1139536064882999453),(1399,136902151110809),(1400,309521584107325804422531121177),(1401,29319919406308679481688093),(1402,8265136760399987286172),(1403,1099011915513651410),(1404,316944085080139150590644453408),(1405,1558361475855908955),(1406,15089887047994768236578),(1407,130306826453197),(1408,136902151209143),(1409,1139544311555875029),(1410,1053937976423866443),(1411,139101174366365),(1412,1540294300586926150),(1413,792320315380849830561017430048),(1414,1504250109599760391),(1416,9298212975316300472413),(1418,1090000867967975594),(1419,11806479192865622065184),(1420,869294795520090166),(1421,940945655755223051409396727853),(1422,8929070911221921120426),(1423,1094478076094898346),(1424,38689906390261073732845630),(1425,102816619479187),(1426,123709353738368),(1427,106115221594269),(1428,136354475983053),(1429,851282596369686674),(1430,7121294492848293650486),(1435,100065289551926),(1436,100062068351030),(1437,4243233078744281964623),(1438,8265109719003764891705),(1439,11745247248),(1440,109417084843002236905455690),(1441,8966135548799832473746),(1442,114852675792886373519163437),(1443,73450582456316567458594962),(1444,16617053857906804222948496783427518481),(1445,127005942538415),(1446,8043465016613079097377),(1447,76473561110659443088392348),(1448,6863008549519725232191),(1449,5132053817913626361669021955743900),(1450,111829918476942290041921591),(1451,15369437304),(1452,1878064824006098994),(1453,11437499272096421175334),(1454,15369625702),(1455,126458267320526),(1456,1878064273109434418),(1457,1139547611231699154),(1458,1657439570428264496),(1460,1121521666306465887),(1461,284754923422195782868470538262),(1463,119861130420319),(1464,14631485535),(1465,13651113095330943262770),(1466,9335174031210079281335),(1467,8264843975289668640829),(1468,105565331505246),(1469,8412584591307564245127),(1470,1139516820946280621),(1471,100617260753031),(1472,981886985562701887),(1473,986390585190768703),(1475,68915671629080378624761991),(1476,16617317549041412627748213487919570978),(1477,76473561155699287719903404),(1478,837768498281513018),(1479,105564861513792),(1480,995415378779332754),(1481,76473708765660331235451051),(1482,7084252339176946802713),(1483,1139544861848338604),(1484,950361788171845811),(1485,13872528070710125191224),(1486,12282282131),(1487,12215238719),(1488,12349530247),(1489,74960522101592658407694488),(1490,12322906976431257542726),(1491,1013422628717961364),(1492,8966153565948462915718),(1493,9187505475537685807239),(1494,136902151209113),(1495,12282118289),(1496,12550725766),(1497,9298248963432396005392),(1498,63143441566232495411131400889119375420),(1499,7121262966551994310710),(1500,1026944424528715983),(1501,1026944424864309455),(1502,37782879880563536007921681),(1503,1026944424931451095),(1504,995395579582996534),(1505,14630510679),(1506,1711436585058926652),(1507,9298276039463032750258),(1508,8929061901823173083271),(1509,309520072064607570597802934301),(1510,12214648886),(1511,15503638582),(1512,127005807689782),(1513,15772074038),(1514,13208386729564038815782),(1515,8523422685585540047020),(1517,9187577554575019221164),(1518,9298194954321929101383),(1519,108203325458526339015991366),(1520,1121530459983372463),(1521,15100256337),(1522,1135043460975263849),(1523,11437499272096421175318),(1524,1121521114201645228),(1525,20771215915288153484462606280588328994),(1526,100065759191064),(1527,121506236194840),(1528,810742502202212376),(1529,1053941280395296874),(1532,927840490828922958),(1533,12483674206),(1534,1026919682966642856),(1535,599233709661055685143284015162),(1536,8265123242997524987979),(1537,1139516821147631786),(1538,1139544861982597307),(1539,36573585135081780064796704),(1540,67706708632200790344679456),(1541,8265123215512351850589),(1542,1008905284121591904),(1543,5756041755716806778913),(1544,702645114417979425),(1547,1035926881885814886),(1548,139101174423733),(1549,233104854466619),(1551,76472970675220451356410024),(1552,792357796103220073476047437872),(1553,11806208975238779568176),(1554,106115489980561),(1555,113261912113215),(1556,1099011913835569335),(1557,15235121323),(1558,106115489964177),(1559,37782879889570735396880401),(1560,931005871429762087546587136056),(1561,2434178864865468816027776591470626),(1562,123315045737123898500644930),(1563,1914089222441812010),(1564,4612167957469895024682),(1565,1026944420635943057),(1566,1139535513248047272),(1567,1657381842779119633),(1568,1139544861848379573),(1569,1878117049399214171),(1571,136902151151773),(1572,108202698242201285848326219),(1573,227057741840443),(1574,76473708765682324488282265),(1576,10884029392041627942946),(1577,1139531664621772981),(1578,172627352576050),(1579,1121521666641600657),(1580,117658281361494),(1581,981883686357368922),(1583,1026944424863801489),(1584,1139544311153205436),(1585,1693419988130259000),(1586,6862873421734660751393),(1587,172627352576042),(1588,14362484822),(1590,7895891089862395871265),(1592,1010270902270517682980094640178),(1593,136901480013993),(1594,103916131229862),(1595,13208337187768711635017),(1596,54408008319310178454085665),(1597,1139547610225057937),(1598,1121521666642116753),(1599,139101174341777),(1601,9298086840441269624910),(1602,6789212565475876470904),(1603,626472924476817994559859818664),(1604,174245177351909002993616636807082565681184),(1606,702640713217220636),(1607,38690238436162947934552126),(1609,12349530258),(1611,5111781311528204660937307818803256),(1614,614087779583022852168930279480),(1616,1053965466496508000),(1618,9150598488137800417432),(1619,74961702814823761507975312),(1620,4722789871818260496443),(1621,8043618171438351753274),(1627,8929093430319905046642),(1631,15772106846),(1632,1504258906229694481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2456446 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1ae231bc4470c6d 0x198e4d68703016e 0x19ee2bd8577132d 0x19fe10e82750ae1) (w 0x28f2342c52d080e 0x299a347c045008e 0x5fc10046938012 0xf426b88450cf6)) (q (w 0x11426f467b8e56 0x90405a867b0d2f 0x5c21987070f2a 0xf452980d70e56) (w 0x1e5405a89bc8cf7 0x1cac00b84330e0e 0x24c40ef81e102fe 0x24046867b01fe))) (q (q (w 0x26406b803d14a6 0x27f4214467b808e 0x1a5e02386968d4f 0x1dbc3b9896f0b95) (w 0x120c23181dc8e47 0x1d241668373089a 0xb3633d869701fe 0xdcc03c89770d4d)) (q (w 0x15ec39144638852 0x26450544838ee2 0xb342318009008a 0xb3616684d30cf6) (w 0x118e40284310fc5 0x1a9c155804507ad 0x2450c43d78d1e 0x1a3c16683d70cf7)))) (q (q (q (w 0xf5c0238a1087af 0x10c436042cd859a 0x1a3e4c589a887af 0x181c26e82cd12e5) (w 0x8dc3038a43046e 0x1a9e26a8697859a 0xb340cc84d7141d 0xb3434b86a71486)) (q (w 0x181c16680d08d2f 0x8da353c3730a26 0x25dc21486a70342 0x5a0d0c69706e6) (w 0xb3406b84dd0a1e 0x2be234bcbc311de 0x15ec2bb848703f6 0x6641bb85128d4f))) (q (q (w 0x1c8e26e80548333 0x68434b8429075e 0x27a41bb8974905b 0x68441682cd0d2e) (w 0x1a5e26e88a28343 0x298a416c4dd0ed1 0x228407181550c2a 0xb142684845880e)) (q (w 0x178c20388a1108a 0xb3429742c58852 0xac418786508bc7 0x211642c86e2861f) (w 0x21663fd84330fd1 0x10cc3f188450fd1 0x216e2f18b6e908b 0x25d434b8333074d))))) (q (q (q (q (w 0x18b234bc85b059a 0x1a5c47789e900be 0x68616681a10bc6 0x1a5e40684310fd5) (w 0x28f242dc4d90341 0x21e642d81a109b6 0x6be22681af01a5 0x1af2226c4430851)) (q (w 0x12045ce43d787ae 0xb3433283a712ea 0x120622681a110f2 0x23ac4ba809502b1) (w 0x10a424083b1075e 0x216c2f18a11059a 0x56622681a110f2 0x120638384310e15))) (q (q (w 0x27f242dc57b15e1 0x288a13fc3b104fe 0xe2454280fd173a 0x56416684290752) (w 0x178c4778a110342 0x26220acc1a109b2 0x153403c868106b2 0x1e6214857713fa)) (q (w 0x27320d0c69505f5 0x1a3c31f42cd8bbe 0x178e0b881ed030e 0xada2efc5df0a01) (w 0x1a3e1d883af1056 0x208c28189930291 0x39441788271056 0x13b20a4c0e701c2)))) (q (q (q (w 0x15dc4ca450391ce 0x94404c87a88d2b 0x2d4356487992d6 0x277c269846290f7) (w 0x2c453c85ef10ae 0xecc51781f10af6 0x287c0ac8a2d0852 0x2f043bd487d8d2e)) (q (w 0x2c4483488382b2 0x20bc4cd871104a2 0x101c4f888878af6 0x27c2448c4290812) (w 0x1caa451c37312ee 0x228c44888a981ae 0x1a3c1d98bef03e2 0x224621483a9080a))) (q (q (w 0x1f0a218c431100d 0x196e2bd85770cb6 0x196c3198bc50e8d 0x15a448385230a42) (w 0x9441ef85ed125a 0x29e42f788570a9e 0x105c240857b0162 0x1a5c06b872b13fa)) (q (w 0x7c42bb8a1111d6 0xecc5f78891143e 0x21f422688830852 0x120447580d70e56) (w 0x10a450889fd082e 0x105e22688831122 0x8b2218c4310fc9 0x1c540b8885d0686)))))) (q (q (q (q (q (w 0x1c6c38386af0da6 0x120626b899c889b 0xbee158837105f5 0x23bc32dc9f10885) (w 0x105e21484171476 0x290c43ec0451479 0x228e21987ea9107 0x230e2148723082d)) (q (w 0x234605880bb0d5d 0x2ecc41c82911011 0x1a52117c22f0a2e 0x1c5438984b9090e) (w 0x15ec117846d04a2 0x2fbc1ef804111a2 0x13740ac84850ee6 0xecc26c869b1152))) (q (q (w 0x230c20b84290886 0x8bc26e8770845f 0x7c40a4422f882e 0x110c1d983df17de) (w 0x8bc415878509b2 0x105c0ac84290aee 0xafc21441499186 0x52620b882d0292)) (q (w 0x1aba117c87b0da5 0x15ec5d986d11796 0x105c26a81488523 0xafe32d84288293) (w 0x2244221446d8292 0x564214846d0f0a 0x2dbc20b41498292 0xafe15f81498292)))) (q (q (q (w 0xafc04b804711fd 0x23ba0a4c4170292 0xafe0a48429075e 0x105e0a483af0851) (w 0xafe15f84dd14aa 0x1b3a236c1710b29 0x5c435342918522 0x196e45187fc8b2b)) (q (w 0x1a5638484330e0d 0x1a9e3fc84330fcd 0x28e426988450fe9 0x153c2718bc513be) (w 0x17bc49688570ad2 0x2c443c8a790bda 0x2fbc42c86950cb6 0xebc1ef84070812))) (q (q (w 0xf043958485131a 0x10a42bd857701ae 0x17b615f814902b2 0x9445e247f589b2) (w 0x21ee05d800e908b 0x8dc20383d91289 0xab421484d5131a 0x1fd415f85ed0292)) (q (w 0x10446884828feb 0x1cac2048bef090a 0x10a426e80d7131a 0x17b415f814902b2) (w 0xb1415f44838fea 0xafe3fa84170bda 0x52415f83c10905 0x19c01241498852))))) (q (q (q (q (w 0x1dea012c07f0102 0x19e0ac877d0866 0x20637184330dc9 0x39c070821f12fd) (w 0xafe61f86ca843f 0x10cc03b8b6b0f29 0xb160338159071e 0x1c043d188450f51)) (q (w 0x10a41d88b70882f 0x35c10f44838292 0xefc221815913e2 0x120c0a484290786) (w 0x120e2bd8bca8293 0x17b60a484410851 0x16560a483350b29 0xcd40b8822d10b9))) (q (q (w 0xea41c4422d8292 0x524214822d07ae 0x28b40f88a1111de 0x10c450f88a902b2) (w 0x1df61d98a2e8863 0x1a5c47784290862 0x2abc05d88b48863 0xe2418983d7072e)) (q (w 0x35c39583a913fa 0x284447781490af6 0x56451681f10852 0x10a43be8431143e) (w 0xecc214443191de 0x10a41d884308d2f 0x17b44c6443191de 0x20c2218c4290862)))) (q (q (q (w 0x2f94116883b0b2a 0x15ec2bb817115f2 0x1f42428149066a 0x16523bec0bb02b2) (w 0x2d7436386ed0176 0xd341d489fd0d1e 0x1a5c218814906a2 0x295a347c8a90852)) (q (w 0x23f4214822d1502 0x10441c98a208feb 0xd340f687f50ffa 0x1afc3fb815911f6) (w 0x10c447e88f906a2 0x22a40a48bc30852 0x1fd65e1868f0ff6 0x5241a7869b16d1))) (q (q (w 0x2d4466485d8852 0x1fdc3f688a902e2 0x52421483510d7e 0x1fd447e885d0e12) (w 0x21763478bc30862 0x23f442e866d0ff9 0xd341a787f50d1e 0x5242148bc30862)) (q (w 0xdcc4f881a08863 0x10c40a4842905b6 0x20e411686f28cdb 0x5c435b468f8d9a) (w 0x260c2b289ed0486 0x15343418689125a 0x52419a85770a2e 0x8b437a45778972))))))) (q (q (q (q (q (q (w 0x56424285770d9e 0x8b428b883a8d07 0x113434782910906 0x217c5f7848511a2) (w 0xc4420184090712 0x5240ac842907be 0x1a3a148c66d0862 0x1e2c41f81ed0d2e)) (q (w 0x178c3d1444d82b2 0x120e0ac87890d96 0x178e0ac86970909 0x120e2f185770905) (w 0x1e9c38c80b50d15 0x234241883b0d9e 0xdb41c4844d0132 0x10a414881a106b2))) (q (q (w 0x19b42188149066a 0x136c3b942919152 0xea41c486d10efa 0x52421486970dee) (w 0x263a148c8a90522 0xdb614e829b130e 0xacc1ab803d0e81 0x10c40a48291055e)) (q (w 0x6841b9827e8523 0x10a41488407121a 0x10a2148c4310292 0x20b414881491772) (w 0xa4621483b10522 0x1136454825108d9 0x28ec32d838914a6 0xa4419a86951472)))) (q (q (q (w 0x100c203814907be 0x11b621884290812 0x1b1c417844d0e21 0xf7c19a88e31046) (w 0x11b41a88409080e 0x11360a484290862 0x220a236c39d0f29 0x120e1488431012e)) (q (w 0x524214834f0e45 0xe743d145778906 0x120c1a8868f0d06 0xa441c781490852) (w 0x1e221cec1ed02b2 0x12141ce868f0d06 0xd440ac80d70e56 0x15dc0a484290906))) (q (q (w 0x11c1de8900873b 0xd3c1a68431012e 0xe7421481490906 0x25c0238604873b) (w 0xe762188483073a 0xe7404b80471181 0x10c404c84310906 0x28841c988f8873b)) (q (w 0x120c1a6839d121a 0xe760a48429089a 0xbea226c1eb0459 0x8b452983890806) (w 0x28e421881490852 0xa4403381eb1476 0xb140468706845b 0x20432d822d0d4e))))) (q (q (q (q (w 0xa441c784330862 0x1134376422d82b2 0x1e1441186c7105e 0x8b41a885ed16d2) (w 0x10a41ce814902b2 0x8b621880991152 0x27fc173831315a9 0x24340a481a107b6)) (q (w 0x10a41168407073a 0xd3c46541a18862 0xe744868149069a 0x6842188429080e) (w 0x10a41ce83c3045a 0x2ec2ca84628343 0x1a9a116c3d709a6 0x11b2148c695058a))) (q (q (w 0x2164353843303e2 0x564033865b071e 0xea41c4822c858b 0x28440d081490852) (w 0x287c47780d70e56 0x10a447783b1145e 0xbd44bb89fc845b 0x684214832906e6)) (q (w 0xf74258851085f7 0x28cc4c682b706e2 0x145451d81a10852 0x2c4484885b02fe) (w 0xca642c806700ee 0x26341ab81771479 0xca4395836d1466 0x23434a81490852)))) (q (q (q (w 0xe3c21987950cb6 0x5642f6822d05f6 0x8b42f682fb0102 0x1e9443c85ca85f7) (w 0x15ec45787a70e02 0x1ea44e088408653 0x494194878f0e36 0xe241898b1511a2)) (q (w 0x2341d489fd111a 0x8b40d081490852 0x56424282fb058a 0x20ac0468886824b) (w 0xbec0ac8485024a 0x1e2092c8a9045a 0x145c37681a1090a 0x56436d81870dea))) (q (q (w 0x1bdc36e86f31152 0x8b417d81250102 0x4961d8842880f3 0x294c01181270049) (w 0xe2417e88af00d2 0x16b41dd89ff00fe 0x7ac0588a790bde 0x10a40a4857b00ee)) (q (w 0x1f7c03380d70e56 0x1a54219872f0f86 0x1e540408125011a 0x49432d838f0866) (w 0x8b40ac80d7043e 0x22dc4ff402580f2 0x1a624081a080cf 0x682012c0250132)))))) (q (q (q (q (q (w 0x23ba012c02509aa 0x9203cc0250d2e 0xe6443e80258d2e 0x564012838f0866) (w 0x1e404c8079012e 0x522012c1a109aa 0x1e6012842904fe 0x1a4203890d034d)) (q (w 0x1fe21480250342 0x1fe03f8a3f0341 0x1a4203890d00f1 0x1e603f8429004a) (w 0x1cac04c808d0521 0x273206bc06901ae 0x202092cbe70baa 0x1e603f807901ae))) (q (q (w 0x1e434b80671899 0x1a4203890d00fe 0x13540d080250852 0x234411740258342) (w 0x1b74058870080cf 0x1e629b877680d3 0x20f43f58ab71019 0x2065e2880680ff)) (q (w 0x1f0425c85811295 0x1c0c3d887bb0f5a 0xd6421640d7804a 0x52606086ca824f) (w 0x2f120acc0911615 0x7c44c841038206 0x9438c86d30dfe 0x69e2638ab68343)))) (q (q (q (w 0x942c0809115d5 0x8be5a687b0845b 0xa46012858d14e1 0x237a081c10313d9) (w 0x1e4406086b7007a 0x2443358aaa858b 0xab420f42fb804a 0x52440a43298556)) (q (w 0x1ba405d86c28293 0x944ad434d8cc2 0x1f745758814869f 0x89c18f4351804a) (w 0x942d24371804a 0xbee12482fa873b 0xf5e0738461178d 0x32fa20fc3770339))) (q (q (w 0x10c60128429844e 0x10ce25c8563156d 0x2ada226c20f03b5 0x312a231cbc511ae) (w 0x161c421446d804a 0x120e012899e8903 0x8dc4a283770139 0xe4421883b1044e)) (q (w 0x147437644b186e2 0x25e441587b7103e 0x2444ae83710962 0x12c601283b30762) (w 0x15fc28ec1370339 0x25dc41583d706ee 0x6821ebc02501ce 0xbec38c8713090e))))) (q (q (q (q (w 0x16040128091026e 0x1dfc0f887448343 0x1b9c402857f026e 0x25e41b881a11016) (w 0xec41d984b107ae 0x94113809107be 0xf5e0448bae8343 0xdf2258c02515d5)) (q (w 0x244258453782ea 0x16041ef88150fba 0x310c56745638ffe 0x15de0128399152e) (w 0xf443068359159d 0x15dc3a88025156e 0x10e22bdc0250aef 0xf446386c10682))) (q (q (w 0x15ec3ed87391126 0x2441ef80250112 0x6842b185830846 0x9457d8b5e8343) (w 0x15ee19f87da8ac7 0x32fa0d0c4310341 0x85c1294431804a 0x16961748a7c8b2b)) (q (w 0x17ac2f789d7031d 0x162c0fd80b10516 0x203404883df12d6 0x2a5a0c7c0250e36) (w 0x24403f89570b0e 0x1e3a2d6c0251086 0x161c09b874503e2 0x1f042d684d3106e)))) (q (q (q (w 0x25e442186f7031e 0x2441ef83b10766 0x63e01281a1105e 0x20f417483df0315) (w 0x1dca0c5c7eb101a 0x63c40d818b09ae 0x941e8418b8342 0x6860128ca8831f)) (q (w 0x1ffa1e8c487187d 0x1b8a2d6c02514e2 0x2e43ff45cb9576 0xc7a2eac7b10e16) (w 0xaac57a45e3804a 0x17be05a86c08bdb 0x31540bf8ac71299 0x2fec55b862b0b46))) (q (q (w 0xd3425987b28cb7 0x142c1bb851c8967 0x11844bb882b0b0e 0x147601288eb01ce) (w 0x1422330c5871075 0x136c11b8971083e 0x147423382b6883f 0x20d228ec411082a)) (q (w 0xebc475466b8b0e 0x1a0e51b87ac8cdb 0x1f844bb81271045 0x205455b87dc8d13) (w 0x1a2454b866d12ae 0x1a3e012809107be 0x62a34ac8f30cd9 0x50c34146978d1e)))))))) (q (q (q (q (q (q (q (w 0x244353c02514e2 0x257c1ef869712be 0x221454686188d2f 0x684409824106b2) (w 0x24440c87b30e1a 0x134c353802512be 0x257c04883df0d2e 0x1a5e113818b0d2a)) (q (w 0x2d2c0ee80fb052d 0xa2c0f081ed0efe 0x10ec31e8bfb0be6 0x1ffc38580b90482) (w 0x1a5434b880b0f62 0x62c113809107be 0x27da14bc02512be 0x2441ef842d06b2))) (q (q (w 0x18f640a87dd1022 0x18f426987451025 0x1ecc42f86e903f6 0x257c04888111032) (w 0x62c14b841d0832 0x172c3d6463d804a 0x1f822e5c0250286 0x18f42e5885f0286)) (q (w 0xa5c20e809107be 0x8bc2d645cb8316 0x172c40187ff10be 0x257c14b8419083a) (w 0x8be0c5809107be 0x1a3a14bc3af0a39 0x62c117829712c2 0x111463b451d844e)))) (q (q (q (w 0x1a044f78509153e 0x21ac4728515070a 0x214c17e8359110a 0x134c21081a11026) (w 0x156404884f307be 0x25843e488190722 0x8bc28e82970fba 0x68601282270316)) (q (w 0x197c2b784b70a05 0x1d14435851503c2 0x134c4098853110a 0x20644b081a104de) (w 0x89c048851d052e 0x686012818b045e 0xdc454b89570ac5 0x9421a89610122))) (q (q (w 0x50a0d0c1a107be 0x1f6c3ff809107be 0x62c0d088030cda 0x1f7432d88148343) (w 0x8be01282270762 0x10ec21c833f0d05 0x142214bc0250b1a 0x2fec26d823715f6)) (q (w 0x89c14b8631119e 0xe445a7823b045e 0x62c0d083b10a5a 0x2f82117c02507be) (w 0x14b4620841f0412 0x8dc24d8bda852f 0xa5e14b8bfa86e3 0x6840c58227045e))))) (q (q (q (q (w 0x50c3ff422f804a 0x2441ef822f0fb6 0x18aa117c1a10762 0x9bc1e787b71482) (w 0xd640f082e90476 0x25fc41186ed127e 0x204440187e112ee 0x2441ef822f15da)) (q (w 0xed41dc83b10316 0x9421480250342 0x6860128b788317 0x2574421858b0f81) (w 0x2a240cb85e6845f 0x251422285a4876b 0xe7434883590ca6 0x1c043c88251082e))) (q (q (w 0x8bc3ca87a30f52 0x108c26d8054882f 0x1342bb441f85c6 0x10a6012894506ee) (w 0x8bc20f8237076a 0xed61ef818b082e 0x10b432a85150a61 0x105e1748a97191e)) (q (w 0xed621183a90769 0xed4281c4d700a9 0x2a5a1dac2e30846 0xb8c02a82570142) (w 0x24b4012822f0846 0x62c3cc83df0102 0x1ec4406870b04a2 0x108c1718503076a)))) (q (q (q (w 0x206012841680ab 0x204323801f06cd 0x1e9c2bf801b0eea 0x1e643ca87a30f52) (w 0x9402a818b07be 0x95e2c08480845f 0xea4012801b0851 0xf7c12b841f046e)) (q (w 0x8be2118055045e 0x15fc1d989b10825 0x6c3bf841f100a 0x203440588070afe) (w 0x942118055045e 0x108c171850280ab 0x15621183b100aa 0x18c2117c02517f5))) (q (q (w 0xba41a0843d15b6 0x29c43cd42e3804a 0x3fc4814367804a 0x2c7c04780ce876b) (w 0x1f944e384a88827 0x33c11c44178fd6 0x206a047c89f011e 0xed4209441f9942)) (q (w 0x10a6054822f0342 0x10a221ec02500f5 0x1d8a214c05509b6 0x1a244bc448189b6) (w 0x4dc26d822f009a 0x140e012825707be 0x140c01ac4db0069 0x120624080550852)))))) (q (q (q (q (q (w 0x10a424083b10069 0xda44bc879a806b 0x121c1e786271306 0x1ea43d387a105d2) (w 0xf7c3cf87950f46 0x25141ac808b004a 0x62c01a8237113a 0x22c3cc442980aa)) (q (w 0x10a602a818b0852 0x12062c088990101 0xf7c16282e3167d 0x1e4411784810332) (w 0x16043ca87a307be 0x2e32162c79b0f52 0x311c0e1829d02ea 0x1dd4040801f0c8e))) (q (q (w 0x28545c640818b02 0x8245668bfb0386 0x1ea41d882c50102 0x8dc1ef87950f46) (w 0x10a40c5808b004a 0x1f02040c055006a 0x104a162c5810b1e 0x2a60cb8b7f0152)) (q (w 0x9740478b7b0535 0xb8e1d88428811f 0x1ffc05480a10285 0x1541ef808f05c6) (w 0x1e640c987db1006 0x8dc214818b0102 0x135c0408763006a 0x1e6c2608c08806b)))) (q (q (q (w 0x9401a8bfa8103 0xd40458054806b 0x15626b8b78806b 0x23e2c685811035) (w 0x62c01a879f0cd9 0x1e6c05c83668143 0x2a61b788d50f22 0x2a4380841d10bd)) (q (w 0x1e7c1ef87a70102 0x49c284408186de 0x14b42f187a3046e 0xf7c1b788d50102) (w 0x2843ca8799006a 0x244f440818316 0x2b0c32340a99686 0x2a41ac8377085a))) (q (q (w 0x1e8c1ef85e3046e 0x16243ba87950f32 0x2840c5879b0f4e 0x9414b80348143) (w 0x20621880810142 0x1a22050c4db00f5 0x200c41587b70b16 0x49e01288968153)) (q (w 0xd41ef80a90cd9 0x1d7a054c081009a 0x1fa43418c070aaa 0x2820c9c0250fba) (w 0xf7c57540a1804a 0x945384297804a 0x1c5405c87ba85c7 0x204c497874486cf))))) (q (q (q (q (w 0xdbe01289631032 0xdba171c96305c6 0x17544b1829706ce 0x2a4050819305c6) (w 0x2a6040804d07be 0x2a40c9c4d700f5 0x2a426b8ac5004a 0x64e01281928153)) (q (w 0x2a6054808b0101 0x2a414bc25f065d 0x2e8a054c0350102 0xb8e12f8b9708a6) (w 0x2a601280a900f5 0x2a2087c025021d 0x16aa054c081009a 0x2c0c5a943678236))) (q (q (w 0x14b404084db046e 0x1ec01a80a90762 0x27ec643407b804a 0xe4411b8b5286df) (w 0x1ec56284db0762 0xd4054852d0102 0x2b8a02ac02500aa 0x97c602893f062e)) (q (w 0x2a4296808100aa 0x24fc5714055806a 0x2a402a841d04ca 0xe9a02ac0350102) (w 0x211c1e782b906b2 0x19743188951119e 0x2e43ca82e907be 0x1a5401287910f36)))) (q (q (q (w 0x1e8c3cc80350e02 0xc7c3d0407b8316 0x1b7426081fb10ce 0x1e443d3833f076e) (w 0x106457680250f36 0x62c3cf879500f6 0xed44ba4081806a 0x25d2054c0550102)) (q (w 0x65c05484df16fe 0x27a2040c0550102 0xddc0cc81af08f6 0x20602a80810012) (w 0x143a054c025197e 0x166a0d7c903003a 0x135c0d7426584c6 0x154054808109a6))) (q (q (w 0x1e9c2c381368103 0x154040818b004a 0x4dc33689608153 0x2a412f893f00aa) (w 0x20601280350102 0x20403d841d15c5 0x32fc0c5879f006a 0xed4069407b804a)) (q (w 0x14b4614837716ea 0x9945f481da8153 0x2dd40cb80a9046e 0x62e26b82368153) (w 0x1ec1048be117f5 0x154040852d0152 0x1fa201ac025006a 0x26cc55f405590c6))))))) (q (q (q (q (q (q (w 0x941cf407b8416 0x2a6012843e8103 0xf4a0d7c0250875 0x941e7420b804a) (w 0xe7e0128438863f 0xe921d1c0250745 0x941d043a5804a 0xed601283d48743)) (q (w 0xc8a1e7c02510d1 0x941924323804a 0xc860128320864b 0x1092193c025064d) (w 0x9453743d3804a 0x104e0128ab287ab 0x21aa212c0251569 0x944384429804a))) (q (q (w 0x10ee01286aa8873 0x239221fc0250ba1 0x9454b447b804a 0x140e01288928903) (w 0x9c228ec0250af9 0x9453a4271804a 0x155601288748a63 0x19a22b1c02513a5)) (q (w 0x9438f4577804a 0x166e0128b208afb 0x2212215c0250855 0x9445545ad804a) (w 0x17460128aa28b97 0x18622eac0251541 0x9461745e7804a 0x18f60128c1a8c33)))) (q (q (q (w 0x1292323c0251871 0x940e344a5804a 0x196e0128854838f 0x220216ac02505a9) (w 0x945524669804a 0x1a260128af28d07 0x3222347c0251331 0x9464b4695804a)) (q (w 0x1a9e01287448d2f 0x452355c025191d 0x9464e4115804a 0xb3e01282ce8e3f) (w 0x2a62391c0251321 0x9409b472b804a 0x6e012801a826f 0x188a07ac02501e9))) (q (q (w 0x941a24623804a 0x1d060128a08868b 0x582274c02509d1 0x942e34161804a) (w 0x171e1748326804b 0x2aa41d147458582 0x1c4c12487a08ea3 0xba421787f68efb)) (q (w 0x1fd62c08754885f 0xc023fec2190426 0xc0627884ef028a 0x1dba42ac03f0879) (w 0x1143b7485989ae 0xa740a685cc90b7 0x217610489e31602 0x218e42082510e2d))))) (q (q (q (q (w 0x162428188c7073d 0x85c10885cc90cf 0x216e42d85fa90d3 0xfc3b7486b8112) (w 0x1c5c05b86cd10e3 0x1343d2487590d6 0x4bc33b48798122 0x6a4261852705d6)) (q (w 0x17fc2b3820b0d06 0x2ed2097c249157e 0xa6c1b6823b0132 0x148c43084ef02ce) (w 0x197c34884930922 0x1f4c21487230872 0x21e42ac886b0e96 0x1bcc09b878b03e2))) (q (q (w 0xe241c083bb107e 0x21d440b8827066a 0x21ac38b80af0d9a 0xce427746838de6) (w 0xa6c06a81670bea 0x21842b4823b04aa 0x124c24885230a42 0x1c8c21c865f0d22)) (q (w 0x1e2c43c81f10852 0x1f4c412883f026e 0xd6c09742558e96 0x43c26385a30d22) (w 0x8b4281843f0852 0xa6412c87a50122 0x82a097c5450426 0xaec037c2c300de)))) (q (q (q (w 0x2aa426383a30742 0x1e2c43c80770a06 0x1014404812f10ba 0x9541d889ff0ff2) (w 0x209c341844307be 0x21d440b874b104a 0x1bcc38b80af0d9a 0xe82097c7e710d6)) (q (w 0x2aa426383a300de 0x1e2c43c80770a06 0x4dc16887f91012 0xf7c475866d080e) (w 0x209441384430bee 0x1bcc43a88170e96 0xfbc262830880df 0xaa41b5803105d6))) (q (q (w 0x16430885930b6e 0xe8433b86790586 0x12440d485290746 0x1c8c21c8aa90926) (w 0x1dc21285030852 0x1fe43c5887903e2 0xeec1d4883f026e 0x1bc19a83890702)) (q (w 0x1d2c3e98825104e 0x2bc3668875102e 0x2104379886b0e2e 0x2102018c7e7025e) (w 0x161c2c0883f18f6 0x16643a8817104e 0x1b3402c80410061 0x1bcc4358717015e)))))) (q (q (q (q (q (w 0xe1431987228063 0x2ed41f8818f0ace 0x7843a587d31012 0x140c26388410e2e) (w 0x20fc2c384290d22 0x16601881630436 0x60402c809710b5 0x161c103878b0bce)) (q (w 0x8ec018821b107e 0x37465b87a504d6 0x5cc3b7405984da 0x16652480590536) (w 0x21c015c0190055 0x21a037c5cd037a 0x1bc06f811d127a 0xa7414c83c1077a))) (q (q (w 0x21d440b805910d2 0xf0447540318062 0x17cc348809a80b3 0x244121843f0852) (w 0xf0434d406f8b0a 0x209c05a8717025f 0xc43de8875102e 0x1202103c8710d9a)) (q (w 0x209c62f4255925a 0x81e1038875102e 0x1b3405a886b0e2d 0x81e01887bd040e) (w 0x2ec12cc03f0d99 0xc43de82070de6 0x13743b740318ede 0x2a44a98324840f)))) (q (q (q (w 0xf0c00d42c3867e 0xc260a0859c8037 0x1eea1b5c98103f9 0x255c18f43a9940a) (w 0x223c19144258c2e 0x2b9c48f8a58898b 0x1d6c04889408a53 0x4fc0d4812c8acf)) (q (w 0x18460a3804c827f 0xed233bc361021d 0x6e42b8468386c2 0xb361668b548373) (w 0x10f2354c12b0d51 0x163c3d9474b89ba 0x163c3de47d38b1a 0x21a62bc874a90bb))) (q (q (w 0x1f4a435ca7b1639 0xada438c95f077e 0x1ec243ac58f0f6e 0x1dc3bb487d8b1e) (w 0x121403c48818dbe 0xec456385a080f3 0xb143e9895f0776 0x192a441c3cb0942)) (q (w 0x249443485a90b1e 0xba43e9895f0762 0x139453987b8910b 0xd8426d88850b1e) (w 0xec4492888310ba 0x110a272c7d312be 0x139421e485d8712 0xc2c2fb44e58af2))))) (q (q (q (q (w 0xeec43888750566 0x220e162895f0fa6 0x14b434281b712e1 0x2644418651011a) (w 0x10541d88579087a 0x21c44af83bb10ea 0xb14272887d0fa6 0x21a42c787ac858b)) (q (w 0x1a162bc819289cb 0x163c27282c50f76 0x139626987ba858b 0x63a304c4290c11) (w 0xd841d247d386c2 0x1e6c3a6870c874b 0x11ea434c2c50f66 0x1472438c4fd0ce2))) (q (q (w 0x5c427748759306 0xbee1f882fa90fb 0xb52441c5810fd5 0x9542b242d587e2) (w 0x9161318244910b 0x1202217c42f0645 0x157421f488796b2 0x223e62c87088abb)) (q (w 0x31a43f786bf016e 0x247405185b89123 0x22440458019071e 0x2dc63687af0e12) (w 0x31a435f87ef0182 0x1fec2c381368b73 0x2bc44747fb9602 0x31a435f89650dca)))) (q (q (q (w 0x81414e811d1496 0xf0c12b801a911f 0x27cc38480af0dca 0x31a435f888f0aae) (w 0x22e200dc7fb0b72 0xe3e1c78a4b012a 0x3243d7401b8036 0x1604442401b8036)) (q (w 0x7408240c98972 0x16602c8c5e803b 0x2a2082cb9310d5 0x14e45cb4557867e) (w 0x183c28145b981c6 0xe341ec8ad28dcb 0x1fee1f28482871b 0x1e241b082e90769))) (q (q (w 0x15a2435c77f0ef6 0x1343ba425584aa 0xbfc17848858122 0x223e54887b885e3) (w 0x1e342c389b90f0d 0x224e37286869123 0xce619e83390c01 0xa6c14c811b17f9)) (q (w 0x904162865a8237 0x140a44bc281016a 0xd3a3a8c2c10ea2 0x90c12a489982e2) (w 0x174628b85d084ab 0x109658483610849 0x22763d381ed0f21 0xa72451cb9f0879))))))))) (q (q (q (q (q (q (q (q (w 0x9e1048b01004e 0xa8c15384a70fa1 0x15941c385269153 0x10a4348824304aa) (w 0xee01d80528a4f 0x2d92262c4c509dd 0xf0443948ab82e2 0x111c43848af877a)) (q (w 0x22d619f81c690e3 0x1f943f181d70fb1 0x204a461c7db0fce 0xb041d247318e62) (w 0x23ac12288ca874b 0x279c24d84990016 0x91620a82448017 0xd844048b73100d))) (q (q (w 0x4543ed449989fe 0x126e5bb87b2822b 0x642146c28d0451 0x5dc14e41918406) (w 0xe8e03b83a289ff 0x233626e81c1184d 0x704466804d0eb1 0x11c4b948cd8122)) (q (w 0x1d7c0488759012a 0x2c0412f80268eb3 0x1d6446688ba804f 0x22ee26e87588ebf) (w 0x1140b28b230731 0x1d64048879502cb 0x114a3acc8bb0ebe 0x161c2f2475f8a5a)))) (q (q (q (w 0x22ee3ac843c8bcb 0xa6229cc5391881 0x21020ffc1ff18ea 0x11f428748cd8b02) (w 0x240ef864d08aa 0x3a445d450f832e 0x3a6287819703be 0x1ebc3de81d70f61)) (q (w 0x1ef23d7c7bb0f72 0xb143dd87b910e2 0x3dc10681dc90e3 0xe4c13f89ea81ef) (w 0xf430648d187c2 0xac429948d5812e 0xdd600483748a67 0xb120acc58502b1))) (q (q (w 0x106422147fd8ffa 0x155e2c6855691af 0xc3a07ac58901e9 0x242cf430f862e) (w 0x1626048874c862f 0xe5a0b6c58b02d9 0x1c9c3ac4397927e 0xbde17b87588b3f)) (q (w 0x188a344c0910d11 0x16041ce46238ace 0x1c9e0488896873b 0x22ba12ac09104a9) (w 0x1604355474d8786 0x1cae2c1872a8d57 0x59244bc58f15f1 0x159c438416589ba))))) (q (q (q (q (w 0x13a62c884e890e3 0x1a5a082c2630209 0x2e40b046978b0e 0x962c5802482c3) (w 0x3d22c5c7fd04ad 0x161c35340f58a8a 0x188e16286228d4f 0x1742161c58d0585)) (q (w 0x161412a457f8afe 0x16162c6874084ab 0x9fa219c5810865 0x38c082427f8882) (w 0x11062a28696820b 0x27ea0b0c59102c1 0x1e1a130c26304c2 0x91c5a245918142))) (q (q (w 0xc9406687ec8ba3 0x9a432040cd885e 0x97c49f8c1e864b 0x19062f28136885f) (w 0x14f434bc257026d 0x46c14d8b1f02a2 0x46e03180e504b6 0x81414c825f0d2d)) (q (w 0x18e031811b0c82 0x1fb43608cc11009 0x8162c387a68237 0x18c320ca15045d) (w 0x1794491822e8d2f 0x4dc12b8c190d2e 0x28a40ec406380c6 0x8242a28b57190a)))) (q (q (q (w 0x464167413780c6 0x53409b81ff037e 0x18c5808209053a 0x9e03180270c82) (w 0x25a2031c6e51981 0x46644389a10932 0x1e9a09bc4c10f35 0x10e20ecc6dd03f6)) (q (w 0x66c28941ff83e2 0x554396420986ee 0xb3e4a688f515aa 0x150a24cc89d0ee9) (w 0x55456a44c18726 0x7b40ac454391ea 0xc8c56082288c83 0x1a5e0b8865a8453))) (q (q (w 0x1ea2396c3e50fd5 0x1d064b5870104a2 0x202396c72d0fb5 0x4d458a47fd8582) (w 0x103417a84c90ae6 0x5c013838e826b 0x1e1c03b86ee802f 0x1b0a17ac7fd0742)) (q (w 0x198c38687b3016a 0x198e19f87ac881b 0x1ff620c898d10d9 0x1ea44ec49513f9) (w 0x384540407b830e 0x9c44848af882a 0x26dc41d48e383c2 0xc8a472c7bb0f12)))))) (q (q (q (q (q (w 0x111c54848ef85d2 0x12e411948f38582 0x106438888ea8467 0x5ec014803a91ef) (w 0x1c1c12087ac8053 0x27344df8b548077 0x28aa0bdc9a10bba 0x1ec247cc02704de)) (q (w 0x1b3247dc6e703d6 0x129a47ec7bd187e 0x1eec174851d0cae 0x21f247fc2c50f62) (w 0x3944ff487d8686 0x87430a8907848a 0x1d643a5421d81c6 0xbe2484c31d0c2b))) (q (q (w 0x101c12284cb0266 0x154c0ee4133843a 0xfc01c815702ba 0x14f42b784df0262) (w 0x1064131824501c6 0xe64848133043a 0x183439c82e90989 0x2cfc02281710686)) (q (w 0xb1426f8b8f02ca 0x2012098c639004e 0x202c40387ed11e6 0x12dc0a5813082af) (w 0x87420382630072 0x14ea01cc9090266 0x87420880e3120e 0xb240058a008263)))) (q (q (q (w 0x24c406881d502c6 0x8e431c87610cee 0x98c0718131115a 0x4cc01c84db07be) (w 0x3944758027058a 0xe426d876f043a 0xe426d84070ec6 0x91407289fd043a)) (q (w 0x143c0cf80ce8017 0x2e131800b163e 0x1c0a01cc0270099 0x7c40fd86ff004e) (w 0x4ce0dd81b88263 0x52e3f485851031 0xd8427c8959031d 0x5960048ba882bb))) (q (q (w 0x1b4a0cfc0770ea1 0x111453441318262 0xd8432986cd14fa 0x21141ce869106b2) (w 0x1adc35984cd0d7e 0xfc4174809105a6 0x6e601c86b904a2 0x7562c083f10961)) (q (w 0x92423141b98372 0x6e61f881b90d6e 0x87617f8305094d 0x42e089810b08e1) (w 0x1c3211cc41b18c1 0x2dd413a42458162 0x98e574854311ea 0x9d63d184470f41))))) (q (q (q (q (w 0x110a164c68d0f11 0x183c19342d38d36 0xbfe022843c85f3 0x27c2182c373159d) (w 0x22446c44718782 0x25402285f88963 0x131604887a10ed6 0x1552265c3e510cd)) (q (w 0x1a9a287c341017a 0x1cc45a0453b83f6 0x244c3f8453d902a 0x117c22c8801104a) (w 0x46608c84808adf 0x18e636481d70d95 0x1c9a329c0091791 0x17c1bd468d82e2))) (q (q (w 0x95235fc19714d2 0x1b4e1a7848309ce 0x50a105c4c70415 0x3cc21c473987e6) (w 0x1bf23f8c4c3060e 0x138c2b24801807e 0x2c6c07948258512 0x50c39c8c350c66)) (q (w 0x1a4432f81e7067e 0x10a434085490922 0xe7c270857e81e7 0x1c022bfc4290c62) (w 0x1c0c2ce8a9d048e 0x13842b28a5f0356 0x78437c870f191a 0x6ac18447398226)))) (q (q (q (w 0x11220d5c56509de 0x12e42618633034a 0x30d41fb87390356 0x16b42a481130922) (w 0x145c38286f90e1e 0x1a44340865f07e6 0x161c23d86710852 0x6941ea8718834b)) (q (w 0x9ca0d2c70d0e32 0x1c340d284290afe 0x69638c85170b0e 0x1aac38a84d70df9) (w 0x1aba0d5c7190a2e 0x1c4462f84431156 0x10a432f83df0ac2 0xfa431942738b0e))) (q (q (w 0x152445b81f50e16 0x1c5454083b307aa 0x1c4413980c90aca 0x1a0427987050df2) (w 0x6ac2c384290d22 0x9ce38c8517034a 0x1c541f488b70e15 0x1c1437c84b90c66)) (q (w 0x13bc11d88e68613 0x7840f383090aca 0xecc19a83d50a92 0x13cc38884431502) (w 0x1a44340865f07be 0x1bfc28b85870852 0x6941398703004e 0x1bf20d2c7190356))))))) (q (q (q (q (q (q (w 0x4c45cd871309b6 0x161c2148681034a 0x1eea098c7190a2e 0x2caa0d2c6cb02e2) (w 0xdc4a341ab86ee 0xa3434586c2806f 0xc264818ad684e7 0x1dbc18480ff0b79)) (q (w 0x85610a84db15ae 0x1dbc0cb86990d7d 0xe743b6430995ae 0x1d643b0836109a6) (w 0x1bf41f8856712de 0x8562ac821509b6 0x136c10a861115ad 0xe760458ad6842b))) (q (q (w 0x237210ac21509b6 0x22c0448091008a 0x77c07d8bb087e7 0x19d4263831e8893) (w 0x18340eb836105d2 0x6542fc88b90bf6 0x240c26b844902fe 0x133410a87591762)) (q (w 0xc9a18fc04507e2 0xed4261c6271192 0x1c5c38a836105d2 0x116c07d890309ae) (w 0xc7c38987090582 0xfcc10a8759099a 0x118c4bd431f809a 0xf2c65580910eb2)))) (q (q (q (w 0x159c2ac83f30e82 0x25ca18fc091063e 0x19244e243f39742 0x1a6416a80eb0ec2) (w 0xc244378903088a 0x1d642bc83cb0ede 0x25bc37e82150ed6 0x6842ac8ad70ace)) (q (w 0xb0442742d5863e 0x51c3b043098eb2 0x1bf41f882d50612 0xc7c10a876b0342) (w 0x2e7a10ac31f073a 0xc2610a82d5804e 0x118c3ac431f89ae 0x8ec655831f0f46))) (q (q (w 0x2d4418a81730536 0xc2401382190426 0x86604883cb042a 0x156407181c311c1) (w 0x70e10c82150612 0x94e013825316a1 0x6e40b3823b1779 0x1d6427f829d0532)) (q (w 0x311c380831f0f46 0xc2410c81c304a6 0x311c6558091042a 0x2441e581c304a6) (w 0x6e610c8309042a 0x1ada0e1c29d0429 0x70c0b381770b3e 0xc7c3d18309042a))))) (q (q (q (q (w 0xbdc11a41778122 0x58c1c786dd00ee 0x1e9c0bb81e1003e 0x9c04887750372) (w 0x1340bbc309042a 0x1fea0dcc215004e 0x19f429341c38b06 0x158c57e84f7042b)) (q (w 0x195c25c822b0952 0x32421f85a30c7a 0x85210cc0910486 0x13b210ac09115fa) (w 0x158c10c84f7118a 0x195c4c1822b0952 0xe1c21f85a30c7a 0xc0c04882430192))) (q (q (w 0x141210cc4b904aa 0x7a4181821905ae 0x260c31f81c709da 0xe1c21f85f30c7a) (w 0x95404882430192 0x273410a42198972 0x20a43ea874f0432 0x90c2c0843f0b46)) (q (w 0x1e9c41d84b90122 0x8ac0c085e68457 0x8ae3d382430b02 0x1ff41ca80331715) (w 0x106422184950712 0x8d62488b488067 0x216a129c02710f1 0x11243c5425580ba)))) (q (q (q (w 0x1e943de827b0ede 0x94e12982550122 0x1f9a12ac4db0edd 0x135c41c42d789ba) (w 0xc2614d82c48607 0x94c304817104b1 0x155212cc58f0ede 0xc7e2c6803104a6)) (q (w 0x297c06481ad0ab9 0x16342aa439595fa 0x1dbc19f82d6873b 0x263465342d7863e) (w 0x23ac34d8862863f 0xf2e16b8817104e 0x18240f583c30de5 0xa0409382c5107e))) (q (q (w 0xb5c40b803104a6 0x2104134839689ef 0x5d40b985cd038e 0x59c31784f70f7a) (w 0xcd441c876f04a6 0xdf4353883e872f 0x20cc12989230b9a 0xa740f08a1304aa)) (q (w 0x67c3f345058ede 0x72437987f9033f 0x110441f8aef0762 0x9544198253104e) (w 0xb5c40b829d03c2 0xe5e1cb8505119a 0x5c413e83530d99 0x94c41381c70466)))))) (q (q (q (q (q (w 0xcd412a82d7102e 0x9f403c872286a7 0x94c1dd83bd107e 0xb1412a82d7102e) (w 0x1b340b884f684fb 0x205c413827d0712 0xe5c3de81c105ae 0x40c26e8a4484fb)) (q (w 0x211411d87bd184a 0x10a432f8691178a 0x1a6c42088cd0e2e 0x94c41383df11d6) (w 0x20e416b88170ede 0x9f416b88170886 0xe5e20c898c84fb 0x27f43fc84dd033d))) (q (q (w 0x954419876f04a6 0x205c1558a810de6 0x67e13e882705ae 0x209c2fb8587107d) (w 0xb6c16b8817119a 0x67e42c827d033e 0x2a0441f853b0de5 0x205c129882713fe)) (q (w 0x1ef412a883305ae 0x9f60cf878b004e 0x9c3de803104b1 0x1bca018c19f0f16) (w 0x121c0fd88fd00b2 0x20cc16b8817104e 0x1e2c01387bd04aa 0x96610387e7033e)))) (q (q (q (w 0xc8440482e105cd 0xec43fc82c10d0e 0x20cc10387e7104e 0x1dbc26b883904aa) (w 0x96441f82d7102e 0x183c214865f0062 0x1e2c01382c50a06 0x2172018c253033e)) (q (w 0x291413e82b1082a 0x81c16b8817104e 0x110c40b40318062 0x2f14181420785ae) (w 0x10a415586910796 0x94c10383df04fa 0x9c3de82c50ede 0xc4420819f0f16))) (q (q (w 0x197c1a98302840f 0xb143b782530852 0x67c3c580270f7a 0xc610380311082) (w 0x1b620cfc6150dc5 0x136c36c420789ae 0x95612485d484a7 0x29b212cc5170191)) (q (w 0x14543568acb006a 0x27f42bb85ad0686 0x67c378831d0dda 0x1bd42438207046e) (w 0x9f612986ef0762 0x142428582e30355 0x16b20d5c0270ae2 0xec437a81ab0a2a))))) (q (q (q (q (w 0x81c12982370dde 0x1bdc1d786ed11d6 0x125433f41ab84fa 0x30fc5448ae90d5a) (w 0x16b432f80790a2a 0x6ac36f84290e46 0xebc13e86f711d6 0x8dc0cf86ed13fa)) (q (w 0x1bd42438587040e 0x6ae12986ef0762 0x1b7413d80390dbd 0x133436d427d8122) (w 0x1b7416bc4df04fa 0x67c18e81ab0122 0xb5a0d5c253040e 0x94c103819f063a))) (q (q (w 0x23ac13f844285af 0xb5c2d685170dee 0xec437a86ed075e 0x94c37781ab0062) (w 0x12f409484a885af 0x2a4415e86010b3a 0x6b408585190cae 0x1c8c2d6851d13de)) (q (w 0xb5c36e809108f6 0x121c0d58031088e 0x1bac37086d50b0e 0x1bc437689fd05fa) (w 0x94c377819f040e 0x2e92085c3b10dea 0xfc36c419f8dca 0x6b622385a48357)))) (q (q (q (w 0xd32103c0890dad 0xc2129c6d9007e 0x25c36b42d7939e 0x1ba40468c11007a) (w 0x134415583c685c7 0xa5c01388a285cf 0x9c2c3878c8607 0x17424f4353858a)) (q (w 0xf0c01643bd804e 0x1054014402d8712 0xf2e16283890886 0xef227bc581106d) (w 0xdf414e87f504b6 0x96e12b81b5058a 0xc2282c5130061 0x160441e45198ebe))) (q (q (w 0x14ee2c68c0c8a4f 0xb141be829b04da 0xdc41b74555811e 0xc44a1894d0a5a) (w 0xdc629a8c4086df 0xb1413682690bc9 0x15862c0880c8a6b 0x4922b1c5870de9)) (q (w 0xd4c162829d03c2 0x15fe4598030824b 0x179426b81e508a5 0x10f4184817302ea) (w 0x14ea0f2c2c50af2 0x5fc4b844538b72 0x15e4491843c8b03 0x29dc2298583858a)))))))) (q (q (q (q (q (q (q (w 0xb140f28579087a 0x316c1ef815c88a7 0xe3c531857100ee 0x2fc44aa83b10aa6) (w 0xa643af82130062 0x114c5d685830612 0x15e421e8a77004e 0x10f426b82c503ca)) (q (w 0xb341c741e58af2 0x145446883b118b6 0xb6c31788eb0ada 0x25fc2d585f70062) (w 0xa4c29a853b09b6 0x15e421e802702ea 0x794134826d0476 0x27fa109c685058a))) (q (q (w 0x24342218553122e 0x31542c080308527 0x2adc31585a3139a 0xf7c2b5840718b6) (w 0x2fe43428bf30476 0x9a42bc843d09ba 0xb3616281e504da 0x84c16682930539)) (q (w 0x84c1be4293858a 0xa72149c2c50526 0x792166c2c50426 0x273c04e42db8a6a) (w 0x25c430e898d194e 0x8dc12f8027093e 0x10f426e868509b6 0xb140f2826f0af2)))) (q (q (q (w 0xb3429983cb00be 0x1a140f2826f04da 0xa4c16d8ac901c2 0xc7a166c2c50426) (w 0x2d0c1e5861d02ca 0x9c29984dd0a12 0x79412f826f04da 0x10f426d823701c2)) (q (w 0xb3434282c50af2 0x84c14982db1592 0x2d7c1c742cd858a 0x136c26e812500ee) (w 0x79411d80270ac6 0x10f414982db1592 0xc410982c50af2 0x111c2ef4125859a))) (q (q (w 0x198426d866b139a 0x79411d8579087a 0xc40c382930d0a 0x4960928359059a) (w 0x9a4092855512c2 0x49610982c503ca 0x25540ba837d06a5 0x15e421e8027024a)) (q (w 0xb140f2826904da 0x9b429b8b8c824b 0x4942bc843d04d2 0x81416281e504be) (w 0xb140f2825f024a 0x10f20f2c257024b 0xc2102c57902be 0x144c27b85271676))))) (q (q (q (q (w 0xe3c26d84d708aa 0x25c02f85610762 0x220c2c5804501b2 0xc2412d84dd053a) (w 0x15e421e8027011e 0x8140f28125058a 0x10b42ad859a811f 0x6e428e8657094e)) (q (w 0xc2092c08f05d2 0xa1c391416582ca 0x197c248833d09e2 0x151a0f2c08f0852) (w 0xa240fa81f910c2 0x8163008afd011e 0x84e03b82531101 0x1b5a12bc2530dbd))) (q (q (w 0x5dc3d4425b817a 0xa260488b8102ef 0x140a149c0d70f21 0x21d427842c5811e) (w 0x5344a742cd811e 0x311c08f42db829e 0xc261b98030823f 0xc218fc50b0061)) (q (w 0x1434018433d8a12 0xdce288803086a7 0xc21e5c44f0061 0x141c018444f913e) (w 0xa3e047828e88a7 0x2a21bfc4f306fd 0x14b401840a9811e 0x13de047854c893f)))) (q (q (q (w 0x1522281c08f0a9d 0x23c2a54507811e 0xde61bc80308a13 0x13ba1bbc3770061) (w 0x23c27544ef811e 0x142e047856889d7 0x1592276c08f09d9 0x23c1cf450d811e)) (q (w 0x65e0cb8030873f 0xa2a0cdc19b0061 0x23c278428b811e 0x144604786a489e3) (w 0xc2209c08f0825 0x240c018451395aa 0x14b627989ca8a4f 0xc229ac08f114d))) (q (q (w 0x14cc018453b942e 0x1526279863a8a67 0x10e2214c08f0851 0x23c21f4439811e) (w 0x11ee047847a887f 0x1472240c08f0901 0x23c216451d811e 0x152e56c8030885b)) (q (w 0x14c2138c08f04e1 0x23c5924531811e 0x153e27986248a9b 0x19422aac4f3151d) (w 0x1bec018456189e6 0xd76047835c8ac7 0x22822b2c4f310e5 0x23c236456989e6)))))) (q (q (q (q (q (w 0x15ae5a3803088db 0xc22bcc4f314cd 0x13cc3324581950e 0x15f6047857c8b07) (w 0xcda2c3c08f0b35 0x25340184337811e 0x16364b880308b17 0xc2215c08f0855)) (q (w 0x23c241458f9596 0x166e279899a8907 0xc22cfc4f313b5 0x2c7c01845ab9512) (w 0x15462a880308b7b 0x2ffa2e6cb430061 0x23c2f345df89e6 0x179e2798c4c8bcb))) (q (q (w 0x196a252c08f0949 0xdec01845fb811e 0x1846047866886f7 0x1cca30acadf0061) (w 0x23c6184625811e 0x11ce04784728c57 0x1a52317c08f0d1d 0x13cc220463b811e)) (q (w 0x9e604782788883 0x1c7a31ecaf70061 0x23c3914651811e 0x17fe04785fe8cb7) (w 0xc2311c4f30c45 0x181c01841998332 0xc3e279830e8c0f 0x18b2330c4f30cf5)))) (q (q (q (w 0x13cc13f462d89e6 0xf8e27983e284ff 0xc2326c64d0061 0x9940184035806a) (w 0x43e047810e84cb 0xbee018808f05f5 0xc202ac4f300a9 0x13cc349436786ce)) (q (w 0x19a604786768ccb 0x279a180c08f0601 0x13cc58e466b89e6 0x182604786088ceb) (w 0xc22d0c5a10061 0x23c2c4467796c6 0x41627981048b13 0x24aa33dc08f0ea1))) (q (q (w 0x23c449467d89e6 0x6be04781ae8cff 0x1eba074c0e90061 0x13cc461468589e6) (w 0x1a2e27988708d0f 0x1d32347c4f311a1 0x23c443469389e6 0x18e04780628d2b)) (q (w 0x174234cc9430061 0x64401845d1811e 0x150e2a180308323 0xc2192c3250061) (w 0x23c34b42cf859e 0x1576047855c8d2f 0x7fa352c08f10f9 0x82401841ff811e))))) (q (q (q (q (w 0x4d627981348413 0xc2366c08f11c9 0x23c1a842398472 0x1b4e04786d286a3) (w 0x46210cc08f0431 0x15ba08cc4f3011e 0x13cc329456f89e6 0x194e047882489e7)) (q (w 0x3ca36bc08f0fe1 0x98c01840f3811e 0x143e047850e84c7 0xc210ac08f0429) (w 0xc1401846bf8d7e 0xe560478394860b 0x151a0cfc08f033d 0xdc4018408f811e))) (q (q (w 0xdc62388c5e8063 0x30fa238c0bf08fd 0x244ea447f90a6 0x1b960b886088a8f) (w 0x2440f086c30f66 0x2b94107834d0a8e 0x151e01387b3007e 0x14f213dc27b0acd)) (q (w 0x10a4348453d9802 0x69e0d382c48dd7 0x19d20eac1b903a9 0x36c12f8027019e) (w 0x252422d81d51182 0x13741cc84d70c1a 0x10ca33ac095008a 0xc7c460851507e2)))) (q (q (q (w 0x19d406780d11806 0x34c30684dd0732 0x135c04a845b1292 0x255c2404433808a) (w 0x14141188359076a 0xe64174843312ea 0x137426b860d1292 0x289c06d80d101a6)) (q (w 0x10ce04a804501b2 0x10cc04c84dd0c59 0x10ce26d8045012a 0x319a282c1eb0ab9) (w 0x12961f88249094a 0x19d628e8447186d 0x1dcc21e81b90ec5 0x2440bb87988de7))) (q (q (w 0x1e8c2be87a082ef 0x1be62438bd48deb 0x127237dcafd18e1 0xd1c5c4449d81be) (w 0x94e05f82528e0b 0x1a2e3bb81870d15 0x1442387c03d11b5 0x16143ca4717867e)) (q (w 0x16143bd471f8f36 0x1cce01e84788e47 0x1ce61a985150871 0x8864aa89230441) (w 0x1d3623c803d0d69 0x1e0444285ed0a1e 0x17b605982908a1f 0x1b6c287808d0dfe))))))) (q (q (q (q (q (w 0x22141d783b70f02 0x50c3c0450f87be 0x1d461ef877b0e9f 0x17540f08a5b00f1) (w 0xecc3c6878f07aa 0xf7c44283b1082a 0x1e1444282b70ea2 0x143e3bd850f0722)) (q (w 0xf841ef88850e9d 0x1bfc3ba82550f1e 0x19a43bf808d0132 0x1dec442850f071e) (w 0x1e343c2884d07be 0x2a4427a85ac8a1f 0xb64494877f021e 0x1e341ef87850572))) (q (q (w 0x13d63c3847b13de 0x1dfc33483a7002d 0x221402388bf012e 0x2ca22c1c58307be) (w 0x13d415b88eb0596 0x1e14287858305b2 0x1dd412a878f0722 0x22141ef878d0dfe)) (q (w 0x1b6c2f687808597 0xf7c16583b90762 0x1caa165c6ff110a 0x10cc3ab42d98166) (w 0x12141d9878089eb 0x221437f83d50e56 0x13643bd45838f1a 0x29b435a45d58b0a)))) (q (q (q (w 0xfd438245ed815e 0x1a24148839d03ea 0x1c843c1878d0aba 0x1dd412088850ef2) (w 0x1c12395c6ff0172 0x1574344839d03e6 0x9043bc87210f06 0x1dd444283f50172)) (q (w 0x1cac1dc86db0dfe 0x221405c829109ea 0x17b42ae41f38dfe 0x10541d9810b00f2) (w 0x22140f987810762 0x1dd437f82410502 0x1572344c78f09ea 0x217c3c080790172))) (q (q (w 0x22143c289fd15c6 0x1dd437f82410502 0x2c42c1428189ea 0x1e041d883b30216) (w 0x1bfc140868903e6 0xa0627a82ca83e7 0x141c1fe81f70c65 0x25f412a83d50a1a)) (q (w 0x1bfc3bc87210492 0x1a44340878d110a 0x1e3a0fbc77508da 0x42c22181f704fe) (w 0xa0427a83b10766 0x13743ab41f78f0a 0xf2615583c88597 0x146c178848d1891))))) (q (q (w 0xcec253812b0252 0x1c843c382c90cea 0x195c23d867113de 0x180c15486130a3a) (w 0x12843bc87831276 0xe741cd85d505e3 0x1354391433b85a2 0x1c8a19dc33b0f12)) (q (w 0xadc1c98a210ba6 0x15a425b83c90676 0xf9c1fc83f50efe 0xb64148878f07be) (w 0x1dd444287850f1a 0x1e04059807d09ea 0x19dc6ff03ee 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,14499438098204019736582),(5,1139534413333717165),(6,1026919682631073939),(7,80274013601808),(9,1324114368224616471),(11,14362820694),(13,14362001441),(14,126456052433063),(15,14429921343),(16,8486470663288825249975),(17,381132867843024945416319464148066944294922),(18,76472675202989020703817760),(19,1581239),(20,524949448326762068645235622033),(21,109963042422921),(22,616563056637827103821321609356),(24,1139539361538678898),(25,76473192193796214086672529),(26,995415378846400626),(27,8117490736470296862868),(28,12953542719),(29,7600923335263932358715),(38,12550848575),(39,13355924648406880313355),(42,9298276019114752237646),(44,1139536065151049873),(49,463918595677077521),(51,702645114417717281),(52,6862891440529069260833),(55,2535600812172505880590685340917794),(60,1116998272919207993),(61,37783396492986988307603485),(63,104581381609640746623664220),(64,188022327492678),(71,940945655644524568167362011184),(72,516155),(77,4237577169922119051442187765099595662447050786),(80,1892414),(82,14832533653),(84,193520556703776),(100,563013732276879420),(102,100953940049995807582715983),(103,11476811910),(104,12013682822),(105,15234908294),(106,14905419600110310195234),(107,623992510003987377580067520571),(108,11611029638),(109,12147900550),(116,102816619053134),(120,1324087979945549830),(121,170161290386912609935081827520599508312098),(122,1035928528602734689),(123,136901479964807),(128,828759649557880980),(129,114861530536291476567720016),(130,76473708517960702596849779),(133,123709487775768),(135,50583642456126),(138,846820508149536170097108508694),(140,579425459663488706752232800306),(141,100953792421997818657062991),(143,616556406365087977856096124961),(146,37783175096033157212422223),(147,544971292731113504),(150,30225285546889652440727562),(151,1026944424930943129),(152,9150287690829002162204),(153,139102986379445),(154,76473229046740969609085043),(155,8265006138415116664865),(157,1139544861982884049),(158,30225396254380090508771338),(159,289710916110973534532136140810),(161,53332488609854),(163,14429904959),(164,8634085111984552419361),(165,9150593980134219825184),(171,7261716727097430492021553269260367),(172,11806479192865622130720),(173,34760196392146287500460061),(174,517964540790104086),(176,436899195996561437),(177,12416393279),(178,1035946125620830322),(182,96718529974004235079254033),(187,138553096355903),(189,1032518465439183130984138104887),(190,8744625989032181301392),(196,11289668611578937106450),(197,15436898479),(198,8412557571359201657000),(199,190221686366290),(200,136901480063090),(201,1925182),(203,102816619585650),(204,1017931725567844466),(205,102816350888050),(206,837769598330101906),(207,3948013103325702045758),(208,12886393006),(210,1053947875585507377),(211,481935743771074622),(213,10201735192),(214,109412398879115155631464527),(215,193520556802080),(216,126034796609696959604080660),(219,139102986346675),(220,8389353535),(225,4612122917624391122976),(227,563008782662615088),(228,1121521666642026703),(229,15101239504),(233,1135026963334570077),(234,563008783400951837),(235,111829881547431942942285874),(236,9150422813657874776121),(242,4464467890344810758177),(249,7932919692596913643574),(251,8302003207155210936374),(254,101167352111250),(255,544999330747441177),(256,12282380423),(258,2329668621640077112015172918362076787495932921320432893986),(259,86321864425496),(260,1017931725836279922),(261,235851418918986),(265,554655172754491303161277718551),(266,20771621605574722358410737808524582946),(268,170161124050871441018041038352705722384418),(270,1630361895557537869),(271,1121522214183026840),(272,626472620105333587480296095798),(274,136349979033720),(276,12323433960813873455178),(277,74962034730071763123183671),(278,4612167954171158978619),(279,1523886),(280,7084369478404239851583),(281,1657393389530579024),(282,164714113735627850600897935855355498348561),(283,15705358563),(284,1139527816330846322),(290,8264843959344669401113),(295,1657393389329195085),(297,1008889885924794401),(298,37783396492987538264776733),(299,1008911879848075288),(300,4612231017211399487548),(301,5608467797627088674833),(304,1139535512979595432),(305,626472923849592648565219623026),(306,9335110950026084720754),(312,940939013525403965817992208413),(313,4543769826040101425720461453910048),(314,8634112156672665083962),(316,2329664114094884505091516547099688827202001722914122252317),(317,12885418039),(318,83567112019992),(319,9335079445721561833587),(320,8154429254565534523446),(324,1135026965348532287),(325,11806208975238779568160),(326,123159127916625),(327,11806208975238511067168),(328,53332488470560),(329,623992510003987377582081540160),(331,139101174456495),(335,12953518129),(340,14794739153262386675778),(351,111229809129349007580717121),(353,53331616120864),(354,3506238),(356,8634112154473641828406),(357,13893025846),(358,57179973861424),(359,626472923923406661850783613042),(361,1026944424058880157),(362,12953436223),(363,1017933926738837618),(364,563003283896246297),(365,66498742309037108775592088),(369,1008926723255050264),(370,12952510521),(371,74962145626757921936605336),(376,1410032097219079364730840746810596006079980380563840655414),(378,103371643899063401735405647),(379,4464575984432314777622),(380,235850546364486),(381,563012631691485213),(383,1105982),(384,61146921947822517541241761887934545954),(385,16980123835),(386,120410952753266),(387,309521584144417456451582492706),(388,120410953375858),(390,62266321312731439733334087),(391,1067473522573025395),(394,106114617548957),(395,1035930730914758803),(399,134155586650226),(400,1504246261309063238),(401,183623811194954),(402,1139531664957284466),(403,183623744045126),(404,1135030266232520905),(405,1135030266030686301),(407,12953551023),(411,1657381842778980369),(412,15052993570294656000066),(413,74961333735799605745336345),(414,134155586912370),(418,104580717454789901032243264),(422,1008889889078911009),(423,562985691509030944),(424,70730425516595134570651710),(425,134154512908402),(430,4243215057748434214974),(431,12215001142),(435,9335174024059965218930),(436,13577366647034503503951),(437,102816686727343),(438,623996740321928747607938793624),(439,626472924144618949957228265586),(440,1026944424796692625),(441,1099002567986659442),(442,1035948325248549011),(443,118211661160562),(444,120410684416114),(445,8338910223695174844530),(446,136902151110825),(447,981901281160478835),(452,1026944424327389329),(454,14832812243),(455,14362787926),(458,67959316850653674411927853620881801248),(459,139103322054813),(460,113259496652878),(462,53331683164192),(463,193520556802128),(464,188022327492630),(465,1540278906014588953),(466,103367400792108542871592982),(468,12885770304),(474,190221619183690),(478,106115355844787),(485,129208120270962),(486,1139544861848600785),(487,15200662105623265550368),(488,13577348630435292782609),(489,193520556310545),(490,563016481592819768),(491,12282208401),(496,139103322202320),(497,76473708689101886349090931),(505,101167352103058),(507,122408351372412926619615298),(512,1040432131183329426),(518,1008911880117420065),(521,279253966913945622),(523,109417084888092659004588074),(527,1135035763991093344),(529,1135030266232520860),(530,4243165518152533098566),(532,3383358),(533,292766414593589277),(534,3948017612972844769342),(535,9334921798841533825192),(536,1925306),(537,14429937839),(540,66528238616632),(541,37783396497499936803790910),(542,1425470),(543,3539006),(544,9298194907592080736312),(548,102816619577519),(549,108211921663782136115421222),(550,136901480038553),(551,102816350781554),(552,1139539363686260893),(553,124808731189362),(554,1859759),(557,12550455324),(561,4612167954171158978620),(566,3383355),(568,864770299802165273),(569,4464580496828504932390),(572,100066095317046),(573,3440702),(575,911198830801367122339372212241),(576,3407934),(577,436899746759032864),(578,1116992773347090489),(581,864787345521254433),(583,13208413748962376736809),(586,123708816728209),(587,1117021365884239977),(588,9150449853955188408377),(589,8265006121920630620221),(590,1139547610358931637),(591,139104933027954),(594,940939013525403961419945697309),(599,15906685155),(600,105563653455936),(601,1008911879848984609),(608,138555110105268),(609,190770569625670),(610,15435874367),(611,3514715),(613,4612231007314721243198),(614,968376736504209471),(616,130307833036972),(626,127006478778432),(628,4464548950739855540256),(629,202317388120144),(630,202317388120112),(631,202317387923504),(632,202317119488048),(633,837770147750010995),(634,118210050834486),(635,206716307144760),(636,1540294300586926102),(639,106115221545105),(641,206716307046456),(642,2398355985748178763801),(643,206716307144808),(644,1693419988130267192),(645,1711436585126035516),(646,1711436585663037500),(647,9150580469339498897462),(648,3579028681705518579744),(649,1139547610761887858),(652,9335174026259726737522),(654,3473470),(659,102816619479154),(660,4243215057748434223183),(661,921139219441970303187357696050),(662,76473708738660726388457587),(663,14698340486),(664,4612172457219889520669),(665,1139539363686424690),(666,3984965150913935835206),(667,136902151102633),(668,1139547610627449013),(669,1139540463198052466),(670,60152678555913023355153157013407359072),(671,76170370100764090078830625),(672,1135043461982617785),(673,1139547609687761010),(675,9187487455640946892896),(676,9335169523761758765171),(677,101167351881842),(678,15101239470),(679,579422437386274564424498511987),(680,1139547610761625714),(682,1040433780785995891),(683,193520556695584),(686,292768064666533920),(688,8117553798412569755763),(689,9003029041347177382002),(690,626472621950215185175605215347),(691,12885426239),(692,1139547061006073971),(693,68312389450507019835555954),(695,1666451723256750181),(699,563008784273375294),(700,837770147146121331),(701,981897974974726225),(702,4243233078742872473638),(703,1139547609016713330),(704,1121520566123569266),(706,53331616055328),(707,522480785270915134),(708,11806208973589243494429),(709,1139547610090455154),(710,134152365400178),(711,1099002568590942322),(712,100062403739702),(713,14351864145614343323654),(714,106114617516185),(715,14315123789751604543522),(716,14942159955973048975366),(717,1135043460908097651),(718,15089887040847405711394),(719,76171477031524700146016371),(720,76473745587107379573063794),(721,3547451),(722,13356005718149586182223),(723,1657391190574424112),(724,3210102807980673679430),(725,1099002566443196530),(726,66528238952510),(727,3547417),(728,35063091988392191936053318),(729,3318049),(730,14499591230488700059682),(731,14794739135668052885538),(732,1139547610627408053),(733,14499591248083033849922),(734,846779546565165170),(735,15369650290),(737,3285287),(738,1139547610225057999),(739,1504261105521385542),(740,869296444452053046),(741,100953939941889617062133814),(742,8338874179505261527154),(744,14020088509751536082989),(746,8523215470516469415968),(747,3449143),(748,3547447),(749,8043645193034236928064),(750,3416379),(751,579425459663930098550257082426),(752,16443342985),(753,1892538),(754,4027015218),(755,76473708702630280034459763),(756,9798991939),(758,557139516162484683351341113369),(759,8043428983966091452445),(760,9150404794861318774800),(761,3547457),(762,14942313105852063088706),(763,1139547610225058000),(764,126453636186214),(765,292768064666468384),(766,85771705958428),(767,14020088505352482938909),(768,15052993570294320398402),(770,136349240836216),(771,1017933924591100018),(772,292768064398032928),(774,128652659441770),(775,3514703),(776,3579078221850168524829),(778,9298276030114298216562),(780,4612167947022386987025),(782,136355885326525),(784,2028466290842674116885172300431366),(785,70730646814484068185931814),(786,25233924197),(788,6789158507985086054534),(789,113648177664765879021682744),(790,69521278376644494291419251),(791,63225945612343),(793,309521583849251543470790049826),(794,116010826260627),(795,109412029908202684592807978),(796,7505070978808051422927532427984912),(797,2515318406800500533305393874976800),(798,1099007517198532722),(799,11806479192865622130736),(800,96718677800160054364004384),(801,123314123386407213708361757),(803,563008783870550058),(805,8486466157489234174016),(806,15167807602),(808,9150620990738613190712),(809,7708107968795989384971852416778296),(810,3416427),(811,3481963),(813,66527433310264),(814,1585320401323024416),(816,119861196939379),(817,927847082864812096),(818,837770147146031219),(819,7121294494496553648182),(820,517964540790104126),(821,1044962120431878259),(822,1139536065151606999),(823,828759648484098193),(824,3449203),(826,4243237584543737692202),(827,1139547610090717298),(829,463918595677077526),(830,8117553798412234236019),(831,32342566113845914806902846),(833,1558308699096408138),(834,7505070978810781986962331767668786),(835,7505070978810781986970028349177906),(837,579425458704555253046377447483),(838,35738087563281),(839,76473598022165837844799603),(841,9335110972568891498611),(842,522480784197009458),(843,292768064666337297),(844,15369388146),(845,1026944424931295389),(846,9334921798840996798588),(847,15369461850),(848,869296994879168658),(849,15101296721),(850,1657384041802375185),(851,66527366201400),(852,145657470238023674397888280710453490106374),(853,563013732277125182),(856,4243215057748434214986),(863,8338910223695779127410),(870,6490985162157264901172992024117280),(873,37782510945674365369802784),(875,556722723924530928732813432725242590330914),(882,292768064397901841),(885,3121214),(889,16913219758),(890,579425458482892557694504747046),(892,13208413755560050876454),(893,503638508511097500995821861312091128209442),(898,2028481146123219287888522199310370),(903,123155101392992),(907,436892599530864672),(911,8265069188803860054048),(915,292766414593564689),(918,9298140911124588765262),(920,8634112177563386011744),(921,100066095407158),(922,963869287847886934),(924,7748434218219788025912),(926,8265010638717283434592),(928,1135009371148263485),(930,12322906983029065572431),(932,127008023134343),(933,1695806),(934,100066094661648),(938,1135006073687965820),(940,639039),(958,8486340029207381065789),(971,20771215915288153484462613428554760226),(1001,1558308699163549783),(1017,810742502202146832),(1022,9335156008565165621405),(1024,10470170652),(1046,1876175),(1058,14020088504802727174173),(1059,1504255607157899334),(1060,196819561537603),(1061,196819561537571),(1062,15302631633),(1063,517964540790104134),(1064,3383655),(1066,1187902),(1067,3449209),(1070,1026944424864284817),(1071,125358755643545),(1074,37783396502000237560561704),(1075,544988887400448062),(1076,6490925728341436618938218147414048),(1077,856725237389638863760793460790),(1078,134705476894920),(1083,4464575975086600011801),(1085,5387097861541171830809),(1087,3481959),(1090,12214329398),(1092,921139219441970303187357958226),(1093,12281389107),(1094,125358554357963),(1095,108207347222540873015803968),(1096,13873068562593222164534),(1098,9150287688076867641403),(1099,31435023081800216468652064),(1100,562985691508899857),(1101,102266258858047),(1102,1026944424528289937),(1105,1491118),(1106,14020088512500382261301),(1108,199027308986435),(1111,1139534415615303833),(1112,8154325639884241059904),(1114,4612167956919132602416),(1116,117657543163990),(1117,1425486),(1118,12214452278),(1119,100065357119542),(1120,138548264091772),(1123,3514721),(1124,3481935),(1125,76473745623141674552754376),(1127,3383643),(1129,9335043399328464011404),(1130,128657558478954),(1131,139103322112157),(1132,105562915258432),(1133,123155101302880),(1134,102264380375098),(1135,102265118572602),(1136,9298028310144627409052),(1137,13873068562593961418806),(1140,1139536065151492249),(1141,1139536065151606984),(1142,139102986444973),(1143,1504261105521393743),(1144,1121521666642018461),(1145,108203325485547936780312655),(1147,1139534415615557660),(1148,9335169500119573962904),(1149,8043645190834743615543),(1151,579421831926763132888407343166),(1152,954875284611547270),(1154,1445718706331541559),(1156,207),(1158,16980418780),(1159,1139534415481438418),(1160,3449175),(1162,11806479223652350386217),(1164,98967724851368),(1165,98967590600839),(1169,139101174358189),(1171,127005875388591),(1174,3416445),(1175,9150593972441799458873),(1176,127005942538386),(1177,1855589157469749328),(1183,16980418748),(1188,12550455386),(1194,819754099772031030),(1195,3416411),(1203,8486484121853924925523),(1206,8486340029205837258813),(1209,11678138502),(1210,12282118278),(1212,1026944424931418269),(1215,16711983288),(1217,3481969),(1218,101167351873670),(1219,1116994424628682904),(1222,15101296841),(1232,3416435),(1233,864790096045736000),(1234,9150639008432972570679),(1236,13651153631026661179442),(1237,123160000249952),(1239,12349530259),(1245,139104060407925),(1250,13208332681419566997542),(1251,1053955570891857998),(1252,139104060407989),(1254,1414193508939948087),(1256,74960116241692341310070841),(1260,9298086821201158496334),(1266,810742502202245148),(1268,1035946125889749126),(1270,1657393389530382384),(1271,3449191),(1272,1026944424931451080),(1274,7084252354570109820987),(1275,1026942225505468620),(1276,120409409241152),(1278,125359426822348),(1279,136904500322508),(1283,8634112159971199967296),(1289,12953493680),(1293,1657384043480358991),(1294,119861130453138),(1296,1139544861848600780),(1298,117112015798416),(1299,11342594182),(1301,9150454358654328406168),(1304,139103322112205),(1305,136353804820632),(1306,16617195862012337906097615151594356742),(1318,14362493014),(1320,120960977641674),(1324,12618090917005437362255),(1330,14430126281),(1333,8412544060559849750675),(1334,123709823754385),(1342,1630371791766306890),(1344,125359426732185),(1349,1657384043413250121),(1352,1612355193965133894),(1353,111829881506892948957519927),(1354,139101174431901),(1364,3514711),(1371,1558304301117038671),(1372,123709823770769),(1379,15705333935),(1380,106114684625049),(1383,14430126215),(1384,139101174407321),(1392,106115020071065),(1393,136904500240588),(1398,1139536064882999453),(1399,136902151110809),(1406,15089887047994768236578),(1407,130306826453197),(1410,1053937976423866443),(1411,139101174366365),(1412,1540294300586926150),(1414,1504250109599760391),(1416,9298212975316300472413),(1419,11806479192865622065184),(1420,869294795520090166),(1427,106115221594269),(1430,7121294492848293650486),(1435,100065289551926),(1436,100062068351030),(1438,8265109719003764891705),(1439,11745247248),(1448,6863008549519725232191),(1450,111829918476942290041921591),(1453,11437499272096421175334),(1454,15369625702),(1455,126458267320526),(1456,1878064273109434418),(1465,13651113095330943262770),(1470,1139516820946280621),(1473,986390585190768703),(1475,68915671629080378624761991),(1478,837768498281513018),(1480,995415378779332754),(1482,7084252339176946802713),(1483,1139544861848338604),(1484,950361788171845811),(1487,12215238719),(1491,1013422628717961364),(1493,9187505475537685807239),(1499,7121262966551994310710),(1501,1026944424864309455),(1503,1026944424931451095),(1506,1711436585058926652),(1510,12214648886),(1511,15503638582),(1512,127005807689782),(1513,15772074038),(1515,8523422685585540047020),(1517,9187577554575019221164),(1518,9298194954321929101383),(1519,108203325458526339015991366),(1520,1121530459983372463),(1521,15100256337),(1522,1135043460975263849),(1523,11437499272096421175318),(1524,1121521114201645228),(1525,20771215915288153484462606280588328994),(1526,100065759191064),(1529,1053941280395296874),(1532,927840490828922958),(1536,8265123242997524987979),(1541,8265123215512351850589),(1542,1008905284121591904),(1543,5756041755716806778913),(1544,702645114417979425),(1547,1035926881885814886),(1552,792357796103220073476047437872),(1553,11806208975238779568176),(1554,106115489980561),(1557,15235121323),(1558,106115489964177),(1561,2434178864865468816027776591470626),(1562,123315045737123898500644930),(1565,1026944420635943057),(1566,1139535513248047272),(1567,1657381842779119633),(1571,136902151151773),(1576,10884029392041627942946),(1577,1139531664621772981),(1578,172627352576050),(1579,1121521666641600657),(1581,981883686357368922),(1583,1026944424863801489),(1585,1693419988130259000),(1586,6862873421734660751393),(1593,136901480013993),(1596,54408008319310178454085665),(1597,1139547610225057937),(1598,1121521666642116753),(1599,139101174341777),(1601,9298086840441269624910),(1609,12349530258),(1618,9150598488137800417432),(1619,74961702814823761507975312),(1632,1504258906229694481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2456446 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4d416483591111 0x137433c84d907ba 0xd1c3bd82a905e6 0xf9c1fa877f0b0a) (w 0xe74338878f07be 0x1e0c23d82d90522 0x2cc27a88850ef2 0x151437f81f70f02)) (q (w 0x1e1419d8ae305fa 0x9561fd8254826b 0x13ba154cb39073d 0xbc214fc437053e) (w 0xa7c1ce85d5068e 0x132426787890b92 0xf9c1fa8569096e 0x9543c782810552))) (q (q (w 0x1e3423686310cbe 0x1b6c42f83b905fa 0x1ddc0fb8781026a 0xe6c27a877503e6) (w 0x4d644286ff0f0a 0x2edc09180430039 0x272426c855312aa 0xb742f084d10a92)) (q (w 0x1e145108393056e 0x1ad433e84d518fe 0x22142c283d30ef6 0x1bfc1f3877f07be) (w 0x29442b0401d826a 0x15cc11d85fa8087 0xb8425384b709ce 0xab426c85610592)))) (q (q (q (w 0x1e2433e87851196 0x17ea091c51d0cae 0x7d4382859d049a 0x48c3c684e903f2) (w 0xd1c3bd864309aa 0x2a400e87770aae 0x22143bc87210f06 0x1dfc1fa83df026a)) (q (w 0x18c200ec6ff07ce 0x76442801d0852 0xf4054c097117d 0x74091c0b70d6a) (w 0x7637f83e70efe 0x221437f81230521 0x19a43bf41f3803a 0xe3c442801d03e6))) (q (q (w 0x16435a401d826a 0x1c451a88bc83e7 0x5439087830db6 0x1a4c4354015871e) (w 0xfac341801511d2 0x131c27c8b090cd2 0x1e143bf82c51552 0x4d41c788850dfe)) (q (w 0x10a00ac01d0f02 0x1e0400a840707b6 0x243a0fbc135003a 0x1e0400a81f70776) (w 0xf465341f7803a 0x25c45f898d008e 0x7dc2b4830f1502 0x1e0400a84070f0a))))) (q (q (q (q (w 0x22fa00ac135003a 0x19a200ec09705fe 0x1bfc00e877f07e2 0x4d41c780150f1e) (w 0x5d43ab401d910a 0x13e4488847a826b 0x221417f847883ef 0x2cc3c041f9803a)) (q (w 0x1e1457688eb0dfe 0x9bc6128756849b 0x2cc3bb86b50dfe 0x238a140c0bf017a) (w 0x10a414c84d30d02 0xa44aa82690062 0x31ec63f8389002a 0x2c405787770d6a))) (q (q (w 0xa043c084190dfe 0x1b6c12682ab055a 0x2eda126c8850f0a 0x172414e829904d2) (w 0x248c3ab428198fe 0x1e044578ad112aa 0x93414086b5016e 0x2d40f98780853f)) (q (w 0x1dda0f9c7850172 0xa7e12681f3053e 0x86c10b82210ead 0x3043bb8a9515c2) (w 0x1bfc20c8781049a 0x1a9c3c34221853e 0x1bfc110874c849b 0xa043bb4221853e)))) (q (q (q (w 0x7ce39986ff03e6 0x14d41de844506e5 0x2edc1608487053a 0x12dc31e83250f0e) (w 0x14ec299838f0606 0x544fe83930716 0x21743bd878d066a 0x2ae463d844314da)) (q (w 0x2c405987770f02 0x1b6c11087850dfe 0x314c5db401583e6 0xa061378a950536) (w 0xe2c299863d0499 0x1ff40fc878d00f2 0x1e0424a8c5710ba 0x1e141408777017e))) (q (q (w 0x7cc36d8221110a 0x20c47c4015802a 0x15c45d385530376 0x23b42e4408384de) (w 0x20c3c041f38db6 0x1ad411081f3017a 0x15c2041ca95002a 0x936137898d10da)) (q (w 0x9343c080bd03e5 0x8843c28a950106 0x2f32041c0150d6a 0x1e340b882cd090e) (w 0x1b6c22183c3066a 0x1ddc06080bb0f02 0x1ad411088850106 0x16543ab4083802a)))))) (q (q (q (q (q (w 0x2b44476895503e7 0x2bc05a86db0eee 0x5435a80830dfe 0x121c2c840158442) (w 0x543c788850aee 0x121c3c384d30f12 0xf0c3c684291266 0x17b422186db066a)) (q (w 0xa72041c6ff110a 0x2dc35a85c91632 0x8863c080b30db6 0x2dc126c35f0d69) (w 0x20e37f80830f02 0x1e34333825505f5 0x2214577829d0536 0x2a43bf80150f1e))) (q (q (w 0x1b6c05b86b5007a 0x882054c7810166 0x317c37f80a902f2 0x18cc28540a98f0a) (w 0x10a432d85230d22 0x8ec3bf83f10872 0xdb414d81e10132 0x22143bc8721053a)) (q (w 0x1e341c080150f1e 0x1e043c28c7d10ba 0x1bfc05486db0166 0x2a043c040a99632) (w 0x1ad405780b70db6 0x20c37f87850152 0x1e0409184228107 0x2a637f8083002a)))) (q (q (q (w 0x14a059c7851501 0xc6458c829d010a 0x2a404180b30622 0x2c641be802c810b) (w 0x1040fc80351466 0x1e1415884050632 0xb604280a90106 0xb4054878513fd)) (q (w 0x1244183850a8167 0x10a449984390d22 0x1c8421381cb066a 0x543c788850ef2) (w 0xb4054808307be 0x1e3414d823b03c2 0x284c0598223020e 0xa2091c29d010a))) (q (q (w 0x48c4f8840306aa 0x284c05989870446 0x2a40418785053a 0xa658c802d010a) (w 0x1e2426980630f0d 0x131c45e83df156e 0xecc3bf838f058a 0x22143c28a81080a)) (q (w 0xa435a80af0db6 0xa637f80830152 0x17aa016c4d30f0d 0x932041cc230852) (w 0x1bfc0148777016a 0xa640f98b2c8053 0x53c14d40858052 0x2142e4826b015a))))) (q (q (q (q (w 0x121c01640858052 0x1e340e382cd0f12 0x110c1e1833502e2 0x2143bb80c10f02) (w 0x1ad400a878f110a 0x4bc3c0402d86be 0xa43c287770182 0x216016835f0d6a)) (q (w 0x2a6014804708f1 0x86c28780350789 0x6419480870722 0x22405488bf011a) (w 0x1e140168085025e 0x1d5a00cc029002a 0x6403588bf008a 0x1a9c2c840198052))) (q (q (w 0x1e3400c888500f2 0xb6014878518ae 0xb414e8bcf11c5 0x315c44284290d02) (w 0x110a016c0290f0a 0x1dd2016c02d00a2 0x543c7863f0116 0xa1404d40518052)) (q (w 0x1e0c3bb807900a2 0x1e3c44287790e42 0x1ae3c68019002a 0x2edc02980ab1455) (w 0x10a42f5869100d6 0x213416883bf05be 0x1e1401683df0d36 0xb600c8029110a)))) (q (q (q (w 0x10e418386910a15 0xf7c34d82d10852 0x22143c287790e42 0x41c01480150f1e) (w 0x2f4444840538f1a 0x197c00a878f0206 0x110c19a86910d02 0x27b4452823480d7)) (q (w 0x134c3c484b90466 0x1ac1f683e91122 0x1e0c32f86810d22 0x2ec3bb87790e42) (w 0x1e3c014808d0efe 0xcd43c68107002a 0x10a400c86db0886 0x7841be877500a6))) (q (q (w 0xa7411d8b2d04ba 0x2ec3bb88850536 0xa400c86db0d6a 0x28ac09a8b2c80a7) (w 0x2ec3bb80530052 0x6436d802d0d6a 0xb6c09a895480d7 0x1ac1df83bb0d36)) (q (w 0x1ad405d877700a6 0x1b6c0148785005a 0x2f43a6402d8032 0x6436d802d0f02) (w 0x99c14d402d8052 0xa405f877700a7 0x1ae01680190db6 0x1ddc05e8b190d69))))))) (q (q (q (q (q (q (w 0x1ac00c86db017e 0x7e42c6406b8f02 0xa459381bb0366 0x142042c757005a) (w 0x315c03c84290bd6 0x2143bb80bb0d6a 0xa4442878502ce 0x21603580190db6)) (q (w 0x124410283ed0135 0x1a442908051050a 0x10a421c85eb0cbe 0x315c3c680790cb6) (w 0x1e0c3bb80bb0d6a 0x22143c287790e42 0x68c00c86db0052 0x1e3c3bf806b005a))) (q (q (w 0xa40428053002a 0x66014808d005a 0x2244243893300f1 0x10a4340878d0f0e) (w 0xcd444280a1110a 0xa63c28c571876 0xd8c03a8621064d 0xbd4160867b06b6)) (q (w 0x183c36d87210f06 0x1e1c44282c51552 0xb426a877a805b 0x69a016c38f09a6) (w 0x1dfc0168789110a 0xf7c65282d10812 0x227462b80290886 0xa659b87851876)))) (q (q (q (w 0x172a016c9791775 0x2214162860f0686 0xa435a877f17a6 0xa604682cb0ef6) (w 0xada028c303045d 0x23dc2ba4053882a 0x1c0405c879a80d7 0x90448240758f22)) (q (w 0x1c543dd87a30b12 0x26e2ae8790810b 0x1e82054c92f10d1 0x73a055c0910606) (w 0x10f2009c1d10026 0x19a437340ad984a 0x2ce12b802717da 0x104c0fb81870f31))) (q (q (w 0x3094632879a820f 0x48e0138091173e 0x48c08381e11529 0x9bc181801500ee) (w 0x103c00d80b3004e 0x23ea083c3df0832 0x48e0488be703ee 0x84c09185d9087d)) (q (w 0x48e048801b0382 0x2fc48481430f59 0x155404488da825f 0x1043ee835d1026) (w 0x4bc3ff87b3069a 0x4dc04881230032 0xf7c207801b0166 0x2ce0458419020e))))) (q (q (q (q (w 0x41e044803d11b1 0x106412b87b308e2 0x7c13780ac8247 0x10744fb40ad952a) (w 0x103c20d808906fe 0x2f4363412f8166 0x2b409788110dda 0x1c3a056c0b30832)) (q (w 0x48c1a680bf0112 0x2b620c80ad04ae 0x1eca059c0bf0489 0x2ce12b80b3172a) (w 0xd7421684e50f71 0x1eb2091c3610ace 0x6c1ef81230082 0x22c405786b913fa))) (q (q (w 0x15643db87030dbe 0x2b40598415086a 0x200405886d88083 0x104091c067007e) (w 0xfc0284041815a 0x1dc0ae40518082 0x1c2c05786e6825f 0x4bc00d41358d82)) (q (w 0x1b1c4fe8027002a 0x105402083df015e 0x4be0568407026a 0x4bc05687110cd9) (w 0x24403b81f6826f 0x4dc00d83030e02 0x1040138015025e 0x2b42038051026a)))) (q (q (q (w 0x42c334801a825f 0x14409a812f04fa 0x9c00a80ad07be 0x1c3200ac4070082) (w 0x304436186e9015e 0x56056801500a2 0x156410b82110e79 0x303405281008083)) (q (w 0xa6414e826d04d2 0x2792020c0150082 0x8ba028c7f3016e 0x97c13480510b2a) (w 0x10400a829904da 0x41411740a5881a 0x86c10880511246 0x9c02080a5042e))) (q (q (w 0x228a020c015081a 0x6a052c0271246 0x316c5a886690766 0x2941ef822f0b2a) (w 0x104203802715a2 0x1564052869d002a 0x2d44f240ad802a 0x14a082c9a30fe6)) (q (w 0x41407080538782 0x2b40208411002a 0x10440738052815b 0x2b600a8041015a) (w 0x5405680e500a5 0x1c6200ac0410822 0x15aa020c6cf016a 0x122c46d40538c9a)))))) (q (q (q (q (q (w 0x16143c040ad808a 0xb0a082c0190ef6 0x1092097c8bb017e 0xf7c203876305d2) (w 0x134c3b682e70a5a 0xae409787650a9a 0x83407c81210cd6 0x1d8445d87690eb6)) (q (w 0x10f40b186d90342 0x25420040f98606 0x6843b480f9031a 0x6843b48bd70606) (w 0xba41cc40f98606 0x2544a486830c1a 0x4be0f6828a8243 0x1bca07cc4db01f1))) (q (q (w 0x3e607c84db0132 0x238209bc09711b9 0x1f020aec299037e 0x1a520bcc74113ea) (w 0xd8431786690abe 0x1bac5e2418d830e 0x9ec01c8b508343 0x1e1407280e101ce)) (q (w 0x69e203890c8347 0x1e7a0d9c4b90ce9 0x213a0ddc0910132 0x6e4417890d07be) (w 0x1cd416081bb1006 0x16ac26d84cd182e 0x1d6411889190f3e 0x38423384610122)))) (q (q (q (w 0x1f820dcc0e501ce 0x243426e83df085a 0x1f820ddc4d71046 0x6ec3aa812509ba) (w 0x1cd460b844706c2 0x135c21984db1046 0x200c07280e101ce 0x10f423084670b56)) (q (w 0x1ac41741258372 0xabc11d82430482 0x158a035c46508ce 0x6ee15a846708c2) (w 0x1c440f0808903f9 0x1b1c0b887270106 0x1ac0dc843d007e 0x39407380e11346))) (q (q (w 0x49609281bf8f3e 0x27420e5c8c90a39 0x38407381e112fe 0xf0c10f41cf81ca) (w 0x7ce3a587e083a3 0x20bc48683df0cd1 0x20ac4d181cf07aa 0x6ec0dc812503a2)) (q (w 0x38407380e50e6a 0x6e442a41bb9006 0x1bb405d86e48427 0x6e410986c70766) (w 0x38407289a3039e 0x4960dd812501ce 0x208a0ddc0930e21 0x84e21e84d70342))))) (q (q (q (q (w 0x1e7c0bf806b0bc9 0x119c23085ab0d32 0x39c07280e11346 0x1024422871080d7) (w 0x208c035854f07be 0xad415984dd09ae 0x6e4240892d1346 0x39407081a70eaa)) (q (w 0x16b2035c12501ce 0x67210fc1b90a2e 0x1a642df83790132 0x744415821f01ce) (w 0x4940d3875500d6 0x1ae07080e701ca 0x1ac0cec4db103d 0x73c631819c80d7))) (q (q (w 0x6e423d88571346 0x1184233858f0b3e 0x4940d380e501ce 0x1ac1d8882b01c2) (w 0x49421981be824b 0x1ae0dc843d00d6 0x16fa092c1b90879 0x67607386991732)) (q (w 0x1fca0d3c1ed09d1 0x30606081bf807e 0x39407380e11346 0xcfc241806b1022) (w 0xf7c09284dd0fc2 0x1ac40881b9121a 0xe545458c34824b 0x1f3439f84570972)))) (q (q (q (w 0x5bc03588110372 0x39407380e11346 0x73c26b8822839f 0x268c3698b17087a) (w 0x1d543cf806b1022 0x39c07280e1024a 0x17ac32f80c10372 0x204460b879f08da)) (q (w 0x39407089a300d6 0x136c0dc843d01ce 0x1a7a060c1b9087a 0xf7c486875507ca) (w 0x394060806b1022 0xa42092c0e101ce 0x49403588110372 0x2e40468710839f))) (q (q (w 0x39c07089a3039e 0x73e035881101ca 0x24343aa82510425 0xad415987110842) (w 0x39407380e11346 0x73c092806b0372 0x1d2a035c0c10116 0x8ec2f240c196a2)) (q (w 0x67449f8125830e 0x9c217879f0f0a 0x38407380e500d6 0x35402b85988373) (w 0x147c123812b0a02 0x1aac0d081b3088e 0x61c3e6873f08ae 0x19c403580270f0a)))))))) (q (q (q (q (q (q (q (w 0x25448041cf88f6 0xad415982af007a 0x18c432e81f283a3 0x22c02841f38852) (w 0x1d541f281f303a2 0x39c07280e10372 0x1a9c17281a083a3 0x136426a8c171046)) (q (w 0x1d5441581430fc2 0x39c07280e10372 0x24c63c421380d6 0x24e07280e101ce) (w 0x87e035821b12fd 0x30d40b386d709dd 0x97424984910536 0xfec21b87111266))) (q (q (w 0x24c10f882b0426 0x1e143e6873f08ae 0x3840dc8755004e 0x197c03580e701ca) (w 0x24e0e888030852 0x24c0f983fb0375 0x6e43aa81d11006 0x24e07380e501c2)) (q (w 0xe6049803900d5 0x2d6c03980ed039d 0x7843768b5d17ce 0x1f842cf897f043e) (w 0x1e141f2822d0d56 0x17640ce879f0eaa 0xe45a881b9087e 0x39c035802701ca)))) (q (q (q (w 0xe4060407381c2 0x39c035802701ca 0x17445f5409381c2 0x166c0a188a50922) (w 0x1f3439f84571056 0x2d4445a81110d22 0x197c04987e11436 0xe40ce879f08da)) (q (w 0x1d5425c806b004e 0x39c07280e10372 0x155c0468c788183 0x24c3f080c1043e) (w 0xb1446380731006 0x38407380e516a2 0x1ce03580270072 0xf9463c808d1005))) (q (q (w 0x2d443aa81430b0a 0x3840dc80e701ca 0x1ac10f8039004e 0x30426a87e08183) (w 0xf52039c0731046 0x1f3439f845701e6 0x3945a887550f0a 0x166c41580e101ce)) (q (w 0xe40ce81b900e6 0x24c3f0806b004e 0x9c0d1843c8073 0x24e26d807380d6) (w 0x1b1c1a184291265 0x20ac03580270346 0x1f8401c88110762 0xecc11140c1905a))))) (q (q (q (q (w 0x9c24380c109fe 0xec4415806b00e6 0x24c60b80391022 0xe607380e101ca) (w 0x305c0398cc1037d 0x39c07287350126 0x147446487e101c2 0xe403580270346)) (q (w 0x16602c8039905a 0x1ae0bc87410f21 0xd2039c1871351 0xe444e409386fe) (w 0x38601c82b68183 0x23a2072c0391119 0xe447540e78072 0x44601c89fc81e7))) (q (q (w 0x320bcc03913fd 0xe4571400d8072 0x68e01c88ca833b 0x15920dcc0391099) (w 0xe409d41bb8072 0x6fe01c85f68277 0x217a0e4c0390391 0xe41c441cf8072)) (q (w 0x7ce01c8baa83a3 0x2e1a109c03914d5 0xe42f3421f8072 0x8c601c8c5e8443) (w 0x9fa119c03911e1 0xe44f842358072 0x91e01c885c848b 0x1712126c0390d1d)))) (q (q (q (w 0xe416742518072 0x97601c8c5684ab 0xca12fc03905a5 0xe41b840338072) (w 0xb601c802c84cf 0x300201cc039177d 0xfc11488db012e 0x2054162860f008a)) (q (w 0x8a63ee879b0122 0x1ffc19584dd06a1 0x13414b808b0132 0x124114427d804e) (w 0x8ec047404984fa 0x78414e829902ce 0x17ec1c38c32811f 0x8a606481a10aba))) (q (q (w 0x5fc1d083590afd 0x1dc16284131552 0x80c10f81dc84fb 0x24243e141dd81c6) (w 0x9fe26d875c843f 0x22a2140c4dd0eb9 0x11bc19084e109ae 0x14744f788c90cae)) (q (w 0xa9c15182a108f6 0xa043e182858eba 0xa5e3c987cf0122 0xa043e182850f9d) (w 0xa140e0804c850b 0xa163ae84db052e 0x140c02c81fb0dc1 0x1f0c19083430d76)))))) (q (q (q (q (q (w 0x1a0453e87d709ba 0x1924428860f0caa 0xa8454884870c9e 0x9c3d582a70546) (w 0x22a20fdc2850ef2 0x1f5c2038513096e 0x1f4415382a314fa 0xa5c17c8658852f)) (q (w 0x7ec3ea84dd0f86 0x1f3c15182a10fa2 0x7ee3ae84d704fe 0xa8c150833f0b51) (w 0x3a414bc7c5054a 0x7ec3e482850ef2 0xa840e58846853f 0xaa63c980910546))) (q (q (w 0xaa43e184dd045d 0xa7e0fd87c9053e 0x1c5a0d1c40b0345 0xa841dc86e1017e) (w 0x1de401387ab0546 0xa7c0fd87c9050a 0x1f3c3a4852e8553 0x27bc15487d51522)) (q (w 0x7ec3e488470c16 0x1de415382a10546 0x87c14f8309050a 0xcfc129851083f7) (w 0xa8422683b10f92 0x65c01387ab0546 0x94e142877901d2 0x94c35f84550eb9)))) (q (q (q (w 0x94e142877903f6 0x29f43e783cb0fa1 0x189c43f86571522 0xa8c1508615076a) (w 0x1de40cb82a5054e 0x1f5c12987d5050a 0x149a14fc1fb0f8e 0x8242f442a988fa)) (q (w 0x1de429380ff0552 0x121c2394209850a 0x1f5415082090f9e 0x78429380eb04a6) (w 0xa143bc819703b6 0x1f240058c2a8413 0x1afc13082970b7a 0x45c14f81fb0412))) (q (q (w 0x1de4293819703b6 0xa143bc80e9050a 0x45e26d87ce81d3 0x3a43c980910395) (w 0xa8c150821f064e 0xa9c5b0848081d3 0x77a0e5c0e9054a 0x5fc4f7847501d6)) (q (w 0x9fc3e781cb08f6 0xa9c15087930122 0x3c20efc2850ef2 0xa8423a8849021a) (w 0x45c1428001054e 0x27bc0c485cf0b86 0x72c2c3847b0352 0xa141528005054e))))) (q (q (q (q (w 0x77c113875d01d2 0xc8427088a88003 0x13ec33988c90cae 0xa9c15182a10b62) (w 0x4fa002c0e9054a 0x22a42568501021a 0x195c4d084751092 0xa8430d861710fe)) (q (w 0xc3e582a70546 0x2043e880e9054a 0x1f3c3e284d7000a 0xa84000827f099a) (w 0xa143bc875d054a 0xa043e181df044e 0xe07b891a8003 0x1601385371145))) (q (q (w 0x15ea074ca6d0221 0x3de148839d07ce 0xf82086c43305a9 0x5d45a84117846a) (w 0xa6414e8269027f 0x2e0a0bacb7d004e 0x43616a810d004e 0x8bc00f81750511)) (q (w 0x9c026810d004e 0x6261818430821b 0x9c1178173027d 0x6a626d80aa827f) (w 0x8bc1be892316a1 0x72e181813f004e 0x3745be81630445 0xbdc0d441df804e)))) (q (q (q (w 0x2b2436e81f100ee 0x72c3d381df16a2 0x1dd4117838f027e 0x9c048810d0606) (w 0x2ac18185e2827f 0x1b740f8807705ee 0x9c1c787a70eea 0x2ae048810d0606)) (q (w 0x436117816302e9 0x4fc08685390155 0x8ba055c3030312 0x2ac01382891706) (w 0x43602281368157 0x136013804d0155 0x2ae2a1838d0ced 0x11405581370bbd))) (q (q (w 0x159c44d84d7046e 0x2443ba814708d2 0x2ae3ac804d04f6 0x1342b384db1135) (w 0x4fc05587a0827f 0x7f2055c091171a 0x2ac07182030426 0x2443ba85671136)) (q (w 0x432055c04d04f6 0x1342b3889b0122 0x213c5f1852881c7 0x1154326410d8582) (w 0x1e8407a879b021a 0x11446e805d124e 0x5c2b3889b0eb2 0x13413d8775028e))))))) (q (q (q (q (q (q (w 0x2443d380e30f32 0x38c0bb80ab021b 0x226c13d877518e6 0x434048804d0ace) (w 0x2440ca89308123 0xc5c1f940ab83b6 0x2441b580ab0122 0x48417484c28157)) (q (w 0x25418e89490c1a 0x1143ac82c10122 0x65c22440e389ae 0x1dc2071c09101c6) (w 0x8dc1328be910ee 0x159c29386bf01d6 0x1d641608469003e 0x1bcc05581630db2))) (q (q (w 0xa086c091009a 0x188416881bb03ba 0x91c359802300e2 0x187c2a6800b0b5e) (w 0xfbc1f582eb0eca 0x1ac40ad8a5907be 0xb040f08091109e 0x4438e87670eb2)) (q (w 0x2ac0b186d90162 0x2c14000804d0ace 0x1d8c37e810d0d62 0x1d6407189730de6) (w 0x24404580950132 0x2c0ad87648007 0x1d8c37e80f90162 0x159c3b586d90de6)))) (q (q (q (w 0x2640558163003e 0xc02680910116 0x2c26d84c48017 0x3fc3b5400b8006) (w 0x1afc06985270892 0x7c001800b032e 0x24404a80990156 0x7c0488095149a)) (q (w 0x121c28140038156 0x13413d88848017 0x23242e340038006 0x1d0a008c0030a3a) (w 0x7e06280cb138a 0xb12011c0030879 0xc21f404d8006 0x246001839c80e3))) (q (q (w 0x282055c0030325 0xc21440a18006 0x38e00185048163 0x2407380590095) (w 0x3e600188548013 0x19a207fc0030521 0x222c2f2410d8006 0x4fe51881108243)) (q (w 0xa3a0a3c41d11a5 0xc145415b8006 0x5d600183d482c7 0x10ea0bbc0030825) (w 0xc0a141898006 0x64e001847a8287 0x14720cac0030901 0x42fa41978006))))) (q (q (q (q (w 0x6ee00086008353 0x164a0e5c0010b75 0x400341db8002 0x776001835c800f) (w 0x15da0efc001060d 0xc2be41fb8006 0x80e001848283fb 0xfda104c0030b59)) (q (w 0xc30c42138002 0x71e00181c6843f 0x18ea113c0030bf5 0x1102117c0010006) (w 0xc35342478006 0x986000827884a7 0x225a132c0030cb5 0xc2c242698006))) (q (q (w 0x96001802484f3 0x219a087c003021d 0xc304427b8006 0x1be000806e84ff) (w 0x5b2140c00310d1 0xc33d416d8006 0x32600180c8850b 0x19fa144c0010671)) (q (w 0xc031428b8006 0x52e001814a80c7 0x1572147c0030d2d 0xc47f42918006) (w 0x7fe00181fe852f 0xd4214fc0030d99 0x410c42a18006 0x46600181188433)))) (q (q (q (w 0x194a151c0030995 0xc09842a58006 0xa9e00182cc8263 0x812154c0010f2d) (w 0x67a000c0010006 0xc12c419f8006 0x79600181e4840b 0x4ba0d3c003034d)) (q (w 0xc0d9412f8006 0x7de00181f68367 0x70a12cc0030e3d 0xc0d041c38006) (w 0xaae00187388343 0x20a157c0030de9 0xc00940838006 0x26e001809a8027))) (q (q (w 0x632082c0030209 0xc114418d8006 0x9f6001827c8453 0x3da054c0030151) (w 0x10cc01140038006 0x24e0498b9081ef 0x1a82083c027020d 0x9c13142b3804e)) (q (w 0xad6013836c84c7 0x17c215bc9ed1085 0x17cc113816302e2 0x6843c7416380e2) (w 0x1e8c320883a8573 0xb0e41e87890f76 0xb1611b84530e91 0x8a07dc0fb0045)))))) (q (q (q (q (q (w 0x11401142c9958e 0x44c11e83008597 0xa9c13f82270cbe 0x2aa402641138162) (w 0x13e176804e854f 0x149403281850361 0x72c2da823d03ea 0x1e07885c1000e)) (q (w 0x19636480bd0ddd 0x1b8a078c25b001d 0x50a0c2c7e903e2 0x6c637b86e707ca) (w 0x12c20e5c1db0b2d 0xbe402641db808a 0x18c42ab425b8582 0xb3e2c68022859b))) (q (q (w 0x4ce54a813311f1 0x224169cb3f0045 0xb5605e80f91822 0x3042087c359021d) (w 0x198407842d98356 0x6ac044843505c6 0x3c216dc2d505b2 0x233c0c742dd808e)) (q (w 0x1b9c29f839f0c62 0xd6414c80a7028e 0xdc0788acf03e6 0x311c1d5819d00da) (w 0x10d417182db006a 0x22416e86e30682 0xb5416c81ab0d5a 0xdc09981b0806f)))) (q (q (q (w 0xb6c16e86e3006a 0xb8c16c80890356 0x1ba201bc43505aa 0x135c02440a78216) (w 0x51e01b802301e3 0x63e35b80af0e01 0x1c6a0cec1f104a5 0x1b3a0d5c6d1015e)) (q (w 0x87a0d8c719015e 0x1d545f9829d02ce 0x3c25a88f90446 0x33c1cc80db144e) (w 0xc4c185804501a6 0xebc1d8811104be 0xc540168089004e 0x4d403d8130805b))) (q (q (w 0x110c0d58039006a 0x6c4219818f027e 0x9c00c802d0762 0x8c26e8037014e) (w 0x26ec0ff4039828e 0x1ec0af82b480f7 0x6c401c81b90626 0x6401683b10222)) (q (w 0x51c01b80a7004e 0x8c01f80230866 0xe6098871a806f 0x8a024c0490045) (w 0x47414a40cf88aa 0x35206dc217010e 0xddc1d3411d8426 0x4c60238333001e))))) (q (q (q (q (w 0x4d602583050069 0x236c05b841d0bf9 0x4c41d381cf06ee 0xdc1d980470666) (w 0x26422a8052808f 0x9c0238035026a 0x57c5838050808f 0xc94011859501e2)) (q (w 0xdc1d9804711da 0x2b2410b8100808f 0xcba078c05b001a 0x45c4d5410184de) (w 0x3c4080809d181e 0x8c2198923008a 0x3e401b8ad1008e 0xa640518628808f))) (q (q (w 0x150408783728203 0x1441f281010436 0x289c46d82d718b6 0x3c406988c101a2) (w 0xb2c07c83b3075a 0xd4a028c037008e 0xddc02e83b90982 0x11c165805101b2)) (q (w 0xedc0154051806e 0x284c14c81bd010e 0xae01b821101be 0x9dc06d405180a2) (w 0x289c04a808900b6 0x3dc13b405b81ba 0x404051866e80bb 0xa740a6805b00ba)))) (q (q (q (w 0xcb418d405b8532 0x2845af405d8662 0x340aa815300ba 0xe9c015805b042e) (w 0x108c53283ad01c2 0xdc044805f0766 0x12a043c097008e 0x5440a7817300ba)) (q (w 0x108c043829b185a 0xecc53283a701c2 0x224006805f075a 0xac02d8217012e) (w 0x5d2006c037008e 0x86c30288c103c2 0x11c028802b00b6 0x361658037001a))) (q (q (w 0x19c35c80af0e05 0xde035862e8057 0x11e00680f90819 0x224025c0ad0045) (w 0x42a023c047001a 0x21ec46c40518056 0x3404483b30216 0xecc028405b8596)) (q (w 0x3e4023805b001a 0x11e1158842801b 0x1422028c59d0375 0x504285405b854a) (w 0x13ac27680d5086e 0x148412781df0352 0x9ec2ad84ea80bb 0x79c283805d068e))))))))) (q (q (q (q (q (q (q (q (w 0x24b432f868103de 0x1760ca80b104ca 0xf4043c0890c19 0x52405c87150147) (w 0x2c42056c4350f76 0x231c1a5839f011a 0x1b2c0568a95009a 0x148c08e40af8146)) (q (w 0x248c0be857481a3 0xe7c1ef80d1107a 0x14541a584910926 0x13dc132813904d6) (w 0x85c108883b17e6 0x1a0405781e10436 0x13405886f1118e 0x1d1c05186cb017a))) (q (q (w 0x1f92051c0ad1042 0x201c1f381431212 0x1c5405b86cb11aa 0x1f9413c80a38146) (w 0x90c07140ad9212 0x1dfc0ee8786815f 0x3f401140b78ef6 0x346207870c817b)) (q (w 0x452069c1eb04f9 0x64c03b891103ee 0x1dc14240b7816e 0x2b6056881481b3) (w 0x36e13685190535 0x24206ec2831399 0x3740ac40df868e 0x177405885eb069e)))) (q (q (q (w 0x16cc06140dd832a 0x3f612182288187 0x1cec407881b102a 0x176243805c8203) (w 0x20d441d833f0515 0x1e22085c7e91016 0x1e0c390877501fa 0x85410c410f8eee)) (q (w 0x4e6288012822b 0x1faa08bc6251051 0x1e543f4877b0c82 0xd2c1e7411d8f5a) (w 0x8f40b780128263 0x8c42424135847e 0x1bfc12081630522 0x4d609a812e8273))) (q (q (w 0x101c12683cd07c1 0x50e0f680468283 0x94a0a3c2a10ffd 0x27a4316863503c2) (w 0x7b409a414989e6 0x1d0c3c38187024e 0x175c05885eb103a 0x12fc25441358326)) (q (w 0x125c27841298252 0x87425d84ea829b 0x145c10487a0829f 0x7444c68ca482a3) (w 0x54e20c80590182 0x3420aac9090f29 0x117428640d1880e 0x148c02d415f88be))))) (q (q (q (q (w 0x1643d4405b83ea 0x13c20b9c6b70dba 0x110c19a8253050e 0x2fe20bac4870832) (w 0x5f65f98c5b033e 0x56e0f4816f02b5 0x63e0118c7304a9 0x20f20c5c18b0ced)) (q (w 0x2bfc2b640dd81ba 0x140428a83591442 0x191c3a941a989fa 0x32e06380cb0e8e) (w 0x6ae3f284a50e0d 0x13f440685171015 0x255c2ee81aa8363 0xefc12241ab925a))) (q (q (w 0x110c4c683568373 0x28e05188148377 0xc540dec595182d 0x16545fc41cf95c2) (w 0x1fa40c2800a83bf 0xe943ca400b8fc6 0xa9c0c2c7a10f32 0x1b740ce87a683cf)) (q (w 0x6ac3f541e98f42 0x49414c41ab8fb6 0xaca0f7cb5b03c2 0x7ce2c5867700c2) (w 0x7d6101803f0519 0x7de0d782790e59 0x6c60c38a930361 0x137c317823b065d)))) (q (q (q (w 0x84648480ab04b2 0x1f8c3f489d916e5 0x248c0928b968427 0x147c09581ca824b) (w 0x4943f584170252 0x13f4280851506ca 0x111c07680ef0046 0x1f7c397818703de)) (q (w 0x1c42ec87950fc6 0x65432a81930ce2 0x28410840ed802e 0x2a5410b8132824b) (w 0x4ae56881de8253 0x2d7a0decad10379 0xd9c1be41df8612 0x7cc2578551187a))) (q (q (w 0x1f7c11787e883df 0x2842ac82790fc6 0x84406d836e8423 0xc448480970566) (w 0x1c1a108c1250156 0x23b45fc81290006 0x231c0d783df04f2 0x2f6a001c031009a)) (q (w 0x127c0f7847701b6 0x84400140db83e6 0x49405580db1212 0x1c1a001c0ab0092) (w 0x2343f58c830bfe 0x24243ca87eb138e 0xc058869104f2 0x3e414641258156)))))) (q (q (q (q (q (w 0x1fac3ed81c30253 0x74c32e41ef84f2 0x7ba0e9c04d118e 0x1240018909024a) (w 0x6ac3ca40038156 0x1e0413c877a824b 0xe01380031212 0x17fa0d5c5cb0efd)) (q (w 0x19da0f7c4b907f6 0x1b020f9c58b1732 0x84636886af094a 0x6f2078c0f10139) (w 0x85e01181bd9246 0x27407889230011 0x2b441f1800995a2 0x8d409f40f18282))) (q (q (w 0x86655b8830827f 0x2c0ab836105e9 0x504078813f002e 0x2c4340804d1552) (w 0x2424013819313de 0x6f4160812a81e3 0xf1c1ac808109be 0x26344768017121e)) (q (w 0x2aa411b840700a6 0x2062998027009a 0x1fa440588ef1075 0x44419a831300f6) (w 0xd40048443014e 0x1144026860f086a 0x2648480f10102 0x316c03dc3430515)))) (q (q (q (w 0x6f40958bf30fe6 0x44601189230b2a 0xe8c378413f80b2 0xe8c3a286e682af) (w 0x20120dec2c102ae 0x26341ef81bd0432 0x4fc519800b01c2 0x204004801701c3)) (q (w 0x242407885330062 0x183c55484c70d02 0xc055804d0162 0x4fe0c381a88013) (w 0x2dc36e817b0dcd 0x1dc0c240b7804e 0x134409d417b8dba 0x248c0ca80b7082a))) (q (q (w 0x61c08c85150046 0x2aa41e1801702f6 0x9441d880db0282 0x2de055804d037e) (w 0x1ab2004c0030012 0xb0424383370746 0x4ee28b8b548233 0x1e9c42182711015)) (q (w 0x259c039883682f7 0x7ea039c7a1106a 0x181424381858686 0x3c46083990c1a) (w 0x25c01181bd808a 0x23c02286508433 0x20c441b84b90046 0x25c1338219106a))))) (q (q (q (q (w 0x242405886910cbe 0x8c01f81bc808b 0x1b3a0dec909012e 0x46608c8843043e) (w 0x866102808d0ef9 0xacc155835905e9 0x8640298097002e 0x20c441b86ef03e2)) (q (w 0x1140de88350fc6 0x24240268aa9046e 0x4ec4034045804e 0x14e3d1883b107a) (w 0x111c47981b10f4d 0x14e00b805301da 0x1b2c3f283431265 0x1ada09dc83b092e))) (q (q (w 0x6163d48795030a 0x2f744068343033d 0x94a0d8c6d10fd6 0x197c0d884b9011e) (w 0x1b3a047c0b10d22 0x23c3f4880b00f6 0x5c058803f0276 0x242402280230766)) (q (w 0x1c4c0e7802280f7 0x20144188837094a 0x134263807b0f42 0x2c434880710b46) (w 0x7c4123407b808a 0xfc016803902f6 0x1342638435014e 0x2c434880710b46)))) (q (q (q (w 0x5c02980728073 0x19c44f780230072 0x1ec02289090326 0x5340ce82b68073) (w 0x197c01682b502ce 0x10d403d80a70162 0xd4221833501d2 0x8c48480450072)) (q (w 0x124c0b58864805b 0x24cc0ff85a5038e 0x1f8c41888370d92 0xcd40168835100a) (w 0x29c01a80e90886 0x65432a80b1086a 0xe403d80451212 0x18741de858c805b))) (q (q (w 0x4640b3829b053a 0xe432f803f0376 0x2c16081571466 0x1ec05886811212) (w 0x134554802d002e 0xaec35440398046 0xbd41f684ab161a 0x8b417484b90746)) (q (w 0x201441888370dde 0x2c00f8039103a 0x1ec016801703d2 0x2aa43078909008a) (w 0x27bc0588681009a 0x9c0ca86550326 0x24001800b8156 0xe607687e4805b))))))) (q (q (q (q (q (q (w 0x110c1dd80e50085 0x57201fc3b10372 0x25c159831f0aa6 0x23401f8043846e) (w 0xd0c190403f8156 0x1adc17485a508d6 0x1e643ca87a3030a 0xcd40be40458f52)) (q (w 0x14dc6238233062a 0x311c29b8315061a 0x1ce03186ca80a7 0x4940398cc10421) (w 0xec400b802300a6 0x131c30780f9008a 0x1a4403885a3009a 0x2ac0ca86550162))) (q (q (w 0x305a022c909007e 0x8c62383150a6e 0x20c441b84a50e26 0xfc02287a1100a) (w 0x1c42d1804d098e 0xfe05580b10d22 0x260018009005a 0x8a016cbe10045)) (q (w 0x76c01140458a8e 0x1ee095802280a7 0x8a047c1f50045 0x62c01140a78292) (w 0x8e279802281cb 0x19200dc00d0035 0x1ec08f4065842e 0x303a002c00517f2)))) (q (q (q (w 0x25c046807b8596 0x2ac001804901f2 0x27bc479803881d3 0x4cc60840398326) (w 0x19401c80310222 0x3e4146827b07be 0x2b400d800d0216 0xc07489090092)) (q (w 0xcfc06640398156 0x340528039000a 0x3a4026860f0092 0x1605580031212) (w 0xa8c39b805d1009 0x45c07c81b1051a 0x1a0402480ad0216 0x6c48480e90162))) (q (q (w 0xe600180ab000a 0x176577816713d9 0xa3402e853f0205 0x2b401c80f90362) (w 0x2c4348865f0092 0x6c055890901d2 0x1605080050006 0x9c00280190005)) (q (w 0x14cc04080e08007 0x1a0448480f10062 0x131c554860f0162 0x3400180ab009a) (w 0xa002c0090036 0x1605080050016 0xc00280a1016d 0x24050803e8013))))) (q (q (q (q (w 0x72002c0050006 0x6aa004c0270052 0x1ad43bd80810686 0x2430780f91212) (w 0xc0028027009a 0x2f8c5e2400b8156 0x2c3c7824903f6 0xa437f8775090e)) (q (w 0x1e243c687870006 0x9c05580b10d22 0xa2c3bf400b800a 0xec40a08335071e) (w 0x94406d81bf0ef6 0x1e2400587870006 0x7600280270156 0x10c3bf83f108c5))) (q (q (w 0x1dd412480090ef6 0x743c780290dfe 0x9c00280ab0f12 0x28448480030016) (w 0x1612987a08007 0x4c4004c0f90d6d 0x760f682648017 0x1032018c23b044d)) (q (w 0xd0c13440398112 0x9620c8024807f 0x1adc2438171007d 0x1e5201fc7a10f2a) (w 0x10e00d86dd01b2 0x1763d485170c55 0x235c11c81d10d9d 0x9fc38c823b02e2)))) (q (q (q (w 0x2c42f585890522 0x117c22c84fc80cb 0x1d416588de8103 0x72411940758006) (w 0x198c0e187b0814b 0xf0c03440ad8f82 0xb2c04485f8816f 0x36e03580e281b3)) (q (w 0x1844070c0530e05 0x38e3d986630f62 0x1eb2074c17104fd 0x4a076c7b304f2) (w 0x8fc11e8109018a 0x1764148827f16b6 0x64c338808100e2 0x2244604013830e))) (q (q (w 0xb2c10340f18596 0x2d4368407780ee 0x17bc38541038e36 0x2b605687b28213) (w 0xc3c880a5016d 0x44615681a2816f 0x6a208bc90904b1 0x198c503820307be)) (q (w 0x4660c986710f66 0x47e40a82790fc9 0x4960c98671027d 0x2a2095c1351069) (w 0x4941ef840f011e 0x70408f812b088e 0x242408c80b10bd6 0xc0558117030e)))))) (q (q (q (q (q (w 0x4941ef80fe811f 0x111c16687e28153 0x1bea054c0b10152 0x344140842b03c6) (w 0x1cec3988125081e 0x23c2a2811f0152 0x2c42f580030232 0x64c33881870102)) (q (w 0x45c48485590156 0x5a411e81ca811f 0xa4406280ef00ae 0x17645ad8be704fe) (w 0x19c40c3808100e2 0x2c42f5815b0326 0x21a054c04f00af 0x201c0b087150596))) (q (q (w 0x4a40484087902a 0xe3c59e8056818b 0x1cc40eb8501009e 0x31440987dd0ffe) (w 0x242404780e3010e 0x64c33881c10006 0x61c05581950caa 0x23401b4087822e)) (q (w 0x21c08b80378006 0x1fac07881d2811f 0x314121862e818b 0xc0478909015a) (w 0x37429e8117010e 0x21c0478909015a 0x65432a8003022e 0x25c02540878156)))) (q (q (q (w 0x3e414680cc811f 0x19c4026860f0d0e 0x23c0c3800d0326 0xc04380751212) (w 0x2ac0a040878156 0x92c09e408f810e 0x78c0b4812c815b 0xbc056809b044e)) (q (w 0x23c3d481b314fa 0x9d43d1879102b6 0x17ac001879d0f42 0x2ac0ca86550162) (w 0x20dc44c86c8805f 0x84c0a180a88137 0x111c28081950caa 0x61c05581930ce2))) (q (q (w 0xbc04780368153 0x139c0188574805f 0x145455b832307be 0x134263860f09fa) (w 0x129c25b81930ce2 0xc60ca865505d2 0xed419183830511 0xc40c1859d156e)) (q (w 0x1e5417484a7097a 0x134263860f1212 0x1e7439281950caa 0xbc3cc87a304ea) (w 0x2ac05885eb02b6 0x552018c0030f22 0x1e6401887a9035a 0x65432a87a10f46))))) (q (q (q (q (w 0x142018c02f0156 0x2a44247851b057a 0x12ec1c283b10f7e 0xa5c3428501097a) (w 0x1eb43dd8a070d16 0x27bc0e087290f72 0x64c33881870102 0x69411d803280a3)) (q (w 0x269414f8291010a 0x2c42f581c10006 0x7741c740338156 0x20c440380330762) (w 0x2ac02881c10fca 0x7b412940338006 0x16dc33c852b010b 0x2c42f5815b0102))) (q (q (w 0x61c0c98671088e 0x1cba040c23f047a 0x23e06387370c6e 0x4ac04780810c5d) (w 0x2060ca86550382 0x13c02b83c311f5 0xec41c7868703ae 0x19c40e084470a02)) (q (w 0x61c0ca86550326 0x7ac1e186ee809f 0xcc040804f0026 0xc448480510ab2) (w 0xc0558087005e 0x1ec40d687ba8027 0xce3dc87c10f5a 0x1460e080a90255)))) (q (q (q (w 0xe3c41b818d1009 0x70402883b1009e 0x242401980dd010e 0xc0ca8655005e) (w 0x4e01880ab0026 0xb040eb81cd055d 0x1e8c3cc81e70f2a 0x18e2017c0ab0f42)) (q (w 0x3e4066811b0686 0xbc0c380318d0e 0x13430781411212 0x21c05581930ce2) (w 0xbe009801b001a 0xc3d3849900b9 0xf0c12e80688067 0x2dc3ca86a50d6e))) (q (q (w 0x1e443d484b90066 0x197c0e080030f46 0x21c05580b10d02 0xdc019c02f0026) (w 0x1cc418402f805e 0xbc01840378fca 0x6c01981871212 0x1343078013001a)) (q (w 0x4e05581930ce2 0x12a017c0f90d85 0x4a018c0f90072 0x2c3d340138142) (w 0x2c43cd80030f22 0x7cc0da85b88017 0x4c05581c10b16 0x2c01cc0cf0067)))))))) (q (q (q (q (q (q (w 0x13e16480328097 0x1e9c24c80a10009 0x1b72002c1c10006 0xec41e1838f01a6) (w 0x1e4400981c1000a 0xaa2002c04b0006 0x151411480ff01be 0x1e74392879b0016)) (q (w 0x1732005c0030f22 0x193404680c1143a 0x5c403586b7019e 0x2c3d38127025e) (w 0x1e4405885eb02b6 0x2ac3d187a90006 0x1a9435b404b8382 0x1ac052879504ba))) (q (q (w 0x2c02585450452 0x2c42f5865f02b6 0x1e443ce87250026 0x143d484b90006) (w 0x5ca002c0ab0f46 0x1e9c03e8487187e 0x2c401980430cbe 0x242411b87a10f2a)) (q (w 0x1e4405585590142 0x1600280750006 0x24243ca86a50011 0x1ea425c80030f22) (w 0x14058865f0f46 0x8bc3df40058156 0xc3da87b90f66 0x21436440098ab2)))) (q (q (q (w 0x3e4005c12702e2 0x4c00489090296 0xce00180308013 0x2601c80a10012) (w 0x11c0ac8be50039 0x2ac05885eb0286 0xda408e401d800a 0x1ecc3df8909090e)) (q (w 0xb0c00e87b90f82 0x70405885eb0cbe 0x28400180ab0012 0x7bc07040438066) (w 0x1eec00280b10d22 0x1ecc00487c10156 0x9e43f5404b8006 0x112a028c0091212))) (q (q (w 0x138c3228831038a 0x85457e80fd18aa 0x27bc03885a30196 0x90c0af834f0326) (w 0x17ac0ac81e30d22 0x1400980510162 0x10c2a280ab0012 0x4c08080a10096)) (q (w 0x15140558009000a 0x1c6a028c04b0086 0x6042f2405781e2 0x68421b81c7042a) (w 0x90c0af80cb0972 0x2e402b80b10d22 0x5c401740578146 0x206c08a81e30c7e))))) (q (q (q (q (w 0x15c39d880f083e 0x14405180b10bd6 0x2402185450096 0x2600280130156) (w 0x10e0ef81650139 0x192c44784a30641 0x1ae41a184eb0086 0x39c02c80530f5a)) (q (w 0x1efc05087b9090e 0x1e4129404b8006 0x1efc05087b90096 0x2400987bb0382) (w 0x13430780b10cbe 0xc055819313de 0x146055804f0097 0xb2c48489f901ad))) (q (q (w 0x14055800300a6 0x1a342fe405180a2 0x23402c8097001e 0x2c11240578596) (w 0x14416580a100b2 0x22540b1405d8012 0x17402c81c10016 0x2400280510142)) (q (w 0x94042896c8017 0x2c03c829100ca 0x14400280030142 0x13c00481c10026) (w 0x28400e400b8156 0x3f200ec00b00a2 0x2bc0af86f10daa 0x3a436840258486)))) (q (q (q (w 0x13e37b825d03d6 0x9605886910049 0x9437b804f01b5 0x2400280030786) (w 0x1514055800b00a2 0x48a005c013003a 0x89200ec05902a6 0x9616580d902ea)) (q (w 0x13e36580b50e29 0x166364828b0d79 0x2d4383828b0e25 0x110a02cc01b00b2) (w 0x16419a83c101e6 0x15c0128109009e 0x15e05080b10cbe 0x340338397194d))) (q (q (w 0x14cc002801d00ae 0x2448480390096 0x7600580ab0026 0x17ac61080f90349) (w 0x30c06a40398162 0x245402d816902e2 0x3c4121815f0c7e 0x1a4434085eb013e)) (q (w 0xffc000404b80fa 0x5c435e86af03ca 0x16c041815f070e 0x1ac08181a10192) (w 0xe407c89090096 0xc0a18009086a 0x14402380050196 0x1a44340865f0bd6)))))) (q (q (q (w 0x2ac00e800b0162 0x1b4405d86f68003 0xb441ef806e8073 0x57c5198ca70376) (w 0x3e448480390486 0x32c00680090002 0x1a440288047000a 0x2ac00e800b0162)) (q (w 0x11e0d28c208003 0x852025c0f10205 0x18fc0bb84b90302 0x57c06585eb008e) (w 0x11e05886910486 0xa1c0f589ed0de1 0x1dc1198335008e 0x3e41e180670072))) (q (q (w 0x151400480050006 0x197c02880130002 0x74005801b0162 0x6dc0f940018156) (w 0x2602c8108800b 0x2e02684c70d05 0x4e41e81a5069d 0x7e200ec2b10221)) (q (w 0x242409440398002 0x14602f862c808f 0x18b2023c0470121 0x8c2bc80bd0a5e) (w 0xdd405340579212 0x43c089091026 0x15c02288190142 0x2cc0010f02)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523767),(1,1581242),(2,626472923849592645266617819250),(3,312047499297970129331924029042210458677167662586478598),(4,4665494012962448366189299274096673),(5,63228026216522),(6,1761313),(7,80274013601808),(8,58829979639878),(9,623992509044477415285166923808),(10,9335047882586253582369),(11,14362820694),(12,12214255649),(13,704545),(14,1139547610627662037),(15,1612415116274950179),(16,8486470663288825249975),(17,102266863411315),(18,911200342622751519800883159073),(19,1581239),(20,123707273224246),(21,7084252369418885275673),(22,136905573728439),(23,15033171984),(24,15033958433),(25,15033909281),(26,995415378846400626),(27,8634112167669727576151),(28,12483739763),(29,7600923335263932358715),(31,4665464296356433593525904142172192),(32,9150287701274698194977),(33,8486470661088459587698),(34,1121519464799690848),(35,15033180192),(36,128657894416480),(37,1134986279256596513),(38,428),(39,8633778867209891225633),(40,69521278376647247097020531),(41,12886188096),(42,9298276019114752237646),(43,968376186748158067),(44,1008924526514167904),(49,56630687948817),(51,702645114417717281),(53,1135012671697158205),(56,432),(61,702641815883096097),(63,104581381609640746623664220),(72,6510215200),(73,8154442781860782784658),(77,76170812786569970197159968),(80,231),(81,128657893703713),(85,235),(88,413),(89,1008911880117485601),(103,227),(108,15436324966),(114,1139547610359152754),(118,1008919579114078240),(122,1035928528602734689),(123,1761467),(124,145),(125,12282290311),(126,2535598340524221206903788348391456),(130,123159128227894),(131,100615851221056),(133,614088990132480244039597957207),(134,63228093358167),(135,4746559272451342255168236735086624),(137,2434141716387387684655361838825504),(144,100609340956729),(155,120409006587962),(156,5030594721220928082507337768026144),(160,1139539363686473843),(163,8634085152673193787484),(167,13578434000146190319693),(168,8486340012164682506298),(182,11806461178465904492561),(188,16711950540),(196,4612231017761222754369),(199,76473745587108477004054642),(200,136901480063090),(201,420),(202,416),(203,424),(204,1017931725567844466),(205,102816350888050),(207,481935193277063238),(211,544988885588303904),(215,193520556802080),(234,563008783400951837),(236,9150422813657874776121),(238,517970588104056911),(239,1035948325248548978),(251,12987642854858214350880),(254,517972787932479526),(256,12282380423),(257,53332488618016),(258,563016481593188412),(260,8121122919),(261,235851418918986),(272,9335169517714377220211),(274,136349979033720),(275,35738154827808),(281,136904298856605),(283,15705358563),(298,76473745587108476802629746),(299,1008911879848075288),(301,56630687948874),(302,136904298438801),(304,284382826427598206187929266003379983757773406944378909),(305,76473745587108477003858034),(313,4543769826040101425720461453910048),(325,3948067152569081397327),(326,123159127916625),(327,35738154696721),(328,35738154893344),(329,623992510003987377582081540160),(343,70730646787462470421659686),(348,9297978727111842037814),(351,111229809129349007580717121),(354,8634098661820996837490),(357,135),(359,16376021106),(361,1196048),(385,16980123835),(388,120410953375858),(399,134155586650226),(400,1504246261309063238),(405,1135030266030686301),(414,134155586912370),(418,104580717454789901032243264),(423,562985691509030944),(442,1035948325248549011),(445,8338910223695174844530),(455,14362787926),(460,113259496652878),(468,12885770304),(488,13577348630435292782609),(491,12282208401),(518,1008911880117420065),(527,1135035763991093344),(533,292766414593589277),(551,102816350781554),(557,12550455324),(575,911198830801367122339372212241),(589,8265006121920630620221),(590,1139547610358931637),(591,139104933027954),(601,1008911879848984609),(611,3514715),(629,202317388120144),(632,202317119488048),(659,102816619479154),(664,4612172457219889520669),(665,1139539363686424690),(677,101167351881842),(688,8117553798412569755763),(695,1666451723256750181),(700,837770147146121331),(704,1121520566123569266),(708,11806208973589243494429),(709,1139547610090455154),(720,76473745587107379573063794),(723,1657391190574424112),(749,8043645193034236928064),(754,4027015218),(761,3547457),(764,126453636186214),(770,136349240836216),(771,1017933924591100018),(774,128652659441770),(785,70730646814484068185931814),(805,8486466157489234174016),(806,15167807602),(811,3481963),(818,837770147146031219),(824,3449203),(827,1139547610090717298),(849,15101296721),(863,8338910223695779127410),(892,13208413755560050876454),(1001,1558308699163549783),(1061,196819561537571),(1087,3481959),(1100,562985691508899857),(1116,117657543163990),(1124,3481935),(1133,123155101302880),(1145,108203325485547936780312655),(1156,207),(1175,9150593972441799458873),(1188,12550455386),(1206,8486340029205837258813),(1210,12282118278),(1217,3481969),(1218,101167351873670),(1239,12349530259),(1251,1053955570891857998),(1268,1035946125889749126),(1276,120409409241152),(1294,119861130453138),(1298,117112015798416),(1352,1612355193965133894),(1371,1558304301117038671),(1491,1013422628717961364),(1519,108203325458526339015991366),(1521,15100256337),(1536,8265123242997524987979),(1541,8265123215512351850589),(1567,1657381842779119633),(1609,12349530258),(1632,1504258906229694481)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2456446 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x284017c47f005d 0x197c3ee80030f66 0x16e02389090162 0xb040fe80eb0af1) (w 0x1e0448487dd1026 0x2ac05088150002 0x16400b805b008a 0x11600080470f02)) (q (w 0x2ac24e8237031d 0x2ac162820080b3 0xc2401089e90b02 0x8341ec82548043) (w 0x18450e849f005a 0x12740728237063e 0xba016c0ab093e 0xc3d981971306))) (q (q (w 0x2052017c9090fba 0xb440d80fd0156 0x1ecc39d880f0f36 0x11401785450006) (w 0xb602380010f02 0x14c438683d704e5 0x2ac40a841f1802 0xd43ff80591036)) (q (w 0x1e6c017802d0042 0x1e0448480030f66 0x2840228001008e 0x24241ba8056805b) (w 0x21fc47983a8805f 0x1eb43dc87bf032e 0xd600b89090006 0xfc3d4822103b1)))) (q (q (q (w 0x242401687a702a2 0x1c640b8842a808b 0x271c0c440478d9e 0x121c47980550fd6) (w 0x210a02ac19710fe 0x4c02a86cf1132 0x11405581410136 0x24240168003006a)) (q (w 0x3e401c802f002e 0x8c02889e8805f 0x116484802f0072 0x1e543d083d10d6d) (w 0x1a028c9090f4e 0x5141a482ef058e 0x13c40058a91029e 0x111c37c85a7044e))) (q (q (w 0x1f943ed817102da 0x65448480010d7a 0x1c42f986571306 0x65c43f84871096) (w 0x1c47982be800f 0x21fc4c184870156 0x18c3674007832e 0x3e448480070fd2)) (q (w 0x89c06c896c800f 0x14400386c902e2 0xd40cb898301f2 0x19c402280170ade) (w 0xec4003c02f0326 0x199409b400b805a 0xb0405582af01d6 0x242400087750f2a))))) (q (q (q (q (w 0x3ac33289f8805f 0x2424001864b0c46 0xd3c0a087ea808b 0x15648486bd02e2) (w 0x742b082e104b5 0x7600b80ab080e 0x1b4424484e304c1 0x5c423786c50d5e)) (q (w 0x89c223816f02d2 0x23400e806b0026 0x3e402a801f0582 0xbc01c80ab008a) (w 0x21fc00b802d0006 0x2c434881970cae 0x89a005c0070016 0x234009c17112da))) (q (q (w 0x2c3dc80f90d92 0x7743cc400b8006 0xea200ec9090f2a 0x1ec435c83430516) (w 0x7e48480030f5a 0x2241cc8063001d 0x1af401d828e801f 0x1622017c9090006)) (q (w 0xee35782410242 0xbc05885eb00c6 0x7c011800f003a 0xe407c83b1002e) (w 0x2c01680071212 0x3e4009803a801f 0x43c380570112 0x17cc3d080030f72)))) (q (q (q (w 0xaec0cf401d80e2 0xd0c05581131062 0x5c07c86c902e2 0xc3dc8545003a) (w 0x24243f187430f42 0x1c005800f100a 0x2e2038262800f 0x77a007c5330b41)) (q (w 0x101c15c401d9212 0x4e43c4824107be 0x1dd401480ab0dfe 0xb400080030eee) (w 0x13ac5ef8320803f 0x65c4c188c910fe 0x1ae41a180ab0f76 0x1efc325848701f2))) (q (q (w 0x242400187ad0f72 0x784649401d803a 0x24243d3803f0047 0x8dc30380f9003a) (w 0xe6003801f0156 0x11c2438c3f05a5 0xbe0cb802f1306 0x23407c801d0072)) (q (w 0x7c05582370c0e 0x4c364401f800e 0x7407c808d003e 0x101c0024013800e) (w 0xc087878f0b16 0x1601685450002 0x1ee407c8cc10d71 0x242401080170f5a)))))) (q (q (q (q (q (w 0x8c14840178006 0x234005806b002e 0x232406786070006 0x2ac0678005032e) (w 0x16003802d0026 0x13417483df0415 0x2ac3bf87890272 0x1ddc3ba80290ef6)) (q (w 0x242401680010006 0x1454104400b800a 0x1efc1a28359067a 0x131c11b80030f72) (w 0x25d2009c909009a 0x7604480178596 0x10a00fc0f900a1 0x1792010c0071212))) (q (q (w 0xdec017817f12da 0x4c00f82370042 0x1c05581971306 0x8dc07c864d000a) (w 0x2c00380ab003a 0x1e3c0bf858a8017 0x9042a2810f0bca 0x1ddc01680290dfe)) (q (w 0x8dc00087750006 0x4e00580070156 0x1b411d8ba702f1 0x28940f0820f0522) (w 0x97402982331926 0xb448480030112 0x3c0cc8092803f 0x8dc072853304c6)))) (q (q (q (w 0x152c649400f8156 0xa4c035829103c2 0x644001801f001e 0x14003802d0156) (w 0x28400589090026 0x1a8a003c033000b 0x940278009002a 0x260cb89830282)) (q (w 0xdc10282250081 0x2402582430036 0xd40cb898300a2 0x14165800d1212) (w 0x2432689748013 0x6416580ab046e 0x3e400380050002 0x26bc4c240078142))) (q (q (w 0x2fc46d4009841e 0x95c0598089020e 0x324a004c03d0012 0x10342598089041e) (w 0x400c80030012 0x400e80188013 0xac36f4001800a 0x3e41e1800100ce)) (q (w 0x1400180070012 0xe07a88da8003 0x2002ca1d0ced 0x2640004007889e) (w 0x2e04580008013 0x2006c0950001 0x2524000400f8336 0x5629380008027))))) (q (q (q (q (w 0x200cc45b0001 0x3dc000401b8d7e 0x61818000803b 0x12449782910f65) (w 0xe0018604803f 0x3b2010c3e70219 0x40858105034e 0x7dc00e80ab071e)) (q (w 0x176a011c0b10c62 0x2c431881af034e 0xa61f38ab6804b 0x202c41d87e90e32) (w 0x131c082800b004a 0x2ac4848009009a 0xb0400840258002 0x204c3ff88150fba))) (q (q (w 0x2400e838f004a 0x8a008c0ab1212 0x126a011c9090012 0x12400f881b0016) (w 0x4605580110046 0xe62000c0010061 0x3400c801303aa 0x134263807f0596)) (q (w 0x2ac051800b0656 0x4400080091212 0x1f6401487088023 0x1c1a00cc7f70fda) (w 0x24419f87db0042 0x2ac02684c70032 0x3400180fb002a 0xe484801d0016)))) (q (q (q (w 0x1ffc11b81dd0035 0x1f7405587ef1026 0x7400489090006 0x4401380310022) (w 0x4c60587d28007 0xb2c008c00d0016 0xe3c004804d098e 0xf41464015803a)) (q (w 0xdec19580070406 0x2ac11b8015000a 0x2c004801d0006 0x12003c909001a) (w 0x1ffa002c0ab046e 0x5640987dd03ba 0x127c002800f059d 0x240038909002a))) (q (q (w 0xe001801d071e 0x2c19580ab028d 0x2400389090006 0xc07c807a8007) (w 0x28a002c00d0016 0x206c3ee80ab03aa 0x2c002870d0ffe 0xc00080091212)) (q (w 0xb2c00888b88003 0x3400e804d098e 0xc067801a8007 0x60008009003a) (w 0x17e455b8be30515 0xb2c009860d0732 0x3400e838f0002 0x2424055804d098e))))))) (q (w 0x400680168003 0x142 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H1_R1_H1_R1_H1_R1_H3_R1_H3_R1_H2_R1.H2 := by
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
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z717 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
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
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1031 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1162 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1216 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1225 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1241 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1268 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1280 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1347 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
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
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1449 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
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
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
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
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2512 := (m.lowC 48 0 [49, 50, 56, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2769 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2852 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2873 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2963 := (m.lowC 56 1 [57, 60, 48, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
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
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3086 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3196 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3197 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3257 := (m.upC 62 1 [58, 54] (by decide))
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
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3915 := (m.pairC 7 0 56 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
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
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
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
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3987 := (m.pairC 16 0 31 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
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
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4047 := (m.pairC 26 0 56 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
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
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 56 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 56 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 56 0 59 0 (by decide))
  have Z4166 := (m.pairC 56 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h23 h56 h59 h61 h75 h79 h80 h95 h97 h108 h119 h128
  have u23 := negOk (f:=f) (i:=23) (fun eq => h23 ((cell (p:=z) (x:=22) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u75 := negOk (f:=f) (i:=75) (fun eq => h75 ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u44 := (R u108 Z2223 108)
  have u55 := (R u119 Z2806 119)
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u119 Z3254 119) 127)
  have u123 := (R u127 (R u119 Z3257 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u77 := (R (R (R (R u79 (R Z773 u75 75) 79) u80 80) u95 95) u111 111)
  have u71 := (R (R (R (R u79 (R Z775 u75 75) 79) u80 80) u95 95) u111 111)
  have u69 := (R u77 (R u71 (R u65 Z231 65) 71) 77)
  have u7 := (R u71 Z300 71)
  have u13 := (R u77 Z618 77)
  have good : Claims4 f s2456446 := ⟨⟨⟨⟨⟨⟨(R u1 Z11 1),Z4125,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1423,Z2354,Z3641⟩,⟨(R Z590 u44 44),Z1606,(R u119 Z2639 119),Z3858⟩,⟨Z964,(R u34 Z1910 34),(R (R Z2938 u59 59) u61 61),Z3945⟩,⟨Z1236,Z2117,(R u63 (R u56 Z3266 56) 63),Z4041⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4143,(R u65 Z130 65),(R u65 Z130 65)⟩,Z1442,Z2377,Z3733⟩,⟨(R Z694 u13 13),(R u34 (R u1 Z1663 1) 34),Z2700,Z3881⟩,⟨(R u82 Z1011 82),(R Z1979 u55 55),Z2977,Z3983⟩,⟨Z1286,(R (R Z2193 u44 44) u59 59),Z3335,Z4059⟩⟩,⟨⟨⟨(R u79 (R u71 Z335 71) 79),Z4166,(R u79 (R u71 Z335 71) 79),(R u79 (R u71 Z335 71) 79)⟩,Z1503,(R u108 Z2472 108),Z3767⟩,⟨Z797,Z1763,(R u56 Z2767 56),Z3908⟩,⟨(R u18 Z1087 18),Z2020,Z3016,Z4004⟩,⟨Z1341,(R u108 Z2267 108),Z3500,Z4078⟩⟩,⟨⟨(R u65 Z452 65),Z1533,(R u98 (R u82 Z2577 82) 98),Z3827⟩,⟨(R u82 Z909 82),Z1852,(R u56 Z2871 56),Z3926⟩,⟨(R u119 Z1168 119),Z2076,Z3197,(R Z4023 u23 23)⟩,⟨Z1394,Z2330,Z3596,Z4107⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4130,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1427,Z2359,Z3682⟩,⟨(R u79 (R u77 Z645 77) 79),Z1628,(R u56 Z2653 56),Z3862⟩,⟨(R u18 Z971 18),Z1929,(R (R Z2959 u123 123) u125 125),Z3950⟩,⟨Z1256,(R u34 Z2137 34),(R u63 Z3270 63),Z4045⟩⟩,⟨⟨⟨Z186,Z4149,Z186,Z186⟩,Z1449,(R u63 Z2385 63),Z3739⟩,⟨(R u77 Z707 77),(R u34 (R Z1729 u2 2) 34),(R (R Z2722 u55 55) u61 61),Z3885⟩,⟨Z1032,(R u119 Z1987 119),Z2990,Z3987⟩,⟨(R u18 Z1297 18),(R u108 Z2250 108),Z3397,Z4064⟩⟩,⟨⟨(R u79 (R u71 Z346 71) 79),Z1510,Z2511,Z3786⟩,⟨(R u18 (R u1 Z838 1) 18),Z1782,Z2787,Z3912⟩,⟨(R u82 Z1107 82),(R u56 Z2030 56),(R (R Z3092 u44 44) u59 59),Z4008⟩,⟨Z1346,(R u108 Z2275 108),Z3517,Z4085⟩⟩,⟨⟨Z472,Z1539,Z2594,Z3831⟩,⟨(R u82 (R Z916 u66 66) 82),Z1866,(R u56 Z2878 56),Z3931⟩,⟨(R u56 Z1197 56),Z2086,(R Z3201 u61 61),(R Z4027 u23 23)⟩,⟨Z1399,Z2335,Z3613,Z4112⟩⟩⟩,⟨⟨⟨⟨Z88,Z4134,Z88,Z88⟩,Z1432,Z2367,Z3697⟩,⟨(R u77 Z651 77),Z1632,(R u56 Z2664 56),Z3873⟩,⟨(R u18 Z983 18),(R u98 Z1942 98),(R Z2963 u125 125),Z3954⟩,⟨Z1265,(R u108 (R u98 Z2154 98) 108),(R u63 Z3274 63),Z4050⟩⟩,⟨⟨⟨Z255,Z4153,Z255,Z255⟩,(R (R Z1473 u13 13) u61 61),(R u63 Z2396 63),Z3758⟩,⟨Z789,(R u98 Z1739 98),(R u119 Z2738 119),Z3899⟩,⟨Z1051,(R u71 Z1997 71),Z2995,Z3994⟩,⟨Z1311,(R u108 Z2255 108),Z3458,Z4069⟩⟩,⟨⟨(R u71 Z389 71),Z1516,(R Z2537 u97 97),Z3800⟩,⟨(R u82 (R u65 Z864 65) 82),Z1799,(R Z2802 u120 120),Z3917⟩,⟨(R u82 Z1115 82),Z2046,(R u108 Z3111 108),Z4014⟩,⟨(R Z1364 u59 59),(R (R Z2299 u13 13) u61 61),Z3564,Z4093⟩⟩,⟨⟨Z516,Z1545,(R (R Z2616 u55 55) u59 59),Z3837⟩,⟨(R Z938 u23 23),Z1874,(R u56 (R Z2884 u55 55) 56),Z3935⟩,⟨(R u56 Z1202 56),Z2096,(R (R Z3226 u125 125) u128 128),(R Z4032 u23 23)⟩,⟨Z1404,Z2339,Z3617,Z4116⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4139,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1438,Z2371,Z3719⟩,⟨(R u79 (R u77 Z660 77) 79),(R (R (R Z1655 u80 80) u95 95) u128 128),Z2681,Z3877⟩,⟨(R u82 Z1000 82),(R u98 Z1949 98),Z2968,Z3959⟩,⟨Z1277,(R u98 Z2161 98),Z3325,Z4055⟩⟩,⟨⟨⟨(R (R Z295 u66 66) u69 69),Z4159,(R (R Z295 u66 66) u69 69),(R (R Z295 u66 66) u69 69)⟩,(R (R Z1495 u95 95) u125 125),(R Z2456 u44 44),Z3762⟩,⟨Z793,Z1746,(R u56 Z2755 56),Z3903⟩,⟨Z1076,(R u56 Z2014 56),Z3004,Z3998⟩,⟨(R u82 Z1325 82),(R u108 Z2259 108),Z3493,Z4073⟩⟩,⟨⟨(R u1 Z426 1),Z1527,(R u34 (R u18 Z2551 18) 34),Z3808⟩,⟨(R u82 Z902 82),(R u108 (R u98 Z1827 98) 108),(R u127 (R u119 Z2849 119) 127),(R Z3922 u23 23)⟩,⟨Z1156,Z2064,Z3177,(R Z4018 u23 23)⟩,⟨(R (R Z1389 u95 95) u123 123),(R u77 Z2309 77),Z3579,Z4103⟩⟩,⟨⟨Z532,(R u63 Z1557 63),(R u119 Z2627 119),Z3847⟩,⟨Z952,(R (R Z1900 u69 69) u97 97),Z2922,Z3941⟩,⟨Z1222,Z2109,(R u63 Z3236 63),Z4036⟩,⟨Z1412,Z2344,Z3633,Z4121⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),Z4126,(R u1 Z14 1),(R u1 Z14 1)⟩,Z1424,Z2356,Z3661⟩,⟨(R u108 Z607 108),Z1617,(R Z2644 u123 123),Z3859⟩,⟨Z966,(R u34 Z1916 34),Z2946,Z3946⟩,⟨Z1239,(R u34 Z2122 34),(R u63 Z3267 63),Z4042⟩⟩,⟨⟨⟨Z146,Z4144,Z146,Z146⟩,Z1444,Z2378,Z3735⟩,⟨(R u77 Z703 77),(R u34 (R u1 Z1666 1) 34),Z2706,Z3882⟩,⟨Z1021,(R (R Z1982 u7 7) u55 55),Z2978,Z3984⟩,⟨Z1288,(R (R Z2195 u44 44) u59 59),Z3339,Z4060⟩⟩,⟨⟨⟨(R u71 Z336 71),Z4167,(R u71 Z336 71),(R u71 Z336 71)⟩,Z1504,(R (R (R Z2485 u80 80) u111 111) u128 128),Z3773⟩,⟨(R Z799 u15 15),Z1764,(R u56 Z2768 56),Z3909⟩,⟨(R u18 Z1089 18),(R u56 Z2021 56),Z3017,Z4005⟩,⟨Z1342,(R u108 Z2268 108),Z3503,Z4079⟩⟩,⟨⟨Z460,Z1535,(R u98 (R u82 Z2583 82) 98),Z3828⟩,⟨(R u82 Z910 82),Z1854,(R u56 Z2872 56),Z3928⟩,⟨(R u119 (R u71 Z1171 71) 119),Z2077,(R Z3198 u61 61),(R Z4024 u23 23)⟩,⟨Z1395,Z2331,Z3601,Z4108⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4131,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1428,Z2361,Z3683⟩,⟨(R u79 (R u77 Z647 77) 79),Z1629,(R u56 Z2654 56),Z3863⟩,⟨(R u18 Z972 18),(R u98 Z1932 98),(R (R Z2960 u123 123) u125 125),Z3951⟩,⟨Z1259,(R u108 (R u98 Z2145 98) 108),(R u63 Z3271 63),Z4047⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4150,(R Z190 u66 66),(R Z190 u66 66)⟩,(R Z1469 u61 61),(R u63 Z2388 63),Z3741⟩,⟨Z717,(R u98 Z1735 98),(R (R Z2724 u55 55) u61 61),Z3886⟩,⟨Z1043,(R u71 Z1988 71),Z2991,Z3988⟩,⟨(R u18 Z1299 18),(R u108 Z2252 108),Z3424,Z4065⟩⟩,⟨⟨(R u71 (R Z349 u69 69) 71),Z1513,Z2512,Z3787⟩,⟨(R u18 (R u1 Z840 1) 18),Z1789,Z2788,Z3913⟩,⟨(R u82 Z1109 82),(R u56 Z2031 56),(R Z3093 u59 59),Z4011⟩,⟨Z1347,Z2276,Z3521,Z4087⟩⟩,⟨⟨Z486,Z1540,Z2597,Z3832⟩,⟨Z917,Z1867,(R u56 (R Z2880 u55 55) 56),Z3932⟩,⟨(R u56 Z1198 56),Z2089,Z3222,(R Z4028 u23 23)⟩,⟨Z1400,Z2336,Z3614,Z4113⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4135,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1433,Z2368,Z3703⟩,⟨(R u77 Z654 77),Z1643,(R u56 Z2665 56),Z3874⟩,⟨(R u18 Z985 18),(R u98 Z1943 98),(R (R Z2964 u123 123) u125 125),Z3955⟩,⟨Z1268,(R u108 (R u98 Z2157 98) 108),Z3317,Z4051⟩⟩,⟨⟨⟨Z287,Z4155,Z287,Z287⟩,Z1478,(R u63 Z2399 63),Z3759⟩,⟨Z790,(R u98 Z1740 98),(R u119 Z2739 119),(R Z3900 u23 23)⟩,⟨Z1058,(R u119 (R u71 Z2003 71) 119),Z2997,Z3995⟩,⟨(R u82 Z1316 82),(R u108 Z2256 108),Z3473,Z4070⟩⟩,⟨⟨(R Z405 u80 80),Z1519,(R Z2538 u97 97),Z3801⟩,⟨(R u82 (R u65 Z866 65) 82),(R u34 Z1802 34),(R u127 (R u119 Z2843 119) 127),Z3918⟩,⟨(R u82 Z1119 82),Z2052,(R u108 Z3113 108),Z4015⟩,⟨(R Z1367 u59 59),(R (R Z2300 u13 13) u61 61),Z3572,Z4097⟩⟩,⟨⟨Z520,Z1546,(R (R Z2619 u55 55) u59 59),Z3839⟩,⟨(R Z940 u23 23),Z1880,Z2912,Z3937⟩,⟨Z1210,Z2102,(R (R Z3227 u125 125) u128 128),(R Z4033 u23 23)⟩,⟨Z1406,Z2341,Z3619,Z4117⟩⟩⟩,⟨⟨⟨⟨(R u65 Z117 65),Z4140,(R u65 Z117 65),(R u65 Z117 65)⟩,Z1439,Z2374,Z3721⟩,⟨(R u77 Z663 77),(R (R (R Z1656 u80 80) u95 95) u128 128),Z2682,Z3878⟩,⟨(R u82 Z1007 82),Z1955,Z2969,Z3960⟩,⟨Z1280,Z2170,Z3327,Z4056⟩⟩,⟨⟨⟨(R (R Z298 u66 66) u69 69),Z4160,(R (R Z298 u66 66) u69 69),(R (R Z298 u66 66) u69 69)⟩,Z1500,(R Z2458 u44 44),Z3763⟩,⟨Z794,Z1751,(R u56 Z2756 56),Z3904⟩,⟨(R u18 Z1077 18),Z2016,Z3012,Z3999⟩,⟨(R u82 Z1329 82),(R u108 Z2261 108),Z3495,Z4074⟩⟩,⟨⟨(R u77 (R u65 Z437 65) 77),Z1528,(R u34 (R u18 Z2557 18) 34),Z3810⟩,⟨(R u82 Z903 82),(R u108 (R u98 Z1836 98) 108),(R u127 (R u119 Z2850 119) 127),Z3923⟩,⟨(R u71 Z1161 71),Z2065,Z3194,(R Z4019 u23 23)⟩,⟨(R (R (R Z1390 u75 75) u95 95) u123 123),(R u77 Z2320 77),Z3589,Z4104⟩⟩,⟨⟨(R Z533 u15 15),(R u63 Z1560 63),(R u119 Z2632 119),Z3848⟩,⟨Z960,(R (R Z1901 u69 69) u97 97),(R (R Z2933 u59 59) u61 61),Z3942⟩,⟨Z1225,(R Z2112 u97 97),(R u63 Z3246 63),Z4038⟩,⟨Z1413,Z2345,Z3635,Z4122⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4127,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1425,Z2357,Z3671⟩,⟨(R u108 Z611 108),Z1620,Z2647,Z3860⟩,⟨Z969,(R u34 Z1917 34),Z2948,Z3947⟩,⟨Z1241,(R u34 Z2125 34),(R u63 Z3268 63),Z4043⟩⟩,⟨⟨⟨Z158,Z4147,Z158,Z158⟩,Z1446,Z2379,Z3737⟩,⟨(R u77 Z704 77),(R u34 (R u1 Z1668 1) 34),Z2710,Z3883⟩,⟨Z1023,(R (R Z1983 u7 7) u55 55),Z2981,Z3985⟩,⟨(R u18 Z1290 18),(R Z2196 u59 59),Z3341,Z4062⟩⟩,⟨⟨(R u79 (R u71 Z343 71) 79),Z1507,Z2488,Z3774⟩,⟨(R u18 (R u1 Z833 1) 18),Z1765,(R u56 Z2769 56),Z3910⟩,⟨(R u18 Z1094 18),(R u56 Z2025 56),Z3071,Z4006⟩,⟨Z1343,(R u108 Z2270 108),Z3505,Z4081⟩⟩,⟨⟨Z469,Z1536,(R u98 (R u82 Z2586 82) 98),Z3829⟩,⟨(R u82 Z912 82),Z1855,(R u56 Z2873 56),Z3929⟩,⟨(R u119 (R u71 Z1174 71) 119),Z2080,(R Z3199 u61 61),(R Z4025 u23 23)⟩,⟨Z1397,Z2332,Z3608,Z4109⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4132,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1429,Z2363,Z3684⟩,⟨(R u79 (R u77 Z648 77) 79),Z1630,Z2655,Z3866⟩,⟨(R u18 Z974 18),(R u98 Z1936 98),(R (R Z2961 u123 123) u125 125),Z3952⟩,⟨Z1262,(R u98 Z2148 98),(R u63 (R u56 Z3272 56) 63),Z4048⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4151,(R Z191 u66 66),(R Z191 u66 66)⟩,(R (R Z1470 u13 13) u61 61),(R u63 Z2390 63),Z3745⟩,⟨(R Z723 u80 80),(R u98 Z1736 98),(R (R Z2726 u55 55) u61 61),Z3895⟩,⟨(R Z1044 u23 23),(R u71 Z1991 71),Z2992,Z3991⟩,⟨(R u18 Z1303 18),(R u108 Z2253 108),Z3434,Z4067⟩⟩,⟨⟨(R Z378 u7 7),Z1514,Z2513,Z3789⟩,⟨(R u82 (R u65 Z859 65) 82),Z1792,Z2789,Z3915⟩,⟨(R u82 Z1113 82),Z2039,(R (R Z3094 u44 44) u59 59),Z4012⟩,⟨Z1355,Z2281,Z3553,Z4088⟩⟩,⟨⟨(R Z509 u66 66),Z1541,Z2610,Z3833⟩,⟨Z926,Z1868,(R u56 (R Z2881 u55 55) 56),Z3933⟩,⟨Z1199,Z2091,(R (R Z3224 u125 125) u128 128),(R Z4029 u23 23)⟩,⟨Z1401,Z2337,Z3615,Z4114⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4136,(R u1 Z103 1),(R u1 Z103 1)⟩,Z1436,Z2369,Z3716⟩,⟨(R u79 (R u77 Z656 77) 79),(R (R Z1653 u80 80) u95 95),(R u56 Z2666 56),Z3875⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),Z2965,Z3956⟩,⟨Z1273,(R u108 (R u98 Z2158 98) 108),Z3318,Z4053⟩⟩,⟨⟨⟨Z288,Z4156,Z288,Z288⟩,(R u77 Z1479 77),Z2435,Z3760⟩,⟨Z791,(R u98 Z1742 98),(R Z2751 u125 125),Z3901⟩,⟨(R Z1070 u69 69),Z2011,Z2998,Z3996⟩,⟨(R u82 Z1319 82),(R u108 Z2257 108),Z3488,Z4071⟩⟩,⟨⟨(R u1 Z420 1),Z1520,(R Z2539 u97 97),Z3803⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1803 34),(R u127 (R u119 Z2846 119) 127),Z3920⟩,⟨(R u82 Z1120 82),Z2055,(R u108 Z3117 108),Z4016⟩,⟨Z1369,(R (R Z2302 u13 13) u61 61),Z3574,Z4099⟩⟩,⟨⟨Z521,Z1547,(R (R Z2620 u55 55) u59 59),Z3840⟩,⟨Z948,Z1886,Z2920,Z3938⟩,⟨Z1213,Z2103,(R Z3229 u128 128),Z4034⟩,⟨Z1407,Z2342,Z3620,Z4118⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4141,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1440,Z2375,Z3722⟩,⟨(R u77 (R Z669 u69 69) 77),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z2696 u120 120),Z3879⟩,⟨(R u82 Z1008 82),Z1958,Z2971,(R Z3981 u23 23)⟩,⟨Z1282,Z2183,Z3328,Z4057⟩⟩,⟨⟨⟨(R u79 (R u71 Z331 71) 79),Z4161,(R u79 (R u71 Z331 71) 79),(R u79 (R u71 Z331 71) 79)⟩,Z1501,Z2459,Z3764⟩,⟨Z795,Z1752,(R u56 Z2757 56),Z3906⟩,⟨(R u18 Z1081 18),(R u56 Z2017 56),Z3013,Z4000⟩,⟨(R u82 Z1331 82),(R u108 Z2262 108),Z3496,Z4076⟩⟩,⟨⟨(R u77 (R u65 Z449 65) 77),Z1529,(R u34 (R u18 Z2560 18) 34),Z3823⟩,⟨(R u82 Z906 82),(R u108 (R u98 Z1839 98) 108),(R u127 (R u119 Z2852 119) 127),Z3924⟩,⟨(R u119 Z1162 119),Z2070,Z3195,(R Z4020 u23 23)⟩,⟨(R (R (R Z1392 u75 75) u95 95) u123 123),(R (R Z2323 u111 111) u125 125),Z3591,Z4105⟩⟩,⟨⟨Z565,(R u63 Z1566 63),(R u119 Z2633 119),Z3849⟩,⟨Z961,Z1905,(R (R Z2934 u59 59) u61 61),(R Z3943 u23 23)⟩,⟨(R Z1231 u120 120),(R Z2114 u97 97),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4039⟩,⟨Z1414,Z2348,Z3637,Z4123⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4128,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1426,Z2358,Z3680⟩,⟨(R (R Z612 u75 75) u80 80),Z1623,(R u56 Z2652 56),Z3861⟩,⟨Z970,(R u34 Z1922 34),Z2958,Z3949⟩,⟨Z1248,(R u34 Z2134 34),(R u63 (R u56 Z3269 56) 63),Z4044⟩⟩,⟨⟨⟨Z159,Z4148,Z159,Z159⟩,Z1447,Z2380,Z3738⟩,⟨(R u77 Z705 77),(R u34 (R u1 Z1669 1) 34),(R (R Z2721 u55 55) u61 61),Z3884⟩,⟨Z1031,(R (R Z1984 u7 7) u55 55),Z2989,Z3986⟩,⟨(R u18 Z1293 18),(R (R (R Z2222 u75 75) u111 111) u123 123),Z3392,Z4063⟩⟩,⟨⟨(R u79 (R u71 Z344 71) 79),Z1509,Z2499,Z3784⟩,⟨(R u18 (R u1 Z836 1) 18),Z1766,Z2778,Z3911⟩,⟨(R u82 Z1103 82),(R u56 Z2028 56),Z3086,Z4007⟩,⟨Z1344,(R u108 Z2273 108),Z3506,Z4083⟩⟩,⟨⟨Z471,Z1538,(R u98 (R u82 Z2587 82) 98),Z3830⟩,⟨(R u82 Z914 82),Z1860,(R u56 Z2875 56),Z3930⟩,⟨Z1182,Z2083,(R Z3200 u61 61),(R Z4026 u23 23)⟩,⟨Z1398,Z2333,Z3611,Z4111⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),Z4133,(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97),(R (R (R (R u65 Z34 65) u66 66) u69 69) u97 97)⟩,Z1430,Z2365,Z3686⟩,⟨(R u77 Z650 77),Z1631,Z2656,Z3868⟩,⟨(R u18 Z981 18),(R u98 Z1937 98),(R Z2962 u123 123),Z3953⟩,⟨Z1264,(R u98 Z2151 98),(R u63 (R u56 Z3273 56) 63),Z4049⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4152,(R u1 Z213 1),(R u1 Z213 1)⟩,(R (R Z1471 u13 13) u61 61),(R u63 Z2394 63),Z3756⟩,⟨Z788,(R u98 Z1737 98),(R u119 Z2727 119),Z3896⟩,⟨(R Z1046 u23 23),(R u119 (R u71 Z1994 71) 119),Z2994,Z3993⟩,⟨(R u18 Z1306 18),(R u108 Z2254 108),Z3439,Z4068⟩⟩,⟨⟨(R u71 Z385 71),Z1515,Z2525,Z3791⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1795 u97 97),Z2799,Z3916⟩,⟨(R u82 Z1114 82),Z2042,(R (R Z3096 u44 44) u59 59),Z4013⟩,⟨(R Z1363 u59 59),(R Z2297 u61 61),Z3559,Z4091⟩⟩,⟨⟨(R Z510 u66 66),Z1542,(R (R Z2615 u55 55) u59 59),Z3835⟩,⟨Z937,Z1872,(R u56 (R Z2883 u55 55) 56),Z3934⟩,⟨(R u56 Z1200 56),Z2093,(R (R Z3225 u125 125) u128 128),(R Z4031 u23 23)⟩,⟨Z1403,Z2338,Z3616,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u1 Z104 1),Z4138,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1437,Z2370,Z3718⟩,⟨(R u79 (R u77 Z657 77) 79),(R (R Z1654 u95 95) u128 128),Z2671,Z3876⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),Z2966,Z3958⟩,⟨Z1274,(R u98 Z2160 98),Z3319,Z4054⟩⟩,⟨⟨⟨Z293,Z4157,Z293,Z293⟩,(R u77 Z1490 77),Z2450,Z3761⟩,⟨Z792,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2753,Z3902⟩,⟨(R Z1072 u69 69),Z2013,Z3003,Z3997⟩,⟨(R u82 Z1323 82),(R u108 Z2258 108),Z3489,Z4072⟩⟩,⟨⟨(R u1 Z421 1),Z1521,Z2541,Z3806⟩,⟨(R u82 Z901 82),(R u34 Z1811 34),(R u127 (R u119 Z2847 119) 127),Z3921⟩,⟨Z1126,(R Z2060 u120 120),(R (R Z3119 u123 123) u128 128),(R Z4017 u23 23)⟩,⟨(R (R Z1388 u75 75) u95 95),Z2307,Z3575,Z4101⟩⟩,⟨⟨Z522,Z1551,(R u119 Z2621 119),Z3842⟩,⟨Z951,Z1892,Z2921,Z3939⟩,⟨Z1216,Z2106,(R u63 Z3235 63),Z4035⟩,⟨Z1410,Z2343,Z3632,Z4119⟩⟩⟩,⟨⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4142,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1441,Z2376,Z3724⟩,⟨Z671,(R (R Z1658 u80 80) u128 128),(R Z2699 u120 120),Z3880⟩,⟨(R u82 Z1009 82),Z1959,Z2972,(R Z3982 u23 23)⟩,⟨Z1285,(R (R Z2191 u44 44) u59 59),Z3333,Z4058⟩⟩,⟨⟨⟨(R u79 (R u71 Z334 71) 79),Z4165,(R u79 (R u71 Z334 71) 79),(R u79 (R u71 Z334 71) 79)⟩,Z1502,(R Z2460 u44 44),Z3765⟩,⟨Z796,Z1754,Z2762,Z3907⟩,⟨(R u18 Z1083 18),(R u56 Z2019 56),Z3015,Z4002⟩,⟨(R u82 Z1332 82),(R u108 Z2266 108),Z3498,Z4077⟩⟩,⟨⟨(R u77 (R u65 Z450 65) 77),Z1530,(R u34 (R u18 Z2561 18) 34),Z3826⟩,⟨(R u82 Z907 82),(R u108 (R u98 Z1840 98) 108),(R (R u119 Z2855 119) u120 120),Z3925⟩,⟨(R u119 (R u71 Z1165 71) 119),Z2074,Z3196,(R Z4022 u23 23)⟩,⟨(R (R (R Z1393 u75 75) u95 95) u123 123),Z2329,Z3593,Z4106⟩⟩,⟨⟨(R Z588 u44 44),(R (R Z1574 u15 15) u23 23),Z2636,Z3854⟩,⟨Z963,(R u34 Z1906 34),(R (R Z2935 u59 59) u61 61),Z3944⟩,⟨Z1235,(R Z2115 u97 97),(R u63 Z3265 63),Z4040⟩,⟨Z1421,Z2349,Z3639,Z4124⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
