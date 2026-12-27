import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1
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
private def s2084689 : Store4 := (node (node (node (node (node (node (lf 155659) (lf 12483674158) (lf 155659) (lf 155659)) (lf 1482925) (lf 14027432077) (lf 9298276040563618513076)) (node (node (lf 43433863553039) (lf 16242032718) (lf 43433863553039) (lf 43433863553039)) (lf 96768768688294) (lf 14295916693) (lf 3309863)) (node (lf 954862087250813074) (lf 101717107957911) (lf 123709890928797) (lf 3457383)) (node (lf 102815008792731) (lf 1876169) (lf 136904835915977) (lf 136349643374616))) (node (node (node (lf 10134560903) (lf 113261912113206) (lf 10134560903) (lf 10134560903)) (lf 1035927981531652258) (lf 1712209) (lf 136905573990584)) (node (node (lf 113811198697611) (lf 136354475212896) (lf 113811198697611) (lf 113811198697611)) (lf 132503030849709) (lf 14564384919) (lf 3522871)) (node (lf 100615582834835) (lf 66524816023605) (lf 1695903) (lf 3539313)) (node (lf 103914654638235) (lf 127007083520135) (lf 1941613) (lf 131951865233436))) (node (node (node (lf 109960827576454) (lf 1876154) (lf 109960827576454) (lf 109960827576454)) (lf 11611234443) (lf 132505178595529) (lf 3293443)) (node (node (lf 97317584773261) (lf 16913399920) (lf 97317584773261) (lf 97317584773261)) (lf 133603213598867) (lf 103972048106303450790821912) (lf 3293509)) (node (lf 7896026202252887867526) (lf 103366643826858) (lf 16309346531) (lf 9663963152)) (node (lf 157232243359758) (lf 14027399367) (lf 1657386792527921232) (lf 126454441230366))) (node (node (node (lf 11476885643) (lf 2064448) (lf 11476885643) (lf 11476885643)) (lf 15906218155) (lf 1728595) (lf 3490073)) (node (lf 12013707411) (lf 16443154611) (lf 8265118743802991411352) (lf 3211609)) (node (lf 101715631349897) (lf 851282596235411612) (lf 128108608643271) (lf 85772107743256)) (node (lf 123705863905425) (lf 13893197963) (lf 134156727894226) (lf 13825761358)))) (node (node (node (node (lf 1204359) (lf 117659421818926) (lf 1204359) (lf 1204359)) (lf 1368103) (lf 1695823) (lf 2039929)) (node (node (lf 25840603750407) (lf 14362124374) (lf 25840603750407) (lf 25840603750407)) (lf 1450033) (lf 16443482325) (lf 3309867)) (node (lf 47830836387863) (lf 101167352135830) (lf 139103053717661) (lf 3309929)) (node (lf 102815008776331) (lf 125358554317000) (lf 1080992019110461640) (lf 10940022812))) (node (node (node (lf 11208351879) (lf 15369420854) (lf 11208351879) (lf 11208351879)) (lf 3825541159) (lf 62127843434569) (lf 139104664395965)) (node (node (lf 7600770206283894702214) (lf 1982565) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 131953275027628) (lf 1777753) (lf 3309885)) (node (lf 118208171548823) (lf 94300641405253634983526424) (lf 1585320401323098192) (lf 3375481)) (node (lf 121506572230797) (lf 1035941177416278150) (lf 16175177901) (lf 10603487262))) (node (node (node (lf 2885787659) (lf 16644522104) (lf 2885787659) (lf 2885787659)) (lf 12550758539) (lf 132505178595473) (lf 3482023)) (node (lf 114909770817673) (lf 1482805) (lf 136904298930391) (lf 3342663)) (node (lf 48929945346057) (lf 102816283967642) (lf 893029) (lf 12483428368)) (node (lf 10805829783) (lf 14564335817) (lf 132507057856721) (lf 16912728094))) (node (node (node (lf 1155085) (lf 827459) (lf 1155085) (lf 1155085)) (lf 12684992653) (lf 133604958691475) (lf 3359007)) (node (lf 14161207443) (lf 12685058197) (lf 761883) (lf 3318163)) (node (lf 7969822190145161576596) (lf 175926223011896) (lf 127558852821158) (lf 100065759117336)) (node (lf 319523) (lf 6241787981) (lf 2007157) (lf 1876131)))) (node (node (node (node (lf 1335443) (lf 126455514972206) (lf 1335443) (lf 1335443)) (lf 56628540203047) (lf 1504246261309030414) (lf 1693419988130136120)) (node (node (lf 96216999387275) (lf 16242098262) (lf 96216999387275) (lf 96216999387275)) (lf 35737416622097) (lf 1761367) (lf 3506479)) (node (lf 47830836371475) (lf 35737953558581) (lf 1135030266232471708) (lf 3309933)) (node (lf 837755303000948874) (lf 56630687948871) (lf 15906660523) (lf 10469507100))) (node (node (node (lf 13356032135) (lf 136351656640566) (lf 13356032135) (lf 13356032135)) (lf 7046897705) (lf 62128917192781) (lf 139104597278908)) (node (node (lf 10035389090457605750796) (lf 2064485) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 102816619602099) (lf 53332287348809) (lf 3473729)) (node (lf 100615985488019) (lf 136901614280857) (lf 15101305049) (lf 3539321)) (node (lf 8117288054694580748428) (lf 5436416071) (lf 139104396091597) (lf 12483543070))) (node (node (node (lf 5033517067) (lf 14362001472) (lf 5033517067) (lf 5033517067)) (lf 4094042157) (lf 132506252353737) (lf 3326217)) (node (lf 7674638256168252850316) (lf 4094107701) (lf 136903762043033) (lf 3490127)) (node (lf 101715094462613) (lf 1423171020843745308) (lf 1941733) (lf 117657408552976)) (node (lf 720663361889681550) (lf 14564270217) (lf 132506990739664) (lf 12215148598))) (node (node (node (lf 95118293082253) (lf 16643981379) (lf 95118293082253) (lf 95118293082253)) (lf 1433647) (lf 1744981) (lf 3490079)) (node (lf 7748434236364146507923) (lf 1499191) (lf 1558296054108602394) (lf 3490145)) (node (lf 1269787) (lf 614467) (lf 66528037642343) (lf 113259898847256)) (node (lf 1368227) (lf 6241755149) (lf 136905641320629) (lf 16107462768)))) (node (node (node (node (lf 1543626759) (lf 16912859182) (lf 1543626759) (lf 1543626759)) (lf 127005875364007) (lf 14027448463) (lf 136905641107641)) (node (node (lf 113809185431687) (lf 15369764960) (lf 113809185431687) (lf 113809185431687)) (lf 35737416572945) (lf 1540278906820018198) (lf 3359031)) (node (lf 47832447049751) (lf 66524816023607) (lf 1843407) (lf 3441009)) (node (lf 10478164980977407000588) (lf 127007486189767) (lf 15839543466) (lf 123155772080156))) (node (node (node (lf 84122371432583) (lf 13825949774) (lf 84122371432583) (lf 84122371432583)) (lf 102816082665643) (lf 62128917192721) (lf 3187075)) (node (node (lf 88520417992841) (lf 136354877866086) (lf 88520417992841) (lf 88520417992841)) (lf 133602810945683) (lf 66526426882073) (lf 3178821)) (node (lf 118209782145159) (lf 103916399648939) (lf 15101206689) (lf 3383707)) (node (lf 8117414157133615890572) (lf 7047094345) (lf 9298240007367613317292) (lf 117658348077086))) (node (node (node (lf 13624254603) (lf 15435874368) (lf 13624254603) (lf 13624254603)) (lf 7315234829) (lf 8855446076609906966728) (lf 3293461)) (node (lf 1812127763) (lf 7852171285) (lf 136904298930377) (lf 3424599)) (node (lf 101715094462601) (lf 139100906021037) (lf 1612345848116297798) (lf 131951059927056)) (node (lf 123705863954577) (lf 5302231115) (lf 134706483716307) (lf 1335360))) (node (node (node (lf 918828892453707914) (lf 13825253454) (lf 918828892453707914) (lf 918828892453707914)) (lf 1360113478899417102) (lf 7852433429) (lf 3227941)) (node (lf 99516071190675) (lf 1396146674501828630) (lf 6510321693) (lf 3309923)) (node (lf 2080595987) (lf 696397) (lf 108807456308923179341512744) (lf 15369175064)) (node (lf 368681) (lf 15906480331) (lf 139104933028053) (lf 16644333688))))) (node (node (node (node (node (lf 548875) (lf 11677466670) (lf 548875) (lf 548875)) (lf 1876141) (lf 15906611405) (lf 9150688575524852891828)) (node (node (lf 25840603750411) (lf 136353267253326) (lf 25840603750411) (lf 25840603750411)) (lf 96768768688270) (lf 14832836821) (lf 3326247)) (node (lf 954862087519248530) (lf 101717107859607) (lf 139103322218701) (lf 3506535)) (node (lf 102814874558611) (lf 1745101) (lf 136905372803273) (lf 16912678936))) (node (node (node (lf 11208302727) (lf 117659958689846) (lf 11208302727) (lf 11208302727)) (lf 1035923583015338118) (lf 53331750412365) (lf 136904768684216)) (node (node (lf 96217938911367) (lf 16913268832) (lf 96217938911367) (lf 96217938911367)) (lf 132503030849681) (lf 14430134471) (lf 3211577)) (node (lf 118207768879251) (lf 35737953443865) (lf 123159665295518) (lf 3309941)) (node (lf 121506840682651) (lf 127007486173319) (lf 1639370194458083372) (lf 16241623068))) (node (node (node (lf 109961364447366) (lf 15436562534) (lf 109961364447366) (lf 109961364447366)) (lf 102816082649227) (lf 114912858284177) (lf 3326211)) (node (node (lf 114909770817677) (lf 16644980856) (lf 114909770817677) (lf 114909770817677)) (lf 6863008549520194945170) (lf 103972048137830297449857048) (lf 3342661)) (node (lf 7896026205551489900678) (lf 103366643826842) (lf 1089997568963535010) (lf 10939924496)) (node (lf 157232243326990) (lf 14564270279) (lf 1657386792527921200) (lf 131951999451166))) (node (node (node (lf 13624369291) (lf 13825065027) (lf 13624369291) (lf 13624369291)) (lf 12685025453) (lf 5839167571) (lf 3522841)) (node (lf 14161191059) (lf 12685090997) (lf 761939) (lf 3277145)) (node (lf 119309428072601) (lf 1135011022027194524) (lf 128108608643239) (lf 86871619387416)) (node (lf 1008894837821505688) (lf 113263389532298) (lf 134156727894194) (lf 14362001443)))) (node (node (node (node (lf 1335431) (lf 123156980039726) (lf 1335431) (lf 1335431)) (lf 30239724216359) (lf 43435743043599) (lf 66527500640313)) (node (node (lf 43432789794823) (lf 15369683030) (lf 43432789794823) (lf 43432789794823)) (lf 35737416622125) (lf 14832803989) (lf 3359023)) (node (lf 47830433718279) (lf 101167352037526) (lf 139103053652125) (lf 3342697)) (node (lf 711654513434574986) (lf 1630279) (lf 1117020816129425608) (lf 95667980976156))) (node (node (node (lf 13355835527) (lf 126456051843126) (lf 13355835527) (lf 13355835527)) (lf 3825606697) (lf 62128917192783) (lf 139104127525053)) (node (node (lf 7600842271574581174410) (lf 1982693) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 131953275011216) (lf 53332287348821) (lf 3350935)) (node (lf 100615582834823) (lf 101717107974297) (lf 193520556802136) (lf 3424633)) (node (lf 121508719730843) (lf 1035945575462789254) (lf 16980484301) (lf 10940039198))) (node (node (node (lf 1812062219) (lf 2064570) (lf 1812062219) (lf 1812062219)) (lf 6862972516324592599178) (lf 132506252353741) (lf 3514795)) (node (lf 6493974569610265067656) (lf 3825639475) (lf 123709622509721) (lf 3359055)) (node (lf 10330573028832560988180) (lf 1548349) (lf 958565) (lf 9664200720)) (node (lf 10805829775) (lf 15638077641) (lf 132507057856689) (lf 11677319203))) (node (node (node (lf 86321394720907) (lf 15435874371) (lf 86321394720907) (lf 86321394720907)) (lf 15906349229) (lf 133605092909203) (lf 3408159)) (node (lf 12013756563) (lf 16443220149) (lf 680011) (lf 3375457)) (node (lf 7969822186296669536392) (lf 175926223011888) (lf 127558852591782) (lf 12483493912)) (node (lf 352291) (lf 7315529805) (lf 1675403389523623988) (lf 15435874339)))) (node (node (node (node (lf 89070240874630) (lf 131953073193006) (lf 89070240874630) (lf 89070240874630)) (lf 88858040197222780681601030) (lf 1504245711217672206) (lf 1693419987324829752)) (node (node (lf 113809185431691) (lf 136353804124246) (lf 113809185431691) (lf 113809185431691)) (lf 62126769446959) (lf 1540279456911474758) (lf 3522863)) (node (lf 47832446984211) (lf 66524279136309) (lf 1135030266232406172) (lf 3342701)) (node (lf 837756402512576650) (lf 56630687883271) (lf 15906463915) (lf 10469531676))) (node (node (node (lf 7305658333200028598407) (lf 16912924726) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 7046766601) (lf 53331750395921) (lf 139104060407996)) (node (node (lf 10035389090457605750792) (lf 2064613) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 133602945179827) (lf 66526963769431) (lf 3506497)) (node (lf 118209782145171) (lf 101717040857240) (lf 15101305041) (lf 3187075)) (node (lf 8117414157133615939732) (lf 5973286983) (lf 139104396091565) (lf 10603724830))) (node (node (node (lf 9597722763) (lf 15033172032) (lf 9597722763) (lf 9597722763)) (lf 7315267629) (lf 123709085524113) (lf 3457297)) (node (lf 7674638256168252850312) (lf 3825639445) (lf 136904298930389) (lf 3539279)) (node (lf 88520954929289) (lf 103916399665309) (lf 2007269) (lf 123154966773776)) (node (lf 88521357631641) (lf 15638012041) (lf 132506990739632) (lf 1523747))) (node (node (node (lf 112710479126669) (lf 2064451) (lf 112710479126669) (lf 112710479126669)) (lf 26941189316623) (lf 5704933397) (lf 3522847)) (node (lf 1220629) (lf 31339772796967) (lf 1810525) (lf 3514795)) (node (lf 17044376608787) (lf 680003) (lf 62129454243913) (lf 117657945423896)) (node (lf 1400995) (lf 7315496973) (lf 139104664576213) (lf 1982499)))) (node (node (node (node (lf 2617368583) (lf 12483739702) (lf 2617368583) (lf 2617368583)) (lf 127005338427527) (lf 13893198023) (lf 136904835801273)) (node (node (lf 96217938927759) (lf 126458870415456) (lf 96217938927759) (lf 96217938927759)) (lf 62126769446953) (lf 14564384979) (lf 3424567)) (node (lf 47832446984199) (lf 66524279136297) (lf 1843359) (lf 3457393)) (node (lf 10478164998020038606868) (lf 113812943986823) (lf 15839346858) (lf 10469810204))) (node (node (node (lf 110511187370119) (lf 14362820694) (lf 110511187370119) (lf 110511187370119)) (lf 11745468587) (lf 101553310987325458780586000) (lf 3195139)) (node (node (lf 114908697059465) (lf 16913317990) (lf 114908697059465) (lf 114908697059465)) (lf 102816619585683) (lf 66526963769429) (lf 3195205)) (node (lf 6715326495144419672198) (lf 103916399648923) (lf 1013430876934635680) (lf 83572547584016)) (node (lf 1302559) (lf 5436416009) (lf 1974385) (lf 123155906297886))) (node (node (node (lf 10403045515) (lf 16107044928) (lf 10403045515) (lf 10403045515)) (lf 11879686315) (lf 8265082710607389065360) (lf 3211543)) (node (lf 3422773267) (lf 12416622771) (lf 123709622395033) (lf 3473751)) (node (lf 101715631349909) (lf 139100906021021) (lf 1612345848116297766) (lf 16241524752)) (node (lf 88521223381137) (lf 5302214667) (lf 134706483716275) (lf 548899))) (node (node (node (lf 1171471) (lf 15369617486) (lf 1171471) (lf 1171471)) (lf 1360113478899384334) (lf 14564368595) (lf 3260709)) (node (lf 99516339658901) (lf 1396146674501730326) (lf 53332555767837) (lf 3342691)) (node (lf 2080595979) (lf 11953940565911115726914) (lf 108807751488355205353373736) (lf 126454038577176)) (node (lf 10773348927599370633250) (lf 13758980237) (lf 139104933028021) (lf 2064419))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 11677491246) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1876149) (lf 14832738445) (lf 9298262528114529304756)) (node (node (lf 43432789794827) (lf 16913121358) (lf 43432789794827) (lf 43432789794827)) (lf 96768768655502) (lf 16443449557) (lf 3162411)) (node (lf 1237015) (lf 100617327796375) (lf 123709890863261) (lf 3539303)) (node (lf 102814874558603) (lf 1876173) (lf 9150666052579048063176) (lf 86871887822876))) (node (node (node (lf 13355786375) (lf 123157516910646) (lf 13355786375) (lf 13355786375)) (lf 1035927981061849222) (lf 62127843434573) (lf 139104664527069)) (node (node (lf 113811198697607) (lf 16107044965) (lf 113811198697607) (lf 113811198697607)) (lf 132503030833297) (lf 14430134423) (lf 3309881)) (node (lf 87421443301511) (lf 66524816023593) (lf 1843297) (lf 3342709)) (node (lf 121506572230805) (lf 127008023044231) (lf 16980517101) (lf 136349911810076))) (node (node (node (lf 1138699) (lf 16107651184) (lf 1138699) (lf 1138699)) (lf 12550791339) (lf 132506252353743) (lf 3350935)) (node (node (lf 114910844559501) (lf 2064626) (lf 114910844559501) (lf 114910844559501)) (lf 8929043885775664726162) (lf 136903762043093) (lf 3211591)) (node (lf 7896026205551422750854) (lf 103366643761306) (lf 827491) (lf 95667175669776)) (node (lf 1288046537603203086) (lf 15638012103) (lf 1657386792527724592) (lf 16241639454))) (node (node (node (lf 13624500363) (lf 14362001475) (lf 13624500363) (lf 13624500363)) (lf 11879686285) (lf 5839151123) (lf 3375389)) (node (lf 10403111059) (lf 12416622741) (lf 6241804315) (lf 3359067)) (node (lf 6789122479188201341064) (lf 35738222010417) (lf 128108608413863) (lf 10939990040)) (node (lf 1008894837821505680) (lf 1679437) (lf 134156727763122) (lf 14362632278)))) (node (node (node (node (lf 1204363) (lf 11677769774) (lf 1204363) (lf 1204363)) (lf 56628003282983) (lf 1504246261309063238) (lf 1693419988130267224)) (node (node (lf 43433863667727) (lf 126458199326806) (lf 43433863667727) (lf 43433863667727)) (lf 62125695688749) (lf 16443416725) (lf 3440943)) (node (lf 47832447000599) (lf 100617260679318) (lf 1135030266232471756) (lf 3178861)) (node (lf 837756402579759250) (lf 47834058006599) (lf 1117024664621449416) (lf 100066027552796))) (node (node (node (lf 11208417415) (lf 131953610063926) (lf 11208417415) (lf 11208417415)) (lf 7046832169) (lf 53331750412305) (lf 139104597410012)) (node (node (lf 7600842271574581174406) (lf 16643981413) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 1466419) (lf 66526426882133) (lf 3375425)) (node (lf 118207768879239) (lf 136901614297269) (lf 193520556802128) (lf 3449251)) (node (lf 121508719763613) (lf 1035945575865442438) (lf 16980484269) (lf 95668115193886))) (node (node (node (lf 2885804043) (lf 548928) (lf 2885804043) (lf 2885804043)) (lf 1417261) (lf 123709085556881) (lf 3547567)) (node (lf 7674566190327676371080) (lf 4094074931) (lf 136903762043081) (lf 3440975)) (node (lf 10330573028832560988168) (lf 35738221977629) (lf 1876195) (lf 9664225296)) (node (lf 10671579287) (lf 14027399305) (lf 132507057660081) (lf 11678277678))) (node (node (node (lf 95117487743115) (lf 16107044931) (lf 95117487743115) (lf 95117487743115)) (lf 15906218125) (lf 117661972979858) (lf 3440927)) (node (lf 14161240211) (lf 16443154581) (lf 679963) (lf 3440993)) (node (lf 7969822190145161576584) (lf 175926222979120) (lf 127008761233574) (lf 10201071640)) (node (lf 417827) (lf 5436448781) (lf 139104933028083) (lf 15436374118)))) (node (node (node (node (lf 1105927) (lf 16241770542) (lf 1105927) (lf 1105927)) (lf 88859811120682653817520134) (lf 14027448523) (lf 136905641238745)) (node (node (lf 87420906365063) (lf 16913186902) (lf 87420906365063) (lf 87420906365063)) (lf 62125695688721) (lf 1540279456911474710) (lf 3309875)) (node (lf 30238650327047) (lf 35737953558569) (lf 1135028616360984732) (lf 3285391)) (node (lf 1286173) (lf 98531217785703672605851654) (lf 15235375275) (lf 113260167282716))) (node (node (node (lf 1122313) (lf 1523776) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 62128917192777) (lf 1139544861982818492)) (node (node (lf 79724190736521) (lf 131956831289446) (lf 79724190736521) (lf 79724190736521)) (lf 102816485367955) (lf 53332287348761) (lf 3522881)) (node (lf 100615985488007) (lf 136351858475188) (lf 15101304993) (lf 3219847)) (node (lf 8117414157133615939724) (lf 7047028807) (lf 132507057627309) (lf 10603749406))) (node (node (node (lf 10403029131) (lf 827456) (lf 10403029131) (lf 10403029131)) (lf 4094009357) (lf 132505178546321) (lf 3490065)) (node (lf 7674638256168252833928) (lf 7852204085) (lf 123709622493337) (lf 3244369)) (node (lf 101715631349911) (lf 139100906021045) (lf 1892455) (lf 9664503824)) (node (lf 88521357631633) (lf 8560262142083443769480) (lf 132506990543024) (lf 1523875))) (node (node (node (lf 112711552966797) (lf 117661569302606) (lf 112711552966797) (lf 112711552966797)) (lf 11142049619144025096206) (lf 6241853525) (lf 3178789)) (node (lf 10182981059645284720658) (lf 31339772698647) (lf 6510321749) (lf 3539297)) (node (lf 17044376608779) (lf 811075) (lf 66527500755017) (lf 123155503644696)) (node (lf 1466531) (lf 14027432139) (lf 139104664576181) (lf 1982627)))) (node (node (node (node (lf 2617434119) (lf 12214337590) (lf 2617434119) (lf 2617434119)) (lf 127005875298439) (lf 13893197967) (lf 136905574121688)) (node (node (lf 113811198713999) (lf 131956428636256) (lf 113811198713999) (lf 113811198713999)) (lf 62126769446929) (lf 119311441748167) (lf 3473719)) (node (lf 84023517546404981246148614) (lf 66524279136281) (lf 1761487) (lf 3482023)) (node (lf 10478164998020038606860) (lf 127008023060679) (lf 129757540335786) (lf 15369207836))) (node (node (node (lf 110511187435657) (lf 15033909344) (lf 110511187435657) (lf 110511187435657)) (lf 102815948431499) (lf 132505178595533) (lf 3227907)) (node (node (lf 114909770817679) (lf 16242311280) (lf 114909770817679) (lf 114909770817679)) (lf 133603213631667) (lf 66526963769417) (lf 3227973)) (node (lf 7895918115861830975622) (lf 103916399583387) (lf 1859683) (lf 85771570872336)) (node (lf 1288046537603203086) (lf 5973286921) (lf 62129722499121) (lf 10604027934))) (node (node (node (lf 11476787339) (lf 1982528) (lf 11476787339) (lf 11476787339)) (lf 12684992683) (lf 8855378520966094717072) (lf 3375385)) (node (lf 10134659219) (lf 12685058227) (lf 136904298930329) (lf 3490135)) (node (lf 119307817394325) (lf 139100905971869) (lf 1612345848116068390) (lf 136349106503696)) (node (lf 123705863938201) (lf 13893214411) (lf 134706483585203) (lf 1335363))) (node (node (node (lf 25840603766799) (lf 126457662455886) (lf 25840603766799) (lf 25840603766799)) (lf 1360112928808026126) (lf 14832804051) (lf 3309861)) (node (lf 117108525703317) (lf 1396146124410372118) (lf 53332555702301) (lf 3359079)) (node (lf 87421711769747) (lf 1679561) (lf 136905372803303) (lf 131951596797976)) (node (lf 1417379) (lf 14832771277) (lf 136905641074869) (lf 2064547))))) (node (node (node (node (node (lf 1138823) (lf 113261375242286) (lf 1138823) (lf 1138823)) (lf 125356406571170) (lf 15906480269) (lf 9298276040562678857908)) (node (node (lf 43433863536651) (lf 123159664394326) (lf 43433863536651) (lf 43433863536651)) (lf 96218677297294) (lf 14564368533) (lf 3244331)) (node (lf 30238650343447) (lf 101167352135846) (lf 139103322218653) (lf 3211625)) (node (lf 102815008776339) (lf 1876181) (lf 1117024664621465828) (lf 10469269532))) (node (node (node (lf 10134610055) (lf 12214640694) (lf 10134610055) (lf 10134610055)) (lf 3288670247) (lf 53331750412361) (lf 139104664527037)) (node (node (lf 113811198828687) (lf 16108003440) (lf 113811198828687) (lf 113811198828687)) (lf 97318457409680) (lf 972895731106496662) (lf 3277117)) (node (lf 100615985504407) (lf 66524816023577) (lf 53332555800657) (lf 3252619)) (node (lf 103914386186381) (lf 963883583378350214) (lf 16175177933) (lf 16912711708))) (node (node (node (lf 1812045835) (lf 1982650) (lf 1812045835) (lf 1812045835)) (lf 11745452171) (lf 123709085573265) (lf 3449251)) (node (node (lf 97317584773257) (lf 16913465464) (lf 97317584773257) (lf 97317584773257)) (lf 8929061900174174208146) (lf 119311441764505) (lf 3227975)) (node (lf 1253401) (lf 846779546229620890) (lf 860261) (lf 100065222246416)) (node (lf 10805829787) (lf 13490512009) (lf 1657386792259289136) (lf 136350046027806))) (node (node (node (lf 7453250302387237781643) (lf 15033172035) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 15906250925) (lf 133605092925651) (lf 3391773)) (node (lf 12013723795) (lf 16443187381) (lf 761931) (lf 3539291)) (node (lf 7969714099905612644488) (lf 1441187618913452080) (lf 127558852821190) (lf 95667712540696)) (node (lf 1008894837821472912) (lf 6241755211) (lf 133605831098546) (lf 15033720928)))) (node (node (node (node (lf 1335435) (lf 15369355310) (lf 1335435) (lf 1335435)) (lf 30239724199943) (lf 1504246261309063182) (lf 1693419988130267192)) (node (node (lf 87420906365067) (lf 131955757547606) (lf 87420906365067) (lf 87420906365067)) (lf 35737416622121) (lf 9003002018649834406036) (lf 3457327)) (node (lf 30238650327059) (lf 1515577) (lf 1008927826794610844) (lf 3244397)) (node (lf 837756402579759242) (lf 56630687899719) (lf 15906660555) (lf 12483526684))) (node (node (node (lf 13355901063) (lf 16241836086) (lf 13355901063) (lf 13355901063)) (lf 3825541129) (lf 62127843434513) (lf 139104597409980)) (node (node (lf 1187857) (lf 16644874360) (lf 1187857) (lf 1187857)) (lf 1378130076700524562) (lf 48934106603545) (lf 3440961)) (node (lf 118209782161559) (lf 136901614297241) (lf 193520556769360) (lf 3506553)) (node (lf 6936696433977169445004) (lf 1646665) (lf 15906480301) (lf 100066161770526))) (node (node (node (lf 2885902347) (lf 13825065024) (lf 2885902347) (lf 2885902347)) (lf 4094009387) (lf 132505178579089) (lf 3383707)) (node (lf 7674638247921714299016) (lf 7852171315) (lf 119311441666201) (lf 3457359)) (node (lf 84122774184073) (lf 35738221912093) (lf 1908965) (lf 113259361976336)) (node (lf 10671579279) (lf 15638143177) (lf 132506789224625) (lf 12214255651))) (node (node (node (lf 95118293049483) (lf 1982531) (lf 95118293049483) (lf 95118293049483)) (lf 8707709976289488486540) (lf 133055135768722) (lf 3473695)) (node (lf 14161436819) (lf 9002857885867424759956) (lf 614427) (lf 3473761)) (node (lf 7969822190145161560200) (lf 581699) (lf 1908841) (lf 10201096216)) (node (lf 811043) (lf 7315628109) (lf 136905641320661) (lf 16107044899)))) (node (node (node (node (lf 1543577607) (lf 136351119769646) (lf 1543577607) (lf 1543577607)) (lf 100617059360903) (lf 114912858300559) (lf 136905641238713)) (node (node (lf 96216999387271) (lf 15033213024) (lf 96216999387271) (lf 96216999387271)) (lf 62126769446957) (lf 1540279456911376406) (lf 3326259)) (node (lf 47830836371463) (lf 35737953558553) (lf 1843415) (lf 3375473)) (node (lf 51131384569883) (lf 98531217821732469624815622) (lf 15839543498) (lf 117658213859356))) (node (node (node (lf 9740205152083657170950) (lf 1523779) (lf 9740205152083657170950) (lf 9740205152083657170950)) (lf 1342096881098178570) (lf 53331750363153) (lf 3162371)) (node (node (lf 114908697059469) (lf 16242229350) (lf 114908697059469) (lf 114908697059469)) (lf 133603213615283) (lf 66526426882121) (lf 3547567)) (node (lf 118209782210711) (lf 136351858458776) (lf 15101272273) (lf 3416479)) (node (lf 8117414155484147122316) (lf 5973352521) (lf 139104127393965) (lf 113260301500446))) (node (node (node (lf 11476770955) (lf 1876032) (lf 11476770955) (lf 11476770955)) (lf 7315365933) (lf 132506252353681) (lf 3522833)) (node (lf 3422724115) (lf 7852236853) (lf 136903762026649) (lf 3359063)) (node (lf 119307817394327) (lf 103916399599773) (lf 57731273252903) (lf 15369109520)) (node (lf 88521357598865) (lf 1663051) (lf 132506722107568) (lf 524323))) (node (node (node (lf 918828891648401546) (lf 123159127523406) (lf 918828891648401546) (lf 918828891648401546)) (lf 1360113478899417126) (lf 7852499029) (lf 3195173)) (node (lf 86321931657363) (lf 1396146674501828646) (lf 6510321741) (lf 3162467)) (node (lf 2080612379) (lf 827465) (lf 66528037642313) (lf 10201374744)) (node (lf 1859747) (lf 14832738507) (lf 134706483601589) (lf 16643981347)))) (node (node (node (node (lf 9597689991) (lf 12214362166) (lf 9597689991) (lf 9597689991)) (lf 819750800901554310) (lf 936862535504150670) (lf 136905574121656)) (node (node (lf 96217938911371) (lf 16242180192) (lf 96217938911371) (lf 96217938911371)) (lf 97318524526737) (lf 119311441748119) (lf 3506487)) (node (lf 87421443301523) (lf 35737953542169) (lf 1761439) (lf 3506545)) (node (lf 88521223397525) (lf 118210990497927) (lf 15168258218) (lf 126454307012636))) (node (node (node (lf 83572548509830) (lf 1523813) (lf 83572548509830) (lf 83572548509830)) (lf 12550774955) (lf 114912858316945) (lf 3260675)) (node (node (lf 114908697043081) (lf 136355548954736) (lf 114908697043081) (lf 114908697043081)) (lf 133602945163411) (lf 66526963769369) (lf 3260741)) (node (lf 7896026205551489900690) (lf 102816351084699) (lf 1594329250314862626) (lf 86871082516496)) (node (lf 157232243359766) (lf 7047028745) (lf 62129454063665) (lf 15369224222))) (node (node (node (lf 13624270987) (lf 16643981376) (lf 13624270987) (lf 13624270987)) (lf 11611234445) (lf 8855446076609772716176) (lf 3424537)) (node (lf 10403094675) (lf 12148170901) (lf 136903761928345) (lf 3539287)) (node (lf 101715094446217) (lf 139100905906333) (lf 1612345298024710182) (lf 16912613392)) (node (lf 123705863938193) (lf 13758980235) (lf 133605898215603) (lf 13825064995))) (node (node (node (lf 43432789811215) (lf 131955220676686) (lf 43432789811215) (lf 43432789811215)) (lf 97318524510375) (lf 16443416787) (lf 3326245)) (node (lf 117110136316053) (lf 101717107957927) (lf 139103322218709) (lf 3424615)) (node (lf 87421711769739) (lf 1745097) (lf 132506789404873) (lf 16241590296)) (node (lf 1482915) (lf 15906513101) (lf 139104664330421) (lf 100067235512366))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x200a2a4c5490b45 0x1d2a464c295053a 0x232646487450526 0xe22465c42b0819) (w 0x23242e348cd8792 0x234603e8278919f 0x1ab4469c7390df9 0x235e39c866891ab)) (q (w 0x236e0df88d98d5a 0x1cb434648dd86da 0x2282470c6ff11bf 0x1ab2471c89b0ae2) (w 0x23641b548e58e72 0x12fc3be48e7837e 0xd0a474c8bf113a 0x193435a48eb81ca))) (q (q (w 0x19b2476c36d0d6b 0x1aca477c6ff0e5a 0x23c6338836d0c96 0x1caa479c1710685) (w 0x23de35788f58e5a 0x23ee1b688f98c1e 0x23f6395872d0e31 0xe2247fc5410acd)) (q (w 0x1ce43454901899e 0x1cac39686ec9207 0x1844483c52f120b 0x242e2b8860c9213) (w 0x70c486c8d70dd5 0x244639c8728921f 0x244e323872b0c21 0x1ca248ac7390dd5)))) (q (q (q (w 0x242c2ac891791a6 0x1ba433e49198ae2 0x246e1bd81fb0d82 0x1a2a48ec6490e01) (w 0x244434c48e591ca 0x247e1fa88cc9223 0x14aa490c7390e2d 0x1934339492389c6)) (q (w 0x1c3a493c1c1124b 0x168c33c870f8e4e 0x1c3c35e492983f6 0x1952387c37b0b46) (w 0x91414346558de6 0x24b610882769257 0x5c4497c2350689 0x19a434581c104f2))) (q (q (w 0xaf418449318c9e 0x4ac10b830a9267 0x24de2ec8596926b 0xdb249cc1710689) (w 0x13e43d0493b8526 0x1a3c38e866e927b 0x25060828308927f 0x233a4a1c4e90381)) (q (w 0x74c3cb48cf8ae2 0x12cc25f877309f2 0x171a4a2c52f0a5a 0x1c5c1b6852f0c16) (w 0x4a4a3c6ad0dd6 0xbda4a4c1f50582 0xb9c303494b8632 0xc41ce8222929b))))) (q (q (q (q (w 0x254649086fc929f 0x23f42e149538b82 0x17c2cd49558c26 0xa842d489578506) (w 0x24fc0e049598476 0x25761a588f292b7 0x1ab433783690382 0x1a2c347864f0c92)) (q (w 0x1a2e16d82c28c9f 0x257e12e82610c5d 0x1af24b0c5a50ba1 0x134431149638e4e) (w 0x259e2f685e492cb 0x25a61b588d90385 0x21844b5c35b1069 0x25be1ad834292db))) (q (q (w 0x1bc24b8c7e50025 0x25d635989738de6 0x1c7436749778a5a 0x25ee37986d092f3) (w 0x191c34d497d8d22 0x2606486852c92ff 0x61400941bd837a 0x1ce437249838306)) (q (w 0x228a4c2c6eb0dcb 0x262641e898786b6 0x4a4c5c97706d5 0x1f64009498d8ffa) (w 0x1f9e3f380128fb3 0xe223eac7d50025 0x24024c7c50309fe 0x19243474901898e)))) (q (q (q (w 0x2646358827b0d1f 0x6360c7800d0319 0x63e1c487e90025 0x18423f4c7390d31) (w 0x1fa4356499391ee 0x1a7a4cbc2fb132b 0x19c417d89998c96 0x15442a9862c9337)) (q (w 0x267e39686d8933b 0x268e24b89a18cda 0x1ca44d2c7390dad 0x26a64bf866c934f) (w 0x26ae2e3864d0e41 0x26b6338899905f9 0x9ea4d7c0e50289 0x1f4400949b18d1a))) (q (q (w 0x193632686928fa3 0x224a4d9c99f0d99 0x26d642888230632 0x20c24dbc2190619) (w 0x26e641288230966 0x19c24ddc9a50dd5 0xc6445049bd8c96 0x19da4dfc82510a6)) (q (w 0x1a8e0fd86a30e6a 0x192e32586f10a59 0x1f9644587e5040d 0x18ba4e0c6b906f5) (w 0x81a4e1c5510aa6 0x271645987fd8ffa 0x19160fd86450cfd 0x4c33fc05b050d)))))) (q (q (q (q (q (w 0xd141a080eb05fe 0x17b431049c78472 0x272e2a985e29393 0x1841a049cd8a9a) (w 0x240c37549cf8686 0x14b44e9c27b13a3 0x275e4ba836a93ab 0x166a4ecc2450501)) (q (w 0x17b42f149db848a 0x277e394861093bb 0xdaa4f0c5410b31 0x1ce436549e39322) (w 0x23024f3c6eb13cb 0x15724f4c8bb0afa 0x17b430e49eb8dfe 0x27be4bc866e93db))) (q (q (w 0x2232323c64713d5 0x17524f5c88f0afa 0x247436d49f18b62 0x1a6e46f869a93e7) (w 0x202446fc9a30385 0x1cb436649f58f5a 0x27e610c828693ef 0xca24fdc8f10385)) (q (w 0x19fc1a246a38d46 0x1f34009467f8486 0x122c0d2810293fb 0x1f8400949ff81be) (w 0x280616f81028fc3 0x70a501c1770f31 0x88a502c27b127e 0xf2c2c5422383e2)))) (q (q (q (w 0x187a503c5d50ba6 0xc22504c54f0aa6 0x175a505c1210576 0x1c6a506c3c9079e) (w 0x18c2cd4a0f8c92 0x202425988169423 0x974135859a9427 0x15441ff85b8942b)) (q (w 0xdfc1c1845e942f 0x2866148836c88bf 0xd0250dc2010669 0xd2c50ec235055a) (w 0xb6c1718342943f 0x288e11c82829443 0x289613e869b05ed 0x19d4513c7330c6d))) (q (q (w 0x183a514c1fb000a 0x12fc3084a2b8ade 0x28be2438102945b 0xdaa518c3d10081) (w 0x12519c27911ca 0x184a31bc6390c6e 0xda231cc2fb1222 0xd0c3568a358696)) (q (w 0xc5c18c8780946f 0x8860f882209473 0x28ee3ff83191005 0xe22497c34b125d) (w 0x84413e4a3d8882 0x290618e8610947f 0x157a516c31d1459 0x15342a14a438422))))) (q (q (q (q (w 0x192434e454383ee 0x184031859e948b 0x8d42d08598948f 0x17402f859e9493) (w 0x293618c836c9497 0x1662527c29d109d 0x24843654a518b4a 0x192632486b09243)) (q (w 0x143a529c5e90c59 0x9141414a558912 0x1926324871a94af 0xd2c3184a5986da) (w 0x16943164a5b8bd2 0x297e242860294bb 0xda4530c99505f1 0x294e2d08a5294c7))) (q (q (w 0x299627985e90c61 0x299e31982eb0c59 0x29a612e82630505 0x18ba380ca450e01) (w 0x16843194a458bd2 0x1742536c34b14d7 0x12243194a6f8afe 0x204c148875894e3)) (q (w 0x29d6138829314e7 0x217a539c8c914e5 0xe642b34a77863a 0x29ee39686fe94f3) (w 0x174253ec4830711 0x98c1b04a7f8b16 0x2a0e26c83889503 0x1812542c47d0711)))) (q (q (q (w 0x2a1e30e862305ce 0xd22544c4b90c21 0x1c0417d4a8b855a 0xb6c1994a8d8aba) (w 0x2a462c4861c951f 0xc32349c9ab0d25 0x1d9400949ab8446 0x2a4e38c85c68ecb)) (q (w 0xdec0028a270d71 0x18a41758606944f 0x2a5e2288388952b 0x2a1e30e8553150d) (w 0xc3254cc53d0bc5 0xaf41a44a9b857a 0x2a7e242862c953b 0x2a863ff83170ecd))) (q (q (w 0x14aa551c3c3074d 0xe0c28949d793ae 0x10e429745118a22 0x2a960c488008a27) (w 0x81a553c6f30e3d 0xd2418482e3047e 0x1782554c2bd0686 0x12d42954aab8912)) (q (w 0xbe44ca836c955b 0x1ffc40188171476 0x1ffc03e8746955f 0x2ace31888189563) (w 0x2ad61fe8405019d 0x2ade0df89a10929 0x14aa55cc2591235 0x2af60df8abb921a))))))) (q (q (q (q (q (q (w 0x179a55fc109037d 0xf6c5134ac1857a 0x15042f04ac387b2 0xbe44d481c2958b) (w 0xb842ee8602958f 0x264e4c983689593 0x17842b785e90c19 0x15f42eb4acb8ace)) (q (w 0x2b3e4dd852e959b 0x258c36a4ad1892e 0x289a4b1c43b06f6 0xe22569c46508c6) (w 0x2a0a56ac4db09aa 0x112c54b4a8389a6 0xb841758340952f 0x2b66486852e95af))) (q (q (w 0x2b6e03f842d0382 0x15c425f89070c25 0x34400f8042920f 0x2a9c378401f81aa) (w 0x2b7e15e85e295bb 0xa6c14b832103f5 0x181a570c36b06d2 0x81c3118ae38b5a)) (q (w 0x179c170821f05fe 0xf1423685690bc2 0x16641d38aa306fe 0x16a42c64aa38a82) (w 0x17dc2f7820715cb 0x81c3108ae495cf 0x178c23d82b305fe 0x2b961c48ae70bc2)))) (q (q (q (w 0x11b42528aa91001 0x81a554c80f0f9a 0x17842f382e115c6 0x2b941bf85811552) (w 0x1f342b3856d043e 0x2062554c541101e 0x17841c48ae38be6 0x2aa455184a3073a)) (q (w 0x16641f083df00c6 0x150440787cd0b3e 0x17dc1614aa3801a 0x2a8c2f085e70492) (w 0x2a8e00687cd0a82 0x41c25384c70ecd 0x1a7c17c4aa9820a 0x19842f286f3055a))) (q (q (w 0xc74253814d090a 0x2aa43b3813b097e 0x1792330c7ff0f5a 0x17dc5578ae5855a) (w 0x16a42eb82070512 0x1f34210842b1026 0x81a557c609101e 0x16442fb806700da)) (q (w 0x123a574c5e70bca 0x17cc12483450c56 0x129c0a788191002 0xd40068661098e) (w 0x202c2918aa30752 0x1ce432e814c829f 0x43432ec4970dae 0xd43ff8767063a))))) (q (q (q (q (w 0x742330c51f1012 0x1032575c08f03ae 0x2aba576c52f13ce 0x1d14575858b020a) (w 0x284c4078aed085a 0x147c40483910c12 0x266436e4aaf9022 0xab424b82f91333)) (q (w 0x2bac57481051476 0x1ffc40787cd011e 0x1982574c51f1012 0x20245098391155e) (w 0x2044405814f0a3e 0x198630488071546 0x1d9c25c831d0cb9 0x19a32ec119006a))) (q (q (w 0x81c05d80bf0482 0x5a424580ff0a76 0x126205dc4d503c2 0x1b6c0e28aaf89da) (w 0x2bbe367871d0cde 0x2ec3a2807f0826 0x202408c83910cba 0x146c28b87ad028a)) (q (w 0x3440787cd0cc2 0x1ffc4038aa31022 0xb9c16d85e48cbb 0x182432e8661866a) (w 0x14ac27c878a8cbb 0x19c3a286eb00d6 0x1a6403d807f0e72 0x164415682f9158e)))) (q (q (q (w 0x12a424285e10bca 0x41c28b84a71016 0xbe42f48ae495e3 0x1ca434f861115cb) (w 0x1b5c36e87390de6 0x20241c884b9092e 0x1eb409d810715e2 0xc745518811001a)) (q (w 0x19a09dc7ff0ece 0x1d142eb85910182 0x10b440985e103a2 0x17a42b7807b0842) (w 0x184c209840d1196 0x1cb439486cd145a 0x125c36b86d90e72 0x202c1c884b9021a))) (q (q (w 0x147c28d88090282 0x343b3831d0276 0x3063ff8aa31022 0xd2c39c86650335) (w 0xb0c0df83450cd2 0x17940bb84f90b22 0x3fc246878b0bc2 0x3ce3e680f301fa)) (q (w 0xd2c15683431001 0x1ab434f836905f2 0x19a433887390de6 0x5063c58177037e) (w 0x5bc0ed88031476 0x1162079c7ff01e6 0x199606580cd0b9a 0x1ec2f282ad158d)))))) (q (q (q (q (q (w 0x1ac0d886650912 0x55440181410706 0x34079830f02a2 0x70a079c80b0ffe) (w 0x1fc216840f13de 0x202c25380f30e8a 0x201c28b8aa9098e 0x27bc0df41418ffe)) (q (w 0x1e2c2108177081a 0x59c24580fd0a76 0x27bc209415189aa 0x7843a2807f0386) (w 0x51408c839102a2 0x1eb40a088090a46 0x197440887ff001a 0x201c55183a90182))) (q (q (w 0x1d142168aec8283 0x54628d880b15d6 0x204c32ec5a51031 0x1cb436688cb15e3) (w 0x54408284970db2 0x202440583911426 0x3040a0851f0a36 0x201c55188110752)) (q (w 0x2b9451640c18c12 0x1ce437987290d3e 0x43424b86d70dba 0x202440583910972) (w 0x4ec18e851f0a36 0x1ffc55188110ece 0x145c28f814e8277 0x13bc27381bc8283)))) (q (q (q (w 0x3cc3a2807f085a 0x202c2538aa90282 0x147c28b84c70f5a 0xea409d80c10ffe) (w 0x2ea079c8071546 0x175c40940bb8cc2 0x1020a0c421085e 0x2ee40787cd0176)) (q (w 0x6fc0a7c9a905f1 0x17940bb82ad02a3 0xc3c07e848d0f16 0x29ca0dec16d02ce) (w 0x28ec03f89fb0cba 0x6f40f087451006 0x51408c84d50176 0x182400687ad0a46))) (q (q (w 0x20241d4813b0ffe 0x2ee551880701e6 0x6f60828aeb0081 0x1d1426ac42d15a1) (w 0xea409d81bd15d2 0x204440388090722 0x146c4058a131546 0x6f630480f30176)) (q (w 0x1ce427c86eb0a55 0x125c03586d70f16 0x2bac04781050cca 0x202c403839103ae) (w 0x1bac297465d8a36 0x156437e87390cc3 0x15d437486f90a7e 0x46c0028ac30c82))))) (q (q (q (q (w 0x2b4421683910226 0x6f432e8745085a 0x2ec28d880b1426 0x4ec07988090722) (w 0x1f2c40286090182 0x1142388383101a 0xea440388110ffe 0x16a410340bb9546)) (q (w 0x188454882db0183 0x187c18782f881e7 0x1a7c38185590ade 0x44e24b86dd0de6) (w 0x1d9a09dc2ad0ffe 0xe4409d84d7021a 0x3cc25484c51012 0x17bc2f085e50a7a))) (q (q (w 0x20443ff880f0f9a 0x4ec05d88168277 0x107a05dcaa3100e 0x2b444fa842100f6) (w 0x202c28e88090a42 0x249455f41bd8a32 0x1e2c29781770dea 0x19c20f806b0842)) (q (w 0x202c28e88090126 0x197629087ad0a32 0x1b5c0df84ed0929 0x1bac35b87390ce6) (w 0x1b6608c86658dea 0x1d1436c851315e1 0x12a426b87670cba 0x17842f2859101e6)))) (q (q (q (w 0x202c40787cd0bde 0x202429087ad0a32 0x2a9c2e0465d8a3a 0x14bc40986f10ae2) (w 0x24c20f84210892 0x26a628c880b1022 0x1ec24a89a10385 0x1084219841f15a6)) (q (w 0x28b636c852e93eb 0xe4c4d4874513ea 0x1f2c40281bd071e 0x204402285a1101a) (w 0x1eb408c85191016 0x284c28e88090a42 0x202c28e865d102e 0x2ec28e83ab0a32))) (q (q (w 0x28b205dcaa30ffe 0x17bc2f280f30952 0x6fa0dec80f0f9a 0x6f4509838f95b2) (w 0x1eb408c85191016 0x108428e88090a42 0x1ffc28e83ab083e 0x2ec02d81711546)) (q (w 0x131407985e4837b 0x10ac2e043938bde 0x169440985710cbb 0x19a439c87171032) (w 0xe4c40b81bf0b42 0x145c3d6880b1552 0x204440787cd0a3e 0x43408949a9900e)))))))) (q (q (q (q (q (q (q (w 0x3cc25484d70ece 0x1f342f785e5055a 0x44e3ff8811101e 0x4644d1c9a3037d) (w 0x28b60dd852293eb 0x2a943d64aa78a4a 0x15c45784aa5954e 0x6fa553c7030ab2)) (q (w 0x46455386f30ce2 0x2a94405851b0f5a 0x20241c88113102e 0x14f40b887ff1352) (w 0xea405d80610b3e 0x2a8c40881bd100e 0x17bc56283928177 0x6f61248a9c8227))) (q (q (w 0x20021c9c4270a5d 0x26a62f28671857a 0x2a8e37c853f0ab1 0x2a9605d81bd1001) (w 0x17dc2f98a1506c5 0x260c15e85e50682 0x2a9403087cd1002 0x2b8c2f040bb8176)) (q (w 0x2ec552c58f1307 0x179c2c883488177 0x1792554c8011292 0x2aa40758ad995c6) (w 0x2ee3e680bb0026 0x1e2a554c3a9094d 0x13e440c8ae586b6 0x14ac559cab315d3)))) (q (q (q (w 0x200415e87ff0db2 0x4ea578c5210f5a 0x202c57888071352 0x3cc2548a830906) (w 0x17bc08985e51012 0x3ce1c1880f0f9a 0x17dc089ca15040d 0xaf42c885e50682)) (q (w 0x200440787cd1582 0x2ace2798ab28277 0x2acc36cc6d90a55 0x4ec3ff880115c6) (w 0x20243d6880b1426 0x2bc628e85210a32 0x2bce2958add0b81 0x204c55985710856))) (q (q (w 0x168440c85a50be6 0x3044094af59002 0x2acc15b852d0856 0x5aa060c80f0f9a) (w 0x304161868b01fe 0x14f455386f30de2 0x9457185e10bca 0x1d9c09684a70716)) (q (w 0x4ec57a84a9097e 0x243e685171016 0xdea060c8070176 0x4ee21180ff8d86) (w 0x205c5098af5100d 0x200415e8ad88d87 0x2a9c29e898295b3 0x9b42808078954f))))) (q (q (q (q (w 0x78401c80cd0a76 0x108403d807f0e8a 0x1d9c561840d0826 0x12a425b84b908ca) (w 0x1b4436e84970932 0x1ffc08c8aa70de6 0x202c28d87ad15b2 0x30440483910d86)) (q (w 0x3cc40b8af1100e 0xe0c40687cb100a 0x2ec00a800708e2 0x15a200acaa51022) (w 0x178457385670062 0x1f3405d80150a82 0x4bc3b34015901e 0x3060ac80ca8177))) (q (q (w 0x15c42ac89170c25 0x1a62079c8111026 0x14b234cc52b122a 0x254c2ac46c38842) (w 0x254e2e4861c8da3 0x1b42552c10d15a1 0x1b72553c5710856 0x9244a446dd8de6)) (q (w 0x242c47e85c095b3 0x2b9e40888130ae2 0x2b9a350c6b70d41 0x260a573c8130856) (w 0x10ac2e249838a82 0x14741d5841e95e3 0x2bd6254852a8757 0xe2457bc5ab1031)))) (q (q (q (w 0x88a00ac80f002a 0x2be61838309005a 0x14ba57dc2bd0ffd 0x1c6e38d871d0dde) (w 0x4640df4afd8b82 0x1bdc39986b895ff 0x1ba439146b986f6 0x2c061bd85eb0d82)) (q (w 0x18c44008355040d 0x11fc23e88190b5a 0x203c3e68af70712 0x15c42ac4015802a) (w 0x14ec0f0874495ef 0x146440384210282 0x5062e085c30512 0x2c0e376899f0929))) (q (q (w 0x178a582c0e90611 0xe9a583c5f10566 0xdea584c3e3000e 0xc41d346bd8d7a) (w 0x2c362b38b0b8ad2 0x159a587c3a30ad9 0x15f430e4b118b1a 0x2c562f6862c9627)) (q (w 0x5dc3b38107071d 0x2a443c584a909a2 0x20642f68b150a16 0x17b44d44b17901e) (w 0x10ac58b87ff1032 0x147440587ad100e 0xe2400a85170a3e 0x2a8a4d4c813101e)))))) (q (q (q (q (q (w 0x2b4c32085730dd2 0xf6c2328019000a 0x232c2088493092e 0x1ce438186cb0dae) (w 0x14a437886eb0de6 0x179200cc42b0722 0x1d9a2b9c5f10566 0x14a2551c4970212)) (q (w 0xeaa58bc4971376 0x92c403800700ba 0x166c40583390032 0xff42818a150952) (w 0x179454884f307ee 0x20642f68b150c5e 0x1f2c40289a91012 0x204400a880d0f9a))) (q (q (w 0x204c407838907ca 0x26a6360837a8033 0x2c662f4853d0bc1 0x17842f382e10c0d) (w 0x14a427388ca9637 0x1ce439686eb0d9a 0x2c7621586fd0dfe 0x1cb4549c2531525)) (q (w 0x2b9c386872b0b46 0x1bdc2f487330c1a 0x201429e853f0bc2 0x20442b8880d0f96) (w 0x15622d1c8130856 0x204c4088571163a 0x2c7619383688e1b 0x201c1c885a30e19)))) (q (q (q (w 0x2c8651d8368963f 0x12ec387c2530e1d 0x19842e085c7097a 0x15c440688050e2e) (w 0x14a4482860c8cc3 0x18cc31784f30bd2 0x1acc54d8b209647 0x1bc40df86f3020a)) (q (w 0x1e2c401852902ee 0x2c8c1a5835b15d2 0x15c42d1855b0412 0x200437e86691032) (w 0x204421586610e72 0x9242cd45a39026 0x4b4091801307be 0x14fc2ac838b094e))) (q (q (w 0xdec36086e90df2 0x12fc25e84bb0ece 0x201440085a30952 0x15c440687cd0f96) (w 0x10ac33087390dfa 0x201c40883e51026 0x147c28e880b0f5a 0x18ba1efc8170a2e)) (q (w 0x14aa2d1c5e50672 0x2ba42954b2389e6 0x1cb43768b230c66 0x168c2f4860d0e56) (w 0x15c41ee859b1002 0x20445098819163e 0x202440b881307ca 0xce440045a387be))))) (q (q (q (q (w 0x246429e85e70b32 0x1ab457088028e57 0x14fc2ac86fd0e72 0x1b04374867d0df2) (w 0x1cac25b84ad06f6 0x18b431985e90696 0x201c1c88819131e 0x20142d1880b0a32)) (q (w 0x15c41f2880d0f96 0x20244088813102e 0x203c1c4801907be 0x113c2ea4019802a) (w 0xfdc16e811287bf 0x17b458a85e50c5e 0x103c4f3852c8227 0x24ca2d1c42d00fe))) (q (q (w 0x44c40c46c1865e 0x203c1c480150f9a 0x5dc57288008227 0x279e273840e8e57) (w 0x1bac3678ae18a5a 0x19a433787390e3a 0x2064319872b0382 0x19a628f87ad00fe)) (q (w 0x7423284631585 0x157c20684930aea 0x1c0c36586d70ab2 0x1bc437586f30e72) (w 0x15d61c88529162e 0x2b4418789411475 0x176c1a588031326 0x206431686330bd2)))) (q (q (q (w 0x19a44048a130722 0x201c2cb880b0e8a 0xfd454b83fd089e 0x205c53f8421087a) (w 0xe2440880150226 0x70200cc019101e 0x44e367871d0cde 0x2002334c07f0822)) (q (w 0x18bc16e820706b2 0x5440787cd1032 0x1b2e00c85ef0bca 0x200a367c11905f1) (w 0x3f424746d79642 0x165c03283e2891f 0x2bdc40947398b32 0xc9c05d49419022))) (q (q (w 0x1bfa05dc8031476 0x13fc31646ff93ee 0x20624fbc5f31327 0x14f438649939326) (w 0x1c3640883910bc2 0x15d4279862d1031 0x2b9640687cb100a 0x2b9237ec9150df9)) (q (w 0x1c3448aca7f0842 0x201c4c9880b1426 0x202440b8811101e 0x1ffa386c5e10a7a) (w 0x18b427986d90ce2 0x1eb44058a131032 0x179438685210a32 0x202400a80190d96))))))) (q (q (q (q (q (q (w 0x129a338c01915c6 0x25040df838b020a 0x1bcc35b87030ce6 0x120c29686f10dea) (w 0x18bc316872b09e6 0x19ce409842b1032 0x1acc40082bd0dad 0x13cc29686f10de6)) (q (w 0x2064317862d0696 0x17943398a7f0842 0x2b8c3d68817101e 0x202c40387390a7a) (w 0x19c428b851f0a3a 0x5400c83830d96 0x19c64bd84108033 0x18b2339c4f30a51))) (q (q (w 0x1b5e40c86cb931e 0x92a378c3911195 0x2062379c33904ba 0x260c00c470d8c66) (w 0x194379870c9307 0xfdc3e689e10bce 0x165c40789830712 0x6600c80150a82)) (q (w 0x156a379c57d0ba1 0x269c249470d8412 0x260e03f81c08f9b 0xc1a4c9c31706d9) (w 0xf8a571c309005a 0x3845004ae580c6 0xb1e0fa82c69403 0x180a10fc1f1043d)))) (q (q (q (w 0x154c30246038aa6 0xb160fa82c48c0b 0x892125c1f30495 0x154c300422583e2) (w 0xb0e0fa82c28c03 0x181a4a6c5531299 0x153c2c346078aa6 0x16162a785848b0f)) (q (w 0x163258fc54f0b11 0x15442dc458d8a9e 0x162e2a7858a8b73 0x297a345c1f50d15) (w 0x154c5644a5f8aa6 0x2a562448a949593 0x15e24a7c1f1129d 0x152c2f545798a8e))) (q (q (w 0xe5e1b783968bd7 0x15ea11bc1eb046d 0x7b4157457b8a8e 0x84e0f48212855f) (w 0xe5210ac1e90429 0x7bc29f439586de 0x14fe1b88ac283df 0x271a561c37315a5)) (q (w 0x12d455249c783fa 0x2e0058206954b 0x122bac4b30ae9 0x190c00246418c82) (w 0x18ee31d80048c87 0x1231ec63d0009 0x19d40fd40058c7e 0x19d633b81fa8c7f))))) (q (q (q (q (w 0x7ea33bc67903f5 0x19f40fd46798cf6 0x19ee35d837a83f7 0x199a1bdc6bf06f5) (w 0x1cb432f46678e6e 0x194e38e86528cbf 0x198a32bc6b70cad 0x1ccc37b46638d6e)) (q (w 0x1a1639986848cfb 0x19d231dc7350c75 0x1cd433d46758e6a 0x1ade39386c68cf7) (w 0x19da31ec7270c79 0x1c9c35e46778e4e 0x1638a80048d77 0xdea33cc7150cf1))) (q (q (w 0x1ba432c437b8e2a 0x190637486408cb3 0x194235ec6e91351 0x1aac34146518d56) (w 0x1a5e35586968d07 0x4a321c6ab0c85 0x7fc00941f183e2 0x7de0fb801283ff)) (q (w 0x4a0f9c1f30025 0x7f400941f583ea 0x1aae3ee801283fb 0x4a35fc7ab0025) (w 0x1fd400946c78fda 0x1bde3f880128dd3 0x4a38ac7890025 0x1d0c009471d8ff2)))) (q (q (q (w 0x3e00782068027 0x7ba008c011040d 0x2b220f7c54506ea 0x154c54a420788fe) (w 0x1c9e0308a108a8b 0x1b5a396c5510015 0x54407838908fe 0x203c36b47338032)) (q (w 0x12b435e46d7802a 0x16f40a044b7896e 0x1c643b3836b081a 0x29ec25c86b512f6) (w 0x250448c87050e06 0x202428c88070722 0x204440985710a2e 0x16f63e6890a8283))) (q (q (w 0x12dc0a086f903dd 0x204c2c285bd0952 0x201c1c88805101a 0x204428b88090a32) (w 0xd2c4018a7f102e 0x200440c83430bda 0x165c1eb83f507ee 0x203c36b85e90bb2)) (q (w 0x3b41f28461002a 0x1ccc1c1846d01de 0x11b20a0c5170032 0x161607781f5074a) (w 0xb9c319825d0021 0x87c1848617129a 0x3bc1d385e30ada 0xfdc236800901d2)))))) (q (q (q (q (q (w 0x146458683e30706 0x27842cb80650a2e 0x5400c81410a82 0xc043454141901e) (w 0x1b5e01182228b7b 0x7d2399c02b0751 0x175239ac00f0016 0xc9c1b647378806)) (q (w 0x1e2612e83628e87 0x1a523d5c717119d 0x269c24a46958c82 0x23d430947cd8c22) (w 0x1fb60bb8afe8fbb 0x179a3f8c47d1555 0x104a3fac5e308fe 0x15c0d847f98226))) (q (q (w 0x269e2f78b129233 0x26a609a813103ed 0x11b2508ca0f0b89 0x3bc2364a9581d2) (w 0xdb447b86129557 0x1744144856f1593 0x2c4fe4ad38baa 0x2b5a590c00f0022)) (q (w 0x44c2074b23846a 0x2c9603f842f0227 0x2a62593c177157d 0x4c41844a99855a) (w 0x158c1834b29857e 0x2cb608c89fa9657 0x2ada597c3a513f9 0x134c4d34b318212)))) (q (q (q (w 0x269e35a836889a7 0x20523e6c10d0f99 0x24842064b338282 0x16a42ea49218b82) (w 0x2cde0df87ac966b 0x2ce62cf82610b71 0x1e2a59dcb111021 0x43424a4b3d82ee)) (q (w 0x2d0601481f0967f 0x1ce23e6c31d0f99 0x296c3084b438b4a 0x1ad45a2c72906d2) (w 0x15e25a3c6df134a 0x244a2bcc6750e0e 0xe4459d46758972 0x5aa383c80f0716))) (q (q (w 0x27bc4c149138082 0xdb432485c69677 0x23243a187669693 0x18ca3a1c1dd1006) (w 0x77c3a14b4b85d6 0x6d406f81008e87 0xfdc2cb4b4d8372 0x176448a8810969f)) (q (w 0x205c407853d0a82 0x1ce248ac019002a 0x203c5904b51969e 0x29725a9c2631643) (w 0x15042ec8a7f07fa 0x13cc574863296ab 0x20442a0870696af 0x6423084930722))))) (q (q (q (q (w 0x9245978b1096b3 0x5440789e10a82 0x2c82597c01908d6 0x8fc52e8b5b8bea) (w 0x1ce42cb859907ee 0x15a25afc01516bb 0x14a25b0c56f0412 0x142c1c44b6392e6)) (q (w 0x2d9e3198b658a12 0x203c0bb872b0f16 0x17cc233848e96d3 0x2a7e2418a9e891f) (w 0x2dae1ce857f0acd 0x1ce25b6c2e10685 0x15045b54b6f86fa 0xf141e085d096d7))) (q (q (w 0x17541e585d296e3 0x2dd61b6880296e7 0x165a5bbc5411635 0xb542f54b798a82) (w 0x119c2f04b7b8c26 0x2dec3064b7d8be6 0x2dfe01e816c96f7 0x2cda5c0c5f50bc5)) (q (w 0x1c3a094c1050252 0x15c42e085c707de 0xda44ba852a8e1f 0x2e0e1eb840e966f) (w 0x23fa5c2c5e90bc5 0xf142b44b878ade 0x18a41a14b898ada 0x2c0c29546298bca)))) (q (q (q (w 0x2dcc2fa8b529607 0x2d4e2d28a5d0c66 0x2be25c5c42b1026 0xbac3034b8d929a) (w 0x2e4621085d0971f 0x24de2d2893714b9 0x2d7a5c9c5751021 0x139c2944915922a)) (q (w 0x25e4376840d172b 0x2e5e24986db133e 0x2d5c29e85411725 0x1f2c402880d0e72) (w 0xadc5904b578812 0x1b425c9c5410bce 0x2b9c1c885711632 0x16b44098b931022))) (q (q (w 0x2e2c5ab85a10b4a 0x2d72368c01906fa 0x2b9e2d28a5d0bb2 0x16b40778b810021) (w 0xdf41bf873908da 0xe4440885410e0e 0x2b9c409842b172e 0x102440786d108c2)) (q (w 0x20045098809102e 0x1ce2368c819102a 0x1c1e2a08b7907ee 0x6041a185db0c5d) (w 0xdfc287873906b6 0x169448a8ae786fa 0x159a48ac5250812 0x2b642c888110742))))))))) (q (q (q (q (q (q (q (q (w 0xd141a1856f0ae2 0x1684315818115e6 0xdf41bf8ae70a1e 0x14a437589a516b2) (w 0x148c48a88130856 0x205440c86d109e6 0x10244048a131002 0x2dea368c525102e)) (q (w 0x1c4c392854906f2 0x94c11582d50c8a 0x23d42e3890b0c26 0x2bcc37786ed141e) (w 0x6fa129c5710a52 0xf3c4b042d59302 0xc7417c43798792 0xab415e87ff0e27))) (q (q (w 0x1f2c4068252922b 0x2b9e40988110856 0x1c6439188f516f5 0x13dc27a870f0d7a) (w 0x1ae2387c57104a6 0x2a9c49081ef07b2 0xda2490c42b0ae2 0xd2c4018a3b11f2)) (q (w 0x23e631686330bd2 0x25042a48a7b1525 0x17d415b85e28a93 0x1ce42d68b211283) (w 0x4a2549c37d0a82 0x24944b9852d09d2 0x16842e087210e3e 0x2c82094c12f11f2)))) (q (q (q (w 0x18cc2fa88f986b2 0x2c662d28a5d154f 0x54553caa70c59 0x4a440c4b579032) (w 0xca094c4bf0ece 0x1be403d81ef0e1a 0x13dc27386bd081e 0xec29688d313ca)) (q (w 0x2d661d78805101a 0x2ba455985dd0681 0x2d644fe82490a5a 0x170438b871f12e6) (w 0x10ac40a88010b42 0x18b42ec873895d3 0xdf4253846b15d2 0x205440c8a931022))) (q (q (w 0x2a9a574c4091002 0x2ba41c589210b42 0x12ec25f87670252 0x20442b8870f0952) (w 0x10ac5ab83af1526 0x20144068b191026 0x200440b84090f96 0x4a636888151032)) (q (w 0x2d7c2338b550711 0x1c3e2d2880f0032 0xd12553c5d90c5d 0x2c661248ae9830a) (w 0x1be438881ef0a91 0x12ec1f289210d7a 0x2b9c1c48571097a 0x6459784671022))))) (q (q (q (q (w 0x205c402880d101e 0x204c21588151002 0x70420584f08a93 0xf9433088d70dca) (w 0x204c1c488110856 0x2da423084670e0e 0x6400a870f0a92 0x200440b8409101e)) (q (w 0x4a42798819102a 0x1526368851f0f5a 0x2ec330c6ad06d9 0x5c40df88d71006) (w 0xa242ed81050686 0x2dcc39c862f094e 0x205c2d28b7106f2 0x27f205dc35b06fa))) (q (q (w 0x3c2387c12d0246 0x27f44a4818301ee 0x1d9c38784a7073e 0x10ac12984a9097e) (w 0x1f2c40680bb1026 0x147c3d684f3102e 0x1b4440a8a931022 0x20641ad8b190812)) (q (w 0xdfc292837d0a1e 0x2ee40081290a92 0x2d621cfcaa70e71 0x1c5c38f876712e6) (w 0x94c2e084bb097e 0x1694409842b0ae2 0x12944fe839f0b42 0x2c6405d846b0946)))) (q (q (q (w 0x2a4c287881106b6 0x13cc2a4837d06fe 0x200440a88190252 0x1f2c40685250da2) (w 0x2a8a05dc8170812 0x11b2094c4a909b6 0x124a129c3e3001a 0x23fc408439f8722)) (q (w 0x1d1403f84110722 0x108422983cb0782 0x1b4611f83448a93 0x258439c857f0a85) (w 0xaf4183470f8b4a 0xc3c51d82090e23 0x1ad4469836d0aba 0x233c46487210e2e))) (q (q (w 0x84a3e5c5711006 0x1a0c14d810d0216 0x1bec1b684970aba 0x7bc35a89a511a6) (w 0x184c07987310e52 0x204c4088571064e 0x42e187893281e7 0x6fc1b687ff020a)) (q (w 0x249440181770fda 0xe442ac87050d6a 0xa2429e88110f16 0x1ce4383856f0a0e) (w 0x16944b0853b0baa 0x1024228880106f2 0x20540a0837d1032 0x146c3d685171012)))))) (q (q (q (q (q (w 0x502109c0bb1016 0x1eac40845498a92 0xf042a488ff13ca 0x50421083cb08a6) (w 0x242c29e8b848a93 0x247439489150ab2 0x1b7c36d89a50d42 0x20442b883910252)) (q (w 0xf3c3b388ff0212 0x50425484db0786 0x136e2a4853a8253 0x17842f182c108d9) (w 0x152638385410c4a 0x5b40b780dd0205 0x1d9c25c80f281bb 0x1d1421787ca81e7))) (q (q (w 0x59c50086288d07 0x24017818b08da 0xf41ea83ad000e 0x1a0c079862986fe) (w 0xe442c385331006 0x10241bf85491022 0x200409484db0a0e 0x204c40b851b0f5a)) (q (w 0x50428b88090426 0x2ec4058819102a 0x5045a9881881e7 0x4a605d880b102a) (w 0x171a109ca5b06d1 0xe445078811170e 0x260c334866f0716 0x1e2c3a28177085e)))) (q (q (q (w 0x202c0ee81e11192 0x136e07988150176 0x19b42a088f51595 0xe2c1c88abf1022) (w 0x125424b846109da 0x42440b84b9102a 0x1d0c59e81be8a93 0x152436f86b5124a)) (q (w 0x1eb426d87670212 0x2ec40588170a36 0x4a6094881301e6 0x202c09485171011) (w 0x14d407941298176 0x2ee05d880b0252 0x87a079c30f06d1 0x4a62b485670062))) (q (q (w 0x165a26dc4a90c41 0x160c1c445498b4e 0x133426283888d07 0x1d162c085668e87) (w 0x1eae2b383c31619 0x1f2e26f84d70711 0x2332406c30f16e9 0x2c82466c48307fa)) (q (w 0x285431948cf85c6 0x16ac1c449158b5a 0x17ec196861e9243 0x16b41ac863293fb) (w 0x296e1aa86309477 0x3ac1624a938bf6 0x2a9e1a08aa3868a 0x2b32565c2bb0619))))) (q (q (q (q (w 0x15942534ae78842 0x188c310830b08fe 0x1882597c32f025e 0xac41a14b3d865a) (w 0xd7c3194b5386a6 0xdfc5994b578b5a 0x2d6608687fe9667 0x25825aec5ad1641)) (q (w 0x10843254b5f952e 0xd741af8b2096eb 0x2e1e2b1830a970b 0x13cc27c8b570f15) (w 0x2e1e30d8b868f17 0x108421589611025 0x2e4e21085d69717 0xf0c3d5849d0031))) (q (q (w 0x175224ec8ff0a82 0x17c459e4b998842 0x2e6e11f8340967b 0x160400a87071629) (w 0x2e764ba852e802b 0x14b25cfc26b0c61 0x25cc2974ba195ba 0x2e9615e83429747)) (q (w 0x2e9e2f882b70bc9 0xda418789331541 0x1bd435a88011006 0x127c279834b0a56) (w 0x16ac00c8b150c5e 0x203c3a184cd09a2 0x2ec2f684a91016 0x1562499c8151032)))) (q (q (q (w 0x178c36d853d123a 0x11b41c880ef0926 0x64408846108f6 0x10242b783cf002a) (w 0x2a8640485ed0952 0x137c3b382bd16b1 0x2c5c23080190bca 0x12a45cb880109c6)) (q (w 0x12745c588110722 0x17b440584091542 0x202440a88190176 0x1ae40f7449d9266) (w 0x18bc1ad850e8d73 0x1702408c5ed162a 0xdfc40885a11742 0x200400a8a9106fa))) (q (q (w 0x18742b7880b101e 0x102421585bb0bda 0x206440a849d1016 0x16cc31740158176) (w 0x23e617188f89267 0x188440085a50c5e 0x206440a849d0bda 0x5600a88130176)) (q (w 0x2c54318826b119d 0x17b4310801509e6 0x2ec40a849d1032 0x178455585e2802b) (w 0x204e15e8af8893b 0x2d742c882db0681 0x127440088f90c5e 0x17b43108b330a2e))))))) (q (q (q (q (q (q (w 0x540a084d91032 0xe2200ac0bb102a 0x98412540bb87ba 0xdfc2fc8a908283) (w 0x233e2fc838889b3 0x2a862d482a50ba9 0x4a2555c4b5167d 0xd0a599c623065e)) (q (w 0x171259fc2e105d6 0xf742a44b5995ba 0x2416482852a8a93 0x143a362c67b0d89) (w 0xa6c3224b5d86fe 0x5c40e04b8b852e 0x2e8608c81c2972f 0x17825d4c3f714f9))) (q (q (w 0x2eb62338bab8bde 0xe2251ec43d1479 0x2ebe2d28379153e 0x62476c8ed0de9) (w 0x10f41c48a5d08fa 0x17b430e8583101e 0x2ec60118040887b 0xd2253cc57f14f1)) (q (w 0x2c644a44bb38582 0x2ede15c85e4976b 0x125a5dcc3f71509 0x15f45994bbb8716) (w 0x1ffc36087669667 0x2cce2a08b328d83 0x2bea391c6bd0e45 0x118427685e515fe)))) (q (q (q (w 0x4243604afb9002 0x2bec24a81050232 0x1bd449285ed1002 0x1b0629586eb134a) (w 0x1ffc082810b0c21 0x2bec57f81bf0bd2 0x1eb428e880909da 0x5440388010a42)) (q (w 0xcac5cd8b208217 0x1d9c15e830911f2 0x41408c81090ffe 0x205c400810b092a) (w 0x24944d288f50d82 0x14ac37a86eb0dda 0x205429087ad1012 0x42e00a88070a3a))) (q (q (w 0x2e141ee84d90a1d 0x18bc58a859b13c2 0xcc459085ad12be 0x12d42f687670c42) (w 0x203c08584a91426 0x54403851d1012 0x42e4058819102a 0x2a7c15f846d0031)) (q (w 0xcbc310830906f2 0x6fc3ff8767020a 0x18bc3958aff157e 0xde62d288090bda) (w 0x29743178b850a1d 0x25842b7860d0bd2 0x16941be837f0882 0x24dc5aa8a848d83))))) (q (q (q (q (w 0x118427883d70b2e 0x205c360801916d2 0x249437288f506f2 0x14ac37a86eb0dda) (w 0x169429087ad101e 0x206440588150216 0x6600a88070a3a 0x235c14486ad1019)) (q (w 0x17b41bc85d50c42 0x642548a13087a 0x14843d6851d0b4a 0x206440a8015100e) (w 0x14ba00cc10b1016 0xe8c2b5410b8966 0xf3c5884379843a 0xe643a2443d8ace))) (q (q (w 0x20045ad8ab28d83 0x6440c88150f16 0x2b742e340199016 0x1d1621c85130e57) (w 0xbea3b3c9490685 0x1464403478b821a 0x188200ac019002a 0x41c56340198bf6)) (q (w 0x20362fa862e9003 0x203e21c8b590a25 0x2c4240bc5410bc5 0x3a40f848f98a82) (w 0x1a1411b4937805a 0xd6c3c64a138c7e 0x166a542c4f91066 0xc9c4184a9f848e)))) (q (q (q (w 0x2bee37a852c9567 0x167a590c2450691 0x295c3ff4b558a82 0x2d664b985128fff) (w 0x2cda5adc2490691 0x9e25b4c4bf064e 0x12ec48d48e591ca 0xa2c147863e970b)) (q (w 0x5e40bd8640977b 0x14b44c284f0977f 0x14142808388930b 0x27c622789f09783) (w 0x2f0e145828f03f5 0x2f161a282dd0691 0x20a4008800f0fa1 0x2f261928644978f))) (q (q (w 0x17825e3c00b178d 0xd12242c48508f6 0x9141a24bcb86b6 0x276c2e68282979b) (w 0x150424245cd848a 0x2f461508282979f 0xa1a5e9c47b08d9 0xb743184bd5844a)) (q (w 0x237e08488de97af 0xf8a54ac47b1529 0x2f662cf859907f2 0x2dea46ac8d50ab5) (w 0x20a45e347238e46 0x2f1e160834296f7 0x2b2614985711591 0x2f6e30989170ab9)))))) (q (q (q (q (q (w 0x2f760da80df0371 0x2f7e04c80930fa1 0x2ce65bc85411671 0x2f3c3d583cf0711) (w 0x17c42f147ab8a82 0x3ac1a04be1856e 0x98c2ea4be3868a 0x2f9e0bb81c097cb)) (q (w 0x19345f4c20904f5 0x2fb64a8855a97d7 0x15b42b782090c71 0xa845034bef8ace) (w 0x1a4e349827a97e3 0x2fce13182dd06c5 0x7d24cbc99706d9 0xb841614bf581ce))) (q (q (w 0x28a25fbc5e70bc2 0x7c41434a29849e 0xc5c4cb4bf983e6 0x87e10f856c932f) (w 0xa4444e84490ea5 0xe942b64bfb8526 0x167c0a0859697fb 0x2ffe201850e8283)) (q (w 0xcec600c6310c5e 0x28244574c038bc6 0x301e3268276980b 0x16e24c9c2931325) (w 0xac2b64c0984d6 0x4c44b84c0b8052 0x179444f4c0d826a 0x30462be8568981f)))) (q (q (q (w 0x2b7a609c5b70c65 0x160c2e84c158bda 0x30663a1849c982f 0xb742ce83390585) (w 0x16ac316862f07ee 0x17840778c190b3b 0x306624285ed0bc6 0x127440884cb0665)) (q (w 0x8142a88c050586 0x167430484851832 0x17b42f185e101de 0x16b41ac862e8997) (w 0xb6c2a787350b3b 0x132c310861d0d16 0x17b42f185e101de 0x16641fc859e8997))) (q (q (w 0x1ec4217866887f3 0x127260cc8390e92 0x23439f4c1b8936 0x1f43a74c1d8102) (w 0x306a60ecc1d0f6e 0x104260dc5e1090a 0x10bc2e34c1f8722 0x2bf62158afc9843)) (q (w 0x14ba611c1190929 0x16a42cc4c258856 0x27ac57f87c2984f 0x235c50785c3105a) (w 0x29cc1b686ad0d62 0x33c18788610ade 0x1484141856d0046 0xf8c60584150746))))) (q (q (q (q (w 0xd140b8806303ea 0x9ac2d0859f0996 0x15542cc826704da 0xe245d68c271522) (w 0xb6c39a823f07f2 0x178c07786210d16 0x178460d861d0a9e 0x1c1d3821e93d7)) (q (w 0x4144fd4bad87c6 0x2b1e08c8ac69853 0x12741a2851d15c9 0x166413589eb06fe) (w 0x1a2c11f83f90b3e 0x153c31082db0e6a 0x17840778c1b0c3a 0x10ac207468b8bc6))) (q (q (w 0x1664604834493d7 0x191c3664ae587f2 0x30261c886f10c8f 0x306e427808d0f65) (w 0x22ac007800b0dd1 0x3c00587d49857 0x7c41404c2d9082 0x30be007800b03e6)) (q (w 0xa0c140805b1681 0x30b60088c2c9683 0x2d02618c1890689 0x446174c3397c6) (w 0x30ce6198344985f 0x3c35f4c358472 0x1efc00887bf0016 0x18bc2448602986f)))) (q (q (q (w 0x3c00887d89873 0x2d0261dc8570016 0x4ac1864c3d8542 0x1fd44a64c3f842e) (w 0x12cc4294c418bc6 0x310e28f851b10a2 0xd0a622c9050c21 0xe9a623c34904ba)) (q (w 0x15042b64c499712 0x21641c888509897 0x313e2a08568989b 0xd02628c5ed0589) (w 0x30e451d4c5385c6 0x156a61cc3590b5a 0xd645534c5591a6 0x316623e846c98af))) (q (q (w 0x147c3188c5b8bca 0x29c6538860298bb 0x18b262fc03b02cd 0x16cc5f84b9f973e) (w 0x318e2d6859898c3 0x29a41a24c658476 0xb6c6294c678472 0x1806538860098a7)) (q (w 0x29c6216843910fd 0x281a634c4f90f4d 0x175a635c2030b52 0x10e44834c6d952e) (w 0x20f427c878e98df 0x31ce4f2840e98e3 0x103a63ac5a50ba5 0x85c186453f8a7e)))))))) (q (q (q (q (q (q (q (w 0x31e602e834498ef 0x59263dc5ed0c5d 0xd02517c16d145e 0x47c0e84c7d86aa) (w 0x9145ec4c7f830e 0x2c5e25a8b169903 0x14561be837f0a29 0x1792641cc691145)) (q (w 0x11b2642cbc701da 0x86c1424c878a2e 0x166a645cc0b1913 0x20413c8c8d846a) (w 0x114c1c44c8f8f5a 0x172422c4c91889a 0xa1222cc3ff0796 0x2fd4649c027005a))) (q (q (w 0x143a64ac30b060e 0x12245b283fd131e 0x326611d8c26992f 0x187c31083cf0b11) (w 0x326e1c1845a8b13 0xbac56b80610685 0x99c1404c9d85c2 0x10ac2964c9f84c2)) (q (w 0x1efc4c787c89943 0x32962b885c29947 0xa9461b4ca78526 0x32ae2ed85429953) (w 0x1032656c03d02cd 0x17124d9c4931366 0x1ad4507836b14da 0x29b629786f50dde)))) (q (q (q (w 0x2d2e2d28b4b14b9 0x325e3178c970c65 0x323a657c57d0ba5 0x1bac32689e51706) (w 0x1eb460e852d0dea 0x1eec21082890542 0x1cfc22087b708a2 0x18cc2798b7308aa)) (q (w 0x98c5b947ad8b66 0x1ec23d6c5b30f5a 0x16cc3d68c9706b2 0xd5431747ad8f7e) (w 0x323e2d28b838bf6 0x30da476c8ed0a55 0x16943174cb1991e 0x32c665887b09967))) (q (q (w 0x18c265ac4550711 0xf0c47f4cb786ba 0x16ac3e44cb9879e 0x1ec265dc3dd16f2) (w 0x1afc1f0859f15b2 0x32f62a087f508d2 0x2de42cf8261186d 0x17cc3e44cbf8a82)) (q (w 0x32ec1c48cbd0bc2 0x15043df83a30732 0x16143198b1a9977 0xce438383e30706) (w 0x32ec2a087bf0f62 0x11b265ec0650b26 0x1afa660c3a70012 0x3302661c3a508d6))))) (q (q (q (q (w 0x179c3fa8cc316de 0x15042c98065197a 0x25f413d4b6f9976 0xb842d68c3692fb) (w 0x94c2f085e71636 0x32ec3df837f073a 0x15045b783f90b32 0xe9c5be87c884a7)) (q (w 0x94c1c483e3000e 0x15043df8b6f07f2 0x17dc65f42539976 0x2dbe2a084670bc2) (w 0xe242d584a31635 0x1efc00383a716de 0x15041298b791976 0x2dbc4908b1a997b))) (q (q (w 0x2de42a087bf1986 0x16942c6492184a6 0x32f44908b0d0f92 0x94c5bc8cbb0a82) (w 0x2dbe14480ce9243 0x94c2cf82490f61 0x17d461b4cbb8a82 0x15042cf8b7904c2)) (q (w 0x1f3418487ae997b 0x38c0b587630972 0x253423080ef126e 0x12742f48cbd1636) (w 0x2e243dc8cbb0d7e 0xf0c1ce83a1078e 0x1f1c129892106fe 0x2782129c5410f7e)))) (q (q (q (w 0xacc61b85ad12be 0x15042f684cb0bc6 0xe22129c2530f92 0x2ce21d0c5a70afe) (w 0x17d41d0858d06fa 0xacc2f187f50be2 0x9045bc821f186e 0x1efc0038065048e)) (q (w 0xf0e12988ff0a82 0xadc35f821b0495 0xf1e2f085e301de 0x8041e385f50f91) (w 0xf0c12985410ada 0xf0e279863284a7 0x94c61b823f0f61 0xf1e3d685d484a7))) (q (q (w 0x17d42f182b70f61 0x94c2cc85ad186e 0xe22129c7c90a82 0x18c0c947ad8b02) (w 0x212425c876a8f9b 0x12cc25c87749243 0x1e0425a88a0926f 0x12fc3b94b1b926e)) (q (w 0x3bc1634cbb910e 0x117265ec2e10bba 0x224a65fc37f0706 0x227a58dcb1b1976) (w 0xa0265dc77f096a 0x39c1634cc380ba 0x255a662c30b060e 0x330c1424957848e)))))) (q (q (q (q (q (w 0x15420380769987 0x331e0d981b90c66 0x1872664c2b50685 0x154c1c3854f09c2) (w 0x90c5fa4ccb8702 0x2b5a666c343068a 0x29ac2e24ccf848a 0x16ac3194a6b89e6)) (q (w 0x334e2fe838899a3 0x5ba010c0210081 0x20c3214cd581f6 0xcc466a4cd781fe) (w 0x4943e84cd98f96 0x127c54a4cdb823e 0x4de09b8c0c893f 0x1cd254ac12719b5))) (q (q (w 0x80c63047358022 0x318609c8c76981b 0x30e2247c4c7091d 0x15441d044c78402) (w 0x13661c384d88743 0x33622c4ca090b11 0x13145974c39840a 0x14563148514965f)) (q (w 0x2ae05580070159 0x2b609f80090285 0x321209fc509091d 0x80c5f841438582) (w 0x18a61be870e891f 0xe4421680810821 0x2fc64208c2c8e1f 0x31de3fa86070bc5)))) (q (q (q (w 0x2c2a642c5a51059 0x892585c8ff0a82 0x1d7a66cc0310aca 0x1e5266dc885085a) (w 0x157266ec73d085a 0x1bec0f7455d8722 0x33861fa83e299bf 0x1ce2671c2dd0611)) (q (w 0x339e1c28ce58aa2 0x241114ce98a9a 0x15442e942c7858e 0xe4445d4ceb8a9e) (w 0xafc1864ced910a 0x2e242c641318262 0x15c44634cef8ad2 0x1fc424e4cf19176))) (q (q (w 0x165c032824a99e7 0x96c1254cf58b32 0x33de4f08b7900ca 0xc2a67cc48d0201) (w 0xbac30f4cfb8e1a 0x1d4c217887699fb 0x16641fc85b899ff 0x2fe60088bf89a03)) (q (w 0x2c00780110e39 0x15b2682c8af1a07 0x9146194c499892 0x241648286129a0f) (w 0x62a1e3c5b3078d 0x101c03c4d0981ca 0x343609783089a17 0x18ca687c2bd1881))))) (q (q (q (q (w 0x18044994d118b66 0x9841a04d138b66 0x1ff645587fc9a2b 0x2c007801103ed) (w 0xac439a4d178a9a 0x346e00881f09a33 0x34763ad842f1101 0xbba33cc6790d4d)) (q (w 0x62a177c48108fe 0x1a9e5f1834500c6 0x183a68fcad70c41 0x5cc3214d218ae2) (w 0x150c2cc4d2382ea 0x349e15182829a4b 0xd14694c3571a31 0x25c1434d2b8692))) (q (q (w 0x34be15e83409a5b 0xc22698c02f0615 0x34ce15e8711005a 0xb469acd190611) (w 0x1806300862e9a6f 0x34e61718359186d 0x34ee01480270615 0xf261e583c90c45)) (q (w 0x18121cdc39b083d 0x29a269ec2bd0562 0x34fe1a0834900b6 0xc226a0c2631985) (w 0xaec1a04d4381ca 0x351e13385989a8b 0xa5439f4d499a02 0x353609983089a97)))) (q (q (q (w 0x1eda6a7c219060d 0x2bd43114d518722 0x12e4086863895eb 0x314c68b4639863a) (w 0x35561968d169aa7 0x18826abc3550685 0x26441b34d598666 0x3c00887649ab7)) (q (w 0x1d963bc800b0ef2 0x8bc1de84ab1235 0x14bc29683f104aa 0x2c4059836b06da) (w 0x235c32986ad0dd6 0x8e45f143bd8cde 0x4400581f287e3 0x357618482e30ef3))) (q (q (w 0x44007800b0fc1 0x84441047e190f6 0x238413d4d5f90fa 0x358e2be81289ac3) (w 0xe226b2c5ed0c3d 0x41c3b94d67889e 0x8445464d698232 0x1c5427c87e6951b)) (q (w 0x35ae00780110016 0x3c008800b0fcd 0x6cc02a80769adb 0x5dc3c74d6f8372) (w 0x1ec4084883a9ae3 0x4244114d738ed6 0x35b26b4cd690ed2 0x274413c4d6d9132))))))) (q (q (q (q (q (q (w 0x30ae0088c2a93a3 0x22e26bac2111409 0x175a6bbc8310422 0x2344874d798892) (w 0x234209490f9942 0x35f608c82fa9af7 0x9ec13b804d1451 0x2bfc08c89ac9aff)) (q (w 0xa4c52c8ca6935b 0x156c2f48a9894b3 0x25fc53d860f1296 0x8fc6314a9991ea) (w 0x360611f8d2e98c7 0xa02380c7010ab5 0xa4c1b54d8384c6 0x361e18b83689b0b))) (q (q (w 0x16e26c4cd370615 0x4b40f94d8b880e 0x17d444f4d8d8246 0x23ac0f84d8f9146) (w 0xc2401682eb193a 0x364617082e7060e 0x27ea6c9c08d1409 0x1c926cac29100fa)) (q (w 0x153c30e46978d2e 0x232442d4d978aa6 0x3416148c994ea 0x366e15480d09b33) (w 0x36761a082ff0501 0x17926cfc3310fc1 0x29844c94da1857a 0x26c6934a61862e)))) (q (q (q (w 0x368e12288489a4f 0x6fa6d2c201066d 0x86464f4da791ae 0x9b413380d0993f) (w 0x184c47b83669b53 0x1ae621886b89b57 0x8da392cb8b0e49 0x13613b827b009a)) (q (w 0xc2a1c9c4bd0725 0x2c3a5c5c21d0256 0x60c6644b0f8436 0xc6c18986449b5b) (w 0x90c69f428d851a 0xc6e0c189708627 0x156a69fc1830685 0xd644e74daf8422))) (q (q (w 0x91c1414db1801e 0x36d605082829b67 0x7026dbcc0b1891 0x85c1424db9811a) (w 0x15f430f4dbb814a 0x36fe26e86209b7b 0x17526e0c3a10ba9 0xa843f24dc3947a)) (q (w 0x371e1ee859a9b8b 0xa746104dc98b4e 0x47c0be81d09843 0x179c3fa846c823f) (w 0x373610482fc9b97 0x32826e7c07b0509 0x18da6e8c8d70dd6 0x25dc1b64dd3822a))))) (q (q (q (q (w 0x18cc5b98b649bab 0x16841e14dd78b66 0x283c4b985c50a5a 0x28aa6ecc6b10d66) (w 0x205c4464a2b8bd2 0x2e226edc571102f 0x12ec07f4ddd8a82 0x5940118a309bbf)) (q (w 0x378617182e902d2 0x8926f1ca970ba9 0x235c0e04de58052 0x37a62d587ca9bcf) (w 0x14ea6f5c58318d9 0x37b626e85f91922 0x18c26f7c25d06c1 0x10ac4834df18bda))) (q (q (w 0x37d629088749be7 0x1ce26fbc5ad18f5 0xed42bd4df9889e 0x35e21dac55b0abe) (w 0x100c1c4457b8ade 0x70a506c5d5141a 0x43c6e94d7985ea 0x37ee0f7855a9ba7)) (q (w 0x1bec38581ef0769 0x374c0e246fb8c8a 0x37f625e85288e17 0x132a6ffc6ad06cd) (w 0x20c3204e018a82 0x16942ea4e038112 0x381e6b487b89c0b 0x9e2506c4831419)))) (q (q (q (w 0x17a46ed4e09927e 0x376e44886110c26 0x3122620cc410611 0xcb43f24c498a82) (w 0x19ec37084c09c17 0x96c133859a8cf7 0x175c2da86828dc3 0x113c65a45b58baa)) (q (w 0xc2a65ac5b50d07 0x1ab4082890317d2 0x1f925f4c36b12d2 0x1c40684e0d854a) (w 0xb9c171862e9c1f 0x32566618c949c23 0x1754661cb73192d 0x37c41e78b649c27))) (q (q (w 0x143a70ac9c91aca 0xf3c3104e1796ca 0x27f64fe85fb163e 0x150470cc2b31701) (w 0x29be22a8a6e9c37 0x15fe2bf84550bad 0x170c27985a11629 0x3594254856f13ae)) (q (w 0x9744f04e1d9392 0xa942fa87e49c3f 0x29be5378b669c43 0xcbc2c084df0c45) (w 0x388e2b1873896cf 0x2214148808104f1 0x914712c01510c2 0x14841a28e27846a)))))) (q (q (q (q (q (w 0x38a629586f50c9a 0x20cc715c31906d1 0xc644164e2d90c2 0x218414889d69c5f) (w 0x38a41a58a57002a 0xd8c16e8b209c53 0x38ce18c878c9c63 0x38c66338e311799)) (q (w 0x8d41a48bf30689 0x19347148e311c4a 0x3896290852b0dea 0x3894714c4b3118d) (w 0xaf44624e259906 0x389271ac3091c63 0x38960f281cb038e 0x5aa34ac695055d))) (q (q (w 0xab451b4e378046 0xc645d08ac711ae 0x1ec43088330f92 0x148c052898c946f) (w 0x231c51b81850306 0x38940e98a570922 0x29361488a4c946f 0x24be1b5892f04f1)) (q (w 0x38e637a86b50c9a 0x2e84297842d0f6d 0x1ab435988d712e6 0xc6403e8b2c9c77) (w 0x20cc3e48b2d8522 0x28dc00a88c710c2 0x14aa51bce2503a6 0x25cc57f8c2309ca)))) (q (q (q (w 0x1ab435988d7134a 0x20cc3e4831906da 0x231c1448e3d90c2 0x38940e98a371c52) (w 0x8d41048274946f 0x5c408283450616 0xdac0e081c30696 0x9d635a864d124a)) (q (w 0x34aa71fc2171929 0x2634720c243030a 0x1c8a71fc8b31c7e 0xfa42eb856f09ea) (w 0x14bc4608421086e 0x1bd4398852b0a26 0x5403e829104ea 0x218446387c91c7e))) (q (q (w 0xfa650588731162 0x3902391c24315d1 0x282c49a898d1166 0xa9c12d8d2a95d3) (w 0x390669988c49c7f 0x39044c681851c7d 0xfa45748a0b1166 0x15ae1c5856a87d3)) (q (w 0x28dc1f4ce2907d1 0x2ba63af8e2503a6 0x367251bca370ebd 0x3676617823906ae) (w 0x2c00781f10619 0x1aca712cd190022 0xa841b688c116b2 0x22cc1878d9d0512))))) (q (q (q (q (w 0x108471f85d696b3 0x14bc0b8856f1182 0x25cc0e086130a26 0x1abc35988d711ea) (w 0xa4403e836d0d5a 0x1f247128b59002a 0x79418784b31166 0xa1c052852296b3)) (q (w 0xd5c11c89c7042e 0x367612f81b6938f 0x7040b88d2b9a56 0x1f41b686ad11ae) (w 0xd5c4e380150522 0x2d6445787c71a0a 0x271e0f2830f0922 0x2182695c3571a55))) (q (q (w 0x343c3fe49c7938e 0x10b444147fd9a2e 0x38a6295852d0966 0x1bd435a8a1910c1) (w 0x1ff463380151c52 0x14840e981c71906 0x55418789c70396 0x2ba451b832b02b6)) (q (w 0x65c1b447fd8ebe 0x25cc3568aff0a56 0x271e34f87e9137a 0xd2251bc09d0a45) (w 0x23023c4c3430f12 0x15bc2df82890bae 0x23d4356861306da 0xe3c33688d70842)))) (q (q (w 0x4640bb85bf837e 0x20cc3d387c90632 0xfb448d4ae98966 0x246e57488c687db) (w 0x1ff40eb81db10c2 0xd2c64189d695d3 0xa2414f8d190682 0x263412180910506)) (w 0x24d450584b31166 0xe3f918e 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,657604719695413264),(10,1425454),(12,1139547609419415733),(15,62871522110311706454532236),(16,109961297395849),(38,11143175519600959127590),(85,927837191354318991),(86,963870386419859607),(93,1026937277166215368),(96,458091013175300982749267083404),(110,534854176828936409132123234440),(121,175934276116540),(127,15052993570294320398402),(133,1585333595798167632),(137,2951834876848101343246),(143,5903674262249740066958),(148,1044962122311057582),(152,1094475325906346131),(155,824246153117778006),(157,1010189298781407367250928271426),(159,9335146994218279608473),(160,1017924578943811722),(161,1099011912359174291),(167,1292563883072307222),(168,2066283061724846440470),(198,102265185861787),(199,7822338331537795268742),(222,1094477526070411403),(247,2900067),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,95117554827398),(255,99515601338502),(259,136355885244595),(265,11807055738833969094712),(266,10847144912192706764806),(271,8523413684433464967302),(272,126456052433063),(273,126455515504774),(274,126456052375686),(283,163830185680906),(293,837765199746654346),(297,133606166216734),(314,8782746403573205529156259024199694),(326,8295805143538884275084386078416930),(343,168228769128466),(353,837769598330101906),(354,1089971177462849682),(355,73148498426727470214791335),(362,3579082725447916797974),(375,7859263338288086687922),(393,842270998598623371),(397,64684431138816591129526358),(444,1044962121035997319),(445,14794739153262386675778),(455,3579064711049407315990),(457,1585333595798102089),(458,12027736546106405347334),(459,12027736550504451858438),(461,7674777890850203615367),(463,12618036865563303231567),(464,1085497817962438868),(469,69520909405732027682111622),(474,891425031574052344718489354278),(478,3200293065054567012813739536248985118822244366),(481,139104060145757),(483,9335137965575863779358),(484,136903225057464),(495,1085497266327126161),(500,2810231486197280904762549347739489716723703825),(502,16617053870286204615802296783639691277),(504,846779546028318867),(508,15168282794),(542,74962256293719262833090758),(556,1067481219825541326),(559,1080987070167130256),(578,133605831155925),(583,9150670557827942441133),(590,1099011914909532372),(591,14564352151),(603,122408203798455938494070850),(611,1139547061408456877),(613,1139547611231699126),(617,9187573055923462873301),(618,29319698144468333356040209),(620,9335174029561080512725),(621,136905573728345),(648,138553499295900),(649,1585329197751664657),(650,1489759289743683247312242387753747607716418384246697304209),(671,55497297272978710892022359770565558278),(673,16242229475),(674,136355885326525),(676,132506319446221),(686,13208337187767973437478),(693,127558852329543),(697,1121529911972389045),(698,164713781428663573040849641862955673337890),(700,2271889873848535090615370251567138),(701,1085481321462112361),(703,1085494517279621265),(706,8523350641186648252554),(707,136355549880550),(708,1121530463741853880),(709,136355080093896),(710,136355549880520),(718,139104597008557),(721,3579082724901046706193),(730,75264524628591471362441389),(732,1135039063399170220),(734,837771247530205330),(735,5111466830929426054237727465095190),(742,8892272006913349509262),(757,204517015191604),(768,9335169527061367193780),(769,1117027414004367540),(770,1135041812513849524),(771,1135043461982617780),(788,9335142504911968256201),(795,14351864145614343323654),(796,4464580488031405129753),(797,14499438098204019736582),(798,14647012050793696149510),(799,14315123789751604543522),(800,14942159955973048975366),(801,15089733908562725388294),(802,15089887040847405711394),(803,1508763056686546982),(804,3023169),(805,235851754471504),(806,3547439),(807,91583030719768198914498574),(808,3350793),(809,3481873),(810,3514641),(811,3547409),(812,3318037),(814,13577312604388730871887),(815,3449113),(816,226503757856816),(817,3547417),(818,1589819052812132374),(819,3416349),(820,2951834874649078087697),(824,1932088225909227534),(825,1585388571379564624),(826,15532703509395867631641),(827,14647165183078376472610),(828,11695686131284848214050),(829,2434136767347830231678982132613144),(830,3187043),(831,846779546028261515),(833,1085492868750647441),(834,3186987),(837,1121530463943147702),(839,3481903),(841,34155991687194967395319822),(842,19949194714727321077628934),(843,3055923),(844,170980568432728),(845,2548015),(848,3547447),(849,2434136757675242939008448914014232),(851,7490224873471770607772),(853,80273610948675),(858,3547457),(859,3252551),(860,279804675676878529799840661570),(861,14647165200672710262850),(862,14942313105852063088706),(863,711649014735487006),(864,1121523315976560841),(865,193528073035868),(866,12064621030353373036610),(867,1035908187906162790),(869,9335151509363786260680),(871,11437373169657520209951),(872,103366643785882),(875,126455515504777),(876,3579082729849721643039),(878,3514711),(880,13557440685),(882,3383643),(884,133050705985670),(888,100949475365906288218857546),(889,1121528814205984976),(891,1080944184179867760),(893,59485386977857125842259524010826317858),(894,2941281),(895,2941263),(896,1400676665629884454),(899,1094504467327066318),(901,7890565457472276351061643988418570),(902,1612380482799722594),(903,100949106403997718168330257),(904,1094477526137757862),(905,11437526291494759243798),(906,702641815480746012),(909,202866405605456),(910,1116972981198831736),(913,846779546028187787),(914,112736502093620529255030818),(915,15838961803),(917,1589832797848731696),(918,130304208896135),(921,1035941177416278159),(922,125356406628524),(923,1085489020191482032),(924,129757540368588),(929,1121521666105204940),(930,4169432588351825117201),(946,98967590469656),(947,8965964399367460831366),(956,1026919682631098506),(964,9298001285247925452954),(965,11437373169657520111641),(981,73450766964290802591318220),(982,9187528014429429596364),(997,1121521666105114777),(998,914332989542064274),(1000,819735405792378934),(1002,102264380407942),(1004,80273610948672),(1006,1896081970556502072),(1008,113261778665550),(1010,117659825176662),(1011,1008886590141939808),(1012,3383607),(1014,1288077325875011613),(1016,133605831188693),(1018,133605831123122),(1020,2914918868503522131982),(1022,41875712459470191030471676306249228375),(1023,6899902035466106880046),(1024,2066283061724846432270),(1030,1139544312226742453),(1031,4169450602750334599185),(1032,626472924476854022259514900667),(1033,8966153550553824026798),(1035,9003105600339402604630),(1124,1080959577744613423),(1125,12322934001327489499206),(1126,125359158403281),(1127,9335174032309725266120),(1128,11142049619144025038865),(1129,3383655),(1130,1445712661903589414),(1131,3383583),(1132,2629919),(1133,176473696845846),(1134,2398328957551734112278),(1135,3247018808625449869326),(1136,2941231),(1137,9150621011627119288416),(1138,1445681871819456526),(1139,2398346971950243594262),(1140,9150666047626010296409),(1141,846779546229465235),(1142,3579082729848245256240),(1143,2941215),(1144,157784281120816),(1145,103366643826715),(1146,3449209),(1147,3088705),(1148,74962367014717751138255046),(1149,4464634540573453647920),(1150,3088753),(1151,133606233923782),(1152,1026940026482163865),(1153,3383599),(1154,4464580493531446706232),(1155,36574175471427284195803161),(1156,4464634536726706651192),(1157,13872496542763753201752),(1158,2892063),(1159,34155733486838173420216342),(1160,3088695),(1161,534850550051355962556565028998),(1162,139102986518701),(1163,3088743),(1164,66497229585940075653529739),(1165,623996739915974262897808957505),(1166,3481959),(1167,1026940026280878283),(1168,1116994972370542679),(1169,193520556769363),(1170,3547423),(1171,238046348001294),(1172,32946918275615548856664098),(1173,102816082608270),(1174,11142297321521979711530),(1175,792372905941800154085466693646),(1176,124828527693181698831540238),(1177,1139544862318100653),(1178,828762948495417479),(1179,1008889887535603799),(1180,103366643761179),(1181,1441214007528063023),(1182,1080949679992873053),(1183,2482463),(1184,1139544311555645621),(1185,157236404150286),(1186,106393368057717874364260432),(1187,124523824041332732282282032),(1188,1094477525801844870),(1189,11437526296992653131814),(1190,1135043461982617785),(1191,968384434159337639),(1192,3023207),(1193,9187577559523492823249),(1194,36574175493949131160223792),(1195,129754184671371),(1196,132502896615563),(1197,166578092195854),(1198,102816283074587),(1199,139104596893867),(1200,139104396050640),(1201,2028478670243140771177216585777168),(1202,1121523864993988761),(1203,1139547611231568050),(1204,2398346971950243561486),(1205,139100905775168),(1206,12684861504),(1207,1139513522008596634),(1208,963850593868234838),(1209,3514721),(1210,2892097),(1211,176478126571600),(1212,3481935),(1213,3514703),(1214,1508732266602610702),(1215,3449143),(1216,157786428899408),(1217,1288072926217846801),(1218,3579082726550717153306),(1219,1008910232930459744),(1220,123157987172448),(1221,3579082725450198777904),(1222,138548264124550),(1223,1139536065151606984),(1224,1445681871819423758),(1225,11806425149669825175577),(1226,2629943),(1227,2398324453952576495638),(1228,2810167),(1229,1292563883072208918),(1230,16980418780),(1231,3449175),(1232,2810143),(1233,3247018808625449877526),(1234,3383639),(1235,238048629981240),(1236,1022417731398590602),(1237,8486326530506415587462),(1238,3209981194295308443674),(1239,7896026205551691227270),(1240,1891538234929102862),(1241,26599578134329822517215302),(1242,1117010367546572857),(1243,1040432131183337622),(1244,9150593984536427307062),(1245,2892119),(1246,3514655),(1247,1117015865104793657),(1248,14315123807345938333762),(1249,16980418748),(1250,16912908460),(1251,6308069573702868923376358681468957),(1252,1139547611231617208),(1253,133606032556210),(1254,16309330098),(1255,103366643826827),(1256,1589797059895312398),(1257,1589797059895279630),(1258,29319845686878681667256334),(1259,3579082729848245289008),(1260,102816149790886),(1261,129755929600175),(1262,1139547611231699122),(1263,1855549574715473976),(1264,133606502359210),(1265,2398346971951317434382),(1266,3383631),(1267,1504253408201793550),(1268,1135044010932306022),(1269,12322934001327489499150),(1270,1139547611231748312),(1271,2744607),(1272,1139543210634641553),(1273,2941271),(1274,3247018808627060531226),(1275,1139544312227045589),(1276,1040432130981970062),(1277,2398328957551734079502),(1278,76473745650164369412513973),(1279,121508115734677),(1280,116560246309013),(1281,1008892084880662555),(1282,1771099121151404851214),(1283,9150670557827942875312),(1284,16711983288),(1285,842274297670213779),(1286,8892357585753643548848),(1287,3481969),(1288,1914091971287842864),(1289,30225064149931420949954570),(1290,13557538989),(1291,1135039063399211180),(1292,1441187618644942865),(1293,136351858475181),(1294,103366642786347),(1295,102808431255595),(1296,102816753819802),(1297,842269899086995598),(1298,16926990841658739207225358),(1299,2028448957264014187361744988487686),(1300,16616688737389691836617105506075492358),(1301,1693488165703065656),(1302,123159665295391),(1303,455616342022563348727372857480),(1304,119306676412550),(1305,2398346971951317467150),(1306,175934544551992),(1307,8265105211560008229007),(1308,1116976274834137143),(1309,139102986395821),(1310,1085492868750647503),(1311,11142297321521912561678),(1312,13872496542762075086873),(1313,13208332681418425950255),(1314,139104060145781),(1315,15167873163),(1316,15167496235),(1317,15167774859),(1318,11806461178466844139537),(1319,927803650880184337),(1320,139104396001450),(1321,139102985822317),(1322,1103505068840812700),(1323,102816149790862),(1324,36574175493948579860906031),(1325,1139544860908806325),(1326,139104597450972),(1327,1117027414004408500),(1328,34154552728568326877552662),(1329,2398346976349900914710),(1330,139100838338653),(1331,139104060407989),(1332,103915594293390),(1333,111230510303786039700488240),(1334,626464154967882281909660164144),(1335,626470506366937860168507170961),(1336,1080977166776803345),(1337,1080959577744744497),(1338,1080943079768596527),(1339,1116927895785627673),(1340,1085494518957596873),(1341,3449191),(1342,1026942225639637192),(1343,74962293209726508034818248),(1344,851282596235452572),(1345,1121521666642092236),(1346,6973711533054597242934),(1347,9298280542513307254996),(1348,13872496542762007986201),(1349,102815746965555),(1350,31435871654542306642878486),(1351,101717040849048),(1352,75264635363109006095352008),(1353,1139547609687875765),(1354,716156463526002742),(1355,1085492869623087313),(1356,8539496118570289373311757392994342),(1357,1094477526070509718),(1358,1094477526070542490),(1359,129755929501835),(1360,132505111208081),(1361,73146948904729977818603690),(1362,3579060207452397428761),(1363,8929070911221921120426),(1364,569517707998579937309006938246),(1365,12618009843415447429145),(1366,1585320401323089945),(1367,1540278906014359574),(1368,6715398548333900587023),(1369,9150404751430072582169),(1370,8154384215269987958920),(1371,3247018815222519644182),(1372,18112759891526742782501742838389424141),(1373,157786428899416),(1374,3579082729845963309078),(1375,1288077324264357913),(1376,1094498968359362743),(1377,247614305056154502556540813318),(1378,134156727935186),(1379,3209985700644520189966),(1380,36574175471422335386845231),(1381,842273746773524627),(1382,1121528813870252208),(1383,188572754444368),(1384,3579064714900986707990),(1385,72846488431799447537066040),(1386,1026944424662892697),(1387,134702725243050),(1388,1094477525802115206),(1389,3579064710499651502097),(1390,3023201),(1391,1099011914909311159),(1392,12988012083498749386766),(1393,101167352135815),(1394,9298240001317547622554),(1395,1121528813869989969),(1396,41875712459470191030566256297074499671),(1397,5866758253904959512715),(1398,3579064711052628934726),(1399,12359710381037968343054),(1400,13577312604388260962352),(1401,34156139369260889183813712),(1402,12987629351754437238876),(1403,13208413754460270772294),(1404,1035929081647349934),(1405,237501021913168),(1406,4169450606599229603919),(1407,1288077325875011610),(1408,35364769950886800243834932),(1409,3579082729849721864214),(1410,950360688727310483),(1411,1121529913046130869),(1412,7896134317234737184967),(1413,8966162581944348033224),(1414,8560329705974331457736),(1415,1040455772629491847),(1416,74962256293719262832951494),(1417,1121530463808970968),(1418,1139547611231781084),(1419,29319845718421472788291606),(1420,103366643654795),(1421,1117015867252736089),(1422,1441218405574606873),(1423,131957033582792),(1424,102816284008602),(1425,134702725242923),(1426,4169319985712931749905),(1427,1288077324264382489),(1428,1094475876803010707),(1429,8597223194669492920498),(1430,36573216069575573500059665),(1431,9187518998433074962585),(1432,3247018815222519644185),(1433,75264598474125007253782681),(1434,132505111232685),(1435,3579082729848245289016),(1436,9298253519815964197066),(1437,1508749307959001105),(1438,1121529912375042229),(1439,134702725243034),(1440,792729753094414482),(1441,1139543212044173516),(1442,1020159315771765876592269074488),(1443,103674724075314193145274424),(1444,4169432579004432842800),(1445,139104395952309),(1446,544757697290793403921059741836),(1447,129757540491469),(1448,129757540491470),(1449,842273747780214938),(1450,133606166577322),(1451,139102986281117),(1452,1544923138975961630171492168611061201161534652416260579345),(1453,102816283836555),(1454,1008927826257715356),(1455,9335137996365880893652),(1456,127008760471591),(1457,1932097572630626384),(1458,1139536064882999453),(1459,1121523314298642585),(1460,4464548965583463874585),(1461,1094507216106086601),(1462,1103485275349622938),(1463,7674498634683864121393),(1464,132506990485703),(1465,132506990485680),(1466,235859270705244),(1467,76171477315283916290687186),(1468,133606502359242),(1469,100067639132214),(1470,1139544311555875029),(1471,65289410679057909309161617),(1472,1139544311555596466),(1473,1139547610761617589),(1474,164713282907295635618136637487778894250018),(1475,75264229494205337832972438),(1476,127008761258150),(1477,1040432681274515591),(1478,623996742240588306150480822446),(1479,1135043461982617789),(1480,132506990739537),(1481,132506721845329),(1482,1585320401054597195),(1483,157240564899854),(1484,132506990280785),(1485,103366643826861),(1486,176478126538832),(1487,139104597278893),(1488,1288077325875011598),(1489,235851754438736),(1490,1094478076094898330),(1491,1121529911972421813),(1492,1026942225639629000),(1493,1121529913046376658),(1494,4685796232026425186603036470329518),(1495,1139543212178481356),(1496,109962371137673),(1497,1094477525197996179),(1498,8965964399369138708614),(1499,1099011913835520147),(1500,1026942225236975816),(1501,1540340479873966102),(1502,117269494144196338226946082),(1503,14942159955973921529862),(1504,1026944424931295389),(1505,122105197422654854925770786),(1506,102816485294234),(1507,1094478076094660755),(1508,1012671525831125987457279295522),(1509,1139513521471725722),(1510,103366643802266),(1511,133606166700245),(1512,1085463729074946190),(1513,119311374639250),(1514,8486322025257252274310),(1515,1139544860908757171),(1516,124258639757450),(1517,36573843430029008950460454),(1518,8117414157133615882380),(1519,7637771781922016583734),(1520,1121529913046163637),(1521,103366643761299),(1522,1085497266528559277),(1523,157232243384334),(1524,455617245211614282398937899022),(1525,1950150451093954574),(1526,1661885444017373222),(1527,571996609764109550677930729494),(1528,12483723436),(1529,1135011021960126620),(1530,98416425255046),(1531,8966135548799832473746),(1532,68915413334124900717248646),(1533,67707557569739948162424879),(1534,1040455773166289031),(1535,1067476271821914268),(1536,9335151502765642449052),(1537,5132053817913626361665721742885019),(1538,15369437304),(1539,1950085030084952102),(1540,279805884750272098667825020966),(1541,127008760782983),(1542,9335169526511208620205),(1543,1099001468475031648),(1544,1121528813870399654),(1545,1139531665762648237),(1546,9335174031210079281335),(1547,1121528814205796553),(1548,62266542610596735996182554),(1549,927828388952268815),(1550,927828394320977935),(1551,12322888959833724805134),(1552,13577312602188029632529),(1553,12617969311018801094687),(1554,1585329197751664719),(1555,132506319167658),(1556,5571209475025610727438),(1557,133056209256620),(1558,125356809289900),(1559,1026919682899566764),(1560,846779545692659851),(1561,846779546095444138),(1562,846779546095444141),(1563,98967590518814),(1564,75263159357832243644145800),(1565,12081004608),(1566,8892118868581959295122),(1567,824256600088977543),(1568,76171477315281164491440278),(1569,87419295309888),(1570,4464634536726975152184),(1571,102816283992218),(1572,8966158068998334627974),(1573,133606166544550),(1574,1035945567341568064),(1575,133606233923750),(1576,76473745672655979001831570),(1577,102816753819818),(1578,1860043827621675046),(1579,76473487157030168680571050),(1580,121510397894802),(1581,9003105604190109843602),(1582,76473561196211341052076178),(1583,65289410570967669760229511),(1584,968374537145409671),(1585,139103389049005),(1586,139103388950701),(1587,842269349196808334),(1588,138548934877277),(1589,1117025214175510701),(1590,8892375604000980631728),(1591,36574175471427282584936465),(1592,123157785837661),(1593,1860030631871332366),(1594,139104396050608),(1595,9298276039463032750258),(1596,846779544618786955),(1597,1139547611231781052),(1598,1139513522210095274),(1599,6899802946929194852494),(1600,1017926778034184330),(1601,138553498763357),(1602,1139541010067357750),(1603,123709286932626),(1604,1040428282691043463),(1605,1040455770549117063),(1606,15839346731),(1607,1139547611097161909),(1608,1026944424327389329),(1609,96768768532615),(1610,828762948562706598),(1611,9335115476167445512380),(1612,132506319184045),(1613,8265100726655300206736),(1614,134702725243019),(1615,1067480117562171565),(1616,1585329197751697487),(1617,1013431425616298014),(1618,13577348635934797389872),(1619,111225640025577860217970735),(1620,8892141388778314014750),(1621,134705611301043),(1622,65289410570967669760229521),(1623,1121528814205984944),(1624,9335174030106943537182),(1625,139104597450940),(1626,75264524628591469214933137),(1627,1139544860908757149),(1628,133606166700233),(1629,1089994265327247447),(1630,134704335896755),(1631,1080981022584717456),(1632,7896161342680993431751),(1633,76473450484243693716340912),(1634,8929061902373466046630),(1635,626464157735231702525732356240),(1636,846779546430816403),(1637,1121522216330772632),(1638,6936818041062713122950),(1639,134702725243055),(1640,139102986543292),(1641,9187582055974079889589),(1642,65288783476248604570755208),(1643,136126905203972540194209550650157849239558),(1644,128106460790951),(1645,1135020365459497041),(1646,7600761199081552486428),(1647,3342435),(1648,114912791191690),(1649,851281496925184150),(1650,125909249671372),(1651,15369781454),(1652,1876174),(1653,16175112368),(1654,1135033563759697991),(1655,1117024664487215270),(1656,1135043460975173737),(1657,1099011914909589718),(1658,1062973769357050028),(1659,8966180596340978229422),(1660,1103480874954039442),(1661,108205650081569638412247138),(1662,1121523863249158325),(1663,8265069165717538734161),(1664,1135039062660710570),(1665,1117018063994454136),(1666,136351522848888),(1667,103366643810479),(1668,711654513434615946),(1669,1067447680156934282),(1670,968375087236792473),(1671,76171477315281164759933111),(1672,1139543211641372845),(1673,76473708765689468830515373),(1674,1067456478330634413),(1675,15235186860),(1676,1026923531660058796),(1677,8412526040113690525830),(1678,1089984369185923153),(1679,9187451429043555442858),(1680,13872496542763753201720),(1681,123615100178952994481725446),(1682,133056746537130),(1683,1085463728873529489),(1684,8412566580757748146333),(1685,564567155734118747376083746964),(1686,788223404419457159),(1687,1094478076094898346),(1688,896317493198766215),(1689,1094477526137757831),(1690,8412557571909225906326),(1691,68915671629080378624761991),(1692,9334903784443359772702),(1693,101167351849095),(1694,9298262511619103187123),(1695,846779546229514387),(1696,851276548451647627),(1697,828762948696760467),(1698,846779546565165203),(1699,124256693625002),(1700,1135039062660751530),(1701,5829819707764255350814),(1702,968375087236792467),(1703,1040432681274720431),(1704,7600770183740147687454),(1705,1022419932166848682),(1706,1121521114201645228),(1707,1139513522210095258),(1708,9187577545775906193560),(1709,19647258430254539801411598),(1710,564557786411420262863350186122),(1711,8486430115490425069607),(1712,1616818657659502606),(1713,9187564043226314096814),(1714,1139547611231748280),(1715,8892357580805304287377),(1716,963870386016215063),(1717,8412724202895677030493),(1718,123157383315552),(1719,544755279439118145865691332752),(1720,102265050619931),(1721,963872585443115031),(1722,31131869213123432016953358),(1723,9150620988537844391975),(1724,10551794345579810906126),(1725,12322780866295170981919),(1726,11437373169657520111647),(1727,3367548648892260790728930442054176270729756678),(1728,1094478076094898349),(1729,851276548451680422),(1730,1441214007528095791),(1731,1441187618913443865),(1732,68915671629080378624622727),(1733,1135039063398908045),(1734,968367938397724810),(1735,134705208270944),(1736,134702725259445),(1737,2914801762269296582678),(1738,2398328957001978265617),(1739,16711983320),(1740,837769598330101899),(1741,594274089419844137426158207116),(1742,66497856833793073716871316),(1743,9187406391946964574286),(1744,1099011913835569335),(1745,136351187296376),(1746,136351858401432),(1747,227051231723542),(1748,8744693534779314937998),(1749,36573843362462369485094960),(1750,846779546430840979),(1751,13208337187768711438383),(1752,9335079424828491841675),(1753,96768768458891),(1754,932341891634380939),(1755,8523413693231168536719),(1756,1288072927291629594),(1757,932345739992227975),(1758,1121530463808970936),(1759,1121530462734844057),(1760,8892380109249002995888),(1761,8892393618398617657520),(1762,8892294512816187367510),(1763,129756265291946),(1764,132505044361386),(1765,1094498968627724434),(1766,1396207697397170198),(1767,96768768655375),(1768,1292595221972615247),(1769,117570471175457090184601610),(1770,3579082725450198745136),(1771,76473450448192904250106013),(1772,97025631923314147166126128),(1773,930995593641541237308813656120),(1774,133606166569126),(1775,1010195645752699359689353789506),(1776,57128423450335020332531856),(1777,8892393618399490113712),(1778,126456052375695),(1779,227051231723534),(1780,9335174027911678861465),(1781,75264524628598618456662192),(1782,5132066197918555916760076021604497),(1783,851282596235403420),(1784,1139547611231649980),(1785,36574175471427284128694297),(1786,117658415185998),(1787,1139547611231387821),(1788,8892393617298904694929),(1789,1612483287136919590),(1790,12987052816778924785737),(1791,1855518784631537712),(1792,1139547611231740086),(1793,122406174417886809864421391),(1794,139104395854000),(1795,7896026205551489368087),(1796,1292559484488859662),(1797,9187442420744721891414),(1798,8892294512816187121750),(1799,62870636653085369849487502),(1800,139104060121269),(1801,9335137998564903846064),(1802,76473745663674069051441309),(1803,76472970814850733650313416),(1804,1139544311555612853),(1805,1139544311891157173),(1806,61149619872303442622764128263282851888),(1807,1094504467326804141),(1808,626471715551056920128569614422),(1809,8707912668511504793767),(1810,8412557571359268765846),(1811,11142968440888914960401),(1812,106394622638942783038742545),(1813,1441218405574606903),(1814,1441290431438463036),(1815,8855256877040736411705),(1816,138551015956659),(1817,6715317470896962609180),(1818,1135009922784092310),(1819,65288783413194361027068039),(1820,106694603356864672004694030),(1821,6511163561824520722253077811437582),(1822,623976791754340240355958120496),(1823,23021416385290413956956428238606529313701230207041),(1824,1135009922784092295)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2084689,get4 s2084689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2084689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3682320c6411785 0x364424a8e4388c2 0xaf41848789020a 0x2240b986409c8b) (w 0x70c0df89d70106 0xd0c08282c90696 0xd120b9c3090f12 0x391e135864184c2)) (q (w 0xd8c50a83e10a45 0x2b92724c249068a 0x87411f8543184e 0x2634095830b1a32) (w 0x39140b982b11c92 0x1bd43758925134a 0x5450584910a56 0x1fec45988b110e6))) (q (q (w 0x38fc64187c90f4e 0x41471a41738966 0x14ac37a8925037e 0x1f240b981711906) (w 0x76c46381738966 0x1ff4574886103ae 0x38fe641852a95d3 0x5c41568a210f11)) (q (w 0x4644e385bf05f2 0x1e9c43084b3061e 0xda41a586d0938f 0x218471f86f50d6a) (w 0x380c51188189c8b 0xa24116807b03f6 0xdb40e08613069a 0x1ad449288f506d2)))) (q (q (q (w 0x22c443986f50dda 0x44471f824d0ff6 0x389472281710b7e 0x1f244e388330656) (w 0x12cc43088b30f4e 0x2ba40aa88c7061e 0x16fe3fe81db03ae 0xd0a3fec07d1409)) (q (w 0x23640e04987930e 0x16fe2df88a2938f 0x288e1b783730931 0x82413982850029) (w 0x1a52139c28900f6 0x1b4234ac1ed01b6 0x38245d04ae986ae 0x391611f87349c7f))) (q (q (w 0x1ec4d28bbb083d 0x2eee1b589690d5a 0x52644c0a51911 0x392e14482911682) (w 0x12c4255843301fd 0xc5414c836c9c9b 0x4640a78afe8533 0x36766ce8344829f)) (q (w 0xd42727c4a913ad 0x1b141ca46798cf2 0x39462718ab68d8b 0x2314729c2b70e69) (w 0xc441b58679049a 0xab419f814f1c96 0xa643fd88b31162 0x5c457f88d70d5a))))) (q (q (q (q (w 0xa444684e4b9066 0xd0411a8245002a 0x2bfc337868f1c96 0x60c0d0883302e2) (w 0x1f240ed875f032a 0xd5c39a48d183a6 0x38fa725c8b3068a 0x5471fc29100fa)) (q (w 0x392c11a8e55848a 0x74c3e481db0ebe 0x392c15b88c49c97 0x395e1ab89c49c97) (w 0x396e1a18e5986a6 0x234646888331c96 0x18840ae8d2b1a31 0x2a0aec32f1412))) (q (q (w 0x15c0db4d2b9a56 0x39044c64057868a 0x39061978a0b030a 0x15a725c07d12d1) (w 0x3f4695898d1a52 0x2824158815d1a7a 0x390472d832f1416 0x280202bc5bf11a2)) (q (w 0x576310816b0bde 0x166a468c54107f1 0xe445214d298b5e 0x39060768bd29a57) (w 0x12641c483e51585 0x541c583c5041e 0x16c2f7867f083e 0x62c1628209008a)))) (q (q (q (w 0xcec17082fd0d4e 0x396e156833f01d6 0x934169822b07d9 0x66c1b58369033a) (w 0x27120cdc34b06c6 0x17c40cd8341047e 0x1fec458887302e2 0x396c46286210f4e)) (q (w 0x12c425586210c46 0xb5429584210952 0x28242488c830a46 0x199c08c87fb1162) (w 0x19b44cf897f0cd6 0x2bfc46b86eb0d5a 0x572115c1711066 0x15a42b68615005e))) (q (q (w 0xa4c460415d8bb6 0x2d0465a801505a7 0xd2c1b1836b04c6 0x8ac2df43ed8682) (w 0x22ea2b4c1c700ae 0xa4c10888c1195e 0xd0411c8261002a 0xdb41b482890696)) (q (w 0xab44bf86ad1afa 0x2bfc0a7866d11ae 0xc3c1988833138a 0x1f240b885bf0ad2) (w 0x12a45814569838e 0x17c45d3862108c2 0x34b61228d2c9607 0x396e2ee85df0d15)))))) (q (q (q (q (q (w 0x5272ec6d10e69 0x98c6574e5f94ae 0x5dc0a74e6184d6 0x5410888ba9cc7) (w 0x82401c824502ba 0x66c17e898d068a 0x12ac15682c10c42 0x1e2472484a90962)) (q (w 0x1ab43758b030a56 0x235c462866712fe 0x1fb416a866b0cda 0x22c4439849102ee) (w 0x4640dd87a70ff6 0x12c42138ad09c93 0x320c7244e65871a 0x1e241568e629c93))) (q (q (w 0x794724830f0662 0x15a441987a70376 0x2062731c5bf00ae 0xdac14882890506) (w 0x193471383450696 0x1d7c29686f50d6a 0x14840eb8cdb1906 0x15a473187c90396)) (q (w 0x55c59e41cb80ae 0xcbc15e87890612 0x4ac030898c8ad3 0x389e50583090682) (w 0x14ac23884b10335 0x1bac1f68c830a5a 0x235c56b86670d5a 0xcf40df86210cd6)))) (q (q (q (w 0xc24713810502ae 0x21cc1978a0b1412 0x5c43d387fb1162 0x38c40e387c903ca) (w 0xcf611f8d288337 0x72c0cd85691189 0x2c0a02bc5bf00ae 0x15c430419b8662)) (q (w 0x72e052828680af 0x37321f6c2911c95 0x11c61a48281055a 0x1f9a02bc0571145) (w 0x261c18481850256 0x2aec3f645699416 0x16fe45f87a10966 0x1fb45d0807d0e79))) (q (q (w 0x14ac4868be6930f 0x24364dc878d1562 0x1d72558c4b30a55 0x3736714852b0966) (w 0x42e3d28cdd0215 0x29c43a7842b0eb1 0x337664e800e94e3 0x1d7a55ec1771579)) (q (w 0x8d443088331caa 0x7940d681a3068a 0x10cc5134e2780ae 0x389c0ed85109c53) (w 0x1442713c7c900ae 0x68c1a14e4b83a6 0x398e2888e55835a 0x389e02b8e4b1c4d))))) (q (q (q (q (w 0xcbc602823f1a31 0x6b41a28e270c12 0x1d7a602c0570346 0x15c7138e4b07d2) (w 0x2d644634e6783b6 0x399c0aa88610ebe 0x15c72581db180a 0x15c2888e270562)) (q (w 0x15e45180571cc6 0x2d6618b810d14c5 0x120c602c3cf09c1 0xa0a713c6210c3e) (w 0x398e11c8e4b853e 0x2512733c09703e9 0x2acc3b44e6992ea 0x29dc3b64ab39472))) (q (q (w 0x8242b54a399472 0x35a408687628ad7 0x8fc6134a778922 0x39b604681c29cd7) (w 0xb123bcc00f0ef1 0x60c0d18a931be2 0xcc43104e6f86b6 0x53c3e14e718bf6)) (q (w 0x1bd435a893b105a 0x99c06784210a5a 0xc3c0b087351266 0x31ec049805509e6) (w 0x62c2f68df11392 0x39bc4e182c503ca 0x14840b8833b01d6 0x39ce02b8e71055a)))) (q (q (q (w 0x1da722ce711c89 0x3407b81b70b56 0x37c431982c504c2 0x39de4e18e5c9ceb) (w 0x53a73cce7106b6 0x1ecc40e89c9061e 0x5c40758e73058a 0x5439a83591cee)) (q (w 0x15c73882ad0a42 0x20ba73bc4a91b2e 0x15846014e7b9c02 0x27d43e285ed1aca) (w 0xeac20f838b1cf6 0x1c04987cb087e 0x1a9c26f84d702c6 0x39cc0c589c303ca))) (q (q (w 0xcfc19d80eb1cde 0x300e02b852102e2 0x1272722c9c31c89 0x2d9473a4e738bda) (w 0x39f45b28a929cfb 0x39e61a28e7909be 0x39f61ad81db1386 0x31ea73fce710e69)) (q (w 0x20ba5ffcdf117fe 0x1bd449287a30fda 0x16ac31984f30a56 0x391426b8bff0f96) (w 0x3a0602b89c3068a 0x371a73fcd971cfd 0x371e50487cb0b56 0x371a741c4f90f45))))))) (q (q (q (q (q (q (w 0xd6419c8e7f02c6 0x300c02b8e7d1d02 0x39e273ec0151cee 0x14843df835b03b6) (w 0x135c5ff87c49cf3 0x39161a28e451d03 0x275c65882930f85 0x13e4722834b06b2)) (q (w 0x300c73e8e790f0a 0x39dc02b8521002a 0x21742798df09807 0x2e8446b86eb0a56) (w 0xd6c0ed874b00fa 0x1fb427c8aba9c8b 0x207472287911577 0x5473b8c030f66))) (q (q (w 0x38fa601c0570a42 0x39bc1a28753046a 0x209402b835b03b6 0x39164e4889e9c7f) (w 0x2ffc15b83591ad9 0xc3c72284d7113e 0x209471f8a03029e 0xab460187bb10a6)) (q (w 0x300e02b8521002a 0x18cc71fc2610ef1 0x39541a089c31526 0x8fc3bc4e4586b6) (w 0x365c73883411cef 0x277273ec4a91cf3 0x3c0c54e859a2e 0x39c42908e878022)))) (q (q (q (w 0x165a744c3591b2e 0x1de41a440bb8176 0xd64744ce891d17 0x12a46cb8e711cfa) (w 0x249457f882e9cfb 0x18cc279852b0dea 0x1f2c5ff889f0b56 0x5c44e18e7909ae)) (q (w 0x3a0473c4e8d8686 0x3a2273cc5211d1a 0x39e41aa83591b2e 0x15c6018e451cfa) (w 0xd643bc8dc69d03 0x3a040b18a0906aa 0x300c7228e7d1cf2 0x68c51d4c0380ae))) (q (q (w 0x371e11f835b068a 0x346273ccb190dd1 0x15c1978a091b8e 0xaf444f4dc79806) (w 0xd044e781f29d03 0xd6c6e38e8995c6 0x300c1978a0b00ae 0x3a36353859a9b8f)) (q (w 0x3a3e290823f0b5a 0x3a461978a091a32 0x282474883591a31 0xd647474e91865e) (w 0x371c74880569d1f 0x36c40f84dc79806 0xc1c57181571ce2 0x28245058dc70612))))) (q (q (q (q (w 0x300e02b8c03065e 0x2d941c485b10c65 0x188431185f90b06 0xd641aa8d6c9b8f) (w 0xc3c70a88909d27 0x9e448186ad1432 0x222c7378345046a 0x3a561ad807d0522)) (q (w 0x225474a82bd1121 0x3a5600a81db0ea2 0x270274bc51d1129 0xce42cd4e999ba6) (w 0x1f2c5ff85ab07ba 0x222c44889c909ae 0x19242e14e9b8a3a 0x58c7478e7e8c93))) (q (q (w 0x18ec32d4e9d9d36 0x3a7474b4e9f823a 0x214429087b91d2a 0x225274ac51d1806) (w 0x1baa74bc51d1806 0x2234295821118aa 0x380429e84a90ade 0x22444ee89c91aca)) (q (w 0x147427c8823002a 0x1f941ac8b9a9d3b 0x39143cb8e9d0662 0x36c2722c51d110e) (w 0x2b8c0ab89711ce2 0x39141978a0b0612 0x300c4458e951d2e 0x13a434c4c038a3a)))) (q (q (q (w 0x12cc18c814f05f2 0x93c13c46998232 0xc4433786790d1e 0xfb45638ba1062a) (w 0x1fdc3ae829100fa 0x2b1e08c8699115a 0x2d94415839911fd 0x1d14536856f0ae2)) (q (w 0x39dc5284db18872 0x169431785db1c8b 0xa4415b8db1105a 0x1d1c4dc8831105e) (w 0xab400a851d158e 0x36c61ad89c3032a 0x118c21984370d89 0x125c297820f0422))) (q (q (w 0x267c37582fd092a 0x2e8433688d712fe 0x2074259807d0232 0x2154426885f0e96) (w 0xab400a84091b62 0x1844532852a8d8b 0x1abc35988f512e6 0x12cc18c8a4d14cb)) (q (w 0x1ecc3d787c70e7e 0x15c0ed835b0d8a 0x1b1629080151806 0x106c1d18ad916a9) (w 0x8246bb85410ada 0x1fb4336897f05fa 0x46434c88c30f4a 0xd3c0fd4db1855a)))))) (q (q (q (q (q (w 0x3a561b583250642 0x1cd274bc2931276 0x20b42248e05054a 0x380c41782b71d2e) (w 0x24945f381bf0222 0x5dc29586f50d6a 0x26e4418878d09f2 0x20a441387cf103e)) (q (w 0x2aea6d8c51d1b62 0x1e4440e8ea18966 0x36c66d88ea390be 0x184c144857b0f85) (w 0x1ad447a836d1276 0x13e429586f50dda 0x1f1c3c284b30632 0x7946d887b30f5e))) (q (q (w 0x300c29080150d8a 0xc3c50c46c580ae 0xa4435a82751d4b 0x3aa62d288be9d4f) (w 0x166a755c5a50eb1 0x345c2cc4ead87c2 0xaf42638d189d5f 0xce47574eb18aa2)) (q (w 0x131c75886011d5f 0x1b1415e82b100ae 0x203c45e46c59806 0x168446184b30eb6) (w 0x16942c888c91b96 0x18cc1a183410306 0x203e0ed8e5506b6 0x2b4a759c0150a3a)))) (q (q (q (w 0x13e42df4eb58892 0x87a2dfc7a1105a 0x2de46e5841b0012 0x1f0a20dc51d0a82) (w 0xb3c34a45bf8b7e 0x235c47a8aff0c22 0x27ec35686af0106 0xc6408c82931276)) (q (w 0x3fc1a786449d6f 0x10c41b583150622 0x250275cc2931276 0x35dc682855b0a7a) (w 0x106c2b782a51172 0x16fc75489611c0a 0x14ac25884ab1d72 0x29ec35686eb0842))) (q (q (w 0x5dc33688d705aa 0x230c08c87ed09f2 0x1fdc41887c70f4a 0x542908871115a) (w 0x26945118eb69d77 0x27ec35686990112 0xc6425982931276 0x16942df46998232)) (q (w 0x380c74b4eb78d32 0x2f9c0df882d0222 0x1bd435a89250b4a 0x1e3427c81770a56) (w 0x3adc41387cf103e 0x1a643d04eb78966 0x12cc18c8abb1d6a 0x3ad41448e949d7b))))) (q (q (q (q (w 0x3a5c2df84491c0a 0x2f9c0df81111c06 0x14ac37a86b5124a 0x207c3c684f902ee) (w 0x3adc75e88270f9e 0x16fa75bc4b30a42 0x24ec30982890af6 0x1bb435a88f506da)) (q (w 0xc6427c852b0dea 0x12cc75b87af0f0a 0x15ee00a85211d76 0x7942bd8ea30f65) (w 0x15c60185211d66 0x108453645bf8d8a 0x2eee1a5862b1776 0x3452751c32b1c49))) (q (q (w 0x9247564d1586b2 0x203e40780149d5b 0x62c07685910bcd 0x14841a18341139e) (w 0x3acc1aa8d029d67 0x3ade4618d15115e 0x3aee1aa8d910c5d 0x3af61a08d810ef1)) (q (w 0x230c75e83591a05 0x3ade4578eb71d76 0x2af2751cea30611 0xa4c5dd4abd89f2) (w 0x1c543d089cf07c2 0x275a5ddc5a5157a 0x13e44e782930696 0x2eec3c286bf0f86)))) (q (q (q (w 0x41409581210b4a 0x14842a88d151d46 0x1c525ddc4b3002a 0x1e74751812b0242) (w 0x17a42798c448e2b 0x22aa3cec62f0c66 0x3af62a6855315be 0x1c5455e81051d46)) (q (w 0x3afe2598ead1d1e 0x3afc75d8e8f186d 0x3ade2908eb71776 0xc3c1ac8d150f39) (w 0x2af408283091d46 0x1ecc42f87910966 0x16fc4078eb710ae 0x300c290851d0d8a))) (q (q (w 0x2fec70245bf80ae 0x24ec1b6889d0512 0x1e643f688d70d5a 0x4646ca875303b6) (w 0x1b164298825137e 0x18cc130832b1ad9 0x3a0472a83410ad2 0xa4c44e45699312)) (q (w 0x1ab41a585a506d6 0x6fc3f388d7139e 0x3a8c082812b0242 0x203e44c80151a2a) (w 0x203c75d8e8f1ad9 0x1b142b48a031d02 0x15c2df87bb10a6 0x16fe6018521002a)))))))) (q (q (q (q (q (q (q (w 0x5ec25d84bd1c51 0x25cc0e0852b0a5a 0x1acc08a810f11ae 0x1f45268d950d5a) (w 0x5ec25e8a268d8b 0x23d42f481c10c22 0x454087863111ae 0x1abc27984f709ea)) (q (w 0x1b146ca835b0d5a 0x1d440f2807d149a 0x221c3f1888910ca 0x170a407c7b910a2) (w 0x1fa4507894b16c2 0x223435686b10a82 0x223c1498a591276 0x289a5b0c5a10b4a))) (q (q (w 0x43c25d84bd0862 0x6fc295852d0106 0x1acc46b897317ce 0x5dc27c893b0d5a) (w 0x14744458e5297f7 0x296440b4e299d1e 0x1694759888f0c4e 0x369a40bc51d0b42)) (q (w 0x24ec5fd86ad022a 0x143c5a54a5982ee 0x29fc706837d06fe 0x296444784491c0a) (w 0x224471488170836 0x26d440781db0f2e 0x222c44488651046 0x225444988510fc6)))) (q (q (q (w 0x300c2df88870f72 0x106e28e8521002a 0x25c468a8d910015 0x273c31986310306) (w 0x224415e8e550686 0x225444581e506b6 0x106c28e85210b7e 0xdac0348b6e901f)) (q (w 0x199c356834b033a 0x235c21089cf0126 0x6fc16a89710cd6 0x4140a9812b0242) (w 0x76c3cb817709f2 0x1a628e85210f72 0x3a8a0a9c64f04f9 0xaf4034819d9d1e))) (q (q (w 0x106c40781db1122 0x222c4438851112a 0xd0a034c51d0b7e 0x984551441b9cea) (w 0x22ac61545bf8402 0x345c3bc8598901f 0x1b461ac86d0902f 0x1244551c0690a45)) (q (w 0x19061ac864096df 0x1cd25fdc5511ca5 0x1d6a601c55106aa 0x1c8432682790102) (w 0x369e2e288bc9857 0x29c446488811856 0x300c1a282350b4a 0x2fec00a86410b42))))) (q (q (q (q (w 0x345c2654c038c82 0x27464e8852c9857 0x1cd2603cc070de9 0x1b447578b831386) (w 0x28ca601cc031706 0x3812714c2910102 0x38a43ad4e758842 0x3a1442e80151102)) (q (w 0xd241a58359046a 0x1a460183431aae 0x2dbc0eb81c700ae 0x227c15b8c2a9807) (w 0xd2c11a8e289857 0x1b4461583430692 0x300c42988770ea6 0x1a45b781c703ae))) (q (q (w 0x16d2601c01500ae 0x24cc12d85f91986 0x16d61ac8641068a 0x42a615c3591a21) (w 0x3aa2085cdcd09f2 0x283c1b685c51c5e 0x42c37a86ef0d6a 0x16842d28a711192)) (q (w 0xc643a34d11802a 0xb8439a4d578eba 0x270c1a1862f1b9b 0xda41488d569c53) (w 0x1ad4714834b06d6 0x54688810b0dea 0x167c4a087789a23 0x217442c83d70a82)))) (q (q (q (w 0x1bac4f2870f081e 0x1d2c085842d0102 0x1b446888857109e 0x2e245d64d11802a) (w 0x226c2a08b5507f2 0x227c11a82090422 0x1ab4481827904f6 0x1d4c50c82910102)) (q (w 0x214c43b8825137e 0x74c0e381d71a22 0x15c24880690a46 0x19ba5d6cc03002a) (w 0x376449d4a119422 0x2e82601c2930856 0x15bc5c94d11811a 0x175c6888ca89727))) (q (q (w 0x184c297856f0842 0x1acc46b88f512e6 0xc641b486ad0d5e 0xa4c5784d118966) (w 0x355e0f8830695e3 0x3622714c00b001e 0x36261978a090256 0x29c44648c070a59)) (q (w 0x190431984f30b6a 0x541a282351a32 0x301e104832f1412 0x282460383590e69) (w 0xaf444f82b1065e 0x7240eb83090616 0x1a41978b6f038e 0x1cd25b7cbad00ae)))))) (q (q (q (q (q (w 0xaf44e186010c82 0x42a603c3090562 0x54464836b12ea 0x153469a4e2f8b4a) (w 0xd6419c8e2f0b32 0x301e1848c070696 0x1cd415e86410c01 0x2672320c9c30686)) (q (w 0x34d61c283870a1e 0x301c717c2bd10b9 0xd643204c078612 0x3ace1958e251d5f) (w 0x3acc1848c071d01 0x71c0e481d71a6a 0x1244034852303a6 0x15e5b78bad00ae))) (q (q (w 0x11fc30285dd1735 0xf4c0208025094e 0x18844b2820102d6 0x2632012c52309a2) (w 0x67c2918025025a 0x7941ab81850306 0x2b746504025838e 0x2b7432e419f95e2)) (q (w 0x37c08145dd9942 0x2b761bf803d02d6 0x2dbe06f848d0205 0x2eb6215872b1941) (w 0x1a9c16285db0b3d 0x129a162c34117c6 0x31c2ea8b1f0ac2 0x80456e816b0192)))) (q (q (q (w 0x62c076812303b6 0x285413580630b32 0x2dbc0e3823f058a 0x2594310820103b6) (w 0x940e3852309a2 0x326574802580d2 0x2b760f2851f1129 0x2eb2064c0570192)) (q (w 0x2dbe4608ae98526 0x2f9a603c48d1401 0x306c3c8885b1ba2 0x37e25b7cb6f0f66) (w 0xa942be85d51956 0x75c00a888516de 0x134431089650ade 0x148c64188a303b6))) (q (q (w 0x1e2472381d703b6 0x1a401280c903b6 0x28643af40258402 0x25dc50c40c98d5a) (w 0x70439f8dd1885a 0x2602064c0c911ae 0x1ecc3a581c1085a 0x5460e81710192)) (q (w 0x29c446489d08193 0xff422d49d1802a 0x6dc4e88b730baa 0xd1411a825b04be) (w 0x30741ab80c91c8e 0x21541bd40c9802a 0x103c50c86e307ce 0x11d44bc86ad0982))))) (q (q (q (q (w 0x19bc46b836f0766 0x10b40e0866915b6 0x37e40b88d9c9bf3 0x324279875f0f92) (w 0x30741ab8609110a 0x51c0e988a3002a 0x56c187805700d2 0x10b44bb40c9804a)) (q (w 0x1d446418dd09b3b 0x147c443885110ea 0x15c03480c903ca 0x326012830f002a) (w 0x62a6e8c08d0f91 0x9b45f180cf00b6 0x108446085d504c2 0xdb4296834b0512))) (q (q (w 0x1ab437583691276 0x235c0e087c89bf3 0x21840b88df91d03 0xa245cc4df99ba2) (w 0x24ec1b6852d1182 0x1e825ccc6ad0dd6 0x25d449d4eb782ee 0x8f40334ebf9942)) (q (w 0x129c01980ef03ea 0x103c20883d70716 0x88421080c3017a 0x391c1528caf0baa) (w 0x1f0c75b81c080cf 0x235c4f28ebf00ce 0x1e247238dd11732 0x5444a88851bf2)))) (q (q (q (w 0x328442d40bd8402 0x235c4bc86eb00ce 0x306c3c88be70cde 0x37e43c480bd0f66) (w 0x5444a8c83110a 0x76c0eb88a30402 0x58c0aa81610192 0x15c0348025061e)) (q (w 0x19e1a98b6c804b 0x5453888c91ba9 0x30e39a8e8a817b 0x3260d087350681) (w 0x2b5c06487350691 0x7040b880668193 0x9e434889bd0ef2 0x1f2414880c9046a))) (q (q (w 0x18846cb8c1d0ebe 0x218400a81d309a2 0xd040d0834880cf 0x19c19887350ef2) (w 0x1a429184d11b2e 0x9ea033c1d3004a 0x19344928a191af2 0x2b72064c2910d6a)) (q (w 0x2aa2033c05700ce 0x62c004812301da 0x58e39a87888247 0x15f466e8123167e) (w 0x18842b78b6f0b06 0x48e2688d9712ca 0x48c1988e8702c5 0x320c2688d97110a))))))) (q (q (q (q (q (q (w 0xcc43f241238a46 0x75c09188a282c7 0x1a4012806703b6 0xc643624025802a) (w 0xd144928b9680cf 0x274429682350dea 0x19c3af412394e2 0x22c43fd88c71066)) (q (w 0x279a110c7c910e6 0x274606486c58da6 0x1d7c3e4842d1066 0x307444288610442) (w 0x88644a88a30a3e 0x279e1a684231709 0x14b4295828b051e 0x1bac1b68e2d0726))) (q (q (w 0xc645f388d70d5a 0x1fec46388330f4e 0x1f2404688731162 0x2b76641888510c2) (w 0x8840ed81d71146 0x5402b8069004a 0x13e471c852c804b 0x148c0e981c70f2e)) (q (w 0x1d4421680810522 0x15c034885110ea 0x169463d4221802a 0x48a5b7c88116db) (w 0x2dbc538887f14d6 0x1d3c14880c90e42 0x30743db8821109e 0x29ae1ad80150a3e)))) (q (q (q (w 0x2bee21680c915f5 0x2bec3ad8eab18f5 0x8a433c4b6f8b76 0x9e413d82d1049e) (w 0x1ad43268a1906d6 0x10b4148852d0dea 0x2e1641387cf0e8e 0x2dbe00a8b6f0245)) (q (w 0xc445ccc24f0cf1 0x286414c836b04f2 0x14b437a86b50c9a 0x1ef439f842d0522) (w 0x30745c28b6f0f52 0x16d461d4299802a 0x1bd449281c102e2 0x1d2c091842d0a5a))) (q (q (w 0x30746cb82990f66 0x22a41bd4299802a 0x11d41d984c10dc6 0x1044297837107ce) (w 0x32436986f5081e 0x106c1a2437b885a 0x1de41a0441b86b6 0x39bc2dacd150983)) (q (w 0xa6427986330836 0x7940ca835b14d6 0x134428f8e711b2e 0x88601280690442) (w 0x293435688d71285 0x1f7c43c874f00ce 0x2084427888310c6 0x18ba14ccc1d0f6e))))) (q (q (q (q (w 0x108475589611456 0x16ec37a87310a5a 0xb246eb87348837 0xa3c0b886790686) (w 0xda40e082890516 0x106c35a892506da 0x1d043aa875d0632 0x270c0ca8b8515f6)) (q (w 0x13bc207441b86b6 0x1bac49289e50382 0x1d2c216852d0dea 0x541ad81230836) (w 0x1cfc6ce8a4c8837 0x106c3d987af0f8e 0x106e00a8299183a 0x3aaa535c42d13a1))) (q (q (w 0x29ac3ae83191806 0x3212535c4f30c66 0x2dbe2d0872115e2 0x9e419283211731) (w 0x1ad43268a1906d6 0x20c41488b6f170b 0x29ac41387cf0e8e 0x250a535c4f30c66)) (q (w 0x10b44a1c6c5124a 0x1b12535ca6b0e96 0x1cfc526842d0d6a 0x29ac3d987af0f8e) (w 0x6541ad82990836 0xa6600a81e5183a 0x224c2168e691499 0x214443a88230ea2)))) (q (q (q (w 0x1a411082990a3e 0x886012801500ae 0x166a14ccb6d113d 0x17141eb85a11cee) (w 0xa6444e8cff081e 0x226406486d30e42 0x1d4c14888770102 0x5403484d11ce2)) (q (w 0xd6c3dd882510a6 0x884443851f03ca 0x1ab214cc02500ae 0x2284526841b9262) (w 0x7943dd835b0532 0x1d4c28f80810522 0x221c4298877104a 0x5402b80690442))) (q (q (w 0x19346bf4221804a 0x1bd4087811505ea 0xa66215852d121e 0x18cc0e085a11421) (w 0xdac14c84f3032e 0x300c6ec8311062a 0x65e149842b011a 0x16b411f82c50c5d)) (q (w 0x39c473f84c0858b 0x113c28744c189a2 0xb1426049318baa 0x13062688e711a6a) (w 0x1acc4b98d6b0a59 0x29ae215829306d6 0x2dbe3bc8e870691 0x39c426083591cfe)))))) (q (q (q (q (q (w 0x76c29184d11a6a 0x106c1b644c183ae 0x32162118dde8837 0xe4c296852b1a46) (w 0x1acc46b89730382 0x13ec07f4cdd8d5a 0x321429544fb89fa 0xb1440b44fd8a5a)) (q (w 0x22042d2862f0bea 0xb160ed81d71a6a 0x25cc642ce750a59 0xd641aa87e09a47) (w 0xc6452c887f058a 0x218c3ef88790f2a 0x1edc410884f1106 0xb160eb81db10ee))) (q (q (w 0x22b43fb81970f49 0x35ae601831910e2 0x20c45f388d7128d 0x10ac1498d6b0f1a) (w 0x279c2954947811a 0xa3c1b483930a5a 0x106c35686eb0516 0x70427c831911ae)) (q (w 0x3adc3f788a5117e 0x2343d0882d10da 0x30ac244893093cf 0x2952498c9330b66) (w 0x3814319862f089e 0x35ae1448c2b8b4a 0x1e946bcc3190836 0x24c26cec015011a)))) (q (q (q (w 0x2c8c6824931854a 0x30ac317828904f2 0x2f9c337868f1d52 0x252a591c931011a) (w 0x7a434dc27d0d36 0x35e45914dd183d6 0x2c8e00a808d1b3a 0x18bc6bcc5f516f5)) (q (w 0x2c8c4178d9d8b4a 0x544a389e71262 0x18bc2fa8ca8928f 0x2c8e3e285a51856) (w 0xda407f834d0c89 0x300c59187c29857 0x251c3d787c70632 0x17d461d4947802a))) (q (q (w 0x216c49885a50c5e 0x235c42e86eb1942 0x1ecc60d84f917ce 0x24c600a89470f22) (w 0x2bc41eb85a10b35 0x8d44f28a0f13d6 0xdac51986ad0d62 0x27024a3c08d0526)) (q (w 0x14b429584230976 0x1e1c0bd84e91ba6 0x2f9c1c987930f36 0x235c4b981c10386) (w 0xc641b486ad0d66 0x2346828b7b0f0f 0x25cc6548c848f37 0xda475f86b30f86))))) (q (q (q (q (w 0x1f1c3c2831909f2 0xd5461d879b0f5e 0x54498834b06b2 0xd2c6b5889c8f37) (w 0x1ab41b4893b06da 0x5dc04681c111ae 0x214c3cc87bb137e 0x75c26082c50f36)) (q (w 0x54012822103b6 0x38dc111402580d2 0xc2c2688b2f01fa 0x21fa110c32f025e) (w 0x34f46e38a710b8e 0x1c8468c83570442 0x1edc310856f04ea 0x259414881e5183a))) (q (q (w 0x1d3c28f8d0d09a2 0x1a443a8877109e 0x941978a0900ae 0x74c29142c5802a) (w 0x18841108d3c8983 0x147c68684d103ca 0x941978057112a 0x13e410489d49263)) (q (w 0x1e5c0e489d58616 0x20414884c103ca 0x221c4288751085a 0x371c58f4b23865e) (w 0x11bc253894f0aca 0xaf4185822106b6 0x1344097896503ca 0x24c4591851f1a1a)))) (q (q (q (w 0x15c0348015058a 0x941978a091416 0x8840eb8aa28443 0x159423784a6858b) (w 0xe41118b2f08df 0x18841858c0702d6 0x13440978965057a 0x8840ed82c51a1a)) (q (w 0x886012832f1416 0x3acc37a8beb0615 0x7940e381c9128a 0x20414888950982) (w 0x222c0128751085a 0x8844498851110e 0x15c00a806910ea 0x1bd41c984fc858b))) (q (q (w 0xc3c19282750c8a 0xd2c1a6834f0836 0x7413d44c1811a 0x25a43568cdd1206) (w 0x130604684c106d6 0x1a416281d70a45 0xc3c7188d0c858b 0x82454d88c489fb)) (q (w 0x13f420d834b1ab6 0x13f628f8c1d025e 0x193c11a820904f9 0x159615e8d2f1536) (w 0x5427e82910ebd 0x343227ec51f0f92 0x106c1878881057a 0x30743a787b70522))))))))) (q (q (q (q (q (q (q (q (w 0x19ea327c0150a3e 0x14bc1d983e709ea 0x1bd4208840f0a5a 0x1f1c2168ea70da6) (w 0x21c445688a10eba 0x18042168eaa87cf 0x1bd415e82b10a5a 0x106c18782751a1a)) (q (w 0x15941878d0c84eb 0x1d6a2b2c12f057a 0x48c2dd82750522 0x147c60e864f0aca) (w 0xc44894123802a 0x180c253837f01fa 0xc2c158820714be 0x29ca103c12f1a1a))) (q (q (w 0xcac20d8e250b66 0x18cc3188207061e 0x4bc2b2812309e6 0xd6c4e1851f183a) (w 0xa445c24123802a 0x1bd4362852c840f 0x10b433dc20704eb 0x48c3d487bd0e7e)) (q (w 0x193c0ca851f183a 0xf9c2b4801506b6 0x51c27e835b0c9e 0x30740f28221004a) (w 0x5403482c50a3e 0x5c45d2405780ae 0x1bd449281c110ba 0xf9e68a8ea28247)))) (q (q (q (w 0xf9a27ec38b0ce1 0x14b427986331c5e 0x10b4430896d0246 0x214c427874b0f66) (w 0x79460e805710ae 0x4bc28f801500d2 0x379a02bc025058a 0xda43c486ad02e2)) (q (w 0x34341a5830f0656 0x23446282bd0aca 0x15a628f88850f92 0x1ec12d8ab514a9) (w 0x159469786330c5e 0xf9c751816106b2 0x1edc44082bd1a1a 0x34d4097851f002a))) (q (q (w 0xa94682416183b6 0x22fc75485d51d76 0x1bac2968ca10842 0x1e9427c8be711ae) (w 0xf9e00a808d1142 0xaf42b283591d45 0x35ac260464f825e 0x1fcc43788a9117a)) (q (w 0x2f9c46b86eb1942 0x3a8a260c08d0f46 0x13041ac86719a32 0x193c0978e831a6a) (w 0x193c44f8d35011a 0x5469a808d07ce 0x13061ac8d8087cf 0x4bc362c2bd1d46))))) (q (q (q (q (w 0xf9c3e28d350f53 0x54034856902c2 0x94162851f0442 0x2cd20b0c05703b6) (w 0x9ec210885b0512 0x3a8c104852d1942 0xaf454d868f0dd6 0x13e442e866f11ae)) (q (w 0x1e443d98c1b17ce 0x58442b8853109e 0x147c097805703b6 0x1a40128015058a) (w 0xef202bc84b004b 0x380442340698622 0x1f43a441619086 0x8440b04221802a))) (q (q (w 0x1d2408c8291140a 0x20ec00a82211036 0x1ec4012805702c3 0x1bca02bc521004a) (w 0x36ba110c4490b4a 0x1874421853d0ade 0x17b470084cb14f6 0x2aec423866d0952)) (q (w 0x5440d878f0fda 0xb1641d884b107a 0x148402b81db0f62 0x1a46ca4057804a) (w 0x4645d0842d0522 0x1f4c41b883f0e92 0x307440d883d1072 0xd2c1f640698376)))) (q (q (q (w 0x1c3c700884287cf 0x14b437589e5108e 0x10b40e9878f09f2 0x20f441c87b10e92) (w 0x15c516884b1076 0x307a3dec025002a 0x2bd2489c21112fa 0x191442184fb0afa)) (q (w 0x27ec1058211061e 0x20fc41b87d3140a 0x14b457388428417 0x19146be84fb0422) (w 0x82c144828f06ca 0xd341a78197108a 0x20fc41b87d30696 0x19b44bf81191cca))) (q (q (w 0x2345d088d70dd6 0x14b4255813a832f 0xc4432284fb0a56 0x25a41b4828b051e) (w 0x235c35686eb032e 0x23408c8ba11cca 0x1f4c41b883f0f1e 0x4ee40d88390f62)) (q (w 0xa4c3e183c71961 0x4ec42541978512 0x20f40eb81db002a 0x9441d80570f7a) (w 0x2124596874880af 0x54290881b0f62 0x4ee012883b00ae 0x2932034c0691075)))))) (q (q (q (q (q (w 0x1cfc3dd84b31c76 0x1d221e3cc1d0f8e 0x1bd435a8849149a 0xf1c0e9883d0216) (w 0x5409d80691036 0x1a602b80251076 0x20f44248ea10f1d 0x2cda09dc83b1036)) (q (w 0x1ec23dec4b30632 0x1a40ed81d70276 0x9441a802500ae 0x345c5b28b5680af) (w 0x135c184849d0566 0x17b44e4815709be 0xcbc504884b108e 0x28b4034c52103ca))) (q (q (w 0x1e3a09dc02500ae 0x7260e981c913aa 0x2040e4813b0f61 0xa440348839085a) (w 0x15c19780150e92 0x37242c44069804a 0xacc1b0825d0f96 0x12741848bff170e)) (q (w 0x17b46b2815709ae 0x282442588471392 0x8a4351413b865e 0xdb413d834d069e) (w 0x55e34886b306d6 0x76c0eb813b0a45 0x1a602b802500d2 0x20f209dca091c29)))) (q (q (q (w 0x1752034c02500d2 0x16945bc8cf7082a 0x38145ab82a69263 0x14ac422842109e6) (w 0x81c37a85130a5e 0x1d240f2807d032a 0x20fc3e981bb002a 0xc3c67d49459096)) (q (w 0x258456988430ade 0x211422489310b4a 0x380c37c8e9703de 0x1ad449288d30382) (w 0x41408886f50dd6 0x5dc55e852b108e 0x25140ed878f18e2 0x20dc41f84b31096))) (q (q (w 0x20ec00a88490fa6 0x24c60348057004a 0x251627985a50c65 0x24c601289311079) (w 0x1e824a7ce0510fd 0x151c306496d9c0a 0x24c429145478a96 0x14843d849318376)) (q (w 0x3a924bec931004a 0x20437a81c90d6a 0x1d240858291085a 0x20e43d881d303ae) (w 0x9441d801512fa 0x20f4498806900ae 0x15e0128835004a 0x37c4738835f17e1))))) (q (q (q (q (w 0x2bec279837b1096 0x1a42034c609028e 0x32f413d84a709fa 0xc2c18486210412) (w 0x1a440d812f065e 0x10b4148849109a2 0x2bea034c51d1072 0x2122085c42d13a2)) (q (w 0x1d2421680690cf6 0x30743e9883f1072 0x147c0f281950a3a 0x824187830a80d3) (w 0x520e4c27b06da 0x20f402b802500d2 0xbd41054069804a 0xdb41b5824f05a2))) (q (q (w 0x212a105c27904f6 0x82c1bdc2891c0a 0x1084356866f0d1e 0x2f9c46b86eb0a5a) (w 0x82c1bd81568417 0x20fc3e981470c12 0x1bac2968421137a 0x2f22105cbe711ae)) (q (w 0xdb41b5824f05a2 0x212c702828904f2 0x82c42484bb01fe 0x10842118427108a) (w 0x1bac296852b1942 0x19bc46b868f0d5a 0x1e3c0468c7117ce 0x1f4c41b883f1072)))) (q (q (q (w 0x147401280150417 0x20f403481db00ae 0x1ab40e44069804a 0x72633788d70d1e) (w 0x147c01280690f61 0x96012883500ae 0x7da02bc57d0c45 0xaf46998dcb139e)) (q (w 0xdee41386a280d3 0x19e44588e151151 0xc3c168834b1412 0xdac0f48229049e) (w 0x1ab413d82791432 0x65433788d70d1e 0xd4227ec07d0522 0x106c168832903f2))) (q (q (w 0x2f2c41941f98696 0x1aa40fc8a33046a 0x1f3c40f8bbf0d4a 0x5c40ca8119022e) (w 0xca61ad813a83f3 0x18240fc88951122 0x13f40e181c10522 0x225233dc07d028e)) (q (w 0x4645bd46a386b6 0xcc420d83570fca 0x13f40e1867b061e 0x1d6a27ec29100fa) (w 0x345a33dc75f0276 0xcc463d84cb0b5a 0x13f433d875f0eb6 0xd6c3af46a5802a))))))) (q (q (q (q (q (q (w 0x5427e86a51263 0x7245cb86d089fb 0x2fa2352c12b1b12 0x39e24bec07d0522) (w 0xcbc50588c50d4a 0x1f44be834b00d2 0x1a961978a0b0522 0x19ea4e8c179144d)) (q (w 0x13f43528931065e 0x12cc71e44fd802a 0x2514295467b918e 0x2b1a352c9b9105a) (w 0xa4408c8a0505e6 0x144c35242f380fa 0x26e441882070dea 0x106c17988270f9e))) (q (q (w 0x6540dd867b06b6 0x106a179c07d0522 0xbcc44a89b506b6 0x3aaa179c29100fa) (w 0x1d7c1ad879d0d32 0x1d1c3ae84b30632 0xfa2179c2f30ea2 0x395c20d43e98376)) (q (w 0xa441f4830f0656 0x131c33843e980fa 0x39e4352c12b0cf7 0x106c1878a0b00d2) (w 0xbcc1f4835b1386 0xfa600a807d0522 0x106c1878a0b00d1 0xfa444a835b1122)))) (q (q (q (w 0x54179829100fa 0x4c6c0800a87d3 0x19040c281830eb6 0x1d7c1ad87570656) (w 0x282c034875a8027 0xfa43af835b0026 0x4e00a84fd05e6 0x1ab43c688d717cd)) (q (w 0x1f46ca8a190232 0x1af4255852a85e7 0x7ec219843709f6 0xd3c18a83bd0c8a) (w 0xfb46ca86f5069a 0xe5424c43e98192 0x18f433b846506ee 0x11411b86870d6e))) (q (q (w 0x93c1a28be30316 0x1a3c5118279046a 0x1b7c0f48211041e 0xc441f68a050cde) (w 0x4645d080c9062a 0x32603e82910376 0x83e0ab89bd17cd 0xdde41387cf0f1a)) (q (w 0xddc08c83e70191 0x51c148807d05e6 0x3263048013002a 0x3aac7388e8f102d) (w 0x12ac3568eb90ebe 0x235c16a84a90962 0x261c0bb84f91576 0x1d543a3873d0232))))) (q (q (q (q (w 0x3243ab874d0e82 0x3a72064c013002a 0x286418788951d36 0x1f45f388d70d5a) (w 0x5406487510f2e 0x4641f440c98026 0x1e544108ba10522 0x1f7c43c8c1d0e9e)) (q (w 0xe560dd887510c6 0xf9e3c684f91219 0xef455d86451c99 0x22b43fb87a5069e) (w 0xc5418883ed10e2 0xbcc08c89870632 0x19a179c07d0522 0x1f8c449879709f2))) (q (q (w 0x19e17988651112 0x1d443ae8ea10e79 0xe5406483e700ce 0x83a033c013002a) (w 0x1a43f987a31152 0xbc40a3897d0696 0x182400a807d0522 0x1c52064c32f1416)) (q (w 0x1e9c5dd8e8f1d5a 0xbce3d287a3057a 0x12cc45687f702ad 0x13e45f3852b137a) (w 0xa44178814705e6 0x5403e8ea70dea 0x1af474a8a1882af 0x12f425d84330d5a)))) (q (q (q (w 0x2f9c295852d11ae 0x1f8c449879709f2 0x3240ab88651112 0xa4403e8ea70dea) (w 0x2f4c6d040c9802a 0x1d7c0abc5ed1392 0xbce1978a0b0eb6 0x1d6c3af82bd0339)) (q (w 0x1d742598abd020a 0x1d443ab873d05e6 0x8bc31f40c98192 0x324291419d8c6e) (w 0x4e0dd801300ce 0x27143e58c530c45 0x17442d485a70b22 0x27a445d84491ac6))) (q (q (w 0x1cd2033c8b31182 0x3264e185b50b7e 0xbce49d89951af9 0x366a1cace5d0685) (w 0x2ec21f80730b5e 0x1a2c36085ef0712 0x1cac29643bd8a82 0x3814152881687cf)) (q (w 0x8fc55343e98b4a 0x32670080c9102e 0x2bfc17e80db1afd 0x193449286a106d6) (w 0xc5418882930d6a 0x15bc2e340db85e6 0xfb625485270c46 0x1c1429686b90ab5)))))) (q (q (q (q (q (w 0x10ce10880db0dea 0x10de45883291151 0x13ee439832910dd 0xca63fd83290fe5) (w 0x12ac311856f0865 0x1bd429584a90962 0x10dc27d832901b6 0x10ce10882f3061e)) (q (w 0x39c463d85ad16f5 0x12a4419882f06b6 0x4ec187893a89fb 0x20cc417834b0d6a) (w 0x13f429589d70dea 0x224149843309fb 0x36c39083ec8867 0x10dc27d8329156e))) (q (q (w 0xbcc18784e309d2 0x20ba179c2930422 0xbcc54288331be2 0xbce044843309e6) (w 0xc3c417813b1065 0x25a44fd82110696 0xbce14982f3140a 0x29b2194c29309f9)) (q (w 0x3fc41984b1086a 0xca427984f709ea 0x44414980830c86 0x207c3e78827022e) (w 0xb441bd43298232 0x24ec1b5820d049e 0x1a3c356827b04f2 0x7e40e0866f11ae)))) (q (q (q (w 0xbcc08c87cf0652 0x7e630481470526 0x2712106c2a51c1d 0x2314224820d0336) (w 0x169405d419b9182 0x150c45e85830bf2 0xd6c09d86230c42 0x5c41ca40bb9b2e)) (q (w 0x1a7c4de8aff05e7 0x39c405d830f1afa 0x1b6205dc35b1b2e 0x66e0cd80bb0952) (w 0x83431085f11389 0x2304462830f0892 0x12a44bf80bb1afa 0x138c57f8ab70cda))) (q (q (w 0x1554108819b09d2 0x2c0c41740bb80f6 0x13cc54988328337 0x2dec0cdc3310336) (w 0x2ec4168449041a 0x1bea05dc1f900f6 0x7b4165830f086e 0xbf46be828b051e)) (q (w 0x25fc3048211140a 0xca60e1866d14f6 0x20cc417835b16d9 0x2ec194837b905a) (w 0x4641bd40bb83f2 0x231205dc1f90176 0x7e645988bb077a 0x22dc4e18e710191))))) (q (q (q (q (w 0x24ec2b786488193 0x31ec187861d0b42 0xa4c064813b0bda 0x13a4728432986b6) (w 0x12a41cac6d906f7 0x2ec0fc8329077b 0x7e62dd807b002a 0xca64158e7b1065)) (q (w 0x7e600a80bb03f2 0x31ec2da85ad0e69 0xd6c4e18e710192 0x2ec03383bd07db) (w 0x66c68b43bd802a 0x20ac2248d63041a 0x1ec0fc83bd105a 0x19e20cdc0150176))) (q (q (w 0xc540f4824f086e 0x25a413c830f0622 0x654149893b140a 0x235c356866f0d1e) (w 0x138c61141f98386 0x19c1f684a90db2 0x19b44cf801503f2 0x2ec0cd83290386)) (q (w 0x464194419b802a 0x2ee00a80bb0336 0x4ec63d85ad02c5 0x2ec44a889106b6) (w 0x9dc50f836a8177 0x25fc34786ad05fa 0x58e336866f11ae 0x66e4e484d717fd)))) (q (q (q (w 0x7e62548e7f1cf9 0x5c427486d10db2 0x58c3f68aff0f4e 0x3922194c119002a) (w 0x2aea115c1bb0456 0x66c06487a30952 0xdac187834b0456 0x2bfc46b86ad1276)) (q (w 0x38043d143bd8526 0xef40bb879f0f4e 0x5414983290422 0x39f472886d887db) (w 0xbf418782ad0456 0x2bfc336897f1afa 0x25b43d344338232 0x10cc0bb8eb70892))) (q (q (w 0xca61f683290512 0x66c45e8221116d 0xdb41b5830f0696 0x2bfc46b86ad00ce) (w 0x36f42fd87a6886f 0x1bcc6d48d170662 0x3adc3cf84491ac6 0x9cc108843702ee)) (q (w 0x5401283ed0652 0xd2c0cd432980f6 0xa4c49d89d7061e 0xfb629586f50d6a) (w 0x11242d28b8307d1 0x3a3c0fc83ed105a 0x1e3427c882f1066 0xca600a83291052)))))))) (q (q (q (q (q (w 0x8863d082210f3d 0x84411a89390779 0x25a450282790696 0x19bc34781190526) (w 0x8446be43bd9742 0x541158067061e 0x8d40b88a8a80cf 0x5413e843305fa)) (q (w 0x1a3c336897f0232 0x7e2115cba10cde 0x8441108abb1d1e 0x25fc1de80670456) (w 0xca400a8ba10cda 0x19e00980250176 0xa4c4168e051065 0x14b421083770512))) (q (q (w 0x13e45f388d70dd6 0x51c19480670f1a 0x4c05d8609002a 0x39c43f24067804a) (w 0x16ac1aa881683f3 0x7e426b87cb17fe 0x225444588911d1e 0x4c01280bb00ce)) (q (w 0x14b421889c080cf 0x2bfc0bc84e90c6e 0x46406d81630dea 0x2ee25584b10526) (w 0x8246bb854119dd 0x2bfc27486d881b7 0x1fdc06d81630176 0x1a644618871115a)))) (q (q (q (w 0x22408c85bb0526 0x17d468140bb8106 0x230c1ad8ea90c5e 0x22fc224820d118e) (w 0x2ec03d84b3115e 0x2ee08c8015072a 0x9e418883151731 0x36e149893b12d2)) (q (w 0x29bc1448d771409 0x22fc75484491c0a 0x1fdc463835b01b6 0x36e0ca88af115a) (w 0x36c25989231845 0x267c34786ad0dd6 0x2e84336866f11ae 0x2ee00a81190176))) (q (q (w 0x36e332837b0a55 0x35fc12b8ca70429 0x275c192832106a2 0x193435a82931276) (w 0x14ac3778a0f0dea 0x11241068d9c82c7 0x10d44e041f986b6 0x13cc27b84f514da)) (q (w 0x7e4416829302c6 0x380c31b86810d52 0x20cc41780db0222 0x5403d80890106) (w 0x207c3e78827032a 0x58c0fc882c841b 0x2f1c34086a917be 0x24940e08171177e))))) (q (q (w 0x209c0ca852b0dea 0x20cc1ad881f0f9e 0x18c451d8d7882c7 0x44408b816309e6) (w 0x20cc1ad80db105e 0x2ec4dc8831041a 0x19c0098015004a 0x10c44e881be8177)) (w 0x24ec3568dd911ae 0x1638526 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,37222724780674994510015039814010150943),(10,1425454),(12,1139547609419415733),(15,62871522110311706454532236),(16,109961297395849),(18,123156980572313),(38,11143175519600959127590),(43,1121528813870317752),(51,2776747705778871551063502842228305980509659167),(52,73450139594831816683872402),(85,927837191354318991),(86,963870386419859607),(93,20463409384153757838295650590345327045215032713247),(94,594273484956808194683830804536),(96,458091013175300982749267083404),(97,1026923531458674842),(100,5132066197011418663540008433164390),(109,436897548205285398),(110,534854176828936409132123234440),(121,175934276116540),(127,15052993570294320398402),(133,240184246304625615658981400590),(137,2951834876848101343246),(143,5903674262249740066958),(145,106694640399036479386673166),(148,1044962122311057582),(152,1094475325906346131),(155,824246153117778006),(157,9335174031207529119901),(159,9335146994218279608473),(160,1017924578943811722),(161,1099011912359174291),(167,3209985700644520189978),(168,2066283061724846440470),(169,3793251322183958780422254418452494),(171,626472924476754922724868415634),(174,338961949989823140260826931134088057258119),(176,5132066188547831094564434496462879),(177,12706006433635147210775649616779316305956695060411144242020358),(185,188591443028299071135387018040703352434924326096658497),(198,102265185861787),(199,7822338331537795268742),(203,76473745280778481198030878),(205,626472924476799959270897713305),(206,16616688727486171559200521059907477510),(207,34156139337732942140547119),(222,1094477526070411403),(228,86747179741256302436147214),(229,932341341542989959),(247,2900067),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(253,14905419600110310195234),(254,95117554827398),(255,99515601338502),(259,8782582970096224134378873067544590),(261,4543769838734966436972770395283487),(263,163352152790488110181276490239673186320398),(265,11807055738833969094712),(271,8523413684433464967302),(273,126455515504774),(274,126456052375686),(283,163830185680906),(293,837765199746654346),(297,133606166216734),(313,3288653839),(314,1945608370707357710),(326,8295805143538884275084386078416930),(332,692762822216592724345311550559632388326242950513718214687),(343,168228769128466),(353,837769598330101906),(354,616561847306062029279162761247),(355,73148498426727470214791335),(361,1135039051855175727),(362,3579082725447916797974),(375,7859263338288086687922),(377,1026924081684316187),(393,842270998598623371),(397,64684431138816591129526358),(414,112713499369645),(444,1044962121035997319),(455,3579064711049407315990),(457,1585333595798102089),(459,12027736550504451858438),(461,7674777890850203615367),(463,12618036865563303231567),(464,1085497817962438868),(469,69520909405732027682111622),(474,891425031574052344718489354278),(481,139104060145757),(483,41210611639162664102698576297570197534),(484,136903225057464),(495,1085497266327126161),(499,4169432588352093814832),(500,9335137994165515092113),(502,2821383229231421100115453335267089152062529583),(504,846779546028318867),(508,15168282794),(525,465521974451698924828796117006),(542,74962256293719262833090758),(556,1067481219825541326),(559,1080987070167130256),(567,4908920073965447274378494494294162),(568,767579348133044891700750114838),(578,133605831155925),(583,9150670557827942441133),(590,1099011914909532372),(591,14564352151),(603,122408203798455938494070850),(608,1139544308938367149),(611,1139547061408456877),(613,1139547611231699126),(617,9187573055923462873301),(618,29319698144468333356040209),(620,9335174029561080512725),(621,136905573728345),(648,138553499295900),(649,1585329197751664657),(650,1489759289743683247312242387753747607716418384246697304209),(671,55497297272978710892022359770565558278),(673,16242229475),(674,136355885326525),(675,206716307021912),(676,132506319446221),(686,13208337187767973437478),(690,40379661555553583554161672848996032526),(692,5111699596603693277034387801120815),(693,127558851551271),(697,1121529911972389045),(698,164713781428663573040849641862955673337890),(700,2271889873848535090615370251567138),(701,2821381862119677050554583021876725840769376321),(703,1085494517279621265),(706,8523350641186648252554),(707,136355549880550),(708,1121530463741853880),(709,136355080093896),(710,136355549880520),(718,139104597008557),(721,3579082724901046706193),(730,76473302874240315311947954),(732,1135039063399170220),(734,837771247530205330),(742,8892272006913349509262),(750,4169450606599229636687),(757,204517015191604),(768,9335169527061367193780),(769,1117027414004367540),(770,1135041812513849524),(771,1135043461982617780),(788,9335142504911968256201),(796,4464580488031405129753),(797,14499438098204019736582),(799,14315123789751604543522),(800,76473708522465401803014298),(801,15089733908562725388294),(803,1508763056686546982),(804,1445717610041507888),(805,235851754471504),(806,3547439),(807,344406135249283452218082390439957245452302),(808,3350793),(809,3481873),(810,3514641),(811,3547409),(812,3318037),(814,13577312604388730871887),(815,3449113),(816,226503757856816),(817,3547417),(819,3416349),(820,2951834874649078087697),(824,8412557571358731739286),(825,1585388571379564624),(826,15532703509395867631641),(828,30225396227354094496661532),(829,626472622208469581314871468182),(830,3187043),(831,846779546028261515),(833,1085492868750647441),(834,3186987),(837,1121530463943147702),(839,3481903),(841,34155991687194967395319822),(842,2435204432949642608646),(843,3055923),(845,299601136580997818180438376462),(848,3547447),(849,963874236656754774),(850,626472622208469581314871468167),(851,7490224873471770607772),(853,80273610948675),(858,3547457),(861,14647165200672710262850),(862,14942313105852063088706),(863,711649014735487006),(864,1121523315976560841),(865,193528073035868),(866,76473524235168649802096790),(867,1035908187906162790),(869,9335151509363786260680),(871,11437373169657520209951),(872,139100771688602),(875,126455515504777),(878,3514711),(880,13557440685),(882,3383643),(884,133050705985670),(888,100949475365906288218857546),(889,1121528814205984976),(891,1080944184179867760),(894,2941281),(895,2941263),(896,1400676665629884454),(899,1094504467327066318),(901,7890565457472276351061643988418570),(902,1612380482799722594),(903,100949106403997718168330257),(904,1094477526137757862),(905,11437526291494759243798),(909,202866405605456),(910,1116972981198831736),(913,846779546028187787),(914,112736502093620529255030818),(915,15838961803),(918,130304208896135),(921,1035941177416278159),(922,125356406628524),(923,1085489020191482032),(924,129757540368588),(929,1121521666105204940),(930,4169432588351825117201),(946,98967590469656),(947,8965964399367460831366),(956,125356406571179),(963,3164355508978533652147665203617806),(964,9298001285247925452954),(965,11437373169657520111641),(973,2821381864944671919760607952217801469595492431),(974,76473265800571343117942840),(980,76473524235184043233566873),(981,73450766964290802591318220),(982,9187528014429429596364),(990,36573585126071831024336951),(997,1121521666105114777),(998,914332989542064274),(1000,819735405792378934),(1002,102264380407942),(1004,80273610948672),(1006,1896081970556502072),(1008,113261778665550),(1010,117659825176662),(1011,1008886590141939808),(1012,3383607),(1014,1288077325875011613),(1016,133605831188693),(1018,133605831123122),(1020,2914918868503522131982),(1022,1771099121151404851217),(1023,6899902035466106880046),(1024,2066283061724846432270),(1030,1139544312226742453),(1031,16241819820),(1032,626472924476854022259514900667),(1033,8966153550553824026798),(1035,129757674373292),(1124,1080959577744613423),(1125,12322934001327489499206),(1126,125359158403281),(1127,9335174032309725266120),(1128,133606166601898),(1129,3383655),(1130,1445712661903589414),(1131,3383583),(1132,2629919),(1133,176473696845846),(1134,2398328957551734112278),(1135,3247018808625449869326),(1136,2941231),(1137,9150621011627119288416),(1138,1445681871819456526),(1139,2398346971950243594262),(1140,9150666047626010296409),(1141,846779546229465235),(1142,3579082729848245256240),(1143,2941215),(1144,157784281120816),(1145,103366643826715),(1146,3449209),(1147,3088705),(1148,74962367014717751138255046),(1149,4464634540573453647920),(1150,3088753),(1151,133606233923782),(1152,1026940026482163865),(1153,3383599),(1154,4464580493531446706232),(1155,36574175471427284195803161),(1156,4464634536726706651192),(1157,13872496542763753201752),(1159,34155733486838173420216342),(1160,3088695),(1161,255041945181199821217651351566),(1162,139102986518701),(1163,3088743),(1164,66497229585940075653529739),(1165,623996739915974262897808957505),(1166,3481959),(1167,1026940026280878283),(1168,1116994972370542679),(1170,3547423),(1171,238046348001294),(1172,32946918275615548856664098),(1173,102816082608270),(1174,11142297321521979711530),(1175,792372905941800154085466693646),(1177,1139544862318100653),(1178,828762948495417479),(1179,1008889887535603799),(1181,1441214007528063023),(1182,1080949679992873053),(1183,2482463),(1184,1139544311555645621),(1185,418878751112421390),(1187,34155733428283682555551775),(1188,1094477525801844870),(1189,11437526296992653131814),(1190,1135043461982617785),(1191,9334989363281035919438),(1192,3023207),(1193,9187577559523492823249),(1194,36574175493949131160223792),(1195,129754184671371),(1196,132502896615563),(1197,166578092195854),(1198,102816283074587),(1199,139104596893867),(1200,139104396050640),(1201,2028478670243140771177216585777168),(1202,1121523864993988761),(1203,1139547611231568050),(1204,2398346971950243561486),(1205,139100905775168),(1206,9334989346787019325468),(1207,1139513522008596634),(1208,963850593868234838),(1209,3514721),(1210,2892097),(1211,176478126571600),(1212,3481935),(1213,3514703),(1215,3449143),(1216,157786428899408),(1217,1288072926217846801),(1218,3579082726550717153306),(1220,123157987172448),(1221,3579082725450198777904),(1222,138548264124550),(1223,1139536065151606984),(1224,1445681871819423758),(1225,11806425149669825175577),(1227,2398324453952576495638),(1228,2810167),(1229,1292563883072208918),(1230,16980418780),(1231,3449175),(1232,2810143),(1233,3247018808625449877526),(1234,3383639),(1235,238048629981240),(1236,1022417731398590602),(1237,8486326530506415587462),(1238,3209981194295308443674),(1239,7896026205551691227270),(1240,1891538234929102862),(1241,26599578134329822517215302),(1242,1117010367546572857),(1243,1040432131183337622),(1245,2892119),(1246,3514655),(1247,1117015865104793657),(1248,14315123807345938333762),(1249,16980418748),(1250,16912908460),(1251,176473696845838),(1252,1139547611231617208),(1253,133606032556210),(1254,16309330098),(1255,103366643826827),(1257,1589797059895279630),(1259,3579082729848245289008),(1260,102816149790886),(1261,129755929600175),(1262,1139547611231699122),(1263,1855549574715473976),(1264,133606502359210),(1265,2398346971951317434382),(1266,3383631),(1267,2765619106930692532674086320391231087764168735),(1268,1135044010932306022),(1269,12322934001327489499150),(1270,1139547611231748312),(1271,2744607),(1272,1139543210634641553),(1273,2941271),(1274,3247018808627060531226),(1275,1139544312227045589),(1276,1040432130981970062),(1277,2398328957551734079502),(1278,76473745650164369412513973),(1279,121508115734677),(1280,116560246309013),(1281,1008892084880662555),(1283,9150670557827942875312),(1284,16711983288),(1285,842274297670213779),(1286,8892357585753643548848),(1287,3481969),(1288,1292595222710714416),(1289,30225064149931420949954570),(1290,13557538989),(1291,1135039063399211180),(1292,1441187618644942865),(1293,136351858475181),(1294,103366642786347),(1296,102816753819802),(1297,188022327369750),(1298,16926990841658739207225358),(1300,16616688737389691836617105506075492358),(1301,1693488165703065656),(1303,455616342022563348727372857480),(1304,119306676412550),(1305,2398346971951317467150),(1306,175934544551992),(1307,8265105211560008229007),(1308,136349642858551),(1309,139102986395821),(1310,1085492868750647503),(1311,11142297321521912561678),(1312,13872496542762075086873),(1313,13208332681418425950255),(1314,139104060145781),(1315,15167873163),(1316,15167496235),(1317,15167774859),(1318,11806461178466844139537),(1319,927803650880184337),(1320,139104396001450),(1321,139102985822317),(1323,102816149790862),(1324,1349348908758268468719131320668490253776183325),(1325,1139544860908806325),(1326,139104597450972),(1328,34154552728568326877552662),(1329,2398346976349900914710),(1330,97025631923318545212702776),(1331,139104060407989),(1332,103915594293390),(1333,310374740667037483506130161724326087721007),(1334,626464154967882281909660164144),(1336,1080977169931051089),(1337,1080959577744744497),(1338,1080943079768596527),(1339,6715326495140123959319),(1340,1085494518957596873),(1341,3449191),(1342,1026942225639637192),(1343,74962293209726508034818248),(1344,851282596235452572),(1345,1121521666642092236),(1347,9298280542513307254996),(1348,13872496542762007986201),(1350,31435871654542306642878486),(1351,101717040849048),(1352,75264635363109006095352008),(1353,1139547609687875765),(1354,716156463526002742),(1355,1085492869623087313),(1356,8539496118570289373311757392994342),(1357,1094477526070509718),(1358,1094477526070542490),(1359,129755929501835),(1360,132505111208081),(1362,3579060207452397428761),(1363,8929070911221921120426),(1364,569517707998579937309006938246),(1365,12618009843415447429145),(1366,1585320401323089945),(1367,1540278906014359574),(1368,1585333595798208599),(1369,1116992773347090489),(1372,18112759891526742782501742838389424141),(1373,3579064714899308666909),(1374,436897544447172630),(1375,1288077324264357913),(1376,1094498968359362743),(1377,247614305056154502556540813318),(1378,134156727935186),(1380,36574175471422335386845231),(1381,842273746773524627),(1382,1121528813870252208),(1383,188572754444368),(1384,3579064714900986707990),(1385,72846488431799447537066040),(1386,1026944424662892697),(1387,134702725243050),(1388,1094477525802115206),(1389,3579064710499651502097),(1390,5111781306087153272170663478304815),(1391,1099011914909311159),(1392,12988012083498749386766),(1393,101167352135815),(1394,9298240001317547622554),(1396,34155991763780352464134191),(1397,5866758253904959512715),(1398,3579064711052628934726),(1399,12359710381037968343054),(1400,111225344855148633803726895),(1401,34156139369260889183813712),(1403,13208413754460270772294),(1404,1035929081647349934),(1405,1967621536400123802935793364901902),(1406,4169450606599229603919),(1407,1288077325875011610),(1408,35364769950886800243834932),(1410,950360688727310483),(1411,1121529913046130869),(1412,7896134317234737184967),(1413,8966162581944348033224),(1414,8560329705974331457736),(1415,1040455772629491847),(1416,74962256293719262832951494),(1417,1121530463808970968),(1418,1139547611231781084),(1419,29319845718421472788291606),(1420,103366643654795),(1421,1117015867252736089),(1422,1441218405574606873),(1423,131957033582792),(1424,102816284008602),(1426,4169319985712931749905),(1427,1288077324264382489),(1428,1094475876803010707),(1429,8597223194669492920498),(1432,3247018815222519644185),(1433,75264598474125007253782681),(1435,3579082729848245289016),(1436,9298253519815964197066),(1437,1508749307959001105),(1438,1121529912375042229),(1439,134702725243034),(1440,792729753094414482),(1441,1139543212044173516),(1442,1020159315771765876592269074488),(1443,103674724075314193145274424),(1444,4169432579004432842800),(1445,139104395952309),(1446,544757697290793403921059741836),(1447,129757540491469),(1448,129757540491470),(1449,842273747780214938),(1450,133606166577322),(1451,139102986281117),(1452,3210026235790281293849),(1453,102816283836555),(1454,1008927826257715356),(1455,9335137996365880893652),(1456,344406135431822642820013765181537199210543),(1457,1932097572630626384),(1458,1139536064882999453),(1459,1121523314298642585),(1460,4464548965583463874585),(1461,1094507216106086601),(1462,1139547611231822012),(1463,68915671611063231336136860),(1464,132506990485703),(1465,132506990485680),(1466,235859270705244),(1467,76171477315283916290687186),(1468,133606502359242),(1469,100067639132214),(1470,1139544311555875029),(1471,65289410679057909309161617),(1472,1139544311555596466),(1473,1139547610761617589),(1476,127008761258150),(1477,1040432681274515591),(1478,623996742240588306150480822446),(1479,1135043461982617789),(1480,132506990739537),(1481,132502963167313),(1482,1585320401054597195),(1483,157240564899854),(1485,103366643826861),(1486,176478126538832),(1487,139104597278893),(1488,1288077325875011598),(1489,235851754438736),(1490,1094478076094898330),(1491,1121529911972421813),(1492,1026942225639629000),(1493,1121529913046376658),(1494,4169432588352093806640),(1495,1139543212178481356),(1496,109962371137673),(1497,1094477525197996179),(1498,8965964399369138708614),(1499,1099011913835520147),(1500,1026942225236975816),(1502,117269494144196338226946082),(1503,14942159955973921529862),(1504,1026944424931295389),(1505,122105197422654854925770786),(1506,102816485294234),(1507,1094478076094660755),(1510,103366643802266),(1511,133606166700245),(1512,1085463729074946190),(1513,119311374639250),(1514,8486322025257252274310),(1515,1139544860908757171),(1516,124258639757450),(1517,36573843430029008950460454),(1518,8117414157133615882380),(1520,1121529913046163637),(1521,103366643761299),(1522,1085497266528559277),(1523,157232243384334),(1526,1661885444017373222),(1527,571996609764109550677930729494),(1528,12483723436),(1529,1135011021960126620),(1530,98416425255046),(1531,8966135548799832473746),(1532,68915413334124900717248646),(1533,1094505014129746092),(1534,1040455773166289031),(1536,9335151502765642449052),(1537,626454483561325359927453483055),(1538,8597191663976556691608),(1540,279805884750272098667825020966),(1541,127008760782983),(1542,9335169526511208620205),(1543,1099001468475031648),(1544,1121528813870399654),(1545,1139531665762648237),(1546,9335174031210079281335),(1547,1121528814205796553),(1548,62266542610596735996182554),(1549,927828388952268815),(1550,927828394320977935),(1551,12322888959833724805134),(1552,13577312602188029632529),(1553,12617969311018801094687),(1554,1585329197751664719),(1555,132506319167658),(1556,5571209475025610727438),(1557,3568255358670103675185909797356260992454246429),(1558,125356809289900),(1559,1026919682899566764),(1560,846779545692659851),(1561,846779546095444138),(1562,846779546095444141),(1563,98967590518814),(1564,75263159357832243644145800),(1565,12081004608),(1566,8892118868581959295122),(1567,824256600088977543),(1568,76171477315281164491440278),(1569,87419295309888),(1570,4464634536726975152184),(1571,102816283992218),(1572,8966158068998334627974),(1573,133606166544550),(1574,1035945567341568064),(1575,133606233923750),(1576,76473745672655979001831570),(1577,102816753819818),(1578,1860043827621675046),(1579,76473487157030168680571050),(1580,121510397894802),(1581,9003105604190109843602),(1582,76473561196211341052076178),(1583,65289410570967669760229511),(1584,968374537145409671),(1585,139103389049005),(1586,139103388950701),(1587,842269349196808334),(1588,138548934877277),(1589,1117025214175510701),(1590,8892375604000980631728),(1591,36574175471427282584936465),(1592,123157785837661),(1593,1860030631871332366),(1594,139104396050608),(1595,9298276039463032750258),(1596,846779544618786955),(1597,1139547611231781052),(1598,1139513522210095274),(1599,6899802946929194852494),(1600,1017926778034184330),(1601,138553498763357),(1603,123709286932626),(1604,1040445325188653191),(1605,1040455770549117063),(1606,15839346731),(1607,1139547611097161909),(1608,1026944424327389329),(1609,96768768532615),(1610,828762948562706598),(1611,9335115476167445512380),(1612,132506319184045),(1613,8265100726655300206736),(1614,134702725243019),(1615,1067480117562171565),(1616,1585329197751697487),(1617,1013431425616298014),(1618,13577348635934797389872),(1619,111225640025577860217970735),(1621,134705611301043),(1622,65289410570967669760229521),(1623,1121528814205984944),(1624,9335174030106943537182),(1625,139104597450940),(1626,75264524628591469214933137),(1627,1139544860908757149),(1628,133606166700233),(1629,1089994265327247447),(1631,1080981022584717456),(1632,7896161342680993431751),(1633,76473450484243693716340912),(1634,8929061902373466046630),(1635,626464157735231702525732356240),(1636,846779546430816403),(1637,1121522216330772632),(1638,6936818041062713122950),(1639,134702725243055),(1640,139102986543292),(1641,9187582055974079889589),(1642,65288783476248604570755208),(1643,136126905203972540194209550650157849239558),(1644,128106460790951),(1645,1135020365459497041),(1647,3342435),(1648,114912791191690),(1649,851281496925184150),(1650,125909249671372),(1651,15369781454),(1652,1876174),(1653,16175112368),(1654,1135033563759697991),(1655,1117024664487215270),(1656,1135043460975173737),(1657,1099011914909589718),(1658,1062973769357050028),(1659,8966180596340978229422),(1660,1103480874954039442),(1662,1121523863249158325),(1663,8265069165717538734161),(1664,1135039062660710570),(1665,1117018063994454136),(1666,136351522848888),(1667,103366643810479),(1668,711654513434615946),(1669,1067447680156934282),(1670,968375087236792473),(1671,76171477315281164759933111),(1672,2687484825982317330004174831910110443809988655),(1673,76473708765689468830515373),(1674,1139541010403442861),(1675,15235186860),(1676,1026923531660058796),(1677,8412526040113690525830),(1678,1089984369185923153),(1679,9187451429043555442858),(1680,13872496542763753201720),(1681,15828445958451483123804),(1682,133056746537130),(1683,1085463728873529489),(1684,112713499254954),(1685,108202661326189092844003375),(1686,842269348726972551),(1687,1094478076094898346),(1688,896317493198766215),(1689,1094477526137757831),(1690,139103590678684),(1691,68915671629080378624761991),(1692,9334903784443359772702),(1693,101167351849095),(1695,846779546229514387),(1696,851276548451647627),(1697,828762948696760467),(1698,846779546565165203),(1699,124256693625002),(1700,1135039062660751530),(1701,5829819707764255350814),(1702,968375087236792467),(1703,1040432681274720431),(1704,7600770183740147687454),(1705,1022419932166848682),(1706,1121521114201645228),(1707,6789226075723257692294),(1708,9187577545775906193560),(1710,564557786411420262863350186122),(1711,8486430115490425069607),(1712,1616818657659502606),(1713,9187564043226314096814),(1714,1139547611231748280),(1715,8892357580805304287377),(1716,963870386016215063),(1718,123157383315552),(1719,544755279439118145865691332752),(1720,102265050619931),(1721,963872585443115031),(1722,31131869213123432016953358),(1723,9150620988537844391975),(1724,9335156016808616886326),(1725,12322780866295170981919),(1726,11437373169657520111647),(1728,1094478076094898349),(1729,851276548451680422),(1730,1441214007528095791),(1731,1441187618913443865),(1732,9187320822454532907143),(1733,1135039063398908045),(1734,968367938397724810),(1735,134705208270944),(1736,134702725259445),(1737,2914801762269296582678),(1738,2398328957001978265617),(1739,16711983320),(1740,837769598330101899),(1741,594274089419844137426158207116),(1743,9187406391946964574286),(1744,1099011913835569335),(1745,136351187296376),(1746,136351858401432),(1747,13577893641308697395248),(1748,8744693534779314937998),(1749,36573843362462369485094960),(1750,846779546430840979),(1752,23112760237626918520178374970135780590815587721247),(1753,96768768458891),(1754,932341891634380939),(1755,8523413693231168536719),(1756,1288072927291629594),(1757,932345739992227975),(1759,1121530462734844057),(1760,8892380109249002995888),(1761,8892393618398617657520),(1762,8892294512816187367510),(1764,132505044361386),(1765,1094498968627724434),(1766,134705476690092),(1767,96768768655375),(1768,36572404367797585227046926),(1769,117570471175457090184601610),(1772,97025631923314147166126128),(1773,930995593641541237308813656120),(1774,133606166569126),(1776,57128423450335020332531856),(1777,8892393618399490113712),(1778,126456052375695),(1780,9335174027911678861465),(1781,75264524628598618456662192),(1782,5132066197918555916760076021604497),(1783,851282596235403420),(1784,1139547611231649980),(1785,36574175471427284128694297),(1786,117658415185998),(1787,1139547611231387821),(1789,1612483287136919590),(1790,12987052816778924785737),(1791,1855518784631537712),(1792,1139547611231740086),(1794,139104395854000),(1795,7896026205551489368087),(1796,1292559484488859662),(1797,9187442420744721891414),(1798,8892294512816187121750),(1800,139104060121269),(1801,9335137998564903846064),(1802,76473745663674069051441309),(1803,76472970814850733650313416),(1804,1139544311555612853),(1805,1139544311891157173),(1806,61149619872303442622764128263282851888),(1807,1094504467326804141),(1808,626471715551056920128569614422),(1809,8707912668511504793767),(1810,8412557571359268765846),(1811,75264635291046463315312792),(1812,68915560944110687875334290),(1813,1441218405574606903),(1816,138551015956659),(1817,6715317470896962609180),(1818,1135009922784092310),(1823,130307430187179),(1824,119311374639259),(1825,1099011912292032595),(1826,9335137994166723109044),(1827,130304678666394),(1829,788225053955334286),(1831,8006323827735697784880),(1833,1094500066327421100),(1834,995398333932773533),(1836,138551150207133),(1837,1121529912039489715),(1839,102816149520430),(1840,1121528813870096557),(1841,842269349196734606),(1843,6604722588596890099850),(1845,132506319282349),(1846,1288072927291629590),(1848,1139547609419391129),(1849,9335174031210079502548),(1851,125356876398763),(1852,8929070911220243120262),(1855,9335174016363518066841),(1856,1860125195172528142),(1858,9335174031206992199852),(1859,8412526040113086693531),(1860,6936818046012461826194),(1862,8707709982336601014428),(1863,1139524517728985244),(1864,626472923148467750028482674841),(1865,1139533863712153696),(1868,16617053857906804222961999335368351754),(1871,1744450650320982378149293051691014),(1873,68915671624574030218207382),(1876,1139547061072363632),(1878,129756265144459),(1879,76473708517959602951004314),(1880,9335169524309299749043),(1882,596758433196515690610768224312),(1883,1080949679992332315),(1885,1139540460647669941),(1886,15369461943),(1887,34155733486838174628380719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2084689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x16947028e210c5d 0x58c0fcc88f0892 0x1f8c44488651122 0x3762106c4bb097a) (w 0x856149893b0862 0x374c4e0889103f2 0x22425e84bb041a 0x22243f188950106)) (q (w 0x23dc49d41f990ca 0x1694156888f1bb6 0x7e43ce889116c2 0x3812106c89506b6) (w 0xa4c44782218892 0x22541ad841b0512 0x208c44989b5041a 0x19c00980150176))) (q (q (w 0x546d8857a8177 0x106a106c1bb1236 0x383475a835503f2 0x225470285a50512) (w 0x1e5c52c888f0892 0x1f8c4118893136a 0x2ec10688651112 0x19e009801500ce)) (q (w 0x148a05dc21110f9 0x372a033c1bb00ce 0x7e615e8d3303ee 0xd4c106c3571a2d) (w 0x282c15e80691b96 0x1f2c21f80cc8457 0x4ac6c4816d00e2 0xca61978a090072)))) (q (q (q (w 0x8ae197822b1189 0x39e2194c0990651 0xca473c435186b6 0x4ec1978a0b06b6) (w 0x8ae197822b06b6 0x239a194ce910691 0x1a4184834b020a 0x108416a4377857a)) (q (w 0xc24144810501a2 0x231416ac2bd06ee 0x5c40c5809300aa 0x31a41978a0b0376) (w 0x23140de81f886ef 0x8ac1978a0b06ee 0xdde012801300ce 0x16ac3e58e711d0d))) (q (q (w 0x62c5048e8f1d5a 0xdee0dd832f1416 0x362437482490651 0xcbc505837b1d1e) (w 0xdee11e83448653 0x8ac1bb81570651 0x4c012832f1416 0x61418d415780ce)) (q (w 0xc6e1ab8d808457 0x15340fb832b0016 0x61415e8dcb03f2 0xdde46283298306) (w 0x270c0c186a506a1 0xca6194837706b6 0xaf463b820d0685 0x1c40da420d96a6))))) (q (q (q (q (w 0xca410688c486a3 0x8341ad8640841b 0x62a106c32916a6 0x273a194c0070012) (w 0xdde7438d1906aa 0xda40688b750d65 0x34bc68b834b04c6 0xb521cac30f1a1e)) (q (w 0x282c0c5809300aa 0xe5216ac1710376 0x24e049806100aa 0x1bd435a893b1181) (w 0x2b2c2a08222872b 0x343c049818b0242 0x31a446282d50656 0xdda049c1bb0652))) (q (q (w 0x62c69a81bb1d1e 0xb5604981bb1416 0xb541958e8f1d0d 0x8340dd80931a6a) (w 0x94009806702ae 0x1c740b989708127 0x121c50041739416 0x2b8c16ac16d02ca)) (q (w 0x5ca1bbc0390256 0x23140dd8377037a 0xcac718878882e7 0x19c0ab820d02e6) (w 0x5ce04980250026 0xd221dec1f90dd1 0xef475682491d62 0xdde1068a0b06ee)))) (q (q (q (w 0x3abc1dec73516dd 0x5cc69a83770656 0x940ab820d0126 0x148c03380130376) (w 0x97c0d740138376 0xdea033c357068a 0x2ed41a1409386ae 0xd541ac80c282af)) (q (w 0xc2c01182d48187 0x148a0b9c12b15c6 0x4e0dd80130812 0x83600380090325) (w 0xb56008800f0325 0x1b1a1bbc0131095 0x4468b800f1ac6 0x136c4eb437b8016))) (q (q (w 0xf466986208867 0x32b221bcc390f96 0x2f742858b650f96 0x1c41af820301ee) (w 0x1b842d6826e887f 0x1843e6807106be 0x58421f81bb0326 0x8360dd820d135e)) (q (w 0x15444ce81ab0c5d 0x6ec16a41ab8aa6 0x10dc285863085ab 0x10de19885fb06ba) (w 0x6ac21b820d05a9 0x107437041ab82c2 0x110c01e80d5019a 0xd7c03881b516ca)))))) (q (q (q (q (q (w 0x1cc0d8420d8406 0x83421b8bf085ab 0x58642081610356 0x148a0d5c35f06a1) (w 0x6ec012837702c2 0x160c31141618026 0x5ba106c7cb0712 0x1cd457c43518082)) (q (w 0x110e1978a0916ce 0x5920d8c0fd0361 0xc140b6448781f6 0xe245b383d315f2) (w 0x1f2c31186210bf2 0x304a255c32f1412 0x3312258c35f0a16 0xd7c258813b0956))) (q (q (w 0x233a255c32f0402 0x1f2c73886210886 0x331a221c32f1412 0x38a226dc0fb06ba) (w 0x441978a090e6a 0x110c28584db09f7 0x110e1978a090956 0xcbc504843709f5)) (q (w 0x941bb84430956 0x121a0b0c1610026 0x4ac185800b0046 0x10de0fa8d5686ef) (w 0xb1600981610589 0x1e3c148807d041d 0x51c3e9883f0e92 0x83e1788609002a)))) (q (q (q (w 0x275c42282890441 0x27241a584a907da 0x83c63888470336 0x212c291832f002a) (w 0x4c0dd8161058a 0x83e25980da82c3 0x20ec40d88490232 0x110e532836c858b)) (q (w 0x81c27486f50a55 0x4140e48be70382 0x726259807d01b6 0x41418482b317e1) (w 0x93425980db108e 0x20fc3e981950cf2 0x1934104804c840f 0x18fc37a830b0d0a))) (q (q (w 0x2af41a7852b020a 0xc94103878f18e2 0xd2c221830f0642 0x543e9883f0966) (w 0x70421a8cd6809b 0x45c08888d714da 0x13cc27a84f709d2 0xdac4eb80db0d5a)) (q (w 0x20dc3e98015009a 0xfa2026c4b3107e 0xc3c18488470566 0x446420834b0886) (w 0x275c2798b4b07d1 0x13442284490222 0x210400a81c90e92 0x36c082883f0fa6))))) (q (q (q (q (w 0x8843a4404d8966 0xa241498291108a 0x544258849009a 0x4c0b082c51076) (w 0x37da009c1bb0a46 0x22044e48d9f06b2 0x1474268804d910a 0x5c449741118026)) (q (w 0x250c57441178382 0x19e20b0c08d0856 0x1a4412689bd17ce 0x8442f8827b138a) (w 0x27a43fd88b1118a 0x205c11f8a508393 0x22f42be85a50a86 0x81e6cb8e711392))) (q (q (w 0x81c41983150391 0x2594310856f02c2 0xd2c20d830f05a2 0x4720b0c08d09a2) (w 0x1b2432d83970422 0xecc1b786430c76 0x13bc00e89d70826 0x9ec0bd817909d2)) (q (w 0x235c48189e50382 0x28cc4b486ad03d6 0x12440a3816106d6 0x314208ec015011a) (w 0x39c43bc895f087e 0x365c46488c11d6e 0x27a4738837a82c3 0x365c2ea85d71c8e)))) (q (q (q (w 0x5860b8828902c2 0x584108881f1d3d 0x8d413e81e9003a 0x12440a383450686) (w 0x5860b8810509a2 0x37ea0e4c93316f5 0x25945de856f0cfa 0x1ab41b4830f0622)) (q (w 0x84433688d714f6 0x129c00383a883d3 0x16b4408422187c6 0x2a4426c8d1706fa) (w 0x39c42f68e010996 0xb166cb88c1117a 0x1a3c17b8a1d04f9 0xdee336866f12fe))) (q (q (w 0xd1416682351449 0x7045f381710cf2 0x2ccc45d821106f6 0x20cc3fd88b1118a) (w 0x3221d9c34b002a 0x13441bd821116da 0x722064c015011a 0x7020e4c82f0bda)) (q (w 0x72406482f385e6 0xd2c1b283b31ce2 0xa2c04684d11b2e 0x9f2064c015051e) (w 0x7bc11b83b511c2 0x2efc37c86890e12 0x70c0e0811502f6 0x2ccc45d821103d2))))))) (q (q (q (q (q (q (w 0x1fec4588873118a 0xa2c14984d11066 0x25920e4c015051e 0x5820f4c4d1040e) (w 0x5e427480c30d86 0x70c0e0817102f6 0x1acc46b890312e6 0x7a418783690d5a)) (q (w 0xa4c16280c90392 0x13446cb8025023a 0x54088808d0026 0x123423782228187) (w 0x5b40b48023057a 0xc2450589650c42 0x30c097832f0616 0x30e009802509a2))) (q (q (w 0x23421589430531 0x24045bf40c985a2 0x1e6c082850b16ca 0x2bec6bb875d1b26) (w 0x3aa431984f30e0e 0x106c18783150192 0x21c40dd80250696 0x2343fb88ad115e)) (q (w 0x20c400a851d1106 0x30c00988c3118e 0x27846bb827a8193 0x3aa435682351206) (w 0x3244a3836b1466 0x5428e8883011a 0x30c00988c3118e 0x1e6c1ad8c968193)))) (q (q (q (w 0x3aa43ae8e0516e6 0xa241498291117e 0x540dd88c70192 0x30c457851d1106) (w 0x7474f40c98026 0x231c32788c28223 0x220c457808d0192 0x4c28e80150186)) (q (w 0x85474c81628187 0x2e42064c0830112 0x13cc307852d0ade 0x169431786330bd2) (w 0x12f425d80c910fe 0x21e43ef88630886 0x25cc35788f5110a 0x32618c836d0d66))) (q (q (w 0x4761ac83550779 0x21ec0dd80c906b6 0xd6c3ca40c9910a 0x235c064841b17ce) (w 0x221418c836d0d5a 0xda410888d48193 0x14f42a0834b10fa 0x31d439c8c970ade)) (q (w 0x1d3c22784550b4a 0xa4c148894f10fe 0x221444080c90512 0x2202064c87b0632) (w 0x147443d88850d8a 0x14740648821025e 0x193449281168193 0xa946bc41178d6a))))) (q (q (q (q (w 0x20b42d28e050c5e 0x1084216842b0e8e 0x45c417883304ea 0x54046841b0632) (w 0x15bc62741178696 0x824108860f116a 0x586336837b11ea 0x22d40b1c54117f9)) (q (w 0x1bdc34d82090422 0x5c41a28bc7046a 0xb5c16681610382 0x22f40ca86791632) (w 0x18244f388a50fde 0x183a0b0c34b011a 0x249447a82751726 0xb2416b82f30cda))) (q (q (w 0x2b7445881950cf2 0x234304851d0376 0x384a0e4cceb0696 0x81e67581e98b4a) (w 0x72210ac5a50c01 0xd940b0834b040e 0xa24149828b051e 0x5400980c9022e)) (q (w 0x7b46e841618186 0x32404681610393 0x58600a80130186 0x20a441681e91065) (w 0x45c144829302c2 0x4c06180c90696 0x22c474c4117802a 0x106c519835b03d6)))) (q (q (q (w 0xda435688d70386 0x8dc51f839682c3 0x2efc32186890d92 0x7241b7817902f6) (w 0x12ec1b781610516 0x13bc08a852b0826 0xe4c211817b09d2 0x25cc13a81c10386)) (q (w 0x1ad446b890313ca 0x1e1c1b486ad0d66 0x4420b0c08d0632 0x70413d817b02f2) (w 0x25a435688d71206 0xd6c661411186d6 0x20cc3cd85a51c0a 0x44414482910e8e))) (q (q (w 0x20a43e7881f105a 0x51c08b894702c2 0x182428e84910376 0x4c06180c9011a) (w 0x22ac33d4117802a 0x3aea0b0c565118a 0x3a8a0bcc2150b4a 0x23141ab817b857a)) (q (w 0x4bc28e85691166 0xd6469a86708393 0x5820e4c1c906b6 0x45c09781c9025e) (w 0x30c30480c9011a 0x31ea061c013002a 0x2fc4064c5ad06be 0x211c42584d11ce2)))))) (q (q (q (q (q (w 0x45e28e820b1092 0x58619582b31a19 0x30c00981170029 0x2d9422a83e8822f) (w 0x169431786330bea 0x20e44208c03108a 0xd7c1ae8bf08393 0xc643a481c903d7)) (q (w 0x212c423808d0216 0x5441c820b1036 0x9345f8410b8a3a 0x1f4c19083250cf2) (w 0x10b413a41ed907e 0xdb40e486b50e92 0x65441c808d03da 0x7b61a588471096))) (q (q (w 0xa441b281c90e91 0x211c425834b03da 0x1d245b98d668393 0xa2414885a51c0a) (w 0x7244a38111108a 0x212c4238161027e 0x20dc41c820b011a 0x12440a388410fa6)) (q (w 0x45c08582f10a3a 0x4e00a80130186 0x2c643f382bb1a7d 0x6140c187e68187) (w 0xac41958af88217 0x45e2d68d6c8223 0x226470a8c7b0662 0xbe41668694827f)))) (q (q (q (w 0x20c46b87e915fe 0x24ec20d86ad0112 0x35b2041c1190526 0x1694550862f1b1e) (w 0x23cc57f40898892 0x1ab453188d7055a 0x22444e893b0106 0x26fc08c8d950ea6)) (q (w 0x228c4338015104a 0x36040958ea28107 0x4fc04182bd0186 0x227c45188991312) (w 0xcc42da40898026 0x20c0cd8c7b17f6 0x224747889f1132 0x20e00988a3110e))) (q (q (w 0xd0c4e781210315 0x20c15e80c39d46 0x3a3c44f88990376 0x4c45188870112) (w 0x148c00988a31d26 0x20e009883d0376 0xc3c044ce930835 0x21dc04684d11392)) (q (w 0x26fc044413f8a3a 0x147443b808d027e 0x16b41f1859a8113 0x4fe28e84b1047e) (w 0x228c41e80890029 0x2260098083113e 0x38145b98e93192d 0xa24149889d0b4a))))) (q (q (q (q (w 0x1ea404441c99132 0x20f4451889f0392 0x4c0418899002a 0x20e0c483e28027) (w 0x2b62044c12512e1 0x4944c641c9824a 0x60458c81d103db 0xcc4005420b98fe)) (q (w 0xb14210816d1542 0x14ac650852d0952 0x2e9c08142158072 0x5b40b284d717a6) (w 0x1bd435a836d061e 0x6244c68039042a 0x148444288b3039a 0x9240f6421598d2))) (q (q (w 0x7b663f834503a2 0x231c259831911d9 0x82c63481ed042a 0x31fc44280810ebe) (w 0x2254419884b0a42 0x5403d88c50f92 0x55a126c0250026 0xa2e0c081d1024a)) (q (w 0xa3e2a08c0b15b1 0xc3c104803502b9 0x9ec0598dcb0d16 0x193432b854106da) (w 0x244c13a88bb0d6a 0x231410a875f19b6 0x82c0f68189131a 0x20cc290888518fe)))) (q (q (q (w 0x1c3c45d415d912a 0x263404a828f0ebe 0x1a444bd88c5178e 0xd1411a805d04f2) (w 0x22540ae81cf0686 0x23b20aec521110a 0x244c45d41ed98d2 0xd1404a828f19b6)) (q (w 0x60410581570686 0x12cc18c88c503da 0x1484442815d118e 0x543e488951066) (w 0x212c12680250026 0x1f2c22c861c82bb 0x31745fd85b71b52 0x31fc4e185ed18f6))) (q (q (w 0x12cc18c84428417 0x16445fd8340842b 0x93663d84cb0b5a 0xa665c18de91ce1) (w 0x1f12158c5910c5d 0x8543e342f3849a 0x2f2179c7b905e6 0x6040cd830f0416)) (q (w 0x31745fd89331c8e 0x17b4290802518fe 0x2f66f884f318f6 0x73c1a18e4717f5) (w 0x143a05ecc7b017a 0x39c4549840309ae 0xd1455381811706 0x8fc14c87788417)))))))) (q (q (q (q (q (q (q (w 0xbcc05e820b1386 0x16b4005420b8026 0x2f640fb85db0c5e 0xd145f182b70312) (w 0xc8629089c30682 0xcfc62e85f50ef1 0xc96190823f1386 0x7421b2c4b30885)) (q (w 0x31fc19283430392 0x9400982f30642 0xa3c05d869a8393 0xab403d82351106) (w 0x1d7438788b88177 0x224c38e8095051e 0x1644679437b8492 0x22321c9c62f0c62))) (q (q (w 0x176c3088db70966 0x82410883930bd2 0x2ec1bd83190d36 0x1a4415688f512f6) (w 0x9e41a18bc70d1a 0x8d40e4807b039e 0x5417985210642 0x224205dc20b0026)) (q (w 0x2ec461831906ca 0x61c19240bb8416 0x1a444bd870e8393 0x302c13c87471056) (w 0x176c3e8807b012a 0x7241a18bc703a2 0x8d41c98249152a 0x148441088230642)))) (q (q (q (w 0x5405d87af105e 0x345a05dc0250026 0x16b42d587cb1ce2 0x2112105cc7b0996) (w 0xbce2d085a515e2 0xc96420820b108d 0x206c19282151091 0x2ee0ae80bb1076)) (q (w 0x2f620aec0691189 0x57210ac17303ee 0x3a8a0aec32f1416 0x360415e8c410a9a) (w 0x5743e48127118a 0x4ac09086be82bb 0x360415e82491d46 0xd963e283259a5e))) (q (q (w 0x8521bdc15d1386 0x14840c08189067e 0x85609383091416 0x1b441248d890dd1) (w 0x2f45058215068a 0x4c1bd815d065e 0x36040bd40bd804a 0x49c05e867b042b)) (q (w 0x4c0ae89c306f6 0x211c09d819a817b 0x27fc0b2413b865e 0x1f541bb802316ae) (w 0x49c185884102fe 0x1bbc50782f282bb 0x184031852b0b36 0x20e40ae8c710322))))) (q (q (q (q (w 0xbcc2cd415d8a42 0x240c02e805f0e2e 0x1ec69d827b0faa 0xacc104815d03a2) (w 0x49c184830b1652 0x110a0aec5211072 0x12cc423815d061e 0x1ec4425813b1092)) (q (w 0x5405d80bd1076 0x1f2205dc0250026 0x82c3e240bd8a3e 0x37f209dc51f0f7e) (w 0x28744a5415d884e 0x240c3f4827702ff 0x94c3e082110cc2 0x4ec3e383190f8a))) (q (q (w 0x147c3d887af017a 0x147c3d887bf06ca 0x2ee00980150176 0x4ee19885f10c41) (w 0x1f220c8c5a707bd 0x115464b419b8026 0x1cfc0cd8e050b4a 0xa4c14487bf0f86)) (q (w 0x4c00a80bb0522 0xbce108855c8417 0xcfe18c84b30c25 0x124c21084eb0819) (w 0x15bc4bc86dd0bae 0x252c5ed869d0d3e 0xd9618c82110722 0x16a41a280830b35)))) (q (q (q (w 0x11b2041c521047e 0x2e9c1a180ed05de 0x2712177c331056e 0x23043af81910106) (w 0xa4c14488c505de 0x16a472940838522 0xe242a087390fea 0xbbe0c88ceb0afe)) (q (w 0x174c2c881871b95 0xab42b783410686 0x33b4108836517b6 0xc6425982ef1176) (w 0x20cc3af8885118e 0x20c16988c5112a 0x5405d82910512 0x742041c20b0a42))) (q (q (w 0x92437b8125012a 0x22f419081c9178e 0x270c0f4829314e6 0xa2401280150106) (w 0x212a041c20b0176 0x20c420884503d2 0x5405d82930512 0x49c10a88c48107)) (q (w 0x5a204ac28919d6 0x1f2c1068621091a 0x2544254125865e 0x5405d87c905a6) (w 0x5e204ac0830026 0x1efc3e18197064a 0x22f20bcc2930f62 0xa4c4538845042a)))))) (q (q (q (q (q (w 0x27c409241c9824e 0x5e410381c8824b 0x4c00a8083012a 0x2f2041c0bb0512) (w 0x1f0c3df828903d2 0x2ec041851f0526 0x2f62041c013002a 0x1ad413a40959a2e)) (q (w 0x271205dc08106d6 0x25d4650417986a6 0x221472c8c6906d6 0xb4c290834b1182) (w 0x10844c541c9802a 0x9ac634820b8baa 0x8361a5835704c6 0x14843bc800f0129))) (q (q (w 0xcc41758432812b 0x83472c8c6906c6 0x23c06042758696 0xf8c310818915d6) (w 0x9a465a8a150bde 0x33ac0c887cb0a42 0xcc41758620811f 0x23c3e5817906c6)) (q (w 0x33ac462875f0322 0x72413a82890522 0x38cc3d2408f802a 0x208418c88828183) (w 0x2dec18c8d048393 0xc6425981ec84eb 0xc9644a8833118e 0x1504680833918ed)))) (q (q (q (w 0xc642598dab19e2 0xd4c44a8833118e 0x2304462832506ae 0x7b2192c34b05a6) (w 0x231c18c84b302f2 0x5e644a8833041a 0x15d41a481811905 0xe243fa853d0b22)) (q (w 0x174c2eb842108aa 0xd945ed82ad0ade 0x64445d8ced0422 0xc6425988c505de) (w 0x21cc44288c70ebe 0x225441987fb1162 0x5e4144829119d6 0x9400a808f064a))) (q (q (w 0x212c0cd85210106 0x148469a83bc811f 0x220425483ec82f3 0xb12026c87f009a) (w 0x393c0f6cd3514d6 0x37a4316404d809a 0x1e543d181ed0bda 0x34d402684f309f2)) (q (w 0xd2c1aa835902f2 0x12cc4eb404d86b6 0x22fa177c883058b 0x1acc25989731942) (w 0xbbe177836b13ae 0x283c3088a5315e1 0xd9c35786b111ea 0x1e943ca80c10966))))) (q (q (q (q (w 0xbbc279893d09f2 0x26d427c8ebe85df 0xbbc43a888f0f2e 0xd541a58179009a) (w 0x1f1a026c35906b6 0x1e1465884f9058a 0x2520bcc5210f72 0xb1669a835906aa)) (q (w 0xc961ad83591962 0x1edc3e38d11078d 0x340a1b2c7b90f5e 0xb141b243778966) (w 0x540268179064a 0xd6c1aa834b0026 0x3a1445e404d86b2 0x22d20bcc4a91cfe))) (q (q (w 0x132c700853d1a56 0x14ac37588bd11a6 0x5e649e882d02f2 0x24f40bc87bd117d) (w 0x20b4447852110fe 0x65a0bcc2930f86 0x65e1448ceb012a 0x25cc297842112d9)) (q (w 0x30425983690d66 0x30614482930f4a 0x1bd435a827506d1 0x30427c83770a56) (w 0xd6c1448ceb06b2 0x65c3f2834b06aa 0xd6c1ac804d02f2 0xd2c009801506aa)))) (q (q (q (w 0x211c5078e1c809b 0x171a060c36b0d62 0x210c2b78d2b12a2 0x132c7008d650a7a) (w 0x3afa0bcc81b108e 0x31c41778179061e 0xd2c422842b03d6 0x31c410541799072)) (q (w 0xd2c1af826304d6 0x2ee21680ba832f 0x12a4105cc7113ad 0xd2c04a8e7106ba) (w 0x19ca13ac1971082 0x25842f4862d0842 0x23d44b986110b4a 0x36ac35786b30ade))) (q (q (w 0x212418c84b306ce 0x206c1a5817904ea 0x1bf417941798a42 0x210c210856f0a5a) (w 0x398463885d50ba6 0x39c45f8835f04d6 0x2cda13ac8410f96 0x12cc0f582c598e2)) (q (w 0x27c413a88490632 0xa4c14888450e92 0x148441c81790512 0x13441d87b11036) (w 0x20c1a58013002a 0x32c40f6404d811e 0x147c28e87b709a2 0x1cfc14880ba811f))))))) (q (q (q (q (q (q (w 0xd6c1ac808f0f36 0x1edc1a580bd06aa 0x4c00a851f0a3a 0x4c026851f0f62) (w 0x49c71a404d8106 0x23e026832f0336 0x25cc4608ca11109 0x38d418783670d66)) (q (w 0x2ee63485210696 0x834338820506c5 0x2ee0938e590176 0xaf454d85631881) (w 0x9ac2e98a07118a 0x49c1698ceb0ce2 0x23c3e480bb0512 0x1340418013002a))) (q (q (w 0xd641aa8c36811f 0x49c69a8e248177 0xd541ad83590176 0x1340418013011e) (w 0x65c0608844811f 0x210439a832f0696 0xcbc18482dd1096 0x4c04787b1024e)) (q (w 0x1d2205dc083009a 0xa4c1488845024a 0x49c42080bb0512 0x5402687b11096) (w 0x2ee04780250026 0x3061a581eb0415 0x88c2d28e2318e9 0xb14187830b02e6)))) (q (q (q (w 0x1d244f8834b03d6 0xa241498291108a 0x2ec42484b30182 0x1ec429081271096) (w 0x4c00a808f1076 0x23e0268083004a 0xd6475182bd0f89 0x4bc3d887bf017a)) (q (w 0x20c009808f0a3e 0x97467a404d809a 0x14241b040838b32 0x2dcc2448e16811f) (w 0x31d205dc62f0c66 0xfdc31940bd8ade 0x932060c0830b2e 0x20f4451889f1d26))) (q (q (w 0x3a4c05d4125809a 0x228c0c888990b4a 0xa4c148889d0ea6 0xfd453f40bb8512) (w 0x5ce39c859706fa 0x9dc1a582350641 0x5e635a864d06ce 0x22740b9c5a502e5)) (q (w 0x34ac179853d11c6 0x84445181790e0a 0x21dc44c889b113e 0x147c29080bb110e) (w 0x15044a08e448177 0x278451d877882f3 0x15044a088990e0e 0x15044a08521022e))))) (q (q (q (q (w 0x20f441280bb113e 0x4944df88a31016 0x2ee02680130f76 0x228c44c86c5113d) (w 0xd6410a4117824e 0x45c05d4125898e 0x4c02687bb107a 0x13606087388027)) (q (w 0x345a05dc0131069 0xa64265824d06b2 0x30642b886110ba 0x104c21180871585) (w 0x13ac08d815d0a52 0x25cc249849709c6 0x2d8c38140878dba 0x15c460482f309ce))) (q (q (w 0x21a08bc2110856 0x14f4695870312f6 0x218408b885b02e6 0x215c060885f1886) (w 0x214440e87d710aa 0x14844278c4d10b2 0x200c42980bb0a3e 0x380442e40bb8026)) (q (w 0xa3c1a140c190c2 0x6041ad828b0642 0x2a08bc4f90f22 0xe2c279821f1476) (w 0x25ec4b980870a52 0x184c14685c6810f 0x17a4383862c8237 0x15bc579860d0b42)))) (q (q (q (w 0x45c2a085210252 0x216c21580870e5e 0x21742a081791282 0x30442f8c4310c2) (w 0x215442b8025106a 0x207440188530fae 0x1484427851f10a2 0xd0a012c0bb0026)) (q (w 0x21e2f38dcb01da 0x30ea05dc20f10bd 0x215c14c824d06b2 0x217405d88350183) (w 0x20743d988530232 0x25cc5ca89ea8177 0x337a08bc42b12f6 0x1c0c38f855b0236))) (q (q (w 0x10ac10881170e5e 0x1c2c4e041178ae2 0x27ac1ec83db09de 0x170208dc9bd12f6) (w 0x1a4438f827d1492 0x45c25d84bd0236 0x5cc42d842b0ae2 0x215442b84cb10be)) (q (w 0x2164108884d0fae 0x57642e884f103a 0x25cc4bd8b95081d 0xa246b0855a82e7) (w 0x5e64b08e050ade 0x9ec2ad82890179 0x10840b986910e06 0x215408b885b02f2)))))) (q (q (q (q (q (w 0x14fa05ec2110fae 0x70c210810f022a 0x25ec08d885b02f2 0x21343eb8855137a) (w 0x216a087c53d0422 0xa242b7857118ea 0x1a44381827b0ab6 0x2f425d84bd021e)) (q (w 0x57429e80c110be 0x213c60d883510ba 0x214c05d88510a3a 0x207442c82110f66) (w 0x4c401802510c2 0x1754152874a804b 0x30ea05dc421085a 0x150441a8c631282))) (q (q (w 0xdf447c40bd90ba 0x4c05e88608183 0x34bc41a4025804a 0x43e009885c817b) (w 0x20d408884c11875 0x4c012885d10c2 0x216c2d980ba8223 0xafc0fa40bb8856)) (q (w 0x318c2d6804c822b 0x1362a08e1b1876 0x386c61d8c631069 0x44408788610a82) (w 0x1de2009c013004a 0x446e5402584b6 0x3484424410f8e6a 0x2f9a088c843108a)))) (q (q (q (w 0x59a08bc4f91302 0x352c3e1411b805a 0x1934492827b0382 0x5ce39a8dca82bb) (w 0x5e616e82eb0bc5 0x65e252849b02d1 0x66e41c808d0f61 0x7b643f82950e9d)) (q (w 0xef2105c55119e9 0x1de2106cd1719ce 0x83e68b8bd919ce 0xc1c571812103e1) (w 0x14843e2424d8612 0xd0c4e7818a84eb 0xa3671386308517 0x36a147c1811441))) (q (q (w 0x214406dc109096a 0x9c400987b30eda 0x5ca14cc51d0a4a 0x22d20b9c0111a2e) (w 0x12fc44142c58722 0x12fc42442ef8ee2 0x5c4368883485e7 0xc8637a89250382)) (q (w 0xc8429684f316ad 0xc9661d83218176 0x12fc29581231069 0xcb4318885f09e6) (w 0x213c19282e305ce 0xa643d98c1b0eda 0x48e29282710026 0x1ecc60d8321109d))))) (q (q (q (q (w 0x2d4c41a43218532 0x216a192c1c102e2 0x14ac21584f31696 0x6442f43638a5e) (w 0x1bac1b184a9097e 0x1db4427832511ae 0x4c14c87b31836 0x30ec091852504e2)) (q (w 0x2ec08b41238642 0x235c37583628177 0x306c091879117ce 0xc8614c87b3109e) (w 0x217c00cc32d0031 0x1db419084a9097e 0x30ec29282710026 0x306c09187910176))) (q (q (w 0x2ee14c87b3109e 0x1c3c42c804d10b9 0x10b429786eb13ca 0x1db425a8521109e) (w 0x214429282710026 0x402026c0bb0a3e 0x6bc1a1850901c2 0x1c441a81810356)) (q (w 0x149413880131876 0xa3c41a40e183aa 0x2ec026874b01c2 0x257c05e404d92d6) (w 0x217461d83370bda 0x2f613885250026 0x179420184690a1d 0x384416d863118ba)))) (q (q (q (w 0x13442e80bd05ce 0x20d2026c0bb0a4a 0xb8c61d80bd86b2 0x1a441a404d809a) (w 0x38628f885d1652 0x2f461d83551069 0x13605d804d01c2 0x2ee5aa826116f1)) (q (w 0x2f63c184bf118d 0x2252070c2f30ed5 0x23a2091c783096a 0x14ac29682ef0856) (w 0x13443041ab8a4a 0xa3e39a89dc809b 0x7da14cc0271535 0x1d6a099c1330272))) (q (q (w 0x159a179c881085a 0x10b463943218a9e 0x2c68d43258dd6 0x82c39a4363801e) (w 0x82e57c82b31a2e 0xb1e57c82c71989 0x10da1b2c95b04f1 0x12d444743778492)) (q (w 0x1040b6437b8efa 0x3441e68042872f 0x9b468540438196 0xed61368d8a8767) (w 0x36b21e3c2711191 0xbc453b43cd86a6 0x24e0c2809287b3 0x7aa1edc51d1109))))))))) (q (q (q (q (q (q (q (q (w 0x74c08f41eb86b6 0x74e07388ea823f 0x281a09fc093027d 0x80468943df99d6) (w 0x106e12e8d5c87db 0x32d2211c37f1bd5 0x80c09244278406 0x10ce6758a0c824b)) (q (w 0x326a213c2a5084d 0x15c43a2443586fe 0x110e1c583d4887f 0x307a227cd510f81) (w 0x288c432445992f2 0x121e1358d0088df 0x12362a983870939 0x12ae65288fd1215))) (q (q (w 0x20f2258c21919dd 0x225226bc83b0966 0x20f226dc8a30966 0x1c32274c849120a) (w 0x8ec14144fb91a6 0x1eec21f873e89fb 0x12cc44e443f8f8e 0x12aa293c8bf111e)) (q (w 0x135c42445298b42 0x14fe15d8d4c89af 0x35322aec2390ef1 0x2446d94565857e) (w 0x15ee1118a9a8ad3 0x3a1a2bfc2231595 0x34bc1a4835506b2 0x17922d7c2bd0486)))) (q (q (q (w 0x28c40b245b588ce 0x62438e45bf82d2 0xe4444045c1830e 0x123a31bc497116e) (w 0x3bc582448f8b52 0x18ee1708bd681df 0x179a31ecc4d109d 0xf8a320c0eb01da)) (q (w 0x1fc42864417882e 0x18cc2f485288c87 0x28040b345298c62 0x15762ae82868c8b) (w 0x193e1be85ab0d95 0xf522dac5f30b69 0x15442e8403f807e 0xa4c4c8454f8a9e))) (q (q (w 0xc8421e46579276 0xf661ec8e068643 0x377221ec26500f1 0x90c5ea465b8412) (w 0x198615687128487 0x59c0b682e50205 0x19ce51c881c8ccb 0x236a33bc08d1109)) (q (w 0x339233dcd87020e 0xdfc286467d8a9a 0xc94296468186fa 0x2c4a192c42d0102) (w 0x100c32146878be2 0x260a321c7070a82 0x1cda344c42d1302 0x100c53f469987fa))))) (q (q (q (q (w 0x1b8434c469b87fa 0x39c55446a587ee 0x39c2de46a98012 0x16f66cb8a9081cf) (w 0x18ba35bc107121d 0x176c64f895f1b06 0x8642588d17061a 0x145c0098161025e)) (q (w 0x1ae64cd81be82c3 0x2dca35fc2a316e5 0x2df428746c38b4a 0x1b1638385410806) (w 0xf7a363c37d16b9 0xd9a364c5a50546 0x169435f46d98526 0xfdc5dc82208d7f))) (q (q (w 0x31ec7088817142a 0x1b1c36285bd0b4a 0x145c2f68d971392 0x1b1c362869a8443) (w 0x1bee5d7850b0def 0x1bf63ca8be70f6d 0x1cd2288c5170a21 0xd14384c2b70472)) (q (w 0x68e0d181ad1caa 0xd0a0d6c7230ecd 0x7ca384c3450e12 0x34bc5d280610306) (w 0x1c360c181f68e17 0x1c3e1d2821b0ad9 0x25240c181f30681 0x6b639181ad0e27)))) (q (q (q (w 0x1c4a386c1850e19 0x41c7364713830a 0x1c5641687c30efa 0x30ca38fc9731941) (w 0x1cae1b482890696 0x1cde20183f713b5 0x30ca3a0c48f0e69 0x1bd414486b5146a)) (q (w 0x33c418c8ca1175a 0x21844518833118e 0xadc3a083db1182 0x11f42448da10bca) (w 0x190c39b850d0cfa 0x212c27982450a2e 0x1d1618c8a988e83 0x1e0c559808d1001))) (q (q (w 0xf6c43088330f92 0x11f424485e5055a 0x147c009869b0a1a 0x190c3408741002a) (w 0x33c45d647478a2e 0x221443088a30526 0x1d1c32184f31182 0x1d1e3a080150a2e)) (q (w 0x20cc3e486b70f05 0x1ade1ed88c11146 0x14323aacc1d04f1 0x36823b3c385070e) (w 0x1eea3c3c47d0912 0x5741b286f50356 0x366c0b883c7183a 0x106c1048029174a)))))) (q (q (q (q (q (w 0x8d4124857b1536 0x1a6c19e859b094a 0x147c0098e55002a 0x1d9c340851109e6) (w 0xfdc202840307fa 0x1e1c5c68da10a1a 0x1d9c3a382bd0c86 0x57642587410a2e)) (q (w 0x68c68b8c3d00cd 0x1fc45d385e50582 0x143423e848b0912 0x19e3b382450e6e) (w 0x11f42448ba71ab1 0x2e9c3bc859a8347 0x1d0c24d833d0806 0x41c4cb43fd9752))) (q (q (w 0x1e0c14482110837 0x218445d88330f92 0xff40d1850d0d32 0x14440338013002a) (w 0x147c42587670d02 0x19e0ae85170c86 0x14343a184890b79 0x1ada0d1c7670d02)) (q (w 0x1cdc00980150a3e 0x13cc42580670346 0x19e28b864302ba 0x3554699853f06ed) (w 0xfdc2cb859b067a 0x212c3c3850d0806 0x19e033851702ba 0xdb20aec07f0e91)))) (q (q (q (w 0x68e14987450d5e 0x1bd41a58317134d 0x13442958c010ed6 0x20f427984a90906) (w 0x12f435a8c2a867b 0x1bd414b829b0976 0x15c46508bad09d2 0x13cc1f286f7108a)) (q (w 0x20fc41c87d31082 0x20f43c78849106e 0xdde03386c51086 0x169442285710bb9) (w 0xb0c16e862f0b42 0x12242da84830d52 0x210c1bb850f08fa 0x19c27986c70d8a))) (q (q (w 0xc6428b883d1072 0xdde424881b106a 0x3843a486bf0025 0x25cc296852b085a) (w 0x1b0c144836d0d66 0x196c08843fd907a 0x19e416682d705ee 0xdb41b482970536)) (q (w 0x1bb435a86a111ea 0xff44228ca10dea 0xc641bb819516ca 0x210403384f3106a) (w 0x206c41f88390fa6 0xa5e28b883d1092 0x1a2214dc19b022d 0x1aca166c5a309de))))) (q (q (q (q (w 0xd841b482631a46 0x169463d8e110696 0xcf44e485bd061e 0x17b441e84f30d8e) (w 0x1774422433d906a 0x38442b785830b42 0x1d0c68b89c90c3a 0xcf42858b650192)) (q (w 0x20f440d884109e6 0xa5c70084cb0bda 0xa5e03388390a2e 0x1aba19ec99b1cd9) (w 0x41c55e43778cbe 0xbbe3b882ef0977 0x12f603385170d89 0x15c44108d5f0345))) (q (q (w 0x220c0e4887f10fa 0x13a62b887448347 0x1d12286c1070679 0x238c35785118422) (w 0xc6475f893b1136 0xf8c15185688a7f 0x169453f89db086a 0xa2447886fc8b47)) (q (w 0x914495828100f6 0x824380894a8bbb 0x168c43f85710bba 0x1fc42da853d055a) (w 0xbbc00987370a1e 0x724410887d0f6e 0x1b1c43b88830f2a 0x832177cd350a3e)))) (q (q (q (w 0x29fc64b835506b2 0x34d428f86c70b4a 0x1cac1b645a380ce 0x24ac39984a68bbb) (w 0x252c17c8209020a 0xc642ee86ad0fd2 0x398c1064643848a 0x45c344807b0eba)) (q (w 0x1f1c450842b02ee 0xadc32187a5117e 0x11f42da8483055a 0x19c27987370a1e) (w 0x1df22dac51f0d8e 0x22743e188e90976 0x3afc45044bb8f42 0x4c51c84bb0a7e))) (q (q (w 0x147c27985b5002a 0x23414487fe8977 0x15c408b8bad00f6 0x20ac41687af0856) (w 0x12ec418878d104a 0x13cc28f82ef0b46 0x145c25e829700ce 0x23452b880285df)) (q (w 0x2eb408b828900f6 0x1ecc42d85710856 0x213c279851f0b46 0x214c42f88590f22) (w 0x145c25e829705de 0x328404689d285df 0x22846bb87c70526 0x13a44d844bb917e))))))) (q (q (q (q (q (q (w 0x1eec1088293011a 0x1c52274c89b113a 0xd022d1c6f5124a 0xd6c2dac2451ca6) (w 0x15044a0820e8c87 0x41c14489968cb7 0x357c3db87710d86 0x83a083c8210346)) (q (w 0x68e2d2862f0bea 0x13a429f85a30355 0x3afc41644bb8976 0x41c0d184bb104a) (w 0x54009865b1566 0x13cc58c813f0c86 0x270c5b2851f0a0e 0x19c177829706b6))) (q (q (w 0x19cc286876c820f 0x16d400a80130422 0x2c6409f865b10b2 0x41c427881d0f66) (w 0xd6c283851f1386 0x41e033829705de 0x143c1fb84030b2d 0x1644708413f96fa)) (q (w 0x345c14741a39282 0xbbe24d8966851f 0x145c2f6811d1801 0xd64499411d8a3e) (w 0x120c5d385bd077a 0x147c363811d08fa 0x12f4265854d0a2e 0x19c08385ed052e)))) (q (q (q (w 0x16b42c88d52823b 0xd6c4e18e150996 0x142c28485071022 0x19c14b8107023a) (w 0x2e940308d2e820f 0x108414d801480c3 0x21042d28a7f0d92 0x315208ec78f0f62)) (q (w 0x45c3758bad04e6 0x21142158ca10ae2 0x210c3448749023a 0x1b1c36281770a7a) (w 0x19c279878f027e 0x147c3d888491072 0x2bf208ec517107a 0x168442280e10ade))) (q (q (w 0x1c1c5b5816111fe 0x20e40838067073a 0x129a070c517107a 0x1dac0978d0d0bbe) (w 0x2dc439c830f064e 0x13cc2d283fd0df6 0x20e4420810700ce 0x399a0b0c5171092)) (q (w 0x8241868285057e 0x1ce4099853d0ab6 0x197400a85a112ae 0x234c50782890526) (w 0x1bac3778bad0e92 0x21146508571059a 0x2d94070884302c2 0x20f43d8811d0a16))))) (q (q (q (q (w 0x212441a85170a3e 0x19c27988411072 0x3aec1de40e1820e 0x1e1c69a850f0806) (w 0x145c03381070982 0x68c19b411d8a3e 0x34bc09c8d33042a 0x142c1ad867d0e16)) (q (w 0x41c03380e1023a 0x1d0c59e8bf081c3 0x476420850b0192 0x255c46681330441) (w 0x38408382a31c0a 0x19c2d28517027e 0x2a846aa820a8273 0x540cd81170842))) (q (q (w 0x4fc3c788410272 0x47428b86c5107a 0x1ec4033810701c2 0x15cc1b041398a3e) (w 0x2ea424d8c01142a 0x1d2409c85bd0906 0x1b143d881770d12 0x145c28f883d0d8e)) (q (w 0x210441c811d0f1e 0x3842f6810709e6 0x127c184411d80ce 0x36842608d551392) (w 0x4742f68c15057a 0x19e033810701c2 0x389468c8c530611 0x41e6a0867e81c3)))) (q (q (q (w 0x4766b483d90f5d 0x34c209cc54d152d 0x17c40b9413f8062 0x305c2c182670c3a) (w 0x17920b0cd970846 0x17bc23e8621151e 0x82e4d084988347 0x58201fc3ad007d)) (q (w 0x153409c898f1506 0x17b427f8503093a 0x18742c1898e8273 0x17b409c84c91b2e) (w 0x112c2e487388273 0xa046f2828282c3 0x8866b881be842b 0x1ee44118d751119))) (q (q (w 0xa6e03f81c2852f 0xb3612286a70b3d 0x2f9a1d6c2e70665 0xfbc2e243d991b2) (w 0x10c437587170a5a 0xff6046841087df 0x27aa201c4390165 0x37641b6442393de)) (q (w 0x12ee70481c2893f 0x12f6003800d0279 0xdde49d83770295 0x7ec4b4824f0975) (w 0xc7e18f83231786 0x11c12a80170339 0x2c405981c101b2 0x11e168807d0386)))))) (q (q (q (q (q (w 0x13c00e82291451 0x70413d827901b2 0xb44492864d0386 0x13e3798542803b) (w 0x2c4a06cc5b317c9 0x99c566419d8bf2 0x741b542558de6 0x33200ec6b506da)) (q (w 0x6a40d28167119a 0x12ee0c48b5a8647 0x2a22264c42b1739 0x235c47a86ad0426) (w 0x2d12109c3270cda 0x10c458044e98d5a 0x14ac2bb847705b2 0x25cc30986110a5e))) (q (q (w 0xddc35786b311ea 0xaba1bbc3271276 0x9d2157c5eb0d2e 0x4c3bf443181b6) (w 0x78456a853a88ef 0x105e1fa84168a13 0xd54285c359101d 0x38143618c970a1b)) (q (w 0xa2414988bd0b4a 0x14fe42388c51156 0x13e42bbc35b0f45 0x108422a852d192e) (w 0x12fc29544559156 0x2e0c27988c30b47 0x3814152880f1696 0x211a22ac5a508aa)))) (q (q (q (w 0x10c444f45b59706 0x22443e5877f1506 0x203a218c8ab0e86 0x1cdc00945c9942a) (w 0x18cc28e84e1108e 0xe0c2d585b50b92 0x10c41ee852506fa 0x10c428c889e8863)) (q (w 0x224406d877e8863 0x138644f851d0026 0x22ac4078d1918f9 0x1cdc39383e28b6b) (w 0x16b451d86d113b6 0x16d612285b48b93 0x276c2a1841d13f1 0x9142d68c630b92))) (q (q (w 0x16d642388c50b6a 0x234578801d0e41 0x21bc45484e11102 0x172629288150fe6) (w 0x10ac5788cbb0e35 0x9d428f88811122 0x4c29f85c90f8a 0x16d440a8525009a)) (q (w 0x364c2b586368b93 0x15ae046810911be 0x19c41c581051345 0x1e8c01e817707aa) (w 0x2b542848507131e 0x2204455856b0efe 0x224428d87c50a32 0x19c21eac56f0a2e))))) (q (q (q (q (w 0x1874461860b1852 0x1f1445585090c4a 0x15ae254856f0a36 0x12bc4fd86bd063d) (w 0xf542b5877f0212 0x108468e84250852 0x1b7c39085c50b86 0x21bc454853f003a)) (q (w 0x16ac2d688470fe6 0x220404685171122 0x227c28d87c50a32 0x16842d288bd0b92) (w 0xc7e42e85b5102a 0x141c407823f1d19 0x1e8a1eac51b0c66 0xd2c1ad836b07b2))) (q (q (w 0x1f1475d808d07aa 0x146c423853f1102 0xc7c2da88150a32 0xf5610b892a863f) (w 0xaee15d80e50691 0x390a1eccc67001d 0x13442944258bd2 0x10a61958308809b)) (q (w 0x146439c85030c65 0x320439182cc895f 0x55a166c5190a36 0x82c0e241578e26) (w 0x17542a181608ad7 0x172628c8caf0ba6 0x2852305c461181d 0xb8c3184637882a)))) (q (q (q (w 0x196e2fd86210c87 0x19f62fd8e110c41 0x1a06131826901a9 0x2fe2344c3f707c5) (w 0x2f4234bc00f0016 0x2a9a34cc6970476 0x2acc33946a998a6 0x1ade1ad8df08ce7)) (q (w 0x1af63798553152d 0x1af2207cb3b081d 0x14b235ecb13033a 0x286435989730786) (w 0x1d3c43b82a1100e 0x398435e8caf0842 0x1f842d98255084e 0x2c4c2fd819d109e))) (q (q (w 0x63a02bc057061e 0x3c00585b10d82 0x9543798d170022 0x154c2fd8057147a) (w 0x294202bcb13033a 0x63e2a78d170ef2 0x96c63d854314a1 0x16940c780d90baa)) (q (w 0x6764238c8f031f 0x68c5b2898f1801 0xb8c196819d1be2 0x63c2fd8e710c42) (w 0x15c2a789610b06 0x14b431b8d6c831f 0x10841b486b312e6 0x520cec34b088a)))))))) (q (q (q (q (q (q (w 0x1d2c534811700fa 0x1ecc61d879110a6 0x11242228421033a 0x18b42798b650832) (w 0x254c1878e11192e 0x365c51e85f90c42 0x19ea03ec18f0882 0x214c41287751406)) (q (w 0x63e2d28c96822f 0x1ce203ec52100f9 0x20e20cec59707ea 0x1f8449981a386b2) (w 0xa8461a40198032 0x642f688808787 0x132c440401980fa 0x38440d18d16884f))) (q (q (w 0x150c4e481a398f6 0x1f400c85a5084e 0xaf441c401980ae 0x15e2f685e30996) (w 0x354c41c407d9102 0x27240d185ad0b22 0x15a03ec07d0a86 0x314c31040578a82)) (q (w 0x2202213c5fb0347 0x1dc202bc07d00ae 0x9142ee407d864e 0x17cc52d81728b63) (w 0xe1c44288811476 0x2c341e08566870f 0x14642a088808acf 0x159c1e5858c8c6f)))) (q (q (q (w 0x18de28c85170c6e 0x220451d89410fc1 0x14642998839110a 0x1c5c27d8c948cf7) (w 0x2d242e3830f0392 0x15c4210884f053a 0x220c43f863710fa 0x14643a7867b0a7a)) (q (w 0x213c0e4836c89f7 0x221451d8d530e22 0x156c41c8209048a 0x1c8438b86b511a6) (w 0x108427d82890b8e 0x21fc43e85710a66 0x150c29e85191106 0x213a27dc6370cf6))) (q (q (w 0x2a6c18781051b2a 0x20e41048d5f0e22 0x540f68c1d0d26 0x146c3db874f09f6) (w 0x21fc43e85710842 0x19ec2a185191106 0xe1c41c41ed8c6e 0x14cc0f68c91070f)) (q (w 0x7b628c851710f6 0x156c38289250df9 0x82403d835b0a7a 0xa041418c3317b2) (w 0xa4c40382450ad2 0x15c441c8885109e 0xa2428c88830a36 0x2504631810e89f7))))) (q (q (q (q (w 0x20e444288810a82 0x21f428c887b0a2e 0x2212087c51909f6 0x235c59344fb8a0e) (w 0xdb43b887950d5a 0x12720efc1e103be 0x146438384ff0c4a 0x12ba31bc5410a2e)) (q (w 0x16ac1fc85e70672 0x1eac5e783211982 0x150431b853b1972 0x145c41c88851102) (w 0x146443e81ed10f6 0x1f603e81de8643 0x21d4427832103c2 0x220c28d87b70a2e))) (q (q (w 0x77e28c887f021e 0x1f60f0807d109d 0xc864c7803d01b9 0x28ec36880630d11) (w 0x2c9c3b844af8dc2 0x141c4c787950a2a 0x145c43a887b0a62 0x19ee28d85190f6e)) (q (w 0x1af61a5836b109d 0x14a629d84a90a51 0x14a433dc5870cf5 0x20e444288810d7a) (w 0x171c39086b5124a 0x1f40ef85550ae2 0x1edc43a887f021e 0x146428b88830a36)))) (q (q (q (w 0x7b433d407d83da 0x1af4522410f8a6a 0x1b5435d84ad1216 0x32942d083eb0876) (w 0x166a0efc86310f2 0x9143448c330c56 0x213c14988070ad2 0x283c35681df0512)) (q (w 0x19b433788d711ea 0x263c1d78881021e 0x21d443f887b0a4a 0x2bc28c85171106) (w 0x3682087c55500fa 0x43c44241df929a 0x18dc440410f8a32 0x1464087887d110a))) (q (q (w 0x2082087c5191072 0x42408c877102f6 0x213a0bdc87b020a 0x18342f48da10392) (w 0x125c4d287290c26 0x20e44428a3b02f6 0x1edc1db83b90762 0x220423088830a36)) (q (w 0xebe28c851710ea 0x234c0e282730ab5 0x12ac3988729124a 0x150443e85711216) (w 0x368456085e90a7a 0x1cc449281be84e7 0xc7408485e91512 0x10ee44187711042)))))) (q (q (w 0xab4427834b16b1 0x208421d85e50c62 0x20e4276888504e6 0x14243b884b90212) (w 0xebc4b183e507d6 0x149423084631102 0x21d443d886310f2 0x145c441851b0f6e)) (w 0x57c0af0a32 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,14794586003383372562438),(5,125356406571143),(7,125356406571147),(8,125356406571155),(9,15033811097),(10,1425454),(12,1139547611097399374),(14,8782530966338704686193726175043598),(15,62871522110311706454532236),(16,109961297395849),(18,125356406612139),(31,38552277366826182375814960730726334598),(33,53198639705774138227523718),(35,3189376807222061793794119817057447900182994961),(38,123157583757359),(39,9187568552324171063504),(43,1139547609419595854),(48,1094478076094898315),(51,133605495595214),(52,73450139594831816683872402),(62,9150666048175296086094),(65,1062973769558474926),(67,8966135550998989988018),(68,64683398103131866398802006),(71,76472712510876511884443820),(73,102815948316811),(74,125356406571167),(85,927837191354318991),(86,963870386419859607),(87,5030594721221887263685964653535310),(93,133606166577325),(94,1135043455740551257),(96,74962367014717751138296006),(97,4624854911611386536693529253740697),(100,1139547611231264925),(108,1139543210836074669),(109,53332152672281),(110,534854176828936409132123234440),(112,8412557571358731878550),(115,102266997989527),(119,116010826260627),(121,175934276116540),(127,15052993570294320398402),(131,842269349196906635),(133,8264983604474263158880),(135,9150666048180396892238),(136,113648177709826069249294392),(137,2951834876848101343246),(138,1094475326778589318),(139,67706561215907175256784927),(141,65288156192370657376403591),(142,963870386419859479),(143,716158662683549838),(145,1135024764042879065),(146,76473708517959602481078422),(148,1044962122311057582),(152,1094475325906346131),(153,1022435325195247754),(155,824246153117778006),(156,9335174031211086225629),(157,1121529912375025817),(159,109413756493959),(160,1017924578943811722),(161,1099011912359174291),(167,3209985700644520189978),(168,2066283061724846440470),(169,3793251322183958780422254418452494),(171,1094478076094685318),(174,837748700829966351),(176,8892380106501096349902),(177,1094501717473804423),(185,1094500068139368620),(188,133605830926517),(189,601701125672261917540742324247),(191,767579650770084912868771586086),(198,102265185861787),(199,9335137994165582364860),(200,132504909906065),(203,7933050312382290796692),(205,927843788423290895),(206,129757540393166),(207,34156139337732942140547119),(209,9187577545776241746090),(213,106394622792125097779667036),(214,8965964399368870273158),(216,66498779112442267255906444),(222,1094477526070411403),(228,9150512902143969075257),(229,932341341542989959),(233,103366643605651),(239,623996742166720263963106812087),(244,1139543212178243760),(245,16980091037),(246,1117024664084422734),(247,2900067),(248,91819019944070),(249,94018043199622),(250,98416089710726),(251,124804368777350),(252,73450139590326567721648266),(253,14905419600110310195234),(254,95117554827398),(255,99515601338502),(259,139104395690160),(261,1292580927314640918),(262,7600900830466244067484),(263,113261778665610),(265,86749762600709384632279065),(266,1035927981665935530),(271,8523413684433464967302),(272,1288131758478581782),(273,126455515504774),(274,126456052375686),(277,7896048723000072126550),(283,163830185680906),(289,69520134529876093897367686),(293,837765199746654346),(294,828762948696744074),(297,133606166216734),(298,1121528813870252205),(313,22198897975632678544883664063549026254511927410710),(314,16242040862),(325,6936818042712249041042),(326,626472924513693461712236642456),(327,9335174031210213441708),(331,4665484102188652691194403675619342),(332,8965959893569615552647),(333,1288072926217814033),(343,526967339380793362),(344,1139544861378576555),(349,842273747041968275),(353,837769598330101906),(354,8855473044873370263623),(355,73148498426729669506531502),(358,1017937223461855407),(361,1135039051855175727),(362,66498483964537087903039633),(375,9335174031209475530930),(377,1089984369185792081),(393,842270998598623371),(397,1094477526070567069),(399,1139543761732689985),(400,2821354642521776052110289732651670548157505681),(401,37887480688580778025843551789403717768),(402,3579082724901046837265),(404,86871888846983),(414,23878351220449002249248790),(415,113643491624268673533354039),(424,534850550051387489403224064134),(433,125356406571175),(434,1771099123350428139534),(443,20106865596149392771553927849016762390),(444,1044962121035997319),(445,8855401009271242760281),(451,990909580061556814),(455,3579064711049407315990),(457,9335151513211137130667),(458,13024536355090798673967),(459,534850550051387489403358281862),(461,7674777890850203615367),(463,12618036865563303231567),(464,1085497817962438868),(469,69520909405732027682111622),(470,134702591033496),(473,130302598029450),(474,138554573168781),(478,8412557569709464338588),(481,1085470876840091821),(483,131951059410991),(484,136903225057464),(486,102816485187731),(490,842273747377438855),(492,68915671611061580860604555),(493,16913195086),(495,1117025214578606256),(499,4169432588352093814832),(500,9335137994165515092113),(502,9335169527061702738093),(503,1855545175393804336),(504,846779546028318867),(508,15168282794),(510,12322785372643577421855),(513,82211125134830995513655304),(519,24181431311139646203895822),(523,114912589373578),(525,2398324453952576544793),(529,10588940058398791647246),(530,1094477526070108243),(531,9335174016364055011498),(532,824258249557745814),(536,1139547611164516559),(537,1085489020795486384),(538,1008923428546789520),(539,828762946549137542),(541,5030644234591259111064829014827034),(542,918831641232777354),(543,5030592226601097161536542526013470),(545,8560262142083443261511),(551,8486430102296889712670),(554,871586261144307940823971667993),(556,15680196381248863199246),(559,1080987070167130256),(567,188030850195478),(568,767579348133044891700750114838),(571,133055940771864),(578,133605831155925),(579,9298240007367478976682),(582,133606032556246),(583,1117025214175502509),(590,1099011914909532372),(591,626454483561325360477209296944),(599,1139523967973204141),(600,9150666051479267631279),(603,122408203798455938494070850),(605,102816283877515),(606,963857191877664907),(608,1139544308938367149),(611,1139547061408456877),(612,1445717609303179343),(613,1139547611231699126),(617,9187573055923462873301),(618,29319698144468333356040209),(619,1117015867253014617),(620,9335174029561080512725),(621,1135030265761964121),(624,1089994269018931231),(628,124528694463666546408955960),(637,1013431426018943054),(638,96768768712846),(644,68917073743773313178738833),(645,1139543759316803764),(646,139104462807227),(648,1042418959786412277015595376687),(649,1585329197751664657),(650,1489759289743683247312242387753747607716418384246697304209),(659,9150666047630171045977),(671,133045269438511),(673,16242229475),(674,136355885326525),(675,206716307021912),(676,132506319446221),(679,16175112400),(686,8412557569709665730702),(690,1094492919300546707),(691,8560329705974331482318),(693,26297162157915291007500302),(697,1121529911972389045),(698,164713781428663573040849641862955673337890),(699,1139543759316803612),(700,2271889873848535090615370251567138),(701,73450729886136376067539078),(703,69520134534379144305860742),(706,8523350641186648252554),(707,136355549880550),(708,1121530463741853880),(709,136355080093896),(710,136355549880520),(718,139104597008557),(721,1585333595798208537),(727,5132051337498636936644635561001099),(728,1441254696840339512),(730,16241844399),(732,1135039063399170220),(734,9187577558973267247304),(735,55616491349509745386061958),(736,9150427321111833264248),(740,9187568552324171047088),(742,8892272006913349509262),(750,11806758476523107786808),(757,204517015191604),(768,9335169527061367193780),(769,1117027414004367540),(770,1135041812513849524),(771,1135043461982617780),(773,1099001466326876243),(788,9335142504911968256201),(795,1139544311891501277),(796,4464580488031405129753),(797,139102986346675),(798,1035945575864393792),(799,14315123789751604543522),(800,133605830647955),(801,1139544860908789941),(802,534854176644378894203255701640),(803,1508763056686546982),(804,1445717610041507888),(805,235851754471504),(806,3547439),(807,1139544861445988557),(808,3350793),(809,3481873),(810,3514641),(811,4169256925423617753102),(812,3318037),(813,1139547609688113333),(814,13577312604388730871887),(815,3449113),(816,11437787536557365993494),(817,3547417),(818,534854175943384603354314457224),(819,3416349),(820,2951834874649078087697),(824,8412557571358731739286),(825,136351656902713),(826,15532703509395867631641),(827,1135020358949396495),(828,30225396227354094496661532),(830,1139547610761855157),(831,846779546028261515),(832,7674696810111240904840),(833,1085492868750647441),(834,3186987),(835,9187573055923462799541),(836,121509860958346),(837,1121530463943147702),(839,3481903),(841,34155991687194967395319822),(842,2435204432949642608646),(843,1026919682832433294),(844,1085492866602885262),(845,74962293182703810289180872),(848,3547447),(849,963874236656754774),(850,132505983885485),(851,7490224873471770607772),(852,8929070911222122463402),(853,80273610948675),(858,3547457),(859,9335174031209676628125),(860,2066283055127776673814),(862,1441265143140433968),(864,1121523315976560841),(865,139104395796656),(867,123160135016604),(869,9335151509363786260680),(871,11437373169657520209951),(872,139100771688602),(875,126455515504777),(876,11806425149670160793647),(878,3514711),(880,13557440685),(882,3383643),(884,133050705985670),(888,100949475365906288218857546),(895,2941263),(900,8966144543904526360730),(901,8965964399369407144070),(902,1022419930287661190),(903,1040455773166362759),(904,1094477526137757862),(910,1116972981198831736),(911,1932106369059225679),(913,846779546028187787),(914,112736502093620529255030818),(915,15838961803),(918,130304208896135),(922,125356406628524),(923,121509793718447),(924,129757540368588),(929,1121521666105204940),(938,91281500151110780208930858),(946,98967590469656),(956,125356406571179),(964,9298001285247925452954),(965,11437373169657520111641),(982,9187528014429429596364),(997,1121521666105114777),(1002,102264380407942),(1004,80273610948672),(1006,1896081970556502072),(1008,113261778665550),(1010,117659825176662),(1012,3383607),(1014,1288077325875011613),(1016,133605831188693),(1018,133605831123122),(1020,2914918868503522131982),(1022,1771099121151404851217),(1024,2066283061724846432270),(1030,1139544312226742453),(1031,16241819820),(1033,8966153550553824026798),(1035,129757674373292),(1125,12322934001327489499206),(1126,125359158403281),(1128,133606166601898),(1129,3383655),(1131,3383583),(1133,176473696845846),(1134,2398328957551734112278),(1137,9150621011627119288416),(1138,1445681871819456526),(1143,2941215),(1144,157784281120816),(1146,3449209),(1148,74962367014717751138255046),(1149,4464634540573453647920),(1151,133606233923782),(1153,3383599),(1155,36574175471427284195803161),(1156,4464634536726706651192),(1157,13872496542763753201752),(1160,3088695),(1161,255041945181199821217651351566),(1162,139102986518701),(1163,3088743),(1164,66497229585940075653529739),(1166,3481959),(1167,1026940026280878283),(1168,1116994972370542679),(1170,3547423),(1171,238046348001294),(1172,32946918275615548856664098),(1173,102816082608270),(1174,11142297321521979711530),(1177,1139544862318100653),(1178,828762948495417479),(1179,1008889887535603799),(1181,1441214007528063023),(1183,2482463),(1184,1139544311555645621),(1188,1094477525801844870),(1192,3023207),(1194,36574175493949131160223792),(1195,129754184671371),(1196,132502896615563),(1198,102816283074587),(1199,139104596893867),(1200,139104396050640),(1203,1139547611231568050),(1204,2398346971950243561486),(1207,1139513522008596634),(1208,963850593868234838),(1209,3514721),(1211,176478126571600),(1212,3481935),(1213,3514703),(1215,3449143),(1217,1288072926217846801),(1218,3579082726550717153306),(1222,138548264124550),(1223,1139536065151606984),(1225,11806425149669825175577),(1228,2810167),(1230,16980418780),(1231,3449175),(1233,3247018808625449877526),(1234,3383639),(1236,1022417731398590602),(1237,8486326530506415587462),(1238,3209981194295308443674),(1241,26599578134329822517215302),(1242,1117010367546572857),(1243,1040432131183337622),(1245,2892119),(1246,3514655),(1247,1117015865104793657),(1249,16980418748),(1250,16912908460),(1251,176473696845838),(1252,1139547611231617208),(1253,133606032556210),(1254,16309330098),(1255,103366643826827),(1259,3579082729848245289008),(1260,102816149790886),(1261,129755929600175),(1263,1855549574715473976),(1264,133606502359210),(1265,2398346971951317434382),(1266,3383631),(1269,12322934001327489499150),(1270,1139547611231748312),(1273,2941271),(1274,3247018808627060531226),(1275,1139544312227045589),(1278,76473745650164369412513973),(1279,121508115734677),(1280,116560246309013),(1284,16711983288),(1287,3481969),(1288,1292595222710714416),(1289,30225064149931420949954570),(1290,13557538989),(1291,1135039063399211180),(1292,1441187618644942865),(1293,136351858475181),(1296,102816753819802),(1297,188022327369750),(1301,1693488165703065656),(1303,455616342022563348727372857480),(1307,8265105211560008229007),(1309,139102986395821),(1310,1085492868750647503),(1312,13872496542762075086873),(1313,13208332681418425950255),(1314,139104060145781),(1315,15167873163),(1317,15167774859),(1318,11806461178466844139537),(1319,927803650880184337),(1320,139104396001450),(1323,102816149790862),(1326,139104597450972),(1328,34154552728568326877552662),(1331,139104060407989),(1332,103915594293390),(1336,1080977169931051089),(1338,1080943079768596527),(1340,1085494518957596873),(1341,3449191),(1342,1026942225639637192),(1343,74962293209726508034818248),(1344,851282596235452572),(1345,1121521666642092236),(1347,9298280542513307254996),(1348,13872496542762007986201),(1350,31435871654542306642878486),(1353,1139547609687875765),(1355,1085492869623087313),(1357,1094477526070509718),(1358,1094477526070542490),(1359,129755929501835),(1360,132505111208081),(1362,3579060207452397428761),(1363,8929070911221921120426),(1365,12618009843415447429145),(1366,1585320401323089945),(1367,1540278906014359574),(1368,1585333595798208599),(1369,1116992773347090489),(1372,18112759891526742782501742838389424141),(1373,3579064714899308666909),(1374,436897544447172630),(1375,1288077324264357913),(1376,1094498968359362743),(1378,134156727935186),(1380,36574175471422335386845231),(1383,188572754444368),(1384,3579064714900986707990),(1385,72846488431799447537066040),(1386,1026944424662892697),(1387,134702725243050),(1389,3579064710499651502097),(1391,1099011914909311159),(1392,12988012083498749386766),(1393,101167352135815),(1394,9298240001317547622554),(1398,3579064711052628934726),(1399,12359710381037968343054),(1403,13208413754460270772294),(1404,1035929081647349934),(1406,4169450606599229603919),(1407,1288077325875011610),(1408,35364769950886800243834932),(1411,1121529913046130869),(1412,7896134317234737184967),(1413,8966162581944348033224),(1415,1040455772629491847),(1416,74962256293719262832951494),(1418,1139547611231781084),(1419,29319845718421472788291606),(1420,103366643654795),(1421,1117015867252736089),(1422,1441218405574606873),(1423,131957033582792),(1424,102816284008602),(1426,4169319985712931749905),(1427,1288077324264382489),(1428,1094475876803010707),(1429,8597223194669492920498),(1432,3247018815222519644185),(1436,9298253519815964197066),(1438,1121529912375042229),(1439,134702725243034),(1440,792729753094414482),(1441,1139543212044173516),(1443,103674724075314193145274424),(1444,4169432579004432842800),(1445,139104395952309),(1446,544757697290793403921059741836),(1447,129757540491469),(1448,129757540491470),(1450,133606166577322),(1451,139102986281117),(1452,3210026235790281293849),(1455,9335137996365880893652),(1458,1139536064882999453),(1460,4464548965583463874585),(1467,76171477315283916290687186),(1468,133606502359242),(1472,1139544311555596466),(1473,1139547610761617589),(1476,127008761258150),(1477,1040432681274515591),(1478,623996742240588306150480822446),(1479,1135043461982617789),(1483,157240564899854),(1485,103366643826861),(1487,139104597278893),(1488,1288077325875011598),(1489,235851754438736),(1490,1094478076094898330),(1491,1121529911972421813),(1493,1121529913046376658),(1495,1139543212178481356),(1496,109962371137673),(1497,1094477525197996179),(1499,1099011913835520147),(1504,1026944424931295389),(1506,102816485294234),(1510,103366643802266),(1511,133606166700245),(1512,1085463729074946190),(1513,119311374639250),(1514,8486322025257252274310),(1516,124258639757450),(1518,8117414157133615882380),(1520,1121529913046163637),(1521,103366643761299),(1523,157232243384334),(1526,1661885444017373222),(1527,571996609764109550677930729494),(1529,1135011021960126620),(1530,98416425255046),(1531,8966135548799832473746),(1536,9335151502765642449052),(1538,8597191663976556691608),(1541,127008760782983),(1542,9335169526511208620205),(1544,1121528813870399654),(1548,62266542610596735996182554),(1549,927828388952268815),(1550,927828394320977935),(1551,12322888959833724805134),(1552,13577312602188029632529),(1553,12617969311018801094687),(1554,1585329197751664719),(1555,132506319167658),(1558,125356809289900),(1559,1026919682899566764),(1560,846779545692659851),(1562,846779546095444141),(1563,98967590518814),(1564,75263159357832243644145800),(1565,12081004608),(1567,824256600088977543),(1570,4464634536726975152184),(1571,102816283992218),(1572,8966158068998334627974),(1573,133606166544550),(1574,1035945567341568064),(1575,133606233923750),(1577,102816753819818),(1579,76473487157030168680571050),(1580,121510397894802),(1581,9003105604190109843602),(1583,65289410570967669760229511),(1584,968374537145409671),(1585,139103389049005),(1586,139103388950701),(1587,842269349196808334),(1589,1117025214175510701),(1590,8892375604000980631728),(1591,36574175471427282584936465),(1592,123157785837661),(1594,139104396050608),(1595,9298276039463032750258),(1596,846779544618786955),(1597,1139547611231781052),(1600,1017926778034184330),(1601,138553498763357),(1603,123709286932626),(1604,1040445325188653191),(1605,1040455770549117063),(1606,15839346731),(1608,1026944424327389329),(1609,96768768532615),(1611,9335115476167445512380),(1612,132506319184045),(1614,134702725243019),(1616,1585329197751697487),(1617,1013431425616298014),(1618,13577348635934797389872),(1619,111225640025577860217970735),(1621,134705611301043),(1623,1121528814205984944),(1624,9335174030106943537182),(1625,139104597450940),(1627,1139544860908757149),(1628,133606166700233),(1631,1080981022584717456),(1632,7896161342680993431751),(1635,626464157735231702525732356240),(1636,846779546430816403),(1637,1121522216330772632),(1638,6936818041062713122950),(1639,134702725243055),(1640,139102986543292),(1642,65288783476248604570755208),(1644,128106460790951),(1648,114912791191690),(1649,851281496925184150),(1652,1876174),(1653,16175112368),(1654,1135033563759697991),(1655,1117024664487215270),(1656,1135043460975173737),(1657,1099011914909589718),(1659,8966180596340978229422),(1660,1103480874954039442),(1662,1121523863249158325),(1663,8265069165717538734161),(1664,1135039062660710570),(1666,136351522848888),(1667,103366643810479),(1668,711654513434615946),(1671,76171477315281164759933111),(1674,1139541010403442861),(1675,15235186860),(1676,1026923531660058796),(1678,1089984369185923153),(1679,9187451429043555442858),(1682,133056746537130),(1683,1085463728873529489),(1684,112713499254954),(1685,108202661326189092844003375),(1686,842269348726972551),(1687,1094478076094898346),(1689,1094477526137757831),(1691,68915671629080378624761991),(1692,9334903784443359772702),(1693,101167351849095),(1697,828762948696760467),(1698,846779546565165203),(1699,124256693625002),(1700,1135039062660751530),(1703,1040432681274720431),(1705,1022419932166848682),(1706,1121521114201645228),(1714,1139547611231748280),(1718,123157383315552),(1719,544755279439118145865691332752),(1720,102265050619931),(1721,963872585443115031),(1725,12322780866295170981919),(1726,11437373169657520111647),(1728,1094478076094898349),(1730,1441214007528095791),(1734,968367938397724810),(1736,134702725259445),(1738,2398328957001978265617),(1739,16711983320),(1740,837769598330101899),(1741,594274089419844137426158207116),(1744,1099011913835569335),(1745,136351187296376),(1746,136351858401432),(1747,13577893641308697395248),(1754,932341891634380939),(1756,1288072927291629594),(1757,932345739992227975),(1759,1121530462734844057),(1760,8892380109249002995888),(1761,8892393618398617657520),(1762,8892294512816187367510),(1764,132505044361386),(1765,1094498968627724434),(1766,134705476690092),(1767,96768768655375),(1769,117570471175457090184601610),(1772,97025631923314147166126128),(1776,57128423450335020332531856),(1777,8892393618399490113712),(1782,5132066197918555916760076021604497),(1783,851282596235403420),(1784,1139547611231649980),(1785,36574175471427284128694297),(1786,117658415185998),(1791,1855518784631537712),(1792,1139547611231740086),(1794,139104395854000),(1797,9187442420744721891414),(1798,8892294512816187121750),(1800,139104060121269),(1801,9335137998564903846064),(1804,1139544311555612853),(1805,1139544311891157173),(1807,1094504467326804141),(1811,75264635291046463315312792),(1813,1441218405574606903),(1823,130307430187179),(1824,119311374639259),(1829,788225053955334286),(1837,1121529912039489715),(1839,102816149520430),(1840,1121528813870096557),(1841,842269349196734606),(1845,132506319282349),(1846,1288072927291629590),(1848,1139547609419391129),(1849,9335174031210079502548),(1851,125356876398763),(1856,1860125195172528142),(1860,6936818046012461826194),(1863,1139524517728985244),(1873,68915671624574030218207382),(1876,1139547061072363632),(1878,129756265144459),(1885,1139540460647669941),(1886,15369461943),(1887,34155733486838174628380719)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2084689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x308c4d284e9109d 0x277a1d7c4b9063a 0x308c42789a50392 0x14ec32784a90bd2) (w 0xebc3b881e10a12 0x1edc43a887b1042 0x221428b88830a36 0x17d43f043af8a32)) (q (w 0x21ec284864f07d7 0x372a255ca3b0a32 0x2e9431985910306 0x2c9c3ca835b1a5e) (w 0x12e424a86df124a 0xebc15e84ab0ee2 0x22144408a3b02f6 0x146c3db88751072))) (q (q (w 0xebe28c85171106 0x12ae25c81090929 0x1f408780af075d 0x1f60f6851910fe) (w 0x2214440812502f5 0x2084057c1051072 0x1af2087cc23092a 0xfac31843af949e)) (q (w 0x20e44428a3b075e 0x146436f86b51102 0x146c3db8875021e 0x43e28c874f0a2e) (w 0x4840aa86bd00d1 0xaf446b8ea30d5a 0x2bc51d8881037e 0x145c0aac87510f6)))) (q (q (q (w 0x1edc0ee879502ee 0x1464427829d0a36 0x72447887ec87d7 0xfac44241c99042) (w 0x213c14e81c91072 0x12a429d81dd0f2a 0x146c3db8875021e 0x43e28c874f0a2e)) (q (w 0xdb435e830f00d1 0x235c75186ad0242 0x220426081bf057a 0x141c3ca8177015e) (w 0x1edc43a887b110a 0x1a628c85170a36 0x1a40e484fb0f29 0x145c41c8875053a))) (q (q (w 0x213c28c851b0f6e 0x1a608785190e9e 0x30a057c5191109 0x368415e84c10a8a) (w 0x1e54427829d0392 0x1edc43d80af0a0e 0x2204230874f0a36 0x21fc0f6807d00d2)) (q (w 0x20e428c851710ea 0x20e2034c5190ee2 0xd6c66840c38a32 0x221428c887b15aa) (w 0x43e28c81dd0a76 0x213c14e81550391 0x18cc2d58ad50a76 0x6fc46b86ad075e))))) (q (q (q (q (w 0x5dc4428a3b02f6 0x1a4061810f0f2a 0x21fc43d87711102 0x145c28d87b710ea) (w 0x146403e874f03da 0x1504485887c80d3 0x30e6d08ac10bd2 0xc742f282ad029d)) (q (w 0x220406188210876 0x2cc4336846111ea 0x12e40a38177164e 0x10ea061c8391106) (w 0x11b40db817104e6 0x16ac00480770202 0x55c2fa85f30b42 0x28ec31886331632))) (q (q (w 0x2214440850706b6 0x220c28d87b710ea 0x30c3ca85190a2e 0x51c25c81091072) (w 0x21d443f807d00d2 0x145c441851b0f6e 0x5e400740698a32 0x2f64166805f14d2)) (q (w 0x91428c854116aa 0x1f611d8e4a80ef 0x27b4061c64f1505 0x146443d88850bda) (w 0x43e28c888100d2 0x24941b4895d157d 0x30c4e441558d6a 0x146443d88850bda)))) (q (q (q (w 0x5ee28c888100d2 0x2212061c0c30c41 0x5ec30d851900ae 0x7e2087c10f00d2) (w 0x17920bdc2bd1a86 0x7120e4c2eb05ba 0x16844ed41c5811a 0x9ce22485d483db)) (q (w 0xb364b8822b1991 0x28821d7c51b0025 0x2b542848cd50352 0xb5456a43eb80e6) (w 0x9c06642d58a62 0x383406a443b82ce 0xb9c19a44ad911e 0xd5c3f244e98c32))) (q (q (w 0x76c16a81b501f6 0x222c56a80730a62 0x26d447881c085ab 0x35403d828910a2) (w 0x5c41158039019a 0x137456a807305aa 0x1ee441d81db0a6e 0x1ab449d42d59116)) (q (w 0xa1446b880910a2 0xb401380c5037e 0x59c0dc830f020a 0x324444780fd02de) (w 0x222c0ed853b08ae 0x14cc21d40c58072 0xe406281a9034a 0x76c0b886a30456)))))) (q (q (q (q (q (w 0xb7c01240c58f72 0x3541a28343035e 0x1c41f587e48353 0x2f04299803d0352) (w 0x6a6351888b03b6 0x6cc29d80fd1921 0xb5406286a30352 0x222c28d883b03b6)) (q (w 0x47c04481d0818b 0x6041d7809b0e46 0xb4696408983b6 0x8ac666411f9076) (w 0x47e41d86a3023e 0x13a419186311129 0xe40b381651442 0x1f9407d811f059a))) (q (q (w 0x76c44587231cc6 0x314009883b0d46 0x9441138678823f 0x26d41b6836905f6) (w 0x1f941648c3910a2 0x6bc2028071016a 0x3dc4bf86ad0366 0x8ac0a2866d11ae)) (q (w 0x222408280270386 0x76c0ca88230fc6 0x20ec35180890f72 0x19e20d4c11f00f6) (w 0xda43098251045a 0x1bb435a88f506da 0x224c428852b0dea 0xb2461c84a9061e)))) (q (q (q (w 0x2d43f2816702ca 0x6bc279840500e2 0x6543f188890366 0x1a8c062888703b6) (w 0x2d60d4811f1076 0x31411580990a45 0x47c41d86a30112 0x108421584ac8353)) (q (w 0x354341888e835f 0x1bd400e82890526 0x202443a81af0a5a 0x222401c80970132) (w 0x1ec44588650fc6 0x6bc63c8970835f 0x1c40da84f310a2 0x3f407b80fb0fca))) (q (q (w 0x1ee408f81a9016a 0x31444386a30112 0x40a044c83b03b6 0xb8c67e40b58916) (w 0x225435b8796818b 0x188a07bc4f309f2 0x2f8208fc61d075a 0x387a0d4c83b0a82)) (q (w 0x6be0d487e504d6 0x4a446885ef0f59 0x20ec2a0823f0d16 0x7460d487e51116) (w 0x8e45a0826713c1 0x1f940e8870907e2 0x20ec44581a9035e 0x24ec04688e48353))))) (q (q (q (q (w 0x24ec42841af8526 0x10ac29786f50d6a 0x21d444380131636 0x74640485210a36) (w 0x21a0edc0ed08d9 0xdda043c2b702f2 0x4c58d8773023a 0x224c4328889110e)) (q (w 0x1a8c1a242279012 0x70411a879702e2 0x1a404681af17ce 0x24ec35688d7044e) (w 0x16ec0e887b910a2 0x26d4404883b0352 0x99c68340698352 0x27843f281a984d6))) (q (q (w 0x15040438069048a 0x351c10a40699076 0x20ec04387e50472 0x167444a41af80d2) (w 0x91413183411956 0xd5444a41d19076 0x20ec12282b70682 0x89c0e887e4844f)) (q (w 0x91410a8069035e 0x106a0d7c0691076 0x4c3b988510526 0x7463dc808d021e) (w 0x3afc48380f71125 0x1dcc428842b062e 0x146c43a88870026 0x20ec0e888090a42)))) (q (q (q (w 0x202441182110b76 0x1f2c4e440f79122 0x89e28c887483a3 0xa5c0e081751ba5) (w 0x208c43287e30f72 0x1e5c1a7863f075e 0x1a443b989bd0112 0x278c18b83150622)) (q (w 0x2144149865704f6 0x8442aa87e31112 0x22607b88091046 0x1a4c11983bf006d) (w 0x1a4432a84390806 0x221a01bc29504f6 0x10bc21c88750a32 0x214432b89e3008e))) (q (q (w 0x21943f188890f72 0x9ec34889bd0caa 0x8440448751052a 0x11e07b88091046) (w 0x11d401b865101fd 0x14b400b83bf0292 0xfbc20185130d26 0x222428d88870872)) (q (w 0x1a444b9865510ca 0x1d4414a827b1206 0x2ae200bc8090422 0x2c411983bf08ea) (w 0x144c34985c50a5a 0x195421c83ef0806 0x240c38b869112e6 0x24a201bc29504f6))))))) (q (q (q (q (q (q (w 0x22242e283f304b2 0x9ec48187170fc6 0x2cc058822f0422 0xa5413d86910caa) (w 0x10bc11340b18422 0xb2c01b88870162 0x11c00b82fb05fa 0xa5413d868d12fe)) (q (w 0x84407b80890ea2 0x208c43287e31112 0x1a444840179012 0x14b200bc017111a) (w 0x31ec35440378872 0x2242023c25b04ce 0x37b200bc017035e 0x39c431085f90642))) (q (q (w 0x86c0e5406983c2 0xd5456b862e8113 0x3de1228a508163 0x1b0a07fc22d0af1) (w 0x52664b8683054e 0x1744144856f11f5 0x26d40a481758baa 0x222c3f285fb1126)) (q (w 0x18cc24485e910a2 0x5c44785a50c5e 0x6be27c852c8293 0x20ec3f283550291) (w 0x89e2d28e108293 0x8b60a182b718b5 0x32cc2fa8dc51a0d 0x5c447883b1122)))) (q (q (q (w 0x8bc1aa87e4845f 0x25dc526422f9076 0x1a0c54b8751110e 0x18cc0ba84f30842) (w 0x8bc0a442339116 0x224c4da82328293 0x31ec2f485f31012 0xd642d989330786)) (q (w 0x5c44788230292 0x5e428883b1122 0x22520a4c47d03b5 0x9141a04017802e) (w 0x26f45d087b083b7 0x1fc207422f8d3e 0x96625a852e8467 0xda214bc54117b1))) (q (q (w 0xc6441a42c991b6 0xc6449d42cb9092 0xb36417885d1186 0x6216ac5b307bd) (w 0x14744484019975e 0x230c21588810966 0xf84123859e8643 0xd3e4e3836a8647)) (q (w 0x6da1d6cacf0929 0xc9c48443bf8902 0x22041798ae087d7 0xbcc22a847685e7) (w 0x14fc00e86d30dea 0x21bc3f9884704e2 0x1494440808d1152 0x27aa179c85d118a))))) (q (q (q (q (w 0x24944f281c109de 0x22f465086f50dd6 0xbce440808d05e6 0x20bc6a2818b0689) (w 0x66423980f51326 0x4028804909e2 0x1a1432c8237008a 0x93c114863f03f6)) (q (w 0xdac1b6834b069a 0x235c37386670d5a 0x2f9c00e827b0cd6 0x22a443787f3108e) (w 0x5dc0dd853f046a 0x23408740018f46 0x2f9c49f8000808b 0x1e8c27988bd008a))) (q (q (w 0x7b2000c8c50a0e 0x2c942e2804587ae 0x5dc423829d1a3a 0x1fc5f3866f141e) (w 0xd92024c75b1102 0x230a000c1770002 0x1774187831900d2 0x14c442382450092)) (q (w 0x22ac4c78629117a 0x235c35685190a66 0x1e8c18f882f0fda 0x146c3e288c50a0e) (w 0x2024c5171122 0x1dfa000c08d0526 0x9142ee8049062e 0x235c3568001102a)))) (q (q (q (w 0x211c18f882f0fda 0x224428d87c51102 0x22f428387a30a2e 0x14cc455898f0c52) (w 0x642e88c50a32 0x1263188ad7154d 0x8d4024834b1b09 0x235c34786ad04f2)) (q (w 0xc7c00088470cde 0x1464440808d118a 0x217429f851b0f8a 0xc7c5d0882e80a3) (w 0x145c44888c510ba 0x1f1428c8881011a 0x2d2c40b40698a36 0x1a402888bd0b4a))) (q (q (w 0x23140008a3b1156 0xd541064051908e 0x2054122804906b6 0x28ec42e831f00a2) (w 0x211c28c851b0002 0x28ec4074001918a 0x18c2024c8c5108e 0x914024835515ae)) (q (w 0xfaa028c8c5108e 0x22043bf85e90856 0x14841d786311636 0x2a4c45e88c30a3e) (w 0x231442383551696 0x1f140288001113e 0x6041a240698092 0x16946d340f586b6)))))) (q (q (q (q (q (w 0x13820ccc8c50b42 0x2204000806900a2 0x444f88bd0856 0x23145a5804883db) (w 0x15dc319404983da 0x1c84296819909f2 0x14fc46288470dea 0x444f8051002a)) (q (w 0x138444040498092 0x1a4024801d011a 0x1fcc02880150a7e 0x217400088a910de) (w 0x1262868d06803b 0x12400a853f10b9 0x14646288470512 0x14b43778a0f0331))) (q (q (w 0x742798001113e 0x138413a406980a2 0x67c0f6c8810333 0x23142d085a5117a) (w 0x742798001113e 0x1384179419f802a 0x13cc000889f03f7 0x1dfa106c01d002a)) (q (w 0x376419382cd049a 0x444f88c5093e 0x7b2114c8c300a2 0x227c11481ed8856) (w 0x211c12480150002 0x8a470988bc8453 0x2e0c3178e1105c2 0x1de44628049033e)))) (q (q (q (w 0x21744558847047e 0x8a61aa880e833f 0x211c462823f033e 0x23142858846833f) (w 0x25cc190852a846f 0x7b445e424d8d66 0x444f84211c0a 0x7b642388c50092)) (q (w 0x171c12b82310cf1 0x65436188bd0b8a 0xdb4287838905a2 0x283c1fb848906d6) (w 0x1bbc2cd862f0d6a 0x7b429680690dea 0x22a43f988c5046e 0x13cc000889f1156))) (q (q (w 0x6560cf8051003a 0x23140cf80690161 0x1240cc419f908e 0x67c2158881108e) (w 0x2314000889f032a 0x1240f488bc8093 0x2314423819506aa 0x20ba024c85d1156)) (q (w 0x61c18c81f315c6 0x1a0c1a188c302ea 0x122417382e10bf6 0x18bc15387790bd2) (w 0x2174024801d1156 0x211c12488c50b4a 0x6561aa877882eb 0x65410681750f89))))) (q (q (q (q (w 0x5d646288ab108e 0x5d452880b11a2d 0x5d646285a5108e 0x1d6c00c83d70649) (w 0xa941f686a50dc2 0x2314423817506b2 0x13cc000889f1156 0x5d600a8049003a)) (q (w 0x143c07a81fb0f89 0x18bc2cd848907ee 0x211c1ac823f0b5a 0x13cc000889f118a) (w 0x5d41548015003a 0x93432540f58092 0x16d441741758d66 0x227c0ba836d0632))) (q (q (w 0x14400e84f30002 0x5d607a88c310ba 0x22f42d280b10c01 0x3d412288c502ea) (w 0x211c2638229108e 0x109c4074175918a 0x22043ad809d1cc6 0x9144628ca1006e)) (q (w 0x12a40ba884701ea 0xdac359897313ae 0x444f885d00a2 0x13a01bc01d09e6) (w 0xdc45e80f70b4a 0x1acc4b9852d0842 0x227c462884706d6 0x14400e84f30002)))) (q (q (q (w 0xde0ba80f510ba 0x169415080b1101d 0x13e4238245118a 0x150c34480890dd1) (w 0x9142cc89db0e4e 0x203c218842680a3 0x16b4034842b1102 0x2f8c02788bd00a2)) (q (w 0x5d401b834b179a 0x231442380f5048a 0x12400e8001113e 0x5a41e88a7c8003) (w 0x2e40b4401d82ca 0x17c20b403782d6 0x13e1248c308093 0x4a028c5210d11))) (q (q (w 0x82c5d040698a32 0x233421940b18232 0x3d657e87ba8173 0x207bc2a10e69) (w 0xf1c3aa4175857a 0x66650b819c832b 0x1dea0cfce6b0015 0x1f04446889b01b6)) (q (w 0x1d7c592888483d3 0x3d43e141ed9182 0x29c467f889c81eb 0x4c28e813c83f7) (w 0x9245238ae4827b 0x1c03680428417 0x28241978cca80db 0x8a61228598841b)))))))) (q (q (q (q (q (q (q (w 0x1f1a118c51d00cd 0x147c6fa4237837e 0x95e16e8428849b 0x104213ac2b30851) (w 0x28843bc427b885e 0xcbc26e8622854b 0xb3608684968553 0xbc54d42d1896a)) (q (w 0xa414c42f38062 0xa9468b89ca8053 0xb8c15e8a9d04ba 0xa9674086ac8533) (w 0xa96152836910c1 0xc7e69781d303e5 0xaf418482991749 0xc861008c568533))) (q (q (w 0xc9635788f5067d 0xc1a19fc2a30bad 0x19d4336436582ea 0xa74508898287a3) (w 0x186030831e87d7 0x3fa18fc5511c7d 0xb5c23c85eb0e4a 0xda41b6814b04a2)) (q (w 0x94649d801481ff 0x33ca16bc5ed0bc1 0x153424643ed8462 0xfce004857e87df) (w 0x2e20d4c1a90451 0x146409e40b999d6 0x100e2a78a7e827b 0x11a202c37d0d35)))) (q (q (q (w 0x6241ec404784c6 0xf6621783ea8313 0x14521bbc4bf06ed 0x148409e406780ce) (w 0xe161c28404827b 0x5821f5c32d13f9 0x27c0c44161888a 0x11e406b82ae8313)) (q (w 0x29040a582f9059e 0x198c25c810d063a 0x269439486df0d42 0xabe5a3849481af) (w 0x101610885710c71 0x345a207c4b31889 0x70a20bc35906aa 0x105c318441b8846))) (q (q (w 0x12c00d86948847 0x2bfc6be86cf069a 0x249435083691742 0x11ac145401b8d6a) (w 0xd361448dce8097 0x1ec04684fd0029 0x83c674800e884f 0xe443238c1e841f)) (q (w 0x10c60318ce08853 0x204c1118543033d 0x80c100884b06ca 0x2e458a419f9cc2) (w 0x67c1ac82c71392 0x9ac73082630402 0x80c48f859a833f 0x9ac13185d504ba))))) (q (q (q (q (w 0x179404881148447 0x1064111847b086a 0x174c30a85d50a6e 0xa0410b826b04c6) (w 0x98c0cf825d17a2 0x2ca434180a88123 0x85c31085ef086e 0x18842f78dc312ae)) (q (w 0x2f4414082030122 0x9ac0cf85d504ba 0x9741358d2504c6 0x1b2c42540919cc2) (w 0x324425411586fe 0x45422d804303c6 0x17541c1837f0406 0x1c02485d30c2e))) (q (q (w 0x42cd85d519c2 0x98c048832f04d2 0x39aa08ac25d04d6 0x18c08a8a9d0a86) (w 0x398412e859b19c2 0x105413582630baa 0x98c2ea825d0b36 0x9643bd411584d6)) (q (w 0x1e5a0cfc3911136 0x10340cf8887035e 0x1ab435989e512e6 0x214425a8aec833f) (w 0xda4429876d0c7a 0x10c28f81d5033e 0x1024670845b000e 0x10841eb838306fe)))) (q (q (q (w 0x48c297419f8092 0xda402641af8922 0x228c0d786f50d6a 0x67c00c824d0842) (w 0xc3c134834b0406 0x2f4400a81150706 0x166c13185d50092 0x244197825d04d6)) (q (w 0x6608a851b1cc2 0x2463dd85a30f8d 0x1f0c58a85b31961 0x2463dd8ca10122) (w 0x15bc3d980f31ac9 0xd2c65887c30cba 0x2c546f885a104d6 0x1bbc50786f50d6a))) (q (q (w 0x15c412987c081e7 0x1f0c3e387b701ea 0xd2c58e87b281eb 0x169407a41158c66) (w 0x1f1c25f81150b42 0x24437a86b501e6 0x1eec3c284f90f6e 0x145c28e82310f92)) (q (w 0x1cd2048c51f0ec6 0x99c6a480f38c76 0x292c4f082830742 0x1c3c47f81f5048e) (w 0x11ac25184670bc6 0x33a41188ac50a82 0x326410740f58a3a 0xa5c6cc8c76822b)))))) (q (q (q (q (q (w 0x12c411d81a918ca 0x67e2a08115041e 0x17540d7cce10b35 0x16a411d89590542) (w 0x7d62dc873883ab 0x88e5258d490505 0x169c0ce80250ba9 0x16a4107424d87f2)) (q (w 0x291c1a242538e72 0xc42ae42c797b2 0xae09684a70056 0x6e2096c2250cfd) (w 0xe860c9818d00aa 0x10ce3b583271091 0x10d61ac8d150c65 0x26dc1848013066d))) (q (q (w 0x10ee11d8296886f 0x1116107823b0429 0x101e20383fb0b2d 0x33a41058e7717b1) (w 0x70222ac51d1096 0x291c0c9445b9ae2 0x8ec1118bd888e7 0x33a412682528447)) (q (w 0x2a2129c4550a3a 0x1e3222ac009001a 0xb2c40d447582ee 0x44438f872e8597) (w 0x44628b884518e2 0x83a23bc24d1685 0x11e628e87390b5a 0x16ac319825d041d)))) (q (q (q (w 0x94c118847907f2 0x306c40042538a3a 0x216a23cc81d0eda 0x216442f876d1be6) (w 0x31ba244c853109e 0x1d8c3e1873f063a 0x1eec3e087af0f8e 0x62c194812c8917)) (q (w 0x4040f381b8825b 0x1d7c56d843e8203 0x147c46088bb07b6 0x33fc11941e78a2e) (w 0x1eec43b889d0ea6 0x79c254802a8467 0xf8c1c181010466 0x1b84049815707ae))) (q (q (w 0x4b4144829f04ca 0x145c28e81d5186a 0xb042ef8d170a9a 0x8c42ed84230a3e) (w 0xae15e825302e2 0x1ab41ed88d71b71 0x1474339848906da 0x55e28f85170f92)) (q (w 0x33841f1837d14fe 0xa2413386e100c6 0x79e1a281710a3a 0x1f240ab82d308f1) (w 0x31ac339851f0a3a 0xac009801503ce 0xab468b854d0a2e 0x94c2ed8423057a))))) (q (q (q (q (w 0x15041a281710462 0x1344080402b84a6 0xf8c1be83830b7a 0x1504370812d00c6) (w 0x30d41e1829f04ca 0xb0468b85170a3a 0x94c2ed851f057a 0x4b601583450462)) (q (w 0xfec3538aa10201 0x133469483f5163e 0x188430f8743098a 0x40628b851f0666) (w 0x1542cd83fb07c5 0x1504080405584da 0xaf41608d170a9a 0x4b428b80130056))) (q (q (w 0x8fc11882530bb6 0x1222015c2531a2e 0xf7c33981ab072a 0x247c2ea8b1e8203) (w 0x188430f84c5099a 0xccc04881170202 0x28542228013002a 0x2fcc1358c830a82)) (q (w 0x108c015834b06ae 0x145c28e85db057a 0x94c68b854d0462 0x29c408988848057) (w 0x111400f8015183a 0xc240f18091022e 0x181c253861909a2 0xdf41c185e50752)))) (q (q (q (w 0xf8c684846b0baa 0xf5c03181f719c2 0x98c1358a150652 0xd0402a834b06ae) (w 0x147c28e823f0a82 0x5c411884350a2e 0x94c68b802b188e 0xae2a08444803f)) (q (w 0x4066f8826b1629 0x99c13186331095 0x145c28e80130056 0x7c1298d170462) (w 0x44e00f884a8057 0x17a416a81111071 0x16b4319862d04c6 0x8c4080851d16ae))) (q (q (w 0x345c08086730a82 0x7c015811304a6 0x7c28b883d0462 0x15044ab8af88057) (w 0x4cc2d6863304c6 0x36945cf85db0612 0x44642582310202 0x3c40af815b0d01)) (q (w 0x255c02481f10152 0x3184186826314d2 0x17640c686330612 0x24545ab85ad0bb6) (w 0x4c0978113173e 0x345c00f802b0222 0x8c428b851f0a3a 0x794517401f84a6))))))) (q (q (q (q (q (q (w 0x3c618e8df28057 0x20f2088c5171145 0x17d431d85e30846 0x145c00f82310222) (w 0x18ec177865a8223 0x231a089c01f0462 0x212a08bc5f10bea 0x50c145412d999e)) (q (w 0xb8c1748196825f 0x18ec31885e50267 0x212c0abc01f0462 0x4b62fa812c82b7) (w 0x145c009801f02b6 0x4c667801e82b7 0x4cc145415f8a2e 0xadc0af85e508d6))) (q (q (w 0x4ce00f851f02b6 0xa2c17182e902d5 0x179424d84a508d6 0x56e00f851f056e) (w 0x57e24d84a502d5 0x7240b5c6311095 0x5aa0c6c01f0462 0x8c40c6815f05d2)) (q (w 0x5aa0c6c15b003e 0x56c0c6816b85c6 0x31c096801f0462 0x145c009801f0266) (w 0x594250816e818f 0x126c252816c8267 0x4cc17682df0bca 0xba41454133803e)))) (q (q (q (w 0x17940adc46b032e 0x7c0ab884b056e 0x147c28b80c703ca 0x5a4267804082cb) (w 0x2b5c1458d8d0012 0xbb4170851f193a 0x4b40b2418d85d6 0x59628b8013003e)) (q (w 0x55c2f2804b1095 0x59417382e305b6 0x7c28f80c703ca 0xb8c097404b8a2e) (w 0x56a063c2b705ce 0x147c00f80c7056e 0x4bc0c685e4825f 0x147c15b80c70266))) (q (q (w 0x145c0f2884b003e 0x17d40ab40c78a3e 0x145c28f81e5018e 0x91c0ff40c7803e) (w 0x57c01b80390506 0xba424d84a508d6 0x18ec31885e505c6 0x145c009801f0462)) (q (w 0x212a01bc0c70096 0x4c07a8215048a 0xde28b80370096 0x12e00f846b176d) (w 0x7c009812d006d 0x2345cb40378a2e 0x16c41a580150686 0x1bd435a892506d2))))) (q (q (q (q (w 0x2f415b852b10c2 0x44400f884b07b6 0x320c01b86730122 0x2da442440918a2e) (w 0x31c41a5876b106a 0x2442fa863106aa 0x145c088801f0462 0xb8c3104037806e)) (q (w 0xadc5d3828b0936 0x17c4089804b1096 0xde28f801f006e 0x12e45d82111065) (w 0x1a3c13e820902c6 0x1f2404681c10cde 0x8d412281ff002a 0xd0c1a081710306))) (q (q (w 0x212c1ed8353139e 0x24601b851f003e 0x242063c5f5196d 0xdc063884b056e) (w 0x6ca01bc231003e 0x19dc0a940918742 0x85c00a804d0f92 0x1474070870b046a)) (q (w 0x147c28b82050402 0x18c41868209061e 0x129418482e705c6 0x8c400f80370566) (w 0xc24173816a818f 0x7c11882b3094a 0x212a063c0c7006e 0xb8c31880c70516)))) (q (q (q (w 0x1294235830905ce 0xdc00f82b30462 0x3a2442540c78a3e 0x179417385f50aca) (w 0xdc15980c70392 0xc7c2cf401f803e 0x2d4429d40378b2e 0x3d622f846c818f)) (q (w 0x2c5a088c2c510fd 0x386c7004113821a 0x345a096c0c5163e 0x4be16b896705b6) (w 0xa3a099c9f30931 0x54e1c084df1ce2 0x18ac708828f0001 0x56e541862282af))) (q (q (w 0x212c2f6854107d9 0x3240a9415f8002 0x285463d41538d8e 0x41467141638b5a) (w 0x2aec55e8c011036 0xcc4254848302cb 0x1e3c0b181731ce2 0x36c3b5815316ca)) (q (w 0x1464290883d0f62 0x57c42183911072 0x17b4420801f1076 0x1e3a0afc0011096) (w 0x2d94254848302ca 0x1dac0a98e710662 0x148441e87b101b6 0x210400f883b0a32)))))) (q (q (q (q (q (w 0x54e000884b0bda 0xd2c14489d71069 0x20f458f8c010172 0x137c26e8d6516ca) (w 0x39c419884a90906 0xfb42a0884109e6 0x2e6000884b0bda 0x32cc089842b1089)) (q (w 0x389c6aa82e31036 0x7c41d84f3107a 0x442585ed07da 0x2e43b581531072) (w 0x6c38285588227 0xc3c40d856f106a 0x1ec41f589ed0f1e 0x4e429885070186))) (q (q (w 0x7c41d81130a36 0x210c29e8841106e 0x212c2f683ed0a82 0x21040b1828f0002) (w 0x6e0af80011096 0x1ec46be819b045d 0x4c1d782110a32 0x2a0440d8215002a)) (q (w 0x744187832f03d6 0x210400f883b0172 0x1504421859507ee 0x17b41f6858f18f6) (w 0x2e6000884b0036 0x5dc0b986811831 0x19f43c783d30722 0x20e43d8884513da)))) (q (q (q (w 0x14d42988507131e 0x1464299851b0272 0x210c420801f1076 0xfb42c78c7b0a82) (w 0x6c000884b0bda 0xccc00c84d88187 0x15040b981eb0a1e 0x44e2f68e2705c6)) (q (w 0x120c28780c902ad 0x2e40618e270226 0x6c1fb858f18f6 0x210442585ed07da) (w 0x272200dc001003e 0x150401b40b9825e 0x17c4583868a8187 0x44e4bd86f08193))) (q (q (w 0x3141e785a50259 0x3166f88b150cb6 0x6c4ce8101051e 0x22d200dc0011096) (w 0xe7a096c87f1226 0x2122097cc251376 0x144440d41398036 0x9c46538af90e32)) (q (w 0x54e09c85710aaa 0xc64144864906cd 0x15c42aa881b042a 0x36d441c41578272) (w 0x126465283910512 0x1c0c46986dd0e2e 0x1f5408282090ab6 0x2b8c0778309060e))))) (q (q (q (q (w 0x16440a9801502ae 0x18c45c0834b0a7a 0x20ec0b985f50c76 0x16b42d08551003e) (w 0x20d409c857108c2 0x150431d8b8082a7 0x16b461681531086 0x18ec2f241538aa2)) (q (w 0x30b42fa884502a6 0x54e2d285ad0aa2 0x55e652895115ed 0x20afc29f186d) (w 0xcbc6df4163856e 0xa5460e891282cb 0x396c1a3813882d7 0x2e42c88d550292))) (q (q (w 0x18242d68e731392 0x205cc62b09fe 0x98c133818d98f6 0xadc1c98340832f) (w 0xd4221419b86aa 0x3084059827b0ade 0x10bc507865312f2 0x3e41454035853a)) (q (w 0x2ce06e816f1402 0x59a0d5c49d0001 0x1e3a0f1c16d05ca 0x141c11041e78a0e) (w 0x199408287b111ae 0x334069843d001a 0x13fc283851b00f6 0x14c429a85330a06)))) (q (q (q (w 0x81422d87b0840b 0x81646b851b0a0e 0x14f424e86250e71 0x8c62b7822f8ab2) (w 0x78c33282650021 0x1ec08280cd01a6 0x8ce0bb8be7037e 0x1e7c2b78391045d)) (q (w 0x1e544c7863700ce 0x146400083ef0466 0x140c27f85070a2e 0x146c29885350a66) (w 0x8be469820511ae 0x8bc44582330f2d 0x14cc27f85070a2e 0x8be46b85310a6a))) (q (q (w 0x19c22782310f81 0x140c27f85070c6e 0x1ee429885350a66 0x146c28c8ca30a2e) (w 0x814117800111a6 0x3746978a1a80cf 0x8040cb826304b6 0x8160e9828a832f)) (q (w 0x1e41d9825f0b35 0x141c28c80530d12 0x39c32240538a06 0x39e2f2800080f3) (w 0xb9c013814501d2 0x145c0f1832b05b6 0x8be28d85310a6a 0x1b84118c05f0d11))))))))) (q (q (q (q (q (q (q (q (w 0xa24117836d1876 0x14cc28c805301aa 0xc3c03386ad0a6a 0x1994195814480a7) (w 0x10f4003800d001e 0x14c06680d304ca 0x13fc28385170a36 0x14c429a85330a06)) (q (w 0x11b407340538702 0x3741768a0101f2 0x145c029806782de 0x14c429a84ff0a0e) (w 0x3361f788aa80a7 0x14e28b8053131e 0x34e101854f0555 0x2cc42280350e91))) (q (q (w 0xdb41b5830f0696 0x2f9c33788d70d5a 0x1d240cb82aa81ab 0x13fc06a807f0eb6) (w 0x263c14485310a6a 0x14c069851b0a0e 0x313206ac10f0a66 0x19a442e82038c6e)) (q (w 0x3543a5885b085e 0x14c0bb8517021e 0x216431e855881ab 0x29ec31b853d0ade) (w 0x19b43148b4316be 0x1d2c427807f17ce 0x140c27f85170a32 0x32ca117c98f0a66)))) (q (q (q (w 0xd2c0b780dd05da 0x1ab41b6836b061e 0x20e2119cbe711ae 0xc3c1a580b302ba) (w 0x235c356836d06d6 0x1a5c0f18105037e 0x8cc60e80150542 0x14640bb80d5045e)) (q (w 0x146c298853509fe 0x14c06982890a0e 0x2cc3c740d58a66 0xdb41b5830f0696) (w 0xef408281e282bb 0x40f3829b032e 0x14c429a84ff11ae 0x1cf429980d30a36))) (q (q (w 0x141c28c879500a6 0x65c356815c832f 0x14d427f80d50f22 0xa24283851b0a62) (w 0x37417480b281ab 0x11c19a40b382de 0x81416d8301186e 0x945f140479a72)) (q (w 0x34e402381e30cca 0x34c06a87b10166 0x14cc27f85070a36 0x11e02985310a6a) (w 0x78c50089ff0685 0x1ab450c40d382ce 0x324c17c80150fd2 0xab418081450f5e))))) (q (q (q (q (w 0x34c08281d3040a 0x34e4059830f0f66 0x145c3d8873f0166 0x14c298853509fe) (w 0x34e02385070a36 0x14c429a84ff00cd 0xd8a033c5170a0e 0xb9414282830476)) (q (w 0x32340ca40d59386 0x146c28c85330baa 0x37431280e681bb 0x307422d866f0d1e) (w 0x376283851b0a32 0x541418def01a9 0x38c006868901ba 0x141c28c82e50206))) (q (q (w 0x35f440d40d589fe 0x37618782090606 0x5441a8d950e91 0x19b44bf80dd050a) (w 0x3540b381050442 0x20ec033830f00f2 0x14c429a84ff0a2e 0x34c023850700a6)) (q (w 0x25e410183fc80f3 0x216c337842f10ba 0x1d2c427822f17ce 0x141c28b88570f22) (w 0x146c28c8015183a 0x16cc11383bc81ab 0x286453a87570baa 0x37600a830f06da)))) (q (q (q (w 0x5c400082990f19 0x7043cb81050232 0x1ab446b8be70386 0x5460e80d501ba) (w 0x146c29985170a32 0x14c40598a570a0e 0x146c28384ff0a6a 0x14c02380d300f2)) (q (w 0x1e6195820e808f 0xc0c03c86e10501 0x514054805d00ce 0x11541188665004e) (w 0x146402980470156 0x14d427f85070a2e 0x2112023c51b0a62 0x1fc337803516be))) (q (q (w 0x21044c740359306 0xf401a874880a7 0x20d4029817707a6 0x21043c788390f62) (w 0x14cc27f85070a32 0xd6023851b0a62 0xf64c785170199 0x14e0ff81fd0779)) (q (w 0xef41ac823f17c5 0xf41c0803b00a6 0x146c2838047006a 0xb9c0a480e680bb) (w 0xad40e981690686 0x14c02e835501f2 0x14c429a85070a2e 0xec1c0851b006a)))))) (q (q (q (q (q (w 0x72029c047007a 0x280468c82db028a 0x17610083550516 0x514033cd2f0001) (w 0x8f41ac80b5003a 0xec006805d077a 0x145c27f85030a6a 0xd401e83810a0e)) (q (w 0x49200ec51b008e 0xe0428383bd065e 0x56428d8035007a 0x27b419a4079808e) (w 0x8f400e80790642 0x14c006805d077a 0x140c27f85070a2e 0x146c01a85310a6a))) (q (q (w 0xf401d83d30702 0x154137401d808e 0x16b4368823f095e 0x1ec401ac3590a32) (w 0x41f781730a36 0xd40b9403b8a2e 0xf6000851707de 0x166a023c581131d)) (q (w 0x2be425e823b0d12 0x18bc19b85db0612 0x14e2a085ad18f6 0xf1c46b8dff1899) (w 0x109c00a845b0ff2 0x17c087895700da 0x2a0406c83d70d12 0x35c400e834b142a)))) (q (q (q (w 0x1504283803b007a 0xfbc0b985ad018e 0x14d429885330a2e 0x1daa02ac0010a32) (w 0x4740df813907a2 0x15431780530bd2 0x14cc28c85ad018e 0x5cc00e85310a6a)) (q (w 0x145c41d800107de 0x141c01d803d1ae2 0x1b401f403b8a36 0x1a2402f8587000e) (w 0x263c50a8a8101b2 0x16b4063854100a6 0x14cc28385190a36 0x145c1f781730a6a))) (q (q (w 0xc3c4e48673007a 0xec00e80010a62 0xe343f580fe8077 0x268c3098391189a) (w 0x1acc25c85471512 0x16c4128403d8e5e 0x66a01fc76d0efa 0x8b2029c0010bea)) (q (w 0x145c1aa80010bea 0x197c01e40558076 0x19b44de81390ed6 0x19cc3d88d710442) (w 0x2cc201ec83b023a 0x4e43b5805d8972 0x179423087b11ae2 0x17e2fa883b0566))))) (q (q (q (q (w 0xf602f803d1071 0x18dc01e80b90cf9 0x141c28b85190a36 0x15401d801d0a62) (w 0xc9c09c401d8002 0x17a454488488077 0xd2c42386311be2 0x23d400e803b06d2)) (q (w 0x2afc46b86ad0cda 0x20d46b885171076 0x1bfc57b403b8ed6 0x14f442183910826) (w 0x24542cc89e107ae 0x974131826b084e 0xb8c0a9403d8272 0x211401e836114ce))) (q (q (w 0x428b883b003a 0x3244284403d821e 0x21141ec874880ab 0x16840878055106a) (w 0x16ac00e899d0be6 0x18c4319803b1ae2 0xee000801d007a 0x2a046f1403d8b4a)) (q (w 0xf43198a6713ee 0x744ce80010076 0x2d5a01dc51b0f62 0x2afa01ec03b003a) (w 0x10cc157821309da 0x20d400d89211092 0x1ec43b5883b003a 0x17e28d85171ae6)))) (q (q (q (w 0x2440dc826d0021 0x152036c60301fa 0x26740dc8cc700e6 0xec02f81dd003a) (w 0x1b401e817280ab 0x744ce86330c62 0x17c0ee851b0a2e 0x26740b9403d8076)) (q (w 0xf41af8517003a 0x15201ec0010076 0xd7407d86310bfe 0xec02f801d0402) (w 0xec00d803c8077 0x1de40f583408077 0xf64ce83bd01e6 0x39b408c84750381))) (q (q (w 0x2c202ac08d002e 0xf202fc41309d6 0xec00e851b06aa 0x18c42fa803c80db) (w 0x428d803b00da 0x464418401d803a 0xd042ed82c6807b 0xec01a801c80db)) (q (w 0x9a412f8d2e803b 0xee1738642806b 0x1ce53482570d2d 0x27246cb82e3051d) (w 0x150432040799be2 0x1fc22c866e8123 0x15aa054c29b085a 0x252459040ab89de))))))) (q (q (q (q (q (q (w 0x1e608080788167 0x2d62d28b4f1685 0x389a05cc01f0001 0x17b40e889c91506) (w 0x2074217816a818f 0x34e3a5885b10b2 0x3565e78cb90711 0x13201cc0390235)) (q (w 0xf52026c0150a32 0x1f6402680d9814a 0x11ec0b3404d906a 0x3ce625800081bb) (w 0x342207dc21d0746 0x360454d8a9d06ae 0xcb4005823f0002 0xd8a07fc00706ca))) (q (q (w 0xa64196818b0636 0xb400480071a66 0x3fe10680ff0002 0x40e6998013066e) (w 0x36842e980f5083d 0x314c6c885910b2a 0x36946e582a70206 0xa469982bd05e6)) (q (w 0x146406c80ff0026 0xe6a07ac0090a42 0x161c1ef84410b1e 0x36941538dcb0b16) (w 0xa469982bd01ea 0x4c07d80ff0002 0x24290851901b2 0x11042ca839a81b3)))) (q (q (q (w 0xcdc2c5858718a6 0x6840d38d9a81eb 0x2a7469785d10316 0x1c20f85950b1e) (w 0x148417980990012 0x2284564889c81ff 0x1f0c06d888e8207 0x1bd435a893b007e)) (q (w 0x11240f481030a5e 0x2c6c07a80ff0842 0x4c1878da51b96 0x34cc15e85210a32) (w 0x2640038009009a 0x3ec000801501b2 0xfc10b8d2c807f 0x34cc000403f81b2))) (q (q (w 0x62c1ab8b9a8133 0x1c0048521188e 0x264196800b02ea 0x2b7c00040d9807e) (w 0x36675e80d881eb 0x2e8a07dc51d0036 0x37207fc6b30842 0x24d400940dd8902)) (q (w 0x4e418783270ed6 0x29744af808e8207 0x176c2208a3d031e 0x2b8c09f841f0566) (w 0x165c00f80d91a76 0xb52047c5a50b36 0x23c708881704b6 0x212c2d2859b16f2))))) (q (q (q (q (w 0x407d801f01b2 0x4c58d8ad2811f 0x13428c80fb091e 0x2b8a08dc0070012) (w 0x46a092ce110566 0x494616869919ee 0x23c20e84151c0a 0x210409c81030b4a)) (q (w 0x7c06c804d1096 0x2400380010a32 0x15c41bc8842809b 0x4e402688450ade) (w 0x541448dba811f 0x1cc435a893b06da 0x20f441d84b30c26 0x23c28c801f0206))) (q (q (w 0x44228139106a 0x147401f404d809a 0xa6201fc0fb009a 0x372c026c0ed01d2) (w 0x1a5a047c2bd1582 0x3b40e4810394d2 0xaec1a48d2f07e6 0xf8420e81f70b2a)) (q (w 0x23c2a089cd007e 0xd0208dc2bd003e 0xfcc1de8245142a 0x5ec072818305ce) (w 0x23c2a082bd139a 0x1f1a072c00d003e 0x7243bc412581b6 0x3945d28a9d188e)))) (q (q (q (w 0xaf44e685211b42 0x16e2026c04d0236 0xdfc1c183ab0b9a 0x16bc68b81c908da) (w 0x61402d80e1027a 0x3ab412481bd04d6 0x46c02681f7139e 0x7c4e6808f0a82)) (q (w 0x401f82bd0a42 0x17d417182b0809b 0x8ec18480111c32 0x13442582bf139a) (w 0x26ac28c843681cb 0x804026801b007e 0x13415f80e50496 0x39601f81f30002))) (q (q (w 0x273408dc5f50021 0xafc026884b0b5a 0xc2401d8010827b 0x212c2cd85ad139a) (w 0x13407287d5057e 0x25cc558413f807e 0x82441e855b0e06 0x210c09c830d0a32)) (q (w 0x20ec09f84f3009a 0x15c409e85e508d6 0x4e42cd85a5108a 0x1504421853d1096) (w 0xfc07287d5057e 0x1cc522413d809a 0x384441d8337081e 0xc3c41e801f083a)))))) (q (q (q (q (q (w 0x13cc18489ab0a32 0x4e44e6801b007e 0x163c2a0804d1096 0x40c3194073857e) (w 0xc244d5803b083a 0x1cc026884b007e 0x27342a0813d0b1e 0x13401f87d5057e)) (q (w 0x38642d6801080e7 0x273442580730b32 0x13407287d5057e 0xda008c001007e) (w 0x4026884b1c32 0x1daa039c01107c2 0x1ec400980e581b6 0x20ec28c883d0a42))) (q (q (w 0x2552081c001003e 0xacc2b88309061e 0x16842d2800f108a 0xa0c2cd828904ce) (w 0x12cc08180a1048e 0x146400f883d1076 0xf8403985411086 0x409c88411096)) (q (w 0x3292007c04d0022 0x14f4144820917da 0x91c1918283050e 0x392008c5710142) (w 0x44039c7d50242 0x4e4007803f0b42 0x400f883b0f62 0x148428c883d0206)))) (q (q (q (w 0x1cc41e4011809a 0xf8454f40739076 0xfc008807301cb 0x1ec4000801f001e) (w 0x13429085190206 0x3a408d85e48023 0x169407287d517ea 0x40c0088845181a)) (q (w 0x3c00d803f1086 0x134000884b1082 0x2de41f080728023 0x1ec400f800f007e) (w 0x400885210a32 0x16b40b9400f809a 0x7c0088e1b001e 0x4026884b1082))) (q (q (w 0x1c0508242801f 0xfe0a180008023 0x33ba026c21b19dd 0x132449d4073843a) (w 0x40e243859881cb 0x304208dc1a91a01 0x372a09ec3631a2e 0xd6c697413f8566)) (q (w 0x54e050871c8287 0x24aa08dc2450235 0xb320acc02d004e 0xcbc184415d8972) (w 0xa0c20e859e82d7 0x65e1318d52832b 0x32420cdc5cb0429 0x65c1a041a18bde))))) (q (q (q (q (w 0x65e10c82811a9e 0x11e03c804713d9 0x20d3c21906c9 0x10143e041bd8996) (w 0x1d8c3d787c30f8e 0x74e1c884d483a3 0x20b43ac80810259 0x154c6e6412d8812)) (q (w 0x79e2f3800083c7 0x352208bc1170001 0x150458f41e98a82 0x189c20e89da83d7) (w 0x179404888c717aa 0x245f18001001e 0x217a101c0eb01da 0xab41a0834b06d6))) (q (q (w 0x235c4bf86ad05fa 0x14843e342058cda 0x84e0b881bf041b 0x1ec05381c30f8d) (w 0x235c10983488443 0x34141b582dd0d5a 0xd2c1418a690512 0xa24238421390be)) (q (w 0x19b4101896912fe 0x294110871d0f8e 0x84c03d80a1014e 0x3c42f834b1062) (w 0x81411b40a7868a 0x3c41882090a42 0x80c5a0828902e2 0x54c1434205814e)))) (q (q (q (w 0x29c10182050396 0x54e5d98000814f 0x2940fe42038406 0x34141318a691b6a) (w 0x2961018bc5068a 0x1474070803d1125 0x22bc13180a7020a 0x224a01ec2031682)) (q (w 0x29e05381190a3a 0xf405380671061 0x341201ec20d014a 0x2965e2834506b2) (w 0xd0414f81631a09 0x105c46340a79a0e 0x231a053c245014e 0x2052c245014a))) (q (q (w 0x32cc46340e1989e 0x341c45780f7199e 0xf6207bc0a50676 0x22fc42f8b25008a) (w 0x294441817101ee 0x91401e875d0f8e 0x3ac38e80a3012e 0x217a022c0a500b6)) (q (w 0x11545a08289069e 0x5c401e807b0f8e 0x1141a0834b014a 0x28c2e04045848a) (w 0x1140538c80812f 0x25c122803d00b6 0x1a1c09e4045814a 0x74430409784aa)))))))) (q (q (q (q (q (w 0x7c0078522814f 0x3a3c14740eb814e 0x4ec2918861106a 0x12cc25a885f0eda) (w 0x29c42988570952 0x207455d801f10a2 0x1ecc053885301d6 0x29e00f88510f22)) (q (w 0x1f22075c2a30321 0x23bc2af40f7803a 0x1c440828209037e 0x204a09ec2bd0612) (w 0xaf412287891442 0xc5c2614191953a 0xedc2d886e30632 0x22c2068015000a))) (q (q (w 0x1194231808d010a 0x1ab424c805f09d6 0x235c425899f12f2 0x1fb44fa866d0cde) (w 0x20cc67681770232 0x29c3fd88730f4e 0x3dc00e85190a4a 0x74442801f002e)) (q (w 0x7405740058a32 0x5c40c88d7080bf 0x21600280f7003a 0x22e534807b0549) (w 0x9146978d530696 0x140478085003a 0xa92057c30f003e 0x15ec04680610696)))) (q (q (q (w 0x4f418780af002a 0x64404783290a7a 0x33b445d805f01ee 0x1404288950a32) (w 0x74425801f003a 0x7c047884a800b 0x2160028541003a 0x1341c185cb0e71)) (q (w 0x2fdc6278e5b08da 0x24645821b1b96 0xa0a026c541003e 0x292c58887390b96) (w 0x7fc1bf8383048e 0x67c17082b9093a 0x312466c854119d2 0x3040fa40af803e))) (q (q (w 0x212a060c54119d2 0x39ac0b9413d803a 0x150400f808702ef 0x1a3c16982788323) (w 0x15414b866f046a 0x7c087820b011a 0x1dc00a8541003a 0x21c0bb851919d2)) (q (w 0x1464674801f027a 0x3dc00280850a82 0x4c1994005814e 0x99c2db8c35018e) (w 0x345c20b84230c5e 0x7e00e801f0a9a 0x16f202aca370025 0x115c6cb80c30342))))) (q (q (q (w 0x18c0d8408588a6 0x11341f180591922 0xcc42fe8dbe80c7 0x31e14f86968187) (w 0x5de28b8519070d 0x5dc02584291175 0x17bc2b78165002e 0x17242e98caf183a)) (q (w 0x83c0ea85a9002a 0x108428d801d0a2e 0x146465f80c30a66 0x5de2f780008187) (w 0x32fc06185cf0c3a 0x2a5a061c5370a32 0x1b820d0c5371b2e 0x99413181b50862))) (q (q (w 0x2a1c09d800502e6 0x145c00e85190a36 0x14dc6cb85390a66 0x1b8415541b18186) (w 0x14641e5845d07ea 0x6c60d880c30342 0x15b20eac5db1655 0x321c0ea85e7060a)) (q (w 0x2e2c1d383970242 0x14e429b85170a32 0x743028b1f0796 0xf2c19781650186) (w 0x1d58552 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,242),(2,133605763563676),(5,125356406571143),(7,1695927),(8,8486434621845811880075),(9,15033811097),(10,1425454),(11,14362787926),(12,9187564033328226427053),(13,2039994),(14,2072801),(15,626472924513779037251915137204),(16,109961297395849),(18,125356406612139),(20,1094477526070321287),(21,37222116291050888817349565011710836872),(26,1094477526070567053),(27,15168258228),(28,65288156192370657376477319),(29,139102986379445),(30,9150517408498885935224),(31,134153036587155),(33,53198639705774138227523718),(34,1116995523670302840),(35,76473745663675721003573464),(36,14027415695),(37,1135033562148757543),(38,73450766865194566211199111),(39,103366643671179),(40,121509659271306),(41,139102583742645),(42,8265105202213823848591),(43,1139547609419595854),(46,4464503924087350050841),(47,1843278),(48,8965964399369407094918),(49,37887561966787715264218951743681274001),(51,103366643867818),(52,13892960409),(54,9039999084089446981802),(57,9150666051479267631239),(59,8966158076696191262895),(60,1139547611231650008),(62,96218878451854),(65,1062973769558474926),(66,616567590109668691223460085905),(67,1094498968627798197),(68,1040445325121503367),(69,623978908001948085176987222042),(71,1094498968627798199),(72,133606166192275),(73,102815948316811),(74,125356406571167),(75,75264598474125008059433168),(76,102816686727303),(82,1116995523670392952),(83,133601267253312),(84,31133418915283601272782865),(85,26297162180454729956638734),(86,963870386419859607),(87,5030639290993159276108313343156358),(88,3210102802481504575502),(89,8965959889170763694214),(90,1139543212044296398),(92,215),(93,133606166577325),(94,1135043455740551257),(96,623996742166846376298820452524),(97,9187491975735530430608),(98,1139547611231649973),(99,8412526042863006523534),(100,136905506963637),(102,1876182),(105,39881505337842624211500552034712027183),(106,1094501718346637516),(107,1544801198480482329),(108,963884132261617799),(109,53332152672281),(110,7859263322892843270280),(112,15571148966),(114,34155733468823776118898735),(115,16376283314),(117,132504909897873),(119,116010826260627),(120,36574175471427284128686105),(121,15503769766),(122,134155586724023),(123,15100788766),(125,136903090692231),(127,176485642805336),(128,1139547611231649965),(129,1135039062660849834),(131,842269349196906635),(133,8264983604474263158880),(135,16107970638),(136,8855473096552094556231),(137,129661463581753731118129226),(138,1085491768836128943),(139,16443154552),(141,1135039062660833455),(142,963870386419859479),(143,1121523865061081240),(145,1135024764042879065),(146,9150296695278270079001),(148,1044962122311057582),(150,39881505278410015833158796054064660527),(151,34155954870290006558785615),(152,1094475325906346131),(153,1616840100485316630),(155,824246153117778006),(156,1523832),(157,1121529912375025817),(158,1843386),(159,8966135550998654394514),(160,1017924578943811722),(161,9335146978823103660189),(164,121510397894811),(167,3209985700644520189978),(168,2066283061724846440470),(169,102815746965651),(170,1072112597870639041122626953241),(171,36574175493948582075613232),(172,102816082485383),(173,9187523509180333392056),(174,12618117929805699014681),(175,6641625099887354978334),(176,1085495618469372113),(177,12550840499),(178,1121530462734835865),(181,1121496924475826326),(185,1094500068139368620),(186,12550856883),(187,16712114389),(188,133605830926517),(189,73450139590326567721721994),(191,767579650770084912868771586086),(196,8412557569709665673355),(198,139104932954300),(199,9335137994165582364860),(200,1094507216106193083),(202,1017927327051800746),(203,69823841746828046554751146),(204,9298240001319024312492),(205,72846525437937515333279914),(206,129757540393166),(207,9150679562276807540911),(208,1121528813467631825),(209,9187577545776241746090),(211,1040434330609311919),(212,124257364730029),(213,134155586945236),(214,8965964399368870273158),(215,1062964424850358410),(216,9187491973534359691408),(222,139104932872374),(226,10551893420373029634070),(228,133604757184693),(229,932341341542989959),(232,5030631862444421202007187568058398),(233,31133418919791602167889937),(234,616566683415272440759059685520),(237,103366643826863),(239,623996742166720263963106812087),(241,16443138220),(243,15168323762),(244,9298253519815963975850),(245,1094506666484588744),(246,76171182000697711633096730),(247,2900067),(248,91819019944070),(249,94018043199622),(250,9298240001318822969516),(251,124804368777350),(252,73450139590326567721648266),(253,1080987069696835665),(254,95117554827398),(255,99515601338502),(259,139104395690160),(261,1135039062660833419),(263,13825900716),(266,1035927981665935530),(271,8523413684433464967302),(273,9298240001318822731949),(274,126456052375686),(276,129757540212911),(277,7896048723000072126550),(293,837765199746654346),(294,8892357588501684396212),(300,1585320400987488281),(313,1085497266461343889),(314,1094475326912929942),(326,626472924513693461712236642456),(332,1094477526070411414),(340,1121523865665069209),(349,842273747041968275),(353,837769598330101906),(356,2398346976348290105366),(357,136351925583929),(360,12618009843414642122777),(393,842270998598623371),(399,15906275499),(401,124258706907275),(402,97020761604567522381144119),(414,23878351220449002249248790),(415,1085495067505189009),(422,96218407903247),(424,534850550051387489403224064134),(433,125356406571175),(434,102816686727334),(443,2454451366717455073229086317027350),(445,8855401009271242760281),(450,1117025214175879373),(455,3579064711049407315990),(457,9335151513211137130667),(463,12618036865563303231567),(470,3579064714901121007638),(471,11678245017),(474,138554573168781),(478,8412557569709464338588),(479,66498779342142890883367052),(481,1085470876840091821),(483,131951059410991),(484,136903225057464),(486,102816485187731),(499,4169432588352093814832),(500,9335137994165515092113),(502,134156727894237),(504,846779546028318867),(508,15168282794),(510,12322785372643577421855),(513,9150670557827942711496),(515,15168282765),(519,4464634536726975143992),(523,139103456174267),(525,34155733428288628411514894),(530,1094477526070108243),(541,8966158064598207799434),(546,8486430115497271230639),(559,1080987070167130256),(567,188030850195478),(569,1017915780971585682),(571,9335137994166723264692),(578,133605831155925),(581,5030631862445970836599073125040158),(590,1099011914909532372),(597,12618117929806504124441),(599,1139523967973204141),(603,122408203798455938494070850),(605,102816283877515),(608,1139544308938367149),(617,9187573055923462873301),(619,1117015867253014617),(621,1135030265761964121),(659,9150666047630171045977),(675,206716307021912),(676,132506319446221),(691,8560329705974331482318),(697,1121529911972389045),(698,164713781428663573040849641862955673337890),(706,8523350641186648252554),(708,1121530463741853880),(710,136355549880520),(728,1441254696840339512),(734,9187577558973267247304),(735,55616491349509745386061958),(750,11806758476523107786808),(770,1135041812513849524),(771,1135043461982617780),(773,1099001466326876243),(797,139102986346675),(798,1035945575864393792),(800,133605830647955),(806,3547439),(811,4169256925423617753102),(813,1139547609688113333),(816,11437787536557365993494),(817,3547417),(818,534854175943384603354314457224),(824,8412557571358731739286),(825,136351656902713),(827,1135020358949396495),(830,1139547610761855157),(836,121509860958346),(837,1121530463943147702),(843,1026919682832433294),(844,1085492866602885262),(848,3547447),(853,80273610948675),(858,3547457),(860,2066283055127776673814),(864,1121523315976560841),(872,139100771688602),(875,126455515504777),(876,11806425149670160793647),(878,3514711),(880,13557440685),(882,3383643),(901,8965964399369407144070),(902,1022419930287661190),(918,130304208896135),(923,121509793718447),(924,129757540368588),(946,98967590469656),(956,125356406571179),(964,9298001285247925452954),(965,11437373169657520111641),(997,1121521666105114777),(1002,102264380407942),(1006,1896081970556502072),(1010,117659825176662),(1014,1288077325875011613),(1016,133605831188693),(1018,133605831123122),(1022,1771099121151404851217),(1030,1139544312226742453),(1033,8966153550553824026798),(1125,12322934001327489499206),(1129,3383655),(1131,3383583),(1134,2398328957551734112278),(1137,9150621011627119288416),(1146,3449209),(1148,74962367014717751138255046),(1151,133606233923782),(1160,3088695),(1163,3088743),(1164,66497229585940075653529739),(1166,3481959),(1170,3547423),(1171,238046348001294),(1173,102816082608270),(1174,11142297321521979711530),(1179,1008889887535603799),(1181,1441214007528063023),(1184,1139544311555645621),(1188,1094477525801844870),(1200,139104396050640),(1207,1139513522008596634),(1209,3514721),(1212,3481935),(1213,3514703),(1215,3449143),(1218,3579082726550717153306),(1222,138548264124550),(1228,2810167),(1231,3449175),(1234,3383639),(1236,1022417731398590602),(1237,8486326530506415587462),(1238,3209981194295308443674),(1241,26599578134329822517215302),(1246,3514655),(1247,1117015865104793657),(1250,16912908460),(1252,1139547611231617208),(1259,3579082729848245289008),(1260,102816149790886),(1261,129755929600175),(1264,133606502359210),(1265,2398346971951317434382),(1266,3383631),(1274,3247018808627060531226),(1287,3481969),(1289,30225064149931420949954570),(1290,13557538989),(1296,102816753819802),(1297,188022327369750),(1301,1693488165703065656),(1303,455616342022563348727372857480),(1313,13208332681418425950255),(1315,15167873163),(1320,139104396001450),(1323,102816149790862),(1326,139104597450972),(1328,34154552728568326877552662),(1332,103915594293390),(1340,1085494518957596873),(1341,3449191),(1348,13872496542762007986201),(1350,31435871654542306642878486),(1355,1085492869623087313),(1357,1094477526070509718),(1358,1094477526070542490),(1362,3579060207452397428761),(1365,12618009843415447429145),(1366,1585320401323089945),(1367,1540278906014359574),(1368,1585333595798208599),(1369,1116992773347090489),(1374,436897544447172630),(1375,1288077324264357913),(1378,134156727935186),(1384,3579064714900986707990),(1385,72846488431799447537066040),(1387,134702725243050),(1393,101167352135815),(1398,3579064711052628934726),(1399,12359710381037968343054),(1403,13208413754460270772294),(1407,1288077325875011610),(1408,35364769950886800243834932),(1412,7896134317234737184967),(1413,8966162581944348033224),(1415,1040455772629491847),(1421,1117015867252736089),(1422,1441218405574606873),(1423,131957033582792),(1424,102816284008602),(1428,1094475876803010707),(1432,3247018815222519644185),(1436,9298253519815964197066),(1438,1121529912375042229),(1439,134702725243034),(1444,4169432579004432842800),(1445,139104395952309),(1446,544757697290793403921059741836),(1450,133606166577322),(1452,3210026235790281293849),(1460,4464548965583463874585),(1467,76171477315283916290687186),(1468,133606502359242),(1472,1139544311555596466),(1476,127008761258150),(1478,623996742240588306150480822446),(1479,1135043461982617789),(1487,139104597278893),(1488,1288077325875011598),(1490,1094478076094898330),(1491,1121529911972421813),(1493,1121529913046376658),(1496,109962371137673),(1504,1026944424931295389),(1506,102816485294234),(1510,103366643802266),(1513,119311374639250),(1514,8486322025257252274310),(1516,124258639757450),(1518,8117414157133615882380),(1520,1121529913046163637),(1527,571996609764109550677930729494),(1531,8966135548799832473746),(1538,8597191663976556691608),(1541,127008760782983),(1542,9335169526511208620205),(1550,927828394320977935),(1551,12322888959833724805134),(1553,12617969311018801094687),(1554,1585329197751664719),(1555,132506319167658),(1559,1026919682899566764),(1567,824256600088977543),(1571,102816283992218),(1572,8966158068998334627974),(1577,102816753819818),(1580,121510397894802),(1583,65289410570967669760229511),(1585,139103389049005),(1586,139103388950701),(1587,842269349196808334),(1589,1117025214175510701),(1590,8892375604000980631728),(1594,139104396050608),(1595,9298276039463032750258),(1601,138553498763357),(1603,123709286932626),(1604,1040445325188653191),(1609,96768768532615),(1625,139104597450940),(1631,1080981022584717456),(1632,7896161342680993431751),(1636,846779546430816403),(1639,134702725243055),(1648,114912791191690),(1654,1135033563759697991),(1655,1117024664487215270),(1656,1135043460975173737),(1660,1103480874954039442),(1668,711654513434615946),(1671,76171477315281164759933111),(1675,15235186860),(1679,9187451429043555442858),(1683,1085463728873529489),(1685,108202661326189092844003375),(1691,68915671629080378624761991),(1705,1022419932166848682),(1706,1121521114201645228),(1718,123157383315552),(1719,544755279439118145865691332752),(1725,12322780866295170981919),(1726,11437373169657520111647),(1728,1094478076094898349),(1739,16711983320),(1744,1099011913835569335),(1745,136351187296376),(1746,136351858401432),(1759,1121530462734844057),(1760,8892380109249002995888),(1764,132505044361386),(1765,1094498968627724434),(1776,57128423450335020332531856),(1785,36574175471427284128694297),(1792,1139547611231740086),(1794,139104395854000),(1797,9187442420744721891414),(1805,1139544311891157173),(1811,75264635291046463315312792),(1813,1441218405574606903),(1824,119311374639259),(1837,1121529912039489715),(1839,102816149520430),(1841,842269349196734606),(1845,132506319282349),(1849,9335174031210079502548),(1863,1139524517728985244),(1876,1139547061072363632),(1885,1139540460647669941)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2084689 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb841768ae306a1 0x80c54b81d48407 0xaa40b2832f0796 0x30c29b8d970a72) (w 0x6841e48b1e82cb 0x75606185370c46 0x11741fa83ff16f1 0x14641e480c30342)) (q (w 0x840b741d583aa 0x75430282ed02d2 0x14dc00e8dbf0792 0x1272010c0c30a72) (w 0x5a628b86170a82 0x40b485410acd 0x8428b80c30a32 0x4b4025865682d3))) (q (q (w 0x5460e83c701a6 0x7428c810f088a 0x2a5c28b80170a36 0xc3c29b8d970842) (w 0x594010833102d2 0x212010c0c30362 0x409d800500c6 0x14cc28c851b0042)) (q (w 0x8629b8d970a72 0x17bc2de81e90085 0x1641c4800700ca 0x11340428ce10092) (w 0x7428c845708a6 0x8429b8d970a72 0x6d412081928087 0x6ba024cbdd04de)))) (q (q (q (w 0x3604024825f00de 0x16a41998019000a 0x146c28c8cbf0b9e 0x10c01085390a66) (w 0x365c28b81730c3a 0x2a5c0f540198a6e 0x18741e58019093a 0x6629b8d970a2e)) (q (w 0x1b428d83570009 0x4f4021c519047e 0x365c28b801902e6 0xd5c5a640198a6e) (w 0x6600c80008093 0x2fc076803303ed 0x158c2b0806b016e 0x178c2f281b90366))) (q (q (w 0x14e4299851b000a 0xb6c22b85bd0002 0xcb405682e305ca 0xf2c28d80210a2e) (w 0x14dc00c82e70c3a 0x18e00280008067 0x146422e84010372 0xb8c17285390a66)) (q (w 0xb9c30e83cb0a36 0x1ae01985370032 0x1ac2258d6f00c5 0x80417282e30066) (w 0x14e4299851b0032 0x18840bb81a08033 0x1172019c0190a6e 0x212a035c07500e2))))) (q (q (q (q (w 0x14640b9806b0092 0x14e4299801d0a2e 0xcc1e480211b2e 0x6431085ef0be2) (w 0x146c00080050a6e 0x15040b08b0a8033 0x59c5d8830c8043 0x12600e875e8067)) (q (w 0x2bbc035c1191065 0x22ea036c391183e 0x1b422880010042 0x145c00b804900fe) (w 0x8628c801d0842 0x302037caef0821 0x146400088bb0176 0x82c6704071803a))) (q (q (w 0x445d80710a82 0x4f428c806f0716 0x64024807f00da 0x742108517002e) (w 0x145c00b806b0042 0x146c00e87c9003a 0x1094544402180be 0x55436f87310956)) (q (w 0x1261938001057a 0x7dc38689191539 0x3f4019812b0242 0x14dc2998451152e) (w 0xaf428d80050a72 0x145c09e808f0a9a 0x321c6d040338042 0xa645d28121171e)))) (q (q (q (w 0x321c0ef406b803a 0x1ac0c1818502f6 0x146c0028033197e 0x6428b801d0a32) (w 0xce0008021027a 0x1d443ae80490e75 0x33b4037406b8a2e 0x23c44a81090a82)) (q (w 0x1ac03f80010f06 0x8402f8861027a 0x7428b84210032 0x146c3e480330a32) (w 0x146c07b4021803a 0x2f64049884a8067 0x6740cc8261000a 0x115c00e85190a36))) (q (q (w 0x2252002c0010042 0x2bda02fc01d0a2e 0x22ec44a88c719da 0x1ec1448e5e80d7) (w 0x33b460f85c707fa 0x25ec38b889519e2 0x22ec035870311a6 0x442588c10a82)) (q (w 0xd4c68b406d8a7a 0xcc036800480df 0x640108457021e 0x7428b85190842) (w 0x2ddc2fb8ac4800b 0x864f080008033 0x2019c5410191 0xae4000406d8566)))))) (q (q (q (q (q (w 0x1d62f8800080e3 0x2042c5f50001 0x178400040938bc6 0x2ee2a08000816f) (w 0x205fc9490001 0x17b400040c38bb6 0x3f6233800081a7 0x2084c4690001)) (q (w 0xb04000412b88d6 0x55615f8000825b 0x20b0ca9b0001 0x2ddc00041658ae6) (w 0x5a6269800082cf 0x20b7c8ff0001 0x1fc4000417b9652 0x6663fa80008327))) (q (q (w 0x20d0cb790001 0x204c00041af967a 0x6ce47c80008363 0x20dcc4850001) (w 0x2ce400041d58d16 0x7a65f0800083bf 0x20f5cd0f0001 0x2c2c000420398ee)) (q (w 0x82e5c08000840b 0x2106cba70001 0x3604000421397ee 0x89e4a080008443) (w 0x2116c9c90001 0x372c000422f9c36 0x8ce70080008463 0x211bcb550001)))) (q (q (q (w 0x5e400041f983f2 0x8f61c9800082f3 0x2121cac50001 0x6b400042518c82) (w 0x94e3858000835b 0x212ac4c10001 0x2a7400042579cb6 0x5ce0b9800084bf)) (q (w 0x2132ce730001 0x1dc0004087810e 0x7260e4800080ef 0x2134c3ed0001) (w 0x184000426d8532 0xa6014800080c3 0x2137cbab0001 0x10ec00041018202))) (q (q (w 0x326064800084e3 0x2062c0c50001 0xd4000419f833e 0x50e0a18000806b) (w 0x209fc13f0001 0x35400040918122 0x1e603c800081ab 0x2059c0b30001)) (q (w 0x4c4000408f811e 0x9e662480008263 0x2023c0470001 0x25c000427b901a) (w 0x4ee09d8000812f 0x213ac2750001 0x13400040a7814e 0x2be0578000809b))))) (q (q (q (q (w 0x2060c0c10001 0x7c00041918322 0x10e0218000803f 0x200cc0190001) (w 0xc6409c40018066 0x91c5ea40339036 0x2bb204fc007013e 0x7441942478856)) (q (w 0xa3e08d81288517 0x85208dc0bb0235 0xd7413d42958472 0x38c0f342978b4a) (w 0xa661bf820481c7 0xa6e051821b050d 0x14ea066c0b90199 0x231a0f0c44703c2))) (q (q (w 0x12cc1d642a589b6 0x107c28c845e854f 0x164c316884a8553 0x146400981cb02b2) (w 0xbc01680ad0552 0x31640078145004e 0xaa6074846d08fe 0x2182153c2a71091)) (q (w 0x5402587fd0522 0x2974425875f02b2 0xbc016810501e6 0x11b423f800f028a) (w 0x1f240748c590552 0x11fc62c82a914ba 0x212a154c0e908da 0xa9a155c1990c76)))) (q (q (q (w 0xaac2ca841f0842 0x78400980c70276 0x72c0ac883d019a 0xaa40f080131926) (w 0x9c5e98c5908da 0x5c056802d005e 0x3a42308105028a 0x105c1a04027801e)) (q (w 0x148405c8026805b 0x1524066824c804f 0x3a60668388815b 0x2a0b3c0cd02cd) (w 0x3343e5400b819a 0x6ce06681b283c3 0x30ba126c0cd18d9 0x33469b42a7819a))) (q (q (w 0xaae06686708553 0xfa2157c0cd0779 0x3343bc42b1819a 0x25606680948567) (w 0x1a6215ac0cd1781 0x33434b42b7819a 0x5ce06681728573 0x6220c7c0cd031d)) (q (w 0x33403b4189819a 0x96066802480ef 0x56a15ec0cd06c5 0x33423b415b819a) (w 0x35606680d4857f 0x642023c0cd008d 0x3340634191819a 0x660668018818f))))))) (q (q (q (q (q (q (w 0xd9204bc0cd012d 0x336100832d0552 0xaa6432811908dd 0x24ac63383530579) (w 0x36c3b742c1979a 0x1e4c0b882c100d2 0x1fb457f807b106e 0x24941b9836f0162)) (q (w 0x219408c8a230dbe 0x2e429140698a3a 0x219c03481bb0583 0x1a400e887280d3) (w 0xb16702887280d3 0x38ac144834b040d 0x252103c31906da 0x39ac03487b5010e))) (q (q (w 0x1a641b80b90176 0xb1e03d892b106d 0x8241b9836f0162 0x1b7c3508d7d0163) (w 0x14843da811908de 0xcfc3a642cd90ca 0x156403f84210ade 0x25e448e8413081a)) (q (w 0xdbc08c846f0db6 0x21ac432837506e2 0x824163407f80d2 0x25e417d8413058f) (w 0x11bc36f86db0d42 0x157a169c37106de 0x25e448e8413058e 0xdd41b8836f0db6)))) (q (q (q (w 0x21c409d82b6858f 0x12a428d88670966 0x15bc4b08872856f 0x104c3668a7b0ab2) (w 0xdd41b882b700f6 0xdbc1b982c70926 0xb5663a8872856f 0xb54144836d1099)) (q (w 0x1ad453d85590ade 0x108420686d30d9a 0xb4c086876f056e 0xb34431807f0f6a) (w 0xdd41b8836f10ca 0x1fe05c806910d6 0x20dc156802d14a1 0x21cc38286a105ee))) (q (q (w 0xdbc1ba82110abe 0x1a4435807f100a 0xa44139874c805b 0x1084206884d10c6) (w 0x8d413b82891c0a 0x25ec43985a5005a 0x157c38287030c9a 0xdbc03f88050422)) (q (w 0x1a4435837506e2 0x2134148874c805b 0x21cc14485a504e6 0x157c382864d125a) (w 0x21ac1ba836f0422 0x784311407f80d2 0x9de1228dc904e7 0x160c07481770c41))))) (q (q (q (q (w 0x1dbc0f08277056f 0x213418c831710e2 0x201412282779b92 0x1fe016830f00fe) (w 0xc5c43882730edd 0x17442d3884d0632 0x219a139c02d061e 0x21c43b78dbf085a)) (q (w 0xc6418b8ad7081a 0x21343a68d1712f6 0xa8415182290e06 0x15bc10a819b0ab2) (w 0xbc41ba837106de 0x914034886b061e 0xbd405c846e8337 0x10343668a7b0abe))) (q (q (w 0xb1c0cd82730842 0xb41ba837106de 0xb120cdc06910d6 0x24b420682890842) (w 0x1c14381864d12f6 0x66c40282110abe 0xdc41b7807f10c6 0x1fe034886b06ea)) (q (w 0x2132114c3191099 0x1ed41d7876f062e 0x1c0c4bd83711af6 0xdd440282110abe) (w 0x1a6034886b06de 0x188a114c22910e1 0x21c43b781e1056e 0xc3c4268319062e)))) (q (q (q (w 0x1fc11a88631b92 0x218a034c02d00d2 0x8d4034819b04ee 0x6c016830f00fe) (w 0x290a016c02d0452 0x218a034c37506de 0xdbc6bd82a90a3a 0x1fe4d289e506e2)) (q (w 0x66e178823310e5 0xc4418a824f1425 0x1934496836d06d6 0x21ac03487050d6a) (w 0xc3ed88690336 0xb4436884d0526 0xd2c0bf4003900a 0x193435086d9125a))) (q (q (w 0x84457b87050d6a 0x21b4149837506de 0x142034c319005a 0xce431a87b50492) (w 0x21cc03f80210342 0x170c2f485a10126 0x21c4016886d0c1e 0x15bc09440518176)) (q (w 0x1ac447a8a0f00a2 0x2ec1b686ad0d5e 0x21c418c806910d6 0x213414982f10006) (w 0xe402802d10da 0x1684010823f0565 0x2ec0f4856f0b86 0xe001883680a3)))))) (q (q (q (q (q (w 0x1b6c48e80b10abd 0x219429087b50552 0xc1ba836f0a3a 0x146c3da406990d6) (w 0xbd42d8407f8552 0x24ac03d884d0836 0x1b4c35a87b50006 0xb443683711196)) (q (w 0x29ec2af820906de 0x145c43388cb0d9a 0xdd41b8836f0a3e 0x218c016886d10d6) (w 0x219a058c83700d2 0x25ec36e88cb00fe 0xb4436837106de 0x1fe058806910c6))) (q (q (w 0x28c35581870165 0x267c15487b5013e 0x24ac03d84130d9a 0x218c00182f106e2) (w 0x824058883700d2 0xdd403f87030abe 0x33ba034c86b06de 0x8cc1138c63057a)) (q (w 0x20dc03fc0bb0236 0x1a4001802d05e2 0x21c4082816a8007 0x12d4259846f0ede) (w 0x10ac36689b3133e 0xdcc1b8836f1196 0xb64328003103e 0x7aa034c00f10c5)))) (q (q (q (w 0x6e40d540b19aa6 0x23c75d8d168237 0x207c2d2883704aa 0x5ae05c88730006) (w 0x2e4016801d10cd 0x5d4439816b10da 0x207c0348003103e 0x70a001c8370006)) (q (w 0x1ad4492836d069a 0x1a606682b2805b 0xb840f180430585 0xf8c0c88140819b) (w 0x6ac1bf83830366 0x146405c8231019a 0x3cc10d821d0176 0x8c20b5c0070012))) (q (q (w 0x5ac0ea8517019a 0x3cc10e80090176 0x8c412b80ae819b 0x3020b5c0bb0426) (w 0x1c400081991b82 0x9c45ec820f04fe 0x7403b816b001a 0x87c05c80050a32)) (q (w 0x334079816f0176 0x94407181b680e3 0x7cc203808302aa 0x2f641f186890b26) (w 0x1de05c808f0282 0x20e6438c59077d 0x6d40db81dd19f1 0xad42c0860681c7))))) (q (q (q (q (w 0x20c05b80e30326 0x1640328c270206 0x291c09f8037057a 0x740318077001a) (w 0x2ec05c851b0a32 0x1c410c80cd02de 0x16b40b3403781e6 0x8417f81e302b6)) (q (w 0x2ec1fc80e91712 0x59c04b828e80b3 0x11b402c8213003a 0xf8c0d5800d0462) (w 0xe641e083c5073a 0xfe406a823701d2 0x18a02cc0370176 0xed428d8473036e))) (q (q (w 0x42412b848101ea 0x9bc0bb80470206 0xfe406a802102d2 0x2ec02c81930332) (w 0x7c41f08204808f 0x2ec677858d0062 0x3f428c8b0880e3 0xdfc01b83f9046e)) (q (w 0xe9a03bc0bb00b2 0x309c28c872d0172 0x1641bf80370042 0x11c03b80190176) (w 0x1dc05c807080ef 0x1641bf8037046e 0x14641f14047808e 0xfe411b8047001a)))) (q (q (q (w 0x3a2023c01d0176 0xb0a02cc39907ba 0xc401786170616 0x81402181e70012) (w 0x5cc0d58cc1074e 0xdc05d80c90a2e 0xe9409581fe805f 0x59c2c28cc10406)) (q (w 0x16439c837d005e 0x19400e80370176 0x1ce202cc0470342 0x2ec02c83830a32) (w 0x644142814080b3 0x1c60580310b96 0xdc05c83a7040a 0xe0c0ef851906fe))) (q (q (w 0x11c02c8593003a 0x2e466040318176 0x7401b802f02ce 0x34125402f8062) (w 0x78c0948231011e 0x77c12681ab04fe 0xdf45c483c5073a 0x164c00e80370176)) (q (w 0xc4023805904c2 0xc428c802e8063 0xc628d8062805f 0x2f3201bc3531991) (w 0x60c4c6404780de 0x3c1604059830a 0x1ac493870480c7 0x7408788c1011a)))))))) (q (q (q (q (q (q (q (w 0x11b45c680e680cb 0x1f24032840306fe 0x14f42c8801d000a 0x18c01780b9011e) (w 0x1a40ba800f02e2 0x91400a823f03e6 0xd5c005805880cb 0x194033814306a6)) (q (w 0x2e0c081850306 0x19643083170679 0xae2034c2251255 0x1be1228c67178a) (w 0x40ca823b054d 0x42407440718176 0x20e0e780b280ef 0x28c0e7815303e1))) (q (q (w 0x25e52b89d9048a 0x2ce3c180db1145 0x2de05c81b904c9 0x1e0c025878b1065) (w 0x35605c811a819b 0x38e09784eb048d 0x2e40ba84bb03f1 0xc942d840f382f6)) (q (w 0x21844198cf10632 0x2c0207ac8c11146 0x3f600184f709ea 0xdc05f8c47041d) (w 0x5f400680091096 0x3344cc82d0801b 0xde178814719da 0x2b44c6872d0e71)))) (q (q (q (w 0xd2c460804f1cd6 0x8c41568b5914c2 0x2ec44a810d1096 0x4b40068788809f) (w 0x2ec043804f0122 0x1f244258521006e 0x51c29288950166 0x1984101400d862e)) (q (w 0xfe40744037918e 0x83c0bb8581047e 0x13e05d81d50252 0x228c006c00d10c1) (w 0x27140d480431032 0x212c043803703aa 0xde44a810d05e2 0x82449580a30105))) (q (q (w 0xb4436d891d0abe 0x54290809f19da 0x225406d800d0f92 0x10e45d82f11096) (w 0x82443083170059 0x1b7c36d891d0abe 0xa8414f81ec8107 0x231c10689c5088a)) (q (w 0x57423084ed09d6 0xbc442580830932 0x20e67688bb021a 0x20c40c804b00c9) (w 0x146c28c87c9110a 0xdc29e80431146 0x12e44a810d05e2 0x22140418d2b1031))))) (q (q (q (q (w 0x146c28c891d0f92 0x22ec02588a30d3a 0x225429e80bb0086 0x6a40b940438172) (w 0x712025c0b9010e 0x1f244428ced155e 0x228c28d8519005e 0x1b740258819001a)) (q (w 0x10c01b869f137a 0x212c05c8895021a 0x104c27580aa801b 0x24a01bc08d15de) (w 0x82405d80e11456 0x23d417c82fb055a 0x52401d404392fe 0x214036830901ce))) (q (q (w 0x19605a8b4a8077 0x5c40c08c831309 0x12bc5e681fb07ae 0x98c150829f0dc2) (w 0x347a041c51b0a42 0x91404181731aa6 0x147c025809f012e 0x8c6a9816c8107)) (q (w 0x24ac25781c7039a 0x27c04b80a500d2 0x231c3c08da30096 0x4e40418045808a) (w 0x12d425985210952 0x1a62aa851f002e 0x11609c85210089 0xf8c061837d0b79)))) (q (q (q (w 0x98c15086e10682 0x27c04b82451a2e 0x4e4022820d0096 0x155403484610a42) (w 0x5c25a84b30952 0x21412140458a3e 0x2bc14c40198032 0x67c08b80930356)) (q (w 0x148405d804b009a 0x22e428f80170966 0x11428f80170966 0x454111809480d3) (w 0x148411980bb0002 0x99c0c688ba8107 0x4ec04a844504c6 0x11403480830ef6))) (q (q (w 0x5c29084a9096a 0x63445140458a3e 0x254222826304ce 0x1a628d80830a42) (w 0xb6c2ac860b0265 0x14f4310856f021a 0x32403a811f0eea 0x5c28d88250276)) (q (w 0x226c1c880690a3e 0x147c00b851b0106 0x1be41f284b680d3 0xc29e81ef0e72) (w 0x31c10588a2811b 0x101c0d580d103c6 0x14840ce87390706 0x1f40eb851f0a36)))))) (q (q (q (q (q (w 0x18b4152407d8136 0x183c41e85e90e6e 0x238c57b88d30e52 0x149a048c89b1142) (w 0x146c28f809101d6 0xf8c4ed883c8127 0x27c44d83910126 0x1484046807d0176)) (q (w 0x2c6c4508017112e 0x149a03ec51f0a36 0x349c1c8828902ae 0x2ec2c8889b0506) (w 0x146c450851f0a7a 0x20f2046c5a10136 0x1f404680938096 0x1f628f80170a36))) (q (q (w 0x20f2046c51b0125 0x149a049c51b048a 0xf8c1be80910806 0x148428d851f19c2) (w 0x244049859a8123 0x24628d889b0722 0x1694293829d02ad 0xe4404885a1054a)) (q (w 0x14f405d809f1136 0x26fc03e8753011a 0x214c25480691142 0x147c00b851b008a) (w 0x2a342b7811e808b 0x214c18b889b0722 0x146c4128775021a 0x4e2034c51f002e)))) (q (q (q (w 0x1462be889d00a2 0xc5c39086b51275 0x15f444e829300a2 0x214c3ba8069023e) (w 0x24dc00a84a9104a 0x1141d78b1b002e 0x1e0a028c51f0a36 0x10ac1f384f300f2)) (q (w 0x19f400f40698526 0x1e0c06981bd0b4a 0x15bc034837b0272 0x146c58d89370952) (w 0x47c28f8017096a 0x2c6c02884b50eda 0x12a40228015075e 0x11628f80170a36))) (q (q (w 0x148402b85211109 0x21dc25985211106 0x146c29084a9008a 0x82022c51f002e) (w 0x146038823b04ce 0x94c1a9835702e5 0x19415f40578172 0x1ec0b8806e80cb)) (q (w 0x1842034cba115fe 0x864098406f9222 0x14ac16780fc80e3 0xec447a86eb0c22) (w 0xe3c0a7866d11ae 0x1f608c8aff13ea 0x14ac16783b901f9 0x23d437586110c26))))) (q (q (q (q (w 0xe3c0a8866d11ae 0xc2ba408d837e 0xe00183768123 0x20ea005c00b04bd) (w 0x2e404340938456 0x25e05c823c810f 0xf0a035c40900d5 0x3bc5e9409b84d6)) (q (w 0x27e0d78165065a 0x58410e870d0061 0x156a051c84b04da 0x1ab446088d319e2) (w 0xd2c131836918d6 0x14f418788610442 0x2252052c8bb03d6 0x39c230851700ba))) (q (q (w 0x271419582e70f06 0x231c0ba80a3014a 0x5c40b0820903d6 0x225202ec84b04da) (w 0x118459880a38172 0xb9c3c180bd01ce 0x29642581750656 0x70403d8a570025)) (q (w 0x98c1b486ad11ae 0xcdc4e282210696 0x5c41878861014a 0x1ee292884b04da) (w 0x263410b83af1b49 0x5d425d826d030e 0x102c2af40a582c2 0x1b94469827d09e2)))) (q (q (q (w 0x1bd437588850c9a 0x39c2958461001e 0xcac1738235017a 0x5405289c518a6) (w 0x604641898d042e 0x1ec3e484bb030e 0x14f40ba80bb1176 0x5c40b0820903d6)) (q (w 0x1ee292884b04da 0x1746768105006d 0x221405c82c1112a 0x212c0f580bb001e) (w 0x5c4045405d8376 0x2c84058808b8696 0x17400a82450682 0xc3c42581750376))) (q (q (w 0x1ec28d88a280bb 0x1743e484bb1352 0x176425817503d6 0x7644518c830a59) (w 0x1ee06780cb0842 0x1d7c148808113c5 0x5436b820900f6 0x4d44428a5702c2)) (q (w 0x61c4c680fb0052 0x97c43081750976 0x2afc051400b8016 0x235c4b9800b0f92) (w 0xda401086ad0d66 0xd2c135826302e2 0x218411f822104be 0x3ec33b400b806a))))))) (q (q (q (q (q (q (w 0x41446b89ab0382 0x1741b482c90d5a 0x21840ba81b1061e 0x1e240b88021002a) (w 0x8041ab825d04d6 0xb02014c34b02ea 0xd4c07380270062 0x5d418489c505d6)) (q (w 0xd417189c4806b 0xc22014c1bb0052 0xd60ba809900c2 0x17419682211389) (w 0x295a014c029006a 0x235c356836b0512 0x5c44c681bf00b6 0x9141a5825f0576))) (q (q (w 0x2641848035020a 0xa6014886102ea 0x2714005c00b0f05 0xc3c02e832d065e) (w 0x2c6aa40298052 0x3cc187805d065e 0xa43e480b9011e 0x13ac4d2839e8017)) (q (w 0x1142978aed0dd6 0x2254216839105e2 0x1f2408c80a88053 0x20ca014c8950052) (w 0xa642580290016 0x2a01ac00b1095 0x57202dc13d003a 0xd1202ec77d0222)))) (q (q (q (w 0x88a030c25b04c6 0x94143407b98ca 0x25cc12c4025850a 0x34c58d40818842) (w 0x2e43ba81230172 0x196c5cf87648133 0xcb418f8066814b 0x28840a4820c8153)) (q (w 0x105c31780a9003e 0x1dac054c2690172 0x48c04c8621014a 0x12a405c8b1b0eea) (w 0x1b440498e8e8133 0x2a2049c0b91076 0x404052c22d01a6 0x5c41d81af0fca))) (q (q (w 0x12a458d81230172 0x26604c84b50172 0x29403c40ab907a 0x12a405588a300f3) (w 0x26605c80991636 0x2965108b3f0c41 0x2ae1228ccf0345 0x74056c00d1065)) (q (w 0x264058c05b015f 0x26604c801d0f06 0x81c56980810d65 0xd6c12940818b4a) (w 0x2f601d8336816b 0x584136803b0579 0x225425d8255026e 0x2e441d817500c6))))) (q (q (q (q (w 0x16b412080208077 0x2e41178279057a 0xc9c41a4007800e 0x1c43ea40218272) (w 0x21140728073002a 0x20e405d800700ca 0x139c57640078a42 0x14f4038c4210122)) (q (w 0x21142d2806515a6 0x1c42183911be6 0x148441c87d3107e 0x4e401d8021106a) (w 0x1e425809900c6 0x26a407980bd04d9 0x2e404781750976 0x1c005c00b0043))) (q (q (w 0x1ad458e400780c6 0x63c12c834b0dea 0x169456984210882 0x2c3dd403b864e) (w 0x2e4443883d0092 0x1e00388531142 0x2e400b80db0f61 0x10c376400b800e)) (q (w 0x21140788c251086 0x212c40d8081021a 0x4e400585211072 0x1c00b80991566) (w 0x2ec5f7400b8172 0x2e00588348087 0x3f2039c0bb00c9 0x151c54482d90776)))) (q (q (q (w 0x1ca40a5814d0a56 0x1b7c4d286630dd6 0x24608682d115a2 0x295a05ec0db0f5d) (w 0x122c00a809d02be 0xe2c02180db03a2 0x35c01d82d100a6 0x47409280bd001a)) (q (w 0x2e400b80990582 0xee0038ab30016 0x19400a80e5117d 0x9ea05ec8830096) (w 0x22fc75482b106aa 0x2a94071875d0842 0x2ec45c839103a6 0x220c08688c7017a))) (q (q (w 0x2f605c80171062 0x19400a80e51059 0x2b4a063c8210096 0x37cc41685a500e2) (w 0x14f405d882b0722 0x209c4108833018e 0x1c605c80170f9e 0x1ad404b85dd0029)) (q (w 0xd2c2a585e90006 0x2da4207805d0dea 0xe2c2718043155a 0x340488aab0102) (w 0x5c038810d01ae 0x148405e80990172 0x2acc00580990076 0x36c3d94003800e)))))) (q (q (q (q (q (w 0xc05c8007002e 0xe2c021863c8017 0x2074086831d0122 0x2c29080b9002e) (w 0x264003800310be 0x19b42ab87dc8007 0x14843dd8aff0d72 0x10c44d839110ee)) (q (w 0x57424a838b09da 0x2094086831d01ae 0x5c04c80031142 0x2f32001c0b9000e) (w 0x2e023800786ae 0x146c09e80490f91 0x231c057801d10c2 0xe001805f003a))) (q (q (w 0x1ba006c0d90169 0xab404b82f90bd2 0x2340b8896f068a 0xd6c00687690ce6) (w 0x2e43c087770ed6 0xc04c8abd0ec2 0x472006c0030f06 0x1dd4291800d001e)) (q (w 0x3600187630172 0x34007c01d0f05 0x843b5400d8006 0xc3c18003001a) (w 0x1dac03f80148043 0x2ec032877d01ca 0x1db428d87750132 0xc00685210ee2)))) (q (q (q (w 0x2b4a01dc0210ce6 0x1df42d2820701fe 0xec3bd839101c6 0x2e43b987810132) (w 0x1dc43b6851b0eea 0xc3b4800d0a42 0xc3c180210ce6 0x3ec02b87968007)) (q (w 0x17c4438523157a 0x5c0dd80030132 0x28a006c0b91076 0x6ec29180fb0126) (w 0x4141848e0b00be 0xc41d8175001a 0x18a006c0b9002e 0x2e404f40218376))) (q (q (w 0x8602d80208077 0x288423d8c050c3d 0x11845988171014a 0x26405c801b041a) (w 0x34058800300ea 0x34c1ac828c8087 0x6c05980030172 0xccc05c8173001a)) (q (w 0x2c400180210086 0xb410482fa801b 0x2fc13183408043 0xb611c81070502) (w 0x8345908e410155 0x148a021c0b902c6 0x11e05c800d01ee 0x40471380a90035))))) (q (q (q (q (w 0x12600180b901a6 0x2e401d8173006a 0xd6023851b0006 0xee05c80af0a45) (w 0x6c06280a91c4d 0xe00180750172 0xd401d851b015a 0x146c02480ac808f)) (q (w 0x11c0b980350076 0xc0b940358172 0x2e428c87c90092 0x3600680350a42) (w 0x6c0008083009d 0xc3b240018a42 0x3c00687830092 0x10745344003801a))) (q (q (w 0xcbc0d3400d942a 0x106404d85d4801f 0xd615082390506 0xc1a01dc2a10529) (w 0xc10c832b00da 0x29e403b81fe808f 0x641918549161e 0x1a8401040198176)) (q (w 0x308c2728ab08043 0x1f401086df0dea 0x212416584d70232 0x20f440d8835107e) (w 0x2e441d80030026 0x863d8801b00c6 0x212c010852100e5 0x21413486308093)))) (q (q (q (w 0xdf41d3404f82f2 0x13402780c103ea 0x11c10080b90176 0x8429080030026) (w 0xc009819f0092 0x9d2024c0210a42 0x722026c003024e 0x32cc1c2850f08fa)) (q (w 0x12442580851696 0x15c14b884a80af 0x212c606809480af 0x12401080030026) (w 0x245c57b405780ae 0xcc2b883910c26 0x4e441c8843108a 0x13c4254033906a))) (q (q (w 0x148441d80330a7a 0x11402b80b90092 0x1c0a019c021009a 0x166c57b83d70226) (w 0x8ec2d683910a7a 0x20e4421884500f6 0x20ec00180130272 0x12401085210172)) (q (w 0x8404a883d00ae 0x6e00d884b0066 0x65c09080a103e5 0x5d406c8161004a) (w 0x2e410c8047011e 0x6416040218006 0xaba00cc0030026 0xc0098019006a))))))))) (q (q (q (q (q (q (w 0x16fa00cc2c10036 0x6403f402583ca 0x4c00d82c10042 0x2ec04340198006) (w 0xd5c1e140338036 0x4c00d803302e6 0x6600c80b90006 0x1fa01ac0890359)) (q (w 0x4c16080210032 0x54a00cc01b0006 0x8e414d81fd030e 0xcc0c480b902e6) (w 0x11600d80030026 0x2c04340198032 0x9604e80248017 0xd2c4eb8289050a))) (q (q (w 0x2401f80f90ac6 0x12a45e9861f1906 0x1d41988053004e 0x2e410680870276) (w 0x6416080a70036 0x2da004c0030026 0x7e03c80d3003e 0x30c623808b0681)) (q (w 0x8e4311861d061e 0x37c0128a68807f 0xc4c1a08d090316 0xc3c30f80c3188e) (w 0x14ac37a86b50bba 0xb42b1803f0952 0x5cc11c8089014e 0x7c64182c10172)))) (q (q (q (w 0xc009800f0012 0x9ba012c01b0032 0x2e40a2866501ba 0x9440a9402d8006) (w 0xac30c80d4807f 0x5140f28041005a 0x4c0b98239007e 0xae05c801b0006)) (q (w 0x1b0401580551cc5 0x5cc11c8089004a 0x3c05c82c10012 0x64001801b0026) (w 0x4c00c800f0002 0x4ea000c0030036 0x2e410683cd17a6 0xd416040098006))) (q (q (w 0xc00983570472 0x6c000800902e6 0x2f340c080190172 0x4004817306ae) (w 0xc00980b90032 0xaac00840018036 0x39c07680270316 0x8040b18ccf1642)) (q (w 0x34033400f8006 0xfc40c5400d8472 0x4410a806104c6 0x2e40b98239001a) (w 0xc00982c1001e 0x46000800f8036 0x37841748bd30071 0xa1c1a080e703ee))))) (q (q (q (q (w 0x61c0e781cd038e 0x12ec5908245199e 0xc05c808702c6 0x97c0c381f68033) (w 0x2e40478175187e 0x8c51740258006 0x7340e38bd5050e 0x8540308187039e)) (q (w 0x5cc11c8025066a 0x640c480030172 0x6c00080110047 0x2212008c0030026) (w 0xa7c45d875f0052 0x624012801f042a 0x5cc11c800f0a42 0x4c05c80110086))) (q (q (w 0x46000801b0006 0x9e0b1835303b5 0xec061862f01e9 0xf400883570682) (w 0x400680170472 0x2e400180130036 0x3410a82670096 0x2e40b982390582)) (q (w 0x6c0008011004e 0x2182014c0030026 0x23043af84391692 0xc3c00f829f0512) (w 0x18742b7803b0b12 0x85437083dd03c2 0xd0406182c1001a 0x2e40b9823906ae)))) (q (q (q (w 0x4c0008011004e 0x12c014801b0006 0x600180130036 0x1e05c800702e5) (w 0x9c00080298302 0x6c00180130022 0x177402889be8003 0x6c01088530472)) (q (w 0xabc00080030026 0x1fb446b86ad0066 0x1eec05c88870f32 0x6c1608021104a) (w 0x4600080030026 0x26fc644828911b9 0x2c00481ad02e2 0x209408c885306a6))) (q (q (w 0x4c00d82c10042 0x1eec05c88870006 0x222004c0110002 0x1c6b6810b0472) (w 0x6c00180130012 0x3c00882c10002 0x82415689ac8013 0x340e58341104a)) (q (w 0x5c4085823906ae 0x1eec16080071ada 0x6c01380b9110e 0x400480030026) (w 0x228a005c0450013 0x35b411c8025003e 0x640c480010046 0xc009801b0016)))))) (q (q (q (w 0x2400c80290012 0x600d80030026 0xbc0004009827a 0x3602d80008017) (w 0x3e05c803b02e5 0x3c087806b1181 0x1a429e866d14f6 0x2e400b801d0096)) (q (w 0xc4013800d0516 0x3e00580090002 0x694074815918bd 0x1c280850500b2) (w 0x9c00784dd0a76 0xc0ee801d000a 0xe00480010062 0x221408c8391006d))) (w 0x5c28c801d1176 0x2e4000800d0516 0x1f2400180150016 0x851b003a))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z394 := (m.upC 7 1 [5, 15, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z397 := (m.upC 7 1 [3, 15, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z563 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z604 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z698 := (m.upC 13 1 [12, 15, 9] (by decide))
  have Z700 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z701 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z706 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z759 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z828 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z902 := (m.upC 17 1 [16, 21] (by decide))
  have Z903 := (m.upC 17 1 [16, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z914 := (m.upC 17 1 [25, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1048 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1059 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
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
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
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
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1293 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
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
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1349 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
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
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1721 := (m.upC 33 0 [35, 49] (by decide))
  have Z1723 := (m.upC 33 0 [37, 41] (by decide))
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
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1770 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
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
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1995 := (m.upC 38 1 [36, 34, 46] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2282 := (m.upC 44 0 [45, 40, 60] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2293 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2295 := (m.upC 44 0 [40, 60, 12] (by decide))
  have Z2296 := (m.upC 44 0 [36, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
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
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [38, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2789 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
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
  have Z2946 := (m.upC 56 1 [57, 48, 40] (by decide))
  have Z2947 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2958 := (m.upC 56 1 [48, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2990 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2994 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2997 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2998 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z3001 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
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
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3113 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3127 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3136 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3140 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3238 := (m.upC 62 0 [60, 54] (by decide))
  have Z3239 := (m.upC 62 0 [60, 46] (by decide))
  have Z3240 := (m.upC 62 0 [60, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3729 := (m.bitC 43 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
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
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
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
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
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
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3932 := (m.pairC 11 0 49 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3949 := (m.pairC 13 0 38 0 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3953 := (m.pairC 13 0 49 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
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
  have Z3969 := (m.pairC 14 0 38 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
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
  have Z3989 := (m.pairC 16 0 32 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4022 := (m.pairC 22 0 38 0 (by decide))
  have Z4023 := (m.pairC 22 0 42 0 (by decide))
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
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4058 := (m.pairC 28 0 49 1 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4062 := (m.pairC 28 0 56 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 38 0 (by decide))
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4071 := (m.pairC 31 0 49 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4087 := (m.pairC 32 0 49 0 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4111 := (m.pairC 38 0 56 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4121 := (m.pairC 42 0 56 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h16 h45 h59 h61 h84 h95 h96 h97 h109 h117 h119 h123 h128
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u45 := posOk (f:=f) (i:=45) ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mpr h45)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u53 := (R u117 Z2700 117)
  have u125 := (R u61 Z3124 61)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u61 Z3232 61) 63)
  have u55 := (R u63 (R u61 Z3238 61) 63)
  have u47 := (R u63 (R u61 Z3239 61) 63)
  have u31 := (R u63 (R u61 Z3240 61) 63)
  have u111 := (R (R u127 (R (R (R (R Z3263 u95 95) u119 119) u123 123) u125 125) 127) u128 128)
  have u2 := Z3893
  have u66 := Z3894
  have u62 := (R u63 (R u61 (R u45 Z3127 45) 61) 63)
  have u57 := (R u63 (R u61 (R u45 Z3136 45) 61) 63)
  have u29 := (R u63 (R u61 (R u45 Z3140 45) 61) 63)
  have good : Claims4 f s2084689 := ⟨⟨⟨⟨⟨⟨(R u1 Z12 1),(R Z4018 u29 29),(R u1 Z12 1),(R u1 Z12 1)⟩,(R u82 Z910 82),(R u98 Z1944 98),Z3013⟩,⟨⟨Z310,(R Z4111 u57 57),Z310,Z310⟩,(R (R Z1177 u95 95) u119 119),(R u98 Z2152 98),Z3505⟩,⟨(R Z509 u66 66),Z1370,Z2368,Z3789⟩,⟨Z647,(R u98 Z1737 98),Z2681,Z3938⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4038,(R u65 Z116 65),(R u65 Z116 65)⟩,(R Z965 u84 84),Z2011,(R (R Z3120 u123 123) u128 128)⟩,⟨⟨Z342,Z4139,Z342,Z342⟩,Z1212,(R u111 Z2203 111),Z3579⟩,⟨Z541,Z1407,(R u127 (R u111 Z2428 111) 127),Z3832⟩,⟨Z700,Z1782,Z2753,Z3957⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u84 84),(R Z4058 u29 29),(R (R Z190 u66 66) u84 84),(R (R Z190 u66 66) u84 84)⟩,(R u117 Z1059 117),Z2043,Z3325⟩,⟨⟨Z393,(R Z4164 u62 62),Z393,Z393⟩,Z1280,Z2247,Z3639⟩,⟨Z562,(R (R Z1495 u95 95) u125 125),(R u117 Z2525 117),Z3898⟩,⟨(R (R (R Z748 u16 16) u31 31) u47 47),(R u98 Z1826 98),(R (R Z2880 u55 55) u64 64),Z3975⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z4078 u62 62) u96 96),(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1109 82),Z2064,Z3437⟩,⟨(R u65 Z440 65),(R u82 Z1323 82),Z2271,Z3726⟩,⟨Z608,(R Z1547 u96 96),Z2623,Z3918⟩,⟨Z821,(R u117 Z1894 117),(R (R Z2959 u123 123) u125 125),Z3994⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4023,(R u65 Z25 65),(R u65 Z25 65)⟩,Z917,Z1958,Z3071⟩,⟨⟨Z317,Z4116,Z317,Z317⟩,Z1182,(R u98 Z2160 98),Z3524⟩,⟨Z519,(R (R Z1390 u95 95) u123 123),Z2374,Z3799⟩,⟨Z658,(R u98 (R (R Z1745 u66 66) u97 97) 98),(R Z2696 u84 84),Z3942⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4043,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u18 Z972 18),Z2017,Z3222⟩,⟨⟨Z348,(R Z4147 u57 57),Z348,Z348⟩,(R (R Z1230 u84 84) u96 96),Z2223,Z3603⟩,⟨Z545,Z1418,(R (R Z2456 u47 47) u64 64),Z3858⟩,⟨Z706,(R Z1795 u97 97),(R u117 Z2783 117),Z3961⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z4063 u29 29),(R u1 Z200 1),(R u1 Z200 1)⟩,(R u117 Z1069 117),Z2047,Z3335⟩,⟨Z397,Z1288,Z2255,Z3651⟩,⟨Z574,(R (R Z1499 u95 95) u125 125),(R u34 (R u18 Z2560 18) 34),(R Z3902 u29 29)⟩,⟨(R u111 Z757 111),(R u98 Z1836 98),Z2897,(R Z3980 u62 62)⟩⟩,⟨⟨⟨Z247,Z4087,Z247,Z247⟩,(R u82 Z1119 82),Z2100,Z3460⟩,⟨(R u65 Z447 65),(R u82 Z1331 82),(R u61 (R u45 Z2286 45) 61),Z3756⟩,⟨Z614,(R (R (R Z1629 u16 16) u31 31) u64 64),(R (R Z2642 u119 119) u123 123),Z3923⟩,⟨(R u18 (R u1 Z833 1) 18),(R u34 Z1916 34),Z2965,Z4004⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4028,(R u65 Z31 65),(R u65 Z31 65)⟩,Z935,(R (R Z1983 u47 47) u55 55),(R (R Z3094 u59 59) u64 64)⟩,⟨⟨Z329,(R Z4121 u57 57),Z329,Z329⟩,Z1190,Z2170,Z3542⟩,⟨Z525,Z1395,(R Z2378 u109 109),Z3816⟩,⟨(R Z669 u109 109),Z1763,(R u117 Z2733 117),(R Z3946 u96 96)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4048,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z985 18),Z2025,(R (R Z3226 u125 125) u128 128)⟩,⟨⟨(R Z377 u16 16),(R Z4151 u62 62),(R Z377 u16 16),(R Z377 u16 16)⟩,Z1262,Z2228,Z3617⟩,⟨Z550,Z1436,(R u111 Z2462 111),Z3864⟩,⟨Z719,(R u34 Z1800 34),Z2793,(R Z3965 u29 29)⟩⟩,⟨⟨⟨(R u1 Z213 1),(R Z4068 u96 96),(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1087 18),Z2054,Z3359⟩,⟨Z403,(R u18 Z1299 18),Z2259,Z3686⟩,⟨Z594,(R (R Z1525 u29 29) u62 62),(R u98 (R u82 Z2586 82) 98),Z3907⟩,⟨(R Z771 u95 95),(R u98 Z1840 98),(R (R Z2906 u119 119) u128 128),Z3984⟩⟩,⟨⟨⟨Z287,Z4099,Z287,Z287⟩,Z1129,Z2117,Z3465⟩,⟨Z455,Z1341,(R (R u45 Z2298 45) u47 47),Z3762⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2652,Z3928⟩,⟨(R u82 (R u65 Z859 65) 82),(R u34 Z1923 34),Z2995,Z4010⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4033 u62 62),(R u1 Z99 1),(R u1 Z99 1)⟩,Z961,(R u111 Z1993 111),Z3113⟩,⟨⟨Z333,Z4134,Z333,Z333⟩,Z1199,(R (R Z2196 u47 47) u59 59),Z3572⟩,⟨Z531,Z1401,(R u127 (R u111 Z2416 111) 127),Z3828⟩,⟨(R Z693 u16 16),Z1778,(R (R (R u117 Z2748 117) u119 119) u125 125),Z3952⟩⟩,⟨⟨⟨Z172,(R Z4053 u29 29),Z172,Z172⟩,Z1051,Z2031,Z3318⟩,⟨⟨Z384,Z4156,Z384,Z384⟩,Z1271,Z2233,Z3632⟩,⟨Z558,Z1478,(R u111 Z2470 111),Z3881⟩,⟨Z723,(R u34 Z1811 34),Z2805,Z3970⟩⟩,⟨⟨⟨(R u65 Z227 65),(R Z4073 u96 96),(R u65 Z227 65),(R u65 Z227 65)⟩,(R u18 Z1095 18),Z2058,Z3418⟩,⟨(R u1 Z417 1),(R u18 Z1308 18),Z2266,Z3719⟩,⟨Z599,Z1535,(R (R Z2615 u55 55) u59 59),Z3914⟩,⟨Z812,(R u45 Z1854 45),Z2946,(R Z3988 u96 96)⟩⟩,⟨⟨⟨(R Z298 u66 66),Z4106,(R Z298 u66 66),(R Z298 u66 66)⟩,(R (R Z1153 u31 31) u55 55),(R u34 Z2137 34),Z3491⟩,⟨Z488,(R (R Z1364 u31 31) u59 59),(R u45 Z2333 45),Z3773⟩,⟨(R u45 Z631 45),(R u34 Z1723 34),Z2670,Z3933⟩,⟨(R u18 Z890 18),(R u98 Z1937 98),Z3003,Z4014⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z14 1),(R Z4019 u96 96),(R u1 Z14 1),(R u1 Z14 1)⟩,(R u82 Z912 82),(R u98 Z1948 98),Z3015⟩,⟨⟨Z314,Z4112,Z314,Z314⟩,(R (R Z1179 u95 95) u119 119),(R u98 Z2154 98),Z3506⟩,⟨(R Z510 u66 66),Z1375,Z2369,Z3791⟩,⟨Z650,(R u98 Z1739 98),Z2690,(R Z3939 u62 62)⟩⟩,⟨⟨⟨(R u65 Z117 65),Z4039,(R u65 Z117 65),(R u65 Z117 65)⟩,(R Z966 u84 84),Z2013,(R (R Z3122 u123 123) u128 128)⟩,⟨⟨Z343,(R Z4140 u62 62),Z343,Z343⟩,Z1218,(R u111 Z2207 111),Z3582⟩,⟨Z542,Z1411,(R u111 (R Z2430 u109 109) 111),Z3848⟩,⟨Z701,Z1791,(R (R Z2778 u53 53) u62 62),(R Z3958 u57 57)⟩⟩,⟨⟨⟨(R (R Z191 u66 66) u84 84),(R Z4059 u29 29),(R (R Z191 u66 66) u84 84),(R (R Z191 u66 66) u84 84)⟩,Z1063,Z2044,Z3327⟩,⟨⟨Z394,(R Z4165 u57 57),Z394,Z394⟩,Z1282,Z2249,Z3641⟩,⟨Z563,(R (R Z1496 u95 95) u125 125),(R Z2538 u97 97),Z3899⟩,⟨(R (R (R Z749 u16 16) u31 31) u47 47),(R u98 Z1827 98),(R (R Z2881 u55 55) u64 64),Z3977⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4079,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1113 82),(R u45 Z2065 45),Z3439⟩,⟨(R u65 Z441 65),(R u82 Z1325 82),(R u61 (R u45 Z2282 45) 61),Z3729⟩,⟨Z610,(R Z1552 u96 96),Z2624,Z3919⟩,⟨(R Z826 u96 96),(R (R Z1900 u97 97) u109 109),(R (R Z2960 u123 123) u125 125),Z3995⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4025,(R u65 Z26 65),(R u65 Z26 65)⟩,Z922,Z1971,Z3091⟩,⟨⟨Z318,Z4117,Z318,Z318⟩,Z1184,(R u98 Z2161 98),Z3536⟩,⟨Z521,(R (R Z1392 u95 95) u123 123),Z2375,Z3800⟩,⟨(R Z666 u109 109),Z1746,(R Z2697 u84 84),Z3943⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4044,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z981 18),Z2019,Z3223⟩,⟨⟨Z350,(R Z4148 u57 57),Z350,Z350⟩,(R (R Z1234 u84 84) u96 96),Z2224,Z3613⟩,⟨Z546,Z1423,(R (R (R Z2458 u16 16) u47 47) u64 64),Z3860⟩,⟨Z707,(R Z1796 u97 97),(R u117 Z2787 117),Z3962⟩⟩,⟨⟨⟨(R u1 Z205 1),(R (R Z4064 u29 29) u62 62),(R u1 Z205 1),(R u1 Z205 1)⟩,Z1070,Z2051,Z3337⟩,⟨Z400,(R u18 Z1290 18),Z2256,Z3680⟩,⟨(R Z588 u16 16),Z1500,(R u34 (R u18 Z2561 18) 34),(R Z3903 u96 96)⟩,⟨(R u111 Z759 111),(R u98 Z1837 98),Z2898,Z3981⟩⟩,⟨⟨⟨Z275,Z4091,Z275,Z275⟩,(R u82 Z1120 82),Z2106,Z3462⟩,⟨(R u65 Z449 65),(R u82 Z1332 82),(R u61 (R u45 Z2293 45) 61),Z3758⟩,⟨Z615,(R (R (R Z1630 u16 16) u31 31) u64 64),(R (R Z2645 u119 119) u123 123),(R Z3924 u29 29)⟩,⟨(R u18 (R u1 Z836 1) 18),(R u34 Z1917 34),(R (R Z2990 u57 57) u62 62),Z4005⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4030,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z938,(R (R Z1984 u47 47) u55 55),(R (R Z3096 u59 59) u64 64)⟩,⟨⟨Z330,Z4122,Z330,Z330⟩,Z1191,(R (R Z2191 u47 47) u59 59),Z3543⟩,⟨Z528,Z1398,(R Z2379 u109 109),Z3817⟩,⟨(R Z670 u109 109),Z1766,(R u117 Z2736 117),Z3947⟩⟩,⟨⟨⟨Z139,(R Z4049 u62 62),Z139,Z139⟩,(R u18 Z986 18),Z2026,(R (R Z3227 u125 125) u128 128)⟩,⟨⟨(R Z378 u16 16),(R Z4152 u62 62),(R Z378 u16 16),(R Z378 u16 16)⟩,Z1265,Z2229,Z3618⟩,⟨Z554,(R (R Z1441 u84 84) u96 96),(R u111 Z2463 111),Z3866⟩,⟨Z720,(R u34 Z1801 34),Z2794,(R Z3966 u96 96)⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z4070 u96 96),(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1089 18),Z2055,Z3395⟩,⟨Z404,(R u18 Z1302 18),Z2261,Z3688⟩,⟨Z596,Z1532,(R u98 (R u82 Z2587 82) 98),Z3909⟩,⟨Z804,(R u98 Z1841 98),(R (R Z2907 u119 119) u128 128),(R Z3985 u29 29)⟩⟩,⟨⟨⟨Z288,(R Z4101 u62 62),Z288,Z288⟩,Z1135,(R u34 Z2126 34),Z3467⟩,⟨Z459,Z1343,Z2329,Z3763⟩,⟨Z619,(R u34 (R u1 Z1668 1) 34),Z2653,Z3929⟩,⟨(R u82 (R u65 Z862 65) 82),(R u34 Z1924 34),Z2997,(R Z4011 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),(R Z4034 u29 29),(R u1 Z100 1),(R u1 Z100 1)⟩,Z962,(R u111 Z1995 111),Z3117⟩,⟨⟨Z334,Z4135,Z334,Z334⟩,Z1200,(R u111 Z2197 111),Z3575⟩,⟨Z532,Z1403,(R u127 (R u111 Z2418 111) 127),Z3829⟩,⟨(R Z694 u16 16),Z1779,(R (R (R u117 Z2750 117) u119 119) u125 125),Z3953⟩⟩,⟨⟨⟨Z176,(R Z4054 u29 29),Z176,Z176⟩,(R u117 Z1053 117),Z2033,Z3319⟩,⟨⟨Z386,(R Z4157 u62 62),Z386,Z386⟩,Z1273,Z2235,Z3633⟩,⟨Z559,Z1479,(R Z2487 u128 128),Z3895⟩,⟨Z724,(R u34 Z1812 34),Z2859,Z3972⟩⟩,⟨⟨⟨(R u65 Z231 65),(R Z4075 u96 96),(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1103 82),Z2059,Z3424⟩,⟨(R u1 Z423 1),(R u82 Z1316 82),Z2267,Z3721⟩,⟨Z603,Z1536,(R (R Z2616 u55 55) u59 59),(R Z3915 u57 57)⟩,⟨Z814,(R u45 Z1867 45),Z2947,Z3989⟩⟩,⟨⟨⟨Z300,Z4107,Z300,Z300⟩,(R (R Z1154 u31 31) u55 55),(R u98 Z2145 98),Z3493⟩,⟨Z497,(R (R Z1366 u31 31) u59 59),Z2342,Z3774⟩,⟨(R u45 Z633 45),(R u34 (R Z1729 u2 2) 34),Z2673,Z3934⟩,⟨(R u18 (R Z900 u2 2) 18),(R u98 Z1938 98),Z3004,(R Z4015 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4020,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,(R u82 Z914 82),(R u98 Z1949 98),Z3016⟩,⟨⟨Z315,(R Z4113 u62 62),Z315,Z315⟩,(R (R Z1180 u95 95) u119 119),(R u98 Z2157 98),Z3517⟩,⟨Z512,Z1381,Z2370,Z3792⟩,⟨Z652,(R u98 Z1740 98),Z2694,Z3940⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4041,(R u65 Z118 65),(R u65 Z118 65)⟩,(R Z967 u84 84),Z2014,Z3220⟩,⟨⟨Z345,Z4145,Z345,Z345⟩,Z1224,(R u111 Z2209 111),Z3586⟩,⟨Z543,Z1412,Z2435,Z3849⟩,⟨Z704,Z1792,(R u117 Z2781 117),Z3959⟩⟩,⟨⟨⟨Z194,(R Z4061 u29 29),Z194,Z194⟩,(R u117 Z1064 117),Z2045,Z3328⟩,⟨⟨Z395,(R (R Z4166 u57 57) u62 62),Z395,Z395⟩,Z1285,Z2252,Z3644⟩,⟨Z564,(R (R Z1497 u95 95) u125 125),(R u34 (R u18 Z2551 18) 34),Z3900⟩,⟨(R (R Z750 u31 31) u47 47),(R u98 Z1828 98),(R (R Z2883 u55 55) u64 64),(R Z3978 u57 57)⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4081,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1114 82),(R u45 Z2077 45),Z3451⟩,⟨(R u65 Z443 65),(R u82 Z1328 82),(R u45 Z2283 45),Z3733⟩,⟨Z612,Z1617,Z2630,Z3921⟩,⟨(R Z827 u96 96),Z1905,(R (R Z2961 u123 123) u125 125),Z3996⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4026,(R u65 Z28 65),(R u65 Z28 65)⟩,Z924,(R (R Z1979 u47 47) u55 55),(R (R Z3092 u59 59) u64 64)⟩,⟨⟨Z320,Z4118,Z320,Z320⟩,Z1186,(R u98 Z2163 98),Z3539⟩,⟨Z522,(R (R Z1393 u95 95) u123 123),(R Z2376 u109 109),Z3810⟩,⟨(R Z667 u109 109),Z1751,(R Z2699 u84 84),Z3944⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4046,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z983 18),Z2020,(R (R Z3224 u125 125) u128 128)⟩,⟨⟨Z351,Z4149,Z351,Z351⟩,Z1235,Z2226,Z3614⟩,⟨Z547,Z1424,(R (R (R Z2459 u16 16) u47 47) u64 64),Z3861⟩,⟨Z713,(R Z1798 u97 97),(R u117 Z2788 117),Z3963⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z4065 u96 96),(R u1 Z206 1),(R u1 Z206 1)⟩,Z1076,Z2052,Z3339⟩,⟨Z401,(R u18 Z1293 18),Z2257,Z3683⟩,⟨(R Z590 u16 16),Z1512,(R u98 (R u82 Z2577 82) 98),Z3904⟩,⟨(R u111 Z763 111),(R u98 Z1838 98),Z2901,Z3982⟩⟩,⟨⟨⟨Z276,Z4095,Z276,Z276⟩,(R u82 Z1121 82),(R (R Z2112 u97 97) u109 109),Z3463⟩,⟨(R u65 Z450 65),(R u82 Z1334 82),(R u61 (R u45 Z2295 45) 61),Z3760⟩,⟨Z616,(R (R (R Z1631 u16 16) u31 31) u64 64),(R (R Z2646 u119 119) u123 123),(R Z3925 u96 96)⟩,⟨(R u18 (R u1 Z838 1) 18),(R u34 Z1918 34),Z2992,Z4006⟩⟩⟩,⟨⟨⟨⟨Z88,(R Z4031 u57 57),Z88,Z88⟩,Z941,(R u111 Z1986 111),Z3111⟩,⟨⟨Z331,(R Z4123 u62 62),Z331,Z331⟩,Z1192,(R (R Z2193 u47 47) u59 59),Z3560⟩,⟨Z529,Z1399,(R Z2380 u109 109),Z3823⟩,⟨Z671,Z1769,(R u117 Z2745 117),Z3949⟩⟩,⟨⟨⟨Z141,(R (R Z4050 u29 29) u96 96),Z141,Z141⟩,Z1023,Z2028,(R Z3228 u125 125)⟩,⟨⟨Z380,Z4154,Z380,Z380⟩,Z1267,Z2230,Z3619⟩,⟨Z555,(R (R Z1442 u84 84) u96 96),(R u111 Z2465 111),Z3868⟩,⟨Z721,(R u34 Z1802 34),Z2795,Z3967⟩⟩,⟨⟨⟨(R u65 Z225 65),(R Z4071 u96 96),(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1093 18),Z2056,Z3397⟩,⟨Z405,(R u18 Z1303 18),Z2262,Z3691⟩,⟨Z597,Z1533,Z2594,Z3910⟩,⟨Z805,Z1850,(R (R Z2909 u119 119) u128 128),(R Z3986 u29 29)⟩⟩,⟨⟨⟨Z293,Z4103,Z293,Z293⟩,(R Z1150 u31 31),(R u34 Z2128 34),Z3488⟩,⟨(R Z483 u2 2),Z1349,(R u45 Z2330 45),Z3764⟩,⟨Z620,(R u34 (R u1 Z1669 1) 34),Z2655,Z3931⟩,⟨(R u82 (R u65 Z864 65) 82),(R u98 Z1932 98),Z2998,(R Z4012 u57 57)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),(R Z4035 u96 96),(R u1 Z102 1),(R u1 Z102 1)⟩,Z963,(R u111 Z1999 111),(R (R Z3118 u123 123) u128 128)⟩,⟨⟨Z336,Z4137,Z336,Z336⟩,Z1202,Z2198,Z3577⟩,⟨Z536,Z1404,(R u127 (R u111 Z2425 111) 127),Z3830⟩,⟨(R Z695 u16 16),Z1780,(R (R u117 Z2751 117) u125 125),Z3954⟩⟩,⟨⟨⟨Z185,(R Z4056 u29 29),Z185,Z185⟩,Z1057,Z2040,Z3321⟩,⟨⟨Z388,(R Z4162 u57 57),Z388,Z388⟩,Z1274,Z2240,Z3635⟩,⟨Z560,Z1481,Z2488,Z3896⟩,⟨(R (R Z746 u16 16) u47 47),(R u34 Z1814 34),Z2875,Z3973⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z4076 u57 57) u96 96),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1107 82),Z2060,Z3432⟩,⟨(R u65 Z434 65),(R u82 Z1319 82),Z2268,Z3722⟩,⟨Z604,Z1545,(R (R Z2619 u55 55) u59 59),Z3916⟩,⟨Z816,(R u117 Z1881 117),Z2948,Z3991⟩⟩,⟨⟨⟨Z308,Z4108,Z308,Z308⟩,(R (R Z1155 u31 31) u55 55),(R u98 Z2148 98),Z3495⟩,⟨Z498,(R (R Z1367 u31 31) u59 59),Z2344,Z3784⟩,⟨Z645,(R u98 Z1735 98),Z2678,Z3936⟩,⟨(R u82 Z902 82),(R u98 Z1942 98),Z3007,(R Z4016 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),Z4022,(R u65 Z24 65),(R u65 Z24 65)⟩,(R (R u82 (R Z916 u66 66) 82) u84 84),(R u98 Z1950 98),Z3017⟩,⟨⟨Z316,Z4115,Z316,Z316⟩,(R (R Z1181 u95 95) u119 119),(R u98 Z2158 98),Z3521⟩,⟨Z518,(R (R Z1389 u95 95) u123 123),Z2371,Z3794⟩,⟨Z656,(R u98 Z1742 98),(R Z2695 u84 84),Z3941⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4042,(R u65 Z125 65),(R u65 Z125 65)⟩,(R u18 Z971 18),Z2016,Z3221⟩,⟨⟨Z346,Z4146,Z346,Z346⟩,(R (R Z1229 u84 84) u96 96),(R Z2220 u123 123),Z3602⟩,⟨Z544,Z1413,Z2446,Z3854⟩,⟨Z705,(R Z1794 u97 97),(R u117 Z2782 117),(R Z3960 u62 62)⟩⟩,⟨⟨⟨(R u1 Z199 1),(R (R Z4062 u29 29) u57 57),(R u1 Z199 1),(R u1 Z199 1)⟩,(R u117 Z1065 117),Z2046,Z3333⟩,⟨⟨Z396,(R Z4167 u62 62),Z396,Z396⟩,Z1286,Z2253,Z3645⟩,⟨Z565,(R Z1498 u125 125),(R u34 (R u18 Z2557 18) 34),Z3901⟩,⟨(R u111 Z754 111),(R u98 Z1829 98),(R (R Z2884 u55 55) u64 64),Z3979⟩⟩,⟨⟨⟨Z244,Z4085,Z244,Z244⟩,(R u82 Z1115 82),Z2093,Z3452⟩,⟨(R u65 Z446 65),(R u82 Z1329 82),(R u61 (R u45 Z2284 45) 61),Z3741⟩,⟨Z613,(R (R Z1628 u31 31) u64 64),(R (R Z2641 u119 119) u123 123),Z3922⟩,⟨(R Z828 u96 96),(R u34 Z1910 34),(R (R Z2964 u123 123) u125 125),Z4000⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4027,(R u65 Z29 65),(R u65 Z29 65)⟩,Z934,(R (R Z1982 u47 47) u55 55),(R (R Z3093 u59 59) u64 64)⟩,⟨⟨Z328,Z4120,Z328,Z328⟩,Z1187,Z2166,Z3540⟩,⟨Z524,Z1394,(R Z2377 u109 109),Z3813⟩,⟨(R Z668 u109 109),Z1754,(R u117 Z2732 117),(R Z3945 u29 29)⟩⟩,⟨⟨⟨(R u65 Z129 65),(R Z4047 u57 57),(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z984 18),Z2021,(R (R Z3225 u125 125) u128 128)⟩,⟨⟨Z353,Z4150,Z353,Z353⟩,(R (R Z1260 u29 29) u57 57),Z2227,Z3616⟩,⟨Z548,Z1430,(R (R (R Z2460 u16 16) u47 47) u64 64),Z3863⟩,⟨Z718,Z1799,(R u117 Z2789 117),Z3964⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4067 u96 96),(R u1 Z211 1),(R u1 Z211 1)⟩,(R u18 Z1081 18),Z2053,Z3341⟩,⟨Z402,(R u18 Z1297 18),Z2258,Z3684⟩,⟨Z593,Z1514,(R u98 (R u82 Z2583 82) 98),Z3906⟩,⟨(R u111 Z765 111),(R u98 Z1839 98),Z2904,Z3983⟩⟩,⟨⟨⟨Z281,(R Z4097 u57 57),Z281,Z281⟩,Z1126,(R (R Z2115 u97 97) u109 109),Z3464⟩,⟨(R u65 Z452 65),Z1337,(R u61 (R u45 Z2296 45) 61),Z3761⟩,⟨Z617,(R u34 (R u1 Z1663 1) 34),Z2647,Z3926⟩,⟨(R u18 (R u1 Z840 1) 18),(R u34 Z1922 34),Z2994,Z4009⟩⟩⟩,⟨⟨⟨⟨(R u1 Z90 1),Z4032,(R u1 Z90 1),(R u1 Z90 1)⟩,Z960,Z1988,Z3112⟩,⟨⟨Z332,Z4133,Z332,Z332⟩,Z1197,(R (R Z2195 u47 47) u59 59),Z3561⟩,⟨Z530,Z1400,(R u127 (R u111 Z2414 111) 127),Z3826⟩,⟨Z681,Z1770,(R (R (R u117 Z2747 117) u119 119) u125 125),Z3950⟩⟩,⟨⟨⟨(R Z165 u2 2),(R Z4051 u29 29),(R Z165 u2 2),(R Z165 u2 2)⟩,(R (R Z1048 u29 29) u53 53),Z2029,Z3317⟩,⟨⟨Z383,(R Z4155 u57 57),Z383,Z383⟩,Z1268,Z2231,Z3620⟩,⟨Z557,(R (R Z1446 u84 84) u96 96),(R u111 Z2466 111),Z3875⟩,⟨Z722,(R u34 Z1810 34),Z2799,Z3969⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z4072 u96 96),(R u65 Z226 65),(R u65 Z226 65)⟩,(R u18 Z1094 18),Z2057,Z3399⟩,⟨(R u1 Z414 1),(R u18 Z1306 18),Z2265,Z3716⟩,⟨Z598,Z1534,Z2604,Z3911⟩,⟨Z808,Z1852,(R (R Z2910 u119 119) u128 128),(R Z3987 u96 96)⟩⟩,⟨⟨⟨(R Z296 u66 66),Z4105,(R Z296 u66 66),(R Z296 u66 66)⟩,(R (R Z1151 u31 31) u55 55),(R u34 Z2134 34),Z3489⟩,⟨Z486,(R (R Z1363 u31 31) u59 59),(R u45 Z2331 45),Z3765⟩,⟨(R u45 Z622 45),(R u34 Z1721 34),Z2664,Z3932⟩,⟨(R u82 (R u65 Z866 65) 82),(R u98 Z1936 98),Z3001,Z4013⟩⟩⟩,⟨⟨⟨⟨(R u65 Z115 65),Z4036,(R u65 Z115 65),(R u65 Z115 65)⟩,(R Z964 u84 84),(R Z2007 u119 119),(R (R Z3119 u123 123) u128 128)⟩,⟨⟨Z340,(R Z4138 u57 57),Z340,Z340⟩,Z1211,Z2200,Z3578⟩,⟨Z539,Z1406,(R u127 (R u111 Z2427 111) 127),Z3831⟩,⟨Z698,Z1781,(R (R (R u117 Z2752 117) u119 119) u125 125),Z3955⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u84 84),(R Z4057 u29 29),(R (R Z188 u66 66) u84 84),(R (R Z188 u66 66) u84 84)⟩,(R u117 Z1058 117),Z2041,Z3323⟩,⟨⟨Z392,Z4163,Z392,Z392⟩,Z1277,Z2242,Z3637⟩,⟨Z561,Z1490,(R (R Z2513 u53 53) u57 57),Z3897⟩,⟨(R (R (R Z747 u16 16) u31 31) u47 47),(R u34 Z1815 34),Z2878,Z3974⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4077 u96 96),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1108 82),Z2063,Z3434⟩,⟨(R u65 Z437 65),(R u82 Z1322 82),Z2269,Z3724⟩,⟨Z605,Z1546,(R (R Z2620 u55 55) u59 59),(R Z3917 u62 62)⟩,⟨Z818,(R u117 Z1888 117),Z2958,Z3993⟩⟩,⟨⟨⟨Z309,Z4110,Z309,Z309⟩,Z1156,(R u98 Z2151 98),Z3496⟩,⟨Z501,Z1369,Z2367,Z3787⟩,⟨Z646,(R u98 Z1736 98),Z2679,(R Z3937 u57 57)⟩,⟨(R u82 Z903 82),(R u98 Z1943 98),Z3010,Z4017⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
