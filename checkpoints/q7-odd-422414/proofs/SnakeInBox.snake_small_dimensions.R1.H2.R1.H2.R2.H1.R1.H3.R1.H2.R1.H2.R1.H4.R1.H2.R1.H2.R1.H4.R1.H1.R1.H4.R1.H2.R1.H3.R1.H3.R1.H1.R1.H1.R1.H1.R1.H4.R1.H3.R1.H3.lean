import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1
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
private def s1872408 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 828762948696850582) (lf 1990771) (lf 16107651184)) (node (lf 14161436819) (lf 14564270279) (lf 3195173) (lf 136355146301546)) (node (lf 18143888220177) (lf 14564368595) (lf 3506547) (lf 18143888220177)) (node (lf 8633913991695816810658) (lf 1089997568963535010) (lf 131951865233436) (lf 8633913991695816810658))) (node (node (lf 13356032135) (lf 833265998702641304) (lf 9298262528114529304756) (lf 13825212494)) (node (lf 12282159251) (lf 129206509461643) (lf 3408207) (lf 12282159251)) (node (lf 417827) (lf 119311441649815) (lf 3539325) (lf 417827)) (node (lf 97318524477583) (lf 127558852821190) (lf 14631067738) (lf 97318524477583))) (node (node (lf 95117487743115) (lf 139100905906333) (lf 2072763) (lf 133055269191766)) (node (lf 7969822190145161576584) (lf 114363102445710) (lf 3318163) (lf 7969822190145161576584)) (node (lf 100617059377319) (lf 119311441666201) (lf 128652524994576) (lf 100617059377319)) (node (lf 132503030833297) (lf 136905372803273) (lf 14631157850) (lf 132503030833297))) (node (node (lf 113811198697607) (lf 1630279) (lf 3195139) (lf 16241279072)) (node (lf 8043618171440365453450) (lf 1728595) (lf 3359083) (lf 8043618171440365453450)) (node (lf 12416589993) (lf 68725718605853) (lf 128653061865496) (lf 12416589993)) (node (lf 1482805) (lf 68727060930605) (lf 1876150) (lf 1482805)))) (node (node (node (lf 1204363) (lf 100617260679318) (lf 16309313715) (lf 13825065027)) (node (lf 954862087519273109) (lf 15638077641) (lf 3162419) (lf 138554572243056)) (node (lf 53328528777233) (lf 14832836821) (lf 3375481) (lf 53328528777233)) (node (lf 4094009387) (lf 860261) (lf 1425443) (lf 4094009387))) (node (node (lf 1812062219) (lf 102816351084699) (lf 1693419988130267192) (lf 128656685744206)) (node (lf 14429642887) (lf 1053962173398212746) (lf 3359063) (lf 14429642887)) (node (lf 1466531) (lf 118211594469526) (lf 9663963152) (lf 1466531)) (node (lf 96768768688270) (lf 1908841) (lf 15436374118) (lf 96768768688270))) (node (node (lf 43431850270727) (lf 581699) (lf 1925339) (lf 14630559834)) (node (lf 1270030489893355530) (lf 62127843434573) (lf 3473761) (lf 1270030489893355530)) (node (lf 127005875364007) (lf 1558296054712647754) (lf 138548129792016) (lf 127005875364007)) (node (lf 1080961229026295952) (lf 9150666052578913616040) (lf 15436464230) (lf 1080961229026295952))) (node (node (lf 88520417992845) (lf 47834057990151) (lf 3449251) (lf 16108003440)) (node (lf 103914654638221) (lf 50033618214931) (lf 3539307) (lf 103914654638221)) (node (lf 15637749897) (lf 1135028616763703452) (lf 10940022812) (lf 15637749897)) (node (lf 12416622771) (lf 139104396091565) (lf 16241836146) (lf 12416622771)))) (node (node (node (lf 1543626759) (lf 8120639513) (lf 68727597867123) (lf 1876035)) (node (lf 1252013892092182534) (lf 1663051) (lf 3408193) (lf 1252013892092182534)) (node (lf 6509830169) (lf 16443416725) (lf 3187075) (lf 6509830169)) (node (lf 12684992683) (lf 1908965) (lf 1523747) (lf 12684992683))) (node (node (lf 10403029131) (lf 846779546229620890) (lf 136904835801273) (lf 138552290541646)) (node (lf 1253401) (lf 8707854109071898132620) (lf 3490135) (lf 1253401)) (node (lf 1417379) (lf 66526963769431) (lf 12483428368) (lf 1417379)) (node (lf 3288702993) (lf 66527500755017) (lf 16241680498) (lf 3288702993))) (node (node (lf 9731956871) (lf 11953940565911115726914) (lf 2072701) (lf 131956025983066)) (node (lf 14698127515) (lf 53331750412305) (lf 3342691) (lf 14698127515)) (node (lf 8486322021408760414342) (lf 990912328639266970) (lf 12215058456) (lf 8486322021408760414342)) (node (lf 102816619602099) (lf 1630362445917470762) (lf 16644423800) (lf 102816619602099))) (node (node (lf 1204243) (lf 118211393151111) (lf 3211535) (lf 16913309820)) (node (lf 10805764239) (lf 133605361377491) (lf 3441009) (lf 10805764239)) (node (lf 96218878664843) (lf 1585320401323032608) (lf 10469531676) (lf 96218878664843)) (node (lf 12685090997) (lf 1657386792527724592) (lf 13825949774) (lf 12685090997)))) (node (node (node (lf 11208351879) (lf 101717107875993) (lf 68727597867093) (lf 16241279043)) (node (lf 12282175639) (lf 50033081278475) (lf 3178821) (lf 12282175639)) (node (lf 10805780625) (lf 1540279456911474710) (lf 3416479) (lf 10805780625)) (node (lf 15906250925) (lf 1612345848116297798) (lf 13825761358) (lf 15906250925))) (node (node (lf 11476885643) (lf 68723570745373) (lf 136904768684216) (lf 15369683030)) (node (lf 119309428007061) (lf 1504246261309030414) (lf 3440987) (lf 119309428007061)) (node (lf 1482925) (lf 66526963769369) (lf 119856431841296) (lf 1482925)) (node (lf 132503030849709) (lf 108807751488355205353373736) (lf 1523886) (lf 132503030849709))) (node (node (lf 13892706443) (lf 1745101) (lf 1711436585126035516) (lf 1876064)) (node (lf 14698111123) (lf 114912858316945) (lf 3457383) (lf 14698111123)) (node (lf 11879653543) (lf 68725987057755) (lf 117657945423896) (lf 11879653543)) (node (lf 133603213631667) (lf 1941613) (lf 13825917006) (lf 133603213631667))) (node (node (lf 12013723795) (lf 1035941177416278150) (lf 3277083) (lf 136354877866086)) (node (lf 10738679950) (lf 981902380739747986) (lf 3359091) (lf 10738679950)) (node (lf 102816082649227) (lf 63229100089443) (lf 10469769244) (lf 102816082649227)) (node (lf 101717107957927) (lf 132506990739664) (lf 1523813) (lf 101717107957927))))) (node (node (node (node (lf 1138823) (lf 101167352135846) (lf 1666395641519816786) (lf 16241868914)) (node (lf 7748434236364146507923) (lf 15638012103) (lf 3309861) (lf 138554169589866)) (node (lf 2214830105) (lf 14832804051) (lf 3539315) (lf 2214830105)) (node (lf 8633859947400709554314) (lf 1089999767986790562) (lf 133051376877596) (lf 8633859947400709554314))) (node (node (lf 900812294115631238) (lf 1116994424494424216) (lf 9298276040562678857908) (lf 13825253454)) (node (lf 14429642899) (lf 1053962173398221003) (lf 3440975) (lf 14429642899)) (node (lf 811043) (lf 118761685926086) (lf 3383707) (lf 811043)) (node (lf 96218744414351) (lf 127558852821158) (lf 1335392) (lf 96218744414351))) (node (node (lf 95118293049483) (lf 1135011022027194524) (lf 1990891) (lf 136353804124246)) (node (lf 1269787) (lf 113813011087502) (lf 3375457) (lf 1269787)) (node (lf 127005338443943) (lf 136903762043033) (lf 131951059927056) (lf 127005338443943)) (node (lf 132503030800529) (lf 136905372803241) (lf 1425504) (lf 132503030800529))) (node (node (lf 13892968591) (lf 47834058006599) (lf 3227907) (lf 16643981408)) (node (lf 1286173) (lf 50033618231379) (lf 3391851) (lf 1286173)) (node (lf 15637815465) (lf 68725987057693) (lf 133051108442136) (lf 15637815465)) (node (lf 7852171315) (lf 139104396091627) (lf 15436529766) (lf 7852171315)))) (node (node (node (lf 1335435) (lf 1515577) (lf 16309182643) (lf 14362001475)) (node (lf 1237015) (lf 14027399305) (lf 3277107) (lf 136355683172466)) (node (lf 6509830173) (lf 16443449557) (lf 3408249) (lf 6509830173)) (node (lf 7315234859) (lf 893029) (lf 1425571) (lf 7315234859))) (node (node (lf 2885804043) (lf 12550824107) (lf 1693419988130136120) (lf 131955220676686)) (node (lf 14429905047) (lf 7315496973) (lf 3408215) (lf 14429905047)) (node (lf 1859747) (lf 1777753) (lf 10939924496) (lf 1859747)) (node (lf 96768768655502) (lf 66528037642343) (lf 15704809578) (lf 96768768655502))) (node (node (lf 1215980696489771014) (lf 614467) (lf 1925307) (lf 15369715802)) (node (lf 10537361555) (lf 53331750412361) (lf 3490145) (lf 10537361555)) (node (lf 127005338427527) (lf 1558296054712647706) (lf 85772107743256) (lf 127005338427527)) (node (lf 1080961228892078224) (lf 1925227) (lf 15704899690) (lf 1080961228892078224))) (node (node (lf 114909770817679) (lf 56630151012359) (lf 3482023) (lf 16241279077)) (node (lf 8117414155484147122316) (lf 63227757748243) (lf 3285391) (lf 8117414155484147122316)) (node (lf 1400875) (lf 1135028616763637916) (lf 11678220316) (lf 1400875)) (node (lf 12685058227) (lf 9298240007368016167116) (lf 16644489336) (lf 12685058227)))) (node (node (node (lf 4764852231) (lf 11511308765289616048152) (lf 66528306159669) (lf 15435874371)) (node (lf 10268893331) (lf 50033081294923) (lf 3473729) (lf 10268893331)) (node (lf 6509830161) (lf 1761367) (lf 3219847) (lf 6509830161)) (node (lf 11611234445) (lf 1941733) (lf 1523875) (lf 11611234445))) (node (node (lf 13624254603) (lf 1548349) (lf 136905574121688) (lf 119861129461846)) (node (lf 48929945346069) (lf 1695823) (lf 3539287) (lf 48929945346069)) (node (lf 1482915) (lf 53332287348761) (lf 9664225296) (lf 1482915)) (node (lf 3288670225) (lf 66527500754985) (lf 16644333688) (lf 3288670225))) (node (node (lf 11745239183) (lf 1679561) (lf 1711436585663037532) (lf 133055537627226)) (node (lf 102814874558611) (lf 62127843434513) (lf 3359079) (lf 102814874558611)) (node (lf 3825541159) (lf 1810525) (lf 12483493912) (lf 3825541159)) (node (lf 100617462112403) (lf 1630361895557480490) (lf 16912859260) (lf 100617462112403))) (node (node (lf 5570256915) (lf 127007486173319) (lf 3244303) (lf 128658296356966)) (node (lf 10403111055) (lf 120410953375891) (lf 3457393) (lf 10403111055)) (node (lf 129204361732267) (lf 1585320401054597152) (lf 113260167282716) (lf 129204361732267)) (node (lf 12416622741) (lf 1657386792259289136) (lf 14362820694) (lf 12416622741)))) (node (node (node (lf 13355835527) (lf 136901614297257) (lf 112434528969722038816768052) (lf 16912449603)) (node (lf 14429659287) (lf 58829174300683) (lf 3293509) (lf 14429659287)) (node (lf 88521156264080) (lf 1540279456911376406) (lf 3441021) (lf 88521156264080)) (node (lf 15906349229) (lf 1612345848116297766) (lf 14362001443) (lf 15906349229))) (node (node (lf 13624369291) (lf 103916399665309) (lf 2072819) (lf 126458199326806)) (node (lf 119309428072601) (lf 1504245711217672206) (lf 3473755) (lf 119309428072601)) (node (lf 1876141) (lf 136903762043093) (lf 9664462864) (lf 1876141)) (node (lf 97318524493969) (lf 136905372803303) (lf 1425475) (lf 97318524493969))) (node (node (lf 113811198697611) (lf 1876173) (lf 1139544861982818492) (lf 15435874400)) (node (lf 12550627467) (lf 132505178595473) (lf 3506535) (lf 12550627467)) (node (lf 12416524455) (lf 53332555816989) (lf 119856968712216) (lf 12416524455)) (node (lf 133602945163411) (lf 68727060930667) (lf 14362787926) (lf 133602945163411))) (node (node (lf 14161207443) (lf 1035945575462789254) (lf 3326235) (lf 138553901154406)) (node (lf 10738647182) (lf 1089990970819895442) (lf 3391859) (lf 10738647182)) (node (lf 129205167055019) (lf 106993846205060452603936802) (lf 15369207836) (lf 129205167055019)) (node (lf 101717107957911) (lf 132506990739632) (lf 1876154) (lf 101717107957911))))) (node (node (node (node (lf 1204359) (lf 101167352135830) (lf 1666395641519816754) (lf 16644522104)) (node (lf 15944596496403) (lf 13490512009) (lf 3326245) (lf 133057014022256)) (node (lf 53328528777241) (lf 16443416787) (lf 3309941) (lf 53328528777241)) (node (lf 8633913990596238000266) (lf 1876069) (lf 136349911810076) (lf 8633913990596238000266))) (node (node (lf 900812294652502150) (lf 12685107379) (lf 2039929) (lf 15369617486)) (node (lf 118209782145171) (lf 981897982156300426) (lf 3457359) (lf 118209782145171)) (node (lf 1368227) (lf 118761685926038) (lf 83572547584016) (lf 1368227)) (node (lf 792729753094504590) (lf 127558852591782) (lf 1876003) (lf 792729753094504590))) (node (node (lf 1171471) (lf 499769) (lf 1990875) (lf 138552827412566)) (node (lf 50029725442067) (lf 1712209) (lf 3408225) (lf 50029725442067)) (node (lf 127005875314855) (lf 977398781112287384) (lf 133050571571216) (lf 127005875314855)) (node (lf 797232803100295312) (lf 8855486620552901755048) (lf 1425509) (lf 797232803100295312))) (node (node (lf 7600842263877932630150) (lf 56630151028807) (lf 3260675) (lf 16912449632)) (node (lf 85837127663781805736280084) (lf 63227623530515) (lf 3457387) (lf 85837127663781805736280084)) (node (lf 12416524425) (lf 139103053717661) (lf 136349643374616) (lf 12416524425)) (node (lf 7852204085) (lf 132507057873069) (lf 15704965226) (lf 7852204085)))) (node (node (node (lf 1335443) (lf 3825639449) (lf 1099011914909499570) (lf 14630469699)) (node (lf 47830433718291) (lf 15638143177) (lf 3211577) (lf 138554706460786)) (node (lf 2214797329) (lf 14564368533) (lf 3424633) (lf 2214797329)) (node (lf 7315234829) (lf 958565) (lf 1490979) (lf 7315234829))) (node (node (lf 5033287691) (lf 12550824091) (lf 1693419987324829752) (lf 133054732320846)) (node (lf 118209782145159) (lf 14027432139) (lf 3424599) (lf 118209782145159)) (node (lf 10773348927599370633250) (lf 48934106603545) (lf 11678122000) (lf 10773348927599370633250)) (node (lf 96218677297294) (lf 62129454243913) (lf 16107462768) (lf 96218677297294))) (node (node (lf 9731956875) (lf 680003) (lf 1794235) (lf 126458467762266)) (node (lf 10537361547) (lf 62127843434569) (lf 3514795) (lf 10537361547)) (node (lf 127005875298439) (lf 1558296054712582170) (lf 10939990040) (lf 127005875298439)) (node (lf 1466419) (lf 59930565173323) (lf 16107552880) (lf 1466419))) (node (node (lf 114910844690577) (lf 127008023060679) (lf 3547567) (lf 16242221170)) (node (lf 10805797015) (lf 63228026183699) (lf 3375473) (lf 10805797015)) (node (lf 1342096881098178570) (lf 1585320401323098192) (lf 12215091228) (lf 1342096881098178570)) (node (lf 12148170901) (lf 9298226494919463764140) (lf 16912924796) (lf 12148170901)))) (node (node (node (lf 13355786375) (lf 101717107974297) (lf 68727329415253) (lf 15704342595)) (node (lf 100615582834835) (lf 58829174317131) (lf 3522881) (lf 100615582834835)) (node (lf 10805813401) (lf 48934106587159) (lf 3375485) (lf 10805813401)) (node (lf 15906218155) (lf 2007269) (lf 1335363) (lf 15906218155))) (node (node (lf 10403045515) (lf 8389107741) (lf 136905574121656) (lf 14362083414)) (node (lf 101715631349911) (lf 1504246261309063238) (lf 3359067) (lf 101715631349911)) (node (lf 1417385) (lf 48934106505241) (lf 113259361976336) (lf 1417385)) (node (lf 7583703057) (lf 66528037642313) (lf 16912769148) (lf 7583703057))) (node (node (lf 13892722831) (lf 1745097) (lf 1711436585663037500) (lf 136354072559706)) (node (lf 102814874558603) (lf 62128917192721) (lf 3408231) (lf 102814874558603)) (node (lf 7046766631) (lf 53332555817045) (lf 10201096216) (lf 7046766631)) (node (lf 133602945179827) (lf 15772442795) (lf 1523894) (lf 133602945179827))) (node (node (lf 12013707411) (lf 127008023044231) (lf 3277079) (lf 131956831289446)) (node (lf 87971266216078) (lf 133605092909203) (lf 3482023) (lf 87971266216078)) (node (lf 102815948431499) (lf 12986944727638820388896) (lf 117658213859356) (lf 102815948431499)) (node (lf 16443187381) (lf 132507057660081) (lf 14631256154) (lf 16443187381)))) (node (node (node (lf 11208417415) (lf 136901614297241) (lf 136905641320629) (lf 117661569302606)) (node (lf 100615582834823) (lf 113813212455051) (lf 3342661) (lf 100615582834823)) (node (lf 1335331) (lf 1540278906820018198) (lf 3473789) (lf 1335331)) (node (lf 8707709976289488486540) (lf 1612345848116068390) (lf 14362632278) (lf 8707709976289488486540))) (node (node (lf 13624500363) (lf 103916399599773) (lf 2072811) (lf 128657222615126)) (node (lf 7969822190145161576596) (lf 114912858300615) (lf 3490139) (lf 7969822190145161576596)) (node (lf 1026919682631073954) (lf 119311441764505) (lf 15369109520) (lf 1026919682631073954)) (node (lf 132503030849705) (lf 136904835915977) (lf 13825851470) (lf 132503030849705))) (node (node (lf 11745222791) (lf 1876181) (lf 3162371) (lf 15704342624)) (node (lf 14698111115) (lf 941365585509941392) (lf 3539303) (lf 14698111115)) (node (lf 11342766217) (lf 68725718605909) (lf 10201333784) (lf 11342766217)) (node (lf 8929043885775664726162) (lf 68726792478765) (lf 14631223386) (lf 8929043885775664726162))) (node (node (lf 12013756563) (lf 7047094345) (lf 3522845) (lf 131957099724906)) (node (lf 10335993998) (lf 7852433491) (lf 3424627) (lf 10335993998)) (node (lf 129204361715851) (lf 133606435250403) (lf 126454307012636) (lf 129204361715851)) (node (lf 101717107859607) (lf 132506990543024) (lf 15436562534) (lf 101717107859607))))) (node (node (node (node (lf 1335431) (lf 101167352037526) (lf 1666395090623021106) (lf 16912957564)) (node (lf 954862087519248530) (lf 14564335817) (lf 3162411) (lf 136355548954736)) (node (lf 2214830097) (lf 14295916693) (lf 3252619) (lf 2214830097)) (node (lf 1417261) (lf 827491) (lf 138548935098396) (lf 1417261))) (node (node (lf 1138699) (lf 12685107355) (lf 1693419988130267224) (lf 126457662455886)) (node (lf 12282159239) (lf 1053962173263995018) (lf 3490127) (lf 12282159239)) (node (lf 1400995) (lf 118761685827734) (lf 85771570872336) (lf 1400995)) (node (lf 96768768688294) (lf 127008761233574) (lf 15435874339) (lf 96768768688294))) (node (node (lf 43431850270731) (lf 1441184869865881632) (lf 1990843) (lf 14630518874)) (node (lf 50029725442059) (lf 53331750412365) (lf 3440993) (lf 50029725442059)) (node (lf 100617059360903) (lf 1794139) (lf 136349106503696) (lf 100617059360903)) (node (lf 1080961229026328720) (lf 9150634525732254580904) (lf 1876142) (lf 1080961229026328720))) (node (node (lf 1187857) (lf 56630687948871) (lf 3350935) (lf 15436914790)) (node (lf 85837127663781805736280076) (lf 63228026216531) (lf 3506539) (lf 85837127663781805736280076)) (node (lf 15637881001) (lf 139103053652125) (lf 138548666662936) (lf 15637881001)) (node (lf 7852171285) (lf 139104127639725) (lf 16107618416) (lf 7852171285)))) (node (node (node (lf 89070240874630) (lf 3825541145) (lf 2007157) (lf 786499)) (node (lf 47830433718279) (lf 15638012041) (lf 3350935) (lf 138555109113976)) (node (lf 53328528744465) (lf 16443482325) (lf 3449251) (lf 53328528744465)) (node (lf 11879686315) (lf 1876195) (lf 1491107) (lf 11879686315))) (node (node (lf 9597722763) (lf 12550758555) (lf 136905641238713) (lf 136353267253326)) (node (lf 7896026202252887867526) (lf 15906480331) (lf 3473751) (lf 7896026202252887867526)) (node (lf 1384611) (lf 53332287348809) (lf 12214992912) (lf 1384611)) (node (lf 1450033) (lf 62129454243881) (lf 16241279011) (lf 1450033))) (node (node (lf 96216999387275) (lf 811075) (lf 1135040162709586106) (lf 128657491050586)) (node (lf 12550643867) (lf 62128917192783) (lf 3539297) (lf 12550643867)) (node (lf 8486285992611741450374) (lf 1558295504352788506) (lf 11678187544) (lf 8486285992611741450374)) (node (lf 1378130076700524562) (lf 1630362445917470794) (lf 16241770610) (lf 1378130076700524562))) (node (node (lf 7674638247921714299016) (lf 127008023109831) (lf 3383707) (lf 16644874360)) (node (lf 10805797007) (lf 118211795902611) (lf 3408241) (lf 10805797007)) (node (lf 102816082665643) (lf 1585320401323098144) (lf 12483526684) (lf 102816082665643)) (node (lf 16443154611) (lf 1657386792527921232) (lf 1523779) (lf 16443154611)))) (node (node (node (lf 10134610055) (lf 136901614297269) (lf 68727329415221) (lf 16107044931)) (node (lf 10268893319) (lf 58829979639883) (lf 3547567) (lf 10268893319)) (node (lf 10805813393) (lf 1540279456911474758) (lf 3391869) (lf 10805813393)) (node (lf 12685025453) (lf 1892455) (lf 13825064995) (lf 12685025453))) (node (node (lf 11476787339) (lf 68723570810909) (lf 136905573990584) (lf 14362124374)) (node (lf 119307817394327) (lf 1504246261309063182) (lf 3391835) (lf 119307817394327)) (node (lf 1482921) (lf 66526426882073) (lf 117657408552976) (lf 1482921)) (node (lf 97318524526737) (lf 66528037642281) (lf 1491118) (lf 97318524526737))) (node (node (lf 11745222795) (lf 1876169) (lf 1711436585662906428) (lf 138553095848026)) (node (lf 12550627475) (lf 132505178595533) (lf 3424615) (lf 12550627475)) (node (lf 7046897705) (lf 53332555817037) (lf 113259898847256) (lf 7046897705)) (node (lf 102816619585683) (lf 1062978719843958954) (lf 1491011) (lf 102816619585683))) (node (node (lf 10403111059) (lf 963883583378350214) (lf 3244315) (lf 133056342933606)) (node (lf 10738679958) (lf 133605361344659) (lf 3506545) (lf 10738679958)) (node (lf 129205167038635) (lf 1859683) (lf 119857237147676) (lf 129205167038635)) (node (lf 16443220149) (lf 132506789224625) (lf 1523808) (lf 16443220149)))) (node (node (node (lf 13355901063) (lf 136901614280857) (lf 139104933028021) (lf 119860592590926)) (node (lf 118209782161559) (lf 129207314800843) (lf 3359055) (lf 118209782161559)) (node (lf 352291) (lf 119311441748119) (lf 3506557) (lf 352291)) (node (lf 97318524510375) (lf 1612345298024710182) (lf 14630469667) (lf 97318524510375))) (node (node (lf 7453250302387237781643) (lf 139100906021021) (lf 2072795) (lf 131955757547606)) (node (lf 7969822186296669536392) (lf 114363102478478) (lf 3539291) (lf 7969822186296669536392)) (node (lf 1368103) (lf 136903762043081) (lf 126453501706256) (lf 1368103)) (node (lf 132503030849681) (lf 136904835915945) (lf 14362722390) (lf 132503030849681))) (node (node (lf 13892706439) (lf 125358554317000) (lf 3187075) (lf 16107044960)) (node (lf 14698373275) (lf 1080978823225868432) (lf 3309929) (lf 14698373275)) (node (lf 15637749927) (lf 68725718605901) (lf 126454038577176) (lf 15637749927)) (node (lf 8929061900174174208146) (lf 68727060930637) (lf 1491040) (lf 8929061900174174208146))) (node (node (lf 14161240211) (lf 14027399367) (lf 3178789) (lf 133056611369066)) (node (lf 1318945) (lf 7852433429) (lf 3473779) (lf 1318945)) (node (lf 129205167022219) (lf 1053968771944571042) (lf 128653330300956) (lf 129205167022219)) (node (lf 100617327796375) (lf 132506722107568) (lf 15704997994) (lf 100617327796375))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x97a348c1b50a59 0x9fc15f4693850e 0x148c26946958586 0x196c1d586628d2f) (w 0x11b623684948d33 0x13c224ac50f0a19 0xfcc34dc50d0a1e 0xd061a0825e8d3b)) (q (w 0x143434fc50f098d 0x10ac351c3730d43 0x1a9e1d584268d4b 0x120a354c6970a11) (w 0x944096849b0982 0x136623584d88907 0x56c10246ab873e 0x1a4e15686928d5b))) (q (q (w 0x148c27646af8582 0x1ace0bd81ac8d63 0x6d416a869d0d4d 0x18c2dc469d8756) (w 0x1abe35782c28d6b 0x15641ad81150ae9 0xdc419883390c66 0x122235bc0ff06e6)) (q (w 0x2ac07e44898a22 0x108e0fa84228d73 0x1a4a269c6b109a5 0x5241d146938602) (w 0x145c28c84c48d77 0x1afe03180f88d7b 0x1762360c59d001d 0x3a361c5b700c6)))) (q (q (q (w 0x16dc2c786c580ae 0x16d436285d28d8f 0x1b2626684ca8d8b 0x129a252c4f50949) (w 0x148c25a44a7899a 0x3a366c4c30d97 0x16d400745a18b42 0x168e2d1800e8d9f)) (q (w 0x3342c9c593001d 0xcf619e83408da3 0xd0631080630b85 0x12a2369c50f0959) (w 0x1b5628484a98a46 0x128a36bc58f001d 0x52410446d98da6 0x176c19885ea8db7))) (q (q (w 0x12a426146dd8bbe 0x145e28c85168dbf 0x1202370c343086d 0x1206096848d0a26) (w 0x4f2246c0630351 0x4f22cec6390b3a 0x12122dac6710b6a 0x3e2233c12d08ce)) (q (w 0x24c07b448580ae 0x163c007863981ae 0x37c07e458f8baa 0x1b9617983248dc7) (w 0x1b9e02c80570b79 0x1ba609281290411 0x37c06d80d70b41 0x1bb602b80fc8dd7))))) (q (q (q (q (w 0x35c36b46ef81b6 0x18c07e46f181b6 0x1bd6291849e8de7 0x1be615c86f78986) (w 0x12ac25bc519096d 0x12ba37ec34b0df7 0xc6c1ce86ff89b2 0x1c0e0a483a48e03)) (q (w 0x1932382c1490359 0x6b2383c67705ce 0x8d42e9470982f2 0x1204109470b8ad6) (w 0x12062c5800e8427 0x3a2c5c6e9001d 0xde432e45998b32 0x1c360f680868dd3))) (q (q (w 0x16c387c1790351 0x53e092814e8e23 0xff41fd8289078d 0xe441ca84348e27) (w 0x1c5e0eb82048e2b 0x11ac2794719812a 0x16fc19885d088d7 0x19941b0864689e7)) (q (w 0x148c27045798af2 0x1c6e13982c089c3 0xa9a27ec50f09f9 0xa9e16082c3055a) (w 0x10b2156c52309f1 0x11a428d44f98a12 0xfb2234c50d08ae 0x145c28543ed8726)))) (q (q (q (w 0x148e288845c8a1b 0x135238ec51909f5 0x101c1cf84fb0a32 0x117c22e800089f7) (w 0x117e13f827a88bb 0xafa277c51709dd 0x61222fc2c308be 0x104422b471f831e)) (q (w 0x1c8e04580fc8e43 0xe06095838f0701 0x1c961ba86a10859 0xfca24fc6b1093d) (w 0x1392358c3ab05aa 0x65c0d4472789ea 0x5640d441918322 0x138e28c84e282b3))) (q (q (w 0x146616a83ab0e49 0x18c2392c40f0855 0x18c24047298822 0x3642c9472b80be) (w 0x1cbe34885cc8e5b 0x222398c3db08b1 0x22604181f3061a 0xc94399c28104f1)) (q (w 0xf6c1f847358652 0x135e28784d687e3 0xb0a287c6ad029d 0xd415f46ad84de) (w 0x7401083288e6f 0x1cee03182be8e73 0xf1a349c693064d 0x1cf61fc83fd02c6)))))) (q (q (q (q (q (w 0x108239fc2710651 0x1d06219843903ea 0x10443a1c3370855 0x72409a81c68e8b) (w 0xfcc269839c838f 0x134e0be81ac8393 0x53a3a3c0630585 0x143c104474982b6)) (q (w 0x15362a6800e8e97 0x11be237851508b1 0x94400085230931 0x4be097800e8933) (w 0x822291c04d01f1 0xea421a474d83b2 0xdfe1c7837e8e9f 0xdaa3a8c28104ed))) (q (q (w 0xdca1b4c36904b2 0x133427b436b85aa 0x1d4e0e9820489ef 0xa4e14982990931) (w 0x11be1a4846f0969 0x9225ac3db079d 0x560b28015050a 0x59618d86df06e5)) (q (w 0xd2427284f50975 0x13d614b84e587a6 0xeac19c86a30859 0x1d5613783288d47) (w 0x1cda0acc1590359 0x1b341b747378076 0x46407d47578696 0x132e27b84ca8eb3)))) (q (q (q (w 0x3d6026811901e9 0x13de1b986f70569 0x12b6256869f06dd 0x14b234fc2cf07dd) (w 0x8fc2b5475b85a2 0x8fe1ac835b0ba6 0x3f224ec49d04a1 0x1334258475d80b2)) (q (w 0x1d7e36683708963 0x1d8626386d30631 0xefc3b1c1450745 0xe8c0108276877f) (w 0x57c1e247658742 0x94624d82508ecf 0x109a24dc0b10121 0x5541dc47698d42))) (q (q (w 0xdc20aac399073e 0xdca1dcc2b70dee 0x133425e46f98df2 0x133605585b6897b) (w 0xad23b5c0df0b71 0x9bc191476d84ce 0x1dc61dd83f88edf 0xae23b9c13f0735)) (q (w 0x1d4386477584c2 0xdfe095837e8e1b 0x10820efc12903bd 0x4ac1c14421872a) (w 0x77609481dc8707 0x6120c0c1270301 0x49c0c14185824e 0x54609281508307))))) (q (q (q (q (w 0xf12211c3950845 0xe441e443c58722 0xfae1c983ea8793 0x1caa1e3c391078d) (w 0x49c38f472b80b2 0x106e1c6841a8e3f 0x5b2090c121039d 0x48c1bd416d823e)) (q (w 0x73e02b84d28247 0x2149c24b0525 0x118c000437b88c2 0x6232800088c3) (w 0x11f2096c47f0259 0x14442434463892e 0xdee289837a88cb 0x2230c50708c1))) (q (q (w 0x1304128400189d6 0x11ee247847a84a3 0x3a092c125001d 0x4ac00741338266) (w 0x47608e800e8257 0x3a093c127001d 0x4c400741298252 0x11f62ca800e8263)) (q (w 0x3a23fc5a9001d 0x16b400744878b62 0x125e2b4800e891f 0x3a260c5b3001d) (w 0x14ac00744d38b56 0x1e003813c801f 0x4f2005c00b0279 0x93c091400d801a)))) (q (q (q (w 0xe3c1c14123870e 0xe0e14b876c827b 0xffa1c3c4b70941 0xfb40cc8135078e) (w 0x111c2dc43c78e7a 0x2c003812889d7 0xec41d984828a0f 0x1403d874a8763)) (q (w 0x144e36c82ba8a23 0xfb2295c6fb069d 0x6661fc83ff0332 0xfb605380a10255) (w 0x120217cc07b05f1 0x15a6005800d000e 0x8122cac00501c1 0xca22d4c1db0142))) (q (q (w 0x28c09345ab84ea 0x12413582b88b5b 0xe1e1c383488b63 0x16ce1ed829708dd) (w 0xe641a484bd09b5 0x114a39ec29704ce 0x145c1a48403079a 0x1db625282ba879b)) (q (w 0x1dde290846d048d 0x1de605380a10901 0x10aa3bdc0190249 0xd8411a846988d2) (w 0x14407d477d8822 0x1e0605380fa8eff 0x174a3c1c4410ba5 0x1e1e22087858822))))))) (q (q (q (q (q (q (w 0xf7e1f083df0905 0xfba241c44d0b81 0xeec3b2478987b6 0x1e3600d83288f17) (w 0x15a23c7c4410b71 0x26c19245698b8e 0xd941b3825e8f23 0xd9e1ed845286cb)) (q (w 0xc9c191807b05f5 0x1e5609e83a08f27 0xfea136c26d0741 0x16aa3cbc3fd0512) (w 0x1af41b740ad815a 0xd9a3ccc4570b57 0xa0c1d143678822 0x1d841b7479b874e))) (q (q (w 0x9d613a83268ec3 0xc5a3cec07d0409 0x112c2e5479f84ce 0x95413f87928f43) (w 0x1e8e0ec82028f27 0x82410381e903bd 0x1e9e053814d0f4b 0x1dd23d4c32b086d)) (q (w 0x1dd607e8327008a 0xcee19f833b04bd 0x1d92136c3bd04d9 0x1d0219fc3a10502) (w 0x1d021dec2550782 0x5b23a0c2550512 0xe820b6c12d08ca 0x75c10444658752)))) (q (q (q (w 0x1eb610b84368f57 0xd320e2c18f0389 0x1e7a3d7c36f0d9a 0x30c07b47b185ce) (w 0x1eb620e87ac8f67 0x1e223dac4cb06e1 0x9bc1d04789859e 0xb5408483708f6f)) (q (w 0x1eee01b82be8f73 0xdba3dec4a9062d 0x141420d46a18d42 0xea41d2441b84a2) (w 0xbd405283248a0b 0x66415783f88f7f 0xabe04c82048333 0xdca245c48b0241))) (q (q (w 0xbea1f7c3ef0996 0x1ec3b747c18602 0xdca3b7c26f064e 0x12c428047698ed2) (w 0x1f1626583f28f87 0xc623e3c2d506d6 0xb9c18b47c985ce 0x1f3605080f68f97)) (q (w 0x1f3e1a486fb0639 0x1f4617384470b9d 0x10da3e9c3370ba1 0xe1c1c1441f883e) (w 0x129c27347d5852e 0x1f661dd83a08faf 0x1f6e21a830b0841 0x1e623eec3630f31))))) (q (q (q (q (w 0x3ea3ccc3630212 0xb9409047df8132 0x12240918403080a 0xf7c233812d09a2) (w 0x8e411b83b7076a 0xd9c22984270d4e 0x130c156841108ae 0x131c24a84c50a2e)) (q (w 0x8de19985be8247 0x1ee00e807b0249 0x17aa11cc271064d 0xc0435742e58422) (w 0xd9e39f8271064e 0x1784006800b0dad 0xede1ad8756876b 0x11921dac0070769))) (q (q (w 0xfd40d4442786ee 0x114e0dc81a887eb 0x2a4232c0a30dad 0xb0e02d82c288cf) (w 0x5460ac81510359 0x13463e582e70df9 0x1a9e0d5871f0359 0xbe237ec0630581)) (q (w 0x12a427c42f98602 0x1c7e16884f689f3 0x1b361b786cd0691 0x144e13385130f61) (w 0x14ae173852b0f61 0x1bee1a786fb062d 0xe721dac5e10769 0x8441d5842d0d52)))) (q (q (q (w 0x7760f781dc8d53 0x1ee191807b064d 0x7be09a81b90e25 0xc9a191c3f70351) (w 0xa7416f47e18f82 0x1f8e03c812885bf 0x1f960d680390d4d 0x1cfc3a386930581)) (q (w 0x9bc0a8469384e2 0x1f9e0a482068e7f 0x1fa609381250359 0x1a4e03180a90d25) (w 0x5423f5c0bb0235 0xb0415f826f007a 0x1c6e02f871a84df 0xe7a3f6c0a301ed))) (q (q (w 0x77c10247ef84c2 0x1e940a7813702b6 0x1fce3f083288fe3 0xdd61f884cb06e9) (w 0x13523fac3a90735 0x1fde1cf83d309c6 0xca4192801b0e65 0x1fd63fa84348ff3)) (q (w 0x1fee00c801b074d 0x1ff605380a10d81 0x2be0018009015d 0x1f8a3ffc7fd01f9) (w 0x1f8e1038203014e 0xf4222ac50d08a9 0xa0c13d43d186f2 0x9ee140827a8507)))))) (q (q (q (q (q (w 0x822286c0cd01f1 0x200e0d688018452 0x216062808501c9 0xfca402c2670571) (w 0xb3c1f7480785a6 0x202616782b687df 0x1d7e1ad875f0699 0x19b40058007090d)) (q (w 0x2c00385929017 0x17407d480d8bf6 0x4940d3480f812e 0x20460058007024e) (w 0x1dea409c3310ead 0x1dee0d481a7006a 0x17fa40ac2e70ead 0x344064817852e))) (q (q (w 0x204600688109033 0xa5c1f8849f056d 0x1ddc398449f85a6 0x206e11a810706c2) (w 0x1dea22ac4550851 0x274104481d8372 0xeac22a409d828e 0x106424c445587b6)) (q (w 0x10a414a829b04ca 0x125440482b90b62 0x1a7c27684f10dea 0xa5616883db0756) (w 0xa6e04980d701f9 0x106614b82d10ebd 0x82224cc22f0359 0x17409344f180fa)))) (q (q (q (w 0x6e40d381ab02e2 0x202605d80fa8d3f 0x1ccc3c8481f8f22 0x1a8421547338652) (w 0x64031814e9043 0xb4414b83b89047 0x9de3cd82768773 0x2096104807d0f99)) (q (w 0x209e0b0815b034d 0x1ed23bfc1190efd 0xb9c409482986b6 0x1aae35584ba9027) (w 0x20ae02283b90d85 0x99c1d487030bf9 0x125415c842d04c2 0xdcc26184c70dea))) (q (q (w 0x17c416885f30662 0x18c29885f70f22 0x3fc08c80bb008a 0x181410580f701fa) (w 0x1a9a381c5b9043a 0x1c0a416c1ad02e6 0x20be10481d70102 0x10443cc876f09e5)) (q (w 0x174c38585cf00ca 0x14220844701fa 0x14b42e885b90012 0x45405d81190ad6) (w 0x8740a785c301ee 0x20c641780050432 0xdc40da82d10c55 0x147c23686c9048e))))) (q (q (q (q (w 0x15da419c4570a42 0x1044419836306b2 0x20d61ad83b89067 0x195c2c386310d06) (w 0x1a1414a862c906f 0x19ac2d786770cfe 0x127a14ac8330c32 0x1a1c32a849f836a)) (q (w 0x20dc14a86810c5e 0x15042088454852b 0x15142a385430a7e 0x127c32f44558a92) (w 0x199432e83410c8e 0x66c0f78455052a 0x8c411982430276 0x46402281a300c6))) (q (q (w 0x3dc07e80ff022a 0x1104225844d088e 0xcc43cf429580e2 0x1c8430182f50be6) (w 0x130c26284a90a2e 0xb8411a836306e2 0xcc413387bc8683 0xbd435b85f30986)) (q (w 0x7ba17bc2e105ee 0x10f42ff41ef87d2 0x13b434b839b06f2 0x18041d581b507e6) (w 0x181c17b860303de 0x18142fd82d10682 0x3f217bc0ff0bfa 0xbdc2fb43418d6a)))) (q (q (q (w 0x3dc38181150ade 0x17c407e80530a62 0xa542fd800d0682 0x4fc0fc88310292) (w 0x87410a820b105e 0x17407e42958432 0x17402b858a85ef 0x10b21a0c29501fa)) (q (w 0xdcc26384950a0a 0x9d62e8827509e6 0x16fc27982670df1 0x9d42e4832708ab) (w 0x9d602280190036 0x9e412a844d05f5 0x1d3422a8733064e 0x3fc022814f0b92))) (q (q (w 0x1cac2de85c305a2 0x115607b81190a5a 0x1e5224fc3630f05 0x10b41d4844b088e) (w 0xae43ba826109e6 0x130c26386f5092a 0x9d422a849f06e2 0x15ac29685c305a2)) (q (w 0x3fc08a81190176 0x16e410c820b01ee 0x16f4022821d0ba2 0x3f41a082950e56) (w 0x20ac22585e4852b 0x17721a0c5d506b6 0x15b42978341089a 0x3f407f81150232)))))))) (q (q (q (q (q (q (q (w 0x177c14a85d501ee 0x1b1c07c4295852a 0x26404b8093016a 0xb843ab40b5852a) (w 0x2d411785d4852b 0x1ec40985da8683 0x111c0d685e90042 0x36c061821f0bd6)) (q (w 0xd6c05d80ff00ba 0x1bc42db880f0bbe 0x37c2ee80cf0ada 0x87e1a080b50baa) (w 0x6960b0815b0349 0x8d422ac4410bd9 0xdc4267846d048e 0x20742f381b505aa))) (q (q (w 0xd0410f81a5076a 0x3fc29785df06b6 0x17742b6880f0efe 0x35c067809700ba) (w 0x16dc2ea86f101be 0x18aa10fc0b50416 0x161a1a0c2d105aa 0x6b21dac35906b6)) (q (w 0x13b610f849f828e 0x14c42b784190be9 0x374282c5ff0be2 0x14122a0c0c301b6) (w 0x141606180d701b2 0x125c2c984190dd5 0x141400784d30b32 0x168a282c0c30a82)))) (q (q (q (w 0x15062fb80db01ae 0x44c1ad87b507e5 0x15bc2fa83ab05aa 0x181430085fd0a62) (w 0x161e06b80cb01b2 0xfcc2b788290be9 0xb5408980cd01ba 0x17f429885930756)) (q (w 0xfce2c386050c02 0x161c1f980db0fd1 0x6e40db81490a82 0x13b40d481ad035e) (w 0x13b610f821d016a 0xf9609d83e50e25 0xeac0da82d30391 0x17cc13383e50c02))) (q (q (w 0x5240d085fd0ff2 0x17c43028209027e 0x181c0f786008393 0xd341ce83610756) (w 0x128425184b709ae 0x1fe42f982670576 0x30c09f81490bfa 0x2d4022813b0132)) (q (w 0x17c410f821d0c0a 0x17fc14b820900c6 0x17c42b785f50392 0x1f406c807f0a62) (w 0x86410e80d70196 0x87c04c806300a6 0x15c09880b509da 0x1fe2098c4ed00ba))))) (q (q (q (q (w 0x16fc1958295015a 0xd6c168881304ea 0x1d3408385cf0b86 0x14400c85bd0a5a) (w 0x264061820b00be 0x170410f821d0ba2 0x35c06d84810ed6 0x2d42dc80cf0ad6)) (q (w 0x1d6c1b840ad8262 0xd2c36584c30efe 0x9d604c881e8393 0xb8413a87d10b7d) (w 0x16e410f876b0b82 0x8e42de4295816a 0x1d5c0e4832b09e6 0x170c1ad810b052a))) (q (q (w 0x33c240856b015a 0x16e42e080db01ae 0x2d406181310ed6 0x2b610f8099043a) (w 0x203406d849f0b15 0x86410a827500fe 0x17ec00641318132 0x1742c541c981ae)) (q (w 0x36c04c81310473 0x85410c81c9101a 0xd6c08588128263 0x15ec32c864b0cda) (w 0x51c003874d0cde 0x162c1f2c5690132 0x37c06781310b3a 0x15a40e4880d01b6)))) (q (q (q (w 0x85405a80c3015a 0x87c04c8219043a 0x37c06783e4815b 0x7242ce8127101a) (w 0x1d5a098c0390186 0x170c1ad810b09e6 0x37c2e080c3052a 0x4c40b780cf0ad6)) (q (w 0x85410e8219015a 0x170a14ac0b5043e 0x16f429681070832 0x172c14a805f00a2) (w 0x5dc0b785c10ad6 0x4c406180df019e 0x85410e8219015a 0x6aa083c0b5043e))) (q (q (w 0x16e40a3817780ba 0x864098818f020e 0x2d410f8215043a 0x1c942064107815a) (w 0xdfc2638603092a 0x42c0a4836f1026 0x1504416833106b6 0x17cc30280c30416)) (q (w 0x86409885b902e6 0x1f410f8215043a 0x17d4065856f00fe 0xe4083859301b2) (w 0x82214ac0b5015a 0x1f414a83e58346 0xe404c85b90b26 0x41c05680b5043e)))))) (q (q (q (q (q (w 0x35c0b78480852b 0x8540988107052a 0xe410f8219043a 0x1ea083c0b5015a) (w 0x82401080191012 0xe406b8229024e 0xbc4070407b8132 0x1740ef811504ea)) (q (w 0x854002809d101e 0x8240d18274813b 0x2742c5807d00fe 0xe4083807b0b72) (w 0x2d410f8099015a 0x8240d185b880f7 0x276055858b00fa 0x2b6055811b01f5))) (q (q (w 0x1bc11182d90675 0x4e409d8193015a 0x9e40cf801502b6 0xa0405582090292) (w 0x1df42218602815b 0x85c302843d0c0e 0x17d4056800d030a 0x2742dc85fb0ade)) (q (w 0x364065807b0416 0xcac03e820902b6 0x162c03f8329064a 0x6fc3f5409d8156) (w 0x85c30286a90c02 0x1ec2a985fd0392 0xcac0ad813f0196 0x8240a480fb04c2)))) (q (q (q (w 0x1fc194832500fa 0x6dc08d40ad8156 0x32c03d81a9015a 0x2ac07d809d0b16) (w 0x524032409d8b72 0x1d5441140ad8ff2 0x1fe40a485b8816b 0x8240ad809d016a)) (q (w 0x2ac2c5807d00fe 0x6dc10b880c813b 0x46c19c806f0c0a 0x1ec2a980ff076e) (w 0x9e413f85410ade 0x30c03d8327002a 0x3ec01880cd0012 0x1cd4170815b006a))) (q (q (w 0x17d405585b90292 0x150200ac09d01ba 0x17d400a832b076e 0x30c39a82e10ade) (w 0x3ec07f80dd019a 0x524055809d006a 0x1b408d40158b72 0x16e400a87370ef6)) (q (w 0x33401c800900f6 0x2ac04e803501f6 0x540d685b8802b 0x5604e80350072) (w 0x14c03d811b01ed 0xc600a86b90156 0x1be204ec7770e41 0x9842fb810785a2))))) (q (q (q (q (w 0x20419283290656 0x3fc02281490412 0x18c2f880ab01ee 0x4c635c80530a62) (w 0xd5423c80c90ead 0xadc14c82930002 0x130c13582650dea 0x67e1688373020e)) (q (w 0x17fc30383e707ad 0xe7c1b8837906b2 0x135c261800d054a 0x128c37a821704a6) (w 0x1dd4302826104f2 0x67c1958339064e 0x4fc0ad81a305a2 0xe0430182090bee))) (q (q (w 0xbd404080e30bea 0x17f401882e105e6 0x17c429881310ff2 0x17ec2fc85910aa6) (w 0x3fc022807b0bde 0x1c4031805301ee 0x5435c80570b16 0xb5435140158156)) (q (w 0x5600a85b88063 0x88c0a381e90411 0x16e2098c07b0b72 0x7260b0815b02ee) (w 0x1734018c10f0061 0x153c29685c90b86 0x2ac098421f8ba2 0x2032098c0150392)))) (q (q (q (w 0x16e40a3805d105a 0x140e48131042e 0x14ba00ac0150006 0x17942ec85df0772) (w 0x17dc1ad856e8263 0xcac13081068393 0xfea129c3250652 0xa5c15a427587c6)) (q (w 0x5600a85d4852b 0x3ec07c80a90de1 0x1fb216cc015054b 0x15c00742f181ae) (w 0xb6219dc05d00a6 0xbc419d80fb0156 0x7c411842d9802a 0xf8e0d2822103d2))) (q (q (w 0x2ac07686d702f2 0xb6400a807b0152 0x843f043e78676 0x111c0d684198e72) (w 0x8bc23cc0fd01be 0xf9c07e80db0dae 0x200a276c0150676 0x13b42bdc58b028e)) (q (w 0xcec1f380fd01b6 0x8f400643e7802a 0x68c11881f10236 0x13b60eb820902b6) (w 0x14ba044c0890649 0x3f4029853d09da 0xb641f380d70146 0xbda16cc01500f6))))))) (q (q (q (q (q (q (w 0x1ec08d42f78152 0x1db425d43e780ce 0xf9e1f382d88a7b 0x1bc22c3c0ab0b15) (w 0x82230cc0d70b16 0x119407e4665828e 0xd642f644658d72 0x1eac2ef85dd0262)) (q (w 0x49c02280670882 0x119403180f10346 0x3fc1f380cf05ee 0x11340bd817905b2) (w 0x1743634131802a 0xa9617882a507cf 0x8e6055823901f5 0x5e409882f1054a))) (q (q (w 0x36c07b4131802a 0xbc415280ab0472 0x1ae41f14239802a 0x1862152c0db00ae) (w 0x7c411880ed08f2 0xf9c0d2822103d2 0x540988239054a 0x17424f41a580f6)) (q (w 0xa940d280ab0b16 0x69603d80150262 0x1ec32584ed0bb9 0x1b0c12985de87c7) (w 0x2b43d54253808a 0xb640338253000a 0x4c411c82a501fe 0x5406b80fd00c6)))) (q (q (q (w 0x94e03d81a50146 0x38c195819f0cb1 0x189433382430866 0xe141c885a50c22) (w 0x1eac27681490276 0x108441382210446 0xbd4118844103e2 0x94c170808105de)) (q (w 0x114031844d07c6 0x1c406b80a301fa 0x4c411c80ff034a 0x5403d82d900ce) (w 0x1dbc21887b68263 0x224177825e833f 0xda409d819b0562 0x45c034806b0486))) (q (q (w 0x9b40cf80650552 0xbc40a780fd0462 0x1104002800901ae 0x111c225813d089a) (w 0x46a034c15b0446 0x3f400c8125009a 0x696113823d01ee 0x36c113c4190b15)) (q (w 0x1a42b481a50462 0x7e40ad80ab00f6 0x111c22681310b6e 0x35c1134069802a) (w 0x1a40f8823101b6 0x2ac00a844d088e 0x1a609885b703f2 0x2ac02680510b15))))) (q (q (q (q (w 0x824112801480a3 0x69609885b70156 0x82400a822d0d71 0x4c42db80ab00d2) (w 0x3dc075811a844f 0x6c2c580db005e 0xc041838303064e 0x8e617d80510156)) (q (w 0xe8c0b384310445 0x1643fc844b027a 0xc94194801b0b16 0x694113844d0472) (w 0x1d3410487ab03d2 0x2ac03d801500d2 0x162a034c1310b6e 0x8220d2c0370036))) (q (q (w 0x36c114858b0e72 0x2ac19481a50d72 0x2d408b80ac834b 0x1eac04480fd02b6) (w 0x2406b82f103ae 0x22605581a5000a 0x45c03583690561 0x64c0cf80650552)) (q (w 0x654111826d04be 0x4f40c181390276 0x3f40ad84410896 0xbcc17782f50a22) (w 0x35c17881d70f56 0x22405580050012 0x5409885b700d2 0x8ac104406580f6)))) (q (q (q (w 0xdc2c5801900d7 0x16dc03480ab01fa 0x8bc03280150262 0xaea00ac01500d2) (w 0xd8c32b4065870e 0x18b2034c3b50aee 0x10442a240898e52 0x111c3f940ad8a92)) (q (w 0x4c625687c8816b 0xd320c1c3790bc5 0x203c2a841938a7a 0x15c2c7419f8b6e) (w 0x69437880f8834b 0x67e0cf85510b6e 0x41a084c1091069 0xf9c07c41a584ce))) (q (q (w 0x7424c42278b6e 0xf9c2db86f101f6 0x3e2113c2270b6e 0x1772113c22701ae) (w 0x67c2ef810f1056 0x16dc11380530a5e 0x43e22585e5089a 0x43c2ef83590bb9)) (q (w 0x15e2087c455089a 0x740d5419f80d2 0x110c1c04227802e 0xa343b3422f87ae) (w 0x10e211cc435086e 0x108418582550ece 0xb3c1b842438472 0x6ac01b818484a7)))))) (q (q (q (q (q (w 0x5840ad8135104e 0xc5c36c82b484bf 0xa961dd83fa84db 0x4b2154c2970699) (w 0xa7c15f42b18912 0xd94120845a85b3 0xbbe17387ce8483 0x2f2178c4f30b85)) (q (w 0xcdc2a9430380f6 0xcdc2ae434d8c0a 0xccc33143658662 0x15621b2c3650aca) (w 0x20921b4c6350672 0x2040ef43858142 0xa2419183c4870f 0x36406e81248513))) (q (q (w 0xd941b486428647 0x1974199856086cb 0x158c199866086d3 0x15c040858a876b) (w 0x1ae417b8325040a 0xdc0d343c58156 0x80c03c81de806f 0x16c13743e3840e)) (q (w 0xde01b81aa84df 0xb9c3e487c3080d 0x58c0af81aa87cf 0x36c06b858a82bf) (w 0xb020b1c0ab0d72 0x1c5a144c2830512 0x15c38744318142 0x116e133816488ab)))) (q (q (q (w 0x119606d80d70249 0xa5c1bc86ab069d 0x122623280fc88f3 0x24e04980970dad) (w 0x1ff217cc31f05f1 0x264049431f8156 0x12b600685068127 0x7ba276c0970efd)) (q (w 0xa1c3c941ef8276 0xef612b83bc89e7 0x1e9a283c6b90ffd 0xe3420d4511800a) (w 0x9be001826e871b 0x90211cc7150471 0xe2c1ef413b8276 0xe261c483b08483))) (q (q (w 0x206a05ac44d0169 0x564144438b836a 0xec62fd88188513 0x1e921efc0170f19) (w 0xb9c1db441b828e 0x14f60228722876f 0x16522b0c7210bd5 0x15a607e85658006)) (q (w 0x1d4a2bcc2670739 0xa5c289458f8142 0x16961ac88128b2b 0x8142c580810e69) (w 0x99c33d4611802a 0x9e419346198c62 0x199e06587cc8cc7 0x82211cc1490471))))) (q (q (q (q (w 0x1032335c0a103b6 0x117a337c2e106ee 0xe43bd46ab807a 0x1b1e1ea813c8d6b) (w 0xf261d1879b0791 0xc6a0d2c1a50a8d 0x13e613383ab09f2 0x3236cc2cf08b5)) (q (w 0xeac347458f8b1e 0x1e743e647038cf6 0x10443cc470f8142 0x1c5e04c80f68e27) (w 0x492391c1250fc5 0x1eba392c7e3028e 0x29c3f4472986b6 0x7dc21a47338142))) (q (q (w 0x1bee17386fa8eab 0x1d6e33b83ab0d15 0x8023b3c00d0fd1 0xe9a100c147014e) (w 0x2843ce427784ee 0x18c39287330de6 0x1db605080fc8ed7 0x1dbe32084110c89)) (q (w 0x116a3bac29707a5 0xb141e3445b85a2 0x1dde00a8204878f 0x20823bdc40f0819) (w 0x1a84216477f8672 0x9614780248d43 0x169624385a50d9d 0x4aa3c1c09f0409)))) (q (q (q (w 0xe3c003800b001a 0x1e360e884ac871f 0x1a123c9c00d0249 0x5b23cac6890822) (w 0x8d439841898312 0x1cc427783f08f33 0x13be0df81a887e3 0x1e6e11d81d10461)) (q (w 0x8c23cec12306dd 0x7c10340d381a6 0x1e8c00e82048f4f 0x2c4111401d83b2) (w 0x1ebe225813c8f47 0xcdc3e447b5874e 0x6400b82068f7b 0x7640e884208033))) (q (q (w 0x35606a879a8843 0x75c11880770409 0x1cf6173873c8f87 0x80a3e8c0a50409) (w 0x1af439047eb8292 0x2ac3f346bd86de 0x85c10d838e8fdb 0x340038126871f)) (q (w 0x2c00385988fe7 0x1cf23fec625001a 0x16542f9473d86f2 0x17fc30185fd0bea) (w 0x188414b86468b2b 0x168c1ad85a08fff 0x1c2d14803892e 0x202632c800b001a))))))))) (q (q (q (q (q (q (q (q (w 0x108a405c00d1015 0x284392480f8616 0x99c14b86729027 0x1c9240cc2b9056e) (w 0x207e22a881b8862 0xf8a411c05309dd 0x57c1e448258802 0xac4090415f8746)) (q (w 0xac60b9838e8243 0x6a21c7c05301f1 0x33429143c982fa 0xabe03d82ae9053) (w 0xf9618f83e50a0d 0x10d2082c1050fb9 0x6e42ce45078776 0x30c379482b837a))) (q (q (w 0x30c07e482f8116 0x20ce0da88069063 0xffa358c6b10a6d 0x18d2145c28f0516) (w 0x9d412f48358216 0x101a13ac1bd02ce 0x254360483786f2 0x1d8e0b387629073)) (q (w 0x20ee0f581f10405 0xf8a3b9c3a90ee5 0x16c0ac483d8282 0x21061ac8456907f) (w 0x98c19782cb02c9 0xb2e03081ac84c7 0xcbe2f183bb0bcd 0xd0429a82cf0a85)))) (q (q (q (w 0xd8c09187b88683 0x1f6e3ed84388f73 0xd12187c30f0841 0x10dc21a8309051a) (w 0xc261ac8130851b 0x5bc421c1b70351 0xb961728550908b 0x6ee0dd81410355)) (q (w 0x12b23f9c00b0fe5 0x202a0e0c1c10386 0x1ec42e441c38cda 0x19b62e085bd0b9e) (w 0x1f1616787c504a5 0x202e34483590ca1 0x15262a483590a71 0x10e20a2c14507c5))) (q (q (w 0x57410348478776 0xdee1bd84709093 0x11c623084770191 0x44c293407380e6) (w 0x8ec3fe44778216 0x34247484b8ae6 0x13ea426c00b000e 0x30227dc26706f2)) (q (w 0x63c3f940c19092 0x2c00385a0831f 0x19a44264849801a 0x21263258848909b) (w 0x107a427c3390c09 0x213c2a9441f842e 0x2146199855e909f 0x167c32881230ca5))))) (q (q (q (q (w 0x183432a85770cae 0x190c3b784568247 0xc2434245778c8a 0x1cd22cfc6890ca2) (w 0xca610383290042 0x195e31682d10a89 0x1e4a0a2c1370289 0x14c23c9c00b000e)) (q (w 0x18142fe86010062 0x7260e485f48063 0xc8600f83210ea1 0xc9204ac0950ea5) (w 0x102e04f87830816 0xf8e38a824307c5 0x17ca1b4c3690c79 0x154a3a8c5530666))) (q (q (w 0x4c42d040318062 0x2840458487063e 0x960b480248ea7 0x20a20b4c0ab0eed) (w 0x95c3a04777822e 0x184605586108e83 0x6220b6c11f02d9 0x1c54121411f823e)) (q (w 0x48e32481228313 0x1b3a121c2870e81 0x125c00784c10e26 0xb4415b400f890e) (w 0x167e2cf863e850f 0x192605380a1024d 0x3bc06f841902c5 0x6c3f044198156)))) (q (q (q (w 0x6543f943df87be 0x1b0440a8486832b 0x36c06186eb1006 0x1d061d587c68e27) (w 0x15a63fc85690e69 0xe1e10283870651 0xd438780190b15 0x1e0e05580f701f6)) (q (w 0x188432387ff0a25 0x12dc38e83cc8c43 0x1f1e13385f0879b 0x8c23f0c37907cd) (w 0xd342f947ff839a 0x17d41b0856e869b 0x20560eb81289007 0x146433d84110ced))) (q (q (w 0x146641080ad0f2a 0x10b438184110eb5 0xb5426386a5092a 0x1524405836b86d6) (w 0x1d042fb45198a32 0x1c0e30085fd0a62 0x1d062f983310bed 0x4245480b8e06)) (q (w 0x15ac20881048917 0x173c2e985c30a9e 0xa2e1458022820b 0x1a8630286a10bed) (w 0x1c940a3805702c5 0x5a400a81d7040e 0xb543b448298156 0x14c420883ab0672)))))) (q (q (q (q (q (w 0x180c2fe85530bee 0x20f609b883c8ed3 0x168c2cc83ab07dd 0xfbe247847f0982) (w 0x1ac619886b10c75 0x1812429c1070a61 0x75c3e847418e82 0x1e761b1879c90ab)) (q (w 0xfba42bc0150f05 0x5bc3f943ef87b6 0x181c3b4860090b3 0xf40d4485b8c0a) (w 0x217e0a0803690bb 0xf22430c1db0fa1 0x29437243c9809e 0x218e108854c8dcb))) (q (q (w 0x87e2a78211043d 0x87c3bb870b0209 0x5740a741058902 0x10c41b28104843f) (w 0x219e06b87cc90cb 0x414434c0a10f55 0xd942dc88650e92 0x7fc11e82308e93)) (q (w 0x11540ac81ad0396 0x219606d805702f2 0x36c07e80f90236 0xd9428c886300ae) (w 0x158a28cc44d0e92 0x84412285670e42 0x1dbc3e4875a8ac7 0x12542b1842b085a)))) (q (q (q (w 0x131c09184a90a2e 0x67c1b784c3098a 0x3f407c808b022e 0x33c389412386ca) (w 0x48c045859e898f 0x11341b284c701fa 0x48e3a4851900a6 0x1a94056836b0f29)) (q (w 0x3f437980530682 0x10c405080d70416 0x48e3a483650246 0x153219dc1130675) (w 0x3e406d836b8222 0x3fc43380ff0676 0x164a091c7490246 0x15bc3bb81170cce))) (q (q (w 0x1644301885b0f3a 0x181c30085f90bde 0x154a263c12306ca 0x48c26385198222) (w 0x764287874c8247 0x159e2238122898f 0x1a841ac84450be9 0x17f42a982110756)) (q (w 0x1f322cfc6070c02 0x159c2cf4713822e 0x14622b3c12306ca 0x48e0918567088e) (w 0xce40b481d70209 0x48c41481230a9e 0x75c052874a820b 0x41622381048acf))))) (q (q (q (q (w 0x1e742b7811710ad 0x180c42785190ed2 0x18042fc85ef0b22 0x14642cf47498c0e) (w 0x48c0828749109e 0x17343dc85ce820b 0x174c2e285890b76 0x3d408a852d0ad6)) (q (w 0x1202091c0db01ee 0x26403d81230862 0x15c24482068247 0x134a2cfc07b0132) (w 0x167c367876b07de 0xfbe225807b0e32 0x1c641f7859f091d 0x1bbc24743ef80f6))) (q (q (w 0xfbc09147498862 0xcec07d43ef820a 0x1c6419dc0ff0132 0x41409183ef00f6) (w 0x1adc26586b08247 0xc1c1a0844d0f22 0x454043869100b2 0x30405f80f501fa)) (q (w 0x7440a7821f01b6 0x1c6410282070902 0x173404c832b00f6 0x20a42cf86c0810f) (w 0xcc4043807b0e32 0x18e2043c1050246 0x27c2c540c18232 0x21e223808681eb)))) (q (q (q (w 0x14c3ac41238b72 0xfcc19583c4829f 0x44c0da869d1016 0x104404c814f0a62) (w 0x181c30085fd0c06 0x16ac420421f80f6 0x87c091434186b2 0x1c0a091c087020a)) (q (w 0xcec10fc531036a 0x180404c85a9029e 0x21c08285b900f6 0x1ec20543ef8246) (w 0xfbc19583310be6 0x21e08280870246 0x4160eb850f0f55 0x4c2091c441010d))) (q (q (w 0x14c08d435b86b6 0x10c437786c087df 0xcc41b2807b0132 0x32c0e4440b9052) (w 0x19240c286f305b2 0x6b40db803d024e 0x984354813f0356 0xb3c2f886fd0e76)) (q (w 0x1a843518053058a 0xeac2a982110062 0x53c10f40318bfa 0x48c2dc80310132) (w 0x14c40da83f28063 0x1ec04c83c5029e 0x87e195884f0e82 0x1c5c19d80cb0add))))))) (q (q (q (q (q (q (w 0xc407f85190216 0xc609185b9043e 0x21c01884410c01 0x21e04f88388063) (w 0x27e06b80cf092d 0x17ca091c7170a99 0x87e1958331064a 0x36606c831f0b15)) (q (w 0x21e03b80870a99 0xb6606680990a95 0x1e8a07ac0f50a99 0x3d4391812f0266) (w 0x48e088812281eb 0x1fc33380630ad1 0xc7c07a80d901f6 0xcec1b5412f8be6))) (q (q (w 0xdae37b88048677 0x1a2a1f9c0310ba1 0x2641b2835b088e 0x20a437786430116) (w 0x2192265c3f30062 0x132c2c286ef0eee 0x1952265c3f30062 0x132e01884cb089a)) (q (w 0x18bc02280530349 0x1ec37980fd06ca 0x20a421880a10c86 0x19e426584c1034b) (w 0x1ae21f9c3f30062 0x9fc13c450f80ae 0x9fe05086f284f3 0x5040f980b90445)))) (q (q (q (w 0x21843df82090106 0x20e05281db05ea 0x29601883f30c09 0x2e601884cb0c09) (w 0xc405c80d70981 0x10ec40740a5814a 0x29430240b9881a 0x1ddc26040a58062)) (q (w 0x44c2c285470cce 0xc405280ff0216 0x98418d85be8063 0xb6c26182c10952) (w 0x2641b2811b06de 0x16407c80fd0116 0xdbc36f866c814b 0x29605282f10b7e))) (q (q (w 0x121441180990235 0x1a20f9c1790dde 0x7cc22380a50882 0xf9c11f87fe80d3) (w 0x172c2df83790262 0x22c1b285c90b9e 0x143407e803d022a 0x1c7a052c05908be)) (q (w 0x16f42968267052e 0x172417885cb0b7e 0x88e18880ea83e7 0x16d2160c1150e2d) (w 0x70c09883590882 0x6e404580d50b3a 0x115407e803d107e 0xd9402c845f014a))))) (q (q (q (q (w 0xc422380690582 0xe4c16e83f8814b 0x2c12b825b0722 0x115406a81590372) (w 0x2940f9817900ae 0x29601880690eee 0x2920f9c2670c59 0x6e442440a58896)) (q (w 0x15c22a815901aa 0x1a405285c102f2 0xc0433140698062 0x1fe4052c2fb04aa) (w 0x143c0558059098e 0x1a603480090d72 0x13ba12bc03d0f75 0x28408242dd809e))) (q (q (w 0xb9c41b42f18902 0xbc603482f085eb 0x1b3c24b8235001d 0x14c08d807b0862) (w 0x67c3a980f701fa 0x2b41688818801f 0x158c410876f0112 0x1bd428b804500a6)) (q (w 0x130c26280fd0de6 0x41a056c36f0ea6 0x15243188619008a 0x284389827f01fa) (w 0x2b41ac86450d9e 0x1104205800f0582 0xbc441482f100d2 0x14e2007c4470896)))) (q (q (q (w 0x99c0228053020e 0x284319861f01fa 0x1704414840b04fe 0x3c03485a10c9a) (w 0xf6408f83d0801f 0x10f41fc82470bfe 0xecc1c482c50362 0x1adc29884130752)) (q (w 0x1ddc303842b085a 0x11b439384c30a12 0x7241ab83590422 0x12cc25784a906aa) (w 0x26418c87610aa6 0x1d0407e82e70116 0x143c02b84850be6 0x17bc2c885fd0c06))) (q (q (w 0x1a601385b90bf2 0x1f2418d81f30ced 0x2405587f0815b 0x2960528734823f) (w 0x1a6018800f00d1 0x6e405f82150015 0x6a616e81a90046 0x16c15f83f507ad)) (q (w 0x16e20f9c17d0542 0x6f43f942a1801e 0x7fc0d681ab0d3e 0xb84207840d03aa) (w 0x154c3b082110efe 0x2642f987410116 0x2428780570dda 0xdfc30383590bf6)))))) (q (q (q (q (q (w 0x3c01882a10876 0x1a6034844300d2 0x208215fc1bd10bd 0xd641a08245848a) (w 0xbc630186070822 0x3f42f880450b29 0xcc42c9827f0142 0x3c03482a10be6)) (q (w 0xcc421e82f08603 0xc0600785f30602 0xc0407a827f0c21 0x214a180c0690542) (w 0x17c4022805304ce 0x17cc13f80a101fa 0xc042fe85930106 0x9fe00780690542))) (q (q (w 0x9fa041c08301e9 0xc0404185f30662 0x1a600780690542 0x20e0de8141034d) (w 0x3e00780690be9 0x3a034c0f10e65 0x9fe2dc81bd889a 0x91620882450d79)) (q (w 0xa0c1cc86fd0f8d 0x5a40cc85f30752 0x101417081cd06a2 0xb1434b82ad0806) (w 0x84421586a50a12 0xd8c2b782c10aa6 0x1044122837906a6 0x17f430186070bfe)))) (q (q (q (w 0x3c0de827f0892 0x143c07a41998062 0x6f419885f30dca 0x3c13f81990656) (w 0x66421f800e8333 0xa0414280be8333 0x14c4045845a837b 0x3c2228198848b)) (q (w 0x1b020ccc0db001f 0x30c06b85a10b4a 0x9fc06b80f484ff 0x17d20ccc00f0332) (w 0x2ac052427f85e2 0x6660cc844e8503 0x37c141c0dd0e59 0x36606e80d8850b))) (q (q (w 0x66600782850331 0x9fe13f82858896 0x17ca0f9c1f30501 0xa1413f8331023e) (w 0x9fc19885f303e6 0xc40cc83810012 0x1fc07a411f850a 0xce42f98087043e)) (q (w 0x3c08f827f0662 0x21e0cc8449050a 0x21a08fc0f50d81 0x1a5c3f741998882) (w 0x141409f84c30586 0xb740d6837906de 0x17f430185ff0392 0xe401a803b0b72))))) (q (q (q (q (w 0x664018800f01c2 0x7ce0cc800f0da2 0x97418381a90235 0x50434a82dd01f6) (w 0xd401c80cd05f6 0x1e9405287f10076 0xcac055811f043e 0x3c0f983310be6)) (q (w 0x15ba08fc1990062 0x17cc30185f5076e 0x614277811a8353 0xc940f780630176) (w 0x1f4439a874b025e 0x1dc03e80090626 0x32c0d480cb00fe 0x87c04380c30062))) (q (q (w 0x3c08f807700fe 0x2ee043843d0332 0x47e01d803508bd 0x2ea06cc31301b1) (w 0x111c043c087087e 0xb7408f85048177 0x4be2c980cd0072 0x1a9412a8259078d)) (q (w 0x103c1ca820b0846 0x1dc03f840d040a 0x16e421d812f00fa 0x3c01885f30662) (w 0x4be05d837f010e 0x5a20ccc0bb0b71 0xafc40e880d03aa 0x4bc00780f50072)))) (q (q (q (w 0x2ec01880870332 0x1efc05c87d08177 0x4bc05d807d00fe 0x110c1bf8087001e) (w 0x444292400f810e 0x264291807f8226 0x1f3407b812301fe 0x2e6007808781fe)) (q (w 0x2ee06d810b013d 0x3ec085811105b1 0x16e207ac0ff006a 0x2ee05c800f0176) (w 0x32c07d805308ed 0x3fc07a833b00ee 0x3e05d800f0172 0x110430240778ba2))) (q (q (w 0x2e609883590d1e 0x2e434584470c09 0x190c045809906ca 0x130403b850f0dda) (w 0x2e60078655010e 0x3c33c81a50c09 0x1de04380b900ee 0x1dc007844d0c09)) (q (w 0x6b40b0885880ef 0x141ef40878356 0x2ee108877c8173 0x3d6081810d0a4d) (w 0x173a091c1b507e1 0x36c247412f8f0a 0x5e40a8419981ae 0x48e11a8122834b)))))))) (q (q (q (q (q (q (q (w 0x6a62a981030add 0x7be00d8017064d 0x1fc2ae810d0a75 0x1e24130842680ff) (w 0x13842358295079e 0xb3c28a851d0dea 0x43614b873107b6 0x6aa0f9c2970969)) (q (w 0xb4c091421f837e 0xa402480728247 0x1b2c15b83490552 0xb441b884c30dea) (w 0xfbc07e4029852e 0xbe4102407381ee 0x226044862e84bb 0x103213fc017093d))) (q (q (w 0x843d3425d84ba 0x2e600b80b88503 0x1ed20fac1f50441 0x886288814d04e6) (w 0x3da069c1d701a5 0x902139c0cf022e 0x15c229424185fa 0xa8600486b4850b)) (q (w 0x7b60f6807503bd 0x1c92161c2cf0df1 0x1ec04c87190dde 0xb7600e841885b3) (w 0x492178c2d106e1 0x81c102814703ae 0x34e11e80d285f3 0x1ef420886d50e85)))) (q (q (q (w 0x12ac25b834885fb 0x100c0f181208603 0x86c1024121880e 0xdc437b8286860f) (w 0x5241d3428785a2 0xc660a584888623 0xc64198c49901f9 0xa9e01082a68633)) (q (w 0x122219cc44b0932 0xa5c032433b828e 0x35c16e82068683 0x215c08740a98152) (w 0xd3e173834e85bb 0x1e00580070ecd 0x614001805b0d55 0x46c07c405b8302))) (q (q (w 0xe6c37f80ac8303 0x20ec102813f0116 0x11441840ad83d6 0xa4a0f5c5130a56) (w 0x1e2c29f4351811e 0x180c17785f486a7 0xd5e173831c86ab 0x1b020b9c1731085)) (q (w 0x156427687770182 0x20d42ba86350222 0x44c31a40c18be6 0xce2060c0c10a6e) (w 0x7c43aa406180c2 0x10cc0fa84388673 0xe4e167837283eb 0x177c36e83630d79))))) (q (q (q (q (w 0x15b42f485ed0bd6 0x8f411d881086c7 0xe5608785d48477 0xb2616682c90939) (w 0xccc1b986df0f91 0xe0c37b836c859b 0x81c0a3803086db 0x7c410240318fce)) (q (w 0x504334878d109a 0xece0a381988733 0x99c1b082e70681 0x114226862b0ca2) (w 0x20a407e86f30c7e 0x111c342844b0cfa 0xe6411e85810766 0x110434481490cea))) (q (q (w 0x8c40fc87488683 0xe661a0814702de 0x1e3411881a301f9 0xd040a086690732) (w 0x81c1a0c1470332 0x209c0cb884c8733 0x7aa0cbc1f1034e 0x17404341eb852e)) (q (w 0x19a41cc81d10682 0xe6637781d7091e 0x8221d9c7fb0e09 0x123a1a0c3410732) (w 0xd0405080a708aa 0x72a1ccc84d02c2 0x5e401b81ad009e 0xede0508340809f)))) (q (q (q (w 0x4cc0bc80350461 0xd040fd8017076e 0x4dc027401783e2 0xd432481ac806b) (w 0xd040fe8399002e 0x65c0798230802f 0x7ec0fe8669010e 0x5c0b781390682)) (q (w 0x7fc0cc8230802f 0x15c1a0827f035a 0x9fc00b87c3091e 0x3c32f40358682) (w 0xd411282030292 0x1a1c00b834104fe 0xd040bc8648806b 0x204c1a04035806a))) (q (q (w 0x7dc11c404f802e 0x7fc11884410312 0x111c01a80170682 0x15c38280030332) (w 0x15c0d6804f02f2 0xc0200bc04f02f2 0x217201ac7cb05ce 0x9bc3db86ad07ee)) (q (w 0x1a8a027c0570156 0x9840b24087859e 0x6e42564133858a 0x4de0e88083034e) (w 0xa320b2c6e90cb5 0xf9c323416f861e 0x20520c4c6610c6a 0x99c1ab4197814e)))))) (q (q (q (q (q (w 0x4de0bc81368333 0x88e18782230841 0xd140b7830d01d5 0x264055823d0086) (w 0x12b41e0819701b6 0x1c540ec87db0786 0xa8a075c1d103f6 0xfc0e0806f05b6)) (q (w 0x17020b7c0f10236 0x3d42e785bf0262 0x5bc291854f0b86 0x22c0e8844d033e) (w 0x36c04c81ff026e 0x96407ac1d90156 0x112c0018099004a 0xf0c256819702ea))) (q (q (w 0x7ec0e887150fb6 0x5be075832b03b2 0x172c2e487e10b81 0x602112c5cf0b7e) (w 0xd140b7802f0082 0xf0406d809901d6 0xf0c25681970156 0x7ec0e887150fb6)) (q (w 0xbc07c40eb83b2 0x153c11b85c2805f 0x26401280f502df 0x108412c81ff026e) (w 0x5d422580eb086e 0x1c541e184ad005e 0x7643ed800301b6 0x65c05581d103f6)))) (q (q (q (w 0x88a017c0990236 0xa8a07ac23d0086 0x1bc01f82db089a 0x36c0e0804d0082) (w 0x5d40018099004a 0x3d401781d1095a 0x3ac21b842104b2 0x1f6c1e184ad0896)) (q (w 0x7ec38a81d103b2 0xbe220819701b6 0x13633081650311 0x892075c0590e11) (w 0x7fc0cb80eb0156 0x5bc0e681d90116 0x65c07580990156 0xd42e040f583fe))) (q (q (w 0x67c0b785cf0b7e 0x67401ac1c70eee 0xa44019829d07d6 0x10408d403382ea) (w 0xd403740418086 0xc01280f90236 0x9606d803f0522 0xfc220823d0065)) (q (w 0x16406d80f90082 0xfc15e802502ea 0x110425681750082 0xe8c1df82610722) (w 0x3e407580f5074e 0xbc0ff81d100b2 0x65c06d80990156 0x892012c1d9027a))))) (q (q (q (q (w 0x22c09e827702de 0x9404c80ab0006 0x7340ec81ff032e 0x5e402b81ac804b) (w 0x65c0ff8025005f 0x44411f8130804b 0x153c2df85c302de 0x113422580248067)) (q (w 0x10dc18282fa804b 0xb4c15c40358f82 0x107412e87ac8083 0x20b2021c21703aa) (w 0x52413b80030ff6 0x5e439f80ae80b3 0x89c092406f803e 0x2be03181ab0e22))) (q (q (w 0x112c11682a70411 0x35c3bc84810e56 0x16dc2dc80df01b6 0x17c082872a81eb) (w 0xcc118405f81fa 0x11342e084470b9e 0x117c01e80990116 0x1de4050872b0156)) (q (w 0xce2dc805f014e 0x73401287d307cd 0x2642df854f0066 0xde402f808b0156) (w 0x172c22385cf0b92 0x16e422685c10896 0x174410882fc8067 0x26401285bf0a9e)))) (q (q (q (w 0x1cac3ae86b90116 0x17e2dc81d70252 0xf34094c3590b85 0xb9c10887430a16) (w 0x4be2e785d3025e 0x173439782d506e9 0x6541ac82a502de 0x46c06985c3038a)) (q (w 0x4bc2e88217001a 0x17042e985c70b72 0x3fc2a781690b7e 0x1540ad852d01ee) (w 0x3f410282090902 0xabc22585cb0eba 0x1704019822100be 0x16e422385cf089a))) (q (q (w 0x5bc184400d8ba6 0x1cac07c80ff0b86 0xabc006808b0142 0x88402f81690b7e) (w 0x11342e785c10066 0x3d42e985b9088e 0x362db85bd0f1e 0xb9c098882f0ead)) (q (w 0x13c16f40338666 0x5443a3806d09e6 0x2bc0bc806f04de 0x1bc437980a30dae) (w 0x2c401985db0d26 0xe5407f86c30bc2 0x112c223813d0bd2 0x177422085ed06b2))))))) (q (q (q (q (q (q (w 0x17542ec800d089a 0x1a4c24483308067 0x184378404f8136 0x15622686f30dde) (w 0x17e11881910395 0x5440ac81dd108e 0x2dc0578179086e 0x13c1b18093012e)) (q (w 0x45414d856d046a 0xcc2a8807b0232 0x111c07f86c30bc2 0x15407684410bda) (w 0xe5400685d50bb2 0xcec35940338bbe 0x5640ff805e809f 0x2bc06d817901d6))) (q (q (w 0x2600480630dde 0x11043ed80771011 0xa240fe811b01aa 0x6e40ac8705088e) (w 0x5e407580090d7e 0x2ac05380db08aa 0x18c01987330132 0xc2c3574009801a)) (q (w 0x1dc21c843504f6 0x6b4382828903fa 0x2ac053803b007a 0x1cea01dc0630e66) (w 0x1d4401d87470266 0x242fd85f70be6 0x22c055809900fe 0x47a004c00d0066)))) (q (q (q (w 0x1ec3b587e70006 0x110c3d2403b8de6 0x1fa402ac1470d4e 0xec08d80cd0196) (w 0xee03180fb0de6 0xcf41a182d70061 0x1b2c1a582e1064a 0x46c16283710986)) (q (w 0x33439b85f50392 0x541b3876b01b2 0x30c2fd85f70076 0x18c07d80ff0de6) (w 0x1ec11482008063 0x1fa408d81470596 0xc437780d7019e 0xcc00486f301f6))) (q (q (w 0x47a004c00d00c6 0x6aa018c0390e0a 0x1c140a4825700da 0x197c34c87008077) (w 0xd9403b86350cb6 0x1bf4130827b0872 0x208c036813f03fa 0xf424681ad0512)) (q (w 0xc435f803b08be 0x29c05580990e66 0x1cda018c0630116 0x1d4201dc2a100da) (w 0x17d403e872902d2 0x49419185410ade 0xf606181470912 0x38202fc4f10fd1))))) (q (q (q (q (w 0x6b4400805b053e 0xa4401e805f000a 0x18c37980fb01fe 0xa4401e805f04e2) (w 0x18c37980fb01fe 0x1b6c03e87e880b7 0x1cec37e805b0e36 0x45c0a781b700da)) (q (w 0x1bcc03180fb0076 0x5a422f405b8062 0x49401e807d0522 0x16c0d58149028e) (w 0x3ec07f81170076 0x2401886f3029e 0x26019800d00c6 0xcc2f880d70af5))) (q (q (w 0xc607e8009001a 0x1c7412381b30241 0xe6c26e84d508da 0xb9c31583fb0752) (w 0x4040c3819b0716 0x15cc3fe86310c3e 0x7c4220844d06f2 0x8c431682330476)) (q (w 0x5040d081a3088e 0x165c3128623027e 0x14d401988290c3a 0x112c314820b00a6) (w 0x1ec2ab85f1001a 0x1b6c31382090012 0x1c406b81d70862 0x17c4018805d0b32)))) (q (q (q (w 0x1bbc019800d0012 0xc600485f1001a 0x166437387090be1 0xcc01880a70142) (w 0x18ba01dc009001a 0xf61958337086e 0xea41e683390111 0xf43e480ad0956)) (q (w 0x212c17381f706c2 0x6441bc861f0ffa 0x8c43188629089a 0x7fc0fe84410896) (w 0x18b4313803b0282 0x36c0bc84470e0a 0x2642cc85570dce 0xc404580a70142))) (q (q (w 0x242f888290c3a 0x81a004c00d0066 0x3f2006c203004a 0xce02e8031814e) (w 0x25201dc0db013d 0x142b3403d842a 0x17e0b8828480b7 0x22030c1090011)) (q (w 0x194004406d8326 0x1be083800880cb 0x2203fc0050209 0xee40044089850e) (w 0x25627c80088127 0x2204bc6d90011 0x1094007409f88f2 0x2a60548782801f)))))) (q (q (q (w 0x432056c0d70831 0x14642fb40af86b2 0x154c1088604816f 0x36610886a281ab) (w 0x3863ba87d70575 0x3ae2b782350c0d 0xe0420381cd0db5 0x14c207ac40106ee)) (q (w 0xa3c05f4101822e 0xe4c36f879e820b 0x7600e84c6820f 0x141a084c14b0359) (w 0x1b1c1d3410d881e 0x4c1bd804a822b 0x130c37a82b7052a 0x1d7c1b880c7018a))) (q (q (w 0x111c2a24013852e 0x1cf429f411f85ce 0x4be1fc87710752 0xb1412187d506a5) (w 0x14543908547025e 0xd2423786cb07b2 0x111c2a2813d05ce 0xa5c1e584510566)) (w 0x12f8a6e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,8412526041763293757582),(4,78),(5,1026919682631073931),(6,1121499123901980838),(7,1035928528602734689),(9,145656971797817567271818183967080307728400),(10,1761465),(11,1080966727188471920),(12,101167351849095),(14,73450729886136926427529366),(18,1121499123834839191),(20,17780392065163277217908565625148768273),(23,102816082608267),(24,100615649869959),(25,100617059254407),(26,9187568539678109270162),(27,96768768655499),(29,102814740168732),(30,100617461899411),(32,12322933991431280402446),(33,9187573047676252905653),(38,4908922549543368172644305232871446),(39,8670811988390866763918),(40,968374534997680271),(42,460569009427444877563545075847),(44,571996610354788220889556443309),(45,8486470650642897944723),(47,132502896615563),(48,3948040130967424344078),(50,3394610782213591580686),(52,824254949881995402),(53,842273747109200022),(54,3394610777815276273678),(55,3579064705551916212238),(57,788215707032813718),(59,9150620989089882620001),(61,1515673),(63,8486344547653704138899),(65,1085468127255675049),(66,703177750965524787600633831443),(67,299615645461932311582263738393),(68,3579082722149448949774),(73,32342344757422825721176078),(74,36574175471422336863240214),(75,34155954870290006558375958),(78,309521584070553912365338198048),(79,284758551601751306392154980378),(82,599232500292500697545736077446),(84,7932942225992777425031),(86,73147945028910507017642139),(87,571966081251154743316013768764),(90,968382784086392978),(91,12483493921),(92,1089990971020664967),(93,37783396492986990253547545),(96,14362001441),(105,6899906537418346700947),(106,136351925338169),(108,36574175471427284195606553),(112,264948790447315183715521740814),(117,138550948626493),(122,111834013960417611940257874),(128,102265387196432),(130,70427898891316682393043092),(131,279805582297415733729571758112),(132,1040427732599685255),(134,1121528813870055541),(135,12550848672),(138,1089998116705624230),(142,80273610948643),(143,6899730851947331870736),(144,7504776309786915115847247598993426),(145,37783101309053563033591825),(146,91819019944070),(147,94018043199622),(148,95665900986459),(149,124804368777350),(150,14315123789751604543522),(151,328067762353839085675349737770528346177552),(152,284755528881373903497283764246),(157,9335151509361906786461),(158,16242262243),(162,8929264565456276480169),(170,7302553858654636807934968194465862),(172,96218677321870),(175,74962256293718159898493070),(177,968376736503939206),(180,14429905074),(182,3689583026114675408906),(183,117659422359641),(185,1058442131310518414),(187,96768768655495),(193,1035927977571737699),(194,1053944578930204810),(199,1026919682966642856),(200,103915594293390),(204,103367400792108542871592982),(207,138553096110173),(210,69520134529876093897367686),(212,102265051611169),(221,824254950418817166),(222,7416487435122425118868),(225,1089970077414260850),(228,119859250954333),(231,129204361674891),(239,1089973376486105234),(245,371416772350995155627658633295),(246,133053390676117),(247,118761685377159),(249,109412398870107956041179215),(250,9187523502580377649304),(265,297135834677144667480610062360),(271,1085463728604979342),(279,1062978720112394410),(285,68915745429563624255717533),(288,20771560755870332929125839613823615010),(290,3772902087696204856000590937448480),(296,14942313105852063088706),(297,12987016787981905813536),(303,1053944579802652841),(305,3579060206902842753046),(310,26599578134329822517215302),(313,102814874517649),(314,9335137971074227364009),(315,8523413693231168536710),(316,1035942827086372998),(320,109413756493959),(321,120409006760070),(323,29319845682389374684241934),(325,8892123369431062618246),(329,2028466290842674116885172300431366),(336,96768768565387),(340,12765628834750780792858),(342,3383667),(343,12282380441),(344,75264303263144142135746731),(351,1085468127255666827),(352,100615851294873),(353,34155733468823776454246414),(356,123314603015258981840576578),(358,284755528844462396549617623062),(364,102816619552921),(366,14429937824),(370,136351656902713),(375,34760011924705551143452694),(376,12986944727638216015889),(378,111829881547431942942285874),(379,118209245298823),(380,6899911046515867697290),(385,972865490711134356),(387,1121496924475957398),(392,1040455772025577647),(396,1040434330005061774),(399,100615448510550),(400,119310837670039),(404,69521167673662056447795350),(407,1121524412534620262),(408,842269348727013518),(412,136904768463029),(415,8560329705974532849870),(422,1117010367815549017),(423,12765664862997775466522),(424,136128068501605072126751667825461067702290),(426,599228872333896224760591335446),(429,284755528844466903997535723542),(434,136353804386393),(436,1053959970750283865),(437,13023865234634687766542),(438,2170472872558667260139255592779855),(447,15705358563),(449,100949254004974105169363023),(450,100616455323795),(451,4908912641489139218137072927146134),(452,2454431560583041301546289728946210),(454,297140974714950986839901093940),(455,96218006110353),(472,102266662387880),(473,8523413676186657964167),(474,1089954680358510679),(478,9298280542513911234761),(482,7969961814929763066010),(484,1058442681200550027),(497,5111783787408652625982233968566452),(498,55314924076483478713090134),(502,124806851911818),(525,73146875099735434166681735),(527,1139547609419407541),(536,102816686727315),(554,102816149790859),(558,14351864145614343323654),(560,14647012050793696149510),(561,3547421),(562,102815545647238),(563,118209715036298),(564,37783396497491139636985912),(565,3481969),(566,3547457),(567,37782916774058281973399612),(568,19948530528354027813552134),(573,3350811),(574,80273610948675),(575,1035908187906162790),(576,95667310641286),(577,12550783066),(578,96218006110347),(579,1089951383434608754),(580,842264949606695046),(581,19949194714727321077628934),(586,3449209),(587,702641815480746012),(589,1252084810592174086),(594,3481935),(595,3514703),(596,3383639),(600,3514711),(606,3514715),(614,14429831319),(616,34760011924706101771681818),(617,1053922586415644778),(619,3449191),(620,3481959),(624,3383659),(625,3416427),(626,32342381650910976496189482),(629,1990830),(634,32342381650910976496230442),(635,29319698112943136233275424),(637,284758551601733291994249576486),(638,3449203),(642,579418203821350410168740618272),(647,968374536943911051),(648,1089998115900416135),(651,3416445),(661,284757342233196325944452268058),(670,10334953487),(678,684627416971264024),(688,114857103268174190911127612),(690,981886983818403975),(699,940910601334199779885021052988),(700,13208337187767973437478),(707,968374534997622918),(711,8412544060559849750675),(713,102264380407942),(714,4908922549543368172693783256358926),(716,927821796849270862),(720,981864992377716826),(721,80273610948704),(724,133603012305043),(726,968367938263400582),(728,12322888955985366491143),(729,309519165923766794971811274812),(776,8486470661088258113670),(780,9298194954321929101383),(784,4422075359652815110169665919967246),(796,102815075868819),(804,100616790794378),(811,8929151952371149709393),(818,824256600088952967),(821,133602945056915),(822,846824135369770964982606528599),(823,1099011911687364691),(843,3383655),(845,3088753),(851,8633913992245169733770),(857,1058448728514674830),(860,118209782169742),(861,1044962122311065775),(866,1134987380043858044),(867,16242204843),(868,3514721),(869,3383643),(870,29319845736440270149992480),(871,1134987379708313724),(873,3449175),(875,100065357152390),(877,1040432131183337622),(880,1121530462063755417),(881,120409073827982),(885,102814740168794),(886,96217603424395),(887,102816082477195),(888,102816552280198),(890,3383631),(893,34759975017706604842237978),(895,2941271),(898,1040432130981970062),(899,8929260079443331440723),(901,138550143320125),(902,116560246309013),(903,101167351988371),(907,100616052621465),(912,14020088512500852293692),(914,828762948495360138),(915,3481963),(916,29319808829433623911571482),(917,13892731023),(920,14020088508102268911676),(924,118211594215559),(928,136353804664921),(929,13872496542762007986201),(930,113643639274792352479641625),(935,136905573728361),(936,963872585040011353),(939,29319845736440270149648410),(945,1040455771153162409),(946,8560329705974331457736),(950,100615649910926),(953,1612416770911297634),(954,13355924648408021327914),(955,10537279627),(956,100616992120970),(957,1094498968359288949),(960,100616052523143),(963,842268795951030387),(969,1026919682631073959),(971,132506990485680),(972,14020088508102268911645),(973,6899906541816393212058),(976,12550783082),(978,8929061901822569136274),(980,136905573728345),(981,842273746773524627),(983,16242204859),(984,103367400792108542938767439),(985,10738647067),(992,1089990971155439762),(994,34155991763780352463994912),(997,12618090910408166268998),(998,100616052621459),(999,27808651550416138681237526),(1004,1121528813870399686),(1006,37783211944479808718897181),(1007,100616052613262),(1009,101167352037514),(1010,8633913992245169840270),(1013,1040432681274720431),(1014,1040449723772100783),(1017,1026919682631098536),(1018,108208048433037489554079782),(1019,32342566145363964701524006),(1025,981886983818158173),(1027,13577312602188029493265),(1035,1053944573493633099),(1037,842274297670393994),(1039,842274297670402223),(1041,132502896590993),(1042,6863017558368784269427),(1043,101716571013289),(1044,118210050842799),(1045,8892294512816187367510),(1048,10067492891),(1049,1657386792259280913),(1053,103916131229862),(1054,8929061902373466005673),(1058,842269349196734606),(1064,8486186877131357364311),(1066,968376736571383955),(1067,14429905056),(1076,102816619479187)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1872408,get4 s1872408 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1872408 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x4bc2a1811f0b65 0x14c429688290a6e 0x47e11a83610a5e 0x4be0ab81530735) (w 0x4ce2ff83790bf9 0x2209bc1830bc9 0x1420d414f8566 0x54e22380ea82a3)) (q (w 0x55e05080a7092d 0x1400f806b0f49 0x1ae363811504ee 0x174208ac8510cb5) (w 0x2ee2b5854f0176 0xeec28a87210ba1 0x16cc1a485cd0d96 0x15ac385829706c2))) (q (q (w 0x14420b2c4510b96 0x9dc00d801f0662 0x17a20b8c1490622 0x18020c0c5d5088e) (w 0x115c10580d5021a 0x11b428a82470f32 0x6a43ba84e909c2 0x5e42ff856f1006)) (q (w 0x54c0d7870502d6 0x264095803700ae 0xddc0048347014e 0x11440a4813d0cd6) (w 0x43420486da821b 0x112c301410d827a 0x4360c0810d06fa 0x4340a9c4eb0b9d)))) (q (q (q (w 0x1fcc0ea86da821b 0xa041d9801f0ec6 0x24159827700b2 0x1aec1c883110292) (w 0x60e00a87ec80b3 0x6ac36d81e9031d 0xecc00d801f0ec6 0xe440c182770502)) (q (w 0x54c0a483110d76 0x241598181021a 0xacc0c181708037 0xd9405d410d8012) (w 0xcfc3b285cd077a 0xacc2e581650b66 0xd842df82e70802 0x2ee228870b0ad6))) (q (q (w 0x4342dc807b0896 0x606004801b0802 0xacc1d3828104ed 0x1c340de41878012) (w 0xe8404c82af04aa 0x112c0b280bb0eca 0xacc2df82e70302 0x100408685b90012)) (q (w 0x24c2e140bb8036 0xb7407f856b06c2 0x14429687a10b72 0x81c0a68163008a) (w 0x2ec00a80ab10aa 0x6c200810d0b72 0x1443d785b880a3 0x69a05dc01b0802))))) (q (q (q (q (w 0x1d140d786050562 0xab42368509048e 0x154c17380f50a06 0x82c07585f30352) (w 0x4f40e783ed00f6 0x4aa0a6c4510802 0x53435987ab00ba 0x60c0e787e307da)) (q (w 0x14409e80bb0292 0x177a028c01b0802 0x114029852f0126 0x17942b6836101fe) (w 0x175408785b70896 0x17542db831900a2 0x16b413b40bb80a2 0xe9c0d6801f02f2))) (q (q (w 0x17ac172809c803f 0xe8419081f4813b 0xcbc05785de829b 0x11540d7809d029a) (w 0xe5c051809b0dae 0x15b411a836101fe 0x7c0a1814b0bca 0x112c09e80bb01e2)) (q (w 0x175400d8401021e 0x1442db80090566 0x1f6428a8560803f 0xd2413085e70d96) (w 0x176c17387cf0b66 0xa5c05d808b003e 0x8d422585e5027a 0x1442ea856d06c2)))) (q (q (q (w 0x6e004801b0802 0x112c1ac80290bc9 0x3fc08b85df0a5e 0x7e087858d0bae) (w 0x6c07180090baa 0x14609e810c8053 0x1a9a04dc44b088e 0x14c204ec12b00ba)) (q (w 0xb240248601043e 0x11ec13482b50576 0x12f415480c908e2 0xb8c17484e7094e) (w 0x1c140b584f50eea 0xddc04e802700ae 0x14414b866b00b2 0x16440a480090bfe))) (q (q (w 0x60c2f985ef0bf2 0x1661be80588093 0x11c4134808f0639 0x12f41a4834b0532) (w 0x3d403885010962 0x144417383ed0256 0x154c02c8603021a 0x1240e787e300f6)) (q (w 0x26c2c885ef0be6 0x38c00481490306 0x23c14c84708093 0x4c43668757011a) (w 0x112c2dc407185ce 0x170c0b786cc811f 0x16fc17385c30222 0x27600482970a9e)))))) (q (q (q (q (q (w 0x1142e180890a59 0xb7435c80ff022e 0xa5c27585cf013a 0xb04004808f0b96) (w 0x12602485b9019e 0x3fc2e1816f00e1 0x2422380f70b9e 0x153c2c485bb01c6)) (q (w 0x16fc2dc80cf0582 0xa4024801a8113 0x121402e85928037 0x1743c0404981f2) (w 0x170c04d85f6811f 0x6e014801b06b2 0x164c053805d00a9 0x164a014c0cb019a))) (q (q (w 0xc6014876d0062 0xb44089836b06e1 0x17dc02ac00906b2 0x17429886110be6) (w 0xacc018804500a6 0x175400d85fd0012 0x3fc3a882448063 0x121416086ed0eee)) (q (w 0x17dc28785f30012 0x17f42ea80290062 0x1dc02640298036 0x734012844b06ca) (w 0x96c15140258116 0x6b40ac803f0f26 0x112c118823d01d2 0x121416086ed004a)))) (q (q (q (w 0x15c0bc879b088e 0x33c00482b30006 0xd642d140259052 0x99c17382970f9e) (w 0x29c18f848709a6 0xc6004808b0142 0x85c0d180d30f25 0x10c43d58365060e)) (q (w 0x198432c862103ae 0x1142d1865d0c6a 0xccc038403f80ba 0x14942948533009b) (w 0xd6400480550a8a 0x18f4049853680ab 0x3fc01f835900aa 0x9cc07e80f7008a))) (q (q (w 0xd1c223844b0062 0x20a407180090566 0xa401280cf0582 0x22012c3470036) (w 0x7e01480e3003e 0x44402684470ced 0xb042af865b06b2 0x9431d86130b4e)) (q (w 0xa4067801f1052 0x7e00d800901c6 0x40c32d83330d99 0xb641b082970abe) (w 0x18ec2be86730e0e 0x7c00d8009068e 0x9622584471052 0xa6032853d0f9d))))) (q (q (q (q (w 0x103c340874f0739 0x115c390813f03fa 0x5e426c8517035a 0x134c25784ab00ae) (w 0x22c05080a7063a 0x91a018c00904ce 0x214090812f0366 0x118c26c84fd023e)) (q (w 0x12ec25c882308da 0x5c0b5818b097e 0x16cc272834908de 0xde4081823506c2) (w 0xfea01fc009052e 0x1fd2026c1a70ee6 0x7c40fb8577027e 0x124411885171076))) (q (q (w 0x6bc415824703a2 0x1c9c1e783d9009a 0x20a4320837909b2 0x117413587f6809b) (w 0x69c096816d027e 0x6bc0d980c7082e 0x147412382a908ae 0x8d402684930976)) (q (w 0xde42cd860b0c6e 0xa5c01284470c82 0x18f41b08123002e 0x2422584511052) (w 0x5e411583e480ab 0x124c0d8824680e3 0x94223804d00aa 0x5c0388297046a)))) (q (q (q (w 0x20a431e83610246 0x136004844b08a2 0x1dd41e783dd02d9 0xea41cd84d509c6) (w 0x74409f82310672 0x1c94415800d004e 0x83c218881f0c86 0x1341058211041a)) (q (w 0x40c1b08123002e 0xbb4004829706f2 0x166c225863d007e 0x111c32080250c6e) (w 0xb642ac882900e2 0xa2006c8290a6e 0x552013c2e7052e 0x137c27184d703e6))) (q (q (w 0xaec12884a10946 0x7ac0228335066e 0xd741af837901fa 0xa5c13382e70052) (w 0xb3c31f403f8012 0x1c403388230026 0x166c31e8635001a 0x242ba80c10c16)) (q (w 0x11440cf844b1052 0xe32006c347003e 0x3c3ee81e1058e 0xed40e1801304c6) (w 0x93417186610b5e 0x2414b802905de 0xd6a009c2350036 0x4c32e867f06d2))))))) (q (q (q (q (q (q (w 0x3fc08c808b014e 0xe3c07e88450376 0x111c414806700a6 0x7c228819f0896) (w 0x940068267068e 0xc403940138012 0x111c33f82d905ce 0x11440cf80250896)) (q (w 0xc60068347003e 0x195c16c83b506d9 0xa5c01482e70cc2 0xacc11a80130062) (w 0x7c228819f088e 0x940068267068e 0x9c2c140138012 0x3413380130afe))) (q (q (w 0x11440048347033e 0x942258447003e 0xec0ab8664801b 0x51c232401381b6) (w 0x99c17740278412 0x121c14b831f0063 0x9c04580a709a6 0x36c116801306c2)) (q (w 0x112c012800d01ae 0x3600f8009088e 0xe7c05a82670bb5 0x1364198813f0042) (w 0x179409b82a90976 0x178c00485e90896 0x7c2b683610036 0x3bc37880d70186)))) (q (q (q (w 0x4e223800d021e 0x14c29780610bbd 0x112c2f280fd008a 0x7c006856d0026) (w 0x3c400181a48027 0x119c2ed4025821e 0xa5c22385e90062 0x22c012844b0bca)) (q (w 0x178c2b683610026 0x7c00d8009001a 0x10342078468801b 0xb841a6860501aa) (w 0xa41aa804303aa 0xafc02f8267000e 0x3b407880690be6 0xd1c04580ab0132))) (q (q (w 0x4e2fd85d50012 0xa840df85050bed 0x2415980030dda 0xe241c640038796) (w 0xaac0c6827d06f2 0x116422b82ff03ce 0x39c1c1839f073a 0x129426c851501ca)) (q (w 0x12fc25d86cb08c6 0x9600482670552 0x51c30885f31062 0x17f415986a7027e) (w 0xf2c00485ef0b22 0x115c0ed877a8077 0xb8417385170c06 0x99c15d80650942))))) (q (q (q (q (w 0x17430885930be6 0x4c001803b008a 0x15bc2ea85fd0566 0x3407583471006) (w 0xa5c07f801f08a2 0x6c1e5837f0012 0x1b2412985f68007 0x180439880138a3e)) (q (w 0xd1c40180090006 0x7c228800d01d6 0x4c004400381fe 0x794109401381fe) (w 0x2c412383ab075e 0x14c408d81b5100e 0x3fc2fc85910012 0xebc12083488077))) (q (q (w 0x8bc3e28291075a 0x1c941e4817d035e 0x36430282170b1e 0x6ec1d8855303c2) (w 0xec02981730232 0x132423686cb08d6 0x94c16784cf0986 0x115c1ec83e10bee)) (q (w 0x17f4004801308b2 0x17bc2c885d50036 0x3ac1a388030bf6 0x17fc07f801f08a2) (w 0x180a009c00d0006 0x1f2c18b839f0cde 0xdbc26184a90d2e 0x17cc3a881d304ce)))) (q (q (q (w 0x4fc0a386110b26 0x6ec2fb83b102fa 0x5cc411821f0232 0x17f400482b300a6) (w 0xea42bc403b81fe 0x2437084350be6 0x3c302404380f6 0x81c09f81470086)) (q (w 0x26403d840f0bfa 0xb441b884c30d2e 0xec29885f70236 0x175400d8009081e) (w 0x3fc1a3801f1006 0x4c30080030bfe 0xbc4298403b801a 0x10e07f81190bee))) (q (q (w 0xc9c1ff856504f1 0xea400a80ab078a 0x10a40d785f30656 0x354123874308d2) (w 0x175400482b30c0a 0x154c22880eb1006 0xca40408034809b 0xacc00a80ab02d2)) (q (w 0xd441a440358012 0xb9c1968335063a 0xd42f982670f62 0x241a384430c06) (w 0x17e42c885d50bfa 0x10c2a98085009a 0x12a436586c9092a 0x147c28d846d08c6)))))) (q (q (q (q (q (w 0xec22b85210a2a 0xc2ff80130c02 0x15bc00d800901fe 0x3407583471006) (w 0x122001c01f08a2 0x2cc18e40138f9a 0x12e423186d301ca 0xb9c268834b097e)) (q (w 0x4fc02287e4806b 0x17fc14b802500da 0x30c01a86030886 0x16440d485530026) (w 0xd1c401856f0bde 0x17cc133801f01d6 0x1754228800310ae 0x2400d800d0bfa))) (q (q (w 0x1c9402b87de804b 0xee2ea807b0b52 0xcac18181ed055d 0x26442b85f309a2) (w 0x26401d87b30c06 0x215c2f98267004a 0x17f42ea88030006 0x241a3801f001a)) (q (w 0x6424040038036 0x18e438b87df01b6 0xc2dc807b0b6e 0xb9c19485be801b) (w 0x7e00482b305c2 0x3f413280450571 0xd2406180c50526 0x115c20a801f0696)))) (q (q (q (w 0x1bd436585170b62 0xb441b884c3098a 0x3fc08c85c30a5a 0x26400e85cf001a) (w 0x17242db800900f6 0x16242e285b90036 0x15ac1b084510e16 0x13ec3d0400d8006)) (q (w 0x73409f80a50b7e 0x814103807f0032 0xacc1a380fd003e 0x16e42e485b70012) (w 0xa5c3d040198802 0x99c1738029003f 0x172400484cd0b7e 0xc2b583610b72))) (q (q (w 0xfc3d040258036 0x9400c80150b7e 0x17142dc801b0b92 0xc006854f0b76) (w 0x54a00cc00302a6 0x99c01a40258006 0x5405440298012 0x120401280290b7e)) (q (w 0x6406180d701b6 0xd84006854f0206 0x16dc228856b0e16 0xc2dc801b0b92) (w 0x29405c86b8801b 0xacc2df80ab00b6 0x10042dc85b70012 0xc094401982a6))))) (q (q (q (q (w 0x22c00f8030804b 0x54c00c80090b92 0xc2dc800d019e 0x22401283470036) (w 0x33c00c8313004a 0xc2db85b9001a 0x1a34001c3470036 0x180c22684410ca6)) (q (w 0x6e0318276801b 0x7e3b183d5104d 0x32012c4450019 0x10ec0064029888e) (w 0x156c19b86548063 0xd618d831d05ce 0x181a01dc05301f9 0x10040ef403f8006))) (q (q (w 0x126200813c8087 0x32026c4090019 0x10043d2405583b2 0x17e200859480b7) (w 0xf8a030c4010cd9 0x10041c340638802 0x1a6200814480cb 0x2b2036c4011079)) (q (w 0x100405240718802 0x1fe20087c080ef 0x3200ec01d0019 0x1004028405980b2) (w 0x206200815080a3 0x1aa042c40102e1 0x19ac006406b8802 0x57408c8022801b)))) (q (q (q (w 0x1d400280bd017e 0x412002c1f900f2 0x10e4021800500ea 0x17b2002c21d083e) (w 0x1a0a011c5dd0006 0x1b3a021c64f0006 0x1e637584410006 0x8a044c5870dad)) (q (w 0x20a4049c44d0882 0xbdc37681248137 0x174c00185c0813b 0x1104052c44d0147) (w 0xfe01f85f48153 0x13da056c0250062 0x113401140af859e 0x2ce0f1848a8047))) (q (q (w 0x2d636d82290e09 0x9da05cc6b30091 0x17408440bb8256 0x2f439580ba817b) (w 0x57a05dc17b0d66 0xa5c2cc401b8036 0x35c375834f09a6 0x112c02440bd8186)) (q (w 0x12602e814f04ee 0x110402481490045 0x52405c80848047 0x2940a780230126) (w 0x110433840238882 0x11342fd864b0006 0x2e00580498bf6 0x1a052c0490b1d)))))))) (q (q (q (q (q (q (w 0x12411d40078092 0x2e601485ee8093 0x16ea060c4410bdd 0x1834179847d0a1e) (w 0x7bc060861b06b2 0xa1c27b832b064a 0x3fc08b853305a2 0x92435c80f7008a)) (q (w 0x3062eb80ab0496 0x1ce4010807f064d 0x334065805b08fa 0x2ac05c80d1019e) (w 0x8600480c10bae 0x155202dc6ef05f1 0x16ec2f7833305b2 0x45c1c7407f8bae))) (q (q (w 0x1fc13682d10a66 0x18242f785bb019e 0x924010860b029e 0x86307824d0496) (w 0x5ac0bd83d30c29 0x185c29987271046 0xc5c05782d1095e 0x20a4305807f04da)) (q (w 0x92400485ef0b76 0x175c126824f0496 0x183c01085710216 0x173400b86008043) (w 0x17dc05b8096802f 0x175442b85f300f6 0x2de3a885f680ff 0x1ec2ea885700fe)))) (q (q (q (w 0xc5409f809e80ff 0x164c02f85f5070a 0x17402b80310506 0x3ec06185ff008a) (w 0xe5c2dc8013087a 0x175442b85f304ce 0x1fc02fc08b0012 0x17d416685f680ff)) (q (w 0x6a4018843f00be 0xfec162842f0276 0x6e41f4879707fa 0x17cc2dc807f0c02) (w 0x1ec2a985d510ae 0xc421e805080bf 0x27a03fc5b90baa 0x20942fa813f05ce))) (q (q (w 0x17fc392803101ba 0x4c21e870f0186 0x1fc2fe826700be 0x17cc2dc80090762) (w 0x1bea02fc5d510ae 0x17d40188267052e 0x30c06e85ff0bfa 0x24009843d00fe)) (q (w 0x175442b85f30b72 0x85c052832b0e4a 0x16e402f8139083e 0x23c141405f8baa) (w 0x23e2dc85d50026 0xc421e88170a55 0x164c01c87050bfa 0x3ec1a680a1014e))))) (q (q (q (q (w 0x215c2f980090fbe 0x30c047803f0bea 0xc62dc85d50026 0x1f436d800f0bed) (w 0x17402b80f30b26 0x17542dc80130062 0xfc02f800f8c0a 0x4040e44013811e)) (q (w 0x17dc1b9836f05a2 0xd1c3d884a90986 0x17f400980ff0012 0xe7c22481328063) (w 0x14c4029821f027e 0x1364261837305a2 0x17f400484af0952 0x51c14140398b72))) (q (q (w 0x1754029821f0076 0x126c08d405f8b72 0x3f400080d108ea 0x1bc02380450022) (w 0xbac045805f0a62 0x17dc01c83170636 0x17f413380ff0b22 0xe62fa80210012)) (q (w 0xeac216869b1065 0x11e004860501aa 0x24403380b10235 0x11cc23a80d10096) (w 0xb4230800101fa 0xbac022808b0022 0x41c1618097015e 0x17d401c80170bee)))) (q (q (q (w 0x175400482670062 0x17f400980ff0b22 0x37404e40018042 0x74c103808900ee) (w 0x5a400a808100ca 0x175400482b30156 0xa2c03140138b72 0x81c05f81a1000a)) (q (w 0xabc10e803d00ea 0x1bb42c985f70ea2 0x204141803b01fa 0x43a0832b0b72) (w 0xb62ea80130be6 0x40168099016d 0xb62ea80130be6 0x87404c8005040d))) (q (q (w 0xfc2fb8751055e 0x41958741005a 0x2b42ea80130be6 0x9403f803e8003) (w 0x112401f40058002 0x14028807f0027 0x62dc85d50002 0x1fac3f6804d030d)) (q (w 0x17540a0805104be 0x1f8a002c0010b72 0x50400281cf003e 0x7e2ea85b90002) (w 0x410d806d0159 0x5a012c5b90baa 0x3542f9834d012a 0x22c04c80ab057e)))))) (q (q (q (q (q (w 0x40a082070fc6 0xb630285b90baa 0x21c2fb40318bfa 0x3fc01c80170077) (w 0x2417385f5011e 0x154c10586050bfa 0x42ea8219069a 0xe601880150be6)) (q (w 0x154c302803b0011 0x5dc093403b81fe 0x40a08083057e 0x3a01ec5b90baa) (w 0x3401e80170076 0x82c10c81610072 0x7c2fe80250062 0x16e42ea80010282))) (q (q (w 0xdc0068592801f 0x5040b081ab00ba 0x362dc85d50002 0x98427f84a50081) (w 0x17f400d83a501ea 0x343248531008e 0xdc022805d00a6 0x59c1a688270356)) (q (w 0x86c10c801502c2 0x16e400081410012 0x12006c5d5002e 0x43f6806900b2) (w 0xb2002c5b90baa 0x1600285fd004a 0x4a006c00f001a 0xafc0c2800504ea)))) (q (q (q (w 0x16e42ea800d0106 0x2a4000c001026a 0x1440e780ba800b 0x400284310292) (w 0x2a2006c0010052 0x36000800d0136 0x74038844d0031 0x2ac42b809b040e)) (q (w 0x3e00680010626 0x2009c4410001 0x110405140178dc6 0x170439387748033) (w 0x1134000401b895e 0x402d8004803b 0xe7c37f8198803f 0x440d8004804b))) (q (q (w 0x19ec1bc8024805b 0xacc00186450c32 0x1ea401a40258012 0xe7c26d84b10636) (w 0x1934319837904ce 0x64400381f7004a 0x113401482310086 0xb40bc80570882)) (q (w 0x3400080090896 0x4fc04c808b001e 0x7c0ff80050282 0x1c06d8724800f) (w 0x1e00080050862 0x4003802f0059 0x29c03c4007800a 0x3600080d701b6))))) (q (q (q (q (w 0x44015808d0165 0x1dd418e82f50806 0x1c9c36984fd0576 0xde425d84b9094a) (w 0x134c05e82e7052e 0xacc375811d0a9a 0x99c00080d701b6 0xcc2007c0210012)) (q (w 0x3c000814700ba 0x4003807b0896 0x154013400f801a 0x36000800d001e) (w 0x37c00680190001 0x37c00c400d8002 0x1ca432d400f8002 0x19342be82970206))) (q (q (w 0x13c05a86730abe 0x1ec00480a700ba 0x33c06f80c3000e 0x21423f40118002) (w 0x5400482b30256 0x406b80db000e 0x4405a81148033 0x3c00c80a700ba)) (q (w 0x34003807b0002 0x1912006c0010052 0x3431980030026 0x1c00a800101be) (w 0x1912007c033001b 0x113431984410006 0x4600380150002 0x4e004829701c1)))) (q (q (q (w 0x5e40078869024d 0xc2d040198002 0x5401180288007 0x6a00fc001000e) (w 0xa400b806106f2 0x4400080090566 0x1e1c01440178b92 0xc6c25485090e86)) (q (w 0x172413380170116 0x82c0048337003e 0x1ec2a7816b0022 0x40bf85cb000e) (w 0x85c00540178032 0x5d400b85d10436 0x2e00c80070002 0x34005877901f9))) (q (q (w 0x4c241400b8032 0x1140b585cb06f2 0x400c800b0052 0x2e004801104ce) (w 0x5400482b300d5 0x260008029000e 0x242e4844b0015 0x1b12004c0010032)) (q (w 0x6b402b88690006 0x14007801d0882 0x1ca001c0010012 0x68c0d082310092) (w 0x56c03d800f0912 0x1c00181fd03f2 0x24c002800d0002 0x2))))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit344456.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H4_R1_H3_R1.H3 := by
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
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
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
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z554 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z558 := (m.upC 10 1 [2, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z569 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z610 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z647 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z711 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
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
  have Z804 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z805 := (m.upC 15 1 [14, 13, 7] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z912 := (m.upC 17 1 [21, 49] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z999 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1211 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1214 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1218 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1227 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1232 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1265 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1274 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1277 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1308 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1322 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1423 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1483 := (m.upC 28 1 [29, 12, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1491 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1492 := (m.upC 28 1 [24, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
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
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1764 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1765 := (m.upC 34 0 [38, 50, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1855 := (m.upC 36 0 [37, 38, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2047 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2137 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2956 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2957 := (m.upC 56 1 [60, 40, 24] (by decide))
  have Z2962 := (m.lowC 56 1 [57, 58, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2995 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3151 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3153 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3162 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3163 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3164 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3166 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3175 := (m.lowC 60 1 [61, 56, 52, 44, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3229 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3248 := (m.upC 62 1 [63, 60] (by decide))
  have Z3254 := (m.upC 62 1 [60, 54] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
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
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3896 := (m.pairC 7 0 13 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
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
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3937 := (m.pairC 11 0 56 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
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
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4011 := (m.pairC 16 0 56 0 (by decide))
  have Z4012 := (m.pairC 16 1 56 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4016 := (m.pairC 16 1 61 0 (by decide))
  have Z4017 := (m.pairC 22 0 26 0 (by decide))
  have Z4018 := (m.pairC 22 0 28 0 (by decide))
  have Z4020 := (m.pairC 22 0 32 0 (by decide))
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
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4085 := (m.pairC 32 0 47 0 (by decide))
  have Z4088 := (m.pairC 32 0 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4095 := (m.pairC 32 0 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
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
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4147 := (m.pairC 49 0 56 0 (by decide))
  have Z4148 := (m.pairC 49 1 56 0 (by decide))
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
  intro h31 h32 h55 h59 h61 h79 h95 h96 h97 h112 h123 h125
  have u31 := posOk (f:=f) (i:=31) ((cell (p:=z) (x:=30) (s:=0) (by decide) (by decide)).mpr h31)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u31 Z3236 31) 63)
  have u47 := (R u63 (R u31 Z3246 31) 63)
  have u128 := (R u127 (R u125 Z3248 125) 127)
  have u119 := (R u127 (R u125 Z3254 125) 127)
  have u111 := (R u127 (R u125 Z3255 125) 127)
  have u2 := Z3893
  have u66 := Z3894
  have u29 := (R u63 (R u32 (R u31 Z1557 31) 32) 63)
  have u27 := (R u63 (R u32 (R u31 Z1560 31) 32) 63)
  have u23 := (R u63 (R u32 (R u31 Z1562 31) 32) 63)
  have good : Claims4 f s1872408 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1388 u95 95),Z2912,(R Z4061 u29 29)⟩,⟨(R u65 Z452 65),(R u98 Z1827 98),Z3489,Z4160⟩,⟨Z788,(R u98 Z2145 98),Z3840,Z788⟩,⟨Z1071,(R Z2538 u97 97),Z3957,Z1071⟩⟩,⟨⟨(R u65 Z130 65),(R Z1441 u96 96),Z3016,(R Z4105 u112 112)⟩,⟨(R u79 Z550 79),Z1894,Z3682,(R u79 Z550 79)⟩,⟨(R u18 (R u1 Z838 1) 18),Z2205,Z3879,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1161,(R (R Z2641 u119 119) u123 123),Z3998,Z1161⟩⟩,⟨⟨Z276,Z1546,(R u127 (R u125 Z3154 125) 127),Z4121⟩,⟨Z616,(R (R Z2009 u111 111) u119 119),Z3756,Z616⟩,⟨Z948,Z2258,Z3913,Z948⟩,⟨Z1224,Z2690,(R Z4024 u23 23),Z1224⟩⟩,⟨⟨Z345,Z1746,Z3319,(R Z4138 u112 112)⟩,⟨Z669,Z2064,Z3801,Z669⟩,⟨(R u82 Z1007 82),Z2339,Z3935,(R u82 Z1007 82)⟩,⟨Z1288,Z2768,(R Z4043 u27 27),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),(R (R Z1393 u95 95) u123 123),(R u125 Z2956 125),Z4079⟩,⟨(R Z511 u66 66),(R u98 Z1837 98),Z3553,Z4164⟩,⟨Z792,(R u98 Z2154 98),Z3858,Z792⟩,⟨(R u18 Z1081 18),(R u34 (R u18 Z2557 18) 34),(R Z3981 u23 23),(R u18 Z1081 18)⟩⟩,⟨⟨(R u1 Z205 1),Z1490,(R (R Z3093 u59 59) u64 64),Z4109⟩,⟨(R u79 Z556 79),(R Z1904 u97 97),Z3716,(R u79 Z556 79)⟩,⟨(R u82 (R u65 Z864 65) 82),(R (R Z2222 u111 111) u123 123),Z3898,(R u82 (R u65 Z864 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2647,Z4006,(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z307,(R u34 (R u1 Z1663 1) 34),(R u127 (R u125 Z3164 125) 127),Z4125⟩,⟨(R (R Z639 u15 15) u29 29),Z2014,Z3761,(R (R Z639 u15 15) u29 29)⟩,⟨Z961,(R (R Z2297 u47 47) u61 61),Z3917,Z961⟩,⟨(R Z1233 u96 96),Z2699,(R Z4028 u23 23),(R Z1233 u96 96)⟩⟩,⟨⟨Z381,Z1764,Z3333,Z4146⟩,⟨Z711,Z2077,Z3809,Z711⟩,⟨(R u82 Z1012 82),(R Z2378 u112 112),Z3942,(R u82 Z1012 82)⟩,⟨(R u82 Z1316 82),Z2794,(R Z4047 u27 27),(R u82 Z1316 82)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u32 Z1413 32),Z2966,Z4088⟩,⟨(R (R Z533 u15 15) u27 27),Z1852,Z3615,(R (R Z533 u15 15) u27 27)⟩,⟨(R u32 Z796 32),(R u98 Z2163 98),Z3866,(R u32 Z796 32)⟩,⟨(R u82 Z1107 82),(R u98 (R u82 Z2583 82) 98),(R Z3985 u29 29),(R u82 Z1107 82)⟩⟩,⟨⟨(R u65 Z225 65),(R Z1494 u95 95),Z3117,Z4113⟩,⟨Z565,Z1955,Z3722,Z565⟩,⟨(R u82 Z902 82),Z2229,(R Z3902 u29 29),(R u82 Z902 82)⟩,⟨(R u32 Z1196 32),Z2655,Z4012,(R u32 Z1196 32)⟩⟩,⟨⟨(R u79 Z331 79),(R u34 (R Z1729 u2 2) 34),Z3177,Z4129⟩,⟨(R u79 Z648 79),Z2020,Z3774,(R u79 Z648 79)⟩,⟨Z967,(R Z2324 u111 111),(R Z3923 u27 27),Z967⟩,⟨Z1262,(R (R Z2722 u55 55) u61 61),(R Z4032 u23 23),Z1262⟩⟩,⟨⟨Z406,Z1790,Z3384,Z4152⟩,⟨(R u79 Z755 79),Z2102,Z3828,(R u79 Z755 79)⟩,⟨Z1052,(R (R Z2459 u47 47) u64 64),Z3947,Z1052⟩,⟨(R u82 Z1325 82),(R (R Z2883 u55 55) u64 64),(R Z4053 u29 29),(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z1428,Z2977,Z4097⟩,⟨(R u79 Z544 79),Z1867,Z3632,(R u79 Z544 79)⟩,⟨(R u79 Z808 79),(R (R Z2193 u47 47) u59 59),Z3875,(R u79 Z808 79)⟩,⟨(R u82 Z1115 82),(R (R Z2615 u55 55) u59 59),Z3994,(R u82 Z1115 82)⟩⟩,⟨⟨(R u65 Z237 65),Z1520,(R (R Z3122 u123 123) u128 128),Z4117⟩,⟨Z607,(R (R Z1983 u47 47) u55 55),Z3737,Z607⟩,⟨(R u82 Z910 82),Z2242,Z3908,(R u82 Z910 82)⟩,⟨Z1212,Z2673,(R (R Z4018 u23 23) u29 29),Z1212⟩⟩,⟨⟨(R u79 Z341 79),(R u98 Z1739 98),(R (R Z3201 u61 61) u64 64),(R Z4134 u112 112)⟩,⟨(R u79 Z657 79),Z2041,Z3789,(R u79 Z657 79)⟩,⟨(R u82 Z997 82),Z2332,Z3929,(R u82 Z997 82)⟩,⟨Z1274,Z2753,(R Z4038 u27 27),Z1274⟩⟩,⟨⟨(R u65 Z446 65),(R Z1795 u97 97),Z3446,Z4156⟩,⟨(R (R (R u79 Z774 79) u95 95) u111 111),(R Z2112 u97 97),Z3833,(R (R (R u79 Z774 79) u95 95) u111 111)⟩,⟨Z1063,Z2499,(R Z3952 u112 112),Z1063⟩,⟨Z1369,(R (R Z2906 u119 119) u128 128),(R Z4057 u29 29),Z1369⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R Z1389 u95 95) u123 123),(R (R Z2933 u59 59) u61 61),(R Z4062 u29 29)⟩,⟨Z455,(R u98 Z1828 98),Z3495,Z4161⟩,⟨(R u32 Z789 32),(R u98 Z2148 98),Z3841,(R u32 Z789 32)⟩,⟨Z1072,(R Z2539 u97 97),Z3958,Z1072⟩⟩,⟨⟨(R Z190 u66 66),(R Z1446 u96 96),Z3017,Z4106⟩,⟨(R u79 Z551 79),(R Z1899 u97 97),Z3683,(R u79 Z551 79)⟩,⟨(R u18 (R u1 Z840 1) 18),(R (R Z2217 u111 111) u123 123),Z3881,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,(R (R Z2642 u119 119) u123 123),(R Z4000 u112 112),Z1167⟩⟩,⟨⟨Z281,(R Z1552 u96 96),(R u127 (R u125 Z3161 125) 127),Z4122⟩,⟨Z618,(R (R Z2010 u111 111) u119 119),Z3758,Z618⟩,⟨Z950,Z2259,Z3914,Z950⟩,⟨Z1227,Z2691,(R (R Z4025 u23 23) u112 112),Z1227⟩⟩,⟨⟨(R u79 Z346 79),Z1751,Z3321,(R Z4139 u112 112)⟩,⟨Z671,Z2065,Z3803,Z671⟩,⟨(R u82 Z1009 82),Z2345,Z3937,(R u82 Z1009 82)⟩,⟨(R u18 Z1297 18),Z2781,(R Z4044 u27 27),(R u18 Z1297 18)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1394,(R u125 Z2957 125),Z4081⟩,⟨Z512,(R u98 Z1838 98),Z3559,Z4165⟩,⟨(R u32 Z793 32),(R u98 Z2157 98),Z3859,(R u32 Z793 32)⟩,⟨(R u18 Z1083 18),(R u34 (R u18 Z2560 18) 34),(R Z3982 u23 23),(R u18 Z1083 18)⟩⟩,⟨⟨(R u1 Z206 1),(R u125 Z1491 125),(R (R Z3094 u59 59) u64 64),Z4110⟩,⟨(R u79 Z557 79),(R u34 Z1924 34),Z3718,(R u79 Z557 79)⟩,⟨(R u82 (R u65 Z866 65) 82),Z2223,Z3899,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2652,Z4008,(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨(R (R Z321 u15 15) u23 23),(R u34 (R u1 Z1666 1) 34),(R u127 (R u125 Z3165 125) 127),Z4126⟩,⟨(R u79 Z645 79),Z2016,Z3762,(R u79 Z645 79)⟩,⟨Z962,(R (R Z2299 u47 47) u61 61),Z3918,Z962⟩,⟨(R Z1234 u96 96),Z2700,(R Z4029 u23 23),(R Z1234 u96 96)⟩⟩,⟨⟨Z388,Z1765,Z3335,Z4147⟩,⟨Z722,Z2080,Z3823,Z722⟩,⟨Z1023,(R Z2379 u112 112),(R Z3943 u23 23),Z1023⟩,⟨(R u82 Z1319 82),Z2800,(R Z4048 u27 27),(R u82 Z1319 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R Z1418 u27 27),Z2969,Z4091⟩,⟨(R u79 Z539 79),Z1854,Z3617,(R u79 Z539 79)⟩,⟨(R u32 Z797 32),Z2170,Z3868,(R u32 Z797 32)⟩,⟨(R u82 Z1108 82),(R u98 (R u82 Z2586 82) 98),(R Z3986 u29 29),(R u82 Z1108 82)⟩⟩,⟨⟨(R u65 Z227 65),Z1500,(R (R Z3118 u123 123) u128 128),Z4114⟩,⟨Z569,Z1958,Z3724,Z569⟩,⟨(R u82 Z903 82),Z2230,Z3904,(R u82 Z903 82)⟩,⟨(R u32 Z1199 32),Z2656,Z4014,(R u32 Z1199 32)⟩⟩,⟨⟨(R u79 Z334 79),(R u98 Z1735 98),(R (R Z3198 u61 61) u64 64),Z4130⟩,⟨Z650,Z2021,Z3784,Z650⟩,⟨(R u18 Z972 18),Z2329,(R Z3924 u29 29),(R u18 Z972 18)⟩,⟨Z1264,(R (R Z2726 u55 55) u61 61),(R Z4033 u23 23),Z1264⟩⟩,⟨⟨(R u1 Z424 1),Z1791,Z3385,Z4153⟩,⟨(R u79 Z761 79),Z2103,Z3829,(R u79 Z761 79)⟩,⟨Z1053,(R (R Z2460 u47 47) u64 64),Z3949,Z1053⟩,⟨(R u82 Z1328 82),(R (R Z2884 u55 55) u64 64),(R Z4054 u29 29),(R u82 Z1328 82)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z1429,Z2989,Z4101⟩,⟨(R u79 Z545 79),Z1868,Z3639,(R u79 Z545 79)⟩,⟨(R (R Z829 u96 96) u112 112),(R (R Z2195 u47 47) u59 59),Z3876,(R (R Z829 u96 96) u112 112)⟩,⟨(R u82 Z1120 82),(R (R Z2616 u55 55) u59 59),Z3995,(R u82 Z1120 82)⟩⟩,⟨⟨(R u65 Z238 65),Z1532,(R u127 (R u125 Z3151 125) 127),Z4118⟩,⟨Z610,(R (R Z1984 u47 47) u55 55),Z3738,Z610⟩,⟨(R u82 Z912 82),Z2252,(R Z3909 u112 112),(R u82 Z912 82)⟩,⟨Z1214,Z2678,(R Z4020 u23 23),Z1214⟩⟩,⟨⟨Z342,(R u98 Z1740 98),(R Z3229 u128 128),(R Z4135 u112 112)⟩,⟨(R u79 Z658 79),Z2047,Z3791,(R u79 Z658 79)⟩,⟨(R u82 Z998 82),Z2333,Z3930,(R u82 Z998 82)⟩,⟨Z1277,Z2755,(R Z4039 u27 27),Z1277⟩⟩,⟨⟨(R u65 Z447 65),(R Z1796 u97 97),Z3449,Z4157⟩,⟨(R (R (R u79 Z775 79) u95 95) u111 111),(R Z2115 u97 97),Z3835,(R (R (R u79 Z775 79) u95 95) u111 111)⟩,⟨Z1064,Z2511,Z3954,Z1064⟩,⟨Z1370,(R (R Z2907 u119 119) u128 128),(R Z4058 u29 29),Z1370⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z1390 u95 95) u123 123),(R (R Z2934 u59 59) u61 61),(R Z4063 u29 29)⟩,⟨Z460,(R u98 Z1829 98),Z3496,Z4162⟩,⟨Z790,(R u98 Z2151 98),Z3848,Z790⟩,⟨Z1074,Z2541,Z3959,Z1074⟩⟩,⟨⟨(R Z191 u66 66),(R u125 Z1480 125),Z3071,Z4107⟩,⟨Z554,(R Z1900 u97 97),Z3684,Z554⟩,⟨(R u82 (R u65 Z859 65) 82),(R (R Z2219 u111 111) u123 123),Z3895,(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),(R (R Z2645 u119 119) u123 123),Z4002,(R Z1176 u95 95)⟩⟩,⟨⟨Z300,(R u32 (R u31 Z1607 31) 32),(R u127 (R u125 Z3162 125) 127),Z4123⟩,⟨Z625,Z2011,Z3759,Z625⟩,⟨Z952,(R Z2271 u112 112),Z3915,Z952⟩,⟨(R Z1229 u96 96),Z2696,(R Z4026 u23 23),(R Z1229 u96 96)⟩⟩,⟨⟨Z349,Z1752,Z3323,(R Z4140 u112 112)⟩,⟨Z694,Z2074,Z3806,Z694⟩,⟨(R u82 Z1010 82),Z2374,Z3938,(R u82 Z1010 82)⟩,⟨(R u18 Z1303 18),Z2783,(R Z4045 u27 27),(R u18 Z1303 18)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1406 32),(R Z2962 u123 123),Z4083⟩,⟨Z516,(R u98 Z1839 98),Z3582,Z4166⟩,⟨(R u32 Z794 32),(R u98 Z2158 98),Z3860,(R u32 Z794 32)⟩,⟨(R u18 Z1095 18),(R u34 (R u18 Z2561 18) 34),(R Z3983 u27 27),(R u18 Z1095 18)⟩⟩,⟨⟨(R u1 Z207 1),(R u125 Z1492 125),(R (R Z3096 u59 59) u64 64),Z4111⟩,⟨Z558,(R u98 Z1932 98),Z3719,Z558⟩,⟨(R u18 (R Z900 u2 2) 18),Z2227,(R Z3900 u23 23),(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2653,Z4010,(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨(R u79 Z328 79),(R u34 (R u1 Z1668 1) 34),(R u127 (R u125 Z3166 125) 127),Z4127⟩,⟨(R u79 Z646 79),Z2017,Z3763,(R u79 Z646 79)⟩,⟨Z963,(R (R Z2300 u47 47) u61 61),Z3921,Z963⟩,⟨Z1235,Z2706,(R Z4030 u23 23),Z1235⟩⟩,⟨⟨Z399,Z1780,Z3339,Z4148⟩,⟨(R u79 Z751 79),Z2083,Z3826,(R u79 Z751 79)⟩,⟨(R (R Z1044 u23 23) u29 29),(R (R Z2456 u47 47) u64 64),(R Z3944 u27 27),(R (R Z1044 u23 23) u29 29)⟩,⟨(R u82 Z1322 82),Z2804,(R Z4049 u27 27),(R u82 Z1322 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1423,Z2971,Z4093⟩,⟨Z541,Z1855,Z3619,Z541⟩,⟨(R u79 Z804 79),Z2174,Z3873,(R u79 Z804 79)⟩,⟨(R u82 Z1109 82),(R u98 (R u82 Z2587 82) 98),Z3991,(R u82 Z1109 82)⟩⟩,⟨⟨(R u65 Z231 65),(R u32 Z1516 32),(R (R Z3119 u123 123) u128 128),(R Z4115 u112 112)⟩,⟨Z597,(R (R Z1979 u47 47) u55 55),Z3733,Z597⟩,⟨(R u82 Z906 82),Z2232,Z3906,(R u82 Z906 82)⟩,⟨(R u32 Z1202 32),Z2664,Z4016,(R u32 Z1202 32)⟩⟩,⟨⟨(R u79 Z335 79),(R u98 Z1736 98),(R (R Z3199 u61 61) u64 64),Z4131⟩,⟨Z652,Z2031,Z3786,Z652⟩,⟨(R u18 Z974 18),Z2330,Z3926,(R u18 Z974 18)⟩,⟨Z1265,(R u125 Z2744 125),(R (R Z4034 u27 27) u29 29),Z1265⟩⟩,⟨⟨(R u65 Z440 65),Z1792,Z3427,Z4154⟩,⟨(R (R u79 Z771 79) u95 95),Z2106,Z3830,(R (R u79 Z771 79) u95 95)⟩,⟨Z1057,(R Z2461 u64 64),Z3950,Z1057⟩,⟨(R u82 Z1329 82),Z2901,(R Z4055 u29 29),(R u82 Z1329 82)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z1430,Z2995,Z4103⟩,⟨Z546,Z1882,Z3641,Z546⟩,⟨Z830,(R (R Z2196 u47 47) u59 59),Z3877,Z830⟩,⟨Z1126,(R (R Z2619 u55 55) u59 59),Z3996,Z1126⟩⟩,⟨⟨(R u65 Z239 65),Z1534,(R u127 (R u125 Z3152 125) 127),Z4119⟩,⟨Z614,Z1985,Z3739,Z614⟩,⟨(R u82 (R Z916 u66 66) 82),Z2253,Z3911,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1215,Z2681,(R Z4022 u23 23),Z1215⟩⟩,⟨⟨(R u79 Z343 79),(R u98 Z1742 98),Z3317,(R Z4136 u112 112)⟩,⟨(R u79 Z659 79),(R Z2059 u112 112),Z3792,(R u79 Z659 79)⟩,⟨(R u82 Z999 82),Z2335,(R Z3931 u112 112),(R u82 Z999 82)⟩,⟨Z1285,Z2762,(R Z4040 u27 27),Z1285⟩⟩,⟨⟨(R u65 Z449 65),(R u34 Z1811 34),Z3458,Z4158⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u34 Z2125 34),Z3837,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨Z1065,Z2525,Z3955,Z1065⟩,⟨Z1375,(R (R Z2909 u119 119) u128 128),(R Z4059 u29 29),Z1375⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1392 u95 95) u123 123),(R (R Z2938 u59 59) u61 61),(R Z4064 u29 29)⟩,⟨(R Z510 u66 66),(R u98 Z1836 98),Z3517,Z4163⟩,⟨(R u32 Z791 32),(R u98 Z2152 98),Z3854,(R u32 Z791 32)⟩,⟨Z1076,(R u34 (R u18 Z2551 18) 34),Z3960,Z1076⟩⟩,⟨⟨Z194,(R u125 Z1483 125),(R (R Z3092 u59 59) u64 64),Z4108⟩,⟨(R u79 Z555 79),(R Z1903 u97 97),Z3686,(R u79 Z555 79)⟩,⟨(R u82 (R u65 Z862 65) 82),(R (R Z2221 u111 111) u123 123),Z3896,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),(R (R Z2646 u119 119) u123 123),Z4005,(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z304,(R (R u32 Z1632 32) u64 64),(R u127 (R u125 Z3163 125) 127),(R Z4124 u112 112)⟩,⟨Z627,Z2013,Z3760,Z627⟩,⟨Z960,Z2276,Z3916,Z960⟩,⟨(R Z1232 u96 96),Z2697,(R Z4027 u23 23),(R Z1232 u96 96)⟩⟩,⟨⟨Z353,Z1763,Z3328,Z4142⟩,⟨Z695,Z2076,Z3808,Z695⟩,⟨(R u82 Z1011 82),Z2375,Z3939,(R u82 Z1011 82)⟩,⟨(R u18 Z1308 18),Z2788,(R Z4046 u27 27),(R u18 Z1308 18)⟩⟩⟩,⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),(R u32 Z1411 32),Z2965,(R Z4085 u112 112)⟩,⟨Z521,(R u98 Z1841 98),Z3613,Z4167⟩,⟨Z795,(R u98 Z2160 98),Z3861,Z795⟩,⟨(R u82 Z1103 82),(R u98 (R u82 Z2577 82) 98),(R Z3984 u27 27),(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z221 65),(R u125 Z1493 125),Z3112,Z4112⟩,⟨Z562,(R u98 Z1937 98),Z3721,Z562⟩,⟨(R u82 Z901 82),Z2228,(R Z3901 u27 27),(R u82 Z901 82)⟩,⟨Z1182,Z2654,Z4011,Z1182⟩⟩,⟨⟨Z329,(R u34 (R u1 Z1669 1) 34),(R u125 Z3175 125),Z4128⟩,⟨(R u79 Z647 79),Z2019,Z3764,(R u79 Z647 79)⟩,⟨Z966,(R (R Z2302 u47 47) u61 61),(R Z3922 u23 23),Z966⟩,⟨(R (R Z1256 u27 27) u29 29),(R (R Z2721 u55 55) u61 61),(R Z4031 u23 23),(R (R Z1256 u27 27) u29 29)⟩⟩,⟨⟨Z402,Z1789,Z3341,Z4150⟩,⟨(R u79 Z752 79),Z2094,Z3827,(R u79 Z752 79)⟩,⟨Z1051,(R (R Z2458 u47 47) u64 64),(R Z3945 u29 29),Z1051⟩,⟨(R u82 Z1323 82),(R (R Z2880 u55 55) u64 64),(R Z4051 u29 29),(R u82 Z1323 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z1424,Z2972,Z4095⟩,⟨(R u79 Z543 79),Z1866,Z3620,(R u79 Z543 79)⟩,⟨(R u79 Z805 79),(R (R Z2191 u47 47) u59 59),Z3874,(R u79 Z805 79)⟩,⟨(R u82 Z1113 82),Z2594,Z3993,(R u82 Z1113 82)⟩⟩,⟨⟨(R u65 Z232 65),Z1519,(R (R Z3120 u123 123) u128 128),Z4116⟩,⟨Z598,(R (R Z1982 u47 47) u55 55),Z3735,Z598⟩,⟨(R u82 Z907 82),Z2233,Z3907,(R u82 Z907 82)⟩,⟨Z1211,Z2665,(R (R Z4017 u23 23) u27 27),Z1211⟩⟩,⟨⟨(R u79 Z340 79),(R u98 Z1737 98),(R (R Z3200 u61 61) u64 64),Z4132⟩,⟨(R u79 Z656 79),Z2040,Z3787,(R u79 Z656 79)⟩,⟨(R u18 Z985 18),Z2331,Z3928,(R u18 Z985 18)⟩,⟨Z1273,(R Z2749 u119 119),(R Z4036 u27 27),Z1273⟩⟩,⟨⟨(R u65 Z443 65),(R Z1794 u97 97),Z3445,Z4155⟩,⟨(R (R (R u79 Z773 79) u95 95) u111 111),Z2109,Z3831,(R (R (R u79 Z773 79) u95 95) u111 111)⟩,⟨Z1058,Z2488,Z3951,Z1058⟩,⟨(R u82 Z1332 82),Z2904,(R (R Z4056 u29 29) u112 112),(R u82 Z1332 82)⟩⟩⟩,⟨⟨⟨(R u65 Z129 65),Z1436,Z3004,Z4104⟩,⟨Z548,Z1892,Z3680,Z548⟩,⟨(R u18 (R u1 Z836 1) 18),Z2200,Z3878,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1156,(R (R Z2620 u55 55) u59 59),Z3997,Z1156⟩⟩,⟨⟨Z244,Z1536,(R u127 (R u125 Z3153 125) 127),Z4120⟩,⟨Z615,(R (R Z2008 u111 111) u119 119),Z3741,Z615⟩,⟨Z917,Z2257,Z3912,Z917⟩,⟨Z1218,Z2682,(R Z4023 u23 23),Z1218⟩⟩,⟨⟨(R u79 Z344 79),(R u98 (R (R Z1745 u66 66) u97 97) 98),Z3318,(R Z4137 u112 112)⟩,⟨(R u79 Z660 79),(R Z2063 u112 112),Z3799,(R u79 Z660 79)⟩,⟨(R u82 Z1000 82),Z2337,Z3934,(R u82 Z1000 82)⟩,⟨Z1286,Z2767,(R (R Z4041 u27 27) u112 112),Z1286⟩⟩,⟨⟨(R u65 Z450 65),(R u98 Z1826 98),Z3488,Z4159⟩,⟨Z777,(R u34 Z2137 34),Z3839,Z777⟩,⟨Z1069,(R Z2537 u97 97),Z3956,Z1069⟩,⟨Z1381,(R (R Z2910 u119 119) u128 128),(R Z4060 u29 29),Z1381⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
