import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2521676 : Store4 := (node (node (node (node (node (lf 141838208024582) (lf 102816082665643) (lf 1712209) (lf 139104127525053)) (node (lf 11745353871) (lf 132503030833297) (lf 123709622509781) (lf 3408215)) (node (lf 1253401) (lf 106115288703129) (lf 135805324288199) (lf 1294366)) (node (lf 6510092321) (lf 106115221553312) (lf 62129454063665) (lf 6510092321))) (node (node (lf 13355835527) (lf 15906218155) (lf 123709085524113) (lf 3416479)) (node (lf 1204243) (lf 100067639189650) (lf 9150593986187843240136) (lf 3391859)) (node (lf 2080595987) (lf 103916399648923) (lf 136905372803303) (lf 126456051843126)) (node (lf 1008894837821472912) (lf 1035945575462789254) (lf 8389599349) (lf 1008894837821472912))) (node (node (lf 9597722763) (lf 11142049619144025096206) (lf 16443416787) (lf 3522847)) (node (lf 116558434312338) (lf 1396146674501828646) (lf 138553499295948) (lf 3539325)) (node (lf 10478164998020239933460) (lf 8389107771) (lf 16846266539) (lf 136352327729216)) (node (lf 96218610196615) (lf 1679563) (lf 16577650871) (lf 96218610196615))) (node (node (lf 9961448974183116652550) (lf 35737416605713) (lf 118211661586583) (lf 3359035)) (node (lf 100615985504407) (lf 35737953558569) (lf 123709622460577) (lf 95667712540696)) (node (lf 1318945) (lf 1135011022429913260) (lf 16980484301) (lf 138553498501216)) (node (lf 7046832169) (lf 15906480269) (lf 1121531563521802424) (lf 7046832169)))) (node (node (node (lf 9799024774) (lf 11611234443) (lf 16174948557) (lf 1139548160517701820)) (node (lf 82209907429036952849072136) (lf 132504104607889) (lf 136904298930391) (lf 3318163)) (node (lf 101715631349911) (lf 136902151184553) (lf 135805190037671) (lf 136350046027806)) (node (lf 53330676293649) (lf 1745101) (lf 132506789224625) (lf 53330676293649))) (node (node (lf 7305658333200028598407) (lf 12684992653) (lf 1728595) (lf 3383707)) (node (lf 10403094675) (lf 12416622771) (lf 9150593986187843141784) (lf 3252619)) (node (lf 3959644171) (lf 102816351084699) (lf 136904835915945) (lf 105565599039546)) (node (lf 368681) (lf 5973286921) (lf 139104933028021) (lf 368681))) (node (node (lf 11476787339) (lf 96218744414351) (lf 14564368533) (lf 3326245)) (node (lf 30238650343447) (lf 101717107957927) (lf 15101321375) (lf 95667175669776)) (node (lf 1288047087694594062) (lf 68723839311917) (lf 15235375275) (lf 126458199326806)) (node (lf 100617059360903) (lf 6241787981) (lf 1693419988130267192) (lf 100617059360903))) (node (node (lf 87420906365063) (lf 62126769446929) (lf 8191327264458147414166) (lf 3522875)) (node (lf 118209782161559) (lf 35737953542169) (lf 1013431976446263456) (lf 117657945423896)) (node (lf 6509830175) (lf 1441187618913452080) (lf 132507057627309) (lf 136355548954736)) (node (lf 12416524455) (lf 14027415695) (lf 16980598971) (lf 12416524455)))) (node (node (node (lf 4764852231) (lf 12550758539) (lf 14027399313) (lf 2023647)) (node (lf 114910844559497) (lf 8855301943827497287824) (lf 136903762043033) (lf 3490145)) (node (lf 119309428007049) (lf 9150418326558640242840) (lf 1108013067185963174) (lf 126455514972206)) (node (lf 106113677910161) (lf 15503794375) (lf 132506722107568) (lf 106113677910161))) (node (node (lf 110511187435657) (lf 1433647) (lf 14363033811) (lf 3490073)) (node (lf 14161207443) (lf 12685090997) (lf 6510321749) (lf 3449251)) (node (lf 102815008776331) (lf 1126003273486450842) (lf 1117024664621465768) (lf 126456320278586)) (node (lf 1482925) (lf 13490512009) (lf 138555110105268) (lf 1482925))) (node (node (lf 13624500363) (lf 96768768655502) (lf 9003002018649834406036) (lf 3309867)) (node (lf 47832446984211) (lf 100617327796375) (lf 1843297) (lf 117657408552976)) (node (lf 122606352326811) (lf 139101174472891) (lf 129757540335786) (lf 1835104)) (node (lf 819750800968704134) (lf 14027432139) (lf 136905775554777) (lf 819750800968704134))) (node (node (lf 10671497359) (lf 106114751783081) (lf 9076798001593970114710) (lf 3440961)) (node (lf 100615985488007) (lf 101717107974297) (lf 1892455) (lf 131951596797976)) (node (lf 35736342749201) (lf 106115557171377) (lf 843823) (lf 35736342749201)) (node (lf 11879653513) (lf 13624729743) (lf 1711436585663037500) (lf 11879653513)))) (node (node (node (lf 11208302727) (lf 4094042157) (lf 132506252353741) (lf 3227907)) (node (lf 7674638247921714299016) (lf 102816619602099) (lf 136904298930377) (lf 3342691)) (node (lf 7969822186296669536392) (lf 1414163272303001626) (lf 1908841) (lf 105565330604086)) (node (lf 123705863905425) (lf 15503909063) (lf 203417436569650) (lf 123705863905425))) (node (node (lf 900812294652559497) (lf 3288719399) (lf 7852433491) (lf 3408159)) (node (lf 7748434236364146507923) (lf 16443220149) (lf 139103322218709) (lf 3391869)) (node (lf 102264984453258) (lf 35738222026805) (lf 16846266595) (lf 1572928)) (node (lf 56628540203047) (lf 15638143177) (lf 16712130775) (lf 56628540203047))) (node (node (lf 1171471) (lf 35737416622121) (lf 1540279456911376406) (lf 3408183)) (node (lf 87421443301523) (lf 1107986675685179542) (lf 1585320401054597152) (lf 131951059927056)) (node (lf 999887088878043286) (lf 139101174472877) (lf 68727060930605) (lf 2064508)) (node (lf 1384489) (lf 14832771277) (lf 136905641238713) (lf 1384489))) (node (node (lf 11745222795) (lf 132504104607919) (lf 66526963769431) (lf 3178821)) (node (lf 6715326495144419672198) (lf 136902151184567) (lf 6912794663) (lf 100066161770526)) (node (lf 4362346521) (lf 869298094524989600) (lf 7584194609) (lf 4362346521)) (node (lf 15637749897) (lf 114362766901390) (lf 139105067049149) (lf 15637749897))))) (node (node (node (node (lf 1138823) (lf 11745468587) (lf 53331750363153) (lf 1139548161054703836)) (node (lf 6420178585566483398790) (lf 106114751733905) (lf 136903762043093) (lf 3424599)) (node (lf 84628054252200188107210772) (lf 136902151184565) (lf 135805324288167) (lf 123155906297886)) (node (lf 35736342700049) (lf 178126521466952) (lf 132507057856721) (lf 35736342700049))) (node (node (lf 11208417415) (lf 12685025453) (lf 132505178546321) (lf 3449251)) (node (lf 1543675923) (lf 102266662445202) (lf 8265118743802991411352) (lf 3506547)) (node (lf 2080595979) (lf 138001394393267) (lf 132506789404873) (lf 131953610063926)) (node (lf 1008911880453079192) (lf 5436416071) (lf 8389566517) (lf 1008911880453079192))) (node (node (lf 10403029131) (lf 97318524510375) (lf 14295916693) (lf 3178789)) (node (lf 116560313360530) (lf 1396146674501828630) (lf 138553297895628) (lf 3383707)) (node (lf 10478164998020239933452) (lf 4362575925) (lf 15906463915) (lf 138551351017536)) (node (lf 127005338443943) (lf 13758980235) (lf 1117028512710705334) (lf 127005338443943))) (node (node (lf 87420906365067) (lf 62126769446957) (lf 135804116164759) (lf 3391803)) (node (lf 118208171548823) (lf 35737953558553) (lf 1013431976714764496) (lf 100065759117336)) (node (lf 2214846489) (lf 1135012671898681516) (lf 16980484269) (lf 131956831289446)) (node (lf 3825541129) (lf 8707854109071898132620) (lf 1121531562716496056) (lf 3825541129)))) (node (node (node (lf 1006706695) (lf 102816082649227) (lf 14027432081) (lf 1139544861982818492)) (node (lf 88520417992841) (lf 7084346957107568115856) (lf 123709622509721) (lf 3375457)) (node (lf 119307817394327) (lf 136902151184537) (lf 127008828350631) (lf 138549069316126)) (node (lf 88521357598865) (lf 14228750536) (lf 132506990739664) (lf 88521357598865))) (node (node (lf 84122371432583) (lf 15906349229) (lf 5839167571) (lf 3244303)) (node (lf 12013707411) (lf 12685058227) (lf 9150593986187708924056) (lf 3375481)) (node (lf 32437673615379) (lf 138001260044443) (lf 136905372803273) (lf 117660227125306)) (node (lf 160532187676712) (lf 14027399367) (lf 136905641074869) (lf 160532187676712))) (node (node (lf 13624270987) (lf 792729753094504590) (lf 16443482325) (lf 3309863)) (node (lf 47830836387863) (lf 101717107957911) (lf 1827031) (lf 100065222246416)) (node (lf 1288047087694561294) (lf 8389140541) (lf 16845988011) (lf 131955757547606)) (node (lf 127005875364007) (lf 7315529805) (lf 1693419988130136120) (lf 127005875364007))) (node (node (lf 96216999387271) (lf 106114751783085) (lf 9076798002144061571222) (lf 3350935)) (node (lf 100615985488019) (lf 66524816023605) (lf 1859683) (lf 1245208)) (node (lf 18144022437905) (lf 1441187618913452064) (lf 1135039063399170220) (lf 138554572243056)) (node (lf 11342766217) (lf 14966988999) (lf 2056379) (lf 11342766217)))) (node (node (node (lf 2617434119) (lf 837765199746654346) (lf 16175079633) (lf 16779231454)) (node (lf 114910844690577) (lf 8855301943827363070096) (lf 136904298930389) (lf 3514795)) (node (lf 6789122479188201341064) (lf 9150449853405299277976) (lf 1044962122311188646) (lf 131953073193006)) (node (lf 123705863954577) (lf 13490512007) (lf 1085497268139327664) (lf 123705863954577))) (node (node (lf 756688309946753158) (lf 26941189349415) (lf 14228807826) (lf 3522841)) (node (lf 12013756563) (lf 12416622741) (lf 68725987057741) (lf 3539321)) (node (lf 86871821664394) (lf 1126003273486385306) (lf 1080992019110232232) (lf 131953878499386)) (node (lf 12081004712) (lf 14564335817) (lf 136355885252788) (lf 12081004712))) (node (node (lf 95117487743115) (lf 96218677297294) (lf 1761367) (lf 3359023)) (node (lf 47830836371463) (lf 828762948696850582) (lf 1585320401323098192) (lf 1179664)) (node (lf 88521357582479) (lf 139100906021045) (lf 137454792818858) (lf 1884262)) (node (lf 1035927981531660455) (lf 14832738507) (lf 136905775456473) (lf 1035927981531660455))) (node (node (lf 11745239183) (lf 97318524493969) (lf 1777753) (lf 3506497)) (node (lf 118208171532423) (lf 136901614297269) (lf 7047274595) (lf 136349643374616)) (node (lf 53328528793617) (lf 106115557171361) (lf 1974385) (lf 53328528793617)) (node (lf 15637815465) (lf 14966939791) (lf 1711436585662906428) (lf 15637815465)))) (node (node (node (lf 13355786375) (lf 4094009357) (lf 123709085556881) (lf 3293443)) (node (lf 7674638256168252850316) (lf 100617462112403) (lf 123709622395033) (lf 3309929)) (node (lf 7969822190145161576584) (lf 1414163272302936090) (lf 66527500755017) (lf 117659958689846)) (node (lf 123708011454617) (lf 14430036103) (lf 203417436438578) (lf 123708011454617))) (node (node (lf 1006739467) (lf 3288719375) (lf 7852433429) (lf 3440927)) (node (lf 1220629) (lf 16443154581) (lf 139103322218701) (lf 3416479)) (node (lf 4093911067) (lf 35738222026797) (lf 15906660555) (lf 123158187999296)) (node (lf 10847144907794660253702) (lf 14564270217) (lf 16712130743) (lf 10847144907794660253702))) (node (node (lf 25840603766799) (lf 35737416622097) (lf 119311441748119) (lf 3424567)) (node (lf 100615582834835) (lf 1107986125593821334) (lf 12986944727638820388896) (lf 136349106503696)) (node (lf 999887088878043278) (lf 864795044787683500) (lf 16980517101) (lf 126458870415456)) (node (lf 3825541159) (lf 15906513101) (lf 136904835801273) (lf 3825541159))) (node (node (lf 96217938911367) (lf 132503030849681) (lf 53332287348761) (lf 3293509)) (node (lf 7895918115861830975622) (lf 101717107875993) (lf 135805324288227) (lf 102265185058846)) (node (lf 6509830169) (lf 106115490054320) (lf 7584161873) (lf 6509830169)) (node (lf 8560118009301034123400) (lf 122059750981774) (lf 139104664527069) (lf 8560118009301034123400))))) (node (node (node (node (lf 1204359) (lf 102815948431499) (lf 62128917192721) (lf 1139548161054703804)) (node (lf 1187857) (lf 132504104607913) (lf 119311441764505) (lf 3490135)) (node (lf 84628054252200188107210760) (lf 136901614280857) (lf 128108608413863) (lf 126454441230366)) (node (lf 53328528744465) (lf 1679561) (lf 132507057856689) (lf 53328528744465))) (node (node (lf 13355901063) (lf 11879686285) (lf 132506252353681) (lf 3514795)) (node (lf 1812111379) (lf 1482805) (lf 9150593986187843240088) (lf 3539315)) (node (lf 3959676955) (lf 103916399583387) (lf 132506789404841) (lf 136351656640566)) (node (lf 1008911880453079184) (lf 5973352521) (lf 13724936103172250435636) (lf 1008911880453079184))) (node (node (lf 13624254603) (lf 97318524510351) (lf 14832836821) (lf 3227941)) (node (lf 1237015) (lf 1396146674501730326) (lf 15101321431) (lf 83572547584016)) (node (lf 1302559) (lf 68723839311925) (lf 16846184651) (lf 1753174)) (node (lf 100616656707719) (lf 1663115) (lf 2039929) (lf 100616656707719))) (node (node (lf 96216999387275) (lf 35737416572945) (lf 135804116066455) (lf 3440955)) (node (lf 100615582834823) (lf 66524816023607) (lf 1013431976714764448) (lf 102264782405656)) (node (lf 2214846481) (lf 1581121) (lf 139104396091597) (lf 136354877866086)) (node (lf 7046897705) (lf 14027415751) (lf 1121530463204868280) (lf 7046897705)))) (node (node (node (lf 1543626759) (lf 12550791339) (lf 15101206729) (lf 2056439)) (node (lf 97316511015049) (lf 8855301943827497320616) (lf 136903762043081) (lf 3408225)) (node (lf 101715631349897) (lf 136901614182553) (lf 135805189808295) (lf 105564793733166)) (node (lf 106113677910169) (lf 1630279) (lf 132506990739632) (lf 106113677910169))) (node (node (lf 92919001325703) (lf 15906218125) (lf 5839151123) (lf 3457297)) (node (lf 10403111059) (lf 12148170901) (lf 1810525) (lf 3408249)) (node (lf 32437673615371) (lf 846779546229620890) (lf 136905372803241) (lf 1523770)) (node (lf 1417385) (lf 14564270279) (lf 139104664330421) (lf 1417385))) (node (node (lf 11476885643) (lf 96768768688294) (lf 14832803989) (lf 3326247)) (node (lf 47832447000599) (lf 135802102669491) (lf 14967038111) (lf 102264245534736)) (node (lf 1288046537603203086) (lf 106115557187765) (lf 137454793015498) (lf 136353804124246)) (node (lf 127005338427527) (lf 5436448781) (lf 1693419987324829752) (lf 127005338427527))) (node (node (lf 9731956871) (lf 97318524526737) (lf 9076770979996205891734) (lf 3375425)) (node (lf 118208171532435) (lf 66524816023577) (lf 23757373539) (lf 123155503644696)) (node (lf 35736342749209) (lf 1441187618913386528) (lf 925799) (lf 138555109113976)) (node (lf 15637749927) (lf 14027382927) (lf 2072701) (lf 15637749927)))) (node (node (node (lf 4765048839) (lf 1417261) (lf 15101206673) (lf 3162371)) (node (lf 6493974569610265067656) (lf 1466419) (lf 123709622493337) (lf 3539297)) (node (lf 7969714099905612644488) (lf 1531963) (lf 1108013067185733798) (lf 138550143057966)) (node (lf 123708011454623) (lf 127008023060679) (lf 7852417075) (lf 123708011454623))) (node (node (lf 900812294115631238) (lf 3288719403) (lf 14363025554) (lf 3490077)) (node (lf 14161240211) (lf 16443187381) (lf 6510321741) (lf 3187075)) (node (lf 102265185853586) (lf 1126002723126591642) (lf 1117020816129196200) (lf 136351925076026)) (node (lf 1368103) (lf 15638077641) (lf 138554908508340) (lf 1368103))) (node (node (lf 112709673787531) (lf 1450033) (lf 48934106587159) (lf 3522863)) (node (lf 47832447049751) (lf 1107986675685277862) (lf 1585320401323098144) (lf 123154966773776)) (node (lf 122606352326807) (lf 139100906021037) (lf 137454121730218) (lf 1966192)) (node (lf 1035923583082487942) (lf 15906480331) (lf 136905775456441) (lf 1035923583082487942))) (node (node (lf 96217938911371) (lf 132503030849705) (lf 53332287348821) (lf 3522881)) (node (lf 118209782210711) (lf 106115288719529) (lf 57731273482279) (lf 138548666662936)) (node (lf 53330676293663) (lf 106115557105825) (lf 7584194665) (lf 53330676293663)) (node (lf 12416524425) (lf 14966907023) (lf 1711436585126035516) (lf 12416524425)))) (node (node (node (lf 10134610055) (lf 11879686315) (lf 132505178579089) (lf 3326211)) (node (lf 7674638256168252850312) (lf 102816485367955) (lf 136904298930329) (lf 3482023)) (node (lf 7969822190145161560200) (lf 1414162721943142426) (lf 66527500754985) (lf 1490998)) (node (lf 123708011454609) (lf 15503777927) (lf 203416228479026) (lf 123708011454609))) (node (node (lf 1812062219) (lf 3154468903) (lf 14564368595) (lf 3473695)) (node (lf 117108257235091) (lf 9002857885867424759956) (lf 123160135106764) (lf 3441021)) (node (lf 6241394715) (lf 4362575931) (lf 15906660523) (lf 126456722931776)) (node (lf 10847144912192706764806) (lf 15638012041) (lf 16577781975) (lf 10847144912192706764806))) (node (node (lf 25840603750411) (lf 62126769446959) (lf 122610110881943) (lf 3506487)) (node (lf 118207768879251) (lf 1515577) (lf 123709890961569) (lf 138548129792016)) (node (lf 999887088878010510) (lf 1135012671898730676) (lf 16175177933) (lf 131956428636256)) (node (lf 3825606697) (lf 15906611405) (lf 1121531563521933528) (lf 3825606697))) (node (node (lf 10671480967) (lf 106114751766673) (lf 66526426882073) (lf 3342661)) (node (lf 7896026202252887867526) (lf 136901614297257) (lf 128108608643271) (lf 105563719991326)) (node (lf 4362346513) (lf 106115490054304) (lf 7584161841) (lf 4362346513)) (node (lf 1400875) (lf 122059750949006) (lf 139104664527037) (lf 1400875))))) (node (node (node (node (lf 1204363) (lf 12550774955) (lf 15101206733) (lf 1139548161054572732)) (node (lf 82209907429036952849072140) (lf 132503030800529) (lf 123709622509769) (lf 3539287)) (node (lf 88520954929289) (lf 106115288604825) (lf 135805190037703) (lf 131951999451166)) (node (lf 53330676293657) (lf 1745097) (lf 132507057660081) (lf 53330676293657))) (node (node (lf 13356032135) (lf 15906250925) (lf 8855446076609772716176) (lf 3547567)) (node (lf 5570256915) (lf 4094074901) (lf 9150562459341049888920) (lf 3342709)) (node (lf 3959644179) (lf 138001394393259) (lf 136904835915977) (lf 138550679928886)) (node (lf 1008911880453030032) (lf 7047094345) (lf 139104933028053) (lf 1008911880453030032))) (node (node (lf 10403045515) (lf 97318524477583) (lf 16443449557) (lf 3309861)) (node (lf 17044108140563) (lf 1396146124410372118) (lf 1843423) (lf 86871082516496)) (node (lf 1288047087694594070) (lf 4362575917) (lf 16846184619) (lf 123159664394326)) (node (lf 127005875314855) (lf 1679437) (lf 1693419988130267224) (lf 127005875314855))) (node (node (lf 9731956875) (lf 62126769446953) (lf 9076798002144061571270) (lf 3506491)) (node (lf 118207768879239) (lf 66524279136281) (lf 1013431976714698912) (lf 105563317338136)) (node (lf 4362346527) (lf 35738222010417) (lf 139104396091565) (lf 138553901154406)) (node (lf 11879653543) (lf 14966989003) (lf 2072827) (lf 11879653543)))) (node (node (node (lf 2617368583) (lf 11745452171) (lf 16174948553) (lf 2056415)) (node (lf 97317584773263) (lf 8855234388183685070992) (lf 119311441666201) (lf 3440993)) (node (lf 119309428072601) (lf 7084382990303170461848) (lf 1108013067185963206) (lf 1425454)) (node (lf 123705863954585) (lf 14430052551) (lf 132506990543024) (lf 123705863954585))) (node (node (lf 92919001391241) (lf 8707709976289488486540) (lf 118211795902611) (lf 3424537)) (node (lf 12013723795) (lf 16443154611) (lf 68725987057749) (lf 3424633)) (node (lf 102815008776339) (lf 1126003273486450858) (lf 136904835670185) (lf 123157785346106)) (node (lf 1482921) (lf 15638012103) (lf 138555110105300) (lf 1482921))) (node (node (lf 13624369291) (lf 96768768688270) (lf 16443416725) (lf 3244331)) (node (lf 47830836371475) (lf 101717107859607) (lf 1826975) (lf 105562780467216)) (node (lf 88521357615247) (lf 106115557187757) (lf 137454793015466) (lf 138552827412566)) (node (lf 127005875298439) (lf 6241755149) (lf 136905775554793) (lf 127005875298439))) (node (node (lf 96217938927759) (lf 132503030849709) (lf 9076798002144061472918) (lf 3408193)) (node (lf 118209782145171) (lf 106115288719541) (lf 1884387) (lf 126454038577176)) (node (lf 53328528793625) (lf 1441187618644951072) (lf 925743) (lf 53328528793625)) (node (lf 12416589993) (lf 14966988943) (lf 1711436585663037532) (lf 12416589993)))) (node (node (node (lf 9597689991) (lf 3288703019) (lf 16174948497) (lf 3187075)) (node (lf 7674566190327676371080) (lf 3959873587) (lf 136903762026649) (lf 3162467)) (node (lf 7969822190145161576596) (lf 1414163272303001642) (lf 1108012517094375590) (lf 102266795671606)) (node (lf 106113677861009) (lf 127007083520135) (lf 203417436569682) (lf 106113677861009))) (node (node (lf 900812294652502150) (lf 26941189316623) (lf 6241820755) (lf 3359007)) (node (lf 14161436819) (lf 12685058197) (lf 8389402717) (lf 3375485)) (node (lf 102265185853578) (lf 1548349) (lf 1117024664621220008) (lf 138550948364346)) (node (lf 30239724199943) (lf 14027399305) (lf 16712130791) (lf 30239724199943))) (node (node (lf 112161729912970) (lf 35737416622125) (lf 1540279456911474710) (lf 3359031)) (node (lf 47832446984199) (lf 1107986675685277846) (lf 1585320401323032608) (lf 126453501706256)) (node (lf 8191075032088930599054) (lf 139101174472885) (lf 1941613) (lf 2031736)) (node (lf 1035927981128999046) (lf 13758980237) (lf 136905641238745) (lf 1035927981128999046))) (node (node (lf 10671480971) (lf 106114751783057) (lf 53332287348809) (lf 3547567)) (node (lf 118209782145159) (lf 106115288719513) (lf 7047274535) (lf 95668115193886)) (node (lf 2214797329) (lf 106115288670369) (lf 7584194641) (lf 2214797329)) (node (lf 15637881001) (lf 122059750981830) (lf 139105067245757) (lf 15637881001)))) (node (node (node (lf 11208351879) (lf 12684992683) (lf 132506252353737) (lf 3350935)) (node (lf 7674638256168252833928) (lf 102816619585683) (lf 136903761928345) (lf 3359091)) (node (lf 1269787) (lf 103916399648939) (lf 13282160193960348811304) (lf 123157516910646)) (node (lf 864779649745617040) (lf 127008023044231) (lf 2007157) (lf 864779649745617040))) (node (node (lf 2885902347) (lf 3154436111) (lf 14832804051) (lf 3490079)) (node (lf 117110136316053) (lf 1499191) (lf 138553499295956) (lf 3506557)) (node (lf 6241624091) (lf 68723839311931) (lf 16846266571) (lf 131954281152576)) (node (lf 100617059377319) (lf 8560262142083443769480) (lf 16577781943) (lf 100617059377319))) (node (node (lf 25840603750407) (lf 62125695688721) (lf 119311441649815) (lf 3522871)) (node (lf 87421443301511) (lf 35737953558581) (lf 123709890896033) (lf 86871619387416)) (node (lf 999886538786652302) (lf 1135012671898730668) (lf 16175177901) (lf 136354475212896)) (node (lf 3288670217) (lf 14832738445) (lf 1121531563521933496) (lf 3288670217))) (node (node (lf 11745222791) (lf 132504104607917) (lf 66526963769369) (lf 3359063)) (node (lf 7896026205551422750854) (lf 136901614297241) (lf 128108608643239) (lf 117658348077086)) (node (lf 6509830161) (lf 106115489988768) (lf 7583965233) (lf 6509830161)) (node (lf 1342097980676988938) (lf 122059348295822) (lf 139104664395965) (lf 1342097980676988938))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x97e12f82690e19 0x97c364825d0d9d 0x1b261d9838a84bf 0x1c361ff83ab07f5) (w 0x1c463b1856f0e21 0x1c442b685710e25 0x18de36186368e23 0x11fc377476f8cda)) (q (w 0x1dce3b7836c8ee3 0xfea3bac0490105 0x1de603987778816 0xdbc33ac6270ce9) (w 0x1d943b8875a8ef7 0xdbc31286728ee3 0x1ac4357477d8c7e 0x12aa3c0c6710eff))) (q (q (w 0x123c1c547838766 0x194e36186528f0b 0x1e1e35786b10d1d 0x1a2a3c4c17509b1) (w 0x1b0c355478b8c6e 0x198636186608f1b 0x16c36b478f8d16 0x1e363c686568f23)) (q (w 0xff23c9c1ed0a6d 0xf443644795803a 0xe2a3ccc3fd0f2f 0x1902208c40b0822) (w 0x83412946418c4e 0x3940e482d88f37 0x1bdc10686fa8f3b 0x104148822e8f3f)))) (q (q (q (w 0x106024807900ce 0x6ca148c79907fd 0x5c436a40418082 0xe6436b479982ea) (w 0x10541fe46d18da2 0x1e8e0c9815c8f43 0xb023d2c0f502bd 0x141429a47a785ca)) (q (w 0xcfc1b447a9875e 0xeac1d9846e86d3 0xeac204838a8f57 0x1ebe330866c8f5b) (w 0x1ec6264819502b9 0x1e5a3d9c55b0b15 0x156c2a64797887a 0xdb43b7814a8f6b))) (q (q (w 0x1ee618081b28f6f 0x1eee35c86bb0d19 0x184a3dec41309d1 0x38c0ae47bf8b7a) (w 0x1f0e040815a8f83 0x19cc348c6930d21 0xe023e3c4d70f8b 0x107c27447c9850a)) (q (w 0x196e311865a8f97 0x1e2c26b47cd858a 0x1ae435d866e8f9f 0x198e35d86628fa3) (w 0x1f1c1b647d38c72 0x1f5611183608f8f 0x19241c1861f0cf9 0x12e4206838a8faf))))) (q (q (q (q (w 0x1f6627284e90976 0x139a3edc39907ed 0x12541c584bb080e 0x1f7626387d90936) (w 0x1f7e25d84b90715 0x18243f0c22706fd 0xc1c3dc47e386b2 0x1e1624287848f73)) (q (w 0x223f2c7c506d9 0x1c09a47e780ee 0x101c1c54135826e 0x1fa63618656826f) (w 0x19b23f5c7810b95 0x1fbe16287ed8fd2 0x19723f8c5c105ad 0x18fc16287f38c4a))) (q (q (w 0x1a0e35886828feb 0x1fe622c87f78c76 0x18ea33fc6c30cfd 0x2b407f47fb8cb6) (w 0x1956313865481ff 0x1ff61ac826b06fd 0xb1a3ffc1cb05b5 0x1aec35c4801852e)) (q (w 0x1896312863e9007 0x18fe098807702b5 0x93a402c26b0365 0x15c428f48078102) (w 0x187c324451f8ade 0x11c129461f8356 0x20262f486128c93 0x202e09780d902b1)))) (q (q (q (w 0xcba402c2711009 0x20361a7837b043a 0xcba407c3510661 0xcca408c331009a) (w 0x932409c3510bd2 0x8342a94815841a 0x133c0af48178bd6 0x9e41bd48198102)) (q (w 0x207614b83189037 0x1f7a40fc4c70c25 0x104c3b54821883e 0xae40f981b29047) (w 0x209611185e10bc6 0x101c1fd83d309cd 0x9fc1bf48278102 0x16ec412482986b2))) (q (q (w 0x66c1be8381093a 0x1134061482585ee 0xfdc02580829057 0xf4c1c5482d87fa) (w 0xb52417c4e707ee 0x101c41748318556 0x72c41888049067 0x20d60e582529063)) (q (w 0xcca41bc77d0295 0x1926307820b0c92 0x30a41cc0a91055 0x15a42c5483b855a) (w 0x11aa2b4c38b0f5a 0x20fe242883d885e 0x14d2420c1ed0b21 0x210e2c7858d076a)))))) (q (q (q (q (q (w 0x942422c2af0545 0xcba423c1bf04e2 0xb5a424c34d0532 0x1642425c0db053e) (w 0x109a426c3b30772 0xff41ff83b307a2 0x21460278552909f 0x214e10f822b0aa5)) (q (w 0x109a42ac3db0ad5 0x172a42bc3870712 0x188e31186af0b42 0xc42357c39d07f9) (w 0xdba42cc1ad0362 0x1b0c34f485b84b6 0x1b0e2d085f28d3f 0x19bc310c6210d72))) (q (q (w 0x7bc145485d86d6 0x21861cd802890bf 0x17cc431c7d106d5 0x219e1cd83fe90cb) (w 0xd8226dc78709b5 0x10041fe48698562 0xaa4158833090d7 0x1ab2437c60d10db)) (q (w 0x80412746ad9006 0xdac3d7831890e3 0x21d635a861490e7 0x21de0d580010c86) (w 0x164243cc47f0b95 0x1aec350487b87d2 0x30e22480c28d43 0x243ec3bb0069)))) (q (q (q (w 0xe8230ac6170c2a 0x195c16146178756 0x941fe487f8c52 0x166e2d0859a9103) (w 0xfea3c6c78d0b99 0xb0a30bc3ff0c2e 0x18a432b8883852e 0xcfc1b586298cda)) (q (w 0xb8c17286f28caf 0x221e3d7831a910b 0x74c43083b70071 0xa141b0837a8073) (w 0xe2a0e9c1ad035e 0x189c3344861881e 0x19a62ab85f48c4f 0x11fc26d82e710f1))) (q (q (w 0x21e603e815c89b7 0x2226026804f0aa9 0x222e024804b0aa9 0x1732446c2e506dd) (w 0x156c2a7488f8f0e 0x6d40fe82529123 0x225622584bc9127 0x180a44bc20d049d)) (q (w 0xb9437e48998ab6 0x134024815a9137 0x227e2db84ee913b 0x16ca450c5bf09dd) (w 0x89c12748a3888e 0x88c12748a58442 0x79c12748a7843e 0x22ae17a837a9153))))) (q (q (q (q (w 0x162a456c40f07f9 0x112c30448af8a46 0x22ce0ca81589163 0x181a45ac41309c5) (w 0x96c36c48b786a2 0x1c4e118825d0e26 0x57a45cc2e70e81 0xe2a45dc07d0046)) (q (w 0x11c4235838f0902 0x121c1c7846e917b 0x138c1f2846e917f 0x22f41c5843d087e) (w 0xe641ff43e5917e 0x8c0138470917b 0x2306222838a917f 0x1eae1ec87ab08d6))) (q (q (w 0xfda461c08107f5 0x6c414948c5871e 0x1e5e3cb846e918f 0x162c2c781f30a69) (w 0x1204243838a9193 0xd6e111835a9197 0xe2a466c39b08e1 0x6b418948cf8932)) (q (w 0x2346465846e8627 0x17742f182b50b69 0x1a0635d868091a7 0x168435dc47d0b95) (w 0x235e21f843291ab 0x17742f081f70a65 0x236e107825291b3 0x1f8209bc40d026d)))) (q (q (q (w 0xffa3f0c8550456 0x104c1fb48dd8102 0x23862f5854c91bf 0x238e1c082b106fd) (w 0xe0c00088750cf1 0x11ac21f84e48cf3 0xdf40f7831090eb 0x107c1c548e586fe)) (q (w 0x23a6031815a91cf 0x23ae27483d909c9 0x1ec60ad80ad0f61 0x6aa476c34f0665) (w 0xecc27247d78fae 0x111c30148ef89ce 0x1f963f284d491e3 0x12fe25f83890981))) (q (q (w 0x202a260c40509b1 0x1782479c4c9031e 0x11aa47ac5dd03ee 0x135247bc471075a) (w 0x32c0a348f98f16 0x23f628584ee91f7 0x139a47fc29b05ad 0x13ba480c19d0836)) (q (w 0xeac28a49038b7a 0x1f4c18d4905876a 0x242609288fb120f 0x52a485c48908d5) (w 0xdaa486c2c30ff6 0x1fac1b5490f8696 0x118422f84508fd7 0x244e142858c9223))))))) (q (q (q (q (q (q (w 0xda46fc4c711bd 0xec60fa801b0762 0x177a48ac5210b21 0x12541c549178b6e) (w 0x14642c849198936 0xdbc2e6891b84aa 0x124c467491d85da 0x239e20c88e6919f)) (q (w 0x247e15782b9065d 0x51a490c78b09b1 0x5c01b4923824a 0x11c2492c09f0136) (w 0x94a493c4cb0732 0x7c41648a99152 0x11c1fd492987fa 0x15842a6492b809e))) (q (q (w 0x62c0ae492d8782 0x1fce3f98684925f 0xb0a498c3370665 0x24ce0a387fb8ff6) (w 0x52a49ac05907f1 0x51a3fbc4570fee 0x1fe40a349379242 0x149428847f981aa)) (q (w 0xa0c1c04939838e 0x71417d82d89277 0x2fe05f8118927b 0x116233ec67d0705) (w 0x17d2340c6b90d02 0x66c3ee46b98fa2 0x24fe2c185dc8fa3 0x243a342c6930d09)))) (q (q (q (w 0x197a4a0c6950cea 0x841fb465f8cee 0xb742e4494387f6 0x251e01283fe928b) (w 0xdea4a4c19b06f9 0x197c163494b850a 0xfdc4a183a0929b 0xb5c01181d49287)) (q (w 0x3540a3494f85aa 0x254e0e3851092a3 0x145a4aac39d0a2d 0x17723c9c50f0f26) (w 0xf044a149578a42 0x256e1c5813712b3 0x17ca4aec1ed0a65 0x19ec1c1495f8b3e))) (q (q (w 0x19ee0ca88ea8707 0xb0a4b0c7870b8d 0x250426a496381aa 0x25963c0836a9283) (w 0x13a24b3c33706f5 0x22d24b4c4e7088a 0xe6423348b5898e 0x25b6290858a92d7)) (q (w 0xb524b7c11f0669 0x17824b8c2d70046 0x2ac41d497385f2 0x230e26788c29077) (w 0x23723edc4cb0fb5 0x16dc4ab48dd899e 0x249e2de892692af 0x20fa33dc4c90cf5))))) (q (q (q (q (w 0x132c466483f81ba 0x22ee26788ba919b 0x24f24bac07511b5 0x131c3ec493d81ca) (w 0x25de266815e8fb3 0x20ba418c3711061 0xe14419482f898e 0x186e30d80009067)) (q (w 0x230ec61d0001 0x190c0d540018c32 0x190e32281aa8c33 0x18ba0d5c6470355) (w 0x1a74316462f8d62 0x18c634986308c5b 0x18ca31ac6930c69 0x1ad434b46338cee))) (q (q (w 0x635480008c8b 0x186a321c6a90c85 0x1a241c1461b8d12 0x191e335864c8707) (w 0x1ea230ec66b0c39 0x16fc418464d83da 0x19de0b189088cd7 0x221f2c4c707c9)) (q (w 0xcf41b54689804e 0x1a5e1ee858e8d27 0x146e28d851d0fad 0x52c06980cf0c39) (w 0x1a7621489268a3b 0x1732354c6b906d9 0x1464358c36f0f02 0x1ad62c7858b04aa)))) (q (q (q (w 0x4e23d4c27f0365 0x9543544831800a 0x14842c585910aae 0x24261a886088d53) (w 0xb524b3c2dd12cd 0x16dc309497983ce 0x17d42ab858e92f7 0x25fe2ca85f292fb)) (q (w 0x184a4c0c01f0011 0x1a40ae49838b7e 0xb0c2ca85ca930b 0x262601a8118930f) (w 0x18dc3bf866d1239 0x63c3e0498b8c76 0xdf4111828e931b 0xd3c1bf498f8702))) (q (q (w 0x16dc388499184fe 0x265615c86089327 0x1fc24cbc2b90b65 0x265c304499985ba) (w 0x6043f249978c06 0x1334071846a9337 0x23c622288f0933b 0x2c4219499f932e)) (q (w 0x184a4d0c46f08ce 0xa241bf49a38bd6 0xebc1d5858a934b 0x163c1da858c8757) (w 0x26a60e382d8934f 0xb5a4d5c2830365 0xa241c049ad8b7e 0x17cc3dd84d4935f)))))) (q (q (q (q (q (w 0xdac3e284d49363 0x26d632581ba9367 0x26de28b83af0a21 0x11ba4cdc33d1335) (w 0xa824dcc5bd073e 0xcd44ddc3330556 0x1f3e3e78146937b 0x26fe1d983b90f65)) (q (w 0x270607380dd0011 0x139a4e1c0b305ad 0x81c19949c591ce 0x13924e4c34f138f) (w 0x272e26289c50902 0xe1c2de83951341 0x27364df87ca872b 0x17cc16e859f122d))) (q (q (w 0x1a3433a880306d6 0x1aa420084d70d2a 0x190c32781fe8d53 0x193e29086a88c87) (w 0x17d2354c2f906f5 0x7423ddc4d70f76 0x159430149cf804e 0x14444e7850e93a3)) (q (w 0xb6415482a2939f 0x27560e789d385b6 0x11cc2f049d781e2 0x276e2ae854c93b3) (w 0x277624684830715 0x26e24efc5270a1d 0x125c1c549b981ee 0xc2c1c049e1893e)))) (q (q (q (w 0x279622588d293c7 0x1b2622283d90d91 0x279e1c3852b11a5 0x17824f4c55d0b15) (w 0x15841c549eb8b6a 0x27be18585e293db 0xdb24f8c33f06d5 0xbcc2ef49f3867e)) (q (w 0xd5430449f58b52 0xd4c30349f78ac6 0x2cc15049f98b52 0x27f6197833313f7) (w 0x27fe1c383b511a5 0xb6a500c5b90c25 0xbcc2f04a03853e 0x16d2502c6110b56))) (q (q (w 0x179c4bd4a078572 0x14a417e85e29413 0x7bc2f14a0b8b6e 0x28362ad852d0b1a) (w 0x16d2507c21d0515 0xb62508c533035e 0x179c3094a1389fe 0x16dc2ed8a12942b)) (q (w 0x27a647389e88bb7 0x1362509c33f0c9d 0x8ac3034a178f8a 0x286e06481469433) (w 0x178250ec69109b1 0x159c3024a1f85fe 0x288e1a7837a9443 0x143a512c55d0715))))) (q (q (q (q (w 0x1c40ad4a278732 0x28ae36486029453 0x1782516c3c10715 0x1e542374a2f8b56) (w 0x19c1ff47958736 0x28ce03380089463 0x158c3024a3580da 0x157c140858e946f)) (q (w 0x28ee05783309473 0x14760a481230a39 0xe84012801b0231 0x171c2ba85ee8037) (w 0x179c44c4a3d8b42 0xe1c1c789a0947f 0x290e02483fa9483 0x156c4df88f10941))) (q (q (w 0x200c3bf8a3c8943 0x134e269868d0d1e 0x15f62e6857d06dd 0x28f62cc82950fe1) (w 0x13524edc3c113b5 0xd5c0d947878f0e 0x12f2523c359148b 0x99c30f4a49870e)) (q (w 0x1ab42e3426384c6 0x134c2bb857b0bde 0x165416142678b42 0x1ab606a814a89a7) (w 0xdf2525c01f03a1 0xf4c4604a4d85f2 0x293e28c85149183 0x1dda528c3c507f5)))) (q (q (q (w 0xf542c547778782 0x294e20485210fb6 0x218252ac3c107ed 0x103c46248618812) (w 0x25661c28958918b 0x156c4df88f10715 0x1dee3bd869494af 0xffc52cc04f02b5)) (q (w 0x2976115837e94b7 0x1162489c5251225 0x11e426c4a5f871a 0x21ae1c6886a94c3) (w 0xffa531c08d0069 0x73c4aa4a65873a 0x73c1ce851494cf 0x29ae21e843294d3))) (q (q (w 0x132c3094a6d924e 0x29c62f38a6f8b7a 0x132c23780b112d5 0x1452539c3990b7a) (w 0x2b44934a7583ce 0xf141094a77816a 0x1e4a53cc54d0a9e 0x136253dc50f0772)) (q (w 0x15944cb496192c2 0xc342f145658712 0x277a4cbc5b70a52 0xf6c1c549df8722) (w 0x29fe1c983fc94fb 0x562540c5a10fd5 0x16dc4d14a8381d6 0x2a1e2dc8a40950b)))))))) (q (q (q (q (q (q (q (w 0x2a262f3897b0e21 0xe2a545c5a90bc1 0x12643ef4a8d8896 0x162a547c4e909ce) (w 0x143a548c38b07ba 0x101c4674a938a42 0x2a5e18485e2952b 0x1a3254cc2b506f9)) (q (w 0x2a6e26a86218c42 0x177c54ec4470b69 0x2a862dd8612953f 0x2a8e25b817f1361) (w 0x1a3a552c07102b9 0x188e25b84d50c46 0x22553c5bb0bc5 0x11ba554c0230162))) (q (q (w 0x83c2a94aab8736 0x250625b8940955b 0x2abe1a584b70fc9 0xcd2558c2ed0e49) (w 0x1340044ab3841a 0x2ade1a085f4956b 0xe6c237843d0521 0x1ae44f94ab9919a)) (q (w 0x2aee10883348d73 0x1876095812d0c39 0x2af612b82590c31 0xba619c82e906d5) (w 0x95e12b82590355 0xcd212cc3c10ef1 0x165a3bcc3330556 0xd0455145978b42)))) (q (q (q (w 0x165e27585969547 0xcca55fc27b049d 0x93a560c5eb041a 0x83440b8ac38b0e) (w 0x2b1e2c48250958b 0x22564c26f049d 0x2b360798acb81da 0xffa281c503158d)) (q (w 0x75c1294ac780f2 0x2b461078acf9152 0x2b4e129850b0aa9 0x94a56ac2ab0c0d) (w 0x27a44674ad7804e 0x9ec1284ad98926 0x2b760e1851095b7 0x2b7e2c785410c25))) (q (q (w 0xff2570c33f1501 0x12b426a4ae38102 0x4c4097800895cb 0x12941c384a895cf) (w 0x12a620a84e6894b 0xa0c574c3070701 0x2bb6180837c95d7 0x2492577c07304a1)) (q (w 0x27e04f81f9077a 0x1196012846501f9 0xe02578c1ed03ad 0x70c1264af38322) (w 0xccc059832e95eb 0x2be6111858e95ef 0xff257dc68b09a9 0x177257ec39b00da))))) (q (q (q (q (w 0x284446c49e593ca 0x103c1fb48d991a6 0x2bfe15782a09423 0x119e2338aa908dd) (w 0x2bc580c01d0011 0x6b413788429607 0x221e443836c960b 0x88c583c2ab06c5)) (q (w 0x2c2e3f7836e9613 0x22586ca6b08dd 0x2bc0044b0f81e6 0x1e5e3cb83fc9623) (w 0x2c4e1cd88cd11ba 0x213a58ac54b0c25 0x82c4de4b178732 0x2c6e0e582d89633))) (q (q (w 0x2c4e04080f31625 0x2c2a58ec279034d 0x1dc52d4b0b85c6 0x145c0f681d094b7) (w 0x105c369450f8a1e 0x97412d8755163f 0x2c8e14b82c09643 0x2c960768a7702b1)) (q (w 0x2c9e19e817d06d9 0xe6c466843d08dd 0x2cae07681589653 0x145a596c3b90a29) (w 0xe642874b2f8732 0x7a415182d69663 0x2cce4e981d5035e 0x12f259acb0d08e1)))) (q (q (q (w 0x181c3028b3787ba 0x2cee27785509673 0xe6445e8797124d 0x2cf613f8a228f2f) (w 0x15aa503c5ff140d 0x7c4e94b3f8456 0x96c4f94b419666 0x3c407580089687)) (q (w 0xc00380fc968b 0xb540788b10968f 0xe4c4564b4985b2 0x22b620783a08727) (w 0x2d2e06c80df0011 0x139a5a6c07d0d5d 0xe445964b4f9182 0x2d4654a8a8e965b))) (q (q (w 0x28925a9c5a10eb1 0xebc1d04b55909a 0x2d6615582a296af 0x207a5adc3ad0741) (w 0x14ac2c54b5d8bce 0x153c1ea855496bf 0x2d8e06a845696c3 0x1cec37e81730d9d)) (q (w 0x2d9e25b84d496cb 0x24325b4c55f0a9d 0x130c2714b6b81aa 0x153c59f833296db) (w 0x17a44844b3f96c2 0x37c03d815c9213 0x934023898096df 0x188426b4981849e)))))) (q (q (q (q (q (w 0x2dc6150832c8c43 0xcca5b9c4cf10f1 0x2bdc4c04b758262 0x112c2d94b778666) (w 0x2dee3048b798c0a 0x172a5bec4ef0a9d 0x4c400447878f0e 0x2e061ce802896ff)) (q (w 0xb342a7822b065d 0x2e0e10385eb1142 0x9325c2c2b1065d 0x27da5c3c1ef03d2) (w 0xd542b185e716f2 0x2e260c5898496f3 0x16ca5c5c35513f9 0x2cc16d48b19162))) (q (q (w 0x2e3e1018252971b 0x153a5c8c5671609 0x2e4e2f382030ac6 0x2e5610088a70665) (w 0x16c25c2c2a91709 0x2b9c39748b19162 0x1d5c23f86ea972f 0x2e6e0e489d29733)) (q (w 0x2caa5cec55b0b19 0x2c32595c4cd025e 0x57a45fc8bf004e 0x136a5cfc0f300f6) (w 0x72416d44db8b42 0x12fc1f14ba18b82 0x860108b349747 0xcca5d2c4b70eb1)))) (q (q (q (w 0x2e9e098815b0092 0xcc259ac60d1669 0x2dc2581c15b1606 0x2c0a196c32d015e) (w 0x30c0894b03974e 0xb606f802d0236 0x30e309832b04a5 0x44a195c20d1709)) (q (w 0x9141994b7183e2 0x2ea61068554974f 0xd3c1a68b870365 0xe141c384c29757) (w 0x2ebe5d28750975b 0xdf2477cbad11dd 0xcae1a685e90656 0xe2a5d8c1cd04a1))) (q (q (w 0x9425d9c41b0842 0x2c445dac01d0046 0x184416c82d5176f 0x9d413781b29773) (w 0xf643ef84bc9777 0x80c5b44bbd8896 0x17841dc895c977f 0x25742f14bc18bbe)) (q (w 0x2f042da8447070e 0x2f160f7858c9787 0xae448f804d0661 0x9325e3c60f055e) (w 0x6ca5e4c221044e 0xdea5e5c281050e 0x265444c4bcd86a2 0x2ef430448998ab6))))) (q (q (q (q (w 0x14842c649958c0a 0x16a41a98604977b 0x14b45ce4bcf8bd2 0x2f4e1848bcc97a3) (w 0x1812473c8e709c5 0xee429b4bd58bce 0x2f66294851097af 0xfea5edc4ad0c11)) (q (w 0x2f76263841500e6 0xd761ae81b106bd 0xb521afc2f91445 0x11f43724bdf85f2) (w 0x9c2334be18e6a 0xed429b44678006 0x2f9617c8aa697c7 0x2f9e23c847d0dd9))) (q (q (w 0x2f9c379847b0ebd 0x1d1c23f86e897cf 0x3ac5c68a828e8f 0x13941da8a8c971b) (w 0x23ae26484e911d6 0xed42998589049d 0x2f9c3a3874c97d3 0x1d3615782d48e8f)) (q (w 0x2fae135835906f5 0x10ca5f6c0490499 0x2bc1514bef8882 0x2fce16c82d517e3) (w 0x8ac12681cb1085 0x9425fac1ad043e 0x24643e54bed97da 0xa143d44bf7870a)))) (q (q (q (w 0x2fee18181b297f3 0x111c5aa4bfd8612 0xb525aac5e30bbe 0x2ffe3068bf30646) (w 0x30060f981ed04a1 0x300e5ab8be907f9 0x252250dc1631435 0x6243814c058616)) (q (w 0x15a3ccc7990d8e 0x232c2744045808a 0xcf40c087c6980f 0xe141c484a28f8f) (w 0x281e2258a069813 0x289a46bc0b511ad 0x16ec4fa4a278b7a 0x27262f589c893eb))) (q (q (w 0x277a4fcc5e913f1 0x13343d249df8b6e 0x22f626588bc8f4b 0x2baa3ccc79916c9) (w 0x133c5a64b65832e 0x25ae265896a969b 0x27da4c6c4cd1319 0x132c46249f78bce)) (q (w 0x2bf62658afc918b 0x2ca25afc40f16bd 0x16ec4b94b298996 0x2e2606f8b8892e7) (w 0x2262564c2031591 0x3dc5d048998bce 0x1e5626587949743 0x2a1a520c4cb1481))))))) (q (q (q (q (q (q (w 0x132c5894a878996 0x296e2678a5a9627 0x2de259ac60f1669 0xe244194b798362) (w 0x12862f384a09067 0x275a52bc5e714ad 0x132c3cb49d7800a 0x2abe0c08aae8f2f)) (q (w 0x256a016c1af0059 0x16f44b5495b898e 0x2cbe2de8b2e92d7 0x20ca543c48d150d) (w 0x16fc4eb4833898e 0x2c660038b1893af 0xb2598c5bd1661 0x132c55c402d800a))) (q (q (w 0x300e4548c029573 0x6000862b00c1 0x1d82030c50909dd 0x8c0ae462b82d2) (w 0x1ec626487b09817 0x20c2606cc010365 0x141457848318006 0xd5c1bd4c0f804e)) (q (w 0x304e0d98c1185de 0x6cc60ac2ef06f5 0x30664678972982f 0x23fa473cbad11cd) (w 0x152c1274c1b81d6 0x230c45688dc983b 0xbd417781b2915b 0xa8c00281d4983f)))) (q (q (q (w 0x308e1558bff1843 0x6bc15589ad03a9 0x30961f68516935b 0x309e0e581bf1085) (w 0x1400e8b5905a5 0x16ec0e58bc09853 0xb540578b589857 0x30ac16c4b5985b2)) (q (w 0x1344c04c2d8b76 0x14444db8536985f 0x22ce26488b2936f 0x2a0a618cc1b0365) (w 0x562619c0eb1386 0x71c5f94c3581c2 0x30e60f38bf2986f 0x2261dc07d0725))) (q (q (w 0x177a61ecb490392 0xa8c1694c3f8572 0x1e8e03787a29883 0x1fc621c0790011) (w 0x177c15782d6988b 0x16fc58d4c478b76 0x31261a086c29637 0x312e2a78b610ad5)) (q (w 0x31360e480f105a5 0x270a627c0f113a5 0xf1430b49c381d6 0x270c40c4c518006) (w 0x128a4e1cc3d168a 0x8345bb4c5390ae 0x11042354c558bd6 0x3166056813298af))))) (q (q (q (q (w 0xda62dc2030499 0x104c0d04c5d877a 0xf8402b4c5f882e 0x3186039809887c3) (w 0x318e1a7834d0365 0x31962c783e90a99 0x2f921afc27f06bd 0x17ac1984c67953e)) (q (w 0x7541694c69815a 0x2422635c005015a 0xa144554c6d8ab6 0x31be07487f09157) (w 0x2dea638c53d0b19 0x22c45104c738bd2 0x9407d4c758ace 0x31e60e589b698ef))) (q (q (w 0x288a63dc2990365 0x11042da4c7d84d6 0x32062d0876a98ff 0xc24641c27106f5) (w 0xccc0278132990b 0x1fc5324c8795ee 0x322601383fc94cb 0xe041a7834d1355)) (q (w 0xf142aa49ab86fa 0x5fc4d586c69917 0x26ae0c086fd02c2 0x257e401895f0bc1) (w 0x94a646c83509dd 0xa0c63d406b80d6 0x31ec16b4c8f84fa 0x13ba0e2c023038a)))) (q (q (q (w 0x17a43024c918396 0x325622f80fa9927 0x324a64bc5eb0a9d 0x2e144fe4c999162) (w 0x327607281189937 0x327e00f801d05b1 0x32861da83b30bc5 0x328e244849d01f5)) (q (w 0x94a652c2990b69 0x2eec1264ca78392 0x312c113854e9953 0x1fc607787f09957) (w 0x16fc656c1cb05a9 0xb640e38c7a995f 0xdea658c5bf05ae 0x117407d4cb3863e))) (q (q (w 0x79c5f282d90216 0x1aa41be8c7b03e6 0x319a65ac5bb0662 0x9c457a4cb78a5a) (w 0x15bc3cf86f71973 0xc1c36f4cbb8e0e 0xd340d9817b1356 0x15b438249ab869e)) (q (w 0x32a265dc7071976 0x1c142b886f7041a 0x1eea654c1ed0a4a 0x16342c885570802) (w 0x26ac65d82851952 0xd340d98337062a 0x1c2c38184b7069e 0x19a42c649ab86a2)))))) (q (q (q (q (q (w 0x178a334c285066e 0x14a448b8ca9953a 0x32e265dc3090b6e 0xc2448b4cbd841a) (w 0x2a4e3068a92997f 0x2fee48b8cbf17f5 0xbcc65fc2fd0365 0x17a41a983309983)) (q (w 0xea423a87d69987 0x135c1e7821b03c6 0x2241b6836f0f12 0x18b4336868b010e) (w 0xb62043c63d0c6e 0x22630882fb037e 0x5220f1c29b05a9 0x156c5ea421b824a))) (q (q (w 0xf3e2f388908753 0x273a316c5e9065d 0x16a40d9463d8a42 0xdec13f894b0752) (w 0xa145e84891948e 0xd4431648919122 0x252e1a88c928c5b 0x9325e8cbfd1121)) (q (w 0x2882662c1b503fa 0x22442c685d90bce 0x156c5e8835904fe 0x35406486e89443) (w 0x2f462b887488dd3 0x1b12663c5710ea5 0x119a664c17f02f6 0x1caa233c60d0c1e)))) (q (q (q (w 0x332e37286fb0196 0x1ba437180cb0e35 0x5ac0b786d48dd3 0x33361ab837c8e37) (w 0xb12667c4170b21 0x49450d4cd181aa 0xc6401f81fe9437 0x39c00441ff862e)) (q (w 0x33562948a9699a7 0x32b266bc3d30979 0x31a40044cad8c22 0xb5c01182b9178e) (w 0xabc30882b505aa 0x25b42ae89e099b3 0x96c02d883699b7 0x178447585e299bb))) (q (q (w 0x18340c788eb893a 0x13542cf89d899bf 0x97c39f49d98be6 0x9dc1bf425f8e26) (w 0xcbc164824c8e27 0x33860378abe8593 0xc4a671c27d06fd 0x72c5e443138362)) (q (w 0x8b4113809a9793 0x339e0e0825099cb 0x56a674c05b0291 0xe0a675c4c9032a) (w 0x2c0c0ac4ced895e 0x12cc257867c9607 0x33b62598cec99df 0x73c678c0e505b1))))) (q (q (q (q (w 0x25560e6895499e7 0x6ca67ac0130375 0x31ec16a4cf786a6 0x33ee03686ae99f3) (w 0x93a67ec06f02b5 0x78c5f94cff841e 0x340e03c824e9a03 0x245a682c12d0c29)) (q (w 0x12742f04d078a42 0x2f660e18bd89a13 0x342e2ae83c10aa5 0xc62686c55f0365) (w 0x10542744d0f824a 0x12b445a4d11898e 0x22689c86508e6 0x63c2744d15815a))) (q (q (w 0xb1a68bc4cf0826 0x1641284d19836a 0x34760f481b29a37 0x53268fc2b906c1) (w 0x101c48c414d8fa6 0x341d286789a43 0xf3401d843b0146 0x51c26a84d70be6)) (q (w 0x1adc0a181410292 0x198431a86250d22 0x49425b83190cce 0xaa440d400d8682) (w 0x14945ce403b8556 0x44c00c887c8147 0x50615882b7022e 0x1d220a1c01f15e1)))) (q (q (q (w 0x10e42d243a58ada 0x10e64f085e2879b 0x1f0a21dc69909d9 0x124c27245a5899e) (w 0x37c5b94635938a 0x21f608f881c8e93 0x139427384951765 0x2c8c6628316938b)) (q (w 0x348e2ad89a6998b 0xdb433686611039 0x252618089489a4b 0x2c8a693c1f71739) (w 0x1e360da85190f1a 0x2652574c18d15d1 0x179c5bd4d298bce 0x21341ee838a9a57))) (q (q (w 0xa246674d2d8b1e 0x34160958d049a5f 0xdf23dec4c70f79 0x15bc3a54d318606) (w 0x34d646784e89a67 0x167269bc5a710c1 0x1a9c2768599079a 0xf3630c861f0c8a)) (q (w 0x186a322c905115d 0xfe202ec05f00ba 0x1a9e109804909fa 0x139a482c55b0b1d) (w 0x1bfa69cc193084a 0x67425446ff8dd2 0x34b62228d2c8953 0x164269dc47309c5))))))))) (q (q (q (q (q (q (q (q (w 0x1f7c2724d3d8826 0x350610185529a7f 0x350e10e82270aa5 0x2c6c16a8bed176d) (w 0xabc5e14bb78396 0xac43024d459782 0x349e13a8d269a8f 0x2ee26a3c2b51a8d)) (q (w 0x13bc1e74bb997da 0x352e17d81b29a93 0x36c0044d4d85e2 0x16fc0fb89529a9f) (w 0x354621188ae92a7 0x108e29184230b21 0x2fca49cc5bf1271 0xac416a4d53837e))) (q (q (w 0x16fc5e84d558556 0x355e2dd8a1497a3 0xb4a4e2c1991389 0x356615581af0282) (w 0x253a5aacb550b19 0x16ec17c852104f2 0x3576172836a9ab7 0x22326afc4cf0349)) (q (w 0x6d4120488d84b6 0x31419982d903fa 0x5240a58337023e 0x19d432a864106da) (w 0x1c3a32ac6110c1e 0x7245dc4d61912e 0x1e76308879c9ac7 0x94a6b2c34b1535)))) (q (q (q (w 0x14946674d6780fe 0x135409f836a9ad3 0x1894348866d12a2 0x359209fc65d0fd2) (w 0xd8a6b2c479096e 0x35ae1988335043e 0x16443b54d6d8c1e 0xdbc28c858104aa)) (q (w 0x10043bf866d0b9a 0x51c49b863b0c6e 0x35966b287588b03 0x2626b7c1610eae) (w 0x105c036858f07c2 0x25f620b897c87c3 0x1ab44a8812100b9 0xb7c34a82570c82))) (q (q (w 0x12dc557894109aa 0x35be6b7873884af 0x16416b8329049d 0x18440a38149018a) (w 0x8841994d71823e 0x214a6bac22b1ae7 0x8441998363078a 0xcdc3614d778c1e)) (q (w 0x2ebc26a4d798662 0x11e416e86229af7 0xa544368d6c9afb 0x4fc2c082c3023e) (w 0x11e416e860f01aa 0xcdc4e34d7f8e86 0x183c34a867506d6 0x1c526c0c7431af6))))) (q (q (q (q (w 0x1640d5805d10e2 0x17341a1825503c2 0x1dfc1b5836f0292 0x1a5434786750c82) (w 0x16040678d7b042a 0xbc40d98d81023e 0x1c2c6bf872705f6 0xb7423c8d7d0e86)) (q (w 0x7866b78750819f 0x8ec02c8c0d0e1d 0x1c743f285818d5a 0x18442f085df08e6) (w 0x6cc29687228e2b 0x11cc2bf85e30b02 0x1a441b684d509ae 0x17cc36086bf0cea))) (q (q (w 0x160630887150b3e 0x18e4401861113b1 0x1c3a38ac6370d16 0x6d411b887184a2) (w 0x1b4a11bc25500b2 0x14b42c849d980b6 0x35f6106870e9adf 0x297c1fc4d7f93b2)) (q (w 0x1edc33680590cfe 0x1fc5d84a5f86da 0x14b410687109763 0x360630885e3132e) (w 0x360431b847315f5 0x100c6774afb8d5a 0x1c3a6c1c4d509b2 0xf2c2f74d85849a)))) (q (q (q (w 0x11d4677867d09ae 0x9941b743cb88ee 0xf2c6c14d8785c2 0xf2e3698d870c3e) (w 0x4626c4c207065d 0x1fec4a84d8b83f2 0x81c0d947fb81aa 0x19b406a887e9b1b)) (q (w 0x35141378c7a90ff 0xb646b88b1b037e 0x51c02d80c50e1e 0x35c608f86110292) (w 0x1d9a6c7c0791151 0x16c3db4d918ae2 0x36564a8871c9b27 0x365e5d7834b0e2a))) (q (q (w 0x1c542c04d99823e 0x366e2968b548b03 0x36660f081611b31 0x1d6257fc0b315fd) (w 0x19b44874d999b32 0x1c744a886371b3b 0x2ef43b34d9f823e 0x1c3c12e81b90ed6)) (q (w 0xcdc19782010442 0x33441b7836b04aa 0x18dc14a865b0cda 0x6cc4a887fb0c76) (w 0xc141868d9f0e4e 0x183c0b08d9905ba 0x544380811f03c2 0xb8416f86189b33)))))) (q (q (q (q (q (w 0x18542f0859f10ca 0x1c3c12b805f08e6 0x18443078215172a 0xd2c38a86ad00b2) (w 0x1a5411b894c80bf 0x178423984d50fca 0x8563088295055e 0x200c163897f16c5)) (q (w 0x1a3411b865f0cfe 0x13543f286950d16 0xcc415c85e108e6 0x1ab402f8581042a) (w 0xd2c09181210e2a 0x365c06a86110c1e 0x834035405f975e 0x36640b0805e80d7))) (q (q (w 0x6ca02fc71d03c2 0x1fa46ce4121938e 0x48e14a80d50586 0xccc391822312f9) (w 0x183c2fa8d8d0aee 0x200c34884d70366 0xd2c487866f0ce6 0xc346b68123096e)) (q (w 0x69402f82dd060a 0x36640f08161028a 0x357c0c5870080bf 0x88c5de405f80be) (w 0x23e435641238456 0x17e02f8758842b 0x18440e58abf1a89 0x11cc4af866e84af)))) (q (q (q (w 0x184411d8aaf06da 0xb5c16c82570e1e 0x1c540a38149018a 0x4cc023804d0696) (w 0x212c08f8611175e 0x694380861105fe 0x360212bc16102a2 0x31ec04488a90216)) (q (w 0x183c3878a35172a 0x22630882ff1096 0x113c004802b1939 0xbfc42585e1194a) (w 0x73c3a9444f8c22 0x113c08582d90012 0x15c430882ff1096 0x69414c80891aee))) (q (q (w 0x42c2f04089899e 0x35b419882d70572 0x22417f86110c1e 0x39455a408984ae) (w 0x2243ac4257865e 0x1ab202fc1e100be 0x17c39c40898f16 0x78632d8d1880bf)) (q (w 0x1d42227c25b1b25 0x161459d405f80be 0xabc14785df1a0e 0x321c15081af0362) (w 0xca4059832106f6 0x160618586110c1e 0x1c7436c805b15f5 0xdec10e81b3050a))))) (q (q (q (q (w 0x18562b7830b063e 0x6cc0a58cbb0f21 0xccc19b834d0e2a 0x1d4a30cc60f11da) (w 0xabc14787919a0e 0x18541bd81af0362 0x15c41858619063e 0x35438e46158e1e)) (q (w 0x1d642c086150c33 0x78431d4581975e 0xc8409981470c92 0x78614a811f0166) (w 0x183c1998375049d 0x243e02c8d7f0c2b 0xdea30ac20d0c29 0x1ab438a8337174e))) (q (q (w 0x3540f0861500b2 0x63438e860f02c2 0x16045d787590616 0x16060b08197031a) (w 0x1c3a30acc870aa5 0x1604380494d9036 0x11e410a4581831a 0x1c745d7875713b2)) (q (w 0x190435642158e1e 0x11e426a8695121e 0x1352487c1610eae 0x2ebc487495f88f2) (w 0x65c0b080d503c2 0x58410a871d031a 0x6343808581032e 0x148423989ee83c3)))) (q (q (q (w 0x1a2c3a9875509aa 0x1ab431b85710ade 0x1c74387861113b2 0x8341974581975e) (w 0xc2c3078715066e 0x254408f8ab2921f 0x1d643078161121e 0x7842c08baf0e3a)) (q (w 0x366a2c0c161032e 0xef401a490f850a 0x6342c08700877b 0x254408f8d788b03) (w 0x1a5434686411006 0x183c3ab847909aa 0x1d645d7871d02c2 0x6340f085810e02))) (q (q (w 0xd7c2968c7a83c3 0x1014239875513de 0x322a2c0c4d709aa 0x32d400484ef063e) (w 0x272463d893d1976 0x184417b884b0c1e 0x1a543208d710532 0x184417b86d30b02)) (q (w 0x25f62b7870e8b03 0x23b6511821d11d9 0x6340cb81610b01 0x245e381b28b03) (w 0x3944f7897303da 0xb5c16a880d0216 0x184417b884b0c1e 0x7845d7858112ff))))))) (q (q (q (q (q (q (w 0x23b630788ec8b03 0x1d5a2c0c58100bd 0x27be26a89c788f2 0x1c3c63e88470365) (w 0x1c4257dc05900b6 0x7b40df837b0cd2 0x23b463d8cb103ce 0x524062811f05b2)) (q (w 0x19044018afb0296 0x18444f786950d1a 0x1d645d786d30532 0xd3457d86d28cd3) (w 0x52c0a3811f0662 0x271c26a86950c82 0x184416b80c50c1e 0x5842c08669175e))) (q (q (w 0x17c0f082f7032e 0x2bee2b787068b03 0xa644028bf90dee 0xb5c12b83308def) (w 0x16044d5837b0dee 0xbdc425818d0c1e 0x17e02f81e10c22 0x1d420f0c611121d)) (q (w 0x183c408405f80be 0x1606294851484af 0x178211bc2370d59 0x14a438846f7940e) (w 0xee425148118a5a 0x243e2f085df088a 0x105c29682870b21 0x281e136824e9357)))) (q (q (q (w 0x15bc3aa4ba78402 0x32762b786f0978f 0x1b8e4428ab10dc5 0x22e644288b90dcd) (w 0x114c37480cd0dbd 0x32d61038b689563 0x346620b82811229 0x35c62b88bc70ea6)) (q (w 0x25c26bcc8350e1d 0x2f1c38749718c22 0x16a418285e09aff 0x35c43874d818c22) (w 0x20ec05781189ae3 0xc3447a85a70542 0x364e6c08611005e 0xd544fd860f0241))) (q (q (w 0x133c0d28d930366 0x486239805f1b02 0x27ee6c08d930365 0x6ac26a805d0111) (w 0x18241a38343095a 0x102c1e0856114be 0x97415080a113c2 0x6cc0ec89ab0eaa)) (q (w 0x1c7406a870f0c1e 0x27e459b8bce80bb 0x35c44fd849700ba 0x6cc4d58d7e80bb) (w 0x174044c35506a6 0x48402f8161034a 0x1ce42678701099e 0xc3408c405d8ea2))))) (q (q (q (q (w 0x2b40548d8d005e 0xcc419782570266 0x2866c084cf0c1e 0x28b4470412188e6) (w 0x17f4277852f0357 0x23d44cb85e30b4e 0x4841aa81b3061a 0x4862398d810c22)) (q (w 0x135434a86411b29 0x183c2b08609095a 0x47c05089e10ea2 0x133c380860f0662) (w 0x133c0d281210112 0x1760b0805f00ba 0x183c10385630c29 0x27b40d54089899e))) (q (q (w 0x282c29784ef0143 0xbfc2f085a7154e 0xd5404441218c22 0x4860908c7b04bb) (w 0x13bc0d5856113c1 0x48424b849f1962 0x484085825d05fe 0x6ca090c05d00be)) (q (w 0x7b4004825706aa 0x25c40858d81154e 0x212c09082d705aa 0x17c308805d05fe) (w 0x4860f389ce80bb 0x1741a1c4cb0e89 0x35409f82c280bb 0x1c7439c847905ca)))) (q (q (q (w 0x127e0b087010eae 0x17f664982af1931 0xa5402e84cf093d 0x18562ad8bc6893f) (w 0x19d432a82dd10b5 0x156c36c465584b6 0x15bc2ad870691c3 0x14945bc81b29357)) (q (w 0x18543a984170b16 0x154a4f6c571178e 0x27b438749fb878a 0x127c0d2805f0532) (w 0x1ad224fc4cf00ba 0x11e417289ed882e 0x1c7439c86150eaa 0x28b6387856f0eae))) (q (q (w 0x19d4320823706dd 0x17341c68a4e846f 0x8dc34386b308b2 0x33440da81b90ea6) (w 0x35423c82e5027e 0x1c043ab871d0e72 0x28b40d2413f8c22 0x17c02e84cf02c2)) (q (w 0x24108854e8373 0x212c16a897109fe 0x105c3d989ed05ba 0x15c430a8bc70ea6) (w 0x27ea11bc6110c1e 0x6924f6c60f0422 0x1d5c39c8479046e 0x174267870f02c2)))))) (q (q (q (q (q (w 0x1760dc849f00be 0x6e63088d4d05ad 0x132c3a2805d0ea1 0x183c1aa8d7280bb) (w 0xb9436542379932 0xdb41b5825b0db6 0x6ca365c337093f 0x6b41aa860f046e)) (q (w 0x27ee30789fc846f 0x4ca516c60f1ae9 0x12c433e4a4f808e 0x210416c44b1896a) (w 0x12d630882fb050e 0x337420082df010d 0x354356825b12da 0x276430a8bc70ea6))) (q (q (w 0x21e2b8871d0da6 0x2106163823d0639 0x1d645e38a130ea5 0x297e38785710e5a) (w 0xdb2327c34b0c9d 0x198c336831b046a 0x1d4259bc6390c6e 0x25b264ccbaf14be)) (q (w 0x18545e38753082e 0x32643878cb18ae2 0x1740b08d5f1ae3 0x35ce26787009abf) (w 0x1d5c36982e519b9 0x363620086b49aeb 0x26ce23c82e51365 0x14846838d370f65)))) (q (q (q (w 0x15bc2b887330e62 0x2f1c29087529b27 0x34dc2c54d958ae2 0x1b5c4708d070a42) (w 0x5140d248e18db2 0x366659b81489b2f 0x1c3c6588baf14bd 0x366e2b8875a94bf)) (q (w 0x1d6202ec05d0e59 0x96c3694d9d867e 0x187423c8d829b3f 0x5243ab86d30eb2) (w 0x19b433986370d22 0x36743db836d01a6 0x1f926c1c9d91b3e 0x367619e8ba5138e))) (q (q (w 0x8ec10d8125166d 0x36860b0833d1b3a 0x12b414088990365 0x1ecc4cd858f0a4a) (w 0x18543a98479082e 0x1c3c2b88757178e 0x1854590858e9337 0x266c590c255178e)) (q (w 0x357c02e8da11b2e 0x35cc3a8870f0e8a 0xf2a02ec4cb0e72 0x19b43458d070b3e) (w 0xd241a282dd1006 0x113c41b86390c6e 0x21c06a86ad0eb2 0x2f1c4ec81750e3a))))) (q (q (q (q (w 0x1b4c12d85710ea6 0x100466d43cb8e1e 0x178c34a84730f12 0x1d4c1e582ff0caa) (w 0x27643698bc71b2a 0x15c40ba86110e8a 0x14842f143cb8e1e 0x186630c874499b7)) (q (w 0x357e0ba871d1aea 0x183c4f7861517b5 0x1c3c1e58d5e97b7 0xdb419b8bda9abf) (w 0x12c428e86370cda 0x11e45d787890806 0x96c0ba875713de 0x195434a870f00b6))) (q (q (w 0x1d140ba870f00b6 0xf2e6af86d30796 0x3342201c55f12d9 0x193c3ac44b18fda) (w 0x32c45e38753174a 0xf2c0ba870f0ae2 0x5d4258836e8a3b 0x18ec11c87cc8963)) (q (w 0x4fa11cc14b106e 0x1d140ba870f028a 0x2e02327c51d027f 0xac072806d039e) (w 0x1e2663d894e8cab 0xbc67c47cd8c22 0xfe4672809711fa 0x13c20b89ed0aaa)))) (q (q (q (w 0x1da4033804d0086 0x183c4258d650266 0x140994b818c22 0x105c51c4bdb8006) (w 0xbc406787690366 0x51402e8b8105f6 0x1d14387856f02ea 0x33e1e5864f0a3a)) (q (w 0x6cc63d835304ad 0x25c20b87549703 0x15bc12e8b81005e 0x4cc02180670e1e) (w 0x9740dc402f828a 0x33c017829f01b6 0xbe02e83cb0c9e 0x33e27786550011))) (q (q (w 0x183c51682070a9d 0x184442580088373 0x24f432a87cc84bb 0xf2c06781b904ba) (w 0x193c308884b005e 0x1f361f3858e8cab 0xcd249ec1b11aed 0x19541088d770532)) (q (w 0x1956017864f0c1e 0x6cc49e80cf0371 0xbec1788d6d053e 0xbc1e5864f0caa) (w 0x44c224883a819f 0xac07289710236 0x97430a89ec8373 0x6cc63d8cc284bb)))))))) (q (q (q (q (q (q (q (w 0x1c3c0dc825c8cab 0xbc411b81b28373 0xbc06781b905f6 0x193c1e5805d0a3a) (w 0x17615781b2805f 0x178a067c5a70bc1 0x18444f0838b0a56 0x8de29685e28373)) (q (w 0x21a12ec1751931 0x1d140ba870f1ae2 0x2c9a043c02f04ba 0x16c10d86370cda) (w 0x364c470825b0797 0x5d4387856f0ae2 0x5d452f451d85fe 0xbc043825d0a3a))) (q (q (w 0x9760ba8d9c810f 0x115c1b38595062d 0x1dfc34185cd0b8e 0x52c31c863b0cc6) (w 0x366228ec47902ea 0xa940d9464f82ea 0x157c3278d05157a 0x12d411d8759067e)) (q (w 0x146428e80c501a6 0x8ec11a8ccf0b1e 0x105c3ab825d04aa 0x1c3c5e3872d1b06) (w 0xf2c36940d382ea 0x1c3c069872d1336 0xbc3a28087027e 0x1c3c0698b2102ea)))) (q (q (q (w 0xbc043813f0e8a 0x35a2017c7510996 0xbec4d44087850e 0x4fe65285e081a7) (w 0x17f2017c02f1ae5 0x278451742358c1e 0xc3411b425d860a 0x11e42e642378c22)) (q (w 0x15744b6428785ca 0x198435b86c28797 0x147620b858e896b 0x183c2a7821f14f1) (w 0x276c0dc45fd89de 0x15c439e464f8c1e 0xbe017873891c3 0x125c4f088610795))) (q (q (w 0xbfc2908aa7092f 0x266e115858c927b 0x214a069c61101a5 0x8740d947cd8f9a) (w 0x27b610e89fa9353 0x1c2a4fdc35918e9 0xd34576462b8c56 0x297e1ab8aec945b)) (q (w 0x34c292810703f5 0x6c414740d3838e 0x65c4d74107835e 0x5a40bf86c683f7) (w 0x2af60f382d8935f 0x6ca576c1691245 0x2bac516ca2d1322 0x1743024b21832e))))) (q (q (q (q (w 0xdea02ec60f0ab6 0x8ac0d94b279872 0x65c20b88e30b1e 0x30e610a8d729703) (w 0x13bc1e086a71a15 0x1ecc13f8a79097a 0x18142258861120a 0x183c2ad8a470c12)) (q (w 0x2e061448b808d4f 0x183c13f855f0f99 0xae43c88c388f9b 0x15c44d7886906c2) (w 0x132c3a2870f099e 0xbc3e686a71702 0xf2c2774b818ea2 0x16ac32788610372))) (q (q (w 0x35cc10a87910366 0x7ec1bd89af04fe 0x15c42658745099e 0xbc38786a71702) (w 0x5840cb82148373 0x35cc3dc827f06fe 0x132c3a281b90616 0x1d445c0802f0d4e)) (q (w 0x18141e088948373 0xa3c1138d430c12 0x183c1be837b032e 0x6e60dc8d7e842b) (w 0x12f408c83850069 0x16b415d8bdb01fe 0x324c3dc81b30662 0x156c250808900ba)))) (q (q (q (w 0x132c3078b2118da 0xbc5108351099e 0x1ee410a42bb8372 0xbc15d83510112) (w 0x17c3a240898372 0x2241e5ca2d0577 0x22601781b90996 0x2f1a0dcc34f19c5)) (q (w 0x1d72044c70f0112 0x28c2fe464f8ade 0xa145e6837b0ab6 0x2243878bc7060e) (w 0xaec1b045fd805e 0xa141c0837b0577 0x2f1c18381ad035e 0xbc044870f0996))) (q (q (w 0x17c1b040898bfa 0x4ca02fc38106f6 0x174425833104ae 0x133c308860f0d4e) (w 0xbdc523837b04fe 0x291c10a802f0112 0x176017808905ee 0x1c3c1c080d3198d)) (q (w 0x17404482f7050a 0x1e2c10d405d805e 0x1c3c02e8bc681a7 0x8562b8870480bb) (w 0x27641a087150435 0x7ec4d7872d0eb2 0x25fa2fec4cf05ee 0x17f4516835f18f6)))))) (q (q (q (q (q (w 0x276406989ee8bfb 0x34e4d7872d0e8a 0xbdc0fd85fd0796 0x2242678baf1ae6) (w 0x2f1c02e802f0996 0x17f613e81b28797 0x1844353c1f318cd 0xe023c5c1af05ee)) (q (w 0xbdc3c586a90576 0x34a15dc1ad035e 0x17c0f382d50cd2 0x6b40d782f70c22) (w 0x35cc5b289af175e 0x1d1426584cf0576 0xbc04484cb0796 0x9fc1bd402f80ba))) (q (q (w 0x1c3c017875080bb 0x17e4878606805f 0x2260ba816f0dcd 0x34e0ba81870dbd) (w 0x5cc0b785fd0d89 0xf2e3088c368577 0xcc412b8c5905ad 0xdec1be81a1191e)) (q (w 0x1b7a334c6110c1e 0x1e460b4878b82f6 0x1d4a425c55b1225 0x15c45e386151226) (w 0xbd40d94895948e 0xdec14481a092ff 0x18545bd49ef86fa 0x2f1c4f782ef0c1e)))) (q (q (q (w 0x1344118802f112a 0xbe44488bc68c2b 0x2bc63b46158c2a 0x1c4416c82d50a2a) (w 0x224614281e703e6 0x1cd230ac6150e71 0x55455e489588fe 0xbd4308837d06f6)) (q (w 0x18562678614945b 0x2af637a847f0ed9 0x2bb244ac8950dc9 0x35cc375872d0196) (w 0xbc1a186950c82 0x35ec576c4d10462 0x1344118802f1732 0xaec3c54b2185f2))) (q (q (w 0x2c840b0837f0577 0x1344118802f05de 0x1e2c4f78bc68f17 0x1e2e2688231005e) (w 0x1e2c0d782f5164d 0x1344334478b8c22 0x1bd423d874e8cd3 0x8c401786689643)) (q (w 0x2c9e3c5866989a2 0x8c401787471af5 0x2c9c17c84cb09a2 0x52408f89c8964f) (w 0x163c11680989703 0x2f1c697841718ba 0x1b4c13e89c917b6 0x6cc5c0805900b6))))) (q (q (q (q (w 0x190433482ef1ae6 0x8c40178b270d2a 0x224204cc78b09a2 0x26417a837b0996) (w 0x1344118802f0c22 0xbbc17a82ba8133 0x2640b0837d06fe 0x2662688231005e)) (q (w 0x177c68384ff1895 0x135215dc6110c1e 0x84c15d874715da 0x253c4b880fb000e) (w 0xae46aa8baf05ae 0xbc30881b10556 0x132c04c84d10462 0x2f1c62f858e8577))) (q (q (w 0xd84111822b0702 0x1344118802f0576 0xd3c0d942bb8132 0x26463182ba8cd3) (w 0x21a43e68bc68577 0x26415d82ef0cd2 0x1344118802f0f22 0xbd40d786a68133)) (q (w 0x3ec00183e08577 0x7e416c82d5015e 0xe040d08d2f03da 0x2f1c17a81ad050a) (w 0x8c401786110996 0x1b7a04cc09909a2 0x1b120f6c173030a 0x7b60f686c702de)))) (q (q (q (w 0x1bc21f0c2f50f91 0x133c04c466982f6 0x128a04cc6150e72 0xae44f746158b56) (w 0xbe4683852118ce 0x13442b787550b76 0x16ec50a8cc70202 0xff2353c3650132)) (q (w 0x16402d838d163e 0x190433f814b08b2 0x13446bd86950d16 0x26423d80cb02de) (w 0x27ea3c5cbc706ca 0x156c53c47c98362 0x260c3e484ef0f9b 0x222e4458c508f93))) (q (q (w 0x8c43e4c5e70f91 0x1c42448c3650132 0x27be2f386130b7e 0x8c4353878b1122) (w 0x268a353c3650132 0x15c43a9878b8b7e 0x29e61b2809913f7 0xbd40e946a78d4e)) (q (w 0x13bc4508c3695db 0x28844484b1f835e 0x1d3c006872a9123 0xdec14181a08e9f) (w 0x6b40d7836106fa 0x177c2468532964f 0xdea5c0c2f912e6 0x11ba61cc27f1336))))))) (q (q (q (q (q (q (w 0xec601b83b10776 0x12aa4ecc9d90295 0x3dc0044c5d8712 0x6844c74c7781de) (w 0x294c4ee8be49933 0x19c64c4ca58a42 0x329400483c5117a 0x40426887450fe2)) (q (w 0xbe4118894f0d4e 0x32c603388bc994b 0x32965ef80231949 0x326402a80931745) (w 0x244ee85450a72 0x25cc17c85171a0e 0xa242c4882c80ab 0x117c30980551702))) (q (q (w 0x1344118874f01ee 0xbe42ef83650132 0xabc3548a4d12e6 0x2bc16882a30556) (w 0x5bc0808ca5052a 0x2e6449040558d4e 0x1f6c02c84010296 0x241e28921917a)) (q (w 0x3dc0778231129e 0x1a9c06280550e8a 0x24825c0c10102de 0x6ca490cb2f0a8a) (w 0xe3c48885350ad2 0x2ec20084ad105a 0x1a2c08184d909aa 0x31431d86370c5e)))) (q (q (q (w 0x15a60808b988177 0x5bc11880bb13b1 0x14fc46240bb818a 0xa2469788430a6a) (w 0x184c49085690176 0x16c4062816f0202 0x184c49087108177 0xb7417782cf0176)) (q (w 0x8c43a280f71702 0x5bc08083650132 0x2ee02a80c50d4e 0xe3c4888a251191) (w 0x13642568401105a 0x15c43b8438f89aa 0x248431b868b071e 0x8c4309828913b2))) (q (q (w 0x3140b7810109a2 0x15a61e28008871f 0x24c047862f87f6 0x1d1407b838f1932) (w 0xd9404c84d10462 0xabc02a86a70202 0x35541be8c15055a 0xb2c05782a305a2)) (q (w 0x148463340558176 0x23e17c82ab1846 0x2ccc2c480271251 0xabc14d8c471a0e) (w 0x1aa413f82890366 0xb641188613011e 0x11c2047c2f905ae 0x14143a784830866))))) (q (q (q (q (w 0xabc14d8c4712e6 0xbe416b829505b2 0x2dc238874e8177 0x2ec63382a30a0a) (w 0xa5416c808f1a8a 0x319a047c2f905ae 0x23a05dc2f9188e 0x2c32047c3650132)) (q (w 0xa6c3a789270732 0x249a1c7c2d7052a 0xe3c151874f016e 0x21821c7c2d7052a) (w 0x9c494874f1652 0x1a9c118838f03aa 0xb6416b829502de 0xe3e1b2809900aa))) (q (q (w 0x30e405b864d08e1 0xaac0d982a30e9e 0x2641c7828906f6 0x5bc353808f06ca) (w 0x15416b829505b2 0x157c4938842871f 0xb6c05b81b304fe 0xe3c177874513a6)) (q (w 0x1a9c0b78055011e 0x11bc21e88608e9f 0x231649383991252 0x23140ea8005117d) (w 0x12c2a848bf8462 0x16341b984ff012a 0x14c104855f045e 0x11c2029c2890366)))) (q (q (q (w 0x1074326838b085e 0x6cc2af858f0b1a 0x108c1d880530012 0x14e14482ef039e) (w 0x14c104cd0d1085 0x1d143a788bf0512 0x15404783650132 0xbbc080816f0d4e)) (q (w 0x1e0c3ed4053871e 0x11bc53d843d0a8a 0x184c69989270732 0x23c1b2809909a2) (w 0x4040b786a700aa 0xe943a5405580a6 0x8c402a8710811f 0x17045e8405380a6))) (q (q (w 0x14e353805300ab 0x1e4a0b7c3c51461 0x8be1cc8a7b072a 0x274c5a08c891665) (w 0x6bc2df8c36871f 0x13440808b26874b 0x1e2a029c05305ea 0x1e221d8c3650132)) (q (w 0x268a20ec2f906be 0x14e02983650132 0x27aa3a5c2310e21 0x319c29983870772) (w 0x1d3e17c894f0532 0x6bc0e38bff1305 0x1e0e17a828506f6 0x1e2617a81af196d)))))) (q (q (q (q (q (w 0x14e353805500a5 0xe644b584411341 0x22fe1cc846e8f27 0x1da2488c8550aa5) (w 0x8442aa49218ade 0x1761ac805c93d7 0x14c1b280991429 0x28da029c6a700aa)) (q (w 0x16fc50a405586b2 0x158c45880548d4f 0x16ca02ac5e706b2 0x31ea451c8a318ae) (w 0x2f3416b82d903ce 0x14e0298700944b 0x28c61b280990d4d 0x3272147c227051d))) (q (q (w 0x86c3964a3780a6 0x1a5432086d300b6 0x5a42688baf09aa 0x2f1c02986eb03f6) (w 0x23fe06d88fe8437 0xb6253dc52117c9 0x11e43a280e9118a 0x8c437581fb0eae)) (q (w 0xd9404c85bf00a6 0x231610d847314f6 0xae43544a37946e 0x215c4944b0d820e) (w 0x2c345f985b50a0a 0x11cc2f08be50462 0x13441b280990b7e 0x347a586c21b118a)))) (q (q (q (w 0x65c4f18a4d0446 0x11cc2df85e1161a 0xa8a586c21b146e 0x2dc2198035017e) (w 0x31bc4dc846b072a 0x1d5c23c8d3301d2 0x11cc2df83650132 0x86c4628a37074a)) (q (w 0x23431740bf961a 0xadc0e7811d0122 0x88c1b088ff1aaa 0xd9404c837d0702) (w 0x2460cb84730b7e 0x11ac08b84431075 0x2fa1cac0e918de 0x24610d8a370122))) (q (q (w 0x2fca05fc589071d 0x331a10dc5bb1786 0x30845f940918122 0x244380438f929e) (w 0x163c20086208123 0xd0464e827f0abe 0x1bd43798169096e 0xbd40d986df0dca)) (q (w 0x24417782f705f2 0x1c44518805380a6 0xec402982311122 0x1340994053998e) (w 0x31ec316833118d6 0xa141a885e9167a 0x2465e685e91306 0x16ec5f2810b1449))))) (q (q (q (q (w 0xec617b835106fa 0xeb445785391525 0x111c07a84a31942 0x29ec2908d070176) (w 0x1f9c1ff40bb8b7e 0x15a422c838d0887 0xfea310c0c501d6 0x1144004807710c2)) (q (w 0x15a41518845055a 0x21842c742ad886a 0x30c4228827f0abe 0x306c05580b70b62) (w 0x1d1431082d7055a 0x129426a868b0cfe 0x1e0c4eb85bf0e8e 0x260c05d84bf175e))) (q (q (w 0x134402983650132 0x10f405b84328177 0xb5c1cc892708de 0x16fc66480bb01ea) (w 0x331c02983650132 0x1b9423d872a8177 0x188644e8212855b 0x1d14317c47b0dd5)) (q (w 0x2ee05d8bc69077 0x1ccc6408aa30db1 0x2246490856f0ed6 0x227600481cf1691) (w 0x2612462c06314b1 0x15bc334492181e2 0xe041448bc68cd3 0x2ee02980bb0322)))) (q (q (q (w 0xdf41c08d590fa9 0x57403880e1031a 0x26405d818d01c2 0xdfa05dc05306ca) (w 0x223eac27f1336 0x2e324cdc04714ee 0xda0eac00503aa 0xede04a809b076e)) (q (w 0x2ebc26b888f0ead 0x100428c8b9909a2 0x6cc2af858f0b1a 0xbe417b82ef05ba) (w 0x2ec1bb816105ea 0x13443a38890911f 0x224423988be9373 0x16fc44789b901ea))) (q (q (w 0xbe402983650132 0x223e66380bb05ee 0x173428c87d50365 0x1354347877f0eae) (w 0xbbc2688747175e 0xbe4664888f05ea 0x26e605d82dd05ee 0x3d40ac899b02b9)) (q (w 0x223c4eb89b91337 0x22441b2809900a6 0x13444eb899b0e8e 0xbdc02983650132) (w 0x224644780bb05f2 0x3d40ea8b4102b9 0x26e438841d58b82 0x8c4447889103aa)))))))))) (q (q (q (q (q (w 0xbd402983650132 0x3ac55241d58176 0x26402981d50322 0x17f41db488f86ca) (w 0x24031815b0086 0x7540c88921111e 0x26402982ef05ea 0x14e05d82f706ca)) (q (w 0x30ea05dc07702bd 0x16ec5ef41d5899e 0x97e118825e911f 0x2ac2448c5b719a9) (w 0x16f43cb4921857e 0x26e62678ae28f2f 0x12a2512c4c91a71 0x6c402a44a9898e))) (q (q (w 0x28c61798c4680ab 0x31a251bc01f1851 0x6bc65d4a59815e 0x2a4e2968d5a94ef) (w 0x1f320a0c1af0281 0x28843c447cd8bce 0x26b615889ac8f13 0x18f2551c1b118e9)) (q (w 0xac46ac463d8b6e 0x113e0b8844e9563 0xf2a571c17119b9 0x132c3c943cb85fa) (w 0x2c362f58b3e8f27 0x319a006c1690019 0x17041ca4b2785f2 0x8be265822e872b)))) (q (q (q (w 0x6343e0c4cd0f81 0x1ec60ca87b09667 0x2eda3d1c4c90f45 0x16ec3c44b3f8b7e) (w 0x27fe1d989fe8f13 0x1e4a1e5c1af0795 0x6044a047938b7a 0xaee2dd82ba9283)) (q (w 0x14a5a0c5bd045d 0x331c1b280990f16 0x212642481b280a7 0xbbc4d18b830365) (w 0xf642c94b4985ea 0x17044d1459387ba 0x2e0e3c587109703 0x23225c6c2210365))) (q (q (w 0x112c25e838507b2 0x1d2a5d1c6090c0a 0x8c43e48bb78d4e 0x29e402983650132) (w 0x2641188a8894f3 0x14c53c8a2106ca 0x29e61778ccc8133 0x1d6a544c5c11429)) (q (w 0x2643274bd18ada 0x2640ca875097bf 0x308e04c87509843 0xe3428a84131251) (w 0x1a0c2e384590a32 0x8c44ec863b0efe 0x30c606586ea9853 0x30a62b887531852))))) (q (q (q (q (w 0x2d4c61485bf0ea5 0x30a65e385710e02 0x145e49485450a2d 0x1d14614847d0dd5) (w 0x308c0ce819b0eae 0x242494cc2102c2 0x20242df87111692 0x1f2438840918462)) (q (w 0x308411880910d4e 0x16ec4d140919252 0x148456c8a7a8f93 0x2442b78cc70eaa) (w 0x15b43ae40919846 0x16fc619889c9253 0x2d261d2898e913b 0xb3630682cd065d))) (q (q (w 0x30a62748969094d 0x1caa619c0f116e5 0x26b41694be197c2 0x104c61449ad8556) (w 0x5ac3754c3791de 0x1c1a61cc7010da6 0x24642744c3b82c6 0x26461b8750988f)) (q (w 0x246261bcbc70122 0x1e2c3de841312b2 0xe3434085f298af 0x104c273882f095a) (w 0x31419b87590b42 0xd408e849508e6 0xadc5fb8ab101ca 0x88c3a88c5706c2)))) (q (q (q (w 0xdf43a280990702 0xbdc0fd809107c2 0xd63ab8bc7186e 0x88c1a682bb0365) (w 0x14144198c18823b 0xae46aa894f0bbe 0x8c45ef83610556 0x293408e82230b76)) (q (w 0x24417c83810576 0x2a4c2ef4495806a 0xbe42dd82ab0572 0x2c9c290838e8d03) (w 0x47415d84950d02 0x16ec17c8a4d0702 0xd60488231006a 0x20a40d942bb976e))) (q (q (w 0xd415d8a7907c2 0x8ac62540358122 0xd4138870e8123 0x1da42b687648577) (w 0x9341068360892b 0x6b40d7870f037e 0x2052549c2f506f6 0xd45494815837e)) (q (w 0xa7c00442bb8576 0x2ac65e8875c9527 0x2122593c5bf18f1 0x1d4a424c5eb041a) (w 0x31243994bb78ada 0x1a344018bb70ed6 0x5843b5cbaf09aa 0xbd18e8e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1697181528371671154694),(6,563003283695091743),(13,569517707961641409315949715604),(16,74357129229024814341152903),(22,6789163015433742393479),(23,123160269013145),(26,999916777973932079),(28,313095504809124375932359869551762495094919),(29,1085473625216540847),(32,594282552564736295074622726283),(34,112163810541709),(41,1135013221251162159),(42,139104865493165),(46,1139543209829400749),(47,42041906585667374903234593635350020248),(48,16577749159),(53,842269348726972551),(67,132506654679185),(68,864774697848676383),(71,131956832125014),(72,76171551088752710647259306),(76,106115153797167),(79,70427603630808318149271692),(80,1139534964767391931),(81,1139543212379472041),(93,999886538786652299),(95,334877896769947425809788326270103427661970),(97,74357129102937770012401806),(103,9335174032858675847352),(105,711652310518341665),(127,7896026205551691227270),(131,1080963428250927248),(142,76171513983568989845381297),(144,609136625549358419379538477223),(145,1121528813870096557),(154,12483543195),(155,15101231313),(159,5111783788616692920817081547940019),(160,57128423450335020332531856),(161,1049465169229701263),(166,1418650926796947470),(183,122059079426187),(213,1062973771102093499),(220,869297544030847121),(226,74355837817346209910939783),(233,9298244486775166140585),(234,132504641331335),(240,9187564038826053009577),(241,9076626847213997572243),(246,711652313672720417),(253,1085473625417654417),(255,94911671369464737698267180),(260,9150670554526052122792),(266,126454440779806),(269,623997044287575754777094971572),(279,9150693078025170075863),(282,76473708738657975461699763),(283,9187564038827596390553),(284,160949132097927575430135726094),(299,1004406083547447435),(300,122059549434001),(302,9187586551327369896089),(303,1080969473349263407),(305,1842034374364004401),(307,4612231016111217016920),(323,113643491624268673533354039),(327,8855504605810728960144),(328,999918428516565134),(342,7896044216647773003834),(349,9298158929927587946665),(356,619026846056127575136335683754),(358,9113538351959217987754),(372,11806208973589042167833),(393,1116998273120706712),(405,9334921798841600958624),(406,56826413423925238221193367),(417,1826902),(429,864795044787683505),(430,138551351550138),(431,9187564022332975931565),(436,11806479192865622130736),(449,222656742391880),(455,609136019426052494796699058344),(457,1085489569477017735),(458,67103352950426848959135897),(466,1040433780853498025),(468,139104597450940),(469,132506990485703),(472,626472924070831977511016300697),(475,435805674616520401644369838214),(478,1049431081818857606),(485,9187519002829309534377),(486,916113110199267430372710121512),(487,139104396001450),(496,1085473625350676640),(498,9076811512392449613974),(513,1121528813870252205),(520,14228791441),(526,5050929130654861346010974811177128),(529,1085494517279621265),(540,9187586561772730384537),(541,27381252195),(545,8191264204714092413062),(551,2398346971400487747601),(562,9113587888804125139090),(563,1130522268155568263),(586,136355549855864),(587,1121528813870325913),(591,792356585258722879859044245536),(592,9335169526510806311126),(594,1117015867454570648),(596,123709823656081),(600,240186664156269352916145717279),(602,1418702610219368508),(607,16913268957),(608,12987016787981636993041),(617,11437508292489815449622),(621,309521583406471136706843377689),(641,74660061741312600339505294),(647,74357461319984127709397126),(651,41709518412509635030875410713562824848),(653,36573880323514957748928556),(654,132506990280849),(655,1621353595046060072),(690,9335178537559492624589),(692,13624295558),(702,931027628072796158036596424736),(704,9187586561222571794598),(713,1085495068377850032),(715,1666456665086435410),(717,1666400589724663858),(722,96218006151322),(749,75264229494205337832972438),(766,869293696008650897),(778,616568194535689516738900566168),(779,8486502190684971319430),(780,117659958239255),(781,222652312666118),(782,1842004685268148230),(783,224853617901608),(784,67102245961128243788775583),(785,4612231007314519719968),(786,3514655),(787,3547451),(788,1445687919737495574),(789,1135030262003892257),(790,1139516821147631786),(791,83569393999959),(792,3514649),(793,3547417),(794,9187564039927511089312),(795,3383583),(798,75264524642109965081100456),(799,999901932352168075),(800,3547423),(801,1918668573440794230794),(802,9076883581533171556518),(803,3350823),(804,8228094636420488282251),(806,136355079839911),(807,131956428505135),(809,3383599),(810,9334894775044209442970),(811,37781330205429911982964758),(813,3449143),(815,3547447),(816,3383611),(817,3416379),(820,1080947479962574881),(821,8523265060698026549423),(826,3547457),(827,3210003717241516056601),(828,3099395317538511470598),(829,1013428677173059743),(830,224306009833544),(831,3383639),(832,75264524470952838343073969),(833,3449175),(834,3514711),(836,109412615340170),(840,3514721),(841,1441187618846343200),(843,1085489020191482032),(846,127008022642771),(847,3383667),(848,3416435),(851,139103724880055),(852,1121502422705299632),(854,10551929453568162258958),(855,1040453573673074823),(856,36573843362462369216593952),(858,596758433233301074223644999712),(860,309517654212968340240143351840),(861,13872496542762007986201),(865,1711436585998450748),(868,14832836817),(869,792356585517148477107862888480),(872,896295497529737232),(881,1116992773347090489),(884,963870386016215063),(891,9187586555726221779128),(895,7896026205551489368087),(902,122059348320398),(904,16108011694),(905,869298093920878737),(906,5821668117791996939387748397580320),(909,1008885483583037465),(931,1117015867252736089),(932,87971601784967),(933,16108011567),(934,9076901567341157327014),(935,41875732796355202626361029716348354728),(949,5111761500860577536288915983106080),(951,2629919),(952,9150621011629736509529),(953,1292568831210160160),(954,6420237140058287759494),(955,122059549188238),(956,1126002723327918234),(957,1589806406348177440),(958,1292568830941724704),(959,3449209),(960,3088705),(961,8892371097100670656681),(962,119311441690777),(963,36574286124867380446691360),(964,1121528811319910569),(965,127008492708023),(966,70426090750056705800208439),(967,2892091),(968,86871619936289),(969,134705678319831),(970,1108004270019051655),(971,127008022642830),(972,1008911880251637793),(973,102816082608270),(974,8228076619822955438215),(975,770202401591640094),(976,1013431975237787790),(977,1013406134097330321),(978,968374535870169230),(979,11437526296992653131814),(980,1085473625149415592),(981,74357129256082150528786582),(982,132505379938503),(983,2629947),(984,1013416029701955726),(985,139104396050640),(986,1139548160853295306),(987,19647258394216945615552526),(988,106115288629401),(989,37782916796576829731733536),(990,132506252411040),(991,137454457438423),(992,968361891486441614),(993,999895335282401434),(994,2892097),(995,3579082725450198769712),(996,136904097358007),(997,8892344075504450085024),(998,9335137993064527020204),(999,29319845686869884500394006),(1000,139103321989273),(1001,2580767),(1002,1085495066498539680),(1003,3099395317540793450536),(1004,139103322177696),(1005,127008023118026),(1006,139103321718937),(1007,139103322218696),(1008,9298240007366338158752),(1009,9335178522163108225184),(1010,29319845722916825407553568),(1011,87420973473926),(1012,3383607),(1013,36574286084320138514333728),(1014,2629943),(1015,1445686270402805782),(1016,968375087236792467),(1017,2810167),(1018,1292563883072208918),(1019,26599578134303431016497166),(1020,26599578080272879938953242),(1021,26296202859679909463449626),(1022,1139516820342284448),(1023,9076838516396282732694),(1024,1396148323769171990),(1025,3416445),(1026,106114953126063),(1027,96768768688287),(1028,139104731513019),(1029,8191196629828960985235),(1030,9224241334399545000109),(1031,9335178507319298637978),(1032,136904835449001),(1033,1139516821147566234),(1034,842273747444818089),(1035,129755929600175),(1036,96217939001494),(1037,1085473625686343855),(1038,1414163272303042586),(1039,16779231457),(1040,1139543211977187537),(1041,1135030815182258288),(1042,1121520015226888345),(1043,8302034744998261686431),(1044,1139543209829310624),(1045,121508115685522),(1046,67103057725954976705020038),(1047,8301989710652933456032),(1048,12483518599),(1049,123708817064096),(1050,1040432130981970062),(1051,19647110820264355939139598),(1052,121508115734677),(1053,117657945514073),(1054,74357129233564152592777363),(1055,9076798001594171072659),(1056,777520038599202472565867233302),(1057,9150670557827942449320),(1058,134702658117778),(1059,869295345141883022),(1060,7121285486199264608424),(1061,1139543212379611305),(1062,132505715417264),(1063,72543814318141199938093198),(1064,1126029660624478347),(1065,137452511010989),(1066,1135039063399211180),(1067,1080987070167130256),(1068,1116994424628682904),(1069,11806208971939372072977),(1070,37783396389389903294038048),(1071,7084382987553988771984),(1072,16174973137),(1073,1715907196183052320),(1074,37783211921949166198521888),(1075,999917328333389959),(1076,1135011022429954220),(1077,122055320805447),(1078,1126002723596443802),(1079,1112491924714332314),(1080,96768164479022),(1081,19647258443769736931311642),(1082,609134509597087682599794770070),(1083,1918659564040838266886),(1084,999887088878010503),(1085,1085495067169652879),(1086,1414215499172503607),(1087,11843201539279130345503),(1088,999913476620140679),(1089,1396148323836420118),(1090,1116976274834137143),(1091,19647258443765338347929626),(1092,137454121345163),(1093,9224407989028784881803),(1094,96718529974000387191210001),(1095,1121502422369714342),(1096,1121523315305357481),(1097,96216797241383),(1098,9150422813660022513722),(1099,102816149790862),(1100,139104395952309),(1101,7084261359569871495198),(1102,69823657265876509369032842),(1103,16712130787),(1104,16577749175),(1105,74962477717695242857513110),(1106,130303873360014),(1107,103915594293390),(1108,96218677321870),(1109,1085473625686335657),(1110,72846267097936696846835846),(1111,1085497268072218825),(1112,9224489064268377325748),(1113,1013416029702013078),(1114,132506252443864),(1115,9335178535359059861691),(1116,1116998270905163831),(1117,91819892490375),(1118,127008023068814),(1119,9076838537839309938838),(1120,121510599155912),(1121,114362766712991),(1122,8191268687422998847627),(1123,8855301946026721869968),(1124,9150670557827942711496),(1125,123709622509772),(1126,1108003719927218311),(1127,136904298930380),(1128,74357239941050192010723478),(1129,9298280544712330510548),(1130,13872514559909296537625),(1131,14832787611),(1132,623997044508981743849286828232),(1133,96218408665227),(1134,111063963394207),(1135,132506252296390),(1136,126456722620463),(1137,106115020226720),(1138,74960522106096258303393944),(1139,76171218979797142456664265),(1140,8191075032088930558091),(1141,75264709082506013191692441),(1142,8228117154419229171866),(1143,1135030816055304352),(1144,1139548160517677269),(1145,1013412731167121555),(1146,1121531563521802409),(1147,9076798001593970139286),(1148,1292586425544015904),(1149,10551929440923711389721),(1150,15235342503),(1151,9076626847213997465747),(1152,8302034753246612430993),(1153,16577749207),(1154,139104395854000),(1155,1292566082363932698),(1156,1139540462862344379),(1157,75264709082526907604025494),(1158,16926990841650492131688462),(1159,616568497505045712391198146712),(1160,76171551088737315873718442),(1161,1085497268072095913),(1162,1121528813870252208),(1163,1121530463204991160),(1164,123709622419609),(1165,132505110650929),(1166,7626978365443625745080110658355225),(1167,1126034609567867050),(1168,711652309847171095),(1169,1288061931168718870),(1170,515043509127709532471063355532),(1171,127008023134358),(1172,131956428562528),(1173,122059750596747),(1174,139104999981261),(1175,8191070525190499868814),(1176,1126002722589589565),(1177,16926990841650492131721238),(1178,114362766901263),(1179,29319698112917294823981078),(1180,1085494518957400233),(1181,869295894494970001),(1182,1121528813870047385),(1183,75264709168105747360973009),(1184,563003285641371704),(1185,8486502190685374464200),(1186,1693455172837998696),(1187,999910178085257351),(1188,1013416031648391321),(1189,1139544861982597307),(1190,1085473625686343726),(1191,74357424237336549335089320),(1192,10551929453568162258970),(1193,1040455771153162409),(1194,1108012517094187143),(1195,1121530463808970968),(1196,1035949974448898253),(1197,1035951623716372680),(1198,1080992019110232231),(1199,12987052816778924843040),(1200,36574286156395326617550880),(1201,11437373169657520209951),(1202,1697892797673570336),(1203,106114683740217),(1204,1013431976244936864),(1205,127008090284242),(1206,1121528814205984976),(1207,1126002723126591515),(1208,1004403884255756423),(1209,1121530462130938039),(1210,96218408804491),(1211,968361341395058830),(1212,9076626847213796335785),(1213,137455665471710),(1214,1425521),(1215,869296445190471852),(1216,792729753094414482),(1217,137454457438391),(1218,8191075032088662122631),(1219,931024605758134528723592339478),(1220,4381495706021261461097490666356870),(1221,710650428004830577800832614425),(1222,1013428124329910414),(1223,72542670448848202592682128),(1224,1085473625619144864),(1225,136905775513774),(1226,9335178530960275210428),(1227,1121523315305160857),(1228,968374537145204793),(1229,69823657405488097817518214),(1230,9076770979996205572249),(1231,9335178537559157080281),(1232,9076798002144061587654),(1233,16510599355),(1234,1085473625686147217),(1235,132506990485680),(1236,98967926169768),(1237,1139541008456212510),(1238,57128534202868602909147270),(1239,86871083065377),(1240,37783211944482009621430304),(1241,299610809352780439751368302624),(1242,14905428604010761609222),(1243,74962477695182193261084838),(1244,114362498277535),(1245,75564763627951440673325202),(1246,9224214310052061986962),(1247,139104395927753),(1248,118207768879242),(1249,9076626847213594861706),(1250,1013431976714248337),(1251,136345952133207),(1252,106115422855322),(1253,1085491220020125856),(1254,9335137992517187346592),(1255,74357498236005666428141736),(1256,9335178535360469369037),(1257,9076635854412245549202),(1258,74357461139831894129655943),(1259,1040433780786192519),(1260,10552186154348875866134),(1261,137455128559821),(1262,136903762043084),(1263,136904701657289),(1264,136903761952921),(1265,1121502421899804825),(1266,9298280544712330551512),(1267,9298280544712934490313),(1268,1085495068646342861),(1269,1126024165214085259),(1270,67404551261560489238732973),(1271,1139542662019735726),(1272,11806479192865622130720),(1273,11806479192865622065184),(1274,1139547610493149365),(1275,139102986395821),(1276,1139547609687875765),(1277,122058341539887),(1278,9224218816401273946282),(1279,1135044011805515977),(1280,137455665397975),(1281,9076640358011872919699),(1282,9187482970185811812533),(1283,788225053955334286),(1284,139104932913374),(1285,1121523315305275561),(1286,9335174032860353593513),(1287,7084346957107501006992),(1288,1085489569544609990),(1289,5050916748228279694518374927654944),(1290,16980558046),(1291,1445708812606111776),(1292,9335178535360200933549),(1293,1288061932712222745),(1294,1932097572362125344),(1295,9187586568370605449369),(1296,139104932995265),(1297,869297544769175725),(1298,1085491220019667089),(1299,127558852821207),(1300,999887088878043281),(1301,9335178535360133800145),(1302,8228117154968917844127),(1303,9187586552977241342133),(1304,1121523862846480534),(1305,80274080784518),(1306,9799082127),(1307,6973707030560253272199),(1308,132505111208081),(1309,9224218816399394660499),(1310,111833571243067840584908898),(1311,139104597450972),(1312,135254427492553),(1313,999913480042930315),(1314,1139516821281800360),(1315,139101174472872),(1316,123160135041225),(1317,819750800968704143),(1318,1121502422705299616),(1319,86871821664399),(1320,122059750490251),(1321,1121528813870309581),(1322,122059751006406),(1323,139104395927756),(1324,103366643605651),(1325,108862389870731),(1326,1067459226371465376),(1327,1139516820744831129),(1328,12987052816778589241376),(1329,7379494858986439647366),(1330,1040453573270691975),(1331,1108012517094252679),(1332,1108013067185610887),(1333,14564352146),(1334,1040450825363832978),(1335,16779108567),(1336,16980435159),(1337,127008090284179),(1338,9076843046385531363497),(1339,1135044010798751913),(1340,1139516820879220896),(1341,9187564043225643098295),(1342,130306356682952),(1343,999913479975583879),(1344,37783396371375504784556064),(1345,8191178615430451511443),(1346,136904701624507),(1347,16711868617),(1348,139103120842935),(1349,9335174032858675609781),(1350,134705007132872),(1351,9335174021314206367904),(1352,8892375600151817486536),(1353,842273747645841542),(1354,136904298930385),(1355,9187586561773535764649),(1356,1103488024195801248),(1357,37783396411922746716946464),(1358,138554908549300),(1359,76171514222283411609288884),(1360,137455665397943),(1361,9335178537559492362413),(1362,999887088878010513),(1363,1121523865061097655),(1364,116009685147786),(1365,9076798002144061079687),(1366,1126029662772125835),(1367,563003285641371696),(1368,131956832206944),(1369,1126002723126632602),(1370,94018647244934),(1371,1711436585126035515),(1372,1108003715900620935),(1373,1126002723126460555),(1374,9298275989428407902297),(1375,1085463728873414798),(1376,103366643802266),(1377,8892398111550401233038),(1378,8892272006913349509262),(1379,999910181239644299),(1380,132502896615566),(1381,968361341193633926),(1382,118208171532426),(1383,8486322025257252274310),(1384,8486322025255373201542),(1385,75566387031512915113230478),(1386,9335178535359059763379),(1387,896312544523829383),(1388,1121528813937500377),(1389,1085463728604979342),(1390,9076843046387410395305),(1391,9076883573835046453419),(1392,37783396371375504717447200),(1393,2398328957001978265617),(1394,1585388571379564576),(1395,102815008776326),(1396,869291496448450713),(1397,869287647553724561),(1398,9298244486775166132393),(1399,96768768655505),(1400,1049465169229701254),(1401,869295894964723857),(1402,1040428282691272873),(1403,1126003273486385299),(1404,1085497266528559277),(1405,131951998918686),(1406,118211459817607),(1407,134702389682331),(1408,83022926962826),(1409,75566054927062595481624730),(1410,9150670557827942441133),(1411,1135012671898673324),(1412,1135012671898673329),(1413,19647073926779507122053142),(1414,9298240001317547622554),(1415,968361341193699466),(1416,98416425255046),(1417,1108003717578481799),(1418,135254830047403),(1419,594281042588206540237015482510),(1420,9224214310052397531275),(1421,1040432681274695830),(1422,72846045570359781772951696),(1423,1022419382344016041),(1424,9298122867041077305433),(1425,1396148323836420134),(1426,8523395679379327803539),(1427,74962256293718160435437736),(1428,1108003720128544903),(1429,968376734960574611),(1430,1108012516490420390),(1431,127008761372838),(1432,8523413693779313803398),(1433,968380033428299918),(1434,1130521717258764434),(1435,86742825904327641916506138),(1436,9335178535359328452796),(1437,129757808771242),(1438,1085473625619234989),(1439,1040432681274704047),(1440,1117024664487215319),(1441,96718677547955175890878481),(1442,100615985488010),(1443,963870386017198219),(1444,4868350291512084561398569765175440),(1445,87421443301514),(1446,127007552954503),(1447,68010268685087100091564192),(1448,9335174021314206441632),(1449,16912425077),(1450,9187586566722411757744),(1451,1049465171377447046),(1452,9076649366861603332262),(1453,1035947225669755014),(1454,16980558049),(1455,136905372827849),(1456,137454121754794),(1457,12617969311018801094687),(1458,106114214731921),(1459,1585335794821431328),(1460,1126032413161791658),(1461,26296202859679909463449614),(1462,76170628670472686065549516),(1463,8191142586633432539271),(1464,55617118610871343442477204),(1465,87971601760391),(1466,9224218816400468467851),(1467,9224218816400871252138),(1468,139104865444013),(1469,9335178537559156818100),(1470,137454793048234),(1471,842260551895761030),(1472,122060220620983),(1473,1080985968910459054),(1474,1126002723596443818),(1475,101716571013289),(1476,999886538719502471),(1477,76473782304935348033396906),(1478,130304208887976),(1479,96218878623886),(1480,9335169526511208620205),(1481,139103388950701),(1482,9224214306203972616334),(1483,8264857502583775559738),(1484,136349643186265),(1485,74355800919350063341387911),(1486,139104396050608),(1487,8191322738864864575623),(1488,968374537145409671),(1489,626473226892798891250318835900),(1490,16912228445),(1491,842269349196734606),(1492,1126024165214085295),(1493,7121294495598213718186),(1494,16913244361),(1495,16913268829),(1496,127005405601927),(1497,123709286916241),(1498,96768768532615),(1499,1884273),(1500,8228076619823022727334),(1501,132503232192687),(1502,1121528814205984944),(1503,1126032413161808045),(1504,75264709168105197135134887),(1505,623997044508981743847139082407),(1506,1085497268139139241),(1507,1966127),(1508,1067480117562171565),(1509,132503232192657),(1510,1139516821147680944),(1511,1139547610761617589),(1512,343045836792523128565355741624718003740769),(1513,9335174003719671251113),(1514,139104597409980),(1515,1117024664621359272),(1516,9187586561224450891945),(1517,10604470407),(1518,123708615549073),(1520,9150548933144977547322),(1521,1117024664621293736),(1522,1121523865061171383),(1523,1117015863091470423),(1524,70428415436174596618125454),(1525,1139516820946280621),(1526,96768768655499),(1527,16443400338),(1528,102266662445207),(1529,9076635854963142459558),(1530,74962292998031483535220909),(1531,8892344075503443116185),(1532,132504104632497),(1533,9187577554575287656620),(1534,136902151184556),(1535,9261116806499120087206),(1536,128104850071694),(1537,576949579732933284546512797830),(1538,1121520015226929305),(1539,8302034750498034778272),(1540,1008925627905581208),(1541,8191106557836413485191),(1542,1049437680969285774),(1543,128106460790951),(1544,1139516820879220912),(1545,9334921796642242134184),(1546,869298094457921712),(1547,7121289989798959087784),(1548,9187577550725185020087),(1549,9076626847213997514899),(1550,1130515118712807566),(1551,106115288719532),(1552,869295344202276911),(1553,123158255820847),(1554,9076838540037863030927),(1555,74962293209700666021634215),(1556,614086269754220192650973413528),(1557,75264635363083714307678375),(1558,75264635363083714307678358),(1559,792729752087707787),(1560,83568722436119),(1561,100616052662407),(1562,8191178615430451511449),(1564,86871620321313),(1565,1080950779503976473),(1566,74355727132373769107161226),(1567,9187586561771723751605),(1568,56221839838157080735432850),(1569,96217066496134),(1570,11745247375),(1571,8302034746649475285145),(1573,9298285045013019984042),(1574,6789226075725204021383),(1575,74355800919345116143042695),(1576,1035949974448357515),(1577,594278926709731764407953981584),(1578,103366643810479),(1580,86871821705354),(1581,96768768712870),(1582,9150593986187239162008),(1583,1085482419967213720),(1584,7674638264414590042248),(1585,106115557187752),(1586,9224457534122512220303),(1590,1139543211641413819),(1591,968375087236792473),(1592,1085495068780265643),(1593,9335169523759611076788),(1595,118209782145162),(1597,842273747646120104),(1598,869297544769167533),(1599,138554908500148),(1600,1135039055613829232),(1601,869298094524981417),(1602,1121502422705234089),(1603,9224286370945775779998),(1605,137454121468043),(1606,1022417732472488078),(1607,7121285486199533084817),(1608,124806852108455),(1609,1139544861982556347),(1610,65591568229887283272237190),(1611,129757540212906),(1612,4868332960351460734054182654509200),(1613,9224218816401475289258),(1615,1107986675684991111),(1617,75263934283211826116313222),(1619,824254950485901447),(1620,76171514222290559441502388),(1621,9298285045013020025002),(1622,8523400165938068603055),(1623,1040432681274720431),(1624,1040449724979749003),(1625,7121285486749288890539),(1626,1126032413161906349),(1628,1040437628540108969),(1630,1040437629345456297),(1631,1121498024323219628),(1632,136901614297260),(1634,6369444191570174142607773384761394),(1635,1884207),(1636,83572548182049),(1637,7896044219949998620695),(1639,132506721845393),(1640,11437373169657520111647),(1641,968358042658816138),(1643,123160135106763),(1644,1103504516803125429),(1645,9187586566722344911032),(1646,19647110815760756311769105),(1647,9261387045016817623193),(1648,1085463728873529489),(1649,869298093786661009),(1651,792729753027199111),(1652,10551749296938616569873),(1653,1013416029702013070),(1654,1824026575072108616),(1655,1837537373954220104),(1656,9076626847212990832775),(1657,9076838516946373910663),(1658,10847144907794660253719),(1659,1139514622124327080),(1661,1040453573673099399),(1662,8191142586633432547473),(1663,96768768458891),(1664,9076635854963142344851),(1665,96768768688267),(1667,1121530463808970936),(1668,9187586568371209437337),(1669,137455128387754),(1671,1414163272303001631),(1672,123709554950289),(1673,4888617825280942901733359482241056),(1674,85222285721734),(1675,1085491219751231641),(1676,1121528813869965457),(1677,96768768655375),(1678,101716906573991),(1680,123709622460569),(1681,139104395796656),(1682,19647258443769187041280026),(1683,1139543209292456105),(1684,1139540462124204220),(1685,1139547061005811892),(1686,1085489020795486384),(1687,132506721984657),(1688,1121502422705283232),(1690,9187491980683266064544),(1691,1139547611366039761),(1693,1013431976714698841),(1694,132506722246832),(1695,9335065933273479315616),(1696,1126029662772125869),(1697,137452510912685),(1698,623997044508981743847139074215),(1699,1139548160517415093),(1700,139104396034218),(1701,833266548458487961),(1702,101717107900569),(1703,824242854582894726),(1704,1085497268072161425),(1705,74355800923858063028773033),(1706,1107989424464371878),(1707,139104932839607),(1710,11806461178467179749408),(1712,102816149520430),(1713,8228076619823022727303),(1715,96218677297287),(1717,76171550872552437655683226),(1719,1121528812326486185),(1721,1826846),(1724,1040432130646196270),(1726,12550758446),(1727,1966254),(1728,9335174020214291865753),(1730,96768433111086),(1731,11806208971389213605905),(1732,1126003273486450861),(1733,70427898814747242390536340),(1734,596758430023418982762189094944),(1735,96218677321867),(1736,138553901154351),(1741,126458870366255),(1743,79169199677487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2521676,get4 s2521676 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2521676 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1cae39584790e5d 0x1d443b58479011d 0x9ac424849502c2 0x2f44558408f86f6) (w 0x23c1bb8c5505ee 0x125401a870f0576 0x327c0f18c42811f 0x93413583770366)) (q (w 0x1dae4db8547106a 0x23c2df81cb0c26 0x23e15d80350e1e 0x3ea424cbb70ea9) (w 0xb5464f89b7815e 0x20d412683771636 0x184c0e58b270a8e 0x65442485bf0e1e))) (q (q (w 0xaec01a808f0336 0x184c6aa8bfe811f 0x1c3a15dc5bf0396 0xdcc1ba8849167e) (w 0x682047c035011e 0xbbc1044bd180e6 0x22ac387881b04f2 0x163a104c035011e)) (q (w 0x6cc1108547184a 0x9e4177824d04a2 0x260c387881b0396 0xd445582090b7e) (w 0x20546314209811e 0xdd401a870f0443 0x150c45648158412 0x1c3c40380350e1e)))) (q (q (q (w 0xd43878c4d006a 0x309625b85f497bf 0x30de12785430c2d 0x2bbc0e481a100e6) (w 0xd8401d8bdf0342 0x1c3c1ba88430456 0xdcc40a81d3006a 0x1c3c15d808f0412)) (q (w 0x2bbe1048373006a 0x2fb41698a371a9d 0xe1c2184a3784a2 0x4d42c880b90a6a) (w 0x36c306855507d2 0x1e400484ef11fe 0x28dc0e48c370492 0x210c1158361056e))) (q (q (w 0x8ac1b0803b0576 0x2bbc0c681d31086 0xdd440a870f0576 0x23c01a820906e6) (w 0x80416689a28173 0x22ac40d8c150366 0x4d613c822104f2 0x14d41c3884d11cd)) (q (w 0xb3662f85910443 0x8241b982bb03a6 0x6543878279026a 0xd404780b90336) (w 0x19ac177837c811f 0x2e613582710366 0x26bc36a81650e05 0x1c3c05c8848826b))))) (q (q (q (q (w 0x31420e9c08f006a 0x15b43aa420980f2 0x184c2a3824c8577 0x21242df8b270396) (w 0x1c3c0e9838105ea 0x6ca0e9c08f006a 0x1c3c13c837391c6 0x2fd438743e187c2)) (q (w 0x74c1f0827f06fe 0x1bc2047c035011e 0x2e0404741d39876 0x93c0fe831a8863) (w 0x2cec12283fa902b 0x1ccc2b6873091cf 0x28de0d78d52935f 0x2122577c26b06f5))) (q (q (w 0xbd41d24bdf8f16 0x72c3b587be97eb 0x2fd404785c112fa 0x1dae3aa884917be) (w 0x31da5efc3411a1d 0x26b43f885691962 0x2d641b081cf0556 0xe041118b831692)) (q (w 0x212404785c106fa 0x275c4cd4b498ed6 0x2ecc46588749337 0xb3c46848758836) (w 0x17041cc85151066 0xb3c4778536859f 0x1c3c04c856f0eba 0x21240478b4905ea)))) (q (q (q (w 0x87c43442cf8ed6 0xe041bf824d064e 0xb3c0e587bf0172 0x2e6424808f0ed6) (w 0xb3e17b848b0729 0x1c3a17bccc70e1d 0x308c38743279842 0x104c28b88de872b)) (q (w 0xe540ce85178732 0x260c04785c1064e 0x266a193c0b905ee 0x8b4434476b9702) (w 0x10941c089250b1e 0x145c4d282890846 0x17045c08395059e 0xc9c3b587831306))) (q (q (w 0x8b605c808f05ee 0x9e40408541049d 0x2f42167c5c10c26 0x93c01d82ef18de) (w 0x184c2af85410366 0x2bb442182cf0b82 0x23c116843104f2 0x66c16643278172)) (q (w 0x2bb442182cf064e 0x23c05c822d04f2 0xbd451b42cd8862 0xb3452e83e0859f) (w 0x170421882cf1086 0x8b413c8231011e 0x151c59742cd8172 0x72c12685c10c26)))))) (q (q (q (q (q (w 0x2e41168279059a 0x2e4460b408f811e 0x253a05cc8ab04f2 0x1540d9422d92f2) (w 0xb36395873480ab 0x1c02193c2710701 0x2a2401a4423824a 0x319201ac08f0e1e)) (q (w 0x6fc4238bff0ab6 0x6cc05c84ef05ea 0xd413c8b911822 0x338a01ac08f1092) (w 0x1a9c01a40b986b2 0x5cc2604035811e 0xb54121832e811f 0x19467f417398f6))) (q (q (w 0x22406986fc8863 0x6160c286ce81a7 0x145e39e856d0e7d 0x1506277820d1619) (w 0x17ac1068cab1301 0x2bda2a0c4ef0a82 0x8342a78c4b0456 0x1bba2a0c5410bd6)) (q (w 0x89c42a472b8ada 0x1e41278b3b07f6 0x202a3b5c20f078a 0x1bc49747838316) (w 0xb6c05b89d2908f 0xccc1aa865491a3 0x81432a49258bd2 0x5a437e4655924a)))) (q (q (q (w 0xcc2497cae7124b 0x19c52849799526 0x6160c286e69337 0x29760b08c3511d2) (w 0x574070817b0dcd 0x11aa544c04702c2 0x11cc23c87450b82 0x83414f8334961b)) (q (w 0x19d43bf857c9693 0x1ac22bec6950d1e 0x15f426c857f0af6 0x24922bec2dd0af7) (w 0x5d438246b18302 0x179c2aa49258e7a 0x2e460c0873c9707 0xe2a40ac6271029))) (q (q (w 0x170441f87851482 0x2fd62778c8a97a3 0x1c3a5ffc0750f49 0x17ac4454c178ae2) (w 0x144521488b89de 0x222e5c0888a9487 0x224d6c86d1359 0xb4a5a4c5eb1692)) (q (w 0x2d2417b4c2181b6 0x2b0c2a8488b9116 0x83c1e2807907f6 0xf3c10f8aa29587) (w 0x942611c5e70f9a 0x30ee13a81bf18ca 0x179c2ad88990366 0x13cc16e8a3c9893))))) (q (q (q (q (w 0x1a7c3bf85c70b96 0x22279c68b0d1e 0x1c3c51ec4ef1586 0x932626c849198e) (w 0x319e13a8c57837e 0x26c2634c55f1609 0x1d642d0833f175e 0x11e4396873909a2)) (q (w 0xcdc5bd4c6b8e8a 0x2dee14a829b062e 0xbb437582f11841 0x210c12a824306de) (w 0x189c5bd8c3b0366 0x7f426a86950cea 0x179c2ad83cf095a 0x31346348c6b1892))) (q (q (w 0x1d1423c8cc70e1e 0x1cb401a87391092 0x2122445c4ef1116 0x13cc5b34a3d947a) (w 0x13ce3ac85a101de 0x2f443d6855d1191 0x2e642378a41107e 0x3bc50a84f308e6)) (q (w 0x222c2e082f7147a 0x1f32279c7531092 0x2b52445c3cf043e 0xa8e1518a3d855e) (w 0x1d0a520c86107ed 0x30943ac4ad5896e 0x153c57b8557066e 0x200c663870f041a)))) (q (q (q (w 0x245d284d50d1a 0x1a3627785eb1112 0x2e0434684790e89 0x11e454d468d89e6) (w 0x212456182f696f7 0x30dc6134ac389de 0x146a124c2490486 0x27cc18d85c7042e)) (q (w 0x1af433a86270efe 0x153c2ab85f10d82 0xb4c16b860d0492 0xb7417584b3095e) (w 0x168419f87eb1362 0x1ce43a987590e5a 0x13bc08f8cc70e1e 0x2405680b31092))) (q (q (w 0x13cc01a868d1586 0xcfc4cc87ea8493 0x1ce43ac872d0b42 0x2405980ad0492) (w 0x2b0c34684f3006a 0x2c3405a80088493 0x13cc56182491a2a 0xbae1a08a9a8493)) (q (w 0x156c1e783251745 0x212426885e909de 0xb4a18dc24909e6 0x210c12181b31a8e) (w 0x2405980ad1876 0xf3c6118889160a 0x13bc27985e70ab6 0x92618d88490492))))))) (q (q (q (q (q (q (w 0x6260c481870d89 0x58452e80e111d2 0x58454181590012 0x13ce0c0892e8637) (w 0x2382346c1811511 0x1c3c01a82490302 0x23a620b899a8fd7 0x92418d80350d61)) (q (w 0x5fc367431b806a 0x574037892f8302 0x5843468009015a 0x266661780088d1b) (w 0x1eb408880730139 0x1fc4238846b107e 0xe82088c27b0b82 0x105c1fe809d0062))) (q (q (w 0x9ec069816100e6 0x2afa018c4d10f32 0x44401847ad80e6 0x266405980ad016a) (w 0x1a34069879904f6 0x58426880350636 0xc642487eb0492 0x10cc46641118eae)) (q (w 0x82124cb29000a 0x1dc5284021800a 0x10ce53980088637 0x17c21d2c9530749) (w 0xf04465468d90c6 0x23242ae88ca8fd7 0x22d424387eb0fb6 0x254e2de8a1490c7)))) (q (q (q (w 0x1b1237fc9210dfd 0x3cc4c2492182fa 0x1b640c186f0930b 0x21761a5885c9333) (w 0x25c04e822500ad 0x26c646587d89337 0x21a2528c60d13f9 0x21661c0837f10b2)) (q (w 0x25da434c0230a25 0x225a4bbc0f300fa 0x29762f5820d1956 0x1c62490c1791241) (w 0x1c6c38148b99172 0x1c020f6c1ed0dda 0x58c37e471b82ce 0x60c36a4a738dce))) (q (q (w 0x1a5a0c4c1890dda 0xf74464469787b2 0x14b40d94a8387b2 0x2b0e10f86209513) (w 0x27e1ec83df013d 0x13a2193c307064d 0x1c0a1ecc4210332 0xf7e358873b02ce)) (q (w 0x2922358c7f5028d 0x61439d47f5870a 0x1b8c1b741858312 0x59c0bc86de8313) (w 0x122c2744a4994e6 0x16060e1858094e7 0xdac12a833716ed 0x2e061078c769653))))) (q (q (q (q (w 0x2e8e210819309d1 0xdba5e8c17d0d8d 0x6043ae4b299652 0x156c4ca88c89843) (w 0x2f460b38bd0984b 0x21ca25ac4b50631 0x2c6c16d82dd052a 0x159c65448738396)) (q (w 0x30de5de8d070a42 0xb44004801d04a5 0x746534c3b853e 0x3136127870e9893) (w 0xc2454f852d152d 0x31ae51081af0a5a 0x1be2637c4c91541 0x1c3a37fc6e90dfe))) (q (q (w 0xaac1c74c7584f2 0x75a20ec41d129e 0x19dc3824c79803e 0x93a33bc6ef0e62) (w 0x138a0a1c24d0286 0xd3452c46f78dee 0x223c0e280fb0366 0xd7c3c48c7b05ae)) (q (w 0x15520e2c5bb05f2 0x821afc20d190e 0x2344f14021803a 0x634599811b131e) (w 0x236185849101c6 0x1efa4c7c5e91715 0xad418749e38bd2 0xbcc3a685e09717)))) (q (q (q (w 0x327603383fc9913 0x2aaa41ec0ef1079 0x11aa555c4cb01ee 0x7bc51b4ca18996) (w 0xbcc3a68d06994b 0xc00380fa8e9b 0x10dc0538678994f 0x10de2b38af8814f)) (q (w 0x216a33cc5a712ad 0x157c5de485b942e 0x22fe26588be942f 0x31c08180a5028d) (w 0x31e5f28034814b 0x2aee09885eb1575 0x30ba1edc3db0aa5 0x19040a54af9800e))) (q (q (w 0x32a62b08552985f 0x23ea658c3bb006d 0x56247dc47d1316 0xf04654498b831a) (w 0x7243cd4ca98bce 0x32ee6b38c42996f 0x2aca661c0310e81 0x30c0af4ab38bd6)) (q (w 0x137e26f83fc8187 0x333630783e710a5 0x8da66ac7f308b1 0xac4303423793c2) (w 0x148456c895699c7 0x287e2dd8a1e99cb 0x6ca4f5c5eb13d5 0x9146a44ac99592)))))) (q (q (q (q (q (w 0x33fe18281b299f3 0x25b44ac430d861a 0x34165af88610716 0x179430685831329) (w 0x17645ea4d0d8bc2 0x1c3a2ecc9050b0a 0x3343924d0f84a6 0x1b8c45c47258de6)) (q (w 0x159625d85649173 0x34560c98ba31a7d 0x1f7a3e5c7cb1a7d 0x347e27185fb115e) (w 0x24fa506c5b71419 0x34ce30586070c1a 0x16a443084030365 0x19e64ab8679141a))) (q (q (w 0x3522506ca890f65 0x156c2c78a0d043a 0x34e62b88730941b 0x16a42f082b10bb1) (w 0x248a2ecc7b3141a 0x29243968125120e 0x20c440c87010dfe 0xff45ab80250036)) (q (w 0x6cc5e7888b048a 0xe2c1e7844d03fa 0x18141e98337086e 0x17542c289430c06) (w 0x1834295852d0b9e 0x16e4482889f0b76 0x19e43d985d90c22 0x265466681b28b9f)))) (q (q (q (w 0x23d42f0893f1a8e 0x183c30888610b4e 0x87c1e745d5881e 0x176633c84ef0366) (w 0x6cc20785671a51 0x2e722ecc5cf0bb2 0x21842d385e503de 0x17662e785d90a5a)) (q (w 0x1f3c47ac1250e59 0x50437f8a0d8ea2 0x222c1288af10046 0x16e42c4858318ca) (w 0x694277860d0b76 0xac41a985e10bca 0x105c20987990802 0x1cb20a0c7010b52))) (q (q (w 0x21bc49f4b579246 0x1f3c08f8b57179e 0x135c34a86410b52 0x16e43d547cf8802) (w 0x1d423d5c0c50dfe 0xc1417987ab0f9e 0x5046998d0d087e 0x17642d4870110c2)) (q (w 0x105c2098799081e 0x5062e786790baa 0x12b42eacd37147d 0x17920a0c5cf0282) (w 0x22ea2ecc52d178a 0x31941288af11062 0x18042c484ef1116 0x6cc15883530bca))))) (q (q (q (q (w 0x17fc2ec84cf1542 0x87c6a445d98c02 0x156c4ca45d98bb2 0x175420785d90bff) (w 0x1462745d58bce 0x173c2ea81408bb3 0x5b458541418cf2 0x2e142f045cf8192)) (q (w 0x19e62648d148bab 0x2ca23d5c1bf1771 0x80c50347cf841a 0x24fe17a8c8290df) (w 0x183c49f817306f5 0xd340b9cc7d0c22 0x2ddc5d58380940f 0xba585c20d04f2))) (q (q (w 0x1df40a44b29898e 0x2eae29285908efb 0xa325e2c2b1187d 0x2dda146c1af0362) (w 0x2dde100834f04d6 0x178a5e7c02f0945 0xba2eec5dd1716 0x89c62a4b8b8336)) (q (w 0x31e41264c3f8456 0x63c3ee4c4f849e 0x31e605b82a098cb 0x4da1ecc49b07b1) (w 0x169e27186070b4e 0x13ba303c1cd1acd 0xfcc2aa4c83997a 0x32ee65d8252999b)))) (q (q (q (w 0x17a41a9891f1925 0x345610683ce9a1b 0x34a63ef85231a79 0x193632683eb0b21) (w 0x336a699c2e70f0d 0x326a54ecd07153a 0x16b44a54d378a7a 0x1c426783fc9a93)) (q (w 0x17a42ad8d469a9f 0x3566180881a9aa7 0x1844464853b1285 0x19f24a1c903113e) (w 0x247223ac47508ee 0x26a223bc66d0d56 0xdfc1be86ab83de 0x16246008be2923b))) (q (q (w 0x1834308897b0a26 0x1c8c2b687209ab7 0x2b3c28682529abf 0x9d4673450d8102) (w 0x359669684e699cf 0x2c10c82a710ed 0xdbc052810303be 0x205a005c14b020a)) (q (w 0xeb446040a58ab6 0xca081c3fb07fa 0x7a40458017021a 0x178c1df851507fa) (w 0x1264293839109d2 0x1ffa019c4c70b6e 0x59c349408b8b7e 0x2e005836a820b)))))))) (q (q (q (q (q (q (q (w 0x2fb412980650525 0x94c0238c3a80cb 0x2a7c553410d85a2 0x86638d873883bf) (w 0x105403981031a21 0x131c20a84e7098e 0x116430c8700854f 0x1cd41728728877f)) (q (w 0x131c24d8b4e8e37 0x15423ffcd11082a 0x27a4109881789fa 0x21de3878bc70502) (w 0x6ac27e89e9178d 0x1ffc4ac8a5510ee 0x122c20a896907b2 0x2714688891907ba))) (q (q (w 0xa9c3878067098e 0x1ffc20a84c707f6 0x226044873a80cf 0x336a0d5cab30e1d) (w 0x8444dd42a78b6e 0x16ec01a43dd9576 0x6b42b3884289fb 0x293408e83808fff)) (q (w 0x1f4c5ef411d85f2 0x21de14b8a1b0fa7 0x281a4ddc27515e9 0xd3c1644a0785de) (w 0x183c63e826b0402 0x11643f988828593 0x2f7c092814c8fe7 0x53652b8140824b)))) (q (q (q (w 0x133c495804d17d1 0x1e941044a1b8102 0x133c17989c31436 0x109a3d2c1af0102) (w 0xee429943b38766 0x183410d85df035e 0x2a7e2ae8d049437 0x2ace1e2820f0aa9)) (q (w 0x1eca51dc0ad1475 0x22fa55dc90503e6 0x79c3cd48bf8b7a 0x153a5efc20d049e) (w 0x2cc5274be9913e 0x293e1088b748167 0xfe25bac4451671 0x1b246964bed8a86))) (q (q (w 0x77e2dd81de9877 0x6fc0ef81f30499 0x342407d4cdb8366 0x322c5884d058912) (w 0x13bc1bd831f0646 0xb2c00e8a0b03e6 0x14c3a8432397ca 0x30145f2c70f1417)) (q (w 0x31fc3a7896b01f6 0x323c04180471026 0x31f41a78b3d043a 0x25cc19181b31446) (w 0x16ec00e8299053e 0x11c4e443238596 0x288c63e8c8f0106 0xb2c00e82990366))))) (q (q (q (q (w 0xec464a85148e9f 0x6b42dd8a770a52 0xec43c487108763 0xb4400e83230e9e) (w 0xc7c66d4323853e 0xc8c1388c85179a 0xb2c14c874f035a 0xe1c1dc813e8647)) (q (w 0xa642dd81df0a66 0x327c168879a827f 0xec616585bb1526 0x32623a7ca210e21) (w 0x5b404447899442 0x22606986ed0e06 0x7144ed814d0ecd 0x183c07287110ae2))) (q (q (w 0x3dc07884ef0762 0x32d40d940d39526 0x17b40ef87111022 0xec4307829901a6) (w 0xec438784ef0596 0x7162908d7e81a7 0x16ec1d880d30a2a 0x1f24549802505a2)) (q (w 0x2014659824a81a7 0x1161eb80448763 0xf6a59ecb510fb1 0x295c15343db87a2) (w 0x156c2a984ef0786 0x34c2f48211079e 0x17ac5b443c38596 0x13bc0d9820516a3)))) (q (q (q (w 0xf0c0ef8a9d0a5a 0x34c16585bb0532 0xff4270884e840b 0x154c42988548787) (w 0x133c18d83c51412 0x17ac52782110e22 0x34c10282d112ea 0x92c0f9813e8423)) (q (w 0xa640ef8079106a 0x82c10282d10596 0x2fbc2f0420b81a6 0x124c067424b94d6) (w 0x138668285e0819f 0x6ca296c4c71679 0xc8c1d8834f1022 0xb2c0ef82d10422))) (q (q (w 0xf1445e484f8532 0x3ec5c589a2949f 0xdec0f9813f149e 0xc0ef811d109e) (w 0x84419183b1040a 0xb2c16880d30b76 0x202208ec29f0532 0xdf42dd81a11716)) (q (w 0x2a1c3ef413f86a2 0x328c41285a701f6 0x2f34647813f098e 0xec408e85e906a2) (w 0xb4414c829f0646 0xb2c10880d30006 0xebc02084de823b 0x138c2fd87df0a5e)))))) (q (q (q (q (q (w 0x2cf42f181370dee 0x131c2708ca3019e 0x3ea020c5bb0006 0x1924067c02f0996) (w 0x47402086130006 0x84414c82cb040a 0x16ec14f82d101a6 0x117c1d0413f8bd2)) (q (w 0x363c06787c88647 0x4fc18f83210caa 0x84408e80410006 0xa6416580d3040a) (w 0x131c0674041853e 0x844020820b0f92 0x10614f80d30006 0x682067c15111d9))) (q (q (w 0xb245f240d3991e 0x4fe17c8b78823b 0x89c647878918e5 0x6b414c813f1446) (w 0x4fe164802f069e 0x2de417c80cf1499 0x33e1a7811d027e 0xbc1be80d306f5)) (q (w 0x6cc49f8a2d05ea 0x34e067829906a2 0x34c08ec0530c9d 0x4fc0b9870e827f) (w 0x4fc45581b2827f 0x282a09fc0cf0532 0x318a0b9c70f01a6 0x5ce18f817318ce)))) (q (q (q (w 0xa640d9827118ad 0x81408e870e840b 0x33c09f831f02e6 0x83464b40d381a6) (w 0xa644bf80d2823b 0x6fc0d940cf819e 0x2209fca0701a7 0x184416b825714b2)) (q (w 0x366a0b9c0cf12e2 0x6cc0e3870f00a6 0x4fc0b98351069a 0x184416a860f101a) (w 0x183c6c44053819e 0x14c0678c1f069e 0x32b41218b7c80a7 0x351c60882af05aa))) (q (q (w 0x22c430786050c22 0x2ee2067c60f0c0a 0x6cc13881bf05ea 0x33e067835906ae) (w 0xd641ab82cf0365 0x3940d0413f8c22 0xb640aa8c1104ee 0x5ce177861114f2)) (q (w 0x5cc004807911b5 0x5ce177861103c6 0x2460d88ff0341 0x183c5fa42058c22) (w 0x72412182050396 0xbbc608827702e6 0x4fc49f81b314f2 0x33e067856300a6))))) (q (q (q (q (w 0x316a09fc611059d 0x1d520b9c26b0396 0x5cc3a9856d18d2 0xfbc2c78bc282e7) (w 0x229c11581b10c22 0x9340e582f917d6 0x5cc13586a9043e 0x42c0aa8c5e82e7)) (q (w 0x25cc1f082790b1e 0x5cc11886111782 0x82e0e588da840b 0x13bc06782431895) (w 0xabc1558c2d182a 0xb6416b8b1b0076 0xbbc0b986110c1e 0x84613c8848819f))) (q (q (w 0x248c31b868b16cd 0x1d143ac84791ae6 0x14c3ab81610e5a 0x3141088c110ea2) (w 0x160c6304257819e 0x15c3088bc1040a 0x128c0d08ca70712 0x25cc295810b1962)) (q (w 0x5cc12b8bc51782 0x358c0678155035e 0xdec15c86111aaa 0x2a6a102c2ef0422) (w 0x25cc3ab87591732 0x81422e80e9174a 0x30441bd83370572 0x33c17787510422)))) (q (q (q (w 0x1e4105420582c2 0x18440f1879d0012 0x68417782050396 0x5541028b3f04ee) (w 0x842067c2ef019e 0x33c1c0837d0cd6 0x4fc0d940cf85de 0x33e067817300a6)) (q (w 0x4fe0b0827d0701 0xe020aac0cf0729 0x78e0ce817384ee 0x11ec102c0cd08b1) (w 0x1f0c056815c8423 0x250a12bc081099e 0xf042048a410a0e 0xa7e1c2838913b6))) (q (q (w 0xb2609b8a7f12b5 0x822165c1c71405 0x133c07a8b450416 0x111c14842098102) (w 0xa4a105c5df16b6 0x82c06342cf8b0e 0x270c00180810f4a 0x133c01a85bb05f2)) (q (w 0x42c64a83c28417 0x23645438c0285eb 0x91c13b82f5018e 0xc8601a80230396) (w 0x33e40f80cf0c25 0x321a1cac61109f9 0x35121d8c3510bd2 0x6fc15781b317d6))))))) (q (q (q (q (q (q (w 0xb6416b8c2d1636 0xf8601a82f9072a 0x30ac2fb82b90435 0xbe459f837b16b2) (w 0x11761ca80cf006a 0xa42105c0f50415 0x31e60180c716b6 0x82c06387f10641)) (q (w 0x86c15c85ab149a 0x72c6158243048e 0xbe41ca802305a2 0x65462940c7806a) (w 0xe6400482f51486 0x42c12983c3004a 0x82c00e8c428417 0xabc2ef8a1b0772))) (q (q (w 0x2fcc0578a4d1912 0xbe4063888f16b2 0x9dc1ca80cf006a 0xe542f380ce818f) (w 0x31e1f0845d018e 0x33e1ff83d107f9 0xa42105c7d31245 0x13842498c9f004a)) (q (w 0xbe41ca884512e6 0x2a9217ac0af006a 0x31c6bf43218322 0x54c19183fc818f) (w 0x35541be43c38bb2 0x1ea41c042ef85de 0xbd46cd42ef85de 0x355435485890786)))) (q (q (q (w 0x177c29582ef17e2 0x2bc4228d0712e6 0x26417c888f05b2 0x2fa04cc0c7006a) (w 0xa6c1578a311a0e 0x20b205fc2f905a2 0x2418d80fb08be 0xfea168c8610216)) (q (w 0x1c07580830a7e 0x16ac430896d05a2 0x8b40118a7b1a0e 0x184c14480bf05ae) (w 0x341c4a740bf85f2 0x2fc35482ab0572 0x48c20e40bf85f2 0x1ea417c86a90366))) (q (q (w 0x29343408380845b 0xd417c822d017e 0xe54063870f0132 0xe5463580348133) (w 0x2660638099017f 0x1f6427389bf0fbd 0xbe401a422d8826 0xb465f58c128557)) (q (w 0x317c0d0807307f9 0x1e944b9810b0646 0xae40e482d70a56 0x206c6aa803b178a) (w 0x9e41558b3f0702 0x2cea01ac035072a 0x229c115858f07d2 0x206c01a81b3043e))))) (q (q (q (q (w 0x2fc13c82ab167e 0xee2ad8aec806b 0x34f42ae8c190441 0x6cc15c84130b1e) (w 0x163c115803b05a2 0x206c59f80350826 0x31c04c82790556 0xd42638154806b)) (q (w 0xee1ca89a2806b 0x2572029c03500a6 0x131c01d40998a0a 0xb6201ac03500a6) (w 0x6c44c7403b8082 0x14e3bf82868083 0xee2dd803b05a9 0x2f6205fc07d02bd))) (q (q (w 0x28ec0af40c78b6e 0x55664e882c8217 0x886141830706f1 0x2f4437e81650d9d) (w 0xaae1c489e8850f 0x2aaa15cc5b70b01 0x17a445b42d18b82 0x506510814085df)) (q (w 0x2ea2019c40d0065 0x81c5a842f58bd6 0x8860cb822085f3 0x2e8a191c2f111fd) (w 0x133c05d43798992 0xe562e0883c8177 0x322205fc4cf017d 0x131c26f43c38b76)))) (q (q (q (w 0xf862dd874c87a3 0x472033c19900cd 0x16ec528440d987e 0x8b6263822c883b) (w 0x218a0f0c30903c1 0xe1454143098826 0x137e2db8c3688bb 0x43227ec4c5180d)) (q (w 0x28840a6410d8652 0x5560018154829b 0x2c2a194c4c510e9 0x114c1df45058bd6) (w 0xf7600383dc877f 0xfea297c5eb0f9d 0x158e20a8071099e 0xc218dc4cf0635))) (q (q (w 0x6c426f40318b8a 0xa7e308829e89bf 0x17fa2c0c5e71849 0x17ac1af45a78bce) (w 0xf762f583dc86bf 0x21ca164c4c70591 0x1dcc0a445f78b7e 0x2b922fdc05b04b6)) (q (w 0x14845aa45ff8d16 0x1926403870e8c0b 0x346a32ac89b0df1 0x29f41fd466b84aa) (w 0x229c1bf46818e1a 0xebc04c46a984d6 0x1bde31784d88133 0x1c363c881630dd9)))))) (q (q (q (q (q (w 0x93a3a6ca3d0365 0x32438e47739956 0xbb439a47898dd6 0x286430147a58dca) (w 0x1f0e1018c4e8f53 0x1c5a3e7c6550e11 0xb943b4471b8e36 0x27c23e9c7230e7e)) (q (w 0xd2c39b47f185ca 0xcfc35c4809867a 0x2c441078cba8d73 0x2c6c65781cb01b6) (w 0x158c5a78d10901b 0x209626788ef082a 0x138a416c4131485 0x339456c8033151a))) (q (q (w 0x148426384130556 0xc8c3ce80088067 0x1a223cec61105e2 0x1632344c79b025e) (w 0x356a41ec8070a86 0x153a121c5490486 0x161c12182530a12 0x140c46e860d107a)) (q (w 0x2a42121c0811372 0x1b52281c4450d92 0x20f6497873b02fa 0x58406f801702b9) (w 0x5841938798802f 0x213e13a8d6e908b 0x190a032c20f00c9 0xc6418b803f042e)))) (q (q (q (w 0x1b7c1768708842f 0x1eae13a87aa90c7 0x2922422c84503d9 0x1e7c12648738e26) (w 0x15b438341e983d2 0x1c0a43ac7050f3f 0x7a40d9488f8f22 0xd341a7827703c6)) (q (w 0x223c52483150462 0xdfa0f1c16110e6 0x7a613b832718c6 0x34444e283d91181) (w 0x26a1a7c4c717ba 0x2f740398ba7008a 0x78c0f483df082a 0x7a41ef806702c2))) (q (q (w 0x3442022c16103c6 0x5845e88a49093a 0x7a613c8c1683c7 0xf662dd82ff1a11) (w 0x1ef21afc35f0e1d 0xebc3d9449d8912 0x2edc3aa84130fbe 0x15c467c870e90e7)) (q (w 0x104c1fe89050ea6 0x21ce4248873098e 0x45244dc4c709c5 0xcba08dc11b0566) (w 0x11da059c3330166 0xa145d542b388fa 0x220c4b3881c88ef 0x18ec32d86390cc6))))) (q (q (q (q (w 0x1bac17187389157 0x22de05884349163 0x26f20e3c1c70075 0x1c1a46cc00517b6) (w 0x2f8c27448db82ce 0xaac46548ed97ae 0xff402584328557 0x12e2de87950fb6)) (q (w 0x23fe17f85bf19e5 0x256a497c2b519c5 0x124e24984990b6e 0x19fc3f484d308ad) (w 0x134e1c48a9e8933 0x24fe37681810dcd 0x2ad24a1cc4f005d 0x33f46708b6f01b2))) (q (q (w 0x2aec145494f908e 0x1fc387495b920a 0x7e60fc83bc92bb 0x2b1a1dec2ff19e1) (w 0x10cc1cc8967878a 0x25ce2d387b28867 0x1ce24bfcc2704a1 0x243c151498f806a)) (q (w 0x222151c03b05aa 0x270e01a81611866 0x299a4f4c07f196d 0x2d4c2cc4a038b7e) (w 0x14d41dc87bc940f 0x27ec38745318a62 0x30cc3cc49fb93d2 0x31ea505c03502c2)))) (q (q (q (w 0x286616c82db03ee 0xb743698ae31ae5 0x27ec4f4870f131e 0x1da464089609437) (w 0x31ec11a87510a4a 0x15bc50d8971063e 0xfe42008a19018a 0x282c103853d0a92)) (q (w 0x184453485190e1e 0x27a401787471406 0x73c1ce89fb098e 0x154c2c18426846b) (w 0x183c1f383b507b6 0x23ec375431f898e 0x47c6b987450eae 0x163c14582230666))) (q (q (w 0x2f1c30780350a4a 0x28621edc02f0e1e 0x160e01a82d90626 0xc7c1fc853b07b5) (w 0x263c2c1801d046a 0x131c4f4802f1416 0xe744fd861114d2 0x2f1a11aca03039e)) (q (w 0x184453482350a42 0x8d64fd89e90e1e 0x331a17cc2f90e21 0x8d64f4870f046a) (w 0x8d43878417178d 0x31ec5c282d4863f 0x1d540438a390366 0xfe430785490ade))))))))) (q (q (q (q (q (q (q (q (w 0xe74501831f0d5e 0x1c3c17b85bf039e 0x1aa036c23500da 0x1ae11a806d0392) (w 0x6ca036c4ef05f1 0x8d603f81c9171e 0x2ebc40487e50ea1 0x16ec6528234863f)) (q (w 0x1fc0e4825100d6 0xab410586de846b 0xc7c3a88b2108f6 0x94412a8745131e) (w 0x3140028c3d1386 0xbcc16a829505b2 0x72403585bb046a 0xa8a156c07f0006))) (q (q (w 0xb5415782ad0bce 0x16ec002823505e6 0x16ec0e483bd0392 0x16ec2908a68846b) (w 0xc63b82488547 0x80c1e181b2855b 0x29a429481cf1ace 0xa8c54a8d7f0b76)) (q (w 0xc7c11a8d7e863f 0xc7e2dd82a3055a 0x16ec156823512f9 0x67a151c2a30eaa) (w 0x138c1dec44b07b2 0x33ec1c588cf12d2 0xc7c15184c714aa 0x149c156806b0bb2)))) (q (q (q (w 0xd40e7839d14d2 0x145cd41cf8b76 0xa8c2a589468547 0x1fc0e48d67103e) (w 0x73c3a9431f898e 0xc7c0e7c70f0ae2 0x1224168431f8b76 0xf0c035831e8787)) (q (w 0xf0e00e8880863f 0x73e18f8235039d 0xb4407b8a6b1199 0x73e2dd8005039e) (w 0x11c211ac6751685 0x30cc1ef431f94d6 0x13ba1ecc03502c2 0x2ab2165c8a10596))) (q (q (w 0xca427443db878a 0x122c262828702c2 0x29ca194c3df1492 0x8343034529898a) (w 0x17660d788c68b07 0xcce19b83331011 0x640f5803103ad 0xa8e07282a28033)) (q (w 0x153a440c3990a29 0x348427240918122 0x15fc3dd48a189ce 0x38c4c545798af2) (w 0xe64067838a8f77 0x23360c78c34918f 0x1334079883102bd 0x9e4277877282bf))))) (q (q (q (q (w 0x1dce10685eb112e 0x23ee6318d590365 0x144a0a9c15308e1 0x32ac62a49478a76) (w 0x25862f5820d0122 0x2472407c5e9101d 0x150c46f49719a62 0x27a603e815e9387)) (q (w 0x61c176847f10b5 0x216e6b287bc88ff 0x271468880671875 0x18224e2c4c70332) (w 0x156c482895b0446 0x256c21b8aa293f7 0xffc2a48d5a92b7 0x73430386af0c26))) (q (q (w 0x280e03f8bb1073a 0x282e10683b105e9 0x28661288adb1639 0x286e011801d0f35) (w 0x288e30883050871 0x8345c2891f0bbd 0x27f2516c6110c1e 0x14243094a318bd6)) (q (w 0x11f41024a39977e 0x8342f5891e840b 0x131c0cd88a09477 0x131c08184e89143) (w 0x290e69185a68207 0x93a258c2e50961 0x22a526c60f199a 0x303c1fe408b8552)))) (q (q (q (w 0x290c4824a4f84a2 0x89c2c3885494a3 0x230c47e8b830aa2 0x293c2c8485591ba) (w 0x299e1c88a10949f 0x1a2c22c886b09b1 0x21ae31d86370d06 0x2952534c1f314e9)) (q (w 0x66c6234407880e 0x29d60ca8a0a94d7 0x50a53cc5c30c25 0x234449345858b0a) (w 0x347c22585ae94f7 0x1b0a2d7c413116a 0x1caa09dc13d0276 0x4f646583c10fb6))) (q (q (w 0x1bc2395c45d0611 0xf043ed872b027a 0x12044658489026e 0x1cae2f587be827b) (w 0x104c025c3990095 0x286c3874a7d898a 0x26fc47884a694ff 0x3312253c5e70ab6)) (q (w 0x23c614b865f0c4e 0x2f9a541c27b199d 0x24fa546c4730bba 0x8cc18b4a9186ca) (w 0x1bc2119c2971646 0x260254ac56f11d2 0x13454a86e104ee 0x2614004806302b6)))))) (q (q (q (q (q (w 0x1b840768aa48dc3 0x2a4437381610f22 0x1a241fe46e18dda 0x53c0a88b3910ae) (w 0x17a44448a751416 0x109a0a7c3511582 0x142c1fc881f0fea 0x83465d824700c2)) (q (w 0x2bdc0a7853b09de 0x252c1778561041a 0xcac13b83510bd2 0x28ec13c82710366) (w 0x326a0a8c2710366 0xdec01a85e9041a 0x1020a8c35102a2 0x54601a81510402))) (q (q (w 0x102123c3970011 0x243a195c035040e 0xd4401a894b1a6e 0x13bc4bd84c7113e) (w 0xeb45e743978bd2 0x6cc5e98a691122 0x131c1cb85a90896 0x17a4277889f12f6)) (q (w 0x1c421cbc32b02a2 0x137425183ad14d2 0x112c0a88a210bc6 0x6cc5e981f303de) (w 0x17a44fe891d0656 0x264c2d48351006a 0x1c423c8c1511442 0x2f4c0f781f3122e)))) (q (q (q (w 0xcac3c881510366 0x264c487481f9442 0x2f341be828f033a 0x54440f81af0552) (w 0x28841a887911296 0x113405480c0833b 0x207e18182bc8183 0xa0c2f284dd0341)) (q (w 0x6cc5e981ef03e6 0xcbc4b880c1103e 0x17a43c8819d0662 0x17920cec32b06a2) (w 0x2f4c0f781f3088a 0x207c0ca81b31672 0xcc419780c112e2 0x1792060c3510bd2))) (q (q (w 0x7bc0f9819516ea 0x6cc4fe891d17a6 0xa0e2f48351006a 0x2f341be8191051d) (w 0x30414181af0552 0x30651083511296 0x24740ca87f50141 0x3042d4844b13fa)) (q (w 0x17a401a8397033a 0x286195815106a2 0x1d3c060c5b70a21 0x27f448481510a7a) (w 0x7cc1a880350bd2 0x27e40d98bd303ce 0x2f32050c32b0142 0xd45188c9b020e))))) (q (q (q (q (w 0x23920cec3510bd2 0xa0e01a837f020e 0x29e21cbc1510e21 0xd426380a10bd2) (w 0x23946a98710888b 0x5441a8803506fa 0x33439144dd8142 0x133c53c45118de2)) (q (w 0x1c862b887208e9f 0x1d3e01a85e90e9d 0x6ca3c8c151182d 0x34bc1bd81f71aa6) (w 0x1b5a0fbc3510512 0xe5c19581f70f22 0x7dc04281a083ef 0x2843a7844509ba))) (q (q (w 0x686390870e810b 0x31b20fbc0350e39 0x133c1904397895a 0xec62a183b08643) (w 0x335a222c1511afd 0xec61d889091a92 0x167c24c85ff05dd 0x12641cb87868933)) (q (w 0x1d44375875705ce 0x1d1c0b081f70e8a 0x33437543978142 0xe5e0fb8745072e) (w 0xd4425385af0751 0x2141cb84c70142 0x1bac23e8756872f 0x1304369449988b2)))) (q (q (q (w 0xe5e1cb8444894f 0x146426a85cd0ebd 0x6d4289877f0d16 0x1ac41c6863b0c6e) (w 0x111638687f912a2 0x1a40ae846510d1 0x14dc4e780090c22 0xa0c0f7812f0fea)) (q (w 0xdfc29e82ef1aa6 0x2e1415a886d009a 0xdf401a88e51a8e 0x26aa034c5e906a2) (w 0x1d1c03486ff088a 0x1c3c0fb80850e8a 0x54429e811f05ba 0x17a46a38b8510da))) (q (q (w 0x239415a82ef095a 0xe5c1be80a1006a 0xe44289406986a2 0x2145ed81d10fbe) (w 0x351c5c2886d0a7a 0x23b415a82ef0bd2 0x354c1bf81ef098e 0xe5c1be803511ca)) (q (w 0x1a4050815106a2 0x91e12387de888b 0x144c5258c0b03a1 0x23b4222812f048e) (w 0xbbc29e8069098e 0xad44368d47009a 0x23945c281ef1aa6 0x2141cb837d06fe))))))) (q (q (q (q (q (q (w 0xd442f480350142 0xec42a6406982a2 0xa140d985e90ab6 0xdf40c6819b179a) (w 0x1a41a8832b0f72 0x1dd421383fa810b 0x17a44fe85610a86 0xe1c2d98b388143)) (q (w 0x184c4c985e90142 0x6345ed81070bd2 0xd45e6819b032e 0x1ee41be8b8b010a) (w 0x1a40a883510656 0x112c66b854c810b 0x66c04289091926 0xcac3dc837d0bd2))) (q (q (w 0x2902042c06906a2 0x31cc22581070762 0x66c5e689091926 0xdf45c5818d032e) (w 0x5441a8832b0f72 0x14f40ce40a180d2 0x13bc28380a10ab6 0x17a43098085113e)) (q (w 0x1ee41be8b8b032e 0x1a40a883510656 0x2fe415783a8810b 0x2f34042880f1afe) (w 0x54419580690f72 0x11cc3de406986a2 0x28606486ea810b 0x216a083c9950b1d)))) (q (q (q (w 0xfea0a8c4c70826 0x22ac0a3419d8826 0x16dc09080c0848f 0x1ec409c8cea8183) (w 0xabe144851c8243 0xbbe236861108d1 0x1c3c0b0834f050d 0xcae1ef8a490ade)) (q (w 0x29241cbc9c5050d 0xcac39f43b187be 0x213c38743b18762 0x11960a2870c888b) (w 0xba234c60f16ed 0x5b4362446d80e6 0x5c436f44dd8d8e 0x14ba0b8c4dd0306))) (q (q (w 0x85a0c1c6370cda 0x7760ee829705be 0x1eaa10bc26f18b5 0x131c27244dd85f6) (w 0x11be266846e8a0f 0x57429bc0711079 0x1e5a2a6c4cf02c2 0x9e430245618102)) (q (w 0x30c0138b348b5f 0x3cc00284cd0c26 0x17fe03d85c10187 0x1e6a358c07b0185) (w 0x24c16746c580f6 0x225c08e89b9114a 0x240c36280270382 0x1ec079815d0d62))))) (q (q (q (q (w 0x2bfc0a741c1899a 0x30c197890314ba 0x83444b837504f2 0x17fc0e081910bd6) (w 0x2e7c03d80f302ba 0x320c0d940c3899a 0x17ac573877916ee 0x9e4403414f841a)) (q (w 0x2b9c409814f12c2 0x20620e0c0c3041a 0x30c5bf42cf81da 0x30c0044375825e) (w 0x17fe172885c8187 0x30e1ba82cf0185 0x30c1ba8bff1631 0x1d456840c38bd6))) (q (q (w 0x205434a43758006 0x1ac63f284d504aa 0x22f40048051100d 0x271c3a840518102) (w 0x1b1e3c784d68d8b 0x2a42386c7a70ead 0x235c1774187830e 0x1dd61c28c5c8e9f)) (q (w 0x1e1e0ca818f1171 0x70c139806f04a1 0x1e3e3068be884e7 0x175e2c685d70281) (w 0x20f2140c2810a39 0x20f23c8c2230a3a 0xd5463942818502 0x13ec30943558362)))) (q (q (q (w 0x87c5ce87ff0a9e 0x159c2f38aa30446 0x131c3c88aa28f57 0x159c41487ab0c1e) (w 0x12ec1c5479182c2 0x18d44108a8e8f57 0x2884140463582c2 0x18d2140c5670f22)) (q (w 0xa063c88281098e 0xc440cd87f5020d 0x6b40d8860900ba 0x20a413f8a210ace) (w 0x1a5c305410786b2 0x269c0d885b30716 0x1fec38045b38ace 0x1d1439682970846))) (q (q (w 0x182c21f85b28c6b 0x42431a88a308d6 0xb74188810f031a 0x183c30685e900ba) (w 0xd6413f8829020e 0x6b40d882bf1442 0x50202ec2810ace 0x2c142eb858f1456)) (q (w 0x159c2b8870f04de 0x1fd2083c5e70ea6 0x48c4b98609083e 0x43e2b3852112da) (w 0x12b469484d70e5d 0x1a442e4859f0c06 0xdac33886730efe 0x146439a871b0e52)))))) (q (q (q (q (q (w 0x135c3a843118b1a 0x1ce220fc6730d22 0x1d5a20fc41f06d6 0x107c39c846b85ca) (w 0x10dc20084ad1a52 0x43c55183370446 0xa0402e85e7020e 0x16ce4b285c8883f)) (q (w 0x43c5518413086d 0x1d422ebc5e7020e 0x19943ab873900a6 0x8f43864053903a) (w 0x19b43f48661062e 0x1ce4403870f093e 0x14743a280530846 0x267c3d485d70f26))) (q (q (w 0x14641888297083e 0x87c21b858d0802 0x2a8c1aa83370446 0x159c15f8107021e) (w 0x14e2f3805d0502 0x294202ec2e50b65 0x704034410784f2 0xb0c67a82c0821f)) (q (w 0xbc2368ada8383 0xb0e0b487508503 0x22188c1630dd5 0x133c552441f9406) (w 0x5e40bd873a886f 0xeb46a74567927e 0x5dc36783791766 0x12e452486e70fbe)))) (q (q (q (w 0x10c0ab43798ace 0x1c44cd8097168e 0x25c021815a82af 0x131c0b080711336) (w 0x292433c83bb1766 0xde43ef89210ace 0xde62b384b90976 0x2ecc1dd88cb02ad)) (q (w 0xd40b087df0cf2 0x12ec25c84c706f2 0x1b4c0bb86ea82af 0x55e188870102ae) (w 0x25604a81f515e5 0x55c0fac17b0ea1 0xc46566832082af 0x1baa190c4cd0dc1))) (q (q (w 0x5dc376415782ae 0x1521bcccc90daa 0x156183830b0602 0x44c06c88510011) (w 0x1f9a1ddc1611072 0x262c0ad85b381b2 0x7c401786210776 0xd5c0d9802d064e)) (q (w 0xd641a885f90c02 0x55c0b0837d0702 0x20f402a883d026a 0x95c09c402d82ae) (w 0x1f6202ac5a51566 0x55c0b087ab0936 0x3442016c02d0972 0xc9c52241578916))))) (q (q (q (q (w 0x1d6a1ddc7130ffa 0x5f436d449b9722 0x133626689848973 0x175e2d4835700bd) (w 0x2c622fcc0cd1105 0xcec1e646038262 0xdb44f984790677 0x1a8433684d91b0e)) (q (w 0x197432c87e90d22 0x73412943cd852e 0xad40d9463580f6 0x9d413782a712ae) (w 0x1a4426a87508ccb 0x149c59685dc8cf3 0x17a426789828bbb 0x1b863bc81b28d2f))) (q (q (w 0x7341068009025e 0x1a5c2f486030386 0x180c040879a8c07 0x16240f98be28c07) (w 0x16265a6839d0a26 0x2582301c6030e1d 0x18d428685090486 0x16fc040820d0f36)) (q (w 0x90c26789a28487 0x149c46942438c06 0x90c3874527870e 0x83c02788548487) (w 0x2457c860392ea 0x1a5e2678b6f04ae 0x1c3a301c6030271 0xd043a146978d2e)))) (q (q (q (w 0x47438746ed9012 0x1c36245899c823b 0x15ea3c8c7e91645 0x1e623c9c2e508f2) (w 0xb7412547a99466 0x28d426583fe8f57 0x132c4d047b18162 0xcca3dcc46308b6)) (q (w 0x1edc51f88090bd6 0x28fc5d784d70e76 0x18dc3458035084e 0x1da2199c4010296) (w 0x20dc16e82ed09c2 0xccc37588df0e7e 0xd4062856f07ee 0x2c438780e90996))) (q (q (w 0x1ec4231845b05a2 0xe241c380590e02 0x2b1c3dc843f0882 0x12602480470996) (w 0xa1c0248d9f0e71 0x132c01a8ac70e1e 0xb4405880090f62 0x15a426583ff08b6)) (q (w 0x22dc058845b05a2 0x3a60ba873e8093 0x1240bac461116d 0x1bb440487288093) (w 0x184c13c8c1c85a3 0x1bec17186568667 0x1bf437c870b0dbe 0x286c1998baf141a)))))))) (q (q (q (q (q (q (q (w 0x3e400e81ed018a 0xcce0588bef147e 0x1cb45cc87ab1105 0x196c34584d90e3a) (w 0x27643a8863b0c6e 0x116c3ca8401018a 0x3e40f6870108c6 0x7b645b80b10092)) (q (w 0x1b4c39c88b119b9 0x268c0f644418e3a 0x100442b83330e1e 0x3e400e879507fe) (w 0x268421f80b10092 0x132c231845b08c2 0x165c3ab41ed916e 0x1a843a989570a1e))) (q (q (w 0x1640a586390ae2 0xf144b383ff0e1e 0x132c21480090eb2 0x15a41fb433397de) (w 0x268419983f790ae 0xfda199c7010996 0x39c09a8333147e 0x2fbc02480c503da)) (q (w 0x11844d0843f0162 0x22dc265846308b6 0x22dc0588cd283db 0x2bf420b88488667) (w 0x12419980f903da 0x343a1fbc8b70162 0x2cbc2a487550ade 0x2bf420b8aa907ee)))) (q (q (q (w 0x3e400e83ff03da 0x118405880490666 0x7b40b788b70996 0x5be45b84610996) (w 0x94a0f6c0b11601 0x132c1ff84cb162a 0xfde571873e8667 0x1c44597854514dd)) (q (w 0xff41ff84130666 0x118c2658aa903da 0x7b60b788b708c2 0x2284274843f026d) (w 0x1f4c1fb419b8336 0x104c57d856f0db2 0x3140aa870f082a 0xc07c819b08c2))) (q (q (w 0x5bc058804903da 0x66e45b84cb08b6 0x132c0f6846102a9 0x4242834155916e) (w 0x55409b843f0496 0x22dc231845b0336 0x7b400180f902de 0x7b44b380b10092)) (q (w 0xe45b84cb08c2 0xa4a024c4cf0c7d 0x1bdc3a840f9994a 0x4de104870e8213) (w 0x2c41e28b0f116d 0x3cc22141558006 0x2c40aa8175086a 0xa42001c003099e))))) (q (q (q (q (w 0x2c6265845f090a 0x16320aac60d053d 0x244c27d81b304fe 0x4143b7892282df) (w 0x32ea082c16701aa 0x278c034417589fe 0x163c1ea87848337 0x22fa025c04b0fb6)) (q (w 0x142001c96b0006 0xa028c56101da 0x82652981ed93ba 0x149457a8c7115b9) (w 0x285c5fe424b8c22 0x294214fc2790b5e 0xdbc6ae8255066e 0x318c62a433385ca))) (q (q (w 0xfde04381b287ab 0x156c52b8a53133d 0x122400144358006 0x101e20388ca8887) (w 0x6ca22dc55f1a81 0x94222dc45b18ce 0x1b243ed445f84ea 0x19ac0a544618006)) (q (w 0x118e33a864106de 0xe6400184810521 0x1fac3ed4291898e 0x117e0e1845e8903) (w 0xb641b6810d1261 0x18dc16e866d05aa 0x16412a81490efa 0x263c106879b049a)))) (q (q (q (w 0x33da086c5bf0396 0x28c5288bbd06aa 0x16ac1c542d58ab6 0x2e74600884286ab) (w 0x1e6c5ef81d689c3 0x2f7c5ca86e08a1f 0x108c1234525841a 0x165e0d687c28b1b)) (q (w 0xc54211890716ad 0x1b3c0b586fc8c7f 0x232a0b5c1710dce 0x3143cb41719202) (w 0x334416287450cd7 0x8ec1b7866d0fd2 0x1dea364c059047e 0x100420884d904be))) (q (q (w 0x1e142428a550eba 0x22fc1cc84730916 0x35437887451652 0xd9411880c50192) (w 0x1c8c36482390e46 0x1b263a583650fa6 0x25843b9807b029d 0xbf451b410f821e)) (q (w 0x324410b414f8b76 0x1c12370c60f177e 0x1b9e3ad8767001a 0xbaa376c47b09b1) (w 0x47c29242eb896e 0x1bde356895100b2 0xb8c064816d0cad 0x149e308852682db)))))) (q (q (q (q (q (w 0x1ab2314c6290d25 0x1c3a3b7cd5d0ede 0x1bda3bdc5eb0a4a 0x1df638786f78bd6) (w 0x131c27e84bb09cd 0x9c00f83f88977 0x16e4262890a803f 0x1316263882c804f)) (q (w 0x2202264c4c91199 0x119444747958b7a 0x61e26881868f57 0x2732292c5eb0a49) (w 0x131c3e547b1898e 0x1ed62f387b48f73 0xa7a2d7c5b70b5d 0x16e4249429f8b6e))) (q (q (w 0x149634485248927 0x10ca344c5e713f5 0xc843d544338996 0x1f0e51c82168643) (w 0x256a3e5c03510b1 0x29b400147d38bce 0x1f962df89d48fbf 0x292207cc03501f1)) (q (w 0x5841ef8287069e 0x1f9e25b8864869f 0x32323fcc07f1571 0x1ff61078ab300f2) (w 0x261a1f0c1cb07c1 0x149c1aa47ff85ca 0x16dc4f083050bc2 0x208c08184e68a4f)))) (q (q (q (w 0x143f24813898e 0x31040f781b2902b 0xaec33b41ef84a2 0x94c0fe806705a2) (w 0x2e3c0f785d90f46 0x20541288035000a 0x1fc3cd85c10e8a 0x1d32033c1c905b2)) (q (w 0xb4c306806710e6 0x2e3c0f781af05b2 0x1fc3cd8815000a 0x21cc49740678392) (w 0x108c0b0888685b3 0x263c4d789691012 0x183416c84150592 0x19c1548ba105b6))) (q (q (w 0xd42ec87a3102a 0x95412981fd098e 0x1e6c5c781ef04a2 0x19e00281c900fe) (w 0x6741c985431191 0x16ec3f282530826 0x14263806713a6 0x19e0e4807f0f36)) (q (w 0x1cd423186b311a9 0x1b9439b81cf0f4a 0x7be3a281c90df6 0x1c2a154c0c51245) (w 0xaa436f870911aa 0x18dc3bf81cf0e8a 0x7bc1b7866d0ce2 0x3dc072825104aa))))) (q (q (q (q (w 0x1e6c03380c501e2 0x1baa0f7c1c900fe 0x73c3ab82a985da 0x263c03380e503de) (w 0x7bc3d0816a83df 0x9407884c7006a 0x7be03f806701ca 0x150c2ec835b0c11)) (q (w 0xff41ff87a10826 0x7bc35388730bce 0x94412984c7006a 0x1fc3cd8067004a) (w 0x3dc55c40678392 0xc5c01f831881ef 0x72646d873e807f 0x238a0f7c05904a5))) (q (q (w 0x8f438742c982c2 0x189c4788b23062e 0x5fc36942d98cbe 0x364267884685b7) (w 0x231442a84308633 0x2dbc0048975041e 0x30842b7870f04ae 0x5ec49f81610e72)) (q (w 0xd6e26782db09a2 0x23a400480d902b9 0x13440bd893f02c2 0x105c03884cf169a) (w 0x1c1a1adc2db06b6 0x95c20f40e981d2 0xb1a20fc5e7099e 0x2c6c3874677818a)))) (q (q (q (w 0x13d627a85988e9b 0x32617380c91265 0xc72045c08b1635 0x221a3d0c7a71126) (w 0xa5c06447a3866e 0x20743d78d5c8193 0xb740da82c08f5f 0xcdc0fe837b049a)) (q (w 0x1974333881d063a 0x34cc37242c1852e 0x71a372c735112a 0x1e620e3c3cb05fa) (w 0x1bea136c26d04d6 0x5cc38743cb82d2 0x13441908cc882e7 0x9dc218432182f6))) (q (q (w 0x193e144864e8863 0x1c3c3278095076d 0x18c0ad80430862 0x5dc36a84cd0996) (w 0xc440b083210dd6 0xc8437581770daa 0x10c03881208087 0x1334595800880c7)) (q (w 0x158a031c16100c6 0x5842658063118a 0x20cc27e40638086 0x5dc36c86d10826) (w 0x584229856f0ae2 0xa143ed8530812b 0x121c24485031182 0x104c3de89cb10b6))))))) (q (q (q (q (q (w 0x25437541218996 0x22031c0630086 0xc4f482570ed6 0x132c33d81211362) (w 0x1c3c061804302c2 0x209c465409580c6 0x10c0b084cb012a 0x3442021c0630e1e)) (q (w 0x18e13b87cb0912 0x1bac03181630089 0x34fa022c1610086 0x12ec20d84211196) (w 0x30e40b084cb008a 0x11602187ab0086 0x18e265817109c9 0x164a022c04512f9))) (q (q (w 0xa2421284fd013e 0x1eac031804503a6 0x10c61c804302c2 0x1160b286d28087) (w 0x58402181570e02 0x584575804280c7 0x5842fe837e812b 0x1cc437409f8442)) (q (w 0x10a0b1c56f0e1e 0xb64360409f813e 0xf2c25b82970d86 0x1c2405c81b90c56) (w 0xc1c18583710366 0xd438e816105ba 0x1c0c04f83370086 0x4fe09f80b980c6)))) (q (q (q (w 0x4fc0b0893b0365 0x2540d940b98172 0x8ac13e851c812b 0x2e204fc09f012a) (w 0x58c3ae40b982d2 0x18c04a809f0172 0x25418081fa812b 0x5a4383409f8086)) (q (w 0x25616480948173 0x27c2b780b90eb9 0x25413b870f00c6 0x1e5c0588002812b) (w 0x18c04a8134813f 0x2ba41838b7080c7 0x2204ac0a90366 0x1f0402380b18e92))) (q (q (w 0x38c04a84cb0f76 0x182a05cc4cb0f76 0x18341bf88a3051e 0x1f8c1ac8829011a) (w 0x38c26580b9035a 0x10c0318a5f005a 0x18c3e0808102c2 0x1f0403881610086)) (q (w 0xb6021806302c2 0x44c247801714c5 0x238c1be82b7022e 0x38c0b087c10996) (w 0x10c18081af00c6 0x88c04a8008802f 0x11c071837d0702 0x23626587bb0f82))))) (q (q (q (w 0xdfc13f826b0e21 0x9344218710812b 0x2541b8822b043e 0xc1c2de81d70366) (w 0x18c00b808d0616 0x2560218161006a 0x2e61f883ed07c5 0x6cc3e0822b0452)) (q (w 0x11c400b808d060e 0x38c47b883f0716 0x1eec05a870d097e 0xb402184cb012a) (w 0x2e208bc06302c2 0x45c1bf8227044a 0x23dc238838b097e 0x6cc05a883f0e1a))) (q (q (w 0x23418387bb0f82 0x2540b0802d002e 0x132c021806301c6 0x5843e080470012) (w 0x132c02180630f76 0xb6561891c802f 0x18c00b80e316e5 0x11ba00bc1610086)) (q (w 0x21e2021c4cb063e 0x18e07981610996 0x23649081770d9d 0xa1a04ac9250eb5) (w 0x292205cc063002e 0x18c00b80b90056 0x57 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1697181528371671154694),(1,15503917271),(5,435608955238943130092068502454892681674762),(6,563003283695091743),(11,14429986849),(12,8486502164842085818465),(13,569517707961641409315949715604),(15,114362766647431),(16,1108007568553402503),(19,1121520016703504534),(21,118206695006241),(22,549703714976504786934759162015),(23,123160269013145),(24,8486502173637977514081),(25,136905372786913),(26,1581239),(28,313095504809124375932359869551762495094919),(29,1121499123901980838),(31,1414163272303001611),(32,1139513522277163178),(33,9076766467047306739858),(34,9663946783),(36,102815075917963),(37,72846304027460790325215385),(40,8523364132742466101382),(41,139104395567159),(42,9224389952636888285343),(46,36574286156377732552253472),(47,42041906585667374903234593635350020248),(48,16577749159),(49,118208171401249),(50,72542633514826559015665803),(51,123707340480647),(52,139102583791803),(53,117660295028871),(54,126456387977389),(66,132506251952217),(67,132506654679185),(68,1008911880251703329),(69,1040432131384664214),(70,864774701002792985),(71,12987016787981636984849),(72,9298285045013020123306),(74,8486511185786645037089),(76,131957033328807),(79,127008022667406),(80,83566574952471),(81,1139543212379472041),(82,1139543210433405103),(83,28110587807869520008265734),(88,720663361822539914),(89,9224218816400468459663),(93,87421510402187),(95,87421510402183),(96,75264192600716638309195950),(97,118210050777247),(99,1121523315976298665),(100,36572183006858804033962009),(103,122059549622414),(105,824257699600760999),(116,8855301933377975492641),(123,1108003718115213447),(124,609139041740597024471138009232),(127,7896026205551691227270),(129,1013431426153185422),(130,3210026235240592629791),(131,1139543209829433519),(132,12987516717776778166304),(133,619037121962496781635378372750),(134,619039842008679420792997666842),(135,8855473089410302861471),(136,9150621010532305518689),(141,7969808679346279465096),(142,129757540212782),(144,1085491219684401312),(145,1121528813870096557),(146,4611951758295274012686),(154,123155906691105),(155,100615985487918),(157,1711436585997967387),(158,1013429227599626264),(160,139104932995288),(161,8597218666330316988586),(166,139104932995276),(167,1121498574078992553),(168,132506252083360),(169,609133602644441523648877289615),(170,16577863885),(171,1013428124397019281),(175,968376185137512583),(181,864778000075456545),(182,4611978784842451247129),(183,74660061754823400429723828),(185,869295893890867246),(186,8597223194668888834194),(193,10589273367651230875680),(194,1008911879848984609),(195,83569393803297),(196,96723215973969593341706272),(205,1139537714217492667),(206,1085491220154237070),(208,126456052432950),(213,102816283836462),(220,869297544030847121),(224,767611684168065468537604784168),(226,136904835915950),(227,1121523315775037609),(228,1080969474289303585),(231,16711606407),(234,132504641331335),(238,777445991929662582923672821806),(239,9298280537012527620276),(240,1121528813333258409),(241,9187491964187235065889),(244,132504104607847),(246,136904701567180),(247,96218677297167),(250,15032655897),(251,1581110),(252,128102769434758),(255,94911671369464737698267180),(258,12618117929805699014681),(260,136905372786903),(261,4611951758295341195286),(264,12618009843414642122777),(266,126454440779806),(267,132502896615590),(268,12886196257),(269,623997044287575754777094971572),(278,139104395993248),(279,9150693078025170075863),(281,777520038636113978410867761199),(282,130870831952068450076327953),(283,9187564038826791084185),(284,160949132097927575430135726094),(289,1040434329803808814),(291,477898050077183346066248122390),(292,135254359851143),(293,8892371097649285554345),(299,96218006151315),(300,122059549434001),(302,9187586551327369896089),(303,1080969473349263407),(305,1842034374364004401),(307,4612231016111217016920),(310,8264938578374802260001),(313,1040427732532715665),(320,8892339572451222691985),(321,614090802156015478950530842768),(323,105563720646689),(326,1080969475833340078),(328,127008694263950),(335,1121528813870129327),(337,9076635854412849553543),(339,1121528813870317752),(340,83571004416057),(341,1085495068646383831),(342,135254360121479),(343,132506990420113),(345,1020135437826175645975857856537),(348,1121523314097250473),(349,1966183),(352,129362183934707519224995866),(353,15032655903),(357,8375664083211111284883),(358,9150593984536695742522),(359,968370137823658131),(360,138551351525437),(362,1139543212379562160),(365,9664471073),(372,11806208973589042167833),(373,4612231007314519744544),(375,972895731106496662),(378,124258371461295),(379,1884334),(380,1035952171659935917),(388,1117025213840326871),(390,136901614207129),(393,1116998273120706712),(396,788217356233105553),(397,13959946379),(401,1107986125795041427),(403,869290946692645017),(404,9076766463748704747553),(405,105563720392737),(406,56826413423925238221193367),(409,96723400707105666021908512),(413,61479310120979651364176566615464624168),(417,1826902),(423,105564861612065),(426,1121531011081502901),(429,1040437077709955105),(430,138551351550138),(431,1017916882429394990),(436,11806479192865622130736),(441,869291496649851040),(442,1035927981598695563),(444,123155504037921),(449,222656742391880),(455,609136019426052494796699058344),(457,1085489569477017735),(458,8191327264458348617875),(459,8892344059007882960929),(466,1040455771220271273),(468,139104597450940),(469,132506990485703),(472,105563719991329),(473,8855446081008154804368),(475,435805674616520401644369838214),(477,9334921792243121725585),(478,5050877131127955068161976922521744),(479,12618392688416839622726),(481,122059750563975),(486,3467904729695869858019573409715305368076419089),(487,139104396001450),(488,1013431425482104974),(490,869297544232296616),(492,123157584338977),(493,137454792597643),(494,842273196547981451),(495,123158188507169),(496,9187564043223428407471),(498,9076811512392449613974),(507,1085494515870302353),(513,1121528813870252205),(515,1013431976513429702),(518,124257364730029),(520,14228791441),(526,9187591041181961060522),(527,9335092929028961853578),(529,10603683867),(537,1040450275608223878),(538,9335178533710530838743),(539,87971601760401),(540,9187586561772730384537),(541,27381252195),(544,475423986818837233783428866070),(545,136904701649111),(546,1121528812326428718),(551,2398346971400487747601),(557,75566755966385593546825898),(558,1117025214175879373),(559,1085494515534733454),(560,127008425828554),(561,1072108970650359255324858507286),(562,123155503128607),(563,1130522268155568263),(564,1004408832326492333),(565,136343804387383),(566,1008928922346332303),(570,1837521980254511180),(571,1085494517749522601),(575,36573585072016539659739153),(576,1040455223545094352),(585,136905775390937),(586,136355549855864),(587,1121528813870325913),(588,12618689922693643943958),(589,1035951072483262497),(590,1121528813467656352),(591,792356585258722879859044245536),(592,9335169526510806311126),(594,1117015867454570648),(595,12987156408366782939168),(596,123709823656081),(600,299610809168213914324107051039),(602,37783396389387154447810586),(604,1116971880478679073),(607,16913268957),(608,12987016787981636993041),(610,132506252042379),(612,1013410532143874201),(614,968361891486376071),(617,1121528813266321613),(621,309521583406471136706843377689),(622,8892335046861966876825),(623,9187564043223495475373),(624,626472622171612145603501744270),(633,7084391982655930638369),(634,13651113089833116254247),(641,1085495068377948360),(642,1085473625619161248),(643,123709823844512),(646,74658511985096038798319750),(647,8486344547104015368326),(648,8855256894083166822423),(651,131956831944768),(653,36573880323514957748928556),(654,132506990280849),(655,1621353595046060072),(658,7342646410684658729098),(659,76171514154724468523966617),(660,1013428127618302105),(662,139104932864160),(663,11806758476516061282336),(667,1008911880318738465),(672,9298240003519188263087),(678,1008911880318795809),(688,1040449723167924374),(689,123708615418001),(690,9335178537559492665549),(691,123158188458017),(692,13624295558),(700,37783101264017565484982304),(701,36574175444400737622622240),(702,55917283778202527154577440),(704,9335169526511208825020),(705,127006143799431),(706,72846525437937515333279914),(708,74961924229779896350793863),(710,477898053729656699703699693590),(715,1035927981665935533),(717,1666400589724663858),(722,96218006151322),(723,1139543210903273660),(727,9187564043224099520687),(729,716156463526043782),(743,2398324453952576544793),(746,619045284351858229449672007850),(747,42041906585667374165319783145553698968),(748,1080969475833340048),(749,75264229494205337832972438),(750,5050929127631476881311777307279512),(763,4685689757393953241241532473016346),(764,11437373171306854801433),(765,19647258389713345988214801),(767,4612231004564197138464),(769,6862986028771936788626),(770,9187586566722344648880),(771,127005338452103),(778,616568194535689516738900566168),(779,8486502190684971319430),(780,117659958239255),(781,222652312666118),(782,1842004685268148230),(783,224853617901608),(784,67102245961128243788775583),(785,4612231007314519719968),(786,3514655),(787,3547451),(788,2398342472750273396758),(790,1139516821147631786),(791,83569393999959),(792,3514649),(793,3547417),(794,1040427732599824519),(795,3383583),(798,75264524642109965081100456),(799,47754783749802167453868054),(800,3547423),(801,1918668573440794230794),(802,9076883581533171556518),(803,3350823),(804,96768433053742),(806,9150670550679036493991),(809,3383599),(810,7084369466306188484638),(811,37781330205429911982964758),(813,3449143),(815,3547447),(816,3383611),(817,3416379),(818,9187564043225642967215),(820,1080947479962574881),(821,127008022577175),(826,3547457),(827,1396198901304148006),(828,1932167391618990112),(830,224306009833544),(831,3383639),(832,1067475171706224782),(833,3449175),(834,3514711),(836,76473450412175103421169808),(838,37783211994006760236449824),(840,3514721),(841,1441187618846343200),(843,720663361956814894),(846,127008022642771),(847,3383667),(848,3416435),(851,139103724880055),(852,869290946961080462),(853,101716906614955),(854,10551929453568162258958),(855,1040453573673074823),(856,29079742750146929419105613692732178458),(858,596758433233301074223644999712),(860,37782916774043986778521632),(861,13872496542762007986201),(866,136354474958935),(867,1418687215110324256),(868,614090801749844775826272550943),(869,792356585517148477107862888480),(880,1085490118025142445),(881,1116992773347090489),(882,5030498141343689653481935330533408),(883,76170813146888729195405362),(884,963870386016215063),(886,12986944724889504055321),(891,86445095972907320600690719),(895,963870386419859479),(904,16108011694),(905,869298093920878737),(906,5821668117791996939387748397580320),(909,9150449853955188408377),(912,126456051449903),(914,9150404799263056519191),(917,127008492937403),(931,1117015867252736089),(932,87971601784967),(933,16108011567),(934,1040432681274490926),(935,8154433776309922652310),(951,299607786041985620508739362830),(952,9150621011629736509529),(953,9298194947179332100238),(954,1117015867454496920),(955,122059549188238),(956,1126002723327918234),(957,102814673125422),(958,86445095576572960602062879),(959,3449209),(960,3088705),(961,8191196629278802469009),(962,119311441690777),(963,9150598470542459920441),(964,100065758928919),(965,127008492708023),(966,70426090750056705800208439),(967,136905775481002),(968,1860019085455581222),(969,36574175444400187866800160),(970,127558852731046),(971,127008022642830),(972,1008911880251637793),(973,102816082608270),(974,8228072115123816439946),(975,131951999377438),(976,52178486814857015110190098567072727066),(977,57124143319259579859337242),(978,9150422813657874776121),(979,11437526296992653131814),(980,67706930159792553322397729),(981,123155906756641),(982,132502896590993),(983,36572404390320531703070746),(984,1139543211977023648),(985,139104396050640),(986,139104396001482),(987,19647258394216945615552526),(988,1139543211977146528),(989,8191322748760469225625),(990,132506252411040),(991,137454457438423),(993,9224457531373464707245),(994,2892097),(995,3579082725450198769712),(996,136904097358007),(998,9335137993064527020204),(999,9150449851754554531870),(1000,139103321989273),(1001,76473708761167727529672848),(1002,1085495066498539680),(1003,3099395317540793450536),(1004,139103322177696),(1005,127008023118026),(1006,139103321718937),(1007,127008022642834),(1008,9298240007366338158752),(1011,37783211944467164335374368),(1012,3383607),(1013,123709622509771),(1014,2629943),(1015,1445686270402805782),(1016,96718677800160054364004384),(1017,26599578080275080573018134),(1018,15034196169),(1019,26599578134303431016497166),(1020,1108003717578408071),(1021,26296202859679909463449626),(1022,137451235827851),(1023,931024605758134528724196319254),(1024,1396148323769171990),(1025,3416445),(1026,106114953126063),(1027,96768768688287),(1029,8191196629828960985235),(1030,8523224525002308264070),(1031,1139516821147631770),(1032,136904835449001),(1033,9298172411036233072752),(1035,8707912668511236317354),(1036,96217939001494),(1037,1085473625686343855),(1038,1414163272303042586),(1042,1135030811894210705),(1043,8302034744998261686431),(1045,121508115685522),(1047,8301989710652933456032),(1048,12483518599),(1050,1040432130981970062),(1051,19647110820264355939139598),(1053,117657945514073),(1054,123158188392481),(1055,9076798001594171072659),(1056,777520038599202472565867233302),(1057,9150670557827942449320),(1058,8264929567876005888033),(1060,1966310),(1061,1139543212379611305),(1062,132505715417264),(1065,137452511010989),(1066,7453281839131380736159),(1069,8892344075503913009312),(1071,7084382987553988771984),(1072,16174973137),(1073,9150296712868308394014),(1074,37783211921949166198521888),(1075,999917328333389959),(1077,710644683172109104193011449878),(1078,1126002723596443802),(1079,96218878451854),(1080,96768164479022),(1081,139103657795805),(1082,131956831666206),(1083,562982392705572889),(1085,1085495067169652879),(1086,1414215499172503607),(1087,11843201539279130345503),(1089,1396148323836420118),(1090,1116976274834137143),(1093,9335137993064728445102),(1094,96718529974000387191210001),(1098,9150422813660022513722),(1100,139104395952309),(1101,123709823844560),(1102,69823657265876509369032842),(1103,16712130787),(1106,130303873360014),(1107,103915594293390),(1108,96218677321870),(1110,72846267097936696846835846),(1111,1085497268072218825),(1112,105563317280823),(1113,1013416029702013078),(1114,132506252443864),(1117,91819892490375),(1118,127008023068814),(1120,121510599155912),(1121,114362766712991),(1123,8523395679382817800334),(1124,9150670557827942711496),(1125,123709622509772),(1127,136904298930380),(1128,9076748446053338235030),(1130,13872514559909296537625),(1131,14832787611),(1132,9224214310052062019719),(1134,111063963394207),(1136,126456722620463),(1137,106115020226720),(1139,71335109859450507744387247),(1141,75264709082506013191692441),(1143,1135030816055304352),(1144,130872714015360478022664247),(1145,1013412731167121555),(1146,12482502683),(1148,1292586425544015904),(1149,72844901917263208792785049),(1150,15235342503),(1151,1121523313090437255),(1154,139104395854000),(1158,16926990841650492131688462),(1159,616568497505045712391198146712),(1160,76171551088737315873718442),(1161,1085497268072095913),(1162,1121528813870252208),(1164,123709622419609),(1165,132505110650929),(1167,1126034609567867050),(1168,83572547919905),(1169,1288061931168718870),(1170,8486367051903113371681),(1171,127008023134358),(1172,131956428562528),(1173,122059750596747),(1174,139104999981261),(1177,16926990841650492131721238),(1178,114362766901263),(1179,29319698112917294823981078),(1180,1085494518957400233),(1182,1121528813870047385),(1184,563003285641371704),(1185,569520126145240954462455267481),(1186,1693455172837998696),(1187,8744801653059095150758),(1188,1013416031648391321),(1190,1085473625686343726),(1191,72845971774368041208586385),(1192,10551929453568162258970),(1193,139103724880087),(1194,1108012517094187143),(1195,1121530463808970968),(1196,1035949974448898253),(1198,9597673518),(1199,12987052816778924843040),(1200,1135039062660833455),(1201,11437373169657520209951),(1203,122059079671947),(1204,1013431976244936864),(1206,1121528814205984976),(1207,1126002723126591515),(1209,1139543212446777532),(1210,96218408804491),(1211,118208171556999),(1212,75564800543959784178663558),(1213,137455665471710),(1215,74962293209700666021634190),(1220,4381495706021261461097490666356870),(1221,8191223650876633850006),(1222,1013428124329910414),(1223,1499200),(1224,1085473625619144864),(1226,9335178530960275210428),(1227,1121523315305160857),(1228,8855121781696299016225),(1233,16510599355),(1234,1085473625686147217),(1236,98967926169768),(1238,5071070398771801870292816705536134),(1239,131956831895610),(1241,299610809352780439751368302624),(1242,14905428604010761609222),(1243,7896012694752607789190),(1244,114362498277535),(1245,1085494515534741673),(1246,9224214310052061986962),(1247,139104395927753),(1248,118207768879242),(1249,1085497817425297579),(1250,132506251894929),(1252,106115422855322),(1255,74357498236005666428141736),(1256,9335178535360469369037),(1259,1040433780786192519),(1261,137455128559821),(1262,136903762043084),(1263,136904701657289),(1264,136903761952921),(1266,9298280544712330551512),(1267,9298280544712934490313),(1268,118209983537287),(1269,124258371461259),(1270,67404551261560489238732973),(1271,1139542662019735726),(1272,11806479192865622130720),(1273,11806479192865622065184),(1274,1139547610493149365),(1275,139102986395821),(1278,9224218816401273946282),(1279,1135044011805515977),(1280,137455665397975),(1281,1126026915335233671),(1282,9187482970185811812533),(1283,1666470408713158706),(1284,139104932913374),(1287,7084346957107501006992),(1288,1085489569544609990),(1289,5050916748228279694518374927654944),(1290,16980558046),(1291,1121528813869990061),(1292,72846045561347634715885710),(1294,1932097572362125344),(1295,1121530462130856089),(1296,139104932995265),(1297,9187523506430144848025),(1298,1085491220019667089),(1299,127558852821207),(1300,999887088878043281),(1302,9187523506429003997359),(1303,9187586552977241342133),(1304,846779546498138282),(1307,9076635854963142418601),(1309,134702725243055),(1310,1139548159443640499),(1312,1085489570215706822),(1313,1139543210903175344),(1315,139101174472872),(1316,105563720712225),(1318,1017936123144822954),(1319,72845971922998924680749198),(1320,139104395690160),(1322,122059751006406),(1323,139104395927756),(1324,103366643605651),(1325,108862389870731),(1328,12987052816778589241376),(1330,1040453573270691975),(1331,1085494518689120457),(1332,1108012515215155369),(1333,8302034746649475555481),(1335,16779108567),(1336,16980435159),(1337,8302034750498034417817),(1339,1135044010798751913),(1341,74357461270437934805598358),(1342,1085494518890561751),(1343,102814471741486),(1344,37783396371375504784556064),(1345,132506721837201),(1346,136904701624507),(1347,16711868617),(1348,1121528814004240556),(1349,9335174032858675609781),(1350,4990047234383469608629616620806231),(1353,842273747645841542),(1355,9187586561773535764649),(1356,1103488024195801248),(1357,37783396411922746716946464),(1360,137455665397943),(1363,1121523865061097655),(1367,563003285641371696),(1368,131956832206944),(1369,137454121509003),(1371,1711436585126035515),(1373,139104395853993),(1374,9298275989428407902297),(1375,1085463728873414798),(1376,103366643802266),(1378,8892272006913349509262),(1380,1085466477988216974),(1381,968361341193633926),(1382,118208171532426),(1383,8486322025257252274310),(1385,75566387031512915113230478),(1386,1135012665723953216),(1387,896312544523829383),(1389,1085463728604979342),(1391,9076883573835046453419),(1392,37783396371375504717447200),(1393,2398328957001978265617),(1395,102815008776326),(1399,869298094524981421),(1400,1049465169229701254),(1402,1040428282691272873),(1403,1126003273486385299),(1409,75566054927062595481624730),(1411,1135012671898673324),(1412,1135012671898673329),(1414,67103131445364080509722713),(1416,98416425255046),(1417,1108003717578481799),(1419,594281042588206540237015482510),(1421,1040432681274695830),(1423,1022419382344016041),(1425,1396148323836420134),(1426,8523395679379327803539),(1427,74962256293718160435437736),(1428,14966702233),(1429,968376734960574611),(1430,1108012516490420390),(1431,127008761372838),(1432,8523413693779313803398),(1433,968380033428299918),(1435,86742825904327641916506138),(1437,129757808771242),(1439,1040432681274704047),(1440,1117024664487215319),(1444,6899906538516784431238),(1445,87421443301514),(1446,127007552954503),(1450,9187586566722411757744),(1451,1288131750157082646),(1453,1035947225669755014),(1454,16980558049),(1455,136905372827849),(1456,137454121754794),(1457,12617969311018801094687),(1458,106114214731921),(1461,26296202859679909463449614),(1462,76170628670472686065549516),(1463,8191142586633432539271),(1465,87971601760391),(1467,1126006022265495725),(1468,139104865444013),(1469,37783396411922746649837600),(1472,968374536944050327),(1474,1126002723596443818),(1475,101716571013289),(1476,999886538719502471),(1478,130304208887976),(1481,139103388950701),(1483,8264857502583775559738),(1484,136349643186265),(1486,139104396050608),(1490,16912228445),(1494,16913244361),(1495,16913268829),(1498,96768768532615),(1501,132503232192687),(1502,1121528814205984944),(1503,1126032413161808045),(1506,1121531562716274869),(1507,1966127),(1508,1067480117562171565),(1509,132503232192657),(1514,139104597409980),(1515,1117024664621359272),(1517,10604470407),(1518,123708615549073),(1519,102816082632846),(1520,9150548933144977547322),(1526,1067467474185052302),(1529,9076635854963142459558),(1531,8892344075503443116185),(1532,132504104632497),(1533,9187577554575287656620),(1536,128104850071694),(1537,576949579732933284546512797830),(1540,1008925627905581208),(1542,1049437680969285774),(1543,128106460790951),(1547,1425511),(1553,9335169526510940274862),(1556,614086269754220192650973413528),(1559,1950076232918024206),(1560,83568722436119),(1561,100616052662407),(1564,86871620321313),(1570,11745247375),(1572,824254950485975175),(1574,96768432914478),(1576,1035949974448357515),(1580,86871821705354),(1585,106115557187752),(1586,139103321710745),(1587,1085468127255675049),(1589,1121531563320287401),(1591,1126036811141275807),(1594,132504104607790),(1596,116010692018355),(1603,9224286370945775779998),(1613,9224218816401475289258),(1616,1108004270019068054),(1619,963857191877664907),(1620,16980222122),(1623,1040432681274720431),(1628,1040437628540108969),(1629,96218677297298),(1630,1040437629345456297),(1631,1121498024323219628),(1632,136901614297260),(1633,614087780911395617997314596928),(1635,1884207),(1636,83572548182049),(1637,7896044219949998620695),(1638,1126024166623232143),(1639,132506721845393),(1642,1400667868462891030),(1644,1103504516803125429),(1647,9261387045016817623193),(1651,1085463728806281351),(1652,10551749296938616569873),(1653,1013416029702013070),(1654,1824026575072108616),(1655,1837537373954220104),(1663,1121498023584923801),(1664,9076635854963142344851),(1665,96768768688267),(1667,1121530463808970936),(1669,137455128387754),(1670,1139540460647653546),(1671,93469629595694),(1673,4888617825280942901733359482241056),(1674,1139543212044017839),(1675,1085491219751231641),(1676,1121528813869965457),(1678,101716906573991),(1682,19647258443769187041280026),(1683,1139543209292456105),(1685,1139547061005811892),(1687,132506721984657),(1689,299616551934913580619228512281),(1690,9187491980683266064544),(1692,126456319918127),(1693,1013431976714698841),(1694,132506722246832),(1696,1126029662772125869),(1697,137452510912685),(1701,833266548458487961),(1702,101717107900569),(1703,114362498146449),(1704,1085497268072161425),(1706,1107989424464371878),(1707,139104932839607),(1708,8892199941622327533721),(1711,131956831862838),(1712,102816149520430),(1715,96218677297287),(1717,76171550872552437655683226),(1721,1826846),(1724,1040432130646196270),(1726,12550758446),(1727,1966254),(1728,9335174020214291865753),(1730,96768433111086),(1733,70427898814747242390536340),(1734,596758430023418982762189094944),(1735,96218677321867),(1736,138553901154351),(1743,79169199677487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2521676 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e603180171491 0x45e12886ab04a5 0x46c08a882b09c9 0x132c05c80e70916) (w 0xf7c015800502c2 0xf7a015c01700c6 0x5c29b4063802e 0x38c265816102ba)) (q (w 0xfea05cc0170ace 0x11cc00140e78822 0x26c0f88036822b 0x2343754037812e) (w 0x122c046813c812f 0x5c04b408d802e 0x132c04684e88137 0xfb4177411b82c2))) (q (q (w 0x5640238139016a 0x23404d80e3131a 0x2e40b084cb0236 0x26e0b08156811b) (w 0x2d60b084cb09d1 0x121c46583d7006d 0x158c274802b02c2 0x26c0b084cb00e2)) (q (w 0xde04680b9082a 0xc04a856d01d1 0xc04a8929002e 0x1e6420584170f0a) (w 0x23601b80170112 0x5c0468415050d 0x29cc3cc408d806e 0x5c0b084cb02d6)))) (q (q (q (w 0x2d604680b48137 0x1c3a05cc7ad0e1d 0x2d41ef411b80e6 0x25205ac037002e) (w 0x2d42458017182e 0xe2c2658259006e 0x23404d848f090a 0x5c5248037016a)) (q (w 0x584294408d806e 0x5c06e8328812b 0x26e04685bd006e 0x1ea206ec27b0e1d) (w 0x2d4245802b0136 0x123c4638017006e 0x23426580b5090a 0xde00b80371492))) (q (q (w 0x23600b81011491 0x18c04680950dd5 0x5c1438063082a 0xac0248008802f) (w 0x58401b80171656 0xae1cf8042802f 0xde0d7828d076d 0x1d22021c2570e1d)) (q (w 0x440534063831a 0x1fcc5b184d90746 0x1fec5b5803d01aa 0x258c32e86910d0a) (w 0xe8c26c403d852e 0x12cc677847508b2 0x1ab400782c6811b 0x25606a86370fd2))))) (q (q (q (q (w 0x119c5788a9703ad 0x147a04dc5b9006a 0x21cc45a40a78d36 0x1d645578750816b) (w 0x2b0438741018e72 0x4fe137870e827b 0x1bac265847b0e89 0x60c37b41578ea2)) (q (w 0x2f7c38741638e1e 0x83451d85d482d3 0x55a0b5c6110c1e 0x18cc0054157898e) (w 0x1a5409686750c82 0x1ad20b8c6ed126e 0x1d540b884010ab6 0xbb42bd87010e5a))) (q (q (w 0x1d620bbc0350e72 0x55c176872d15c2 0xd40ab81770e72 0x32c3804177899e) (w 0x133c1a1875702ee 0x2b14507855282ef 0xfbc1f3841714d2 0xb542ad86b507d6)) (q (w 0x55c0c1c6110c1e 0x345460b41d3806a 0x1d540e984ef0ea6 0x263c0ab82ed0af6) (w 0x1d620bbc1770eae 0x74e0ab82ed1282 0x1d5c01a81770e72 0x13bc1f387b482ef)))) (q (q (q (w 0x60e2ad81830d6a 0xaca0bbc1770ea1 0x220c0b887e90802 0x5c40c1872c82e3) (w 0x1d14380871d0eaa 0x74c2bd83650996 0x132c37f81570dc6 0x60e173871c82e3)) (q (w 0x19e437683c90079 0x1cb4441865d0d22 0x1d6201ec7010e3a 0xf439c80690c46) (w 0x55c37f81710306 0x1d5c26581770e8a 0xf60fa8751099e 0x2e7442183ef1801))) (q (q (w 0xf20b8c55b120a 0x115a01ec6eb098e 0x1dfc32d86830ffe 0x28720c1c63b02ef) (w 0x31220e9c6730802 0x32bc05780fb043a 0x7d62658b1b167e 0x1b320fdc52f0e1d)) (q (w 0x15c59b83f3006e 0x1c3c10985550bf6 0x68c5ab88f5194e 0x14cc16b81cb09fe) (w 0x226451e83371aaa 0x3024487805f0772 0x6cc54585a913ea 0x132c0e786110c1e)))))) (q (q (q (q (q (w 0x32ba01bc03d028a 0x1eda02bc08b136e 0xe4419f853b126a 0x128c3ac858b13be) (w 0x95414584470822 0x14843028d07054e 0x2f1c01e84cb0c22 0x51426580570e1e)) (q (w 0x17e01e82f3039e 0x111c224835d0579 0xbcc295838b140a 0x68e01e860f13b6) (w 0x68c5aa82550201 0x73c30880090536 0x13bc0ab803d05e6 0x17c424860f0ffa))) (q (q (w 0x6cc17980370e5a 0x1d14065898f007a 0x1cb402f82f70996 0x263c3a280cb006e) (w 0xf426581b305e6 0x20443e681de806f 0x2c7c51b81c70e22 0xdc30881af05fa)) (q (w 0x25ca01bc4c7007a 0x148409182a7137e 0xf40fa870f178e 0x2e4c1c7405f828a) (w 0x6c4308805f09de 0x7d40e2405f835a 0x6c402f81df028a 0xe3a0d1c03d006e)))) (q (q (q (w 0x68c277821b177e 0xf4308860f00be 0x17e01b81ad0362 0x20dc201857f0ea9) (w 0x1641f7875109b2 0x72c23181170d2a 0xb740d8803d02ae 0x346436941a3931e)) (q (w 0x68c3878ae3178e 0x1d14065803d131e 0xaea0e2c2dd0996 0x305c10dc753177e) (w 0x17c0e284ef0ea6 0xde26380370c1e 0x18c4312866d0015 0x24cc32e87e9025a))) (q (q (w 0x1cb417182971106 0xdc06587390e3a 0x2e0ab84cb0e8a 0x15bc66c8d070ea9) (w 0x132c17980570e1e 0x6ca01bc03d039e 0xde01e8037038e 0x15e0a281a303e9)) (q (w 0x100c1f38d43142d 0x15c387856f0eaa 0x183c01b83430196 0x2d2201bc03d028a) (w 0xb5c65380fb015a 0x73c30882f30532 0xea02bc03d0996 0xf402b8cbf01a6))))) (q (q (q (q (w 0xee01b814505ee 0xec17c84ef0819 0x131c005803709de 0x1ce4458852e806f) (w 0x1c7437b86370cda 0x132c01b87450016 0x341c30a82a68077 0xae41fa88a880af)) (q (w 0x25b202fc20d0366 0x15c1f58c9b0a7a 0x132c30785dd0a2a 0x18442908bc5035e) (w 0x333c36940ad807a 0x1ce42e7825504b6 0x18f438e80ad036a 0xdc005803d0a42))) (q (q (w 0x1c3c5e381af0e1e 0x6cc0438440815b 0xec3878bc7015a 0x2b626580370dd2) (w 0xbd41f98bdf0365 0x2b401d82f681a7 0x16438a814a8077 0xcdc4538baf0eb2)) (q (w 0x183c100804113fa 0x6c426586e9007a 0x48c4f684de815b 0x6b4187803d178e) (w 0x2b4387806d0362 0x6c40d68751061e 0x131c01b800b0076 0xde00880008017)))) (q (q (q (w 0x222005c00b1ae5 0x2e263800b099e 0x184430783030bad 0x163201dc03d0996) (w 0x2f1c396870f100a 0x1a401d87010e3a 0x132c37f803d1442 0x7c0e8406d806a)) (q (w 0x27fc5af8b2d0a76 0x16bc02b82a70c7a 0x29dc01a84cb0c22 0x1c7200fc03d0606) (w 0x5d2056c03510ee 0x28b44b0834d15ee 0x2b4387872d041a 0xf4307801f178e))) (q (q (w 0x2c03687590e02 0x2b613f8a16803f 0x9ac5bb858d0e59 0x6cc0568bc70e1e) (w 0x29dc380871d003e 0x1bfc01e860f00da 0x133c265800b006a 0x1c7433c82c0803f)) (q (w 0xd345d7872d0846 0xc0c0ab881b04f2 0xaec01a803b007a 0x133c3a985710e1e) (w 0x6ca01dc01f0016 0x1d4c2b8870f0436 0x13bc01e860f03c2 0x21d42c6871c807b))))))) (q (q (q (q (q (q (w 0x34c4d781b304e2 0x132c01a86ff09de 0x165a036c03d0e22 0x1c4403680ad84d6) (w 0xec2678035007a 0x1eac263801f0016 0x2b2005c4c7099e 0x2c375401f806a)) (q (w 0xee0c186f68017 0x255c15382b51591 0x6ec30d864a807b 0x220c1b381dc80db) (w 0x19b404a861c815b 0xa5c13189f31a4a 0x352c5f940fb867e 0x116a091c00b0c22))) (q (q (w 0x48c106879b07e6 0x2fca091c60f0dc2 0x184416687350afa 0x2a4c4b741578996) (w 0x55c2c1820d021a 0x1ff43ce81230eaa 0xbc0e5898f0c1e 0x35401d410d8016)) (q (w 0x1d5c23c871d0e72 0x1d14005802f0e5a 0x1d5a01dc4cb021a 0x48e39c810d82ee) (w 0x6cc1f98bc91a81 0x20343ce82fb022e 0x72c005860f0ffa 0x5d61d28b2682af)))) (q (q (q (w 0xbc30882a302ad 0x1d120abc3150016 0xccc3ac41838d8a 0x1d5c39c86710fe2) (w 0x68e3a280d50246 0x1c720d6c2750495 0x132c0c181a38346 0x60a0ddc03b02ae)) (q (w 0x1e4c3aa41c58996 0x1c743ab8739038f 0xec0ab84cb0e8a 0x203201dc7510376) (w 0x55e00582ff11fe 0xf433283ef1229 0xf60058497035a 0x93412983f31a85))) (q (q (w 0x229a0ddc2030c1e 0x27f402f885307e6 0x11cc396820d02d6 0xd1c1b6405f8c1e) (w 0xb841e4857f0fae 0x10ac1d1875505be 0x1ce429784d509b2 0x19b43458b63077e)) (q (w 0x1bdc31d86370d06 0x133c02f872d0e3a 0xf426581570e8a 0x2c017803b0ea2) (w 0x5ae0ab871c80bf 0x1d641e380fb08e9 0x2c1528d810a4e 0xce41e641dd88e6))))) (q (q (q (q (w 0x1b4c12a840506da 0x1ab402c886f049e 0x19743f486250cda 0x80c0dd81b5058e) (w 0x1ce43aa81dd0366 0x265c0b580d5052e 0x1d14278800b08e6 0x27ca0ddc03d0996)) (q (w 0x19d432f8627015a 0x4ac096803683bb 0x51c35683bf0982 0x35431286850d22) (w 0x27cc19d836c806f 0x220c05682df05c2 0x19cc32e86670d46 0xa5c39c8755006e))) (q (q (w 0x8c40dd816b01aa 0x1d142e284cf09e2 0x1d4401e84cb02ae 0x2c017803b00be) (w 0xde26783df1ae6 0x2fb201dc5211505 0xa0428e8abf0c9a 0xbc039827b082e)) (q (w 0x13740d9403d8016 0x200202fc00b0f3a 0x14ac1aa40ad81aa 0x6cc1828a230bc2) (w 0x2c308823713c2 0x2efc559805e82af 0x2c017803709de 0x1b140d1405f8c1e)))) (q (q (q (w 0x133c265872d0e02 0x276c0ab805f0686 0xbc01b84ef177e 0x143a0b5c60f0016) (w 0x83417a83f311b2 0xbc267805f02d6 0xdc277860f0016 0x1f3c2bd870680bf)) (q (w 0x21220b5c6fd0e12 0xf202fc03700be 0x21bc30789db02ae 0xf6005802f00e6) (w 0xb6c492856d01d2 0x17c01b84ef099e 0x15b401e875c81d3 0x3a43ad84cf0f32))) (q (q (w 0x131c01b84ef00be 0x1864123872c806f 0x6b41ea88f50e3a 0xdc01a84cb04f2) (w 0x2b4c48883f8807b 0x6cc1a680b3190e 0x1a41068b77197a 0x17e01b84cb0c1e)) (q (w 0x129c2398d810389 0x9dc3ac868b0366 0x82c31b827104d6 0x2c47a8b57048e) (w 0xa5c26586190ea2 0xdc01a871d0e5a 0xf40a2805f0eaa 0x238c43781b2807b)))))) (q (q (q (q (q (w 0x2c193827708da 0xdc01e8161026a 0xda01ec4c7028a 0xf4594405f88d2) (w 0x18fc396403d8016 0xd46ac83370c32 0x5142658a4d03fa 0xf4277803704f2)) (q (w 0x206a074c00b005e 0x3a41b081b3060e 0x7c4ed815702e2 0x9e401e84ef0c1e) (w 0x3a6005802f006e 0x87c421830b15dd 0xd44a181b3171a 0x238c005802f04f2))) (q (q (w 0xbc13c8b65032e 0x4d407441578016 0xf40a2803702ae 0x6d4666825281d3) (w 0x196c18e80ad03fa 0xa5c31c863b0cc6 0x23d44d78d5f12a2 0xdc01a87450c1e)) (q (w 0x2c017803d09de 0x6ca074c4cb01d2 0x1c4c4718943043e 0x58409a832704ee) (w 0x55e005802f006a 0x13bc47d81af01a5 0x2c017805f006e 0x13bc034854080bf)))) (q (q (q (w 0x3a402f800b005e 0xdc01e814502ae 0x133c38084c70996 0x1d5c17281048017) (w 0x45c58d402f8e3a 0x1eba01bc1cb0116 0x3142fb403d867a 0x22e0a2821880bf)) (q (w 0x17e47a805f16ad 0x34e06288d11619 0x1bac5cc82ed1501 0x7bc3db40e98eae) (w 0x2412a80c5041e 0xa8c59f8b1b1a02 0x4160e585bf1a9a 0x27c4336863700bd))) (q (q (w 0xcfc08286eb05da 0x72c50a82170eb2 0x2c3ab872d0b7e 0x41600586a680bf) (w 0x10d44df88c108c1 0x29f20abc5e70006 0x1d120b8c4130902 0x2c50a4197822a)) (q (w 0x1e144308a548347 0x2c37a81ad890a 0x1d440d680e88377 0x2c001839902e2) (w 0x27cc3c085c6835b 0x163c2c582550a32 0x246c2e341c58b42 0x1af433a877f13e6))))) (q (q (q (q (w 0x7142ab85f10d82 0x1b140e2c5a1067e 0xcfc3ab81ad0e8a 0x8d434a41e18e5a) (w 0x100420b8a610da6 0x1c3c3ab875103c2 0x1cb419f81ad0e8a 0x1b4c59b8ce883c3)) (q (w 0x11f437589c511ea 0x1d140f08413038a 0x1cb419f8757035a 0x4143ac805f0e1e) (w 0xbc3a2405f8e72 0x1ce43968157005f 0x11cc3c6410580be 0x6b60018b2f144e))) (q (q (w 0x195c54081150c31 0x1cb40828759067e 0x1d5c02f871d05ca 0x20d202fc08b0e72) (w 0x20d2045c0371702 0x2f740ba80730a92 0x22e039808a820b 0x11cc23c80030e89)) (q (w 0x15ea0f0c57b022b 0x340416e883701a6 0x16403f80790012 0x80c07c40d38016) (w 0x9a4069883504a2 0x72c3aa85bf0da6 0x314435892281a7 0x1cc3a280370d8a)))) (q (q (q (w 0x15bc38780d30116 0x17c3ab87550ea2 0x32ba045c00b0e5a 0x17c414a8575128a) (w 0x1a7c401877f0b32 0x27cc336866f0ce2 0x1d64134833f0b42 0x4145ae84eb0da6)) (q (w 0x1d542b7870f02ea 0x16fc396808b0eae 0x65c2bd408b80be 0x1d4438e879305ca) (w 0x22c02f87570eaa 0xc1cc840681a7 0x186444140f98016 0xdbc33680f90fd2))) (q (q (w 0x41638e875504d2 0x1b4c0398291005d 0xb942b7870f020a 0x1cb43ab87550e3a) (w 0xbe02f808b01a6 0x1cc40682f1022d 0xba02fc70f0396 0x299a017c73902ce)) (q (w 0x26cc393408b8016 0x2992069c4791536 0x15bc36441058016 0x1c7417281ac822f) (w 0x72c680800882eb 0x33b405341978b7e 0x1acc53085c7074e 0x2b2053c4790d2a)))))))) (q (q (q (q (q (q (q (w 0x1fa404a861b136a 0xdb4692866d025a 0x25fc3874095852e 0x12b447a86b0835b) (w 0x6cc2c08899066e 0xc403f8ce70726 0x1d143ab87510d8a 0x308c5df8a150b82)) (q (w 0x1c7400584ef0bce 0x19b4199875680ff 0x23d418e866103df 0x7f4396807f052e) (w 0x1fe01784ef079e 0xab207bc5c101ed 0x179c49641f58b82 0x1fa433087a08403))) (q (q (w 0x1fc0178848841b 0x11e4175407f8eb2 0x2c01881f50e8a 0x19b427b8790842f) (w 0x1c7417287f100ba 0x85c19f85a10ea6 0x1cb43ab802f00fe 0x295c05a405d8ea2)) (q (w 0x1742f3807f8aca 0x28444140b5805e 0x86648c8118842f 0xbc42480b50eb1) (w 0x138c212819e816b 0x219423984ad09ca 0x16840a282a915c2 0x71210dc00b067e)))) (q (q (q (w 0x104c10fc00b1a76 0x19bc40185f3095a 0x88619f85a113e6 0x3142268d8b0a69) (w 0x19045ab84c3175a 0x155c2ae85f10d82 0x163c10f859108e6 0xcfc2d085ed038a)) (q (w 0x884209825505ba 0x17405a872d0436 0x2b8210dc757005e 0x1cb419f821b1a26) (w 0x2d402e87570b42 0x146a02ec02f1092 0x17439c40b5895e 0x1ecc1d788c880bb))) (q (q (w 0x1fe4387421b8ab6 0x89630f808c8443 0x172113c145072d 0x6439d416782ce) (w 0x9ec56d885b013a 0xa1c20b870f00e6 0x1d0439e85170ae2 0xbc02e816102ce)) (q (w 0x282200cc00b028a 0x187433e405d8016 0x59e0058d56813b 0xe2a114c00b0c25) (w 0x874528423593ce 0x87644583cf0f9a 0x2a8211bc48d13cd 0x76c036424b8016))))) (q (q (q (q (w 0xa5c441812b058e 0xc24188c680db 0xe0c4da424d8016 0x10ac1d180150792) (w 0x1fdc22c84d909aa 0xf2404e831c802b 0x257c11e81b70746 0x1a2c056845909b2)) (q (w 0x10ac331865b0d06 0x1fdc31c863b0c6e 0x11e414b80d50d5a 0x2b40ed8014813b) (w 0x18dc32d86830d16 0x354356890d0c76 0x1a440474015852e 0x1b4000865d011f))) (q (q (w 0xb1a000c12b025a 0x3e007801119aa 0x18ec2ca877f0d75 0x35435687f7121a) (w 0x44a8401185ce 0x5402c800f10d6 0x1b14005829701aa 0x1d140fb87550ade)) (q (w 0x23c351400189a2 0x1cc214859d0da6 0xc2398797124e 0xeca007c56f0e1e) (w 0xc45e87db00e6 0x1d642d08756802b 0xb1c32c86a10b32 0x32e45eb8795036a)))) (q (q (q (w 0x27043ba80150a92 0x28544b3800f018a 0xa5c3aa856f0e1e 0xe645a0871d09d6) (w 0xd400085bd0006 0x1cb400584d109e2 0x2d5c5d788f88003 0x23d4123400f89a2)) (q (w 0xefa00ac0d504f2 0x105c34283fd071a 0x16c16386d30cba 0x1d5c04e8059047e) (w 0x2c14b80d5028a 0xd400a870f0d8a 0x1d1400081f709a2 0x14ec15740158e5a))) (q (q (w 0x1c59880831482 0x249c3ef8249087a 0xc2de80350f2e 0x3a003c00b0732) (w 0x514003800f818a 0x4001815708e6 0x12c2554007802a 0x2134493843d10c2)) (q (w 0x9e4007800b0006 0x42688157000e 0x600a800308e6 0x35414b820b0eb1) (w 0x1d1407c8750800f 0x1bac47a80c8801f 0x1d5c3a880070fa2 0x1cb400081f7001e)))))) (q (q (q (q (q (w 0xa5c00687588003 0x1e24617400d8ea2 0x7da007c4d90d2a 0x42db8a15001a) (w 0x7da006c72d0016 0x1d142db8a15000e 0x2c000800d0886 0x9dc09a40018e5a)) (q (w 0x2003c1610702 0x1054081400d8586 0x1b3200ac0730952 0x54022404b82ca) (w 0x400681611afe 0x1640928758802b 0x104c11684e70206 0x5c3a280d502c2))) (q (q (w 0x2c01a871d052e 0x3400a8001008b 0x20e144815080db 0x1b4025c1610096) (w 0x60008015001a 0x2c1ff8ad7159d 0x560008848801b 0x2c20b8073149d)) (q (w 0x2c04d8a0080db 0x2ebc2ad84e0811f 0x136426b8473011e 0x1641288a4f0802) (w 0x189434887450292 0xd412382c101aa 0x23d4000801504f2 0x26e01a871d0016)))) (q (q (q (w 0xa5c0a285710dcd 0x54277821d0e1e 0x26c0d080010136 0x26e3a88001006a) (w 0xd413c806d05b5 0x26c00a800105ee 0x6cc0368844813b 0x51413c801f11c6)) (q (w 0x1d6c60b803502c2 0x54000809b013a 0x2b7c0a1401f8e5a 0x104c01a82791a7a) (w 0x7da04dc00b0c1a 0x542098a6b0142 0x253204ec00b003e 0xb1c19b82dd047a))) (q (q (w 0xa5c40e8217063a 0x18ec331865b0e3a 0x29ac04e81470c72 0x23d401a801f0826) (w 0x27600580150e5a 0x2cec13f84c50425 0x15741e0809b0b1e 0x4277809d13b6)) (q (w 0x600a801f0826 0x400f80450095 0x2c5144001802a 0x5cc4718d1c802b) (w 0x1cc13b825110de 0xdd4004401f8462 0x4380404584ae 0x238c69381b28097))))) (q (q (q (q (w 0x288461182790702 0x13bc02a871080e7 0x14344b340558bce 0x169420f8a03009a) (w 0x1366bf800b0bce 0x2c50a803500aa 0x103c2d3409b8096 0x13ec0b787b306ae)) (q (w 0x14c2ad807309de 0x1ce0058a150136 0x169412b83750271 0x27601a87110137) (w 0x1efc11785451179 0xf6a050c00b0b7a 0x280c004831b0fc2 0x2552056c00b04ae))) (q (q (w 0x1a5c07e86350a8e 0xd405080ad0c1a 0x57412b85a50462 0x238a050c00b0102) (w 0x28453b81b30c06 0x169404082570d52 0x2b604e80a19afe 0x11413c8bb502b9)) (q (w 0x32600580350102 0xdca07ec0ad05ee 0x20413c86a908be 0x296c5928008824b) (w 0xbaa095c00b0732 0x4b639687570d8a 0xd540d941458e8a 0x1f545fd85390c8a)))) (q (q (q (w 0x148431e84d303a2 0xd42db8a7712f6 0x5143ac41478016 0x51c3a8804b0256) (w 0x2b407e81250256 0x2102095c04b00e6 0x4220a2c65f0c4e 0x1cb414b81450d2a)) (q (w 0x3140ad8401023e 0x2dcc03e83c30e8a 0x1c3c09589e90e92 0x12c05680fd024a) (w 0xd438e800b00e6 0xb40d8862080e7 0x2a641d4402d8016 0x14c4258a470366))) (q (q (w 0x2c010815e815b 0x1cd425b82668043 0x1d4a07ec7330e6e 0x17e2084c00b12a6) (w 0x4ae3ab86eb05ce 0x1d1c25386950cbe 0x15b439681090e8a 0x1d540398191031a)) (q (w 0x42450488488213 0x225407e41098016 0x11cc001877081fb 0x212458b8002828b) (w 0x197409541478016 0x4ae3a287470cf2 0x15bc3878081028e 0x3f63aa80fd174a))))))) (q (q (q (q (q (q (w 0x190a0a3ca870499 0x220c16385a303b6 0xc5c01f85f30ab2 0x1bac1a08ab7019a) (w 0x199c35f82970eb2 0x1d1431786790cba 0x2043968849028e 0x1d545d2856f0e1e)) (q (w 0x6440c6810901fa 0x3f63a880730096 0x3032084c8c30e1d 0x9e41ab8b9d0102) (w 0x13bc083c21d020e 0x52602580fd00a6 0x293c18b84010d8d 0x9e4403808103fa))) (q (q (w 0x15c425b83410e1e 0x22543b88abd052e 0x1cc0c680fd006a 0x1684372415f8016) (w 0x59639b8735096e 0xb9c2e684f71645 0x197c37a87670eda 0x5be347877f0d2a)) (q (w 0xb04004811f059d 0x15c4387827906ea 0x59401a86910ea6 0x2e9426a417393d2) (w 0x4b40b7417382e6 0x5cc3a28ba509aa 0x5240b280fd02be 0x4b6039804b031a)))) (q (q (q (w 0x57e17b80811431 0x11cc41d818d011e 0x1cc025818d01fa 0x75c0af408f825a) (w 0xd42dc8c6b0042 0x1cc025818d01fa 0x13e4163412d825a 0x1d4c37580cd0422)) (q (w 0x19e4345865d0cfe 0x1cb414b8ba509aa 0x634047812d0e8a 0x23e0a480730096) (w 0x13ec30487f512e5 0x28544258107148e 0x2c02985e70ab6 0x14613c8050820f))) (q (q (w 0x167445e842902a5 0x14459884eb0a8a 0x2e9426a868b0d3e 0x1efc1cc81450042) (w 0x13c40c680350b7a 0x59414b812b0016 0x23c0838ba5031a 0x8607e804b00e6)) (q (w 0xddc13f80570365 0x151429c808b177a 0x16dc4bd8209139e 0x84290829f14ee) (w 0x1cc0c68035020e 0x2c02580fd011e 0x14600583fc8043 0xffa039c00b09cd))))) (q (q (q (q (w 0x2c1fd408f8016 0x41e005815c81fb 0x56a095c00b02b1 0x2c405412d8016) (w 0x54e005883e8293 0x25ea0acc00b1255 0x2c4ac415b8016 0x57e0058a5482bb)) (q (w 0x268a0b2c00b04b1 0x2c5b6416f8016 0x63600586ae82e7 0x2e220d0c00b16dd) (w 0x2c58141b78016 0x76e00588ee83af 0x300a108c00b18a1 0x2c30b42138016))) (q (q (w 0x8be0058bf6842f 0x1dda123c00b12d1 0x2c61442498016 0x93e00588e6849b) (w 0x2272128c00b0f15 0x2c01842538016 0x95e0058a408063 0x44212cc00b1421)) (q (w 0x2c3c141118016 0x98e00587c884b7 0x262a133c00b1985 0x2c1ca426b8016) (w 0x9c60058a8484df 0x42a13ac00b1401 0x2c067410b8016 0x9e60058680819f)))) (q (q (q (w 0x1f0a13dc00b09a5 0x2c501427d8016 0xa06005894e84ff 0x1caa146c00b0785) (w 0x2c42d428f8016 0xa660058d348523 0x29aa0cec00b0339 0x2c4b3429b8016)) (q (w 0x66e005819a853f 0x27ba151c00b10cd 0x2c3dd42a98016 0x39e00580e6855b) (w 0x1d1a005c00b104d 0x13d42e44145828a 0xabe14b85a11646 0x26a010c0210ea1))) (q (q (w 0xace3888195006a 0x105425480710205 0x9dc38742b5832a 0x104c0f4890484ef) (w 0x23220f4c0010e0a 0x1ee43d88a570832 0x7a62ad81e9032a 0x91c039815d0985)) (q (w 0x5760ca84130242 0xade209827b0531 0xae60258195093a 0x65401a804d0345) (w 0x1c3a026c1950142 0x8c40e840a1837e 0x746107870e837f 0x1c3a101c2030e1d)))))) (q (q (q (q (q (w 0x1ec38741cd839a 0x83e118828a80f7 0x1c3a0e5c1cb0e1d 0x1bc387407580ea) (w 0x1e603c870e80df 0x1c3a040c0810e1d 0x70c3874245848a 0xa2e118885e8387)) (q (w 0x1c3a01cc2310071 0x237438742bd914a 0xb0e453870e8583 0x1c3a163c9750e1d) (w 0x59438742c99152 0xb36567870e82cb 0x2cc2167cb130e1d 0x2bd438742d58462))) (q (q (w 0x6860d0870e85af 0x1c3a16ccbbb0e1d 0x1e6c38742f1970e 0xbde622870e85eb) (w 0x1c3a17cc8190e1d 0x22b438742fd9372 0x84e109870e8603 0x1c3a181cd8f0e1d)) (q (w 0x93c38743059ace 0xc1e1188c22849f 0x872187cc670e1d 0x8c44d6421d8462) (w 0xc765a4870e8623 0x1c3a18fc7130e1d 0x2b2438740c7818e 0x50e0a1870e8643)))) (q (q (q (w 0x1c3a193c5050e1d 0x2acc38743298b4a 0x296052870e8673 0x1c3a19dc9bb0e1d) (w 0x340c38743418c0e 0xd1e354870e8687 0x1c3a1aac80d0e1d 0x19438743579976)) (q (w 0xd66292870e80cb 0x1c3a1aec2310d11 0x8c43e9427d84fa 0x9fe13f870e86cb) (w 0x1c3a140c2810e1d 0x258438743678866 0xdbe3b9870e86db 0x1c3a141c2310505))) (q (q (w 0x8c406043718b0a 0xdce42a870e8183 0x1c3a1bbc8f10e1d 0x1584387437d8776) (w 0xe064aa870e86ff 0x1c3a139c2730e1d 0xdd4387429f853e 0xe0e31a870e86eb)) (q (w 0x1c3a061c0c30e1d 0x165c387438f8a1e 0x43e087870e8727 0x1c3a154c2310551) (w 0xf84387434f869e 0xee01d870e872b 0x1c3a1cbccb90e1d 0x2c387426d84da))))) (q (q (q (q (w 0x19e033870e8017 0x1c3a18cc3190e1d 0x8c40164125824a 0x1b6036870e805b) (w 0x1c3a0a7c14f0e1d 0x65c3874037806e 0x116022870e832f 0x1c3a082c1050e1d)) (q (w 0x1c387400d801a 0x7e00f870e800f 0x1c3a064c0c90e1d 0x26c387420d841a) (w 0x15c400f82da8137 0x1c0c010870502c2 0x170c114401f8002 0x23c2a58017006a))) (q (q (w 0x41c01180251a1e 0x58401a8081008a 0x8e3a5801f0042 0x68a03bc0770421) (w 0x8400b80350b86 0x163c11583608423 0x105c14489a511c6 0x8c2b880c88463)) (q (w 0x32600f802102c2 0x5fe3ad817f0dad 0x840b082310192 0x26a011c2110046) (w 0x58402a40c9806a 0x8c510801f0042 0x840b080c88047 0x8c404e4055803e)))) (q (q (q (w 0x7c010802302c2 0x7c2b8817e803f 0x12d200fc0550042 0x1c2c360813b096e) (w 0x1b7c19b837d06ee 0xb6c0bd8277063e 0x1eaa011c29702c2 0xb7401187090616)) (q (w 0x437d8703000e 0xd1c0d940018042 0x9cc13b806f11c6 0x8e16d8750800f) (w 0x40b0801f000e 0x8a000cbc70042 0x58400080ad0462 0x60fb801f0042))) (q (q (w 0x13400040078566 0x572003c04b000e 0x12c003800103d2 0x20bc2ae8816803f) (w 0x8bc48c85031182 0x104c12380730f7a 0x22bc1c889468043 0x8412685230116)) (q (w 0x2d3423b802d037e 0xd407c8413024a 0x1c00f8001032a 0x400382b90096) (w 0x400c87008003 0x7e0008516800f 0x8e17c811f0079 0x15ec3a2877101c6))))))))) (q (q (q (q (q (q (q (q (w 0x2ac415d87630f26 0xb9400389af0e96 0x1143a48186805b 0xb40b0874b1562) (w 0x125415f8007003e 0xb60008738803f 0x314025c11f05f1 0xa5c441820d009b)) (q (w 0xccc33687e90e5a 0xb4040801705ca 0xafc2f382290b86 0x1c00f84ef060e) (w 0x68402240558eae 0x27610d82fc8117 0x2b623c8d8d14c1 0xcf4314804d0f5d))) (q (q (w 0x32639b804d85ca 0x38e19e8baf1365 0x1c01680550191 0x1dfc15787528193) (w 0x19b433887e90d3e 0x32439681258fe2 0x34e2064c02d05ca 0x1540648d91024a)) (q (w 0xaba02ac02d05ca 0x19c43f4869f0efe 0xb2064c7f10cda 0x20f2092c0550302) (w 0x4ee2b381610502 0x154092875b0ae2 0x1d5c00f80070002 0x179c03f879e803f)))) (q (q (q (w 0x32438540558e0a 0x1c1437d801f00aa 0x400c87cf0dfa 0x15c4000834f057e) (w 0x15600080190e0a 0x212403fc4130139 0xd72064c055003e 0x21cc3a58a250826)) (q (w 0x15400f80010192 0x40e08180728193 0x1cb2092c4130102 0x57602a802d009a) (w 0x1cc123845d0985 0x331c0ae40738826 0x58415f809a82bb 0x49202ac05502ba))) (q (q (w 0x1054081409b82c2 0x1520bdc071024b 0x447040558e96 0x5740b0807282ff) (w 0x1d5c00f80550192 0x198443e82f8803f 0x27c432b866d018a 0x41a74055867e)) (q (w 0x576100814c8193 0x3207ec53b01f9 0x361e2807903a2 0x10241e0824f0b1d) (w 0x270411041818aba 0x5b437541878012 0x54e0a981868343 0x54c38081a10059))))) (q (q (q (q (w 0x16e411b838b0eb2 0x21240c0872d02ba 0xafc277800d003e 0x163c122805082a7) (w 0x135c2ab84010f1e 0xa5c10541878bea 0x61a0d0c74501aa 0x199c33086910d6e)) (q (w 0x7f418683170036 0x1d640d087008037 0x212439684ef02ba 0x2a220a9c153003e) (w 0x27842f085e30b56 0x4fc1c941878dd6 0x27840c382348343 0x195c16e86eb030f))) (q (q (w 0x5b638080d502da 0x6a0a9ccc702a5 0xb34054854316be 0xbe441881390602) (w 0x22c44f08b4b175e 0x1ce43a8833f00aa 0x6041ba80810002 0x1cb43ac82970342)) (q (w 0x5740a982bf0b72 0x6e00f884909de 0xe2c076842f1941 0xb3c11b89dd0012) (w 0xb8c0c388b0837f 0x61e39c805505ba 0x68400d87590e5a 0x57415f80010302)))) (q (q (q (w 0x54c00f884909de 0x22c0c2401b998e 0x1b2045c1610f32 0x126a036c08b01ba) (w 0xafc424806d0ae2 0x2d5a00dc01b0002 0x1c0433380d50c4a 0xcfc036c423103a)) (q (w 0x1d1439687390eb2 0xa640b0814d0b72 0x212400d81810826 0x9a045c001003e) (w 0x1b44998745018a 0x178416e872d052e 0xb4447a844b087e 0x22c4f387010716))) (q (q (w 0x58446788b5029a 0x6c20981810532 0x9e000801f1092 0xa34036c831017d) (w 0xe842dc81be8117 0x9c17e8bad0116 0x53420982bf001a 0x7c0c088cf116a)) (q (w 0x6e66388490036 0x195a00fc3370751 0xdaa013c2e3019a 0x354105408b90fe) (w 0x1c0c23c816a82a7 0x5ac381415d8e12 0xb3c565837e82d7 0xe64239829f02d6)))))) (q (q (q (q (q (w 0x1d5a0b5c5bd0006 0x1ce43a28751038e 0xbc15f816b0002 0x6a0b5c0010036) (w 0xf20dfc16b01f2 0x1c2437d86fd0846 0xf6000801b005e 0x734182854b04fd)) (q (w 0x71e0218009020a 0x1bca011c0c50045 0x1db46328629019a 0x1ce42358055009a) (w 0x5ac000803d0e5a 0x32401ec1bf0e8a 0xb1c1b98342809b 0xca40e3804f03a2))) (q (q (w 0xf40b0801b009a 0x1d143e280ac807b 0x1362ad81570666 0x195408a8ae10e16) (w 0x1bf437d82bf0e12 0x13e000801b005e 0x19440e081a903fd 0x4c056c61b0c96)) (q (w 0x49c3f486610f4e 0x18a43d7866d0252 0xbc38040c98d26 0x1f9a066c0010036) (w 0x13439b85a105a2 0x1cbc39a87290e36 0xf4000801b057e 0x35c06880ac809b)))) (q (q (q (w 0x198419e8629007e 0x29c433687450fd2 0xb9414b84f10666 0xfc16880c8807f) (w 0x400d84f105ca 0xb40268297007a 0xf4000813b0eae 0x8c441403f819a)) (q (w 0x1ce4199866d0fd2 0x159452b87b90f0e 0x322011c2bf0bce 0x8c168873905ca) (w 0x1cb414b801b09e2 0x401e80cd007e 0x5f436e40238eae 0xfc04d8022809b))) (q (q (w 0x2f1c011c03d019a 0x189c1198368807b 0xfe19f86750cbe 0x8f42cf801f062d) (w 0x198434f87a70b32 0xa5c199866d0fd2 0x8742758757003f 0x8c01e872d005a)) (q (w 0xbc02787028137 0x1a72027c0010036 0x1a7c18d859d159a 0x223423f866d0802) (w 0x32620b8d4e815b 0x1d840dd80ad0dba 0x5d423984eb15c2 0xa5c15f80030732))))) (q (q (q (q (w 0x38c3b040ad85ca 0x1a942cd40cd8e8a 0x2b8432b803f08aa 0xb940568745019a) (w 0x8c02782970036 0xf4396809b0eae 0x64c1b2404f805a 0x7a04dc413045a)) (q (w 0x219200fc21d09d6 0x168419f821f095a 0x1cb400f84130eb2 0xb401e802305ca) (w 0x1d4200fc757009e 0x6c00f83df06b6 0x295c3dc404f8002 0x132056c5e70aca))) (q (q (w 0x5842b9881300e2 0x1acc04285ca809b 0xb9402685a1007e 0x58405687010e72) (w 0x40c03884b8807f 0xfc3a087090826 0x7c0b0804f0e5a 0x400d802f007a)) (q (w 0x17400d401f8046 0x56c00f4023803e 0xf60218008805f 0x252017c02f0035) (w 0x1674046842d0af2 0x1a1c34a86a501f6 0x22c0ee82df05c2 0x1d143aa87010c32)))) (q (q (q (w 0xfe19f8297057e 0x1d643a884eb09e2 0x142c2a8404d8e72 0xc0c1e2829f00ca) (w 0x9740d9404f83a2 0x1d6401386eb00cb 0x16dc0008739010b 0x236011801b003e)) (q (w 0x14404c8a8d0201 0x95414980930632 0x2468786490086 0x19404440958102) (w 0x277c1c58095011a 0x15142a580c70702 0x7c0f687450b6e 0x15ac017804f057e))) (q (q (w 0x1cb4000801b0046 0x277c042838a805f 0x16dc0268739018e 0x199a042c1ed0e8a) (w 0x26418b8a8d0cf2 0x2ebc626887103fa 0xc64139809305a2 0x241c884270086)) (q (w 0x21416080810212 0x7c0f687450b6e 0x8c2b5804f057e 0x41439682970002) (w 0x192042c01b005e 0x46c07389e1132e 0xf42db87990112 0xbc082808502c2))))))) (q (q (q (q (q (q (w 0x7c00d8001009e 0x3a017c0230ad6 0x11cc24880590802 0xc0a387db0ea2) (w 0x3e00f801b057e 0x1d4401f80fb0875 0xf63a287550eb2 0x1ce406381b3054a)) (q (w 0x4380800f009a 0xf0400f801b09e2 0xfe011802f0e5a 0x22c469280d90095) (w 0x1b4c02a833f04d2 0x1d6400487550e72 0xfc0408279009e 0xe2401180010e5a))) (q (q (w 0xbc1e0810502ca 0x40b2883d0036 0x33fa017cbc7005e 0xfe4f082a7132e) (w 0x439c816d0eb1 0x1d1413d80230b6e 0x6c017801f0412 0x61c3ac404b8e5a)) (q (w 0x16dc000872d0096 0x7c104827b0046 0xec41e801b005e 0x7c017801b0002) (w 0x1ce401386ea8077 0x1cb43a2803f0eb2 0x8c000820904f6 0x12e00d801f005e)))) (q (q (q (w 0x1c406080fd12d9 0x2240c28ccf082e 0x5c290827b007e 0x4017803b0096) (w 0xbe00f801b057e 0x2041f4800f0e01 0xe640a381ed02be 0xf2007c01f0036)) (q (w 0x1d1414b808b05be 0x13c43ac8701067e 0x8c007872d005a 0x19dc17c400f8036) (w 0x3494336811f0fd2 0xcfc12a81b513e6 0x2043ac86491a1e 0xb43968297001e))) (q (q (w 0x2f1c01780230406 0xee5d78a12801f 0x1cb401687590ea2 0x8c00d801f001e) (w 0x9b408d8c4c801f 0x1d441ad82030f32 0x3c017801b0002 0x100c20b883c807b)) (q (w 0x7c000803d178e 0x3e007802f0036 0x1c02017c0230eb1 0x110c3a2802f02a6) (w 0xa5c00d801f001e 0x337c375402f8e5a 0x1d64013805505ba 0x1cb401782290e72))))) (q (q (q (q (w 0x1d1401185b70002 0x6c00f800f0886 0x41d84027978e 0x419581c8805f) (w 0xb1c60789e4807b 0x233c09c8507053e 0x2e00580430652 0x15bc412817d0db1)) (q (w 0x58401e87390016 0x8c2db8001004e 0xafc00d801f001e 0x3c00f801b0066) (w 0x3e037883c8017 0x15e435c85770f8d 0x274200dc33f096e 0xa4200fc3850a06))) (q (q (w 0x99a011c42501ba 0x9e000873b1062 0x218c3a680e506a9 0x1bf438181e105ba) (w 0x2c37c87070e12 0xf642480010032 0xda021c00b0e39 0x2040218037826e)) (q (w 0x1c9a01ec849007a 0xbcc0cb401b8036 0x35e443881d11352 0x332a025c1cb029e) (w 0x9a441b80c514f6 0x13639986fb0d9a 0x243ca80ef0bb5 0x72c0e78367165e)))) (q (q (q (w 0x9546188836809f 0x72c0d982031b0a 0x1d143808059131e 0xb7417f82f3009e) (w 0x73c0258079032e 0xf44248043029e 0x1c7c02e801a809f 0x438c87170e46)) (q (w 0x6e424803d0016 0x20400d81cf0095 0x6e01e8849009e 0x3c01ec137020d) (w 0x1e6402f8088801f 0x21240b0800f07b2 0x2c000801b0e3a 0x6e040803c801f))) (q (q (w 0x1c0401ecc310295 0x134349866d0c6e 0x1e40cb82dd05fe 0x1c02580590236) (w 0x3e43a28067131e 0x10c2df81cb001e 0x20401b400f9092 0x10c424800f006f)) (q (w 0x400d834e801f 0x3c00dc71d02c2 0x28bc1c5400f8016 0xe2a025c23713ba) (w 0x16ec11b89dd04de 0x2a9c223838a809b 0x14fc1098b5f0bbe 0xbcc02582170a96)))))) (q (q (q (q (q (w 0x59c2dd81cf0642 0xbda025c24b0302 0x136021800f009a 0x7e4027c0bd0231) (w 0xc8c06d81df0b6a 0x16ec17f89e1143e 0x994130822480ab 0x1a2c3db82e909aa)) (q (w 0x32c23d86830cda 0xf4375863b0c6e 0x1b4c3ac833f00aa 0x1c040e787390012) (w 0x59c000804d0e8a 0x1e408d80590302 0x10c003814f0096 0xf63a8872d001e))) (q (q (w 0x279c45a83bd0715 0xf420988cf0532 0x6040a7804b0236 0x400385bb02ce) (w 0x9a01ec043001e 0x47c12a85810f46 0x6b4396840f03fa 0x1fc04e83cf05f2)) (q (w 0x13bc02181370ab6 0x9e007803d0102 0x20c402181110ea1 0x10c01e813705f2) (w 0x1562e083e4809b 0x2d6c1d0838702e5 0x67417e83c100aa 0x4dc026841300ce)))) (q (q (q (w 0xf40408043001e 0x53c0254027804e 0x3c01e8081004e 0xdc00340278086) (w 0x285a01ec0270086 0xe540a781b3027e 0x10c013800f007a 0x9e2098102801f)) (q (w 0x3e005801b001d 0x854007401b8e96 0x1c8200cc0010032 0x3a01ec00f0016) (w 0xbb4377404b82fe 0x11cc2568d1710ca 0xcfc2d081c5043e 0x1d6c209809b0ece))) (q (q (w 0x15c439887650062 0xf400d800f0002 0x1b2018c04b0032 0x64018803d01e2) (w 0x24075854c8063 0x1ca01ec1611866 0x6403b803d045a 0x5c0b0801b0002)) (q (w 0x6600580310e3a 0x6e0b087dd1491 0x642df81a30eb1 0x45439682eb0086) (w 0xc63ab87510032 0x2f8201ecbc7001d 0x12e00384731a2e 0x54401082fb1351))))) (q (q (q (q (w 0x16fc0c7832304a6 0x2a02010c4130636 0x1ca439b804b0f4a 0x1d62025c0310002) (w 0x1ce4375847d038a 0x2401082d10096 0x104c0b8831b0e8a 0x2d7400089d7007a)) (q (w 0x10c2df8031000e 0x10da018c7570032 0x58441e856701c2 0x84189828a8097) (w 0xc6c038800904a6 0xf4209802702a2 0x12c0b08c33001e 0x1c018800b0e3a))) (q (q (w 0xba003c0010032 0x331c007401983c6 0xbe13d814c8043 0xe4402840318412) (w 0x33043db805700b2 0x333c20182551796 0x32c22786d3082e 0x1ce43ac833f0dd6)) (q (w 0x1d14290893d0e5a 0x3c01080310412 0x40038043007a 0xcc010400f8e02) (w 0x3e01e800f000e 0x64007800107bd 0x3e0038001001e 0x84396803b0eb1)))) (q (q (q (w 0x10c2dd81a3005a 0xcc3a88007007a 0x6601e80070042 0x209449082ff11d5) (w 0x68c4c785bb02c2 0x2c38e804b0b76 0x4003800f0032 0x1e4cc873e8003)) (q (w 0x2005c3150001 0xd34000400f853a 0x861a980008033 0x2016c5eb0001) (w 0x35f40004031840e 0xee09880008067 0x201ec12f0001 0xcc40004043865e))) (q (q (w 0x1362f480008097 0x202ac3350001 0xc94000405786a2 0x1960a4800080bf) (w 0x2036c8f30001 0x2644000406f923e 0x1fe4e4800080f3 0x2042c9f70001)) (q (w 0x2bdc000408982de 0x2360eb80008117 0x2005c00b172d 0x2de40004095865a) (w 0x27617a80008133 0x2056cb2b0001 0x2e1400040bd90da 0x31e52c80008183)))))))) (q (q (q (q (q (q (w 0x2065cc870001 0x94400040cd8c5a 0x35e0dc800081a3 0x206dc3110001) (w 0x96c00040dd863a 0x38e4bc800081c3 0x2072cd6b0001 0x98c00040e795ce)) (q (w 0x3c64f5800081df 0x207dc35f0001 0x6ac00040fd827a 0x41668680008207) (w 0x2084c3270001 0x2940004115823a 0x4660b48000814b 0x208ec1fb0001))) (q (q (w 0x1074000411f87ba 0x4a61388000824f 0x2097cd610001 0x26f4000410b8216) (w 0x10602080008263 0x2059c0b30001 0x28c4000413786b2 0x4ee40780008273)) (q (w 0x209ecc630001 0xdb4000413f8596 0x52e1b780008293 0x2035c06b0001) (w 0x1a4000414f94fe 0x54e147800080d3 0x20b2c7790001 0x30c000416789e6)))) (q (q (q (w 0x12602480008187 0x20b4c2430001 0x2a4c000416b8336 0x5be1c7800082db) (w 0x20b8c77b0001 0x1df4000410f821e 0x60b1800082eb 0x3da0b1c2c90365)) (q (w 0x5ba07bc06b12ba 0xfa455d416f97b6 0x29408281b302c6 0x52a052c0330ab6) (w 0x2d20a5cc7510f6 0x1dfc2f785c90966 0x19c41a483451006 0xb9408e868d0cde))) (q (q (w 0x1d4c3ac87390b42 0x155c1b8814b0e3a 0xb4277854f0aaa 0xcc3ab81a1014a) (w 0xcdc09340b59092 0x17942cf806f0be2 0x416e88b113c2 0x155c01687590e72)) (q (w 0x18e440180330f1e 0x52c38e870102ea 0x1e3c2aa874506e2 0x2d4114889f0b72) (w 0x294019802d1a16 0x63a888490342 0x58408480b90f31 0x601988490002))))) (q (q (q (q (w 0x1be3a880f70221 0x600080ef0002 0x406185c30111 0x2e0b3800a816b) (w 0x204083814f0089 0x1ec03a816c808b 0x2d203ac1710206 0x2040b8406f80de)) (q (w 0x43c149407b8002 0x13bc2a782bd0b0e 0x4bc08c8033005a 0x4dc09782fd0126) (w 0x1ec01d80450102 0x603780ef0002 0x2d7444d87eb0b85 0x50c69e406f8c02))) (q (q (w 0xfa4037814905b2 0x3f42aa811502ca 0x13bc016803302e2 0x24e00c894880f7) (w 0x14203dc07b0001 0x3ea05ac95d0736 0x5240b783e900de 0x13bc08a802d0aaa)) (q (w 0xfc462c82ee80df 0xaac18482cd11ae 0x104c1b885c3016a 0x155408a806f0452) (w 0x342778001005a 0x3612006c03300f6 0x4ca037c1f103d6 0x17641b1407b8116)))) (q (q (q (w 0x5c034801a816b 0x58401182868037 0xfa4300889a8047 0x3de0b880fd0187) (w 0x3dc0b780c300f5 0x4540a483c5119e 0xb4019855516c2 0x1ee2778001001a)) (q (w 0x233c2e985d1003d 0x340d18141009a 0x6ca00fc07b0002 0x112c2f280cb0562) (w 0x124c0b98371116a 0x15545b081150452 0x104c222802d0066 0x6842778001001a))) (q (q (w 0x522006c01f00f6 0x8a4149808500c2 0x4bc17e83d10826 0x20409b809d0232) (w 0xdd40228193032a 0x36000800d005a 0x6cc05082f105a5 0xb4021802118b2)) (q (w 0x2eb44c4401f8066 0x6cc44d80a90182 0x24644e28c590266 0x67c03940458826) (w 0x52418780450172 0x374021822b003e 0x4545b0833902da 0xb401a84ef01de)))))) (q (q (q (q (q (w 0xcc006800100ce 0xec0338008803f 0x1d40064043807a 0x340008043003e) (w 0x5940d94001803e 0x41cb802d00fe 0x1bfc3db400d8066 0x5740d281130e72)) (q (w 0x1dbc39c401f8e8a 0x1d1419b871d0e02 0x5c402c8757124e 0x2bc0b28c7901fa) (w 0x40c000802d0262 0xa1a021c00d0066 0x10c00681710236 0x1cec56a8b7a801b))) (q (q (w 0x140402840438e86 0x10c069875080c3 0x1b140804043975e 0x10e021874480cf) (w 0x40b5801b07bd 0x954054801e8037 0xb5c178806f0012 0x6cc02c80470236)) (q (w 0x5ac19b802102c6 0xd0400680ff0082 0x23a00fc0330002 0x2cc065835711fa) (w 0x1ce01680fb0116 0x19c423981230e39 0x67c39c81890fb2 0x1d1400f82190dfe)))) (q (q (q (w 0x316412a87950152 0xbc403781f30012 0x11c08d81c305ae 0x32a401081630366) (w 0xd04039816b0082 0x7e019800d0002 0x2d41cb80190365 0x343c6c2811b0446)) (q (w 0x11e01680910a12 0x4039801f0452 0x200fc02d0066 0x104052406f82a6) (w 0x67c0ed824c8083 0x104c13e8159008a 0xb468580b90676 0xcc000834100de))) (q (q (w 0xcdc09e8043001a 0x1d5c020806f00e6 0x4019801f0676 0x156c08281b2801b) (w 0x1cc0238088803f 0x3401980010036 0x42401183de8037 0x34400681610036)) (q (w 0x3600081290002 0x20417c82c30129 0x80c1c180088037 0x3401e803b0002) (w 0x5a40d882030036 0x3200dc001001a 0x6000801b006e 0x3602b8bf914a1))))) (q (q (w 0xdea00dccc70001 0x4e2011c019017a 0x15a2019c02d0122 0xeac3a780c7051a) (w 0x295c1c588610b86 0x68c1e9844b029a 0x1ed402f860917aa 0xb427783cf0ab6)) (w 0x290c01081b2806f 0x20c0a3120a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,46),(1,15503917271),(3,8855301930081588215841),(5,8265006123571911639073),(6,139104395731124),(7,12148170899),(8,299608089085074732766665580558),(10,87971601793169),(11,1761313),(12,12953559221),(13,230),(15,1139543208419999912),(16,16980091061),(17,1126006021862850714),(19,132506251952270),(21,74357461270423089183867015),(22,251),(23,139104932995286),(24,1417387),(25,9298240001317212160170),(26,1581239),(27,1139543212312412315),(28,313095504809124374118380835308962103484463),(29,10671579275),(30,10671579283),(31,9187564043224837619865),(32,1139543212379472044),(36,10738720907),(37,137451571396762),(38,2072827),(39,65289853400911829846352008),(40,13960265870),(41,139104395567159),(42,137450900242586),(43,16980123837),(46,16980582631),(47,12684976283),(48,1112517216569000078),(49,106113543643271),(50,87971601784979),(51,9298276029015389823024),(52,16980295873),(53,14362796167),(54,123705729687699),(59,126458199793803),(60,132504104575136),(63,12953428122),(65,1085491218207735953),(67,132506654679185),(68,246),(70,1126003271674355866),(71,13557612686),(73,123708011618457),(75,105563317993505),(76,16980574381),(77,76473708761177073378385967),(79,127008022667406),(81,1139543212379472041),(83,71780847373202465530526658330112622624),(86,118208238706835),(88,720663361822539914),(93,87421510402187),(95,87421510402183),(100,132504440004753),(102,139101174382762),(103,13758939278),(104,1892535),(107,106114483224721),(109,619027148139990495860779696175),(112,87421443268753),(113,9224218814200371298438),(114,9298285018621653958810),(115,10671579270),(116,74959009189308700633301024),(120,15168258187),(124,15503990999),(133,9224218801006231838862),(134,127248592495864880902365206),(136,1117019163707097185),(139,74962256072953258880270367),(143,100066229698699),(144,1085491219684401312),(146,123705796731022),(148,2040039),(149,87971601793174),(150,87971601793166),(152,1125999973810520210),(154,123155906691105),(156,103366308298922),(157,139101174382746),(159,1022417732069671059),(162,1117015863091576921),(163,136904701567118),(168,132506252083360),(169,1892567),(170,16577863885),(171,139104396042455),(173,16779256039),(175,13960323270),(178,137451101569178),(181,16980435137),(182,100617327558790),(187,127243907022870158676254742),(189,123705796845713),(193,136354475982937),(196,96723215973969593341706272),(198,127007552815239),(209,2072822),(219,87421443252359),(233,1445770385861312544),(234,132504641331335),(237,138553566240928),(247,124528694589833305129410592),(250,14429905031),(251,1581110),(258,12618117929805699014681),(260,136905372786903),(263,7084346956007787855919),(275,8892344059007546433567),(284,160949132097927575430135726094),(292,13758505102),(293,16779255991),(294,74961702814824861019668632),(299,132505379881158),(300,132504708784326),(303,1080969473349263407),(309,869282149592932502),(314,16779256023),(317,136905372647629),(321,614090802156015471253412511791),(325,7084382987553854324783),(326,13959880839),(333,1013424279059439769),(337,118211057139847),(340,139104328540207),(342,968380033428308121),(346,123708011438225),(347,1121528813467648160),(362,8523413693779313475631),(409,96723400707105666021908512),(434,76473708761167727529426991),(444,123155504037921),(468,139104597450940),(487,139104396001450),(495,123158188507169),(507,1085494515870302353),(540,9187586561772730384537),(562,123155503128607),(565,136343804387383),(571,1085494517749522601),(588,12618689922693643943958),(591,792356585258722879859044245536),(592,9335169526510806311126),(594,1117015867454570648),(600,299610809168213914324107051039),(607,16913268957),(612,1013410532143874201),(614,968361891486376071),(621,309521583406471136706843377689),(648,8855256894083166822423),(662,139104932864160),(667,1008911880318738465),(691,123158188458017),(708,74961924229779896350793863),(723,1139543210903273660),(729,716156463526043782),(743,2398324453952576544793),(767,4612231004564197138464),(795,3383583),(800,3547423),(803,3350823),(809,3383599),(820,1080947479962574881),(821,127008022577175),(826,3547457),(828,1932167391618990112),(831,3383639),(847,3383667),(854,10551929453568162258958),(866,136354474958935),(869,792356585517148477107862888480),(914,9150404799263056519191),(931,1117015867252736089),(933,16108011567),(952,9150621011629736509529),(959,3449209),(962,119311441690777),(964,100065758928919),(990,132506252411040),(1014,2629943),(1015,1445686270402805782),(1054,123158188392481),(1072,16174973137),(1090,1116976274834137143),(1100,139104395952309),(1112,105563317280823),(1113,1013416029702013078),(1117,91819892490375),(1130,13872514559909296537625),(1137,106115020226720),(1161,1085497268072095913),(1171,127008023134358),(1180,1085494518957400233),(1211,118208171556999),(1226,9335178530960275210428),(1249,1085497817425297579),(1283,1666470408713158706),(1316,105563720712225),(1335,16779108567),(1373,139104395853993),(1411,1135012671898673324),(1412,1135012671898673329),(1416,98416425255046),(1433,968380033428299918),(1446,127007552954503),(1458,106114214731921),(1465,87971601760391),(1490,16912228445),(1495,16913268829),(1507,1966127),(1564,86871620321313),(1591,1126036811141275807),(1635,1884207),(1636,83572548182049),(1653,1013416029702013070),(1676,1121528813869965457),(1685,1139547061005811892),(1687,132506721984657),(1689,299616551934913580619228512281),(1694,132506722246832),(1704,1085497268072161425),(1743,79169199677487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2521676 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x1ce2021c05d0035 0x45c022c01b02d6 0x1c0400d800102ae 0x45c00040478086) (w 0x17602287010086 0x1be356863703dd 0x8ec16287ed0311 0xea2039c885047e)) (q (w 0x6cc1c580210b5a 0x1b6c12480871aa2 0x1fbc19940758ab6 0x16c11f807505ca) (w 0x174029806f00b2 0x11c3a280d5008a 0x6c00087010086 0x11f400840458e3a))) (q (q (w 0x11e5e380008023 0x51c04f80730e71 0x14e02c801b0002 0x8e202ec40902bd) (w 0x1e1439c88850f12 0xe64001820900ba 0xe00d80470002 0x8e416e84391161)) (q (w 0x16dc290827b0e72 0x8e202ec0d50002 0x35402e873908d6 0x11c00080030e8a) (w 0x19ac02940038036 0xfa029c0590036 0x173c36986eb1a32 0x1d5a01fc27b0e72)))) (q (q (q (w 0x17639c87510962 0x1ce403981990da5 0x35401f805d004e 0x8fc11d80530e8a) (w 0x4001805900b6 0x171a001c01b008e 0x16842e580a703ca 0x190436284d50eae)) (q (w 0x18dc345863b0efe 0x4a400087590ea2 0x29bc3a286ad008a 0x1baa013c01b005a) (w 0x104c14d87570022 0x2240aa8129004e 0xb40238a6f0e8a 0x34ba008c0030036))) (q (q (w 0x16c369841700c2 0xc044801100b2 0x1c04023801b0002 0x3c2001c0d10e3a) (w 0xc3a94011878a 0x6ca001c0010ae2 0x238c0b0813501ae 0x4d4232828916ca)) (q (w 0xf7c001401b82c2 0x9c1138a48804f 0x6ca013c0470006 0x20c1428c390126) (w 0x9c03c801b02a2 0x1c040018161008e 0x6e08f80088007 0xa013c1f500d5))))) (q (q (q (q (w 0x34403b401b8036 0xc07a80eb0012 0xf42de802a807f 0x1d1c086402b81e6) (w 0x1b2a022c0c501be 0xbc0c68995082e 0x75400080370ab6 0x14e026800300fa)) (q (w 0x2dc12b854900a9 0xb541cc8927085e 0x3b43a9802d0002 0x15c402380030036) (w 0x13c430405b8002 0xd94107828b03e2 0x364032818b0082 0x2640008571028a))) (q (q (w 0xb4023800302b6 0x2aec0e9849e8083 0x18240d98337010e 0x13e2ad802d1132) (w 0xcdc01083f7093d 0x112c34a83a90cea 0x13c25684bd09aa 0x68c0aa80990082)) (q (w 0x11c0ad80010e72 0x56c2508751005a 0x1d62010c02d008e 0x384085833701d2) (w 0xd2c3ac404180e2 0x1a5433a8041093e 0x1ce45d2818309aa 0x1d845d785fe8083)))) (q (q (q (w 0x1ce4020871f0ebe 0x4001815b0042 0x15c400d8753005a 0x1d6a010c05b0002) (w 0x6cc09f89390222 0x38c02a80db0062 0x92c05d800902da 0x11c001802d007e)) (q (w 0x8601080010ae2 0x69a01fc0450e39 0x4b406f80250192 0xc010807d017e) (w 0x39c0014021808e 0x7c401f80288083 0x7c33885090146 0x1ce402f8053079e))) (q (q (w 0x7540d180990b4e 0xe74016815b031a 0xac035874500fa 0xc01080470082) (w 0x1ce46cf8066803f 0xac20b8745003e 0x10403e818d02b6 0xc02380010042)) (q (w 0x42b88753005a 0x58429b812c803f 0x159c0db800a8043 0xc00f8021107a) (w 0x7e0c884cc8017 0x4ec007800d0e95 0x1684699400d82d6 0x1d9c3b287710dde)))))) (q (q (q (q (q (w 0x2ebc2b881f70eb6 0x6c13a800d02a6 0xab401a8001005a 0x3600189770016) (w 0x34aa010c1910029 0xa602b80cd0a86 0x1d9c3b284db0ddd 0x2ebc2b881f70eb6)) (q (w 0xe40d782a10052 0x2ccc15180510802 0xac079839b003e 0xb413a804100fa) (w 0xf400580350002 0x9aa006c003001a 0x1144430401f81b2 0x2ac0d985b108ee))) (q (q (w 0x1d62007c00f016e 0x155c33c86bf0bea 0xcdc00c81b31226 0x15bc3aa800f0096) (w 0x13c40948145094a 0x2ebc25f807f0002 0x7c0068069005a 0x6c66380030016)) (q (w 0x3e00580350002 0x109c48980230365 0x4a42898589076a 0x22ec03f802d0042) (w 0x150c2a480cf051a 0x1f405f8025011e 0x3c0028131198e 0xd40018001005a)))) (q (q (q (w 0x1600180e70016 0x1bac3ab82e711a9 0x1a3c3bf871d0eb2 0x3e3a2874709aa) (w 0x3c00cc1290ea5 0x15c43a8803500d2 0x140318069175e 0x2c0018001001a)) (q (w 0x842d98378800b 0xc095812d003a 0x2e00281610016 0x1d4466484170cd1) (w 0x5840738b73051a 0x400180050016 0xf401d81610162 0x1600280030016))) (q (q (w 0x2c1a005c1930029 0x4e42a780330abe 0x36016816500aa 0x1400080f9198d) (w 0x40178364801f 0x34f200fc0050826 0x4e40068b0909f6 0x224016816500aa)) (q (w 0x163c28089c2801b 0x1baa010c4131a7a 0x1a6432381bd040a 0x4c3928a0709da) (w 0x1641c682410932 0x1a7c14a810b0a26 0xd8c29e86530cfe 0x79c2c5866d01ca))))) (q (q (q (q (w 0x7cc0c481af03b2 0xc40108255041e 0x170c39c800d03fa 0x104c044801f0032) (w 0x1d142b8856f0eaa 0x2c0168001001e 0x2e00d8003000a 0x3600880d109dd)) (q (w 0x36c072809b0551 0x5b4071800901d6 0xb40058c6f001a 0x2e00280030002) (w 0xa34006c413178d 0x140018001017e 0x37c00d400b8016 0x1b4264818f0256))) (q (q (w 0x2e00280030016 0x409482b70e95 0x3e0018005032a 0x76c007800d0499) (w 0x6c04680ad00ae 0x65401a8001005a 0xc4598ceb003a 0x1b400d400d800a)) (q (w 0x22cc675801d001a 0x360028003006a 0x3400581610029 0x5e439e400f8006) (w 0x24032815b0dde 0xb400e80490ae2 0x2c0b0812d0256 0x460008003001a)))) (q (q (q (w 0x162a003c56f000d 0xeb41dc82590a86 0x1c20987bd049a 0x15400480650022) (w 0x401680491622 0x4b400e8017000a 0x3400581610256 0x39c003c00f0006)) (q (w 0x64c092400b8006 0x11f42888176801b 0x29bc0c487450ce2 0x1cfc3b487230de2) (w 0x9c007c56f0e96 0x1f4006809704be 0x4021809b01ce 0xc002804d000e))) (q (q (w 0xdc2968282801b 0x65415a805702d6 0x1c000800d006a 0x62006c0050006) (w 0x5ea008c0010ae2 0xb400740138326 0x9c009825f012e 0xec00280010012)) (q (w 0x440018007007a 0xe6c03585c28003 0x2c03e8b4d00a2 0x104c00880030112) (w 0x932000c0050002 0x76c00881210826 0x14000800d032a 0x2c2000c0470006))))))) (q (w 0xec01e8001031e 0x18005000e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1_H1_R1.H1 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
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
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z314 := (m.upC 6 0 [4, 14, 22] (by decide))
  have Z317 := (m.upC 6 0 [2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z399 := (m.upC 7 1 [15, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z513 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z518 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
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
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z598 := (m.upC 11 1 [10, 15, 43] (by decide))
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
  have Z619 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z620 := (m.upC 12 0 [13, 14, 4] (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z675 := (m.upC 13 0 [12, 15, 45] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z754 := (m.upC 14 1 [15, 12, 46] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z757 := (m.upC 14 1 [15, 10, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z829 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z883 := (m.pinC 17 0 (by decide))
  have Z884 := (m.pinC 17 1 (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
  have Z900 := (m.lowC 17 0 [16, 19, 21, 25, 1, 49] (by decide))
  have Z906 := (m.upC 17 1 [19, 21] (by decide))
  have Z907 := (m.upC 17 1 [19, 25] (by decide))
  have Z910 := (m.upC 17 1 [21, 25] (by decide))
  have Z916 := (m.lowC 17 1 [16, 19, 21, 25, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z941 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z972 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z982 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z984 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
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
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1093 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1148 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1150 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1156 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1158 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1177 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1179 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1180 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1181 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1190 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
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
  have Z1230 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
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
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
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
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1480 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1482 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1493 := (m.upC 28 1 [20, 12, 60] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1782 := (m.upC 34 1 [35, 50, 2] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1888 := (m.upC 36 1 [37, 52, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1955 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1986 := (m.upC 38 1 [39, 36, 46] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 1 [39, 34, 46] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2212 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.upC 52 1 [53, 60, 36] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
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
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2991 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z3003 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z3004 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3012 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3049 := (m.upC 58 1 [59, 62, 50] (by decide))
  have Z3050 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3051 := (m.upC 58 1 [59, 62, 26] (by decide))
  have Z3061 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3062 := (m.upC 58 1 [62, 50, 26] (by decide))
  have Z3063 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3068 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3100 := (m.upC 59 1 [58, 57, 43] (by decide))
  have Z3105 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3117 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3152 := (m.upC 60 1 [61, 62, 52] (by decide))
  have Z3154 := (m.upC 60 1 [61, 62, 28] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3210 := (m.upC 61 1 [60, 57, 29] (by decide))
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
  have Z3234 := (m.upC 62 0 [63, 54] (by decide))
  have Z3244 := (m.upC 62 0 [54, 46] (by decide))
  have Z3245 := (m.upC 62 0 [54, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3255 := (m.upC 62 1 [60, 46] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3263 := (m.lowC 62 1 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3463 := (m.bitC 14 2 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 1 0 (by decide))
  have Z3894 := (m.unitC 1 1 (by decide))
  have Z3895 := (m.pairC 7 0 11 0 (by decide))
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3903 := (m.pairC 7 0 31 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3925 := (m.pairC 11 0 31 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3963 := (m.pairC 14 0 22 0 (by decide))
  have Z3964 := (m.pairC 14 0 26 0 (by decide))
  have Z3965 := (m.pairC 14 0 28 0 (by decide))
  have Z3966 := (m.pairC 14 0 31 0 (by decide))
  have Z3970 := (m.pairC 14 0 42 0 (by decide))
  have Z3971 := (m.pairC 14 0 44 0 (by decide))
  have Z3972 := (m.pairC 14 0 47 0 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3977 := (m.pairC 14 0 55 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4019 := (m.pairC 22 0 31 0 (by decide))
  have Z4024 := (m.pairC 22 0 44 0 (by decide))
  have Z4028 := (m.pairC 22 0 50 0 (by decide))
  have Z4030 := (m.pairC 22 0 55 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4035 := (m.pairC 26 0 31 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4050 := (m.pairC 28 0 31 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4061 := (m.pairC 28 0 55 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h45 h55 h57 h59 h61 h78 h95 h97 h103 h109 h117 h128
  have u45 := negOk (f:=f) (i:=45) (fun eq => h45 ((cell (p:=z) (x:=44) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := posOk (f:=f) (i:=55) ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mpr h55)
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u119 := (R u55 Z2806 55)
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u64 := (R u63 (R u55 Z3234 55) 63)
  have u47 := (R u63 (R u55 Z3244 55) 63)
  have u31 := (R u63 (R u55 Z3245 55) 63)
  have u2 := Z3893
  have u66 := Z3894
  have u14 := (R (R (R Z3951 u45 45) u78 78) u109 109)
  have u17 := (R (R Z3997 u45 45) u109 109)
  have u81 := (R (R Z3998 u45 45) u109 109)
  have u33 := (R (R Z4083 u45 45) u109 109)
  have u50 := (R (R Z4125 u45 45) u109 109)
  have u114 := (R (R Z4126 u45 45) u109 109)
  have good : Claims4 f s2521676 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u17 17) u33 33),Z1051,Z2011,Z3223⟩,⟨(R u103 Z346 103),Z1224,Z2250,Z3718⟩,⟨Z565,Z1432,Z2628,(R (R Z3971 u45 45) u109 109)⟩,⟨(R u14 Z793 14),(R (R Z1657 u95 95) u128 128),Z2878,(R u14 Z793 14)⟩⟩,⟨⟨(R u65 Z127 65),(R u82 Z1109 82),Z2055,Z3331⟩,⟨Z406,(R (R Z1285 u81 81) u121 121),Z2270,Z3835⟩,⟨(R u14 Z619 14),Z1479,Z2678,Z4044⟩,⟨(R Z825 u78 78),(R Z1796 u97 97),(R u57 Z2966 57),(R Z825 u78 78)⟩⟩,⟨⟨(R u65 Z221 65),(R Z1150 u31 31),(R u98 Z2151 98),Z3467⟩,⟨(R (R Z507 u66 66) u78 78),(R (R Z1363 u31 31) u59 59),(R (R Z2379 u78 78) u109 109),Z3879⟩,⟨(R u14 Z694 14),(R u14 Z1510 14),(R u117 Z2735 117),Z4077⟩,⟨Z949,(R u117 (R u103 Z1881 103) 117),(R u127 Z3063 127),Z949⟩⟩,⟨⟨(R Z323 u39 39),Z1196,Z2211,Z3589⟩,⟨Z544,Z1399,Z2479,Z3922⟩,⟨Z777,(R Z1551 u78 78),(R u117 Z2787 117),Z4140⟩,⟨(R u18 Z983 18),(R u98 Z1950 98),(R Z3120 u128 128),(R u18 Z983 18)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u81 81) u97 97),(R u117 Z1059 117),(R u103 Z2040 103),(R Z3227 u128 128)⟩,⟨Z378,Z1228,Z2255,Z3756⟩,⟨Z597,Z1438,Z2635,Z3979⟩,⟨Z797,(R u98 Z1739 98),Z2904,Z797⟩⟩,⟨⟨Z139,(R u82 Z1119 82),Z2064,Z3341⟩,⟨(R u65 Z437 65),(R u82 Z1316 82),Z2274,Z3854⟩,⟨(R u14 Z626 14),Z1490,Z2682,Z4050⟩,⟨(R u18 Z890 18),(R u34 Z1814 34),Z3004,(R u18 Z890 18)⟩⟩,⟨⟨(R u65 Z232 65),Z1167,(R u98 Z2158 98),Z3496⟩,⟨Z518,Z1369,(R u127 Z2418 127),Z3900⟩,⟨(R (R Z748 u31 31) u47 47),Z1515,(R u117 Z2745 117),Z4118⟩,⟨Z960,(R u34 Z1916 34),(R (R Z3093 u59 59) u64 64),Z960⟩⟩,⟨⟨Z331,Z1202,Z2218,Z3596⟩,⟨Z548,Z1406,(R Z2486 u128 128),Z3929⟩,⟨(R u14 Z781 14),(R (R Z1628 u31 31) u64 64),Z2795,Z4163⟩,⟨(R u82 Z998 82),(R u103 Z1988 103),(R u127 Z3154 127),(R u82 Z998 82)⟩⟩⟩,⟨⟨⟨(R u1 Z101 1),(R u117 Z1069 117),(R u103 Z2044 103),(R u127 Z3258 127)⟩,⟨Z398,Z1233,Z2259,Z3762⟩,⟨Z611,Z1444,(R Z2642 u119 119),Z4028⟩,⟨Z811,(R u103 Z1778 103),(R (R Z2910 u119 119) u128 128),Z811⟩⟩,⟨⟨Z185,Z1129,(R (R (R Z2111 u97 97) u109 109) u121 121),Z3437⟩,⟨(R u65 Z447 65),(R u82 Z1325 82),(R u14 Z2342 14),Z3861⟩,⟨Z658,(R Z1496 u95 95),(R Z2695 u114 114),Z4059⟩,⟨(R u82 Z910 82),(R u98 Z1829 98),(R (R Z3013 u114 114) u121 121),(R u82 Z910 82)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z1180 u95 95) u119 119),Z2166,Z3524⟩,⟨Z528,Z1381,Z2435,Z3907⟩,⟨Z754,Z1530,(R (R u117 Z2749 117) u119 119),(R (R Z4124 u45 45) u109 109)⟩,⟨(R Z964 u81 81),(R u98 Z1932 98),Z3100,(R Z964 u81 81)⟩⟩,⟨⟨(R u103 Z335 103),Z1213,Z2222,Z3616⟩,⟨Z555,Z1423,Z2594,Z3936⟩,⟨Z785,Z1643,(R u63 (R u55 Z2824 55) 63),Z785⟩,⟨(R u82 Z1008 82),(R u103 Z1997 103),(R (R Z3199 u61 61) u64 64),(R u82 Z1008 82)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u18 Z1087 18),Z2051,Z3321⟩,⟨Z402,Z1262,Z2266,Z3774⟩,⟨Z615,(R (R Z1470 u31 31) u61 61),Z2647,Z4035⟩,⟨Z821,(R u103 Z1789 103),(R (R (R u57 Z2934 57) u59 59) u61 61),Z821⟩⟩,⟨⟨(R Z193 u66 66),(R u55 Z1136 55),(R u34 Z2125 34),Z3462⟩,⟨Z455,(R u82 Z1332 82),Z2367,Z3874⟩,⟨(R (R Z669 u78 78) u109 109),Z1501,(R u117 Z2731 117),(R (R Z4069 u45 45) u109 109)⟩,⟨Z935,(R u98 Z1839 98),(R u127 Z3050 127),Z935⟩⟩,⟨⟨Z300,Z1187,(R (R Z2195 u47 47) u59 59),Z3574⟩,⟨Z539,(R Z1392 u95 95),(R (R Z2460 u47 47) u64 64),Z3914⟩,⟨(R Z773 u95 95),Z1541,Z2768,(R (R Z4132 u45 45) u109 109)⟩,⟨Z970,(R u98 Z1942 98),Z3112,Z970⟩⟩,⟨⟨(R u103 Z342 103),Z1217,Z2229,Z3632⟩,⟨Z559,Z1427,(R u55 Z2613 55),Z3964⟩,⟨(R u14 Z789 14),(R Z1653 u95 95),(R u55 Z2863 55),(R u14 Z789 14)⟩,⟨(R u82 Z1012 82),(R (R u103 Z2007 103) u119 119),Z3213,(R u82 Z1012 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R u117 Z1053 117),Z2029,(R Z3224 u128 128)⟩,⟨Z347,Z1225,Z2252,Z3719⟩,⟨Z588,Z1433,Z2629,Z3972⟩,⟨Z794,(R (R u34 (R (R Z1729 u2 2) u33 33) 34) u50 50),Z2897,Z794⟩⟩,⟨⟨(R u65 Z128 65),(R u82 Z1113 82),Z2056,Z3333⟩,⟨(R u1 Z408 1),(R (R Z1286 u81 81) u121 121),Z2271,Z3840⟩,⟨(R u14 Z620 14),Z1480,Z2679,Z4046⟩,⟨(R Z826 u78 78),(R u34 Z1800 34),(R u57 Z2972 57),(R Z826 u78 78)⟩⟩,⟨⟨(R u65 Z225 65),Z1156,(R u98 Z2152 98),Z3488⟩,⟨(R (R Z510 u66 66) u78 78),(R (R Z1364 u31 31) u59 59),(R (R Z2380 u78 78) u109 109),Z3881⟩,⟨(R u14 Z695 14),(R u14 Z1512 14),(R u117 Z2736 117),Z4078⟩,⟨Z950,(R u117 Z1888 117),(R Z3068 u121 121),Z950⟩⟩,⟨⟨Z328,Z1197,Z2212,Z3591⟩,⟨Z545,Z1400,(R Z2482 u128 128),Z3923⟩,⟨(R u14 Z778 14),(R Z1552 u78 78),(R u117 Z2788 117),Z4154⟩,⟨(R u18 Z984 18),Z1955,(R Z3122 u128 128),(R u18 Z984 18)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z1063,(R u103 Z2041 103),(R Z3229 u128 128)⟩,⟨Z384,Z1229,Z2256,Z3758⟩,⟨Z598,Z1439,Z2636,Z3980⟩,⟨Z808,(R (R u98 (R (R Z1745 u66 66) u97 97) 98) u114 114),(R (R Z2906 u119 119) u128 128),Z808⟩⟩,⟨⟨Z172,(R u82 Z1120 82),(R u57 Z2067 57),Z3385⟩,⟨(R u65 Z440 65),(R u82 Z1319 82),Z2275,Z3858⟩,⟨Z630,Z1493,Z2690,Z4054⟩,⟨(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50),(R u98 Z1826 98),Z3007,(R (R u18 (R (R Z900 u2 2) u17 17) 18) u50 50)⟩⟩,⟨⟨(R u65 Z233 65),(R Z1176 u95 95),(R u98 Z2160 98),Z3505⟩,⟨Z519,Z1370,(R u127 (R u103 Z2425 103) 127),Z3901⟩,⟨(R (R Z749 u31 31) u47 47),(R u14 Z1516 14),(R u117 Z2746 117),Z4120⟩,⟨Z961,(R u34 Z1917 34),(R (R Z3094 u59 59) u64 64),Z961⟩⟩,⟨⟨Z332,Z1210,Z2219,Z3613⟩,⟨Z550,Z1407,Z2488,(R (R Z3930 u45 45) u109 109)⟩,⟨Z782,(R (R Z1629 u31 31) u64 64),(R Z2805 u114 114),Z4164⟩,⟨(R u82 Z999 82),(R u103 Z1989 103),(R u127 (R u117 Z3165 117) 127),(R u82 Z999 82)⟩⟩⟩,⟨⟨⟨(R u1 Z102 1),(R Z1070 u81 81),(R u103 Z2045 103),(R (R u127 (R (R Z3263 u95 95) u119 119) 127) u128 128)⟩,⟨Z399,Z1234,Z2261,Z3763⟩,⟨Z612,Z1446,(R Z2643 u119 119),Z4030⟩,⟨Z812,(R u103 Z1779 103),(R Z2911 u128 128),Z812⟩⟩,⟨⟨(R Z188 u66 66),Z1130,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3439⟩,⟨(R u65 Z449 65),(R u82 Z1328 82),Z2343,Z3864⟩,⟨(R (R Z666 u78 78) u109 109),(R Z1497 u95 95),(R Z2696 u114 114),Z4061⟩,⟨(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114),(R u98 Z1836 98),(R (R Z3015 u114 114) u121 121),(R (R u82 (R (R Z916 u66 66) u81 81) 82) u114 114)⟩⟩,⟨⟨Z276,(R (R Z1181 u95 95) u119 119),Z2170,Z3536⟩,⟨Z530,(R Z1388 u95 95),(R (R Z2456 u47 47) u64 64),(R (R Z3908 u45 45) u109 109)⟩,⟨Z755,Z1533,(R (R u117 Z2750 117) u119 119),(R (R Z4127 u45 45) u109 109)⟩,⟨(R Z965 u81 81),(R u98 Z1936 98),Z3105,(R Z965 u81 81)⟩⟩,⟨⟨(R u103 Z336 103),Z1214,Z2223,Z3618⟩,⟨Z556,Z1424,(R u55 Z2595 55),Z3938⟩,⟨Z786,Z1644,Z2859,Z786⟩,⟨(R u82 Z1009 82),(R u103 Z1999 103),(R (R Z3200 u61 61) u64 64),(R u82 Z1009 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),(R u18 Z1093 18),Z2052,Z3325⟩,⟨Z403,Z1264,Z2267,Z3799⟩,⟨Z616,(R (R Z1471 u31 31) u61 61),Z2655,Z4039⟩,⟨Z822,(R u103 Z1790 103),(R (R (R u57 Z2935 57) u59 59) u61 61),Z822⟩⟩,⟨⟨(R u1 Z195 1),(R u55 Z1139 55),(R u34 Z2137 34),Z3463⟩,⟨Z459,(R u82 Z1334 82),Z2369,Z3875⟩,⟨(R u14 Z674 14),Z1502,(R u117 Z2732 117),Z4070⟩,⟨(R Z940 u17 17),(R u98 Z1840 98),(R u127 Z3051 127),(R Z940 u17 17)⟩⟩,⟨⟨Z308,Z1190,Z2200,Z3575⟩,⟨Z541,(R Z1393 u95 95),(R Z2461 u64 64),Z3916⟩,⟨(R Z774 u95 95),(R Z1547 u78 78),(R u117 Z2781 117),Z4135⟩,⟨(R u18 Z972 18),(R u98 Z1943 98),Z3117,(R u18 Z972 18)⟩⟩,⟨⟨Z343,Z1218,Z2230,Z3639⟩,⟨Z560,Z1428,Z2622,Z3965⟩,⟨(R u14 Z790 14),(R (R Z1654 u95 95) u128 128),(R u55 Z2865 55),(R u14 Z790 14)⟩,⟨Z1021,(R (R u103 Z2008 103) u119 119),Z3220,Z1021⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z1057,Z2031,(R Z3225 u128 128)⟩,⟨Z353,Z1226,Z2253,Z3722⟩,⟨Z590,Z1436,Z2630,Z3975⟩,⟨Z795,(R u98 Z1735 98),Z2898,Z795⟩⟩,⟨⟨(R u65 Z129 65),(R u82 Z1114 82),Z2057,Z3337⟩,⟨(R u1 Z411 1),Z1288,Z2272,Z3841⟩,⟨(R u14 Z621 14),Z1481,Z2680,Z4048⟩,⟨(R Z827 u78 78),(R u34 Z1810 34),(R Z2991 u50 50),(R Z827 u78 78)⟩⟩,⟨⟨(R u65 Z227 65),Z1158,(R u98 Z2154 98),Z3491⟩,⟨Z512,(R (R Z1366 u31 31) u59 59),(R u127 Z2414 127),Z3895⟩,⟨Z724,Z1513,(R u117 Z2743 117),(R (R Z4114 u45 45) u109 109)⟩,⟨Z951,(R u117 (R u103 Z1894 103) 117),Z3071,Z951⟩⟩,⟨⟨Z329,Z1199,Z2216,Z3593⟩,⟨Z546,Z1401,(R Z2484 u128 128),Z3924⟩,⟨(R u14 Z779 14),Z1606,Z2793,Z4156⟩,⟨(R u18 Z985 18),(R u103 Z1985 103),(R Z3123 u128 128),(R u18 Z985 18)⟩⟩⟩,⟨⟨⟨(R u1 Z99 1),(R u117 Z1064 117),(R u103 Z2042 103),(R u127 Z3253 127)⟩,⟨Z385,Z1230,Z2257,Z3759⟩,⟨Z608,Z1440,Z2640,Z4019⟩,⟨Z809,Z1746,(R (R Z2907 u119 119) u128 128),Z809⟩⟩,⟨⟨Z175,(R u82 Z1121 82),(R u57 Z2080 57),Z3395⟩,⟨(R u65 Z443 65),(R u82 Z1322 82),Z2329,Z3859⟩,⟨Z632,(R Z1494 u95 95),Z2691,(R (R Z4055 u45 45) u109 109)⟩,⟨(R u82 Z906 82),(R u98 Z1827 98),Z3010,(R u82 Z906 82)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3506⟩,⟨Z522,Z1371,(R u127 Z2427 127),Z3902⟩,⟨(R (R Z750 u31 31) u47 47),Z1527,(R (R u117 Z2747 117) u119 119),Z4122⟩,⟨Z962,(R u34 Z1918 34),(R (R Z3096 u59 59) u64 64),Z962⟩⟩,⟨⟨(R u103 Z333 103),Z1211,Z2220,Z3614⟩,⟨Z551,Z1413,(R (R (R (R Z2511 u17 17) u33 33) u50 50) u53 53),Z3931⟩,⟨Z783,(R (R Z1630 u31 31) u64 64),(R u63 (R u55 Z2811 55) 63),Z4167⟩,⟨(R u82 Z1000 82),(R u103 Z1991 103),Z3177,(R u82 Z1000 82)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z1076,(R u103 Z2046 103),Z3317⟩,⟨Z400,Z1235,Z2262,Z3764⟩,⟨Z613,Z1447,(R Z2645 u119 119),Z4033⟩,⟨Z813,Z1780,(R u57 Z2922 57),Z813⟩⟩,⟨⟨(R Z190 u66 66),(R u55 Z1133 55),(R (R (R Z2116 u97 97) u109 109) u121 121),Z3456⟩,⟨(R u65 Z450 65),(R u82 Z1329 82),(R u14 Z2344 14),Z3866⟩,⟨(R (R Z667 u78 78) u109 109),(R Z1499 u95 95),(R Z2697 u114 114),Z4063⟩,⟨Z917,(R u98 Z1837 98),(R (R Z3016 u114 114) u121 121),Z917⟩⟩,⟨⟨Z277,Z1182,Z2174,Z3543⟩,⟨Z531,(R Z1389 u95 95),(R (R Z2458 u47 47) u64 64),Z3909⟩,⟨Z757,Z1535,(R (R u117 Z2752 117) u119 119),(R (R Z4129 u45 45) u109 109)⟩,⟨(R Z966 u81 81),(R u98 Z1937 98),Z3106,(R Z966 u81 81)⟩⟩,⟨⟨Z340,Z1215,Z2224,Z3619⟩,⟨Z557,Z1425,Z2598,Z3939⟩,⟨Z787,Z1646,(R u55 Z2860 55),Z787⟩,⟨(R u82 Z1010 82),(R u103 Z2002 103),(R (R Z3201 u61 61) u64 64),(R u82 Z1010 82)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),(R u82 Z1103 82),Z2053,Z3327⟩,⟨Z404,Z1267,Z2268,Z3830⟩,⟨Z617,(R (R Z1473 u31 31) u61 61),Z2656,(R (R Z4040 u45 45) u109 109)⟩,⟨Z823,(R u103 Z1791 103),(R (R (R u57 Z2938 57) u59 59) u61 61),Z823⟩⟩,⟨⟨(R u1 Z205 1),(R u55 Z1142 55),(R u98 Z2145 98),Z3464⟩,⟨Z489,Z1337,(R (R Z2377 u78 78) u109 109),Z3876⟩,⟨(R u14 Z675 14),(R u14 Z1503 14),(R u117 Z2733 117),Z4073⟩,⟨(R Z941 u17 17),(R u98 Z1841 98),(R u127 Z3061 127),(R Z941 u17 17)⟩⟩,⟨⟨Z314,Z1191,Z2203,Z3578⟩,⟨Z542,Z1394,Z2474,Z3917⟩,⟨(R Z775 u95 95),(R Z1549 u78 78),(R u117 Z2782 117),Z4137⟩,⟨(R u18 Z981 18),(R u98 Z1948 98),(R Z3118 u128 128),(R u18 Z981 18)⟩⟩,⟨⟨(R u103 Z344 103),Z1222,Z2233,Z3641⟩,⟨Z562,Z1429,Z2623,Z3966⟩,⟨(R u14 Z791 14),(R (R Z1655 u95 95) u128 128),(R u55 Z2866 55),(R u14 Z791 14)⟩,⟨Z1023,(R (R u103 Z2009 103) u119 119),Z3221,Z1023⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R u117 Z1058 117),(R u103 Z2039 103),(R Z3226 u128 128)⟩,⟨Z377,Z1227,Z2254,Z3724⟩,⟨Z596,Z1437,Z2634,Z3977⟩,⟨Z796,(R u98 Z1736 98),Z2901,Z796⟩⟩,⟨⟨(R u65 Z130 65),(R u82 Z1115 82),Z2063,Z3339⟩,⟨(R u1 Z424 1),(R u18 Z1305 18),Z2273,Z3849⟩,⟨(R u14 Z624 14),Z1482,Z2681,Z4049⟩,⟨(R Z829 u78 78),(R u34 Z1811 34),Z3003,(R Z829 u78 78)⟩⟩,⟨⟨(R u65 Z231 65),Z1161,(R u98 Z2157 98),Z3495⟩,⟨Z513,(R (R Z1367 u31 31) u59 59),(R u127 (R u103 Z2416 103) 127),Z3897⟩,⟨(R (R Z747 u31 31) u47 47),(R u14 Z1514 14),(R u117 Z2744 117),Z4115⟩,⟨Z952,Z1905,(R (R Z3092 u59 59) u64 64),Z952⟩⟩,⟨⟨(R u103 Z330 103),Z1200,Z2217,Z3595⟩,⟨Z547,Z1404,(R Z2485 u128 128),Z3925⟩,⟨(R u14 Z780 14),Z1617,Z2794,Z4157⟩,⟨(R u82 Z997 82),(R u103 Z1986 103),(R u127 (R u117 Z3152 117) 127),(R u82 Z997 82)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R u117 Z1065 117),(R u103 Z2043 103),(R u127 Z3255 127)⟩,⟨Z387,Z1231,Z2258,Z3760⟩,⟨Z610,Z1441,(R Z2641 u119 119),(R (R Z4024 u45 45) u109 109)⟩,⟨Z810,(R u103 Z1777 103),(R (R Z2909 u119 119) u128 128),Z810⟩⟩,⟨⟨Z184,Z1126,Z2094,Z3434⟩,⟨(R u65 Z446 65),(R u82 Z1323 82),Z2341,Z3860⟩,⟨Z656,(R Z1495 u95 95),Z2693,Z4056⟩,⟨(R u82 Z907 82),(R u98 Z1828 98),(R (R Z3012 u114 114) u121 121),(R u82 Z907 82)⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1179 u95 95) u119 119),(R u98 Z2163 98),Z3521⟩,⟨Z525,Z1375,(R u127 (R u103 Z2428 103) 127),Z3903⟩,⟨Z752,Z1528,(R (R u117 Z2748 117) u119 119),Z4123⟩,⟨Z963,(R u34 Z1923 34),Z3099,Z963⟩⟩,⟨⟨Z334,Z1212,Z2221,Z3615⟩,⟨Z554,Z1421,(R (R (R (R Z2538 u81 81) u97 97) u114 114) u121 121),Z3934⟩,⟨Z784,(R (R Z1631 u31 31) u64 64),(R u63 (R u55 Z2815 55) 63),Z784⟩,⟨(R u82 Z1007 82),(R u103 Z1993 103),(R (R Z3198 u61 61) u64 64),(R u82 Z1007 82)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R u18 Z1077 18),(R u103 Z2047 103),Z3318⟩,⟨Z401,(R u57 Z1248 57),Z2265,Z3765⟩,⟨Z614,(R (R Z1469 u31 31) u61 61),(R Z2646 u119 119),Z4034⟩,⟨Z820,Z1782,(R (R (R u57 Z2933 57) u59 59) u61 61),Z820⟩⟩,⟨⟨(R Z191 u66 66),Z1135,(R u34 Z2122 34),Z3460⟩,⟨(R u65 Z452 65),(R u82 Z1331 82),(R u14 Z2345 14),Z3873⟩,⟨(R (R Z668 u78 78) u109 109),Z1500,(R Z2699 u114 114),Z4064⟩,⟨Z934,(R u98 Z1838 98),(R u127 Z3049 127),Z934⟩⟩,⟨⟨(R (R Z298 u66 66) u78 78),Z1184,(R (R Z2193 u47 47) u59 59),Z3572⟩,⟨Z532,(R Z1390 u95 95),(R (R Z2459 u47 47) u64 64),Z3912⟩,⟨Z772,Z1539,Z2753,(R (R Z4131 u45 45) u109 109)⟩,⟨(R Z967 u81 81),(R u98 Z1938 98),Z3111,(R Z967 u81 81)⟩⟩,⟨⟨(R u103 Z341 103),Z1216,Z2228,Z3620⟩,⟨Z558,Z1426,(R u55 Z2601 55),Z3963⟩,⟨(R u14 Z788 14),Z1649,(R u55 Z2862 55),(R u14 Z788 14)⟩,⟨(R u82 Z1011 82),(R (R u103 Z2005 103) u119 119),Z3210,(R u82 Z1011 82)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u82 Z1107 82),Z2054,Z3328⟩,⟨Z405,Z1273,Z2269,Z3833⟩,⟨Z618,Z1478,(R Z2670 u50 50),Z4041⟩,⟨(R Z824 u78 78),Z1792,Z2965,(R Z824 u78 78)⟩⟩,⟨⟨(R u1 Z211 1),(R u55 Z1148 55),(R u98 Z2148 98),Z3465⟩,⟨Z501,Z1341,(R (R Z2378 u78 78) u109 109),Z3878⟩,⟨(R u14 Z681 14),Z1504,(R u117 Z2734 117),Z4075⟩,⟨Z948,Z1850,(R u127 Z3062 127),Z948⟩⟩,⟨⟨Z317,Z1192,Z2205,Z3579⟩,⟨Z543,Z1395,Z2476,Z3919⟩,⟨(R Z776 u95 95),(R Z1550 u78 78),(R u117 Z2783 117),Z4139⟩,⟨(R u18 Z982 18),(R u98 Z1949 98),(R Z3119 u128 128),(R u18 Z982 18)⟩⟩,⟨⟨(R u103 Z345 103),Z1223,Z2242,Z3716⟩,⟨Z564,Z1430,Z2624,Z3970⟩,⟨(R u14 Z792 14),(R (R Z1656 u95 95) u128 128),(R u55 Z2869 55),(R u14 Z792 14)⟩,⟨(R (R Z1046 u17 17) u53 53),(R (R u103 Z2010 103) u119 119),Z3222,(R (R Z1046 u17 17) u53 53)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
