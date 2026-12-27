import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1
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
private def s2360860 : Store4 := (node (node (node (node (node (lf 9518817198302440800262) (lf 4353710855362368127014) (lf 127558852821158) (lf 16644595832)) (node (lf 114908697059469) (lf 614467) (lf 4722911483302723125304) (lf 114908697059469)) (node (lf 990895282651873420) (lf 114362766901390) (lf 95667175669776) (lf 990895282651873420)) (node (lf 11745452171) (lf 123709622509721) (lf 16644333688) (lf 11745452171))) (node (node (lf 10134610055) (lf 106115288604825) (lf 1941731) (lf 933978)) (node (lf 14161240211) (lf 1876181) (lf 974943) (lf 14161240211)) (node (lf 53328528744465) (lf 132505178579089) (lf 10939990040) (lf 53328528744465)) (node (lf 61026049810471) (lf 423388948615217178) (lf 136351119769646) (lf 61026049810471))) (node (node (lf 10403045515) (lf 35738222026797) (lf 62129856946257) (lf 16644874360)) (node (lf 10268893319) (lf 15638012103) (lf 3162371) (lf 10268893319)) (node (lf 1876137) (lf 14832836821) (lf 10940022812) (lf 1876137)) (node (lf 62126769446959) (lf 6510338139) (lf 12885426234) (lf 62126769446959))) (node (node (lf 9731956875) (lf 4362592303) (lf 112434528969722038816768052) (lf 9731956875)) (node (lf 50031738724379) (lf 5436448781) (lf 3162439) (lf 50031738724379)) (node (lf 3825606697) (lf 118761685926038) (lf 1335350) (lf 3825606697)) (node (lf 132504104607913) (lf 13060808269526108487714) (lf 15369502784) (lf 132504104607913)))) (node (node (node (lf 1597575) (lf 1515577) (lf 1908841) (lf 14362124374)) (node (lf 792713258540826760) (lf 1663171) (lf 136905573990584) (lf 792713258540826760)) (node (lf 10335993998) (lf 1712209) (lf 13087408144) (lf 10335993998)) (node (lf 3288702989) (lf 136904298930389) (lf 11677417518) (lf 3288702989))) (node (node (lf 13355901063) (lf 864792845361676440) (lf 1859755) (lf 15369764960)) (node (lf 99516339658901) (lf 14430052551) (lf 778303) (lf 99516339658901)) (node (lf 352291) (lf 8855446076609772716176) (lf 105563317338136) (lf 352291)) (node (lf 97318524510351) (lf 53332555817037) (lf 548918) (lf 97318524510351))) (node (node (lf 13624369291) (lf 68723570860077) (lf 132507057660081) (lf 15435972710)) (node (lf 963853893275631750) (lf 14027399305) (lf 3350935) (lf 963853893275631750)) (node (lf 1026919682631073954) (lf 14832803989) (lf 105563585773596) (lf 1026919682631073954)) (node (lf 97318524526737) (lf 4722803383716721393744) (lf 737338) (lf 97318524526737))) (node (node (lf 9731956871) (lf 1581121) (lf 8121147495) (lf 9731956871)) (node (lf 10537361547) (lf 13758980237) (lf 3162467) (lf 10537361547)) (node (lf 12416589993) (lf 53332287348821) (lf 14362001443) (lf 12416589993)) (node (lf 8855234388183685070992) (lf 1876195) (lf 136352327729216) (lf 8855234388183685070992)))) (node (node (node (lf 1335443) (lf 35737953558553) (lf 132506789404841) (lf 14362230870)) (node (lf 936845489248239752) (lf 1646787) (lf 576529479565672508) (lf 936845489248239752)) (node (lf 10335993998) (lf 14027432081) (lf 15369109520) (lf 10335993998)) (node (lf 11879686285) (lf 123709622395033) (lf 117659421818926) (lf 11879686285))) (node (node (lf 900812294115631238) (lf 1116998273120665752) (lf 16175177933) (lf 136354475212896)) (node (lf 954862087519248530) (lf 15503909063) (lf 8658067553) (lf 954862087519248530)) (node (lf 1400995) (lf 963886882651390098) (lf 123155503644696) (lf 1400995)) (node (lf 96768768688294) (lf 68725987057749) (lf 15033172022) (lf 96768768688294))) (node (node (lf 112709673787531) (lf 68723839311901) (lf 132506990543024) (lf 136355548954736)) (node (lf 119307280507017) (lf 1663051) (lf 3309861) (lf 119307280507017)) (node (lf 30239724199943) (lf 4353854988144777773078) (lf 123155772080156) (lf 30239724199943)) (node (lf 132503030849705) (lf 123709890961617) (lf 16107044922) (lf 132503030849705))) (node (node (lf 11745222795) (lf 4722659250934311682080) (lf 7986896983) (lf 11745222795)) (node (lf 3394471143134332141580) (lf 15906611405) (lf 3309941) (lf 3394471143134332141580)) (node (lf 15637881001) (lf 66526426882073) (lf 15033720928) (lf 15637881001)) (node (lf 63225878470707) (lf 1892455) (lf 737347) (lf 63225878470707)))) (node (node (node (lf 4764917767) (lf 66524816023577) (lf 9150666052579048063144) (lf 827482)) (node (lf 10134659219) (lf 1745097) (lf 1056879) (lf 10134659219)) (node (lf 35736342732817) (lf 15101206673) (lf 136349106503696) (lf 35736342732817)) (node (lf 1433647) (lf 9150562459341049888920) (lf 15369355310) (lf 1433647))) (node (node (lf 5033385995) (lf 279256166205571098) (lf 7584210991) (lf 16108003440)) (node (lf 47832446984211) (lf 5436416071) (lf 8658034753) (lf 47832446984211)) (node (lf 1417379) (lf 14564368595) (lf 131951596797976) (lf 1417379)) (node (lf 1450033) (lf 123160135106764) (lf 16107044918) (lf 1450033))) (node (node (lf 112711552966797) (lf 105565801250972) (lf 531488535422320690) (lf 16644014200)) (node (lf 972878684850667668) (lf 1663115) (lf 3350935) (lf 972878684850667668)) (node (lf 127005338427527) (lf 119311441649815) (lf 10469916700) (lf 127005338427527)) (node (lf 106114751766673) (lf 15101264080) (lf 13087801408) (lf 106114751766673))) (node (node (lf 1171591) (lf 12953551032) (lf 2039929) (lf 1171591)) (node (lf 121508719730837) (lf 14027415695) (lf 3219847) (lf 121508719730837)) (node (lf 32438747488267) (lf 136903762043093) (lf 16107462768) (lf 32438747488267)) (node (lf 12416622741) (lf 128108608643239) (lf 15436636262) (lf 12416622741))))) (node (node (node (node (lf 1138823) (lf 4353710855362368126998) (lf 1044962122311188646) (lf 1597564)) (node (lf 97316511015049) (lf 680003) (lf 136905641238713) (lf 97316511015049)) (node (lf 990895282651824268) (lf 13960298638) (lf 9664118800) (lf 990895282651824268)) (node (lf 783720904639398026) (lf 136903762043081) (lf 1015843) (lf 783720904639398026))) (node (node (lf 11208351879) (lf 136902151184553) (lf 15906660555) (lf 16643981402)) (node (lf 117108257235091) (lf 1026937276964864194) (lf 974911) (lf 117108257235091)) (node (lf 53330676293657) (lf 132506252353737) (lf 95667712540696) (lf 53330676293657)) (node (lf 4058562945784431853582) (lf 423388398255423514) (lf 11677958190) (lf 4058562945784431853582))) (node (node (lf 11476787339) (lf 35738222026781) (lf 62129856716849) (lf 1015909)) (node (lf 14429659287) (lf 13490512009) (lf 3187075) (lf 14429659287)) (node (lf 1482925) (lf 16443449557) (lf 95667980976156) (lf 1482925)) (node (lf 62125695688721) (lf 6510338135) (lf 548922) (lf 62125695688721))) (node (node (lf 96216999387275) (lf 4228341815) (lf 136905641074869) (lf 96216999387275)) (node (lf 50031738707987) (lf 14027432139) (lf 3162443) (lf 50031738707987)) (node (lf 11879653543) (lf 118761685827734) (lf 1335354) (lf 11879653543)) (node (lf 132503030800529) (lf 1035953273856082082) (lf 126456722931776) (lf 132503030800529)))) (node (node (node (lf 1204363) (lf 35737953558581) (lf 66528037642343) (lf 15369683030)) (node (lf 936828446616682632) (lf 1728707) (lf 136904768684216) (lf 936828446616682632)) (node (lf 1261718) (lf 62128917192721) (lf 117657408552976) (lf 1261718)) (node (lf 11879686315) (lf 123709622493337) (lf 105564793733166) (lf 11879686315))) (node (node (lf 13356032135) (lf 1116998273120764072) (lf 1663147) (lf 126458870415456)) (node (lf 117108525703317) (lf 15503794375) (lf 576525630872207422) (lf 117108525703317)) (node (lf 417827) (lf 1728595) (lf 13087473688) (lf 417827)) (node (lf 97318524477583) (lf 68725987057755) (lf 1597494) (lf 97318524477583))) (node (node (lf 13624500363) (lf 68723570860061) (lf 132506789224625) (lf 136354877866086)) (node (lf 1253401) (lf 15638143177) (lf 3293473) (lf 1253401)) (node (lf 1368103) (lf 1761367) (lf 13087506460) (lf 1368103)) (node (lf 132503030849709) (lf 4722803383716721393696) (lf 15033172026) (lf 132503030849709))) (node (node (lf 11745239183) (lf 35738221944865) (lf 8121147479) (lf 11745239183)) (node (lf 85772310036618) (lf 14832771277) (lf 3195235) (lf 85772310036618)) (node (lf 11879653513) (lf 53332287348809) (lf 14362632278) (lf 11879653513)) (node (lf 8855301943827363070096) (lf 1908965) (lf 12885917760) (lf 8855301943827363070096)))) (node (node (node (lf 1597587) (lf 66524816023607) (lf 136904835915945) (lf 136353804124246)) (node (lf 1204243) (lf 1679555) (lf 576529479565541436) (lf 1204243)) (node (lf 18143888220177) (lf 15101206729) (lf 126453501706256) (lf 18143888220177)) (node (lf 15906250925) (lf 136904298930329) (lf 11677679662) (lf 15906250925))) (node (node (lf 900812294652502150) (lf 32439015923739) (lf 16175177901) (lf 15033401440)) (node (lf 1237015) (lf 14430036103) (lf 8658067521) (lf 1237015)) (node (lf 1859747) (lf 116562394103954) (lf 10201374744) (lf 1859747)) (node (lf 96768768688270) (lf 68725987057693) (lf 827446) (lf 96768768688270))) (node (node (lf 112710479093899) (lf 106115557138589) (lf 132506722107568) (lf 16107143280)) (node (lf 119309428007049) (lf 1486229663507824650) (lf 3326245) (lf 119309428007049)) (node (lf 56628540203047) (lf 4353854988144777674774) (lf 15369207836) (lf 56628540203047)) (node (lf 106114751783057) (lf 123709823844560) (lf 933946) (lf 106114751783057))) (node (node (lf 1171595) (lf 4722659250934043246624) (lf 7986896951) (lf 1171595)) (node (lf 103914386186389) (lf 14832738445) (lf 3342709) (lf 103914386186389)) (node (lf 15637749897) (lf 53332287332377) (lf 1876131) (lf 15637749897)) (node (lf 1482805) (lf 4353927054535982366758) (lf 1597530) (lf 1482805)))) (node (node (node (lf 9597689991) (lf 106115288703129) (lf 8855486620552901755048) (lf 1876058)) (node (lf 10403094675) (lf 1876169) (lf 1056863) (lf 10403094675)) (node (lf 53328528777233) (lf 16174948497) (lf 9664692240) (lf 53328528777233)) (node (lf 26941189349415) (lf 9150593986187843141784) (lf 126455514972206) (lf 26941189349415))) (node (node (lf 9597722763) (lf 279255615845777434) (lf 7449927727) (lf 933989)) (node (lf 47832446984199) (lf 5973352521) (lf 8657969249) (lf 47832446984199)) (node (lf 1482915) (lf 14832804051) (lf 10201481240) (lf 1482915)) (node (lf 35737416622125) (lf 123160135106716) (lf 933942) (lf 35737416622125))) (node (node (lf 918828891648401546) (lf 103915929829532) (lf 531487984525656114) (lf 918828891648401546)) (node (lf 972878684850667656) (lf 1679437) (lf 3178821) (lf 972878684850667656)) (node (lf 783718705347707014) (lf 118211661586583) (lf 136349911810076) (lf 783718705347707014)) (node (lf 132504104607917) (lf 123709823844560) (lf 117660629778496) (lf 132504104607917))) (node (node (lf 11745222791) (lf 12953551024) (lf 4722911483303528562776) (lf 11745222791)) (node (lf 846763051944411276) (lf 14027382927) (lf 83572547584016) (lf 846763051944411276)) (node (lf 10994466657705893576714) (lf 119311441764505) (lf 933923) (lf 10994466657705893576714)) (node (lf 16443187381) (lf 128108608413863) (lf 16107724912) (lf 16443187381))))) (node (node (node (node (lf 1204359) (lf 4353710855362368028694) (lf 127558852591782) (lf 14362034262)) (node (lf 114908697059465) (lf 811075) (lf 136905574121688) (lf 114908697059465)) (node (lf 10403111055) (lf 13960265870) (lf 9664151568) (lf 10403111055)) (node (lf 3020251149) (lf 119311441666201) (lf 1335420) (lf 3020251149))) (node (node (lf 13355835527) (lf 136902151184537) (lf 15906463915) (lf 1015898)) (node (lf 99516339626131) (lf 1630279) (lf 909407) (lf 99516339626131)) (node (lf 53330676293649) (lf 123709085524113) (lf 10200989720) (lf 53330676293649)) (node (lf 4058562945784431820814) (lf 1810525) (lf 475190) (lf 4058562945784431820814))) (node (node (lf 13624270987) (lf 68723839311931) (lf 62129722499121) (lf 1876092)) (node (lf 14429642899) (lf 14564335817) (lf 3293443) (lf 14429642899)) (node (lf 1876141) (lf 14564368533) (lf 10469425180) (lf 1876141)) (node (lf 62126769446929) (lf 6376087639) (lf 1597498) (lf 62126769446929))) (node (node (lf 9731956875) (lf 4228341807) (lf 134705476960436) (lf 9731956875)) (node (lf 50031738707979) (lf 14832738507) (lf 3342667) (lf 50031738707979)) (node (lf 12416524455) (lf 118211594469526) (lf 12886237248) (lf 12416524455)) (node (lf 132504104607889) (lf 827491) (lf 131954281152576) (lf 132504104607889)))) (node (node (node (lf 1335435) (lf 66524279136309) (lf 136905372803303) (lf 126458199326806)) (node (lf 936845489248256140) (lf 1859779) (lf 1121530463204868280) (lf 936845489248256140)) (node (lf 1261710) (lf 15101206733) (lf 9664413712) (lf 1261710)) (node (lf 12684992683) (lf 136903762026649) (lf 11677491246) (lf 12684992683))) (node (node (lf 84122371432583) (lf 1116998273120764056) (lf 129757540335786) (lf 131956428636256)) (node (lf 117110136348821) (lf 13490512007) (lf 8658067577) (lf 117110136348821)) (node (lf 811043) (lf 63228026216531) (lf 117657945423896) (lf 811043)) (node (lf 96218744414351) (lf 53332555816989) (lf 14362001462) (lf 96218744414351))) (node (node (lf 42333143965709) (lf 68723839311925) (lf 132506990739664) (lf 15436054630)) (node (lf 119307280507029) (lf 14564270217) (lf 3178789) (lf 119307280507029)) (node (lf 30239724216359) (lf 52232641470487) (lf 117658213859356) (lf 30239724216359)) (node (lf 106114751783081) (lf 4722803383716721328160) (lf 1876026) (lf 106114751783081))) (node (node (lf 1187983) (lf 4722659250934311747632) (lf 8121147447) (lf 1187983)) (node (lf 33537319477275) (lf 15906513101) (lf 3342691) (lf 33537319477275)) (node (lf 15637815465) (lf 66526963769431) (lf 737315) (lf 15637815465)) (node (lf 32439284441139) (lf 1941733) (lf 14362001475) (lf 32439284441139)))) (node (node (node (lf 873787397950750854) (lf 66524279136297) (lf 136905372803273) (lf 14362312790)) (node (lf 1812127763) (lf 1745091) (lf 576529479028670524) (lf 1812127763)) (node (lf 35736342732825) (lf 16174948553) (lf 131951059927056) (lf 35736342732825)) (node (lf 12684992653) (lf 136903761928345) (lf 123156980039726) (lf 12684992653))) (node (node (lf 1138699) (lf 279256166205636650) (lf 1080994217999302828) (lf 15436914790)) (node (lf 30238247673875) (lf 15503777927) (lf 8658034801) (lf 30238247673875)) (node (lf 10773348927599370633250) (lf 117661905731730) (lf 15369175064) (lf 10773348927599370633250)) (node (lf 96768768655502) (lf 123709890928797) (lf 1876022) (lf 96768768655502))) (node (node (lf 95118293082253) (lf 106115557073053) (lf 1085497268139327664) (lf 16643981426)) (node (lf 828746454143238280) (lf 1679563) (lf 3244331) (lf 828746454143238280)) (node (lf 96218610196615) (lf 4353854987594686316566) (lf 126454307012636) (lf 96218610196615)) (node (lf 132504104607919) (lf 15101296856) (lf 16643981370) (lf 132504104607919))) (node (node (lf 11745222795) (lf 106115490054320) (lf 7986798647) (lf 11745222795)) (node (lf 121506572230805) (lf 8707854109071898132620) (lf 3252619) (lf 121506572230805)) (node (lf 1400875) (lf 66526963769369) (lf 15436374118) (lf 1400875)) (node (lf 3825639445) (lf 4353927053985891008550) (lf 15033983072) (lf 3825639445)))) (node (node (node (lf 10134560903) (lf 136902151184565) (lf 9150634525732254580904) (lf 15435874394)) (node (lf 10403111059) (lf 1745101) (lf 1056831) (lf 10403111059)) (node (lf 53330676293661) (lf 132506252353741) (lf 85772107743256) (lf 53330676293661)) (node (lf 61026184060971) (lf 423388948615282762) (lf 131953073193006) (lf 61026184060971))) (node (node (lf 10403029131) (lf 1548349) (lf 1648379043718676526) (lf 1876082)) (node (lf 10268893331) (lf 14027399367) (lf 8657969217) (lf 10268893331)) (node (lf 1417385) (lf 16443416787) (lf 136349643374616) (lf 1417385)) (node (lf 35737416622121) (lf 123160135041180) (lf 16643981366) (lf 35737416622121))) (node (node (lf 918828892453707914) (lf 4362592315) (lf 2007157) (lf 918828892453707914)) (node (lf 972878684850651272) (lf 7315497035) (lf 3293509) (lf 972878684850651272)) (node (lf 1035920284480454790) (lf 118761685926086) (lf 10469998620) (lf 1035920284480454790)) (node (lf 132503030833297) (lf 1859683) (lf 12885639232) (lf 132503030833297))) (node (node (lf 1433743) (lf 12953518256) (lf 4722911483303528562744) (lf 1433743)) (node (lf 990878240020267148) (lf 13624729743) (lf 85771570872336) (lf 990878240020267148)) (node (lf 96218878664843) (lf 123709622509769) (lf 1335410) (lf 96218878664843)) (node (lf 12685058197) (lf 127008828350631) (lf 933955) (lf 12685058197))))) (node (node (node (node (lf 1335431) (lf 4353710854812276670486) (lf 127008761233574) (lf 123159664394326)) (node (lf 114910844559497) (lf 1630403) (lf 136905574121656) (lf 114910844559497)) (node (lf 10335993998) (lf 13557612686) (lf 105562780467216) (lf 10335993998)) (node (lf 7315234859) (lf 136903762043033) (lf 11677384750) (lf 7315234859))) (node (node (lf 11208417415) (lf 136901614182553) (lf 1859787) (lf 15033213024)) (node (lf 117108525670547) (lf 12027736542807803314182) (lf 909375) (lf 117108525670547)) (node (lf 10625756967207516176400) (lf 132506252353681) (lf 10201022488) (lf 10625756967207516176400)) (node (lf 4058562945234340462606) (lf 53332555817045) (lf 12885426230) (lf 4058562945234340462606))) (node (node (lf 11476885643) (lf 68723570860085) (lf 132507057856689) (lf 131956831289446)) (node (lf 14429642887) (lf 15638077641) (lf 3326211) (lf 14429642887)) (node (lf 1876149) (lf 16443482325) (lf 10469457948) (lf 1876149)) (node (lf 106114751783085) (lf 1843297) (lf 14362001466) (lf 106114751783085))) (node (node (lf 9731956871) (lf 4228309039) (lf 8121147507) (lf 9731956871)) (node (lf 10537361555) (lf 15906480331) (lf 3318163) (lf 10537361555)) (node (lf 15637749927) (lf 1777753) (lf 1597603) (lf 15637749927)) (node (lf 7084346957107568115856) (lf 958565) (lf 12885835840) (lf 7084346957107568115856)))) (node (node (node (lf 1597579) (lf 35737953558569) (lf 132506789404873) (lf 131955757547606)) (node (lf 936845489248256136) (lf 11953940565911115726914) (lf 576529479565672540) (lf 936845489248256136)) (node (lf 1228942) (lf 16174948557) (lf 123154966773776) (lf 1228942)) (node (lf 12685025453) (lf 136904298930377) (lf 13087653934) (lf 12685025453))) (node (node (lf 92919001391241) (lf 1116994424494424216) (lf 1941613) (lf 15033319520)) (node (lf 954862087250813074) (lf 127008023060679) (lf 8658067569) (lf 954862087250813074)) (node (lf 1368227) (lf 118211795902611) (lf 10201284632) (lf 1368227)) (node (lf 792729753094504590) (lf 68725718605853) (lf 737334) (lf 792729753094504590))) (node (node (lf 86321394720907) (lf 68723839311917) (lf 132506990739632) (lf 16107061360)) (node (lf 101715094462601) (lf 15638012041) (lf 3227941) (lf 101715094462601)) (node (lf 56628540153895) (lf 4353854988144777773126) (lf 10469720092) (lf 56628540153895)) (node (lf 97318524493969) (lf 4722803383716452892704) (lf 15435874362) (lf 97318524493969))) (node (node (lf 11745239183) (lf 4722659250934311747616) (lf 7986896999) (lf 11745239183)) (node (lf 3394471143134332141588) (lf 14027432077) (lf 3211631) (lf 3394471143134332141588)) (node (lf 12416524425) (lf 53332287348761) (lf 1335386) (lf 12416524425)) (node (lf 32439284424723) (lf 2007269) (lf 14362894422) (lf 32439284424723)))) (node (node (node (lf 1105927) (lf 66524279136281) (lf 136905372803241) (lf 15033172058)) (node (lf 5570256915) (lf 1679561) (lf 1056887) (lf 5570256915)) (node (lf 53328528777241) (lf 16175079633) (lf 9664610320) (lf 53328528777241)) (node (lf 15906349229) (lf 9150593986187843240088) (lf 11677769774) (lf 15906349229))) (node (node (lf 2885787659) (lf 279256166205636634) (lf 7584211047) (lf 16107044965)) (node (lf 47832447000599) (lf 8486466154191170060422) (lf 8658034785) (lf 47832447000599)) (node (lf 1384611) (lf 5973385237) (lf 126454038577176) (lf 1384611)) (node (lf 96218677297294) (lf 123709890863261) (lf 15435874358) (lf 96218677297294))) (node (node (lf 112711552868493) (lf 105565801316508) (lf 531488535422451762) (lf 1015922)) (node (lf 972861642219094152) (lf 13758980235) (lf 3326251) (lf 972861642219094152)) (node (lf 127005338443943) (lf 119311441748119) (lf 131951865233436) (lf 127005338443943)) (node (lf 132503030849681) (lf 15101296848) (lf 1015866) (lf 132503030849681))) (node (node (lf 11745222791) (lf 106115490054320) (lf 7986667575) (lf 11745222791)) (node (lf 103914386186381) (lf 14027415751) (lf 3187075) (lf 103914386186381)) (node (lf 32438747504683) (lf 123709622509781) (lf 16107044899) (lf 32438747504683)) (node (lf 12685090997) (lf 128108608643271) (lf 1876163) (lf 12685090997)))) (node (node (node (lf 13355786375) (lf 136901614280857) (lf 9150666052578913616040) (lf 16107044954)) (node (lf 14161207443) (lf 1876173) (lf 974959) (lf 14161207443)) (node (lf 35736342700049) (lf 123709085556881) (lf 10200834072) (lf 35736342700049)) (node (lf 61026184060967) (lf 423388948615282714) (lf 11677876270) (lf 61026184060967))) (node (node (lf 13624254603) (lf 35738222026805) (lf 1974385) (lf 16643981413)) (node (lf 118207768879251) (lf 14564270279) (lf 8657838145) (lf 118207768879251)) (node (lf 1482921) (lf 14295916693) (lf 10201563160) (lf 1482921)) (node (lf 35737416622097) (lf 121510263619740) (lf 1015862) (lf 35737416622097))) (node (node (lf 1171471) (lf 4362592311) (lf 68727597867123) (lf 1171471)) (node (lf 1269787) (lf 7315529805) (lf 3342661) (lf 1269787)) (node (lf 1035923583015338118) (lf 972895731106496662) (lf 11678277678) (lf 1035923583015338118)) (node (lf 106114751733905) (lf 13060754226330580041762) (lf 123158187999296) (lf 106114751733905))) (node (node (lf 1187857) (lf 581699) (lf 4722911483303528431672) (lf 1187857)) (node (lf 990895282651873428) (lf 13960298694) (lf 10939924496) (lf 990895282651873428)) (node (lf 11745468587) (lf 136904298930391) (lf 16643981347) (lf 11745468587)) (node (lf 16443220149) (lf 127558852821190) (lf 1597554) (lf 16443220149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x196e0e181c50b15 0x196c28081c10a0d 0x197616282a28cb7 0x197e18382bd0605) (w 0x198632384390b35 0x198421b843b0b39 0x198e0df82728cc3 0x14da1fac15307e9)) (q (w 0xc44181466586ea 0x18aa334c06f0ccf 0xa8a332c64b0cca 0x11a423d466b870a) (w 0x10dc255466d8816 0x97c10982008cdf 0x19ce0b3841e8ce3 0x197233ac0210609))) (q (q (w 0x19e6182867785c6 0x43233dc1c104e5 0x90c2ab467d81ce 0x11ee204847a8cff) (w 0x1a061858121079d 0x1a0e12e825f0b49 0x1a161e083c30c09 0x1a1430383c50c2d)) (q (w 0x168423585908d0b 0x11ac23b85bc8d0f 0x184c23685ac8d13 0x19e418346898d12) (w 0x11a423685b68cf3 0x16f423a864a8d17 0xac4289468b8d16 0x914136468d8a16)))) (q (q (q (w 0x1a4620584808d1f 0x1132349c24504dd 0xce433b4695862e 0x1a6610d81488d2f) (w 0xf6234dc39107b1 0x30c087469d862e 0x1a86061810a8d3f 0x1f408646a38b22)) (q (w 0x17bc2b580148d4b 0x1aa603e85868d4f 0xf62355c25d04e1 0x12cc31946ad8646) (w 0x17cc2b780148d5f 0x1ac635086848adf 0x1ace2c286030029 0x1ad62ec85650029))) (q (q (w 0x15c62b885f50029 0x1ade2e285630029 0x96a35cc0e701d2 0x1aee13c827d031e) (w 0x9ea35ec2b105fd 0x88434c46bf8326 0x19ae1bd866a8d33 0x15ba360c07d0b25)) (q (w 0x1cc2b846c380e6 0x1b1e03e85948d8b 0x1784364c30d0545 0x16b41e285ae8d97) (w 0x182c1e2861a8d9b 0xa8c2b980148d9f 0x16ac2b080148ae7 0x1b460be81b28ac3))))) (q (q (q (q (w 0x184a369c1c704f5 0x1b562ed85ad0426 0x16c42d6836d0b79 0x1b66039810c8daf) (w 0x162236dc07d0365 0x169434c8267038e 0x5222b1c5630b9a 0xa3a2b5c60b0ad6)) (q (w 0x16140a444db89b6 0xe4c34445858c8a 0x132426946998702 0x7d426f84c9826a) (w 0x1c408641f5851e 0x137e05e810a89a7 0x44236ec0730d69 0xa2c1b246df80e2))) (q (q (w 0x1f408846e1850e 0x12cc25685e88dc7 0x193420686528dcb 0x1ba6196839e8dcf) (w 0x1832375c3170ca5 0x18c2376c60f081a 0x1012377c4b1095a 0xf5a378c1570822)) (q (w 0x1f4186830305ca 0x1bd60ed827a8de7 0x1bde29f84af0a71 0x7f41a480f90161) (w 0x1be614382b681f3 0xbfc14482e50545 0x10dc2fd46fb87ae 0xc3437d46fd8bf2)))) (q (q (q (w 0x1c0604c80f88dff 0x1c0e04d80f30161 0x1c1612282430ab9 0x1c1e2ac82430ba5) (w 0x1c262a182510b45 0x1c2e143828d080d 0x1c362af858f0029 0x1c3e2ed83c50bb9)) (q (w 0x26c1a480f50161 0x3d619783608163 0xb1c20e437b86f6 0x121a388c451089e) (w 0x114a389c3eb07de 0x168238ac2c50596 0x10d238bc59106da 0xca238cc3ed05da))) (q (q (w 0x812194c299053a 0xad4182471b816e 0x8c409f822c8e3b 0x4f40a1822e845b) (w 0x12a424d86628463 0x1c860f882368e3f 0xd7a391c00501d5 0x1432392c2870516)) (q (w 0x1774360806d0e3e 0xdd423f471f8782 0x1ca60f884568e4f 0x96a395c3c10d85) (w 0x31400a472d83ee 0x126c348472f818e 0x133427b84c08d23 0x80a398c1350002)))))) (q (q (q (q (q (w 0xd362548459069a 0x9f4399c1b90349 0x20c06a473582a6 0x1ce616680308e6f) (w 0x124a39dc25104e1 0x1304000473d8496 0xaf437c44c18986 0x1c9e10b87268987)) (q (w 0x81239fc0290609 0x8441024741842e 0xc1c26183028e87 0x1d160dc82708987) (w 0x1a4e254849b0d25 0x9ca3a3c14b0409 0x84c29e47498372 0x85c23f474b8422))) (q (q (w 0x1d3e18a82a28e9b 0x4420d3c153034d 0xfa41f147518166 0x1e408743e38266) (w 0xd3622f834c8ea7 0x9ca3aac1530349 0x5d40db47578426 0x90c13747598296)) (q (w 0x8023adc4a90936 0x7c422d475d83e2 0x11c021810c8ebf 0x1d8e0f882028ec3) (w 0x1d960c6818f0365 0x2223b3c1630365 0xc54182476983be 0x1db6207844c8ed7)))) (q (q (q (w 0x1dbe31583c10c39 0x1b1603c872b0d89 0x1cae2e483c10b95 0x80a271c4f709c5) (w 0xc5c1e94771816e 0x1e403e870c8ee7 0xb3616680908eeb 0x7042ce81bf0a29)) (q (w 0x128434847778332 0x1de622685e48d23 0xa8a3bdc0b3040d 0xddc1be877d85aa) (w 0xaa41bb82a28eff 0x17723c0c36506c2 0x28400a47838782 0xaa41b147858092))) (q (q (w 0xbdc1b1478786fa 0xa8c19c833b07a6 0x177a3c4c7870f02 0xac418347838f06) (w 0x176418986ca8f17 0x1e3612585488d97 0x4323c7c37707a9 0xd843874791808e)) (q (w 0x1e5602387668f27 0xac4086815f02ba 0x31439786dd06ba 0xddc2b285d90f26) (w 0xd7a3c9c6cb0e1e 0xddc3c980270056 0xd923c9c70f0d96 0xa8a3cbc0270056))))) (q (q (q (q (w 0x1e4c3c147998682 0x1e6e03e83028f27 0x1e4c35e856502be 0xac180479d8e1e) (w 0x1e4e3c9879d0046 0x1af43cd807902bd 0x1c3c2b286cb0606 0x1b7603c86dc8f3b)) (q (w 0x57c0ae87950221 0xac158835b0d6a 0x1e7419786dd060e 0x1e0c3c9870f0aca) (w 0xf043c085de8f27 0x4443c285dd05aa 0x17640d9804b0e5e 0x1e4c38785650bc2))) (q (q (w 0xac40af815d02c6 0xbf4015870f0aca 0xcbc3be415f8f26 0x57c2f0872f06ca) (w 0x15943c98045002a 0x1e1a3bec70f0bb2 0x17641e085df0e5e 0x1df42ee870f0aca)) (q (w 0xd7a3bec793008a 0xc14365832f06ee 0x1cbc2ee83c10bbe 0x543be815f0e1e) (w 0x1e4c16c85d90aca 0x1e5c34b836286bf 0x1e4c38785e10bb2 0x1a5e1af802702be)))) (q (q (q (w 0xc123bec2170d21 0xd7c011815f0d2e 0x1a44204877882bf 0x5b420e435f8902) (w 0xa8a240c44d08a2 0x169a34bc37706fa 0xacc1b24779842e 0x12a425087408f0b)) (q (w 0x1e561c782a28f27 0xf142ed82d50f11 0x1e0c2f085d90bba 0x1e5e217848e8f13) (w 0xc04186869706c5 0xcbc36582fe8f3b 0xf042ef879d0dba 0x17843c483c50bb6))) (q (q (w 0x176c1b285dd0bb2 0xa8a3cec5dd078a 0x7ec232479f8676 0xd7a0fdc4850916) (w 0x17a43bc84a10936 0xe041bf82f10a52 0x17641ec83670d2e 0x1e2435e85e30bc2)) (q (w 0x17741e285db07ae 0x1de617d810e86bf 0xd7e3c1835f0f3a 0x80a3c1c1f108b1) (w 0xbdc1ae47898412 0x824204848a8f3b 0x1294250820507e6 0x54c3c943f38952))))))) (q (q (q (q (q (q (w 0xf041ec85de8f27 0xb5c18047a18bba 0x17843d083590d2e 0x176439783c10bbe) (w 0x177406286dd0aca 0x5c420d42d786be 0xc1a20dc4850912 0x176439787a185b2)) (q (w 0xd7c06286dd0aca 0xd7c05983f28f47 0x5a40b6848a87e7 0x6d40db817d03d6) (w 0x162c0a983f28f4b 0x6da1f9c15f0f4a 0x1e4c2c587918f22 0x2cc0af83f30bd2))) (q (q (w 0xc6429486dd06be 0x178c1e085df062e 0xddc3d182a50562 0x30c2d382d70d96) (w 0xf042ef872f018a 0xd7c2b285d90bba 0xc4c364415f8e1e 0x1c640cb86be85af)) (q (w 0xfce03e830686bf 0x56a2b2c31705fd 0x17e438583ff02ce 0x14ac30082170d22) (w 0x30c1b3837f0b56 0xa1c2b386e106ba 0x15942fd8009051a 0x17cc1e285ef07e6)))) (q (q (q (w 0xf1435346bf850e 0x148400a46c98ade 0xa2c35f45218a56 0x7dc13d46bf8512) (w 0x7bc39846cb84fa 0xcec1ea41ef83da 0x52387c3610dbb 0x5a41174137826e)) (q (w 0xa8a3c9c27b04f2 0x18408643238646 0xf6417583d48f47 0xa5c14e83990f4b) (w 0x1ea604e810e8f4f 0x63c13c47ab821a 0xb141ea47ad84fa 0x5b40f447af87ae))) (q (q (w 0xf142e447b18f5a 0x3842a647b38b8e 0x126c13947b58c0a 0xf1430e47b78952) (w 0xf142c947b98c1a 0xf1429747bb8b22 0xf1430f47bd8a5a 0x12fc2f547bf8c1e)) (q (w 0xa741de47c18962 0x1cc08743bb8776 0x1f0e12186aa877b 0x1f1624281710911) (w 0x1f1e1b282bf06c1 0xf8a393c46d0e4d 0xc7c1eb47c987fa 0x1f3623384aa8f97))))) (q (q (q (q (w 0x1f3e1e084b10955 0xaf616382bd0809 0x9ba3e8c37f06c1 0x12f425547d38972) (w 0x1f5e0f0844e8fab 0x7e00f82c30065 0xa8a161c40d08a5 0x1e523ecc3910716)) (q (w 0xc7419147958712 0x23400d80328647 0xac41b247db8122 0x1d9e3b381b68fbb) (w 0x1f7e02480410605 0x12aa0b7c16f0061 0x1b418247e188d2 0x1f96036810e8fc7))) (q (q (w 0x150a3f3c061020d 0xf2a3f4c11701d2 0xeac1e547eb86ea 0x1fbe1d5848e8fdb) (w 0x16723f8c3b30795 0x33c044466d8cda 0x1fce18483cc8113 0x3623fac3ab0791)) (q (w 0x166a051c0a30716 0x38411b459b8cda 0xa41b0466d8496 0x9417f47f786ba) (w 0xc241e447f98606 0x1ff61b8874c8ff7 0x9f23ffc20904f9 0x1c243e9480182e2)))) (q (q (q (w 0xbfc3fc82b68e13 0x1fe61b383c8856f 0xe72401c37f0835 0xce436e480585a2) (w 0x10040b2848a8dbb 0xad420348078826 0xffc33984069013 0x202e20684848ce7)) (q (w 0x157e2c7855f0e5d 0xa3a397c2d5056d 0xeac2c9428f89ba 0x20361d583cc89bb) (w 0x1622407c0e10741 0xd041ec481184c6 0xac41ae481387ae 0x205e206844c902b))) (q (q (w 0x9ca40cc4af0955 0xa341f1481b8422 0x1f2614387c887c7 0xcc20adc12f02b5) (w 0xfbc23243318516 0xcce145833288cb 0xcd20c1c1310305 0x4bc0ae43358516)) (q (w 0x19de144867682bb 0x107a20cc3eb0831 0xfb421a441f87d6 0x10761f5841c886b) (w 0x5ea3bac0730ee9 0xa0416941298252 0xa061f3846082f7 0xf7a13fc27f054d)))))) (q (q (q (q (q (w 0x4b41f042a7825a 0x2fe05f837a85a7 0x1e421bdc4b70e4d 0x12ec34043df80e2) (w 0x118612e868e87c3 0x81a1a6c46b0699 0x1b843c0468184c6 0x1c9e1e183528d1f)) (q (w 0x1fb23c0c4bf0795 0xa5c37f47ed8782 0x207625984aa8dff 0x240fc4770955) (w 0x131c00044c5898a 0x131e26681348003 0x4d2266c4cf0269 0x13bc21e413589a2))) (q (q (w 0x133e27b84e8887b 0x13aa268c4f709c1 0x13d426644e189f2 0x132e27384ca899b) (w 0xa3a262c4e70989 0x136426b428f89ce 0x626c800089af 0x52097c12f0029)) (q (w 0x4cc00a413b8276 0x4c609880148267 0x5209cc1390029 0x15f400a44d98aea) (w 0x13a62bc801489cf 0x52275c5410029 0x13fc00a44ef8b02 0x1e0038148802b)))) (q (q (q (w 0x522006c00d0291 0x159c0a440118022 0xa9e14282a68293 0xa9a169c28505a5) (w 0xf9416942a787ca 0x4ce146813285a7 0x13620a4c5f70291 0x17fc27344d98bf2)) (q (w 0x13a62fd84e889cf 0x13ba275c54b09d5 0x142400a44ef8c02 0x11862598460802b) (w 0x1fb227ac46d0ce1 0xa7c37f44f78962 0x13fe1e286e889f3 0x161a2a0c2a505fd))) (q (q (w 0xbc4228456784c6 0x15e612286aa8aeb 0x13222bec0b706a1 0xec07e424f849e) (w 0x9ea2c0c0e9021a 0x7f405745f784aa 0x42c07e81010132 0x1aae1db87ca8ce3)) (q (w 0x1c32374c74908a1 0x1bfe0068011000e 0x114a3a4c0df0745 0x12023a2c40d0e8a) (w 0x20543dd47978f2e 0x208610482788fdb 0x166410e82230dfd 0x1ffe0dc87fe9047))))) (q (q (q (q (w 0xe94249824b0b11 0x168422f83b50a86 0x166415185a30b3e 0x159c2c448258b1e) (w 0x209e070839e8acf 0x150c1d2832d0b12 0x167c2c983b50b22 0x20a62c785990546)) (q (w 0x12ac415c4730b0d 0x166440a841a905b 0x209419d88290d3a 0x16641518341068e) (w 0x1a7420d48298b1e 0xd1c41288290fda 0x166415183410676 0x166a20dc3d50b1e))) (q (q (w 0x8c097459b88be 0x2096022870c8fdb 0x1c32414c067021d 0xd6c06383070092) (w 0x20be3ba810d021e 0x161a39ec3af0e79 0x1684233845f0e9a 0x106c1c5852306ce)) (q (w 0x167c2c785990546 0x9e40c781e89063 0x2cc085483384fa 0x168a41bc0df106b) (w 0xe2420d48319062 0x163c2cc82a31062 0x20c619583608837 0x40c080809b015d)))) (q (q (q (w 0x20ee01283649073 0x1bfa23dc47b0899 0x30c1b046ff8b32 0x20fe1ee845a907b) (w 0x148a420c05f021d 0x27c19948438246 0xabc422c36306ba 0x211e0f2827a855f)) (q (w 0x113a424c0c306c5 0x1002425c451058e 0xf5a426c4070582 0xac0ad484f8646) (w 0x36c38080dc90a3 0x1e3c42740db84f2 0xabe14c82ae8e03 0x9ba3c7c3b30799))) (q (q (w 0x79413e48538412 0x1d163f9874490ab 0x133626684d50251 0x140226ac0c706c5) (w 0x157c29180610242 0x164408586a3021a 0x100442883fe8d47 0xd84062870c90a3)) (q (w 0xce433b48578fee 0xe0c1bc82a28cef 0x216e023818290b3 0xec61d883690791) (w 0xe361ca838d0545 0x7ea1cac22504f9 0x1034405885d868e 0xd04175865c90bf)))))))) (q (q (q (q (q (q (q (w 0xa6420a81fa8cbb 0x218e218844c90c3 0x7ea432c2250915 0x11920fdc299058e) (w 0x20b42cf486783fe 0x210e421858a905b 0x21a614c829d0835 0x2142431c32310c5)) (q (w 0x9143a24807900e 0x208c10f88428e8b 0xb442a046ff8dfe 0x62c02181828a83) (w 0x19842188451085a 0xb5435e830307c6 0x210e036810c9047 0x15061a785410739))) (q (q (w 0x10c4151486b86ce 0x21be15883fe90db 0x1fa4036855f021d 0x157e09086a30a02) (w 0xada351c32d069d 0x157a3f4c2ff057e 0x148c1e5855f8696 0xd9c2ca838710e3)) (q (w 0xcb43fd886a90e7 0x1654439859108e2 0x21ae2c983670b3e 0x3d2415c82b0b3d) (w 0xa8c3ba80f5818a 0x163c17f83030552 0xcac42b48738b32 0x118c2444857873a)))) (q (q (q (w 0xb4416c885690eb 0xd8a42bc82310e6 0x12aa33ac2b30cea 0x21942c5485790ae) (w 0x19438648738a46 0x2014183470d80d2 0x202c194870d8e1a 0xcac422833d065e)) (q (w 0xc1a402c8150562 0xcbc1ce82d10eea 0x162a3bac35d0656 0x157c0928523072a) (w 0xc6c280844b0fe6 0x157c09288728897 0xc6c280844b0fe6 0x20ac42b88050cc2))) (q (q (w 0x112e416886b0b2a 0x138e26d84e302f5 0xbfc152883506a9 0x154280480581be) (w 0x2ac2c580fb024a 0x1f142a182250dfe 0x117411e80ed0912 0x7ec24784950546)) (q (w 0x37c2cc858f0b46 0xe7c168880481db 0x3b2280c32d073a 0xe427182db05ba) (w 0xdbc1ce839f0a46 0xec41e683c906d6 0x16542c685970b46 0x1404184859f065a))))) (q (q (q (q (w 0x20ac22585910b3e 0xdbc2be403990d6 0xe601c859281db 0x1af433a88250609) (w 0x198425542db8562 0xe76335887085bb 0x16642c786bd05aa 0x6413f43b186ce)) (q (w 0x150200cc351069e 0xec42c8827f865a 0x1684233859506ce 0xd8a1a7c59f0072) (w 0x205415882db013e 0x164438b827e85b7 0x119c2ca834f05b6 0xb6e2cf80390b42))) (q (q (w 0x1c321a7c3090ff1 0xcac4228329065e 0x112e2c988150562 0xd3c22587170791) (w 0xe42ca82db0612 0x168423382dd0b26 0xec216dc59f0072 0x211216ec3670ff6)) (q (w 0x164c15882dd0eea 0x163c411839c85bb 0x12ac3fd83670b32 0x16841b3859f08ce) (w 0xa641548844869f 0x117c2cc87968553 0xe762cf85a10b46 0x148c05f882f1079)))) (q (q (q (w 0xc3c15187f30abe 0xd3c2cc858f073a 0xb7616e834f0552 0x1c5c19687fb0a81) (w 0x164c16d82dd0b22 0xe42d084670b2a 0x117c24940398b3e 0xf24220848e85b7)) (q (w 0x13c414042dd88be 0x89413c428f851e 0xe761728798869f 0x199a1d8c2d90605) (w 0xb9c226444185aa 0xb9e187840d0d7a 0x1d3a225c2d505fd 0xa5c39744e3861e))) (q (q (w 0x14060b4845289e3 0x9e22afc0490219 0x10443eb457d83fe 0x20e04180308b17) (w 0x168a2c6c2b5060d 0xe601c859509ba 0x205226ec3390665 0x165e1588363013e)) (q (w 0x199e050809d0fb9 0x1bfe1ff82cb0ce5 0x89e20982270915 0xa8a386c16302b5) (w 0xab4182471785da 0x1d3e19683508e5f 0x422335c66b1091 0xb5c1eb477581ce)))))) (q (q (q (q (q (w 0x163c2cc803910d2 0x167c22f874c8f2f 0x16841b385a30b0e 0x1a5c34387d90a46) (w 0x1e5c1db83d90f2a 0x166401c886905ae 0x12042cd46878b1e 0xb5c1bf82b10b42)) (q (w 0x163c2cc803910d2 0x11c42a0459b86ce 0xbc42cd8591065a 0xd9c1df829709f2) (w 0x21a416b83d907ae 0xebc2c785990072 0x1a1c2a185a30b26 0xe3c1ec40398b3e))) (q (q (w 0x150e1a382a28a83 0x218a2cdc4b10b45 0x1132343c7950712 0xe23a6c2a305e2) (w 0x205c3f4459b8b36 0xf5c172879785e2 0x16642c7879506fe 0x167418b84ad0b42)) (q (w 0x166c2ca8039095e 0x12bc2ce831707b2 0x166c2ca80390b46 0x163e0f886808073) (w 0x1e522ccc40d07fd 0x88c245459b861a 0x9e41a388668b3b 0xd0c23245a38912)))) (q (q (q (w 0x1fa60ff84868f33 0x4ba3f9c2e900b5 0x1e023fcc027013e 0xcdc0fa47818756) (w 0x3bc0b0818905c2 0x39c2b040ef81e2 0x6260ba81a282c3 0x14920fac38106c5)) (q (w 0x10e435442e187c2 0x1fee10c85bc866f 0x4c2402c0c30a49 0xdd44024823808e) (w 0x20161e385bd0dae 0x582412c1d30369 0xf0c1e7416181d2 0x6f4263482b86de))) (q (q (w 0xed4151482d8376 0x11bc255482f876e 0x19a616a8668906b 0x16d4008800d0ac1) (w 0x215e19b83049093 0x6ae01181ab0e19 0x100c2db843b0d51 0x114c22681ab0846)) (q (w 0xcdc2dc470d85fe 0xafc16286790e1a 0x16d42d582990596 0x21a600388488e1b) (w 0x1fba435c3ab04fd 0x16c23f7c45f0932 0x16fc1a087ef07ae 0x16ac21784310546))))) (q (q (q (q (w 0x21c62dd870d0b6a 0x11ee438845f08f5 0x16ec24f849906ce 0x112c42c48718b7e) (w 0x16d42d588710b7a 0x129424f886a90e3 0x1034278486b8b7e 0x16c41c4879510c6)) (q (w 0xd9c2da85ab10d6 0x21ae43885ad0b76 0x16fc435847b0b79 0x16ec24f849906ce) (w 0xeac2df447b8b5e 0x215c2dc486b8b5e 0x12643fa447b88f6 0x6ca42bc309094a))) (q (q (w 0x1fd42df487183ae 0xc24252849906ce 0x11ec2d783170b62 0xd9c43583c88feb) (w 0x11ec18484a50932 0x434196874888f7 0x11ec2d886970b5a 0xa7416885af0b76)) (q (w 0x16e419b8679060e 0x12942da85ab0fea 0x11ee21c8586866f 0xc1a3a4c1cb0365) (w 0xce419847f580ea 0x1d9c0ae81b68663 0x21ce11e823890d7 0xcdc15283670d45)))) (q (q (q (w 0x16b243bc4a5093e 0xd9c2db82b10d46 0xcdc15284a5093e 0x120219bc5af0b76) (w 0xc5c278843106fe 0x1a5c43b85ac90f3 0x1c342da85ab10f2 0x16e41f885af0b76)) (q (w 0x1fba43cc337086e 0x1c342da8481085e 0x16b442c88570b7a 0xd9c2da85ab10ee) (w 0x10dc2dc83f10b76 0x16bc43c85b1066e 0x6a4228470d8b7e 0xc3c2188303085a))) (q (q (w 0x16e42c3870d05aa 0xfc421b843b07c6 0x1f41824337866e 0xe5c14c839a8e1b) (w 0xe6e2da8868872f 0x9f23f7c31907ad 0x94c42448578442 0x86c13c484984aa)) (q (w 0x17da43bc25310d3 0x94c13c487983b2 0x2340b5801e90f7 0x94c1cd487d8116) (w 0xb3c3ed487f84aa 0x572440c09102e6 0x11c43a7488382ce 0x3fc0ca805a8e9f))))))) (q (q (q (q (q (q (w 0x1f7c2b0488581fa 0x8841cd4887813a 0x217424248898436 0xd743fc836290bb) (w 0x222e10885308ff3 0x126c446c21104dd 0xd8a447c2430952 0xacc3c284dd89ba)) (q (w 0x224e06385709123 0xd8a44ac0c70d09 0x1e141f983050cee 0x1f408746778566) (w 0xfcc158886a8f0b 0x43444bc049008e 0x225406285711133 0x225603e86850f0a))) (q (q (w 0xdea44dc1c50af1 0x4bc0db489d88be 0xa241f9489f8262 0x31c33b48a1850e) (w 0x126c40d467780fa 0x12a43a148a38952 0x22642b747438942 0x181433b8785018a)) (q (w 0xf0c1e0807d0c36 0x1cc3d04785912a 0x31c062856e8f43 0x42c33386c4912b) (w 0xac43d08895021e 0x59c0ad48a58d0a 0x14320b3c3ff080e 0x7040df861f0636)))) (q (q (q (w 0x284074856e914f 0x1b4061883d0212 0x474286852f0a9e 0x1b12454c1250246) (w 0x43c1b088ab8142 0x188c06186b1070e 0x1a1410882130a5e 0x1724447854e8d63)) (q (w 0x30c44a852f01d2 0x9a438f810f021a 0x14341ac87e48e3f 0xacc38f81251152) (w 0x223e091852e86b3 0xd9238fc0c30e3e 0x1c7c087810b1156 0x185c34286b106b2))) (q (q (w 0x1294254873486b3 0x7c431046b18b26 0x1ac410482010e3f 0x1284254805f0e56) (w 0x1dbc3c2859302a6 0x16bc1ac815f114a 0x172438f868086b3 0x54c1ac810f0166)) (q (w 0x164c452876f0b5e 0x18ba1acc7850942 0x1284340859383e2 0x54c1ac83c10b96) (w 0x1e141ac83c10b2a 0x12a42c982368b2b 0x164c12586328b27 0x37c39580e70aa2))))) (q (q (q (q (w 0x2cc087810b0d8a 0x164e1ac83c10b2a 0x165606286670215 0x15c4333c0c7021d) (w 0xac43d085950d8a 0x1a161ac83c10d0a 0x1a143b785930b61 0x1f0a1acc3590782)) (q (w 0x47c3db45938232 0x3140854685837e 0x1b1616584048d63 0x1c7e29680c50a41) (w 0x59a395c2b1080d 0x1c8431047358562 0xfac43786348edf 0xf94398478587d2))) (q (q (w 0xc6c0f343e5850a 0x22960dc85788f87 0x22a6001800b0191 0x18aa455c1f10699) (w 0xab43b548ad82a6 0x1dae2068400855b 0xb5a451c11f1145 0x15ba457c3d9076a)) (q (w 0xf62458c0bd0182 0xd6406c80ab05ae 0xf5a459c8b10be6 0xe2c3ec82d7076e) (w 0x22ce2f983591166 0x22cc2a781190e75 0x126c451852f0c4a 0x1cee1e286cf0952)))) (q (q (q (w 0x22d603688b1021d 0x22d43de80b70e85 0x1cee1e2873b0a1a 0x23c1828173003d) (w 0x1efc03688b508a6 0x6fc0e088a70a1a 0x7e1e2873b0372 0xa4047c09d0d91)) (q (w 0x5ce087810d060a 0x9f424388170f61 0x5cc02f81a48e77 0x9f40dc84a50952) (w 0x1ef405b87408e87 0x12a42cd87d90c46 0xf142f986cf0942 0x1df23a0c359061a))) (q (q (w 0x36c31187bd06e2 0xf143a083d50916 0x1d061ac83170f7e 0xad4087808f0219) (w 0x1016202808f85f6 0x5b40b587410f72 0xc5c18c883302c6 0x7c2ee827d0e86)) (q (w 0x7e0cc83c506b2 0x20cc13e816d0809 0x10161ac8319062e 0x5dc0bc820b0e61) (w 0x18643d9862508c2 0x68c04985f10ada 0xc1c02f80790d86 0x101c25284a9084e)))))) (q (q (q (q (q (w 0x70c0a68151011e 0x1efc1e283190a1a 0x10140af8359062e 0x7c0a581530f72) (w 0x22c4051408f8332 0x188c1c483d88147 0xd6405187bd042e 0xbc4433873a8147)) (q (w 0xf5c13c806d0f2a 0x1774311817307b2 0x1b3c1ac8211042e 0x4fc01841738be6) (w 0x63c04d825b01aa 0x177413c827d0216 0xe4c1c886230426 0x42a0d1c359000a))) (q (q (w 0x22d40d180d90136 0x5cc29788b11166 0x1c72051c6cf0146 0x22ac310417380f2) (w 0x28c1c987b30c46 0x1ee40b986c90332 0x23c312801f02a6 0x18820d1c3c506b2)) (q (w 0x1ecc25084a90ec6 0x28c0d187bd016e 0x1ee40b986c90332 0x23c1e2801f02a6) (w 0x28e15586c4803f 0xd64047801f07b1 0x23e0df8270803f 0x1e40d1c027021d)))) (q (q (q (w 0xf1400f85ae880b 0x3ac03c810c803f 0x4643ad456d8ade 0x1b0c07387b30a9e) (w 0x17c6087810b00f2 0x186631081f10f65 0x17c445888a30f79 0x7c10483c5037e)) (q (w 0xc022f8c15f0d9a 0x1e5417282f310fa 0xf641eb822d0603 0x14340368319116a) (w 0x17cc36783590be2 0x1892116c01f078a 0xf1430c8621069a 0x8943b887bc869b))) (q (q (w 0x12a430c834d0c46 0xf1436682090942 0x21b200fc01f045a 0xd36228822d8e2a) (w 0xd641ea859b07ad 0xb0616086f88be3 0x1dba361c8a9021d 0x37c36687b30496)) (q (w 0x1cc31284a9021a 0x432362c01f078a 0x1b142a786c981d2 0x7e1e2801f00e6) (w 0x1ecc0a586190d01 0x22c402386cd036e 0x43408780b30942 0xf1400f87bb0d82))))) (q (q (q (q (w 0xd1443981028943 0x15b402d83b507aa 0x6dc0ba817f0f66 0x1284361856f004e) (w 0x43404e80df0952 0x7c36087bb021e 0x17cc16b830d0632 0x12861ac86cf078a)) (q (w 0xc143ef80290add 0x43c086809d0942 0x7e00f83c50d82 0x177220ac4150899) (w 0x22b42d844a189ee 0x3b623b80ec8adb 0x18662d784770c09 0x179a360c4bd0ca5))) (q (q (w 0x139a362c51703a6 0x1b3631e800d000e 0x1b3e0e681c7000d 0x1ada398c5cd0021) (w 0x1cee2e6800d000e 0xe6c13187318e62 0x1d0e10d82210e83 0x1d6e00680070add)) (q (w 0x43a3b7c2630d6d 0x15823b8c0c100ee 0x98c2d7476f8ede 0x99c408477d8b92) (w 0x169413285868f63 0x117c39e47b38f62 0x15142df849d0b76 0x95411285a50b7a)))) (q (q (q (w 0xb6c2e9473d84f6 0x175c2ea8547075e 0x9543be873d04c6 0x9ec11e8225093a) (w 0x4c409781b08e7b 0x1ee60a4800d000e 0x16ba39ec73d0e85 0x1043f64743875a)) (q (w 0x1b6a3ddc1b30362 0x161a3dfc27b031a 0x98c1328889038e 0x1ee22b1c73d0ac6) (w 0xcb422c473d8022 0x3400886b48f73 0x1ad23efc5e1000e 0x43c3f6c07100ee))) (q (q (w 0x170413185a69023 0x6c22b1c5631067 0x6da433c16902ca 0x1dc088486d82fe) (w 0x5a40b281ae90e7 0x158e341856290fb 0x228e1d583ad0ab9 0x114a453c2d50f35)) (q (w 0x3ac08843238646 0x1a0e34188329157 0x22b603b80710edd 0x98c1cd48b3821e) (w 0x31c459473b8e76 0x71c0d7817d0ede 0x87411188ad0e76 0x98c2e648b38d06))))))))) (q (q (q (q (q (q (q (q (w 0x21b245ac0110736 0x88c45988b500fa 0x1b42459c683043a 0x9c39d876f038e) (w 0x22cc03e810f018a 0x1ecc341821d0446 0x1ece14c83be8e77 0x21f41ef878b02b9)) (q (w 0x31c3b780470092 0x161c087810d018a 0x994354826304ca 0x5940ae487d84c6) (w 0x22ce0d981b100ee 0x16942eb889d0ba5 0x21f4293873b0baa 0x117c2e948b58ac6))) (q (q (w 0x175410484a308fe 0x175c24e873b10fa 0x39c35848b790fa 0x6d412d88ad0d63) (w 0x8bc0e6816504f6 0x1ec42b1873b0462 0x1cee341887d0b4a 0xefc0ae833b1029)) (q (w 0x1adc02380e9036e 0x43c08680c5018e 0x1ec439d813f00fa 0xd9c3d283d50b4a) (w 0x21f445a85cb116e 0xf5c17781028e77 0x1c400a47b1876e 0x1a43ec07700d6)))) (q (q (q (w 0xa8a456c21d0446 0xecc31248b5865e 0x145a451c8a30a9e 0xefa45bc51b08be) (w 0x203245cc3d50f4a 0xbcc02d480d8616 0x1eca45dc0fb01fe 0x22f63d787b3852e)) (q (w 0xa8a45fc22304f9 0x6d2460c31f064a 0x10b2461c021004e 0x103422748c587c6) (w 0x116e196845a918f 0x121a40dc4bf1035 0xd643c048c98446 0x103c1514781878e))) (q (q (w 0x1bc18148cb8862 0x50c12c48cd8632 0x12dc32c425784ae 0x177a12cc6ef0c66) (w 0x206a357c7c10d5e 0x158c06c46ef8246 0x16f41b885248f83 0x8f424985be9037)) (q (w 0x11741cd81c704f6 0x122c2428223043a 0xf541d2849d058e 0x71c3df48cf87b2) (w 0x1f14244821d0736 0xf5446782a3068e 0x1efe2d585b50f4a 0x7fc0b6818f0735))))) (q (q (q (q (w 0x1224245827904fa 0x16c41b785ad0e76 0x9742d383670f7e 0x1f1613182650b0e) (w 0x43443580c51045 0x19dc03e868f102a 0x21fc3d982a30676 0xf5413c827d039a)) (q (w 0x16b42d8873b0f4a 0x1f142de881b06ea 0x16d42d585870a4a 0x99412e83670b4e) (w 0xdc4298467784c6 0xdbc31847c586da 0x14b23e2c7c50a7a 0x150a40dc60706ea))) (q (q (w 0xf643d283d5058e 0x1f1440d8612858f 0x206e1d688268f8b 0x18ba413c0a106c1) (w 0x6c2467c53b06de 0x122440240438086 0xe6c0fe81ff0f82 0x73413c83670b62)) (q (w 0x1a0c2b1827d038e 0x19dc13182650b0e 0x201616480308f83 0x9f406d81cd03a6) (w 0x1dc434183d907aa 0x1f042c388d18ac6 0x19dc131826506ce 0x10e02181b48cef)))) (q (q (q (w 0x1f0614b87d90d59 0x122c24383430459 0xd0e26b84e4845b 0xe6a26bc39d0f2d) (w 0xe6a272c1e103b6 0xb5a3cbc1d903be 0xf62469c3d706ee 0x2a406e48d58d2e)) (q (w 0x1582054c38d043e 0x40a46bc0bd0182 0x21b4367805b04a6 0x1a0c1328587036a) (w 0xd2c00f486d8b6a 0xfe01f87f2803f 0xe7235fc6bf06b1 0x12cc2bc439d8512))) (q (q (w 0xc5618a84148fe7 0x1d3a16dc4ad05b5 0x3044144415878a 0x218614d886091b3) (w 0xf92351c4710d45 0xfb4465412d825a 0x13e614e84f887cb 0x226a147c3e7051d)) (q (w 0xfac16343e7897a 0x1ff623b87fc858f 0x1f32054c1470151 0xf141d147cd895a) (w 0x226e1e083cc8747 0x19ea377c25f0ddd 0x129416e467b84c2 0x1ba625c86e885bb)))))) (q (q (q (q (q (w 0xf2a12ec25d0e89 0xf0c07647458782 0xf0e1e286a281db 0x1e3a154c3830551) (w 0x12fc2bc46a38962 0x12f625e867a8af3 0x9fa16ec49905b9 0x12fc12e427f878a)) (q (w 0xf16010883a84bb 0x9f413c81cd1091 0x46c29285450ac6 0x12a424e83cf0242) (w 0x140c03b86830cee 0x98c132858700d6 0x158c01380c88cf7 0x9f439d827d036a))) (q (q (w 0x1cee087810d013a 0x46c351478f8d06 0x9e443f85450b7e 0x74c28184a90ac6) (w 0x98c1328587039a 0x140c2dc82e10d06 0x19dc25481d303aa 0x98c13285870d06)) (q (w 0x9942c386830e76 0x98c2d8867b04c6 0x29407388ba85c3 0x1efa052c00b04a6) (w 0x3aa33dc5ad06fe 0x9e41a582531152 0x7343a0821d0cf6 0x98c1328587038e)))) (q (q (q (w 0x1a0c3d5810d021e 0x2b41da886c8cf7 0x9c18282d701d6 0x32445487a7054a) (w 0x12a4251834b06a6 0x1d040e985b50cee 0x161c45081c7039a 0x1eac086826304ca)) (q (w 0x19ec341810f0166 0x31c44b876e815b 0x4343d580ad0b5a 0x9942c386a9021e) (w 0x1e82056c2e104c6 0x2cc46b8353054a 0xc40fe85ad01aa 0x1dc413c83810722))) (q (q (w 0x1d04056856311a2 0x128c0e981c7039a 0x161c34186770952 0x2b6170826304ca) (w 0x161c05686a90f1d 0x1c8a056c26304ca 0x10ac0db42e18006 0x161c184830306a7)) (q (w 0x128e056826304ca 0xfee01583fb1105 0xac08788870219 0xc2413184a3060a) (w 0x98c13286a9015a 0x98e3ca83d8815b 0x6ca132c24b05b5 0xfb422744a38856))))) (q (q (q (q (w 0x45c2a4467787d6 0x1aa602387ba8cf7 0x107e200884d083d 0x1b22391c39d07ad) (w 0x1ac087473b80e2 0x1e3e20684868edf 0xb6a156c0790559 0xcb41d147a7874a)) (q (w 0x1efe03d873e8747 0x3441dc011113d 0x71c0e681490d9e 0x3400884ee9093) (w 0x130a426c641000e 0x121a261c00305b2 0xa94393486d8afa 0x184422f86148e4f))) (q (q (w 0x225e1d782da910f 0x191245dc3b70d2d 0x232e320863d08be 0x13bc359845f0d99) (w 0x232c003800d0022 0x3400881329197 0x4ba468c3e9000e 0x117c32748db8022)) (q (w 0xebc31048dd8ca6 0x1ec2c648df8ab2 0xdc61b884148b1b 0x104c24387990915) (w 0x5ac06d48e18446 0x2342471c27d07aa 0x232624388c9043a 0x2312472c0ad0a4d)))) (q (q (q (w 0x14e427d81c30312 0xc0c240805f00da 0x1af425284a90a6a 0xe74178879b0a46) (w 0x14d43de837d0d2e 0x62623c83d10a56 0x197419d88150f79 0xd64295853505ae)) (q (w 0x1a5c2cb852088f3 0x1af418282e500e6 0xd6429585350562 0x11e63de847902e6) (w 0x1ef41ac837f07b1 0x14f40c483d8894b 0x14ea0c4c4a506b2 0x92c29342db85b6))) (q (q (w 0x200c28e853d05b6 0xd1c1da87bd0a7e 0x624189831705ae 0xe94295853508f2) (w 0x31c38f418986b2 0x1c09842db8696 0x2b411c44798022 0x12962b380388473)) (q (w 0x22fa2b3c0b70d01 0x1034428468183c2 0x239e1b784148f7b 0x1e7c3fb48e9816e) (w 0x11d4324479f8012 0x7c423982028fef 0x14ec25b87ea8407 0x15c23f5c3590c5e))))))) (q (q (q (q (q (q (w 0x23ae0068011000e 0x23b6275811b0029 0x23be08d811709f5 0x40c07f803d00b5) (w 0x2b4239875c91e3 0x1d76056875c91e7 0x23aa47ac00d0029 0xd641e448eb8c52)) (q (w 0xdd61e38375096e 0x34008800709b1 0x54c3ae48f78c6a 0x1b3600886cc91f3) (w 0x206247dc31b08a5 0x2b411b48fd815a 0x104e209859c91ff 0x12aa3c1c32d0f05))) (q (q (w 0x11dc3084901815a 0xb1c245490388e6 0xc2163c3930912 0x1212042c2c9010a) (w 0x1792242c3ef07d6 0x9ea32dc7770cb6 0x1ac438477783a6 0x24160ec827a90e3)) (q (w 0x1cbe16b80790e5d 0x1a9a127c24d049d 0xd6447e490781d2 0x242e1d586049213) (w 0x137a404c1591011 0x221c394490d81ce 0x1a438e490f8c22 0x1c76035810c80d3)))) (q (q (q (w 0x6ca488c1810365 0x3a43d1491380ea 0x245e0dc87f2922b 0x12cc48cc0ad04dd) (w 0xc9c228491b848a 0x247e2598900923b 0x2302490c31907b1 0xf64491c3d5076a)) (q (w 0x249e259826e924b 0x1a92140c4f30501 0x2b411b84f381be 0x1dd605e8774846f) (w 0x1d8a494c2131235 0x91411b492b8166 0x16b430881f10bb6 0x9542b542378b8e))) (q (q (w 0x24be0b2856a925b 0x24b2498c1f911e1 0x24ce13d86cb117e 0x8e2496c2531259) (w 0x1b0c075493582ea 0x24aa361c10d0f56 0x153443d810f0412 0x24ae0f880ad0cda)) (q (w 0x1812406c4af1019 0x71c2b5807d1256 0x18444818237039a 0x21ea495c5c70b5a) (w 0x1d944974937843a 0x9f4365807d036a 0x8de11b892b04f6 0x114a495c30d0fb1))))) (q (q (q (q (w 0x220a167c2cf0592 0xd1408148838046 0x1c860568720925f 0xf541eb838b1181) (w 0x8de11b86149273 0x15ac49dc21d04f1 0x1834485825c927b 0x242e21c843b0c1e)) (q (w 0x91425980ad10a5 0x205c210880690a7 0x183437683170d0e 0x182c21c843b0c1e) (w 0x241a403c5910bde 0x142c42188d901ce 0x48c092854d0a5a 0x9144934907823a))) (q (q (w 0x249e2e380ad0c2a 0xc0c16c87750d4d 0x142c18d806900da 0x48c092854d0a5a) (w 0x183c3068927023a 0x181c2c884390876 0x247e48f8614924f 0x1a2436a892706b2)) (q (w 0x249e2e382370bb6 0x241e2c889071215 0x18544838903123d 0xd6430389270b5a) (w 0x241e2ed82370b8e 0xc9c409834d07b1 0x7040df860f0a16 0xd362f7860b0372)))) (q (q (q (w 0x25427681790001 0x1c84153823502a2 0x243c0f8875d0ec6 0x2b42b485ed0c22) (w 0x16441a684608003 0x8dc30a85db120e 0xa8a04ac6d50b8e 0xd36228871505e2)) (q (w 0x82410882c70a59 0x220422a45ed88c2 0xe4c17882f308ab 0xc9c1ec83d70f2a) (w 0x7040df860f0a16 0x17b42f7860b0372 0x17bc2ed8907012a 0x185411b85910b5a))) (q (q (w 0x127c3ae40958b8e 0x2b411a419f833e 0x176e0f288fa8a17 0x5e40a8814d03dd) (w 0x92c39045ed82ee 0x2f41bd852c8dab 0x43401080730d4e 0x8243ae437b8216)) (q (w 0x8f40d086a784f2 0xdec06f87210476 0x18440f88607015a 0x1a242558613110e) (w 0x8dc2c885ad015a 0x12c41ac80950b8e 0x24f21bdc6150c0e 0x24cc0f081db125a)))))) (q (q (q (q (q (w 0x183c21c88fc8c0f 0xd6448187b50c0e 0x242238ac6110e42 0x1534303860f0872) (w 0xdec48187150496 0x8dc2c885ad0b8e 0x8121bdc0950c2a 0x17c05981a50ffe)) (q (w 0x98a38ac10d0216 0x1d761da83b705ae 0xedc3ca47638be2 0x1c523dac3d707b2) (w 0x2b438ac8ff01be 0x7c448181530876 0xf5a3ffc5ad0c22 0x10e430783170f4e))) (q (q (w 0x2b438a86150c22 0x1c5630881f11206 0x5dc10680970259 0x4487845902f2) (w 0x240c05688ff046a 0x544443861103e2 0x16b43ff8715029a 0x8f435340018c26)) (q (w 0x243a04bc6111206 0x13242768903054e 0x208447c8097029a 0x411e8249048e) (w 0x18542b486090c26 0x62d686111206 0x2542e387ff0b21 0x19b42a64097846e)))) (q (q (q (w 0x181448085f10eba 0x7c405685ef0c16 0x18444818001100e 0x171c30a809506f6) (w 0x4b611b85910b5a 0x1bb4343885d07a9 0x25c09684af0c1e 0x430a85ef0c16)) (q (w 0x2541bd85c70b22 0x1d8c40c4097846e 0x181c307860b0bde 0x201c04b824b0a9a) (w 0x2541bd89030002 0x16b42e380ad0c2a 0x1db2000c2370b22 0xc9c1eb4095857a))) (q (q (w 0x4b61a0834c812f 0x23fa0a6c31708a5 0x154046420d847a 0x8d6056883480ab) (w 0xf5211bc2190d25 0x91e1eb831f0f2a 0x113a068c0d10115 0x12842f5422d845a)) (q (w 0xaf627b85ae8493 0x23ea1a6c0b30829 0xd9c15e437b8822 0x116603a8766857b) (w 0x231a249c3ab0925 0x6da250c197031e 0x12bc316456980f6 0x105c0f184528b23))))) (q (q (q (q (w 0x7240d945ad8636 0x1d2c3fd85248bdf 0x52400684788be3 0x181621d875488f3) (w 0x1b320b1c16310a1 0xeac44d46078c7a 0x146c1d5850c8c13 0x155c12886528c17)) (q (w 0x1a4e24f87b88c27 0xffa353c40d0915 0x152366c28d050e 0xdb427b405583ba) (w 0x1c00888f483bb 0x15618d80548ddb 0xa34004828702cd 0x1d561b384148e2b))) (q (q (w 0x13f20f1c1e306f5 0x35a1bdc11d024a 0x41a3aec3410692 0x1222083c0c100ce) (w 0x84c426476383fe 0x44275439b8736 0x1f9a3b3c00d000e 0x2ac08147b981d2)) (q (w 0x1c00884e88157 0x7c422d47e7801a 0x38c07284c488b7 0x13160cb844e81c7) (w 0x16da0c5c18b08f1 0x16ea3fdc47308de 0x194a3fbc7fb0fee 0x7a23ffc4bb0962)))) (q (q (q (w 0x1d6a403c13f0286 0x18e43f3475b8022 0x1d6e30d875a8fcf 0x13f2376c5110dd9) (w 0x20d6477851d0242 0x22060ec81e50fcd 0x14da443c1df117d 0xeac29f48ef86de)) (q (w 0x182e30581210a5e 0x23d629c81170aad 0x1e1437f82af0ce5 0xd8a157c3f10562) (w 0x1c46d46ff8562 0x19e246dc00d0292 0x19e6158878b0512 0x183a2a9c5530ecd))) (q (q (w 0x1b623b3c53906de 0xdbc2e348f981d2 0x1d840c149078a4e 0x157e030855e8ec3) (w 0x1400180791155 0x76c262827a9157 0x1bd612a86f4898b 0x212484c0e90215)) (q (w 0x66432d40858036 0xb6e06182da8cb7 0x8ea440c1df1101 0x2b4336423b815a) (w 0x206e1e0881a8cdb 0x13c2431c29f10c5 0x50c05244f18526 0x1f0614887c0814b)))))))) (q (q (q (q (q (q (q (w 0x238a470c13f11c1 0xf0440648e38442 0x198e1308662901b 0x7ea388c6770e21) (w 0x4ac2f641fb8536 0x181613386048bdb 0x1d5a485c4b708fd 0x4ac0f7475784be)) (q (w 0x7be1e0874e8257 0x1cba13fc47104fd 0x19dc11643c18532 0x1cbe1498862845b) (w 0x80a3a7c29b0f81 0x12c42494203815a 0x7ee16281fa8927 0x116a162c4770f05))) (q (q (w 0x12e43ab445b88ee 0x4b633b812c8eaf 0xf161e2802509b9 0x137628281210a4d) (w 0xe623c1c9150ae1 0x8e21ccc3d91026 0x3ac08647c18496 0x243e125889690c7)) (q (w 0x151a48fc0e10ab9 0xf52493c5c9075e 0xf62496c3b5125e 0xe2c427492f8fb2) (w 0xb343ed493387aa 0x38430e42cd87b2 0xdb42e547db8aaa 0xb3c01845c78b8e)))) (q (q (q (w 0xf6440280dc859f 0x18cc1b6861481bb 0x1b4e12a86d28c2b 0x232c23e840b11ed) (w 0x1412205c68b0fce 0x6a41814805901a 0x92c3d3480d918a 0x230434b870e8f4f)) (q (w 0x1d6a18fc31f0dc2 0x10dc2e7470f921e 0x10dc31548cb8ba2 0x5d4285493d8c5a) (w 0x21341b688ea927f 0xdb431649418ad6 0x17524a1c6510c1e 0x73413e45c78b8e))) (q (q (w 0x194421b864a928b 0x24460318910928f 0x141a4a4c2190979 0x49443e494b8242) (w 0x48c29347ed8fda 0x64c38c487d8b82 0x1d40d988c50606 0x136203ac18105b2)) (q (w 0x227a4a6c4e9086e 0x1b4088494f9142 0x19603283b08223 0x9ca4a5c94b0a51) (w 0x110e25583cf0886 0x1ce606c873901a9 0x13ea4a8c4e305fd 0x35a4a9c1250246))))) (q (q (q (q (w 0xc6c03249558136 0x13ae08e84ea80cb 0xdec2a4811b0a0d 0x2566122823892af) (w 0xf12448c0051121 0x1f44a743c5800a 0x1160228304929f 0x1b4642486d10019)) (q (w 0x1a3a4adc3d906b1 0x1a3e3c38013116a 0x1e1e143828905fd 0x22d6145828706b9) (w 0x25761f583ed0899 0x1caa1d8c0730761 0xac42cb87f90266 0x1dfe144877e8b2f))) (q (q (w 0x120414384310d2d 0xdf43bf86bd0aca 0xb642cb47f98ee6 0x190430082a292bf) (w 0x11e24b0c37f06fa 0x1af4240496383b6 0x1f4a4b2c2e505e2 0x184e29c8613022a)) (q (w 0x20a227dc11909f5 0x8dc2a34829818e 0x13f211bc55d0a3a 0x14724b3c115023e) (w 0x1a142d044fb89f6 0x184a2d0c53d0a32 0x12a411b87091292 0x624417896512ce)))) (q (q (q (w 0xf5c2f886bf06b2 0x1b43cd86bf0d2e 0xd641c0877f0606 0x1e6c1c085f10b42) (w 0xd643bf830300da 0x50c11886ba846f 0x20bc178842d0ec2 0xf8c11b815f07ae)) (q (w 0x1dfc34b86bd0f36 0x8de1ac83810d7e 0x21bc10b86910c69 0x16d44ae85350fce) (w 0x5040a283eb0c82 0xe0411b814707d2 0x8de1ac895b06ce 0xf8e1ac80c50d1d))) (q (q (w 0x8dc254c01f0001 0x16860608752846f 0x5cc0978137083d 0xf6220fc1730266) (w 0x41ac823706fa 0x47c00a4237803e 0x1a160b2827c8c27 0x1c4a159c2b309a9)) (q (w 0x8a60a381410452 0x12a226ac42305fd 0xd6411b83d906fe 0x30c3bc81f4846f) (w 0x12a641783d483eb 0x200a347c07309d1 0x121419d8347102a 0xb5c1ea869186fe)))))) (q (q (q (q (q (w 0x1cb2384c6bf090a 0x1c4e13e827b0462 0x1eda396c0b70405 0x196c0af85f112ce) (w 0x1d4462841b06be 0xbdc08680eb008e 0xcec40a835d05f6 0x126c16b882f07c6)) (q (w 0xc4c18c8317061a 0xf4400f80010d7e 0x57e0c4823706b2 0x43c364809d0ae5) (w 0x22e442282fb021a 0xf44159815f0542 0x8dc1ac8313061a 0x57e00f80010d7e))) (q (q (w 0x102a0c4c0730f15 0x16d429a8217055e 0x51c1f48141028a 0xf541bb869712c2) (w 0xc3424d86bf02be 0x411b8359062e 0xdfc384415f803e 0xc5c00f800102be)) (q (w 0x57e11b83590626 0x8da10bc0c70ea5 0x41ac815f03ea 0x259c27d401f803e) (w 0x149c08a854682bf 0x8de00f84aa83eb 0xace25a84ad0ca5 0xd8a17bc91f0c49)))) (q (q (q (w 0x1942012c0250042 0x17721acc4ad095e 0x203a1aec50d024a 0x7c47e4363803e) (w 0x102e44785dc87c7 0x20ba1e5c01f0795 0x7c480441b8d5a 0x14c408f850e8937)) (q (w 0x245c22844ab92a6 0x15ce175857489f7 0x15d643f88470a05 0x17c617582f10901) (w 0x1d6a32dc801089d 0xc941ec46ad882e 0x1afe0c68760864b 0x1c2625784b30bc9))) (q (q (w 0x19621f3c3e70a19 0x7c1e6475b8566 0x1de61108944879b 0x21421cfc01f073d) (w 0x1dfe1f4814107d6 0x153a121c2431231 0x177a3dbc5dd023a 0x16c2400c4ab1296)) (q (w 0x19fc2f2480388ea 0x196425c85ea8cff 0xd643ad44b98dca 0x1b961c083d886b3) (w 0x17aa3adc8030c55 0x18ca360c7090d82 0x18b22c8c7ff0b22 0x258a384c557023a))))) (q (q (q (q (w 0x11cc32a47ff83c2 0x119c2de480388da 0xf3a407c8030b76 0x7c1f043cf803e) (w 0xe8600f83a087c3 0xd521e4c01f0791 0x7c1a84355803e 0x207600f881c86a3)) (q (w 0x207a3e6c01f0f99 0x7c12e481f803e 0x1a8e00f86a284bb 0xe211ac01f0469) (w 0x7c00c4039803e 0x129600f84a48033 0x1f5240cc01f1031 0x7c3f047d5803e))) (q (q (w 0x19be00f866e8fc3 0x110a3f8c01f0fe1 0x12c432b401f803e 0xbc440b82b68887) (w 0xdfc26b8794856f 0xc5c2ff863d0d3a 0x218226bc31707ae 0x181a26bc4d7071e)) (q (w 0x8c0ae4845926e 0x57620b859c8047 0xd422cec21d10e9 0x12cc2f04875892e) (w 0x12cc2ec45e18c8a 0x87439e488f8c06 0x220c0d948fd8446 0x12bc2c248838362)))) (q (q (q (w 0x88c10e87e78fce 0x246601083c49203 0x22440138427080d 0x22463fb89030562) (w 0x17fc31e82d510b1 0x17fc4af89031006 0x224648187f71122 0x62648187f70312)) (q (w 0x145a48fc0250b2d 0x14ec188864f07c2 0xe1c42c862f12a2 0x18f41b3837f06f2) (w 0x1af415888030bfe 0xf8648187f71122 0x1e2c1f08189123d 0x1fdc48185ff1122))) (q (q (w 0xf861d586208313 0x43c06380c509cd 0x1a4416b48038d92 0x1fcc32b48918626) (w 0xf161e284e69207 0xf3248fc6630b3d 0xf8432b494587c2 0x205c0c982c287c3)) (q (w 0x252e21988c69293 0x139a4a8c1890b75 0x23644a9c10b01ce 0x18427347b98f72) (w 0x10e411b406780ce 0x4943dc851692b7 0x48c29d811d0ab2 0x30448a84e692bf))))))) (q (q (q (q (q (q (w 0x145c4af8963817a 0x474092853b0ab2 0xdb41e4495f8246 0x2f427343c9896e) (w 0xc241ba44b78182 0x12ec337864900d2 0x2414422437592a2 0x193c1ba8655110e)) (q (w 0x174c056853b108e 0x3dc3b4860686eb 0xdd43b4c25504a6 0x139c086801d07c2) (w 0x145c4af85e700ce 0x23e425b853b0242 0xdd404e884286eb 0x12dc29d81210a2e))) (q (q (w 0x22442a437591f2 0xf2432a408983ca 0xf2604683950612 0x74c2cf84bb12b5) (w 0x2b4044864f0792 0x188401e83ad0ba6 0x12dc0308611021a 0x46c29d85170186)) (q (w 0x25441ba8559022e 0x181a044c95f0bce 0x86c30341df83be 0x22408543758442) (w 0x39c03c84e68793 0x145a1f0c10f0082 0xf842ac811b00da 0x22604483c9021e)))) (q (q (q (w 0x42c0738067021d 0x21ec0ef827c80cf 0x12d411b41df90f2 0x193c2cf84390793) (w 0x1da432a88470eee 0x174c00e88ad015a 0x1b408687ab09ce 0x245443c806703be)) (q (w 0x174a033c9510c7a 0xacc0efc9510936 0x17fc3da8655087e 0xace044862f0c7a) (w 0x129c21c870d0071 0xf5c41782bf0566 0x22431785ff0c7a 0x230c12988488567))) (q (q (w 0x43c1a280c911e2 0xc3416b88030f56 0xe41f0c6d300fa 0x22431784a70872) (w 0x17fc159865d00ce 0xf8431744a78c7a 0xacc32e80670112 0xf121f0c63d0bfe)) (q (w 0x19c407380e9020a 0x200c34b837705de 0xacc32e80890c5e 0x16ea1e2c63d0bfe) (w 0x129c32a84b5103e 0x23121e2c3c50c22 0x9543b0860711c2 0x19c407380af0f62))))) (q (q (q (q (w 0xe2417182ed05de 0x22431789370f2a 0x18f42ff82b30cba 0x2b42e940af87c2) (w 0x2be05783c50567 0x2bc327831707ad 0x4b2176c0890c5e 0x1e8427343c583c2)) (q (w 0xf1430380a5055a 0xbb41e8882f057e 0x18f4057864f0dea 0x19c044862f0bfe) (w 0x2be45783d480cf 0x18bc2ff863d00ce 0x12bc32b40678112 0x19e4454841e85db))) (q (q (w 0x18f4159866f0c92 0xc0421f89510bfe 0x1fbc3d5810f1026 0xbb403683191242) (w 0x22431785ff0c7a 0x19c2ac81130a2e 0x65416642ed8a76 0x1b2c1ec83c50c0e)) (q (w 0x7941938097108e 0x44c28b82ed0c9e 0x17fc29d80670ab2 0x352033c0890c5e) (w 0xc0c0188073096e 0x181c13c81fd0b42 0x7940ed81e106ea 0x1f641ce82f108a2)))) (q (q (q (w 0x17fc31e83d907ae 0x19c044862f0e9e 0x36406080dc859b 0xc06038874885db) (w 0x22431783170599 0x8941e48654859b 0x158c4a882cd0c9e 0x1f644aa43c580ce)) (q (w 0x2142d0830d09ce 0x10403385ff0c7a 0x224317810f0216 0x1e6c01c43c9827a) (w 0xf5c1ce83c50872 0x18bc31e83d90d36 0x158c166864f0112 0x35a1e2c3c900ce))) (q (q (w 0x1b42058c3d50162 0x50c21c803900e6 0xf1425b8237027a 0x158c1128655096a) (w 0x193c03389510c7a 0x16021e2c7ad059a 0x96c3ec80cd076e 0x134c0f4880711c6)) (q (w 0x132c09a40cd8f46 0x1fc1028127042a 0x167c0f481770bda 0x25442bd85fd0c76) (w 0x61c24a407f83da 0x52c1028215099a 0x7b403f8199036e 0x15ec31d823911fe)))))) (q (q (q (q (q (w 0x32c044826912a2 0xd415985bb0166 0x195c166864f096a 0x4fc1d78067096e) (w 0x11c2ac86bb0c42 0x33406f804101d2 0x9f42ff863d0ba6 0xf141ba8279047a)) (q (w 0x195c16680890c5e 0xd632a8067096e 0x36c07c808705d9 0xe4c1ea83d911c6) (w 0x9e413e80bd006a 0x18bc03383c506ea 0x21406d40358112 0x1fe1ea83d911c6))) (q (q (w 0x7f406a801b0105 0x1c0c06a40cd8c0e 0xe2c066813f02d6 0x43c085807f0722) (w 0xdd413e8279006a 0x19c044862f078a 0x20bc189869a806b 0x17fc31e81190ab2)) (q (w 0xd42f380890c5e 0x258c3dc40678a2e 0xf4068892080ff 0xc64086810f096e) (w 0x19c044862f00da 0x33610985ba80cf 0xf52005c00b0d51 0x18f4068c3d71256)))) (q (q (q (w 0x19c044862f0bfe 0x9c49a81ae80cf 0x2742e980df09ce 0x145c035876f0e3a) (w 0x6e4033853b023e 0x49e01a85e704d6 0xc9c04b812d0835 0x49c2cf81c10c9e)) (q (w 0x18bc2ff863d0372 0x156408f85170112 0x179c033853b022a 0xafc3f14097806a) (w 0xed441788c1064a 0x22431785ff0c7a 0x4542ac811f0a2e 0xd42f380670a76))) (q (q (w 0x8442308656824f 0x14ec04b85d30b76 0x25e01a85e700ce 0x25c02780e901f9) (w 0x49c1eb88c1068a 0x45428b8559124a 0x179c033853b023e 0x18f4044862f006a)) (q (w 0x9843ea40358bfe 0x19e25e864e809f 0xd52027c439009d 0x2dc1b84089854a) (w 0x31c06286b4812f 0x63c0ca8090824f 0x61e1d784fe8123 0x6be20686871015))))) (q (q (q (q (w 0xada0f4c13f0f31 0xe3c1bf884f05ca 0x223c3ca831d0712 0x1abc36085e10972) (w 0x85606f823a83db 0x1e00680071075 0xf6436083170d5d 0x13c2006c1ed0d5e)) (q (w 0xc5427182a3102e 0x169c474852883db 0x9ae0f885d084c3 0x21d215bc40d0d99) (w 0xf5a166c32d06ce 0xd0c09443159182 0x5fc2f7412982f6 0xc7618d845082f7))) (q (q (w 0xc963a7882f1265 0x1fa21a1c41108a5 0x1ac0da437183ee 0x6cc01181b08717) (w 0xe3e10987d28047 0x62a1d7c0ad0b49 0x5a613d827902d2 0xd8a1dac4b10fe1)) (q (w 0x4b41eb4363875a 0xf1603b8666875b 0xe721e4c2450929 0xc0c18282bf857e) (w 0xf5c15f83d887a3 0x16e215fc303060a 0x1eb400643e1816e 0x129e418839e883f)))) (q (q (q (w 0x10c0db806303d5 0x175410985c080c7 0xc641c8872283d7 0x1b418144b99242) (w 0x12e625c84bb8632 0x126a25ec05f0c09 0x10ac18344cb88e6 0x172c4158526899b)) (q (w 0x7b621881ec89a7 0x14ec32a838d0d4d 0x18f410482110426 0x19522b1c26f0bfe) (w 0x12bc256864f09ae 0x1606383827089af 0x4b22f0c7d907a9 0x198411b412d8cba))) (q (q (w 0x17be3b3862c8bdb 0x19da333c4390c59 0x7bc30f467983aa 0x1aa60e9827c8d37) (w 0x1722234c4690cdd 0x19be2e885d7100a 0x1abe2d582d70f69 0x17542eb88970ba5)) (q (w 0x2b413c823d06e2 0x32412f88330436 0x6dc43583fb0f16 0x2c02385471092) (w 0x274014889f0d92 0x97c41986a5021e 0x1df41f9807d1142 0x1ada1b8c0ad0b9a)))))))))) (q (q (q (q (w 0x101605682d9080a 0x43c02480270d6d 0x1b0603e80ad0d4a 0x3ac43d82531261) (w 0x6dc02582d50d4a 0x173442481c70d82 0x97c41981d300fa 0x1ea4352404b815a)) (q (w 0x12e025825f80fa 0x1a9406f83a10b91 0x2b4168804b074a 0x12c20281b48097) (w 0x16241b8825f00fa 0x12e1d780ad04ce 0x22840e9800b0d49 0xa1c1448306815b))) (q (q (w 0xc1c171830486e3 0x8361068276880b 0x162642684ad0b09 0x9f226bc4d70cad) (w 0x11cc0c446c183aa 0x1b3614e872e8313 0x1502368c37712c1 0x3c00545418626)) (q (w 0x1c0e480800c8017 0x1a420bec17d0601 0xadc0d743018532 0x4b633b812c835f) (w 0xf02348c48510b9 0xc5c3fc43c18522 0x69e21d81a68e0f 0x8da2f8c2970be1)))) (q (w 0x524003472f88e2 0x1abe2da86ae800f 0x10b200fc4bf003d 0x3413843f987f2) (w 0x1c0c1ac474984d2 0xe07 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,1753174),(3,8412526041763293757582),(5,96768768565387),(6,1572993),(8,1026919682631073939),(10,657604719695413264),(12,98531808189609219535290440),(15,292188005004818560955529494560),(17,1035924683063902376),(18,118761685377159),(26,933921),(28,11677450286),(31,111611974123661),(33,96768768655499),(34,114362834010251),(37,63),(39,64878769872943),(42,1085462628489371790),(49,594269253753459172555980325003),(50,16174424203),(51,8854950601475991396384),(52,127007552839815),(58,131956831805579),(63,86321931624562),(65,7379494858986439647366),(66,114910240563337),(68,896281202871910422),(71,38688024583653881232490513),(72,936852637952909448),(74,1085497268072161446),(75,4464630029828477083673),(81,127008157278374),(82,869294244422115472),(84,75263159416390583672053896),(85,8117526762517462982796),(86,106114617319563),(87,1026944424595701917),(88,68010047157495888950247560),(95,118211795427475),(102,66528104423481),(104,1026944424864137369),(109,8154433764214355206280),(110,557138306461838821665126088838),(113,122407096840672632358789126),(118,436896998114123801),(119,9135411188751258165245873797788206449078548275226),(122,118761685950611),(124,121508719665298),(131,84672664182919),(136,10335994001),(147,968379483135492160),(148,2804242894467625213962),(149,2028404386284037923462673126735878),(150,1085489020795371696),(151,873790146729820294),(152,873792345753075846),(153,124804368777350),(154,14905419600110310195234),(155,873791246241448070),(156,873793445264703622),(157,873797843311214726),(164,107214464712872),(166,132506722246832),(173,95668787273862),(174,1121528812863496361),(175,702645114417717281),(176,86322065752118),(177,8560329705971848167591),(179,1040455772025503878),(180,1026926830530494635),(183,900821639964467334),(185,15503851655),(189,96218878451854),(190,132502896615563),(193,95669055742090),(195,4612203982418153283610),(196,974903),(197,1026919682966642856),(207,34760712756848120325087279),(209,11208343687),(211,3800308532600788828174),(213,11879637135),(215,9187577559523090268385),(238,4612231007314721300512),(239,8590868590),(241,132506654679185),(244,16443449513),(245,1116998264596930615),(246,75264524628592571142742210),(247,4243188036150737166358),(250,702645109116059681),(253,16711819465),(257,517946396499173398),(262,7121271971544306171930),(266,85216110985258),(267,1761415),(275,1121523315305160857),(276,136904567160984),(278,9187564043773922443440),(280,136351858401432),(282,576523981604839483),(283,70376663924798),(284,32989308600346),(285,32438948806682),(289,4722659249284775673885),(291,9187505493132220842129),(292,864744460675186720),(295,123617277192009961460531234),(299,12886450332),(300,16644833409),(302,5050916748228279694518374927654944),(303,1433747),(304,58034047669667897658761280),(305,9187505493131415617730),(306,4612231017210392829981),(309,1080927140004159539),(319,7674363499203963584599),(320,15053083660431359901748),(327,297140974714950986839901093940),(339,23757373539),(340,16711868617),(342,16174882951),(343,1117024664487215319),(345,933951),(347,136905372786883),(350,977349845126135840),(351,125359426764942),(352,1049465171377447046),(353,1121528813870252208),(354,4280162589091381600311),(355,1121520015294005401),(358,8006467955569902411798),(359,8892123369431062618246),(361,23757471843),(363,1026944424327389378),(365,118207634554904),(366,309521584070648515997811310680),(368,10470252679),(371,1121528813870309581),(374,68010047175517434285293712),(379,85770228949019),(384,9187559536327816569045),(394,8412728728488221622417),(398,132506990280849),(399,8412728725739240865937),(401,72846340947976033335263408),(402,8892357587951122882713),(404,1080987070167130256),(408,119311374639250),(409,14228807826),(410,14363025554),(411,14563532854),(417,1085494517749383337),(422,680106771759169623),(423,136902151209113),(424,531473140380483606),(425,111612175630478),(426,531472590289027094),(428,16644964481),(430,864770299802632225),(431,131957301846209),(433,436899196600541213),(440,1597582),(442,869296444452053106),(445,702640713217089569),(453,96768768655505),(454,9187505488733100589209),(455,4464404833902378016800),(458,136902151110809),(459,1117015867454570648),(460,9150598488137800417432),(461,9150395803062139101241),(462,1026942225639629000),(463,50583642456090),(464,50583642390554),(465,517963990765748250),(470,8892344072755134087344),(471,516150),(472,1704075),(474,563003285641101341),(477,15034196124),(478,1228939),(480,125359426707591),(481,517963990832963654),(482,14429839495),(484,4722929492202868973627),(485,576514084792107040),(486,576514084792041504),(487,576514084523606048),(488,1026942225639669902),(495,11745411211),(496,1080925489058750487),(497,563014832191553595),(498,8892398124748299206850),(499,43525941701101317956001824),(505,13557612719),(506,35667370426252419142180911),(508,8707912668511236079783),(509,15637995687),(514,13758939278),(517,864774697849143329),(521,1121523315305357481),(522,517963990832963606),(524,1117024664621465768),(525,72846193360510446021918877),(526,1117020816129196200),(527,12349448321),(538,131957301805228),(542,1765472634030309422),(544,13758505102),(545,8657977441),(549,13960323270),(554,72846488431829688402452620),(556,96218677321867),(557,4243192539750297198647),(560,562985691509096496),(562,16443408564),(564,576527280341049406),(572,1026919682631098536),(573,95665095827510),(576,74962293209726508034818248),(578,16711983320),(585,563013731606028348),(589,70376663924795),(592,1121528813870096557),(593,111612242813070),(594,1425454),(595,7969961796231957798938),(596,8412728726288393060509),(597,1008889889078911009),(603,84122774093938),(604,125359426314385),(605,15101149329),(606,644071375254192175),(608,14351864145614343323654),(609,126458199654539),(610,132506721984685),(611,14315123789751604543522),(612,15089887040847405711394),(613,576523981604479031),(614,13288956046),(615,3187043),(616,3187015),(617,67705454285126227915653152),(618,130307363307718),(619,15100551282),(620,1035908187906162790),(621,14315123807345938333762),(622,684626314707550241),(623,10336018579),(624,3219811),(625,1085492868750647490),(626,1085473625149415478),(627,80273610948722),(628,1080944184179867760),(629,47153494035810483368894497),(631,1116972981198831736),(632,126458200195277),(633,1433627),(634,544971292731129894),(635,563003285842886688),(636,15101173958),(637,72846488431801645016768544),(639,517964540790104090),(640,1085495067505270953),(645,32989308665898),(656,684627416971264024),(672,16711950537),(673,9039931538342447481026),(681,810742502202245148),(687,13624287371),(688,80273610948662),(689,40047679114757260067908356668870025248),(690,132506252296390),(691,35666521677843004056191001),(692,96218677297287),(693,963869287847886934),(694,1035951066040360999),(695,80273610948698),(696,1008886590141939808),(697,132505983885488),(698,8892199930625599651856),(700,4612122903329330561056),(702,134703127920821),(704,47152829844899503268036640),(706,98967590600828),(708,1116991675178483841),(709,1085497268072095913),(710,127007150432391),(711,4353949547791886106646),(712,16107962497),(713,4722659249284238778385),(714,15503909011),(715,8523368657783845109894),(716,1121528813870399686),(717,9187505493132019638466),(718,1121515068766822581),(720,1253511),(721,1121517817747218616),(726,136905372278929),(739,1117015867252219962),(749,132506721984657),(752,8412728728487684751513),(758,8855473078960982507582),(759,8855446079355061403737),(760,9150670554529273716941),(763,106114684657821),(770,463901001410535438),(771,98967590600818),(772,4722929486155488034848),(773,684626314707836961),(777,44131105699797613446176793),(778,1008923972597653593),(780,14362271834),(813,1085497265521819817),(814,1026942225639678146),(815,13557637262),(816,131956831797359),(817,4722659247634904252433),(818,9150621011629736509529),(819,1080987063321100335),(820,13758750865),(821,8412683683694915371161),(822,562999985160208413),(823,1080943081916153888),(824,8117522241875204046988),(825,74962256293719262832951494),(826,118761685909639),(827,16175112368),(828,132506520658095),(829,7084252339176946802713),(830,10537296014),(831,8855301932278463569979),(832,136905372475561),(833,1572927),(834,106114684625063),(835,75264524646614667106132162),(836,16644751479),(837,16644882551),(838,896295497529737232),(839,1080944184515412080),(840,136904768725208),(841,4280162600086766542898),(842,132506990739681),(843,8412728726839155589314),(844,123709622001783),(845,72539792432471194164977686),(846,16175079640),(847,14429659278),(848,14429667481),(849,563003285104230429),(850,1433754),(851,1121528813870317752),(852,106115221545105),(853,123708816728209),(854,9187564044322738634842),(855,1121520016501743670),(856,14429692051),(857,80273610948732),(858,864771402066083904),(859,80273610948666),(860,86322065752122),(861,106115221586076),(862,127008023118026),(863,12685000875),(864,132504104665263),(865,117658214400142),(866,797233348962942992),(867,123154899664942),(868,10537255051),(869,12953493680),(870,132506722246861),(871,8412584591307564245127),(872,1013429227600052344),(873,106114617548957),(874,4612203964823819755546),(875,1117015867252219958),(876,1261707),(877,11812593834),(878,15101239507),(879,96217603424395),(880,14430003350),(881,11745312918),(882,123709488234649),(883,1121524408642306150),(884,596758433233301061579059953696),(885,123709084893296),(886,810742502202146832),(887,436884901674221593),(888,1085494517078286505),(889,15101173935),(890,132504104575133),(891,131951596937240),(892,1035945575462789254),(893,8412728724089906725062),(894,131956831969391),(895,127008090284182),(896,8892357587952868188354),(897,131953811882113),(898,85766269542459),(899,9150670553429560754391),(900,8855446047466539458593),(901,15503745190),(902,13960265903),(903,445710404151649353266199224349),(904,9150670557827942449320),(905,1116998822272401560),(906,15503745198),(907,8744783628215627874498),(908,131957301846188),(909,35666521691354353029660697),(910,11745312913),(911,5608490317826732245016),(912,517946946456313882),(913,8412728726838685819080),(914,118761685803158),(915,7342335619424651501590),(916,4353954082180724908087),(917,127008761372838),(918,4243142982560129671193),(919,576523981604708414),(920,98967590600762),(921,6530642832140206915598),(922,1040455773166354566),(923,55617118538808251510825103),(924,55616786497414924738887814),(925,11745337483),(926,8412526042313250930856),(927,114359343890567),(928,98967590600767),(929,53332555513885),(930,4722803382617142657056),(931,6161743979463638966294),(932,292768064666468384),(933,1116976274834137143),(934,596757225045801650684908077250),(935,132506252288153),(936,10335928343),(937,1228935),(938,977344347165614102),(939,544971292731113504),(940,96216797241383),(941,126458870554720),(942,995412625906122888),(943,4353949569234174959671),(944,11678351531),(945,1121515067156136117),(946,103915594293390),(947,8855401009271242760281),(949,1121528813870399654),(950,1085497268072218825),(951,11745280145),(952,11745304711),(953,132506252443864),(954,86321931640974),(955,106115489980561),(956,106114617516185),(957,5571448169104866164774),(959,15504023726),(960,4612122917624928018464),(961,8264848490437457002592),(962,15369691238),(963,1704131),(964,6825826766117115674646),(965,127008023068814),(966,7084252354570109820987),(967,1121530463808970936),(968,96218408665227),(969,1116998823077904536),(970,9187505493132019597506),(971,869293696008462390),(973,13960298671),(974,972895731106586827),(975,68916926151810173283926151),(976,1622155),(978,15101264077),(979,8154023897061214609437),(981,1204366),(983,15101296841),(984,1013422628717961364),(985,14832705692),(986,9187505493131415535773),(987,864776896872398881),(989,7158129430352400441490),(990,9187564043226314031272),(991,114360954577031),(992,562982391833141274),(993,72845492235592665281167528),(994,1117015867252736089),(995,118211594494102),(996,15235342503),(997,123709823754385),(998,563016481593212990),(999,4612217503663067455550),(1000,1121520016703504534),(1003,1085497268139204777),(1004,8412728726838417309849),(1005,1035913683047768091),(1006,127008023134358),(1007,864790096045736000),(1008,576527280139722814),(1009,13960265873),(1010,1228945),(1011,1080962878159519873),(1013,8264825958693344084000),(1014,7084337934513203847201),(1015,15101296785),(1017,562985691509030944),(1018,111063963394187),(1019,1884279),(1021,15436013683),(1022,4722911482202070376473),(1023,8892357570357997478059),(1024,1008911879848984609),(1028,127008761045127),(1029,1121530463808970968),(1030,8707899145067970306223),(1031,2031735),(1032,864787345790091328),(1033,15101239504),(1034,127008090284242),(1035,1121528814205984976),(1036,563014832191553598),(1037,436899197137412125),(1038,563014831989858366),(1039,576521231281930295),(1040,12953550905),(1041,873792346357121158),(1042,869290946491195534),(1043,972895727415115923),(1044,14429593735),(1046,117269494144196338226946082),(1047,8412728729037172129949),(1050,702645114417979425),(1051,221207),(1052,66498742345067553988214924),(1054,118761685926041),(1055,1022381994317332530),(1056,1228815),(1057,1261713),(1059,132504104698001),(1060,8412584591307564245134),(1061,132506990485680),(1062,1116991675178483832),(1063,8892357587952868163778),(1064,1044962122310992040),(1065,833234654902837280),(1066,132504104665233),(1067,106114684625049),(1068,9187505488733838868674),(1069,95669055742107),(1071,9187564043226448634072),(1072,136905372664009),(1073,85771706024074),(1074,1121523865061171353),(1075,101716571013289),(1076,106115490029721),(1077,1035924132972314758),(1078,1121523863517593781),(1079,127558852821207),(1080,132502896590993),(1081,96217603424391),(1083,106115020071065),(1085,106115221594269),(1086,864774697848881185),(1087,869298643206905910),(1088,869293696008462448),(1089,1049465168827113642),(1090,66498447057536491931697290),(1091,136902151053457),(1092,869296444452053046),(1093,8264825944946160115767),(1094,38688024583653881769361433),(1096,616566683526024983688425119938),(1097,8265109701964690702432),(1098,118207634554970),(1100,968370136682684550),(1101,4722803382617142591520),(1102,4612231017210728341529),(1103,7158124910807975280774),(1104,1597615),(1105,10469777501),(1106,6530723931569323991072),(1107,13960323247),(1108,117657945956491),(1109,10470211719),(1111,8412728729038245871773),(1112,84122774093914),(1113,1035929630933377194),(1114,14497276099),(1115,79172958330896),(1116,123709555376284),(1117,68917073748281861346967709),(1118,15101141148),(1119,136902151110825),(1120,8412728724089973784721),(1121,96768768532615),(1122,129757808771242),(1123,1121528814205984944),(1124,9187577554575019221164),(1125,131956831281210),(1126,123708615549073),(1127,1008889887065841751),(1128,124806650757288),(1129,8412728728488557338818),(1130,8412728725739174199490),(1131,84122774093878),(1132,10268844167),(1133,1026919682631073959),(1134,131949516464240),(1135,85770296508509),(1136,136904701386921),(1137,1013428676367556761),(1138,10201063448),(1139,4243188036150669549590),(1140,4243188036150669795353),(1141,1008905284121591904),(1142,47153494062834282639663137),(1143,8486186877131357364311),(1144,66498447197157976588845200),(1145,517946396499173414),(1146,8855139800492855271457),(1147,1035926881885814886),(1148,1286283),(1149,132506721845393),(1150,75264044855604722401665196),(1151,32989308665882),(1153,513446095607955488),(1154,106115489964177),(1155,963853889651286074),(1156,10537320587),(1157,4464643554371925901368),(1158,10537345171),(1159,4612231017210325721117),(1160,96768768483467),(1161,96768768688267),(1162,10537279627),(1163,797205857883873312),(1164,14429577351),(1165,562985691509096480),(1166,1085497267669303441),(1167,52592996033165334151430161),(1168,15101264017),(1169,68917073725759463754014865),(1170,8412728726287990104209),(1171,85770296336442),(1172,4612230989720387510304),(1174,1013427026764472460),(1175,8412728721890614984857),(1177,8892357587952868016281),(1179,136902151151773),(1180,8412728728487013326993),(1181,136902151209141),(1182,1080990369439408224),(1183,94012271190066),(1184,74961665921321318558793817),(1185,9150666047630171045977),(1186,4722929495501739524128),(1187,1117024664419237999),(1188,1121528813870252205),(1189,1121528813869990061),(1190,8855473063568490938479),(1191,96217066455174),(1192,974962),(1193,707147614131372146),(1195,864776900026572833),(1196,562985691508981786),(1197,576525631073271855),(1198,16175112400)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2360860,get4 s2360860 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2360860 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x11a214dc29b0781 0x99c0d343c1896a 0x99e14f85f0834f 0x8b21e4c4b30791) (w 0x304439422d881a 0x12ce36d803888d3 0x17c632f87170605 0x189232fc0e10aa1)) (q (w 0x9ea38bc623095a 0x11523b4c1c70eca 0x114222ac195032e 0x1df60ed827b032e) (w 0x1e662ea84ad0bad 0x38417b84ad0ab5 0xadc11647178e2e 0x1e8e43e85ca845b))) (q (q (w 0x8a3d4c46d046d 0x7ac2d247ad82fe 0x151c12885d683d7 0x17c0d342518e0a) (w 0x12ec3918920834f 0xd4a382c8bd0632 0xfcc3d086b5004e 0xd4e03e810f04be)) (q (w 0x52c2f381890b1d 0xa435a83df0b82 0x2cc12f85a706a6 0xf4a1a9c07d021e) (w 0x6bc34385410a86 0x10340d7c3170d9a 0x179421b85e287a7 0x150e46f86568a83)))) (q (q (q (w 0x1d322c7c38d10c9 0x143a1a0c3410cba 0x255c2a885df0232 0x30400d810e8a1f) (w 0x18e0c080628037 0x248a077c2bb01dd 0xaee35588d50d2e 0x1af2343c1f10cd9)) (q (w 0x205419d82d7008a 0x6e430240458562 0x10341a0885e8677 0x1c8e1bf869c8d57) (w 0x17721a1c1e10685 0x7b23a6c52f0422 0x12c424741ed853a 0x14c408e8528891f))) (q (q (w 0x4542a847b98a3a 0x1dc405e8822822b 0x1f4e3b7871d10e2 0xac43eac2d90fe9) (w 0x7c434947e98b2e 0xce406b469388be 0x1074165869c81af 0x8439f42cb8832)) (q (w 0x35e19f80d68833 0xc7e242831f07b1 0x1fcc1e684450791 0x111623388188793) (w 0x156a39fc4390f99 0x1ca42a34445888a 0x119c15783dd0a8a 0x10dc2aa843f0ab6))))) (q (q (q (q (w 0x1534349854e8e53 0x111439485470a8a 0x52222c55b08be 0x31406382db0242) (w 0x236c468876a8a9b 0x1dae20282a28e53 0x140620b85010915 0x1dae15887850ed5)) (q (w 0x18223c2c8ef0c55 0xf9421646098962 0x1bec1ce834107ee 0x204c1eb869d0146) (w 0x108c20140a3862e 0x103c155876d05fe 0x1814051864887cb 0xf5c1e8805f0356))) (q (q (w 0x17fc31e83170d3a 0x15a20d5c5bb0372 0x1c4273440382b2 0x24ec0b4440f80ee) (w 0x110c26b862e8edb 0x135e11e88208887 0x1df43b081ab0759 0x10e432783170d3a)) (q (w 0x254411b859f0bfe 0x181a0d5c4430566 0x1234147816d03e6 0x124c24a845d05be) (w 0x89413c823d031e 0xdb41b48655072a 0xf341b3836b119e 0x18bc1d585fd09ee)))) (q (q (q (w 0x6ac22186210cae 0x384253416d806a 0x139c35880c50ab2 0xf3418483b10cea) (w 0xd41b386570756 0x13dc32b41f38c22 0x5b4310803503e6 0x6ac31784430ba6)) (q (w 0x6ae21c83e282db 0x195a0f9c00d03bd 0x934140428f8756 0x195c217824f091e) (w 0xdcc0dc81bd063a 0x1fac1e586ef04de 0x193c1e3863b0af6 0x25442cf821112b6))) (q (q (w 0x342f381230566 0x14ec310828f02da 0x5b40f9424d8b76 0xa0610885ba849f) (w 0x34331816d0bce 0x5b42f3853b0246 0x93612685170b3e 0x1e3c35381e903cd)) (q (w 0x86432a82c31292 0x19240b685e70412 0x247a0f3c59f0876 0x14ec28b811f001a) (w 0x8da0f4c16d0bce 0x254418b81e903ce 0x5b429d800d0566 0x7ca0f3c24d0c5e)))))) (q (q (q (q (q (w 0x167c0f3864f0872 0xacc13941e782da 0x5b42f38035001a 0x7ce1d6869c83d3) (w 0x6e4126862f0bfe 0x934317832703d2 0xd42cf806703ce 0x14ec140816d0bce)) (q (w 0xefa033c16d0bce 0x24e4409845105e2 0x193c28b8327064a 0x18f40dc81c1037e) (w 0x5b42f3859f0bfe 0x164c2e941c180ce 0x7040b685e7001a 0x12e428b83250ab2))) (q (q (w 0x19c2cf84390c9e 0x706127863d0bfe 0x19a0f3c4b712a5 0x9142e9406780fe) (w 0x9c403fc16d0bce 0x342f380350566 0x23c28b41e982da 0x342cf82b300ce)) (q (w 0x1fc0b685e7006a 0x1a8c077826e80cf 0x174c07083b3076a 0x19c2ac862103d2) (w 0x18ec2fe857b00fe 0xd4317800d0566 0x195c0e0816d0bce 0x1dc439d81e680cf)))) (q (q (q (w 0x9c42f3407f80ce 0x8401484cc811f 0x8601080ef836e 0xf7c273416d80ce) (w 0x22620b6c06702da 0x9c27380c9081e 0x179a0b6c06702da 0x7060dc81d50fe6)) (q (w 0x110c15980cd04dd 0x3362e98657048a 0x23e0dc81d5011d 0x61401b804d0251) (w 0xde07882390742 0x19a026c16d021d 0xf441ec40f180fa 0x20bc189807d0253))) (q (q (w 0x181c0fc87b111e2 0x1ddc2ac81c7039a 0x8f4125827b04f2 0x19c2ff863d0472) (w 0x61618b82be82db 0x5b40f3c9590bcd 0xc2c221894482db 0x19c0ea86c50c9e)) (q (w 0x7a6134816d0c5e 0x55c36986cb0c0d 0x7a403380f1036a 0x8643e085588433) (w 0x4f40c680228433 0x19c13d86cb04b6 0x94c3428606849b 0x17dc07881b504f6))))) (q (q (q (q (w 0x8640f48067049a 0xacc04741e783ce 0x79c32b408f80ce 0x5d40b685d283cf) (w 0xd448d85d282db 0x6d41fd830483d3 0x64c22487188433 0xfcc3cd87c9085a)) (q (w 0xb441b18620849b 0x19c03e81b7049a 0x9c601a8902849f 0x74c42480a50099) (w 0x18f403e82710bce 0x156403f81b900ce 0xd40f38175049e 0x37c352806680ff))) (q (q (w 0x79a03fc5d300fe 0x174c0ba803501be 0x19c35280670db6 0x864229407f80fe) (w 0x1143cf859683cf 0x179a022c69707aa 0xb5c45340cd819a 0xa7403385ff0c7a)) (q (w 0x7a210cc07f0c5e 0xa8c1a384890412 0x1e541ea83d903f6 0x1fc31785ff0c7a) (w 0xbe41fc41e98cae 0x5fc3b481b1049f 0xd7c10e8607038e 0xf541ec86910b46)))) (q (q (q (w 0x1e540f485e70826 0x1fc31785ff0c7a 0x1320f4c21900ce 0x3c43b4837504be) (w 0x38401b404d80ce 0x181c129855904e3 0x1b140e381cd047a 0xe94026827d04f2)) (q (w 0x19c01a819907aa 0x1fc31782690ba6 0x15642a18270809b 0x73411e860704a6) (w 0x9f413c86c5038e 0x9a401a80670332 0x150c125803684e3 0xd403381990ab2))) (q (q (w 0x3c409440378cae 0x18f401b88f10cba 0x74c03f862f0bfe 0x1b2c0fb81f90d8a) (w 0x19c0b688670c0e 0x9c411882690cae 0x1343ec81e90ba6 0x18bc2ff82190c7a)) (q (w 0x188403384f300fe 0x7a432a8035019a 0xc94446853a806f 0x17fc31e85bb04ae) (w 0x1fc31780350566 0x179c006823d006e 0x181c208814c809b 0x1fc31786f504a6))))))) (q (q (q (q (q (q (w 0xdc033804d03aa 0x93c22840cd84b6 0x10cc3b281b1089e 0x75436580cd02fe) (w 0x13601b8067009a 0x158a066c31708a1 0xacc2dd80cd0862 0x195c1258443006a)) (q (w 0x9ec2f385590ba6 0x13403f862f006e 0x342c085e681e3 0xacc07881b903aa) (w 0x3c601b803500ce 0x332096c12d0835 0xd1419388f10866 0x213c1eb83d5053a))) (q (q (w 0xdc2ff863d025a 0x3c4026807f0c5e 0xd403386570382 0x77a01bc0370ba6) (w 0x2354160404d8886 0x220c218842505fe 0x79c0a6845100f6 0x19c2ff863d03aa)) (q (w 0x193c03f862f062e 0xdc324804d086e 0x19c212879a80f7 0x192421b864f062e) (w 0x3c601b807f0c5e 0x3c4228842b1019 0x1fc317831700ce 0xdc32484370c9e)))) (q (q (q (w 0xd4047845081e3 0x1fc31783170932 0x192402684370c9e 0x111c441408f806e) (w 0x5344528452829b 0x1fc317831700ce 0xdc32484370c9e 0x914078808f0932)) (q (w 0x13403d85e70cae 0x14da01ac0350ba6 0x1a5c16a86bd0fc2 0x14f425a85350a56) (w 0x1c1a01bc04b06fe 0x10dc01b404d84ce 0x1af429b804d0a72 0x1a5c1bf82d705aa))) (q (q (w 0xde1bb85350a56 0xdc1ec404d8d3a 0x1ee239823680cf 0x10e429b87e90071) (w 0xd203fc52b086e 0x1ec01a408f8e42 0xc03f807b8a4a 0x23940268539006e)) (q (w 0xb6c085407f801a 0x209c29040f180fe 0x1fc16d810e829b 0x5b4012814c82db) (w 0xdc03f82db01e2 0x19c44883d4804b 0x13401b852b0a6a 0xc4c186804480cf))))) (q (q (q (q (w 0xd2022c52b0a6a 0x11429b8437046a 0x13429c84b50a4e 0xdc1ec80670a7a) (w 0x1360eb88fa808b 0x1a429080e71085 0x14e429b831b00ca 0x19e29184390876)) (q (w 0x274290802701dd 0x1cec38e806b021e 0x39c098406780ce 0x12fc40f406981d2) (w 0xe9c1d484da80ff 0x20a4358852081df 0x1fc29640f1922a 0x19c472852501e2))) (q (q (w 0x12ac29882690f72 0x23cc0cd850a80cf 0x12c429f407f83e2 0x1ee472807a829b) (w 0x5b621c80650a71 0x5b429181d30f75 0x184086804700f6 0x14c40a6852b0a42)) (q (w 0x3143f2407b9052 0x1ee033852900f6 0x14e20a6c14d0a61 0x18b434d816d87c2) (w 0x180c25686008337 0x51c0a085888383 0x16fc25785b883bf 0x23ac258858483d3)))) (q (q (q (w 0x180c25785fa8433 0x18ac258864c8463 0x14fc256853c849f 0x9c6474862484af) (w 0xa062d884b10b7d 0xa3e2df84ad0b79 0x32159c4af0a7d 0x12c42eb42bf84f6)) (q (w 0x1c6c00042c18b96 0x157425885508587 0x1934256864a85bf 0xbe618b81f285e3) (w 0xc2e14382890ac9 0xaca186c4af0c3d 0xace0f4816d016e 0x1f9a0b1c1630801))) (q (q (w 0xc760a38141028a 0x175a1a3c7ab10c5 0x8c21afc5d1095e 0xd8e14382890aca) (w 0x664206877f035d 0x13c44ae8794835f 0xd8c0d783170d3a 0x22441ec41af8e46)) (q (w 0xda618e837f07aa 0x125c1ea87890b45 0x7a40f8800d093a 0xc34312436b806a) (w 0xc34166836a861b 0xd7c1b480010566 0x6be1b18035035e 0xace2c4822f083d)))))) (q (q (q (q (q (w 0x6e40d2805f0309 0x3424e84990d96 0x6160d78359028e 0x7040cc87610145) (w 0x52c0a38143035e 0x6bc147815305e2 0x340f2891c8147 0xb3619381f2834b)) (q (w 0x28c0c2435f83ca 0x6bc15981af06b2 0x127424b82c28147 0x9f41048257051e) (w 0xd64051800d03c2 0x4b412d4185835e 0x4fc0e081850e02 0xd640f08141027a))) (q (q (w 0x61600680a3035e 0x54c17884210801 0x5940b8844f030a 0xd640f0828f04fa) (w 0xafc051800d035e 0xd64051800d03c2 0x1c5c04740a3835e 0xa3c4348877047a)) (q (w 0x1624051800d0f32 0x6161ac800d0b16 0x340c281db0199 0x5140ef40cd86b2) (w 0x11243658588830b 0x1f64006892f11c6 0x78442b41af830a 0x10c421981ae83bf)))) (q (q (q (w 0xd6405181c1019a 0x162410d82ec819b 0xa8c0d28349001a 0x6140d789330fb2) (w 0x1314006874f03be 0x7043a7841d0d9a 0x28c1ac81df019a 0x3e406c40cd801a)) (q (w 0xb240188005003a 0xf541ec80db010e 0xe4c1a7839511c6 0x3405180cd044a) (w 0x167443082a2803b 0x81c0f882c0810f 0x185a051c49d092e 0x180a066c6250962))) (q (q (w 0x231207cc5f50962 0xcf413b818d0f3a 0x114422782a30906 0x76c219884b118e) (w 0x21640ae80870432 0xfbc00e800d01f2 0x6961628624810f 0x69425882c50c2d)) (q (w 0x7414080350582 0x21e043800108ba 0x34111821d0431 0x3400e857d034b) (w 0x11920d7c01d0432 0x1f5a12bc29d0286 0x10c412b81af082e 0x121a043c00d010e))))) (q (q (q (q (w 0x6be00e8087034a 0x1e3c12781530145 0x21c00e81a50502 0x83400640a3806a) (w 0x127424c88410e66 0x7414081f102a6 0x24dc16f82c101c2 0x1e3c1278035019a)) (q (w 0x105c10c8087034a 0x2cc0d7800d003a 0x159c0a640a38146 0x122442c838d0002) (w 0x3e424b803503e2 0x93c0a98145010e 0xb8c00e82c10502 0x231c13b818d118a))) (q (q (w 0x28c0ed843308a2 0x23cc01a4087801a 0x54c04382090582 0x76c21988c7049e) (w 0x7400682810146 0x21c00e8590810f 0x200ec01d04b2 0x1b041ac4087882a)) (q (w 0x3424e801d0072 0x4b405380fc8147 0x1dc389813100d2 0x6140e0832310ce) (w 0x215c366805b036a 0xc9c0b28043027a 0x754051817108a6 0x3424e801d0072)))) (q (q (q (w 0xaca021c25906b2 0xe41ac81d50d96 0x10c006849d003a 0x6c405e812e8147) (w 0xb3c0c6817d0eba 0x1dc42c48573077e 0x28c49982cd064a 0x75402182bf0d96)) (q (w 0x9641ac81c1030a 0x3424e801d0072 0x28e00683950087 0xd3c0fe877101b9) (w 0x74c2c887e70726 0x28c0ea81cd038e 0x127400e8039044a 0x10a051c043001a))) (q (q (w 0x3413c81ff0912 0x33620a8034814f 0xdfc00080b706ce 0xc340f480430b22) (w 0x71c3f38703014e 0x7401c81d5039a 0x75437b800d093a 0x3424e801d0072)) (q (w 0x6cc01c40a78146 0x1d1a06ec49d003a 0x6c424e81e9092e 0x9f410480b301f3) (w 0x3424e801d0072 0x405b80f8825b 0x4b408580a10fa2 0x37403b80710272)))))))) (q (q (q (q (q (q (q (w 0x7a413e82090e06 0xe42c882310dee 0x10c006849d003a 0x8a051c0a70146) (w 0x9ec34088fd0942 0x19dc021800d04fa 0x7401c80a3014e 0x1d8c0c54023893a)) (q (w 0x7401c827d039a 0xc74021800d093a 0x1db4011818d0e06 0x8c021800d063a) (w 0x9ec0c688fc8147 0x19dc011804304fa 0x7401c800d03aa 0x28e05180a7893a))) (q (q (w 0xafc13e818d0e05 0x29e011800d014e 0xe4c00682530d85 0x9e402180a30b22) (w 0x8c0e684790352 0xdfc18e81c70e06 0x75402180a30b22 0x127400e8039014e)) (q (w 0xa841df400d801a 0x7638287ef053e 0x14a2011c00d046d 0x484290404380ce) (w 0x40c17788f08147 0x132a053c1f903ee 0x3424d40dd801a 0x4b600687a881f3)))) (q (q (q (w 0x9b209cc00d04e5 0x341e7414d801a 0x61600683ca82fb 0x11f20c5c00d08fd) (w 0x3424841a5801a 0x6be00683cc8353 0x207a0d8c00d04dd 0x343fe41b3801a)) (q (w 0x73600682348383 0x1d120f4c00d1135 0x3433141f7801a 0x866006872e841b) (w 0x90a118c00d09a5 0x344ad4235801a 0x90e00685ec846f 0x1742006c00d0791))) (q (q (w 0x11bc011424f8cfe 0x1b4073850e84af 0x8b212cc10f0216 0x11cc011422d83aa) (w 0x69622f81a484db 0x39c01a86870a91 0x17042f585dd0216 0x9be0938811024e)) (q (w 0x9ce2ee866d0a91 0x17040f886df01d2 0x6242f581f10ef6 0x9bc1ef814b0b82) (w 0x21aa137c683006a 0xe00180710302 0x19a0d7c309035d 0x20a43c142778246))))) (q (q (q (q (w 0x245441485608503 0x1f342df428f8d62 0xebc1bf829f8b7a 0x4141e842a1866e) (w 0x6a621781a8820b 0x45c1b387430309 0x1f2c28142b38b62 0x203c07c42bf8226)) (q (w 0x151415082b28583 0x9961d982648543 0xa8429283870581 0x862150c3370b4a) (w 0xa8400083af066e 0xace1d780228543 0xb0e34c82c1866e 0xb1615182ef0ce1))) (q (q (w 0x65401d808100b5 0xee07e80ff0212 0x2cc01d875302c1 0x203c000832d06a2) (w 0xa741c48377068a 0xa841eb85af06ce 0x2cc06380868077 0x423882368103)) (q (w 0x43c03b80391232 0x20401d884f0b72 0x16d42d585af02c2 0xb141b382a1075e) (w 0x16d43d783d70076 0xee16182a10b56 0xec32e87b5053d 0xebc19b85ab0b6a)))) (q (q (q (w 0x21fc13d403b8542 0x20609185a7110e 0x21e0ab81cf0715 0xcdc29286990045) (w 0x15141d787a5057e 0x74c23d85b881fb 0x2320e7c27d10aa 0x22243cb805700da)) (q (w 0x1a2202bc1cf0436 0x1aec1ca80d3107a 0x50c0ec89050122 0x46c28181170a4a) (w 0x1cdc13e40d38a8a 0x28404d80d31112 0x235c2b0810b021e 0x140c08b852511b2))) (q (q (w 0x34e2a285b10236 0x1a7c00084710069 0x15c15980d300c2 0x45c292811b0a06) (w 0xc442a280fd0b62 0x3f42d8811b0a06 0x73c15940578a8a 0x12ca069c1d91112)) (q (w 0xc6c2dc40fd8872 0x22240c6802301fa 0xebc069827d04f6 0x24406787e481a7) (w 0x34c13e827b1112 0x22240e780228123 0x2461d7809103b2 0xd440782a10911)))))) (q (q (q (q (q (w 0x1e5c444827903fe 0xe5440740cf83b2 0xb02048c091019e 0xf5418a83770d12) (w 0x16c42d585b5048e 0x15140488525022e 0x14942f085b08123 0x24428181130236)) (q (w 0x15c2a285ab0b6a 0x74048c3bb00af 0x34e10c8034819f 0x71c2dc85870872) (w 0x34a0c6c3af09ca 0x41d785b901fa 0x22240c6869d008e 0x238c01880db0436))) (q (q (w 0x42d585b50cba 0x235c3d980c10d3e 0x140c0898525021e 0x15c048810d019e) (w 0x4141ec40318a8a 0x16d4087810d0062 0xd2018c0570122 0x2441ec80d38076)) (q (w 0x1d7403988d681b7 0xc447180851172 0x16d42d580db0cba 0x33c28181130a4a) (w 0xc62a280570122 0x16d408e87050b61 0xc42d381190a06 0x1b642b040318a8a)))) (q (q (q (w 0xc448685a102c2 0xf640fd84a880af 0x16ac2da80ae8123 0x34e06980cf8062) (w 0x16dc04382370b0d 0xa3c34483af0782 0x2043c9887f0b7a 0x169c09085030f2e)) (q (w 0x149406985b10246 0x16e206dc03100ae 0x9f40b880db0bb6 0x1e5c040879310fe) (w 0x169c01881210a06 0x149406985b10246 0x1b2c2d3408180ae 0x20402b85250246))) (q (q (w 0x47c492850281a7 0x16c401d86cb0b4e 0xc42d585b501a6 0x34e04080570a4a) (w 0x140c2d8803b1249 0x16ac2da811f0246 0x36e02b85250062 0x161a067c03b019d)) (q (w 0x15d40e985b90e7e 0x33c2d881210a06 0x94c13c821d0b7a 0xebc06980db0b4e) (w 0x15c29280310b7e 0xc601a8081027e 0xf5202bc04b0045 0xc4c46a408191a6))))) (q (q (q (q (w 0x206040882f076e 0xcdc2d585b5115d 0x33c19b83d4819f 0x33c4078056819f) (w 0x33c1c486ae819f 0x16d42d580cf0122 0x1ed42cd80ae8123 0x151c08e85ca819f)) (q (w 0x72c3de40d38b82 0x185a06dc13d118e 0x13742e540fd8cbe 0x5860628892820b) (w 0x177a08ac1230229 0x45602181150cf6 0x636376811b0aa5 0x73e2a3811b0a09))) (q (q (w 0x18ac2f1811d0aa9 0x661968018823b 0xec2d880310579 0x1fb42b8403b8b7e) (w 0x702038c07100ee 0x117c0c5407788be 0x76610f87308317 0x1ad2123c4eb0d69)) (q (w 0xa3e00a8571024a 0x14c214fc25f129d 0x249c1cf42b380ee 0x17242eb832d0d72) (w 0xea15ec77101be 0x9e4244823d0e42 0x1b542ad42bf844a 0xafe15f85bd0cb2)))) (q (q (q (w 0xb0613c81ff0d75 0xb0410d82251099 0x154a15fc779057e 0xb0610d85850e1e) (w 0xf7c0c080490499 0x1ce404e82c381d6 0x1aa413c86bb03fa 0x37c15f82c104fa)) (q (w 0xafe25287790ee2 0xafc074890d129d 0x425282bd0ee2 0x9443c685ea857b) (w 0x5040a38740857f 0x91432242c1828a 0xb261608022858b 0xfac21b86950c71))) (q (q (w 0xe4c24242cd87da 0x11b416442298452 0x8a62da82290c82 0x1c82167c3811079) (w 0x1a942e680df058a 0x5140a387df006a 0xb3431a88510b6a 0x8a40a083e907d6)) (q (w 0x182409285108453 0x113433b830903ae 0x18a43ef83ed07d6 0x5140a085850452) (w 0x16d2114c61b028e 0x1f0c33b42c588e6 0xfac0a28141089a 0x7a114c22907da))))))) (q (q (q (q (q (q (w 0x732166c21306da 0x8a431c88f7086e 0x17340a281470282 0x824243839a8453) (w 0xb043ef83ef0402 0x52c0a381450282 0x16d41f483eb0802 0x8a42e685b503e2)) (q (w 0xb1401a4201806a 0x23da100c2010453 0x51c01c88510876 0xfac0a2814107d2) (w 0xb1633c82008583 0x2dc29a82bd0dc5 0x15ac0a582070166 0x10dc31a886f0802))) (q (q (w 0xb040cc82c50c72 0x1d0411483eb07d2 0x7c40a08147028a 0x173410085b5006a) (w 0x80a0a0c2290592 0x1c9a0a2c72109ae 0xb6426c414786da 0x185432c42018876)) (q (w 0xafc12885c08453 0x187c21b861c84a3 0xb061ad87a0857f 0x50414586dd05ad) (w 0x27c19883d8858b 0xb141ab83d88593 0xcd2162c2c50592 0x11d426c42c9813e)))) (q (q (q (w 0x1aca16fc5970ac2 0x136401c843b0f9e 0x165c4a7889505be 0x31c1ab82d902c2) (w 0x27c145804b0592 0xd5400042df858a 0xcac05982a506b6 0x1cc0d7830285db)) (q (w 0x16c42df85610756 0x4176861908ee 0xb1404f835b0052 0x182435941af85be) (w 0x15c42b782ff0612 0xb7c0d7809f058a 0x6bc0398306858b 0x1e418342f185be))) (q (q (w 0x6bc16f82f1058a 0xe421d8022835f 0x8e025809f129e 0x4cc195808902cd) (w 0x136439a80b30002 0x27c099894f0046 0x8e0d780310312 0x8e01180c70591)) (q (w 0xe601182c11151 0x11dc01182ed0f41 0xc401c80c30002 0x50415d4023835e) (w 0x22621887108073 0x23143ff821d0b45 0x10c4172857304ce 0x94c3b6409f8282))))) (q (q (q (q (w 0x89441c41af8282 0x11e412a805904ea 0x50414e81af0ffe 0x16416a88c480b3) (w 0x16604f843102ba 0x22408081d510b5 0xbbc09f814304a6 0xa5c24082e3118a)) (q (w 0x1c42044c1410862 0x231404487ff0cb6 0x27c02c848105c6 0x1660a08431052e) (w 0x11e446882d50859 0x1bd40a084310b16 0xc84053408980b2 0x50c2b9845104ea))) (q (q (w 0x29c13c409f84a6 0x794129814305d6 0x10b41fb844a8203 0x40c01e803f0306) (w 0x94c43d81f901fe 0x754080844d03ca 0x164044809f0286 0x216c216403d8862)) (q (w 0x7e407d844b07ee 0xb9413c82530286 0x404226803d05e6 0x224129809f03aa) (w 0xa8a01ec43100b2 0x50437d403f8282 0x2260a082d680b3 0x19ca04fc1410d2d)))) (q (q (q (w 0x5043ca40fb8282 0x4060a087d881ff 0x2162008c1410021 0x50438041038282) (w 0x60e0a0838c82bb 0x1b3a0d7c1410cd5 0x50446041f98282 0x99e0a084e284ab)) (q (w 0x1cf214bc1410739 0x50442442a38282 0xb060a088ba8577 0x1a162c141105d) (w 0x50447e40078282 0xb5e0a083248593 0x235216fc14107a1 0x5040b442e38282))) (q (q (w 0xbae0a088da82d3 0x163a176c1410be1 0x5041a042ef8282 0xbce0a083d285e3) (w 0x4a20f6c14103d9 0x50435541298282 0xc360a0872885ff 0x98a068c14101a1)) (q (w 0x50404042638282 0x2be0a080ae8103 0x1bfa067c141019d 0x40c011c8150046) (w 0x252c164414185ce 0x1d7a116c1d5045a 0xd42398283050a 0xdfc01142838b86)))))) (q (q (q (q (q (w 0xb9e27c809e850b 0x16a20e8c1d10369 0xb5401f42838506 0x742188c2870556) (w 0x118c01f415782ae 0xc4e09e87ac83a3 0x17d42ec81250a11 0x90e0cc8242862b)) (q (w 0x15a18ec7850c19 0x12c0d943218876 0xb161c882c48367 0xd2191c66d0ca5) (w 0x194c2e8861f0d0e 0x16e426f80e70aae 0x14e407685b8864b 0xd4307832d064a))) (q (q (w 0x1d5405740ed8c3e 0xc940b6861f0026 0x183c076862d006a 0x1f8c409831081db) (w 0xc4633083190976 0x1dbc18843318e3a 0x66a04ec331013a 0x183c192809d0bde)) (q (w 0x84411a409d806a 0x66c0a285e48337 0x16e428a811301c2 0x155c04e816d0ba2) (w 0x14e401a860f01da 0x20fa04ec61f064a 0x19843ee87350656 0x17440f8825f093e)))) (q (q (q (w 0xd404e80c50b72 0x62402b4005800a 0x31600285b9013b 0x342076c04b071d) (w 0x4e2057c0af058a 0x12c3a440d18096 0x516025814c8273 0x6c20a6c04b0409)) (q (w 0x12c103416d8096 0x6c6025881c8337 0x1f32102c04b0f9d 0x12c37442078096) (w 0xb1614184c0846b 0x38a095c2830255 0x12c1e040e38506 0x7e025801e8623))) (q (q (w 0x4b210cc04b0431 0x12c11b412d8096 0xc960258444846f 0xb32077c28301dd) (w 0x12c12b42838096 0x9b6025826c84af 0x9da025c04b0485 0x50c0534243878e)) (q (w 0x9de2358282814f 0xcfc06b816f01b1 0xf0c312416f8672 0xa0e1528367006a) (w 0x202c28084630b09 0x180c155803f0506 0x13541ff42839292 0x194c37388170506))))) (q (q (q (q (w 0x4a41eb428387e2 0x13a2166c6eb0557 0x14e435080e90ee2 0x24c05c80b50002) (w 0x93c11f84c7058a 0x9a42bb86370ba2 0x144c09085368127 0x28e0518014816b)) (q (w 0x8ba05cc6cb0545 0x9f4365845302e2 0x68c4a7417183aa 0x20d403e825f11f2) (w 0x9c4a741a38196 0x97c056824f8fca 0x2b609181170a92 0x2b412f88f9049d))) (q (q (w 0x74c1a940ad8346 0xfca08bc06b036a 0x253c08780290856 0x1f40db825f11f2) (w 0x48c0568117106a 0x78c11740ad8196 0x88c18641178196 0x1bd442a86cb022e)) (q (w 0x1d9c066411783ca 0x2cc063861f0002 0x31447c87e509d2 0x129421c80cb022e) (w 0xc6c07b808c819b 0x794423806d1086 0x172066c0cd0cc2 0x194220808d08aa)))) (q (q (q (w 0x1b418d81e5108e 0x10e406580cd11ea 0x1ad202ec0ad094a 0xc6c03281730cfa) (w 0x4542f285e300da 0x10e409180cb00ba 0xf1c05684a50876 0x1534473800080bb)) (q (w 0x484087850d0166 0x336065883511f2 0x22fc28c88b70381 0x29400086ed03c2) (w 0x33403c80150d62 0xc447c86f5006a 0x17440088350a2a 0x48405684a50872))) (q (q (w 0x41202ec3c70196 0x14f429f852f0d26 0x4401a81e1117e 0x1ac405286f50002) (w 0x1741e385210a72 0x2b621c88f90062 0x32e1ca869309dd 0x78418686931099)) (q (w 0x1adc2b786b30196 0x13a401a88770dea 0x4cc39a80010872 0x10ec47c890d09b2) (w 0x129401880ad094a 0x37c30584fe815b 0x4342978001006a 0x168403c8753018e))))))))) (q (q (q (q (q (q (q (q (w 0x82056c05d015a 0x97c087894f004e 0x8647c80ad00fa 0xd4056c90f0a19) (w 0x31e27e85190a36 0x156c2ae81a50069 0x10240e780c70236 0x86c112818d098a)) (q (w 0x20d40ef849f0412 0x51c3d040c78042 0x2f406188ed0002 0x1e3c39c855b0166) (w 0x32e41a85550b42 0x1e3c01a80ad0a31 0x32c08d85130a36 0x6340ff81fd039e))) (q (q (w 0x9e425281db0876 0x77c06386c104fa 0x2b60108835093e 0x11c3c8824d0015) (w 0x97c35288ed0092 0x10e4252807d0b42 0x2b401088350a2a 0x1a7c3b482bc8017)) (q (w 0x129403e86a5006a 0x2c08d85570872 0x2e0108835015a 0x10e4010c3530949) (w 0x168414f40478bca 0x2f412c40ad91f2 0x143c47c85a1002a 0xf7422d8034818f)))) (q (q (q (w 0x17406380428197 0x1ad2063c3c70016 0x3361de85a104b2 0x30405e88f90d69) (w 0x143c0638125019a 0x1741e3800b0086 0x31e1d180348183 0x37c000861f05a2)) (q (w 0xad408381af060e 0x10e4062891509d2 0x11041b880ad094a 0x93448840cd80da) (w 0x4ec1ef81810abe 0x5ec0438771000e 0x1c2421c84a504be 0x1740218047019a))) (q (q (w 0x3040368371078e 0x44406f80c6819b 0x1943db8247017a 0x5cc1e3805d0086) (w 0x4036830305a2 0x33418d87e30562 0xf0c01a40c78182 0x15bc09b830d1282)) (q (w 0x31c02a87750276 0x1f8c15282b10002 0x334032831b02e6 0x10c060806d06e2) (w 0x1d42021c3c700ba 0x5d40a5819b042a 0x101a032c1f108e6 0x4c40998065050e))))) (q (q (q (q (w 0x19635b8561006a 0x4c403281ad0e15 0x4c4143813302ce 0x31e18585fa80cb) (w 0x336252843b04ad 0x19601a806509b2 0x19603288a10261 0x16e2083c6cb0291)) (q (w 0x4c032411784d6 0x13d43ac823a8027 0x62402e805680cb 0x1aa425241218062) (w 0x43c364854c8263 0xf1c03d8834828f 0x23e403c80a280f7 0x1ec35880f1028e))) (q (q (w 0x114298407b8242 0x3c635882808147 0x23e40b087530ae1 0x23a090c07b0d62) (w 0x172c07e85510496 0x1ec09080310c66 0x3f60368346811f 0x3f401c82890975)) (q (w 0x157c25d4039811e 0x1e8201cc08f0072 0x1e2c2aa40fd8d1a 0xd2c21d80fd0226) (w 0x274024804101d2 0xe403d80a30062 0xddc160867081fb 0x3f607e86d88243)))) (q (q (q (w 0xac40a3c44b05c5 0x152c2ab8555062e 0x10e406380808293 0x1a3418b814682c3) (w 0x5840a481130a2a 0xd2c21c843b018e 0x78435e82ca818f 0xdf41bf82f1052e)) (q (w 0xc5c34e815d03e6 0x14540898556828f 0x146418885128293 0xf64172837f0d7a) (w 0xcea0aec2e307ae 0xd1c289871300be 0xddc1ea80230602 0x5760a3815d0112))) (q (q (w 0x8c1a384bd0aa9 0x1552044c08906ee 0xdfc35e855b0622 0xb8c1eb83d905ca) (w 0x57408981c30112 0x28c01881470292 0x3f401c808f00f6 0x1424089854a8113)) (q (w 0xe403d80a30112 0xd410386028113 0x23c14988b50da2 0x5dc0bc812a81fb) (w 0x202095c8ff0472 0x28c063808901fa 0xe601c808f00f6 0xe403dc8a10949)))))) (q (q (q (q (q (w 0x97c03a894e8113 0x23c0a38023042e 0x1d60448039094a 0x22403a86f3013d) (w 0xe60478039094a 0x66a03ac6f30949 0x155a044c75b0ada 0x3e2047c55d064a)) (q (w 0x5ac13a40a38872 0x1d4a063c22101aa 0x3cc39c40fd8186 0x6c041414984f2) (w 0x7f406c80d5070a 0x30c34f86cb04f2 0x6e01c821b027e 0x243404d825b018d))) (q (q (w 0x104061813d026e 0x1cda041c6a10d3e 0x20c12d814901e6 0x9f40c7869f0dc2) (w 0x20e35080c304f2 0x26e17e82fb05e9 0x4434f8197032a 0xd9400d80830442)) (q (w 0x1f1c37080bf007e 0x28416783bb0186 0x31e01c890d0d42 0x9ec0c981910135) (w 0xd9401f83bb018e 0x28405f82cf0f8e 0x1a8434f890d0022 0x1b8400d80830442)))) (q (q (q (w 0x202008c0390186 0x2a040c0c30dc2 0xd9c10382dd1102 0xeac1cf832b06c2) (w 0x3ac2b780810ae2 0x13bc35980df04f6 0xd400d8083044a 0x1a8434f80410022)) (q (w 0x15c2005c0390186 0x5ba040c2cf0926 0x204199829900da 0x117c02080c30ade) (w 0x1acc277800b047a 0x10404182250022 0xd401c86a10d3e 0x1afc0b4400b8036))) (q (q (w 0xe407e800a8023 0x141c08985488017 0x1b4287401b82be 0x454061810f0016) (w 0x20607880398016 0x2c0618243024d 0x43c0408039122a 0x5ac019408180da)) (q (w 0xa3a019c08b011a 0x242400582170d62 0x20400588010186 0x47c38f40398072) (w 0x176428486e1059e 0x2c1a5828b001e 0x6c0224081842e 0x3a40298120808b))))) (q (q (q (q (w 0x184c35a40538702 0xf6c1c0803700a6 0x85c00583b70d62 0xe0400d803680a7) (w 0x2c022401b8016 0x6e00d83d8806f 0x20400d805305c5 0x1a7c04280b08037)) (q (w 0x9416d83810d42 0x5409d8137023e 0x20410b800b0d6a 0x5600d88f90d62) (w 0x10407580a1059d 0xdc061869f0216 0x8aa00ac039002a 0xcbc06c802f0276))) (q (q (w 0x95441e833f01ae 0x1c9418f82170016 0xe041ec80c30702 0x6e43884a48017) (w 0xdf404f82e90065 0x12ec1ec8289042e 0xe418c800b00da 0x144019400b802a)) (q (w 0x1b941ec837d013e 0xc64030800f042e 0x2e01c80150016 0x5602f86050949) (w 0x1292012c3f70859 0x97c252402f83ae 0xde22f890a8067 0x1a9a01cc1cb0949)))) (q (q (q (w 0x7bc2e4404190a6 0x134407740458b96 0x5f41e182b90032 0x71c1894019830a) (w 0x136206804c80a3 0x16da029c8cb00ad 0x202fc5b9086e 0x180c16b40618366)) (q (w 0x172c2e384f68103 0x216097872a8107 0x117c12281a909f5 0x171a04dc3170117) (w 0x204fc3670046 0xd9c1b680a18046 0x8c15882e68163 0x30e21c8218817f))) (q (q (w 0x15a029c68b00a5 0x1a2c02b40c7928e 0x206040853e81ab 0x175a06bc3e30bd5) (w 0x15a06cc5c90c12 0x218401f40ef8ff6 0x3ce1c1886081e3 0x10601d80410b7d)) (q (w 0x21207ec12d0ba9 0xde43b540858266 0x44e1b883f10046 0x47e112887f04f1) (w 0x115c312845f0c45 0x14bc44e86248243 0x6840cd41278c46 0xa1c07d412d8476))))))) (q (q (q (q (q (q (w 0x154207dc28d0522 0x502097c633121e 0x2c0304133856e 0x187c191855680c3) (w 0xc6c03781e6826f 0x4f602f80568277 0x5c40dc80150251 0xc5c06781f307ae)) (q (w 0x59400340158616 0x6d40bd81310d96 0x1be0cc806f03a6 0x168447c890d0ae1) (w 0x97c001894e8253 0xee4053887a8263 0x230c19484050576 0x43c07587bf0052))) (q (q (w 0x97c03780030262 0x29e33086a500fa 0x4fe15784270f15 0x32420184291011) (w 0x1a940cc813f057a 0x1f4087876904be 0x1b2c49b82c28193 0x1da406488e1000e)) (q (w 0x1e352807d04be 0xac410b87a109d1 0x168447c84e88193 0x7dc33687670aae) (w 0x187c08b83ab0192 0x1431686530ba2 0x29c00384a50872 0x230c08740a7806a)))) (q (q (q (w 0x32603e813103aa 0x4fe47c86b109b1 0x18742e7866d0aa9 0x4fe10b813e8283) (w 0x16840a4c90d09b1 0x23e409f81f7063a 0xeac2e781f10282 0x193401a861d0c56)) (q (w 0x29c06484a50876 0x1da40ab80b8827f 0x21205cc07d03aa 0x21615887a10b2a) (w 0xe5c04c803d1109 0x39c48688430216 0xe9445188f90d66 0xf6312822903ee))) (q (q (w 0xa0c2c2846304cd 0x1ef40f684c51192 0x10fc01e88e1081a 0x7742b7403d810a) (w 0x7bc093409989de 0x243408587c50166 0x447c809901ce 0x188c132854e8133)) (q (w 0x7742ad40e78b92 0x39c04181f10cda 0xc32041c0010132 0x2324210809503a2) (w 0x1ef40f6815b098a 0xf204ac8e1081a 0xf604280010106 0x1dc2a881290a61))))) (q (q (q (q (w 0x185c3198631121e 0x404a803d0b96 0x4fc05c8035010a 0xf60c48057014e) (w 0x37c11881f10259 0x4059810d0612 0x16843a980790832 0x2e4252803d042e)) (q (w 0x15c053813f006a 0x11c4050403d8312 0x47c2a240838076 0xdbc40d88e10a4a) (w 0x16c42d980190dae 0x401a832d07e2 0x169401a803b0046 0xd200cc13d0b5e))) (q (q (w 0x6600c87f70106 0x32401a80cd0b6d 0x1492042c03d0032 0xdbc20681ed05de) (w 0x16fc1d581f70dae 0x400c85af0b62 0x21401e803b0046 0xb2413e4019806a)) (q (w 0x1d8201ec05103aa 0x2092008c0110286 0x1dc4277408580d6 0x11cc22d8120812b) (w 0x874436409983e2 0x1a0420684c5061a 0x754459827c8143 0x2560018094814f)))) (q (q (q (w 0x17d430186090be5 0x33600c87870612 0x14fa073c2a90225 0x1f6c390410b84e2) (w 0x4c417086a4821b 0xfc129892c8227 0x1d4c46181f900b6 0xc37981130536)) (q (w 0x146037813100a2 0xefa02dc1d30949 0xf5c2788101002a 0xc5c0a3869d1026) (w 0x23dc05284d8802b 0x78400a83bf00f2 0x204c1eb84f105be 0x1a7417c877d0762))) (q (q (w 0x561af8317028e 0x98a037c43b0139 0x296391831703da 0x243c29c80af011d) (w 0x237430f86530382 0x27421c85d10ca2 0x2fc0008007094a 0x6640ad408f806a)) (q (w 0x44e0c084a4815f 0x129208fc17f0949 0x554252412182b2 0x4b60da84a4824f) (w 0x129209ec1d50949 0x664330413f836e 0x1ae03584a48283 0x129203ec07d0949)))))) (q (q (q (q (q (w 0xfcc25241438392 0x5561ef84a4828f 0x12920abc6f10949 0x21ac25241598cd2) (w 0x5761e284a482b7 0x59a0afc89f0949 0x1dc425241618332 0x59e46684a482cb)) (q (w 0x12920b4c6e30949 0x1164252416b8e1a 0x5c62b484a482df 0x12920bcc80d0949) (w 0x128c252417b8da6 0x5fe38e84a482fb 0x12920c0c6db0949 0x244c25241858d4a))) (q (q (w 0x63e3b484a4831b 0x12920c9c4690949 0x1f4c252406380c6 0x68639d84a4832b) (w 0x12920b1c19902c5 0x202425241a3849a 0x21e04384a4834b 0x12920d4c7d50949)) (q (w 0xc25241ad84de 0x6be20184a48007 0x12920d9c94f0949 0x8b4252407180e2) (w 0x6de18984a4836b 0x1292026c04d0949 0x2b425240938126 0x2e605c84a4815b)))) (q (q (q (w 0x1c52008c1990021 0x4ec25241998332 0x29e05384a48277 0x129204ac0950949) (w 0x4c42524085810a 0x70e2c684a48263 0x129201ec03d0949 0x1c25240c98192)) (q (w 0x19603284a4800f 0x4a028c0510949 0x2007c009001e 0x133409f40138016) (w 0x4c408780270052 0x184066402980fa 0x43e014814100c3 0x96a039c0730985))) (q (q (w 0x234228819701ee 0xc6c0f288470d96 0xc82046c06d1086 0x43c064801308ee) (w 0x5242aa40c9819a 0x144c05a811b0b42 0x1cc04680c90c56 0x2d608780cd0016)) (q (w 0x214365818f05d5 0x16e043805b00d6 0x59448681a10d6d 0x2162e58105039e) (w 0x7042a880ad0a61 0x18cc22f8617121e 0x4c03080c10c62 0x2d402d8085006a))))) (q (q (q (q (w 0x6d4003405b819a 0x16e05a803500b6 0x250c060834d0fc9 0x4c005861f0c5a) (w 0x18421c8035019a 0x234060408580b6 0xaca064c5cb010f 0x21c31886330252)) (q (w 0x185a043c0cd0026 0x2340608631025e 0x18404280c9010e 0x13a2042c035019a) (w 0x14e42ab80e911b2 0x30402e866d1086 0x18b400281170ca6 0x18421c861f0ba2))) (q (q (w 0x33401a80850142 0x3e202dc05b016a 0xc400c40618fee 0xd200cc05b0b56) (w 0x232c2e88439000e 0x504028405b813a 0x23c00c40518032 0x155a042c09d00a2)) (q (w 0x194c30f80cf0cda 0x14401a80070872 0xd40f880850032 0x62028c09d00b6) (w 0x9200ac051002a 0xbc414b80590862 0xf5c34e874f0202 0xe62012c3171026)))) (q (q (q (w 0x44057802507ca 0xc5c05c81730686 0x14400a8019017e 0x4600c8051014a) (w 0x17e437e843b014d 0x5ec0834015801e 0x58407d813d02ae 0x180c2f9890f0a96)) (q (w 0xa1c004828d006a 0x58400340258c02 0x5401280350b32 0xa3400482870b8a) (w 0x16fa004c09d0022 0x169415083d50f4e 0x2400c80910a8a 0x4600485bd006a))) (q (q (w 0x17c2db81cd0b49 0x73200ac0350012 0x5401e80350876 0x4400485b70b4a) (w 0x1c04181aa802b 0x16fc01a80a10b72 0x242d280150022 0x260718134800f)) (q (w 0x80c072814f0125 0x3b4120806509ea 0x10dc002894d002e 0x50403e81f10426) (w 0x1992002c18900ae 0x9dc00f80010d3e 0xc03e80050c8e 0x15c0a0893d057e)))))))) (q (q (q (q (q (q (w 0x16109818900a6 0x24f409885a10485 0x62402540118282 0x5e038815e802b) (w 0x8409885a10955 0xdec48680168033 0x48c033819502ca 0x17942a080d6802f)) (q (w 0x7e0c480070b82 0x272002c035000a 0x31c002801f0022 0x10ec01040058312) (w 0x4600385e3013a 0x51c20e8425089d 0x1a4156802b024e 0x52c0a680b302d2))) (q (q (w 0x6e41288181025a 0x624003875702da 0x1ec0088213000a 0xb4c1fa401f80fa) (w 0x132447982a509da 0x6ec0de823f060a 0x1d5c0b6831b00da 0x8340a9843b0a36)) (q (w 0x175c2c186430c9a 0x173a012c2130312 0x7c01289290642 0x7e00880050312) (w 0x37c11981a70211 0x3c00d8314804b 0x4aa007c003002e 0x53405980bb004a)))) (q (q (q (w 0x5140de815309ea 0x168410040178426 0xc6c03683030eea 0x15c060843b023a) (w 0x3c09180670312 0x1c002801f0022 0x15c4486850e8023 0x962fa8165032a)) (q (w 0x1a418d802b0fc5 0xbc035817f025a 0x9425581150036 0x5c2fa85df0006) (w 0x189c3158633048a 0x4c00885cb0bbe 0x140c48007003e 0x5e48d86588023))) (q (q (w 0x5c3a580330129 0x17543188005001e 0xc8400380110bd2 0x160c480110c96) (w 0xaaa007c1410051 0x15a008c31700fa 0x44007c189001e 0x5600a8011800a)) (q (w 0x44003806f0bc5 0x6e0378010802f 0x6fc0f983270a25 0x9140a285f90372) (w 0x84c00d85cf0c9a 0x1400a8011002e 0x1400d864a800b 0x46108872c800b))))) (q (q (q (q (w 0x5fa00ac0df0221 0x4940b285050d72 0x172c2e087a301a6 0x24842824017800e) (w 0x7d42a383930232 0x7e21183028037 0xc3c16a817908a1 0x118c35640258862)) (q (w 0x14bc0c184890916 0xe40db402b852a 0x60c01580f08073 0x5ac18481e88057) (w 0x6ca01ec2e10df2 0xf40b48193017a 0x2dc022403d815a 0x172c0008527120e))) (q (q (w 0x2b440d855c808b 0x18cc312832d0216 0x152405682608097 0x246c056888a80a3) (w 0xfa029c5df0aa2 0x3cc08181b301ea 0x175a01fc07b02ba 0x218401e404b8096)) (q (w 0x172402283ab0306 0x4025807b0b96 0xac3a6403d807e 0x177448d82090422) (w 0x9c09f402b80f6 0x37c0ba816902b6 0x14412287210a16 0x14c0f8866d00fa)))) (q (q (q (w 0xf40f8802b0cda 0xe401f80010096 0x3c0038003004a 0x6742bc4027800a) (w 0x19340f882450a16 0x10ec2e785e30c56 0xd404e8007004e 0x64017813a804f)) (q (w 0x172421d82048033 0xbe2e585cf0bae 0xe6326843b01b9 0x91445880150e41) (w 0x8142ee840b06ba 0xbc01c800b00e6 0x62400780270032 0xb40544015800e))) (q (q (w 0x1543ba88f709b2 0x17e408e806709e2 0xc6c2d6806d0bc6 0x54060843b00ba) (w 0x3c002801900e6 0x56013800b000e 0x91439088370111 0x7c401c80150bbe)) (q (w 0x9c00c8189005e 0x5601a8007001e 0x1be200cc4191155 0x5ac3d98019007e) (w 0x1dcc18b8003019e 0x14185802501fe 0x6c2001c00f002a 0x173c2e085d70876)))))) (q (q (q (q (q (w 0x43200cc0070312 0x94400c80570876 0xc2c0c48007019e 0x1400780150006) (w 0xbdc3904003806a 0x10ac0b8400584a2 0xcc0d981c30242 0x5540d1818c801f)) (q (w 0x61400780490226 0x25c312400f8006 0x46428d40158102 0x67c06e40198aba) (w 0x96007821301a2 0x6242e0804701f1 0x10c3334027800e 0x174421c80fc805b))) (q (q (w 0x1fc230402f801e 0x10e43298039848a 0x624109802f01f2 0x1942013c027001e) (w 0x62401385d50146 0x2c41244027801e 0x1c00185e90bbe 0x152416b8528805f)) (q (w 0x117c2ee890f0382 0x2fc000803d8bd6 0xc2e085e9005e 0x175a017c027000e) (w 0x7ac2e5809f006e 0x188a01bc0070baa 0xfe01183670f02 0x11e267882d0fe5)))) (q (q (q (w 0x82c02382a70131 0x196401f80011236 0x942bf863f0c62 0xc0c483f1006e) (w 0x1a72012c00f005e 0x8d429384310202 0xc5c00085d700ee 0x9c0128003017e)) (q (w 0x1201bc02f0426 0x40458007002a 0xc01b80bf062e 0x16012802f004e) (w 0x19b429e82d70ab5 0x431186590022 0x142ea81f1017e 0x9c001802f004a))) (q (q (w 0x172c0218056800b 0x5440cd4025800e 0x10c2ef402f8176 0x10c01c8632806f) (w 0x9404e80370426 0xc002800f0312 0x10c3184025800e 0x1c001809d004a)) (q (w 0xd9c0c54025800a 0x17540f5869d0bae 0x9c01280070312 0x540368018806f) (w 0xe4009843f059a 0x56009803d0426 0x188c1b383a504fd 0x5418b869d07ae))))) (q (q (q (q (w 0x140098025006e 0x6640078007004e 0x1601a8003001e 0x142c47f81770011) (w 0x246c107820b005e 0x3e11b85d08013 0x1c2e080cb0bb9 0x18c1fe842c802b)) (q (w 0x44c0b782d90352 0x9601981b28033 0x10d400c8427034a 0x18ca013c0070006) (w 0x64012402f8216 0x9c0e18007086a 0x19bc2e540258006 0xde1f385dc804f))) (q (q (w 0x10b201cc0510bbd 0xff409f403d927e 0xe4122803d0852 0x6cc06280370cda) (w 0xbb400080190096 0x7c403e814701ce 0xa740028007004e 0xb540e181590526)) (q (w 0x143a00cc003004a 0x6401bc801015a 0x66012800702b2 0x22007c473001d) (w 0x2612281f108e6 0x407380790d1d 0x314329861f0012 0x10e42bb86370bca)))) (q (q (q (w 0xc003800f04da 0x30c2e8400f800a 0xb406e40138026 0xc003800f0026) (w 0x762009c019001f 0x1140c186a7044e 0x4c15b813303da 0x116a00cc003000a)) (q (w 0x9b421e84e1054e 0x1c00c804b0056 0xadc0f6843f07e2 0x4c00281330002) (w 0x1c02680370006 0x9600280130006 0xc32015c3ab04b9 0x60c3538227043e))) (q (w 0x9842ee402d856e 0x147c00440378bbe 0xdc008852f0a66 0x64000802d005e) (w 0xadc003813303da 0x9400180050026 0x13 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1753174),(1,1884215),(2,2031671),(3,193),(4,1008900882248949792),(5,1761313),(6,37783101264017565820608544),(7,1080987063589199919),(8,4243142985858865881113),(9,1080987067414896695),(10,124800408748087),(11,123149195001889),(13,9187491944389784584225),(14,15100772497),(15,130307363307662),(16,12885426222),(17,15503917271),(18,1008900882248949806),(19,1080987065535381536),(20,1884206),(21,5050916748228279694517825171841056),(22,9187564043224837619865),(24,442401),(25,1204270),(26,114),(29,14563565622),(32,616566985867664870056588132384),(33,1040437074488729633),(37,8264699854603430584366),(39,64878769872943),(40,475403735281978171848831385628),(47,131956831281206),(48,15435939899),(58,15101173806),(61,1597486),(62,1171502),(72,15100780598),(77,596755105625137632601035989024),(85,8117526762517462982796),(88,127001713975385),(95,127008694264002),(97,63229502611503),(101,1022367149031120951),(103,136904298741917),(106,16644882542),(108,53331683131424),(109,9187564045975429071021),(110,63229301055543),(115,136904701567118),(119,15435980910),(127,1121520016837673154),(143,11611234350),(153,136905372786903),(155,1080949679992561714),(156,35738154827808),(161,97318390079534),(170,11141210158),(175,7157994304219489812526),(177,1044962122311016495),(179,123708615303214),(182,35738154893344),(190,111612242542638),(192,11812552750),(194,1261614),(195,4612203982418153283610),(204,15503745071),(208,10537230382),(212,13288693806),(214,968379477296341038),(215,127005002620974),(238,4612231007314721300512),(246,1121528812729376962),(253,16711819465),(283,7919771695),(296,12886179901),(307,132505379938498),(313,7084252354570109804594),(322,136904701649111),(347,136905372786883),(355,1121520015294005401),(377,1121528813870391490),(383,9187564043225978699970),(509,15637995687),(592,1121528813870096557),(635,563003285842886688),(647,1008911880117420065),(822,562999985160208413),(836,16644751479),(840,136904768725208),(846,16175079640),(867,123154899664942),(1017,562985691509030944),(1024,1008911879848984609),(1035,1121528814205984976),(1149,132506721845393),(1163,797205857883873312),(1165,562985691509096480),(1188,1121528813870252205),(1189,1121528813869990061)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2360860 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (w 0x1b40b1801f102d 0xb440088fb0636 0x2c20682b703da 0x6602180dc8017) (w 0x4c012800b0011 0x260028003000e 0x142005c0070359 0x7c400580010cda)) (q (w 0x17042ef85eb0bba 0x50c0c0400b800e 0x4e004811f004e 0x14001807d01cd) (w 0x12c48b8180803f 0x2c009801f0002 0x2e0078009023e 0x252418480d90b95))) (q (q (w 0x2400180050016 0x1fcc06586248027 0x6e40008013002a 0x10cc4a5813301b6) (w 0x2400180050016 0xcc0d0815e8017 0x19b42a886c7035e 0x642fa86330c2e)) (q (w 0x1c08f801703e2 0x4e00580090006 0xbfc40080ab0a1d 0x7ec133831b0322) (w 0x3c4a4894b0942 0x1400380130332 0x2600580090006 0x82410882c70a4d)))) (q (q (q (w 0x5b400385c10b8a 0x17142e080cf04a2 0x2e0028009000e 0x17aa007c1670a35) (w 0x5f4007401384e6 0x194c09c81b9038a 0x14bc336851c801f 0x4448d8209058e)) (q (w 0x33c1288013001e 0x2c0f8807b00fa 0x241428001000e 0x1792007c003000a) (w 0x13c09b40118186 0x2c0f880cf0022 0x11cc003800f0332 0x1400482850002))) (q (q (w 0x33c00d400b8006 0x3e00385c50b82 0x1a42008c0110041 0xf540d4815507f6) (w 0x61406780ff01d6 0x4e03d80750066 0x742ab81190a29 0x66406e80cf0872)) (q (w 0x2c00780110026 0x241428001000e 0xbca005c003000a 0xc005800f856e) (w 0xe01a8009000a 0x16fc2d783ab0019 0x169c2d285b90b62 0x16ba002c003000e))))) (q (q (q (q (w 0x8c00085bf03ba 0xc2d885bd0076 0xc01880048013 0x169402f80608017) (w 0x3840c3400d8006 0x401a85af0b7e 0x16ac2d2800d017e 0xc00580910a8a)) (q (w 0x2c02080348017 0xc2d280070b4e 0x26c004400d8052 0x342de80350b7e) (w 0x1c2d3800b0052 0x16ba004c0030b4a 0x22005c5bf0056 0x352004c0030062))) (q (q (w 0x2400185b70876 0x16bc27b85be801b 0xc2de800d0162 0x16e2008c0030b62) (w 0x2401d82370d3a 0xc2dd80030022 0x4c23380348027 0x3405f8688802b)) (q (w 0x5430080130022 0x340018030801b 0x16dc21d80ee801b 0x4601a80090006) (w 0x1c2d3800d0016 0xc2d880030b4a 0x13c2dc4005800a 0x2400180070b4e)))) (q (w 0x44142800108e2 0x601a800d000a 0x34008800f0009 0x180310002) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1_H3_R1.H2 := by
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
  have Z88 := (m.sepC 2 (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z238 := (m.upC 4 1 [0, 12, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z447 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z539 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z595 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z600 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z645 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z646 := (m.upC 12 1 [13, 14, 4] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z771 := (m.lowC 14 1 [15, 12, 10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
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
  have Z802 := (m.lowC 15 0 [14, 11, 7, 31, 47] (by decide))
  have Z836 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z838 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z859 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z862 := (m.upC 16 1 [17, 20, 0] (by decide))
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
  have Z922 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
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
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1082 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1088 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1114 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1130 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1133 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1136 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1142 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1153 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1154 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1155 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1399 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1432 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1437 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1439 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1442 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1443 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1445 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1501 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1502 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1503 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1504 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1507 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1509 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1549 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1550 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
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
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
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
  have Z2057 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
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
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2513 := (m.lowC 48 0 [49, 52, 56, 32, 16] (by decide))
  have Z2538 := (m.lowC 48 1 [49, 50, 56, 32, 16] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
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
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2731 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2743 := (m.upC 52 1 [48, 60, 36] (by decide))
  have Z2744 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2746 := (m.upC 52 1 [60, 36, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2989 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z3007 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3019 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3023 := (m.upC 58 0 [59, 62, 50] (by decide))
  have Z3024 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3025 := (m.upC 58 0 [59, 62, 26] (by decide))
  have Z3029 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3030 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3031 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3036 := (m.upC 58 0 [62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3124 := (m.sepC 60 (by decide))
  have Z3161 := (m.upC 60 1 [62, 56, 52] (by decide))
  have Z3165 := (m.upC 60 1 [62, 52, 28] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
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
  have Z3318 := (m.conC 0 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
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
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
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
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3946 := (m.pairC 13 0 31 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
  have Z3950 := (m.pairC 13 0 42 0 (by decide))
  have Z3951 := (m.pairC 13 0 44 0 (by decide))
  have Z3952 := (m.pairC 13 0 47 0 (by decide))
  have Z3954 := (m.pairC 13 0 49 1 (by decide))
  have Z3955 := (m.pairC 13 0 50 0 (by decide))
  have Z3957 := (m.pairC 13 0 55 0 (by decide))
  have Z3958 := (m.pairC 13 0 56 0 (by decide))
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3988 := (m.pairC 16 1 31 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4004 := (m.pairC 16 1 49 1 (by decide))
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
  have Z4068 := (m.pairC 31 0 42 0 (by decide))
  have Z4069 := (m.pairC 31 0 44 0 (by decide))
  have Z4070 := (m.pairC 31 0 47 0 (by decide))
  have Z4072 := (m.pairC 31 0 49 1 (by decide))
  have Z4073 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 56 0 (by decide))
  have Z4077 := (m.pairC 31 0 59 0 (by decide))
  have Z4078 := (m.pairC 31 0 61 0 (by decide))
  have Z4081 := (m.pairC 32 0 42 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4083 := (m.pairC 32 0 44 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4096 := (m.pairC 32 1 55 0 (by decide))
  have Z4097 := (m.pairC 32 0 56 0 (by decide))
  have Z4098 := (m.pairC 32 1 56 0 (by decide))
  have Z4100 := (m.pairC 32 1 59 0 (by decide))
  have Z4102 := (m.pairC 32 1 61 0 (by decide))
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
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4138 := (m.pairC 47 0 56 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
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
  intro h79 h80 h91 h95 h103 h109 h111 h117 h123 h126 h128 h184
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u103 := posOk (f:=f) (i:=103) ((cell (p:=z) (x:=38) (s:=1) (by decide) (by decide)).mpr h103)
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u184 := posOk (f:=f) (i:=184) ((endpointIff z 55 (by decide)).mpr h184)
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u18 := Z883
  have u82 := Z884
  have u34 := Z1712
  have u98 := Z1713
  have u39 := (R u103 Z1958 103)
  have u53 := (R u117 Z2700 117)
  have u63 := Z3230
  have u127 := Z3231
  have u206 := (R u184 Z3826 184)
  have u208 := (R u184 Z3827 184)
  have u211 := (R u184 Z3829 184)
  have u212 := (R u211 Z3830 211)
  have u185 := (R Z3839 u212 212)
  have u188 := (R Z3862 u212 212)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3877 u212 212)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3884 u212 212)
  have u2 := Z3893
  have u66 := Z3894
  have u119 := (R u127 (R u117 (R u103 Z2846 103) 117) 127)
  have u125 := (R (R u127 (R (R (R (R Z3263 u95 95) u111 111) u119 119) u123 123) 127) u128 128)
  have u142 := (R Z3452 u207 207)
  have u151 := (R Z3536 u205 205)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3617 u212 212)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3761 u212 212)
  have u179 := (R Z3784 u205 205)
  have u61 := (R u125 Z3124 125)
  have u121 := (R u127 (R u125 (R u117 Z3161 117) 125) 127)
  have u93 := (R u127 (R u125 (R u117 Z3165 117) 125) 127)
  have good : Claims4 f s2360860 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z1363 u155 155),(R (R Z2642 u119 119) u123 123),Z4100⟩,⟨Z383,(R u34 (R u1 Z1666 1) 34),(R Z3096 u188 188),Z383⟩,⟨(R Z721 u80 80),(R (R u103 Z2006 103) u111 111),Z3900,(R Z721 u80 80)⟩,⟨(R u117 Z1065 117),Z2256,Z4014,(R u117 Z1065 117)⟩⟩,⟨⟨(R u65 Z125 65),Z1437,(R u125 (R u117 Z2731 117) 125),(R (R Z4130 u109 109) u121 121)⟩,⟨(R u65 Z450 65),(R u98 Z1742 98),(R u63 Z3242 63),(R u65 Z450 65)⟩,⟨Z795,Z2053,Z3921,Z795⟩,⟨Z1142,(R (R Z2300 u61 61) u173 173),Z4032,Z1142⟩⟩,⟨⟨(R u65 Z231 65),Z1502,Z2862,Z4150⟩,⟨(R u79 Z543 79),(R u98 Z1828 98),Z3317,(R u79 Z543 79)⟩,⟨(R u82 Z909 82),(R u98 Z2154 98),Z3942,(R u82 Z909 82)⟩,⟨Z1191,(R u63 Z2385 63),(R Z4050 u93 93),Z1191⟩⟩,⟨⟨(R u79 Z328 79),(R u63 Z1562 63),Z2989,(R u79 Z328 79)⟩,⟨Z628,(R u34 Z1918 34),Z3642,Z628⟩,⟨(R u18 Z981 18),(R (R Z2219 u111 111) u123 123),(R Z3984 u91 91),(R u18 Z981 18)⟩,⟨Z1226,(R Z2513 u53 53),Z4072,Z1226⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1394,Z2647,Z4116⟩,⟨(R Z400 u80 80),(R u98 (R u65 Z1692 65) 98),(R (R Z3120 u123 123) u128 128),(R Z400 u80 80)⟩,⟨(R (R (R u79 Z772 79) u80 80) u111 111),Z2011,Z3905,(R (R (R u79 Z772 79) u80 80) u111 111)⟩,⟨(R u18 Z1088 18),Z2261,(R Z4018 u93 93),(R u18 Z1088 18)⟩⟩,⟨⟨(R u65 Z129 65),(R Z1441 u91 91),(R u125 (R u117 Z2744 117) 125),Z4134⟩,⟨Z497,(R u103 Z1777 103),(R u63 Z3246 63),Z497⟩,⟨(R u18 (R u1 Z836 1) 18),Z2063,Z3925,(R u18 (R u1 Z836 1) 18)⟩,⟨Z1158,Z2331,(R Z4036 u91 91),Z1158⟩⟩,⟨⟨(R u65 Z238 65),Z1509,Z2901,(R Z4155 u121 121)⟩,⟨(R Z562 u91 91),(R u98 Z1838 98),Z3328,(R Z562 u91 91)⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z2161 98),Z3946,(R u82 (R Z916 u66 66) 82)⟩,⟨Z1211,(R Z2456 u176 176),(R (R Z4055 u93 93) u109 109),Z1211⟩⟩,⟨⟨(R u103 Z333 103),Z1606,(R u63 Z3023 63),(R u103 Z333 103)⟩,⟨(R u79 Z646 79),(R u98 Z1938 98),Z3765,(R u79 Z646 79)⟩,⟨(R u82 Z1007 82),Z2224,Z3995,(R u82 Z1007 82)⟩,⟨Z1231,(R u98 (R u82 Z2577 82) 98),Z4077,Z1231⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1400,Z2680,(R Z4121 u121 121)⟩,⟨(R Z405 u80 80),(R u98 Z1730 98),(R (R Z3199 u61 61) u190 190),(R Z405 u80 80)⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),(R u103 Z2041 103),Z3911,(R (R (R u79 Z776 79) u95 95) u111 111)⟩,⟨(R u82 Z1114 82),Z2267,Z4023,(R u82 Z1114 82)⟩⟩,⟨⟨(R Z190 u66 66),(R Z1445 u91 91),(R u117 Z2782 117),Z4139⟩,⟨(R Z510 u66 66),(R u103 Z1789 103),(R u63 Z3267 63),(R Z510 u66 66)⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2112 u109 109),Z3931,(R u82 (R u65 Z862 65) 82)⟩,⟨(R (R Z1177 u95 95) u119 119),Z2341,(R Z4041 u91 91),(R (R Z1177 u95 95) u119 119)⟩⟩,⟨⟨Z277,Z1516,(R (R Z2909 u119 119) u128 128),Z4163⟩,⟨Z600,Z1852,Z3495,Z600⟩,⟨Z934,(R Z2193 u171 171),Z3952,Z934⟩,⟨Z1215,Z2472,(R Z4061 u93 93),Z1215⟩⟩,⟨⟨(R u79 Z340 79),(R Z1630 u160 160),(R u63 Z3030 63),(R u79 Z340 79)⟩,⟨(R Z695 u142 142),(R u98 Z1948 98),Z3848,(R Z695 u142 142)⟩,⟨(R u82 Z1011 82),Z2233,Z4000,(R u82 Z1011 82)⟩,⟨Z1248,Z2594,(R Z4083 u109 109),Z1248⟩⟩⟩,⟨⟨⟨(R u1 Z103 1),Z1413,Z2695,(R Z4125 u109 109)⟩,⟨(R u65 Z434 65),(R u98 Z1736 98),(R u63 Z3234 63),(R u65 Z434 65)⟩,⟨Z791,(R u103 Z2046 103),Z3916,Z791⟩,⟨Z1129,Z2273,Z4027,Z1129⟩⟩,⟨⟨(R u1 Z212 1),(R (R Z1471 u61 61) u157 157),(R u63 Z2815 63),Z4146⟩,⟨Z528,(R u34 Z1800 34),(R u63 Z3271 63),Z528⟩,⟨(R u82 Z902 82),(R u98 Z2145 98),Z3936,(R u82 Z902 82)⟩,⟨Z1182,(R (R Z2376 u109 109) u126 126),(R Z4046 u91 91),Z1182⟩⟩,⟨⟨Z293,(R (R Z1550 u93 93) u126 126),(R (R Z2935 u61 61) u185 185),(R Z4167 u126 126)⟩,⟨(R Z614 u80 80),(R u117 (R u103 Z1894 103) 117),Z3613,(R Z614 u80 80)⟩,⟨Z962,Z2205,(R Z3958 u121 121),Z962⟩,⟨Z1222,(R (R (R Z2486 u80 80) u111 111) u128 128),Z4066,Z1222⟩⟩,⟨⟨(R u103 (R u79 Z344 79) 103),(R (R (R Z1655 u80 80) u95 95) u128 128),Z3071,(R u103 (R u79 Z344 79) 103)⟩,⟨Z716,(R u103 Z1988 103),Z3868,Z716⟩,⟨Z1037,Z2252,Z4010,Z1037⟩,⟨(R u82 Z1328 82),Z2624,Z4092,(R u82 Z1328 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z1364 u155 155),(R Z2643 u119 119),(R Z4102 u126 126)⟩,⟨Z385,(R u34 (R u1 Z1668 1) 34),Z3112,Z385⟩,⟨(R Z723 u80 80),(R (R (R u103 Z2008 103) u111 111) u119 119),(R Z3901 u91 91),(R Z723 u80 80)⟩,⟨(R Z1070 u93 93),Z2257,(R Z4015 u126 126),(R Z1070 u93 93)⟩⟩,⟨⟨(R u65 Z126 65),Z1438,(R u117 Z2732 117),(R Z4131 u109 109)⟩,⟨Z489,(R u98 (R Z1745 u66 66) 98),(R u63 Z3243 63),Z489⟩,⟨Z796,Z2054,Z3922,Z796⟩,⟨(R Z1153 u151 151),(R (R Z2302 u61 61) u173 173),(R Z4033 u126 126),(R Z1153 u151 151)⟩⟩,⟨⟨(R u65 Z232 65),Z1503,Z2869,(R Z4151 u126 126)⟩,⟨(R u79 Z545 79),(R u98 Z1829 98),Z3318,(R u79 Z545 79)⟩,⟨(R u82 Z910 82),(R u98 Z2157 98),Z3943,(R u82 Z910 82)⟩,⟨Z1192,(R u63 Z2388 63),(R Z4051 u93 93),Z1192⟩⟩,⟨⟨Z329,(R u63 Z1566 63),Z3007,Z329⟩,⟨Z637,(R u98 Z1932 98),Z3661,Z637⟩,⟨(R u82 Z997 82),(R (R Z2221 u111 111) u123 123),(R Z3986 u93 93),(R u82 Z997 82)⟩,⟨Z1227,(R Z2538 u121 121),Z4073,Z1227⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z1395,Z2652,Z4117⟩,⟨(R Z401 u80 80),(R u98 (R u65 Z1694 65) 98),(R (R Z3122 u123 123) u128 128),(R Z401 u80 80)⟩,⟨(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111),Z2031,Z3907,(R (R (R (R u79 Z773 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1103 82),Z2262,Z4019,(R u82 Z1103 82)⟩⟩,⟨⟨(R u65 Z130 65),(R Z1442 u91 91),(R u125 (R u117 Z2746 117) 125),Z4135⟩,⟨Z498,(R u103 Z1778 103),(R (R u63 (R Z3247 u61 61) 63) u191 191),Z498⟩,⟨(R u18 (R u1 Z838 1) 18),Z2064,Z3927,(R u18 (R u1 Z838 1) 18)⟩,⟨Z1161,Z2332,(R Z4037 u91 91),Z1161⟩⟩,⟨⟨(R u65 Z239 65),Z1510,Z2904,Z4156⟩,⟨Z565,(R u98 Z1839 98),Z3473,Z565⟩,⟨Z917,Z2170,Z3948,Z917⟩,⟨Z1212,(R Z2458 u176 176),(R Z4056 u93 93),Z1212⟩⟩,⟨⟨(R u79 Z334 79),Z1620,(R u63 Z3024 63),(R u79 Z334 79)⟩,⟨(R (R Z669 u93 93) u109 109),(R u98 Z1942 98),Z3767,(R (R Z669 u93 93) u109 109)⟩,⟨(R u82 Z1008 82),Z2228,Z3996,(R u82 Z1008 82)⟩,⟨Z1234,(R u98 (R u82 Z2583 82) 98),(R Z4078 u126 126),Z1234⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1401,Z2682,Z4122⟩,⟨Z406,(R u98 Z1731 98),(R (R Z3200 u61 61) u190 190),Z406⟩,⟨Z788,(R u103 Z2042 103),Z3912,Z788⟩,⟨(R u82 Z1115 82),Z2268,(R Z4024 u109 109),(R u82 Z1115 82)⟩⟩,⟨⟨(R Z191 u66 66),Z1464,(R u117 Z2783 117),(R Z4140 u126 126)⟩,⟨Z512,(R u103 Z1790 103),(R u63 Z3268 63),Z512⟩,⟨(R u82 (R u65 Z866 65) 82),(R (R Z2115 u109 109) u121 121),Z3932,(R u82 (R u65 Z866 65) 82)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2345,(R Z4042 u91 91),(R (R Z1179 u95 95) u119 119)⟩⟩,⟨⟨Z282,Z1538,(R (R Z2910 u119 119) u128 128),(R Z4164 u126 126)⟩,⟨Z611,(R (R Z1875 u39 39) u53 53),Z3496,Z611⟩,⟨Z935,(R Z2195 u171 171),Z3954,Z935⟩,⟨Z1216,(R (R Z2482 u111 111) u128 128),(R (R Z4062 u93 93) u121 121),Z1216⟩⟩,⟨⟨(R u103 (R u79 Z341 79) 103),(R Z1631 u160 160),(R u63 Z3031 63),(R u103 (R u79 Z341 79) 103)⟩,⟨Z703,(R u98 Z1949 98),Z3849,Z703⟩,⟨(R u82 Z1012 82),Z2236,Z4004,(R u82 Z1012 82)⟩,⟨Z1288,(R Z2619 u179 179),(R Z4084 u109 109),Z1288⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z1432,Z2696,(R Z4126 u109 109)⟩,⟨(R u65 Z437 65),(R u98 Z1737 98),(R u63 Z3235 63),(R u65 Z437 65)⟩,⟨Z792,(R u103 Z2047 103),(R Z3917 u126 126),Z792⟩,⟨Z1130,Z2274,Z4028,Z1130⟩⟩,⟨⟨(R u65 Z221 65),(R (R Z1473 u61 61) u157 157),(R u63 Z2824 63),(R Z4147 u121 121)⟩,⟨Z532,(R u34 Z1810 34),(R u63 Z3272 63),Z532⟩,⟨(R u82 Z903 82),(R u98 Z2148 98),(R Z3937 u121 121),(R u82 Z903 82)⟩,⟨Z1184,(R (R Z2378 u109 109) u126 126),(R (R Z4047 u91 91) u121 121),Z1184⟩⟩,⟨⟨(R Z296 u66 66),(R (R Z1551 u93 93) u126 126),(R (R Z2938 u61 61) u185 185),(R Z296 u66 66)⟩,⟨(R Z616 u80 80),Z1905,Z3632,(R Z616 u80 80)⟩,⟨(R Z964 u91 91),Z2211,Z3959,(R Z964 u91 91)⟩,⟨Z1223,(R (R Z2487 u80 80) u128 128),Z4068,Z1223⟩⟩,⟨⟨(R u103 Z345 103),(R (R (R Z1656 u80 80) u95 95) u128 128),(R Z3092 u188 188),(R u103 Z345 103)⟩,⟨(R Z718 u80 80),(R u103 Z1991 103),Z3895,(R Z718 u80 80)⟩,⟨(R Z1046 u53 53),Z2253,(R Z4011 u121 121),(R Z1046 u53 53)⟩,⟨(R u82 Z1329 82),Z2630,Z4096,(R u82 Z1329 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z1366 u155 155),(R (R Z2645 u119 119) u123 123),(R Z4114 u109 109)⟩,⟨Z386,(R u34 (R u1 Z1669 1) 34),(R (R Z3118 u123 123) u128 128),Z386⟩,⟨(R u79 Z761 79),(R (R (R u103 Z2009 103) u111 111) u119 119),(R Z3902 u93 93),(R u79 Z761 79)⟩,⟨(R u18 Z1082 18),Z2258,(R Z4016 u126 126),(R u18 Z1082 18)⟩⟩,⟨⟨(R u65 Z127 65),Z1439,(R u117 Z2736 117),(R (R Z4132 u109 109) u126 126)⟩,⟨Z491,Z1746,(R u63 Z3244 63),Z491⟩,⟨Z797,Z2055,(R Z3923 u91 91),Z797⟩,⟨(R Z1154 u151 151),Z2329,(R (R Z4034 u91 91) u93 93),(R Z1154 u151 151)⟩⟩,⟨⟨(R u65 Z233 65),Z1504,Z2875,(R Z4152 u126 126)⟩,⟨(R u79 Z551 79),(R u98 Z1836 98),Z3325,(R u79 Z551 79)⟩,⟨(R u82 Z912 82),(R u98 Z2158 98),(R Z3944 u91 91),(R u82 Z912 82)⟩,⟨Z1202,(R u63 Z2394 63),(R Z4052 u93 93),Z1202⟩⟩,⟨⟨(R u103 Z330 103),(R u63 Z1568 63),(R (R Z3016 u121 121) u126 126),(R u103 Z330 103)⟩,⟨Z638,(R u98 Z1936 98),Z3670,Z638⟩,⟨(R u82 Z998 82),(R (R Z2222 u111 111) u123 123),Z3988,(R u82 Z998 82)⟩,⟨Z1228,(R u34 (R u18 Z2551 18) 34),Z4075,Z1228⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z1398,Z2678,Z4118⟩,⟨(R Z403 u80 80),(R u98 (R u65 Z1695 65) 98),(R Z3123 u128 128),(R Z403 u80 80)⟩,⟨(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111),(R u103 Z2039 103),(R Z3908 u109 109),(R (R (R (R u79 Z774 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1107 82),Z2265,Z4020,(R u82 Z1107 82)⟩⟩,⟨⟨Z172,(R Z1443 u91 91),(R (R u117 Z2749 117) u119 119),Z4137⟩,⟨Z504,(R u103 Z1779 103),(R u63 Z3265 63),Z504⟩,⟨(R u18 (R u1 Z840 1) 18),Z2076,Z3929,(R u18 (R u1 Z840 1) 18)⟩,⟨Z1167,Z2333,(R Z4039 u91 91),Z1167⟩⟩,⟨⟨Z262,Z1513,(R (R Z2906 u119 119) u128 128),(R Z4157 u126 126)⟩,⟨Z595,(R u98 Z1840 98),Z3488,Z595⟩,⟨Z922,Z2183,Z3950,Z922⟩,⟨Z1213,(R Z2459 u176 176),(R Z4058 u93 93),Z1213⟩⟩,⟨⟨(R u103 (R u79 Z335 79) 103),(R Z1628 u160 160),(R u63 Z3025 63),(R u103 (R u79 Z335 79) 103)⟩,⟨Z674,(R u98 Z1943 98),Z3774,Z674⟩,⟨(R u82 Z1009 82),Z2229,(R Z3997 u109 109),(R u82 Z1009 82)⟩,⟨Z1236,(R u98 (R u82 Z2586 82) 98),Z4081,Z1236⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u66 66),Z1403,Z2690,(R Z4123 u126 126)⟩,⟨(R u1 Z417 1),(R u98 Z1732 98),(R (R Z3201 u61 61) u190 190),(R u1 Z417 1)⟩,⟨Z789,(R u103 Z2043 103),Z3914,Z789⟩,⟨(R u82 Z1119 82),Z2269,Z4025,(R u82 Z1119 82)⟩⟩,⟨⟨Z194,(R (R Z1469 u61 61) u157 157),(R Z2805 u126 126),Z4142⟩,⟨Z515,(R u103 Z1791 103),(R u63 Z3269 63),Z515⟩,⟨(R u18 (R Z900 u2 2) 18),(R (R Z2116 u109 109) u121 121),Z3933,(R u18 (R Z900 u2 2) 18)⟩,⟨(R (R Z1180 u95 95) u119 119),Z2368,(R Z4043 u91 91),(R (R Z1180 u95 95) u119 119)⟩⟩,⟨⟨Z287,Z1540,(R Z2911 u128 128),(R Z4165 u121 121)⟩,⟨(R Z612 u80 80),(R u117 (R u103 Z1881 103) 117),Z3521,(R Z612 u80 80)⟩,⟨Z949,(R Z2196 u171 171),Z3955,Z949⟩,⟨Z1217,(R (R (R Z2484 u80 80) u111 111) u128 128),(R Z4063 u93 93),Z1217⟩⟩,⟨⟨(R u103 Z342 103),(R (R Z1653 u80 80) u95 95),(R u63 Z3036 63),(R u103 Z342 103)⟩,⟨Z704,Z1955,Z3854,Z704⟩,⟨Z1023,Z2242,Z4006,Z1023⟩,⟨(R u18 Z1302 18),(R Z2620 u179 179),Z4086,(R u18 Z1302 18)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z1433,Z2697,(R Z4127 u109 109)⟩,⟨(R u65 Z443 65),(R u98 Z1739 98),(R u63 Z3236 63),(R u65 Z443 65)⟩,⟨Z793,Z2051,Z3918,Z793⟩,⟨Z1133,(R (R Z2297 u61 61) u173 173),Z4030,Z1133⟩⟩,⟨⟨(R u65 Z225 65),Z1500,(R (R Z2829 u39 39) u53 53),(R Z4148 u121 121)⟩,⟨(R u79 Z539 79),(R u98 Z1826 98),(R u63 Z3273 63),(R u79 Z539 79)⟩,⟨(R u82 Z906 82),(R u98 Z2151 98),Z3938,(R u82 Z906 82)⟩,⟨Z1187,(R (R Z2379 u109 109) u126 126),(R Z4048 u91 91),Z1187⟩⟩,⟨⟨(R Z298 u66 66),(R u63 Z1557 63),Z2965,(R Z298 u66 66)⟩,⟨(R Z617 u80 80),(R u34 Z1911 34),Z3639,(R Z617 u80 80)⟩,⟨(R Z967 u91 91),(R (R Z2217 u111 111) u123 123),(R Z3960 u126 126),(R Z967 u91 91)⟩,⟨Z1224,Z2488,(R Z4069 u109 109),Z1224⟩⟩,⟨⟨(R u103 (R u79 Z346 79) 103),(R (R (R Z1657 u80 80) u95 95) u128 128),(R Z3093 u188 188),(R u103 (R u79 Z346 79) 103)⟩,⟨(R Z719 u80 80),(R u103 Z1997 103),Z3896,(R Z719 u80 80)⟩,⟨Z1052,Z2254,(R Z4012 u121 121),Z1052⟩,⟨(R u82 Z1331 82),Z2636,(R Z4097 u121 121),(R u82 Z1331 82)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z1367 u155 155),(R (R Z2646 u119 119) u123 123),Z4115⟩,⟨Z398,(R u98 (R u65 Z1689 65) 98),(R (R Z3119 u123 123) u128 128),Z398⟩,⟨(R (R (R u79 Z771 79) u80 80) u95 95),(R (R (R u103 Z2010 103) u111 111) u119 119),Z3903,(R (R (R u79 Z771 79) u80 80) u95 95)⟩,⟨(R u18 Z1083 18),Z2259,(R Z4017 u91 91),(R u18 Z1083 18)⟩⟩,⟨⟨(R u65 Z128 65),Z1440,(R u125 (R u117 Z2743 117) 125),Z4133⟩,⟨Z492,(R Z1769 u39 39),(R u63 Z3245 63),Z492⟩,⟨(R Z802 u15 15),Z2057,(R Z3924 u93 93),(R Z802 u15 15)⟩,⟨(R Z1155 u151 151),Z2330,(R Z4035 u91 91),(R Z1155 u151 151)⟩⟩,⟨⟨(R u65 Z237 65),Z1507,Z2898,Z4154⟩,⟨(R u79 Z556 79),(R u98 Z1837 98),Z3327,(R u79 Z556 79)⟩,⟨(R u82 Z914 82),(R u98 Z2160 98),(R Z3945 u93 93),(R u82 Z914 82)⟩,⟨Z1210,Z2435,(R Z4054 u93 93),Z1210⟩⟩,⟨⟨(R u79 Z331 79),(R u63 Z1571 63),(R u63 Z3019 63),(R u79 Z331 79)⟩,⟨(R u79 Z645 79),(R u98 Z1937 98),Z3756,(R u79 Z645 79)⟩,⟨(R u82 Z1000 82),Z2223,Z3992,(R u82 Z1000 82)⟩,⟨Z1229,(R u34 (R u18 Z2561 18) 34),(R Z4076 u121 121),Z1229⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z1399,Z2679,Z4120⟩,⟨(R Z404 u80 80),(R u34 (R Z1729 u2 2) 34),(R (R Z3198 u61 61) u190 190),(R Z404 u80 80)⟩,⟨(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111),(R u103 Z2040 103),Z3909,(R (R (R (R u79 Z775 79) u80 80) u95 95) u111 111)⟩,⟨(R u82 Z1113 82),Z2266,Z4021,(R u82 Z1113 82)⟩⟩,⟨⟨Z184,(R Z1444 u91 91),Z2753,(R Z4138 u121 121)⟩,⟨(R Z509 u66 66),Z1780,(R u63 Z3266 63),(R Z509 u66 66)⟩,⟨(R u82 (R u65 Z859 65) 82),Z2094,(R Z3930 u109 109),(R u82 (R u65 Z859 65) 82)⟩,⟨(R Z1176 u95 95),Z2339,(R (R Z4040 u91 91) u109 109),(R Z1176 u95 95)⟩⟩,⟨⟨Z275,Z1515,(R (R Z2907 u119 119) u128 128),(R Z4162 u121 121)⟩,⟨Z599,(R u98 Z1841 98),Z3491,Z599⟩,⟨Z926,(R Z2191 u171 171),(R Z3951 u109 109),Z926⟩,⟨Z1214,(R Z2460 u176 176),(R Z4059 u93 93),Z1214⟩⟩,⟨⟨(R u103 Z336 103),(R Z1629 u160 160),(R u63 Z3029 63),(R u103 Z336 103)⟩,⟨(R Z694 u142 142),(R u98 Z1944 98),Z3820,(R Z694 u142 142)⟩,⟨(R u82 Z1010 82),Z2230,(R Z3998 u109 109),(R u82 Z1010 82)⟩,⟨Z1247,(R u98 (R u82 Z2587 82) 98),Z4082,Z1247⟩⟩⟩,⟨⟨⟨Z88,Z1404,Z2691,(R Z4124 u109 109)⟩,⟨(R u1 Z424 1),(R u98 Z1735 98),(R u63 Z3233 63),(R u1 Z424 1)⟩,⟨Z790,(R u103 Z2045 103),(R Z3915 u121 121),Z790⟩,⟨(R u82 Z1120 82),Z2272,Z4026,(R u82 Z1120 82)⟩⟩,⟨⟨(R u1 Z200 1),(R (R Z1470 u61 61) u157 157),(R u63 Z2811 63),Z4145⟩,⟨Z522,Z1796,(R u63 Z3270 63),Z522⟩,⟨(R u82 Z901 82),(R u34 Z2132 34),Z3934,(R u82 Z901 82)⟩,⟨(R (R Z1181 u95 95) u119 119),Z2370,(R Z4044 u91 91),(R (R Z1181 u95 95) u119 119)⟩⟩,⟨⟨Z289,(R (R Z1549 u93 93) u126 126),(R (R Z2934 u61 61) u185 185),(R (R Z4166 u121 121) u126 126)⟩,⟨(R Z613 u80 80),(R u103 Z1882 103),Z3525,(R Z613 u80 80)⟩,⟨Z950,Z2200,Z3957,Z950⟩,⟨Z1218,(R (R (R Z2485 u80 80) u111 111) u128 128),(R (R Z4064 u93 93) u126 126),Z1218⟩⟩,⟨⟨(R u79 Z343 79),(R (R Z1654 u95 95) u128 128),(R u63 Z3037 63),(R u79 Z343 79)⟩,⟨Z705,(R u103 Z1985 103),Z3866,Z705⟩,⟨Z1025,Z2250,Z4009,Z1025⟩,⟨(R u82 Z1325 82),Z2623,Z4090,(R u82 Z1325 82)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z1436,Z2699,(R Z4129 u109 109)⟩,⟨(R u65 Z447 65),(R u98 Z1740 98),(R u63 Z3241 63),(R u65 Z447 65)⟩,⟨Z794,Z2052,Z3920,Z794⟩,⟨Z1136,(R (R Z2299 u61 61) u173 173),(R Z4031 u121 121),Z1136⟩⟩,⟨⟨(R u65 Z227 65),Z1501,Z2859,Z4149⟩,⟨Z542,(R u98 Z1827 98),(R u63 Z3274 63),Z542⟩,⟨(R u82 Z907 82),(R u98 Z2152 98),(R Z3939 u126 126),(R u82 Z907 82)⟩,⟨Z1190,(R (R Z2380 u109 109) u126 126),(R (R Z4049 u91 91) u126 126),Z1190⟩⟩,⟨⟨Z300,(R u63 Z1560 63),Z2966,Z300⟩,⟨Z618,(R u34 Z1917 34),Z3641,Z618⟩,⟨(R Z969 u91 91),(R Z2218 u111 111),Z3982,(R Z969 u91 91)⟩,⟨Z1225,(R Z2511 u53 53),Z4070,Z1225⟩⟩,⟨⟨Z353,(R u34 (R u1 Z1663 1) 34),(R Z3094 u188 188),Z353⟩,⟨(R Z720 u80 80),(R (R (R u103 Z2005 103) u111 111) u119 119),Z3899,(R Z720 u80 80)⟩,⟨(R u117 Z1053 117),Z2255,Z4013,(R u117 Z1053 117)⟩,⟨(R u82 Z1332 82),(R (R Z2641 u119 119) u123 123),(R Z4098 u121 121),(R u82 Z1332 82)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
