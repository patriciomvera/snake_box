import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1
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
private def s2574537 : Store4 := (node (node (node (node (node (node (lf 9518817198302440800262) (lf 16242032754) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 1466419) (lf 12617996333166656897094) (lf 3326245)) (node (lf 96216999387275) (lf 136901614297269) (lf 139103053766813) (lf 3375473)) (node (lf 84122774184073) (lf 1859779) (lf 13282196222757368004680) (lf 128653061865496)) (node (lf 123705863905425) (lf 14832771277) (lf 139104933028053) (lf 16644333688))) (node (node (node (lf 4765048839) (lf 138553095848026) (lf 4765048839) (lf 4765048839)) (lf 133602945163411) (lf 66526426882073) (lf 3277117)) (node (lf 3422740499) (lf 103916399648939) (lf 6376087639) (lf 3375485)) (node (lf 50029859659795) (lf 118211393167559) (lf 8389501035) (lf 10469810204)) (node (lf 1417385) (lf 123709085573321) (lf 16712106216) (lf 16644423800))) (node (node (node (lf 110511187370119) (lf 128658296356966) (lf 110511187370119) (lf 110511187370119)) (lf 16443154611) (lf 121510733439131) (lf 3424585)) (node (lf 99516071190675) (lf 4094074909) (lf 123709823778976) (lf 1179683)) (node (lf 1286173) (lf 15638012103) (lf 7315726417) (lf 14630469662)) (node (lf 127005875364007) (lf 102158438020455122562727954) (lf 778303) (lf 117660227125306))) (node (node (lf 10403045515) (lf 101717107859607) (lf 68725987057749) (lf 3375457)) (node (lf 47830836371463) (lf 516127) (lf 2007269) (lf 16912613500)) (node (lf 86441664369572614550798350) (lf 120410416439435) (lf 2007157) (lf 1597603)) (node (lf 102815948431499) (lf 6241820755) (lf 3162383) (lf 15436636262)))) (node (node (node (node (lf 1597575) (lf 123159664394326) (lf 1597575) (lf 1597575)) (lf 32439284424723) (lf 14430126278) (lf 3244331)) (node (lf 113811198713999) (lf 136901614280857) (lf 123709890863261) (lf 3391859)) (node (lf 720660063086346376) (lf 1745091) (lf 1117020816129425608) (lf 10469228572)) (node (lf 319523) (lf 14832738445) (lf 9150688575524852891828) (lf 12483674170))) (node (node (node (lf 10134610055) (lf 136354475212896) (lf 10134610055) (lf 10134610055)) (lf 8929061900174174208146) (lf 66526963769369) (lf 3473729)) (node (lf 5570453523) (lf 846779546229620890) (lf 53332555800657) (lf 3473789)) (node (lf 85232590831888008332066826) (lf 118211393151111) (lf 139104127639757) (lf 133051376877596)) (node (lf 1876141) (lf 123709085524113) (lf 2072701) (lf 13825916982))) (node (node (node (lf 900812294115631238) (lf 133056611369066) (lf 900812294115631238) (lf 900812294115631238)) (lf 12685058197) (lf 990912328639266970) (lf 3293523)) (node (lf 954862087250813074) (lf 103916399665309) (lf 106994141370980030466244642) (lf 12483428410)) (node (lf 121508719730843) (lf 15638012041) (lf 202317388120144) (lf 15435874334)) (node (lf 12416524455) (lf 133605361361107) (lf 3227907) (lf 126456320278586))) (node (node (lf 13624369291) (lf 101167352135830) (lf 68725987057693) (lf 3309923)) (node (lf 100615582834835) (lf 4094107681) (lf 1612345848116297766) (lf 10939990040)) (node (lf 18144022470681) (lf 8634004080183119200394) (lf 68727329415253) (lf 14630469667)) (node (lf 129205167022219) (lf 5973385237) (lf 3277083) (lf 16241942642)))) (node (node (node (node (lf 1335443) (lf 128657222615126) (lf 1335443) (lf 1335443)) (lf 92487031301390908245950482) (lf 14430027926) (lf 3277107)) (node (lf 114908697043081) (lf 1531963) (lf 9298167940976811344076) (lf 3309941)) (node (lf 828750302635262088) (lf 1745101) (lf 1630362445917470794) (lf 100066027552796)) (node (lf 1368227) (lf 13893198023) (lf 66528306077785) (lf 14362722390))) (node (node (node (lf 13355901063) (lf 15704342629) (lf 13355901063) (lf 13355901063)) (lf 7852171315) (lf 51133398278171) (lf 3195205)) (node (lf 10403111059) (lf 846779546229620890) (lf 12986944728738600517664) (lf 3408255)) (node (lf 120407060603019) (lf 1646665) (lf 1067481769849749676) (lf 1335326)) (node (lf 56628540137479) (lf 63227757764691) (lf 1711436585662906428) (lf 12214640694))) (node (node (node (lf 2885804043) (lf 138554706460786) (lf 2885804043) (lf 2885804043)) (lf 31339772796967) (lf 1810525) (lf 3359067)) (node (lf 17044108140551) (lf 139100906021021) (lf 8929278099347788546210) (lf 14362476630)) (node (lf 6936696433977169445004) (lf 58829979607051) (lf 1666395641519816754) (lf 16912449566)) (node (lf 15637749897) (lf 133605092909203) (lf 3326211) (lf 1687619))) (node (node (lf 95117487743115) (lf 1515577) (lf 123709890978005) (lf 3457383)) (node (lf 118209782161559) (lf 1597507) (lf 15638257863) (lf 13087473688)) (node (lf 53328528793625) (lf 6241755211) (lf 112434528969722038816768052) (lf 1876131)) (node (lf 15906218155) (lf 14295916693) (lf 3408159) (lf 16913031292)))) (node (node (node (node (lf 1543626759) (lf 126458467762266) (lf 1543626759) (lf 1543626759)) (lf 102816485367955) (lf 53332287348809) (lf 3522871)) (node (lf 936836693155233932) (lf 11584834534455804051498) (lf 9298154428528259072156) (lf 3424633)) (node (lf 50029725442067) (lf 56630687899719) (lf 130307900137643) (lf 13825703964)) (node (lf 160535408967714) (lf 6510223433) (lf 1693419988130267192) (lf 1876142))) (node (node (node (lf 84122371432583) (lf 16643981413) (lf 84122371432583) (lf 84122371432583)) (lf 7852236853) (lf 12765570287955625000986) (lf 3342661)) (node (lf 14161240211) (lf 4094124061) (lf 123709823778976) (lf 3539327)) (node (lf 837755303000948874) (lf 5973352521) (lf 1892559) (lf 548894)) (node (lf 96218610196615) (lf 63227757748243) (lf 139104597409980) (lf 136351656640566))) (node (node (lf 5033517067) (lf 11437260579666835849238) (lf 53332555816989) (lf 3244381)) (node (lf 30238650327059) (lf 1135011022429913260) (lf 958565) (lf 1876112)) (node (lf 8117414155484147122316) (lf 113813212455051) (lf 134156727894226) (lf 12215148598)) (node (lf 1342104577679573002) (lf 8929188018558074372242) (lf 3514795) (lf 15033983072))) (node (node (lf 112710479126669) (lf 3825639449) (lf 139103053766869) (lf 3441003)) (node (lf 963853893275631750) (lf 811075) (lf 8121032807) (lf 123155503644696)) (node (lf 6509830169) (lf 7315628109) (lf 136905641320661) (lf 15704809578)) (node (lf 1062952877763674252) (lf 1761367) (lf 3195173) (lf 1687653))))) (node (node (node (node (node (lf 1138823) (lf 16644685944) (lf 1138823) (lf 1138823)) (lf 32439284441139) (lf 12617996333166656897046) (lf 3162407)) (node (lf 113809185431691) (lf 101717107875993) (lf 139103322218709) (lf 3457393)) (node (lf 101715094462613) (lf 630857) (lf 136904835915977) (lf 133051108442136)) (node (lf 88521156264080) (lf 15906513101) (lf 139104933028021) (lf 16912449571))) (node (node (node (lf 9597689991) (lf 15033213024) (lf 9597689991) (lf 9597689991)) (lf 133603213598867) (lf 66526963769429) (lf 3350935)) (node (lf 5570224147) (lf 103916399648923) (lf 6376087583) (lf 3391869)) (node (lf 32437673615371) (lf 113812943986823) (lf 7315742797) (lf 15369207836)) (node (lf 1482921) (lf 114912858284177) (lf 136905574121656) (lf 16912859260))) (node (node (node (lf 110512261111943) (lf 133056342933606) (lf 110512261111943) (lf 110512261111943)) (lf 12685090997) (lf 121510733373595) (lf 3162443)) (node (lf 117108257235091) (lf 8389107765) (lf 1859683) (lf 1335440)) (node (lf 85837127663781805736280084) (lf 13490512009) (lf 893033) (lf 15033171998)) (node (lf 127005875298439) (lf 120410953392339) (lf 25636356158) (lf 119859250413626))) (node (node (lf 11476787339) (lf 100617327796375) (lf 53332555767837) (lf 3440993)) (node (lf 47832447049751) (lf 4228341791) (lf 57731273482279) (lf 85772107743256)) (node (lf 86441664369572614550765582) (lf 129207314768011) (lf 68727597867123) (lf 1687587)) (node (lf 129205167038635) (lf 7852433491) (lf 3244303) (lf 15704342595)))) (node (node (node (node (lf 1204363) (lf 14362124374) (lf 1204363) (lf 1204363)) (lf 63225878470707) (lf 118211594469526) (lf 3309867)) (node (lf 113811198697611) (lf 136901614182553) (lf 139103322218653) (lf 3424627)) (node (lf 828750302635278484) (lf 1679561) (lf 1049465172316979368) (lf 10469269532)) (node (lf 352291) (lf 114912858300615) (lf 9298262528114529304756) (lf 1425475))) (node (node (node (lf 11208351879) (lf 138553498501216) (lf 11208351879) (lf 11208351879)) (lf 1482805) (lf 103972048106303450790821912) (lf 3522881)) (node (lf 10403094675) (lf 103366643826858) (lf 53332555800609) (lf 3539325)) (node (lf 102814874558611) (lf 127008023044231) (lf 139104127639725) (lf 136349911810076)) (node (lf 1876149) (lf 941365585509941392) (lf 68727329366109) (lf 117659958689846))) (node (node (node (lf 900812294652502150) (lf 136355146301546) (lf 900812294652502150) (lf 900812294652502150)) (lf 16443220149) (lf 120960977617050) (lf 3424599)) (node (lf 954862087519248530) (lf 139100906021045) (lf 133606435250403) (lf 1179715)) (node (lf 121508719763613) (lf 1044949476249747592) (lf 1990771) (lf 15704342558)) (node (lf 15637749927) (lf 120410819158163) (lf 3260675) (lf 128655343566906))) (node (node (lf 13624500363) (lf 828762948696850582) (lf 105180088500219139439820828) (lf 3342691)) (node (lf 118207768879251) (lf 499745) (lf 1612345848116068390) (lf 11678187544)) (node (lf 2214846493) (lf 8634058123378647646346) (lf 68727329415221) (lf 15033172003)) (node (lf 6862972516324592599178) (lf 7852499029) (lf 3490077) (lf 16643981379)))) (node (node (node (node (lf 1597587) (lf 138552827412566) (lf 1597587) (lf 1597587)) (lf 92487031319405306755432466) (lf 118211594469526) (lf 3309875)) (node (lf 720655664502898824) (lf 33539064487979) (lf 8265136760400524181660) (lf 3342709)) (node (lf 1269787) (lf 1876181) (lf 1630362445917470762) (lf 102265050841116)) (node (lf 1400995) (lf 936862535504150670) (lf 66528305946681) (lf 14631157850))) (node (node (node (lf 13356032135) (lf 15705350250) (lf 13356032135) (lf 13356032135)) (lf 4094107701) (lf 51133398212635) (lf 3227973)) (node (lf 12013723795) (lf 102816283967642) (lf 12986944728738600452128) (lf 3441023)) (node (lf 120409073885339) (lf 5436416071) (lf 1925351) (lf 1425438)) (node (lf 1324087979878400006) (lf 63228026200147) (lf 1711436585126035516) (lf 15369420854))) (node (node (node (lf 5033287691) (lf 138555109113976) (lf 5033287691) (lf 5033287691)) (lf 31339772796951) (lf 53332555817045) (lf 3391835)) (node (lf 30238650343447) (lf 139100905971869) (lf 827491) (lf 14630912090)) (node (lf 8117288054694580748428) (lf 12175256454401242972170) (lf 1666395641519685682) (lf 1425443)) (node (lf 1044936279962468488) (lf 133605361344659) (lf 3350935) (lf 1687747))) (node (node (lf 95118293049483) (lf 3825655861) (lf 123709890977997) (lf 3342697)) (node (lf 118209782145171) (lf 581699) (lf 15504007335) (lf 13825671192)) (node (lf 6509830175) (lf 6241787981) (lf 112434676543674628493180980) (lf 15435874339)) (node (lf 12684992653) (lf 16443482325) (lf 3490079) (lf 14362984534)))) (node (node (node (node (lf 2617368583) (lf 128657491050586) (lf 2617368583) (lf 2617368583)) (lf 133603213615283) (lf 66526963769431) (lf 3211577)) (node (lf 936836693155233928) (lf 11584834534455804051482) (lf 9298167940976408625308) (lf 3449251)) (node (lf 50029725442059) (lf 56629748359175) (lf 15772442795) (lf 117658213859356)) (node (lf 1384611) (lf 1513262256791060552) (lf 1693419988130136120) (lf 15436464230))) (node (node (node (lf 92918464454791) (lf 16644874360) (lf 92918464454791) (lf 92918464454791)) (lf 12416622771) (lf 12765570287955624935450) (lf 3162439)) (node (lf 14161436819) (lf 8389107771) (lf 15101296800) (lf 10201727000)) (node (lf 981870491076804746) (lf 7047159881) (lf 1892527) (lf 1597470)) (node (lf 100616656707719) (lf 63228026183699) (lf 139104597278908) (lf 138550679928886))) (node (node (lf 10403029131) (lf 11437260579116744491030) (lf 68725718605909) (lf 3277149)) (node (lf 47830836371475) (lf 1135011022027194524) (lf 1876195) (lf 15436218470)) (node (lf 18144022454295) (lf 129207314784459) (lf 134156727894194) (lf 12482723875)) (node (lf 1342130965958639626) (lf 8929206032956583854226) (lf 3547567) (lf 1597541))) (node (node (lf 918828892453707914) (lf 8120639541) (lf 121510733455517) (lf 3457387)) (node (lf 963870386017198226) (lf 1630403) (lf 7047274569) (lf 10201374744)) (node (lf 88521223381137) (lf 14027432139) (lf 136905641320629) (lf 16241279011)) (node (lf 11745452199) (lf 48934106587207) (lf 3227941) (lf 1876174))))) (node (node (node (node (node (lf 1204359) (lf 16913121404) (lf 1204359) (lf 1204359)) (lf 63225610018867) (lf 12617996333166656798742) (lf 3211559)) (node (lf 96216999387271) (lf 136901614297257) (lf 123709890928797) (lf 3482023)) (node (lf 101715631349911) (lf 11953940565911115726914) (lf 136904835915945) (lf 136349643374616)) (node (lf 123156108116120) (lf 14027432077) (lf 139104664330421) (lf 16912769148))) (node (node (node (lf 10134560903) (lf 126458870415456) (lf 10134560903) (lf 10134560903)) (lf 6863008549520194945170) (lf 66526426865689) (lf 3375425)) (node (lf 3422773267) (lf 103916399583387) (lf 6376054815) (lf 3416479)) (node (lf 50029859659787) (lf 127008023060679) (lf 8389501005) (lf 126454307012636)) (node (lf 1876137) (lf 123709085573265) (lf 16712106168) (lf 102266795671606))) (node (node (node (lf 92919001391241) (lf 136354877866086) (lf 92919001391241) (lf 92919001391241)) (lf 12416622741) (lf 120410684874907) (lf 3244369)) (node (lf 99516339658901) (lf 8389107741) (lf 63229100089443) (lf 1425552)) (node (lf 85837127663781805736280076) (lf 15638077641) (lf 893009) (lf 827422)) (node (lf 8486285992611741450374) (lf 133605092925651) (lf 3162371) (lf 123157785346106))) (node (node (lf 13624270987) (lf 828762948696850582) (lf 68725987057741) (lf 3490145)) (node (lf 47832446984199) (lf 4228309023) (lf 56631493189671) (lf 10200793112)) (node (lf 86441664369572064459407374) (lf 8634058124478226456770) (lf 66528306159701) (lf 1687715)) (node (lf 102816082649227) (lf 6241853525) (lf 3326223) (lf 15705071722)))) (node (node (node (node (lf 1335435) (lf 15369683030) (lf 1335435) (lf 1335435)) (lf 63225610002451) (lf 14430126230) (lf 3326251)) (node (lf 927837190414786698) (lf 833265998702641304) (lf 139103053717661) (lf 3178869)) (node (lf 828746454143238280) (lf 1745097) (lf 1925227) (lf 10940022812)) (node (lf 417827) (lf 14027448523) (lf 9298276040562678857908) (lf 1597614))) (node (node (node (lf 13355835527) (lf 15435874405) (lf 13355835527) (lf 13355835527)) (lf 3825639475) (lf 1794139) (lf 3547567)) (node (lf 12013707411) (lf 103366643826842) (lf 53332287299617) (lf 3359103)) (node (lf 120407060603027) (lf 8486466157489772093634) (lf 139104127393965) (lf 138548935098396)) (node (lf 1026919682631073954) (lf 1728595) (lf 1711436585663037532) (lf 119858981978166))) (node (node (node (lf 1138699) (lf 138554169589866) (lf 1138699) (lf 1138699)) (lf 16443154581) (lf 120960977551514) (lf 3490135)) (node (lf 1237015) (lf 103916399599773) (lf 8634112179769926238370) (lf 1597584)) (node (lf 121506572181645) (lf 1663051) (lf 64329148424243) (lf 16241279006)) (node (lf 12416524425) (lf 133605361377491) (lf 3285391) (lf 136351925076026))) (node (node (lf 7453250302387237781643) (lf 101167352037526) (lf 105181121517887267174711324) (lf 3359079)) (node (lf 100615582834823) (lf 466977) (lf 1612345298024710182) (lf 100065759117336)) (node (lf 53328528793629) (lf 1679437) (lf 68727597867093) (lf 15033720928)) (node (lf 8633859947400709554314) (lf 14832804051) (lf 3522845) (lf 16644595832)))) (node (node (node (node (lf 873787397950750854) (lf 123159932829786) (lf 873787397950750854) (lf 873787397950750854)) (lf 102816619602099) (lf 53332287348821) (lf 3326259)) (node (lf 7674566190327676371080) (lf 33539064487963) (lf 9298167940976811344028) (lf 3252619)) (node (lf 32437673631771) (lf 1026937276964864194) (lf 1630362445917274154) (lf 10469531676)) (node (lf 1466531) (lf 1712209) (lf 66527500640313) (lf 15033811040))) (node (node (node (lf 7305658333200028598407) (lf 16241279077) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 3825639445) (lf 50033349713947) (lf 3260741)) (node (lf 14161207443) (lf 1548349) (lf 12986944728738332016672) (lf 3473791)) (node (lf 120409073868947) (lf 5973286983) (lf 1925327) (lf 12214255646)) (node (lf 1324114368157466630) (lf 63228026216531) (lf 139104664395965) (lf 126456051843126))) (node (node (lf 2885902347) (lf 11437260579666835947558) (lf 53332555817037) (lf 3490139)) (node (lf 47830836387863) (lf 139100905906333) (lf 860261) (lf 15033565280)) (node (lf 8117414157133615939732) (lf 12175328511995280900106) (lf 1666395090623021106) (lf 1425571)) (node (lf 1400875) (lf 8929206034056162730178) (lf 3449251) (lf 14362894422))) (node (node (lf 112710479093899) (lf 3825655833) (lf 139103322218715) (lf 3359083)) (node (lf 118209782145159) (lf 614467) (lf 1044962122311188646) (lf 117657945423896)) (node (lf 2214830105) (lf 7315529805) (lf 112434676557187076642734132) (lf 15436374118)) (node (lf 15906349229) (lf 14832803989) (lf 3522847) (lf 14631419994)))) (node (node (node (node (lf 4764852231) (lf 133055537627226) (lf 4764852231) (lf 4764852231)) (lf 102816619585683) (lf 53332287348761) (lf 3391803)) (node (lf 936836693155217544) (lf 11584834534455803985946) (lf 6510338139) (lf 3187075)) (node (lf 50031738724379) (lf 56630687883271) (lf 1062978719843958954) (lf 119857237147676)) (node (lf 1417379) (lf 123709085573325) (lf 1693419987324829752) (lf 15704899690))) (node (node (node (lf 110510650499207) (lf 16912449637) (lf 110510650499207) (lf 110510650499207)) (lf 12685058227) (lf 12765570287405265141786) (lf 3211591)) (node (lf 7748434236364146507923) (lf 68723570860085) (lf 123709823778976) (lf 10470162460)) (node (lf 981886983818403986) (lf 99135754527527676485877768) (lf 1695919) (lf 1687582)) (node (lf 127005875314855) (lf 102157552558725185994768402) (lf 139104060407996) (lf 13087752250))) (node (node (lf 11476770955) (lf 101717107957927) (lf 68725718605901) (lf 3342685)) (node (lf 47832446984211) (lf 516155) (lf 1908965) (lf 15704653930)) (node (lf 17044242358287) (lf 120410282221707) (lf 134156727763122) (lf 1597475)) (node (lf 102816082665643) (lf 1744981) (lf 3383707) (lf 1876163))) (node (node (lf 1171471) (lf 8120639513) (lf 139103053766861) (lf 3244397)) (node (lf 963870386017198214) (lf 1663171) (lf 66527500755017) (lf 15369175064)) (node (lf 123705863938201) (lf 14832738507) (lf 139104664576213) (lf 16241680498)) (node (lf 11745452175) (lf 48934106587159) (lf 3260709) (lf 15436726374))))) (node (node (node (node (node (lf 1335431) (lf 119861129461846) (lf 1335431) (lf 1335431)) (lf 63225878454323) (lf 12617996332616565440534) (lf 3162411)) (node (lf 113809185431687) (lf 136901614297241) (lf 139103322218701) (lf 3359091)) (node (lf 6789122479188201341064) (lf 1646787) (lf 136904835670185) (lf 138548666662936)) (node (lf 1335331) (lf 15906611405) (lf 9298276040563618513076) (lf 12215238710))) (node (node (node (lf 13355786375) (lf 128657893703776) (lf 13355786375) (lf 13355786375)) (lf 8929043885775664726162) (lf 66526963769417) (lf 3440961)) (node (lf 5570256915) (lf 102816351084699) (lf 1843297) (lf 3441021)) (node (lf 50031738740763) (lf 118210990497927) (lf 13429788191944845590604) (lf 128653330300956)) (node (lf 1482925) (lf 123709085556881) (lf 16712007864) (lf 13087719478))) (node (node (node (lf 110511187435657) (lf 138553901154406) (lf 110511187435657) (lf 110511187435657)) (lf 16443187381) (lf 120960977617098) (lf 3162451)) (node (lf 117108525703317) (lf 11658900734477227950108) (lf 106993846205060452603936802) (lf 12214992950)) (node (lf 103914386186389) (lf 14027399305) (lf 860241) (lf 1875998)) (node (lf 8486322021408760414342) (lf 118211795902611) (lf 3187075) (lf 12483076154))) (node (node (lf 11476885643) (lf 101167352135846) (lf 53332555702301) (lf 3514795)) (node (lf 84023517546404981246148614) (lf 499769) (lf 1612345848116297798) (lf 10200834072)) (node (lf 1318945) (lf 8043708269824413548682) (lf 66528306159669) (lf 14362632278)) (node (lf 129205167055019) (lf 7852466261) (lf 3162391) (lf 16241279043)))) (node (node (node (node (lf 1597579) (lf 126458199326806) (lf 1597579) (lf 1597579)) (lf 63225878437907) (lf 118211594469526) (lf 3162419)) (node (lf 927837190414786694) (lf 1116994424494424216) (lf 139103053652125) (lf 3228021)) (node (lf 828750302635278472) (lf 1876169) (lf 59930565173323) (lf 11678220316)) (node (lf 811043) (lf 14027448519) (lf 2039929) (lf 1687726))) (node (node (node (lf 11208417415) (lf 15436914790) (lf 11208417415) (lf 11208417415)) (lf 4094074931) (lf 51133398278219) (lf 3178821)) (node (lf 14161191059) (lf 103366643761306) (lf 12986944728738600517712) (lf 3383707)) (node (lf 102814874558603) (lf 8486430125394151096454) (lf 1135037413930598604) (lf 286750)) (node (lf 1368103) (lf 50033618231379) (lf 1711436585663037500) (lf 123157516910646))) (node (node (node (lf 1812062219) (lf 136355683172466) (lf 1812062219) (lf 1812062219)) (lf 1499191) (lf 120410617757850) (lf 3211609)) (node (lf 17044108140563) (lf 139100906021037) (lf 8929260084949279064226) (lf 1687696)) (node (lf 121508719730837) (lf 58829979623499) (lf 1666395641519816786) (lf 16643981342)) (node (lf 15637881001) (lf 120410953375891) (lf 3293443) (lf 138550948364346))) (node (node (lf 86321394720907) (lf 100617260679318) (lf 105181121531399715324264476) (lf 3424615)) (node (lf 118207768879239) (lf 1441185969646010400) (lf 128108608643271) (lf 102264782405656)) (node (lf 2214846489) (lf 5436448843) (lf 68727597867061) (lf 1335397)) (node (lf 12684992683) (lf 16443416787) (lf 3359007) (lf 16912449603)))) (node (node (node (node (lf 1105927) (lf 14630559834) (lf 1105927) (lf 1105927)) (lf 133602945179827) (lf 66526426882133) (lf 3424567)) (node (lf 936828446616682632) (lf 32439015923739) (lf 9298167940976811278492) (lf 3375481)) (node (lf 50029859676187) (lf 1630279) (lf 1630361895557480490) (lf 13087506460)) (node (lf 1859747) (lf 6510223437) (lf 1693419988130267224) (lf 1425509))) (node (node (node (lf 145137145552902) (lf 16242221170) (lf 145137145552902) (lf 145137145552902)) (lf 7852204085) (lf 12765570287955625001034) (lf 3293509)) (node (lf 12013756563) (lf 4094124085) (lf 15101296848) (lf 3506559)) (node (lf 120409073868939) (lf 7047028807) (lf 1925295) (lf 12482723870)) (node (lf 100617059377319) (lf 50033618214931) (lf 139104597410012) (lf 128655075131446))) (node (node (lf 5033385995) (lf 11437260579666835947542) (lf 68725987057755) (lf 3178845)) (node (lf 47832447000599) (lf 851282596235411612) (lf 893029) (lf 1179749)) (node (lf 8117414157133615939724) (lf 120410416455883) (lf 134706483585203) (lf 12214255651)) (node (lf 58827831861259) (lf 8043744303020015894674) (lf 3482023) (lf 14631329882))) (node (node (lf 95118293082253) (lf 8120639543) (lf 123709890977949) (lf 3391851)) (node (lf 819738705199775878) (lf 680003) (lf 1908841) (lf 119856968712216)) (node (lf 6509830173) (lf 5436448781) (lf 139104933028083) (lf 15704342563)) (node (lf 15906218125) (lf 16443416725) (lf 3178789) (lf 15034073184)))) (node (node (node (node (lf 2617434119) (lf 136354072559706) (lf 2617434119) (lf 2617434119)) (lf 133603213631667) (lf 66526426882121) (lf 3522875)) (node (lf 1204243) (lf 11584834533905444192282) (lf 6510338079) (lf 3219847)) (node (lf 32437673615379) (lf 12027664485213765386246) (lf 1941613) (lf 123155772080156)) (node (lf 1482915) (lf 114912858316945) (lf 136905641238713) (lf 16241770610))) (node (node (node (lf 92919001325703) (lf 16913309820) (lf 92919001325703) (lf 92919001325703)) (lf 12148170901) (lf 121510733439179) (lf 3342663)) (node (lf 86321931657363) (lf 68723570860061) (lf 15101198496) (lf 1179678)) (node (lf 981886983818403978) (lf 14027399367) (lf 128658297176238) (lf 14362001438)) (node (lf 100617059360903) (lf 102158438002440724053245970) (lf 1139544861982818492) (lf 13825949754))) (node (node (lf 13624254603) (lf 101717107957911) (lf 68725718605853) (lf 3318163)) (node (lf 30238650327047) (lf 516151) (lf 1941733) (lf 16644178040)) (node (lf 86441664369572614550798358) (lf 129207314800843) (lf 133605831098546) (lf 1335363)) (node (lf 96218878664843) (lf 5973385299) (lf 3178761) (lf 15435874371))) (node (node (lf 148435076464646) (lf 11511308765289750364184) (lf 121510733389981) (lf 3285391)) (node (lf 1253401) (lf 1728707) (lf 8121032777) (lf 126454038577176)) (node (lf 123705863938193) (lf 15906480331) (lf 139104664576181) (lf 16643981347)) (node (lf 96218677297294) (lf 48934106488855) (lf 3309861) (lf 15705161834))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x139a42ac3cd0811 0x13a242bc2f305f2 0x19b242cc189031e 0x1abc2f7466d8d5e) (w 0x1bfa42dc6250bdf 0x49c0af485d8852 0x12740b9885f85c2 0x218640f874f0f9a)) (q (w 0x2092315c5db0c55 0xab242ec84510ba 0x1a6c34c48638226 0x1664433c62710cb) (w 0x21ae09387c490d3 0x198a436c2df0f0d 0x165a331c6990d36 0x49c3e4469989f2))) (q (q (w 0x1adc2e1486f9032 0x21c62f985d90d6f 0x1ab42e1487382c6 0x1a5c43bc5dd10eb) (w 0x198435786ac90f3 0x21f625a887b8b86 0x19c243fc8790b35 0x220627686718bae)) (q (w 0x111a441c8790d31 0x9c4134488586be 0x22261e68446910f 0x222e35686af0d01) (w 0xe7e1cf83a30629 0x21d62ee82dd10e9 0x19f22fac5db0be9 0xc1429386330d2a)))) (q (q (q (w 0x19f610f82aa8a4f 0x1ae2446c1730e91 0x1c72447c5c30bb6 0x9a2448c2ef0572) (w 0x3bc2084893819a 0x225e0938160912b 0x1e2244cc1730da9 0x88c00a489b85ba)) (q (w 0x1a74307489d832a 0x183e0cc82110bee 0x163244fc27704a9 0xcfc20848a1848e) (w 0x218e15a88629147 0x16e2452c23b0449 0x18ca453c1ef03e2 0x15dc2ae48a98d2a))) (q (q (w 0x22b616882ac9157 0x1d9e3ea87670029 0x41a2eec5dd0d41 0x199c33241078506) (w 0x17562ea86168ccb 0x187230bc6af0ca1 0x185c35046518d4a 0x1e143f88014915f)) (q (w 0x1db43ec80148f0b 0xc142e986388edb 0xe8418a48b18c02 0x1acc2e148b388e6) (w 0x223e4478618916b 0x22de24384830629 0x22e623e83570899 0x137c27082d70b71))))) (q (q (q (q (w 0x4f245dc1a90356 0xc5209ec13f0016 0x12943f9413f873a 0x4c09c48bd8e7a) (w 0x1dc400a48bf801e 0xbf417f84468ee3 0x219e433859a9183 0x230e26f84e10b6d)) (q (w 0x52325c69b0c95 0xc523acc7a70eb2 0x106c3dc48c588fa 0x1a8a463c7af0f56) (w 0x17642f948c98d4a 0x1ebc13b88288bb3 0x186c34f85f88be7 0x1734308461b8332))) (q (q (w 0xc122e6c5fd0426 0x13842dc46118c5e 0x174c30048cb89be 0x8d431c85d38332) (w 0xb7c39a4235860a 0x23362bb85a48c03 0x1032467c4e10ab5 0x65413748d1879e)) (q (w 0xbfc20948d38322 0x15dc2ad48d585f6 0x2366352865291af 0x32a46dc5770b41) (w 0x53e12483f5029e 0x92639984a50f21 0x206246ec361088d 0x1cb246fc843076a)))) (q (q (q (w 0x1c92470c2bb0572 0x1e8a471c7c90572 0x1cca472c70f058a 0x13e427548e785c2) (w 0x20e430d827e91d3 0x1d543c6801484ff 0x235446980148c37 0x1f4c3b2801491a7)) (q (w 0x23ae262874a8ecb 0x131441348ed8e9a 0x23c611f80ca91df 0x23ce26d84e10ab1) (w 0x71247ac3c70819 0x45439241c58322 0x168a47bc7c90e92 0x1a0a47cc4dd09c2))) (q (q (w 0x106c3d045d78bae 0x1abc33a46838f22 0x1a2a47dc6970ceb 0x18c049468b8d36) (w 0x1abc343405d80ba 0x23f629085b280c7 0x1a1a47fc0630d01 0x73c1a545dd8bba)) (q (w 0x8ec12182ac8d0f 0x240e34e85c49203 0x24160cc80010bee 0x1a22483c5630e9d) (w 0x9dc42546898d4a 0x241e48387509213 0x17162e385c50001 0x1c122e3c5630aa5)))))) (q (q (q (q (q (w 0x16b2485c27504ee 0x1484288490d8a42 0x176e2ed861e921f 0x200a30fc5630b61) (w 0x136c267491184ee 0x13e42ce44cf832e 0x1fdc24f873c9227 0x245e2b085b6922b)) (q (w 0x24662b082b50b75 0x111c462c4791189 0x4d41e7844e9237 0x1ccc24f8794923b) (w 0x153c28f8916923f 0x248619088c4922f 0xa6a33dc6850cf5 0x1a9433b46858416))) (q (q (w 0x248e1f783d88cef 0x113a492c3f30b79 0x191a493c2fd05fe 0x24a631786478d3a) (w 0x18bc321c69d0c85 0x20121a9c30506a6 0x11c4459492b8ac6 0x24b625d84bf1167)) (q (w 0x113a497c3210821 0x1a6c3374931879a 0x24d623983149267 0xc52209c3290825) (w 0x12dc208837b067e 0x24e6100826e926f 0x16842d382470b15 0x24d623889349277)))) (q (q (q (w 0x14421c5c38b0811 0x8ec1464917922e 0x16940e7850a927b 0xe8409f493f8b42) (w 0x9a40e481c4827f 0x524a1c26f1283 0x18ba374c6f10dd2 0x18be18280011206)) (q (w 0x240e29d85370999 0x82610182091209 0x24162da824b0b19 0x251620683ed0975) (w 0x24ea0cdc19b0029 0x156a4a3c5a109c2 0x87c13749498986 0x12fc1c084ba9297))) (q (q (w 0x253e10f82b2929b 0x1e4a458c8b10331 0x16824a8c7910942 0x136c26649538a0e) (w 0x12541888496899b 0x125e1e6840c892b 0x255623e835b0899 0x112c4abc3f30ab1)) (q (w 0x11d42dd49598792 0x16840e785a492b7 0x25762dd87a2839f 0x112a2e6c5cd0331) (w 0x4e24afc44f06fa 0x57a4b0c0b70546 0x157a4b1c4a501aa 0x1a942f84965843e))))) (q (q (q (q (w 0x25a62b1887e92cf 0x1ac24b5c87b0961 0x1a41b4496d91b2 0xbba4b7c44b088e) (w 0x155c2c44971858a 0x219c17749738482 0x12ec0bf83aa90cf 0x25d6188830d096e)) (q (w 0xa5e28b82970aa9 0x19124b3c9670ca5 0xe6e1cd83051152 0xebe1db83af0c5d) (w 0x1916120824b0555 0x22a6171811502bd 0x27404c80230095 0xec410288b08047))) (q (q (w 0x25de47385c28097 0x22c22ffc5ff0331 0x16cc1f389798472 0x156a4bdc6a10b5a) (w 0x21b444d897d843e 0x13ec1cc854892ff 0x260e0b987329303 0x57a447c88f04ad)) (q (w 0x604362498590e2 0x244e34b8912930f 0x95a4c4c4f909cd 0x2636138898b85be) (w 0x1b24c7c1770e1d 0x7a44a7499180de 0x1a6c33789889327 0x1baa337c5c30d66)))) (q (q (q (w 0x21c442f46b382e2 0x265635885c290e3 0x1c3a4cbc46912d5 0x11643d1899985a2) (w 0x115c4ae899b88ae 0x2676352899492bb 0x26862d6899f8d46 0x1ac24aec45112b9)) (q (w 0xc124d1c6a30d4a 0xe9436246398c72 0x269e3cc893e934b 0x16ca326c6670c99) (w 0x1e3a4d1c5c31346 0x176c35c49a98a6a 0x25da4d5c5c3053e 0x1a8e35186a50d62))) (q (q (w 0x1c3a30cc62d0c31 0xe542a44977857e 0x26be08b8732935b 0x26c620480310819) (w 0xa6a4d9c17912d5 0x1ad42e149b5857e 0x26de01d80968d6b 0x10224dcc2ab0f11)) (q (w 0x1cca4ddc9b1065e 0x49c39949bd8946 0x68c01781c4937f 0x12ca4e0c26704d2) (w 0xfbc49f49c39306 0x87c44d49c5862a 0x2726071815e938f 0x272e1c38383096d))))))) (q (q (q (q (q (q (w 0x1baa445c88b0b85 0x2d413449cd930e 0x15ec10b855a939f 0x18ce319830493a3) (w 0x18724e9c4f70a91 0x267614e861d933a 0x27324eac24b0559 0x15dc2db49cd8842)) (q (w 0x1ace359873293af 0x1e343aa801501d6 0x276601c80948eab 0x111a4edc167097d) (w 0x13b24eec35b08e6 0x72c28549df8036 0x27862b085b08397 0x1b124f1c17f0d89))) (q (q (w 0x10ea4f2c4b7074e 0x18dc18249e7824e 0x157c120858c8c6f 0x198c2cb49e98ab2) (w 0x45c4cc87888cc7 0x24a41824999824e 0x195633386549253 0x1ab435786611385)) (q (w 0x271c43646ad8b86 0x271e09b844e8d5f 0x1e6a4f5c0e304ad 0x220c3cd466f8cde) (w 0x187630e829a93db 0x16da4f7c9bd0f25 0x44c21c49f18906 0x170c4b6843893e7)))) (q (q (q (w 0x27d645b85b692db 0x194c4d7c9af0871 0x194e2e186b10d4a 0x12da352c93f0f41) (w 0x1abc32946b186f6 0x27de244870f08a2 0x27e6134802f04cd 0x23c2267c301099d)) (q (w 0x65c26640ad815a 0x8a60ca8228899b 0x16221ebc2ff07ad 0x13842c5458989c2) (w 0x13460cb84d08b17 0x89a196c2fb0659 0xbfc1ed4227832a 0x7ae0c981ea87b7))) (q (q (w 0xd9a0f6c19303d9 0xbfc1ea436785fa 0xf6617f83d887ab 0xcba0e3c191038d) (w 0x13842c3432f85f6 0x8960ca82248b0f 0x1632450c4e11141 0xbf41b5458d89c2)) (q (w 0x14c626f853086d7 0xd921b4c2fd06d1 0x1374284436585fa 0x142e26e850a8a13) (w 0x229226fc4df0a5d 0xbfc491452f832a 0x23c60cb8902914b 0x2412481c4e112e5))))) (q (q (q (q (w 0x62c0ed490587e6 0x15ce26c857283b7 0x14021aac2f506a9 0x13642ba450189aa) (w 0x15c626c85708aeb 0x842109c18d0425 0x6240d94211831a 0xf0617b83c08367)) (q (w 0xefa1dec2f70779 0x62c0ec43bf85ee 0x6d60c481b483b3 0x131a179c2f3063d) (w 0x63c264431f831e 0x132607588f4898f 0x227a42fc4a310bd 0xb944e4489f85be))) (q (q (w 0x183e0c6860e91eb 0x25d213fc77f04fd 0xbdc1d74923890a 0x12e17b804a875f) (w 0x22e7c5cf0001 0x172400045d18ba2 0x62e580008b93 0x6622e5c5f70331)) (q (w 0x17ec0cc45f78bf2 0x6662fe81988bf3 0xc122fdc6310609 0x190419e43058c6a) (w 0x170e35c85c2867b 0x17aa19ec69b0679 0x18b42f645eb8cce 0x17f634e863a8bdb)))) (q (q (q (w 0x179a2f0c69d0bc1 0x1a7430145e78d3a 0x181e34e86068c07 0x17ea2fbc69f0bed) (w 0x1a5434745fb8d3e 0x172634a85c88c5b 0x18ca2fcc6950bf1 0x19fc00046318d2a)) (q (w 0x66633f81988003 0x1922182c67f0609 0x197c2e746338cbe 0x18d632f86368b9f) (w 0x18322f2c6230bc9 0x188c30a460d8c46 0x174631185d08c2b 0x520c8c1910029))) (q (q (w 0x65c00a419f833e 0x61e0c38014832f 0x520c9c1930029 0x67400a4195832a) (w 0x188e3af8014833b 0x5231bc76f0029 0x1dd400a463b8e62 0x19263be80148c83)) (q (w 0x5232fc70d0029 0x1de400a46678f02 0x5636180148cff 0x6b2003c0070359) (w 0x440d6400d801a 0x6b63b081ac8023 0x131a18fc2f9063d 0x134c18f44c785f2)))))) (q (q (q (q (q (w 0x131e26984c6863f 0x1332347c7dd0ee1 0x136c26846958602 0x1a6e26d88f089a3) (w 0x241234ec3ef1205 0xc040cb469f89c2 0x61e3ae8186832f 0x18da178c2f10c45)) (q (w 0x1f740d646238fb6 0x18de39d863a835b 0x192231dc7e10c81 0x1c5c32f46418fd2) (w 0x197e3f686668c93 0x52333c7e50cfd 0x129447a40158d9a 0x12e0c6804a8cff))) (q (q (w 0x1ae620f84170c69 0xfcc25b89a50a7d 0x26a43c684cd0ab2 0x14844fa87a28d87) (w 0x1e3427c85490a3e 0x1c364d4879d0f32 0x1ad42eb89c50f42 0x1e343cc831507de)) (q (w 0x156c1ca86af0f36 0xf141f78951096e 0x26a426686c307da 0x1b0e3c68799062a) (w 0x14ba398c11d1369 0x13342ac475d84be 0x16623afc9a90f1a 0x1a5c2d7876185ce)))) (q (q (q (w 0x1dbe4ca88771192 0x26c427c86af0492 0x1e8c3d081950a42 0x15842be857906c2) (w 0x156405b844712de 0xf244ac84710abe 0x13343cc83150d86 0x26a43ce879b0f1a)) (q (w 0x1e34266897e8d87 0x1c0ca47719352 0xe543864775801a 0x1de643b89128e1b) (w 0x175c38689f7096d 0x1c361d689bd0d6a 0x156a3bec2b905dd 0x26a43c684cd0e1a))) (q (q (w 0x1e6c3b887930d86 0x474387470d8ebe 0x1d7e22884890872 0x156a386c70d0f41) (w 0x1c323b8c3d70176 0x121c4f2470d934e 0x1e06188879913d2 0xfa43edc3391161)) (q (w 0x21940a185490b2e 0x1aa435385ed0bae 0x13e429085b10d56 0x122438782bf023a) (w 0x1d4c3c5879708a2 0x17b63d1879d06da 0x1b0c3c684cd0f01 0xe7429f46a99352))))) (q (q (q (q (w 0x1a844de88768f03 0x13342af86af0f26 0x114448689a90f1a 0x15dc3d185610f3a) (w 0x27944d4870d0d52 0x25dc2d846a98d86 0x7b2357c4510912 0xab415581a700ce)) (q (w 0x1f7645b869f0b1a 0x18923f4c1ef05b5 0x1e643ee48f190ee 0x17b43c447dd8f1a) (w 0x22dc2c6822b0fba 0x1e4c18887990f1a 0x1e842ab85611352 0x1c3435489e50f36))) (q (q (w 0x8ae361894d02ce 0x23642d888630871 0x1e4c43b89950d42 0x26f422887a3075a) (w 0x26f43af45ed8f26 0x1e2435786a10c2e 0x1e8c1d687930bda 0x1b0c115857713ca)) (q (w 0x1c3435485570ac2 0x173c309422b91ce 0x26a43c084b68bdb 0x8ae11586c308e6) (w 0x255a309c1170cfd 0xfbc2af461787da 0x19ec48746a98ab6 0x58439946af8d6a)))) (q (q (q (w 0x1c3629c878e8d87 0x16ec3afc1f50a61 0x1e723eec9f10f03 0x1c3411546af8d5e) (w 0x12dc4d2878e8457 0x38406d85d090c7 0x222c2a448f582c6 0x44003861a9117)) (q (w 0xeb42ae4903801a 0x244e1008948920b 0x1e744a4c5211345 0x255e1f588b092a3) (w 0x16c24b9c37b088d 0x121422888e50d46 0x1e8c115879f0ac6 0x1e343cc83150906))) (q (q (w 0xc542388793137a 0xbba351c78d0f32 0x1a8c3d049758c56 0xc541f9893e8d47) (w 0x1a8e351878d0f32 0x1a8a278c4f10811 0x23c417746a38e1a 0x1cc42a6843891e3)) (q (w 0x57c39947318b62 0x25fe100889292ef 0x243a4d1c5610a9d 0x158c262869911f6) (w 0x26c4058861a91f7 0x112c03489a5881a 0xae447849a7888e 0x26f629288b0936b)))))))) (q (q (q (q (q (q (q (w 0x16da4e2c3ab096d 0x27962c089c98f02 0x1032351c6a310c5 0x4743984863875a) (w 0x117c21c473188be 0x92c2c449f1822e 0x44c10082ac93eb 0x16dc4fa85bc93ef)) (q (w 0x240e3cc890293eb 0x16f21dfc929077d 0x17fa494c4511336 0x10bc2a7499b8ace) (w 0x1234247831493f7 0x266438785bd13fb 0x27fe3cc878d022e 0xbba500c2970879))) (q (q (w 0xeb42044a0382f2 0x102405a83da940b 0x8dc2b94a078822 0xf142ac4a098b3a) (w 0x28242cb4a0b8afa 0x283607884109413 0x85e10b857f0ab5 0xf022bfc17b0dd5)) (q (w 0xf0620084050146 0x11b2507c37f06d1 0xef2236c6310cb2 0x2a62a8854f0152) (w 0xef63aa80ef0d65 0x149a359c0cd12ed 0x1d562a4852786f2 0xc5c208497789f2)))) (q (q (q (w 0xde41b885109423 0x269e1e689a69427 0x1022339c5d30ce5 0x158c4864a15864a) (w 0x28660988930942f 0xab2056c0ad0219 0x270250dc5bb0aae 0xab24e0c58d1142)) (q (w 0x92c2c64a1d8266 0xcae1958410943f 0xabc510c23d044d 0xc9c18a4a238566) (w 0x21a643482ee944b 0x7a4513c12f055d 0x3bc075861a9453 0x113405c83d89457))) (q (q (w 0x28be2a18598945b 0x16c42b7856d1379 0x164c2d8456d8b66 0x28ce290879c9463) (w 0x281a51ac5250a91 0x281a51bc30d067e 0x218a51cc30d064a 0x278c24c4a3b819a)) (q (w 0xe0c18889f493c7 0x194e1da8652947b 0x11324cdc6351335 0x2c05c8a3f86d2) (w 0x99a520c96f07b2 0xb3c4814a43843e 0x21fc48c82ee948b 0x291e2e986929233))))) (q (q (q (q (w 0xc52524c3e70ae6 0x76a23fc47f08f6 0x12ca2fcc5f90c12 0xc9c208460990f6) (w 0xeb41a6891690f7 0x8a248bc44b089a 0x292e137826d0476 0x7aa526c2710b49)) (q (w 0x3d419541eb80ce 0x293e1f9893a8657 0x240a516ca2d088d 0x16842d385830516) (w 0x1064375875509ee 0x12cc25a83e5083a 0x1d562d4878b0f2e 0x112a528c2bb05dd))) (q (q (w 0x8041354a53825a 0x160c14085a284d7 0x14ac16785bc8b47 0x295e03d809694ab) (w 0x14a42de82a50a39 0x89a52cc35b12aa 0x296e15582af016e 0x24ea52ec533099d)) (q (w 0x76252fc30d068a 0x153a303c5cb0c0e 0x103a530c8b50d16 0x92c2c5440f875a) (w 0x14ac16a85bc94c7 0x299e14285a694cb 0x1a8a534c045021d 0x162a535c30d0622)))) (q (q (q (w 0x29b649f850b0346 0x240e16982d51205 0x28040eb83bb0ba1 0x114c49486390f12) (w 0x1d4c3c5879708aa 0xeee288851f0a2e 0x1c3a494c21d0c35 0x2806228845914ca)) (q (w 0xaaa537c1790969 0x157a538c21f03c6 0x7d42dd4a7387a6 0x29de28f85b894eb) (w 0x111a4c7c903131d 0x29ba53cc38706fe 0x29be14386eb083a 0x1e1a53dc21f0559))) (q (q (w 0x804066825f111e 0x29fe16185d294fb 0x12cc2a4898f14ed 0x124a53bc6610d02) (w 0x15dc4eb85b905a2 0x29161218a449503 0x278e25f89e3096d 0x1cc23b8c7710ab1)) (q (w 0x56c3994731857e 0x193432a84030872 0x2a164c1896a9507 0x15a41a9c05906a5) (w 0x25aa543c5ad0a26 0x1b0a541c6b71506 0xed454146c380fa 0x15a42b588b09507)))))) (q (q (q (q (q (w 0x16b44c0854906de 0x1e6c26285210d5e 0x1a8429a85390f3a 0x1e2c3cb88770d02) (w 0x13dc3cf878f0ea6 0x14d4519456b8f46 0x1e3c43b86a10b5a 0x15ac2d085610f46)) (q (w 0xc342c0893e8ad7 0x2a262a384b29467 0x193c542842b02f2 0x15842a783b30bf6) (w 0xc5449f84fb06da 0x281c18b832109ce 0x1e743cd84c51466 0x24cc34585350a72))) (q (q (w 0x1e3443b88b50cc2 0x1e3c3c587970f32 0xfe43cf842d0b1e 0x186a215c7950ad6) (w 0xd522b5c0870106 0x139a1aac6110c86 0x16842e284f7063a 0x153c2aa8561014a)) (q (w 0x8c42ba4643898a 0x1842118c54f0aaa 0x1e743cd834f0c86 0x10e402b85350a72) (w 0x1954499868b086e 0x1adc45a8419082a 0x1d4c3c587971506 0x1e443cf83b50f1e)))) (q (q (q (w 0xc5202bc7950856 0xd142d0442b93ca 0x13410685d08c87 0xef431f85550f0e) (w 0x104417983ad01e2 0xc5c19a80210812 0x1d4c3c584e709d2 0x1484543420d8f22)) (q (w 0x1a843c587970d5e 0x1e744ca867710ee 0xd841de896a8c7f 0x15ac2fd839307ce) (w 0xeb41e7863d0a9e 0x84204841105e6 0x1e5c27384e9062e 0x24cc3c8878f0f16))) (q (q (w 0x111a1dec8b50d16 0x153c1d684091242 0x16842888561069a 0x1e8c1de84f70a82) (w 0xe5c1cc86c50c7e 0x1a2c33b89c3072a 0x21dc45a89950cc2 0x1e4429a879d098a)) (q (w 0x1e4c3c787990f1a 0x151453b43bd8f3e 0x16841b789d28c9f 0x16b44c085610c7e) (w 0x1a0426286af0a42 0x1e743cd88770d42 0x25ac1ff88728c7f 0x1f4387873302da))))) (q (q (q (q (w 0x1e3c51683930902 0x193a1ffc31707f2 0x12c3c3464f90ee 0x153c2a8820104ce) (w 0x141c32785610b3e 0xd5c28883150a46 0xc640d783ff069a 0x1e3427b84e709d2)) (q (w 0x13143c787970f32 0x19dc45a868b1266 0x2a222cfc79f132a 0x1c3c0bb88770cc2) (w 0x28b41ff848109ce 0xffe45a893307f2 0x25ac0eb898f1371 0x1e2c18e83fb0b8a))) (q (q (w 0x1e1a327c1d50ea6 0x139c2a0804b14de 0xcc40e686110c9e 0x145c18a834b0a46) (w 0xd341ab83910a22 0xec41dc820107fe 0x169c2b0854f0aa2 0x1e8c519859f0b42)) (q (w 0x1e5c3cc878d0c7e 0x21dc33084c50f16 0x19dc45a868b1266 0xef429a879d132a) (w 0x1e7c3c787930f36 0x12c1ca89c28097 0x15c38688770cc2 0x2cc156404b8f2a)))) (q (q (q (w 0xe461d186c480af 0x281a1d1c1130d85 0x16fa1dec30d0642 0x30c05e43ff8d3a) (w 0x8431e82f28187 0xe5c2b284e90bf6 0x19bc4f684f90732 0x24cc3cd878b0f2e)) (q (w 0x17ea2cfc4af116a 0x12cc179863d072e 0x836274820d0042 0xe641cb85651335) (w 0x1d4c3c5879713da 0x17ee34184af0967 0x167e43b86610b3d 0x1e5c33784f90419))) (q (q (w 0x21dc330879b0f16 0x109c45a868b1266 0x167c21486eb0846 0x21dc33085fb07f2) (w 0x1e74386879b098a 0x12c3d087951352 0xc34249404b8f3e 0x167e0718162841b)) (q (w 0x183a2fdc5470b39 0x2a143ca463d845a 0x18d434885708c7f 0x10fc3c089d68c9f) (w 0x22c2361c57706ae 0x15c23c0c3970732 0x8e41f3898f948e 0xf9c327499b8b5a))))))) (q (q (q (q (q (q (w 0x3cc206464f8472 0x15e42ac49b987a2 0x16cc32785ac9387 0x2544350899a8c9f) (w 0x26a43ce852110ee 0x152c3a987970f46 0x1e4a4cdc63f0096 0xe4c1a686c3086e)) (q (w 0x1adc32a86c50ad6 0x156c05d83ad0f1e 0x13341a083450ab2 0x16844d4870d127e) (w 0x1e343d0899b0aee 0x25ea361c04b0f32 0x21dc3408549072e 0x1e8c4d4879d0a42))) (q (q (w 0x109c3a9878b0f2e 0x18fc386879b09f2 0x1fa4bdc6c30f2a 0x13427581630362) (w 0x28ac18b87330f0e 0x103420480cd01e2 0x27fc1c38a1a9337 0x26fc39987891332)) (q (w 0xd341c98321062a 0x10e421b856b0226 0x17944cd83ad07a2 0x12b41cb86c50c72) (w 0x1e5c3cc86ad072a 0x133450584f90f16 0x109c211879b1352 0x1adc32a85d90f1a)))) (q (q (q (w 0x10a437588b51266 0x1c343c7858f0d06 0x215449089a68d5b 0x1e4a490c7990f1a) (w 0x1a0c4bd89210d5a 0x1e3c31f86c30b1e 0x217a025c04b0f2a 0x8f4112463f81c6)) (q (w 0x1b0e11182b28d5b 0x155243cc8790b39 0x18d434849218402 0x144c4c0835292f7) (w 0x1ad435786770bae 0x1e2c3cb84c5132a 0x1e6a1a9c79d0a42 0x1e3c4d483530a72))) (q (q (w 0x12c22b846508c2 0xd4e3d1879f0f2a 0x186c20980cd1309 0x112c089812d0e66) (w 0x1c3c22883cd11ba 0x1e4c1a9878f08d2 0x1e5402587a308ae 0x26661e98a528827)) (q (w 0xf406a857f0135 0x25641d683150806 0x15fe3cc878d0896 0x44c0b0805100fd) (w 0x145430d87330afe 0xe4c1a6836106ae 0x191c1e08317063a 0x18e4308856b0bca))))) (q (q (q (q (w 0x1e5c29083990d8a 0x152c23284610f16 0x11a4387878f1332 0x17643c684cd08a2) (w 0x265433b86b70c9a 0x21dc33084b5072a 0x1e4c1a989a90f3a 0x1e6c3d1804b08ae)) (q (w 0x1e5420987910e1a 0x274c1c8834a863b 0x10443b85210d02 0x1e7430d83150646) (w 0xd7c1b083570792 0x1e643c6844d0896 0x842191c78f0f46 0x14414f829d057a))) (q (q (w 0x38c06d81610ba2 0x26544c285d90ca2 0x1ccc00b86150d6e 0x4cc09887890c36) (w 0x18e437583230226 0xc742548419083a 0x152c20987911332 0x11943c9870f06a6)) (q (w 0x1e8c22b846908c2 0x1e543a9878b0f2e 0x139a108c04b08a2 0xeec2a084e90042) (w 0x12cc118842f0a22 0x19543cd85a9098a 0x265434486770d6e 0x18d434888b51266)))) (q (q (q (w 0x114c3c587970732 0xa7e025879508aa 0x12d414f85350f39 0x1e5410888770cc2) (w 0x1e4c3cf870d0f1e 0x10c4359840c853f 0x16842b0854f075a 0x19bc27387a109ee)) (q (w 0x1adc2ec84c50096 0x22d449989950d12 0x281411842bd8f36 0xbcc01084e909f2) (w 0x184431a85fd0d22 0x1e5c15e8317066a 0x115410885a90f16 0x1e443ca804b08a6))) (q (q (w 0x24cc4ca8689098a 0x1e7429c879b116a 0x1e7c3c7829f1352 0x26fc21e42bd8f26) (w 0x165a179c6b70caa 0x198c25a431d8d2e 0x198434087548647 0x8442868a0110ee)) (q (w 0x8c21a5c04b0f2a 0x1e7426289950d12 0x1a44386879b0696 0x106c34184190c6a) (w 0xfe41da829f0952 0x1e4c22a8453057a 0x12c3ca878b0f2e 0xa7e3cf82110b52)))))) (q (q (q (q (q (w 0x111c1a685450a21 0xaf62628451075a 0x153c1f5897b0461 0x284c2598399057a) (w 0x198433b8689096a 0x1e742628877132a 0x1e543c587970a6a 0xa7c10885a90096)) (q (w 0x1e7c386879b0f1e 0xd2e46e89a4857b 0xc5c190866f0d49 0x11142a783930ac2) (w 0x1e3c3cc834b075a 0xfec2a184e686a7 0x1a441a682310a22 0x10645198635145a))) (q (q (w 0x1e643c886830836 0x13142d4878b0f2e 0x1d7a1c8c79b0f3e 0x15842dd85b70706) (w 0xd2c1a983ad0a9e 0x284c48b83a30722 0x176433b86891266 0x131435b8995116a)) (q (w 0xaf41f285350f3a 0x1e7c14f870d0f36 0x12c22887950f1e 0x27b43d0429f8422) (w 0x174a15ec5610aee 0x15842cc834b84f6 0x1a042a4851f0b6e 0x13e445a887710ca)))) (q (q (q (w 0x12a410884510ea6 0x1e2c213879b0c72 0x1e5422a84530f2e 0x10cc14d43538096) (w 0x8044ca82f30ca2 0x156c15a8789075a 0x11442dd895d0ab2 0x1e540258211053e)) (q (w 0x1e82179c78d099a 0x8442bb82bd06a6 0xc442984353853e 0x14e41a982f28707) (w 0xbce3c9878f0a6a 0x199443285fb0969 0x269a1a9c6b7116a 0xbcc14f804b08a2))) (q (q (w 0x29140fa82d68723 0x1bac2dd89030512 0x15dc4eb81cf0b4a 0xe8e3c88683083a) (w 0x44c151861d0f11 0x7d410085311172 0x16dc2dd855b056a 0x26a426682bd0f1e)) (q (w 0xbcc1c8870d0746 0x1e543c68211053e 0x100a025c04b08a2 0x260c0254211876a) (w 0xed4200404b8f2a 0xbce44e82ac853f 0x8e42b483331161 0x25442d6854909ce))))) (q (q (q (q (w 0x12dc4a3845109ee 0x24cc46485d7069e 0x22d44ca86b50d5e 0x1e2c3cb879f098a) (w 0x12c535813f0ea6 0x14e43cd878d0f32 0x1e3c29a879d0a42 0xc2c4f143918f46)) (q (w 0x4fc1c883a38456 0x1e343cc804b14d6 0x1aba1c8c7930f1e 0x13142b18a1713f6) (w 0x232445a868b0f26 0x1e6c1c887a1132a 0x1e3c29a879d0a72 0xe8c3cf43918f46))) (q (q (w 0x12c535813f0722 0xe463c7878d0f32 0xe8e1e683210811 0x114423b88e512a1) (w 0x1e8c29a8391096e 0x1e3c0258a6b027e 0x1e421c8c78d0f32 0x11443c983bd0ca6)) (q (w 0x122c387879f116e 0x1e64535813f096e 0xe44025878f0f1a 0x9c453e892e8777) (w 0x15dc2d287710ab6 0xeec115839114d6 0x1e3429c84cd0096 0x26ba1e0c78f0a6a)))) (q (q (q (w 0x104e1908409075a 0x1e443b889cd0579 0x1e8435b86550826 0x14d429c84cd0782) (w 0x12dc228848b0e1e 0x1e3c535813f097e 0xe443c9878d0f32 0xaf602583bb0456)) (q (w 0xaf41ddc475096d 0x12c535813f0722 0x12e3cc878d0f1e 0x13a215ec5830b49) (w 0x10e21c8c1af0986 0xca420843c1823a 0x1eec16887108827 0xaba217c45708b2))) (q (q (w 0x11442d8443383ca 0xddc1f48234888b 0x1cd20a1c1450286 0x9f43dc414582e6) (w 0xdde0f382b2846b 0x17421f4c4ff1379 0xbba259c11f0246 0xc52266c27b0586)) (q (w 0x12dc244c489090a 0xabc11e82b28aff 0x17ee09982ae8bcb 0x28222fec23d0b75) (w 0xe9425e461592f6 0x194e11182ac8c37 0x8a331c2e10d6d 0x8e04e81d10692))))))))) (q (q (q (q (q (q (q (q (w 0x1e9c3ac889d14e5 0x86c2bd855a8cdf 0xabc05b82aa8d07 0x45c25181608d23) (w 0x245429e891e8d4b 0x1ace462844a8d5f 0x24ea362ca4f0b41 0x23fc2a446eb94da)) (q (w 0x1c3e12082268e1b 0x652399c23d05b5 0x90411247538166 0x16623aac55f0ab2) (w 0xf342af475f90ca 0x1564120855e8f13 0x8942af4795879a 0x7fa3cbc3cd0f2a))) (q (q (w 0x794511479b83aa 0x1e8e0d38a568f3b 0x9a2472c3250629 0x7140d181c90452) (w 0xe1c24948ff9496 0x153a481c5bb0b72 0x1a242a94915898a 0x247e1058254922f)) (q (w 0x10424a8c539105d 0x16d4531495d8682 0x23fc0158a4a92f7 0x260e2b1859891ff) (w 0x24e24ccc52d0b79 0x131440e4939835e 0x269626285509337 0x16e24d3c57712f9)))) (q (q (q (w 0x13743ba852b059e 0x73c2d0852f0476 0x156417f80bb0b4a 0x1e3a11dc5770ab6) (w 0x26be29a89a98a6e 0x14dc4dfc86d0095 0x1cf408a8718939b 0x173c30549d38f7e)) (q (w 0x14ec0e341d983b2 0xb8430041c783fe 0x11041f683da8c03 0x1c006863693c7) (w 0x27963a380110e8e 0x1d7e35384f90ebd 0x22862ad86a91141 0xf5a4f6c2cf14b5))) (q (q (w 0x24942c449fb87da 0x27fe0208108924b 0x16ec2dc83870a61 0x14c2500c8a7070f) (w 0x29d42db4a0b83e2 0x28ae0e481fe9437 0x1cb22c3c9250b0d 0x156a492c45708b2)) (q (w 0x10a43714a458d36 0x10a437b4a4f8e56 0x28ac0e34a57903e 0x29ae15381fe94c7) (w 0x29b6227895f06d1 0x2712537c1bf04dd 0x2716186831107da 0x126253ac92b1001))))) (q (q (q (q (w 0x1ed253bc4bb129a 0xe1403d4a7d898a 0x2412541c0930136 0xc3424c49058ac2) (w 0x2a1625d84998616 0x3da543c4510975 0x7fa544c40d1362 0x6e60dc8a8b810a)) (q (w 0xe9e1d383a90629 0x162c18681cb0b4d 0xdcc3ed41cb8b4a 0x16bc2d685490466) (w 0x2a36098844c8fb7 0x17ea547c0470211 0x1a409c45fb85a2 0x160c16585b89523))) (q (q (w 0x1abc16f89b29527 0x1419749b3894e 0x222a54ac3db140e 0x220435a488b8a42) (w 0xc441d54881898a 0x234c3b34a97861a 0x10241a089ba91a7 0x2a6e29e873c9533)) (q (w 0x9b413380b30451 0xd1e1a38048953b 0x169a54fc0f10e7d 0x1afa550c4090682) (w 0x11dc25d48999132 0x2a9606281109547 0x1a6a268c30109a1 0xfcc4bd469b8602)))) (q (q (q (w 0x278e05c89e292f7 0x279a2b5c0890ad5 0x443ba49e78946 0x84625082108eeb) (w 0x27c2537c0f514dd 0x128c44b49f18946 0x167e252859e912f 0x25ba331c49f0cc5)) (q (w 0x23cc4f44aa79182 0xefe17b83be93d3 0xd52519c3131465 0x62c0ec42f585ea) (w 0xd5626b89bc83b3 0x23d21f4c4d507d1 0x230452048f5894a 0x24de46a8936937b))) (q (q (w 0x2360468003011d 0x23e07d800501f9 0x225a07dc1ad0ee9 0x128414f40fd85c6) (w 0xb8e172859e853f 0x1e7223ec47d14b1 0x178c03f44a18016 0x16342ad459f8b92)) (q (w 0x6fc52545c98d52 0xc00281388bc7 0x1dd6228844a8273 0x10423cec4c509d1) (w 0x13e44294897865e 0x18140d94a41908e 0x140633985008367 0x213a302c4f30ab5)))))) (q (q (q (q (q (w 0x212a339c84309f2 0x4ea421c84109f2 0x22bc2d8484f8162 0x6dc13248af93e2) (w 0x2966078826884cb 0x228254fca9f0dc9 0xed42a748a1843e 0x2aae23a85bc9553)) (q (w 0x20ec41b8563107d 0x340088196955b 0x3ea26dc4db000e 0x440c84aaf842a) (w 0x2ace0d6800d1563 0x188255ac3ef0b15 0x158c3dc41998332 0xabc034813a8c43))) (q (q (w 0x13e42cc4ab78d22 0x2aee1e685589573 0x113255ec3cd1361 0xb1447e4abf8266) (w 0x271e1b189c69583 0x2aba4f0c9e10b49 0x2b0e15982af059a 0x9a252eca5d0a39)) (q (w 0x2b1610f8a43005e 0xbc0dd8aaf04d1 0x2b1e07f828e805f 0x239a2c3c5870b71) (w 0xe0c2c448e79536 0x91c1c1c3870b0e 0x110e2218ab68b0f 0x2ade015802904d9)))) (q (q (q (w 0x162a564c3450b4d 0xaca2c5c21f042a 0x1a242a84acb8162 0x2b3e2fb81b2959b) (w 0x113a568c0b10c6d 0x3cc1344ad3869a 0x1dd61d6877495ab 0x16c230fc99f0c3d)) (q (w 0x1a84482c439120a 0x2b5e35b88770caa 0x165a56cc5330e95 0x2b6e1aa83e9083e) (w 0x136a56ec20b04ad 0xab256fc281050a 0x27544be4ae18596 0x3400886e893ab))) (q (q (w 0x1bf637e80070dfa 0x4400680070ccd 0x7743484ae39066 0x44003819295cb) (w 0x34003876495cf 0x12a574c7fb0022 0x45438e4aeb9136 0x2bbe0b080fd15db)) (q (w 0x1bd2576c12715d9 0x247a578c0e301a6 0x49c384491f85ba 0x128c39e4af3823a) (w 0x2bde08b871295eb 0x1bbc39b80d50f81 0x1bb406a87aa95f3 0x1c31d47ab95e2))))) (q (q (q (q (w 0x2bc6417800d0022 0x215257dc34110a9 0xd8454c4afd867e 0x157427780b3032a) (w 0xfcc30b8abd10aa 0x125c4988afb062a 0xf34225895f124e 0x2bfe16e86b495f7)) (q (w 0x1872580c0e304b1 0xadc2e9461d85ba 0x13a42b089129607 0x17544998599113e) (w 0x5bc177491390ca 0x1540ed4b0584ea 0x2c1e16e82990536 0x2c2626c82370bfd))) (q (q (w 0x2c2e07580ef0325 0xc144828101ed 0xb844734b0d8016 0x138426e85a0961f) (w 0x1bfc0b787489623 0xbfc18489e89627 0x117c4574b158602 0x14dc0f548af858a)) (q (w 0x15720f5c51d08fa 0x2cc206447d843e 0x1a6c28d81ec8a3b 0x146e230863483db) (w 0x28d2501c27d1405 0x118431c4a35872e 0x8dc4c74b1788ca 0x146e232851a931f)))) (q (q (q (w 0x54200fc01f0369 0xdcc2a441b580de 0x28be51785ae9633 0x144a58dc4590c11) (w 0x109c1aa4b1d8cf6 0x48c2e24b1f8846 0x148458e8afe9643 0x127c0b988f09647)) (q (w 0x2c961d284be893f 0x2c9e25d8485074d 0x1b4438d8b29897e 0x2cb60c084be9657) (w 0x5cc0b58b2b1011 0x20263ea880d02ce 0x2cae2af86a907ad 0x2412597c45711f9))) (q (q (w 0x7fa482c8c911b2 0xe9c25f4b31835e 0x2cd606f85c49667 0x1fca1dfc3bf0871) (w 0x4fc25b4b378a7a 0xf0622c83c09673 0x172a59dc3e30ae9 0xb7434246038c06)) (q (w 0x2cf62bb85ba8d0b 0x2c8258dc2dd1635 0x36459a4b21823e 0x2cfe26384e8966b) (w 0x15525a0cb370f21 0x154259dc5511676 0x19a42ff831f0ace 0x2d1605d82249687))))))) (q (q (q (q (q (q (w 0x12ea5a3c7ab0e7d 0x134427a4b4988ea 0x29431e45338a66 0x2d2e16e829d0532) (w 0x18342e98207160d 0x169412081ca8c1b 0x2c1e26285548397 0x15ca5a6c0e90ecd)) (q (w 0x15ce2cc859d07ce 0x13144ca86770a2d 0x8f41218266969f 0x139c19a859696a3) (w 0x29ce1108a7296a7 0x2a725aac4f90ec1 0x60425d4a9d836e 0x2026404873e96af))) (q (q (w 0x1c425acc27705dd 0x17b41094b5b84ee 0x17b60f28a268427 0x1fa615687e90565) (w 0x84e0c680a50425 0xb1a513c0e30d8d 0x2c3c02541998332 0x2d761628718858f)) (q (w 0x169a5afc2730b95 0x2d8e18a8b618a0e 0x1bb25b2c97b0b49 0x1b9211ac90b046a) (w 0x35e1fc87ab01ae 0x242e0d6800d15cd 0x2b9e2c182890b49 0x10e25b3c5770ee1)))) (q (q (q (w 0x4ea5b4c65507fa 0x26125b5c011001a 0x2da64b586b716d2 0x261432684310805) (w 0x1b1a218c6b712d6 0x283a5b6c6df04ee 0x99a035c06b0a32 0xfdc06545198322)) (q (w 0x118c31c40ab8156 0x9c42d343f788ce 0x119e0938b6888c7 0x165a507c2010c39) (w 0xbba5b4c4d909aa 0x23c21a5c3f70696 0x2dbe3a7873504ee 0x2dc640380e30f59))) (q (q (w 0x182446c836f0875 0x55a5b9c455132a 0x1409d4b7580ee 0x2abc5704b778006) (w 0x4d43b24b79801a 0x29fc58b4b7b826e 0x2dfe09387a496fb 0x54a5bac2d516e9)) (q (w 0x1d9223dc47b018e 0x14625c0c131025a 0xa0c5344519832a 0x2e0e037809494d3) (w 0x18722c5c58b0b49 0x3344474b858416 0x1442e74b878402 0x2e2e29087fe9713))))) (q (q (q (q (w 0x1ea25adcb5b0e55 0x9cc2e949119222 0x2e3e063810a971b 0x15525c8c1770e31) (w 0x54a5c9c20b076a 0x2d8a16cc2d903e6 0xd4421e4b639466 0x2ae44254b95824a)) (q (w 0x2ae43e64b979082 0x2b452c4b998f92 0x5b445440ad81e2 0x1b2408a86bc82db) (w 0x5cc0bc86e49737 0x107406a843082f3 0x1bcc2148802883b 0x207c09387cc8863))) (q (q (w 0x2e7e21487cc973b 0x214a15ec2810579 0x1bba5d0c7070852 0x274c4b14b9f973e) (w 0x10c42584ba38de6 0x2e9e5c58804974b 0x2ea64028b8b0b65 0x18525d5c0fb11ad)) (q (w 0xa44a54bad87d6 0x2ec61be806c975f 0x2ece3e781271041 0x5b65cf816d149d) (w 0x2ac2527c07302b1 0x6b600681ad000e 0x162429683ef154d 0x2eb2558c5bb0b7a)))) (q (q (q (w 0x220c34b83970732 0x13e443b887d12d6 0x2ed63268210975b 0x2ede38981170f85) (w 0x2ee6454885f0e39 0x14625ddc5211341 0x2aa5dec2fd06c2 0x137457d40ab849a)) (q (w 0x2bee0c48b0889bb 0xa6a06bc24f01ad 0xb7414e429b85ba 0xa6616e8298853b) (w 0x2e521e0c49d0781 0x8544ea449d8946 0x275616f8b048947 0x297a3eec4830fb9))) (q (q (w 0x1354280430f861e 0x14060c5860689ab 0x149a303c2dd15dd 0x5ec594452789ae) (w 0x26ae16e89aa94bf 0x2672104c18d0411 0x110c157499d85ba 0x1cc616e87308887)) (q (w 0x2dba0e5c8f90395 0x2da430a4aef91ce 0x2c061728b008c2b 0x27aa56ec2dd15b9) (w 0x15f43ee42e585ca 0x127e170849e8afb 0x1a620f5c52903d5 0x28fa294c7fd14ea)))))) (q (q (q (q (q (w 0x29b41ec83ed0622 0x1f76290882687b3 0x112c22382211521 0xbfc2ac49eb8abe) (w 0x297429a8366947f 0x2a465da86b686cf 0x2c1643c89691481 0x5a635d81690d79)) (q (w 0x1f12584c21d0329 0x19ca3e0c7c10836 0x1662582c879160a 0x106c4094b6f8fb6) (w 0x2eb442348139056 0x2ed617d8408972b 0x12fa5dfc4c51099 0x2a72542ca8515fa))) (q (q (w 0xd543ed4a9d8346 0x2f0e08a829a9783 0x25141d342bf857e 0x285418a494591aa) (w 0x27ac30b89e8942b 0x11d44f54bc5879a 0x5a435f49eb879a 0x2e8e5d1873c82d3)) (q (w 0x23a23e0c7c10f99 0x13b25e3c317035e 0xeb418b85551272 0x1d02276c40d0822) (w 0x2b5249ccaf315da 0xbfc5da4ad5843a 0x13b626284ec976b 0x1a5c38184f91305)))) (q (q (q (w 0x21dc214885d1742 0x3cc4684bc9960a 0xacc13181fe91a3 0x1c0c2b186989797) (w 0x9f434b87070dfe 0x19125e6cbc910ee 0x22842e48a4303f6 0x2c5410f869b148a)) (q (w 0x1a5425185c8979f 0x252a251c21f1326 0xb1a4a0c21f1282 0x14f43df4993979e) (w 0x226e16e889b17a3 0x201437982bb1405 0x21dc312853d0f7e 0x2f362538bcc9407))) (q (q (w 0x1bec38085210fb5 0x21745d0885710b2 0x16542c984290846 0x2f3434086a11266) (w 0x129c43b88b51792 0x164c29b82c68b27 0x2baa2c9c993161e 0x164c57547db8a6e)) (q (w 0x164e2c9889b1406 0x21dc34b853d0a51 0xd52294c2c7161e 0x234a44dc7770fc6) (w 0x1f9c4584a0381e2 0x16442b18a350ef6 0x1dee213842309b2 0x13e43f3c5210edd))))) (q (q (q (q (w 0x21225e4c80f1022 0x285a339c6730fce 0x9c45cb85d3162e 0xbe4269820114b2) (w 0x19cc2a78553031e 0x2f24078840d075a 0x109c20d84cd0ef6 0x1a8434b86810c4a)) (q (w 0xbe64ca868910ee 0x204c42680f109d9 0x14dc17c884710a2 0x24cc4ca8689094e) (w 0x15bc3bd42f9916a 0x1f8c119835489db 0x16b42d88b970eee 0x109c21184ed1776))) (q (q (w 0x21dc35086970d02 0x14dc25581730ea2 0x2c3c29482c705f2 0x228428c42f98b26) (w 0xbe2255cb15032e 0x14a657584ed9326 0x33407884051681 0x9bc05d8a4a8ce7)) (q (w 0x174c3e88b168ef7 0x2da45a5818b0a7a 0x176c1cc84cd05de 0x25ac43e86250d2e) (w 0x152c12788770b86 0x1de23f1cbd10576 0x1f9e0b9874905da 0x1f8c3f7883d1729)))) (q (q (q (w 0x2c3c2a585290fce 0x22c23f1c4ed05f2 0x21642738a3509a6 0x1f9e26684f910ae) (w 0x206442082bb165d 0x222c3a547ef8f92 0x13e43f384ad02e6 0x1a0435089330fde)) (q (w 0x108c43b88b50c4a 0x3c42088317084e 0x2012256c41b1682 0x14dc25687e78a7a) (w 0x3c420683cd0a52 0x1f8c20d8b41161e 0xbe62c984ed05f2 0x12b615782cf16f1))) (q (q (w 0x2dac0db8a2b1485 0xb2c167813700c2 0x87c0f2867d0566 0x12b40f08b7889db) (w 0x14a61b087fc895b 0x164e19088b90629 0x1d3439f8a910e81 0xab410e81928fc7)) (q (w 0x3c45a647ef855e 0x1d2443888189093 0x143c4bb48518f92 0x10f421c84a90a92) (w 0x143e213842309f2 0x264e20d840d1681 0x28d605888490dd1 0x1f404088730d7d)))))))) (q (q (q (q (q (q (q (w 0x2a46066826303fe 0x1c641cc85d307ed 0x25ac5b487630fa2 0x2bae43b869710fa) (w 0x6bc0db88e915e1 0x1fcc208826d062e 0x9c413d8aeb0836 0x24cc29e8a9105de)) (q (w 0x79443b88b50c4a 0xad416882cb059e 0x2a460f282af0566 0xe6422985e10c21) (w 0x1fe43e896b00fe 0x1de4441827b12ad 0x24cc27c885710b2 0x21dc34b8b69116a))) (q (q (w 0x1fc00c88508bc3 0x1f243a4881901fa 0xe5c1cc85e10fbe 0x1a5c43e896b16d2) (w 0x1fe35b85d910ee 0x334078816d0dc9 0x2e7c42f8a5682db 0x255e06680f10dca)) (q (w 0x8e42b9ca470ae5 0x152c138859905de 0x6bc2698a4b04da 0x13e442c88e91312) (w 0x174c15b829a948f 0x184431c85c50142 0x3f4093801916e6 0x1f243a4881910a2)))) (q (q (q (w 0x291c3b987df105a 0x2d044ab8411062e 0x106c2148423084e 0x1894026800b00fe) (w 0x1adc2ec88770d2e 0x22d449985c30bb6 0x1784294844c80ff 0x25ac1cb839908a2)) (q (w 0x131414b452990fa 0xeb41e687010e06 0x1134225834d06c6 0x1b945cf8481130a) (w 0x176406680f102da 0x265434486770d6e 0x104418b8a4682db 0x189400585a902da))) (q (q (w 0x22d449988770d2e 0x5b620d8b410852 0x10441e185930ff9 0x20bc42e80f11326) (w 0x14a420d8b4102da 0x3c2d484a700fe 0xb1c58782f91522 0x1a5c4998a4680ff)) (q (w 0x5b643b88b50c4a 0x25ac1cb83990bc1 0x261454f452990fa 0x266c40d45e1819a) (w 0x134c28785371296 0xc5c4748989035e 0x2cdc2068411075a 0x14a420d84290bc2))))) (q (q (q (q (w 0x1a0432a893310ae 0x13e443b86b7116a 0x1c0e29e87fc8a1f 0x44c2d481370a1e) (w 0x104418b816c8a1f 0x106c2148b410bc2 0x16a428787030a52 0x2c1638b0f05f2)) (q (w 0x99203fc07f0226 0xb3c177801104e2 0x1fbc4248ae1056a 0x1f5437a880d043a) (w 0x2b5428c416d8ece 0x1fbc15a82ef04e2 0x106c214816d176a 0x5b643b86250a52))) (q (q (w 0x25ac31283990695 0x2962132c87710fa 0x106c42e880f0506 0xb3c485872504ca) (w 0xacc57082b505a2 0x18ec009821d0fde 0x1dcc3ef882d105e 0x1dea0b6c4a702da)) (q (w 0x26e44c98411178e 0x280c374426581e6 0x10a45a082650507 0x22d449985290836) (w 0xbe40b682658e06 0x5b603f82c7161e 0x14640cd819f158d 0xa0e1fc8bb50506)))) (q (q (q (w 0x106c2148a3511a5 0x39a1a5c63b0a52 0x261430880190bce 0x1c6c39f8b730d4a) (w 0x1adc2ec88071016 0x10a42118427081a 0x24cc42b85290836 0x39e12784f9116a)) (q (w 0x1034407841b12d5 0x39c40c872508b2 0x27c08981350256 0x1fc1a580b90162) (w 0x1fc132816d161e 0x1c2203fcb0f058e 0x18da04fc17702e6 0xb442f680e782e6))) (q (q (w 0x6d404f416d813e 0x8a411e823f02ce 0x106c0b987e2836b 0xd2e0b9873c84cb) (w 0xeb4214c4810895 0x9a4066840304ca 0x27c2538899036a 0x25da0dacb410836)) (q (w 0xe5c26184af1426 0xeb41f186150ab2 0x33433984030632 0x158420d8b6909f2) (w 0x2e3c3b843e38a96 0x2dd41b08ae88a1f 0x143c10b8481089a 0x6bc0db84e90986)))))) (q (q (q (q (q (w 0x16a40da83e304da 0x59c04f889902f2 0x21dc34b86810cc2 0x265433b86b70c9a) (w 0x129c45a893310ae 0x15843bc827109f2 0x6d65a0841b1106 0x3c40d78a1109d5)) (q (w 0x228c19744c382f2 0x104404c853d09d3 0x5e40b681b501e2 0x226404f806f0102) (w 0x39c44684a702ce 0x6d616887ee82db 0x106c3bc82710215 0x9b2294c0bf1682))) (q (q (w 0x17860bc80e90986 0x130c4c989b90ef5 0x14a42f082710ef2 0x27c27c88b51266) (w 0x22340b3817901d2 0x4c005809f036a 0xb1c58782f902da 0x4bc04f40e980fe)) (q (w 0x3341f1826482db 0x1a0433081790b52 0x1adc32688770d2e 0x24cc42b89950cee) (w 0x106c44184f9116a 0x8fc08541b59682 0x2c0b382690452 0xe44287423f82f2)))) (q (q (q (w 0x15840da823f04da 0x106c3bc888304e2 0x27c0bc81671682 0x6d645a893309f2) (w 0x104418b8b3109d5 0x22d449981b501e2 0x4c4446817909f2 0x184033816d013e)) (q (w 0x2234443877882db 0x2dc05880b91326 0xbe4074816d01ce 0x1fe03f82c7161e) (w 0x2e22074c0470129 0x1e820b6c5ff0032 0x14f440141b580fe 0x1fe0da807f047f))) (q (q (w 0xe641ef822d1161 0xbbc4b58b730c3a 0x116408e8b1b0782 0x195443b86250572) (w 0x1caa08ec2dd0d6e 0x5cc3a741b58902 0xf6c186889684cb 0x6340c7855485f3)) (q (w 0xe461da8b06831b 0x246217cc2f90819 0x1fba1e0c8770c4a 0x2ec4e743df8866) (w 0x90612085fc87c7 0x12aa219c3430219 0x9c424f44a38946 0xa0e14187668987))))) (q (q (q (q (w 0x143e05b80b90abd 0x92645e853d0491 0x1fd2294c92d0d5d 0x104419485e195ea) (w 0x17f64508ac48bcf 0xe4a30acabd0491 0x1aba339c35711fe 0xe7433946a58d46)) (q (w 0x24bc30a80050d4a 0x92407a83290d5e 0xf0c51243298a7a 0xe7600489b10822) (w 0x1e3a339c16f0de5 0x3d400283290bc6 0x104a194c6150492 0x1856124841381ea))) (q (q (w 0x1e3c49b8a6b0899 0x1044019802d04de 0x1fec1ce831108e6 0x3d435783290c2a) (w 0x179c124832b0492 0x199a019c24901ea 0xaca194c785121a 0x2a8418a439d83ca)) (q (w 0x11dc4f488bf0bcf 0x111c23a847308e2 0x1abc12f8bbd1262 0x157c53988f30066) (w 0xf3420683cd12ca 0x11d42d389e88c2b 0x1abc26e844b12b2 0x179c5e244dd879a)))) (q (q (q (w 0x111c4f5847308e2 0x3c26e80690262 0x1854206825f0eca 0x1abc539855f12ca) (w 0x13761e688f30066 0x11c418a83211351 0x26e40cb8363088e 0x1a544ee88550066)) (q (w 0x23cc35784dd0602 0x60a26ec249079a 0x27ba2f3c3930106 0x13742f0c5e10a7a) (w 0x185629b89ee89bb 0x562352c579127d 0x14d434a46f58192 0x8841e8855e8e07))) (q (q (w 0x1a043508b6e8443 0x109433c867510ca 0x148427c88fb121e 0xa3c28c4679898a) (w 0xcc0cd819f01e2 0x230412483f911a6 0xa3e01986af08ea 0x1d941478a331671)) (q (w 0x11d446188c10066 0x178412488d10d5e 0x111c1e18b38851f 0x281239fc6af1182) (w 0x18c4c48915062e 0x19b626286a10cda 0x1cfc374834d0cf1 0x188c0c3868f01e2))))))) (q (q (q (q (q (q (w 0x234c2b1803305e2 0x158c336832908a2 0xcc333878507f2 0xbc61c58446830f) (w 0x12dc194c13f0786 0xe4a1c5c6af1182 0x3c421f81830ad6 0x24bc1d084090a52)) (q (w 0x1b143758341060e 0x197c1c5847108ee 0x18ec3478765030e 0x137401986af0c82) (w 0x924468828f0492 0x14d43b241878bc2 0x61c124803311a2 0x1cfa0c3c1870c2a))) (q (q (w 0x1abc23a88c306c2 0x69c0fa8ab0851f 0x25bc1e189f50a62 0x12dc51e86af08ea) (w 0x293a2b5c6af08ea 0x324006813105aa 0x2c2d18a670306 0x113409881828b47)) (q (w 0x168c1a2842b06ba 0x28cc25b84bb074e 0x230c00780f10ad6 0x61c14786af08ea) (w 0x60a2b5c4dd0492 0x13a420845a3812e 0x11d4147856b096e 0x61c12480330d5e)))) (q (q (q (w 0x1cfc29e87988067 0xe9436c813e851f 0xd84147824889d3 0xc842f3428f830e) (w 0x4fc18a84bf0ad7 0x3c40c3800f0d5e 0x19b450b45e78492 0x20fc556883b0c2b)) (q (w 0x179c41788371066 0x179e228824909ba 0x4fc18a856b0a51 0xcc00785e71622) (w 0x11c4239818706c2 0x3c4357828f08ee 0x19b42d643618492 0x148441b8aad1076))) (q (q (w 0x20cc5888529907e 0x24bc18a856b905e 0x1144239847106c2 0x92426e86af051e) (w 0xa3e0198187001e 0x20021b0c35d088d 0x1a0433a890f098a 0x24522f3c5210a92)) (q (w 0x1a042238063075a 0x158c2f38549069a 0x20043ff852109f2 0x1bac1e189ba80c7) (w 0xe540318803061e 0x1ff43fd86af096e 0x61c0078249100a 0x18e14784dd0066))))) (q (q (q (q (w 0x24522f3c5630c29 0x1b22d6c5ad0bba 0x204006807103be 0x15842d28183161a) (w 0x10fc078878f0b5a 0x141c25f83ad13c6 0x1b141878a9912ba 0x11cc18a84770a42)) (q (w 0x1abc2388187001e 0x11442f388030ff6 0x1ffc26e880100c6 0x9243fe8033100a) (w 0xce2f089af051e 0x1afa031c3f10211 0x1c3448a4071894a 0x9842d341878a42))) (q (q (w 0xd7409b844c83bf 0xa3e29c803284c3 0xcc1f8c53b0f1d 0x4c3b24033851e) (w 0xd84553428f801e 0x2a9c1b1844686c3 0x13761d386ce894b 0xa3a2eec0330f51)) (q (w 0x6bc27a428f8012 0x12dc35744f589ee 0x18564b9896e8bcf 0x1854311c3c309b9) (w 0xa3c3fd88bd0d5e 0x2c43b246418bce 0x10344ee844b094a 0x129645e86af1362)))) (q (q (q (w 0x95a333c2770bb9 0x188c252466d819a 0xa3c3fd88bd0d5e 0x111a311c6410bce) (w 0x190631185e7071a 0x20cc41784f9030d 0x20fc41b883b155a 0x19041d683c3027e)) (q (w 0x179c1ca88c10a72 0xe2a0c3c6230d5e 0x188c29a81871622 0x61c4618328830f) (w 0x230431186af0bce 0x61c03886d0830f 0x188c35785e7074a 0xbc430a40718bc2))) (q (q (w 0x1c446083cd0bce 0x35c5a341878492 0xf3444284a481af 0x22f2038c18700e2) (w 0x17840c380710a6a 0x14842d687fc80e3 0x169c1d685610a06 0x199c4018aa10b4a)) (q (w 0x2014400807108a2 0x13d42cc418784e2 0x1a9c30c886504b2 0x104450b80cd0d56) (w 0x1c422885c1064a 0x20142b187ff0bba 0x1ff43af8a1684b3 0x2014228856304b2)))))) (q (q (q (q (q (w 0x1ffc238831508ea 0x1c4239828f0ff6 0x1e8c14642598d5e 0x11dc23980330306) (w 0xc01480710d5e 0x15842d2810501ee 0x1ff41d683cf0b5a 0x25741a485070a42)) (q (w 0x200c49d85031532 0x114401984bf04b2 0x61c26888051002 0x1fec23883150ffe) (w 0x1abc23a8473051e 0x3da0c3c9a900e2 0x14f41c98029130e 0x24bc20483cf087e))) (q (q (w 0x14d42b583150642 0x11440198bb50a72 0x12fc238847308ea 0x61e3578071030e) (w 0x2cc55081051511 0x1034019878913d2 0x11cc18a8475150a 0x11dc1e688f308e2)) (q (w 0x1e3a019c6af00e2 0x61c14780330d36 0x23cc1d183148067 0x61c0198bb5079a) (w 0x1abc038847108e6 0x1fec14784dc8067 0x1c4357803308e2 0x14d42948ae2830f)))) (q (q (q (w 0x6940d48b1112a2 0x11445da88b30356 0x1c40c386af08ea 0x23cc18a41878066) (w 0x61c1e68afd176a 0x1c423884730066 0xce2f082490d5e 0x5f408288cd0931)) (q (w 0x61e290889a80e3 0x23920d5c3270815 0x156a124c855176a 0x9662d281cf127a) (w 0x1022147cac10f9d 0x4c3aa42f1867e 0x322192c30105fe 0x91406540c9815e))) (q (q (w 0xd92194c109021e 0x23f440d434986fa 0x2364402843906cb 0x2bba1bec0331192) (w 0xa4208438b8066 0x5ac35e402d805a 0xcc0938438887f 0x134642f8967094b)) (q (w 0x209a1a5c34b0fed 0x5bc37c44dd82e6 0x14a6050860e89eb 0xdf22b5c2dd14a1) (w 0x1d021bec0cd10c6 0x13743a545ad82e6 0x1d040b5871c89bb 0x17760b786e28b83))))) (q (q (q (q (w 0xcc16e8a0f15ad 0x127c4648a308bc3 0x179e019899512d6 0x27822d6c5ad1029) (w 0x23cc50a461584e2 0x1906252873c8c47 0xaec2f081270e79 0x1b22f0c7f508a2)) (q (w 0xa1c52c406d811a 0x199e588893e811b 0x8e1c083890045 0x10242d084ef0ab1) (w 0x17862f088048ceb 0x1f6a33cc3a9097d 0x1a9e019868f8522 0x1cf22eec16b0bb9))) (q (q (w 0x26d2268c7f509a2 0x200c38c86f304fa 0x5a2357c03305ba 0x5a635781670cf2) (w 0x1b3c33cc3a91659 0x122c45d88b702d2 0x22520b4c5e10522 0xd2c08e46af864e)) (q (w 0x1fe43e887630e32 0x1d0a08ec0330fee 0x27e04f871f02d6 0x4760b4811d0fe9) (w 0x10343aa80b30abd 0x103431180f10d2a 0x1fdc5d28641075a 0x265435b88d90cca)))) (q (q (q (w 0x1144019829105ba 0xd2c2f0848d091e 0x4763fa811d02d2 0x5a605f80eb0211) (w 0x476019868f0239 0x21ea106c30b0419 0x97c12c462381ea 0x1a5425f80710ab6)) (q (w 0x22dc281834512ba 0x15dc2d08b11119a 0x8c036819c80e3 0x614146832b0a76) (w 0x33426840238712 0x14bc46b84ef0822 0xb5c4538023050e 0xfb424989030486))) (q (q (w 0x73c33a83ad07a2 0x15dc2d088cd0692 0x474038813d08a2 0x15dc33382910bc2) (w 0x178408e8071041a 0x178408e8071013e 0x156c1e8875c8047 0x140c4ae86951532)) (q (w 0x2334148802313fa 0x4742bb85a11622 0x2a92011c6a70bc2 0xa6a036c2250a5e) (w 0x26cc379411d95e6 0x2ed4011413d8f52 0x25f410f89c08047 0xcc11a88f0830b)))))))))) (q (w 0x125429d822a844b 0x5d4384428d8932 0x1c6216bc5dd0dca 0x265446c8439022e) (w 0xcae01986010e7a 0xeb41958bcf0309 0x1efc146869513d2 0x195c4510046)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14794586003383372562438),(3,1026919682631073927),(6,1026919682631073931),(8,1026919682631073939),(10,80274013634694),(15,161635054706711),(17,8966113035201688485947),(22,14429577351),(23,68915671629080378624761991),(25,95),(37,11677712446),(43,846779544618852499),(46,770203506942501000),(49,7859263322892843270280),(53,130305953980587),(54,460568707343608968540253733000),(56,5132066197314314367882199597506754),(63,9150620989088540139614),(70,1121514516997619865),(71,117659959230615),(79,15033663521),(84,916177787583101432530488442964),(85,134700644655253),(86,64987585052536518210691208),(97,64383048328715367900954771),(100,954879131560116373),(107,963870386016411671),(115,657601420891791393),(116,62871558931738411075223692),(125,1026919683100868776),(126,10551947470165694996494),(131,55314591967526261657600136),(142,11585257889863274291250),(156,102265051635847),(158,7600878297069910720600),(159,8412728724089973891266),(161,25942769225122153660684405521167855158816384720922),(162,100062068129825),(167,121508719665298),(180,7932820613957418115208),(182,247607957051754753504219119631),(188,10201341985),(194,5111781311830436557243762615967918),(195,8633639236378512916532),(198,203417369329699),(200,873790146729820294),(201,873792345753075846),(202,873796743799586950),(203,124804368777350),(204,37480390031619712922959900),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(213,968389382095683719),(214,1026919682631073959),(217,215507903242246),(218,9335169515515353694236),(220,788223404620783751),(226,1035923583082487942),(227,6715403066234830438534),(229,76171514204267911373545639),(231,16712106153),(236,2435231450148756340742),(237,163834346430474),(239,1121523862846365847),(245,626468692609219500911581560987),(246,124806113878154),(260,30225580726326077035724806),(262,1008927827197239452),(264,12618090910408166268950),(265,282270278373146871828672757766),(267,1139544311555612853),(272,1094498968694874259),(274,9150404799259163983904),(275,1089971177462849682),(276,1089973376486105234),(277,133605763907758),(280,921139219441970303187357958226),(282,136351656902713),(285,9335174031210683580598),(287,16644431992),(288,139102986346675),(292,73450766964291902170104012),(300,9187577560622265974936),(304,990912328303599755),(306,136347495702561),(309,828762947891413043),(319,9150125523854927757336),(321,9150409299565357350998),(326,9298253514867490898076),(327,114857250860131281948590109),(331,7505387856700126030729720984199195),(332,1414163272303001642),(333,1414163272303001626),(334,1414163272302936090),(335,12618090910408166268998),(350,139104932520117),(351,11585118260681968443421),(355,1425502),(363,10470228001),(364,5111711970866114490478215791067284),(369,10551929453568162258958),(370,11437373169657520209951),(376,118211594559689),(377,73449401725068866288173190),(378,32040223946946570214768650),(380,599232500292500697545736077446),(386,14794739153262386675778),(391,1135044011537080521),(398,1855549574715605080),(399,194620672491619),(401,299616552193190518950048956448),(402,133603750527158),(404,64078972100324597892792456),(405,343045836853380259990078375812807110393947),(406,1035945575865450695),(407,1035941177416278150),(414,127243279833567804797796360),(419,941344690761965702),(421,15034073121),(425,36573585135079579833532448),(426,37782953631507185939152930),(432,8634067138824709456011),(434,114856586921469712085499964),(435,73148720008353628869181578),(436,1053955576194228362),(437,1053962173263995018),(443,1058448728716075162),(446,69291121026930692871812487467155800087),(449,76473708765685620539818156),(451,1139544861848338604),(453,1116992767172804638),(456,111829881547431942942285874),(461,30226687643574785622474818),(462,842270998598467723),(463,8412670175645416308881),(465,1094495120404373705),(467,8412728724089973784721),(471,2028466291749516060052333485178886),(477,139103322202320),(478,1089990971021189321),(479,3858184104722370473047683692431122950143557650),(480,626464155263016676288922845216),(490,1089990970954121427),(491,981902380739747986),(492,599233709255209296722970951818),(493,1089990970819895442),(495,58639839069354977142194310),(497,116010826260627),(500,309521583849251543470790049826),(504,1892558),(507,123314123386407213708361757),(511,76473708738656327737770163),(519,118210788769875),(521,118211393020039),(526,240188780735823985785763520537),(532,1139531116342124698),(533,626472924144776597936163848386),(535,57128644878783260614418486),(536,1117005967486885977),(537,7416487435122425118868),(543,85771570913311),(545,8154375214670621786268),(546,1711489362825216060),(561,16712007737),(563,1967626492090249233019706968113183),(566,2515266406971510306941989988876316),(573,66196547657538609962229900),(574,1099011913835569335),(575,8412710713539151020189),(580,8412728729037172129949),(586,1135030266232520860),(587,133605361377430),(588,1135028616763613340),(590,12765628834200420605963),(591,53330340937759),(592,8929066404873044705419),(593,5111781311830436381587432015020166),(594,12765561280206010277919),(597,623996742166607659126263726214),(598,76472970648196653763477643),(601,123615100291544634567647238),(609,101711335620639),(611,194621209395299),(612,118211795427475),(614,11806479223652149010464),(615,16242229475),(618,4427691511731091570722),(621,124806650757288),(622,128657893703713),(623,138554371817676),(628,1013426478418354370),(630,626471110534501579180253347979),(632,128108608544978),(634,1008889885857423391),(640,450391852064268298),(644,136355080093896),(645,128108541313192),(647,133605830647955),(652,7158165463545855164550),(653,122408351372412926619615298),(654,118211594313875),(659,37480722275694266527842370),(660,4206308038458818846743),(664,130307833036972),(665,1089998668676251814),(693,1441220604195176480),(694,7707625170971151912696707281289250),(696,13724918087124272185396),(697,7626493056676983223133020365422626),(698,13724936103172250435636),(702,9335147004664445837516),(703,8412728721890346549405),(707,626472622319213121990771024044),(708,1117027414004367540),(709,76171514069136283052466355),(710,1135043461982617780),(713,5132014196578408429393584810639514),(719,2435123350013602775046),(721,62870083174197565844455560),(726,123159932780577),(736,119857237147681),(737,28991799358),(738,14351864145614343323654),(739,13651153631026661179442),(740,9298276039463032750258),(741,213311967100962),(742,34458075469069042502090770),(743,14942159955973048975366),(744,15089733908562725388294),(745,224856839192610),(746,3449143),(747,3481969),(748,3514655),(749,3547451),(753,73146875099735434166681735),(754,102816485294234),(755,309521583406471126811574272031),(757,3514653),(758,846779546028187787),(759,3383583),(761,1117015865104793657),(762,3547423),(763,216060746170402),(764,3911160132179350274058),(765,1139531114798727325),(766,76171477315281164759916679),(767,222108060123170),(768,1491007),(769,162184676409378),(770,1099011915244781735),(771,708167594684214036332414230542),(772,3579091739247529934880),(774,1012729857055509386751004598306),(775,4206308038458818846738),(776,14315123807345938333762),(777,86441553801710807428620317),(778,14020646961052125724729),(779,133605831188693),(780,3547447),(781,1013430876330262673),(782,423371354281492506),(783,37783396492988639789695036),(784,9150404784419448447030),(785,118210990366855),(789,3547457),(790,3252597),(791,2028448957264014187361744988487686),(792,14647165200672710262850),(793,3318099),(794,14942313105852063088706),(795,80273610948638),(796,15052993570294320398402),(797,1035908187906162790),(798,4206308040108220506130),(799,86441553801713007995387935),(801,136905573933257),(802,134702725243050),(803,3187027),(804,702641815480746012),(805,3449175),(806,3514711),(807,517249969341432039186687935647780430217282),(808,3416379),(809,1094478076094660755),(810,3514715),(815,1116972981198831736),(817,28723388447),(819,136905574105288),(822,11437661403332273954866),(823,601707171482019217629267410998),(824,3481959),(825,113259898478623),(827,3416427),(828,123708548259985),(829,3481963),(830,1094478076094898346),(831,10551929453568162258970),(833,1121529913046163637),(834,11585073225236054728730),(835,7674750867052342616200),(836,3416435),(837,3449203),(840,103366643761299),(842,15705358563),(844,1693419988130259032),(845,1859759),(846,136355885244595),(847,136355885326525),(849,123708749971630),(850,9187573049875947495624),(852,133605831123122),(854,851282596369686674),(855,118210990121095),(856,123709823754443),(857,76472970792326687394119834),(858,28454928446),(859,28723363902),(860,122408203798455938494070850),(865,1094477525197996179),(866,9298280542513307353309),(884,684627416971264024),(885,76171514204267914326606024),(890,4462655056206179551408873255616652),(894,810742502202212376),(897,15436898511),(903,1103514961828012178),(920,7708172398800109287982643586490397),(921,1135011021960085660),(937,873796744135131270),(940,819735405792378934),(944,1693419988130267197),(946,113259496685702),(947,963850593868234838),(950,1008886590141939808),(951,37783396497499936804028478),(952,9003105606939157643476),(954,120406858768467),(956,4464575988282283245624),(957,8929174493463661822102),(958,11806195462790361382941),(960,30226724537062932370325538),(962,1134987379708313724),(964,1094498968963571890),(970,1094498968963571893),(971,73450582456316567458594962),(973,96218408665131),(974,13208386729564038815782),(981,963870386016215063),(992,9150593984536695742522),(1006,1053965466496508000),(1011,16912867452),(1012,9298001285247925452954),(1028,14362001441),(1033,9298167937122211668057),(1057,1117021365884239977),(1060,6752197464743073595478),(1063,981870491076845706),(1066,133605361377478),(1068,196819561537571),(1069,2629919),(1071,10551947470165694996502),(1072,86447346669393527331102742),(1074,3449209),(1075,36574286084318489246892064),(1076,36574286156376083284820000),(1077,8264979067335235330075),(1078,12215238719),(1079,8486484160886587252763),(1080,28413114347620815381717014),(1081,3468267126628559273998),(1082,27716730939),(1083,27716730942),(1084,4464580491881910616120),(1086,3579091737048506679328),(1087,4464634535077439062072),(1088,34760565381074805980643366),(1089,4464634540025644253246),(1091,100617260548153),(1092,1094495670428688586),(1093,4612167960768430080062),(1094,126450683093025),(1095,3468267139824309649430),(1096,792347517355601882278124781600),(1097,101167352135703),(1099,8486470661089399062662),(1100,15033565217),(1102,8965991420966902775942),(1103,1396182408629731366),(1104,76171477315281164759933111),(1105,118211527385238),(1106,1103514963975757970),(1107,139104596893867),(1108,86441664356061815668711446),(1109,1139547611231568050),(1110,1139513522008596634),(1111,4612208486017445126173),(1112,30226244885683271100694562),(1114,28186492990),(1115,9335079445721964413122),(1116,1139531116141191322),(1119,107214867234971),(1120,14765744323),(1122,9335079443522806939842),(1123,9150593984536427307062),(1124,3416445),(1125,16980418748),(1126,139104933011640),(1127,133606032556210),(1128,120410953146515),(1129,6752183951195412414550),(1130,14430003350),(1131,1139547611231699122),(1132,3416411),(1133,139104933011688),(1134,990912328639307915),(1135,8929260079443331440723),(1136,138548934582331),(1137,1035930179346415677),(1139,516126),(1140,1612355193964904486),(1141,1053905541636317214),(1142,1089999759597133854),(1143,8634085096041432768608),(1146,67962582269071984779177599206112215050),(1147,1035930179346415643),(1148,16711983288),(1150,1711436585058926652),(1152,102816753819802),(1154,8458366497383650343857979038072858),(1155,1135043453391888414),(1156,1117021357562339383),(1157,1026919682631098536),(1158,1711436585663029340),(1159,1630371791766306890),(1160,136353267761209),(1161,1042418959786412277014991396902),(1163,1878064824006098994),(1165,76472970792326687528386754),(1166,986406529451647123),(1167,11437499272096421175334),(1168,1666430276136091730),(1169,123709354000541),(1170,1134992874514653275),(1171,14698438810),(1172,6899906540717149864070),(1173,1135020363916157043),(1175,118211393167510),(1176,1094495120404332698),(1177,3449191),(1178,8412728729038447247554),(1180,119857236893723),(1184,73450729886136376067539078),(1185,8486326530506415587462),(1186,68917073721255861844885649),(1187,1135044011537268948),(1188,4612167955270737575996),(1189,1094477526070509718),(1190,15101173920),(1191,1094477526070542490),(1193,136905573867689),(1194,1139539913039519898),(1196,1094498968963555482),(1197,1139544861244612796),(1198,128107534688406),(1199,120410617782426),(1200,851278746333962378),(1201,86441406115155582617075737),(1202,1094498968359362743),(1204,37783396492988639521259576),(1205,3579091739248066805792),(1206,3468402267056396288026),(1207,70730278001252019864174786),(1208,11806479191216153165853),(1210,1950092727538876448),(1212,289708195437664667597495836706),(1213,134706416558269),(1214,1099011914909311159),(1215,101167351095319),(1216,1657384043413250121),(1217,13872514559911175979064),(1218,3468267126628559306774),(1220,1612355193965133894),(1221,1396146674501828630),(1222,1396217593001820182),(1223,36272091640017462015500322),(1224,61057026490673648194666635),(1226,27918057534),(1227,37782510954694209008042013),(1228,1139531665762648237),(1230,423371354281426970),(1231,25569247294),(1232,4612208495364099768382),(1233,1666466560019808338),(1234,13651113095330943262770),(1235,9335174031210079281335),(1236,1925326),(1237,423370803921633306),(1238,202324166148200),(1239,235),(1240,14430126215),(1243,7674606722724322705543),(1244,133605092679827),(1245,8486470663288825381058),(1246,599233709292125307270466224332),(1247,12215238750),(1249,1121529913046376658),(1250,1013427028308377744),(1251,1058466323049701515),(1252,1139544861848600780),(1253,15906644173),(1254,15772074078),(1256,1121529913046130869),(1257,113262181187611),(1258,1441184869798633497),(1259,1139547611231781084),(1260,62870046267194771252543623),(1261,15101198369),(1262,1058469622188753101),(1263,13208332681418425622535),(1265,133055739748507),(1266,98967590600734),(1267,12765561280205473407007),(1268,9298276039463033012434),(1270,76473487157030168680571050),(1272,12765709898993713274909),(1273,12765845008632473411666),(1274,9335169527061367455956),(1275,103366642786331),(1276,101167352135815),(1277,995415378779332754),(1278,9335079443521531822237),(1279,7416311777694326096007),(1280,1139544861848338603),(1283,1089990971021230278),(1284,931043344219167655751412547668),(1285,130307833036971),(1286,118210789040281),(1289,1630361895557636173),(1290,69823878766432928606552258),(1292,8966104026352293486731),(1293,139104597278893),(1294,986391685037965469),(1295,1135043461982617789),(1296,1089975025887764626),(1297,8929066404872709161106),(1299,819734302857355287),(1300,1058449279075721355),(1301,833262149740863630),(1302,8929215044004330766538),(1303,114861825377949682839814200),(1305,139104932905173),(1307,1089990971021205705),(1308,1089998118048161993),(1309,14429085719),(1311,134156727894211),(1312,1135043460975263849),(1313,1094477526137757862),(1314,1099011912761753775),(1316,37481017459632091525709858),(1318,16712106041),(1321,990912328638898323),(1322,1139539913106481325),(1323,9150566928848098377817),(1324,968375087236792473),(1325,8929070911221921120426),(1326,1090000867967975594),(1327,8412728714190879137937),(1328,4280162592940142247998),(1329,6826115058623392628870),(1330,1139539913106366621),(1332,6752269527285920612497),(1334,8634062630277010899082),(1335,968374537145409671),(1336,8966176069101918019757),(1337,1094498968963309715),(1338,1135040160829743221),(1339,9298172442926768193692),(1340,130306826453197),(1341,1094478076094898330),(1342,8486321992267675230262),(1343,1842040973782655010),(1344,5132066197314388150353245138157755),(1345,51989713904173907562283144),(1347,15100805213),(1348,968389380820631698),(1349,788223404419457159),(1350,990912328102027403),(1351,7416311777694326096017),(1353,1139547610761617589),(1354,599232500292500700848365093064),(1355,117112015798416),(1356,8597218684474540802242),(1357,1433630),(1358,8929061902373466005673),(1360,1121514518809747640),(1361,123709756276893),(1363,8634067138824709456076),(1364,13651113095330339184727),(1365,1139540463198101692),(1367,8412557571359201657000),(1369,8412526040113757872262),(1370,1135041812513841332),(1371,101167351849095),(1372,1693419988130259000),(1373,1099011914909573335),(1374,133605361377415),(1375,990912328102273181),(1376,1711436585058926621),(1377,68915671624569631903293594),(1378,1094477526137757831),(1380,136903225057464),(1381,842270998262898835),(1382,1878064824006230066),(1383,3689592037711708176390),(1384,698140964632444958),(1385,120410617364555),(1387,4929066278123741773621262914387994),(1388,15503015966),(1389,62476251402708054862894843431422951458),(1390,11437499272096421175318),(1391,1121521114201645228),(1392,1139513522210095258),(1394,846779546028318867),(1395,139104932503705),(1396,113261778665640),(1398,981870484633411611),(1400,1035926881885814886),(1403,6862891406993494630427),(1404,963872585039691799),(1405,222109201014823),(1406,1094495120404390089),(1407,28454928443),(1408,11437373169657520111647),(1409,1842027227270045730),(1410,5111781311528204629397266617581624),(1412,7158178974346951868550),(1413,7932973744041330139274),(1415,63),(1416,2040037),(1417,126454038577185),(1418,138555110088899),(1419,123315045737123898500644930),(1420,1657384043480326221),(1422,1914089222441812010),(1423,309521583849215517422550155298),(1424,117570471193471488694116358),(1425,4612167957469895024682),(1426,123708950970513),(1427,68917073694226017743511697),(1428,8412728714191080497297),(1429,8966135553199758000274),(1432,96218677100583),(1433,8412728724088966873233),(1434,117570471175457090184601610),(1436,8412728728488221728962),(1437,921139219441970303187357696050),(1438,1139547611231649980),(1439,108211921663782136115421222),(1440,1753174),(1441,8195009592078595304595242908794914),(1442,950361788171845811),(1444,139103322202272),(1447,34760565381074806249078826),(1448,103916131229862),(1449,931039112868096016611281748041),(1450,1693419988130259005),(1451,123709823328401),(1452,11806461176817912307744),(1453,1116992773615460380),(1454,113260167667773),(1455,1747451634826797090),(1456,136902688047273),(1457,626472923997202636549723193513),(1458,1121529362954821816),(1459,76473745663672971553325268),(1460,206716307021912),(1461,68916815309192502525001883),(1462,136351656837177),(1464,8043744286519219970071),(1465,29319919523410516331724826),(1467,119857237680263),(1469,986401580642427014),(1470,309515236545922659105995464738),(1471,6863008500583537827867),(1472,986401578629161094),(1473,62870046285209169762017416),(1474,4243174508307478405146),(1475,6604614473612960137271),(1477,128656685899885),(1478,1842027227001577506),(1480,113260167438369),(1481,111829881506892948957519927),(1484,113648177664765879021682744),(1485,837755302261809179),(1486,9150566947541339070491),(1488,9298275989428407902297),(1489,708163969013839111175342112800),(1490,871584748658466979382133751840),(1491,138554170261613),(1492,14020660531782042222652),(1493,626472924476817994559859818664),(1494,168800160878671465421519274137336574099488),(1495,8965959893569615552647),(1496,66800715464475091397607563),(1497,9298140900131283918875),(1498,1761475),(1499,8043618171433854951451),(1500,708167594684214036332414230550),(1501,4612208494814343954494),(1503,9298212923639857995875),(1504,34714767393885933318021884050347961804440849514530),(1505,11584825526706189361181),(1509,56524034363538295227605134)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2574537,get4 s2574537 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2574537 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2ea21a4cb5d1009 0x2612249c033133e 0xdf6019899506fa 0x45c39689490e4d) (w 0xdf6019838b06fa 0x1d443a5899f1581 0x180438c803302d6 0x18041a4837c89a3)) (q (w 0xfcc3df847d09a2 0x8c228832b07da 0xd260b587368657 0xcac1bec5370455) (w 0x1cb2195c499092a 0x2c3c4ca44d182d6 0xb1422883651192 0xcc19588210e3a))) (q (q (w 0xcae24a849906fa 0xd9638c89f10e79 0x71a1bec0331329 0x6840ff850b03be) (w 0x19c20882ab05b6 0x2ddc09d832f00c2 0x15ec11587bf0fd2 0x26ec1e886670aae)) (q (w 0xcac24c8023051a 0x77407d41df892a 0x1474544422b8436 0xbce2f682f2851b) (w 0x4f63fb84310279 0x8ae157822b0559 0x252a195c033058d 0x64a0e1c1c301ea)))) (q (q (q (w 0x19f453d80670256 0x1f140b987368863 0xab446c89f2892b 0xcc24982b5132a) (w 0xcc29d82c689df 0x14be09581968a3b 0x20143ff8b8b0a25 0x4ac0c982aa8af7)) (q (w 0xbce2f682f3113a 0x20aa297c12f0a5d 0x6f413345dd8fba 0x1d920dec21f15be) (w 0x12a2f0c12f0256 0x2e1c20845ed8066 0x122416f832709de 0x11443fd89110f52))) (q (q (w 0x1efc17985fd0066 0x1a5430b89e9075a 0x13be01181df0a3a 0x25f4249c6010925) (w 0x1a5422882b50d3e 0x190427782c68c83 0xcc011851d0f7e 0x5ec04289d889df)) (q (w 0x1a542fe813d0d9e 0x52425184928c83 0x114432082f3056a 0x77c4f487bf07a2) (w 0x12441c483810046 0x147434a861709de 0xe240c289be8713 0x147434a86170f7e))))) (q (q (q (q (w 0x6163fa80330046 0x804138866d12b9 0x17542ad85a50b42 0xb7c4d088b50ac2) (w 0x253a1c4c0330f52 0x1d942f0853f03ca 0x2e2c1c486230442 0x2c442448695100a)) (q (w 0x14740c280230f7e 0x64a1c4c45103be 0xd2c4b5449383ca 0x232434089810c9e) (w 0x1ea416f899510ee 0x1f444028b8b0ffa 0xdb401987f70ff2 0xe2434a86170922))) (q (q (w 0x152c28e81850b1e 0x124c159418588a2 0x87c53784310292 0x1efc0c28221058e) (w 0x147434a802303be 0x244a0a4c5370066 0xfb44dd418584ee 0x5260a4832a83bf)) (q (w 0x12a011c0230f7d 0x88601982df0a76 0x46c08c834f0c5d 0x15641d68439086e) (w 0x16640d8856107ce 0x1ff43bc84f9030a 0x219446c82210d2a 0xb7c19888b5132a)))) (q (q (q (w 0x1ffc48887a9116e 0x1fec3fa88030e32 0x11443fc87d10ec6 0xefa08cc0330292) (w 0xce421188d901b2 0x25ac4ca898516e6 0x1cf408b80330c12 0x1fe43fa88030e32)) (q (w 0x1fdc3d48b910fee 0x4642a5845107f2 0x14dc02541198c02 0x14dc43680330232) (w 0x1abc17941198232 0x122c228813d0f1e 0x8c16888cb13fa 0x20a208cc1490232))) (q (q (w 0x5143d7411b84ca 0x5e427a8742827b 0x5e6019896c828b 0x8342bb853b0ccd) (w 0x12c0a4811900e2 0x136c5d5404b8066 0x2734300804a80e3 0x4bc0a8404b8066)) (q (w 0x1abc0818105032a 0x235c12c822312ba 0x23341c3869503ee 0x15dc16885a10a06) (w 0x8ec34d89be8207 0xb4446589fd0206 0x12342458a810066 0x8c08c804b091e)))))) (q (q (q (q (q (w 0x19c33e404b8292 0x1a7c141806794f6 0x1a5429f897d14de 0x8c10f83f907e2) (w 0x26a402589b90096 0x4661678a708207 0x136a0c2cb0f05dd 0x19c16582cf037a)) (q (w 0xf444d381c3032e 0x23320dec57708fa 0x6f434a811915be 0x12c0818023134e) (w 0x1afa011cbb50292 0x77c54a404b887e 0x200a081c0231376 0xcc0af411994ea))) (q (q (w 0x57e01981628293 0x12d20b1c0330801 0xcc25841bd8066 0x58601981608387) (w 0x10ea0b2c03302c9 0xcc21c41f78066 0x88601984ae841b 0x101a11dc0330809)) (q (w 0xcc20142598066 0xa0e019843c84cb 0x25aa163c03310e5 0xcc4b442df8066) (w 0xe2601988a885e7 0x21da1dfc033111d 0xcc43f43f18066 0x100e019876e8803)))) (q (q (q (w 0x22d2202c0330b85 0xcc35b44078066 0x10de01986b48863 0x261221cc0331355) (w 0xcc398443b8066 0x11f60198874887b 0x222a246c03310f9 0xcc440448f8066)) (q (w 0x128e0198a608923 0x1822191c0330645 0xcc44144af8066 0x12d601989a08963) (w 0x187a277c0330c0d 0xcc30e44f58066 0x18060198ad68b87 0x2c8a303c03315fd))) (q (q (w 0xcc48246098066 0x187e0198b4e8c3b 0x2dca233c03308cd 0xcc4ce46418066) (w 0x19b60198ba48ccb 0x2e1220ec0330839 0xcc5d646758066 0x1a9e0198b048d1f)) (q (w 0x2eea35ac0330ef1 0xcc5dc46b78066 0x1cc601988788e1b 0x1fa39fc033132d) (w 0xcc1a9407f8066 0x1d56019887086a7 0x40a019c0330781 0xc0451f4103926a))))) (q (q (q (q (w 0x1eac06b87348603 0xf0645f892681af 0x20143fa83b506c9 0x2d9425b43658fe6) (w 0x52442f8af68ebb 0x1dbe2c183868ebf 0x1de60f281371795 0x142a3c7c45111f9)) (q (w 0x4540b0479992ba 0x1eae0998ac28f47 0x29e1f080a70c5d 0x15b2317c5f50809) (w 0x1f6e1f886a105d6 0x13023eec8c906f9 0x110c52e47df8302 0x1f8e10e8aca8887))) (q (q (w 0x1fbe09a80b514d9 0x6423c7c2b50f1d 0x9b413481bf043a 0x1ccc0d081c6900f) (w 0x1cce1da8178838f 0xa0a406c64d053d 0x90c2dd480f876a 0x212a2c1c5830b4a)) (q (w 0xa24485482f898a 0x11d44de42898516 0x122c0bf84ba9067 0x1f565da87d4906f) (w 0x8321eaca9507a9 0x23142dd420d876a 0x1c343af87c29077 0x1d7e2eb84368e1b)))) (q (q (q (w 0x20fe21080d504c9 0xefa428c16f0875 0x117c30e48578416 0x218e0b7896290bb) (w 0x964436c64d0861 0x21ce3ee85ae90e3 0xb34177816b0e31 0x2c3c1be4875856a)) (q (w 0x21e648b837c90ef 0x25d4202487b876a 0x21fe01c809a90fb 0x27601c81670139) (w 0xfe01f80ed020d 0x522083c4570385 0x19ec21b485b90b6 0x21ce29088729103))) (q (q (w 0xe1a441c1130875 0x89a442c2b50ac2 0x19e445b488b8176 0x8bc2e6488f96ae) (w 0x16ec2c0813e8b9b 0x11445ab4895896e 0x1dbe0d3876e9137 0x16e2454c56116a9)) (q (w 0xf5a2dcc2cb0c8a 0xf5e1f684410172 0x19163a08b7102c9 0x12ea459c7dd0b65) (w 0x5b414e48b5926a 0x10c42ec843b02c2 0x5b616e837d0ca2 0xa7620a84190c71))))))) (q (q (q (q (q (q (w 0x22ca20cc469095d 0x158c25a48b38576 0x40e08184b69177 0x22f6587816b0ef9) (w 0x98c3a9806103fd 0x18415948c381da 0xbba465c1e51456 0x220428b485b90b6)) (q (w 0x22060b587268a2f 0x1c4a472c2770f99 0x23c6384871d13ce 0x2c3c3e185c11121) (w 0x23c408b81f68b83 0xdf431588d90b82 0x1caa2e0cb0f080a 0x82c21c489182d6))) (q (q (w 0x16bc1f5857091b3 0xfc435082bb1166 0xa6c15b85ca91e3 0x2d7a479c15d166a) (w 0x23cc21d83bf1642 0x23ce20285db0412 0x2afa02bc0b100ad 0x10408648fb8902)) (q (w 0x23fe0bd8a8e8083 0x542424c0ed1091 0x2a5c3ae49038256 0x169c28383df0dd6) (w 0x694014825f043e 0x14f40408061001e 0x334163873c8053 0x20444c8b0f00fa)))) (q (q (q (w 0xc342c540618116 0x14ec12f85a70a16 0x22c29d80288117 0x14f43b2402980c2) (w 0x22e10e892900c3 0x1ffc3fe83910fe5 0x20920d2c7f51002 0x2ad42d2458b91de)) (q (w 0xb7c3ba826491df 0x1cf2325c4070c96 0x51429e83d91106 0x3b4066821d043e) (w 0x2c3c2f6853701ea 0x1a2c0d247758116 0x14dc29e853b080e 0x3d41008b0f0bda))) (q (q (w 0x1dd610f87750116 0x14f429d8a6d0349 0x1a2421d81130bda 0xe544ed8b0f10ee) (w 0x14f45c543958a92 0x2c3c3af83950bda 0xe543f385ec872b 0x23bc58780cd0402)) (q (w 0x169c27b808b01ea 0x85412f8775043e 0xe5454d85ec872b 0x28cc09f4395961e) (w 0x11d4243836a827f 0x14fc09f8393096e 0xb3c4cc413f91f2 0x1c45b842b06d7))))) (q (q (q (q (w 0x2429985050a06 0xdae243836a89ef 0x121e24389cb0b79 0x121e24382a103fd) (w 0x122c0ee813b055d 0x141c25b875d000e 0x28cc18a88331592 0x4fc29e84870b4e)) (q (w 0x87410f839509ee 0x2adc0048263042a 0x1dd447c803101ea 0xc64d7808b04be) (w 0x206a045c12f1585 0x1c9a09fc81d134a 0x4fc08b8729134a 0x1c9408b8818872b))) (q (q (w 0x21dc21d8689072a 0x131436e4395961e 0x154c1da813e890f 0x13de2da8952827f) (w 0xa422684ad118a 0xc00783df00ca 0xc43bc8031026e 0xf6a282c25f11f2)) (q (w 0x14ec54c453387de 0x14142d285a70a66 0x3e4007825f043e 0xcac10e80310006) (w 0x141646183de81f3 0x79407c800f0006 0x16d658785ed0062 0x794131802903fd)))) (q (q (q (w 0x1f416340298062 0xb4404f873d03fe 0x79413180cd0b6a 0x2c3c2f680290062) (w 0x59c1ca873c84c7 0x14ec28385370d66 0xb444bd84ad0976 0x3c06682010546)) (q (w 0x17b401488f90062 0x16944528561161e 0x169c10f821d01e2 0x141412f80f904c6) (w 0x3e458785ed03ca 0xa6018800f0006 0x7e2018c1e90885 0x14f42f640f983c2))) (q (q (w 0x23b4566887683d3 0x7a20fcc74d0e92 0xa60148263961e 0x3f21cac865080d) (w 0x2c4459940fd8c5e 0x12b622b84668887 0x14160e489011215 0x169a2dac17f1649)) (q (w 0xcdc2a4462f850e 0x25fc2e143378666 0xa413647298876 0xae0158bae8e9b) (w 0x1d763f181ef00ad 0x219a339c6730e79 0x136c467475f8842 0x87c4a781ef0a0a)))))) (q (q (q (q (q (w 0x25920f7c2430392 0x64e0c9819705fe 0x259202bc67d00ae 0x1f8c05a875d03da) (w 0x7bc53d41ed8016 0x7be10f826904de 0x143c34d84f31281 0x140f6826f03de)) (q (w 0x1a6c2f641ed843e 0x22bc39e44db961e 0x1c6416787f5100a 0x19f455985e116f6) (w 0xcac0fd81bf0a7a 0xeb42b084e1048e 0x72426d89650ab6 0x87c137826903de))) (q (q (w 0x2dec1388ac48393 0x217431287f510ea 0x5ac0a485f10bde 0x2c3c38c88050e7a) (w 0xb343f48113056a 0x7a40d382cf043e 0x712123c0cd161e 0x2d441808a450c0a)) (q (w 0x17b20e2c1a30496 0x64e4a7819303ca 0x17b2180c1e90ec9 0x136c2ad84e109da) (w 0x91c587812f05b6 0xc040e4821f038a 0x2c3c0c981ed161e 0x1d7c401419383da)))) (q (q (q (w 0x1fcc2b0828502de 0x2914574873d0de6 0x9c4121832b0a7a 0x2456280ed01ea) (w 0x2c3c15a82470326 0x1bca0c9c1c9043e 0x2c3c29e873d10a2 0x3b453d8113019a)) (q (w 0x7240c9806700ae 0x20ca02bcb0f0bda 0x27b20c9c475112a 0x282c29881c5834e) (w 0x91e34e89c88393 0xc0618685811075 0x99a0e1c41b0385 0xf0c35944e18e9a))) (q (q (w 0xa1427044f3861a 0x10a404f41bb8376 0x17be1688a1c8bc3 0x15f2302c5770ab1) (w 0xb84431457d8622 0x1d7616e87a28e9b 0xd82180c3130601 0x2c3f7436191ba)) (q (w 0x1dd616e877c8ebf 0x26ea279c31309e5 0x2c443624779976a 0x1df65da8a988d8b) (w 0x1a920f5c35b03d5 0xb743aa435b861a 0xbee17d85928d4b 0x17e20efc30d03bd))))) (q (q (q (q (w 0x2c3c20245938316 0x1d5616e88b28bf3 0x119a0e4c1c909bd 0x5c420e446785ba) (w 0x29e17b80a682e3 0xc217bcb110dd5 0xc2418040319452 0x10762c7807e8603)) (q (w 0x77a189c31306b5 0x2c3c5d141df8612 0xb8617085e686b7 0xe7226fc58f0d4d) (w 0x17cc55c439d826e 0x9dc39a45e7904a 0x13c00d82128d4f 0x19fc58082e50582))) (q (q (w 0x17d430c82ef05c6 0xed42e342c18c56 0x1a2409f88de8dd7 0xfc4330413f90f2) (w 0x1f8e58782de8f47 0x552336c7a30cd9 0x9f43e642d985b2 0x49c3df47a38dde)) (q (w 0x5823f3c73d0fea 0x157a277c4ef176e 0xcaa3f7c3d10446 0x45c38841b7836e) (w 0x84e11682129037 0x1d3a2f3c5e71051 0x23943d2481d8d4e 0x1d2455c874e9077)))) (q (q (q (w 0x1ff455c880290a3 0x7d44eb485d9222 0x9dc2b541f5967a 0x219e22b880490c7) (w 0x1f3a43ac0eb0179 0x220e4708713058a 0x1d22433c8670fe9 0x67244ac7b501c6)) (q (w 0x14dc2f646238c46 0x22be1b18a18914b 0x1d4c05881970abd 0x26c41b1840d0896) (w 0x22aa1b1c889079a 0x164a05bc0b9016e 0x1d4e14d829900aa 0x22ae372827d0e9d))) (q (q (w 0x47638482b90239 0x10320a1c3390285 0x2d02459c9b115a2 0xb5a461c41b157a) (w 0x1f7456048cf85a2 0x1f763ee88fc91bb 0x1d2a46fc0bf1205 0x1c2422888e711ba)) (q (w 0x1cec45b87510912 0x229647388a50e8e 0x1c8a46ec2870b49 0x239645288e182d6) (w 0x4223a3c8e10e8d 0xfc2122c10f048a 0x1c5c45b48e1961e 0x22940b5848b0e46)))))))) (q (q (q (q (q (q (q (w 0x23b65768bb691cf 0x1c620e7c577039d 0x9c439448ef8572 0x1f7e1d387de9207) (w 0x10c2482c16b0e2d 0x289c21d4913961e 0x245e5bf87ac922b 0x26b248cc1cf00e1)) (q (w 0x79c19549298a3e 0xc342c489c883cf 0x21ec400492d8616 0x1c9243dc7f30fea) (w 0x21ea49bc72b0962 0x1034587820103d2 0x1a4450d85610a66 0x16f40f882ab0052))) (q (q (w 0x188c21541e9859e 0x7a446081370326 0x286c1b581a90b02 0x7c4157869114aa) (w 0x25ba0c9c2cf0b7a 0x29541b58447071a 0x16f40f882ab0d3a 0x12dc2c48309059e)) (q (w 0x7a60d38a1b0326 0x2c3c351853d10f5 0xaac100856106d6 0x16f452a892d03e2) (w 0x69c50d8193059e 0x14ec35141e983d2 0x26c4204838f065e 0x1a7449684b703d2)))) (q (q (q (w 0x286c1b581a70326 0x16f40f882ab14aa 0xc41b34193859e 0xb3c1b5852b03c6) (w 0x3e2018c19308ea 0xabc09d82cf00b6 0xb3c29f8ae503ba 0xc40c984750916)) (q (w 0x334206403184c6 0x5ac399843b0fe6 0x1cf438c87f51002 0xabc1ed8113161e) (w 0xb3c01881f10d22 0x11d4241848b08a2 0x21e2018c2630326 0x2c3c1da873313ee))) (q (q (w 0x64c2b08451059e 0x16e018853b0f22 0x1e4407ccb0f0e65 0x16c45382af0226) (w 0xc429d8451059e 0xc429d879f0326 0xc429d84750f26 0x28e445b405b8326)) (q (w 0xc429d805b0f1a 0xc60c984750352 0x16f424584750275 0x19c53d81ed03e2) (w 0xc616780310cfa 0x16e3a784210dc9 0x64e1b783750a21 0x73c588824300e1))))) (q (q (q (q (w 0x1032038cb3d119a 0x13143e441a9878a 0x29f43db41cf8f96 0x7a620d848c83c7) (w 0x24d20f8c89d06ed 0x7d403842438cf2 0x1b7c3ed86e080e3 0xcc436b86cb0d82)) (q (w 0x1b34244848b08a2 0x12c44c8b0f0db2 0xc261d084b883eb 0xcc61da81270505) (w 0x205c41a8aa91015 0x1b821b3c4d909a6 0xdae36986df0dd6 0xdf21b7c90710a1))) (q (q (w 0xe443a5413f827e 0x1d3a1bac7490e82 0x178a1bbc70502de 0x2d40f7437d800a) (w 0x87c4b28b2b0172 0x12ec4728944816b 0x12c0b38679097e 0xb5c078809f05ae)) (q (w 0xe36044832a83df 0x21fa1c7c16b0c91 0x22d21d0c3a5010e 0x2c9438c44098cf2) (w 0x108604f804b02ce 0x111e25785450ea9 0x10da200cb0f0801 0x106c35a4483961e)))) (q (q (q (w 0x1fa4480810a8a23 0x1fa2295c0b9015e 0x2f629580bd0182 0x30613d85951781) (w 0x198411085411175 0x8cc2e9422187e2 0x8b45a1452b8b5e 0x146c295852107d2)) (q (w 0x12c42cb84ff162e 0x158c38a870b0e42 0xfc4350869708c2 0x302295c4070d16) (w 0x1a04350852b084e 0x1c54385872107e2 0x1caa295c4610ac6 0x29fc43942f385e6))) (q (q (w 0x101c34580a9063e 0x191c1f886971572 0x2c5c28d86110cd2 0x14ac179841b084e) (w 0x1c84492846108ca 0x158c2d487150e16 0x2d0a179c71f0e56 0x166455c83e9045e)) (q (w 0x149431a80c10ac6 0x22ec34086a10d16 0x1c841f8840709ea 0x158c35b87150e16) (w 0x109c1f88697045f 0xbcc38f872b0846 0xfc4110831c8a37 0x158c38f82f30a36)))))) (q (q (q (q (q (w 0x277450a42218e56 0xecc1d8871d0e36 0x19ac18f84a3075a 0x8cc1f485d307ba) (w 0x1c5c39184f51176 0x1c9c38a870b0e42 0x166c2cb85630d6e 0x24dc1ca85630962)) (q (w 0x8ce39585630442 0x1af2179c4ff0ec1 0x1c5c3918a770812 0xc740c086bc863b) (w 0x8bc1ee84250dc6 0xfc427a869705e6 0x1cac2b185a90466 0xe9438c422f8442))) (q (q (w 0x8bc22884b70d7a 0x9dc17242218442 0x1ab434f855c845f 0xbc617887788467) (w 0xb742e9869311e1 0x170c0ad825685e7 0x18ac13982030ad6 0xaec16e84050c32)) (q (w 0xafc093846a82b7 0x18e410586850732 0x176c2e982f30cba 0xdcc15d82dd080a) (w 0x200a15fc15b0eaa 0x18e427d88450a72 0x21cc1f588390fd6 0x14843aa82dd0576)))) (q (q (q (w 0x131426a431d8f9a 0x19ec18e83031426 0xbcc2e987550c0e 0x20e43bf87cd0a42) (w 0x123c15f874e8607 0x20e43f5877f0606 0xb7415d887307d6 0x1f3442585210eaa)) (q (w 0xafc0ad874e857f 0xb4433e415b8f9a 0xb760bf8b28857f 0x144a11fc23f0f41) (w 0xc8a181c18b031e 0xc762a18545163e 0xc8e2458b270979 0x106443e85eb0285))) (q (q (w 0xe5623484310e7e 0x34c21d829504ad 0x20021d9c4050c32 0x21f21eec79f0a7a) (w 0xa1c13443e984ea 0x77401881c4880b 0x21cc11b887c8833 0xd4a212c5d314fe)) (q (w 0x6fc20e44698836 0x25e2235c53b04da 0x1cc42cc83390846 0x1894203886505de) (w 0x70420e42ef87e2 0x2c3c1f441c1837e 0x21f414a83be87d3 0x1e3c15744bd8876))))) (q (q (q (q (w 0x144c1a681d5089a 0x12c226ac521121e 0x158c43944b1961e 0x146e57e89348a27) (w 0x1662295c48b0975 0x18542b5453b85da 0x98c379453f8576 0x146e28d80228a83)) (q (w 0x160622984550c21 0xe1a2c4c78907b9 0x34c2a045878b0e 0x10cc01380488b2b) (w 0x112a024c40b021a 0x157c1ee410d88ea 0x157e23a88c08817 0x1de2104c2090531))) (q (q (w 0x25522cdc2ff060e 0x23e45b141eb83d6 0x185636183dc8bc7 0x2c94204802316ad) (w 0x5ac21046238faa 0xc3424c87de8843 0x16c456c85610cce 0x226c1f886a11582)) (q (w 0x223c2048751058a 0x1d1c58787090e76 0x59c04f804b05ae 0x12661fc86228813) (w 0x1cc2204c4210811 0x13fc20f85b185da 0xb141f886a10ada 0x1d3c44787511136)))) (q (q (q (w 0x1cec3a287390e5e 0x126440484210e12 0x12c3a38167161e 0xfc6204809f05ae) (w 0x10ea204c4ff0b61 0x240c43e4421961e 0x1afc0b786ba8877 0xed42b184a28933)) (q (w 0x49c15d829a89ff 0x82c13987528adb 0x188e04089908b63 0x8a21e6c3cd07b9) (w 0x86c1ee42298a96 0x156e2ad83dc8437 0xf722acc55907b9 0x132c1ee455d8aba))) (q (q (w 0x191e44e83dc8997 0xf6a113c54b044d 0x15dc1ee43db8a96 0xf161e283dc8aef) (w 0xf721e4c3c907b9 0xf441ee43d387a6 0x155e2ab83dc87a3 0xf7210fc21f07b9)) (q (w 0x88c1ee45798af2 0x192649883dc8447 0x251a267c54b099d 0x25641ee465d8a96) (w 0x1a8e4f483dc8d3f 0xf72356c94b07b9 0x152c4fa457d8afa 0x1b0e2a58a068d83))))))) (q (q (q (q (q (q (w 0xf7230bc61707b9 0x21541ee46a98d52 0x1b362a589bc8d97 0xc3a36cc54b1459) (w 0x152c51b430f8a96 0x1bae3b883dc8dcb 0xf7238ac9b907b9 0x152c1de43a38746)) (q (w 0x1c6e3cb83dc877b 0xf72391c79507b9 0x152c17b472b934e 0x1a0e34183dc85ef) (w 0xf72250c54b0941 0x152c362466f8cde 0x1cc62a589e28d8b 0xf72329c65307b9))) (q (q (w 0x29141ee473391ae 0x1cfe45083dc8e73 0xf722e4c5c907b9 0x2aec1ee4747957a) (w 0x1d8656283dc8eab 0xf723b8c97d07b9 0x290c1ee467d8cfa 0x1e3658a83dc8f13)) (q (w 0xf721c1c54b0705 0x2bf41ee46018c02 0x125e24b83dc8f1f 0xf723c8c9d107b9) (w 0x85c1ee4793967a 0x1e5659583dc842f 0x72a30ec61d07b9 0x152c52d41cb8a96)))) (q (q (q (w 0x137e2a584de8f2f 0xf723cfc54b1539 0x29cc1ee43138626 0x1dee2a5877a8f43) (w 0xf7217cc54b05f1 0x12ac1ee45fd8bfa 0x13b627683dc8957 0xf72287c50f07b9)) (q (w 0x22241ee40238046 0x19e03383dc8fb7 0x2882115c22b07b9 0x9241ee47df8a96) (w 0xc9619283dc8493 0xf7208cc54b0231 0x152c1ec47eb929e 0x20062a5883287b3))) (q (q (w 0xf721eac54b07a9 0x18141ee480b96ce 0x20ce46d83dc8c0b 0xf72387c54b0e1d) (w 0x152c0e4483594f6 0x15e02b83dc8393 0x288a0d2c54b0349 0x152c0fc48558a96)) (q (w 0x7b60f683dc83f3 0x14ca015c02b07b9 0x152c0e245338a96 0x21ee4e183dc838b) (w 0xf7205bc0b707b9 0xd8c1ee487f9232 0x222646183dc86c7 0xf7244dc8af07b9))))) (q (q (q (q (w 0xafc1ee47ef8fde 0x8ce11983dc857f 0xd9a09fc54b027d 0x152c1be43678a96) (w 0x1c603883dc86fb 0xf720f8c1f107b9 0x152c44541a98352 0x2d605a83dc9117)) (q (w 0xf7220cc54b0831 0x152c2c3451b8a36 0xf761f883dc8a97 0xf6a121c24316ad) (w 0x2e8441543f1938a 0x194c24982ae8b0f 0x22761e68a6c8ca7 0x10de21b84c51639))) (q (q (w 0x228658787fd0ffe 0x229e3e584910f91 0x8423cec4f90f39 0x14c407421190da) (w 0x16042e2812502c2 0x38424682df0666 0x19542ec821101b6 0x5bc39a42118862)) (q (w 0x5ac39a42df8dda 0x297c09e44318e22 0x4f63d987a70862 0x11c24480910981) (w 0xb7c09e86c68123 0x1ecc3d382dc827b 0x115c25742df8d8e 0x130613b88688863)))) (q (q (q (w 0x7e12b801f04a9 0x2400780e70fb1 0xb5c245814484ab 0x95c33c88e684af) (w 0x178212bc09f0096 0x2cc24b4581821a 0x1ea22f0c71b0b12 0x1a7c4af83150746)) (q (w 0x1ecc34a83cd0f4e 0x1d1c1248759138e 0x162411183cd12be 0x19ba124c7b30bc2) (w 0x1784337c1370e8e 0x1a7c30b82488d3f 0x924337844a8493 0x1e1a124c3cd0bc2))) (q (q (w 0x128a124c2490d36 0x10da1d8c3b107d6 0x14f43fd466f8a42 0x21f234fcb0f0bda) (w 0x9dc23446ed961e 0x1c6e07a837c88d3 0x5623c0c781095d 0x11dc46040c98192)) (q (w 0x157c4474159917e 0x5fc55147878d3e 0x39e073876c8f67 0xe4e041839f0725) (w 0x1f660b384bf0289 0x1a602f806902a5 0x21c20a9c69f0725 0x204c4294393961e)))))) (q (q (q (q (q (w 0x7ce0f980968ff7 0x204e3a786a710a1 0x1a60b38069013d 0xd6402f80e90629) (w 0x1a7c1cf808302a6 0x3a613882668107 0x3142c6806d0ab9 0x55c0a883f50202)) (q (w 0x4061ed802280db 0x1d603a8bb102ad 0x16642ce85630ff5 0x99e34f831482a7) (w 0x231218ac69f116d 0x1a7c00843598d3e 0x3634f800c8023 0x10aa003c69f000d))) (q (q (w 0x1a7c23f439f8d3e 0x10ae34f857e87eb 0x246a07dc69f01f5 0x1a7c359447f8d3e) (w 0xe9e34f83a68aff 0x2b0a359c69f155d 0x1a7c01748698d3e 0x21b634f8a5e805f)) (q (w 0x242a438c69f16d5 0x1a7c17d48af8d3e 0x8ae34f822a85f7 0x122245ac69f1269) (w 0x1a7c14444898d3e 0x1eae34f87aa8513 0x40a447c69f111d 0x1a7c04541038d3e)))) (q (q (q (w 0x6b634f81ac8117 0x21fa282c69f0a09 0x1a7c594487f8d3e 0xb7634f82dc916f) (w 0xc8a45dc69f1671 0x1a7c12143238d3e 0x146e34f851a8487 0x242276c69f09d9)) (q (w 0x15842ac40918d3e 0x21f41f5898e8d3f 0x138243ec8730fba 0xbe0d38281005e) (w 0x14f63e8853d0f15 0x1cfa1cfc479073d 0xae45e144798d36 0xbc0dd88ae8d37))) (q (q (w 0x126e24d8aa68e7f 0x1a3c5c3a7096d 0x11e42f641bb8376 0x216a23cc7610376) (w 0x234c0b780e9019a 0xbfc1fc86e90322 0x12ac2058795011a 0x4ac089852f0c6e)) (q (w 0x87c587812f0266 0xad416482cd08f2 0x646587867d057e 0xafe379874d0fe5) (w 0x139c2aa8317081d 0x14be23b84b888f3 0x77e1e181df0895 0x19222f6c241044d))))) (q (q (q (q (w 0xb7424c435f86be 0x1d360a286e985ae 0x84a061c3c70185 0xb8c12d8b01009e) (w 0x14f42fa86190cfe 0x1cec0b786f08427 0x1f4600982548ec3 0x1e0629e82eb0f01)) (q (w 0x1e0242dc1730ea1 0x1dd245fc19908b2 0x13f45a9417582ea 0xbe01781ba89fb) (w 0xaba0ddc06b0d81 0xdb41334775859e 0x2c3c0f488029187 0x10ee587843a918b))) (q (q (w 0x42a246cb0f0919 0x2fc0be8169039a 0x2bec0d885ce8217 0x14f407182e504b6) (w 0x3ac20641cd961e 0x26c0488098919b 0x12142744091874a 0x5f404cc4bf0976)) (q (w 0xf461e88874874b 0x57a0a4cb0f0291 0x2c3c0b0415f961e 0x596587816482c3) (w 0xb1a12dcb0f04b5 0x2c3c4b142c7961e 0x235e587897091a7 0x100a1dfcb0f077d)))) (q (q (q (w 0x2c3c2034403961e 0x1ae629e86b8880f 0x173a000c53d0001 0x14f42e845cf8a7a) (w 0x2c3c29e88f48ba3 0x11b629e846c91b7 0xc12318c53d0c61 0x14f431a43058a7a)) (q (w 0x184629e86108c6b 0x171231cc53d0c71 0x14f432745c58a7a 0xd5629e83548c9f) (w 0x12ca266cb0f0999 0x14f40ec44b38a7a 0x123e587848e83b3 0x128a248cb0f0921))) (q (q (w 0x2c3c25744a3961e 0x239629e8ada895f 0x13d225acb0f0969 0x2c3c30044f5961e) (w 0x239e29e8b168c03 0x187a478c53d1641 0x14f4293461f961e 0xfde29e83f68a4f)) (q (w 0x5c2320cb0f0c81 0x2c3c3474171961e 0x2c3c26f468f8a7a 0x1ad658786b489bf) (w 0xd4a35bcb0f0d6d 0x2c3c0194353961e 0x5e658781788067 0x5b2386cb0f0e19))))))))) (q (q (q (q (q (q (q (q (w 0x14f4479416d8a7a 0x2c3c32248f3961e 0xe6e29e839a8c8b 0xa72439cb0f10e5) (w 0x2c3c28b429d8a7a 0x192e587864a8a2f 0x167a256cb0f0959 0x2c3c160459f8a7a)) (q (w 0x2c3c39442c18a7a 0x21e658788788e53 0x19b247acb0f1229 0x14f40a1466d961e) (w 0x3f658780fc8287 0x111a277cb0f09dd 0x14f40604447961e 0x4fe587813e8183))) (q (q (w 0xc72110cb0f0441 0x2c3c1ca431d8a7a 0x2c3c1d943958a7a 0x2c3c29e82ee8767) (w 0x1096587842485df 0x82247cc53d16f9 0x14f445842098a7a 0x89658782249163)) (q (w 0x13fa25ecb0f0979 0x2c3c0f444ff961e 0x144e587851283d3 0x11a2204cb0f0811) (w 0x2c3c2604469961e 0x24065878b588983 0x19ba288cb0f0a21 0x2c3c42b466f961e)))) (q (q (q (w 0x10c6587843090af 0x10da3eecb0f0fb9 0x2c3c4534437961e 0x7e587801e914f) (w 0x84629e8b0f0421 0x21f21d8cb0f0761 0x2c3c109453d961e 0x1e0658787808427)) (q (w 0x1faa43ecb0f117d 0x4044fd41918322 0x40e2cd81028203 0x61245fc1150cc9) (w 0x216c415490396da 0x242e1e6844a90b7 0x178248ac5c50c21 0xb7441549198fde))) (q (q (w 0x1fc43a884d102e6 0xb74268491b8dc2 0x134637087510fe2 0xcaa0dfc1bf0655) (w 0xdcc05341e583ca 0x15414d40a78666 0x94c21040558532 0x1442c942538b86)) (q (w 0x24962e285ca8533 0x1872088c28b0221 0x184195461d8402 0x10d621a892080c3) (w 0x249a1cac2c50729 0x12041e0415982b2 0xad448043c19182 0x127c2f581429183))))) (q (q (q (q (w 0x50e33187e3095e 0x61224fc0530b3d 0x9e62ba82790472 0x15d607780390489) (w 0x163c27a845f0441 0x886110872c88bf 0x1032040c0810655 0x96a2f5c32900c6)) (q (w 0x3bc4ff4921835e 0x65c0ca85c8925b 0x26c1c28092832f 0x1c19386868137) (w 0x2403c807704ce 0x12e43578488800f 0x240b3809d1132 0xf40168094813b))) (q (q (w 0x51424c84b90912 0x2560048167013a 0x12e4244814d1259 0x31c003409d8012) (w 0xe42ba810f0212 0x1f64077809d1132 0x17aa003c167012a 0xb5c02580ef0072)) (q (w 0x1e0028167000e 0x104204ac88d1049 0x1ba2012c027004a 0x4040d5409d8012) (w 0x13a425d84770912 0x1c0048005018e 0x59c04e80ef0212 0x27407785eb004a)))) (q (q (q (w 0x1e012800502ce 0xb4357809b04cd 0x940778109018e 0x2264004809f028a) (w 0x1ad2003c00702ce 0x4b4224402585da 0x2a34073409b879e 0x26e04f80070136)) (q (w 0x59c195805d0c45 0x11c04f800701ce 0x9541fa8899028a 0x1c07381310136) (w 0x23fc1fa409d813e 0x27400980eb017e 0x226404f81450136 0x4b42c0891a8137))) (q (q (w 0x24a04ec09f079e 0x31c087c267008e 0x1bc034806506ba 0x27442d80e70902) (w 0x27c0a2800702ce 0x1a604d82fd1132 0x1941ae847b021d 0x27c0a2816700de)) (q (w 0x5a204ec2fd1132 0xb62087c3f5008e 0x21d40878155047a 0x27407380bf079e) (w 0x27c0a2800702ce 0x2762d482fd1132 0x274098812d01cd 0x1c04f809b00d2)))))) (q (q (q (q (q (w 0x26e0b384ba80d3 0x90a04ec06908ee 0x43e16b804b001e 0x274087838f0c6d) (w 0xb5a04ec069000e 0x294a087c3cf119a 0x2741e7810f08ee 0x1b94244406980d2)) (q (w 0x26604c84bb0046 0x1c4a04ec9390ce9 0x1c5c447410f8692 0x4f404e88830572) (w 0xf7416b81ef021e 0x56c429406980d2 0x2ed40b388b6813b 0x42c1a3406980d2))) (q (q (w 0x1c0b380eb02d2 0x19d417488568217 0x1a603486ce825b 0x4c616a82d30019) (w 0xf6a034c0690695 0x7fc195414d8172 0x1a6131806882ab 0x56e0a287610dd1)) (q (w 0x169a0d5c2630695 0x1945c141ef8efa 0xfd407380470f1e 0xf344858649119a) (w 0x51400381670266 0x1a43e88899013e 0x4ac05f83d084ab 0x1a400380e70c8e)))) (q (q (q (w 0xb4e3e8809f028a 0xb4c09786230655 0xb5604f80691132 0x31606282c902a1) (w 0xb6603481e505a5 0x99a049c0450125 0x8c06380830642 0xb340ab815100ea)) (q (w 0xb540328093001a 0x4bc03780c505b2 0x1a40b3825505a6 0x1f4444c809f028a) (w 0x22c11382b080eb 0x237c073812f03c2 0x69c0d08077059a 0x514034800702ce))) (q (q (w 0x1de03a8899013e 0x4bc005885500e9 0x29a2005c069013e 0x1dc006800b01e2) (w 0x2e0b381451132 0x2a03ac8cb0655 0x51404f812f018a 0x11402e816700d2)) (q (w 0x59c09780c5001a 0x226404f814500d2 0x114084400b80ee 0x3ac05f80c50022) (w 0x59c00580e70256 0x27c0a28069000e 0x30a005c0771132 0x11413380110432))))) (q (q (q (q (w 0x4ac07580bf11fe 0x1bc03c80e702d2 0x22643e880770016 0x1c0b38145013e) (w 0x241439d400b80d2 0x2f40238488808b 0x2ec05784b90212 0x132420683a70172)) (q (w 0x223c034816701d6 0xe3a023c3f90faa 0x1f54023863705ba 0x11e005800707f2) (w 0x12c00a810b097d 0x2c0038167008e 0x2c94025400782b6 0x2c0b3874d074a))) (q (q (w 0x12a00ac007001e 0x1d342958047911e 0x1c007800b02ce 0x199c27885a080bb) (w 0xfb41f9816b0442 0x12c33c83a7114a 0x1d3425f84bb0a36 0x2c003800f02ce)) (q (w 0xcaa00ac05d002a 0x2a8c04c405d8942 0x2c0b384bf002a 0xcaa003c007001e) (w 0x28ec0bc400b9536 0xccc0de40158842 0x1194473829d0476 0x158c293854880d3)))) (q (q (q (w 0x109c47086810b22 0xc7a037c4a90846 0x664054891f09c6 0x18d433583f708aa) (w 0x1de2ff85d30c66 0x8144c58a3b0aa5 0x1bc2cc88f900ee 0x238434b88310eee)) (q (w 0x17e430c88770d12 0x106c4088423084e 0x1de2a3859880df 0x12bc03b85670f01) (w 0x1ddc21186ed00de 0x1be47086971062 0x1de00d801d0921 0xcaa03cc20b04b5))) (q (q (w 0x8ac195408383ba 0x24e13886ec8117 0x1c4419850306b1 0x2a615d83e88133) (w 0xb7c3d6881b0841 0x198c108880c815f 0x1fe43b180a6817b 0x13c00e87e3091a)) (q (w 0x19341328421058e 0xf2443d404f9226 0x1fdc027823a814f 0x167a027c9130c9a) (w 0x13c39e40bf803a 0x31643588148187 0x1e2063c2e70b61 0x20741a9407981c6))))))) (q (q (q (q (q (q (w 0x38c3d440e78e9e 0x42e20d88028213 0x4fe2b08201027d 0x30a0a2c3990919) (w 0x31c2b540c38212 0x21dc32888e10c4a 0x1eec31f87ce818f 0xb7c38841099042)) (q (w 0x55e33f87a882a3 0x1ee20adc41b0d1d 0x5a63da87b10d1e 0x209c0ccc2bb0a79) (w 0x6863b588231056 0x1b720d3c0e30841 0x70c40141bd90e6 0x7e301801e83bb))) (q (q (w 0x5d20f0cb691071 0x8d445e417584fa 0x8163638711111e 0x23ca108c88f0d91) (w 0x3f446c80df03ae 0x1f9c3ff87a90d4a 0x75e3fc87630f7e 0x200c3d488631009)) (q (w 0xb7c102422b8f7e 0x8ee1c68090840b 0x9563de86c90dde 0x1b3a132cb030c71) (w 0x21b436f42b1911e 0x186a169c7ed06ee 0x173c30542d58916 0xadc00f41db83b6)))) (q (q (q (w 0x9dc37642d99202 0x12c12182d685d3 0xc8610388e4863f 0x45415c82531179) (w 0x192a1a3c8e10c4a 0x1e321a4c4210226 0x106c1a4435d8782 0xe1628987ba8693)) (q (w 0x9dc04e438d9202 0xe9430d8498813b 0xae445f438f82ce 0x75e0eb87f487a3) (w 0x44c08a81b50899 0xfb6598832a836b 0xcac066837d00fd 0x244c2ec88610f72))) (q (q (w 0x1fd43b180bc86fb 0x1a2c5a083670836 0x1c6c20e43f5880e 0x23c440b85ca87ef) (w 0xfdc19543f9824e 0x1474127837d07ea 0x75e13189af03ae 0x75c1bec2630fed)) (q (w 0x5042b2846c83af 0xe643fe81e10d32 0x7a420d813906e6 0xfdc5a083d903ba) (w 0xc00288030656 0x1a5c33085a900fe 0x10b428e89af11c2 0x131423c413983ae))))) (q (q (q (q (w 0xd4c5a080cd00de 0x82c13b84691316 0x200c3fe84f90f52 0x24cc2ea81390f7e) (w 0x14744d784070d16 0x82c13b82d880df 0x189441687730f6a 0x4e620385d511c2)) (q (w 0x1be1be826300dd 0x108c21380c10b31 0x12c434086970d42 0x1f2427c856311c2) (w 0x1f1c3ad87cd0f9e 0xb6629a880483af 0xfdc2a288c51681 0x2384350832b0b5e))) (q (q (w 0x8fc2b182bb0a6a 0x1bc28e81d705b2 0x1d5c21380c087eb 0x118413b84b10f62) (w 0x1bb409c86810d42 0x158c15d88e105c2 0x75c16c823f07ea 0x2d02060c06f0a3a)) (q (w 0x1be4100813994b2 0x9ec13e875311ca 0x1a5c2ed83e504e2 0x17e427a86ed0f5e) (w 0xaec20184c111c2 0x20ac2b184b109f2 0x1dac4118829104a 0x147428680c10f8a)))) (q (q (q (w 0x28342c340c180de 0x3b401a42d98ff6 0x201438380870072 0x107416c859d04fa) (w 0x103a043ca4110a6 0xefc2aa8153019a 0x21c3dd820b04ee 0x262437081af062e)) (q (w 0x21342628a410f3a 0x238434b884710a6 0x21e203868b1266 0x1094290898111cd) (w 0x211442588fd02a7 0x1a8434088390efe 0x1ddc18e42d991c2 0x158c26685af0a26))) (q (q (w 0x1a8404382bb05b2 0x14740eb88e10c4a 0x22c2043c0c100de 0x133427e8a1307c2) (w 0x1a5c499867709ea 0x21dc15d84a30c4a 0x20ac2b1847d080e 0x1dac4118829104a)) (q (w 0x21c2c588270f8a 0x1be28e806f0182 0x44c093810d103d 0xeb4107820702da) (w 0x1dfc41c84a30aa2 0x173a043c4070d16 0x58428b801900a6 0x83c14a82930842)))))) (q (q (q (q (q (w 0x174c2ff86931676 0x1a2c48985d9056e 0x6d440f40c1880e 0x5b414b84a5069a) (w 0x9e4107854d07d6 0x223c34987051676 0x21c11b86df0ba6 0x1fb43bf88390182)) (q (w 0x1954470862510a6 0x1314203868b1226 0x21c06086ec810f 0x19dc4d7884b098a) (w 0x1dfc42287cd10ee 0x21e037851d1072 0x1af20dac59515b9 0x127c2e041d7911e))) (q (q (w 0x114437780d1019e 0x223c41b870d09de 0x1584364895b0b76 0x1a5c15a82e71732) (w 0x1bc48985d911c2 0x33e28e875b0f7a 0x1ef437682110f45 0x33e03780cf01a3)) (q (w 0x75a11bc8a90b75 0xa643ae41d78e2e 0x9e648985d907a2 0x14400c820f03b5) (w 0xe243ae869b0316 0x176c48985d907a2 0x223c36d41db8bf2 0x139c01081b28527)))) (q (q (q (w 0x13e43ce84c50bee 0x1c9c38587210367 0x5fc191429791c6 0x16fa14cc7e10db6) (w 0x2ae42b084b71252 0xa5c245829909f2 0x238434b8681036a 0xad420389330baa)) (q (w 0x6d617382b70572 0x122c14bc17d0975 0xae40da81d70533 0x1b9c0d986fe836b) (w 0x20b20d9c7010df6 0x7fc0b681af0f3a 0x75403e820f0656 0x1d7434d81db0316))) (q (q (w 0x17640eb811507a2 0x176c20389331226 0xa64376827b0bf2 0x240413d827d0366) (w 0x33c4d781b50dda 0x2384312808700de 0x33e28e84071266 0x64e0c985230a91)) (q (w 0x174c1f383350c71 0xadc17384df1572 0x20f43e788e10d2e 0x213426289890f06) (w 0x6ce2038933108e 0x1bb4480827b159d 0x840c981b3036b 0x2134262879d1312))))) (q (q (q (q (w 0x20f43c18a41135e 0x24cc33b80cf108e 0x101c43b86250d02 0x21e043851d11c2) (w 0x15842db8929096d 0x18a443285d71572 0x33e27c81850c4e 0x18e427d833709cd)) (q (w 0x21cc2128a130ad2 0x212c29084c50fba 0x175c338867b135e 0x21143e682bb0c0e) (w 0x9aa0d9c8390efe 0xeb447485c7035e 0x3c4506840d062e 0x14942ff86b91682))) (q (q (w 0x1334138883b0f46 0x24cc34585990806 0x101c27c86250d2e 0x1d6c3e484b111c2) (w 0x4e20ffc5630f8e 0x1d4c2cb82010d72 0xaec3b985430bfe 0x239409c426b89ae)) (q (w 0x1d4c42c83e50402 0xb7c13584f90d32 0x1a5c2d481db0442 0x17e42ed84071266) (w 0x1bb413d827704e2 0x16bc27a837909ae 0x158c15d88e10d42 0x16bc2a085210366)))) (q (q (q (w 0x238437686a104fa 0x6cc0ff82bb0ac6 0x1be043851d00de 0x170c050820702d9) (w 0x104c20e40878842 0x2e6411c887c8273 0x4e43d2883b1202 0x1a3c3e084230f7e)) (q (w 0x1f343ad87c7094e 0x1a5c31287c30f92 0x5b628e806f11c2 0x3440d9c2b5046d) (w 0x1a5c0b687c50916 0x14743e687c911c2 0xfe20b6cbb311da 0x240425e82b701be))) (q (q (w 0x1894093876904ee 0x1abc46141db91c2 0x2d0442486110352 0x106c211842714ae) (w 0xc00b88f10d1e 0x205c3b487d7083a 0x207c40c81db122e 0xe9c25f41db824e)) (q (w 0x15f436981ff82fe 0x1f5c0ed80c5135e 0x2ecc476816d024e 0x1efa0b6c06f0a3a) (w 0x1f0436584f305f6 0x1f1c49384a70d1e 0x256a0edc7cf0f9a 0x1f1406882b51152)))))))) (q (q (q (q (q (q (q (w 0x1f24470869703b6 0x1bc28e87cd0f9e 0x434214871e83b7 0x8de07184bc840f) (w 0x1eba135cb5b0e22 0x1c6211bc5f3046e 0xf34214857f0746 0x11ac0b44299924e)) (q (w 0xfac20082710656 0xeb40b1833308da 0xdcc06680e30896 0x70c0f0864b08a2) (w 0xa645a0841b03d2 0x1a5c3308115085a 0x8fc489864d11c2 0x1bc0b6811303b6))) (q (q (w 0x75c37141698a3a 0x1aea14cc1150e3e 0xdf455181ff02fa 0x20fc1e489270532) (w 0xeb403783cd1682 0x19340898115040e 0x76c11f81691226 0x1b20b4c16d0226)) (q (w 0x1e140bd823300be 0x125c32480eb00fe 0x222437083cd1216 0x129c34787fb0b0e) (w 0x99a02fc83d108e 0x5f440283570612 0xf245a0883f0e0e 0x112c226890b075a)))) (q (q (q (w 0x1cb402f882b08ee 0x8fc489864d02d2 0x5b449381db022a 0x17e089806f0a3a) (w 0x1b63de82dd0d91 0x272207ac0f50839 0x3b4379416986fe 0x5b6138827d08d6)) (q (w 0x34449783150365 0x1ef43df81390f8a 0x238434b87cf0f92 0x3463e68421019a) (w 0x2be40ad82110f89 0x1f1c3de80d11682 0x1f3421087cf0f92 0x2e6411c8a4881a3))) (q (q (w 0x34441d86ed0d6a 0x17c03788e10d2e 0x1f243e6875b0f8e 0xa4c37f40d18a3a) (w 0x1e6c21c4139904a 0x10740e08a6f0402 0x33c138872882f7 0x5ec3fe87f70366)) (q (w 0x1a5c2ec816100fa 0x8c19588e11226 0x17c068823f0a3a 0x9c4019417b80de) (w 0x106c0ee846b08a2 0xafa019c8e10cc2 0xcc3fb87d30562 0x10842ec80cd0656))))) (q (q (q (q (w 0x8fc0bd8b411226 0x109c132403380be 0x1a3c32086ed0846 0x1fd448887f90ec6) (w 0x8143d7417b8ffa 0x1a5c0d981388383 0x1894480842101a6 0x8c46a81c111c2)) (q (w 0x108406688e10c4a 0x19fc3d381c08367 0x238431281b31682 0xcc0bd89130bb2) (w 0x34411f806f0a3a 0x4e2019c26300be 0x34621087b501a6 0x20120bdc88f0469))) (q (q (w 0xce01981b384c6 0x10840e0c0cd092d 0xafc3c386ce83b7 0x81e03f82058fee) (w 0x22243fe81e10d1d 0x81c10288e10d2e 0x76c48985d91006 0x90c41541db84c6)) (q (w 0x2d0406a815b0e0e 0x211c41e86e1092e 0x76c4298421019a 0x17c037851d06ba) (w 0x125c5a041db8066 0x3343dc81e181c6 0x1ebc3c386c6840b 0x19fc44a87b102b6)))) (q (q (q (w 0x81424b8b4101ae 0x1764066806f0066 0x14740ed84211226 0x7843dd415b80be) (w 0x76c21080cd02b6 0xce019805f00de 0x17e3dc82530dd9 0xcaa0adc0a10c79)) (q (w 0x98c3df4085810a 0x10ec13187e683b7 0x78601981db0576 0x8aa102c4570029) (w 0x16a4470862504c6 0xcaa0f0c1e10066 0x1bb43fb841d02da 0x5b611f82630576))) (q (q (w 0x81e26c84d70b5d 0xf2436783a70971 0x1bcc23b817d0896 0x9f40b682630e32) (w 0x44c08a86ed047e 0x784037835d0a3a 0x5b601981db0576 0x1a542b0844506c5)) (q (w 0xa6c10085890aba 0x8461e686511192 0x8442f881c10291 0x183a108c2bb06ba) (w 0x1a8406d822d040e 0x238437684210b86 0xaec0b682111682 0x1bc28e824f03b6)))))) (q (q (q (q (q (w 0x1efa0b6c1e10066 0x14742f0869506be 0x44c0b6806f03c2 0xefc05285cc8423) (w 0x8445a080e30dda 0x1e943ad87c700de 0x1084052c16d1076 0x7060f0806f0382)) (q (w 0x2940e081a71681 0x197a052c16d0f4a 0x226c24b80ef01d6 0xd1c431869516b6) (w 0xaec37682490bc2 0x272075c8e10c4a 0x16a43dc88030a6a 0x5b405282bb0dda))) (q (q (w 0xccc0b140ef8066 0x112c46d83ad11ce 0x7a4325845102ba 0xb7c11b88c70386) (w 0x9ac07788630eae 0x189408981150246 0x244c32685d90cc2 0x2d0447086a1040e)) (q (w 0xaec376823501d6 0xcc0f0816d014a 0x14a2075c51d00de 0x94c2e1842104f6) (w 0x1a8410380eb00be 0x29415d88e10dda 0xce037803302da 0x171403b80e102c9)))) (q (q (q (w 0xec4107846f0cae 0x162c1c8849d09fe 0xdc41a58535104e 0x176432a868b101e) (w 0x5ac489840701f2 0x46c3e2851d012a 0x20241da81730ed6 0x16b40628033000e)) (q (w 0x2c4a02fc03302e6 0x1f84392806f90da 0x100a052c16b0db6 0x171c22d84f90642) (w 0xed407c892b100a 0x1fd43fe8763111e 0x19cc36787d30f7e 0x17c40487e71006))) (q (q (w 0x101c34588e10d2e 0x3ae28e8033000e 0x23b40b7816704a9 0x5b62b1853a81df) (w 0x1bdc44784f91766 0x3bc09387d70da6 0x17c0b7886f173a 0xcc28e88e10d2e)) (q (w 0xe941bb40ef81d6 0x26a0d3c7ed1122 0x1c40480f908a2 0x13e40b688208137) (w 0x1f5c36986f7111e 0x3bc0d380a50136 0x1474470869701d6 0x17e02f803302de))))) (q (q (q (q (w 0x277a04dc1730fed 0x19a402885c5098e 0x1ae41fd81650c22 0x2822052c3fd083e) (w 0x19643168631083e 0xc1432d40eb88de 0x148c58c40ef88de 0xa0c0fb83e101d6)) (q (w 0x195447086970d02 0x6c47440eb9226 0x107c1fd8165075e 0x1a7c34c40f987fa) (w 0x208c3b583ad01f2 0x107c20b80ee81f3 0xfac18c80ee82db 0x5e40b6869902c6))) (q (q (w 0x3ac1a7835101f2 0x202429a8695104e 0x1a5c0b9882302d6 0x244c32685d911c2) (w 0x13e400384071266 0xcc28e80950236 0x2941cd848e81d7 0xedc22e8025083e)) (q (w 0x202414181f707c2 0x19542ec8173000e 0x13e420389331226 0x1f7429a84dc814b) (w 0xe6c24782f481df 0x117422d8025083e 0x1994052805901de 0x26c27c80eb0576)))) (q (q (q (w 0x16b402f80071012 0x46c3e2851d012a 0x5cc06288230ed6 0x107c20440a58066) (w 0x9ec2b78a2e818b 0x3ac06288b081d7 0x804300845d08b6 0x1a842ed82bb0ada)) (q (w 0x23842fc88470d2e 0x1f8440c813910de 0x1f24422882d0ee6 0x5bc28e80071012) (w 0x316019805f02e6 0x29402f82d307b9 0x9543f340ef8066 0xf740b78167024e))) (q (q (w 0x3e601980a500be 0x1b24377888f0f9d 0x59c29541398f7a 0x5b61ee880502c7) (w 0x1efc15d861d0ad9 0x5b42fc85db10ee 0xcc02f80a501f2 0xaec07588b0834f)) (q (w 0x116c01287bf083e 0x1a5c40481a708ba 0x2940b688e10d42 0x3bc27c885900be) (w 0x1c2038933018a 0x2d5410340eb8066 0x5b407581a789b2 0x3bc47086a10d2e))))))) (q (q (q (q (q (w 0xcc02f80a5018a 0x1c1c3f8823a81d7 0x5bc0b381630dc2 0xcc02f80a507ba) (w 0x1c0c351416d81d6 0x5e41d684bb090a 0x16ac29d41798b52 0x9420f839b0a92)) (q (w 0x59c0bc845d08b6 0x1a5c34081731012 0x69c27c800711c2 0x3bc07c80eb02da) (w 0x314052805f07ba 0xcc47086a10d2e 0x8ec3f340258a3a 0x1f5c0b786f702ce))) (q (q (w 0x19140668942818b 0x24403e808902ca 0x170c10087f50742 0x223c41082bb018a) (w 0x1f0c3eb86d30dee 0x59c48985d9004a 0xf740b7851d000e 0x96052803300be)) (q (w 0x17e131809b0065 0x13441e08163063d 0x22602f8033004a 0x1ba022c045063d) (w 0x1be02286db0fc2 0x1474012803300be 0x107c20b83548123 0x2ae4258840304f6)))) (q (q (q (w 0x158c048876309f2 0x1c47086971012 0x22640180890066 0x112c1e483a70a5d) (w 0x1b3c23b81670226 0x1b3c43682be8123 0x176404481590122 0x17c02280071226)) (q (w 0xe3a044c0250066 0x11423b808902b2 0x96012803300be 0x81421d84c50181) (w 0x1ff43fc87630ffe 0x943df81270b1e 0xa7a019c51d135e 0x18e414e87fd0632))) (q (q (w 0x14c00c80db0ba2 0x1a9407e864108a6 0x1efc09384670662 0x19543458367031a) (w 0xed448984070c9a 0x1fd428e80331682 0x217c0ad856c8067 0x18ac2fa85db0ad6)) (q (w 0x219c15d88fd0d56 0x1c43ff87f9100a 0x17e3df824f0046 0x119c22880711009) (w 0x1efc02f8b41095a 0x1fd40198025135e 0x14449240338fee 0x1a1446c80d9056e))))) (q (q (q (q (w 0x643fc87630f52 0x176c35280fd024e 0xcc3df87f50bf2 0x1c4102880480bf) (w 0x422044c1270046 0x244c22885d900e2 0x2245a084ad08ce 0x9402f87f50f7e)) (q (w 0x2ba2019c7f70066 0x17e3b785bd0a5a 0x1e7a044c3c10131 0x24c1344091850a) (w 0xeb42aa8201052a 0xb1c0b080cd081a 0x101c34589130bb2 0x4c403980c88137))) (q (q (w 0x274c21484f30902 0x1bd2052cae90226 0xc045c0848100e6 0x29421d82b511de) (w 0xaf41148ae9011a 0x1d9401280910f7e 0x167a039c8d10e36 0x201415d843b023e)) (q (w 0x131404d807700e6 0x1d9402685370ffe 0x1d8c3df87fd0e36 0x136019832b11a2) (w 0xaf421483e30451 0x13ec1cc833c80e7 0x239c01b829d0632 0x1cc402844708ca)))) (q (q (q (w 0x1bcc2ef8287080a 0x44c4e988f10966 0x58406680e101aa 0x1efc3fc87fd058e) (w 0x244c2ec84070ec6 0xeb420a8230806f 0x23c4214804f0d1a 0x1efc08989d302ba)) (q (w 0x16a4203868b0ec6 0x120402f86cc809f 0x10ec15a88ef0602 0x1ffc2628077009e) (w 0x1efc3fe858f0a6e 0x1345a080370122 0x13e01280330a3a 0x167c03480770c19))) (q (w 0x10ec091811f02ba 0x13c40282bb088e 0x1d8c3fc8033006e 0x1efc3fe847d0cc2) (w 0x17e42ed89130c9a 0x14740268b41004a 0x1bc7d30656 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1805962143481282566),(3,1761313),(5,30),(6,98967590600843),(8,98967590600851),(10,7932514332890752081946),(15,767553655654936990042514931746),(17,995415378846400626),(18,16644522015),(20,1121499123834839191),(21,842273745229897842),(22,14429577351),(23,1121499123834781831),(24,1139534413333717165),(25,8265123243002826063903),(27,554659404142573533937495441439),(31,6752269527285920596103),(32,7416419864085382987911),(34,123709756244001),(35,9335065917876289609761),(36,532377692287401794223515795600),(37,10470162465),(42,1414163272303001611),(43,12550856818),(45,1116976276444995614),(46,842273196212314227),(48,9799024774),(49,7859263322892843270280),(51,846779546564911218),(52,67797768039999964398932169738355474454),(53,130305953980587),(54,123707541659706),(55,1035951624051015713),(56,139104932823154),(58,842274847090614411),(59,517972787932028935),(60,93695994163116321102151711),(63,1117019163707097185),(64,9731956875),(65,12550774955),(66,9731956871),(67,284756434395002848873172688922),(68,9335174024612539744370),(69,846779545558401138),(71,117659959230615),(72,9187316318855106994291),(73,12415631392),(74,126458870415393),(76,9335174024612539809906),(78,9298276034512545062967),(79,15033663521),(83,1121520566727778418),(84,562982392705581081),(85,134700644655253),(86,64987585052536518210691208),(87,68010120953423849584844822),(90,8338910223695779127410),(91,1139547605325471858),(94,2332724721747608004249684594130975),(95,319774266449059850),(97,67707446776681118650597407),(99,37783175091530654948974624),(103,626465670072868126606024441888),(104,5132019140781561217757394120204314),(107,117659959230487),(115,9150404769024338821150),(116,100617260679225),(122,8486470648441726771297),(125,98968060395688),(128,8154442781860782784658),(129,8486515702034012422344),(131,12987070831177367224352),(132,5801393134317497750423480742182943),(133,1117005963795832919),(134,1139534415481421978),(135,102265050841121),(136,9187239745015581409416),(140,1135043459364593779),(141,136354475212833),(142,11585257889863207108638),(150,4243016879569996300310),(156,1013412179061719064),(158,12214255649),(159,74055340563570306096980055),(161,2028481148540296019733353320390682),(162,53332220125216),(164,1288047087694594070),(166,981901281160552563),(167,121508719665298),(168,123707272380444),(169,7464236251496202215465123137732640),(170,11409866894),(171,86445796980707317411733530),(175,1288047087694561294),(176,1288047087694594062),(177,139103321694241),(180,9335151509913944686795),(184,436899197472727065),(186,1441218405171699737),(189,76473708689102436239024185),(194,175925887434784),(195,8633639236378512916532),(200,842273747042017394),(201,13578434000146190319693),(202,873796743799586950),(203,623996740358795194363834056818),(204,309521281802273096545469743136),(205,873791246241448070),(206,873793445264703622),(207,873797843311214726),(208,623992510224960954011648221216),(210,916146359718113035518802288690),(212,118211795402866),(213,1835041),(214,98967590600871),(217,2064508),(218,792318198838305770630285623302),(219,12282306727),(220,788223404620783751),(221,626472621396740794924316057715),(222,1053921486031454268),(223,12282290311),(226,9334894774494520754291),(227,5111635216467800335646038409986182),(228,8744810645413869043827),(229,76171514150199426742018163),(230,51509958133631061579194127011230662666),(231,8634112156672665083962),(235,1139534411253096476),(236,261232419095527430),(237,1523770),(238,106394622638942783038742560),(239,8486488680436583743642),(241,8634112154473641828406),(242,12550758539),(243,15772115115),(245,9335110971468977643692),(246,102816619323506),(247,9187514494833246453944),(248,581890458266250536891381235826),(249,7674696810110234247304),(250,136354274082849),(252,8634112118189757710366),(255,1013426477411311761),(258,64984374927203939310100506),(259,208915598712892),(260,777456570030584209828567138310),(262,12765664863547799822362),(265,71946777681972486200700469567958466566),(267,1139534962821079154),(269,102816485367922),(271,102816619585650),(272,1135043456009134108),(273,102816350888050),(274,1116992773347049504),(275,819754100241612915),(279,11437526309087281037343),(282,136351656902713),(287,2031736),(288,139102986346675),(289,1013430325701976209),(290,815239503753166984),(291,76473708729649128483160243),(297,18136064266755552825303066),(299,139103053250593),(300,1540278906820018198),(301,1396146124410372118),(304,990912328303599755),(305,207),(307,116561924391106),(316,32040223834343382504955933),(319,9150125523854927757336),(324,1121498023584948377),(326,968389380820852888),(327,114857250860131281948590109),(331,123709823361177),(350,139104932520117),(351,10552501493742019272730),(352,8782565635006407011434389515264029),(355,17594266599438),(362,9335065925023383658641),(363,10470228001),(366,123708078530705),(367,123707273224246),(369,10551929453568162258958),(370,11437373169657520209951),(372,66524480462880),(375,2454429083796748003944180461355040),(376,1035946125889773774),(377,309521281802277600145097261090),(379,9298280535914895179891),(380,569518312461471699435135221875),(385,199018853261347),(391,1135044009322422387),(393,136904634441842),(402,107214867447922),(404,64078972100324597892792456),(405,174),(406,1035945575865450695),(407,1035941177416278150),(419,265742616732360733),(420,66193153172863779785138198),(421,15034073121),(425,544988887131815968),(428,1139532216458084546),(429,86445796998759657125896224),(432,1053963273782313099),(434,104581381537580953562742899),(436,1053955576194228362),(437,916151800548384049514618216498),(439,113648325319807451179450398),(442,916146359718112981084990226462),(446,1835104),(449,76473708729631534216478835),(450,76169041795563252294844470),(451,1139544861848338604),(452,10551803340134145040406),(453,1116992767172804638),(454,792357794184438939187734347808),(456,111829881547431942942285874),(457,47834259308566),(458,37782621648639761320222746),(462,986391134678147211),(463,626472924144736061691226816706),(466,1013423728632242329),(467,1013426478418247825),(473,18438295717155610491609113),(477,139103322202320),(478,981902930159935603),(479,30790016974870),(480,139102919352506),(482,118211795902578),(484,120410819158130),(486,120410953375858),(489,120410684416114),(490,69521278363136448215449715),(491,121510397894811),(492,579422134970316159343226077299),(493,981901281160478835),(494,10469916705),(495,58639839069354977142194310),(497,116010826260627),(500,32989040082969),(502,11409670183),(504,68010121084111809313636467),(511,76473708738656327737770163),(513,563016481660305512),(515,420),(517,124258908258418),(524,9335065914029274144883),(526,1035928528602734689),(528,17594266632214),(532,1139531116342124698),(533,1013424278791012509),(535,57128644878783260614418486),(536,563003285842821152),(537,7416487435122425118868),(538,111832242766699426004688923),(539,517973337956999210),(541,6751778579393078878234),(542,940939013525403965817992208413),(543,85771570913311),(545,9187491975184768041105),(547,563003285909757984),(559,5755947167478973161532),(561,16712007737),(575,9335038905077705801922),(577,424),(579,1053921485360259171),(582,53332220182560),(583,68726658236496),(584,517972787932479526),(585,7158178969948368552070),(586,123157785034785),(587,120410952876146),(588,10201727009),(589,5111746643766533032005462230925468),(590,12765628834200420605963),(591,337788664958541830),(597,623996740100554288130782445682),(599,53332488618016),(602,68727262249052),(606,2176968032515577339926),(609,101711335620639),(613,129208120270962),(615,15436898419),(616,138553565610017),(618,940943845724080294949532033122),(621,227),(622,128657893703713),(624,1121499123901980838),(630,76471457997163812218822770),(635,9335174019113773670569),(640,450391852064268298),(642,6899915544067912818842),(644,136355080093896),(645,128108541313192),(647,124255217016946),(648,544992186270933048),(649,563016481593188412),(651,58830449360938),(652,7158165463545855164550),(653,68010231782592303374811250),(654,231),(661,139103321718941),(664,130307833036972),(665,1103501769634365555),(670,309521281802273096545536852000),(671,114859759901061978576609312),(672,1245208),(677,76473708729631534552023155),(683,134704335839346),(684,134155586912370),(685,134155586650226),(687,139103322202307),(693,1441220604195176480),(696,13724918087124272185396),(697,7626493056676983223133020365422626),(699,139104933027954),(700,136905641074802),(701,13356577745128498413610),(702,1139539363686424690),(705,139104932823221),(708,1017933926738837618),(709,8634112177563386011744),(710,1135043461982617780),(713,477436539572674570),(714,83566574952471),(717,126458267287747),(719,153132283941961734),(721,62870083174197565844455560),(726,123159932780577),(730,123708950945937),(732,1139540460647653546),(737,32989308665882),(739,13651153631026661179442),(740,9298276030114096889970),(745,224856839192610),(748,3514655),(749,3547451),(750,1135035763991093344),(752,8338914727845095194738),(753,76473745605114080158744745),(754,102816485294234),(755,113648177664786774172270688),(758,9335043393282626437235),(759,1139531114798792861),(761,1117015865104793657),(762,3547423),(764,432),(765,1139531114798727325),(766,76171477238698530349047922),(770,1139547610090717298),(772,563008783870550058),(777,86441553801710807428620317),(778,842266599142613106),(779,124259646742642),(780,3547447),(783,517972787932512298),(784,9150404784419448447030),(789,3547457),(791,136904768413849),(795,80273610948638),(797,1035908187906162790),(801,136905573933257),(803,7158178972145177116786),(806,3514711),(807,63140865398124028221031242144504447048),(809,58639839069350577686233202),(810,3514715),(814,1135044010866016371),(815,1116972981198831736),(819,136905574105288),(822,9150512885652569948192),(823,563013182521401386),(824,3481959),(827,3416427),(828,123708548259985),(829,3481963),(830,846779546565165170),(831,10551929453568162258970),(833,1121520564580032626),(836,3416435),(837,3449203),(840,103366643761299),(842,15705358563),(845,1414162721943052317),(846,136355885244595),(849,9298276030116244635762),(851,100063678767134),(852,124259109585010),(854,842273746773524594),(856,123709823754443),(857,842273747646120104),(858,66527366414392),(859,68727262240860),(864,9335169523761758765171),(865,981902930495455347),(866,1135044010866090099),(869,120410953269362),(876,8117553798412569755763),(882,981902930294153331),(885,9003029041347177382002),(886,4026990624),(894,810742502202212376),(902,86446239720617418101612566),(903,1103481976277581939),(906,118209782112370),(909,7932937721842857205875),(913,1017933926738862194),(917,9335174021861613166706),(920,121510196109427),(921,1139547610090455154),(924,1098984973653106802),(927,9187320822454533054599),(931,120410952753266),(938,1099002568590942322),(940,819735405792378934),(943,8634062628076712550547),(947,963850593868234838),(950,1008886590141939808),(951,1139547610627408053),(952,1099002566443196530),(954,1139513521673158810),(956,1035946125889749192),(957,7785363769252576936051),(958,1049465171444646094),(963,1139534415480955025),(964,842274297670320242),(965,1013430876666085521),(968,1121520564311597170),(969,1139547609687883890),(970,8338910223695174844530),(971,6936818044912748806259),(972,1049465171444301974),(974,13208413755560050876454),(976,1017933924591100018),(981,8080516178031825715357),(985,123709756252305),(1005,990912328974811250),(1006,68726658138172),(1007,851280397144834163),(1009,53332488683552),(1011,119860593377307),(1012,9298001285247925452954),(1013,842273747041992818),(1015,1017931725836279922),(1024,5132029053672416166341365542256755),(1027,58639802162356030840946826),(1028,14362001441),(1029,76473745587107379573063794),(1033,13873068562593222656030),(1038,136351656124446),(1047,9150638968851158327395),(1050,846779546565034098),(1051,139103321694353),(1057,1117021365884239977),(1063,981870491076845706),(1064,13873068562588792979486),(1066,6899902032168378056819),(1068,196819561537571),(1069,138553498501153),(1070,13873068562594833809524),(1075,1135026966690013277),(1076,6899906535768945041562),(1079,8486484160886587252763),(1080,8043591158639566749851),(1083,416),(1084,63779392602162),(1087,1139547607003398258),(1088,1053928081825472543),(1089,138550948626493),(1090,1139539360128868413),(1091,100617260548153),(1093,950359589014364275),(1095,1139534413803233425),(1097,101167352135703),(1099,8486470661089399062662),(1100,15033565217),(1102,70730241089747271422132338),(1103,1396182408629731366),(1104,8634112167667781435434),(1105,118211527385238),(1106,123709890822174),(1107,70730646787462470421659686),(1109,136349642858526),(1110,1139513522008596634),(1111,98967590625448),(1113,968389379008577566),(1114,1013431426891710658),(1115,1013416579524960401),(1116,1139531116141191322),(1117,1013430876666192066),(1120,1441255792728006688),(1124,3416445),(1127,1139514622124163105),(1129,10551929440923711389721),(1130,14430003350),(1131,1441220603993653277),(1134,136905573720217),(1136,413),(1137,1035930179346415677),(1141,1053905541636317214),(1143,113260167143483),(1145,2028387053913787259697558139781126),(1146,6715263409007521685530),(1147,1035930179346415643),(1148,37782621648672199597858850),(1149,1139531115805499549),(1152,1441218405239021600),(1153,11807033199946923212832),(1155,1135043453391888414),(1156,1117021357562339383),(1157,990912328974418034),(1158,1711436585663029340),(1159,1630371791766306890),(1160,136353267761209),(1161,428),(1162,247613398103517339262421909510),(1164,8338914727844826472562),(1166,986406529451647123),(1167,11437499272096421175334),(1168,1396207697397170198),(1169,123709354000541),(1173,1135020363916157043),(1177,3449191),(1180,119857236893723),(1190,15101173920),(1197,1139544861244612796),(1199,120410617782426),(1200,851278746333962378),(1217,13872514559911175979064),(1220,1612355193965133894),(1221,1396146674501828630),(1222,1396217593001820182),(1233,1666466560019808338),(1234,13651113095330943262770),(1239,235),(1240,14430126215),(1243,7674606722724322705543),(1251,1058466323049701515),(1252,1139544861848600780),(1253,15906644173),(1258,1441184869798633497),(1266,98967590600734),(1276,101167352135815),(1277,995415378779332754),(1280,1139544861848338603),(1285,130307833036971),(1295,1135043461982617789),(1299,819734302857355287),(1305,139104932905173),(1318,16712106041),(1324,968375087236792473),(1329,6826115058623392628870),(1330,1139539913106366621),(1334,8634062630277010899082),(1335,968374537145409671),(1340,130306826453197),(1343,1842040973782655010),(1345,51989713904173907562283144),(1347,15100805213),(1349,788223404419457159),(1353,1139547610761617589),(1355,117112015798416),(1360,1121514518809747640),(1361,123709756276893),(1363,8634067138824709456076),(1365,1139540463198101692),(1380,136903225057464),(1385,120410617364555),(1392,1139513522210095258),(1394,846779546028318867),(1395,139104932503705),(1396,113261778665640),(1400,1035926881885814886),(1408,11437373169657520111647),(1412,7158178974346951868550),(1413,7932973744041330139274),(1439,108211921663782136115421222),(1440,1753174),(1442,950361788171845811),(1444,139103322202272),(1451,123709823328401),(1456,136902688047273),(1464,8043744286519219970071),(1467,119857237680263),(1477,128656685899885),(1478,1842027227001577506),(1481,111829881506892948957519927),(1485,837755302261809179),(1491,138554170261613),(1492,14020660531782042222652),(1503,9298212923639857995875)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2574537 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15dc026c77d0b41 0x1204038404f879a 0x1ce4100869b0e32 0x9419585770fa6) (w 0x26bc3ff405f8f7e 0x17c402819900e7 0x1efc3b185f90bb6 0xcc2c780370ff2)) (q (w 0x213201bc7f7004a 0x268a02fc831018e 0x1de4333808d875a 0x1bb41d986f28137) (w 0x2ba42f182710516 0x120453281eb0b06 0x16da052c3470e32 0x15841d689c914f2))) (q (q (w 0x1314060c5510aaa 0x1c6424080a50ffe 0x1efc1a3820b0ffa 0x101c34583c10f52) (w 0x147426780370066 0x18243c140a5804a 0x3160c5818f0eee 0x20140638153088d)) (q (w 0x1ff43fc87bf0ec6 0x147447086810f52 0x1ffa052c037014a 0x1fe43b188050332) (w 0x178404484cb0f7e 0x29401b80330b1e 0x2e340344089804a 0x1d8c40284bd088e)))) (q (q (q (w 0x193404c87f90f7e 0x38c47089130cc2 0xc940448b410f52 0x9405280370066) (w 0x1a624082568067 0x22640c8205108d 0x167c02980510a29 0x58443b86770a42)) (q (w 0x51204cc9130bb2 0x2e6c21040c7884e 0x1c5c23b84488193 0x44c09381150fae) (w 0x2d0206dc2fd05fe 0x108433f80cd11aa 0x1ef406d89130bb2 0x3ae43381dc81c3))) (q (q (w 0x1ff4401892b1349 0x1ccc5a2860481df 0xeb4569851681f3 0x3f6203868b0aaa) (w 0xcaa08fc1fd0655 0x298c195412783f6 0x5160dc832a8263 0xcaa0a9c7390655)) (q (w 0x2b94195415994de 0x5961ef832a82b7 0xcaa0b6c8070655 0xe74195416f838e) (w 0x6360f8832a82f3 0xcaa0c7c4190655 0x124c19541a789da 0x706329832a8373))))) (q (q (q (q (w 0xcaa0e1ca8b0655 0x1c6c19540918122 0x7760038808838f 0x1bb434b82b70ae5) (w 0x1c220f0c27711c2 0x1bb435f82b9106e 0x14ac12b84ba83d3 0x134c2a841eb82ce)) (q (w 0xeec38641f189b2 0x1b2406982dd074e 0x4e639b85a90272 0x15020fbc2dd0dc1) (w 0x22dc36441fb87d2 0x43e0b387bd021e 0x2752025c3a70095 0x1d4438382750766))) (q (q (w 0x17a20fec8e10c4a 0x37407281290002 0x176c1df85c300aa 0x4243a840018bf2) (w 0x1d0c20d80e681bb 0x62400f40e58e9e 0x1864376891f056e 0x101c34581f10bf2)) (q (w 0xf4c205401f8416 0x426186839e81cf 0x23ca094c2730a01 0x17d4171867f0246) (w 0x1a2c10581f10bf2 0x2943fb41f1880e 0x199a052c2630e7a 0x82c26285510ac2)))) (q (q (q (w 0x4b2107c4070d16 0x1e40c481cd0246 0x7742fc861901c6 0xbb4000412d8416) (w 0x2e4c096872f0576 0x13142aa83b90aa2 0x77410584070d16 0x216c03480c0825b)) (q (w 0x5045c985ad025a 0x125404f84c50416 0x2940ee84dd012a 0x1a64d784070d16) (w 0x1cdc0128a330271 0x1a43de85f90bea 0x4e61618500814b 0x16409c81290dd9))) (q (q (w 0x2943e7866f121e 0x1f1c3e481cf0f96 0x2964d788770cee 0x1d2c0128a331175) (w 0x23da094c069135e 0x9d437f80d1074a 0x4a4262801f0e92 0x4e603484a7049e)) (q (w 0x23dc13a817d0dfd 0x131400f874901a2 0x26bc253824f0ffe 0x157c23a80c10272) (w 0x26bc203868b1692 0x306052820b00d2 0xd1c37f83a50e49 0x1f8400f874904ea)))))) (q (q (q (q (q (w 0x346070873a803f 0x4e60fe80a90a81 0x220c3768a4d1205 0x34412783a50486) (w 0x241a0a0c8e10c4a 0x50409c41cd804a 0x1a2c26285510ac2 0x1a400f820b080e)) (q (w 0x2944d780c100be 0x84626287fc8283 0x17d4171807703e1 0x6c0f840778bf2) (w 0x2d0435f82e300f2 0x31409c8243009a 0xeb42fc86190bea 0x8442a885610aaa))) (q (q (w 0x82c203868b00be 0x17c1088551039a 0x26bc203868b01a2 0x304052820b00d2) (w 0xef4333401b8282 0x15441c885611682 0xd1c245872680f3 0x26bc068874b0252)) (q (w 0xb52060c069014a 0x1afc3a0811d02fe 0xef410740d1804a 0x1da43a080771682) (w 0x30426280d100f2 0x1a2c2fc85db003e 0x82c00d8069080e 0x16d438e4077814a)))) (q (q (q (w 0x1e43a086d3068e 0x7c2628551039a 0x82c02f84070d16 0x26bc03b80690036) (w 0x20740f4401f814a 0x69203bc24f004a 0x101c34580798416 0x158403b804d0183)) (q (w 0x8442aa8551075a 0x101c345820b0ffe 0x1a400d80a5003e 0x1340e64077935e) (w 0x15542a883ad0ac2 0x101c34582110182 0x6c00f805f0416 0x6e05289af00ee))) (q (q (w 0x7e00d81eb00d1 0x13600d810f00d1 0x1f9444088b70db9 0x7da02fc1670e96) (w 0x5ac022812d0fe2 0x98c02f806f0e7a 0x6c00f804d00d2 0x98c03c401f935e)) (q (w 0x1c02684070d16 0x14744d7801b003e 0x7e08784948037 0x1dba026c0250e6d) (w 0x93c39980f9047a 0x136c034c01b135e 0x15c203bc04d00df 0x1e635b87e307ce))))) (q (q (q (q (w 0xe64246833b091d 0x29fc349807911f2 0x1342c7853d0586 0x1e63e3875b0f8a) (w 0x163c29e806d1105 0x1e402687c70eb6 0x6c4d787cb0f9e 0x78200fc01f00ee)) (q (w 0x1d3c397874509f2 0x6c2d4801f0e92 0x2074288404d804a 0x7743a187490236) (w 0x9403bc24f00db 0x136037851d009a 0x189404e856b0ea1 0x13400f806f91c2))) (q (q (w 0x9403b8025135e 0x1340d940778a3a 0x6c418d84ea80f3 0x8240c385431082) (w 0xbcc0cc84610b26 0x17e42ed80c5088e 0xaec10384071266 0x18942b582730d42)) (q (w 0x94c091809d91c2 0x6c03c82bb0ad6 0x189403b858f003e 0x1e64d7804d11c2) (w 0x1e603c804d0ea1 0x19ac4208251167d 0x174c0cc80550a86 0x176c062809d05e6)))) (q (q (q (w 0x81c20389330bf2 0x15ac13986a10576 0x6c03c88e10c4a 0x163c4d7804d003e) (w 0x14e4019405580ee 0xce026875100aa 0x31417985391715 0x238435082070b1e)) (q (w 0x6c37682730576 0x15403b89af009a 0x68400f80330576 0x26bc026801f0036) (w 0x2019c0770b1e 0x115c17682f30406 0x5cc06285210fba 0x1a8415d820702ee))) (q (q (w 0x137442d81dd11c2 0x80c17287428003 0x177441582f304e6 0x1864000876b1046) (w 0x163c01981dd0bf2 0x6c4d7804d00ee 0xae43844001803e 0x1afc1c5873b03fe)) (q (w 0x6c2be801f004a 0xce000824f135e 0xcc034851d0d29 0x940374033935e) (w 0x1364d78033003e 0x11dc29f80dd1681 0x12fc25d84510a36 0x66202ac3a502fa))))))) (q (q (q (q (q (q (w 0x1cb439387210e16 0x93c070834700aa 0x163c000801f0036 0x23843508625009a) (w 0x26bc01985f90bea 0x1cbc3a2819880ab 0x662034c7510e96 0x2a410387010dce)) (q (w 0x1a8402a81fd0576 0x1342c7806911c2 0x26bc00d801f0066 0xce00081eb0037) (w 0xaec2908a870b65 0x21dc46484d100be 0x6c0b38001003e 0x422000c9af0066))) (q (q (w 0x8b413c401b8622 0x45415c85c30dda 0xce4fd8070803f 0x13613180010f51) (w 0x1cf40268263006d 0x94005403784c6 0x20145c5840280ab 0x1b3a034c4f90232)) (q (w 0xae4043406f84c6 0x1cd416f8711022a 0x43d287570f62 0xcfc1dd865c80ef) (w 0x1e6420883c3065e 0x11d41474079881a 0x1c4c1d484b708a2 0x1f2c0e782dd0136)))) (q (q (q (w 0x1a842cd89af0d92 0x154203868b11c2 0x1c9a043c03704c6 0x7e418874b003e) (w 0x14fc3a883890e59 0xea425b845108ea 0xb7400f84c50136 0x17e42fa862b0b36)) (q (w 0x101c34588e10d42 0xbc404689c8813b 0x26c18584b7061e 0x1afa046c4070d16) (w 0x131404684770192 0x334043809d0dba 0x26bc04881c700f2 0x15401b826300ee))) (q (q (w 0x23dc16e86da810f 0x98c3a4859b0842 0x1e40668087006e 0x15403b81c70122) (w 0x7a03cc03704c6 0x12dc45384910916 0xc5c19f81af135e 0x1dec1e383d50cba)) (q (w 0x10343cc82f90822 0x15403b81c70122 0x7e03c803704c6 0x1c243a8843d0e81) (w 0x1972043c70d0e6e 0xb7449183f10efa 0x98c01b859b010e 0x122c386873c810f))))) (q (q (q (q (w 0x28cc1ed82f1096e 0x7c06680f3010e 0x1a842fa85db0caa 0x1dc47085f91226) (w 0x1e401b805504c6 0x1b6c16e88e2803f 0x98c3e4859b0876 0x1e400f874910de)) (q (w 0xd6a00fc03700ee 0x1ecc13187d30486 0x1b3c2fc85f500f3 0xdc131801f1682) (w 0x234c31786f0810f 0x27618380db0a16 0x220c15c888f0dc5 0x1c3449c80d50876))) (q (q (w 0x17d401b809d05ba 0x1dc048873d0bf2 0x98c00f8b41006e 0x76c037808700aa) (w 0x1df412f85a6803f 0x136c24b83cd0b12 0x17d403c8b4080ef 0x1dc03780370bf2)) (q (w 0x98c00f804d00aa 0xc4c011878a80df 0x1c240ba854080ef 0x8c39d82dd16ae) (w 0x17e4315873704c6 0x22ac02d86b480f3 0x22945ab405b8e9e 0x1e45a0805b0cf2)))) (q (q (q (w 0xdc012874f0d7e 0x1b3a02dc06f003e 0xdc131859b00ee 0x10ea03cc06f003e) (w 0x1f4c3f382dd11de 0x202a043c2630e7a 0x21c0ed40918afa 0x13601b806f009a)) (q (w 0x31437086d70331 0x24402686c90dba 0x1a542c7806f00f2 0x7c01b805b135e) (w 0x2440cc8846809b 0x163c4d786951082 0x1dcc416802500f2 0x1bc02687490f92))) (q (q (w 0x12da00fc01f006e 0x7a012c3cd05e2 0xde0d5801f8a3a 0x13607681bf04d9) (w 0x23745ab83f30885 0x59c01b88b705ae 0x400f813d00aa 0x2b244a68266806f)) (q (w 0x126425f8287152e 0x1540b382631132 0xdc000801f027a 0x413187d28003) (w 0x7e20e876c8003 0xe0a01bc2910001 0xb442f784810482 0x7242df40558002)))))) (q (q (q (q (q (w 0x120421488b90d3a 0x409982d10bde 0xad448886ec80b7 0x3f410082ad00df) (w 0x1e63fe8001098a 0x11443368b0b0081 0xd341d686c108fe 0x10dc28b854f0a3e)) (q (w 0x754203868b098a 0x15842c280ab0ffa 0x152c1c3838300c2 0x15403c82a5026a) (w 0x2402020c00103aa 0x1ebc41485e7110a 0x30a02ac6970c4a 0x1045a080e50216))) (q (q (w 0x1063ff88e100aa 0x1204214806b07fd 0x4cc16888fb0bde 0x98c020406b8002) (w 0x40f28083135e 0x27c02d806a8083 0x6d2020c9af0082 0x135c2dc8797056a)) (q (w 0x447086250a3e 0x1fe448882ee80b7 0x64c010805b0a92 0x13e43ce898910b2) (w 0x19ec33888e10d02 0x8fc3fe84c50906 0x1ffc0e288e100aa 0x98c00085fb013e)))) (q (q (q (w 0x214a010c9af0082 0x260a020c8450cde 0x212c42688431212 0x15647086970f6e) (w 0x120c33d84c50af5 0x75413180550ffa 0xaac10080ee80b7 0x2384312838d056a)) (q (w 0x15402d84070d16 0x98c11f834b0002 0x1ff2010c9af0042 0x29b2035c8050cde) (w 0x1794159805d1116 0x19bc3a840798002 0x2462628846810f 0x204ec2150001))) (q (q (w 0x86c00040a58432 0x2ae16580008153 0x2060c2c90001 0x191c00040c383ce) (w 0x32609b8000818b 0x2068c1350001 0xa9c00040d58266 0x376151800081b7)) (q (w 0x2070c12f0001 0xaac00040ed8256 0x3ce157800081df 0x207cc2ad0001) (w 0xacc000410985a2 0x4561548000821f 0x208cc21f0001 0x79400040838106))))) (q (q (q (q (w 0x47611180008237 0x2091c21d0001 0xb3c00041298542 0x4b616680008257) (w 0x2097c2a50001 0x10bc00041338d5a 0x4de30a8000826b 0x209cc72b0001)) (q (w 0x1a0c000413d8d22 0x17602e80008283 0x20bac03703b1 0x17ec00041779526) (w 0x61e359800082ff 0x20c9c8690001 0x1dc40004199938e 0x6c601b85008343))) (q (q (w 0x20d9c67d0001 0x2b8400041b58f12 0x56e0ad8000838f 0x20e6c5fd0001) (w 0x59400041cf8956 0x766130800082cb 0x2033c0670001 0x1fa4000408b8116)) (q (w 0x7763f5800083b7 0x20b6c16d0001 0x1d7c00041e18f2e 0x79e3d5800083cb) (w 0x20f4c8350001 0x724000407580ea 0x15e02b80008393 0xb020bcc1790001)))) (q (q (q (w 0x138400041f1806e 0xa6014800083ef 0x20fec5050001 0xac00041ff90aa) (w 0x7160e280008057 0x2018c0310001 0x1fbc0004203919e 0x6360c68000840f)) (q (w 0x205ac0b50001 0x1354000418f831e 0x69e0d380008413 0x20dcc1b90001) (w 0x2c2400041c18382 0x83e39f80008417 0x2017c02f0001 0x247400041918322))) (q (q (w 0x86647d8000842b 0x201bc0370425 0x7b400042138eea 0x6456800083db) (w 0xd62039c26300e5 0x86e22680f909ee 0x16f406687310819 0x86c089812f0842)) (q (w 0x8560bb8215044e 0x1b642288545095d 0xd340bb88af042a 0x131421b85170a3e) (w 0x1cc04187fd03aa 0x98c01089af0036 0x98c3fb82630e7a 0x98c0ea807300d6)))))))) (q (q (q (q (q (q (q (w 0xd3410c885a80e7 0x27c04a861f0cde 0x26bc0ea807309ba 0x85613187fe80e7) (w 0x145c02987630b3d 0x17d40b08019098a 0x44c21080d90bf2 0x2b9c578405380f2)) (q (w 0x18ec36d86ff028a 0x3240e280d300a6 0x1e4089842101a2 0x1044193809a80a7) (w 0x1a2c02981e30eb2 0x33406880c9080e 0x14e03c81130842 0x26e2fc85f502ad))) (q (q (w 0x28405181e30aa9 0x1440ba40a181b2 0x26c5a0805300a3 0x17d40b08019042a) (w 0x44c21080a10bf2 0x5fc04f826300f2 0x98c39e84070d16 0x1ffc028806a80a7)) (q (w 0x17d40b0801900a6 0x44c21080a10bf2 0x1cf4203868b00f2 0x26bc010807304c6) (w 0x354262820880d7 0x137404f809510b6 0x84039805300d6 0x238424186a10cf6)))) (q (q (q (w 0x1d545a04021935e 0x179c38f856103e2 0x39a029c7af0be6 0x2272035c1b9018a) (w 0x200a039c58901b6 0x38c02980958692 0x17e43d480e50d2e 0x252029cb4111c2)) (q (w 0x1ea43fb873d01c6 0x1a5408d80731682 0x2564d7802104c6 0x15dc3998129070d) (w 0x82427287fc8147 0x201400e80370ffe 0x44c53683ad0726 0x1a84071867f05c6))) (q (q (w 0x19ec2fc85f511c2 0x2d043d4873d0906 0x20c051811b00e6 0x26bc13180950d2a) (w 0x26c40cb401d8042 0xde1e689190e46 0x238404ac69710b9 0x1a543aa804f0ac2)) (q (w 0x21fc1eb8212809f 0x14c0a0860500e2 0x844d78695009e 0x13e00e817f04c6) (w 0x14e06e84410f25 0xd82072c07d07d9 0xf3401b858d0c2e 0x44201bc7230eaa))))) (q (q (q (q (w 0x52c36580fb0686 0x53c24d8267025a 0x242c4af800301ee 0xf34079889d092e) (w 0x3243a380c481cf 0x1c8c01b80a701ce 0x26bc34a89190b12 0x13c131801d0042)) (q (w 0x8fc46080f281cf 0x1cf207bc8e10c4a 0x3dc08980fb8cfe 0x2d042fc87a90bea) (w 0xb8c072825a81ef 0x39630c85f501c6 0x1d143a8853d0e95 0x14f43db41118e5e))) (q (q (w 0x3943ab87b10f76 0x43c15a82010222 0x1c420a7c58f01e6 0x1d5c3d887bb072a) (w 0x53c08980d501f6 0x1fdc2fc85f51682 0x98c02780e701ee 0x7601089af003a)) (q (w 0x72010c20101c9 0x155200ec2630696 0x5641d682010422 0x1408d83d914da) (w 0x13e203868b00fe 0x9bc06684210e79 0x1ffc027811301b6 0x1fdc02b807f037e)))) (q (q (q (w 0x13e00e89af04c6 0xad407a809304d9 0x24e11f80f307b2 0x1f404281610d7d) (w 0x39e0aa85f90bea 0x140df80930226 0x15c3fb807f0006 0x26bc00e804f04c6)) (q (w 0xa140db81f6809f 0xa0412585a480ff 0x6e40688165115e 0x13c03f8083041e) (w 0x130c28c4093803a 0x70c36740f78c6e 0x34415a80f7037e 0x98c077810f02f2))) (q (q (w 0x7da07bc01d0126 0x1bb413880fb8396 0x61c0798213056a 0x6fc073414f80fe) (w 0x44c064820b01cf 0x13c07b8093029e 0x6fc0e140f7803a 0x3443b6814f8daa)) (q (w 0x20aa0b2c10f02f2 0x82a0bac2130412 0x61c0ba80c9029e 0x120c350867b02ca) (w 0x3dc413858b11c2 0x13c049807f135e 0xac0aa40f7803a 0x5e416d819d037e)))))) (q (q (q (q (q (w 0x4e43d081b30f22 0x24c0f380f70232 0x26bc34a804f00fe 0x1bb200ec1ab003a) (w 0x18842a7402b8be6 0x2112027c1e30f76 0x2efc4234093905e 0x197a049c0930ac6)) (q (w 0x2941c1401f803e 0x6e207bc129014b 0x1bc07c8083014a 0x2802052c263135e) (w 0x3e405280050e1e 0xd2c13189af00de 0x27c03740a584c6 0x98c05280f30212))) (q (q (w 0x1ed433787ba80df 0x1b60b9806c814b 0x16e03789af00b5 0xe3409cc2b501e5) (w 0x8fc2fc862b029f 0x1fdc03689af00aa 0x16e037805b04c6 0x1c4409a81170285)) (q (w 0xe2c3ab87b10f5a 0x18ac15a81091202 0x158404a406d8bf2 0x2384061806d1402) (w 0x98c4018263003a 0x98c3fb82630696 0x27c036823e80df 0x1bc079801d0212)))) (q (q (q (w 0xad4084809f0056 0x54a015c06f01e6 0x2452037c129143e 0x99c3ff849d06da) (w 0x36420883270fea 0xefc0c48423019a 0x186413b889f06a6 0x5c48986550bf2)) (q (w 0x1ea440180c70ff2 0xf1403780f90402 0x81c0dc89b1075a 0x16c075873d1682) (w 0x30c47086610d2a 0xd2c131801d0056 0xba43d4401784c6 0x3cc15a823f04c6))) (q (q (w 0x98c1a580170057 0x16fa00bc2630fee 0x1664257856108a2 0x238434b85430a8a) (w 0xe1a02dc2770a3e 0x4f407780958e1e 0xc0c24f8514813f 0x120c33d805b01b2)) (q (w 0x6406c80510032 0x17d421081610f52 0x1ffc036873d0bf2 0x44c4d782631006) (w 0x201202dc01d002e 0x19c427c88590132 0x108406f80d90906 0x1dfc04c885280db))))) (q (q (q (q (w 0x108406f80d900da 0x3ac5a080890ffe 0x198402d873d0f52 0x44c00e89af11c2) (w 0x98c1a58263002e 0x289c163401786fa 0x421a851680b7 0x1a2c3ff8719098a)) (q (w 0x3cc3fe81d5080e 0x1fd408b87190212 0x1c62044c9af00db 0x103422c888b0002) (w 0x3343798ae7002a 0x562fc85f50292 0x1fd400a80d30f51 0x17e42fa80890292))) (q (q (w 0x2d040368156802b 0x26bc2fc85f5002a 0x8c038401584c6 0x1ccc302811d0066) (w 0x98c4d78695002a 0x7400b82630e7a 0x1034519814c802b 0x55c0668b4100db)) (q (w 0x17e42fa81130292 0x1e4a044c2630e7a 0x2dc06e80330046 0x5404487330c0a) (w 0x7413189af0d2a 0x2e9c4504015802e 0x12d411c81b08067 0x26bc3fc8ba71752)))) (q (q (q (w 0x49422b88e10d42 0x2fc12c4089840a 0x38c1718121024a 0x2245a08157076a) (w 0x20143fa80330316 0x244c3d485f50c9a 0x26639e89af0bf2 0xce41cb8ba70c9d)) (q (w 0x2014083843108ae 0x19842c787f90fea 0x2644d788e10d42 0x5c00e801504c6) (w 0x540b9800a802b 0x3d4208401586fa 0x1fcc08580bc802f 0x1d8c4c48317002e))) (q (q (w 0x1fe42418671098a 0x1cf43fa88030ffa 0x5400e834b0ffe 0x98c3fb8263135e) (w 0x6440d38a1e802f 0x1c5400f81b900ce 0x2d40d086a902b2 0x26bc34a80170232)) (q (w 0x45200bc015003a 0x7e0ea82b50226 0x67414381710df9 0x18dc28c8767033e) (w 0x83c0dc406780fe 0x44c08740998106 0xa606680290842 0xbe40df802d02a9))))))) (q (q (q (q (q (q (w 0x56a016c0990052 0x1cf2008c0110256 0x1fc15e8011005a 0x3bc10081a4805b) (w 0x101c345800d0256 0x84c08982be801b 0x19c0b6802f050e 0xa42fc85f5001a)) (q (w 0x26bc03f80110132 0x1cf401682bd0fea 0x20140448032801b 0x832008c73d0fea) (w 0xcc1008ba9003e 0x1a2c3f981a510ce 0x443fa86a10caa 0x344708913080e))) (q (q (w 0x5c4d78263003a 0x98c1a587f7002a 0x28a006c01500ae 0x4b445740118106) (w 0xdba00ac1e70182 0xf3c53640178d4e 0x1e200ec0c30372 0x17400e801f935e)) (q (w 0x20044e586c0805b 0x2404020402f88ea 0xad4017804f00aa 0xf2c312868b01f2) (w 0x238420383ad0176 0x75406181b914da 0x34131802d00ba 0x113200fc263003e)))) (q (q (q (w 0x242016c4750376 0x3e410080fd0b8e 0x154020838d056a 0xb4470862503aa) (w 0x1a2c1d6800d0786 0x30c1ec8a6d080e 0x14131805d03fe 0xf24225401f803e)) (q (w 0x6640c6402f88e2 0x4344d886a30d2a 0x106006802f079a 0x91a027c11b00d5) (w 0x15e23a810d03b2 0x5f411a80d7077d 0x1040b782df1546 0x4dc0ca80570402))) (q (q (w 0x26bc34a804f021e 0x15e006801f0382 0x1f4040805b0d7d 0x6540208b4100ae) (w 0x1a54027810f026e 0xda202bc01f135e 0x11d402dc44d0d62 0x1ae50f855a80cf)) (q (w 0x17e430c822f0d8d 0x22636f8b410d7e 0x10c04483a7012d 0x11dc23988b500f6) (w 0x804001802f00b6 0x1bc08f808b01f2 0x34017808300ce 0x26bc02b80030082))))) (q (q (q (q (w 0x1132017c01f04c6 0x10e23a85b702d2 0xad404482430449 0xbc08780f30402) (w 0x7e006801f0082 0x612017c1290705 0xad402bc90302f6 0x226470862501f2)) (q (w 0x344d781b901ee 0x1f7c04a40918106 0x26bc04880050112 0x1d2a044c083001a) (w 0xca043c749010e 0x26bc131808903aa 0x238431280568113 0x3cc048c2b500af))) (q (q (w 0x15204ac00d0112 0x23843128095029e 0x156044823f135e 0x282a044c0910381) (w 0x8c04885bd1396 0x1b1c11786de812b 0x25e5a085f90c32 0x8d406b82e5015d)) (q (w 0x1e541008097111e 0x186413180951682 0x1a5404480050bf2 0x154006801f0186) (w 0x2c02044c2630e7a 0x1ba04ac6191222 0x46c0e080c50d52 0x28e094806a80df)))) (q (q (q (w 0xefa05acb570d9d 0x3405a82350b2a 0x28c07c82010f52 0x1bc01189b1078a) (w 0x30c34a808904c6 0x142205ac01f00aa 0x9c411a81d30cf2 0x25c17288af0076)) (q (w 0x6bc3ca82010152 0x186434a8083012a 0x2d0400280c30bf2 0x3403780b50f52) (w 0x98c044869500aa 0x98c39e80c3003e 0x2dc408b8150803f 0x2d04163816105c6))) (q (q (w 0xaa01dc9130bb2 0x2943db401f803e 0x1564e581c88057 0x1b6a037c4750b7a) (w 0x22637086dd0cde 0x60419480631361 0x3342ca80890072 0x21c33f8b410842)) (q (w 0x244c2ec806f0056 0x344031c1b90057 0x754089800d01aa 0x1be061801f025e) (w 0x12204ac0b90a65 0x223c12680950346 0x1261c3854b0706 0xb7433c8b77112d)))))) (q (q (q (q (q (w 0x2d040248089012b 0x33448985d902ae 0x44c21087a90b2a 0x4bc131806f0e7a) (w 0x340ea80c30106 0x15c0064049803e 0x17b40778057856a 0x124068800d08ea)) (q (w 0x240436f406f803e 0x16541218089856a 0x1ee41c287b6812f 0xaa04bc2b5012e) (w 0x25c0f0819f00a2 0x58421080a10032 0x3440648113001a 0x244c2ec88e10c4a))) (q (q (w 0x1244d784070d16 0x6600f80d500de 0x6400bc0170e9d 0x66470869700de) (w 0x340c78057013d 0x1032015c9af0092 0x254044813d07e2 0x10845a080cd0b2a)) (q (w 0x44c00681570f52 0x23843128049003e 0x6413189130bb2 0x238434b802b002e) (w 0x10843c380d6802f 0x1b1a00ccb4111ea 0x1584409402b8cfe 0x238434b895b0032)))) (q (q (q (w 0x60401c8a828093 0xac0a4808501ae 0x235c384402b9682 0xac3a786a70ea2) (w 0x17e42ec862b0092 0x4bc03981b91226 0x5c089800d0106 0x35413189af0d2a)) (q (w 0xae00f80d10192 0x16f43ed837f154d 0x162401b896108ea 0xde06480d5079a) (w 0x16f42ab8a79154d 0x32406a896112b6 0x1a9c067403988ea 0x6415a87490e9e))) (q (q (w 0x44c23a803901de 0x108412180d68033 0x2d04089803991ea 0xe601c8b408093) (w 0x26bc34a80370091 0x3400f801704c6 0x1c2416286ec80a3 0x1443a786a70ea2)) (q (w 0xdc06a802b0032 0x5c13189af0d2a 0x172200cc00d003e 0x5f4013852b048a) (w 0x108406685950822 0x4ec0dc82df0e7a 0x36c08d8113040e 0xae04d8b40804f))))) (q (q (q (q (w 0x1a5401380378e7a 0x98c4d78019002e 0x9e006801f0226 0x1032028c09101dd) (w 0x14406e85bb0aae 0x44c21080cd0046 0x15e03580ee80a3 0x32c19781310865)) (q (w 0x15c054829716ee 0x1ea42ca84110352 0x584066807d00a2 0x244c2ec800d0842) (w 0x8c013801f0226 0x1a5410382630032 0x98c39e8017135e 0x7c0898263006e))) (q (q (w 0x2a8c02584be802f 0x11c101401982ce 0x9e03487fc803f 0x9a022c0d50089) (w 0x5c006880303d6 0x12ea013c9af04c6 0xf740b382dd03ea 0x5e0138017001a)) (q (w 0x1f4363892102a9 0x9e2fc8619058e 0x9a023c3cd03dd 0x1b1a013c7a90b2a) (w 0x1812025c4210b2a 0x12a028c73300a6 0xca025c02b00ee 0x16c03c81d508ea)))) (q (q (q (w 0x3413189af00ba 0x754097806280a7 0x26bc06880d50226 0x1b6a031c00d00a6) (w 0x12dc04683a7090e 0x26bc23a801b0092 0x3400b805304c6 0x1afc0a286368037)) (q (w 0x27c055801b13ca 0x26bc06480d1031e 0x6e031800d00a6 0xf0c25b830f05ed) (w 0x1084066840d0882 0x6c2024c1130072 0x235c487827300b2 0x21c3a8870911d6))) (q (q (w 0x1d143a487350e96 0x19dc315801b0092 0x344d788770bf2 0x6e02980d5002e) (w 0x12637283d505e1 0x169c03d82890b45 0xc2c1a083430916 0x12408184b7097e)) (q (w 0x63c519811f0d86 0x3e409f838680a7 0x223c30986d280b3 0x4241f486f303ae) (w 0x14c5a08059056a 0x176400b87a90e7a 0x98c00d89af1226 0x14e02e800d031e))))))))) (q (q (q (q (q (q (w 0xec0ae80e5015d 0x10345a083750056 0x43c10080b30176 0x17e4006805303fe) (w 0x6c4d788770d12 0xfbc333405384c6 0x12637282f10092 0xc3436283410d85)) (q (w 0x1660248103096e 0x7542fc8021021d 0x1645a087a90066 0x3400b826300a6) (w 0x98c39e801b135e 0x279403a88b28043 0x10841ed82271542 0x334058810302ee))) (q (q (w 0x1b402480551466 0x98c01b818f0226 0x6c4d78017001a 0xda024c0210226) (w 0x44c024826300b2 0x6c00b800d0042 0x15dc02880428037 0xa32010c4db135e)) (q (w 0x11c28d84bf020a 0x941e684970b12 0xeac2ab8642806f 0x113402d837b02f2) (w 0x11e4d782630896 0x46c032816f0381 0x155c2278a6d0006 0x22d40ed83450b42)))) (q (q (q (w 0x98c1d3804708ee 0x136c0538141135e 0x1ec4db40038042 0x20c08d804f115e) (w 0xf40f9404789b6 0x11c079816f05b6 0x214062403d83b6 0xf60ed803d0102)) (q (w 0x20c1448b61115d 0x17e407286c6808f 0x3cc15a81110402 0x76c01e8183008e) (w 0x12fc23b8473116a 0x26bc2c78003096e 0xdc5a080210282 0x5c00d826309b6))) (q (q (w 0x23d435f4003801a 0x9425b8b41074e 0x3143a38038804b 0x44c01284410816) (w 0x32426d8263014e 0x3400b801b0006 0x1d2c35b8750806f 0x11042ac8561006e)) (q (w 0x26bc131802508a2 0x6c01084db014e 0xc089800d002e 0x1c409b81008007) (w 0x98c00886050afa 0x7ea008c4db135e 0x3e40ed82b502fa 0x9632186668043))))) (q (q (q (q (w 0x155c0ed802105bd 0x12ec25b82f1004a 0x15e433340218046 0x2012012c3a70752) (w 0xde07c82b5037a 0x23c01380350371 0x142c0e8817d065a 0x9c42d386bd1592)) (q (w 0x47412d898b035e 0x1bac2b080370402 0x12ec25b8025152e 0x184c2fc861900fa) (w 0x2bc48985d90fea 0x2d0401d802b02ba 0xc4d780110042 0x6c13184db0282))) (q (q (w 0x2b22013c00d002e 0xdc1d58201131a 0x17e430c80250702 0x9630b86eb0ac2) (w 0xd6396890d0e4d 0x80428384631315 0x10ac0a580370116 0x9425f803505ba)) (q (w 0x114430b86eb0ac2 0x2bc3fa8613004e 0x57446485d90c32 0xac43b89130bf2) (w 0x98c0108b410076 0x444d784db0282 0x3400b801b0006 0xcba008c2630e7a)))) (q (q (q (w 0x1044451817d16ee 0x8c06684bb096e 0x44c015804b0842 0x98c00180110e7a) (w 0xe00680170036 0x59c25d84710031 0x134417587dc8023 0x12ec22881eb00be)) (q (w 0xc4d7801782ce 0x29642a04003801a 0xad4376827104fa 0x24c43c4019822a) (w 0x5641d682010aaa 0x46c00e802d14da 0x101c34581df001a 0x2b200dc0030082))) (q (q (w 0xcbc0db8343002a 0x134078841104da 0x1bb4138827d0a82 0x6c11f80f3056a) (w 0x56001800703be 0x6e08d80670019 0x9fc37085130db9 0x9ba00ec0ff0486)) (q (w 0x82c0f283e303fa 0x29b404180030372 0x8613189af0236 0x8400283d90399) (w 0x1a54001811b0036 0x164d78263002a 0x56086869d0085 0x7438385130e01)))))) (q (q (q (q (q (w 0x44376827d04f6 0x3cc08782b5002a 0x3400281dd047e 0x1600189af049e) (w 0x4604e802f0231 0x10fa00ac0e90dd9 0x1cf400a8203111e 0x415a88af036e)) (q (w 0x3400880f9038e 0x20c4d782630006 0x26bc13180328003 0x6e000801183aa) (w 0x4640f486a90145 0x26bc34a80030036 0xdac36840018002 0x7603e81548037))) (q (q (w 0x9b4066873d02be 0x17e42fa86ed04e2 0x7c0064021856a 0x6dc010801f8212) (w 0xc4079810f030e 0x98c0018001001a 0x13407882f88043 0x8e138827d0a82)) (q (w 0x8c012c1390dd9 0x8fc00380190246 0x117c402401983ba 0xad40ee81b70326) (w 0x204105402381e6 0x6c0118155010a 0x643fa810f0402 0x8fc203868b0042)))) (q (q (q (w 0x98c002800103ba 0xaf401940018006 0x20c04c88af03da 0xc03f89af03aa) (w 0xc40c3810e800b 0x26bc00b800c8033 0x3ec1388024802f 0x77400c8017021e)) (q (w 0x34000807f000a 0x14c2000c2630006 0x20c4d78aab1396 0x660068001025e) (w 0x33442781630841 0x49c137401b8226 0x46c131873d0036 0x34000800301b6))) (q (q (w 0x4600880198032 0x440e6850f039d 0x26bc34a80030032 0x1462008c0010236) (w 0xad40c2827113f2 0x17e4315801101de 0x406480d10006 0x27406e83828033)) (q (w 0x2d240b380188037 0x400680310036 0x5200cc003135e 0x6443881b7003e) (w 0x3bc15a80ab0212 0x26bc00880010036 0x5600680030062 0x9c4066842110a1))))) (q (q (q (q (w 0x238434b81b50266 0x640db81ac8033 0x64410b856107ba 0xc400a81190ab6) (w 0x40898695001a 0x564d780030022 0x9c439e88930841 0x662fc862b030a)) (q (w 0x44c00c82b501dd 0xc13180110002 0x51401f84988033 0x3040968ae90336) (w 0x3b40b38003028e 0x884077800101c2 0x98c00c800b02d6 0x7e2005c0150022))) (q (q (w 0x740b04019920e 0xd9200dc9130bb2 0x82c06480e105f2 0x44c21080cd01ce) (w 0x48c48986550022 0x80400c82630002 0xc4d780150016 0x1c02281a48033)) (q (w 0x2c10082630032 0x400684070d16 0x1aa402b4007935e 0xc00a80070232) (w 0x1e00889af0d2a 0x1600382630009 0x1cf43768029110d 0xc0038005056a)))) (q (q (w 0x5c00280ef04c6 0x1cf400b801a8017 0x98c01880fb04ba 0x140058119030e) (w 0x1fc00680010226 0x628e8003000e 0x3c00040038012 0x1840098000800b)) (w 0x50006 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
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
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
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
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z524 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z529 := (m.upC 10 0 [14, 2, 26] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z536 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z597 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z621 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z630 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z632 := (m.upC 12 0 [14, 4, 28] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z640 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z650 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z652 := (m.upC 12 1 [13, 4, 28] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z667 := (m.lowC 12 1 [13, 14, 8, 28, 44] (by decide))
  have Z668 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z707 := (m.upC 13 1 [12, 29, 45] (by decide))
  have Z713 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z715 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z725 := (m.upC 14 0 [15, 12, 10] (by decide))
  have Z735 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z814 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z816 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z818 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z940 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z952 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z963 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1012 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1046 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1052 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1057 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1119 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1121 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1168 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1176 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1236 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1254 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1259 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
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
  have Z1288 := (m.sepC 25 (by decide))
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
  have Z1328 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1334 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1343 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1375 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1391 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1392 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1393 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1395 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1400 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1401 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1424 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1428 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1429 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1430 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1436 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1441 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1446 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1452 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1453 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1464 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1525 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1547 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1548 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1557 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1560 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1569 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1572 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1620 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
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
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1729 := (m.lowC 33 0 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1730 := (m.upC 33 1 [32, 35] (by decide))
  have Z1732 := (m.upC 33 1 [32, 41] (by decide))
  have Z1735 := (m.upC 33 1 [35, 37] (by decide))
  have Z1736 := (m.upC 33 1 [35, 41] (by decide))
  have Z1737 := (m.upC 33 1 [35, 49] (by decide))
  have Z1739 := (m.upC 33 1 [37, 41] (by decide))
  have Z1742 := (m.upC 33 1 [41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [32, 35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1756 := (m.upC 34 0 [35, 50, 2] (by decide))
  have Z1766 := (m.upC 34 0 [42, 50, 2] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1779 := (m.upC 34 1 [35, 38, 2] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1781 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1792 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1882 := (m.upC 36 1 [37, 38, 4] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1887 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1893 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1898 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1899 := (m.lowC 36 1 [37, 38, 32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1916 := (m.upC 37 0 [39, 33, 45] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1987 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z1990 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z1996 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2006 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2041 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2044 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2046 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2088 := (m.lowC 40 0 [41, 42, 32, 56, 8] (by decide))
  have Z2089 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2091 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2094 := (m.upC 40 1 [41, 42, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2097 := (m.upC 40 1 [41, 44, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2103 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2111 := (m.lowC 40 1 [41, 42, 44, 32, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2114 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2131 := (m.upC 41 0 [43, 33, 57] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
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
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2561 := (m.upC 49 0 [57, 33, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2671 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2948 := (m.upC 56 1 [57, 40, 24] (by decide))
  have Z2959 := (m.lowC 56 1 [57, 58, 60, 48, 40] (by decide))
  have Z2960 := (m.lowC 56 1 [57, 58, 60, 48, 24] (by decide))
  have Z2961 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2964 := (m.lowC 56 1 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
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
  have Z3010 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z3013 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z3015 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z3016 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3017 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3071 := (m.sepC 59 (by decide))
  have Z3085 := (m.upC 59 0 [57, 51, 43] (by decide))
  have Z3087 := (m.upC 59 0 [57, 43, 27] (by decide))
  have Z3091 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3112 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3118 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3119 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3120 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3122 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3222 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3228 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3250 := (m.upC 62 1 [63, 54] (by decide))
  have Z3260 := (m.upC 62 1 [54, 46] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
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
  have Z3897 := (m.pairC 7 0 14 0 (by decide))
  have Z3898 := (m.pairC 7 0 16 0 (by decide))
  have Z3899 := (m.pairC 7 0 16 1 (by decide))
  have Z3900 := (m.pairC 7 0 22 0 (by decide))
  have Z3901 := (m.pairC 7 0 26 0 (by decide))
  have Z3902 := (m.pairC 7 0 28 0 (by decide))
  have Z3904 := (m.pairC 7 0 32 0 (by decide))
  have Z3905 := (m.pairC 7 0 32 1 (by decide))
  have Z3906 := (m.pairC 7 0 38 0 (by decide))
  have Z3907 := (m.pairC 7 0 42 0 (by decide))
  have Z3908 := (m.pairC 7 0 44 0 (by decide))
  have Z3909 := (m.pairC 7 0 47 0 (by decide))
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3919 := (m.pairC 11 0 14 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3927 := (m.pairC 11 0 32 1 (by decide))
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
  have Z3940 := (m.pairC 13 0 14 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
  have Z3942 := (m.pairC 13 0 16 1 (by decide))
  have Z3943 := (m.pairC 13 0 22 0 (by decide))
  have Z3944 := (m.pairC 13 0 26 0 (by decide))
  have Z3945 := (m.pairC 13 0 28 0 (by decide))
  have Z3947 := (m.pairC 13 0 32 0 (by decide))
  have Z3948 := (m.pairC 13 0 32 1 (by decide))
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
  have Z3961 := (m.pairC 14 0 16 0 (by decide))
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
  have Z3973 := (m.pairC 14 0 49 0 (by decide))
  have Z3974 := (m.pairC 14 0 49 1 (by decide))
  have Z3975 := (m.pairC 14 0 50 0 (by decide))
  have Z3976 := (m.pairC 14 0 52 0 (by decide))
  have Z3978 := (m.pairC 14 0 56 0 (by decide))
  have Z3979 := (m.pairC 14 0 59 0 (by decide))
  have Z3980 := (m.pairC 14 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3990 := (m.pairC 16 0 32 1 (by decide))
  have Z3991 := (m.pairC 16 1 32 0 (by decide))
  have Z3992 := (m.pairC 16 1 32 1 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4003 := (m.pairC 16 1 49 0 (by decide))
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
  have Z4031 := (m.pairC 22 0 56 0 (by decide))
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4037 := (m.pairC 26 0 32 1 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4048 := (m.pairC 26 0 59 0 (by decide))
  have Z4049 := (m.pairC 26 0 61 0 (by decide))
  have Z4052 := (m.pairC 28 0 32 1 (by decide))
  have Z4053 := (m.pairC 28 0 38 0 (by decide))
  have Z4054 := (m.pairC 28 0 42 0 (by decide))
  have Z4055 := (m.pairC 28 0 44 0 (by decide))
  have Z4056 := (m.pairC 28 0 47 0 (by decide))
  have Z4057 := (m.pairC 28 0 49 0 (by decide))
  have Z4059 := (m.pairC 28 0 50 0 (by decide))
  have Z4060 := (m.pairC 28 0 52 0 (by decide))
  have Z4063 := (m.pairC 28 0 59 0 (by decide))
  have Z4064 := (m.pairC 28 0 61 0 (by decide))
  have Z4079 := (m.pairC 32 0 38 0 (by decide))
  have Z4080 := (m.pairC 32 1 38 0 (by decide))
  have Z4082 := (m.pairC 32 1 42 0 (by decide))
  have Z4084 := (m.pairC 32 1 44 0 (by decide))
  have Z4086 := (m.pairC 32 1 47 0 (by decide))
  have Z4089 := (m.pairC 32 1 49 0 (by decide))
  have Z4090 := (m.pairC 32 1 49 1 (by decide))
  have Z4091 := (m.pairC 32 0 50 0 (by decide))
  have Z4092 := (m.pairC 32 1 50 0 (by decide))
  have Z4093 := (m.pairC 32 0 52 0 (by decide))
  have Z4094 := (m.pairC 32 1 52 0 (by decide))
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
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4130 := (m.pairC 44 0 56 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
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
  intro h24 h32 h39 h55 h56 h59 h61 h79 h95 h108 h119 h123 h125
  have u24 := posOk (f:=f) (i:=24) ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mpr h24)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u39 := negOk (f:=f) (i:=39) (fun eq => h39 ((cell (p:=z) (x:=38) (s:=0) (by decide) (by decide)).mp eq))
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := negOk (f:=f) (i:=79) (fun eq => h79 ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u108 := negOk (f:=f) (i:=108) (fun eq => h108 ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := posOk (f:=f) (i:=119) ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mpr h119)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u18 := Z883
  have u82 := Z884
  have u88 := (R u24 Z1182 24)
  have u23 := (R u56 (R u32 (R u24 Z1191 24) 32) 56)
  have u22 := (R u56 (R u32 (R u24 Z1197 24) 32) 56)
  have u20 := (R u56 (R u32 (R u24 Z1200 24) 32) 56)
  have u8 := (R u56 (R u32 (R u24 Z1202 24) 32) 56)
  have u96 := (R u32 Z1606 32)
  have u34 := Z1712
  have u98 := Z1713
  have u120 := (R u56 Z2859 56)
  have u63 := Z3230
  have u127 := Z3231
  have u128 := (R u127 (R u119 Z3250 119) 127)
  have u111 := (R u127 (R u119 Z3260 119) 127)
  have u64 := (R u63 (R u56 (R u32 Z3273 32) 56) 63)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2574537 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),(R Z4111 u39 39),(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1235,(R Z2191 u59 59),Z3496⟩,⟨Z329,Z1424,Z2365,Z3826⟩,⟨Z593,(R u98 (R u65 Z1695 65) 98),(R Z2671 u20 20),Z3935⟩,⟨Z821,(R u98 Z1942 98),Z3003,Z4014⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4132,(R u1 Z104 1),(R u1 Z104 1)⟩,Z1277,Z2233,Z3602⟩,⟨(R u1 Z420 1),Z1478,(R u63 Z2394 63),Z3873⟩,⟨Z631,Z1777,(R u56 Z2755 56),Z3953⟩,⟨(R u82 Z906 82),Z2042,(R (R (R Z3118 u108 108) u123 123) u128 128),(R Z4032 u23 23)⟩⟩,⟨⟨⟨Z176,Z4153,Z176,Z176⟩,(R u82 Z1323 82),Z2309,Z3654⟩,⟨Z488,(R u32 Z1512 32),(R (R Z2487 u108 108) u128 128),(R Z3898 u8 8)⟩,⟨Z671,(R u98 Z1828 98),(R u56 Z2871 56),(R Z3971 u79 79)⟩,⟨Z961,Z2089,(R u63 Z3246 63),Z4054⟩⟩,⟨⟨(R u65 Z231 65),Z1375,Z2341,Z3758⟩,⟨Z530,(R u63 (R u32 Z1563 32) 63),(R u98 (R u82 Z2587 82) 98),(R Z3917 u8 8)⟩,⟨Z748,Z1893,Z2965,Z3992⟩,⟨Z1057,(R u34 Z2122 34),Z3382,Z4092⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4115,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1247,(R (R (R Z2217 u108 108) u111 111) u123 123),Z3521⟩,⟨Z336,Z1436,Z2370,Z3835⟩,⟨(R Z613 u108 108),(R u98 Z1732 98),(R Z2694 u120 120),(R Z3940 u79 79)⟩,⟨(R u18 (R u1 Z833 1) 18),(R u98 Z1949 98),Z3015,(R Z4018 u23 23)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4139,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1286,Z2242,Z3617⟩,⟨(R u1 Z426 1),(R Z1494 u95 95),Z2446,Z3877⟩,⟨Z640,Z1790,Z2787,Z3958⟩,⟨(R u82 Z912 82),Z2055,Z3177,(R Z4038 u39 39)⟩⟩,⟨⟨⟨(R Z190 u66 66),Z4159,(R Z190 u66 66),(R Z190 u66 66)⟩,(R u82 Z1331 82),(R Z2324 u111 111),Z3704⟩,⟨(R Z509 u66 66),Z1532,Z2513,(R Z3902 u8 8)⟩,⟨Z707,(R u98 Z1841 98),(R (R u56 (R Z2880 u55 55) 56) u64 64),(R Z3975 u79 79)⟩,⟨(R u82 Z998 82),Z2096,Z3321,Z4059⟩⟩,⟨⟨(R u65 Z238 65),(R (R Z1390 u95 95) u123 123),Z2345,Z3773⟩,⟨Z541,(R u32 Z1618 32),(R (R Z2616 u55 55) u59 59),Z3921⟩,⟨Z778,Z1901,Z2971,Z3997⟩,⟨Z1069,(R u34 Z2132 34),Z3446,Z4098⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4119,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1259,(R (R (R Z2221 u108 108) u111 111) u123 123),Z3559⟩,⟨Z392,Z1447,Z2376,Z3848⟩,⟨(R Z617 u108 108),(R u98 Z1739 98),(R (R Z2721 u55 55) u61 61),Z3944⟩,⟨(R u82 (R u65 Z859 65) 82),(R u119 Z1996 119),Z3085,(R Z4023 u23 23)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4143,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u18 Z1297 18),Z2283,Z3633⟩,⟨(R u65 Z443 65),(R Z1498 u125 125),(R Z2458 u64 64),Z3882⟩,⟨Z653,Z1799,(R Z2802 u120 120),(R Z3962 u79 79)⟩,⟨Z937,Z2067,(R (R Z3200 u61 61) u64 64),Z4042⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4166,(R u1 Z206 1),(R u1 Z206 1)⟩,Z1343,Z2329,Z3733⟩,⟨Z517,Z1536,Z2539,(R Z3907 u8 8)⟩,⟨Z718,Z1872,(R (R Z2934 u59 59) u61 61),(R Z3980 u79 79)⟩,⟨(R u82 Z1012 82),Z2106,Z3327,(R Z4079 u39 39)⟩⟩,⟨⟨Z276,Z1394,Z2356,Z3789⟩,⟨Z548,Z1659,(R u119 Z2626 119),Z3927⟩,⟨Z784,(R u34 Z1910 34),Z2989,Z4004⟩,⟨(R u82 Z1109 82),(R u98 Z2152 98),Z3462,Z4102⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),Z4127,(R u1 Z99 1),(R u1 Z99 1)⟩,Z1267,Z2228,Z3579⟩,⟨(R Z403 u88 88),(R Z1469 u61 61),Z2380,Z3860⟩,⟨Z625,Z1754,Z2736,(R Z3949 u39 39)⟩,⟨(R (R (R u18 (R Z900 u2 2) 18) u20 20) u22 22),(R u56 Z2028 56),(R (R Z3093 u59 59) u64 64),(R Z4027 u23 23)⟩⟩,⟨⟨⟨Z172,Z4149,Z172,Z172⟩,(R u18 Z1306 18),(R Z2299 u61 61),Z3641⟩,⟨(R u65 Z450 65),(R u32 Z1503 32),(R (R Z2483 u108 108) u111 111),Z3886⟩,⟨(R Z665 u79 79),(R u34 Z1810 34),(R u127 (R u119 Z2849 119) 127),(R Z3967 u79 79)⟩,⟨Z949,Z2080,(R (R Z3225 u125 125) u128 128),Z4048⟩⟩,⟨⟨(R u1 Z213 1),(R Z1366 u59 59),Z2333,Z3745⟩,⟨Z524,(R Z1548 u96 96),(R u34 (R u18 Z2561 18) 34),(R Z3911 u8 8)⟩,⟨Z722,Z1882,(R (R Z2959 u123 123) u125 125),Z3984⟩,⟨(R (R Z1044 u22 22) u23 23),Z2114,Z3337,Z4086⟩⟩,⟨⟨Z288,(R u32 Z1406 32),Z2361,Z3805⟩,⟨(R Z560 u79 79),(R u34 (R u1 Z1669 1) 34),(R u56 Z2652 56),Z3931⟩,⟨(R u32 Z796 32),(R u34 Z1922 34),Z2994,Z4008⟩,⟨(R Z1126 u88 88),Z2170,Z3489,(R Z4106 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z24 65),(R Z4112 u39 39),(R u65 Z24 65),(R u65 Z24 65)⟩,Z1236,(R Z2193 u59 59),Z3498⟩,⟨Z330,Z1428,Z2367,Z3829⟩,⟨Z594,(R u34 Z1719 34),Z2681,Z3937⟩,⟨(R (R Z824 u79 79) u96 96),(R u98 Z1943 98),Z3004,Z4015⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4133,(R u65 Z115 65),(R u65 Z115 65)⟩,Z1280,Z2235,Z3613⟩,⟨(R u1 Z421 1),Z1479,(R u63 Z2398 63),Z3874⟩,⟨Z632,Z1779,(R u56 Z2756 56),Z3954⟩,⟨(R u82 Z907 82),Z2044,(R (R Z3119 u123 123) u128 128),(R Z4033 u23 23)⟩⟩,⟨⟨⟨Z177,Z4155,Z177,Z177⟩,(R u82 Z1325 82),Z2311,Z3661⟩,⟨Z489,(R u32 Z1513 32),Z2488,(R Z3899 u8 8)⟩,⟨Z694,(R u98 Z1829 98),(R u56 (R u24 Z2872 24) 56),(R Z3972 u79 79)⟩,⟨Z963,Z2091,(R (R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63) u64 64),Z4055⟩⟩,⟨⟨(R u65 Z232 65),Z1381,Z2342,Z3760⟩,⟨Z531,(R u63 Z1569 63),Z2598,Z3918⟩,⟨Z749,Z1898,Z2966,(R Z3993 u39 39)⟩,⟨Z1058,(R u34 Z2125 34),Z3385,Z4093⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4116,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1248,(R (R Z2218 u108 108) u111 111),Z3524⟩,⟨Z342,Z1440,Z2371,Z3837⟩,⟨(R Z614 u108 108),(R u98 Z1735 98),(R Z2696 u120 120),Z3941⟩,⟨(R u18 (R u1 Z836 1) 18),Z1985,Z3016,(R Z4020 u23 23)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4140,(R u65 Z126 65),(R u65 Z126 65)⟩,Z1288,Z2247,Z3619⟩,⟨(R u65 Z437 65),(R (R Z1495 u95 95) u125 125),Z2448,Z3879⟩,⟨Z650,Z1792,Z2788,Z3959⟩,⟨(R u82 Z914 82),(R Z2060 u120 120),Z3194,Z4039⟩⟩,⟨⟨⟨(R Z191 u66 66),Z4160,(R Z191 u66 66),(R Z191 u66 66)⟩,(R u82 Z1332 82),(R (R Z2325 u111 111) u125 125),Z3719⟩,⟨(R Z510 u66 66),Z1533,Z2525,(R Z3904 u8 8)⟩,⟨Z713,(R Z1850 u108 108),Z2912,(R Z3976 u79 79)⟩,⟨(R u82 Z1000 82),Z2097,Z3323,Z4060⟩⟩,⟨⟨(R u65 Z239 65),(R Z1391 u123 123),Z2351,Z3774⟩,⟨Z542,(R u32 (R u24 Z1620 24) 32),(R (R Z2619 u55 55) u59 59),(R Z3922 u23 23)⟩,⟨(R u32 Z780 32),Z1903,Z2972,Z3999⟩,⟨Z1070,(R u34 Z2134 34),Z3456,Z4099⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4123,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1260,(R (R Z2222 u111 111) u123 123),Z3560⟩,⟨(R Z400 u88 88),Z1452,Z2377,Z3849⟩,⟨Z618,(R u98 Z1742 98),(R (R Z2722 u55 55) u61 61),Z3945⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z2006 u111 111),Z3087,(R Z4024 u23 23)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4144,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u18 Z1299 18),Z2285,Z3635⟩,⟨(R u65 Z446 65),(R (R Z1499 u95 95) u125 125),(R Z2459 u64 64),Z3883⟩,⟨Z654,(R u34 Z1800 34),(R u127 (R u119 Z2843 119) 127),(R (R Z3963 u23 23) u79 79)⟩,⟨(R (R Z938 u20 20) u23 23),Z2070,(R (R Z3201 u61 61) u64 64),Z4043⟩⟩,⟨⟨⟨(R u1 Z207 1),Z4167,(R u1 Z207 1),(R u1 Z207 1)⟩,Z1344,Z2330,Z3735⟩,⟨Z518,Z1545,(R u34 (R u18 Z2551 18) 34),(R Z3908 u8 8)⟩,⟨Z719,(R Z1874 u39 39),(R (R Z2935 u59 59) u61 61),(R Z3981 u23 23)⟩,⟨(R Z1021 u88 88),Z2109,Z3328,(R Z4080 u39 39)⟩⟩,⟨⟨Z281,(R u32 Z1395 32),Z2357,Z3800⟩,⟨Z554,(R u34 (R u1 Z1663 1) 34),(R u119 Z2633 119),(R Z3928 u39 39)⟩,⟨(R u32 Z787 32),(R u34 Z1916 34),Z2990,Z4005⟩,⟨(R u82 Z1119 82),(R u98 Z2160 98),Z3465,(R Z4103 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z100 1),Z4128,(R u1 Z100 1),(R u1 Z100 1)⟩,Z1268,Z2229,Z3582⟩,⟨(R Z404 u88 88),(R Z1470 u61 61),Z2381,Z3861⟩,⟨Z627,Z1756,(R u119 Z2739 119),Z3950⟩,⟨(R u82 Z901 82),(R (R Z2033 u8 8) u39 39),(R (R Z3094 u59 59) u64 64),(R Z4028 u23 23)⟩⟩,⟨⟨⟨Z173,Z4150,Z173,Z173⟩,(R u82 Z1316 82),(R Z2300 u61 61),Z3642⟩,⟨(R u65 Z452 65),(R u32 Z1504 32),(R (R (R Z2484 u108 108) u111 111) u128 128),(R Z3895 u8 8)⟩,⟨(R Z666 u79 79),(R u34 Z1813 34),(R u127 (R u119 Z2850 119) 127),(R Z3968 u79 79)⟩,⟨Z951,Z2083,(R (R Z3226 u125 125) u128 128),Z4049⟩⟩,⟨⟨(R u65 Z225 65),(R Z1367 u59 59),Z2335,Z3746⟩,⟨Z525,(R Z1552 u96 96),(R u98 (R u82 Z2577 82) 98),(R Z3912 u8 8)⟩,⟨Z725,Z1886,(R (R Z2960 u123 123) u125 125),Z3985⟩,⟨(R (R Z1046 u22 22) u23 23),Z2115,Z3339,Z4089⟩⟩,⟨⟨(R Z298 u66 66),(R u32 Z1407 32),Z2362,Z3806⟩,⟨(R Z561 u79 79),(R u98 (R u65 Z1689 65) 98),(R u56 Z2653 56),Z3932⟩,⟨Z814,(R u98 Z1932 98),Z2995,Z4011⟩,⟨(R u119 Z1168 119),Z2172,Z3491,(R Z4107 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z25 65),(R Z4113 u39 39),(R u65 Z25 65),(R u65 Z25 65)⟩,Z1239,(R Z2195 u59 59),Z3500⟩,⟨Z332,Z1429,Z2368,Z3830⟩,⟨Z597,(R u34 (R Z1729 u2 2) 34),Z2682,Z3938⟩,⟨(R (R Z826 u79 79) u96 96),(R u98 Z1944 98),Z3010,Z4016⟩⟩,⟨⟨⟨(R u65 Z116 65),Z4135,(R u65 Z116 65),(R u65 Z116 65)⟩,Z1282,Z2239,Z3614⟩,⟨(R u1 Z423 1),Z1481,(R u63 Z2401 63),Z3875⟩,⟨Z633,Z1780,(R u56 Z2767 56),Z3955⟩,⟨(R u82 Z909 82),Z2046,(R (R (R Z3120 u108 108) u123 123) u128 128),Z4034⟩⟩,⟨⟨⟨Z184,Z4156,Z184,Z184⟩,(R u82 Z1328 82),Z2320,Z3691⟩,⟨Z497,(R u32 Z1516 32),Z2499,(R (R Z3900 u8 8) u23 23)⟩,⟨Z695,(R u98 Z1837 98),(R u56 (R u24 Z2875 24) 56),(R Z3973 u79 79)⟩,⟨Z966,Z2093,Z3317,Z4056⟩⟩,⟨⟨(R u65 Z233 65),(R Z1388 u95 95),Z2343,Z3762⟩,⟨Z532,(R u63 Z1572 63),Z2610,(R Z3919 u79 79)⟩,⟨Z750,Z1899,Z2968,(R Z3994 u39 39)⟩,⟨Z1063,(R u34 Z2128 34),Z3390,Z4094⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4117,(R u65 Z29 65),(R u65 Z29 65)⟩,Z1251,(R (R (R Z2219 u108 108) u111 111) u123 123),Z3525⟩,⟨(R Z350 u79 79),(R Z1441 u96 96),Z2374,Z3842⟩,⟨(R Z615 u108 108),(R u98 Z1736 98),Z2700,Z3942⟩,⟨(R u18 (R u1 Z838 1) 18),(R u119 Z1987 119),Z3017,(R Z4021 u23 23)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4141,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u18 Z1290 18),Z2276,Z3620⟩,⟨(R u65 Z440 65),(R (R Z1496 u95 95) u125 125),Z2453,Z3880⟩,⟨Z651,Z1793,Z2799,Z3960⟩,⟨(R u82 (R Z916 u66 66) 82),Z2064,(R (R Z3198 u61 61) u64 64),Z4040⟩⟩,⟨⟨⟨Z194,Z4161,Z194,Z194⟩,(R u82 Z1334 82),(R (R Z2326 u111 111) u125 125),Z3722⟩,⟨Z512,Z1534,Z2537,(R Z3905 u8 8)⟩,⟨Z715,Z1852,Z2922,(R Z3978 u79 79)⟩,⟨(R u82 Z1010 82),Z2102,Z3324,Z4063⟩⟩,⟨⟨Z244,(R (R Z1392 u95 95) u123 123),Z2354,Z3784⟩,⟨Z546,(R u32 (R u24 Z1623 24) 32),(R (R Z2620 u55 55) u59 59),Z3923⟩,⟨Z781,Z1905,Z2977,Z4000⟩,⟨Z1072,(R u98 Z2148 98),Z3458,Z4100⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u66 66),Z4124,(R (R u65 Z34 65) u66 66),(R (R u65 Z34 65) u66 66)⟩,Z1262,Z2224,Z3561⟩,⟨Z401,Z1453,Z2378,Z3854⟩,⟨Z621,(R u98 (R Z1745 u66 66) 98),(R (R Z2724 u55 55) u61 61),Z3947⟩,⟨(R u82 (R u65 Z864 65) 82),Z2011,Z3091,(R Z4025 u23 23)⟩⟩,⟨⟨⟨Z139,Z4147,Z139,Z139⟩,(R u18 Z1302 18),Z2294,Z3637⟩,⟨(R u65 Z447 65),Z1500,(R Z2460 u64 64),Z3884⟩,⟨Z663,(R u34 Z1801 34),(R u127 (R u119 Z2846 119) 127),(R Z3964 u79 79)⟩,⟨(R (R Z940 u20 20) u23 23),Z2076,Z3222,Z4044⟩⟩,⟨⟨(R u1 Z211 1),(R Z1363 u59 59),Z2331,Z3739⟩,⟨Z519,Z1546,(R u34 (R u18 Z2557 18) 34),(R Z3909 u8 8)⟩,⟨Z720,(R Z1875 u39 39),(R (R Z2938 u59 59) u61 61),(R Z3982 u23 23)⟩,⟨Z1023,Z2111,Z3333,Z4082⟩⟩,⟨⟨Z282,(R u32 Z1400 32),Z2358,Z3801⟩,⟨Z558,(R u34 (R u1 Z1666 1) 34),(R Z2644 u123 123),Z3929⟩,⟨(R u32 Z789 32),(R u34 Z1917 34),Z2991,Z4006⟩,⟨(R u82 Z1120 82),(R u98 Z2161 98),Z3467,(R Z4104 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),Z4130,(R u1 Z101 1),(R u1 Z101 1)⟩,Z1273,Z2230,Z3591⟩,⟨(R Z405 u88 88),(R Z1471 u61 61),(R u63 Z2385 63),Z3866⟩,⟨Z628,Z1766,(R Z2751 u125 125),Z3951⟩,⟨(R u82 Z902 82),Z2039,(R (R Z3096 u59 59) u64 64),(R Z4029 u23 23)⟩⟩,⟨⟨⟨Z174,Z4151,Z174,Z174⟩,(R u82 Z1319 82),(R Z2302 u61 61),Z3644⟩,⟨Z455,Z1507,(R (R Z2485 u111 111) u128 128),(R Z3896 u8 8)⟩,⟨(R Z667 u79 79),Z1824,(R u127 (R u119 Z2852 119) 127),(R (R Z3969 u39 39) u79 79)⟩,⟨Z952,Z2086,(R (R Z3227 u125 125) u128 128),Z4052⟩⟩,⟨⟨(R u65 Z226 65),Z1369,Z2337,Z3749⟩,⟨Z528,(R u63 (R u32 Z1557 32) 63),(R u98 (R u82 Z2583 82) 98),(R Z3913 u8 8)⟩,⟨Z735,Z1887,(R (R Z2961 u123 123) u125 125),Z3990⟩,⟨Z1051,Z2117,Z3341,Z4090⟩⟩,⟨⟨Z300,(R u32 Z1413 32),Z2363,Z3813⟩,⟨(R Z563 u79 79),(R u98 (R u65 Z1692 65) 98),Z2655,Z3933⟩,⟨Z816,(R u98 Z1936 98),Z2997,Z4012⟩,⟨(R u119 Z1171 119),Z2174,Z3493,(R Z4108 u39 39)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z26 65),Z4114,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1242,(R Z2196 u59 59),Z3517⟩,⟨Z333,Z1430,Z2369,Z3833⟩,⟨Z612,(R u98 Z1730 98),Z2693,Z3939⟩,⟨Z830,(R u98 Z1948 98),Z3013,(R Z4017 u23 23)⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4136,(R u65 Z118 65),(R u65 Z118 65)⟩,Z1285,Z2240,Z3616⟩,⟨(R u1 Z424 1),Z1490,Z2435,Z3876⟩,⟨Z634,Z1781,(R Z2778 u22 22),Z3956⟩,⟨(R u82 Z910 82),Z2052,(R (R (R Z3122 u108 108) u123 123) u128 128),Z4037⟩⟩,⟨⟨⟨Z185,Z4157,Z185,Z185⟩,(R u82 Z1329 82),(R (R Z2323 u111 111) u125 125),Z3697⟩,⟨Z498,(R Z1525 u22 22),Z2511,(R Z3901 u8 8)⟩,⟨Z703,(R u98 Z1838 98),(R u56 (R u24 Z2878 24) 56),(R Z3974 u79 79)⟩,⟨Z967,Z2094,Z3318,Z4057⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z1389 u95 95) u123 123),Z2344,Z3763⟩,⟨Z536,(R u32 (R u24 Z1617 24) 32),(R (R Z2615 u55 55) u59 59),Z3920⟩,⟨Z777,Z1900,Z2969,Z3996⟩,⟨Z1064,(R u34 Z2131 34),Z3422,Z4097⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4118,(R u65 Z30 65),(R u65 Z30 65)⟩,Z1254,(R (R Z2220 u108 108) u123 123),Z3553⟩,⟨(R Z351 u79 79),(R Z1446 u96 96),Z2375,Z3845⟩,⟨(R Z616 u108 108),(R u98 Z1737 98),Z2706,(R Z3943 u23 23)⟩,⟨(R u18 (R u1 Z840 1) 18),(R u119 Z1990 119),Z3071,(R (R Z4022 u23 23) u39 39)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4142,(R u65 Z128 65),(R u65 Z128 65)⟩,(R u18 Z1293 18),Z2281,Z3632⟩,⟨(R u65 Z441 65),(R (R Z1497 u95 95) u125 125),(R Z2456 u64 64),Z3881⟩,⟨Z652,Z1795,(R Z2800 u120 120),(R Z3961 u79 79)⟩,⟨Z917,Z2065,(R (R Z3199 u61 61) u64 64),Z4041⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4165,(R u1 Z205 1),(R u1 Z205 1)⟩,Z1341,(R (R Z2328 u111 111) u125 125),Z3726⟩,⟨Z513,Z1535,Z2538,(R (R Z3906 u8 8) u39 39)⟩,⟨Z716,Z1860,(R (R Z2933 u59 59) u61 61),(R Z3979 u79 79)⟩,⟨(R u82 Z1011 82),Z2103,Z3325,Z4064⟩⟩,⟨⟨Z275,(R (R Z1393 u95 95) u123 123),Z2355,Z3787⟩,⟨Z547,(R (R u32 Z1629 32) u64 64),Z2623,Z3924⟩,⟨(R u32 Z783 32),(R u34 Z1906 34),Z2978,Z4003⟩,⟨(R u82 Z1107 82),(R u98 Z2151 98),Z3460,Z4101⟩⟩⟩,⟨⟨⟨⟨Z88,Z4125,Z88,Z88⟩,Z1265,Z2226,Z3575⟩,⟨(R Z402 u88 88),Z1464,Z2379,Z3858⟩,⟨Z622,Z1746,(R (R Z2726 u55 55) u61 61),Z3948⟩,⟨(R u82 (R u65 Z866 65) 82),(R u56 Z2025 56),(R (R Z3092 u59 59) u64 64),(R Z4026 u23 23)⟩⟩,⟨⟨⟨(R (R (R Z162 u2 2) u8 8) u20 20),Z4148,(R (R (R Z162 u2 2) u8 8) u20 20),(R (R (R Z162 u2 2) u8 8) u20 20)⟩,(R u18 Z1303 18),(R Z2297 u61 61),Z3639⟩,⟨(R u65 Z449 65),(R u32 Z1501 32),(R (R (R Z2482 u108 108) u111 111) u128 128),Z3885⟩,⟨Z664,(R u34 Z1802 34),(R u127 (R u119 Z2847 119) 127),(R Z3965 u79 79)⟩,⟨Z948,Z2077,(R (R Z3224 u125 125) u128 128),Z4045⟩⟩,⟨⟨(R u1 Z212 1),(R Z1364 u59 59),Z2332,Z3742⟩,⟨Z522,(R Z1547 u96 96),(R u34 (R u18 Z2560 18) 34),(R Z3910 u8 8)⟩,⟨Z721,Z1880,Z2948,Z3983⟩,⟨Z1043,Z2112,Z3335,Z4084⟩⟩,⟨⟨Z287,(R u32 Z1401 32),Z2359,Z3803⟩,⟨(R Z559 u79 79),(R u34 (R u1 Z1668 1) 34),Z2647,Z3930⟩,⟨(R u32 Z793 32),(R u34 Z1918 34),Z2992,Z4007⟩,⟨(R u82 Z1121 82),(R u98 Z2163 98),Z3488,(R Z4105 u39 39)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4131,(R u1 Z102 1),(R u1 Z102 1)⟩,Z1274,Z2231,Z3596⟩,⟨Z406,(R Z1473 u61 61),(R u63 Z2392 63),Z3868⟩,⟨Z630,(R Z1768 u39 39),Z2753,Z3952⟩,⟨(R u82 Z903 82),Z2041,Z3112,(R Z4031 u23 23)⟩⟩,⟨⟨⟨Z175,Z4152,Z175,Z175⟩,(R u82 Z1322 82),Z2307,Z3651⟩,⟨Z486,Z1510,(R (R (R Z2486 u108 108) u111 111) u128 128),(R (R Z3897 u8 8) u79 79)⟩,⟨(R Z668 u79 79),(R u98 Z1826 98),(R (R u119 Z2855 119) u120 120),(R Z3970 u79 79)⟩,⟨Z960,Z2088,(R Z3228 u125 125),(R Z4053 u39 39)⟩⟩,⟨⟨(R u65 Z227 65),Z1370,Z2339,Z3756⟩,⟨Z529,(R u63 (R u32 Z1560 32) 63),(R u98 (R u82 Z2586 82) 98),(R Z3916 u8 8)⟩,⟨Z747,Z1892,(R (R Z2964 u123 123) u125 125),Z3991⟩,⟨Z1052,(R u34 Z2119 34),Z3351,Z4091⟩⟩,⟨⟨(R (R (R Z323 u8 8) u23 23) u39 39),(R Z1418 u20 20),Z2364,Z3823⟩,⟨Z565,(R u98 (R u65 Z1694 65) 98),(R u56 Z2664 56),Z3934⟩,⟨Z818,(R u98 Z1937 98),Z2998,Z4013⟩,⟨(R (R Z1176 u88 88) u95 95),Z2179,Z3495,(R Z4109 u39 39)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
