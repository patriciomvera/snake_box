import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s2514689 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 12214550582) (lf 90119) (lf 90119)) (lf 96768768655502) (lf 1761367) (lf 3391755)) (node (node (lf 13892706439) (lf 16912449632) (lf 13892706439) (lf 13892706439)) (lf 12282290327) (lf 12987084341976450662480) (lf 3342663)) (node (lf 50031738707979) (lf 1679561) (lf 129758144315562) (lf 3482023)) (node (lf 7046897705) (lf 15906480331) (lf 1135041811574325428) (lf 15435874328))) (node (node (node (lf 4765048839) (lf 126456320278586) (lf 4765048839) (lf 4765048839)) (lf 1080961229026328744) (lf 66526963769431) (lf 3178789)) (node (node (lf 5570256915) (lf 138554169589866) (lf 5570256915) (lf 5570256915)) (lf 16711622825) (lf 1892455) (lf 3408215)) (node (lf 10335993998) (lf 98531217785703672605851654) (lf 132507057873069) (lf 3506553)) (node (lf 32438747488267) (lf 936862535504150670) (lf 16712114361) (lf 15435874332))) (node (node (node (lf 5033287691) (lf 13825163342) (lf 5033287691) (lf 5033287691)) (lf 837769598262853778) (lf 50033349713947) (lf 3457327)) (node (lf 30238247673875) (lf 103366643761306) (lf 66528037642343) (lf 3473761)) (node (lf 1482921) (lf 14027399367) (lf 132507057856721) (lf 3539327)) (node (lf 8633913990596238000266) (lf 62128917192721) (lf 139104127525053) (lf 1335386))) (node (node (node (lf 24740957921293) (lf 136353804124246) (lf 24740957921293) (lf 24740957921293)) (lf 34638441930803) (lf 68725718491165) (lf 3391803)) (node (lf 48929945346057) (lf 4228341815) (lf 8855486620552901755048) (lf 3342697)) (node (lf 96218610196615) (lf 58829174300683) (lf 8389599349) (lf 15704342544)) (node (lf 8707709976289488486540) (lf 14228807826) (lf 3187075) (lf 11677491246)))) (node (node (node (node (lf 1138823) (lf 126456051843126) (lf 1138823) (lf 1138823)) (lf 26941189333009) (lf 12617996333166656897094) (lf 3408145)) (node (node (lf 44533509398543) (lf 16107044965) (lf 44533509398543) (lf 44533509398543)) (lf 66524279136309) (lf 106993846205060452603936802) (lf 3342667)) (node (lf 102264984453258) (lf 1876173) (lf 62129722712141) (lf 3424627)) (node (lf 12416524455) (lf 15906611405) (lf 1892567) (lf 16912449560))) (node (node (node (lf 11208417415) (lf 138550948364346) (lf 11208417415) (lf 11208417415)) (lf 32439284424723) (lf 66526963769429) (lf 3309861)) (node (lf 12013723795) (lf 11584834534455804051498) (lf 1612345848116297798) (lf 3539287)) (node (lf 811043) (lf 118211393151111) (lf 139104396091565) (lf 3391869)) (node (lf 90067113590792198824411146) (lf 1712209) (lf 1121530463204868280) (lf 16912449564))) (node (node (node (lf 80396297311661228071944203) (lf 126457662455886) (lf 80396297311661228071944203) (lf 80396297311661228071944203)) (lf 4094107701) (lf 12765561280206010400794) (lf 3162419)) (node (lf 47832447000599) (lf 33539064438813) (lf 66527500754985) (lf 3162467)) (node (lf 1876149) (lf 14564335817) (lf 132506990739632) (lf 1335312)) (node (lf 4094009387) (lf 131955422757064) (lf 139104060407996) (lf 15435874339))) (node (node (node (lf 1171471) (lf 1876058) (lf 1171471) (lf 1171471)) (lf 11437260579666835947558) (lf 6510338139) (lf 3522875)) (node (lf 48932092846089) (lf 12685090993) (lf 59930565173323) (lf 3457387)) (node (lf 127005875364007) (lf 129206509461643) (lf 8389566517) (lf 229400)) (node (lf 26941189316623) (lf 5704933397) (lf 3260675) (lf 11677728814)))) (node (node (node (node (lf 1335435) (lf 138550679928886) (lf 1335435) (lf 1335435)) (lf 11215841098488869093392) (lf 14564384967) (lf 3277079)) (node (node (lf 10035389090457605750796) (lf 16912449637) (lf 10035389090457605750796) (lf 10035389090457605750796)) (lf 66524279119897) (lf 827491) (lf 3440975)) (node (lf 10478020865789331144716) (lf 47834058006599) (lf 68727060930637) (lf 3178869)) (node (lf 15637815465) (lf 12322848423588720623630) (lf 2039929) (lf 12214255644))) (node (node (node (lf 13745036271623) (lf 786499) (lf 13745036271623) (lf 13745036271623)) (lf 102816619602099) (lf 66526963769369) (lf 3375401)) (node (lf 7748434236364146507923) (lf 11584834533905444192282) (lf 15638257891) (lf 3440987)) (node (lf 1859747) (lf 1035941177416278150) (lf 1974385) (lf 3506557)) (node (lf 129205167038635) (lf 53331750412305) (lf 68727329366077) (lf 12215148598))) (node (node (node (lf 10403045515) (lf 138552290541646) (lf 10403045515) (lf 10403045515)) (lf 12685058227) (lf 53332555817037) (lf 3408183)) (node (lf 12282159251) (lf 12685107381) (lf 108807751456828358694338600) (lf 3408231)) (node (lf 56628003282983) (lf 14564270217) (lf 7852548147) (lf 548880)) (node (lf 7315365933) (lf 6107603027) (lf 210015311609918) (lf 16107044899))) (node (node (node (lf 43431850270727) (lf 16643981402) (lf 43431850270727) (lf 43431850270727)) (lf 11437260579116744491030) (lf 6376087631) (lf 3547567)) (node (lf 10330573028832560988168) (lf 12617973936) (lf 1630362445917274154) (lf 3244397)) (node (lf 8486285992611741450374) (lf 6241755211) (lf 112434676557187076642734132) (lf 12214255640)) (node (lf 11142112670088899641358) (lf 14832804051) (lf 3350935) (lf 128654538260526)))) (node (node (node (node (lf 1543626759) (lf 12482986042) (lf 1543626759) (lf 1543626759)) (lf 132503030849705) (lf 1777753) (lf 3522841)) (node (node (lf 1812127763) (lf 136354877866086) (lf 1812127763) (lf 1812127763)) (lf 12416639157) (lf 1876195) (lf 3293523)) (node (lf 10478164998020038557708) (lf 47834057990151) (lf 110016824868412175078228012) (lf 3408249)) (node (lf 1400875) (lf 114912858300559) (lf 13872528070710125199416) (lf 14362001436))) (node (node (node (lf 13423149193) (lf 16107044931) (lf 13423149193) (lf 13423149193)) (lf 6863008549520194945170) (lf 119311374647496) (lf 3326251)) (node (lf 12080816274) (lf 102816351084699) (lf 15504007335) (lf 3318163)) (node (lf 1384611) (lf 7047028807) (lf 13577380161132188991568) (lf 3408255)) (node (lf 129205167022219) (lf 62127843418129) (lf 14020102025498287898684) (lf 13825761358))) (node (node (node (lf 13624369291) (lf 15369683030) (lf 13624369291) (lf 13624369291)) (lf 12685058197) (lf 53332555767837) (lf 3522871)) (node (lf 14429905047) (lf 139100906021037) (lf 132506789404841) (lf 3539303)) (node (lf 56628003266567) (lf 58829979623499) (lf 203417436569650) (lf 786448)) (node (lf 15906218155) (lf 50033618214931) (lf 8658034801) (lf 16912449571))) (node (node (node (lf 11745222795) (lf 15435874400) (lf 11745222795) (lf 11745222795)) (lf 12416639143) (lf 106390194929471084095537232) (lf 3342661)) (node (lf 50029725442067) (lf 811075) (lf 130307900137643) (lf 3375473)) (node (lf 3288670247) (lf 7315496973) (lf 139104664330421) (lf 14362001432)) (node (lf 97318524477583) (lf 14564368533) (lf 3514795) (lf 102266795671606))))) (node (node (node (node (node (lf 286727) (lf 12214599734) (lf 286727) (lf 286727)) (lf 96218677297294) (lf 48934106587159) (lf 3211535)) (node (node (lf 113811198697607) (lf 15436914790) (lf 113811198697607) (lf 113811198697607)) (lf 828762948696850582) (lf 12987084341976316444752) (lf 3424585)) (node (lf 10404224881745549475850) (lf 1745097) (lf 129207784521898) (lf 3506545)) (node (lf 7046766601) (lf 14832771277) (lf 2040039) (lf 15704342552))) (node (node (node (lf 10134610055) (lf 128655343566906) (lf 10134610055) (lf 10134610055)) (lf 1466419) (lf 53332287348761) (lf 3195173)) (node (node (lf 5570453523) (lf 136355548954736) (lf 5570453523) (lf 5570453523)) (lf 1116994424628740264) (lf 57731273482311) (lf 3424599)) (node (lf 319523) (lf 118211393167559) (lf 139104127639757) (lf 3187075)) (node (lf 58827831894059) (lf 114363102478478) (lf 16712016057) (lf 15704342556))) (node (node (node (lf 2885902347) (lf 13825212494) (lf 2885902347) (lf 2885902347)) (lf 1482805) (lf 12765570287955625001034) (lf 3506479)) (node (lf 47830433718291) (lf 102816283967642) (lf 62129454243913) (lf 3490145)) (node (lf 1876137) (lf 14564270279) (lf 132507057856689) (lf 196624)) (node (lf 8633913991695749628042) (lf 132505178595533) (lf 139104597410012) (lf 786467))) (node (node (node (lf 42333143965709) (lf 138552827412566) (lf 42333143965709) (lf 42333143965709)) (lf 31339772796951) (lf 14832795852) (lf 3440955)) (node (lf 48932092846103) (lf 4228341807) (lf 9150634525732254580904) (lf 3359083)) (node (lf 127005338443943) (lf 58829979607051) (lf 8121131093) (lf 16107044880)) (node (lf 1433647) (lf 14363025554) (lf 3195139) (lf 113261375242286)))) (node (node (node (node (lf 1204359) (lf 128655075131446) (lf 1204359) (lf 1204359)) (lf 62125695688721) (lf 12617996333166656897046) (lf 3457297)) (node (node (lf 26939175837705) (lf 16108003440) (lf 26939175837705) (lf 26939175837705)) (lf 31339772715033) (lf 1053968771944571042) (lf 3457357)) (node (lf 33537051025429) (lf 1876181) (lf 62129722712109) (lf 3473779)) (node (lf 15637749927) (lf 1695823) (lf 1892535) (lf 286748))) (node (node (node (lf 13355901063) (lf 13825065027) (lf 13355901063) (lf 13355901063)) (lf 3959873587) (lf 53332287332377) (lf 3326245)) (node (lf 12013756563) (lf 11584834534455804051482) (lf 1612345848116297766) (lf 3178841)) (node (lf 1368227) (lf 127007486173319) (lf 8855504637150434525356) (lf 3416479)) (node (lf 90068884532267570048622626) (lf 62127843434573) (lf 2072701) (lf 11677319203))) (node (node (node (lf 9597722763) (lf 128656685744206) (lf 9597722763) (lf 9597722763)) (lf 7852204085) (lf 12765570287405265141786) (lf 3277107)) (node (lf 47832446984211) (lf 68723570860061) (lf 66528037642313) (lf 3309923)) (node (lf 1026919682631073954) (lf 15638077641) (lf 132506990543024) (lf 11677319184)) (node (lf 7315234859) (lf 1728595) (lf 1056863) (lf 15436374118))) (node (node (node (lf 25839664226315) (lf 15435874394) (lf 25839664226315) (lf 25839664226315)) (lf 11437260579666835947542) (lf 6510338135) (lf 3162431)) (node (lf 10330428896601853558792) (lf 1548473) (lf 59930564976683) (lf 3506539)) (node (lf 127005338427527) (lf 113263389532298) (lf 68727597867093) (lf 286744)) (node (lf 11142112670088899674150) (lf 6241853525) (lf 3285391) (lf 11677769774)))) (node (node (node (node (lf 1335443) (lf 12482797626) (lf 1335443) (lf 1335443)) (lf 11879702701) (lf 14564384919) (lf 3375385)) (node (node (lf 10035389090457605750792) (lf 16913309820) (lf 10035389090457605750792) (lf 10035389090457605750792)) (lf 66524279021593) (lf 860261) (lf 3457359)) (node (lf 10478164980977407000588) (lf 56630151028807) (lf 68727060930605) (lf 3342709)) (node (lf 12416524425) (lf 12322848423588720590862) (lf 70926621122617) (lf 12482723868))) (node (node (node (lf 22541666230281) (lf 1876035) (lf 22541666230281) (lf 22541666230281)) (lf 100617462112403) (lf 103972048137830297449857048) (lf 3162411)) (node (lf 15944596496403) (lf 103916399648939) (lf 128108608643239) (lf 3473755)) (node (lf 335907) (lf 1035945575462789254) (lf 62129722695761) (lf 3539325)) (node (lf 102816082649227) (lf 62127843434513) (lf 14020102025498824900700) (lf 12482723875))) (node (node (node (lf 11476787339) (lf 14362034262) (lf 11476787339) (lf 11476787339)) (lf 16443154611) (lf 68725987057755) (lf 3424567)) (node (lf 14429642899) (lf 12685107373) (lf 108807751488355205353373736) (lf 3424615)) (node (lf 56628540153895) (lf 1663051) (lf 7852417075) (lf 13825064976)) (node (lf 11879686315) (lf 50033483997203) (lf 8658067577) (lf 16107462768))) (node (node (node (lf 43433863553039) (lf 16912449626) (lf 43433863553039) (lf 43433863553039)) (lf 101717107957927) (lf 6376054863) (lf 3178821)) (node (lf 10330573028832560971784) (lf 581699) (lf 1630361895557480490) (lf 3309933)) (node (lf 8486322021408760414342) (lf 7315497035) (lf 139104933028053) (lf 12482723864)) (node (lf 11142112669538808283150) (lf 16443416787) (lf 3416479) (lf 131953073193006)))) (node (node (node (node (lf 4764852231) (lf 12483035194) (lf 4764852231) (lf 4764852231)) (lf 16174686383) (lf 53332287348821) (lf 3244315)) (node (node (lf 3422740499) (lf 138553901154406) (lf 3422740499) (lf 3422740499)) (lf 12416639145) (lf 1908965) (lf 3391829)) (node (lf 1269911) (lf 56630151012359) (lf 110016824881924623227781164) (lf 3424633)) (node (lf 32438747504683) (lf 114912858267791) (lf 13872528070710125068344) (lf 737308))) (node (node (node (lf 1138699) (lf 16643981379) (lf 1138699) (lf 1138699)) (lf 837769598330101922) (lf 136354006221012) (lf 3359023)) (node (lf 14228299922) (lf 846779546229620890) (lf 15503777959) (lf 3375457)) (node (lf 1417379) (lf 5973352521) (lf 13577380161132188991536) (lf 3441023)) (node (lf 6862972516324592599178) (lf 62128917192777) (lf 14020088509751603462204) (lf 14362001443))) (node (node (node (lf 13624500363) (lf 126458199326806) (lf 13624500363) (lf 13624500363)) (lf 16443220149) (lf 53332555702301) (lf 3211577)) (node (lf 963870385950048390) (lf 16980091061) (lf 136905372803273) (lf 3178857)) (node (lf 56628540137479) (lf 58829040082955) (lf 203417436438578) (lf 827408)) (node (lf 12685025453) (lf 5839151123) (lf 8658034785) (lf 16912769148))) (node (node (node (lf 13892706443) (lf 15704342624) (lf 13892706443) (lf 13892706443)) (lf 100617327796375) (lf 12986944728738600517712) (lf 3162439)) (node (lf 32437539397643) (lf 630857) (lf 129758144512202) (lf 3408241)) (node (lf 7046766631) (lf 100344827939109294114947084) (lf 1135043461982748884) (lf 737304)) (node (lf 96218744414351) (lf 16443482325) (lf 3547567) (lf 12214362166))))) (node (node (node (node (node (lf 548871) (lf 12214640694) (lf 548871) (lf 548871)) (lf 1450033) (lf 52232641470535) (lf 3326223)) (node (node (lf 13892968591) (lf 15704342629) (lf 13892968591) (lf 13892968591)) (lf 1515577) (lf 1859683) (lf 3490121)) (node (lf 12550627475) (lf 1876169) (lf 1941613) (lf 3359091)) (node (lf 89464347826477860678582280) (lf 15906513101) (lf 2040023) (lf 16107044888))) (node (node (node (lf 11208351879) (lf 131953878499386) (lf 11208351879) (lf 11208351879)) (lf 3691421747) (lf 48934106505241) (lf 3227941)) (node (node (lf 10403094675) (lf 138554572243056) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 57731273482279) (lf 3473751)) (node (lf 352291) (lf 127007486189767) (lf 139104127639725) (lf 3219847)) (node (lf 58827026554891) (lf 114363102445710) (lf 16711884985) (lf 16107044892))) (node (node (node (lf 5033385995) (lf 13825253454) (lf 5033385995) (lf 5033385995)) (lf 3825639475) (lf 12765570287955625000986) (lf 3522863)) (node (lf 30238247673863) (lf 1548349) (lf 62129454243881) (lf 3514795)) (node (lf 1482925) (lf 15638012103) (lf 132507057660081) (lf 229392)) (node (lf 1417261) (lf 132505178595529) (lf 139104597409980) (lf 1335392))) (node (node (node (lf 13691363466) (lf 786522) (lf 13691363466) (lf 13691363466)) (lf 34638441930791) (lf 16913244372) (lf 3473723)) (node (lf 31337759285257) (lf 4228309039) (lf 9150666052578913616040) (lf 3391851)) (node (lf 100616656707719) (lf 99740291179273090748661770) (lf 8121131061) (lf 16643981328)) (node (lf 26941189349391) (lf 1744981) (lf 3219847) (lf 117659421818926)))) (node (node (node (node (lf 1335431) (lf 131953610063926) (lf 1335431) (lf 1335431)) (lf 62125695672337) (lf 12617996333166656798742) (lf 3490065)) (node (node (lf 10035244958226898321416) (lf 16643981413) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 66524279136297) (lf 126459139874978) (lf 3359055)) (node (lf 51131384569883) (lf 125358554317000) (lf 68726792478797) (lf 3506547)) (node (lf 12416589993) (lf 44535523139655) (lf 1761463) (lf 1335324))) (node (node (node (lf 13356032135) (lf 14362001475) (lf 13356032135) (lf 13356032135)) (lf 3691405331) (lf 66526963769417) (lf 3162407)) (node (lf 14161240211) (lf 11584834534455803985946) (lf 1612345848116068390) (lf 3359067)) (node (lf 1400995) (lf 1035945575865450695) (lf 9298226494919463764140) (lf 3441021)) (node (lf 102816082665643) (lf 53331750412361) (lf 70926889558077) (lf 11678277678))) (node (node (node (lf 10403029131) (lf 131955220676686) (lf 10403029131) (lf 10403029131)) (lf 7852236853) (lf 1810525) (lf 3309875)) (node (lf 47832446984199) (lf 68723570810909) (lf 66528037642281) (lf 3342691)) (node (lf 1368103) (lf 14027399305) (lf 132506722107568) (lf 12214255632)) (node (lf 4094042157) (lf 50033618231379) (lf 1056831) (lf 15704342563))) (node (node (node (lf 43431850270731) (lf 15704342618) (lf 43431850270731) (lf 43431850270731)) (lf 11437233557518980268054) (lf 6510338127) (lf 3277119)) (node (lf 10330573011789929414664) (lf 1548465) (lf 1630362445917470794) (lf 3539307)) (node (lf 6715398561535624495238) (lf 128656552321162) (lf 68727597867061) (lf 1335320)) (node (lf 11142049619144025096206) (lf 7852499029) (lf 3293443) (lf 15369355310)))) (node (node (node (node (lf 89070240874630) (lf 113262180548666) (lf 89070240874630) (lf 89070240874630)) (lf 132503030849709) (lf 14430036119) (lf 3473689)) (node (node (lf 10035389090457605734408) (lf 128658296356966) (lf 10035389090457605734408) (lf 10035389090457605734408)) (lf 11511025036863824265240) (lf 893029) (lf 3490127)) (node (lf 10478164998020038606868) (lf 56630687899719) (lf 68726792233005) (lf 3252619)) (node (lf 15637881001) (lf 12322848423038629232654) (lf 70926621024313) (lf 548892))) (node (node (node (lf 40133852274697) (lf 15435874371) (lf 40133852274697) (lf 40133852274697)) (lf 102816485367955) (lf 136903762043093) (lf 3244331)) (node (lf 29139004497941) (lf 103916399648923) (lf 128108608413863) (lf 3490139)) (node (lf 368681) (lf 1646665) (lf 62129722695729) (lf 3359103)) (node (lf 129205167055019) (lf 62128917192781) (lf 14020102025498824900668) (lf 12483584058))) (node (node (node (lf 13624270987) (lf 14362083414) (lf 13624270987) (lf 13624270987)) (lf 12685090997) (lf 53332555816989) (lf 3473719)) (node (lf 12282159239) (lf 16980091067) (lf 136905372803303) (lf 3457383)) (node (lf 30239724199943) (lf 50033081294923) (lf 6644457523) (lf 14362001424)) (node (lf 12684992683) (lf 5704933395) (lf 8658067569) (lf 16643981347))) (node (node (node (lf 9961448974183116652550) (lf 827488) (lf 9961448974183116652550) (lf 9961448974183116652550)) (lf 101717107957911) (lf 53332555800657) (lf 3195205)) (node (lf 1269787) (lf 614467) (lf 130307900334283) (lf 3342701)) (node (lf 8486322024707295297670) (lf 7315529805) (lf 139104933028021) (lf 548888)) (node (lf 97318524510375) (lf 14832836821) (lf 3449251) (lf 136351119769646)))) (node (node (node (node (lf 2617434119) (lf 12483076154) (lf 2617434119) (lf 2617434119)) (lf 16174686381) (lf 48934106603545) (lf 3391773)) (node (node (lf 5570224147) (lf 131957099724906) (lf 5570224147) (lf 5570224147)) (lf 16711622839) (lf 1941733) (lf 3424597)) (node (lf 1269903) (lf 56630687883271) (lf 139104396091627) (lf 3449251)) (node (lf 58827026571307) (lf 113813078204559) (lf 13872528070709319761976) (lf 786460))) (node (node (node (lf 1812062219) (lf 16912449603) (lf 1812062219) (lf 1812062219)) (lf 819754100241744018) (lf 136354006221000) (lf 3408175)) (node (lf 14228553877) (lf 103366643826858) (lf 1044962122311188646) (lf 3408225)) (node (lf 1482915) (lf 7047028745) (lf 13577380161132188794928) (lf 3473791)) (node (lf 8633913991695816810658) (lf 53331750363153) (lf 139104664527069) (lf 14362632278))) (node (node (node (lf 7453250302387237781643) (lf 128657222615126) (lf 7453250302387237781643) (lf 7453250302387237781643)) (lf 9002857885867424759956) (lf 68725987057693) (lf 3277113)) (node (lf 31337759301653) (lf 16980091053) (lf 136905372803241) (lf 3211625)) (node (lf 88858040197222780681601030) (lf 58829979639883) (lf 203416228479026) (lf 1875984)) (node (lf 15906250925) (lf 6107586579) (lf 8657969249) (lf 100067235512366))) (node (node (node (lf 113811198697611) (lf 16107044960) (lf 113811198697611) (lf 113811198697611)) (lf 12282388647) (lf 12987084341976450695256) (lf 3211591)) (node (lf 50029725442059) (lf 827469) (lf 129758144512170) (lf 3441009)) (node (lf 3825606697) (lf 14027432139) (lf 1135043461982748852) (lf 786456)) (node (lf 96768768688294) (lf 14832803989) (lf 3383707) (lf 113261912113206))))) (node (node (node (node (node (lf 9518817198302440800262) (lf 15369420854) (lf 9518817198302440800262) (lf 9518817198302440800262)) (lf 26941189365777) (lf 47834326425623) (lf 3375377)) (node (node (lf 927837190347636870) (lf 15705350250) (lf 927837190347636870) (lf 927837190347636870)) (lf 31339772813337) (lf 7181492323) (lf 3162443)) (node (lf 12550627467) (lf 1745101) (lf 68727060930667) (lf 3391859)) (node (lf 11879653543) (lf 14027432077) (lf 2039991) (lf 16643981336))) (node (node (node (lf 13355835527) (lf 136351925076026) (lf 13355835527) (lf 13355835527)) (lf 3959857203) (lf 66526426882073) (lf 3260709)) (node (node (lf 10403111059) (lf 138555109113976) (lf 10403111059) (lf 10403111059)) (lf 34638576115755) (lf 57731273252903) (lf 3490135)) (node (lf 417827) (lf 127008023109831) (lf 139104396091597) (lf 3375485)) (node (lf 58827831861259) (lf 113813011087502) (lf 136905641238745) (lf 16643981340))) (node (node (node (lf 5033517067) (lf 15369617486) (lf 5033517067) (lf 5033517067)) (lf 7852171315) (lf 12765570287955624935450) (lf 3211569)) (node (lf 47830433718279) (lf 33539064504349) (lf 66527500755017) (lf 3539297)) (node (lf 1876141) (lf 13490512009) (lf 132506990739664) (lf 286736)) (node (lf 3288703019) (lf 114912791199944) (lf 139104597278908) (lf 1876003))) (node (node (node (lf 13691617421) (lf 827482) (lf 13691617421) (lf 13691617421)) (lf 30239992635415) (lf 16913244364) (lf 3506491)) (node (lf 48932092846101) (lf 1432179320012849198) (lf 1925227) (lf 3441003)) (node (lf 100617059360903) (lf 129206509478091) (lf 8389566549) (lf 16912449552)) (node (lf 34637904994343) (lf 7852433491) (lf 3227907) (lf 11677679662)))) (node (node (node (node (lf 1204363) (lf 136351656640566) (lf 1204363) (lf 1204363)) (lf 62125695639569) (lf 12617996332616565440534) (lf 3522833)) (node (node (lf 10035389073414974177288) (lf 16644874360) (lf 10035389073414974177288) (lf 10035389073414974177288)) (lf 66524279136281) (lf 128658163130530) (lf 3408207)) (node (lf 51131384569869) (lf 1630279) (lf 68726792478765) (lf 3539315)) (node (lf 11879653513) (lf 12322848423588720623686) (lf 136354878636214) (lf 11677319196))) (node (node (node (lf 7305658333200028598407) (lf 737347) (lf 7305658333200028598407) (lf 7305658333200028598407)) (lf 92484965266054652776169490) (lf 53332287234073) (lf 3211559)) (node (lf 14161436819) (lf 11584825526706189451290) (lf 1612345298024710182) (lf 3391835)) (node (lf 1466531) (lf 963883583378350214) (lf 9298240007367613317292) (lf 3473789)) (node (lf 129204361732267) (lf 62128917192783) (lf 68727329366109) (lf 12214255651))) (node (node (node (lf 13624254603) (lf 136353267253326) (lf 13624254603) (lf 13624254603)) (lf 12416622771) (lf 53332555817045) (lf 3359031)) (node (lf 10256777027746147745798) (lf 68723570745373) (lf 62129453998121) (lf 3359079)) (node (lf 30239724216359) (lf 15638143177) (lf 7852548179) (lf 12482723856)) (node (lf 7315267629) (lf 5839167571) (lf 778303) (lf 15704809578))) (node (node (node (lf 25839664226311) (lf 16107044954) (lf 25839664226311) (lf 25839664226311)) (lf 11437260579666835849238) (lf 6376087639) (lf 3350935)) (node (lf 10330573028832560988180) (lf 1515697) (lf 1630362445917470762) (lf 3178861)) (node (lf 8486322024707362447522) (lf 5436448843) (lf 68727329169461) (lf 11677319192)) (node (lf 11142112670088899674126) (lf 102762974726248130400632852) (lf 3326211) (lf 126455514972206)))) (node (node (node (node (lf 1105927) (lf 117660227125306) (lf 1105927) (lf 1105927)) (lf 11879702697) (lf 972895731106496662) (lf 3490073)) (node (node (lf 1204243) (lf 131956831289446) (lf 1204243) (lf 1204243)) (lf 11511308765289616048152) (lf 958565) (lf 3162451)) (node (lf 10478164998020038606860) (lf 56630687948871) (lf 110016382146554406048989228) (lf 3375481)) (node (lf 8560118009301034123400) (lf 114912858300615) (lf 13872528070710125199448) (lf 13825064988))) (node (node (node (lf 13422895238) (lf 15704342595) (lf 13422895238) (lf 13422895238)) (lf 102816619585683) (lf 136903762043081) (lf 3309867)) (node (lf 46731190542357) (lf 103916399583387) (lf 15504007367) (lf 3539291)) (node (lf 10773348927599370633250) (lf 5436416071) (lf 62129454063665) (lf 3383707)) (node (lf 129204361715851) (lf 53331750395921) (lf 14020102025498824769596) (lf 13825064995))) (node (node (node (lf 11476885643) (lf 14362124374) (lf 11476885643) (lf 11476885643)) (lf 16443187381) (lf 68725718605853) (lf 3506487)) (node (lf 14429642887) (lf 139100906021045) (lf 132506789404873) (lf 3506535)) (node (lf 56628540203047) (lf 43435877294091) (lf 203417436569682) (lf 737296)) (node (lf 11611234445) (lf 6107619411) (lf 8658067553) (lf 16644333688))) (node (node (node (lf 9961593089371192508422) (lf 1876064) (lf 9961593089371192508422) (lf 9961593089371192508422)) (lf 12416639155) (lf 70925010313297) (lf 3293509)) (node (lf 32437539397651) (lf 680003) (lf 130307900334251) (lf 3285391)) (node (lf 1384489) (lf 7315628109) (lf 136905641074869) (lf 13825064984)) (node (lf 97318524510351) (lf 16443449557) (lf 3482023) (lf 138550143057966)))) (node (node (node (node (lf 4764917767) (lf 15369453626) (lf 4764917767) (lf 4764917767)) (lf 16174686377) (lf 53332287348809) (lf 3522845)) (node (node (lf 3422773267) (lf 136355146301546) (lf 3422773267) (lf 3422773267)) (lf 16711622837) (lf 2007269) (lf 3359063)) (node (lf 1237135) (lf 98530627489893313900199942) (lf 132507057873101) (lf 3473785)) (node (lf 58827831877675) (lf 114363102478534) (lf 16712114409) (lf 1875996))) (node (node (node (lf 2885804043) (lf 117661569302606) (lf 2885804043) (lf 2885804043)) (lf 837768498751226002) (lf 52233044189211) (lf 3440943)) (node (lf 1237015) (lf 103366643826842) (lf 1908841) (lf 3440993)) (node (lf 1417385) (lf 99135754527527676485877768) (lf 13577380161131920359472) (lf 3506559)) (node (lf 8633859947400709554314) (lf 62127843385361) (lf 139104664527037) (lf 737315))) (node (node (node (lf 15944059559947) (lf 131955757547606) (lf 15944059559947) (lf 15944059559947)) (lf 1499191) (lf 68725718556701) (lf 3359035)) (node (lf 31337759301641) (lf 1135011022429913260) (lf 132506789159081) (lf 3309929)) (node (lf 100617059377319) (lf 50033081278475) (lf 2007157) (lf 15435874320)) (node (lf 15906349229) (lf 102157552558725185994768402) (lf 3162371) (lf 102266258800686))) (node (node (node (lf 11745222791) (lf 16643981408) (lf 11745222791) (lf 11745222791)) (lf 12282388631) (lf 12987084341976450695248) (lf 3260743)) (node (lf 50031738724379) (lf 11953940565911115726914) (lf 1062978719843958954) (lf 3457393)) (node (lf 7046832169) (lf 14832738507) (lf 1117027413064843444) (lf 1875992)) (node (lf 96768768688270) (lf 9003002018649834406036) (lf 3358987) (lf 117659958689846))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22a63ac820b0fd1 0xe3a28cc4950a31 0x12a2455c3af08da 0x12aa456c2f305f2) (w 0xc32457c1230252 0xd041d148b18692 0x1cdc36748b3874e 0x22de38e863e916b)) (q (w 0x130443f48b98da6 0x10c43c048bb90f2 0x21f42188784917b 0x22f443c48bf9146) (w 0x1c7438d48bd9132 0x1c6c38e86fc9183 0x18ea462c53f1187 0x1afa463c7170e6e))) (q (q (w 0x232e38d88c98e3a 0x233e2cd88cd8902 0x1742468c4c10b2d 0x1cd2469c5fd0e6a) (w 0x174435d88d58e6e 0x1c5a46cc48111af 0x1cdc32f48db916a 0x225c1e0875e91bb)) (q (w 0x23862fb86d491bf 0x235438b48e3895e 0x1662472c5d111ab 0xdf445848e78e2e) (w 0x23ae39b86f891d3 0x1b1430647358e6a 0x23b60da82028c1b 0x2342477c15703d5)))) (q (q (q (w 0x11543d248c5918a 0x1cfc2e848f190de 0x23d618783a691e7 0x214a47bc3c10901) (w 0x219247cc46908d6 0x23e447dc85508de 0x23fe0d181ee91fb 0x1084480c4310ef1)) (q (w 0x1c8c32449038902 0x241606c81208c93 0x241e1a284b509c5 0x24262a683850a91) (w 0x14ea485c8eb0d9d 0xc32486c59d1186 0xcc61a083310786 0x243e0ff80550a01))) (q (q (w 0x24460ea81d90b89 0x1522489c51d0a8d 0x147427d491589aa 0x1ca439586bc922f) (w 0x246e3de80149233 0x24763ee80850ff9 0x1a4a48fc6c50d85 0x1b1434a46938e02)) (q (w 0x194a490c6430d2b 0x1cdc35649238bea 0x199a493c6bb124b 0x1cac33049298bf2) (w 0x24a649486b49257 0x1c9a496c7c10029 0x1f6c00a492f924a 0x24ce3e280149263))))) (q (q (q (q (w 0x19e249ac7b50029 0x24de31582ff0be2 0x210239dc73b0ba1 0x210249cc7e7010a) (w 0x190249dc92d00f6 0x1ec421493d8bee 0x2143f4493f9266 0x11a443449419086)) (q (w 0x11a4439494390ee 0x1cdc32749459102 0x17e62fc8656928f 0x252624e849f0b85) (w 0x1a7a4a5c71d0d45 0x253638b869f8e6e 0xc342bf83850b85 0x1ec63d88014929f))) (q (q (w 0x174432087010e79 0x19124a8c1f10c83 0x1aa40f886458bf6 0x25564a5869092a7) (w 0x1aea4abc22b04e1 0x1cac39449598d3e 0xb4410b814a92b7 0x205c42c87bd0fca)) (q (w 0x84c0a5495d83b6 0x224c3ed87f712bf 0x258e04281fe92c3 0x25864b082170fed) (w 0x1ef642c87bd0295 0x17124b2c67305fd 0x52a4b3c49d093e 0x80a3edc8930fb6)))) (q (q (q (w 0x17c431549698502 0x1c1c2ad45f1826e 0x85c4af462b8be6 0xbc40e982bc92bf) (w 0xb5415f496b85a6 0x25be16a82c092db 0x25c608381051259 0x4824b9c1b503f9)) (q (w 0x524bac10700f2 0x14024bbc107020a 0x2140904979836a 0x25f610d82f092f7) (w 0xaac4bfc92b0ca1 0x2464241498184e2 0x261611582aa9307 0x1a324c3c46b08fd))) (q (q (w 0x262e35d89898e6e 0x1cac357498d8726 0x11144c8c6a1131f 0x217c26a885a9327) (w 0x175c2e9887e932b 0x17642ee887e932f 0x200c2ed880e9333 0x12b447086a49337)) (q (w 0x194a4cfc40d133b 0x1c7434848b7916e 0x268e1eb886a9343 0x524d2c4c10959) (w 0x1ee400a47ad8f5a 0x269e243887a8f73 0x26a643c85db1131 0x15324d5c1b303fd)))))) (q (q (q (q (q (w 0x4ac0b843318662 0x15241a584e282e3 0x85c10049ad8a96 0x1b1439f49af82be) (w 0x21f42ed88a28e7f 0x8c415e49999332 0xd3c2a649b185a2 0x17dc37f49b38692)) (q (w 0x220422b88648dff 0xc1c1e449b58f3a 0x15842cd49b78606 0x26ee2fa871b1373) (w 0x16724dec7370dc5 0xcac1d249bf9186 0x4fc0a282a29383 0x8ac15f881a9387))) (q (q (w 0xf2c20b49c58446 0x272638e8708938f 0x76429649cb8cc6 0x15342a481fd070a) (w 0x5340ab887d0fd2 0x166413484bf1176 0x17f42f987170ca2 0x172c2ac87050e0e)) (q (w 0x21e424388770b9e 0x21fc440856110f6 0xe9c1be836c939b 0x1b8a4e8c3a5139f) (w 0x152443e49d391d6 0x275e39b870493ab 0x14b24ecc5050a91 0x6542a68549070a)))) (q (q (q (w 0x15842db49db8286 0x277e2f9872913bb 0x5ba4f0c00b0211 0xca401749e38312) (w 0x20040ab886a93cb 0x27a6395865093cf 0xca41d349eb8e0e 0x27be465848293db)) (q (w 0x167249dc4691275 0x274c27849f18e2e 0x17d439649d38a7a 0x21024f9c71b0b6e) (w 0x524fac46d08d2 0x14b24fbc0d701a6 0x15241e189f9893a 0x95415f49fb8a9a))) (q (q (w 0x256c38c49fd849e 0x28061a988f493ff 0x280e0f988b704d1 0x281615f81990446) (w 0x173c11581a31405 0x157420284ae9407 0x17cc2fb87070daa 0x173c13486510caa)) (q (w 0xb0c0ea81be880b 0x1ec0408977057e 0x28262388864940f 0x1f145038a0b9086) (w 0x283e39185de941b 0x284609b80070c42 0x206a509c19d034a 0x78c0348a03141a))))) (q (q (q (q (w 0x158c2cd4a0d8446 0x4dc28584d2942b 0xfa40794a178926 0x131428d85670aae) (w 0x285450b81350306 0x13cc1ad82ff0856 0x1c06781a509de 0x1b6c37785e30c22)) (q (w 0x17942f586210ce6 0x19ec33e867f0bc2 0xbcc19c801f063e 0x9bc25584af0926) (w 0x1b9438386530da6 0x17cc2fa86130e2e 0x18ec31e863f0bfa 0x11ac23685cf0b96))) (q (q (w 0x47416140cf890e 0x206209ac1990446 0x7cc09a818388d2 0x280c1168225019e) (w 0x283409380690b9e 0x212c5038822819f 0x21ec3e7846d0456 0x33e11181e3019e)) (q (w 0x215209ac4310b35 0x27342438585080a 0x7c4102887b0942 0x9a432985f50c7e) (w 0x6962e78069019e 0x229a1adc3990a99 0x188409b85650ad2 0x5fc1ef86970bc2)))) (q (q (q (w 0x12ac17b849707ce 0x25c243855d0ab2 0xb040978251047a 0x161404089710586) (w 0x1c1c12f88fd1082 0x17dc36a86510be6 0x71c0cc81250caa 0x11ac236846903e2)) (q (w 0x17d431f81f3034a 0x173c06782690ca6 0x11a443643e980d2 0x68c1f48182880b) (w 0x17d431f81f3080a 0x173c06782690ca6 0x1c1a067c1a500d2 0x28244a041838e56))) (q (q (w 0x11a42368938834b 0x33e06781a5834a 0xfa62ac89d70e2d 0x173c2ac89eb04d5) (w 0x33c0ab81a48bcb 0x21e42c488fa819f 0x162443545eb819e 0x33c2f588fd08d2)) (q (w 0x17ae2b0889a819f 0x18462fe87050ab1 0x163440046138446 0x23f423480cf0cfb) (w 0x200c2c688fc8cff 0x1df2067c0cf0cfe 0x1a5e43f867f851e 0x200a47dc2c50b69))))))) (q (q (q (q (q (q (w 0x16342c289cd8d2e 0x281e06788fd13d7 0xa3c50384690ef5 0x162443040cf819e) (w 0x161442d4a099132 0x21c2504ca090b06 0x281c23488fd0b0a 0x19f447e40cf819e)) (q (w 0x281c23480cf0cfb 0x17842ef8006819f 0x28361a08332940f 0x6fc16981d305e1) (w 0x24ac3684a178386 0x17f437184ee9433 0x1bee4ad86fa8dc7 0x156a50dc02b0749))) (q (q (w 0x8ac1544a1d8ac2 0xaa44bf8270943f 0x28341d14a218456 0x13ca511c3a7141b) (w 0x28962fb86e9090e 0x18f2513c1d30381 0x28ae3308a298e56 0x61626480330309)) (q (w 0x289e1018a270401 0x80a516c22b04d5 0x289c517c12b025a 0x5be095816e944f) (w 0x5bc4f2834d0071 0x87c16f82f082df 0x28c609f8141069b 0x28ce41381a30fe9)))) (q (q (q (w 0x25c24fac9f51415 0xea415f83a50652 0x11742db8483058a 0x88c11588190f36) (w 0x1c1439486bf0ab2 0x1c6c2fe85f30bea 0x10c42cd87170e32 0x20042e5877b051e)) (q (w 0x161443885610b1a 0x21b4435848708d2 0x1e7238dc58908d2 0x10fc1554a0b8596) (w 0x1c9c3318a0b0b6e 0x1c1438485fd0bea 0x173c2e5822b0ab2 0x27d438d89b4887f))) (q (q (w 0x28d606788fd128a 0x48405f86970bc9 0x28de2c688030b0a 0xe9c1d283c306d9) (w 0x28dc4bb81070652 0x28d42d9850710fa 0x156438285fd0e4e 0x10fc40d87c50b96)) (q (w 0x121c2c2887f0ac2 0x21942c4887910f6 0x27d438d858d1006 0x1c1606788fd128a) (w 0x41c4e8c32913a1 0x16c4994a3592ee 0x105406b80d3074e 0x88c51a81210586))))) (q (q (q (q (w 0x158421f881b0e0a 0x21fc43c8865090e 0x1c6c3e2887b1006 0x1634067894513ea) (w 0x33e47e85890b0a 0x10fe20c867f0b35 0xac233fc3c50619 0x7ca382c5cf0456)) (q (w 0x17ec334471b82ae 0x117416585b68bf7 0x21c42b0879b0b96 0x11a447e89450b0a) (w 0x19a632f85fd0e4e 0x28d641f8585109d 0x28de438828f0ef5 0x173c49c871b10d5))) (q (q (w 0xa3c09a471b80d2 0x2514165879a9473 0x8ac33482a908d2 0x28e2334c1990b9e) (w 0x1dec4f7c43113de 0x1e6c1d2845d0752 0x172c4b880810652 0x161423488710ac2)) (q (w 0x28f605f81209477 0x18ec327871b04de 0xa3c51c87170bfa 0x1f9c0ab8a3b0ef6) (w 0x21ac40c8561036a 0x16244a289f510e2 0x172c33488fd0b0a 0x11b423480cf0b9e)))) (q (q (q (w 0x19a6234867d0332 0x123251dc157095d 0x1c9a51fc1310932 0x16ca520c2ab11ba) (w 0x1e6c3948a4388ba 0x1dec51c87190be6 0x21c427e85610a0a 0x19f42c28589091a)) (q (w 0x23f44a189450f82 0x33c2e584690cd2 0x17de2fb86548cd3 0xb2c27e8a051035) (w 0x16cc2db8505058a 0x28fc06785cf0b96 0x22042c2887f0ac2 0x200c2c4887902ae))) (q (q (w 0x206a4a2c6690b1a 0x2816111822b0586 0x193c0f982690332 0x251439385fd0c76) (w 0x1a5c0ab89b50f3a 0x173c09080691282 0x200c4fa838b0b0a 0x23f42c488790b1a)) (q (w 0xda41d3463b8cd2 0x35c06989f7127e 0x25161c587c5082a 0x291602b80590a05) (w 0x1e741658a410b6d 0x25dc40d822b136a 0x22043e285cf0b96 0x26d42244a4181ea)))))) (q (q (q (q (q (w 0x1c6421f84170796 0x1ca42fe85f30d5a 0x3d443285cb0e4e 0x251431d8a410652) (w 0x22042c2887f0ac2 0x23f4334858d1006 0x1ab606789f506a6 0x1abc21f89c70891)) (q (w 0x19442fe85f30e2e 0x163440185cb0c9e 0x180221fc58510fe 0x7cc024863d0e56) (w 0x8b4003806b00be 0x17842ef843f04d2 0x5dc14781370c42 0x5bc3be875902ae))) (q (q (w 0x13f40cc81b50fd2 0x16dc28281d1059a 0x26d43ce81090b66 0xe9c1d283530d5a) (w 0x20c43e185cf0b96 0x3d443c886510ea 0x290419480170016 0x18ec2c48a3f148a)) (q (w 0x21fc2b080cf128a 0x163440188810b0a 0x20447e89f50cd2 0x15844a2863b1482) (w 0x16342c2880310fe 0x220406788fd13ea 0x158443f40cf8cd2 0x2814401443f8b0a)))) (q (q (q (w 0xd2c1e344498b1a 0x140a300c5490a96 0x167231dc05300aa 0x1ab624186699196) (w 0x271e1e0820b0a7d 0x206a502c4c10b39 0x2906111822b12da 0x21f4523c51d09f9)) (q (w 0x7c40f988a90332 0x9a432985f50c7e 0x33c2e787e902ae 0x1a36475868c9493) (w 0x1a5c475ca411491 0x25140908069010a 0x1634067880310f2 0x23f42c48a3f0b0a))) (q (q (w 0x25b440c494593ea 0x21ba520c2230456 0x13041028a4b8a9a 0x18fc2ce81f1097e) (w 0x194c2fe85f50e2e 0x55c52082690c9e 0xa3c03483991272 0x27dc3bd81210862)) (q (w 0x19f43e0887110d6 0xe2c1b4894508d2 0x33c2e785cb13ea 0x251647e85890b0a) (w 0x80a520c55f0b85 0x9a4158814d0332 0x197e2e7864f0cbe 0x118a526c02d0401))))) (q (q (q (q (w 0x29462e48a4f87f6 0xbbc4af84f904ba 0x257e100820305da 0x17cc0cc86610e09) (w 0x9a410b865103fe 0x173c4af814d02e6 0x1f1407a8589019e 0x23f42c6880310ee)) (q (w 0x2c08e89f506ce 0x16408480a50156 0x4da4afc945054a 0x178431081e5030a) (w 0x1ac03780070bbe 0x7241638a49030b 0x17cc33082b10556 0x1fa40ab82690ca2))) (q (q (w 0x1df43ac809712be 0x28fc2e7879d0212 0x1f0c4a2805901ea 0x163440188751062) (w 0x162443c858510fe 0x177e31882a511fa 0x27922f0c1b503fd 0x17840b789e30326)) (q (w 0xe942c4858d05e2 0x63c4f241938652 0x22ec29d495f830e 0x86c27e887d0a0a) (w 0x8144af816f036a 0x28fc2c2858d0b96 0xe9402c89f70b12 0x25143e289770652)))) (q (q (q (w 0x64a4f1c9f511fa 0x33c4f1819385aa 0x27d447e805913ee 0x1f144bb86f9023a) (w 0x8ac2ef49e3928a 0x163440189e31036 0x55c3f445df91fa 0x173c115865f04d2)) (q (w 0x23b43f449e38c9e 0xaf24f2c14d02ae 0x294e0678a4985aa 0xadc528ca510b89) (w 0x9a41118a5309f2 0x193c4f1881b13ca 0x173c08e85df0bfa 0x163440180f5019e))) (q (q (w 0x23f44a2858910f2 0x200c34b89f506ce 0x177e47e85850b1a 0x278e2af82c50b8d) (w 0x1c5c3308a390556 0x193c32885fd0be6 0xe24f2c5cf0b96 0x10440178351031e)) (q (w 0x13041e0853e86a3 0x1be410d875710de 0x2064115865f0bfa 0x8041018205036a) (w 0x172c0a681570fce 0x26fc29f441188d2 0x86c43784c10782 0x197e23485cb040a)))))))) (q (q (q (q (q (q (q (w 0x1c144dfc97f04d1 0x7fc40c81990456 0x11a42e7865f0bc2 0xf0425f8a4a8cbf) (w 0x1c5c241859d0752 0x27942fe844d0d76 0x172c11582690c9e 0x1c1621884690b9e)) (q (w 0x1c1440c819312e1 0x1dec2c2887101ea 0xe920c9c4690eae 0x1634194895f02de) (w 0xb240c2495f8b12 0xaac15881f10aca 0x1c5c330863f1472 0x17f42f985f50c62))) (q (q (w 0x9a432786510ca6 0x24b440c80970456 0x64c102895f12e2 0x1d5c218865f0fce) (w 0x173c2e5879b0ef6 0x1044433882f0f7e 0x11a4438858910d6 0x61607a811d0b0a)) (q (w 0x19f20c9c51d0b85 0x27dc06789f5030a 0x1642ef84690f82 0x19f20c2c94511fa) (w 0x11a40c28411946e 0x61647e85850bbe 0x177e401858710fd 0x17d62c385850ffd)))) (q (q (q (w 0x1232318c22b0ab9 0x162c24646538b06 0x27ac23484108cbf 0x1232330c8fd0b0a) (w 0xc8c1e449458262 0x23aa4afc3a70746 0x257c034811d010a 0x27d4330880310f2)) (q (w 0x13ec291851d0b1a 0x250c47e8589128a 0x1672475c0cf030a 0x257c218871b118e) (w 0x21ac43784c10ef6 0x23ac234867d10e2 0x13ec0cc851d0a46 0x16241c589450a06))) (q (q (w 0x23f44a189f50b0a 0x19840c280cf0b96 0x5142bf8910830b 0x1c6e1fb857e8cc3) (w 0x1c1a463c1571405 0x141452047079452 0x251616b823c91d7 0x28e4226855f0b8d)) (q (w 0x10c435d87170906 0x279638086e892bf 0x170a4f5c4f30cca 0x7fa4fbc5c904b6) (w 0x7fa501c1d503b6 0xa40b94a37830e 0x29060ff8203030e 0x1f02525c2530afd))))) (q (q (q (q (w 0x257a3e0c7c508d2 0x12bc17686cf0e6e 0x1f9a367c5cb0e0a 0x1b3c0a68157144e) (w 0x3d4067877b0eae 0x21b424388190cfa 0x1f9a382c469030a 0x1b3c0a681570406)) (q (w 0x1c1402b877b0eae 0x21ac2088819090e 0x11a4436867d10e2 0x16242c28185019e) (w 0x1f044bb80f5061e 0x80a367c4150242 0x1b52382ca2700ae 0x173c25782690bee))) (q (q (w 0x55c38287e88bef 0x1a5c11585f7029a 0x200c43c881b090e 0x1f044bb86cf10f6) (w 0x61419483a30752 0xc3c2c485850b1a 0x17de4fa84150242 0x17242e1825b0afd)) (q (w 0xdb4183837f0702 0x16140c280cf1286 0x4842fb86cf80b2 0x11a433e45f7882a) (w 0x1b562c6867d9006 0x28e4276844d11d5 0x1aec38b86e50906 0x193c32885fd0be6)))) (q (q (q (w 0x10c40ab83a904de 0x1dec3f383a5090e 0x21b4438886b0822 0x33c2e785cb13ea) (w 0x17dc2c48585030a 0x1b5405f835308d2 0x34c00a805b1482 0x1624367812101ae)) (q (w 0x251416145cb8b1a 0x14140d185c51036 0x17cc37284ed09e6 0x9ac2f286510abe) (w 0x112434b87e9090e 0x29042e5887b10f2 0x33c2e7801500b6 0x16242c2858d030a))) (q (q (w 0x35c06980bf06a6 0x112636786d50242 0x19442e5c72b0dc9 0x68c4ab84f30bcb) (w 0x121c3d687b502ae 0x1f3c3e58a2f0586 0x1124008812d025e 0x2fc06980d70daa)) (q (w 0x173c1a986cf0242 0x27d2224c589030a 0x11262fb8449074e 0xbc22f9c28f0ef1) (w 0x151429545f78536 0x112622488fc8bfb 0x193e384871d0dcd 0x151a367c5fb0551)))))) (q (q (q (q (q (w 0x53425e46d589ae 0x1b9651486e48e13 0x1ed643c846910d5 0x11a440c896f019d) (w 0x1f044b888188f83 0x25ba3e0c00b08d2 0x33c3e0881b12ee 0x24fa3e0c0130016)) (q (w 0x27d41c580811276 0x1f063e084490f8b 0x151a202c40510f5 0x1a5c46348eb8a0a) (w 0x11a420888c69277 0x161422480691276 0x6143da867d080a 0x1f0447e85890b1a))) (q (q (w 0x10461fd85c8880b 0x75448881d90cc2 0x4c20281bf028e 0x16140c280cf001e) (w 0x11243e281e311fa 0xf0426086ac819f 0x112406781a4830b 0x6963918686819f)) (q (w 0x1eb2202c56110a1 0x1672224c081010a 0x171a330c54d097e 0xd140cb467d85aa) (w 0x5341374347868e 0x1ab628385b88d0f 0x1ed604080290241 0x1b4a3e0c5070a79)))) (q (q (q (w 0xc9c1d347c58e3a 0x23f60168416918f 0x138a49dc0850745 0x250e2a3854b0322) (w 0x7aa4a2c05906d9 0x27a4357495f916e 0x25de213859a8d5f 0x13c21f8c3f107c1)) (q (w 0x2141d349e993ca 0x1db63b6801493eb 0x19ca514c6f90a79 0x19ce17f8007141e) (w 0x2dc05980350062 0x52507c0ef01e2 0xb4c16041398272 0x24de49b8136945f))) (q (q (w 0x1e621fbc3f70b85 0x9c2520c85301fe 0xd1c199495f92be 0x122e24c848a868f) (w 0x1196232830708cd 0x166a233c6c50e05 0x158446ac5d111aa 0x295646b847c94a7)) (q (w 0x110c52bc98f0e71 0x175c2298a598ba2 0xa4c0784a5b88d2 0x16242464a5d8066) (w 0xd541af8672891b 0x14b61c4852c94bf 0x11e2530c21f0a91 0x298e1d783911316))))) (q (q (q (q (w 0x1202532c50709d9 0x19ca533c40d12b2 0x15321e6c3d9079a 0x1c0435943d9897e) (w 0x1ba627984430dd2 0x23a4186838509fd 0x96c15e44ff8692 0x23342ce48e984a6)) (q (w 0x29a626088cd8862 0xe8a51bca370405 0x11f2535c05900a2 0x1c32536c445124e) (w 0x29be35a85570d8a 0xd942f7866f0d11 0x119c3614689800e 0x12044c5838e88cf))) (q (q (w 0x9ac2fc86a68d87 0x1a8c464847c8bf3 0x23261d785388d47 0x5c2538c43108f9) (w 0x1cfc3534a73830e 0x1ce42e8473f8ba2 0x29de22e8a5494eb 0x295253cc4550f1d)) (q (w 0x1cac39c4a7b88a6 0x16cc394c5d10e52 0x19e633c82fe8e73 0x299a53ec7270b69) (w 0x1b143534a7f8192 0x2a062fd87408d4f 0x1962541c5d10562 0x9ac3a086598ce2)))) (q (q (q (w 0x3241478a858ba2 0xe8c013839e950f 0x2a2e16582aa9513 0x2a3629c846708f1) (w 0x9c2547c21f05e1 0x2a241994a918cb2 0x23944684a93873e 0x2a56493847e91cb)) (q (w 0x12a239ac7350ba1 0x252c2054a978982 0x1bec2d94a998d7e 0x2a761a98a929537) (w 0x2a7e0cc83530a01 0x11e2550c3671525 0xbfa551c40d12b2 0x232c2cb46778cee))) (q (q (w 0xe444c5847e954b 0x26364c68480954f 0x174235ac6c50d69 0xb843ef4a819502) (w 0x13ec02d836a9553 0x2a041554aab89fa 0x1fbc54b87f29503 0x1b4e4d086d2955b)) (q (w 0xbc24d0c5c30fed 0x295c2224aaf858a 0x12fc2a44a578ba2 0x2ace18b838e9563) (w 0x6ea55ac3171155 0x151a55bc2b303aa 0x4c42454ab989aa 0x8fe097823e8917))))))) (q (q (q (q (q (q (w 0x5d20b6c12b02d9 0x127c2bd41758256 0x15fe24f857e8af7 0x123a2c0c49f0b01) (w 0x4bc11e448f8262 0x6ee09681ba847b 0x7020dec12d0379 0x4b40df41c1825a)) (q (w 0x5ce0958172837f 0x241a120c12f0481 0x127c2be49078936 0x8ee097823a8afb) (w 0x70a11cc12f0471 0x127429541c3825a 0x138624d84e08a57 0x14ba272c49b09c9))) (q (q (w 0x126c271452f893a 0x112603d844889c7 0x194a38dc49f0e35 0x4c432f46538262) (w 0x292e24f8a4a8cbf 0x2ada246c1310919 0x4940d54ab7825e 0x23462ec88d08357)) (q (w 0x13421b2c2f506c9 0x124c26944d18926 0x15c624b857089a7 0x572117c127045d) (w 0x125428d415d8246 0x145e24a85168a37 0x6a21efc2f707bd 0xbcc19041a9824a)))) (q (q (q (w 0xc7e179831e8643 0x28e2244c1290911 0x12742fe4a398bb6 0x23de2ee88f68bfb) (w 0x285a55dc5f310c1 0x17745314a17825a 0x1a2617a868894c7 0x260247cc8f91205)) (q (w 0x176c4f7490385c2 0x27be0928a129303 0x299a1a8c41306a1 0xbd452f441388d6) (w 0x1b0e23686c29427 0xf3252fc46914f5 0x11ac55143cd85ee 0x29ee2ee8a8c94cf))) (q (q (w 0x29a2536c46914d9 0x108c53f4a698bb6 0x253e4a4894e94ff 0x1a0c2c5dd0309) (w 0x17bc00345ed8bda 0x178e2f180068bdf 0x1a2f3c5e7000d 0x17fc02440078bd2)) (q (w 0x17a631081368093 0x4da2ffc623026d 0x189c09b46218c4a 0x4de31481368c47) (w 0xb9a312c66d05cd 0x19d417f42e78cd6 0x189e342833e85ff 0xdea19fc683067d))))) (q (q (q (q (w 0x1a6c1f7437b8d16 0xfbe34e83ee8c53 0x1742335c7410ba1 0x1cac30e45d18e7a) (w 0x18a639586288c3b 0xfba19fc71d067d 0x1c0430543ef8e3a 0xdee380837a8c17)) (q (w 0x185a024c7370091 0x1b1431346178d8a 0x183e338860e8c4f 0x187a30cc6710c31) (w 0x1c8c364461f8ce2 0x19c6391867a8cdb 0x18ca316c7230c59 0x1c8c17346338e46))) (q (q (w 0x178e39285e285cf 0xbfa2ffc7250bfd 0x1c542f342ff8e4a 0x188638a86208bcf) (w 0x188a003c6f7000d 0x1ae434c46238dee 0x17b635c85ec8ceb 0x181233bc6b90ced)) (q (w 0x19bc31c46058cde 0x17be33785ee8c73 0x52095c12b0029 0x4c400a413d827a) (w 0x4b609680148263 0x52097c12f0029 0x1f2c00a413b8276 0x19ee3e980148cdf)))) (q (q (q (w 0x52341c78d0029 0x1f3c00a46858fae 0x563a480148d17 0x52a006c00d0295) (w 0x4c0a540118022 0x124417c84888027 0x122624c848e8297 0x292a247c18b120d)) (q (w 0xe142fe43f387e6 0x1a662368a628bfb 0x297a34dc5db11f1 0xc3c1cf469d8bae) (w 0x1b16016812a8d73 0x1532364c35d1565 0x27e40ee813f09c6 0xb8414e87dc8def))) (q (q (w 0x1c5607f8a8a8e03 0x1c76008800d025d 0x24da391c3890a95 0x6fa263c4c70992) (w 0x7540df472580ae 0x14f2395c2c3057e 0x17b432647378e6a 0x166c4a6840a8e7b)) (q (w 0xe7c02a836c8e83 0x7744fc4749874a 0x29d23c6c5470a9a 0x17bc36647cb931e) (w 0x1f4e02981be8f9f 0x44009800d0f59 0x23e616a85c88faf 0x1cda483c285155d)))))) (q (q (q (q (q (w 0xc6c1c947378a0e 0xf74509494d80e2 0x297e4ad86d09497 0x8f23a0c0c90e81) (w 0xb04531c2bd020a 0x110c35a86d69517 0x2a361ae83170952 0x1fb414f82a10fad)) (q (w 0x155c27485b29547 0x1f7a274c95b0886 0xccc1d247018e02 0x2ace1b680550012) (w 0x2af629c868d071d 0x13ea55fc5530b6d 0xa141784ac18a0a 0x2b16064840a9587))) (q (q (w 0x1d02563c0250255 0x27cc2cd4741851e 0x1b7e33b86de93e7 0x1022564c1830aad) (w 0x14745554acb92aa 0x145c33b86f2959b 0x52a567c1d10de7 0x279435247cf8f9e)) (q (w 0x121c20484ed15a3 0x2b4e1eb835d062e 0x24da56ac5610fed 0x19e256bc5130a22) (w 0x256c2da4ad9862a 0x1cd639a853895b7 0x268256ec5210a91 0x17224d0c55f0ac2)))) (q (q (q (w 0x96c2bf4adf84b6 0x29be537844295c3 0x2962571c619141d 0x2b842e44a5986ba) (w 0xdfc27d4ae18b86 0x1f5e3f687d695cb 0x1024221838d08f1 0x23cc4a5898f123e)) (q (w 0xe361eb873b14ea 0xfda573c5f10de9 0x141c2d943f787ea 0x145e378851695d3) (w 0x1bc63fa84310edd 0x165c2d984bf11d5 0x2bae3788a5491d7 0xd2c2a44aed94f2))) (q (q (w 0x642f74aef8a96 0x1061c9838f0082 0x1f9a578c263045d 0xdc42764aed95da) (w 0x17c4370437186ee 0x1b8648c847c86ef 0x15845744af38b6e 0x2a6654c847c95d3)) (q (w 0xb0457ac2510479 0x244a57cc2c315ef 0x102257dc349069e 0x74c3924afd862e) (w 0x6c41604aff857e 0x2bb43f44b0185a6 0x2c0e10289d895db 0xbc246bc8d708fd))))) (q (q (q (q (w 0x24642dc4b05853a 0x1174165847f1233 0x2c2628f84fa960f 0x10d621b84350619) (w 0x10de1fa83831161 0x1722458c5230619 0x171a585c52505b2 0x6a2586c57505ae)) (q (w 0x155a319c5e90c66 0x1dba587c73b1392 0x1f9c229838d0846 0x11fa588c7e90fee) (w 0x16145764b13875e 0x2bb2588cb110fca 0x161c3ee4b158b06 0x107c33c80410196))) (q (q (w 0xc5c204840f08ea 0x1eac3f087eb07ae 0x1f9258bc44f08a2 0x1fa458b8b198b0a) (w 0x23cc353869515da 0x2c5e58a87ef0fce 0x12b43f984bf1225 0x10400e83a9075e)) (q (w 0x2641aa86791426 0x110c207841f0836 0xf5c18b838d088a 0x1a543d587e10fd6) (w 0x1f1447986b50d4e 0x1f5a00ec7e70e76 0x7458c438d8aea 0x2c4458a87ef162e)))) (q (q (q (w 0x2c6200ecaed0fd2 0x2bb458b8a5907ae 0x763f3801d0fe2 0x292a576c54f0b65) (w 0x249c2234a4b87a2 0xf5c57e4b1188fa 0x1aec23e87e895fb 0x2bf258ac41911a6)) (q (w 0xea42a5473f8e7e 0xebc2838a7a962f 0x2c6e28285c494f7 0x171258ec91f0dd5) (w 0xb4c1784b1f8a52 0x110c1a986b89643 0x1ae634f89250812 0x2c8e1cf83431525))) (q (q (w 0xc82592c3670619 0x17bc344868105f6 0x111400f80450132 0xbee20584090886) (w 0xd92340c3a911ad 0x13ea344c965034a 0x91c2b84b27947e 0xc32594c5570aba)) (q (w 0x14942e24b2b8ae6 0x2b162118ac4965b 0x11fa47ac06911e9 0xed43444b2f8782) (w 0x110c222804508fe 0x263c20f841b0d76 0x1fcc53a8a5511a6 0xf5c00e87e10fd6))))))))) (q (q (q (q (q (q (q (q (w 0x94c12d82be9663 0x87c2d487d7020a 0xcc40dd87ad1546 0xc0c26d852100a6) (w 0x140c1cf83a31512 0x1f8c3f68a9309f6 0x2b143b7401d803a 0xd4c22186b11296)) (q (w 0x1f743f68653003a 0x139c59883d70b0e 0x1a042c185850fca 0xc74066840e803b) (w 0xd641b18965140e 0x106c2ae8443045a 0x252c4e4898f083e 0x121c39d8a7514aa))) (q (q (w 0x1fac1eb801d0fe2 0x160c3f787ab0fc2 0x16143f285870fba 0x107e2c085a8803b) (w 0x1562340c4670a79 0x1f9a598c569044a 0x763f48b15003a 0x102c204801f0641)) (q (w 0xbee1eb82fa8643 0x140c58ac0530745 0x12845934b3386d2 0xd9c5844b2786a6) (w 0x232e465847c9613 0x2cd616e82db0fad 0x2baa59bc30308c5 0x12aa00ec7e9003a)))) (q (q (q (w 0x9aa264c4c902a6 0xf5c35c4aeb8aa6 0xbec59384428d73 0x249434f84e707ae) (w 0x171a59cc7e7164f 0xc3c2544b3b966a 0x2cfe1c08546967b 0x2a8233fc3c30cfd)) (q (w 0xfdc1864aa18602 0x1bda1fbc51d15f6 0x1bde4a183a30702 0x1e3211cc2510471) (w 0x13645304afb967e 0x1a7c49282fa967f 0x1aea17dc47d0d76 0x1202593c47d164e))) (q (q (w 0x12025a0c53908ce 0x114c3f34b438842 0x1fa453c87e6968b 0x16143fa401d803a) (w 0x2a96552848094f3 0x1c325a3c3bb0996 0xc40764b498d4e 0xc1c2938ae09697)) (q (w 0x5b60c3816c969b 0x14aa5a7c3850619 0x119c29f4b51860e 0x2d561e088f716a7) (w 0x10225abc3d70815 0x130429f4b5987ae 0x15841eb874096b7 0x110c4c8840e96bb))))) (q (q (q (q (w 0x24a41564b5f87ae 0xfdc1a1874896c3 0x24942234b638602 0x169c59a85c496cb) (w 0x2d9e489851d09ba 0x2cee26e85a71675 0x2cd45b4c5750b8d 0x1534294821f0fae)) (q (w 0x171259dcb3b0a8e 0x169c1868b350712 0xfd43f6834f09ba 0x160c56987ee869f) (w 0x149c21a85a78fca 0x2cec1a785470a0a 0x1fb420c8b670fe2 0x17743f985db0fea))) (q (q (w 0x2caa569c5d70fee 0x2cd42e485c70a4e 0x2cae3f684db09ba 0x2a8c3eb85750b51) (w 0x151c2a68529043e 0x171410e838c96cf 0xbc21c6cb350a96 0xe3429485431546)) (q (w 0xe365b384dd166a 0x1fcc2ed87f515a6 0x2b4e2eb87f70bba 0x2d9e2e48a611669) (w 0x147421a85a70fe1 0x2cac5b385050a4e 0x1fd43f68419086e 0x1fdc2ee87f30bb6)))) (q (q (q (w 0xc322d3cad30bae 0x2cd41c185c507f6 0xd2c2a084dd1656 0x15d42e24b2b8fda) (w 0x298410e8b350fae 0x16fc1784b678a92 0x15142948aa30b52 0x2b4c2d38b2b16ce)) (q (w 0x1fcc2ed87f50fc6 0x1fa42eb87f70bba 0x1a5437545a78fce 0x169e2d3801c95a7) (w 0x151a564cac90d41 0x2d8c1a7830d0712 0x1fd459d83f50fda 0x1fcc2eb87f70bb6))) (q (q (w 0x1a7c562434f8bba 0x11ec3ee86bb07ae 0x1dbc3c784550b0e 0xea41e184350fca) (w 0x1f9c3f68419069e 0x17743f985db0fea 0x16a42948aa2869f 0xc342b98b2b16ce)) (q (w 0xd3c1c683c3078a 0x175c3fa87f30fee 0x743f685db0bba 0x171200ec7e90b4e) (w 0x814178434f83ba 0x10d648c847c871b 0x277c35e45a788ba 0x2bf458c491988fa)))))) (q (q (q (q (q (w 0x160c3f787e70832 0x106424086bb0d3e 0x1fcc00e83af0b9a 0x1f92595c7e313bf) (w 0x117459cc5851672 0x141428387f10f1e 0x1aec36086ff0a7a 0x1f843a583c111ee)) (q (w 0x1fdc3f985cd0f56 0x7417882050832 0x1a0447b4b3b8716 0x2cec5954b638782) (w 0x2ce43f84b2b8fd2 0x256c2dc85050a0e 0x117423e86bb0d7a 0x17343d587e10f1e))) (q (q (w 0xb143fb87f3003a 0x2bca4efc41913be 0x17343c78af388ba 0x2caa59cc2c5003a) (w 0x16962d287e913be 0x277e0a081450441 0x742e68b630e95 0x13044624b2b840a)) (q (w 0x2ce62b08b38918b 0x15641ea8261045d 0x1b34324814b0aae 0x98656b85f10bd2) (w 0x166c16682cb099a 0x23042db859711a2 0x1af435f89d712b6 0x1e3c22e847d0d76)))) (q (q (q (w 0x1f843f58561168e 0x141c00e85cd0f56 0xbc459583d58a26 0x1fa459c84190fe6) (w 0x1afa324c7f50832 0x2cae23e89bb9376 0x742e6878f08ba 0x1fd432482850832)) (q (w 0x16963f487f70b4a 0x15ae2b6856b15ad 0xb2c26684cb04c1 0x165c46882cf059a) (w 0x16dc57485b30b36 0x1aec4eb85cd0ac2 0x1afc46086bd12b6 0x15841ea85b284c3))) (q (q (w 0x16721eac01d0b9a 0x173426686498526 0x742e689ba9673 0x2c9e59387e69377) (w 0x2b5a1eac3d50fe9 0x130c2628ac5079e 0x16dc3f787e5059a 0x1f742af85830b0a)) (q (w 0x1f843f585870b52 0x256c35d869f0f56 0x2d8c3c7876f0d7a 0x1d2c1e0853f097e) (w 0x173423e86c10dfe 0xf5400e82f1040a 0x11f435e895b0fe6 0x1fa42d2801d0b9a))))) (q (q (q (q (w 0x2ad459345a58fee 0x1fbc3f284fb06a6 0x1fb42c185850ca6 0x26243f987ab0fc2) (w 0x742e6847d0d76 0x2c9e07f8444956b 0x141c3f88ab507a9 0x169416285b90a0a)) (q (w 0x173423e86bd12b6 0x1fdc3f487f3003a 0x16962118b1887ab 0x1fa41ea86f10ede) (w 0xf563f487f7168a 0x1fc458081b114c5 0x2a8c38082eb0a0e 0x9b2378c29d053e))) (q (q (w 0x299c56284a70aa6 0x16143f787e50192 0x1bc42d985390b06 0x1b1c32c876f050a) (w 0x1b0437f86bb0d3e 0xf0423f86bd12b6 0x173414e87dd0e96 0x9b63b785a5003a)) (q (w 0x742e689bb08f9 0x9b43fa82850fee 0x1fdc3f483d50fe6 0x129e3fb87e9168a) (w 0x10c43fa8b4504d9 0x1fcc1ea876f094e 0x12a2136c7e90fee 0x23441eac4090a9e)))) (q (q (q (w 0x16960d982c0894f 0x1dc2378c3d714d9 0xb0a380c80f0862 0xb2c2dc49bb836a) (w 0x132c2668ad694c7 0x2c660dc82c2956b 0xb0a59dc561101d 0x1ec25a2c2c104a2)) (q (w 0x2d1e40380130022 0x1d325b3c5610aad 0x7e40b64b6b8762 0x86c0fe416d804a) (w 0x2dbe22a8a6c96db 0x200a5a3c00d168d 0x6d41604b718902 0x2dd610a81fe96e7))) (q (q (w 0x80a5bbc4bb0401 0x171a5bcca3702e6 0xf5c4c94b7b84a2 0x7040fe499396b2) (w 0x2dfe460859696fb 0x16cc2418505162d 0x1c64390895b123e 0x2e0604283a4962f)) (q (w 0x249c22149cf939e 0x26442044b8388fa 0x4143d84b858896 0xe041b54b87820e) (w 0xe425c4c50309fa 0xc0c21e4b8b9316 0x201c5a3443b8876 0x2d1e2fa880e887b))))))) (q (q (q (q (q (q (w 0x5ca5c6c4310846 0x236c2564b8f8976 0x105406d48db8b3a 0x62c0b94b918056) (w 0x2e560b181fc9727 0x2e5e16982d10879 0x2e6616080ab0579 0x2e6e3a683b11005)) (q (w 0x24725cec3891285 0x1a7c5ab4b9f96d6 0x14e25d0c47b0d76 0x1a541d5838f06e6) (w 0xeae45a86f90dae 0x9ba5d1c14d0405 0x260c3564ba58bca 0x141427749838782))) (q (q (w 0x2ea6129823c974f 0x2eae09f82151359 0x22025d6c64503dd 0x24241e34baf94ca) (w 0xdf41e349098a9a 0x2ece054812e9763 0x2de40b9813f0381 0x2de402b8bb5944e)) (q (w 0x2ee60e48a10976f 0x80a5ddc1b315f1 0x24b25dec12d0256 0x9a25dfc0d701a6) (w 0x153443e4bc18456 0x206c0d1887a9787 0xaae4df82aa978b 0x28424dfca2b0551)))) (q (q (q (w 0x120a0a8c15902a2 0x118a0acc7c108ce 0x120e2e385c50712 0xf22515c22b0ab5) (w 0x19140f54bc78706 0xbe42488a109793 0x2f3610e8b209797 0x13cc368c5cb0da1)) (q (w 0x1cc0f84bcf895e 0x27744ff859897a3 0x2f560ef852e97a7 0x24da4dfc9bf03e5) (w 0x36a5ebc5630aca 0x16d25ecc009001e 0x55c43c49ff93fe 0x1e341a283a497b7))) (q (q (w 0xf14199478d878a 0x2c5e58b859a97bb 0x27ca5efc5610862 0xf624f9c5610862) (w 0x2044e043d98752 0x2f8624384ee9383 0x2f964368be38346 0x425f3c23d0579)) (q (w 0xd0c1994be983c2 0x17c0308a108687 0x3e4059811497d7 0x2fbe243855897db) (w 0x140a26dc4db0a8d 0xe4a5f8c4fd0702 0xebc3a94bf3862e 0xcb6196802e97eb))))) (q (q (q (q (w 0x2d025fbc3b30a7d 0x200a5a0c5dd075e 0x117423e4bdb97b6 0x2fee29084fc97f3) (w 0xe425fec5d50a71 0x17744644bff875e 0x13f45ea82c09193 0x1b3c3354bd597e2)) (q (w 0x115454a84468d9f 0x18da54ac5cf0b9a 0x23e20d4c1a90bda 0x3231bc505089a) (w 0x1c72600c2170426 0x24d2601c2170426 0x301640f8011001a 0x301e008800d1259))) (q (q (w 0x302640c82e11001 0x7f2554c2e51551 0x44006812d0256 0x30362108a6c9817) (w 0x2b1a607c4551001 0x2b1e0ff81fd00a2 0xafa608c0131809 0x8f415d4c13847a)) (q (w 0x115c2e48810982b 0x41c1604c17889a 0x306e5cc8ac69833 0xb02605c0131815) (w 0x1a341c84c1b9836 0x1a361d9835d0f82 0x30762e283fb0afd 0xfa42cc4c1f8b92)))) (q (q (q (w 0x173c2e6868c87d3 0x15341c289f88d1b 0x4140904c218a92 0xd741d88a949847) (w 0x1e403f813c984b 0x30a608282be984f 0x166a615c0ff1849 0x2140b848cb9196)) (q (w 0xd745534c2d804a 0x2a9e2e785cd0762 0x9dc27e81df0579 0xaf2617c1b10cbe) (w 0x6240fe4c3184aa 0x30745854c33831a 0x4da585c2d90a4a 0x303260ec677041e))) (q (q (w 0x2a2a606c5cd07ae 0x10442bf4c3585b2 0x2b2e56583928823 0x2eaa61bc455154d) (w 0xec44c64c398a52 0x6b450182c0931b 0xf8618183e09877 0x30c261ecaa70e99)) (q (w 0x10442be4c31849e 0xec41e0884c8823 0x114c22a87a8987f 0x41c08289329883) (w 0x2fd42404c439036 0x2fd62e785cd11ee 0x173c2e6820b16c5 0x311e2e68b6e988b)))))) (q (q (q (q (q (w 0x31263d384310ed1 0x312e43884310ef5 0x29a2626cc250fe1 0x17344c64c4f8766) (w 0xf04534498d8b9e 0x1fbc3f487f318a3 0x314e3fa876f0e96 0x10f2371c6e30d75)) (q (w 0x200a602cc0505c2 0x30f640587fd187a 0x206c4118aa70e9d 0x30f661e82e1102a) (w 0x315640d84550f25 0x207a62bc4550f21 0x3166009843d05c2 0x152262dc9890721))) (q (q (w 0x1fc0ff4c5d8a3a 0x2024628880c98bf 0x318e2c4817298c3 0xbbc62f81fd0312) (w 0x163417082e30fba 0xb2c22e89f298bf 0x2f8440549f39022 0x12fc2a48c5d0a0a)) (q (w 0x1afc4de88c10b3a 0x2e025f0c5cd0d76 0x153410087fd091e 0x1f741d48b9f0762) (w 0x12045f089f298cb 0x2024628880d18ca 0x10c462f81990b12 0xbbc3c8874d1006)))) (q (q (q (w 0xb841718771101e 0x163414285cf0b9a 0x6240b949f38b0a 0x317e0ff81fd00fe) (w 0x158425f8c5d1051 0x1afc4608a390b3a 0x20540e083b10902 0x173c2e6808500f2)) (q (w 0x2c5a632c4311552 0x1e4c414845d0ac2 0x26b400481c10a3a 0x3194100818902e6) (w 0x2084628882518be 0xa142e785cd0b12 0x1fe4554881f1386 0x161441384310b1a))) (q (q (w 0x283a58bc9f30ee6 0x16244104c65818a 0x2c5c10d882518a2 0x1fe455482850b9e) (w 0x1dcc2c288270b1a 0xd741c74aa993e6 0x319e1ae8390962f 0x1d3c4f98aa91035)) (q (w 0x1e400a49f393e6 0xbbc0ff4aa980fe 0x27cc06b80150366 0xd745b24c699552) (w 0x273c23e87530d76 0x8043b2802d0862 0x17340da87610b0a 0x115408380f50b9e))))) (q (q (q (q (w 0x1d640ff87570e8a 0x41c00a82ef0e86 0x27cc5548c690242 0x11f458e84f296cb) (w 0x173c2e6845506ba 0x1d7c21884870eae 0x1d842c285890eca 0x1d641608199036a)) (q (w 0x1d0c3a982eb0e8a 0x4140698121010a 0x48258ec9f316ca 0xafa5b2c0d700fe) (w 0x27642774c6985d6 0x1aec62889bd10de 0x2a9c23f877b10e2 0xec414285cf0b9a))) (q (q (w 0xc3c38d841698d7 0x10c4439898d0b8e 0x1e6c3bd887108ba 0xe4238dc44d0b0a) (w 0x1c6c1ae84f315a6 0x16142e783b118d6 0x15244de8ba68e37 0x115423e884d0d76)) (q (w 0x24e43cb843118a2 0x173438d8a350eee 0x1a420082850b9e 0xea41d98bc28e37) (w 0x13cc37586950722 0x1c6c421886506ba 0x1c6e03485cf090e 0x21243d08c3710f1)))) (q (q (q (w 0x1624034871b10d6 0x262450983908e37 0x1aec2b183130636 0x10c42408981131a) (w 0x21b443d83b108aa 0x1e8c44a889f0f06 0x1f34442884b1016 0x162415181950e36)) (q (w 0x78c2e785cd0b0a 0x27cc0da8199163a 0x8dc0fb808500d2 0x25c4fe8c690566) (w 0x2d9409680d30242 0x2caa38dc9f30366 0x15844c049398862 0x1c6c0578c689657))) (q (q (w 0x2d944f981b3025a 0xa7c150800c8e37 0x2f0c62888709787 0x1dec432886b10de) (w 0x213a634c28510d2 0x21244268bc318a2 0xa1442387771086 0x1aec45a84ae9787)) (q (w 0x260423f8c470a9e 0x227c1d884550862 0x1e0c436887b112a 0x173c2e6884b0f46) (w 0x309462486c298d7 0x31b61ae85cd0762 0x2f3a368c6d1095d 0xd746368879090e)))))))) (q (q (q (q (q (q (q (w 0x141436884ee979f 0x21ac63489ad090e 0x141437146d18b9e 0x26b4243847d0dc7) (w 0x21245e1843108aa 0x1ddc4218bc38f2e 0x31ac3688bcf146a 0x2102368c5cf0b9a)) (q (w 0x28d43bb88431786 0x120251ac5cf0b9a 0x105c4da84190762 0x112c22683cb0b8e) (w 0x173435a891f088e 0x309443c4bc38b9e 0x1bac27984870f42 0x2f0e2c4835d1786))) (q (q (w 0x26b424386e30901 0x31a443883b10862 0x2f0c3bd886510d6 0x10042e785cd146a) (w 0x29b2371c5890b0a 0x10c41898a951496 0x225444f83b108aa 0x1e8c3c1886d10f6)) (q (w 0x1b8c3e688851096 0x16242c280170b9a 0x202c61287fc8dc7 0x1b4440187911002) (w 0x273c0a482570dc6 0x5340c4802d0546 0x16342c285890402 0x6cc0cc8b1d0802)))) (q (q (q (w 0x4b44f981b5035a 0x46c08282b705de 0x6cc38d80f5023a 0x311c3cb46d193e6) (w 0x2f9a371c8431082 0x93c60a471b9862 0x16340ff811d0576 0x27cc36882ef05d6)) (q (w 0x1b441758b98946b 0x2a8a368ca3513e6 0xa7c14e843d05ca 0x31343f44a358542) (w 0x1d2c3f387e30f1e 0x2ecc0438120963b 0x2f3e4fe8c129787 0x2f9e3f382e51001))) (q (q (w 0x1fdc3fa8bdf04d9 0xa142e785cd0ede 0xbac2c68bce97bf 0x1ec2609c9f3020e) (w 0x163460987ad05ca 0xb9440147ad8da2 0x31844074c138fd2 0x314c172874d0ee2)) (q (w 0x16240df819518ba 0x8dc4e18c130546 0x173c4fe82c1057e 0x24e260ac00f050a) (w 0x203c408893988ba 0x173417287710f22 0x2f7a626c2850b9e 0x31343c787f708ba))))) (q (q (q (q (w 0x41460a858d1826 0x161436889f30f5a 0x1fd23d6c2eb05de 0x1dbc3c787f71272) (w 0x1b4414285cf0b9a 0x117443949398b0a 0x1d9a5efcc410f36 0x17344654c158ac2)) (q (w 0x16346264c418b9e 0x304a49cc5851272 0x24e636889390b1a 0x2c72626c3f508c5) (w 0x111c28e835313da 0x1aec2af89250b8a 0x10c422a847d1882 0x1dbc3c787f518a6))) (q (q (w 0x318614285cf0b9a 0x20345f081990e35 0x2e3422a8c5108fa 0x1dc43c8880f1012) (w 0x47463082e50e9a 0x304c5f38bcf01ea 0x173c2e6858d0b12 0xbbc2c286d1050a)) (q (w 0x24e43d6800b05d6 0x17345ae46d193e6 0x1fca38dc4270b9e 0x1f923d6c80d05ca) (w 0x2f3a49cc7ff05ca 0x2d5a4f9c2bf0152 0x1dbc21186a38d46 0x27ca5aec5cf0b9a)))) (q (q (q (w 0x2d745f349f38236 0x304c36889390192 0x2f9a5aec2e50ede 0x1e3c5ae8be188aa) (w 0x6fa5aecc1305ca 0xbec27385831386 0xe2c3d787fb1012 0x173c3b884230b9a)) (q (w 0x2c0451a880e98c3 0x121c251880b0b3a 0xf5c5ac855d18c2 0x1a7c142800b1786) (w 0x1afc46086bb13ae 0x17343c88be108fa 0x304c5ae87710846 0x14c15f82230b9e))) (q (q (w 0x48436889390582 0x27ce5e78be713e6 0x2a625aec3d7188d 0x14fa54cc5cf0b9a) (w 0x262438183930672 0xd404986070c1a 0x181e1d985cf0b9a 0x31863a582e50e99)) (q (w 0x31a61af83550799 0xaea635c3890a55 0x85c00982d1046a 0x2632636c1f70426) (w 0x157c54d498d862e 0x6d45c44a9b8f82 0x31c60da850298df 0x17341ae83b313a5)))))) (q (q (q (q (q (w 0x31ce24484bc93a7 0x171a4dacbdf1369 0x2d8a635c5c518d6 0x5ac1004c758862) (w 0x8c014820098ef 0x31ee1c1846298f3 0xc1c1e34c7d87f6 0x80402981c098ff)) (q (w 0x62409f8c331903 0x130429d4c33831a 0x10244aa838e9907 0x91404d8af092ab) (w 0x2bc616a82f08137 0x64e28e8adf0325 0x2b7e2e28c7d0b91 0xd7447986950721))) (q (q (w 0x1a40ff4c7d88e2 0x321e39289fc990b 0x2bc2644c2a115e1 0x14742e24c8b843e) (w 0x323e1ae8446991b 0x1cd62ea85070e69 0x7c2648c1a309dd 0x109c3a04c939242)) (q (w 0xd401989368e83 0x22042ed88a6992b 0x238c2e84997932e 0x109c3f248e3890e) (w 0x1dbc2c3858d0fea 0x16343bc4c978fba 0x10c442a4c998ee2 0x200a64dc58d10c2)))) (q (q (q (w 0x326464d8c9d971a 0x203c21387709933 0x108c213887e9937 0x1df264fc2e11932) (w 0x326464f87870842 0x32743b84c9985c2 0x32661708c990b0e 0x1df21a5c34b09c9)) (q (w 0x21fa272c421084e 0x327627287870846 0x2184480c90110a9 0xd744504c9f993a) (w 0x1ddc211883e9943 0x297e52f84aa9947 0x329643d84230f05 0x329e10982dd05e1))) (q (q (w 0x243a654c05303f9 0x32a410041b7836e 0x2d5c5a4855c921f 0x62c1004b4987ae) (w 0x34c5de4ca98322 0x1e36180878c9957 0x32b6180836d1165 0xea42238927130d)) (q (w 0x2144fa83a506a6 0x13746104caf88de 0x4840fd82c29963 0x26aa659c0d1046e) (w 0x41c09049ab80f2 0x104a611cc230256 0xc5c4d14cb5862e 0x2eca65bc40b081a))))) (q (q (q (q (w 0x32e615f82c10366 0xdb418083070871 0x1264329443997b2 0x197e24c865e8ca7) (w 0x17f2246c4990919 0x2b41f845fd83ba 0xfc624e852c815b 0x2402296c02d171d)) (q (w 0x17543e044e589ca 0x1c76009871c8f83 0x277226dc3c509b5 0x175435649018ba6) (w 0x2d5e2378b568d5b 0x30125c7c1471871 0x11c43644c0598b2 0x2bf62388afc8d93))) (q (q (w 0x2d02136c0cf04d9 0x4a45e54b4188da 0x30be0a38c2e9797 0x2c2a589c5dd1625) (w 0x11ac53f4b0b828a 0x1a2617a868894ff 0x6a239fc4710e7d 0x4fc65841a9824a)) (q (w 0x23962ec88e49873 0x29ea529c5d314a5 0x125456b4a7b88da 0x2e162378b8495af) (w 0x2ad25b1c5dd16c5 0x175c5794ab58926 0x15ae24a856a98b3 0x260a0a8c12302a1)))) (q (q (q (w 0x124c26349838bba 0x5662ea8158898f 0x2552629c0cf18a5 0x176c552495588e6) (w 0x31d62ed8c74954b 0xbea546c4731519 0x11ac56242fb88d2 0x2d662378b58958b)) (q (w 0x2c4a5ffc46d17fd 0x1764574446d88da 0x2c4e0a38baa95d3 0x29625d5c00f1775) (w 0x175c5834a5988e2 0x264e2378992960f 0x2d7a5ddc085139d 0x11bc35c4b5f88de))) (q (q (w 0x32ee0ec852a9963 0xc5c1d880730725 0x11439e4cbd88d6 0x2640638247045e) (w 0x15742ab84450886 0x173c24383d716ae 0x1cf612b82f0848f 0x2c8265fc4b9147d)) (q (w 0x207c6084cc19386 0x330e5ab8c089823 0x32642e785cd16e1 0x331635d8b7185c2) (w 0x2de2663c0ff16b9 0xc641c94cc9864e 0x1bc2665c5cf00e2 0x333e22a8ccd81fe))))))) (q (q (q (q (q (q (w 0x28f2663cc99198d 0x31a42234cd180d2 0x200422a80ff14da 0x1ebc64c85cf0b9a) (w 0x1e444018925100a 0x2624170874d1996 0x1a7c5ac4c69998a 0x32646348311198a)) (q (w 0x2422634c2a51812 0x130c40689098436 0xe2c189833f097e 0x16244044335866a) (w 0x1f7464c8035066a 0x1afc3a6877105c6 0xb8463487ff16e2 0x116c0e88936806b))) (q (q (w 0x2cc089811108b2 0x16243ff411181ee 0x2d1a0e8c2e118d2 0x14fc0e888090982) (w 0x1734102821b101a 0x1b0437f82e30fba 0x7461708c6916e2 0xcd64058c2b1811)) (q (w 0xe44088806d1795 0x5741b980630956 0x17a409b862d0cee 0x2fdc5a08563041a) (w 0x13044688291129a 0x203c4048c4f1672 0x173c2e685f50b12 0x1ebc3fd8c9905c6)))) (q (q (q (w 0x331445a8989100a 0x1e44401874d0ee2 0x1b0437f86c70c3e 0x1ffc5b886bf1182) (w 0xd601a82e118d2 0xc1c1c1894f05bd 0x1804577854b0282 0xcd219fc9ad1626)) (q (w 0x141458388110a3a 0x173c2fa8589067e 0x1e44401874d100e 0x1b440e882f10716) (w 0x20341528c690ffe 0xb8417187dd006a 0x32642e68ccc806b 0xcd624384aa83a3))) (q (q (w 0x1ffc316c1d11811 0x253e00489e0926f 0x2d6c40649e18242 0x2d1e2e682050436) (w 0x1842a984c71549 0xabc1e880b500c6 0x3fc5368115022e 0x1b4417882c51002)) (q (w 0x173c2e6880f0b1e 0x23743d787fb1932 0x200c3a68771198a 0x2dc4363861f0f22) (w 0x24740ff81991012 0xb8417187dd006a 0x18631685f4806b 0xa943c88803006a))))) (q (q (q (q (w 0x184407403585c2 0x200c4048035168e 0x2dc436086ff0f22 0xb8417187dd054a) (w 0x1864e182f0806b 0x200c01a8589126d 0xd617082a50f22 0x200c3c884551811)) (q (w 0xd6152803505c2 0x1d3440683c11005 0x804316c21b055f 0xd417082e30fba) (w 0xd41708b9a91bb 0xb425a8b92923b 0x12d42a682ae896b 0x1ff401a83a9074a))) (q (q (w 0x18b446e82e1123a 0xd417082e30fba 0xabc5cf8802855f 0xd617082e3006a) (w 0x126c0ef8c0b0fad 0x11f2157c54d0a96 0x1c8422e862d923e 0x1fd4294859d0fee)) (q (w 0xa6c14e82990fae 0xb8c2e785cd050a 0x169a46ec0351932 0x13b22d3c5cf0b9a) (w 0x11f435d89bd153a 0x121c64c85cf0b9a 0x57248ec2e30fde 0x1f1425584a90042)))) (q (q (q (w 0x2a4c1a984ed0dce 0x247422c82ff0c5e 0x137c2c687ef090e 0x2cd42c587f102ee) (w 0xb142d387f70a3a 0xef43f188dd05e2 0x1fa43c783b1076e 0x32643f587e10e96)) (q (w 0x153425f803505c2 0xea4171854b0a0a 0x57c03c8b7c8043 0xb6c178415d935e) (w 0x116660582ff8532 0x137e294851d02ba 0x18be42883b10ecd 0x23763a283b10f2d))) (q (q (w 0x237448ec2cb0b4d 0x70249bcc990c5e 0x13e402d8a9d83b2 0x2d1e042893b03fe) (w 0x165a5adc58709c5 0x17342ef856113fe 0x141425f82e11932 0x22043ce82cb1102)) (q (w 0x8426f8b47126e 0x15342a5849b0a0a 0x861d48035054a 0x2a7248ecc991239) (w 0xbc249bc1fd121e 0x2a7660589ff8532 0x2dc614d82991815 0x77c4fcc30113f1)))))) (q (q (q (q (q (w 0x9e42c382f109c6 0x2d6e0b48b5a96fb 0x2e6e034814d0401 0x11e435d869f15f9) (w 0x2b2a615c5cf0b9a 0x2f744fa4acb862e 0xa041004bdd9276 0x2aaa627c121006a)) (q (w 0x31a624c8309093a 0x7645018b051359 0x5a44d781ff028e 0x331c3c74b058402) (w 0xb8c3f287e90fce 0x313c01a8905198b 0x1b8c1eb883e989f 0x3d464c858d1082))) (q (q (w 0x218a371cc4f006a 0x33363cc8855160e 0x1ac443c894b15f9 0x17341eb844514da) (w 0x2c1c4394cd38b9e 0x26d4669879b10ca 0x333407a8c990b9e 0x302c4d682db0a0a)) (q (w 0x161c0b480210b9e 0x334e01a827905e2 0xc1418483c7055d 0x9e41788cd30292) (w 0x1b8c2c6803505c6 0xd410089af160a 0x16743fa4279989e 0xbc425f8285053a)))) (q (q (q (w 0x6ec0ec81d50a92 0x326417182a50b9a 0x2c1c3fb42af806a 0x1fd2371c5050a52) (w 0x2d45f585870c92 0x117408a81170166 0x78416282dd0fee 0x2bbc25f83c7070e)) (q (w 0xd437185490a96 0x1dbc3f087eb0f56 0x1afc46086c70c3e 0x120435d89891996) (w 0x1fa42e785cd1932 0xb8c3a587e50fc6 0x162c4d641158042 0x1fb42a4818b0b0e))) (q (q (w 0x1fdc28e8b1c870f 0x173c1c38505160e 0x1fa407a8021006a 0xaba1c3c2e30f1e) (w 0xa643eb42af80ae 0x2ac11f46498536 0x1924178828304a2 0xd41528387022a)) (q (w 0xabc08d878f01ea 0x326424086bf1182 0x1fa42e780210b9a 0x9e401a858d05c6) (w 0x158462c4115989e 0x1f940e887e684f3 0x1fd44d0858d089a 0xb8c01a878f0fd2))))) (q (w 0x12a450084ec83a3 0x162c3f887ef090e 0x141458387f70a3a 0x22d43c7859703a2) (w 0x1afc46086bb137a 0x842e68c990902 0xd408a87e90b9e 0x157c2e30fea)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372562438),(6,1026919682631073927),(8,1026919682631073931),(9,1026919682631073939),(10,80273610948624),(14,95663820357678),(16,1085464272655867963),(26,12214329403),(32,67963555842068352477073370509482319890),(36,124824321182498850242396171),(48,1116996073896149165),(77,1378133375638200343),(86,14832787611),(103,95),(136,212523987676085549755578895149867877585073753781592076),(138,8892258481817795420219),(149,91819019944070),(150,94018043199622),(151,98416089710726),(152,124804368777350),(154,113643749955257345163853849),(155,14905419600110310195234),(156,92918531571846),(157,95117554827398),(158,99515601338502),(165,194620672491619),(168,2089335797133173826439968242941962),(172,309519165923789313520106602544),(174,70729023460506727251017897),(182,100067437764751),(183,38219666114402621502978175144194850951),(184,1035923583082487942),(185,1035927981128999046),(186,1035927981531652230),(193,3416435),(194,299615645461932318731236999185),(201,1139543212648267957),(210,3187019),(212,163425616307353245215308726278),(213,10994736881380318609451),(219,1062978716488294539),(221,837765199746654346),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(225,1053944579064422538),(232,9150648005737360908347),(279,11289668611578937106450),(284,851282596369686674),(285,102266796671155),(286,100067639189650),(287,102266662445202),(288,102266796662930),(291,2268352339660362682511913623595129562200166366323748913177),(304,480499473734250616438069772547065448251421),(310,138554572652590),(316,37783396411923846228574237),(341,153522700935649406041897353242),(343,614091103760218016110971707451),(371,1751934893556154414),(381,174242186203510611177307076387051456184354),(383,139100503318704),(399,12027664488512367419398),(400,6937391252185562137352696987500616),(406,4665484109443757495728421985124487),(408,596757225119620152176533700742),(410,1612347497450889254),(415,41210956514424092302560664137309225135),(417,1035947225669755014),(419,569517102945257209550647640198),(421,1117024664621293736),(422,76171218804135863852040361),(423,1139544858761240749),(424,8006855299227750350983),(429,8892375592454631850127),(434,12175328513094859710474),(440,1630361895557636173),(443,13318999609771288756258),(445,128452353245149422426865676),(454,12617973809),(469,888879638002563292213115723846),(486,2028466291749516060052333485178886),(490,7261949424459086822298826480214086),(492,132502963167313),(495,12470404365078758055954),(496,14161617042),(500,38690090862208709258838066),(503,127243722573444371188432916),(504,1135037413930541228),(505,136355885244595),(507,9335137998015148269772),(514,1135020363916157006),(520,1117027413601517748),(521,38689205292383034577305622),(527,76171514159224220397535412),(538,316950432973853928304224698428),(539,125359158403281),(540,8634053625276578316439),(541,16644776150),(542,819754099772031030),(543,118205889552480),(548,113809252540462),(556,76472970630178407433207976),(562,2064605),(563,3023201),(566,1585329197751697487),(577,139104597213372),(580,1917155),(581,15705358563),(582,1859799),(583,136355079839911),(595,511844169738786524128597992762862807474246),(602,128106460790951),(611,2454431560583041301546289728946210),(612,13208413748962376736809),(616,13282196222757367775272),(617,13282196226605859799080),(621,1121528814205788361),(623,626470506403817814426964590767),(624,1080992019110232232),(625,1117020816129196200),(626,14362288217),(628,567652471836961082712777659827956138860626),(639,71032804635589902595661994),(651,14610325769466728251436),(652,13429788191944845393964),(653,13429788193594314162220),(661,1080994218401956012),(662,109413622153383),(663,1135039063399170220),(693,2535600817311215543840439949131810),(696,13724936103172250435636),(701,138555110105300),(702,138555110105268),(703,136355885252788),(704,138554908508340),(722,846779546028163211),(723,37782916796574629567627293),(741,3416427),(744,233105055793214),(751,8053850166),(752,1058448728581857422),(753,14499438098204019736582),(754,2974007),(755,14647012050793696149510),(756,14315123789751604543522),(757,1135033558055690342),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,963836846482595895),(762,16710811702),(763,103366375375017),(764,12654745688531666354198),(765,3547451),(766,130307833077937),(767,14499591230488700059682),(768,1085497266394464432),(770,3350799),(771,279798327856941718981478326286),(773,3481873),(774,3514641),(775,3547409),(776,227056936566834),(777,227061164572770),(779,3514649),(780,3547417),(782,3416349),(783,3547421),(784,14647165183078376472610),(785,14794739135668052885538),(786,1801474489457229870),(787,129661131472797063147208712),(788,126034796753829742013726740),(789,229255959691314),(790,15827882929327721644120),(791,1135020364117319761),(792,1666385743700254775),(793,2028384577127457100133599765872650),(795,139100771164253),(796,3350827),(797,129207784038539),(800,166584602312766),(802,3547439),(804,833266548055834670),(807,3039595),(809,2040035),(812,3547447),(815,1859767),(816,931003754997875986706373214264),(820,13023977843318680387640),(821,237503102304318),(822,3187043),(823,1035908187906162790),(824,3187015),(825,2028448957264014187361744988487686),(826,3318099),(827,14942313105852063088706),(828,15052993570294320398402),(829,1080944184179867760),(830,139104597278907),(831,1085492868750647503),(832,13023977838920902246448),(833,80273610948636),(834,1116972981198831736),(835,11437733460926311882774),(836,262473514573395310948597170186),(837,1053922586415644778),(838,2535581007247460636867287574519822),(841,3481935),(842,3514703),(843,136345884762167),(844,34155733486843123370377230),(845,1585384724699553872),(846,563003285842886718),(847,3383639),(849,316941969976585272188461572118),(851,3514711),(854,14020088508102268911676),(855,2842935),(858,3514715),(860,1022601344229719503248131031127),(865,38689205292379186219532358),(866,109412615340170),(868,100949254004974105169363023),(871,38689094494810157191938090),(872,14429921343),(873,2941263),(874,1085497268072218825),(879,13318999627365622546498),(880,14056995498251604688984),(882,2973999),(884,264948790558054204299589271594),(888,38689205310399632647053338),(889,2271899778577775247328590166507564),(891,41875712501564385193265018609784651918),(893,3121521),(895,3481969),(896,1116992769656299574),(898,8633913992245169840270),(899,3039535),(900,1044962122311188519),(906,94905288935628472513347613),(909,37783396384898398495891481),(910,1026919683100868776),(913,1085489020191482032),(914,1053937981860438171),(916,209465555796030),(917,8633918497494601515146),(922,37783101309060161110409278),(923,316950433158366405036788400176),(924,38690238436163497690366014),(925,230906032537662),(926,134702792351920),(927,38689426666823268199686206),(928,316949224343168704206558650393),(932,1053956675907190982),(950,80273610948632),(966,9298244509316563935374),(982,1080963977804906559),(984,819735405792378934),(986,113810661916807),(988,927821796849270862),(990,963869287847886934),(992,13577366650333239574576),(994,3449191),(997,190773858123838),(999,262474119589653374185372729350),(1001,1053937981860438159),(1003,810743601982406702),(1005,1135006073687965820),(1108,95665095704625),(1109,12322934001327489499206),(1110,196819561537603),(1111,196819561537571),(1112,9335119983616638746824),(1113,113813011112078),(1114,3383655),(1115,2548015),(1116,2941231),(1117,1117019159009239136),(1118,136354877718617),(1119,136355548889177),(1120,3449209),(1121,3088753),(1122,316949224343254281395974570032),(1123,1040449725315760270),(1124,13577312604388730871887),(1125,316949224343182218854402818104),(1126,316949223900460361084568010777),(1127,316949224343182218854134317112),(1128,13872496542763753201752),(1129,227057741840446),(1130,38690090862203211029659704),(1131,4722803383716721328190),(1132,4722803383716452892734),(1133,316949223900487379383126261798),(1134,113256207884316),(1135,1080990361252012113),(1136,3481959),(1137,38689574294822350798438438),(1138,36574286196931022201487422),(1139,15200693644017212915768),(1140,134702725243050),(1141,63145956582544444792112992099567894616),(1142,1058448728514674830),(1143,91277699689437103546294314),(1144,131948912320605),(1145,235304079048766),(1146,113813010046991),(1147,12987016787982040104977),(1148,139104060407995),(1149,14020376746725965987948),(1150,7969961829222340280455),(1151,91277847263391892245962766),(1152,1711436585998450748),(1153,18136064257745605194104854),(1154,118209782169742),(1155,11811659833),(1156,1085495067371176111),(1157,3023207),(1158,316949224232551299505336025136),(1159,96768768655499),(1160,139104596893867),(1161,1139543212648366288),(1162,1121528814205984944),(1163,1139543212648317130),(1164,316950433453469274220673040444),(1165,963850593868234838),(1166,4612172460517686206493),(1167,3514721),(1168,2744623),(1169,3449143),(1170,3383643),(1171,2892123),(1172,2842939),(1173,3416379),(1174,80273610948698),(1175,3121499),(1176,1134987379708313724),(1177,80273610948704),(1178,837749804301860922),(1179,8744810635517526139046),(1180,963870387493060671),(1181,114363102478511),(1182,3481903),(1183,657604169670852686),(1184,78621524475950),(1185,74962293209726508034818248),(1186,128656552321179),(1187,3383607),(1188,16980418780),(1189,3449175),(1190,100949106390483070995275783),(1191,12483518599),(1192,38689094494803559316766734),(1193,12654745684133082873870),(1194,26599578134329822517215302),(1195,11437260581316103290902),(1196,2892119),(1197,3416445),(1198,7896057741189812011054),(1199,153521189446297461233054695446),(1200,1135006074023149614),(1201,113811266068650),(1202,14315123807345938333762),(1203,16980418748),(1204,824254950485975182),(1205,102816686686381),(1206,139100771729562),(1207,139100771664026),(1208,102814740168794),(1209,1058448728581857446),(1210,102816082477195),(1211,113643749955257344492765209),(1212,1062978718233223343),(1213,113811198787734),(1214,132503769120943),(1215,2580791),(1216,36574286124867379909812249),(1217,309519165923789313520106438673),(1218,11584834534455804092442),(1219,12987084341976316436560),(1220,3383631),(1221,2892111),(1222,255044967790932804962105827342),(1223,3416411),(1224,2842967),(1225,3394610785512998879258),(1226,9187528005075795230806),(1227,16913465473),(1228,16644964481),(1229,136351656714294),(1230,1544791853705510950),(1231,257522661479598424338324570134),(1233,126450683011155),(1234,13208413754460270542886),(1235,128649773473888),(1236,136354877939814),(1237,102816149790859),(1238,74962293209726508034556072),(1239,100617059377294),(1240,102816619602090),(1241,132505715417264),(1242,2064477),(1243,16107872465),(1244,13872528072909483868216),(1245,1058448728716075162),(1246,3383659),(1247,153522700935622380045549748238),(1248,127007553347719),(1249,136351858475181),(1250,846761398783893555),(1251,111225898279992692725637137),(1252,3449203),(1253,3039547),(1254,136351656443961),(1255,8634008580482332213386),(1256,8634044614224938877063),(1257,2292179712603247737977171568050193),(1258,1062977067220336736),(1259,3383667),(1260,132506721845357),(1261,76171219020309195453202601),(1262,14020102025499160313916),(1263,131953543487662),(1264,102264648876167),(1265,139102985822269),(1266,3481963),(1267,1035927975893524519),(1268,1914089222441615402),(1269,1418692713071067178),(1270,968387732895285383),(1271,2170465435547780508135207559380998),(1272,15200693644016407478328),(1273,56826413437437136883367999),(1274,113813011087535),(1275,139104060407989),(1276,1135037413930377388),(1277,76171219020335036056862892),(1278,102816753819802),(1279,103366375415984),(1280,113808983547975),(1281,103915594293390),(1282,113643749955255696299327544),(1283,14351864145614343323654),(1284,8053899350),(1285,68725919686715),(1286,69521130766660912129622150),(1287,3122240455364105195389349438561857214248787978),(1288,2028404384168011861222355525255174),(1289,2028466290842674116885172300431366),(1290,13872528070708245995576),(1291,1053943479552794762),(1292,2941243),(1293,936862532081139847),(1294,1666400589724663858),(1295,11584834534455804092458),(1296,18740564079058214757646358),(1297,8486466158039661658246),(1298,1914088672417366058),(1299,8633913992245169733770),(1300,15200693639618629337136),(1301,1666395639304904759),(1302,11437260581316170539030),(1303,102815948423322),(1304,1135039609732268201),(1305,9150422825756194070571),(1306,1121498023719174207),(1307,96218677321870),(1308,13872496542762679066649),(1309,13208332681418425950255),(1310,10335928343),(1311,1884387),(1312,117653516017691),(1313,114852675792886373586575389),(1314,129207784136843),(1315,1139543212648317098),(1316,139100771729578),(1317,247615513981987629636415406086),(1318,896313094615187591),(1319,16443482316),(1320,139104060276924),(1321,4612231005665252327480),(1322,4722803383716721393726),(1323,38689094629935189986885658),(1324,38689574245281106435366974),(1325,4612122917624525439038),(1326,84629271881429188815798289),(1327,1715928639545819174),(1328,132506990739625),(1329,114852675792881974466011165),(1330,13356005721448725102666),(1331,316941969902780279295553617942),(1332,299615645461932319830211756057),(1333,114363102093451),(1334,38689205310399632647012378),(1335,35062464754051641753878602),(1336,106390195037559124554121241),(1337,1035925232752582790),(1338,228707009282110),(1339,38690238350587407786033181),(1340,118209177911342),(1341,309519165923820841466545766479),(1342,15200693646216236204092),(1343,38689205287875585988026393),(1344,38689094494810157191938074),(1345,38689094494809606832078874),(1346,38689094494807957900247062),(1347,316949223531480426020239458329),(1348,114363102478471),(1349,846779546498138282),(1350,2170475350252355925755882562535503),(1351,132503769120937),(1352,15975159621249294188566),(1353,8486466158589753508040),(1354,29319808793404828972982298),(1355,13208413754460270772294),(1356,29319845722928921511976982),(1357,4969507303327817624782860611878960),(1358,68915708518061078327165096),(1359,129758143275051),(1360,8671005660219488985293),(1361,1121498023719174190),(1362,36574286156395327020269648),(1363,264948488252807814149484716046),(1364,96217066496016),(1365,1062978719843991756),(1366,886437612163795121346842247214),(1367,12349472829),(1368,132506990280809),(1369,579425459516329135913662243016),(1370,2535600816102142132265419658395682),(1371,851278747542053002),(1372,1121528814205984976),(1373,1117010361103884343),(1374,2596428236361126785952045410631750),(1375,114852675792873177769017395),(1376,129207784521837),(1377,12617908281),(1378,12618009843415447429145),(1379,792729753094414482),(1380,188574029594706),(1381,255044061096568095640633597966),(1382,9335137998015013961932),(1383,2271899778577775247328590166507581),(1384,2974039),(1385,2974031),(1386,1135002771730112558),(1387,2535581007851665260734022372622370),(1388,1010190205586466055113014829122),(1389,15385161086953331720252),(1390,1085496718383251629),(1391,139104060317884),(1392,1139547061006074068),(1393,4828247463051697865716831886419456869456289802),(1394,1062978719844114637),(1395,13466573562360965169186),(1396,14020088512500718198876),(1397,93696067932079866765565974),(1398,114852675792881974936043603),(1399,132506990485680),(1400,139100771778736),(1401,316950433269001833483308859421),(1402,103916064104594),(1403,6899902037117254189202),(1404,842273197286178962),(1405,9298244509318241714379),(1406,12618036867212637823055),(1407,70729097265498520244568235),(1408,129205167038618),(1409,132506721296433),(1410,8892154899028581392526),(1411,37782916796577929243353117),(1412,1085496717980852429),(1413,1139547060938694829),(1414,1139547609687875765),(1415,4722888954308798857278),(1416,316941969976585272188461465626),(1417,9150670557827942441133),(1418,936862535503929483),(1419,100949253964441708053258310),(1420,1058448728715903115),(1421,139104597016685),(1423,1139544862318100653),(1424,102816686669997),(1425,8486479672687237652682),(1426,8670996651920655474888),(1427,104575551798932480008347677),(1428,112443752373287389384835154),(1429,37783396411922746180034585),(1430,1139544861915447469),(1431,106390195001530327535157265),(1432,1666400588180938805),(1433,1058470171206344843),(1434,1139514621251878958),(1435,14832730313),(1436,113643491664796120766554137),(1437,1116992771535577142),(1438,1612398074985767010),(1439,132506990731433),(1440,4169450606599229603919),(1441,106390195037559124554080336),(1442,102816485294234),(1443,8744693553472757694639),(1444,29622150978320222617223190),(1445,84628054112583101765001223),(1446,1139547061341618381),(1447,1067478470241165512),(1448,1080994218402029740),(1449,13023977838920633810992),(1450,316946806048821131826755403793),(1451,1540281106246066198),(1452,1540281106246066246),(1453,8597083558891184521383),(1454,29319808829440772817526810),(1455,3394610784962370650134),(1456,12802319643320634392602),(1457,34156139337734042256015377),(1458,118209245298823),(1459,1666400589724794962),(1460,1139547609687883957),(1461,819708463931842614),(1462,132502896591014),(1463,38689205305894383349112858),(1464,8412548564159745613996),(1465,1058449279075868826),(1466,1085463729074946190),(1467,1040440927142142094),(1468,8486322025257252274310),(1469,1139544860908757171),(1470,5111754074429599883207696302014631),(1471,15532735037343984844888),(1472,114363102445743),(1473,316941969976585272188461531210),(1474,27506309415048039130251290),(1475,842273196279382070),(1476,1058470171071824010),(1477,13023824698389683585038),(1478,819708464468508697),(1479,9335169526511208620205),(1480,109413622014098),(1481,1049465169229701254),(1482,1040428282691272873),(1483,851283146125410358),(1484,103366643761299),(1485,96768767614991),(1486,614091105752709613889171071176),(1487,6715258910908740976686),(1488,240188780772735502629034655766),(1489,96218677100583),(1490,13392615451480048320534),(1491,1630433364417462314),(1492,134702389682322),(1493,842273197621723275),(1494,15975159617400802197518),(1495,109417084343102678267330634),(1496,114912791191752),(1497,98416425255046),(1498,579425458483194356599268393094),(1499,579425458483194356600140841094),(1500,16616688737389691836617105506075492358),(1501,1053956125547159690),(1502,788210208669253766),(1503,118207634554970),(1504,11437260581316170539046),(1505,7600864798369482096774),(1506,1053944573828915243),(1507,131956228104392),(1508,15975159617400802197542),(1509,29922832695026112912244742),(1510,132503702012077),(1511,6936818046562150334610),(1512,91276814245717717129936913),(1513,316950433453554848111150989368),(1514,76171182131347188388020378),(1515,2454461270236994620042337027686434),(1516,117659959222411),(1517,1035927976296177703),(1518,72846267097939447437975686),(1519,16912228445),(1520,6715398522497994842141),(1521,13355929156956256165935),(1522,109416420237795827026190383),(1523,100067235807295),(1524,4787213223945863495938016134922379),(1525,16616688715103144019930474951534026758),(1526,85837127803408787347546131),(1527,1666395640982986802),(1528,129207784546474),(1529,100949106390486919353589774),(1530,12987435631543679909951),(1531,111225898279992691517685777),(1532,106390195055573523063570461),(1533,1085496717980573866),(1534,13577366650333306880080),(1535,12322934001327489499150),(1536,1026919682966675591),(1537,8412526043962652614802),(1538,6863008549519725232191),(1539,8412526040113757700186),(1540,102266795933759),(1541,8412526042313250930856),(1542,36573585126074031524012058),(1543,819708464736944157),(1544,837768498281513018),(1545,100067235856447),(1546,138546586230800),(1547,71333560152741101678542877),(1548,103366643761291),(1549,846779546095444138),(1550,153824246902122092289668271055942927532049),(1551,1139547061005811892),(1552,9298244509318241452204),(1553,842264949606695046),(1554,264948488215860274008162517009),(1555,99517547561103),(1556,103366643826835),(1557,2089328377352394972362384802963519),(1558,1035941725024346255),(1559,1058448729185902765),(1560,102816753819818),(1561,1053944579802652841),(1562,9334894774494990540970),(1563,264948488215860274008162443278),(1564,9298280541963685331113),(1565,842269349196808334),(1566,579418204928276623191064436750),(1567,1080977166776803345),(1568,36574286124867380446748728),(1569,85221144526906),(1570,34156139337730742043402257),(1571,29319808829438024038457370),(1572,136345952133148),(1573,136345952141401),(1574,14832836812),(1576,299615645461932319828600889361),(1577,9150666050926021115950),(1578,102260823253050),(1579,819708464737247286),(1580,37783211944483109133058077),(1581,15237433987234829778958),(1582,1139543212648366256),(1583,8486335539904828006570),(1584,100067235586064),(1585,968373986718441606),(1586,25577393810342749760629556947743772732714110763015),(1587,100949253964441708053258254),(1588,15772459214),(1589,9335151511563211866284),(1590,68915671597550781978534031),(1591,8670987641421523443850),(1592,1058470170803527855),(1593,1053969871657287846),(1594,299615645646399760565159534609),(1595,1040428282691043463),(1596,96768768532615),(1597,14832795857),(1598,38689574240771459292577806),(1599,117112015798472),(1600,70729023428980979902275750),(1601,111225898316026438285582384),(1602,96768768688143),(1603,70729060363004822636822699),(1604,1139547607473193129),(1605,1139543209426747561),(1606,1139544862318485692),(1607,104576031423286146071388186),(1608,13355929156955920621615),(1609,12359597778953730048014),(1610,16617053857904990317674203731435069449),(1611,95663484747822),(1612,5973205051),(1613,1116992769119412278),(1614,16643727447),(1615,16644751449),(1616,9298212923638247186507),(1617,963883576465236046),(1618,128649974718551),(1619,139100570378413),(1620,128104850071694),(1621,7932888164652555518086),(1622,1053956125748215946),(1623,4198949065106680199868584605442074),(1624,124829265653040831970082903),(1625,6899906538517656977555),(1626,316943783475977141976411267094),(1627,103371643502711450154688534),(1628,6936818041062713122950),(1629,1080994218401956011),(1630,100949106403997718168330257),(1631,1859751),(1632,1116995524140335277),(1633,103370020585549730922618902),(1634,117659421630523),(1635,3579078225698727878685),(1636,532376786146502467953674535046),(1637,100948516031621766676881415),(1638,76170222328625628269117499),(1639,38689205305894383684902941),(1640,10334953487)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2514689,get4 s2514689 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2514689 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa9c2ae83d70fcd 0x1fbc24387e509de 0x14742c587f10b1a 0xb8c2828b070fee) (w 0x1aec4eb89bd006a 0x173c2e68c990902 0x12fc2c382ae854f 0x1e3c3f482a70a92)) (q (w 0xabe17180350042 0xe1e24785411701 0x2f741c384f91841 0x5242c3858d135a) (w 0x2c144d781ff05be 0xe1e100816702d2 0x150624d849d0a91 0x302c17882db070d))) (q (q (w 0x26bc582854116e2 0xd41528115055e 0x1e5c5838850822b 0x120435d89890722) (w 0xabe64c85cf0b9a 0x250443c831712a9 0x4f405883cb055e 0x3264171850306a6)) (q (w 0x1e403f808500d2 0xabe01a865f0b16 0x33341578b7d1841 0x161c0fd89ad0a0a) (w 0x9642c682830b16 0x47408f82db04a2 0x173c0a2829905e2 0x150408a8021006a)))) (q (q (q (w 0x15245778b5a855f 0xd40ea81df03fa 0xe1e2a082af1816 0x2422371c58b1625) (w 0xc5c44d490989c6 0xc5c3cb495590a2 0x10244aa891d0f42 0x173424086bb0d3e)) (q (w 0x21e248ecc990b9e 0xf2c48e89411596 0xc0c09580bd0162 0x24dc0b482731212) (w 0x141426f8521199a 0x47c368829d0dc6 0x302c1c382f1023a 0xb8c15285cf055e))) (q (q (w 0x1a401080351932 0x1e403f80850a82 0x161c19f40bd822a 0xbc416f84df0b16) (w 0x2f40a0813f0536 0x45401a82a5010a 0x12fc55240bd8a82 0x1fd4153854903a2)) (q (w 0x8464c85cf0b0e 0xb8c05e80350f1e 0x8617180bd0fd2 0x2f60b4815f1359) (w 0x2bca08ac9f909c5 0xd20e8c5cf0b9a 0x32b419942a78b0e 0x1d8a19fcbbb055f))))) (q (q (q (q (w 0x17342408bf5187e 0x267457e43878b9e 0x15c56344df862e 0x24262e7899e8dc7) (w 0x23a48ec58b0069 0x344096495597d6 0x252c3e284a6933b 0xc5c1c986911182)) (q (w 0x250443f88550766 0xb8c2e788bb0eb2 0x462253c0691932 0xde43cb808f01ca) (w 0xd4c28c829517fe 0x13ec22686f50cb6 0x73c2e185f10bfe 0x157c125817d0a0a))) (q (q (w 0x167429c853f092e 0x173426088d1115e 0x16ac27382e11932 0x263443045c38782) (w 0x170e64c85c3109e 0x1d5418b83af0725 0x1bfc46085c30ea6 0x183c30f8989116a)) (q (w 0x1b1c35d86c10d7e 0x32642e784a7070e 0x170e03482a70042 0x1e844cfccc710d5) (w 0x170c4d0c85b10f2 0x225c4c6887c8b87 0x27e63b1884d10be 0xa0c12882df0b86)))) (q (q (q (w 0x8464c8085023e 0x197c1008069123a 0x70416280350b1a 0xa940fe82f103aa) (w 0x26343b245c3921e 0x2304502884f10c2 0x173425383870d7e 0x1a415380211932)) (q (w 0xa1404289f91342 0x804034858d0b86 0x247401080351932 0x24762e68cb48b87) (w 0x263644d84c1114d 0x173c4268bf310bd 0x236e2e688da93f3 0x163442a8b5910c9))) (q (q (w 0xc3c25686d70d4e 0x1d641d988431702 0xa9c64c88bb10f2 0xd42e18169029a) (w 0x11543ab4a058752 0x1b5c48f847d1597 0x13045c0830f095a 0xf043b287530e8a)) (q (w 0x173450288df075e 0xa9c0108c990b9e 0xd42e18169029a 0x331c4374a058752) (w 0x1e9443e858d10be 0xd40108a0515e7 0x32bc1a98a0c940b 0x217c4378455152a)))))) (q (q (q (q (q (w 0x2144bd80f50b1a 0x217a506c0d10b9a 0x326422a858d1856 0x21bc01a8169112e) (w 0x59c5068b05909a 0x1e9401a85c302d2 0x2836502802110fa 0xcca582cb0510f9)) (q (w 0x15c1d388b3120a 0x2c140ff8b0780b6 0x1e94506867b00f2 0x170c0b481670042) (w 0x21c2506ca05006a 0x20bc433887304c2 0x17342408a950f7e 0x264c4324b058b9e))) (q (q (w 0x1e6a58ec8551627 0x2c1435d87990d72 0x2b844da8b1d0902 0x2d1c180830308c6) (w 0x173418783970666 0xa9c64c82a50b9e 0xd4c07a8a0d140a 0x344090858d1446)) (q (w 0x2140ff8b070256 0xd42e1816702d2 0x1e74657879a8667 0x24021cbc5cd0f32) (w 0x21944408447125e 0xb141cb8b0510fe 0x2dc457082f1136a 0x6bc27c8463060a)))) (q (q (q (w 0x2eec1be89b70792 0x288c1a983331702 0x34409080f50b1a 0x2140ff8b070256) (w 0xa9c0108c990b9e 0xd42e1816902ce 0x19e2199ca0d140a 0x189c0208409079e)) (q (w 0xeac06f86950d4e 0x236c25689090dae 0x1df44218855062e 0x1f0c418887510f2) (w 0x173c2e6887f1176 0x268a020c0971932 0x22d434f8409134a 0x173c2e684810d76))) (q (q (w 0x173c1658278872f 0x331c42043ab9932 0x32641cb899f062e 0x213c57e8870872f) (w 0x1aec34f83971132 0xccc2c680410902 0x53401a8169141a 0x173464c82a70b86)) (q (w 0x14621cbca050b9e 0x1bd4243839106ae 0x15ac5e585f100da 0x14fc29c8291039e) (w 0x29a4189894d0956 0x2ce446884c1134a 0x216c41f88610eaa 0x1eec41688570ef2))))) (q (q (q (q (w 0x22d437f88c1072e 0x1aec36086bf1312 0x25c2c680410902 0xa9c64c85cf0b9a) (w 0xd42e18169029a 0x1061998a0d140a 0x17b433c83790221 0x125c48d803b0ac6)) (q (w 0x163441f8313129a 0x191c32d8211052a 0x92c09b85f10bfe 0x14e42ce81cf02fa) (w 0x269445688af0a7e 0x262445a86ff1182 0x1b0435f84970c3e 0x120455286c70d76))) (q (q (w 0x326417185cf0b9a 0xd40b3814d05c2 0x163442a41118982 0x5a42c6885a8423) (w 0x218214ac0350b86 0x84414a81110b1a 0x281401a85c3054e 0x4460208333141a)) (q (w 0x21fc108ccc710e1 0x17b4061840a852b 0x1ee409b854f0076 0x73c0be824b0eee) (w 0x22bc18b831d092e 0x14fc29c859d115a 0x13044d288d10956 0x22d434f85cf0b9a)))) (q (q (q (w 0x230436086ff0d76 0x1734240899f0d7e 0x59c0a68c990b9e 0x21921abc03502d2) (w 0x22ec43c884309be 0x3264088829506ae 0x170c1538169029a 0xccc5068a05006a)) (q (w 0x16343cc40418082 0x1aec45a89a5062e 0x1e843cb879d0902 0x283419980410f4e) (w 0x32642e785cd140a 0x170c0b4814d054e 0x22c08c4041806a 0x158c33c408b81e6))) (q (q (w 0xd42c58c528223 0xb8c15380410042 0xcce03685ec82d3 0x121c2848ad91559) (w 0x1fbc3f087eb0fe6 0x13ec02d81ba86af 0xd5c3f881bb89fa 0x14fc28281cf0be2)) (q (w 0x130446885630a72 0x197c2c687ef0fca 0x22d437f88c10b16 0x23dc35d86c10d7e) (w 0x1d2c0bb82910782 0xb7459a87e90ede 0x32642e785cd05e2 0x843f982a5006a))))))) (q (q (q (q (q (q (w 0x1043fa87eb0f56 0x5a414282e3054e 0xb8c010804104da 0x10603880928043) (w 0xa0a0b4c2e90b89 0x163466241cf8466 0x11545884233806a 0x2ef2171c0ff054f)) (q (w 0x25ea174c0d101aa 0x214535805b12d2 0xb8c3ab43579276 0x32642e785cd0e8a) (w 0xebc3a9893b06a6 0xb8e1d482330782 0xde63ac83b31085 0xea4119803506ae))) (q (q (w 0xf5c5c2435785c6 0x25ec07a8865072f 0x24ec174830f06a6 0x129c42a83791702) (w 0xea41198c9910f2 0x16342c3858b05c6 0xa0a171c357006a 0x1a7c5ab423f847e)) (q (w 0x31ec2e343578d76 0x2dfc37e44a7936e 0x177c440853f0ac2 0xb8464c85cd1176) (w 0x162c1718021040a 0x1e8226fc0350b0e 0xd42c584c10756 0x218410887a68757)))) (q (q (q (w 0x1bfc29f898d0756 0x129c26f84810d82 0x81464c85cf0b9a 0x162c17185310042) (w 0x84601a858d0b0e 0xb2c56b856703a1 0x22643d384c50986 0x26341d587d51076)) (q (w 0x14fc29e85050b8a 0x173424086c10dfe 0x841028c990b9e 0xd42c3858b05c6) (w 0x129e35c88648757 0x129c421831707a9 0x1a7c45a88c10b2e 0x171c37c86fd089a))) (q (q (w 0x21e442a84df0a7e 0x8441d588bb0bbe 0x32642e785cd05da 0x162c171820505c2) (w 0x8401a858d0b0e 0x13f45f8852e8423 0xeae121821085c3 0x441eac0131779)) (q (w 0x129e10982171802 0x223c26fc29118a1 0x220c43b877f0eba 0x1a1426f876c8a5f) (w 0x129c55489330cde 0x14bc60080110026 0x173c10982170422 0x161c2c582330042))))) (q (q (q (q (w 0x2312108c3ab006a 0x841028c990b9a 0x35414142e385c6 0xb8c4d043ab82ce) (w 0x162c108855f0b1a 0xa543d34211806a 0x16342c3821110c2 0x4c3424211806a)) (q (w 0xa56447800d0022 0x2152171c50716c5 0x218a297c86516ae 0xd74279454f8ac2) (w 0x170e1d8891c8ad7 0xa9e2e785cd054d 0x8cc108821b15e5 0x306a010c0350042))) (q (q (w 0x10c46204035836a 0x17341d888cc8423 0xb4460542338b9e 0xe6427d462785a6) (w 0x29c15f46478a96 0x26c439282be814f 0x23e232dc2d1028a 0x87c2fb46b98a3a)) (q (w 0x1bd621885a68bef 0x155a456c5290b91 0x104458f48af87ae 0x117462048c58a52) (w 0x297c2da48cd8862 0x236e2e68507090e 0x224e44785611125 0x4c34285611261)))) (q (q (q (w 0x224e449800d0022 0x4c2484c06503c1 0x126400680110026 0x25a6118871c925f) (w 0x22924cfc2131641 0x115c43849a18ac2 0x7d417849a58f4e 0x18ca502c2d11362)) (q (w 0x29341d34a0d8392 0x85c1784a4d8106 0x13042cc4a5f8542 0x2ab65ca8a3e954b) (w 0x19e42b4c5690be1 0x11402f811695b3 0x173c2e68b2e80bf 0x8840b28282822f))) (q (q (w 0x1ab437d87c095c3 0xfa62e683e88df7 0x29c2579c3dd140d 0x171a538c5cf0b9a) (w 0x14ea1f9c3f3015a 0x173426084ab03ce 0x2c162138b5683cf 0x15fa583cc311515)) (q (w 0x2c466358c1f16a2 0x2c7621883c1119d 0x2c7e63582571621 0x173e2e785cd1639) (w 0x236a58ec2370579 0x307a46dc5610982 0x13f2597cb1103ba 0x2a3259ac2e103ba)))))) (q (q (q (q (q (w 0x4546104a8d87ae 0x174c3948900822b 0x2ce610b8b948e53 0xb5c15f4b51836a) (w 0x44009876c96b7 0x2dc63bf800d0efe 0x4c008800d0d15 0x340964b7d910e)) (q (w 0x343dc4b7f8026 0x2fd642380130022 0x15242a68527078d 0x21240ab87fc9857) (w 0xd745c5847a9863 0x843ef4b8b80e6 0x121c5464c4f803a 0x16a462685c6951b))) (q (q (w 0xbc42e285270a86 0x32443278558989b 0x7aa327c22b090e 0x55c383c5590e0e) (w 0x10f4337822b090e 0x68c01085870b06 0x291c5be82bd126a 0x4400687d7025a)) (q (w 0x15d4497871d0026 0x25f4626855f093e 0xbc410e8205151e 0x9c4203855c989b) (w 0x248c4e48c7b895e 0xaa4332866311c2 0x2db43eb81a302ae 0x19bc5238b7d090e)))) (q (q (q (w 0x24bc162812b025a 0xb74608822b0042 0x150264cc2db05aa 0xb6c0068caf85da) (w 0x4265acc4d05ba 0x1ef42c18c99195e 0xb6c2c3843d0b0a 0x32be65a8c4d05ba)) (q (w 0xc2418584631291 0xb7465780130617 0x2ed2657cc4d05b6 0xdc0cb8175010a) (w 0x3c0058c5d1856 0x15242df85a91366 0x137416a85870b06 0xde657821f189a))) (q (q (w 0xe9a0bac5bf14c1 0x20409081979722 0x288a5dac1390212 0x2ed65da800900f6) (w 0x1641cc84390241 0x161c2c28bb506da 0x15242df85830b52 0x317416a854d0786)) (q (w 0x87c62684dd006e 0x26cc6154037995e 0x11545c544398b52 0x206c40c874f102a) (w 0x2e2e06788230f26 0x2ed6421835d10c9 0x30ae01082e50ff1 0x313401b81750871))))) (q (q (q (q (w 0xde65784dd043e 0x304464881571749 0x121c15e8aa3146a 0x4b464c80c916da) (w 0x2dc43de812b0cde 0x4c0068b7d087a 0x147429480110e3a 0xa7c142849d0a0a)) (q (w 0x161401b82a1053a 0x5a42a441758b06 0xdc2d185a102ea 0x32442f28268806f) (w 0x8ac172848702ae 0xdcc1f386de82d3 0x156419c817f09a6 0x12ac25784f30aba))) (q (q (w 0x121c0d1816903d6 0x19544f288e1127a 0x8ac13486510306 0x17120bac2e502ae) (w 0x2141e3443985aa 0x5340cc81fc8bcb 0x3242118ba08dbf 0x70e0e18908946b)) (q (w 0x24b2484c5db11ad 0x2a8e341893308aa 0x44009800d1265 0x2e860108bc096db) (w 0x2401281c103fd 0x1ff25e0c173174b 0x52626c80b18ce 0x21dc5b64c678022)))) (q (q (q (w 0x1a46491869096db 0x44009800d0cdd 0x22dc5d04c999106 0x21e40d1815703d6) (w 0x30ac401881b10f6 0x7bc4908390916f 0x2f265e4866a9243 0x32be40781571131)) (q (w 0x1d3c40a83b11715 0x842ea85d09717 0x174c2eb85de996b 0x7ac01f8bb8998b) (w 0x845404bb983e2 0x331e0cc81ea9503 0x8404c822904e1 0x3336353852e8133))) (q (q (w 0x28aa669c0730eb1 0x19fc4894a2b87ae 0x12c5f4457b8af6 0xecc39b404b80a6) (w 0x2d842234be98baa 0x335611587fe96c3 0x16d266bc54f0b31 0x15844724cd98ac2)) (q (w 0x33760ef8c1a99b7 0x146266fc14d1741 0x14fc29d83b50396 0xed61ae88528397) (w 0x246a28cc4551211 0x2794277453b82d6 0x338e229847e99c3 0x2e82672c07d03fd)))))))) (q (q (q (q (q (q (q (w 0x11743cc4ce7850a 0x33ae16286ad19d3 0x145a535ca6b1235 0x76461045178c42) (w 0x338465a4ced922a 0x8543de4cb58a0e 0x12fc4ec4cef8432 0x33c632c8ba093b3)) (q (w 0x33ce1a983a91275 0x13ae2dc84eb088d 0x338a67ac14d03f9 0x235a671c5d50782) (w 0x33c42a83c108ba 0x33e63cc8cf78baa 0x33e267dca411501 0x86c42f87550042))) (q (q (w 0x2d1c2a54cf9902e 0xea41d8885f107e 0x175c22e88d719ee 0x33c42a87550f32) (w 0x2d1e67c88170042 0x33e6128824f12f9 0x2e4a67ec4d918b9 0x844694cff804a)) (q (w 0x340e22a8b269a03 0x2e82682c3e70ae1 0x4045414cf599ea 0x341e1e0853c8203) (w 0x29044c2c0211309 0x342e1158a809a13 0x33c623e8cf10d8d 0x214a686cc9f14a9)))) (q (q (q (w 0xb242f445198a32 0x22cc5e383a29a1f 0x218428c8798978f 0x1d5442a83c1019e) (w 0x113401089089a23 0x217c3aa83c1019e 0x846884d1390aa 0x344640b821b10be)) (q (w 0x34560ca8c5d1865 0xb6c17882570b8d 0x199c22a862c9a2f 0x1e6464f8d0910a6) (w 0x176c0678817058a 0x18b63ff886110aa 0x345442f83c10a31 0xbc43aa87990546))) (q (q (w 0x33c42a8d170c5a 0x2d1c43188170042 0x2a9228ccd1110c2 0x534678462d8bb2) (w 0x205c62e8549126e 0x23042ce84bf1a26 0x2aec64f847d0d7e 0x205c06788550bb6)) (q (w 0x21845a388630ffe 0x146628c844d1a22 0x84c3de82db16d1 0xf0446b4aa5842e) (w 0x8422a88d696d3 0x216c0ad827099e3 0x6642f78b95018a 0x261415480fb01ee))))) (q (q (q (q (w 0x10ac22d86790456 0x235c4958923085e 0x20b453a873b11b2 0xf0401087bb10ae) (w 0x1ef43cc87790eaa 0x177416282db05ba 0x252684c03710be 0x116c08782c7183a)) (q (w 0x384305842f0856 0x174446c88d719f6 0x1eec42b882d150a 0xf043cc85dd0042) (w 0x714115803710be 0xa7c3aa87bd0ef2 0x34241788a5f050a 0x2a943ff80cf10aa))) (q (q (w 0x205c5a388630a32 0x17745b48754821f 0x217c01080cf10aa 0x1464087844d006e) (w 0x43e40b8b4710c6 0x12ac257833909a5 0x8a404c8a808a33 0x266010866b0cb2)) (q (w 0x152c4d983890619 0x182e0108a1e8453 0x287e146814f04d1 0x1bca552c4530b6d) (w 0xedc2dc82a90336 0x1c9c495842f0856 0x29d467b8a5511ae 0x215c41684e711a6)))) (q (q (q (w 0x11742eb80cf0042 0x68c36746f390aa 0x1bcc3bc46cf8042 0x1b3c42e87550f32) (w 0x8ac06788550bae 0x1bcc16587988de7 0x43c3f287ff102e 0x8415546f390c6)) (q (w 0x2d1e62e885e8557 0x30762ac8d050ab9 0x19b4682c7130296 0x402336c5e90be2) (w 0x2741ef85ed0342 0x60c2ac855d0ac6 0x40633a802114ea 0x81425f84c1168d))) (q (q (w 0x6400f81f1095a 0x68c52082ac87bf 0xf7c50846758042 0x9c40d0819b0512) (w 0x20b41548a1f04d2 0x55c01087bb10ae 0x1f1433a885d0456 0x26449586450cb2)) (q (w 0x55c53a866b0e76 0x17cc5d040998042 0x52c2b2855887bf 0x1e622f9c6cb026e) (w 0x5542f985ed01ee 0x287c0d0819b07be 0x8ac4c286cf0552 0x19ac49581830cb2)))))) (q (q (q (q (q (w 0x215c416809914ea 0x1ffc40b80210f76 0x33c379810f0fca 0x26642a88610bb6) (w 0x205c11585dd19f5 0xdc42f80cf0ffe 0x26642a86f30132 0x840e6819b03d5)) (q (w 0xf7e5208a82839b 0x2aec5d046758042 0x21842ed866b0cb2 0x19c418f46cb8042) (w 0x72c1d783bb0dde 0x72e2ee84ad0a7e 0x2ee432e80c1052d 0x640e584c50c46))) (q (q (w 0xe34124815703e2 0x9c414286750346 0x1f1437c81cd1742 0x1cec46986450cb2) (w 0xdc42f85dd0cd6 0x55c11586cb0b22 0x843dd8857105a 0x43c3f287ff102e)) (q (w 0x215406786f30b56 0x21520e5c099058a 0x205c3ff80cf0d96 0x8411583de852f) (w 0x15942f8431f8bb6 0x2740a5855b0d9a 0x29d40c185f30202 0x2aec54241018042)))) (q (q (q (w 0x66c2f985ed0202 0x8ac18f81a30342 0x60c14b8155029e 0x20b443085db14ea) (w 0x205c01087bb10ae 0x33c08787e50ffe 0x3412080c1cb10aa 0x6403b42978d9a)) (q (w 0x7c429f83af0782 0x18142f8817d0302 0x19d40d181a1052e 0x73413482710492) (w 0x29d40c187bb10ae 0x1be433586590c8a 0x662ee802111a6 0x1de0108cd507bd))) (q (q (w 0x17bc124809d1459 0x15642ad814b0d9a 0x6840cd866d049a 0x5540a780770346) (w 0x60c32c8cd50032 0x215c4168a750cd6 0x1ffc40b80210f76 0x164404c80cf0b56)) (q (w 0x177408787e50396 0x1bcc080803710be 0x14742a5401990aa 0x2661fa822880ef) (w 0xaa2080c073107d 0x9542e2410f8346 0x5f610c8d148297 0x15720a5c2570295))))) (q (q (q (q (w 0x1154429419b890e 0x72e573851a8343 0x121c53a85cb09e5 0x8a62b081d0839b) (w 0x2002126c3d71439 0x1a7443842978d3a 0xe360d68c20863f 0x213a1efc3d70ab5)) (q (w 0x11f423f84210762 0xc5c471889e8a37 0x181604182008be7 0x197617982f7081d) (w 0x5340f482010039 0x31da0f4c20500d2 0x6d461c466d8106 0x1b2e1e088a48ceb))) (q (q (w 0x2ea2366c3171475 0x76c48a46ef8156 0x20c10146f383be 0x11f421087648f77) (w 0x23745a1451b8a36 0x18bc5a14a1f8f4e 0x146c50f845d114e 0x1d4c1d787628a37)) (q (w 0x98408b4a1f987e 0x175443e4a4188ba 0x2d0e1d8884095cf 0x2d1e23e848108a6) (w 0xf7a5bfc01116fd 0x252c5ab43df8306 0x2c9659284fa9773 0x2c9261fc2fb1001)))) (q (q (q (w 0x55c4a848b19162 0x3c0df8b9892a3 0x55c18b88e2964b 0x33561d788d898ef) (w 0x2262456c2d91159 0x119c46445f38be6 0x2d4c23648c988da 0x114c4374b53875e)) (q (w 0x114c3ab4cfb914a 0x28c1174d058ece 0x8be0a681f28147 0x324e0ab8c9317e5) (w 0x165a684c9891979 0x2b3a688c4970926 0x2b3e2d985b706ea 0x319e006801318cd))) (q (q (w 0x227a689c2530e39 0x1141b24a339466 0x190632081f286cb 0x180a68acbb510f5) (w 0x186c08146038bc6 0x179e05081038bce 0x186e2238a4b0889 0x296a68bccbd1131)) (q (w 0x141c4264d1987ae 0x4c3414d1b9096 0x19ea68ec011001a 0x347e008800d0026) (w 0x3082330c3a90cc1 0x21b2690c54903be 0xac2691c8a108a6 0x272e2e6855d1396))))))) (q (q (q (q (q (q (w 0x644692c1d316fd 0x17ce2f9884e9a4f 0x12fc694c1570669 0x2c4410f871c9a57) (w 0x2312696c2d512ce 0xdc44f4d2f85ba 0x1d82698c8a1113a 0x24ba699c895197a)) (q (w 0xa5269ac2dd05b6 0x31aa69bc2dd05b6 0x229269cc14505b6 0x227269dc5dd0bae) (w 0x26fa69ec8250346 0x1cc3aa49bf8346 0x218c67b87549a7f 0x1e8267bc85f0f32))) (q (q (w 0xf0446c4be397c6 0x350e10e82f09a83 0x2cfa603c013180d 0x222c68f4d458a3a) (w 0x1ddc218884e9a3f 0x301e4348c069a8f 0x1d0a6a4c431104d 0x351c1d887650862)) (q (w 0x29226a5c47d08fe 0x259c4b48d4d96fe 0x319e3ae8c669a9f 0x35463c48431114d) (w 0x1e9a6a4cd490ee5 0x11744284d5388ba 0x114c3174d558f2e 0x35426abc48108fa)))) (q (q (q (w 0x218a6accd4b08a6 0x229a6adc7890846 0x35646ab4d539aa6 0x351c1d788be9aaf) (w 0x34326acc47d08fe 0x260c44f4d0d936a 0x227a6aec7651146 0x1e020acc8a302b2)) (q (w 0x1cc3ab4d5f8846 0x294c14a4d619082 0x2d744204d638fb6 0x21ba6b2c83f0f2e) (w 0x1e6c43987bf04c2 0x21226b3c82f10e2 0x213c3a9884d18a2 0x345c4304c518eee))) (q (q (w 0x346c2dc4d178eca 0x153c2db4d6990a2 0x165a6b5c86310c2 0x1cec46087390a66) (w 0x21bc10582e29adb 0x16ac2298d051a46 0x34be0a28d2e85c7 0x28fc6b7c51d0375)) (q (w 0xbea6b8c58b1a5e 0x226c3e4883508a6 0x312c5a347c990d6 0x352c6ab8d0510e6) (w 0x341417186ca968f 0x2292171c48108fa 0x68c45046cb94a6 0x161c4304d739052))))) (q (q (q (q (w 0x8c432d4d758b1a 0x1d8c60a88d08cb7 0x316a46fc76511be 0x350a62dc6bb0762) (w 0x234c4f84d4385ba 0x322e14d8c8a93e3 0x2cb21a7c34f18d5 0x13044f84b2d85ba)) (q (w 0x14942088b2c9aef 0x315440c4d7985ba 0x35ee26c8c2098ab 0x11e26bec13f043e) (w 0x35fe479891f1ada 0x1d926c0c1dd0441 0x2da64518d5316d2 0x2fba4e3c4c1138d))) (q (q (w 0x2d526c1c89d1342 0x1e7c68e4d858416 0x237c1e08cfa8f3f 0x234c38b8a5511b2) (w 0x34742108cf69a3b 0xb441784cf78b22 0x2c840d88b349b0f 0x15842108c589b13)) (q (w 0x362e44d87a110b6 0x146c4288d090d75 0x2fbc4414d098ece 0x228a6c6c89316fa) (w 0xd32683c7651a0e 0x14140dd434d827e 0x256c17885b3043a 0x29c40e886bd058a)))) (q (q (q (w 0x1e4c413845d0ac2 0x343401087731052 0x78c2c68587193e 0x23726c7c58b147e) (w 0x23646c8c62f08ba 0x192c0514d9394aa 0x275c31185590aae 0x1aec1498291059e)) (q (w 0x15845388c4103a2 0x1e4c413848708ba 0x207441488231042 0x343401087730f66) (w 0x363c2c68587193e 0x217a051c25f0b16 0x1e92311c7850846 0x2172325c7450782))) (q (q (w 0x108c40b4ca5994a 0x35044524d8f8ee6 0x108c3cc4d418ece 0x271c3a14d958ed2) (w 0x22f445f86ff0862 0x161c68e85d116d2 0x29025b4c0a30b16 0x20743d988271a92)) (q (w 0x20942c380211026 0x84414874f0f26 0x1d9c6c288a49b2f 0x28c6cb8b689b0b) (w 0x236422e864a8147 0x15846ae4b6994aa 0x26346c245b78b6e 0x2da46a04d85914a)))))) (q (q (q (q (q (w 0x1e9c53487a096d3 0x354a6a0c7690f4a 0x295446c87170cc2 0x1584466466191a6) (w 0x1dcc41488270f26 0xa746868d978042 0x28e2c680a3050a 0x34363b28073109d)) (q (w 0x358435181010ea9 0xa5444982108203 0x1ec0904d9996e2 0x1edc12388409b37) (w 0x268c18b884b0eee 0x367654c840d0cba 0x21744298c37107d 0x4046ce87550f32))) (q (q (w 0x1aec4eb89250d3e 0xdfc4a2410188fa 0xab601082ac928b 0xaa2158c0210561) (w 0x8431242a98042 0xb9e01082e68c4b 0x23fa38ac0210e29 0x11cc5f948ff8042)) (q (w 0x2c5e2388b1697e7 0x34ba681c4691a05 0x5146bc4d2f806e 0x29e05480a69af3) (w 0x320a521c5d71485 0x11a46714c838bb2 0x271e2ec89c699c7 0x23124d6c5411359)))) (q (q (q (w 0x49431948c5828a 0x28360928a0c8c67 0x2d82659c1051965 0x125428b4b618042) (w 0x254617289508a2f 0xcc20e5c4950395 0x8454143318a82 0x233e2ed88ce9507)) (q (w 0x2d522bdc49f0af5 0x11ac51a4b558bba 0x11a623486a2946b 0x146a239c47318ed) (w 0x219c6b3446b88d6 0x91e01082468a37 0x2a92351c0211459 0x11c46474a2d8bae))) (q (q (w 0x43e010810e954b 0x28125a9c5dd16a5 0x11bc5a44a058532 0x17562ea873688df) (w 0x11ca04cc5410131 0xb94649447385ca 0x11c6238861a8e6f 0x24c2080c9b50201)) (q (w 0x9e6341868504f2 0x16c1d381011b25 0x2dfc1a382790372 0xb1417682d10a82) (w 0xa0413f82c3057e 0x327c2c582a504be 0x46c08f80bf0b0e 0x28c5e680d101aa))))) (q (q (q (q (w 0x26d40ec8d988203 0x9d415d8661135a 0xa6c14c82ef05d6 0x162c08d8101050a) (w 0x4060518587193e 0x7b42cb84a51105 0xa544498b7f0ab2 0x87c11182310332)) (q (w 0xbc415f82c1040a 0x275c3638645179a 0x9d635f88c10d76 0xe421a3cd17109d) (w 0x364423e44a58762 0xec45f9461b8902 0x2adc01282829107 0x4625a4cb89010e))) (q (q (w 0x17a40318c77816a 0x110c18a8a070d12 0xf5c5ac80fd018e 0x22446068207160a) (w 0x229c43987a90fb2 0x16e43b38789107a 0x152433f850507ca 0x62c0cc81ed0a9a)) (q (w 0x5dc14182c3029a 0x25c009823714aa 0xe2c04087c904f2 0x139c31d85411692) (w 0x187c3228a3f03c6 0x1aec492869f0d8e 0x26d423e86bd12b6 0x4e162812100d2)))) (q (q (q (w 0xd1c6c589dd1a11 0x256c6b586bb1312 0xf964da847d0d7a 0xf94040807b04f1) (w 0x4c3e982c3046e 0xb1417682d11ad6 0x162c090806904ea 0x1af44ad8bcd0202)) (q (w 0x161c64f89b508fa 0x1d52009c1e30146 0x7b40398d61181a 0x66415c8283029a) (w 0x29545c483471aca 0x26243638645147e 0x3d44da847d0d76 0xaf424e871c83db))) (q (q (w 0x44a13ac9b109fa 0x145c031809501ca 0x25dc2d982cf0526 0x1e6c12185611202) (w 0x214c603887310e2 0x111c3df87570ef6 0xe9c1d283530752 0xae41418171005a)) (q (w 0x81410f81ed04ea 0x162c51f853105e2 0x187c3078bcd0202 0x256c35d89250d8e) (w 0x11f435f88c10d7a 0x78c2c38c9f136a 0x4c083811d01ea 0x32072c0a309ce))))))))) (q (q (q (q (q (q (q (q (w 0x9e4141854102ca 0xad417682d102e3 0x161c64f80e5058a 0x4140838bcd0202) (w 0x1c72072c0a30026 0xaf410f82231b1a 0x5c20f6cbcd05e2 0x7b416282b505da)) (q (w 0x414072865b037e 0x1aec4eb8013020e 0x162c5e689b508fa 0x78c0518587193e) (w 0xc0c63f40138202 0x40665e886a81cb 0x28c0b8c277057d 0xaf20f6c01305d6))) (q (q (w 0x150413b8c2f16fe 0x1cc553810084f3 0x31042a78c151a66 0x4064da8d65068e) (w 0x404656867f0ded 0x9e452a8d99028e 0x11f41ff86bb1312 0x26d423283e30172)) (q (w 0x3d408e8107020a 0xbbc175857d03da 0x4c142829b0532 0x161c64f843b0b16) (w 0x2672009c58d0146 0x101446840b981aa 0x225a080c84d1092 0x14140f6c53d13f2)))) (q (q (q (w 0x4041c8835309f6 0xbc41a3820503de 0x19144c486ff1182 0x1aec36086bf156e) (w 0x287c30d82830d8e 0x161c64f8081004a 0x2e409080690332 0x162c51f8bd50372)) (q (w 0x406051801303c6 0x141427d83991961 0x1af44ad8d6b0b72 0x2da423e851b0d76) (w 0x8dc15f89b5058a 0x484080812d010e 0x28fc5ea81b90172 0x162c6c281e30146))) (q (q (w 0x4062c38c9f0026 0x9e64518d83112d 0x5663b283c102b1 0x22521a3c3c111bd) (w 0xd1c3e0853f0982 0x88c13c83e382b2 0xbc415f8279840a 0x256c46085b7058a)) (q (w 0x1af435f89d70dfe 0x26d417186bb0d82 0x28c00981011b0a 0x4062c58587193e) (w 0xb1417882790579 0x1bfc4ad88c10b6e 0x1b0435e86bf13ae 0x327c23e8d850d76))))) (q (q (q (q (w 0x26d40838587142e 0x78c00980a30202 0x2b8417842798b16 0xb8415b82b9025a) (w 0x9e42c58a3f1b12 0x40408d8107020a 0x4060f180a30026 0x217c44b82471139)) (q (w 0x1d1c13042798fa2 0x82c6a0875b0eca 0x1b0437f834707c6 0x9866c286bf1182) (w 0x2da413082790f09 0x275c492869f193e 0x29b417b858b0d76 0x3d44da82e30a36))) (q (q (w 0x5c464f8b6904be 0xa7414280a30026 0x36620b8c10105d6 0x5c44da8b69185e) (w 0x327c14c829b050a 0x28c0098101053a 0xbcc5ac882c8027 0x4e2c680128147)) (q (w 0x543428c750cf5 0x7b40f740158eda 0x1b0432289890dfe 0x287c24086c70d76) (w 0x48403480150102 0x6e410f850504fe 0x34b44b48c1f0b16 0x6640e98231046e)))) (q (q (q (w 0xb544b3896f057e 0x40664f82050026 0x7740df8d2d0579 0x5c616a865b183e) (w 0x341c4358c8310dd 0x1b0449286ff088e 0x1d5a0f6c47d0d76 0x23c45b18755072e)) (q (w 0x11543a241ed83da 0xd4c0f642318eae 0xae40178503061e 0x63c2828283002a) (w 0x277c1108c1f030e 0x28fc07a8c9f040a 0xdfc2bc8462802b 0x2dfc0f6c4fb0b8a))) (q (q (w 0x291c10f851d0d72 0x2c2c2c58a3f002a 0x41c082811d02e2 0x259c0f181010236) (w 0x161c0098af105aa 0x4060ec8b7e802b 0x1d543ab8c0d0ec9 0x217c5ae87a482e3)) (q (w 0x11540b8426190de 0x98462287570e8a 0x192c1e08aca82e3 0x98652a88d911e2) (w 0x25a407a852902e2 0x141408082bd0582 0xa6414e8c1f193e 0xb544b380150536)))))) (q (q (q (q (q (w 0x1c746a640158026 0x9e64ef8b2e82e3 0x304213fc0ff16dd 0x301c3de879f199e) (w 0xc041c1894285c7 0x17242e283fb08c6 0x32c45c543478292 0x1aec01088171032)) (q (w 0x1e8a1cbc47d14aa 0x2f9443543e397c6 0x172c1f1c3e308aa 0xe5c62a802114ea) (w 0xb8c1a385050bfa 0xe5e0f182790b16 0xe5a1f2c0d1039d 0x78c13c8d43043e))) (q (q (w 0x5400982f1193e 0x20945b1874e84f3 0xe5c0108260872f 0x35c432f81bb0a0a) (w 0xbc410282791af2 0x327c00a801303c6 0xe5e2608b5484f3 0x2084413874f0416)) (q (w 0x984010858b104a 0x24944eb824687ff 0x315453886bb0d3e 0x1ecc41387731032) (w 0x208c40b88131042 0xf8a123cc9f0042 0x172c1d4854b0a0a 0x295453a88d918aa)))) (q (q (q (w 0x162c64f825f048e 0x327c13c83ff05da 0x35c41ff4279802a 0x2f5a1f1c01303c6) (w 0x71428484cb099a 0x82c6228b550b9e 0x209c3a787731822 0x209440987b3103a)) (q (w 0xffe13080211046 0x152a202c8c51821 0xea4171843b8a52 0xffc202802111b2) (w 0xa6c14c82ef05d6 0x4c1f18279050a 0x27fa009cc9f002a 0x4a00ac2db13be))) (q (q (w 0x74c0df40138b0e 0x21c44e3886e84f3 0x4a171c86b0eae 0x141c43d40138b1a) (w 0x165c55a85b487c7 0xa44460895b08be 0x294c39d8a750e52 0xffe2b080210596)) (q (w 0xea443289b51961 0x1bfc5fb853f1086 0x22ec2cb87170e3e 0x21fc3ac85610b16) (w 0x22a44408855193a 0x101600981e310fa 0x13a2232cac90811 0x2552265c98f0306))))) (q (q (q (q (w 0xa4c06180df00d2 0x14bc1d383a90522 0xc3c18e839f0b36 0x2ed438c86090d42) (w 0x29bc265846506a6 0x1e7443289b507ae 0x215443a87c31062 0x21ec24388810ac2)) (q (w 0x11962c588790efa 0x128e2cb84a30aad 0x264c35888c11392 0x2d62266c3d7088a) (w 0x1a7c4eb88c10946 0x128e1eb87270e5a 0xafc13b8a8f12d1 0x2c042518901058a))) (q (q (w 0x21944da84cd01ea 0x21e4440856110ee 0x32743ac84650b16 0x21ea13bc87f10aa) (w 0x14140e2850f0376 0x117c2cb85b5098e 0x1c5c393829108c2 0xb2c6808a530e52)) (q (w 0x21e413b881b0042 0x78c2b0858b0cbe 0x1df443f88310f3a 0x220442a8c9d0f86) (w 0x2bc213bc4050026 0x322c5b642918536 0x101616a88c50cb6 0x2bf44db8cb11085)))) (q (q (q (w 0x113434f88650906 0x2304468855f0b8e 0x141464186f90dfa 0x327443f82d5183e) (w 0x22a400a887910aa 0x21ea00ac58b10fa 0xb7409b81bb0a16 0xee41df85c50cee)) (q (w 0xa4c641853f0a0a 0x1be42af85650ac6 0x8468088e513e2 0x22a445d80151036) (w 0x21fc418875910fa 0x327443a87c30efa 0x162c43c865f10aa 0x14741a38c1e802b))) (q (q (w 0x4421a3c2d5080a 0x31c58783150bde 0xf5c5ac83630186 0x1f0c41888650a5e) (w 0x252c243885510ea 0x13bc0e683730e76 0x29d424381a30b96 0x206c6b8802110f6)) (q (w 0x162c43c8015068e 0x32743be887f03c6 0x5613b801310aa 0x4040ec8d2d0521) (w 0x307c4b3896f057e 0x161c00a40c785aa 0x446243846e802b 0x1e4a13bc0210f95))))))) (q (q (q (q (q (q (w 0x2c9a148c81908ae 0x269441383d704ee 0x9de3d388a710e2 0x21fc44089b50e51) (w 0x2dc421387bc862b 0xb4414a43479ac6 0xd1c14a436385a6 0x2fca1a3c2850532)) (q (w 0x197441643b98766 0x139445d89f0877f 0x117e0ef82e0880b 0x11863d080ff10d5) (w 0x2342232c21704d9 0x141c64b8c831186 0x1fd43f887ef0ac2 0x81410b89610fe6))) (q (q (w 0x47c141446f8282 0x704159c2b30947 0x57c4d7890f03fa 0x11bc178813f04da) (w 0xa6c12f80150b16 0x119600a846488df 0x57c0fe81b505bd 0xbc409f814104da)) (q (w 0x57c4b944cd8536 0x11bc00a84cc89d3 0xae44bd446588ca 0x7d40d980b90506) (w 0x41c13d82ba8173 0x2c740b3812b1846 0x21405c812b8406 0xa0c15c81208173)))) (q (q (q (w 0x7d40d981f705d2 0x24cc0348aa684f7 0x1fc49687b90d16 0x2c7409580791552) (w 0x2e617780b904f6 0x2e4095c2471035 0x35b205cc25f0042 0x21f443d85d50ac2)) (q (w 0x81405c8d1d1102 0x4ba05ccc9f136a 0x47403f82bb046e 0x91e0d681ff00f2) (w 0xa145b68d99068d 0x4ae010812a84f7 0xba668e84050d95 0xa1413d82470256))) (q (q (w 0x97c05c89ff05e2 0x26d400a826d08ca 0xb9c2f440b9993e 0x357416782cd041e) (w 0x1e9c3b2815916d2 0x1f5444688a71146 0x26d464f80b910fe 0x17aa05cc01504be)) (q (w 0x310460a89a1030a 0x16742b0898c8257 0xf0435f88cf1182 0x4ac6828cfb11ee) (w 0x2e62c580b88257 0x206a0acc1b504e9 0x2094410874f072e 0x327c68e41858042))))) (q (q (q (q (w 0x21f466d8878848f 0x327c0c282471102 0x205c210881a84eb 0x9d20c2c021030a) (w 0x236213ac2f1040a 0x1d9401083c1193a 0x209c43f88611146 0xbc4109815904ea)) (q (w 0x30bc40d4275947e 0xa14010812b16da 0x294c440412b8532 0xa1409582e884f7) (w 0x2e42328275193e 0xc7a095c01504da 0x209c43f88a70042 0xbbc64f80350256))) (q (q (w 0x54136846504ea 0x33da05cc58b0172 0x1e7c44987db03a2 0xb1416882d316da) (w 0x29043c9412b993e 0x204c3d9881b0e9e 0x844148825103a 0x1e741ff881a84eb)) (q (w 0x1f0c440887d0efa 0x9d467b82e99062 0x169a095cc9f0256 0x227c3d38d1d0a0e) (w 0x4ac43f88a71146 0x35fa095c2c5193e 0x347c22e842103a2 0x1e7c3de88930fb6)))) (q (q (q (w 0xb1416882d316da 0x1e4c210822883a3 0x74440b88291036 0xb820e8c2c50042) (w 0xba213ac2d3036a 0x7460e88c9f048e 0x9d40e8827710c1 0x9b42c58a3f0256)) (q (w 0x2e605c8465002a 0x313c16882d30fad 0x17a414988cc8257 0x1fac3d587e90ac2) (w 0xaea0e8c2cd059e 0x7f40ff8273023a 0x26b42a08c0b03b2 0x17dc4be821b0532))) (q (q (w 0x7417381d0848f 0x1dbc3c7856118b2 0x97c12387f70fd2 0x2e464f82470fea) (w 0x365c40d41d1802a 0x198413d42478042 0x9cc2f9886084e7 0x53464f8c2d048e)) (q (w 0x76429081fd03fe 0xa644d685411816 0x313c4be821b050a 0x5405c85f703a2) (w 0x8a43c741d18b16 0x8a600e87f70fd2 0x57c4d782b303f9 0xbb417585410c4e)))))) (q (q (q (q (q (w 0x91c11487f4848f 0xb1405c8015193e 0x4544d6422983a2 0x206c2d38792822b) (w 0xc52123c0211052 0x313c27c8bdd1b26 0x33644404273802a 0x2144698d930e4e)) (q (w 0x54627827303fe 0x354c21a42738a0a 0x9ca13ac87f114e 0x9d400a8c4f0756) (w 0x33e408a82470a0a 0x26b428281df05be 0x5462782ed058a 0xbac1148a31193e))) (q (q (w 0x2e62c580b903a2 0x1d7a0e8c8a910f9 0x12ba114c8970416 0x163405c42479216) (w 0x11e02386328173 0xfb456c417982f2 0xb2c53185b506e2 0x9d6624879c84e7)) (q (w 0x23fa13bc1f70745 0xa6c1a6427b8c8a 0x5e427742938282 0x22d44de84ab09da) (w 0x167448685650e2e 0x1dbc111842707d2 0x141408082851492 0x121c09f81c51642)))) (q (q (q (w 0x1fc45888c1f165e 0xb544b382a50cb6 0x1fd43f984c10fd6 0x1fa45aa874a82f3) (w 0x1fd43f987ef0982 0x19241788c97040a 0x743f781791af2 0xb5412f80150fca)) (q (w 0x7b20bcc58d0172 0x353c32d86b90a3a 0xb542fb8a3f118a 0x7fa0bcc0b902f2) (w 0x307c0638101023a 0x259c57889ff0536 0x46c14140c785aa 0x2cbc4b48b5b140a))) (q (q (w 0x31c1778213042e 0x5e405c82d512ce 0x56410b84e8818f 0x28fc06382d51af2) (w 0x2a72063c0b902f2 0x31c2fb821b171e 0x2e416a896702f2 0x313c2c68014818f)) (q (w 0x6144134015818e 0x137c2f441598042 0x206c3a7820d041e 0x20743d988210ee6) (w 0xb9c0ac8827104a 0x327c13041598042 0x31c00a81e302b2 0x2c6c641417984be))))) (q (q (q (q (w 0x2fca0c2c20505da 0x1a4042894106f2 0xbc416d8b6d135e 0x1be434a855f030a) (w 0x21fc68088f311ca 0x206c42a887d10f2 0x327c05c8ca702f2 0x31c00a81e302b2)) (q (w 0x664154417984be 0x101443f4185858a 0x327c142826110fa 0x540f1817902b2) (w 0x7f20acc25f018e 0x85c0ae41799902 0xa542108b6c83db 0x115443842618f7a))) (q (q (w 0x11b44938aa48567 0x562174c0ff08aa 0x2bbc5d841598b1a 0x147403b864709f6) (w 0x302c51f89af03da 0x86c5c7854105fe 0x2e40638159002a 0x6b45bf40158b16)) (q (w 0x31e0af890e8173 0xa0a0acc12d05c1 0x34611b80d11966 0x34606889750cf5) (w 0xc7e3e6883715ad 0xd1e22986e11459 0x4b21a6c45508d1 0x8de16082bf046e)))) (q (q (q (w 0xdc608381050d05 0xe5e08381050cf5 0x1a121d5c3d71a05 0x19a1f4c105020e) (w 0x16c58a40678786 0x66e1eb819a87ff 0x250a063c219018d 0xe7c18083090702)) (q (w 0x57c0fe44058e92 0x7546b744278432 0x169411b4435948e 0x11961d8874e846f) (w 0xe7a237c25316f5 0x2d0c3ab44cd8cfe 0x1640288a2289bf 0x13a61cc836a80a3))) (q (q (w 0x542284c4870ad5 0x63405c4151844e 0x2ef228bc2010406 0x12742a3457d810a) (w 0x17ec156449b8936 0x13842d445978dda 0x16964de84ec89c3 0x19e22dbc21d16fd)) (q (w 0xc7a2f5c0f3016e 0x4632431f8a0e 0x204459d85b28003 0x56609d81588be7) (w 0x562304cbd90241 0x2d407741598262 0x3c405a8c948c37 0x4fc296463381de)))))))) (q (q (q (q (q (q (q (w 0x2842296ca270382 0x6cc5bc464b844a 0x198604081208cbb 0x2cd42f0467781ae) (w 0x33c469467b836a 0x214455288728d07 0xb2c5b046cb9142 0x2eca370c0cf01fe)) (q (w 0x316c23f46f781ae 0x1c6606783b100e6 0x190606781570c81 0x2e7238fc3830e45) (w 0xf8c43e43838706 0x1c8e1ae8a6487c7 0x33c4328c4b14a9 0x1d2628e8aee8e53))) (q (q (w 0x213a3adc301166d 0xa523d5c8430bb6 0x21ea3d9cb6d0bb6 0x313c0d18a330bb6) (w 0x21923dfc0cf054a 0x29523e4c8710bb6 0x55c3a647cb819e 0x4fc6bd475f8ebe)) (q (w 0xf403885e68faf 0x24941c88443154a 0xec423f86bb1312 0x21422f3c0cf06ba) (w 0x22723ecc8430bae 0xe541c9835d075e 0xf8c44047eb819e 0xe241bf8978902f)))) (q (q (q (w 0x20761028cc68713 0x212644b81571019 0x228669d8ae71101 0x22d60678c511085) (w 0xb54635834f1981 0x23460678a569187 0x250a2dbc21f0b6d 0x234e4b3851d15be)) (q (w 0x1022465c0cf1195 0x33c2404409819e 0x11f6067847c8903 0x111a46fc0cf11ed) (w 0x33c2224447819e 0x110e0678442888b 0x11ea23fc0cf08fd 0x33c23c447b819e))) (q (q (w 0x1036067840c88f3 0x102a207c0cf081d 0x33c225440b819e 0xe4606783908897) (w 0xe3a1c9c0cf0725 0x33c1ca438f819e 0x23de0678a52872b 0x2a1247fc0cf14d1)) (q (w 0x33c543490b819e 0x249e0678abc921b 0x19aa46ac0cf11a9 0x33c39d466b819e) (w 0x24b60678a748e77 0x1742479c0cf11e5 0x33c3a045d1819e 0x25560678a828e83))))) (q (q (q (q (w 0x34024a6c0cf1299 0x33c00e4961819e 0x25de0678b62803b 0xc82374c0cf0dd1) (w 0x33c62c4321819e 0x236606788d892f3 0x1cd24c6c0cf164d 0x33c4714735819e)) (q (w 0x26760678b0e91c7 0x235a467c0cf119d 0x33c47248d7819e 0x26860678c4c91cb) (w 0x1ce2490c0cf1241 0x33c6274739819e 0x26c60678a80934b 0x2fa24eec0cf16c1))) (q (q (w 0x33c48449f9819e 0x27fe0678cb49213 0x1b3a275c0cf09d5 0x33c2ea46cf819e) (w 0x28160678cf08bab 0x2f220e6c0cf0399 0x33c4a84a2d819e 0x1cde067873692a3)) (q (w 0x352a0f4c0cf03d1 0x33c6ab4a53819e 0x295e0678d5894ab 0x4a531c0cf1a15) (w 0x33c6bb4013819e 0xc56067831494d3 0x1292537c0cf196d 0x33c5fc44a5819e)))) (q (q (q (w 0x2a060678b4694eb 0x27c2095c0cf0255 0x33c53b49f1819e 0xefe06783be94ef) (w 0x52265c0cf0995 0x33c48c4015819e 0xd1e06783469233 0x2e0a541c0cf19a9)) (q (w 0x1ad447940cf819e 0x17342fc840a950b 0x1b8622b86e08bf3 0x3240ab89530819) (w 0x3fc4ee49538b9a 0x2a1e18b840e93bb 0x2a3e3d082cb1041 0x155620785550d99))) (q (q (w 0x1b360ff802502e5 0x254e18b807312a5 0x302a54ec9291319 0x7fa553c2a1053e) (w 0x1522554c1fd19fe 0x168c54585410202 0xb5414f8a8a956b 0x6b43de4ab795e2)) (q (w 0x2bc46448ab7053e 0x259c05c4abd90c6 0xb546448ab7053e 0x6b40f040b995e2) (w 0x10ac2178678956f 0x23cc48f8478885f 0x2c62210c5db0842 0x3c3714ac9820e)))))) (q (q (q (q (q (w 0x28a63418a288dc7 0xe4a565c1a312a9 0x2b661d784811316 0x2b863dd807d025d) (w 0x1761d1806700b9 0x6cc61d8a370021 0x1a844c7844280cf 0x29d44ac840c95cf)) (q (w 0x1292577c5cd0846 0x2c061d8847f1316 0x4744764b0b8b9a 0x193404d855a961f) (w 0x284c2f68a150ac6 0x26e1af85cd0042 0x2c5a326c16b1845 0x1b4e1d98a970da6))) (q (q (w 0x2e9a50ac3d711a1 0x2dd258ac549090e 0x2ee43584b1980d2 0x2c761eb84429637) (w 0xf5c2254b1b9636 0xdae1bf836a964f 0x36008800d07a9 0xffc1b68277037d)) (q (w 0x2ae4550401183a6 0x9de26d867f061a 0x68c0a681fd0039 0x1b340fe43d58956) (w 0x136e32984fc87ff 0x1b362818353164d 0x281a550c2030039 0x1c44035806f0186)))) (q (q (q (w 0x252c59481ef16ae 0x1bb437383ed0c8a 0xf5c2ab84f30dd2 0xf5c07f8b848aaf) (w 0x2ae635a8aa48dd3 0x17340ab822b0e0d 0x17e611585f88e0f 0x2a92594c3d7081d)) (q (w 0x1140a84b37889a 0xf4503409f813e 0x5460558120807b 0xa940ba8c330039) (w 0xf5c2224b43850a 0x2d2628e8ade968f 0x2d5627d837d1555 0x14fe29f86830df1))) (q (q (w 0x103a190c3d70641 0x11342224b5b8d4e 0x18ae315892c96c3 0x2d8e092812909e5) (w 0x17425b4ca3f18dd 0x2b743de4b6f8d26 0x33bc0fe8b950966 0x27a42e844b3836a)) (q (w 0x2dd6229847c93d3 0x18225bdc4d90a99 0x306a5c1c1bf0fa6 0x2e160d682d30426) (w 0x1ef2013c027065d 0x1742197c2d105a6 0x1a0c53e4b8b93ca 0x2e7622a88d694fb))))) (q (q (q (q (w 0x177423f84550f31 0x1a0c35d4bb98782 0x1d542ee8bb91793 0x2ee642a893910a6) (w 0x11fa057c0af0479 0x76460f4bd78782 0x11542234bdd960e 0x2f960b587ba97c7)) (q (w 0x21540d08bd70ea9 0x2f5c31b853c97d3 0x2fa43cc46378782 0x21525f4c8f3123e) (w 0x2aec1084bf98bba 0x157c2ba81a110c2 0x21543bc879918d6 0x1f042338bd68343))) (q (q (w 0x1ef40d0886308ba 0x81410b895d0426 0x21740f18531054a 0x21543aa83c10f32) (w 0x1ef40d68a8a8343 0x2ba44308a5f053e 0x11745eb86bd12b6 0x645dc82f117f2)) (q (w 0x230c2af85ce92bb 0x25744318abd10c2 0x217429882f1050a 0x21543aa87790f32) (w 0x1ffc5dc8bf90342 0x247c5eb41a18032 0x218c675845d0e62 0x1d5442a81a105aa)))) (q (q (q (w 0x645fc8be90f32 0x2d4451f41a190ba 0xb5419782e10b9f 0x23b24aecb85036a) (w 0xb845cc84b9184e 0x28fc5c281b50a62 0x6d45458b8505c2 0x14c45dc81a112ba)) (q (w 0x14ec10142e18032 0x2dcc5cc8107023a 0xf245c044b9836a 0x474101875b005a) (w 0x2914281891b06d6 0x11bc1c484b9147e 0xaf45cc8a8b05c2 0x6840da895d16e6))) (q (q (w 0x68600c8bb90a62 0x94c5888a5f16fd 0x31aa170c1ad18d6 0x12f21c4c1450aea) (w 0x12e6100854d0736 0x1ef467784d902c6 0x8042a280108a77 0xb5c47485c492bb)) (q (w 0x2af60da8a4685af 0x163a0a5c14b183d 0x1d6c1e34ae98b22 0x12fc2af854d0cfa) (w 0x139411983b1119e 0xa143bc875510aa 0xbc40a58527107e 0x2ee610d82d50b22))))))) (q (q (q (w 0x17444f283b509e1 0x2af442e883f1772 0x52c2828c1b0332 0x164416a821b05e2) (w 0x27d425d895c876b 0x95c33e8945010a 0x2af41da853b13fa 0x52c2938c1b1a5e)) (q (w 0x164416a821b05e2 0x640d0885f15d2 0x14ee2ed8854876b 0xd0401343b5876a) (w 0x58c5bd8201097a 0x8d4614402789b2 0xdc42f43419236 0xed61da88610342))) (q (w 0x150c48dc32f1835 0x25760d0885f0032 0x15142f0863b09d1 0x6d427e8bf10a06) (w 0x68410d885e89d3 0x2574274854c8c77 0x6d427e863b172a 0x13a60d0885f0032))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,3122240455364105195389350213347628507411390471),(3,14794586003383372562438),(6,8412526041763293757582),(8,8634013089031708352683),(9,100613904670767),(10,16644497536),(12,117660227911766),(14,11677450286),(16,516155),(19,596756922740528242234702028969),(26,1058449279075877039),(27,16980582641),(30,117570471080877648846643206),(32,82209907568657337390530567),(35,247610677356250354299502420008),(36,124824321182498850242396171),(37,584376614251204040031361687691),(40,8486466158036507517062),(46,596749668299977667944559788171),(47,85837127731351193309552651),(48,1116996073896149165),(51,68915671611061580860604555),(59,1139543212648169648),(69,386607293668238145668766643469147292467217),(76,1085489020795486384),(77,18883790203995702089089540222891274969730744622344221124345862),(79,17115838872402112376455103362688671771),(81,1540348726412509251),(83,103366643605651),(86,14832787611),(87,116010692018355),(92,9335174000420800823471),(94,614091105974070521880817033383),(99,1085468127255666827),(103,38689205310399632647012426),(104,594267742928275589939755794544),(114,14295900366),(128,1067478468093370536),(129,163425615864559321056148537350),(135,11585037196439035723823),(136,32342566113846465032241174),(138,623996742093032377854448730280),(139,12987016787981905682449),(149,103915527143470),(150,94018043199622),(151,98416089710726),(152,124804368777350),(154,113643749955257345163853849),(155,14905419600110310195234),(156,92918531571846),(157,95117554827398),(158,99515601338502),(165,1139547061005811897),(168,98416358219918),(172,9298240006262598221958),(174,70729023460506727251017897),(180,32644945196729962531840047),(182,100067437764751),(183,38219666114402621502978175144194850951),(184,9335079424828491792552),(185,1035927981128999046),(186,19940691831599649017217128282678812719),(188,8633913992795529773222),(190,9335137971074227364009),(193,3416435),(194,1414234198319259698),(201,1139543212648267957),(203,7637861873706175971470),(205,13651072556336153288754),(208,117659958911062),(210,3187019),(212,163425616307353245215308726278),(213,10994736881380318609451),(219,1062978716488294539),(221,8707921672960638042284),(222,1053944579064430763),(223,1053937981860438154),(224,1053944578930204810),(225,4787228084062333391904306187575434),(229,307042983687456028022492430370),(230,4722848424659589251114),(231,6789226077373867409555),(232,131953073061937),(243,7464813135786118542237998321754159),(244,34088149114895),(246,8633913996643820470441),(264,36574286124867378768969753),(276,1080990361251618863),(279,11142585555746354970638),(280,6510321680),(281,299612925157396176192720281617),(283,6936818045462168944774),(284,851282596369686674),(285,102266796671155),(286,100067639189650),(287,56221839838157080735432850),(288,102266796662930),(291,1661884893925785638),(294,13651153631025050607666),(304,9150548929847785488473),(310,138554572652590),(313,2329664114369027565817053497378587411927668030907139506205),(314,16643727388),(315,616566986052672832369568940239),(316,1053939631262097546),(317,15975362285431414972430),(319,38689205305894383349358621),(328,102262970753082),(329,1135039609732260009),(330,1116991675178483832),(331,6715177846115918135350),(339,29319808829433625991946266),(340,1414163272303001642),(341,18136064262251954405949466),(342,1414163272302936090),(343,579425459516324627911827079302),(344,1414162721943142426),(345,1116958684795871261),(363,1139540460647653546),(368,5132043911673302609323570727608491),(369,111230326070596804926980143),(371,213859239903278),(372,34156102444244244965580829),(381,174242186203510611177307076387051456184354),(383,139100503318704),(389,2072805),(394,1135043451982168124),(399,579393721486876025016562384936),(400,846849518089044367295929499720),(406,4665484109443757495728421985124487),(407,963874236656844886),(408,72846340956976084891861126),(409,1002755310541218761608228102150),(410,1612347497450889254),(415,579425459516324614717687545990),(416,64684468167427021020905558),(417,1035947225669755014),(419,38690238436157450175053884),(421,1117024664621293736),(422,38689205305894383684657174),(423,9335151511563211866289),(424,8006855299227750350983),(427,1589820702147141654),(429,8892375592454631850127),(433,1116996623987441784),(434,12175328513094859710491),(437,121509860958346),(440,102814740168732),(443,13318999609771288756258),(444,113257281749073),(445,128452353245149422426865676),(449,74962293182703810289180872),(451,12987588805058301198399),(452,9335174029561348718773),(454,623994626214584604382704558251),(455,1504246261309063238),(456,1504246261309063182),(457,1504246261309030414),(458,1504245711217672206),(459,1080966725309087856),(469,12765583798204482674717),(474,9335070432472778268758),(476,100949475365900790123339790),(479,188030850195478),(486,2028466291749516060052333485178886),(490,59486522936397183966530657433334276139),(492,132502963167313),(495,1878064822395527218),(496,14161617042),(497,1080992561818869856),(498,828762948898177171),(500,1116995522328051832),(503,127243722573444371188432916),(504,1135037413930541228),(505,9335169510015715664027),(507,9335137998015148269772),(511,8486322025807343861928),(514,74962293200719307437891782),(516,1540279456911474758),(517,1540279456911474710),(518,1540279456911376406),(519,1540278906820018198),(520,1117027413601517748),(521,38689205292383034577305622),(527,76171514159224220397535412),(528,4464548965584940433470),(531,1085468127255675049),(535,123314123386405014953541657),(538,76473450479738993235148974),(539,125359158403281),(540,139104597409979),(541,1139543210835968173),(542,819754099772031030),(543,118205889552480),(545,1558296054712647754),(546,1558296054712647706),(547,1558296054712582170),(548,113809252540462),(549,1558295504352788506),(556,76472970630178407433207976),(559,76171182140359338062487722),(560,126450682781723),(562,837722862441324602),(563,3023201),(564,38689205310399632647053334),(565,106394770402106482864431191),(566,1585329197751697487),(567,139102986346675),(568,7017961338679986557122570189225990),(569,38689574294818503111663663),(572,12987084341976316444752),(573,1585320401323098192),(574,1585337444088905816),(575,1585337444088905808),(576,1585337444088873040),(577,139104597213372),(580,1917155),(581,15705358563),(582,1859799),(583,136355079839911),(589,16175112400),(593,828762948696850575),(594,12322861933837510909966),(595,1026919682966675598),(601,4888642616122358569327925799542870),(602,128106460790951),(604,596757225156504630374375481510),(611,2454431560583041301546289728946210),(612,13208413748962376736809),(613,1032480683002443312213669929042),(614,8892357580805170086086),(616,13282196222757367775272),(617,13282196226605859799080),(621,136905037275306),(623,113256207958097),(624,616567892894588971334980010152),(625,1117020816129196200),(626,14362288217),(628,71032915316052693571985494),(629,63145347830456800377835441619514777626),(639,71032804635589902595661994),(644,13355924651156800397354),(651,68915671633582329186009230),(652,891425031574052344718489354278),(653,874061839212780170770870108223),(661,1080994218401956012),(662,579416089308092343225110610058),(663,1540348726748053526),(669,117656402206806),(671,4722875446807511941168),(672,16175112368),(679,1135024761962668118),(682,59489889650501379327996156581272477718),(683,152215399172810997960690895039303716454758848418565087028731650065),(692,123617277268590395438465058),(693,13355924648408021327914),(696,13724936103172250435636),(701,74962440806199844895621327),(702,932341339932147846),(703,136355885252788),(704,138554908508340),(715,1634839654044090394),(722,1860046026913366090),(723,37782916796574629567627293),(731,1085492866602901675),(737,255044967790932804962105868305),(741,3416427),(743,1058470719552610473),(744,28455206974),(746,4612194984014522073136),(751,8053850166),(752,1058448728581857422),(753,14499438098204019736582),(754,941364485729673359),(755,174242352255585656570465707583884746784785),(756,14315123789751604543522),(757,555387347823282905212107462991795080863752),(758,14942159955973048975366),(759,15089733908562725388294),(760,15089887040847405711394),(761,940910601333929516629452619830),(762,16710811702),(763,132503769112745),(764,319415129713762429200075513878),(765,3547451),(766,130307833077937),(767,14499591230488700059682),(768,1085497266394464432),(769,9998432544218889142278),(770,932341891634348167),(771,279798327856941718981478326286),(772,963870386151342219),(773,1414163272303042602),(774,3514641),(775,3547409),(776,227056936566834),(777,227061164572770),(779,3514649),(780,3547417),(781,84628054252211733247762454),(782,3416349),(783,3547421),(784,14647165183078376472610),(785,1080981565830078553),(786,219906553856046),(787,8412566580757278351528),(788,126034796753829742013726740),(789,576524529481269298),(790,13872496542763753201720),(791,1135020364117319761),(792,1666385743700254775),(793,25577393810344079191474197003519500690074068238353),(795,7464798320402929373157861349523473),(796,3350827),(797,963870387695116374),(800,38689426536200734379425806),(802,3547439),(803,72846488553454369823391887),(804,833266548055834670),(805,16616688722534109170631126697411428358),(806,8523238031402606968974),(807,35062833747485956266975279),(809,2040035),(812,3547447),(813,1053945129424298158),(814,69520134529876093897367686),(815,1859767),(816,113809789468807),(820,13023977843318680387640),(821,28992077886),(822,1040445325188653191),(823,1035908187906162790),(824,3187015),(825,2028448957264014187361744988487686),(826,623997044324275582642374926505),(827,118211392782471),(828,15052993570294320398402),(829,76171182131347188388061326),(830,139104597278907),(831,1085492868750647503),(832,13023977838920902246448),(833,27717009470),(834,1116972981198831736),(835,11437733460926311882774),(836,262473514573395310948597170186),(837,1053922586415644778),(838,2535581007247460636867287574519822),(840,2744631),(841,3481935),(842,3514703),(843,136345884762167),(844,34155733486843123370377230),(845,1585384724699553872),(846,563003285842886718),(847,3383639),(849,1396148323836420118),(851,3514711),(854,14020088508102268911676),(855,2842935),(858,3514715),(860,1139543212648267963),(865,38689205292379186219532358),(866,109412615340170),(868,100949254004974105169363023),(869,104581381609634144050708506),(870,104580754384287047483056154),(871,4722848401019082522671),(872,14429921343),(873,2454451368833296762613055762251793),(874,1085497268072218825),(879,96768767647783),(880,4612095886679368613917),(881,96768768565387),(882,2973999),(884,27506309415043640815214621),(887,134702389682331),(888,38689205310399632647053338),(889,1121528813870096557),(890,309521583812322014981077049369),(891,118209513709706),(893,37783101309053563100954672),(895,3481969),(896,1116992769656299574),(898,8633913992245169840270),(899,2616718072093635375570738139750442),(900,1044962122311188519),(906,11585118278274758623261),(908,38689205310393034637434897),(909,37783396384898398495891481),(910,1026919683100868776),(911,132505983885488),(913,109412398870107956041179215),(914,1053937981860438171),(916,1116963082506813502),(917,8633918497494601515146),(922,4612194984016132833342),(923,255041945181199821217651351566),(924,4722929496601989447742),(925,28186771518),(926,134702792351920),(927,38689426666823268199686206),(928,38690090862199362336251929),(932,1139543212648112304),(941,1810633),(943,1035927973007777808),(950,80273610948632),(966,9298244509316563935374),(975,98967590600732),(981,136353267327054),(982,1080963977804906559),(984,819735405792378934),(985,1116991675178483841),(986,113810661916807),(988,927821796849270862),(989,932341341542989959),(990,963869287847886934),(991,9150638998538911440939),(992,13577366650333239574576),(994,3449191),(996,16644055130),(997,576514084792107070),(999,262474119589653374185372729350),(1001,1053937981860438159),(1003,9298244509318174343337),(1004,138552290582606),(1005,1135006073687965820),(1013,827016490425324027076103684110),(1035,1135039063197065312),(1038,11142630651667019063334),(1060,8855473083357954695207),(1089,100949106403997718168084494),(1097,9298276004824792498293),(1104,16913399937),(1108,95665095704625),(1109,12322934001327489499206),(1110,1139543211641364653),(1111,1666395640378908759),(1112,76473229087284912872612040),(1113,113813011112078),(1114,9150666050928168779832),(1115,579425458483194313162786996271),(1116,2941231),(1117,1117019159009239136),(1118,136354877718617),(1119,136355548889177),(1120,3449209),(1121,76473708774696121416507574),(1122,1139547061341356205),(1123,1040449725315760270),(1124,4169450606599229636687),(1125,38690090862204860565749816),(1126,309521584107469920160161439769),(1127,4464634536726706651192),(1128,4722780864068645797914),(1129,76473708761182573486997692),(1130,4722911482202137542712),(1131,576514084792041534),(1132,576514084523606078),(1133,309521583996834513704880406566),(1134,113256207884316),(1135,1585329197751664657),(1136,3481959),(1137,4722848424659320815654),(1138,4464634545523806371902),(1139,15200693644017212915768),(1140,134702725243050),(1141,63145956582544444792112992099567894616),(1142,1058448728514674830),(1143,91277699689437103546294314),(1144,131948912320605),(1145,28723642430),(1146,113813010046991),(1147,563016479780880440),(1148,139104060407995),(1149,14020376746725965987948),(1150,7969961829222340280455),(1151,36574175471427284195803161),(1152,1711436585998450748),(1153,18136064257745605194104854),(1154,118209782169742),(1155,11811659833),(1156,544988887400448062),(1157,4722645736836559159318),(1158,38690090731581227435180057),(1159,96768768655499),(1160,139104596893867),(1161,1139543212648366288),(1162,1121528814205984944),(1163,1139543212648317130),(1164,38690238458675448379015228),(1165,64684431224395981313605718),(1166,255044967790932805512935759894),(1167,3514721),(1168,198094285300995605387404460046),(1169,3449143),(1170,3383643),(1171,316946806196426601916638249030),(1172,2842939),(1173,3416379),(1174,27918336062),(1175,124806650757288),(1176,1134987379708313724),(1177,80273610948704),(1178,837749804301860922),(1179,8744810635517526139046),(1180,963870387493060671),(1181,114363102478511),(1182,3481903),(1183,657604169670852686),(1184,78621524475950),(1185,74962293209726508034818248),(1186,128657693171867),(1187,3383607),(1188,16980418780),(1189,3449175),(1190,12322888955985366491143),(1191,12483518599),(1192,4722830383871055749134),(1193,21435890738124688538264389997746659345),(1194,576493191252230170),(1195,11437260581316103290902),(1196,2892119),(1197,3416445),(1199,153521189446297461233054695446),(1200,27717009467),(1201,113811266068650),(1202,14315123807345938333762),(1203,16980418748),(1204,8412557571359201657000),(1205,102816686686381),(1206,139100771729562),(1207,139100771664026),(1208,102814740168794),(1209,1058448728581857446),(1210,102816082477195),(1211,4169450602750334599185),(1212,4612208489316382900253),(1213,113811198787734),(1214,132503769120943),(1215,2580791),(1216,36574286124867379909812249),(1217,309519165923789313520106438673),(1218,1414163272303042586),(1219,12987084341976316436560),(1220,3383631),(1221,2892111),(1222,12765561280206010277917),(1223,3416411),(1224,2842967),(1225,3394610785512998879258),(1226,9187528005075795230806),(1227,16913465473),(1228,16644964481),(1229,136351656714294),(1230,576524530555174974),(1231,102816686661805),(1232,827014676003959742973000204302),(1233,126450683011155),(1234,12483674158),(1235,128649773473888),(1236,136354877939814),(1237,102816149790859),(1238,9150670557827942449320),(1239,100617059377294),(1240,576493741612089370),(1241,132505715417264),(1242,2064477),(1243,16107872465),(1244,13872528072909483868216),(1245,1058448728716075162),(1246,3383659),(1247,264937908971150434294726705166),(1248,127007553347719),(1249,136351858475181),(1250,846761398783893555),(1251,111225640025575111036100625),(1252,3449203),(1253,38991473613737846349578266),(1254,136351656443961),(1255,8634008580482332213386),(1256,8634044614224938877063),(1257,2292179712603247737977171568050193),(1258,1062977067220336736),(1259,3383667),(1260,132502963200105),(1261,76171219020309195453202601),(1262,27808651491857247890653213),(1263,131953543487662),(1264,102264648876167),(1265,139102985822269),(1266,3481963),(1267,1035927975893524519),(1268,4722852930458239877162),(1269,1418692713071067178),(1270,968387732895285383),(1271,2170465435547780508135207559380998),(1272,4722911475605067776056),(1273,56826413437437136883367999),(1274,113813011087535),(1275,139104060407989),(1276,37783101309046415067316241),(1277,76171219020335036056862892),(1278,102816753819802),(1279,4612194984015730008106),(1280,113808983547975),(1281,103915594293390),(1282,4722803382066648408093),(1283,14351864145614343323654),(1284,8053899350),(1285,68725919686715),(1286,247606446115881703097323814922),(1287,3122240455364105195389349438561857214248787978),(1288,2028404384168011861222355525255174),(1289,2028466290842674116885172300431366),(1290,4722780864068981342234),(1291,1053943479552794762),(1292,2941243),(1293,936862532081139847),(1294,1666400589724663858),(1295,131955220553809),(1296,18740564079058214757646358),(1297,8486466158039661658246),(1298,1914088672417366058),(1299,8633913992245169733770),(1300,4722875449006535196720),(1301,13651113082135461191735),(1302,4722645732437975711782),(1303,102815948423322),(1304,1135039609732268201),(1305,9150639005139001606187),(1306,29319845736439720259805209),(1307,96218677321870),(1308,13872496542762679066649),(1309,13208332681418425950255),(1310,10335928343),(1311,1884387),(1312,170161290326065381124458857642632738480145),(1313,14020088509751603503133),(1314,129207784136843),(1315,1139543212648317098),(1316,139100771729578),(1317,247615513981987629636415406086),(1318,932356185352691847),(1319,16443482316),(1320,139104060276924),(1321,12987624833857400610908),(1322,106394770402106482864431195),(1323,106394622792125096169054300),(1324,38689574245281106435366974),(1325,4612122917624525439038),(1326,84629271881429188815798289),(1327,136901815558313),(1328,132506990739625),(1329,576493741612130330),(1330,13356005721448725102666),(1331,316941969902780279295553617942),(1332,38690090848697359949873208),(1333,64685206127247668836089942),(1334,38689205310399632647012378),(1335,12618608822715979259926),(1336,12987052816778924646425),(1337,1035925232752582790),(1338,12987084357369814777885),(1339,4722929486155286560797),(1340,118209177911342),(1341,309519165923820841466545766479),(1342,4722929496601989201980),(1343,38689205287875585988026393),(1344,12987642871350889021537),(1345,4722875442959758254142),(1346,23287824446),(1347,12618036865013211848726),(1348,114363102478471),(1349,846779546498138282),(1350,32342603061380007271784527),(1351,1035930177266040893),(1352,15975159621249294188566),(1353,8486466158589753508040),(1354,29319808793404828972982298),(1355,13208413754460270772294),(1356,29319845722928921511976982),(1357,4969507303327817624782860611878960),(1358,11621863147636018077725),(1359,129758143275051),(1360,765703205648056366),(1361,80273610948701),(1362,12765628834750780792858),(1363,9187505471139035340972),(1364,8597218666330316988586),(1365,1062978719843991756),(1366,1022413884181790889),(1367,12349472829),(1368,132506990280809),(1369,579425459516329135913662243016),(1370,5050916735234614926292504234295464),(1371,71333560175304735186067596),(1372,15827788350986566361114),(1373,1117010361103884343),(1375,114852675792873177769017395),(1376,129207784521837),(1377,12617908281),(1378,12618009843415447429145),(1379,792729753094414482),(1380,129205167079563),(1381,4722848400468722704410),(1382,9335137998015013961932),(1383,4237315833064222388369022851401518292576829506),(1384,2974039),(1385,2974031),(1386,1135002771730112558),(1387,2535581007851665260734022372622370),(1388,38689795628726339617996814),(1389,15385161086953331720252),(1390,1085496718383251629),(1391,139104060317884),(1392,62568515887658852229988495),(1393,4828247463051697865716831886419456869456289802),(1394,1062978719844114637),(1395,1544785255830536266),(1396,126458199982201),(1397,93696067932079866765565974),(1398,114852675792881974936043603),(1399,309514329482519478918208233494),(1400,139100771778736),(1401,117571393638779157615820806),(1402,103916064104594),(1403,6899902037117254189202),(1404,842273197286178962),(1405,9298244509318241714379),(1406,12618036867212637823055),(1407,70729097265498520244568235),(1408,38689205310393034637189134),(1409,132506721296433),(1410,12618117932005862875158),(1411,846779546699481258),(1412,1085496717980852429),(1413,29319845682389376764616718),(1414,1139547609687875765),(1415,1058448728514674843),(1416,76473708756678421285077164),(1417,3542189241702302662682),(1418,109416679050699346069479466),(1419,12322906976431257542726),(1420,1085463729074946063),(1421,3394610785512998912022),(1422,1558296054712688714),(1423,76473708756678421285118124),(1424,102816686669997),(1425,8486479672687237652682),(1426,8633923006042031358099),(1427,1558295504688332826),(1428,1540281106178818070),(1429,37783396411922746180034585),(1430,139104597401773),(1431,76473708756678421285077169),(1432,1666400588180938805),(1433,1058470171206344843),(1434,9298240006267967250602),(1435,12766142253354638237722),(1436,127005338452137),(1437,1116992771535577142),(1438,1612398074985767010),(1439,132506990731433),(1440,4169450606599229603919),(1441,2609439025261979979462339316732703966029635639),(1442,102816485294234),(1443,1558296054712688666),(1444,1139543212648177852),(1445,84628054112583101765001223),(1446,1139547061341618381),(1447,1067478470241165512),(1448,1058472918575866025),(1449,4169432588352093806640),(1450,1062978719844016334),(1451,1540281106246066198),(1452,1540281106246066246),(1453,1932092074401251350),(1454,29319808829440772817526810),(1455,3394610784962370650134),(1456,1558366973212639258),(1457,199018785882147),(1458,118209245298823),(1459,1666400589724794962),(1460,8671005655820032925834),(1461,819708463931842614),(1462,98967590600800),(1463,22482518078),(1464,98967590600728),(1465,1058449279075868826),(1466,12987084357369814802520),(1467,1040440927142142094),(1468,8486322025257252274310),(1469,1085494517749383337),(1470,1053941280395296874),(1471,1026919682631098536),(1472,114363102445743),(1473,70730056473670155645575322),(1474,12550791341),(1475,842273196279382070),(1476,1058470171071824010),(1477,24361566270),(1478,819708464468508697),(1479,9335169526511208620205),(1480,109413622014098),(1481,1049465169229701254),(1482,1040428282691272873),(1483,851283146125410358),(1484,103366643761299),(1485,96768767614991),(1486,4722803382066648432669),(1487,6715258910908740976686),(1488,1396148323836420134),(1489,96218677100583),(1490,70729023428980979902242951),(1491,1630433364417462314),(1492,134702389682322),(1493,842273197621723275),(1494,15975159617400802197518),(1495,109417084343102678267330634),(1496,114912791191752),(1497,98416425255046),(1498,113256879095883),(1499,579425458483194356600140841094),(1501,1053956125547159690),(1502,788210208669253766),(1503,118207634554970),(1504,4746653355894328173782950527434919),(1505,7600864798369482096774),(1506,1053944573828915243),(1507,1080985420496978062),(1508,23690477630),(1509,29922832695026112912244742),(1510,132503702012077),(1511,6936818046562150334610),(1512,91276814245717717129936913),(1513,316950433453554848111150989368),(1514,76171182131347188388020378),(1515,12987084350772745043985),(1516,117659959222411),(1517,1035927976296177703),(1518,626472620216036572669939187885),(1519,16912228445),(1520,6715398522497994842141),(1521,12765583798203610013722),(1522,1040445325121503367),(1523,100067235807295),(1525,16616688715103144019930474951534026758),(1526,85837127803408787347546131),(1527,1666395640982986802),(1528,129207784546474),(1529,12322888959833724805134),(1530,927840490828922958),(1531,111225898279992691517685777),(1533,1085496717980573866),(1534,13577366650333306880080),(1535,12322934001327489499150),(1536,1026919682966675591),(1537,8412526043962652614802),(1538,6863008549519725232191),(1539,98967590600794),(1540,102266795933759),(1541,8412526042313250930856),(1543,819708464736944157),(1544,837768498281513018),(1545,100067235856447),(1547,71333560152741101678542877),(1548,103366643761291),(1549,846779546095444138),(1550,112443752373287389384572978),(1551,1139547061005811892),(1552,9298244509318241452204),(1553,842264949606695046),(1554,264948488215860274008162517009),(1555,99517547561103),(1557,102266795712559),(1558,1035941725024346255),(1560,8486430115490425069607),(1562,9334894774494990540970),(1563,264948488215860274008162443278),(1564,9298280541963685331113),(1565,842269349196808334),(1566,579418204928276623191064436750),(1567,2029542055252490216490927559202414958007992354),(1569,85221144526906),(1570,34156139337730742043402257),(1571,29319808829438024038457370),(1572,136345952133148),(1573,136345952141401),(1577,9150666050926021115950),(1578,12483010618),(1579,819708464737247286),(1582,1139543212648366256),(1583,8486335539904828006570),(1584,100067235586064),(1585,968373986718441606),(1587,98967590600720),(1588,15772459214),(1589,9335151511563211866284),(1590,68915671597550781978534031),(1591,8670987641421523443850),(1592,1058470170803527855),(1593,1053969871657287846),(1595,85837127663793350608363532),(1596,96768768532615),(1597,61484056675244424232557382495837241382),(1598,38689574240771459292577806),(1602,96768768688143),(1603,70729060363004822636822699),(1604,1139547607473193129),(1606,1139544862318485692),(1608,13355929156955920621615),(1612,1035926881885814886),(1613,1116992769119412278),(1615,16644751449),(1616,9298212923638247186507),(1617,963883576465236046),(1618,128657222615129),(1619,139100570378413),(1620,128104850071694),(1621,7932888164652555518086),(1622,1053956125748215946),(1623,9150620988537844391975),(1624,124829265653040831970082903),(1628,6936818041062713122950),(1629,1080994218401956011),(1631,1859751),(1633,103370020585549730922618902),(1634,8658067510),(1636,532376786146502467953674535046),(1637,100948516031621766676881415),(1638,1932161894329286678),(1640,10334953487),(1641,52781860118543),(1643,931007079765024679189572927544),(1646,8744598960837414461610),(1647,1396207697665654839),(1648,1914089222441812010),(1649,12987070839973862924305),(1650,932341891634380939),(1651,1396217593270296614),(1652,963839046244343894),(1654,623997044324487282614945054891),(1657,113811198189643),(1658,93698245062271104039977015),(1660,132503299317935),(1662,9335137998015349260457),(1665,12765583798204147130397),(1670,1117005965338992655),(1671,960671695881713977011655163933),(1672,1693423836756484184),(1673,1103507265045233832),(1674,128656685662283),(1676,4612122917624860983358),(1677,8855491110951476633678),(1679,1080962878159519856),(1680,9298244509318241558704),(1681,1135035756072149085),(1682,1026919682966642856),(1683,1049464069583937707),(1684,13208350699117684908079),(1685,13208918154320001032239),(1687,16980517037),(1688,1053910490579599466),(1690,139103456174248),(1691,1139547057851531384),(1692,1139544862251368629),(1694,8855491099955487432747),(1695,963817604559265807),(1697,139104395657389),(1698,1139543212648358057),(1699,1117005963795832910),(1700,1116994968679555130),(1704,1135043453861503065),(1705,1135043453593067613),(1706,1135020362305347662),(1709,1135024762163830873),(1711,1035883995898519639),(1712,113255737843727),(1716,7707939643711617773674649356976188),(1719,76473450479738993033724076),(1720,76473708761182570534068398),(1721,9298212957725321977899),(1722,12281905238),(1726,1135039612953878697),(1728,1080994214576505000),(1731,102816686710960),(1735,963872581348958266),(1736,1135020362305347665),(1738,117654254460956),(1739,9298276008118293356600),(1741,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2514689 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25762a48cdd1841 0x18ec60d8b95065d 0x123c1004abd8032 0x239a247c0851776) (w 0x193410048e78d06 0x33e415f811d0236 0x18ec3eb87bd065e 0x642748abd035a)) (q (w 0x13a61da81a110be 0xcbc1784abd95d2 0x6d40d68c39154e 0x290a42cc21b10b2) (w 0xe4442a868f12b6 0xe641a98799107e 0x1a428185050752 0x7fc61c8a610a9a))) (q (q (w 0x86c42c83ff1552 0x217c00c8abd10c2 0x13a41da88630342 0xe641a48bb08f33) (w 0xa842a685a90a06 0xffc55481ff1872 0x217c00c821b10b2 0x157c2b088610342)) (q (w 0xed443184e90f32 0x50431d891a876b 0x68442f8a3f0966 0x641da8489036a) (w 0x12ce2588546876b 0x6428e82d51692 0x28fc0d0885f0912 0xaf4309872689d3)))) (q (q (q (w 0x121428284f70b66 0x184e14788d489ef 0x28fc0d084b310bd 0x174c4da84f68967) (w 0x28fc2c188610a9e 0x6427488630912 0x18ee674885489ef 0x215431d89810ef1)) (q (w 0x28241d488630a9e 0x12843ff84f70966 0x29f2259c4e9147e 0x1414430854f0ba6) (w 0xb141978b3f0b06 0xed449c80190966 0x218c51f81a110be 0xea446c44b389d2))) (q (q (w 0x13de01b8c9e89d3 0xea442a8ce911ad 0x13de42f84f710c6 0x236231dc70910b5) (w 0x24e40d0885509ee 0x7ba27bc3a9076a 0x664384c2051a7e 0x68442f8a4700ee)) (q (w 0xed43f284b31272 0x1e6666b88608ef3 0xcbc1788285053e 0x153c47d48598f7a) (w 0x13740ca886105e2 0x216643184bf10b2 0x1c242a585050a9a 0x191434187270e2e))))) (q (q (q (q (w 0x640cc81b10cd6 0x19143bc81a110be 0xed43f289390cd6 0x21620d8c4f7107e) (w 0x18ea42cc5050a86 0xe5418781f112a2 0x21642a682051a7e 0x2fec28184fd06a6)) (q (w 0x191434a87790362 0x19ac47987170e4e 0x217c3ff80190d06 0x13dc25989390342) (w 0x6c61da87e5107e 0x218450e83dd10a5 0x216c4f78583045a 0x7c44a8814f02aa))) (q (q (w 0x1d543de80730486 0x81410e821f0e12 0x217c3ff882d10ae 0x272433586450342) (w 0xed43f289390e76 0x121c4ca87988c77 0xa14429835d09da 0x12fc28288591642)) (q (w 0x218c31d854d0a96 0x217427b81a110be 0x279434187270e2e 0x20fc49c81b10ba2) (w 0xa8a31dc019076a 0x2bc45838195190e 0xb5469780370a9a 0x113455288528ef3)))) (q (q (q (w 0x23a44b7867d01ea 0x87c38487bd0332 0x6431d8d2f0ef2 0x217427b81a110be) (w 0x23cc35a866b0c8a 0x1f9441f89390362 0x2e6453541b1876a 0x2a243e982c10c77)) (q (w 0x2bec10f832f0746 0x7740d883b50032 0x68442f854d0a8e 0xe92384c4e709ee) (w 0x25ba0b6c4bd02da 0x5b419580110c76 0x12cc01b82d50b1e 0x151c29380190a9a))) (q (q (w 0x139c38481a110be 0x111a25ec4f70362 0xd4c42989b501ea 0x1a40cc83a30582) (w 0x216c0ab895103d6 0x1ffc10f832f0b06 0x153410281b10fca 0x68442f89130032)) (q (w 0x23cc35a866b0c8a 0x24e427b84bd10ba 0xcac1a0463b876a 0x1ef4599858f02da) (w 0x153c2da82c5043e 0x218c393863b10c2 0x12f442e89130d06 0x12cc1da89390032)))))) (q (q (q (q (q (w 0x151c0ee85050362 0x13dc0d0885f0a9a 0x24e42a788e68363 0x135443084bf076a) (w 0x136419782f1050a 0x640d0885f0362 0xcbc28e8778865f 0x68442f80190a96)) (q (w 0x1662197c4f7076a 0x218434187171576 0x157c21c854e8683 0x6419785430682) (w 0x12fc1da89390ffe 0x217c0d884d510c2 0x1f1439d432f8342 0x291a1a0c85d1a52))) (q (q (w 0x216225ec077103a 0x207427e454f8a42 0x191425e854f0a96 0x1a0c33587170e4e) (w 0xcbc42d81570682 0x6427b81b1097e 0x24e40d0885f0ffe 0x6625983b50fca)) (q (w 0x21820d8c5d710a9 0x6c443180370a76 0x6600c81a110be 0xaf20d0c35d13d1) (w 0x29d20d8c2bf0e4a 0xe344ae432f8cd2 0x2a4c1bf8ab28683 0x250c27a8a92871b)))) (q (q (q (w 0x123432984990916 0x26ec0148bb2876b 0x33e41a7402991da 0x277a245c1451706) (w 0x171424580290a3a 0x2f3c11e8ba915e2 0xafc054896f0dee 0x2c2c3e5448b85aa)) (q (w 0x266c039845506ba 0x1f7440587fd1002 0x6cc0dc83a70b0a 0x2e44245805b17b2) (w 0xb544b782bf0152 0x2e343c8874d023e 0x202a245c7711006 0xafc0dc822317de))) (q (q (w 0x2cec48082c50582 0x16242c28809101e 0x11a440044b397b2 0x2fc37b8019097b) (w 0x275c35e895b0966 0x1dc45c68a750d76 0x1e44401845d0bae 0x17d2259c48b1022)) (q (w 0xb1448c880f097a 0x117405f84b3057e 0x200c2eb8771171a 0x122e24588110f22) (w 0xd4c40080ff088d 0x2494206830f074e 0x2042259c7f90d3e 0x13d640684bd806e))))) (q (q (q (q (w 0x237c27bc5d71336 0xe9a29dcb8d08fa 0x34c20a87b100b6 0x2fc259801901ae) (w 0x17d44cd87ca882b 0x1084407454f8042 0x103418b88090b06 0x1dc45c683b10a9e)) (q (w 0xda43d844218042 0x123406b80d30a06 0x1ff420a84b30032 0x1e4408f80bf0842) (w 0x1a7c24587f9171a 0x200c3b8853b0d76 0x24ac49644158e9a 0x34c5d587b08843))) (q (q (w 0x122c4bd44b381ae 0xa44e7454f970e 0x19a6042897b0c77 0xd5e21183570901) (w 0xbb420a8c170f21 0x19a451384f91002 0xac63c87bb074e 0x24042897b0f6a)) (q (w 0x23b437bc94f0cd3 0x19f459a4709810a 0x26dc4748cbf08c6 0x6d42f0821b1802) (w 0x2c00488070212 0xb41d38b8106ce 0x42604286690e12 0x1c262eb845d11ad)))) (q (q (q (w 0x11fc35d8925168d 0x305c4088803198a 0x3d41d485fd15be 0xca400c88010f22) (w 0x1eec15b80850402 0x4240048bbb005a 0x1aca392c6690dee 0xd4c60b8447144a)) (q (w 0x1c9400883a30702 0x1eec1008199056e 0x1e44195802d1012 0x202c37b88011776) (w 0x2433480f50212 0x12ec1014011810a 0x14b2084c08516f2 0xe941d1810900b6))) (q (q (w 0x2e446cd44bb810a 0x424296800f00ae 0x14b6008854f010a 0xe9c1be805b06d9) (w 0x153c25d80850a5a 0x2f646cd46698022 0x16241b680590def 0xe9c1be866916f2)) (q (w 0x153c04284bb0a5a 0xd5c40140598022 0x266c4bd80bf0ee2 0xea42c480190b06) (w 0x4245c08b791002 0x200a25dc011010a 0x112c49286bb0d36 0x20041eb84bb01ea))))))) (q (q (q (q (q (q (w 0x203c00c83530752 0x160c2c483a71702 0x440428b790212 0x203c2ee84f48213) (w 0xab434d89870596 0x1adc49285fb0d76 0x2d1c200880108aa 0x203a25dc80108aa)) (q (w 0x115425d85f51212 0x3d40cc87f90042 0x4243c8854f1002 0x12ee1d488030022) (w 0x200c4008c570829 0x105602c84bb12f6 0x294225dc0ff17c5 0x1b844ee8811058a))) (q (q (w 0x200c400879108aa 0x440cc854f0ff2 0xe8c27c836706a6 0x1640848085082a) (w 0x16665f8c6e8023 0x13da084c34d0f21 0x26c47944158bba 0x1dc422a80c3019e)) (q (w 0x1ebc3fd88050f22 0xc64188810907ae 0x2d644048583101e 0x1a7c4eb88c115fa) (w 0x105435d86bf123e 0x26c5b584808137 0x2e343b8409b882a 0x443fe809b0213)))) (q (q (q (w 0x236204dc8011006 0x843a683b10212 0x30943a644f5882a 0x202c552898f125a) (w 0x1fe44008c6f08aa 0x1234401841509ea 0x3d400480110ffa 0x26c00c80d70242)) (q (w 0x268227bc79100fe 0x1aec4c4880118de 0x1a45cf8c0f08fe 0x2e1c5d584b30242) (w 0x13dc3c884f50ff2 0x78c04d8019091a 0x200c20a80110ffa 0x1b244c584788023))) (q (q (w 0x11f465886ba8137 0xedc1de8964882b 0xb3416785e8877b 0x347c12a80d088f3) (w 0xe5a068c16702be 0x9f4161415f82ce 0x34606881d502be 0xe5c0688167046d)) (q (w 0x1ad459340d182ce 0x8de2c3801482bf 0x161c12ac9990029 0x72e1b981ca84fb) (w 0xdce5ac83d715cd 0x2bda1cbcb8b09e5 0xfc2259cac90372 0x19aa1f8c1df0b82))))) (q (q (q (q (w 0x27ac08744f59522 0xffc11587e90346 0x121c2c885870bbe 0x1f141ea44f790f2) (w 0x266445d873b072e 0x121c27b89ad10fa 0x1df21eac02110f2 0x8ac01084f7921a)) (q (w 0x14b416e89968a5b 0x162c43f88551006 0x206c1ea85830b12 0x76c0ef81d505a6) (w 0xd4c43d813f058a 0x265c69789988a9f 0x2154296887e8cd3 0x206c2c186690b12))) (q (q (w 0x200c0a2854f1516 0xa1450b469b8b16 0xf8c2a484bf0b32 0x174438b89e509e2) (w 0x21fc43d8c130d06 0x108415445998332 0x206c010822b1416 0x22042b08599156e)) (q (w 0x7640eb84111222 0x19a434d819900b6 0x160c2c5887f1006 0x10862a78353028a) (w 0x206c0f38ab704d9 0x17444888021102e 0x26b4334841110fa 0x153c09f814510fe)))) (q (q (q (w 0x1f144f281d703b2 0x13cc4de86f90dce 0x108443c84870332 0x22820f3c87b06a6) (w 0x34a41cb84bf0a92 0x1b9c3e287e91826 0x15622ccc48709e6 0x8ac1cb82a90b5a)) (q (w 0x166455b881b0042 0x272437685fb1102 0x166624384f30dce 0x157c4a289c50ab1) (w 0x177c2cc89110b92 0x27240f385910b0e 0x7640eb84f30dce 0x121c2a783530332))) (q (q (w 0x75e43d842110f2 0x1bb4178865919cd 0x206c0d1815709e6 0x177c1ff8a8b0fd2) (w 0x4fc0a285910b0e 0x205a0f3c879090e 0x141405e84110b8a 0x7427683ff03fa)) (q (w 0xe5c49681a30b96 0x51c09f81450042 0x79c3348879090e 0xd4c2a7842103ae) (w 0x54545459990f6 0x19a42cc881b0b5b 0x51421081d703ce 0x75e2a7887b06a6)))))) (q (q (q (q (q (w 0x68c40b82150039 0x172c43d839709da 0x28720f3c021125a 0x100e47b890b0806) (w 0x215440189cd0456 0x121c43c85890b16 0xd4c496818303ce 0x22042d6881b0042)) (q (w 0x21fc0ee84110b8a 0x153c0eb81d30cd2 0x75a0f3c14510f6 0x1b9447744218426) (w 0x10843f481a309e6 0x21e440d84870042 0x161c2c185df1516 0x8140e981e70b22))) (q (q (w 0x5141a9854f03ae 0x15842ac41d790f6 0x307c49688810306 0x161c11185df0cd2) (w 0x51454582bd04be 0x324410e881683cf 0x104449685c50b96 0x79c40d81450cd2)) (q (w 0x21ec0ed81dd03a6 0x248c3e28c7a8843 0x55c31e863f0306 0x21e442a822b11de) (w 0x16442c185850bbe 0x79c40d81a30842 0x7740ed820510f6 0x8dc60941e783a6)))) (q (q (q (w 0x121c43c44218b9a 0x22022ccc58b0a9f 0x21542e289cd0806 0x1624115887f0822) (w 0x2a2c43c881b0b06 0x16644018145090e 0x7740ed892d0306 0x1fa421081e703a6)) (q (w 0x160c2a741dd90f6 0x21ec0f381dd0cd2 0x77610984210fd2 0x20c44ff8ac302e9) (w 0x79e0d1848710ea 0xbc2201c5a105e1 0x27fc43e85490b46 0x79c00e83ff0332))) (q (q (w 0x161c01085c51102 0x21e424385910bbe 0x2b0c0b441e78b06 0x14140ec83ff0fd2) (w 0x177c43c840303ce 0x4fc2c885870b06 0xbc400a82a283cf 0x79c334813f028a)) (q (w 0x200a0f3c87b03ba 0x16242c588550a5a 0x1b3c04f82ac8807 0x5340fe87e90346) (w 0x22ec49588e10956 0x121c43e892d0ba2 0x100c43c89ad07aa 0x71409f887f0cd2))))) (q (q (q (q (w 0x77443d88751062 0x7540ef82c50042 0x2ac4694409f83ce 0x199416e88e11142) (w 0x8ac3f486cf021e 0x160c2ef83ff10f2 0x75404f85910b0e 0x4fc0f382c503be)) (q (w 0x228204fc1dd10f6 0x2ad42d081d90b8a 0x5141698b211516 0x210a0f3c587027e) (w 0x11cc32088e311ea 0x6b43f4842102ae 0xb4c54543d58332 0x21540f383d50807))) (q (q (w 0x160c2c285df10f2 0x79e0a285910b0e 0x12fc26081df13a9 0x51412f8d291516) (w 0xf5400a880287ab 0x1fa421085d111c2 0x206c0f3866910fe 0x21e40eb81dd013e)) (q (w 0x236c18a43d590f6 0xa0405e888101a2 0xb140ef82d9029a 0xf5460d81fd07fe) (w 0x21fc0a3813f10f2 0x77404f881b03ce 0x100a05ec87b03ae 0x206c0a280bd0b16)))) (q (q (q (w 0xf5c43240bd813e 0xf5c4da84ca81a3 0x2154440856110ca 0x307c496887b0b12) (w 0x13ba0efc42110fe 0x21e44d68487102e 0x108449685cb03be 0x7540ec81ad183e)) (q (w 0x79c33480bd0332 0x4fc0a2809f1036 0x27e0ee81d710f6 0x2f609f85291359) (w 0x1d920ebc22b12a9 0xd5a0eec743051e 0x206440d87730192 0x79e1a483c883bf))) (q (q (w 0xbd417c84ed106d 0x1dc0c889128503 0x100e0cc892087ab 0x6d40ff818711d9) (w 0x6e60dc8c188823 0x2142210c3af11fd 0x262255c88117fe 0x85438e4099886e)) (q (w 0x10de4d38878842b 0x2ca2260c4230e85 0x4443f344cb862e 0x4463f287f10fde) (w 0x2102296c62310f9 0x21f22a7cb5714de 0x13f22ccca1f06f2 0x176c00945ad836a)))))))) (q (q (q (q (q (q (q (w 0xa645b682950c92 0x158447345df8536 0x1926234886e8c47 0x328a233c46708fd) (w 0x206a34dc52d075e 0x1ade51987bf0bb6 0x1b263d580370fb1 0x2bba370c3b30725)) (q (w 0x2efc4bd47258192 0xca45bc89710366 0x623bcc085064e 0x21943bd877914fe) (w 0x97c2e680211032 0x24ec1d489f5061e 0x108c064840c8ef3 0xf2428e8d968f33))) (q (q (w 0x13ec4138385051e 0x253c5db8585091a 0x6419380851166 0x11fc35d869f0f32) (w 0x24ec1d485cd18aa 0x97c187881b0ee6 0x2e42193c02113ea 0x64193897b01a6)) (q (w 0x11fc35d869f0f32 0x8462a881b0ee6 0x27d4187825f0b9a 0x2f62193c93b0752) (w 0x1f4e01581b31992 0x1aec1eb869f081d 0x104c6ca845508fe 0x1f4c5de80d30032)))) (q (q (q (w 0x2142e680bf0056 0x1e223f2c25f061e 0x1e643c187850f82 0x1aec360869f0dfe) (w 0x2f1c2e489b508fe 0xadc102821b0bfa 0x64101820111da 0x4145de8329005a)) (q (w 0x17343f2812112ea 0xea44fa830f010a 0x1de612f87791276 0x220440b8a9b04b9) (w 0x21f42e480bb136a 0x349443d8bc7136e 0x86c10b82ef0bfa 0x23b415b82b9040a))) (q (q (w 0x310c01682030402 0x2142e68021020a 0x21dc49d83a913ea 0x32e41768b768fcb) (w 0x2a9c178481d8056 0x20fe0ff8627035a 0x34c19fc81d067d 0xac3e98bbd0052)) (q (w 0xc9c3bc87e512f6 0xc9e042825f13ea 0x1de60428bab1779 0x1de4004802b0c75) (w 0x21ca31dc11b010a 0x1de63cd877b0e4a 0x46c014833f1775 0x2c00780d3010a))))) (q (q (q (q (w 0x1e12014c25f0c76 0x1aec3cc8743022e 0x111c35889251296 0x3245af433f8ef2) (w 0x26d419f877d10ca 0x25141b6838111f2 0x6410088ed0436 0xd4c1878329005a)) (q (w 0x2cd219fc0f504be 0xaf465f8c0308de 0xc143ad821b036a 0x258c10d82ed0792) (w 0x273c1be81b511da 0x4145de833f1702 0x214014812112ea 0x24d44a787b48053))) (q (q (w 0x36a19fc02106d2 0x3d44bd87b518c6 0x1e4c1a98819152a 0x1d3c412881b0782) (w 0x86c10b825f0042 0xdf60ef801886d3 0x206c4bd83c101ae 0x80c02d8935129e)) (q (w 0x21412f85cd06d2 0x843a7821b104a 0x3d454a881886d3 0x34c1be43c98042) (w 0x1e4c1e083c912f6 0x97c2e683691036 0x1d3c10d882506a6 0xb45dd43698042)))) (q (q (q (w 0x804010833f126a 0x2141b481ff00b6 0x209425a854c867f 0xdf61d483c1074a) (w 0x642e6802103bd 0xdf41e4897b01a6 0xcfc40d874f0f26 0xd4c01483690402)) (q (w 0x97c0108085064e 0x169c0698ca28053 0x21443dc8c231a36 0x32240b08411058a) (w 0x20fc4d5820114be 0xc9e0108815108e 0xcfe0dc865318dd 0x21446aa84670f81))) (q (q (w 0x84c1768bf50712 0x212c4268205042e 0xdf612f80b886d3 0x1b4400c8a351081) (w 0x256c6b482c505e2 0xdf46aa847f0d7a 0x8440a85cd06d2 0x97c4218a1f0eee)) (q (w 0x4743298bd486d3 0x1e5c01a832705aa 0x8440a81b51086 0xc9c176833e864f) (w 0xc9e010881506d2 0x47408d864d11d9 0x2fd41688b73067f 0x8440a8b51170a)))))) (q (q (q (q (q (w 0x230c520885086d3 0x20ac0108815108a 0x157c42687970f6e 0x213c3bb828f119e) (w 0x22d41b48d4704be 0x287c193884f051e 0xc9e3bb88430ea6 0x214461084bf065d)) (q (w 0x173416a82d306d3 0xda21bec021102a 0x113453843698b9a 0x1c8412b891f0b8e) (w 0x12fc0ca859d17ea 0x157c24143c98b9a 0x15341d480e5119e 0x25f44e183690792))) (q (q (w 0x213c6a3828f06fa 0x97c3bb88430f2e 0x21021b4c3270436 0x6465180c908d2) (w 0x30e4313897d0da2 0x17341b480371aaa 0x97c3bb8843108e 0xc9c01088150436)) (q (w 0x6d402c81fc86d3 0xc9c10d89ab06d2 0xa60108029102a 0xf0c26684b70769) (w 0xc041838b0906ce 0x141437a87f480b3 0xb142a6854b09ba 0x10c419743078256)))) (q (q (q (w 0x12fc26e87f5051e 0x256c2dc85050a92 0xc1c1d4847f0d7a 0x1dbc2e682c50256) (w 0xa9a095c45d05ca 0x1f9c21187251402 0x1b4407a811d0032 0x1dbc09582f113e6)) (q (w 0x843ef87e90f1e 0x2f9a095c2e504be 0x11743b780c908d2 0x97c17287e90f1e) (w 0x2b5446643078b9a 0x16143fa8327851e 0xda617287f70ede 0xda400c83070fed))) (q (q (w 0xb9412f878f0fd2 0x1dbc1b480190846 0xb9412f87e90f1e 0x157c1478210860f) (w 0xdc646844d0fea 0x1dbc18386b905aa 0x8417287df0fd2 0x3245828be68423)) (q (w 0xa3c62985890032 0xb9412f876f0fea 0x28d45f343078422 0x1a7c18385850032) (w 0x1dbc2e68bd70d76 0x1d2c10887f30782 0x2f84172825f0fd2 0xb9412f87e90f1e))))) (q (q (q (q (w 0x1e3c193876e8423 0xc1e17287f70fd2 0x88c06484230221 0x1dbc2c281b10032) (w 0x160c176821d0fd2 0x9b43fb812b0422 0xb943ef83070fea 0xb943f1825f0042)) (q (w 0x10c453c89388223 0x4ae3f4876f0846 0xb5454585b7165d 0x1aec1a985a484db) (w 0x17f423e84870746 0x171422687ef0a0a 0x94c23785890892 0x9b40a281b1046a))) (q (q (w 0x1fa43f685cd0b0a 0x1b44178812b0fe2 0x9b601087df05aa 0x64064834d17cd) (w 0x844088812b04da 0x1f8c3b7878f0fd2 0x173412f82e50052 0x4462e682368053)) (q (w 0x84607a8b5d0f1d 0x9b601481110fb9 0x1eb2183c2eb13e5 0xbb440889831872) (w 0x25bc4da82c5172e 0x200c4058a170582 0x3c01087f9060e 0xe6420a8800864f)))) (q (q (q (w 0x10542a282f086d3 0x20442d38801058a 0x141462287ad006e 0xc1c3c885cd09f6) (w 0x200c5c680210ff2 0x4821bec5f50ca6 0x2f841be848b06d2 0x17345c685f5064e)) (q (w 0x200c3b880210ff2 0x23aa193c7910e9a 0x1eb41fb88111676 0x162420b8809138e) (w 0x33c1e583691272 0xd9c1ce83991002 0x10c440385cd06a6 0x256c36086ff101e))) (q (q (w 0x14ec35f88c10d7a 0x14742f943678ee2 0x13ec4e385050f5a 0x17342c4848d1012) (w 0x128461f4369901e 0x17341b487ff0b1e 0x139c40187af0ff6 0x46418e8bea86d3)) (q (w 0x256c1b383688233 0x14ec36086bd0dfe 0x10c43c8874d17c2 0x200c3b88327101e) (w 0x843fc848b0242 0xa413681110ffa 0xb1448c881086cf 0x285c160896f136a))))))) (q (q (q (q (q (q (w 0x1fe418385cd06ce 0x203c218800f0042 0x200c3b887fd064e 0xc1e014826d0222) (w 0xc1c3d8848b1b35 0x4443fe80210ff2 0xd3440043078052 0x2fc06b87ff0846)) (q (w 0x173418380810242 0x1e4440187fd0ee2 0x1ffa183c1110052 0xd4c1d3832916ba) (w 0x4744008b8d054e 0x1e4418380f5170e 0x1fe43fe87711006 0xa9e01480210222))) (q (q (w 0xa615380290021 0xa2028c00900a1 0x17f456f40298222 0x32ea153c3a30223) (w 0xa9c4a288f90702 0x8042538253057e 0xb545c281b518d6 0x5760ae8c0a860f)) (q (w 0xa52193c0ff10c9 0x264a1b3cd1f0bb2 0x265c11b4369861e 0x1d921ccc58706fb) (w 0x291a1cec7590bb6 0xdc0cc8a330cbe 0xf2601b8d70876b 0xd4c1538c2d0945)))) (q (q (q (w 0x162c4d4848709e6 0xfde01b82f1002a 0xac420ac0ff10e1 0x24ac2e583f70446) (w 0x81444f81ef0c7a 0xfde01b8d3705e2 0x1b9c4e4855710e1 0xd4c2438c9f09e6)) (q (w 0xa9c4d4858d1aea 0x20ec3ea85ab0b16 0x1e1c3b28205113e 0xfdc0348037002a) (w 0x542ed8d3705e2 0x89c1bb43f7806e 0x7ac1548519040e 0x1b9c32285fb0f8a))) (q (q (w 0x15242828c910dda 0x5dc298814d0316 0x1ad41d54227890e 0x88c087866710e2) (w 0x11544ee43ab904e 0x354511835310e2 0x89c1d58283023e 0x1f5444688270eca)) (q (w 0xb1410f858b113e 0x176c6ba858d0bee 0x162c4d48037002a 0x209c3d383b507ee) (w 0x541e4801d0bb6 0x8fa113c0370bbe 0x504005816501aa 0x17ec19382ac82cb))))) (q (q (q (q (w 0x288c1a984f30dda 0x8bc141423f8b1a 0x272c3328223127a 0x219407f83d7055a) (w 0x59411f8069023e 0xb1421b858d10aa 0x5401485f70b16 0x21ec13e881b006e)) (q (w 0x47c0e7893e82cb 0x4842c68050839f 0x13cc568852e80a3 0x36402e8c9f06a6) (w 0x4f402880bf0236 0x14653981cf07ca 0x17604080d513c1 0x162c43d843700a1))) (q (q (w 0x5945b682ff00ba 0x177c0de82270f3a 0xf2435b8029003a 0x9f41cc8037002a) (w 0x1aa41ac8ae280a3 0x2fc1878b590dd2 0x4841d38855193e 0x134027890500bb)) (q (w 0x20c43e188750076 0x231c02e404d8efa 0x1340f0805b00ae 0x1e743be88650eb2) (w 0x21d43e1883110f6 0x514025803b1036 0xda2026c13f028e 0x231c1d38861193e)))) (q (q (q (w 0x13c02d81e080bb 0x21c407f845500ba 0x1342ed88270f4e 0xa141e181c30096) (w 0x14a405e82dd0876 0x4fc0a38d43043a 0xdc00a8051028a 0x12e13e83990792)) (q (w 0x12c42186c90025 0x4e13e8029003a 0x12e13e86c9046d 0x302c4cb858b0179) (w 0xa6414e829b002a 0x1162026c21b0a82 0x1342a08399194e 0x1474323404d8436))) (q (q (w 0x161c51f8015132e 0x50409f89af02ba 0x86c2c58541009a 0xa4c28e815c809b) (w 0x13e10d85410282 0x9f4009804d0095 0x2c245278c8c8027 0xa644be8a170d72)) (q (w 0x292415f8b7f00ae 0x17dc4b38a3f12d2 0xdf416a858b1a5e 0x5413e80130d92) (w 0x11bc11e40138b0e 0x1360a28c348097 0x482028c4dd0a99 0x12740804057814e)))))) (q (q (q (q (q (w 0x366226847c80bb 0xa2080c26d0039 0x175c53a415d9996 0x6f617288ee82cb) (w 0x2dd20e1c5dd17ad 0x309401441cf8bae 0x8be61b8028844f 0x26fa119c2330051)) (q (w 0x175c1a342378042 0x7b609f81ec847f 0x2a2a136cb0b0051 0x150404c427d8b0e) (w 0xa0e4e980288133 0xa2149c6070051 0x247401442998d1a 0xc9e2ed88ca853b))) (q (q (w 0x1621a3c3010705 0x4fc02740598612 0xd662eb8a76809f 0x19a1b4c5d31231) (w 0x176c1974067820e 0x9e10c8026865f 0x2f721c1c00f0965 0xc00042d985b2)) (q (w 0xe0da82e08003 0x72170c0211685 0x1764534412b8256 0xeae17286408733) (w 0x2b62184c309068d 0x177454143478bba 0x19e03c8066876b 0x216cc14505b1)))) (q (q (q (w 0x1aec06c4001800a 0x3662af867c800b 0xc9a1e1c9c312d5 0x2d3c1d14327851e) (w 0x17dc5b643e59166 0x10ee07f879c87ef 0x1efc07f85970ad5 0x2db440d879d03da)) (q (w 0x4c16282db05aa 0x327c57e41ed90f6 0x1b9c2c688551296 0x7b42e4850509da) (w 0x2b3421b887b176a 0x219451f8b4d1a5e 0xdf400a80130716 0x26642ed858b10f2))) (q (q (w 0x12ec3d341ed802a 0x1d92224c68f131e 0x34341ae85db094a 0xd742ed838b0892) (w 0x1d245d884fa8893 0x2bc40e0804f07aa 0x302c14d80c7084e 0x86c5c7865f05fe)) (q (w 0xdf42c580130716 0x227c2248870809f 0x223c02787f50792 0x541be887f104e) (w 0xb5446240c78026 0x64c3ad88d28537 0x17dc14d82950cb6 0x162c02780c705aa))))) (q (q (q (q (w 0x31e12a888f06fa 0x121c2e5856b10c9 0x1adc43d81ef0c7a 0x162c43c82a50792) (w 0xbfc3ac8073040a 0x13c00e801306fa 0x173406385db10ee 0x2b3217fc255002a)) (q (w 0x206c32d8309147e 0x7b4009838b05fe 0x21dc027858b06fa 0x95406380150bb6) (w 0xb5414d83f685ff 0x95400a85db06fa 0x2db214dc2ff018e 0x542ed82ff0cd2))) (q (q (w 0x2ed44ee42ff818e 0x17dc162879d10ca 0x206c35b887b05fe 0x21dc027829b0792) (w 0x95400a837d0bb6 0xe2c06381ed089a 0x259c0b840138026 0xe2c1bc401585aa)) (q (w 0x4e2c38012809f 0x31e3ac88a917a1 0x23646ad87091b29 0x7b65b783b882e3) (w 0x1f2a12ac0730ecd 0x1dea14dc8d91b22 0x11fc2118d5b08a6 0x1c7217fc4010902)))) (q (q (q (w 0x2cd40ff430988de 0x152c693854686f3 0xdf65f8851f16aa 0x21ca1dcc9a11001) (w 0x175c68a43c99942 0xf5645086c90792 0x210c43d88170341 0x12aa1fbc8a110ca)) (q (w 0x109e42888a50792 0x2b32224c01b140d 0x2f2452b445986fa 0x11be569839088cf) (w 0x1082245c989162d 0x128e4388421851e 0x12ae4538d370b8d 0x102210ac2190429))) (q (q (w 0x2b841014409862e 0x13ec02e85028967 0xe8418784ac896f 0x6f40ab80690a6e) (w 0x255a1d0c3a90756 0xc3c1b944ad8192 0xdce1d183a506a6 0x133647681050d89)) (q (w 0x14ee0a681571541 0x1e022abc0130031 0x102420588090192 0x14610c80508813) (w 0x1d022cbc0a90481 0x38c20745a587ae 0x1cda071c3d716b2 0x273a207c0730416))))))))) (q (q (q (q (q (q (q (q (w 0x2a1455245d38012 0x177e1ae83908bb3 0xdaa2f9c50717f9 0x87c5bd405580aa) (w 0x26144f18a2a8beb 0x11aa2fbc1831256 0x12ba303c5ab0bae 0x26320adc31d02b6)) (q (w 0xc761eb8b571322 0x236446e845509bd 0x7940d444df8f96 0x6c07e80f9038e) (w 0x2c5c55284f10f82 0x262449289bd0dfe 0x141c23686bb0d82 0xe2c3a887630b32))) (q (q (w 0x7961ae875908ba 0x10c43aa85850ec9 0x11742eb87cb0846 0x177a31dc7430eb2) (w 0xba435d81e51312 0xe2c3b1859908da 0x1d20f2c75908ba 0xe4458b801b0c06)) (q (w 0x3f407c86bb1312 0x1d61ae8a9508fe 0x256c2218aed09d9 0x1aec35e8925137a) (w 0x1b444be460386ba 0x108c31387550c83 0x180c52a847d00a2 0x1d41d4854b0a0a)))) (q (q (q (w 0x31843a7821b0e86 0x1d3431d802105ca 0x1d1c3a8875d0026 0x11742eb85ab0716) (w 0x102a03ac1e50eb2 0x79634f894715d6 0xdd61b7837509d9 0x2082301c5d70e71)) (q (w 0x174a31dc823090e 0x2141018b79005a 0x197e0d181bc8cb7 0x2b32334c48d0a05) (w 0x19ca346c51d15ca 0xf442b580430636 0xe541ba833707ba 0x177c52c8487154a))) (q (q (w 0x17444f2869306ba 0x244a1bac8f30d6a 0xec446c43d19692 0x15c638985708d8b) (w 0x2eba373c4bf1679 0x1ba643e887b086e 0x124443388af10ad 0x9343b34491892e)) (q (w 0x3332126c7570eca 0x102a37ac8f311b2 0x8c50d440b8d4e 0x19fe33f84048047) (w 0x1c4e2ed85d71a61 0x1c76004807d0cb9 0x13f2392c6b5088d 0xf5c2fc445f88be))))) (q (q (q (q (w 0x35c06986848bf3 0x287c26a86068e6f 0xe2c2e685ab05fe 0x14e443e46078052) (w 0x21fc26a8599102e 0x16ac303877d0e36 0x12fc014838b0b9a 0x1ce66af88788a73)) (q (w 0x200a204c0290812 0x1aec20486070a72 0x1ac449286ff1296 0x16ac4da84430d66) (w 0x354090440987ae 0x14e618b8b5e81ab 0x131433c856f026d 0x30ac4d244c58986))) (q (q (w 0x2dc2b386288adf 0x311c07c8a130acf 0x108c0ae8311079a 0x1dc43d788050d7a) (w 0x1c641af83550f22 0x262417280730726 0x17344da847f0d76 0x304c0148c610762)) (q (w 0x159a0aec0130b56 0x292c07c8a130856 0xec44a6831308e2 0x57400c85891012) (w 0x1ebc3b887910726 0xb9438c8073100a 0x1aec49289890d7a 0xa463083b108fe)))) (q (q (q (w 0x16ac60985cd136a 0x2b5409a415d8026 0x17342c287f5051e 0x2fac286837a826b) (w 0x166c2b68a5d141e 0x62189c5cd051e 0x11fc35f88c1026a 0x26d40148c610762)) (q (w 0x1dbc3ee8c130b9a 0x28d42d5801302ba 0xec40ae87dd0ede 0x16ac60989b518c2) (w 0x2a6209ac0130052 0x1dcc0aec4230192 0x4c01087f907ae 0xbb431343cd88a6))) (q (q (w 0x11c419f82c088e3 0xf340da8b5118d2 0xcfe09a80290716 0x20243c089a302b9) (w 0xcfe2298013067e 0x226445e828f1371 0x23042c488090f02 0x17342c28a550d7e)) (q (w 0x16ac00980290716 0x1fe44c08772879b 0x209c2b084650026 0x62232c0210052) (w 0xcfe009833f079a 0x11921e6c0d713c1 0x299a232c4530b0a 0x843b98d8f0192)))))) (q (q (q (q (q (w 0x1fe422983b10b9a 0x119400c83170042 0x1d3c0098029067e 0x28fc1bc44658042) (w 0xde60da85e10436 0x11941bc807916d1 0xe2c2d5833f0942 0x11c219fc1350052)) (q (w 0x24cc5b98c6d155a 0x1e403f811d18de 0x4f203ccc69036a 0x129c0b581b91732) (w 0x1784476837905da 0xe2c0da8c6900f2 0x1c6c3b940798052 0xcfc03c881a8373))) (q (q (w 0x1e609a85ab0042 0x2aa219fc58307fd 0x1d2232c1d50de6 0x208404d87930762) (w 0x12fc53d882509aa 0x1e441180290b9a 0x363c22980130032 0x129e36880211036)) (q (w 0x15240ec8b191879 0x84c00980290716 0x26c2c188208a1b 0x129c2868825075e) (w 0x301440d84531b1e 0xa84368829f0032 0x208c00981350b9a 0x26e014802100f2)))) (q (q (q (w 0x77c253c5850031 0x17341d780130ff2 0x8440d80210052 0x86c690897c8a1b) (w 0x842d5850d104a 0x143604d8079026a 0x14c2c286e30c11 0x13741ff84650382)) (q (w 0x4c10d84d512fa 0xa44464881a88cb 0x12fc23288250a0e 0x4d4014809b0a1a) (w 0x26e01080791046 0x206c3c98d490b4d 0x119601082f1058a 0x1e441185070136))) (q (q (w 0x45c40d450d8042 0x1f04381891f0522 0x1434102874f0766 0xa401080791046) (w 0xa3c25f82328523 0x206c3b985490a1b 0x86c232874f0a0a 0x1fe409a8291104a)) (q (w 0x8404d88270026 0x640dc87f88523 0x4c01088270da2 0x111a04dc2910136) (w 0x24940d484430142 0x72437c807100da 0x1bec3e082990506 0xf8c3ac883106ba))))) (q (q (q (q (w 0x4d40f1802110f6 0x14c42cc89b500f2 0x6e62d580290716 0xa2c01984cf0bd5) (w 0x18d431c8621085e 0x2dc33941c98926 0x3c4079806d0182 0x401984cf0126)) (q (w 0x30419940938926 0xa418f86330526 0x144c09b85110002 0x3f403680488523) (w 0x3042f68beb06be 0x4dc14880b701de 0x1aec24980010126 0x90c0e481ab0c1e))) (q (q (w 0x1e0c10b821316fa 0x1f3441b87a30ec2 0x186428880791016 0x14f42898b530d8e) (w 0x1f04010813503c6 0x6e423f86c10dfe 0x166410285cd136a 0x4c014838b0a62)) (q (w 0x28d425340498b56 0x1e0c405828f113e 0x11fc36086ff0f82 0x8142e689b50372) (w 0xa41c585310b32 0x6ae03c85ab0026 0x10c46528585113d 0x1e0c0d580490393)))) (q (q (q (w 0x11fc36086ff0f82 0x1e42e682050372 0xe2c2988599136a 0x21ea024c5ab0052) (w 0xb3450641ab8392 0xfc050810302fe 0x13c429e85b90036 0x2a942218b630502)) (q (w 0x1bfc4ad8b170bbe 0x1af44c48925137a 0x173401086bb0d82 0x26d403c813503c6) (w 0x16ac1c585310b32 0x141c014835d0926 0x1a40cc81fe8207 0x1a4c4f285df09e2))) (q (q (w 0xe2c2988599026a 0xa4283835d0092 0x31401880ea8393 0x3f40858479140e) (w 0x2a9422185b90142 0x72430a86b30e5e 0x1f0c41881b9041e 0x11b43ac879d1006)) (q (w 0x6ac1ae85070206 0x1e401485cd0926 0x3ae2d58013136a 0x6c01f80a10351) (w 0x177c552844309e2 0x262449289bd041a 0x1be417987590372 0x141c2f989271192))))))) (q (q (q (q (q (q (w 0x78c2e6802106ba 0x14c42cc89b5026a 0xfe2d580290716 0x16e20d4c0790356) (w 0x141c0e4872f155e 0x6a407581ab050a 0x16ac4da80790b9a 0x40c01f40eb8092)) (q (w 0x17343be878308fe 0x14c42cc89b500f2 0x6a62d580290716 0xa4650380c51695) (w 0x28407e810b08f2 0x2a9422185b902fe 0x200c3e188310372 0x1acc39787590f3a))) (q (q (w 0x40c0e4846d0c2a 0xa42e6835d0a0e 0x3ac2d58013136a 0x1122081c4930352) (w 0x1a6406780a101fa 0xa42e68a950d86 0x1fac0388af28143 0x14c41f386790672)) (q (w 0x42c14840cf8926 0xd7c0678c4701f2 0x17a42f880a106aa 0x16cc16782cd02fe) (w 0x16642e685a712ee 0x3ac014838b0a62 0x1f3440584930352 0x26243638619106e)))) (q (q (q (w 0x45c35e895b0d76 0x40c43d87610f46 0x16ac00989b500f2 0xc601880408143) (w 0x13142b6833d09a1 0xa1c05a823f01e6 0x17bc36e85e908f2 0x124c2f18a070bda)) (q (w 0xf4c19e8ad68083 0x30422282cd01da 0x3ac07c8bed0166 0x20dc3e6880b0352) (w 0x2494363861f0c32 0x1d843d181170d76 0x26d403c810310f6 0x2ce05085ab0026))) (q (q (w 0xa41af80fd1529 0x3ac0598040819f 0x186441b87cd1016 0x14d401885110a26) (w 0x45c363860f0142 0x33c0d48761136a 0x1e408187a310f6 0xa41c585310b32)) (q (w 0x24a020c0130b56 0x144429a80410516 0x1b1c30786190142 0x1e8c43d8761022e) (w 0x40c40587cd106e 0x14c42cc89b500f2 0x16ac00980290716 0x22a020c1a901d6))))) (q (q (q (q (w 0x281c2f48479016a 0x60008a0f0182 0x281c4a685831129 0x227c17882c517da) (w 0xa14143828f0bd2 0x186430f89890002 0x1aec2898511041e 0x2d040678b530d8e)) (q (w 0x1e8c43d8761022e 0x202c3e68837110a 0x6a40758041007e 0xe2c29885990092) (w 0x4c4da80790052 0x30e423840018b56 0xa14147897d113e 0x190201fc21b110e))) (q (q (w 0x32461c801908e2 0xfc1198a0f113e 0x221c3b0889d0436 0x32020c013110a) (w 0x143c5e58ca90486 0x6b4278856b1842 0x86c2a081ff0332 0x26c03c81350b56)) (q (w 0x186a024c02906ba 0x143c2f48a3d050e 0x12444484790b4e 0x6c07a80f9140e) (w 0x2c5c2ef8aa500d2 0x4d401480cf0082 0x42d589b500f2 0x24944c486c70c32)))) (q (q (q (w 0x26c0e786bb137a 0xa403a87608117 0x2fb4024407580f2 0x11e458b80690036) (w 0x2014406880b1342 0x26244de808b05ce 0x73c36386bb0c3e 0x1e409a81e30716)) (q (w 0x33c00085ab136a 0x4c01480750762 0x16145d587368093 0xc3c07a83cb082e) (w 0xd7458b8aa50886 0x10c421180190356 0x24944c480290832 0x4c2e6847f0d76))) (q (q (w 0x17a423c8c768117 0x3e400d8515140e 0x2a54361826d06f6 0x12417e835500c6) (w 0x1b1c30f86c1019e 0xec404585cd08fe 0x26c4da802900ea 0x1262d5813500f2)) (q (w 0x494094856b0f99 0xbcc58b88368127 0x26f404980490143 0xec423f86bb1312) (w 0x1e401485cd00ea 0x1e8a024c5ab136a 0x1e2c3ca87450bce 0x28f414580f08167)))))) (q (q (q (q (q (w 0x3d407c80070c4a 0x177c55280690036 0x1e0998029162e 0x227c1368069107d) (w 0x10410d823306aa 0x202c443889d007e 0x4cc0bb81e3000e 0x8405980cf0066)) (q (w 0x24944c486c70c32 0xa41d8847f0d76 0x28400985cd136a 0x11fc04586bb1312) (w 0x2cc03a80490762 0x4d401485cd0042 0x16ac04d89b500f2 0x2a34204401b8002))) (q (q (w 0x16ac00989b500f2 0x21ec1a0802906ba 0x6c43e821b00f2 0x4d400085ab0136) (w 0x1a5c21f8bd2807f 0xb1423884dd10fe 0x1b445e6897d1842 0x21f410d803f0032)) (q (w 0x173400d880310ee 0x26c4da8079026a 0x6e00085ab0026 0xa1436884e5065d) (w 0x11c441f897d0f0e 0x7fc0d68c211952 0x1da4117821b00d2 0x1dfc3c187430f0a)))) (q (q (q (w 0x1e409a801b0efa 0x6e00085ab0136 0x6b44cf833f0545 0x16ac6108145027e) (w 0xcc003403f8026 0x28f436e831309a6 0x3d407c83390bc6 0x2c5c045806900e2)) (q (w 0x1e141ae822f044e 0x78c41c889d101a 0x6c2498001026a 0x1b1c30c86c1019e) (w 0x1afc46089251312 0x11fc35d89bd0126 0x8405980750762 0x26c2e685ab136a))) (q (q (w 0x1e01480790026 0x4d4003821b007d 0x6c25f809b00f2 0x21f410d8340800f) (w 0x400d84bf000e 0x16ac09a80790136 0x16ac5e48a548003 0x1a5c31140078002)) (q (w 0x123c003880310fe 0x4c00089971356 0x1e2d58341097e 0xffc4be81ad154d) (w 0x1c61c84d508e2 0x16ac1a085410026 0x21ec2ec8842800f 0x209c20a87a68037))))) (q (q (q (q (w 0xfe03e86848067 0x106092812909dd 0x6d422f8b350069 0x1c610d82008093) (w 0x13640b182190971 0x1e10d800680eb 0x5e203cc1b511d1 0x1f2a03ec13f0316)) (q (w 0x1354676408b889a 0x80425a83a48127 0x2ce5a480768143 0xd6a050c0a10a99) (w 0x178463880251726 0x150c55440b592e6 0x1e24000877a819f 0x34840308c2081d7))) (q (q (w 0x2c5a030c0130436 0x121c39140ed96de 0x2e8436f82a881e3 0x3ce11586590bf6) (w 0x3e6227845112c9 0x17743c380370f09 0x175c3c481038bb6 0x1be435d8636822f)) (q (w 0x4ce081877c8253 0x2c4403a8589004d 0x9e24482d90546 0x3d43b482270ef5) (w 0x94c09482bf0d06 0x81416a8783069e 0x70a03ac77d0f0a 0x19f4282844d0d02)))) (q (q (q (w 0x1d40da807905ae 0x814099877d0782 0x85c00a87430f0a 0x1dea03ac21b0426) (w 0x70c35d8925168e 0x1dda094c0f50e86 0x1db452682270342 0x1e0c3a181050ef6)) (q (w 0x1df43b480f5006a 0x27f412b867d128a 0x6640a585050266 0x4c05c8b070366) (w 0xb5403a82f1006a 0x24b4368858e826b 0x1e0424384ef0b96 0x14140cc8135004e))) (q (q (w 0x2e40a58b070f06 0x4cc03a82f1006a 0xe9203ac2d50026 0x47424189b7099a) (w 0x2dcc5228c7106d6 0x2dca099c67d05aa 0x2c3a09ac2d5020e 0x28fc09a812f02d6)) (q (w 0x6d415e8b990266 0x86c16a8c6b16e6 0xc3c2098b12826b 0x445de802f0192) (w 0x1d464f875b0072 0x64226811b020a 0x21f20a5c0f50026 0x21ec3ac88650506)))))))) (q (q (q (q (w 0xc3c06484130dea 0xe45de802f0022 0x46c0828075193e 0xc044cc80130032) (w 0x52c47c85050a56 0x15d410285991332 0x7d40fb81b30332 0xb5412982bf11d2)) (q (w 0x5409a80790436 0x259c1834079842e 0x7dc0fa807905aa 0x85c00a813511d2) (w 0x5ac5de40798436 0x27f408e81050402 0x2c1c0da81b3004e 0x1e417880130172))) (q (q (w 0x1e405c858f05aa 0x6b402640798026 0x200a03cc01300f2 0x1df205cc80d0bba) (w 0x16844884117822e 0xbc40a281d9183e 0xb54009804d03a6 0xff405280ba809b)) (q (w 0x2ee14f825c814b 0x6340c883f50b51 0x4d600a84831912 0xb5415f80a50176) (w 0x4d616a8134814b 0x5041278d8115e1 0xdc21c80a5026a 0x6fc5728462814b)))) (q (q (q (w 0x4d61fd8ba9001e 0x160c458832d0259 0x41408e811b0eb6 0x4d415f81b11592) (w 0x2a2c6448187031e 0x15d42de83fb002a 0x259c0098653014a 0x296026807905aa)) (q (w 0x18ac51683d713cd 0x21bc2ee8864826b 0x7410887e88297 0x61e00987e70256) (w 0x318417281091889 0x4a2084cc130f5a 0x108c6ca877b08aa 0x25dc3c241298a5a))) (q (w 0x1d7c516418d8e86 0x28d20c7c5dd12ee 0x21bc47883e50b32 0x4a40c6818f101a) (w 0x94c5050032 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,8389353535),(1,626470203840141374007291535531),(2,1855604551102242904),(3,8892384588656890847323),(6,8412526041763293757582),(8,12215246902),(9,183),(10,1139513522142937256),(12,14362787926),(13,579418202788067001072802578458),(14,11677450286),(16,516155),(17,114363102060679),(19,42041865983705430883306797249464795311),(20,639039),(24,82209907568657337927475207),(25,136351925075995),(26,1058449279075877039),(27,16980582641),(30,117570471080877648846643206),(31,74961038556363733322481784),(32,199018853261347),(35,247610677356250354299502420008),(36,9298240006267967332527),(37,1139531664219070610),(38,16980074669),(39,62128850083919),(40,1121528812326477993),(42,121509860958351),(43,846779544618819726),(44,132506923425997),(46,130304208887976),(47,85837127731351193309552651),(48,9298276038364058419375),(51,1026923531458699403),(56,132502896558222),(58,139100771704856),(59,1139543212648169648),(60,139102583742639),(62,8634125667475641458857),(69,995365892903338046),(73,76171514199766513923522731),(76,132505983983792),(77,102262970736703),(79,15704891488),(80,72845455409661261185933454),(81,1540348726412509251),(82,1139547609755205819),(83,103366643605651),(86,14832787611),(87,116010692018355),(89,1139543212648005808),(90,4888642615820090189410923829395631),(92,131953610203190),(93,9187577530382676279444),(94,9335169526511208628397),(99,747768376170919472065627414566),(103,72846525437937515333279914),(104,6443163731),(106,100615649869959),(108,139102986395765),(113,12617982821816877916185),(114,14295900366),(117,16911949848),(118,38689574240771459292643390),(120,109412398870107956376723535),(121,130872714015360478022664247),(124,117269494288334069109948482),(128,11677581358),(129,139096878751768),(132,8855256906177526095919),(135,11585037196439035723823),(136,1139539362612478129),(138,623996742093032377854448730280),(139,1056792),(140,1740992017309407211618714185540408982871948857367444209681),(148,1471373084697562198009016317921764441433118180705493704746),(149,100067235799086),(150,94018043199622),(151,98416089710726),(152,124804368777350),(153,76473561182726383914672303),(154,38218996594311908065840505496407498794),(155,14905419600110310195234),(156,92918531571846),(157,95117554827398),(158,99515601338502),(165,16107184218),(168,98416358219918),(172,9298240006262598221958),(173,13208332681419566800903),(174,29319845718422571830403097),(175,1932094273760083994),(178,1585335794821431325),(180,32644945196729962531840047),(182,574474002033364376239985836209),(183,38219666114402621502978175144194850951),(184,9298122853845125693502),(185,1035927981128999046),(186,19940691831599649017217128282678812719),(188,8633913992795529773222),(190,9335137971074227364009),(193,3416435),(194,1414234198319259698),(195,95667914203182),(201,1139543212648267957),(203,7637861873706175971470),(205,13651072556336153288754),(210,3187019),(216,8633923006042299809964),(219,1062978716488294539),(221,8707921672960638042284),(222,11142297321521979711530),(223,1053937981860438154),(224,1053944578930204810),(225,1585329197751697425),(229,307042983687451524422865059874),(230,4722848424659589251114),(232,131953073061937),(235,576493191587774490),(238,136343267500048),(239,6862765304006381617207),(242,1022573836776966639199118090262),(243,131955959668940),(244,34088149114895),(246,316946806011882599434980302862),(266,8892357563211104788655),(276,1080990361251618863),(279,32342344752903832729690126),(280,6510321680),(283,32340979549720044529565710),(284,851282596369686674),(285,102266796671155),(286,100067639189650),(288,102266796662930),(291,1661884893925785638),(294,13651725657996446285840),(298,1134975281120272399),(304,9150548929847785488473),(313,2329664114369027565817053497378587411927668030907139506205),(314,16643727388),(315,616566986052672832369568940239),(316,1053939631262097546),(317,15975362285431414972430),(318,1121499673859096746),(319,38689205305894383349358621),(320,199027308986435),(330,1116991675178483832),(331,6715177846115918135350),(333,9298086825048106795070),(334,31133418919791602235334678),(339,76473192099207977528336526),(340,1414163272303001642),(341,18136064262251954405949466),(342,1414163272302936090),(343,579425459516324627911827079302),(344,1414162721943142426),(345,1116958684795871261),(363,1139540460647653546),(364,9335169496821374828717),(368,318535037263425290461711342374597652078647),(369,111230326070596804926980143),(372,34156102444244244965580829),(381,174242186203510611177307076387051456184354),(383,12987642805372876152912),(388,9335079442970366541992),(389,2072805),(394,1135043451982168124),(398,27808651554922486080708630),(400,846849518089044367295929499720),(403,36574286124867380446683161),(408,72846340956976084891861126),(410,1612347497450889254),(415,9187298300608306823336),(417,1035947225669755014),(419,4169401058206027399182),(421,1117024664621293736),(422,38689205305894383684657174),(423,9335151511563211866289),(424,8006855299227750350983),(427,38689205305893833459048470),(428,563003285641347101),(433,1116996623987441784),(434,12175328513094859710491),(435,9150666023438097121409),(436,4612231007314788417596),(440,102814740168732),(441,62871780211568963568205911),(442,174242352377299921535678531524588044828686),(443,13318999609771288756258),(444,9298217485518434066574),(446,72846451628441024945823924),(449,1058448728984338571),(451,12987588805058301198399),(452,9335174029561348718773),(454,70730646945142892467445960),(455,1504246261309063238),(456,1504246261309063182),(457,1504246261309030414),(458,1504245711217672206),(459,4722848421910810181674),(460,4464621029226359275576),(462,16644055056),(464,487334531986583714675317283691045404925994),(469,4722830383870988599310),(474,508960090113040446),(476,100953939941889616323723278),(478,117269494288329120636485649),(479,188030850195478),(481,1116995524140351661),(484,1135035757279961163),(486,118209983398023),(488,1139543212648366268),(490,1135035762783297611),(492,132502963167313),(495,1878064822395527218),(496,14161617042),(498,8744783628215493673102),(500,1116995522328051832),(503,127243722573444371188432916),(504,130307833176253),(505,9335169510015715664027),(507,76171182126832587536580650),(511,8486322025807343861928),(513,423399674866911210705611251726),(514,74962293200719307437891782),(517,1932092624492707862),(518,1540279456911376406),(519,279805581928444819058503049233),(520,1058448728514699406),(521,38689205292383034577305622),(527,76171514159224220397535412),(528,36574175471427284128686105),(531,100954604177827252956790798),(535,123314123386405014953541657),(538,76473450479738993235148974),(539,128658296299616),(540,139104597409979),(541,52782665523227),(542,819754099772031030),(543,118205889552480),(545,1558296054712647754),(546,1558296054712647706),(547,1558296054712582170),(549,1558295504352788506),(556,76473450479740095229968564),(560,126450682781723),(563,74962256181074287909371966),(564,38689205310399632647053334),(565,106394770402106482864431191),(567,1634850650502807566),(568,1026924631440089256),(569,38689574294818503111663663),(573,1585320401323098192),(574,1585337444088905816),(575,1585337444088905808),(576,1585337444088873040),(577,139104597213372),(580,1917155),(581,15237492540077366698054),(582,1859799),(583,74962034941786029345333386),(584,24832032869),(589,16175112400),(593,614052415440418907455498936345),(594,12322861933837510909966),(595,16711598166),(597,9150684059826570363000),(598,93694961032858202682998809),(601,7637758287067730985106),(603,1058470170803470504),(605,12765583798203610259485),(606,1121528810581229622),(608,53332287348752),(611,2454431560583041301546289728946210),(612,13208413748962376736809),(613,12618036867212570648598),(614,71031734548770148404281482),(617,13282196226605859799080),(621,136905037275306),(623,927811898492780606),(624,616567892894588971334980010152),(625,1117020816129196200),(626,14362288217),(628,941322697374892094),(629,63145347830456800377835441619514777626),(634,4722645736286467702806),(635,38690090772127368446664754),(639,71032804635589902595661994),(644,13355924651156800397354),(646,70424393541501789300531217),(651,68915671633582329186009230),(652,891425031574052344718489354278),(653,874061839212780170770870108223),(662,131955757547609),(663,1540348726748053526),(668,31133234465861663954911254),(669,6272532552837344190503),(671,4722875446807511941168),(672,16175112368),(679,12618608887587232473110),(682,59489889650501379327996156581272477718),(683,1753174),(692,123617277268590395438465058),(695,102266796621887),(696,15053101676479338151988),(701,74962440806199844895621327),(702,932341339932147846),(703,136355885252788),(704,138554908508340),(715,102266796662935),(716,16107814993),(722,38690090862201561695051801),(726,1062978719843836079),(731,1085492866602901675),(737,255044967790932804962105868305),(741,3416427),(743,1058470719552610473),(744,28455206974),(745,8634008580482332213383),(746,4612194984014522073136),(751,12322906976431257542670),(752,1058448728581857422),(754,941364485729673359),(758,14942159955973048975366),(760,15089887040847405711394),(762,132506654998697),(763,1032518465439075042392178876442),(764,319416036445043146317512499222),(765,3547451),(766,130307833077937),(767,14499591230488700059682),(768,1085497266394464432),(769,4612208495364301094974),(770,932341891634348167),(773,1414163272303042602),(774,3514641),(776,227056936566834),(777,38690090862199910749888537),(779,3514649),(782,3416349),(783,3547421),(787,8412566580757278351528),(789,576524529481269298),(790,13872496542763753201720),(791,1135020364117319761),(792,1666385743700254775),(797,1053968769124950074),(802,3547439),(803,72846488553454369823391887),(804,594249908615717772343405895702),(805,16616688722534109170631126697411428358),(806,8523238031402606968974),(807,35062833747485956266975279),(809,2040035),(812,3547447),(813,8634112168222034092202),(814,69520134529876093897367686),(815,91277847448039477437923375),(816,113809789468807),(820,129207046324394),(821,28992077886),(822,1040445325188653191),(823,1035908187906162790),(824,3187015),(826,623997044324275582642374926505),(827,118211392782471),(829,76171182131347188388061326),(830,139104597278907),(831,614091105900292577526661374150),(833,27717009470),(834,1116972981198831736),(835,11437733460926311882774),(836,262473514573395310948597170186),(837,1053922586415644778),(838,9335137998015014084814),(840,2744631),(841,3481935),(842,3514703),(843,136345884762167),(845,8855401038957050011729),(846,563003285842886718),(847,3383639),(849,1396148323836420118),(851,3514711),(854,14020088508102268911676),(855,2842935),(858,3514715),(859,9150639005139001679915),(860,1139543212648267963),(866,4722803380417313882129),(868,132504976629838),(869,104581381609634144050708506),(870,104580754384287047483056154),(871,4722848401019082522671),(872,14429921343),(873,2454451368833296762613055762251793),(874,1085497268072218825),(880,12322933991431280402446),(881,96768768565387),(882,2973999),(883,1612416773058781282),(884,109417084915129658790117450),(887,134702389682331),(888,38689205310399632647053338),(889,1121528813870096557),(891,963884131925835915),(896,1116992769656299574),(898,8633913992245169840270),(899,2616718072093635375570738139750442),(900,563003285104476189),(905,1053913238821748833),(906,11585118278274758623261),(910,8486434621845811880075),(911,132505983885488),(914,1932094823784333338),(916,1116963082506813502),(917,8633918497494601515146),(922,4612194984016132833342),(924,126450683027543),(925,28186771518),(926,134702792351920),(927,38689426666823268199686206),(928,38690090862199362336251929),(932,1139543212648112304),(941,1810633),(943,1035927973007777808),(966,9298244509316563935374),(975,98967590600732),(981,136353267327054),(982,1080963977804906559),(984,819735405792378934),(985,1116991675178483841),(988,927821796849270862),(989,932341341542989959),(990,963869287847886934),(994,3449191),(996,16644055130),(997,576514084792107070),(999,262474119589653374185372729350),(1003,9298244509318174343337),(1004,138552290582606),(1005,1135006073687965820),(1035,1135039063197065312),(1055,75264044828578176767950990),(1060,8855473083357954695207),(1089,100949106403997718168084494),(1097,9298276004824792498293),(1104,16913399937),(1108,95665095704625),(1109,12322934001327489499206),(1110,1139543211641364653),(1115,579425458483194313162786996271),(1116,2941231),(1117,1117019159009239136),(1118,136354877718617),(1119,136355548889177),(1120,3449209),(1121,76473708774696121416507574),(1127,4464634536726706651192),(1128,4722780864068645797914),(1131,576514084792041534),(1132,576514084523606078),(1135,1585329197751664657),(1136,3481959),(1137,4722848424659320815654),(1138,4464634545523806371902),(1140,134702725243050),(1142,1058448728514674830),(1144,131948912320605),(1145,28723642430),(1147,563016479780880440),(1148,139104060407995),(1150,7969961829222340280455),(1152,1711436585998450748),(1153,18136064257745605194104854),(1155,11811659833),(1157,4722645736836559159318),(1158,38690090731581227435180057),(1159,96768768655499),(1162,1121528814205984944),(1163,1139543212648317130),(1167,3514721),(1169,3449143),(1170,3383643),(1172,2842939),(1173,3416379),(1174,27918336062),(1175,124806650757288),(1176,1134987379708313724),(1179,8744810635517526139046),(1181,114363102478511),(1182,3481903),(1183,657604169670852686),(1184,78621524475950),(1186,128657693171867),(1188,16980418780),(1189,3449175),(1190,12322888955985366491143),(1192,4722830383871055749134),(1193,21435890738124688538264389997746659345),(1196,2892119),(1197,3416445),(1199,153521189446297461233054695446),(1200,27717009467),(1201,113811266068650),(1203,16980418748),(1206,139100771729562),(1207,139100771664026),(1208,102814740168794),(1210,102816082477195),(1211,4169450602750334599185),(1212,4612208489316382900253),(1213,113811198787734),(1214,132503769120943),(1215,2580791),(1216,36574286124867379909812249),(1218,1414163272303042586),(1220,3383631),(1222,12765561280206010277917),(1223,3416411),(1227,16913465473),(1228,16644964481),(1229,136351656714294),(1230,576524530555174974),(1231,102816686661805),(1234,12483674158),(1236,136354877939814),(1237,102816149790859),(1240,576493741612089370),(1241,132505715417264),(1242,2064477),(1246,3383659),(1248,127007553347719),(1249,136351858475181),(1252,3449203),(1255,8634008580482332213386),(1256,8634044614224938877063),(1260,132502963200105),(1261,76171219020309195453202601),(1262,27808651491857247890653213),(1263,131953543487662),(1266,3481963),(1267,1035927975893524519),(1270,968387732895285383),(1271,2170465435547780508135207559380998),(1272,4722911475605067776056),(1275,139104060407989),(1276,37783101309046415067316241),(1277,76171219020335036056862892),(1278,102816753819802),(1280,113808983547975),(1281,103915594293390),(1282,4722803382066648408093),(1283,14351864145614343323654),(1284,8053899350),(1288,2028404384168011861222355525255174),(1289,2028466290842674116885172300431366),(1290,4722780864068981342234),(1292,2941243),(1295,131955220553809),(1296,18740564079058214757646358),(1297,8486466158039661658246),(1300,4722875449006535196720),(1301,13651113082135461191735),(1302,4722645732437975711782),(1303,102815948423322),(1304,1135039609732268201),(1306,29319845736439720259805209),(1307,96218677321870),(1308,13872496542762679066649),(1309,13208332681418425950255),(1310,10335928343),(1311,1884387),(1314,129207784136843),(1315,1139543212648317098),(1316,139100771729578),(1321,12987624833857400610908),(1323,106394622792125096169054300),(1324,38689574245281106435366974),(1325,4612122917624525439038),(1327,136901815558313),(1328,132506990739625),(1329,576493741612130330),(1330,13356005721448725102666),(1334,38689205310399632647012378),(1344,12987642871350889021537),(1347,12618036865013211848726),(1349,846779546498138282),(1351,1035930177266040893),(1353,8486466158589753508040),(1355,13208413754460270772294),(1358,11621863147636018077725),(1359,129758143275051),(1361,80273610948701),(1362,12765628834750780792858),(1363,9187505471139035340972),(1364,8597218666330316988586),(1365,1062978719843991756),(1372,15827788350986566361114),(1375,114852675792873177769017395),(1376,129207784521837),(1378,12618009843415447429145),(1379,792729753094414482),(1381,4722848400468722704410),(1383,4237315833064222388369022851401518292576829506),(1387,2535581007851665260734022372622370),(1389,15385161086953331720252),(1390,1085496718383251629),(1391,139104060317884),(1400,139100771778736),(1402,103916064104594),(1404,842273197286178962),(1405,9298244509318241714379),(1407,70729097265498520244568235),(1408,38689205310393034637189134),(1409,132506721296433),(1411,846779546699481258),(1412,1085496717980852429),(1414,1139547609687875765),(1416,76473708756678421285077164),(1418,109416679050699346069479466),(1421,3394610785512998912022),(1422,1558296054712688714),(1423,76473708756678421285118124),(1425,8486479672687237652682),(1426,8633923006042031358099),(1427,1558295504688332826),(1429,37783396411922746180034585),(1430,139104597401773),(1432,1666400588180938805),(1435,12766142253354638237722),(1436,127005338452137),(1439,132506990731433),(1442,102816485294234),(1443,1558296054712688666),(1446,1139547061341618381),(1448,1058472918575866025),(1450,1062978719844016334),(1451,1540281106246066198),(1452,1540281106246066246),(1453,1932092074401251350),(1455,3394610784962370650134),(1456,1558366973212639258),(1458,118209245298823),(1459,1666400589724794962),(1462,98967590600800),(1464,98967590600728),(1465,1058449279075868826),(1468,8486322025257252274310),(1470,1053941280395296874),(1471,1026919682631098536),(1472,114363102445743),(1474,12550791341),(1476,1058470171071824010),(1478,819708464468508697),(1481,1049465169229701254),(1482,1040428282691272873),(1483,851283146125410358),(1484,103366643761299),(1485,96768767614991),(1486,4722803382066648432669),(1488,1396148323836420134),(1489,96218677100583),(1490,70729023428980979902242951),(1491,1630433364417462314),(1492,134702389682322),(1493,842273197621723275),(1494,15975159617400802197518),(1497,98416425255046),(1498,113256879095883),(1501,1053956125547159690),(1503,118207634554970),(1504,4746653355894328173782950527434919),(1505,7600864798369482096774),(1506,1053944573828915243),(1510,132503702012077),(1511,6936818046562150334610),(1514,76171182131347188388020378),(1516,117659959222411),(1517,1035927976296177703),(1519,16912228445),(1522,1040445325121503367),(1523,100067235807295),(1525,16616688715103144019930474951534026758),(1528,129207784546474),(1529,12322888959833724805134),(1530,927840490828922958),(1531,111225898279992691517685777),(1533,1085496717980573866),(1538,6863008549519725232191),(1539,98967590600794),(1540,102266795933759),(1541,8412526042313250930856),(1544,837768498281513018),(1545,100067235856447),(1550,112443752373287389384572978),(1551,1139547061005811892),(1552,9298244509318241452204),(1555,99517547561103),(1560,8486430115490425069607),(1564,9298280541963685331113),(1565,842269349196808334),(1569,85221144526906),(1572,136345952133148),(1573,136345952141401),(1578,12483010618),(1582,1139543212648366256),(1583,8486335539904828006570),(1584,100067235586064),(1587,98967590600720),(1589,9335151511563211866284),(1591,8670987641421523443850),(1593,1053969871657287846),(1596,96768768532615),(1598,38689574240771459292577806),(1602,96768768688143),(1604,1139547607473193129),(1606,1139544862318485692),(1612,1035926881885814886),(1613,1116992769119412278),(1615,16644751449),(1617,963883576465236046),(1618,128657222615129),(1619,139100570378413),(1620,128104850071694),(1621,7932888164652555518086),(1622,1053956125748215946),(1623,9150620988537844391975),(1633,103370020585549730922618902),(1640,10334953487),(1641,52781860118543),(1647,1396207697665654839),(1648,1914089222441812010),(1649,12987070839973862924305),(1650,932341891634380939),(1657,113811198189643),(1658,93698245062271104039977015),(1660,132503299317935),(1662,9335137998015349260457),(1665,12765583798204147130397),(1670,1117005965338992655),(1671,960671695881713977011655163933),(1672,1693423836756484184),(1673,1103507265045233832),(1676,4612122917624860983358),(1679,1080962878159519856),(1680,9298244509318241558704),(1681,1135035756072149085),(1684,13208350699117684908079),(1685,13208918154320001032239),(1687,16980517037),(1690,139103456174248),(1691,1139547057851531384),(1692,1139544862251368629),(1694,8855491099955487432747),(1697,139104395657389),(1698,1139543212648358057),(1699,1117005963795832910),(1700,1116994968679555130),(1704,1135043453861503065),(1705,1135043453593067613),(1709,1135024762163830873),(1712,113255737843727),(1719,76473450479738993033724076),(1721,9298212957725321977899),(1726,1135039612953878697),(1731,102816686710960),(1735,963872581348958266),(1738,117654254460956),(1741,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2514689 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xf944218599081d 0x200c3ac887d10f2 0x160c0c381090252 0x15cc01b8019023a) (w 0x259c0cc85050cfa 0xafc00a8c89040a 0x1e402681b109f2 0x2945868a8b11f2)) (q (w 0x210a094c2d50026 0x200c3ac887d081e 0x6362cc87e910f2 0x7bc0a583df0c79) (w 0xe2c0148101026a 0x88c0908bc300d2 0x3c05385830032 0x4a45d482b90016))) (q (q (w 0x2a2c6448199040a 0x19f4586855f002a 0xb540098037014a 0x2032052c04d00f2) (w 0x2022080c7850192 0x163a094c7ef05ca 0x36209ac013014a 0x94c63540d9889a)) (q (w 0x1f2a0c7c1b11622 0x1e444cd880308aa 0x29464d80291002 0xfba0d0c0130032) (w 0x101c50980b70ac6 0xd5c18c83110186 0x1ebc00c880108aa 0x203c24086bf100a)))) (q (q (q (w 0x120435d89890726 0x120435d8989094a 0x1e44401899b0762 0x1dc405280191936) (w 0x1e400987dd00e6 0x176c24040b78342 0x4c05b874c8187 0x6861878c72816f)) (q (w 0x9ac32b86a7081a 0x6a667e81b10446 0x11a2045c08b0611 0x1e6c2ed85a501b2) (w 0x1433e40d98f4e 0xa3c309855f03ca 0x4b2002c34d10e2 0x25bc4b6807b046a))) (q (q (w 0x11144e080f506e6 0xea41d8898f0f56 0xf5c5ab8a350d42 0x176c3b2887108aa) (w 0x2f9c00241ab81b2 0x4c06c81ab069a 0x1da41a6877a800b 0x1ae2002c0050206)) (q (w 0xafc0d880f516c2 0x19644c7826b0446 0x219435486a107ae 0x1460986970a5e) (w 0x13403c82d50032 0x327c05b81350026 0x6842094005814a 0x6240d485cd1826))))) (q (q (q (q (w 0x33f417883a9050a 0x5410f85f509b2 0x1e416a8019000a 0x4d405b8013009a) (w 0x17d2002c0a5193e 0x6c206cc10309d2 0x1dea045c9670116 0x94c15f80f50de2)) (q (w 0x22c35c8c8d089a 0x40c17280d9002a 0x14064877d0ede 0x1e416a8019193e) (w 0x4d400980a5009a 0x8c423e4005816e 0x324297408b91be 0x22c47840d98efa))) (q (q (w 0x1a9c48f80d908fa 0x61c17288f28207 0x19220c3c2d5057e 0x40643e810111e2) (w 0x1f3a0d0cbe70e51 0x32c3b5876901fa 0x2b14536855d019a 0x6841eb8b570146)) (q (w 0x21c2051cc9f0032 0x156c1eb877b1472 0x28c226867d0abe 0x128404586bb0d3e) (w 0x1340c784e7026a 0x1c3439082d500f2 0x266408080b70206 0x6400280a5193e)))) (q (q (q (w 0x304c27b404d8026 0x88c02680a390fe 0x1e400c8103030e 0x266464f80b70026) (w 0x120a026c005014a 0x17745e240a58afe 0x269435b80371a7a 0x21ec2ee8712816f)) (q (w 0x40e06485f881fb 0x4d616a83891515 0x2dc40d85d71ae5 0x2de07e81a303c6) (w 0x61e0a282d304f9 0x554116822513dd 0x1734137826b029e 0x2db42eb87da831f))) (q (q (w 0x228409a89988343 0x2dc0cc81358026 0x21e42eb889a8353 0x20f42eb88308357) (w 0x175c43a41b3806e 0x9142ff41b99122 0x9c40c085190dba 0x226c0ab8d29090e)) (q (w 0x4942e6818f0b06 0x164429880fd033a 0x6060d480370372 0x55c0c7c5830355) (w 0x160c4cb41c9932e 0x1d9c2eb8758839f 0x83e16881a083cb 0x200c4cd85d70979)))))) (q (q (q (q (q (w 0x2a946b042118026 0x1b5c32286b503e2 0x105c18784af0db2 0xfd43648157090e) (w 0x162424182a71352 0x94c226894507e6 0x87c10e80150612 0x6a410885cd040a)) (q (w 0xb544b38a4901fa 0x46c08e80f5009a 0x2dc0cc899712de 0x46c5838af08237) (w 0x664009899705aa 0x2c1c178411b816e 0x68210cc013056a 0x2f0a113cb45145e))) (q (q (w 0x2c00784dd13f6 0x8645178af9044e 0xdc05b81e30332 0x86600981a90236) (w 0x602107c2d3041d 0x1aa4352865911c2 0x3240d9887316ae 0x10046ad8211022e)) (q (w 0x175c0d4811b006e 0x9bc35784448303 0xaec5ed828501ea 0x21941eb858305e2) (w 0x86461c820f136a 0x32405b80130b9a 0x84408d8037022e 0x8660c081990352)))) (q (q (q (w 0x12bc22180691401 0x24f447086b503e2 0x89e2e686550cae 0xaec4f780171885) (w 0x9c41458223045a 0xf5c21b822704de 0x6ac4da88650486 0x8740e481cf0342)) (q (w 0x86410282ed043e 0x6e40d980b70b9a 0x46c01b81170192 0x3f40d181a90422) (w 0x14e200bc1810332 0x6ac4da886507aa 0x60400b87d9039e 0xdc08b82110192))) (q (q (w 0x4c25381a90236 0x22e469440178236 0x175c40840b7837a 0x6208dc0131006) (w 0x15742578585080e 0x18f40c18013090e 0x18fc49182710f8a 0x6060ab85cd037a)) (q (w 0x46c0c1c0c9022d 0x6ac0c0811a8353 0x81411189970b06 0x28f407a81128393) (w 0x23404a806908ee 0x37c06e828b17d6 0x1f543d380c1018a 0x45c0ee883b111a))))) (q (q (q (q (w 0x183413486970bb6 0x18fc321861d1246 0x8142e681eb0c7a 0x90c00980371336) (w 0x55c2c489a8811b 0xdc4cd8223011a 0x4c00b80fd0392 0x4c0c1899a812b)) (q (w 0x1ecc00980950032 0x5c07e81c9006e 0x54204ac21f043a 0x4c03482410b2e) (w 0x3ec07b8a1081bb 0x24ac08782b10592 0x55406e81ef0c7a 0x20ec11185cd029e))) (q (q (w 0xdc41387d5111a 0x37e2e6895e81bb 0x90c07e80dd0f4d 0x4c01b899b01be) (w 0xac206ec0170446 0x24ac077810f0216 0x9ac32b86510c2e 0x1a5c3ce8117193e)) (q (w 0x13406e85db1036 0x266c10282230b9a 0x72401b87b30026 0x87c10e801701fa) (w 0x55c4d48589012a 0xdc4cd809501be 0x5c00980fd0392 0x344a04ac2050446)))) (q (q (q (w 0x25445040dd893e 0x2ea4007827881df 0x4c1a783891516 0x42c4ef823a8217) (w 0x2540f180131332 0x2c9411e409581de 0x93c009823b05b2 0x42e2c2804c81df)) (q (w 0x93c009823b01de 0x3be04a81e305e2 0x9a432a88e11a55 0xa1411185cd02ae) (w 0x9a432a89e5162a 0x46c2e681ab02ae 0xbc414280fd1142 0x3bc00b8223012a))) (q (q (w 0x25607789970b06 0x4c077c2d50475 0x176c413410f84a2 0x175c41441139036) (w 0x3bc45041519036 0x9c2077c2510026 0x7262e6823719a2 0x265c6be86f30341)) (q (w 0xaa44bf81c8839f 0x4c11c81510156 0x72608d82c50446 0x83c108c21f1871) (w 0x73c0d581570392 0x3bc08789970236 0x5c04a825101fa 0x3be1088996812b))))))) (q (q (q (q (q (q (w 0x238469484bf1a41 0xbb411582a90cca 0x46c16280fd002e 0x63c077820f02a2) (w 0x12b40a8410f932e 0x17342c281b10032 0x45c0a280950026 0x6f431f892302ae)) (q (w 0x8140f185830356 0x43c4cb829f05e2 0x192a0c7c11b002e 0x1bc03580c1024e) (w 0x19640f9826f04d2 0x34a410486d90c8a 0x6cc1428117016e 0x71410e82f103ca))) (q (q (w 0x13740d581a102ae 0x5c2e684bf09aa 0x46c0dc899701fa 0x542035c18f021e) (w 0xa1402e8175160e 0x87417885490366 0x160c0d580ef0342 0x4c087818f00d6)) (q (w 0x46c0dc80fd0a62 0x1e72035c9970b22 0x182a037c7a90bae 0x15e42e340b79256) (w 0x149c3d9830d05b6 0x3be4a480370a52 0x152c4fb81db0f65 0x5b2087c0370b92)))) (q (q (q (w 0x135c192854d0912 0x4c2fa810f01de 0xcd450c82a8821f 0x44c162816d8456) (w 0xbc44d48bdb031f 0x12fc0ca84d915e2 0x87c00980371336 0x7260b48112838b)) (q (w 0xdc4cd80fd05aa 0x73e282801300d6 0x26a40e781b10391 0xa3c09f809503c6) (w 0x1414009899b022e 0xdc2ed81c50a92 0x87c00b806b01fa 0x44c2fc8864838b))) (q (q (w 0x640268c9f0192 0x176c14781c50b12 0xdc08b80131336 0x17e443841c580d6) (w 0x21c20e4c4a11412 0xaa433386a716ae 0x72414282f1058a 0x327c06481130456)) (q (w 0x12842c48a09009a 0x45c01b80131336 0x27945d341c9843e 0xaa425f86650a92) (w 0xb8417882c502da 0x87c29884870456 0x20ec009899b01fa 0x6c20b6c037111a))))) (q (q (q (q (w 0x5b408981cf85aa 0x7140e489a9195e 0x5c0f18013027e 0x5b60358037012a) (w 0x193a0e2c8ad0361 0x12ac2e4855f0a0a 0x34dc009899b0b56 0x44c07e89a9006e)) (q (w 0x2540b68d37038a 0x726035803703c6 0x43c2e483c501dd 0x1ac01b8d370392) (w 0x26a20e4c16d0d92 0x157c1e2864f021e 0x27dc2e3850501de 0x3f404f87b305b6))) (q (q (w 0x1ac01b80131336 0x7242ed816d0d92 0xc0c1a2867e821f 0xa3c2fc41c989c6) (w 0x266c08b8c9f0192 0x1eca108c0130032 0x44a10cc2dd05b6 0x5b410c81c5021e)) (q (w 0x1ac01b809503c6 0x5a40e48b02821f 0x176c1478877116e 0x1b24009899b01fa) (w 0xdc4d482a5022e 0x23406f41c580d6 0x350c17887b3040a 0x20ec4468175050a)))) (q (q (q (w 0x16244d48157038a 0x86407e8531002e 0x1ac01b899b0456 0xc743d3408d8026) (w 0x640648c9f0422 0x1f24009899b022e 0xdc087844d011a 0xf0c0d8408d80d6)) (q (w 0x78c009808d0226 0x1ac01b8219012a 0x71669781b0811b 0x2b7c5788157031d) (w 0x152c25f81951352 0x4c4cd8a61167e 0x1f220c7c21f006e 0x162400c8c9f0206))) (q (q (w 0x44c0b481171352 0xfc417881b1050a 0x266c07e818f0a0a 0x87c09f80370026) (w 0x254035810f011a 0x152a046c1e3002e 0x1cc1ce410395be 0x5a623784f0821f)) (q (w 0x121c0f986e509dd 0x1f220c7c5cd02ae 0xea40b481c986ba 0xdc07e808d002e) (w 0x63c4d4416980d6 0x4c4cd80fd002e 0x13c20c7c06b006e 0x7bc31e85cb0392)))))) (q (q (q (q (q (w 0x173426b854d040a 0xdc07e808d002e 0x7260c7816900d6 0x3bc00c844d1639) (w 0x7bc102854b0b12 0x1bb437586450d6a 0x4c2e6835d09e2 0x3f404680170f92)) (q (w 0x7240b6806b006e 0x62077c169031e 0x113422183d70b12 0x1f241ae80130b92) (w 0xdc10c80fd006e 0x6c4383811282d3 0x26a424385c50abe 0x3f404a81e302d2))) (q (q (w 0x18f44c780131336 0x5c2e6820503de 0x43c0778505043a 0xdc0b68219011a) (w 0x1cf43d9416980d6 0xdc10c8d2f0b8a 0x43c077850502d2 0x234035803702da)) (q (w 0x23657f8a4880d7 0x3be41285dd1035 0x5a63d285dd0f39 0x2db20b6c0ff0295) (w 0xe220c7cd1f0bba 0x8ac0c041b185b6 0x21e42ee88968303 0x210c2ee884c8393)))) (q (q (q (w 0x6042c181c88423 0x81400b80ef044f 0x78c04a808d00d6 0x24ac0b682b0811b) (w 0x32411586a30ca2 0x2562c2801902d2 0xa1408b810b01de 0x5c009808d05e2)) (q (w 0x4c05c80fd00d6 0x4c05c408d80d6 0xa1c0e5410b80d6 0x5d427984ef040e) (w 0x160c0e484870302 0x1f4444488390ec6 0x3f42c8806b002e 0x22a4113417582ee))) (q (q (w 0x5c0f181750bba 0x279408b80fd00d6 0x63c11582a90cca 0x16ac035801701de) (w 0xb5416d82dd058a 0xd9a00bc10b011a 0x2662046c2dd05b6 0x1ac450806b002e)) (q (w 0x1ae0af8656802f 0x13ec27e83530805 0x57e2c4804c8217 0x15520bac29f031d) (w 0x6ac00c87d9062e 0x13e42c185850746 0x54415f88e9023a 0x252c3e282710456))))) (q (q (q (q (w 0x5c00985cd1246 0x60612d80370236 0x72e43985d710c9 0xc3c191801916be) (w 0xe9418689b506a6 0x1a403986c90746 0x17340c0863f03e2 0x147c24f80370026)) (q (w 0x2b720c0c577002e 0x28d44394207843a 0x39c08c42279102 0x8b411280d901c6) (w 0x252c138826f024e 0x46c0dc85cd1246 0x219408b80130032 0x16ec399861f0e5a))) (q (q (w 0x45c4da82270bae 0x4c00c855f03ca 0x1bc08d81570752 0x160c0d981ab0306) (w 0xb1412d81a102ee 0x4c00c80370236 0xa8414f81a081c7 0x8142a2818081cf)) (q (w 0x2aaa08cc03703ca 0x3742bb811904ee 0xbc40d4821f0342 0x4c2c28019093e) (w 0x160c0d581570ca6 0x5c2cf820701ce 0x38a08cc0370236 0x87c530854d0a0a)))) (q (q (q (w 0x81c08c825b0342 0x161401b80170b3e 0x1645aa854681c7 0x160c51f859f00b3) (w 0x38e00b80e30a3e 0x2ea02cc51f00b1 0x6a41fc80df0446 0x6641078149061a)) (q (w 0x6ec0d082050692 0x29842a4854709b6 0x160c0d5815703c6 0x4c00c85a90236) (w 0x39c2c2865300b2 0x16600b803701c6 0x247c4da847b10c9 0x9c4481865701fe))) (q (q (w 0x83c0a8806f0456 0xb1420c811b0b9a 0x26d423d80d88177 0x6420c86a7123e) (w 0x79208cc11b0026 0x1b6c2218a0700be 0x14640ad861f131e 0x15442a986a90d42)) (q (w 0x175c2dd88650a5e 0x6406489b5044e 0x8b4093806f0026 0x1b5c39882710236) (w 0x2ec0bb81190cae 0x151417882c50366 0x14c42c885cd0752 0x10642c181ab02ae)))))))) (q (q (q (q (q (q (q (w 0x16408b80c90a0a 0x39c2c280190b52 0xdc08d801301c6 0xd4c58d81ca80b3) (w 0x254c3648b23136a 0x1642a6820503ca 0x161400c81170192 0x6ac00985a90832)) (q (w 0x46c07180e70b06 0x3fc0e54059806e 0x150c17882c51206 0x78c0a881bb0456) (w 0x17e08d8157002e 0x3d40e589b5088d 0x88c31e82bf131e 0x6641a980df03d6))) (q (q (w 0x8142a184db09f6 0x1bc02f820f1b0e 0x161432980190352 0x55c02c84dd0342) (w 0x173407385830356 0xdc08d80170026 0xbc40ea8bfa80b3 0x28fc02c821d002e)) (q (w 0x164290821d122a 0x16410385a3002e 0xa840ba4059802e 0x1ad44c6816880bf) (w 0x52c1eb8a2b0e1a 0x14942af85c9089a 0x5c05c82dd165a 0x13407780130032)))) (q (q (q (w 0x1be02c88a10b0a 0x16a432985bd0375 0x2ee226831d0832 0x2b1406fc58317b5) (w 0x17dc32886a104e2 0x32411583d70176 0x88408b80ff0322 0x2e40f185cd02d2)) (q (w 0x3bc0098019002e 0x17c4508585009a 0x240a05dc05900de 0x340c08b80c901be) (w 0xf5c4c286670d6a 0x4c00c80b90456 0xbc40b480ff058a 0x3bc037805f0176))) (q (q (w 0x52c4508585009a 0x12c448b405980b2 0xfec1e8830d06fe 0x14744b385c9191a) (w 0x5c4cc8d450432 0xe4202fc059132e 0x191434981ef153e 0x8142e6870f0e16)) (q (w 0x1b2408786d50752 0xfec02f84d70af6 0x323428e80b30b92 0x265c00b8d450432) (w 0x44a037c0591332 0x266c2ac822b02be 0x864646855f0026 0x266400b89971a8a))))) (q (q (q (q (w 0x42a037c06f00b2 0x1b24087806f090a 0x135c36a857b0752 0x323410283fb00be) (w 0x351410c85c90166 0x5c4cb851d0b9a 0x1f2202fc0591332 0x25b44c780f5088e)) (q (w 0x6f406e81bb0c7a 0x1134102821d043e 0x78c2e480b3191a 0x26a428e80131336) (w 0xd4c523819900be 0x1644cb8999122e 0xb5421a406f802e 0x266400b81e300de))) (q (q (w 0x17c51f8059132e 0x266410d8102802f 0x1662e68017003a 0x327c06485f90225) (w 0x4c4cd8019009a 0xa143e48589022e 0x173400b801d12fa 0x2f0449b405f9332)) (q (w 0x173400b801d0026 0x5cc63c88fc80df 0x5c00e821b0026 0x47403840bb8b9a) (w 0x19f405680990176 0x17c037807912da 0x25f43d98cf904ae 0x5c00e821b0166)))) (q (q (q (w 0x266402c85290b9a 0xcc41cd80e480b3 0x2c05380af082e 0x26408e8bcf12da) (w 0x153403c897d0026 0x173400b801d0436 0x15fc04280e480bf 0x145c013805f0b8e)) (q (w 0x5f40ca81890a9a 0x150405980590282 0x4c4cc821b12fa 0x9e2e68017003a) (w 0x5c00e81ad0269 0x297c19f40598b9a 0x7410980270026 0x25202fc5cd002e))) (q (q (w 0x7408b8ca7050a 0xdc05c85cd002e 0x17c0cc8013004e 0x17e013803701de) (w 0x297c02f8389031d 0xdc2e68017003a 0x1640c7405f804e 0x7452f805f0362)) (q (w 0x9c01b85cd002e 0x9c1778aa680b3 0x259c2e68017003a 0x7452f818e80bf) (w 0x9c01b85cd002e 0xfd42c184e080df 0x7452f84630eb6 0x148c2e385cd002e)))))) (q (q (q (q (q (w 0x9c01b80590b8a 0x17c013806f0aea 0x17241bf8064804f 0x14940f081b70a02) (w 0x1640138213035e 0x9e2e68017003a 0x266402cc65309f5 0x9c2e0871f06fe)) (q (w 0x2664042860080bf 0x194c2e68017003a 0x9c2e0805f09f6 0x74042805480bf) (w 0x15602f85cd002e 0x52c07789dd02d1 0x113416a82c506a6 0x17e01b8199004e))) (q (q (w 0x17c01385c100b1 0x26646548c5c80b3 0x9c16d82dd0f66 0x17e2e68017003a) (w 0x266202ac05500b2 0x24bc329818b0a92 0xb6c16e81fd09fa 0x173400b801d0b82)) (q (w 0xf1a02ac055004e 0x1dc5a68a3f0c8e 0x26646a287490a3a 0x1544a48c0b00be) (w 0x173400b801d05ba 0x84202cc02705b6 0x724042859917e6 0x66415486650d26)))) (q (q (q (w 0x7401b82c503fa 0x160c01385cd002e 0x1a400985850032 0xe4202fc0590456) (w 0x166410882710d22 0x79c08b8b810192 0x16fc1a985a90686 0x62c26d8bf10a06)) (q (w 0x17c0a6802503f6 0xb6c60580370456 0xb7402a8949154e 0x173400b801d004e) (w 0x161400c86530b06 0x3bc03480590026 0x164013803705aa 0x5c00e80130022))) (q (q (w 0x60c00c40258b9a 0x288202ac0130b0a 0x154077805f8b9a 0x8040a682d5058a) (w 0x9c01281ff0332 0x5c00e8059006e 0x7400980110b9a 0x2c9a012c5cd002e)) (q (w 0x6407f89851252 0x12dc2c28c0706a6 0x34d43cf843d1822 0x9410d8217011a) (w 0x173400b801d0026 0xb5416d82dd058a 0xbb40134025804e 0x2741258a1080ab))))) (q (q (q (q (w 0x124c00f81a7033e 0x104140855d0ab2 0x272419a84af09de 0x199433188e113ca) (w 0xb144c282ab1206 0x8ac0a6850502ee 0x58c4d480fd090e 0x266403e8549126e)) (q (w 0x7402a802505aa 0x9c10c85cd002e 0xcd42ca803280b3 0x19601382d511c2) (w 0x164c12585f10ae1 0x4940cf83e7092e 0x1c2c154855d0ab2 0xb142d580650cca))) (q (q (w 0x1f22032c487004e 0x1c3c276855d0882 0x16403280f30dda 0x3f4162822b090e) (w 0x26a40a6850502ee 0x1f42a4893702c6 0x15401282d51332 0x8642e68017003a)) (q (w 0x1962c28059804e 0x13cc4b183610421 0x281c01d81a70382 0x48c1438c1d0e22) (w 0xf6c06489030d46 0x45c032801902b6 0x248c4e4855d05ee 0x199433188e113ca)))) (q (q (q (w 0xb142d58013130a 0x8ac02a859105aa 0x742c181c9090e 0xb7407e85cd002e) (w 0x940138059006e 0x16401b816902da 0x266c01b80b8804b 0x3ba012c0250026)) (q (w 0x9c16a8025006e 0x9c16a80250226 0x2282013c997004b 0x173400b801d0436) (w 0x94450403b804a 0x1662c1802680ab 0x16041e389b30b51 0x15240a080e5070a))) (q (q (w 0x2aa41ff8c5f0a9a 0xec02a896300b2 0x173400b801d0026 0x83a01dc027004a) (w 0x86c01d80250cea 0x9c2e68017003a 0x1f641e58a8680b3 0x47408f80850162)) (q (w 0x199c10086a7184e 0x33e412c82a9029a 0x54416f822b00be 0x6ac00c80c900b2) (w 0xb140ea85830b0a 0x86c01d81990026 0x46c2e68017003a 0x9c02a8117004a))))))) (q (q (q (q (q (q (w 0x1662d18548804b 0xec52f829f00ba 0x154012897d0436 0x9c2e68017003a) (w 0x6d40e6889e802f 0xe2c01488990332 0xca404183a706a6 0xca42e94025802e)) (q (w 0x28a445140278106 0x9c2d685050a8a 0x945638205091a 0xea4005838b0052) (w 0x5c1948083074a 0x9404183cc804b 0xee5f283e8804b 0xd8c15d80a912f5))) (q (q (w 0x12cc0a684f480ab 0x203c1c5802900aa 0xd8c15d82230026 0x1ac1384055802e) (w 0xd4c15e88710446 0xd8c1c58029074e 0x53407a8013101e 0xb40828ac703f2)) (q (w 0x2f9402a802510c2 0x4c0fc803b16f2 0xee02a8105158e 0xec3dd803f0405) (w 0x28da01dc055020a 0x2ecc4bd403f810a 0x2c00781050586 0x3394041813a80ab)))) (q (q (q (w 0xb0414a81db1406 0x15602a803f168a 0x203c01d80c90f0d 0x2f94012816710c2) (w 0x15404283e90406 0x31f44384025807e 0x35201dc017113e 0xb040058af500fe)) (q (w 0xfc5cc8684807f 0xdd410a8c8480ab 0x20ec07885af1146 0x156444787d5111a) (w 0x13b4111873b1392 0x17444f2848706ba 0x25bc453405d802e 0x1a1411a884f00ba))) (q (q (w 0x21c40128899007e 0x28fc0128c6f113e 0x229c0008870804b 0x9602a802505aa) (w 0x223c0128b4500cd 0x29642d7899c804b 0x42e889e509da 0xb0a01fc01706ba)) (q (w 0x2e1414a4025804a 0x9202ac1b5168a 0x960da805516a2 0x96012807f07d1) (w 0x21fc3d3822f10e1 0x943b2889f00d2 0xec1d8887e80ab 0x214427805500d2))))) (q (q (q (q (w 0x2afa012c765004a 0x1a0c4d888d10e4e 0xa3456b403b802e 0x17604d882880ab) (w 0x177c2838adb0d1d 0x5c479405f802e 0x1ae00b853e80cb 0x1be3af80731861)) (q (w 0xa41ac85851945 0x1e601b879710a2 0x1d0c1ac8423094d 0x1cc12a8c610e8a) (w 0xdc00981e300f2 0x1e4669884280f3 0x137a03cc1e313be 0x5c01488431a8e))) (q (q (w 0x1d0c21884de811b 0x2340398c610eb2 0x4c00b8d0d03c6 0x5c240407980f2) (w 0x25600b847c811b 0x14f204dc0170b39 0x5c2dc409d802e 0x2a600b85b4814f)) (q (w 0x1f2a057c01708fd 0x5c48540b1802e 0x2ee00b890c8173 0x19aa06ac0170d05) (w 0x5c39d40dd802e 0x38e00b892c81bf 0x2962073c0170ba1 0x5c3a040ef802e)))) (q (q (q (w 0x3f600b873e81e3 0xbea081c01712c1 0x5c46c410b802e 0x44e00b88e2821f) (w 0x2fda08bc0171339 0x5c46b4119802e 0x47e00b84ea8237 0x2812093c0170d9d)) (q (w 0x5c0e64135802e 0x54600b8a2c8297 0x25420adc0171a21 0x5c5674167802e) (w 0x5b600b846882d3 0x11ca0bac01708d5 0x5c5294177802e 0x60e00b8a568303))) (q (q (w 0x9ca0c4c01714c5 0x5c13f418b802e 0x64600b8a80831f 0xeaa0d0c01713e1) (w 0x5c39441a7802e 0x6ae00b8a148353 0x77a0d7c01703ad 0x5c1ab41b3802e)) (q (w 0x6e600b8396836f 0x5c20ddc01705fd 0x5c14d4171802e 0x72e00b862a8393) (w 0x137a0e6c01703d9 0x5c23341d7802e 0x77e00b83a083b7 0x184a0f0c0171595)))))) (q (q (q (q (q (w 0x5c00d41e5802e 0x79e00b8b008037 0x2e720f5c0170d89 0x5c07641ed802e) (w 0x22e00b808a81db 0x28a080c0170201 0x46c00d4017802e 0x444040a38352)) (q (w 0x128c43741f990ca 0x1114400877b10d6 0x60e0c186bb124a 0x105a0fec2b310fd) (w 0x95c33e80ad0132 0x150408a8c0b15e2 0x5840b58b650436 0x35c0168b850b0a))) (q (q (w 0x2c7c4da80a28133 0xadc07a82f10da2 0x2c5c28585158e 0x2d9401380990b32) (w 0x1b2c000851a815b 0x1aec20b89250832 0x7e40c181910796 0x230c4da80a30052)) (q (w 0xbb40fa82bd0dde 0x161404c8599015a 0x163407a816b005a 0x26606b8b65004e) (w 0xbc20b83e10071 0x312c28d402f8016 0x1aec49286cb0002 0x26d405181f90322)))) (q (q (q (w 0x122c44f40398b32 0x2bc4c086bb10e2 0x21fc21b86d2815b 0x21f443d81618eb2) (w 0xa4056886510f2 0x210a051c5990146 0x21e443e887b02c2 0x7f462440ad90ca)) (q (w 0x247c46083871472 0x1be438186fd01aa 0x141405688f1013a 0x157c051844d0b92) (w 0xc3c01c88c300ea 0x16140088351005e 0x81410b85990b12 0x80c1008071056e))) (q (q (w 0x2d9407a80270132 0x9e03f80d70b1a 0x123433d86ef0265 0x1784176821b057a) (w 0x1fc2c68027036a 0x2924024402796ca 0x2b1c09781310436 0xbe0da8105020e)) (q (w 0x2d145c285cf125d 0x31ba03ac1b5005e 0x127410d806712c6 0x2d1403a85ad0092) (w 0x9c0da802f12de 0xf240f38766805f 0x3544ad8029014e 0x19e0c886bb0d7a))))) (q (q (q (q (w 0xe4204cc1f90629 0xa448083a90792 0x262406a895b0a96 0x19c35d86bd0a0a) (w 0x2144da80990322 0x30e4654802500d2 0x150416286271a42 0x276a033c02f0436)) (q (w 0x16140304099827e 0x6b455440a3805e 0x150400984d5154e 0x60444040a78436) (w 0x6a406a86bb000e 0x28c05389b5091e 0xbc033897d0da2 0x292033c21b1356))) (q (q (w 0x6544bd854d01ca 0x27f45e78b7f01a6 0x25bc16a8af1017a 0x15040338589006e) (w 0x25b2033c0130436 0x25bc16a89670006 0x4408400380ce 0x2ed437440a39002)) (q (w 0x39c4f281db10f6 0x25ec38e8caa814b 0x109a053c027010a 0x2b603480251656) (w 0x34c5df80011261 0x262405681210cba 0x28c07581910d76 0x16644da80a503f2)))) (q (q (q (w 0xbc0098027014e 0xe2c4800300ce 0xa033c4530235 0x2ae403240038b0a) (w 0x2a2a052c00108ae 0x4f416a8013025a 0xdc407a80a51262 0x1ee4017868b12e2)) (q (w 0x41401381070afa 0x47c15640038006 0x9e07f84570596 0x2e2017ca9d0e29) (w 0x121c67040a58456 0x64429740a781ce 0x2b664f86a7123e 0x1f9a05ec35d0fcd))) (q (q (w 0x47e3fb801d0002 0x176010805d1031 0x208c4108d290ff1 0x206c62a80b08267) (w 0x206c1da881482c3 0x8ac0f04183904a 0x78607f81aa83b7 0x2a616285050151)) (q (w 0x79e5ab894b01bd 0x39a0fac6bb0119 0xa8c6a141fd8d26 0x4fc0a2825f006e) (w 0x83e21d8864840f 0x132108c21b0165 0x53463942158006 0xf3c1f681168433))))))))) (q (q (q (q (q (q (q (q (w 0x204414b8802822f 0x87e654800c843b 0x200a110c1f907ed 0x37c0eb894b01b2) (w 0xf5c0c7422f8032 0x247c0ba80d8831f 0xb9405141758d4e 0x3c62b080f08467)) (q (w 0x8de08d869b0161 0x21cc438828f11ed 0x72a11cc0c903ce 0x79c2b088f704c6) (w 0x1dec3c4878707ae 0x8e410e41cb8ee2 0x11540f041cb8396 0x1da43be877b0ee6))) (q (q (w 0x79e06486a283c3 0x46210ec9c901bd 0x5ac1014119897e 0x363c0c1423980fe) (w 0x328c421423b9036 0x9062608758847f 0x8de4da823707ed 0x1a9c48f809501b1)) (q (w 0x2e640fd805681b3 0x2d6c0324245820a 0x9465ec89748497 0x6d463985830695) (w 0xcac0b582170436 0x95633689c117ca 0x1f6c3cf897916d9 0xbb410081631126)))) (q (q (q (w 0x15c64f82c505a2 0x15f408280850b06 0x9562c5825104aa 0x23b4122823902b1) (w 0x3d401c4159836a 0x1c3408c824c8073 0x88c63980290e06 0xac11b81750202)) (q (w 0x327c01c8121057e 0x56400c85830022 0x6640b5801304a2 0x15c06d41198472) (w 0x4642c180390242 0x81410d82ed02b2 0x4c128804d04aa 0x193412280da8073))) (q (q (w 0x36e009820102d6 0x2f7c6038a3516e1 0x8841688b97143e 0x64100816301b6) (w 0x6642f082550026 0x5b443840db83fe 0xa1439081f90136 0x25f405689b5045e)) (q (w 0x15046108471097e 0x2fc06d8093193e 0x17840ff81630c9a 0x13412a80390402) (w 0x302a01cc0130032 0x4745b987d713fa 0x26e10d854112fa 0x26c3138b511af9))))) (q (q (q (q (w 0x3aa04dc21b0a82 0x8dc4da8369044e 0x166464f80190442 0x940cc80110026) (w 0x4c2c18b51172a 0x17c4344011858a 0xecc2c18b7d1126 0x1f6c6338d1f0092)) (q (w 0x446058bf5125e 0xb1404d806904aa 0x13401c82ed05a2 0x17e08e82c08023) (w 0xbc2056c0750911 0xc3c1a340db849e 0x8840808c730052 0x27f41518195046e))) (q (q (w 0x7dc178811d09ca 0x17c012819903f6 0x4405680490b06 0xe4034807f0136) (w 0x13412a80130032 0x96026811f0023 0xa440d83b10119 0x38a01cc0210e9e)) (q (w 0x29a02fc6ad12b6 0x141c53282cf008e 0x121c07185cb00be 0x60008868808f) (w 0x12dc1a98d1910d1 0xc2c3ed88770932 0x17e0a381430292 0x1f6c43b806710d1)))) (q (q (q (w 0x5240a3809b8616 0x2a4c42340ad8286 0x121c5328353075e 0xc14445805f110e) (w 0x1ef464c87db10ee 0x52418580e30b96 0x126c1d481470286 0x160c2c280ad0752)) (q (w 0x180c124805480bf 0x11d4214862d1202 0x38c47288c112b6 0x20cc3e3889301be) (w 0x51c0a1830b0fb6 0x222c1dd888f0292 0x326443b83a90936 0x17c0a481470286))) (q (q (w 0x98434e886880ab 0x1f6c43b80550b12 0x5240a381430616 0x26c009880700be) (w 0x1560a48143028e 0x52400a80010fb5 0x8440f81470286 0x11540e1400180aa)) (q (w 0x20343a688010f22 0x55c08940159006 0x1ec4337868b00ab 0x2c24000837c80bf) (w 0x3740378bac8137 0x8cc0e5406f82a2 0x40600084fe815b 0x3208cc0010b6d)))))) (q (q (q (q (q (w 0x4553400d8002 0x50e000883e823b 0x11c20a3c00108b1 0x410f41498002) (w 0xb2c11581268003 0x620acc0131006 0xdc1158589002e 0x2f6c3ce81591102)) (q (w 0x86c00e81a302a2 0x200c010887b040a 0x343a00bc81b0026 0x3dc0938a07058e) (w 0x5540ed822b01f6 0x20c43e180fb829e 0x74009880310ea 0x241c093414f8042))) (q (q (w 0x21ec0a7822b1742 0x8406f8923003a 0x53e3ce80131006 0x200c01080f301b9) (w 0x81c44082cb0026 0xa140a780131006 0x14c51e868682ab 0x33d40e086e3121e)) (q (w 0x55406f892302b3 0x4c4018021050a 0x5c40d814f0f3a 0x3ce16280f282ab) (w 0x30e461084d507fd 0x3740798697006e 0xbc400988030042 0x206c00b814f02aa)))) (q (q (q (w 0x30e4049817281e7 0x1942049c013006e 0x24c34b826f016e 0x243c0298a3d029a) (w 0x6640e080090dc6 0x4c401802101e6 0xbc4162881b029e 0x5e04f801702aa)) (q (w 0x37c491809f02b1 0x4c401881b0042 0x27e66f870480a7 0xc40d802710c9) (w 0x175467984f0804f 0x80410182050332 0x64064826f029a 0x17ec39385cb004e))) (q (q (w 0x35407186b51246 0x205c03280df01ba 0x1e7400988031102 0xe2c01480850efa) (w 0x206a013c87b10fa 0x6402680c9014a 0xa43be80131006 0x248c04f40a58716)) (q (w 0x8ac05c80df147a 0x200c05280031036 0xe2c01480850026 0x5c0038864813f) (w 0x27c4408027000f 0x7fc0cc8220804f 0x8140fc85d4813f 0x21f443d809f1102))))) (q (q (q (q (w 0x9c44080070b32 0x8410289f8813f 0x1d6443d881b00a6 0x862052c0271086) (w 0x21e4370826f061e 0x73434a8923097e 0x21ec03280df0e6a 0x3240fc88430eb2)) (q (w 0x166405280030032 0x1df4009880310fa 0x27c0348881004e 0x242003c881000e) (w 0x4dc5f585ed00da 0x2e84060850b02f6 0x90c01886a3013a 0x2db430689230df2))) (q (q (w 0x19406f80d500d6 0x166410282170426 0x5c029802110fa 0x210c00382151036) (w 0x1e743be8759004e 0x21ec43a88310f86 0x2db2003c0131006 0x329c10b80278362)) (q (w 0x4c4018697050a 0xc610a8017000e 0x4dc43c894d0bd9 0x10c07b819f0b06) (w 0xbc416281890552 0x1d6414582870062 0x1f0c34b804f0efa 0xa143ce88751062)))) (q (q (q (w 0x17ec0328695000e 0x21ec00b887d01ba 0x4c401822b0042 0x28da018c2151036) (w 0x25040138a5f030a 0x17ec34b822b0062 0x206c00b802101ba 0x200c0f18215194e)) (q (w 0x9e00382850026 0x28f40cc8ba304e1 0x248c2fd80f50552 0x8ac06f80dd0312) (w 0x4c401881b0596 0xa43ce80271102 0x11a018c1e31282 0x86c43c887d136a))) (q (q (w 0xc4cf81430022 0x21ec43a8031054a 0x1e740138881050a 0x1df4143828b0d2e) (w 0xa400380131006 0x91a018c1e31282 0x8142ea809d04ca 0xbc443e88170b32)) (q (w 0x10dc168831712fa 0x4400c8b6d10f2 0x22041428003133e 0x1c0098803004e) (w 0x10e43d80310716 0x172c10684c30315 0x1cd43938879086e 0x16642c180e313f2))))))) (q (q (q (q (q (q (w 0x84081887d102e 0xe2c021881b002e 0x21d441887c30062 0x1a5c013888110f6) (w 0x1df414587590f3a 0xc600380131006 0xc5c0fc80d10495 0x205c05340439086)) (q (w 0x258c0148c390332 0x160c43c80430716 0x64064821710f6 0x1a5c52f82df0006) (w 0x504013813f000e 0x1df400988030062 0x9e04c8114800f 0x272417b82f916cd))) (q (q (w 0x32141ca403181be 0x1940dc86950332 0x10e17c82f505e6 0x87417b82f90c61) (w 0x204a027c021008f 0x1dd2029c04f02be 0x20b4029883d01e2 0xbdc2c185891076)) (q (w 0x33c10d854c80a7 0x11c40981b50b5a 0x1b60298a3f04be 0xe3a048c0471025) (w 0x151405a882b03fa 0x28fc17a82f30b5a 0x97c03680910752 0x2384073406d80a6)))) (q (q (q (w 0x1f840ab84af0123 0x20d417c82f300da 0x16141df406d80a6 0x12bc5cd8394813f) (w 0x37c07387c50d26 0x29617c82f505e6 0x1dd406484230b85 0xc41688310ea2)) (q (w 0xa417288130fc2 0x14c41a806d0042 0x1e5422e815c80db 0x20c4416883d0eea) (w 0x2d617b8003042a 0x86c0298835014a 0x204c0108042814b 0x1b441b821b014a))) (q (q (w 0x141410d85488087 0x279425484ed097e 0xa406f80e70f8a 0xbe417a82f30086) (w 0x14c41a806d106e 0x1f8417280548087 0x20d403688370086 0x28ea021c2f300a6)) (q (w 0x20d2029c2f905e6 0x14e3e280530b06 0x20ec41a8091152d 0xbcc026858502be) (w 0x10c41c82e505f2 0x37c029883a80ab 0x15441e82e50062 0xb9402340318fc2))))) (q (q (q (q (w 0xc601888130fc2 0x157441d8267013d 0x1f144e48a97095e 0xbe417980df1296) (w 0xa4021883905ee 0x204a023c8350716 0x23b4140404f809e 0xe3c0a680690a66)) (q (w 0x279425484af072a 0x37c07387c50d26 0xc417c82f505e6 0x20ac0218839106a) (w 0xc2023c04f008e 0x13c0238053816a 0x840298812808f 0x112c417404f80ca))) (q (q (w 0xefc05f897b01ea 0x1a9c01882f705ea 0x11c2c4804f0d6a 0x20ac45588308063) (w 0x20e417a82f30062 0xc602786950086 0xc601880130ff5 0x10e1c8898903e9)) (q (w 0x104461d8b450019 0x1084412400d836a 0x1fe43b988271042 0x11e01080291036) (w 0xdc62e850d104d 0x324661404f8042 0x35243fc87730032 0x3022029c021006e)))) (q (q (q (w 0x141431d84ed06ba 0x5e44de854902c6 0x13c35d807d1046 0xb6c3a78039180a) (w 0xa402986d112fa 0x1fe410387730436 0x13e01080371a92 0x352402789590071)) (q (w 0x4c01080371036 0x40420f403980ba 0x1440da80e50ca6 0xa41c58c3909ba) (w 0x50401c82150436 0x4c012858e809f 0x13c09f800303c6 0xd404c404f8072))) (q (q (w 0x85410d804f05d6 0x44013404f8072 0x9e01a80031386 0x9c08e81ad030d) (w 0x854027814912fa 0x9e009821b0072 0x1dc201ac233023d 0xd201cc76f05ca)) (q (w 0xee2027c013004e 0xd4c35d89171312 0x203c5c680430186 0xec41c582e500e6) (w 0xe40148c1318c2 0x15bc002848d006e 0x13b2002c013004e 0x1fc42828487017a)))))) (q (q (q (q (q (w 0x157c4de8c8d0872 0xa3c04688cf0d76 0x143ee812b0fea 0x31841d8815f0252) (w 0xb5401c80291826 0x4c013856f006e 0x16240234005809e 0x9e2c28013000a)) (q (w 0x4aa01ac0030069 0x307c28289770212 0x3184609820513be 0x143d686d115e2) (w 0x9c01a858505aa 0x9e01380030026 0xa41c585990365 0x1343fc8019000a))) (q (q (w 0x8601380130042 0x146c14e858310d5 0x32421181b70376 0x28c07581f917be) (w 0x9c00c80210b32 0x1400980290716 0xde403f8074800b 0x64a010c2150092)) (q (w 0xf435540278d1a 0x284c21983950896 0x1ce442d40298062 0x7241d88240806b) (w 0x19201cc00502e2 0x1406e403d800a 0x11e00280d48087 0x43a024c4230119)))) (q (q (q (w 0x9c0a3404f800a 0x14600280b8804f 0x38a029c0050e11 0xf5c0174055800a) (w 0x17600280b0805f 0x252032c0050355 0x21f4296806d91e2 0x22fa03ac0d50d76)) (q (w 0x21f447880b10b0a 0x1d60028075000a 0x7ba03ec00503e1 0x140f9407f800a) (w 0x27e002826e8123 0x9c2051c00504d1 0xc44f740a5800a 0x2d60028a5a8163))) (q (q (w 0x2ea05bc0050d39 0x1406f40b9800a 0x2f600280e68177 0x3f2061c00501dd) (w 0x1400e40cf800a 0x346018810a803b 0x131a06ac03117d5 0x1408940dd8062)) (q (w 0x38e002811a81bf 0x542072c0050295 0xc40b440e7800a 0x3be00281e881d7) (w 0x682078c0050731 0x141ac40f3800a 0x3f600281a881ef 0xef2080c031085d))))) (q (q (q (q (w 0x1406341038062 0x42600281c8818f 0x75a085c0050399 0x140f2410f800a) (w 0x456002853a8227 0x180a00dc0050035 0x14035411b800a 0x47600281ea80d7)) (q (w 0xea08fc00503d9 0xc407c403b800a 0x3b600280ec81f3 0x1ba02fc00500bd) (w 0x1411d406f800a 0x4ae002824a8253 0x60a09bc00502c1 0x14033413f800a))) (q (q (w 0x50e00281e080cf 0x45a053c005014d 0xc407d4005800a 0x3ee5d281788063) (w 0x71208bc4cd0019 0xc008414785aa 0x36620080d88023 0x2f204cc0991461)) (q (w 0x102a0a4c33511c2 0x44c028803d0aa6 0x284a0a5c28f0192 0xc9c3b9414f8836) (w 0x44a0a8c8271a92 0x44e41388290ac2 0x10a0aac1570451 0x56643d881b04f6)))) (q (q (q (w 0x7540ec805912f9 0xf6407940598382 0xdc69140f3809e 0x1743b083c1113a) (w 0x5762c28ca5009e 0x10c4436845500b9 0x1e0c3d1815d113e 0x5860d6801c82bb)) (q (w 0x1ff440080cf1011 0x36006801c82c7 0xcdc190867101f1 0x17402786a716b2) (w 0x252c2a740f9807a 0x58e0b180bb0192 0x242079c20501e5 0x2232091c1250246))) (q (q (w 0x6c432412582b6 0x10a421680ea8037 0x1c9c2298067016e 0xcec0754067808e) (w 0x2ca057c0af012a 0x10d45238d6f03a6 0x3ae0ae887a816f 0x27a072c35301c9)) (q (w 0x2a3c44d415b851e 0x197c04481a682bb 0x158403341698346 0x2124671889a80cf) (w 0xe7a0b5c1570ebe 0x28ec25f830f15f6 0x4ce31d81331042 0x1ba09fcd49027d)))))))) (q (q (q (q (q (w 0x1cc0ac406f840a 0x56600e81d10eb2 0x44a09bcd49026d 0x19a2089c7731a92) (w 0x12ec0d783530332 0x327c6248c4b01fe 0x1b20b6c03d0d6a 0x5b409b406d8116)) (q (w 0x155c21181428117 0x1b404581438b0a 0x79a045c03d123e 0x5b6438877b051e) (w 0x5c66a8871501f9 0x1dea0bac5891179 0x36542118d5b005e 0x1e2c068402f97be))) (q (q (w 0x2e42ab40d18f36 0x2f6c4a0811482f7 0x2e842ab858910f2 0x8ac43f86970172) (w 0x45602186591036 0x161432986cd0aad 0x6bc35a8199022a 0x1df440d8013007a)) (q (w 0x206c10788650716 0x24ec00e41158116 0xea40ed83530307 0x312409a80ff0976) (w 0xf435a81371896 0x247c036814301ff 0x1b608a80eb007a 0x7440d1803101cd)))) (q (q (q (w 0x1f0c3ce8007003a 0x3ac03688751036 0x55c03e4031822a 0x1d143d080730416) (w 0x23a036c7970f4a 0x3842b280d501de 0x3c4316815300d6 0x3142c488791176)) (q (w 0x1445d085570182 0x21d443f86970172 0x183440d822b0f86 0x1c5c0218659007a) (w 0x2b0404e4051808e 0x2941c780ef06a6 0x155c08580c9062e 0x160c51f88790b0a))) (q (q (w 0x1e743ac877d00a2 0xf434a881b0456 0x11c37c80430cb2 0x1664045887d1086) (w 0xba462540518062 0x4fc6248d47117e 0x1664028804f01d6 0x4d4420406b8062)) (q (w 0xc42cc88150f2e 0x2762c281288117 0x155a052c5851b29 0xba43bd80490b0a) (w 0xf448f809d014a 0x166402880eb009e 0x23c4045806b0062 0x126018859901c6))))) (q (q (q (q (w 0x12400381591085 0x1792003c03100a2 0x1d2462e80010136 0x84410d82db00ee) (w 0x81c51f8001816e 0x5c2024c0070063 0x8ac6a88c4908ba 0x252028c0430bf6)) (q (w 0x1ae01e891f136a 0x124028c11300a2 0x22e2c28d8e80ef 0x8ac2c2802f0aad) (w 0x1dc024806b0116 0x1260428070805f 0xe60848039047d 0x469a84b107a1))) (q (q (w 0x5b2038c2071a8a 0x34406c8657031e 0x44c2c48557193e 0x2f7c1c584a109ce) (w 0x160c003802f00e2 0x8ac3084071805e 0x157c0c081510d76 0x12140c98c8d089a)) (q (w 0x3514000892f1a6a 0x1c0178207006e 0xbc2c1805100e2 0x1c01b81368003) (w 0x14610d8962805f 0x4c10d80850141 0x76c0b4846080e3 0x8c41d48071003a)))) (w 0xbc07f8095011a 0xf4021891f0c8a 0x4003803701d6 0xef)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,129205099307063),(1,14429937839),(2,53882311598165),(3,16107651127),(6,1058448727105191982),(8,127006143799468),(9,183),(10,193530154106934),(11,132506856144992),(12,14362787926),(13,1053955568945561626),(14,1425454),(16,1080993118621753519),(17,114363102060679),(18,1040449174217523246),(19,1139543212648317134),(20,17377065107396725235215872413134773559489896203139951542550534),(23,1139512966816153655),(24,9335137998015282233399),(25,136351925075995),(26,126458199326809),(27,16980582641),(28,1135024767666757719),(29,4612100399624912068634),(30,428),(31,4612167957469693886543),(32,199018853261347),(33,432),(35,413),(36,132505044115622),(37,1139531664219070610),(38,16980295867),(39,6510280784),(40,132505044115626),(41,68725986951197),(42,416),(43,846779544618819726),(44,616566985978665151103069675658),(46,6510313560),(47,579425458335458254081504100399),(48,9298276038364058419375),(50,50583642497050),(51,37783396479484438514507867),(53,16912228440),(54,91282754854001050959339548),(55,8486430115497068847146),(56,132505111486639),(58,1966192),(59,9335088443023264849975),(60,927841040919289871),(62,1360113478899384334),(63,1360113478899417102),(72,1360112928808026126),(73,75264524655593275434262662),(76,9298244509315154444457),(79,1396146674501730326),(81,1396146674501828646),(82,136895707947036),(83,59380809392170),(84,1711498163213279348),(86,9298276005918666317871),(87,63145469517484062153582066820149117012),(88,264949393471234821048244518918),(89,1139543212648005808),(90,563003285842837578),(93,420),(94,424),(97,481935743771099215),(99,91280319356801693367263270),(103,463920795304517711),(108,1932094823583113271),(109,103366241181872),(110,299613227610234533879222730786),(111,58830784872486),(113,6510313552),(114,111607611711530),(115,26391433527334),(117,1917034),(118,481935193277063238),(121,8891875632415135694897),(123,68725987016733),(124,30831298185886983405625422),(125,8633913992795529773191),(126,16643752026),(128,15052993577442018426905),(129,14315123814493300858897),(132,138552290320472),(135,13825220696),(136,1139539362612478129),(139,8670866033785418399882),(140,132503232192683),(141,563013732344275036),(142,53332220174353),(143,53332421509149),(145,166029410197518),(146,206724829847640),(147,481918149437308975),(149,47834259308566),(150,94018043199622),(151,98416089710726),(152,124804368777350),(153,3992176435210577874689199666199442556251988015),(156,92918531571846),(157,95117554827398),(158,99515601338502),(163,9335137997462640672942),(164,58830852251686),(165,544983939262373913),(167,136129065503743931046655107892832507150342),(170,8855473013534738472999),(173,11437526291493953937430),(174,1135033562417643581),(175,16980435131),(176,102815948431406),(177,8486430115491096485913),(178,1585335794821431325),(179,463901001410535438),(180,747748126294438480562763456529),(181,58491143576037157435376460514386632743),(183,38219666114402621502978175144194850951),(185,1035927981128999046),(186,136353871085657),(187,3948067150369521066031),(188,8633913992795529773222),(189,963836844402163737),(190,9335137971074227364009),(192,1585403422101479516),(193,114363102478382),(196,32989308706842),(198,72544035606993247350292567),(200,1585405623944200289),(203,7637861873706175971470),(205,13651072556336153288754),(210,3187019),(211,463901001343385614),(215,32439284351002),(221,1585405613809786960),(222,11142297321521979711530),(223,1053937981860438154),(225,1585329197751697425),(231,9335106446426121814188),(232,131953073061937),(237,481917599413035034),(238,136343267500048),(239,59489078611643519304379446552884011050),(259,139104395567159),(263,6442934299),(266,16980074671),(276,1080990361251618863),(286,100067639189650),(288,5973401616),(314,16643727388),(340,1414163272303001642),(343,579425459516324627911827079302),(363,1139540460647653546),(369,111230326070596804926980143),(434,12175328513094859710491),(443,13318999609771288756258),(449,1058448728984338571),(454,70730646945142892467445960),(511,8486322025807343861928),(514,74962293200719307437891782),(539,128658296299616),(540,139104597409979),(543,118205889552480),(545,1558296054712647754),(547,1558296054712582170),(584,24832032869),(612,13208413748962376736809),(613,12618036867212570648598),(617,13282196226605859799080),(625,1117020816129196200),(644,13355924651156800397354),(683,1753174),(692,123617277268590395438465058),(716,16107814993),(741,3416427),(752,1058448728581857422),(765,3547451),(766,130307833077937),(770,932341891634348167),(774,3514641),(791,1135020364117319761),(802,3547439),(809,2040035),(812,3547447),(813,8634112168222034092202),(815,91277847448039477437923375),(816,113809789468807),(827,118211392782471),(836,262473514573395310948597170186),(842,3514703),(851,3514711),(858,3514715),(883,1612416773058781282),(891,963884131925835915),(896,1116992769656299574),(910,8486434621845811880075),(914,1932094823784333338),(917,8633918497494601515146),(966,9298244509316563935374),(994,3449191),(1005,1135006073687965820),(1035,1135039063197065312),(1089,100949106403997718168084494),(1097,9298276004824792498293),(1118,136354877718617),(1136,3481959),(1167,3514721),(1169,3449143),(1182,3481903),(1183,657604169670852686),(1186,128657693171867),(1206,139100771729562),(1207,139100771664026),(1208,102814740168794),(1213,113811198787734),(1214,132503769120943),(1242,2064477),(1252,3449203),(1255,8634008580482332213386),(1256,8634044614224938877063),(1260,132502963200105),(1263,131953543487662),(1267,1035927975893524519),(1270,968387732895285383),(1297,8486466158039661658246),(1309,13208332681418425950255),(1310,10335928343),(1311,1884387),(1314,129207784136843),(1316,139100771729578),(1328,132506990739625),(1349,846779546498138282),(1361,80273610948701),(1402,103916064104594),(1404,842273197286178962),(1405,9298244509318241714379),(1416,76473708756678421285077164),(1422,1558296054712688714),(1432,1666400588180938805),(1435,12766142253354638237722),(1436,127005338452137),(1443,1558296054712688666),(1472,114363102445743),(1476,1058470171071824010),(1478,819708464468508697),(1481,1049465169229701254),(1484,103366643761299),(1488,1396148323836420134),(1492,134702389682322),(1493,842273197621723275),(1497,98416425255046),(1501,1053956125547159690),(1510,132503702012077),(1511,6936818046562150334610),(1514,76171182131347188388020378),(1517,1035927976296177703),(1551,1139547061005811892),(1552,9298244509318241452204),(1560,8486430115490425069607),(1569,85221144526906),(1572,136345952133148),(1573,136345952141401),(1591,8670987641421523443850),(1615,16644751449),(1622,1053956125748215946),(1684,13208350699117684908079),(1687,16980517037),(1692,1139544862251368629),(1700,1116994968679555130),(1704,1135043453861503065),(1705,1135043453593067613),(1709,1135024762163830873),(1741,113809789468811)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2514689 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (w 0x6f40ee80f30ec9 0x191402781a302d2 0x1c400e408b8086 0x1e4c02983a90266) (w 0x2ec3e280131052 0x2643c684e2811b 0x18610d808500c2 0x29c2ac85b11aa1)) (q (w 0x2ec4e484870116 0x57411581270346 0x8ac030801d024e 0x2402c4061811a) (w 0x86c02480510126 0x29c10289d88093 0x1460d1865f1a52 0x12400e812702ba))) (q (q (w 0x3ac046822b00c2 0x1f140218645000e 0x12600080770176 0x20a43c98d4901ed) (w 0x20546a4811c80b3 0xa2406e40618e9e 0x67c019814908b6 0xaa445e8c4907d6)) (q (w 0xb14020804f0312 0x15344be85050752 0x2e4c5d0817d14c2 0x5e407d814d02e6) (w 0x81c07580130436 0x172c02185fb0cb2 0xf448f818100aa 0x1c01b80610456)))) (q (q (q (w 0x1e82019c0490002 0x76c0938051021a 0x19140758033003a 0x60405d87c50086) (w 0x184115803d123e 0x1240008007006e 0x9d408e87968067 0xec402940418e8a)) (q (w 0x20a43a78793102a 0x43431780e280a3 0x17ec0d782a90596 0xffa029c22b0086) (w 0x7410d80130132 0x292030c1990346 0x644030810900a6 0xcc01e891f00a2))) (q (q (w 0x407580070092 0x1260ba8c9e8067 0x155c08680f90f35 0x742c481db024e) (w 0x17402783a900e2 0x3ac1c58049024a 0x11c38b80010942 0xcc01b802f0456)) (q (w 0x312c087402f800e 0xbc020818108aa 0x1c01b803d123e 0x4340a58768805f) (w 0x16240ed81270aae 0xea4038822b003a 0x16402e804f1aa6 0xbc25080eb0092))))) (q (q (q (q (w 0x160c00380010066 0x247c0c840018066 0xbc0008583007a 0xc400b40018066) (w 0x206c1078188802f 0x206c00b88810596 0x5ec43f40178f3a 0x206c11580370b12)) (q (w 0x83c4da803a805f 0xbc44082cb10ca 0x206c3be879d002e 0x72000c0070002) (w 0x20c00e4007836a 0xbe0f18086802f 0x72018c1e3037d 0x84c00e4033810a))) (q (q (w 0xee0f1816e806f 0x72020cbbb0039 0x31bc00e40499756 0x14e4bd801c80a3) (w 0x277a02ccb810039 0x78c395406183c6 0x1de4e7801c80e3 0x31a041c5e10039)) (q (w 0x45c00e408583c6 0x22e32d801c810f 0x72046c71d0039 0x78c0a340938c0a) (w 0x2660f1818c812b 0x7204dc1e3039d 0x4400e40038006 0x27610a801c8023)))) (q (q (q (w 0x742010c0210039 0x2ce400e40a183c6 0x4c5c6805c803b 0x200c3b8880108aa) (w 0x600080130f22 0x1da052c37709a5 0x2bec1d140b7855e 0x1d0c44187808173)) (q (w 0x132c3c040c18eee 0x2062c7770ef6 0x205c05340c7854a 0x8d400040a790f2) (w 0x1e003800081a3 0x206ac1070001 0x41400040dd8572 0x3be160800081c3))) (q (q (w 0x2078c1610001 0xb4c00040f385aa 0x3e615b800081ef 0x207dc9710001) (w 0x2f5400040ff9732 0x1260248000820b 0x310a083c96f0001 0x2f3c00040c7818e)) (q (w 0x14602880008213 0x2085c4390001 0x2f34000410d9492 0x1c60388000821f) (w 0x2089ca8b0001 0xe0c000411585ae 0x20e0418000822f 0x202bc0570001)))))) (q (q (q (q (q (w 0x21c000411d95f2 0x4964b68000810f 0x2046c08d0001 0x254000404d809a) (w 0x26e04d8000812b 0x2001c0030001 0x9400040118022 0x27604e8000804b)) (q (w 0x2093c15f0001 0x84000400d801a 0x24c01680768003 0x29140284017802e) (w 0x8402480508043 0x125408d4021947e 0x1b9c1d2402d892e 0x163a024c4870172))) (q (q (w 0xe042e440518006 0xc0c1838d06da 0x5c0888033195a 0x5e0018033016e) (w 0x2da028c01300a1 0x14c00680410056 0x360018033011a 0x302020c42302c5)) (q (w 0xf434a812100d2 0xc00c800d0082 0x14c05f80c480a7 0x34020803d0d4e) (w 0x312029c0030032 0x151400040778082 0x20c0038a3f09fa 0x6019808700b2)))) (q (q (q (w 0x60a003c0d5002d 0xea4435886d01ca 0xc00c80e300ca 0x1c4da808b0332) (w 0x3d4000808b01f2 0x1dea000c05301aa 0x10404e89b500ca 0x402980f50032)) (q (w 0x26d403240018006 0x21940018019013a 0x1e00680f50002 0x32c19d80050051) (w 0x1a5435a80cd0192 0x10dc09580ed0186 0xf5c067887b007a 0x1f0c43a88030042))) (q (q (w 0x21e4421831710ca 0x1442c88001000e 0x1442c380030032 0x2bd406d823c8003) (w 0x40788010800b 0x3dc15182f0800f 0x1c00e8025006e 0x42001c0030002)) (q (w 0x160c0008003028a 0x6000858b0002 0x13c62484551895 0x5ac5ed400381c6) (w 0x764588400793ce 0x3c018400d983e 0x34bc08c823d0166 0x46083812501e6))))) (q (q (q (q (w 0x5e27e80a901dd 0x7611282890145 0x69c0bf819d0149 0x94c69c402182ce) (w 0x1fa012c1450136 0x1a4014c0bd127a 0x664002810c8067 0xde03e8091040a)) (q (w 0x69c01b819901fd 0x2c2027c0f302ae 0x15842648559045a 0x272459881a70042) (w 0x55c06f83390176 0x8605e88e11a52 0x308404f8285021d 0x59c0108205003e))) (q (q (w 0x55c06f80bb1246 0x2f44708d29097e 0xe8c03c401f8a62 0x1408a89450bfa) (w 0x2ac06e823d0096 0x472010c069012a 0x6640194051825a 0xc2019c0ef00ae)) (q (w 0x1c408e823d028a 0x14406981208063 0x14e08b8001005e 0x6ea02cc17710f5) (w 0x1e63bb87430762 0xf5c229814f0885 0x1e2406683ad019e 0x1dc43bb87810ef6)))) (q (q (q (w 0x10403b81bb0ed6 0xf448f86b50d4e 0x21e406484ca80ef 0x210c40188650efa) (w 0x160c329802700ee 0x21e203bc03d0d4e 0x166421880300b2 0x2b203fc11700a1)) (q (w 0xc2041c019193e 0x4c02940878016 0x160c093808280a7 0x236000808b8026) (w 0xe404c409380a6 0x40098019009a 0x224401688748133 0x2642c78077136a))) (q (q (w 0x14c00c8093009a 0x14e009807f012e 0x4c012823d0249 0x21f4042884280ef) (w 0x26d400a80e3000e 0x10c322803d123e 0x14c03b80858b32 0x1de00985890002)) (q (w 0x41c002819900dd 0x160098001012a 0xfc18d83dd0161 0x37c00e85090992) (w 0x21e421b887f1102 0x210c401886517b6 0x142c2819110ea 0x19643e285cb00ee))))))) (q (q (q (q (q (q (w 0x10c05d8055123e 0x40098589007a 0x482002c05301d6 0x1400780d3005e) (w 0x10403c40058002 0x1aec026808d00b2 0x4c0028019008e 0x8f2002c0530002)) (q (w 0x49408482f100c2 0x1624042801301e6 0x4c00280010016 0x4945d4810a801f) (w 0x24200ec0130a3a 0x247c322819117b6 0x161400e803d0086 0x6640348589001e))) (q (q (w 0x35c08e80310242 0x2c00480130002 0x1cc0484009800a 0x1d645ed8645001f) (w 0x22c01c80431086 0x134005811d0332 0x1400980090032 0x47c17140058002)) (q (w 0xda004c0470df2 0x210c3ac8bdb00e6 0x5403685850012 0x28fc07080270b32) (w 0x10c322803d123e 0x4c00285890002 0x1d645ed800e8013 0x2e240cc81811086)))) (q (q (q (w 0x35400489b50b0a 0x191401e891f147e 0x142c480010086 0x3408940098026) (w 0x3cc00980250b0a 0x279c59b8c308017 0x8404a80370096 0xf435a80f50016)) (q (w 0x2e00980430c8a 0x26d400d85850301 0x247c00480eb0016 0x3d40008589007a) (w 0x1dea004c00501c2 0x160c03288650082 0x13400c89b50106 0x400280f50012))) (q (q (w 0x13c00a40058026 0xa448f86450452 0x344008803d0086 0x49c08381250332) (w 0x2609080690026 0xa400a81a70451 0x41401e8199123e 0x4042b480ae8017)) (q (w 0xedc21581c70412 0x1d943c381a702ce 0x35440168067101e 0x139c035800302ea) (w 0xf448f89b501fa 0x191409180470e4e 0x66400b40038086 0x220443c843f034e))))) (q (q (q (q (w 0x11c39380031006 0x14c451f80130b0a 0x242c48a3f0016 0x1fc069812100d2) (w 0x1433b80130002 0x1ec02d81968007 0x41c009812d1b36 0x2440aa80148013)) (q (w 0xcc06880690022 0x4940cc800900ae 0x247c00280f3020e 0x40218645007a) (w 0x77c3b140098026 0x39c07180890452 0x66400380a70122 0x4744da801500b6))) (q (q (w 0x191401e891f00a2 0x3ac05d87c50086 0x2400280130002 0x1433b80030b12) (w 0xc3c03d805e8017 0x5d41d484050092 0x2ec3e2805d01c6 0x28f40ad400d8b12)) (q (w 0x24fc5ed887f0efa 0x2c2c2800d1006 0x10c32c838b136a 0x42c4800901d6) (w 0x1400186770026 0x38c29b8d288017 0x1c03e80a10452 0xf448f8075002a)))) (q (q (q (w 0x2ec3e280430c8a 0x28ec3804007936a 0x5d42028487061e 0x17407183a90b0a) (w 0x4c07580bb0f8a 0x21e421b801e801b 0x3443a88031102 0x4840348123000e)) (q (w 0x2400580d3136a 0x3ac2c480430c8a 0x4c00086770006 0x141408d4003800a) (w 0x43427e88930fb6 0x4f409d8aa30262 0x31c097812d0272 0x1e2c280e101aa))) (q (q (w 0x3cc08684f9183d 0xf439280fc8013 0x50411e8009136a 0x27b41d283530076) (w 0x2042c480d70652 0x4c0008585000e 0xc07080f5000a 0xd4c1d4839e800f)) (q (w 0x17c22380e3061e 0x3d407d80c71546 0xf435a80e101aa 0x2044e840098b12) (w 0xc06a80070012 0xe00280130002 0xf403580d91005 0xc0464007936a)))))) (q (q (q (q (w 0x6941b280b48013 0x1dec08183d7168e 0x356c211841b076e 0x124401e86b501c6) (w 0x23a005c0bb1392 0x288c031836f00d2 0x27c1a9868901d2 0x109420e8443008a)) (q (w 0x1df41eb8b470192 0x200c3ce8bdb10ca 0x272412084910016 0x1c30686b50cb2) (w 0xe2c01e80430176 0x244da84e70032 0x4c001804d0002 0x2c744324007800a))) (q (q (w 0xd4c01e80e30d6a 0x8c4da83a70752 0x1c04086610056 0xc00c804d000a) (w 0x4c37b40078026 0x121c00f80748017 0x90401a87710386 0x13402e8d5b0846)) (q (w 0x191409180470d76 0x4c00c80eb0086 0x21e40cd8864801b 0x2ecc0908069001a) (w 0x13403889b50446 0x272424880050016 0x1c00080eb0176 0x2400980030032)))) (q (q (w 0x4003800b010e 0x600180050026 0x1e6c3bd842302c9 0x19435d886510e6) (w 0x407a89b5008e 0x4c001804d0032 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H1_R1_H4_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1.H4 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z29 := (m.upC 0 1 [4, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
  have Z103 := (m.upC 2 0 [0, 10, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z211 := (m.upC 4 0 [0, 12, 20] (by decide))
  have Z212 := (m.upC 4 0 [0, 12, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z218 := (m.lowC 4 0 [5, 6, 12, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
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
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z303 := (m.upC 6 0 [7, 4, 22] (by decide))
  have Z304 := (m.upC 6 0 [7, 4, 38] (by decide))
  have Z306 := (m.upC 6 0 [7, 2, 22] (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z417 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z421 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z424 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z450 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z452 := (m.upC 8 1 [0, 24, 40] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z515 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z520 := (m.upC 10 0 [11, 2, 26] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z534 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z550 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z555 := (m.upC 10 1 [14, 2, 26] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z568 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z574 := (m.upC 11 0 [10, 3, 43] (by decide))
  have Z575 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z581 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z585 := (m.upC 11 0 [3, 27, 43] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z624 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z626 := (m.upC 12 0 [13, 4, 28] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z638 := (m.upC 12 0 [4, 28, 44] (by decide))
  have Z639 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z656 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z658 := (m.upC 12 1 [14, 4, 28] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z677 := (m.upC 13 0 [12, 9, 29] (by decide))
  have Z681 := (m.upC 13 0 [12, 29, 45] (by decide))
  have Z691 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z806 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z885 := (m.upC 17 0 [16, 19] (by decide))
  have Z890 := (m.upC 17 0 [19, 21] (by decide))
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
  have Z924 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z926 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z934 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z935 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z936 := (m.upC 18 0 [22, 2, 50] (by decide))
  have Z937 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z938 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z949 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z950 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z951 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z960 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z962 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z964 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z965 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z967 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z969 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z970 := (m.sepC 19 (by decide))
  have Z971 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z974 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z983 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z986 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z997 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1000 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1007 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1008 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1009 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1010 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1011 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1021 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1025 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1027 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1032 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1037 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1038 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1039 := (m.upC 20 0 [22, 4, 52] (by decide))
  have Z1043 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1044 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1045 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1053 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1063 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1064 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1065 := (m.upC 20 1 [22, 4, 52] (by decide))
  have Z1069 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1070 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1071 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1074 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1075 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1077 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1081 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1083 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1087 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1089 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1094 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1113 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1115 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1129 := (m.sepC 22 (by decide))
  have Z1132 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1134 := (m.upC 22 0 [23, 18, 30] (by decide))
  have Z1135 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1151 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1152 := (m.lowC 22 0 [23, 20, 18, 6, 54] (by decide))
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
  have Z1185 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1188 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1192 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1198 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1213 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1215 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1217 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1223 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1226 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1231 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1235 := (m.sepC 24 (by decide))
  have Z1239 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1242 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1247 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1248 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1251 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1256 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1262 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1264 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1267 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1273 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1282 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1283 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1285 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1286 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1287 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1290 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1297 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1303 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1306 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1316 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1319 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1323 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1325 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1329 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1332 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1342 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1344 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1346 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1363 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1364 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1365 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1366 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1367 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1369 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1370 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1371 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1376 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1381 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1382 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1383 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1388 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1394 := (m.sepC 27 (by decide))
  have Z1397 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1398 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1402 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1403 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1404 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1415 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1420 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1425 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1427 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1433 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1438 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1444 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1458 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1469 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1470 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1471 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1472 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1473 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1478 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1479 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1481 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1490 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1494 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1506 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1508 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1510 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1551 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1566 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1568 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1571 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1643 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1644 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1646 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1649 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1663 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1668 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1669 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1712 := (m.pinC 33 0 (by decide))
  have Z1713 := (m.pinC 33 1 (by decide))
  have Z1719 := (m.upC 33 0 [35, 37] (by decide))
  have Z1724 := (m.upC 33 0 [37, 49] (by decide))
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
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1790 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1791 := (m.upC 34 1 [38, 50, 2] (by decide))
  have Z1793 := (m.lowC 34 1 [35, 32, 38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1856 := (m.upC 36 0 [37, 38, 4] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1862 := (m.upC 36 0 [37, 52, 4] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1867 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1868 := (m.upC 36 0 [38, 52, 4] (by decide))
  have Z1872 := (m.upC 36 0 [44, 52, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1894 := (m.upC 36 1 [38, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1917 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1922 := (m.upC 37 0 [33, 45, 53] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1929 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1942 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1943 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1948 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1959 := (m.upC 38 0 [39, 36, 34] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1982 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z1983 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z1984 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z1985 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2007 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2008 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2009 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2010 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2020 := (m.upC 39 0 [38, 47, 7] (by decide))
  have Z2021 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2026 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2027 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2065 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2071 := (m.upC 40 0 [41, 44, 8] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2077 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2115 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2116 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2125 := (m.upC 41 0 [40, 33, 57] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2134 := (m.upC 41 0 [45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2151 := (m.upC 41 1 [40, 33, 57] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2597 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2622 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2634 := (m.upC 50 1 [48, 58, 34] (by decide))
  have Z2635 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2673 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2878 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.sepC 56 (by decide))
  have Z2920 := (m.upC 56 0 [57, 48, 40] (by decide))
  have Z2921 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2922 := (m.upC 56 0 [57, 40, 24] (by decide))
  have Z2932 := (m.upC 56 0 [48, 40, 24] (by decide))
  have Z2933 := (m.lowC 56 0 [57, 58, 60, 48, 40] (by decide))
  have Z2934 := (m.lowC 56 0 [57, 58, 60, 48, 24] (by decide))
  have Z2935 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2938 := (m.lowC 56 0 [58, 60, 48, 40, 24] (by decide))
  have Z2965 := (m.sepC 57 (by decide))
  have Z2966 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2968 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2969 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2971 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2972 := (m.upC 57 0 [56, 61, 25] (by decide))
  have Z2977 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2978 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2984 := (m.upC 57 0 [61, 41, 25] (by decide))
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
  have Z3084 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3089 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3092 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3093 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3094 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3096 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3099 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3106 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3107 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3111 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3123 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3177 := (m.sepC 61 (by decide))
  have Z3190 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3194 := (m.upC 61 0 [57, 53, 45] (by decide))
  have Z3195 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3198 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3199 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3200 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3201 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3202 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3220 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3221 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3223 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3224 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3225 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3226 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3227 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3230 := (m.pinC 62 0 (by decide))
  have Z3231 := (m.pinC 62 1 (by decide))
  have Z3235 := (m.upC 62 0 [63, 46] (by decide))
  have Z3236 := (m.upC 62 0 [63, 30] (by decide))
  have Z3246 := (m.upC 62 0 [46, 30] (by decide))
  have Z3247 := (m.lowC 62 0 [63, 60, 58, 54, 46, 30] (by decide))
  have Z3253 := (m.upC 62 1 [60, 58] (by decide))
  have Z3258 := (m.upC 62 1 [58, 46] (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3361 := (m.bitC 4 0 (by decide))
  have Z3363 := (m.bitC 4 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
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
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3910 := (m.pairC 7 0 49 0 (by decide))
  have Z3911 := (m.pairC 7 0 49 1 (by decide))
  have Z3912 := (m.pairC 7 0 50 0 (by decide))
  have Z3913 := (m.pairC 7 0 52 0 (by decide))
  have Z3914 := (m.pairC 7 0 55 0 (by decide))
  have Z3916 := (m.pairC 7 0 59 0 (by decide))
  have Z3917 := (m.pairC 7 0 61 0 (by decide))
  have Z3918 := (m.pairC 11 0 13 0 (by decide))
  have Z3920 := (m.pairC 11 0 16 0 (by decide))
  have Z3921 := (m.pairC 11 0 16 1 (by decide))
  have Z3922 := (m.pairC 11 0 22 0 (by decide))
  have Z3923 := (m.pairC 11 0 26 0 (by decide))
  have Z3924 := (m.pairC 11 0 28 0 (by decide))
  have Z3926 := (m.pairC 11 0 32 0 (by decide))
  have Z3928 := (m.pairC 11 0 38 0 (by decide))
  have Z3929 := (m.pairC 11 0 42 0 (by decide))
  have Z3930 := (m.pairC 11 0 44 0 (by decide))
  have Z3931 := (m.pairC 11 0 47 0 (by decide))
  have Z3933 := (m.pairC 11 0 49 1 (by decide))
  have Z3934 := (m.pairC 11 0 50 0 (by decide))
  have Z3935 := (m.pairC 11 0 52 0 (by decide))
  have Z3936 := (m.pairC 11 0 55 0 (by decide))
  have Z3938 := (m.pairC 11 0 59 0 (by decide))
  have Z3939 := (m.pairC 11 0 61 0 (by decide))
  have Z3941 := (m.pairC 13 0 16 0 (by decide))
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
  have Z3959 := (m.pairC 13 0 59 0 (by decide))
  have Z3960 := (m.pairC 13 0 61 0 (by decide))
  have Z3981 := (m.pairC 16 0 22 0 (by decide))
  have Z3982 := (m.pairC 16 1 22 0 (by decide))
  have Z3983 := (m.pairC 16 0 26 0 (by decide))
  have Z3984 := (m.pairC 16 1 26 0 (by decide))
  have Z3985 := (m.pairC 16 0 28 0 (by decide))
  have Z3986 := (m.pairC 16 1 28 0 (by decide))
  have Z3993 := (m.pairC 16 0 38 0 (by decide))
  have Z3994 := (m.pairC 16 1 38 0 (by decide))
  have Z3995 := (m.pairC 16 0 42 0 (by decide))
  have Z3996 := (m.pairC 16 1 42 0 (by decide))
  have Z3997 := (m.pairC 16 0 44 0 (by decide))
  have Z3998 := (m.pairC 16 1 44 0 (by decide))
  have Z3999 := (m.pairC 16 0 47 0 (by decide))
  have Z4000 := (m.pairC 16 1 47 0 (by decide))
  have Z4002 := (m.pairC 16 0 49 1 (by decide))
  have Z4005 := (m.pairC 16 0 50 0 (by decide))
  have Z4006 := (m.pairC 16 1 50 0 (by decide))
  have Z4007 := (m.pairC 16 0 52 0 (by decide))
  have Z4008 := (m.pairC 16 1 52 0 (by decide))
  have Z4009 := (m.pairC 16 0 55 0 (by decide))
  have Z4010 := (m.pairC 16 1 55 0 (by decide))
  have Z4013 := (m.pairC 16 0 59 0 (by decide))
  have Z4014 := (m.pairC 16 1 59 0 (by decide))
  have Z4015 := (m.pairC 16 0 61 0 (by decide))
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
  have Z4032 := (m.pairC 22 0 59 0 (by decide))
  have Z4033 := (m.pairC 22 0 61 0 (by decide))
  have Z4034 := (m.pairC 26 0 28 0 (by decide))
  have Z4036 := (m.pairC 26 0 32 0 (by decide))
  have Z4038 := (m.pairC 26 0 38 0 (by decide))
  have Z4039 := (m.pairC 26 0 42 0 (by decide))
  have Z4040 := (m.pairC 26 0 44 0 (by decide))
  have Z4041 := (m.pairC 26 0 47 0 (by decide))
  have Z4042 := (m.pairC 26 0 49 0 (by decide))
  have Z4043 := (m.pairC 26 0 49 1 (by decide))
  have Z4044 := (m.pairC 26 0 50 0 (by decide))
  have Z4045 := (m.pairC 26 0 52 0 (by decide))
  have Z4046 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4099 := (m.pairC 32 0 59 0 (by decide))
  have Z4101 := (m.pairC 32 0 61 0 (by decide))
  have Z4103 := (m.pairC 38 0 42 0 (by decide))
  have Z4104 := (m.pairC 38 0 44 0 (by decide))
  have Z4105 := (m.pairC 38 0 47 0 (by decide))
  have Z4106 := (m.pairC 38 0 49 0 (by decide))
  have Z4107 := (m.pairC 38 0 49 1 (by decide))
  have Z4108 := (m.pairC 38 0 50 0 (by decide))
  have Z4109 := (m.pairC 38 0 52 0 (by decide))
  have Z4110 := (m.pairC 38 0 55 0 (by decide))
  have Z4112 := (m.pairC 38 0 59 0 (by decide))
  have Z4113 := (m.pairC 38 0 61 0 (by decide))
  have Z4114 := (m.pairC 42 0 44 0 (by decide))
  have Z4115 := (m.pairC 42 0 47 0 (by decide))
  have Z4116 := (m.pairC 42 0 49 0 (by decide))
  have Z4117 := (m.pairC 42 0 49 1 (by decide))
  have Z4118 := (m.pairC 42 0 50 0 (by decide))
  have Z4119 := (m.pairC 42 0 52 0 (by decide))
  have Z4120 := (m.pairC 42 0 55 0 (by decide))
  have Z4122 := (m.pairC 42 0 59 0 (by decide))
  have Z4123 := (m.pairC 42 0 61 0 (by decide))
  have Z4124 := (m.pairC 44 0 47 0 (by decide))
  have Z4125 := (m.pairC 44 0 49 0 (by decide))
  have Z4126 := (m.pairC 44 0 49 1 (by decide))
  have Z4127 := (m.pairC 44 0 50 0 (by decide))
  have Z4128 := (m.pairC 44 0 52 0 (by decide))
  have Z4129 := (m.pairC 44 0 55 0 (by decide))
  have Z4131 := (m.pairC 44 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 61 0 (by decide))
  have Z4133 := (m.pairC 47 0 49 0 (by decide))
  have Z4134 := (m.pairC 47 0 49 1 (by decide))
  have Z4135 := (m.pairC 47 0 50 0 (by decide))
  have Z4136 := (m.pairC 47 0 52 0 (by decide))
  have Z4137 := (m.pairC 47 0 55 0 (by decide))
  have Z4139 := (m.pairC 47 0 59 0 (by decide))
  have Z4140 := (m.pairC 47 0 61 0 (by decide))
  have Z4142 := (m.pairC 49 1 50 0 (by decide))
  have Z4143 := (m.pairC 49 0 52 0 (by decide))
  have Z4144 := (m.pairC 49 1 52 0 (by decide))
  have Z4145 := (m.pairC 49 0 55 0 (by decide))
  have Z4146 := (m.pairC 49 1 55 0 (by decide))
  have Z4149 := (m.pairC 49 0 59 0 (by decide))
  have Z4150 := (m.pairC 49 1 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 1 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 61 0 (by decide))
  have Z4163 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 61 0 (by decide))
  have Z4167 := (m.pairC 59 0 61 0 (by decide))
  intro h55 h57 h59 h61 h79 h80 h95 h96 h97 h109 h119 h123 h128
  have u55 := negOk (f:=f) (i:=55) (fun eq => h55 ((cell (p:=z) (x:=54) (s:=0) (by decide) (by decide)).mp eq))
  have u57 := posOk (f:=f) (i:=57) ((cell (p:=z) (x:=56) (s:=0) (by decide) (by decide)).mpr h57)
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u79 := posOk (f:=f) (i:=79) ((cell (p:=z) (x:=14) (s:=1) (by decide) (by decide)).mpr h79)
  have u80 := posOk (f:=f) (i:=80) ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mpr h80)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u109 := negOk (f:=f) (i:=109) (fun eq => h109 ((cell (p:=z) (x:=44) (s:=1) (by decide) (by decide)).mp eq))
  have u119 := negOk (f:=f) (i:=119) (fun eq => h119 ((cell (p:=z) (x:=54) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u15 := (R u79 Z724 79)
  have u16 := (R u80 Z777 80)
  have u78 := (R u96 (R u80 (R u79 Z806 79) 80) 96)
  have u76 := (R u96 (R u80 (R u79 Z809 79) 80) 96)
  have u72 := (R u96 (R u80 (R u79 Z811 79) 80) 96)
  have u112 := (R u96 (R u80 (R u79 Z813 79) 80) 96)
  have u18 := Z883
  have u82 := Z884
  have u32 := (R u96 Z1606 96)
  have u34 := Z1712
  have u98 := Z1713
  have u121 := (R u57 Z2912 57)
  have u63 := Z3230
  have u127 := Z3231
  have u125 := (R u127 (R u123 Z3253 123) 127)
  have u111 := (R u127 (R u123 Z3258 123) 127)
  have u2 := Z3893
  have u66 := Z3894
  have good : Claims4 f s2514689 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),(R Z4040 u109 109),(R u1 Z8 1),(R u1 Z8 1)⟩,(R (R Z1180 u95 95) u119 119),Z2170,Z3363⟩,⟨⟨(R u79 Z344 79),(R Z4140 u112 112),(R u79 Z344 79),(R u79 Z344 79)⟩,(R u123 Z1387 123),(R Z2460 u16 16),Z3651⟩,⟨Z638,(R u98 Z1735 98),(R (R Z2750 u119 119) u125 125),Z3830⟩,⟨(R u18 Z985 18),(R u98 Z1937 98),(R Z3016 u121 121),(R Z3934 u76 76)⟩⟩,⟨⟨⟨(R u1 Z104 1),Z4059,(R u1 Z104 1),(R u1 Z104 1)⟩,(R Z1231 u72 72),Z2229,Z3488⟩,⟨⟨(R u1 Z424 1),Z4161,(R u1 Z424 1),(R u1 Z424 1)⟩,(R u96 Z1438 96),Z2594,Z3718⟩,⟨(R (R (R u79 Z776 79) u95 95) u111 111),Z1769,Z2783,Z3863⟩,⟨Z1037,(R Z2007 u119 119),(R u123 Z3101 123),(R Z3955 u78 78)⟩⟩,⟨⟨⟨(R u1 Z207 1),(R Z4104 u109 109),(R u1 Z207 1),(R u1 Z207 1)⟩,(R Z1287 u121 121),Z2294,Z3540⟩,⟨Z515,(R (R Z1497 u95 95) u125 125),Z2652,Z3761⟩,⟨(R u82 Z907 82),(R u98 Z1826 98),Z2897,Z3886⟩,⟨Z1074,Z2031,Z3223,(R Z3998 u109 109)⟩⟩,⟨⟨⟨Z261,Z4122,Z261,Z261⟩,Z1342,Z2349,Z3591⟩,⟨Z574,(R u63 Z1566 63),Z2696,Z3800⟩,⟨Z949,Z1868,(R u57 Z2966 57),(R Z3913 u72 72)⟩,⟨Z1126,(R (R (R Z2115 u97 97) u109 109) u121 121),Z3318,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4044,(R u65 Z24 65),(R u65 Z24 65)⟩,Z1188,(R Z2191 u59 59),Z3393⟩,⟨⟨Z363,Z4145,Z363,Z363⟩,Z1398,Z2511,Z3670⟩,⟨(R (R Z669 u78 78) u109 109),(R u98 Z1740 98),Z2756,Z3837⟩,⟨(R u82 Z998 82),(R u98 Z1948 98),(R u127 (R u123 Z3061 123) 127),(R Z3939 u76 76)⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4064,(R u65 Z128 65),(R u65 Z128 65)⟩,Z1247,Z2235,Z3495⟩,⟨(R u65 Z446 65),(R Z1469 u61 61),(R (R Z2615 u55 55) u59 59),Z3724⟩,⟨(R u18 (R u1 Z840 1) 18),Z1790,Z2794,Z3874⟩,⟨Z1044,Z2011,(R Z3123 u128 128),(R Z3960 u78 78)⟩⟩,⟨⟨⟨Z218,Z4108,Z218,Z218⟩,(R u18 Z1299 18),(R Z2301 u61 61),Z3553⟩,⟨Z522,Z1508,Z2656,Z3765⟩,⟨(R u82 Z914 82),(R u98 Z1836 98),(R (R Z2907 u119 119) u128 128),(R Z3899 u72 72)⟩,⟨(R u18 Z1081 18),(R (R Z2063 u72 72) u112 112),(R (R Z3227 u125 125) u128 128),Z4005⟩⟩,⟨⟨⟨Z300,(R Z4126 u109 109),Z300,Z300⟩,(R Z1363 u59 59),(R u63 Z2385 63),Z3596⟩,⟨Z585,(R u96 Z1643 96),Z2706,Z3806⟩,⟨Z961,Z1894,(R u57 Z2972 57),(R (R Z3918 u76 76) u78 78)⟩,⟨Z1135,(R u34 Z2126 34),Z3323,(R Z4025 u112 112)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z4049,(R u65 Z29 65),(R u65 Z29 65)⟩,(R Z1203 u32 32),(R u123 Z2204 123),Z3427⟩,⟨⟨(R Z377 u16 16),Z4151,(R Z377 u16 16),(R Z377 u16 16)⟩,Z1410,(R u34 (R u18 Z2551 18) 34),Z3683⟩,⟨(R Z692 u16 16),Z1751,Z2767,Z3842⟩,⟨(R u82 Z1009 82),(R Z1982 u55 55),Z3071,(R Z3944 u78 78)⟩⟩,⟨⟨⟨Z146,(R Z4085 u112 112),Z146,Z146⟩,Z1262,Z2242,Z3508⟩,⟨Z455,(R Z1473 u61 61),(R u123 Z2622 123),Z3737⟩,⟨(R u82 (R u65 Z866 65) 82),(R Z1795 u97 97),Z2859,Z3878⟩,⟨Z1058,Z2020,Z3195,Z3984⟩⟩,⟨⟨⟨(R u65 Z231 65),Z4113,(R u65 Z231 65),(R u65 Z231 65)⟩,(R u82 Z1319 82),Z2331,Z3574⟩,⟨(R u79 Z550 79),(R u96 Z1527 96),Z2671,Z3786⟩,⟨Z924,(R u98 Z1840 98),(R u57 Z2921 57),(R Z3904 u72 72)⟩,⟨(R u18 Z1094 18),(R u57 Z2070 57),(R u63 (R (R (R Z3247 u55 55) u59 59) u61 61) 63),Z4009⟩⟩,⟨⟨⟨Z307,(R Z4131 u109 109),Z307,Z307⟩,(R Z1367 u59 59),(R u63 Z2396 63),Z3620⟩,⟨(R Z590 u16 16),(R (R u96 (R Z1654 u95 95) 96) u128 128),(R (R Z2724 u55 55) u61 61),Z3813⟩,⟨Z966,(R u34 Z1910 34),Z2991,(R Z3923 u76 76)⟩,⟨(R Z1154 u55 55),(R u98 Z2148 98),Z3328,Z4029⟩⟩⟩,⟨⟨⟨⟨(R u1 Z99 1),(R Z4055 u109 109),(R u1 Z99 1),(R u1 Z99 1)⟩,Z1215,Z2223,Z3439⟩,⟨⟨(R u1 Z417 1),Z4156,(R u1 Z417 1),(R u1 Z417 1)⟩,(R u96 Z1421 96),(R u98 (R u82 Z2577 82) 98),Z3704⟩,⟨(R Z697 u16 16),Z1764,Z2778,Z3859⟩,⟨Z1023,Z1988,(R Z3093 u59 59),(R Z3950 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z193 u66 66) u72 72) u76 76),Z4095,(R (R (R Z193 u66 66) u72 72) u76 76),(R (R (R Z193 u66 66) u72 72) u76 76)⟩,Z1282,(R (R Z2271 u76 76) u112 112),Z3525⟩,⟨(R (R (R Z506 u66 66) u76 76) u78 78),Z1490,(R u123 Z2635 123),Z3756⟩,⟨(R u82 Z901 82),(R u34 Z1802 34),(R Z2880 u55 55),Z3882⟩,⟨Z1069,Z2027,(R Z3201 u61 61),Z3994⟩⟩,⟨⟨⟨(R u65 Z238 65),Z4117,(R u65 Z238 65),(R u65 Z238 65)⟩,(R u82 Z1331 82),Z2342,Z3579⟩,⟨(R u79 Z557 79),Z1535,Z2680,Z3792⟩,⟨Z936,Z1860,(R (R (R u57 Z2934 57) u59 59) u61 61),(R (R Z3909 u72 72) u112 112)⟩,⟨(R u82 Z1109 82),Z2077,(R u63 Z3269 63),Z4015⟩⟩,⟨⟨⟨(R u79 Z340 79),(R Z4135 u112 112),(R u79 Z340 79),(R u79 Z340 79)⟩,(R u123 Z1376 123),Z2456,Z3641⟩,⟨Z625,(R u34 (R u1 Z1669 1) 34),Z2736,Z3826⟩,⟨(R u18 Z971 18),(R u34 Z1924 34),Z3010,(R Z3929 u76 76)⟩,⟨Z1161,(R u98 Z2158 98),Z3337,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z4041 u112 112),(R u1 Z10 1),(R u1 Z10 1)⟩,(R (R Z1181 u95 95) u119 119),Z2174,Z3384⟩,⟨⟨Z345,Z4142,Z345,Z345⟩,(R Z1388 u95 95),(R Z2461 u16 16),Z3654⟩,⟨(R Z639 u15 15),(R u98 Z1736 98),(R (R Z2752 u119 119) u125 125),Z3831⟩,⟨(R u18 Z986 18),(R u98 Z1942 98),(R u127 (R u123 Z3049 123) 127),(R Z3935 u76 76)⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4060,(R u65 Z125 65),(R u65 Z125 65)⟩,Z1235,Z2230,Z3489⟩,⟨⟨(R u1 Z426 1),Z4163,(R u1 Z426 1),(R u1 Z426 1)⟩,(R Z1444 u76 76),Z2597,Z3719⟩,⟨(R u18 (R u1 Z833 1) 18),Z1777,Z2787,Z3866⟩,⟨Z1038,(R (R Z2008 u111 111) u119 119),(R u123 Z3106 123),(R Z3956 u78 78)⟩⟩,⟨⟨⟨(R u1 Z211 1),(R Z4105 u112 112),(R u1 Z211 1),(R u1 Z211 1)⟩,Z1288,(R Z2297 u61 61),Z3542⟩,⟨Z516,(R (R Z1499 u95 95) u125 125),Z2653,Z3762⟩,⟨(R u82 Z909 82),(R u98 Z1827 98),Z2898,(R (R Z3895 u72 72) u76 76)⟩,⟨Z1075,Z2040,(R (R Z3224 u125 125) u128 128),(R Z3999 u112 112)⟩⟩,⟨⟨⟨Z262,Z4123,Z262,Z262⟩,Z1344,(R (R (R Z2377 u78 78) u109 109) u112 112),Z3593⟩,⟨Z575,(R u63 Z1568 63),Z2697,Z3801⟩,⟨Z950,Z1872,(R u57 Z2968 57),(R Z3914 u72 72)⟩,⟨Z1129,(R (R (R Z2116 u97 97) u109 109) u121 121),Z3319,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4045,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1192,(R Z2193 u59 59),Z3395⟩,⟨⟨Z365,Z4146,Z365,Z365⟩,Z1402,(R Z2537 u97 97),Z3675⟩,⟨Z677,(R u98 Z1742 98),Z2757,Z3839⟩,⟨(R u82 Z1000 82),Z1958,(R u127 (R u123 Z3062 123) 127),(R Z3941 u78 78)⟩⟩,⟨⟨⟨(R u65 Z129 65),Z4079,(R u65 Z129 65),(R u65 Z129 65)⟩,(R u57 Z1248 57),Z2236,Z3496⟩,⟨(R u65 Z449 65),(R Z1470 u61 61),(R (R Z2616 u55 55) u59 59),Z3725⟩,⟨(R u82 (R u65 Z859 65) 82),Z1791,Z2802,Z3875⟩,⟨Z1045,Z2014,Z3177,Z3981⟩⟩,⟨⟨⟨(R u65 Z221 65),Z4109,(R u65 Z221 65),(R u65 Z221 65)⟩,(R u18 Z1303 18),(R Z2302 u61 61),Z3559⟩,⟨Z528,Z1510,Z2664,Z3773⟩,⟨(R u82 (R Z916 u66 66) 82),(R u98 Z1837 98),(R (R Z2909 u119 119) u128 128),(R Z3900 u72 72)⟩,⟨(R u18 Z1083 18),Z2064,(R u63 Z3235 63),Z4006⟩⟩,⟨⟨⟨Z303,(R Z4127 u109 109),Z303,Z303⟩,(R Z1364 u59 59),(R u63 Z2388 63),Z3606⟩,⟨(R Z586 u16 16),(R u96 (R u80 Z1644 80) 96),Z2710,Z3808⟩,⟨Z962,(R (R Z1900 u97 97) u109 109),Z2977,(R Z3920 u76 76)⟩,⟨(R Z1151 u55 55),(R u34 Z2128 34),Z3324,Z4026⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4051,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u96 Z1210 96),(R u123 Z2206 123),Z3432⟩,⟨⟨(R Z378 u16 16),Z4152,(R Z378 u16 16),(R Z378 u16 16)⟩,Z1414,(R u34 (R u18 Z2557 18) 34),Z3684⟩,⟨(R Z693 u16 16),Z1752,Z2768,Z3849⟩,⟨(R u82 Z1010 82),(R Z1983 u55 55),Z3084,(R Z3945 u78 78)⟩⟩,⟨⟨⟨Z158,Z4088,Z158,Z158⟩,Z1264,Z2249,Z3517⟩,⟨Z460,Z1478,Z2624,Z3738⟩,⟨(R u18 Z885 18),(R Z1796 u97 97),Z2871,Z3879⟩,⟨Z1063,Z2021,(R Z3198 u61 61),Z3985⟩⟩,⟨⟨⟨(R u65 Z232 65),(R Z4114 u109 109),(R u65 Z232 65),(R u65 Z232 65)⟩,(R u82 Z1323 82),Z2332,Z3575⟩,⟨(R u79 Z551 79),(R u96 Z1528 96),Z2673,Z3787⟩,⟨Z926,Z1852,(R u57 Z2922 57),(R Z3906 u72 72)⟩,⟨(R u82 Z1103 82),Z2071,(R u63 Z3265 63),Z4010⟩⟩,⟨⟨⟨Z310,(R Z4132 u109 109),Z310,Z310⟩,Z1369,(R u63 Z2399 63),Z3632⟩,⟨(R Z591 u16 16),(R u34 (R u1 Z1663 1) 34),(R (R Z2726 u55 55) u61 61),Z3816⟩,⟨Z967,(R u34 Z1911 34),Z3003,(R Z3924 u76 76)⟩,⟨(R Z1155 u55 55),(R u98 Z2151 98),Z3331,Z4030⟩⟩⟩,⟨⟨⟨⟨(R u1 Z101 1),(R Z4056 u112 112),(R u1 Z101 1),(R u1 Z101 1)⟩,(R u96 Z1217 96),Z2224,Z3445⟩,⟨⟨(R u1 Z420 1),Z4157,(R u1 Z420 1),(R u1 Z420 1)⟩,(R u96 Z1425 96),(R u98 (R u82 Z2583 82) 98),Z3708⟩,⟨(R u80 (R u79 Z751 79) 80),Z1765,Z2779,Z3860⟩,⟨Z1025,Z1991,(R Z3094 u59 59),(R (R Z3951 u78 78) u109 109)⟩⟩,⟨⟨⟨Z194,Z4099,Z194,Z194⟩,(R Z1283 u121 121),(R (R Z2272 u76 76) u112 112),Z3536⟩,⟨(R (R (R Z507 u66 66) u76 76) u78 78),(R Z1494 u95 95),(R u123 Z2640 123),Z3758⟩,⟨(R u82 Z902 82),(R u34 Z1810 34),(R Z2881 u55 55),Z3883⟩,⟨Z1070,Z2028,(R Z3202 u61 61),Z3995⟩⟩,⟨⟨⟨(R u65 Z239 65),Z4118,(R u65 Z239 65),(R u65 Z239 65)⟩,(R u82 Z1332 82),Z2344,Z3582⟩,⟨(R Z562 u76 76),(R u96 Z1539 96),Z2690,Z3793⟩,⟨Z937,Z1862,(R (R (R u57 Z2935 57) u59 59) u61 61),(R Z3910 u72 72)⟩,⟨(R u82 Z1113 82),(R u57 Z2080 57),(R u63 Z3270 63),Z4016⟩⟩,⟨⟨⟨(R u79 Z341 79),(R Z4136 u112 112),(R u79 Z341 79),(R u79 Z341 79)⟩,Z1381,(R Z2457 u16 16),Z3642⟩,⟨Z626,(R u34 Z1719 34),(R (R Z2747 u119 119) u125 125),Z3827⟩,⟨(R u18 Z974 18),Z1929,(R Z3012 u121 121),(R (R Z3930 u76 76) u109 109)⟩,⟨Z1167,(R u98 Z2160 98),Z3339,Z4036⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z4042,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1182,Z2181,Z3390⟩,⟨⟨(R u79 Z346 79),Z4143,(R u79 Z346 79),(R u79 Z346 79)⟩,Z1394,Z2488,Z3658⟩,⟨(R u79 Z656 79),(R u98 Z1737 98),Z2753,Z3833⟩,⟨Z995,(R u98 Z1943 98),(R u127 (R u123 Z3050 123) 127),(R Z3936 u76 76)⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4061,(R u65 Z126 65),(R u65 Z126 65)⟩,(R u57 Z1239 57),Z2232,Z3491⟩,⟨⟨(R u65 Z437 65),Z4164,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1447,Z2598,Z3721⟩,⟨(R u18 (R u1 Z836 1) 18),Z1778,Z2788,Z3868⟩,⟨Z1039,(R (R Z2009 u111 111) u119 119),(R u123 Z3107 123),(R Z3957 u78 78)⟩⟩,⟨⟨⟨(R u1 Z212 1),Z4106,(R u1 Z212 1),(R u1 Z212 1)⟩,(R u18 Z1290 18),(R Z2299 u61 61),Z3543⟩,⟨Z520,Z1500,Z2654,Z3763⟩,⟨(R u82 Z910 82),(R u98 Z1828 98),Z2901,(R (R Z3896 u72 72) u78 78)⟩,⟨Z1076,Z2043,(R (R Z3225 u125 125) u128 128),(R Z4000 u112 112)⟩⟩,⟨⟨⟨(R (R (R Z295 u66 66) u72 72) u78 78),(R (R Z4124 u109 109) u112 112),(R (R (R Z295 u66 66) u72 72) u78 78),(R (R (R Z295 u66 66) u72 72) u78 78)⟩,Z1346,(R (R (R Z2378 u78 78) u109 109) u112 112),Z3594⟩,⟨Z579,(R u63 Z1571 63),Z2699,Z3803⟩,⟨Z951,Z1875,(R u57 Z2969 57),(R Z3916 u72 72)⟩,⟨Z1132,Z2117,Z3320,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4046,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1198,(R Z2195 u59 59),Z3397⟩,⟨⟨(R Z374 u16 16),Z4149,(R Z374 u16 16),(R Z374 u16 16)⟩,Z1403,(R (R Z2538 u97 97) u121 121),Z3680⟩,⟨Z681,(R u98 (R (R Z1745 u66 66) u97 97) 98),Z2761,Z3840⟩,⟨(R u82 Z1007 82),Z1959,(R u127 (R u123 Z3063 123) 127),(R Z3942 u78 78)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4081,(R u65 Z130 65),(R u65 Z130 65)⟩,(R u57 Z1251 57),Z2240,Z3498⟩,⟨(R u65 Z450 65),(R Z1471 u61 61),(R (R Z2619 u55 55) u59 59),Z3733⟩,⟨(R u82 (R u65 Z862 65) 82),(R Z1793 u97 97),Z2804,Z3876⟩,⟨Z1051,Z2016,Z3190,Z3982⟩⟩,⟨⟨⟨(R u65 Z225 65),Z4110,(R u65 Z225 65),(R u65 Z225 65)⟩,(R u18 Z1306 18),Z2329,Z3560⟩,⟨Z532,Z1519,Z2665,Z3774⟩,⟨Z917,(R u98 Z1838 98),(R (R Z2910 u119 119) u128 128),(R Z3901 u72 72)⟩,⟨(R u18 Z1087 18),Z2065,(R u63 Z3236 63),Z4007⟩⟩,⟨⟨⟨Z304,(R Z4128 u109 109),Z304,Z304⟩,(R Z1365 u59 59),(R u63 Z2390 63),Z3610⟩,⟨(R Z587 u16 16),(R u96 (R u80 Z1646 80) 96),(R (R Z2721 u55 55) u61 61),Z3809⟩,⟨Z964,(R (R Z1903 u97 97) u109 109),Z2978,(R Z3921 u76 76)⟩,⟨(R Z1152 u55 55),(R u34 Z2134 34),Z3325,Z4027⟩⟩⟩,⟨⟨⟨⟨(R (R (R u65 Z34 65) u66 66) u97 97),Z4053,(R (R (R u65 Z34 65) u66 66) u97 97),(R (R (R u65 Z34 65) u66 66) u97 97)⟩,Z1212,(R u123 Z2216 123),Z3436⟩,⟨⟨(R Z379 u16 16),Z4153,(R Z379 u16 16),(R Z379 u16 16)⟩,(R Z1415 u32 32),(R u34 (R u18 Z2560 18) 34),Z3686⟩,⟨(R Z694 u16 16),Z1754,Z2773,Z3854⟩,⟨(R u82 Z1011 82),(R Z1984 u55 55),Z3089,(R Z3947 u78 78)⟩⟩,⟨⟨⟨Z159,Z4091,Z159,Z159⟩,Z1267,Z2252,Z3521⟩,⟨Z471,Z1479,Z2630,Z3739⟩,⟨(R u18 Z890 18),Z1799,Z2872,Z3880⟩,⟨Z1064,Z2025,(R Z3199 u61 61),Z3986⟩⟩,⟨⟨⟨(R u65 Z233 65),(R Z4115 u112 112),(R u65 Z233 65),(R u65 Z233 65)⟩,(R u82 Z1325 82),Z2333,Z3577⟩,⟨(R u79 Z555 79),(R u96 Z1530 96),Z2678,Z3789⟩,⟨Z934,Z1854,(R u57 Z2932 57),(R Z3907 u72 72)⟩,⟨(R u82 Z1107 82),(R u57 Z2074 57),(R u63 Z3266 63),Z4013⟩⟩,⟨⟨⟨(R Z321 u15 15),(R Z4133 u112 112),(R Z321 u15 15),(R Z321 u15 15)⟩,Z1370,Z2446,Z3633⟩,⟨Z618,(R u34 (R u1 Z1666 1) 34),Z2732,Z3817⟩,⟨Z969,(R u34 Z1917 34),Z3004,(R Z3926 u76 76)⟩,⟨Z1156,(R u98 Z2154 98),Z3333,Z4032⟩⟩⟩,⟨⟨⟨⟨(R u1 Z102 1),Z4057,(R u1 Z102 1),(R u1 Z102 1)⟩,(R u96 Z1223 96),Z2227,Z3452⟩,⟨⟨(R u1 Z421 1),Z4158,(R u1 Z421 1),(R u1 Z421 1)⟩,(R u96 Z1427 96),(R u98 (R u82 Z2586 82) 98),Z3710⟩,⟨(R u80 (R u79 Z752 79) 80),Z1766,Z2781,Z3861⟩,⟨Z1027,Z1997,(R Z3096 u59 59),(R (R Z3952 u78 78) u112 112)⟩⟩,⟨⟨⟨(R u1 Z205 1),Z4101,(R u1 Z205 1),(R u1 Z205 1)⟩,(R Z1285 u121 121),(R (R Z2274 u76 76) u112 112),Z3538⟩,⟨(R (R (R Z511 u66 66) u76 76) u78 78),(R (R Z1495 u95 95) u125 125),(R Z2643 u119 119),Z3759⟩,⟨(R u82 Z903 82),(R u34 Z1815 34),(R Z2883 u55 55),Z3884⟩,⟨Z1071,Z2029,Z3220,Z3996⟩⟩,⟨⟨⟨Z244,Z4119,Z244,Z244⟩,Z1337,Z2345,Z3585⟩,⟨Z568,(R u96 Z1541 96),Z2691,Z3794⟩,⟨Z938,Z1866,(R (R (R u57 Z2938 57) u59 59) u61 61),(R Z3911 u72 72)⟩,⟨(R u82 Z1115 82),(R u57 Z2083 57),(R u63 Z3272 63),Z4017⟩⟩,⟨⟨⟨Z342,(R Z4137 u112 112),Z342,Z342⟩,(R u123 Z1382 123),(R Z2458 u16 16),Z3644⟩,⟨Z627,(R u34 Z1724 34),(R (R Z2748 u119 119) u125 125),Z3828⟩,⟨(R u18 Z981 18),(R u98 Z1932 98),(R Z3013 u121 121),(R (R Z3931 u76 76) u112 112)⟩,⟨(R (R Z1177 u95 95) u119 119),(R u98 Z2161 98),Z3341,Z4038⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u2 2),Z4043,(R (R u1 Z18 1) u2 2),(R (R u1 Z18 1) u2 2)⟩,Z1185,Z2185,Z3392⟩,⟨⟨(R Z349 u72 72),Z4144,(R Z349 u72 72),(R Z349 u72 72)⟩,Z1397,(R u57 Z2499 57),Z3661⟩,⟨(R u79 Z658 79),(R u98 Z1739 98),Z2755,Z3835⟩,⟨(R u82 Z997 82),(R u98 Z1944 98),(R u127 (R u123 Z3051 123) 127),(R Z3938 u76 76)⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4063,(R u65 Z127 65),(R u65 Z127 65)⟩,(R u57 Z1242 57),Z2233,Z3493⟩,⟨⟨(R u65 Z443 65),Z4167,(R u65 Z443 65),(R u65 Z443 65)⟩,Z1458,Z2604,Z3722⟩,⟨(R u18 (R u1 Z838 1) 18),Z1789,Z2793,Z3873⟩,⟨Z1043,(R (R Z2010 u111 111) u119 119),Z3111,(R Z3959 u78 78)⟩⟩,⟨⟨⟨(R u1 Z213 1),Z4107,(R u1 Z213 1),(R u1 Z213 1)⟩,(R u18 Z1297 18),(R Z2300 u61 61),Z3546⟩,⟨Z521,Z1506,Z2655,Z3764⟩,⟨(R u82 Z912 82),(R u98 Z1829 98),(R (R Z2906 u119 119) u128 128),(R Z3898 u72 72)⟩,⟨(R u18 Z1077 18),(R (R Z2059 u72 72) u112 112),(R (R Z3226 u125 125) u128 128),Z4002⟩⟩,⟨⟨⟨(R (R (R Z299 u66 66) u72 72) u78 78),(R Z4125 u109 109),(R (R (R Z299 u66 66) u72 72) u78 78),(R (R (R Z299 u66 66) u72 72) u78 78)⟩,Z1355,(R (R (R Z2379 u78 78) u109 109) u112 112),Z3595⟩,⟨Z581,(R (R Z1574 u15 15) u32 32),Z2700,Z3805⟩,⟨Z960,Z1881,(R u57 Z2971 57),(R Z3917 u72 72)⟩,⟨Z1134,(R u34 Z2125 34),Z3321,(R Z4024 u109 109)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4048,(R u65 Z28 65),(R u65 Z28 65)⟩,Z1201,(R Z2196 u59 59),Z3399⟩,⟨⟨(R Z375 u16 16),Z4150,(R Z375 u16 16),(R Z375 u16 16)⟩,Z1404,(R (R Z2539 u97 97) u121 121),Z3682⟩,⟨Z691,Z1746,Z2762,Z3841⟩,⟨(R u82 Z1008 82),(R Z1979 u55 55),(R u123 (R Z3068 u121 121) 123),(R Z3943 u78 78)⟩⟩,⟨⟨⟨Z139,(R Z4083 u109 109),Z139,Z139⟩,Z1256,Z2241,Z3500⟩,⟨(R u65 Z452 65),(R Z1472 u61 61),(R (R Z2620 u55 55) u59 59),Z3735⟩,⟨(R u82 (R u65 Z864 65) 82),(R Z1794 u97 97),Z2805,Z3877⟩,⟨Z1053,Z2019,Z3194,Z3983⟩⟩,⟨⟨⟨(R u65 Z227 65),Z4112,(R u65 Z227 65),(R u65 Z227 65)⟩,(R u82 Z1316 82),Z2330,Z3572⟩,⟨(R Z534 u15 15),Z1520,Z2666,Z3784⟩,⟨Z922,(R u98 Z1839 98),(R u57 Z2920 57),(R Z3902 u72 72)⟩,⟨(R u18 Z1089 18),(R u57 Z2067 57),(R u63 Z3246 63),Z4008⟩⟩,⟨⟨⟨Z306,(R Z4129 u109 109),Z306,Z306⟩,(R Z1366 u59 59),(R u63 Z2394 63),Z3613⟩,⟨(R Z588 u16 16),(R u96 (R u80 Z1649 80) 96),(R (R Z2722 u55 55) u61 61),Z3810⟩,⟨Z965,(R u34 Z1906 34),Z2984,(R Z3922 u76 76)⟩,⟨(R Z1153 u55 55),Z2140,Z3327,Z4028⟩⟩⟩,⟨⟨⟨⟨Z88,Z4054,Z88,Z88⟩,(R u96 Z1213 96),(R Z2218 u111 111),Z3437⟩,⟨⟨Z406,Z4154,Z406,Z406⟩,(R Z1420 u32 32),(R u34 (R u18 Z2561 18) 34),Z3697⟩,⟨(R Z695 u16 16),Z1763,Z2776,Z3858⟩,⟨Z1021,Z1985,(R Z3092 u59 59),(R Z3949 u78 78)⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u72 72) u76 76),Z4093,(R (R (R Z189 u66 66) u72 72) u76 76),(R (R (R Z189 u66 66) u72 72) u76 76)⟩,Z1273,Z2257,Z3524⟩,⟨Z472,Z1481,(R u123 Z2634 123),Z3741⟩,⟨(R u18 (R Z900 u2 2) 18),(R u34 Z1800 34),Z2878,Z3881⟩,⟨Z1065,Z2026,(R Z3200 u61 61),Z3993⟩⟩,⟨⟨⟨(R u65 Z237 65),Z4116,(R u65 Z237 65),(R u65 Z237 65)⟩,(R u82 Z1329 82),Z2339,Z3578⟩,⟨(R u79 Z556 79),Z1533,Z2679,Z3791⟩,⟨Z935,Z1856,(R (R (R u57 Z2933 57) u59 59) u61 61),(R (R Z3908 u72 72) u109 109)⟩,⟨(R u82 Z1108 82),(R u57 Z2076 57),(R u63 Z3267 63),Z4014⟩⟩,⟨⟨⟨(R Z322 u15 15),(R Z4134 u112 112),(R Z322 u15 15),(R Z322 u15 15)⟩,(R u123 Z1371 123),Z2449,Z3639⟩,⟨Z624,(R u34 (R u1 Z1668 1) 34),Z2733,Z3823⟩,⟨Z970,(R u34 Z1922 34),Z3007,(R Z3928 u76 76)⟩,⟨Z1158,(R u98 Z2157 98),Z3335,Z4033⟩⟩⟩,⟨⟨⟨⟨(R u1 Z103 1),Z4058,(R u1 Z103 1),(R u1 Z103 1)⟩,(R u96 Z1226 96),Z2228,Z3458⟩,⟨⟨(R u1 Z423 1),Z4160,(R u1 Z423 1),(R u1 Z423 1)⟩,(R u96 Z1433 96),(R u98 (R u82 Z2587 82) 98),Z3716⟩,⟨(R u80 (R u79 Z755 79) 80),Z1768,Z2782,Z3862⟩,⟨Z1032,(R (R Z2005 u111 111) u119 119),(R u123 Z3099 123),(R Z3954 u78 78)⟩⟩,⟨⟨⟨(R u1 Z206 1),Z4103,(R u1 Z206 1),(R u1 Z206 1)⟩,(R Z1286 u121 121),Z2280,Z3539⟩,⟨Z512,(R (R Z1496 u95 95) u125 125),Z2647,Z3760⟩,⟨(R u82 Z906 82),Z1824,(R Z2884 u55 55),Z3885⟩,⟨Z1072,Z2030,Z3221,(R Z3997 u109 109)⟩⟩,⟨⟨⟨Z249,Z4120,Z249,Z249⟩,Z1341,Z2348,Z3589⟩,⟨Z573,(R Z1551 u78 78),Z2692,Z3799⟩,⟨Z948,Z1867,Z2965,(R Z3912 u72 72)⟩,⟨(R u82 Z1120 82),Z2086,Z3317,Z4018⟩⟩,⟨⟨⟨(R u79 Z343 79),(R Z4139 u112 112),(R u79 Z343 79),(R u79 Z343 79)⟩,(R u123 Z1383 123),(R Z2459 u16 16),Z3647⟩,⟨Z628,(R u34 (R Z1729 u2 2) 34),(R Z2749 u119 119),Z3829⟩,⟨(R u18 Z983 18),(R u98 Z1936 98),(R Z3015 u121 121),(R Z3933 u76 76)⟩,⟨(R (R Z1179 u95 95) u119 119),Z2166,Z3361,Z4039⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
