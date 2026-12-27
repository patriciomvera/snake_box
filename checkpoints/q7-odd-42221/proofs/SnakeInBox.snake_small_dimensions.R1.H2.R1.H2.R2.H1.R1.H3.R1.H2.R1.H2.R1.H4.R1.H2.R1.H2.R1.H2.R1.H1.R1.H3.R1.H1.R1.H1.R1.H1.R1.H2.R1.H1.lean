import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit013446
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 6 z).toNat + (adjacent 36 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 6) +
      (l.filter w.contains).countP (adjacent 36) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 36 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 6, 36, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 6, 36, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 6 (by decide)
  have h2 := bound 36 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit013446
namespace Q7.Orbit013446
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
    (ports : Ports p a b c d e len = [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit013446
namespace Cert013446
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
end Cert013446
namespace Cert013446
open Q7.Orbit013446
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 6, 36, 56]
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
end Cert013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446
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
end Q7.Orbit013446
namespace Q7.Orbit013446
open Cert013446

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 6 36 56 = [0, 1, 3, 4, 4, 6] := by decide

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
end Q7.Orbit013446

namespace Q7.Orbit013446
open Cert013446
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 6, 36, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit013446


open Q7.Orbit013446 Cert013446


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
private def s2481618 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 125359358771296) (lf 155653) (lf 155653)) (lf 1392794) (lf 141302345474209) (lf 3326269)) (node (lf 3422773267) (lf 56630687899719) (lf 1925227) (lf 3342703)) (node (lf 53328528793629) (lf 62128917192777) (lf 13577312605488510992464) (lf 136349643374616)) (node (lf 90673421238059478307602444) (lf 14967087323) (lf 141304359002337) (lf 139650057355316))) (node (node (node (lf 11074183301) (lf 138554572243056) (lf 11074183301) (lf 11074183301)) (lf 12684992669) (lf 129757943210180) (lf 3162443)) (node (lf 117108525670533) (lf 119310502125765) (lf 68726792429645) (lf 3473785)) (node (lf 1008894837821505680) (lf 12544200349672429617172) (lf 1007715) (lf 131951865233436)) (node (lf 16040452267) (lf 68725987057741) (lf 3252619) (lf 15301640259))) (node (node (lf 24740957921293) (lf 4362575921) (lf 66527500755045) (lf 3539285)) (node (lf 50029725442067) (lf 1925325) (lf 139104127590605) (lf 3473791)) (node (lf 99517413499043) (lf 1540295950055694406) (lf 17181909208) (lf 16107044904)) (node (lf 62126769446929) (lf 123709890863261) (lf 3162383) (lf 14227767375))) (node (node (lf 1302673) (lf 97926681079912863791333380) (lf 66528037642281) (lf 3391845)) (node (lf 103914386186389) (lf 14832738501) (lf 69826438291503) (lf 17046683655)) (node (lf 10920940892388331913224) (lf 48933972287513) (lf 140754468831420) (lf 136350985551916)) (node (lf 12148048020) (lf 69825364451415) (lf 3195179) (lf 17047347326)))) (node (node (node (node (lf 1327236) (lf 138553498501216) (lf 1327236) (lf 1327236)) (lf 68723839311925) (lf 9445746396616225063072) (lf 3375425)) (node (lf 46732801122323) (lf 15436726471) (lf 16040943787) (lf 3457393)) (node (lf 35736342732817) (lf 101553310987325458780586000) (lf 13577312605488242360368) (lf 94568469331996)) (node (lf 130303739125925) (lf 14967070875) (lf 141304224751857) (lf 1695808))) (node (node (node (lf 73735) (lf 139654889193596) (lf 73735) (lf 73735)) (lf 139100905971885) (lf 1062977070777794724) (lf 3342667)) (node (lf 954862087519248516) (lf 8560262142083443769540) (lf 132507057873125) (lf 3219847)) (node (lf 1351843) (lf 14564368581) (lf 8523817079) (lf 11543085096)) (node (lf 62125695688749) (lf 68725718556701) (lf 3416479) (lf 17046683715))) (node (node (lf 9887797121270329483268) (lf 565315) (lf 62129454243913) (lf 3473751)) (node (lf 119857371906203) (lf 128657491869900) (lf 9298240007368016167116) (lf 10469212167)) (node (lf 125906229502117) (lf 66526426882133) (lf 8389615723) (lf 98967589650476)) (node (lf 97318457409680) (lf 139103053717661) (lf 3326223) (lf 15034081376))) (node (node (lf 1695903) (lf 112713432342661) (lf 136904835916005) (lf 3539301)) (node (lf 8117414155484147122316) (lf 663631) (lf 140203907735783) (lf 98966247473176)) (node (lf 1342130966160048171) (lf 136904298930389) (lf 69826975227967) (lf 12080144436)) (node (lf 8120705077) (lf 140202699612319) (lf 3440941) (lf 126458065109076)))) (node (node (node (node (lf 4630618117) (lf 136354743648356) (lf 4630618117) (lf 4630618117)) (lf 33538661785629) (lf 7181492323) (lf 3178821)) (node (lf 46732801122309) (lf 44535120453641) (lf 68727060930667) (lf 3359091)) (node (lf 53330676293649) (lf 132506252353737) (lf 141303419314385) (lf 109961632350236)) (node (lf 8707655931444491223180) (lf 68725987057755) (lf 9482770506747171700960) (lf 15301640256))) (node (node (lf 40134926082057) (lf 69823350956079) (lf 13208400238713586335814) (lf 3211601)) (node (lf 2214797333) (lf 8560262142083443769480) (lf 130307900350637) (lf 3441021)) (node (lf 55528088969251) (lf 121510599237829) (lf 8523800663) (lf 13422362664)) (node (lf 35737416605737) (lf 123709890977949) (lf 3547567) (lf 13422477384))) (node (node (lf 95118293049477) (lf 46734412161093) (lf 57731273269289) (lf 3318163)) (node (lf 51129505521677) (lf 5436448781) (lf 9298240007367613317292) (lf 524295)) (node (lf 1026915284114751620) (lf 53332287348761) (lf 1711436586065690716) (lf 11543371820)) (node (lf 33538661834773) (lf 9298167940976811278492) (lf 3440925) (lf 15436734566))) (node (node (lf 5435957261) (lf 125908377247941) (lf 136904835915977) (lf 3457383)) (node (lf 4228112411) (lf 1712335) (lf 140203773452463) (lf 10201194520)) (node (lf 129204227498147) (lf 136903762026649) (lf 14093884496544902398014) (lf 116560312827956)) (node (lf 4362412057) (lf 12986944728738600517712) (lf 3424565) (lf 139652204838996)))) (node (node (node (node (lf 11074084997) (lf 136354877866086) (lf 11074084997) (lf 11074084997)) (lf 11658630518499183001628) (lf 13134568226422340206628) (lf 3408201)) (node (lf 99516071190661) (lf 99135754527527676485877828) (lf 62129722662989) (lf 3375481)) (node (lf 123705863954585) (lf 1794261) (lf 9445818464107209818288) (lf 10469687324)) (node (lf 7449468971) (lf 68725718605853) (lf 3162371) (lf 16912449600))) (node (node (lf 110511187435657) (lf 4362592317) (lf 16040911047) (lf 3391829)) (node (lf 10805780617) (lf 876623) (lf 132507057823917) (lf 3359103)) (node (lf 55528894308389) (lf 12618104422856315822150) (lf 1693419988264484952) (lf 704552)) (node (lf 62126769446957) (lf 123709890928845) (lf 3178765) (lf 131954818023496))) (node (node (lf 647185) (lf 55530236715013) (lf 66527500738633) (lf 3473761)) (node (lf 85837127663781805736280076) (lf 6241755149) (lf 69826572574823) (lf 15435874311)) (node (lf 1892527) (lf 53332287332425) (lf 14020088513050138345532) (lf 123156845821996)) (node (lf 103915996881045) (lf 69825498701915) (lf 3391779) (lf 16644694136))) (node (node (lf 5436088337) (lf 954875284611965060) (lf 136905372803273) (lf 3162479)) (node (lf 1302683) (lf 1712209) (lf 9372026984762097385646) (lf 123155503644696)) (node (lf 1417261) (lf 136903761928345) (lf 140754603065566) (lf 126455917625396)) (node (lf 1405189057927249944) (lf 12986944728738332016672) (lf 3211577) (lf 16107044950))))) (node (node (node (node (node (lf 155655) (lf 126458870415456) (lf 155655) (lf 155655)) (lf 1548349) (lf 141302345375905) (lf 3244351)) (node (lf 1220629) (lf 98531217785703672605851654) (lf 109412288176133265261609002) (lf 3375473)) (node (lf 53330676293663) (lf 53331750363153) (lf 13577312605488510992432) (lf 138548666662936)) (node (lf 97318390292645) (lf 1810651) (lf 141304358969585) (lf 548928))) (node (node (node (lf 13221666949) (lf 139654083887216) (lf 13221666949) (lf 13221666949)) (lf 16980091053) (lf 129757943210148) (lf 3195211)) (node (lf 117110136348821) (lf 119311039013063) (lf 68726792429613) (lf 3506553)) (node (lf 1335331) (lf 1531274456747122708) (lf 1007667) (lf 136349911810076)) (node (lf 1958063) (lf 68725987057693) (lf 3293443) (lf 15435874371))) (node (node (lf 24740957888517) (lf 4362575905) (lf 57731273498697) (lf 3359063)) (node (lf 1270064574955216914) (lf 1794255) (lf 139104127590573) (lf 3506559)) (node (lf 125905692565667) (lf 1777753) (lf 16712007896) (lf 16643981352)) (node (lf 91880723694654925561987088) (lf 139103322218653) (lf 3211535) (lf 14228774996))) (node (node (lf 1433745) (lf 97926681115943859833552900) (lf 62129453998121) (lf 3424613)) (node (lf 121508719763613) (lf 15906480325) (lf 110621361574202983892762670) (lf 85772107743256)) (node (lf 1400875) (lf 66526963769417) (lf 140754468700348) (lf 138550008840236)) (node (lf 103366241058964) (lf 69825364418591) (lf 3244331) (lf 14227783764)))) (node (node (node (node (lf 1089541) (lf 139653010145376) (lf 1089541) (lf 1089541)) (lf 35738221912093) (lf 6913040483) (lf 3408193)) (node (lf 46731190542357) (lf 1646665) (lf 130857723322538) (lf 3482023)) (node (lf 53328528777233) (lf 101553901283135817486237712) (lf 13577312604388730732592) (lf 98966515908636)) (node (lf 130304812884139) (lf 1794203) (lf 141304224751841) (lf 14227767360))) (node (node (lf 581639) (lf 139100905971869) (lf 1892455) (lf 3457357)) (node (lf 1302681) (lf 7969930299079227113608) (lf 139104396091627) (lf 3375485)) (node (lf 11476967587) (lf 14564368533) (lf 8121147495) (lf 12080021544)) (node (lf 35737416622121) (lf 68725718491165) (lf 3449251) (lf 13422420040))) (node (node (lf 86321394720901) (lf 581699) (lf 62129454243881) (lf 3490135)) (node (lf 1286173) (lf 1679437) (lf 9298240007368016167084) (lf 327687)) (node (lf 125905692565637) (lf 48934106603545) (lf 8389615707) (lf 11543248940)) (node (lf 3557187619) (lf 139103053652125) (lf 3408153) (lf 15301640271))) (node (node (lf 1695919) (lf 125908377215173) (lf 128108608659657) (lf 3359079)) (node (lf 8117414157133615890572) (lf 647239) (lf 140203907735727) (lf 10201071640)) (node (lf 1342130966160039970) (lf 123709622493337) (lf 69826438225983) (lf 109963242962996)) (node (lf 3557105689) (lf 1008928926708908190) (lf 3457325) (lf 131955623329876)))) (node (node (node (node (lf 2483200005) (lf 138553766936676) (lf 2483200005) (lf 2483200005)) (lf 68723570810925) (lf 6913024035) (lf 3227973)) (node (lf 86321931657349) (lf 48933703852101) (lf 59930565189677) (lf 3391859)) (node (lf 87045020344130017658339344) (lf 123709085524113) (lf 141303419314353) (lf 10469629980)) (node (lf 8707709976289488437388) (lf 53332555816989) (lf 1157564759124410608) (lf 15435874368))) (node (node (lf 79791760533807327459983364) (lf 69823350956063) (lf 13208400242012188368966) (lf 3244369)) (node (lf 10330573015638421438472) (lf 8560262142083443753096) (lf 139104127639725) (lf 3473789)) (node (lf 55528357404707) (lf 119311307415701) (lf 7986798679) (lf 647208)) (node (lf 26941055115281) (lf 139103053766869) (lf 3383707) (lf 123158724870216))) (node (node (lf 112710479093893) (lf 55530505183301) (lf 66528037642341) (lf 3375457)) (node (lf 51131384602653) (lf 6241755205) (lf 1957999) (lf 13422362631)) (node (lf 1433763) (lf 66526426882121) (lf 1711436586065690684) (lf 13892943916)) (node (lf 4094074917) (lf 9298167940976408625308) (lf 3522845) (lf 16107044943))) (node (node (lf 2214731785) (lf 117111747289221) (lf 136905372803301) (lf 3506535)) (node (lf 6375596059) (lf 1695943) (lf 9372026984762366017742) (lf 13892780056)) (node (lf 15772000427) (lf 136904298930377) (lf 140754603065566) (lf 12080300084)) (node (lf 8120705065) (lf 106389051217826615441096736) (lf 3473717) (lf 15033172054)))) (node (node (node (node (lf 13221568645) (lf 138553901154406) (lf 13221568645) (lf 13221568645)) (lf 12685058221) (lf 13134550210374361710628) (lf 3424585)) (node (lf 117108257235077) (lf 99135754527523827993837576) (lf 62129722662957) (lf 3408249)) (node (lf 88521223381137) (lf 1786068) (lf 9445818464106941382832) (lf 123155772080156)) (node (lf 7449600047) (lf 53332555767885) (lf 3187075) (lf 17046683712))) (node (node (lf 83572548509828) (lf 35738356260897) (lf 130857454854342) (lf 3424597)) (node (lf 14563942553) (lf 12175328519692063703106) (lf 139104396091597) (lf 3383707)) (node (lf 55528088969221) (lf 1540295950055702615) (lf 141303956185305) (lf 15033172008)) (node (lf 35737416572945) (lf 139103322218709) (lf 3195149) (lf 136352864600136))) (node (node (lf 647199) (lf 55531042086981) (lf 66527500738601) (lf 3490145)) (node (lf 85837127663781805736230924) (lf 100344827939109294114897932) (lf 62129856897071) (lf 16107044871)) (node (lf 15436464290) (lf 66526963769429) (lf 1711436585126035516) (lf 125355869110316)) (node (lf 103366241058964) (lf 69825498701911) (lf 3408169) (lf 16912449615))) (node (node (lf 14026940553) (lf 1026932878649892996) (lf 1117024664621465828) (lf 3211631)) (node (lf 14966579355) (lf 53331750395977) (lf 1974385) (lf 125354526933016)) (node (lf 59926403915789) (lf 1117015867454554312) (lf 17114710238) (lf 131953475846196)) (node (lf 1540266) (lf 12986944727638820388896) (lf 3227961) (lf 16643981398))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 131956428636256) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 35738221977645) (lf 8302034753247350751392) (lf 3277119)) (node (lf 29139004465171) (lf 13826064583) (lf 16040960235) (lf 3408241)) (node (lf 35736342732825) (lf 62127843385361) (lf 111225344864161882050265136) (lf 139648178307096)) (node (lf 103915728511147) (lf 14832853147) (lf 141304358969569) (lf 13422362688))) (node (node (node (lf 13221798021) (lf 138555109113976) (lf 13221798021) (lf 13221798021)) (lf 16980091037) (lf 127558718357668) (lf 3244363)) (node (lf 117110136283269) (lf 128106595131529) (lf 59930162339885) (lf 3539321)) (node (lf 3422904355) (lf 1531272257522401300) (lf 811059) (lf 138548935098396)) (node (lf 1450033) (lf 68725718556749) (lf 3326211) (lf 16643981379))) (node (node (lf 42334217805837) (lf 4362477601) (lf 57731273498665) (lf 3408215)) (node (lf 10671595675) (lf 1925327) (lf 130307497500845) (lf 3539327)) (node (lf 125906229436579) (lf 53332287348821) (lf 140754200363224) (lf 16912449576)) (node (lf 132503030849709) (lf 139103053717709) (lf 3244303) (lf 704591))) (node (node (lf 1695889) (lf 117111747322053) (lf 66527500509225) (lf 3457381)) (node (lf 6936696433977169445004) (lf 15906611405) (lf 132507192090855) (lf 10200875032)) (node (lf 58826892337187) (lf 53332287234073) (lf 139104060407996) (lf 139649520484396)) (node (lf 4362510377) (lf 105785658223678075989245982) (lf 3309867) (lf 123159530176596)))) (node (node (node (node (lf 4630585349) (lf 126459138850916) (lf 4630585349) (lf 4630585349)) (lf 68723839311917) (lf 7181475939) (lf 3522881)) (node (lf 46731190509573) (lf 44535120453701) (lf 1941613) (lf 3506545)) (node (lf 53330676293661) (lf 101553901350691461298454544) (lf 141303419363565) (lf 10469507100)) (node (lf 130303739125901) (lf 1810525) (lf 141304224686305) (lf 704576))) (node (node (lf 1122313) (lf 139100905906333) (lf 108203214782563847118798918) (lf 3490125)) (node (lf 1294488) (lf 8560226109437932765320) (lf 132507057873069) (lf 3391869)) (node (lf 1400995) (lf 14832804037) (lf 8121147479) (lf 524328)) (node (lf 62125695688745) (lf 123709890978005) (lf 3482023) (lf 13893173320))) (node (node (lf 95117487743109) (lf 811075) (lf 66527500755017) (lf 3359067)) (node (lf 33537319477269) (lf 5436448837) (lf 8855504637150434525356) (lf 11543085063)) (node (lf 125906229436549) (lf 53332287348809) (lf 8523833435) (lf 11543273516)) (node (lf 3557187603) (lf 9298167940976811344076) (lf 3195163) (lf 15302516836))) (node (node (lf 113261375897744) (lf 117111478853765) (lf 136905372803303) (lf 3408231)) (node (lf 4228128799) (lf 778319) (lf 140203773485287) (lf 10201096216)) (node (lf 11745468587) (lf 136903762026697) (lf 14093884496544902529118) (lf 12080242740)) (node (lf 8120606761) (lf 1843297) (lf 3522861) (lf 136353669906516)))) (node (node (node (node (lf 4630683653) (lf 139653278580836) (lf 4630683653) (lf 4630683653)) (lf 68723570810909) (lf 1876069) (lf 3227975)) (node (lf 99516339658901) (lf 44535120437257) (lf 68726792478765) (lf 3506547)) (node (lf 87046200935750735069642768) (lf 132505178546321) (lf 9445818464107210014928) (lf 13892812828)) (node (lf 7449485359) (lf 68725718605909) (lf 1157564759124345056) (lf 16107044928))) (node (node (lf 84122371432581) (lf 1432179870104141854) (lf 16040927463) (lf 3342673)) (node (lf 10268876937) (lf 647245) (lf 139104396091621) (lf 3506557)) (node (lf 29140078370853) (lf 990910679573102740) (lf 2039929) (lf 1695784)) (node (lf 62125695672361) (lf 121510733455517) (lf 3211529) (lf 125357748158536))) (node (node (lf 112711552966797) (lf 55531042054213) (lf 62129454227529) (lf 3408225)) (node (lf 51129237020685) (lf 5167947789) (lf 62129856929895) (lf 704519)) (node (lf 15503581347) (lf 48934106505241) (lf 1711436586065559612) (lf 116559775957036)) (node (lf 3557072917) (lf 1826911) (lf 3178785) (lf 16107823216))) (node (node (lf 3288473609) (lf 125907840311429) (lf 132506789388489) (lf 3539303)) (node (lf 6375858207) (lf 1827023) (lf 8855513644349823500462) (lf 116558433779736)) (node (lf 15771984035) (lf 123709622395033) (lf 17181958382) (lf 123157382692916)) (node (lf 8120705049) (lf 12986944728738600517664) (lf 3506485) (lf 15301640278)))) (node (node (node (node (lf 10000375941) (lf 139653412798566) (lf 10000375941) (lf 10000375941)) (lf 12685058205) (lf 13134568226422339960868) (lf 3457353)) (node (lf 117110136316053) (lf 99135754527527676485877768) (lf 68727060930637) (lf 3424633)) (node (lf 123705863938201) (lf 1744981) (lf 1007735) (lf 125354795368476)) (node (lf 1450159) (lf 68725987057749) (lf 3195139) (lf 13422362691))) (node (node (lf 109960827576452) (lf 4362592305) (lf 1908841) (lf 3473749)) (node (lf 972865490711117960) (lf 1695949) (lf 139104396091565) (lf 3408255)) (node (lf 55528894341157) (lf 1540295949653041222) (lf 140754200363224) (lf 15301640232)) (node (lf 62126769446953) (lf 123709890928797) (lf 3293453) (lf 138551887888456))) (node (node (lf 647215) (lf 55531042021381) (lf 57731139051561) (lf 3514795)) (node (lf 103914654638235) (lf 14027432133) (lf 69826572574767) (lf 16643981319)) (node (lf 3288670245) (lf 53332287332377) (lf 141304224522429) (lf 126455380754476)) (node (lf 12617949348) (lf 53332690001951) (lf 3424553) (lf 16913129596))) (node (node (lf 14027071633) (lf 1026937276964839556) (lf 1080992019110461640) (lf 3285391)) (node (lf 1826975) (lf 62127843418185) (lf 62129856946257) (lf 126454038577176)) (node (lf 90673421238059478307651620) (lf 1008925627771322520) (lf 141304359002361) (lf 136351522422836)) (node (lf 1540250) (lf 141302345474265) (lf 3277113) (lf 16912449622))))) (node (node (node (node (node (lf 1335429) (lf 136354475212896) (lf 1335429) (lf 1335429)) (lf 35738221977629) (lf 9445746397715736690848) (lf 3350935)) (node (lf 46731190509587) (lf 126457663258823) (lf 15906726059) (lf 3441009)) (node (lf 53328528777241) (lf 62128917192721) (lf 13577312605488510795824) (lf 10469310492)) (node (lf 103915460059301) (lf 1827035) (lf 141304358904033) (lf 647232))) (node (node (node (lf 7231862348606289805445) (lf 139654620758136) (lf 7231862348606289805445) (lf 7231862348606289805445)) (lf 103915996946589) (lf 129757741613220) (lf 3293515)) (node (lf 954848893111279748) (lf 128107132035209) (lf 68726792233005) (lf 3187075)) (node (lf 10699552943005631807523) (lf 1531274456545656852) (lf 1666398940256026674) (lf 139648446742556)) (node (lf 35737416622125) (lf 51132995575837) (lf 3350935) (lf 16912449603))) (node (node (lf 9887797112474236461060) (lf 11806208975238779502624) (lf 66528037642343) (lf 3424599)) (node (lf 14698127515) (lf 1925339) (lf 139104127393965) (lf 10200743943)) (node (lf 99517413499013) (lf 48934106603593) (lf 8523849851) (lf 17046683688)) (node (lf 132503030833297) (lf 121510330736797) (lf 3260687) (lf 1695830))) (node (node (lf 1433759) (lf 125907840344261) (lf 132506789404901) (lf 3506533)) (node (lf 8117288054694580748428) (lf 8707854109071898083468) (lf 140203907735787) (lf 94568200896536)) (node (lf 58827026554915) (lf 123709622493385) (lf 2089087) (lf 12080119860)) (node (lf 4362510361) (lf 140202833862875) (lf 3326251) (lf 125358553464916)))) (node (node (node (node (lf 1409392645) (lf 131956697071716) (lf 1409392645) (lf 1409392645)) (lf 68723839311901) (lf 6778806307) (lf 3547567)) (node (lf 46732801187861) (lf 48933703852103) (lf 62129722712165) (lf 3539313)) (node (lf 53330676293657) (lf 132506252353741) (lf 141303419347121) (lf 10469531676)) (node (lf 130304812884133) (lf 53332555817045) (lf 141303956250849) (lf 15033172032))) (node (node (lf 40134926016521) (lf 1135011022027194524) (lf 13208400242012188368994) (lf 3178833)) (node (lf 1253401) (lf 8560262138234951729288) (lf 139104127639781) (lf 3416479)) (node (lf 1351717) (lf 14295802005) (lf 8523800679) (lf 548904)) (node (lf 62126769446959) (lf 139103322218715) (lf 3514795) (lf 116561655005256))) (node (node (lf 95118293082253) (lf 1613893) (lf 66527500754985) (lf 3211615)) (node (lf 51129505521685) (lf 7315529805) (lf 9298226494919463764140) (lf 12080021511)) (node (lf 810742502000967812) (lf 66526963769431) (lf 2072701) (lf 109962706092076)) (node (lf 1482805) (lf 9298167940976811344028) (lf 3326235) (lf 15435874383))) (node (node (lf 1187857) (lf 125907571875973) (lf 132506789404873) (lf 3424615)) (node (lf 6375612447) (lf 909391) (lf 140203773485231) (lf 109961363914776)) (node (lf 11611234467) (lf 119311307448473) (lf 14093884496544902529086) (lf 13893009460)) (node (lf 8120606745) (lf 53332690051153) (lf 3178801) (lf 138552693194836)))) (node (node (node (node (lf 9463472261) (lf 131956831289446) (lf 9463472261) (lf 9463472261)) (lf 68723570745373) (lf 13134568226422340206660) (lf 3375433)) (node (lf 117108525703317) (lf 48933166948361) (lf 68727060930661) (lf 3252619)) (node (lf 88521357631641) (lf 8855446076609906966728) (lf 8892402629997261095088) (lf 116558702215196)) (node (lf 4228243499) (lf 51133398294557) (lf 1157563659344281824) (lf 16643981376))) (node (node (lf 110511187370117) (lf 1432213954964602910) (lf 15638257863) (lf 3375445)) (node (lf 14563877013) (lf 745551) (lf 132507057823949) (lf 3539325)) (node (lf 55528357437477) (lf 52232775721031) (lf 8121032793) (lf 14227767336)) (node (lf 35737416605713) (lf 139103053766813) (lf 3227913) (lf 126457259802696))) (node (node (lf 385041) (lf 46734143692805) (lf 62129454227497) (lf 3440993)) (node (lf 85837127663781805736280084) (lf 7315628109) (lf 69826572574827) (lf 15301640199)) (node (lf 1892515) (lf 66526426882073) (lf 14020088513050138345532) (lf 11543429164)) (node (lf 11363464594523139899412) (lf 53332690034775) (lf 3211553) (lf 16643981391))) (node (node (lf 5435957257) (lf 125908377182341) (lf 136904835899593) (lf 3457387)) (node (lf 1319071) (lf 1958095) (lf 9372026984762365821102) (lf 10201251864)) (node (lf 1053937981860438178) (lf 136904298930329) (lf 17181958366) (lf 125356405981236)) (node (lf 8120508441) (lf 12986944728738600452128) (lf 3522869) (lf 15435874390)))) (node (node (node (node (lf 13221601413) (lf 136355548954736) (lf 13221601413) (lf 13221601413)) (lf 16980091061) (lf 130307766132901) (lf 3490121)) (node (lf 99516339626117) (lf 99135754527527676485861384) (lf 68727060930605) (lf 3449251)) (node (lf 123705863905425) (lf 1531274456747122756) (lf 974947) (lf 126454307012636)) (node (lf 1433771) (lf 53332555767837) (lf 3227907) (lf 704579))) (node (node (lf 1155085) (lf 4362592289) (lf 62129454243941) (lf 3490133)) (node (lf 1269787) (lf 1794253) (lf 132507057627309) (lf 3441023)) (node (lf 55528894275589) (lf 12618104422856315822150) (lf 17181909224) (lf 15435874344)) (node (lf 62125695639569) (lf 139103322218701) (lf 3326221) (lf 139651399532616))) (node (node (lf 9961593105864873607174) (lf 97926090784102505085681668) (lf 66528037642313) (lf 3375461)) (node (lf 121506840682651) (lf 14832771277) (lf 69826438324327) (lf 16912449543)) (node (lf 7046766629) (lf 66526426865737) (lf 140754468831452) (lf 131952938975276)) (node (lf 12617949332) (lf 69825498701855) (lf 3522857) (lf 17046683727))) (node (node (lf 7674638256168252833928) (lf 1630279) (lf 1117024664621465800) (lf 3309935)) (node (lf 1318945) (lf 62128917192781) (lf 62129722695761) (lf 131951596797976)) (node (lf 90673421184014633310388236) (lf 12765696389844770185242) (lf 141304359002353) (lf 138550545711156)) (node (lf 12617859226) (lf 141302345474257) (lf 3326265) (lf 17046683734))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x20ae3f1834f0fc9 0xe4e1c983d707e9 0x17be2e086a70bdd 0x1ab4416c6af0d35) (w 0x20c62d585f0905f 0xaec2cf86970c49 0x1abc31c4833800a 0x1edc2278730906b)) (q (w 0x18362d8860c906f 0x167a41cc68b0cc9 0x19aa2cfc0050b42 0x20ee32f85a18d76) (w 0x1ab241ec3710a81 0x2106305883f8d5e 0x18fa421c3430645 0x52421148458b5e))) (q (q (w 0x13c03f48478972 0xe8c1fa48498236 0x17c2d385c89097 0x172610e81e28b4f) (w 0x1552426c11f00d9 0x1aec355484f8752 0x1a4629385550d22 0xb222fbc5b10bed)) (q (w 0x191a428c3c10762 0x215635f88538d3e 0x2242bc3c90ac9 0x216e0a28859829a) (w 0xcea42ec3db07e9 0x1a722d9c5b30c86 0x84004485f8d3e 0x19bc34f86be90c3)))) (q (q (q (w 0x1ae635d86b890c7 0x274432c21f03bd 0x21a642d81dc90cf 0x782435c43d0a85) (w 0x21be04e886d90b6 0x21c61cf810d07e9 0x216c439c21f03b9 0x19be34f866e90eb)) (q (w 0x1a0a43bc14903b9 0x20fc34248798d72 0x21f6197842690f7 0x1ab443fc6af0ca9) (w 0x150a441c3f51103 0x197432d488586e2 0x221e234853e8cb7 0x14f2444c3c90ac5))) (q (q (w 0xca4212488b88e6 0x223e16383d0911b 0xaec2e186a90c45 0x136c26a889180be) (w 0x225635d86829127 0x77c44bc12910c1 0x3ec064489983ba 0x227635c86529137)) (q (w 0x1fea44fc4690a79 0x16143f648a186f2 0x198a451c7e50fe2 0x17a62f486638d3e) (w 0x22961bc836f0fd9 0x1782453c8350d35 0x11dc2a145e18d52 0x130e26185609153))))) (q (q (q (q (w 0xfec43fc87f0c71 0x173635485cc9157 0x195a456c3490649 0xb7413e48af8b56) (w 0x107216ec2b1055e 0x17a625181810bd2 0x1a14458c6af0cc1 0x22d6285841d1167)) (q (w 0x198245bc26b0849 0x1a2c2f5482d905a 0x16c42e945eb8d66 0x174e32e86b48b63) (w 0x22e6332868b0c79 0x22ee20584410835 0x154a45ec68b0d65 0x4822f5c1810bd6))) (q (q (w 0x128c2a948bf8806 0x1a6c29c48c18a8e 0x15d22d4c5a91187 0x8a40ee48c589d2) (w 0xb8c170855e918f 0x12341c6855e9193 0x23360a088c69197 0x1512467c52d0e71)) (q (w 0x8243b148d186f2 0x15f429e48d3840a 0x19ae44a866a91ab 0x158a44ac4790a79) (w 0xf6c2b848d7844a 0x1e4425a879491b3 0x23762be856291b7 0xaea46fc21b03f9)))) (q (q (q (w 0x128c2f546238c46 0x238e459850a91c3 0x1082472c4d90a01 0x5b40fd48e784d6) (w 0x1b406281fc91d3 0x148c2aa48eb91d2 0x22fe07b88be91db 0x16be2d7863f064d)) (q (w 0x1ac4477c69f0c75 0x1ac2479c32711e3 0x151c2a948f58d3e 0x704183850a91ef) (w 0x23ee205841891f3 0x166e2cd86210575 0x12ac310c4bb0591 0x23fe254842091fb))) (q (q (w 0x10ea480c0ab00d9 0x12d42af490389ca 0x241e2738574920b 0x22484c46b116d) (w 0x1812485c14b0286 0x8dc302c5c70cfa 0x1aec321423780be 0xc6407c80c88c87)) (q (w 0x14842a9490d8402 0x1984356890f8832 0x118c180829c8cc3 0x213608c884c9223) (w 0x244e2ac85210831 0x16ac2d686b10cca 0x10922d5c5f10be6 0x9c421345ad84de)))))) (q (q (q (q (q (w 0x24561bb85408be3 0xc8248bc4770a79 0x954192432184aa 0xc861ac83209233) (w 0x102c48dc49b0831 0x247e1cf8320923b 0x115420e4921811e 0xde42a1492384aa)) (q (w 0x249e2058416924b 0xfea312c6250575 0x162c40549298602 0x177634f85dc9257) (w 0x1502496c8a70645 0x11c429e492f86f2 0x24ce05181de9263 0x17a49ac09d03bd))) (q (q (w 0x125c2a945c38b86 0x199645e8664926f 0x70e0e185ef00bd 0x142a2f7c2810861) (w 0x24e62a988bd90f6 0xc8a49dc8f10645 0x954493493d8c72 0x11e41b98544924f)) (q (w 0x24fe1ce83228a8b 0x104e20884131065 0x15644a0c6650831 0x15524a1c5230a4a) (w 0xa724a2c93f11e2 0x12342b249478606 0x198635786609293 0x16524a5c1770401)))) (q (q (q (w 0x150c4a6c54108f2 0x18a631482ba929f 0xc8a4a8c3a30aa9 0x12ec2af4953811e) (w 0x191e457864692ab 0x190c30b48af87ea 0x256614c89578672 0x10ea4adc4490502)) (q (w 0x229c18f495d89d2 0x16de34b85b6914f 0x14e231cc639063d 0x184a4afc52d08a6) (w 0x166400246138d2e 0x46c07545998d4e 0x14b429c404f809e 0x258e2a3857092c3))) (q (q (w 0x5da4b2c3d70671 0x23d42aa49678912 0x25a61a487f291eb 0xf3e1e982bf079d) (w 0x142a1e9c4750841 0x127c407496b8602 0x1abc31c496d8946 0x18fc2e9855a8c73)) (q (w 0x1a7c31d831e8ba7 0x18fe2ad863b8d62 0x114c20c851f0a71 0x25c60f6872c92df) (w 0x146e17b82f10a35 0x25ce0f781ed0dc9 0x20dc232844d0e7d 0x21464288706906f))))) (q (q (q (q (w 0x1ab24bac0930179 0xd243c645a98b52 0x25de1c281fc8d5b 0x171a4b4c35b12d1) (w 0x181402f45c78cfa 0x19f62a385548c0b 0x17524bcc4d30a11 0x17c08985c10d4e)) (q (w 0xfc414683388227 0x25ee12a831e8bab 0x25f61f183e11121 0x15d24bfc0c903f9) (w 0x111c29c4981890a 0x1abc49e44478a56 0x20be4178550927b 0x8844c1c17303f5))) (q (q (w 0x24ee49d8554930b 0x23d24c3c3810aed 0x101234ec69d0a8e 0xb2247ac3750622) (w 0xc7a4c4c4c50962 0x5bc0fd498b849e 0x1b24c7c009131b 0x220e2c1c7038a)) (q (w 0x4e4396499180a2 0x265629284189327 0x1072475c22111d5 0x15ea4cbc6a11072) (w 0x1184407499987aa 0x1674002499b88b6 0x181630282348b3b 0x15b428180f5037e)))) (q (q (q (w 0x26762b78503035a 0x10ba2e3c5c700bd 0x14224cfc4d90816 0x6844b349a185f2) (w 0xfae17a83ea92cf 0x13da27cc2f709f1 0xbdc27944f785ee 0x20ae4b4882a89e7)) (q (w 0xc5a27ac2f709e9 0x163c2a2431785e2 0xc36174830c8a8b 0xa0a184c2e90611) (w 0xa401942838056 0x97e124825e8067 0xf92131c24904c5 0xbbc27143e585da))) (q (q (w 0x986124826089c7 0x22fa185c2e90615 0x110447d48bf80fa 0x214639a885092d3) (w 0x104a4b0c34f12c1 0x14cc4ad4413849a 0x17561a685d492b7 0x122d2c5a50009)) (q (w 0x171402f40058b46 0x17e2e0805e8b47 0xaea093c5d9024d 0x18b416d42bb8c4e) (w 0xb6e31582da8b83 0x120a1bfc64d06fd 0x1a4c29344838cee 0x149e34a85268b8b))))))) (q (q (q (q (q (q (w 0x18721bfc6bb06fd 0x1a2c33845d98d16 0x189e34586888c3b 0x120a16dc68b05b5) (w 0x197430f44838d16 0x18ae32e864a8c3f 0x49a2e0c65d0b81 0x1abc2e241278d5e)) (q (w 0x186e34f861a8b8b 0x177a2f6c60f0bd9 0x1a9c33c45df8c1e 0x17e353805e8c1f) (w 0x16722ddc6a90b75 0x1aa4311459d8d52 0x185634b86148c47 0x16f22fdc6970bf5))) (q (q (w 0x194400245bd8ca2 0xaee32882ba800b 0x173a2dfc6070b7d 0x181c2f345cf8c0e) (w 0x17fe30385fe8bcf 0x1692300c6070c01 0x92c14145a58c0e 0xbcc143428385d6)) (q (w 0xa161798284850f 0x25da144c2f30511 0x5cc16446078442 0x125c3a0462d8f12) (w 0x7342cf464b8e7a 0x13240c941cb8396 0x22420e6c277004a 0x14f2264c1af0922)))) (q (q (q (w 0xb8c13c453d88da 0x11a4326c4250846 0x19760dc850a8ca3 0x1a1a338c1371239) (w 0x142a33bc50b0bba 0x162c3c74679836a 0x1a2e1ea85768d13 0x1a4e32983d507e9)) (q (w 0x1a5601883651221 0x14fa34bc6b90add 0x1a9e2c4869f88da 0x248a354c14103b9) (w 0x27c00446af8936 0x24462be879a8d77 0x6ce0d980410301 0x24761ec83df1121))) (q (q (w 0xa0a4bbc61b0d0d 0x15ba141c5a30c2a 0x236230ac52f09b2 0x9fc14c48d98a62) (w 0x134c210843b049e 0x189c2858509091a 0xbec48e49a38bb2 0xe6c314491d8606)) (q (w 0x95420d49a5871e 0x126c18088b4934f 0x215419c48b5836a 0x24441948558ada) (w 0x68c27b49a98112 0x11a421144f78876 0x22c1cf83229357 0x196c34649ad86ba))))) (q (q (q (q (w 0x26c64598502935f 0xb224d9c1370831 0x8b438549b58ede 0x4dc45c8418936f) (w 0x26ee45886189373 0xc2c4dec59b0c5d 0x102c2228418937f 0x8c411985a29383)) (q (w 0x2716269843a9387 0x1e2416449c784fe 0x272e25785649393 0x224243cc8790a05) (w 0x14c43fd49cd84b6 0x99e13383d2939f 0xf4e26b848f0a05 0x10624e8c38f0645))) (q (q (w 0x15b2247c48f081a 0x150a4e9c4d90a5e 0x275e1b989d588e2 0xb224ecc14703b5) (w 0x96c31149db8e6a 0x15b24eec48f083a 0x15c24efc2ef05da 0x1e52076c0ed01de)) (q (w 0xc8a077c79b0afe 0xbb41fc40d381a6 0x8ac38449e185d2 0xbbc28449e38452) (w 0x80c0f149e585d2 0x27a6115870c93cf 0xfea4f5c38f07e9 0x4c420c49ed8216)))) (q (q (q (w 0x6d40de874a8263 0x27c6296833a93df 0x188640787cd0c41 0x13044f9c7d50591) (w 0x131c4f949f5896a 0x12ec3ca44bd897a 0x27d431049f39392 0x27d63ee82c88c43)) (q (w 0x123c4ee84990c45 0x27de321833c93bb 0x1f2c3d086d71121 0x4c6207813093f3) (w 0x27ee17482ef0a01 0xfc24fec62f0611 0x224ffc2e905da 0x12742a84a01828a))) (q (q (w 0x89c3ac4a03874a 0x17842e14a058e36 0x1b243878890940f 0x1894207859e9413) (w 0x283620684169417 0x26ca507c149084d 0x5040044a11881a 0x77450ac1471427)) (q (w 0x1dac2388778942f 0x286e041893e9433 0xcea50ec0211425 0x28862988a1f87b6) (w 0x140c18382ff1125 0xd2c19148938a16 0x28961138a169447 0x150a513c5d90c79)))))) (q (q (q (q (q (w 0x24e2514c47706e6 0x1552515c49f036a 0x26ca516c3950c76 0x23bc4bd4a2f8946) (w 0xd641ce85550d62 0x52411381dc92f7 0xce44e3856c9463 0x271e29886430d72)) (q (w 0x154c519c87b0a01 0x14c41ed856c946b 0x20e43598552946f 0x28ee51784a31473) (w 0x108251ec4d30859 0x21ec2814a3f849e 0x15d2521c8f71483 0x124c50844ef89de))) (q (q (w 0x24060ac89009423 0x170a522c3110565 0x36c07880490b76 0x3f405645bb81ae) (w 0x2926140833c948f 0x105a525c021014d 0x4b40bb4a4d9362 0x7944ed4a4f833e)) (q (w 0x68c2ba4a51936a 0x91c420855294a7 0x141a420c1b9093e 0x15ca2abc55710f6) (w 0x176432c4a3d947a 0x295e2be854094ab 0x26be1fd89af0a15 0x19ca52cc57d0ae9)))) (q (q (q (w 0x4344d74a5b8c56 0x26be1cf830106b2 0xc7a52ec3690a81 0x20d43224a5f9172) (w 0x19cc315833894c3 0x10c2532c42d14c7 0x10b2533c6490c3a 0x126c281466b8cd6)) (q (w 0xc04231850894d3 0x29b61bc891694d7 0x1422537c3d50ae5 0x102c5334a718cd6) (w 0x9413c4a678886 0xe3c1cd89a884f3 0x26a609c89c0871f 0x185a4e0c09503bd))) (q (q (w 0x29ce14c842d0b42 0x11a53ac87f063d 0x10822dcc05f0b72 0x29de4d5827984f2) (w 0x10b253cc2810865 0xfe253dc6150a42 0x2740f04a7d8602 0x2a06239842494ff)) (q (w 0x2a0e1ed83dd046d 0x80c20c86650ab5 0x2a160f081df025e 0x1484417c82f0a71) (w 0x5240f04a878a3e 0x267e21f899e9513 0xfc2323c6470671 0xc7a545c5511102))))) (q (q (q (q (w 0xa72546c65b0baa 0x29c2547c4490502 0x2a46224828109b6 0x8c430a88630865) (w 0x25dc284486389b2 0x2a4e0178305151e 0x2a5624b84551271 0xa7a54bc93d0ca9)) (q (w 0x41c4254a27944e 0x2a6e44085549533 0x2512441c8830aa9 0xdb42a14945873a) (w 0x2a7e2a48552953b 0x13260d784c91122 0x142254fc491153d 0x2152550c44b09b6))) (q (q (w 0xf8429884d90502 0x2a96239853e9547 0x156a553c5210aa1 0x4e447d48bd917a) (w 0x6d445e48fb892e 0x28f61ea8a3c9553 0x2242555c61d0c79 0xfc2556c3dd07ae)) (q (w 0x20fc3224aaf8c8e 0x2ace12a89589563 0x150a55ac58f1115 0x18e43364ab788d2) (w 0x2aee2a585549573 0x155255ec5851229 0x25962a589651562 0x26ee20b89bb0531)))) (q (q (q (w 0xcd2558c5830a7d 0x136443c4abf812e 0x25dc14f4ac18c2a 0x125c526429f8a16) (w 0x21e643c856e92ef 0x29362b8889d07e9 0x43c1ae839d07e9 0x2b1610181dc9587)) (q (w 0xcfa563c643067d 0x199447b433f8502 0x152424a85529593 0x2b36233895c9597) (w 0x142a567c00d04c5 0x211a03ac07500ee 0x4e420e446788ce 0x2b4e2bf88c495a3))) (q (q (w 0x10ba56ac35f0649 0x3dc05e4ad7832a 0x20b6416841895b3 0x2aea56dc3d70ba9) (w 0x250446043998732 0x282e2068a0a9283 0x77255dc30107e1 0x1f6447e4add828a)) (q (w 0x2994290885491fb 0xa04298834d07b6 0x1ae44be857094cb 0x2a5435582fd060a) (w 0x21e426b84dd0aa6 0x151c298849708aa 0x2b86012800895bf 0xb22571ca7507e1)))))))) (q (q (q (q (q (q (q (w 0x151c4a847158e2a 0x854103879892a3 0x2b961d18882842b 0x1e12573c3130565) (w 0x1ce2574c73103ca 0x2bae39b873b068a 0x1baa576c01b04f9 0x2bc60f28aef83d6)) (q (w 0x2bc439681e70dc9 0x198c4ca81d695e7 0x14c41f08340932b 0xe742aa4af58c86) (w 0x1aac11e869695ef 0x14bc26c88f71486 0x3e405646978a8e 0x102c21f842e81f3))) (q (q (w 0x19cc315833a95f3 0x2bee1ed84d915f2 0x1aac57cc5a115f1 0xbd42b94afd89b2) (w 0x89c0ed4aff85ee 0x80c04189449603 0x2a5e54b83f4928b 0x2c0e205843f0831)) (q (w 0xf5419d4b05892e 0x2c262be853e960f 0x2022585c5b30ca5 0x298419d46898d12) (w 0x2c3e2c78794961b 0x2c463cd85830f29 0x2c4e3ca85890f31 0x2c1257dc53115f5)))) (q (q (q (w 0x1d52564c4971592 0x1d9258ac78b0372 0xfd258bc7630afa 0xd441ce8b199616) (w 0x7844a281dc9637 0xe8c3714945868a 0x2c7e10688c0963b 0x2c6c0588b0d127d)) (q (w 0x2c361d4893a8163 0x22c1d485d30645 0x2c6e10e81de8ba7 0x15ea283c4d30a0d) (w 0x125c5214b2192ce 0x2c61ed80b09647 0x2c2592c2170e19 0xe7c54b40b18a62))) (q (q (w 0x23c449f4b27821a 0x74c0ea855b1653 0x13842b741d3873a 0x1542595c52f0462) (w 0x2be43414b2d90f6 0x136424b843f0a06 0x127c47b4b2f8a5e 0x2cce4e387929663)) (q (w 0x2c259ac48d0841 0x28e458240b186a2 0x296c19e4b37892e 0x78259dc4311673) (w 0x2cfe0418b3d825e 0x23bc33183210836 0xc86221840b04aa 0x156a5a0c0f90401))))) (q (q (q (q (w 0xe8c440c3fb1102 0x4344404b43820e 0x1cc55648818746 0xa741fd83f109aa) (w 0x186c32d842d15ae 0x1aac35886b50b42 0x14cc18088bd0ab6 0x19ac28040738502)) (q (w 0xc940ea89228cd7 0x2b5e12a88ef0cc6 0x2d0a2acc63b0ab1 0x29ba5a1c3650602) (w 0x18ac3334a6f89a6 0xfce32b83f2968b 0x149a5a3c2290ac1 0x1c72293c33d0c56))) (q (q (w 0x151c2b64b498d76 0x1ba410486ea9697 0x102c59d4b4d8e06 0xce259dc2810886) (w 0x102c2f74b4f87b6 0x4441fd45ef8886 0x22c48f43038606 0x22ae083839f1156)) (q (w 0x2d4622484d914c9 0x2d4e09e849b1605 0x1dca058c0b10e71 0x3e40fe4b5596a2) (w 0x289e513831e96af 0x13dc160848514ed 0x127c4094a778876 0x2d6e257856096b3)))) (q (q (q (w 0x7be3a181ef0e55 0x2d760fb81eb0ef9 0x140a5afc0a10011 0x7ba0d4c49b0352) (w 0xa044fb41ef96ba 0x2d861a687fa96bb 0x1fc17380df0191 0x61c0c1818903fa)) (q (w 0x37e02680250032 0x60e20584430831 0xb220c3cb550ed5 0x4fc20d4b558fc2) (w 0x87c2b1413f84b2 0x2d96016829e96c7 0x2d9e18084490531 0x106a5b4c6390c31))) (q (q (w 0x208a5b5c32503aa 0x27dc32f4b6d88e6 0x102c22182550836 0x2dc61a38b6f8502) (w 0x9542188aab0649 0x2aae2058281068e 0x29125b9c12d02b5 0x26440754a4586ea)) (q (w 0x2dd63ec82c89323 0x1e3a25ec4b30979 0xd244f84b77961e 0x99e25b826693e3) (w 0x28b2493c443124d 0x6b45504a2d8a96 0x28263898a089543 0x2a8a4c7c221131d)))))) (q (q (q (q (q (w 0x112c47d4aa38a9a 0x2206107888091f7 0x27da455c3611155 0x14c442a4b798a66) (w 0x25f6176897c90ab 0x2ab2548c5331521 0xbb45414aad85da 0x2dee2988b4e9507)) (q (w 0x2cea48ec2ed1239 0x14cc5b84b7d86aa 0x7e00f81cc96e3 0x2a4a0e6c4631169) (w 0x14bc43148b588c6 0x224e4f2889290c7 0x2672264c1c10991 0xb04268499d93be))) (q (q (w 0x190c51044cb8996 0x151c2aa86ab068a 0x83442044d1873a 0x28862998b7c9083) (w 0x73200fc273003d 0x6fc45a41cd826e 0x2a4e1a28afa916b 0x157a039c44900e5)) (q (w 0x12b44fa4afb8766 0x4a400444ad897e 0x12dc25489f4897f 0x2dfe23c8a9c96fb) (w 0x2258dc0951635 0x2e0e04c8b8182ae 0x2e161d483471275 0x7ea5c3c3a10ab5)))) (q (q (q (w 0x31c0fe4487890e 0x128c12a85589713 0x15c40cd856c8ab3 0x128c09b85ea8ae3) (w 0x2b5612a8ad49717 0x20be1ce835b105d 0x26c25c6c2550399 0x13f41f849b189b2)) (q (w 0xf662a683d90ada 0x1d1a27ec2c1111d 0x251a2b6c74116a2 0x161c40f402f805e) (w 0x1e3a447c827100e 0x154a4a3c79b0b0a 0xb942b14b8f8a3a 0x2e4e2be8b918ac2))) (q (q (w 0x10725cac3790509 0x11743dc4b97892e 0x118c3da4b99901e 0x1cfa5cccb9908ae) (w 0x2e6e39e8741087e 0x2e762228457102d 0x2e74406844b101d 0x8245644b9b9736)) (q (w 0x1ce42b6873e973b 0x1e4a2b6c73b0e62 0x1e543c2879b16a2 0x115439e4b9f8f1e) (w 0x23625d0c4fb1732 0x6f440248d98a8e 0xc0454a4ba38e76 0x50c26285f0974b))))) (q (q (q (q (w 0x2e9e110898c8be3 0x2ea63bd81bd0e55 0xacc15584710511 0x1cfc5ce872c9757) (w 0x1cf43a287410e8e 0x4bc20c4b9d8e56 0x2ebe26c8b22975b 0x7cc5d8c1ed0ecd)) (q (w 0x27f62cd89fc9767 0x1dca5dac3770809 0x6540b04bb78a62 0x1f9c22d87ec9773) (w 0x8242684bbb8e6e 0x20e4358890e977b 0x24f22f9c5f31062 0x9745cb48318106))) (q (q (w 0x2c0a09dc4570276 0x266c40f49b19362 0xdcc142499b8e82 0x2f0654e8284977f) (w 0x238e22a830111c5 0x2f0e17b82f30875 0x1e225e2c46d0875 0x1f6439a8bc783e6)) (q (w 0x1f445e1846d1793 0x82451c4bcb8faa 0x1cd40ee876f1352 0x1f843c485470f9a) (w 0x2f3617a82f70af6 0x2f325e7c0a50011 0x62c0c48bcb091a 0x293c3ee87d50972)))) (q (q (q (w 0x12f4527418b858a 0x62e16182c50316 0x151c5e5c57b0fc1 0x1dba5e6c2f505ee) (w 0x2f463c4821b03ca 0x2bfa0ddc1bb048d 0x23da57fc7e10b06 0x198c35887890412)) (q (w 0x1dba57fcaff1352 0x2bfe2468aff142e 0x2f4457f8bc50fa1 0xb0c17b84bd095a) (w 0x12b639a87d505e6 0x32225ec5890a7d 0x1a40fd8201044a 0x105425684cf0586))) (q (q (w 0x1a60c582c5057a 0x22143e184d10f8d 0x1f243f081f10de6 0x83428d858f0b06) (w 0x1ac03287890392 0x12e45be84730ea6 0xb1403487cd0c42 0x2f2439a87d50586)) (q (w 0x62e5e387d880d3 0x12b60ee8a4b03bd 0x12e617a82f70af5 0x1722267c1110b4d) (w 0x78a28dc12f0146 0x9bc00441e3942a 0x188610f87dc8b93 0x145c03588470391))))))) (q (q (q (q (q (q (w 0xbc417b8bc908e6 0x294403280690faa 0xb0c16282bd0f12 0x90c11c8a4c8fb3) (w 0xe74268853107b6 0x22141a187c30f8e 0x151c0f886f30a86 0x1f242c487dd0e6a)) (q (w 0x14542c187e10b1e 0x1f5417b82f100d2 0x83451d42439792 0x1f1e10d8a168a2b) (w 0x10f45e685150ea6 0x1f3423687d10816 0x90c52887350fb2 0xb0c15e87d51792))) (q (q (w 0x2d1c0e44243858a 0xbc417b85890a32 0x1a43ea806b00ca 0x90c3ee40659792) (w 0xb1415e8a5100ca 0xf6c44140658586 0xa04533833880d3 0x1943c441c987b6)) (q (w 0x90e2348bc280cb 0x2702178c1e50f11 0x23c42a845198456 0x1f2612a8497063e) (w 0x27e0ee809f097d 0x56a3eac12902a1 0x2c9a3ecc24315ba 0x843ea47dd87b6)))) (q (q (q (w 0x1f6450b81dd03be 0xa543d6406b80d6 0x10ec20e847102c2 0x1adc35885df0cc6) (w 0xbdc5e685531456 0x80c3c481bd05e6 0x19424d845700d6 0x188412187cd026e)) (q (w 0x86c3a9424380d6 0x1f82121c06b0486 0x1e240de8baf0972 0x1f44225806b0406) (w 0x2f2a179c0650486 0x1acc313850309b2 0x21bc3e183a90ab6 0x1d4c24f81f10de6))) (q (q (w 0x1f3410e821b0e2a 0xbd415e82f705e6 0x1e240de82c3058a 0x1f44225806b0406) (w 0x1ac31080650486 0x194178876e80cb 0x1ae06680d280cb 0x2d5a064c0cb0191)) (q (w 0xe344a440cd815e 0x90e24f855281a7 0x1f52032c0650315 0x7740108a1510b6) (w 0xaf611389c08317 0x1cd2161c49d170d 0x127c521406580ca 0x114c41742c58372))))) (q (q (q (q (w 0x9413d42f1892e 0xbd618389ec85e7 0x150217bc28116cd 0x94418f44b98b16) (w 0x49e0b481268c43 0x1c941e383b513e9 0x183c31741698fde 0x1bce13583348c1f)) (q (w 0x1fda38ac5310fe5 0x2cd239ac5310a5e 0x115c20c4753849e 0x1e26298878c8edf) (w 0x1cf23d6c4710e61 0x125c51a47c388d2 0x20e420b47cd88aa 0x1f5611288888fa3))) (q (q (w 0x85439282090e19 0x52c13a84288fb3 0x28413983348853 0x10a626284288fc3) (w 0x234c3cc82130e95 0x4e424b84189113 0x14741ce87c891e3 0x1b6032806c9293)) (q (w 0x2132475c06511d5 0x1940e2484d80ca 0xb2603282c8838b 0x2622480c0651201) (w 0xcb4213406580ca 0x1d5c299875c865b 0x27b629987f29313 0x292e39f85330e71)))) (q (q (q (w 0xcd2526c3310841 0x41c1f94a51871a 0xc041b286950c36 0x1e34299879287e7) (w 0x130e11684c295ff 0x2cd63f8857d0fdd 0x2d1e40e85330ffd 0x2d5a5bec5330f19)) (q (w 0x16144044b878406 0x24ac4144baf8afa 0x2bc579492b975e 0x29461278a50975f) (w 0x15d25e1c9490f09 0x12cc4ed4bc5886a 0x2bc5c34bc7876e 0x294e529815a970f))) (q (q (w 0x24125e4c51d126d 0x11843dc4bcb8afe 0x12ac4f94bcd88ca 0x9b419a49f38f2a) (w 0x2576237895c84db 0xb225e8c52d0f19 0xf1c3f04bd38976 0x23c628f88f08fc3)) (q (w 0x1ed2138c2710591 0x7f25eac46508b6 0x2a6c4944bd7844a 0x8243f74a9b8a3a) (w 0xf2c2b24bd98f16 0x14c437b43cb898e 0x2d1a5eec70517b7 0x13c47547358e6a)))))) (q (q (q (q (q (w 0x1ce40f2878c968f 0x2f860f2874697bf 0x2f7c2988be38f36 0x1e445c6874a97cb) (w 0x1e2c3448b130f0a 0x18ec33e46898e5a 0x1e263c4879a97cf 0x269a29ec58f0a79)) (q (w 0x209a4d3c51f08ba 0xd6418f49cf939e 0x24945794be984aa 0xc6c303804e97d7) (w 0x1f6444488eb016e 0x6f453546078406 0x2906520855294d7 0x23bc2ab8753063d))) (q (q (w 0x155454d86b1048a 0x1d0439b8301073a 0x2ba40f2873b0e8a 0x2adc44283430c0e) (w 0x147421d84d315e6 0x155e5848beb050a 0x1d0439e89490e6d 0x2ba40f2873b0e8a)) (q (w 0x2bcc2a188850686 0x2f945848beb0aae 0x181e08d80bc8aaf 0x2f254dc03900d9) (w 0xd343d74beb806a 0xd643d84bed8fc6 0x25225f6cbed068a 0x1d0439e873715d6)))) (q (q (q (w 0x2ba40f2873b0e8a 0x2f94558855697df 0x2fc6063831a8aaf 0x2fce10187d903fa) (w 0x1234477898b0841 0x2fcc2aa8a350d62 0xe74231830109a6 0x2e543cc87850876)) (q (w 0x221c55b857d06f2 0x22143c583450a3a 0x2fce3c68baf0dd6 0x15f41bc8bc30f31) (w 0x22143c5853f0a86 0xd143ca8bf30f22 0x2ebc37588850f16 0x1cb4558878f0f1a))) (q (q (w 0x2f122abcbe50aae 0x2f0e2ab8be50afa 0x24c303c0350c0d 0x1f64444898f1202) (w 0x276c2408aac97e7 0xcd41c683c707e2 0x105c12782530632 0x6bc331865b012e)) (q (w 0x1ac435a87070382 0xc045e48881152a 0x1cf4398864b069a 0x1b2c39d87450e82) (w 0x2fbc5ef81e50e5e 0x147c28e853b17e6 0x2f0c5798471087a 0x2f142ab846908da))))) (q (q (q (q (w 0x235a0d7c55717ca 0x248418f870d071a 0x9544d38667108a 0x1bac2be883d0f16) (w 0x220e0c139175e 0x261404b8335003e 0x22241c681a5174e 0x154428582030fb2)) (q (w 0xdc43588687171e 0x23c424b878b0cc6 0xc040e087991292 0x1e443ca8785069a) (w 0x1bac396878f0f1a 0x11a42368471035e 0x2ebc28e8557087a 0x14cc37e401f97ca))) (q (q (w 0x29bc1f841af8dee 0x79457f41c194d6 0x2bca00fc01f1496 0x7e5f2801f157a) (w 0x2d1a2abc0930011 0x7943a148d78442 0x7c4a4c79711e3 0x29be1e48abe803f)) (q (w 0x1ca255fc51d15ed 0x201257bc707178e 0x1b25d7c5830b0a 0x12a45ba4bc38236) (w 0x1c544054bc5896e 0x2f1e0a584268e2b 0xb841e64bc984ee 0x2f960f6801e97bf)))) (q (q (q (w 0x7a5f7c0230849 0x2c9a00fcbe5119e 0x2edc3c048cf811e 0x7c439c4bb7803e) (w 0x1c625f9c78d17cb 0x1ec25fac7270a62 0x1f8a5fbc7bf0a62 0x26d25fcc7f10a62)) (q (w 0x16525fdc3b5078e 0x2ff62a1854108da 0x9a5ffca150ec9 0x151c572427584ea) (w 0x25264a4877c9803 0x53a601c1e50ef9 0x2f5a0a7c421004a 0xedc18d4bf197e2))) (q (q (w 0x2e9c4758557009e 0x2fc45de8744809f 0xdc40f287390e6e 0x29de2348a76980b) (w 0x123449185b30cbd 0x954571838d0aca 0xc0453b87910272 0x1e141a186a70f2a)) (q (w 0x1e422d9c78b07b6 0x1e2c3ca8a770f92 0x18ac5464c078f0a 0x2a3635e86c3106a) (w 0x11b454689c51695 0x1e642a3839d180e 0x1e2c3c283db0b66 0xd0c602878d0e5a))))))))) (q (q (q (q (q (q (q (q (w 0x16ce1b88b9506f2 0x12cc2b1853b09ed 0x2b8c3a4838d0aca 0xc043bb8255171a) (w 0x1dfc353877b14ee 0x1dc43b5872b0686 0x236411d8b18938b 0x2714268839d151a)) (q (w 0x1dcc3b5877107b6 0xde41a185b30ece 0x1dd22d9c371172a 0x1e3a46cc73b03ca) (w 0x1dd44e2c73b03ca 0x1e022d9c5b31697 0x16ce2d98be397c6 0x30160f282250e89))) (q (q (w 0x301e39c84d10e6d 0x30161018c0503ca 0x3014604c1e50e75 0x2e343c84c0597c2) (w 0x1a9c3a5879514ee 0x1e142688799045a 0x1e34396878f0f16 0x1dda605c2030f36)) (q (w 0x1d243bd8a77171a 0x13443bf822d0d4e 0x1cac3b9876b0ee2 0x302c60287750f02) (w 0x2e541bc85b30406 0xf6c46745b386e2 0x233e39c87370e0e 0x30161a1837103ca)))) (q (q (q (w 0x2e12605c10d1801 0x30146044c0d8a8e 0x13443cc4c0597c2 0x2aec3ca86a70fb2) (w 0xe7c19188ef0cae 0x1e1438683db011e 0x1e6c3c6878f0f16 0xdc41bc8343180a)) (q (w 0xe7c58c4c058b66 0x1c2c1ed810d1813 0x1d9c3c087730ee2 0xdc42d98c050eea) (w 0x24a22d9c3431292 0x204a602c8ef0cae 0x1d143b18821171a 0x199420e4c0f89a2))) (q (q (w 0x80c10d8c0e9823 0x1fd42a3897a981f 0x21946078c138ffa 0x29dc05b81df0406) (w 0x303e1bc8b9506e2 0x1d543f78a15118d 0x189c285849b092e 0xc040868a7d0cb2)) (q (w 0x1c5c1ed8b99037a 0x1f8c39b87eb0fce 0xdc453b8343181e 0x1ef2463c379172a) (w 0x20fc101821f0cfa 0xfd4041865503be 0xf6c086839f164e 0x231c3d887af0e22))))) (q (q (q (q (w 0x231e1b883790686 0xe7c12a8a751251 0x20544118c0f821a 0x231c3df87f10e4e) (w 0x2e541b88a770686 0xea43e448c786f2 0x87c4048c158a8e 0x200440280b703be)) (q (w 0x202c3d987e50e36 0x29dc58d8343118e 0x231e1bc8b9506e2 0xe7c12a830115c5) (w 0x1c343c8879507b6 0x1e343c7878b0f0a 0xd0c53b88c70f36 0x2c6c1b88b9506f2))) (q (q (w 0x143442c89aa918f 0x11b429f81570876 0x306604c8008982f 0xe7c12a8a7507e9) (w 0x1c943de8813021a 0x1ec253ac3db09a2 0x77c1018a751826 0x29d61bc83431832)) (q (w 0x304e1d1820f1105 0xf6c60dc10d0a8e 0x1f8c38b87ef183b 0xdc41a18c1714ea) (w 0x29d65ca81570d4e 0x4bc3b2821b03b9 0x18f441c841b145e 0x9544bd831f0a42)))) (q (q (q (w 0x83c60b881508ba 0x1fc43938829073e 0xd0c53a87470f7e 0x1a9c1b88b9506f2) (w 0x1084286843a94eb 0xc7c12782551002 0x83c2aa86b111de 0x1c6c40485470752)) (q (w 0x29d440587b30fca 0xdc45ca83790686 0x29d6236853f0d4e 0x80c60bc0b703bd) (w 0x1e2c3cc84d1183f 0x29d43cd878d0f1e 0xdc458d88c70d4e 0x29d618e837a918f))) (q (q (w 0x254610c20303bd 0x309658d85b29847 0x309e2a3820f12f5 0x87c4128b0b1095) (w 0x2740ef87fb07b6 0x209c1a18a750fda 0x1e5c6128723021a 0x29d62d988c7100e)) (q (w 0x228445283db1811 0x3094391810d14ea 0x231c4038797104e 0x18e22d9c5b30686) (w 0x103c1c748c784aa 0x106c4638919081a 0x1cac1048744871f 0x1dfc1068748881b)))))) (q (q (q (q (q (w 0x4e41c748d391a6 0xe3e12a88b1106a 0x29d60f481f30e55 0x26465d385571321) (w 0x27c2604c2230e91 0xcf436a4c2587b6 0xbac1414c298056 0x27c632189f08507)) (q (w 0x1e32615ca750b65 0x309634c8643184a 0x1e324a9c39f12a5 0x2ec43964c2d943e) (w 0x30ae2d98c2b185f 0x301c3a24c319636 0x30d660c81de9867 0x2dc4324c37843e))) (q (q (w 0x304e0868c129873 0x1d1439c8c1d0e0d 0x30ac1a18c3903e6 0x1d1a618c5b31862) (w 0x30c62d98c3103e6 0x30c461dc1f30e75 0xd0c6164c318b66 0x190c618878f0f36)) (q (w 0x116c29c4c2d8d32 0x30fe05b886c987b 0x1cb46168c3d0f22 0x30ac2d983431862) (w 0x1c7c14087108b67 0x1c7c19f87109857 0x45c0724c2d87b6 0x310653a8c2e9863)))) (q (q (q (w 0xfd24c8c2211321 0x44a11dc9630476 0xfd41f880ed00f2 0x5cc2454c438ae2) (w 0x311e0cf8b72988b 0xdc43f14c4983f6 0x88c6244c4b8ff6 0x1c8c1b88716989b)) (q (w 0x20d44588b6a989f 0x191421e840b04aa 0x2a9419c853f0e7a 0x1cdc1ed82810b12) (w 0xdc439c856d0e62 0x1d0c3a3873f06f2 0x31042d9834303ca 0x30ce2068c3296d7))) (q (q (w 0xfc2628c31d03ca 0x44432d889105f6 0x220c4b286b50206 0xbee2a383db0cfa) (w 0x7943a183710e6d 0x7140c94c5198a2 0x2dac6288be08327 0x299c3bb41c59882)) (q (w 0x13441ce823a96d7 0x2a942c4877f0477 0x214c32986bf16d6 0xa043bd83390c86) (w 0x1dac0c3877107b6 0x1de41bc83710ee6 0xd0c0e2877d0f02 0x71646c8c410b66))))) (q (q (q (q (w 0x13441ce82151885 0x2a942c48b130a8e 0xe3c32986bf0f22 0xce4322864310a6) (w 0x2e7c1408b5108a2 0x1e343c2878b07b6 0x1e3c3c9837906e2 0x1e0c368879b0e5a)) (q (w 0x7143b387970f0e 0x16cc1a180af1882 0x1fea46ccc39038b 0x308c3914be183e6) (w 0x2094628c4d1041e 0x71446c8be103e6 0x315610d876298a7 0x315e08686471095))) (q (q (w 0xa040ef821d189e 0x22943f687bb013a 0xf6c0f98819104a 0xd0c6298c3917c2) (w 0x21b25f0c1c50b66 0x137c2174c53812a 0x212c1fd891d0822 0x2cac6298719021a)) (q (w 0x1fd42d086b90cb6 0x19f44bd86ab0d6a 0x151c1ce84510406 0x1e7c3fb87b1182e) (w 0xde41a187fd0daa 0x22bc5a7491d9872 0x1c94140810d073e 0x307c268881b0f7a)))) (q (q (q (w 0x30e448e83db1636 0x1c5a457c3790686 0x87c3f78b1b18ae 0x1ebc3f483db0502) (w 0xdc44578c4b182e 0xd0c5f0853506f2 0x2192457c1c50b66 0x1ce41ed8b270106)) (q (w 0x7141a185190e0e 0x2c6c383491d915e 0x24743a28c07041e 0x247645781c5063a) (w 0x1c1a5a7c10d15c9 0x87c10e87451816 0x1ce40ef83db0406 0xd0c48e8737013a))) (q (q (w 0x1c6a457c8af038a 0x201a48ec20f1636 0x301e39d8be183e6 0x297c20d4c0b915e) (w 0x315e2058255183f 0xa042aa89f70d55 0x216c4004c599006 0xcf4322883f1182)) (q (w 0xd0c62c83a9140a 0x1ecc14083710fca 0x16cc40187f306f2 0x7146058c170406) (w 0x22bc46c88090a8e 0x2545c2871a98b3 0x151c62c81e10106 0x305c46c82031012))))))) (q (q (q (q (q (q (w 0xdc43f987b30fca 0x7144578c0b06f2 0x113c6128538915f 0x23661a187930e5a) (w 0x1ae1fa806b1885 0x16cc45788d90f1d 0xe8c34e896091b3 0x87c38687990d3b)) (q (w 0x1e340ef8203043a 0x113c46c878b013a 0x1e4c3c7872d038a 0x134246cc5b3115e) (w 0x2c4c2a3839d00d6 0x1afc5338791154a 0x190c42988350ca6 0xa045a883390c8a))) (q (q (w 0x1e143c583db173e 0x1e5c1bc83710f1a 0x1b443c7879311b2 0xd0c05788af0f0e) (w 0x7cc41348af8b66 0x22bc46cc7470f36 0x315c42d88149817 0x207422881e1025e)) (q (w 0x20a41ce80b70e8e 0xdc43df87f11872 0x22bc4058c0b06f2 0x7162d98343038a) (w 0x13422d9c1171785 0x2640f048af841e 0x308c26888249787 0x87c4124c0b8a32)))) (q (q (q (w 0x309660c81e09847 0x248262cc1870ef5 0x8ea602c39f180a 0x16a42aa423b87b6) (w 0x316e01a80088b53 0x29d262ec47511cd 0x181c4c74c5f839e 0x317c478460791d6)) (q (w 0x317e4328a7491e3 0x23c647888650efa 0x1fb44128bbd0ff5 0x308426841e983d2) (w 0x29d40f987390e8a 0x31860f98736977b 0x31443fd4bbd977a 0x2ef43be87ed104a))) (q (q (w 0x1dca478c8f103d2 0x1f743834bbd943e 0x29d428c81f30e72 0x318441588f10106) (w 0x314660187429057 0x1464593cb270e45 0x1fb41ed834518a2 0x23c4041882b0ff6)) (q (w 0x1d1445787069057 0x29d404a81f30e72 0x22be41588f118c2 0xf6c1a28095164d) (w 0x1fb40f487fb0efa 0x23c4041882b115e 0x80c5a7870683d3 0x151c53a81df1636))))) (q (q (q (q (w 0x1ce43a283db069e 0x300a415cc5f03e6 0x22be415874310ca 0x1a61d1854700d1) (w 0x23c613584750551 0x2c9e2058445145d 0x207c17c88f11022 0x198c32d89d307ee)) (q (w 0x1aac35886b50d72 0x317440f43f78a8e 0x156c408848d093e 0x2d843dd83f7163e) (w 0x1d8408683a300d2 0x2c6c101821b0e46 0x22bc4128c5103be 0x20ac3a187fb07b6))) (q (q (w 0x7a421581c50512 0x1a404e8a7480d3 0x1a404e8c5103d2 0x30bc3cb406983d2) (w 0x1c321fbc06903d3 0x2c6c3cc82030d3a 0x1e341fb886503be 0x1a43cb872d089e)) (q (w 0xe7c496853887ef 0x25404e870d0f16 0x1e345d8834f0106 0x1cb43cb844f07ee) (w 0x86c0ef406980d2 0x1a76603878e87ef 0x314618406980d2 0x22be3218a1e9057)))) (q (q (q (w 0x1c1a478cb1b0e2d 0x80c5a7892d843a 0x21943a2854703be 0x29d439c83db069e) (w 0x2bac3ee4a1f83e6 0x27438387370e72 0x20c0f98a75012a 0x2bae6288a1f943e)) (q (w 0x7fc5a7c38b0635 0x30dc10f81dd0256 0x2ec660587fa96c3 0x4341cf83451631) (w 0xf6c3f68bb10e46 0x5dc4864b198ff6 0x24012833509fa 0x2c6c10d815902ae))) (q (q (w 0x2740ef821f03c2 0x287c40c8aeb1632 0x1e3227ec069038a 0xd3c3c64a1f87b6) (w 0x7a627e81e895d7 0x11843c888db0841 0x14e461e824f087a 0x22bc31b8699063e)) (q (w 0xd6c28c870d073e 0x20d432d806a91b7 0x1a6434d86a30d72 0x2704592874a80d7) (w 0x11843c8879508ce 0x80c0358539187a 0x1e642a3839d09a2 0x1e1c057835b11b6)))))) (q (q (q (q (q (w 0x1e42035c3db0da2 0x22bc34c8c3d10b6 0x1e2c04e81e1069e 0x1e5c0f4878d00d6) (w 0x1a427e872d0f26 0x1ae18c82c880d3 0x7a647382670952 0x1d7a034c0690d39)) (q (w 0x99e3ab874f16a2 0x61c54984770eed 0x1de43b8877b0ee6 0x15042c4854303ca) (w 0x88c027870a830f 0x1dcc1ed8ae3073e 0xd645c683010e92 0x28643bd877704aa))) (q (q (w 0x10ac55b81e50ee2 0x150c2a08589030e 0x1cf20c3c069038a 0x1ce42b684771526) (w 0x1d0439b85430e7e 0x233a233c5410b12 0x119c3d6835917e2 0x150c0c3872b0e6e)) (q (w 0x2dc20c3c069038a 0x7243b944678272 0x7943bc87770ed6 0x15020e4cbed08e6) (w 0x61c0e484a98b2a 0x2cba0e4c1c500d2 0x25340e444fd837a 0x7260e28069030e)))) (q (q (q (w 0x150a34ec3150561 0x30cc0e280690392 0x21fc11d41c9830e 0xe741ed8a8d063e) (w 0x1dac3bf877304aa 0x2adc5f681e50eee 0x1a40e4818713aa 0x6f45d2423b838a)) (q (w 0x1fac236854290ff 0x2adc3f387af10fe 0x1fbc5ec89d50a8e 0x7240c3823b0ee2) (w 0x61c61981c500d2 0x72626c8af8830f 0x140c24d8c091891 0x2ea421e81c90d06))) (q (q (w 0x11dc3bb877b09b2 0x20f42c4877918b2 0xb2211dc1e5110a 0x159418c82e3090e) (w 0xb8e11283c914de 0xecc1e28c451369 0x126c3a482230aca 0x29ac28584d3091a)) (q (w 0x43453e86590c4e 0x1ddc21e82e30e16 0xc043b9834d156e 0x1dec21588851432) (w 0x2ea41ed883d0b12 0x162411d81e50ee6 0x7140348187107a 0x2d4c62687288477))))) (q (q (q (q (w 0x1cf43a081c90cbe 0x20f42c4856d08ee 0x1cac39f8069110a 0x29f2457c1870476) (w 0xb8c383810d1616 0x16243a087ad069a 0x1ce41ed8885107a 0x8ec45781c500d2)) (q (w 0x316c475423b830e 0xd341408a62915f 0x22bc42448cf8bde 0x304c3858ba711d6) (w 0xf6c1a685150e92 0x1ddc3b5840b0a8e 0x7943bc877f0ee6 0x72a424c885087a))) (q (q (w 0x191445885c5027e 0xe441d086250672 0xa0426f84e105f6 0xf6c205834d14ca) (w 0x1cfc39e87310a8e 0x1cac3a2840d0e72 0x2124399872f0d96 0x11cc5bf85130a22)) (q (w 0x10f411d859508da 0x1a40c3883d110a 0x2a4c23b8790827f 0x150c3c9878d173e) (w 0x15042c4854f1626 0xe7c1f841878f16 0x1e3402783db0e1a 0xe3c18082230caa)))) (q (q (q (w 0x1e443c2868906b2 0x1e1c0c38ab708e2 0x2c4c39686d10f06 0x150c21e854f0a82) (w 0x1d9c3c58069038a 0x2e7c3c6404f827e 0x2d4c626874a830f 0x1e443c981c90cbe)) (q (w 0x2c4c3b3818708ee 0x150c2a085890a9e 0x61e09f81c500d2 0xecc1e289831391) (w 0x15940e5c74b0393 0x8ee38682030422 0x60455d80d114f9 0x1a3c34685ed0cb6))) (q (q (w 0x1d2c4f7849b0a16 0x7242b242fb8602 0x4e411d82fb0446 0xc644e441c98e1a) (w 0x12ce26384b30477 0x12cc3a5821105f5 0x2c4c171870d0392 0xf6c21e854f0a82)) (q (w 0xd3455b87910272 0x1e342a184710f0a 0x1a40e2804f030e 0x13e09f87670e5a) (w 0x214c32986bf1885 0xd1410a833b0c86 0x2bc3c683db09a2 0x151c3b386d10f0e)))))))) (q (q (q (q (q (q (q (w 0x13c3cc878b073a 0x222451d4187827e 0x181a0e4c7990e96 0x18144b142e3812e) (w 0x1aac08581010d72 0x1c343ec89511802 0x1d9c368878705c6 0x2994270834d07b6)) (q (w 0x1e645bf87850f1a 0x22142368793087a 0x1e4c3c8840b0392 0x165421e846d08e6) (w 0x151c0c3883d110a 0x1cb43b3804f0f32 0x13e03481c5027e 0x21c2080c3010f5d))) (q (q (w 0x219c5b0410b868a 0x1c620c3c04f027f 0x1ec43f187f5184e 0x299c61641c98ffa) (w 0x1c7c38e87111856 0x42c190865685c7 0x206c40987bd073e 0xf6c1718c1b0fde)) (q (w 0x7265f68b1b0392 0x151c4a2812f16e1 0x1e4c3c887850f1a 0x15040e48b130f16) (w 0xb8e2058a3a8393 0x1ce43fb87f50eae 0xd3419c42fb8ffa 0x20343da83218502)))) (q (q (q (w 0x1ff42a382fa8967 0x204c46787bc85f7 0x212a263c3db1036 0xd3408686430ca6) (w 0x12ce3da871d0966 0x1c1c38f82e30e11 0x1edc171874e89c3 0x1384609834d0e62)) (q (w 0x2c6c26385470966 0x77c10182fb07b6 0xbee2a1843d013a 0x1e4c3c8854705c5) (w 0xbec3a5872d1626 0x2740ef82030436 0x13ec23984790392 0x10f40c38bfd0b2a))) (q (q (w 0x71402785430a82 0x61e5a5804f80d2 0x2cfc5c241c9827e 0x2741fb42e396e2) (w 0x1c6c17187e505f7 0x14543ac891d057a 0x11cc40087f30816 0x10f425488030f66)) (q (w 0x61c2a18bfd129e 0x1e3c0e488090a8e 0x714034804f0e76 0x1a65638698809f) (w 0x185a0c3c10d1809 0x95414d81c993ee 0xb8e1408443068e 0x12ce1a783450fd9))))) (q (q (q (q (w 0x150a263c04f11b1 0x194c40a892916da 0xa0419e864314ce 0x144e1a287fe89c3) (w 0x2c6c2e2c04f17c5 0x93c2058c1e8c0b 0x1efc23b8bab102a 0x4bc45f87ff09c2)) (q (w 0x207443581e1017a 0x131c0e285410a86 0x1c9c1cf879b021a 0x2072303c04f1016) (w 0x1c9c1cf810d09c2 0x1e6c26386050ffe 0x13c3f881c51016 0x126c4dc83228d13))) (q (q (w 0x208c40a87650816 0x253c23c8477119a 0x26400486890f7e 0x207443586070106) (w 0x1c9c1cf85430e8e 0x131c40585c50c0a 0xd1402787f1038a 0x13c40587f10ffe)) (q (w 0x144e289880a8c0b 0x208c3df8c0f0e4d 0x2ff423684710a32 0x205428985c50a86) (w 0x1fc42638605156e 0x714027880b0f36 0x11cc5b888148c0b 0x12a409787ff0f7e)))) (q (q (q (w 0x25428c81e1129e 0x1efa254c543103a 0x1e6c086881d09c2 0xd142548727073e) (w 0x71426385c50ffe 0x12a6027880b0fe2 0x17142548b61129d 0x289a254c1c5098e)) (q (w 0x1c9c1808255073e 0x11c428c88230f7e 0x150c5fe843d08da 0x2adc28988150b8a) (w 0x714302802d0952 0x13c3f884c71016 0x131e0178aac8953 0x1c9a270c21b0ec9))) (q (q (w 0x128c54283a3043a 0x86c40e87650816 0x10f440a882917fa 0x209c442886f10ce) (w 0x171404e81df03e6 0x1e6c40581c50e8e 0x1d3a027c4a9009e 0x2f7a0e2c75b04aa)) (q (w 0x3ac0728027070a 0x14843e8438580a2 0x107c2b044a98c7a 0x144e097841a883f) (w 0x10722e2c25b12f9 0x297c56842d785ae 0x15842b1848d071a 0x206422887ba8c0b)))))) (q (q (q (q (q (w 0x40c2674607906e 0xb7401282ae8207 0xa1453b87b685bb 0x8ac1168748899f) (w 0x1f4623889248d13 0x284a1c7c359071d 0x21260ef81dd0132 0x2762429c5891115)) (q (w 0xd6449448af8132 0x236e01b802691b3 0xa62044c0890645 0x115412a891d96d2) (w 0x239e23b88e6928b 0x7ec3f081730591 0x2e9c11083190012 0x1f86355855482e7))) (q (q (w 0x25361ed834d1575 0x115c2a8866515a1 0x12ac164494f892e 0x6e447186ae9373) (w 0xc0432e48e38936 0x26e232ec4550936 0x1ae453d44bb8976 0x1c6a4dcc4d90b42)) (q (w 0x216c48449d58752 0x2766097841c9213 0x83c61080950e4d 0x28ee04a8b00944f) (w 0x75a16bc2d305ad 0x13c57945238a46 0x87c0c5886494df 0x13c53786e90317)))) (q (q (q (w 0x2a3609481dc94f7 0x1dca549c1f30dc9 0x293c0fd4abb87b6 0x2c060278b5695f3) (w 0x1c2c04587dd0ee5 0x1dd4580835d044a 0x18a23eeca7b14de 0x7c43a146018c02)) (q (w 0x29a580c1f514f7 0x2e9c35d4b0b8196 0x2c9638387291633 0x219259fc8990fb9) (w 0xc044554b4b912e 0x1f7410f8b3e9157 0x12b610f84ac8fbb 0x1bda59fca930e01))) (q (q (w 0x2aec5614b5789a2 0x190c5de4abb8efe 0x1ba41ae8abb0ca6 0x7c43954abb809e) (w 0x2c6658c86e69587 0x83c371820d1842 0x27e04f81de96d3 0x2da45ab4b6d843a)) (q (w 0x2c60f880b096af 0x8341078b251841 0x21de10d8876964b 0x2aec02780b116ad) (w 0x2c62b38a6f0fba 0x2aee38181f10e89 0x7740ef8a1d0ec5 0x2c40278aba943b))))) (q (q (q (q (w 0x1ba2058c5670fba 0x7cc38047dd9586 0x7c437c4ac383e2 0x2d5e2b380b1009e) (w 0x1cea5cfc1450845 0x1d82058c0b116ae 0x28543944b57942a 0x2ec610d86e6974b)) (q (w 0x54c5d5831300d9 0xc9c004874f049e 0x20c04c80b5170a 0xea42aa86b111de) (w 0x2ef63ab80ab06ee 0x213459781590eb9 0xb40a680bd0eb6 0x2e9409481610012))) (q (q (w 0x1d7c5de81e1025e 0x24542a1858f087a 0x155435b85df06ee 0x1ca25dec5470752) (w 0x1c245de876103e6 0x8f4058821b043a 0x2ef644c8bb10472 0x31525ecc18b0e05)) (q (w 0x2ef444c8bdf843e 0x29e5b680a6977b 0x2f8e0ee81df0042 0x28a43778c0d0ded) (w 0x2844098816a97e3 0x5f44218543087a 0x2fc437d81370946 0x170c2fd85e103f2)))) (q (q (q (w 0x20c06d80411386 0x8cc118853503c2 0x73c11c823d047e 0x2cfc1d486f10d8e) (w 0x1adc2f685b10162 0x1554358866311de 0x2f8c10e86e30752 0x8e42a3831d177a)) (q (w 0x2fc601981608bc3 0x150c193843d04aa 0x4943484c019086 0x3004043859f081e) (w 0x1040be89c30b6e 0x53437d8b8b0946 0x1bc437686c70016 0x23bc35b85df0bda))) (q (q (w 0x151c1d485550d62 0x4a43728009025e 0x2f8c10e86e3047a 0x178411c831d177a) (w 0xa4503400b967e 0x4c40b0817d02d6 0xc22092c1371422 0x169c5158b850c6a)) (q (w 0x49436b880f0fea 0x1adc2ef85ed12da 0xea42aa86b10cc6 0xc8c14b83268bc3) (w 0xa44e185b70066 0x1fe434b87f68053 0x133c34b87b8852f 0x159c18e8297170a))))))) (q (q (q (q (q (q (w 0xa40b0817b0a8e 0x1042f08a29156e 0x277c06d8043008a 0x1ae42d885df11de) (w 0x155435586b70d62 0x8cc11883ed0752 0x2ef411c823d047e 0x10f448a858f0a8e)) (q (w 0x2c400583770a86 0x127c34b871e8053 0x8e4004872102ae 0x1b5457a80c282f7) (w 0x1044e1802b0006 0x17344ef80db01ae 0x17e42fd86b90b62 0x15540fc86ab0d6e))) (q (q (w 0x10f40bd83a90052 0x150c04180990b1e 0x14d41bb81e1122a 0x8e411f82330162) (w 0x2c2a38bbd039e 0x18a420886908007 0x169c2cf80c10102 0x11402088191386)) (q (w 0x35c09181570086 0x8c40418c1901b6 0x1f5c36e87a50466 0xea42aa86b70b62) (w 0x1c8c0f080298a8e 0x20611c823f03e6 0x1ce4060c3490645 0x1ac447780830052)))) (q (q (q (w 0xa62a383a90aaa 0xa0a0bdc3490e71 0x1cf419e844108b2 0x782141cc290e72) (w 0x2ef411c823f0052 0xc04087070016 0xe0058bbd043a 0x54423e80251755)) (q (w 0x2061a38a488053 0x21340ac88590051 0x58401680bd0806 0x4a409786b70bbe) (w 0x150c21e89150b1e 0x127c390429786ee 0xa5c2aa85530752 0xa5e0bc89150b1e))) (q (q (w 0x115c3dd8a45103d 0x104092843d08ba 0x644088b8b0946 0x4a4004814d004a) (w 0x11144d941258fae 0x198c09244cf8816 0x1adc35885ed0bbe 0xa5c39183a90aaa)) (q (w 0x8c405881f3043a 0x151c11c823d0466 0x1042f5412583b2 0x1ccc42d85c70c96) (w 0x17f42c787070d96 0x14d458d81f9122a 0x23820ecc12f039e 0x4bc141873d0082))))) (q (q (q (q (w 0x217c29c86ab0c86 0x5ec1d485550d62 0x7643a1885b125a 0x128c33289688083) (w 0x49402041d99182 0x8cc11880b10006 0x151c5de8239047a 0x1c0a001c8990016)) (q (w 0x126c4d8400b90e6 0x296c2194041826e 0x4961a38281067a 0x1ef451480411025) (w 0x206c3a284d9024a 0x1ff4004882102ae 0x150c04c858f087a 0x7740f0821f122a))) (q (q (w 0x87c3a2423386ee 0xa5e61181f30507 0x2c4005823303ba 0x2e0018bbd047a) (w 0xa2119cb4b0e05 0x2f4201884d02b2 0x2404c814d0032 0x24542a181290b1e)) (q (w 0x4ac0fd402986ee 0xa5c0ef85c79832 0x2c400582330052 0xe0018bbd02f2) (w 0xc005caf30dd1 0x2409682008467 0x1dea070c09301c2 0xcf426c8b6b156a)))) (q (q (q (w 0xa5e2288281024a 0x1b41a381590ef2 0xddc01b80350ed6 0x1dac1a382968b9b) (w 0x55c0a987791536 0x7943b985cd0012 0x290a14bc0b106ee 0x178624f85cd89b2)) (q (w 0x2ad42a18741087a 0x1cfc171c2e30e7a 0xd4574806d02b2 0x17e60168377006e) (w 0x1cfc54d82e315d1 0x17e4004815702a6 0xb414b872b0e72 0x8bc08e80e1017a))) (q (q (w 0x153c11c823d02f2 0xb8e05580b106ee 0x1de4246844b0b99 0x6740b681590322) (w 0x2eac3bd831300da 0x1c2c5c2876b0a8a 0x6462a381e50ee6 0x1b405f816d0401)) (q (w 0x2eac2d8831301ae 0x2e142aa8ae90d6e 0x1c1c39587390752 0x2a400e80230322) (w 0x20c05a80e1045e 0x8e411e823f063a 0x2c41bb85470a9e 0x15143b540a98156)))))) (q (q (q (q (q (w 0x38659785ef0ef6 0x11dc26c81250ed5 0x2ad42a1877b087a 0x1aac2d080e10eee) (w 0x5641d487790aaa 0x2f4110884d0e16 0x79414b87730e92 0x38605883770a8e)) (q (w 0x1b40a988db0011 0x4416a85bb00de 0x36c193803f049e 0x1ac457485b111de) (w 0x23c2aa8c0d0d6e 0x1ce411087070752 0x1ca439586cb0e66 0x8c417180a901c2))) (q (q (w 0x151c11c823d047e 0xb1c4bf40118156 0x8c0fd8191149e 0x2ac1bb8093003a) (w 0x312200ec0b50106 0x74054c00902ae 0x1eb45738ae8803b 0x1ce43838b73181a)) (q (w 0x67c036819f0e56 0xddc049802303f6 0x7405480b50106 0x760558239047a) (w 0x5b6426819f03f5 0x23c6068a9b15d1 0x8e40fd8707033e 0x1ca44c188508323)))) (q (q (q (w 0x2ac00b85f901d6 0xddc39c816d017a 0x1ce40c880a90196 0x5b405e82970e56) (w 0xddc0558011003a 0x4611c823d0162 0x5e0f281f30ef9 0x5e00b8a750e85)) (q (w 0x1cfc5b8854515d1 0x1cf45ce872b0e72 0x8bc171814b01c2 0x213408e816d02b2) (w 0x240108019017a 0x4409780ab0252 0x8f4058856706ee 0x8cc00b854f0472))) (q (q (w 0x7943a240118006 0xddc25c801d8efe 0x110c55540a98162 0x1364224812481c3) (w 0xc14208889082db 0x1424281842d059e 0xa0426c84491546 0x2c05480168323)) (q (w 0x1bea001c0110006 0x2a9437786f70bde 0x185437f858f0a8a 0x1b8a008c5a10d72) (w 0x1aac2aa83a916da 0x1b9a008c5470022 0x1bea054c877093e 0x1bbc37b83431676))))) (q (q (q (w 0x163c2a28541154a 0xc00880b0833b 0xd1c310401196d2 0x163c34f423192fa) (w 0x2b7c53b86fa8467 0x1b1c2b386f7050a 0x1bfc37786f10dda 0x275c11986ff037a)) (q (w 0xc745b480110dfa 0x492008c0030162 0x1bbc29f843d09b2 0x162c37b84b906e6) (w 0x67437f41258162 0x2192092c0b1024a 0x6760ab887310c2 0x1c0c09286fd0e06))) (q (w 0x1552008c6e50022 0x20fc3118125872a 0x1a5c35e849d0922 0x8e62a384490c2a) (w 0x4659f80110015 0x2cbc24b82410d2d 0x47b 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,4686004466211862601752),(2,14942159955973048942596),(5,12080840728),(8,5608382220437270568984),(11,16644472897),(14,138550545711169),(15,974901),(20,9187491958140861456537),(23,812120101421584147896101838865),(25,9740205143287027277828),(32,314470925970277396720327696425),(39,139653010366582),(47,14351918195407746891782),(50,130307497607341),(52,13909376508015984435270),(53,15705219276),(54,11678236816),(57,766332336937958519666534719587854997890028260800036569094),(58,13577312604388730216457),(64,12618104427804051021897),(68,12544200349672429494291),(79,12617949341),(83,954862637006626948),(84,69217681578908073530859544),(88,1008876143438897217),(96,12544330956260780974100),(100,119857371897885),(102,1540121),(105,139100838273117),(111,4422080338616238469520364118614149),(112,35667112162822141646544916),(118,14093884496544901898271),(119,1157564200911765568),(124,1269912),(128,7822320269307241201745),(129,123616244075262640916799494),(133,106389051217823866460577821),(137,1582186419313723367543556622385158),(146,14020088513048997437500),(147,8458502649026310660261236955185187),(152,13134568226422339739683),(157,107599010140682712871411717),(159,16980025497),(167,71335183677936604798034082),(180,9298212976966775767068),(182,38387748713329260331966537),(185,118761551405213),(189,66526426865704),(193,13134568225872584187940),(195,2292162378420272540179404249538589),(197,2072757),(200,2256101335160689748790282550364838191401354497761653014534),(201,72846488341756047393013900),(206,16980435125),(212,111225344864159682825412653),(215,126454038716440),(217,742796666782169733297973993489),(221,96716463925156081215733777),(224,4103816276642727498769136426713362124610478121),(225,1582186420220897410657437207363590),(226,8412616112100734443564),(228,1481749154497224774),(229,9335047913925287346220),(230,34155881083305464107999273),(233,37782916796574631043964965),(236,314474553374925539114781876260),(241,103366241132692),(244,1085495068914786505),(247,16644472857),(266,138542559174685),(280,3791299564806799771670258226678395688236220422),(281,136905372786913),(283,38084041293688384998473734),(284,4382269315725142885517071832231891789368770620),(285,128657156309056),(286,38388006967746843095375937),(289,14020088513050473627693),(303,11953868503918762827780),(304,11953940561512800755716),(305,11953940565911115702276),(307,72542928649196196112113708),(310,8117540287063193190533),(312,1053968221517553861),(314,69218567076679453313663109),(316,71335183677954199131848869),(321,103915996545064),(322,1638599),(323,15436677319),(324,1884359),(335,2292179711696442697310855957446664),(349,14942340130748496445506),(350,99517413433497),(353,14020088508101597700156),(354,314474553079809160782423752749),(356,15705260236),(363,13134550210374026240036),(365,128452353245149422426816524),(366,574473094970082794893888233608),(376,309521886523486867637536563285),(377,1026932878649893029),(378,106389641527147773028442129),(379,812122821726079750340384202820),(381,117110136479897),(385,106389051208817216156344337),(388,12396644407632368042000),(389,12396716465226405969936),(390,12396716473473078722576),(395,1080987069898653896),(400,103367511472576284133613641),(406,1062975420973621412),(415,103367511472574634463518793),(447,15237560095721850101786),(450,343041848540524302536541294800240064397445),(455,567608270036834116992248358965404722601990),(457,106389051204313617468227613),(460,1711436583984922653),(485,1139523418284466333),(487,1135030266232471708),(489,111225861386506195044180016),(492,63477776521382655778766344296101273688),(498,12913288357382577635358),(501,123160269373598),(505,2292152473993411412333976445231129),(507,12148121748),(518,1135006066506440744),(521,255045572327589054522597621764),(527,9445872504553489268901),(532,1044961021390069893),(547,1693419987928932440),(563,31133566489239492302905385),(577,128452869835063674763231274),(579,15906726076),(583,13134590746069945851940),(596,12581233460404688822340),(598,1139527266105262232),(601,1117009262330716247),(604,139104932864216),(605,139104396091610),(606,139104932995304),(607,1351812),(609,1153060608197107869),(611,245448422574920625371612360378276047588127240658165766),(612,4237311747681449916591401668566320081977720838),(613,1135039063399366828),(615,13134568225872583958569),(616,4686035998007800537148),(624,1144018221348667436),(625,13503584176538450182190),(631,140754603040943),(633,1144046262788374758),(634,1080995317913796782),(635,9372026982013452738758),(636,1144046262788341934),(638,38388006967746293205049385),(643,13577880060690826919984),(649,13134824931601100324932),(650,309521885896220999688992956457),(652,139100368904345),(653,117110136348709),(657,11363748325148156264468),(659,36876591371248733115695154),(670,1121528813870391512),(674,136905372737737),(683,89070979195029),(684,2535603288354815978322932368113709),(694,9372026979813892358184),(696,14093884496544902397999),(716,14351864145614343290884),(717,14352044320389790793794),(718,14499438098204019703812),(719,14647012050793696116740),(720,3383655),(721,14610172612439680614406),(722,15089733908562725355524),(723,15089787958356128956422),(724,309521886523486862689130184764),(725,765084727195193116863389728804),(726,1044961021121560709),(727,1932094823381630996),(728,3547421),(729,95668317429913),(731,3252489),(732,1582216129874555527191914881269764),(734,3318029),(735,3350797),(736,129661279064764051601522700),(737,14462598659850004201478),(738,172881056715539494448266044985166612529158),(739,846776246822183061),(740,125907571876002),(742,314474553079800153585719148592),(743,3350811),(745,37782916756040583452270617),(746,7140254967139149959708272107266117),(748,3481929),(750,3449129),(751,3547433),(752,314474553079782138634568073261),(755,3350827),(756,2535558722512516134796365530431500),(757,309521886043610277204814233612),(758,3547437),(759,13208400238163696214089),(760,1031441426414936227),(761,93394131737694472273100836),(763,3547445),(767,3350841),(768,11695713173775615361090),(770,42540427780243922374790714694505504809),(771,1117019164847710249),(774,3547457),(775,3006801),(777,3252549),(778,14093884496544566927422),(781,3449161),(782,3481959),(783,3514697),(785,14499618272979467206722),(786,14610298737421724516418),(787,3481969),(788,15053020595190753755202),(789,3514711),(790,981896880564035648),(796,1878051628054650948),(797,1715922041469313092),(799,37782916774056632907235388),(801,3383639),(803,13023932792477925957702),(805,1080989263283986472),(806,8560320691077555454084),(808,75264155698213596261810308),(813,3514721),(814,111225344823623436009480237),(816,126035128867289459990167588),(817,3449189),(818,3121509),(821,2393604140929220610521119094079558),(823,3449191),(824,107598567378293647781240873),(827,10957874945921974403120),(828,111225344855152482161369129),(830,1711437685778513980),(836,1139514620110077996),(837,17181958239),(841,15201121472786062835744),(842,99136086609449551411879961),(843,314474553079800153585719189564),(846,72846340893919642727358600),(847,140754200436967),(851,139104932995303),(852,103366241132707),(854,66526426865728),(855,107598567364772951415431204),(860,3383679),(861,99516675235989),(889,8449599696438547783828),(906,139653010088032),(922,17047535735),(937,127558717644869),(951,107598567396306946577735716),(964,17046626368),(982,1121524415822626856),(993,1121524415822856232),(995,1482925),(996,309521886228262389718773833801),(998,309521886228302927062685524028),(1000,136904701452441),(1002,140754468642973),(1004,138548934582325),(1006,98966247579700),(1008,1855551774141415484),(1045,6936691930377474965644),(1046,13909331477518141374500),(1047,309521886523486864888958820437),(1048,1878082964404502613),(1049,2150158270771006118228631549427716),(1050,3416405),(1051,126457259958377),(1052,3481957),(1053,2941285),(1054,140754200207513),(1055,3416445),(1056,37783433377453643022049312),(1057,1531343176492294164),(1058,3514709),(1059,1085495068914524333),(1060,103366241132697),(1061,106390084249006641569333277),(1062,123706736386201),(1063,14020088513048594579485),(1065,1139547611097506008),(1066,38387896273766103391068230),(1067,1139540462392541341),(1068,125906229436578),(1069,15369412773),(1070,106390158035981836896362528),(1071,3449209),(1073,314473646385417427663358271535),(1074,16980025492),(1075,139102516584601),(1076,15369470133),(1077,16711876713),(1078,15369412756),(1079,125908377051289),(1080,106389051217824416216391709),(1081,16980025508),(1082,16980418741),(1083,15369412781),(1084,2576168112700828914875934930616368),(1085,3121521),(1086,1062975420436349077),(1087,2535603291981925519085945703858217),(1088,37782916796574630708518941),(1089,309521885637935054162676383776),(1090,136904768659609),(1091,140754200355045),(1092,138550008324149),(1093,1153058409979617496),(1094,1044961022195703972),(1095,9482743415871583944800),(1096,2150158270771006118235229424582662),(1097,500914421643819640010762882085025894088710),(1098,1153058409979510985),(1099,1351829),(1100,1540277),(1101,122610177507483),(1102,3137889),(1103,1153058409308528856),(1104,977391630326628438),(1105,9482581286284998475860),(1106,977391630326628436),(1107,1697907642959831108),(1108,136904567357641),(1109,34155881083312061513179161),(1110,12544330953511867547668),(1111,846776247359053957),(1112,3416421),(1113,3023205),(1114,279807698138960988214537822225),(1115,1044961021927170212),(1116,2924885),(1117,13134626772667739963428),(1118,309519165960714326864380264496),(1119,141301271240860),(1120,14020097521898190503981),(1121,1873563973359304792),(1122,140754603090151),(1123,15385039471619571621961),(1124,140754468577477),(1125,140754467790941),(1126,139100369035427),(1127,35667112162827639808778313),(1128,1153058409375408281),(1129,1135006073687121981),(1130,1148557009912398040),(1131,990887036314656916),(1132,106389641527147772827476000),(1134,1148557009912299708),(1135,12148121754),(1137,279804977834492407918379769892),(1138,111225861386506744800010320),(1139,1121526064957006025),(1140,12617900205),(1141,11611119760),(1142,1711436584052031539),(1143,3449173),(1144,954862637073203228),(1145,1715922041267847188),(1146,72846082666534654119772313),(1147,1711437685778645052),(1148,111225344855152483302383633),(1149,107599010140683813456879657),(1150,9335169526511678734456),(1151,1085496718383685828),(1152,15503401104),(1153,1085496718383702214),(1154,1153060609002873052),(1155,140754603090155),(1156,1040457422299799733),(1157,15369347237),(1158,14295580828),(1159,940942028867007175288410308644),(1160,1157564209166270528),(1161,7708197100478522779962659396091940),(1162,140754200305817),(1163,1153058409174204617),(1164,12544240882069075992596),(1165,107598567378292548068286500),(1166,257519336712220040576608288836),(1167,102762421346442267177754644),(1168,102762421346442267177951261),(1169,107598567396306945705582628),(1170,136904768561305),(1171,13134568225872584286281),(1172,106389641527147773028802592),(1173,1157562001888608352),(1174,103915995856924),(1175,140754200109209),(1176,1153058409308422345),(1177,117110606307485),(1178,117110606307481),(1179,14020088513050473963580),(1180,309521886228293921512698118192),(1181,37783433282890696774615060),(1182,1878051628054650900),(1183,12544348973408136634388),(1184,2576175537318417996189787459264548),(1185,309517654655852345188011106340),(1186,279804977650038484578242994246),(1187,1157562001888378944),(1188,16644472952),(1189,1053937981860364442),(1190,106390158108042179981795401),(1191,309521886228262389717431394345),(1192,14020097521897922068509),(1193,12544222867670566346781),(1194,1153060609002799309),(1195,12138489076939867480134),(1196,2393581853172072248880866102132804),(1197,279805582186735269287180181572),(1198,1148550411634417862),(1199,13872496541113680330839),(1200,1693419987324903511),(1201,14093884498194169839678),(1202,2535593383625575889178553089572924),(1203,131403183644834),(1204,13134626775416653520932),(1205,111225344855152483302449200),(1206,1080989263283986477),(1207,931038508405172700696701239332),(1208,8120696885),(1209,10201538613),(1210,7969714102104837128325),(1211,309519166034501308108228821040),(1212,13577880060690558484528),(1213,37783433323428041223381052),(1214,2576128491667288936085706539925510),(1216,140754603057387),(1217,15772123309),(1218,15772000413),(1219,140754602926299),(1220,126455380893740),(1221,1531332181376041045),(1222,12617883811),(1223,11611119748),(1224,990887036516016281),(1225,55529632604197),(1226,8539657046846387549990001226055700),(1227,13909331477518141128740),(1228,17114710111),(1229,1117024664284954729),(1230,4259943249667425820696730748161635562192969734),(1231,13208440778807485194341),(1232,13577744952702140219440),(1233,70619943367099216258004313766825107504),(1234,123314344747336099095494722),(1235,107598788725701835930017828),(1236,13134568225872584024105),(1237,1121526065091354788),(1238,1531277205324406809),(1239,2292179711696774761222180664901661),(1242,1053962173263806516),(1243,9334903780594262900764),(1244,1022576860198437436877838008382),(1245,2190757759251544668352068463411268),(1246,12433582936723997425730),(1247,2271892346101135253292025345753104),(1248,103366241001625),(1250,15033172021),(1251,1022608598670229541841816715351),(1252,128657491853376),(1253,1139539913710731452),(1254,144296506903552030783294527347498240049158),(1255,139654620708983),(1256,12544222869320035377172),(1257,14093884496544566927454),(1258,8264843975289668870229),(1259,136904701649097),(1260,13134824933800324931652),(1261,128657491853352),(1262,65305546110558776927524043133746167844),(1263,1720444884832141391),(1264,1585320401054588960),(1265,1139514621720625180),(1266,1657386792259280944),(1267,99516809379901),(1268,1139514621720789020),(1269,106389051217826065685323808),(1270,123153289109600),(1271,94565583691817),(1272,1860053172866441301),(1273,1139541012483276864),(1274,1135035763589218428),(1275,1860051523196346438),(1276,564532698138107373520033136656),(1277,1657386792527921231),(1278,2150173129678439523142843855552528),(1279,1585320401323098191),(1280,125906229436548),(1281,14020088513050473832525),(1282,8264992624863697272860),(1284,386269332112014665571836854288),(1285,2048768509300306193827614299308036),(1286,13134568228071808999492),(1287,1062975419295637677),(1288,13134563722822712401961),(1289,99517413499012),(1290,12148121765),(1291,12617949357),(1292,9187527986383426224180),(1293,12544457075192960319573),(1294,1135010472338096172),(1295,69825498701888),(1296,463926292795432985),(1297,12544200349122673451028),(1298,12148121757),(1299,76773467956003656060903485),(1300,136904567431369),(1301,309521886228275893918706802729),(1302,4612095894377695051836),(1303,107599010100150317097525289),(1304,125906229502109),(1305,14056927951404959334480),(1306,309521886228302930912586891324),(1307,14093884496544365551703),(1308,1607853794636169276),(1309,815246651317002393),(1310,7261736540480787026938862326505542),(1311,129757943210053),(1312,309521886228302930912586727472),(1313,314474553079809162984064254000),(1315,1826968),(1316,12618104427804118147145),(1317,15436013608),(1318,8707908163813372534997),(1319,15704883371),(1320,972894627433259077),(1321,140754602999970),(1322,2892105),(1323,140204713124056),(1324,140204713124078),(1326,140754200305877),(1327,1607835650412421188),(1328,2810197),(1329,13245293721362440577094),(1330,38387453524891685003911241),(1331,12654997915952409550918),(1332,111225344864159682825420845),(1333,111225344864155832655814697),(1334,1153058409174081689),(1335,139653010079797),(1336,2393604140929073032062179803185200),(1337,19608344260406572436250161416688418884),(1338,12080586817),(1339,628948804444721803117698023622),(1340,108203214782563847118708809),(1341,136347495440409),(1342,106389641527148872540430368),(1343,117110136406169),(1344,1121528813735936164),(1345,29319956398876567586078726),(1346,448179029088805865161474457692),(1347,37783396461468940426248280),(1348,125906229502100),(1349,309521886043776935682948923472),(1350,12617949347),(1351,812122821726039217393512292360),(1352,279805582334304714428468559919),(1353,83571004416024),(1354,309521886228262383120697229360),(1355,29319919527920164816551956),(1356,106390084249006641569308697),(1357,905319193217540233),(1358,136904768659657),(1359,1711436585461702716),(1360,13577312601638340780073),(1361,38387564200845929960104009),(1362,140754200436965),(1363,1711436585126092892),(1364,2535581007550171765673003126726697),(1366,2150175607069896720337866078683142),(1367,292183169190877665041144479814),(1368,140204444623080),(1369,19608222558518589838481820843573321798),(1370,1121528813736173784),(1371,136904701681880),(1372,1616842849667162180),(1373,138548666662977),(1374,140204444491929),(1375,14020088511400132649020),(1376,314473646385435442613838135344),(1377,136349642924073),(1378,12148047933),(1379,15237542081323072151622),(1380,38388006967746293205008420),(1381,1711436585058664493),(1382,1148550411634647238),(1383,11953940565911115702281),(1384,107598382910851808959569961),(1385,140204713058535),(1386,12544330961208448983060),(1387,1042379669217645936607092088885),(1388,972864940955304072),(1389,7140254967139149950700523096711237),(1390,125906699329699),(1391,1416267480067549217976298903756539765817999366),(1392,13221798050),(1393,29319919527920164816945220),(1394,309521885637935051961773850653),(1396,13422362677),(1397,66526963769408),(1398,1026937276964839561),(1399,83567179112489),(1400,10200981545),(1401,1245237),(1403,76473302842723904415662108),(1404,15705014444),(1405,1153060608667246805),(1406,14056991006198124568677),(1407,15436013632),(1408,16643530777),(1409,13134590746619634556964),(1410,13134644792563942072356),(1411,1540353676026773591),(1412,140204713124072),(1413,954846693886558237),(1414,37783433264874647319715860),(1415,1157562008532287552),(1416,1157562001888510016),(1417,1157562001754292288),(1418,954857686586523697),(1419,9482747944760381505580),(1420,6678428503397238145048),(1421,12147990681),(1422,5756068766866727477272),(1423,14020097521898190544941),(1424,1148539962314285218),(1425,314474553079809160784839671856),(1426,815220256393371688),(1427,13134644787066249257001),(1428,14056981987452319866900),(1429,14093884496543895527471),(1430,1661896990164615260),(1431,4686036006804967432240),(1432,14020097521898995810349),(1433,8377209608874264539275074346868800),(1434,9482747966750614061140),(1435,37783433377474536360345636),(1436,1616857143318339654),(1437,4353895527688316837961),(1438,12147916837),(1440,1392792),(1441,309519165960682791220285775897),(1442,2924887),(1443,8117414164280441512084),(1444,8412530538214551486492),(1446,1135006072344911896),(1447,1736859),(1448,4685981958111478079561),(1449,13134590743870720876589),(1450,1144042962843959422),(1451,1116992224464142380),(1452,9298185895994377142317),(1453,1153060608600219836),(1454,15237542086270874476617),(1455,117108861280405),(1456,139102449475737),(1457,140754468700341),(1458,2778969922793991792745972505280560),(1459,812122821726079750339444654148),(1460,6678405970550057312280),(1462,1482909),(1463,292184982837843489068440690724),(1466,1117021365079736440),(1467,1157562000948854848),(1468,1860043276859138118),(1469,12618144956902229598278),(1470,7986798656),(1471,136905372639433),(1472,1892484),(1473,127005740966037),(1474,309521885268959629844599250964),(1475,499737),(1476,14698381469),(1477,309521885785355860172880551948),(1478,34155881083312061513310249),(1479,1711436585864364092),(1480,140754468577468),(1481,1148557009912176828),(1482,136903761911961),(1483,107599010140684363212816420),(1484,1080989268317118505),(1485,131956832239721),(1487,1062977070777671843),(1488,1026930673787412553),(1489,1080987062314213425),(1490,99516875636776),(1491,11611168925),(1492,1080962870977921073),(1493,9187451440589568508040),(1494,13134824933800324931682),(1495,1157565308677783648),(1496,851279845576245272),(1497,12080586793),(1498,75263934305763912938946713),(1499,17047126135),(1500,89464606297067124970258440),(1501,1117018066141388884),(1503,136904298930375),(1504,136904768659655),(1505,99516809420933),(1506,9150670558377631498360),(1507,1062975419295572101),(1508,1062975420436422789),(1509,1148557009375502556),(1510,1080973869852729385),(1511,117110136389781),(1512,8121147456),(1513,1139543212782600410),(1514,1026930674324283433),(1515,16979828890),(1516,99516003876888),(1517,83571407511576),(1518,139648178249752),(1519,103915996545068),(1520,1117015859333177385),(1522,5771894809),(1523,38388006873162453619343420),(1524,12544240887017348177993),(1525,7969714099905478402181),(1526,116561655111769),(1527,1044961018638409861),(1528,49186790657690541945617042262533996548),(1529,704537),(1530,139648446685212),(1531,139651399475272),(1532,139652204781652),(1533,8634071639123788275764),(1534,9372081033455251226840),(1535,1144013822228414508),(1544,14056905430107817541668),(1545,37783433305411993647718429),(1546,314474553079768619591026679837),(1547,119309629563033),(1548,99516675203221),(1550,38388006895680451890389021),(1552,12147916861),(1554,99516809494681),(1556,188024407916551),(1562,103366241042585),(1564,139102785020057),(1565,123153423269953),(1566,13872496543862459400233),(1567,125908645486745),(1568,1474681),(1570,130857723322541),(1571,1884331),(1572,1884348),(1573,977365239832690772),(1575,8006589573652508475420),(1577,125906229371033),(1579,257522661737870856319530508324),(1584,116556353404993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2481618,get4 s2481618 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2481618 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xea449d808307ed 0x8fc19b8430847f 0x1aac35c89630b42 0x1c8410783a90aaa) (w 0x102c28a875f057a 0xddc2a1843d047a 0x151c05889150b1e 0x10f411e87410ff2)) (q (w 0xddc2a189150b1e 0x15344de423d8162 0x185408484990612 0x91c281850907a6) (w 0x19bc30686830d7e 0x267c26c86750b42 0xaf43928a170406 0x1d140de80410ec6))) (q (q (w 0x8f43d387db1042 0xfb420a847d0516 0x24542c784b90856 0x2c41bb8543087a) (w 0x8fe1a3833e847b 0x8fc38c82bd0ead 0xea407f8bb507aa 0x2c42aa8247071a)) (q (w 0x20fc362860d0a8e 0xa5e361862b0d7a 0xbe414b885b1589 0x10f45608509093e) (w 0x136405883770a86 0x151c30a86c10c4e 0xe542ff8628852f 0x2a7c397873303f2)))) (q (q (q (w 0x280c12081bd0aaa 0xa2c14b847c83f3 0x163c1bb85430856 0x10b214bc0b1122a) (w 0x27f2125c24b049a 0x1554123839500f2 0x270442d871c859f 0xb3c101820f158a)) (q (w 0x142424882970496 0x280c0fc8ac113ca 0x183441f861d0c4e 0x185436286bd0d82) (w 0x14d40e783ed09b2 0x2c41bb8543087a 0x151c0018011047a 0x190c04087f883f3))) (q (q (w 0xea43f089150b1e 0x1ee46298721041e 0x151c0fc880f1452 0x8f405889150b1e) (w 0x6420fcc0030022 0xa0411f83e310c6 0x189c3fe81bd068e 0x1b0c360862b0c3a)) (q (w 0x1f6c3d386df0c2a 0x92e05883770972 0xd1c1408b390859 0x92c29084d90ffa) (w 0x1d144098a290f7a 0xc11e81f91042 0x10f448a858f0972 0x2c400883770a86))))) (q (q (q (q (w 0x1a5c1208ac083f3 0xaf4391423d8a8e 0x14e2125c7610483 0xaf4383429786be) (w 0x92c0f982bd8e52 0xb8e107884e859f 0x20fc167820d1661 0xcde2a386150d7a)) (q (w 0xf4e21f84970479 0x1af441f82e3066d 0x204219bc5470c2a 0x14e224cc73d03e6) (w 0x1fea0bdc74302f6 0x574123810912fa 0x102c20b841904b6 0x5760f986dd0f4a))) (q (q (w 0x25f2084c1090375 0x83c0ae81090942 0x9040f986dd0f4a 0x7cc59387610ff6) (w 0x15bc59584df02f6 0x1834331885f12c6 0x1aac35b86b10d72 0x2c7c167415d8a8e)) (q (w 0x12642a3815d05c6 0x1104222874282bb 0x1fea0aec49902ba 0x190c42f82970102) (w 0x2060fc86ab0d62 0x1c1a0ddcc530e45 0x6ec0f9824198a6 0x5742a3808105c6)))) (q (q (q (w 0x206001801103f2 0x129c022824f0b81 0x1fec144897d0552 0x18d418686dd0f4a) (w 0x6c412380ed0b4e 0x1f5c36e854707da 0x207c3dd831106ea 0x4241d489630162)) (q (w 0x2cac26f81bb041e 0x1ad435c860d0ade 0x151c21586ab0d6e 0x1eec23a88470ec2) (w 0xb8c0dd42cf903e 0x6ee2a38743059e 0x5ee358885f02f5 0x5ec120c2e30481))) (q (q (w 0x151c04081bb03e6 0x440fc815d066e 0x11443a140818006 0x262c154417b889a) (w 0x47438342cf8512 0xb3c1c683a911ea 0x1ae4477896307aa 0xc441ba86ab0d62)) (q (w 0x20dc29b87410482 0x10f40bd81bb03e6 0x10ac058815d0102 0x440fc83370a8e) (w 0x233461a40818006 0xebc47e415d8452 0x163410f85630ac2 0x6ee10f856082f7)))))) (q (q (q (q (q (w 0x1114020817b103d 0x1d843a181b10932 0x576412887502ba 0x20c4b480d30645) (w 0x87c4398865025e 0x14e434d88351162 0x126422087390692 0x2c40ae81f30e8a)) (q (w 0x5ee12d831e81a7 0x34c120c8750e89 0x7e4040815d03e6 0x782040c0110162) (w 0x19945cb40d39706 0x1c643fc825505c6 0x22e45cb415d8fea 0x7e61a382551232))) (q (q (w 0x1c82167c20f1709 0x574167871d03f2 0x5720fcc083012a 0x28e45cb430d843a) (w 0x8c219bc255092e 0x15bc08484d709ba 0x1ae430688ef12c6 0xb8c35586b70d62)) (q (w 0x1e8438e85470752 0x8c62a383370dae 0x12661d4863b05c5 0x1286407872104aa) (w 0x128419b82310f85 0x308418683471636 0x10f42a381f903be 0x163c23e80d3025e)))) (q (q (q (w 0xa2c1bb8543122a 0xb3c39141f98162 0x3042118c083012a 0xc3658f84a3026e) (w 0x1fec1a384990495 0x204412a845d061a 0x7e62a381f90e86 0x20c04a82cf0e3d)) (q (w 0xddc55b854710da 0xddc55b87f70162 0x8c4436424b8162 0x7e412585470ff6) (w 0xc94067831e83f3 0x199c3068845048e 0x1abc5ef40cf8cd2 0x2c6c1018725019e))) (q (q (w 0x9541a38b8303be 0x24542c78821037a 0x12e4069812f0e8a 0x206c40987fd06ee) (w 0x2192067c3770972 0x2064118c8251706 0x7e405880cf0497 0x12e455b881a819f)) (q (w 0x7e4067824b06ee 0x2c7c15e40cf8162 0x20fc0f9854705c6 0x7e622c82970d36) (w 0xe5c0f08a0b0a25 0x20c0468087074e 0x1c1c39c88ad063e 0x22c40fc87450a32))))) (q (q (q (q (w 0x116414b869b106a 0x1cbc399873d04aa 0x33c1af81f30d96 0x254167870683f3) (w 0x151c39c886d0106 0x33c0f981f90482 0x4242e28326819f 0x1ae430688ef12c6)) (q (w 0xb8c35586b70d62 0x25438f820f0752 0x1e8c36c85470106 0xf8c03c89cc83f3) (w 0x258c123841d07c2 0x1ac435c860d0cc6 0x154c49c86ab0d6e 0x7e40f08c21025e))) (q (q (w 0x125c43c84d709ba 0x151421e8817037a 0x1fdc3db83770a86 0x1b643e787a3101a) (w 0x151c058873f1032 0x1fec4eb87b083f3 0x1eb41bb85428483 0x171420e424b8e86)) (q (w 0x183433189630212 0x1aac35b86b10d72 0x135c26e87110aa6 0x2c6c0de84971486) (w 0x1ee43ce86d30f6a 0x150c11989d7087a 0x30842a380b106ee 0x2a6a084c1e1025e)))) (q (q (q (w 0x213405e82bd8156 0x1eec167c15906ea 0x92c5c182410212 0x20406781f90162) (w 0x2c32084c0030022 0x20c04a8707041e 0x1cfc39c8349059e 0x151c08481f30e62)) (q (w 0x4404080cf0162 0x162c48a41098006 0x92e40c881b03f3 0xddc4eb84b90f79) (w 0x33c058824b0462 0x1cfc5c182ce8463 0x8c4125c1f30e62 0x20408480cf0162))) (q (q (w 0x1eda084c0030022 0x2ada118c8191452 0x216c06942cf86ee 0x2c4084824b0462) (w 0xc0088081019e 0x15042c7847c8103 0x2c41bb80cf8a86 0x25f2084c28b002e)) (q (w 0x218c42a849d0922 0xa0426c823d116a 0x1da43b9877b068e 0x8c62a381e50d9e) (w 0x64412380570229 0xf8c30e82e30992 0x1b0430486830d56 0x175c4dc8855093a))))))) (q (q (q (q (q (q (w 0x136411e86151546 0x1d0411c83470502 0x1cbc399840d0e72 0x2c41f682310d96) (w 0x2ad425c85470006 0xddc0848543087a 0x20400b80b10022 0xf4c2a2877a8213)) (q (w 0x1d0208ac7770ed6 0x2ba439e854507a6 0x45600b811503ca 0x150c23b8ae90ed5) (w 0x740018109022a 0x2c400883770972 0x1cfa084c081002e 0x4243bc811583ca))) (q (q (w 0x155c5a341098102 0x2b7c1c68203174e 0x1b3c3bd8ba90f92 0x1264385876d0ed2) (w 0x1dcc1a382550a8e 0x1ddc12a830d0e92 0x12e400e81e51732 0x5c1bb853d059e)) (q (w 0x1ce20c8c28b0162 0x23dc3588ad7068e 0x103439e864b0e82 0x12e400e81910e56) (w 0x5c1bb853d059e 0x275c3b541918162 0x644058801703ca 0x8c44eb87308463)))) (q (q (q (w 0x2c400b81090322 0xe04080110006 0xc7a008c1b914d1 0x6405e408181aa) (w 0x55c426815101ab 0x21dc394410982b2 0x6463a0864b093e 0x2e6c2248a290e61)) (q (w 0x2c943a081910d2e 0x28845f941918e7e 0x151455287310e7a 0x7c439f81910b1e) (w 0x23bc04183248323 0x154c09786b103c2 0x192c5d08255066e 0x8c639887410e7a))) (q (q (w 0x8c453b8bbf156d 0x8cc4eb873106c2 0x1d142a38b250322 0x6460f88567063a) (w 0x2c2118c455066d 0x1cfa0c8c0030322 0x2fcc0ce873102da 0x2c40c884b906e6)) (q (w 0x1cf20b6c00303e2 0x1a9c552873f1442 0x6740b68740833b 0xdcc2c58bf30e62) (w 0xc0f881910972 0x7c40f3872b0162 0x232413e40b18006 0x7d4058874282db))))) (q (q (q (q (w 0x1bea058c00303e2 0x1c0c37f86fd09fa 0x13640548a428323 0x2a65b481bd0896) (w 0xb120cec03712e9 0x2d240ef4239841a 0x1c743ad821d174e 0x92e10e8868847b)) (q (w 0x1452020c44b0081 0x2e6c407827d8816 0xc3610d8848858b 0x27d2192cba503b9) (w 0x86c08443379712 0x28a45df8a7687a7 0x93420b4499956e 0xc343af44a18492))) (q (q (w 0xa63e380288993 0x245226fc3771569 0x87c20f44fd8b1e 0x121c266441f90e6) (w 0x1c0c5b48936890f 0x125c57e88f68a2b 0x15361a389188a6f 0x15be48c8b5d0c6d)) (q (w 0x20c32f851303c1 0x954205856f16ba 0x16ee03284228a27 0x170626284b11369) (w 0x77404c8a130e11 0x2da42e2c1df1382 0x175e107820d0406 0xcea2fcc85b1849)))) (q (q (q (w 0x171c0ee45fb8ad6 0x2e9443945c783be 0x17be29985ee8bfb 0xf2a11fc533047d) (w 0x14cc070422d845a 0xf2e1728af681c3 0x233a2ffc44b10c5 0x93450546098a66)) (q (w 0xc862998320849b 0xe3a310c39112c9 0x18406f438f88ba 0x1ce1a6807281bf) (w 0x254a31ac34516f5 0x110c62b463b868a 0x1a461ac88c68ceb 0x37a020c1b50081))) (q (q (w 0x88c38440df857e 0x24943d846bd844a 0x2f6c05846c18ff6 0x34c097815c8d87) (w 0x147418e828514ee 0x1c520aec7fd0516 0x1ff2120c10d0482 0x91c305883f05c6)) (q (w 0x57628e815d0482 0x80c107820b1439 0x6f427d873502ba 0x118c360415d9636) (w 0x2c6c5fa815d087a 0x90654d82aa82bb 0xb8e44382cf0b29 0x2c8a360c31d16c1)))))) (q (q (q (q (q (w 0x1ff43fa85d708ae 0x5740de85310ad2 0x13ec2b3873505c6 0x1b0c05885290a62) (w 0x2edc05885310e72 0x159c4e780b10ace 0x1b0c36080b10a52 0x7c42b380b1176e)) (q (w 0x57605885310e72 0x1caa2b4c179149d 0x772360c1f103ce 0x1b0e3b0821b16ae) (w 0x10ec18f850d147d 0x2afc3fa86b111de 0x1fcc3fe897b073a 0x2e5460b8bf70406))) (q (q (w 0x14fc1a18bdd124a 0x1cd423682330a86 0x14740ae85670ff2 0x159c5db80b10a62) (w 0x1a9c39a46c58162 0x5742b386c50ff2 0x2c44e780b10a62 0xac21846c58ace)) (q (w 0x2640a681e08057 0x1b7e26c82388863 0x153c0c880a90dfd 0x163c52e40a98856) (w 0x1b9c5d886a88323 0xccc0a28a808e2b 0x1c523cec4730a86 0x243ce86fb04fa)))) (q (q (q (w 0xfd238ac547014a 0x1bdc14083db0c8e 0x1e7629785430686 0x11cc37d827d1761) (w 0xe8c38a81df0f3a 0x11440c886f9021a 0x151c0548b7f0dde 0x64622586de8153)) (q (w 0x1b8c38ac21d1265 0x1bd438080a90f3b 0x21dc3aa40a98d8a 0x6f459781910fce) (w 0xb123d3c09d0fd6 0x64621585470322 0x6f459183f70eb5 0x10ac5cd84c909b2))) (q (q (w 0x13261fb875e858b 0x1e9c10781910589 0x1e9c43686c50152 0x8f2162c0a90d8a) (w 0x64426481bd165e 0x1b1405487a7058a 0x2a436287a710da 0x8f6222827c8323)) (q (w 0x1d8411e885b1021 0x1fb404e81e105f6 0x2a4027819109fa 0x151c36285670a5e) (w 0x2960528b808153 0xa4c146897d0671 0x4bc5cb86f717ba 0x190c33180a503c2))))) (q (q (q (q (w 0xbf418286ab0d62 0x2a5428a84d709ba 0x2adc23186fb1646 0x159c4eb83690dde) (w 0x1bb436385470a9e 0x1bea052c1bd16d2 0xdb444386ef10fe 0x2945fe86f90b2a)) (q (w 0x151c2a785670dfe 0x304c3ce40a596d2 0xd0c37b83db0a8e 0x2941198bfd0df2) (w 0x159c37a87010dfa 0x296054854f0d8a 0x198c5cb829502c1 0x1adc358812f0bbe))) (q (q (w 0x24e42a987af01a6 0x1fa40de849713ae 0x10f42a387eb0fce 0x122a069c3770a86) (w 0x4ac16481410996 0xdc18c83b90012 0x10741278bab066a 0x134c17c86b10cc6)) (q (w 0x125c59189390aa6 0x153c40b80cf037a 0xddc2a1843d0a8e 0xf4c04e81e1025e) (w 0xddc04e81e103be 0x6441e9880c8323 0x34c04e81df03c2 0x782069c3770bae)))) (q (q (q (w 0xbec04e836b0212 0x1b1406987ed1032 0x1fa2069c0a50152 0x1fb20c8c2e310de) (w 0x159c069819110de 0x294054854f0d8a 0x273c625854081a7 0x34c02785950a62)) (q (w 0x2942a786c50ace 0x1cd46258bfc81a7 0x159c27e804f0a62 0x216c08488188323) (w 0x2740f082fb06d6 0x9f44e7804e84fb 0x29406981910fda 0x1b142b3854f0152))) (q (q (w 0x2a61ed88ce814b 0x782069c0a517b1 0x7e43f7809d0052 0xa62b3852f009e) (w 0x77c0f083d30b29 0x27441e837110de 0x159c3f781911036 0x1b1405280d30052)) (q (w 0x13c4338bf88053 0x1b142b3802903f2 0x219c412402981a6 0x29406980290fda) (w 0x14bc29b40298d8a 0x34e01486e4814b 0x165405283d30e7d 0x21bc39e81910e82)))))))) (q (q (q (q (q (q (q (w 0x20f41b881df03c2 0x153c5928737013a 0x1b1406980290ace 0x1cdc43387448323) (w 0x34c01486c50322 0x1b9a014c0290e86 0x2b2069c20d1512 0xa400540f781ee)) (q (w 0xddc5db804e8017 0xa436287708323 0xa360f2873684fb 0x9f414ac01f0162) (w 0xd04147833a84fb 0x2b7c2b586ab0c86 0x1b3c59185531272 0x125c2a3876d0ed2))) (q (q (w 0x25c1de88d6851f 0xa3c469820f0e16 0x2cbc50c8bb70ee6 0x22145d4877b087a) (w 0xa3e2a7856709fa 0x20f2162c567176d 0xbee3bf82e38b16 0x159c162804f051e)) (q (w 0x5cc486428f8eee 0x10ac1e9cc470683 0x14dc3a0823d0ebe 0x82400f85670322) (w 0x20f2264c28f0a8e 0x159c02784c90b1e 0x2c13e828f003e 0x26c5f544c98052)))) (q (q (q (w 0x564004884d00da 0xa3a26bc0ab02ae 0x135c027451583ca 0x1cfc26bc01f0ace) (w 0xa3c2b381910a2a 0xa4005827d0992 0x8e41e9875a8993 0x163c4078b9b09b2)) (q (w 0x159c0c8842b107a 0xf4c26b880c87a7 0x159c02781910992 0x2c13e828f003e) (w 0x162c00e43d38052 0x7c2b3804f107a 0xa4005827d051e 0xc144be428f87a6))) (q (q (w 0x14244e98491093a 0x19bc34186bf0a06 0x10cc26c85470b42 0x1dac3b982810bfe) (w 0x13640de844b1452 0xb1402787690d9e 0x1dea1e9c5470ace 0x13c39583d309fa)) (q (w 0x13c17d8567058a 0x1de217dc567058a 0xb1402782fb059e 0x17c416442c58ace) (w 0x9c419a809b0012 0x12c462242fb8632 0x12241a043d385f6 0xb121a0c3d309e6))))) (q (q (q (q (w 0x2c13e828f03ca 0x242c19643d38052 0xeb41dc89db0962 0x136411c87290682) (w 0x2ad44428741087a 0x10ac00f8567009e 0xb142b3819107a6 0xa4005827d051e)) (q (w 0x13c1718029003a 0xa3c162801f0ace 0x76014800b04fa 0x159c02782cf0229) (w 0x2c00e82c5003e 0x2e147827d0052 0x760058029002d 0xa613b809b0669))) (q (q (w 0x1cda04dc09b04d9 0x9b60ae811583e2 0x9b613681f10e81 0x1fa411e87c70ea9) (w 0x2c439b85470466 0x2c43b887ef0fce 0x1cd211ec01d04da 0x9b42b3823d0466)) (q (w 0x128c4a0423d803a 0x4bc41c89a684db 0x9541ce8be684fb 0x1cc439d8b2506c2) (w 0x2aec00e81f10e7a 0x7408a801d015e 0x8f611e801d0d82 0x8f4147c1e70039)))) (q (q (q (w 0x33e1b480ce847b 0xb161b283550fe5 0x1dd438d8a051265 0xd060f8801c85c7) (w 0xcd21e9c3690a79 0x28c1de81e115c2 0x307439c44c982ae 0x7416284d78e76)) (q (w 0x1c6c28d826c89e7 0x2a439c42e385c6 0x110c205852f05c6 0x10ac06784f30e56) (w 0x8e42fd88408153 0x23dc35586430a8e 0xfda11cc455092e 0x55c39482e3979e))) (q (q (w 0x1ce429883550472 0x1d0211cc73f0e56 0x1c1a067c0cf07a6 0x41439f872b0992) (w 0x33e1b480cf0472 0x1c1c11cc92d1265 0x33c16284d70e56 0xd0411e801d0152)) (q (w 0x1caa054c3410e62 0x2a60548341164a 0x2a605483410e79 0x1d12067cbcf03bd) (w 0xa3c054823d8682 0x2c42988be48153 0x29ba058c01d022a 0x1b7c394428f803e)))))) (q (q (q (q (q (w 0x1d0443b843d0e7e 0x7c43608543156e 0x2a400e8369156a 0x112c39842c58162) (w 0x118c3db43418892 0x1d021e9c3410e7e 0x191c54c444383ca 0x1cec39f83db0502)) (q (w 0x1cd40f88bf30e62 0x7c439d44c98ace 0x13ce0f8870689af 0x1b02264c3430992) (w 0x8e606581f10472 0x227454c44c98992 0x2f942a383db146e 0x8e427944d789ae))) (q (q (w 0x10ec269834309ae 0x8e614284c908d2 0x72264c4110859 0xb1405880a90472) (w 0x135e18c82708473 0x165428684e50842 0x13ce234889f0876 0x7c42b684730a85)) (q (w 0x8e42b3828509e6 0xb1405880a9003a 0x8e625b84208153 0x8f2162c1730fb1) (w 0xe5449d40a98152 0x740548a7a847b 0x2a40c586c08153 0x86c38440a9803a)))) (q (q (q (w 0x8843a4418b843a 0x1a5a25bc18b0e16 0x192c3a0873f1736 0x740f889d70e8a) (w 0x80c05485450152 0x12e2279c0a91452 0x12e605484f306e6 0x1cea279c547126d)) (q (w 0x1ce455d873709a2 0x80c00e80af03e2 0x11e454e850d8972 0x2a42b384b90b2a) (w 0x14561b685408973 0x2a625c850d0152 0x1d0225cc36d1151 0x87c360450d8372))) (q (q (w 0x2b2054c0a9003a 0x33400e406780ce 0xb1444440a98152 0xec00c88b6815b) (w 0x9ac15782a900f6 0x29ea01dc4771782 0xb8a00ec01d0152 0x159203dc21b131a)) (q (w 0xd4442e40a9843e 0xb1605f80d6819b 0xe00e85290005 0x14e2171c1f30039) (w 0x1cda28dc45906a6 0x14f6001853785c6 0x83c1068b190dc5 0x34e3818b4d01a6))))) (q (q (q (q (w 0x64a13cc2790845 0x106a0c9c051028e 0x151c3ed4565849a 0x7d400e456b93be) (w 0x4962a581248adb 0x17444778a230e71 0x22c46f80bf01ae 0x156a05fc7290752)) (q (w 0x24b444c44a7894e 0x17ee58385768ba3 0x15d22ffc489149d 0xe94253464792ce) (w 0x1e7c36a8890894f 0x1a5e10188988cdf 0x259a0f1c6bb03c5 0xe2444d46bb8256))) (q (q (w 0x7f4362c5770d7f 0x1b7e5a781fc8dab 0x1cf23cfc3390f89 0x2a94525873f0a26) (w 0x1d0439c87310466 0x19ba119c53f087a 0x2d3c100466f8f8a 0x3ec1c483ea8f4f)) (q (w 0x35e1cf80d68f6b 0x1f0e2be8a470aed 0x14123e3c3870635 0x68427a47cf8d0e) (w 0x8b416441a18912 0x158424282c8845b 0x15d42b189871722 0xfea27ac57d0913)))) (q (q (q (w 0x7c43a347e1860e 0x2106033815a8ffb 0x2ac42a0847906f9 0x11e4558484d8b06) (w 0x19c62258670909f 0x1222428c46d1561 0x17443604489844a 0x127c05f45d183e2)) (q (w 0x2fe0f881050ba6 0x1502082c6450bf5 0x298419e45fb8686 0x2134427823290bb) (w 0x8ce18e84fb0b06 0x1d02426c7c30e89 0x1ce41a58233017e 0x2bc0f885d10d82))) (q (q (w 0x2c040f8884d1602 0x185c14d40bf815e 0x15b405f87fc8467 0xa6e3488654817f) (w 0xd2e2a885210edd 0x109a05fcb87017d 0x2d64281406580ca 0x29722b6c1b90022)) (q (w 0xa4418545d18b0a 0x1a4638a87368523 0x213625a8a4d1795 0x8e227ac21f09e9) (w 0xcac0f0423984e2 0x191c100432b8252 0x15ec2c283ea8c8f 0x218e08f804e90c3))))))) (q (q (q (q (q (q (w 0x2a4a23ac4750d39 0x7dc375469d83ea 0x1432434c69d0e5a 0x272c035450d8362) (w 0x39e07c80e690e7 0x1e443a581370e59 0x21fe251890e90f3 0x4341cf829b11b1)) (q (w 0x226e00e874a8537 0x2276027801f0ecd 0x1532066c0cd0f19 0xb1c26648b59172) (w 0x2d443c644cd857e 0x2cdc2f985229173 0x23261b88a568a47 0x24dc2f989950d61))) (q (q (w 0x1c122f9c547092e 0x233e00e87f1017e 0x21e412a8a5f0d5d 0x1a9c44387950f22) (w 0x107c23e48db8e96 0x107e145857d1612 0x237e3ca8b131549 0xa140278a770e69)) (q (w 0x15f4443841e91c3 0x13ec18e878511c2 0x107e0fc854f11be 0x107c46fc4771249) (w 0x23862298b96883f 0x2902264c4d50991 0x1a7400e48f588ae 0x24ce2158c4891fb)))) (q (q (q (w 0x2cc19e849f0521 0x30c1f280010092 0x16fc2e786310c9e 0x14742a486290c46) (w 0x1554079807105a2 0x36c4a881250ab6 0x23bc2d886b101ae 0xfec42589ad0c82)) (q (w 0x24f432285cb0caa 0xea404587870f06 0x156a000c10706ba 0x2ce24f8049842e) (w 0x85c06bcb1b0e19 0xe8c06b40f38e96 0xc3407940d78ab6 0x1e3a06bc0d701e7))) (q (q (w 0x23dc06b879b157a 0x23cc33e40d781e6 0x7e43cc80f30752 0x1e4412a8abd0f36) (w 0xa4604a870d0106 0x128c1f2c30d0e95 0x3843c945cb81ae 0xd64488878d11b6)) (q (w 0x193e3c4804e81c3 0x1e6446680e10ace 0xe7c47786b10b96 0x24148878f123e) (w 0x20c04a80990e1a 0x2cf433a40e18f22 0x1e52148c39d06b2 0x1ac406b849710a2))))) (q (q (q (q (w 0xa443c9831f11de 0x193c4328799073a 0x1e1412a878f06b2 0x2c3c59e82308523) (w 0x1e6c0798547122a 0x1e140708291157a 0x7e43cc45cb8f22 0x1e1407082910b96)) (q (w 0x7e402740e18f22 0xde452b879b0a5e 0xa4607087d10f26 0x15143cd80a50f29) (w 0x3cc3e88793157a 0x1e6c297804e814b 0x198c51783e48a8b 0x1e5424b80d70d62))) (q (q (w 0x1e640528545109e 0x1e4c222840b0522 0x1e4407087d10e5a 0x2242070c8df014b) (w 0x150a0d6c1bf035a 0x6b2148c0a5187e 0xc0445e80730822 0x127c507874a80e7)) (q (w 0x93c1288073091a 0x1884557891d07ba 0x1e4c57f83010502 0x11cc23487950e5a) (w 0x1e0c3c68291087a 0x3cc05286d10f0e 0x3843c28359073a 0x29e43c640738f1e)))) (q (q (q (w 0x3cc33e86ab0b42 0xddc2a1843d0a5e 0x1e4c26f879509b2 0x28a43c28abd0f36) (w 0x3860528073059e 0x2902148c1491475 0xa443a589ef093e 0x136407083a90e1a)) (q (w 0x1e542a3843d0e5a 0x137c3cd85430f26 0x1cc55e8377059e 0x1e62039c0a501e6) (w 0x1ce0528073083e 0x2324052c1f90c9d 0x6b2070c0730f16 0x175412988bd07ba))) (q (q (w 0x1f443c2830115b6 0x106424787930a3e 0x1cb41d18b05172e 0x784386878d025e) (w 0x190c331865b0e2a 0x35c35586b10d6a 0x2c4421e8791092e 0x159c41e888510de)) (q (w 0x1e1c3c1878f0c9e 0x1cc3c5809d0da2 0x35e070879901e6 0x2b243c983f70211) (w 0x1e54437812f0f22 0xdc404e84fd03c2 0x1e6407980730f16 0x35c55e879b01c2)))))) (q (q (q (q (q (w 0x2ddc2688b1080e7 0x38610e870c81af 0x21b43c884970ba6 0x1cc375878b01ae) (w 0x3ce1a181df0406 0x2d0c084c7150e19 0x2ccc35541f98f1e 0xf6c13688c10816)) (q (w 0x128c0fc8b110a8e 0x117400481470e96 0x216c39687910252 0xda41b6878f0f0a) (w 0x78409780730dd6 0x14ec1a181df0406 0xccc54040f381e6 0x3cc3c641f9912e))) (q (q (w 0x11cc2a18b1303f2 0x35c3c640f38f2a 0x227206bcb130f16 0x160c57981f980e6) (w 0xa463b38b0f0f2a 0x332167c00101c1 0x1e4446086b50cb6 0x41c07981f90dd6)) (q (w 0x35c38a870d0746 0x1d2c5888b771626 0x1e542c181f90dd6 0x1c32066c291161e) (w 0x3341018217013e 0x27e589874b0522 0x1a5c066c28f0ecd 0x289406640d78b06)))) (q (q (q (w 0x1e54587809f0b06 0xd9450f8882813f 0xe8c2a38b7f0f0a 0x1c34000878b020e) (w 0x2ddc58880d7013e 0x160c0fc86eb1626 0x14fc04fcb0f0f2a 0x35e3ca8479019b)) (q (w 0x3ce0fe81850401 0x616239884d1115 0x2cea0fcc69f0f29 0x7e43c9878d15fe) (w 0x33423987910686 0x35c2a087850f2a 0x35e518874a819b 0x2adc2c283690931))) (q (q (w 0x15f414741f9910e 0x27c06642918b16 0x131425889c8813f 0x27c45c8792819b) (w 0x11dc3c7879b0f0a 0x8ea199c54308d2 0x295c1994365895e 0x157c26083648667)) (q (w 0xcce19983bb0b16 0x142c26c8301128d 0x136c21943658a06 0x15ec1c4886087cb) (w 0x10bc10083f789a6 0x1072208c0ab188e 0xb56252818105aa 0xb2220fc6bf0401))))) (q (q (q (q (w 0x20ec0c1426584ca 0x2c4c41e41838bde 0x12be23c88d08933 0x1892260c3a30165) (w 0x49656584a7024a 0x1154262c09f0f2d 0x2a1c20c44df88b2 0x13f64c888888833)) (q (w 0x14ee0f687150ecd 0x51c0c981170709 0x64e04a8227006e 0x21a40c984bf1475) (w 0x1d9c246853b07da 0x64e3ca878503da 0x64c24b80d70f21 0x7b43b381790f32))) (q (q (w 0x1d9c0bc80d68327 0x9f451d40d783da 0x1a6c61e8be90c7a 0x21a41ce835b118e) (w 0x1d9c0c980d70f22 0x1e6429d878b03da 0x64e125879081af 0x1d9c06b874b0946)) (q (w 0x86206bc79903da 0x28bc2ad825b0c02 0x20d4458883f063e 0x15242a58c3d0d36) (w 0x86622d8a870a3a 0x1ac43318bad03b5 0x1e0c10e82190aa2 0x21a404a80cb0f0e)))) (q (q (q (w 0x116c54381ed0ece 0x1e2c1ce835b01ae 0x1d9c0c987990a76 0x20fc48940d783da) (w 0x2ab419d41939162 0xf4c1b287848433 0x7e451489150f26 0x11a0fcc09f09f6)) (q (w 0x17942cf85bd010a 0x1374038816b0bc6 0x4c416a8a2b001e 0x115c2f988f5091e) (w 0x189c0be81f90f22 0x1acc02785ed0cc6 0x17ac57986b70d62 0x6d4109849f0aa6))) (q (q (w 0x7c3688783026a 0x1e6c3cc8547013e 0x125c22a8416826b 0x22c409b887e83f3) (w 0x23740274227907e 0x7cc40c404f8b16 0x1e9a13ec7930e7e 0xe160f0809d188e)) (q (w 0x14ee05f86fd10b6 0xb419d8bb91559 0x147c3fb8bab068a 0x2e5c247876f049e) (w 0x140c1bc8385025e 0x177c33186270f6e 0xc0418382ff0c86 0x1adc35886b305f2))))))))) (q (q (q (q (q (q (q (q (w 0x115c2ad88bd0d56 0x1e8c36c81bd092e 0x14ec39f880d073a 0xe1610180bf0dfa) (w 0x25ec31c851d0209 0x1edc3fb8bed04aa 0xe1440b8583109e 0x206c1ce853b101a)) (q (w 0x2074101831d043e 0x41629a8793003a 0x17b40be81631219 0x156c50a86b70eba) (w 0x205c09781bd092e 0x21bc2c181e1101a 0x1cfc101883d013a 0x207438a871f0746))) (q (q (w 0xe1640d8535003a 0x1cfc1c281f10df9 0x743c943858f26 0xcac529453b903a) (w 0x7440e857d14ae 0xcae29a83850f26 0x41619581050fd1 0xddc37e80bf0f25)) (q (w 0x205a195c1051006 0x163c40e879302ba 0xcac2a0415d8b0a 0x576082880302ba) (w 0x5743f485d10a75 0x226429a81051006 0xcbc032410584fa 0x2fc00140658632)))) (q (q (q (w 0x5761d480c08007 0x11f213ec06f0611 0xcae2a0853f06f2 0x19e21c2c8b50d5d) (w 0xe442a8453b893e 0x15fc2af45458a96 0xb1616282008aa7 0xfaa244c57f0911)) (q (w 0x7943bc43eb87da 0x158a082c73f020a 0x2aa2027c223009e 0x84e10985bd893e) (w 0x1b211ec54b0479 0x199c1a5454b82a6 0x24941e9434b8d6a 0x4143c943d3887a))) (q (q (w 0x172e05f853c820b 0xc7a2e8c4970a01 0xe743e484a98952 0x4122e9c25506b2) (w 0x10ac23f45d5910e 0x11b6236810488ff 0x11ea143c42b050d 0x10ac144447b8856)) (q (w 0x13e621584f88513 0x412274c4e90209 0x10ac0ad443b8876 0x11be237810482b7) (w 0x412235c46b0209 0x11a4082447188e2 0x11f6215847c88d3 0x412272c4e50209))))) (q (q (q (q (w 0x13c408244ed89da 0x10d621a810489e3 0x4120abc1570209 0x10e40824437886e) (w 0x5660ac81048873 0x4120aac1550209 0x10ac41b45e3913e 0x17ce4d181048bd7)) (q (w 0x412300c9ab0209 0x271c082464f9202 0x1b6656681048ceb 0x41237ecad30209) (w 0x2314082471f956e 0x13de27b81048e7f 0x311a328c6510209 0x1eb4082475d8856))) (q (q (w 0x1e264ae81048ef3 0x412353c6a70209 0x10ac39a47939702 0x1e8e21589888e6b) (w 0x4120d7c42b035d 0x10ac30347ad94ee 0x1ede48481048c0f 0x4123f4c9310209)) (q (w 0x214408247f79206 0x104621584109007 0x412406c42b1081 0x1a7c08247d18fa2) (w 0x68621581a0820b 0xf4a195c42b0655 0x125c2e943d38856 0x3b41fa442b88aa)))) (q (q (q (w 0x11a421240ed87be 0x132e0bc84ca8ba7 0x249a34fcb770a81 0xa04299833d168a) (w 0x20661bc87e8902f 0xc6a40dcc3b0f1d 0x4dc357481d858e 0x201c27a880a8d5f)) (q (w 0x27143ba881b003a 0x1782403c78f1012 0x7c43c745e1836a 0x206e42d888c9013) (w 0x176c0b0483788d2 0x74405483b844e 0x2026404873a9083 0x14d45bb8baf1081))) (q (q (w 0x1ecc09781829083 0x1fcc4028105095e 0x212e40486f91082 0x128c426c21b0eb1) (w 0x216440088071096 0xcac5c784109097 0x197c33185a10d62 0x10fc5648b051016)) (q (w 0x80c40486f90816 0x212c24b84fb025e 0x104642c8801100e 0x21843da82c71295) (w 0x15b4269857b0aea 0x153c3c782270d0a 0x18c4008203100e 0x51c39d875900c2)))))) (q (q (q (q (q (w 0x212c3e887b308aa 0x202c32788591002 0x18620888090df2 0x24030801d0f1d) (w 0x8744ea40618a6a 0x1be40308c24828f 0x51432640619012 0x2a9428988008823)) (q (w 0x114441e87e5068e 0x12bc3d987f313da 0x202437c88051082 0x80c0a3855a8a27) (w 0x2c9c4264147900e 0x125c0a386b10cc6 0x15b64008513100e 0x150c14984770f65))) (q (q (w 0x23bc4218323064e 0x127c05988bd0d62 0x1e3c5d1821b0eb2 0x20c04a871b0752) (w 0x201c2b6814503c2 0x13ec10188090df2 0x144e03085130896 0x1f9404e812903c1)) (q (w 0x202437c85130adb 0x412289c73b00c2 0xc9a3dac8051082 0x784041809513aa) (w 0x23bc3318923025e 0x125c12a81470d62 0x202437c87d10f66 0x51e40385130f6a)))) (q (q (q (w 0x51c40081450ca1 0x1f440308007063a 0x15b440486f90a26 0x18640486f900c2) (w 0x1be4030809903bd 0x16bc33341479012 0x144e12a845d083a 0x144c3d989330fa1)) (q (w 0x20043ac83a90946 0x2b74354871b0106 0x51c00489c103be 0x1f9439d8807025e) (w 0x202437c8061126a 0x75a030c06103ba 0x11c42a141478b56 0x14e45bc86988a27))) (q (q (w 0x89c34d456d8502 0x1845f045ab987a 0x1e3c39d89c50eea 0x148441c81f880c3) (w 0x2e5438f41f98c7a 0x250c0a345af8f5a 0x1aa61aa8a8e828f 0x2d5237cc01d0e8d)) (q (w 0xf141d9833111fe 0xcc6429890508e6 0x10ec27b84850841 0x13de58a87ea890b) (w 0x1c6e17582ef0859 0x258239dc34f0f89 0xbb4175834f00d2 0x1d6605f87c080d3))))) (q (q (q (q (w 0xa723bac83d0de1 0xba4018845112ae 0x1dd43c7c2ed05d6 0x1ece00e87868eeb) (w 0x1f5c2c287b58fbe 0x19ae205866a8fcb 0x1f14030839d155d 0xbac174834306ee)) (q (w 0x1cca3f9c54105da 0x1e1a400c78703ca 0x43c3c34805817e 0x184321865313c2) (w 0xa3a087c5350fca 0x1f96584853f0b16 0xce21b9c37300c1 0x6f44f2410f821e))) (q (q (w 0x20262e587c0900f 0xa3e2bf858d051d 0x1821b3c36700c1 0x162c03045858b0a) (w 0xda61b480608b17 0x1822c0c58100c1 0xddc030458d8b1a 0xeee1dd806086ef)) (q (w 0x1821b5c36b00c1 0xff4030458f8b1e 0xf0e1e1806087fb 0x18208ec11d00c1) (w 0x161c03043bd877a 0xefe1df80608b0f 0x1821e0c3c100c1 0xc3c03043b98772)))) (q (q (q (w 0xf9e1f38060861f 0x182188c31100c1 0x100c03043138626 0xffe1ff80608807) (w 0x1821bac37500c1 0x100403043ad875a 0xebe1d780608803 0x1821d8c3b100c1)) (q (w 0x47c03041198232 0x10262048060823f 0x182202c40500c1 0xfb41e74061880e) (w 0xc5e1f68316879f 0xdf2203c3ed0b2d 0xfb41e6437d87da 0xf461f683d0879b))) (q (q (w 0xdea090c3ed0241 0xfb42c8437b87da 0xfb61f685948b23 0x61204dc36f0135) (w 0x112c1f241858b12 0xcfe299833e87cb 0xcc22cac57d0ba9 0xafc11c4185830a)) (q (w 0xcc6400838e8473 0xd2a1b2c44906c9 0x14cc2b7434b892e 0x15be1dd8562871f) (w 0x1cca2cbc3490cdd 0xdb43ac480b88b6 0x1f7c49288d50de2 0x1e1c3eb801d08e2))))))) (q (q (q (q (q (q (w 0x20e60f987328eb3 0x1c4a3acc7870eb2 0x14b433747138a32 0x210e400876c9083) (w 0x212e40088750ed9 0x213639981f30f0d 0x12ac3e948518f66 0x1bc41648a0907e6)) (q (w 0x24d41dd83b30792 0x16c02c82ed05d6 0xae415b82b500ba 0xece1c688010eda) (w 0xfce17582e91289 0xfcc429c5d513f1 0x1f0435387d30bf6 0xe342b087330766))) (q (q (w 0x1645c988dd0afa 0xadc15a805d00b6 0x1f7c3ac87ab0572 0x21343eb43b390a2) (w 0x20043b6821f0766 0xbac1748ab28767 0xbbc21943f385da 0xecc22682eb0a66)) (q (w 0xd4c176833e889b 0x1132353c3b30f8a 0x1f1435386490c3a 0xbbc1758432889b) (w 0x113c39946a78766 0x298c35347598766 0xecc29982ed05d6 0x1f4c2868a708d4f)))) (q (q (q (w 0x1d443e584ab0816 0x8a4379878704ca 0x15bc04e855f066a 0xd5c3e086f10776) (w 0xbac17483430692 0x14cc400876d05de 0x2b1a132c5810766 0xd5e29982ed05d6)) (q (w 0x1eac3ac82650d4d 0x9961f387c5089a 0xda437888050f81 0x9943eb854106ee) (w 0x99642687b50b02 0x742c585770fbd 0x1502226c8390fae 0x11343c3456f86ee))) (q (q (w 0x434389426584ca 0x194c0fa89e10de2 0xecc400876d06ae 0x9943c387c5069e) (w 0x16243d9818486af 0x1cca0c2c3570fae 0x1f4a226c3b30896 0x1f5c21e844d097a)) (q (w 0xd1419c444d86ae 0x1bce17682eb0d4f 0x12f61ab84bd0fad 0x1eac399834d0ee9) (w 0x1bcc3e084bd08f2 0x102c38d86730c56 0xecc3e285330f96 0x1f5c2c4844d04ca))))) (q (q (q (q (w 0x2c243ef426586ae 0x11cc0c287871012 0x6161ab87d704ca 0x1f4c39988070f0d) (w 0x1c6c2d08683030a 0x14cc42587cb0816 0x6161d9844d0f8a 0xbac17484970cd5)) (q (w 0x9960c287db05de 0x1f5c1abc3690a81 0x11943db87aa8767 0x2102226c733089e) (w 0xad402e805b00b2 0xeca25ec2b9056e 0x16143da43b3909a 0xecc41c866b8fae))) (q (q (w 0x190c3cf43b38f0e 0xbac29c86990ce7 0x1cec1d946f385da 0x1c4c22686f28e27) (w 0x27fc3398652889b 0x210a339c2ed05d6 0x1a43e2444d889a 0x11343e5880b0766)) (q (w 0x17402d80591082 0x1a615c82b7056a 0x16433785330a25 0xadc15a805d00b6) (w 0x1a43eb836d0572 0x10f413287d2889b 0x1f5c1b6854316fe 0xdb4289844d00d2)))) (q (q (q (w 0x27e2226c0690fae 0x164057844d0076 0xadc15a805d00b6 0x1a43eb836d0572) (w 0x99428e8a348077 0x2dfc21e87d3092e 0x80c43787cb110a 0xec37889350fa2)) (q (w 0x6143ed82ef05d2 0x1a43eb88010eda 0x14c440187de8077 0x16433780690fae) (w 0xadc15a805d00b6 0xba43e6444d8572 0x14740c287db05de 0x14c422687d28a63))) (q (q (w 0x19ba226c03b0f56 0x16422685318a66 0xadc15a805d00b6 0x164298444d8572) (w 0xadc15a805d00b6 0x206c2a145318572 0x11344fc853108d2 0xad402e805b00b2)) (q (w 0x20043b682b9056e 0x33a226c0690fae 0x14c4400876d02ae 0x2aba067c44d0406) (w 0x221421e895914a2 0xbac1748371013a 0x1f5c400876d05da 0x1f141a680cf00d2)))))) (q (q (q (q (q (w 0x11361d9803b0f56 0x1f4c3e586870ba1 0xa7423684690c36 0x10f439980310f1e) (w 0x1f6c17782eb05d2 0x33c03487d7030a 0xec3d587c5069a 0x14c622686f10766)) (q (w 0x1bc4298810f0a7d 0xd3403487d7089a 0xecc01d87ab0f8a 0xee17682eb019e) (w 0x1f6c3c787f30de1 0xec3e085fb030a 0x41424b87d280d3 0x95428f85331376))) (q (q (w 0x1f0417582e907e6 0x33e0c287db0076 0x14cc132410f8cde 0x11dc23887d30f96) (w 0x1f1429f843d08f2 0x147459689fa8767 0x1f4c3e58265092e 0x10f423c847708e2)) (q (w 0x14d41d9866b073a 0xec3e081850fb6 0x249440286f084cb 0x996132803b0f82) (w 0x6143ed839d0ce5 0x14d429f866b06b2 0x9943d5803b0f82 0x2b8c3a989f88767)))) (q (q (q (w 0xecc28e8be91516 0xd644ff8655106a 0xba429f866b073a 0x17402d805905da) (w 0x1f0415c82b7056a 0x14d40c287db0076 0x3082174c2650f56 0x20fc49f85550106)) (q (w 0xd644ff8655106a 0x1f6c01d87c1073a 0x1eac400876d030a 0x214a1d9c51d04ca) (w 0x17ec3e28533019e 0x16c02c83b30cd6 0xae415b82b500ba 0x10f413287ab0a6a))) (q (q (w 0x16408740cf85d2 0xadc15a805d00b6 0x10f413287ab0572 0x1a4337410f85d2) (w 0xad402e805b00b2 0x9943d582b9056e 0x1640878853019e 0xadc15a805d00b6)) (q (w 0x1a62fd87330572 0x160c3c38a6b0fa5 0x1ae4313856b0fbe 0x27fc39986530cb2) (w 0x1a4335839d06b2 0x14d413287ab019e 0x1f040c287db05de 0x12f43eb40698076))))) (q (q (q (q (w 0x17e43b640cf80d2 0x1ccc03487d703da 0x7dc378410f82ae 0x1ccc03487d7021e) (w 0x1a437987d6821f 0x1a43eb80cf1016 0x1642cb810f0f96 0xadc15a805d00b6)) (q (w 0x1f5c01d87c10572 0x113c219405980d2 0xce4324861d0e66 0xbbc17587c50692) (w 0x14ac01d87c105da 0xee02c80690fae 0x1662ad812f13cd 0x93c1ba83130555))) (q (q (w 0x16e06088ad073e 0x56a02ec30f0811 0xec11b40698252 0x43e01d8412819f) (w 0x18920c2c03b0b45 0xec02f42378076 0x99601d85c280bf 0x18a215ac03b0b4d)) (q (w 0xec31142b78076 0xba601d859a8573 0x277215dc03b0575 0xec2dc42eb8076) (w 0xbbe01d89a485db 0x44a0e1c03b0385 0xec08141138076 0x93601d824c8207)))) (q (q (q (w 0x20ca187c03b0ac9 0xec4df43b38076 0x6b601d81ac87e7 0xc8a01dc03b0249) (w 0xdcc48b4125868e 0x1fb4451856e8827 0x184c11b40b18162 0x2212fc25f089b)) (q (w 0x21bc23984310822 0x20a4251863e8823 0x163c2c48359073e 0x198c35744bd84aa) (w 0xea405986b10e8e 0x115424d89af1256 0x82c25e88230372 0x147658d8726897b))) (q (q (w 0x14641f6451f897a 0xcd420080bc8a63 0x4a40b08ae1005a 0x4bc3a382270bb6) (w 0x147c3f8809d03c2 0x6e44958377144e 0x1efc40a882308aa 0x93c4ec81e08a3f)) (q (w 0x2741b8855d066a 0x22c425e87f1126a 0x197429886850e4e 0x115424d851f07da) (w 0x147e40a87bf1046 0x11b43a38663164d 0x1fc42ad88850d62 0x2c6c39384bd0746)))))))) (q (q (q (q (q (q (w 0x16244148a270946 0x1efc40a851f0b1e 0x2922208c411097b 0x194c32187ff0e6a) (w 0x1c9c086839f11b2 0x1fc41f683590a32 0x1d9228fc82310de 0x2ce1d480b310ee)) (q (w 0x1ac447781250ffd 0x25439383a90166 0x163c41181e10106 0x21bc3f885411256) (w 0xddc2188009028a 0x11cc28f40b38f7e 0x280228fc5410a86 0x2dc0f045658862))) (q (q (w 0x2cc61f851e8ad7 0x10443b240b38f7e 0x19442d785d50292 0x2ce43784310166) (w 0xb220a4c15900d9 0xa1228fc3af077e 0x11c4159458f86e6 0x14b428d459786f2)) (q (w 0x166e5cf80088a37 0x86c0fe81e30d89 0x14f20f1c21b131a 0x1fc42d1c01d03ea) (w 0x10ea0f1c78b03c6 0x31843c545a7850a 0x3ee07d83ea8b73 0x1c5a2e1c0cb0da9)))) (q (q (q (w 0x743f885c316da 0x229408088808b87 0x1bd42a080b10686 0x8743f78717022a) (w 0x1fac24d85c3043e 0x1f9c3f681e30eaa 0x1bd2058c78b0b72 0x4063c5873703e2)) (q (w 0x4060808c390a81 0x4043f784a30305 0x78c3aa8737026e 0x1ebc3f381050fc6) (w 0x1e2c00e87f1109e 0x1fb2058c5350162 0x2c43c5810198c2 0x16e455287ec8163))) (q (q (w 0x30fc2a041158162 0x1c05341838162 0x60c42d81e1101a 0x1fb4058853f08d2) (w 0x2d8a053c78b18c2 0x7943c540b1875e 0x78e1dd855e8307 0xada099c1330765)) (q (w 0xc7c2d28397074e 0x28342078013010e 0x95420b8ad5083a 0x4ca009c35f08b2) (w 0x1062099c4a50926 0xe7c024405980b2 0xd7e251855a8093 0x25aa1ddc4ab0abd))))) (q (q (q (q (w 0x97419344198d0a 0x20b461e4327811a 0x112c20581370936 0x138c28244938a56) (w 0x12ae0f28910894b 0x1d943fe84bd0e09 0x244414584150452 0x1c12282c4ab0f02)) (q (w 0x1fc42dcc93503e2 0x16e43c045c3971a 0x16e442488ce8b73 0x14143c085c30eca) (w 0x208c48885350956 0x4f447144ab8b12 0x61e1ac81868a0b 0x20a449584ab0e8d))) (q (q (w 0xd8e1b185388957 0x1e61fa807907e1 0x1c322c4c6910e0d 0x1e7437a40d781ae) (w 0x1e408983f48b73 0x170e18884088227 0x6160db81a70309 0x1b20d3c3130811)) (q (w 0x109a08cc11f0232 0xe041f541b79216 0x125c1d1855a8627 0x1fac3f387170fde) (w 0x174645087b08703 0x17e629a84b312bd 0xddc2fdc5850a81 0x18962698a588c47)))) (q (q (q (w 0x126c58188b30021 0x2ce46f80b28c53 0x22fa328c4bd17fd 0x2b8404d8bab01c6) (w 0x4a405c83710012 0x2740f08651126a 0x12fa05cc0b3107a 0x194405c80bd006e)) (q (w 0x27441e837103c2 0xea428e40b98166 0x862071ca270ab6 0x24ac1a288f905fe) (w 0x1ac4343850b01c6 0x198c26a84db0c86 0x19c424d86290cbe 0x1b8409781410eca))) (q (q (w 0x1cd40de84450f52 0x2ab408542198ffe 0x6cc07180451256 0x17b432d86b10302) (w 0x199c33184d509b6 0x4dc24d86290cd2 0x11143d486e10ce2 0x25439384e1037a)) (q (w 0x8640ee81e10406 0x150405988150fa2 0x249423c882306f2 0x14c445f40458ffe) (w 0x9405e8bab0806 0x2460c80371786 0x15044928479008a 0x1d1c05c87f106f2)))))) (q (q (q (q (q (w 0x12f41868764804b 0x278c41440458166 0x38e471829b0856 0x208c236873516dd) (w 0x4bc05b81df01c6 0xd0c1bb87ff0ad6 0x1efc022853f0a82 0x205405c87f1004a)) (q (w 0x218c0a440258166 0xaac188847a808b 0x195441a863a8167 0x38e17c87ce8173) (w 0x11241408b790465 0x86644d87648293 0x7943a542338b06 0x8662c282188537))) (q (q (w 0xc361a283db0ce9 0x100e101893511a5 0x2743a4829b0e51 0x8ce119876088f3) (w 0x12f63b0889b162d 0x24d4270c3a3096d 0x125c1808749117a 0x11c43ad874f03ca)) (q (w 0x27bc2c283710e3e 0x100c39482330ebe 0x153c44d87650e96 0x14763b0843d097a) (w 0x198c35884e10ab5 0x24d40f0812f1606 0x1ca40f284970e92 0x1614119875f08f2)))) (q (q (q (w 0x226c3b2874b0806 0x14743b084bd0a9e 0x13860f2874888f3 0x1d6c3a5872910de) (w 0x1d8444286e708f2 0x1b9c3b0883d0dce 0x14762a0876088f3 0x168429f85ef08d9)) (q (w 0x1d6c0e2831f0c6e 0xe743ab874f154a 0x14741a1837706f2 0x1d8c37387610ebe) (w 0x1472298c4790eaa 0x1d54215874f06f2 0x1b9c298876308f2 0x14fc3b0451d8ec2))) (q (q (w 0x12342b284268ad7 0x1a5c48e88bd049e 0x1d2c4f781e50e92 0xe7414086e70e52) (w 0x1d541ac83010ec6 0x10f43ab856588f2 0x11dc3a7853108d2 0x1d8428e875b0ad6)) (q (w 0x147637387610ade 0x14c62a384d91339 0x15ae3b0856f0dcd 0x18d45528a670eb5) (w 0x1d5c14087a304ce 0x40c17742678e9e 0x2ab43a583f107f2 0xbc1f284c904a2))))) (q (q (q (q (w 0x176430e865316ce 0x1d3436686490c86 0x1d7c19e83010502 0xfbc55c41038502) (w 0x15cc2698a73085a 0xbbe533823f07aa 0x2a943ad81c50816 0xa0413387650206)) (q (w 0x14fc21e83430f46 0x1d5c2a083790e9e 0x1c2414d86888207 0x1ca41c6839f0ac6) (w 0x147423c87550ad6 0xfbe08688d884cf 0x10b628c87090e96 0x195c216829b0e91))) (q (q (w 0xd0c133831f11de 0x14fc236875f0e9e 0x17542a08379038a 0x1ca428e856b0206) (w 0x11e43aa86e70ec2 0x156c0418b288207 0x125c1ce85d7150a 0x102c3ab834509c2)) (q (w 0x1d6c2a1845708e2 0x71637388df06f2 0x11a40ab814f0845 0x234c45e8565091a) (w 0xc0423181bd073a 0x1d3c215875b0eae 0x8cc3af854f038a 0x11e43aa8103097a)))) (q (q (w 0x262a0a7c7610e52 0x11a42f984210c7a 0x175c45e848d0aca 0xc043ad8757029e) (w 0x1d3c231842b06b2 0x11e43aa839d038a 0x8cc3af8729037a 0x1d8408184bd0a9e)) (q (w 0x1d8408182190e96 0x152426a8a408207 0x7161b485fa829f 0x1d2a10cc4690841) (w 0x40e394810303e2 0x119c36d0a25 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,37782510914148618087931929),(1,8523522113),(2,14942159955973048942596),(5,1121466134257213464),(8,111225344864159682825560109),(9,59157542131308132142980326755477463046),(11,16644472897),(14,8523808833),(15,974901),(18,9372067485267738476609),(20,8449599696438547390597),(21,13208400238713586335751),(23,812120101421584147896101838865),(25,9740205143287027277828),(29,119697676230340994650308653),(32,4685981958111746170921),(34,9371671155856146088038),(36,114852565035850290759573533),(39,9335174018562138513526),(44,517288352037121499516650903475233340751960),(45,462817419882166361325127264967015151149076),(46,77380144776890474221011040),(47,1751925545827958790),(48,9445732883617782431840),(50,1031441424267378837),(51,1433752),(52,11678294119),(53,15705219276),(54,11678236816),(57,136901345615936),(58,13577312604388730216457),(60,12986944728738600517649),(61,14295670957),(64,102761941677043806399275021),(68,12544200349672429494291),(77,990909029500002437),(79,16711024704),(82,1144053410284380224),(83,140751716917332),(84,139104060407989),(86,1135025867647852597),(88,1153060607526084704),(89,41210794235335990224102332026401382496),(92,13023838213037258874909),(95,5704785945),(96,12544330956260780974100),(100,119857371897885),(102,1067479020399337536),(103,4648863258642112184326),(105,9298190421031528144920),(106,7969736621752241520773),(107,9297704002035135094812),(111,62871706564247692854304901),(112,103915996053532),(113,126944922307526112217727024),(115,8117288054694446530700),(118,7748752016770491319457928920629279),(119,1157564200911765568),(121,11879686298),(123,1319064),(124,1269912),(125,122610177499233),(128,136353669611585),(129,11543707692),(130,140754200436838),(132,117110135586844),(133,106389051217823866460577821),(135,31133492715769044853112836),(137,479133691420904558970605357691512679497734),(138,1153054009986555988),(140,95668317397088),(142,88521223381088),(143,88520954880096),(144,725166411895406689),(146,12544200349122673844244),(147,8458502649026310660261236955185187),(152,13134568226422339739683),(153,2211032737889233837254991509766148),(154,76776087825973597352337449),(157,107599010140682712871411717),(159,16980025497),(163,2535568626940742411780187117355028),(164,34155954829757059216998408),(167,309519165960727844261875646512),(170,11745386598),(171,1335398),(172,1433702),(173,11678269543),(174,102763306898245296610058260),(180,9298212976966775767068),(182,9445872501803569422468),(185,118761551405213),(189,12544240884268300673101),(193,116553870123049),(194,14610114067294798987270),(195,279804977834492407918379835421),(197,103915995889692),(200,1144051209113862297),(201,1032479775680835256241600561188),(206,7969898751339095335045),(208,131957435752551),(211,77379369995616730553131104),(212,111225344864159682825412653),(214,2292174755704602402217194485432326),(215,83570870509592),(217,742796666782169733297973993489),(219,129757741613229),(221,140754468831413),(224,4103816276642727498769136426713362124610478121),(225,158471136067117589551607054342),(226,140204444393568),(228,1481749154497224774),(229,9335047913925287346220),(230,34155881083305464107999273),(233,37782916796574631043964965),(236,314474553374925539114781876260),(241,1153060608667197536),(244,1085495068914786505),(247,16644472857),(252,103065538362170447883739204),(265,309519165813086324480293576745),(266,138542559174685),(268,1121526064956866662),(275,126035128849273409461657641),(278,1139539363216335005),(280,309521886228262385869476298788),(281,136903493492838),(283,1783483732595408962),(284,8892384613399527071949),(285,128657156309056),(286,4612095894377694986260),(287,12618036868861838139465),(288,534852968530387177594783252633),(289,14020088513050473627693),(293,15369412765),(294,30529029805961730265759748),(303,262470492258837264976979705860),(304,11953940561512800755716),(305,11953940565911115702276),(306,1765436344710070278),(310,314474552747727231760134938660),(312,1053968221517553861),(314,69218567076679453313663109),(316,8707908163812768448712),(318,12396865092260781981768),(321,103915996545064),(322,1638599),(323,13423403111),(324,1630311),(326,116553870221365),(327,141304224686133),(328,141304224751669),(330,116556755902517),(331,13872496543862660702281),(335,2292179711696442697310855957446664),(346,1841997538375368710),(347,1837526928123854914),(348,1769972933713297474),(349,1824016129241743426),(350,110512596787337),(353,14020088508101597700156),(354,85840005499987885866328084),(356,15705260236),(359,467996043355334220206806892569),(362,7221280614359363798183568682098724),(363,13134550210374026240036),(365,128452353245149422426816524),(366,574473094970082794893888233608),(369,8523358249),(372,1751958535203815490),(373,7971868421699069449160649796501540),(374,188180789725234124029280960516),(375,191585236606466609853857337138546286064253186936979524),(376,309521886523486867637536563285),(377,1026932878649893029),(378,106389641527147773028442129),(379,812122821726079750340384202820),(381,70730610047152245267865753),(385,106389051208817216156344337),(388,12396644407632368042000),(389,12396716465226405969936),(390,1022608594833284245517178167381),(391,59152755433118627688743013153593409540),(392,132505178546272),(393,122610378850401),(395,1080978823225868385),(400,12618036870511575359561),(402,103366240075816),(403,12544240884268098887685),(405,9445854494003203088487),(406,1062975420973621412),(408,8458014897930269614547881758629894),(409,9335174023512827011136),(411,9298212967625222496380),(415,12618036868861905264713),(416,109958746939495),(421,129359674893746038485884964),(427,140754200207456),(431,14020088501504192249901),(433,13872496543862660800585),(434,7464563110583809123090600611545136),(435,119311307448416),(436,136903762026592),(437,119311307055200),(441,136903761928288),(442,119310501748832),(443,136903761535072),(445,1117012018828214369),(446,977397680794959969),(447,15237560095721850101786),(448,7707939643711396439782756104962108),(450,279804977465557526442846486548),(455,31133566493744192247373844),(457,106389051204313617468227613),(460,1711436583984922653),(470,121510733455456),(471,139103053766752),(472,121510732996704),(473,262470491963644302907209203716),(476,121510330736736),(477,1153060609002922204),(478,121510330343520),(479,139103053652064),(480,121509793472608),(481,139103053258848),(485,9335119975907707912220),(486,9298154428528259072097),(487,1135028616360591457),(488,9298154428527721807969),(489,1121480427438940263),(492,63477776521382655778766344296101273688),(498,108203214796074094030086185),(499,140202699612256),(501,122610177523809),(502,1157564759124344929),(503,871543943390394555002683662365),(505,277330608654923735874344075280),(507,9482775008691491135599),(510,141302077005920),(511,141302076940384),(512,141302076547168),(513,9298118374438512107581),(514,8191345279406278180960),(515,1157563659344281697),(516,9445723876418527690848),(518,1135006066506440744),(520,42706601713196734665586507858343108653),(521,1153058409174081632),(524,125732454690528033398923312),(527,14966669468),(532,1044961021390069893),(533,4612194980717128228937),(536,125906229338245),(538,16040927334),(539,15637995622),(540,16040648806),(541,130857454583910),(545,131948912058421),(547,1693419987928932440),(550,1463728159052103746),(563,31133566489239492302905385),(564,136904835899494),(565,128108474212454),(566,136905372803174),(567,132506789159014),(568,136904835670118),(570,72846230213455200470048904),(573,1117024664621449319),(574,1080992018976014439),(575,1117024664621219943),(577,128452869835063674763231274),(578,76775645027645354099114086),(579,8855504633850288898220),(580,140204713058461),(583,13134590746069945851940),(585,36574175471429483755839529),(588,9187437899548948561984),(592,1603340847951945795),(594,500956458844291995273170048441107347800110),(595,14020088492707092594733),(596,304565894498710824090293936196),(597,77682855977694953697222729),(598,1139527266105262232),(599,1153058409979388057),(601,1117009262330716247),(603,103907338846236),(604,136904567333065),(605,139104396091610),(607,1351812),(608,14020088508101597437981),(609,1153060608197107869),(610,8053981248),(611,245448422574920625371612360378276047588127240658165766),(612,108203214796076295335501894),(613,1135039063399366701),(614,1080994217999425708),(615,13134568225872583958569),(616,4686035998007800537148),(619,128658230124741),(623,57731139051584),(625,13503584176538450182190),(626,132507192090726),(628,140203907735654),(630,140203773485158),(631,140754603040943),(632,140203772993638),(633,14020097521898996146236),(634,140204713124021),(635,1080980470344876081),(636,1144046262787883111),(638,76170443923776332519415861),(642,279804977834492407918379835437),(643,13577880060690826919984),(646,131945757810733),(649,136903694819430),(650,140754200207561),(652,139100368904345),(653,1693419987123494985),(655,139103926198368),(657,20771479613851007510316186828466847764),(659,36876591371248733115695154),(664,4259943249667486667925541629367916160843325446),(667,116556756058177),(669,111225787599528249327460393),(670,116556755902488),(674,1711436585126076507),(677,10940039312),(678,12544240881519320178708),(681,1148557009375559900),(683,89070979195029),(684,2535603288354815978322932368113709),(692,15704875053),(694,36574359943374919990698057),(695,140754199715936),(696,14093884496544902397999),(704,141304359002208),(706,141304358969440),(707,141304358903904),(708,99511439786012),(709,141304224751712),(710,141304224686176),(711,136903761911904),(712,9482770506747171700833),(714,1148557009912373350),(715,75263307021876616808693862),(716,14351864145614343290884),(717,1062977070777671812),(718,14499438098204019703812),(719,14647012050793696116740),(720,3383655),(721,14228119617),(722,15089733908562725355524),(723,130857454600294),(724,309521886523486862689130184764),(725,2535600817613114921330769142325289),(726,1044961021121560709),(727,628948804444712786571788755046),(728,3547421),(729,95668317429913),(731,3252489),(732,815235101075144728),(733,1044961022262485156),(734,309519165813086324480763338793),(735,3350797),(736,8744788135111843749940),(737,77380144776890473952575584),(738,846776246015983644),(739,12617949337),(740,125907571876002),(741,116556756066369),(742,314474553079800153585719148592),(743,3350811),(744,977365239832690760),(745,1121522214451314790),(746,140754200338534),(747,815220256393371672),(748,3481929),(750,3449129),(751,3547433),(752,314474553079782138634568048681),(753,1153058409174204518),(755,3350827),(756,2535558722512516134796365530431500),(757,109959283810407),(758,3547437),(760,1031441426414936227),(763,3547445),(764,113646849008260079369855063),(766,139100367978536),(767,16040427691),(768,1121526064956604518),(770,42540427780243922374790714694505504809),(771,1117002665797935145),(772,3800484196079154946121),(774,3547457),(775,3006801),(777,3252549),(778,14093884496544566927422),(781,3449161),(783,3514697),(784,309520676712101926535529283644),(785,140204443902048),(786,140204713123951),(787,3481969),(788,279807698175922038052412039204),(789,3514711),(790,981896880564035648),(796,1878051628054650948),(797,12544222867120810532893),(799,37782916774056632907235388),(801,3383639),(803,1153061703883440282),(805,1080989263283986472),(806,8560320691077555454084),(807,10268835942),(813,3514721),(814,111225344823623436009480237),(816,126035128867289459990167588),(817,3449189),(818,3121509),(824,13134590743870720811049),(827,10957874945921974403120),(828,111225344855152482161369129),(830,1711437685778513980),(837,17181958239),(841,15201121472786062835744),(842,99136086609449551411879961),(846,10201538625),(847,1121515061988032576),(851,103367511445553036632170566),(852,812122821726034709945124069384),(854,66526426865728),(855,107598567364772951415431209),(860,3383679),(861,131403183644837),(862,139100904849436),(863,14966554779),(864,12080128025),(865,136351589531692),(876,1148550411500175462),(879,1736892),(892,139646030323752),(894,140204713058406),(906,14295670941),(911,136904567357542),(927,140754603090022),(942,1400935),(951,107598567396306946577735716),(956,1121524407165583400),(964,1148550409621127270),(969,1081446),(979,1736874),(982,628948804444712786571789123686),(993,140204713123992),(995,1827028),(996,309521886228262389718773833801),(1000,136902687793254),(1002,140754468642973),(1004,138548934582325),(1006,98966247579700),(1008,106389641527147773028466705),(1010,139104932921397),(1012,1153058408301666406),(1019,1085496718383431782),(1022,139646432976921),(1025,140204444622950),(1030,10872881255),(1035,32644797613786118599909449),(1036,1153058407294640230),(1037,1044961022195703989),(1038,1925332),(1045,6936691930377474965644),(1047,309521886523486864888958820437),(1048,1878082964404502613),(1050,3416405),(1051,9187509992333331832934),(1053,2535558722512220932846341113282568),(1054,140754200207513),(1055,3416445),(1058,3514709),(1059,1085495068914524333),(1060,103366241132697),(1063,140204444623049),(1066,38387896273766103391068230),(1067,1139540462392541341),(1069,15369412773),(1070,1535792350025670726),(1071,3449209),(1072,9482775008696860360862),(1074,16980025492),(1075,139102516584601),(1076,1245305),(1077,16711876713),(1078,15369412756),(1079,125908377051289),(1080,106389051217824416216391709),(1081,9335083946572275876028),(1084,125355868815397),(1085,3121521),(1086,1062975420436349077),(1087,940942028866989159237881798692),(1088,37782916796574630708518941),(1090,136904768659609),(1092,138550008324149),(1095,9482743415871583944800),(1097,500914421643819640010762882085025894088710),(1098,1153058409979510985),(1099,1351829),(1100,1540277),(1104,977391630326628438),(1105,9482581286284998475860),(1106,977391630326628436),(1107,1697907642959831108),(1108,136904567357641),(1109,34155881083312061513179161),(1111,846776247359053957),(1112,3416421),(1115,1044961021927170212),(1117,13134626772667739963428),(1118,309519165960714326864380264496),(1121,1873563973359304792),(1124,1148557009912242329),(1125,140754467790941),(1127,1144030863786180673),(1129,1135006073687121981),(1131,990887036314656916),(1135,136904567234713),(1136,107599010176718108034105380),(1138,111225861386506744800010320),(1139,1121526064957006025),(1140,12617900205),(1141,11611119760),(1142,1711436584052031539),(1143,3449173),(1144,954862637073203228),(1145,1715922041267847188),(1147,1711437685778645052),(1149,107599010140683813456879657),(1150,10201587777),(1155,140754603090155),(1157,15369347237),(1158,14295580828),(1159,940942028867007175288410308644),(1160,1157564209166270528),(1163,1153058409174204617),(1164,12544240882069075992596),(1165,107598567378292548068286500),(1166,257519336712220040576608288836),(1168,102762421346442267177951261),(1169,107598567396306945705582628),(1170,136904768561305),(1171,13134568225872584286281),(1172,106389641527147773028802592),(1174,103915995856924),(1175,140754200109209),(1177,1540199),(1178,117110606307481),(1179,14020088513050473963580),(1182,1878051628054650900),(1187,1157562001888378944),(1188,16644472952),(1190,106390158108042179981795401),(1191,309521886228262389717431394345),(1194,1153060609002799309),(1197,279805582186735269287180181572),(1199,13872496541113680330839),(1200,1693419987324903511),(1201,14093884498194169839678),(1203,131403183644834),(1205,111225344855152483302449200),(1206,1080989263283986477),(1207,931038508405172700696701239332),(1208,8120696885),(1209,10201538613),(1211,309519166034501308108228821040),(1212,13577880060690558484528),(1216,140754603057387),(1217,15772123309),(1218,15772000413),(1222,12617883811),(1223,11611119748),(1225,55529632604197),(1227,13909331477518141128740),(1228,17114710111),(1229,1117024664284954729),(1232,13577744952702140219440),(1236,13134568225872584024105),(1243,9334903780594262900764),(1252,128657491853376),(1256,12544222869320035377172),(1257,14093884496544566927454),(1261,128657491853352),(1268,1139514621720789020),(1269,106389051217826065685323808),(1271,94565583691817),(1272,1860053172866441301),(1273,1139541012483276864),(1275,1860051523196346438),(1281,14020088513050473832525),(1288,13134563722822712401961),(1290,12148121765),(1293,12544457075192960319573),(1301,309521886228275893918706802729),(1302,4612095894377695051836),(1303,107599010100150317097525289),(1305,14056927951404959334480),(1310,7261736540480787026938862326505542),(1316,12618104427804118147145),(1322,2892105),(1323,140204713124056),(1330,38387453524891685003911241),(1332,111225344864159682825420845),(1333,111225344864155832655814697),(1334,1153058409174081689),(1336,2393604140929073032062179803185200),(1338,12080586817),(1341,136347495440409),(1342,106389641527148872540430368),(1343,117110136406169),(1345,29319956398876567586078726),(1350,12617949347),(1351,812122821726039217393512292360),(1352,279805582334304714428468559919),(1355,29319919527920164816551956),(1357,905319193217540233),(1358,136904768659657),(1359,1711436585461702716),(1360,13577312601638340780073),(1361,38387564200845929960104009),(1362,140754200436965),(1363,1711436585126092892),(1366,2150175607069896720337866078683142),(1367,292183169190877665041144479814),(1368,140204444623080),(1377,136349642924073),(1381,1711436585058664493),(1383,11953940565911115702281),(1384,107598382910851808959569961),(1388,972864940955304072),(1390,125906699329699),(1392,13221798050),(1393,29319919527920164816945220),(1394,309521885637935051961773850653),(1396,13422362677),(1397,66526963769408),(1398,1026937276964839561),(1399,83567179112489),(1400,10200981545),(1401,1245237),(1404,15705014444),(1405,1153060608667246805),(1410,13134644792563942072356),(1412,140204713124072),(1413,954846693886558237),(1416,1157562001888510016),(1421,12147990681),(1422,5756068766866727477272),(1424,1148539962314285218),(1427,13134644787066249257001),(1434,9482747966750614061140),(1438,12147916837),(1440,1392792),(1441,309519165960682791220285775897),(1447,1736859),(1448,4685981958111478079561),(1449,13134590743870720876589),(1453,1153060608600219836),(1455,117108861280405),(1457,140754468700341),(1458,2778969922793991792745972505280560),(1462,1482909),(1466,1117021365079736440),(1467,1157562000948854848),(1468,1860043276859138118),(1470,7986798656),(1476,14698381469),(1477,309521885785355860172880551948),(1478,34155881083312061513310249),(1479,1711436585864364092),(1480,140754468577468),(1482,136903761911961),(1483,107599010140684363212816420),(1484,1080989268317118505),(1487,1062977070777671843),(1490,99516875636776),(1491,11611168925),(1492,1080962870977921073),(1493,9187451440589568508040),(1497,12080586793),(1500,89464606297067124970258440),(1501,1117018066141388884),(1504,136904768659655),(1505,99516809420933),(1506,9150670558377631498360),(1507,1062975419295572101),(1508,1062975420436422789),(1509,1148557009375502556),(1510,1080973869852729385),(1511,117110136389781),(1512,8121147456),(1513,1139543212782600410),(1514,1026930674324283433),(1515,16979828890),(1526,116561655111769),(1527,1044961018638409861),(1528,49186790657690541945617042262533996548),(1533,8634071639123788275764),(1546,314474553079768619591026679837),(1548,99516675203221),(1552,12147916861),(1556,188024407916551),(1566,13872496543862459400233),(1567,125908645486745),(1568,1474681),(1575,8006589573652508475420),(1584,116556353404993)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2481618 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x31409583eb1641 0x7ea062c1fd03f6 0x40a095c5750d76 0x40e3a5872903e6) (w 0x220fec5870e7d 0xdc54d826782a6 0x108e07e83ea8537 0x22216c2031265)) (q (w 0x19c03444798032 0x1a6274857a80cf 0xcd225ec4ed0af5 0x4443f044e1813a) (w 0x3ee1c480fa8223 0x1c021c4c3c910e5 0x73c0f783c992e6 0x1476238853e83df))) (q (q (w 0x2be2243c48710ad 0x1c543c545658582 0x1e2c2b284868ad7 0x15ac3b3828f0712) (w 0x1e2c3ea85650f16 0xe5c18f428f844a 0xe5e0cd842e8713 0x98a243c5b90dd1)) (q (w 0x1c5a131c249089a 0x48c2d2444d86ae 0x160c44a4123856e 0x15ae2df82b68acb) (w 0x1dac5d580ab0535 0xe8c11384b68537 0x125c28588bd0d0a 0xfdc4bb44b78406)))) (q (q (q (w 0x12dc17c829b049e 0x24cc3ae80ab0402 0x15943bd844b1752 0x1dfc2c2876b0e56) (w 0x1e0420585410afa 0xa6e29a8767003a 0x1cac14d81f10dd1 0x22a43bb429b8ece)) (q (w 0x1dac289876b0536 0x1d9c00e84aa8537 0xfde3bf85350afa 0x12ae3b3801d0f01) (w 0x1f2225bc5350b06 0xd1c12a831f03f2 0x14d431184aa83f3 0x16e601a87928b4b))) (q (q (w 0x12dc2d2854f07d9 0x16fe14d854107ee 0xcd405e824f16c9 0xfc41fc838d01fe) (w 0x12f45fd40ff8602 0x46c47544bd866a 0xa7c081802d017a 0xf5425e824f039a)) (q (w 0x2204385809701fe 0x1dcc346834d0cb6 0x1cac23e8ba912d6 0xc043b885bf0ece) (w 0x1dec24b85a50856 0x150c1fb84b7087a 0x1ddc14d828b0a82 0xbba0e6c37701ff))))) (q (q (q (q (w 0x117420582810a66 0x1dc43b9880304aa 0xd0c1bc83710ed6 0x73620a80ff039a) (w 0x160c0e68aa50eed 0x7363b3872b0fba 0x10ea14fc6c10ecd 0xa043b942ef88d2)) (q (w 0x12de24b896a87ef 0x190c2d08a3d047d 0x2aba25ec5330502 0xbc13245a58d16) (w 0x16922dfc2b907ca 0x1dec18082810a66 0x16963bf839d06b2 0xc0432986830381))) (q (q (w 0x7342d287728383 0x169441e87708b4b 0xa6a2d2c29f0dd2 0x25aa14dc76b06f2) (w 0x70634181c11196 0x14cc3958ba913ee 0xddc3b985a50502 0xa6c22487670686)) (q (w 0x7343bd829f0dd2 0x178c07f45a58a82 0xe7c4db85628bc7 0x134c53545ef871a) (w 0x18f41ea86270ae6 0xc042f7831f15c6 0x1dfc3958b8d0206 0x17543bb842b04aa)))) (q (q (q (w 0xd0c1b883770ee2 0x7343bd85a50bc6 0xa7c374829b0ece 0x9fc1fb82ee8b4b) (w 0x118c535829909a6 0x176421587770602 0xe7418f863d0c4e 0x1ba414d857d0efe)) (q (w 0x1d9c0e6877b053e 0xfde39585a50b0a 0x10840c4818f03f5 0x10ac3bb84690ba6) (w 0x161414f86e90536 0x15f43bf81cd0ef6 0x13242df418f8b4a 0x1a0c34385a10c36))) (q (q (w 0x295401745bf8892 0x2a8426a8aad0606 0x112418085bf14d6 0xf5c1ee85330502) (w 0x14cc557872b005f 0x1da4367818f0502 0x16141ce83010ece 0x15f43bf81cd0ef6)) (q (w 0xfdc128824f0b4a 0x1dcc14f86e90536 0x22f4231872a831f 0x40c46981b9093e) (w 0x1dfc3b3839d031e 0x16942c283010afa 0x1dec14f86e90536 0x1c7c07f418f839a)))))) (q (q (q (q (q (w 0x1ba40c7877106e2 0x93c0db4303853e 0x186c18c82990b82 0x25ac2ad86870806) (w 0x15f43bf8767093a 0xa6c2d285850602 0xdc407f81cd0ef6 0xa04017829f0dd2)) (q (w 0x1acc32c83f10ee6 0xc043b387690d9e 0x1dec22485a50b0a 0x1ba4395829b039a) (w 0xbc3b941b7853e 0x7343bd87690d9e 0xa6c2d285850ece 0xbe14f86e90e56))) (q (q (w 0x25c19a824f12b5 0xc041c683a30e16 0x12740178aae87ef 0x1dfc0db862712d6) (w 0x16942c283010afa 0x1dc40e6877b0892 0xa7c374829b0502 0x14ec081402f8a66)) (q (w 0xfdc1ee85bf174e 0x112418087690d9e 0xe441d085330502 0xa400483a30e16) (w 0x16142be877f071a 0x1cac0e6877b0b4a 0x63c3b8837101fe 0x1dcc14f86e90536)))) (q (q (q (w 0x2ea401740ff8606 0x63c181877301fe 0x1dca017c767039a 0x1ba414d802f069a) (w 0xbe2d28585053e 0x40a07fc39d0aa1 0xbc255418f978e 0x1e413241b78a6a)) (q (w 0xf642a240798ae2 0x20fc34c86b90722 0x736351865b0d36 0xcea030c11900c1) (w 0x1cc375426587ba 0xc64066832c8537 0x1bdc05f87e2853f 0xcee42381028607))) (q (q (w 0x40a1ecc0bf0df5 0x118c390407b80f6 0x118c37f43f78e22 0x50c08144038dde) (w 0xebc1df8b748287 0xf6c1a88ae4877f 0x150a1a8c547020e 0x743c844ab972a)) (q (w 0x7404f44d5902a 0x77a2a2c8230a67 0x172c5dd455181c2 0xa7456782988b7f) (w 0xa761e285528533 0xf160db8a750ef9 0xaca030c31100c1 0x14022a9c3150072))))) (q (q (q (q (w 0x89a0cac50b032a 0xd3437b45c1842e 0x88e11181028bb3 0x16b20bdc83502f5) (w 0x241a0a6c14d08d6 0xb222d6c51f0b1a 0x16342d683e712aa 0x16b41dd858d0aee)) (q (w 0x12f432f43bb8b1a 0x23f437544bd924e 0x147a2f1c7050b5b 0x1c122f7c56316b6) (w 0x17ce37588fd0f86 0x17ba25ec40b0979 0x17cc1e445ef843e 0x16042f143c98dd2))) (q (q (w 0x158c4c0851e8bc7 0x178c2d687050ac2 0x1baa1e4c3c9043e 0x126c33c451f8d3a) (w 0x17ee0da8a688bc7 0x56a114c2290205 0x15d45a081a3025a 0x15dc1ea833e8c3b)) (q (w 0x147c2f98700867f 0x5b6134816c8a3f 0x19f2134c0a70ee1 0x17ce3cd870d042e) (w 0x1e520b9c1730205 0xe74453463583e6 0x22c441880588c93 0x18d631a874080b3)))) (q (q (q (w 0x151631a8545103d 0x188c37f80bf0f29 0x18d440f85450fd6 0x2fc2e386fe8a8b) (w 0x5f40cb8a828c6b 0x196c08582470366 0x1ad43fc860d0bda 0x25b409b80490d6e)) (q (w 0x20843a086db0a1a 0x203c3ca8721021a 0x86e10d81028093 0x18d405f85d70092) (w 0x1e9a024c7951042 0x1242188009025a 0x15143ca80bf0dfe 0x2fc37f8b1b0fd6))) (q (q (w 0x8ba024c7eb0f2a 0x884081422f82f2 0x52e0a581028443 0x40a0a0c1410205) (w 0x5e40bb405580aa 0x5460bc815082ef 0x40a0b7c16f0205 0x624081405180a2)) (q (w 0x12c625881028313 0x40a0b8c1710205 0x63408141c7838e 0x1360268102831b) (w 0x40a2a2c8eb0205 0x261408145d791d2 0x19464c181028c6b 0x40a32cc17912cd))))))) (q (q (q (q (q (q (w 0x5e44f7462d8c5a 0x19be4c781028cd7 0x40a339c90b0205 0x37c08145f18be2) (w 0x19d64c6810281bf 0x40a214c4290205 0x235c0814679974e 0x130e26181028cfb)) (q (w 0x40a344c1791111 0x16ec081468b942a 0xbee17d81028b77 0x40a2ffc1790bfd) (w 0x5e4323422d845a 0x1a460bc88788c8f 0x40a066c0cd0205 0x194081404f809e))) (q (q (w 0x13de0bc84f680cb 0x40a079c0f30205 0x2f240814697915e 0x1a7642481028d33) (w 0xa3a095c1790255 0x5e4266428f82f2 0x3160bc80c4899b 0x1a72081c29f0205)) (q (w 0xd540a441798452 0x8a65f780088293 0x233a14fc21b1131 0x14d41ab854106ee) (w 0xf661ec87908d77 0x220a0c1410011 0x2c7438146758cea 0x1b3610d81de8d8b)))) (q (q (q (w 0x921ecc3d90fcd 0xc8a012c535003a 0x5c424546cf810e 0x122e1b9856482e3) (w 0x159605f8357014d 0x15bc27d809f0dde 0x15941e446d58b06 0x160c2b784fb013e)) (q (w 0x27c2b287028db7 0x1b6c2c1856f09f6 0x2fc25e86f68acb 0xf6421e81150946) (w 0x2a940828ab106ae 0xa7c2b786d50aca 0x41627d809f0b06 0x414017837715e5))) (q (q (w 0x1eba082c5830a82 0x41208ac6ef017e 0xe7431f41058916 0x1fba245c7030dea) (w 0xb2225ec703017e 0x147a14ecafb053a 0x2bcc01742c9817e 0x241a256c4ad005f)) (q (w 0x2f4c14e45658b06 0x122425685830aca 0xa7624484ad0632 0x1b12017c29f005d) (w 0x7942ad85a516da 0x2c9c25186630d62 0x1c0c37d802f041a 0x13ec04f8aa50dca))))) (q (q (q (q (w 0x160c39f829d020a 0x15dc18c8422805f 0xba14ec1050b06 0xbe27d809f017e) (w 0xbc37a80a70d81 0x13ec04f8583053a 0x15dc1ea8608805f 0x4142c1873f0fc6)) (q (w 0x2a943f3884f0f5e 0xbc2c1883d0b06 0xbc18e87c6805f 0x27a017c5830aee) (w 0x41601784fb004a 0x1ffa14ec4671029 0x20f43f84467805e 0x14d427d809f003a))) (q (q (w 0x7945884489805e 0xa743df44ad89f6 0x12b425784670912 0x4140db429d805e) (w 0x13ec29a8533053a 0x13ec37c809e820b 0x416082802f0a6a 0x27c01281910a85)) (q (w 0xbc27d810508da 0x644208829e820b 0x7429f854311be 0x13ec0828473013e) (w 0x1ff2082c02f0a6a 0x743828535003a 0x27c01781050a6a 0x85c1a8402f89f6)))) (q (q (q (w 0xa7612788ba820b 0x4dc25182170325 0x189c28382ee8327 0x156c45e86b30892) (w 0xd4610681b9093e 0x1c1a208c20d044d 0x22233c70d03ca 0xca4242446d8286)) (q (w 0x7ac37143299782 0x121600e870c88e7 0x10ac62744898a6a 0xbc39085350ade) (w 0x12dc22644ad8a82 0x177445886870d5e 0x6dc14f81b50bb6 0xbc390845708ce))) (q (q (w 0x1b8c01881610e0e 0x14fc2388711095a 0xbc3908457036a 0x119c0db829f026e) (w 0x7c4386444d8e0e 0x1c32257c707095b 0x1612283c717017e 0x83439382270832)) (q (w 0x1f44388870d003a 0x14d422684af0dc6 0x6dc14f849f036a 0xbc390845708ce) (w 0x12b437142278e0e 0x15ec0b1841e8833 0x18a410684d302fa 0x17b402087270e1a)))))) (q (q (q (q (q (w 0x4dc1138b050cd2 0x127c38381b508ae 0x1c8423381b7053e 0xc041a84227805e) (w 0x1c5c3888287073a 0x1c8443788df0e1a 0x119c0db829f005e 0x1c1c20c82270e3a)) (q (w 0x10662428726850f 0xa1e29a82870b0a 0x107e14386bb0e19 0xa1c20f86230c39) (w 0xc43548718883f 0x25ac343861b0602 0xa1c29f84770e22 0x107c22582270e3a))) (q (q (w 0x6dc14f81b5093e 0xbc390870708ce 0xd440418550889b 0x1b8c627839d127a) (w 0x25ac1808685089a 0x11dc1a182890e22 0xa1c20f853f0a82 0xa7c24f81b50a6a)) (q (w 0x89c38e8467036e 0xbc39087070896 0xda42c787ac850f 0x107e017858506e6) (w 0x1c7c234802f0651 0xfdc313896a8653 0x156c3e886b30e22 0x6d405f839d0dc6)))) (q (q (q (w 0xbc390849f0e0e 0x1c34106871f083e 0x89c38e82870baa 0xfde23381b7053e) (w 0x1c7c1fb881b0e2d 0x89c38e828708d2 0x1062113c467036e 0x89c39285350afa)) (q (w 0x122427a8726850f 0x6da1fbc2270e4a 0x1c1c1fb883d08e6 0x1894535444d850e) (w 0xddc19886850e1a 0xfdc0db81eb0dc6 0x1c5c38884890e4e 0x150438e844d08e2))) (q (q (w 0x1c3c36485d50a7e 0x1c94383802f0e42 0x1c62198c287044e 0x6f40e08643067e) (w 0x1c1c198844b050e 0x89c3928a570686 0x706386802f0e42 0xdb4198c5070dc5)) (q (w 0x295c0e0871106f2 0xcc20e0c2270e4a 0x295c0e0835706ee 0x106414382270e4a) (w 0x5040ed41c18a6a 0x1c8c0f987068283 0x27aa0e0c70d0382 0x128c553422787ae))))) (q (q (q (q (w 0xa1e41f88b1145e 0x22198c0990f25 0x19cc03243f78d32 0xd7e106835e80cb) (w 0x16aa1b1c45906c5 0x1d4184441988b6 0x118c4b5407582c2 0x119e58d81c0889b)) (q (w 0xd5a239c7fd0f35 0x9403944858b16 0x7cc41384730e0a 0x1e6a012c7470f36) (w 0x96012878103ca 0x150217bc34d05ed 0xc042de4473928e 0x127c2264489873a))) (q (q (w 0x19bc0e0444d836a 0x10fc24b8522895b 0x13d61de81c0895f 0x702012c0250e8d) (w 0x8461028211051e 0xcd4283c0970381 0xfb2291c38d0746 0x1e2a299c54f005e)) (q (w 0x15460128535003a 0x20f2299c533107a 0x7401787eb16ee 0x13e40b845658a6a) (w 0xc6417d8153019a 0x7401780290012 0xcb20a9c0250a6a 0xeb4066869908da)))) (q (q (q (w 0x153c09a871f02a6 0x14d400e80730ece 0x14d400e872d004a 0x743964153804a) (w 0x3c411a42fb8a6a 0xdfc30189630ae2 0x9342cf838d07c2 0x9640418085066a)) (q (w 0x1e140eb878d04a6 0x4c41198525049e 0x115c47d876f172e 0x17dc33182fb0272) (w 0x1aac35b86b10d72 0x54c3c8849709e6 0x151c2a781c10fb2 0x1d9c00f86d10f06))) (q (q (w 0x9429a801d00e6 0xbec22b8ad0810b 0x125c27986b10cc6 0x14d400e80730ece) (w 0x18040d184f881e3 0x4d4066867302e2 0xa413880090e5a 0xc6412780f109aa)) (q (w 0x25c08e84fd066a 0x1e2c3b38085077a 0xbc299856500e6 0x153c0128535003a) (w 0xa41b8878a8053 0xa60128535003a 0x74057829b036d 0xbec01240858a6a)))))))) (q (q (q (q (q (q (q (w 0x3c631681fa812f 0x13e02782230395 0x154400f87990082 0x14d400e8029012e) (w 0x14d400e8499004a 0x54e2a88029004a 0x740a982330f09 0x54e2a880250a6a)) (q (w 0x743cc833309a9 0x54c0b8c0250a6a 0x54e2a883710052 0x15441b8802902e1) (w 0x253406883f882e3 0x1e340c083db069a 0x1a3c34685ed0cb6 0x84424d85e30382))) (q (q (w 0x117409c828f0cd6 0x14d400e84c50602 0x14d400e804e81a3 0x20f42c580d1003e) (w 0x54c2a88097004a 0x14d400e879902e2 0x940428029004a 0x9400e87988053)) (q (w 0xa442a0404f8a6a 0x9400e80730ece 0x1502042c04f0a6a 0x2142a7802f07da) (w 0x7440878526812f 0x49450185550122 0x2de431b86ab0112 0x14bc2a382811546)))) (q (q (q (w 0x7403987670da2 0x14d400e878d0a6a 0x2682068c0250052 0xf8c54f8405035a) (w 0x215434186ab07aa 0x1cb43c6828116f2 0x1b44039876709fa 0x153c29a801d0f06)) (q (w 0x112401284d90a8e 0x4741ca83a5071a 0xa406883a90382 0x14d400e878481a3) (w 0xd1c3c64153804a 0x14d400e815301a2 0x21404b8029004a 0x2142d784d4810b))) (q (q (w 0xa418e8535005e 0x14d400e80970d3e 0x237c26a4085804a 0x642042c535010a) (w 0x9429a801d00e6 0x740394085810a 0x4740e040978a6a 0x7409a872c81a3)) (q (w 0x9404b81b70a6a 0x9544a7872c826b 0x13f40ce838d0f0a 0x54e3ec811d0cde) (w 0x23ec491851315d1 0x1ac4331872d0272 0x14d400e815309e6 0x151c1bb8097036e))))) (q (q (q (q (w 0xa40428135092e 0x14d400e8799004a 0x15c40894135804a 0x30a407683db0c76) (w 0x7405783430ba2 0x167403c4113803e 0x4c41ed808901da 0x1b4c3d88bed0276)) (q (w 0x10f423887790942 0xc7429a81130a86 0xe7404b81b7003e 0x1aac35c86430856) (w 0x196c358866311de 0xa42a380ff0d6a 0x4d4042804f092e 0xc1c0e14079804a))) (q (q (w 0x239428183df072e 0x23ec01589d30c2a 0x102c21f84d916a6 0x1ae4331862700f2) (w 0x1aac35886b30b42 0x13c2a3849701fe 0x25c0db801f026a 0xa40128535003a)) (q (w 0x14d400e80a5010a 0xbc00e8795004a 0x25c2014c0250a6a 0xae012831d0b96) (w 0x75c2fa88451231 0x2b8401b82b2809f 0x2740f0815702a2 0x14d400b886900f3)))) (q (q (q (w 0x14d420a85bf06ce 0x11643988311087a 0x21622084530e82 0x1d0404281fd0049) (w 0x21a2042c4530882 0x645e140978b72 0x5c4348097007a 0xcc405e403d8a6a)) (q (w 0x1bf43a04097802e 0x80c43f865d0e8a 0x7840ef812f174a 0x20fc313886d0e7a) (w 0xd8c34d86a11162 0x1164022864f023e 0x21b439c873d0a5a 0xf404b87930132))) (q (q (w 0x5c43480ab0e62 0x10dc155403d8a6a 0x1c0f08ae10566 0xdc05e864f00fa) (w 0x14d400b8099007a 0x11e201ec79310d2 0x78400b40458252 0x21a402280b50a6a)) (q (w 0x80c1368282808b 0x7840ef812f174a 0x21b439e840b0882 0x25e01e8535002e) (w 0x296434809b097d 0x1a6c15588b10539 0xd3c090853900fa 0x276a03ec4410a56)))))) (q (q (q (q (q (w 0xeb41dc840109de 0x11405e8119014a 0x29604b802510d2 0x4a416e8ae10165) (w 0x2ac097807d014a 0xa2439c8045017a 0x21a401e886d0e7a 0x86a03ec535002e)) (q (w 0x1f40f040a586be 0x101a03ec535002e 0x15d415582af0a22 0x1cdc32481a3049e) (w 0x16cc3a2834f12c2 0x1f428c811d0e2a 0xa2439c8045017a 0x21a4436873d0882))) (q (q (w 0x25c012803d002e 0x14ac2b6407d8a6a 0xf4436873d0882 0x1ce403e873106a6) (w 0xe3a03ec535002e 0x20d446140978692 0x110404b873100b6 0x70404180450a56)) (q (w 0x264004854b012a 0x27439b83490156 0x14d400b886900fa 0x111a04bc03d0512) (w 0x11d441a87410d36 0x2ce144834900b6 0x2f2a05ac34910b9 0x5740608745071a)))) (q (q (q (w 0x1934140847f016a 0x1cf442d80b30e62 0x20c022852b012e 0x942a580950382) (w 0x2404e87370006 0x2ac01e807d0132 0x1ce429a801710d2 0x15ec3218692807b)) (q (w 0x9413f8439067a 0x43439b8003073e 0xa14296837506de 0xd0c43487390512) (w 0x27c43294045807a 0x1f61cf810d07ea 0x17e404bc86d0e79 0x10f415683150e82))) (q (q (w 0xc7c29c8083049e 0x195c41a885f00b6 0xe7c18e852d0caa 0x2b840f040998072) (w 0x55c1568c1902ae 0x2ce3278039087a 0x784097891b1749 0x1d0439e824d016b)) (q (w 0xb34156846f08d6 0xc7c041808d049e 0x20d4458805b0d9e 0xbe405985390d36) (w 0x1f41eb809907f6 0x21a4365864f0072 0xf41a18535002e 0xe7c086852d008a))))) (q (q (q (q (w 0x1cf405a874080b7 0x15fc2bb407d90da 0x86c4994099804a 0x1f404c874506be) (w 0xf54436810f0e7a 0xfec041808d059a 0x1b3c18f822707ea 0x22c441f865b0182)) (q (w 0x14e434d86a3106a 0x14b401e83430d96 0x5c02d839f021a 0x1cf203ec5350006) (w 0x1f42208099987e 0x5c434837b00b6 0x14d418e8739007a 0x1cf436c874080b7))) (q (q (w 0x1cc422c85eb08be 0x1d1409985fc80fb 0x21c1d383a9061e 0x4c18f8389011a) (w 0x1b2c39782550a9a 0x1a6c41a88b10132 0xdd4398807d0a72 0xd0c00b886900b6)) (q (w 0x1ce42968045007a 0x4e29a8003004a 0x1d12022c3a30149 0x1a6c41f804510ca) (w 0x24d439c852d06c6 0xf41b5836f0e62 0x4c39b8869013a 0x27404b8535002e)))) (q (q (q (w 0x5c43480130e6e 0xff407540138a6a 0x193c062804b0256 0x2e240ab8009064a) (w 0x2ec496893303b6 0x25401e8003004a 0x14d400b80130382 0x5c009858910d2)) (q (w 0xe742ad40038a6a 0xf631389788027 0x1b9421e84ab06a1 0x127c05f850d12d6) (w 0x1cf4180839d053e 0x1d0c01787410856 0x156c35986270e5a 0xa7c3a0849f073a))) (q (q (w 0x1d0c017821f0e8a 0xb9c4ed40458406 0x8041c3803f02ea 0x20c00486bf01b6) (w 0xf3c0f08bc30af6 0x1adc2d880cb021a 0x1d143a0849f0ab6 0x94017829f0406)) (q (w 0x24b43a1872d003a 0x2c1420b812f049e 0x132c17c84d30816 0x11dc28585030e7a) (w 0x1b9449287d1087a 0x1cc439680bf0a1a 0x1acc3318627008a 0x80c1ce855b0d62))))))) (q (q (q (q (q (q (w 0x87c3a2849f063a 0x1d0c14f802f0e82 0x9431186e4808b 0x1cb43a1801d017e) (w 0xc3964045808a 0x2bb2022c0450097 0x16e15482b102da 0x191c16380fd10c1)) (q (w 0x4b42b485ff0af6 0x9414f8b4101f2 0x12c3a1872d003a 0x198c582877880fb) (w 0x4bc45e86b10602 0x24b453f83a30982 0x1d0424f850d0406 0x94311829f005e))) (q (q (w 0x21bc39e8885087a 0x74022873700fa 0xa0c02587430e5a 0x840048a8d008b) (w 0x8602281df03ba 0x1d0203ec0a30381 0x743cb4097805e 0x28e06b872c8133)) (q (w 0x1cf439b842b0e61 0x1e12052c7410e8a 0x2ce10484c50856 0x1cf205ac0a30f2d) (w 0x3063a08745160a 0x1e52029c05304e9 0x19ac3ca40c5889a 0x3143cc40d78362)))) (q (q (q (w 0x6dc3be40c58f0a 0x3e6181878c81db 0x1dc207ec1150f09 0x44e3c580a7052a) (w 0x1cb45d9858d0375 0x2642c681130b96 0x78c1dd8025005e 0x1e2a089c58d0976)) (q (w 0x26429e87670056 0xc641dd8025005e 0x8940e0402b8226 0x944348098822b) (w 0xac057802f0776 0x163408983af16c6 0x163405881128057 0x39e07b80e68163))) (q (q (w 0xbc27d8099111d 0x44e25e879881ef 0x1aa08ec26f031d 0x113c14287f70472) (w 0x1ae21e8bcd17aa 0x1722095c3b50381 0xcf413f82a902ae 0x4d617180248267)) (q (w 0x1e4209dc3b70381 0x1e4a0a9c45b026a 0xd24099416d829a 0x7dc37583750f1a) (w 0xea42f986ab0c86 0xc4419d85290382 0x92c01280b10f32 0x13443c640b18f16))))) (q (q (q (q (w 0x14d42a780b5042e 0x12d42cd41338676 0x9405881330f32 0x2ecc3ca814d0f16) (w 0x119409a843d0f0a 0x2c60a98461089e 0x7a43bd886f0dfd 0x54c05881f703da)) (q (w 0x2c4035843d08c2 0x11441a087b880d7 0x1eec22e88108163 0x2f12099cb99005e) (w 0x1ac099802f0632 0x108427284d682a7 0xbc30381530b4e 0x54e0358133087a))) (q (q (w 0x5c63dd8463103d 0x5c20bac4b10d31 0x4cc0a980b10652 0x118c3c2415380d6) (w 0x10f454e41718f2a 0x4d4035879702a6 0x63e09a879682a7 0x51445b419180d6)) (q (w 0x4d422584c4833b 0x5b40db41bb80d6 0xfc427f80fe82db 0xf6c18686530d56) (w 0xe742a3843d068a 0x1e643f2816c8387 0x6ec012843d0386 0x54c3c5802f0f2a)))) (q (q (q (w 0x1c7a0b6c1350f1a 0x63c0dd816d06e6 0xa143d6416d80d6 0x5b40c8802f0162) (w 0x115c3c840b182a6 0xbc05881350f2a 0x1ae09a806b0f2e 0x156a058c20f0f2d)) (q (w 0x93c04183a911e6 0x10940f087ed091a 0x240a2819d173e 0x20440a680b1087a) (w 0x154a09ac81f08ae 0x22940f0864f15c2 0x10f409a81571832 0x19544cc887082a7))) (q (q (w 0x159c44784b30c72 0xea418e84e909f6 0x1e5c12787fb0e7e 0x1b40cf820082db) (w 0x1a407d83e9031f 0x1ac27d8567111e 0x646035873f00d3 0x223c0cec0ab07d5)) (q (w 0x15ec27d85670e7e 0x5b42a98191033f 0x4d4274843d02a6 0x65c067416d80d6) (w 0x91c0be887101ea 0x57c30685ed0cb6 0x159c2ad86b70d6a 0x33e08683a900d6)))))) (q (q (q (q (q (w 0x33c25184211021 0x10f40d2850f038e 0x33e03787970dba 0x6ac241819b048d) (w 0x17c130840f02ce 0x18cc31786130b3e 0xf741f9830b0a92 0x21c41c982cd011a)) (q (w 0x196c18f83230d9e 0x1acc35a860d11de 0x156c44086b70d62 0x1bc0678517091a) (w 0x13ec36e87a5087a 0x1e5c08683a909d2 0x1a40cf405f80d6 0xa8c150873f00be))) (q (q (w 0x4d427480b10516 0x22841a1815300d6 0x4d43c4816d06ea 0x234130405f80d6) (w 0x30a034c31f0646 0x1c406d80d9010e 0x21c41fd83dd0616 0x190447785b10cae)) (q (w 0xae42e7863100d2 0xec2538613056e 0xe741cc84c11596 0x5f201dc10d042e) (w 0x61424a8165167a 0x184430982e90b32 0x2341ee82cd04c2 0xfec1c980ed0106)))) (q (q (q (w 0xc7c19186cf10e2 0x17b4477865b0c76 0xec35b86b10d6a 0xee10b839d021a) (w 0xe601c811f0179 0xe2034c0eb0381 0x17c099403986ea 0x15a4100405f888a)) (q (w 0x1be0f2873c80d7 0x1f444b6843d1125 0x204407a829f124a 0x1cf40de81f3048e) (w 0x1a14438806f0eee 0x24f411e860b0caa 0xe8c40786d70f42 0x1e4408683d90fce))) (q (q (w 0x21e2c3802480df 0x6dc046c1830e6d 0x2c663087ed053e 0x1eba061c21b0d39) (w 0x1a1437a84b70fa2 0x13dc22b841103e2 0x2c401787eb0fce 0x14dc01282690b0a)) (q (w 0x33e39b8c610fda 0x197422a86610d09 0x33a06cc20d0936 0x9a2046c7ef011a) (w 0x94046857d051a 0x23663087ed0a6e 0x198c3588b6d0701 0xbc3f5849b099e))))) (q (q (q (q (w 0x15f43b8808d0fce 0x2cd410680250b0a 0x1fb429b828d04d2 0x23639b80b118c2) (w 0x113437a88df0f5d 0x1fac046868503e2 0x1dc2067c737005e 0x70439b81e516da)) (q (w 0x1fac067883f0982 0x79413440cf805e 0x1cdc29b80cf166a 0x188c01240b18162) (w 0x36e29b80b1019f 0x36c2ba81a11681 0x2c44518025005e 0x2342ea85350a6e))) (q (q (w 0x14d429b80b11146 0x2c62ba8024811b 0x70206dc08d0201 0x8840e040f5843a) (w 0x47e2bb80248203 0x39a09ac1770401 0x12f45af800900a2 0x81c0e082050cf2)) (q (w 0x19440b440e78412 0x12f4101831d01ce 0x39e1048205040e 0x81c0e082050c69) (w 0x37c170802682a7 0x7ec01a833705be 0x2402885450cfa 0x54c0e086790aae)))) (q (q (q (w 0x824102820301ce 0x7045eb8027840e 0x31c11640df840e 0x704013820501be) (w 0x7041028635040e 0x16040124027840e 0x39e1a6892881bf 0x54e380802f0dfd)) (q (w 0x19ba0afc3e70049 0x92050c1c10142 0x79c28f4165838a 0x2c012857d107a) (w 0xfba0b3c1e70a6a 0x29c205cc39f0172 0xf5c087857309a6 0x2abc048825107aa))) (q (q (w 0x7c0928089063e 0xcfa048c2810602 0x12344b586830c86 0x942be838d0abe) (w 0x4960f385350016 0xf5431e803d0ae5 0x14340928aaf0122 0xa0405c81c10986)) (q (w 0x10f41a187390602 0x295c31187410d96 0x16540f28ae91612 0x15f4017801f14da) (w 0x79c29a800b004a 0x79c28f8167011a 0x9bc0a58424807b 0x33a046c00908ee))))))))) (q (q (q (q (q (q (q (q (w 0x2bcc0f385350016 0x2e601784428123 0x31c01a80530799 0x20ac07280eb00da) (w 0x16cc0a580510126 0x88433c85d70012 0x1441b8817280a3 0xc0424f87bc80a3)) (q (w 0x1d12029c5090a06 0x10bc29081e50486 0x1a0c34285a1107e 0x31c43084d300a6) (w 0x1c7c1e9875d0402 0x237c013801f0a82 0x24402881b90156 0x2c012803d15e6))) (q (q (w 0x9e05c81e70a6a 0xdc440e8b4f00d5 0x2bcc0488051004e 0x3cc03f4027807a) (w 0x10a405d8317169e 0x56c234871f110a 0xbc0318035009a 0x15ea01ac00711be)) (q (w 0x1d740d182010d7e 0x136055864f00da 0x8bc177865903f5 0xa14003803502b6) (w 0xd6026806311be 0x24096890d0f4d 0x2c01281cf006a 0xf457981e70a6a)))) (q (q (q (w 0x1382005c091004e 0x36c3c5402786d6 0xe0f98002806b 0xa201ecbd50265) (w 0x188c014404d9192 0xa62ca802880a3 0x16ea029c347102d 0xdd4030406b8286)) (q (w 0x1fe22b85fa80c3 0x12da048c4570bc5 0x116c04240b988aa 0x2ee124825e810b) (w 0x1782000c0bf0001 0xbc19540cf8896 0x3ae248814e81cb 0x162079c43f0c51))) (q (q (w 0x15f40124059907e 0x4b62bf8024824b 0x92099c4e90049 0x13ac012414389ce) (w 0x53e27880248297 0x920adc4ed0049 0x15e401241678b0a 0x962bd802482d3)) (q (w 0xfb20b6c5670b25 0x159c2c841738ace 0x37606e81c082ef 0x702063c0c70381) (w 0x1540e04183878e 0x25604a81c080ab 0x7020c2c22b0381 0x24c0e0411b8236))))) (q (q (q (q (w 0x45e08b81c08127 0x7020c8c3b10381 0xf0c0e041978782 0x3a607481c08337) (w 0x4820cfc0cb07a1 0x126c02940cb8196 0xc0433b816080a7 0xbc06b84df013e)) (q (w 0x4863c286eb0062 0x20340038b0b01c1 0x3b42ea81dd03c2 0x14d447b894703d6) (w 0x29220d0c31d015e 0x1e141b0878d16fa 0x104c14d86ab0c86 0x251c067872c8347))) (q (q (w 0x33e14f809f0346 0x1e6424f842d0b99 0x1e320d1c7850892 0x15040d1858b14ca) (w 0x27c26c87850892 0x1cb414f802f01ae 0x1cc18e837c8347 0x1e642c585ee834b)) (q (w 0x1a0c3c88503093e 0xd840a48b7904aa 0x35c04f84d90892 0xa6c018829f005e) (w 0x1c58541498502 0x1e42d81e1101a 0x1e140d281490f19 0x1e320a4c1a30e5a)))) (q (q (q (w 0xa7c04f879100a6 0x4ec4e440538f0a 0x27a42b18b9116b6 0x80c06781a08277) (w 0x127c4068add028a 0xa7c039809f0f32 0x4ea067c0530536 0xc744a380cf000e)) (q (w 0x1e029814900e6 0x150434389110189 0x27c01786950c36 0x1e14140829b053e) (w 0x1cc3c6837d0e5a 0x1cb2029c149063a 0x11ca003c053000e 0x1e42029c00706e6))) (q (q (w 0xa7c04f80411152 0x1cb4029800706e6 0x1cc03381dc800f 0x19e10f879880a7) (w 0x14c101878d09a2 0xd7454b4073800e 0x22c0038107073e 0xf5408f40cf8536)) (q (w 0x1cc4888185019e 0x1cc167879880e7 0x14c101829b000e 0x251c60a8798800f) (w 0x27c1b088ab043e 0x19a029c8990536 0xa6c44c82030002 0x41b985128003)))))) (q (q (q (q (q (w 0x1e4400380530f0a 0x2262029c89901c2 0x14c28e406781c2 0xe143c64053800e) (w 0x19c04580530f0a 0xa7c04f87910d22 0x107c38f40538536 0x402980070baa)) (q (w 0x1b2000c89901ea 0x7ac39640078236 0x1baa029c0010ece 0x2f2033c05300a2) (w 0x90201bc0370126 0xa9c15280ab04ce 0x2062039c0bd0512 0x14c375802f02e6))) (q (q (w 0x1a9a045c0670a9e 0x6543c681bf155a 0x123c17c827f0a16 0x198c3138597055e) (w 0x1ac4359824f04b6 0x1e0c36880ff129e 0x1bac1bc8457003e 0xd2c315849700a6)) (q (w 0x1d9c09c8067073a 0x11c404f872d0002 0x1a041ee82b48127 0x138c0df83450672) (w 0x140428581950f1a 0x165c15782f904fe 0xde422b801f0da2 0xd2c31580530dd6)))) (q (q (q (w 0x22c2388067073a 0x1dbc33186870a92 0x4e424b80930a42 0x27c39680010ece) (w 0xc7c1a2878c8117 0x33e17b878c8127 0xd643cc82910c09 0x14d43c280b304aa)) (q (w 0x43b3809f08ae 0x2ce10180670e5a 0xaf2070c2910fd1 0x80c127808b0bae) (w 0xde407087990d12 0x1d9c05980530dd6 0xd2c42280930002 0x27c0708799073a))) (q (q (w 0x1cb400087670272 0x14c375837900ce 0x11f2045c42d0166 0xa442a087e506f2) (w 0x10540008767005e 0x23ea049c0530dd6 0x1e6424b80130cca 0x43b3809f0126)) (q (w 0x24e04580670e5a 0x27c21587d10f09 0x24c03380530dd6 0x13c04786bc8167) (w 0x106c24685250ac2 0x4e422b86af1246 0x454302404f84aa 0x13c33388451242))))) (q (q (q (q (w 0x20643c2825506b2 0x24c05987990522 0x14c37580670116 0x43b3809f08ae) (w 0x2b84300404f8e5a 0x4a029c1570432 0x134c029848d1466 0x1e140b8843b0602)) (q (w 0x27c57988df172a 0x1c7c20f87990e5a 0x43b387e50baa 0xbc027879108d2) (w 0x1ac08e800880a7 0x5bc046408b819a 0x11a404580c703fe 0x5bc11480e88117))) (q (q (w 0x7fc1c18189031a 0x23615f80c704f2 0x1ac2dd8ae10431 0xc74045808d019a) (w 0x14c10a86890406 0x11a400087670fca 0x2bca029c04f0f22 0x237c577406b91be)) (q (w 0x13c3c880010ece 0x144579404f8e5a 0x1b7a046c7670117 0xf94263408f8406) (w 0x112c33686190992 0x179c09340938502 0x6b415b83b31522 0x2a7c47681d5021e)))) (q (q (q (w 0x20d441f893d0112 0x247412882570126 0x2abc1ee83d7011e 0xc04109878d0502) (w 0x1b44033839d06b2 0x1d9c00f831d0f06 0x1cb4029844b0002 0x1e640278785013e)) (q (w 0x18ec08a893280cf 0x9440494089906a 0x191430c823f05ee 0x1e0c368878d0112) (w 0x19c3968767003e 0xd6404f80530002 0x1d9c045804f0f0a 0xffc48b40018002))) (q (q (w 0xdb445b8897066a 0x401a847704d6 0x13c14482a8809f 0x401a826b06da) (w 0xb940cf404f88ee 0x22dc44b83350706 0x9ac23b804f11ce 0x401a836d0666)) (q (w 0x19e0268af280a7 0xd2044c04d0069 0x23e000806780ce 0x24e00083190069) (w 0x244400085150069 0x23e04787668167 0xc8426983d502d1 0x185c32185a10866))))))) (q (q (q (q (q (q (w 0x17541408b7d0d52 0x27c18086eb0062 0x126c09040c78f1a 0x121406387910d22) (w 0x1e140b8808f053e 0x2444396804d0166 0x401a809f005e 0x29f40838184809b)) (q (w 0x244346865b1132 0x27c242830107b6 0xa7c0268001006a 0x1cb2059c29b06aa) (w 0xa7c026809f0082 0xd43c282330f22 0x2cc3c840c78002 0x2ce396878d018e))) (q (q (w 0x1e143c68b51106d 0x2cc199836d06d2 0x1340008035013e 0x1a54396404d811e) (w 0x1bac1a18b790c2e 0xa0404f836906e2 0xd43c6836d0f0a 0x5c4396408f8002)) (q (w 0x401a836d005e 0x20dc0f587668167 0x401a83710dd6 0x2bba047c72d011e) (w 0x31e000803506e2 0x31434285c10211 0x14d406380ed053e 0xd41b4836d005e)))) (q (q (q (w 0x23c3c880b30002 0x422047c04d0f32 0x23c39640b38982 0xc4101883a811f) (w 0x1e143c886911132 0x401a82330e3e 0x1343cc829b011e 0x31e14f802f01ae)) (q (w 0x38600082330069 0x3a61c6819309e9 0x31e047886b018d 0x3fe00084b90069) (w 0x2d0c2a085cd128d 0x127c14d808f042e 0xbc06b804d0f32 0x1e1404f844b053e))) (q (q (w 0x1f44364107818e 0x3fc0008035020e 0x1504059894681ff 0x2c9c02086630d62) (w 0x27c06380ff0f22 0x1343cc8001006a 0x2ce396829f011e 0x23c017847d0a85)) (q (w 0x26c03940c7882a 0xe8c579808301ba 0x156c2578201071a 0x24cc4a382030eba) (w 0x401a85430a82 0x1ac409c80c7011e 0x1d9c39689a90cc6 0x1343cc84970166))))) (q (q (q (q (w 0x1ae43438531013e 0x1cb44d4865f0cc6 0x2cc3b3801f0da2 0x1343cc8497087e) (w 0x19cc0814073813e 0xc601886a88137 0x31e28384f50669 0x19600080650069)) (q (w 0x84c032809b0669 0x401a872d0896 0x1e440598767011e 0x1343cc809f00e6) (w 0x19616682d3049e 0x1e4404980cd10f9 0x401a889700e6 0x26e06482008127))) (q (q (w 0x1d9a06ec04f0f09 0x16f207fc0b315e6 0x141c02883a305fe 0x1a24396844b01fe) (w 0x401a809f0126 0x2cc3b3804d0f32 0xbf417f80dc8127 0x3760398791013e)) (q (w 0x1e6404f844b0b79 0x2bba081c0dd009a 0x1cb408183a100a2 0x1343cc80b30ece) (w 0xcd413b84ac8207 0x401a838d0756 0x1e640398791011e 0x24e0818093009a)))) (q (q (q (w 0x24c16d86b30ab5 0x1940268799093a 0x156a049c09f01ba 0x1343cc849d0d6a) (w 0x40e04f809305b2 0x14437580310f19 0x1e1439680dd013e 0x187c0398791009e)) (q (w 0x33c3c240318206 0x156c358861b00d6 0x1d9c04982d90062 0x127403987910166) (w 0x1940268799013e 0x13e0ba86748063 0x80c34483191392 0x401a82cb0062))) (q (q (w 0x1e440598767009a 0x60c19a403180e6 0xc6402789c904e2 0x1e440478001006a) (w 0x1a2410a820300e6 0x28402680b30ece 0x401a82150d12 0x13e0598767009a)) (q (w 0x14e03980530f21 0x1441b2887b0981 0x35c0f586eb0a82 0x109c24680cd0e5a) (w 0x2cc3b3808f005e 0x1cc3c8804d0f32 0xcbc04f80530f0a 0x1960008035112e)))))) (q (q (q (q (q (w 0xd4032850701fd 0x401a83190002 0x184c0e4829880cb 0xa041a68621046e) (w 0x237c3c2878d0602 0x1e0c396844b00a2 0x1d9c00f8001013e 0x1e4402687990166)) (q (w 0x1204027803100e6 0x7e059876715e6 0x1e4400084d70069 0x17c41fb403180e6) (w 0x10f4180872d0426 0xb9402984210f0a 0xc644e483b90306 0x27c0188335071a))) (q (q (w 0x1343cc8001006a 0x1e440598767011e 0x7e00f806500e6 0x13410186890ca1) (w 0x382018c0b30ece 0x2b44396404f803e 0x2cc3b386b10cc6 0x27c0268799092e)) (q (w 0x14c24b855a80a7 0x27c027878509be 0x1e44127804d0f32 0xe8c00340318062) (w 0x2bcc05e805115b2 0x23c026879902b2 0x6c00f80b30ece 0xc4027827b0046)))) (q (q (q (w 0x7c3c940078582 0xd400382770037 0x9cc11d40078002 0x1c00080350036) (w 0x60c09580f0800f 0x2b401a401b866a 0x1d9c047804d0002 0x23c00d40238166)) (q (w 0x6e0038001006a 0x1acc31380c50e59 0x27c017849f0ab6 0x13d4027838d0046) (w 0x23c19a804d0f32 0xc60008035000e 0x6e01881010035 0xfc409c848f1559))) (q (q (w 0x196c396819505ea 0x1acc35a86630c4e 0x125c26f855b0d62 0xb2c17282190f22) (w 0x1b440cf8301069a 0x2cc3b3809f0f06 0x1e1400f804d0f32 0xcd41c68023009e)) (q (w 0x1c047878d0632 0x2bc2018c001006a 0x2cc046405380a2 0x51a00dc01b0062) (w 0x8c05987671326 0x1343cc84970106 0x174c3c884df013e 0x1c00f801b112e))))) (q (q (q (q (w 0x2bca00dc04f0f0a 0x6c39680530a46 0x23c0598767000e 0x401a804d0f32) (w 0x40f687968003 0x1e5c4af878c800f 0x1a4410d401b8002 0x125c44c8203121e)) (q (w 0x1a6c41f88b10f22 0x1e6200dc7910036 0x30f200fc7950056 0x8e22d82870d36) (w 0x762018c0591185 0x1363cc8791042e 0x36a027c14b02d1 0x1c3964053817e))) (q (q (w 0x16607a81de800f 0x72032c07d03bd 0x50c058406b8006 0x23604a81de80e7) (w 0x1f604a807d07b1 0x1b32047c0c307b1 0x1ec0474093813a 0x16603e805880f7)) (q (w 0x2b8203ec0f51269 0x2740f080270252 0x27e0f9873c811f 0x150c409806f08f9) (w 0x20c05b8125068a 0x29fc0f080e501b6 0x164105812902ae 0x2044028802f00f6)))) (q (q (q (w 0xea037c09f003a 0x1b5c4b688810602 0x2044017880f0f42 0x39421a403b868a) (w 0x286092853f0162 0x5f418c81630135 0xec35b87e70bda 0x284409896d0982)) (q (w 0x1bc0048bc3025e 0x16410580510156 0xbc40781b9003a 0xee04f881100f6) (w 0xec37d81f10e79 0x1a201dc7910fea 0x1dda02ac18300aa 0x1e4439e803b03ca))) (q (q (w 0x1b408085d68077 0x7202cc11b022e 0x62c2e2406f94ea 0x26e000879680f7) (w 0x37c0cd81850ac5 0x27e0768051104a 0x26c14f81e501d9 0x2b61e487028143)) (q (w 0x1ee5d9807b10d1 0x2c9c3c940b38142 0x1ac41ba80370cc6 0x3440fc835f0f76) (w 0x15ac02340b7903e 0x8c42f4800f0a92 0x3e12a8385060a 0xdd405e802d02c1)))))))) (q (q (q (q (q (q (w 0xe541d2800f0f76 0x8340d88137016e 0x2442ed87a501a2 0x207c22b84110d0a) (w 0xd427a808e805b 0x2543fd809b005a 0x1cc5ba402d80a2 0x11e07b8191032e)) (q (w 0x17a401f80f500d1 0x4dc01e87bb04aa 0xdd42e1403d8076 0x17417981e080e7) (w 0xf401a836b004e 0xb407b804700e6 0xec068809500a2 0x8340f283c50362))) (q (q (w 0x3a016c0b30136 0x7e40488a2d074a 0x1bbc181868504aa 0x1bd41a183730822) (w 0x59c1ab854108ae 0xb456181530dda 0x7c401d8137041a 0x3e04d80b30362)) (q (w 0x7c4007809f0159 0x21a2007c09b03ca 0x3e0078bb308ce 0x1d0c010808b01d9) (w 0x3e007872d0006 0x1292016cbb30135 0x19ec019805700ee 0x125c01840338b6a)))) (q (q (q (w 0x1562018c3490a5a 0xf625182550952 0xc6a023c04f00c1 0x15e08f804f82be) (w 0x18605885ff0401 0x78405580c90d16 0x21a402b809d0632 0x1ce007802d0136)) (q (w 0x63a018c3a90061 0x2ac3c280c90072 0x27400d831906a6 0x1e643ca8031006a) (w 0x1e3403980df010e 0x26c22d802d10d2 0xf1200dc00f0076 0xe600d803183ca))) (q (q (w 0xea01ec3470079 0xd1c040405f80be 0x6043fd8255070a 0x19a433385ed108a) (w 0x1ce24d81370d5e 0x69a027c04f02d1 0x56c08c806d077e 0x16a036c375029e)) (q (w 0x11ec144866301c6 0x13c269806d0ce2 0x207c24d81b10156 0xa7c01d80510056) (w 0x13e03987bb06ea 0x664184860f09c5 0xb5450886af0ce2 0x17b433181b302fa))))) (q (q (q (q (w 0x441af86b70d62 0xea40c985bd0d0a 0x115c10581b1026e 0x37c02740118936) (w 0xec22b8011104a 0x1b0c10581b1006a 0x3c01c805103e6 0xb84155404f8036)) (q (w 0x46454d828900ba 0x50c0a5813316ea 0xc44023815f0162 0x1fec01e87bb06ea) (w 0xac41283a90d86 0xac412805f00a2 0x82c027881f111e 0x1440f986c30156))) (q (q (w 0x6c007803b0072 0xa7c374402b806a 0x2fc05681e50022 0x4400181528023) (w 0xec01a80bf0056 0x182008c01b001e 0x352015c0ab0192 0x4a404780090802)) (q (w 0x27418c81e10056 0x3c0f283c50142 0xc008836b0036 0x594561400f8036) (w 0x3e00d8011001e 0x6dc0f380510dc9 0x46007872d0042 0x1d0a00dc0451269)))) (q (q (q (w 0x3e00780110096 0x3a420e824f004d 0x4625181371162 0x14d401d84531335) (w 0x30c5e88022804f 0x1bac1d4835b1766 0x2d404d872d0f32 0xd4007803b0002)) (q (w 0x4cc03f80488057 0x3ec100403989a6 0x5f40b1803d804a 0x8340d886b70bda) (w 0x198c2678039026e 0x1acc31384a30d62 0xec007839d06be 0xc0508031006a))) (q (q (w 0x1d7401e40398056 0x1ef43e880f309a6 0x20940178049171a 0x28409b80390226) (w 0xec01a800f0062 0x144a01cc02b0006 0x1ce41a281d30182 0xde400986b10cc6)) (q (w 0x6dc052864b081a 0x1b943a1802f0042 0xac00180390e8a 0x86a015c035001e) (w 0x1e341a7852d0832 0x1e6401688990406 0x3c01d809b0e5a 0x130201ec0310073)))))) (q (q (q (w 0xe2c06440478d62 0x17b40be81630402 0x3d41d1835f0d6e 0xec14f84a30362) (w 0x30840ef80ab001e 0x2740f0812f0072 0x121a027c03d0056 0x8cc2678663008e)) (q (w 0x4dc25180d90dde 0xc7414f870102a6 0xf40278003039e 0xe4015800f0076) (w 0xb040318134807b 0xc640cf80cb0192 0x2b8400c8335017a 0x78403e812902a2))) (w 0xa7c41283710156 0xe4018809d001e 0xc01e87030056 0x198072)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2039872),(1,991297),(2,14942159955973048942596),(3,524341),(5,136904566120501),(7,15301853280),(8,69290329881714857926973611181466820649),(9,14020088505352818696252),(11,16644472897),(12,1135032458878984216),(13,117110136315944),(14,8523808833),(15,68177237901376),(16,1482792),(17,309521584181274926798575345705),(18,15973728382),(19,131956697145449),(20,1139547610291576934),(21,1135032464651042840),(22,12080119849),(23,2040049),(24,12080128041),(25,35810893623244741595004480414500346161965190684676),(26,1736788),(27,7969898751338826735644),(28,138553766953024),(29,1867876),(32,4685981958111746170921),(34,12685058088),(36,1135039061721260144),(37,991272),(38,5111731759165994428976324344578077),(41,14227611673),(42,64382863906313925277614108),(43,140751716466784),(44,88520954052636),(50,117110606307356),(51,139104931708981),(52,8117414157133011845148),(53,1040449),(55,12080635969),(58,33618284586717220233961889570244766338440092786724),(60,38552236802006672840996680185743720493),(61,66523406606364),(63,13577312605488040747049),(66,4464584999330365579309),(68,139104932274260),(70,103366240968732),(72,13577312600538829135913),(73,117110136315948),(74,99516071190556),(75,16711024680),(76,16644038776),(77,983104),(81,1134973633060929564),(83,140751716917332),(84,139104060407989),(90,1135043452049293340),(92,111225787599526601201098800),(93,32039855012065095822385156),(95,5704785945),(96,107603696185704407969890340),(99,7969952814325564178460),(104,88520954478620),(105,9298190421031528144920),(108,309519165702428374188687728676),(115,106389641527147772961693728),(117,37783101309060161714225200),(118,12080578612),(119,1157564200911765568),(121,34156213151735781605613604),(124,14228324438),(126,116561655562312),(128,12683935772),(130,38388006895679899315707929),(133,106389051217823866460577821),(136,106389641527147773028737041),(137,138552693424252),(143,17181687934),(145,403600492662010000414735384580),(146,141304224751742),(150,141304224686206),(152,13134568226422339739683),(159,16980025497),(160,846776245681160236),(166,1031434827734229094),(169,83570937692184),(170,11745386598),(171,1335398),(174,102763306898245296610058260),(178,136903492878432),(179,141303955308640),(182,1157563659344281727),(187,9482761497348355907681),(188,139100368871468),(189,15385039471619571621965),(194,139100905971740),(195,279804977834492407918379835421),(206,122610177482849),(212,111225344864159682825412653),(215,83570870509592),(219,16711581748),(230,933445177628166997062571483224),(247,16644243509),(281,136903493492838),(305,32040223973972566092587012),(306,12618104424505583263775),(318,12396865092260781981768),(331,13872496543862660702281),(335,1482796),(349,1824016129241743426),(353,14020088508101597700156),(354,85840005499987885866328084),(356,139098422157377),(363,13134550210374026240036),(373,7971868421699069449160649796501540),(374,188180789725234124029280960516),(376,309521886523486867637536563285),(379,99136086636484344456749124),(388,12396644407632368042000),(392,132505178546272),(393,122610378850401),(403,12544240884268098887685),(433,13872496543862459473993),(437,119311307055200),(442,119310501748832),(485,9335119975907707912220),(513,8855337958875989352472),(516,9445723876418527690848),(518,1135006066506440744),(524,309521584181274924597673041961),(527,9482747976102569623648),(529,14967062625),(536,125906229338245),(563,12147957788),(564,136904835899494),(567,132506789159014),(579,684593326338572312),(580,2535581006340987660112296336007209),(581,5111692152640044027044641385185304),(585,36574175471429483755839529),(592,1603340847951945795),(604,136904567333065),(610,8053981248),(612,108203214796076295335501894),(614,1080994217999425581),(625,13503584176538450182190),(634,121510329843740),(642,279804977834492407918379835437),(643,117108257234972),(653,1693419987123494985),(655,16979787800),(657,65289853454955023696666717),(669,111225787599528249327460393),(718,14499438098204019703812),(720,3383655),(721,14228119617),(724,309521886523486862689130184764),(726,10201587736),(728,3547421),(731,3252489),(736,126035128849273408454991901),(739,12617949337),(748,684600475647549464),(751,3547433),(758,3547437),(764,113646849008260079369855063),(781,3449161),(787,3481969),(801,3383639),(805,1080989263283986472),(807,10268835942),(808,15772123180),(813,3514721),(817,3449189),(840,125348620902437),(843,846776246016712748),(854,66526426865728),(862,139100904849436),(871,12544200349672429297683),(942,1400935),(956,1121524407165583400),(969,1081446),(1037,1044961022195703989),(1047,309521886523486864888958820437),(1050,3416405),(1055,3416445),(1075,139102516584601),(1076,1245305),(1078,15369412756),(1079,125908377051289),(1090,136904768659609),(1100,1540277),(1112,3416421),(1136,107599010176718108034105380),(1143,3449173),(1144,954862637073203228),(1172,106389641527147773028802592),(1175,140754200109209),(1179,14020088513050473963580),(1188,16644472952),(1205,111225344855152483302449200),(1207,931038508405172700696701239332),(1227,13909331477518141128740),(1256,12544222869320035377172),(1261,128657491853352),(1268,1139514621720789020),(1273,1139541012483276864),(1288,13134563722822712401961),(1293,12544457075192960319573),(1301,309521886228275893918706802729),(1338,12080586817),(1341,136347495440409),(1351,812122821726039217393512292360),(1357,905319193217540233),(1366,2150175607069896720337866078683142),(1397,66526963769408),(1447,1736859),(1457,140754468700341),(1477,309521885785355860172880551948),(1478,34155881083312061513310249),(1479,1711436585864364092),(1483,107599010140684363212816420),(1497,12080586793),(1500,89464606297067124970258440),(1511,117110136389781),(1528,49186790657690541945617042262533996548),(1548,99516675203221),(1566,13872496543862459400233),(1568,1474681)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2481618 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x194402c805513b5 0x24a201ec1010a0e 0x2e41a68523048a 0x3045cb8779049e) (w 0xdc401787450076 0xf2023c43d012e 0xac00c86e50632 0x134c2118024807b)) (q (w 0x364398823301e6 0xec18c803d027a 0x25c3958039001e 0x643a287430056) (w 0x7543ae82c4804b 0x1ce407380470ef2 0x1ac433185b1021a 0x1ad432d86b30c4e))) (q (q (w 0xe8c2ad86b7110a 0x1cac017864b012e 0x940078745081a 0xe4372802b0e86) (w 0x6c01c80030032 0x6601580190dca 0xe2012c8690135 0x242015c01903e2)) (q (w 0x8439540398c4e 0xac01ec72d03ce 0x27a404640198032 0xae3758019005a) (w 0x1bac00c81790059 0x13e575809a808f 0x22c434d85f90f19 0x138a028c09b063a)))) (q (q (q (w 0x167433f80331772 0x189c367807f000a 0x1a8412e85df106a 0x4c420e86a50d36) (w 0x2e340288a1112de 0x1b4424d81b50926 0x26c1ad845b0f06 0xe0c4f94005873e)) (q (w 0xb410f85610ac6 0x1a44002801901de 0xec007802b008e 0x144338034800b) (w 0x1600c86eb005a 0xae092812d103d 0xa7c016c0310009 0xce189811e8063))) (q (q (w 0x3c00c851f0156 0x13340ce811e808f 0x147c27d80470abe 0x11e00780310032) (w 0x2a2028c55d0b8d 0x14427d831b099a 0xc428f802d008e 0xb428f88670032)) (q (w 0xcc00740318032 0x54c01680ab16c6 0xc00c80310056 0x7c404d4005800a) (w 0x140578869000a 0x15841e58562800b 0x24bc398402b8d7a 0x25c01081b7030e))))) (q (q (q (q (w 0xec04481250056 0x1cb400780190dca 0x19a015c0050e86 0xac49787310a0a) (w 0x840db8097024a 0x64007803b0e86 0x12c00286e50e5a 0x16002803d000a)) (q (w 0x3e002801d0989 0x66002806b0e59 0xae002806f000d 0x1d9a016c39b02f5) (w 0xae015800500d6 0xac3cc81851131 0x28a018c00500d6 0x1418e85a30a9e))) (q (q (w 0x2d2019c031001e 0x153c29a804503e6 0x3c015803500ca 0xaa018c0330062) (w 0x27440914033843e 0x1b443c180831832 0x1b3c1938a1103be 0x1a6c41a88b1005a)) (q (w 0xcc396845b187a 0xc41cf835b0b5a 0x168c01d800f0a52 0xb60158005063a) (w 0xb4019c0af10d1 0x8c396402d801e 0x14a401d802d0f32 0xc41cf800f06b6)))) (q (q (q (w 0xb6002831d0b46 0xd43cc88670b59 0xac016800500d6 0x1cdc00d86e4807b) (w 0xf4019800e8037 0x7d4082878c807b 0x13c20c4045800a 0x14a4022801b03e6)) (q (w 0xf401d8217000a 0x3c0158031005a 0x140358794801f 0x14035801e8037) (w 0x1ab401a401f801e 0x1a440268466805b 0x2642a7802b0006 0xc600f8005005e))) (q (q (w 0x2ac54d81550011 0x2540688037017a 0x1ab420c400986ea 0x168c3968009042e) (w 0x14a401d802b063a 0x7c002802f0132 0x1cb2004c00f0062 0xd201bc45b010a)) (q (w 0xc44237800900f2 0x3c018802b06ea 0x9544cb82968013 0x1a6c28d878c8063) (w 0x1e1401880350022 0xc348872d0012 0x2642d68529006e 0x128c007802b000a)))))) (q (q (q (q (q (w 0xcc017803b003e 0x2601780050132 0x14007c01d0135 0x26004801a803b) (w 0x1e6200dc4dd0351 0x14035802b027e 0xea00fc01d10d2 0x7427d80270036)) (q (w 0x1a8200dc009000a 0xce1b183010072 0x14d44178177014d 0xde2a3854f0a52) (w 0xb600e80030059 0xc2431985b717e1 0x176c16880710086 0x85c2e08b8b1456))) (q (q (w 0x7c2a384fb004e 0x1400c81b5026e 0xe601d801d0012 0x1ac41498663172d) (w 0xd3c001878c807b 0x5b42044003803a 0x153c29a84f501a2 0x1a1429d82f90686)) (q (w 0xc016802b0022 0x7401380050076 0x6400f800909f6 0xe401e89368087) (w 0x1a1429d8043042e 0x151c27d80270022 0x7dc016802b026e 0x1400f80190006)))) (q (q (q (w 0x16b401d8009003a 0x7400c800503ee 0x18c413e864e8007 0x7dc1ca86e905d6) (w 0x151c3b882f10062 0x126c250804103da 0x4dc34d88b105ae 0x1a84313853b0046)) (q (w 0x14a401d8003187a 0x13ec00e8027000a 0x4600c801f0012 0x179415d839511e1) (w 0x1a401f817f02d6 0xe340da809501a2 0x17b420c82170406 0x284409884a10d4a))) (q (q (w 0x4dc34d88b105ae 0x1a84313801b0046 0x14a400c8003187a 0x9c00f8011006e) (w 0x13ec01d849b003a 0x1d200dc0050012 0x1bd41ca82eb0c62 0x128435285df036a)) (q (w 0x4dc34d88b105ae 0x1a84313853b0046 0x14a400c8003187a 0x9c00f8011006e) (w 0x13ec01d849b003a 0x4600d80050012 0xae00e81f70031 0xac37a80310021))))) (q (q (q (q (w 0x9c294849b0036 0x24002801d09f6 0x4601d8019026e 0x73405d800d02c1) (w 0x1a942ef81b50066 0x22c416b88e11422 0x4dc27d80270d36 0xc61e801f0046)) (q (w 0x14a401d80190012 0x4418e8005003a 0x121c1b580c68037 0x4418e801b0056) (w 0x85c45888e1049e 0xc61e84190d36 0x7c00c813703da 0xec004801d0a52))) (q (q (w 0x2ecc0498003800a 0x14007801910d2 0x168c0fb872c8013 0x4600480050b5a) (w 0x1a5c0ae80830281 0x16a434d8203106a 0x14a43c68349187a 0xea42a3803b08b6)) (q (w 0x2ecc00181790f32 0x142d180110032 0x62002c009006a 0x74002800300f6) (w 0x1d9a002c4150007 0xa004c0ed14ea 0x11a4001401181a6 0x6e43780028033)))) (q (q (q (w 0xa00ec4310005 0x206c001401f8052 0x1600282628047 0xa013c4b90005) (w 0x21b40014029829a 0xb620f80028057 0xaa001c00b0005 0x260048157179e)) (q (w 0x2e00c80230a85 0x8e38081e70f2d 0x4001c003036d 0xc60f780088057) (w 0x2e018800b0055 0x240e78017000d 0x1c00c8884800f 0xa43c940078016))) (q (q (w 0x2e00e87928013 0x252400bcc4110d2 0x2fc0058700803b 0x1c00b87ed0f2e) (w 0x760158017803a 0x100c24440098012 0xa7c08980fd0022 0x14fc016802f0092)) (q (w 0x2401080190a86 0xd400b8001017e 0x740058007003a 0x2e16480348013) (w 0x5c004801f0002 0x21a40074001800e 0xc01180ec800f 0xe0128a75004a))))))) (q (q (q (q (w 0x29ec0124009853e 0x7c4010400f90d2 0x12008c003004a 0x2a3c17b84c9001a) (w 0x2e3c1c886f70502 0x20fc30d82c30ab6 0x1a0c34286870b42 0xc74106849f12d6)) (q (w 0xc0401280090372 0x1c0401386ef0892 0x4434801102a6 0x1bbc28f87030bb2) (w 0x21a40088701004e 0x5408582ec800b 0x2ab413281810646 0x3e40d7812f0916))) (q (q (w 0x140c17f84db03c2 0x1b94225853b01d6 0x6e436386ed0006 0x17b435586430a9e) (w 0x189c35888ef0d6e 0x1ad432d81110d66 0x24106849f0026 0x14c0a98035073a)) (q (w 0x44348025000a 0x4c35888ef1436 0x54c004820d093e 0xd4434802500a6) (w 0x140054003800a 0xd1407c4009804a 0xd400481130006 0x5940074003800a)))) (q (q (w 0x1c02002c003000e 0x21a4003800502ca 0x59c02b40058006 0x21a400280530e02) (w 0xe01280070006 0xc00d8c411291 0xc00d802a800b 0x1d740004003800a)) (q (w 0x8040018b4e8003 0x2 0x0 0x0) (w 0x0 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z43 := (m.upC 1 0 [0, 9, 17] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z305 := (m.upC 6 0 [7, 22] (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z330 := (m.upC 6 1 [14, 22] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z338 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z340 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z341 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z343 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z404 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z447 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z450 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z453 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z458 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z459 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z460 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z477 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z478 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z479 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z480 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z481 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z482 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z483 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z484 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z485 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z488 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z491 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z558 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z574 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z577 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z606 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z635 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z664 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z665 := (m.upC 13 0 [15, 9, 45] (by decide))
  have Z667 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z668 := (m.upC 13 0 [15, 29, 45] (by decide))
  have Z670 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z676 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z681 := (m.upC 13 1 [12, 15, 29] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z694 := (m.upC 13 1 [15, 29, 45] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z720 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z762 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z779 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z828 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z871 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z875 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z877 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z882 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z895 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z897 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z899 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z907 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z908 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z909 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z910 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z911 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z913 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z917 := (m.sepC 18 (by decide))
  have Z954 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z956 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z981 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z985 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z993 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z1023 := (m.sepC 20 (by decide))
  have Z1030 := (m.upC 20 0 [21, 16, 52] (by decide))
  have Z1036 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1049 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1067 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.sepC 21 (by decide))
  have Z1095 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1098 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1099 := (m.lowC 21 0 [20, 23, 17, 5, 53] (by decide))
  have Z1102 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1104 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1111 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1143 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1145 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1184 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1186 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1193 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1194 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1195 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1196 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1197 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1224 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1229 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1294 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1299 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1302 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1331 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1335 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1405 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1406 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1407 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1408 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1409 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1410 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1411 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1412 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1413 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1414 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1418 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1511 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1514 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1515 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1517 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1518 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1520 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1521 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1545 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1607 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1611 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1612 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1617 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1618 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1623 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1723 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1726 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1727 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1729 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1732 := (m.upC 33 0 [41, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1735 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1749 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1751 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1757 := (m.upC 33 1 [37, 49, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1760 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1761 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1763 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1823 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1829 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1831 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1833 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1846 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1849 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1860 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1863 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1867 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1891 := (m.upC 36 1 [37, 44] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1895 := (m.upC 36 1 [38, 44] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1901 := (m.upC 36 1 [44, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1910 := (m.upC 37 0 [36, 33, 45] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1932 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2029 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2030 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2031 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2036 := (m.lowC 39 0 [38, 35, 47, 55, 7] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2055 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2056 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2058 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2139 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2347 := (m.upC 45 0 [41, 37, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2370 := (m.upC 45 1 [47, 37, 13] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2373 := (m.upC 45 1 [41, 37, 13] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [37, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2772 := (m.upC 53 0 [49, 37, 21] (by decide))
  have Z2773 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2795 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3001 := (m.upC 58 0 [59, 56, 50] (by decide))
  have Z3002 := (m.upC 58 0 [59, 56, 42] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 2 0 11 0 (by decide))
  have Z3897 := (m.pairC 2 0 13 0 (by decide))
  have Z3899 := (m.pairC 2 0 19 0 (by decide))
  have Z3901 := (m.pairC 2 0 21 0 (by decide))
  have Z3903 := (m.pairC 2 0 25 0 (by decide))
  have Z3909 := (m.pairC 2 0 31 0 (by decide))
  have Z3915 := (m.pairC 2 0 35 0 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
  have Z3931 := (m.pairC 2 0 55 0 (by decide))
  have Z3933 := (m.pairC 2 0 59 0 (by decide))
  have Z3935 := (m.pairC 2 0 61 0 (by decide))
  have Z3937 := (m.pairC 2 0 62 0 (by decide))
  have Z3939 := (m.pairC 11 0 13 0 (by decide))
  have Z3940 := (m.pairC 11 0 19 0 (by decide))
  have Z3941 := (m.pairC 11 0 21 0 (by decide))
  have Z3942 := (m.pairC 11 0 25 0 (by decide))
  have Z3945 := (m.pairC 11 0 31 0 (by decide))
  have Z3946 := (m.pairC 11 0 32 0 (by decide))
  have Z3948 := (m.pairC 11 0 35 0 (by decide))
  have Z3949 := (m.pairC 11 0 38 0 (by decide))
  have Z3950 := (m.pairC 11 0 38 1 (by decide))
  have Z3951 := (m.pairC 11 0 41 0 (by decide))
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
  have Z3956 := (m.pairC 11 0 55 0 (by decide))
  have Z3957 := (m.pairC 11 0 59 0 (by decide))
  have Z3958 := (m.pairC 11 0 61 0 (by decide))
  have Z3959 := (m.pairC 11 0 62 0 (by decide))
  have Z3960 := (m.pairC 13 0 19 0 (by decide))
  have Z3961 := (m.pairC 13 0 21 0 (by decide))
  have Z3962 := (m.pairC 13 0 25 0 (by decide))
  have Z3965 := (m.pairC 13 0 31 0 (by decide))
  have Z3966 := (m.pairC 13 0 32 0 (by decide))
  have Z3968 := (m.pairC 13 0 35 0 (by decide))
  have Z3969 := (m.pairC 13 0 38 0 (by decide))
  have Z3970 := (m.pairC 13 0 38 1 (by decide))
  have Z3971 := (m.pairC 13 0 41 0 (by decide))
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
  have Z3976 := (m.pairC 13 0 55 0 (by decide))
  have Z3977 := (m.pairC 13 0 59 0 (by decide))
  have Z3978 := (m.pairC 13 0 61 0 (by decide))
  have Z3979 := (m.pairC 13 0 62 0 (by decide))
  have Z3980 := (m.pairC 19 0 21 0 (by decide))
  have Z3981 := (m.pairC 19 0 25 0 (by decide))
  have Z3984 := (m.pairC 19 0 31 0 (by decide))
  have Z3985 := (m.pairC 19 0 32 0 (by decide))
  have Z3987 := (m.pairC 19 0 35 0 (by decide))
  have Z3988 := (m.pairC 19 0 38 0 (by decide))
  have Z3989 := (m.pairC 19 0 38 1 (by decide))
  have Z3990 := (m.pairC 19 0 41 0 (by decide))
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3995 := (m.pairC 19 0 55 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4008 := (m.pairC 21 0 41 0 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4013 := (m.pairC 21 0 55 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4025 := (m.pairC 25 0 41 0 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4030 := (m.pairC 25 0 55 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4070 := (m.pairC 31 0 41 0 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4075 := (m.pairC 31 0 55 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4105 := (m.pairC 35 0 41 0 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4110 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 38 0 41 0 (by decide))
  have Z4115 := (m.pairC 38 1 41 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4124 := (m.pairC 38 0 55 0 (by decide))
  have Z4125 := (m.pairC 38 1 55 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4132 := (m.pairC 41 0 42 0 (by decide))
  have Z4133 := (m.pairC 41 0 47 0 (by decide))
  have Z4134 := (m.pairC 41 0 49 0 (by decide))
  have Z4135 := (m.pairC 41 0 50 0 (by decide))
  have Z4136 := (m.pairC 41 0 55 0 (by decide))
  have Z4137 := (m.pairC 41 0 59 0 (by decide))
  have Z4138 := (m.pairC 41 0 61 0 (by decide))
  have Z4139 := (m.pairC 41 0 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4143 := (m.pairC 42 0 55 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4149 := (m.pairC 47 0 55 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4154 := (m.pairC 49 0 55 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 50 0 55 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h28 h58 h64 h84 h89 h91 h92 h93 h95 h96 h105 h107 h123 h125
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u7 := Z300
  have u71 := Z301
  have u27 := (R u91 Z1341 91)
  have u83 := (R (R (R (R u91 (R Z1389 u89 89) 91) u92 92) u95 95) u123 123)
  have u75 := (R (R (R (R u91 (R Z1390 u89 89) 91) u92 92) u95 95) u123 123)
  have u29 := (R u93 Z1447 93)
  have u37 := Z1871
  have u101 := Z1872
  have u41 := (R u105 Z2064 105)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u67 := (R u75 (R u71 (R u65 Z125 65) 71) 75)
  have u73 := (R u105 (R u75 (R u65 Z428 65) 75) 105)
  have u11 := (R u75 Z493 75)
  have u19 := (R u83 Z917 83)
  have u97 := (R u105 (R u101 (R u65 Z1703 65) 101) 105)
  have good : Claims4 f s2481618 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z4147,(R u1 Z5 1),(R u1 Z5 1)⟩,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2477,Z3604⟩,⟨(R u1 Z404 1),Z1773,Z2700,Z3825⟩,⟨Z762,Z2028,(R Z2880 u64 64),Z3957⟩,⟨Z1102,(R u101 Z2304 101),Z3293,Z4033⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4163,(R u65 Z69 65),(R u65 Z69 65)⟩,(R u93 Z1534 93),(R (R Z2588 u113 113) u122 122),Z3661⟩,⟨Z484,Z1846,Z2770,Z3862⟩,⟨(R Z808 u96 96),(R Z2139 u41 41),(R u57 Z2923 57),Z3976⟩,⟨(R u71 Z1171 71),Z2343,Z3322,Z4091⟩⟩,⟨⟨Z261,(R u28 Z1617 28),Z2649,Z3715⟩,⟨Z606,(R u101 Z1892 101),Z2796,Z3884⟩,⟨Z895,(R (R Z2196 u11 11) u41 41),(R (R (R Z3101 u92 92) u122 122) u123 123),(R Z3995 u84 84)⟩,⟨Z1202,Z2370,Z3382,Z4114⟩⟩,⟨⟨(R u71 Z320 71),Z1735,Z2665,Z3776⟩,⟨Z684,(R u101 Z1936 101),Z2824,Z3937⟩,⟨(R Z993 u19 19),Z2238,(R (R Z3206 u122 122) u125 125),Z4014⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),Z2394,Z3519,Z4131⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z4151,(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97)⟩,Z1513,Z2487,Z3614⟩,⟨Z450,(R (R (R Z1817 u67 67) u97 97) u107 107),(R u101 Z2742 101),Z3829⟩,⟨Z772,Z2033,(R Z2884 u64 64),Z3961⟩,⟨Z1109,(R u101 Z2317 101),Z3301,(R Z4069 u96 96)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4167,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1544,(R Z2593 u122 122),Z3670⟩,⟨(R Z491 u73 73),Z1865,Z2780,Z3868⟩,⟨(R u83 (R u65 Z840 65) 83),(R u105 Z2145 105),(R u57 Z3000 57),(R Z3980 u84 84)⟩,⟨Z1186,Z2348,Z3331,Z4101⟩⟩,⟨⟨(R Z270 u5 5),(R u37 (R u1 Z1666 1) 37),Z2653,Z3721⟩,⟨(R (R Z647 u69 69) u73 73),(R u101 (R (R Z1904 u69 69) u97 97) 101),Z2800,Z3897⟩,⟨Z908,Z2226,(R u57 Z3110 57),Z3999⟩,⟨(R (R Z1229 u84 84) u96 96),Z2374,Z3390,Z4119⟩⟩,⟨⟨(R u71 Z331 71),Z1751,Z2675,Z3783⟩,⟨Z703,(R u37 (R u7 Z1962 7) 37),Z2837,Z3942⟩,⟨(R (R Z1047 u5 5) u29 29),Z2261,Z3229,Z4020⟩,⟨(R u28 Z1407 28),Z2424,Z3530,Z4135⟩⟩⟩,⟨⟨⟨⟨(R u1 Z42 1),Z4155,(R u1 Z42 1),(R u1 Z42 1)⟩,Z1517,(R u57 Z2499 57),Z3632⟩,⟨Z460,Z1825,Z2755,Z3833⟩,⟨Z778,Z2054,Z2902,Z3968⟩,⟨Z1125,Z2332,Z3311,(R Z4073 u96 96)⟩⟩,⟨⟨Z161,Z1562,(R Z2618 u19 19),Z3690⟩,⟨(R u28 Z558 28),Z1869,Z2786,Z3876⟩,⟨Z868,Z2154,(R u57 Z3011 57),(R Z3987 u84 84)⟩,⟨Z1193,Z2359,Z3339,(R Z4106 u107 107)⟩⟩,⟨⟨Z290,Z1723,Z2657,Z3756⟩,⟨Z667,(R u37 Z1909 37),Z2805,(R Z3909 u96 96)⟩,⟨(R Z913 u84 84),Z2230,(R (R Z3179 u58 58) u64 64),Z4006⟩,⟨Z1294,Z2379,Z3454,Z4123⟩⟩,⟨⟨(R u7 Z338 7),Z1755,Z2681,Z3789⟩,⟨(R u7 Z719 7),(R u101 (R u71 Z1988 71) 101),Z2850,Z3949⟩,⟨Z1056,Z2265,(R Z3234 u64 64),Z4025⟩,⟨(R u28 Z1411 28),(R Z2456 u64 64),Z3566,Z4139⟩⟩⟩,⟨⟨⟨⟨(R u65 Z64 65),Z4159,(R u65 Z64 65),(R u65 Z64 65)⟩,(R Z1521 u29 29),(R Z2563 u58 58),Z3653⟩,⟨Z480,Z1839,Z2765,Z3858⟩,⟨Z791,(R u121 (R u105 Z2096 105) 121),Z2909,(R Z3972 u107 107)⟩,⟨(R u7 Z1145 7),Z2339,Z3317,(R Z4077 u96 96)⟩⟩,⟨⟨Z185,(R u28 Z1607 28),(R u83 Z2639 83),Z3708⟩,⟨(R u75 Z577 75),(R u37 Z1880 37),Z2792,Z3880⟩,⟨Z879,(R Z2191 u41 41),(R (R Z3073 u58 58) u64 64),(R (R Z3991 u84 84) u107 107)⟩,⟨Z1197,Z2366,Z3372,Z4110⟩⟩,⟨⟨(R u7 Z306 7),Z1728,Z2661,Z3761⟩,⟨Z676,(R u37 Z1914 37),Z2811,Z3929⟩,⟨(R u91 (R u83 Z961 83) 91),Z2234,(R Z3183 u58 58),Z4010⟩,⟨Z1331,Z2385,Z3479,Z4127⟩⟩,⟨⟨(R u7 Z343 7),(R Z1760 u97 97),Z2690,Z3818⟩,⟨(R u75 (R u71 Z742 71) 75),Z2011,Z2857,Z3953⟩,⟨Z1076,Z2269,(R (R Z3262 u95 95) u123 123),Z4029⟩,⟨(R u28 (R Z1418 u27 27) 28),(R Z2460 u64 64),Z3582,(R Z4143 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z4148,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1500,Z2481,Z3609⟩,⟨Z440,Z1788,Z2722,Z3826⟩,⟨Z768,Z2029,(R Z2881 u64 64),Z3958⟩,⟨Z1103,(R u105 (R u101 Z2307 101) 105),Z3295,(R Z4065 u96 96)⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4164,(R u65 Z70 65),(R u65 Z70 65)⟩,(R u93 Z1535 93),(R (R Z2589 u113 113) u122 122),Z3663⟩,⟨Z485,Z1849,Z2771,Z3863⟩,⟨Z811,(R (R Z2140 u41 41) u58 58),(R u57 Z2925 57),Z3977⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2345,Z3325,Z4093⟩⟩,⟨⟨Z264,(R u28 Z1618 28),Z2650,Z3716⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 Z1895 101),Z2797,Z3885⟩,⟨Z897,Z2223,(R (R (R Z3102 u92 92) u122 122) u123 123),(R Z3996 u84 84)⟩,⟨Z1203,Z2371,Z3384,Z4115⟩⟩,⟨⟨(R u71 Z321 71),Z1737,Z2666,Z3778⟩,⟨Z694,(R u101 Z1937 101),Z2832,Z3939⟩,⟨Z1023,Z2240,(R (R Z3207 u122 122) u125 125),Z4015⟩,⟨(R (R Z1339 u89 89) u122 122),Z2401,Z3521,(R Z4132 u107 107)⟩⟩⟩,⟨⟨⟨⟨Z35,Z4152,Z35,Z35⟩,Z1514,(R u57 Z2490 57),Z3615⟩,⟨Z453,Z1818,(R (R Z2748 u113 113) u125 125),Z3830⟩,⟨Z773,Z2034,(R Z2885 u64 64),Z3962⟩,⟨Z1111,(R u105 (R u101 Z2320 101) 105),Z3302,(R Z4070 u96 96)⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1545,Z2594,Z3675⟩,⟨(R u91 (R u75 Z525 75) 91),Z1866,Z2781,Z3873⟩,⟨(R u65 Z843 65),(R u105 Z2147 105),(R u57 Z3001 57),(R Z3981 u84 84)⟩,⟨Z1187,Z2349,Z3333,Z4103⟩⟩,⟨⟨Z284,(R u37 (R u1 Z1672 1) 37),Z2654,Z3722⟩,⟨Z652,Z1905,Z2801,(R Z3899 u84 84)⟩,⟨Z909,Z2227,(R u57 Z3111 57),(R Z4002 u96 96)⟩,⟨(R u57 Z1244 57),Z2375,Z3433,Z4120⟩⟩,⟨⟨(R u71 Z332 71),Z1752,Z2676,Z3784⟩,⟨Z704,(R u37 (R u7 Z1971 7) 37),Z2841,(R Z3945 u96 96)⟩,⟨(R (R Z1049 u5 5) u29 29),Z2262,Z3231,Z4022⟩,⟨(R u28 Z1408 28),(R Z2430 u107 107),Z3531,Z4136⟩⟩⟩,⟨⟨⟨⟨(R u1 Z43 1),Z4156,(R u1 Z43 1),(R u1 Z43 1)⟩,Z1518,(R u57 Z2503 57),Z3635⟩,⟨Z477,Z1829,Z2760,Z3835⟩,⟨Z779,Z2055,Z2903,Z3969⟩,⟨Z1128,Z2333,(R Z3312 u96 96),(R Z4074 u96 96)⟩⟩,⟨⟨Z163,Z1563,(R Z2619 u19 19),Z3691⟩,⟨(R Z568 u11 11),Z1870,Z2788,Z3877⟩,⟨Z871,Z2158,(R u57 Z3013 57),(R Z3988 u84 84)⟩,⟨Z1194,Z2361,Z3341,Z4107⟩⟩,⟨⟨Z291,Z1724,Z2658,Z3758⟩,⟨Z668,(R u37 Z1910 37),Z2806,Z3915⟩,⟨(R u91 (R u83 Z954 83) 91),Z2231,(R (R Z3180 u58 58) u64 64),Z4007⟩,⟨(R u28 Z1299 28),Z2381,Z3458,Z4124⟩⟩,⟨⟨(R u7 Z339 7),Z1756,Z2684,Z3791⟩,⟨(R u7 Z720 7),(R u101 (R u71 Z1997 71) 101),Z2853,Z3950⟩,⟨(R u93 Z1058 93),Z2266,(R (R Z3258 u123 123) u125 125),(R Z4026 u107 107)⟩,⟨(R u28 Z1412 28),Z2457,Z3568,(R Z4140 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z65 65),Z4160,(R u65 Z65 65),(R u65 Z65 65)⟩,(R u93 Z1531 93),(R Z2565 u58 58),Z3654⟩,⟨Z481,Z1842,Z2766,Z3859⟩,⟨Z795,(R (R u105 (R (R Z2112 u73 73) u97 97) 105) u107 107),Z2910,Z3973⟩,⟨(R u7 Z1149 7),Z2340,Z3318,(R Z4078 u96 96)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1609,(R (R Z2641 u113 113) u123 123),Z3710⟩,⟨(R u75 Z579 75),(R u37 (R Z1888 u5 5) 37),Z2793,Z3881⟩,⟨Z880,(R (R Z2193 u11 11) u41 41),Z3095,(R Z3992 u84 84)⟩,⟨Z1199,Z2367,Z3373,Z4111⟩⟩,⟨⟨(R u7 Z315 7),Z1729,Z2662,Z3762⟩,⟨Z678,Z1931,Z2813,Z3931⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),Z2235,(R (R Z3184 u58 58) u64 64),Z4011⟩,⟨(R (R Z1335 u89 89) u92 92),Z2388,Z3509,Z4128⟩⟩,⟨⟨(R u71 Z367 71),(R Z1761 u97 97),(R Z2695 u84 84),Z3820⟩,⟨(R u71 Z746 71),Z2022,Z2859,Z3954⟩,⟨Z1095,(R Z2270 u107 107),(R (R (R Z3263 u95 95) u123 123) u125 125),Z4030⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),(R Z2461 u64 64),Z3583,(R Z4144 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4149,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1511,Z2483,Z3610⟩,⟨Z446,(R (R (R Z1813 u67 67) u97 97) u107 107),(R u101 Z2729 101),Z3827⟩,⟨Z770,Z2030,Z2882,Z3959⟩,⟨Z1104,(R u101 Z2311 101),Z3296,(R Z4067 u96 96)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z4165,(R u65 Z71 65),(R u65 Z71 65)⟩,(R u93 Z1536 93),(R (R Z2591 u113 113) u122 122),Z3665⟩,⟨Z486,Z1860,Z2772,Z3864⟩,⟨(R u1 Z828 1),(R (R Z2141 u41 41) u58 58),(R u57 Z2927 57),Z3978⟩,⟨Z1182,Z2346,Z3327,Z4097⟩⟩,⟨⟨Z267,(R u28 Z1623 28),Z2651,Z3718⟩,⟨(R u93 Z628 93),(R u101 Z1896 101),Z2798,Z3886⟩,⟨Z899,Z2224,(R (R Z3103 u92 92) u123 123),(R Z3997 u84 84)⟩,⟨Z1212,Z2372,Z3385,(R Z4116 u107 107)⟩⟩,⟨⟨(R u71 Z322 71),Z1749,Z2667,Z3780⟩,⟨Z699,(R u101 Z1939 101),Z2833,(R Z3940 u84 84)⟩,⟨Z1030,Z2241,(R (R Z3209 u122 122) u125 125),Z4016⟩,⟨(R u28 Z1405 28),Z2408,Z3524,Z4133⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4153,(R u1 Z39 1),(R u1 Z39 1)⟩,Z1515,(R u57 Z2493 57),Z3619⟩,⟨Z458,Z1819,Z2753,Z3831⟩,⟨Z774,Z2036,Z2887,(R Z3965 u96 96)⟩,⟨Z1112,Z2329,Z3304,(R (R Z4071 u96 96) u107 107)⟩⟩,⟨⟨Z141,Z1546,Z2615,Z3677⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),Z1867,Z2783,Z3874⟩,⟨(R u83 (R u65 Z849 65) 83),(R u105 Z2148 105),(R u57 Z3002 57),(R (R Z3984 u84 84) u96 96)⟩,⟨Z1189,Z2356,Z3335,Z4104⟩⟩,⟨⟨Z285,(R u37 (R u1 Z1678 1) 37),Z2655,Z3733⟩,⟨Z664,(R u37 Z1906 37),Z2802,Z3901⟩,⟨Z910,Z2228,(R u57 Z3117 57),Z4003⟩,⟨(R u57 Z1245 57),Z2376,Z3443,Z4121⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1753,Z2678,Z3786⟩,⟨(R u7 Z713 7),(R u37 (R u7 Z1973 7) 37),Z2843,Z3946⟩,⟨(R u93 Z1051 93),Z2263,(R Z3232 u64 64),Z4023⟩,⟨(R u28 Z1409 28),Z2435,Z3534,Z4137⟩⟩⟩,⟨⟨⟨⟨(R u1 Z44 1),Z4157,(R u1 Z44 1),(R u1 Z44 1)⟩,Z1519,Z2541,Z3645⟩,⟨Z478,Z1831,Z2762,Z3840⟩,⟨Z780,Z2056,Z2906,Z3970⟩,⟨(R u7 Z1139 7),Z2335,(R Z3314 u96 96),(R Z4075 u96 96)⟩⟩,⟨⟨Z178,(R (R Z1574 u27 27) u29 29),(R u83 Z2627 83),Z3696⟩,⟨(R u75 Z574 75),(R u37 Z1873 37),Z2790,Z3878⟩,⟨Z875,(R Z2169 u122 122),Z3052,(R Z3989 u84 84)⟩,⟨Z1195,Z2362,Z3352,Z4108⟩⟩,⟨⟨Z293,Z1726,Z2659,Z3759⟩,⟨Z670,(R u37 Z1912 37),Z2807,(R Z3923 u107 107)⟩,⟨(R u83 Z956 83),Z2232,(R (R Z3181 u58 58) u64 64),Z4008⟩,⟨(R u28 Z1302 28),Z2382,Z3469,Z4125⟩⟩,⟨⟨(R u7 Z340 7),Z1757,Z2685,Z3792⟩,⟨(R u7 Z725 7),(R u101 (R u71 Z1999 71) 101),Z2855,Z3951⟩,⟨(R u93 Z1067 93),Z2267,(R (R (R Z3259 u95 95) u123 123) u125 125),Z4027⟩,⟨(R u28 Z1413 28),(R Z2458 u64 64),Z3569,(R Z4141 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z66 65),Z4161,(R u65 Z66 65),(R u65 Z66 65)⟩,(R u93 Z1532 93),(R Z2567 u58 58),Z3656⟩,⟨Z482,Z1843,Z2767,Z3860⟩,⟨Z797,Z2117,(R u57 Z2919 57),Z3974⟩,⟨(R u83 (R u71 Z1161 71) 83),Z2341,Z3319,Z4079⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),(R u28 Z1611 28),Z2647,Z3712⟩,⟨(R Z598 u92 92),(R u101 Z1889 101),Z2794,Z3882⟩,⟨Z882,(R (R Z2194 u11 11) u41 41),(R (R Z3099 u122 122) u123 123),(R Z3993 u84 84)⟩,⟨Z1200,Z2368,Z3378,Z4112⟩⟩,⟨⟨(R u7 Z316 7),Z1732,Z2663,Z3763⟩,⟨Z681,(R u101 Z1932 101),Z2815,Z3933⟩,⟨(R u28 Z981 28),Z2236,Z3200,Z4012⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),Z2389,Z3510,Z4129⟩⟩,⟨⟨(R u71 Z369 71),(R Z1763 u97 97),(R Z2696 u84 84),Z3823⟩,⟨(R u75 (R u71 Z749 71) 75),Z2023,Z2862,Z3955⟩,⟨Z1098,(R Z2271 u107 107),Z3291,Z4031⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2473,Z3585,(R Z4145 u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z4150,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1512,Z2486,Z3613⟩,⟨Z447,(R (R Z1814 u67 67) u97 97),(R u101 Z2736 101),Z3828⟩,⟨Z771,Z2031,(R Z2883 u64 64),(R Z3960 u84 84)⟩,⟨Z1107,(R u105 (R u101 Z2313 101) 105),Z3298,(R Z4068 u96 96)⟩⟩,⟨⟨⟨Z87,Z4166,Z87,Z87⟩,Z1543,(R (R Z2592 u113 113) u122 122),Z3668⟩,⟨(R Z488 u73 73),Z1863,Z2773,Z3866⟩,⟨(R Z833 u19 19),(R (R Z2142 u41 41) u58 58),(R (R u57 (R Z2929 u41 41) 57) u58 58),Z3979⟩,⟨Z1184,Z2347,Z3328,Z4099⟩⟩,⟨⟨(R Z269 u5 5),(R Z1630 u64 64),Z2652,Z3719⟩,⟨(R u93 Z635 93),(R u101 Z1901 101),Z2799,Z3895⟩,⟨Z907,Z2225,(R u57 Z3106 57),(R Z3998 u84 84)⟩,⟨Z1224,Z2373,Z3386,(R Z4117 u107 107)⟩⟩,⟨⟨(R u71 Z330 71),Z1750,Z2674,Z3782⟩,⟨Z700,Z1957,Z2834,Z3941⟩,⟨Z1036,Z2260,Z3211,(R Z4019 u96 96)⟩,⟨(R u28 Z1406 28),Z2411,Z3525,Z4134⟩⟩⟩,⟨⟨⟨⟨(R u1 Z40 1),Z4154,(R u1 Z40 1),(R u1 Z40 1)⟩,Z1516,(R u57 Z2497 57),Z3620⟩,⟨Z459,Z1823,Z2754,Z3832⟩,⟨Z777,Z2051,Z2900,Z3966⟩,⟨Z1120,Z2330,Z3307,(R Z4072 u96 96)⟩⟩,⟨⟨Z160,(R Z1552 u96 96),(R Z2616 u19 19),Z3689⟩,⟨Z546,Z1868,Z2784,Z3875⟩,⟨Z864,(R u105 Z2152 105),(R u57 Z3010 57),(R Z3985 u84 84)⟩,⟨Z1191,Z2358,Z3337,Z4105⟩⟩,⟨⟨Z287,Z1712,Z2656,Z3752⟩,⟨Z665,(R u37 Z1908 37),Z2804,Z3903⟩,⟨(R Z911 u84 84),Z2229,Z3158,Z4005⟩,⟨Z1288,Z2378,Z3449,Z4122⟩⟩,⟨⟨Z334,Z1754,Z2679,Z3787⟩,⟨(R u7 Z714 7),(R u37 (R u7 Z1974 7) 37),Z2847,Z3948⟩,⟨(R u93 Z1054 93),Z2264,(R Z3233 u64 64),Z4024⟩,⟨(R u28 Z1410 28),Z2437,Z3545,Z4138⟩⟩⟩,⟨⟨⟨⟨(R u65 Z62 65),Z4158,(R u65 Z62 65),(R u65 Z62 65)⟩,Z1520,(R Z2562 u58 58),Z3652⟩,⟨Z479,Z1833,Z2764,Z3854⟩,⟨Z785,Z2058,Z2908,Z3971⟩,⟨(R u7 Z1143 7),Z2336,(R Z3316 u96 96),(R Z4076 u96 96)⟩⟩,⟨⟨Z182,(R (R Z1579 u27 27) u29 29),(R u83 Z2630 83),Z3707⟩,⟨(R u75 Z576 75),(R u37 Z1879 37),Z2791,Z3879⟩,⟨Z877,Z2175,(R u28 Z3072 28),(R Z3990 u84 84)⟩,⟨Z1196,Z2365,Z3353,Z4109⟩⟩,⟨⟨(R u7 Z305 7),Z1727,Z2660,Z3760⟩,⟨Z675,(R u37 Z1913 37),Z2808,Z3927⟩,⟨(R u91 (R u83 Z958 83) 91),Z2233,(R Z3182 u64 64),(R Z4009 u107 107)⟩,⟨(R Z1313 u58 58),Z2383,Z3470,Z4126⟩⟩,⟨⟨(R u7 Z341 7),Z1758,Z2687,Z3806⟩,⟨(R u75 (R u71 Z736 71) 75),(R u101 (R u71 Z2000 71) 101),Z2856,(R Z3952 u107 107)⟩,⟨(R Z1072 u69 69),Z2268,(R (R (R Z3260 u95 95) u123 123) u125 125),Z4028⟩,⟨(R u28 Z1414 28),(R Z2459 u64 64),Z3570,(R Z4142 u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z68 65),Z4162,(R u65 Z68 65),(R u65 Z68 65)⟩,(R u93 Z1533 93),Z2580,Z3658⟩,⟨Z483,Z1844,Z2768,Z3861⟩,⟨Z802,(R (R Z2138 u41 41) u58 58),(R u57 Z2920 57),Z3975⟩,⟨(R u83 (R u71 Z1167 71) 83),Z2342,Z3321,(R Z4087 u107 107)⟩⟩,⟨⟨Z247,(R u28 Z1612 28),Z2648,Z3713⟩,⟨Z599,(R u101 Z1891 101),Z2795,Z3883⟩,⟨Z884,(R Z2195 u11 11),(R (R (R Z3100 u92 92) u122 122) u123 123),(R Z3994 u84 84)⟩,⟨Z1201,Z2369,Z3380,Z4113⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1734,Z2664,Z3775⟩,⟨Z682,(R u101 Z1933 101),Z2817,Z3935⟩,⟨(R u28 Z985 28),Z2237,(R (R Z3205 u122 122) u125 125),Z4013⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2392,Z3515,Z4130⟩⟩,⟨⟨Z386,Z1765,(R Z2698 u84 84),Z3824⟩,⟨Z758,Z2025,Z2871,Z3956⟩,⟨Z1099,(R Z2299 u41 41),Z3292,Z4032⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2475,Z3587,(R Z4146 u107 107)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
