import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2472376 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 139101174472885) (lf 1076488969238724782) (lf 1695784)) (node (lf 29139004465171) (lf 745539) (lf 141304224751809) (lf 15033172047)) (node (lf 53328528777233) (lf 12765696389844770185242) (lf 3547567) (lf 53328528777233)) (node (lf 103915460059301) (lf 1892455) (lf 3416479) (lf 103915460059301))) (node (node (lf 13221798021) (lf 1441187619047702576) (lf 811059) (lf 15302230116)) (node (lf 1294488) (lf 14832738501) (lf 3547567) (lf 16912449622)) (node (lf 106113677893777) (lf 139103322218653) (lf 3342667) (lf 106113677893777)) (node (lf 1958063) (lf 57731139051561) (lf 12080021511) (lf 1958063))) (node (node (lf 109960827576452) (lf 55530236715013) (lf 68727732019293) (lf 139650057355316)) (node (lf 85835946946058649289785356) (lf 6510223437) (lf 3473689) (lf 139654889193596)) (node (lf 55528894275619) (lf 139652943691934) (lf 3473761) (lf 55528894275619)) (node (lf 33538661720085) (lf 1941613) (lf 10201096216) (lf 33538661720085))) (node (node (lf 1695903) (lf 15436726471) (lf 69826438225983) (lf 15301640259)) (node (lf 4228112411) (lf 1540295950055694406) (lf 3309867) (lf 4228112411)) (node (lf 1892515) (lf 7181475939) (lf 3178861) (lf 1892515)) (node (lf 35738221977629) (lf 1135037413930598604) (lf 109961632350236) (lf 35738221977629)))) (node (node (node (lf 1409359877) (lf 103915996946589) (lf 7449976881) (lf 15435874344)) (node (lf 86321931657349) (lf 1925325) (lf 1157564758855778496) (lf 15435874383)) (node (lf 53330676293657) (lf 68725718605853) (lf 3227975) (lf 53330676293657)) (node (lf 130304812884133) (lf 13208400242012188368966) (lf 3539325) (lf 130304812884133))) (node (node (lf 1122313) (lf 1441187618913386528) (lf 141303956185305) (lf 17047060606)) (node (lf 153933775577108) (lf 1695823) (lf 3244301) (lf 16644833376)) (node (lf 123705863905425) (lf 139103053652125) (lf 3408215) (lf 123705863905425)) (node (lf 4362477615) (lf 136904835915977) (lf 704519) (lf 4362477615))) (node (node (lf 95117487743109) (lf 15369576645) (lf 1711436586065559612) (lf 13893107776)) (node (lf 88521223397517) (lf 6510223377) (lf 3391773) (lf 88521223397517)) (node (lf 55528894275589) (lf 53332555735073) (lf 3375461) (lf 55528894275589)) (node (lf 11363464594523139899412) (lf 8389501029) (lf 10201251864) (lf 11363464594523139899412))) (node (node (lf 2214731785) (lf 12101532530700077023300) (lf 14093884496544365527102) (lf 17046683715)) (node (lf 14966595743) (lf 15101272265) (lf 3473717) (lf 14966595743)) (node (lf 1333122667527872548) (lf 59930162274341) (lf 3408241) (lf 1333122667527872548)) (node (lf 12953559221) (lf 1957999) (lf 123155772080156) (lf 12953559221)))) (node (node (node (lf 4630618117) (lf 69823350956079) (lf 1657385143260479536) (lf 12081004596)) (node (lf 10268876933) (lf 5436448837) (lf 3195139) (lf 16912449615)) (node (lf 106113677910173) (lf 68725718491165) (lf 3424585) (lf 106113677910173)) (node (lf 8707709974640019669132) (lf 7047274597) (lf 3441023) (lf 8707709974640019669132))) (node (node (lf 40133852274697) (lf 140750441906336) (lf 16712007896) (lf 12080242740)) (node (lf 14563877013) (lf 909391) (lf 3244303) (lf 16644866148)) (node (lf 1335331) (lf 69825498701915) (lf 3539287) (lf 1335331)) (node (lf 4362477585) (lf 136355080093896) (lf 2031623) (lf 4362477585))) (node (node (lf 112711552966797) (lf 13758931077) (lf 140754468831452) (lf 126456722931776)) (node (lf 8117288054694580748428) (lf 1008921229322190992) (lf 3391779) (lf 8117288054694580748428)) (node (lf 125906229436579) (lf 12986944728738600452128) (lf 3506533) (lf 125906229436579)) (node (lf 12148048020) (lf 13429788191944845590604) (lf 16644243480) (lf 12148048020))) (node (node (lf 11879456905) (lf 8560262142083443769540) (lf 17114710238) (lf 123158724870216)) (node (lf 1318945) (lf 14564270233) (lf 3277119) (lf 1318945)) (node (lf 163834346455083) (lf 13134568226422339960868) (lf 3506545) (lf 163834346455083)) (node (lf 12685058221) (lf 7449927727) (lf 138548935098396) (lf 12685058221)))) (node (node (node (lf 13221568645) (lf 1581121) (lf 974947) (lf 1409103)) (node (lf 12147990677) (lf 7315628109) (lf 3350935) (lf 15033172054)) (node (lf 123708011454623) (lf 16980386013) (lf 3162443) (lf 123708011454623)) (node (lf 1450159) (lf 7047274537) (lf 10200743943) (lf 1450159))) (node (node (lf 84122371432581) (lf 581699) (lf 8389615707) (lf 125356405981236)) (node (lf 1270064574955216914) (lf 1958095) (lf 3457297) (lf 138553901154406)) (node (lf 1400995) (lf 69825364451415) (lf 3318163) (lf 1400995)) (node (lf 105564995960976) (lf 16040960235) (lf 10200875032) (lf 105564995960976))) (node (node (lf 9961593105864873607174) (lf 98530627489893313900199942) (lf 139104060407996) (lf 13422362691)) (node (lf 8117414157133615890572) (lf 1810629) (lf 3424553) (lf 8117414157133615890572)) (node (lf 125906229436549) (lf 141302345375905) (lf 3424615) (lf 125906229436549)) (node (lf 12617859226) (lf 139104127590605) (lf 11544002588) (lf 12617859226))) (node (node (lf 7674638256168252833928) (lf 8560262142083443753096) (lf 141304358969569) (lf 138551887888456)) (node (lf 53330676293663) (lf 136903761928345) (lf 3440961) (lf 53330676293663)) (node (lf 15772000427) (lf 129757943210148) (lf 3187075) (lf 15772000427)) (node (lf 16980091053) (lf 110621361574202983892762670) (lf 12885426216) (lf 16980091053))))) (node (node (node (node (lf 1335429) (lf 106115557073053) (lf 1144045712696787118) (lf 704552)) (node (lf 29139004497941) (lf 876635) (lf 141304224555201) (lf 15034081376)) (node (lf 53330676293661) (lf 1810525) (lf 3178821) (lf 53330676293661)) (node (lf 95119232770189) (lf 108203214782563847118798918) (lf 3441021) (lf 95119232770189))) (node (node (lf 7231862348606289805445) (lf 1441187619047702560) (lf 8523800679) (lf 15436447846)) (node (lf 1253401) (lf 15906480325) (lf 3383707) (lf 17046683734)) (node (lf 123705863938193) (lf 16980353229) (lf 3457357) (lf 123705863938193)) (node (lf 1450033) (lf 7047028777) (lf 12885426183) (lf 1450033))) (node (node (lf 1207006482650996740) (lf 11953832472922519257092) (lf 68726792364093) (lf 12885450816)) (node (lf 85837127537679366701088780) (lf 6510223433) (lf 3490073) (lf 85837127537679366701088780)) (node (lf 29139809902597) (lf 1843297) (lf 3490145) (lf 29139809902597)) (node (lf 1387141674136125476) (lf 7315742821) (lf 109961363914776) (lf 1387141674136125476))) (node (node (lf 1695919) (lf 1646665) (lf 14093884496544902529118) (lf 15435874371)) (node (lf 6375858207) (lf 188024407965783) (lf 3178801) (lf 6375858207)) (node (lf 1892527) (lf 6778806307) (lf 3211631) (lf 1892527)) (node (lf 68723839311925) (lf 1135037413930598572) (lf 10469629980) (lf 68723839311925)))) (node (node (node (lf 2483101701) (lf 139100905971885) (lf 7449747505) (lf 2031656)) (node (lf 99516339658901) (lf 1925327) (lf 1157563659344150720) (lf 15436734566)) (node (lf 53330676293649) (lf 68725987057741) (lf 3342663) (lf 53330676293649)) (node (lf 8707709976289488486564) (lf 16040927463) (lf 3359103) (lf 8707709976289488486564))) (node (node (lf 22541666164741) (lf 141300197630113) (lf 140754200363224) (lf 105565196386356)) (node (lf 153933305774088) (lf 663631) (lf 3326221) (lf 138553498501216)) (node (lf 123708011454609) (lf 1135030266232406172) (lf 3424599) (lf 123708011454609)) (node (lf 35737416572945) (lf 136904835899593) (lf 15033171975) (lf 35737416572945))) (node (node (lf 95118293082253) (lf 13490495621) (lf 14020088513050138345532) (lf 12885606464)) (node (lf 121506840682651) (lf 101553310987325458780586000) (lf 3490077) (lf 121506840682651)) (node (lf 10773348921001831055364) (lf 1585320401457348688) (lf 3391845) (lf 10773348921001831055364)) (node (lf 1387141674136010772) (lf 7315693645) (lf 123155503644696) (lf 1387141674136010772))) (node (node (lf 82209907429036952849055752) (lf 12101532526851584983048) (lf 14093884494345342271550) (lf 13422420040)) (node (lf 1302683) (lf 16711950553) (lf 3506485) (lf 1302683)) (node (lf 1333122667058069512) (lf 13134568226422340206660) (lf 3441009) (lf 1333122667058069512)) (node (lf 12953559213) (lf 7449960551) (lf 125354795368476) (lf 12953559213)))) (node (node (node (lf 4630683653) (lf 69823350956063) (lf 1657385142991847472) (lf 12886310976)) (node (lf 12147957909) (lf 6241787981) (lf 3227907) (lf 16913129596)) (node (lf 123705863954589) (lf 12839366271999406604316) (lf 3457353) (lf 123705863954589)) (node (lf 8707709976289488437388) (lf 57731273498697) (lf 3473791) (lf 8707709976289488437388))) (node (node (lf 40134926016521) (lf 1153027620096835744) (lf 140754200363224) (lf 13893009460)) (node (lf 14563942553) (lf 1712335) (lf 3260687) (lf 138553766936676)) (node (lf 10699552943005631807523) (lf 69825498701911) (lf 3359067) (lf 10699552943005631807523)) (node (lf 11215908654132681310224) (lf 136355080077512) (lf 16912449543) (lf 11215908654132681310224))) (node (node (lf 647185) (lf 15369543813) (lf 140754468831420) (lf 16644571200)) (node (lf 8117414157133615939732) (lf 1810649) (lf 3178789) (lf 8117414157133615939732)) (node (lf 99517413499013) (lf 1585320401457250336) (lf 3539301) (lf 99517413499013)) (node (lf 103366241058964) (lf 139104127639781) (lf 138548666662936) (lf 103366241058964))) (node (node (lf 14026940553) (lf 7969930299079227113608) (lf 141304359002361) (lf 125357748158536)) (node (lf 35736342749213) (lf 16711884953) (lf 3350935) (lf 35736342749213)) (node (lf 11745468587) (lf 130307766132933) (lf 3539313) (lf 11745468587)) (node (lf 12685058205) (lf 8523735087) (lf 139648446742556) (lf 12685058205)))) (node (node (node (lf 10000375941) (lf 35738356260913) (lf 974899) (lf 1695916)) (node (lf 12147925125) (lf 6241755149) (lf 3449251) (lf 15301640278)) (node (lf 88521223381137) (lf 15101304989) (lf 3195211) (lf 88521223381137)) (node (lf 16040468655) (lf 57731273269289) (lf 10469212167) (lf 16040468655))) (node (node (lf 110511187370117) (lf 811075) (lf 8523833451) (lf 126455917625396)) (node (lf 10671595675) (lf 1712209) (lf 3375385) (lf 139653412798566)) (node (lf 1351717) (lf 69825364418591) (lf 3375457) (lf 1351717)) (node (lf 3557187619) (lf 15906726059) (lf 11543969816) (lf 3557187619))) (node (node (lf 1302673) (lf 98531217785703672605851654) (lf 2089087) (lf 1695811)) (node (lf 1302559) (lf 1613973) (lf 3457321) (lf 1302559)) (node (lf 810742502000967812) (lf 8302034753247350751392) (lf 3457383) (lf 810742502000967812)) (node (lf 12617859226) (lf 139104127590573) (lf 98966515908636) (lf 12617859226))) (node (node (lf 1812111379) (lf 647245) (lf 141304358969537) (lf 139651399532616)) (node (lf 35736342732825) (lf 1117015867454455960) (lf 3473729) (lf 35736342732825)) (node (lf 1053937981860438178) (lf 127558718357668) (lf 3219847) (lf 1053937981860438178)) (node (lf 16980091037) (lf 140203773485287) (lf 548904) (lf 16980091037))))) (node (node (node (node (lf 1327236) (lf 139101174472877) (lf 1144045712428351662) (lf 15033172008)) (node (lf 29138736029701) (lf 12175328519692063703106) (lf 141303956119745) (lf 15301640271)) (node (lf 35736342700049) (lf 68725987057755) (lf 3195205) (lf 35736342700049)) (node (lf 130303739125925) (lf 13208400242012188368994) (lf 3473789) (lf 130303739125925))) (node (node (lf 73735) (lf 11806208975238779502624) (lf 8523800663) (lf 2031788)) (node (lf 1261025489527668744) (lf 15906611405) (lf 3211529) (lf 125359358771296)) (node (lf 123708011454621) (lf 14832738461) (lf 3178833) (lf 123708011454621)) (node (lf 35737416622121) (lf 136904835916005) (lf 13422362631) (lf 35737416622121))) (node (node (lf 1207006483456303108) (lf 11953940561512599404548) (lf 1711436586065690716) (lf 109964048269376)) (node (lf 85837127663781805736280084) (lf 53331750363153) (lf 3522841) (lf 85837127663781805736280084)) (node (lf 55528894308389) (lf 53332690051153) (lf 3514795) (lf 55528894308389)) (node (lf 1387141674136125460) (lf 8389501035) (lf 10201194520) (lf 1387141674136125460))) (node (node (lf 113261375897744) (lf 44535120453701) (lf 14093884496544902529086) (lf 2031683)) (node (lf 10805829787) (lf 188024407908422) (lf 3391797) (lf 10805829787)) (node (lf 15436464290) (lf 7181492323) (lf 3285391) (lf 15436464290)) (node (lf 68723839311901) (lf 1067481769849749676) (lf 13892812828) (lf 68723839311901)))) (node (node (node (lf 4630585349) (lf 139100905906333) (lf 7315529777) (lf 16912449576)) (node (lf 10537345173) (lf 15705161932) (lf 3162371) (lf 2031695)) (node (lf 87046200935750735069642768) (lf 53332555702301) (lf 3375433) (lf 87046200935750735069642768)) (node (lf 8707655931444491223180) (lf 130857454854342) (lf 3383707) (lf 8707655931444491223180))) (node (node (lf 40133852209157) (lf 106115489988768) (lf 17181909224) (lf 12080144436)) (node (lf 153933775577096) (lf 647239) (lf 3162383) (lf 139653010145376)) (node (lf 8265006124671624773776) (lf 1826911) (lf 3473751) (lf 8265006124671624773776)) (node (lf 4362477609) (lf 136355080093924) (lf 15301640199) (lf 4362477609))) (node (node (lf 112710479126669) (lf 125907571875973) (lf 1711436585126035516) (lf 123158187999296)) (node (lf 103914386186389) (lf 123709085556937) (lf 3522845) (lf 103914386186389)) (node (lf 99517413499043) (lf 12986944728738600452128) (lf 3424613) (lf 99517413499043)) (node (lf 12617949348) (lf 8389501005) (lf 125354526933016) (lf 12617949348))) (node (node (lf 9731940489) (lf 12101532530700077023240) (lf 17181958382) (lf 13893173320)) (node (lf 14966579355) (lf 15101272217) (lf 3522869) (lf 14966579355)) (node (lf 1333122667527872520) (lf 13134568226422340206628) (lf 3457393) (lf 1333122667527872520)) (node (lf 12953559197) (lf 8523735147) (lf 126454307012636) (lf 12953559197)))) (node (node (node (lf 4630814725) (lf 1432179870104141854) (lf 1657384043480219696) (lf 1409091)) (node (lf 99516339626117) (lf 7315529805) (lf 3252619) (lf 17046683727)) (node (lf 106113677910169) (lf 12839492372788972978204) (lf 3490121) (lf 106113677910169)) (node (lf 7449485359) (lf 57731273498665) (lf 3506559) (lf 7449485359))) (node (node (lf 40134926082057) (lf 140750441808032) (lf 8523849851) (lf 12080300084)) (node (lf 972865490711117960) (lf 1695943) (lf 3293455) (lf 139653278580836)) (node (lf 1351843) (lf 53332690001951) (lf 3490139) (lf 1351843)) (node (lf 106114751783085) (lf 1925227) (lf 17046683655) (lf 106114751783085))) (node (node (lf 647199) (lf 1630279) (lf 140754468700348) (lf 138551351017536)) (node (lf 8117414157133615939724) (lf 1777861) (lf 3375401) (lf 8117414157133615939724)) (node (lf 125906229502117) (lf 1585320401323032608) (lf 3359079) (lf 125906229502117)) (node (lf 1540266) (lf 130307900350637) (lf 139648178307096) (lf 1540266))) (node (node (lf 11879587985) (lf 8560262138234951729288) (lf 141304359002337) (lf 126457259802696)) (node (lf 35736342749209) (lf 136904298930377) (lf 3375425) (lf 35736342749209)) (node (lf 11611234467) (lf 128108474179749) (lf 3252619) (lf 11611234467)) (node (lf 16980091061) (lf 69826438324327) (lf 1409064) (lf 16980091061)))) (node (node (node (lf 13221601413) (lf 35738356260897) (lf 1007715) (lf 1409110)) (node (lf 810733705035423876) (lf 100344827939109294114897932) (lf 3482023) (lf 15435874390)) (node (lf 106113677893785) (lf 139103322218701) (lf 3244363) (lf 106113677893785)) (node (lf 1433771) (lf 7047258185) (lf 327687) (lf 1433771))) (node (node (lf 110511187435657) (lf 1613893) (lf 8523833435) (lf 16644472884)) (node (lf 10604478619) (lf 53331750395977) (lf 3408153) (lf 16913465468)) (node (lf 29139809902627) (lf 140202833862815) (lf 3408225) (lf 29139809902627)) (node (lf 3557187603) (lf 16040943787) (lf 98966247473176) (lf 3557187603))) (node (node (lf 1433745) (lf 98531217821735768159698950) (lf 69826975227999) (lf 704579)) (node (lf 4228128799) (lf 120960776175764) (lf 3506473) (lf 4228128799)) (node (lf 1026915284114751620) (lf 9445746396616225063072) (lf 3506535) (lf 1026915284114751620)) (node (lf 1392794) (lf 130307497500845) (lf 105563585773596) (lf 1392794))) (node (node (lf 1220629) (lf 745551) (lf 141304358772929) (lf 704591)) (node (lf 53328528777241) (lf 6376104027) (lf 3506497) (lf 53328528777241)) (node (lf 97318390292645) (lf 129757741613220) (lf 3375485) (lf 97318390292645)) (node (lf 106115557138605) (lf 140203773452463) (lf 13422362664) (lf 106115557138605))))) (node (node (node (node (lf 872488965) (lf 139101174472861) (lf 7449976913) (lf 15301640232)) (node (lf 29139004465157) (lf 1695949) (lf 1157564759124213952) (lf 15302516836)) (node (lf 53328528744465) (lf 53332555816989) (lf 3227973) (lf 53328528744465)) (node (lf 130303739125901) (lf 13208400238713586335814) (lf 3506557) (lf 130303739125901))) (node (node (lf 581639) (lf 1441187619047604256) (lf 7986798679) (lf 16912842876)) (node (lf 1261025489527668744) (lf 8707854109071898083468) (lf 3178765) (lf 126458870415456)) (node (lf 106113677861009) (lf 16980353181) (lf 3359063) (lf 106113677861009)) (node (lf 3288719401) (lf 128108608659657) (lf 1695751) (lf 3288719401))) (node (node (lf 86321394720901) (lf 125907840344261) (lf 1711436586065690684) (lf 12885549120)) (node (lf 85837127663781805736230924) (lf 5436416017) (lf 3195163) (lf 85837127663781805736230924)) (node (lf 55528088969221) (lf 53332690051105) (lf 3539297) (lf 55528088969221)) (node (lf 1387137825643986964) (lf 68726792478821) (lf 13892780056) (lf 1387137825643986964))) (node (node (lf 1187857) (lf 44535120453641) (lf 14093884496544902398014) (lf 16912449603)) (node (lf 1319071) (lf 1540295950055694406) (lf 3424565) (lf 1319071)) (node (lf 1333091880732491784) (lf 1876069) (lf 3375473) (lf 1333091880732491784)) (node (lf 68723570810909) (lf 1135037413527748780) (lf 10469687324) (lf 68723570810909)))) (node (node (node (lf 2483134469) (lf 9298023808193998979228) (lf 1657385143260479568) (lf 17046683688)) (node (lf 99516071190661) (lf 1679437) (lf 3187075) (lf 2031823)) (node (lf 88521357631641) (lf 68725987057693) (lf 3408201) (lf 88521357631641)) (node (lf 8707709976289488486540) (lf 1908841) (lf 3408255) (lf 8707709976289488486540))) (node (node (lf 22541666230281) (lf 140750441906352) (lf 17181909208) (lf 109963242962996)) (node (lf 1261025489527668744) (lf 778319) (lf 3211535) (lf 126459138850916)) (node (lf 8265006124671624741008) (lf 53332690034775) (lf 3490135) (lf 8265006124671624741008)) (node (lf 3288670225) (lf 128108541542600) (lf 15435874311) (lf 3288670225))) (node (node (lf 95118293049477) (lf 15369609413) (lf 141304224653501) (lf 125357211287616)) (node (lf 6936696433977169445004) (lf 123709085556881) (lf 3178785) (lf 6936696433977169445004)) (node (lf 125905692565667) (lf 1585320401457348640) (lf 3457381) (lf 125905692565667)) (node (lf 12617949332) (lf 68726792429645) (lf 126454038577176) (lf 12617949332))) (node (node (lf 10805715081) (lf 12101532530700077006856) (lf 17181958366) (lf 13422477384)) (node (lf 1826975) (lf 16711885001) (lf 3244351) (lf 1826975)) (node (lf 10920940892388331913224) (lf 13134550210374361710628) (lf 3482023) (lf 10920940892388331913224)) (node (lf 16980123837) (lf 8523735143) (lf 16644276252) (lf 16980123837)))) (node (node (node (lf 11074084997) (lf 1432213954964602910) (lf 1007735) (lf 13423181896)) (node (lf 10537312389) (lf 7315497029) (lf 3285391) (lf 17047347326)) (node (lf 123705863954585) (lf 15101305037) (lf 3539273) (lf 123705863954585)) (node (lf 7449600047) (lf 7047274569) (lf 3539327) (lf 7449600047))) (node (node (lf 79791760605864921497911300) (lf 565315) (lf 8389615723) (lf 123157382692916)) (node (lf 1269787) (lf 1827023) (lf 3326223) (lf 16644882534)) (node (lf 11476967587) (lf 69825498701855) (lf 3277149) (lf 11476967587)) (node (lf 106114751766673) (lf 7449976939) (lf 85772107743256) (lf 106114751766673))) (node (node (lf 647215) (lf 56630687899719) (lf 1153060608667254972) (lf 139650862661696)) (node (lf 8117414155484147122316) (lf 1777813) (lf 3408169) (lf 8117414155484147122316)) (node (lf 125905692565637) (lf 141302345474257) (lf 3408231) (lf 125905692565637)) (node (lf 1540250) (lf 139104127639725) (lf 10469310492) (lf 1540250))) (node (node (lf 14027071633) (lf 8560262142083443769480) (lf 141304359002305) (lf 16644636744)) (node (lf 53328528793625) (lf 136904298930329) (lf 3408193) (lf 53328528793625)) (node (lf 129204227498147) (lf 129757943210180) (lf 3449251) (lf 129204227498147)) (node (lf 12684992669) (lf 69826438324271) (lf 12080021544) (lf 12684992669)))) (node (node (node (lf 11074183301) (lf 35738356162593) (lf 1007667) (lf 15033794656)) (node (lf 1302681) (lf 14832771277) (lf 3514795) (lf 2031702)) (node (lf 123705863938201) (lf 123709890863261) (lf 3260747) (lf 123705863938201)) (node (lf 16040452267) (lf 7047258153) (lf 1409031) (lf 16040452267))) (node (node (lf 83572548509828) (lf 55530505183301) (lf 2072701) (lf 138550545711156)) (node (lf 1286173) (lf 5436448841) (lf 3424537) (lf 17047683198)) (node (lf 55528088969251) (lf 123160269275294) (lf 3440993) (lf 55528088969251)) (node (lf 1482805) (lf 130857723322538) (lf 105563317338136) (lf 1482805))) (node (node (lf 1695889) (lf 13826064583) (lf 69826975096895) (lf 15033172035)) (node (lf 6375612447) (lf 65427317907527) (lf 3522857) (lf 6375612447)) (node (lf 1433763) (lf 6913040483) (lf 3539303) (lf 1433763)) (node (lf 1548349) (lf 139104127393965) (lf 10469531676) (lf 1548349))) (node (node (lf 29138736029715) (lf 876623) (lf 141304224751841) (lf 1695830)) (node (lf 35736342732817) (lf 6241869851) (lf 3522881) (lf 35736342732817)) (node (lf 97318390292621) (lf 1062977070777794724) (lf 3391869) (lf 97318390292621)) (node (lf 106115557138589) (lf 1144045712696983758) (lf 647208) (lf 106115557138589))))))
set_option maxRecDepth 65536 in
private def p2472376 : Prog := (q (q (q (q (q (q (q (q (q (q (q (w 0x1b0e183832f069d 0x1b16160830d06a9 0x1b1e091811300c9 0x138e256857909c5) (w 0x139a364c58109c9 0xc6422846cb8936 0x124c2ba851c8d9b 0xa32367c001050a)) (q (w 0x128427f46d18646 0x1b562b7854e8da7 0x1b661b686d789d2 0x124e00084950925) (w 0x155224ac57709f1 0x1b762a486db8b1a 0x15fa36fc2f3085d 0x1b8e27b86e18b02))) (q (q (w 0x160a372c58109ed 0x4ac03246e78d96 0xc3c1a746e98232 0x16424c84b68dd7) (w 0x64a25bc50b0933 0x2640e9450b8096 0x4a609480648ddb 0x139627285810979)) (q (w 0x13d2276c4a109d9 0xf0422946ef8b1a 0x1bce1ec828c8de3 0x164437ac5770a55) (w 0x1be619384588def 0x13fc23184a10b2d 0x5440ac800489ff 0x1bf607d82288df7)))) (q (q (q (w 0xb8a37fc333069d 0x12251c4a30a4e 0x15dc2c84701803e 0x16342c547038ab2) (w 0x1c1e0fa81ce8e0b 0x1bec0e647098126 0x1c3637d81d08e17 0x7d40e6470f8126)) (q (w 0x15dc2ac47118df6 0x162e377858a8ab3 0x159a377c1550399 0x1b842b447138e0a) (w 0x1c5e16d837c8e2b 0x15fe2bf85810a79 0xbcc2184719869e 0x150e2a285428e37))) (q (q (w 0x1b8c114471d89fa 0x1c861d2842c8e3f 0x1b42391c32708a9 0x1b46229845507ae) (w 0x146a392c2d506f5 0x16414284af0af6 0x1ca61f883eb0e4f 0x1c02395c58d0acd)) (q (w 0x7340e78701826a 0x1cbe07680bc8e5b 0x10aa398c7050a75 0xf4c3794733874a) (w 0x18fc240863c8de7 0x15dc2a647358c56 0x1cde36484f68a9b 0x114a39cc3ab0861))))) (q (q (q (q (w 0x1b942a5473b87b6 0x131e2bd84c68dcb 0x152a39ec49b0a7d 0x1cfe2b4854b8b02) (w 0x13323a0c24906f5 0xad413b44cd8942 0x127427447438566 0x1d1e23b846c8e8b)) (q (w 0xb423a4c56f0b09 0x1d0c13a8277048e 0xa8c1508450848f 0xb4639b81ca84ef) (w 0x1604264474b8452 0x1d360f186268993 0x10aa3a7c1e30ba5 0x1cac2aa475188e6))) (q (q (w 0x1cae1af836e8aab 0x17cc2ec84750da1 0x1152368c5e90be2 0xd72103c327040e) (w 0x7ec22a42cd859a 0x39607281d68ea7 0x11523aac33308cd 0x127c265475788e6)) (q (w 0x146e28d82848997 0x103a3acc47708a5 0x9241bb475b87de 0x1d7e0b981d48ebb) (w 0x1d7c03280bb03ad 0x1d8e20f84488ec3 0x1d9631e81450d61 0x107c1b786d70385)))) (q (q (q (w 0x107c2334767883a 0x105c23447698836 0x67c0ea446988d6 0x160a235c3b90806) (w 0x10d4223476b8aee 0x6c416484148edb 0x1dc61af836c8edf 0x1dce1f7833308d1)) (q (w 0x123e24785190509 0x66e03a819b00c9 0x70a28cc1ef08a9 0x27c03247758276) (w 0x1de61d387408eef 0x1dee0ab814f0009 0x1df6259856509e1 0x149a10bc059042e))) (q (q (w 0x1c7c22345278b1a 0x3ac05e477f8212 0x1074223478183ba 0x5142fa478386da) (w 0x9b23c2c38f06e2 0x4a23c3c3a30586 0x5e40c84117822e 0x10741b6412983f2)) (q (w 0x12742c1854f0896 0x126e27384e90936 0x130a3c4c495097d 0x1440c9478b8a8a) (w 0xa1424b851e8f1b 0xdf228fc537092f 0x120422b478f849e 0xbdc2174791840a)))))) (q (q (q (q (q (w 0x1e5601a80ae8f27 0x1d2a3cbc3ab0855 0x3f43ca4799835a 0x1e7617c84308f37) (w 0x1e7e26d856f0981 0xd40b787a1815e 0x147414247a3835a 0x1e9616183548a3b)) (q (w 0x13623d3c4950a21 0x5bc1138495892a 0x1eae23f86ac8f53 0x130c0b6849f09b9) (w 0x130e2bb84d8893f 0x10b226cc49502dd 0x127426d47ad8902 0x1ebe0288190893b))) (q (q (w 0x73a3d8c3a90855 0x24c0e747b38132 0x1ede1af83828f6b 0x139405747b984ae) (w 0x1ef6364850e8f77 0x1312257c4af00b1 0x15dc25f44a18942 0x13161e48446897f)) (q (w 0x153a3dfc1fd0399 0x138c02c454f8e92 0x6d403241b38366 0x1c5420a44e3836e) (w 0x136a3e0c4470e93 0xf041be44db8e8a 0xd4161826e8e8b 0x1f162a7836c8f87)))) (q (q (q (w 0x112e20f84210896 0xb723e3c2c504d9 0x7123e4c31b05d2 0x8a23e5c0af09ca) (w 0x5ba3e6c0ad0f12 0x10ba3e7c145073e 0x7c40e947d1890e 0xa1629082848fa7)) (q (w 0x195a290c0830f95 0xc3c22447d583c6 0x1f6617d82dc8faf 0x14aa3edc6db09a9) (w 0x149c286452b8e7a 0x9a43eec2e10e7b 0x141e2ba85068fbf 0x12362bc848d0001))) (q (q (w 0x1f86025811b01b1 0xb823f1c43508cd 0xef40bd47e5865e 0x139c3b584488fcf) (w 0x1dae161841489cf 0x139a3f4c23d04e1 0x9543f444e7886a 0x1fae26d81688fd3)) (q (w 0x1882119c0f10465 0x5cc0ec47ed828a 0x12ce2b284b28fdf 0x11222b2c77d00b1) (w 0x15e4267477d886a 0x99417044cf895a 0x133c02c47f18696 0xcec19c8726899f))))) (q (q (q (q (w 0x1fd60ba80048fe7 0x1fde2dc81450b99 0x7dc3fcc17903a9 0x1ff637381ca8ff7) (w 0xa323ffc4bd0151 0x752400c3dd07aa 0x2016002880382ea 0x13c00248078112)) (q (w 0x202e210836c9013 0x11c23b0c1f70ec1 0xfa41c2480d865a 0x62e0bb818a901f) (w 0x10541f681af0e4d 0x12440004811881e 0x6bc2b282148003 0x69c231841101c6))) (q (q (w 0x124a248c4650822 0x15960de81bb0286 0xe12259c4b300b1 0x1f9a409c3ef06be) (w 0xadc19f47e7833e 0xd0615b8340867f 0x100a202c2b90809 0xae41ff44038572)) (q (w 0x100615c840087ff 0xb2a0cdc2b90335 0x9c12c42cb8556 0x96e013825a84b3) (w 0xda12ec02704b9 0x8dc1214037804a 0x91611b82448487 0x4a21fcc2b107f1)))) (q (q (q (w 0xae4235412987ae 0x1e8e1d187a288d7 0x162258c4b100b1 0x12d402c44ad895a) (w 0x1ae25c806a80b3 0xa72099c4d10265 0x14d4180429d8a46 0x16342998300896b)) (q (w 0x12e62b785128603 0x15b2268c56f0ab5 0x15bc03545138ade 0xa762b7829c80d7) (w 0x14ba28ac5450a29 0x151425a45238a8a 0x4ce2c08132896b 0x137a288c5770a21))) (q (q (w 0x15e425644df8a02 0x14062bd8504895b 0x146a000c57b0001 0x15d428445058af6) (w 0x16629c80588a13 0x962255c4f30955 0x8e412d42598472 0x97611c825c84b7)) (q (w 0x96a12cc2ad04b1 0xab412e425b855a 0x97e15a825e84bb 0x1b42130c2b504c1) (w 0x5e414644f38bca 0xf3c0a5451b8c92 0x123424984d30a3a 0x175c0a285ea8297))))))) (q (q (q (q (q (q (w 0xc4421b851c89a7 0x14be22684470612 0x14ce03280bb03b1 0x14ca29ac3c90c0d) (w 0x6d60f581b5036e 0x14ce0dd81bd0925 0x61e0c381850045 0x94c01083e10325)) (q (w 0x8b404f84e28327 0xfec1df43e183d6 0x6a41e287268a73 0x156e3c480ae8a8b) (w 0x12de15684b704b9 0x15b620a84c30ad5 0x15be240847f0c99 0x1c9a2bac0350f0d))) (q (q (w 0x12e426045778582 0x15ee0a681cc8af3 0x122c0c7a704dd 0x15e40574095812a) (w 0x1b4610284548b1b 0x205624084730cad 0x205e01a83a302dd 0x206619883370e4d)) (q (w 0x96a40dc5110ad5 0x119212dc4b10a12 0x1d5240ec42307de 0x9541344755884a) (w 0xfa41bb838d047a 0x144c20a84130782 0xfb4282481f8972 0x8842c5881c9043)))) (q (q (q (w 0x1bde37b82e08b17 0x684201482388c6 0xe941bc4403871a 0x1cfe39f8410904b) (w 0x12ea413c54b06d9 0x12540b448298a4e 0x42407d85e89057 0x20be319828c905b)) (q (w 0x5b2418c3d907a6 0x152c287483389be 0xd7c1ca836c906b 0x1e863d087ce906f) (w 0x20e610882130961 0x20ee27a870508d1 0xa3241ec3e90719 0xfa4236483f8c92))) (q (q (w 0x210e39b81c29083 0x1042422c3d308b1 0x109434f48478e26 0xf0c1b0836c9093) (w 0xfbc21184628787 0x21361d484309097 0x2132427c2f50f2d 0xcdc25b484d85ea)) (q (w 0x214e300828c90a3 0x105420882c11041 0xac415784629043 0x37406f846690ab) (w 0x21661ed845890af 0xd4a42dc6290d6a 0x104a42ec2ab055e 0x2b242fc2ab0562))))) (q (q (q (q (w 0xd40b54861804a 0x208416484ae90c7 0x4ec0b44821882a 0x219e080835490cb) (w 0x184a09fc13f06d9 0x4241114869835a 0x21b6349828c90d7 0x5ba1fcc56307f1)) (q (w 0x12c20a3c02b028e 0x149c1724563820a 0x19842d6872690df 0xd8c09f48718d0a) (w 0xaac158840e827f 0x21d61e6844490e7 0x21de0ff81fd0bb1 0x187a189c51f0625))) (q (q (w 0x8a228fc5e90412 0x1efa43cc1ab020a 0x844110487b82aa 0x84c11141a5834a) (w 0x21f60d2872701ea 0x21fe2cd85df0e4d 0xd8e28e83630925 0x21f2440c0f70159)) (q (w 0x6dc285487d90f2 0x142e0a68004836f 0x22160e6888382a6 0x221e31783a90c75) (w 0x142a444c47b0461 0x11ec216488b803e 0x6bc1f78850911b 0x1054207834b034e)))) (q (q (q (w 0x144428985430f0e 0x11142c185850b0e 0xb8a428c2c30746 0xb04394488f8666) (w 0x1ca620a84110592 0x221237ec1ad0df9 0x206c13648918412 0x224e15582ad10be)) (q (w 0x184244ac479109d 0x10c244bc5db0406 0x73a44cc3ab05ea 0x1b9c0e141ff83fe) (w 0xf240a286e7888e 0x111c38a840e9137 0x10941998462913b 0x1b542c28446913f))) (q (q (w 0x228e28984149143 0x1042452c4bf0a7d 0x103a38ac76d0e2a 0x1132453c4630e26) (w 0x1404252471f8e3e 0x58c3bb44a58486 0x1dde25080a88a03 0x96612c85090a39)) (q (w 0x282454c0350155 0x21bc25d48ab81de 0x22be0d6816c915b 0xdaa458c25705c9) (w 0x4e40bd48b38e7e 0x22de0a481c6916b 0x13ea45ac19d1169 0x89420a88b98a26)))))) (q (q (q (q (q (w 0x22ee07880b4844b 0x9ba45ec0f90445 0x136411448bf806a 0x125624a816c89b3) (w 0x1502460c1ad102d 0x11cc21744b98972 0x5bc3cf80ac9187 0x11523cfc3a1006a)) (q (w 0x11b2462c31908fe 0x148c2ae48c788e6 0xb8c41480a89193 0x89c23083529197) (w 0x144c27c853f0826 0xe8c05784c1097e 0x4240d680350586 0x233e175842e919b))) (q (q (w 0xe0c2ae852305c1 0x14b4268838691a3 0x23562aa838291a7 0x1ec246bc109044d) (w 0x1cdc0e247b185de 0xb0c1d1841291b3 0x237638e822691b7 0x234a46fc8d50825)) (q (w 0x20da469c39306be 0x20c3cd4837828a 0x15de164857691c3 0x9a2471c08b039d) (w 0xccc40c84b7047e 0x239604680b4896f 0x89a473c43d0e4d 0x239a474c2110352)))) (q (q (q (w 0x95c1c448e78876 0x8a438e835291d7 0x2bc0e0816e91db 0xd2a477c4c3097e) (w 0x1c9c41085770532 0x42c1f983ed087a 0x89c234875501f2 0x13e429f856b0b22)) (q (w 0x207420e83829043 0x1b4c477822891e3 0xd4a479c5470a7e 0x138c11748f58586) (w 0x222423d88f78222 0x10941f787b89113 0x5560aa81d08f73 0x1eda409c3911025))) (q (q (w 0x1ede1c8842307de 0xd2a295c52b05c1 0x9b247cc4450afe 0x237a47dc39704ae) (w 0x237e1cb825707e2 0x2074381c7030711 0x104a47ec3ef0422 0xcc16388fb1036)) (q (w 0x240609d88c091ff 0x240e1e4839d0f81 0x2b2482c0fd0dd5 0x1f8a483c2230f12) (w 0x1c6422449098e0a 0x72c2b281c48e33 0xfcc1f687268acb 0x243617784309217))))) (q (q (q (q (w 0x1c9c487c437088d 0x243a488c1a90a8a 0xfc4209490f878a 0x84c39349138732) (w 0x95c41149158422 0x245e19c842507de 0xb7409d807d0395 0x248cc2490ef2)) (q (w 0x12bc0a1813d037a 0xe7c0a281689237 0xdc43b388a0923b 0xf1c28e4767828a) (w 0x248620e8444923f 0x1dc23a4c7490899 0x70a3b8c3c9028a 0x248e2a5880b9016))) (q (q (w 0x2496299807f0389 0x249e25784b10002 0x72c0e180850a65 0x1eee3dd81ca9253) (w 0x13fa495c08301f6 0x23fc47e887d0fe6 0xe8c0d68257122e 0x1c9a27fc42307de)) (q (w 0xd2a43ec335065e 0x1b84294452b8a56 0x24b623d842e8a53 0x8a2497c47b0dbd) (w 0x10c2498c1ab0216 0xc1428e4933874a 0x24d622484470532 0x1e4a49bc4390891)))) (q (q (q (w 0x14a4224493988f2 0x9a2294c4390fca 0x135a41ac36b106a 0x23416e493b8dc2) (w 0x1bb610486ec927b 0x206e20a881b04dd 0x1192459c3c91165 0x12842cb4847908e)) (q (w 0x4243aa893f815a 0x250629382e68eab 0x15124a1c25705cd 0x1db22a2c1b1079a) (w 0x11e421549458a9e 0x25260848228928f 0x1924a5c00d0489 0xdc24a6c1210222))) (q (q (w 0x504249494f828a 0x254e210836e92a3 0x2040e249558386 0x524299800112af) (w 0xbfc05c49598282 0x39c05a40b9818e 0xbfe1fe846c818f 0xff624685030485)) (q (w 0x247a3f8c32f0fe1 0x124c22383090622 0x21c20f81bb0ec6 0x79c0e581c30102) (w 0xc261848936923f 0xd841b149378a3a 0x256e161834a86c7 0x25761838331069d)))))))) (q (q (q (q (q (q (q (w 0xf1e21b83c7088d 0x5140de807f038d 0x5460a881cc92bf 0x208a379c68f0de5) (w 0x109419988d1083a 0x6b4110482384ae 0x119a4b0c1e311a3 0xafc16387050fe6)) (q (w 0xfcc22389030afa 0xf241ce884707da 0x12423c435084a 0x20941bb89638042) (w 0x100c1c681610772 0x17941464965874a 0x1f5e21a87d68bcb 0x259e0f381e10ca9))) (q (q (w 0x2ba4b4c30f0e31 0xb72016c085005a 0x2824b5c08d05e2 0x4243ca496d81d6) (w 0xd7c1c8838492df 0x157429182e292e3 0x25ce19983ef12e2 0x15f44bac6db12e1)) (q (w 0x1114211897787de 0x204e211881292f3 0x25e61e4843512f1 0x150c222840d0695) (w 0x25ee2c785950dc2 0x227c205840911f1 0x102621a833312f6 0x25ee1af839106d9)))) (q (q (q (w 0x11cc216497d8792 0x2606251853a92ff 0x25ca2b7c56f0d55 0x25341164973884a) (w 0x25144be498383da 0x11cc31449458792 0x26041a749858c4e 0x26260f981ce930f)) (q (w 0x227a4c5c3c90e29 0x25d42b34407880e 0xfbc1e483910822 0x155420849758846) (w 0x251e17a89468aab 0x22861e488a112f9 0x25f61c388c905c9 0x263603e813b03a1))) (q (q (w 0x11324c7c96d03b9 0xc3c2bfc3550afe 0x40c2bf499181fa 0x2354207457f861e) (w 0x2646161899091ab 0x89608482c30449 0xd324c9c5230aa1 0x2542f5434d8a7e)) (q (w 0x265e36e8382932b 0x25f24ccc43508c5 0x25f612b839306be 0x1b3a4cdc33305c1) (w 0xd4a4cec23f0482 0x42c1aa499f858a 0xfbc41149a1858a 0x77c11649a3872e))))) (q (q (q (q (w 0x269e4d18634934b 0x7bc4d4c96d03ad 0x23d24d6c0a31357 0xccc47c49af8666) (w 0x214621a82c310a2 0x100c1dc82d506ed 0x229a4d8c25f071a 0xf2418583051216)) (q (w 0x41c25b49b3886a 0x103c1aa83ed07e6 0xcdc28885130a86 0x23e42c185850b0e) (w 0xb0c21a83c9088a 0xf4c22944b7873a 0x26de04b8004936b 0x9624dcc6e10889))) (q (q (w 0x21ba12cc3330662 0x32c05e49bb84ae 0x6140eb8079054e 0x8400b818102fa) (w 0xe4c1b640498092 0xf243b3407986be 0x60627c822682fb 0xa321c9c9a70c5d)) (q (w 0x22b405447678d2e 0x1e2405449bd84ae 0x2706014881a937f 0x270e161839704d1) (w 0x76a4e2c3d708a5 0x137c0b441db82f2 0x22ee01488ba938f 0x135427a81670452)))) (q (q (q (w 0x136e26d81c282cf 0x5a61cc81ad02d1 0x3624e4c13902c9 0x53c0c548099012) (w 0x272e347828c8317 0x225a4e6c61b0519 0x80c0db487790ee 0x62e1ea818a836f)) (q (w 0x244a3dcc3910f71 0x178c43f4897834e 0x244e0fb880490ff 0x222248bc43d122d) (w 0x78449548898406 0xff611b83fc9257 0x15fa3b8c3990ee1 0xabc12c457f83ca))) (q (q (w 0x273e213886e84b3 0x1fca40cc2af1031 0x109c46f47f3855e 0x21f6157887c91bf) (w 0x242a2bbc2ab0aed 0x80c47b490b8562 0x2746212899a91ef 0x5f24cec2371339)) (q (w 0x740c9417d83c6 0x64e1d188fe803b 0x26f247ec42311f9 0x217c39448ff884e) (w 0x204643988108e53 0x1242439c1b11221 0xccc410449190aa 0xf8c14483e69043)))))) (q (q (q (q (q (w 0x96611c825887c7 0x64a00ec2510039 0x203447a4193835e 0x244609a800487cf) (w 0x124a086c4cf0219 0x2622267c143027a 0x584002408b8116 0x26f618287269313)) (q (w 0x24a24e9c30b0899 0x242427a492983c6 0x11c06c490990d6 0xeec0ea40478242) (w 0x119c0cb84628777 0x1cfe1f7873e93ab 0x20624ebc4df02d5 0x14ca4ecc1af034e))) (q (q (w 0xa241954087810e 0x1b843b181c48513 0x268c30747638d92 0x277601987c693b7) (w 0x277e32b84790c99 0x11524f0c417088d 0x11cc4f1c453054a 0x20c07d874a93cb)) (q (w 0x27a602d80a093cf 0x19ca4f5c3c906e1 0x18224f6c39f0746 0x1aba4f7c6070722) (w 0x27be4f7839f0732 0x17f430189db0c11 0x53437649db8c0a 0xf7c1eb828c8ddb)))) (q (q (q (w 0x195c4d1865093e3 0x181a4f9c64d0c8a 0x18124fac9ed073a 0xb0c48149f7835a) (w 0x53c1ee878e93f3 0x27ee0fb88028f1f 0x9824fec1ad0bed 0x9ce13c82730752)) (q (w 0x1af213cc31b06b5 0xa9a4ffc6b10792 0xbdc1ad4a01864a 0xe7c39f88369407) (w 0x10842a6836c940b 0x109431a4a078b06 0x282e27280a89413 0x1b2c36a85830f05))) (q (q (w 0x51431d478389d2 0x1cfc4bd4a0d8d5e 0x1adc1f786be8e7f 0x2846486825e941f) (w 0x284e15c82b50719 0x1db250ac09b0009 0x11c434b46e38dc6 0xadc15c8435142f)) (q (w 0x286e0f1876c9433 0xfa50ec2570cfd 0xbbc13887430496 0x287e15a805f0566) (w 0x2b2510c38d0d15 0x289601a8a238942 0x11c20ffc09903fd 0x1262513c2b70572))))) (q (q (q (q (w 0x15ec00244998216 0x9c400c803e9453 0x28b60f888849457 0xb82517c3330e31) (w 0xccc469c25711a6 0x148607e85209463 0x2472509c3a51425 0x28d627c8a338986)) (q (w 0x7ec3914a378442 0x28ee36f85c69473 0x15ca45cc8b90825 0x1840504a3d9066) (w 0xfa030ca3b0146 0x9361388743049a 0x5723a1c8830f7d 0x5440b247bf826a))) (q (q (w 0x7c3df41519426 0x54444281cd039e 0x7c430d406380c6 0x10f42bb406380c6) (w 0x227c10882130876 0xfbc209867f0ee6 0x1a5c32d85a70732 0x144c27a870508e6)) (q (w 0x40c0d6822909f6 0x18cc0f0847f0d06 0xa1c14585e500c6 0x54603084810c92) (w 0x1a2c509891d0d0d 0x8a427c84c302a2 0x192408181ad03c2 0x18423f84810d06)))) (q (q (q (w 0xa2c2f280630c66 0x281c0e14151850e 0x5141e48783123e 0x196c2d382a9073e) (w 0x17940a8869303ce 0x18c31982870516 0x1a2c26181688aef 0x22162bb86871426)) (q (w 0x280c34b83030ef9 0x3c4081868308f2 0x13e42c182291477 0xadc4f385c7110a) (w 0x1a4c0f380610566 0xa1c14585e502a2 0x22160318633035a 0x1bf41148a3b0b8d))) (q (q (w 0xacc15b84f90b06 0x54434981e700c2 0x6b4143828b0bca 0x19b251dc0630c66) (w 0x10c41d58389143a 0x2876509868b05ee 0x7143708533126d 0x171c37e808309ee)) (q (w 0x1c541e283cd143a 0x116c1f78423090e 0x18432d85a70552 0x17940a8869303ce) (w 0x6b410c82870516 0x1a1c509868b0732 0x18cc44281430aee 0x28ec2ac86cb00c6))))))) (q (q (q (q (q (q (w 0x204267851c9477 0xf3437087630612 0x8a438f84f7078a 0x11e4341830f0206) (w 0x6b44428a3b0d2e 0x18432d85a70552 0x17940a8869303ce 0x18c31982870516)) (q (w 0xfbc44f867e910b 0x15dc3438a130d16 0x1df42be8705086a 0x79c2428683061e) (w 0x1a5c143828b0bca 0x184442864908f6 0x18c31981510d26 0xa1e22581c882a3))) (q (q (w 0x1db42bbc4a30af9 0x221619984250792 0xeac34589a30cd9 0x22143434a3b9426) (w 0x121434184311476 0xfbc50e488580c2 0x284c218868b071e 0x1b6c26f891d0d0e)) (q (w 0xc0c3be857d0b12 0x121c0d6811f1406 0xacc15b88850c92 0x109422d815100c2) (w 0x22160318633087e 0x19b2501ca3b0861 0xa401d830310a2 0x22402780b501b2)))) (q (q (q (w 0x25d43458161000a 0x68c50186870792 0x121408e8683045a 0x77c0f186490c36) (w 0x18cc03085a7110a 0x247230dc15100c6 0x19240d6854709be 0x18403186330902)) (q (w 0x874519882090a3 0x19b4161885106a6 0x169c154868b0752 0x6b4199838f0cb6) (w 0x11fc3418a3b0d0e 0x18cc03084810c92 0x28ec343897300c6 0x2086030847f0d06))) (q (q (w 0x1fd404484a302cd 0x20840fd81d5116a 0xccc0d68687028a 0x10c434186491476) (w 0x186c349847f0902 0x18cc030828b084a 0xae450b815100c6 0x83422c4167856e)) (q (w 0x186e4d18a208517 0x1a0c50b82b50572 0x10a417c82f70cda 0x18415b82b902ce) (w 0x268c177866c82cf 0x1a0a3faca270d2e 0x287a3fac7f505d6 0x78c27f866d0756))))) (q (q (q (q (w 0x192450c83c5079a 0x11e424286930d2e 0x196c2d382a908fe 0x18cc0b385c700c2) (w 0x13fe509868b00c6 0x28ec126c24d0cd9 0x1a0c51386971346 0x284c34587f509fe)) (q (w 0x59c15a805f0566 0x1094199898689ff 0x1a0c32486970212 0x1a4c23f848108e6) (w 0x18427f86870792 0x151a27fc1670b8e 0x6b4084834f138e 0xccc03084810c92))) (q (q (w 0x59c2e38a270d2e 0x18c3198145073e 0x11144e385889043 0x20843498a190812) (w 0x18c319839f028a 0x1026513869709fe 0x1a2c3fa89a30499 0x10243438a131476)) (q (w 0x17c1598a270d2e 0x9e2126c167056a 0x78c38f80f105d6 0x12143498649035a) (w 0x13fc126868308fe 0x54403082b3056e 0xc4a126c0630c66 0x284c345884b0672)))) (q (q (q (w 0x1db414c83c90d0e 0x13dc38286e1121e 0xd6c078822909ea 0x196c15482b3056e) (w 0x1a5c1818151017e 0x19240f181ad08f2 0x1a0c23f8693090a 0xbac031863300c2)) (q (w 0x1a0c23f86931432 0x23d20a8c24d00c2 0x6b41d1803511e6 0x186c33642798212) (w 0xad415c8429143e 0x10260a8816700c2 0x205c0d78881095d 0x169c15484a109be))) (q (q (w 0x215c40844ff806a 0x151c2b9859706a6 0xfcc1f6850509fe 0xc1418583c9114e) (w 0x1a1c34981451432 0x1a2c3248a130902 0xe8c16189a304f2 0x18432d85a70552)) (q (w 0x171c12680630c66 0x544199842502ce 0x28ec515824680c3 0xd0c15a805f0566) (w 0xea44b9868a80bf 0x19b402f8687143e 0x59c0a8840900c2 0xadc15c8a170cfe)))))) (q (q (q (q (q (w 0x18604381ca80bf 0x1a3a031c0a31351 0x79437e405f80be 0xf34188844c810f) (w 0x220c37d87be82a3 0x238a0b3c1cd003e 0xf344e942478412 0x17e02f8600849b)) (q (w 0x8a2154c2c910cd 0x42e08582b38362 0x116215ac2571385 0x11fc21742b783f2) (w 0x10260f784528573 0x22e411344ff8902 0x1af439185ee8b4f 0x171e0ef81e303c2))) (q (q (w 0xa0c00081710265 0x14dc27083150502 0x106c2598059095e 0x84408488610832) (w 0x179202cc2930426 0x21b2099c3270646 0x71a0b8c5f1064a 0xa4c1a942819416)) (q (w 0x106c1404283869e 0x17bc19386bc8503 0x2bc27281c68527 0xae20d802b010a) (w 0xb72140c1090501 0x139617784e18492 0x230434f866f0d36 0xd4c16480588c03)))) (q (q (q (w 0x89c0f1845f069e 0x150c27c81c310ba 0x137426186c90f16 0xac0d6841b09ae) (w 0xa0403f80830212 0x109448e86008057 0x106c0f1889a80b3 0x210c1144601882e)) (q (w 0xc9c2f3461b8836 0x109401580590d42 0x78c140808300fa 0xae08481ad0c36) (w 0xf6c02cc3d31399 0xdec15186a10503 0x1a6c09d83a5104a 0x1a740158145084a))) (q (q (w 0x169a319c4250846 0xe8c161845f08ba 0x1ac43bc867704f2 0x4ec08484230d6e) (w 0x11760d6802b028a 0xf0434d88250d39 0x117431981e30efe 0xac09d8145035a)) (q (w 0xae2128423082e 0x106c0e181450d35 0x78446c86fc88bb 0x1a6222fc41b0106) (w 0x5ba2d3c02b084a 0x189226dc41b09b6 0x19260ef863390b2 0x1c8a32dc2eb0d31))))) (q (q (q (q (w 0x19bc01a84db03be 0xe3c1d485e7028a 0x1ccc215845f0d36 0x109434c847f035a) (w 0xac212865b0056 0x109421188490d3a 0x180432dc4250d42 0xf042c18a1a8cdb)) (q (w 0xc6c48c875d0d96 0xea417a845f0bce 0x19b434c866f0d36 0x196c0f1802b084a) (w 0xae21284230d3a 0x19b621284230d39 0x1174274849d115d 0xd432d81e3084a))) (q (q (w 0xae015826313da 0x11762d382eb0861 0x1a7422e83a50055 0x109434f84250846) (w 0x117602f84e28057 0x192a271c39f06d9 0xae01585a7884a 0xe7c1e486d9038d)) (q (w 0x196e20c841b028a 0x19fe09d83c11049 0xf241b689d70aa5 0x8ba341c1450832) (w 0x26c2343c1df0346 0x1a2e1d28933121a 0x1094211845b0d3a 0x1a4e24e816a8d1f)))) (q (q (q (w 0x70a347c68f1091 0x8f409d826f0f7a 0x1a5e20d837706f2 0x1ef633783a91219) (w 0xac21289ab0d41 0xd43de402b8146 0x1a7434d839f0d06 0x1094347802b0846)) (q (w 0x139e27381c28057 0xae212802b0d3d 0x180a347c3a90bf9 0x2272015c02b084a) (w 0x272a3dec39d0792 0x7e431247bf8646 0x19e03388388feb 0x1762408c23d05b9))) (q (q (w 0x2086193813302f2 0x26141eb83df0ecd 0x10fc22a845908e6 0x279419485f29087) (w 0x17c3fc828c90a3 0x1f9c236862890cf 0x210c4288867130a 0x10fc0ef81e103aa)) (q (w 0xa323f3c1df1006 0x1f54360428d80be 0x17c40f185dc8fab 0x94416e484392ce) (w 0x1d343094851812e 0x5141e4836c90cf 0x1ae40f186509103 0x1b6636c81c2910b))))))))) (q (q (q (q (q (q (q (q (w 0xf0435a8145073e 0x106420d84530e76 0x834193885a915f 0x117c30d85f3028a) (w 0x11fc3568109035a 0x17c363485b8056 0x19602f80648d8f 0x1ba23b0c05f0ec1)) (q (w 0x17c08b46e980be 0xf8602f83e0822f 0x14020dac05f0369 0x17c4a6450180be) (w 0x222602f8888916b 0x260a45cc05f11ed 0x17c40048d980be 0x17e02f89f09003))) (q (q (w 0x24d2457c205115d 0x25241e284f70dc2 0x133c479c1ad0efe 0x105c33585a50cb2) (w 0x198424988f291ef 0x51409e86850b5a 0x7140e1808500fe 0x23d2479c4170836)) (q (w 0x1d7443985fd01c6 0x11241e083cd060a 0x160c1148223088e 0x13ac365854309f2) (w 0x16742fd85ff082e 0xb641be48738212 0x253619688f49233 0x1ae24c1c7ed0be9)))) (q (q (q (w 0x109c3114987884e 0x261c35049c78c3a 0x1a6c21386ae930f 0x275e213869893a7) (w 0x109c30149f18d4e 0x8f43e14a038c12 0x1fc48c82dd11ee 0x1b2428881c500fa)) (q (w 0xf0427b84f90276 0x4243bf89490c36 0x1f0e0d684170836 0x632420c8410825) (w 0xd43e6418d82ee 0x18040d6867311ef 0x280c30089d29427 0x1dfc33f861a942f))) (q (q (w 0x1a9233fc4170212 0x284e3008a130212 0x286633a84270cdd 0x28762f384270bd9) (w 0x287e275878b0159 0x1b32510c30305b9 0x8143ac4a278782 0x19cc1b686170782)) (q (w 0x1b5c20c86790c8a 0x106c33981450386 0x144407e834c8daf 0x19421a6c2c30aea) (w 0x20fa3acc64b084e 0xbd44f84a2b8646 0x105c20d889a9467 0x1aec21386a29477))))) (q (q (q (q (w 0x261a520c02b147f 0x24341d48a4108e6 0x78c213864a9487 0x274a522c43f110a) (w 0x105c20d8a031136 0xea4520847b148a 0x274e521890d0756 0x205431487e710b5)) (q (w 0x1f9e015860f0d82 0x1d8242dc1df1351 0x11e435549e993d2 0x1eac3604a4388e6) (w 0x15e42ba47ab9486 0x15e601a82df015a 0x19e408482790d42 0x11cc23d86550c1a))) (q (q (w 0x274c01587ab0fce 0x26c434186b48fcf 0x10c433d80350746 0xac35184270d76) (w 0xc9442880049363 0x27ec3fd87671487 0x29160f386290be6 0x28fa523c23d04dd)) (q (w 0x291444d86b50d16 0x105c20d89b10852 0x274c015860f0056 0x291c1bf49b18fce) (w 0x144401a83a30586 0x13e450c83c10276 0x252433f877f0c36 0xd0c20b8a13035a)))) (q (q (q (w 0x4ec392467f8212 0x1f9c20d88730386 0x20f444e48738862 0xb0c43989f50a6a) (w 0x284433f8a030bfa 0x1f9c42d89d3082e 0xf0444e467f8146 0x1d641c6869707d2)) (q (w 0xd41d182c30c9e 0x19142fc889b1422 0x105c20d885b0cfe 0x26c423d87e713a6) (w 0x1cdc479467f8146 0xe3c0d687c31292 0xfa42a183e68d2f 0x14d44f0889d0b0e))) (q (q (w 0x17f41618a03074a 0xe3c20b81090d2e 0x193c499875887cf 0x216c1f385f91136) (w 0x105c20d867f0852 0x26c423d87e713a6 0x24ec4f043e78146 0x27c441283c102da)) (q (w 0x105c20d889b0d4a 0xe8c0f184db0276 0x18144fb8671006a 0x26c423d847913be) (w 0xac4e987e707ce 0x121423d86ac87cf 0x1a5e11e8a208cff 0x1a8a33fc67f13bd)))))) (q (q (q (q (q (w 0x183c33d82790af2 0x11b239bc1090056 0xea439b87c38716 0x236a39bc3e7085a) (w 0x11b447783e90ad6 0x1f9e08481ad006a 0x1f3241ec7371481 0x6b401a87e78fce)) (q (w 0x20f40848a031432 0xf9c216838f0756 0xbbc217483d8e6e 0x20f41d783e710e7) (w 0x1cde39b83e7085a 0x233c27987230d55 0x20f61eb828c89e7 0x77c0f181e109e5))) (q (q (w 0x13ce01583e70e6e 0x10b41d488cf0ce1 0x2862479c73707ce 0xf9c21788f31466) (w 0x51426d48f38e6e 0x18144fb86a5006a 0x10b41c78721119e 0x23cc279873707ce)) (q (w 0x23ce46789f089e7 0x13ce1f3873709e6 0x19e43478a3b0ce5 0xd434147378752) (w 0xac360860f0d6a 0xf9c390842d071e 0x216e051885a8d07 0x19ec339889b0dad)))) (q (q (q (w 0xac20b841b0d1e 0xea439084f3071e 0x1b5e42d83e7085a 0x195c30788af0c51) (w 0x1a0a457c7c30056 0x216c36b88af0f86 0x1a0e1f3842d09e6 0x13cc05189ab0eb1)) (q (w 0x22e411846d78d06 0x18a40f385f3115f 0x22e60ef86570d82 0x11bc1188111067d) (w 0x1d644c381e7143a 0xac36b88b903be 0x1a0c1a184f307ce 0x22e61778a188daf))) (q (q (w 0x271a290c41b0a41 0xd42908a1d1112 0xf9c21786d71172 0xac51f84f30eb2) (w 0x13ce3418a030d06 0xf9c279868311e5 0x13ce1d4894687cf 0x261a341c4170989)) (q (w 0xf9c35f46d7942e 0x1bcc3ae48898056 0xf5c4e548b9874e 0x251e31288f387be) (w 0x186c14981df08b2 0x10fc1f381ad08be 0x1adc45c87650212 0x194c354869f084e))))) (q (q (q (q (w 0xf9c30583e7037e 0x1a7c2bc827888bf 0x15e61f386770212 0x10fc0f082930c91) (w 0x194c2bc86a88527 0xf9c305845f07ce 0x4ec1e086e688bf 0x106c1d387790eba)) (q (w 0x109c34f4649882e 0x26c632486e78d6e 0x106c4d8889b0d61 0x274e0f183e7082e) (w 0x15e24efc13b06f9 0x1af41f3865313a6 0x117e22f83e70d52 0x182a2bcc24b05b9))) (q (q (w 0x272a22fc3e708be 0x1bcc36649d38ff2 0x22241f38a1388ea 0x1b542714a1788be) (w 0x1b340e183c109d2 0x288620c841b0b8e 0x1ac2519c1df08a9 0x6fc50b87651442)) (q (w 0x194c22f888908ea 0x272a22fc3e70c16 0xf9c50bc3dd07aa 0x13ac3c580aa9483) (w 0x2622522c41b038a 0x29261be8a4784a6 0x6b401a84db0276 0x78c4d886770746)))) (q (q (q (w 0x189452086e707ce 0x117c35e860b07ce 0x19da520c3e70ca6 0xe840b548a99152) (w 0x28ec3584a4b806a 0x78c3058a41149b 0xf9c329845f0d7a 0x1e0e3c181c288bf)) (q (w 0x1892520c9e31395 0x11b41fd8a41040a 0x117c21386b708ee 0x293e01583e70d7e) (w 0x1d74312818503a9 0x26c43bc83a703be 0xc0c0238064830b 0x1d7c22280bb000a))) (q (q (w 0x18942c189fb03ae 0x79c03e854d0bde 0x196c1cf836d03be 0x1ac43b289ff1136) (w 0x106420b841b030a 0x1adc1f386bd037e 0x11e1f3869f084e 0x272a1d3c32510a1)) (q (w 0x196e4fd87fb1486 0x26c62f788518c4a 0xd452249ff83ce 0x1f6412789ca9487) (w 0x1f6419289ca8fb3 0x34c0c189188fb3 0xcfc07480ed019e 0xf541fd853908e2))))))) (q (q (q (q (q (q (w 0x80c521807d0fb2 0x27fc29085ef0c4a 0x1afc34f84270d6e 0xd405182fb0056) (w 0x29341f386770d52 0x28c1f382fb13fe 0x1a7c52786bd008e 0x1892015c3e708be)) (q (w 0x2202023c1df0e76 0xf6422840cf8832 0x93c14640e98646 0x60e2bc800481db) (w 0x272c18e86d10c49 0x109c35b846d07f6 0x1af434f847d07ce 0xac22f888907ce))) (q (q (w 0xc5c17482cc849f 0xd741678064859b 0x7b406c42cf862e 0xb3c16b8065009a) (w 0x22a2026c317024a 0x13ac3c586e9059a 0x17bc04181e7038a 0xfec19e89cb009a)) (q (w 0x106c23682ff08de 0x11f41f384270d6e 0x222412783e70d3e 0xf9c305845f0056) (w 0x13619187668057 0xa32127c1fb03ad 0xb3e1e982cd87b2 0xa3217fc13302e1)))) (q (q (q (w 0xca44e5433d8646 0xf7c194845886bb 0x117e3fc828d07cf 0x78c2db85d30b76) (w 0x14862df81df03c2 0x14e62ea84250b91 0x19b451f46d18056 0x1482345c68b0cdb)) (q (w 0x1f843b045218056 0x1f6604683270dd3 0x192c0f085e70c3a 0x1f64314488183be) (w 0x77c32b81e10be6 0x1f6421288808fb3 0x23942f345218a42 0x136c07881030052))) (q (q (w 0x1a6c0d681450c36 0x222630186990c96 0x40c01488e50be5 0x51430d84db01e2) (w 0x183c35686b5035a 0xe3c44484250cae 0x2472454c2f30862 0x23960e184e9093a)) (q (w 0x1a2c29088a90da1 0x1a2e3a785be8a43 0x114a290c521090d 0x77c2dd89e3107a) (w 0x169e2d386568e9f 0x1484454c6df0da1 0xae417b85388a43 0x1a824ffc5210056))))) (q (q (q (q (w 0x1f540f18a3f884a 0x24cc51d869a9487 0x109433686a10c06 0x27fc3688a4305ee) (w 0x24cc3364a458a42 0x183c3d58a3b0d6a 0xbdc1a18a43148a 0x169c29089ff0da2)) (q (w 0x148436882f7085e 0x169e42486be8a43 0x40c30d45218a42 0x1a2c32446d183c2) (w 0x24ca324c02b0ba6 0x1732324c64905f2 0x16e42e9868b1476 0x19243ce88498056))) (q (q (w 0x13a43ba88248c93 0xb0c44e881f0782 0x1a2c2e181ad0746 0x106c2dc85cb0ba6) (w 0xe341f4802b082e 0x6b446d468b84be 0x192438d868a8eeb 0x1c6c424464992fe)) (q (w 0x1926290897f0c92 0x192345c11b0169 0xf4345481f807a 0x27fe01c80b4807b) (w 0x1924015871b0b7d 0x148423987c28c93 0xe43454a3b8c92 0x244c28080890d17)))) (q (q (q (w 0x17aa521c84310ce 0x105404685f10792 0xa40788513016a 0x1b4426d861b09d2) (w 0x136e0d6841b0386 0x11240cb80dd1379 0x1dd4468810b0452 0x144c27c85830c37)) (q (w 0x6b420b84e90d96 0x1c7638e8228937b 0xa405a80f111ea 0xb0c134826f05be) (w 0x1ec25a858685bf 0x123c2468935065e 0xb7428185070606 0x1f420b823d048a))) (q (q (w 0x1b842b5861a80f7 0x145c28785110da6 0x71403e807b05be 0x1f041e683c5137a) (w 0x1acc34285ad0cc2 0x136c0a28143027a 0x105c20d81ad0586 0x1a9444d86aa80f7)) (q (w 0x105c20d873700f6 0x1ee21483a5071e 0xd2c42983b510f9 0x8fc16e8303064a) (w 0x150c046836b047a 0x175c0d881a90a9a 0x15fc48185830b0e 0x17f429a82c30d06)))))) (q (q (q (q (q (w 0x1674302860d0c0e 0x290c444807b0bf6 0xe3c20c84170852 0xe9451d88490752) (w 0x192429087c30c92 0x4f623986de80f7 0x1216fc02b0b7e 0x1fec04682dd003a)) (q (w 0x219c18181a313f6 0x111420a81df1086 0xbcc2c1856b13c2 0x195406783c90a9a) (w 0x193c32282c305be 0x1ec2df85f90c9a 0x19241c783a50752 0x76290802b082e))) (q (q (w 0x1ee2e484270b9d 0x1ea067c02b027a 0xcfa16fc02b0e36 0xfa423884b5813e) (w 0x1ec27485130eea 0x244a26dc9f10056 0xc3c16e8a1d04a6 0x22ec0b645038606)) (q (w 0x162436984df0452 0x6b428184490c37 0x71403e8417138e 0xe3c0f1841b09b6) (w 0x1ec16f83ab1432 0x1ec17989f10056 0x33c4c386d70056 0x148400e8a030eb2)))) (q (q (q (w 0x33e23c8720803b 0x170c1d08a2706d9 0x70c27486d509e6 0xac20c841b0e9e) (w 0x33c2e687f708f2 0x230a16fc02b0b72 0x212216fc2df05ee 0x7449c82df019e)) (q (w 0x1e4c03d40cf8a42 0x7423c802b019e 0x1ba4312401d8a42 0x22400240cf83be) (w 0x1d841ae87e105bf 0x77c31289fb0ff2 0xac2e8841b11ca 0x6b436885ef0d62))) (q (q (w 0x1aa41aec1bf0eca 0x7dc374441988ea 0x13ce30086bc89b7 0x70a20cc6b10832) (w 0x106e0d6841b0fd6 0x285c1be450383c6 0x19dc1d1841a8c03 0x192637382931172)) (q (w 0xdea341c01d0915 0x1a0c324813b148e 0x1b9c29086530832 0x743058343003a) (w 0x18941ed8a488c93 0x122c149841b0276 0x10641a18649071e 0x1b9c29086530c16))))) (q (q (q (q (w 0x1804312448b803a 0x140c523813b0c93 0x1b9c0c286770746 0x1aa423a85038d7a) (w 0x182c29084190916 0xdf220cc01d0ca6 0x4ec312848b87b6 0x19dc52383a30836)) (q (w 0x1a0e2e386e71172 0x106c3e0813b0e89 0x291c0d683a30586 0x1a0c35e81850cee) (w 0x61637384170b8e 0x6143548a130a05 0x182c1ae81858c16 0xd7451086a886bb))) (q (q (w 0x182c0c287650d62 0x61435884f3037e 0x194c30585210832 0xc9c49e401d803a) (w 0xd761618834830b 0x1b0220cc1f908a5 0x109430e441b947e 0x140409383e10c52)) (q (w 0x7423d802b0a72 0x13ce00e847b0cda 0x22a43e1888d1151 0x1ee015807b0a07) (w 0x1ec33684b508dd 0x1e4c00e84f30a06 0x1ee00e84f300f6 0x12d6129815706f9)))) (q (q (q (w 0x174400e83e10c49 0x1402279c02b00f6 0xac2e884f3024e 0x111a00ec01d00f6) (w 0x74373402b8f8a 0xc9c145401d80f6 0x189c10185f080f7 0x7450486408517)) (q (w 0x140e192882e89e7 0x189402782d301b1 0x2ce0b080050166 0x2ca169c4890e45) (w 0x10d44b440b18162 0x14860d682288167 0x148427e854311e9 0x78408182f10cee))) (q (q (w 0x194c30580b10bde 0x1afc34f83330c7a 0x7dc31240b18d52 0x2cc3fa86bc8b8f) (w 0x77c2e385ef0206 0x1afc34f83330162 0x189a058c6a90ca6 0xbcc05845c783ee)) (q (w 0xc3c0f287188163 0xccc08184350cdb 0x1b460f881cc8d07 0x2c236ac1df039d) (w 0x260437546d78116 0x1a7c19981f50d7a 0x40c35f8093039e 0x1aa432986d70bde)))))))) (q (q (q (q (q (q (q (w 0x1832058c0b105e6 0x184236bc5f703c6 0xb7c40446e78e9a 0x122422a471993f6) (w 0x18603081c28e6f 0x96a3a2c1f90c21 0x84c45e425b855a 0x1d3e0fc88588e9b)) (q (w 0x133c03047598c3e 0x3cc07f84b08f87 0x1f860d5883881e7 0x1762080c101133d) (w 0x40c33647eb861e 0x82e10586288cdb 0x178241ac02705cd 0x1a4086484984ae))) (q (q (w 0x117e106845e80d3 0x1c62444c7fb0519 0x95c4e8471983ee 0x432454c6a10cf2) (w 0x5e41df48b98356 0x1ac43788a049177 0x77c24481ad008e 0x6744e440478d6e)) (q (w 0x7ec378c1d5033b 0x2396179869e917b 0x187449cc1f90de1 0x261e17985ee927b) (w 0x1a7a4cfc2f30d7d 0xbc433b86b71346 0x2c6058899f05e6 0x2c605882f30d51)))) (q (q (q (w 0x189a4cfc9f30c95 0x95c13549bd83e2 0x239c1fa889e938f 0x40414182110e4e) (w 0x14ec111874d12ba 0xccc29885270da6 0xccc12b82e70206 0x40619982570dee)) (q (w 0x1c1429387e31151 0x1bde3f9884a85cf 0x22a608d87610c39 0x182a473c0390009) (w 0x7ec1694047808e 0x1ac43b2872a85a7 0xc0c16e823d0492 0x1a34080834f0cee))) (q (q (w 0x40c19985b10cca 0x70c20f884a8203 0xb7437989190276 0xa5c1fe472b8492) (w 0x406080869e92bb 0xe5433b872b0d61 0xccc31e81010736 0xccc42541018d3e)) (q (w 0x250c33b472b886a 0xe541b749438492 0x250c358876506be 0x1df418182dd047a) (w 0x16542a586e10a46 0x200a4a1c3330b1e 0x246a401c62503f2 0x246e0e581c50356))))) (q (q (q (q (w 0x18743b089fb11cd 0x244a454c8a9016a 0x180a345c7610d16 0x27ec31248e7911e) (w 0x150c08049c9800a 0x13f438286c90a96 0x40c29084f509ee 0xb4c31e85ef008e)) (q (w 0x2c430583810e0e 0x182c4a1872a808f 0x40634f863d03c6 0x40c1878435145d) (w 0x73c04581df0bde 0x1a7c02386bd0202 0x1d3448d40478162 0x13dc2768229034a))) (q (q (w 0xc3c3eb87630b12 0x40c0f088030d7a 0x182c31e85ef000a 0x24434686650b62) (w 0x11c03e8093011a 0x4060ef86f0808f 0x1d8a023c0470ca5 0x1f8411442d3861e)) (q (w 0x3ce0d280f30446 0x1cae3e181bd12ad 0x73a3a6c1e101e6 0x11c35447c383e2) (w 0x1f86293888e808f 0x16bc33186890e99 0x1d32401c4ed0da6 0x223e33e85a90cba)))) (q (q (q (w 0x274a48dc3e908d1 0x2c4428494383ee 0x1fe42448a4090a3 0x1d32244c62503f2) (w 0x16244abc6d309da 0x274e0f087d713a3 0x17bc4e984890d79 0x1994346863d10a2)) (q (w 0x1e02428c60b0b62 0x8416e828902f6 0x7c40b18161000a 0x73c0fa81d10116) (w 0x2c435b88510126 0x11e3548653008e 0x22e30e89a30c2d 0x13b4369888f0bcd))) (q (q (w 0xa262a388f482f7 0x27e2428c1ad12e9 0x7ec2f3488f835a 0x1b4c11481030de2) (w 0x6b41f787750ae6 0x274e34e88810cde 0xc9c0c2837308b1 0x17b44d185e093c3)) (q (w 0x77c0f089e113e3 0x27860fd89e093e7 0x17b408188030511 0x20e2144c3331346) (w 0x1dcc39584130592 0x13ec38286c90a26 0x40c11484f509ee 0x19640d683ef0ee7)))))) (q (q (q (q (q (w 0x19d42d2866b0bc2 0x40c47642898512 0x278414448ed8586 0xebc4e9838f13e6) (w 0x1dcc2f542898e36 0x6b434285ad0cc2 0x1f6c4b8477387de 0xfbc3b9814502d2)) (q (w 0x4b403387688ee7 0x2d4063872b0386 0x13dc03e80290d92 0x8a43a584d90b2e) (w 0x28342f681031006 0x1dcc2d786630d12 0x70a033c333035a 0x13dc38286c90ed2))) (q (q (w 0x19a063c22309ea 0xe3c49e88bd0202 0x19e38d82890756 0x19e03387450de1) (w 0x31a080c08d1151 0x1b2440c80611072 0x13dc01983f30796 0x13641e18413082a)) (q (w 0x40c2a985730452 0xb0c08085e702f6 0x22043378145035a 0x19f42d4865d0d36) (w 0xa32063c71b071e 0x61422c82a30776 0x27c05e4101864e 0x77c08080bd83ae)))) (q (q (q (w 0x4060fd8100825b 0x61633988ed0bd5 0xccc48e84a309a9 0x6b40968185035a) (w 0x1c6c1d480c70666 0x2c402381011266 0x2f60fc80bc818f 0x11c05880c700cd)) (q (w 0xc8c45d882e818f 0xf0430881f908b2 0x144c3ba841507d2 0x176c08188f50a82) (w 0x221c161838f0202 0x27f419983810e36 0x11c03380c70c6a 0x24e42fa40678162))) (q (q (w 0x260447a40c780ce 0x4042eb8103025b 0x180c199871b0d1e 0x19c06380b1008e) (w 0x19e02386df090e 0x31e19187f9107d 0x31c22c41858c26 0x20fa063c61303f2)) (q (w 0xa2630983df07ae 0x1a2a033c067018e 0x121c36f40c7811a 0x121c384804700ce) (w 0x19e02380b1085e 0x1b62151c7db0711 0x187a251c41f083a 0x19c0588101017a))))) (q (q (q (q (w 0x11c05887d080cf 0x24c3e1404780ce 0x2f61c9863a80cf 0x1432345c0910009) (w 0x107442546d990de 0x1da636d8705070a 0x1afa3b9c9130c51 0x1cf44e14803808e)) (q (w 0x31c314473d85ca 0x21f2063c0b1008e 0x225c47a86c5076e 0x150c4ee88db082a) (w 0x13ec27e85110a26 0x6b4161822909f2 0x19ec35182570206 0x1c6c1c786690b6a))) (q (q (w 0x17cc0f086ad0d76 0xff2437c0470cae 0x25ec1b781bb0796 0x204364854b0386) (w 0x13643a584f70012 0x6b41af81450452 0x21bc13183ab0d6a 0x31c2f9810303c2)) (q (w 0x195c30785b50d76 0x200c38d838f0d5a 0x1f42004c0470c82 0x1b1428e40c78202) (w 0x150c39583c30d86 0x13dc27e86c90a96 0x31c2f981030452 0x1a8c3ec8145035a)))) (q (q (q (w 0x2449987d10d6a 0x1904401871b071e 0x1a5433485b50162 0x11c30786570d5a) (w 0x73c0f886288013 0x2602380090126 0x19da023c3db0831 0x1262058c6b70736)) (q (w 0x237447a40c781f2 0x4a414640f9835a 0x2164194804f02ae 0xea43ce410183f6) (w 0x27ec08080048933 0x1b0e15d87e88203 0x6b41f7883b044d 0x119c21e890a8d8b))) (q (q (w 0xfbc3b447d988d2 0x40c0f282228ed3 0x1d761d5875c8fd3 0x5e422c83df0bc9) (w 0x17960fc81d51042 0x7541d381790519 0xe9e4fd81f7000a 0x11a2401c33312b5)) (q (w 0x182234c2b1055e 0x208625784b112b2 0x23c241dc9f10bcd 0x21be1f786db0e0a) (w 0xcc621e833108cd 0x119419b83f70965 0x14dc24b843b08ce 0x182a18ac331062a))))))) (q (q (q (q (q (q (w 0x17c22c43318eca 0xfde1ef845880bf 0x90a21dca0b0395 0xc541a742438a0e) (w 0x150c27a87050506 0x1344260428389fa 0x24d449284ce862b 0x13dc1e286c90dc2)) (q (w 0x6b40a189490efe 0x118c1a2806a887b 0x24d418583b7008a 0x1dfc38286e10efa) (w 0xbc27a84f709f6 0x20e404288790356 0x42449481cb0952 0xf6422c4045886a))) (q (q (w 0x7d40b3870680d7 0x12a6199863488c7 0x17d404ac9fb0129 0x12fc0c044b38bae) (w 0xb9441480aa8303 0x1ae194806a8a6f 0x16dc36a80950b75 0x12cc36a432983ca)) (q (w 0x7c437744b383ca 0x73c44586268ddf 0x2542f74707839a 0x7d44de40958c4a) (w 0x22062a1885c8eff 0x187a445c4870859 0x220c2fa48a983e2 0x237623185d2917b)))) (q (q (q (w 0x5741d7802104e5 0xb9446483888043 0x58c01048c984ae 0x5c05a8359022e) (w 0x4d4002808f02b2 0x8617b87930862 0x140acc1610de1 0xb1c1b2872686b3)) (q (w 0x104c2088383052a 0x95c1f78397122e 0x23c637785ba91db 0x242e11c823b0705) (w 0xae4492c9330d71 0x11fc3c9493985ee 0x24f617b89328f27 0x1ba24acc3af0861))) (q (q (w 0x2d2374c9fb05be 0x58408b815d002e 0x21442e6495b82c6 0x1762428c5d30b9e) (w 0x7c431049818dde 0x162e0d6858a937b 0x1f6e4b887db1239 0x43218fc31f01b1)) (q (w 0x69446882290426 0x26540e7410d835a 0x17ac31081f313f6 0x270e0f9870a932b) (w 0x274e4ca86ef0bb2 0x87610e849f0159 0x5b224fc8bd0399 0xa8e01380250546))))) (q (q (q (q (w 0x1c4e42a871310bd 0x156a45ec1730371 0x27860828879005e 0x5f24f8c1f112b5) (w 0x8dc330817d873e 0x27e61e6871e93e7 0x2022432c8651049 0x22442f5480993f6)) (q (w 0x8dc11d836a9407 0x20260fb8808940b 0x17c2010ca2d0041 0x13e405a874d0112) (w 0x135c26180390d92 0x247408b800500ca 0x58c0b086b3013e 0x1a4433385b3127a))) (q (q (w 0x5b2504c2f7035a 0x3d42b14a0b8986 0x1f4e0a987d28ac7 0x145a509c4d702d5) (w 0xc843a94a199066 0x114c4f180588643 0x43401987ce80b3 0x6b436984df12ae)) (q (w 0x6b424a8220821b 0xc741ef8456943b 0x1660ef805888af 0x1624e6c3d91399) (w 0x1d1202cc1df0e76 0xeec1f2474583ea 0x28861eb885287cb 0x17d40fc841908ae)))) (q (q (q (w 0x1312513c47f08af 0x1db2517c5d30652 0xaca4bbc3c912ee 0xace29989270ac6) (w 0x20ba51dc80106f1 0x1762417c3dd07aa 0x238c0e6808f0a16 0x7940ef8329039e)) (q (w 0x189404a81548a17 0x28fe0f288e38c7a 0xc7a034c02500d1 0x1436389cb009e) (w 0x27ec0ea817302f2 0x7142108384863f 0xace0dd82b29483 0x1892521c3c10821))) (q (q (w 0x201c312474f8e9e 0x3c29940cf819e 0x133403081c50182 0x3fc114406189da) (w 0x104c14a82ca900f 0x14941f788ed0822 0x6f40e24295895a 0x12b613189f48597)) (q (w 0xf9a12dc02704b5 0xe6447e420d841a 0x149621389ba87cf 0x234a476c1e113cd) (w 0x8ec1b148fd884e 0x21be211886e86c7 0x23223b4c4230ed1 0x79c05948c9884e)))))) (q (q (q (q (q (w 0x1cfe1c8873e8167 0x14a23edc01d0fb5 0x7dc18f4529860a 0x12602d8048863f) (w 0x10f202dc14f0915 0x7e42ec443d83c6 0x1fe4312448b83f6 0x7e437e85f493cf)) (q (w 0x7cc2ec49f583be 0x9c1c34a4583e2 0x1a6034816e948f 0xe0421f88f110a1) (w 0x7ce0f987b282df 0x6b44c587c30c41 0x7941c089ef07de 0x24c386816f0126))) (q (q (w 0x25d44ca485182de 0x24c3868851035a 0x153c224416f82de 0x153e1ca835f06de) (w 0xb82386c09b1311 0x172429c82650fe6 0x1c340e8813b13d6 0x15f42c185270a9a)) (q (w 0xfb41f982bf058e 0x17344c58903145e 0xbac2e189330746 0x10d421f845b109a) (w 0x6b419485c10b32 0x170c44785cc8a73 0x172c24382ef0e42 0x116c10c85390fa2)))) (q (q (q (w 0x173c1948435087e 0xefa194c16f0ba2 0x4dc146814d07c6 0xb7401d8317000a) (w 0x15341b8823d04e6 0x111c1f482bb0b06 0x6b41e4898b0f82 0xe3c21a843f12b2)) (q (w 0x74409d82f70862 0x7440e789f10126 0x1aba0a6c2f70126 0x73c0e8814d13e2) (w 0x53617b850b0126 0x24c176895b03a1 0x5bc0a686b700ce 0x536194870f0652))) (q (q (w 0x10942d388e5085d 0x8640a68009090e 0x536194843f08b6 0x5be2c984d11025) (w 0x742194c14d11b9 0x108c00480930042 0x121a010c45b0432 0x1c3c0e781d113e2)) (q (w 0x1ae404986df05e6 0xca4010845b0432 0x861948709029a 0xca401087090d79) (w 0x108c4bb4021829a 0xca601085b8829b 0x121c0a689f10c11 0x73c0e8870f0c0e))))) (q (q (q (q (w 0x12cc04986df05e6 0x8422d8219087e 0x1c2430643e38652 0x182c194802107c6) (w 0x6405a40218042 0x78c21a888e8653 0x1b2427c874c87c7 0x93c26b84c30b6e)) (q (w 0x17042cc896d123a 0xf8c2e981ad0b8a 0x172c2e682ef0b86 0x39c05043e385d6) (w 0xddc129815a8143 0x7744b2819c82b7 0xbbc12f845b12da 0x286a1f1c5bd07c6))) (q (q (w 0x6b41e4891d1276 0x157c4ab85b68a17 0x95c378838903ee 0x170c1f785bb0b92) (w 0x173449983ab0b9e 0x17142e085990a16 0x741f18431071e 0x1f1450d45398b7a)) (q (w 0xe7c44d83c90842 0x24522c9c43503c6 0x16242098309058e 0xf141e689570ae6) (w 0x1c260f181ad0e2a 0x170c3a6c3c10eb9 0x11540fc85ba8f83 0xada3e2c47f0632)))) (q (q (q (w 0x21362dd87d18782 0x17343fb81ad0e7e 0x255c2af88128e7f 0x173c39f83270b6e) (w 0x17342e285c10b32 0x15cc42684148e7f 0x17142e0859912ae 0x172c161839f035a)) (q (w 0x15a42768922909b 0x11641e084150ae6 0xb0c42685b703f6 0x21361cf81ad0b96) (w 0xb740e1823d12a5 0x154c27b807d0d92 0x40c4ab82290e96 0x5844db818290a3))) (q (q (w 0x21342e188510b6e 0x172c2e285c10b32 0x1cfc1cf81ad0f8a 0x16ea0c1c5cd0fee) (w 0x60e0c181df00be 0xa342dd81f90ff1 0x10420c1c1830646 0xa3239fc8db0f82)) (q (w 0x1ae0fd884500d6 0x1b4c11481030b6e 0xe641f7873f0ae6 0x4042db473f835a) (w 0x173a080c1e10b76 0x1f142e5873f1266 0x173a39fc1830202 0x1dd41d183ef10ca)))))))))) (q (q (q (q (q (q (q (q (q (w 0x130c289875d0b86 0x40c11484f909f6 0xc9c14685b707a6 0x6b4080873f0646) (w 0x174c3e285cb0306 0x4062de83e30a72 0x16e20c1c86f09e9 0x22080c0210202)) (q (w 0x15da1f1c2f709e6 0x262c223884708c2 0x10d4318862d0b42 0xc6c26d44618792) (w 0x1b9c0f285db011a 0x221c279863508c2 0x1c6c4fe838f12ea 0x13ca230c43f08b6))) (q (q (w 0x1e4c31f453988b6 0x14e400484610aef 0x118631c845b0432 0x67439fc3a70f01) (w 0x78c00e89768f83 0x1f16010810108c2 0x45c032809113fd 0x27c0b08163000a)) (q (w 0x211628584608fef 0x116c10c87f70011 0x211430487f7803a 0x118422d821907c6) (w 0x1f1601081010f8a 0xf8c1c087c10c41 0x1aba3e0c21908b6 0xf8c3e287c10fee)))) (q (q (q (w 0x404230845b0432 0x1f440847c18042 0x6b41f787da8f8b 0x2436f847f0c1a) (w 0x118400e845b0432 0x1f6e3e080210202 0x11fc3068a090d71 0x116c10c80090dbe)) (q (w 0x1c144ea47f7803a 0x1f043ed87f69023 0x1f6e010810108c2 0x243e087930d65) (w 0x118400e845b0432 0x11863ed80210202 0xf141e682c70fe5 0x164420884131096))) (q (q (w 0x10d436d85590ace 0xf9c1c4855987de 0x2264317863504ae 0x16841f781ad0732) (w 0x86429c80090c5a 0x15dc2fb843508b6 0x116c10c85390012 0xf9c49e863a87cf)) (q (w 0x86422d85390012 0x185c2ac88ea87cf 0x1cfc1f7861d0c2a 0x162c1518211033a) (w 0x78c00e83ef035a 0x14e61c0838f086a 0x244002878f0519 0x22ea2bbc0ed05ba))))) (q (q (q (q (w 0x1cfa3e0c57707aa 0xffe3e083ff077a 0xf8c44c85390e35 0x7422d82190012) (w 0x84080846107ce 0xf543bd89188a73 0xffc18b88530e7f 0x116c10c80090bea)) (q (w 0xf8c29c8381003a 0x11841f3845b0432 0x21b229cc0210202 0x189c1ff83170e7e) (w 0x7422d82190012 0x8641f185390702 0x40423083e708b6 0x86400487930042))) (q (q (w 0x11841f3801d08b6 0x188a29cc0210202 0x17b21ffc45b07fe 0xc0c18d877d13a2) (w 0x16bc344866307fe 0x24e449e81e30c12 0x116c10c800907c6 0x40429c83e7003a)) (q (w 0x8a2080c4610042 0x1b4c26f895700d2 0x1362034c2110426 0xc24393803301fe) (w 0x17bc046831e8067 0x243c1e686250066 0xe8c03485891436 0x1a342d88665035a)))) (q (q (q (w 0x116c10c80090686 0x18f40f185d1003a 0x84c010860b0d7a 0x1892019c1010422) (w 0xcc33b40ff863e 0x13e44b040338202 0xedc28e872b0d96 0x112418484650532)) (q (w 0x255c2c485971436 0xc7e21a81e3003a 0x199430580331362 0x24176868d0b62) (w 0x174400e845b0432 0x40435e80210c7a 0xfbc1cb83828067 0xffe04882dc87cf))) (q (q (w 0x88a230c1ab100d 0x245439387e301be 0x1b2c27c81a508c2 0x78c00e83c7123e) (w 0x244488837c81bf 0x37c358824905ba 0xc241e082990606 0x16242cb8a1b0892)) (q (w 0x1a342d8866512ae 0x116c10c800905da 0x18f40f185d1003a 0x182c01986bd086a) (w 0x272206fc0210202 0x17bc04687c90496 0x8642e8800901be 0x40431e801d08b6)))))) (q (q (q (q (q (w 0x1482019c0330042 0x1b4c4ab80691172 0xd0c34685b10cca 0x116c10c85d10012) (w 0x404305863d003a 0x37e10882130042 0xca2125c55f0f71 0x2440b182dd022e)) (q (w 0x1a7c12586b71312 0x45e33b831905da 0x33e0ef80cf0bdd 0x199408b810d12ae) (w 0xc641a1868d0b62 0x116c10c85d10012 0x1ac433b860b003a 0x43601081010c7a))) (q (q (w 0x78431286e90bdd 0x434019411783be 0x10741b286f6821b 0x104c1f382bf058e) (w 0x116c35b8a0f04ae 0x92e1d185b10cca 0x92a194c25307fd 0x37c2af85730b2e)) (q (w 0x1a7c10882930cee 0xca400281610162 0xc6408681ad05da 0x8642e880090066) (w 0x8431e801d08b6 0x2342058c1010c16 0x182c0d683a31056 0xcc08682930cee)))) (q (q (q (w 0x2c408080210c7a 0x104c361836e8163 0x283c1d6835f0f6e 0x1ac41cf845b0d6e) (w 0x15cc2af85530c16 0x436048857881bf 0x434002816101bd 0x255c067806881bf)) (q (w 0x19940d6839f01be 0xbb41a1868d0b62 0x8642e880090632 0x2c4305801d08b6) (w 0x84080863d0d62 0x28dc31e40698066 0x182c35881ad0042 0xcc18c81170202))) (q (q (w 0x116c10c85d10012 0x84080863d003a 0x4d41be406980d2 0x1403482490de6) (w 0xc6417680b1021a 0x116c10c80090066 0x1744010863d003a 0x8419840338202)) (q (w 0x1c22034c0330202 0x5842f786b707de 0x1994194800513f6 0x24176868d0b62) (w 0x174400e845b0432 0x189433b83a300d2 0x2c608080210c7a 0xc6c3be89d10bdd))))) (q (q (q (q (w 0x1a342d886650606 0x116c10c85d10012 0x18f435e81e3003a 0xc7a067c0210202) (w 0x19944fd85ef0162 0x189435e868d0b62 0x182c0678329000a 0x116c10c800905da)) (q (w 0x1a4010863d003a 0x1d3a058c1010ba2 0x2403480b10632 0x18f400e845b0432) (w 0x1a608085d10042 0x843b282490c91 0x1a4019813b0202 0x2652010c1010c16))) (q (q (w 0x12ec056403383ca 0x2c617e82e080d3 0xf1c18483cf1229 0x152c3708079019f) (w 0x2b448381ab097a 0xd41ca80fb09b2 0x37e175895880f3 0xc54430410d8702)) (q (w 0xd7c2118079148e 0x1a0203cc0fb072a 0x45e158867d1046 0x8dc32f830f0a9d) (w 0xe5408b843500f2 0x187444885e680f3 0xccc48441178c6a 0x17a428f87b28497)))) (q (q (q (w 0xccc47e42938c6e 0x1e603c81170526 0xccc33688910bc1 0x18bc30b86710cde) (w 0x1e621a810d00f2 0x25f431a86d10c39 0x8403c813b0846 0x1b840678446862b)) (q (w 0x1f3405681ab097a 0x33e07d8435120e 0xc5431786d10c2d 0x1e601080790276) (w 0xc561e486e30df9 0xcc605686930981 0x1b440e8870d0c45 0xc5401043ad8276))) (q (q (w 0x230449d876c87cf 0x258c16e43ff8792 0x130604c831b03a2 0x17b21ffc3ff0041) (w 0x26c04c800502c2 0xffc09d81d10133 0x1db4419858887ff 0xffc1d089fd0792)) (q (w 0x1e41f38021006a 0x1974341865e87cf 0xc5426085e087ff 0x7cc2f044c185d6) (w 0x58426086710d06 0x19d431780210cde 0x180a03cc07907ce 0x180a1f3c6050d06))))))) (q (q (q (q (q (q (w 0xf9c21182931462 0x1f0a06fc38101be 0x17dc0b085f5142a 0x17f403c80df0c12) (w 0x26436a407980f2 0x1b1c404409983ca 0x37e002875f012e 0x1b9c2ed89fb0636)) (q (w 0x77c086809907cf 0x59c36a409983ca 0x2504034410d83be 0x12e41364167884a) (w 0x86c10e44c186a6 0xd41d084350eaa 0x264149810d0c5e 0x1e401081e5022e))) (q (q (w 0x26425985f68133 0x125437e407980f2 0xbac218838f035a 0x19cc0108035132a) (w 0x18843758a028133 0xccc05684bf0a7e 0x1a6c04c86a50212 0xcc3398021006a)) (q (w 0xce03c86390c0e 0x13e437e81f30be1 0x18fc01a81ad1416 0x19e401086b30742) (w 0x28540e740798066 0x58403c81df0133 0xcc31f82eb12b2 0x234c1d6833080f3)))) (q (q (q (w 0x8408483a1006a 0x1a8422d841b0666 0x18fc03c86ab0cf2 0x2b203cc0330d66) (w 0x1e4306410d8302 0x77c38340338066 0x20c168822280f3 0x27ec06f411781f6)) (q (w 0xc2448a40df83ee 0x23b44ab81ab0b12 0x142c019418183c6 0x218441488348357) (w 0x17ac1d386208437 0x87617580351256 0x12fc29984f901e5 0x20c05787cb01e7))) (q (q (w 0x260c1d385eb01f6 0x16b40f1821d0286 0x8401a86850cc2 0x9e210ec67305d6) (w 0x87435282938666 0x840d586730d36 0x7412541ab8066 0x281c3c1421d83c6)) (q (w 0x78c1e4839d1436 0x6c416389028497 0xb1c2ce8926858f 0x13b42a68855140a) (w 0x15f42c485830e0a 0x741e4839d1436 0x844109843503c6 0xcc604188fe85a3))))) (q (q (q (q (w 0x5040a482d10041 0x9c012826c85a3 0x102c19d8927004f 0x119c1108a0507e6) (w 0x14442a6846908ca 0x160c38286d309da 0xb1c50d857d0b12 0x78c00e83c9073a)) (q (w 0x6f40a542c7886a 0x71450d83c70612 0x88c27b86c90dc2 0x5240f180fb0106) (w 0xb44163414b8282 0x8412581490282 0x6ac01985fd0c06 0x165408488808497))) (q (q (w 0xb1e21a88550d02 0x6ae0d5824b0c0d 0x92e0848035143d 0x189a168c09701b1) (w 0x51449585f1074e 0xcee1758021006a 0x59e199825702cd 0xcec35582930d41)) (q (w 0x6ac35986790042 0xce0d5860d0066 0x1f2c057814301e5 0x3ce07d80831256) (w 0x24a4267807f0ac9 0x13b443c88390287 0x17a20d5c1e30da6 0x274a19dc6371386)))) (q (q (q (w 0x5b426184f90dfa 0x185a1d6c367035a 0x1bbc01083ad006a 0x10c4377838f0bea) (w 0x149426a43ad85d6 0x24cc31d816d0c6a 0x18bc17583a3006a 0x841d685f713fa)) (q (w 0x27ec4db8808875b 0x79438583e688cf 0xeb601983ad03be 0x165c3be82fd1095) (w 0xf140d589150b12 0x1c4c38a85df079a 0x6b437e88790546 0xfbc0f1801d086a))) (q (q (w 0x286c292857c8547 0x8a430189170a8a 0x17ec2fe85d701f6 0x78c15185ff0b3a) (w 0x20c52042a38426 0x243c1e682fd0626 0x21544258a1b0efa 0x1c1436486e11216)) (q (w 0xa8c27a84f70db6 0x78c00e843507de 0x20e4364872a8547 0x20c37e89e109ee) (w 0x1a2433185af0bda 0xa8e0f182a30c12 0x15642b981930529 0x186430e81ad0356)))))) (q (q (q (q (q (w 0x17d430b86150b3e 0x844109801d07de 0xe5c1cc85fc87cf 0x18241d1867488d3) (w 0xf9c311449588d2 0xd0c01082a3074e 0x88a151c49505d6 0x175c2cb80fb0da6)) (q (w 0x78c21a858b103a 0x16bc18f85ec87cf 0xf9c30486890cc6 0x286c07a854487cf) (w 0x1b8448b82230442 0x180c2cb858f0da6 0x17fc2ce85fb0bfa 0x78c21a858b103a))) (q (q (w 0x12cc06f86228967 0x8415183e70636 0xeb401982eb1266 0x18dc377861e81bf) (w 0x19bc51285888547 0x79434187d70c06 0x176a1d6c82d0546 0xeb61b383ad13a6)) (q (w 0x18ec084803502cd 0xcec31785f70c6a 0x59e1d680bf03e6 0xccc44f87311209) (w 0x1bbc30e43ad886a 0xa8e15183ad0c6a 0x227a1d6c9810bb5 0x17dc31a8035127e)))) (q (q (q (w 0x4241d681f30c5e 0xfa421a82a30676 0x97c0b383a5071a 0x181401a80f282cf) (w 0x1622151c5ab0ce2 0x1a0c3eb860302f6 0x78c05f83ff0546 0xe0a0bdc01d058e)) (q (w 0xc4c1db82a386ca 0x286c3be82970162 0x14c42af858904d6 0xd41cd82570a2e) (w 0x19c434c86a70356 0xb1c0f185ab0cbe 0x10f40224297803a 0x19bc32e85a90496))) (q (q (w 0x1160f1801d086a 0x19d40d585971095 0xccc10d82930cb2 0x10d414b8109008a) (w 0x276c00e817b058e 0x97c22d896508b6 0x50e0f18142808b 0x78c21a858b0d4d)) (q (w 0x50c1fa893482f7 0x1c1436486e108ca 0x19742d484f509ee 0x5ec10e886b0d3a) (w 0x7416381e3086a 0x181410e860282f7 0x197c0a185628497 0x21ac0d282230b56))))) (q (q (q (q (w 0x11942cb86d309da 0x5ec1d2838d07d2 0x78c16380450496 0x97c21a8167003a) (w 0x11606f80330042 0x17c427c80790df9 0x1e60d681f31416 0x130c36d856b0529)) (q (w 0x12ec05540df89aa 0x2304267807f0a4a 0xfbc0c9883901be 0x84c10889650d72) (w 0x16cc333869108b6 0x2ae1d181ad006a 0x88406fc3a71085 0x95c43784f50c4e))) (q (q (w 0x24941d181ad0432 0xd0c03c863f0156 0x1a8417583a3006a 0x19e422d825f0836) (w 0x183402280330042 0x288c2984079808a 0x2ae08489150fca 0xfd405582e700d1)) (q (w 0x130441182bd058a 0x199c34882570736 0x19e401a81090b66 0x1a84199845b0836) (w 0x1a44b286b880d3 0xcc22d86ab04be 0x1834010804500f2 0x25407f4033808a)))) (q (q (q (w 0x1a60f280458bde 0x16c433280cf0089 0xd403480210d1a 0x1d942c940458042) (w 0x1af435880450c7a 0xcc30580330cee 0x1a63648142808b 0x1e60f1814b022d)) (q (w 0x1a0c04ac65b0bdd 0x1894051869f05f6 0x8435e80450d52 0x1bbc31240458066) (w 0x35a055c0450066 0x250c4db805112da 0x17bc31289fb03ee 0x28c33b803501e6))) (q (q (w 0x6ac2c4877d0606 0x842d8868d0cca 0x182c055863d03c6 0x88a055c0330d7a) (w 0x55407d807d0ab6 0xd4022862511c6 0xcc33b8021037e 0xcc35e81bf147e)) (q (w 0x3c44834045808a 0x18944fd89b71012 0xd410e86a90636 0x17bc34f81e30042) (w 0x2ac022863d063e 0x19dc34685b10cca 0xce019860b0d7a 0x10ea022c96d049d)))))))) (q (q (q (q (q (q (q (w 0x26a2055c5d70106 0x3ca067c0a30e8a 0x5142d686610d0a 0x17942ec40d79256) (w 0x35e01a80d681e7 0x3ca07fca270c09 0x179a079c0ff01ae 0x208206bc60301ae)) (q (w 0x151c36984ed0216 0x17fc2fd85d711ea 0xccc10d82790c0e 0x114079810901ae) (w 0x116c27980a3019e 0x17840d688ec819f 0x18bc3398145008a 0x28c23180cf0bfa))) (q (q (w 0x33e42d82110426 0x12fc352808312dd 0x136427c814509a6 0x6b401a882d0452) (w 0x20c436640d7895a 0x259405e40f388fe 0x3cc31b825f08b6 0x11fc16786cc817b)) (q (w 0x17a419886a681e7 0x233207fc82d0d32 0x3fe07f883b0106 0x78404189bf0df9) (w 0x276c41680ff0bc2 0x97c22d896508b6 0x2f4051804501e6 0x8401980cf08c6)))) (q (q (q (w 0x115c01a8a1c808b 0x7e4215838f0c2e 0x11fc17588c503be 0x35c4c180aa817b) (w 0x7ec0fc882d0e8a 0x26bc31b40ab83be 0x70406b40cf8c6a 0x12fc2a180af019e)) (q (w 0x89c3d484f909fa 0xd40d684ad105a 0xccc08480f8819f 0x1a9206bc6350c6e) (w 0x13e40a288ef044a 0xd40d682270f52 0xfcc3f987d881f3 0x253c1e18411047e))) (q (q (w 0x130c382854b0ad6 0x5143e784d509ae 0x1a6435285ab0cbe 0x3e407a81050212) (w 0xc9c22c83c101ae 0x13cc0d68035019e 0x4b2067c4ad08b6 0x180c30283330212)) (q (w 0x116c27980ab019e 0x1ea401782828157 0xccc08488d711da 0x19c44f681ad028a) (w 0x19642d286730cde 0x2ac2fe862f0cd6 0x2f422d84f3087e 0x20c3dd40ab88c6))))) (q (q (q (q (w 0xcc0558020817b 0xfbc31140ab808a 0x88427d85130822 0x185c1e083a3035a) (w 0x1b3402c80470e66 0x432023c47f05d6 0x1d6202cc1ad006a 0x164084882d064e)) (q (w 0x1c1448d4059808e 0x13d41d2838d019f 0x6b436288d70cea 0x19bc33883330212) (w 0x11e12f804700b2 0x95c234818313e9 0xbac2eb87330c12 0x17f423f8321118a))) (q (q (w 0xe34067853a80b3 0x116c4ed88f5074a 0x181419985fd04be 0x16430281090c06) (w 0x8405580470c06 0x1552022c0450066 0x1ada023c7b907de 0xf040d68047071a)) (q (w 0x7d422c846b0766 0x182c1d0825f0d3e 0x11418c86b10cee 0xb92023c03308b6) (w 0x15ac1b8841504ca 0x135c26185270a96 0xf040d688c109aa 0x24ac2f781fb08b2)))) (q (q (q (w 0x1a7c023863d0eca 0x182c1d08021006a 0x169c18c86b10cee 0x11e019845b008a) (w 0x7d40e984df1201 0x23d403e863d0a8e 0x19dc01988cd04f2 0x8408480450c16)) (q (w 0x1a7c02386a90666 0x1fd40194047808a 0xc643194059808a 0x114019804700b2) (w 0x1cdc4f387be808f 0xcc10c804700b2 0x1842019c04508b6 0x11652285db03ee))) (q (q (w 0x1dfc31083150be9 0x29140f881df0042 0x1661d58740808f 0x11e0198899008d) (w 0x2ae2ed83a70c21 0x1b4c01085f70dfa 0x10d431c84c50b12 0x33e31f803305ea)) (q (w 0x25c00281350e81 0x35e12483ab0f92 0xf041bf813b02d1 0x130c1f783990822) (w 0x3e627d851309f2 0x9243bc818906ed 0x3fc07c863a81ff 0x8642ed820f0dfa)))))) (q (q (q (q (q (w 0xcc12481df0042 0xeac06b89fd0bee 0xcc0ef8047019e 0x11c17a82b8808f) (w 0x6ac46840478066 0x1a428e40cf8da6 0x243c37e830909ee 0x35e1e7818080d3)) (q (w 0x188403481f70bd5 0x33c2c48a1b079a 0x27cc28585ad0d0a 0x6c4410406983be) (w 0x1e411488e90426 0x162427686d301f6 0x17d2067c435098a 0x181c06785d703ee))) (q (q (w 0x1a42ff859d0bf6 0x17c2034c02103be 0x5140d688ed0b8e 0x11c03486b30c1a) (w 0xf1c06b40698042 0x1d3450d40cf9436 0x177c1d3861481af 0x167c1d3859a81f3)) (q (w 0x234437e80f90356 0x3e6369802103be 0x3c03084c70171 0x6f41598839095e) (w 0x8a40e581c50362 0x7dc2eb80fb0106 0x1b4c10982110bea 0x17ec2ce84cd09da)))) (q (q (q (w 0x15f4382885501f2 0x35c2c4801d086a 0x11c010806903be 0x1822007c03305ea) (w 0x10d440e85f501fe 0x1c1442a80f9001e 0x10d406b857d0b12 0xeac023801d05ea)) (q (w 0x1d02007c03300d2 0x3340ee8005026e 0x9241d587c9012e 0x144c521837e80c3) (w 0x13ec09d83ef0732 0x3fc37e88ed0d72 0x8410c820f0be2 0xcc12481bf03be))) (q (q (w 0x3c3068061035a 0xcc03483ab008e 0x6b4476848a801f 0x7e422b80619306) (w 0x3c23f8021008e 0xcc007847f109e 0x11e21a84c4801f 0x116c0078219090d)) (q (w 0x3c4398032801f 0x1f5c04187fc801f 0x2e6177873880d3 0x182066c745001d) (w 0x17d2030c02103f2 0x334007806103f2 0x10ac227875c80c3 0xcc17780610756))))) (q (q (q (q (w 0x18c010400f801e 0x37c433400f801e 0xfc00b874080c3 0x92413a827100e6) (w 0xfe1d58a11002f 0x5a066c1450395 0xb8200bc2ef0756 0x28b431240d78a62)) (q (w 0x162406740df801e 0x199401087650356 0x78c358868d0b62 0x182a067c00f0c7a) (w 0x196c2f780cf001e 0x37c312803305d2 0x252067c00f0d7a 0xcc1748765022e))) (q (q (w 0x37c31e862503c6 0x33c00780210d7a 0x3e403c809481f3 0x189401982e9019e) (w 0x1ac435e80df0c7a 0x8433285b10d1a 0x1dec3004079801e 0x3c03c82490c4a)) (q (w 0x101c50d40338066 0x151c2c4859706a6 0xccc10e860b0356 0x1a342d886650d3e) (w 0xcc3548109086a 0x3c31e86bd0042 0x23cc15b402181be 0x8418c80338c4a)))) (q (q (q (w 0x8642444079801e 0x1e4010800f08b6 0x215421a8690801f 0x19742d4872680f3) (w 0x33e170867c812b 0x25206fca170c49 0x37405440958cfa 0x3fe3b184f681f3)) (q (w 0x42e23988ab08dd 0x4361de819f0801 0xa3208bc20d0519 0x278c229812d8772) (w 0xfa4406413588da 0x232a09bc41306a6 0x7e4314414b803a 0x111420e84e282ab))) (q (q (w 0x5a6490836c82cf 0x25420bdc80106f9 0x10e449a41498292 0xc9414641818a3a) (w 0x62616188408307 0x10a0c9c3c91321 0x129c06280c10622 0x2c10b848d01c2)) (q (w 0x6a40d881bb037a 0x8a40e581c5014a 0x1b4c27684a1099a 0x10a005c08303c6) (w 0x85c07080c1000e 0xde2003c1a90362 0x2c111404387aa 0x35a005c0fb0da6))))))) (q (q (q (q (q (q (w 0x17f4304832d04ae 0xbac44a873308de 0x10344a440c188f2 0x1d8c226835509ee) (w 0x16240608605061e 0x3ec041800b0a8e 0x17dc00e89e90bae 0x17d405186ef0dae)) (q (w 0x17ec2ff845b0c16 0x306301860d0b3a 0x29206bc1f1093d 0x13e41118229000e) (w 0x1b2c255878b0996 0xc440e2828509d6 0x243c2268309083e 0x20c0058589098a))) (q (q (w 0x14d44f485d701f6 0x181c06b86d70bee 0x17d422d80a30182 0x18342ce85fb0bfe) (w 0x2e0fc8134800f 0x11cc4f28a2108a5 0x17d4305800703f2 0x11c423c833e800f)) (q (w 0x30636d8388814b 0x184a068c96d01a1 0x35e00786250902 0xccc212853105c5) (w 0x67e21084e2826b 0x1e5a0d2c9a30c95 0x11cc00441ab85de 0x20c19385dc8363)))) (q (q (q (w 0x83e1d5879c83a7 0x22d2108c9fb136d 0x63a109c1f70fde 0xa8a0dac179036a) (w 0x27ec2dd421b87d6 0x8862b58188843b 0x88e0ea810d08d9 0x184a112c3810de1)) (q (w 0x3f4059422780ce 0xe544cb88368167 0x1912125c01d06be 0x194432581ab1346) (w 0x195c1a184870e42 0x25c12982dc849f 0xf741ea883e84cb 0xe941d5899e84eb))) (q (q (w 0xf4c41f42798862 0x9e646182788507 0x11fc22883d90505 0x5b213cc2790632) (w 0xfc41c441af835e 0x2961f480a48507 0x1e0c25184210055 0xa4e38c88668057)) (q (w 0x2f214ac07f0595 0x20442be429781fa 0x1aea151c4350efa 0x1aa159c00f000e) (w 0x1d5c004406b864e 0x11ba15cc48108fe 0x13c16842bd88f6 0x8a2163c005058b))))) (q (q (q (q (w 0x188a165c10303c2 0x3c32842cf83e2 0xb3c39642d18d76 0x5ee16d817a859f) (w 0x19d2140c28108a1 0x1ae435d85cf096e 0x120423d82f305de 0xb6e34486630b5e)) (q (w 0xb8e21c83050889 0x2f2173c343067d 0x3240c740bd806a 0xba645a821302e6) (w 0x6d2034c1e700d1 0xc94002828d009e 0x1ffa0dac9fb0406 0xbee167863b0ec6))) (q (q (w 0xb3c31d81e7061e 0xf7c146431581fa 0xc5435c82b70252 0x24400f801b0b9e) (w 0x6e10885ed00fa 0x7e0fc82b908a9 0x13b40e58a0d0c11 0xd9c1e4844d0b12)) (q (w 0x5ea048c2cf0c76 0x1f404886af029e 0x1ae418781e7000a 0x7400d809d003e) (w 0x8442f682cf0c76 0x120422a401b8d6e 0x188a04ec1ef0123 0x1e244b7401b8036)))) (q (q (q (w 0x4a632882b30dfa 0xacc108c1ad1291 0x6c624081b0862b 0xb2a18fc09d0ca1) (w 0x81442c4321835a 0x14141fc43318c46 0x243c3b6844d0616 0x2834015433b85c6)) (q (w 0xb3c31d860913de 0x3ac22e433f86ce 0x188c08e822d01a6 0x34e0ef81e70bda) (w 0x1e92075c481085d 0x34c31d43798e3a 0x7ac37840d3859e 0x140af806486ff))) (q (q (w 0xf405a803b013e 0x6dc020403d823a 0x188c1328375016a 0xf04357811d007a) (w 0x1f5c3b680470bda 0x1ae406987e10afa 0x24bc38d81b10d76 0xb3c31d801d0dbe)) (q (w 0xbcc16e869d0686 0x1aba01ec6b70036 0x18ec1d5860902fa 0xd9c4ac40d3859e) (w 0x1b7c0d886b901a6 0xb3c31d801d0686 0x8f401e86510e36 0x1adc00d82f305ba)))))) (q (q (q (q (q (w 0x144c2a1813682fb 0x3c411484fb09fa 0x63431141378586 0x2d4020806d00e2) (w 0xdd40d68005026e 0x18241b9832901da 0x34c33a817d0d5e 0x1c6c35c8885071e)) (q (w 0xb7411e86df0362 0x194435b801b05e6 0x741a1803d0012 0xc7a01ec2cf0c76) (w 0x1142036c6b7001e 0x11cc4638277025a 0x6c16e806d0d76 0xcc4506401b8d6e))) (q (q (w 0x18ec10385ed052e 0x173c01a8a33059e 0x6c1778675007a 0x144c0c4406d8d6e) (w 0xc540d686bb09f6 0xe8c0368651001e 0x19d4519803d0b9e 0x182435b801b05de)) (q (w 0x120423982d08037 0x17b200dc6b70036 0x1474041828f1112 0x24d420f8439038a) (w 0x1b243708143121e 0xacc18a862309ee 0x198c2d78651110a 0x18ec01e85cf0d12)))) (q (q (q (w 0x1b600d86b9059e 0x119c115880105d1 0x2cc2f681ed0c46 0x11ec35d869d0666) (w 0xb3c31d86b700da 0x6c35c803d0b9e 0x2ce1e4833e80e3 0x1ae405980710d5d)) (q (w 0x1d7c45a40718036 0x17b4311846701a7 0x1b403881df03ce 0x6c35c82cf0c76) (w 0x17b4457862280db 0x18ec0ef888503ce 0x1b400d86b9059e 0x4b605986ae80e3))) (q (q (w 0x119c088845d045d 0x4de036862303da 0xc3c04180fd05f5 0x18ec03881370bda) (w 0x173c00d86b9059e 0x12540c44137807a 0x144c35780170cea 0x6b435d84fb0166)) (q (w 0x194400782b3062a 0x1c4130806d026e 0xf42e7801b0d72 0xeac096401b8d6e) (w 0x22ba01ec2ef0866 0x1e92036c6230406 0x20c07e87630a7a 0xf433a806d0bda))))) (q (q (q (q (w 0x18ec00d83030d6e 0xde433a406d859e 0x1adc159803d035a 0x1944084801b0606) (w 0x32c109403d80da 0x79c2f686230462 0x10fc01e81df110a 0xf600d82cf0c76)) (q (w 0x1ae427f89e31079 0x77c31186b7007a 0x1c619385ec80db 0x1b432880cb83c2) (w 0x1ae400d82cf0c76 0xc9c00d406d807a 0x1ae2096c03d0d72 0x19d201ec03d135a))) (q (q (w 0x1adc094842f05de 0x4b42f68083007a 0xf6167863b00da 0x1c2036c2051389) (w 0x1c6167863b0106 0x4a62c3855102cd 0x18ec32880cb1109 0x6d42f640cb859e)) (q (w 0x18ec35c862303ce 0x4b600d80cb059e 0x6c18182db074d 0xf5435786b7007a) (w 0x188c09682a5051a 0x18ec35c81e70bda 0x4b600d80cb059e 0x32c09684810d6d)))) (q (q (q (w 0x1bc2065c03d0036 0x2a407e85ed03da 0x120435c8763097a 0xc0c167863b0d6e) (w 0x2a6065803d0036 0x6c18186ff0d39 0x200c34e412d8d76 0x4de00d83030cea)) (q (w 0xccc4cd82a304b5 0x3dc09b82630d3a 0x149c2a1812d020e 0x1aec3be857d0b0e) (w 0x1c435c86b708f6 0xb3c31d801d0152 0x32c01e801b0606 0x112421c851c80e3))) (q (q (w 0x11340a183cd078a 0x11cc36486e10d72 0xacc18a86bb09ee 0x1a2433185af001e) (w 0x6c18182cf0c76 0x194435b80cb007a 0x6c436f403d80e2 0xb3c31d801d0686)) (q (w 0x1c601e85cf0d6e 0x17b408e83e10c45 0x1c444286b903ce 0xf42e782cf0c76) (w 0x1b8439589368153 0xf3419084f70d92 0x1e7424a40cb878a 0xbcc35b412d871e))))))))) (q (q (q (q (q (q (q (q (w 0x17b209bc03d0b9e 0x1d2437880cb03ee 0x188c1bf8651035a 0x10c41d586750586) (w 0x2cc357812d026e 0x182435b80710d72 0x16bc01e85cf0152 0xb3c31d86890cc6)) (q (w 0xb4200dc01b0606 0x6c353848508f2 0x6e00d86a7119e 0x1ada01ec72b0a39) (w 0x1f14137401b8036 0x544364803c80e3 0x103a01ec309121e 0x21445b40a98792))) (q (q (w 0x32e390801a8167 0x98209bc3810761 0xe0420241678702 0x6361c6801a82fb) (w 0x6a0b2c38102c9 0xe9400d41b18752 0x6de1c083ae836b 0x6a0e2c3fb0035)) (q (w 0x58400d41ed8716 0x58e0b1801a82c3 0x6a103c7330035 0x209400d42138ef2) (w 0x96e280801a8457 0x6a130c9330035 0x100c00d42978f62 0xace1c089ee8547)))) (q (q (q (w 0x6a0cec3810339 0x262400d42cf8d1e 0xb6e1c0883a85a3 0x6a111c3810445) (w 0xe04086401b8932 0xba61c0837e821b 0xa8a096c3810259 0x215c1a742fb8852)) (q (w 0x9445004315866e 0xcc60da837a863f 0x8c4117811508b9 0x39c03a8064822b) (w 0x1d611782310332 0x1f1a073c8ad0159 0x12e42ba433f8062 0xf5c19e434f8f4a))) (q (q (w 0x187c0fc84190eae 0xdce35587ab0d5a 0x187a1bac3d30eb9 0xdee007864d00da) (w 0x19341bd833d0139 0xdcc007856f001e 0x1be21b9c6a90d56 0xeec19e41fb83f6)) (q (w 0xdee0f7840908aa 0x20b427c81e50451 0xd40f98a0b0bd2 0xe640b380170ce2) (w 0x28c30289f706e6 0xdfe130892d0c9a 0x19341c0c87b0c3d 0xdfe1bf86ad001e))))) (q (q (q (q (w 0x19340f9882d01cd 0x181401a838101cf 0xbbc338825713ae 0x1c921c0c37f0d32) (w 0xe040da838b8df6 0x54c30f437f86fe 0x27dc26c415383a2 0x7f4104864d105a)) (q (w 0x4ec0ef815302ba 0xdfc50a81d1039e 0x5840a9c605006a 0xdfc35286050742) (w 0x54a0aec2ef0ce2 0x10c40d88671071e 0x7c42bd415382ba 0x90a0a9c61f02a6))) (q (q (w 0x130c1b5852f028e 0x13e4188854b0dc2 0xf2437e871f09ee 0x98c0a3c1e5035a) (w 0x7cc0db85e9105a 0xdcc32f86810862 0x1934302839506be 0xdfc3528153125a)) (q (w 0x19343a1861e82bb 0x5760ae86ad001e 0x39c121c1e90e59 0x19c412b89d7006a) (w 0x57434c815305de 0x23c0e740e78c0a 0x23e07385cb1152 0x23c002857b0c3d)))) (q (q (q (w 0x126c0e4408f9152 0x54e0d8843081cf 0x1a620aec41d070d 0x49c12d437f84ae) (w 0x5e41ea8190824f 0x8d623d823482f3 0xf2073c44b01cd 0xbcc4f4403d8dc2)) (q (w 0x19c21c0c61f074e 0x83c1c4838784ae 0x24741c786a504c2 0xbcc0cb871b0d32) (w 0x118406e85cb042e 0x135c46882290dfa 0x17a401e84f70aae 0x18dc00e81e30702))) (q (q (w 0x16ac354808f001e 0x18141b986810cbe 0x218c2e5403d93ee 0x8ac0da813b0e36) (w 0x23e30283a30782 0x23c00e88b10d31 0x23e1e0875d0ce2 0xbcc30f83291009)) (q (w 0x1a6402c83868703 0xe2421084e70276 0x1df42be86db070a 0x7ac00e83810606) (w 0xdcc30283990c3e 0x193449786ad07de 0x5144a24381807a 0x1ab41c086a5070f)))))) (q (q (q (q (q (w 0x19343028373125e 0xdfc3384381807a 0x111a12ac255002e 0x137c3708523011e) (w 0xe242af85570aba 0xfbc1c386a504aa 0xe641b9801d086a 0x88a047c3810c0a)) (q (w 0x7ac04786ad0cfe 0x1aa401e864d0c3e 0x10e3bd8042811f 0x6d40218a110545) (w 0x116c047861f0d52 0xe7c0a2802a8087 0x19fc216402b8792 0x1a9402186a9036a))) (q (q (w 0x18141b9808f0056 0x1fe40c14043807a 0x10c0f385e903be 0xb12047c61f06e6) (w 0x23c069c00501a6 0x77c0f385e913f6 0x193430f83730086 0x7f45144043807a)) (q (w 0x193402186370c3e 0x26c3e9403d807a 0x187c0218637007a 0x10e0f58114807b) (w 0x195c51c845f01ad 0xccc0a585be811f 0x23c2ee808301fa 0x7400485bf0c96)))) (q (q (q (w 0x1912047c03d0cae 0x3c4056409b834a 0xc0c09a84670942 0x191425b80350c96) (w 0x190c2d18647052e 0x1242056c657007a 0x15242a687050ad6 0x210c056877107de)) (q (w 0x17e41cf802b0c26 0x242d185bf0792 0x10d43298487003a 0x2b632b808f0caa) (w 0x23c056824f0c9d 0xaa047c03d0ca6 0x28e4056c6c10faa 0x5140d688ed0be6))) (q (q (w 0x1e5c30786b5022b 0x4d600786bf05de 0x7400481150ba9 0x3c307808f001e) (w 0xf5c3b34115811e 0x183a0c1c9e30297 0x1c8c2f941a5801e 0x7f60ef81e10faa)) (q (w 0xde4111c1ad0c1d 0xf6c2288303049f 0x95600781090c52 0x23a127c109049d) (w 0x110445141a5834a 0x13644a4843d09f6 0x93c0d28035035a 0x16d434a82c3072e))))) (q (q (q (q (w 0x95436081090cd2 0x19ec08a86b503fa 0x7400485d5026a 0x45601e808f001e) (w 0x4d608a843f090d 0x88a0d2c56b081d 0x1f4420a424f801e 0x8a418184fb0a26)) (q (w 0x4244c2824f06f2 0xe5c01e82c30baa 0x4d400786bf0d82 0x454047801d0012) (w 0xdd4166875c826b 0x540a083fc849f 0x10541b5897b0582 0x183a0a0c39106be))) (q (q (w 0x1ec2f98083019a 0xa544c281410782 0x13ec364854b0a26 0x4242da822909ee) (w 0x93c35a8223087e 0x45401e85d5090e 0x7400481350cf6 0x1ee047800f0d7e)) (q (w 0x17cc0fd820d0295 0x7843ea80cd930a 0x1afc08a807b03c6 0x7f203dc08f001e) (w 0x78c0f087d5019a 0x336047800f0d7e 0x1b0408ac45f0c51 0xee41bb4135801e)))) (q (q (q (w 0x97c0a0c18d0546 0x52e12781b504a6 0x1e6209ac135011d 0x17cc041860f028a) (w 0x5840a5800483f7 0x7ec35a800f0d7e 0x4d400785d50212 0x1ec00e8009007a)) (q (w 0x23c00786c1019a 0x4d601586b48013 0x222a0a5c1b50c1e 0x334004814b087e) (w 0x23c00786bf00f6 0xab4158838280f7 0x1204239807a811f 0x178c081864680f7))) (q (q (w 0x21741818753013a 0x1ec15782ab0696 0x33634686910686 0xabc156801d019d) (w 0x336066853b0a4e 0x17fa067c0e90501 0xf0407986850496 0xf423f831908a2)) (q (w 0x1a4415882ad019a 0x1f7413640cd8d1a 0xab415580350736 0x3c32340e9855e) (w 0x1a3423c84850d2a 0x52e1af88d481e7 0xeac34283c90495 0x243434682b1055a))))))) (q (q (q (q (q (q (w 0x3342ff81fb8d1a 0x9b4060850c83fb 0x7f4335839b006a 0xab4155801d0bfe) (w 0x3320fec5c50562 0x24bc0fe41fb83f6 0x3042b341fd8d1a 0xac415681ad10be)) (q (w 0x191c0fd866b0736 0x1e2060c01d03fa 0xab400e8703087e 0x7ec335839b0562) (w 0x17fc0608695019a 0x1a5423d86468183 0x164442e80790212 0xf429386f50a76))) (q (q (w 0x11fc004407981e6 0x264bf87ad085a 0xbcc130802b0d09 0x3362ff80c103c6) (w 0x229a0fdc1b50e35 0xabc15882ab086a 0x7f4497869483fb 0x7ec34283c9073e)) (q (w 0x30400e80cd0c8e 0x1ec36f40cd8bfe 0x33606686910f26 0xf433e87dd0ae9) (w 0x740d8866b119e 0x3342e282af055a 0xf2060c5ff0182 0x30421641fd85ea)))) (q (q (q (w 0x1e603c82e08183 0x1ec15782ad0cfa 0x3342e280c101e6 0x306346807b803a) (w 0xf2066c4830079 0x11fc01e40f388f2 0x496092803c841b 0xf2111c2eb0079)) (q (w 0x121401e424b88fa 0xa0623a803c84ab 0xf2151c2f70079 0xbb401e42cd8632) (w 0x48e091803c85d7 0xf208fc11f0079 0xc7401e42ed8636 0xbde18b803c85eb))) (q (q (w 0xf218bc3570079 0x44c01e41198232 0x4ae095803c8227 0xcaa01ec35b0079) (w 0xd0c09743198686 0xc6e1a18486825f 0xa0a004c43f0011 0x11ec17d42838732)) (q (w 0x4a61e4812885f7 0xc7634681b10f59 0x6c434a82ef0ea1 0xc74323868d001e) (w 0x3043888630863b 0x13040d182328657 0x1b7c2e280351126 0x1eb42ff838f0446))))) (q (q (q (q (w 0x191c1008481085e 0xab4155868d001e 0x19ac0608631055e 0xd3443f4201863a) (w 0x1ed416683270b8a 0x15402982af055a 0x9fc13e827b00ae 0x17fc18180c10c62)) (q (w 0x1a5418e866b0eae 0x18c40fa868d0402 0xa8c21740c18182 0x3041cc85fe83eb) (w 0xabc15682e08403 0xd7c047855d0a46 0x109c100832b0d0a 0x52a047c67d0182))) (q (q (w 0xac415682ab0792 0x10ba060c08f0d22 0x806346814b8446 0x3cc32380210d29) (w 0x804047868d04aa 0x25421381528043 0x9ec02b805500a6 0x1a34177827f04fa)) (q (w 0x10c41c780c08403 0x54c100868d05de 0x5a100c68d05de 0xfc438431d82ce) (w 0x15402980a30402 0x9fc13e827b00ae 0x227201fc68d05de 0xe3c1e480c1082e)))) (q (q (q (w 0x77c38786850e36 0xfc2e287b50036 0x23c34882b10556 0x6e346807b0c62) (w 0x1a4415882ab0f79 0x6c3358417011e 0x14c2138094807f 0x9f413d805700aa)) (q (w 0xe2c218409584fe 0xfc4388095036a 0x9ec02b805500a6 0x1ec318827f04fa) (w 0x58404c403f8d1a 0x254346807b0c62 0x14aa01fc03f03be 0x1c6c1c787df0d2e))) (q (q (w 0xab415582f30126 0x1a3403d8631055e 0x6c335867d007e 0x15ac05440218042) (w 0x9b40da85110d0a 0xe3c2ff803501d2 0x1a4415882ad0556 0x19f401f868d011e)) (q (w 0x842e2801b0cd6 0x6c03c842c8037 0x1a3404780210b8a 0xabc156803f0cfa) (w 0x64402581b88037 0x85a010c1770332 0x6c258403f8036 0x14e00d851c8097)))))) (q (q (q (q (q (w 0xa1202ac01b095d 0x6c28240578036 0x1ee00d849680f3 0xc4a047c01b091d) (w 0x6c39340958036 0x2a600d89b28133 0x2672060c01b096d 0x6c0d940e98036)) (q (w 0x31e00d80c68323 0x1b3a0d9c01b06c5 0x6c19d41b98036 0x51e00d81468403) (w 0x63200dc01b0301 0x150c1a8418187d2 0xde2528036842f 0x19213dc50700a5))) (q (q (w 0x7a43da427d82c6 0x924176896a83d3 0xa1617a828c84ff 0xaae216838f1415) (w 0x46608c812b00c9 0x11b2091c12300c9 0xb34228412b901e 0x5400981ca855b)) (q (w 0x560f786568027 0x6ba0f7c04d08a9 0x1bb4163402f805e 0x91c2f941af8412) (w 0x82608481030baa 0x3ec2f982ed035d 0x3c410480670baa 0x205403681ee80cf)))) (q (q (q (w 0x60c22941af8cae 0x7be19287668307 0x7bc4fd81eb01a5 0x17ca069c1eb0ff2) (w 0x5140d688ed022a 0x40c0f08378822b 0xae418183270be6 0x740d681150baa)) (q (w 0x190208ac155102a 0x15ca0aac1150416 0x2302104c0351446 0x128426f896f131a) (w 0x9bc1b4879e8417 0x82420a820b0a2e 0xe743da85d5006a 0x18a403381ad0586))) (q (q (w 0x205408a81550c82 0x456214800880cf 0x23d20aac1a911bd 0x19c307420b914a) (w 0x26da033c6c10f56 0x22f210ec5b7043a 0xc7c3d7878d00e6 0x8c0bc828d07ba)) (q (w 0x5e60fb8253009e 0x17ca123c77b06f9 0x3cc21742af85b6 0x16ea15cc2a30563) (w 0x18940e580830dbe 0x13b424581cb8fda 0xf040ef88370aa6 0x185a163c621089e))))) (q (q (q (q (w 0x18842dd82971496 0x127431287ed0dbe 0xb1c24581cb09d2 0x72e2fa844f03be) (w 0xb1e23d808b0c51 0xbd60ef87b50dcd 0x3cc18780ff0641 0x79c312800f0c52)) (q (w 0xfbc44f861c81ff 0xf2414343138c52 0xc4c13086211306 0x1c14276871b071e) (w 0x10d43eb857d0b12 0x11ec12a8629061e 0xbcc2fa80ff0c26 0x18440f3807d0c4a))) (q (q (w 0x3fe04685d90126 0x189431380d71309 0x1f842a4878481af 0x23e418182dd047a) (w 0x7421a861d0666 0x1c6c17982610c42 0x6c41e486170586 0xbcc130871b0c42)) (q (w 0x116c3828312850f 0x9541d582c68627 0x15243b886210e36 0x10d42fa82870626) (w 0x7a4308428784aa 0x18940078613050e 0x112143c0d701fe 0x1d243da8045861e)))) (q (q (q (w 0xac1e482c30c22 0x9840d886210c2e 0x17d443480f305e6 0x18a4497861305ea) (w 0xe3c06b843f050e 0x11422643138c4a 0x4ec4bd854d0b06 0xf2430887b503a2)) (q (w 0x3cc07f85f50056 0x18a4497861305ea 0x189406b843f050e 0x26ec2b341d18626) (w 0x74220876b0c3a 0xde218fc70f0c22 0x18741618155018e 0xc7c3a483cd00ae))) (q (q (w 0x167c20e8439086e 0x10fc17a88690c2a 0x17d406b8313071e 0x185c161892f0c26) (w 0x3cc0e886210756 0x15e31282870c52 0x187411e82570e79 0x186c224830305ba)) (q (w 0x184430b801d00ae 0x744310870f0756 0x3fc179838f0626 0xbd42fa886901e6) (w 0xa1c314892f0c26 0x18942dd80d7087e 0x1b7c2dd86250e36 0xaa02bc5bb0c4a)))))))) (q (q (q (q (q (q (q (w 0x31e31386110dce 0x18a407fc2230561 0x5563128613001e 0x10ba0e8c2230c49) (w 0x18940aa828784aa 0xf4c4e6415583a2 0xac64d6805683a3 0x279422981d107c9)) (q (w 0x184c00786250c52 0x1dfc21f80d70562 0xe8c3f341d1887e 0xc4e01a810910d2) (w 0x1c8c19381cb08a1 0xc4c0aa41cb8bb2 0x10fc06b800f0c52 0x15c15886130bea))) (q (q (w 0x72a189c1d10c22 0x6ac434898311da 0x74430883130c2e 0x35c15886130bea) (w 0x35e02b8625087e 0x72e31288730c2d 0x15aa0e8c2090ed5 0xaae2fa86250556)) (q (w 0xaac1d181ad0311 0x17d40d681cb006a 0x55402b800f0c52 0xe8c01a8a3c8557) (w 0x6d41bb42b180ae 0x8f430e82570627 0x554161878704de 0x18941d18057006a)))) (q (q (q (w 0xf041e486211432 0x35c31382b10ed6 0x15c1d1803502aa 0xac6065862484df) (w 0x14fc078894d0579 0x23ec3148511046a 0x184c312861d0116 0xd40aa82c30556)) (q (w 0x98c13781a300ae 0xb8c074408b8562 0x257c09f894f0786 0xe8c364854b0dc2) (w 0x9be50982358792 0x189c2cf86211306 0xe8c01a815501ae 0x22e04580570c22))) (q (q (w 0xac62ec88770f65 0x55402b87a501fa 0xaac309808b037e 0xb8c18782b085c7) (w 0x6fc06b862702aa 0xac604582ab0c26 0x103c0d386d50401 0x32c31083c90ed6)) (q (w 0x1b84288851311f6 0x14f429f85410c3a 0x189c30a807d0562 0xd40aa82c301ae) (w 0x189404583a300ae 0x77c11980a68117 0x103c0d181a70402 0x32c31083c90ed6))))) (q (q (q (q (w 0x1b84288851311f6 0x14fc2a0861d0942 0x185415885470a7a 0x55416180d70c4e) (w 0x18941d18057006a 0x17d404582ab0c26 0x25e4310408b8396 0xbbc48681530756)) (q (w 0x29e31280d70c4e 0x22c31282c702a9 0x8f41d188be834f 0x69c0da83770bea) (w 0x188429f83c10a22 0xb0c0c987a51322 0xc3c07e80a70c2e 0x189c0aa80570bb2))) (q (q (w 0x22c23d862901ae 0x56c11540a78c4a 0xbec0c681610772 0x56e0da82611422) (w 0x18940458155058e 0xac2fa41a783fe 0x18440d381cb8c42 0x35c31380a703fe)) (q (w 0x24341d581ca8403 0x29c0ff86110402 0x29e31280d70c4e 0x31c38f81f30fd5) (w 0x42406b86270792 0x15c2fa886902aa 0x185a063c0a70c26 0x18943d2844d0e9a)))) (q (q (q (w 0x1b8408480d70c4e 0x84427e854309ee 0x184c0aa80570bea 0x31e0638621014e) (w 0x18440a1890f0035 0xc3c18585d903e6 0x13dc36486e1018e 0x29c30985f50422)) (q (w 0x55402b86150b3e 0x56a053c0d70c4e 0x18940ef808b044a 0x29c06b861110ce) (w 0xff421080b2818f 0x8d42718371027e 0x2ce4af839f0a96 0x24740b181a311b1))) (q (q (w 0x56e2ab84d71026 0x260c0ad86c90165 0xc2c22180c70c42 0x79c2ec85f50b3e) (w 0x219c23d86290c4e 0x189405380d70c22 0x15e0aa80570116 0x10d41e489b902b5)) (q (w 0x188405c81a6818f 0x18a42fa8057018e 0x219c0f3847b0bb2 0x22c06b86270c22) (w 0x77c39680a70c4a 0xbbc0a94057814e 0x6c18589f88117 0x12053c143121e)))))) (q (q (q (q (q (w 0xee01d881f02be 0x6ec0de801312b9 0x31e0e189551016 0xc24395890f00a5) (w 0xf2405940d783ce 0x35e0a880d68167 0x33616680cd0a31 0x4620a8c1df0449)) (q (w 0x466118822f0332 0xb720aac1c508e1 0x15b440b415b8126 0x44e089812282c7) (w 0x912091c1970709 0x4ca0ccc23704f6 0x15a099c45500da 0x5bc44f41a7840a))) (q (q (w 0x190421a83ef0c6a 0x3ac31f847b04aa 0x221c1d58639085e 0x1c7a0b7c62f0862) (w 0x15a0dec30f0206 0xea0e2c3c10832 0xee3178273013e 0x77c1e480450e91)) (q (w 0x8f405288b2808b 0x27c02282bb0076 0x17dc1cc89fd044a 0x10bc239863f01e6) (w 0x18ac007864106be 0xe9c02b403b82de 0x4240a380aa808b 0x18b41af803b0b7a)))) (q (q (q (w 0x18fc07985f70732 0x3c320842f08e6 0x18e201dc16f0c56 0x54c317803b0e72) (w 0x2964d3803b8c5e 0x11cc39a800f00cd 0x3c32040ab8c7e 0x95407981478c56)) (q (w 0x95415c814682a7 0x96c01c82d0828f 0x176c08e808d016a 0x18d419988f9061e) (w 0x190418d8435014a 0x51c16183c9087e 0x5be01d842f0156 0xb7405a823d1381))) (q (q (w 0xd2c1a9830301e2 0x55428140f18586 0x46c3b0415585ba 0x206c02b8029016a) (w 0x3c41968155047a 0x150c2bf85db011a 0x6dc4fe876b0ae2 0xb0c0b7847b0c56)) (q (w 0x2ac1c783c9028e 0xec131842f0862 0x27f40e840f18c72 0xf241ce81090bee) (w 0x1c43ca41478156 0x151c29f84a10a22 0x1c601a82c311ea 0x3dc08384f30151))))) (q (q (q (q (w 0xe742fb84a900e2 0x29406083030586 0x11ec320862d0b42 0x3c42de81470c56) (w 0x54c01d86390156 0x2960f5805680e3 0x15a054c071085d 0xf7c02b406d80da)) (q (w 0x27f410481888157 0x3062fb83a10212 0x15ac39484430421 0x144419a832f0da6) (w 0x23ec260834f0a2e 0xb0c01a83a304ae 0x168431a81478212 0xec2fb89fd0c5a))) (q (q (w 0x11cc079863f04c2 0x54e315842f00e2 0x6341f48a3d0ee9 0x11cc31f814702ab) (w 0x27f431685a10852 0xe8c111825f0c6a 0x54c177862f006a 0x5520a3c62b0bee)) (q (w 0x8820aac3a3036a 0x18e40aa88fb0a22 0xd416181470182 0x18d412f862f0746) (w 0x27f40a9822305de 0xb9a060c62b0bee 0x304077c2bd01de 0x24b406041478446)))) (q (q (q (w 0x264443b40c1828e 0x16f20a3c3c903be 0x1520a9c0c1125e 0x1e603c828313ba) (w 0x3040b7c6df0b79 0x18bc17c803a8313 0x144410d80788397 0xe5c2b3856b0db6)) (q (w 0x268425c89dc80f3 0x1dd444b83eb10fa 0x95c1cb82c300f2 0x1e61978335084e) (w 0x16f4179826101e1 0x8f412341d18182 0xbd42888269105e 0xf343b5844d0ad6))) (q (q (w 0x11cc31f81530c56 0x72c0c480f30586 0x3042de82f301e2 0xd2c31a825700f2) (w 0x18b42d085850a82 0x3cc16181530c56 0x17dc0e583970312 0x18d20f5c0c10b7a)) (q (w 0x18ac31685a100f2 0x72c0c480f302a6 0x14ac06085bd0bee 0x7ac289876b079a) (w 0x3cc16184730c7e 0x72c12b83970312 0x1e621380c10b7a 0x176c0e5c9fb00ad))))))) (q (q (q (q (q (q (w 0xc0c1948005061e 0x62407984730c7e 0x3042de82f301e2 0x3044fe80788183) (w 0x54c31581d10c6a 0xec177862e80f3 0xf240c088a68077 0x190421a803b0586)) (q (w 0xee40c640c180f2 0x18e41ce80c081e3 0x30601d80790282 0x302038c26100e1) (w 0x97c038842905aa 0xec131839309e6 0x3c39a86350666 0x18fa060c0790c82))) (q (q (w 0x28c4d58075028e 0xe4c06080cb0c72 0x3c315803b04c6 0x5bc060c0790c82) (w 0x51c1798070828f 0x19041c980c10b7a 0x1c601d826300f2 0x2322060c25503e9)) (q (w 0x18d401d839707de 0x2a201dc0790c82 0xec06580710446 0x3c315807104aa) (w 0x21d201dc0790c82 0xec31e40718616 0xcd406e835280f3 0x51e0d683788153)))) (q (q (q (w 0x51a0a9c2270b7d 0x28b402b41478212 0x53e0a7805682df 0x10d407e833312d1) (w 0x1ad4007864e8303 0x9b44a582688313 0x206412c8282831b 0xb24160838506ca)) (q (w 0x1da41cc83ef0586 0x103a0e8c3990db6 0x1afa0cac415032a 0x1d742e141eb85de) (w 0x16e41e081ad06f2 0x11341e485cd0206 0x7ce2df830f03ca 0x1b4c11481ad0b71))) (q (q (w 0x40c0f281f30b12 0x7e402b41f38b7e 0x7e642c805683eb 0x10ba04ac2fd0129) (w 0x1b414241ff841a 0x8061068519041a 0x16fc007810b0ba9 0x15a100c2010217)) (q (w 0x8042e8420587ae 0x42e08585d08403 0x42a104c1ed0e8d 0x1b8406b410b9356) (w 0x23c2b083d081af 0x5ce0b98056811f 0x15a05ec0fd0179 0x1cec02b40438086))))) (q (q (q (q (w 0x7c60f880568437 0x15a0fbc1f700ad 0x55c02b42038406 0x8861ee805682af) (w 0x15a028c05100ad 0x5d402b418f831e 0x13e027805682eb 0x15a119c3d500ad)) (q (w 0x5fc02b417782ee 0x8d63b0805682ff 0x15a123c75f00ad 0x1fec02b42598f22) (w 0x9b63fc805684c7 0x15a139c3e100ad 0x146c02b427b88ba 0x61e0c38056850b))) (q (q (w 0x15a155c91300ad 0x1e3c02b42b18ef6 0x12602480568577 0x15a0c5c18b00ad) (w 0x136c02b42bd9002 0x16e02d8056858f 0x15a171c45f00ad 0x220c02b42b7856e)) (q (w 0xbd651d805685cf 0x15a17cc57700ad 0x27a402b41db83b6 0x45e08b805685fb) (w 0x15a005c00b00ad 0x9d402b405f80be 0xb16162805684eb 0x15a174c2e900ad)))) (q (q (q (w 0x5ec02b401f803e 0x86010805682f7 0x15a0bcc17900ad 0x12d402b41838306) (w 0xc7e1fb80568613 0x15a0d7c1af00ad 0x4cc02b40d381a6 0x1e94452879480af)) (q (w 0x8161028a2a8267 0x16da0e7c1f1039d 0x86a0f8c5d303e6 0x120433c432b88e6) (w 0x5dc1df432d8c8a 0xcbe25088e082ef 0xea169c08305a5 0x98c146433582de))) (q (q (w 0xd0e2a580c68677 0x1dca069c0d30cad 0x34c2f9434d812e 0x2ce0a280b281a7) (w 0xd3e13982e9024d 0x17f2093c12704e5 0x3c41154351873a 0xbee13080cb05f6)) (q (w 0x175c2f888430055 0xd0e364834286a7 0x84426c84f7006a 0x5141cf8109035a) (w 0xd4c239800a86af 0xcac421400b8076 0x1782195c03b03be 0x175c08481ad11ee)))))) (q (q (q (q (q (w 0x11cc05385f086b7 0x1b24370835b0356 0x17ac195821109ee 0x177c2cd81090016) (w 0x17742eb81ad0076 0x20cc2af400b8b6e 0x4c12240a78506 0x145447d826b0522)) (q (w 0x6ae26b84dd0d92 0x2304267807f0a6d 0x3d402585070356 0x7401a80a7020a) (w 0x53c002404b835a 0x284416a8140814f 0x17cc00580f281eb 0x982082c5dd001e))) (q (q (w 0x4140654141930e 0x41450882fa820b 0x6fc0da82b10282 0x41418e82ae820b) (w 0x6ae12a814a8283 0x11ec0a541418282 0x2a0a0c14101de 0x177400785f3037e)) (q (w 0x177400785f301fe 0x261c21741418282 0x2a401f41bf8282 0x14ec4b089310506) (w 0x14b429386d309a2 0xb92054c01d0a62 0x179c42480a9003a 0x6fc23d85dd1086)))) (q (q (q (w 0x83c2f082b90586 0x41421f859b08b6 0x302054c1410bae 0x3c2ee820f05b6) (w 0x41405485f30282 0x134c0a888a08153 0x17cc21a80a90bd6 0x178401a826e820b)) (q (w 0x166c03a82550116 0x10fc1a9839f09a6 0x17ac01581df020a 0xd3c2db85d70152) (w 0x2a42f5843f06a6 0x152436d812a80eb 0xe7c00e877106be 0x7b4446410588f6))) (q (q (w 0x1d423d810508da 0x175c05485eb06a6 0x177203ac335087e 0x3d2054c5f3001e) (w 0x2a207ac261036a 0x1d42f8848108e6 0x10b4104800a8153 0x1b7c0a580750be2)) (q (w 0x15a005c16f0152 0x17cc00785dd034e 0x2a403a85f10016 0x23ec0d68a188017) (w 0x179c07780350bba 0xe6416189870b6e 0x17c446185d70016 0xbbc2f0405780ea))))) (q (q (q (q (w 0x1d42f888c300ae 0x177202bc0a90296 0x15c2f9800f1356 0x3aa077c0750be2) (w 0x3c2ee80ef0546 0x1d42f880570be6 0x2c1d582ae80eb 0x2a4216805700ea)) (q (w 0x17ac4b985e68153 0x15c2f980750152 0x12005c5ef0016 0xac40bd40578612) (w 0x2a6092800a80eb 0x1eac06386e50641 0x6bc0c181e100ce 0x5141cf843f0b6a))) (q (q (w 0x1eaa063c16f0c82 0x13e40d781830642 0x5bc32080c70d96 0x31e35f86b5087e) (w 0x3be22a89b50099 0x1341ba87a50cf5 0x13f42a181030606 0x7e40b786410642)) (q (w 0x31c07788150f56 0x35a026c6bf087e 0x3d2063c1e70d92 0x79c09a86bf044a) (w 0x5bc320804d0d82 0x5bc0158640809b 0x134052865681af 0x104c133838881df)))) (q (q (q (w 0x65c130867b02da 0x175401f83e3041e 0x234411486fd01ba 0x155c26b856908c2) (w 0x8640d680c709ee 0x7433485b501de 0x35c35a816f0c82 0x35e35f804d03be)) (q (w 0x13dc19081fd0861 0x190433485b5018e 0xe8c33d838f02de 0x35e35f80d701de) (w 0x1e6c06ec24f0cf5 0x3be0b786410106 0x9a41db80130331 0x95c09682c30ed6))) (q (q (w 0x83c33d86a311b6 0x144c07785d504c2 0x13ec36484bf0a22 0xc3418384f709f2) (w 0x5bc32081ff0642 0x1340ef8367035a 0x45406740138d7e 0x1afc0b786410026)) (q (w 0xd0c27b40138606 0x10bc03387ab0642 0x51447685d507c6 0x4c35a8067873e) (w 0x1b0402681df0b6a 0x6b40b786410432 0x16d403340138d7e 0x6b40b786410432))))))))))) (q (q (q (q (q (q (q (q (w 0x19ec081837880cf 0x6b4217820f0f56 0x77c03386b50026 0x372067c6bf009a) (w 0x20c07d81ff0266 0x190436080cf0baa 0x19c35a801302de 0x19e35f804d03be)) (q (w 0x88c0f583790cf5 0x19c1f185d501f6 0x5bc10c81ad0026 0x5402681df0d7e) (w 0x4e02680d70d82 0x1cc01e401581a6 0x6413f80410682 0x6617582ed05ba))) (q (q (w 0x86401ec2e30159 0x2c0b78641002a 0xaac00540418026 0x190403587d4809b) (w 0x2d2033c21902de 0xaac08f80890032 0x10bc005831b013e 0x1afc10c816f07c6)) (q (w 0x2c02086b505c6 0x1afa00cc0150026 0x51c119867b0eba 0x19c18181ef05da) (w 0x243c126801a8083 0x13dc36486e10286 0x62a00dc1ad1292 0x3b415e82b10042)))) (q (q (q (w 0x88c13282dd000a 0x10410c834d0d7e 0x19c03586c10036 0x16d4334816f0c82) (w 0x1ad200dc00b03ee 0x864005801b007a 0x642ea816f0c82 0x2a009c013002a)) (q (w 0x4c307401585da 0x6602780228027 0x2a00dc2030015 0xd3c18d4021811a) (w 0x9ec4d2403d887e 0x2c08e82728083 0xf601e86de80cf 0x5f40bb406b850e))) (q (q (w 0x1417c815f04ea 0x1ce009800f0652 0x9d418480a71231 0x3c13080730113) (w 0x3c2fc40738026 0x27540708214814f 0xce418084ef0fc6 0xb740d984930606)) (q (w 0x8fc120807d0102 0x8f432281c90c96 0x27ac09f808b0842 0x5141cf877109c6) (w 0x1c14276854d014e 0x11c2be85890b06 0x210c039864f0792 0x190c21a843f0016))))) (q (q (q (q (w 0x89c315801d0b46 0x253a039c013001e 0x160c2a680a7073e 0x89c31583c9008e) (w 0x6840be40ad801e 0x9d415881770456 0x62419480ed000a 0xa4c16e823d015a)) (q (w 0x1cc176808d023e 0xf403582270c56 0xbcc21f8013001e 0xec0f48152807b) (w 0x752035c00f0146 0x7d40c24073850a 0xba432a801f803e 0x4c007803d003a))) (q (q (w 0x10bc045832c811b 0x4c007808d05e6 0x3c00f408d807a 0xbcc00980eb003a) (w 0x1a844d18126803f 0xf400f86550182 0x1ac0468013001e 0xac2fc401f8026)) (q (w 0x48c1648190807b 0x23605080d080d7 0x286370815d0891 0x1912056c2330611) (w 0xac410940b58746 0x33e09385d08183 0x5aa068c0d90015 0xd1c04a4025804a)))) (q (q (q (w 0x161c10f8216812b 0x13da069c44d0e92 0x36619080d7818e 0x263a06ec2b90025) (w 0x4a070c46d021a 0x7dc00540eb88da 0x14027808c81df 0x78400581cb136e)) (q (w 0x3d60ab8178811b 0x5c207dc24700c9 0x7840ef808d04da 0x77c136408d83c6) (w 0x784131800a820b 0x1241508022821b 0x75401c886d053e 0x140278235058e))) (q (q (w 0x8e00581cb05be 0x78c0ef808d021a 0x784005811703c2 0xe60f0800b04c6) (w 0xc7a024c2810025 0x9b4146408d8646 0x4560fa808d021b 0x1416282470225)) (q (w 0x2c17681f70396 0x8443d388fa8227 0x88c161803502aa 0x139416e867904be) (w 0x277a08bc6a1035a 0x4c00387a3057a 0x95c025411d801e 0x47408487ab040e)))))) (q (q (q (q (q (w 0x4c00380390746 0x19e2025c367001e 0x16cc16b804b0172 0x45c03e86a10cce) (w 0x3c00980070d7a 0x59c060407d8072 0x5e35e80a3002e 0x2c041804b0d41)) (q (w 0x19e40a3822305da 0xe403e8303002e 0x16cc0078013000e 0x160200bc6bd0cce) (w 0xd41d182110586 0x1f63d5814a8097 0x8f412486790096 0x4c0038039002e))) (q (q (w 0x1f200bc6bd001e 0x16cc00b86b306ae 0x4c00380390d7a 0x25c1554017801e) (w 0x13dc169804b8016 0x10bc079807d9292 0x4c00381ad0072 0x1f411140b9801e)) (q (w 0x1c0d680390172 0x21a03ec00f0026 0x3c009800701ae 0x2c05182fc810f) (w 0x21e33285b1010e 0x3fc009407d80fa 0x1401480188173 0x12fc00581cb015e)))) (q (q (q (w 0x13dc27c813b05a6 0xe40d682110e96 0x3c009800700fa 0x2e404340198212) (w 0x6600780190053 0x21e00c80830225 0x75205cc2a70675 0x1bc03b80b9030e)) (q (w 0x13c16280e5025e 0x72c0518219000a 0x1f4041800b03ee 0xcea037c019010e) (w 0x20c005806f064a 0x3c01440198032 0x9440024029802e 0x5c00c81cb0676))) (q (q (w 0xb4c27b82108033 0x5c01480190016 0x3c00980070072 0x1b7c0858007822a) (w 0x1c080801308e6 0x87407a8004802f 0x8640f981f10396 0x5e00380170ba6)) (q (w 0x38200cc0f30195 0x1c080801301e6 0x40400980170032 0xbcc0224017800e) (w 0x5940fd4019802e 0x11c2001c00300ba 0x6740d081dd0e5e 0xc04f825b00ca))))) (q (q (q (q (w 0x1409c87808007 0x1c08080130006 0x56a001c019002e 0x24bc00f401785d6) (w 0xa60d3828a8033 0x7a022c13d003d 0x1c0e9401f8572 0x1be01c802a80bb)) (q (w 0xbd2006c00d006d 0x7940de4037829e 0x1f621181d080ef 0x4a043c47b0025) (w 0x11dc009409f88e6 0x4e12580128147 0x2a05cc0c90015 0xc9400540bb8176))) (q (q (w 0x146028800a8183 0x2a064c3270015 0x48400540d78236 0x25e04b800a81c3) (w 0x2a027c04f0015 0x43c00540e58222 0x2e06a800a81e7 0x192a05fc0bf0631)) (q (w 0xfa407540d5856a 0xb7418b879681eb 0x92417787410e02 0x59c13840ff8756) (w 0xeac12482ef01fe 0x155c00e897081ff 0xfbc40a80ea8203 0x1162080c10107d2)))) (q (q (q (w 0x426064848b0512 0xff405b80110185 0x71c09981bb03b6 0x16fc041895f01fa) (w 0x116441f8303008a 0xf041e5820d011a 0x138c1b781c503ea 0x40426486c90a96)) (q (w 0xd7c1c885a30212 0x8142294011828a 0x17e2046c81508aa 0x205443940118022) (w 0x2f414482ac8187 0x51404681df0916 0x16fc2fc88150c9e 0x2360618645008a))) (q (q (w 0x145c10d832f0915 0x32c32582c311f6 0x18ac04682790446 0x30c3228035102a) (w 0x5bc2fc80450b7e 0x17407e8132811b 0x18ac15b83030192 0x17e402285bf02de)) (q (w 0xab2022c1b10c8a 0x1161448045041a 0x14fc1e189d911e9 0x12f425f830d0a96) (w 0x3f447087a10266 0xd40a2839f0106 0x18ac022800880bb 0x44327400982de))))))) (q (q (q (q (q (q (w 0x24111801184f2 0x18aa022c16f0c56 0x46004816f0022 0x11400882ef0135) (w 0x17e2004c08d0012 0x16fc4e7850d0aea 0x191412b822305e6 0x17e2008c64b05de)) (q (w 0xcc2022c2ef016a 0x236008825302ae 0x12008c01102c1 0x9ba008c011011a) (w 0x11411185a3028a 0x2432a80110c9e 0x16fc1778645006a 0x5bc03c401185e6))) (q (q (w 0x462fc8011008b 0x17e411281df0055 0x2432a816f0c56 0x70400680ae811b) (w 0x26e01a88fa801b 0x4403a808905b9 0x8f403ac08d0c9e 0x193c13a87168113)) (q (w 0x3aa057c701011a 0xf3444e83e907de 0x107c15f80090caa 0x19fc1f7889c816b) (w 0x2432a83cd016a 0x35205ac41f057e 0x2d403885830a22 0x2240048655083e)))) (q (q (q (w 0xeac32285f90732 0x1912038c08d0c9e 0x193c15f82c101fe 0x94c02640b5811a) (w 0x44181831105ba 0x2432a808d0c9e 0x1614226404d815e 0x19541e6804d053a)) (q (w 0x13605a80890012 0x19541e685870899 0x30e026829b0012 0x7c2df809b0c95) (w 0x3fc32285f9016a 0x30c28a808d0c9e 0x16406a86448137 0x224046864f0276))) (q (q (w 0x70c038843080b3 0x162427680590022 0x18ac22685830a22 0xf34026829b02de) (w 0x13604d80090caa 0x20fc02cc0ad06b1 0x193c147804d03be 0x30416e404d811a)) (q (w 0x4402c883f01da 0x259c0ef808d0c9e 0x12c004816f0c56 0x5bc315800912ce) (w 0x16604b80048097 0x14c28386d90319 0x192c16182570a52 0xe6400f820f0c8a))))) (q (q (q (q (w 0x18ac00e86430bf2 0x193c004865502de 0xed4025804d011a 0x2c401681b880e3) (w 0x4c40508295012a 0x13b425080c705c2 0x143c00285270db6 0x94c4e3850d0a2e)) (q (w 0xe641da801d047a 0x19143258257006a 0x16fc2fc80750492 0x195432185a300e2) (w 0x193c0b7862b0012 0xb6025804d011a 0x12e04680ed0c9d 0x20fc15282bb00ad))) (q (q (w 0x193c008804b05ba 0xb601680af011a 0xac32a404b8116 0x17e40b7862b0012) (w 0xb42026c64f020a 0x1341298057805a 0x15c128883e809b 0x304039404d809a)) (q (w 0x24030405785ba 0x1860b7862b0022 0x3bc026801100ad 0x6d4078831280af) (w 0xf0c43e40718c9e 0x654154834b028a 0x153428985430bf2 0x11342c185850b0e)))) (q (q (q (w 0xc4c32783c9073a 0x2fc161828f054a 0x5bc31586430b46 0x191401680090caa) (w 0xb7418180610096 0x1ce02680110c96 0x1840b7803d0c55 0x20fc03880090caa)) (q (w 0xb402b807305ee 0x134008825f05ba 0xf432740118096 0x18400887010662) (w 0x5bc315802d009a 0x3aa008c0090caa 0x44329402d8772 0x12e0278004807b))) (q (q (w 0x762026c7f101d1 0x2e05d800b02fe 0x202a004c09d0011 0x17a02bc6cb0a9a) (w 0xd6202fc0c90916 0x342014c029009e 0x24c0e7404b8096 0xb6016828c809f)) (q (w 0x8ba030c2c302c5 0x1c611880e504f6 0x342039c9bd0399 0x1ca028c0c100a2) (w 0x1204358407385ce 0x7c2e6407586f6 0x2260398639000e 0x1734358809f0dbd)))))) (q (q (q (q (q (w 0x3c0398639000e 0x12a03ac0750c9e 0x2c13d404b81de 0x56402c804a8017) (w 0x8c2025c0a90036 0x66c117408d810e 0x6c075808d01ca 0x39407d408d810e)) (q (w 0x144086409381c2 0x164327801b012b 0x24c327801b02b2 0x1c204bc64f0036) (w 0x3bc04a40718036 0x25c00385cd0042 0x91a04ac0730c72 0x35c079806501de))) (q (q (w 0x1c2e680950137 0x2560398639012e 0x22632780890d61 0x4e00980a50231) (w 0x6ac35840898112 0x226044800f0c9e 0x181c32785ad01b1 0x1d435980950112)) (q (w 0x25e33080730c72 0x27604b80870085 0x173407e80830265 0x1cc31c8673013a) (w 0x1acc04a8089061e 0x21c439860700ea 0x25a04ec6b1012e 0x60434d40978032)))) (q (q (q (w 0x2740f380970b9a 0x1acc03986390112 0x1ce358809500ea 0x1d603989ed06a1) (w 0x1e2044c39f00e5 0x2560b7806f80de 0x174a04bc00700f1 0x254039409d8402)) (q (w 0x3d42084095807a 0xab41e080570ad6 0xe406e86bd0092 0xb201cc1ad028a) (w 0xe403c402d84ee 0xf4039839f012a 0xab401680168073 0x7c35e8049059a))) (q (q (w 0x27200bc0950072 0x1cc0b7806f012e 0x16e200bc017007a 0x5bc01d8007003e) (w 0x5c30580170bf2 0xacc1b640138026 0x272a00bc07306be 0x3bc04d826d00a2)) (q (w 0x9b4011401f8042 0x28d4165402381de 0x18fc2e98023035a 0xf40b780730026) (w 0x1444294023812a 0x3bc010826d0136 0xb3a010c0230b72 0x34c161840b12e2))))) (q (q (q (q (w 0x1fa40d4803f01c6 0x15f436d801d00ee 0x1dbc2ce85890da6 0x11342c28513071e) (w 0x17dc29a871b061e 0x1cc009860d0dae 0xf42dc860b0042 0x112010c16f0046)) (q (w 0x454010803d000e 0x8e3d286768043 0x10b421782ef036d 0xe6043860a805b) (w 0xfe04380a30d79 0x82022c02100e2 0x28c1bd404980ce 0x1a1c3d040578042))) (q (q (w 0xa5c33c8035017a 0x11407e8083005a 0x642e9860d028a 0x84009803f0d7a) (w 0x5bc03980570c7e 0x8401c8042805b 0x49c01040358b72 0x11342c1854d0ee2)) (q (w 0xf24009830f03ce 0x1e40248073005a 0xfe04685d08073 0x4fc177804d0b85) (w 0x10bc2e483c313d6 0x150c2c180810a9a 0x4a422680e70a46 0xf2401f830f03ce)))) (q (q (q (w 0x16642e88087073e 0x1e400e81450072 0x1cc01680210026 0x152c0b44035806a) (w 0x2e40ec40398dc2 0x8400d8062807f 0x2940eb4043806a 0x162426680c5016e)) (q (w 0x3f418783c9089a 0x1cc010808303ce 0xd4021802d0026 0xcfa009c16f00f2) (w 0x8601881070b1a 0x22742b481c1104d 0x182a016c3c9081e 0x14414640318356))) (q (q (w 0x3e007803c806b 0x29a00ac0150095 0x1af2018c0130062 0xac021c1ab019a) (w 0x10c0f380730062 0x3c00a824300f2 0x1b414640158026 0xfe01f818e8063)) (q (w 0x71a005c01b0015 0x160c276854d033e 0x1cc1e484450b12 0x152021c013086a) (w 0x6435e402f805e 0x38413e40458ba6 0x24c01a404981ca 0x19c10e801b04da)))))))) (q (q (q (q (q (q (w 0x1940b9803e806b 0x6c07280e104f6 0x1640ba818e807f 0xa401f80d10016) (w 0x22c03a400b8036 0x5447380128053 0x182c0b7803b003a 0x12e3bb8572807f)) (q (w 0x84337404d832a 0xd1c12e804d0132 0x4c1998337068a 0x182c00a80290116) (w 0x17f2010c0530a12 0x85407b80f90416 0x843f189d50432 0xf2401d801d086a))) (q (q (w 0x22c009816f00e6 0xc1403d84f10c16 0xdb2010c0150616 0x5240d9803f1326) (w 0xec010807f010a 0xa403983c902de 0xc1418580530c16 0x148c01f4021802a)) (q (w 0xd42ce80210b2a 0x103c016804a8043 0xec21a8345068e 0x5bc30580730792) (w 0x17f2016c013002a 0xb4453803f8586 0xa4010836107da 0x4c21a80350116)))) (q (q (q (w 0x540b7803b003a 0x86039860b0792 0xdb41b5800d008d 0xb0c250854b0dc2) (w 0x165c2c782c90692 0x10d4016884b114e 0x5bc1e4803b003a 0xe441af80150616)) (q (w 0x4c30583ef00e6 0x1692006c0350042 0x10540838191004e 0xfc00a8355032a) (w 0x8640458029062a 0x14442be8705006a 0x150c2c285130b06 0x4c21a84450b0e))) (q (q (w 0x8603983c9002a 0x291c208831500d5 0xe441f7881d0eb6 0x144c2a1802106be) (w 0x16142c386db0e0a 0xf2400684450afa 0x182c0b7803b003a 0x4c21a80730432)) (q (w 0x86044800d802a 0x8b2013c56d1239 0x9c016c1a30092 0xf24010801b068a) (w 0x9e00a8073001a 0x85406d80490081 0x13c401387e313aa 0xc1421a821900f6))))) (q (q (q (q (w 0x4c015801d0616 0x90c03c800d002a 0xd140d2402780e6 0xfb41e189990a9a) (w 0x8400a8013004e 0x90c03c8145003a 0x9e03983c9001a 0x13b426f80250165)) (q (w 0x51401385970b1e 0xd4039824300f2 0x8400a830b001a 0x418a802e8043) (w 0x94248813f07e6 0x135c2b4858f0a9a 0x150c03f80850b06 0x4a402184450072))) (q (q (w 0x740a283c9073e 0xd410c824300f2 0x54009843500e6 0x892000c021001a) (w 0x182000c0010036 0x1f43ad400d805a 0x5c2a4854d0ad6 0x2c13682fe802f)) (q (w 0x2e00083c10036 0x6c0458679001a 0x18340a2839f002a 0x90c35e803b006a) (w 0x5a006c0730002 0xe7c0a2800d0016 0x1af4121803b0c1a 0x4c03980010b66)))) (q (q (q (w 0x240194001802a 0x600080c90432 0x2600d80c90121 0xa4045835d0cb1) (w 0x8ec11b8239002a 0x1b74502400b80e6 0xf2400583910f6e 0x8e433280090cce)) (q (w 0x3c00980730002 0xc8c12c40018026 0x26009800f0156 0x5403981e70325) (w 0x1b4429400b8002 0x2c30684810012 0x1e404585b90bfa 0x3c30580190486))) (q (q (w 0x24018400b8026 0x4c00780098902 0x18340f3814c801b 0x1cc305800b001a) (w 0x3c12180790002 0x9b419e400b8026 0x4c00781a7056e 0x5403486bd128e)) (q (w 0x1e400581450002 0x1cc009800f0486 0x36009800f019e 0x1a42d9805d0cf1) (w 0x2c0a28001002a 0x4c007824300f2 0x200c2e4401780e6 0xf2418780390a7a)))))) (q (q (q (q (w 0x5400b85c3008a 0x1e400581450002 0x22c00c80730486 0x4c007800d0052) (w 0x4c007800d0012 0x540348012801b 0x603981450002 0x4c00782e90019)) (q (w 0x199c000800a801b 0x642e0816f0076 0x34009800f0cca 0x3c00686650012) (w 0x261b380018026 0x2005c2490001 0x884000400d86fa 0x4e1198000801f))) (q (q (w 0x200ac05b0001 0x138400040178652 0x6e0bd80008033 0x200ec14f0001) (w 0x240474021806e 0x9618480008013 0x2013c0df0001 0xc00040298562)) (q (w 0x174400386528003 0x6000803a8007 0x9416840078022 0x3c009828c8023) (w 0xa4006400f8022 0xba4007400d85b2 0x9400a80048023 0xf2005c00b128e)))) (q (q (q (w 0xc03c40138022 0x5bc00880130002 0x6a001c01f0003 0xa009c68b003a) (w 0x194c03c860b01b2 0x13c00886650b62 0x13c00340038002 0x62003c0110002)) (q (w 0x182a00ac00105e2 0xc1c0044019800e 0x1dac01183eb0532 0x13f428985430eea) (w 0x6419081ad09f6 0x2c0818677072e 0x1994329807900be 0x3c00380030d7a))) (q (w 0xe000804f0022 0x5c09b80210009 0xc1758007002a 0x9c0068001001e) (w 0x8013000e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2472376 : (runProg 6 (evenMask 217) (s2472376,get4 s2472376 0) p2472376).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit013446.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H3_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z44 := (m.upC 1 0 [0, 9, 33] (by decide))
  have Z45 := (m.upC 1 0 [0, 17, 33] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z155 := (m.upC 3 0 [1, 11, 19] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z290 := (m.upC 5 1 [1, 13, 21] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z300 := (m.pinC 6 0 (by decide))
  have Z301 := (m.pinC 6 1 (by decide))
  have Z306 := (m.upC 6 0 [7, 38] (by decide))
  have Z315 := (m.upC 6 0 [14, 38] (by decide))
  have Z316 := (m.upC 6 0 [22, 38] (by decide))
  have Z317 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z320 := (m.upC 6 1 [7, 14] (by decide))
  have Z321 := (m.upC 6 1 [7, 22] (by decide))
  have Z322 := (m.upC 6 1 [7, 38] (by decide))
  have Z331 := (m.upC 6 1 [14, 38] (by decide))
  have Z332 := (m.upC 6 1 [22, 38] (by decide))
  have Z333 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z334 := (m.sepC 7 (by decide))
  have Z339 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z361 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z365 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z366 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z367 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z368 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z369 := (m.upC 7 1 [6, 15, 39] (by decide))
  have Z386 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z392 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z428 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z440 := (m.sepC 9 (by decide))
  have Z443 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z446 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z452 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z454 := (m.upC 9 0 [11, 1, 25] (by decide))
  have Z457 := (m.upC 9 0 [13, 1, 25] (by decide))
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
  have Z487 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z493 := (m.sepC 10 (by decide))
  have Z525 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z541 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z546 := (m.sepC 11 (by decide))
  have Z567 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z568 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z569 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z570 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z571 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z572 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z576 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z579 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z598 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z599 := (m.sepC 12 (by decide))
  have Z625 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z647 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z652 := (m.sepC 13 (by decide))
  have Z673 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z674 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z675 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z678 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z680 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z682 := (m.upC 13 1 [12, 15, 45] (by decide))
  have Z684 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z699 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z700 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z701 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z703 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z704 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z705 := (m.sepC 14 (by decide))
  have Z713 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z714 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z719 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z725 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z733 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z736 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z740 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z742 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z746 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z749 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z758 := (m.sepC 15 (by decide))
  have Z761 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z764 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z765 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z768 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z770 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z771 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z772 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z773 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z774 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z775 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z776 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z777 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z778 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z780 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z785 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z788 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z791 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z794 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z795 := (m.upC 15 1 [13, 11, 7] (by decide))
  have Z796 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z797 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z798 := (m.upC 15 1 [13, 7, 31] (by decide))
  have Z799 := (m.upC 15 1 [13, 7, 47] (by decide))
  have Z800 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z801 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z802 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z804 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z808 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z809 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z811 := (m.sepC 16 (by decide))
  have Z833 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z840 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z843 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z849 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z864 := (m.sepC 17 (by decide))
  have Z866 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z868 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z873 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z878 := (m.upC 17 0 [19, 25, 1] (by decide))
  have Z879 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z880 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z884 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z887 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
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
  have Z958 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z961 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z966 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z991 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z992 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z994 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z995 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z996 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1047 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1051 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1054 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1056 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1058 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1072 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1103 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1105 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1107 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1108 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1109 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1112 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1120 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1124 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1125 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1126 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1127 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1128 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1139 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1149 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1161 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1165 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1167 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1171 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1174 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1182 := (m.sepC 23 (by decide))
  have Z1187 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1189 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1191 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1199 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1200 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1201 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1202 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1203 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1210 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1222 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1233 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1244 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1245 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1288 := (m.sepC 25 (by decide))
  have Z1305 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1310 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1311 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1312 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1313 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1314 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1336 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1337 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1338 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1339 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1341 := (m.sepC 26 (by decide))
  have Z1389 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1390 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1447 := (m.sepC 28 (by decide))
  have Z1495 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1496 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1497 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1498 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1499 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1500 := (m.sepC 29 (by decide))
  have Z1512 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1513 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1516 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1519 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1527 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1528 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1529 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1530 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1531 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1532 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1533 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1534 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1535 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1536 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1537 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1538 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1539 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1540 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1541 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1542 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1543 := (m.upC 29 1 [25, 21, 13] (by decide))
  have Z1544 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1546 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1552 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1562 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1563 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1574 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1579 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1606 := (m.sepC 31 (by decide))
  have Z1608 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1614 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1628 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1629 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1630 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1631 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1632 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1653 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1654 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1655 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1656 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1657 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1666 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1672 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1678 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1703 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1712 := (m.sepC 33 (by decide))
  have Z1724 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1728 := (m.upC 33 0 [35, 49, 1] (by decide))
  have Z1734 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1737 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1750 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1752 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1753 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1754 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1755 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1756 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1758 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1773 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1787 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1813 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1819 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1825 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1842 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1843 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1844 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1865 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1868 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1869 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1871 := (m.pinC 36 0 (by decide))
  have Z1872 := (m.pinC 36 1 (by decide))
  have Z1873 := (m.upC 36 0 [37, 38] (by decide))
  have Z1879 := (m.upC 36 0 [38, 44] (by decide))
  have Z1880 := (m.upC 36 0 [38, 52] (by decide))
  have Z1882 := (m.upC 36 0 [32, 44] (by decide))
  have Z1885 := (m.upC 36 0 [44, 52] (by decide))
  have Z1888 := (m.lowC 36 0 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [37, 38] (by decide))
  have Z1892 := (m.upC 36 1 [37, 52] (by decide))
  have Z1896 := (m.upC 36 1 [38, 52] (by decide))
  have Z1904 := (m.lowC 36 1 [37, 38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1906 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1907 := (m.upC 37 0 [36, 39, 45] (by decide))
  have Z1908 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1911 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1913 := (m.upC 37 0 [36, 45, 53] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1931 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1933 := (m.upC 37 1 [36, 39, 45] (by decide))
  have Z1936 := (m.upC 37 1 [36, 33, 45] (by decide))
  have Z1937 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1939 := (m.upC 37 1 [36, 45, 53] (by decide))
  have Z1957 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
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
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2052 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2187 := (m.upC 42 0 [46, 34, 58] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2344 := (m.upC 45 0 [47, 37, 13] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2349 := (m.upC 45 0 [37, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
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
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2798 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2799 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z3010 := (m.upC 58 0 [56, 62, 50] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3013 := (m.upC 58 0 [56, 50, 42] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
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
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3918 := (m.pairC 2 0 38 1 (by decide))
  have Z3923 := (m.pairC 2 0 42 0 (by decide))
  have Z3925 := (m.pairC 2 0 47 0 (by decide))
  have Z3927 := (m.pairC 2 0 49 0 (by decide))
  have Z3929 := (m.pairC 2 0 50 0 (by decide))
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
  have Z3952 := (m.pairC 11 0 42 0 (by decide))
  have Z3953 := (m.pairC 11 0 47 0 (by decide))
  have Z3954 := (m.pairC 11 0 49 0 (by decide))
  have Z3955 := (m.pairC 11 0 50 0 (by decide))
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
  have Z3972 := (m.pairC 13 0 42 0 (by decide))
  have Z3973 := (m.pairC 13 0 47 0 (by decide))
  have Z3974 := (m.pairC 13 0 49 0 (by decide))
  have Z3975 := (m.pairC 13 0 50 0 (by decide))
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
  have Z3991 := (m.pairC 19 0 42 0 (by decide))
  have Z3992 := (m.pairC 19 0 47 0 (by decide))
  have Z3993 := (m.pairC 19 0 49 0 (by decide))
  have Z3994 := (m.pairC 19 0 50 0 (by decide))
  have Z3996 := (m.pairC 19 0 59 0 (by decide))
  have Z3997 := (m.pairC 19 0 61 0 (by decide))
  have Z3998 := (m.pairC 19 0 62 0 (by decide))
  have Z3999 := (m.pairC 21 0 25 0 (by decide))
  have Z4002 := (m.pairC 21 0 31 0 (by decide))
  have Z4003 := (m.pairC 21 0 32 0 (by decide))
  have Z4005 := (m.pairC 21 0 35 0 (by decide))
  have Z4006 := (m.pairC 21 0 38 0 (by decide))
  have Z4007 := (m.pairC 21 0 38 1 (by decide))
  have Z4009 := (m.pairC 21 0 42 0 (by decide))
  have Z4010 := (m.pairC 21 0 47 0 (by decide))
  have Z4011 := (m.pairC 21 0 49 0 (by decide))
  have Z4012 := (m.pairC 21 0 50 0 (by decide))
  have Z4014 := (m.pairC 21 0 59 0 (by decide))
  have Z4015 := (m.pairC 21 0 61 0 (by decide))
  have Z4016 := (m.pairC 21 0 62 0 (by decide))
  have Z4019 := (m.pairC 25 0 31 0 (by decide))
  have Z4020 := (m.pairC 25 0 32 0 (by decide))
  have Z4022 := (m.pairC 25 0 35 0 (by decide))
  have Z4023 := (m.pairC 25 0 38 0 (by decide))
  have Z4024 := (m.pairC 25 0 38 1 (by decide))
  have Z4026 := (m.pairC 25 0 42 0 (by decide))
  have Z4027 := (m.pairC 25 0 47 0 (by decide))
  have Z4028 := (m.pairC 25 0 49 0 (by decide))
  have Z4029 := (m.pairC 25 0 50 0 (by decide))
  have Z4031 := (m.pairC 25 0 59 0 (by decide))
  have Z4032 := (m.pairC 25 0 61 0 (by decide))
  have Z4033 := (m.pairC 25 0 62 0 (by decide))
  have Z4065 := (m.pairC 31 0 32 0 (by decide))
  have Z4067 := (m.pairC 31 0 35 0 (by decide))
  have Z4068 := (m.pairC 31 0 38 0 (by decide))
  have Z4069 := (m.pairC 31 0 38 1 (by decide))
  have Z4071 := (m.pairC 31 0 42 0 (by decide))
  have Z4072 := (m.pairC 31 0 47 0 (by decide))
  have Z4073 := (m.pairC 31 0 49 0 (by decide))
  have Z4074 := (m.pairC 31 0 50 0 (by decide))
  have Z4076 := (m.pairC 31 0 59 0 (by decide))
  have Z4077 := (m.pairC 31 0 61 0 (by decide))
  have Z4078 := (m.pairC 31 0 62 0 (by decide))
  have Z4079 := (m.pairC 32 0 35 0 (by decide))
  have Z4082 := (m.pairC 32 0 38 1 (by decide))
  have Z4087 := (m.pairC 32 0 42 0 (by decide))
  have Z4089 := (m.pairC 32 0 47 0 (by decide))
  have Z4091 := (m.pairC 32 0 49 0 (by decide))
  have Z4093 := (m.pairC 32 0 50 0 (by decide))
  have Z4097 := (m.pairC 32 0 59 0 (by decide))
  have Z4099 := (m.pairC 32 0 61 0 (by decide))
  have Z4101 := (m.pairC 32 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 38 0 (by decide))
  have Z4104 := (m.pairC 35 0 38 1 (by decide))
  have Z4106 := (m.pairC 35 0 42 0 (by decide))
  have Z4107 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 49 0 (by decide))
  have Z4109 := (m.pairC 35 0 50 0 (by decide))
  have Z4111 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 35 0 62 0 (by decide))
  have Z4116 := (m.pairC 38 0 42 0 (by decide))
  have Z4117 := (m.pairC 38 1 42 0 (by decide))
  have Z4118 := (m.pairC 38 0 47 0 (by decide))
  have Z4119 := (m.pairC 38 1 47 0 (by decide))
  have Z4120 := (m.pairC 38 0 49 0 (by decide))
  have Z4121 := (m.pairC 38 1 49 0 (by decide))
  have Z4122 := (m.pairC 38 0 50 0 (by decide))
  have Z4123 := (m.pairC 38 1 50 0 (by decide))
  have Z4126 := (m.pairC 38 0 59 0 (by decide))
  have Z4127 := (m.pairC 38 1 59 0 (by decide))
  have Z4128 := (m.pairC 38 0 61 0 (by decide))
  have Z4129 := (m.pairC 38 1 61 0 (by decide))
  have Z4130 := (m.pairC 38 0 62 0 (by decide))
  have Z4131 := (m.pairC 38 1 62 0 (by decide))
  have Z4140 := (m.pairC 42 0 47 0 (by decide))
  have Z4141 := (m.pairC 42 0 49 0 (by decide))
  have Z4142 := (m.pairC 42 0 50 0 (by decide))
  have Z4144 := (m.pairC 42 0 59 0 (by decide))
  have Z4145 := (m.pairC 42 0 61 0 (by decide))
  have Z4146 := (m.pairC 42 0 62 0 (by decide))
  have Z4147 := (m.pairC 47 0 49 0 (by decide))
  have Z4148 := (m.pairC 47 0 50 0 (by decide))
  have Z4150 := (m.pairC 47 0 59 0 (by decide))
  have Z4151 := (m.pairC 47 0 61 0 (by decide))
  have Z4152 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 49 0 50 0 (by decide))
  have Z4155 := (m.pairC 49 0 59 0 (by decide))
  have Z4156 := (m.pairC 49 0 61 0 (by decide))
  have Z4157 := (m.pairC 49 0 62 0 (by decide))
  have Z4159 := (m.pairC 50 0 59 0 (by decide))
  have Z4160 := (m.pairC 50 0 61 0 (by decide))
  have Z4161 := (m.pairC 50 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h22 h28 h44 h56 h58 h60 h64 h84 h89 h91 h92 h93 h95 h105 h106 h107 h123 h125
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u89 := negOk (f:=f) (i:=89) (fun eq => h89 ((cell (p:=z) (x:=24) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := posOk (f:=f) (i:=93) ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mpr h93)
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u106 := posOk (f:=f) (i:=106) ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mpr h106)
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
  have u42 := (R u106 Z2117 106)
  have u120 := (R u56 Z2859 56)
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
  have u109 := (R u121 (R u106 (R u105 Z2096 105) 106) 121)
  have good : Claims4 f s2472376 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1539,(R Z2855 u120 120),(R Z3989 u84 84)⟩,⟨Z446,(R u37 Z1882 37),Z3303,Z4118⟩,⟨Z773,(R Z2299 u41 41),Z3620,Z773⟩,⟨Z1107,Z2594,Z3875,Z1107⟩⟩,⟨⟨(R u65 Z71 65),(R (R Z1628 u28 28) u64 64),(R u57 Z2927 57),(R Z4011 u22 22)⟩,⟨(R (R u75 (R (R Z541 u67 67) u73 73) 75) u107 107),(R u101 Z1936 101),Z3339,(R Z4145 u107 107)⟩,⟨Z798,Z2371,Z3670,Z798⟩,⟨(R u83 (R u71 Z1174 71) 83),Z2663,Z3903,(R u83 (R u71 Z1174 71) 83)⟩⟩,⟨⟨(R (R Z190 u67 67) u84 84),Z1728,Z3166,Z4033⟩,⟨Z673,(R u56 Z2025 56),Z3436,Z4167⟩,⟨Z873,(R (R Z2434 u107 107) u109 109),Z3761,Z873⟩,⟨Z1305,Z2753,Z3946,Z1305⟩⟩,⟨⟨(R u71 Z331 71),(R (R (R Z1817 u67 67) u97 97) u107 107),Z3231,Z4091⟩,⟨(R u7 Z719 7),(R (R Z2191 u41 41) u44 44),Z3524,(R u7 Z719 7)⟩,⟨(R u91 (R u83 Z958 83) 91),(R u57 Z2493 57),Z3810,(R u91 (R u83 Z958 83) 91)⟩,⟨Z1512,(R Z2800 u120 120),Z3968,Z1512⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z1543,(R u56 Z2863 56),(R Z3994 u84 84)⟩,⟨Z477,(R u101 Z1892 101),(R Z3315 u120 120),Z4122⟩,⟨Z777,Z2339,Z3645,Z777⟩,⟨Z1120,(R Z2619 u19 19),Z3879,Z1120⟩⟩,⟨⟨Z141,(R (R Z1632 u28 28) u64 64),Z3095,(R Z4016 u22 22)⟩,⟨(R (R (R Z569 u11 11) u28 28) u44 44),Z1958,Z3375,(R Z4150 u60 60)⟩,⟨Z802,Z2375,Z3718,Z802⟩,⟨(R u56 Z1191 56),Z2681,(R Z3923 u107 107),(R u56 Z1191 56)⟩⟩,⟨⟨Z285,(R u106 Z1752 106),(R (R Z3181 u58 58) u64 64),Z4069⟩,⟨Z680,(R u56 Z2031 56),Z3452,Z680⟩,⟨Z884,Z2450,Z3775,Z884⟩,⟨(R Z1313 u58 58),(R u56 Z2764 56),(R Z3952 u107 107),(R Z1313 u58 58)⟩⟩,⟨⟨(R u7 Z339 7),(R Z1839 u44 44),(R Z3235 u64 64),Z4101⟩,⟨(R u71 Z740 71),(R u106 Z2260 106),Z3568,(R u71 Z740 71)⟩,⟨(R (R Z992 u19 19) u28 28),Z2560,Z3827,(R (R Z992 u19 19) u28 28)⟩,⟨(R u93 Z1527 93),Z2806,Z3973,(R u93 Z1527 93)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z1562,(R (R u56 Z2881 56) u64 64),(R Z3999 u22 22)⟩,⟨(R u106 Z481 106),(R u37 Z1906 37),Z3319,Z4128⟩,⟨Z787,Z2349,Z3654,Z787⟩,⟨Z1127,(R u56 Z2648 56),Z3883,Z1127⟩⟩,⟨⟨Z159,(R (R Z1655 u92 92) u95 95),(R (R (R Z3102 u92 92) u122 122) u123 123),Z4023⟩,⟨(R u75 Z576 75),(R u37 (R u7 Z1974 7) 37),Z3385,(R Z4155 u60 60)⟩,⟨Z811,Z2385,Z3724,Z811⟩,⟨(R u56 Z1202 56),(R (R Z2698 u84 84) u120 120),(R Z3933 u60 60),(R u56 Z1202 56)⟩⟩,⟨⟨Z293,(R u106 Z1756 106),(R (R Z3205 u122 122) u125 125),Z4074⟩,⟨Z700,(R Z2061 u120 120),Z3479,Z700⟩,⟨Z899,(R Z2459 u64 64),Z3782,Z899⟩,⟨(R (R (R Z1338 u89 89) u92 92) u122 122),(R Z2778 u22 22),(R Z3957 u60 60),(R (R (R Z1338 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z366 71),Z1865,(R (R (R Z3263 u95 95) u123 123) u125 125),Z4107⟩,⟨Z758,(R u106 Z2264 106),Z3610,Z758⟩,⟨(R (R (R Z1047 u5 5) u22 22) u29 29),(R Z2567 u58 58),Z3831,(R (R (R Z1047 u5 5) u22 22) u29 29)⟩,⟨(R u93 Z1531 93),(R u56 Z2813 56),Z3978,(R u93 Z1531 93)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z1606,(R u57 Z2920 57),(R Z4006 u22 22)⟩,⟨(R u106 Z485 106),(R u37 Z1913 37),Z3328,(R Z4140 u107 107)⟩,⟨Z794,(R u106 Z2367 106),Z3661,Z794⟩,⟨(R u83 (R u71 Z1161 71) 83),(R u56 Z2654 56),Z3895,(R u83 (R u71 Z1161 71) 83)⟩⟩,⟨⟨Z178,(R u37 (R u1 Z1672 1) 37),(R u57 Z3111 57),Z4028⟩,⟨(R (R Z625 u5 5) u29 29),(R u101 (R u71 Z2000 71) 101),Z3395,Z4160⟩,⟨(R u83 (R u65 Z849 65) 83),Z2394,Z3756,(R u83 (R u65 Z849 65) 83)⟩,⟨(R (R Z1233 u84 84) u120 120),(R u101 Z2729 101),(R Z3940 u84 84),(R (R Z1233 u84 84) u120 120)⟩⟩,⟨⟨(R u7 (R Z317 u5 5) 7),Z1787,(R (R Z3209 u122 122) u125 125),Z4079⟩,⟨Z704,(R u106 (R u105 Z2148 105) 106),Z3510,Z704⟩,⟨Z910,Z2481,Z3787,Z910⟩,⟨(R (R (R u93 Z1497 93) u95 95) u125 125),Z2796,(R Z3961 u22 22),(R (R (R u93 Z1497 93) u95 95) u125 125)⟩⟩,⟨⟨Z386,Z1870,Z3296,Z4112⟩,⟨Z768,Z2269,Z3616,Z768⟩,⟨(R u93 Z1058 93),(R (R Z2589 u113 113) u122 122),Z3866,(R u93 Z1058 93)⟩,⟨(R u93 Z1535 93),Z2832,(R Z3984 u84 84),(R u93 Z1535 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1540,(R Z2856 u120 120),(R (R Z3991 u84 84) u107 107)⟩,⟨Z452,(R u37 Z1885 37),Z3306,Z4119⟩,⟨Z774,Z2329,Z3632,Z774⟩,⟨Z1108,Z2615,Z3876,Z1108⟩⟩,⟨⟨Z87,(R (R Z1629 u28 28) u64 64),(R u57 Z3010 57),(R Z4012 u22 22)⟩,⟨Z546,(R u101 Z1937 101),Z3341,(R Z4146 u107 107)⟩,⟨Z799,(R u106 Z2372 106),Z3675,Z799⟩,⟨Z1182,(R u56 Z2666 56),Z3909,Z1182⟩⟩,⟨⟨(R (R Z270 u5 5) u22 22),(R Z1734 u42 42),Z3178,Z4065⟩,⟨Z674,(R u56 Z2028 56),Z3437,Z674⟩,⟨Z878,Z2435,Z3762,Z878⟩,⟨(R (R Z1310 u28 28) u58 58),(R u56 Z2754 56),Z3948,(R (R Z1310 u28 28) u58 58)⟩⟩,⟨⟨(R u71 Z332 71),Z1818,(R Z3232 u64 64),Z4093⟩,⟨(R u7 Z725 7),(R (R (R Z2193 u11 11) u41 41) u44 44),Z3545,(R u7 Z725 7)⟩,⟨(R u91 (R u83 Z961 83) 91),(R u57 Z2497 57),Z3820,(R u91 (R u83 Z961 83) 91)⟩,⟨Z1513,(R Z2801 u120 120),Z3969,Z1513⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z1544,(R u56 Z2869 56),(R (R Z3996 u60 60) u84 84)⟩,⟨Z478,(R u101 Z1896 101),(R Z3316 u120 120),Z4123⟩,⟨Z778,Z2343,Z3651,Z778⟩,⟨Z1124,(R u83 Z2627 83),Z3880,Z1124⟩⟩,⟨⟨Z155,Z1652,(R (R Z3099 u122 122) u123 123),Z4019⟩,⟨(R (R (R Z570 u11 11) u28 28) u44 44),(R u37 (R u7 Z1962 7) 37),Z3380,Z4151⟩,⟨Z804,(R Z2379 u109 109),Z3719,Z804⟩,⟨Z1199,Z2687,Z3925,Z1199⟩⟩,⟨⟨Z287,(R u106 Z1753 106),(R Z3183 u58 58),(R Z4071 u107 107)⟩,⟨Z682,Z2033,Z3456,Z682⟩,⟨(R Z887 u22 22),(R (R Z2456 u44 44) u64 64),Z3776,(R Z887 u22 22)⟩,⟨(R (R Z1314 u28 28) u58 58),(R u56 Z2765 56),Z3953,(R (R Z1314 u28 28) u58 58)⟩⟩,⟨⟨Z360,(R Z1842 u44 44),(R Z3236 u64 64),Z4103⟩,⟨(R u75 (R u71 Z742 71) 75),(R u106 Z2261 106),Z3569,(R u75 (R u71 Z742 71) 75)⟩,⟨(R (R Z994 u19 19) u28 28),(R Z2562 u58 58),Z3828,(R (R Z994 u19 19) u28 28)⟩,⟨(R u93 Z1528 93),(R u56 Z2807 56),Z3974,(R u93 Z1528 93)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z1563,(R (R u56 Z2884 56) u64 64),(R Z4002 u22 22)⟩,⟨(R u106 Z482 106),(R u37 Z1907 37),Z3321,Z4129⟩,⟨Z788,(R Z2351 u42 42),Z3656,Z788⟩,⟨Z1128,Z2650,Z3884,Z1128⟩⟩,⟨⟨Z160,(R Z1656 u95 95),(R (R Z3103 u92 92) u123 123),Z4024⟩,⟨(R u75 Z579 75),(R u101 (R u71 Z1988 71) 101),Z3386,Z4156⟩,⟨(R Z833 u19 19),Z2388,Z3733,(R Z833 u19 19)⟩,⟨(R Z1203 u22 22),(R (R Z2699 u84 84) u120 120),Z3935,(R Z1203 u22 22)⟩⟩,⟨⟨(R u7 Z306 7),(R u106 Z1758 106),(R (R Z3206 u122 122) u125 125),(R Z4076 u60 60)⟩,⟨Z701,(R u106 (R u105 Z2144 105) 106),Z3488,Z701⟩,⟨Z907,(R (R Z2460 u44 44) u64 64),Z3783,Z907⟩,⟨(R (R Z1339 u89 89) u122 122),Z2784,Z3958,(R (R Z1339 u89 89) u122 122)⟩⟩,⟨⟨(R u71 Z367 71),Z1866,Z3291,Z4108⟩,⟨Z761,(R u106 Z2265 106),Z3613,Z761⟩,⟨(R u93 Z1051 93),Z2579,Z3832,(R u93 Z1051 93)⟩,⟨(R u93 Z1532 93),(R u56 Z2815 56),Z3979,(R u93 Z1532 93)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z1608,(R u57 Z2922 57),(R Z4007 u22 22)⟩,⟨(R u106 Z486 106),(R u37 Z1914 37),Z3333,(R Z4141 u107 107)⟩,⟨Z795,(R u106 Z2368 106),Z3663,Z795⟩,⟨(R u71 Z1165 71),Z2657,Z3897,(R u71 Z1165 71)⟩⟩,⟨⟨Z182,(R u37 (R u1 Z1678 1) 37),(R u57 Z3116 57),Z4029⟩,⟨(R u93 Z628 93),Z2011,Z3432,Z4161⟩,⟨Z864,Z2401,Z3758,Z864⟩,⟨(R u57 Z1244 57),(R u101 Z2736 101),(R Z3941 u22 22),(R u57 Z1244 57)⟩⟩,⟨⟨(R u71 Z320 71),Z1788,Z3211,Z4082⟩,⟨Z705,(R u106 (R u105 Z2152 105) 106),Z3512,Z705⟩,⟨(R Z911 u84 84),Z2483,Z3789,(R Z911 u84 84)⟩,⟨(R (R u93 (R Z1498 u89 89) 93) u125 125),Z2797,Z3962,(R (R u93 (R Z1498 u89 89) 93) u125 125)⟩⟩,⟨⟨(R u1 Z392 1),(R u37 Z1873 37),Z3297,Z4113⟩,⟨Z770,(R Z2274 u107 107),Z3617,Z770⟩,⟨(R Z1072 u69 69),(R (R Z2591 u113 113) u122 122),Z3868,(R Z1072 u69 69)⟩,⟨(R u93 Z1536 93),Z2843,(R Z3985 u84 84),(R u93 Z1536 93)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u67 67) u69 69) u73 73) u97 97),Z1541,(R Z2857 u120 120),(R Z3992 u84 84)⟩,⟨Z454,(R u37 (R Z1888 u5 5) 37),Z3309,Z4120⟩,⟨Z775,Z2332,Z3633,Z775⟩,⟨Z1109,(R Z2616 u19 19),Z3877,Z1109⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),(R Z1630 u64 64),(R u57 Z3011 57),(R (R Z4014 u22 22) u60 60)⟩,⟨(R (R Z567 u11 11) u28 28),(R u101 Z1939 101),Z3352,Z4147⟩,⟨Z800,(R u106 Z2373 106),Z3689,Z800⟩,⟨Z1187,Z2675,Z3915,Z1187⟩⟩,⟨⟨(R (R Z272 u5 5) u22 22),(R Z1737 u42 42),(R (R Z3179 u58 58) u64 64),Z4067⟩,⟨Z675,Z2029,Z3439,Z675⟩,⟨Z879,Z2437,Z3763,Z879⟩,⟨(R (R Z1311 u28 28) u58 58),(R u56 Z2755 56),Z3949,(R (R Z1311 u28 28) u58 58)⟩⟩,⟨⟨(R u71 (R (R Z333 u67 67) u69 69) 71),Z1819,(R Z3233 u64 64),(R Z4097 u60 60)⟩,⟨(R u71 Z733 71),(R (R (R Z2194 u11 11) u41 41) u44 44),Z3564,(R u71 Z733 71)⟩,⟨(R (R u83 (R Z966 u67 67) 83) u84 84),(R u57 Z2499 57),Z3823,(R (R u83 (R Z966 u67 67) 83) u84 84)⟩,⟨Z1516,(R Z2802 u120 120),Z3970,Z1516⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z1546,(R u56 Z2875 56),(R Z3997 u84 84)⟩,⟨(R u106 Z479 106),(R (R u101 (R (R Z1904 u69 69) u97 97) 101) u109 109),Z3317,(R Z4126 u60 60)⟩,⟨Z780,Z2344,Z3652,Z780⟩,⟨Z1125,(R (R Z2641 u113 113) u123 123),Z3881,Z1125⟩⟩,⟨⟨Z156,(R (R Z1653 u92 92) u95 95),(R (R (R Z3100 u92 92) u122 122) u123 123),Z4020⟩,⟨(R (R (R Z571 u11 11) u28 28) u44 44),(R u37 (R u7 Z1971 7) 37),Z3382,Z4152⟩,⟨Z808,Z2382,Z3721,Z808⟩,⟨(R u56 Z1200 56),(R (R Z2695 u84 84) u120 120),Z3927,(R u56 Z1200 56)⟩⟩,⟨⟨Z288,Z1754,(R (R Z3184 u58 58) u64 64),Z4072⟩,⟨Z684,Z2048,Z3458,Z684⟩,⟨Z895,(R Z2457 u44 44),Z3778,Z895⟩,⟨(R (R (R Z1336 u89 89) u92 92) u122 122),(R u56 Z2767 56),Z3954,(R (R (R Z1336 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z361 71),(R Z1843 u44 44),(R (R (R Z3259 u95 95) u123 123) u125 125),Z4104⟩,⟨(R u71 Z746 71),(R u106 Z2262 106),Z3570,(R u71 Z746 71)⟩,⟨(R (R Z995 u19 19) u28 28),(R Z2563 u58 58),Z3829,(R (R Z995 u19 19) u28 28)⟩,⟨(R u93 Z1529 93),(R u56 Z2808 56),Z3975,(R u93 Z1529 93)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z1574 u27 27) u29 29),(R (R u56 Z2885 56) u64 64),(R Z4003 u22 22)⟩,⟨Z483,(R u37 Z1908 37),Z3322,Z4130⟩,⟨Z790,(R Z2354 u42 42),Z3658,Z790⟩,⟨(R u7 Z1139 7),Z2651,Z3885,(R u7 Z1139 7)⟩⟩,⟨⟨Z161,(R (R Z1657 u92 92) u95 95),(R u57 Z3106 57),(R Z4026 u107 107)⟩,⟨(R Z598 u92 92),(R u101 (R u71 Z1997 71) 101),Z3388,Z4157⟩,⟨(R u83 (R u65 Z840 65) 83),Z2389,Z3739,(R u83 (R u65 Z840 65) 83)⟩,⟨Z1210,Z2700,Z3937,Z1210⟩⟩,⟨⟨(R u7 Z315 7),Z1765,(R (R Z3207 u122 122) u125 125),Z4077⟩,⟨Z702,(R u106 (R u105 Z2145 105) 106),Z3508,Z702⟩,⟨Z908,(R (R Z2461 u44 44) u64 64),Z3784,Z908⟩,⟨(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125),Z2786,Z3959,(R (R (R u93 (R Z1495 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z368 71),Z1868,Z3293,Z4109⟩,⟨Z764,Z2266,Z3614,Z764⟩,⟨(R u93 Z1054 93),Z2583,Z3854,(R u93 Z1054 93)⟩,⟨(R u93 Z1533 93),Z2817,(R (R Z3980 u22 22) u84 84),(R u93 Z1533 93)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z1609,(R u57 Z2923 57),(R (R Z4009 u22 22) u107 107)⟩,⟨(R Z487 u73 73),Z1931,Z3335,(R Z4142 u107 107)⟩,⟨Z796,Z2369,Z3665,Z796⟩,⟨(R u83 (R u71 Z1167 71) 83),(R u56 Z2659 56),(R Z3899 u84 84),(R u83 (R u71 Z1167 71) 83)⟩⟩,⟨⟨Z185,Z1712,(R u57 Z3117 57),(R Z4031 u60 60)⟩,⟨(R (R (R Z647 u69 69) u73 73) u109 109),Z2022,Z3433,(R Z4165 u60 60)⟩,⟨Z866,Z2418,Z3759,Z866⟩,⟨(R u57 Z1245 57),(R u101 Z2742 101),Z3942,(R u57 Z1245 57)⟩⟩,⟨⟨(R u71 Z321 71),Z1791,Z3228,(R Z4087 u107 107)⟩,⟨(R u7 Z713 7),(R (R u106 Z2169 106) u122 122),Z3514,(R u7 Z713 7)⟩,⟨(R Z913 u84 84),Z2487,Z3791,(R Z913 u84 84)⟩,⟨(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125),Z2798,Z3965,(R (R (R u93 (R Z1499 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨Z440,(R u37 Z1879 37),Z3300,(R Z4116 u107 107)⟩,⟨Z771,(R u37 Z2278 37),Z3618,Z771⟩,⟨Z1103,(R (R Z2592 u113 113) u122 122),Z3873,Z1103⟩,⟨Z1537,Z2850,(R Z3987 u84 84),Z1537⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z1542,(R u56 Z2862 56),(R Z3993 u84 84)⟩,⟨Z457,(R u101 Z1889 101),(R Z3314 u120 120),Z4121⟩,⟨Z776,Z2333,Z3635,Z776⟩,⟨Z1112,(R Z2618 u19 19),Z3878,Z1112⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z1631 u28 28) u64 64),(R u57 Z3013 57),(R Z4015 u22 22)⟩,⟨(R (R Z568 u11 11) u44 44),Z1957,Z3372,Z4148⟩,⟨Z801,(R u106 Z2374 106),Z3716,Z801⟩,⟨(R u56 Z1189 56),Z2676,Z3918,(R u56 Z1189 56)⟩⟩,⟨⟨Z284,Z1750,(R (R Z3180 u58 58) u64 64),Z4068⟩,⟨Z678,(R u56 Z2030 56),Z3443,Z678⟩,⟨Z880,Z2439,Z3764,Z880⟩,⟨(R (R Z1312 u28 28) u58 58),Z2758,Z3950,(R (R Z1312 u28 28) u58 58)⟩⟩,⟨⟨Z334,Z1825,(R Z3234 u64 64),Z4099⟩,⟨(R u75 (R u71 Z736 71) 75),(R (R Z2195 u11 11) u44 44),Z3566,(R u75 (R u71 Z736 71) 75)⟩,⟨(R (R Z991 u19 19) u28 28),Z2541,Z3826,(R (R Z991 u19 19) u28 28)⟩,⟨Z1519,(R Z2805 u120 120),(R Z3972 u107 107),Z1519⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z1552,(R (R u56 Z2880 56) u64 64),(R Z3998 u84 84)⟩,⟨Z480,Z1905,Z3318,(R Z4127 u60 60)⟩,⟨Z785,Z2345,Z3653,Z785⟩,⟨Z1126,Z2647,Z3882,Z1126⟩⟩,⟨⟨Z158,(R (R Z1654 u92 92) u95 95),(R (R (R Z3101 u92 92) u122 122) u123 123),Z4022⟩,⟨(R (R Z572 u28 28) u44 44),(R u37 (R u7 Z1973 7) 37),Z3384,Z4153⟩,⟨Z809,Z2383,Z3722,Z809⟩,⟨(R u56 Z1201 56),(R (R Z2696 u84 84) u120 120),Z3929,(R u56 Z1201 56)⟩⟩,⟨⟨Z290,(R u106 Z1755 106),Z3199,Z4073⟩,⟨Z699,Z2052,Z3469,Z699⟩,⟨Z897,(R (R Z2458 u44 44) u64 64),Z3780,Z897⟩,⟨(R (R (R Z1337 u89 89) u92 92) u122 122),Z2770,Z3955,(R (R (R Z1337 u89 89) u92 92) u122 122)⟩⟩,⟨⟨(R u71 Z365 71),(R Z1844 u44 44),(R (R (R Z3260 u95 95) u123 123) u125 125),(R Z4106 u107 107)⟩,⟨(R u75 (R u71 Z749 71) 75),(R u106 Z2263 106),Z3609,(R u75 (R u71 Z749 71) 75)⟩,⟨(R Z996 u28 28),(R Z2565 u58 58),Z3830,(R Z996 u28 28)⟩,⟨(R u93 Z1530 93),(R u56 Z2811 56),(R Z3977 u60 60),(R u93 Z1530 93)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z1579 u27 27) u29 29),(R u57 Z2919 57),(R Z4005 u22 22)⟩,⟨(R u106 Z484 106),(R u37 Z1911 37),Z3324,Z4131⟩,⟨Z791,(R u106 Z2366 106),Z3660,Z791⟩,⟨(R u7 Z1149 7),(R u56 Z2653 56),Z3886,(R u7 Z1149 7)⟩⟩,⟨⟨Z164,(R u37 (R u1 Z1666 1) 37),(R u57 Z3110 57),Z4027⟩,⟨Z599,(R u101 (R u71 Z1999 71) 101),Z3390,(R Z4159 u60 60)⟩,⟨(R u65 Z843 65),Z2392,Z3746,(R u65 Z843 65)⟩,⟨Z1222,(R u37 Z2703 37),Z3939,Z1222⟩⟩,⟨⟨(R u7 Z316 7),Z1773,(R Z3208 u125 125),Z4078⟩,⟨Z703,(R u106 (R u105 Z2147 105) 106),Z3509,Z703⟩,⟨Z909,Z2475,Z3786,Z909⟩,⟨(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125),Z2788,(R Z3960 u84 84),(R (R (R u93 (R Z1496 u89 89) 93) u95 95) u125 125)⟩⟩,⟨⟨(R u71 Z369 71),Z1869,Z3294,(R Z4111 u60 60)⟩,⟨Z765,Z2268,Z3615,Z765⟩,⟨Z1056,(R (R Z2588 u113 113) u122 122),Z3861,Z1056⟩,⟨(R u93 Z1534 93),Z2821,(R Z3981 u84 84),(R u93 Z1534 93)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z1614,(R u57 Z2925 57),(R Z4010 u22 22)⟩,⟨(R u91 (R u75 Z525 75) 91),(R u101 Z1933 101),Z3337,(R (R Z4144 u60 60) u107 107)⟩,⟨Z797,Z2370,Z3666,Z797⟩,⟨(R u71 Z1171 71),(R u56 Z2660 56),(R Z3901 u22 22),(R u71 Z1171 71)⟩⟩,⟨⟨(R (R Z188 u67 67) u84 84),Z1724,Z3158,Z4032⟩,⟨Z652,(R u56 Z2023 56),Z3434,(R Z4166 u60 60)⟩,⟨Z868,(R (R Z2430 u107 107) u109 109),Z3760,Z868⟩,⟨Z1288,(R (R Z2748 u113 113) u125 125),Z3945,Z1288⟩⟩,⟨⟨(R u71 Z322 71),(R (R (R Z1813 u67 67) u97 97) u107 107),Z3230,Z4089⟩,⟨(R u7 Z714 7),Z2187,Z3515,(R u7 Z714 7)⟩,⟨(R u91 (R u83 Z954 83) 91),(R u57 Z2490 57),Z3792,(R u91 (R u83 Z954 83) 91)⟩,⟨Z1500,Z2799,Z3966,Z1500⟩⟩,⟨⟨Z443,(R u37 Z1880 37),Z3302,(R Z4117 u107 107)⟩,⟨Z772,(R u37 Z2285 37),Z3619,Z772⟩,⟨Z1105,(R Z2593 u122 122),Z3874,Z1105⟩,⟨Z1538,(R Z2853 u120 120),(R Z3988 u84 84),Z1538⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2472376 ok2472376)
