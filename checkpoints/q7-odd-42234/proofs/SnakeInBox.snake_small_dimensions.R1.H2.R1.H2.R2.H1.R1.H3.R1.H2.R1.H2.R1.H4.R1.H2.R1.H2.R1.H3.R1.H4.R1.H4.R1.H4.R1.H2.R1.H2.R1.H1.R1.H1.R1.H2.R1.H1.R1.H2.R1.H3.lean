import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib
namespace Q7.Orbit123444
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

def mult (z : Nat) := (adjacent 0 z).toNat + (adjacent 5 z).toNat + (adjacent 6 z).toNat
def bad (w : List Nat) (z : Nat) : Bool :=
  if w.contains z then decide (2 ≤ mult z) else decide (mult z = 0)
def costly (w : List Nat) (z : Nat) : Bool := w.contains z && decide (3 ≤ mult z)
def allowance : Nat := 1

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem charge (w l : List Nat) :
    l.countP (fun z => decide (0 < mult z)) + l.countP (bad w) + l.countP (costly w) ≤
      missing w l + (l.filter w.contains).countP (adjacent 0) +
      (l.filter w.contains).countP (adjacent 5) +
      (l.filter w.contains).countP (adjacent 6) := by
  unfold missing
  induction l with
  | nil => simp
  | cons z l ih =>
    cases hz : w.contains z <;>
      simp only [List.filter_cons,hz,Bool.not_true,Bool.not_false,if_true,
        Bool.false_eq_true,if_false,List.length_cons,List.countP_cons,bad,costly,mult,
        Bool.true_and,Bool.false_and] at * <;>
      rcases Bool.eq_false_or_eq_true (adjacent 0 z) with a|a <;>
      rcases Bool.eq_false_or_eq_true (adjacent 5 z) with b|b <;>
      rcases Bool.eq_false_or_eq_true (adjacent 6 z) with c|c <;>
      simp only [a,b,c,decide_eq_true_eq,Bool.toNat_true,Bool.toNat_false,ite_true,
        Bool.false_eq_true,ite_false] <;> (repeat' split) <;> omega

def PoolCut (w : List Nat) (_ : Bool) :=
  (columns true).countP (bad w) + (columns true).countP (costly w) ≤ allowance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem geometry (w : List Nat) (bounds : ∀ x ∈ w, x < 64) (nd : w.Nodup)
    (size : w.length = 48) (pairs : paired w)
    (degree : ∀ p ∈ [0, 5, 6, 56], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
  have eight := balanceBoth w bounds nd size pairs true
  have paid := charge w (columns true)
  have total : (columns true).countP (fun z => decide (0 < mult z)) + allowance = 14 := by decide +kernel
  have bound (p : Nat) (hp : p ∈ [0, 5, 6, 56]) :
      ((columns true).filter w.contains).countP (adjacent p) ≤ 2 :=
    Nat.le_trans (subsetCount _ _ _ (by decide)) (degree p hp)
  have h0 := bound 0 (by decide)
  have h1 := bound 5 (by decide)
  have h2 := bound 6 (by decide)
  unfold PoolCut
  omega
end Q7.Orbit123444
namespace Q7.Orbit123444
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
    (ports : Ports p a b c d e len = [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x (ports.symm ▸ hx))

end Q7.Orbit123444
namespace Cert123444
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
end Cert123444
namespace Cert123444
open Q7.Orbit123444
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0, 5, 6, 56]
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
end Cert123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444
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
end Q7.Orbit123444
namespace Q7.Orbit123444
open Cert123444

variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 5 6 56 = [1, 2, 3, 4, 4, 4] := by decide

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
end Q7.Orbit123444

namespace Q7.Orbit123444
open Cert123444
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0, 5, 6, 56]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))


end Q7.Orbit123444


open Q7.Orbit123444 Cert123444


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


-- A source-format decoder only: returns the existing certified Prog, preserving each w4.
def packedGroup : Nat → Nat → Prog
  | 0, x =>
    let mask : Nat := 1152921504606846975
    .w4 (x &&& mask) ((x >>> 60) &&& mask)
      ((x >>> 120) &&& mask) (x >>> 180)
  | d + 1, x =>
    let n := 240 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s2176902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 68726792364093) (lf 286725) (lf 286725)) (node (lf 128105521160357) (lf 128655075131446) (lf 128105521160357) (lf 128105521160357)) (lf 9371810785588483047582) (lf 8523604059)) (node (node (lf 46732801122323) (lf 3195157) (lf 46732801122323) (lf 46732801122323)) (lf 62125695672361) (lf 127007486189767) (lf 135805726941351)) (node (node (lf 120409073885339) (lf 3342687) (lf 120409073885339) (lf 120409073885339)) (lf 9076653868811560468630) (lf 15906611405) (lf 59930565189709)) (node (node (lf 2617548835) (lf 13422362641) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 135254427353238) (lf 131407411994799))) (node (node (node (lf 110512261243017) (lf 69826438225983) (lf 110512261243017) (lf 110512261243017)) (node (lf 129205167038635) (lf 119859653066816) (lf 129205167038635) (lf 129205167038635)) (lf 106115691323553) (lf 6241853521)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (lf 7084346957107568115856) (lf 3837319128084159954952) (lf 7047274569)) (node (node (lf 10537361557) (lf 3309947) (lf 10537361557) (lf 10537361557)) (lf 3825639449) (lf 13893198023) (lf 132507057873069)) (node (node (lf 125905692598437) (lf 17046683665) (lf 125905692598437) (lf 125905692598437)) (lf 139100906021037) (lf 14564270233) (lf 508967238281003088))) (node (node (node (lf 1679517) (lf 141304358904001) (lf 1679517) (lf 1679517)) (node (lf 15906218155) (lf 125358553464916) (lf 15906218155) (lf 15906218155)) (lf 1859781) (lf 57731139018789)) (node (node (lf 3246771085906328846344) (lf 3195197) (lf 3246771085906328846344) (lf 3246771085906328846344)) (lf 101716973740197) (lf 8560262142083443753096) (lf 132506789404873)) (node (node (lf 6375596055) (lf 15704342533) (lf 6375596055) (lf 6375596055)) (lf 864792845495992472) (lf 101553901283135817486237712) (lf 9298240007368015970476)) (node (node (lf 56628003266595) (lf 98967321215016) (lf 56628003266595) (lf 56628003266595)) (lf 35738356244511) (lf 120960977551514) (lf 132506789224625))) (node (node (node (lf 139273) (lf 3211529) (lf 139273) (lf 139273)) (node (lf 11879702699) (lf 139653278580836) (lf 11879702699) (lf 11879702699)) (lf 14295867589) (lf 1044961022799544484)) (node (node (lf 101715094446217) (lf 3227975) (lf 101715094446217) (lf 101715094446217)) (lf 34638307581975) (lf 5436448837) (lf 131407546245291)) (node (node (lf 35736342749209) (lf 15704342535) (lf 35736342749209) (lf 35736342749209)) (lf 105015911211163) (lf 119311307415701) (lf 69826438291535)) (node (node (lf 26940786663433) (lf 109963242962996) (lf 26940786663433) (lf 26940786663433)) (lf 106115691405487) (lf 68725718556701) (lf 2023607)))) (node (node (node (node (lf 172037) (lf 141304224522429) (lf 172037) (lf 172037)) (node (lf 6789194545579406164104) (lf 105565599039546) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 35738356260897) (lf 12913288357382577569822)) (node (node (lf 46732801187861) (lf 3211543) (lf 46732801187861) (lf 46732801187861)) (lf 91882494582086001678942224) (lf 1892551) (lf 8781695141208057757862)) (node (node (lf 119859250954395) (lf 3342701) (lf 119859250954395) (lf 119859250954395)) (lf 31339772813337) (lf 6376005711) (lf 62129722662989)) (node (node (lf 1351717) (lf 14630469649) (lf 1351717) (lf 1351717)) (lf 68723570810925) (lf 5973385289) (lf 140203773452463))) (node (node (node (lf 237585) (lf 141304358887647) (lf 237585) (lf 237585)) (node (lf 128655344124075) (lf 131954281152576) (lf 128655344124075) (lf 128655344124075)) (lf 141300197728433) (lf 423388948413939744)) (node (node (lf 10256524826167014998022) (lf 3227943) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 12550840499) (lf 119310502125705) (lf 62129454227529)) (node (node (lf 12684894365) (lf 1187845) (lf 12684894365) (lf 12684894365)) (lf 3825541145) (lf 16040714439) (lf 139104127639757)) (node (node (lf 125355869667493) (lf 100065759117336) (lf 125355869667493) (lf 125355869667493)) (lf 139101174472885) (lf 6376104027) (lf 508966138500743216))) (node (node (node (lf 385041) (lf 141304291786944) (lf 385041) (lf 385041)) (node (lf 12684992677) (lf 138552693194836) (lf 12684992677) (lf 12684992677)) (lf 124258371551428) (lf 57181383196708)) (node (node (lf 3246879176145877762056) (lf 3277119) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 99517816152213) (lf 1486246156383649867) (lf 132506789388457)) (node (node (lf 10805829783) (lf 1187847) (lf 10805829783) (lf 10805829783)) (lf 1531963) (lf 132505178579145) (lf 62129856929895)) (node (node (lf 88859811084653856798556166) (lf 109962437656616) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 69823350956087) (lf 6241869901) (lf 9445818464107209818288))) (node (node (node (lf 1187977) (lf 3195149) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 139653412798566) (lf 11745452199) (lf 11745452199)) (lf 125907840344261) (lf 61029808136231)) (node (node (lf 7969714099905612644488) (lf 3195211) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 279253966913847318) (lf 7315497029) (lf 131407411765419)) (node (node (lf 2214830105) (lf 10200743953) (lf 2214830105) (lf 2214830105)) (lf 855787295844155546) (lf 120960776315028) (lf 110621361574202983892762670)) (node (node (lf 3837174991453258285064) (lf 126455917625396) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 106115691372703) (lf 121510733455517) (lf 1024059)))) (node (node (node (node (lf 188423) (lf 140754468700348) (lf 188423) (lf 188423)) (node (lf 8560118009301034123400) (lf 125356808634426) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 292768064666533920) (lf 140202699612367)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (lf 132503030849709) (lf 48933166964805) (lf 1908841)) (node (node (lf 2214830101) (lf 3309935) (lf 2214830101) (lf 2214830101)) (lf 4362543159) (lf 6375989319) (lf 68726792429645)) (node (node (lf 55528894275619) (lf 15435874321) (lf 55528894275619) (lf 55528894275619)) (lf 95509714816837451367415836) (lf 48933972287513) (lf 9372026984762365821102))) (node (node (node (lf 368669) (lf 1153061708850118878) (lf 368669) (lf 368669)) (node (lf 4094042157) (lf 119860189937736) (lf 4094042157) (lf 4094042157)) (lf 7121298999747529801888) (lf 50583441113120)) (node (node (lf 12282175639) (lf 3244331) (lf 12282175639) (lf 12282175639)) (lf 31339638464533) (lf 128107668971721) (lf 57731139051561)) (node (node (lf 14832607389) (lf 12214255621) (lf 14832607389) (lf 14832607389)) (lf 106115288719529) (lf 5436465229) (lf 132507057823917)) (node (node (lf 1368103) (lf 116558433779736) (lf 1368103) (lf 1368103)) (lf 139100905971869) (lf 423388948615217178) (lf 132507192074417))) (node (node (node (lf 1302673) (lf 3195139) (lf 1302673) (lf 1302673)) (node (lf 1433647) (lf 128657491050586) (lf 1433647) (lf 1433647)) (lf 55531042054213) (lf 128108474425509)) (node (node (lf 119307280507029) (lf 3178821) (lf 119307280507029) (lf 119307280507029)) (lf 103915996881045) (lf 129207314784459) (lf 1080992019110461608)) (node (node (lf 12819095707) (lf 12214255623) (lf 12819095707) (lf 12819095707)) (lf 279256166205571098) (lf 1744981) (lf 69826572574823)) (node (node (lf 127005875364007) (lf 126455112319016) (lf 127005875364007) (lf 127005875364007)) (lf 34638576148511) (lf 68725718605909) (lf 2023603))) (node (node (node (lf 1543675923) (lf 3326221) (lf 1543675923) (lf 1543675923)) (node (lf 16040452263) (lf 138554572243056) (lf 16040452263) (lf 16040452263)) (lf 1630279) (lf 57181517430822)) (node (node (lf 7969822190145161560200) (lf 3342673) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 105015642841255) (lf 13758980293) (lf 1062978719843958954)) (node (node (lf 88521357631641) (lf 12080021521) (lf 88521357631641) (lf 88521357631641)) (lf 35738222026805) (lf 14967054535) (lf 132507192090799)) (node (node (lf 101716168335525) (lf 139650057355316) (lf 101716168335525) (lf 101716168335525)) (lf 105015911309487) (lf 139103053717661) (lf 876635)))) (node (node (node (node (lf 40134926082057) (lf 2089087) (lf 40134926082057) (lf 40134926082057)) (node (lf 10994736874783114616866) (lf 138550948364346) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 106115691421881) (lf 1144036915530023070)) (node (node (lf 98966516727957) (lf 3244321) (lf 98966516727957) (lf 98966516727957)) (lf 106114751766697) (lf 3837319128084159971396) (lf 57731273498665)) (node (node (lf 6241361941) (lf 3187075) (lf 6241361941) (lf 6241361941)) (lf 35737953542169) (lf 14027448523) (lf 110016824868412175078228012)) (node (node (lf 55528894341157) (lf 16107044881) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472891) (lf 729113) (lf 62129856946257))) (node (node (node (lf 1286289) (lf 9445881518900173848766) (lf 1286289) (lf 1286289)) (node (lf 7315365933) (lf 131954818023496) (lf 7315365933) (lf 7315365933)) (lf 9445602264933327044768) (lf 15772475619)) (node (node (lf 13745439023113) (lf 3244337) (lf 13745439023113) (lf 13745439023113)) (lf 30789882642452) (lf 7969930299079227113608) (lf 7047028777)) (node (node (lf 2214846487) (lf 14227767301) (lf 2214846487) (lf 2214846487)) (lf 106115288703129) (lf 5436448841) (lf 139104127590573)) (node (node (lf 30239724216359) (lf 128653061865496) (lf 30239724216359) (lf 30239724216359)) (lf 9298023808193998979228) (lf 122610245001371) (lf 141303419347153))) (node (node (node (lf 1695903) (lf 3318163) (lf 1695903) (lf 1695903)) (node (lf 3154468903) (lf 126459138850916) (lf 3154468903) (lf 3154468903)) (lf 11953940565911115702276) (lf 128108474179749)) (node (node (lf 119307280507017) (lf 3293509) (lf 119307280507017) (lf 119307280507017)) (lf 846776247694688404) (lf 15772377291) (lf 1925227)) (node (node (lf 14966841503) (lf 14227767303) (lf 14966841503) (lf 14966841503)) (lf 103916399648923) (lf 48384216432660) (lf 69826572574767)) (node (node (lf 126456052433063) (lf 139649252048936) (lf 126456052433063) (lf 126456052433063)) (lf 96114251527134608856825886) (lf 6241820701) (lf 2089207))) (node (node (node (lf 29138736029715) (lf 3260687) (lf 29138736029715) (lf 29138736029715)) (lf 35737416622121) (lf 13893181639) (lf 135805726957799)) (node (node (lf 10404224882845128286226) (lf 3211615) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 9076653869361651925158) (lf 14832771277) (lf 68727060930667)) (node (node (lf 725166411895472272) (lf 12482723857) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504365) (lf 14966907031) (lf 140203907735759)) (node (node (lf 128105521160359) (lf 116560447045686) (lf 128105521160359) (lf 128105521160359)) (lf 140200551866527) (lf 1135028616763637916) (lf 2072701))))) (node (node (node (node (node (lf 286739) (lf 68726725247036) (lf 286739) (lf 286739)) (node (lf 128104447385737) (lf 131953610063926) (lf 128104447385737) (lf 128104447385737)) (lf 9371806279240076607646) (lf 6376087583)) (node (node (lf 29139004497941) (lf 3227925) (lf 29139004497941) (lf 29139004497941)) (lf 62126769446957) (lf 15503794375) (lf 131407143297191)) (node (node (lf 120409073901723) (lf 3178861) (lf 120409073901723) (lf 120409073901723)) (lf 1515577) (lf 8707854109071898132676) (lf 59930565189677)) (node (node (lf 2885984291) (lf 13422960712) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 1108007568620961942) (lf 140203773485263))) (node (node (node (lf 92369178460297) (lf 69826371108926) (lf 92369178460297) (lf 92369178460297)) (node (lf 129205167055019) (lf 125357211287616) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744817) (lf 6241853473)) (node (node (lf 30238247673875) (lf 3309861) (lf 30238247673875) (lf 30238247673875)) (lf 8855234388183685070992) (lf 128106595147973) (lf 7047274537)) (node (node (lf 12684861595) (lf 3342715) (lf 12684861595) (lf 12684861595)) (lf 35737953443865) (lf 14966972619) (lf 139104127639781)) (node (node (lf 125906229469349) (lf 17046839422) (lf 125906229469349) (lf 125906229469349)) (lf 139100906021021) (lf 119311307448473) (lf 508967238281003056))) (node (node (node (lf 1679533) (lf 141304224686273) (lf 1679533) (lf 1679533)) (node (lf 11879686309) (lf 126458065109076) (lf 11879686309) (lf 11879686309)) (lf 1663175) (lf 59930162274341)) (node (node (lf 3246879176145877778452) (lf 3277117) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 101716973740181) (lf 1663051) (lf 132506789404841)) (node (node (lf 6375858207) (lf 16107044869) (lf 6375858207) (lf 6375858207)) (lf 833265998702641304) (lf 114912858317001) (lf 9298226494919463764140)) (node (node (lf 56628540137507) (lf 100066832859176) (lf 56628540137507) (lf 56628540137507)) (lf 69823350956091) (lf 122060489179290) (lf 9445818464107210014928))) (node (node (node (lf 270353) (lf 3227913) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 128658296356966) (lf 11879702695) (lf 11879702695)) (lf 15369609413) (lf 1062975421309026468)) (node (node (lf 119307280490633) (lf 3260743) (lf 119307280490633) (lf 119307280490633)) (lf 34088619008038) (lf 6241787981) (lf 130307900334251)) (node (node (lf 2214846489) (lf 16107044871) (lf 2214846489) (lf 2214846489)) (lf 102816351084699) (lf 121510330671253) (lf 69826438291503)) (node (node (lf 26940786647049) (lf 116560312827956) (lf 26940786647049) (lf 26940786647049)) (lf 106115691405471) (lf 105181121517887267174711324) (lf 1040509)))) (node (node (node (node (lf 303109) (lf 139104127525053) (lf 303109) (lf 303109)) (node (lf 8560118009301034123428) (lf 109963645616186) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 35738356162593) (lf 14967070927)) (node (node (lf 83417800140907063963435012) (lf 3227927) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 91882494649641645491191824) (lf 15503843527) (lf 9076843046387410583718)) (node (node (lf 119859250970779) (lf 3162479) (lf 119859250970779) (lf 119859250970779)) (lf 3825655861) (lf 7449747535) (lf 62129722662957)) (node (node (lf 29139809902627) (lf 14630920282) (lf 29139809902627) (lf 29139809902627)) (lf 68723570810909) (lf 729173) (lf 9372026984762366017742))) (node (node (node (lf 368657) (lf 141304358887615) (lf 368657) (lf 368657)) (node (lf 1417261) (lf 138551351017536) (lf 1417261) (lf 1417261)) (lf 141300197728417) (lf 51683221241888)) (node (node (lf 10256632915856606773254) (lf 3309863) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12550856883) (lf 128106595147913) (lf 62129454227497)) (node (node (lf 14832378013) (lf 10200743941) (lf 14832378013) (lf 14832378013)) (lf 106115288719541) (lf 16040845519) (lf 139104127639725)) (node (node (lf 125356406538405) (lf 102264782405656) (lf 125356406538405) (lf 125356406538405)) (lf 139101174472877) (lf 6241869899) (lf 141303419363565))) (node (node (node (lf 647185) (lf 141304157569216) (lf 647185) (lf 647185)) (node (lf 15906218149) (lf 139652204838996) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 486445941139210276)) (node (node (lf 88520954929301) (lf 3309887) (lf 88520954929301) (lf 88520954929301)) (lf 103916265447589) (lf 13893214411) (lf 128108474212521)) (node (node (lf 12819112095) (lf 10200743943) (lf 12819112095) (lf 12819112095)) (lf 4228358203) (lf 941365585509941392) (lf 69826572574827)) (node (node (lf 100617059377319) (lf 116559507521576) (lf 100617059377319) (lf 100617059377319)) (lf 69823350956079) (lf 8389369947) (lf 9445818464106941382832))) (node (node (node (lf 1319057) (lf 3244301) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 131957099724906) (lf 12819226795) (lf 12819226795)) (lf 125908377215173) (lf 60480119693382)) (node (node (lf 7969822190145161576596) (lf 3293515) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 34088551759894) (lf 7315628109) (lf 1071986469458690250)) (node (node (lf 4362346525) (lf 10201735192) (lf 4362346525) (lf 4362346525)) (lf 846779546229620890) (lf 118761551593620) (lf 132507192090855)) (node (node (lf 3837174995301750325256) (lf 128654940913716) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 140200686117047) (lf 139103053766861) (lf 1040491)))) (node (node (node (node (lf 319495) (lf 1153060608667254972) (lf 319495) (lf 319495)) (node (lf 8560118009301034107016) (lf 126456320278586) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 292768064666468384) (lf 140202699612319)) (node (node (lf 117108525703317) (lf 3277083) (lf 117108525703317) (lf 117108525703317)) (lf 106114751783081) (lf 40136939708425) (lf 62129454243941)) (node (node (lf 4093911069) (lf 3342703) (lf 4093911069) (lf 4093911069)) (lf 3825655849) (lf 7449731143) (lf 68726792429613)) (node (node (lf 29140078370853) (lf 15436226662) (lf 29140078370853) (lf 29140078370853)) (lf 106115557187765) (lf 5973385241) (lf 9372026984762097385646))) (node (node (node (lf 630813) (lf 1153061708850118846) (lf 630813) (lf 630813)) (node (lf 7315267629) (lf 125357748158536) (lf 7315267629) (lf 7315267629)) (lf 9445602264933595545776) (lf 15504023779)) (node (node (lf 12282224791) (lf 3309867) (lf 12282224791) (lf 12282224791)) (lf 33538661720085) (lf 119311039013001) (lf 7584161865)) (node (node (lf 8117414157133615939732) (lf 12482723845) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 106115288719513) (lf 5436465225) (lf 139104396091597)) (node (node (lf 25841275035683) (lf 119856968712216) (lf 25841275035683) (lf 25841275035683)) (lf 7084401006900703232156) (lf 122610379350219) (lf 141303419363537))) (node (node (node (lf 1433745) (lf 3219847) (lf 1433745) (lf 1433745)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 55531042086981) (lf 125909316706469)) (node (node (lf 88520954929289) (lf 3195205) (lf 88520954929289) (lf 88520954929289)) (lf 846777897163571364) (lf 14698537163) (lf 1049465172316979368)) (node (node (lf 14966579355) (lf 12482723847) (lf 14966579355) (lf 14966579355)) (lf 105016045559979) (lf 51132995510293) (lf 62129856897103)) (node (node (lf 100067236446375) (lf 128654135607336) (lf 100067236446375) (lf 100067236446375)) (lf 69823216705591) (lf 51133398294557) (lf 1859763))) (node (node (node (lf 1812111379) (lf 3162383) (lf 1812111379) (lf 1812111379)) (node (lf 16040583343) (lf 139654083887216) (lf 16040583343) (lf 16040583343)) (lf 56630151028807) (lf 495453140528185382)) (node (node (lf 1269787) (lf 3195229) (lf 1269787) (lf 1269787)) (lf 105015642841239) (lf 14832738507) (lf 1071985919098699946)) (node (node (lf 106113677910173) (lf 12080783412) (lf 106113677910173) (lf 106113677910173)) (lf 35738222026797) (lf 14967054487) (lf 140203907735783)) (node (node (lf 128104447402149) (lf 102266795671606) (lf 128104447402149) (lf 128104447402149)) (lf 105015911309471) (lf 1135028616763703500) (lf 876603)))) (node (node (node (node (lf 79790579942186610048679940) (lf 8523735135) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 10994736881380318609451) (lf 139650460008506) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 141300197744829) (lf 6376104017)) (node (node (lf 116558702772373) (lf 3277089) (lf 116558702772373) (lf 116558702772373)) (lf 132503030833321) (lf 3246987285079943315464) (lf 7584161895)) (node (node (lf 6241624093) (lf 3195259) (lf 6241624093) (lf 6241624093)) (lf 4362543157) (lf 14027448519) (lf 132507057873125)) (node (node (lf 88253503491431971867082756) (lf 16107315312) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 103916399665325) (lf 5973286937) (lf 62129856946225))) (node (node (node (lf 1417361) (lf 1148553160883421374) (lf 1417361) (lf 1417361)) (node (lf 11879686315) (lf 138551887888456) (lf 11879686315) (lf 11879686315)) (lf 9445602263833815416992) (lf 1892579)) (node (node (lf 18143619768329) (lf 3260721) (lf 18143619768329) (lf 18143619768329)) (lf 32988905898004) (lf 8560226109437932765320) (lf 132506789404901)) (node (node (lf 4228128799) (lf 14630469637) (lf 4228128799) (lf 4228128799)) (lf 101716973658265) (lf 62127843418185) (lf 9298240007368016167116)) (node (node (lf 56628003282983) (lf 131951596797976) (lf 56628003282983) (lf 56628003282983)) (lf 1564735) (lf 122060556427466) (lf 141303419347121))) (node (node (node (lf 1695919) (lf 3326211) (lf 1695919) (lf 1695919)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 13758963909) (lf 130307497435301)) (node (node (lf 119309428007063) (lf 3342661) (lf 119309428007063) (lf 119309428007063)) (lf 846777897163456660) (lf 1053962173398221003) (lf 7449976939)) (node (node (lf 8191210140627843104918) (lf 14630469639) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399583387) (lf 414379549934518292) (lf 69826438324327)) (node (node (lf 1384489) (lf 100067638165556) (lf 1384489) (lf 1384489)) (lf 96114251527134608588390430) (lf 8389369933) (lf 17114783927))) (node (node (node (lf 46730922074131) (lf 3293455) (lf 46730922074131) (lf 46730922074131)) (lf 62125695688745) (lf 1646791) (lf 131407277777095)) (node (node (lf 10404368998033204142098) (lf 3244383) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 9076653869361651925142) (lf 15906513101) (lf 62129722712141)) (node (node (lf 864779649745649808) (lf 12483436602) (lf 864779649745649808) (lf 864779649745649808)) (lf 33539064504349) (lf 135254830153926) (lf 140203907735727)) (node (node (lf 101716705222821) (lf 119858981978166) (lf 101716705222821) (lf 101716705222821)) (lf 140200551833775) (lf 1135028616360984732) (lf 8389501021))))) (node (node (node (node (node (lf 1161947396767268868) (lf 141304224653533) (lf 1161947396767268868) (lf 1161947396767268868)) (node (lf 128105521225897) (lf 138550679928886) (lf 128105521225897) (lf 128105521225897)) (lf 1581121) (lf 8523604047)) (node (node (lf 46731190542357) (lf 3277077) (lf 46731190542357) (lf 46731190542357)) (lf 62126769446953) (lf 1695943) (lf 9076870068535266394310)) (node (node (lf 102265185861787) (lf 3195245) (lf 102265185861787) (lf 102265185861787)) (lf 35737953558581) (lf 1695823) (lf 68726792478797)) (node (node (lf 2886000675) (lf 14227767313) (lf 2886000675) (lf 2886000675)) (lf 68723839311917) (lf 135254830006422) (lf 140203773485231))) (node (node (node (lf 109961364504713) (lf 141304358953199) (lf 109961364504713) (lf 109961364504713)) (node (lf 102266259734699) (lf 126456722931776) (lf 102266259734699) (lf 102266259734699)) (lf 141300197744801) (lf 6241787937)) (node (node (lf 30238650343447) (lf 3162407) (lf 30238650343447) (lf 30238650343447)) (lf 8855301943827497320592) (lf 119311039013063) (lf 57731273269289)) (node (node (lf 14832345243) (lf 57349) (lf 14832345243) (lf 14832345243)) (lf 4362543145) (lf 16040714443) (lf 130307900350669)) (node (node (lf 125906229502117) (lf 92369177608216) (lf 125906229502117) (lf 125906229502117)) (lf 106115557138605) (lf 119311240331416) (lf 508967238280806448))) (node (node (node (lf 112161730035856) (lf 141304291885296) (lf 112161730035856) (lf 112161730035856)) (node (lf 12685025453) (lf 128657088397396) (lf 12685025453) (lf 12685025453)) (lf 1859783) (lf 59380608049220)) (node (node (lf 3246879172297385738248) (lf 3309885) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 103915996995749) (lf 58829979623499) (lf 128108608430249)) (node (node (lf 3468267126628559306774) (lf 16912449541) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 864792845495894168) (lf 132505178595533) (lf 9298240007367613317292)) (node (node (lf 56628540203047) (lf 102265856147496) (lf 56628540203047) (lf 56628540203047)) (lf 35738356211759) (lf 1810525) (lf 9445818464107210014896))) (node (node (node (lf 401425) (lf 3326217) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 131956831289446) (lf 12819243183) (lf 12819243183)) (lf 15369674949) (lf 1062977070777794724)) (node (node (lf 119309428007061) (lf 3342663) (lf 119309428007061) (lf 119309428007061)) (lf 34088619008022) (lf 7315529805) (lf 130307900137643)) (node (node (lf 4362346527) (lf 16912449543) (lf 4362346527) (lf 4362346527)) (lf 855787295844221098) (lf 120960776315076) (lf 110620845065368920025317422)) (node (node (lf 3837174995301750325284) (lf 119858847760436) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 140200686117051) (lf 121510733455565) (lf 1024107)))) (node (node (node (node (lf 565253) (lf 140754468831452) (lf 565253) (lf 565253)) (node (lf 8560081976655523119240) (lf 116560715481146) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 35738221944865) (lf 17114587355)) (node (node (lf 83418980732527781374738436) (lf 3277079) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 97318524526761) (lf 1646665) (lf 9076870068535266164902)) (node (node (lf 1286173) (lf 3211631) (lf 1286173) (lf 1286173)) (lf 35737953558569) (lf 5302214727) (lf 68727060930637)) (node (node (lf 55528088969251) (lf 15301640209) (lf 55528088969251) (lf 55528088969251)) (lf 95507501207548606221221916) (lf 5973385241) (lf 9372026984762366017710))) (node (node (node (lf 630801) (lf 141304358756543) (lf 630801) (lf 630801)) (node (lf 3020251173) (lf 139650862661696) (lf 3020251173) (lf 3020251173)) (lf 141300197695665) (lf 51683221176352)) (node (node (lf 100615985504407) (lf 3162411) (lf 100615985504407) (lf 100615985504407)) (lf 102266796671155) (lf 128107132035269) (lf 7047258185)) (node (node (lf 12684861589) (lf 11274616837) (lf 12684861589) (lf 12684861589)) (lf 101717107974313) (lf 8781650092566125297862) (lf 139104396091621)) (node (node (lf 125356406571173) (lf 105563317338136) (lf 125356406571173) (lf 125356406571173)) (lf 139101174472861) (lf 6241869851) (lf 141303419363561))) (node (node (node (lf 647199) (lf 3162371) (lf 647199) (lf 647199)) (node (lf 15906349229) (lf 125358956118106) (lf 15906349229) (lf 15906349229)) (lf 46734412161093) (lf 130307766132963)) (node (node (lf 84122774184073) (lf 3326271) (lf 84122774184073) (lf 84122774184073)) (lf 103916265447573) (lf 14698520779) (lf 132506789159081)) (node (node (lf 14966595743) (lf 11274616839) (lf 14966595743) (lf 14966595743)) (lf 4094124075) (lf 1080978823360118928) (lf 62129856929871)) (node (node (lf 127005338443943) (lf 119858042454056) (lf 127005338443943) (lf 127005338443943)) (lf 69823350956063) (lf 6241869853) (lf 9445818463007429755056))) (node (node (node (lf 1450129) (lf 3260685) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 138554169589866) (lf 16040452267) (lf 16040452267)) (lf 125908377247941) (lf 60480119693350)) (node (node (lf 7969822186296669536392) (lf 3178833) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 105015777091751) (lf 3984911095072614334532) (lf 1071986469458690218)) (node (node (lf 4362346521) (lf 11274616849) (lf 4362346521) (lf 4362346521)) (lf 855786745484361882) (lf 120960574849172) (lf 140203907735787)) (node (node (lf 3837174995301750308872) (lf 131953475846196) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 140200686117039) (lf 139103053766813) (lf 1040475)))) (node (node (node (node (lf 581639) (lf 139104060407996) (lf 581639) (lf 581639)) (node (lf 1400875) (lf 128655343566906) (lf 1400875) (lf 1400875)) (lf 292768064398032928) (lf 17114587343)) (node (node (lf 117110136316053) (lf 3178785) (lf 117110136316053) (lf 117110136316053)) (lf 132503030849705) (lf 44535120453641) (lf 7047274597)) (node (node (lf 6241394717) (lf 3252619) (lf 6241394717) (lf 6241394717)) (lf 3825655833) (lf 7449862223) (lf 110016382146554406048989228)) (node (node (lf 55528357437477) (lf 15704342545) (lf 55528357437477) (lf 55528357437477)) (lf 106115557187757) (lf 729161) (lf 9372022478413690945710))) (node (node (node (lf 630829) (lf 1153061708849987774) (lf 630829) (lf 630829)) (node (lf 4094009381) (lf 126457259802696) (lf 4094009381) (lf 4094009381)) (lf 9445602264933595545760) (lf 15772459235)) (node (node (lf 100066162573463) (lf 3178801) (lf 100066162573463) (lf 100066162573463)) (lf 32989107363876) (lf 128107668906121) (lf 7584161833)) (node (node (lf 1302559) (lf 12885426181) (lf 1302559) (lf 1302559)) (lf 101717107875993) (lf 62127843434569) (lf 139104396091565)) (node (node (lf 30239321546787) (lf 125354526933016) (lf 30239321546787) (lf 30239321546787)) (lf 9298023808194401632412) (lf 122610379350171) (lf 141303419363505))) (node (node (node (lf 1695889) (lf 3227907) (lf 1695889) (lf 1695889)) (node (lf 4228259887) (lf 138553095848026) (lf 4228259887) (lf 4228259887)) (lf 11953868503918762827780) (lf 130307766132933)) (node (node (lf 119307817394327) (lf 3227973) (lf 119307817394327) (lf 119307817394327)) (lf 846777897163571348) (lf 15772278987) (lf 1080992019110232232)) (node (node (lf 12819095703) (lf 12885426183) (lf 12819095703) (lf 12819095703)) (lf 105016045559963) (lf 50583441154116) (lf 62129856897071)) (node (node (lf 126455515512999) (lf 131952670539816) (lf 126455515512999) (lf 126455515512999)) (lf 69823216672815) (lf 6241820749) (lf 16510632114))) (node (node (node (lf 14295127719955) (lf 3211535) (lf 14295127719955) (lf 14295127719955)) (node (lf 8781505959783715651750) (lf 139654889193596) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 1468216364308684806) (lf 60480052314150)) (node (node (lf 32437539397651) (lf 3277149) (lf 32437539397651) (lf 32437539397651)) (lf 105015642742935) (lf 15906480331) (lf 1941613)) (node (node (lf 106113677910169) (lf 12214255633) (lf 106113677910169) (lf 106113677910169)) (lf 35738222026781) (lf 14564253847) (lf 132507192058063)) (node (node (lf 101716705222823) (lf 105565330604086) (lf 101716705222823) (lf 101716705222823)) (lf 140200551866551) (lf 995415378645057692) (lf 745531)))) (node (node (node (node (lf 79791760533807327459983364) (lf 8523735103) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 102816082665643) (lf 109964048269376) (lf 102816082665643) (lf 102816082665643)) (lf 106115691389105) (lf 6376103969)) (node (node (lf 116560313385109) (lf 3178789) (lf 116560313385109) (lf 116560313385109)) (lf 132504104607917) (lf 3837319124235667931144) (lf 62129454243913)) (node (node (lf 3394471143134332141588) (lf 3219847) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 31339638497305) (lf 14966989007) (lf 139104396091627)) (node (node (lf 88255274378863047984037892) (lf 16912449553) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 103916399665309) (lf 14564368585) (lf 62129856716849))) (node (node (node (lf 1679505) (lf 141304359002353) (lf 1679505) (lf 1679505)) (node (lf 11611234469) (lf 139651399532616) (lf 11611234469) (lf 11611234469)) (lf 1630405) (lf 1925347)) (node (node (lf 18143619751945) (lf 3309873) (lf 18143619751945) (lf 18143619751945)) (lf 270246767524872212) (lf 8560262138234951729288) (lf 128108608659657)) (node (node (lf 6375612447) (lf 15301640197) (lf 6375612447) (lf 6375612447)) (lf 106115288604825) (lf 7583965261) (lf 9298240007368016167084)) (node (node (lf 56628540153895) (lf 138548666662936) (lf 56628540153895) (lf 56628540153895)) (lf 35738356244535) (lf 122060556427418) (lf 141303419314385))) (node (node (node (lf 113261375897744) (lf 3350935) (lf 113261375897744) (lf 113261375897744)) (node (lf 7449468967) (lf 131956697071716) (lf 7449468967) (lf 7449468967)) (lf 14295834821) (lf 1062977070778040516)) (node (node (lf 88520954912905) (lf 3162439) (lf 88520954912905) (lf 88520954912905)) (lf 1499191) (lf 1679437) (lf 495455339819909162)) (node (node (lf 1318945) (lf 15301640199) (lf 1318945) (lf 1318945)) (lf 105015911276715) (lf 121510599237829) (lf 61030076833871)) (node (node (lf 26940786663461) (lf 102266661453876) (lf 26940786663461) (lf 26940786663461)) (lf 96114251522628260181950494) (lf 8389369885) (lf 2023655))) (node (node (node (lf 29139004465171) (lf 3326223) (lf 29139004465171) (lf 29139004465171)) (lf 62126769446959) (lf 15503794375) (lf 131407277777063)) (node (node (lf 102815008792731) (lf 3277151) (lf 102815008792731) (lf 102815008792731)) (lf 9076626847213796245654) (lf 14832738501) (lf 62129722712109)) (node (node (lf 864779649745617040) (lf 12885426193) (lf 864779649745617040) (lf 864779649745617040)) (lf 68723570860085) (lf 122060287819926) (lf 140203773485287)) (node (node (lf 97318121808009) (lf 125356540198966) (lf 97318121808009) (lf 97318121808009)) (lf 140200551833759) (lf 1826911) (lf 8389500989))))) (node (node (node (node (node (lf 73733) (lf 141304224653501) (lf 73733) (lf 73733)) (node (lf 128104984289417) (lf 139650191573046) (lf 128104984289417) (lf 128104984289417)) (lf 35738356260913) (lf 8523603999)) (node (node (lf 46732801155093) (lf 3162391) (lf 46732801155093) (lf 46732801155093)) (lf 91880723694654925561987088) (lf 15503843527) (lf 9076870068535266394278)) (node (node (lf 119857371906203) (lf 3309933) (lf 119857371906203) (lf 119857371906203)) (lf 31339772813353) (lf 5436465223) (lf 68727060930661)) (node (node (lf 23092294615075) (lf 14228267092) (lf 23092294615075) (lf 23092294615075)) (lf 68723839311901) (lf 1777753) (lf 140203773452495))) (node (node (node (lf 109962438246537) (lf 141304358953151) (lf 109962438246537) (lf 109962438246537)) (node (lf 128654538801323) (lf 128655746220096) (lf 128654538801323) (lf 128654538801323)) (lf 141300197728441) (lf 51683221241936)) (node (node (lf 30238650327059) (lf 3211559) (lf 30238650327059) (lf 30238650327059)) (lf 12282405043) (lf 128107668906183) (lf 7584161893)) (node (node (lf 10805813397) (lf 139269) (lf 10805813397) (lf 10805813397)) (lf 4362543129) (lf 14966972615) (lf 130307900350637)) (node (node (lf 98967590600869) (lf 98966247473176) (lf 98967590600869) (lf 98967590600869)) (lf 106115557138589) (lf 1794139) (lf 508967238012370992))) (node (node (node (lf 253969) (lf 141304291885248) (lf 253969) (lf 253969)) (node (lf 15906250925) (lf 131955623329876) (lf 15906250925) (lf 15906250925)) (lf 1859787) (lf 59380608049188)) (node (node (lf 3246879176145877778440) (lf 3211583) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 103915996995733) (lf 1486237360290627659) (lf 132506789388489)) (node (node (lf 10805829787) (lf 17046683653) (lf 10805829787) (lf 10805829787)) (lf 864792845361676440) (lf 132505178595529) (lf 1957999)) (node (node (lf 88858040197222780681601030) (lf 105564391079976) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 35738356211743) (lf 6241869909) (lf 8892402629997261095088))) (node (node (node (lf 663569) (lf 3178765) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 138553901154406) (lf 16040468655) (lf 16040468655)) (lf 117111747322053) (lf 1892455)) (node (node (lf 6789122479188201341064) (lf 3162443) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 30790016876566) (lf 6241755205) (lf 131407411962027)) (node (node (lf 35736342732825) (lf 17046683655) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221082) (lf 990910679573102740) (lf 110621361578709332567638062)) (node (node (lf 3837138962656239321096) (lf 125356405981236) (lf 3837138962656239321096) (lf 3837138962656239321096)) (lf 106115691372719) (lf 139103053766869) (lf 1024091)))) (node (node (node (node (lf 73735) (lf 140754468831420) (lf 73735) (lf 73735)) (node (lf 8560118005452542083208) (lf 119859250413626) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 292768064666533936) (lf 14967070879)) (node (node (lf 83418980840616371454885892) (lf 3195163) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 106114751783085) (lf 44535120453701) (lf 9076870067985174806694)) (node (node (lf 1946378261) (lf 3285391) (lf 1946378261) (lf 1946378261)) (lf 35737953558553) (lf 6375989323) (lf 68727060930605)) (node (node (lf 29140078338083) (lf 15302008932) (lf 29140078338083) (lf 29140078338083)) (lf 95509714830349899919622172) (lf 5973385289) (lf 8855513644349823500462))) (node (node (node (lf 368645) (lf 140204310388927) (lf 368645) (lf 368645)) (node (lf 3288703013) (lf 116561655005256) (lf 3288703013) (lf 3288703013)) (lf 141300197630113) (lf 51682952740896)) (node (node (lf 10671562903) (lf 3195179) (lf 10671562903) (lf 10671562903)) (lf 1482805) (lf 128107668906181) (lf 7047258153)) (node (node (lf 14832345237) (lf 12080021509) (lf 14832345237) (lf 14832345237)) (lf 101717107974297) (lf 1712209) (lf 132507057823949)) (node (node (lf 1026919682631073957) (lf 109961363914776) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 139100905971885) (lf 6376087579) (lf 132507192074449))) (node (node (node (lf 9961593105864873607174) (lf 3187075) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 8707709976289488486564) (lf 126458467762266) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 55530505183301) (lf 128108474425541)) (node (node (lf 101715094462613) (lf 3350935) (lf 101715094462613) (lf 101715094462613)) (lf 101716973625493) (lf 15772262603) (lf 1080992019110461640)) (node (node (lf 10671579287) (lf 12080021511) (lf 10671579287) (lf 10671579287)) (lf 4228341803) (lf 1080978823225868432) (lf 62129856929839)) (node (node (lf 127005875314855) (lf 125355600674856) (lf 127005875314855) (lf 127005875314855)) (lf 34638576148527) (lf 51133398294605) (lf 2023651))) (node (node (node (lf 1712273) (lf 3293453) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 139653681234026) (lf 12819226791) (lf 12819226791)) (lf 1026937276964864197) (lf 495453140528185382)) (node (node (lf 7969822190145161576584) (lf 3211601) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015777091735) (lf 14027432139) (lf 1071986469458493610)) (node (node (lf 87045020344130017658339344) (lf 11275477032) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 1548349) (lf 990910679573102740) (lf 132507192090831)) (node (node (lf 97318121824421) (lf 138550545711156) (lf 97318121824421) (lf 97318121824421)) (lf 140200686117023) (lf 139103053717709) (lf 1040443)))) (node (node (node (node (lf 1122313) (lf 1153060608667254972) (lf 1122313) (lf 1122313)) (node (lf 10994520702001000833058) (lf 131953878499386) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 292766964886405152) (lf 17114587295)) (node (node (lf 117110136348821) (lf 3211553) (lf 117110136348821) (lf 117110136348821)) (lf 132504104607919) (lf 44535120437257) (lf 57731273498697)) (node (node (lf 4093878293) (lf 3162491) (lf 4093878293) (lf 4093878293)) (lf 35737953542185) (lf 4058707078566841499718) (lf 110016824881924623630434348)) (node (node (lf 55528894308389) (lf 15704662122) (lf 55528894308389) (lf 55528894308389)) (lf 106115557187741) (lf 5973286937) (lf 1974385))) (node (node (node (lf 9887797121271134814212) (lf 1153061708313116862) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 7315234853) (lf 128656283091016) (lf 7315234853) (lf 7315234853)) (lf 9445602264933595480224) (lf 1876195)) (node (node (lf 1253401) (lf 3211569) (lf 1253401) (lf 1253401)) (lf 32989107363860) (lf 8560262142083443769540) (lf 62129453998121)) (node (node (lf 2214846491) (lf 13422362629) (lf 2214846491) (lf 2214846491)) (lf 106115288703145) (lf 7583965263) (lf 139104127590605)) (node (node (lf 56627600613411) (lf 126454038577176) (lf 56627600613411) (lf 56627600613411)) (lf 9298010295745849426076) (lf 121510733373595) (lf 141303419347177))) (node (node (node (lf 1433759) (lf 3252619) (lf 1433759) (lf 1433759)) (node (lf 7449485359) (lf 139652607492186) (lf 7449485359) (lf 7449485359)) (lf 11953940561512800755716) (lf 130307766132901)) (node (node (lf 101715094462601) (lf 3260741) (lf 101715094462601) (lf 101715094462601)) (lf 828761849185206420) (lf 129207314800843) (lf 1080992018976014504)) (node (node (lf 14966579351) (lf 13422362631) (lf 14966579351) (lf 14966579351)) (lf 103916399648939) (lf 50583441154068) (lf 69826572574799)) (node (node (lf 126456052383911) (lf 138549740404776) (lf 126456052383911) (lf 126456052383911)) (lf 69823216672799) (lf 8389369941) (lf 17114783975))) (node (node (node (lf 1220629) (lf 3244303) (lf 1220629) (lf 1220629)) (lf 1450033) (lf 1468229558850871302) (lf 131407277777123)) (node (node (lf 32437673615379) (lf 3342685) (lf 32437673615379) (lf 32437673615379)) (lf 7010591510958326464662) (lf 14027432133) (lf 62129722712165)) (node (node (lf 106113677893785) (lf 12215001142) (lf 106113677893785) (lf 106113677893785)) (lf 68723839311931) (lf 16577667223) (lf 132507192058031)) (node (node (lf 128104984289447) (lf 109963377180726) (lf 128104984289447) (lf 128104984289447)) (lf 140200551866543) (lf 1135028616763703452) (lf 13946306041454304903226)))) (node (node (node (node (lf 79791760605864921497911300) (lf 8523604031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 129204361732267) (lf 116561118134336) (lf 129204361732267) (lf 129204361732267)) (lf 141300197744825) (lf 6376005665)) (node (node (lf 116560313417877) (lf 3195173) (lf 116560313417877) (lf 116560313417877)) (lf 132504104607913) (lf 3837319128084159971336) (lf 62129454243881)) (node (node (lf 10805813403) (lf 3277179) (lf 10805813403) (lf 10805813403)) (lf 3825639465) (lf 16040730831) (lf 132507057873101)) (node (node (lf 99517413531813) (lf 16912621692) (lf 99517413531813) (lf 99517413531813)) (lf 139100906021045) (lf 14564368537) (lf 62129722499121))) (node (node (node (lf 1417373) (lf 141304359002305) (lf 1417373) (lf 1417373)) (node (lf 12684992683) (lf 119860995244116) (lf 12684992683) (lf 12684992683)) (lf 1663173) (lf 1876069)) (node (node (lf 31338296188937) (lf 3326257) (lf 31338296188937) (lf 31338296188937)) (lf 103916265447603) (lf 8560262142083443769480) (lf 128108608659625)) (node (node (lf 4228112407) (lf 15435874309) (lf 4228112407) (lf 4228112407)) (lf 864792845495992488) (lf 7583965257) (lf 8855504637150434525356)) (node (node (lf 30239724199971) (lf 139648178307096) (lf 30239724199971) (lf 30239724199971)) (lf 35738356244527) (lf 999920078253801626) (lf 141303419314353))) (node (node (node (lf 1187857) (lf 3178761) (lf 1187857) (lf 1187857)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 15369576645) (lf 1062977070778040484)) (node (node (lf 119307817394325) (lf 3211591) (lf 119307817394325) (lf 119307817394325)) (lf 34638441930791) (lf 5167996997) (lf 131407546245323)) (node (node (lf 2214846493) (lf 15435874311) (lf 2214846493) (lf 2214846493)) (lf 105015911276699) (lf 121510599237781) (lf 61030076833839)) (node (node (lf 22542605918217) (lf 105565196386356) (lf 22542605918217) (lf 22542605918217)) (lf 106115691405495) (lf 68725718556749) (lf 16577781943))) (node (node (node (lf 46731190509587) (lf 3178773) (lf 46731190509587) (lf 46731190509587)) (lf 35737416605737) (lf 13893181639) (lf 128108608413863)) (node (node (lf 120407194837147) (lf 3318163) (lf 120407194837147) (lf 120407194837147)) (lf 9076653869361651826838) (lf 15906480325) (lf 68726792478821)) (node (node (lf 864779649611399312) (lf 12886089792) (lf 864779649611399312) (lf 864779649611399312)) (lf 35738221977645) (lf 135254830153878) (lf 131407411994831)) (node (node (lf 128104984289445) (lf 126456051843126) (lf 128104984289445) (lf 128104984289445)) (lf 7084410014100092207262) (lf 6376087631) (lf 8389369917))))))
set_option maxRecDepth 524288 in
private def p2176902 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x266a606c7e5132d302e1f5843898130f944bd4c07810e0ada602c4510c89239e48c88e696b3210c6018b3d0e662d62601c811101e17c45cc4c018662073c1084b3d875a2cf25ffc4fb09ee19725fec33105f12f262458bc897f712245fcc6850d161ddc0e946b18d622fe44e486ab14652fe635b86a9139d2fce01d803d00de1d0c3e646b18d6229725f7cbef0e6e1ce45f94bf78c6619825facbef0e6a1ccc5f9cac9008a2fc61d6881097df203440783ab15912fb618e8beb80320322358ca390d6227525f4c5c30b7617b408244a58afe12942c24be78292055421b4ac98bda2b225f2c5250a321f2a5f1c7790a8e1f2a5f0c3eb10692f7e1d482d497bb12043424bdb8b3e16025ecc6c10d0d2f5e1de8410970704ac2808b8297ab0a7c2194bd388be19825e8c27104212f3e498830b16752f3614c82129797162c2ac4bc98eea1a125e3c581087a15aa5e2c1b105c52f0e12480449783204440785ed15552dce31c868496cf09a40ec4b63850a07b25adc879121e23225a6c1b10ce52cde0d186c90cbd230648e88c096472044589c36f057921f631a87d49073028441c830306420c54193892f126224d43f08b6f16a224cc5b38b36907302842cc8b13126a2c8c4a38b6710fa002c004800705720324497813916a220e44984b2390fa002c00482b9169a24ba43ec00d00121f743ec893f128e2d1c3f787e30fda1fac49e8933128a24ec4a08723073220542f38b2290732c4c49a80b7001a002c004800705721564064892f12722d344a38b5b127e20e443e884112852d6e5ad8b47125a24f419b81a3177624cc3f48b6312892d363f787eb126625041548acc9693179c40a4b138012001c5e0493783461b2431a871b0cbd238619b8b7290730574494893f10fa250c493893711c200944968337053e1b0c21c821107da20e2470c6b916262d340dc88e090fb2ef443e8b48968b0cdc5a24bc182da03225dfc29308612ef600680070d662eba43ec00d000e11c4241887d126d2eee154839305a52d6e0de8b5a97730cdc14f843090fb1acc24e485d809e217443e4bb7882a2ed63ce862e976714fc3174bb18fa61bb25d7c53f09412eb62fe862e97570e7c40a4ba9873220425d3c72f00892e96136836497471c6c3e34ba1862a03225cfc60510452e76235865c97371ccc3e64b998e662e0a5cbc7db07d62d425cac7510cd52dbe1ef8b6e9727073c3434b9185560fd41b34b8f8c2a2e363c38830971718cc5c4c4830d092e1e137805c970b11c43354b6387522d8a5c1c735008919d63ad86749703119c2b24b7f85520d9a5bec15908012dee30a805c911f24744474b7785562dda5bcc4d90b812dde1cc836696eb0ea44084b73853e10e25b8c39f06cd2dbe15582fa96db0b443314b6b8d3619b25b4c60b09ae170a5b3c9290fb20f941f683ef126601743f487f30c2a25144a0883f158620c25b2c4610ac92d8e494883f1022203c2f785f116c31ce40224b5f8ee620ca5aec4890b092d6e3518b4c96b317bc4064b57801a00242ac4b5587ca2a925a9c2a70fa92d46153832b05f52d3e59d892e969b002c00381e89697183c2c24b49963224da5a3c695165d2d1614f843a907324a441c8b438c2a185c02e483992521614245868300ba0fbc41c4b4189b2170a59fc00b00120af259ec3ab00892cee005800905712ce6153832d05f92cde3f78946966b14042fc4b33866e068c1054b31927a2cbe006800b0c912cb63068584965711cc3354b29922a22a2593c83f1019249e2418b18924b11ac26048e1924e00340038925009e21dc42b88e108ee1272592c723101d2c8e2ac89389643120c3454b1f90ee2c7648a88e096370cac58a4b198b3a160258bc7730f952c4e006800716252c561d4843a9627127428384a0962313f40224b0f88a21922586c70d0e1e00da580c4f316012c2e330865f09fe1cc40224b078a522c1a584c7890a520172583c27300b92c160808103099a134c022821d00b92c0e27a824100892c0627a880c95ff13342dd4afd843a0da257dc3f907ee017257cc77915ef20f44184af58dee2bce3a487a095e301dc2ab4aef83120ad2576c2b515d706243314ae98fb20fe430b883a95cf01dc15c4ae587c60d9a571c6a90c892b860de82e295bf14043754add901e20943ea4adb8b0e15ea56cc3670fa220ca56bc6130c22017256ac7d70c721f52569c8330f9e1baa568c63d0dd52b3e4288004959b18f43ea4acb8102155a559c00503322aca564c5eb00892b1e1d18aaa958b1bb4379824d09ea0112561c7850f060172560c875157f00dc55ec85310d12aee3a4866c957321340024ab78c7a13643784ab5800a2ace01b884d156324644334aaf8d4e191a556c873123223b2555c72b0e520112554c4d7154f18442dd4aa585520e4c1b34aa38fa61f445454aa1890615ea54fc479153b134c2244a9b8386071454cc005009e214448e8874952f21d40274a95888210fc3754a93897e12f427b854c95230cd40774a8f88e219c2546c0b10b012a2e0e7868a95130b24232856a950f02542b54a85812a0b5a541c1a30cc129f64f4869b13d929ee53c8a7b14fa068c540c9f5064a270a53fca430d36291a53eca7b06260c440d189c694f70c0c1698a7994f227d418d89da94f30c2c18889de94ef29dc52c869b14b929de34a86a714c9) (ReplayFast.packedGroup 6 0x2f5c40b898718be25ac18189730c7e161c4a4892900be2eb4632836f075231641cf897f068a01ec042897b02da0b7401b8411082e219c1e081e3109e031c44380aa98cb00f401d82d9054e204440a834510861cfa5d6c58705e225bc0cb89730d5e2f5c4cb898718be25ac0c681950312014401e80390bea31a42d9844318a6316416c87d1054e215e05a8584902f25ac4b789730b0e15442ce898310ae0d142c386af0b3a260c00c899718d62eb42b0855f0fca267c6328c4f0c8a266c37a8843102d31962278c64975b265c5d682d898e31714637c44b0ad931b637a881498d70ea4611485780320c0c4b989491252017c16e832b054e25fc0b680c9018e01dc03882d906de104420b813f04f202ac443888b109e215c43f8877011e013c08c85330c6131a62e2896b060625bc63482d906de0ea41cf880912fe0d144bd816d0fc2104431583bb078617f441a89a298d31f4c1538977089211c4244899318cf06f43384c6586062524494805f0ada01dc0648c6502d22ad2632c303019203140b680a312fe0cac4bb4bd7932e2f5c6114c638b42167c4c18c17130d2f5e178896f032e25cc0c4858717ae25ac2d0859f1306261c2288c6300ee1562631c06b00d2039c16d80a101620ea41cf897712fe25ec1898c61877a0b925ebc2f112de065c4b981890b0e0ca4630836f07520e7c62c897f12f601dc0b682d7054e2f5c4bb4c61932e2eb41694c5986de0ea462c897e98bf1c04229864498bb260c62dc4510ab13166194816d082e078c0644c578072315604d82da982301bc03686f50dee3042629c9491252017c03d8085156931461cf8c2c986f05b44bf4bad855230b2320c36f05a50bc617889930c82265c31f8bad189e30dc4cd4c4f8dee31063538644975b1a4436186450dee266a320c2f1132606244cb806d00d2112c3218c41133619044bb81cf041a08243628331065a0cd44c1897f182e2eb44c3416782ce020c0614c4b87020ada5d6c96b0b0e00e429f816d0c621714567c0990ad9190632186410896264c0ed8587129224a43ee8acf18960c0c6278983182e14fc4c387a90f42167c5d6874f12d606040e480a310a30014453891d10a1313e03780690d8a120c25d4bad845e161c3208643129224a402f8c17089e14fc4c387a10b3e1d343a5874f12d6268c17180a50776013c439884f10ce00dc0b48bac989702843ee86430c8206244a4892900da01a402f8209042619fc3628585130617f4227853f0c5e189c3d487a10272045411782570e9a2b02567c643132606240368069159e312c10986c51306305c4c3859f189225aa567c6430c82264c0ed81890b0e2524494806d00d2017c0d88181041a082436283031306305c227853f130e1ea43d0859f045e095c4b581c9114a213c433889d006e066c04181690185214e4298ace975b1d1c3ce8bad107531360b58ac19582013a625c30305cd312618a82e6956300dc55888a498830bc44c986c3132e18fc61bcc2710b301bc036803d00761dcc58b87430f8d213611a822f082d0bc64cb82f113361bdc3a4869303b606242c38949125201b4034805f0c8a19b433587a10f4606c40c084e1091e141c1178209186e0c0c4b9819b06760cb444e889f114625ac4bb884f10a62164620884d10c22364002801f08aa01ec0624c37929224a4036806900be19b433587a103621384247850704120c0c61b885310a221a44698005006e115403f82b70236155a61bc94911be11d2178c99705e21fac61b4c4782ca0f1c20a4c37934620f461142f1932e1a5417886f50dfe190c4cf8c3710193056036806b06360c2c60a897e986f30dc2f38c458fe2262a61fc083056d30de2e28587150b15544c3466f810e1562178c1890c7e01b40348645089619bc4c18451130e30dc1818209036219b4181899700de01b4035803d00761d1c3ad87c913461d0c178897706220c2c4bf8b1512e50bc618187db10660fac178897f06360c9c4b98a8512d530de4cb8189089619bc4c18451130e161c0368069186e08240d8866d0ce21d1c3ad848f1346167c3ec896b106620c41dd85fd05c625dc1f5897f02da18ba61bc9970312112c337898308a2261c31f806f00da00f401d8c3f0e8e1d6c3e489a30e8630dc2cf87d912d620cc1dd82e312ee0cb419883f512e625fc4bd816d18870dc42084c378eb6268c3ae87470312310c4bb8c370776311419e896b18820b9261bc75b13461f6461b4c4580a601441ff8c4512e60e7c15488110abe0b62622c2af0b3e0d02621c7db10660fd46164c3f8b0e19ac3368471091e124c239859f12d630fc4bb833112fe05b431780c70bfa02843f08584987f31040638c3f02da25cc19b897e98832524494805f0146029454d4c3f929224a402f82e5018e031409d8079153519be037806d00d21b343e5820d09761d1c0d884710cdd30f60d8866c98770c6c1b882b49873062437a8646986f1d1c3a48833107a266a61ac7eb132d2c5e037806d107a2c5a619c6f7182d30c62e38554985f1b143424c2d8fe625ea615c867006d30263f587f31812268a614c66b1325309e3f589a2984b265c611c7e5133d3086106896e983f01b403583030616307621883df12ed306e1f28436983308440e78976982f1ab46024ab9909e2ae260acc0b12ed304e043855698231f344cd4c0f8d4e)) (q (ReplayFast.packedGroup 6 0x35044b580a1106a20c41dd87471a8a34fc4bf816d0cd618c424a80c69a8b02846a1c2e512ed33d66868cf512ee34fc4bf4c19865230644b74d418d221a843598993162e266a69fc83f17c134f6036806b07760ef421c897e9a7714fc3184d2792ee0c441dd86e71a6a15fa68fc99f1a3e267c67688270dce34ec3ea835f1a4d34ee4cf8d398c7a3032692c637131d33b669286e700da01a4029803d007233b441e899f0bf230343b6883b0f9e1f443ed87d706ce25dc4c985b703b21bac37a87b70e36263c34a86470c8a0624225820d089225bc2388c669a630bc463c4ced8fb233b2695c7e7133d33b6373883b1a560aa44b982ab12ee0c2c3e986e710761d1c4cd8d250b8a014c028803d007600e4698883f100a25fc69c85f5020e0da411386e90efa076469d84650cc619740c481a705721b2c03b89830ad6165429f859f19da18c269dc99b13261a6c0368069007606b4336866b037a11c44b78449041a11743674d398fa6266c373805500a600ec2f389871a66265c3c7822706d216dc69c898f189e112c228844908fa260a69cc58b0b8a34b469bc44b0aa934d605082e49a67136455b83630b8534c63e9874713361b9c01e803b007217ec2fc8c250efa13644c985c30d360d8c55b874508ca34be5c284489a5b197433d84489a4b1b9c01e80391012267c69283590bf2349e2e184d91819349640486e7007a00ec01c8d27077221042fc8d2d1012267c1b785c50f9e20946924d2d907634ae3ea805500a618ec31e878e9a4f00e401e88090bf20e4c4cf836f1a4e212a694c7d90afd349e37385c51a2220ec3e78d2590061f9437a89971a4713643754d218312191a68ecd1d12dd347e3f3898a9a3b30044c94d1b87760b9268cc3e51a2f1fa44bd4d15837a0b9a689c9970eda1f22688c76d1819343e1dd836f08613436035806906060c2c18a897312d6338e2cf809501e11b9e67186e71a17267c684c7e313451b9e373805500a2179c30c4c0b80da01ac41f8c0a9a0f265c682c7490cd5338e671899b0b8a1b9c2fe8cff130616742e285fd19c6266c3738cff130601bc034847b1a07117425c4d0187760b8a67fc53f0b2a189a67ec6f5101d323e2388c8e99d701dc6754cfb87761e8c3a3883299f318dc3ea4cf7844e0d9267ac06b00d20c0c188832712ee25ac058859f01dd33ce0588bda99e3166464f4cef867e02541a24ced82da25aa675c44b0ad533a60cb8646988b31144cb4ce38c1a262c01c803d0bf220f466bcc950fe2265a631c44b09711b9e01e80390dce18342fa46e7996617f401e8039134617d42d985b519ae266c642871d00de01b467187c90e8e1b9c631897e99cf065c3244c6380da01ac41183bb0fde318a373c06d00de1c743e4874710460eec1e183c912f625dc15587e10faa1b9c1b64ce399c61c743d68ad099c71c74037806d19be1d1c3e688091086338c4bf4ce58346084a671c8230fde0eec1e4897b12ee0aac1b34cdf80de01b43e588050f8d335e4d1803d007217d42d985c519ae25dc3f589970fc2268c66f86390faa0aac670c7ef12f5337e3f0879700aa014c3c98cdd80a600ec31e86f30faa0aac1124cd79346261c2fe8cd699b71bd43224cd98906264a66bcccd1306162c3f589971292017c2aa8627089614dc66b89930ea21a6c411866d0cd6096c1eb8475163f2c7c0274cd78c723356241844899a7163464f4cd1810e0ae2667c1bd0cd933362c4853f0c4d332e0cb82b499931c8c3754cc78e3a1e52662c06b00d2330e058833301dd33062c98c12996f01ac0348303064232da65fc6390dd532f64c58cbb8fda268a65cc06d00d60c0c1888b1512fd32de4b58cb5816203ba58dc06d00d62c6a659c03d007217ea658c7e3133d32be0e1866c995b18ec3ea4cab837a25ba654c445088212ea653c2a70c661f52652c7cb0f9a1dcc39689930d2a263a651c97b19431fa44cf4c9f82da18aa64ec28503d5326e23884b899330dc44bd4c978dde111c3764c9580de01b43b6871d0f91324e14287a2992311442aa4c8f8e8e19aa63cc6f70c8d309e4cb82f118f225ac61389870b42260c646c6ad161d320e2258558984f1f944cf85a30abe260c35686470dea1bdc4cd8c7f184d32061b7881498f331e46124c1980da01a41818315183131e664182f1190a31e441e8aaf133531e605b8c79007232044084c8b8b8e155a644c5c50aad321e0b68bb2990b30d44d14c8398f202dc4cb80390dea1bfc4cf88151903157c04d4c7d907a203a63cc0b7132e31f437f8c79133d2cb63ec8b2c98ff20f44064c7d86de01dc1788c7d12e60c8415e4c7d85a20b343238c7b80da01a434886af042625ba63cc99700721fcc4bd839f013131de3ad866a98eb175c2ab4baf88a22eba639c53f0f4131ae29f87a898d301b403481cf041131961dd83d318c710dc1cc897a98b31d6c3364c518e8e19b2611c66d13252f5e1de82e303ba103a427c44f0c89205e17381df01890bc6178896f032e25cc4cb8587102e167c63189870dea1bfc321899f0aaa17146288814902f265c611818905e225bc0cb8195031a2f5c40b80390136213a5d6c5d90aad219e2e28814909f265c178896f0d5e06240cb8195031a2f5c40b898718be25ac4b9863f0b0e213c22585550b8a314c62c8c64909f265c178896f0d5e06240cb8195031a) (ReplayFast.packedGroup 6 0x268c02980550b8a337c3a387950e3a32ec33585550d2a112c4c786350cb932ee4c984711975337e4c984710cee337c3488d2b100a35643354d2b8fd6265c692c63d1a45347e11286ec9a3311ec2d24cbb8d2219aa616c2f3190a19dc37380510c7a35b2179c577133619dc37380510fb230b441e8c29182220d46a7899307761d1c65d897f0cd611c42c28d1907ea0bcc5f484470fa9346605089771a0f0c441724cbb9a9e1d1c3ec883507d625dc3358d2b08e232ce0508584985b267c2bb899b1a221b9c4cf8d1f1a9d2a2634a86a1131e260c2ce8d468aef19dc2bb8a890b3a260c29f85e7133e167c4b585870b8a18c40b6897f1a161f6468c8d791a2d15de54485870f2e2524035806900be014c49480550b8a261c6598c2d12ee341c3e787d10fba15dc3ec89930f26268c34d87510fd6265c65d88230c0e1814336855700ee2a6c038807b05ca25ac18180e6997719dc1dd83d3079225ec4bf8c650732201465d4d079512341c6bd863b13261a6c6924d7b8c7a341a6bac7eb0c7a265a6afc3bb12ee01b403583d3079225ec4bf83990862036c6af4d079a0e1f5437386770b0a0284616897719662a24036806b00a202d406d8d75055225cc18582e5077635e44d183c912fe0e642184d798dce33b441a4d7592ee16140508051016a036c2d089830d6601b4034897b17d20ab426c8d31131e34f417282eb062606c44b781a3041134f61e98d3d077a268c41f897e9a0f12246834d6b80a200e40824d0788e219dc65989871512161c37380510072264c34d87d5088611ec2e18983020a14fc24c8451131e341c3918d32985b1b9c33b8a89196635ac6ba87e11af2265c3ea82ab185935e63f080511ad935de043855a9aeb264c34d863d1a4b34c46924d738f3a10526b8c451093135ae3f0867719661b9c028863b0faa0aac6b5897b1adf1fcc4cb4d6d8faa35ae15584d917d135a63ee848910ad32ae3838c04951332ac5448d678fc2267c6b2c7e50fd2265c4bd8d618c7a356e15587d495131b9c54489931a1b1f74244857a951325dc6ad80a11956267c54486e71ac215ec3f189a31a1a2e143a38d1b1075343601c803d1a1a17ea6b1c33d086135866558d27133d356e655899f0dce15fc693c7d91a1132ee37585b706cd32ae54486e71a4e268c655857d0afe11c43ee8d5a9957349c4d186e7151232ac3f0857b08e22e5465d4d5b972a264a655c0a11a4e268c2e286770bce261c2c5806d00d625dc6ad87dd1326358417283bb07a60f244bd897f073210c46af833d19560b9a6b0c06b00d20c0c18a896b1abb2bc40784d5b92ee349c4d186e700da01ac02980510af635741818311061625fc4b983a90862100c1548d5a9abb25dc05082e512ee0284036806b07760f4c1e4897b12fe0e642188d5f1aba0b9a6afc0510169357619e896f037a32ea693c5c50dce19dc2f3898715121f646a9857f0142349c05889771a5625fc18882e507760ef441a8ced12f5356e22287d49a5720fc41a8d4b1a35349e028896b016a028423887d90b1634fc4bf816d064e18c4061853f010e260c4b98483054e264c3ea863d1a0d33663a4899695131acc66c89828cef1b9c4c586770fda268c6a98a89197712244c94a898dce19dc4c58a89131e34ac65d899b0fda268c6a984710fb215fc353866b0e8e1d2441d8831132e20fc4bf8d2705e62b32550c7dd1541335e0cb82b8982320f43b98c10997734ac4c58cbb0fda335c4d14cbb9a5632ec4c54d5980de01b43a3875b0f921c744cb4cc780de01b4029805519be331c3e64c6580da01ac6324d5780de01b437a86ff0f8e1dac4cb4a89951234aa6a3c6910d42351a65bcd0d196e25da672c33719c93556225849c9a3f347c68b4d47924a260a65dc83d19752a265448d471305336603780690d221a6c66c84be9a8f19dc0378069007200f42fa846b197b11ec25c4a899aaa2a2433b86e70b8a32f441f897f0b2a1f6441d857f1a8e25ac0588d269aab2a244c586e71aa924960378069124935566a78cba988b14fc24c4a89988a35544cd87470cee01bc03480530072015401e8a890dea1c8c3c8878f0bea35646ab89830d7a13026acc46b1306355e6a08c729aab014c02a86350c661e3a544c98b151232ea67ac58f0aa92a2633b86e71512264c3eb8cf50cba19ec2bd4cf5807a00e423285f4951300e401e85f500aa311402986670f2619dc3738a8919ea10f46a9c7d90af533d632e86630daa06240d189730fb233d4573856a951300ec235865d0cc61b2c0d3856b15120b4456e4c45931631143b68cba9aa318cc0d186bf0cc1353e3ec88309a6334c44cb4d4d8d7e19726a5c303182a32e665c89729a9321dc0274d458d76197258dc327062a0c844bf8977163625ca6a1c0770142039a695cd2b131519de4c58039007a17d42fc859f0ced30463eb88308cef19dc6084ca58e5a31f2614c06f00da1a446524c118fda268c4b586e70b8a30444cd85870b3a1f644c1858519ea350429f84711a8e18c424f883502da02ec1dd897f1a7e350a608c7ed13461b9c41e859d0fb2260c2c288311a8211c43a38773185119de65d85870dce17142ce859f0aee260c4b58d4119ea351c41a88311a921f546a289930cee1df43198997131e304417886469a93014417980b49a8f20f441f899b12fe14fc0b686309a8b))) (q (q (ReplayFast.packedGroup 6 0x261c6fd87ed00ba183c51f4dfb8c1637ce3f68a3e9bd708242188ddf1b9a0aa41b48de5847a06b2103ca4b0d9a291c52089870fc629241cc8de51bbe0d9c13b8293040e1e8c3d386f50dee14bc52284b9087e16042be87cf02a61bac295805c9bcb1f446e54ddb8d9a291c52087d9107e29243838dcb096a376a6e0c83f14921f646e04ddf86ce37342184dcb88f616026ddca411526168401080ef02ea36ec6f98a491bf637946ec8a4a9b77168401080ef085e36ec3668211042606c40c48d8d08e237aa6ddc5a1004203bc2178be513f210144c28939148e36ec5258751091a076c6ea87090e16369c5ca81b1038a11c410481890c92112c22a84b911aa14bc48a87a711720a1a6ddc0ef02ea20fc6ec8a4895272f944fc89870142377c6ff89e31526292c6e5830b05ce06c46dd8dfc9c0f21a444f8b0d033a020c15c4e0186de2bba6ddc6cb015e168401082110526017423f8dba9b971b2c5498a4b17ca27e46ff89e30142372c4d8830905ce06c46fc8e01148e0a7c1088431002e0574702c599018d38063a88df5086202d413b814f0f460d9c37a87d31c05372e6ff89e30d961684010830b05ce06c4108820f085e062457380f095271b2c4c387d9152620cc41a86170c2a2bec1498271086610e410883971b952a4e5f289f91bfe278c36580a10cce210441f8a4714920c2c17381b1152637d47008df9086202d413b829300b22ba43d1878f0dea18d4701c45f0cb937e61b784291bf138063a38ae901692a4e52387d9130e02bc2d080211526084441d82770e8e2b0c3d186f9148937fe0d18bba952718542bc8a929bfb36d41cc8df5086937ee523829f0d9a10cc1098393072a06b26f9c0210b42261c1cc8433086a0a4c14c817700ba011423f8de78a86116c25c4ddf9482377c6f38df29bf30ad46fbc189041537d60a480b49be7292c6da839917ca1fb451f80b50c1e053c6f783689bcf29042d080211bce291c14f86cd0426062423d8deb897a112c3244de7804202bc5208ddf1496261c6f387d11bd629241cc836506ce37c437a86f7102a291409282211592041a6f8c7511ba937be4c387eb0fda291451f8221159237b626c85ba9bd7292c6f2c7511bc9379e5208ddf149600842d080af1bce29026f4c47b0af5379e3a889870fd61fb45228a3f08f615ec3058dd500ba1bd41118ab69bcb1c1c6ea4ddf8fb2261c6ef8de3906620d430b860d158628fc6f0c7f11489377e5f289f9091a1014420883f148e29243838647031237743a387a30cda09dc12981b11b52082a6eec83f14922ba46ec4ddb9ba2375632387a30cda06246ea4dd98fb2261c3f287e7148a28fc5618dd78c1a20ea6eac2771ba706c41044dc18fca37026e8c7d90e8e20ec3068dcf8fce28fa5f2c7e117c937360a3811f02f1372e06981789b9329143f28a489b8f36dc5234dc38fca29126dfc7a3031209dc1044be586620aac17c81cf14862f9451786a11b7d2f964c3833105560be40e58b6f0166017424281cf148636fc3488a7f0d2a0a7c520863708be11245f284d3108228fc3f68a4a9b7f0cc415582f9039e290c4c381cb16de02cc02e81b11b7e292c6e1866c9b8b13542244dc386620aac17c81cf14861d6c6e0cacd148936fe30a8c51107536f639887cc9b77117c25e4db988d219726dbc8431b6b1f8c5244ac586da0d940918ac49b670e4c2184ba78dea1ea239ec6f50dd91cc63988ba68e771cec021873c9b63261c40187e70fd21f942e28a3f141a29146d88103158536c626c85be9b5f0a1c0278873116936a650f883f149221045238747145e26144ac86911b52272c36286cb1486290438386470cd61e843d18507045e0a1c6d6c4751b5722d446ec91911b936a63488747037a290c35e8a410e0e1e8c0ee86469b4f1d443364da5839e0be26d1c6ab19253686020803f0e7d367e2dd824d02462c0402242ff8c66120434542f785fe1f4417b4b938fbe2e4a6cec16d0185366e1f98b069b3309b41134d978be217bc0224d958b8e18046784d93884e106c17c4d918082010c1d94d8f8a7e1d2434e86f90f41363634a86709b170b5c169812d013536261f480ad05f5361e1de82e299770fd465d4d858ef60fdc4194d818b12324257dc05d15f636026c1c3fd1b03185c41a4d7f82aa1612439c91910e535f60968b989af71dcc4cd4d6d907620c41f2884a921724644854d5f832635661bf82b49a9720fc1818d4b181625da6a3c6f51a570a143d44cc78d26191265dc2ab06012e8e037806d0ed62e8a65cc77d1061319634c8ce6962b2c546324aa18b3a2a82632c2f31a1530b61dd8d34962b0bcc4d18577133619dc02980510bce261c2c58c2d0f9e1f443ee87e1132625dc58a8c6512fe10041e487eb132e1c7465c880905ca19dc2e28cbb0e8e1bac2db836719c132ee4a4805f1252208c30386050aae32ec1714cb9934631944bf83c90cee179c4c3858b1326252402f89290b8a32e2632c9a30cee179c4c3858b1326252402f89290b8a210c6328cb9998e356465c86911046181c302866d0aae32ee0388a9a962b01b40358b14985b30b465d4b1586060c44185897f12e6210c58a4cbb8aee266c17989a312ee1b9c65d857b0b0a02846af8cb91086341c4bf4cb985ca0c2c65c4cdf86160b9265dc2f30aee266c244899308e219dc2f389870b16) (ReplayFast.packedGroup 6 0x1f4c31c8cf69bbf1f744c384371bb637343e983690d0a1a2c13681b11bbd378e65982e696e712d45b98a471bba292c3f68a3f130e2fd46da4b7396e6076c5f289f9091a081c19b89e3096a10146ee8a4b0fda28fc4c38de314822fbc6da4de3930a25646d687e3160a29225b9c207067a12d46ee8a4b130e1d1c6f18a4309061b143ee868d0d0a2dcc0fa87d30c7218cc52387cb0f8a13ec6ed8399072a1d0a6f1c7470eb61d445228a47053e1b343e2871d1b69376e6ed843691b323fc46c4ddd930e1f646f14ba58e8e1f6441948758b8a16ea25ac207084e12d43e887d906ca292c6da87eb1bde29141118dfa896b081c19e89b117ca27e419b89e3085a0c0c5d28a410d9637740ed8875148612d45258a411c22384c31a8dbb8e46380a6d8ce07050e247445b458385ce19cc05084710b0512d62028841107e291c25a8a4890eb1b2c24186330d1606c40e68dba896b261449c8959130e32bc33681b1038a12d44148db10e1e1be45228ac3026a381c48e8875116e013c14385370f4d381e3878e069b63261449c8db0896b261c25a82750446370a6eece2f0fba1f645218a4b0ea237745234e2f8e8e371c5258b73148e37745c58a429bbb1d6c52286350e36380a6e3c7471bb92e965d2820717ca27e419b89e3091a076c3ee87d91486292c7178dc7149610144c289591c222c146d64e2f974a1f6452587dd14861d446e34db18f461e846d8853d07160e2455ec287006e2af445b4ba5974a38b65238da99082210c7084bb197620d9246ac91511a92e966d4820706062f944fc833713c6109c19e848d080a076c4c289591c56292c5b98e110fda28fc5828ba51bf636b452184831b7616140d8868b016a111c0a785c29b5b369c0e28dac974b2dcc24681db130a25641288dad1486120c0e6868b0d1a1f4c5d24dad9b5a2e52582c7ed147e261c37a86f7148a2adc11182211bf62b242dd8b050b792dce3a387510e96290c522848316e538ae1818be513f20cdc4f1840503b6261449c883f14921c1c6ee8747105236c43d187a107160e2429e803710d2247445b82871bb3095412982e29b531b3452386c51486081c1008be513f20cdc4f18427085a0cf4246840503b626144ac8da9149621146d38b950ea2071423887ed147e36b437a86f7148a37646fd8585016a053c69983669c53088c1b24dad8c8e1e8c3d08199050e14dc6d64dd9930e1bd437b8815148a2b24111824e9b531b145218be513f2123420289871bb212d43a3866d038a36a26ecc83f1492015c6ec4e2786de389603b82b69c03380410948d3923a234a711c44b0c89388637a87071c3f292470ec399101d386e37b8a449c33048404f4e178042039a70ac15d086138261cc884495af2b5c6e74dfd8e0e191a6fcc03710d6245446a845497a31df441d4a938e8e20ea103cbe513f2261c1038a4309061b143ee8a930c6637fc34589e3036207341858dbb17a2292c6efc2e7014237ec2c24dbb930e0b9c0508df89527081c52184830d8a1f744c38a9317a2292c6dd85810b0a16846ef82931bf5377e2198439072e05340bc4dbb9526261c1038a430d8a2f445258be50fba120c6dd82931bbe37f26fac7470e9638226ddc433087236ec1cb814902f12a4e1038a4309061f744c38a93052637d46fcc5851bf237ec5254e0996e629126fcc829096937d654984290526081c52187dd0d8a120c5f289f90142377c4d88315016a053c1b387d30d1637ae0d882e69bbf261c2d08021015e12fc02e851d0af5370611383689527081c52186c50906261c5498a4b1b7637046da87dd130e0e646ef87d30d1616140e68dfa9b83261c1038a431b762f945258db5073237d42184dbb8fba1b1424185a10042084425f81cd0b0215ec057851d00b92a4e520820714861f743628483130e2a4c6dd8dc10fa61a1441485849b772104523883f14921c1c5f28df51bba10c4414836f1b612a4e36284830b42008410881cd096a20a46a94207930e2a4c10386cb1b7637ac5e8c7d9106620d46e8861500422bec1498bd09b77261c6dd8277053e0a642148a471bf2292c3a887a30dea38247084df98526261c3ec84b5105211ec2c244b58fb212d26ddc6cb1bfe278c5f289f9061636ec6fc8a4b130e38441cc8ddf08621f4c6e6845f08f611241b4865d0dca384e3f58a449c2336d45254df993621b2c5f289f91bfe278c1858405069226144ac89871032210441f8a471c2237e40d882e705c602943368b5b8ea61d540278b5b07b138466ef84310fa6373422f847b06d2197422482410dca13d43a04dbb8b42008407680ef00ee10bc15c81890425081e4c38dbb040e37446f5ca4b1bd6383e523829f1c1b10cc705c3991b6937ae3a887e314920e64219827719fa1e8a6edcdcd06cd37463ec8833106a14ac30b8afb052610cc21c839702f1081e6dd8a93040e37445258ddb1b8d2ab62a08aad009d376e52089870ea2369c0d88ddb04ee0a6421487a30dea1c1c7048a489bb729044c3820b0312191c37b8707148a29241cc8ddf08620aa46e681ad1bab08841b44dd19482261c420883f148e292438386470312375410581b11ba219b26eac7d904ee0a4c3d18747096b2ba45bd883a840f29044c386cd148e376c52587511b4e2e540d88471040e12d44228dd507321bd46f582991c1320545648df29bf7)) (q (ReplayFast.packedGroup 6 0x1c8c26b86f1102a088456442ff83ea0f945258db7148607d41ef89f907ca292c4c383e107c6017428283bb080a076c4c28959148e0bfc5178b838ea21a5429f87a70f42369c4118233038a2b5e3038dae85ff290c0fa83e51496291c3a883df130e0f841f1805d0776208c17f85fd0b4211fc42b42ff904617f4103c47f0af507ee0fa83e51c6107d60fa8a2f1c0e290c56b82070d66390c52341f583f6292c70581f483f707d41cc8a491706370c56b41f5930e081c3488ad7170636a470f8ddb19ee0a7c52386a7148218cc0fd81f505320a4c17f87d11c0638bc1b3873710222fbc09285f485ff0bfc71a8b250f2133de3eb847d19ed376e5c18ad71c86376c5234e438ee61dac71ece131495376e6d48987040e1a4456b86a71bb5387e4c38ad7170636a421a84330526387c5258207053e291c3538a411b6a261c407881117de1cdc09585f49c6b261c71a4e1f8f0e1f5c02e814d1069370e3be8dc29b5336a470f4e359c7a38be3198e031c5e1c9c37087250efe38d41b44e2f8c66380c7178bf69c7b18cc0f78b209c3f081c52386a714822e0c31986911c3e292c4228e030e46384a70fcb8315ae20fc3be8dc89c1f00840784dbd88e21a2a5c1c2070d22261c5218b831c1e0e5c1ca804514fe1a5414f85491b7a2902707cb8314862b5c1038691130e29fc34a829f1bb72904219833d1bb61f4c219833d086e37341b4826d1c061b8457d4b83840e36a453f4ad7840e1a4456b8b83145e381c5218e0d14961acc3568a4714820a7c3e2872d1b692f263ee8bc89c0f1a841034b8395ae2e0c1cc8a491c1e0a7c7034e0f97060e645248395130e0e5c0228ad7040e1a446f78e079c1e387a6ddc7dd17112e0e56b82070d22261c703829f05260a645238e1f1b760d943538a411706089a71ac05d01fa0112703cad7040e1a444c38433067a381c6dd8dda9c0f1a445218a7f0d2a381a717c4690e81387e53f82069bbf1b942e04b0586060c2c6ef4ad795ae292c6db8e1f15ae291c5258b051c2538b63ee87d49c57068432f4e1f95ae292c1038db714fd2b5e420883f148e2b5c5244b838c6636ec14c847d06ce2e0c344872503ea011408f84349c1f38c4706c7d71065381e52087c50e5a1c6c6e44dbb8fa61f445c44be5843a09d25c5c45f08912e0e31c865f03de11f43444b0d88d2199256bc797040e1a444c38a7f0d4e1f5c520883b0c661a1c0e68ad6960b18e45828797040e1a4442286b30d4e28bc6dd8a40960b1e5c103869114fe1acc35387d7145e2e2c520442d82a60d9a103c42d130e081c523829f161a29241cc84371587203c5c1881090d31c7c3908044840f081c5178b05067a0cdc4f18be513f20c0c21681db158621a26e8c6f50f45371e11782b49b632aac4074ba584420d92561c207145e2c1419e89b10b362b0c21689870e8e1d443a58a43148a18e45868a4907322e9410281f50d0e1f44407881106ce04945554ba5873210dc0ae853f1c692c363f18ac2960b2b0c2168b051c1d21ce439804e960b081c5178ac3085a14fc58287a704ee3832582c207145e165429f8ac3085a261c3a387510e96290c5228639160a09dc14c87a90dea1bac3f18a490732204c21a812b09e62b242fa4b058872057471a4afb8482089a561c207145e292c561833d066e278c5f289f9060610b45d2898703b621a452387d9106a361430a8afa90d326c42028985127214fc3d087a70dea08cc6ec8287116e24744348e1f11522c32561c42d130e2b0c5828a4696f714bc3174b05853e10e46e887d902ea20d46c28b7a9587081c517842d160a0e645614b05886610d413b829f02ba291c2ca853f0f4e18bc3a385fd106d10b62168e2c90ef1164250458384be0974171442d8b06081c5178e2f067a26c45f289f9066e278c213842d10ed22a6041838b056d21de40c859b0f2e261c422853f10ee1fb43d08a3f0dea2c1452088151592068412782211c2521de29f8303130a25643a387590ea21d5c3a58a43148a1f7431c8e3502c6013c43b8915115236c43438685036211c417380bb093d36c6521830303b625640fc86bf0d1e2904238849f017602f417382b9032207222c1ca4b040e28bc29f8e2f067a169441f8a4913622f944fc833713c60c0c20281db130a24e43ec8e2b1b8e381c3d387a1107608cc37c8a450efa290c2c18caf038a36c271ccaef0cc938ce08c82b69c5f38bc5258e39040e28bc7198a490732165429f8e3d0e8e1d443a58a43148a1f74720c6391c7f12243424e39840e28bc7178a4b1c6629241cc85950a7e38e471ec7a10f4e1bd413b843102ba219e43386309c730e6471c4e3b98da1ea271cc75114861d2c52286390e8e081c51785950a7e1f7471a815d086207dc71bc4890d1d38d631786310bfa18042e28ded147d38ce7178e318fc6292a437c03711fe21ba717c83f158729245f289f9040e28bc2ca853f03b6261449c89870fb2381c41d87470f421e9c37c87070e1e1c3413b8a4514821df45618dff1486278c657830b1c5e0dbc15a82b7033a228c47f886f006e177408886309c5f10c40ba81490b4a15fa703c5fd0c1a33fc6fdc5cb147d37be3e284fb0f95377e6ff89e29bbb0b840614b73836212d605082e6840f081c1818be513f20cf425a8ddd1496382c5b98a430d8a120c3ee8ddf19ef0a4c14c81f50d16) (ReplayFast.packedGroup 6 0x3af635a8ebb850a31aa75cc46508913ade13d87a69d6b1a443234eb3910621aa758c9a314de3aac5164eaf8a7e127a756c06700c618ba755cea50be217bc754caab167a203a4c5c98b00b93a9e3f787f514ad3a9640688111d470eb45554ea19116352274fcb01089213fc27e880c9d3b05bc74dc85b11353a662ea8e9788a6155274ace95064a0c6c4e04e95938e0c7c4ef4e939d260c4c18f89da9d27270418589c297f70dc45fd4e918fde1fb45074e8f843e1bba746c51d0a4e12fa745c4450b013a2629e853715813a1e04b83a705a93a1674289c3065226a2742c31506262692741c329003207b2740c5cb14ad39fe53086af13b139f60a681789cf71cc4022846d0cc539e643486ea9cef016c2918e758de624841124e738d821a12738c7e91cdf1f9450a4e6d8a4e148c2244e6b82da18b2734c9bb1a562692733c7e71ccb1f945284e6387860f4c4fa4e5d9cba398653786ff14c1397e3f58a009cbb19145304e5b984e263a723ce4714d61bfc52e4e5980ae186272bc9bf13b228f42cb8e558a7e006424f4e5393b229a46338a069ca31eb43db86ea9c9f1fa43f18a1a9c9b16542cc89ae9c9718ec3424e4983520b6a013c069004d391e37c870714b539162b5812f0ac9387e37385e51c3d390e3f38e358fd2283a718c23b0dd9388621f84611c4138be343868f094e1b5a710c6eb12421d1270fc5b30bd224840224e0b85ae0b5412481a89a6330ac09c887297f70c5c6654b95877a0c342074b778c6a1194491c4d90891248637582410de5247e0b68323082d247611e81a692370ef41868ae09233065432349158c762fea487c6a71a6123fe3498b94919f0f7c5bb401d80c2007200dc0610035007e030801e803b003c00e401b801e006a00fc00f003d00de4678036800b233c00248cd919e233245fc8cf117d21964678864809f23fc02748eb91fe23aa436c90f10d9216e487885a91c7243c47148d7921e235a45dc90f1175215648a885491432454450488b922a222a441c9151105218e48a8862922f247448b4905923a2412479c91d11e523a648e88e8915f2474457489f923a227a440c91d110121ee48c887a915b246445648a592322292443c919110d1fde48f87f6922f246c3fb487b922e1fda43cc9230fed21c649087f6809f21ec027486d90f2013a01bc871006d21ae435803690b721b401b400590b6001242ac85500092d6e3a88b5a9c0f1a5c6024d2d8c7634b26ffc01315352b0e0358ac299571a746554bf590862fd20b3c31902cd2fce0368bf29beb1a4c6d34b5f8fae2d7a5c1c7df170536963ef8da49b130ccc6c44b7185522dc2653c7df194d376e34c8ce8985320f46144c15860630525dec595177902a600880a885170194145428980ca0a220b7c06302dd0236004808c811f0024047428780ca0a1a0cdc00b03350676005819c8157004405541c9802607220e3c013038d11d600a847488ef005423b4457801a115a22ac00d08a911660068458803b001c00e401b800e006a2a0c0670a81007e003801e811700240454dcd866e37fa5d1c6bb1745325641e8c949a7f1f6c69f49278fba249a2a7c06f0a9d152e037854a8a9b01bc2a642a380da0a8a150c06d054105f6035817c82ff01ac0bf417980d605e2152c06d054905ee035817a9b5b01ac6e64bc1833e089a5c1c2ab1b492c1631a87250cbd0bfe0b68319082107ee09885fb00860ee20fac1f507ca292c4c382ff03f6107c6ed41fb85fe0a7c4c381fb149221d64218e068837008407742ff85fe07d41ef89f907ca292c4c383e107c601741dd841b06060cf44d887dd148e14144c2893912b2290c53f87511b4e208c5e082e48837106c0fa83e51496261c1f083e300ba07ec52483991022203c6fa86f5148e290c53f87511609106e0fa83e51496261c1f083e300ba21146fa81f507ca211420d8a4705fe1f3c1ef89f91496261c1f083e300ba14141dd840503b626144ac8a4314fe21d43a88a411706387c4f18dad0fd61bd43f68e0b148a28fc11084d70de1387e4c381f507c20f8c02e83e51496107c5dd819f1c17261c3f587ed148a28fc26b8ac90c1616ea703c399158610ea701c48b0d1d0bfe17f81f507ca292c4c383e107c601740fd8a491beb261c3f587ed148a28fc31c877f09ae1bac3798aab06c217b42e04bc18282028c54d42ff97820bfc0fa83e51496261c6edc1fb14921fb45fa8a3e9b6f1c744074da982ee10ea67bc52b0a3a1f2a664c7c50a3e1f325e0c1f507ca292c17f8987199210643f68a3f0fc61fac5248bc1148933265218a4714fe07d41f28a4b0ea20bfc0fd8a49073221d45208e21101e2044582c9870f461fac13b8a45087604ac555487583ea0f94525898707c20f8c67b805c85ff07d41f28a4b1b6e07d417f83e5130e0f841f1805d07be27e41dd88750d7e2c143198a47149621146648da9090228bc359853f1bb536a65e2868a999318cc3a3874b1bea29142908cc890eb290452386a703ea0bfc1f28a4b130e0f841f1805d1b5228bc29f88751bb71fb43d087eb147e1bd45228dc389ae18e43bf86ea90eb07d41f28a4b145e261c1f083e300ba1d2c52287ed103628fc67f860b09ae21d26d4c6c50fd6291431c877f1b750bfe0fa841b07ca292c4c383e107c6017417f8a4119ef261c3f587e30fda29145248a3f0c6a)))) (q (q (q (ReplayFast.packedGroup 6 0xc7c0cb82b900ee31ba1edc7ef0b32276418f8a730d6a29d40da8f9507b60dbc4048fad856e3e6603b856c87b71fbc4ec8a73063e30fc77e81b5109210143fa83da9caf16742b243db93b21ad42cc8f9514ea154418f89a1128e295c2f3856d1c66205403b8a6f0dea0ae40c486370cc20f6c0b18f990c550f6e4ec86b51342259c4a38f230e9a1d3c3a4885d10da29a446d88e511361af472b437b8fde276418f8a730d6a06d4424840514ea26844b3837b02860d2c66582b5056e29840c480771f5a112c2358a3d0b2a14fc25084991f2a078c0ef85110f4e097c027886d119622341ed82e71f8b01c40544fad8ada15ac40286650cc616747cdc6330da93e56225846b1f5a28f277dc5e718df31bc7ca4ae783122b9a75fc59f0ad10dee3f789d9063e259c4a3834b19960adc530807706f633fc51e846b1d7e26fc2d1856a9d7f3bf435a831f0b3230fc315862702c602f47dd825b04aa07aa1bdc7ef13b20c7c1a58ccb14c23bf41bd8ebf0fea276435a855114ea268c4d089471f363c1426e84e3167a3bec3d04ebf93b20c7c1bd82b700ee3bf435a85990fea17142a889a1128e3c1427384e30ada3c4475f4fc38bce15a27dcc5e71eb53bee12f85c5137e0eec4ec86b514ea26844b389471c6629bc3a68fb90b4e172455f8a9707a2281c1998efa9f7317144df83bb080a29d42a889a31342259c4a38f9b1e0a137427188150f521ce413b8045012605dc2b484310b0e0ccc7dc83d1140d3f0629f89c89f7f0c746034fbd88d615aa7ddc0671d113ee67568f8f0c5d3ede07680ef024e05ea7dac1b11be93ece46f84749f631bac40285ba86f30c7461f83789d830dc47604faf8a3615327d6c53f1e213eae23884489f530dbc15b4f919f2216ea7d3c71b0cb93e96441808c9f47198c48e86f09f4314f43134cf38fc233ca7cfc6bb0c661cb432f4f9d8dea3caa74dc62b0c4e04e40b7853d1d353e6e2758f049f3318bc29e8f049f2f14ec37d87a09f2b0c7c66586af1e0e3e4e1b78c6c9f23054c2e04efb8b3e3bea7c7c16f10da226a7c6c62f09c618aa7c5c12101313e262ce857e9f0f006423b849e9d5f00540078eaf12ad3e164fa884314053e0e21f85ba9f031af46dd4e338e4620521bdc37b1c653dfe3f080b11efb110c2c24f7b88e2127a7bcc06700c6162c3184f7783160ae27bac7230cc530fe1bd8c3e9a3315fc68c85849ee7019c03186309ee30c7c78d4ee59d123b927b7c7591d6d3db638989189e2b05b4208470592e60172145c58b0bae2a5c439804f1e8e2afc45a891100061c3438284e509d20a2c3b286310ab61a8c7718f149df71f840588efb05ed37ee2eb8dfa9ed718cc5ce4f6981621f8417d4f67936a27f45198f3914b13d9634c86489d673acc0464ed98bb63b627b0c59f1ec13d8e299862e9ec31f840588bdb087a15927afc89b02dd20e60048007107203127aec46b0cc93ba63f08ee89eb711ac2b24f5983162ad27abc4650ac90de61bc8abe836b06d41a48e4e836b06d47aac7ef13e13d4e4f6875113d13d464f5874b13d93d3e408880f0e722b227a6c16d134d3d2e2c58873152e3bfc2ab855508a630ac03f8852893b114424e4f498d8236ea7a3c58b152e3bfc2ab807b10a53d162418584836b06d47a1c7ef14e93d0677f8cc09d6318d432f41b59d623a9c3f787f313b229bc0da89bf063a021c15b82b906de065c5928a60836b1fbc3f98a6f13b2162c0da8a2d17f630ec53081890e4618d440686631e7f171469b41b58fde276418f858b06f23c6c05b89a31342259c4a387f317de298473f81971996191c587864905720dbc1a684530aa60204615803710d62ae44848863030e1c5c00e81b503da281c13b879f066618c40ae843a9e7b0dc417f4f3b945a0ef45034f398fbe02c479b4f358fc23cd42c2860b00b93cde2d084830b013cd6245805c9e67018403281ec9e63095c12e81e49e5b162c7964f2f90e62a5c6158eff08a6156a796cd49152e3bfc56588549d430b942c18ea101513b9e3f08ee69e57112c3314f298ea22892793ca5d0e96296a792ca270e9628a2791c7a30f4209ec7444f218d56191a78fc3711e3b05942084f1b86f63c6604482b69d633a9c3f787f313b229d45258a6f0bce20444068eb106de1c8c18b8ccb14c13c5e0a684369e2b02f40f54f0d8c661c6c7864f138c6a1c9c3314f1180321282787c6331e1b1aec32f4f0b8e123c2629e87a09e0f065c3254f05806e23dc2f14d9f902220346cf85bc9d533a942f585ed1d513c0e3b586849e0310f42c24eff8bb2175455f4efd863e0de277dc5810afe1224242861900ae075277cc5c719813bde2ea8ed89deb02c40754ef38e2e00dc4844a8d8fc22a32778c74b0f413bbe4c8895f15813bb60cb8cea9dd705b406344918922123c3134ceb8c9233ac15c4ee98b3e3b9e058857e9caf28f429f89d90c7e154423b849f0932395c00c84590b8a00cc772c16f0c613b8e0dd81b71531395e51e853f0932395c770c44b1dbf167c2b24edd8e72203a76dc5c91db314e43134ed78312197a76ac1890cc93b4e330865d0496069a768cbff0a953b3e142840e9d9b02c417d437986f2064c15a4ecb850a247a763c7231d8e365c4064ec994d614fc51b4ec78e7218d440782491d8b11943314ec387a62b82760c285062e103a75fc46b1479) (ReplayFast.packedGroup 6 0xad213fc27f032a079286ecb850b09436e0598300a1b309440ea508383aa09c484150d7886a10c43df8844a1ab0eec41d50d38ff61552868c27d1f75433e41e883497c31f6c5f050cd8bae1552865c76f0dd543262dd90c78a561baa862c7830c2220ea861c83b0f5a20d2860c333217f02c45b750bd87ea20ea85dc26f03a942e60d88300a16b1f6c85a50b7908242d61f58832a163096c85850b383020ad2558cab1038d42c6129840ea15f0cb417c4f758c6a3dd2856c6bb17ed22e659488b8a15705b467890a98c6214242a050a780e22ad2852c707182d428e3cf8416a1430e7c16c45d18ba2155a84fc285213b14fc3d3509b87ee0d9284cc37f056a425e117840ea12b020403a4d3b80620e0415b8417023234ec1445093870205ac20850918eda212a847c59f0ad542363618686a117088c1b650898af212e2843c1b500354216288866aa10709a43765081860a34d283fc27308013d660c98f589e330e0478c4c43860a0ef4621507d8e0e200a83dc1d30d1d41e61eb80a505c9138e22784e3093141de0438593191141d62f3856ca0e718c4064853f003d41c61c7906f90b6230a5eac84317a941b642d88c3071941ae3558fe4a0d30e641b2506787520b62832c39306c9418e2cf80b4a0c317f441d4f1f87823c7a603c321180d2e7e3ab8b9ea0bf1054089840ea0bb13842718554a0b7046c82cc1170aad415e2d0857ea0ab3bfc829c0890aad41463d3840b0c61413e1ab8224a09b09f42c187a2a097072c1f382f6a09306646ac504784461bb2822c3c905c5410e2a982b8a0830ae4321855aa07f05a4318503d82b2054c1b4503b82aa039a81cc28503c940de1429035837a07925cac28517293ebe25e8faf098140ce565819903220224818c453156940be3bf8e74a05b05340bd502b8332191a814c7270e4a01123a1c041007e1d0a813c3af07620112588c80f101a0ebc1d88b109787203c406865f02622f0a812c3a10746365c02284ff1019408e03b8568a04304941b5425986ce08fc1b6418584b2061410b501f96fe0dac1358afaa03b068c32f501b850a1ad43d34ffd9ffa191280cc2e5200e0f1c439501787ea0d9280ac1a30e4e1c9416982d7025a0112559c19115653c0e31c8f02a027005455f900aa0230ce45dd500f8fb218543c3883aa01b053c05a500b8a2240260a18a96a00f0b9412d82e6a00b01e415b50038d96400601084bc9ceb1f4c73a4fff8ed61a1a665c31f19953ff622585649ff711b46a24ff980ce018425089809fef1cb4406422d832e1abc32342198b363c420c1c183045a08627fac6a7139d3fce04380c29fe3021c0624fef810221527f6c7070f513fae35a81ea9deb0ccc77a4fe9849a0eca7f3c08718b53f960cb8c789fc7003c009895d1fc3065c0f44fdf80ce01943d34b618e6e2d827eecf33032e26327edc03711e13e063198f809fb311347ebc5cf0aa93f565fd8a4c9fa7021c66b4f878b2e3e1a22cc45911aa21aa7e8c2810f513f3e12b825d03d53f362e28c809f930c8c0b684149f2b06cc7aa4f7f8b423b9a7b8c1b70cd93dae21f85649dcb16f474dcf8b0ad90de61e18f14869b1af47b541b38fd206ca1a5c7090e1606d6431886a83671fbc53a89d91342259c4a381b5063e0de4525858b1dfa3dc41a58a611cfe065c6658bfb05720d34516808701022c3c3238649108613a42a98a7310d6216c4318855113600740c381ed03661e7c772837b8c4e04f4318434b8fde29d40da8e9b0fde29d41bc837b0bfa18fc4ec8a4b0b163dc477e831f134626844b38947036a212453986b51f2a171440287f31d4e33042aa8a6f159226fc22586351e26062448e82b50dda1bc41a587471f7e21bc48387191e4605041728f7f140d3efe29e84e90f413cae0c48f2a9f2b276453986b50bfa18fc7b88efd14ea268c4d08967128e1fcc7538a6f0e4618d4719836f167a1374268886f0de21bac2df8907042a1d1c079871906a2050c791437b8fde06d41bd8e9b908628b461d81890e5a1fcc5378bd78c6a198c32f87ad15290dee4ec8a4b06f6162c7b88efd063e268c1a4884914e62f5c2e285c71f92295c40383ab167a1fcc53786351c4b1344637c6f10dd609b41124bd7880a26fc4d08947199a3a6c3158627147a057429e85a110b6226c0b7813b05ca281c19980b115e203aa1bdcfbf06de33042e28fc886f31fbc4ec831f14ea06d41bd8843145a0dc461d83790bfa31bc4df8ee917ae281a637ca2d06e2276418f82b71876062c4b389470b3205b417f891f00f20ef41e081e3018e02ac429888886f31fbc4ec8a75036a0dec4218a2d06f23a9c4df831f06e2167c7128fc287b705ac08c862a86f30c7c1b889a1128e1664678816d18760adc3178411123e01e427183bd0782078c1bc80c7111202aa1bdc7ef14ea27641bd83db1f2a29847e68c6e9f2b17f43f789d9063e3e544df859f1dd2281c17282e3014206f42bf87dd14d13e563f78a731f2a3f362f38ea69f2b1fbc4ec86b5063e16647ca856d00ee0adc1b78fc99c663bee3f98a6e87b71fbc4ec831f036a212453a83db1df61fbc4df89d91f923a9a7e5c46b1cad3f2618f89a31f92179c1b78b3d1f330adc2368f989f93179c4d188150e6e1ce402280931f8f11942b643db8fde276418f8a7507b63bee5308197057201dc77d8ea698df)) (q (ReplayFast.packedGroup 6 0x35ae00285bd0faa0aa46b551cf8552345a8e1c09b05b146ee28485150f4146d637a8c169b170e7c6704d75803e032269cc2e312ed2a2e35f8a8a99f733ec2074d078d1e1a140fc86d6984f021c4b543798d6a324a002c0050c76264a002c0050c6e263c69c899f162a35d44d183790dea31fc8dd4b73a14618ba1bcc637131e1a548e88005a36a18dc4c786950cce309c4c38d39133e2c543e7806b00d2014c028803900aa470c4c18445161e305c2c081890dea0284406881506de0014058897706f21c1404f830b032e03c44b782e5084e2dcc4bf86cf079231fc4d143799a72267c1cf83a912f625fc1de8d06800b0dbc6138987000a34e44cf87d300a6014402a896b180e25cc1cf83a91b1625ec4bf830306f233c44d185c70c1a262a8e1c44100de01a422284b8a36f02940b180c6a36b1f3c8da40c182c618aa002cc27130e162c2fe8637131e1a5461389870f9e00144c18b0f088a46dc2bd40058c6e263c34a8005018219148db8c27238546de31b91cf131d03060028637131e1a542fe87cf018219ac23891cf0af5030631b8005131e190c6138987018213ac2aa40c18a2a001431b898f0c861bd434a8c27130e17f43e7894900be46dc33884710af616848ed896b11f2477454b87630aaa171c3044005891a18dc4c78695184e261c2fe87cf0c92191c22980050ce219b4238851108ea15ec8ed88de800b34e44cf8637162a263c34a86470dea20544068c27130e1924229848d23b217f43e987cf1292017c49481b1236e19ac238851108ea15ec4728b1d0b4221944b591dd1a9207140e081bb12ee001400f8d9300f625fc0b680c0a3bb34e44cf8b15102a0dbc4068143027a181c4d1883f12fe0c9c20851b784ba46dc0a1813d23ba181c4d151dd9a72267c58a86f5102a0dbc4068c7f107e266c4bf879b082546de28a894900be2a5c8db91db9a72267c58a86f5102a0dbc40685a112d6476c4cd8c7f1086268c4bf88212239476e61389870c6e263c02f89290f321c2c77f903f157d47662fe87cf0142475e2228584a3ab210c5ba51d38466103a8e8c647239f18f417851cd82360ada8ddd1bb1335472e37a879b102a0dbc2074c278882309a8e4c30103f20bea613c637162a263c2b685650c7a309a8e3c419106519de2f38676981320fc6048832a38b112c8dc51c3930e112c03780690c6e11144c784b908a2260a8e0c6ff0c8d46fe68887c89fb704447ed8540a37b23bc2a051bb8c7a243a8dcc58b0aa946de3e785fd236b11142bd51b38d3a31ca8d8c1d90419344e037806d0dea1bfc68951af8eda265a8d6c0770191306e036806b183546ae21c83e5076d46a60e9868696e701b40358069221a0adc0c48077041a2dcc07451a787060ada8d2c06b00d20cbc07751a387aa1d6441151a1931e014c02880550fda1f8c3f787eb1316267c4bd89970aca112c322843f0dea1704378835b10291a363e7868ca33f0ca400c80c499af0c7c66b519d8fbe1f528cdc5c50aa9466604a8568a32f12fc21e84c0a32b110c3754db380da01ac6d951938e4a118c3758529089146461ef919102422a928c8c32b05a9463e14f87c4a2b71afc8ad518d873e462e1548364a1d71f5c87547158fca175c2aa8acb01121c5440150bb85fa42ec17d5189825e026a8c1c2d705a604b48c1518785520b4c8c2c39b073a01128c1c24d0089460642e8912a2ff1f441b3836d026208fc022517d872e04040994c058dee30128bdc501026201128bcc2a922ad45de1d0880ea2eb204440683a3173145ce55583b1102145c62b6865b05b145be361916d839a1a1a8b5c711109d45a61f78834a2cf20fc3c4916587da20ca8b1caa1124e45860ab80b4a2bf210c14f87cca2bb18e43e882a7055239d427a843f08861a1434781d31aa2456e3618744a2b3133c3785157812a0b528aac00d0016192a8a9c31b070643f456587e5056a434c78c8715846e2acc274803712121c528a8c7d1107616140aa80b4a29f025c083514d860a0b8a8a5c16b0bb218aa8a4c12d0131374e3a489ea88330dbc1dd806d00d20ad420c83eb0312065c4bb896f1ba60b8a8a3cb15064e05b4614cc810821303e6148c0ea28b0a0c56050e78332439a8a1c2a715994506225856d00ee032472b8493130544fe37a879b227b20541b78416a277161c18181db091a44c42d0896aa27306c40d6820ca26f18e43be8dbaa26b1df434251338e8e2a52898c05f125244be043816d21c603247a08861003d44b615b912b86de2042894cab30c8d449e2e086e70b854496098812506d144263e887d3221140ce8198556a247168c04c504f847e413a890c2450549447e18d82b6a23b0c9c78a511b8246041288cc7470d1d08a6114824ea22f04bc2fa85630abe12e288ac23d0449444e2c58556a2230ea40958810a21f04ac0bc510d86160ad2804c5092011442e31c91098efa1a3a883c6390fbe1a3a882c6390fae1a3a881c2a90805440631c90ff8fba1a3a87ec38310052ace2298ab2a1f7205487bce270ad93b8e87c90f71e623b8a87bc647123243da771cee3152e07941198abe9e6306ec798866ca1f3065487bc18d156943d619883df170543ce0c882b8a1e30fac877c33105ed43b631c8781208d43ae3be8832a1d320f441950e787120ad2872c843101d438e1bf8199057943860cb90df8706) (ReplayFast.packedGroup 6 0x140e783eb21e21a3c2bc883a9a471b6463d899b0e0e14fc3568597183a199c0d98315236e348c17351b78b2e127c28991b71b5d44e663d899b133e1c1c31f803b007a1d1429f86ad0366268c3eb80050f421d1c34287e5232a265a6abc7a10e8e25fc425816d0c5e17f44184c7b8d5a06cc4d180b70c7e0014037806d00d2014c01d877318f6210441e899f227225bc36187c710b22e4c6ab86470312084c1a0915d15a946064268646a2731ab463d81b3134621044bf8327107a267c60e801903d2065c4b987e90fca25ec4cb8e2785522b526bdc5d71b0131ee0d989a30ee61f5c002806f00da014c3e586c309121a3c0e9806d00de06cc4d187730f961b0c4b787c90dea1ab43238645182e065c225898712e60a9c58a81b31346159456a82f0983b06cc4d187d7000a06c460e898318f61a443548d7b0d0d31ee0d989a3036200143eb8c7b1c6d36be4a4805f1a39348e4a4805f014a02ec31791bb1a3b46043b4490d8f52268c36c87d70cce017c494816d050618bc31885fd237620ec3b483bb121a48242084c7b8366268c60e89830e8e1dcc3be899b132e14fc63cc6f70f41214642881c697fb0fac5fe4c6387760fd479e897a983b06c460cc47d11b300140d989a311b2266c3eb806f00d21a3c3be8997121e318c6274bd988961302493c6a718f123663eb877317b106ce31f806d00d2014c028803b00aa236438281b30d221abc34a86ad1a3a31ec4b78993130625dc4b58c19183a33444c3892722720b9a493c0a1124d30760d986a713361ab44c1869513261a44002806f00d236ec241876b05e212fa0d9ccb100aa014c02888d90e0a206460e81b312f625bc691897f073248541164c1d8fde25ec65881db00aa014c02888d90e0a30744b583211a4625fc31f806d00d62c541cc8c1f12ee389c8ea84371086266c6d78077010e261c90a9072a437066411882b4a0e7388c2b64daf80aa014c02888d90e0a30744b5832120f21664691894900be24a415c82b70332485490b8daf0f461ea42c18e891a92044c08d886320e536be4a4805f1bb236ba90bc5370eae1e828eacb151a4625fc20f88109c4f0e6460f897700da01ac034803b08620eec17181b1035a082260fc06d00d60cc41ef8430983b348c4bf806d00d61f8c3f7899f12f60e6460f896f067a389c60e4c1f80aa014c02888d90e0a1fbc4bd8d2312fe1f8c4cf8399183e47544c3805f1252065c11682b50572192411c808923e313a48384e2780aa014c02888d90e0a0c2c691897f00da01ac03491f10312065c4b7820903620b8c17383bb014210c471380e6a3ab167c8ea51f180da01ac034910d05720dbc03b8431185a039a8eac05500a6014446c87051a4625fc0358069162a330c65b89771a1e0cf44b7819720460ae2687c06d00d601a407780f1014247cc68782e498f72364691897f0c7e00ec357896f067a06b463d4d1d9a4625fc03680690d221abc34a8d1c91b323646585103865647c246ccd2312fe2c541d4881511b2348c4bf83a9220600e48ea91c3055233828eacd2312fe1bd403583a900da475421b88432432266a8ead10311b2348c4bf83a9162a485c37a8b7523aa107c4cd8c5724331a9c69052179a4625fc1d48b151029440e691897f07522c5440c806d00d60ce4218843b1086266c353910305a606248fbcc6d0c8d440e0298051054e440a46ccd2312fe0ea458a88151a4625fc1d492150c7e2c5440c803b007a47544cd873f2432112c90b8d230aa21a9c8fb87510c8e19b43d187a11e16094c11781dd050e14fc22a88d911794866691897f162a47544cd86a707524854322521780da01ac0298051159a15b415382a90586100c2185215962a31b2909c05300a20154300921189b2262a907c2330472105a906c4eb09ca18c2905c23105113d8e3028f62a413046c55f4d239a46481e00287ef1ab625ea902c7e10fa93fce0b683271fe5480e3858c2aa2571a646674d2392ee32c458a8d2312de0c341e484051032480c4cd8849050a44ac207520392ee348c4b78cb1162a014c028805524061c140cb822d1f264432901c7ef0fd625ec4cb839f23ff1c7440a51a1835a084a691c9772342266c8ff87470622480c4c9875b132e32c4028805300aa1fb44c580050e3a348a901c0050fba1b0c3439201836241128ffc9770792014c028805510461fac3f685fd132e262c58a8deca3fb1c7440651a192ee46848fe87970792101440c83110d4e21243f18823133e2c5440688110dea0dbc3d0861f082147f63a891f78fba264a8d0c79712ee0f24202881910920c448d0816d08220dbc8fb51fb8302191a8fbc7e3133e2c5440851a186221a9c1e4863f23ee46844c351f98b3e15fa8d0c96b000a2c542cf91a0a3ef25ac0ed91f7130616848fc82e5104602842fe857ea3f300143a3875113261b146dd51f78b162e7c353805f125214fc22884a10932006c42f886111ba11dc3a887a11e16360438585d9157d47d60ec8208a3e701dc15b809512e5356e3f08d5a9c43119471051f187be36ca8f7c06b00d200e48f6c09f01e147ae18882e8a3d31afc4b751e79292017c494914584fa45128f2c1d505ed478e32e866304021b528f0c6f50dd5477e3ed883507ea345a8eec3311b49476e03680690d221a6c35a8d1ca3b31adc5b1c01906462d8a8e8c44b0cb9))) (q (q (ReplayFast.packedGroup 6 0x24a41c687130e22344c420897f11a22afc4778c91215523460428556871b163420c89930d2a175c45f805f1252381c32386451006114c11a87e90aae33040428abf10b623bc46190ab071922fe45f879711a2212c46888bf133e06cc4d1805300a201543f287e70fd2265c4c5897b07ca33b45b9c60d1bd9234645f899f0366268c029805100aa23445b9897f17b217142e5898b0fb218346b54bd98e0e06cc5ec89a296e710644c988bf133e166434987070c8a37f40d989a31292017c494816d064e21345b98983184233c483e86310bfa46ec1c391df12ee41347dd853d1856050480c4c21889617142eb8e57130d2dce34987070366268c29f87a111b318bc3a385fd1a9d234620c8993117e267c34987071bfa014c02880550e0a0c84873819111b243f42ed88d091b3015402980510e0a22fc4cf841913261a4c19088a90e0e376c87386450366268c4bf88d916e6139c5ecc7e9100625ec1b78c1a96e722fc4cf841913261a4c19088a921ce1c1c322805f125200dc46d8b7318ba11525b9c8bf133e1c1c20c89930d260c84454892900be439c01b88db0c8a1d543a98bd908a92ad60e3867091b31c1c349805f125245ac29f8c6b157e1e8445b8755050d23464a4805f12520c641c1900511522ad245fc1b3134622fc1938d4b12fd22fe20c89930366268c58a869311b222fc60c897f02da2dcc336866b0362234437a881506de0e7c20b841112f60a141dd83bd12de25dc3ed82a7215d23464688644983320fc5ba4b7391b210644c985990c7e2c54349879700da01a40b6913f0c8e19140c4844b11a219c40d8856d0aca01dc064859d03be1b3c61048d182da16648a048bf8366268c58a805300a2015438288bf11a21bd4406883f12fe05b489f48d180aa014c028870511b210644c98599162a1a4c3cb8ddb0c8e19144b78189089623443388b7312fe05b48a04b738366268c58a883f21ee2042468c44b083218fc58a806d00d206c41068e570d9d22fe46c85510832264c2cc86931292017c494866d1e162dcc6ed86470c8a1e843d191fb033214fc29b825308aa234446d88a5157221cc45f8037038e029c0b3828696e710644c986930b323c2c335866d0366268c58a894900be24a437a870b102a20341b7883f200a25fc0b68b7321620bfc2888143202635240b3888b05c202aa46cc05300a201544c388d90e8e30643828c5d0dea315a62ec41913261a4c3368c170f421e8c29b825317b1315e58a8c81180d306620c89930d26166446c87471e1619ac33689870366268c58a805f12520abc60c86f50e16203440a883f06de25fc0b68b732162451c20b90130f3e17643184c198832264c349866b0cda261c3238c170f421e8c8fd8537045e0774602c19b113a237423a48d9930e10644c985990366268c31f8b150d261e5c05b800500de01a4029805100aa236460c8973180a317432386450312112c25d84b90da2243c3ec8c1d19ba204462b883f0faa0cb44bf82a91cea13648a8898b0bfa171c64f4cdd86de201c1d4883312fe0eec78a4c1d800a014c01d8c1c98bb2c54002805300761bd437b8815132e0e7c68f4c058832264c58a8693000a014c01d8983180a305c4cb86f5183b1bb440a839f044930664c38599010e317420c89930b32261c04388d90366268c029805100aa123460c8ddb226225fc41f8d4f0c1a322c4c54c19891a261c20c85990366268c31f8b150f2e001403780690dea1bdc4cb86eb087e12ec36881db0fb244c44bf883f238e204a46cc9870832264c34984710cd61d244cb847b11b12f6620c89930b32021c879894900be24a46ed864703323d047a3886102c635d246cc0051306110c8f08c16883310644c18c1d12e62f6436286c111b230644cd81b313461f5c002868f19ba34e260cc41913062f6433f8c189a7306cc4d187d7000a01bc034868f0972243c0d989a300a6074c691c2a715a933764cd8053089610fc627899719ba074a46cc67d0cf623625ecc419130606cc4d187d700de01a469c87730efa266c5ec8996983b06cc4d18d230efa30744c3841913061f5c1908d390d8a3f4c4b74d39800a2e22691c419130606cc4d1863f00de01a44cb8d2312de1b1442c899b17b31a9c37b8645121e2f62691c41913061abc69c4c1d8832260c58a8c1d1a4534e60cb81b3134601bc0368fe50c8e266c37a87730d821f1a691c63f18f711742714c2986de2e4260ec1b313461df420c8983162a1f5c05b800500a600e422e847d159a15b4342910501321b1415381d2921b20fc1ff44e38aca396c2b6441998f6266c29f86ad183a06cc4d187d71a46138c4bf8d4b107e10643d0874710660eec1f58d388833015402980510366268c58a883f16ea1c146a586f50dee204c4cb841921d5138e0d989a31a4631ec4cd853f0b2e2c543eb816d064e18bc2fe84e30dea1bdc4cb877d10760eec61444e398f6266c29f816d0b2e1ab4193862f0bfa06cc4d18c1d0fae1e843a3883b077634e463d899b0a7e05b42cb86ad064e18bc2fe81b31346348c3eb87a10e8e20ec1dd87a904fa34ac4b786310c7e001401d803d039e1a3c238914709c6243439f4d2398f6266c29f86ad0b2e06cc4d187d7133e1c1c6ab8c250c7e123463d91390dae266c4cf87070a7e1ab40d989a321e225dc3d087a904ae348a878c77d0fae) (ReplayFast.packedGroup 6 0x14c0288055133e138c3cb87071096303c3828c51067a08b44b74c5180aa014c0288c0f0e0a0bc427187971096267c38381b3134601b40358ca307ca10c41b788030b8a175c4c3838d12d63d842cf8977196e343a607c2f109c61e5c425899f071a25ac0d989a30672345c1f28db297e702c45cb48bf88a206242ad88a980ee0b6a42cc5c50bae261c34bc0950ad9138e4cd899f05e2138c002805300a201543f287e7132e262c26c8e5089c7138c0d989a300de01b437a86ff235e1f1a271c4190366268c1c6896b0fd225ec34b89770fb60aac1fa84e312de33a44b9832f1d99138e1c6896b0c7e01b4034803b09c60cd48d04697883206cc4d182f1108225fc1c6896b06221a5c40185c50bae191445489868d2f06cc4d182f1108225fc18882dd000a014c1c1897309c625bc62889930fae1dcc8d444e388320e344b5806d00d20cec6908212883306cc4d1863f0d221a5435686a71326260c4cd87d710b211f478142f18366268c17886910d4e303c34b42f18366268c178899f09c62fcc20c897e8acf161c2c58b152332261a20cc1b3134610644b78325071a25ac029805100aa159c197897718a2264c3f287e7132e22fc4c54c51837a363423881bd0366268c029805100aa308e3f382e7131630560508b2c8acf1fa44bd82a90366268c20c896f064a014c02880550fca1f9c4cb898b0ace25dc45f8993037a19b417187470776183441b48bf8fae1df430688308acf06cc4d187db07ea0be441990eb03621d1c611441988320e344b5833b117e0c444bb87e912f634842b348bf8fd225ec1c6896b06761064036806b00d2191c0c482090362159c4bb82e7014203bc073858700ee025463a89868acf01a40368209036206cc4d187db18d20fd44c98c511065138e4cf8419071a25ac0d989a300a6014402a8705182a138c4bf838321fa17142eb8645056e261c22580770b3e159a271c1b31346015402980510e0a267c1c6896b0f960cf4271896e8f9701b4035803b007246ac21d44e3883233a2178c4e31306015402980510f961c14178896f162a203437a8ce885e31f2c58a838d12d622fc19e833512ee315c17889870b4615a2178c1b31346015402980510e0a3054178899b12fe2c543fc894900be00ec01c89290b163c6464a881306de0ecc88682b7069206640408c8115661bdc3848c2b0aaa171c43d4c959e3218fc01d803d0dea1cfc36c8c81056e0dc463d4c818b16252402f89290102320489485549903154c3224c7b9e32162c0d9805f1252438c2ab85d50b8e21bc4384c578366268c02a805300a21c1460a8b1500ee44b245fc1b31346015402980510f961c1460a8b15117e01dc02a805300a244b438248bf871a25ac0358c568f970bc44cd81b3134618fc58a803b007a3064406881112fe1bd439f836f073e25ec3e588bf12dd31763ed8b52917f01ac1c6896b162e261c45f833b000a01b4034805300a200ec02a8c5d00ee0b4410982090d8a06c411289930cda1d1c37985570b8e484262ec06b071a25ac19d8c5780d230962d080f0962f0cec2d180951c1d22fe19d806b0b0e162c7078095130d1f2e0d989a3064a0a1467d8b951849138e178899b0366268c58a853f101a1bd4271896f19d225cc60c8d2b12fd138e0d989a3162a20441b7880d0dea0e344b5805300a2015427189870f961c1460a86451153112c8f9856c8f97138c4c3838d12d601ac034833b19c5138e58a91b510190bc627189930366268c58b86c1130601b403787730f921bd464a8b150c8a305c323844b130e0bc42b244e38366268c64a8b15071a25ac037806909c6260c40686f50c8a191c22582f10972130423886cd0ce225bc6ed81bd12e625dc05891a489c706cc4d18c950c7e2c5440686f50c8a305c22584e3130d1a5e3e5899a883306cc4d187071a26266a1c6c419132606cc4d1800500a600ec45f899b071a267c34b86950c8e1bd437f89970eda1bb44548224984b1f6c4bb48a98366268c1c68697117e266c4548841000a30944b98c53855230de3ec87d4984b25fc19390df133d22a64cf81b31346344c75a87ca8d2f0e344cf88bf133606cc4d1894900be014c028892900aa1a5c4bf88410f961a446128705032e06640c8896f0d9a260c190916b11521fa4615897b1572306c1b79004984b0e344cf81b313461a5c4bf88bf133621045f9cd170726306a34bc1b313461f6445f838d133e05b4002805f00a6014449480550d2e1f548e78705032e066418c838321fa176c2ee8bf28d2f22fc4cd81b313461a5c3b6800500a600ec37a86ed184a25cc56682a90449309645f838d133e0c9c388871302da017c4948197070622a45f94c218822105c12a828897e7104420b8abf04aa22dc1444b1b8eda21041f288328d2f30941c6c38d117e266c20c89930366268c31f8b15192a20f440686f51636260c34b86450896138a5ecc6950c8d2c6e31f8b150366268c64a8c7a871b2c544c3858d117e266c0d989a3071a20f420c899316361a5464a899718be01bc0348bf313062f64323864505e2112c26084b90d9a11c44b786711bb624640c681df12e6314c0648c19186d2f660d98bd913452fce4c388bf133606cc4d1838d182e2f6637a8c7e871b0e344cf47cb8366268c31f806f00da1f2c3b68bf2871b261c2eb858d117e266c0d989a300be)) (q (ReplayFast.packedGroup 6 0x1ac03487d505920b040734c43854e1f84058832f05f930760d9898f000a2ebc331818912d600640f481bd12ee15d63f08574981b1f2c4cd8baf0366263c3648c0c981f02c419991e4981b0abc604c1b3131e001401d8c01834e198a5d7c1b3131e1bd43968ba385e2267a3e5c797162a2e8c37a87cb175e268c424880d19612ebe5d187cb0dea2c540d9898f000a1f645d788150cc62fee0c4836f000a014c028803b007201543ea82c50e0a2fec1d94baf8a7e16545d187cb12fe1e5c58a899f10961be43868997175e33fc31785d702da261c76f896a975f2c54348805300a201542fe8d4f0e8e1e9c5d78ded13152ebe2e585ff0c0618c40b591e68f972e8c37a8baf133e1be44cb848d175e267c3cb81b3131e0014036806b00a600ec33187e313461f643e586ed044a0f9443e8357055210c4100891c8f9700140d9898f0cc60624036806b00a6014401d803900aa1df436a91e303461c143e5882b08620dbc1db8bfba21a356c4bb4baf8f2e2c540d9898f00a601545938bfb1c662ebc1d483990f2625ec35f8f9497f72c545938c84974714fc58a869105e21e843d4899f0e8e2e8c5d789970e921d2c4c989a30fae30225d7c1b3131e0014029803b0e461bb4719839904492e8e0d9898f0e8e2c54002803b007225fc142896f0d7e264c3a887491346265c3ec87230dda38cc60e83b306ae1f525bbc83f0732306a5b9c1b3131e01b403486bf18010bc6178803d00721fe42fd805300a201543f387e30fca262c4d18b73132d2a261bb8b94921f0edc218487f812a0cec16b42f386de200a178c2f313260bc40d9898f000a01b40348053007211945448b150aca15b472b859f130602640d186610d92266c29f87a10ea2268c3ec87d516a60b0c8fa42f385e206cc4c78d0908ca354401c82f30aca15b4271c59f01310bc60d9898f12de0bc435189930d6a266c5d18c0c88331f5c3ea438d879245321a5c23504620792178c2f1132625bc1a589770366263c029805100aa1f943f38c67132e262c2388b76869735943ed8d0885e30bc43ef8d6485e306cc4c787e313461f5c3f2899710fa014c0e98489221106ce20c897706960e344b5806b00d206cc05880e6836706cc4d182f109c620fc4bf805500a6014443f8705063610644bb87db000a01dc3ea82ab19320ada43fc1b3134610644bb87db0aeb00145a94419869606cc4d182f109c620fc4bf863f007621fc48783bd12f610644b9839f055206a416944198366268c17884e3107e25fc41e899b10fe25bc1428311069610641c6896b000a01ac03481971fca079415c8997036206f403b899301ce03c43eb877d0aea1a3a487c87f12de06cc4d182f109c620fc4bf831106960e344b5806b00d2014c0288055121e1c140cb82e51a860ae2487c1b313460bc4271883f12fe0c4420c883d133621fc4b78285081e0dbc20a834b0c7e2c541c6896b0076159c724881500ee025437a89871a5618942ab487f8366268c17884e3107e25fc1888baf03620b8c43f897b0696138c5fd8973073e0aa448782d297f706cc4d182f109c620fc4bf83c7078a2ebc0d883110696106441e899b162a0e344b5894900d601a402f892905ce0284073807721c60adc1b78381080e3a2471d4baf90fe25ec1a5863f00da01a401d8209035a243e0c4841909c62c541cf91f690ff06cc4d182f109c620fc4bf83110696106458a838d12d601b403580691a7a0b8c17281b1014208240738189187625cc16891f6869710640d989a305e2138c41f897f107a266c58a838d12d601b4035806900a6014402a8303121e25ec5d78977077a0b8c17281b101422fec4b7833b0e0a30ec1b88c430312064415b90b102d6083403b807101d221fc628834b130521fe17881b31346138c41e838d12d618fc4c3808d0b4621fc36788a50cce07225fdc977060625fc4a4805f12522e5414281b906de0dcc1ba8c47102a3a246a34baf871a25ac029805100aa0cbc19a870517f625ba487c303083206cc4d182f109c620fc4bf883d13360e344b5805300a2015448789770fb60cbc19a82ab07ea1c144b78197050a07940d880b10601243e1a48303083206cc4d182f109c620fc4bf883d133618fc58a838d12d6252402f803b007a243c4b9833b073e25bc40a82850dea1cfc3d487a318d61b64285853d188e2ebc6d78873037a217c00e81ea975f06cc4d182f109c620fc4bf883d13360a143fc841900be24a41e281b9081e417c13f8391a0de0e42487c2dd06920c0c20c81b313460bc4271883f12fe20f44cd87f900de01a4157833f03b6303c4c38f19121e0d2c4c18baf0d8a264c62b8c810c8a31ec225874918d32e1425c4c578366268c17884e3107e25fc78c883d13361fe41c6896b129201ac034805f12521bdc384870b18f621ac03b808101d2028417381c310a92ebe0378069232d0d2e2c582f10366268c271883d133610641c6805f1252114429f84a1182e0d2c00d490f8366268c17884e3107e25fc20c83031e32162c16e82af067e076c41e899b0ff20e3402f8929121e1b6463d8c810e121c2c55f8861003631445d7898298a306cc4d182f109c620fc89d897e981f0c0c58a838d12d6303c1b791f31d7d303e2718b15102a1bd46078b1508320e344b580e520e5303e2718b15102a1bd458a84191ff9138e178838d12d6) (ReplayFast.packedGroup 6 0xe44bb81bd05ce0b8c09f86911292017c3f48928807306cc4c781e113061b1c4cd8051000a00e4199896b0dce267c17889730fd21bd44cb897b1812109c5c8810708f6117c4914c098366263c0f0898300aa014c028828b0e0a076c60d836f180e261c2358c088dcf1f6c1f581b3131e07844c186bd0d8e014c02a8d3f107e1b9c406883317461e3a487c46b0ad9159e0d9898f03c2260c35e81db12fe0a2c036806b00a600ec01c81d50ace32544bb8c0b121d32564bf85670366263c0f089830d8e266c02a805300a20a2c382831f0d7a264c348894900da01ac02f803b007206f417382e3077604fc2188439107e0edc1a4892996b6333a2b3c1b3131e07844c186c713360a2c35e89930d22076c4d18f950ea225ec2b383df1941159e036806b0862382421c42e98bae3302145c28b0ace25bc174832512fd15de3ed82f885d3159c174896e8acf0a2c18181e1130606cc4c7806d00d2068c365821285d30a2c0f0898306260ca44bb896b0b423312145c2e912fe159c0d9898f03c2260c035806918461a4436586c70d7a25bc4cd8993192a31342bb89871832267c64f8977037a0a2c4b585a1067212d4077428b999e0bc438785d71292017c49487530eaa1e643138631027a05a41454ca1999e25da64fd103065625ec6058ca099330cac1f582f8992b06cc4c781e113061af436386cb12de1a444c9899b13461d44667920712ed313658a81e1130606cc7e5898e8aeb0f4c17142e98366263c0f089830aea25dc58a82e9133e308c34886cb0d8e1af44b7899b13260a145428c4c984707844c1806f00d23254544c47b09750ba62b381b3131e07844c1800505e21bd4544865d089611ac1744a898aea25dc0d9898f03c2260c36586c712de266c544897b0552349c6114c958366263c0f0845f1305313640a836f073e2e544bd45678b32159c4b54c2383c2260c0d9898f0d8e266c4b9887d132d2a1637a8ba319b21e8a160c30505690afe03b855a83c32a144cf81e112fe313416082bf175e06cc4c7806f00da014c0288055192a1f1c36486bb12de264c21e8325193225dc0de8c2299332a146b34c95989a2a144cf8d11057d31366858a85857e2ebc160844b0b2a31344d18c7f0b8a19dc5424c4d857e2ebc6268b151b162052626c1b3131e0afc40c81e112fe0014029805100aa1c1462686c90d7625bc7ca899312f6356c4bb83c918eb06f48a64c4d8366263c15f81e112fe2ebc002865f031230ec4bd8005162a356c40a897706de443215fcc4d057e31d40f08c950cee21244064c95933e0afc6844c4d989a265c4cd8973133e0afc63a81e11092320658a880c98af21244074c4d80a2014c02a82c1133614fc15f89a3130e162463a843f189a262c002803b152a1bc43c982250fba1f541b19126989b18042e38626857f31d415f8997189a0b040028053087e1bc48278c36989b266c359859518ea0afc4cb853f0582112c64c8987152a1d1c3d08b15102a434c4cf42bf98ea266c4b9899f057e315c40a42bf933631d43598c810df61bf42ca81b3131e07844bf853f0582112c002805300a201541b782bf13261f5c626896f0d7e197c80e81890e0a44344bb81cf1b7a1262626c94900be24a4142901b064a105c3a7874d17f7059462642bf8d6616540d9898f03c225fc29f82c108961d243ec901b094219b40d8846512de07844bf836f000a01b4034805f00a601444948055130e1f545fd820906060afc3828c071e32421a640c99b0a7e320457989929903266c0f0897f0a7e06cc4c78c811a5647a263ac99b192a31d264cc1b3131e11941604c959746265c0d9898f0582195437a8c81858210f4359853f0fb21e843a387491c96264a63acc75134525ce37c82f083c30b040d9898f08ca07844cf85950582112c174d0cd130d078617489a303c225cc58a8cb10366263c1d48c7b9c6630d20f0c1e1133e0ba44d18c75133e268c58a88150732338263ac6f5175e2e8c4cd89970a7e1acc77842e98366263c2ca82c1089600146a08b15164e2ebc32a82e913361d1c29f849908e22e8c4cb874913261f5c3424c578cee261c2e282c1089633d2174c6f5175e31cc4cd41e180de01b417886f51a1207844cd8841237d078617886f505821be44cb913305e207843fd8cfe83c30bc437c89970d661c3c386853f0b2a10143d381e1071617743188111056e0c2c4bb87db1ac90786359853f0b2a0b0422584990a2211c4250894900be014c028892900aa21bc6158abf117a315c439900b050e180c0a0831f1e2207844c582e912d625dc0588b2c98af11c435981b3131e001413d825312de19b44c986bf0fae44d2628c0790571307618d90de858330744c987dd000a06cc4c782c10cba2ebc4cd86b30a7e1bd43d087471c7d307600281b3131e0b0432e8baf13361acc29f8ba3132e1bd45794c0d80320c8c0f64ba38366263c37a87231745243e1f5890f0f971f6c15583f505f10b060d9898f0f96266c36486bb12de0b04181831f06520c4c4b9896b12ee216615387e1016242ea160c7cb13362ebc0d9898f0d76264c2ca86c912de2c54348800500a630344b986630312075460e8c4312ee06f40f482c10fb2268c62c89970366263c0028053007619b43388747092a1bb437582252426189c42c899f073e38ca160c4b50366263c0028baf0cc6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2b4e0028d171a3e17141a48ea70fea262449d895b1a720dbc1d483af204e202c5108d9709ba13cc51f858b15a60eec6a08d3d1a4e350c3a382730f061df44c58a4f07fa1a6c4fd83110aae10442078caf05ca05ac14190a69a8708943774d418f9e20bc3754ad39d4e2b4c3fa8ea70f0a1e0c4c586170fb220d2440c881111134f63b686ef1066089613582249a7300143fa8d171a3e36c42f88a3f0692203c38e8d27025e04345928a4d0dea171469c89fb0fea256c49d89890b161a9c32385550312114c16d83030aae34f44e68337067628844d983bd209a33c403d82e305ca46ec8fd8141153134f618187f512b62624753899700e201ec17282e713660eec1de81bd067243ac5124d39854e0b6416a8189065a3c844e64d27942e1fd45294d1f800a17ac2f690271b61345e00291731019344e002839f1b62204409782d49a2300142358f5b0cba1984722850104960112687c4d5044d03d655f885300fe03d403a4b218d8a2c82685c789107534260a7810499f71fac4f84ced8df227aa671c6bb0d0d33863f689f099bb163c3568d7099b304041b54b158d9a2c52662c31513b532de3f889ea9963171c4f14ca38042082229dc53b089e1262650c7e513d5327e3bc8830992b1fbc4ee4c858fd627aa1e9c6ad0c890bae1e982ea99031f8c4f84c7b82ca3eea631c24906c9313650b8a11138a268c5094c459422065c4e24c358b8616ec0928104985b00fc2fd4c27942e1c1c5084c23946a307e35484510b12311260dc26b0de5302e4f68dd313d1302633586990d2627525eecbd70b8616ec09284f90bf52f5e28c84ef0a992ebe0e582f8974705ec0be8127004203b25c7c3fb16ed2e1e30a878310612dde3c2883296e709cc3c74b4382aa2c1a591c02104252c560108210956709c401e4a85800a2d0a38ac2b30e29268e3838dda863b0c747e944cb8c7a132a4cfc6931bf91e36381902a8f171f3c745468d800a048402246898d1a1a222fbc78b00b61e322f9c5f3008217da38ac0090e29266e3548c72932f002c87c499380162aca4c7c6a3199d261e38d8bd68997132c8c9498380c63e3a4bfc4411c4125ee49f8eee92ef0c5c6af496f8e5e3fea4b5c5891ded252634c8918925314ac73b49258d723a0a48ac7dd12291c1634c8f6c8cef1f645c745678eee45ba25ac06720110bc600a900a85171f7479b41e18efa44120d9c331209501be155901680d718dc75c406984d2089202ac4bd0a361302029cbdd007901460028787161200ec345403d800a017201dc005170d00e600e81ec800b00e4202828b03c2260c0d9898f000a308c34886cb0d8e1af44b78e951336264c1428a85007625dc0de81e50312198c225846b095e00f201dc06f134600e40d9898f03c2260c61186910d8e266c35e89930d9625bc142805500a601441458705150a1f6c01d896b123e318c1b7838306e2267c4bd8d79102900ee01c81b3131e07844c18c230d221b1c4cd86bd13261b2c4b7828505162a14002806b00d200ec62680b10b42261c074858b00ee15642258c0080df00e40d9898f03c2260c61186910d8e266c35e89930d9625bc1428405150a206442487e31902267a036c2ab00bf1f6c3ea403d80720154029805105161c144c3858b080a0cfc2ac91ef184d00e64bf805500a60144145870503c2260c0d9898f000a00ec01e803912de1b2c02f898708d624942d185670cc225ac5d78ba303120c844cb87410cee1fac4d1856d107e01dc591405f8366263c0f08983007225bc365897f00aa014c028828b0e0a01b4034805f133e01bc4cd82f106060c2c6a5821112ee268c0d881cf23b6369c4c942f192fe06cc4c781e1130600e44b786cb00be267c2c5805500a601441458705000a01b403482f10b8a12d40c482130cc20cf4225866f12d512d602a805300a20a2c38281b3131e0ad41b788111c6620fc64242f18366263c0f089830d96017c4cf806f133601b403482f112ee2dcc19891db1326302c10889a30362369a178c1b3131e07844c186cb0b160154029805105161c14002806d00d20bc40c482130cc20cf42258d7712d50bc602a805300a20a2c38281e1130601b4035894905720ad44b5807706de0cf470b8c2d0861017e2c581b3131e07844c186cb00aa014c028828b0e0a01b4035806905e2175c37a805f125225dc58a896b067a084c108818903620ae403b84b51c2d2c5602a805300a20a2c38281b3131e021c668855b0312112c332497383b20842494c05500a6014414587050fd225ec0d9898f03c2260c365806d00d20cc47008c1e80bf0154029805105161c142a881e113060c0c190896b0b4247ba01cc03900be24a44cf494980aa014c028828b19a21c12494c2f10dea159c4c385d70b1606cc4c780050dcf34dc32e456783c2260c0d9898f000a2e7202fc97f00be25ec0ed85670dce2e8c6b746e7962a2c9a2b3c28b1f2901be037806d175e210c3e6405f92fe2ddc4d18399186a06cc4c78b151c6500e614581db12fe06cc4c7803913463e544bd87e3133e0e6458a8c7a8073159c0d9898f03c2260c02a805300a20a2c382831f0d7a264c0ed897f00da01ac034803912ee0d0c0de82e705c602841dd805f133e20fc21b836f056e01dc2d080e880bf06cc4c781e113061b1c4cd805500a601441458705063e1af44c9897f0ace) (ReplayFast.packedGroup 6 0x496e0b1862b0282031a92cc1bb0ebe19b292bc29f0d860842850c2a921412c7e0de866d0a260b9c171858308ea04fc58f52558b82494e21f856ca4a31dbc3b8803ca49f1f243e1826104761b24150524d88b612ec2778448a25301141d29128a4971f4c16b52498c661a1434786bf03a546662cf9198a48f167c91f80950ad213f46cb8f21248b067c16d52439aa615fc24580af0079421e0b5816d210d4906430801a9197232c1ee523f812a423a63dcc7b082948f634786890c661b5a91dc6330d7e1a1a91cc3251d9d45462419150a46f09bc0e952358fd227ca919c43f097548c65428aa099d320f439946ff8d5e1bfc674522f8c661af4688522d8a7e406a915c15305560db4216823f044d39564eb89bd1caa29c28f9d22b00bb01744148a8503a247cc3e98e36a3e707448f9405d80ba48ac3c48a84a45748ac916883b1a1647dc244913aa45b0fec1fe882b091218ec90982f50d1d48ae33b9221106948a61c08416964f2c9c40883ad16c1489e058833305ed43a63bd90e8840f16741035225917a3082911c1cb060148861fd83fd0079487e2b58e45013148760e582f6a42b1b1423e8aa2a42700f4242913aa423164c7f952098d8a073c2418aa323e5481e05682f6a11b1dcc84651f78166451a8f9d0db228e47be31d8e36a1b70ff486d51e987061042545c6331515479e00c8876a3c32c7443551df87be0d9a8edcb3d1025475613287c8a3a7049c0bc51cf82b214ac8e3c273007946fe1f483e7007946de31d868ea36b01ec4cb51af8f021dfc01e51ab80ee03128d4c8a110d5469605980570d0644ea8cbc4d918dd3696153832d1b49464e153832d2209461e03880aaa30b0dd47dd5183874e05e28bfc6371c1145ee108820f04860a928bac783107545ce153832d175d45be12182a2a2a31b1434451478f0e1e2401e5141909620c289fc1a51e9e198a89dca850b0944e62c58c8aa26b098c151513186662dba896cd85106644263bc803c9017202c884512981220b52893c39f1756442616a8091173144160e787df05f9440e3df87b7049d0e961d383a5008943e62de85bb020213440224ba587422e9287bd0f7135a0c444d450f7864e0c544fa50f193720c9c51350e38fe61fc4507473398061ccc86fc80f101a17bc79050d396ea092c280873ea15f0a147e450ab90222034399c7331e41429e3c48832a12f2d8440a507d86d641ce0a88106a0970e5c1ca8044a0532054813c3a3204b0e840225017902220341d18b60a02b20f48048c0320270e846cb500b814e4062804c83d1e6d33be1698cef05b13ff61ef82f89ff708e48e94fe5846a425a7e9c36104493a8e75189cf0d462962751c6950d5e2742002c0051d453e3e002917a9edb00148bf4f4f800a460a7a0c005230d3cde0029174962300145884f35800a4092790c005204d2d860028b609e2b00148144db1800a36c2755c0051d553c0e0029014978700145e14d9f800a367a77bc0051e9d3aa60028ea89de3001479a4e7b800a39ea752c0051d493b1e0028ec69cf3001473c4875800a21d26cbc0051b2d1cc600287309b3700146cd4ac5800a2b12434c00510d135f60028d7c980700146014b99800a2e625acc00516b12fbe0028bee967b001459e4bf5800a2fd2564c00515912c260028b08960700145814b0b800a2c2a011c005004500960028024960f00145834045800a0112555c00515552b1e0028ac69ddf0ad415c8649022e13a44354ecd8d2a0664323823905693ae634a8644996b0cd465a4eb58e3a1bba745c0050bd217940224e89812a04ac2b44e83849206b273bc3351d99396e0029027101e38ee12582d88e8300146cb87409c4313fc280856c9c1300140d1901d0cc213fc8c14e0194e60f245144dd38f9e34426dec00523090ed61248131076936ce126824b05b536be04883391c91369e3f389cc80bb001441988310cee05641fd805c9b17001455586ec9af315ec2c28d778b4202d257fc005008a2b2457f4b43800a1f7c17e868b16861a1a6bac5251ae3170c59685bb1adf04946844d6b816a15fa6b3c3f706ca09b441d442d82b210b26b2c4730a66127a6afc7d10fa6355e3458e4b04e2074a6a3c3c9104535066898a751a7b1f9c52b4d138fc61fb452a4ad394e21f8c53946e3800a345c2e28d1f1a821bd4391871d10162aac3958125025e17c456982a91a260dac16c86e30dc206240d48337067607c41008d3d1a8e2abc6a5ca730fda294a6a3ca41144629345308d95136934f638e87230dea34f453b87d70d0d34f63ec88310bfa191c5118d2199e226d2569c0051a2e3504555812f10161c7439186f515a6347c7488a11143634f43e887d71a4134f65698d171a821c7468f8d271d22286c69e878510660fb450488310bfa0eec5c789f30b8a0c4467f8cf1141626ac2d082e50142372a69ec00515a6345c6a08aab1a3e3a4450d871d0e462844097880b0dea34f4419883102b200f429189291cea18e4690c2d914ee348269ec00515a6345c6a08aab0be2283468f8e911436162c38e8d270e462844507893312f204bc40586f50b8a1d1c3c1877d007a284c09a86930c2e20d41f783fd141227cc6a38d3d13561a4c67885570bfe01ec6ff866c9a8f284469082da9a83001468b880f075e409c1cf84f30c7a31ba69ec32f067627cc69cc98f1389)) (q (ReplayFast.packedGroup 6 0x66a9b5ca29077a280a9b3d36713f14da62ac81190aa94b0696089cea6cf0ef450f4e0b868a382a964d2c925754d964fe8a01189e280a9b1c6eb04da1bc29b0c30b064226a29afc7ef14214d769ac875126b71fbc50b53598fde284a747c7851d1d4d5e4fe92df13cd4d5602b8792a69f4d3c40153538f0a087c37653518fd2284a9a7c7e9184d2f463eb8bd0a69b1e240e6868ea697067c169534985aa080416c52c98fde4b229a3ca09079227ca9a2c43708660ce488753438b764cfc2e05341887e1b4c3b58cbea67f054c95452238fc2488a982ca110786288a97fca19078628aa97ec19713dd4aae308861300791ec641e92a28eb71d6c3a8874b14c51d6e532875b14d51dbe15481aa86ab4bfc95584fd087e10f4982876f0cb2117c3d88ac907423bdc8ea803d06aa153c49588490846093c1b0860b0b8524ae495882b0a590d5697f93050ede196495587b115920e848ea803d087a10fc30583548f631dbc23292ff25fa4c1421f92ab09fa1ec28eac26b04ca093a3e0ccc113711ec62fd810123aa170a1aac5c306c20d5412787c10f61315e2e181250bf51dbe97f92fd260a10f421f92ab09fa1dbc62b85e708ba153c3679341256d4bf6220843f0de24ac454a83610b86056497e4c57a55613f423784af095a1dbc220843d087e4bfc982933f26864cac2fb8c5707c200f4305852c98af2b241d08c56a6874c7c99e534187ee00f430887870a594cfe95584fd08de12bc21e932b256d4cf63ee857aa3ab4adc495c3f712551dbe220843f25fe4aac3b78e8b265a475299dc9fd0616279a8ead2ab0ede179c22592ff087e10f4745845d260a475495b528b855646728eac69107ee0f9499a803d0f821ef428e8b8d0b861b4c1b08355049e06240cf928b0c92288c60e89e68edf110421f92ff25561dbc56491d5265b088437851d58ede4bfc9558ac909fa11bc25784ad087a10fc2258bf507424cd434891d526594ce62aa8e3ca3ab09ac132824f03124a2432492b88edf4bfc21f843d095a4cd43b785c306c22adc95b47b1a206093c8ea87b1266f14b401e476fa5fe10fc21e84ad266a11040ac92b725622a543b7803ca66b0fdc1fc803d0c221de4296530582b24c12999ca6313a62b845005331a01a15f2997c03d24a2135c377532da65a10040aa81590af94cb61f992d3254949be306932b160e353a936d26f24d94cae3068d52a57b0aa495e532994021be4501532795920e8477b532582b200f2991c52b0f253d0e3f48f42a6430c4c570530189b24c0298fc1590fba182c01d803d04e61a3a98eca0d0fde292a98dc7eb14954c6616c82d3065e026a98bc12f02620b62985c05926154b8e19692e2a62b0e9492e529b854e4a6a989c83f17dd4c4619782d2a6070cbc97152ffa5564bfc98181590b66350c97e8a94a61f393c9765303a6064aaa986c3a505a9475613991d4a617016c20153098afa34242e153078bce4a8a982c151087e170a97fd2ab087e4bfc2e1860d259d4c0e21f93018b864bfe092815102094af66de82d8a5574aac95e843f0b76473c97d52fd8a5600f297dc6ef06c21702955d2ab25794be615b89f0a5ef28443f78a60a55710fc9558d43007a16ec22089289a8709cc7478d42a5eb286c3f48a74a5074a0c53a52f38a9e14b27a8cf5113e14bc624292a4a5df284c3a88a16a5db3d0c50c492b8c2200f241cc8391255395672a8a3aa5d729bc37c8a72a5d33e5450d52e78fd6289a972c05b07fd4b8e15382d6a5c331144ee52df86160ada96dca07061627c2969c60b00794b2650a8a11189e285a95fc33b05a94af6964843f257a4afc96992b6a57f4b2421f83f70b820d5440a92b6a51f3fe496d92bf10461fac9478a45144e19140cc92dd9e323bca96dc01114c2292c5378a2d0c921e348a5819118562ae40388558a5b34b5c3f582e514014b5e1728a06a5ab0a9c5ef52d3887e4aac553803ca5a3210c3e452c9887e4a8c2dd92c9259f4b2c966c7ef0fd62852965cefb14354b26416880ca36f1f748db52c7946e163c52244ad895a13dc23752c583121922961ca230706279a960c2851445391e7238a5f14da1bdc53852bf8c924a3c41152bd902a0d542e052bb94c229bc6278a72a5731fac52d52b7a50a4a0295ac9f915c2272a959ca0d180e26aa958c27304d61bb2957c9d913e20c7c4ec8a6915c2281a956c58b14954aae0ac81510b7d4aa60908104a54f12bc2b452a58fc215ea951ce7114321fcc53652a194e229b44eb8a0514ce4a7e3a4898ea2831f6c1f59140a53b2cf440a529b874a4a6619582d2a52f393c3f78a18a52b12bc251857aa527065c4e9527f8fc649fa20ec41f083a1f22948c33922ad397672e8a74a51f296c3ad8a58a19b29d48668a4aa50f4a1c4f8528d8fc6299a945c64914bd4a263248a6099cf339c4e9528793b2339c53052858fc64a0e3f28a6ea50329d493fc7eb14d949e693c926ca4fb275452e822d13d949ee14c824ea4f31f8c72e5277902a20341cc8848a4eb0b4c16c833b013549ce83589ca9b1f27dc5018a011b1e27fa938cca113dd49be3f2864514b52e363eb8b8ca4db29c45368c4f14bd49ae4f689eb189e279a934c3a30089499e3ee8580a4cb01142688e7899b336f466c526382aa053c1b652618d2a19b292fc6c717390f3e1e783d1152d49760d1833705b5) (ReplayFast.packedGroup 6 0x4ece5368d0514e14ec62b691230ac9075e0eb827500790d5648e8355034d4ea69d493b1256d44a619c9128a76318d430793b0a7534ea495b53b1a08e432c01e53a98c6a4d0682390cb266f00f4984c1031681411e3b89046a5b34ac47144c6398c6069a865c4d721950a5e1f08296a4f30ca44de524f8c6e356a6ccc18b036e061a673c4d3007930b60218c2c98eb162c9d94c57a62e4c625f2cd99249d153e5bf836b04d6089a1dcca6713ae28ac5028c7513dd0d6612483b886ab09241b4428d86aa051c9d4828d0fae20ec21f87870cf6342c6b8833f807a040c2e1428d86b20cfc0a3854f087a17b49d4843f0b86342414681048a9f0d6419f85e7028e4ea427e854f087a11bc257933c8a9f0d6419f8ac90742179c2f68147275213f42e2844b0d22193c32c86bb0d7a3bdc2a7843f1092170c996843d25b2040c01e852d0e8e19e49df8363049e09dc99e85870ede1fac9f78a6a8edf28f484e8a72867f4c3c21f8c5706b20cfc745844b0ede1104348932d24f11dbe0a3833f26824ada19fc46518ad0a363ee8b4a828f4f840a3835909fa11bc257843d26564f840a3843f06b213f49d493e90bda11bc257843d26124f840a3843f06b24ea49f485c3159212b4220843d06aa0e849968103067e1b442fb852d007a0a349d8433fa7c2051c21f835909fa4ea49f485c302061104564932d074211bc256843d06aa112c34886cd067e2c44673433f8f5a4cdc3b7414797ca10f421f93a91ae2051a114cf212631051e1ac84fd0c9e19645f2843f08be4fa456485ed2752170c082805900ae08a40a38d09087a4f842c293090fa21f842d280e5013e0cfa114cbf5167a1b549d0829904510cfe19f86c927d5398e7318f3a867f009c19f40e59e4203929f5d3a1259d4f9621f932c97cb117c9f4835915924f949898be50cb2193c9f093a90b8a0d5434886d5087a10fc2e1810304560e842258b2d26561f646ad87d50142161c41d82a906c61d1c1278277051a00f428293eb27df15543d393ed8a7e28ba9f5c9991286258c5238a6513da280c5148a79195e401c6238f2ca7d34f8462bd3a906b213f421f8c56a7cb2f9432c864f27520d6427e93e9159217b41d08ef710923e4422f843f0a9e4cb421e85f70b8614b4881c10300792f969d4835909fa0d543649103087e430c21e87db1eda4f940eb8125020600f4022877b05222f92881c65927520d6427e843f087a170c0928103008a4fa41d08ef70f7a1eb499b9102a7d30d6427e843f2752170c092864f008a4cb495b53e7939606f44fc53c7a57a0aa411e93c6a7c34f841ac843d0aba4caa9f2c779106e1ef429653e38b2a28da99bc21d266d4f861ac85e71d164adc220843f265a4c3a9efc23f0de14f7629f8a3aa7b7412c1b453d793962914520906b13c54f4e50589c9146a27dc48d8a1ca7534f4c306835506b216d49d493d715914f66136826921fd4f5e9e692cf15fb0e8457e53a9a7a64ea29eac7e116a54f4e22083590b664d8c9e653d18fd2286a9e6c60b0c1e00f29e4c52b0f214eee15487d4a7070d941308432a5b319642318f91a0964e0c0224297852e10da1acc43f0b7610fc1ac92d90b823e4488d8814a767165451750a78fae429a96cc43f06b2110486492a286b318349e4835924ed4a3e3f58d47144d0d6621f85c102024f249e68bab08824324225869106b21b0c40a836f250e4a2c3f593b6a447278c0cb89caa04b2054230902486b31e5c21f85c102024f249e68bab0ff211048648f9106aa112c34893b309ba116c23086d327a60dbc1ac83990c1600f494787e1244639dc0508e4d27a24eea947c5fd14f24a3c4d0894712ce29bc5258a6113e228b494492ad22961e340c8886b1fde0ada947ca790fd627ac4a08a27258e28041e4928f25b14f4e40a93c8a7a31fac9e7c9eb148a289c7f989b8a76710fc2e0810127664f229e6c46327654f2630693c8a7971b5c9a6c7d726991dbe3b79102a79310fc22090c9256d4f1e6de83648edf1dbc1b253c5872a4e0e10e9382a787072c13a53b1843a4ec41274a8195020c4418989c6a783147429587c8a1933e44864936300794efe32787d4a77b0a843e44ce7a50e1fac52d8ce713d54eee4f88a4b180e26fa278c5bb0b7a13c40808044a77328041e48a26a7674ecc02253418d821b0c9a053b794b627ac4e98a01032e44329dac5270a561a3a9d9c3a110294ec60f98274a5fb4bf44eb53af94be275c11689ee9c03380450153ad944a0f244ff53ab85520e4c94853a98c1a4ada072c2d901ca0b4a9d3c5d714894e963f18a5ea7471f9453151c385520e4c80891c2a7431bac9b18792a73f1d44339539d887e4d0a9cdca271402298c48d89d2989b31344ee53998b823e440825397815a00f29cac9c51426263c4f95393901a205459e8848a72301dc16c538f94e629bc53489d9253e281a9c6c7ef142933b667689ec9e773cec50d538b829e16129c4c7ef1419435e3f787e31431081686b8205086d4e1e0498568a193135c8645385843e4e0e147824e9d870c4c76150c789ae431a9c0c9f1063628b2794cf2914514dfe153832d05a54df630d87a6a6f7285c9bcc7f314d54dde012834104114dd63d382330f414dce3b68836a6e307dc218433f867e039a9b7ca4313f234544e5536d886610dc19e8daca5674acc4ee51a9a352))) (q (q (ReplayFast.packedGroup 6 0xb62a1ac81b0cd550ce2758644a8630e9415383df23220d94a17c221008950b600a80130ce150ae4b8831f1fb950a62fe8205162629644e793a5284a28447ca8bf51446246c4fe9427854e481631e9204a84b1c74a0f942384422adaa0fcac921f14ce62688502a6332c740db4b13840a2c4c3f5941f26324adc2f387330f6e1fbc5d58a14828f1a442258cdb028d4c664e98a6314b625044b08995055e291495b87f917ea289c2c583250fde452c50a931910461d843b19339283a3c7299cc58b08a6175499c4f1d957e0e4478e8a96a6330aa41cf83bb277246345b881012632508611e81a8a83f1fac4e98a63040a296c4a08961132a2c4c369848d0d224adc5fa8a270c0a181c1929421148a506c40d866d1ee206eca0f54218bce1ccc72b87b7028d507e7a5941d9ff62522a0dc3250c0e181441083cb1ee250646a48949032a08cc11c886303da247c00e54198c0e3d2a0dbc1b7282f11d4338471188a61c44322541582d618c2287c50f098d504e2cc80c8962708143cb8691256e1fe43f5899512c2250452d8a6313d6274c1168197063e1bd41468649162613a45228eef144e210c96e822b1dfa2b2450a94118732204a96ec31f0e2e241c4378fef81120ae2777c197063e192411684e91e623bbc3b08903079a3fec96e4903863e21cc4818ecd0e2d3bbe0cb831f045a3dc44bb8eef1fde0ae2589c5e70ada205403b8b12a81f02241c082bca81b15b42d18f8aa817273c66789fca54b167495253fb8142031a9f8d1bf05f544fe021913ea71f282c2c78a0c8a5b0c9419389a4840b4fc4102864d27f64e3c31a87230a5a198c71292e903422b2463784d125394ffe37a87a0a71f4b3c9f8820527f62fd45398a6914de1d24348852d0dea2d8408088cf271e1b2c3d0853f14794fee9f882050c9a28b49fd86350e4614b43318a1b0312389461d89f0a7f74fc49ff86cb147a29a453793fb14e61d2496786910a5a1bd463953ffa7e228b49fd8a7313b20a145348a6f0e921a443d186f527fd3896712940aa80713449c953f18c9a0814a0187230c6a4fec9f8540b834a2b247194e2584921c8c31a8e251e4150260d28ac91029501e18193eb1d09500e96782050a5a4fec39186f50d22500c365875b0fd650165358c73146d500e102852d16c204049fd87230dea1a443ad9403119e1fac9738a6b1926274aa01c75b0fd650064e98a01199e298a9fdc2050c9a1cb429693fb280218d433181a5159231bc71984d11e415006102872d27ff14b496753fb840a1cb4296864d259e1cb431a866327f6203477b824915914ff62e181251e292a1e2d18a869e07068c31a8f030cc54fde32b87251e9d4fae04882daa7c31614253857e9d372f947458e9aa753278418589f6a5eb278c18589f8840b08149d492f4a77b025c9f553a9840a4a5a957c31f0652269a575caeb05712d4e3f0863716a52a6e4e2831313e5193632a8146840b14b43268657256e1c9478a8a9b1ab6081254dc101055236f498b8ddf06d5081629692b71e2a1c9c39293bd0caa081436581010dea2de42e28131108a2a6c9f092af07764ea4892826105454f863f18a6713ae281453892d78ea2263a54dd3fd0fc628141dc83c91455081608086f50d224ffc8258b790daa1a442e2812b0bd24f840fa8845040a0eec1f183e127ee26844a3896714d228f44f88a0725b629cc01e8acb25ae0b8c67f850502822a6a9ffc6f514f24ffca008a75145a27c41c190fd1f5a175c52554018dea4fda9ffc5c527ee4ff653a8a2d21fa27c29fbc7e314ce28ec538875118e54f061ca824106c94ef6296871b256d477e15591dea75310cc21b817706852f9674585bc8a37327c01e41d783ae314c29641d7851a198c28d86c9034e1b2448e852d0486092464f933527522f9441481d6a66b0fdc884c3f90079327e2698aa697cb24741aa83652752054c3e893c11b0a00f23e4c611193d146e296828d0cc6146c62987c8905f1f6441d47c98d92069c364824927ee209c41683f707f21f5401e835f09a6170a28dc28d0cc61b24296851b034a20bc6de839309f213cc5f2910907ee0fe415087c9160e4cd2884c2a906da16d408188370ef64422417c2a90a9e04042da80450faa13e49fe83f707ca20bc9de53fd86ca20dc3bd82268a371b240d386c90a5a090c1248c2d27ee0fdc1fc803d0ef2134c3e4851b00d54fde48e83550b6a4ea61b287d1218514b614693a90a5a18d433193f7264e4fc49fdc6350d921eb448e86eca64f4c9c406452d8c6e4ea414686630a5a4fec0d08ac924ed4fee9d4828d0a5a1b5433193f70bee069c1248ef710922a7c0eb93f987c60f8401e452d8c6e14b2999c557149514b699993a90d920a3433193f7034e092477b87bd0f5a4fe4736852ca7f3075c1dd92af27eb0fcc1f8803ca6671b249d4828d0cc64fdc5fa8e95123a069c124881527ea40f42da8e6d007a0d541f883bb26654fde5d581a515914fd614693a90cc62fd436481a70492205477b87bd0f5a069c1248e95123a14b40eb83bb27ea16dc1b582ab26654fd61dd8e95067e0fc4999c7eb2665075e0d38249048624741b283550556040c0eb452d89a6121429653f38fd6298a9d4d2b727520a3431a93f189b211249f7c6eb0a524e829f5ce8b0ad94fa623d8448a7c33a2c63a53bf8b7a16ec08084cd0089) (ReplayFast.packedGroup 6 0x1ef409693391e9601141d08c950fde3eb418d8a0886af1b643fc86cd0f2e0d5c3f7893312f24e3c505944f14190d5ea2c92fb10460eec1ab87ad23f90d5e38e835724d22e940209264a5f71d1c97d80410086499631e9264a5f71c741ab926909b24beaa26cd81182e2c3c2ec944c86af1f4c37683571029516638e85c51592179c2d985b528b2516e1d08221265a1f4c1b554579c0e08cc10294570d9a514c6f685c5284a51663f78a0b1b022832a24c2051c0e08cca2485fd28af50949af545586e20c6c20754498e3a0a3436686912891514e2f38deca8a3087c6c554498bfa1c74a2485e70b7a16ec2b2856d09a2167c7a58f8aa89317f4a2486d90ff21e5c59794250fde282c5068979289f11446468d81182e4da4275944d846e3bcaa24c58718ea4a5e2f385649c0f4adc10293a51c0e4a5a85fc7e1217d381e70386910fc6299c0a3943d89b2323c08085e90b8150d615583df265f412c997541b8a26142c66e4e078db2081411986cd0f2e1f8c4a2899d14be28ec5248e070b1e114464682371b024da42758ef2a6830e6c0cf82a905a549d60cf92749153062445451978c7a465a647c63d09b211246478e78a54f006c250528d8c7a136449052798fd2282a703ca671476381c52451498c7a4d0266cc1010b852f961548cd900892e168a58627157e141c477868c96270214061492d820609645f2468d952e15040b2862c84670814589868d04661c749d242338d1a08143698b1304662e148a485e71e9647fc4965149840a1a349d24f659d1643e242fc63d09b24fa2346c2050da62c4c1198b850d1a179c38e828d102a3d2c2b2856d0b464522346cb1304661a343908869040a1b4c42f8f951d161bd448189dd045a2712481c10116f1217e74593bd012e4a9a346d28d162608cc146885f040a1b4c5c287970d221a3420292970fde1f8c4a2899d13ae240c4f792fd063e08b47b28ecd05720ad4274811720e1240e543927912054bfe3f090c0a54b16644b4468d8db21f8c4a2899d13ae28ac97f868d13de4bf4a24468d93ae28ac192899d12ca2514157868d150e26f4678816d0b323e34208811b2879217e42f928c970b1c7c268854908ce1794281485f840a1b4c11986910fc6206c4eb912b170a217a7edc22b00893bbe0318065082936d620a8dbd05520eec997485f8bfa4a94502423396261b6410286d30f2e08cc4c8893f13a22964521928d0ff21c7414694470b161fbc74c8a131fb627a40cb831f045a0ad411c92dc846708cc1028b130da612343cb86911b6a1c74146944710be24f44c68a410fde284477791ffa04e47fa777c58b0b8a155431384e128363bba496cf951421217e38e828d288e1a4442f89cb0b161fbc74c89c51fb627044968bf5138d24b62c5896d129a24b438e87f90db21e5c8a5831b1d9a21bc48387171d72191c4c9808115963f3415b485f8e3a0a34a2387f90db212343cb86910fde217c4c28939141a3f6c4f19223286a51261168325056a25dc7b2838109d23bca7edc71d1e423d2c15486e315921eb411094491d69217e38e86d90f2e162c5978e992882217c7ed85c51dde189ca0dc76123b7141c3354fdb8ff21e5c7a591db165e3a544ef8ecd032e4b741164eef8b8a2b242ab862b0c4e08ac7ed485fa5fe50b42c58e99165e1fbc3fc86d9064a3bbc8a5943d077620741e683c9283619ac2e2885f2897141c31354498b6e0daaa23c71d09a215242f58502a3b7210c8ed54438a92140aa0dcf4b13ba276c1559269a65e2e949344f4b9e42205242fc58b10e6217c19285c5159218ac678822b081600747a5818d03d936d610293a5283608cca208db52886081458986d30d224a5c3f18a2b0b16051c74c944706060c4c18f8a0513de50c402181a91775511e4b286d9091a1e5ca2383931206010c38f84d10a92140c2e281a90aae01dc16d832b140a319e58f8c66a88f25144f792fd1bb63b3496e4903920650c41dd8ae1140951163de84b8a88708cc1028b130da61a440a394411b6a4bfca168b2f064a101436c848d0f2e1f8c77789ef0b16452c74c943d079a2074346866b0e3e13442a485030b8a189c2838aaca8833ab4a1fc58b130950f63f78823283a1d8478e4903874a0aa44818aa4a8771f8c4ce54399b7a0aa4997c36712070d94080942e8467081458986d30bfa08cc481942526b1240e2fe8903284a44f63f789c4920744f4192831306522fd4481513da27a4cbca1acbf5143d4cbe2fe94350e3a17f43f78ae1141a27e4155941f04420e845d2836b07e20544997543587760f0c1e48a0d13f20aac5d2941ea85305b42cc920d0c62138475c513d8e3a50a4033806300ca162c5fa863112fa171489e54298d224bfca16848d0c0a181c6a48b1d08ea50d2119d28d0466506e3f189d6846750a42fe820516261b4c119831306521f8c5028f7f13794c662a08630920717f44fa8f7f135908ce34892ff285a2cbc36c848d0f2e506c3f1899d149228ac30286070b164c644398031006a25240ca823310be07b40f2801d036206f44818ee3140a27bc03d87e1054e0cac2ab82fd0c3a50de05080c2924718f44915319a5fe50b459786050c0e506498c8d48a8371a4497f942d165e12343f1899d14921814a0d881b283a3dc4a0c52ff83761d8c336468d87764bfc1548dbd06ca0d9c11081a90d1a)) (q (ReplayFast.packedGroup 6 0x34d42be4711840a4e9410281b70d9e051c42f927e8d1b049c09482d48a831f446f442338fde26aa0dbc54117ea08cc2a081b70bce2e141b787110f6e0a3434689f127023eb2346c541036e179c5c287110f6e0a342b6868d1e9613349a147118bce35f20dbc233145a06dc3668a3d117e17f41028a6112ce251c4d08a4b255a11446468c17229625ac11b8c2b0e2241644f84711840a08cc53081b70d9a28f452588bf0a82305c3cb87f90bfa25ac6468237128e268451692ad229621bc48387170db21a3496741b78a822fd411982050a821b4c5308147036e1c162f38e56836f08cc2a081b725d21ebc2a082050466298493a8aac836f08cc51682050a821b4c4ec83250d22292c5308a69028e12343fc894713421e5c34689f1250e065c1168c0309d20aac0db86d90e0a4b741dd941c836f27643488325208606da382d44724d11a362a088bf073e3c7456485b30b6a1a3439a945a8a8308141198a610d2229d42a086cd028e393c5308a6914ea28f46bd8a4b0e2229d22a0c23314ea393c102823313b229d42a0870519962982388d43d25091c1645f82050466298453486911496175c0a387e514de1c144f8831f25111c163828101191d1c161548393085a2dfc1f092d28a830814369848d0466276453a88bf0bfa2984534894713421e5c3488a2d064a051c38287110a8226fc54390e113e115062cc8cf102da176c2ee85410c5d1c462fe89471342292c95687110bae452c3138541957e23bc2a0850b23b5315e4218813087605dc5cc4c0393b229a44b389a118ad22fe45f8bf5180550961cc92ce917f08cc53a88bf1c9d503e2aa8a4a917f08cc53a88bf28b14c6619089be917f08cc53a88bf14963a2ca2e9284917f171411988bf13e229d41028a6125120c7c4ec86cd1b0228f2944ca610b1627c46488a3d0d9a276411681970ffa0ad245fc23314ea081453088bf199729a434881470fca50f453748bf846629d4a2c82331496300c1c98a75040a29842e28c2d0b161f945379289140e332c181831313b21b3451e88bf1919332e119820514c2332c3668d7b1479332e601820504661a44369848d19954a26a1885012291332e53489d90b8a162c1c989671342155c03b81a905b60cac62bca07163e394a601c233040a2984a248c0318ae49d41b7931913e24e0466582b713b201dc0a3856d0d221b3451e87f9128e26843cb8a4b259e1b6494485d528994c666019449046608145308c5724ea1ebe3d792cea4eb17142f385eb1e424a2262bd44918062bfe1d183a115fd300ea248c03155a2e16a078810955b08cc50d8a2d040a298453486910b8a179c5648a4b0456162c9448c5718be49d4348858b12ce251c4d08797091a1b344ec832524b22e1498c816b06ea18c45568410a63330ac55f887311de059498c52899496286c51689f106e2513a62bca4b0b1608ac2e28a1b0ff228b45308a6918ae49d66488a3c98af1a44525858b0b8a29844b3894713421e5c24686cd13b20c9448d8a0718ae114ca1492890ab626fc0c480772605315e2e28c57229605ac1ba8631082214241df8aad87822ab262bc2a710de241c38b86470312315a601d449046628b45348205284a1a3478e938124ea300ca07c7b7102949d64f8869114c229bc3c68967128e26845258c5f0b1606dc2ec8c2b20861b3451e8451191a41660c8855901022ae2821c9f114c227649438197208506de2c58a6f0d22298462f89f10f1a259c4a389a10f2e06da78ecbab0f6e3cda346c23314de28b41028a6114d2259c4a389a10f2e1a442e285e70bd62b242f68a4b0456162c62f868d13e24e040dbcacb192228f436689d9032e49645c2940f185623740db8ab88d1b08cc525858b0ff20aa4346836b047a2bc495e468d846629a41028a610692292c115858b0d22317c1579059055203cc34692750da51a3615786910b1608ac1a48967128e26843cb848d0d9a27641929259170a1a340b5811d082201dc1dd93c68d1b30ac55f8f1d10e623bc0a1868c970b1d743358511170941664a389a120b20e42a24c23314ea5124a2b8e4ea8bb1c848a45457a8ae29d4a2cc7e51bda29baa2bca750fca29bc09888692291513e4f893811b020ad451e81970d9a2762a24c205046651246f682332505512653a8a2d14c21a4494187e91436171453a8967128e26843cb91490dea1c844348f65025e292c2c591530c8e27c40c482a905b13c5e0ac8f16a71f09ac1b352c7843a0d9292ac5e7180635f64068b991afa048c92a52658e6a0eac40951ff9a121612703c18905790d5e19b819f041108ce10283571c0e08cc8ff92b9259e1b3434892650bce2d6479b87b7051a2eac40a836f0fd6289c4f5831b1f5949963cb85fd0f7a1fe43f58b2f132a29149638c8d182e08dc93251ff86ae081495c835723fe4b3a932c96b0e2e324448385d910dd47fe703820504661b341ab926523fe16f42dd8d9f020210fc3db85650ada2eac27151ff8d9a1e5c34887bd0fd647fa97dc4511ff147fe59787f9132a29146468c17046e47fc2ec85d51de549962e285e7257247fe3de87eb1b0229123dec7eb146d1ebe38e828d1e96345c3de933886af51247038233040a515c1ab935f0e3a0a3497d91ff0082010c99c87af24c94bee56485b30b6a516a1abc6cd28b21c74146835716b22054406856d06de) (ReplayFast.packedGroup 6 0x27c49c0814725121bd45558c85155e3ae408685ed14360dc497c807725ba15b452552dd8102264a944cd1f13e229844a389a1091a076c94489bf0b3244bc52585e710194a269448a4b0bce4b4a944ca610b16203468f89f112ce26842e284b11596286c78d8c3b13261552612c5e7102220341cf8f2109fe13d49a1856c81bf081406f8c25257149d6118822f2219377e2fe8dec984b037c10281b70d9e1c4452c8a5d0ea23094944927515561cac39492dd10461fbc1dd8a110202377c9ed52dd8bfa507c9af5275840a06dc367871101be4a243f792771421309642487ef14223214258927682f71c4410281b70d9e1b44612817aa3bf130c2e04c85955617b4432cac71021091632389930c89037e43293f30e2221940db92dd0d22081436780df048a4e644f489b714ca1bd490b8c85148643e60a38e56990b1cac555832114ca24fc4af8991010e43cc3f78a13158e040440890f9109217f48ef89ff234641e46038cd1046a3d1a432c691040a06dc36886cf091a037c12292dd0dea076c9ce8c851af649d42a894190fd600cc4dc8eb9064205a404185990192115400f886511b549d6a0c92750bb2384a9cec691040a06dc36886cf091a1c4406f92dd0dea076c555810d273a4e94a0cc751165e191c75c8fdf0f423efc47f81990a6e00dc4728474a74b06dc10286cf0da2076c38880df048a4b7437a8aab021a4e743489399028e3ae472b86f51376191c0cc832112c6250c4cc8aab021a1fe4523935b08a6264c1a48ac710de401440888c5109210141c7539d8d2227b47a98971125e191c3d18f0b1bea08bc8fd91a8a73317142f38ac90e5649d296ec711036e37c496e935da4ee4b3a96ecdf1048a037c38885c50bce49d664292751982384a93ac7eb1371438688d85bca1132f5c2a6851f0dd537c61468205036e217c3674dbf8b1626c2634c599134d2b5e4ee8321135512c62f59027101d091610281b70da21b3c388824509624fcc2d0833d004249d43948aab0bda05dc07880ef02422da484444b1840a06dc3688245067a1b3c010869125ba12c437a8df0896312c496e8205036e1b443678711048a00842d08ad7284a205256bc751080a076c34885c50bce17ac564822b1c26162c7ef942d1bea31a4297854d0f4e189c282825315ad12c696e8205036e1b443678711048a0cf401080df0d22438425884af1bea06c46df86f526ba2cf42f59338a6bb37d40d8935d102936fe3a88dbf0c8d4d7619e8ac90e560a641048de5156d4386388824521c20e6459e83ad0bd613449cc50e1a5ba08140db86d10d9e00849ae86f521c142262a685c10b7a10fc844535da6ba2054388535da5ba08140db86d10d9e1c44122833d0042037c2f58ac90e560a646fa8c6903622f5c2a682090a3e379437752dd840a06dc36886cf0e22091406f8d7b067a4b741cc8b3d000a17ac268828d0a0612c440693430856383a96ec5a125ba0cf4010869126ba1ca4555817701e204840a3866b08e212e45b4854ca6bb1a4414688150bd62b2414c866d0cd606c42388209097237945eb854d0a3e1bba96ec5a113da0cf40109289102a2aac0bb80ef014232d440e8cdf14054a26564872b24eb0a3442f4245848a4fcc0db82050da21b3c1228d7b00424a2437a9274a51306dc4249289040a1b4436782450e2200846bd87ef101a17ac93a90270dee2852969c5a30ac94a2612293f3040a06dc36886cf048a35ec3888849101e1bd496952758b424382122c71124ea4a2412286f5158e4d6410281b70d9e1b44969c02121c212c49694245836e2124122880d0e214b4e01085a118d14a2693a82450e2206dc424880d158e4d6a93ac2450e2206dc934c849102143863a886910f4214bc634c6910ea2051c6344fb595562052122c0df0e2208140db86cf0da21a442f38ac9045649a493a83a1048a4d6c7da8303066a2d3c9ae90e09f6b00847da8208a50f289418d89e89f6b4d6c7da9358a4eb06dc38888490bda36c2870cfdf0fde254c5098a09141a27cc33683c9195e351c0e290e0a4d306dc3888849159217b41248db0a1c32e7ca0c417b9092347a06fc711040a06dc36786d10d2205ec1d4833721c2037c62a8c39902a30e45dd92ce81bf0ea419b802124d220546d08c3920224dfc16d939917ae10fc27a84430e7e12e414c835701be07641378430a4d30cdc1d485eb1592067c14c83572536076413782690866201412750e18e2205ec1d48205036e1b4419b86cf0d223094821cc55102a1bd4323818907520b6c1d488150e522aac395904320b313649a150438202377c5f24c55866e0ea42f38ac90bda067c62a4c25866e0ea40109043102a2aac04881771849410e68f83a90bd62b24402819f05320d5c9c2929b03b105ee3888205036e1b3c424817b0bce167472b856910220e7c9ce417b8e2206dc4248d1f02f64b3c3f5839f055226e452288110b3217142f58ac90aae01dc72d417b8e2206dc4248d1f040a1b3c368833b004216840bd85eb1592067c7a092ce82f7347c6cf880d1022183c6d0839f1e4205ec580934301e13c762a684b89a3f347c68b4d7d833e01126bdc7eb14d51c463888205036e2984367814710be4ada665c9211ec9323e38385d70b1637f42ab82b31005300e46a8454970b007c92d45e18bc22342556c45d247d22fe58e84748f5f)))) (q (q (q (ReplayFast.packedGroup 6 0x48c10486571029516ea2688510c9a2b2439c945aa91720545b086572915523e2b6889f16c22db65b68814a7374e543f9939aa91b29945148a0312362752a45c12105b152260b689b8a553068c9714dd782f6513442880df0fb2375ca4485bd0b764aa47be948b1a1240340918637102a1f54221865726560ab406d82daa913037c6eb87d90bda522436a93e11a12170c6bb948ba8f2339aa44cd4f100a2b24326945b834250f2870c5e71be12146a2680df21c2214441f945aa8fb2dcc41a485190a205ec71290e128ce1b3c6bb80de90a305ec71290e128ce5134428947d0b792146870817b0da21b3c712944d10a2037aa43c3af28dd21462f385c50fb60b740ed869128b64f8405894710142512442885870fe64f3aa42ca47145227b47f989baa90711ec6bc5481944e0c44500539da23a26ea870c17b1c4a1b3ca2680df273a4382a3fc553056d51ee3f98a00a1c316f43ec93e11bae3424870947aa8fb446c082947b9b422052972c05925c94e760bd86cf01be4e7402b94791aef1f649f08d77289151e63ed83fb10754e7606f9479007a375e3ec939d1bad51e6a2685ed28ab016426981050b854526a2a8f4d08292146508893312a6284c50b8a0d142a27743a4858b0dee249c9cc819124c22b2c4284e25a89a05ec8a486d10c6a1c8c32686631c4a247455b5149a89a4524326872328c6465aa06d40d0ac951de29b85110c4d51d6a2c866aa8e727e44ed8cc113513aa641f8ea8a867139ca19547195922024a37c19f26fd51b631b8663020a00fc0d3546b99262822a34c5290a4a1122a33c05900ae1e3a6bac5291ae95136a2692a2a7fb37b461693fca89b513432693fd0e4e3c4ca32c23d156d4ff626c8ded27fa465aa31c1a11e25518623f932aa72b4e545098a170e922852328c7d30ca20b4a490c4d71241517e78a9424a8bb1f6c8a0883aa8b71f6441a8273273a2c1c6ba803c81df052c0aa80eea8b311c4491530d866e4c32a2bc11720d92b7e2688adea89f1e3c41d544da2924a8aa24c47b2655452606f817b22921b3aa23c29908614d461f6932787de00f28a4c7d9252a217a64dc0211935430e3ec82068f634d4453341d78ef60fb441b417b82f6037c3d890c30c1a075a861c72d264d075e0bd87b12292037c86187b703ad452638d9148a64f20f499341d78c6e075a865c635219550f631b86629dfb0c9461d8efd1e3e062c79654318b7a15b40a892a8a84b18d495886ed222a198a665c4d7199508fe41e876d0e3a08fc418541d90d2432a85bc7d91bad319e3ed90b692931d1c667417b81be05ec42090c282f7037c86180df0c1a05ea369c703129105ee06f87ad0f6205ec3488bfb0da61234366941d01be1b3424687ad17f620f434887e512ca26745338a2b140a319c4eb541d94c626544b08a2713a62804633c31118cd4ef623f8d78a74f289c1c193b68da71b4c06f87b10f5a2ba43ec8dd707ee146a85ed3a714d92fee3ed90bc8da7037c41e817b0b8a1b4c63a93bd17f61f945248c9114751b4e3db828d0f5a037c41e87b102f61b4a5fdc7e514bd1b4e2f28e8b0da6037c57487d91bae42f41dd83f717f648fc0cf92bd0abe35aa5fdc03d0a0a08ac3488a7917f61f9406f87d9140a0b94050921297f7296c5318a6d13d626544b08941144e28dc50091e922d645340e28bfa87ff2be43ed83fe8f63037c3d890c2a8331dec01e43ff80b2016c3bc83ff106d4ef652d8a451b0228da9d2c3fb1065430e30687d903361f24861877b007a4e76306931982aa05447be85c28f6305ec3d880dea60329644e78a23123627f27bec7d91ef94be619e8438a1f304042f48b78971f1f6c5c750c99f0637c62de92a90ad92ad6a118e8b1a4908fe11f8ab49a4b18f426c90c898734c046f64acfa08e00f255acac918fd08fe01f876d0f9e362c11f8c7c913f00fc9de48798c7a387a388c7d105a905ee06f876d02f61edc0cd42058fa2024495f41b7844a1bca0cdc60d1a9d05ee06f876d1a49051ea11804481bf06dc06f8a73040a298453487110da2076c3678691028e10140bd8a6f0336292c2f38879113e368455a8c4f08962b3a55ac5a30aca112c95d489f81be21e44f887110d2208140db86d103b629a40a3840502f6066c52585e70d9e0a3440a85650ada0dbc2d1807726324be243cc71101be1a4410281b70da2076c5348147080a05ec0cd8a4b0bce29841d483371871066e5398a6f0e92298437b8967128e26842c5892727321e8c55d822f050e060445a88b71572227c77f8acb033505ee0a3840501be08145308a69036e29cc4b3894713421c443fc86cf091a1b440ed86910b4e1b640bd89f11be21bd4555810d0bda21e487c8a4a90f3191c0c881991d7209142298abf006e229c45b88df10f24e6414387a30f521d4c7dd80f7212a029c23a8ab4a7331d5433682530f454a2615c90438c861562602c1c10cd90dee3aa879906f62a5a0bdc14701be08145308711036e1b4434883a9066e05ec821414781be08145308a69036e29cc38886cf091a1b440ed8691145a21240a38a6f0dee1d2460289f12702313c3d0844b0a5e341423892890e0a292a944c947134212340ed858b225e26fc01085a1097130165398a6f0e92298437b82af124e1e8c3d08d0515760a0c29b81811809051e5168a6114d229cc4b389a11a3e) (ReplayFast.packedGroup 6 0x556634f8c92aaaf117c769555583b245eaaa9c7d10f9e088c5625551849606b2823c71b0c6a411aaa7c21d277d553631a82211e2a1bc2aa5c02504255526aa2865d2a8f13d402255458cc2092c32e5543a99a281aaa0c3e5106954fe02c8ae929aa519aa9ec041007e1d12a9dc2710de554e64a08961132a2b02a9bc93d12ba2634560553593de28144de8309861233424cdca5f14e2266c51d553380b2015c081833f044e13cc9ed5531852a072c108538fa71e0daaa97c5ed173116262c48a2f0b1a26ba2c4c5890b2e26c2a96c4bf097a13dc2a6552b913a0672a94ca0b213e2712352c6a514ca274435b8a34aa4f1bdca518da313914fee9fd8584aa4b24fc4c88a25136e27a4897c58d225d548e22084bcaa4329ac51b948f13712ebe15583f1175d0c36182830d1381547e50089fd13fe280ca5189f6a94b28a4a528a22aa3b522c4f6551b860a0b92a8cca6914c229cc51e94a314dd545ea7f95158fd64ee2a89c5210b8554462f68ac916c238aaa87c57b0afe110ca86d00d0b85542e2bd84430b7554261338210aa0f13fc2374c85990a12c2a82c4630cb92f065e09420aa07135c2e05501820217eaa7fc75b104553f6516816d137d53ee56f8044a9f315243e654f78e5e36e2a7acdbd008a04042a754f3a53e2692a78c2a91b7a3d0416a81a501220112a77cbab16c2040480f54ed8cc60a3432f509d8d3a4272a75d4d5007953a61bf8fbaa9cf096411354e5878a09f420a54e38a7e45143d354e18c263bde1fc88349c4b3bdc71290269e131c3478454df8bb253760b4862aa9b3536431754db82ca18baa6cc82308161e9aa0ad415157d48a60b59228a9af09f43d144b189622032a6ac0570c264cdaa69c785044618f426c86f2a9a3184486284d70f062a9c2e18c2d22920d8437754cf985a4522a0ecd770569336626b8cd9283953363f18a04a997084c107826303b13e9e31a8fa6a43b0cd490e54c994c21c8c5374b7787da2ddaa51c7492945531e3a48a44a98b2b2c12244fb89f61532450c29903422c8a18bc46900890aee615886b1572228404082b705760c5c0ce4b9b8a922e6a5d6c0891759415674c902b20aa2afa815c70b20552c7e34c8b1e9257134c49551f38fba47ca114c2a70451523e2cb8c86a63f2144a47508780c6421a8cfc59b233d48ae0ac922a9b5f0e9c6d7524789124c7a8c8c33b248d446e3cb911a970f1f645c3439d873a4642875c77d0c7243ac33b87d91062185c01e826b0de600ec221868e9dc71a64771512f863244ba69dc16b1a753c8e7ef8f228e271c4c8c05033801a40ca495c3f9125550362f3940ca7331a4c9cc538387c24e0a2a7c2a90a9d421e0039086a8b71acc63552438fba490a915c0572455449e15491269cb7010c72d4daf807e36ba80fc2a9203d2146428945a87ff20f41ff5407a80e3a4a9e3c043278d4c7e31d931ea34b1a048d252658d4e37f229dc6a90a7535c63068d7080a31f5c0284ef183a23bc21abc29906ad446e333911aa2771f6489d52138fb2484a846c7d7211948263ed9208a1b71f6486d4bfd8fb62ff23a0c5010e8139de3f08e769a171f5c6854b218fba2c827bbc31f1eed46461539190a22310948884e638692398a287c84324c9075e42081d689bf137c28752d586564b52545c7df1515343e02d8d0ea987137c26354c18ac646228b3c7d722cd25be319896e9f1f09347c754bf957e30ac54b8c0515712c8e19e8b22a97b3efc22b54bb8f4e187c20a54b9845e08dc426861f0f5152de0318065082d52d631b86609d631c8c75854b382ca18aa602c755180952c63aa90b10cd952be3a98a968ec70f2c3b188228ebf1d7ca56c1c50cd952ae38a8c1ca1971c6c86553978fb620ec17d877b0ef24e5aa4dc6350e461974a4d865ea95329645328a63294628d2586c807161a3c82a53c4f50e7d52965138a1d29471bdc4cd54a18f9a33242a546a5a9421a9434e89d4a94328e434f89c8a93f1d1c3d3549d8eaa260aa4dc43f29334d8c88a86f0a92f4b9441d54958c6e1972a49c9ad077a26a2a48c12101355236a468a16a917279c37b89eaa8db279c4e08da313bd51ae2f58ac91e42092c407545b9dee38947905339a6723d2aa26c09b1b654e6e9ad8a72a6f309bc0ec535594e21d4453a52dd80b24d528a4c5010e89446e3ad874914dd3df62288a3c9adf15fc2bd84431add3d1e2f38d9e9baf1f646a78dd71069389639b85eb1019375e6ba8b729adf16ec6b785c29aef022496e4851959220140d286628c9b513406f817b1c4a21449898dd728ce3df46bb85bd0c9a446ca4582a7273519360bd8e251bae519c06f8d77289a21442de8f7d0c9a1d1c989869128da1bd48a48f4726f2324c9f0c7f3144d452650b946b138943869e78ff38fe64caa6bbc0df289a05ec71288510c9a375ca3390e126263df436a8ac904561ce46bb4f7193d630ec5134f478fe6274a6bbd4670e8e193434887d91aea4f84a248d770f1e028405885870c6e4f5412886631d2a06245a794851fbe4cac7f9945b1876406c8a489e9129e278c4d3853707823dc47a3545b943e277c66889aca2930a148a44ff3939627044e38ff313494cae50689dd14123fcc4d54f7da89a05ec71288510c9a375ca3390e128b616ec292878f1566099c36580df0b76110c2de8f7d265634242d280db01b2)) (q (ReplayFast.packedGroup 6 0x1f642f38e8b0c1a0cfc9379103088248fca87855f257a0b540cf8344872b1f642718e8b0456179c2e2860d067e0ee41ca8d6f0b0e167c7388a67128a26744b28a3b14da27bc50c89bd064230fc2038a71108220d43e49350880f1a8429f874919fe3e5c84e8d05157618c455f825308e604f454b43958772138c2f385e51d1617a42e2860d067e0f941ca9431216e54fc3a384070e8e51b431b846528d2551401e86910daa06847c886f51fd1101e5338a3b14da29c42ca86a10a7e31e452f909d0f4218c413b86f502ba18dc23291e308610ee627185e72546138c2f38e8b0b8a183419f926f02f6440c1dc9307080e1f949f14407867e05ec3ec860d2746146c3f28a3714b627ac5138a01274e43f460e829b0dea190c2488189080d12463a390b70f8e0eec297914d0cd21262203c66b0cda11c40d8950a877318342718e8b067e179c93791030b8a299c51d8a6d145627bc350831b140a1ed4248818914be0b040d083b913ae101c81a510387ea440a248ca2b13de0c6c51d833f14ce1a844b2899d128a08ac40c85a7140a1ed40c482c10c92191c1c0844f157e30ac47c86db0cd611cc2489019028218223daca05067e299c51d86a113de28ac0bd87d90f6a0eec1dc914d19be0a6c0d880a123f24dda3daca05067e299c3ec90b7106a1d1c3da866b0cda333c23881b113ae542e2c2857b26ee036c105526f8fb2212c6b6953f106a0fd45b98b0724de14942c2859f2a1951f614d819f042551b653b8e471fd150c61f2817b10820a7441b88350ef21f442a593c10f994c1e31b95c0a2070aac5fd82590ef61de4881507b8c6e55126f8cc3d0601146e34a86a11465138e271860d0b76110c2de87d90b0a053c28d4bc98d362f22271c60d0b76110c2de805b00ae138c1f68df10fb2542c2c2859f216e20d48068ab304da4a8c6c9c2ab1b2601ba7f4c7e5280937c641f8f4689c718342dd84430b7a138c3bd87d92a1616142cf90b707f64032271c05b0c1a0cfc271884b0fb251f46a744e38c1a16ec21f80570b7a41d494b8df102420fdcaa7918d09c53cd604a82da9d3711043ea4e3f8536084c12587c69c130cec7044ccb8d4219c25e4c6b3146924b64068811184a36847f444cd9e6a20421aaca5914ba2aec52d433f8c1a0cfc5e88c390efa18e4306958519962ba401e433f8c1a1f5c4968633067e1dcc35d90b7179251b4ab6433f925a38fc3c38789067e1f5c30693070b7655ac2de433f8fae18cc3ea860d055212242c28465067e133401e80af2b523a6c35f95af0bce0d5271fc7d7125a18cc30695b5286217a42f3907b0d7e38faa18d0b70c1a16f4add81510a3524b6a189255254650c43b9860d0fae56144968ae9007a122c2bd95818b3e35a2a18d431260e1f5c30685bd286216ecab5c43f1be2053c2448b4aa86350c430687d72b0a24b4ac095b50f0e18ecab58e8b0bca179cab394e107f2040c425904b27b6122411d85850d1602840a481b108620c0c1738a050fca2802ab5c7d72ad556d630695850fae2ba46b6803d0bce327aa18d4310bce4a8ca1885e70c1a56d472385e50d221f5c6b687470f0e00f4a7083f90206212c2e193db0986085436e9404a86318343eb85bb0b7a10fcad794310cf64e2c86454318c1a50c2ad7c60d2b5d571e61c8bd0ab8b1df43eb883117a218e474585e7124256d4993884aab873a2cae0c4652a8956fe3598a32a8db1f5ca36551394e21a9c52f523d853210c40f8824e9f833f0493e507bab6a1f5c41d914120f6074c01e81052a2648f2adec655051956ee2dd8057087e37c283dc7d702a20ff42e1863b088641eaadcd255254556de6398a3aab6b1f5c3c48d0b10620fb442554318fae50c441d5255907a4952ad9ccff14754e9e9d38ca0ab634edc3f28a0514be27bc97e910caacf18ecab3803c86ab1f541548465007a53841fc810310960d549ed82410cc556beac285bd193e440aad6c395051e10c2ad5c9ed18d62782ac0d585087e560419f53a78fca4e9aac0c7d70c765602496d58517f60fd41558787125a00f2ad4c6330cba55143a093bea6af16f42dd810319cd358e0ba8d62a587297c9619356ab4f073491d55a59d7a274aad1ccff146d524ea4989aaab4311742b285e50a9a11f425b559f839a1a22acec2a9257a0e6c11e836aab3705b44da546d907605442e184431c953f0635894050f421e8ca3692c120d63f02accc16d1355565e31e86110f06332aacac6351a21564e1568accaa1300f45599508ab234d0c2b4558f887e1104379516d8f0245b2ab4d55d2ad1563626c8c34ab171e04379558985c6280aac3c5c30b760494a2a41fb82060fe4309805729ce0aa42de81fb185a3702a90d521144d56161fb8d0aab0713e42a655818f0e121c342446f89fa11baabfc23b044d55f6293852b0d095586ab08a44a9cf539c1b6557b949629cc5378a61186628f2abcc26904da1a1aabbc9ed148e29744dd831d13a955d611087210dd955ce51c874b146d3c9e7938a60aae31a0c3e341fb83f616f2ab7c6f713a93b3e5168ecf13b155b6aaf803b160e1a1aab5c5bb0b7a040cab4c4432abd5586535956114b5559e2438a9caacb016c02c8ce70b75558e345868504e21e42ab0cc1f146d557e3458ab30d09557629285210d09556e2de810116c2197440a8469204d0d7e2e1835f19f1) (ReplayFast.packedGroup 6 0x832148c0c712d1096688784368337066c22e8b730336096454384b31d16183403591f905221f6c62e8f830ef61de401e83fd106a1ecc22284b70976157c011819f25c53e0e3ed947910760ff401e85e928a90a460cd8259150e0a425b9c19b04b22a1c2598e8b0c1a2dcc03544b38c1a3e0c72b819a84b3066c22e825885231834259425980d656e4306806b052209647458b73a20612ca148c2910c1a066c03591f90b464d5c2f28b7302060fe47c885c31eda20d422187b3096d2dce306819b05222dca7c8c10307f23db441d429180d6495414892a28967066c3ec859d2a1d0d662d19000852301ac12c8e8b052217a430681d70ef6066c8fc92552b0a0fdc5fd821d107609d43e787d103625514554836f1f1e0d643e38f910682487c25982132b613e462d1856b00ee3e4401084bd258611c483d42598c1a0962936c021041947e6360817aa1370cd40109530a0f736346b34f91a76e4b0c3f292fd24dd38ee4b88fdd12d9359e6b38a629ad70a549e14cc58d5e27523daca5d136a273c960891f144501ae0cd845d00d51ec67c78e3a8c23015cac6406b80d618443da95c51d1633143268d6b0f6a01ac3088cc52b8a179c7c8874728b229dc3d84f918f6a01ac681d28d1d1533160358611198a340a3d8c66b0f61340eacb94ea998b01ac02b94d32b1921e61a0820a8f6b18446f6806a84b309640cd46118c2201ac955878510f11846308856d268613640354613a6c233144d346118c2618443da806a953f36b4218406b953e18340358d0325452a7e54f87050335340e2f38f8299db06841054ce78d7a18ccaa24a9f80d64a8a20dd46702a220ea1cdc33d083509669698ee480d701ac1548a9f1d160e6c55482590c1a066c5b9d0c300792aa61fb92c6953f183403582a90b7616f408193bf0736339c253d54f21350e56154839480d72aa48f18aa9153e066c554846b094e15ac03b860d1a0641ec03586f5265233b41858aeb8c6e2baa035c60d1552066c2358d0320f63a2c2e2806b0fa2096499a880306de0d9410e803c80d71834554819b08d6340c2f3907b1f2217947458d6d0e8e1e3c5b98637043a20d4aa2884b0d224f6c2db806b08e21f943358a62894f2aa42538a9f833611ac31b8a9e894f066c2d1860d155211ac68185e71f22179474585e923f21f3caa284a7266a3db42db806aa3f335b4a33878f16e618dc0bc88352a8a212c36583432b5941ee7c885e71d16066c2358a6d14e2299c3a4907b13ae263c50291e38fb60aac67c507b8d9641ea7c8c19b08d61af4ad44d038b7a04049d8425987f2040c12c4aa9a3c6179c723873b0c1a2aa4225855d051a340c53b926c9a07066c3eb8d6d0f0e5682554caa90336167490f4c9b8d4e296a554d1e30bce18340cd85a30ad6340c7c88c9b28ba2aa43c74c9b8336478c2f385a323f2326a554c5290a3e2aa28fcd1e30bce391c74585c50336328487e87e514d6296c5139265045a06244e9802105320cf48fa4c9b94ee29c45338a6d0e92391c64d852f0f413e4630691e31a06066c8f185c50bd217942f385a314ee016c2a68e470e76326c65090fd0fca29ac52d8a2724ca06247c84c9b9c8e4ebc5338c9b2765340e0cd85a30bce179474587d71ada1e1c2a691f907f2040ca7085c31096110c68193db209605d4070823b086149be4f7910d140947e6ac2803ca3c718342de810103363e0c9d844198c6610628a1c749187940d60b18fba9e2719ac533450d8a1a530a6b3c7e514cd309e31d8cd495eb139c2708626955312dc25c80210da11f2636880230975152e5388a6715ea297a1cac63b08310cfe23384f5281a17020cdc39503361db419f817b0c1a309c02c8aa910761f3c6f685e91d161794434854b0f921bb2554c39503362aa43068c38984f0e54306819b15523fa40cd8aa9072a18346f685e91d1621a401e83950eda183461c883b0f9e4d4a554c3950c1a1db47b295972aea1f3c99a883a92930694789419b8c1a0e5419f819b1552359c32694532286101c4a491e3206a1d1c93c8407184d40d685b8d4f07de212a4a4c3950c1a0cfc3ec94531ade167c0128587137a28ec538853f23c601646f690350b8a3a2c50281d90c6205b4515935106ae42dc4a489d6a3c70e543068fe90079450e1ca860d067e514c3d85035872a39c63ed91429ad718d4aa24aa9833618341ca833f1ace19346b587d91ade167c55487470f0600f43d88407206a49e41ca8747067e18343268c278fd2285c29f87a10dea39c46135035880e04d44f78945133a259451d8a71143226f429f8321187e1e8437a8c4d14be39c631a8e5588ca1972626c53f26ea42749308f0b0cd6094c615847310e52aa619f8d670fb218346b7859f004a161c7388d6b0c9a066c1ca945d216e353c3d883ef0846107c203803d1552135c2f4855d1ae2517c23881d9042239543f48c4c9fd3135cac34e719ace35ac306839510961f6461c88349ad71834a2983949acf066c30683952612565c01e419b8c1a0e543c2819b216e0fb4a29884a983b20fc75547c984761f1a3dad4d30079138e19782fa8923067c10644078d361a8451c439589c6179c1ca92a2877311c424a93fa872b0e543ec84e30bca3a2c306833f055236f46b383b907ca50c49d590b7278e54fc3c7855f25e235aa1dcc395055230dc27185e51b7a))) (q (q (ReplayFast.packedGroup 6 0x2b24673822b21a251ec63093e0a1a320e44a98a15142e28244d58a1102da1a9c58990d09a6b035485b860d0fb2433c3c78835107e07ec01e806b141a27e450f936706221f642448d351695402ea0f872b284507ee3ec80d50c1a01ac88490b7106a402c9d9878f108207ea9d9c60d01aa442403593b3007a040c9db85bca0171f6406a860d007a040c2e18443169602cc30680d5216e1f64867878f007a040c41a85bd100a18ec2e1843f201620241b4823d0cc60854221857b0b0e2d2c05780a1098601ac5b8874727624f5c9e794850dba1bdca458a23242226d29ebc60d0fb2035485b90cf0f1e18ec41a93b100d627e401e8a1f148e0c440818b710b8616f4221900b087e20244028b4b0af60da405080af047a0b9c2d2866303622c849eb541da83a1552848c83b212220d2a06c75529594dce4209372906f1e0c26b8c39106d4fee0de81eaa66f187c3d34adf8c7a2b7a553c7db07ea4cda413c8270f062a9c4185337a18a4cda413c7d1190a507c4138ba4954f135c553941f100a088437753ed96d629c29e1ca770cda359a9dfca03061627b2647c6a7191d4ede6169532a7671f5c41d88350ee6212a0fdc1fb00794ec641f83e5073220d440787d127822b245d44c7ba0be31ea9d2d471193d4e8e11e8226a6f7068c19d82d2a65307141e282e2a64f0a0c37e87a2a60f103431852a1906a2e34993523b9f761e9a056c2a701593ade3a78eb689c7073c91d40ad815a138a868c6f718f243443d1526b93c249ac22889e6a4f31acc35a89c8a4df3f943235001a10e12827fac451191a15640c4807721413fce2268ac09ee301acab2846f2acd33167b88cc514b93dc635a8ff49cdf129c52e86ad1471364e52293ed18f22902308c83f106905ee2c58a0c81ab03540bd860d0c21338e3198ce282f703540bd92a2933739bc50c417b8c1a03540bd8611133530564f08c1f13cd2ac65068a11183e282a0bdcc1102f5266e06a937b00ae183406a8ab1186a10fc5eb8aff1336375c41f864d182a2854531869b1b2652d431b93d503123dc26c9ca6328f21d1c1fd87d900d619ac2388b2d0af6028405893cf0b4a45cc3e44c1580ae183406a8ab107f651e461a843f17ae1d1c57f899b1bae20fc32687d900d6400434d866b08e22cb42bd80a10162169425d802322e63fca558c0d526f60354306899b1bae20fc02b8ab1142a289ca408a01077a0b94050930716592ac606a899b15621a6c8004ab18c1a375c41f8c150fe6284c5048ab113e530563ec83bb10761fcc3a3864d0fb2015c02d8a1313e634144c78471138a2cb42bd80b501b2036ca844ab186222ac257fc06b0b0e512463a4ab19a0a0b942388c1493371f6406a80570c1a342c3c4826f2651129e35395be81ab0fdc06a877b216d035625383f700ae016c30687d9216e20d4559826d1096364ca6984a72556129c30683f700d6534c55887d9106a212c85b826700b6015c55987472b0a1a6c57f858b1fbe266c31b80d514da4eec5008ca1217b1a6c03590bd0c1a0c2c56589410fb201ac335866d08e22cb46bc80a124f20b942888d3b828637fa06ac69b0fb21f9468292a108e23734596857b016a036419e80d5041210c40c4836f24dd266e34d8e470cd611c46bc946d13352bfe4fc81f5131e272a558c60d094e5614a698d66894f183425382ab15fd129e69d8ab10c1a4e94ac2817b094e0fdc02b858b0fb242dc1368267274618dca41900b00860e8439c9029049e17140d086d51a6e3b4a9d1c3f7216e1d1c02d860d29a61f64ac2805714ee19ac2388b2d0af635e405a951f294a1b3c06c80db199e54244e9940b2a4e275269dcab10c1a4e94ac2817b094e0fdca69805700b628944f492870fb242dc3a38ab304da099c69d82ab060202840589211136d34ee5318a6504a2015c4ff8f191a7618dc9d19483146a14fc3d086f52016427c1d0824f03422742805cac9277d34ee532895f132224fc53b8a59124e313c3c68c791e16264c615853720163eea558c06b0c1a4e94ac2817b094e0fdca69825100ae016c49c8985148629144f18a1f148e29fc3ec90b706361d24559826d0cd619b42388b2d0af602842c38d3b05ba02c43e5806f13620d1c1b7902702da059c0ed90b309ba2ac420b4d3b8e9219ac238857b0b0e0c6c4ac89851272094402b89f91af2263c1728a2f078e11cc4398fb1116a34ea9d3c9110ecd367e58581a10089129e1fb883f073220d43e884a682f71dec0bd8d9ea74b0aa41cf84a6a7474e8c203869b0d464e944ea53a394ca1acc35a8a35274a27427d8cf9729c52bfe57f84a69b3f20f49d182650f8a54bc6cf4837906e20ec3e78fb0a4672f5c91944a7894e2aa456453a58d965444aad53a38ef620f441b53579dde451455f8373081d4d4e1b98abea65318ec983868e80730a1401c5307888630d2978c7e914094b4e3918eb12b7a198a961c5130f410ede18882e2825310cc21c904b074a093409483b6a55729ac3f28a70a4f329ac85e95a2a4ab1f6c9d2521f94164b846465103a946452c6828c791e161bdc29b87a308ea0a0c8f04ab185062ac283dc7f31411417682e8626a0031fcc5094f918d8a567a7c1ca391a07305c52e4b73a7da291a286c6dd0a1a191257ec407096728d43598a6483372b242da8afc80d701ac0cd876d1a0612ca3d9c695187a) (ReplayFast.packedGroup 6 0x10143c6906b13b21b141498f9116461d1c4df87a329be2af25dac199155d2cb65968b4b94d601ac3f58a72965b01ac41387c11cbe17f41af87c11696179c03592cd0fd6468c93b8a5b0dea485c5968bb50b3226e25dac5e700d649dc37a899512c2154433384050b4e2cb44dc9079152e352402788f3163a22f48b18a371d92568c31787a91f0e05a414380350bc52cb62cf8b2c96970c5418592cd0fd626e49d589ea965b388c94b47c18bfa01ac5378a610c1e182c01e82510f8124368cc89be8f831bdc03589a112ce251c2f38c4f155e112c72b9297147a161c2cf853f089e26fc3178c790f5205a40b1874d045e2b021afc35f00d64a0403588491c4a4b3a1afc35f00d620dc94087c114ee17f4a8b85fd00d629a45258947134229bc5168a61255a446c88147c180d621242f387c112190d7e03592b706be2a7257fc60b0fba120cab1435f86be01ac4248e2486bf01ac41b806b06be4a02553c7f314351f2695c8a6086bf1f241af8a9d80d64b3a496d2cd14dd12c60b28bb5188d0d7e03588490bfa12c437a892d10220e7c1af882799361a9c553435f909220441b78827153a29144b089951402520452d89eb06be443254eca9d154f1fac5304a9d94f22abc3f594411496259c1af89f0925b16d45648f8f0482491c1b4492b94963df453047c980d61f24967490d80d621242f3892c906f35ec5394827a5764d9494792bb26ca3c9c792874b079252048e586448f9301ac940806b1092179c3e0cc25099a204494b9075204e2c042e0859f1f151c863908e310f8918360d2865e8a8b1e14a3c45218d7e4072203c7db07ea20d21b0c9c7065226b21afcd77056d07ee3e794ec81b705d497c40d58ef64952068d1a521b501ae30681fb00d63fa403580d1254501ae03580d103f61f6406a860d01b62a9c1fa8bfb106a403c3bc85250a52147c42585bb0b862cb42bd85c5020202c42fd85a509fa0d7c5a9860d01aa2a9c0358dc906c232843f287c086c326f466089ee86bf2fec3a382ab0f924f0c0d88bfc81b703440fd87d90c1a0d8406d8783219635b206dc0d103f60d7c1f290b70ef24aac1b080db0fb207ec02c860d01a20d7c1f28d79216e1de4035900f0a4a16ec2e28dc90af6161c31b93bb1ace101c59680a10b8603cc93890950e8e14147ef85211b1e1f9485e4521928a281451d93ed19be34ec67f435f8c1a1f641b080d103f60d7c85b88350ef2212a1afc7d90c1a134c1af450d8c661aec342436181a207ec3ec806b0a1a2da486294d102020d844348ab68a1b18343ec80db01a207ec02c8d790a1a1d1c3bc8b4a8a1b18343ec80db03f6034485b8d6d1a9e01ac64f84d31256170c2a2950081b3146c33840d18c1a07ec06880d923c601642698be881b712140fd40d981a24c4c0fd860d01b235d497290b681b307ec3ec860d00b2520c30687d903f60344290857b0b0e2cb405080d50a1a4c4c57c806b1846036406d8637193e4eec54e85c514f2112cade95550aaa4dba326ca25146a427c4e845218fb214a4290835f216d14363ec848b0f0e4922068c1fb0c1a0344413883681a301ac0fd87d90c1a2be402c864d01a234fc2868dd7186a148428c843f165a15ec05080b10b0e16943e493a521c1143630680d11a7e19340fd87d915f229dc03585050b4e0fd45fd88350e8e1494294851f0b762cb42bd85c5159217b440480a10162161c2d2822b013601bc6ad93c7091a085422087c903b64f3ca428fdf121a2bfc335847511be234c4748555297a1bdc286490d9272290c50f8a41136234d44f1942908ea059c8f040d18c9a07ec3ec860d15f2016406a80d11aea375c48690b681a307ec02c87d90c1a03449de8c238fb201ac2d2950e81a307ec06885a128c1034630681fb0fb22be43268a7700d6547c6738d710776308c596857b0142036c0688cdf24d60e7c6c9c2a905a9308e03587d90c1a2be463a84710a42558461185bb1a0a171451c8c9114b935c60fd87d90c1a2be43268a770d9e4ec406a90b70e8e149429494a90cda16ec596857b199e06c456480d901b603449e3917b1f82274cab789ce99cf29dc5228a43148e1d246c9464d83f6403c2458787165a193461cc2f5236d193630681fb09162cb402c80d5016a1f64245857b00b216847b8423f8896156a0fdc60d01aa00f40fd823f0c9a535403593fc983f16646df464d83f608fc30680d5007a19341f7937329aa01ac6f68c2d2292465a326c23f0c1a03543ec803d03f64244a6a8c38847f07ec306900b187218340fd900b19ce1934a4d80d5007a307c0598b2d08f608fa57fd52514b108fe30680d503f6339c85b8747047e29dc01e8c1f01662cb4238806b1a6a2bfc611ca651846296260fc1fb0c1a402c60f84d91ae1307e23d8c1e9adf02bc82b4c1f99ce07ec03590b70e8e183411f8a7708e234d475487d9106a0354805864d1ade11146f685a515622b2440281d9156e1f5488a823b055a4344a4693d3183e4c02868c33b041534d63358a4299cf18340fd900b2b8d2ac65588a1695ff146c33541fb83f6183406a803d26322bfc9514b4ba556391c25394050f421f949ee4aff8c1a03543ec90b7219e1e3c57f91f709122cb257fcd3501aa42dc30687d9219e1e3c41a883f0e8e07ec57f803d026a01ac2448d71169615ec21f80a1015e053c2de85a521ee)) (q (ReplayFast.packedGroup 6 0x1b3434885a1067a00846b8847b097214bc69d80410a8613bc083803d08920a4c31e8aa51c8e35d4218836f19ca152c5364d758fa61a44065924b05aa06241b7864719ca297a69dc5a1067a34ec707817718a134ee19e8091019634ea6b8c33d1ae2032c0bb845b18a135c62d0833d1c1e024422d8d3a9943373c5244c9b80d6037a27bc4f70b4211ec64d44f78902168419e80210122032c27b847b097913de22d83a5008a0a6465044818b420cf401086c51a7213dc01e8481097e147ca918dba89ef1b1419e80210b4205540ba8e0f08fa024425f84bd09ee34ee1d29447008934e60e68293042134d698a84691aa1339e4208b4499cb37ec9a74ca1993e084421882f503b1327e02d80570526084401d843099370cf40108e0f097e12f40bb84f718a30e94922804497d311e401e4bd384f20efc7e44b5d864231425a5c6330d7a1972599c2a905aa3d0404b824b008922e60c08253045e072445c828682b720a4415815a965b18d478a8663034a31bc27980448ac315840908f8b15564ce24b5c5e70c02283a496c6331c59209e41389d914d2446c4c748278eb61fbc69c8a12867f0cfc03592b6867f0cfc5a54459819a15f21afc6f525390cfe0cd833f06be11623dec7dd16b9116652d86a70bce01ac96692770dea11647118e5688b3179c2de85bb00d649dc37a810314b61a9c21f9405252e56043ad435f8fd60cfe0cd85e700d6298495d844b1cae1a9c0358a6f0bce16f494b8a3d0a7e31e488d8a690fba167c8068b5c83372d2c035928108b20d7c0cd833e8edf0b4c3e98bd28337066c34d86b30ede4fcc4b587bc8edf01ac534806b12d628f20cdc06b0336397c503419b8bfa1dbc0cd892d104d2bfe2c58a44925b4b343f58dcd146e274c4b5875b131e298a413c19b0bfa1dbc0358a3d104e25ac06f8a69131e19b44ec81b11666183c30582930079209e0358826833724b40cd8ae78b16384a0cdc92d0bfa1dbc03592cd0fd6468c522894112c227ac51b896b0eb653fc1dd83d7175a183c305803d033649dc37a87a10f4649d47dd492d8bfa1dbc202806b12ce29bc52592ad25b627c451e882712d617dc534898f0cda1d7c4ec81b10c1e182c01e829315ce189c3158537198224b2573c06b0b8a4b3c1f0927704ea1bd45b082150202477c36e496b8c661af40358afe925b192c4c188378112044c15b4827947a1d1c88d8f8114d11dbe202806b091a1dbc1d48827259a1facad185c529dd209e1d4848d18ea51045378a4b19fe14fc4b585c50bb218bc40a86f516c21e843d4911b0e9a1d3c5348837137e209c048831324ba276241bc27712ce251c05b8163004a21cc615828113b21afc672482792ce101432589828edf123463a876f259a1fac8d18a4512c227ac76495a312d60c2c31785c50bb2192c41392770eae1bd44c195390f5208c4603476f891a31d4a20894712ce29bc52592db13e233fc29f896b0b8a176431788370ede1e849ba8dd90dea2af493b81db25d120de32585830e9a260c4398c0719a208d4615464b827604e4172445980d64a0419f864b08b220dc34d93f2906f1d6c2f3806b104e24b43de48278a7e1e8496687c18dea49da22cc5fd0c66209c22c86b31cbe20dc3f589eb0f8228da41bc30b062a4ea44d385a3245d116672f806b0c66179c31f87eb128225844ca89eb06161f0496691a3146e4f8c76495a324ee18bc37a8115280a485c3d4874708b1192e19f835f080a17f43258ae700d629a434d8a6f140e1d7c41b4ae780d6161c2ca8fb9147920de0358a0714de29a488d898f1342251c41b8a3d125b16747dc48378d3633fc29f909d1f2e18bc9ba81151579192e035833f0c66209c96d89f10c961acc3e08a3c8c9701ac503833f0c66209c4f892db14de26844b389470bce154431f85fd0b4e1f0451e859519fe14fc31781150c1e182c01e82510c961e843d487470e9a11662ca862f0cce116424c847108ee43fc47281b110ba04ec171482788ca4c7a3e0c6330d7a11ac3308ae720e9192e37d86fd1e0911662a8844b08b208c47d6445995ea116219fc06b25020d7c035864b106e01ac3e4833f14ee01ac06f84050bfa1f043ad87eb148a25044b08995140224b4531858b0732263c4e9860f0c16503433694ff007a06c41dd83d70526209c4f5833705522dc4218821117be03746d648279e1640ac5d68abd24751f0653b806b14d2281c53795192236263c37b848d0cd6249c63c853727321e8c11782871b5611d219fc06b106e1f0495c87c10eb6179c53b806b0bee1fac5008a63131e274c307860b007a0a4c19f83a9102a1bd4a028cc70896395a19fc5e700d649840d892cf07c249dc13a86f50482501419f873e8f8329dc3e0464b86be01ac596883700d6209c5f492b917d201ac3ee864b0fd624b461ac2a91959192e5f4806b0c16183c20285fd0fd62914500892d007a27ac1cc83e10336192c40a89eb061609442c5899512c2250437a84fb242e326c4dc8e231869326e668808720f20664a6f8f2e986b120c2d084b70d8a308e11689d28c9709444ca8941146e3b24ad1845112d61764636864b0f523c1c1178abc97d301ac305860f0bfa29bc5308a4b255a00f44938189257624ac2418be913e20ea4611881515924f149674c2394c229bc49381891b42470c9674be998be094437b89a1128e) (q (ReplayFast.packedGroup 6 0x1afc27f86c30e76456c4bf80050cfa025401283568cff19fc73ec4f50fa6315624484488cff1afc36286c3054e0aa43e88337074a39f439d8da10e7e1fe46288299012a00941ab867f0cfa1e2c8a4915d09b6066c62a91ff0b79457602c930b02f210c28a4c7d10fa601ac41f84db1cda20c273ec3a50d8a1b0c19b8005012e02545558045004a0a641ab81cd0cfe1e2c26a803d029621141f78bd11cfa10c20a5c43b029604a208fc00505921f4404b8aab012a18e419b8bcd023e011414c8213004a11f466a8e218dbe1a125e6c4ff08ba01140128bcc823f1f4431c916d008613d48ae844919aa1a0c012820e800b18e408f92810fa245b40028e2122914a0619b82d5261a3e3c9405149866e36cc98a930d0e8a1dac8ae4005823e0cdc6d98639155600143948d9705b61c4459991150ada10f4ac7868b0efe07bc5598173222304cc0a88430823f0cdc6d99111023e4a8c60e8aab000a1ca46cb92d505b604cc59981ff0862054420151118d7e1b0c19b8db30f0207348a48db30c7200146cb87110d1e10f42b6411f8d861afc9478337007a1dfc9518aab000a44445ef811f16fe135473a52a38d7e1b0c19b8db3229345249408744a51f0cdc6d98173155631448a4928189fe15b293ac4cf008908160208f21040949c63ee8e418d861dac7204f498ed618e47a440ff81fe1702936c7df039e1b0c7ff47778eee1dd401e526b8da2560c260502d93b627040de8d8c9fff18e47ff4e898c7239e258bc5a3162e3a24816525794821a9c5234879a4da21e2926c23b0545491e5328a032256275291ec32f1ed12cde3968b369d67064400190f3056a045c759523b865a4d046cb8baaa45f1fbc3fa8a2d00d628825d1c0211dce02c465a814d174506de8ca8727088606da90bc0110026480e1738950a3ef1b2c5ce4bc38c6a1c8c406865d09fa2f0a7eaca211faa27328f8d4c7148d478e22889aea3c34784411454f85520e7c1b5854f007e010c12085f5175547863f6875114a5477e04b8aaa990f26dc5328c87146941f6154839f20fa46328e5ce8d2a593cae1cf880f10222c945b08739024a153a606cc0d1e563c428e1c16d0b2e18c28cbc3af101d45fe51986f7146d386e70d8a40a2f70ae415a8117047241c28b8c2b50c8e192415c8117047247c25a8cb511f293e8e39186351f45442635f86330d150a9612382a48b631cb463f44c9899216c2881c03f0442362a6dbc8431b6d439662394e529d2105a870ca4b0bae29d286fc7dd0af2055caaf4fd18dfa3f42754c2a7016a122475450db89122a2a868c7d1012e45c2862c3a90e5a439285ec4fd05b24c5c2b185f4a16f01dc04a9332a0af3e3c098863d20ad41e67c781310c7a198c82bc4fd087e4f7c022500b88ca15b47c7866298cf01ac4fd8a2114a629443b68c669fd3262403589a09f83281c03589fa9f731fb45034f91807e17e27c3c37526a53df6a448a269d033a0453a4bf98c7610f45fc4f3b86d60d940a8907e9cc73cec73193469cc3398453a4f719476114452f4f2593f60f245104f079cc60b8a782c4fd00892ff60e58bfc9d53055c2bd4e5f945a27c48d38a749c6316048b0857a9c23285c50888ff142537ee7008a2913da546c5014de78fd61fb45284dd7a69601126e7c709240534565038d1514d137260d280449b7f073c5904db98e5a497a6d5c4731531363e2e694dc9af31e8433585371aeb14fc23a4d3b8c8e1e8c8fd822f03ba46a2486c599121934e668b881507522122255cdfb14aa171c52440278956009a5e5cf8f21bd2c1e034953a862f228418b49738ab2292a3dcc63317262a2c1f48b068e6311f422f84ba835b01145b08db881df008419e8d3901be0a7c92b8b23007a05d40d6803f049608f4124923d01de05542d1809f01cd06b601080df053e0cf492b8b230e6205d402281ad08fa117c25d87b901b610ec0aa812d01cd1ee63dc8b4a8e6301040218549035a11a439895710975037e2d080de8f171f4c224454b854e45fa27bc33d004225ca240c45b0975037e24080df045311ec2be40df84521204010833d01da025403b80df0a4e147425c844b0c2a2f2c70840df88f6008419e8481073605d469d803d0f1606cc93385810fb2186406f94cb249a35f2114c481073605d4010833d01da025469d83a90a9611ec27b8045033e0a6459182290d8a363c64d8d750c31152e23d854a99cb067ca65454b890215f227bc45b097a12e43668543095b13ec27c881489030cf401085a1090213dc3658c9b155a02c40578d3b0a960ea423d8dab0a8235e45ef82d30f9e032c0cf81ff008a10c422d8ce5095a12e26d5c5a1090213dc64d8aad1a76152c23d8d75015e02c401086191b1f016c28e81d909720d5c22d80449aeb0ea441f8c191ae3203c28085f48a97152c6b88ce5815e120427b8c9b0b4234ec08380b1004235d46c7826f06ae011422d84cf08f633942244d8f807a100c23f839305520dac1108de7008935d61f6803d08fe35d26b8c54b09ee1b2c366873b1ae135d630a8d529ae3168469d80b1155a120427b8c9b0d96008423d8ce5095a12e422d83a5008a067c1ab91d503b134ee19e80910a3305dc70744ad895a1124277851909b5339623d80af0162120427b8c9b0b4200843e78441290612e428e803d07da18622a5c4f709021b2c55680af1936) (ReplayFast.packedGroup 6 0x279a8c4d18914954fb603b92a8a7932a149e453eb854e4f862448d56a25b055c896450f808600fc2fa850ea7bf016402b8794a7bb28841e18a0ea7af089c89253cfa1c628543fa8a50a76f09c413187c4a7670a143cb89e10d6e56aa9b9c2a9073e42841b5812120f930ce4f08c3313c53bc63ee82a7188602c46c48ef0a3cb1b1ca7b4f69a18a36bc5cc4c0f93820c844d28e951d2647947b489c51f2a21041f580d523e6303a7b4ce931d2a0f7c18189c1064226941558f68a1bf14047c790dea3cb270419089a51d2a3a4c181937323ca01ac7ca89c505564ecc4eb88cf02024f3c5d28ac9276d4f3e03593c393b24ef63f589d2a76f2aac69253b386063a4c74a89c1064226948f2935380d64d4a8f2d37313aa273405887e1244e44c44e28f9523e647941389479106617f441f89d70b9633fc4e493b188f64e962d08a8c85470aac21882a304760d92151c2ab054609841b2537387d60f7c89e89d8a6df1fa44e253538fc627629a7c7df03a9478e8f189b0a30b0efc1e0837323094d2e31c919ca5a71c8c31a8f7525a64c029a3c6370cbd4d061d8803f0e4638cc7ba92f7262d457619d93eaa06b18ac81a86269ae335c44084d83876245725c7cb87171e360c01e5339a39654b42be805901694c962318662a63f246c5274d458c66351298cc79716e61e82989c3bb215d4c36048832f05a94c0685e8814965b01ac2fa4b119e561c8c68b8b25162204c4596460d8e72183297cd49105a937266e482d2a5ef0aa421f8c6ea5db10d421d826505454b9658084fd1f45481e0ab803c954f1b0c3ef81cf0c761a2c34387770ace49b45534d9b866a481a553ca6f154e0aac6cd8301029e539a329c6530ad93b4e31a84651da5023e06380c900e2023a321c47b15190af62c980870e161564043832121e6190c5ae82bd023640c2964c69325571d4c8edd1db0f414a8e154836aa51f1bb429286f0a5031dfc70151ff906220cc6c29324a1170fc484551df850a1aac0f2509fa13e28b2606c2850d6e34ac37a8c0ca313171c52b4aa39546441269dc69320561c2c69d44019472360452e415186d60d940a88400a2bb3684407515b93da269c4ef911113c145265168a73222314fc8e150df86ce4f040928044a1a715942b484671f16412c1b3468d8c662fdc32f84ff1e9d05e63468178a07728945168bd1144d40be0a481329fa7117425b4ea9a4ce437c99e4e7d8c661af46bf4e21849606a26bfd57d2abd2f365e68a4c99ab18e42218e209783180451e435780d64bb40358e4e84d7122400280df02aa05cc78a95070c720cdc135835709aa0892135c00501be05540b98f152a0e18e419b826b06ae1d0c342868f039a35fc01e892307de35023a2c7f514191d0e3e882d286af092c3a284f5089109ae00280df02aa05cc78a95070c721b7c22442258f160b4a102c3e306c907fe3c0803c83fb089413583e3007905ce020803f074e024492e874482ab0cdc1d481550c760d5c0b9872915561cac0bb8205012244a416d92d505522f0441f8805026607f42188fd302a2100c08584d92b1507f614981ff03fa1d0c0a780e6978310ec21a829303fe07f481d874286af0ea419b829f10862e645a2812b18ad05ce19b81550c76037c1d4800506ae20fc0b9925d0e2239f20b9c357100a20fc19b81550c76037c1d48005012233545b087f91cfa1f44169824b294e05cc80f8bc1033616ea5e0d07d020e015c5e04e7d8faa0aa40b94d7f839a07dc6b1803c99ab43d49674357866e055431d83a9000a33541ab82a7039e464c6d292d526fe032c5a181ff087533561d4806b183214042fa812f24ba36821abc15507520cdc66a86bf1b4235fc1548b750a0231440228299087610cc06e8175261600ec1ab4d7f99aa1afc19b83a921a60b4a66ac1551afe092c0d18cd50e7d35fe1d4833705b602445ba8501008a0a6410980dd087505560aa83a9066e35fc92e8b750a0231440958b450dc636826bfc155000a46245ba4cd58a022dd20b9d2c9259a24aa0aac00502e61b142d28cd502aa122493341558fba0ea419b80b502aa052421881ff1d520b4a66ac7dd054e32b20b9c7dd108620fc0b98cd50fa60a9c244956300b255f46b44cd587520cdc421883f000a1bd45ef82d3125a52440c4901f25ee4b345578a7298ab16142bf84830b4905ce31c87d5155620140b981270c7245b43918843107e0ea419b86f5055212243a186850e8e25fc218827725ee335462a935a99ab29cc62ac6a70f452f363538a5292ff05646bf41738c7245b455583a9066e0b6c16a82a909121d0c345817303de44423a1c639007a55a4817473b9b42513439f4005800a047c27f84f50cff18ec62a414b949a29444938a52823f0cdc74383a51bad001619b8005023e19fc0a5846509fe1d0c628809505922f320a5c67f000a047c3e983371aa21cec14f814b09ea140466a856d012a0b24aa5414b8cfe001408f8d510e760a7c3a187d10fa60cdc1d28c51008a0254a3e802508fa335434295690f56052a33fc005023e1f443e9833716b219fc6a88da11cfa1cfc628824b012a1cfc14c8213041600940e6847d19aa1a14aae879100d6136a33fc33708ca13fc6d0873f18a2092c04a8bcc800b0aa419b86c30d7e19fc22584ff12fe00146d08c51012a530460c92c8800b477c002497f8d8a))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aaca0154a98bce161c2cc95911f8626ac268809315564e4a8c1c53f18e61ea48dd825710e52e5e3f68a1a91c30a7c42083eb172e52a44708149230552a61f5833108652ed63858bb4a3bb01ac72140c18c0e03023dcc6bf0f724772a4ec33528db16845d1545581020ae2a06c6470322214a9aac9fd0d4e280a98ac7ef13e54c362ce8d10a47b055c8d74ff38b223fca626c69518994156a1694be9a7700d469d48278f2e209a349c69320a92d8e03594548d4b1a945b145618bce15828edc5d710053c1e16e8f068837054c20d4c798d4e31e27ecc58f1fb12c5e06f8b16a34716545d951418b1a537a815c6932055422e153930c9d131dac74450638d26503281cc06b25593c8e155908a9deb0a9c91e4cbf8efa32fa5b1c9d1136e28d45328b63144934c6191903887fb0ff401d4a9388fe16842be485787ea01ac9e7466f8b2619ba2e7c7d90b0102fe39181731492162c39180bf14ce05cc2588a5514921c6c538869b0dea2a4c2e794b50aaa1e843a3935510ae17f457a4a938e461c6c5388a670d3605cc52480bf09621bd46a087d915261e8c3a38d31077635e642588329a631c8c38d8a7114ce1a6c37a80bf0f461d4c3aa8f15145635e44ce8965128a043420a840f1dea2814a4e89ef06fe34c4a8d4ef58e361c8c3ec884b171d35e6192832706220c6c4eb89bd140a27bc04892a895271c6c3918f15021a12c45158a7114aa26744b289451af21d4c8a286030e4628ac2588a9314a935e63918945133a3c540868a2b0e3629c437a84b114aa259446c91451adb180c549c5c72965236634d91da90af212c6a741738e4602fc38d8a7114ce1a6c25886f502e6161c2cf859d2346212c51d853f18e623646a041739e2a119472240bf82e6154438d872314e2299c34d84b114aa26744b289451e2a043437a863f1e464d543aa87531af217142e48f570b0e167c2ce89bd147614fc3d4827710ae17f430a862f26a205740b18a9711a62afc43b8281045e08c405f89d7056a51b44f748578e361c8c9aa87d90e8e2a4c8a08d6d07de3bd442b4f238d363c8c722846b2b6d3c8e34d859d2b6d35e638d872314e23c543a393550fb235e42fe8a93228235b41f78ef50af6418c2c24ef58c6a06da6bccd791c8a11acad94d798b3a56ca0b9c71b0e4610145388a67096229544ce89651e2a043439286f5149212ac2c58d410fb205cc1dd8d79152617f4315813b295135e62c5869b080a26744b289450f421e8c29b82551af218ac09d89831f764c5414089d69af31e8c12a87a10a6e180c6a48b1d1af105ce391871b14e21a6c524858b096212ac52a8965128a3c5408687250dea05cc0ae81770c5626f42fe8603262a275c77a87a305023c8a0b9c7230962295438d8f1502e633044f7949d8fb21c8c2588a550c6a1fd49dd8a189deb1d1c3ec8a9322824c8450241738b16155c03b840514e21a6c4b2810d0dea26f40b98a3b19fe14fc63985150c06527431841738b423bd4502817313de337c05093210736275a0b9c1732642275aa36c33728d94c562c98cc10aae27bc03b9314a96b173c2708554a95b11ac72254a98fea2d6a548c021152146ce52b8a53149e28c43a891b2a8c351844ed54a5950a15eaa45c22304e9468e515816d137945f66398c9314391a7e34f8d2aa2db1d4466742658876099421a5071836243fa5b4d16d29151b9664a89f089631c8c1ab80ff896203fc0358723295a3c5437a86350dca04045b48b7902b20dbc838938f294941c62d9835d0de609cc9e64b6986de0da4393c22327991b963f190e1100512c678a81010e4e12c207fd4a90e461c6ca568f1502021c9c53880ff149212c67458b7881ff26744b2806b14ea27bc4a285fd021a162c37280ff140a0c2c8d18b690b8a175483883c906fe351c5cf8eff09622a5a838c99d128a0d240868a2b22fa08d4838517d93de28141859535057201dc8be4b698c56189c32585371f760dfc11a8309130503fe08080fe8dcb17f408086e5140a03fe5b480fe8dcb162c4ce896500d629d44a2810d061652d46038a2b137a0adc8d1807722fa171431586270c9614dc4c140ff82020aac845803d085a0fcc098836d0dca03faa5ac31b07920b048d1914d173e104484c818102ca3cb2a56cf1502022d02a54cf1502022d0478a81010e4a36f4154938f085a52965b4803ca9470ce4a78548b807a1dfc029507d825e365c2f3823d20f95226169874187522dd4407812f28d6092c55585010e8217d2a42c3a902aa203a8b7cc190a02203a1eac3d50b06208a693c06b1a4d42ee3e787d321750996132916ea89b01aca26547d812a4b5280ec6330d7e055480e517d82ee45f2a3dc0930bd215a2a3cc36f1f692b4e53887e715a601ac5294eed812a4c0a34cc3070d323bb2a38c8110be236c2a36c3a7086151a60ac956ca8cf05ac317546193be0f244f853eb8fa64faa75dca2d13b23aec51e545f808236847a54e4b8912392aa2ec12d04920b441d95459944e1fac51653fd99f627aa536ce6727fa29b28bbd0171b2e1ce48bb545585560fd420388330a56519c3c7826d00de0db41d18106a3c7379c53787f114ad3fce13d8ff31e2116262c48cc10aaa478c4da5453846626faa26ca5328931fc453554318c2a1de46a753fd8fe229529f9ca1f198226b23c1c7830f0a00f2619c9ed1866) (ReplayFast.packedGroup 6 0x18fc3f387070fd2295c6358ebb14361a5c225892b089e499468f8c852509347e14187071342251c4b3831b070643f48d381910b8a177403b8c2b0ade2ae48029012990b06242468a2d13e20aa443f89bf02da396c5d98ae38b8a377a34bc70715c513fe6408696819f033c50d84ff1d4d31e637a8b4a89ff13fc06788491a3e2a722aec5370e9a31e227fc0cf143628b442489f127020dc427f8a4b056e01dc2ae8ea708ba41d22aeca3d1092033c4f8938109fe292c50d8a2d14e632147638a6128e21b641b882b700ee3c7c4d089671d9e15742b685c51cb6404e2cf89be8abb14fc2ca86a70896157424c880d0dea331ca2d8c7304fa144c68e4ecf8ad2415c2b54c85819e2a7227fca1b145a0dc461d82b70312020427f8a611df6227e3918b2520f2203227fca2d14363c6c61d858b14e626844b386a7132615542e2889e819f29cc7678a61019e29bc42484ff1342259c6428f411496162c2aa90130aae1b8c4f8941d1aee33f61b78cfd155d404e516830327020c9c154839f05aa26fc0488d709e83219480994709d9f033c5378849202e2c94588836f204e27c49c08c2589fa2bbc7ba40cf90921b640678a611c4a478a576c7d315d9033e36c8a2d14e618fca7089f105520e7c6c1880f10221404022824b0f6209047a09373231a0dac1818c250776313ca4880cf06763b3aa70c6f70db226844b3831b189e2abc22591e3019e0adc03b90751aee292a067c34906de033c52585e7102113fe53985c5202e2984432880d102229bc1b79027073e13fc4f89381189e51fc7d68a4a90cb21944064039832e1ad418f8af710de21ac462886300720e3aa6fc7ef141d53766c18d70a9b718d47588723123a1974a6ac43f0de1534e21f865ca04b15a42b2809315564092a35c44b1ee92ece5d98a72a5b305b419180c68f274b643c953f5a7ea0d92638cc7314e51ade19180190d6e05b42cb853f01923c44888807718e14ece5138a37222226e299cd11113694c06529874b14a110062e38400a4d7296452d874914b947fe1f48178a237446c5345149946a1d2451b4f4f9ca61fbc7084e5ba29228f2072c76b0dd9038631f8e7f0d2a49c453440cf80d6033c98089f0819f01ac31f85511256112c3cb840506de286c15491ff159217ac42491971cb651ac7a7824106d616d4a4880e506760384067828b152649aa980c06b0dee26844b38381155e264c2c58acb0b8a47fe0358797080a0dbc93450d195f60da2805c2d720160b6a816c7a10f5208bc12b8abca0171f4c8054b6d96da32066cb83af19012db65b68b61012e3f1a5b6d0d1205a18dc5b650d18ada40b62368f4a990317c46cb8b61034a320416c87d31d8932066cb81a50be22d842b1943c8ca745dc15486531b2e179c40281a5260250f2329c2a917562d8439b809721a24af432987d495ef1c2c55745318bfe172429886269003270c4fb922d13e90c363ee828b0b4202bc73e933c82e7276c4e0830d13d205cca30932082e732044f2867713de270418689e90046269c4ed89df23fe1d1c57b89e318d2246c4ee9313107a302c40081730b3a279c368933908e240b2989c7d91a9e20cc1fb8a8495ef1d1c4ef89c10b8e33c43ec85fd15ee20ec98989eca3ff263c4ed417382e63b1c31a883d0dda24747ba8eb108d61b52640c30d13d2270403594612642276a33bc7e713ca01ac640430da9a60c343f389ee861b1fe4a6989a713b6277c18689c112e224bc4a7867713da0a1435a91ff18d205b485783c7078a0ef448f88012766535408b85cd1b1e17f4550855713c553561c88fbb241a34aa9d9c4830d6a0d2c11c82350362324c0f0874713d63e0449389e69003269c4ef816d13da25c449789e12766456c90685cd100147fe67094d28cef534c67087dd0ee620f433b90eb23fe2a72a69c9e51382276c4ef830d00d627c4a6989e500d64ff43a389df00d627c431c90450362122487f54d393b62064a30932113d20b9441180a10bfa1ef2a57c755295d53464d98087147d531e3ec8a85218635bc01e4fd388f63f4aa5fc67104ba19aaa5ec32f22ad0d6623d845d06b1426e2d080212136330c0ba8ee71d1a00f29c9c6ad094132ce2458cb29cc31fe43f193931cc1370607e8dc0a96b1ddca59c7dd1c9552a603592848f2b1f14664879495470cd455154158fba499c2bd80af0c7635fa551c0b109122a8aa01c44b1cd94fc69c992b6a79f0a9c9f8539380d629b29a1c6c10a8e1f0a706c8410ee60f94706439d873a0cac1ef8b6f154a4b7e0a78106a3bb1d4c3cc941506f547665a182f8a1af1afc64d506f93ba4b7c4f94d39a6a22a1441a480186460064142816d0192476448f920f056620041c84cdb8c0e536a354c6a90a7e4514a7187a90eb221cc6e74bcba8e22f2c68b4a9d953a4f3a56bca1923ba4c3a44fccdb10191586a198e96851b3a4486b85e70fde285c499897910324b3c3f194a928060a3483a929700ee4d0c2688bd70ac216f42fe8d390dea12c455594b514220434096889f0d4e191ca3889dd15ae0adc4248199080a0e3c57a906e9a73179c9c9428d8bce285c967844b296a34e440a880d051a52cc4ee8ad706de212415a8b3d08520624233846d004a084c97054b58dea12c46208a10a8073a4486b85e710324b3ca018ebea967205440684271091500e2f380932686)) (q (ReplayFast.packedGroup 6 0x3a9c50d40f794e61a9c31f80bd019e2abc3228189089603dc0af852f0a7e28f40f1822f13e20ea40c689bf02d218ac2fe84e70b3a0cfa273c0cf017a0ea40c689bf11a2292a1e7c7dd18a90cfe2a082d3066e008c25c84c109061b42117c1891342259c0cb903313b20abc51e810d08961a9c525833f0b4e167472b856b1b2e17bc14c8099045e00842389116867f1c1452b41e394e614fc51e810d0896062431f85c50b9a176452b8a4b20ea4a5c0f1912282bf043453986a70c8a112c55781890c7e057c2e281150b9a17643178a57149617f494b81e30b3e3b920f1c7f9075209ec7da833e82bf1a9c3d087a904ae00c45578189080a26844b386310c4e05a40af91bb137e013c45e8287045a27c41d4818d867242dc16d40f794e61a9c55781890c8a033c20289a1128e259c07b803509ba139c2708f0b15ea18c43d491bb027a095c4c18d49009e22f4143822d031a0ca40ee89f110aa4a6c50380a305cd03de53986a70c8a112c55780bd0ff2033c20289a1128e259c0f18197032206644ec902d185621ac55f852f0a7e14dc46e8863147a007c34b8a4b1aee264c2ab85c70c36189423a80f714d21b1424184bb004226fc19080c881ef22949cc8d050ce221cc43d81c701ee0f3c05381448d2f14fc34b422f867a008459182090d8a06c43388a6883c729cc3538aaf0c8a02f406789f103c606241d4827b140e154435389a1128e259c1178303066e0ce44ec89bf032a265c43580a311aa0b9c22a81dd18d508be0c483a904f6281c2a886a7080a26844a3896705b601dc04a822f137e21ac46a84550a7e40b44cb80a3233d09ee1539298845f0ea40c4822b045e06546cb87a313b22054002833722360b6c04b8fb483c702f44f880cf075229cc3538aaf0312191431f892b03c606544ec833701be2eec16d8a1b013601040978f4b0e76416475341e38d4e19145258c170c7e24ac4f8844b155e26844a3886b10c60ea452581e303121a9c20289a1128e155c8c4827b102e2764816801f01be4dfc31289bf1742281a40bc3a91496078c2ab85c5102a062431f89a112ce076c4cb8817137e40446d78aab1539205e8c485c5031202dc19494910b8213d494d8a070146205a13dd0a110be2a720f1c1891342259c03b82db066e0ce44ec91b5137d02f6067840514e626844a38a75017a1a9c38381e3149643842c591db0c8e1fa42b082350aae323ca2b41e394e6033c05e8a750e0e1a9c20289a1128e09ec51e853f03c627c43899265045a45ac81641e394ea29cc05e8707019e1a9c13d8a3d18d629cc53a87070d4e4994322916b089648fc4df93d1031216544d0896707260aa45dd82d906060cdc195807713b2281c0f1919f0192028c0b4899684f709ec05e47138716177440146978aa226844a38df884f729cc95b8a750e0e1f9c52b86a70c8a112c42f40bd94ea298413d92eb017a1a5c31a8bb28d2f09ec53a92eb017a292c2c590e114c218d437a940f089619746428d408adf216c09e8f5e817b29d413d92eb14e6033c53a870f0e1a1bd405e85c51a4a3a0205eca3d0a7e16545308cff0c6217f453a8e4f1a8234cc05e8a4b28463d9205ec13d0d6610144d0894712ce155c03b811110b6226c0b78087017a27c424f839324ba0b6428889d903123fcc492427b94ea34f453086970e2615bc53a8a731342259c5438a3d25061acc2ca853f0fca33fc31a87a90cba326c86b866713b231c48dd863104f604f468e471389624a0a34bce8114c2171495b84b11a4915be2b7846521c115be22584652372292a067ca73019e1a5c51e8b9d0ade1c4c5308c0d1a3e11ac8664d1f94c22a1e5438a74981b28f45308a7508962a1e3f38a57250a321431a84b10cb91c4e53980cf0d2e28f45ce856f14ea28b435387e90fce286c52b8c410e26191c87e8803250a06244f8836f070e0aa45438a4b2722155a543c2a9089626844a38967150e0b4c4df82d9060605b467880770c6217f48dd80c309c23d940a08043228a36d2389ca2d14ea26844a390e10bae17742ed871313e22ed46fc47138bb617742eb844b0d4e28f44d08947150e26fc193816d0e2637e22b7ca750b0e16642c589bf14963034530856f089631022b7ca2d247e27c49c091a700ee43f42e2856e981b28b4235908f247e01dc4f89381234d2e7634b8a3d019e29d453986f50e0e4bac5308635181a162c5ce8a4a981b29d43838a610c6a1bd451e8c0d149643846a086e7190b1af464d4c0d94ea1c1c5308bb38dea2e761a68b9d1936350234bc0cf14ea28b4539869714c22ecc37a92eb0c6a347c4f88c850c6a29d438786f90e1a1654359853f145a26844a389670312068c0d289d9064a0a1484f8c0d03ca09744df8e5b1c12438467f863123ba04f428a8d1c9cb729d438786f90e1a16544d0894712ce295c7408cff23ba180c2ff8d1c9c133a2c8cc4d1f94ea0c6c1c18aef190b53b46a04bb38d2e29840678a75145a1f9c52b8bb313e24e041c187e5056a29bc0c48635096253b25d9c69714c2033c53986b3091a3aec53a87e714ae435c3f48a1b05522ecc31b8e0897671a5c5308595019e29cc359848d1d76068c53a87e714ae435c6358277145a26844a38967004a26fc106821302da396c0d8832d176617742ed8a07237645140a0814323d51a5e2ca80cf14e61acc2468a75145a) (ReplayFast.packedGroup 6 0xdbc1d494b712f92b3e015804b005a0124014804705431f94a9c40e58542267433e80e48f8b01940338fec8cfb1aac33e47c38bae3dca355c58b0b2a16644c28981155a25a233ecead1ee617f42e285cb1bda26220d7c06500ce1ad43068189174e197a072c971035e2664015802d008e0124025802901ca54dc0cb86aa81cb06bc4cc80e50cfa18e403280670cbe1bd435a87a88e430194030831f1fd506be07281af1e1a26320d7c97103b618fc357831f1c7503964b8863903b6062448e8721035e092c35580e513311c860ed891d0c721c844cc871b01c91c864b881890d570c7c306c6b51e650a86150898d0c7219f4391865d0d56183497b892c8d57076c33e82a129b62632150c63905421a26189831f12ea25c4153919c85430a844cc86ab0cfa18e4032806100ce1ea47ef81eb0dea1d1c0d886eb08861a22150c67d03b61abc150883d108626844be83250cfa0194030806303d610540d883c91ffe1f7c4ba42a18c721dac38e86ed0dd61f143e1872104c213bc150885f967a36da33ecbb315be0c0c3ee885f0c72076c192832906260c7c4be896912ea25c41d48daf054e0b4c5558d89284219f4567867b1b152ece56f87dd064a0ca4189831f12fa25a44ba8971054e36245d985950b1626045568984976726747568f730bfa17142e585d7131226149d590c897431f8c4d04adf805600b40238049009600a442f95370fba1a440ed806500c238ec0f58f330362062456f8ba117ca266436b8c0d05b20dbc5d94c0d855225e423e81e10fde26825f2c6910c720184033876b0d821a3c7bd89809767019403394b712fa0ea47f6899c9743161c577c63915dd2b7e03280610d2207ac0d88f3310be076c71d87dd005600b40238049009600a4a9b863915be161c577c4890d1e15ec91e858095bf01dc0308063019225a404a898520861a440328067182e260436087a91331217e3ee885f0d762664348863900ca018456f8971063e07ac0d891191fbd2b7e35e89810d761a4456f859515dd2e764bc8b238fd2267256fc32915be25a2577c9990c72019403080671e6612840c4844b174e198a56fc85f06060c94189897d12ea0a9c9fb8d890cfa2b3e31c91af0d1d19f631c867d03a200f426a86ea90bf1af44c0869108e216540308067093d1c563f6895a81c303843538a728bf70624932441da15218aa0fec4d70c7a2b3a0a3caef14961fe47a18d41250a393c20280bd21c2162c59181fd0aaa112c05e8d41083a298407081471d12349453485fb15be1d1ca3a414789a2051a0fec405250a1fe46a08f4315de292c05e90e1164607f40708a61083b069c69241fd880a4a143fc8d411e862bbc52580bd21c22c8c2c58555089607f431a885f0cb907f657787f921c2292c2c5855700ee15549428e4f1a820104a1a8a07072e00fc2028f43017a2c8c3cb896713422984495871513e20aa45f294390e7607f49288547083a0b5238ac58b0e2a191c3fe910c9647162c4a3896713421bd4258886914c2043407086470aaa476c229823520da06440c64aef8ff235049428e4f156a02f487c886895cb0cdc5dd4a879d7229a2492c6c9231d226eabe946890a30854a6a46978c7203922f4c6c3231d15be3a887a6876b26343dc8990831b162c565818d0aa9069e0d3806b14ea02f472783b52509069e0d3806b0bd2326c3198ca70d7e4a2c97441a780d6069c64d856f14ea17a631b86968b1b1d74667456f8ade01ac3fc80bc8adf01ac3f48a1b29520ed682390cb007a4f3498441a780d60ed42d38fe90c66069c51680cf0f2e1aec34b8a750ade27c42c68383149617a45778b0a8b1b27c453a8a2d12ce163472f46979592226caa2458d8b1652aa0d3c633034e15bc44d88508adf01ac31980bd0d7615bc29089148adf01ac49241a780d627c42b789bf0b8a069c2cc8c131495069e2c686bb0c663a2c2f48b0b0342069a2c6c06b0b1a179c05e458d80d615bc4df86330b8a292c2c68a87159217b444d8b612a8a1a5c86b942325d115be03589f1140e2b944ec80b7080a18cc1da85c5128e259c2d38fe9164629cc35a80bd25d2179c56485ed11362d84525822b169653b4a11858b147a06245378cff0a7e0ae475b86310112192c4c1856f0e9a3e5a591cae5034f01ac5fa885f0c66570c61681a7124a3c3a572c06b0d7e18cca888a8724e24ada543c06b0179249625892b6876b249431b806b076a27c454390d70962544495b492580d60ed44f88a870c6e53b40d08ac921ae249432e4a87863e27621dac30300d62b9459181a5159202f442f8a87076a3e3c16284fd0cba1f3c67c4b23a4960b6c7c794ec95cb04bc0358ae5034a2b24022850109fa02f442f949495cb04bc181806b15ca0b4c3e994ed09622d849414ae59f1e18dca7643b5860601ac5438dbd1f1e0e941da924b29d92a1e18182d505b60a9c0d18a0706262762492c30300d60abc190831f27024b6c4df89d9124a119452549258aa213f403580bd0bf60a7c098812b086246fc3f080b10c163c0215fcf21057e0b6244dc06b0bce292c2c58f3e90bf1aec64d4817985a559239dc10315c91c1629b85ff0c4d1a5e06793331496021c4f880bd075218cc3fc819b0aaa112c428881516c216f408092ce89cf24ac2aa4467967a0cfe2338e56845f02640f1c45d0ad506365d6903082bf))) (q (q (ReplayFast.packedGroup 6 0x10cc8ff843a8f731ee47ef4acf95be06ac4cc8063159e3b9c2d091a313012b3e072896d159e2684072896d016206cc9e68ba6959f1f6c1f58d3f1066036c2958ab3244d06ae0d58971064225a41858975159e26744218be515bf012c0248047005a00a4033802b0bfa34fc4d0860115be26244c287e101623b9c5f785850b4254dc2388cdd13012b3e5678ba097cb3ab45d9c0e512da16545d986cd13012ece072896d0b2a426c4c04adf8bfa3ba2567c8190fce3fa20d5c0e512da1aac0d588191fd22b3c4d1899c959f21041d48ac319cd268e2e58f72835703944b68303035625a418a897513462674355806300ce3dcc2e285cb13121f944ca8ddf0c5d268e14f92d50752210c5ea843b07d2474a0d5c9a1060e03944b680df13021aac0258049008e00b4014802b1b9a4eaca9b81ab13092336072896d01be26043598fde8f731d1c072896d00c2019c3a58751132a26440e787df0c721a3c5c984710d8a127c4c0473381ca25b435986a70d3626044c689910e4348543dc41ab8d5a4bea072c1ab065225a41898975063e25c418180e503b621620f3c2ab1ff906ae0d5872103ce50ea390c1ab008e0124015804b005200b4072897b0d4626640f5c7511fbd079e0f3897115be011c024802b009600a401680e512f6019403086a303d606f44ba82a71e66062403189a28c530a9c1d4929883cf011c024802b009600a401680e512f61a8c0ed806300ce0abc71d81e70e5a25d4314884312fa52dc1b788150b8a18c431685990b1617f44b486899dd22612314c1ab0fde25e4712917713121804a2043078fde25e20d5c6890c5225f419289a1060e26640d5899d008e0124015804b005200b4072897b0d46076c71d872d17ca31f2344c9a1060e26640d5899d107a1ccc85589850b8a3de2314c9a1060e26640d5899d107a18a41818acf063e0ca44b8896916ea0ea4405880e8c5306ac4ce8307133226845ac89851fd2171c2c58047009200ac0258029005a03944bd86a300ca0184031806703d618a40de85fd1a7e25d20d5c9a1035625c43908313064a0ca43444721835625c44d08047009200ac0258029005a03944bd86a300ca018403181eb036206f44ba82a70fb618344be841507760be4180832f014238144b4460d8fb60a9c64c41ab860e26644d08047009200ac0258029005a03944bd86a300ca018418f87e903ce07ac4bc897503620fd415587db060206ac4be8841225a5502183c9a1008e0124015804b005200b4072897b0d460194033860d133a23344b883070e421fa45d9898d036206f44bc89950c6a25d41fa82ab0fb61e9c3d483010e8e1bd437686eb17f6088c2919206919b18344ce8fe90b961aac7b9460d9342011c024802b009600a401680e512f61a8c03280670c1a25f441f88cd12e21e9c0f38747216a25d2466cc190d5617147b9460d8ff2011c024802b009600a401680e512f61a8c0328061064a23340f5860d12e20c9402380490056012c014802d01ca25ec3518f3303120a9c192806100c652dc1b789a385b20b4c03b832f282625a2466c325008e0124015804b005200b4072897b0d46019403180671e66065c3d38d2b03ce52dc20a874906e21c641ee88cd12111bfe2e386308c1b06f44ba4591810e16445f64307808e0124015804b005200b407289a312f5079e02380490056012c014802d01ca25ec0328061060e4fea0d7c99d03570e0ca5b40e5990a25c4015804b005a0124014804701ca54e40ed81af1332079ca9b86ff133a06ac61641e7835e266464281e70fa6076c35d860d0d72555c4c04c138fd225e2306c1af13321aec63881e70fa21f4c0ed860d0e5a26743f48f3312f206249458bf917ed18360d7899918e2304c78741af990a25c463881e70fa6019403386b51fba06bc30686bd031226042ca87a91f3a3fe227fc46509fd329e22e8564990b079c07282a9153931c60f38acf863e0c4c4b882a712e9079e015804b005a0124014804701ca54e4567818903ce54dc6388927133131c6015802d008e0124025802903ce54dc357942b18e226740f38acf031200ac01680470092012c01495370d5e3ccc1898325065225d44be896925aa2fd403b80950d562624645898498e300ac01680470092012c01481e72a6e1abc567818901ca4704a9c4c55931218044d04c1383123cca344c97512fa2fcc4b441e783ce260435c8acf0c6606243448f3283cf00ac025802d009200a402380e52a72079c3eb87eb1341079e23e80e5159e079c3198e730ee62684015804b005a012401480470fd654e20f3c18913321af431986b503ce1f7c4ba8313035d079e03280610d1606c40f34ba78fda2622567c02b009600b40248029008e0394a9c8acf174d2ece03280670d6a2eca567cacf12e20c7c6098691125a3f72609cc13133230b618f802b009600b40248029008e3e7ca9b81970d5e3cca609c31f0d6a3f7431981ae959f00ac01680470092012c01480e5159e3036150899c97671be43d44acf97662b3c03b86ab0056012c01680490052011c072953900c2018c064896915be0b4c19c832f12fa25d477783c90fe23fa25d9c303064a0b4c1d4897c959f2ecc4b48329159d2ece5d9897d064a0b645f2c36f296d2ece015804b005a0124014804701ca54e419c8bdf174f1f944ce4acf81ca2b3c4ce82d915bf) (ReplayFast.packedGroup 6 0x190e055806300ce1be431786310bfa175c7c4898483f70a7c0fd42d79646190c16b8b3d075a1aaa321c843107e266432189a08d5703944b686ab13321b3414f8b9929f11aae34d8fdf0ea21fd47f442d781ca25b403280670fde268441f880f0dea0b5c41f86cd053e2b0c5f19351086d0c1e36581a30edd02ae05583070cfb3fa43fa8978860f0c1c055c0ab0e660eec0f5897d07ca26841f187cf00960124023802d005200ac3ee897b0c8626643f5899524a255d4756867d0fda17f4355899c8e671f7405583bb0e6607ac4be4733808e0124015804b005200b44bd80ab07ca268432189990df303944b6829f0b2a16644c0896903f70cf458a40ab835601940258049008e00b40318029005602ac0fd897b0df20ff43218999082a25f42c5898516b250ea321c06500ce190a37cc7d913421f443f589950fc626745d28ead0fda17f4355d41f131107ee05587d10f9e06ac03280630fae268420a87ed0fd625f44c48995265e13440fd93631b8600f439d87e3073226722b7c06500ce1a842b7468d87321f445d490df101d07ae0d58eee815702ac34681eb0b2a2602346d43f0155190e3a8869b0f4d07ae047897501560ff41e4897d0b0e03944b6804b0092011c01680290056190ca9b867d133a2d644cc86a70fba07ac4bd467d8fc60ff2321c6cb1ba502ae05583fd8fb226821dacb01204d0b5e4cc81fd8d361ea20fdc04100960124023802d005200ac78a87290e3e54dc4ce87c5133102ae3e8808f12ea012c0248047005a018c014806700560f244be862f1ee617f430088210b8a26243ee8c9b0b7a04042dd897b01564f04aa340ab8b7616f408081030f9e03944b680ab131a07ecaa481a109e102ae032804b0092011c016802900ce00ac34a87a713322fd40fe8c0c811f02ac072896d011e161c2cc859512d2260419a8ba2811f02ac4be808f12e206ac072896d00ca01840318f73296e10543f085c506de0dc41dd897905560d9c73b8f8b12d2032404389851d3615b2055c3b50fc203944b683310356018403180ab133a1fa44bc8b6f217e0a42055c0ab05ae2662148c0a105210ed604785870c86161c4b485930b3626144c0845d1c8a08ba16bc06300ce1be431789a10bfa34fa055c06300ce210c055896915be2ecc31740ab811e25c40d5806100c6019c2cc80c90c5e021c2fe89851a7e3d1c62a408f81ca25b40258049008e00b4014802b065a0a9c355808f015625f406f898105ae54dc210898522ae4eac1d48b9c85af018435580e512da0cb404780ab12fa037c4c0806705ae128422582a71b9a3c0c54e42d781ca25b404780ab12fa037c4c082a70d421ab41da40ab811e06ac0328063082a0eec77a408f8d5603944b681ab00c2018c4b483fd12d21aac15782dd03560184023806300520b5c4c084210192031c0478071110202aa16bc9690d560a9c072896d065a012c0248047005a00a4015848d0cfa1a3416b897a8d1b0a9c072896d065a073c6d286c50d1318ec5a142d7855e06ac030802d00c600a434a80c9011e01dc44282d711ae062422a86488cfb25a435581ab01ca25b4030804b0092011c0168063005200ac06480c700f602848c9897b0d2a011c024802b009600a401680e512da02848c9897b05ba1f840558b39111a06c4471941688430184033845127250ff64c691ad255109ae19686cb0a9506ae072896d060606ac4be8327062225a44ba826b0b0e16545d1898084d706ac4be831112ea10844d087db00d609ac4cc831b12e20c9c4b48ef518860fec1fe8a8515f23ba42558f72884306ac4be831b12e20c444ba832712d20c0c072896d00960124023802d005200ac62181cf12f61084350946d1301108602380490056012c014802d01ca25b40d5897d062225d41938969063625c462181cf12f606c4031806718b226543f6862f1ee62b8c4c4426b835625f41888975064e25a403180670c5e3dcc2fe826b1fd2171c344426b835625f41888975064e25a4072896d0f721a4434d8aa3132106ae072896d00c6019c0d589990cfa2674210883f13421a3437c897506160c544b88969075223343a58751132a264413588668df31ccc3dc468d81ca25b42c385990d5616544b4897113020c2c0108975198602c47738a8d02ea06cc293c527007919f60d589990cfa25c4190830b12d225d4399868d0b0e190e2ca864313011a364d187b91fd119f60d5899901ca25b4032804b0092011c016802900ce00ac34682a712ea0c544b480df13021acc3d4867d0df254e2346c0e512da06ac4cc86ab0f8a26340d1830305a60e9454886910d361a344c84a918f8a2634072896d00ca019c4d187a913121be486b8b0513291f1635387c4884306ac1818ba7084225c41d4948917bd10865d38acf01ca25b4190830b12d225d456f8ead0b0e16544c080b11cee10845484ba78fa62e9c1d48b3d12e20c84185896912ea2b7c74f8ead0b2a11ec4c04ba781ca25b45678299035626640328067101e204437a8501008a04bc3d486b30d4e1a6c3998981131a26444ba8d35061625c2567c1ab13320c0c072896d00960124023802d005200ac567897506160c544b88969075210cc21d81771b6254e45d382db01ba0824a429378974f03944b6804b0092011c0168029005606240d189272a6d2b3e1818acf12d20c844b883a9054e)) (q (ReplayFast.packedGroup 6 0x6be1908013001e004400a8d8d12ba06bc33a80c512c6258404386c90c6a1c6c4ac925f12ae3e9c3508d54836b09ac3338013002a06bc4b186f9064e25541d381b48df3004c0078011002a363406293ed12b909ae00980150b36255c13581b487fb0ca418983fc874f068c19b829f0d92084c10583a724ba4dfc1839379004a03745dc43a78d92068c1d38637161515be2b7894f002600542ef89651b1a2574a1686910d361a84351896312ae253459b872d03461f4c7ae8665161a25642258469102a162c2e282be8d5706bc4b145df8bbe1f8c4b34689879247aa2efc06b0bbd15be2b7896700d6256ca16869b12c620f43f389648cfb11ec679456f8ade25540d789631086190e3f189648bbf1f9c4ad456f863615bc90b45cb929a15d6351942c8adf101440c8849002a004c6c6895d108e1cb4157867512c218d42b78f951ab6254a2b7c6c90cbe06246ad8c3b12a50ff64a58ef512a10a467ae81a11b2d07f633a896083d7004c00a8cca836b36344ae41af8026005434d939e83571af431984831b7612dc28f8ea881cb0a9c0e78da5065a1a22055ca190fce283a047ce430fea2952033c7e70cd6293a032c3f906ca0d9c07e863d00c22aac56e86ea80c71a4432e8a7680c3088407e92748097015c02c93f502a10126366918e808f2a14921402d8bbe3a5a003c029000e06d400f402b8052001c0078ac0805300ac01680470092012c01481fd2a6e019434a89910d5a26040d5806100c61f742418067130a162c75685fd0af616142d0829080cf00ac01680470092012c01481fd2a6e019435689810d2a26442418691154216742fe9415254a3ab2032c02b005a011c024804b0052019ca9c87eb00ca26640338a9d134206bc4be81eb0776023c3b9856e811f02ac0d594b706de023c5b381d906ca1f4415490e901c906be4d0802b005a011c024804b005207f4a9b80ab0362210470683e512f649843a383fd1065019e0d580ab0362023c4ba806712f215d433e4067835602ac0d8808f12ea34040d7897d005600b40238049009600a40fe9537015606c4033897b24c21d1c0328999011e0764aa98b1b134250ec150c3991b6d06be015802d008e0124025802903fa54dc0d580ab0362019c4bd92610e8e023c5b38065133225d46c394b703d625e41b783bb06ca2ec4154871d01cb06bc4b8406780ca26643ee80e51c8225b2032c02b005a011c024804b005207f4a9b806500ce172c3d487470dea1bdc3838995133a0a844c8856f134220740d5808f12ea2f14055456f815603944b681cd0362023c4ba81ab0fae3404210ca8510750a86015802d008e0124025802903fa54dc2e587470f2e02ac0d8808f0cce37d44d08b670dda1f3c9bc8833107e190a0fec0ab011e012c0248047005a00a401582a1133207f4210897b0d3615bc4ca86351fbe1d1c5b386ec8adf0a844cc8047009200ac0258029005a10844bd869b228602aa210c4211302165415089990842260435980e512da18cc0fe86bf23a23fe2210c0e512da18cc0fe852112e206ac0308063069a2614341842083fb0a844cc806500ce1bd40fe89910ade1acc4c087a50e8e3e02341c483061915be37a82a11332019403387a883fb1bd4150899900ca019c0fe44a58d362bca210c969010e164c06442a1854225f43558fe908421be44c24421854225f43558fe9134203944b686c90fb207ac1dd86ff01ca25b42ca85990e662602150c0e512da1b241508841108626844ce856f130a10844c0863726191086072896d0d9202ac0d8808f12ea06ac0258049008e00b4031802900ce00ac2ca8ead0bfa18044c486310b8a15d44bc85bd020652d4171897b10421a8433642a180960124023802d005200ac210899d094a1c6c15046818b3a52b22b7c58b0f851296072896d053e10844ce856f0d9202ac0478cc9231e4edc3e694a115661a0c252868103b11a0e5428ba0894b12945f3904b182515be072896d0d9202ac0d8808f12ea06ac3978def276e1f342a489810b2a3ab40ec85fd0d061f746f1442181ca25b4364872d22be108427c880c88432cf440742d799023f1a055c2d7130216540308067015611c424f86a109122642055c2d71302165475685fd0842263403380630c62171405580e512da012c0248047005a00a4015910912f61a847fc844b0e7626142e385d713123fa44ce8c9b0ade266439694948e7706ac03080630af6167c2b691ad12d1108616b8981015606ac030806300ce1ab4210849f130a11c42bd859f0522161216bc0e512da0b5c4c8863b1641172e3538fde85af0b5c4be80ab0d563fa44d080e512da172c36681ab00ca018c20a83bb0df2261437f85990e670d644b446ff9d5a268c2fe90cf13391be603180670b161bfa355c08f12ea06ac1e48eee8b97172c4ce864393321a6c4be808f12ea06ac032806703d60eec1de83c912f226843d387a9296e1d1c3a486f506de20ec4ca8bb10bfa0884a208d971029172e4cc869b12fa023c4ba806500ce1fe442581eb07760f244d0949f10650b5e055806500c6019c16b89790c86266434d87a70e8e1d444d08fe907ca20cc41d883f0bfa26742e5862c8c8706ac072896d00c2018c03381fb12d2190c4ce884316b226142cc80c90c62021c2e28b7512e1190e072896d03f625a40d5806100c6190c05086f9018d) (ReplayFast.packedGroup 6 0x2ae2ab807715ae0e4c6c9408f811e02aa25dc3a91f6a38cc6d7447d8dea2aba21cc843218a36bc6b843fd8dc6379a1a6c7eb14a10bae2e285571be5057e748815e84d71fd450d41fd87c2462c1308430802b00540f5c1eb140900561d48339002a27ec0fe8bdf252201dc89c89f883fb005415489f30fea27ea00ac0df00d6281c00a82a9262900561d482eb17ea280a009c0130626005406f81fd04d627ec1a68bf5062601acaa1434d80d6281c50194cd05d70ce45ef82d30122062412389fd2842249c5008aab156d09ae00a929100260c4c4fc85c70b16005419c87e70aae281403b8bde848f2d84a0441eb8fce27ec03581ea83fb004c18983a9140a037c1c987e9153507ae3f18a06802b037c1548a9b0fd2004c1898aad13f2004c1898a0501be0aa454d855103d61fbc503401381be004c15489c5002a276403587f5139907ae0358339075220fc6b8880f280e05dc7b48264802b037c00a41af8876091c97640e3812a078a00ac2a92279004e06f80131396162c06f8339002a2f7c4eb935301be369a00ac07701be038c00a801306720b4ca108e21035e01ac55b93c2835f272c64589cc81c7037c00a801313960ce416982d5034a01dc04891290c6e47944ea80d91536038c4e8869b035e326c32b89cd0ba2155c4eb81d78b8a2eaa0d7c45f0c6e1974aa48f1513a63eac68240e388be18dc35e847d17fe12dc07184ba81b303643f789d881b30d2403589cd01b21fc44e940d98c6e1c942679498802b037c1d489d707264dba009c0df067202549d58bdf138a1fa44eb400f83ae00f2002c0050bbe2592002c1eb12aa005406c895f000a003c1a6801312c60396421896f0d762cf4a508813053a365a009c0d912be001400a800f069a06bc4ab400f800a1c8c4b081eb12aa003c41f87eb12cd00463598c72801f00140f589550e6e2cf400a87391b2e2042002c1eb12aa00540078005129a0ca418f83131296253ca3e8950800b03644af859b0022252c002894f06162a8c4a84005802a07ac4aa80d912be0ea4002856f16921c544b3401181b2257c18a832112a203944a7400f92ba00444a792170026003c0fe894d0d5e3f820fec1eb12aa005406c895f16b2258c0d782eb12ad0046007801104d6252c2cc91ab03d62554009801103f909ae0f58955002a004c008809503fb4b5490141eb83d62544188921683d700540fe8cf303d6252a0fec0d90912257a00ac26b129600544aa81eb864e15d200ac01503fa257200ac95904d6252c0f5894d01b2257c0098011002a255c1758c4912a10bae31d8dbe83fb07ac4a680d903fa257a135c1eb129a09ac4b3895901b2257c0098011093a255c00a895d0d7e0bac55189550d122542175c95901b2257c0f5894d093a255c00a895d03fb436c17540158b1e003c00a81fc85d7254490b81eb129a09ac4b3801300220bac18589531b9a253a0f5c26b12ce07ac35a89630d72255c06c895f1e921fac4b041eb84d6259c06c895f03d60c4c194831f064a25444a5894f12aa3bc438a41eb84d6259c4ac80d912be004c00781e9031207ac4a883fd129e3f8c21c894b0b96255464e89631f3e190a2e5c0d912be1f74860895304d61fbc4b34439801e00442c98ff087fb09ac4b383fd0fde254a1fec1eb12a2003c00981e9031209ac4b3801107fa3bd460f894b018a01dc850864287fb03644af87dd0026003c1ef83f107e6255401e8c9d0916258c3bb8c390b0a182c38a426b84d625341fe8951062607aa1fec01304d6253400785cb129e0ff44ac80d912be19d44ab858b0d56257435781e903120a9c21c806b12b6155c03b86ff0d82258c3f38c9d0df2259237fc0d912be0a9c0078011226e258479c87e51296259496c86f9a0ce2552355c4830fae18cc7c086bd0f0e1a2c8d2955e8ceb09ac4a685cb129e0ff44ac843901b2257c009800f0b1e1ae40f48189035e258c2aa8d81089642b44ae43fd87fa0c941f589548b9709ac4a680d912be0c7c8f9921684d7166c4ac806b12b6171c135894f01b2257c660894b154625441859216835f1acc0d7459b81b2257c34886c30d8a258c0d7895684d703644af826b2412254424e894b062a1b1489b89610aea25542b787e512c915be41f9484893b1b1424185a1282909ae4ac843912ae163c1358554887301ac2e3895a84d703644af844b08a235444ae41fd8d5a12720dac8331a9e4ac454240d98ade03644b3826b0872252c0da81fd242e2f8428dc0d5150907f60fe894d06260c7c4a88bf3129d07f62b7866703fa2544185894f01be0e9c28d942c83fb02c40fe8be0836b10e44a580d912ce01ac4ad8955036a0c4418d8951129e3bd41fa87f512a506d621c894b03d625442e5949d036907ae00981ea887309ac06c89670b3610e44aa8575801e00442cc8eea887303644b3826b0b36004c0088575129a480c06c896707d616642b7826b0b36003c0088331053e10e40ae80c68b3702dc18a8321064e0ca44a8894f12aa23844a6426b92c61a6ca1641fd83662a120d7c48d0b2a3aba06cc6ab035e254406c894b062a07f206cc1af12a2199c009801503fa0c2c1888313129e25544a680df074e03620fec013035e25440f5c01105cd06be0d781b583d6255a0d7d3b10b96252c0098015036a253c6c681af12ba161c2cd859312ae2564365959503f9)))) (q (q (q (ReplayFast.packedGroup 6 0xad2466cac316891a3641f83e50d1922062f78d97167a3b720c6c4a304c900a621c8264800b0014014818c90e700a474e4039805200e2437c029205921b6014800523b921ae0028029295d219e002802923051aa600280290d512176002940c90b700a469d485580523e1a429c00523090af600280290579211e0148dce908b001401494c4904f00a47594817800a40d23e6c029000a3d623e2c005005236aa3e1c02922e11efe01480051a391ee600290e48f5f001401490308f4b00a48bd477380520014626476f805246a23a5c00526ad1d0e014800528391cee0028c7a8e6700140148fb08577001401482ba8d2700a4349472f800a00a4a7147158052415237fc02915791be60148ef28d57001401491448d1300a40028d7686f70014014837a848b00a400282448ceb00a48364659800a00a477e4657805244ba328c00500522c7a07ac005005203d21c8c0290721190e014800522a517ce0028029132d177e00280291325174601480051dc512d600284b48b9700a4002901885e300a417845b380523bfa2cdc00500523cb22bcc029000a3cba2bac005130515be0028029153113c60028fba89df00140148ea0897f001442944b7800a2152251c005157112060028029152d116e00280291a9110e6014800510e51096002802910b9100e002802910d9013e0028029009d0e96014885a86af00a44374037805200da183c02910d50a3e0148abe84cb00a4615424b800a00a45ad4247805237fa114d2511cf108961cf90211ae107fe153868f1c96074c0fc81f305b506be2e28cfe83574d6453440f781ee29820cdc19b13e6286c5098a11142e27143a8912a83371fbc5348a73198e2982075c0eb27b2074a075c6f30a46186402b81d281bb01ac1d4883f29b90366362863916d1034e3ee928103fd033619b8306802b491c52e4013833606ac0098393011d004e23d833900261d0c16d80d30b421604066845b097213bc112401381a6010c0cd85a1002a004c06f833903521a0c234847b0c6e11248f284ef099e12e406e87110b024eec050899b05ce359c0de80d881bb037406682650b021f64422400f908250c400740d38356168419c81af048e11ec11480eb02ea186474680d301ba1c442c040eb845211ec0d581af048e168419c828f01d6160404887d10e860114121823d08620564083824b0c310a3e114847b035606bc12385a101be0ce405786191d1a147429580cd096e0b6c1ab833905b606ac00a801301be00fc1218db3047a4b7c21887c70aea092e1b5930a845311ec0cd81ab035e091c2d080df06721504114933d0afa02bc16a82d3225202440668189047a092c0d2824325be12f4751843106d6112c21f84031a863974324935e848f0ce43ec8247150a0fb41d28177008a0a3c219884108f616842c080d323950e9654283ed0c2a168406f8339086a10c4420828f0a9a011404880eb05b615e425b835788be06a2123c7d91ade520a0d7c5a1002a004c06f8339035e05dc0ba8045074a091c6a9835708fe003a123c7d902ee011419c8a85051e0fb4219882908f60a3c19c85a1048e160411e80a11bd609d21d2c1ab033635021abc5a10a8208a424184a30da2194489f424785b61d0c065858083fb4b7c2c041af88f606ac0cd8aad0b42005400980df067207f42a0857d01420b4c8948243035d07f62f983391a822a1430b83ed086a10c40fe8829051e44d40228091026646dc36894a3021507f621a87bf086106be68d843083570ce40d581af074a16840cd847b048e109401e81fd06ad10962d08aad0c16150440b9128848f02bc307857c835f06ac0cd806b01be0ce402181af108a4bb41c9930e835f010c2d0833923f215241ab839303fa11ec9e684b709fa13c20d5c19b035647e40d78356845316842a0857d01960b520d7c17508f606bc9e6803d0a8e091a0d7c2a907260ce41f0918b043a088ca7a82d50a92037424041ab82ea01ac0cd85a1155a0ce442281af0a822f74123847f045206ac01e42478b424cf42be8c9b01a612fa114c19b06ad06be9e6806b0336211419c835707260aa49c141ab87264e0a0cdc5a101be0ce41d481ab00d62fd40d7817703360374065828b193608a42a0857d05a611c43a08247084a5084751918b1e9d08a62d0847b2395066e5fa83a90ff20b6c5ef82470a8250847108ab7033506be5fa87f90b42037c19c822917be15040cd81af0bda12ea114cbf50752168400a801301be0ce404881af0a820b4c1238229102a12ec2dd824b294d08a61d483390b4215041698ac9048610c41dd847b0f5d06be5fa83a90ff20ce40cd93cd09762aac0fe8ac90b660a3c6a1843083570ea455680df0872037c556856f002a004c2ba81ab0752168406f833917be0b4c06e80cb035e016c23f8a9303a63a3428e852b097219648db86d0835f06ac19c8bdf019605d406f8aad0ade168430c8228835706ac06f8339035e201425d8aad0ade478a0d5c0df155a15bc1d4801500260ce440a857517be0b4c04885f5008613e427e84f30b3606ac2e586370351172e9d091e28357168406f81ab0351166e2d0847f096e12e40668a930352194473645758b421f4c3e882a90a8211ec2c080a1015e0b9c30c81b112524ed4413939a835f0ea497681af232d15be1d48339107e10e46b8880f02ee06ba130c2612499) (ReplayFast.packedGroup 6 0x1fa433a4bbf85ba0c2c18a831113ca26cc5108013182e28c23fbca4d00d62982264c4c90fed06de30981b7140e1af431987dd1f02120c34581b104e24f346f141b793e226fc52b8bb91df2292a028c6bd0c662efc02883f9036e2a725dfc6330d7a1f5c5c441b78fae1af4319877d01b21a141fc81b697731af4319930c968755e411342f585ea2d0a465c04f11952ece3a78480974f1fc450041eb83d6280403587f113f52e8e9ba828e83d7167c4d4859d03d627da1aecc370fb220ec376835d08ca50920f5c06b13f62e8c0f58a030a7e1f9c5028c1d13ea16a48e14ba380d627ec5d18a030a9e2da25d1c06b13f6468c3f3816d140a30744fa4ba18fea27ca5cec46515d92dd6278862e96df2ed427841eb83d6153e3ec883d0a9d2da63f38a0496bb0a9c9a54af98c724eea44dc6bb11350d4e1fc83f7007a1de438e8b5d15f2148c1a986ee96bb1c743e786ed06a70d4c407480b8fb250c46c2803d150a3bda2a7c71d0eda18f40da452d873e35c4092854e844b42ac0358f2b073e0aa463e8d711016089498b833b28410d86296836096b7199c43584810f42141c0334b45878e192c2084b398f3621ac59bc40f0276105a42ac5390c3e215420842ff86220adc84c8cdf05fe0c1c0388fa4965326dca4e8a34964702942e547b98c4a105c08d87b8963f1e145424b158fea284a01ac0350a623c2c384853d0b921ea4313863104ae180c0b68287161b013c45e4b0b867a36a2583c6951ff649ba582c9eb010e26e256ec07105c92b3e61989ea821f218c18340f980e6043c07c4ab988a63f5a55ac4810142059c1474a8d8c721df45c4426984d2074a4bac01925b117e603583f70446449437784f30bf1121e24387d7249125ae31b8c52920718dca6947938c3e105a388c08101120632191c01917a62ae419140db87de036a233d17d18e627220cdca290622280a060cb591d56307406083a9084e119c402872315561ca4395809725aa066c8c884ba8337025c36786f5004a066c2b68441087a10fc7108337023e1c443c9842f04222c1c0ec47938266327c8068e75264616120cdc09705b615b419b844b0335119e0608427075230745a4815e88b30ce479a4427875230747558b590552240c21392771b2e08845d29373083e41f45ef442785523aac3918aab0e523a1c04b811f083e4284a10918c81832d6460e84591d561e4c4b58427151a0e644818ab50b8a365c6a58221100a1fb45188a4f136624ec233853f0ea203043d3877304ee29344ba8acf03421b5255acb59084e2a341cc8903183a49dc37a87ed2365240e2f389031f692a362138b59051926364d98a0f064230fa233c39924ee2d242e28a31136614fc81f442792d600943c98c1d16b227c44df842714ae119c4c686f50e4603da4c6cc1d14d228f45ac8a730a7e251c22c92770b8a365c2f78cff0e0a18c411582210c0605a44c686d513b22b3c7888a6101ee113c3b9828f06f526361158a6914e6251c4cc818903422d7453080f70e121c52213cc1d1d562d6464d8acf01ee1bd45a48ab5075610a421391a125d125ae5ac83e88f272d641f48e4c88cf30740af445996b21a445678e6e87d33aac60e859f12f2116431e8a8d1b2e179c404846707d24ba49ad85c51f2a282c4b58cfe88cf08849969103088613544c6857b267a1f443c944599d56167c4bc8c1d08ce49dc1cc8d970bde179c110859f08ba11ec31e8ae3211e42244c684590971119e2cf8467183a2b745cb8a0e951b3aac4bc8c1d102a15a493b836f00ee0fa47b08f9520dd0fa61f488150aca118459e43e9867a18f456e8c1d1d56365c4048299151a158c57183e9007a18649589363288e110c065857c87d302bc6b183e902b2564c2be87dd15212b8e2428dc4951b0a6419e908f08ca10f421f8a8d0de25264ac987dd0d9e2d9c105446786922b74571802115be2aac233863d1609119e2338fb4960b17bc8448af308ba423a579c47b222d2b8e60e8f9495bf024c28c4add8bce51ecac88fb509a22cf256bc3a902aa2052567c6350e463952560c5f117312afe31b925e8a330cf428c4abd9f8a2ae6445845a95470cd47074a9b8c6a4eea055ca55147e12ac2c587e901552a66435901a952f1d5c2404a9188864fba543c74720c1286648e8c6285e7390c50c87d105e60d9a50cce430ff229b45698d4105e60d9c1b487d3044600f4620940322e9268e1549064934301ac34693db0836041a4cec12f07620b524cdc45b1652071a072c6331b7203924cccb3d24f5039639680e4864705b419192d9230e03224cbc46b097a111468849959ff61cea4c9c357120e1c624c8c6f71445263681e86188e6705ac0b287329313094c37f42918d960a42340c6cb1f960a463408b61052125f604a8d97101225f24c2c6152185260e0218f9093030a9ca5e497d867649124bcc805270e2aaa4bac815049e365a4b8c59f008d25be8ea92c692db025419d81a3201525a644183068a971b24196854a8ccb198c7cd866492cf18d4a4c866292cb517433149638d8e3d724b0c6b323462574635495f84620e424aec1650d55256e8888a5c92b327948c68a0e92af025c16b44e38fbe138a4aac05b066246fc5df495383260e248864951950e29824a7c9eb061628024a6c7010f49252e11093da925329849308a6891c71d54a6b48d7a6c2)) (q (ReplayFast.packedGroup 6 0x20f45af40ad92da073c4e680ad01560c9452a8d3f144102b64b681cf139a06c445d8a0f0fae19d469f8c111442294c03986b5050a279415380ad107607941dd82ed0312190491c496d9176283c4b68a5318222f724b6c8bb141e25b45108d3f17b925b645d8a0f0fae02b441d87d70c76380c91048e18312052a056c07313ca1f5c49d87470f0e1e24910803d1b4a02b44e689b3203642bc4298eca917756141558bfb0f0e0346068803c91631f8443e48a58fba2be2449c7e115f114d629a87530f4105860b080a501852246059858490ff0e7c54e4851873e0cb49bf8b3303121ca40a54719a172498233aca550fd2283c5fd877d14d9196631c928a8bf727349908a4e8a97294c35a86b30d362f344e68a31149e18cc5904061844608840308d0f007915161cc94de874f537c52b43298e3a478a18aca4d0d2a293a17ac6b90d461abc5188a4f17722932179ca3f161e28c20bcc3a71399052619582a7237e10c40bc814900ae4f3c9a782f68157151418187f905e627341948325144202ac51089b30ff217ea179c54505e6293417a89fb062228846e68e4285eb15141798a4d0a9628fc2c587f909562bc495442f38a8a0c0c17986910d5a1a545188a4f062a27ec1538da5232618ec17a431586220c5451080df13650bce3fc854505e60c4419387e913f626cc5078d4107ea3bd2179c54b147e162c3fc84ab0a8a0abc510865923b6191c2aa823505e519662a283030ff21c1c529829f1c8635041c983e5108210ca089c1130c61152e2a287f90a9627ec1888315144226cc2fdd3ab011d152e2fd8a310a8a0a9c2a58a530d6619d44d986591c6919d62a2896d10fe29340c48dfc8a97151415385fb1462152c52686ad0cea288419389b310fe0624324844b247d19d62a287f90cea23846a046758a8a4eac71a46598a8a0c0c1938315144227ec6e68bbb07be2e0c5268189133e293a2fdc5450ff2390c3f28d410bf6294c32c8a2118ce037c18a89b28cb30aa41818311064e27ec4d983f5162e4e5a2fdc7f91a82390c2a287970bf628844258311064e27ec4d98b17080d17ee7218545060637345dd85fb149915164f2832113660c2c4fd831b14420c0c85f8e3489d720f43968c7d1e6e13f48134387814a10e21c2c3c709010dde8fd82e280eb1fe42c385950b1616645188a3f136611ac7e5923f130618dc72280451a2214043658c00805b1a6c323807507062794225802d0b16166451f923f136500b60c48075070627941bb8a0f070a0e1c3f18a570ff20dbc34d893b27324b242758a3f095632ac229802d0aae0a3c4d9807b10c2120419385f3170913ae154893b05a60b641818077012a26cc0b680c9018613ac09a80a5229e2e444fd44eb89e200aca19863080eb1f8c52b836f00ea27949328189046a0bcc71a837d944209ec4fd82a915ca2d5416c89cd229e263c3a38ae885e7279407187f9127628fc25584530fd2155c08b867481c7161c2ca858b0b3228c451f80e3136501d634d86470fc6295c510837d141e0f94647822d07120e2c34d893b05664e6496484eb00ea1ea463584e10273300c1834075845a1e5c14386ff0f3a22d445b94330872217409a82f301e601d409c81410c5913ae3d18fbf0dfd0d465e987a70cd6141c24041838d96565207dc5950a8901ce1a4840500e64f7452b83bd13f61f6c3f48a55077e0f041dd8c3b03120c6c1b882b711761e5c49d8a9d030603ec20b884d050a27341a88a4d032213ac2fe91a30cb215162a28a3089d72f442758a4e8cb30f6c5ba45458b3204da275c9cd13f61f6c49d883b0a8a45d43a3803d0cda06c44cd81c71b364b24452898d108d0d463cb8183077601dc7588f750d96112c51891a30b2a14fc2fe84990c6220ec17881190e8e2efa0c1c6911d622f3207dc07308160c6c1b882b702221fa452a8349080a4f7452b83bd13f61f6c54e87f3077e0f041dd8c3b031222ec49d80fb1462060c4e68fd512ee3ac47ba84f10d7a11ac3d38a4f147e1d4c32c4183880a01cc1de89fb02da04dea4e89b281f724ec635853f046e1e9c3a3883b0bfa33fc2758265074a0d5c21c88f5120e144c2f18cdd0e3101ce61d81890fd2295418d8371056e22ec1a490990822103c76089cd04fa1fcc54e8183149a18d475887231eea1a4435f86cb149e28c4039885106a101ce088813700e603ec449888f080621ac595418382ba04441b8893b032222c40c18351026e01cc07d84b7112122c63538077063624ec45988b1115a0d5c423864508a6113c51f84b7146201c403c8c61136627ec2d18aa297c312744d948bb94a60d2445d4bdd8fd229525e9c7a70f4608dc272828e977f294c49d84f1051e18c427585c50b6600443d08a3f1462243c5e6490b893a293a45dca0f06e20c6c3cb87e918760adc52a87ef1e3e295c06a89fb077a361c6309099081e3cf40ee90b100e202a414488bb1119035641e80d5080a2a141ffc7db219e0ffc910488582da26ca3b4c409083900b605b82af046a24ec38386a7214a28c40168bdd13f6004c5df8a21070e0994147890b10c200744428da31a5632743f287e30a163f3c0de8768910b00b411a83a5110a1dbc001808b17a52f761b78189065e0b6c03b8bd28bc317844f2858b05662f4e3ff85568bc3288411a90a514620b7449d82af002626cc2c985e1005a) (ReplayFast.packedGroup 6 0x6bc518443589e221cc31740d3805a293c2f08a57086a27ec3f78a0f01a6478a21ac02d149e03742f08a570c3e3e5450787eb0cb22942130c4350862210c130461f805a293c87a8e9081e700b452785fd0bc203cc8f145e1907e459c3eb92a081e717f40168a4f0fba178452b80f329bd178641f8cb887131f7431c81cf250246fc87780b3235e38da079c02d149e20642fe80d30cb227ea069c399005a293c06e89e50616038c244830b0fba18e499e858501420b9c0d8868f0d16034c3b5814f015e0d9c1b482210dc21ba493b878b1b2e4a542d240e38fba18e41dd93f9178a4a02016c0dd13ca24ec0168a5507120e642f08a3f0b16038c1dd83e507be4fe452b89fb0a0a0c2c3f58cdf05c629440e181c501e6181c22d888b0b363b345268e330b8a2b2c66080a881e70eec1cc8db723c1038e0168a550bc228fc1c483990cce03744f280e30f9e1f443f087d90a1e0d9c1b289fb14ae294c07987510d36187c3f5882314a20f5c336806105c2425438985050a6e4ffc9d047139276091a30fc69b14ae1d4465783670b1624ec303860523c62e943368ccf038a273424086930b3629349ba8e330a7e049451886cb0359038e0168a550bc20e2407191e3073220fc4199541150a09b440891251ae1038e2f08a3f0e26294c34d802d14aa162c1c48399069203744f2840512760df452b875101c647843368bad04b6187c526902b1e160d5c462838f180e26cc86089fb07ae333c88683518dfe0d4230fc58b127638cc31a85c51ab618ac3138acb13f604ec29b824681c7295c51f8a530b16199c49d85fd0c0e181430f8a4d1c6618d439185c51522356c565858513f6028418580e28c3f17f43a88a3f0d36162c49d838b11fe28c4238857b0b0a168405089b329a20c84061861d0c3e41043d0450f8a1e210c1cc8d71175236dc561829727ad1c4e0168a550712003c52b83991b6e0d322f0c02d14aa0e245ac8a530cce090452b87510d3619ac23885e1005a295433380c10712090452b8b5901ba27941f4859d0e1e47841dd87130fa215ec58c8157055602d2389cba51b2e434a387c5fd103e15ec2be87e10142337c4fd45e1805a29541c4866723c609065ac8399183a20fc1f28ba9101e365c2f785f1048226821c5c4510b2a1a5429f8c8d1d72065c0cc855509420af42d992408713438c528802d14aa057c1bec83f06f71f645c38b771a710ba6304840311f9086e9ba8286830720fc4408139907e2c9a016ce350ff200b46a040e3848e0b9a016c02d001e294a016c7f901ba2794202869b005a28fc255858b175a038c29e8f090c4e18c43a98755027a0ba42ba40e381ba279434d802d147e04e405587f909561f942c58bad069224ec0718357139a22cc0c1855705663cc410d8d990e21060e49d858b01562eb456587cd056904e61c4870f23b5038e06e89e5005a28fc64787f90956162c2aa855705d2076c5d6869b080a24ec183886300361c4418388d5051e301422b86ff1aca42741bd8c6a80eb1d4c1bd402d81ba279434d80e303b6399c1be838b0eaa1d4c202813907121ff43ff802d149a01d40c1853d0f5218c43138287027a2c320c1c1db0d3602ac49d8307051e1bfc4318b5b18d6007c518925b0306168c4d9413981ba279434d80ab01c6076c733837d07161544202893b056e0ad403b85e1100617142ed886f0a7e28c44878a4d205604e466345e18ea2295c05586f50e0e293431a8b9d186d0e2e05587130bba0e2c37a87070f3223321bec0e303b6399c06e89e501561a6c202837d1e121dec2f087130bba0e2c37a87070f3e233615b8a4d022218d48fb86310b2a28c23bdc3891b8d178634d893b0dfe094c336437d8d361e8c84e86f50e0e28c4175ca4d0c6a47da071ce670692273407189fb03cf0aac90240e3815610140de82e305ce04fc125898e81bb037407181798fb2350206ec0e305d6294c06e808e805b00b466340dd83ce293c0718a5502f227ec06e8a51080a0e4c54d8a4d0fc6267c2f08a5703120df451f45e18e0e267c2f091da85d7038c1758d40874f0e4c15482d905aa0cdc0d442eb81c603745288b1b011d079e06e8a5101c6079c56a82a9011d079e0718d4082f3038c6a080e30fb60e7404740e381ba29441958a53074e295c07182a70fc2079c0d8887d16ba29346fa8a4e81c7037452883a701c618e452b87dd0faa0aa4a6f40e393f60e9c52b80dd14a20cac5298a4f02f21d440718ccf1399038e1d38a5701c629346e68e9081c71dec03b833701ba29441d38a5702f2038c74884271776062432386f505d62eaa3bdc337074e295c1d482d505523a421d3c0dd14a220fc37140dd81ba260a007c7d91082003c542877b22c9003e42087d922d2003a06ec6d901ba0e9c54e43ef90860ea446643a790862ea45ac852c81bb1fac529896d13060ea41d386d914ae1f64542883f101e20d441886f507de1d1c01e8b8d149e004494f8a31139a261406680dc92db1b6453687eb00ae295c3ec83ed107e25b4133883293071b64536496d8752306441f9344874f1b644fd87e1073a2a720bcca4f02f21a6c5294179949e1a54351817914990cae1d48db683cf1f8419581e70c1a0e9a45dc5950a7e4c1ca2d45f9a62620b454282230bf2449459a467580de2fec320c223150901763eb805c815b1f5c02e80ac85db))) (q (q (ReplayFast.packedGroup 6 0x439c7e38a4c81bb019c2ed85dd0ff212ac2e2802d14420e0c05582b700ee0ad449d8265109a05b475f89b280cf019c06e41af97f627ea033c02d14420e0c0558577056a43f411b87f91a82399c3f487e312761d1c3be876d0f06293c52981350e0e1a6c38694b100ce19b485994770872100c44e82651192067484981bd07b903760168a21070602ac87e86f5056e1fe46a08e43127606bc06e83bb07ea0fe48f4840f13f6262c0b28dd9229a2b7428290b30add03760168a2121fa1bd40d787f91a82399c3ec80dc835f399c0d78e428aef00b451083830ff235047338e430156161c2c585950b3228fc51889b30fb2531c1fb878521220adc2fc90228a971a5418d90f3032247ec76683db0c9213a437c45458c76356a18ac0b10f790bd62cc89b30b2a28c42c58a3f05ea273424e8681062913fe1538f212116375a23bc32f054e3c848458dc8877305b467886310bfa0ee2165c59d1f7903567908737058a0dbc0168a210c6e118c331865d0312068c1658691139a0c9423b89b309fe03545298285172a48e40f289fb077606c42bb40d5805a288406a86bb263e27ea23bc02d144218dc39b84630cc6068c4e683250cba16640b6848b14a616c48f286bb0b8a28c452784110c62246c1e0853306450b163e982c5264906e652b8ca514a611dc3e987d1054e27ec0dc89b3091627340d183730a1b255c5b081f686e700b451089b302da16644fd83bd062224ec630841529ca104405080a505060dd4278862f0bfa34620dccca514a613fc0dc89cd034645745b088150cc6118c59641b9805a28841de831112760a149908a4f1b0e2e54623905f036206e41b984f120361d1c71b447794ae14344d9937b139a00b45108477146224b4527891b13f6143e77a922101621854549447794ae1f646528a530d6a00b451083251276165475e853f245a1bd43a388150b8a32043188627147e05940b585fd0a2a20ec30483bb11f2240447d874b084a2c74226875508ee1262286cca514a600b4510893b0b320c9c0b6848b139a068c16c937f25a601dc4fd8a51077a361c63080c902c2539420a81b10146005c13b854b041a1afc3658a4f1462070c3e28d04891700b4510816d0b3224ec8578ecb07760ef442989fb0c5e406c3ed8a8684af1424174422585521f6c19783f521162e4496f82fa83db162c74c802d144224ec0568a4f18863bd40d883bb24424984208840f1ff614140b2816b04ae00a206ac02d144220f411280d4803b324420e801d081a07b220dc095257d0f8e05687db054e33a41cf806f17220f8ca1090a1229e019420d43e390a248ea1a9c02d144201dc04a89b30b3236721a6c815101e44941fb882b0fae49243eb8487087a00f420c8aed07f20dbc81e883a85d70bcc5298633015a0d4c113834d008600fc1d08747102a0bac596435389124f621a6c6330fae4924113823d087a198a186c7d70efa32fc876844324910bce31982ed8fae304444d82ec8577000c18d858b1e322b2c7e682ba85d718cc0168a2117721194518865d245a1afc4e641f78c6e3b120f8c815176208846cb41ef8eda20f438e8c7d06a620cc81383a30f9e2c0473c41af8446325a06eca852121034e17a869505d62732016c0d314aa399c0698a55005a293c06e87e9141e03cc6a0414d8fba1a12079c3e517a1037606e80f30c2e295a079c0d31a2503760698d41005a293c3ee85fd01a6295405580dd13ca101449d80ad150a27ec3c480f30c7e569c7c089cd1462165435c87e912a6283c76c8e0d14a633fc29f91a30bae1774325830710e623548f340f381a629543f4802d149e2a141f680d314aa283c7068e6501d718e411190ed2b1654f408384f527b5034e0168a4f01a61dec075805b1cb103ae0168a4f01a61dec52b80eb03ee056407987ef141e0534072850e829b1afc0a6815900b218cc3bd87dd0732122488495631d6207bc0f8843081e7034c07581f7029a05640a98059005a293c319877b0fba03cc06e8f95141e0e6481e88cf123a09840e98f9f0686122471b8a53061a06bc3c841f7805a293c069877b14ae1f740798619091614ac2868e7d14a628c4a6f8cff07321714719834c81d700b452780d30ef603744f28a4d01d6294c42181f70c321ddc1f189cd0d5e065c11686f526862d6417943e3853e1b0c67b41f7908600b452780d30ef6295c0fb829f0a8a3c5a0fbc02d149e034c3bd80dd13ca27347ca822d141e1bd470e40eb949a00b452780d30ef6295c3ee80dd13ca07dc4e694df20d6294431c83e30c32122c29593b51ab603aa1f1c02d149e03744f28a4d03ee27348358a510c72034c3bd8a570f2e537c1cc87dd07c6054c0a68157207a233c0e9826109121a2c1a1828b0dad07de3cb8a4d005a293c069877b14ae03cc06e89e50ffa1d1c9808639071227ec18587ef141e0e6407181f7029a07e20fbc02d149e18e43cb87dd0c32122406c8d7f276a28c468381f71c2a468a3fec02d149e034c3bd8a570fba1fac52887fd005a293c069877b0d4e295c06e89e50fd629441c489fb0616057c1cc80e31d4e18e43cb87f9080a24ec0a6903d04421f0c0c8819903f21b8493b87ff8b8a365c0028a3e83f312243ee868f1c9607e49b847fd8c72186406c852b0a4628c437587e58dea00423bdd16715091c4e1cc8a9c8c3f065c3e141af9c66) (ReplayFast.packedGroup 6 0xdbc34a92e30312191c0f688850821022e0388329147e162c0338a55055e00b4510893b13f60c440ca815f0aaa15642e285d50bb22b740a8836f059a10442078c7f02da294c045828312d105461948a3f0b1627ec0ca815f0aaa17140338a5502a2205454e86f50e461c742bb8a4c832b01c4003832900ce2954157802d14420eec1de83c5078e256450782a9073e42840c481a3032a052c41e852d20110656507881900ce295436c80650446245c4c585050901057e1948a3f005a28844fd831100e2001c2c5806714aa24ec17280a102be0dbc1cf8f21168a10442078a9d21c613740ae816d02d61b8c4d9883d0676385c0738a531462005c14186ab08a214fc359849f13264b0a0afc9fb065228fc0168a2106220b9405080711032001c0338a5502a2283c54e81b90dc6293441e845114a628c40af87d106e60cec01085a101d9057e1948a3f00e220640338a5513f6054450781b9149a11445188a9d0dc620f4529802d14420c4417282e3000e24ec16c9349257e06244d98af702da028c89b8411149e0dd40e187ae82a30ca451f802d14420c44003858b00ce2954157893b06920aa485092bf034626cc526816d1d32104420a823120b60e42038c007065228fc2c5806714aa00b4510893b14ae057c8f183fd05520e7c850884905aa1e5c38e8303175617142ab8555089606547928071257e068c4d98a4d02da02146788d811d3218c420884150c0a08c40554071805a295c79289fb00ce29548f1871d02be27349908a4f21da05440389420832b0ca451f858b00ce29540af91e3005a295c1fe88490e3a2eac2e28a21000e0e7c15482d5060615542ab8ea7055e24ec196832f139a26cc0b6808519e218c440f84e11f92257c2084007865228fc2c5806714aa00b403b800714ae057c8f183fd10921c746448baa800f01dc1948a3f0b16019c52a802d14420d4c2e285d50bb20f8c4fd83110ab2112c1d88a4d08a20b1c37a82cd102220f45298aaf03121774154819505a6076c19d89b302da032442680068bbb0b1c37a802d00ce295403b83530b8a0ca451f858b14420f8c4fd855908960ec452682cd102220f45298aaf179a0c442ec893b141e2a746c38c61077a3ed48fd8fe501221ebc05189b2859b0e7c790872915390b1e1948a3f00ee162c0168a2107c627ec2ac806714aa0d4c2e2844b076229342288a3106222eac40a8a0f06de0b34163945d1b0e0ef40ca81b10822103c0b68277194626ca1d8c3b11756205454e945d1ee90ec65b087230762048480f8a9c8baf14fc2524195865228fc0168a2107c627ec188807706a617142c5806714aa27340ca85db10220b4c2eb883d0312024452989b3215e1ad4698816d1bb9176e0168a2100ce29541b7839f141e2a745ca86e3107a294a2ebc06714aa20541698fb516c22e644704195939a0ca451f802d14420f8c4fd831100ee0d4c2ec85c500ce295449d82cd068a205440880910dea20f47da8b6114a62f340a58a4d050a34ac8268195188e13c21f1c2a70fb61f5403b802d1442175c4d9832702da0ca451f858b018602843ed82a70bb60cb41f145db80ee00b451085d713660c9c0b68329147e162c06180a1292202b41a985c500ce29544e690bb059a20445c8883d141e122c52945d78bae02b419788588baf1f6c15387d5005a0ca451f858b00ee156431b8a4d08a2527451843e385f60fd431e8a9c86a70ca48898a3e865300b451083290b8a0f8c04a855f13660c9c67885fd06a6028469483e300ce29541948d9702be478c83e822126e50f8e0338a550652365c2f785f107c6057c9e390732b390f8e0338a55065232045268ce914a60f8c5288a9d0dee486485043e380ce29541948d971902175c50782a921424f1c1f18ad5033e0eec2fd89fa8baf1f640338a55065232046748bcd149a00b451085d7136646442cf923f089619240c48eed13f62f1c0508a8118c1175e0338a5519d2294c19485ef1e42365c2e2802d144233c4888848b0bfa28c44e6859d033e150416c432980ce29540168a21233226cc193816d0bae15b42b482d7089616745268329146210fc0128bab102a1ab40af8a9d06de19149628ce9197e105c5298a4f0d9e09dc3cd82850f6627322ebc06714aa025c2eb815f23c60e7c7da45d7812e019c52a87d90bae3ed41638acc8baf019c52a8ce914a600b4510919913660c9c2cc835300ee24ec5288a9d05520e7c61b86530c7629341f18bcd149e15744fd8abb02c2028c1234329949a1bd41948577979a1912194c06714aa33a419440678ff235043ec806687071db43c1884b07f22c7c41a40dd90964c4a033ce4300ce27941548acd1ccd02ae14791bc80e31aec7d340678ff235047338e43015600b45108383056e01dc03385c5095601c428280dd15d200f4111958f0ad90f762ce8568835f1a6c95540dd80e2019c3fd87f91a82399c3a3877d0eda293c46c8a5280e3019c3fd85db0bba00b451087f91a82399c49d80710e8e1df43b68783149e294c09a869b0d561e8a038ce670ff202ac0168a210706350472180dd00e2105c8f4825508722d144fd808d8fb63582038c93b00ce176c2ee83dd060e220c06e85d7005a28841c180ab056e1fe46a08e4302ca05b421c808d04a242c403882e7150a06ba1eec7f900ce12ac2e2802d14420e0c05582b700ee)) (q (ReplayFast.packedGroup 6 0x2ed40398a0f0902013c45788e91156085c26f86dd0e8e1d245fd8a4f039227ec3eb90d5229904663a794d681f7009c52686a7005a288400389e506362ed449d814300ea424c3a38f0b04c901460138a4d0d4e2064033800713ca00b4510831b00e624ec43d891700a2293c07d88470702424c0b582b72962105c59c81190f3e19ac178862c81f70144527893b005a288400389e50636019c52a8027149a2064039887b026e273448b8a51176a1e5c6639399035e112c240813502ca1e0c03a91a31462022c2c3858b0b3228fc4d98e57130a15ac01085ef0a9a2bca045cf8d0c56099408c8c4a80eb001c4f2802d144201cc50785fd0282050c5fd951b13f5014649d802d1442001c4f2831b00ce009c526881900e621ec09b89cd10e223ac48b8a510d4e2ed405687d713f6014403a80fb1462130c2ca8cbf01161bd426f8644826f065c1168cd7056a045c42340fb815a27ec3eb8819005a288400389e500e6019c48b887b14a2009c52686a706362ed449d805100ea28c42ca808b0bfa2f441dd909304ca211ca19844f09d9022e31394672866099203ac6c5226d014600389e5005a288418d893b0a6e14fc29e8a3104ca03648498135078a1202013c819005a288400389e500e6283c0338a55004e1b640f7872310f6245c5298051149e02b4186405180ce2954391863500a2273404580fb00ea14fc51891f70d961b9c51f40fb80ce2954391800713ca00b45108073141e0c6c49d85c5102a0dbc81382b5056e13740c481191d62099436582370506516c51840758d3600b451080750c4e18c413e8165090221ac842408b80ce29542c58595147e1a0451840758d36001c4f2802d14420c6c3d487a710d601d462380fb13f501460338a55000e27940168a2100e6283c18d893b12ee0a1402888150b8a01c41c082650a7a1a7c80d874700ea440c2c58d97147d01c6142869b2962105c59b816b09e22a62028c36f204e105c26e816b04c9009e0338a55000e27940168a2100e6283c5288027149e0144038808b139a04dc529814b907a202a09bc00713ca1a8c92c802d144225dc40c8073141e0c6c49d929f0e922aec14289fb203606c439d82ab0fb60fd429b88cb06022cdc96f8c28811729440138a4f00a2019c52a800713ca00b45108073141e0c6c0748a530d36022a074cca509d61b241b78e38811729440138a4f00a2019c52a800713ca00b4510893b0e922aec993808b147e03a409b86fb0a7a129209bc58b175a18fc15d818c81eb3f342aa40e98362001c4f2802d144201cc507831b0302070c15c89fb29a20cd43e5408b80a2019c52a802d1442001c4f28073141e0c6c04580d5902a0dbc7cc902681171d240338a551a0a00b4510893b0b8a0a4451885950a7e11cc399863080e3019c52a800713ca00b45108073141e24ec01f83a318fa205452985c51b2e049434d8749147e2e44993858b0aaa27ec2ab8fbf195e1c42028c06714aa001c4f2802d144201cc49d86f516c21cb40868a530d361d240d784a515764c9c29e8265115a239c0c284c70db9009e528802d1442001c4f28073141e019c52a82f3015a294c4fd8027139a022c39b873916c2409c03886b31462014406a87870f1237044c540d58fae569c074407180ce29540458b61021a00b4510800713ca01cc5078737204e1bd452882f314a602b44fd8027139a1afc319831b127601c46ec828301aa06c40e682e7229a04fc1dd84f10f421d1c074cafb06d203f4243803c81ab1f5c345868716121d1c09a84f10f41022e528802d1442001c4f28073141e019c52a82f314a602b44fd8027139a1afc319831b0cba197c0c481a1056a0bac1b7834d1e0a2052038ca51005a288400389e500e6283c0338a5505e6294c05689fb004e273435f8633063601c437a86db0cbe1e9c0c481a10a7e0ad41758a3106de0d340d6407194a2019c52a82f314a602b44fd8027139a1afc31987d70f4631ac3a38b891461009e00389e5005a288418d893b12ee1ad41428c47004e1b6c3a78d2b245213c2013c02d14420a1435a800713ca0c6c49d901b192648b43dc86f514622ee45a591c5147d001e0338a55005a2884003807101162734192813714a60a1406a86b513f6009c15490a1031207940de8a4f083203544fd808b139a00b4510813714a60a1419286b500ce29540038027214206240f281bd149e01c452694210296191c31c877d0e79009e038808b139a03544fd85db005a288409b8a53050a0c9440c800700ce29545078a9d0372361c63083bd0916246c0d880a1082a26cc527815d0fae18e43be81e11c5e1a1c01380e881ab04dc52980711032019c52a80f5149a25ac50780d5037104de038832900ce295441e86e3215614b454e40f581ea26cc31f802d1442022c4e68071000e019c52a848b1d96283c1b790a1284201ba07ac08b139a01c40568a4f0d460a9c0168a21065228fc1928007065e4c0c16a818906de07b4323408b80e2001c1948a3f00ce29540168a211276022c15387db015a4b8c19692a9149e062416a8a4d0d2a0e7c3248453141e2a74371883d14a62bdc09b83bb069e0f0417d82f9014206c4336818701ea21aa09bc02d1442022c1948a3f000e4aa452692e3031232345188151064e04da0a8c02d144201c404580ad149e0ca451f800725522934153832d05aa) (q (ReplayFast.packedGroup 6 0x3a2c5258147191e190c516424d849a01ac5a0930f0e4e0db2126c06b01a61f8c26c85c10b8a2d0431e930f239e05643798e1f044640e4525803d28061552069c4d901a6170207dd28d0a5618f4110932d049a0da481e91c681a7136431e806b261e08a40698b410c1e4f341118f2326c61bcc7c780fb06d108a626c863d00d64c3c080810301fe08a41d040ff8206040426c863d01fe55349b18045099600f21d0ca7100d6136431e930f14ea297ca8983a11246112c27e8645008a1bd499643a188e2122447f8a6681a701ac9878b7907423a2c06985e512950e865bc806b261e18f426c8b4107424fe49e6822326c614049ed43a1968218f403583a1218e12c4a6743a19a8229d493f805b261e4f3431e8cd886e7088c1f88d6a86b3168c4cb4329937e0ca4503834d99e611146ad432994ea0ca45398b59145a26fc188834d14c20d644f8837300ee024c66b82b9056e2e644ec818906de2d2440a8d9700ce478a1b9ca75065229cc4df8ebf158229d44df8ebf1b2e167c7e1908f08824f948f14359869a29841549199247e0e7c20d85e7089642f473f92c4869b0d341a7c39f0ca50d365ac8a2d062227c41a680771f520d4a1a6c465211d0ca64df859f14ea1e5c1a6834f13e24b6c1948a61019e0e641f48a6f06a63f0c3f8800686a701dc0498b61102a158c575434fa756033a1a6c0b10fc244c4067432993e218fc3cb89bf14ea0ca42f380cf07d2478a194c59f1d7e159403b809308960adca3c92ba861b320440843058b8e333217dc1dd11710be63bd85e085eb20c492a8a8485e745fc51c402780d6009a175d59b14450b262a0847b22c22c62163c2c91599056e0ad8782857705ac4ae429ba67a4584933424f8d62119c8bf853f0f4e4b0437b952080eb273c4da8075146508de31c822321da3354ac5421783a638da0fec5c7143d07be134923706d107b60f68f40837311840dc804483db20246ea8d9683731f4c9f2419584420d941b487d3265a2adc22181fc831b1bac54a84cf1c8a01120c2c50109e61bba0c0c9df13c248b44e040fb8f0641fa069d3f92a06135c2f28e8b0b86412c11091cf06d61f4c49040758b2e25d2039c6ab060a105ca72837f0051019e1d0822101f500b66cb8ca6800f00b4510806714aa001c4f280730636283c01391e300ea161c2c585950b320bd451f8a3113663d044248979157e29346758197139a1b341ac4075804e478c0338a55000e27940168a2100e6283c18d8075149a1c8c069884924ee2c941b78c25204d050e0c48f7481a7009c8f1802d1442001c4f28073141e01d4526806714aa18d418d80d306de409c15a81891d623dd427e843f1ca2405a069c02723c600b4510800713ca01cc5078075149a034c110806714aa1c8c31a8b251c6617146cb8a3f130e155448e844b0d921972069c06714aa009c8f187230c6a001c4f2802d14420c6c37886ed087e3dd432e8189056a0dbc59287ad109101d60168a21000e27940338a55004e478c0398a0f1276057c03a884901a606440a181811e8228fa0c0c191000a05462e29276828700b4013884923c6019c52a800713ca28840398a0f0e562b1c408802d1442001c4f2806714aa057c49d87fe81a700b4013884914a6288400389e500ce295418d8cfd056901d60168a21000e27940338a5502be01d4518802723c601cc507871d02a2137474c9027147e20546cb82210286167400389e500ce29540168a210636009c8f1871d19d61a5c0698a4e8287009c8f1802d1442001c4f28073141e08840338a550e3a06240cb814282bf0c6c82441518f2e01d4518802d1442001c4f2831b00ce009c52b80ad0fd624ec37c8037045a23c447b89cd030226cc0a8815e830305b432b85e30839057e0168a21000e279418d802714ae02b449d82650f2e28c40af81810156336c21c4181804e295c30288230ec2242a0afc02d02be52744fd415f800e27940168a2106364ca44854151a93a3c92056c38121260adc40f83da80eb009c52b87eb23c6019c52a800713ca00b45108073141e0c6c49d8051147e3d0442487970e3a02b4225844f21f6365c0a8822b00e9054601391e3005a288400389e500e6283c0338a551276295c3f58051147e0c6c7a088490e3a02b422590fb1b2e088440486ad0c8e08b40c48143939a03ee14d824e815b00b401391e300ce295449d8a21000e279452b87eb00a228fc0398a0f1e8221243cb86ad06361924322819900ea50cc29c91c30c4e12644d984710b3e1c3a03ac6f90e2e424c0b58907079a0f2c7b1804e80a31ab45d68e99182e11446468d81046e19bc0cb85b30df2218429f92a6804f00b4510800713ca01cc507802714a6019c0a58a54804f009c526800713ca00b4510831b00e624ec5da86a700a2313c37b844b155e064408c807502860544132803711b6057c2ae80fb08721d240b28a4f0c5e02b43ce8c4713f5057e2c5859508a9054600389e520d627340168a21189e1a9c785853d2866113c3a48e6b14622f845274143800e27940168a2106360e0478c82b7147e01dc1ed85870ad503ee45688e7042e530c36e4075805a288400389e5004e293435380510dee04645578191189e2ed4039814300ea03ec3a388ad11ce085c26f86dc8287009c52686a7005a288400389e500a21bdc8dd85fd02322abc0c8906b189e) (ReplayFast.packedGroup 6 0x1a0dcc7f1144d05e63f6800682e320f420383fe82af1f84058833505f9053e3f792ef10450536058921c828f18e40a640ff83660f9c5a840fd85d618c2075cc1f293a31d206eca85105a38a206bc54f011d034e574822301d5023e9f880d3000e350404787e701ba1d1c3c1877d0eda0fe45338ad30d36035c15587db1be2034c6a080dd0f0602cc06b40f383e608043e540d781a6001c3f38d4101ba1df4047878307f218f406b8a5f017e299c3a38a0501e6051c1548b7f06ca03f4110804508c6198c0d180fe828f03cc06980070fce350406e877d011e1e0c31e80d714be02fc4f78147089610fc22f846508c64cb451d8ca1008a19bc2c780fd137a05c42aa85590b8a01dc099414781e6034c00387e71a8203743be808f14ce1db4569869b01f503fe4c789d681f71e0c1fc863d0f0a1d1c3358471089244ec374814f06d103ce069808f000e1f9c502836f1a8203743c2877d03b218f406b8a5f14ce1db43a380fb13de03fc0798147209644844c7910d13ae06243658878828f18f426793e881e7034c00387e701f603fc04780dd1a8218f43be8a670eda2b4c34d8747028e03cc825414781a6001c3f389ef06de350406e87850efa07645028a670eda2b4c34d87830e8e44844c7910d0cd6275c0c4847126ee02bc89d40ff81a6001c3f3863d01ae297c225845f08ca28ec65084ab19e903ee06980070fce023c06e8d410c7a035c52f877d14ce1db4569869b0e8e36f423180f3899e34ba06bc0d3011e350406e878301ae1b8407d926301e503ee06e86df0dea082c06980070fce35043be8a670eda2b4c34d8e230f15035e06b80d31a820374079c20b028d035e06b80d31a820374105808f0f060fe40a7836906ce1ba4079844881af034c6a080dd0eda1df431f820b01ae1b440ed80070fce299c569808f0f0604d43a389450fea344c1b780fb01fe06e40509261038607141728157080a412c1c983d909ba27bc4638237097d055e0698d4101ba023c3c183f902ae424406981788373034c6a087d9037108de34d9261056e44340e2807d03320d420dcc0d31a820374047878307f208dc82581b9106a10ac0ad835b22b108de0698d4101ba0e0c04741b981a6350458f80dc81ff034c00387e7011e281415580fe81f7034c6a080dd0eda1df431f86d1011e1e0c1fc80070fce06e450282ab0fb647240a780fa8417034c00387e71a8203743be8a670eda2b4c34d874708e23c4a0dcc311061628ac1c989ee81af034c6a080d7186d051e3c2913a81ff034c00387e71a8203743be8a67011e1e0c1fc8a0501fe034c6a080070fce281406e80b30f0503ee06980070fce350406e877d14ce1db4569869b011e1d1c18180fb140a30f43e540ff8e8e1f6c38c40d781ae1e2c079c0d3000e1f9c04782a913de112c6a080dd0efa299c3b68ad30f0604d43c28747128a2c7c89d8d53015e26f43378a490b3a06e451d810d0ee5035e0698d4101ba023c3c183f90dd2035c1b28369207a1f449c540d7899e0374374863f01a6001c3f38d410efa299c3b687830f0a1d1c047836f209636f4515912113de3a0c18d926103620ad497e80d724c644ea06bc20b041a1f44155834101ae2c7c2c240dd81a6350404780f301ba18f432086ec81e718f407940fb86220c2c5158b5513dd03ce06980f3105e3502079c0dd0dda034c04786eb044635041fc80eb89aa00f206ec0d31a82001c3f380eb017e023c06e80f30bfa1c6c1f287d715a61c9478a8a85044608dc89293db1f0219540908a3b0ada12ac67f40dd81a63504075871b01ba023a075c6f501a6023c6a080fb01d61f6c1fa8bfb1af2034c6a087db011e0aac00387e7073a4ebc5fe8a8481d7034c00387e701f61bd4502814701fe2b4c06980070fce297c3fa808f1a824c4c574803d0446212c4d1840501d627bc9d78a6706160a4c13a81b124c20b9c171813f0495051e07d80d301fe350402d87d9084103fe069808f1a820f9404780dd1a8103ee38f80d3000e1f9c37a808f1a8203ec5fd80ff06e62a1207fd3af1b7a19d207dc0d3000e1f9c0478d41140a03ec3eb8e0d0c7228ac18880ff13ae42342b381b101a6350417183bb150a2f4207fc0d3000e1f9c0478d411c1a1f5c38f8a5f0dea076c35793af1c420aa46de8cef194219147b886c1151903ee06980070fce28143cb8a5f1a261b6453380fb01fe0c4c0de8d8d24c2144c12f876712220b9c09f804e81ff034c00387e710d21e5c0478d411a261b644eb80ff14560f141e381471b1a498428982298ece069e2128912828f034c0478d41077606c40a340fb81a6001c3f38a67140a21a40478d412642275c07d80ff14560c4417280a1034e0fdc1fc9212834f034c0478d41028f1f64405883b0f76522c54240ff90820f941cb829f26da2b6207dc0d3000e1f9c502808f1a8206c49bc81d92aa62c6c1db8a2a81a701ac98780d30206040426c80fb01fe16ec0a392510179051e31e928d29f503fe03580fb261e034c08085b51a4a21a405e40fb8b4e01ac98780d301fe03ec26c863d020604043f182291bda349437a886915a6544c322844b089239b4238803d11fe088cac58a6681f7297c3f187f681a701ac98784d901a617043f180fb1d1640e40a340fb9682136407d414780d6034c3f184d90b82069c530930f049a0aa44f889470b8a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x27b404789e9004e14140d793350dea07c44f1858b0b8e1c120f8c7d9049a1674813857b163e07c22dbc47511be239425f8c05084916d64c2824d0b3a4cd4813802d0e5607c22d3c4390b2f211c63545898fb226142ce9221005a20ec3958a85043e325a28dc58516322f6c2fe89e1291e269a105c577041505c641e851b02e102fe0138589017d12a63ae8b2a8303197433186cb123902fe2bb89df13da29f44f4892f004e12a44f085950a7e06040c68747181602fc2cb85fd19fe18bc2e3816d13c6167c4d345978c6a1bb437587d9107610fc0699424831b14fc2ca901b0f421e9c13e818d08e606d4301845b10c614bc15d816d1f7e4a9a297c631241a13062e686aa831b14fc3d3827d26ea406c2ca849f09323efc843852e830329f42bb89df13da12a44f085950a7e009c0c081db0982127c24c818d26ea1e9c7df908704fa14be8d186310c0617fc2e6802a831b009c4f68a7d13d2130468289eb017e18d43a391950319130601384a913c227a453e857713be27b43ec847108e6130460580bf0319130629f8595125e1e9c0da85fd0af506d629f862f1db60aea0c6c181004e12a44f089ed0fb21d1c6058a9528c615ec2fe8cff031a32c20c0c4a913c215dc4ef89ed0a7e27040da81811d7a1d1c60586f5152912a62608a7d0aee277c4f684a90a5e008c4e0801700ce27a464e87d9037a276c0588dca8a5f005c013857700ce277c01089a718d205b406380c9014201dc16589e30b8e33c42fe8d288953130400b857713be019c2c384a90b2e00844d3816d018e02842bb89df004e1f642ce89e30b8e33c42fe85848983009c2bb89df0b4e13042c385970d9616842ce89a713c605b42e386310a5e2a222cbc57713be27b44e082850b0e009c2d3892f103216842ce81b502e6269c1a389e30a6e0b74857891f1ada214c4ee88cb21b21f2a260c0270b4e13040da852f197902fe3f380be836b27042bb89df13da29f4695901b0dea1d1c60586350dda06d448e8f75109513062bb89df004e1b2c7d784c10a5e13e47ad89e30b16171c31885971e99169e225846b13c6162c618459788f6400a2c7c56713d5162606b8cb68aef023c27289dd07ca20fc34688351066009c3f88b1f13d515c60d88b6a8acf1fc401344e58fea009a137c7a309ca1e9a018cc4304de3bd2017c031005d063631e818c83ff1f440ff4421891210822aec7db16c50a8e1ef82a28593167416443ff9e720ffa1f3c78707cd153e3ee8aee8a831f449f545358c6a4d02296c7dd23dd0d6e41f835a867f1f7419f45278fb22e3a290c03f2a99144e2d385f48213169c08441078b4e041a085c5a70215136e2d384da800f170400344ff8b7a001a269c4d3000d13ae2f6800689c316dc00344df8b72001a26cc5b5000d040608080068207040c00344d78bce001a268c5eb000d132e3078006898f135c00344c38c16001a258c4d9000d12ae2688006891718ec3ee93e0805f00bc42d41ff8fa607fa000c001104d121e7268c86890b1d0c15b44558b4237a20fcc63b03f1002e0058bd2884318f4548441ba2aa217220cc5510b110a8e19982a2880f307c99542c9955a0b221ffc49d12290ff673f8e52844b1b246cf406b80d60892187c69d0a690586187816087cf016c243421980862662004c0090e2106d63ec81b4840b1ae410c404b840a012a1f1c00b0f990c5e365831681df1b14077400d801a1eba1ecc00b0edd0ec6021959c85eb1f6417a43a1865e13fa1cec63d15c50e0e2d18ade86e70aac9fa436d8b3a3f4a1adc3a922dd0d463ec94a4868309c49e4433f8c724a0217ec6cb11410bde19b8c50859b1af439842758b8e3602073c33501cd05c669f8170849b17bc19f424b8c661482100c2cd011d05e6371808e80cf3a5453c830304160c6c19089ad00ce039c51241598fde2822073c0b10401019e105831b14f2019c125820b06360c844d68e9514f205e40ab406784160c6c19089ad1d2a29e418180670fc208dc1558baf02b239da033c0e704160c6c74a8a79027a28ac0b89381046e1fac513871d0fda001c6f68ac928ca019a09ec7f9011d039e105831b049a28742ca86a1064226b474a81db14f228a429f87e10162039c2fe8ee90b0a287c2388443093e006c431889904ea18c409e8bad02dd09d62e281fd029f16ec00340e794f2082c18d8321135a093450e8a29016214fc2ca86a11d2a0c0c8d18cff02ba17140a784710886127c00b8cb501ce167c2b88e1903fa16fc003414f84160c6c1268a1d1452165435091a31d2a076c190893519fe045412f813b0cce26b453c8cf302f207f40ab8007055601ac0a7425f8a7e05bc44b889910c6006c6b284a10aea2bd43aa8ba2849b082c18d8321135a3a54a4e8a7884970aac11bd22f1411053e0a793808417277c19389a71d2a29e4a4e89e104163a5453c81b10606277c19389a70162080494386a1151e05e20acc1590a4d05e674a8a79039602c43f08585150a4f340bc938084170c0c53c8e9513be0c9c4d380b113c21f840ab82f70556082c11b897f0dca0fec909423794f20aac3e989e106063a544ef8327134e02c410092870d4211c4242844324424e0463b89eb183639d2105c30314f23a544ef8327134e02c410092870d421f843a391cf21b908063f081cf220a0bdc3e984891c6e473c2c241f38b86) (ReplayFast.packedGroup 6 0x9c436681fb053e24943e388430a8e152450280ef008a4de40bb8431072e48d2094ca791d26184c13883030d9a008414f8213267646847418de52aa204a2138c1fb0d9a0a7c13884f70eea03ba094c12903f6008414f86cd0426062471f854701de27fc9bc8a0517b239845d89234825307ec14f8797080a3e145ea843b00924de40ba87768077184c749802114f20c0c284829f0d9a07ec42080db17c6084c5598def0076463c094872d2aa114260478a790c2614240ae93bf1d26182c99d93550bc227e460e8567129d17860138a790b16171c31585fd06b217844ff460b82ee0bf4365863703591426013850900ee182c89c92f48c17023c7498a790606531c126829307da2cf421845099d260c0c2d08e0e86b3184c2d08e930042123449889db0606162c815860b06b218c4284853d0aae022442280370f322394306c4750cd50d662c5861306060d62305c58b0c560d660ae8d5c84f7040400340bd8fd629844f880bd019e249c1d48189155a09ec8b1431f855e0c7c607429186b2023c148890f0c6e11ac365866103122a0c03b82b90c150d661ac808f0522243c365846b0c6e2a0c7c5861300ce233c54e460b817e4ff21acc6cb00420d62304d11b14e50d0641f8d3f07d60bd41a092268bf718cc35f8a8b087a19720a9d1770fae009c2f885ef10120f9c0fb8465266a136c48e83691a5a041c0a9883a8bf318cc35d8bf90cb917d626c88150c6e541481345ed8d9217b408086371206197411284fd029d17b6364890303e50d8e1b187cf1eda197c331810309c21b2c21e92f300790d8e1b187d319f10d8e3ea866306c610fc0f945eba02e203c26890268bcf18dc5c545e58c6e39522eec6330d7e38aa2dfc4eb0b7d176ea4885bc8b833e2c7e3436587be0d949c1957f086516fe26880448b7b4a8c9c793a28b4f015c9d1804a8aef0e7c8c68b7129220b5416c832d2841147e3ee8c348633021c18c904319a1140e421941087ff1b041ff448f879e028490844478996130c01e43fb81660f3a1d7c80f101a134459e426d8bb22342103c14f267e001a068c5a3170100a60b58165005101d63f88a6280bb01742bb80bf00ea0fec0688e71040e09b48c68a9c86ab01ec006420781a239c43ed83fb22e620ec419883f0bfa00c401186d1054e1f5422284470882081c2c391cb1c99081e2cb86f5040e20542e28d210b7618aa103c5970dea0dbc79088090f6a140c2dd8b7a81a31f6c1fd91730dea391c293884b0c1a18f484140758aee017405f808f150a1bd43ed80271a7e39c42d387470f1e1414294851f0a4a0d5406882070af6161405080751b2e3d2c230850280eb0bcc726859714ee1bd41538043075e3d2c2df85c50abe0b640c486a50cd601d42dd8649091e18c2068c0d10b2e29dc60f8b310b8212342e185bb0b7a483c2ed8a6b13761c042e386312272021405545db8dee298c03f866a8b871fc452d45c181a20bcc13a84010b8e4ce21aaca770dea3bd40588c431dd22a4c41581b101a20bcc40685c51b020d522d3ca851ce2169a2dfc32d054e20549bf82d5133a067c6cb809a8b7b43c419386f7137516ee7be86f70b7305b44dd45a797f62a722cbca291322289a2bbc171011d146e23f858482e749e44ea86b9147101760b9885700b9082e3ed8cac81a3386c523405d817e0a9c3ed805d201e20ec68580d082e7348c05fc0bf0416278428d857700ce1b1424191f313b605cc31d828b0b1f028405782e7228e41c228dc027196e02fc105913713c113062ca853f28ce1302105c027041632da260c9610e9a004225bc5c909810b8637e86fb02d61ccc1478bb284171654246857700ce277c05f8667125e009c40c86d901ae27b429f820b10961fe417085fd0c0617fc5e883bb0a361bd47fd84b713c6171c13a8fd90c6205ac4c944b7817e18e4958877d01ae15dc61b84b70b8a25c48ad451ba8b6004413e87be896f1bb440a92b1209d0b862bb80d70416212c4ef89ed017e1df40138cff234617142e3816d13c6269c2cf8979152a1592105d0eb017d07c682f8596836b14fc2ca91a3036a519c0b285a6817f163c06b89ed017e279c2bb89df041627a434a892f004e1fd44ee81f1031a165429f87470ea61f6417080a11ac216e44ed85fd0b9606d4a33859685c3163c06b89ed017e279c2bb89df004e27a40f887d904ea278c4978695031a1d543a9853f0b2a123428d84710a76127c17085fd0b5234a42cf915a85c314fc2ca91a3036a519c0b28c6b0e1600aa0f8c5bb03e21d1c17041f1817e279c4f4869503e219aa170c9e1004e1fd44ee858f01ae27b405f89e70416023c4f48695125e1d4c3aa85bd0bfa180c5fd845b0b6a07c44ed89e30ce20b840e1913915ba12da2dec9e1004e1fd44ee858f01ae27b44f487550ea615dc4ef808f004e16d44f191390b16171c6b68cd3157916ee4f080270fea27742c780d713da02fc4f3857713be023c3fc86d913d21a5440c81f10cd652fc3a387530b6a278c89c85c70b72162c2aa84531ada17f44358403111e23a407c84c88b73009c10587d90fea277441d8bfb07760b944ed41f1804e1fd44ee89e10b7211c4047858f01ae27b405f89e713d215dc4ef892f00fe278c2ce8985266a00b439581f080ff1a5489c858b1ada11d42db88e511ba01fc2128847273116e6238858f01ae)) (q (ReplayFast.packedGroup 6 0x154441187eb051a04045b08fb5008a3c9c3ad822b154229ac35389412ae6468c67f8115286613de2f183a511e913363f684d30401130e26193f88403135c40c8849102220341b78201051a019c26688651f5a4ff2269c28d09734fe41f084d7088e134c0a744ad8c661af42418d56891b12ac3784393872607ec87693f9007a040c5bf417589622b42069c6ed01a61baa06dc17501b510ee097842e886718f4947839a885f168401091ec87cb12ac637439b84424cb49fc84e127b50e5e2ec85d5071e0e9446143838baa3efc2ad43598c663532185c2230f0a1bb216fccaf0cda19ac0e287c4859b1d6454b41fb8c721dfc0fd410f821e1baa158c471182909c63f684ea82771fb4268410f8956011201dc10f00760c2c05f89f1027629e43f789dd056227bc1cc881502a31fb426b412984e20122087c03b06160b349df92f51d2602fc4f8813b0c26043c09487471ea23d4c31c86eb093a051c21f84710cba3052094c15100760c2c15889ef017e27c416693bf0fde277497a810f02761fb41c182df09d6097c09442df94f200ec1858e93017e27c43f789dd073204ec181835905be01121c1c0bf062d0b7e99d8a7900760c2c74980bf13e21fbc4ee83990276184c181829905be4ea440a85c51b010d6640a84d1008a0a64a2385dd26f233b20a8c03b06160b3415889ef017e27c43f789dd021e054218bc4d124ed054653c83031d26184c09d803b06164bd42c58399101e10bc0ae80bf277e0b7c9d4853f02a218c216fc021093a08442b889e8821f00ec18582b113de0b3497a93bf00760c2c05f89f114f21fbc4ee8399021e3d4c01d830b021e27a43488e93017e27c40ed8a79080a0b7c5cf88230c0e2dac33581c508b6013c58e88bd08ea086e29f821b2139043e2c586911d2600ec185892f0c2602dc0ed86bf0d8a4cec9d484511d32305c29f84a126d21c2c087801a85bf00ec185892f1d2602fc4f88613016e29e418182df16d627a435f86c52676032c9d442cd9d2600ec1858a790606023c14f80bf13e221d464a42b180760c2c33b409f853e2e64421809e8277023c09d803b06162aac15882cd09d6097c4ee42cd817e3d52158c0bf19c1097e08084b1000d04f601084fb059904ee01d830b017e33ec4a740db815e16841cd409f875a2c2a01dca791d26184c04f803b14060a7c364813b140e009c42080db027a1cb45b4413d90820a7c8c78cc9283104ee047809f0076280c53c84051f0a1cb4078c7ed075d00ee04f803b27521e5c09d92db0fd6253c3f18a050e4603c467f87ef0b8a49dc4f940f1813e29e420289db064200ec9d480f10f2e04ec96d87e3140a1fac4a787ed0a7e165431f861312623a4c2fe83e925ea097c2e284eb09a218c409e8045022208fca31425f9c66053c2558b3c827b181c5cf87eb0a7e1654359863102de15d444a875910ce4dd44c984e919e904ee047802700764ea44ed853f0b2a1acc04f8321126229e42028139030620fc2e292f519fe18c47ec85fd0c062eb46a788730e8e4dd2078c09f011e00ec9d486b313b60c844988e9303b629e420285950a7e03c467f91a30b8a045409d816f04be04e444c89ff25b6218c35f86330fd6006c4a784a10e464742078c3bb0bfa207c50387d90c21027e04f808e81970eec078409f8ff200ec9d480cb13b6165404f92db2676184c4988a790fd6253c1f4805125e903c629f85950d5a101440f8cff2346057408a813b086209dc3d487a70e161c243ac8434813f027c01d93a9267629e4013813d140a20fc13a89f928e21fc44a740cb813e184c7498a7906060a7c0658a071082036c585843307ca0fb44f9803d0ef24bc40138c5717322d6496884f90a25032e3098303013e29e4749829f0196315c04740ef8956053a065d33b00764ea42ca85c50196057431586010b8a00ec9d4808f09ae360497a40cb8606027c53c8e93053e10ec421808e813f023c53c839900b727cc3fa87ef1f8101561d681ac8077015401d92db14f21fbc3f189f30732281202ac0ef277e184c01d92db1d26008424e85a113fe1a6c3a8954300b60154225866b08e2032c25c405581de00ec3098e93093a4efc53c809f02ea05dc4ff92db0ea20154aa182b101e227e2158c6131d2612744ff80ef277e29e404f817502ee00ec96d875100aa4cec34d89db0b1619241588558819712b42a6405b81de00ec3098e93093a4efc53c809f02ea05dc4ff92db0ea2015499d869b0b42008423f805b09722f5c28e857d0196423c97a87ed06b217140a7405b81de00ec3098e93093a4efc53c809f02ea05dc4ff92db0ea20154aa1844b00b603c61f4936480b729e4309809f02ee00ec96d8e93093a27fc07793bf02ea1d4402a805b008a08ac282933b0d36123449892f506b216cc7d9866a80b711fc02d86130b423a4c0108543097210fc27e87ed088e053a02ac69b0c261684749802114f20c0c365831720060154238803d05262d34108409f8076550c1c186131d26008418185a101e2027c077803b25b6184c53c83e902510e0e3098e93072e127401d861314f23a4c1c180ef277e4b6c99d8021060627fcaa18fb911fe13ac23885a101e23864003843f17ae12e21cbc03b25b61fb43f587e3129e28142758e3283f7131c37541298fd6253a077c6131d2604a41818a7901de1cb404740ef85fa) (ReplayFast.packedGroup 6 0x2a74560856309ae025c12680450b3a0aa483e896f19de1b3423d836d0a8e136c01e8449085a1f3c2bd406f812e01669348b991029015e2ac8baa80973dac103401580de365c02c872b009615c402580591ce20054181806f1c9a32040258ce91cde20e42f8817f004a01646cb872b1796135c2e2817d02161f4c08481ff0d9e02d402b81350c2e07641068491068a523416d8189047a1a94376874727a62004382853f01fa418c21c818d199e22d410d420d90321b6413b823b0de21bb421f87471056056c2b580a103d60b94a49820d143a3184505420d841a28a484e903a841b31848888a16816b1f4c05a878328a2484a0ffc7d30efa12246c5821f03fd00560378c81009633a47378e4d004a01646cb872b0b8a157c31e8c5d041a1f6461b82c71c620b0c238844309121bac3678747299600549e9853f0c9a302407e404b80de365c02c85f109ae093c04a804b05df1fb4135404b855208841d8804b020d093e02c942700de016412785f11c9a2f2c4248c811b2e135c2e2830302fa042c731805d00ae04d417787ed107228f451689bf140e29a450d8cf123864ca42ff885509010bbe3b5848903fd093e02c863d27aa01bc2af80771c9a320426b85c50606067c06487ed29fa18aa02ec63d24a239e46c584d5043e00f202cc06f05de016404a8d970be2135c54e83b106464f1a02cc06f19020bbc6748e6f0b8a0abc02c824f054e017416c81890c8e26d4511895b1465093e02c824f00dd0b3e50e8a271452165c1674059860601bc64082ef19d239bc6cb85c5055e01dc2af8059054e0174a37820b08ce175c72683951cd226bc29f89ba872b33c46ce85fd04030284694405985de1f64037855f298232046748e6f004a17bc6cb84d70b8a0834718847100b21b3c100948d27a64ecc682853f136e470c512420d99d232042f88d9709ae0aa4554907d072a33bc36781d9041a08ec951918d06470fe408342ef80de135c168c7ed09990a9654e87e10abe0a9c2f884d720fa0b4c222857b0b0248ac177810716fd093e0be8a9c80b319fc26d80590a4635a20becc810bde05f46cb419f8fba122471840c99c9a20e430086030bfe2f045168a61137e281c534816d2386030c06480a3092a091c6c6410b82160b620bec2a9257a042e0cf8e0a80df01bc12791991ce2009c7da809708c215b421e85052276015c0be810b0265093e037881517961c74424406f86060b4467482d710222054a2f8e6f0dea0a9415389810fb6082c61b84410ada159403b806f06465484307864703124dfc1698549105a15cc18081b10c2228a45128749049d18467268487157626ec51c89d502da2faa2a4c2d7054e33a4737830300ee30dc3ed861123ad0c8e03b86f51cde260472682a7041630dc3ed82dd004e17f430185ff0a92119c19184710b0a184471082d288cf28dc51395a514d50c8e1918a291a0a2892191c32308ce34148a48ebd13a10c8e4dd8a39142e0c8c4ea46119c9a1f6c05082ef10761d1c2338a291b3a26ea2a4c07713024dfc0c484450c8e16144da82eb286d01be037854915f50a961528a9c8c1f28cc52e82eb2345175e50e8a29059f175c51242a585a20b5c674945f102a0aa48cc8c37004a18ec22086cf0ada15241528e2119dd0a9615282cf2aa915260138057020e4e3a152c2a523610c363f680ce85a30b44408881510921bd42a48b990f6e1eac225843f2966254454e87ed04f50b4618682d1109115262b680970a9115364c0946f00460a9c4c2820b0a9a1b4465445e19e420e7c39b846d0c6e25942b64571a47e167c21f843d1d1e0d422a1c5fd0b0a1416806902f01691186154863d186d0d3e4c28aa9266a2a14918944e85af320416b8637069e025c5b08f4b102a11b44b242d18e5a32047a582d70c6e2054020804305a239ea181c505054e118418180270fb62b343f890f086c3494475a43038a8611841b083030bde0104282839f247615664088549973221222a1c46128a60c9c11b4461860617bc04a84610ad91476516832513b10c0e28282a706063c844c082d505a6025c022819f06c1141687b9191150113d61cf917889bf1d4c59544cd8fe229ba261cb5902a2206437a935c88e70d642ee846d1b2e4a721e9ce070cc50e16301848086370f141c242ff8636424c17f42fb804e0f4c17d944c87a728d451982f31d710bee17d8a6314b21bdc1e942fb9c9a29dc29f8499094220e40c684730e9249ac3aa81b51efa4ecc3248eb90c0648342e694b9005508060cf9191004a1f647188445186e0b0ca65412d8e7e01146cb8569025a2052090c04300823ed4555863907320f9205dc7ed040202ec1cc828c81771fb410084d7102a048427a828d0176097ca7f8bb91b42130c26b881505f6137c22e8c2685f7001c581836884bf135c08a40bb82420a343f684d7102a08042a884cd0176045612f8fb481771fac41186f5080a53fcab98a6b12824f8c7648667173e1acc8d18cff0f52057408a827708620c0c05d8545140102ee35987590c960b9417182cd0aea02ec17d88d309422abc57a887682431fb426b88150bfa053c27f81210a3a14145b0451d89ae13fc0a782011b4210fc58185650ada167c2698f8b231a0a32090c4d71f6a0484929450989ae13ea282c101051913ee22e8e5689eb1fb426b814f102a13d427f88190ff2))) (q (q (ReplayFast.packedGroup 6 0x1644d6808d13ea418c045828f0902180c0b191a28117173481f4083808e005401f9015017e009c041811d069a022c163411d8b3e1f647a08979204a365c2f888090442065410d839d2669022e7378b3128922ed402c853f00ea063426f87550e9206d40148a010c0607343184083807e009c041808d058e011c01f9015002a019c041808d05f6022c2278e6f1662009c29f82bb0bfa180c2ff821f17f5022e01f808305561f645668047007e405453289bb0b72020c00a80671cde0bec225808b0bfa33c431785c5092e46b42b6408b87ea1f645fd82c30e8e15b433585c50771020e01f90151cde00540338047166202fc01381df0db2082c51c89f7135e28d45da816d05b2418c04586030bfe01cc2e68381010616bc08e420b9cde2cc43ec80271032082c10689ff1352063426f91110eaa16a40da420d8a7e2ed410684df20c601640da80290b5218c2106c487136e180c2ff816d0d6e4444a7280350b9a25ea052c3c7014a337a105ca030b7226ec532932900de0b64766830d0c062ad410b41df807e009c1638015007e02fc03390151cde009c0238b3102be0bec3ec844f28920aec2fe86030bfe01d40c687470e9220ec1dd90930eaa54e2023c01500ce00fc80a8e6f017e009c105804713fa288c5198a5d0a7e165407e859f1a1a17f467f91a31db617142b4856500ee112c15c82b7094208d4204908703be453207eca330b2a297429f8a23127a0bac30780fd00de180c2e481cd8b9a01ca023c015007e07342c38e4d008e0fdc853820d12f243b2106c5871c9a011c80a80bf27c6165451c906b139218ec244934c839b00fc105801500ce4054013820d13ea06e43be8489296614b436b81b1039a0b9c050913a84170aac105420d807e4054106877d15d21224a59852d0dae0734542958106a1083600a803f017e2f3c80a8e6f004e08342cf8d0d008e17f4128815f060628e451b8207189e1714770430382be512429f8cff23463b6c2e28ebf1dbe01dc2258cd720010836013820d058f1fc451b420d804e39bc5e7944900b20aec1068ba68577548437b84c0841b14fc3ec80270bfa180c2ff820d1076087e3a380110f4e16ec297420d8fb20eec99a8cb319bd022e103816d011618bc335879d0f71081e31586270e0a14f4014408b82da363c317808b09e2141c59140d1908e1c24436909302d60e04851905081270e0442340598e12213a01fc03f00b2024c00a938113e2286c5168371056e01dc2ce85690fea135a049c7ed007e167402c84d70045016601f80150ff201642ce8329016e024c2f8822e812713ec01f40598fda00fc00a84d700b2167472b820d0ad101662d180d10ad2409c04980588193135c7a088490e3a20540039026807f0054064821f13e228b49c08a1b14c20dc415b815f0fea28f42ca894713e215443fc84d7040e00fc4df85fd02da020c15d421f8fda087a103c4d71d7e3b7c21f8206843f005406484d7007e2a74265828d24a2079e38e8174819300543fc821f058e27c49c08329019e0c0c537871d03ce032210bc5fd0c061614238866b297e08a2064ca6f0b3228f4516816d00de033c5308947140e057c10b8a6926520b64064830d81160e1c2e540c9816e180c240828f0106173406442178ed61f7431c927121da085a181c7f1043d0b662e4942885af3d344ef42c385563e2c16194e6858f1fb410f42c385563e2c9c783a30131087e00a85510ff2135c01f85fd0996111c161821f14de27c44a38a2d27020ca45308a3d0b3233c40b686ad0f1a0aec1ed91cc843f005426b803f0996111c10f82c389ae3d04111884906c21c742559028843f005403384d7007e17f42a887f928b24ff43f5894114b64f8c0af80ad05763df475f809300ee01641b7821e857718ac7c684f6807f00fc27f814f0b3e3e2c92942a58c7a133c37540078956001c127c1750206494211dc6332515087ea2c911f27f9086e21f84410de100fe7b5814e805b00fc016420d9f1602d2025cda10131005600a8f210bde466402541ff8fea28220f1c57510e6160c9ba410b8e062462037c5330bfe18ba02fc1591459012e00a839f00960a9c9028a9c80970054790824d002a0e7c11b8015073e012c674830306de3c842f785e100be042c03794931c9a20e4013816d082e2d940f583c7077a282c88891a30bfe12da085ce6f09ba1f645b281eb021608dc7268839081e104491c827d050605b40b2816b0576421c4d784f109be127c17189b708e206c4885410ba73a28a2037d36b142d012e00a839f1cc60dbc181804b02b21fbcacc841080bf21fc00a404b945a44744df4023809615a200ac015155a008ca1381e31902365c00a810b0046005431e805f0fb20b2461b405f8046078c5e5855f0ac601dc26b80150606212423d805f002e511425e405f8fda28b44df816d2825008e00a8aad00de0b5c674801503fe0a9c0118d970bde153402f402385ae07fc01182a705aa0cb416c8e21102907fe01182d7002a0f746cb810b821605fe3e882c8821305fc013402380de0b5c674801503c6365c2f785630abe008c3ec82c9069e2a72011cce9054e51bc02f80230c7604220f1c4fb002905fe26d85230a4a525a0bec3bb231a398a037c01500de16740f140b5887e001a037c0b500de1f8415382a50fa904263688fae816b005403784d7061a) (ReplayFast.packedGroup 6 0x974347820108e228e466e941b1a0614e40518ffb0c0e452c37c425183363804ac441a78d222e4c6624195a29609942ea8fa080af015c06788490fda0b0c54e411d8b16287a02bd459153a033c08e8d7b0eb61fac5318b6b0362015c0339481188643c202bc0cf023a1d6c53b8b311af609442c587eb14b6298c5b5802f0cd6015c4f58f1907161a4c46f8195079a0f2c40f84f129b106565cf847480af21241cf82a9058e360c02b85010b8a01142ab80770f61047654e8849019e04740ca87ed0bd50656424811d202e033c1388b60823b0d2442480cf002a1fe416782c700ce384c0ca951d05b2171495c858b0b2e35ec37b87091282069c4dc80ad00a21214179803902390b663fc801510920b3c1638195019e384c033951d10260dbc95c8597167e162c6bd86f7034e26e415a8051032e047417942cf8fba00543fc86f5186a065606781951c260b3c60f849d18e90b3e3e480cf27fa4b9c0ed82cf0d4e45543f580510cae28dc24e89b8859f076c4a18f83182e127432b89ba858f0e7c40742c3a02e17ac2758b608577057c37c4251802a38f211dc78d04c9087e2e99052843727745058fe71355085e33789be841b0054709420b80ee25ca100c4832201051e3488a770906051a0f5c415241610420efc6390fbe1b140e7921523b107562408439051e211c2298cc6826f0f2c13e94b120be09bc1c84093887204dc4cd91fb012642ca0e6c9cb2446477a0d3c593063106563f58a5b184627aa0c0c01507764ee4023c2a9008d054e8c68da50aee5084988412d80160ad2091c3111b0d04662c187be821f10e435588470f4503f63f78a0a81ab2aac08740a587e22b12051c1a70ec901be0809096808f3bd42bb403f9cde191c64682f2802b00fc00a804700de028c2358bb901fa1c8c763863523ee06044e386ed0e8e20943c187851056075405289f5023208da052cbb9131e2892051c06f002a00fc03380470146035451380a5046d0356037907b00de028c5128015008e02fc0338a1d0b2a1a842548027126a00fc80a8a290a7e1d2455d8d05094a42747cb937508e21bd412980d50b8a33fc31885fd0c06354c240859f051e05a44d640a3802a011c05f806700de00fc07e877d0146139450440fd80de289c2b3804680df005402380bf1032019c01f806f01fa11ac5dc812d02461c8c31a8f7523ee060403181890dda1d1c3c18135167630ec5098a17138a0a14aac901b03ca14dc0dd81bd11962652096c5b1194a1cb46cb824912c503f60378015008e02fc033803f024604b40a984e50c6a2f2459d8723004e284c505818d0e8e1bac1ae84430bfa33fc8d185c502da43ec07e89aa82a70054023806f02462b548f982ac825b048c02380d700de349a091c06f153904661559263060101be08c803f008e01bc8bb801500ce048c2f88809017e0b2c1a98098824700fc2358015008e02fc03390fa823300fc0379177100a3f2a037c03f002a011c05f806700de028c3be80a4814718d48818d97019101be0238027058e01bc023901501461a8425940a3807e00540338047017e01bc05180d50b8a405401387d9024604645de818d19fe1d1c3a485fd17f620ec50093b30776167c100951a82471654013893f14ca298c29f8cff22221c1431885fd0c0626dc170859f1dce516c69489ff08164202051c027058e45dc40388050dea02fc232856d00ee18dc15c81890cc21a4405f8fad0b2a15b403b85651dbe3e2c5c881eb057208d441c9015004e028c99481190a7e0c3c45d85c90105046680a944c8147165449f8a6514c614fc008811928b61d341418083098a172427688bb08963eb2037c047002a019c01f80a3008e00fc39b806e814b405405f80c9014a1b5476940c98c6a1c8c40a836f204e11b42b6807707a502966cb846528c5028e05f823b08ca43ec1ac815280df009c11d846507ce136c33f4047808e28b40ac8047039a28b2023c06f05de005403784d7007e011c39688150146132c54e925102e9028e6c8836f09fe053c09184431a1216142be87cf0fc2167c1128e631f2a44744d5406f807e011c3968abf032a03240238797025a0054033803f0ff207344a38a3d14d20ca42ca86a102da01bc0ef8a6f0c6a356c503932900f2029402793a705bd01e603c80a30185077e3f88194839b1fb40cac0c9007e011c396801500ce135c06a40c98192005437240c9802a27c43f6801501924ff2096c03f008e1aec39685e4808f00fc4248ec722ee2a7201fc047007e009c09681b480e312fc25180712a5504b60238237007e009c3fa8015007e009c05f8047032a04b454e80d714ee2cc45098a17176a0164505859d0b1211ec3c2835080b316540c6875500b104b60238015007e1f64ac9812c80b314fc02c84df010506d63fa8a10832b00fc8f9812d002a011c01f87d72b25058e3fa8a16825b011c54e411d893a274a07ec59f1aa62c7c54a4083805218c431785cd01050236045862f01070a3c1c24047807e011c2ce80831e8216d4414847b1aa5020e1269027130a16743ec9015004e04b426d834f08ba11ec3c54047807e009c02380831c9a04743f893e2808f00fc80a8e6f002a011c59880bf004e288c5198a5914ba0634935811d01fa02344fe4083807e40547378015008e2cc405f8027010628745148a25059e14fc26f902b023a)) (q (ReplayFast.packedGroup 6 0x208c28f874713d63a640af904500a21be40d88a37045a45444e9415385560e7c0a940cfa8b24ae400a80cf02ce019c71e87f910361fac4a089eb14c602b634a80ac82cf4ae43028607019e00542fe8e130ff2206c0b3881f0fc2162c15787eb1282298c34a866b08e2161407787ef014243c44dc8f7d0ac2030c5838411010a0e420b3c00b0f2e545495c858b0fd62504a408a0114c62c1c89593291d3204de027810f805222f40f540ef8fc2310c05881b1151e1612067d2b90bfa002c00a87f900ae019c106858b0fde033c05987eb13d64ee450082e500a2028451b83ff079d033e2a280cf01ce3ce490f40cf879e0284203409398be08ea02bc51f1539003626880ee8017212402b800b16221c8c4068b250262033c3f682c30766092444f400b801a015c42480cf002a1fe453b800b126a287c5148a231e5228942c587ed0392019c4ef8df5205602343f788230f86096c5d686930322065c45388b7050e071c3d383d709e102368158df50b16181430387ef0f862eb40c881d5000a094c9be400b801a29dc02b86d91092033c00a87f9011a019c598817903a2024c2c5810f14b2279c5d68137104653643b183cd02ce14dc24084f10d56002c6ac41378b162eb43028607103e426409b827d11c609bc4c94137890204dc2d981f082cf175429e9050826f54dc355937506fe1e4a087c7f9002a033c02b86d9001a0234033884914ee05e40e880930b162cc4785810f1e16162c59886050c0e069c30386051e16162c3f78b3113d2498447f802f026e120421281cf11ca35d2049c0671662290452189e32712066c7858bb524c223fc4fc81b108e21f8415581670ec6208c1dd83cd01260c0429b80b1183e53620b3c7e10bfa1814303858515b6028405889b102da059c06386ab00560f2c20a41d194ee2cc45238a5d14ca27b42c59261015a452c3b188230a9615841e48ecd06ae1be44558195845a071a056c58b0cd618142b08051015a3b341478fb282f3033c02b800d109206543a887ed0fde05e45094195819e015c42487ed0fde285c0bcc86509d613448138db0801b015c42480cf0c7200345888bc30d221af435f8f9501461d1c3f682c3142e54a450440a38e461bb4375891d087e3dd2006c00d00ae18e442480cf0fda1fbc50480a301ab1e043bf803d088e040c052c4b103e5028e88180d509d62192046c057109205e2006c0a300ae18e40678015011a00343f781951422229403380a5094e33146df8b21240227f2052c9e70fde284431c87ed03a20aac128844704461e040524251862a123c4da41d1927a162c4fe83c91a8e07442ea81f19f7e15520cac00d011a162c05180571092033c00a86a70fda072478581f1165e0654087c82329b2452c1e683cb0a6e043a0cac6a71e16019c2c5881f0c0e18140ca86070c0a17f418a89a705ae0f3c20a80a116261aaa0f8c6a70b1602cc0f88d47104653648a589db079a0f2c5b741f18d4e3c2c033881f03a3181c30285fd0b1607440cacbad032907463ee89db05ca02841e7858505160ac20d3c0ad103e065635594ba801b02342c580a300ae18e43338849019e1d1c00682dd034e05e403381d1127a279c40d87ef14220aac0f8819505060dfc2078417077605b41758ac5062a088c7b38305088d07c63ac8757087220740b28d7319b507463ac87570b16074438587090f32336c1668b2f039d07468aa881b103a1d643ab858b0ac22abc7f281f0801b028c06787590eae1d1c046858b00ae18e4424800d13fa0f243f683110392279c1c69099212606c410090ff1cde28cc238853f0932127c66d844d005500363ee80cf0eb21d5c2c580570c722124353800d1262074403389db176a206c40e856103e300a45db41d180ae21249dd8ba1039100363ac875707921fb418881c9001a1c2c384879b082a00a4059cbcf125d003618883c90d4e1d643ab87470b16199c8aa83770166206c8a58561076e2abc32282e503623f9400682010052029c03989e0839f00a42d986308393345c27584d11e4236c2046c0a300ae18e442480cf002a290492b808d2712066c4fc87ed03921bd487681fb088e00f418a83fa83930de40e49318833724e41e483111a8e2e7c303817913c63c2c84980730d564cda046c01524ae29040518057019e066c04689f8839336fc4e5408d8eb21d5c3a389390ff2072463a8a2f16e6023466d870b0e121e6c354802928ce18c4410811b0825072631c8dbf0402272c0d8832516ba0732046c7590eae1d1c49c853f0b2a3af46358cdb13960a0c16681cf01ce23cc88389b108e205b4888853b234602342f18821023644720cdc015019e1d643ab87471272199c1e48311033631d45178b7319b610e40f8879b06ee02ca0cdc7dd00ae18e40678015090608043f78c2f0362283445281cc81670c443ac87570a7e165475e8cdb009e22ac0e4904481470054523858b14ba250c02b86d9019e1fe405187ef142e22944f6819b0166014451c40b38fba120c05987810efe1fb422388910079066e4f687dd0b16250c7008dfb1046028402885fd1e8a28e2051c015148e015c0678747014602cc2008a391a061bd40ba40b38fba18e41008dbb0906074479c89bb1b2a111c2c2929501660e7401e40a3802a291c2c587dd0e8e29744a180570c72199c36c80cf0ff238040cd82510362) (ReplayFast.packedGroup 6 0x5ea053c015009e033c95683c9014d033e2c589f8814f002c001871d049e0054027810b2559013e00186d900161e5c00a87f9009e251c5168a4b14c2281c0708311019e29a40538e6314362c1c783891b038603d407783710ac21214a3f86f91d7103be74c80ee81eb05ac1ba841081df0f6437c8bd8814f0c4407089470db21fe41a480ef13e22eb476688710ac20d5a027c0030db2002c3cb80150ff203d406781371cc64e2411b806701661fbc4f98a1113ba284c17182e515c21a545838e99175a4ca40e1804f0df200144118eb9048a154c3b080a70af104de067801501ea019c05980030db2002c3cb87f9069204dc50f8a2313be289434a8ecd0f8615845d681910df2001475c839728fd04de067801501ea019c05980030db2002c3cb87f9026e207440f93ad07960f24a3089f913fa2eb476680930d2a498414786f923f6055e453819482831a5474c8b07175a1be475c88451f9a51fa027c6050c0e100c027888d117a07ac0b6861d1f8a155a09bc00300161c74127810b8216208c087c74702e9042e2fe80a481eb000c00580ef02b2002c00180ef1cc600543cb80cf27120abc3fc87ef13e628444998a1306224c8434a83b7038a158458380f51046452c3b0802902f103d63028607026d03be38e824f073e2eac95184eb09a250ba067c00b000602be38e876b02e9024e2ea905c803b1fb49564003800600743f68a6e803b1fc4001c01500062b9c9564003953a000c927801c80072a74001800b14de4ee45008a27003a024c53180af13d603bc99089d2815f000c00a80af1489024e500872d0fba147c4f580ef0bf1000e049801d0016000c3f58a2d249e286c07a89f125d2033c1b886c9088e301c14a81cb137e30ec19a8df681eb00745a98002819f002c00e872d0d92033c3e9865d08c6240c11284eb029d033e00e87e119f1030e2688814815716fc40a40038126007400587eb145a02ac06189f1153a29a450383112652251c06780ef13b21a8c68a932112ee333c1e3875d0902116c2cd85b3111633c400180a881df0b0c39685ed0d92111c2fa80ef102a4e3c27584d10fa60892077c36f10120b0405a8ed4819f29a450385fd019e27643518d15199e050428a82e8819f1cb42f640c3953a02be005801d0e5a0aa45d585c509d6134402281a5057e112ca1e40ab945a281c005801d0e5a3e7c6a28189089602ac4f880f5058102ae2aa81d71539024e00a931a810b1f7467140798b8a13ac26885550aae0114115835480a7111c0578584803b033c53787f10039011e0b58117083a105c20888ed04aa10e200ec015019e292c2c58a6114de28b44a3800b0f2e011c8a5805300ce27c403c8a690d2a317c3c68357051e22f454e801d13b202144df8093140e0aaca4e8157147a06c460b86db1251024e4ec858b0f2e1d7c1448c4709021d74254866b195e28f423886cd0b4200840048c83097902162c5808718b6195a03cc0cf00a627c40338015149628b42c58047229629844a3800b00f21ab4357816680f3292c2c58a611d32251c0af828f10c20d5c45e8797003a27645538a0700f226fc00d849d147a24ac6c08c8d18b612841598625184101e62c5816d00f233442ef866e80a7011c00a80cf1496162c5308a6f145a251c005879701222a7474c8ff500ae29a434a805302da26fc042803113b2281c3699259199e1d74014409194c228b4005851d064e0c444df8a07154e29a434a803181de00c422340538692292c530869518be0abc2c5914b128e1fe4317810b02a605e4055858d140d011e00a80cf1496162c5308a6f145a251c005879700a629a434a8c5f153a011c03393fd175a1e340498357051e007445e886113b2043c51e8657137e5274503875f0512311c21c875d2109011e516800b002a011c28e8327010a26fa023ca4b14c2162c7fa8a690d2a17f43cb8047137e02144ec80ef140e19441fe408585520e7c19d92bf224e0b4c04884d11af9011e1a482af14962984534869518be17f42c589470ff205b40b087e1008e054c1f983f10bb2021401e855b018624ac050851a82c32984534869502da042c62f858b128e281c3af816102f20a3c0ed932105e20ff20b0c16d0bb20214318816104ad05e61c883572449054e15787f90692011c1dd817882171c0c8c04053819e29845378015149628b44a3800b0f2e2a740c08aa71cfe14744ec810b003a014c4f8401d8b163a645d68cd7032e00dc18380870c920ad447888630039014e3ef8a4b0b1629840a98ff507e60fc451e87770d8218ec0294181802a033c525858b14c23a6454e8a2d128e002c3cb8a070622147c9fe8bad02be00dc18388f110c606043578cd7032e021c32482b5003b154c00e4181928e043c0b3ca3d0cae0ffc4df410f8b161ab42288d810cde186c95340cf8fda4b9c95c8015019e059c709858b2296002c3cb810f0ff21fac4a08a630d2a15840c089eb00a2057c51b86f91bb64ef432b949d1371060600a80cf02ce384c0058797021e2a743f58a630d2a162c2b0894122961fbc3fc82af0302011c1f8844701de43c47be8179960e0e44208410f9c261fac2c5914b1282296ca4093b91402298c74c8823160e0f543b0932106ae043a0b3d4592572033c10681670fde1fac2a28a1482cf162c00587970ff21fbc8a587eb128252049dc8a01142a)))) (q (q (q (ReplayFast.packedGroup 6 0x17fc1c24007800600540038031183e143c63a4031802a001c001811d019e0c4463a8c1f0b0e0174018817b077a3184050805f0b16013a02fc7d9067600847db86171bd100c60018007002a00c43ec8c750b0e0e7c15480650f064c4c06e8de880bb000c0188015000e033c08e8c750efa389c100817b0362048a027ca432642272a023ca43139647c44c74031800e000c0138015003b1fc457f40078006001c00e87db054e21f40038a9d12d6000a00ec003000e009c00e80d70e4618d4018804718a6526c34885c70aaa112c7ba8189034652343fa8a81141227cc50990371389011e00a8003000e0074391803101ae18d40138939143e27e45238a7f14860c44629949b141a4d9c09192b503461b2c7ba8b73145e112c24c8669031900c631a877d197e092c37682690886078200eca9d008e00ac0188007003a000c3ec8555089624b433f81090e6e13cc1628814808f00ac0038003004e0e7c1548ca514f644e403b90a10312068c03a87f114d628044e9869b037a07941428a268063000c01385c700570054522856700050076154892c800f00740018e71000d00760018027003a06d400e8003000e009c00a804f008e07fc00180271742000c01380d71ada155c5ab8ab91b021b6440c87f90fb200ac53b81630e0a2c54831807f0902100c33580310fea223c4748747077603e441d85fd099100ae1888003004e35b455c8d8101ae1df402e86a70e0a18e43be80270fea282c89b82010d8a06c413489c505c6362c64e827f078a0434015405d942e28e409181b10401013e00e8003004e00542e380478e8a009a018c31115ba091c338401d80061184003c007153a0a9c0018015073e0fd40358576800f000c003883d153a002e855839f05520b1c5cc9317024a16f2003c003004e170c0018027002a512454e87f1073e0aa45138a45140252046b68ab92272171c03b8705214206242de8aaf15ee1bd45d58125165a010c0d492bf13723df413694e52a71000e0038015003a013c02380070016000c38e80150ff200c452585c70aaa112c02e86350cba3dd4364891d25d23e8c051928f0f5a0ed41b9405d949627c42e385552272087c51689470db21e5c53080e115721a2415d8646809f011c0038003001600540188a2d1496171c027851d064e24dc4df8a611b02527451e404f808e0a9c00188b1000e00c4135801500624ab40038a4b145a298474c913900ee251c02382a700060e7c16a832f137e224c0b6826d02a629a2023c05d0006011c31a8007001600540188a2d1496281c95689f10b8e15542258f751f4e062436482c101460dbc027405d8016000c02389371502001c38e86d90f2e00540188a2d1496281c95689d90b8e15546b6844b1eea35147d3818914d21a4436381bd147a07a40f28493092e09e433980910c4d011e003800b000600543fc805d0fea011a02ec03b0db21e5c3f68947145a292c53092ad13e244e42e380e10112020424285550bbe0dfc22986f90c8d011e0038b97000e002c001871d002a0e7c5d582a90b8a011c0188a2d14964ab46788557137e01dc85092bf28420dac79d8125030a144a023c00b00061c745d585c505520e7c00386d90f2e00543fc8031128e28b45258a61140e4ab42ff8603062215542ab8d81114a114c03b8a6921420b54023818917b21be4583920f02fa05b4a10833b137d00c63f680078016000c01880071162042c31a871d02ea12c43b886f12932413c758804f8f5a2c92003c00b000600c4003804f00ba017c7ca405d80ce398c001800b143627cc5049045036201745099321138a017e364949a80bb1dac042404f8c6a1c74588949b1ca212ac21f8f4b1292029a003c00b00061c74003800300161c74127804f00ba2df431e92b080bb409c1b48221014e2052027c71d049e0292018c0030016013c085805f0016000c027810b0db21e5c00a87f9015a251c5258a61255a286c070803100ce27c40af8f1906e20adc04082451d321be2018c0ad002a292c0018a6101c2002c027810b143604dc53492ad00ba00c41e083bf015e452c07785c502ce0564313850b0cd503be0b0817903cd02be0858a1b077e0f0453080e114d21b643cb87f90bfa05842e284eb09a2011411580910cd61444178843902b22414476803302d61c5c60b841c81231454114405d815a0242018ca4b14c20384534810b143603d4583805d015e17146698031137d02be53089470e3a1b643cb87f91e96137425586f91d72112ca21892a80bb29840708a69160e042c50d80f5055e251c38e86d90f2e1fe42fe810f125219ac288816109d61344022805d02b206ec0e080ee80bb04d402e40ad8016000c027810b05ba1b643cb80150ff205041e19305079605ec4998a0d284e019c4ee80af14261a545d680ad103a15840af9261051e1be42a58156815b208405641798ee2111a0b3d14b0b8a512c0acc4eb09a23f6c0bc41418016000c027810b0e3a1b643cb815902ce060403387ef0b161fe450889dd126605020c0c003284e013a0bcc4390b162d1c34a856104c9059e0058003009e042c057935882c31c740068f4a82b3002c001804f021600549c44137a4da2d747ca410b8e3a093c085800789a2001a085cf230556409c1b3836b07e6088401e8045098e13ac13d40a789d60112027c015009e4ab408e80a70fde) (ReplayFast.packedGroup 6 0x38cc0158967135602c42798513024a04ac0ad94250dda24740a6911480570aac1fa80328053000c00487db000e02fc03380270036171c2aa9139010235b45a794490e0a00a434d87f1160a2a7405882ab07ea0c0473b81b113a619c464e84930b6d00a60018027003e01d2004c007000602fc03380270036171c2aa844b1ada3be45d68b4f003e000440c802b0db21c8c31a8f7500c6062461d82b506de0dfc0048029006227cc07d80d28063171c382837f227202046b6932909e2166c3188caf081213ba014c5c70e0a155489c80811df227fc08c80391f7e0a3a004c003000e02fc0338001004e006c2e385550896007c5a7802b1eea062415a837f0e4618d403186d9227202046b68819140629949948029195e15bc298800880530244049862b0c4e142c014402b8b8e155489c80811ada3be45d694490e0a01d434d87f114024ca4240807f09e254e43188fbf09d213bc20587a8803700540018027003600ac3a280010c6a01b4001401b800200540018027000e02fc00f8067169e27e452187f1148a1c8c53f8a4700360ad40c48f751d6244cc5b5818d27ce1b2c517401b800200540018027000e02fc00f8067169e290c99487f1148a29fc523836f07020dfc71985c50e0a081c2fe860309e200c422d87d90c62218c0b6840d081226c413787a926420b8c22a84e9003619a424d8a2e806703cc50c401f8002000c31982ed000647cc00a8003004e00cc01b81fd0aaa112c00f81b8809b180c325862a8073222424080a9200d00de0018027000e02fc0338033000220642e385550896007c5d3821f0fe200da00fc0010c66001c00187230efa007a01bc5c70aaa35b489c8b570cce29ac5828705023200dc35a86b313a6127451b403788963efc355872f0f4631e451b4033802a000c01980010c66001c00187230efa32fc21f801f86b2028a000c003000e02fc00a806700021f6c00f8c1f023a03ac0b880b10b16290491189cb148e30ec8ef817b036232ea00fc00700ce000c05f8027002a1fe401b801f16ae087c01c81fd1446289474c8acb0aaa1a5442285df009d00e60018027000e019c01b801f000202fc01c804d01ae170a026c0271df226d42e38acb227229645ab87db14ba29dc3fa8a1105560fd40588e770602273c96081b112ee07940c582b300e100e600f800700ce00dc0008003017e009c3fc803902e2000a01ccab9043e2d5c53b85c71df235b413a8acb0aaa177c61d87f102be121432386f90e0a00e438a8b2913a1007e000800302e20054520803714861a5450f800700ce000416e8003017e009c40c8a47003e05ac2e69093070218ac38294b10c061fd4465401f802a000c00380bf00ce000401b8a1f148e2904013893914861a545da80591bc21d14026828f003e04d43c18675158e0a94813404d89ba3c2c81387470ce9007e1fa82ab143e1f6c430886b0cda06c43e58301014202c44d8834702da031c0ed801e806f000c8f98000806737840134001800e000c00a87f900ba00dc067858b023a035c92b8067017e161c60f8c75009a290c9948a4714822ed449c8599004e1d14032807300d600cc0b5838100020adc03e856f0bfe14dc3164073804e180c0b283c7188e18b4a8d879d014219ac23885ce80d74ca45238bb5127200c426e8709155e3ae4911844b004211ec1ce8f1c806313c4147803110d618b403587a680cb2ed42c38027286616b42d585a90c4618842e6828f00ca04d41e38c47028a1e0c1db8277014206c42e7847f266a522c01e406580e621ac0d785170dea11c431e830b06a1013631c84830b1e173a01bc0d70db2019c05f80270166019453b804d043e00dc51189fd14ba29642e38d6d0e0a4ca4565848100fe54dc2cd8fd9038616dc338407f86fe0ad40c784be806f013410f8a77157200dc0fe91390aaa2114344804fa45e1e9201bcab9043e29dc0af85c7227235b401b8acb0aaa001434489090c8e1c5c382871512f627fc1e281bf076d013653b8a1f13f229045218a47009e0164026932902d6173484983810c62105c38283c70f3a116c45f866a809b4ca4027804d0e0a081c3018031087213c406886310f52106c205840d15ba0ada026c04f00b24ca4a1985a904ca237403f804d188e020c3ce860c80ff0a3c278886b0f4e18bc035c40b081a0bfa032c06701ae02cc05f802700ca087c3fa85c7159615540358a231452177c35387c280d7009c2e38555017e087c3be80b301ae35b404289fd14ba1c1403f88190db2199c08c8fbf00d61aac039831b081204b2042cd6d0b8e155456591391df21fd410f863901661b6455c8051090a177c0af8265051e00dc004888711de24240548085140651cc4fb8039093a270a042c08505ca2abc3b440858db21bd438b86ed0e0a085421c81bf030d01fe0a384a680cb18e43be87d700ce035c0138a1f13f2290452387f5141a2ba4032806b07762f4454294b309124f2a035c77d076e06c4296406581b208040d881cc80bb000c00a805d00bf0074013405d80ba001c00180bf004e00ac5ab821f153a1fc42e3814b144e280452d8a63159629dc5358d6d009e2ae4382871480bb000c0138015003a001c0338003017e009c3fc802b0fea2a743f885c70296250452d8a6b1b02155c51b8b050112021c2aa849d090a114c01c89d2809f06641bf82c08063)) (q (ReplayFast.packedGroup 6 0x40401e8aab008a18f4375852b001901e600d92e1263a26ac66889dc80d700c43538005000210143fc8079166201ac3f792b3135627745068a13198240ac1cb40798662307c87a81df0fde086c506403180f200c495c4059919e3e2c02c407980f20a32016c59d005a08ba03cc6a7000a00044678f8b1b5a01640428079003502160028001119e3e2c02c8dad0d4e01e41a486a700f901e600083df07320cc487a944708621d6c6cb82771ba249da02cc2ab00020f7c5d28d970cb215b422e80c0800b01e49ad800500f24d7a003c00106720ea4948809508b218f406080591c92508436b8d5f0e56110c37840058002001c002833900260ea403c828d18ea1fbc5068a0b191a22a462d405980023aac060897d15ad001603c8a9d00f200ec3538b2f000210143fc80051f2a0162002c0790076001c3538b2f010a1b6400084050ff20cf43f789dd02f6283402887c3141606440cc80050b8a0e5c752947f0c8a1bd440a83ad085610ba042c28d00f301e40358d7a80f301ac95c806b000e000403c8085002640449d58189124e28dc6468a44810b1a9c1a4803b00fb2cbc00084050ff21fac9fe92930f8501e60358007000201e400990112756062401f81f480f301ac003803b069200043538b2f0fda01e40fa84050ff24ff43e18191033200142e2839728fe1f04322407980020cf41cc80b709ae02ec3f580cb146e168c653405b80fa270200fcaab000218e493b81fb09a20e6c0224007800e2a74003935b000e016c00f8cc5000e01e466287ef138a1fb4041916d0355020e31c87dd0faa150425884890dae19fc257829a80f33a1400084050ff23e54508893300b3277462287c2800f007c00382a900b21fac03c8cc500ff1d6ca0040798c7638b2003c0590692007c7428001080a1fe4003894314ba29ac4ea89ed24fa065c4a64007803e01640008079000e4ae49fe87eb13a60c744dc4079803e0164000839927fa4ae43f684d7102a1fac37a8c2280b3007c01587ed00e20164abb407180020e6415481c9007213ac268804504422e94951841f25f10166015801f00b227f44fc89db13520c744e14059803e00ac6628c1f06861fb4742883900020d2420287f900b201c403f8079134e187c4d2407f94b21d44a05407980f20c7403ecf53131e27a203cc001080a1fe44e889c11d9a01ce6038397198101c600083991d0a18e4071819f0fba019c06a8e2e80cf074c1318a9f03dd016641c8001080a1fe452089e324461f0a017c00105522a945d29491074d007e00f807d2599007e03e935b00b201f4039801f0c0201c403386050c0e29dc60f93890fde2cc450889f31356284c3a890630cda00bc13681d480e701f49ad807d003e307c02c807100020ea43f69389055e076c3f78093142227cc4d586a72282019c0d58751195e2dac03c802f102a0f6423e406780ce01cc3c0844680fb00040388337003e01ac036407180e24b340388d7b003e307c01d8071069200040fa807d0bfa01643f680b30fd64ff440d8a5b00fe1a9c00084050ff2296c0468a6280ff00ec60f86c509060f3c050900d03e648cc00b87eb13722c14062407d9af601d6059803b000210143fc87eb140226e44f583d5180e33448a08235072e205a039c7dd1e8a4034052407180d6007c01d80b3000210143fc87ef1422285c4ee8a0d13564acc35387c3198208d41cb406b8fda013a02cc01f000201640358337259a01b600083a905522eec2ed8bde80d7016454e8001003e1fb402c8acf016616940fa806d159e017400185fd00d501b62e2841880d70bcc6bd87eb19fe296c15e89b880071fac0018a5a80cf00040aa817480b31fb4035800100b20cdc1d4801f004a019c367806d09d61344672804480db205437a87ef1422283460b8a0a80cf000431c815515ae11bc033406b8002016419b801f004a0aa45dd8bdf29221d04552842300d605543f6839280d71b3c9bc821080cf12c4210844880cb15ec2bf844300bf40340f94059803e1fb4027805901661fbc0d58a11142e2774506838b141501760a784ff08864cc202cc01f0fda013c2d2829b08e21fbc558404f8072000427584d1155601141108432807300041cc8114806716644dd401f803e00cc7264037800209340bf811e803f007c019c7ed0a11007e00f8031851a00ae3f680010732097a00fd2cd02a200041cc8e6f24ee1bd43f58ec9280a02ec40f862f0e8e1d6c1dd815d03f1006e9578c0e800f001c5204015a03a0002004c001080a1fe40409455056e08d41c74007948a278c0fa92728007305c51b4001800e000c013801500021fd40bd4001800e161c0008003002a31d43ec805f0e4618d41858a851bd1001e0048001000632942d881310b8a0dbc39680d7000e02fc0338027002a144c26e8d911bc22eb456587f1056a03a41f189d28013001c0018001004e00540048a1f03fa1554225801b13ea1fc451387230c6a3dd432e802b03fd006e00a8007000602fc03380270012287c0fe8555089628a438293f31596007c51280010ff21fc451387231eea062415a804d003607fa014c4bf0071006e01387f1144e18d418583490d362eb477c80390fb22a144608455071e287411c823118d5002600a8007000602fc0338001004e006c77c85c70aaa112c00480290e4618d47ba865d031230ec15a836f164a) (ReplayFast.packedGroup 6 0x18d4051949b0daa1e0433d867900a646ba01cc723000200e42df84d100d5017631a8001067a01a417e86cb00b901b62df8e3280d3013c0008723075e18d463a949b0d7e03f429f806500b638cc2df81a105324e148fa40658d22005c101946b0941006e3f68005001a005626b859f1ead00360028001002a003400d83a90c52069403285bf1c6635ea032c00d000a000400a801b25aa01dc89c8b6d148d006e0068015000a1fb400d935b006700f4019401b801a1fb400a8005004a35ea006c015000a2d4c00a8005001a1fb400d92cd007b000446782ab011a04040818b6124ee16fc270821d007a11e42f3401b8fda006c0068015000a2a74019c001119e0aac0468101123a2d849a386650c9e4a2c36a401b801a005454e800106620e641ef88cf055602346d68955288e089a006c033183e005400287230c6a1fb4006802500363e5498e89dd1356021c032806920ee38ca034c00106de2cf423483d280cb271435a89dd010e24cc31a86d90c7e1fe40518a0b0e8e164429f8011070605a49ba8992804b003431a872300020cc42fd80250d963ac40d0805d8b7e0172012c72300020ebc31a802500b638cc030c5bf09d6518c21f86eb27424b74295810503e5016e0008b3d075610a424684ab00d252641044033800a2db400a80050fda00cc146404389ae170427f403389ae00042e088ce803f1c8c0fb4015802a35ec00f80150066280c4dd8a47000a00ac4f6806513aa1fb40388067142e3b0c532402b810e301c184836f00c1007e00a8d7b00564d6a00ac0050086007c00a87ed153a00041d48f2b00da0aa420f8367292204049e38b610b7e49da00ac001003e0ea40218015000a1c8c71987ed00e216fca4d8949034a4e140e9845f0b4a153c36a401f8086307c00a8f95003e01d42fe87ed000a01e49ca805f0b8a011c042805b13b50216a398cc1137253cc4db4047808e27e203ac7eb00ea291203cc043002a0014033c7dd091212b42d2829a803f00540218f950002001439187ed1d0a019c2df84d100d627144f9801f00df4b5c9ac406b8c6a0e6c263852080cf38cc01c836f2565007e7ca8c1f003e4acc98e89dd13560dbc668808700c338cc0c485c5047e3dd200fc03909d6007a021c00516da010c00a800500ce1d6c3f684d71f9605cc0304067808600541a1800500022ee40b987ed09ae134c9668001073249dc03386f50a5a1fac3a3940480870014000804301823f2c16585f10131010e00280010fda135c719812116790056002800100860ea400a81a324ba373406680650eb6143404d8041025e3d2c3f280fc80cb00041d4925d0346011429a809a80bb015471940458c6a1c8c00091f708e60302021c005008601142fb8079183e1fb403585fd00ba019464a405d80be01740d085be80cb010c03c8c1f00d617f401d87ed000a01940c481a10b7e017c7098cd1046501960218079183e01ac2fe80450fda17dc0028a9d00bb0004161805d0d96017c40285bf09a20a649e2821903b20d8c20f8cec80bf00041cc806f09fd01762d2805d00ca20143e78663087e10f402f406b80d6000203cc043008a1d6c002868115fa01863f5800109865012022c0430002011460f80610c0201ae96687ef00ea07d2030c0450076307c3ee80050d7e010c0008061034216fc0358c9513c61fbc1cc927700ea2d8404e84890a8501ae002806103121f7431982b505720dbc03b881516c214141e784cb1afe4b34221827a80c318cc32f8bf70e722d842df80b502024b32022c7dd000a1afc319804301760eec02281a1168606846cb8001125a11cc5b0865b075a15b47c58369055901162328bf680870014021804500c206240d0803b000a0ad41b78e330fda16fa030c00500c218d43918f751d621b2c2d2843f27421bac29585290fda017e02f857c80c3000434080c080871c8c35f83590bba3ac40c48043008b1fbc3f6804f13b9010e46b836f1c6613f41388044807f3e5418f861e80633e5430f4005806235ec01880050fde018450b402d80020e2401680c08063010c95c800100620ea4002806b1302010c3148189054e00fc06f8078807f249c01f8a4480d7010c0028031054e0004314806b00f350840468a9c80d7010c95c80050002010c3538078808700c40218085000a01ac9af4043800a000431483a9211626045558fb5012250840d4863d00861bc428984b0812300041d4800521163ed409d83a0810b1fbc0028001006218a40c492d5054e0ea40429421011a02445098bd90dea1fb440a84d709d6026a048c00516ba00c2046c00107be41a2042c0010c5206241d4946f071201ac50987ed17b21bd4055406b80020f7c213802e806301ac54e8031000a4bfc000406b80d64d7c030800480d71fbc035407d81624e9406d81b317d101ae035800500621a9c0308001080a1fe449989dd00fa0c7c97087c280fb283449980e71c22284c238838b274a282a035c005051a01863f6800c80630014018806b136a279c520808722721fbc50892b9001b00041ef88cf05562e94834822300c20032035c6a700d6021400d8f9500f9021603586a7000a000403cc0790eb61fb454e800106620e641ef88cf1b5a04042189447008a09dc2688c6d0f4501e687a8a9c80d700c4002800100d63e5403c83df119e0aac5d29069044601843f6800d8206))) (q (q (ReplayFast.packedGroup 6 0x1bfa018c001002e00ac00680090c661afc01882fd035a01542df8815027a2a7413d852300bd00c6004800513e200345378a73128e28f435f803b125a0ab43598633000210143fc834929661d1c6398f970dea3b5c3d2402d802e00ac00a8008802f00140068a6f140e00244f88a73128e000420287f9137e00ac00b89d91f2a4ba41a186b5253e29a40db8a3d0a7e08147e8844b005a01cc525402d80020e6426b84b9102a15b45b08f8b024e09841b44017800a27c44df8599001a281c004863f14e6251c0ed80171496301c0438309031208d40168a690c121a6c6578383033a228c5d68356805b26fc4f88a4b010e1afc5fb844b12e5005e0ed802b000a27c44df800d14de00ec503800914e6251c000840509ae0a4451e86b30a7e005c53486090ebe129484e93751f2e1bd437f9277187e286a00bc0090002005c239402b800a0034266401780121afc0028291147a29cc37a80110e8e52ca006c009000a00043918635002e4ba401c92770b8a003452592ad0aaa112c7ba8fa3123a13cc947851327f24492006c0410019005e00680b7001218d4391800513e2281c01d8001080a011419e8a4b255a005c01482fd00d201b2014c72300020ebc01c8005008a4ab431a8a73147a526c29f86bf00ca016c71985c50b7e13ac67f94630bfa10fc54a81f325ba041200bca73128e087c89c85c70aaa0204382804d08960d6432e8a6900c61b2c51e853f0c6200a46028574801b002431a87230076001450389f1000226fc2cc802b149601149748343073203246cb8221251e4fe40f681f71b5a090c2184009800a29cc530802d255a005c0028a7314c21a9c4f88947000210143fc8009007e2762004c00514c200b452592ad0002002400689f100621b644a387f900a100c603e8a3c805b0034004800514e629840168a6f0dee19f451e859501ed00b600083e9001b00144f889bf001a292c190859914e629844a38034801b00144df859914e62984006801794de1bdc07b400d800a0024006802d25d1003602c8000801300145398a6113e2281c01d801714de4aec37b8009001a4ab407b400d94c229bc225800d0b0e15943f884d6801b112c83586f7128e000420287f109ae15947d685a3147a14fc227800d0236044a004c00513e2298400b8a6f14e61a9c37b8aaf00764aec4a389bf0b3200c45258bad18be1e341d285df0fe6230c0044031800a27c400b8a6f00764aec22587f109ae43ec025856c802f00145398a610d4e27c401d8947000210143fc80170062276200bc00514c2005c02092ad1496014c36c89f1140e00ec4a380010ff2013c0288a3d0042286c78d833d14e629844a385a1093a29a407b8ecd20c61c24147928900ee383c076806f02ba02842e28cdf0c5612d4318406f80420cf405b840501da14640508d0919be13fc1e885fd0869014e0028a730d4e27c401d8947000210143fc804114964ab410f91390b8e02042aa85df0fea1f0a020c3e90001005e00289bf0b3229cc53089f10076251c00b8a4b006b03dc04382bd2081005e00289bf002e166426b8035000209341af80f6806b013c00080c10fba564a00bc005137e29844f8803b140e3be4525801713b200d42ce819f0d3229a201ac0010dae122c0604017800a16645398a610d4e251c0ed803501ee09ac37a8001080a1fe41a483990f4a20540c48d9704420862006c53f0d4e00443d4858324361bfa002c001000a003400b83a9008211dc39b87ed01850106002800d002e014c02092cd00d7000419c94f10e6e0c5a020c00106720ea496682a9202253c42de85a70082041a029c00d0002005c0098339075200147198b6d0b8a31d43f680390b7e25240d2844b05b601dc2ad9388802f00143f680171af600e49ad4017802e1fb400680050002014c01e806f0fd601ac9c693590e460182037c5fd1efd01ae3a8882307762dac0d8922680c3117c5a54053802e1fb4006800500c200cc0298a9c80c3005c3f6800500ba2a7400083df119e0aac87a8101011a17dc5b092770b7e134426c81a1278a0d8a02ec7230c6a00e42fd80610037000439180390c6a38cc59e83ab07c9005e02e8d7b0036005c02e800d000a1fac4e986b50d0601fa00dc05d153a0004202801702e6006c63a805d00d61714037800d016e181c30287eb007627ac4e98a451d923dbc31888370ae901be3f595a280d700041cc803b003602cc00b81731f2a01743f6800d000a10143fc92770dea2d843f58177020227ac4e98a45146e3b24a0281331ede1ea43ab807705020adc7bb83970b36181c67f401780ba4b343f6800d0002001400b82fd0b7e0084365833d00ba00ec1cc82c324ee2d840bb8101193e04cc03b87eb13d60ae40c482130846434200bc05d259a00ec00d8c7501660004006833d00ba1fb400282c303ea01ac2e285bf100a17740d0829904322d9c10480170fd627ac5658afd0eb6280451b8ec914c633fc3d3849f195e181c6ec87c480d7000400d81f507320d2401d8c750166076c02e87ed001a001420287f924ee1bd45b087eb021a05dc08089eb146e3b2409986b300221ea403b82b70eb208c437f8397089a156a02ec7ed000a00e49ad80050fda00e4391803b0036003402e8f95263a27144ee817b13e6014c0348e330b8a01bc69b8b4a80d300041b78b3d056a11a40a140538072) (ReplayFast.packedGroup 6 0x260018005001e004c004801914c228f413a8a4a8033001400187ed0013000404f8843075d000e0048005001e000420287f9183e000c00980170dea2e64086801914de251c4f88a61149626fc5348321010e1a54422878d056e1fcc1cb4019800a003c00480030026005c39a8001053e1b344218b9b167a1fb42df8810802f000414f86cd10862e6c59e80490f2a204c9ef827304b1004e000829f0d9a210c5cd885e800700140078013002e1fb47098001000a210c1d786f50005005e000800510861c74078400f801e000200ac00107320d92009c9f1149624ac10b401197ce3c5c1e74009800a000400482f905a200360008843075e1cd45cc85bf17e1002600088430ed61c742f4400580020014003835b1832009c0048513024a2d540068a9c800f0014000883f004e0deca248001000a20fc1bd87d9017e004c18f80110272001c1f58d3f06820bd45428617221e099c21b836f167a3e3c27e8aed19f1001e0008005107e0dec05f8013063e001c00881390b8a060c31f8027080a011c89c8089010e00542fe8017174d00561bd87d90029005e2c5855519fe024c315804d02de225c4698456802700140088013000204e40c18587183e31d419e860b0876383a009c001000a20fc1bd87d900260056aa08a9c80270004002883f002204e454283ed052617f41bd85c5000218ac0ae8713086d00460028001107e004400380130aba2a72009c001000a004441f8526801b003400240118012001c0028027001a0074002803b14ee2cc400680bf004e37842e391390aaa1fd42e18001080a1fe434487c2801b0df40004009800a000460e800704822a72003c00505f20002002c009000e2d4c0028a7300222764003800100120ea45038013001a29a494f8a6f007238cca4d85bf0daa117c4a4400d8026001400692ad000e002400a806b153a000419c83a91c6616fc4a481a50896082c16d4015800e004400680668027001400889d9140e0c4c00692ad14e61ad452580070c7e002400085c722721554225801514d206f494f8a6f299218d47ba865d03121b540f48013137e02e417340158002292c4ec86b522724ab42e38705140e0c4c4a384050fba12b451e853f1fb233fc31885fd0c06044400a80b703c5005651e89bf0b4a00647bd857a802300140068a4b000e000400483a9019a49746e6833700ee44e40148a9c801b001c5b68008800f000400483a9000a29cc530800725aa01dc0068a4b255a03dc37a8c8910290036000862903124b541d48981012e249c537863d15563ed46cb9487047a090c9478148800f00145398a07000e276400692ad0022005453480f7253e1bd44c7810f14dd005600480570002002400a80130022001c0414015800a00349568a4b000e27645398009000224ac51e957b0a7e08144df919b09750046002800d255a292c5308a07000e27641898a730012251c00082750b8e44e455c8a3d0e0a004c4df826d00f617cc493801114d203dc83185d10e16180c40b401194de09ac000802f27f20f840e9833e801b00140008009075200440028a07000e2764539800900020034534929f14de109c135400d800a00241578a730fba003405e82c9159a29ba006c0070dae122a003c005000200241d48007002a4ab400b800d1029005e52580010b8a13ac26882f700ee156c04d80131255005600083a90023135c40a890d001b1bd407b40078012000419b8005000e292c89c807717be0aa41354007800a29840048a730002001c4df800d0b3203dc37b8a6f006e0302003c00900020cdc0028aad09ea001c965400d80022b5c2f785f109120bdc2af829a80130014004800d00224ba40198011001a001497482ab011a24744f880010732002400a8a4b255a171c77c8555137e112c31b82a30cc605dc5b040158022003400292e90556023448e8009003e1332008c00d001200144f88a7300020044534869b002a005c9568021007a286c01182fd0b7e006c77d4023800a0024006801513e20004539801114d21a6c00b92ad004200f40128a9c8043292c53481db14e6251c0008405147a017429f8a6f0c121e9c55d82530069005e00084d7249e3d8401187e11436010c2b980ff088d0056002800113e200240068015147a1a0452585c7198201f44df4015800a29cc00089f1001200340088a690d36165400a89bf25fe09aa00aca730a7e29a40ed89470002101477c808b14960114537860915764dd43d38f971311004627187210e8e28f400886f50bf50036004800513e229cc4a38a07007600345378017005600844ec8f9525d24a7c534801514964ab401686bd006201dc03082c300020e645b0880502ee04040994031800210143fc82b9056e06240c98397047e2fda016c0050012003400b802b00424ba45398a6f13b2281c01d89f1002a4ab4525800107321ad405b8947080a28f429f8eb71fa200b440a85c519fe18c4325803108961134332887303123fba018c4990ab614440448574805b1ad429f8fd11d6e0b0c00083990dea2d8440280110f5205dc080874d026601dc15c8f7703ba166c171813f05cd00860158017000a00345378a07001227c45398947000210140ed833d005a292c956803114d2182434d875f157606c401a8a3d05fa1b2c01085bf041e08440c48277221a3e4c3d140358a7e42747cb9375175a)) (q (ReplayFast.packedGroup 3 0x1fe459887ed14c227c44ec8a4b14d2087c55c8ddb1d9a1be2008c00110861cb40088a9d0002210c0018b2523fa4b9459e40119c3a0002004c001000a210c004801107320f7c46782ab011a00541998dad052e10dc14e822680232a74004c001000a035c00482a105dd00260068004800700040028843053e003c00480030e5a1b245e1915f0032004c008801680330004421872d294213e47fb4011800a002400186c90e5a00048af8843053e332449280e50c661ddc2ee8ed100aa0042004c3ef0001000e002800116b2001400780011086000c04f800900260064525892b18ea00042aa85c50a062a72009c07d0251) (q (ReplayFast.packedGroup 2 0x44003800116b2001c0068007001e000c00492ad18ea162c7a48e128013000c003800f0fda292c26685c71e92139a001c007001e1e5c004803b00061fe475182d10db2004c2c580cf1272278c52089cb148608b491181bd18ca335c88684e90696045c37c4013801200ec003800f05a21b640018ea30f2e) (ReplayFast.packedGroup 0 0x8f0002000c002800706562a72003c0010656210c0054003800e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2176902 : (runProg 6 (evenMask 217) (s2176902,get4 s2176902 0) p2176902).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z315 := (m.sepC 7 (by decide))
  have Z316 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z317 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z318 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z319 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z342 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z343 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z344 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z345 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z592 := (m.upC 12 0 [14, 8, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z886 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1327 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1733 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1736 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2241 := (m.upC 43 0 [47, 35, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2446 := (m.upC 47 0 [45, 43, 39] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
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
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h48 h58 h59 h60 h61 h64 h81 h97 h107 h112 h122 h125 h188
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u124 := (R u60 Z3052 60)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u105 := (R u121 (R u107 (R u97 Z2104 97) 107) 121)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2176902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3178,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z992,Z4072,Z992,Z992⟩,Z1585,(R u48 Z2385 48)⟩,⟨⟨Z431,Z3413,Z431,Z431⟩,Z1176,Z1778,Z2638⟩,⟨⟨Z616,Z3757,Z616,Z616⟩,Z1374,(R u70 Z1951 70),Z2759⟩,⟨⟨(R u1 Z795 1),Z3991,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,(R u107 (R Z2220 u105 105) 107),Z2845⟩⟩,⟨⟨⟨Z187,Z3231,Z187,Z187⟩,⟨Z1039,Z4093,Z1039,Z1039⟩,Z1621,(R u48 Z2446 48)⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,Z1210,(R Z1825 u164 164),(R u60 Z2655 60)⟩,⟨⟨(R u70 Z664 70),Z3871,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u60 Z1391 60),(R u71 Z1997 71),Z2783⟩,⟨⟨Z884,Z4013,Z884,Z884⟩,Z1516,(R u107 Z2258 107),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3299,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u70 Z1093 70),Z4116,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u97 (R u65 Z1676 65) 97),Z2557⟩,⟨⟨(R Z549 u140 140),Z3599,(R Z549 u140 140),(R Z549 u140 140)⟩,Z1297,Z1851,Z2679⟩,⟨⟨(R u7 Z704 7),Z3929,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1424 u124 124),Z2034,Z2803⟩,⟨⟨Z911,Z4032,Z911,Z911⟩,Z1537,(R (R Z2327 u105 105) u125 125),Z2904⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3352,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u71 Z1139 71),Z4152,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u97 Z1724 97),(R Z2591 u122 122)⟩,⟨⟨Z567,Z3645,Z567,Z567⟩,Z1339,(R u6 Z1918 6),Z2730⟩,⟨⟨Z745,Z3969,Z745,Z745⟩,Z1468,Z2158,Z2823⟩,⟨⟨Z957,Z4051,Z957,Z957⟩,Z1562,Z2348,(R u121 (R u107 Z3041 107) 121)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3200,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z998,Z4077,Z998,Z998⟩,Z1590,(R Z2408 u43 43)⟩,⟨⟨Z440,Z3424,Z440,Z440⟩,Z1186,(R u107 (R u97 Z1786 97) 107),Z2643⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z3817,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,Z1378,(R u7 Z1967 7),Z2765⟩,⟨⟨Z845,Z3997,Z845,Z845⟩,Z1499,(R u48 Z2234 48),Z2850⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3245,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R (R Z1056 u69 69) u81 81),Z4098,(R (R Z1056 u69 69) u81 81),(R (R Z1056 u69 69) u81 81)⟩,Z1628,(R (R u48 Z2457 48) u176 176)⟩,⟨⟨(R Z496 u43 43),Z3501,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u121 Z1249 121),Z1834,Z2659⟩,⟨⟨(R u70 Z673 70),Z3900,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u60 Z1395 60),(R u71 Z2003 71),Z2787⟩,⟨⟨(R (R Z894 u66 66) u81 81),Z4017,(R (R Z894 u66 66) u81 81),(R (R Z894 u66 66) u81 81)⟩,Z1520,(R u61 Z2279 61),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3315 u112 112) u124 124),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u70 Z1100 70),Z4121,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u97 Z1687 97) u105 105),(R (R (R Z2565 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z553 u140 140),Z3610,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1303,(R (R Z1875 u5 5) u33 33),Z2686⟩,⟨⟨(R u71 Z717 71),Z3940,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1428,Z2049,Z2807⟩,⟨⟨Z921,Z4036,Z921,Z921⟩,Z1541,(R u48 Z2331 48),Z2909⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3373,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4157,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1731,Z2613⟩,⟨⟨Z575,Z3663,Z575,Z575⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1924 6),Z2742⟩,⟨⟨(R u48 Z752 48),Z3979,(R u48 Z752 48),(R u48 Z752 48)⟩,(R Z1478 u125 125),(R (R Z2166 u105 105) u122 122),Z2832⟩,⟨⟨(R Z975 u148 148),Z4057,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1566,Z2362,(R u61 (R u57 Z3112 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3207 u122 122) u125 125),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z1002,Z4083,Z1002,Z1002⟩,(R (R Z1610 u64 64) u160 160),Z2422⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,Z1193,Z1801,Z2647⟩,⟨⟨(R u6 Z644 6),Z3824,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u60 Z1382 60),(R u7 Z1976 7),Z2770⟩,⟨⟨Z854,Z4003,Z854,Z854⟩,Z1506,Z2238,Z2856⟩⟩,⟨⟨⟨(R u6 Z261 6),(R Z3258 u125 125),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u6 Z1071 6),Z4104,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1634,(R (R (R u48 Z2461 48) u64 64) u176 176)⟩,⟨⟨(R u107 Z510 107),Z3521,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1283,Z1842,Z2663⟩,⟨⟨(R u70 Z679 70),Z3909,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1406,(R u48 Z2013 48),Z2792⟩,⟨⟨Z898,Z4021,Z898,Z898⟩,Z1526,(R (R Z2298 u41 41) u173 173),Z2892⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3319,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1110,Z4135,Z1110,Z1110⟩,Z1707,Z2571⟩,⟨⟨Z557,Z3632,Z557,Z557⟩,Z1312,Z1886,(R Z2695 u124 124)⟩,⟨⟨(R u71 Z726 71),Z3949,(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1449 u25 25) u157 157),Z2117,Z2811⟩,⟨⟨Z942,Z4042,Z942,Z942⟩,Z1546,Z2335,(R u121 Z2938 121)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3380,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1155 71),Z4163,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1746,(R (R (R Z2618 u49 49) u59 59) u179 179)⟩,⟨⟨Z579,Z3696,Z579,Z579⟩,Z1359,(R u70 Z1938 70),(R Z2751 u125 125)⟩,⟨⟨Z766,Z3983,Z766,Z766⟩,Z1482,(R u107 Z2201 107),Z2836⟩,⟨⟨Z979,Z4062,Z979,Z979⟩,Z1571,Z2374,(R u61 (R u57 Z3122 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3211,Z161,Z161⟩,⟨(R Z1027 u5 5),Z4088,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1614,(R Z2432 u112 112)⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3471,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1200,(R Z1820 u164 164),Z2651⟩,⟨⟨(R u6 Z651 6),Z3866,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1387,(R u71 Z1988 71),Z2778⟩,⟨⟨Z863,Z4007,Z863,Z863⟩,Z1511,(R u60 (R u48 Z2242 48) 60),Z2862⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3262,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u6 Z1077 6),Z4109,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1638,(R u121 Z2525 121)⟩,⟨⟨Z529,Z3547,Z529,Z529⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),Z1847,(R u60 Z2667 60)⟩,⟨⟨(R u7 Z691 7),Z3917,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1413,(R u48 Z2022 48),Z2797⟩,⟨⟨Z903,Z4027,Z903,Z903⟩,Z1533,Z2317,Z2899⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3326,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1122 7),Z4147,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1718 u33 33),Z2583⟩,⟨⟨Z562,Z3639,Z562,Z562⟩,(R Z1320 u122 122),(R u97 Z1895 97),Z2700⟩,⟨⟨(R u71 Z732 71),Z3957,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1460,(R (R (R Z2141 u41 41) u58 58) u170 170),Z2815⟩,⟨⟨(R (R Z950 u67 67) u81 81),Z4047,(R (R Z950 u67 67) u81 81),(R (R Z950 u67 67) u81 81)⟩,Z1558,(R u48 Z2342 48),(R u121 (R u107 Z3037 107) 121)⟩⟩,⟨⟨⟨Z424,Z3386,Z424,Z424⟩,Z1168,(R u97 Z1773 97),Z2625⟩,⟨⟨(R Z601 u5 5),Z3752,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1370,(R u70 Z1946 70),Z2755⟩,⟨⟨(R Z787 u112 112),Z3987,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1486,(R u107 Z2214 107),Z2840⟩,⟨⟨Z986,Z4066,Z986,Z986⟩,Z1576,(R Z2379 u112 112),Z3158⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z993,Z4073,Z993,Z993⟩,Z1586,(R u48 Z2386 48)⟩,⟨⟨Z433,Z3415,Z433,Z433⟩,Z1178,(R u107 Z1780 107),Z2639⟩,⟨⟨Z622,Z3810,Z622,Z622⟩,Z1375,Z1952,Z2760⟩,⟨⟨(R u1 Z798 1),Z3992,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R u107 Z2221 107),Z2846⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R (R (R Z3236 u59 59) u64 64) u191 191),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,⟨Z1045,Z4095,Z1045,Z1045⟩,Z1622,(R u48 Z2448 48)⟩,⟨⟨Z477,Z3495,Z477,Z477⟩,Z1212,Z1828,(R u60 Z2656 60)⟩,⟨⟨(R u70 Z667 70),Z3872,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1392,(R u71 Z1999 71),Z2784⟩,⟨⟨Z886,Z4014,Z886,Z886⟩,Z1517,Z2264,(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3305,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u70 Z1095 70),Z4117,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u97 (R u65 Z1679 65) 97),Z2560⟩,⟨⟨(R Z550 u140 140),Z3602,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1298,Z1852,Z2680⟩,⟨⟨(R u7 Z706 7),Z3931,(R u7 Z706 7),(R u7 Z706 7)⟩,(R Z1425 u124 124),Z2038,Z2804⟩,⟨⟨Z913,Z4033,Z913,Z913⟩,Z1538,(R (R Z2328 u105 105) u125 125),Z2906⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3353,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4153,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u97 Z1725 97),(R Z2592 u122 122)⟩,⟨⟨Z568,Z3647,Z568,Z568⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u6 Z1920 6),Z2733⟩,⟨⟨(R u48 Z746 48),Z3971,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1471,Z2161,Z2824⟩,⟨⟨Z963,Z4052,Z963,Z963⟩,Z1563,Z2354,(R u61 (R u57 Z3106 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3204,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z999,Z4078,Z999,Z999⟩,Z1595,(R u107 Z2419 107)⟩,⟨⟨Z442,Z3425,Z442,Z442⟩,Z1187,(R u107 Z1789 107),Z2644⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z3818,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R u60 Z1379 60),(R u7 Z1968 7),Z2766⟩,⟨⟨Z847,Z3998,Z847,Z847⟩,Z1500,(R u60 (R u48 Z2235 48) 60),Z2853⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3246,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z1057,Z4100,Z1057,Z1057⟩,Z1629,(R (R (R u48 Z2458 48) u64 64) u176 176)⟩,⟨⟨(R Z500 u43 43),Z3505,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u121 Z1255 121),Z1835,Z2660⟩,⟨⟨(R u70 Z674 70),Z3903,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1402,(R u71 Z2004 71),Z2788⟩,⟨⟨(R (R Z895 u66 66) u81 81),Z4018,(R (R Z895 u66 66) u81 81),(R (R Z895 u66 66) u81 81)⟩,Z1522,(R u61 Z2284 61),Z2887⟩⟩,⟨⟨⟨(R u7 Z287 7),(R (R Z3316 u112 112) u124 124),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u70 Z1102 70),Z4122,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨Z554,Z3611,Z554,Z554⟩,Z1306,(R u97 Z1879 97),Z2689⟩,⟨⟨(R u71 Z720 71),Z3943,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u61 Z1432 61),(R Z2059 u112 112),Z2808⟩,⟨⟨Z929,Z4037,Z929,Z929⟩,Z1543,(R u48 Z2332 48),Z2910⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3375,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4158,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1733,(R (R (R Z2615 u49 49) u59 59) u179 179)⟩,⟨⟨Z576,Z3668,Z576,Z576⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R u6 Z1925 6),(R Z2747 u125 125)⟩,⟨⟨(R u48 Z755 48),Z3980,(R u48 Z755 48),(R u48 Z755 48)⟩,(R Z1479 u125 125),(R (R Z2167 u105 105) u122 122),Z2833⟩,⟨⟨(R Z976 u148 148),Z4058,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1567,Z2363,(R u61 (R u57 Z3116 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z3208 u125 125),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z1003,Z4084,Z1003,Z1003⟩,(R (R Z1611 u64 64) u160 160),Z2424⟩,⟨⟨Z460,Z3446,Z460,Z460⟩,Z1194,Z1803,Z2648⟩,⟨⟨(R u6 Z647 6),Z3825,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u60 Z1384 60),(R u7 Z1977 7),Z2771⟩,⟨⟨Z856,Z4004,Z856,Z856⟩,Z1508,(R u60 Z2239 60),Z2857⟩⟩,⟨⟨⟨(R u6 Z262 6),(R Z3259 u125 125),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u6 Z1073 6),Z4106,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1635,(R u121 Z2516 121)⟩,⟨⟨(R u107 Z519 107),Z3524,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1286,Z1843,(R u60 Z2664 60)⟩,⟨⟨Z682,Z3911,Z682,Z682⟩,Z1407,(R u48 Z2016 48),Z2793⟩,⟨⟨Z899,Z4023,Z899,Z899⟩,Z1528,Z2304,Z2893⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3320,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1710,Z2577⟩,⟨⟨Z558,Z3633,Z558,Z558⟩,(R Z1317 u122 122),(R u97 Z1889 97),(R Z2697 u124 124)⟩,⟨⟨(R u71 Z727 71),Z3951,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1456,Z2135,Z2812⟩,⟨⟨(R (R Z945 u67 67) u81 81),Z4043,(R (R Z945 u67 67) u81 81),(R (R Z945 u67 67) u81 81)⟩,Z1547,Z2336,(R u121 Z2943 121)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3382,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u71 Z1156 71),Z4164,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1752,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z580,Z3743,Z580,Z580⟩,Z1360,(R u70 Z1940 70),(R Z2752 u125 125)⟩,⟨⟨Z768,Z3984,Z768,Z768⟩,Z1483,(R u107 Z2203 107),Z2837⟩,⟨⟨Z981,Z4063,Z981,Z981⟩,Z1572,(R Z2376 u112 112),(R u61 (R u57 Z3123 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z162,(R u61 Z3225 61),Z162,Z162⟩,⟨(R Z1028 u5 5),Z4089,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1617,(R u48 Z2437 48)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3472,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1202,(R Z1821 u164 164),(R u60 Z2652 60)⟩,⟨⟨(R u6 Z653 6),Z3867,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u60 Z1388 60),(R u71 Z1991 71),Z2780⟩,⟨⟨Z866,Z4008,Z866,Z866⟩,Z1512,(R u60 Z2243 60),Z2863⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z3263 u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u70 Z1086 70),Z4111,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1639,(R u121 (R u97 Z2528 97) 121)⟩,⟨⟨Z532,Z3548,Z532,Z532⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),Z1848,Z2674⟩,⟨⟨(R u7 Z694 7),Z3921,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1415,Z2023,Z2800⟩,⟨⟨Z905,Z4028,Z905,Z905⟩,Z1534,(R (R Z2323 u105 105) u125 125),Z2900⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3327,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u97 Z1720 97),Z2586⟩,⟨⟨Z563,Z3641,Z563,Z563⟩,(R Z1321 u122 122),(R Z1902 u69 69),(R u61 Z2702 61)⟩,⟨⟨Z735,Z3961,Z735,Z735⟩,Z1462,(R (R Z2143 u58 58) u170 170),Z2817⟩,⟨⟨Z951,Z4048,Z951,Z951⟩,Z1559,(R u48 Z2343 48),(R u121 Z3038 121)⟩⟩,⟨⟨⟨Z425,Z3388,Z425,Z425⟩,Z1170,(R u107 (R u97 Z1774 97) 107),Z2626⟩,⟨⟨(R Z602 u5 5),Z3753,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1371,(R u70 Z1947 70),Z2756⟩,⟨⟨(R Z789 u112 112),Z3988,(R Z789 u112 112),(R Z789 u112 112)⟩,Z1487,(R u107 (R Z2217 u105 105) 107),Z2841⟩,⟨⟨Z988,Z4068,Z988,Z988⟩,Z1578,(R Z2381 u112 112),(R u61 Z3166 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z3198,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,⟨Z995,Z4075,Z995,Z995⟩,Z1587,(R u48 Z2390 48)⟩,⟨⟨Z434,Z3417,Z434,Z434⟩,Z1181,(R u107 (R u97 Z1783 97) 107),Z2641⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z3811,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1376,Z1958,Z2761⟩,⟨⟨(R u1 Z804 1),Z3993,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1496,(R u107 (R Z2222 u105 105) 107),Z2847⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3242,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,⟨(R (R Z1051 u69 69) u81 81),Z4096,(R (R Z1051 u69 69) u81 81),(R (R Z1051 u69 69) u81 81)⟩,Z1623,(R u48 Z2450 48)⟩,⟨⟨Z480,Z3498,Z480,Z480⟩,Z1213,Z1830,Z2657⟩,⟨⟨(R u70 Z668 70),Z3895,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u60 Z1393 60),(R u71 Z2000 71),Z2785⟩,⟨⟨Z889,Z4015,Z889,Z889⟩,Z1518,(R (R Z2275 u112 112) u124 124),(R (R Z2883 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),(R (R Z3311 u112 112) u124 124),(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,⟨(R u70 Z1097 70),Z4118,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u97 (R u65 Z1682 65) 97),(R (R (R Z2562 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z551 u140 140),Z3603,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1300,Z1860,Z2683⟩,⟨⟨(R Z709 u143 143),Z3935,(R Z709 u143 143),(R Z709 u143 143)⟩,(R Z1426 u124 124),Z2040,Z2805⟩,⟨⟨Z916,Z4034,Z916,Z916⟩,Z1539,Z2329,Z2907⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3359,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4154,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u97 Z1727 97),(R Z2593 u122 122)⟩,⟨⟨Z569,Z3651,Z569,Z569⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u6 Z1921 6),Z2736⟩,⟨⟨(R u48 Z749 48),Z3975,(R u48 Z749 48),(R u48 Z749 48)⟩,(R Z1476 u125 125),(R (R Z2164 u105 105) u122 122),Z2829⟩,⟨⟨(R Z973 u148 148),Z4054,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1564,Z2360,(R u61 (R u57 Z3110 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R Z3205 u122 122) u125 125),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z1000,Z4079,Z1000,Z1000⟩,Z1601,(R u107 Z2420 107)⟩,⟨⟨Z443,Z3427,Z443,Z443⟩,Z1190,Z1799,Z2645⟩,⟨⟨Z633,Z3820,Z633,Z633⟩,Z1380,(R u7 Z1971 7),Z2767⟩,⟨⟨Z849,Z4001,Z849,Z849⟩,Z1502,(R u48 Z2236 48),Z2854⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3247,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u6 Z1063 6),Z4101,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1631,(R (R (R u48 Z2459 48) u64 64) u176 176)⟩,⟨⟨Z506,Z3517,Z506,Z506⟩,(R (R Z1263 u73 73) u81 81),Z1837,(R u60 Z2661 60)⟩,⟨⟨(R u70 Z676 70),Z3905,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1403,Z2005,Z2790⟩,⟨⟨(R (R Z896 u66 66) u81 81),Z4019,(R (R Z896 u66 66) u81 81),(R (R Z896 u66 66) u81 81)⟩,Z1523,(R u61 Z2286 61),Z2890⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3317,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1103 70),Z4133,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1704,Z2568⟩,⟨⟨Z555,Z3612,Z555,Z555⟩,Z1307,(R u97 Z1883 97),Z2692⟩,⟨⟨(R u71 Z721 71),Z3945,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u61 Z1437 61),(R Z2061 u112 112),Z2809⟩,⟨⟨Z931,Z4039,Z931,Z931⟩,Z1544,(R u48 Z2333 48),Z2911⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3376,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4160,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1736,(R (R (R Z2616 u49 49) u59 59) u179 179)⟩,⟨⟨Z577,Z3689,Z577,Z577⟩,Z1353,(R Z1926 u166 166),(R Z2748 u125 125)⟩,⟨⟨(R u48 Z758 48),Z3981,(R u48 Z758 48),(R u48 Z758 48)⟩,(R Z1480 u125 125),(R (R Z2168 u105 105) u122 122),Z2834⟩,⟨⟨(R Z977 u148 148),Z4059,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1569,Z2365,(R u61 (R u57 Z3117 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R (R Z3209 u122 122) u125 125),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z1004,Z4085,Z1004,Z1004⟩,(R (R Z1612 u64 64) u160 160),(R u107 Z2425 107)⟩,⟨⟨Z463,Z3469,Z463,Z463⟩,Z1196,Z1806,(R u60 Z2649 60)⟩,⟨⟨(R u6 Z648 6),Z3854,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u60 Z1385 60),(R u7 Z1978 7),Z2776⟩,⟨⟨Z858,Z4005,Z858,Z858⟩,Z1509,(R u60 (R u48 Z2240 48) 60),Z2858⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z3260 u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u6 Z1074 6),Z4107,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1636,(R u121 Z2519 121)⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3545,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),Z1845,(R u60 Z2665 60)⟩,⟨⟨Z686,Z3913,Z686,Z686⟩,Z1409,Z2017,Z2794⟩,⟨⟨Z900,Z4025,Z900,Z900⟩,Z1531,Z2306,Z2894⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3321,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1118 7),Z4138,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R Z1715 u33 33),Z2579⟩,⟨⟨Z560,Z3635,Z560,Z560⟩,(R Z1318 u122 122),(R u97 Z1890 97),(R Z2698 u124 124)⟩,⟨⟨(R u71 Z729 71),Z3953,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1457,(R (R (R Z2138 u41 41) u58 58) u170 170),Z2813⟩,⟨⟨(R (R Z947 u67 67) u81 81),Z4044,(R (R Z947 u67 67) u81 81),(R (R Z947 u67 67) u81 81)⟩,Z1552,(R u48 Z2340 48),(R (R (R u121 (R Z2945 u105 105) 121) u122 122) u125 125)⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3384,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z1158,Z4167,Z1158,Z1158⟩,(R (R Z1768 u33 33) u43 43),(R (R (R Z2620 u49 49) u59 59) u179 179)⟩,⟨⟨Z586,Z3746,Z586,Z586⟩,Z1365,(R u70 Z1941 70),Z2753⟩,⟨⟨Z771,Z3985,Z771,Z771⟩,Z1484,(R u107 Z2205 107),Z2838⟩,⟨⟨Z982,Z4064,Z982,Z982⟩,Z1573,(R Z2377 u112 112),(R u61 (R u57 Z3124 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z163,(R u61 Z3226 61),Z163,Z163⟩,⟨Z1032,Z4090,Z1032,Z1032⟩,Z1618,(R u48 Z2439 48)⟩,⟨⟨(R (R Z471 u66 66) u73 73),Z3488,(R (R Z471 u66 66) u73 73),(R (R Z471 u66 66) u73 73)⟩,Z1204,(R Z1823 u164 164),Z2653⟩,⟨⟨(R Z656 u142 142),Z3868,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1389,(R u71 Z1993 71),Z2781⟩,⟨⟨Z868,Z4011,Z868,Z868⟩,Z1513,(R u107 Z2251 107),Z2869⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3292,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u70 Z1089 70),Z4112,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u97 (R u65 Z1670 65) 97),(R u121 (R u97 Z2531 97) 121)⟩,⟨⟨Z538,Z3550,Z538,Z538⟩,(R (R Z1295 u58 58) u154 154),Z1849,Z2676⟩,⟨⟨(R u7 Z695 7),Z3925,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1418,(R u48 Z2025 48),Z2801⟩,⟨⟨Z907,Z4030,Z907,Z907⟩,Z1535,(R (R Z2325 u105 105) u125 125),Z2902⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3328,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,⟨(R u7 Z1129 7),Z4149,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u97 Z1721 97),(R Z2588 u122 122)⟩,⟨⟨Z564,Z3642,Z564,Z564⟩,Z1322,Z1905,(R (R Z2723 u49 49) u181 181)⟩,⟨⟨Z739,Z3965,Z739,Z739⟩,Z1465,Z2154,Z2818⟩,⟨⟨Z952,Z4049,Z952,Z952⟩,Z1560,(R u48 Z2345 48),(R u121 (R u107 Z3039 107) 121)⟩⟩,⟨⟨⟨Z427,Z3390,Z427,Z427⟩,Z1172,(R u97 Z1775 97),Z2627⟩,⟨⟨Z609,Z3754,Z609,Z609⟩,Z1372,(R u70 Z1949 70),Z2757⟩,⟨⟨(R Z790 u112 112),Z3989,(R Z790 u112 112),(R Z790 u112 112)⟩,Z1488,(R u107 (R Z2218 u105 105) 107),Z2843⟩,⟨⟨Z989,Z4070,Z989,Z989⟩,Z1579,Z2382,(R u61 Z3167 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3199,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z996,Z4076,Z996,Z996⟩,Z1589,(R u48 Z2392 48)⟩,⟨⟨Z437,Z3422,Z437,Z437⟩,Z1184,(R u97 Z1784 97),Z2642⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z3816,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1377,(R u7 Z1965 7),Z2764⟩,⟨⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z3994,(R (R (R Z814 u25 25) u49 49) u145 145),(R (R (R Z814 u25 25) u49 49) u145 145)⟩,Z1497,Z2223,Z2849⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3244,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,⟨(R (R Z1053 u69 69) u81 81),Z4097,(R (R Z1053 u69 69) u81 81),(R (R Z1053 u69 69) u81 81)⟩,Z1626,(R (R (R u48 Z2456 48) u64 64) u176 176)⟩,⟨⟨Z486,Z3500,Z486,Z486⟩,(R u121 Z1246 121),Z1833,(R u60 Z2658 60)⟩,⟨⟨(R u70 Z670 70),Z3899,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 Z1394 60),(R u71 Z2002 71),Z2786⟩,⟨⟨(R (R Z892 u66 66) u81 81),Z4016,(R (R Z892 u66 66) u81 81),(R (R Z892 u66 66) u81 81)⟩,Z1519,Z2276,(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3313 u112 112) u124 124),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u70 Z1099 70),Z4119,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u97 (R u65 Z1685 65) 97),(R (R (R Z2563 u49 49) u58 58) u178 178)⟩,⟨⟨(R Z552 u140 140),Z3608,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1301,(R (R Z1874 u5 5) u33 33),Z2685⟩,⟨⟨(R u71 Z714 71),Z3937,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1427 u124 124),Z2043,Z2806⟩,⟨⟨Z919,Z4035,Z919,Z919⟩,Z1540,(R u48 Z2330 48),Z2908⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3372,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4156,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1730,Z2594⟩,⟨⟨Z574,Z3661,Z574,Z574⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R u6 Z1923 6),Z2739⟩,⟨⟨Z751,Z3977,Z751,Z751⟩,(R Z1477 u125 125),(R Z2165 u105 105),Z2830⟩,⟨⟨(R Z974 u148 148),Z4056,(R Z974 u148 148),(R Z974 u148 148)⟩,Z1565,Z2361,(R u61 (R u57 Z3111 57) 61)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3206 u122 122) u125 125),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z1001,Z4081,Z1001,Z1001⟩,(R (R Z1609 u64 64) u160 160),(R u107 Z2421 107)⟩,⟨⟨Z446,Z3443,Z446,Z446⟩,Z1191,Z1800,Z2646⟩,⟨⟨(R u6 Z638 6),Z3823,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1381,(R u7 Z1973 7),Z2768⟩,⟨⟨Z850,Z4002,Z850,Z850⟩,Z1505,(R u60 Z2237 60),Z2855⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3255,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u6 Z1069 6),Z4102,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1633,(R (R (R u48 Z2460 48) u64 64) u176 176)⟩,⟨⟨(R u107 Z507 107),Z3519,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1269,Z1839,(R u60 Z2662 60)⟩,⟨⟨(R u70 Z677 70),Z3907,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1404,Z2011,Z2791⟩,⟨⟨(R Z897 u66 66),Z4020,(R Z897 u66 66),(R Z897 u66 66)⟩,Z1525,(R u61 Z2292 61),Z2891⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3318,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1105,Z4134,Z1105,Z1105⟩,Z1705,Z2570⟩,⟨⟨Z556,Z3613,Z556,Z556⟩,Z1309,(R u97 Z1884 97),(R Z2694 u124 124)⟩,⟨⟨(R u71 Z723 71),Z3947,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u61 Z1443 61),(R Z2063 u112 112),Z2810⟩,⟨⟨Z933,Z4041,Z933,Z933⟩,Z1545,Z2334,(R u121 Z2936 121)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3378,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4161,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R Z1745 u66 66),(R (R Z2617 u49 49) u179 179)⟩,⟨⟨Z578,Z3690,Z578,Z578⟩,Z1354,(R u70 Z1935 70),(R Z2750 u125 125)⟩,⟨⟨Z760,Z3982,Z760,Z760⟩,Z1481,(R Z2169 u122 122),Z2835⟩,⟨⟨Z978,Z4061,Z978,Z978⟩,Z1570,Z2372,(R u61 (R u57 Z3118 57) 61)⟩⟩⟩,⟨⟨⟨⟨Z141,(R Z3210 u122 122),Z141,Z141⟩,⟨(R Z1025 u5 5),Z4086,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1613 u64 64) u160 160),(R u107 Z2427 107)⟩,⟨⟨Z466,Z3470,Z466,Z466⟩,Z1198,Z1812,Z2650⟩,⟨⟨(R u6 Z650 6),Z3865,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1386,(R Z1979 u167 167),Z2777⟩,⟨⟨Z860,Z4006,Z860,Z860⟩,Z1510,(R u48 Z2241 48),Z2859⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z3261 u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u6 Z1076 6),Z4108,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1637,(R u121 (R u97 Z2522 97) 121)⟩,⟨⟨Z527,Z3546,Z527,Z527⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),Z1846,Z2666⟩,⟨⟨(R u7 Z688 7),Z3915,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1412,(R u48 Z2019 48),Z2796⟩,⟨⟨Z902,Z4026,Z902,Z902⟩,Z1532,Z2311,Z2896⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3322,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1120 7),Z4139,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1716 u33 33),Z2580⟩,⟨⟨Z561,Z3637,Z561,Z561⟩,(R Z1319 u122 122),Z1892,(R Z2699 u124 124)⟩,⟨⟨(R u71 Z730 71),Z3955,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1459,(R (R (R Z2140 u41 41) u58 58) u170 170),Z2814⟩,⟨⟨(R (R Z948 u67 67) u81 81),Z4046,(R (R Z948 u67 67) u81 81),(R (R Z948 u67 67) u81 81)⟩,Z1553,(R u48 Z2341 48),(R u121 Z3036 121)⟩⟩,⟨⟨⟨Z421,Z3385,Z421,Z421⟩,Z1163,(R (R Z1772 u33 33) u43 43),Z2621⟩,⟨⟨Z592,Z3749,Z592,Z592⟩,Z1369,(R u70 Z1944 70),Z2754⟩,⟨⟨Z777,Z3986,Z777,Z777⟩,Z1485,(R u107 Z2206 107),Z2839⟩,⟨⟨Z984,Z4065,Z984,Z984⟩,Z1575,(R Z2378 u112 112),(R u61 Z3129 61)⟩⟩⟩,⟨⟨⟨⟨Z164,(R u61 Z3227 61),Z164,Z164⟩,⟨Z1034,Z4091,Z1034,Z1034⟩,Z1620,(R u48 Z2444 48)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3489,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1207,(R Z1824 u164 164),Z2654⟩,⟨⟨(R u70 Z661 70),Z3870,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u60 Z1390 60),(R u71 Z1994 71),Z2782⟩,⟨⟨Z882,Z4012,Z882,Z882⟩,Z1514,(R u107 Z2253 107),Z2875⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3294,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u70 Z1091 70),Z4114,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u97 (R u65 Z1673 65) 97),Z2541⟩,⟨⟨Z544,Z3551,Z544,Z544⟩,Z1296,Z1850,Z2677⟩,⟨⟨(R u7 Z703 7),Z3927,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1423 u124 124),(R u48 Z2028 48),Z2802⟩,⟨⟨Z909,Z4031,Z909,Z909⟩,Z1536,(R Z2326 u125 125),Z2903⟩⟩,⟨⟨⟨Z315,Z3351,Z315,Z315⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u97 Z1722 97),(R Z2589 u122 122)⟩,⟨⟨Z566,Z3644,Z566,Z566⟩,Z1327,(R u6 Z1912 6),Z2729⟩,⟨⟨(R u48 Z743 48),Z3967,(R u48 Z743 48),(R u48 Z743 48)⟩,Z1466,Z2156,Z2819⟩,⟨⟨Z954,Z4050,Z954,Z954⟩,Z1561,Z2346,(R u121 Z3040 121)⟩⟩,⟨⟨⟨Z428,Z3412,Z428,Z428⟩,Z1174,(R u107 Z1777 107),Z2630⟩,⟨⟨Z610,Z3756,Z610,Z610⟩,Z1373,(R u70 Z1950 70),Z2758⟩,⟨⟨(R Z791 u112 112),Z3990,(R Z791 u112 112),(R Z791 u112 112)⟩,Z1492,(R u107 (R Z2219 u105 105) 107),Z2844⟩,⟨⟨Z990,Z4071,Z990,Z990⟩,Z1581,(R u48 Z2384 48),(R u61 Z3168 61)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2176902 ok2176902)
