import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2476414 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 139104127590573) (lf 155653) (lf 155653)) (node (lf 2886000675) (lf 16107044869) (lf 2886000675) (lf 2886000675)) (lf 1548349) (lf 122610110881991)) (node (node (lf 385055) (lf 2056403) (lf 385055) (lf 385055)) (node (lf 252227970163589128) (lf 98966247473176) (lf 252227970163589128) (lf 252227970163589128)) (lf 6644392003) (lf 68725718605853)) (node (node (lf 1237015) (lf 17249067249) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 136354743648356) (lf 4228243495) (lf 4228243495)) (lf 1044953874094915720) (lf 17248788641)) (node (node (lf 120409073868947) (lf 3195187) (lf 120409073868947) (lf 120409073868947)) (lf 828761849185206420) (lf 1712335) (lf 131407143526567))) (node (node (node (lf 873787397950718084) (lf 8523735143) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 55528894275619) (lf 12080701492) (lf 55528894275619) (lf 55528894275619)) (lf 68723570810909) (lf 136903762043093)) (node (node (lf 270353) (lf 16980598971) (lf 270353) (lf 270353)) (node (lf 8560118009301034123428) (lf 125355600674856) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 55531042086981) (lf 16980353237)) (node (node (lf 7895918115861830975622) (lf 3178761) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 3288719401) (lf 1679437) (lf 6913024035)) (node (node (lf 10805813403) (lf 3162443) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 14430150867) (lf 136904835915945))) (node (node (node (lf 1237127) (lf 1080995317645164718) (lf 1237127) (lf 1237127)) (node (lf 125906229502117) (lf 16644104312) (lf 125906229502117) (lf 125906229502117)) (lf 4228341791) (lf 16711884953)) (node (node (lf 10134659219) (lf 141304224653533) (lf 10134659219) (lf 10134659219)) (node (lf 102266259726498) (lf 116560715481146) (lf 102266259726498) (lf 102266259726498)) (lf 56630687883331) (lf 12913288357382577569822)) (node (node (lf 101715094462613) (lf 3227925) (lf 101715094462613) (lf 101715094462613)) (lf 3557187619) (lf 14832771277) (lf 55531914428452)) (node (node (lf 2080595991) (lf 3342687) (lf 2080595991) (lf 2080595991)) (lf 16711622809) (lf 51132995510293) (lf 7315480619))) (node (node (node (lf 9887797121271134814212) (lf 132507192074449) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 11745435815) (lf 14362484822) (lf 11745435815) (lf 11745435815)) (lf 4228358177) (lf 121510733439131)) (node (node (lf 46732801187861) (lf 141304358985919) (lf 46732801187861) (lf 46732801187861)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 14564253893) (lf 140202699579551)) (node (node (lf 1269787) (lf 3162407) (lf 1269787) (lf 1269787)) (lf 33538661834773) (lf 7449862223) (lf 1892455)) (node (node (lf 14966841503) (lf 11274616837) (lf 14966841503) (lf 14966841503)) (lf 279256166205636650) (lf 972894631594852500) (lf 8389501005)))) (node (node (node (node (lf 548883) (lf 1135039063399170220) (lf 548883) (lf 548883)) (node (lf 11476967587) (lf 16912449541) (lf 11476967587) (lf 11476967587)) (lf 8389107771) (lf 8191327264458147414166)) (node (node (lf 1302673) (lf 1728691) (lf 1302673) (lf 1302673)) (node (lf 92919941079177) (lf 119856968712216) (lf 92919941079177) (lf 92919941079177)) (lf 14161584323) (lf 12839492372788972978204)) (node (node (lf 10256524826167014998022) (lf 17249018097) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702699) (lf 136354877866086) (lf 11879702699) (lf 11879702699)) (lf 6107537483) (lf 999920078052524192)) (node (node (lf 981886983952621714) (lf 3277117) (lf 981886983952621714) (lf 981886983952621714)) (lf 12416606359) (lf 16174948557) (lf 1071984270166999206))) (node (node (node (lf 303109) (lf 8523735087) (lf 303109) (lf 303109)) (node (lf 55528894341157) (lf 14228185172) (lf 55528894341157) (lf 55528894341157)) (lf 139100906021045) (lf 14564384921)) (node (node (lf 1319057) (lf 1144052860663316666) (lf 1319057) (lf 1319057)) (node (lf 8560118009301034107016) (lf 138549740404776) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 14295802051) (lf 139103053717709)) (node (node (lf 18143619768329) (lf 3195149) (lf 18143619768329) (lf 18143619768329)) (lf 7583703085) (lf 7315497035) (lf 15369789635)) (node (node (lf 10805813397) (lf 3342667) (lf 10805813397) (lf 10805813397)) (lf 31339638497305) (lf 14698602707) (lf 132506789388457))) (node (node (node (lf 9740061023700435124228) (lf 62129856946257) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 8412526040113556504708) (lf 17046757502) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 14161207443) (lf 1153060609606910172) (lf 14161207443) (lf 14161207443)) (node (lf 4094009387) (lf 126456320278586) (lf 4094009387) (lf 4094009387)) (lf 13893165251) (lf 14967070879)) (node (node (lf 119309428007063) (lf 3277079) (lf 119309428007063) (lf 119309428007063)) (lf 11289668610479358230546) (lf 15906611405) (lf 128108474425541)) (node (node (lf 6375596055) (lf 3187075) (lf 6375596055) (lf 6375596055)) (lf 1116994424494424216) (lf 414377900465750036) (lf 495455339215929386))) (node (node (node (lf 1286277) (lf 141303419314353) (lf 1286277) (lf 1286277)) (node (lf 127005338427555) (lf 15302008932) (lf 127005338427555) (lf 127005338427555)) (lf 34088887451696) (lf 138003676356763)) (node (node (lf 99516071190675) (lf 140204578824415) (lf 99516071190675) (lf 99516071190675)) (node (lf 12684992677) (lf 131955757547606) (lf 12684992677) (lf 12684992677)) (lf 14027382921) (lf 17248805085)) (node (node (lf 10404224882845128286226) (lf 3309863) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 270246767524986900) (lf 16040730831) (lf 60480052543558)) (node (node (lf 2214846489) (lf 12482723845) (lf 2214846489) (lf 2214846489)) (lf 279255615845777434) (lf 52232775721031) (lf 62129722662957)))) (node (node (node (node (lf 1335429) (lf 8523751535) (lf 1335429) (lf 1335429)) (node (lf 12013854883) (lf 1187847) (lf 12013854883) (lf 12013854883)) (lf 68723570860077) (lf 999917328870719638)) (node (node (lf 1433735) (lf 141303956185273) (lf 1433735) (lf 1433735)) (node (lf 128104984289447) (lf 136349643374616) (lf 128104984289447) (lf 128104984289447)) (lf 15235342531) (lf 16980353243)) (node (node (lf 118207768879251) (lf 3195139) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 138554572243056) (lf 11745452199) (lf 11745452199)) (lf 12175256455500821782594) (lf 1153042465383121056)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (lf 12819259543) (lf 6107603027) (lf 132506789404901))) (node (node (node (lf 1351813) (lf 132507192058063) (lf 1351813) (lf 1351813)) (node (lf 99517145063587) (lf 14630838362) (lf 99517145063587) (lf 99517145063587)) (lf 139100905971869) (lf 1777877)) (node (node (lf 1543675923) (lf 8389492796) (lf 1543675923) (lf 1543675923)) (node (lf 3959775267) (lf 117659824472116) (lf 3959775267) (lf 3959775267)) (lf 125908377182403) (lf 52232909938767)) (node (node (lf 18143619751945) (lf 3326221) (lf 18143619751945) (lf 18143619751945)) (lf 132503030849705) (lf 6241755205) (lf 1035953273856082082)) (node (node (lf 14832345237) (lf 3342673) (lf 14832345237) (lf 14832345237)) (lf 8120639529) (lf 14698569875) (lf 16712081641))) (node (node (node (lf 368657) (lf 508967238280806448) (lf 368657) (lf 368657)) (node (lf 56628003282983) (lf 11275477032) (lf 56628003282983) (lf 56628003282983)) (lf 12819325087) (lf 423388948615282762)) (node (node (lf 1220629) (lf 1153060608667254972) (lf 1220629) (lf 1220629)) (node (lf 7315267629) (lf 139650460008506) (lf 7315267629) (lf 7315267629)) (lf 15503843527) (lf 17114587343)) (node (node (lf 119309428007061) (lf 3277083) (lf 119309428007061) (lf 119309428007061)) (lf 12148170899) (lf 5436465223) (lf 130307766132901)) (node (node (lf 10805829783) (lf 1089543) (lf 10805829783) (lf 10805829783)) (lf 34638710399003) (lf 121510330785989) (lf 1941613))) (node (node (node (lf 1679517) (lf 9445818464107209818288) (lf 1679517) (lf 1679517)) (node (lf 1384489) (lf 16107315312) (lf 1384489) (lf 1384489)) (lf 32989107322912) (lf 9224371956933029609626)) (node (node (lf 117110136283283) (lf 1153061709118423230) (lf 117110136283283) (lf 117110136283283)) (node (lf 1433647) (lf 125358956118106) (lf 1433647) (lf 1433647)) (lf 14027366537) (lf 14967054497)) (node (node (lf 102815008792731) (lf 3244331) (lf 102815008792731) (lf 102815008792731)) (lf 103916265447603) (lf 14966972615) (lf 60480052314150)) (node (node (lf 10805829785) (lf 14362001413) (lf 10805829785) (lf 10805829785)) (lf 103916399583387) (lf 52232641372183) (lf 68726792429613)))) (node (node (node (node (lf 1597575) (lf 62129856897103) (lf 1597575) (lf 1597575)) (node (lf 8338730055520019054755) (lf 10201653272) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 8389107765) (lf 66526426882073)) (node (node (lf 1695919) (lf 136904768684216) (lf 1695919) (lf 1695919)) (node (lf 101716168319113) (lf 102265856147496) (lf 101716168319113) (lf 101716168319113)) (lf 1613893) (lf 121510733455517)) (node (node (lf 10671546515) (lf 3260675) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 139654889193596) (lf 16040452263) (lf 16040452263)) (lf 113263389532354) (lf 6778806339)) (node (node (lf 4093878293) (lf 3211591) (lf 4093878293) (lf 4093878293)) (lf 104465954128022) (lf 5839151171) (lf 136905372803303))) (node (node (node (lf 188423) (lf 140203773452495) (lf 188423) (lf 188423)) (node (lf 125906229436579) (lf 15436144742) (lf 125906229436579) (lf 125906229436579)) (lf 1135011022429847708) (lf 14564368537)) (node (node (lf 1812127763) (lf 68726725247036) (lf 1812127763) (lf 1812127763)) (node (lf 102815948431523) (lf 131953475846196) (lf 102815948431523) (lf 102815948431523)) (lf 125908377247941) (lf 69825364451359)) (node (node (lf 3246879172297385738248) (lf 3260687) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 1080961229026295952) (lf 13758980293) (lf 55531981545509)) (node (node (lf 2214846491) (lf 3342685) (lf 2214846491) (lf 2214846491)) (lf 12416622745) (lf 51132995625029) (lf 9150666052579048063144))) (node (node (node (lf 630789) (lf 132507192107241) (lf 630789) (lf 630789)) (node (lf 10847144907794593103878) (lf 12483436602) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 17114325167) (lf 122610379350227)) (node (node (lf 46732801122323) (lf 8523595838) (lf 46732801122323) (lf 46732801122323)) (node (lf 3984766962290204688420) (lf 126458065109076) (lf 3984766962290204688420) (lf 3984766962290204688420)) (lf 127008023044291) (lf 122610245099679)) (node (node (lf 7969822190145161576596) (lf 3178789) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 12550824099) (lf 6375989323) (lf 1062977070778040484)) (node (node (lf 12819095707) (lf 1089553) (lf 12819095707) (lf 12819095707)) (lf 34638576115755) (lf 121510330671253) (lf 7584194605))) (node (node (node (lf 385041) (lf 811059) (lf 385041) (lf 385041)) (node (lf 26940786647049) (lf 16912621692) (lf 26940786647049) (lf 26940786647049)) (lf 5570601027) (lf 51133398294605)) (node (node (lf 117110136348821) (lf 141304359002353) (lf 117110136348821) (lf 117110136348821)) (node (lf 7449485359) (lf 138553095848026) (lf 7449485359) (lf 7449485359)) (lf 15638143185) (lf 14832836817)) (node (node (lf 120409073885339) (lf 3211569) (lf 120409073885339) (lf 120409073885339)) (lf 101716973625493) (lf 1712209) (lf 131407277777095)) (node (node (lf 2617548835) (lf 15301640197) (lf 2617548835) (lf 2617548835)) (lf 9224227824150620029082) (lf 423386749323493398) (lf 132507057823917))))) (node (node (node (node (node (lf 286725) (lf 1135039063399366860) (lf 286725) (lf 286725)) (node (lf 3422871587) (lf 16107217008) (lf 3422871587) (lf 3422871587)) (lf 4094124085) (lf 122609976631447)) (node (node (lf 647199) (lf 2056371) (lf 647199) (lf 647199)) (node (lf 252227970163572744) (lf 102264782405656) (lf 252227970163572744) (lf 252227970163572744)) (lf 3615931174303144902723) (lf 68725718556749)) (node (node (lf 47830433718291) (lf 141304224751857) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 138553766936676) (lf 7449468967) (lf 7449468967)) (lf 1044953874766020744) (lf 17248755873)) (node (node (lf 837756402579759250) (lf 3227955) (lf 837756402579759250) (lf 837756402579759250)) (lf 846776247694688404) (lf 16174948559) (lf 127008828350631))) (node (node (node (lf 1089541) (lf 7449927759) (lf 1089541) (lf 1089541)) (node (lf 29140078370853) (lf 12482723847) (lf 29140078370853) (lf 29140078370853)) (lf 95509714816837451367415836) (lf 119311441764505)) (node (node (lf 401425) (lf 17114816731) (lf 401425) (lf 401425)) (node (lf 8560081976655523119240) (lf 126455112319016) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 11953868503918561476612) (lf 14832803997)) (node (node (lf 1253401) (lf 3211529) (lf 1253401) (lf 1253401)) (lf 7583703087) (lf 5436448843) (lf 811075)) (node (node (lf 10537361557) (lf 3195211) (lf 10537361557) (lf 10537361557)) (lf 3825639465) (lf 14698586323) (lf 15638257833))) (node (node (node (lf 1368199) (lf 1144046262788145326) (lf 1368199) (lf 1368199)) (node (lf 6641602578041397330052) (lf 16912449543) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 8523341883) (lf 16711884953)) (node (node (lf 10403094675) (lf 141304224653501) (lf 10403094675) (lf 10403094675)) (node (lf 1417261) (lf 117660227125306) (lf 1417261) (lf 1417261)) (lf 56630687948871) (lf 14967070935)) (node (node (lf 101715631349911) (lf 3277077) (lf 101715631349911) (lf 101715631349911)) (lf 3557187603) (lf 15906513101) (lf 486444291670442020)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 101716973658265) (lf 414379549934633028) (lf 7449894987))) (node (node (node (lf 1286289) (lf 141303419347177) (lf 1286289) (lf 1286289)) (node (lf 127005338443943) (lf 14630469649) (lf 127005338443943) (lf 127005338443943)) (lf 4228259873) (lf 122610245066907)) (node (node (lf 83417800140907063963435012) (lf 141304358887647) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879686309) (lf 119861129461846) (lf 11879686309) (lf 11879686309)) (lf 15637995717) (lf 9371950412022486253726)) (node (node (lf 50031738724379) (lf 3211559) (lf 50031738724379) (lf 50031738724379)) (lf 29140480991253) (lf 14027448523) (lf 61029808365639)) (node (node (lf 8191210140627843104918) (lf 11275378728) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636634) (lf 990909030104334484) (lf 8389500973)))) (node (node (node (node (lf 548899) (lf 1135037413527748780) (lf 548899) (lf 548899)) (node (lf 12013838499) (lf 16912523388) (lf 12013838499) (lf 12013838499)) (lf 33539064504365) (lf 999917878962176150)) (node (node (lf 1433745) (lf 137454121795762) (lf 1433745) (lf 1433745)) (node (lf 128104447402149) (lf 125354526933016) (lf 128104447402149) (lf 128104447402149)) (lf 15235326147) (lf 12839492372788570325020)) (node (node (lf 10256777031044682629126) (lf 1157564759124410608) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 11879702695) (lf 138553901154406) (lf 11879702695) (lf 11879702695)) (lf 50033081278531) (lf 1153043565163249824)) (node (node (lf 1286173) (lf 3309887) (lf 1286173) (lf 1286173)) (lf 12819308711) (lf 1974481) (lf 1044962122311188646))) (node (node (node (lf 565253) (lf 69826438291535) (lf 565253) (lf 565253)) (node (lf 88253503491431971867082756) (lf 14362001415) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 139100906021037) (lf 16711885015)) (node (node (lf 1450129) (lf 2072701) (lf 1450129) (lf 1450129)) (node (lf 1400875) (lf 139649252048936) (lf 1400875) (lf 1400875)) (lf 15369543875) (lf 139103053717661)) (node (node (lf 31338296188951) (lf 3244301) (lf 31338296188951) (lf 31338296188951)) (lf 7583703081) (lf 5436448837) (lf 15369789603)) (node (node (lf 12684894365) (lf 3178833) (lf 12684894365) (lf 12684894365)) (lf 66524279119913) (lf 14430134467) (lf 16712016101))) (node (node (node (lf 11342651529) (lf 62129856946225) (lf 11342651529) (lf 11342651529)) (node (lf 8412526040113757855876) (lf 10200743953) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 69823216705567) (lf 51133398278219)) (node (node (lf 12013756563) (lf 1153060609606910140) (lf 12013756563) (lf 12013756563)) (node (lf 7315234859) (lf 131953878499386) (lf 7315234859) (lf 7315234859)) (lf 14430036163) (lf 14967038159)) (node (node (lf 88520954912905) (lf 3162395) (lf 88520954912905) (lf 88520954912905)) (lf 1482931) (lf 8707854109071898132676) (lf 128108474425509)) (node (node (lf 6375858207) (lf 3219847) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 414379549934518292) (lf 60480387891242))) (node (node (node (lf 1417349) (lf 9445818464107210014928) (lf 1417349) (lf 1417349)) (node (lf 15503515811) (lf 15435874321) (lf 15503515811) (lf 15503515811)) (lf 34088887451680) (lf 9224371956933029675210)) (node (node (lf 117108257235091) (lf 140204578824383) (lf 117108257235091) (lf 117108257235091)) (node (lf 15906218149) (lf 136353804124246) (lf 15906218149) (lf 15906218149)) (lf 15638143175) (lf 14967087265)) (node (node (lf 10404368998033204142098) (lf 3326247) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 252230719546621972) (lf 13893198023) (lf 60480052543526)) (node (node (lf 2214830105) (lf 12483338298) (lf 2214830105) (lf 2214830105)) (lf 105016045559979) (lf 52232775720983) (lf 68727060930637)))) (node (node (node (node (lf 1597573) (lf 7584211023) (lf 1597573) (lf 1597573)) (node (lf 15235080355) (lf 1105937) (lf 15235080355) (lf 15235080355)) (lf 68723570860061) (lf 1777753)) (node (node (lf 1695879) (lf 140754200363224) (lf 1695879) (lf 1695879)) (node (lf 101716168335497) (lf 138548666662936) (lf 101716168335497) (lf 101716168335497)) (lf 14161633475) (lf 14832853149)) (node (node (lf 10671562903) (lf 3219847) (lf 10671562903) (lf 10671562903)) (node (lf 12819226795) (lf 139654083887216) (lf 12819226795) (lf 12819226795)) (lf 120410416455883) (lf 1859683)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (lf 12819161239) (lf 5704933443) (lf 136904835916005))) (node (node (node (lf 1613957) (lf 132507192058031) (lf 1613957) (lf 1613957)) (node (lf 125905424130211) (lf 15301640199) (lf 125905424130211) (lf 125905424130211)) (lf 851282596235411612) (lf 16711885013)) (node (node (lf 1812111379) (lf 8389361724) (lf 1812111379) (lf 1812111379)) (node (lf 10994520702001000833058) (lf 119858847760436) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 14295867589) (lf 69825364451415)) (node (node (lf 48930482233365) (lf 3162383) (lf 48930482233365) (lf 48930482233365)) (lf 132503030833321) (lf 7315497029) (lf 1876069)) (node (node (lf 14832607389) (lf 3178845) (lf 14832607389) (lf 14832607389)) (lf 8120639513) (lf 8043744303020015894674) (lf 136905372803241))) (node (node (node (lf 630801) (lf 508967238280806448) (lf 630801) (lf 630801)) (node (lf 56628003266595) (lf 12080021521) (lf 56628003266595) (lf 56628003266595)) (lf 17114325179) (lf 423388948615282714)) (node (node (lf 29138736029715) (lf 2089087) (lf 29138736029715) (lf 29138736029715)) (node (lf 4094009381) (lf 117661971955796) (lf 4094009381) (lf 4094009381)) (lf 15503909063) (lf 17114587295)) (node (node (lf 119309428072601) (lf 3178785) (lf 119309428072601) (lf 119309428072601)) (lf 1532083) (lf 6376005711) (lf 128108474179749)) (node (node (lf 12819112095) (lf 1106053) (lf 12819112095) (lf 12819112095)) (lf 33539064487979) (lf 121510330785941) (lf 7584194661))) (node (node (node (lf 1679533) (lf 9445818464106941382832) (lf 1679533) (lf 1679533)) (node (lf 26940786663461) (lf 16643981329) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 9224362949183415074970)) (node (node (lf 99516339658901) (lf 1153061708313116862) (lf 99516339658901) (lf 99516339658901)) (node (lf 3288719403) (lf 126458467762266) (lf 3288719403) (lf 3288719403)) (lf 15638143173) (lf 17248805073)) (node (node (lf 120407194837147) (lf 3260715) (lf 120407194837147) (lf 120407194837147)) (lf 103915996995733) (lf 16040714439) (lf 495452590436827174)) (node (node (lf 10805813401) (lf 14362386518) (lf 10805813401) (lf 10805813401)) (lf 105015911211163) (lf 423386749323591750) (lf 110016824881924623227781164)))) (node (node (node (node (lf 1335443) (lf 62129856897071) (lf 1335443) (lf 1335443)) (node (lf 1351717) (lf 11274616839) (lf 1351717) (lf 1351717)) (lf 8389107757) (lf 66526426865689)) (node (node (lf 927837191354318982) (lf 1153058409375531192) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128105521160357) (lf 116559507521576) (lf 128105521160357) (lf 128105521160357)) (lf 46734412128323) (lf 139103053766861)) (node (node (lf 118208171532435) (lf 3285391) (lf 118208171532435) (lf 118208171532435)) (lf 16040583343) (lf 119860593524939) (lf 6778806307)) (node (node (lf 6241361941) (lf 3227975) (lf 6241361941) (lf 6241361941)) (lf 101167016493206) (lf 5839151123) (lf 16175145191))) (node (node (node (lf 319495) (lf 140203773452463) (lf 319495) (lf 319495)) (node (lf 99517413531813) (lf 16107044871) (lf 99517413531813) (lf 99517413531813)) (lf 1135011022027194524) (lf 136903762026649)) (node (node (lf 3422740499) (lf 141304224768237) (lf 3422740499) (lf 3422740499)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 8412670172895966150788) (lf 69825364418639)) (node (node (lf 3246879176145877778440) (lf 3293455) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 1080961228892078224) (lf 14832738507) (lf 59930162274341)) (node (node (lf 2214846487) (lf 3162463) (lf 2214846487) (lf 2214846487)) (lf 16711622837) (lf 51132995624981) (lf 7449976907))) (node (node (node (lf 368669) (lf 141303419363565) (lf 368669) (lf 368669)) (node (lf 96218610196643) (lf 14227767313) (lf 96218610196643) (lf 96218610196643)) (lf 17114325151) (lf 138003676373211)) (node (node (lf 29139004497941) (lf 69826371108926) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 131955623329876) (lf 11879686315) (lf 11879686315)) (lf 127008023109831) (lf 140202699612367)) (node (node (lf 7969822186296669536392) (lf 3195173) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 12550824083) (lf 7449731147) (lf 1044961022799544484)) (node (node (lf 14966579355) (lf 1187973) (lf 14966579355) (lf 14966579355)) (lf 34638576115739) (lf 990910679573217476) (lf 8389501029))) (node (node (node (lf 647185) (lf 679987) (lf 647185) (lf 647185)) (node (lf 2066251531580122365960) (lf 17046683665) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 6644342851) (lf 68725718605909)) (node (node (lf 6641530511650192507012) (lf 17249067261) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3154468903) (lf 139652607492186) (lf 3154468903) (lf 3154468903)) (lf 1044953874766020804) (lf 17248788697)) (node (node (lf 102815008776339) (lf 3244337) (lf 102815008776339) (lf 102815008776339)) (lf 103915996881045) (lf 62127843434573) (lf 131407277777063)) (node (node (lf 2885984291) (lf 15301910628) (lf 2885984291) (lf 2885984291)) (lf 9224227824150619963546) (lf 423386199232135190) (lf 139104396091597))))) (node (node (node (node (node (lf 548869) (lf 1135039063399366828) (lf 548869) (lf 548869)) (node (lf 6644097059) (lf 16643981317) (lf 6644097059) (lf 6644097059)) (lf 4094124077) (lf 122609976533143)) (node (node (lf 647215) (lf 1859795) (lf 647215) (lf 647215)) (node (lf 97318121824421) (lf 116558433779736) (lf 97318121824421) (lf 97318121824421)) (lf 13356277955) (lf 68725718556701)) (node (node (lf 47830836387863) (lf 17249050873) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 139653278580836) (lf 7449600047) (lf 7449600047)) (lf 1044953874766004360) (lf 17248690337)) (node (node (lf 981871590655615122) (lf 3277107) (lf 981871590655615122) (lf 981871590655615122)) (lf 846777897163456660) (lf 16174948559) (lf 131407143297191))) (node (node (node (lf 73733) (lf 7449927727) (lf 73733) (lf 73733)) (node (lf 55528357437477) (lf 12483354682) (lf 55528357437477) (lf 55528357437477)) (lf 103916399665325) (lf 1777879)) (node (node (lf 663569) (lf 17114816699) (lf 663569) (lf 663569)) (node (lf 8560118005452542083208) (lf 131952670539816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 11953940561512599404548) (lf 16980353229)) (node (node (lf 18143619768341) (lf 3227913) (lf 18143619768341) (lf 18143619768341)) (lf 3288703017) (lf 5167996997) (lf 811043)) (node (node (lf 12684861595) (lf 3244363) (lf 12684861595) (lf 12684861595)) (lf 3825639449) (lf 14295916739) (lf 136905372803301))) (node (node (node (lf 1630343) (lf 1144045712428351662) (lf 1630343) (lf 1630343)) (node (lf 8412490009117514285188) (lf 16912539772) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 8523341871) (lf 1794139)) (node (node (lf 14161191059) (lf 141304224522429) (lf 14161191059) (lf 14161191059)) (node (lf 3288703019) (lf 119859250413626) (lf 3288703019) (lf 3288703019)) (lf 12027664488512300269574) (lf 14967070927)) (node (node (lf 119307817394327) (lf 3211543) (lf 119307817394327) (lf 119307817394327)) (lf 3959840803) (lf 14832738501) (lf 59380406452260)) (node (node (lf 6375596059) (lf 3285391) (lf 6375596059) (lf 6375596059)) (lf 136901614280873) (lf 414379549934632980) (lf 60480388087882))) (node (node (node (lf 1417361) (lf 141303419347153) (lf 1417361) (lf 1417361)) (node (lf 15503532199) (lf 14630920282) (lf 15503532199) (lf 15503532199)) (lf 4094107697) (lf 138003676356811)) (node (node (lf 83418980732527781374738436) (lf 141304358887615) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12685025453) (lf 125358687682646) (lf 12685025453) (lf 12685025453)) (lf 13356277897) (lf 14967087321)) (node (node (lf 50031738740763) (lf 3227943) (lf 50031738740763) (lf 50031738740763)) (lf 2213861519564692815892) (lf 14027448519) (lf 56631493189671)) (node (node (lf 1318945) (lf 12080021509) (lf 1318945) (lf 1318945)) (lf 279256166205571098) (lf 990910679573102740) (lf 68727060930661)))) (node (node (node (node (lf 9518817198302440767492) (lf 1957999) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 15235063971) (lf 17046683653) (lf 15235063971) (lf 15235063971)) (lf 33539064504349) (lf 972895731106496662)) (node (node (lf 1695889) (lf 2039929) (lf 1695889) (lf 1695889)) (node (lf 101716705222823) (lf 126454038577176) (lf 101716705222823) (lf 101716705222823)) (lf 13624729795) (lf 14832853205)) (node (node (lf 87421443301523) (lf 3162371) (lf 87421443301523) (lf 87421443301523)) (node (lf 12819243183) (lf 139653412798566) (lf 12819243183) (lf 12819243183)) (lf 6107553867) (lf 1153043565163184288)) (node (node (lf 1946378261) (lf 3350935) (lf 1946378261) (lf 1946378261)) (lf 12819308695) (lf 1728595) (lf 1071984270166769830))) (node (node (node (lf 1122437) (lf 69826438291503) (lf 1122437) (lf 1122437)) (node (lf 88255274378863047984037892) (lf 14362402902) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100906021021) (lf 14564384921)) (node (node (lf 1712273) (lf 68726792364093) (lf 1712273) (lf 1712273)) (node (lf 3959791659) (lf 102266661453876) (lf 3959791659) (lf 3959791659)) (lf 117111747289283) (lf 9298154428528259072156)) (node (node (lf 48930482233367) (lf 3260685) (lf 48930482233367) (lf 48930482233367)) (lf 91882494582086001678942224) (lf 6241787981) (lf 15504007363)) (node (node (lf 14832378013) (lf 3211601) (lf 14832378013) (lf 14832378013)) (lf 66524279119897) (lf 14430134419) (lf 136904835899561))) (node (node (node (lf 6198790635083801870468) (lf 62129789829200) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 1368103) (lf 10201735192) (lf 1368103) (lf 1368103)) (lf 11732696719070832476190) (lf 51133398278171)) (node (node (lf 14161240211) (lf 1153060609606779068) (lf 14161240211) (lf 14161240211)) (node (lf 3288703013) (lf 136351925076026) (lf 3288703013) (lf 3288703013)) (lf 15503777987) (lf 17114587351)) (node (node (lf 101715631349909) (lf 3195163) (lf 101715631349909) (lf 101715631349909)) (lf 12550840499) (lf 1695823) (lf 130307497681093)) (node (node (lf 3468267126628559306774) (lf 57349) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 34638710399027) (lf 119311307530437) (lf 59380205174826))) (node (node (node (lf 1679493) (lf 9445818464107210014896) (lf 1679493) (lf 1679493)) (node (lf 15503581351) (lf 15436226662) (lf 15503581351) (lf 15503581351)) (lf 34088887386144) (lf 8191345281055680184474)) (node (node (lf 99516339626131) (lf 1153061709118554334) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906349229) (lf 138552827412566) (lf 15906349229) (lf 15906349229)) (lf 14564253833) (lf 14967054545)) (node (node (lf 10404369013426366930962) (lf 3162411) (lf 10404369013426366930962) (lf 10404369013426366930962)) (lf 270245118056103956) (lf 14966972619) (lf 495452590436827174)) (node (node (lf 10625473221738958618640) (lf 14227767301) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105016045559963) (lf 52232641470535) (lf 68727060930605)))) (node (node (node (node (lf 1204359) (lf 7584210991) (lf 1204359) (lf 1204359)) (node (lf 12013887651) (lf 1187975) (lf 12013887651) (lf 12013887651)) (lf 4094074925) (lf 66526426882133)) (node (node (lf 1433759) (lf 140754200363192) (lf 1433759) (lf 1433759)) (node (lf 128105521160359) (lf 139648178307096) (lf 128105521160359) (lf 128105521160359)) (lf 15235375299) (lf 121510733455565)) (node (node (lf 118208171548823) (lf 3227907) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 138555109113976) (lf 16040452267) (lf 16040452267)) (lf 120410282221763) (lf 6913040483)) (node (node (lf 4093911069) (lf 3342661) (lf 4093911069) (lf 4093911069)) (lf 855785096216887446) (lf 5704933395) (lf 15638257893))) (node (node (node (lf 1105927) (lf 140203907735759) (lf 1105927) (lf 1105927)) (node (lf 99517413499043) (lf 15301927012) (lf 99517413499043) (lf 99517413499043)) (lf 1135011022429913260) (lf 14564368537)) (node (node (lf 3422724115) (lf 68726725247036) (lf 3422724115) (lf 3422724115)) (node (lf 96218878664867) (lf 125356405981236) (lf 96218878664867) (lf 96218878664867)) (lf 15369609413) (lf 52232909938719)) (node (node (lf 2066179465188917542920) (lf 3211535) (lf 2066179465188917542920) (lf 2066179465188917542920)) (lf 797232803100295312) (lf 7315628109) (lf 59930162520133)) (node (node (lf 8117414157133615939732) (lf 3195229) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 66524279021593) (lf 1744981) (lf 16175145129))) (node (node (node (lf 237573) (lf 62129789599792) (lf 237573) (lf 237573)) (node (lf 10846892702916925472774) (lf 12080783412) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200551866543) (lf 414381199000682522)) (node (node (lf 46730922074131) (lf 8523726942) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315234853) (lf 119860995244116) (lf 7315234853) (lf 7315234853)) (lf 118211393151171) (lf 122610245099727)) (node (node (lf 6789122479188201341064) (lf 3211553) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1466531) (lf 7449747535) (lf 130307497435301)) (node (node (lf 14966595743) (lf 139269) (lf 14966595743) (lf 14966595743)) (lf 33539064487963) (lf 117112149942421) (lf 8389533805))) (node (node (node (lf 918828892453732484) (lf 9445818463007429755056) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 22542605918217) (lf 16644186232) (lf 22542605918217) (lf 22542605918217)) (lf 4765294659) (lf 9224371956382669815962)) (node (node (lf 117108525703317) (lf 1148555359906676926) (lf 117108525703317) (lf 117108525703317)) (node (lf 3288719399) (lf 131956025983066) (lf 3288719399) (lf 3288719399)) (lf 14564237449) (lf 14966988961)) (node (node (lf 102814874558611) (lf 3309867) (lf 102814874558611) (lf 102814874558611)) (lf 103916265447589) (lf 16040845519) (lf 128108608643271)) (node (node (lf 725166411895472272) (lf 14630469637) (lf 725166411895472272) (lf 725166411895472272)) (lf 7010609527555859234970) (lf 423386749323591702) (lf 139104396091621)))) (node (node (node (node (lf 1597587) (lf 69826572574799) (lf 1597587) (lf 1597587)) (node (lf 29139809902627) (lf 11275395112) (lf 29139809902627) (lf 29139809902627)) (lf 8389107741) (lf 14564384981)) (node (node (lf 1187857) (lf 17114833147) (lf 1187857) (lf 1187857)) (node (lf 101716705222793) (lf 117659019165736) (lf 101716705222793) (lf 101716705222793)) (lf 55530505150531) (lf 139103053766813)) (node (node (lf 14429642899) (lf 3326211) (lf 14429642899) (lf 14429642899)) (lf 8781505959783715651750) (lf 119860459299010) (lf 843875)) (node (node (lf 6241624093) (lf 3293511) (lf 6241624093) (lf 6241624093)) (lf 104465954029718) (lf 6107586627) (lf 132506789404841))) (node (node (node (lf 581639) (lf 1144046262788341966) (lf 581639) (lf 581639)) (node (lf 125905692598437) (lf 16107233392) (lf 125905692598437) (lf 125905692598437)) (lf 1564735) (lf 2040025)) (node (node (lf 5570256915) (lf 141304224768221) (lf 5570256915) (lf 5570256915)) (node (lf 95669055742114) (lf 138550545711156) (lf 95669055742114) (lf 95669055742114)) (lf 1630279) (lf 69825364418591)) (node (node (lf 3246879176145877762056) (lf 3326223) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 1466419) (lf 15906480331) (lf 59380406698052)) (node (node (lf 4228128799) (lf 3277151) (lf 4228128799) (lf 4228128799)) (lf 12416524441) (lf 46734814781461) (lf 7449976875))) (node (node (node (lf 630813) (lf 132507192107217) (lf 630813) (lf 630813)) (node (lf 11342766243) (lf 14228267092) (lf 11342766243) (lf 11342766243)) (lf 1144019321196232862) (lf 122610379350171)) (node (node (lf 46731190542357) (lf 69826371108926) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 8486466157489704943750) (lf 140202699612319)) (node (node (lf 7969822190145161576584) (lf 3227941) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 1482805) (lf 6375989319) (lf 1062975421309026468)) (node (node (lf 12819095703) (lf 10200743941) (lf 12819095703) (lf 12819095703)) (lf 34638576050203) (lf 8117540287063797563540) (lf 7315693645))) (node (node (node (lf 253959) (lf 6577340466) (lf 253959) (lf 253959)) (node (lf 252227970163589156) (lf 17046839422) (lf 252227970163589156) (lf 252227970163589156)) (lf 5033746499) (lf 51133398294557)) (node (node (lf 7822122132367603810436) (lf 141304358969585) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 972891882010476680) (lf 17248788689)) (node (node (lf 120407194820755) (lf 3309873) (lf 120407194820755) (lf 120407194820755)) (lf 846777897163571364) (lf 1513254010252525584) (lf 128108608413863)) (node (node (lf 3422855203) (lf 15435874309) (lf 3422855203) (lf 3422855203)) (lf 9224218816401005428890) (lf 119311441748167) (lf 139104396091565))))) (node (node (node (node (node (lf 286727) (lf 1080994217999302828) (lf 286727) (lf 286727)) (node (lf 11208532131) (lf 16644087928) (lf 11208532131) (lf 11208532131)) (lf 4094124061) (lf 999917878962176198)) (node (node (lf 9961593105864873607174) (lf 1859763) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716168335525) (lf 117657945423896) (lf 101716168335525) (lf 101716168335525)) (lf 13624713411) (lf 12839352759550854397980)) (node (node (lf 47830836371475) (lf 17249050865) (lf 47830836371475) (lf 47830836371475)) (node (lf 4058562945784431853606) (lf 131956831289446) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 1663051) (lf 1153043565163249872)) (node (node (lf 981886983818403986) (lf 3309875) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819308723) (lf 1712333) (lf 1071984270166999238))) (node (node (node (lf 172037) (lf 8523735119) (lf 172037) (lf 172037)) (node (lf 55528894308389) (lf 14227767303) (lf 55528894308389) (lf 55528894308389)) (lf 103916399665309) (lf 16711885015)) (node (node (lf 1187977) (lf 16846119099) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123400) (lf 136350717116456) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 13758931139) (lf 16980353181)) (node (node (lf 13745439023113) (lf 3178765) (lf 13745439023113) (lf 13745439023113)) (lf 62125695672361) (lf 6241755211) (lf 15504023779)) (node (node (lf 14832345243) (lf 3293515) (lf 14832345243) (lf 14832345243)) (lf 8120639541) (lf 14295916691) (lf 16175145189))) (node (node (node (lf 9739988966106397196292) (lf 1974385) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 8412526037914533249156) (lf 17046683655) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 8523341855) (lf 52233044189259)) (node (node (lf 10403111059) (lf 139104127525053) (lf 10403111059) (lf 10403111059)) (node (lf 3020251173) (lf 125356808634426) (lf 3020251173) (lf 3020251173)) (lf 12027736546106338197510) (lf 17114587355)) (node (node (lf 101715094462601) (lf 3227927) (lf 101715094462601) (lf 101715094462601)) (lf 3959840787) (lf 15906480325) (lf 130307766132963)) (node (node (lf 4228112407) (lf 3252619) (lf 4228112407) (lf 4228112407)) (lf 136901614280857) (lf 396363501956268052) (lf 60480388087850))) (node (node (node (lf 1679505) (lf 141303419314385) (lf 1679505) (lf 1679505)) (node (lf 11745419427) (lf 15301640209) (lf 11745419427) (lf 11745419427)) (lf 4094042145) (lf 122610245001371)) (node (node (lf 86321931657363) (lf 141304358756543) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906250925) (lf 126458199326806) (lf 15906250925) (lf 15906250925)) (lf 15638077639) (lf 14967087313)) (node (node (lf 50031738707987) (lf 3260711) (lf 50031738707987) (lf 50031738707987)) (lf 270246767524986916) (lf 14966989007) (lf 61029808136231)) (node (node (lf 2214846493) (lf 12080685108) (lf 2214846493) (lf 2214846493)) (lf 270248416591036442) (lf 1761367) (lf 62129722662989)))) (node (node (node (node (lf 1204357) (lf 7584211047) (lf 1204357) (lf 1204357)) (node (lf 11476983971) (lf 17046741118) (lf 11476983971) (lf 11476983971)) (lf 68723570860085) (lf 999917878962077846)) (node (node (lf 1302663) (lf 141303956185305) (lf 1302663) (lf 1302663)) (node (lf 97318121824393) (lf 131951596797976) (lf 97318121824393) (lf 97318121824393)) (lf 14161600707) (lf 14832853197)) (node (node (lf 10268893331) (lf 3187075) (lf 10268893331) (lf 10268893331)) (node (lf 16040468655) (lf 136355548954736) (lf 16040468655) (lf 16040468655)) (lf 6107521091) (lf 1153043564894748832)) (node (node (lf 4093878299) (lf 3178821) (lf 4093878299) (lf 4093878299)) (lf 12416508055) (lf 5839167571) (lf 1071983720075411622))) (node (node (node (lf 1220741) (lf 140203907735783) (lf 1220741) (lf 1220741)) (node (lf 95119098552483) (lf 14630469639) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971885) (lf 136903762043033)) (node (node (lf 1204243) (lf 8389492828) (lf 1204243) (lf 1204243)) (node (lf 3959808043) (lf 116560312827956) (lf 3959808043) (lf 3959808043)) (lf 125907840311491) (lf 1826911)) (node (node (lf 48932092846103) (lf 3293453) (lf 48932092846103) (lf 48932092846103)) (lf 132503030849709) (lf 7315529805) (lf 15504007331)) (node (node (lf 12684861589) (lf 3244369) (lf 12684861589) (lf 12684861589)) (lf 3825541145) (lf 14698569923) (lf 15638241449))) (node (node (node (lf 237585) (lf 62129789829168) (lf 237585) (lf 237585)) (node (lf 56627600613411) (lf 11274616849) (lf 56627600613411) (lf 56627600613411)) (lf 12819325103) (lf 52232909905995)) (node (node (lf 7748434236364146507923) (lf 1139548160517701820) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4094042157) (lf 138550948364346) (lf 4094042157) (lf 4094042157)) (lf 14430101703) (lf 14967038111)) (node (node (lf 101715094446217) (lf 3244315) (lf 101715094446217) (lf 101715094446217)) (lf 12148170915) (lf 5436465227) (lf 130307766132933)) (node (node (lf 10805829787) (lf 1105925) (lf 10805829787) (lf 10805829787)) (lf 34638710399019) (lf 119311307530389) (lf 60479716802602))) (node (node (node (lf 1417373) (lf 8892402629997261095088) (lf 1417373) (lf 1417373)) (node (lf 8486285992611741450374) (lf 16107044881) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 34088618950688) (lf 9224371956933029675162)) (node (node (lf 117108525670547) (lf 1153061709118554302) (lf 117108525670547) (lf 117108525670547)) (node (lf 8707709976289488486564) (lf 139652339056726) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15638077637) (lf 17248805081)) (node (node (lf 87421711769747) (lf 3195179) (lf 87421711769747) (lf 87421711769747)) (lf 270246767524872212) (lf 16040714443) (lf 56631426072614)) (node (node (lf 10805829789) (lf 14228168788) (lf 10805829789) (lf 10805829789)) (lf 103916399648923) (lf 52232641470487) (lf 68726792429645)))) (node (node (node (node (lf 1335431) (lf 69826572574823) (lf 1335431) (lf 1335431)) (node (lf 15235113123) (lf 10200743943) (lf 15235113123) (lf 15235113123)) (lf 4094074909) (lf 48934106603545)) (node (node (lf 1695903) (lf 140754200232120) (lf 1695903) (lf 1695903)) (node (lf 128104984289445) (lf 98967321215016) (lf 128104984289445) (lf 128104984289445)) (lf 8338874188302428700867) (lf 139103053766869)) (node (node (lf 14429659287) (lf 3252619) (lf 14429659287) (lf 14429659287)) (node (lf 12819226791) (lf 139654620758136) (lf 12819226791) (lf 12819226791)) (lf 120410416439491) (lf 827491)) (node (node (lf 6241394717) (lf 3162439) (lf 6241394717) (lf 6241394717)) (lf 104465954128038) (lf 6107619411) (lf 128108608659625))) (node (node (node (lf 73735) (lf 140203907735727) (lf 73735) (lf 73735)) (node (lf 125905692565667) (lf 15435874311) (lf 125905692565667) (lf 125905692565667)) (lf 1135011022429913244) (lf 16711885013)) (node (node (lf 5570207763) (lf 68726725247036) (lf 5570207763) (lf 5570207763)) (node (lf 102816082665643) (lf 126455917625396) (lf 102816082665643) (lf 102816082665643)) (lf 15369674949) (lf 69825364451407)) (node (node (lf 3246879176145877778452) (lf 3244303) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 1080961229026328720) (lf 14027432139) (lf 59930162520101)) (node (node (lf 1302559) (lf 3277149) (lf 1302559) (lf 1302559)) (lf 12416622761) (lf 48933972369429) (lf 16712016041))) (node (node (node (lf 368645) (lf 62129655382064) (lf 368645) (lf 368645)) (node (lf 10847144904496058220550) (lf 12482723857) (lf 10847144904496058220550) (lf 10847144904496058220550)) (lf 140200551866527) (lf 423388398255423514)) (node (node (lf 46731190509587) (lf 8523726910) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 127007486173379) (lf 140202699612375)) (node (node (lf 7969714099905612644488) (lf 3277089) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 1466515) (lf 5302214727) (lf 1062977070778040516)) (node (node (lf 10671579287) (lf 1187845) (lf 10671579287) (lf 10671579287)) (lf 33539064422427) (lf 121510599237781) (lf 7584194637))) (node (node (node (lf 253969) (lf 811091) (lf 253969) (lf 253969)) (node (lf 26940786663433) (lf 16912449553) (lf 26940786663433) (lf 26940786663433)) (lf 5033730115) (lf 1810525)) (node (node (lf 117110136316053) (lf 141304359002361) (lf 117110136316053) (lf 117110136316053)) (node (lf 4228259887) (lf 136354072559706) (lf 4228259887) (lf 4228259887)) (lf 15637979273) (lf 17248805025)) (node (node (lf 120407060603027) (lf 3178801) (lf 120407060603027) (lf 120407060603027)) (lf 103916265447573) (lf 8781650092566125297862) (lf 128108608643239)) (node (node (lf 1335331) (lf 14630821978) (lf 1335331) (lf 1335331)) (lf 9224227824150620029098) (lf 396364601467912214) (lf 132507057823949)))) (node (node (node (node (lf 1597603) (lf 69826572574767) (lf 1597603) (lf 1597603)) (node (lf 55528088969251) (lf 12080021511) (lf 55528088969251) (lf 55528088969251)) (lf 68723570810925) (lf 14564384981)) (node (node (lf 139273) (lf 16980599003) (lf 139273) (lf 139273)) (node (lf 6789194545579406164104) (lf 119858042454056) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 55531042021443) (lf 14832804045)) (node (node (lf 14429708439) (lf 3350935) (lf 14429708439) (lf 14429708439)) (lf 1450033) (lf 119860593516738) (lf 6913024067)) (node (node (lf 3394471143134332141588) (lf 3342663) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 104465551376534) (lf 6107586579) (lf 16712016103))) (node (node (node (lf 1122439) (lf 1144046262788341934) (lf 1122439) (lf 1122439)) (node (lf 125906229469349) (lf 16643981319) (lf 125906229469349) (lf 125906229469349)) (lf 4228341807) (lf 1777817)) (node (node (lf 3025491222364862709779) (lf 139105067180221) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 102266259734699) (lf 139650057355316) (lf 102266259734699) (lf 102266259734699)) (lf 56630151012419) (lf 12913148743045081579550)) (node (node (lf 88520954929301) (lf 3195157) (lf 88520954929301) (lf 88520954929301)) (lf 3959857203) (lf 14027432133) (lf 59380406698020)) (node (node (lf 6375612447) (lf 3318163) (lf 6375612447) (lf 6375612447)) (lf 16711622825) (lf 48933972254741) (lf 7315677227))) (node (node (node (lf 630829) (lf 141303419363561) (lf 630829) (lf 630829)) (node (lf 127004935774371) (lf 14362001425) (lf 127004935774371) (lf 127004935774371)) (lf 4228358193) (lf 121510733439179)) (node (node (lf 46732801155093) (lf 69826371108926) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 14027382981) (lf 140202699579599)) (node (node (lf 7969822190145161560200) (lf 3309861) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 33538661834789) (lf 7449731143) (lf 1062977070777794724)) (node (node (lf 14966579351) (lf 10201636888) (lf 14966579351) (lf 14966579351)) (lf 32439015923739) (lf 990910679573217428) (lf 7315693613))) (node (node (node (lf 647175) (lf 2056419) (lf 647175) (lf 647175)) (node (lf 252224121671548936) (lf 92369177608216) (lf 252224121671548936) (lf 252224121671548936)) (lf 5570617411) (lf 68725718605901)) (node (node (lf 7822230220957683957892) (lf 17249067257) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468971) (lf 131956697071716) (lf 7449468971) (lf 7449468971)) (lf 1044949476048404616) (lf 14832771233)) (node (node (lf 120409073901723) (lf 3162419) (lf 120409073901723) (lf 120409073901723)) (lf 846777897163571348) (lf 14027448525) (lf 131407143526599)) (node (node (lf 6644080675) (lf 15436128358) (lf 6644080675) (lf 6644080675)) (lf 9224227823600260169882) (lf 119311441748119) (lf 139104127590605))))))
set_option maxRecDepth 524288 in
private def p2476414 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2fee368889d11f623b4406883913fa2fe638e876a97d7176c44088c8979f12e403a4bc7820205840958003178e01645064bbb88320dba2f7c58f0b8d04b61a583bb073101665dd812d0382058402c80550056009c00088d90bde1acc2e389f502d627b42d1894b179e243c453889f136627a4504868717a710244594bc797d62f1c441889d073228245e988a513d12f4e0148b8913ca2f361db8bd2978f275c4e788f111de1b44369809b06320e7c5e6833d178e27825f5c029004e240447d8a0114122fac4f488a506a60e641fc840106de11a44f2832b076e27825f5c02908122e2423489e506562faa5fbc7ab11252fd625685da97e7200403a4bed8382015400089cd088605a4085894d139625125ddcbed17752fc641788ee97df13643084bed800604ac080827b887a00a4013802508c611841b7827b13ca2fae4f0834b076e0e625f4c3bb17ce225a5cdc02b004e2e6a5f3c90911ae205c5004be58c4e0efc4e7802306962e4c1cc826104ba11745f1cb290d9e182a5f0c4d30c1d2f7e35788d897bb18ac4494bb98f6e2ee25edc89f0cdd2f663db8bb697871edc4494bbb800604b409581c10202015400089cd021625144a38913122e253449b816902d62eec5e189fc97af168446c861d0d5e182a5e1cbd304ca2ef44f2833f17852f562d0861d0d9a182a5e1c029004e09945e14bbb93e22eec5e9cbcd13c12eee4e7802317760cfc4f28bbd04ba2ca45e48a0d0d9a2f46312860a9777273c0118bc704ba2f0459488770b2227b43b7861d17752f36014802504fd2f264ea89cd11b2235c2b08bc8978300ac01385c713da168430e860b0d5e1b345df43d78b462f32001c101038204ac09683d700062f025e1cbbd17852f2e5d589e8872b133459b43658f6e225212bc029004e0dba001c25713c2093402a80030002273421e830104aa258c489894d02d20f6c1e8836513ca0d2c1db839484af27841268055000600044e68bc71796095c4b18913177a25344f2833f02d12f2e5e3887b10f2246c5e54bcf91b21abc35989f5179b1a343374bcb867a01544ea8001139a2ef41cf89e5067e27a40b48453129a283448988d7126a2f264168086978f2ea45de89e4978b1fd443a4bc386d627925e0c3d713c2093409581c10202015400089cd02162514489894d02d22ef45d64bbf91b228325dec34b076e0e6a5ddc4bd0c192ee63158898976f0f1444c4bb5902e235a5d8c7e513f12e5636b8610971b1c543a04b63919a0ff446586a70a922d8a4cdc35706aa00824b2c9c712c90f5e0958029004a0a0c5ca812d038201544ea80030002273417a83d702d22534489893512c6021c5c6825887af0bd45ca83d70246273c4eb802304e2013409681c100aa27540158029004e00044e68bb1010e24d4489894d02d6165c231846706560f8450088790b8e1d044f689f90b1618c44cd4bb3867a21f25d8c1c117622e3617a81c100aa00045ce816b129a244c4a2896317192ec617a824d00aa000c00089cd13fa09644b18913129a05ac2cb86b10be612f42af88d5141a0cac5008baf8f3620bc3c64b9587ae04b409581c100aa00044e6810b128a244c4a68b9502d12eb64f28bab867e2ea6014802706d52e9e2698b98972b27c401480250506118c09189cf13ae008c138804d005600a4013846706560f84500887910f618942c587410b8e27e44f6899b8f4e12dc28249738f26224a4b3c6371125246e26185f30ac21da21efc4d30f150f764e3899a87af070417d897307ae0f7c1ee812b020201540008b9502d6246c4f8859712ce2e9638e887c9747208446b4b9f896e1d725cec5970d62130c2f9496785f609344ea8003139a09644b28917126e021c2a686b113ae273c1b289e506960e7c46c8b9c92370bec126810113aa000c00089cd0bce042c4a38949122e246c49b8967010e09642a68823173d2e8625e8768973f275c4e7836513ca0d2c1cf88d7173b283422d845901352e6e2c885c69733168430f860c972f1e543c54b9585f627544e6894d122624d44a28963171a021a5c9c34b07760e6a5c8c799171f242444943658052009c1b24b8d800600044e6810b04b22e2e261871d10461da24b9c05700aa000c0008169056625444e2897297130cfc2078366970f151403a4b858e2a1cfa5c1c8ff0c82225a5c0c7eb0fda01825bfc0f10bbd2d7e29d8b5e96fb1684310860a96f70bcc1594b79934227244c74b778eb61d642a387f900e92dae2b98b6a96eb20ec2b9809a96e71c5c3e987c696e3171c3a080d116df086c1c14b6d8e2e1f6c3e24b6b8636026a5b4c8fd11d9125624a8b678e5e00825b2c7170f9d2d8e170807496c30aec1ff4b5f8a7a23225aec88907de19ba5adc72b11152d6641a88f911d92cbe597800c96af086c3ae4b55830219ba5a9c4bd0aed2d4606c8368967f00341148b3e969f1a6c03a4b4d939625525a5c935169301844898928968f203c3b54b45921a00325a1c0e11683003459fc061121a27244934b3d810e15f459ccb3912652cee4b68b39939226aa59bc88716452cd63f28b33883222c2598c4d30c0d13262648517092d2cbe0438911139624d2596c935010d2cae1de815c965316ac2d68020964f097c3c54b25822e1832591c2650f152c8607b85e0963f08fc3ad4b1d896e176a58dc02f0186068c0c1808900e9) (q (ReplayFast.packedGroup 6 0x21d45384c63883222ca630c0df06d1317e3ea88ae98bb0ab415886530ca2058c0b3850f0a122d0246dc44311b526864e489a0886f121c29c84ba886b10dc037843498b7168c3374c59919a232c3558c2498af09941534c558a8614fc3ab4c538b5216843564c51906609a43c44c4f8a9201d4353880a989b151425d4c4b906621ca624c7270eb52d3e34e8b4e988f13443c34c458dd6055a621c79b0f11310630a8c008dff1bfc2f24c37866221ca619c43d073130b643a830f10d530a612e839a983b0d2c1c04c098d96133c3074c058fa21d5a5ebc6a1179b12dc2f24bc98fb627e25e0c2e900e92eae1e38896969b0e8444b4917849a0e6a3a1c7ab113101563a189fc8003015450283b300011d0e61889f8892b09343b8412f847e1ea43ac4003969a26d2000c001025e04040018a0d0052009c0128c01027a27b40f28495122e27941b5836f17560cf443c8401083227a450488fb0e8512564eb89cf08b6114c22c89e901361b4424a8bc111da15a438686770d422f4c5044bc191f624045048a0116c710244a3c7d511611256368889d11c2282420488b3116219dc3ea870d0b0a2802001c12f0052009c012813d00060dac1b78bab067a21e42008461083227a446b8a090e86241c4088a00800704bc0008c0113da000c08089cf004627941a5894713fa245c21e88d911ae1abc35989f50b461a345b1888b0cd6125407886310bbd2d8e44f88a7141227a420488b10f7a0f924a3c9e50202245c21e8ba2922f0d2c5e64001820204bc02a8a0513e200041d68029004e00941b7836b027a118443d8bc0800327c4097810100022d8c506400180aa28141d989e5069627c40978101004e009400089cd027a06ec0858947122e24dc5e489fd17ae27b43128c1c97c7154c6164bd78b422f5c30e843d0c160e7c3658be297930d2c5e4843d179b0e7c1cc824d179926ee4e489ba96c718945b1493d9382247e043891f12792d8e5ea8c4080ab040402a8b63186d2f9e20783e296c72d8c0968b93087a0ebc4f0826513fa23fc5f38a0c96c70e944f24055825e040402a8c05177e18cc60089ec8e8722844eb802b0052008c5b188cb119a069c3e8854900ea1d0c40089f8980b24145048c0913ca2e4c1dd824d18092ca640888d493ab16a4614405593e2040402a862b13ae273c01183a5075e27944f0812d1726098412e8b290c1a182c2b881e1013501564f8862b00a90f4643d85c680ab2efc4f8862b18660f440e3843d13e204044ea8001139a110c22289e902160d4c4a3839f122e24dc043854d00aa30fc5f189fc87a327c43158c3313e204bc08083d1188330744f64c2b8776226260ec02b004e30aa1e8c9f102022f7c5be412f87a204ba5f6c18107fd07063fb8074825f04bc502810113e23074506861b13da184c0e08b9909a62e8c4fe41c193e2168408089d5000227340e384450216251c48b8b990c1624dc26986af010e30fc4fe412f825e07045f64c3f905623525f1c9d7139e008c136826b17c52fb63098bbe838304bc08081c097c72f8c04d40558d5e1adc02a860a838307045f689e498070efc3db889883832e4c1268029004a07046014bed920a302450441c18c262f6202ac5a913e9000e001805507a207045f68a04986300ac0148b8c984f12dc3ab4c258ff6309a0e0c00300aa0f440808c25087a04b40e089e4984b015400183d11862309450688ff186d3096080800300aa0f446188c25186d30f640b8c3b8e2a1da261cc7150edd30de1d083af06ca2782612cc31074a0ebc4f289e1172609945f389fc98331c5440b876a981b09943c445eb86a6114c60c43d1820200a401386130c3217ac0978a05177e24141e88a09087a04b46064bbf8052009444b8893077e1ec44f08a0106560a0a1e8c8ff177d0156001805507a22fb61d98c3097d320e44764be589a61e1a5d6c26517790f4602a89f1020230745068bed183a283430d89ed0c26309202ac003020228145d6843d025a279402a81c1874a30c202ac101140a2eb421e812d13ca000402a81c1139a042c4a28913129a05a41e88029004e04bc1b74bad940a01540e08001139a042c4a28913129a05a44f8800302022eb46188be517d130d618b809a97d30e945f489e497cb30c41e583a5075e27944f08be5186723fc5064be591a62f92618c027004a04f25f4c627183d2eb602a81c1000227340858945122625340b48101025e184c50289f117d2307c5d64c2f8f32224a60fc3bb112d2fa660f8a0d11a6184c1e58bab13ca2e4c09683bb062e226422e81e10c1e1df45f489fc985b155446a4c2b8b8e2e6c2c689f518531b0c3054c278ffa01d2612c5a117be182a611c7b111251dce4108772984312cc2ed494b9392252a60fcc1d11fe281260ec61b17aa27b260dc4d30c19306645283f8982f209c46b4c15810e05ac49a8c1393962532608c7e5170909ee41088d4825717cc2af88d480b3207446a4003800604ac080827b00b1303e21483f8981b2eec4f24c0b8d662362604c029004e2eea603c81f11ad30160148025180227b431988990f6e300e13f89e0980300ac01385ee96c722844eb802316c52ffe4828bfd87762fee31e8896978f18f43874059978e000c09589d7139e0164506845308b2116c4f4809b17f6282420488b108d21f4418f87d51402240441a858510e1) (ReplayFast.packedGroup 6 0x10040c782d708fa058405c8061124e17ac4e48a59121a0f540068d4d8e4a21f25e2c7a71789352e3d78a5096cf114c5b34d4986a6222a6a1c4a90bc12d9e4808d43114a231c045808900ca018c47a835307ee0fe45b381851a8f006c15e4b678cc206045b3888a9a8b133424b4d43918a240469acd3514f1350633b88b29a7f1f9439e4d3d803a06046324b67811a022c5b388409a770af41fb4d398cee2f4a69bc7d5109d34be20788b2918f231c53c8d2f1a6b29c4699c67718bd34be37488c70cee34ba698c7b112cd34be53c80ad0156344443a8d2d8fa222ba688c8af0fb63442695c79b0f4e29b438a8a689a5302b405588d5115e20343e888709a4f1f944574d258faa29c2691c0f702bd348653e8d1f8d5e2ca268ec40914b1231e35088c69a37203c38e87689a330d4c1fb4d1788021f444654d0f81a2343a689c43d1a26213a68ac43d1a2720344774d118f4e29a2687c4990bc1343666f888a99bb089c5c248c799ba1b344634d0b94b234261a983f89a0f02b40558873118221ba682c7b117b9340e1fc8a589a031f4439e4cff815a029c67ec4d30f3e18ac2814cfb81be0daa67cc7b714a133de5368cf5902e2352676c79f1125231e4638a7c98e3186c6384c758ca221f43e188d4918f33743618a6514ba16443748ced0d5e19dc05680ab0ca6235446c8161101a10f42218a5911420d4c1fc88c710e231d2679ca5919e3110c46c4cef80c6276c08b811d01f933b666e806700c61b0c3564ceb86960fe2674c40307c5337e00d801d0e612d9e50a89db0e5a2d9a66eca5d14c2163c3578677015a029c3728cdd14ea18542f98cdf0b85339e20088b299bb33745308a5d0cee02a4053806313b61ba460f8ce7149a055c07f801d112602b4053808d142a019c4ed87ab09761e7c26e84fc99cf307c52a8ce58c2e31ca671c22706dd3386195828099bf126466b4cdd82022974530858f0d5e337466f8a7499bb297435786e919ba0404530858f19c2293430b85f499c302a4053806313b6043c1e080ff02bd337e30a85f499bb04045308c1f14ea336e30a8cd98b1e17d266bc4bd09f9335606880df06fe2952669c08900c633460668184999f0f0444b4ccd8656213a665c6c70e1933263d88a70998f163c2e14cc5841a222a661c0ab014e0efc62b4cc18b62060a65fc84510e1175e634876d0bae32aa65ec58f0b8932ee135878e997309ac3c54cb7913e1a444664ca5900e233a2ebc7db0fa629e453889070bad319628c86748baf175c3e887db14f21f4c5388cad015a02ac046808b18ca32944384cad913a23e446545d78246034438b8613015a02ac03189db195e1f443ed87d314f229c4656842914b232dc53e88f9196621c433b85d7101a20bc52e80fd14da171406280c10ed2163c2c884bd14c22e545324cb7815a02ac22188d7101a32d648388709967227447c88c8995b18f453a840101a21db46564cb1913a2322657c76d195532b652a83ad06dd32ae38b873e99531cc44454ca790421da2651c3bb14a9327645288ee99330eec64e4c9790421daa64ac26b04312ece13984688edb18c43b64b71815a02a40468089120e2324386889d113e1b8a487c59b19411db631e8a7518d61db4528822714aa086c38b861300c6276c52e858f19362ecc4878c9507020df406884010b8a18fc52680fd076a02bc64c490f8eda2944112821f044e29546358a5d19361c5c2c78bb30436184c50889d7013a0234033806313b6328c53c83b9149a325c33b8ca707062dc407e849f003a02bc06280c3001a1464486890f124e018433e8a65113e19ca64bcc9b192e171424f8c8c994f086c3b68a51044a087c1138a5518d61c5c52e858f1766326c1d08ca314f210a452c887d068e10041dc8a4d0c2602b4055808d011619dc64c8c8b0e7a29c43e8890711923194438889d194b1e6c4224c99843e089450889d7013a127c2e0800d121a243c493806103d63262651c61314ba326c2c787171422275c04e806313b61f6c39e849f0c7e293464685c50d0a0184493890f121a003405780fd070610046484ca1868e21f264fc0d1183932761a5837c99371c5c3ee84a10e79326623882790279325e38b873d0b96170c3ee85931919325638b858f1766171c649c0d10701319605680ab0fa21f4c6324c918fb622c2647c3bb0701323650889d7013a035406e8b4099171c5c63cc7d30e791db63b68a6d043602ac0538c78990b07ac06d8136990310f41cf4b4b801a258c488c9cb1221244e5a580868edb1c5c3b68a710fa6203c10d86130156029c39e876b109e09340fc82cd053e244c1db8a54922709c450889d70156029c04e876b0ed22134427824d08ea14ac14f83a11902244c48889291322003403084a30686035c2ca8369033a1712640c2f51422258c12a476d84361c5c3b68c8114aa321453e88210156029c3b5824d19131ed41514c878f9e1f1c2948510990b23e453c8c838fb62cca640c3b70156029c3da82a88edb02b4055876d0fa231fe3da887498fb036c1b445ef81be17ba3b6c21b0e2e1cf424c80ad0156029c3da8873054613fc406824d097a1db263dc3a7067e100c1b34c798f4609941514c77924e018263ac81114e131ce2c78c7181be1712637c63d14e931b63188a5c968b243c5a24c6b8c4a2982634c63f1499319e3ed88ae98cb))) (q (q (ReplayFast.packedGroup 6 0x14e46c34d9b9b3a366a21bc033086d38963d688989c4708c411d82bc921b1c5438f8721001a08b448689c912b1388616d83369c3f0d4c6de4e1d80e610ea70dc8111189386626d878e9c2f15d42b388729c2b21b42b488749c27012c2814e11905e3272707c4d30c4a13ea706c6af0e11382e31286069c13012c0af4e078eb212d44044e058d662b52701c4ab092d380625a875e9bff076c1fc4dfd8b2e2b4a6fdc7d1109d24ce49980869bf30b8415e4df78d9a23c26fac421116537ce0cd8368925f01844df892e9be31acc6f7c5970be537b63e8875c9bd712f43034911922200326f4cad910422b824c9c9c71325379e20083f69323272c4c84de58186068c07f4de3841209226f0c04b02a9377e18882bc9bbb0b7415e42118422083c1fb4ddb90fe221c3958d3a9bb3012c2824dd785ba0fda6eac80d11e9374e2c387089ba322043054b399672021a6e7c24d168d373625587569b97132c3034dc98b52222a6e3c7e5109d371647a880d17f1370e2cb8ad49b8312d43ab48058fa2215a0e0c7f90381200e4018073100934360668d0c932f27244cb4dbf8e7e1d1438c84a29b7b09941cb4dbb84d60e7a6dcc07100de201a6dbc5a30d2e233462d8db58cd60bb40d28b5f00e936ce3938db189a21e2a6d7c6bd11b132e63978cb899a30d4c44583f707fa11446684dad88a22daa6d5c315057936a635586a900e9369e35286a700e936962a885f29b4701c403984329b43078422e4d9f87020df40d780fc9b3b228c4538ad09b372bec4528ac49b3308cc3ac4c35808630d26cbc4531aed365641b845511dd364e198883710e5364601780330bc1363e3d2875e9b1b116c4784d8b83ba18426c4c66f0ce2124c28c4933939224ca6c3c4870a31361601781af1849360e01780330bc5356e45e8d5a9b03021c0848939138a25226bfc33f06cd35f6229839e9af723dc6a74bc7917a2f1a6bcc7d11a6b0cac42b4cd7815a029c66b437986f21d6a5e3ca79118e02b40548bc7170234d42f380ad014e285404686770df624245388d791a4e29a26bcc7ab0a0a140c25584dc9aef0d4c1cf4d038c6e340a69ac79f0c7a224c4848d349aeb229c6a44d35917a34d26b9c677115d355e195846e9703298445e8b80997f187c6ab4b8194f22e046b98677017216a446386fb0c0e2f4c6318a5914aa134c25e85a9114e29b465f8ca714f932fe3898c64970335cc53c8b8114e202b4055808b011a19dc45787d1197e02b405587d110ea1e443ed8a689ae72e0453888c7015a02a448086250e1d35c65e9845314b1266e4ed8a15133535be044806306a635b61ab818298eb1c9c632c34b11152e0633b88bd18be29e2494c68d0171231621e88d6917b1a4405c43db803a031c63240b9918e02b4054806300ce19dc53280b912521ab438789071702231445e8a7114fa0f6c5308c7516cd24a635089289ad717640ab4d698ed2359e25e89369acb02b40538a15011a140c28284a909b9358e4108a6c9ac31e7c44c4d5f9ab229a26aec25f0f1124a64948d5b94d229e46acc67718cd355e2d08b309aab203446b4d078f261e225b3c81111ad24a646380ad017202a4494870f14f219dc6838a7d16ce342e5e98a589a0f02e4494806700c61ab446380ad01521c3c469894d0f561e9c4854d038f562532669c7270f0d2f1621e84431a1524a64948bc514e21e9c6834bc59aaa22f446280b914ca231c33b8bc514fa0f6c5308c751a061e546694d03815a029c28184d319a72ed453643db8d66165c1ed4c75887a0224031844314b20d4c1fc818519a6031c30543db98ea194c46c833d02c210f41ed8d029aab02e44638d53815a02a43874d51897a17ca6a7c89d11d934a64828892929b12dc05680a70a0924a605c8929129a29d4045808d1086210447b8972929b24a469480b9118e02b4054894d11821c3a694c08b011a1c9c420494d8172299405680a7129a29b45e28a7d1a5229742c887950a0612f42698a610c2a1acc2f94d298f2a309a637c7950ead2f1605c80a9015a231c5c0c8fb0e1d2536046892901161d8442049298fea02b405589290f22241c43a49298fea02b4055808b011a211447c8928926f168430340b9817231aa49ac44311ad02e605c8c6e921f1f4c65547c38036007c2d940b994ca165c37d88c700c6019c33b80b90d661ac435a8a7d0c622974356889d11da23c421e8453124e29644068613142202744eb8cbd0b861f0c536893514d21c54250849f10fa243c3b583450c7e00345268915191a271c202893708d20bd404349358116023442080ad01562f12494c7a710e91f0e406889d105e29c41ea8a690f862944195884f1a2e11a23e1c0ab014e1e5c13282a705460edc10d8c7b14a90f563e98cae831f24dc04340b994ca165c37d8613142202744eb867707aa29f4328865311aa23642f985f5060a157c0e380b9010e24d44e5894d12521f0c52e86a114f234a445788b314e2063c5c047c3997a06340b483db0f8621f266ac7910ead0f561ea8927876631a21eaca650b2e1bec30988c70cee0f543508a5d197a170c24c863f01a2297444e86130bea17cc25e80ad014e293409280df09fe29541a588ed11e210f4235846f0802232c1c18cd510b20a6c538832b14a10f5653285970c2617d42f98a11013a275c33b8a79115e22cc32886530a52) (ReplayFast.packedGroup 6 0x3c7606e813c9e371e6c5f24f1981ba035424dcc770936244278bc71b0e32244278ac7d119553c4e2c98595122118be2d4862f1d5d3c4607080d918ee24ac5a28925049e011c13f4f0f8b1e2bba786c35506ae273a785c117183718b460d4f0990422c22783c26b09b63b7a782c811161d3c0e04f80a305053c060b0866e9dff0be4181827c9dfb11ec43e4efb8b8a172c75e84a118ed3be62ca80d90b89126e2c9849b0b853bde08b8ef58c5a182a779c4990eb93bc620088cc9ddf18ac6764eed88662332775c81115fd3ba61cb8ee7849a325a772c56b091a1462771c33f081a3b8607083689dbf006400a80429dbb1f1c29487ce9db712dc2f14ed98e4e1e443ac4ed78e2e1f743e34ed5844e35fa769c2270e893b4640b8934982b0bfc60a4db5913e23344648db50cdd3b3e2b68d869b6f227c34b88cd11920bb42d18d831b6e3b340d7807516be19cc0618e429d9b168c34b86370bbd3b2e3ca8c489d9312642e34ec78756102e19f840a9d8b0dac2dec8770b7a1d02761c82911ad3b063178cce9d7f08243ae4ebd8b2616545a24ebb9d5a21f475cc59f12293ade22588d89d6b29ac51b89129a1f089c6874eb38fa63ac64078ccc9a1f1d04687836a8c4716843118eaf822e182a6b4c8210e3a35a2756c7230b3a21f2755c251049e2cba754c40306d13a9e3ad875705d6090a752c32b08d13a6674c85de9d47045c1cc440b88163a86111836684b30a0c14081f904b13a7e2cf859d02ca2cba74ec32b10a93a6e4d08c769d33176c068874f06d210044684e9791aa2ca474ac821160d3a4e62e83e092cf1eac4b34e9186560e8c2344e8f933e131a746c727184d3a2e59687dd16913a26225844912253a1e443839885b308942028325055a0b62742c10107313a0e0b38b409d0325140844e7f928224aa73ec63719d929965328019002a005c4d34e7b8e3a2bf273cc4a5001a265273bc33f10f939d662e87c69ccf399c0b442d98fbe0b62739c7df143939c61aa826e9cdf1c5c43e4e6d8942170a4d2c915134939ae43e871515cd39a644e88f09ccf304c5964e658b2e17d2731c3b1074e2a5a516c4031459398636f86e10031397e2b385710a0539765748ae7101e1f1a72dc1db030939660e080751caf12e43ae4e55862a0c6410c4e5384d21e3a728cc911601393e3cd87869c9b0114020860c9c9715c426e4c978e3a325a720ce411c931f6c5824e4796262c34722c80f0f89390e0ed81829c8338cc5824e3f8bae29a271ec7171c771f6c39e4e39960a38de2048c909c6b2714719c7170e7938c63ea87db15fd38be018802f070138b61a7888a9c57077c0904e29896613f2713c72d0f0d38861a7888b041a0df26f2ca0714ea01d26f1c5e10362176a69ec78909d61e3a607c07103052926018802f0709291602280430f1d29064fb820f072d28961048a24947b089c5c44a3987822a2a51ac38106fe0ba41224a318c6e3582516c33f0746089c1b34a298c6e1d0a512c2dd048528761128b849433229c69e40219406008250ac9f31439284e4f78a189417282c50a49f7940e284a4e7ca0f139d272e4f389ca9393277c4e449c793fe271a4e2c9fb138926fe4f189be936b27ac4da49a793ee269a4edc8a1181d026e4ed809a9347276c4d1499d93b2267201fc02d007d00d64e88034931b008c4c64a218062378a4e9c3091bc90136016804c808f027c0234049813e0122023c037008d012601b80488137274c04d40198032026a00bc0170135005600a809a804328f40104a1d945a008250cca290041285652280209427290401049cf949200824e5ca210041272650c8020938f28e401049c5946a00824dfca1d004126d65128020934f28c401049a3942a00824ceca13004102460488020811f023c0104045808a0082021c043004100fe01f8020806b00d4010498d939e0082049c09300410106020802080c32634030400d931a00324b5c98d12d5021e4df8086930f26fc4d34985937e2672496c9c5125924764e2891c9233271448c4939938e24e248ac9c7122925764e3895c9283271c4a04925938e24924bfc9cb12fd260e4e589b49303272c4d1496f939625ba4adc9cb12b524fe4e5893e9277272449d496d939225b24b0c9c912c10d264c2834892ff26041a4493b92fe0d2249cc983069124c64c38348810f24ec043492d9272021a030c93100c124ae4958060923b24b4030400d923a003248cc9190019245648a800c9a1b032c68643db8b620f6a69ec5b11a792436014890c990b0e9464247738e3a1dca6d6c0451b5936ce3ca8db29b770d546dd4c0f869a303a628c72f18a12dd60228b74865b028c19641ed814207b2072c02701c908ae014822a845b00a4116410b8072042a084c0390211095601d825484b300ec12c44c5807a1312263c03d098d129601584a4894700ac251457d814a15f25acc89d16b1011e01280468093009402440e3804e038a5aec88316b9378e16e8de29bcb02ac7104cc38f42330a626c0331899137602284dc81f700bc07d40fd805e03f207fc02f01fd0cd60558334867302ac19c433b81560cea0fac0a903e9013601f804c96f70b145bd4b6b808a2daa090c04102410cde0558336849700c4125426f808609ba25dc033097509260188248848b00c412242478062091a121c031048536760178de49b0f)) (q (ReplayFast.packedGroup 6 0xdc40358069074242344f3834d08722922846c3a1001e0044009837114160e944ef8b830c82283c44b8899121200841d189e3210b1eb43d089fb17f740c44e34371920a0dc45fd506f8d66283a1b8c883120a4214466837100d601a4837508593e619dc35089ef210e421430b908b8782277a842c0130022003c1e09085139142261c388f0a10f24145fd508598e6420e1a589e6a103116c04d507f812e210283ec305122541ee3f28020a0f33be4114822120ef038483ac4a1093e2d02839c7d10fca1d744fd50718ada19ca837c353086541b644486211b2141ae0fa86f103a623c27e9c61d1fa541a61148caaa0cf03dc1bf506588020e0a831c7b10a094186247856509b9417e26084c3165d4176217843100e92e1e46588c9085e10c45c34bc1919623243ac81b3178111862308136a0b710ac2168da900ea151c4644db79b6e1a5c46688c9085610b42a38074a0b3163c30b8fcaa0af1abc2f950558b16140a829c48509b9414617083fca09f089c555504d87f20b7c1ff42fb85f60804159504b99d60ff41898df8a09308fc3ac50198e26221480c873c9b7f15f46df89aca08f22c4457841d083614b47ec50458e7e410e43c83669feb1a8446488cd05da3fd403a854320831c1c38881d503e93fd60d581af1fe940fe452845307ed40f629284a2967f088459f503b883e1fc445850398e360d0443e50318e2a205c8188768a06f0eec1cb5033807a40ca818c81711aa157401e88d72062072c38a87e51fd6213449989ab0e7a157481ac52b0af940ce5a49028a0630c0460c502f881e0da2816c6df205720e447a50298aba409e0e58b2ca04b034c1a18368979f177c2f081b3179d2d1e38e8b46a04712cc7d150218d5e1c1a80fc0170032010280ec6b7187d3b561d58ed4a03700bc01985e4a03312642ed50178c7a308e4848c22a02b12e466a50138d6e2352808c6b315c9403e2c58710a01b1644329500b818203ea804ccbf15d9401e4409005920e2332801c2c7045940060ff822c969b3cac5a64ffd81be04e2795c443081e3cac4584f69838a0bfc5964f2b867e3caa760c7e510993a6634286831d112df633f86811d112d367b48e99155233c431e86af120a0f2c7fe8b4d153e1acc54e8b7d15362a74201833f1d820da27ffc3a518c13b0606f8ec114fd3fd648286a10bca1c4427788929d333da46788ff51f023a625bec9050d423f7c5be8fff027e1c2a7ffc9050d423f7c5be870b018206a407d4e99867e100c74c86410c662a3c7cb8ada9d33241435783cb1ffa2bd43598ae9120a224c1d18403067e28b457f8e9915b63e5c7608a8e9ffb1a4444f870b119223347fdc1ab1ff30bb42194ff78b461a342ef493d927a1afa7facf8116213a6635085a11d313fce64b8b069ed33da47c28aa49fe326ac2be4fef8d9e1b2c76f4fed806e00ec519822704fd3fae05280a310a93fa605480ad17021c327f3c449180d2fce3ff8bf29fcb3c0c1138a669fc306a43884d539fc2354a7f1c02f006627bc35085e49fc302a405688c70e213f7e3508fd38b42177a7b4c3a31ed23f4c5884f699ed233c27eec227121d3f6e01e80390bed3f662be806113613f5e25087e71da53a3635084b71d1a17943ff880101ea01d27eac6790b853f4e2218fd09ed33e147b44fd188063a927e7c6250d423f362d08b1c9ed30cfc5878a3b14de0eac22184031f9a0da41f183e1182e235c2358193038a0bfc7b44fcd961e0eac2018ed515fe0cfc1b48f9701a22b6c5ebc63117ad3f2e06f85c69f9318c47e3c68d0b462c72598c62516613f163b488770be53f0e20988b29ec30d547b04fc188223efe3f688b09f7b0b544584fbb882222c27dcc34707c53ede25e84949f6b1c84127876a9f670c9c7d8c7d9109d36fe4c88b49044a36fa7d7c821156d3eb63ca8e8c9f5710fc2208b2e9de7086c7794fa98b22170a7d3c4a50b8d3e9625b8fa38b42187c2ed4fa18e2a2c327cfc5a30d2e177a7b4cf6903d93e762be88529f37190c3a14d518b1e35427ccc7ab0eb13e5e1d48c609f2b1ec444c4f938b3217ca7c8c3270fda213a7c7c40f128d3e363f88b489f17165c43e4f898f3e2f927c3c119073135863218d609f0b110c5b34f838c562cc27c0c4431eff100c7484ba18e262e827bece430ce53dee31b8b1c9ed73dac3354f7990422a8a7bbc5b11eeb0d5c4454f738f221c9c3fa87589ee31c5c5804f6f82022e9a7abc7271ead3db64108b0a9ed7076c3394f69925a255a7b3cd870ce53d96136878e9ec7040409c4f6184ce0e5a7afc1a3018603ea7aec1a30186060c7adc4870a72025c28c440d867e10327acc81115e93d5e3ca8be49eab1c6c38c85351681305619f836907c60f8406c81c5182910362068df29ea714d45a44f5190222b6a63ec33f081a31f27a7c41111620b2c1f04f4d8fe228727a5c7e311613d2652a80150032005c4e54f478fb62ad27a2c4b718913d0e3df887c9e83304c0b54f3f8d0e24744db4f3d802e26fa79dc01713ed02c6058859b0be93ce641389329e6f009c012800102713cd625b875e9e6712dc2f04f31822e056a797cb2d0fc62d22205cd7f081608745a04f2d8962176a795c3e10f7a235a095c6bb02553ca62af85f29e4f1aec61f4f258b7624ac48a8f238e4621f224dc93309362cb2790c4a112253c7e55c8817156d) (ReplayFast.packedGroup 6 0x43c645088cea1df1f4c0104f5593b227440118cc70e8a3d543a050a5806600b43da90a4a1db1c544e350eb8f422262874c033005e18742d085dca1cf27644e890e591b2305c49e50e3922240a2870c41918c1437e2da806b00d21a847f188fb113a360c4668eed086641ac478870d08aa115c2b4809a9b23168430f8d90a1bb188484448b98fca22e286dc0130022003c3d88bfb8f3e2fea86cc81116e5263e4c78921008e037c25150d78fde3b4c86ac531115d434e0598168a1a3107c7df50cf806600b42c586250a094336404875ea19700cc01887a90ebd4326019802f0d2e431e2d185e2a18b012409e4989923a2622861c5910b8e1ce443e50af801e004c0088a130c6a3f8a84ec797189142262d08d90a107004c008800f142618cc7f1507f8d0622ba839c55b200711dc2884f698b2e2e92776c88111d93116024813896a3025483f46f78f56281a324ce2f13cd11ee3d18c0c86e30eb46304155a0e60d4c1a5806b00d2220c0aa83710c923bb21b8d09d13de0d4c1a5907300260044007837113ee220c0358069005e00b430990890c2a277c50a81171dea10cc0ab86f71199055684e89ef001e004c008837113ee00bc01690c313be05543098615142a045c6228ef482ab003c00980110c9242744f790730d22269c2c886770b86430c19e887d02aa11ec007801300220d4c4f5834b13962d441b889f7067a27644e88023080631ec0ff8911128a04240e381c91d25192684e89ef06a627ac008800f00260d2c4e5907311f642bc5074155a13a27bc0078013002241cc34889a70b2219dc1b889f70696272c2e1835313d60cf443e847b21062d440aa802113a2008c2018c7b0c9207fc39c8a0f168a3da44ac843d1fa2400c1f050c3a13a27bc0098011001e0d2c4e590732112037c860509da13a41ca860c0130022003c33b8691134e42fe2c885c4a17b207435d88dca177185465e419588de065423450b991f6353a85bc52b0a5a331a85ad09308d6065c0c98cbca12706740cc8cbc9deb222477a5073801e004c0088a0b20e6424a853c6c711e141ce83990a711612d46009800f00222d444e4834b1396034c841835313d60cf475450b3881e22c2844c0130022003c1b889f7111200cc01786130c3642225a8d08300260044007834b13960d4c4f5833d111200cc0178403216617845a850b38022003c009834b13960d4c4f5840321060cf431a8b5196a227ba7b4c88311e237dc3578f68a0e7004c008800f02aa00844438033006241ca7b4c5f513e505560aa800f0022004c7b490b1920e282a857c4030c913e2e114841506cd3da60aa8889006600bc0098011001e3da45098d910df6178a7b4d0af21063e2c50780130022003c19e909313b227440118443081224d45e98f4f182e0f8c1f0846b032e1a0c5a48f68a15f3e2c50780130022003c46c84432125420e0098011001e0dc44fb83a72105429e2079082a11317845094f8b920205560aa8f8b110642248578a0ea113004c008800f110e27640198023006242244fd875b0eba1ea43c887d10fea26fc4e38a0b192e1c7441087c5116222bc20d88d504a2329c46b841d0a4e40ca844c1550026004400783a1067a0d2c1a989cb13d6429c2018a2d13de278c63083bd13bd3e2e0098011001e3e2c507880d126a424a7c5c155002600440078883067a20bc41b8835138e026c38e90890026004400786e10dba27cc7c589a6a15f0e1c47747358e6a22ba856c5b910f942ae2e0836a8e6b21f439a85c282ab004c008800f0696272c0aa90a7142542a63ed89faa14f004c008800f2126004c008800f006600bc44485e30cee100c459909d141532ae1138caaa14b162c282415580260044007834b139605542019092a147134c4ff50a1844e1cfa84fc6d116b11bc6369809a82ab004400780130696272c1b889f7074e0cf40aa8c6113910556008800f00260d2c4e5909f141e0dc44fb83a7214605543148a1482ab428c0098011001e0dc44fb8883005e00b4378815502024282378c88303ca11ac21e86f111e1428e0098011001e0dc44fb8883005e00b40ad81011e6227cc850c39111e21abc66d509f80260044007837113ee0e9c19e8c6113be0d4c4f586490c2618547988a148c93110c0098011001e0dc44fb83a7067a27644e8802306d20d9c77183e107c6235c46c8c1708d203640fd82cd05fe071460a8649093542764448033005e426e35085e2a13320dc41a809aa0db1edc5ee437186e2420a1c4c7190e362d121b8c00f0022004c1c48a0b120a0dc25eec06b005a00c415282a906160cda1b8c37117ba003c008801306e218ac3d587b7112e27ec4df822720d94216195827ca0db0e841b8906d13de0cf4842836a8713004c008800f07121eac3db879f0f6227ec4df89c70042425e3f28cdca123004c008800f12122cd4010508b902e213a798c02f005a3cc25fdcbfb00410e261b88033005a18ac282889307122262842c0df21150e261b8888907121bcc3054a498f624252447c70d111e1c221b8c011001e004c1a589cb212227bc84289c901be292419e837106d1425631e889286e3003c009801106e2282c1a589cb081e424e1a989b4a10b0f043208011001e004c1a589cb06e2282c44b8b8311322424507802106a627ac8428b4ca1232224847c6331b2142363418b409493)))) (q (q (q (ReplayFast.packedGroup 6 0xe6c13684d108a2026a893c033005a162c27f4917817a27ec0aa85f71872040448b5125897a30e288dc6b30be9373e0aa802f0062373c88d511f8226026a6e7d11d20de27bc6e78a031e221ed44f145cb93b2274401185c70b9621ec75e85351dc231da788c0bd13f627644e880130022008c00782270f36271c66e8b8d0942127c843834306822d1448a898f06de105420b892a931f02f44fd849f0942089c4ec89d10046037c4c78f1105a20a0a843c0bd13f6089c4ec89d100460dac75080df1e21373e0098011001e02f44fd8dcf1bc33f744df4dcf908e44740098011001e41bc4f78155210e271c6f08dcf072d436e31f84fc9b9f02f44fd87151b9d3786009800f0022211c84389c7017a27ec035802f005a00c421e90cd053e09341c98c19141e114c4f5833f0806318423589df03ca3782843c15500d600b4018911e8de3004c008800f0de2421c50546f18022003c0098e2f13961bc4484912500411bc688e86f1141e02f44fd863d21b6226a892c0bd166a27ea378c011001e004c71789cb017a27ec47f86f113d618f444d8a3d0f6e278a378c15508a6229464e839711e20c643785091a122282a619c1011865448e2298c9ca1d323fc44b506f8022003c0098e2f139641bc87491038cee1a84891506f8026003c00880bd13f638bc4e5906f2249437e2238912a0df004c008800f1c5e27cc89381552192269c2cb91030732040471585f521be41ba881c00f0026004486489a7087a302c507845b21be1164881512b88a626d2894c89d11f223c2893c6350022003c0098e2f139616d480d8677215e448e6318a0aa23b00440078013074238bc4e5911d074626fa88ed11d140e0e843db8bdd0742448a892cc83141538be0aa8e2ea247242444a511d874205540178031223944862c785f6a23f09946de90cd053d44761d3911b8702279a88cc36f068209c41165115837a06fc46c50cd861a0cda840c8f510be23c270bc1170c522752647c45921011bde0fa870e8c930c5c13740bd8c9202f450386f7176718f469446f7817a1bda324c011001e004c05e8a07141619245078c8f00422ecc3ea87ad0f2626fc4e388171999363e389876a991f003c0088013141602f45038c8f139600cc0188d8f16d31f445994649817a281c03580330062192450188fd0f4a22543ad8c49077e21fc88a845908b60cd404d90991c2e2da2324c013001e004405e8a07108e2ecc3c989c70c9226fc5058ecb8faa3ac2647c155005e00c46474bb380d600cc0368031219919261df87ad17b902f605e89ff006200cc7654523849a0e7a05ec0130022003c29189bf0c9222340aa8033005e00b401880bd00420cac88c87d10eba1c4c40787d710aa1da43b585790aa212f4126825109fa446c200838313962ecc1cb839f02920f2288dc9d913a211c423481bd167944660098011001e148c4df80bd1d62008205ec0130022003c0aa8033005e00c405e875d0fa21fd450588b1166610041c189e6817b2214389876100260044007852302aa27644e88033005e008c01880bd13ce0e0c2009119141e208446b88d5194e24d422384450aba26d44999107141622c445987e30fc219dc63b85e30d0a27ba88cd119219701ac034845308b2116c21c909f013502f60098011001e148c4df864910fe1c4c3b089d913a2008c86589f32236283c88c843d08a6116422d89eb0136100c63d833f07c615341f0846b08d2087443e80bd03720bcc2cc8b2ea2371c4c0098011001e148c4df89d913a2008c41088d711aa329c64b84470bda15742608eab068621f288cc901222b21fc0aa801111de23c484c883703be444e137839ea197004c008800f137e1924865880d1042283c889890111dd444e0098011001e10f4229845908b627ac04d8403067e1b7c1f08b590f7a2ccc505509d82aa4272865c35d0026004400789bf111a05543b5824d176642761cb839f022e0f225d9c43d11ae283c22989eb08062ecc63d464982aa0e841d58648a113203c427464f9392186c30c90888a47004400780130c9e272c1d385228c9f05540178031076e0e02291c013001e004484e89c702aa00bc018852308020e0c4e58419082a105c2018a0b0e3a432c010880f0c9e1daa865c7f52195193e009800f0022271c38e89b513b2274403480230ed24454889800b040608043e38edd0f9e21f43e88c770aae432c4d08933004214440db86450c9e061459485eb141d444e1389113222f258c12a511582aa01ac00882f106020af446b903f141d444e4ec802312de2d2417d8edc8a4700cc01885230fa244463d7875ea21b0c04886510f840607e41b3510d85ea11a2885c34708820f8a291c013001e004484e89c704e2276401680230062442c010880f0e3a213442787c50f8e1dac18f8323065208041268255053e259429183bd076e25c449589c9139631f417d509d806600c484e510b8026004400790cb0fea22c450551098da223b2883c155005e00c4882c4290705440e368809a8de31b44378413393b22744011876f0ed6157c5968b4909422e3439e821f0a6a3c4c2e181330b91422650a90891425440633d88b2985f240c6174e7f9cfe038a87fc5910cf61712750c4151d4143f622a83f6a1f710541b390f9859a11a205fc0d9017d43de2ae8768a1eb10642344ee1882e3b82879c90111d9) (ReplayFast.packedGroup 6 0x3e3635a8cd8931f02f44fd80130022003c4df87150de244744c7419f817a27ec0098011001e26fc38a86f1223a067c4f78133131f0ee44e590a1044e37544c78b8c826701a44f9858f017a27ec32280130022003c4df8715223a272448d90991f1a1dac4068133020a040c84e909b043e2e1413f827d0fa2049c18f832b1e4232f450186850b1642c4438509d901a20b440d8a0f1406228c36390f2826702f44fd911d0026004400789bf0c8a27247c690a900d227cc38a876b101a42642c7891b19b21abc84e8f5503d604cc416881b141e280c45190f2a1530c94112827c9eab01a44f980bd13f6004c008800f137e44744ec89d1004604dc09d80dd01aa3c84237827d060a087c82f4f21817a27ec4ec89d100460c9419082791e423d5284ec6af0026004400781e90d7a072c507846b114623d4285912a9f1b426403489f30b1e02f44fd80130022003c4df871512364474128824f213633647c681e9039604ec13b846e9f1b0944127909b0b1e02f44fd89d913a2008c596905f1306035465e85c71b0604dc250827503d61a247c68b84a13727644e880232235426603489f30b1e02f44fd80130022003c4df8715123627644e880230bee30e43b4810502063aac24f84830f761cf2837c0bd006600b48374d83817a27ec2c785c7093e1c544ec89d1004604e409e8105020607ac755827f050208941908132833f1a346c1406980d216a40cf8a0f0d8602f44fd8715210f189430384bd194d263e299849f131e245c8434f11899e18426eac0bd13f6089c66e8b8d06de0dac16b84172269067e034819f114e004c008800f137e1d8422986d7222623c447a880d2132008405e89fb0026004400788fb141636463f28ccc833f01a42d486450bce02f44fd80130022003c4df87150de244744f58d9113ce0ee44e48dd5141e1b5c4518625033d37562858443126a11ac41681e921cd364684e89ea833f181c30584bd071a37543b4406980d227ac0cf850b8806426c4f3419f8026004400789bf134e01a44f58f110fa202f44fd86f1223a42744f383b9033e27243f487f105a20b545018a0b05063644238846913de04c422190c11966283a0cfc0130022003c4df89a700d2067c4f58f11017a27ec3b086f1223a27644e88033005a008c1dd83b913922e3410f8d9113de16442e385c301ba035429a8b4918ee2d14312850b097a41be27e85010b161ee2285c0bd13f61c544ec89d11872120c12882730a162cb42208468833f27ac05e89fb0e2a004c008800f213a279c0cf834510fa1644837509d817a28b44fd419f93d602f44fd87150de2004c008800f077227240cf906e9e2302f44fd871519ba279c5c28a1d0e7a087c788909b82aa00bc01890649e2302f44fd80130022003c37883b913921c54019802f1162282c0cf8a130b42426a0cfc0bd13f627644e880230b22128424f887d068e2454495867d02c6026e0f580dd033d01a600780130022269c05e89fb137e01ac034843d08a6026c2278a0f0a9a0cd484e89cb044e2e14008800f0026272c4df86f1223a1f4478883c121ba27244f780df0b2202f44fd82270e2a2764011887d171a17141b78533093e19f420a90a89e2300440078013139626fc378911d07922ed450188d911ae1abc406862313de1614788886ea13b02f44fd89d913a2004c0088023001e441c50588d911ae1ae44168b2d126642743f887ef18ee44e620e91278d0222ca84ec0bd13f61c544ec80231162287439e88af083a14c45a44069801e004c008876102aa01a4017803122260614893909d13ce441c50590651161449e00780690ec2444c0c280130022449c84e89caa26f24144645127801e004c00880bd13f6441c893509d8026004400789bf0de2447405e89fb02aa0d74113909d078243744e489ef01be0dbc200841907f222845055135817a27ec4ec80230a6644ce24f90a9922e31da84ec76102aa004484e826f06220ffc45290a8a22705540088095023e444a898c6b911b142a650780bd13f6004c008800f0e2a272c4df90a12152282c45089eb225f110c5d1512d823e0e7a893c7db1415446e082810320bd42a605e90a8a19f40c401050a38b1621c2717ce2f13cd41be6c88a129b9f19ec2e14c8f8b2e446a5eec31f10dd245e4e8802306860d045a246f1802600440078dcf219e2f744df906f13de05543788a0f214627cc2c79127097a17dc48b810113fe0e642688c8ea24f004c008800f225a0082851c0130022003c010832b017a27ec019802d224e02f44fd81550026004400784bd099e134c64789c7072e093461c46f1802600440078dcf219e00845ee89bf017a27ec89684bd0de230f48518a14a25b0cac05e89fb006600b4893c4ff0af2447e3e988568de341bc4f7858f0026004400790cf004202f44fd8155097a30f42fb89ff020213441cc809b0de1433e86789eb0022003c0098e2f1396100c19f80bd13f641bc4f7911d02aa449c3788399072e28b41b489e301be098488f89de8de327ac008800f002638bc4e584031b9e1bc44fb80bd13f644740168031087a3b544f182a9063e11a2893cdcf00260044007906f13de00cc016858309fe12f426784d113e6271c2c78916a19f373c0098011001e449c8678a1481371144227809aa24f41bc4f7858f1b9e055489384bd0bee245c08089ff0732)) (q (ReplayFast.packedGroup 6 0x281c1d1827d13c500b60118613006600bc01680130022003c018806b13ee186c30a89df142a045c0ab80bd13fe134c30786f509f902f605e89fb00260044007806b13ee008c018861b13be184c30a8a151e620ef44df82271baa16fc5c6406b8046184c03589e3077e09f6852906c80d7008c309806b017a27ec0098011001e225c482909080d700c401180130022003c1e089c90c2e037c50a85cb1baa271a018c0230c26004c008800f1426406c33b806b141600c445741558d9a32fa018c00f0022004c0118031142501ae30986a1203500c6309901b017a27ec0098011001e1f6c3508a0a804702f44fd80130022003c88e86f10046277c1dc83bd139626fc113871721421f6c3ef8a0b215e02f44fd874104fa16f4070913510f9008e05e89fb002600440078c450046283c01890ee8047311403589e702aa07ac0f489f3220e27ac2858917223a02f44fd89d913a2008c2218c1711ae11a417c8e8a988b01ac4f3815503d607a44f9910713d6142c48b911d017a27ec4ec89d1004634545078443182e235c23482f9165a2d2464d8c449a2b1bc403589e713e6441c4f5850b223a004c008800f076e26fc44e803111f600841958ccd1a2a11a2622c9f3002600440078a130c623f8a501c6b319e10556378806b13ce27cc88389eb0a1644740098011001e0edc4df846b08e2110c1958a0f0062280a034c5550af900c64f9889d00d6279c0aa802f00620e0c03489ff105e432c617c8f911dd27ce03589e702aa00bc0189065001e00440098a0b017a32444fd49178026004400780bd13f6245c50589a78fe2263e20d88b0922f004c008800f0de201ac4f383b7137e02f44fd910705b227aa0cfc8fb11dd04ce0eb812080d7003c0098011131e100420189b5001e0044009819f1426245c50588a100d501b60eb818480d702f4035806d0266233c4668907100d263e05e800f002600440cf8a13122e282c86489a700d600cc017806d131e008440381330bc63f4c44089f3119223ec50789ef8d662ca24c7c00f002600440cf8a13122e282c03489ff131e18dc617498f801e004c008819f1426048c48b8a0b06ba01a44ff86f1223a0554019802f005a00c41e482650f3a0a8c18f847108d2079421e839f0266241c2f18fd3110a22047158789119221743864917817a320c4fd45b38f3a30320cfc0df017a27ec88e827500d227fc06f819f0de20d7409182710792245c2d985c6922f004c008800f0b1e172c50a45b381be02f44fd911d033e089c03489ff0de20d7409182710792128424f879f0b660daa2e5c79f006600b4269862b0a0116ce4ec80130022008c007887b122e171463b86851766282a13ec0bd13f62764011836b06de21ec20b85c7094244ca0cfc06913fe44744f180df017a27ec019802d0026004400785b306d63b84110819f0942127c13e87a3142a134c3128500833f02f44fd85c70b9621dc39e40698de2447405e89fb00260044007806904e20ef41db89c91396067c4f780df04ea16cc1b5800f002600443788069076e272c1de89c9033e27bc05e89fb223a09c406f82750b663b84870871513b2274401182211df6263c2e5873c931f02f44fd89d90046128448e89b721861a222d9c0df017a27ec4ec802310f6171c250849f122e248463b804903d604f213ec9d913a2008c63b8b49168a248c0818c4484eb1054114836e833f004c008800f0de201a41db89cb026618c480d413380260044007910280d31bc40098011001e09d41dd89cb00d2284c31990831b0501a6009800f0de209d41e0819f00d216d40994275833e163403489f30ec2004c008800f04fa272413a85b30be509f60098011001e1bc41dc898f13963bfc50942758026003c0cf80690ec21bc40aa802f0062048c1e48383080209d40f481eb04fa16ce25e906f0c6227bc099c1330b6509f60cf858d017a27ec0098011001e26fc38a806913e6246c88e815513b227440118c390bee0934128810102062cb41cf8eab087a11a41928273169212745c64275833e055401780310de2048c1e48383080202f44fd858d00d227cc88e846b087a09d461c85f7049a04041cf4275817a27ec0098011001e44740cf8155005e00c4378812307920e0c200846b039611c42c689bf0e2a01a44f9891b0ec212f42f8813b20de09dc318876b1eaa27ba0cfc6f100260044007819f134e09d4509908f04fa272c1e48effa15e18d46c1ca0b20360bfe33b8c6284fb004c008800f02aa00cc01780310706178c20086770d4222cc5054275817a27ec03489f30b2e004c008800f137e1c5488e89d913a2008c4c789c904fa089c112821f13ce246c7c6827518721dac2608d83197a43fc33e867914162d2463b9107165a2d144f5830505fe142c1a383e09b0727644e8802301aa417c1908305050204c42374275817a27ec10f822513b22744011825104ea2cb44998d8301ba3c6433c8b4884fb02f44fd80130022003c4df8b8d093e12845c287d10e2a263c4e4806913e6165c88e89d913a2008c48d8f8d21321dac854827d1dfe32f4596867d1691426603489f3017a27ec7c685970026004400789bf0e2a246c4ec89d100460944755893301aa040c4d58cbd21fe323c2fb857d0cee282c50787671d3a32cc5014f8d820a3e32790c1650882073213ec0d501ba09fc13e81271e42) (ReplayFast.packedGroup 6 0x3f1605680a70a0a13f43ba84bd187a29b26b2c66b14c933e63938ca3015a02ac053808b011a33e453888fd0f4a2114437874d20c533e66518bc7015a02a438488ff1a4133260c086729947224c66488930f56225c6518a691aca29e44498cf90fca1c4c8504d65908e224c5e3887f00ca019c4648747100d266e3138d52929b29843668fe892333594536899b0c2a297448c8a691ab642ba48cc79512990d2648c8348933735947e2899b14da1e6c5388d5b213b3f1c594499b9aca3f146ad8fc714d229b450880ad0156029c04e89d70a06141425e8485093217cc2fc88770b36166408088d511b2203421e8305038e266c1cf826514a21cf43a087d1043e21bc4888a71103a2cb27e3c0ad015238327e2cd6514da02b40538795129a140c2828a5d097a12642c780ad015217cc35787090cee170a6b2c0ad014e43247e390c31aca29742c785f3097a140c3d38cf514e135963b085e71aca1e9c25b8a7119ae205c7e24fc791a6179c05680a90112023430a8a5d213a29a47e386e301721c22864c089011602343598a6501521abc05687090d1a29742c786150d2229e433b86bb0d7a284404e89d70b86126466b85c5115e22cc0cc853305ae2d24596882d0ee20c0446b50c394d2427684e8d52a183227c0328067119e316c58d84291ebd42be46985e7011a022405480ad0e121b8c30a861914ba29342d190af14aa42c607b85dea15f234c0468089015202b438486e30b4602ac05383a7190629e47cf85db01a203ac24c84a9134642a410d822714a21e8c12f82a2a1531d0443c836aa13b223484e8a791ab202b40548709214b1abc13d50538a06414c282509d8e2a02b4053890714e2306461e84bd19ae1264281874103f21d843998a11015a02a404e88bd120e1c2453887b90d5e205c60c8c3d04e223742e584c3088a426e043896904a942663d983bf11294246214834d07ed423e3e987c4a1070e6c3248398a0f3007407e506587020df40d79064a0e30d341be906f884a109c03a506d869e1cac1c0837d0eb21d6c0d7854720cb0bb403a4c0785ee301a5dbc7a1176d418645788b30fd6104c63b505d878a0f1c026505b809a13fa80fc5a1203d409e395875ca03f18842ed501b8a9206cc03a4eb98b3a3ae27fac66b0cda229c0e781a103053fbe1a2887c9ccf3f8c45086a7189e2d3c21588ca8323195c32881c30322399a7f1c8a1119a23242168b4e9f27162c31887069eab235c60b911505f22cb27a7c8b31e9e22c41f083e3182e11ac234853516920bcc0dc8b2c9e6300ac01487449e0f1e2478387869e3313340224f07899a09ac0224eff8e6e410a77dc5a320e2316a778c0c91c553b7e5268017003200544e44ed391120e5c1cd81dd02413aee28290610a013a360d780fa9d1723c4715839e9cb30e040628c4493d723ec4f54e4d8652244a2ebc5e30bae176a5c3c4751f25003e0078b869b6f003c6db4e2f801e416a6f2c00f20b937560078fee9b6b003c80f4bf3801e2fca6d4c00f1d192f060078bc0979f003c5e74da7801e3fd26cfc00f1b69360e0078f069afb003c76f4d15801e3962048c00f0121023e007808e8083003c0204093801e024a021c00f0085332e0078e4c808b003c0224a45801e291262cc00f1b51070600781c0989f003c6d34c45801e367a612c00f18b12dde0078c4e969f003c6124b3f801e2d3a503c00f16ed01d6007807493e70f5453849eb815a02a466549e780ce01940318de5011a02240458a650b2e231c3578613149a17cc2fa810301be165c1d3889d18e219e433e85c708ea3bc4508809d13ae0da41b783410b7a39e24efc1b3034e0fea432d0791979193e00788831112011401f89a313be1f443508b3f138a193c4f389eb004227cc2f184ff1b0a219446649eb801e2cfc4e2804513ce193c4ef87d1007e27ac4f98c4509fd279e3278b3f0d42277c44188891346281c46684f30bc636144f34a07967e27144ef8863140d193e0078b3f138a1a844ef88831346345461289e70c9e233268ac00f13be222435085db167e12642ef89c50fa2220c022803f01f206bc4e588cd188a140c39e8ed30e2a26fc3d189c6988b2cfc4e289df10ca281e5038020967f1a844448a0f8c622c72503c84713be27ac327c64f11f6273a4f9c00f110e010c022849909e61cf43c590ec93d71ccc42386a113be220c46689e785da22244038db90966176c4f585e293bf1a8444188c9120a220c46789df004222244fb89e713e6178c4ffc499191612dc4e249fb85ca0cda4f9c1af13d70dcc31a80fa93cf22242ef8401067a03441b989cb074e0da24f1c1a50305277e44189d98d42274648388c8922f220c1bf46f58d662352378c553204d193e01088110fa200d44ce898d0e2e2ca446b81cb109a2f8c39f873d0f8a2dcc42781fb0a5611dc17e891f010e2cb40c789a912ea24442888b7b068e3aea2e5c6bd088e23722dfc8fb196116f6250849f167d142e43c80b511aa235c3b4876b08ea080c18090e284fb162c3cd84fe817b17dc2ae85f480632e1450e803080d704142fa81bf026d00ce1128031843e2d02017c00f0086010419e833f1afa26d2016c22106820daa011c63d19d9004e08f839880230efc3d9889a801f004c008800f0046184c01689e7005e0eec1dc864f13ed00be717802d8046184c01683a1074e))) (q (q (ReplayFast.packedGroup 6 0x2a445e80ad0c02241453a88fb120e1db4357870914fa29c40458089011a1acc532806707aa29a2300cd5316e229d44938d530c0227ac6354601929a29f458d80ad015222f438686af0fea18024f5c0ad015222f4386894d011a02242f386e3113e233453e86af13d629542148cf293d729a46a98c6d129a163c05680a9117a1c343578d530c2617d404680890bce1b8c44f88cd0802163c3098a11013a275c31f8a4d0206037c63985c706de00b424f85bd044e24440cb89232189253645e889d119a2c6c3e88d53129a32bc534494d9aa618c44a649e78f2e2c8a4a6cb1b0fea29c44f38b71129a22f44f580ad01521c346a9863f18b531a6689846898b729d452e84010112022c0468a650b2e1abc30985d7015a029c52683b30f2a336c2f984bd09fe1e2c24c82650b8e29440928bc5865611c24f3cb1b129a0224045808d117a27ac532859716e21f4405680a90e1a1abc6a98613142202744eb8a6d178a29a43fa8a710e3a203c2f986310c7e297452689e714aa10a452c887d0f8e0d1c1a2884f1f1a0bcc82f4bc594da2c6c3e88cf91aa52dc631e8d5296372c6c45e85be963722f458d889f11912c6e6a988bd015a02a43868089011a18943714067815222f4056876d0d5e1c2453e8a7116e2297431a889f0b4619ac62d808b00ca018c04680671b0e146440885e3003a007c46b80fb21822c6c15e843d069a230c1fb4b71913e02a445e80ad0eda1abc3848a7d14e220445b887d11186022c044806511ae24d421e8bc514b235bc0c083f705560af43e387cb04221c742838a6d1aca19aa5b8c811113e02a445e80ad0e12175c0458089011a233c200893514b210a47a483a716e231a26b2cdbb0b520e5c0a481209abf254c0f6474d815a02a43a6870896e3186c06f83d11de60dba4f9c7d119991db63008a7c8e9b1b0c48c8a608c032ca453845d78c0227cc53680670e9a175c85780ad014e14143ba84fc8c031d34534876d0e26189439f860114f21d3445e8a690fa21f4c5b88a7093e7357c31289f29abf27cc3a68a6900ce175c857860114f2357c6a986cd120e29f47e28a7098c30e040608c4487a30eb463080df07a1357e3008a79117a02b4054870893e702343b08d4b0e9a29a42eb8067215e02b405384fd13e61d34534860114f222f443f890711921f4467c4d4b89221372688c2d108d133e63b68b84978f23ec4664295873e0a541cc48c7901e30ea2ebc5d70932231c2eb84990e9a29a43008a79117a21fc389873d0fa22742463c74d14d2322c53845d78c0229e43a688bd14d222142eb474d811a1ca4393860114f221fc05680a71a2219dc4638cf914e2352c53084dd09fe1d345e388c89a971c9c3008a790bce231c67c8d4b14e134463008a790e4e231c67c8a711a22352e5c08a610c0229e46a588fb14fa2ca43128fc69a973fa44a68d209a23180453c8727118e33e45388729015a029c04685e709ba2f1c6a9861309fe18c424c8cc714b92f1e5e38a7500ce023439485190c0229e4442887f0116022447d8a7d1652246435786b30df6359267cc0ad0156022c04687f510de21d447c8844918f231c3d38a70918f180453c88bd1a9621fc3008a790e8e233c20087130e4e29b45e38a75101e1dac12687690e561ca44d180af110e284404e89d71f6a094419583b108e211a40de843d20be0e7c08e8a608c0333e439587291346180446380b900ce023450c8d3914b133e66af8600991b06041fe4601815a02a430087090c02221443f808b01120234033861319f21ca43958519134619ac5328d1114c232345268dcf14ba03ac76d4dcf8b2e1ca439589a3015e1c9c536809d13ae19ec2e28ba5198e4404457853321260d843f18e7e991b0224045808d10fe2214300806719f21ca428c866b14ca344453085970e4e29b439589a300ca0af430988ab110e018c6468a5d174a12dc2f180c301e23d2419f8a5908760ff2688c0890116023443f88850c02019c67c87290a3219ac53286130c5a2934646861f14b932362c8867b0e4e29b44438713015a02ac2e280d101be29542e19101115e317c299840105ae1f4453883830e9608fc4378a51101a3ed43b48475191933e653487131b9d1806389860119f234445348dcf8eda358e3ed873e9a2329f435788d50e4e358a67ccbc714ea180453e891914c21abc442808b011202343618a6519f22c7453487db203133e652e87bb8b2219ec45786510f762352300c8ab00ca019c67c8d111b9e202c05680a70e521e9c3a684ff0a0a18047254dcf80ca019c4044d1180ca019c393880a99f3373c8618a7119f222143d38d11219638fa688cdcf218629c46888cf89c7f29742ed8e3f0bc5430e05680a72186141427e84910eea1b3472550cb81160224046867b0d8e2992861c08b01120234363863114ca297484ec67b18bd373e3668dcf14d242745388cf909e624046a9509d89321c4c69f4dcf94c2122c24c80ad014e022c044808d0e4e1d2472586c714ca165c25b850314ba184c6e74cf9815a02ac43788e310e9328e33d88ae978f18f467c8a69110a2f1c8618a5d0bb61264651909d14fa23dc71e8a78a13b432c5388bc72139432e4848ca2a18702b405380670b6a33e485790c320c629c2864c90511fe29e48188a7ca187019c2da8cf9215e29a46518fc511fe29f2857c48b0975) (ReplayFast.packedGroup 6 0x2d5a530c9d7120229c40318a6114b92e064eb890114e202b40318a5d0c62029c27e8a61893212dc6458a6894ab065c2354a5180c6297405480a707420ecc1d38a4d14aa18d4691412780c62974530861d024d2846340867f1691275e0318a5d0c62354a494c0631252297248cc8d9013b071c2fa4063813a18fc03140ab883a019634288b280c702ac53e89d714ea019c04e85b5015a02a4053808b00ca018c48c8a6117021c243578a1111b210f42218117077229640ab843b06a6367407f8d4707e9284648c8a610b6a02a4053815f19de05724ebc09d0c8216d44eb83c71aa62424538899b14da43243a18a6893af0f0405480a700c6057c0ae80c101fd27061e0889893370f1c6b040ab813a019c53c80ad015202ac33b90cb0c7e1c222adc3231c9902e61cc8e71073902ae055809d1336163c47f8a750ab6126405c863f013902c607181ed037e02c24cdca610c52049a2adccc7015623fc53a86130c2a049e05680a914c22e043668708817302a4053861519ae32f42fb80d10202055a055c09d0c7e354a04ec06714f2049c04e8a7d01561abc05680a90171142e39a84a48157027453e812700ce29e405680a9015602e638686770172228c6b888f08157027453e806714f2022c044808d0d8e432c532900d2202058420085eb1a150276093855b0b1e293430b806714f2284405680ab015202744eb899b14e2142c38686af11b22354406830510e221cc3e8879b1a561ed43d38a6d14a229a443e812b0e7e3d3466e88af16e217d410f8e99010e040c498450b824e156c4cd8a710b1e293430b806714f219dc50880ad015602744eb85c50b8622bc4e087d114da21d44388d2b101a142c43e499b80ce29e42ad81270b1e293430b80ad015202744eb812b16e231cc6798cc30d5e1c3433b89c1115e22cc53687eb083a2d244cd4cc396e2175c508809d11b223542fa85f3088611144068817020612f40c7808714da1e1c1ee8795098e29a40058719126221f2639ca4d0ab6185c2c7806714f22dc40958127142202b4054809d13ae31cc86886770d0a1a0c5a4870d165a1abc40f88d49383175c33b8d5b115e170c3ca89c09347083c1ff4127824e29d4044808b011a019c53c89a31e922ccc0338a79121234924d1c12714ea242453889a314da330c528832b00ce29e447f8a7d077633dc53487e51022213a67bc793195f18f444c49a380ce29e40938a7511fe29f44848a71102e40c4534816914a229c4493c7d5199905a61df863d1c49049e52683b30ab6019c53c8a4d0c2e049c34186850b1e02744eb8169134602f4095810114fa24045388cf31692248c6578947017a04040e68419115a295442989270aa617ca657c33d06562944024894708be119c30b813d08d6037c2048a5514b20edc22983989347156c0338a79149a185c093867b0d061a142c7809d13ae268c4808a7119e62d244918caf020a07a42fa813b0396355c0244cf388363efa657c0890116023453288a30d8e019c53c8a11013a26b4596857d06462154406830511ea11a42298d1c9347156c52686170b1e284404e8a7d16e232bc4d18ec3165932be0338a79024e1a0c342809d13ae2d24636c41b1e9531ae06f836e98b7129448a8c05816a171a5b8c1050d7a17d258dc7ed11620b3c42741698ab6019c53c8a4d0c2e163c8708a5502d202f4080812b14fa240453881cd124e17cc2a98e9d14a22ef412682650ee229b2493c4c30aa229b474e8bad14a107362b08f2882d3156c0338a790b1e21f4446808901160234093867b14ca1a0c34286770bae02744eb816914fa242c48c86ef1a56073452c892708362d244d188d711b2203435e899b14da3c1c4f5c5b10302229c33749a39422027422284471659249e2ad8d2b00ce29e409386830d0a284405680ab013a275c458892710de203446b85cb088a3cba0e6ca11013a275c20484431e9d05a6526806714f2438452a834b0112022c04681270cf629942da85d700ca018c48088a314e205a452c8439081222c43f28a6918ca16c42d780fd134605b611c838282d3049c044808b011a019c53c867b14ca1b1c4808a71114602744eb845311ea20343ea90471099049e0b4855b0b1e293430b806714f2175c04e89d7024e29c44808a7d0b8a035406e85c3116622bc5e984990a660b5c3e8891d169225440b681cd133629b43cd87db0eae29a24cdca11013a3c9c59687bb888a20b446b41cd820a1af488a84470399049e2ad858f149a185c0338a790bae02744eb85c50b8631cc45988af01ba12642998a5505ae1f443f2806114d226543ae821b047e29441d7832b0506129409384750bed05a62ad858f149a185c0338a79013a275c3dd8a7d120229c469385c501aa03742e19101115e2f4c7c6853305ae018448e899512a212940b484770ca91eee0338a790ab61acc3dd455b815a02a45308b810ab629d4313899b0e1223fc48486af14fa29c467f8cf693831264602455b949a186c5c08a6100ce29e450880ad01520274045808913ae023431287090d5e1b343618a7d14ca19ec2c885c501ba170c88088af201a194446a88d90a4a156a4a6c0611381156e16b81c30ab641f2493c7d100ce22c453c48bd881222c23b6c8890b5a03f41c14601883611a21eac5530ac22132033c0ad015222f4300890711f61db4357870918d6)) (q (ReplayFast.packedGroup 6 0x327447c8ae9101e3f745738ab1233e276c0ed8d7c98874684442880d0b42169c2d28a15041e2084573881118862ba28d0c5a10e2e0aac5b987c715d21f6c5768e67920e399a8cfc881110a20e447a85710f1d40ae44086d12055462e2d0918b074e2ac28c5c3a10b42169c2d28a151112467c1cd8ed301ee462c8ce519f84ba46761d88a9ca337241c350900e9a230b5c68850f985a643e28ccc18500ea0764215919785720fda80dc8851661018e031901aa0bb018c82e506580c64192838c06320e1416e031905a9ccf018c7334fe380c63f8a836c06320d9003e031800e9b6f018c6db4e2f80c638ba6f2c0631bc937560318dd49b6b018c6da4bf380c62fca6d4c0631b512f060318bc0979f018c5e74da780c6369a6cfc0631b3d360e0318d829a2b018c68a401780c6005a00ac0630029006603180189cc3018c7304c5980c631620e0c063038136b60318dac989f018c6274d8580c63612612c06318492dde0318b76969f018c5a74b3f80c62cfa5bac06316e9281e0318a06809b018c0264b6b80c62daa03ac06300e946562c7887ca3271e6c418919189a21e328c7c0631aca005400c8017008a1e328c6c0630d321a5403a518b911216942d38381046201028c4c0f7035606b483388890bbd461e44e889f15f5358e38b8d62a30b0ba412451638b420d4c4528bd50d9a187408e811f11ea181c2b990c322c60c548c1c3ff230306940c2517f877a3a8a8bec3a5204945ee4808df6a2f3018c6f288cb22ef0bac1c14f3b80c6006479d517591de3f141cf517380c63164404504980c608fc824875b0a8e4192682c9091a0941be031906ea2e30ba48b7c1b3087145b617682eb070924fe49f895481af26ac4d689af12662d2412980d712293cf603180191e7945ae0318de50fea37027e3c06307361e2c7e38788a2d315bc8b3c5a90cea29f43359165834e43228b1c8a508aa0fdc18a88f49bff07846ff516180c61a7c3518074a2bf018c00b8015003226d28aec063096e2c743ab875b1bc615241758074a2b71d5c3af85050e56012c12151598f421e221efc7a307bd455e08e839ea2ab08cc72a515386b60d644e55151803a04828a7c83b11e943260eb90c8a29b04fc8a5c1a903e945263ea8ab8a28f1e443c4514598ee20a44995143861a21ba8a0c4cf0c0d44fe318858b0e1144f62049100a27708ac12a896112b144d625e8d1aa267317c55c512b88360ca4234511d85f625b463b50d38caa19440e290d2a2371b44889c83511d9046e08d808ea20f018c14e804c821b04340475103a0622ae2879c6270c0d43be55c8811157d43b617483f6a1cf09b43c450e3862e116c6b250e1958e089c54c50dd8cea19ac0d38182a1972b2c3f28ac6a193031c0c150c580c623c47e388eca187018c00a8db4a183210447a50918e2a1cf2847cab9101e2ada83ec53b0a3141a615d83f6a0bf0454305503f84c20e5a81ec1af087540de1df83ff041e09ba814c31b1081405622c8fe980c6005c00c801514153f7e28085030a7e12ea7e3c1dd16d53f1618c8d649f7f047c3054d6580c635927cdc04300820e7a5a6c27116991db62d0876c9f1b1f7c834483f80c6068c03a483d907a026441f4dbf814a36fa1e8c61b07a100ce01480328b7b00a42de4f4f807a417a7a5c35d16993aae01d8eaa9e5f0ecc8704eb593fa3ad2794c717211d3bce30b8f8c9d430e8c7504e998fee4052653c71d194d1bc605286f09cff00f48144e538e5e394a6cac8a51b2939c645090909c9b18747ef4e3f88ee40f271dc353207d373e28085650a0937260318017002a00644e34d9d8ae21e7c3c34c47988e35f2099c0c7026535f603180150032005c5224d7183be0e7a6b7caa704ca2c2261ac0631869359600b8d7c9ab716344454d578e46102a6a9c40101a20dfa6a3c34b06fe0e5c200843d08d134ae44f8dc89a4b006c11c8c449a430d644454d1d8b42222a689c35308a60e5a685c34b022e0ee41cd4d03803603ea67fc34b188a318400d908299f3081c3ad4cf7914e222a677c3c11f35335e07b8cc387860e0265ec8a5111531ce3ca8788972b1e4c44c4b818c862eaa5a5c2090489262621488ce884726242114a7d8b522e5253cc009094529d612e839694e30eec44a4a6d88d611c417b832c86cb0efc1b24a698036081c6224a61914623b252ec71b03f21cfa52ccb4b04a929464178c42949b265425149d7905a235c18085d69253007407d474d85a20b5c23842cf859e0cb22ebc7150ed5049e1a59036815b22846a440a98b523522053c7db0e2e0236648873f0802086c1be408b840e0912044c7e918ed019e4088ccc80c7018c52e80ad0c62275c0448a7511fe019c53c8d0314d229f44848a71206229b4053879f0a0a12643f28e328113018c52e8631125202a40568709011602340448a7d0e9a1b8c2d08b1d14d21abc09384bd0c0a134c5368c39049a33c446c8a59087a35da093c12714e2018c52e8631125202a40568709011602340448a7d0e9a1b8c2d08b1d14d2019c53c80a709fa140c24c8d2b1c75049e0318a5d0c6224a405480ad0e123484045c06714f202a449480ad00c6297431887090d5e275c2eb80a7011602240468901024e1b1c5388a6514a2165c5c084bd14c217cc2fd8619020229340ab80d101ee3d2420c8b3516660dbc5348b578fa2) (ReplayFast.packedGroup 6 0x468a745c88911023a2c20091a38706174c5e34e8b8b42169c44488811d1611a41958a9d076e0e0407b8ed29d1710f41cb83b911f63a2a78ac58d1cd70cfc7374d478b4201b4561821b1a8e31ec5584d478b42169c2d28a1504622a7411a8c59040e2e7c5728dc515d222041d8821b1a8e3c544674d4786560dd41bd8d469b8b168444091a30ff62d3c3558dc5156237948024dc58b422e7c57291a30ffa01b42d385a5142a2b0c201858d1cd634545618403067e2224442821905560afc72a83131b8a220461751a38d42395a735c33f1daa2a7412f8e6aa28b222411a842f0705395e44089d09bcf0e841d9838101ee2a1a5cfc5a100da2b0c2d385a5142a2e7c11c8ab11a2b086c63d4b9f8b4201b4561858d0b9a2ac45cf8c959cb62b9a5cfc5a1173e379c400806d0b4e169450a8889110a32541078d15057d379e4408885119e17443ae4d159caa31ca5cfc5a100da2b0c2e68ab1067e169c2d28a15111222042c6888508022e7c03781b31a2a2ba48d888c31bce396c5738e5704320aac15f8313228a37166e28aeea28b220472ec83b11dd396e38e8e769caf0e9c12f8fd11539379e561843d08862bbc47788f11caa15d415f8c951081371622183e09a2b1fd44e84b9f910a2fcc5cf4c4384ba3d2a2e6c5cd085e10c472b45cd911222041c191a30ba62fcc467406d911a16842d18ae314be28ac4f88c4315ca39740368aef235a10042e6843d11ae305c46c8e670d722bb445888b30a6a1a043f191448b9b22342d08c4315ca39740368aef235a10042d385a5142a297c4f88889110222142e6818b085a069457683ff116222cc10487d10a6a1d6476c87e30f522b9c5a48a9d1042325c6538ba311aa094473f45cd911a16846218ae51cba01b48d684010b46169c2d28a151112220468a83ff1cce061472d8aed03ae073c45986771bce07044428a070eba37142e6886790ce1c2a68ac8851a2946b62d08aef0b4e169450a85a31112220444291b3235a0fdc68ac209057234528d6c43d11ae20348d683fd03b206128d9c5a115de169c2d28a1511122204442806f236610f446b88d9101a1abc8b091ad07fa07640d091b5040e08cc11c91b72373113c00b51b78b42169c44485850e1218d409083c9073546d6444888504320c5c8da8016a35b083c5d191aca36716842d385a5142a2224440888507ee0fe410882bb0412069c0b881a1002e46d42ba91b2a36b16146e251b38d5e15c446a878f10422b9a6e2c8850e121c342e6875d10c61d6a036ce5d0b42310c57285a70b4a28542d18889110201b46e291b900ea114c1fb83f9057605c400b88350da223d28d6d14715cd468e44480f90705371622984010b42310c5728e5d00da169c2d28a150b46222444088851b8a10b40d981a503562bb41ff88b104121f443ae87590b9a240464e88610e21371650a81c100ea08dc16f8ed904320ffc573824d1cb63712036c5a10b4e169450a85a311122204442807100e63454103820908a60e7c03683fe9cbb16846218ae52316169c2d28a150b462224440888515d239748d18aed235a46cc3e888b1115e100433b91b50eb646e440480710a8646dc15d91bb07f2061472d8097237b23d43ca8840a37716842d385a5142a220444485a3236e0aec22b80170da22ccc558838301ee173c0fa8708a37301bc15c91b787ee0ff422b8184a36b1f442d08aed111217541c18b33156146ce2d185a70b42169450a918b18862b9457491a315da46b48d8c885173d46b65718a5f13e2086c1198239153a46b455851af83ae0e7a8d6d0d116660cac20c8c630fd60a0c234847106de1a0448e81bd0262255c0f651a39cba168462191a315c946ae3ca8c46a3532204442875d097217448d3c8cf234b10b42158074a347220447d86a123432334464842d17e539762d08ae918862b942d385a5142a168c5718aef1652204446b8e5d0556082415c91a323422bb28d1cc5f0faa191c3e551a1a2c216842d18ae316521adc35c881114be28ac4f888811cae062c21688cf0fa2213c3e58c070652442628489129caf221403a8bf31cad397621e85a10b46169c2d28a151112220444283f707fe10040d2818503ae251c5768bf3233212e43ae8de7840e0e7a621c3cb0b42169c2d28a1503ee168c5718a5f1456379c5778c4315d21c5c3e98b2910221f1c35c86b7109e0bcc596896f16f5310e2d08de715de168c5718c4314be28ac4f885a7111222047338aed192210041fe83f703b210f40c288d7182e23640c586b90e2e1f6c63388290cfe191c49987cd059231da6f3c5a1188622246f38aed0b46169c440845307ee0ffc2168e5b11f623c26f3cc430b42169c2d28a151bce2ba43f288b1080238ea6f3c8891102397441a88370fb6005c45884571bcd39764448881192210041fe83f703b211544809109002d310e2d085a70b4a28542d18ae311020aac15d871718862bbc8d08aed19221f6c63387c70f9a1a0433f880d0a1a39744808c9d11da115c36880169cbb1f6c38b8a5f145627c45748e5d102a1cfc1698c77126606dc00b8453205546862d08c4315de169c2d28a1505720aac62c91a315d246845b951a391f23f8a8d0c5a10b4e169450a8c4315de083c4448881101a468454e84531a2623d41cf83bd1c5546862d085a70b4a285410782bb08a62034440888511ea))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4a94953cadb15b22a6c7658adea54b4a8495185c70c2a2a745768ecb15cd4a8e5848aa71d962c52950cb0f154a0ec4235529f82b605740d480fea53b2b6c2c78ae8a5371c7456c52998b52181a949c3f3012e0264949845ca52f2b0c2c78ac0a52b13cc2718606a5270fcc04b801b0db614fc948c1830342331627984ef0e1121a61f98099012e007c00d84bb086e01c40c1845d0a7f228c36d867087e7229c1ac853f0b462d6c3628cc50a7e229c77d83ed119e114c0bc83f30b4610f424c866b0a26158c03a84f30f361ed43838869043608d473d928d25094a3e5d18b08a51b39ec46b87412517208457e528992021c1a29fccc50f4e1b1429f526ba5122afa29fc01f114e331421b84bb0a7e13cc935885f0e0d4a169428b18a5132aac5829287844e1d02942caab160a39248508abea4d30df41c183b901f93316453835924d24a142d18efb07da05e41f987b7096601d4662809906720bba942d2690f5649a4229801f097610dc29f84e30f3e1b1493d4e7b8e2e39ea937cb19192e2c2a934c6c524de114c27984e309de1e54934927b907a15da054c8a7015149be22988a724de3bec93d86670ac613cc934d2690e0d4a0e5528aff19562ae293dc8a724de168c93d52818e5e222a937c6c508a6007c25d84f30a7e49bc93fc90b0e0d49f64878b02a4f71b14335527986fa0e0c1e180fca4ef1c5c3a052759622322c581527395ae322c56d527195ca322c574526f914e49b428991a6a4db229c33883ed119d1df63be8218a4d719ac2d184bb0a7e138c2bb52698a260d6400f88a724ce19bc1f983ed02f2233c48587ab0f6e222c1068868a4cf229c2d184bb0f56469c485526580da2c72931c3a1073549862968f3ea4bf1a34318858b1fee49768a58708a4b7284c1b88edea19f433c4e2525983ba075c1ff5257961619ec57952558f4e309a929c6150d862bba5aac5b116a949461288825904a1daa927c6cf0d9647fe00b91fea49b14fc2a28710a49710bc3fe88caa20b0d348824f678b463bec7b352498bc603441b45247894e13fc29b8496a48b162c38652438c6248b2920c8870701481e393825f240d262e11d8384889b262c226523f808e096291ec7270f2e1e22741c1631d0548ee1d88ea4a3bb134c8ee52398dc21b7c6b251ab8e4e46aa91bc7d315c948d608783c8a4671f54576523186ae0d54327522f88b61b4c47a522d8e4e1e548ae42df83b60d4c1ff8dff05be0af2902c6e10dbe48b41369205110e0d54907878ea40b09b41cf92050c0a394a916c357002a09b48ab522b80860e7a914c355011d489e0688fd2a44b045c3148dd10c1e37dc476845b16d530be44e8837185d488e25485daa283187c8a0522192fa29b290fc45908b6006290ec2610739486e377921a872b1e8c1ca5213877a484a90dc6e90bb548663d19190a42f1b4485c52158f460a828c8c8392321484e22d921182260e72907c4d90089483608f91d0a40b44b41cf915723a247849028040a25b116c896520b883211aa3bac4db1b5a113c2288774a4133f143c549e78e4e279a903c7970f15481626c878ea4072e9c08e91e0a4030c3443851ff802a00644e74f1d83d63c728fec11d0b5a18428fdc8311066430a8fcc87310d60b9c19a51f792ba24aa730c6e1023e116c04a8dbb0f0a398430885ad011d47d61a583b71b793866135872f002e20e470c51f3835607d28f8c40106fd47be00c8015002e28523bad18f1afa1dd44428610a3db09b46c186109e0319dc78051eb809a140a8f4d0c308b204747e2826711ea01044408dcaa3cf0a9c15282e3066d47961a583b7207d478e03a84b90bb54786397872d0081477e3c4826d188d47763d1878ca3b709b422c914f10fe1e3a8ecc63522c2177a8ebc2390701475613691d388b20e5a8e8c8391076430a8e7c5810aed473612090650eb9398673085ab0c21472e22988a511e93ce64148f38a393185489051c79b2a23bc41a90c2a38b03cc1bf50f584ca0e6a434c09900ea21a419c880305dd21a6434886305dd3d4e20c90f508d62ccc63182d11eaa065c7a951c38b5e16c44e351c187820efc02646218c4224da5e3c6a1113a2f1a8dfc89d11f637da8ddc7b70c6e0efc44c51b7876e0d2c83251b59da6097402151b1984a2e7c8d851b38802100c2f58ac8a363232c46486a91bc946b616f82bea34707c422d811303c5462e119875aa14708c41be4de7919a23245cfc7fb1bc9284611c875c80db462c2d08de715de2e7c576806d1586168c5718a5f145627c4204844317a622f423584690cfe1a046888b491ea9112e7f38a1108962df640e90128897112c7e08b7d12664182508cfe71f82236460b86b912662cb450890609e2b013427e4de78b42379c4808ae9173e2bb40368b6315853a2e0ef81e11b75379e2d08b9f15da01b456184091bce1f444584de78b422e7c576806d1586169c2d28a1511022d8c5748de711e223b418d883508b6005a6f3c6d10da6005c41b88ef061a428a6e2c459002d351e35085be973f16840368ac3173e2bbc6e28f8515d12e7e6a385a1173e2b940368ac31e2a2ac474585a11112379a745c5a10b4a169c0368ac3173e2b946e28ae91a8e3c545588a1511023a2c8d18401085e316457488fb0b7e1f44634832b04ba2a728d1c06d0b42351c5618b9f15ca3c5455888891102) (ReplayFast.packedGroup 6 0x4b0458440cb91ce032c45383f3119e4a96215842d096a01d21f9c8e7096e239c3d583f311ce4a9406552ed914e2d5496f866aa54b1d4c22992ed254a10f422787950f4e12ac97792f1802a15b466452ef939e271c5da80209993229c2d88cc8a5db229c952843d09322d5496f866b0cda163444485af0b524b0c96683ed1416273c02189f7142628544c6899d006a010430a839b0b8e0e840688f5307063d22975cb15161e3e3c55d466991b22b443348b18a5c7185450952e1908635f2959cacd162e4acc5534f379e6e2b3a96bcac9102e2b2a7bacacf16323cde5548b4d157919a65898f8f157d032e95288e70e920fcc065845d01324b0c6c38669113e233c33981a51eea060a334c8e7096e239c3d58f370d5e4a94065845d062e0c6c4738749087a19a496b84e30f1e236497052d781960fcc952845d2586239c27984e309564b5c306466981963cdc1f992a508ba239c3a986690772307407492e28cd31d24952845d062e4b0c632866906961d4c972838d09e613bc3d384ab1216024482080ed019d4b961a58c6107353cde95280cb08ba02646c383f32586239c335889f096e4b924eecf3713b94ba63ea8acaa5cf1f5458940cb8d8e032a972c8830196239c3a483f3087a117404c831b062e361c336816125ca031c0bb839b25ce138c3c783a125d20ee40fa8cc4a5d34b8446b8faf19d227a45118a571ea62b3a674c33f19d14b9e2718610a5cb1174971c4ab01214b865708ad115de2c3455f92b7867e1c748ca4f2f867e3cba065c8a311ce1d4c3a483f308b6032c44485af0b62010c01f804125be0e6c33692a3030606940d08f99070613cc3d781570791032e445866f0cd6032c96f48e791ce168c95b88a707e63d9c0c092df0cd64a94357843d089e114c36288d923fd4b7e6c3848701254ade47392a5256e227c7b392a309e63e7a870d0e115594b6e30e92daa5bb168c33692a30bbd4b6e30589372186047426a8044a5af0474048502f959640bc55c52b7a54a4adc22e92d7087a1abc24c92c6a54b025c95252d791ce168c04c80951b0e19b4949d2a325254b4e06381209d23106474852b9958e322c56552b791ce228c7b381d92546168c949526d886a0bba473c8e7086e4adc95c83f309324b5c93692af25a54b5e47392b7120e4b5a96cc24705dd49ae582871724d54b5e45388c8a5ab00540104bfb9416273c5fd89c4a56f0fcc4738453087a4ada969c6c500320054964c9c51916008295bc499256e229c21b849916aa19ac2d78a0b1c7a271295cc44f11cf0fcc47392b9086e4abc22e843725a2303c96452d18db619ac966c5af0b62024a964c6c70cd94ae647392b91146076422e4c0f8032005460784baa573228c47384371b4219b265ac9e3119d239e95c843707e64b0c964866b11ce1abc186831b09de10f424c8cb525994b3e0d290c8a59b2364965cb0519162c4a473c8e711914b2621b92b907e64b0c33592c925954a8e06192a2a5974b0c22c84370cd61abc21e84991ef94b26186831b09de1264438843d11ce4ada963c8d925194b0e2d785b101214ae695c8317110622042778437087a126495f84f317be4b0a63ccb0318f22c42962ce3111614b0e33687070e1222447fa80c707354afe44f88a325194ae62778499257213cc95f52c1a0622c3a95fc89f114610f493f86af1efb3df493a52b990fe138c18b831b0f1e10f495c92bd8932228c44f87b5250b39ec94288d7251638f495dcacf157a28b455452b9862e227c04a843707e610f424c92bb00e201cc6e292bd257219b295ec883030643240618bbd048a0e0a95dc881086e126425d801d09e613bc95c8ff50e114ae6451889f256f2f7c9464dc580e201cc21c43f39b8a0fcc95291b89efb23647204e21912238826e2c3f31b8a4a9400b84b71ef94a960f081d925713df66e28095062e0c4c27992b700360fcc6c392a525763df424c821b0d5e39ec21e88d90e822c1295bc5a300364adc956c87f25594a962d192a50cd94aee18d84e31ca54ade2ef92a31ecd4ac671892b116053df61f988689b8b0fcc6e28f7d0e561d4c95b801702fe078495ccd870cd94ade1ac8317256b0aec10c4f7d9b8a0fcc21b8f7d03c246e2958c7d316214a367208b189efb19b40bf91b89b8b007c00d8dc510fe22143a484bb086e01c47be866a9b8b0fcc94687531b0e371495881e1002e30d4189835504314ace5a68abaa56319b40b98017186a0c4c10c8889110619aa946c3f309c6007c24c84bb086e4abc0388dc5002e0c6c434928c9b8f2aac58c8b05161a2c4c195880f1b8d494e9298ae0a51b394c10d843d25194a3e9478b16a51b39ec3a0928d160937166e292af83c20764336c66d110219c26e2c017186a371418992ad910608626e2c01b002e30d40c183130ce6222410c486988b637121f9c3f310d24aae04b809908b94a962ef92a38346060a434c8690b460fcc04b801b11463bec0c181a3252713cc2ef486987e6026404b849910d21cac3a992930ad6158c2b68f9909e613dc3ca87af0f4e117421e88a325321c242df81e506aa222c2c691ad254a4a8695092ab2546398c956920b15594ab6204846aa5572b3c55e8e5b16154aa65518ac91efe2ada950cacb1622102495052a586fa0e0c1dc914aa35b0d540f2843d080246b40d5821903ea0e4c1c5815b01a2)) (q (ReplayFast.packedGroup 6 0x1d4c3a480cb0d8e4d8444485b111ea4d8c94886710ade3f146da53659112099c1cf53639112395496153619146032c3639348a6bf1d244455285a3ee08aa607c5c70336170a473c8e7113e4c9460785b10b4613bc21b84bb00e213cc8679284a6bb213c99fc32b15414a16473889f181e168c21b93250b6212ec03881830ce2138c4678889250a032c3628da3267e1ee49adc3b726854cfe2d485b1110a29147e29344948b35f47298a44981f239c992889f181e025c6c38f6aa5bb03040204c0f91ce4c9444f928501964b743628d870ce64cfc25d8c0f26b601c403987b92192233c21983b724394cfe44f933f0dde23229adc4bb00e235b48648776a68309b418e50cf8d924d027d0c015219d34fe5828fa11a7d433e7f48dc9002e433c8ff535984b608629aacaed15be2af42f78a92845f08bc10c534b82fa023a984cb01162a2c249848b0ea4530d5c91448e7a50a032c24c88e71102168c2d88c4d097613bc21b84e300e201cc27993550f464d0435786c726954d562d885a91112220444287b926821b1c36486c525c24b0c72982691caa4d141255337a66e4b4e1308397073e0ef4969534991ea4d5c33548e7a50a239c9909348a6a308ec1be534d92161c340e781f4a6934d243d1849926aa1abc9a5ce9725954d26990934909e64d329a4c8a3189a38ae21b86c70cd5239e94280cb09e64d2c9a48e2b2642239a95ec60d023a332a473c8e71ece4cf42ef4e2ba69213bc27184f30f7221fc44193211fee4d443c79357257a1b0c1cf83970182050471553518f724d449aa53578ade361a9a4c7b9189a12ec21b807126924d5c4068c4d09324d5435788d525954d5e43f8c4d09c61ee43c793550d921b141368d7ca6ab242c9985353823a18329a8c6c90d8a09b4970534f8d8a005a9a5d28509e6032c9a59321269b228c4738f670bbe1b74951534b8f72228c62684bb086e01c49a4c66b0ce63dac72180c71ada1dda9a3c40f07cd48d61cf8397246a0102999c66b267a19ca983d2a3070536d600a8db5073d4a1624c9307250a22042d185b1189a12ec277843709e61e6c4e89332a68b22241cf839707723bc2999c07126821abc999928ca6870e641cb804104ce430a9a0c6710306073c3845285a50a227c99289d0a67f227c7b38f9f267b076c951477791161ddc1cf52dd913e4b72942d307250a4cee3cd8499251a1abc963d2c724be38f499ccf6d11a94cde00a8db51aca0e7a999c8d526664a2a99ac5c70b1e2b9471e8aeca667208471e8b0aa66313cc2778706a50b4c1c0659321250a4b7633588e7086d4a169909284a57b19b438481cf25b94a1624c92bf09e613bc3cd87b50e1239ec95e8f5b250a497c3a0844321c1497e2218ac69eb7177c07890b11fea3d6c92f52bd8f36126495f8883097610dc038866d2192073c1cf839903ea09341dc92bd265f325c996c44315914cae2218acea6532b34221928ea64f089c55e53258d2e3132991c6c712024c8438348e78cd63d6c47353079146032c36390809d2b319c98340ff90223a52065c0ff263a032a989c6c50aed032e98987ab01964c862a2868d09750bbe189830d05dd4c7e939927125f64bdc6458b0ea5fb2c0438b92fca62703fc989931d891616bc6ba4d3f960a2c4c69f8b18a637222c1ad835919954c4e065868d26254c5e38b8ae4a62b1b5c94c5293869a4a4a989c0cb01fe151433b8499189a1d243a987950f5e1e9c98986930d224c5444485b1262e41bc93453158d2219dc98a9317887a02a498b9319a61a2c5298bd30125ee2ac46318aeca62b229c1a6888aa627114c07f4a15942a27dc97b8a12a61b2a9c5848ecb161d4bbe0a6870ea5d31a4c03a4669a61a4ba445740ff81fe032c97787490f4e1b1c34886af087a19a432d865918c94c4656f858f15d94c3e1a78351199503fe97784ab01fd4c069808ae0a61b34bc899530197462b628d6c1b103660e0a07fd2ef096e03fa7ccc3b718390dce18d88ec81ff4bbc3a98749019613cc7cc84f709c613bc3ca87af0f4e03fc3488545235a06c403a890b0e1e074c8a5845d062e0c4c18682ef086a0dcc0748219012146b62a28693235a01d297acac115c23d2c557526d8c36185454351ad92161c3c0e981f508ba4a84189830d24d903fe34880fe8cbf0ee41be40ff9f324a64349865f114619dc24c84592602163444485b101fe03f41dc837d080222cc56f8aed25ea2c5232fd299114619dc24c84592602163444485b10cbe46b2981caa7124e2c3a950c3b9183946b68d68a0b18be00828d6c45908b610f4434857711ca1c3c0f291ad07064a82980d3012606222a985c1dd03b2023c1ab80cea6131c5469f530797a62b1a982c4f30c0d4bbe065868d25dd480618d9200a6070d541ab8092a583337c9605301a602361c00a92c1a58219d2980c09703b2361c33a52fd96022c5469f8b0ea5df032c34892eea5f7331c56b52ef8196313421b849925de4bf497d4c799cf64bcc63c52fd8d5e10f496352fb8932032c21b84e3189a13cc33b92fb0b5e181c977867725f24bf497952ff92161c3a97ec79b115e392421e88d70fb64a2a97dc7b125e649d297ccadf15da2c5497bc58f25eb18542e152f3a56222ba977c01d258216bc45186750db6487a960c1a703b2060a949d06f0705239e2d192930cdd0fce5808b17162a) (ReplayFast.packedGroup 6 0x1b1493f53b78122024c04792e0a0571d4c2d187a30f3610dc00180cb20551d4e2798752a4cf2c444088b188ea71e543a9477da4ce222444288a70ce215dc1f8877ca4cf222444288a70ef615d410c83f10ce1469e4448885114e4a448d38211233e4ad28d3c889110a229c99283ff0432198c3bd88f49baf4ecc4448885114e0fe41088663256a1c1c42f931296c32c1c4d1c419128d1dde444888513451d4e00188a7096a469c2d8888901963e6c3d384b511121d4c3a48003114e032c3bb8dd70d8a1b243318b61002d375e277800324ce1c1a3bbc889114e1b1c47a880d26ae19c40bc807505720fdc10c8401049a1ddc5858a15968e2c423bbc94717f22c1a332c003114e032c1a686650eee15142ec918d20de375c949477789e6032c0018665114e262450a85a30bbe03c407c834d114e12cc837807507ee0ae40208776942b168c2ef8a1501e203e41a688a709de12cc944906f00ea0fdc15c92ed138e42944e74a15942a03c407c85a3069a229c259906f00ea0fdc15c93a125bf1b1c9764a158b460d34453935e8ccb000c1a688a70196126433286770a8a13cc626906f0ea6138c3d583f719d60e0c1be91ad0302197441f80fd02820ae43078a148ccb13cc33249a3802e096c95a46658006032c33292df097613bc271807313461ec43db879f276d4a460bf86dd25214ede66488a71312239c9d993a1107a4c4c7d082bb26b70cec133831c9c571cbc4538097012a05fc42183ff041e1e3a4d1d2df13461e8c3cd8003114e2624065866519924ecc715879b0932242c99886c525920d34453872f002e0aec1ff8663111538ae453902b1c55330e94588d493474b7c25d80730006229c065866519920d3491893b319861ed49ad89a3110a1cc433582130d8a4d0c1cf93b587724ea29adc34d114e0914045820907ee0dd41cb49a38932000c0658665114e262496f84bb19861ed4277807109c64a249d988a7246233241a6935b134619ac36293771c7a282a9bbc01704ce4ad24d1ccc9069a49a47cd88a724620d349bb866313464d129bbd3b3114e19c438383f110be08649899376a6b739ec4fc8a6715fa2b5c5508b05138a2b9499a928b03ee23548ca86bd016a49447a78ca69987000c065866527664b7c25d807109c613bc664834d09321ee4661883d26264d6a9d9c17f0d9219b2661c8a7246226241a686c70cd619c4384817f11ea07d4661823125864b444204cc39cf64ac466180d10e7a4cd29d8cad90c2a2b9a99acb0115ae2b9430a9334a64b0fc415d92910a7e4c929d7cb19275b2c345898aab25ce3ac295ad2b5002d4d8e522936325c14c9636e8016a057332445386c7205619c447a914f02fe203400b8f3d1fd2249c01052898d8e4a2296fc003019619946648753069a229c25a906f19d605e49344665869a229c29c843720de1d4c1fb8ceb2526060441f82b925bd000e332889f273e4c9489b8002a7572b1c54c8fdd15594ea69b98120a7430244049808f1f4149768188ac68ccb000c3cf8664a14f3d2c55a4f7d84da0e5a332c0030f62000c27790a70c663fdc9cf93212742032c33280ef03521c4438488910d8a1b247d08f61012119969d0939f000613bc85386331fee4c8406584991eba3df4441866524ba4cc43848891027e0e629d2d2dd2105425e5559097157d429e001939f0f3e1ec427984bb00e210dc2778c4d2742032c24c8f7da74a429c44192bf072e0e6412690c90cda1abc9978f7ca14f429c1cc9373219219b433986c50b624d0a7aec5a326663d747b353a7812e4a8a92ecd870cca025c2b1925ca74b22441e09040a7472bf45518a2d156d30761a583bb183a222c1068a34a743032c4738002a73f1eac001539d87060df41e380fca14f22243398f6b1ad9239e45188ff214d000e001869111cd4e6e3039399897a329a473c0030cee239c967cb1517a62b32473c00311ce19dc24c84b7259e138c27993978d864a62967d2cf272b2f4c56092f715854e4e459840918c62ab29c8c40908322ab24fbc35113ed4de608990c2a59f2b7c97b8aeca55322bc3ea8db597a62b2a001cdb511ce4de444f8003119d48c62d486c30cd53836918888a8007100444f88ab0932191427984e309de12dc3ca87af096a1e9c6f292cf25664bd4706937d0006205c99692a880074df4731893515322b0c94b8aad0c2a4bdc2f78c0f0656172c74e8471216e07b400186889c1b398c97a8a7b141a2b445898b0d15562bbc7878abf1efe18542e38d7f0656110421f80d9043a11c47a781e51c1a17ca9bcc8e70f4e4de29c7c39702820e7a9c6c63521614e2e0cb8470a70f4e1c46c53899aca430c1ce538790424cb29c2c0d107054e0e64b8ac8a703361c99b866d26ff1abc46a53678b624d9a9becacb1e962ae29bdc0c700814de66da88e709e613bc3ca890b0e0e1abc74b9374a6ef099c6b2537383be4dca9bacad116324b9c45e537383ae19b2787cf0f15c14dc6364866d039e1c329b7c0f523b14db61d38abea6d70d2c1db837ca59f1b0c2d4866f259e183a9b4c8a30cde19cc36d8d86a6cf22241cf8d6526ca010a948c8a311ea4d5c33851bd90aa0b444264db591ce032c6da929123794d869b08aeb15ba185c5485361a4da2b4c30c8a84978b2f1455151bd8dba025404b88a323794a4636e88a3019642026dac8a311ce))) (q (q (ReplayFast.packedGroup 6 0x229c00184850f2a4c1425484990f363312054cc79052e03ec05480030b5e121c33a81a7003a060c0e784ef09e61e6c97f4c7981f61a4463c4ff595b24bdc5734c7981f619947fa87b10cee126463c4ff5893219947fa927301f619dc2a284bb0b5e0a5c94a88a3114e49c495f52739fea199407d8545097616bc00e84f309de10dc27182970cee032c24c86750d2649cc89b92870306073c387890125f24e54984528781f615147fa8665097616bc8578d48a4e703ec2a28ff50cca12ec2d7829709e6138c33b84990152181c9469271a34e4ca2054cff501f6151433280a909761a4c03a801d0cee032c24c91c320de0d341fb82dd24d1470e8e192f8a4d7106455d51c39c7a318c55a40a981f615147fa8665215e02a2332c66509564e7a8d3d39525f1465e45388890cc2413289bcdf70df64c52332c7ab0cc941a6837834d2739199607d869101f61e9c25586651fea19dc24c906920564be2834c749015140ae459841922651df6949834d05ba1df27fac68d01f51eb602280410c1d0a5e14b80cb11ce1eb2721ca9b15ae3f7455747ad81f61a443d68ff5052e1abc24c879f1c853fd63d882968cb30c54188878e852f03ec348865901f619dc24c86c3052e1eb4662d27325fa4bdc938429781f6151434980750dce1ba414b8dd709320cbc438880d0f5a1b1c35788d525191eb625582968cb312a414bc0fb0006151432d86590d5e1a3425d935f0f4e1e541ad83590d8e0a5a1f7c35905720ffa07dc0fb003a16bc243848b0f5a0fbc6628ff509de223a1f7c89f119e19cc7b5888b07de278a662c7ad0196239c66280fb0f5a1264255879f0d5e390e74b928c9c6b15d44214dd78d8a1b2400c4cc58f621eb607d87ad003a121c2d78ff5198935d644183b706fd33de4f19306996b497c71e932a90cf219c38447ad81f6121c2d7801d0f5a33dc44f86731ed632d267bc7ad01f6032c6ba8dd70956228c44186af090e007424c86c50d861b2400c92cb1c861e8c71a8cf69c87126445192cb11061ee407f93809c6b09b41cf93b5072d375e07d87ad1aea228c25586af09321e6c96392be9aeb1b1c07d84870b5e19cc3d6801d1c8606846ba890b09e613bc3884d7581f61eb4255933a99ef2ca49be4bfba70e23525aec10119b51eb698e80fa8efb41bc1fb425b8ace15d443840fb84b6000c453866501961df407d8b550cd64bb45ae87ad086e13cc2ef8d4925223a323d6c7491a9103ee07d8003114e44dc001877d114e096c767867307de05e4664840101f6199406587ad26be33dc1098bfb1c3a12ea5fdc4f30bbe4e3c74647ad9d9e332450587b10f5a4b123bec0fb04b6000c45380cb119e1df497691a706b2465a3bec8a709323b3c6648f6b0efa1b6c5fd835920d2005a5fdca0b0f6200843ea8e350f5b00843ea87930f5a271c75889be8efb229c7678f6b0f621df41ac92868efb3b3c6648bfb0e9235d214bcdd7138d03ee07d87b50efa0a5c8e1902b0cca1abc24c8f7924d54b2613d8b089ef339ec46a8cc31f5e1d041138f788efb000c3be83592056096c45380cb0cd619bc27984ef086e05fc0bc870903ea222c2ef929184264e3a07dc003114e096c0658665052e40ac3be80fb1d9e19cc7b587b906b24a4214dc25d072e0a6c10c52918d8a1b0c99b528787ee0aec9a740fb86b2229c335866f086e05e4279801b1116177c109938f01f5470e8e1902b09e613bc99151c38006096c9b4817f0efa0d64815829701961ee427984e3262a470c36d9336a387229c9a4477d852e096c00192ed0d5e3b3c66489c70efa09ec4e751a7914e19ac337853902f201d2815c003114e096c3a48d210f4e000c12d92ed1d9e332414b89c70d5e1df46ebc02119ea273a3bec25b25be000a3bbc17f07fd0a5e3cd87950006229c06587771ece06043be872f06b2229c7b38179096601d415c83f705d209ac14b477d89324b223bbc79504b6000c4538665093212ec21b80730f4633247b5866b04964b24362875386b21cbc95a833784d2005a14bc2b90431096e12d8003114e44dc2d1825b0f3e0cdc3a984bb00e619943db824b0f6201c4271843709de16c44448003114e032c9d0843b07f205fc14b433784b6032c47342979112221445383f90422198c93d92b484b7000c12d8e670efa1d4c3dc80030b46138c21b84ef0b621994065849925920cdc41e93b326261ddc00b8a21052e0a2c18e4337893222242d887530efa000c453825b25921ee446785a3086e22140659325066e086414d8d12866f09743dc425b8196000c3a9877d04b6168c25d80730cca1ed412584f300e2138c21b84ef1cf6375c19b4e2ba64e2aa26ebc43b1bad0cde3da85b10932272c4e29287137d096e3be85a30ea613dc27984e3086e13bc2d886650006032c3dc8337274220f49d993131f421ddc15d825b052e0c7219bc5a3097601cc03892911c56229c815877701321b6c38481f508760cdc10883bd053d40ae44488a7144210ec1fb4e2b8b6216344e591c31bc300bc5d2477d8b461d4c25d807309c610dc2778003114e19943cd87a3049638ac4678de1276616c444293b726c61b143be4de18b4612ec03986650f46092c3cd84370b62000c06591a7139627146f080209c571d4c2d184bb00e619943d1824b0f3613cc27184ef0006032c81585b1111222149db8e2b26c6) (ReplayFast.packedGroup 6 0x3f9422190a1044e13ca4eacba3087a329c25e8c97049a208446a86af1cf6275492f929906a60e5c31683c8a1b71a347c94f7991aa1da446b8e7f08ea264425149d5904227e45338aa1156a2b5c57291950b1e185446a834302561af464b8ca709823aaa19dc2271ac50a5e06b8e7b0c8a0a5c19d8a7716162c0c9958aa926723db455e8c97194e38ac1e584451f1a42842ae84f39cfe1d043ee896f130211d417d851116c90cee19d80d7052e10f47bc8821192e329c46a824d097a1abc4ea8883114e3a5433b84f293ab1abc4ea4cb598ce4bfc5b649d58b460f5c2c586310d1a3e4c4338863039e068400181f509fa052c2ee433b81ae3de4410893501ae3de414b89d50676229c92f90e11ac5275619e8353174a3a5465a85b915810cee06b8f79052e10f42c589d50676325c653824d097a0e5c1cf83c9028e436a4eac5a90c4a1b0c70b888b13aa181c1e48cdf0922047c26793429ef32adc6418afc8677035c24c8c7923863de443186770d5e4cc206bc7af01ae0cec58687a71626203c44f8b1925ce3f466668aaa991b2c248978acc967b04742658044967301cc8e6433b81ae1e9c3d7833a8ea346dc6e2936a8d3b0ec41d98a7e8677227c453864501fe0cec5948e9b126a4cac99d8a98867724d456542cb90422b2206bc7af05961e9c5898b0d101e2aac19580d71bf60b2c3d38b13161a203c555832b06762b4438e8b17148e29ec6469321080237942908e9d24a2346c91d85510afa110459c433b85961e9c5898dfb0675035e16587a716262aac1958b1707622c3438e880f148e283453d8c8d157e3a744278d1b168e14bc2a887d10fb20cec9908ad1080239dc19f8fd11f9211fc1b484410afa035c57042cb967a0d2c3d380ff26d232345fd8e9b0d5e4cb438e82cb0fa22fcc3a8869d08620e0c0d1866d1743141c3e242cba6d21e9c74d8bfb167a03fc6468d192642379434d85870a96141c16543d9926a2b02165d32d0e3a072c35786450f8a1f3c5d08ca7192e0b2c17e82010aba4d342f6887d07b2295c96f82b2967b1ebc59e532f926a2ab259ec7a726d203fc9be88d51fd63a6c49a81cb265e4cb41808a2315321c743b4832b1d3a1574427852f16794e0604b86c91b114da6646833b17e610b40bc87a701fe0d4c46283f893a31fd434889d0991b1ebc64687a7275d4d8e342868318ed18262d486c30c4a1822590c6391641323664687a726454d3e0878040a69b297c515893ca6930d2c3ae83810e521cac9d2532381fe24d25d0c5a926462e843bc4c8d8f5e323456787a715322b2456588170c8a235c46a933b9592205c52b938304a21c743ea8ca718be1f1473f83d508fa149c4c08510a6531c7c3b44b218b462c82993c61109d6182a5abd0b316ae2e22992c9a315594c8e2d48c64a63b103c19f83e0a523072c7554f9b8b461a349c64f918b521de46324d198e9e31e2646c7a706761d443a38d190f5e3234038853d0a92150c9d78f9b24d13236404906f252641c403782e10772323407e85a318c93a6e07f88d689031f2c3e384810e3a14445358e9a9a331e9c19d87af07963e4407f8d19101201c429e85490a86235435792698cda242c383863f269934661e58f9125220b841768d189f233e4458c522b82f210ea88ed26925a1377e36d911291bb20d447944c988562cfa19dc7af06761cac46e8729139e060444384c90d2226244678b5508561b14364931d1bbd23763d7833b0f4e1324001872b0e52221c07f86911312233c216842b00ea161c2a5911d0d5e199c46e843d1bbd44764428b5517b60fb4915433b8f5e1324001875d0f4e20f488e8a250d22233c216842b067601d41218587040e152c28992bf237311448dc53218d22233a6efc3ff1bbe48d298ec44f23fd4afe1ac83ff063a05fc00b4c8d86b6323288ec98904822cfa264c7a709922c6488e87290e56273c586871d25ce2c4c62f8e470cee141c664511d87964afc55f80030eba08fc7c8caab161a2c4c407871d25ce283453d8c5f128e391c3e38f910ed60674293911ca57f268c58944c98f4e4afc2648f9b069a03fc46b843d25da48aa264c7a709923e6e3578e9689934afc001875d0f4e03fc4628239069a13242d785b11f35132611c834d25da132412092870cde19ac0bc817f00ea145404882bd07ee0dd49c452bf8f5e4afa989c5af261319bc33581790a2a01d2982cd1b16214bfe33b85070cd54afe3d380ff25224afc443922b26fe4bb297ecb0f128e2c52976c18116aa4134943522b8e561ca444380a9815248aa974c17901954b1e15583f6a57f1e9c95f9291a5224c6295fd2bf0f4e4b1c1218359144a0fdc1ff81a501954b7e4b78e7ea58f2894174931925223462264c4c901254afe001875ca52b1c3427c870aa52310f414b4f3b802a3cea943c68f25d143b68768242a4e71a342ed4779a3fa1de2938d04d231949a628b8092a34f145c00c4cc5a35a49a23bcc0a90c210a5e73182968ccb33ac1fe8313057913ce1cb839f079205240a18866852f235c7d78ba314d628dc4fe8f53161503ee054888a81970ba421d40a98e521cac020400398f21e7c07d8691019631e414b80a9114623d49ab88390ef242048a780fb0cee1994279800322ce12a424c91a725f913ce99084878b5e00640bf8674815303ec3488c79052e03ec33b80a91102)) (q (ReplayFast.packedGroup 6 0x1826018890b01ae0fcc7f1860915fe2c0c563881717a649a433b927315c9182601888670e2a3f8c48580d707e61ee430482970b1e0edc43e833d19264a549768dc506fa086c958873ea5db4c3c4338c9325da4c2403a530f835206ac1bf530980de08ec0fa8c45012e073c00e85190cd94bb631f804b03e607c438380750b0208ec1be82e5053e09846b24c938cee4a1c85d823b19251826018890b0c1249ce31292538b521c1c27386068c1300c406b87b91fc60edc2d486251b9619dc94392530476048c3044dcb9b964c3a304cc6106fa182467384bd187a2c42929c6771c2e2a0c5e98a929fc700c448580d707e61ee47f18aff1606205c934925315c949a656b858f0c2a04ac58d88d511ae111493952538b5218947bc8d8520de4daa7f1c71501ae00c41f987b91216219c7f1829724a64bb483784270b0e49a428392b101fe1f12976c8a716aa0d349588e9b0e7e10f410d8ceb02f249e2929c34d0cee1a3c94390bb20de08ec9c24fe3869a229c2d486251ef2361474d906f20e24a4c21e83c325da33ac0bc80fc9ef3229c11d8231250e4c245aa93a09b0b1a3c2c3870690cf2b6c8188ade852f2ba48188aec80631ed414b80d700622aac4338b049a03361446448679ef22afc4838a2d1fc62b42018c7b501ae0a5c4338b05161a1c546808b1921be1b0c5778aab0d5e2c5c57092531e1e336c2f984c1160a1c546618a47141a29ec72480ab10fa02ec0184c79a2da31e2946cc7719433af46508b4490cf0a5c06b8b05251a4f3c5688401162e219c55f8ed50f6a2aaa433cf7910cd4f3e7338866a51b219c4838cb690cf0a5c58c80d7160a219c71b8ad090cf035c14b93cf16323924458819d08362ccc55f8b0d10ce4f3c58c83cb141a29ec3228ae10d0631dc4b689a10f6a2c1438a8aab24a22c643418e49160a1c54946849f0b722e9439f81fd05661f1c3e688230a214f3e58c8e49115d3f8e3488fe286270c4c1fc4cc18cd6330433853cd913e1a5c61288c9169e36140d28f67218d4f2e15587ce9d8b3b1443e53c9803603f214bc7b5052d4f1e66f835b11154f162d185daa787100c1d38468a783065c53653bf8fe21cfc9dec2d3116129d61aa8a74a77733c455653b98832318c2238f3f010e065c91053b5884a08ec1a6837ca73f1fc47dd52c9860215740e5893ca51f024c28c4c8d836201d214bc297191a399c14b92c9154e2c244108935159a035c5808b150d5e0f2c453928f273e2baa9d1c0dd026d4a3e5848b0110422c547a6871514e628fc35d86bd251e1114596896f27463ed415953a38fb61f1a9cfcb09104216a465a539586862d0a9c3c35b25d94e0e7a99369888a3d6a9a6c82b09861da299dc451089e3cea99cc0a1014611ba79ec0151e794cd62a88768a643379446752ffa1aa3d6a7facad909421a0c7fa52fb84a220b42eb52f995be128497c92df8a6a1cf2963c68f0a95295620e8a55116543563f790d521214afe01e803b0edd18061928600a4e72b5c5198a6713f21854870868325f6473629988ae80cb108403250df8b4618c49394d018932340463c4b4b85ba2d2a7adc0ab21bd219e2d186310d1a3d6c43351c3914e4afa870c6bd0c2a2cb45a48ed78d0a424c4594cc389421fbc39e43cd8c3604da14bc29701ae0f345518afd198643845858ed711b143864fe8a3714d6358c71e8c6719220894298819d18ee235446c84471e71330e57e8e7b0c8a330c5858f79913e1a444838de69daf227c21e932d069610a473889db030205e45a78989167e1a5c16e8cc499871f6c4fe8a6b1ac638f46338c9105a6087c298819d125e01844ba89a909e62db43e6882908120aca279c55920050f3614b80d71cf6208427983cd11aa293c50d847f9042175c6538ba30aba11140e58087031e25a41ee825508fe080c43e497f814e22244418cb4879b39ec1d8882106ba19142eb88d5194e0f344bf89351cce295a4bfcba30396157412782510076208473f818f12de0f7449a847f12fe21f21e6cba3194e20842eb824f04a223541ae8f791986168c3578645079a29dc49a8cb5114e295a1e6c1cb0aba00ec73f818f12de0f7423f887d079a25fe4bf805f05663b5a23fc55d0bda11fc2624f799746072c2ae8c31049e09444108c9b087a00ec1ae86451ef22cb405080a314ee11c41a589350fb6100452b87c7114e4b1a7bcc03b1e2621f44bf83cd87960f34648932a92ff26044b7897e9987208456f8a5b1c7a319c2988f7889e7208414b80d71cf619145338aa109e6330c65392511746157421e8e7f24be260473882ab0f9e3b7423e851089e7035c5508821052e191427985a311aa1abc2c586310d1a1c247adcf5b0bb513ce56b8a3314ce27e44108e7b11aa329c9288fb51746157473f81cb13223c4c0c7887d07ba13cc7a7893c89e72b5c5818009016a13142f390bb266a1a0c252429781ae0a5c27993a31cce2b225edc90711a127560e781a103e9218e2c586250e0d13ce410829701ae235435784f30b461a5c6cf8bdb10c6000c2ed90c70c723d7a279cc9717460c0441088d5194e157401d8e631cf619144ea8c3109e6294c54b8aaf1cfe3ed42218c9b12de2604789887d12ff25fc00485110f8a1f3c3ef82fa89e70c040e5855d00763e342798a4f153624cc0438c9b18ee25a4070802d04a913ce7c683010aba) (ReplayFast.packedGroup 6 0x177215fc2bf12c113ae45184eb11e10afe5818715101a175c58886450a9a4ac493a82f514ba1f1412a82bf20052586478831b183113ae18d88a30b5225849938b6b22d2430a14dcb5316162c0c38a803109d62b7c304829b0f724b24576858f16161c5456788a3202a23944208e7723ca2af280ac8f5245e4052964cb0b114616a43129315097a1da440688f512c240525a9c031053618243dc92b11cf64bb445192c92552141c33b92310cd619b444485af16a640a44208095266d2d4e9178b5311e94bb65838afd15924b463f288bca51b4e24089834b052949e608f90c2a0f7074c0ee815c96a711642bbd15f0aee22f24b5c8af116610248654577802a005c83d89c489d71824401800321bd0a6e30487b904e219142a68e7b256249e494484eb101a0a6c5888b0b160649d45a38b7305ea4be479490030402095415fc96b13510a6e30487b9006213ac2b788e50132025c451928d25fe4b446608885111201bc15f829a89d700c43048581256239ec5a9928d25da160404b88a30aee14fc66084eb03421c225a9cb1116162c0c4078f291a36141c5a952ffa56239ec946866b25db141c96488b108122b22964c7c5101e4a6645e8acaa51b19dc74a52898b52133c705527da4fa2c4293cc6091006000c01888a3012e17762d1868d07ae18c495185dca4e701c42a48cc0a4e32b7c5768ce5157918263d38608a4d314ec33a5253910a1d2c983866ea0e7240483951c7906e23ba8dac8a308b611646ef8f3aa1b70d149464e3d86a638f2863c3ab1479420656f861515d931e629882d3033a3cfc2dc8c78a0e71b1c86d4e3d88a6471c8ba4d85802e00644e2460980621b1c01888a30c12114c840485998ce38f464887db1ac600ac2988401033a0b4c1fb8c77055626843e390730f99197632e92708c1300c43048d850d8e1a446a7885919653616304803111461b1c86386771d2a377c6c250c78b161b1c94a92890c7e228c6ef906b00e206846c44f5b906e391e22c88ee9b0b23b484088371833116c7f449a5917a2b1a4b0c6d703ba4c9a304c901006111fe5e989b48223044402042f59036175c17a884e81af03642de403181ae11fc5828b0d0e2a00c458986090f7209c43e9880f218e269455f873f1916175c42682210a5625824d2cb13160a269486f8499191526965868b050e2a19146c28ad1134a16a436186251eb6372c60c49a595c22c1458987d3161a1c5458b8a47141a2bbc78792cb0c2a128424f890f10fa391c0fe8347123626942884f5b878618fc348889f24623d6c29e8de49b0b36e45828b130fa6227c214834d0e7e086c6c250e18436243a863c80f0fa61c5400190df15c2431c55f873f1916175c4268221094225864278d1b06462582863c80f0d22227c870932094d71a5c2d1889f119a23242148de50a8e14f499990c688ff035c01887b908fe2bf457f88171466299c13886451cf623546538b47174615740e5844514d617b449e50e18b0e152c2838f2892c315442be89ab12c20952856caad075a2a0a23fc03101ae1ee41388e7b08fe03fc32287d31916213446a852b0aa615f43e289ab1342400a84dc25d053d3fd61d38ab69fc71c5469f4f5b8b5248c4361853d1b964d444034e0984364daa6c2d279003606048254d3f84361cfa695c63f078603cc0f98e08987b08ec9b5447f81fe29bc51d8b0708fe235260ccd2b076e4a6466f84910e6208346224b558c2a2bba304c0310c122c4c06b8b0516321f945868715141a29ec3228d3f182230f41ae860916aa2c6406b8b05161a00c45898c110e2a1f945068a7b0f7209c44858c1915c23c3c6618c79916202ac43e841b125607f44ae822a96ab035c3048b05161a1c5458c80311626304469f87e5141a29ec3228b55187b2afc11488b1115e10841af8531215a3cfa5aac0d700621b0c3048b0516322c4c3f287b9121622f460c8ad11ae62d52590c5a3271a03dc5908c79231926e603089b90d1130c62d785b1236929ae46b887d0602080c84d46098062242c06b83f30f72182453586af183230f46188cf515fd30c62da82710c8a30c467a8b10986340c45378a0114762ae41d388d5105620b486a8f53134e4ee260cc6310d1a168c7cd8ff70bb603e4277904094d71a3499890de8c1300c406b83f30c121abc3618c19160e2bf45858ff514d5306660c8aff16062b9440b926898331c544338297257e4d34618871511aa236440b882d14de2c449df92fe8c1300c406b8609183230f65838afd16162cd455b4c198c1200c448580d707e6306457f8b03156a205c9348ae518c6189433b925298331824018890b01ae0fcc4338c19252a07946c282970e2a4d3495f8c310b1e21f47ad8b1114ee2af440b8c3d20720d0c46b88d5098224442228e7e9eb71c5495f8c31206243544eb93bf14de2ae47ad83a72415361606b80311832242c9394c198e2a0fcc33b92870586306414b858f25ee00ac250849f21764afc38a8d8510fa29dc55e834127293de61d38a809833179c38a8645257e36145888a77102e30f460c88d7259223526c2d031192722cc20c8ab88c1300c448580d707e618245838afd16162b6469386770d0649cc535c7e515b227f451b8a6b15ce163c30a812b134e22c4823884d10ae207c22f90e111b12d564538b55069a16a43128f790cde36140bc906f24f1)))) (q (q (q (ReplayFast.packedGroup 6 0xd745a6465d914a38f232dc65b0cb944de4519136a6ef22744654487914e121a3bec0730ef93d762ec8f5ca6cf16bc9b3534786aa4dda95ac3592569494638e9250a2cf1b5c8b3516388a6458a05fc595017d36de44f8db69b9722246e54ddf9146377a88ec8a322391de64428778a5e30cfc9a352c9a5e227aa8d1c6d3234532ee3978cbaa28316848a04c738e4e31ca912c6cd244945ce2a49172a2ab1cac8aa4e2f914238ba6c1c26d1b05493e39592c88e971b1c3a549d18d2e4f1234dc89f0d35149644f89d089e7149427951d78d9a493a8a9c34f23ad26264508988a00714948014e998e4e3a62778c34d22a5180e3018ef080c70bb403153d3969231dc59693d316894f5e05080a308e14f5653a825d08b2479a9e9c81b04a61daa9e8c81916594f3e3fa88c8a64f230c7008de4a4e714f44034b3d8c56182c59e86068ce34c9c4829327113e1a449398cb711920bb46d1867108654ee629e8756a72b08fc9b5506d847241b29c4c5450ead4c9e07d9333264e2b7c56780fb157a0cfc20189c11ffe2a4a993c0fb264e4cce1dd8caea64f4ccc9938aad0832251c5655327a64e4ccc9c449c18c8227029c4d32326e94be622192f8a70b242484a537185c621d29a4c45b22bd4c9e47f9326a66f2b0456b92d115b54cce484932781f64252433c86715ad4be61d28f529da70d2c2d885af1da64be462240fd8186068c07e45418a92150443a53158fa62ad27fdcccd152d19c60d281ab1b1219c42b1870c8e8f047484140fba62a03ec3a3889f120a1a4465b92951ff62322939c89f120a1a4465b88c91bca14f42a1937124e54c5607d8bff0e8d4c1e3e98ccc973f2e7c466474781f61eac07d87b70e8e2c2c9838b0715fa1f9498a88a301f62a8c47f88ed101a333298ac0fb0f6e1d1c9838b07161a2c2c07f87d526133334551474781f61eac3a3529f8faa4c2284bd0c3002a4a7a3a3d097114603ec3a3930711ce23fc21e88ed0f6e4c545818aa9157a4c669588cdca62b203498a8aff154238c46665315a62a4b4454c8e9115594c5656590a7954a28b455c509781f61edc983874725be3dd492e90a7212e2c1296fd37d1625429e81890a6a5832c4440b8b18a18b2bfc40b8b049e2b49c45494e2d8e5638b2710c8031a4b000c2d1868d0c66176a3a3c0fb0f561d1a5c0c01725a925fe1a78d248e8f25fc581930716222e043a38b19102e16a407d862b0c0e12f461d497f97021d1c983925d12fe2bfc58288170e8e24d4582474781f61edc45185a901f618ac99386071b96182426784cb218a22446e387471c41371e96e8a3498630b8c1728382970303ec5c08c3117fb23fc5fe4c31a60e2c4407d8b190f6e2aa4958806697034c1c4018003170249744bf8b0525be24d25c0c0fb1146239c47f88ed16a240a45b585690ade2e041e28b83069630c444592c10cd52e065c0863d1e2925fe07d87b701f64c1c4bf8dc6a613333454d525da4ba2b426c2c0151b09497692e8aca92ff0eec4bf53078f6203ea97fc641199d4be6103804292ff20844bf52ed9f5e2afa96fd28b1609459630a8ada9b3f168c34b8d9e8d371ffc34d88c881f74b7c3d780fa8c1319ac8b2867481f703ec30493190062182480a52df8c1203ec5668b0f0062405496f40d781c2035a96fcb010fa622f458a40fb8c1200c480a80faa593200411b875ca51309043ae5253960e4a7472d8ab8a2d32fcc467875d05d210ca86dc23f1f31405645188fb0d221d2c5a890db0b6232dc47889e3202a40a286dc69111f6367a80ac56f0cd93bb6573880f15d137b62178c3c9adb130c68d4d19834a01d2530cf4918f6457a3a5c69111f63bb46cf46698a624b7a2bbcab50e2a2ada14dc49f21b503ee304857701f62c445048a4314ee2c2c5678aa9101e1c741d8832b1d3a213c68d92510a5e1f642a8857d135626b44998b490882065207dc29b0c1200c407d86690e9616c42d485af11122d44954867714c240a49a1936717cf0ee40904a618b6222242b792cd0cda08e467b474b96a2228c1a58c650e524aa453086770ade494c3a3cdc50a3119a607d829b0c1215dc68c8031202a398c334888516ae452445e466996a2228c33488bd0cee1f44335866f0ade40a47e2874711161d741aa8d6d00de090a3a3c8870e521cac91a40fb853618242bb803101f622142d785b117ce405468c8b63004222f411c8dec81f700c414d86090aee3f245f380fb114623d421e90151a3248bc1a58c650e261d1c3a5934907420ee495493610cee2774337925302c233dc20083e307ca02bc45883450f7a1f541578a6f160e2ba4547876908d607a47a740fb9146189494493271b960f6c07d4be79a3240545f388850812398c5ab916897cf405445188f5087a10245f39169928e2ae280acac915963c067658a9897cf0cfc3348f0117cd39162b9856f092e024a660c7d5057d2d4e06890ba8a77228c2b9916887b7031c1ed86750a7619ba530c885110e1d2c33a866b254619dc4598401070619a22eec677255115de3d7829a89d7133c98a42bf8e3a391214dc6090062228c3dc8271053617742bb8b0b16061c5453084eb25f20afa2bbc0310c120a6c5a98cc1114623c418d921f08b615da660c8a3012e15bc95888af0cee4a5429f8c19834233025a9c03111460a6c47645dd8d1a0f5c9989295039e) (ReplayFast.packedGroup 6 0x133c265883d278e01141ac888b042e084c92c90c3089e0d6445391c307ee0ffc172922a973f229c2d486c319fe2cf2054c88d0152403c5cf4ceba8522a4a5f6c8a717d902a631e8c230151337e583810f8e3a1f1a054d43d015218f45ff83bb28461d0c087843d19bd223e58c8b0316224f14554410f8c7a0eec44c874317fe0d341cb839919d641bc212868f0b0e022c6308381021e04fc44786c52686129c28a8803258d02a6054843d0c7a300c6c78e9b282d363e6c790370c7a300c02680a9089e114421e87ab1bae3a6c9d652c38032005c00a89a30041375e5858b191fd216049cc85029b1f18f460180a9087a33bc97f890519bf4ac474d869b961a2c4c7588aaa815302a4453863d18061a6c04a8dd7206e505c07f8d8f19be04826c7d2b1012a026431e8c0306a6229c9b3839f1a9209346c75037914e18f44828691119a10b48d285872081375e1a988a725fe0f0448283971ec209349618d4925624ebc07f8d8f9b1e4c24583469b8c7a300c1a988a70d36375ca118fa10d8a160496d8121206e0e7c0bc89d504de084421d87090426465c6a44dd7914e132436286c91bae50c400b87311a911a6e31e8c0306a6229c97f83c1120a0e5c137821108024ac4a0288b1283102a631e87ab19de50f402688930152026404a90530de650ba054ccef0d36229ca1180a9270e1b1400a40a98d36508c453863d0152048481b936713aa1984331943f8b021c22a11c6c9284550f631e8c02a8771ca4395809096c32d8455b54098e521cac049539da7fe50225f6c35b17d91a6e348869a99d70d344538ceb07ee05e40c08b4b273950e609983fea86f0b9443a5435866a0b6c17283f6a8670bac12452e9812a026445383151f8a0ffc1fb92e905454c4e4f582bb056e4c4c04854318c064d9aa17c8a725b602a40909366a85b2b1c5648ad1159640c4567469b914e241434d88cca85750943ab853d00e90a5e14b8ae6a8532a345479031151502a667f83531a921ca40545427a22a11aaa12c75b05d61d5aa11c17f114e0d4c22883ff209a4b6c1fc92872626023c1079381024e01c421d44c9914e24143488cb7099210b48d2854316be1c3438393b30c8207d2a02d2b1280a2bfa881cab7157e2af48818ab4a84327e45198a67122515262a48808a803011402086108497092c72a4d21866209841534cff8e563482189c31307f91d1e43a886b061e0cd2317c5a9114e0d34445862f07761d1c67f820d280e1ca460e8b4b01fa50022dbc5b706d1507e4ac822ca837506c5c9541d8c56300aa0dcc350259479e6b291e6a0fb19d483e866ea8332af45888fdd1551390e7218adaa82f2c345828b131d662aaaa0ac50109163f7a81fc353089e40faa09c8cf0a964692a08d3151571503e1df8e24a81b0ba4125540b889e11446b2839aa8130bb421d4c29822e30a2317c3530c5e045c1e08ea30daa46e484154078082010c1cd53f1914e4fc2a02cafd1d622a82a01c45314e950061bd83fc90cf219c56c53ff80e24ffa834c7590eb6151c83493ff80de20229fec06f0482281a9fdc7f71b814fe61a6906f20e20dfc12080f300e94fde3ae80030eb14fd66ef8fe89b2f35948618d96a7e7413415e532989824ca29f8c6dd08ae23c234dc69b2349337e66f8f76a7df0c8c42744c9914e232426488caa7db1304251503786a60e6481b839ea7bf035c1b34f95878234363218f94852f0a5c572486790ce2b825cfcb9f155a492c33886c70d8a34345648acf24ba1ec4484863d0b16226c82e9052a4970eec769c63d0e852e7e5cf8bff2495343644f89050d2223346f28b5f0ce21b241dd92ff1da63432925c6710d5e492c67893dea7c7102496253df8ce21b1c31e8bd9275d492e48487b114e12e7e33886c7157e110c35792ed11bd27de11f87af0eb641b482484ab13ed2cfe45188f924962cfc5cf8cb2a43b0ef490e500fa7be4f8c8074bf78c7a2fda9f1c6c70d5e1c749f1500fa7be1b1c357900f27c72b246788b0ca01f4f7c36386c50d921abc9f1915f15a20d749f6889f0d22241446488cd05da10cc0d5890515a2403c9f753eda7da4fbe67a8acaa7db2b3c5b48c2ca7cf110c40b88dea01f18f480753e3a7be1b1c35793e727c633c457753eb9ffe2a52616c9090f62162c61653e9861e21d29f3ccf115c1471e22c91c69a1b19cc68689e2a7cb005400c93e4a38f23f48e353e5802e284a5a1c677250e171477c82c316854f8e19f9194a7bf19c4584871d27bd384e31f858b1c254f8663b892b168a257406c836906da0e8c11651b5914646d447853df8ce22b74566833f232a2baa9eec44119d14f6e07085c4a7b31fa41148b8490cb185443250619f8241828f4c11f23d14f163e98066a33347948cc41878036061a931d0c324c5369e4828da69da716a4769474780361d1a8bcc45922f10b7e0f082dea2d71e9c8b54da98f2a36a2989c8a726254b6e4539386a3b720ec8ed51679146459a05fc343017d455e1ab9156a51b241c9258c4f1bcd30562b08c149b7f3cc46df486580562192823c0a5208d433e9d990ce9eab028c7aa519987864a320c3d199030d498e6b292629b4f18cc6d3474786ae1d1a662c34b198919961a68664a5a7025496952058b424b6a7d0c0191f4145e641d920485bf025416f504b80e645e271ec34d209536a631c8da8969b)) (q (ReplayFast.packedGroup 6 0x4f927d5c87d068e0d147d58347068a244400689631352321c15783d3247609524c2c23f07860df24afc98512bd3ec61948fb098033fac600884f109a42dc2ad548388ae23d2a40c0151aca2f9a96ac45b10d2487c96a547f8fa62054666512186964482a3ec9e704ca50549098b74a82b099491e512182265052084c03d0072448451540bd821202f214dd0b518024ce438b890f1916326c8ca90f9053551ee1a28ca0a8f3099490c54778932303aa3ac03d007247245155473a3de457c6c28f490b1e39aaa38c2b30f9951be0689104a8db1cbc12f8db0a8d720e46cb51478e4e451a304c099114618248c58090996b228c65a8afea4a7281c11e807487b7025404c80031146494c4e5845906963f141ed546986960f6e5f3839f0b620f6a5f3c34b072e2f9c1cf5467914611648a75465a672156c5a4840508d1518e2028b48891b16bc24690dca8c33d245de8f3ca8bf206c2eb4d8180723602a2ec8bd1581514e3c89452a8b72b5c6488adea8b3100c1b8545788063b52a2ac3c11ac1514e39390e6a5030cf41cf50738f464a027fcc8cd1ff22322001d07300055146151824d0ed5513e09d8a4aa89b09741cf519184ca4642a20d4410ce9512e15e8e3aa893012c151518b88b2099c1aa839ea2ef0ef40258d209eef294c7f28a4e9b3f2e3458143d780c645da19ccb0318762c2a160c8a31eed060e3d7918a8007168c451868d0d8e18c41eb8fc91b3e19ac40190df09664d5c6c38003012e02642c0856b0e12140c0d081f500ea3e6c025833923960b040c154478b0215ac384814b09f9511611e82a0a8871e543939424a88315ac246907ca8632d440ec88f4a62701c428a808f0305409e11c9026a1fb228c98990fca85f228c22b817f209938fe3938cbc96f338fc5bc9002a8531c5c58154238e26222aa0ccab9282f251c55e541587720e62a06c33304760aa2a00c72b046e1d629f9c33305520bac4375197878641227fccdb91ff138be71788cc8daf1b5c451809909b647f48cb53c796062af48508aa8a7731c9c3388d870eae4ffca1553b78e5a1cbc04753af9cc60da29d6cb11199a2aa23a7c74f00050b0600d84350581269695893ad16da26929d6cb111e522c0a6cfc8fb1b3d4aee74a92bb16054e163e9884c88ab1cb422a52e996021f6c58a52e188320da296cc83923954a3e26684fa8c13182428c907d00e24322940c2630f190b761a69293084a0b741fe526988b239728d3c35525010b0616092d8a32f43748d39069251d4566099839e9397116447a49c9937e27144e489cb136a0ebc51e4f879f0e023a4e3c7130e3a3ddc4e34b5b86aa2d6a80ccd5920313a3631b8bd89b6f36dc4e84a6b8b461a5c53588cd1b6e3a342f14e8b8c6e2f0a36dc8a30db62fa270ecacb1532249c5674d9d8ce212346eb46e58fa21d5c9584043808a010c04888430f19135e2668e2688ab20e426b8786853309a447388a701521b1c47f8be908a909a645380a9053209a4396872f0dca05fc0f089ea999309b43c64c518e4e2214269862b282a183444c814700991b96054879f0dc92fb65af8cc88dcb02a414c82690dda1b9436287270e5e1cb444388a70c7a224c44c890517da1dfc022918f030233241898ecf0a32141482e8e1c97db140c27d803f086e33224f5c095011e0d6c50c479998a2005a134c299015209a43cc84c913d63144745801693d7229c054829904d20b7c3cc84c9258e27ac8e18015112a2fb24f5c7990992006441989cf12121bb443944c98ae215d43c342698532229c05484c913d60d6494086631b3a02540f088430f3e09a278ccae9253a17ca6cec01705760ffc3cf92c693d702a43cf89ea94334fcc1ff49eb8152132414c86c9258e375c970889517da3c624e7c30f06161e22376c6ed0de6224a44ac311062a1e22372c6e50dd2224a264c0a9053215d46ce429981522e7c05482990e4e1324397872d110a229c44a8a190042282c4e789c5102232d244ac0a905321cbc3968885114e024c0c0938713d619d42b7856b0f3e1e341c588950df62262867d197250d0a66054879f05313f46a0c8b0285333f44054829904d636c27e8c8a724d20a626c7cfd116250a660548299173f1e649c2429981521e7c9d68359114e02a414c8b9f0ea602540bf884307fa083c3c44b9f86b2081c104878924560fda14cc0a9275a3c1c31e8899003613244538d8f053241bc213837520ba1a3c2c38753219e361c282429980360a64a068b9f0ea50a661ac825f22b2210c1878e5524560a649744d8f8c7a007c00d84c90152363c9ce87590eae08dc06584df250e06ac38453ad81521e7c05492db1e0e286478c53999dd62c129b3c4df0e1128664538181143227aa9a1c78510dd38760388e1ca6130ae41fe5269a59a352250cd26914314b6e2d785b123854b1e6eb8c3516d61e22915c31b108548264088f28a387010c022878aa0d315bc2b58cbaa06f006400b9400a01f026404b85af234e19aa783c78b0f0e0c644214777a4122912134c8a70f1209a41078777231d375e3c58fc50f0d363e3c9872720d208e49db4b9f9e0e025442146718ade15ac3c345398cda362429c93b8815302a4363867108a6239a317c3c71705115622b84551b2d02a605486c30ce2189c6828b9f17b218ba5cfc0a90d8619c426488a70b52189c30590f3173e) (ReplayFast.packedGroup 6 0x2a92160c40900064a745008a3b14de2b6c36388a325aa23d44208727124e2a9459f8ab918ea520416085af2242023c6dd82392752361c3ae4b3f867e39dc1b480d91aad249ea3e91f5151e3cbc55c43db817e0a6c2408b3f0a9a1f5448086451162102420c83db13d2295c95489270cee2b1c5a18cb515912d0e04b88a30e4e31941a582c1259a08e48348cf6967f1f5400188530c2a5172429c7d5116233cc20e8409158227a45118a5722be4a5c0db853918ee214c42cc81307aa369442648538faa156c4998815208e214a29cc7eb20fd120663c85390a9a240414d848110b2153448080030c2a3302240c29b18f214e42a68901090221664f88eed15d21f54a35448198f224042408b070e3a280451d8a6f00060a6c29c854d1982163c04b80bf0d8e228c4698645232a0cf40558b43259244740fb8b3f0d06114c8e58859101a33643f1892b18ee264c4dd8cdf0982316a66fcf190bee07243604cd99162337c20082ab1c752d0e33b868f16864a1a59fc8ab167e4bca662d409232d120614d87d50006240429c854d18f2330436388a30c8a33cc4588401083a10646208c5f0cee1a0c8078ef1198a203447283f705561202662c6c7239533064f68ad915b61f5465ac80f28d531e629c86c725b12d0e45585c501a2317c45788b32562106455c824125252cfe63185c511662ae4068840102d9249e4d18c5f128e1f5438b890f1c6631e43a7d0471a691d2e0f6846e8a73240405f86c7114614e442094831b2d14e605f829b1b2e228c45586c708ae4e1c9db817f120217ac6a48401219e14e429dd2b1116114960bf86c71146251c62f84010cee521c444866e853702fc36388a3053614942d48df711da4d8c81b84530a75149605f829b0a4a1d2c36e93f50e9d1d2e36388a30db625844764525817e1b1c451874b0d2223c45a18b6b0a4a29f4918856f218514965a180bf0d8e000c4938cb5202a427c2928b3f28e64f9265acb43017e365c4f1c6c7114623c4348874b0ade14fc1f68cb6924f2d0c34880bf0d8e228c36d8927002a32dc4f1866d16be36225a1c6c7114623c434881d9255e2d7c9c049278e9602fc9f8429b817e240447d8b1105362c2c40789270e9d1f2645186c708a6472c2b78573226e48c23a7cb111616203c38e8a43141229dc0018adf0c8a2bb42c78769098613043b5874f1f562b3a3a7cb111616203c38e80030ed609345768adf21021da4260858f1486282453b86c71146114c8e583531a264e1c4208b51073e15a45f38121157a0ef431f814315524eb43848fb50fae2d0a14dc0bf0d8e1f2414d85a916610a6e47d8acf12022c44451829b101a239441c8fe90e9e0cfc55e91f5155233343e892b10e4e31942d785b1011e08e49fb474f80062b7c576858f16221d3c737879519822aa41d887271486282453b800315be228c8ca87230e4a33347d987d10fae32d455e8c6525b608e43ac4cc1a8fa47d45499459157932d62018ee327c10a6e45186c700062b7c5769081159e2c44521922f11ea3fa421e8cb516060a6c1d89479155132d645186c711ea10f49178acf00061c9ca0a8aa91efe48ec55e8401069631942d892cd20d208e46628cf68f9302fc47d89010d8e228c22991cb06a64e1c40688391fd205fca1793b707fe4a1c15585390cda4ac4a1485070f9102fe45186c7017e272e22c88f086e70dcc6fb448d907623b205fc90111f602fc58a8b0f0faa12344d2c8bd1599123647d80bf162a24042468b0e8c1316a436388a30cde510437d8606891b519c4a3834d24d502fe05f85a9000623ec48080950d8e228c70b84591396453c406831922ae336430490dd091a141c49389a515b62b2c5478cb508123e4455c8b61867e0dc24d2c9270d8e228c4d28f9119822d8266cc459017e228c36389cb0632455c18a880d229e385c2d4800311f624041a98e3b1a2610041d089271b1a2b6c5378a01151e43f465a87db0fc21f8ca1d80ab18ca24ac55c83c912ba33626c6c8fb017e1b1c4518459229e272c406835328ce249a66cc37101be4462493c5a90d8e2c2c38e8769097a382a1edc409155902fe47d89011b1a02fc493800319b2423436383db159542363ea88bd2649336656f8aed159e2c2c95b8abc924f228c36389cb0632116404a809928d102fe45186c713960c6418a880d08b2363447d8901012a0d4c9c38e3b073e0ffc5f38401020205840bc92d308760b0c05f9303162902fe0018cd9017e2ba44938a9c817f000ca4986150b1e17dc01e8c4128322d8405f84c128ce2e94459806514de0d04846549395b22b6c948cecb1535336656f8a7715da28245858b1121022af4554871d0ed202fc26184c117f23364948923aa1fb1b1c45890fd115d519e3638c5f128e43f633b840121f935b64268d6d208d363636394668dbb228c36e8d8ca53f4a7c56f5313802a41f486e801526261462a48ce612259523e0bf907ca2cf1fe443746d7812e16a426d86d70a26459a9efc7270f221e1a9b1c5a9114607740ec944114f940de00a9036a0c34f7c2e14ebf9f824d8c8304cf799ee14fa3a7d42910f914e633785390cda3624444874f0a7a286475f83fea91b163443e548b951e2a9407490daa43f116c90f8015280d52263978a34a90b2fa4a4288f0a90f228c0bf845707f151ae823884ca7e34fc4a35548588b6))) (q (q (ReplayFast.packedGroup 6 0x1146658889218601d44ff84fd1ad63fa471486ff02ad38a600c8017002a034407b8f4924c600bc9704d6b978e1a8417685be93ff005c00a801913fe0082665c5871c510a7e00b80150032184c665829e96df1a842ef429f9e7647bc30c8edf002e006400a861514261bac0108613053e0ef41dc8f3d1e922dbc7ee89c496df006400b801521fa2c7417f8fe8853f3cec8f786191dbe005c00c80150c2a284c5b786eb0042184c01f90c31aca05740ad839d03ca03dc21e8f4908d6482c23784010806282c18f832b136a43f435088a1137e176c467829f09660bac4034b6f8c26005c00c8015008a00fc86183a1074e0ecc7a48edf0c1a056c8f780f725c51bae79d8613002e006400a91370dd6284c30a91ef0f5a1e6c35791d704f63722375c613223a44dc79d80310c26005c00c8015008a00fc375858b09f91bae30980170032005402290c30dd63b7c30c91ef00da1832375c49914ca37243098019002e005401f90c30dd635ac2ea815b0f4e1ed44e28f3d171a089c1dc8f488dd71264309801700320054022803f218619dc35085d90dd63fa430791ef0b2e1e9c4e288b30e2a100420c887d1e922e3419e8b6e9ad712643098019002e00548588f490f4e1ed44e28f3d044e2e32375c6eb1ad544de309801700320054022803f20a9447600b8019002a011401f858b0f36140a88cc3a701f543f625b8045011e024c048803f1f9218c43508fcf14ca14042f291ef0f2a1e9c3638dc9004247fc791c6b319e92f8631886a1163916662cc8f2296ff077c090860316fd0fee3128be087eb0fec44183f4a1bb28844e9829e9ba71a7c6e950cf969e03e472650c186964122302c60503be375a7c4c4d319fa3e242b48f06a11b0134282507f90f60eb41b4438787160e1c21e8c7b08060cfc10d83e106d20aac068930b0e5e086281ec9e709b209943cb87271b6250548ab91c306aa36ec8aa92789cbf414c04b8e5f206f1c1c3879015835a07d2807c5730a053e7e03685de98f32bec8c38f9f1eba2742411c50d10461f12285c5a50962178c031875c86c3298c0018a7a81c7164488088af0b860b5c0cc853318ee24740308943132a142c07183611e4631e2285c009016a142a63ccef918f22d127d5c6331fed3e4620394629e5f09ac3c44f19a326430a787cf0f0006370e6e18b4115a53bb65638c91159d39267248b189c5f2bc43ed8af89c1716243a34dc39682370a4e7c9cf1895377e36687069b83413481e83f89b4b22843508e2e9b1b19dc80f4d8986b24c226abd35100e902263f380889a9b090403a4cf784ca0f7a66fc21b06dd33664c9800b0945331623a84c484e72e144278a5d059a09cc9424cb5914232d2660c8a1120a32d646588c90856313a5a1c11706a622841dc84291312232c685837f06fa1ba40748207168531e61a08d4c98df12cc2f24c5b8ce2146260cc4cd095613fa5c0c07517e637025a1c60f09961eb2018c00300612d062c8858f15c52cfe2c384fd189a1c2214bc29715dd29f6118825d0549278e39684cd1645271e2669246934b220c43f8dbd04ca3f1a493cd6304423e3438b8c67192219a41af842110fa24ac75c8f3e91cf1c9c63748a39192150c38848538ad215d438747c9816a06645a0415f81f20f1c31d918902bd1b7648288cb11921b6e3528de48daf19ec67246c7978e16fc0d78bf28c13241c7c9453f913e3d72275c727111512367a888d4817f153c3e24003914602fc36388ff11da000c05486db091a0a6447386dd09d63f145b588850f3e1e2a292d29f15b512061208758853700645c040fba1863594a3040bf8d8e03ec05f829b236a2c3a14dc0fb053602fc4238481162a1f5436388a302fa2692240c6db0d8e278c80a40bf81f623ec58a8901161e1f542408b09101e02fc6668aa6817f03ec47d8b1512022c3c3ea829b012e02fc4d18c5f117a2aec33b8acd076e4b24a01911c890303ec47d8b1512022c3c3ea829b0d8e228c41c88f508a6269214dc0fb017e3cec36e80fb11f62c544808b0f0faa0a6c4d243db867e3ffa14dc0fb11f62c5405f8f3b1202149458740fb87b61b1c07d84810536228c4768ddf0bba15a42b780970d8e228c29f8c190e19120607d80bf0d8e228c24085a91bee4d8c81b44eb8d8e228c00c80172625120614d83db01f6000c05f86c71146120436e88ed11e2457c9f280191aca430c00a801723de3724406843d081226744c680352626271c444839b074246544588a55068e0d1416093291229120607d80bf09021b748f74481817e0a6c00180fb07b6120436388a311e223b4417861510a64b52240c8a30d8e000ca4243db81f61b1c451817c85831f843f1892a82fb114c47840fb81f602fc16086090b52240436388a302fa50c481b862509d505f630485a90d8e1b5c81b936303ae05f453e8dbb241d0b0607d86090b5202fc363817f0f9240da07dc48112020a6c07d8ac316c62ba207dc29b0902240405f86c711460f6c565840905820e9c1d983b115722a9449380fb167e4b141a58aa5151e522c6624b3fa5aa4302493d1f504ca486496a42c19202000c56d86151596102494e8a01147629bc45588d30c8a22c43e892b10fc21f8c5e980ab0cee31dc4dd82c10a9a337c4938b070e3a2e94260947a924f24045008a3b14de000c56d8acb10722d0ca0a8ab9167e) (ReplayFast.packedGroup 6 0x5c00c80150db6372414d80210fa61c5c01a873f044a322c4ce898d0656333469a880d102614ac6be8887112206547ec48919aca430c640429b853647fc00b8019002a011436d8dc91aca2eba14dc0151aca005c00c90c30db60a6c6e447c98fc6107c45846ff8d061f84457429b808a224440688110f1a1e6c14d46db8032005c00a90c31aca00bc8ff8d77005e2e8c8ff4601987e20ac2ae8770833321e41a08343122a3aac0c7882d0ed5010e3189054805f430c0018a650032005c00a802f0b2e47bc2c88a13008a2e6201ac03f1e7a1bac1d88f3a805f006400b8015033227140178fe91ac6006400b80150332271438a800314ca00bc7f4887d007e3cf47a68043133a263401a821f0db6180450946db8cf643fc66185c3093e1cec3e488b6805f006400b80150332271438a86db1e9200bc43e46db913a006400b80150332271401f8f3d0c9e1f445c2821b174a0cf4758829b11f2379c8d68b4e8c9f227423fc8fb0b7e1b6c4654199802e006400a81991416227447d847f0dd63cec01f8f3d2186006400b8d65002a4a341a58021073e10f407d447f802e006400a864f1426000c53285910dfd066600b8019002a193c509800314ca19ec23f8017003200543278a1300062994021910121fe066433d88af05ae26344ce85910b8614cc63b894b1256264c39983cb21a611dc252464f8c9e3fa4300cd970dd63cec021800314ca00fc79e8019002e00544ce898d006a430c6b289b517aa47bc2cb8b9d08fe19fc34083b1081226fc5f3834b087a487c234846b0c020ee41908c771dbe07a449949bf8032005400b86ff9bc23d2223fc019002a005c23f464f8032005c00a90fc81f748ec4078d17199900fe00b8019002a01146b2803f1b0a1bfc6e480fb0c9e322471491ff0032005c00a802f0dd63cec87d835d000629941388035137e165c6cb89b514c2100c674887d06d202cc48646ff8f2e1bfa07dc27101f5322613886eb22323cea01fce2923fe005c00c8015007e3fa464488bd1de1322601f87db1fd126fe00b8019002a26fc509804521862e648f7403f9c5247fc01f835d1966322444e87331b2e23ec7fc403f802e005400c8c89004226fc509803f21863d2469d84011bca14847048edf078603dc31a815a9c131bac79d88ab002e006400a89bf1426193c71491ff000629944ce898d006a430c1d9846908d60ca40f581e9123a156c5ea89b723de1a2c2cb86b10a1a194269dcc891e92005c00a8019004238244874cb38032005c00a89bf0d42284a644c017003200544df8a131c5247fc44e8733007e359447c91b1184a46146598c5905ca3222659ce2923fe006400b8015137e284c44e88f9184a32cc5a781ab0c62466a4dfce2923fe000c53285910dd63cec32782710032005c00a8035218635946cb89b501f62ef41d3802f080621f4530836921f626fc06c8e108c9f38a48ff800314ca006400b80150c9e3fa469d8a130cf6365c23f4d3b9c5247fc69d91ef21862f52327ce2923fe365c375843d1c5247fc1388f3b2186006400b8d65002a26d41ce80fb073e0ef401784030c9d34ee13880fb1c5247fc00b8019002a34ec778cd97136934ee71491ff0032005c00a802f0dd63cec69d8a0b087a430c6b28403073a0e7c1de864f8c9e496a69dce2923fe000c5328597087a09c43758f3b0032005c00a80352186359469d89b5081222f41ce8bbd01f60e841de8a61005e3b7c16a887d204a26fc708c90d1b9134ee71491ff000629942cb843d0032005c00a88a51a7600bc9618ba5120238446e44d3b8032005c00a8f491de228640c2806f084e34ea4d9c9b30a6a31dc34382d518d53a461d38f529c533a445b38ba3053638a46e44e918032005c00a90c31aca35da745c1eb14d935de21e84431aee26d2714c017003200540228d650f3a27fe6aa878c9393162c3da8502937f1c4c00b8019002a01146b2878b0f2e1c5c4e246ff8e4e1e2a375c6ff23fe005c00a80190dd600848618d651022224649a89b506a61eb6462839e8dff18f447f8019002e005437f8bc3137d1bfe47f8017002a00648618d651b2e2e4c4da8f49145a2fdc6c246eb802e006400a8045007e0a7e31e86fe8087010c14d8015002e0064309829f008a00fc37f4043908e1bac14f8613002e006400a8045007e1eb44e488910a0234a425b88ff00863e824e4ce2913fe3fa442386eb053e259c00c8017002a184c67693a121863a2ca0d8019002e00546cb89c89c534bfc14f49ff853e1bac309801700320054022803f218638a444e8ccb178e35ac6d391a51bca27fc2194e298c261bac14f8db70f5a006400b80151126430c0228b990dc61a8494a93310bb61794440814d1b4d1eb600c8017002a0a7c3758847218635943d68f3d1726501c1ce8f490c9e10f47488fe88f5b006400b8015007e1edc8f346eb853e184c00b8019002a00fc8618a130dd647bc30b8edf0f5a506c84b47ad802e005400c829f14261bac8f7861707823b7a37fc7b120a91bae14f86eb1a0a0a6a375c0190c26005400b86fe853f184c00c8017002a1bac010829f0dff1eb43578b2923ad0a7e14f8017002a006437580211e76184c01f90c323de185430c8a131dbe168c53289ff0dfe27bc8ff49ff81ea07cc0ab46ff8c263cec00b801500321bac14f91ef0c2a284c30c8edf007e)) (q (ReplayFast.packedGroup 6 0x2b4419f8abe80830464020524795ce1acc5795011a0222bc2509ca1311913e0e315879f09a63e0c2ba9048a4631e7c61549878ab20acc4ba8987010e1ae42794e45811e00548d584ab1c8948a63d393faa43f227494652198fb62a82908c4b10eb9483e390887d04061dba906caa51f0a2a625edc6a117b51db63b680aca4171e547835137886244da8ffc62718f147ee2578074a3df1f0c71651e785c60cd266ac72719a90d461a78351011d47868f0842f08622fcc8e151e1913a23ec7064f0d81e63c328ebc907189e1d1c46885891bc9470e62785be9e1b0ee41bf4e0d919623344008c4e81db03b4047448190021202276c6d109d9353644e88ff1bee189c366845b112e42e41c68b6b0c1d31e647f889293c735341be44ed8da600521adc35b011d09262b881df002903063ce826513c63c348eb8abf23c60efc1de8b17152a479c1cf81011c1a21fc44291e1023a04640638aef23f618643c684bd01822b4420191c30bee3c3c2cb8afb18f2510437793cc818309943ce89e31e1a479c1cf91d7157e478c1df83bd152a38348f0811923f61e3425e8b17023a2bbc30c80c701821cbc442887f02022864826833104920a8c27684e50bc23c3c2fb4e0d9e1a0e7c0808b170f161e2425e8e11023e075c0ef8aef0c3238342fb858d0b2e2bec6cd94409c1b2bbc20191c30bee3c3c2cb91870b1a38328f3c9e31e1a475c8f183bf162e2c1455f871704ca1e748f3878b0f1236c49638dad15a20e1e19f83a1291a0e1a8f3c9e31e1a475c8f183a1157e09943ce88850e5e464c8f38e11002a0cc42278ad10b16312c43789070fa242cc58c51e7a61611440688ad1067e3aa28f1c2650f3a36f487a81dd1f8e47ec39782650f3a1e348c980150662348490a84e9286621ba8ebc9e31e1a09943ce83b7175a47d44d28fc723c203041bf8401251a470e58c8e491161278e3ce89e2a36b0ef490851b1926629b64bb8a6ca35b09d41b5802d06de0d0c20b9074a337241497f5197a2be13aa8c8c1d303a20e7a657c7a3077e32ba40cc819266a21328c4c62b22be182a24ec911093a2d228c2c34d07f9457e2d685ab011d455e0f0801498d7106463551559ebe0fe21b2c90506c92cde59b90f484e74f643f48272a26f36e446546e18dc20052077c6331fb2177c79680ef011d44764848e96a2370d2c950837f146a08d421c482d86960eec841809503ba09bc0934449905a112446b51199202220488d43738d9a22040018a890cee19ec54988fb21720dcc46680150ad247cc38650fd8b4e1694047888521c312dc0c150c3899a12a427d505f951e1864574505d8e5a136482ac6070d96412630686050c0d39563ca8e549fb345848f14f4583a21c2272aca450c262cfc9164e3581f21a8c2ef48439caa38d442185730c0d2cfe2d385a5011e08e47a24a45a6c23f6432c85ab0b5a023c82a861326c23f6432c85ad0b5622244428b3f0c1e30243678015148a3f1418d839e967f4d8432c85ab0b5a023c1358b3e9fd3204454a4b3f8cb2180c30993611fb23fa444285ab0b5a023c824879b212e41743d188810f1e20340268b3f0af2417a84bca8f0c362b6a59fc4fd189a2cfc93f505f909a21543e9933ea0bb3f649b08659110a16ac2d6808f0d9a0fec135920d0f1d3fa62d685ab011e3fa482ac79519713fa62d685ab011e22147f490499fbe1e2c12f804c9fd316b42d5808f1976220444485ad0f361e8c0268b0f1fd20fec2d5808f110a412458a8b3f09fa161c2b48de520ba047c82a505d91961bf44675055802a201c1758e54967f12ec6268547167e233c0e891f2a0932c042d48af715ba1f946515015989e1c1c4648543100d3fa62d685ab011e222444286cb0d9e00546eb9015148a1e6c5808e5521c22c3a32cd3611fb2184c30686070d5e077c80a86c30d961b34824801523c23fa432c8f650f3620349159055161e2c0456e8b1715ee1f4c46d8acd194639c458a5055a0aa186c46a8ae0a0ab235454a5049a6c2184c7ec9352a02b1c9c3ca8fe98992375a79ec7971e7939664448e589fb3134c9b04fa19e6227e27a4c67b15c516c63c48db1108516be2d885af011d362e0f08d8a9e7b1c9c824409395e2243c57a409189da1e32047c08f0126024400a4f3b8cf62b82778c64117213b7e570867b15f538a656e867b15ed38464198831002938266ea86109bcf1344727452d8a5a34d26f0c8d5162d3776440905e9b930ee475146f79bbe2f5436686a3023e1bda6cbc8810bb6177c25980f900e9361648086cd11e5272631f804b139135f6441930f03e935de80a87069acb1fd40974d3b939e47e268bc0f7196718d45b74c89968e203c1008b729903116422d919100292f9ea0a903d04ca279c5b581dd073613649144bc18d4223325d7c8d5060a23625ccc7af184d29864508cb517e61a9c21688cc86f31eac51484b712ce417428286fd1ef617944428378942715145e04a0b909611c24e8c6271a51271622d8014937f3c3c43e49b5a78a2a724cec3bb06fd26362478500912318dc4e847778bb6177c2a3883e84d31a5c13446db87fa0a6e18980458412377201fc3bb146100d61a684291142232c4668bf31002069c8d682390cc900863668372803310bc46540178fa62b5a00ac0211b0a1b6c6e48019002a005c02287270f2a1dda010c03f1e7a) (ReplayFast.packedGroup 6 0x23ec44e8d4d0d423f3c7fc4d4d91f622743669225150618bc5668019155a18940018ac5158216446a6861b01be171433b85bf119a1c2c5f981ef23e535363178acd00322ab40018ac51582164447d889d1ff219dc63892251505006647d86cd1a9e20343128003158a227494691e11b962b2c80a8ac71ad60064217904b0fa62b0417588cd06fa03442c886770b8a213430d857925de2a0a36ed26909da2fa49a488f08c5f23ec3178bf7158d18be481873311f6227436e8db91a9a3fe44668de50c5e150c31e90409a9b1b743998b7700c60bac6a68c99155935363508ac10cee23ec6a646dd91f6227446486dd0cee1a845568ac11a9b4bfc6a68a8319ca2b0a9e9c6691cd94f3630a8ac2a76f09941ab839e8ac3158417c8932a75f0d441c14dd5a2be342c77b82611ba917362e6823903094ea6367811507f530be44e8c2ea7431a149c3c0dd0b89473634191cd25ed4e0605586ff18ee4da479c88d694db065c5364913a1aa275c48953358fd2105411490449b5f111c6d75239903e48d622288d681c7038c87f51fd868603641b54ec590ee21ec76251e989da23c25c1c89d178e2e0c20087d118d13c5e78b873f0e7a088424e51b38e5a1cbc96e51838c3e45728b1c88110fe12ac6a2465981a203a432c90fea0ab220443f84d30c4a4152871c04102de033a842c6350bbe0e5407548f791ee2274477505da57e4f4a60acee3182909ce02f82729e5b1c54a2840c78006031a786c0f12469206638a88189d530d749d74e4591565012704d15f1c1103be0c280ee9b93076ca184dc786a2371a635c3a518d5208e38e882298530d5461449eb82f627aa622c34f26692d861a58f0c8b5716ac82e46098d421822363c6a10d8d2cf68af8b3c9483000c8b145a7869637221cac5a51e590d5e1ca80f0830b16941ab40f186aa0612047c0f1011d05d60ba808e82df05bc047417b82f6023a08ec11d011d039e073808e81d703ac04740e981d2023a0c0c181011d0336066808e818b031404743578b4e023a061c0c3011d06161ab808e8193032404740af815e023a00ec01d0309006e00d81848243006c09040d38d9a034a3a1c3af2109034e06990e306960e6431291e881a706244bf834b01a6025c04c84cf0ef247f47228c45047e09ba2d6ca9f0cf62a6a1b9d2a908122b1433d8ac083130d2c6e481171a16116c22c8c352472133c316860e81a72224069915f0732302443440d3a2be16b444488810006047c06984531a26083c8c1821081a729042ff915f0b42045c4bf87430b1a1ccc0698a83155a2b0430d80df0b8a16845608003158a045c301811f0bfe457c33d8acf1aee21a48df40d3823e16b40018189022e180c2ff85a1111222042c680d311ea0e5c40691d1049a0dcc5fc8ab686e70cfc5d28b6081a7457c0fb85a1087a11644348e1901a62a1454084031aee0dcc4598a9281a7034c7548003156635dc55e9181a72244026bbc8fb1aee42e2754c33f28b1034e2c68aaf2232100c19f83a7144e27b456c8adb1cee0da438f80d3168a35fc91d90fb283d29062ff915f0b42045c4bf8743023e16ac2d6888911022a4456e8abb1482037c566833f074a3aa2520c00308a629048c04fcb8c363f2a5b0cab716122b6454691b316c22b229b1c2330f5e0a829acc57903ca1c229a9c5910cf214ac2e14bcda1fa283a351c0f50d462f32595c04b16554b5e46a8cf125ad4d460af8a8ea66b08e410c5325a4ae2b62989cb192582235a985cc4113d905de0bb808ea6134e4445852e384664d6296dc58f0c2a17ca947c58f0c2a04aa1adc35906b54476467875f19bf100466f511b89564a3a604c625181116e643b88af0b721cf2658c8870736084c8414bab8ffe12e4354854a97071a84658464381ee4a820afc64318064b6c677815f09ef13dc55c4b21914a344c22988ff11e2327436986d11f8913de20c92c482bf51540af83c715d20f043218c2b09ee2bd45d5862f16261acc88e43c786a60f0432181171b92420c60491b882bf057c58983c11705057e5658f4b15720f1c32194551856057c57a84f7964202a20afd2db115633bc3218acb1e962ae461583c717a619dc33d8adb01ee446c2f284f702bd4b6e8cd8b10a3db4b1c6d884c9072647b28c6c1e1258d43ae3cf8c5189a6314465c915f17c920fe2d1918d0bb6177c7b384b3107d4266484909897db46ec5f64f839c221e32766c8a7291d2f967c18be497db32bc0544bb78c7a2eda535c3bf21d52246132878c84d309a4054863b920a008a29fc4d91c4d09a613488910a7e3b32134c89f120a000c13482991b6e233431d91a517da29aa96cc45700294b561fe83130579031e1a9845302fa23bc2ba8b51108245d418a8e3b07fe10b40638184a3030ffc8c083f6a59b2ae49e28ab49aef214c2b48d769b232ae454b8d91156933ae6758a948fdb1fb484551138dbe444a964c17107fd4b0e43484db1975468645091a0a56f043c56c52af84be0f7a884c50d22114a7e0a2839c9a032a7c2c88a9a984b30943508d0116dd240e4818a48a13f025c04a8844985f427c6178f5b13894a5654c833f152d49fe3968d9ca4f3110c56240cf819e023a61bce11186e0052617cc2f09da44a2931c7171569496e47781e11a9d26fe55a8ac7067e26fa4efcab119ba2a7210ac1a713be0fe410a82bc8233)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x44040c290aa897703c425d940b073112ee3cd8cb901e212ec1cf826d002a05ec4f58881019e05440a780eb1fbd12ee1c584511f050496078843711560e1c6868e310f361f44092858b09760ee47a385f31b760e7c1368785002a21ac4378901066a392416d82e50f0605ec1fa47838fb628cc4fc8a6724be3d4a2f9ce310c7e162c3cd87d10be638448a180148be73d1c20c81f103c2350438444bb9c6203c431f858b086e1e6c1cc839b04d61e0c61a918d03e2114438481590cee03a49c94125870e013483b80f11c621f44455858b024a17cc9748c2d0c7a24245c1801520c6075492684ba8be71abc718858b097a10dc29f90e911561e6c3e886190f5a21ac4808e4911b217cc21e8597073e38bc13686c900290496718858b070e013483b84bd01e210dc29f90e9115634343cd87d119ee4ba43d6886b10de240418f8e49024a42ac3188d8b087a36ec1cc839f079209b40478c310669362e605846f1c5e07943468708824b18642c785f725b64e8408286bb239a48c4222846f08d2049445685c48f5b10dc4558e31101a20bc3c287ad1c9133de2c5863d12122e0c85744378a7e43a445583871c621e6c3e88437097a13442668d8b20ee013467b92e9185a18f42c5890917060924857d063189b31343834cf7820218642fb85f90d5e33da6c5c1130f324d3a67bce310b161e6c455858f0b2e42ac71786310d1a1c240e8879925ba3fda21bc53f070e38c43cd8cb919ee044c020804d1c4e20bc4558e49020243a4718879b053e010c13e92e926c242ac21b849925ee323c33b93731c5d33de718879b19720e1c3e88e111c9e1e34713826d269e0054026858309fe21bc19a8073008642ba29fce310f36134c65c8cf7023e14fa67bce310f36134c65c915f0c4a18321c3ce310fa209941ab9397070e43a408f8cf709a60e7c4428d8a870f38c41c3882f1156392440687d1272e06dc97783bf25d20edc7a383bd20ee1864631853511ae235421e84450d764edc918810119090e1e45587d11c624e5c97783b71e8e10641df92e906ae09942d987130e5e1cb4020839f08a20e1c776539784ca464c3cd80151c220cc49a4c58b10dd4bbe132919306ae1e6c6de90f503ba0054708830d1a4241cc274886e9c2b1b6436a801490db21b470a8844a58f1f6c57e4f959f2a38c229fce110a7e047292ecb270c192cde1de8b36964f2214593915e966f045c59b90f509b203c2918c7e30fb6508287bcd0b022e09ac8af8c1a92331af448c50e98fb62b92855c7db15ad343685583a1256243a46868aa8a1d342ac1d092b1243234361d88d0d25d142ae8559219075e41da855caa9075e2a4a83bc7db1515417627688f2a0971e6c2c1886a9f9f3f3c0eb801a9f9f4dec0eb801c987f0ccc63f482b987e20ac87b4ec59f8e0e5a70ec797006132263148b2498471ae422388d897271c5443e8c1106be22c25c7c419220103ee39c90aa81df42ec2e18ef920ed008e0778905004503be56780fb0f3e03bc31e8c2b2725008e01180fa970718cc5c84b3b91fe008a4b9c3bb069609ac4b949d18696469c445872d011d25ce1cb8b9312e3077409040ef92e22b0431980ef246203ea077c0fb12e22b043198b9115962ab44b98acf01de2cd45618ac70b42490a4b9c0fb12e22b043198a6b17222b2c4828973275503be4b88ac1159e03ec3198b91155a2b2c4f48a5714462cd4563879318f22b4491c8daf01de3f2456240ef8e4e19dc340867f0dea203440e8d07165a09ac5a482c301dd090e103824292e303ec4b889c18f3e4cca4b8c0fb0f3e03ec31e8d29159e19ec562800315a225c45618683155a27a452b8a2313822a0c1d2802312122b2c7a990d126d2016635d805892e3134c9cb40fb81f625c456080a9158a1eac4e8867b17662b3a4e8c0fb0f5618f461580fb0f562cec541897115822ab46728ac313a22d766318ace967733bc07d4a59820217ea4b8cac901f618cc3d28acb12e223fc5688817120a46ec70e47a58f4a2e3a1bcc63306f125c64b380fa9047430486d906d0c5f1ca404740fb8c5e03ea36ec89d1b4d03ee36e863718462b2492e8acf0dba2414319889301f6225a36ec0a90c5e2b245628ac10c7a1b744818909159e307c8c046dd8c7a2b2c92e8acf18062ffc9d5462f8c5e18f4874462f8c7a23fc4498a4901f71edc56583bb275502061108ec52071006652c862f00322b0c6a78acb159a000c5628081104623ec44e86dc810313b447d889d23c2020436e8ac881032ab41d38003158a165c44e89e914ae288c38e880f174a0d0c1a08fb11a362d1c99488f10986244448a843d12c625c407d825505f602041918edd032a417252cc8fb113a272c00c8ac31a9e2b2c47d889d0d5e2d7452c845900062b1472e882395922b2c4078ac70fa64ae44268c890a56208c5b9884f0afa2cec5bd4a5985e2000c562859711f622744f48a2323c22ab422c8e5d1592203c5d2834106862d1c9948a5896bb025404c862f159a00645618d4f1596000c562859711f622741d8832b1f9e2d745d2887d15921c4c3ca92c71cb92d7604a809911f6227419e8459170645d45ae8ac09f9f2b2c1958acd076227a452b8ac725721f4c38b873f199a089440788131a6a2b24295857d1cba26b421e81951691353e47d8c2e9a9b1ed46c9401991f630bc3178acd0032) (ReplayFast.packedGroup 6 0x28f457c46d797fa2ad431e88ff0dae116422d84ed002a1b746bd8b0325fe268c57f8585206d1b7636b845908b6005427688ff0c7a20d442985690e0e19dc0d681f523364bcc58146d791fe18f44df905d11ee225c1df86d704da2924a0246d791fe26fc47986cd15ca2ff455a800315e223dc581863d11de225c51c86d715ae0efc97f8c791106220443f905d012a0e7c8a8812125ba178427187b10f1e1b724dfc63d11fe29b466789be94db203447f863d113a225c58183bf024a2a846668a4915fd26fe47f863d11e237dc53684ed238e2f0c36ece7b16422ff44698e45137e1b745814b2191fe22942298b2102fa32746fb83c10da613b43688315179130b60a688a297bb2c2c58388ab264a317a5e4c8a506a650e48ba4a71a1ce4172536c8ff129525e654480df15a9252e72e91e891fb1cb408e47ad8696029a37bd2d911e117ce39e88af09323632092c8ab051e4ba40928f9520ed049671888ab051e4ba409290ab121222ac14792e91a6238c2092c1231c6222ac14792e90f6204943e885f30dee18ac484858b185a226c43a886b220e403c42246f791560a3c9748e31121222ac14792e9024a048c71887d10f62162c31e88751136441c72f45f391560a3c97481250b6a02a4717867b18c622ac14792e91c6223f43d88a711e8d0a3e5e487e1115612ec72480031c5e17cc4bc828f0dee42ac33d85910c3644045e985c30b8a0b5c63b80611296265486984770fb6129237bc28f024622ac25d8e491c621eb4309861921d2162c48086f68f5b0a3c45585f3097639240018e2f0f5a1f84718858b120218c453686770e0e377c27690e905e22e7414e923094db0a3c31888ab0976392471889010b16048c2f980031c5e1eb43f08e95114a1bdc8748b9d053a48c417884ed02f90a762cb86b5020a17d2147c5f312f2049473d87ad11564afc25d8e49000638bc5e49077053a038c8558639051d038e33d80e292f31f8403b807900f648c214ec8ab097639240018e2f1c62184c14790ab0cf6185474a90e9114a24043668021222625e400a428f91560a3c68684bb1c9238c43e8858b120229b47a3841918c619dc383871109da079441b829d08e129b645584bb1c9238c4480858b0fa229b433b90b10e0e22042768837240223ba536c8b31d2a10041a68d8a853b0c7c438428f9c621ed445584bb1c92000c71781251cf61f442c589011b2630fc43584ed106a27fc00a90ab0cf616444bc8c631e8e0a3c31290e90b8a4654068833d11663a5420088a508ae0fdc7118382851f22ac25d8e491c621ed4480858b1b2613b43e8886b106a005461f894d0e1e07bc0f881d303a201d46a08505051e0a741ce4979915612ec7248e311202162c309861b0e1e07c483b45f3915612ec7248003227238ba25dc88d0f5a049473d8e31115612ec01887b5105638bc90c8c23227231fa25dce310b161eb40928e7b0fa222ac2f992191a1a12ec4158c7f088e445446b846f101a2f7225dc1250be622ac6868e310b161eb473d87d1083a02ac45990ab0cee1a040cb86311c5e168c4bc84430976229c238831f10de203446a87690d5e12f4335935709f517ce2f983b31f7e41da4bccba30f5917ce13887ad0f76049473d87e11c62211c95f882b0be6111c536923120ee016c027841d03d646c22f9c7ad0f762f243f08e31108e4ce452a8d11169248c44bc91150be529b61de827114da3d1c7c98e3094db049473d87ad10564afc3dd8bc90fc238c4423841918c64f5c7488447246224cc02d8a6c9f7f38c41d083a71e8e3e4e0258a7d0b1618fc7098505090a03a49a7815a9ddb1b2c8a04e278d9e3efa181c76f06061da26fac447284d362e1dc90669a8301c42c48545208133de075815a8dc31b7c3704cc98fc609ec5d19033194d31fe3d687e124a248c24ffd1611f2525362c58c7e91231a046fa47ad824a4b1a3c1c901114a365427688ec8cb31b2c65f45f3865a11ba2f7d01b1e3514fe4a686be89771f6c56344878ae215ac335443788a227aa1c3ccbb023a0e4c396878e853f1e7444841259c621f443cd83870a7e43a409280991062412c6f384d10b0632ec713886f120222ac724888710fe343490c8daf0f5a0cd417282db286a0ff421e8181181638ba092c3871c6204942668437053e3bc40264437915638c4266879b0e5a375c29f90e925d210dc83b858b0c7e121c27d90c30932361c85592f70cee19ec9d98e2e890f13344ff4437915638c4266879b1c4e20bc724853f21d220cc406872d1bae0e1c09186f5009a38bc46a86af04fa361c24389fe824b38c43cd8125086e38446648014886f0e1c25d804d20ee14fc87488ab1c621e6c21b8f470be64ba430c827d008612642f790aa8be70a7c71844379c621e6c65c80f1086e22ac5cf85f30f0627fc0bd89eb114e38bc44080cf011e196485549ff836e14fc87488ab070e343490c8e310f5a39244178e4f10fe48ba3d6ce950a6a22b44558eed19e2110c35d8a5508d20c849184783887a116c1c589ff1c9117ce4558e310f3632e407884370a7e43a41cc843d03c2116c0ec8e49181638bc2d788d720fa203443f8e4e897738c43cd8cb901e20e1c25d80e9077228d225dce31086e12ec3cd8cb901e20e1c2f98399073e09b400a858b0c7e07c4281814f272222ac95d86770e121b240ed8e2f019e)) (q (ReplayFast.packedGroup 6 0x299c70b8e1d14be1d7c30a8ec89e870cfc43e90b300ee013c7a1894f02d61efc9784f43867e21f4028895d18f6389639b900098fb19ec1b090b3081e0cfc1d5844306d24c742dd8f42947b12dc31885e10bca221433b8e250eb90ea61d4840f067e0da40688f97204a28f463e840b144e28cc25b86311dfb3e24631447988f23bf283bc07300de1ab2833d15f1e15418e86985c8a0530d2c68586491d45406e25489290bc1404e1de8132a01f08f479a4ff9877203f27efc61b15293efe1bc8aab07562c5a7dec88902da457a7cad36b15553e2633b85e49efb41b439480e89e4303e45f94557898a155c2ae86509d2b1c6c7f743078646443421f8815055e0c1a746c87b068241d42e14e75a91a4922683cf7d26f20e62664c62922be389a633c0eb0bc12cf644f8697119d27063f08cc8911f0ba40d78074878f27044df8379078e2ca443380a915ea2c4433d8b1118ce2bfa1e3c9bf10ce0de405483c7147628045378aa515fe2bd45888b071e9a1c5435c86b70cf6330c97d893318ee107445943c78d5e26fc4338379015218f472e8dcb111e0f1c6838afc878f26fc43383790152205c8188af10cf62f4c01183bb167a0f1c53488c5024d223e4df888e9cbb0a5c80892470d6640c457c4d07a0621f9492b88ae97cb2f942698cb922bd26fe5d98e8d249633bc02683791a0e39d40548e95137e2be45858b1115520cac53b8a431cba4eb274acabd155e2acc8a48ca29d1b492c5d983791a0e3a3414c8f211d2a2ae455889ef15653c8657c8b1113de2bb274ace9513461bd457a4e9595a62e3c5714e8d86f2341c49a80229ceb1eac3938f889cbf161c25a85049c0b38145694e5d90aa407491c8bfd0a5e3fc271fc79f0b422f92718c23700e9142e07b850a8d3f162434f4e258fa222da1bcce25212a1ec41bc469f8d3e4102712c90906f1333e80b90950f561e7c0118e250c7a3b446674e25a14e2bfa6dbcdb7015137de7a580229b1f0fdc228844f002935ee04c80950dc52ece3d58bb286f337dc6bd8ae11d1a2c4c1bc8b050fa635dc6c74df79bee2c64711ce2316250de66bd8ae106f224144b3437996262c641bc8e2393462afa1bccd7b06f22b821e2c3c51c49040e0828103165d35ee6bd8b191bef2ecc3d58b0516262ffc55f87d30f3e1edc5868cdd155535ee58987d5115616d4457867b15f60a649ba4d7789ce341c6a08d7b1aee268c9998abe9a83341c2738d410c762c624c8c991094936966d28c729bab32048fa4da58c6e48b425b8185040e31226a0cd411af50cde442915f0f0e1e2426d83369af735ec683c81114da2c4431d80fe94db29b47a8881126a2234c68390ef14de280451d92f908322b2c14c91011eb1364e40684d69a0f35dc9994a6d91a629b48778d770c6630aa536c81101fe10644068a6d0e4e341c1358185248530b6396872f011d2f063198905112e1a844508da51782369c2f28c2d234936460828f209b1b203c58647498e9217826bbcd770f3e03fc6bdc4e7162535de3cf8d4181fe203c2738b0c9a4b2c2c4078b10983b18cc692889893a3274460e47ad87761eb2698d2c1161533b626f85e4999f300c5518d2917fe1eac55b8afd1fba2c1a654c64d07cd327624f874098ff0304589441f883e3ef48214c799112176a62bc7a318ad31762228ec297fb308c4998f39202529b657f8a6d17fa2c42536c63302be24146d3889711420efc536802297fb324457f4bdd9ebe37025e4c8a525a9142e2858241179e17841bf84b106a1142e1c0850b07092f0e35886b5031d2cee1ad8e3e933b0d2c4ce450b910e142c1a84b2198b210bc590462f8e5618ba590c6ab18b22fcc1208b210706221c90883509643316412086ab17e617643ae924f0c5d292645283fe9473229c1ff49df89da1bda4dfc8ab17ba318c2d689bf0cf63b2c57a49bf9d962b6a47fc729023923de86c8b1091d330a46ea44e78c7a139c3d58c7890a71a0449546dd8c960afa36bc81b27a1139e27389bf101a1b5c31e88ff0006214c35784ed11d220dc41d8e7b112e50f41d088f71642008c5fe8a1f13ca294c559941115621b742cb8ff90cee39d247bc8f7287a26fc42984ed106e1b5c59080231fba29b247bc6d706ba50f44df885309da20dc47486af09ce203447f8003153a27845278a1b153e2a942cb89a316e62aa459080231ff219dc62e4861819a32a2429c9bf10c218f447f8a4919da214c31e88ff20522d4497f8d7690a7218422988ff0c7a225c1d0943d19da292427386d70006214c011486189ce1b5c31e88ff000623c4452889d112e2924676943d00460e84429cc1f0dbb277c36e833f11ed139e4df863d11fe1b3444b84e7012e16046048a3910a5139e366863d11fe139c6e8918910d223c2273d1ff0f3e23fc31e89bf10c2225c3668b51002a008444090f309ce1c3c51cc143206d21863668837106a218400a870f03a607446e88df6937f2ff44df46dd9cf61b724dfc9bf167623fc89180230dae18f400188ef1cf631e444b92ff07420efc51c845911e61b344ef87b10dbb1b7447bc8f715791b7643e85970dba2a7a536ca2d1549277e5738aed0fb6277a51cc4ed20ba116c00a8581206d26fe47f88ef167618f447f8b2100460cfc55e8897077e292447b48ed91da391c27648f7a11e3642477c89d242e496c72380148dbb) (ReplayFast.packedGroup 6 0x14403d804f00a604d475a824711aa1abc309939a8d0f091c03b807900a201ec0278053026a3ad453788171fd5197e123807700f2014403d804f00a604d475a8e67225e295a123c687041629cc1d88a7b048e29bc32f8a7704e23ddc3fa880519591a1e53d824714de197c90f8a768cbf082c53983b110a6294c1238a6f14f6028c04f80a1050209341a593d708de1004204843d14ae0e5c1cf88a50bd60ee48bd8132848f091c6108a76848f29ec1058a73014a227447d83b127ae10046bc88ca8417405c32f412d869a32644ce8127025a081c137882d25ba02641888d8f07ea229c0d1801c826b3584529813514e6082c481885314ed082e09a865f14e504d66b08a5316d204d444488870146027c052820b14de3f94781821b10ae215414093d70fa22034408824d08061d743c78a7b14ae121459d420b9ac2294c5b482470f22082c3438e7c841735845298b69041639f653b8ba988324f5a105cd6104e204d410582470f22221c75387551106241c50942479ac2294c09a805100f6014c03c804f00ee09c4a10833b14ee2ea410582469ac30d2c09a4b69826a0e8c1a58a52826b04d45b48a72826b04d410d8f03074235841d78a4a96d304d410d83b11e0529c680b8a7294cf1e5473e8da510b63eb209ac13514a629c453b833b14ce04d45298a7114ee30845378b691db138967088f569843028c05287d510ad29c609a8a5314e229cc1d586870f2a3f92343c68714de2ea61d5805100f6014c03c804f00ee3dcca1082271e051a1e1d58fe50e4e1a1a538ca710c7629da538c13514a6214e20c83a327ad04d609a8a73173e197e53788471aee3faa1c2c09f01420ed409e413587620e140688135013e028409e8a4b100a197a1c2c38514960ed442949438e4e2e021c2c3b127ae10041dc8384826b0ec444680a3013e028442980d10c9a297c1408943149629147b78134928709343268d0b14bd214e1c1880588024f5a3dfc125115d1a1e05180a51e06086c40287588c9b186430a8a5b01ee292a2ddca2f0dea28aa2afc6bb0d6e2b8a206cb191eda0ce21edd34f019d0ea67da824f1872157c262428f851e1a0433f892e851f22cc457841d0fde24ba0e1c07522c23082008c909002102de0e087f926dd001e207833f0e6e29c405b821b1e562c5c0038aab1f7e431c1b48b0501a2070c7718a3d15c1070e39b8a711e562c5c003840f067e3efc1b480b7155608747638a4700520a3c85988b30a6a24744db83a90d0e03640e1400794e21cdc7958b1706ba09c41ed936d000d0f9e24c85e487b729c47958737162e103c1ae88b326da1032003c33f051e02dc014840f116642cc29a8b9910fa163416a83690b763cfc1ed8007144d0f6e05b90b305aa103c459853500520a3c326885286db06148ec41c3804e1a0c79240b7867e103c1b680271afe0a3c85988b30a6a066c05b83db123a25444a18ba9075a21f43df83e107ce070c0598e2502d52ea65388737162e103c85987d1175235fc1d0844307462e8c55392ef16110f6e3f190b2816f0f6c19f840f06da22cc8598d7f0e6e0a3c3f180b70b7616340cd86770a6a0344013891d128603941d68edb15b9389688080e497533e3c39b8c7b161d193620788b30d0242cc29a828f067e19347124a71881e000c5388ba91ed3251c7a1caf51a5f440456d4ba9867e29c469783a71752103c459840d051e42cc29a8b8905aa16d479f8f8f14760ea2712cb9910f934be53888ab0e6e0d749754c7d8fca2b5a1d4c28f081e42cc459868118fa0b02003d0b30b6a1f8c2078c91116619dc29a828f067e2ea45c48369081a3cfc06882c11d5a177c4ae863518fa001c50b83a9045931f629a828f081e0cfc63e864d10f929c648080030e6e0cfc5388d2f074a3d0c548882f1c4934be20788b300061cdc5388e292166049433b87d1067e2e241b4821b01a23b647e98d2e9e872404476887f00060e8c1d28aa7152216cc712d2251a5d29c6712840f116642cc29a8901051e0cfc1d38c7b10fa2ea41b4840d083e07fc389892b174a1c8c3df812507c20f9c21e80b3122a28dc417879114e131f639287e318f9389620788b3216614d40018737051e0cfc7128e29074e31ec5d48369081a0b542dd8f3f1256289c3264e25881e22cc33b89010b6a3894366861d17aa1c2c0e8914d1fa5389600187371c4a103c45990b30a6a0a3c19f83a718f62ea420682d51e7e24ac2cb8a2b0c99389657b859715d537763148ddc9a5f2bdc6978aea965f28fc5028b2e9c3b21fc4784d2f9ed22c2263ecead0f7e31f2326c64d1d7207ec9784c7d9d060f9a5ccc2d523ee38925abd10115c11d26264918c8e6f3cac320c4e706f111b6442874887b70494859428f851e29cc1ed84e714f50f6e05180a1081e110c236428f87b60a3c85943db87b6296c3208fc914c51906320859714be0f6c52d840f067e0e9c63183690cee489a320d0b3067e21f438983db14b61f4432083db14b612dc5ab464187562e6452743db9a5e16d433d8a630e6e29cc05483db01be515452543db8b6a02a403d807900ee014c0278051081e0cfc1b4836d07420f6c5258641172a50841138bed149d0f6e20783da8e6f19ec531840f067e0dc452587370b1e385c52f473798fa293c19f840f0cf60dc452590b30fa22234531887d1e8603641b6821b0e6e))) (q (q (ReplayFast.packedGroup 6 0x18646058a2f0c621a342fc813902761abc06881e519da1c22084c07f1456294c51b87a304ca1e2c65c878d0e5a203408488c5276d04262fd8a3f00fa294c51b803900824d3c7088a17147618646458c8f0932437c517407f94a628dc3d1826500fa2e9c269846307bd01f62fd8a3f14a628dc513810900fa286c1d58a1707660b3403f8a1f04ca2eb48fa811f0f2647743658e112455118e65c88fc875701f450d8a270bf628fc5298a370c2e51d2166c5fb28ea28fa140ce1123bd01f651385fb147e51d42fd8a3f14a628dc03e83b50756285c87b8a1e80fb289c5298a37007600dc13f821b00fa287c7f6807f142e338451d8f7314862e3c70b8a2e80ff17ec51f80370072186c7fe407d8212291c03e8a23006e00ec5298a3719c2110c51d88d711b2203435785ee80fb013c01b803b04fe086c14082cd0bce04245238a270bf6294c51b807f00fa00e44e68a630b4e291450b81390276037406891051486118c23388d9116222cc88085350a7d298e5298a37007600dc21e844f08a2005467084db1476384465d838722be2f7c3084109821228ac52fca5314ae28da52dc4d30e4e3d5c3ca88390f1639846eb4a578d9a134c59883fb23b6457c08f8e189337294c3d18a368f27134c3d18b271661185e3d18b368213179c51385fb147e185408445fb94a628dc3cf863d1a52290c2fd8b831476295c5298a370bf6139c523879f0f263f246d2880d0b7517ee3c98a2b09ce291c5298a370c7a00e401e8a270b1e04242fd86170d66285c517899b0532287c5118a6b1de23d2a3c9ca53146e3bbc5298a37121224143138a3b14861e7c3c98a5794662cd46158a1e8f27294c51b87270f262f92529c71d257d237636f88dc949f1b2c77b4a4b877a30a24e7c7f71c01226e3948c64801f08fc007875e8f673cd411e8c5886c302a431989051b6d04d61a58384813f2214395872918cd01ee3cd89cf189621fc1868bf080f30d2c13291f5076e2eb47e391b306fd01de04b8d8e80a72bd44818af680a31a0c736404f80a2013c029807700f201ec04f8a7314a63ad453e8a77026a298c1b080a91f921ecc52d4135813e29cc31e81348f67027c5384135813e29cc2738a7b1136027c5398135149e1ecc525489b813e29cc2738a7b14fa29dc03b807900a201ec027805314a63ad409a8a4f077e503c44d94211212295a525ca6f1496297c03b807900a201ec027805314a63c8c75a4a7d813e29cc09a8365149d292e09a8a4f013e29cc1df8a4a94b7508452bd03114dd294e09a8a4f013e32bc5394a4b826a293c04f8bb914e5277e407884c933b187c25b90fd1bc52636442915f040e1d62326cb210bc612e42588de5275d091e44e88fb1426239a0adc1f10e21029645289010f06365441a89de814743f458e40a191f632d204fc15b014602840528a530c9a4f5c2378403087a295c1a9898d026a293c04f80a1072e0e7c1de8246931b26744c68a6e933b01dc03c805100f6013c0298135149e099475a824d014a294c0ad8ba914ee241c6178c9714f5263603b807900a201ec0278053026a293c1328eb5049a2d1a402c39720260e7a326c15b026a293c4028a5f0c3218545258a5b077a26340c2864d14e926364028a5f0c2a296c30980a514a6056c05180a127ae11bc5d48401080610f453b8a570d422284467835307ee0fe43bbc2e10eed201630980a502b62014525861b14b616847768e27002a263452b8353089e294c9eb8ba9080229dc5b788a122a926360528a5302b6100c9eb480582b604d452783bd022e30a48af8cc91dee1b2c00a864d2439091e080944e814b04d452783b7048e0294402482d899e3184303823122bd20165258247069604d452783b702b6027c050813d01a20dfc0ad880490470edc3d78822848f04d4527815b0c26091c525861b0c32296c52f806d1c4e3bb400a91e50c9b10f499c4247869604d4527864d048d0e1632f83848c9b04d452784a7876e23a21b6c6871efa436a0adc15b0766292a0adc36d074202941d38a52814b04d4527834b014601ec03c807700a6013c0528051094e221432f815b0c7e1a1ca10864d009629f4074848913191a1e3d790c08cbf335c1188184894f04d4527834b070a056c06888e914be296c2c780a300f601e403b8053009e0294028863f0096171c24c84a72842197c326c7b50c99197e028805300ee01e403d804f026a293c31f804b094e508405180a51f26193688f8a6e894f1ebc72f823f236e1d7a0adca5b026a293c4748a5f254208ec118863f009634ac0ad807502024d3c2c384a709fa17c625e91c8870b03dc66b823b23b10db61d08135149e0ecc1d38a4b14a60d2c474824794be18543268a5b19ae08c411d836c841703c42548c78826b082c53983b1048e01dc03c805100f6013c02981351d6a2084051809f048e1a1c32f8a770502093446b8385149610f42218ba914ae294c1a683b9072d0e1603b807900a201ec0278053026a3ad41058a73048e0e1446a809f0142186409d85f1194d0e16123820b14e61a1c32f8a7711ae10f4051809f0502093452f882d14b62674525861b070926766858ba914a50e16051809f041629cc140824d01420e1409d80df0202294c1a5839e905b027c1058a73048e297c46a86af0142188c0368a4b105a04ec08088538c3a182a416c07700f2) (ReplayFast.packedGroup 6 0x1e6c41886049d27433c5ed4e918ff62342746c4670ffa2f6a744c2af055a2ee2741c8832296074c0e883988f430efc3d089a48a7f18cc4848c1e86ab0d5429f4d4b81e204748414565889e3d82280c4b70a0214142b28d4b1d764572700c9a111f9267625b8a291ef61eac75d85e521fa38023d9c7af1f4a26745f987b29cff06142f146df8dbe4502658c729269e32c273ec34b1b15262e1e1898a9cf333846664e6d88a645642f549d1811e177a285c0f70a16454c0c2497393a225cc0c24b27964e25c24dac9b515c939862d091829cbb12cc6f24e538bca178462c924f0309197e444865e9ca326044b84e19901a505270ac08712fa0cb2700c14f009937fe078838f019d378e037916705c6281a6ebc4bd27bd271622c89c49b6f018c2f14da582c62ee26cbc0f90c5e4a2403a4a11910a28440c24d81847e1ebc79a4d7992663fc26b0c6a92045350e3d38f349a574eec55f4cf98c0e452c9b34107820e266a676c61d15d9001600282c9902e0f5446a40059652301c5da81cb123e26a44b88817057e043c45888af033a0b242938647121a00142884c07902e301c4274ce19aee3c1266bc7290e5603a2664c3b70f5e3df43434c6786a6319c00a49cf847e0edc4e79070995b2a2c30c8ae4994314c463b4c9985a631de0ce8a1a8c43168c70a94410c410e761ce801f02fe0254453835318cf114450c4a39829205042f0465b960a175c586439d8b46229c1ad80971d9a078432d8f6b0a3201c40bf8a3913d6083c7b38dff03be178c2ed8c6706ee0e72633c6391a05312e7288b14985733fc4f54c298b461b1431a866b0ac61c22610c7e30fc223f260ac915031d30064cd88fc97fb24cc47e4bf18fa225325f3caa320622a82147c2970d66397457a404f809e0a3a597c04f165d2e660278b98806f013c01b8e8c978700dc0278bc297cb013c93040e3806e013c0714103806e013c08149c1809e27025efc037009e43925dec037009e2ff2077c04f006e03ba36bc037009e1b5a5dcc04f006e44225d4c04f006e3c5a2b0c04f006e1582489c04f006e244a5b4c037009e4e024c3c037009e261a139c04f04e52d260278f908113013c044449d809e00dc24e4b45809e00dc8d64199809e00dc0cc4b3b809e00dc7484b37806e013c83a49b3809e26ca493c04f006e249a596c04f25092c9e01b946494fb013c01b906094f700dc6004a77809e3afa160c04f058129ce0278d8094e300dc02793e094df00dc73c455b806e013c2ad4a63806e328206bc04f006e035a4dcc04f1371297e01b804f270524f602780371279294e01b804f26d1294601b804f1d05291e02780371ea50e2601b8388948700dc0278f388897013c01b844a8847013c2114191806e013c0c84a3f806e3ae251dc0371ea900ce01b804f006516f601b804f0b792196027803710c91bc601b86f0946f013c73f4a33809e3d3a517c04f206528ae01b8f12944f00dc75e440b809e00dc2054a23809e00dc60a4a1f809e00dc7444a1b809e3cfa24dc037009e126a006c0370019244601b8910942f013c01b8e92939b00dc0278e9e922b00dc48a499b806e2d124b8c037009e2cb20c7c037009e063a499c04f006e24ca48fc037009e247a496c037009e24b2043c037009e021a48ec04f123924be027892e80c3013c030492b809e24aa486c04f169123f60278c7690d3013c7554853806e24322fdcaa3154240c45524349806e0d222fcc8371b0917be31f905a8b772ddc386453f873625c41cb4467a2c218c46cb4463a2c23f4a22ac869072d0f7e5668ac325b62b021d5d07925b904261a881088277471403a410981d20dfa03fd16515d101f657a867b15b500f657690bb15bd00ee1a888890c7203dc6a140398d961b3c00a403780fa17ec51f803d111200dc1d883a70766286c50f865f142d00de5298a3700fa00f40c2826b0bf628fc03688850072291c01d803700fe186450b8a51147604246708a1a82131e8c02583bd27a901fe03e803d0bf628fc036858d1fb500f601c8a4714a628dc03e85fb147e00f450b807f07420ec41d38a1b143e09941a58643177a484c8ea8231002a4d3c4cd845480ff00f450b8039148e294c51b807d0c6a48b40848a1b04ca0ef43d18c8106ae0e5a01ec039148e000c517803d1456165c2fd8a3f0c323f6a01ec03914be291a01cc07d0bf628fc01c8a2b00da01f430e8e2714a628dc2698cbf174e3bb4357801504da2354406878f1ca623f201cc5fb147e00f450d83b100fa00dc01c807f0276042450b8fdb0b2e04e451780d10c623fda09dc07d00723f246478a2e80ff17ec51f803d14360ec45298a3700fa184c30c8a1700fe203408487270f2a48b425b8c7319f20612084c07d007600dc7f6827f143e086c321407f8bf628fc30c8a170bce0ec403e807f1fda16ec7cd8a1e80ff17ec51f8619142e184c03e8a53146e3eb435187d10382333451d403d807a01fc2f38a53146e5054406807d1f9216ea03fc5fb147e294c51b872704ca1e5c6d8807d145601b45f3903d071a4634429403d9466294c51b82650f460d5c03f810909a2133409d803d142e0ef4683934f059b1cbc7e3403d945617ec51f807d006e00e401e83b30c3218c46f88139145e03447fb413b80fe28ac5298a3706ae17ec51f807d006e00e401e93b721ea10f41d083bd142e)) (q (ReplayFast.packedGroup 6 0x3d47294c298f4e12dc318858b22c2028c84642a7854e45dc00a4c1d8a1219e43284bff9496457a4b3cd1121f22e1237ec61f24c91696319940f09ce28a44b391c10df90bfe4828bff05fe18cc2d24c038d0230822d2cfcd0b492ffe3d28ad917fe05a43d28c03202e2b6a601c7a525212ffe3d288ab09ce405c4334bed984640744994bd98e5e1cb407494888fdb0ca43f64bc19866323a536c0731c15266600a86cb206d05760f8811302b91e962da84e70c7a26643d28c03137d266680b84e71332008c1bc8a6d12692dd60118f4b06f1266627388ab0b6a266480b863d16ea0a64029867b1926139c1bc85b505322efe029863b16f32ac459a8ae48c771acc31d4b7597b20f1a4ccd0170c7a300c45585b51206139c87588ab220624160928b32920718f42738bd91a0a0f1a2e4c02b004e172244bc8a50def365488986e10ded1ede8bc86e089b74b0c26d915f070e184231dcd7711a918ae06f80e28bab3f9c5ef436590fa1f143e38345055b143c28482ad18010d861df89050c7a225c1d08d290f6e1eac273863b06c20d941bc890317fe2efc73d8d770c562a9454b8aa115463d2c0118bc11a0217541a0834324121f4c164850f1e4624444cc8b4d898a1da2315c63d077e2ffc69487b7120a139c1bc8ccf12062ffc3158ab90c7a18ec5838d290f562bfc66087d119b918ae31e8bff1a521eac273837912064b3427383790c7a34a43db89031bee139c1bc881113e633021dfd017169a18ac60183be8bab1c5443e43bf969a175487585d509ce0f1c55e83bf16062aa498c8b0a969b17545a6829909ce2fb41e38f74969b2bb427383651632350437a4b3d894219e46634a6b98462ebc4b848bb917607b22ead0170ba9293652188fc93b3247c4d8438987121d02376ccbf19fa1e7c37648bb925a255a2eac9d9117600fc2ea49d98c6629ac45dc4e7077e2c0c58c8b0b11762c441b28d31187627647918aec93b3139c58c86371a6212f49bf8936933b15f403089b091770efc5f68803183a0eec7e848a38ae20e6c0f08c34912745842f245d59fa20efe2ea87270f563b4c8e083bf0c6e299c25b8808877f3b4c1df84e7202e26fa2eac7ab09ce3b4c31e83bf23821bf444945a58c6e26722afd0db21051376103826e869f229404a8457143105b61a7816c890f1fdc9c4443392de25c2117c1a51f9d075606c80e1180105f6452817c834722fc46186a1035e0bb403a88a30a861c1c0ea85470bb616948f9870703aa06bc03a80f7029610cc665912316ea392a033c06703462f1c350861317b62cf446788811142176c24c92b9259608bc5748a0315e908be6458ae513de2bc20d1c067178e1a8430987d1034622ec483848721be31e42ed88850b1a01b40c285a51b72175407b822f160a2afc38b90a1155621f4025811919a209741de90dc845f08bc8088eeb11a908be2ea80f70b6a184c2af9283009609741de90dd045e4e3c6688075219a4aac6658c5709b9157e594855f0d663d647948b791c651b1e135843d271d175630c905f15122a547f486f4890f12a42a385d50932068c48388bb0fa2019c5e386131b721b1c4038d1701d60b9c17582e1169a121c7ae92b9259629344ec80f10431121e07586a1111a36241ad81871b1e1b142438c290cd6052c83480310a052d362548499120e2f1c350857909de160427886f31b0e19ac5a68d8906b6061a5a6d2b92596293415192831c664cfc42b4a4d9c66310c55a49d98e261cbc39e901117f5068e3e88067178e1a843098cb7119a21fc44088831142176c24c81a313b213bc2c084df1e0e39ec965873d24be3a6a4ecc6c70c261c443838d7b029a04fc6d083988d8f32b4645905e8347162c7f08b4e80cf019c0d78be117e61b1c30988810b4601b40c285cd0baa276468185d315662afc6d48f1f0de9019e350861300ce2f84440806d119e18645f980f5014629fa033c1a317c21a843638885110201b42ea875d200a18643e88bf301ea2a54033905e83471b1c3508be11102222403681850b9a233c802861904122fcc07a81a315022a541fe8b4d1505174e72980d1110a22042e9875d19be233a006c00d149937463548c590d2e22848d281871b11027e25b809f24a933de44285de99df0ef49a7839a996324bc4be47ad89a2160c281477588320dbc82180d10e82126477e457f91420ff2153c04b077a15fc03a8dcf09520a9412e934f19ed0a9615282e3054d15fe259857f0a0919261a68629022e169c1dc8d0b0c1e37443ba837d0c9208e43d6474d88361d344584c559b5e2da25cac7b51f2519063cd882f00f647e21b2cc5506f20d9454f8641278a2bc23d6c34d06fe0df45a5918500ee03f40d1801b003a03a2029cb951566014c3d68af8972b2e5462ad01715e92e563208af106ca3f7454f4053911a2e5402947ad8c821eb45784bf7903a25c25cac84706ca2a7c3208af11aee4c1a1b2c3650c7a2e54273837915f21904578903121322bd25caca6b15e52026a1287570a0a31544044641972a19025d9c72b0e4e32c25caccef02d22fdc469804d172a1bf648489bf0f5618dc25b85010a0a1bf480f4b9582d22fdc48488d3137e3eb43e88633172a2ecc57c83bb16662aca75dca2521d92fa64788be913893ae60c78eab92ca0952086c1f1021a055a74fc56111f9181678d8cbf174e) (ReplayFast.packedGroup 6 0x366c5b18af88d7f380457d84ed11c609b46398d6d1c022bec276826d15ea2fd457186af15e234cc47d8af925a22b141a9839f020217d443d92c519e61afa699ce0115f613b44718e4711de366c9f18af8963b18c46998b1c9ceb0ee44ed80fd2209370e8fa8ab297eb1abc3668afb17ea370a729c3531b1e382e11783fe97eb1b3457d86af11aa20845fa4e018d5e370e7ac88d49adb35b422c8dc29bef162c3d388729b8735b43578afb089e36566788ac49adb10f435784ed11b22bea049c05315ee0e841c083b1074e2be454f8ab308520df410d823f0125238e2ba8d95101a27d44718db315f61b342768ae3106e20ec57a8af31b862be43ea8d6c9b872bd46e18af11bee031c5624df78fa6333454f816b23ca2aca6e1d1e114c236de559816b15893596946887f1ac9238e4718afb1b6720349bf4da98b9a2f826cac31b22ad166e2cd887c9a8b20ac49e4d1783963326180893c9967162c3d3886a8f972bc438b87d319160da439f849901ae39d456a45278f8e1f2c39185270ab238042884c798fde2432634c231153d2fd60418af294ef12f43b78af294e34a3c48c88b891d3065c50d485381ee18d4637438190a60e044748ad4937b06145fa89d092a308c41bd81850bbd23a60298af707620ecc54f8135151122e67f3893314ed0e0645583810b6a214c1d0805315ee0ec41d98a9f151235145718dc30c2a23a445c8af091d308fc86d875118f20344764875c8703214c1d0805315ee0d344de88e915e208fc1c083b319922a22474c05315ee254442989bd074223a445cc8b9172a2bd24dec05315ee0ec454f495187662a22429c05315ee0e9c55942a78c721ed4153436d8f5e0db237bc3cb15f6366c48086f68d7f1f944fa8c5f0e2e19a443e85b918ed06e61a98a9f15aa25e406c83bd22fe387c5718af3102e214c3b5934d0371036e06880db01c22a2456a8185196515ee11783f6818f228447d9123018e23c441d84ec82d7014c57b83cb0d7e001c63d8af902d610f42209279087e2bec8c388fb237e23b44788ae309da29c441d832b15e6346c5a384c3037307e475c416b8806014c57b83a708d60cfc1b481930d7e3dfc23490fb18f627d41f08ce903f606e405982f302d6253c4a8895d123a24b4116857b10264e1235fc4030796014c57b83a715ea31a457d9279126a33c460b846b08d2445417c892d137a365435f4c6995ea0f2c63486cd1b2a2b8a634caf5000e2d6457c4a71879629c46ca8af494e30f2c93c8afb08060cfc0298af7074e27d46d482711daa345c7548af9113a23ec63d8ea108e231a410e81930fa216643eb8d4714e22b526d4c3cb24f22bec201833f00a62bdc1d389f506d22d8c57c889d11f631ec238819318d21f5c3e88b991a8e465456a4d9d90aa213c16a852f121936566ca8d9d1b4f014c57b83a7158a0cfc201836915f649e435e846908d633a40c98a3b01663d026cecac5000e2be43578b589b2b2b140038af919e2353c57d4b59a2522d644e24d4580a62bdc1d083b111d22a7a6a0c02518bd22e60298af71172009469348b980a62bdc3f28ae3117a2b1430a88b9168201444fa8a9f131e23f445884191566014c57b8d2915f648e46d7928f126534a64528d2891731a1484988b89a530d344698453076e40fc1cb8dbd09da093462488f5101a1dac2eb87130d0e2cfa68bc40900a62bdc01288b298932c340018af2967f2bc40018b0494cf04ac8e68bfc938f457c30849179c22451a42ec5cf248520263ca84b7189208e42e794430e4e309c8b993ff0bc650ac6a2808e8b9f173c87e84b728861e5459f8889122e202453388930c720f22404c889122e173c3ca90fd167e217402688090c6e0f22404c4b70f2a1c9c729880890bb173c25b94430f2a1c9c613863922e617922e7d0fd096e510c3ca8c49167e090c6398db311121c9c61385cf10ba271c9c789c52455271e44487950e4e309c87e84b72886312459f824318e6173c42e8917030a220468193ff1b4e0f2242ec4b70382217407a908c922f1e543938ec5096e510c3ca8c490e4e309c132826b0486061463a915d0c72013448b80f9011e271c03a49179b6e245a682c3931f8d34063ca872709a6457c08f811d0956367424b4cfd8e56438266fd26b25f933760ef8f4493a306144e8444d810e11321b2c87d068e0d92668c1cd102a25c2667c71518720c0c75c409f838218e404f4cc1938a23c265bc7f51ee61e4412091d698072a7c0018aaa9097212c36b81bd88d206f423848ad95aa31ac0298af715aa186c06f89f50b8e22b423c835f128d22b606f861b0b8a1a1434183ad21a224ac4c988fd115a0da481281fd133522b630d80df075a171434185c706be21f407d84a485ef300c49982f10fc619ec4fa87d500fa22b433b8b691dbe24042768c9308d60bdc2384c9383ca4912601cc030cf61a144fa8c20980727b46018ad48107189464940699e922b4a012c3b1065600942968cad010611a489588ad121a333469a89ad00d1020e1d8832b195a020c69b4cad883a4e2a041c3b10a5a0cac0128cad010606f423888ad0e9d14b63f5852c804b00940148282995b0c14409893319e623f2424c8490aaa22c4499841b11f9324e269879b197216ac8af92bc98f3335c9204c4385fe0d8261dc7a7096e18c42c58c290a0a08f40264c3397e6)))) (q (q (q (ReplayFast.packedGroup 6 0x4a3c53d41b987022acc1bd88fb15f649e422384450146014c57b82f715c6024c21e8615168227d4578933510b206e44b8909308be243485b885687030dec47d8afb24f2228422384450146014c57b82f715c610f442384290702233c3e884bb15e647d454f8f59199912ee3e880a300a62bdc17b8ae30c2a2d0440b8859109a24cc85b8ff08703228433b8c4f217603443be409380a62bdc17b884707020e9c57c8ab311f60d2c57d809324f10dee21e805315ee0bdc423803b06f60e041d38af915660d2c049927914f90dee1bd8af909761bdc627842b085e36da37bc37b15f210f401d86f714fb2bec8c388f08def12ec56a837b15f2028c0298af705ee2b8c21e8615168227d4222844724f2468421491a515e22acc2909335037200de77f873b0dee1f2c85d8ef9006e29f239dcc0f01c21cec5a241b980a62bdc05182f715c64cd430a8b410b6a27d442c90451266063c11082270372174a25dc37b15f210f401d8e6909752b561bd8af905ee10f401d840108be12ec4799377101a37ea25dc43d05ee211c57d927906a622841fb8e0d05563d645b98af086f7028c17b843d007627d41bd841b08be12ec3ea868315aa203440988f314a62bea56ac84f05ed12ee62f82f686f7251c17bc05315ee028c2da803b15ea12ec1c08ad515f624040528ac508120dec5718b410c2a22c45e98be908d610f422088f305ee20bc579871d12352fa657a84bb15aa2bec0528ac517a6240433b803b19250dee57a8ad506f612ea56acaf515aa179c0418af30e3a1eec5d1827b10562eee223893c95ab12ec0298af7014627d4571928f1b5e29966368b6891c72ffc77b4803934e20069478c548d7f049445e44bb95f21afc25d47cb8b8209d44dc46f78b861d0411489b88d7f014c57a86bf15ed12ee57a8907185e2bec25d8e6724f1174e30a90bb04ea171c298849f11fa24541a18ee08a17162c312903689772bd44838c2f15f612ec571850b17462bca285c08315e912ee57a8907185e2bec46b88290146014c57b8af50c2a42d44838c2f15f636bc46b880d182e27d449984bb251a399c43f8ac510422bcc2d98a9f196e2bc416c8c9b11f912ee57a8907185e2bec46c8ab31cce369a236c71715e10dee2c58afb1202189437b8ddf1a722b12166d06f09721d7411c837b1cfd04fe31a83b90a15028e1668af315aa238c57a80a315e21c5409f846d0d42351c57d8ed100a62bdc57887d315f60b244078ac5114226244678ab3260e10048d283a70f96408c46a85d7180e0d0457186bd1d7111b625d8af8827f1f4457a86310076200c6dc880f0d42082c23688071ba612cc2ed85e5199a061454f825d232207d41de813f073511b617682e11ad62bec2369279176911b645083f7087a2ed2051c2cd15e6238c57a8ad508da1f44051880105da0b8457c800515f62d8c71d8ac481472b5416688e315ea11b43e88af30c6245840518eb1153d11b625b805315ee18c423691610146283c2f28a9f110a061406883b10eba086c11c8ab30ba62eec57c446d896e2bcc318805315ee288454f83b114ca2fa43ae88870e561ca423692dd1d52420a5f4c631043608dc120818515662f847998af901a22eea532ca21153e309c4428be11d962be2510c7af201d238e1668af315aa238c57887a7096e1c742c5863109f612f401d8769194e203457d89011bee32cc17389fe91c700ec56a860915f20b34579871509771ccc4fa87bf1ac632443348c98859b2b5401d885d15e20b34304879b15f212ec7178c911666100403c8ab289770b3401d8ad50c122be442e8af104922bec4d3805315ee2bc44fa84bb0f7e32446508e32859b2b5442e8af115ea238c5f482cd153e2bd44e9cf59260d0b3631886a104161e8c13289d3158a05ac5598d3323ea0edc16649d384ca1e8c31886a1041600ec4e991a51ba612cc2c391911bb247ca4e9c7a317ea228401d86a11442274c4674a2184ca1e8c318820b012e1604a368db10e12430c677914b19ed274e13287a30c62082c42e803b1b1e274c1708a21289229946e9880694cb46444ea831314c92fd6214807897d3234c0298af510ba2bc401d8cbf15c618c44fa8af912161f9459a8d27156619dc1a58d330e161c1c96880590e5e09ac2c08ac50e9e464463492b491c700ec4fa8afb0cba2be45b187e5158a472c229880d199a2a7c4938dc28cbb461c47d8be88c8316fc2a7cb6715f509262c589010c8100ee35788e317ea00ec2a78afb0cba36545798d9b15e21e6c2c580531af62b8c6b689a719e236bc5d78ac506a6380456a86312186391c2b88249002a36ec1cf8399276e076c75481851bfd3aa6075808f0791391e578805315ee393c25d90189c03014c57b8ae313ea2d0430a80ab14cd366e0298af715c6217456a8dd725b536562a790a515f534ce0c2922313a1277e434910f1d711afe1d083b1074e0ecc54f8ab3172a2a2232ecaf90a9e2bec01d86af1cce36522a7c03b12021b4c3688c2f0cba2be4562803b11c622f43e88cb3024900ee5fa8ae31ada014c57b8e0115f613b42a786130c2a186456a8a8913be2acc01d86be93bf380457d8af51ada05ac56280c713462be235fd1e501ee4a841dc8d8b05d20e5c285808a8a9f380457d84ed15ea238c35f8af31a6623ec57c89f50faa277c15f854f208d34ce57d8e4711de) (ReplayFast.packedGroup 6 0x157c433448d8f4a24245c88c1f05fe2aba14cc2990b360efc1bc87a51c0a12322eac9ef15b512363d28379202e123210ec21d122105a62cd909902d20efc3d284e7195e219a2cdc8ab06c1157e3cf941d18a1153e19f816507c5148e0118acc89770de458b449b8a1e14246004495874e3e2a236c81527dd11862f1864d09721d54990442d94660d0c2cd43fb84aa08040058c86879b09c41e48ee887030d2c6f28b611aad0dee1dc834b1bca2d844f143738f4e21ba17bc26b146a457c5f780e883cb187c79941c78e561c9c66b934f0772157a0dcc99112e1061e43b87390b8d05ae394921082630d0c48a40b18ed61dc438f84c481471f8c9de40938fc63eea029c6ab1ba100ee0d2801a806f076c1a740358126014c57b82f7014600d4559816b158a00dc42385b50076114c0638af9083202c44718a8912f241fc456409380a62bdc17b80a3006a2acc1d3816b158a00dc2da803b15f604c45798817012606e40e381e5151225e408083cc8263061c098805315ee028c01a8ab3074e00dc01d89f507f62cc426981170b1a457c5448c711f9632e429887cb0f2a2bc2049c187006e189457d813100a62bdc17b80a3006a2acc0b58ac5007627d440b81b91512024c3b484bd0c0e16346388fcb0cee14c438489b90af246f2049c05315ee00ec01b82f7006a2acc0b58ac501462bec40b81c703722a2430d887901262ed20e3c62506a63024307860b097a457c3b891b90a4506e631283531dee045c8af8c090c1e46e425e8495073d061e01b862500a62bdc17b8035156605ac562835315f6028c1d385e700763b8443c9239030e079c0f58bdf151210f408b839f07f6183c1268a76830f0bdc0298af7014600d455983a715f63b8491c8879082e00dc2f3803b08d611c4223832b153e1e4c5798d4519e904c617b803513462aca049c05315ee028c01a8ab3074e00dc2da8101022e2a244bc846106e100d60298af701262a7c17b80351a822be2058c05315ee0bdc6a08a9e806b028c0498a9f05ee00dc2da803b030e2bec09884290c9206e45788035038e2bcc40b8ccd0fa226243538c4f0df60904058876c838f06e45788187014616d40498037153e04c401d84290c92228457d834b05ee211c8cb897f04723d644628e748373024c54f818715f60bdc42389d2830f024c54f82f70076234c8f0865d15e23acc5794131958a014c57b83b105ee0cac01b85e715f649e42ea80dba22a11ba049c037014616d401d8093047e0d2c1db88e318c239645e8409385ee2bc43e9809315e62bc438a8037014616d401d88e31a7e0edc1a592e518c209345348261224a3822058c03705ee00ec44291350c0d024e01b803b0f2500de01b818715e100de01b8c9b014500de0c38af10e2e014c57b80a315c6024c57c80db1566061c01b83b1153e0ecc54481c701621f44578803b0e7e086c9b591b70c7e230c2a18706806f02c43e8805315ee028c5718615030e2bc404980db156600dc4fa90b503722a7c09883730e7e086c87c89b9193e42ea1b9c18708d906e60298af701462b8c30a82f7030e2d0405887d110b200dc85a8af113ea34d438b873f21f22672098c0db076e2aca058c1b900a62bdc0518ae30c2a0bdc0c38af101b6024c57c803713ea42d41b98677189e4bdc85d82c3093e2434495895512820dec54f832b08de02c406a813100660a0a1bdc09315f2036c5598ded189d0dce0298af701462b8c30a82f7006e42d40498af901b62acc4fa85bf13122bec56290bd1fce36bc59341b980a62bdc0518ae301262be406d8ab307620ecc54f8a890372071e33b8c4f217610bc068898a83730bdc0498af9006e19020c3c0db1566024c57c91e115f600dc5b382f681b7024c57c803700a62bdc0518ae30c2a2d0417b89f5074e05ac56288a1216a061c0dc8af101b6298435287ff11f6233c57d8401217a11ac234855b0d7a06ec2fa41b9830e014c57b83a7014600dc17b8ae30c2a42d404989f5266a26e497b8865121d061e0298af701460bdc57186150a4242dc06d8af11fae1f9c2508a9f109a424439e880d15e61c4c23d40db85ee05ac562809315f2469445080371c1a23ec2a7409380a62bdc05182f7006e211c2da8b6718be268c4a38afb004a2acc1b98d29153d00de0298af701462b8c17b80bd006e2be40498323060a34da05ec1c70396336a049c03715f20bdc1bd884700a6242c5b188d301462bdc571861516821f5442c844c806f028c0298af705ee2b8c1bd843d0c2a211c2da89f511f62bec222844724f222841a983811566024c01b86770d4e313c35288c10e021bec97b90bb1df20b0c82681870932036c4bc8fcf1eb22cac94788e7153e126c7da8af281270e04559837b11f62bec22384451156028c0298af705ee2b8c0498615168227d457881b9266a1f9c39d890d137225144b88ce51df202f201bc38115660dec47d8afb24f222ac051805315ee0bdc57180930c2a2d044fa84bb0802230c21591a5085a148437b8af103724cd401b46f791422b8c37b879512851bde399852115660bdc01d8af3102e4ca437b832b1f6a3a74238857903ca1c2405189f50c7e2a2482c917d14dd1bde55980a30b6a2a7c25a85870f5e44744bc863f22b512ee1bd88fb15f649e445084470146014c57b82f715c6185442388cf0fa206e45f98f590316)) (q (ReplayFast.packedGroup 6 0xaf40378fce825b114c1a988a50006050c15d812c8287496401d412d8006229405281431c5a052408f812d0b9e47ba0a4c3530006114c0938d1302860ee44528e2d09da472c052820905721cac00a8121148217fc0a491f320de05a42a285490eb905262f580fd02d9050e45284ed23960ae41a9800308a6049c68981cf0226050c0a482150029073e00880a504120ae41a9800308a6049c68983c90e561ebc70381828367000c01a902b0cf601f43ea92b682e3114c1a988a5000605c40e791cb036600ec15d84ec83670d4c22981b3073e093414c826d1616029450a4299839e0a4e27691ca8367114c1a988a500060a640088101039e472c3578171162a114c1a988a5000602647298311056e344c0d98bc926f63f3c0d386cd15da454466d8149072a2b7a0d9c003114a114c04c8e530622344c15b8101039e448c8e581b308760ee41bb82a2836700440e791230006229422980991ca60c4468982b70202472c3578b15035e06cc166934f022e05241ca8292859b0404151c60300221abc58a86ef0d9a2f3c149caed19b62b7a0e7c17108a60d4c4528293039e0a8c50c831514910a8e0018fcf00de06946d58e3a839f20342298353073e09347e28839039d0a4e0b8845306a62294001803b041e0a4c1cf403b87ee00ec1ff429386a6000c22981271a2605c48e88b0b101a229415582b9062a011400a883505260a8c09083b90292050c10ac169045e085400d85ea85470d4c0018453024e344c08b801115262c5438e872b03ee28241a988a50796000c01a83c914820d7456f8d5b0c362e9408787cf0fa2143c3ae834909323012149c011162a2c441a9800308a6049c689871d020207dc5048035076e0ef455e8a930242290456f85910c361f3c7d88c85174a0d0c24d417188a60d4c4528003012e02540b881df03ae394c089811f2396258463383ef07f2011410b880d024e344c1498b5113f60b34903879723ea0a8c9ce84e50ebd0b3600883c923de458416687d127590a4e42d885f0eb105c62298353114a0e7c0b891cb05be076c1078a4882e30d4c229839f049a2294406817113d636ec0e7cbf9161505c61a98453073e0254452801f0e5200dc1a78171039e0a4c3c2877b13ce12ac3ab8df907ee018c17680750a8617bc3844293812e0d4c00f845307320e7c04a884104de0ef4017428d89da23d2143c3b3152900be48083c116161ed42c58287078a353441a802e850f24041e08b0b012a116c82e880d0da623c44418e1d0f6a0a1c4808095035a2a4c2c587b5014a1b4c22d88f100061c3c38686250c6219dc83b828d15da2b7c8b78ce5157a4dac6ba81b104620eaa146c45b11e2220c0018399073e078c14681a70a821ab2143c1d103de46441cc8287051a0a4c5038f2d16050a9e6c288dd106e00520d6c04b0f6a0ef4001858b0c7e13b40ae870f0e0e14140d68545054e1ab21e2c3c51b0a116422d89c5078f16143128998878b23b438e80a5159e000c01a8aed0b2e162c6a6887310d613b482e833308b60f1473b8abc878b21fc1db86871afa16ea1e0c82f0f3a303443f88ec877f186c2e185c501ba2cda0b3c011140a2b340b3816309350bbe357806f1b420bbc5fd83bb8fa22c3458c8aab169e3ac4589420d8b4217841c1848b041a04721bcc6390a010d8613283570e4e3b1217fcb5d155902a60018034807f1f1c74487c48047221c5ec401186c21e9417f8023007e2abc5db863d06c21e9445584e700220f14433403f804632bc621402386c21e9417f803f004602a439b8aae81530bfc1b088ab12060d8417f84e7115602a45cf83c681530bfc1b087a515a6139c01f802306f2110c0548c0b00690bfe80b91bb007e008c273837905fe28c499142ff87760efc1b084e706f200fc011939126fa0bfc51883a116ea2a5c2218ea485ff0d8445584e705fe440a1dfc85d0b490e76133803884d310cc15941698aea15a4384403f877e47041e083bb007e09a41a988a702d2168c4458637107e01bc80d839d0e561c9c79987ab03022f74280844f0c410e7601f83bf02d20eec1e088a70c6e20fc037839d1a063eaa1cec3bf07760f040b48637007e168c453883f00de406c8e0835311160e7439881810f3e4134227838d0dd6033c77d85d91b9d0efe01f826902d228a431b88990f62388214cca191f9e0a3e03781a5289508be0d9843a807f139c01f412d96a2077c8e54127914a083c108822f149100fe1b08169024e04b4147803f024a2ccc55a428f90ba05a2065ca2501960fd2096c1690b4a05a417f8127156a2bf429f90c515fe46ec55081251999049e0b491bb024e00d480b8169051e0bfc44087330c6622ac1bc91030c760a5c71384671dda1094375844f02590a3e43f83790f422e0c71f863b1aee1ccc0928ae9199a2a72093c73302d2049c14c83bf051e2e0ca2a897309ed0a3e455873318860a3c80b9102851f049c45583790e6605a429f828f1d2d0efe8dd8168853305a48dd87e506f2211c0938733111a0a6473c8be685331f9439981690c660d4c14c89731b16190c07b842504361d148b083e68533211c5df415f99c21bd2093c73302d222ac2d08d490e26405c14c81690c661684713815f23763bb402686eb0dda113c6219103024e506c1888e5285331f942f9416989ce05a42cd83bf0f4a0a64313848d137e) (ReplayFast.packedGroup 6 0x23ba2f9c72b188917ae39792ae8b9f4c2c14645bba12e09ba2d6cff50365169685685228b37420410a457ba6da12ea2b8c1d323e5159e620828c82bb012c31f815d0acd15ae70884f68acf099402585408063012c3d180308abf19b401a454186ae1e8c87a80311a423c6229fc67500690a965bb8706806309941ab8c57054a43346de400387662a0473180031496457c77b86af0d9a4db497688d48007000c1d98a811cc614fc97681ad211d000e2738ff5000600c40d0936c8a7f2ac42738e63006a1bd455f802527220ecc54086f5157e50640d6c7b522ee24040d641a195724524002403189ce0ecc5408ff51cc60e8470b80310096384c2c5863f20a61414362856b0ae612649f992870cda1c240d08075096a04948488ab489ef1e74132923d181a221c8f144e7957a0e9c10a44c98e521cac08e43cd962233d4585401180220f32247c0111e1112360088ea88917004459743df80220f7a219c0111ee10fce00892ce87e300446f043ef802229121f3c0111ca90f2600892e8878b00444fb43ab80224cea018c01100610d3e008926a8623004498f42df80220fca166c01126c10a8e00892b2853300446b7429580220f22149c01112150a3e0088aa6851b0044502426f80222c3a10ac0111629084e0088aea8423004456e420980222aea0dac011152106ce0088b0882e30044580414380221ee2096cac918722b1a093c5db0932424203ec02b13da4bdc4f8403b81da06d201bc011162a2b3c581945715510096034845306a622940018037012a00941cf918b062209b41fb83ff10c2069400e4025806e026422988a50006394c18a91cb0d9a004401b8003114a02642298e53062a472c188803b014a1ba43778025162a337c0018d1307722dfc14c402580d200dc00188a50132114c729831523960294958803b0dde1ba435783111a2604041a9802507722dfc7368401024d009601b807d00d2000c452809908a6394c18a91cb014a4ac401d86ef0dd21abc0808353004a4b4c1fc8dc10802177c093d45b1162336c5764025802222941a9803700fa222c0349423000602642298e53014a4ac41888d1305760aac01a8f0d07924a0c9e3872d091639145bc816914721cfc2cb887d211e0d7c012407d8006229404c84531ca60c548e5803b0dde1bcc1888d1305760324244848f0c06051c27e403b812a02642298353114a000c8919175062a394a01bc3530006114c01b88a50076049c68981b307f210040a1821711160aac034807d0772180c8e5880d025a0294958407d80220d4c0018453006e229401d81271a26050c10b888b00fa0aac10483c902264ad48cf8171051906ce1a9800308a600dc452803b024e050c10b888b055608240eb92b5233e0a4c0b8c069101a20d495881699cf61f1a03ec00302d217ac03e8fce82d3114c53a83bd0c06472c4068353000622940a182ab00d210040b4802f256204b20b4c125116105260088c4a825b22c4a1487c680fb114c53a83bd0c06472c1a98003024e22940a182170412075c40289d5034e4ad42ff8168807728640a4857a806f01a42298353114a000c1cf803704ca097450c80a51b922184147801c806f0d4c229839f114a00dc445821304de1e04146403786a6114c1cf88a5000600dc137820f00760ffc0528dc8806f0d4c2298399073e22940018dbb143206140668489091e01f415e83f7034a007403a803723961dec21d83b9009a161c27f407d88a636ec1a9839900d22294001803500de007401b91cb105e04b4958807d1fa104b603783b920f21df203ecca31c8501a62298353114a01a41cf812d042238ec2f583111bf2011403e826f0e4e32f43ae8489019901f6034835308a60e7c452812d042238ec1888df9057a01cc03782db00fa0114155839902e209941db82950ebe0a3440684b7036501f61a98453073e229403e829524a622143948c2b002a20d48e5856710dd04b61a9845300d20e7c452812d041e0c441f88a18825b04b43e88401116205c2096c069025a08541a98453073e22943bd826d0519085603480a506a6114c0968295114a0ffc0d28401073e05c40018dc90076007413780cd01320c649af91750a3e472c37486f30a96283c8378214825b02941a98453114a0ffc0d2840100d20e640b8812d076e10ec51080031ed10a660088b0f1c52317a096c011014a0d4c22988a507fe0694200806907320e7c0b8800305320a8c6e4803b003a3f148ba812d0186472c37486ef0eb233dc012930c85470d4c2298069073e0a6445283ff1b761c9c1368757002a12ac0bd429988a60d4c4528003012e026401d826f10721c9c26491ca825b0dd475d407d914a09bc41793df0f22472c2b882df231d01a62298353114a000c0348e0b07ed01a6096845306a622940018149062a1e0c008835300062294229812d02920c54891831100fa0fe42008d1323961abc15b810102e2234c37486ef0d9a0a648f283bd1b82180c5e78f0f26c222cc2fa80688533000c14c934f07720e5410ac215004b22cc0128f428533004404a8101000600d48a883c913a24d844598e6500d101f609680031f9e069c9bd8161114a0d4c22981490622344c18a912323961abc0b8803511a6029437786cd072a4b4c0998f0f07720854329807d004b00942d6421580222c3c9358946839f004498141499432))) (q (q (ReplayFast.packedGroup 6 0x20e490b44db938a20e43db84da8caf17d41ac464184de1f4c0b845f591f6252a284c01715b50d661ac894b24d2271422d883909af46ac3e8867525610d661ac89c509ae1424292c6492561142622d88e508b246aa25fc35501920e6a011c72f0e5a0d2c1dc934f21ea008a1acc0a3069612fc1ac84d78e4e240495844bf8f6e40b447a914f292200521acc0a312020d6413684ed06b209ac9588c7523ea23d441c877b0f0a3f1437291210912013402080cd03c61c0c382850286b30d2c1ac888b268a23d4417880925610d661a5839707720fbc4698f0f073e04041ac8aed042a2b7c66d86af11ea17dc41784bd172e4ac21acd1f5004a02a40928c7506b24d1447a880d255219ec29244538faa09ba1f2caed042a4b6c56f40a3848e028c55e9419004a4e42051c5ff0146091c55c8069101a20ec41c84ed07ca227447d8cc087cb2a5c1958d371579028e0518069099a01a4051872d16461e8c034424780d2028c41782470f3a135a123c24900d1028e03480a31572067e48083c10491028e42380a3156a067c1238abd015212fc8994247833e01a444e88fb0c82252a0cfc19f0fa2028c55a884700d207148a48abc838b1e543938246833f028c55a8209152e01a439380a910ba1e545578591199a34d440685551eae1e1c0cf8ab1097a42e430a9056814707140518a971ff634d440685550bfe067e4f290471579028e05181c500d208240788265033e0e5c1de8a810c32295c558419f80d2114c4e28aad1072067a051c1c5041201a405183a11cc603c41328dbd0736344c0ee89c5155a47440cfd217117a2af2051c1c513ca028c55886cd033e2a5c7fd8d35101a155485c874f1579067e55886cd0f2601a2051c1c501463334406819f0bfe2af20cfc733108e22ac012885e814702a42cb8733108e2794a088c8b121e39bc42c846d03fa041c11580a321f23ec455e843d101a22740cf41078b2e25644ae8933178617d45c38106858b134c65c9066801b143c284800c838b1ccc98a406980d22ad416283e5014a07121f2c0691a9e0b1655b8ab50aee2ae484794110bae1cfc0fc82f500ae333489d41e791f222745ac8f5b0dc106fe220816507ca0f8c234846b058a0ac443d834703ce06fc24d8656838b2af49c88c9080d307140348d4f111a027c55747f98e3a4434412409f8ff219b404f47f9987630a43fc8d42911b2af4556913d015101a60e28e6700d112fe55e86770cf62f3455741c5838a12fc0348aac897f071455e8ab90812505a0e2d08f15722adc054889d11f629847068aad038a1f445f9818b035e12fc7268ab10b2e1c744f28364897f1c740548aad13ca2abc2c88364838b02a447d8a61155a22747068401041227946a391c30b7e2abc1748677038a398c1d98a81244a2ac497b8499222107162c88307174a0d141a38b471a36223412a89631222143c25f86510caa071475c488d86563a7429781bd0aa235e2432c41b121921863ab875d0f5e289226ac6e1023e047430384d5002916961ae83ad0b4a001c549485fa7224b1242dcc35122d202e4418881022e2c944518eae80471c9c01147fb8f360d2c421839b072e464c1c881dd0e4e1cb48d980151b8e0dfc22792ef10161fec6e248438e5e09ac762483f8aa642dc9a9893c8a5f213c297885490170edc1b092ef22da01d4405843100f120b63dc928c902b189401c882d00290c5e68583170b4d189e31387e6900b07cc34987088edb1ee431a85a30ed91f9e01c88e280af016c02b47b18f6220f23cfd28d2029068e0d18d4681f721e407d47838ada1e7a371c1e90f0511862e6846087230e341c840058faa00120e3c729038d031e22980c68c8b191437147c38c8a22a2356c6450d59006e322801a803b191400e46738c8a1f0a28ec6450a39146e322851a8a3f191428f40358ce600d2335c66b006919be33780348f974d2c01a4181830200d20bbc1770069145e28b80348d2b1a5401a46998d3200d2333c667006905ce0b980348cc7198c01a417982f200d20bfc17f0069198633080348d2f1a5c01a45158a2a00d236cc6d900691b2636480348d8b1b1401a46c38d8600d2349c69300691a4634880348d1f1a3c01a468d8d1a00d236ac6d50069144e28980348b5f16bc01a45a98b5200d22d1c5a300691ee644f803484e7229c01a405780ae09ca3d8c72f10851eb612b89b28817095c20543a980160ea23d5c0291b39068e0d18bc68f4b3cc45d447a180562d12316c62d16851e7e31f94468f071ad46c8403d807a085234fc0710d3d1e061d393348ee3186c9d0476d920e30923aac8a1282501f603e828c838718c40e144619642118239cc59118390e461c88d0483ab009c0ea450190ba140239bc7a7139d17be07890e289f70ee481441038bde13ea000c00102051c4e1dc8b94893b00ac24e470180562cda37ec02916590b7603982dc8def0e9c97046f3805629ba377c03924090e061dc8380838f0d440e346ed8bce1bf2063ce67018d1bae3cd87ac8da71e8c6ea4687876e1a1a355c02917311a8e1a98d8e8ceb20c4825466d8c721a8a32ec7952235193639592e28c9320c46f346418f46320231ec3b7218118ee3188dd28c6f1e5460c46338c62332a313c7b522ed060e395818283cb16840f2436d87860db21acc82f228d014e1ac80528c431b3c6ee45ff91f6) (ReplayFast.packedGroup 6 0x17bc11c8cb91146210c27084e5052a33740ab432f86ea0e620f0c7910e4e0a020efc42f08cd07463dc88c8834f05843e8890711a2069c21582e9085e0b942918f73041205c451688a8834f162c3e88161120e1c0c0d3887110ea38443bd91910e1a07846b841a78fa2241c0b088d1034e0cbc198801503a207840ef93b683a31c340e881d3276d0cbe3e889070f361d1a0a9c70d0e0e47cc0a9929e834f02642c2883110e221ac172879d066905863e881a70eba241c33a875d0d22241c19784bb034e123c0b083930d660fcc109439391b6399c291416183661c743ae86910d4208442c88c4f0586241c0d386770fa21abc12d86cb10fa0b6c17283e9067a05c43ee8591051a0e4c806852302c215fa3aec1a7079220ec3ae47bd83ee080c8af8deb0ee51d760d9832f097608543f087e30792069c39cc54d051a027c44c82108dcf0ee49fc43f3812e302408b850a865f069c3e889011a9e20d465983c8834f23d40d342b78f224dc476c41a7834e1b9c37486af0cee0a343e88211056e1b0c36680390d9e164439c8c4f05860cbc43888751c2206cc38e87a707e605c239cc4bb079238941f8c27b03650ade0d383f1056e353c276882f28a60f2215bc1a70d5e0adc10882130b1e19dc14684bb090e313c1f482c302e210cc1f9c7dd07e5121e37c8214856f19dc15b43f1834e1b9c37486af0cee0fc415bc0a90d22240c15b84ba87e306cc38e82110426163c357828d0fa206dc322909f10d61e9c1e481710fba1f7c1f941b78fa2353c27683c9106e32ca0d3c48707e212ec48089c51c3a48a447a81b7090e0fa41f884bb120202a435689c511e620dc00a8e1d0422084c33b87d100ea069c8d181b519ca0824097c12f0fe51bee7f78a628d5b01cc03786ac87e323d40db848707d2085410986770df21a3c4818c6311662f4c10484010696148c12083ab04e64a4c1be8ff920990ade10a88d317a6148c1a983ab04e641340bf8015056e0cbc1f8880d2682123a37cc28d0d6622cc20e8c210bf32ebc5de43e98e6608441098847051a22ac6a789070d22313c3538a6109760b0c29186b3088617e4104833f0e720fa22fcd28d048221fc3d38a06890f23d410881b70426163c33b828d079205c42198d4f0d221f743ef84bb0d660fce73383930a4506de14687d1036e0f240b88d4f120e1a443ee87df09760fcc4408e67251a232c29182090802110c19f87bc87e7242477b89070a1506de3e881b707e6020c4838d4f07ef211465943f38c4a025462789070fa20fdc77b81171112457c1f9860f249e137c90043f7920e162c81b41b791ea084410a83f7120606dc00a8e2505e217e425d848f090d15162f9864d0529121e14688d50d6e1ae449980ab18410fce1cf826706320c2c8af860b0df61be443841b78fa223d41fb8903042a19dc04a811f036e121c3568545042a0fcc1a983ab073e0e644598401069e376c1db84dd0eb9121e33b81ef034e078c1d58bd30a4506de08f81b711ea08541468487031607bc0d38c2103c610f426d84bb1217290c46b44878f221c9c1fb8903090e1ab21fbc67700e601bc62986ad07ee24263128e2687ef085400a83f306a60eac15b827319ce0fda2fcc9c50bf123ce48088f292071a3c34980748ae7140c2b9905291f34cc42b7854a91eb1a8404f83c891df16142ba886a91d7007406148e58b0a1b1438648e184e605fc36488dd87f2222433748c18d8a1c22456c691131122a64a6828e914f203465947f38f4e4ff42c587468f8305cc2af43e98b221fcc33e816307d21f0432a47bd87c60f840b281630f7a0abc47e88df0d6e24ca452c49919a9224e174888f112522566c3855e8d3f1a7c6f2488d81e212349d2483386b609cc00a8799112a22323c6c2650b611b5636a866e84c71e5c393883304c60cc43c6886f09be1d5a330c5a904e60d4c6a48cff0cc20c4c63386d5099e1de2129c71d192e4d3412983fa91471cac6cc426985fa09a2258c72909621d5a44fc93310bd226e2d18d489133294c5d14233830a46a400f820704660a5425f488d83020ffa275c5a909d5217e3ec87d711f91fce03089c30fe520ee393864882d705ac047482598ea226c6a548098a0e19aa330c1810cc21ca4445429b853646123dbc095008a01da382c4291ce2276c07e837f07060edc5a546d992e2260438b8b65190e11f465346d58db21b5400a42f786960ee42d383171a16045c6d082f68e07220c46446e18cd64cf401a46579d9e361c9d3866e8a4b1cbc39680ea89ef1cbc98d447f947e24aa1e3c20907420e8c27b828e87270e4c2878650872721f4806834514a10d663e880a30c9e4ac20f3c1e706b22274958435983ce028c95887d108fd079e0f38359138a45ea1acc9012225079e0f380ed024a2c2c58180a306960d644068837106a0054896824d0bad0d66051834b06b244b468589011b0a271422c83c686b31b344408d85138a0e4c78840ed86b2227443f80ed012e026441c91ab0a49135e9198ae881db028c1ac889d09ae03b495891f5049103b61ac888110fe1f440518657107600543ca88e7095612d43ac823901d9195e051835910fe220432b87950f0d195e32b80150f2a439a32bc7d10f2a239c63984cd096a1d6413580ed848201d407685ee89af27141ac845b11d6238422c889d09ad0d661ac8657138a)) (q (ReplayFast.packedGroup 6 0xc2429191a508560c6625a85870a96141c28a93cb03070d4c1ff817f030200540c1935a86133b440d942f19d3a0952153c7d100821904229821504de1f6405682130b1e069c0e280a109763c8c0d940a1851a02a405085bf0bfe006444e91e111f6271433b8841041223c41788403067e1abc50b8441201a369432841c58fa201043208453042a069c39381c50f2a239c25d8759096a12ac67082a7038a148c49a84ba854f03c44508d490756469446783f90f6e1a44353801b0199069e02081a709763384056864108a608541538308861715f448a89ae8613160410983090dea1a42184c5230fa243c48d284b50eaa1bd428942a78082069c25d8ce11269075e35988da834f1534020826f0c82114c10a828d0fa202a405086d1003222748f088fb11e2082421e833f0806153c67483e102c60abc44f40ad808219043e880ad099e075c31281a683af01043208453042a02b426786cb0132025c2c086251812181c08b915f0b52013400f84fd0a06266425a879511f6147493d41b79b76271a0b0c677217e1a42056c04108a608540b0804108a608540228641015a1c9c90540ad8082114c10a8045107a1f44020864108a618940d3828f054e085402284bb04de075c171811f0992005405684bb0a46110c0db42e38c1a0e7c307839d22bd075e1a5835304123e0429140ad83ae02b2153c04108a60854022843d245606da0edc7270f1e0e1c65d8f651c1106de02084bb0c823d5c5d181b2834f1ebc451915f0c1a13246e6811c82c3011425d84bd09a6329c0d94045938a46fa020c161008a069c0db809f0422010431289011c4e377c15385851389021652988d68083058402081b3034e1f440ed82150976123c04242378aba329a042c7e10fc61c741468899015624d446b88d5010a15646108a2f0f9e25b417d8772836f06dc17184ba836f08dc48081b685c7010411b86af07e108de02087d102c2069c0ed82371202027c108828d036608543f187e1042612ec44c8f2709750a2e49a8522846f1f440b08041034e0a2c29182910976084c054859703661c7411b824304b50a4624789348517084c0ed80250976123c2c587a719661c343838875213e18fc18789d5002a15bc37a855e850b09cc0c0866e84b723c447688351389090e43f812e83b706cc38e890711a22984464852310fe1ee404f82110b22076c43e42379cee08220edc33f22d608220d3c1610fa20f2448388d1034e02640ed81d18aea07420edc585012e241c38687070c7e47ca0a2c5850132241c38188d11a9e4a344c48de5085e4aac0a28a6d066a096c47c8870828b161404c83b7072e0e640ed886d04b60a2c0a241db876e1614148828511de05167cc870d0e0e051474141a780821f441e4890702c223440d38d4f108a07462c5887110d60b943da8334834f0f243e8816102a70254483870311a2353c2c59201034e21c418c8152834f241c2c59201012a1c0c4688d4f0616054e0a981a70c8a18941cf8711022e47ca0d3c90703a1051e48388d10c3a39345f581af028e070c2c584e3286d051e72681af0c3a241c3068c890d3e402a022c1610fa2395c1e480450fa205840208e57042a1f8c3f081b302e61ce425d4045808205cc25d848f0fa2069c4838147002a076c3d381730976222444088850eb2011449a85230f6e4964174832f06e9076e0b988c50975051e0a3830d0636162c1b94147911222142c587a70eae12240ed886f06120c2c1cf83970192151431f8117028e414a0edc889062a0c641cf83970192151431f8117028e15ca0d3c0410fa2069c2c587a727d232ca0ebc88922be0aec9b282671ec2045c2a241a787ee05ce440890122323d6c4e291e88083069c1e482150e4e1e441f9817327fa08dc1a78041030a16bc88082108083069c1e483f302e608f4393879105c61f4421a8095008a0cc40b080410f221c9c66a858b0492119c43740418fa2069c1e4879107e61c9c21a817327fa08f410a8331012a011404b828f04120e8c10d80410d46076a020c7d102c2069c1e4879107e61c9c21a817300de4ff411e823727be20bc10a8331012a011404b8cd51b0e010425d828f04120e8c10d81d703b72e242914041812e1c9c25880f10082222c0ed8243019e157c24687c307560e62121c7cb02f61f0a0edc6c903b61d2406587c282e7069c1e4809f0fa2069c1e487270f220fcc21a843b105e33542c584bb02c205cc44482430f0a464427083e90e921c221c9c6cf0bfa1c22121c2110fa2069c1e487270f2208543c58cb9131a0e4c2d741738fa2069c1e487270f220fcc21a8097042a0cc404a8045087620bc66a8d870976058423389e70f1632e41218c7503ae1f0c364855f02e647ec3e541d7842209cc228867b07ea1be40ed81d70c22084a233c0971b0e1e1424280f11116076422891af07e907663e186c90abe05cc86481d9073d10ee3938791086a02542d98335269110d670885b321ce00542c291e710dd0fce0d383c90fa23b621c9c39304250cc60d383c90fa20cc476c43e989be1e141cf84e119b90cc60d383c903c21f440d383c902c20cc4041821305d2027c1088215012a01141ba835d18ea08e407685af09760e4e33d848686eb025c21a843b06a60eac964433199aa078404b8d8722c60ba466a81e1110622043c887270b1648a444780750356) (ReplayFast.packedGroup 6 0x6142d188850d420b6a018c3bd00610b6e35986311d2e09ac105838d0dea179440682da834f03e403681850b461a84318820b00a6069c006c00d157d069e3598e97003e221413584bf052a1e8c3c68095089e069a07cc6a10c62176c5f080530296126496583f701f10b6e65d84e30f11052e35086310bb612a42598b6f17c2082c45091a5119e10bc07a80eb06f20d4416d835b03460bac17385810d8a19ac3848ee5029a052c281909b028510be2ed84a909663d7c1a843e18e4e35221cdc17917e50e363598e970d8e302a1bcc5251a910d6e45088cf0eee1a8a0d4c58b20821c440d481ab200e177a1a8c8a1234a0d6c16d9051119d0c7601a85e280cf09a45b9405380a63794354885300cd0bbe1db89a485732a1c5418a0315290ad65898443159508367f98b1281f3168c24485de80cf014c6f286a9086210bc25986310386161c4de85a32082007c461854b0a3e15b404b81f50c75014e5e38e7d00a6019a01ac0351d9e19ba033c6a10c6236a469985df0bca22048a284b3251a3292029c0f900a6358403a861f0b4222ac3508e931f4634cc254823506a20df43d880670346389c61e8eed002a099c15a8219255a083446782e7063a0e34177860a8347228415c8d8900ee006a033c6a11ac201d430f87b9090e1222029c1a307361a843188d3300a612246d4806707c20de41fb8b0525962a545778b1315561f4c14e859710b251fc69a89330a563fc2244c7b90b460fae37086570bb5014e35086311a66007c1a880f903460e6c45089891cce0fac0338053009a121c40381c30a8e150c319858d00da141425e81430bee134408091b91b75121e15c8d8900ee1a8c4ea801b0b022302233c1070455118643d865487ef0fdc57483ff9f0a2b0a1fbc6b319e227bc56543f5803e38f400e80951bf201da144c51705110fae790846083bf2c148488b0c83471a8402081df04de0fac6f2842f086218c46b084b3038617941bb81a3072a0fce25d8e79051d0fae1378bc7097636a40b886311a664f14147837984624daa029c8a106960edc6f6936b04620dfc1bc86650f6e007402943e9937a01d20efd28d03be0f86746928c841b187c5d38c2d04190ebe1a58dbd21ea30b43d18390873b0ec4555439b873a1a84429839d00e601c41cd83a10d3a0e540e1439d87360d2c1d08de51cfa0dfc1be80f900ea08ec34e439b87360a3c1d781b50c8603dc73e863905d2379462c8c6e87370e846f68c5906960e541cd80f903850e6e1bf8e5d0bc50e562d081850cbe048612e835480a703e42d186970f7210a49da88ad119a0de403a853d095a486c335400d960a1c5c2c6887d06ba04640c2888105da014c0068aab21423f743e88120801b0d7408c818500a60d0c58287171102003410d873f0fa21f4c090c8c9120e2c4a006c18504ba2c142d08889110a0864155800d234a0fac53a839f077a180c09091910c750bb67248b331631003638b85a3030a07dc44085b5141a014c46787d11c6600343e6409d8396027216dc80700ea31642ef81af119d0ab6020828d0f8a0ab43e341d78b2221f201fc03f03661e6c2c582db0a4600fc0d98c4f0ffa1a44483886b101a020c0eb821285b700fc4508c4f0ffa241c35291a503661e6c2c5867510ea0b6c351403f989e208438e8691058601040878e6700821f1428785230886236c15886b9007d0abe48e89b682cf1ee446488cd05da19ac3378b5f1a3100fe29180410f8e0abc3e2828d007e14340b384071f72122a1c3c7cd0f8e209c28842a18f6a0a821bcc3512146023a1bad30f03810dce3978d5c8663207c5fb43098e7a1d1438d82d30df90a9e3f5890c85131b14335423382f200d2061c68d0b46283a050d0fd17c243f450787af21fa18c48ae885d01420cc4119830921fa18c479980d119fa21fc443872901860a248b08a2105c20bb41fe82a706e60dd458c42a7866243f45888ab9054e40ba1bac68d10ba02841b98aed1e462c2a1b9c67722c234b4510430984de12ec1098b290d661a32144c3a119fa1ca487e86311e664b74061888710fe217405087af0a0219dc1988309073609841448f350fa2018c6fc83fd0b4a22bc55e43318f5e43f425b8d81163e221c31785e307ae1522119c0a910ba0284051823306e60cc42cb8ae909ae1b74457437390ba43f458e8b068663217405080a3046643f401282a717490cbe10983ad150d0c263d7885d00960de2153c33f163a2b2a119c0a915da2c2c2cb8ba5067e07160128ace815b363458940a1a1fa187c67e81e50f5e398439492dd0c161abc74b87b319fa07943d78e610e524b7425b8fa30cee02845ea88af1631028625b8fa30fa228848b040418082190422982150142084405690fd17c102b63e880410c82114c10a80a1042209bc056885d0d42233c6a384bb19c20a3c19581c517c222240c285cd0b46007c10488551f0215e429191a5046612e45d586350bca1e0c28f41c58d42168430e8e4d16b60e5444641a7824236ea056c88117c10286020826f0fb2190422982150fa202b4109858f034e07140d980a1054e22843dc852309761acc9f3826e854f1f44020864108a6085413787d9015a084c2c781a7038a028425d82a707560c2429142a78fa201043208453042a09bc3ec80ad0426163c0d381c5014212ec41e81b3101e1c741538691119e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x22b465a815f0dd212248af8d490c0e1244398415195fe1c5c0a6800d02a220f407f8b070452113c22887c5194e00e400a8507097a473a114c34d07f905460a6815102bf10a41a68989115a32d4374848922be2cc20a8cdb902a22bfc38b8d3e82a310a41a688a1001a05420a6c00d029a057c134822916261f4c5824269a46e2ba2114c14d115600340af804128220e9c28482290fa6010430a93990fb21f5c2e5928f247250844b8893321263b84070895b13560dbc1a0857d1d3a08b2114c0410ace163c30a8aff0fbe1f7481c80ef0e76068e47e89b90d6617e20afc3cb02be39ec0d184bb042205c410982090b1e09bc67081b305920a342e59239031e21f4719849f0261068e73d81a3141a2b845898b051e1e2bbc6c68b0d157e15ec30a92cb0bae1cfc42c81f904520bd41dd41a381fe068c5748ad315ca2b9c55882c907aa2ed446a8c070b222eea0d1c0ff1cf6173c134884f03462bf455a846d0b962d9c3b4876b074e10b422f910e84d303fc73d8adb15fe2c1c55c8f27232a2e1446a834104521af408782691745057e1e5815f097609bc0b88433278a0a3c10982110b1e09bc01882cd1b5e1cf424f876116ce48e402c843d031e4edc1ee8101098e17da1ead0391f1a019a0afc15f141a2b845898b051e1e2bbc55f857b0e2e1854965873f10b208a4110846d077739bc1afc49f0c2a0d0c0988701031e02f485a415f82be2ba45729317090e2ac20afc15f03462b5c9cc8ab50c2a0e9c94785cb16ce48e40c7843d124a4d74138803115164edc02480df1ec5068e0d180170b1e0a164278329121e39bc0fe80668347173c7a890ef074e1e042c7881f103a02046d78331031e24cc2e980e101b21e920afca0115b62bfc9418ab90e2e09c41d39195068600c4547905901be127c3d0827502620d7c2de897b1d150536006814d02be010425d826f19c205c410981b3278a0a3c0d186f51159068e6dc8fe308520d3445081a282bf053473d835d001a057c4c488ad0cee313c03e82c3050a2b845898b051e1e2bbc6c68b0d0c2a4bdc3e98ccd121e1da473781fd09860bd42334285801a03fc1dd86f5246e0a121ddc6f515d1057e0a68429069a228400688ab1b72057c5898b050776243c10d81a3a20a0df41e1826682bf053400687d102be068c142c3d515c9068e07f8db90fa2068c21e8447088a39c415582e100ea148414286150b1e213442c8d78850b2dcc56b41a381fe4c0430a884d109e172c85e90b7064635e20afcdb90fa210a41a688a115fe2c1c5c2821b02a34414142837c829b05344c488ad0cee057c006815115c22c4c5828aef121e086c5a9910482a310a41a6800d09c60fd40a88c0b136905466058ae8829b053425d826f02e24f14271828e829b00346dc81a30fa210a41a688a109ee2b845898b0515de1854487821b220a0df47198267029a05440a7849907862aac69a85790e1213f4280c6af1aa113de0068429069a138c27b83f5887a39c45a58e7506f9068e214834d1142313c34883d703460fd4074826689ef1f445b384f689b326ac26c44f7801a280456d8aff15d21c5c30a84e3154a236439f83b10d7a089464d88d7216a2932271c7a317e90a8e151898889c31b2400a44df933a215226cc089097d135e2c884a11fa912fe2be855b10ad12e63dc8691119d06ee35a81bb19b50c6e3938797282a40f418d878c896719f49c344b195d20ad458988d90d661ee446b8e9b101a1c9ca0a84ad26fa16bc63244ad84d631ca188cadb14020fdc94e8311181e26e2245c6c30d2216a433544899142233c62786a70345005e00b8ad7155e1c5c243c73f04520884033442f86562df446a86b90a5e3a7491c8d7887fb169c38243d58e2e0d34214873f04360df470d8e7487370e5c08b8294871b22845f988c302f223721bcc8a107c216bc1a9869114c22fcc461817906b70fe48dc86c520d2157a1aac39b11590a8e6278161048251ba142c3b904cd019e5948b6710220f540e5806684cf4f2407e8e3c849716bc142420f9a0624a444641d185f625b447e4131868204c20d4c16527b9069e756899a832312f466740f9a07203e40c84185801211f40c841478602196a088c6070c16136427b811081f3143c4884053806a176a006c0530d4200346a78bc7018e35ac2df8da300ea201c0d78bd6801b00340c28e4d0b421a8407c814701ea2d3a0c2c00d030a1db431a89070d4218242c5871103e607c45a7864517b602640e84185801a03e648386a10c6206a2037cab10d6634aa006c00d0b422f84006806f022e1a8430e85a10bb62c9424280f11c4e293c00a8e4d01d6099c9c7844f09320614965406f801a16845f0800d1c9a18742d08e272296014c35085db093203e4776820b0952005410786af25960614805811d00de069c96b420fa6ce181a0d3c4d30bd61cbc1258cba830b16845d3860b0d5e4b5a0a5c3b31ef103e62d0814a801b1a840298631041603e44428881030a003425b85e5249e069c3368c3322d201d48d48587040e2eac9c787832371069e31886a1001a12dc2f280a110ba03e40c288810416014c14a8f5f1a060d540d7820f07fa0a8c2d1858d00da069c08c8351974a2c320d3c6b31d2d003607c85a3001a057e25d815f0425003602980f90b46069c1fb800c85b7046473741a781f2014c0d3800d00da) (ReplayFast.packedGroup 6 0x1c9c3ca88a1085212043328b8102ea2d84026863682df0cac02f82db037604a66668e9d0a5e0b24688857d087e276202fc81b0c2a2e7419582db037624cc4a989ab02de017c20284bf08e20b540f682830e8604a43b391c882df23f41c681851a6900ee10b831515a200345708aef0c2a3c3c5898a0d007602b4586871d168e2e9448d93291f620d141a3831912220c8c19591168077085c18a800d15c22bbc30a8b13141a005c3ca872706f21a1c2408aab189e2e040c584310076203474e8fb305d60e3201dc7270f2a439c3c384ad188e13340f7816f00750de63b08ad11626283408c8abf232a166420187251ffe0da49f5830701b200c44cd8911155624844b1832b247d0c560068217002e2b847878aef06f218545898a0d07c202b45868ba526522d1c5ce8fb1062a0c621f0c8a115c22bbc30a8f0f141a1e5439383e10ce60fd440683ff086e2aac7538e9d1f6612641758c0f071910de4f38dad08dd0ffe5fa82a313e62aaa1fad0e70f0e311c266843686f318545898a0d06f202b4586871d26522d1c48d8fb106320c545d2438da16e267218cc6150a5e2154164857d216a26ac05e830112650c561018a0d06460cac555815f0856258c55f834312210ace46c8a231269085e10b83f7002e085c25883ff002e085c006811d0962163c9478daf247224cc4b889ab12de260418a80ff1d3624d4996871d174a4ca43b58fb1190e080c15943158f7220445b3843d062a48341958e9d0a5e15f218ac7270f2a0d5ca0a89e70f1a4edc4458315099a1934064421791420f2c00b800d07ea0c6410b846710220e3413888110b220f2c2338c232472235c46a843d0d6e063c4b2846f15ce1c745d2815f0ed511be1f089e7276e19cc26680c8885710a49ca438d885e2a7210bc01706f220f40c1c3790d2229844508e971d361abc21e838d131212e421591a50b0e12d42a585150a26092c0c1821710c10c6600b8ae90c2a0c6435986f51be23a5c40684bd0f2a334a18cc01714c222843488379107a03fc5838e971d361c74357843d071a12e421591a50b0e12d418c85130a950fd60068f5115a611bc55783f5090f1bd41bc43f59ea22b6c4f6929b15b22ed446a8447088a1aec0c78769265204c42f68ba486f30de41fa446f95a62b6c214939515360cac42789ef0fa222b2233c5910d6633d496d928f1b5e236491c80be87fb063c0988ba487eb12e495288e687ab16a4361860687771544164431186a6045c6448c09073e46e48af42cf88de0b3c23542eb8aa2154c96d42db880e11c40c98197217506ee05e81bb08dd09a61d283a304d206d2164c52f09bd09a6018828e830b14cc29a8cc682bf080c12a40bf923e06147474017801a005c02b80be82a3054425d40d78b522cc202bc15f15c22c4c5828ad10fa61c5c134805702322afc2bd840325961cfc06b836880af0d745828b130bce4b2c02b9385093215e470793070f462aaa134cb13101a3634409826715562c1458987170fa62834965873f093e128410f82691a69099e269826684d315f453189aa84cf41cc01c879282bf057c08e82670fa620441dd4267959624d407f84d3101a2b2c67886af166232ec8af411d9ea20f6205fc017001a02fc08e8b051e1e0b6a08ec11d02bf4e6449a8ac6823b057c08e41418b1e050208ed29d157239ac56540bf802e00341ae811d141a2b845898b051e1e2b443e98717121e39bc1a292cb1936127c5318959135608a42be8813017d08a642b8d35065208aa0afc7d302bd047600b811d02a33384145411d802e054408e87d303f104760a88269001a142400b88ab15fe0ad43ef87dd15fe1c5c5658a010b1e185446c887d0d7a1aec1a28347126a04741884151802e05440af81f9a4be2d9a0afc81111aa322c42685530a5615f44d5920907ee26842794151802e00345008adb15fe2ba494e8acb056a05020a6c3a10766057454741418e2e236443e86bd0d760d141a3873d126a047624f88291829005e006814d0bce005c5708b13160a1f4c38b8141157e42849658aab094204746c68b0d109a1da440c82288283005c0a685e7001a0d740a08057961a2c4c6c68b050e2e1f4c39f92cb0cb607e402b93070ed22064115895f1989005e0a685e7001a05440af8e7b01fe005c020850928220e9c13380550fa6235446b82c924722bf422382710ed620ac49e818f1d7216445d2800b0261099e07f8e7b15fe2c1c133820d11ae02043dd82711056111c75c4017801a05340a8815f07960bac00b80ff1cf60f5457e884d11aa2ed460386f112de1f1c7d882fb0ed50f5607f83bb91ae48e4223884d19162f8c2508d7885d70f2c07f8e7b04de2b6c57f8ab9160e0e9c46a808121223e343e387c50f76261a0afc3cb023a057c02085092822398c13382c990221f4c3eb8b6724724cfc223885517c635e2133caff154a1f7c38b8227010247f43a0870101c21e820afd28302be05c4122d3c5051d057e731801710223fec4278329267e019e0408066823b134c31285eb0f4616ac08e925c82a305340af8150845333142be83dd135d057e5b3800d087a08a20a0c429069a22840af8db9048a44141be826702824ea46048c1b0ea6457a122c15f1b7210a41a688a105360bac3db807524e6161c2a3848b1c1e006c3d1824482a310a41a6814d0c4a22840a887d11312)) (q (ReplayFast.packedGroup 6 0x5c0c2c7f5120e090c946415b801e005c00f8e67001a0a0a00fc7f5001a3dcc3c88727086a007c3c889070fea1c9c66a8a131102184c713815a803f1e4448387f50e4e335450987b9001a399c0ba8f730436007c2c884990b8619dc46882e90876203449a86f5030a2b0a00fcac118f62aba00bc217003e005c00682a3034a0a0a106cae70c4e2a320d2c5911cf60a6c0d286130c360834410887d067a329c46b8935097a10f4541811705c5083655b8e771591069602a820d10422e8c99781a524bd08362d6820c8547085c00f8017001e241c006928d05060a6c44082a30c26186c71382b7151a429428542b78b4e0ee440542a39cf62fec3578ef7210e2a341d9820d80aa2bf4996820d15910a6e5fd86b3158644bc57341a59846069414d8a4324690a6e5de81a582ce135c0c1cf8d11f9059e2c8867d27b5007e10b8017001e241c348882d03061ee45fd86af02ce16bc72b9005003e2d3c0d281ab0abe239428c42839bd20f6210bce67001d005e0078083002d08362c88c2309ae03e674a8c1711ae1c5c4148a4310fa063c4b88347122a2d2424f8469181e38cc16888fc802f003c10680171cce085c14d8e630506497c22180f915590a6e1328283087a497c221871715861acc66d919502024a02141c59118162ac498b8e771585085e0068204841b003c00b8e67041a2b9492f8c0a841b005c0068e67251a21fc106844315861acc1ef88d5097a2034727420d801a399c00b928d02820814605859113e24c5c54e8ac310fa0b6474a8c9b068e24d46118c171052290c0c788fd122a058c33e850f08c108165608a0315a505063ce82ee802f241c34880170b521b0c0b340179cce012400b882d1cc61a443dc8907119240143e884010282497c2218205155905060a0820505662b1a102c71721422a7494a919482832ad455889e502822ab2024c79d0b16012200bc82d120e003456b8ac1155e100c6788ed507b21abc54d880d0f3a005a07cc71701f2089c85087df0fba02043a0849f03aa1e8207cc717088a164454e89e1232a1acc1a1928f01f229aa0f7c3a10296398c87a81130ad5060e6d18e9082eb359465b415b8fea241c30982cd0b1632cc15b8e11189e056a070c71715ad012648387b90d2223344648b4f0356239438686c9186d00760bf86c90cdd005e348816706e616ba007c00d002e007402484bb04de06140d988170c4a010400782091f0a148c0588041102e084414688a100e2042c0da8b67088e11140ba8445088e4074070818e82eb0e9408782bf1dc233ec1638bb881c304c428782be801f010440b800f016333341474049802e00740c2804901621894006817525ea398c96f8183161a2aac56880ad02322afc72d832b08060da42c9859501c214bc205418381fe060c5da88d5087a1abc68d932f097a3d2c30786071532045c4448010830b18943ca85ab01e206120bac049003a02c43128017001a0d2c0c28175040a01340f78a0d15c22c3455580ad152a1c74195861b0ed212f47d88e9d07aa15e42a8859109fa51dc16441ef81fe07bc0c1420586f613ec3ff84b5204d07be2f38bb511aa072c357871d1056325c68d824d060212f448f893d0c0e267c8af84c50be6143c9e541858f2a415401d40498162007400b800d001e1ccc18d804915c22c345688119157e100c5d283710b222a5436188e28093060c0ba80ff0bce2ed446a81cb0d5e1c74471876b105601246644183a65a3a6a0bacb13056a3a6a0a8cad9156e0dc454640b18162005c00e8625114201c41a9803b001a05440ba8a0d15c22c4c5868aab015a2afc2c8832b1f623a7468d8b470aa212f412682c9062219f46388a9482eb0d4c07f818302ea2ed421e8c97049a0e6c1cf418381fe0d4c5528b07041a329c46b824d097a10f4188801082a302c400b801d0c4a22840388353007600340a88ae116262aac0568ccd0fa218b47ef82a282a310a41ae88a10796003407f815102ea2ed446a843d0d5e169c4ed80fd1f7a05b463288ff0c1505d62178aa282a303fc2f38adb154a2c1c2c888d50d5e1adc35c8ba50f7a49446538087123e24c44cf813980121312058c017003a1894450807106a600ec399800d0856042c024c14b00922b8458680ad157e2a542c8871d1f9631c45d287690cf20d041a184750de5012613885e701fe012409c8bb516fa111c222891f133e02c475c800b040a2d3209ccad913fa2adc54685910c36037c2e2867d0cf22ca491c8bbd10be23f435b89ab06523e72024cb0700922ae2085c35322fe113c3f3404995b6164413885e704f61eec5de8c23203a1abc496892111c6252402485bb151e037c5d28343021604e2084c8d50d6e1ae45d28341192e1eec75c40718b521b0c6a484c90c1500ee3ca84d31972465a00ec017007600740a88071021215ec1d380ff265d0426007839d07624832007c7af21b608fc9ca8687035e4c9c43f8bf3001d01c61d087950e4e0d84731869d09020dec0388b80803b005c00e84bb04de084c6708185107a04240d9401d8076005c0ba883d003a16b41d38ab9156215ec084ccf50d66060a00ec35311420e84214842b06fe0df434e80f3053608e43db8109003a0d520bac35307421e541b088431cc61a740ba85870dcd00ee01d81510076084c25d801719c2061441e86f503050616243821282eb) (ReplayFast.packedGroup 6 0x4941148a8b195629fa114c67b0b2231c20d4c00d285239dc56741a3801a08a207dc00d157a049465180d78d86035a060c083018100b647e80df005a289c2e380fb0351030600680c1042a08240208b328183003411580c1034608a656f841928b5030606082288347241400682cd02960a144ee8aed28522a4c9888f1526aa4a3c43e80df207209d4250835f0346111485a4285801a090e4828b0284570034166814b13ba2af455a8abf155e200c5584229801a2c6458281ff86762aaa0d4c87d0ee20d041a1870082c31c5c04081611ced069e73d887c8317164473741858b222e920b2c6310a0903662d48ef6818f3b941194067862e137468540638fa63e340334045a1de5044142402196524824357880880372abc2c78ab0803316446fe400f9c662bfa006c00f0152003403180c70036003c051804511a600340c5802100323c3c19f80d90c2a325206ccba515b1031e063800e808b003c054800d008a018e10880630036028c47d8a610316148c0d9871d028501160228d4f001d0116022800f0152164400d80a311f6018c5308019067e22747068401030a0e9c1b8887d02ce2e6c1b38369035207fc06c8165087a46fc47886af0e3a1c8c57389111d02336a022c00f0036028c47d806314c2006419f889d1c1a10040548185074e234c00689ed15b22b6c5d283071e1e167c2ce804503522d1c2a689de82cb0f8c0b2846b03da069c4a941d7808242220a3c16703ae40e40a3410982ce2e6c08441d790f2135c24a90390e32061e0ea818706d5050e19f81d680c7003c00d80a3018e006419f818b1cf617fc4068d4f0152234c006887d00aa3c3c2c891bf008a2b5c56c850915b610f42a682f517f229744e68ce88037003c8f0801b02e206140d9800f113a4a3432785ff04de1f444068063051e050c1958e3310a2346c24c8579097a040a0c2c18b001d018e00791e1113a4a3447d9137031617fc3278175139621042c08185189e018c61e41758da213b44e291e48037006c0ba80218c26003c44e88fb237e4894022802108b616044cc41758036184c1ae800f113a0034166928d23c217fc0c58359101a05d4114861515d22b9c7588a9c84532a6c6668ada82eb062c44e928d0bfe2d448f0864f11f6012c1c080730a86151c3cf81750ae5034e1db823f01a6342c972422586960edc79e401b801e478400d42178e2a069484887410fd20e3437e805f1d39069624f870113360ca420281bd09b10616383870d0c7e41aa0bac4fd0da22dac8cc401b801e193c3e8889d251a23ec054800d226e006c00c85ff101a06144fc8ad70b22062c73d836510fa1f1402e8c0f068e0d140ba418b8bfe22742fa883913890616406835d015206142c88e9509ae2e6c0c5884d1cde322c7948347093e1434185418b81522e6c2c88e950e2e0d9443e805b0cfa0d1c2e283bf0e7e0344547821b2541061640680a913da2b6c38b890f270a322c79487c7199a3ec4236852b0a1e1434158822b0dfa29444ac84071266442c4cd4183935615f4114401b8c9e23ec44e80a908520d344668c4f05c20f5c738918508ae006c47541758a1e1bca0adc80d1bad04260848f8d0e2e02040a9ca27028f21f41a187010b8e0d8c93b414591fa265c1d48a268283108c497922082331c5c3ef82250e7d042664d8182809328dc04386d912de26044b482fb1ce60fea015c7df21f21cfa013c02b004e00a485489e4807f159c4f840178f2a0b12007c0170976003c01f800d0422241c10b85230092123c08488db0d5e1acc4318212821306cc38e848f00821ee4416820902122e842454109867e06cc38e91950425012600b82170a46003c02481090106005c00682110b2212ec221800f007e241c10986b31cd605c43fa8f7311a20ba421d880d11bd042600b800f04124a340a082170092148c25d803f120e04244688de50f3629b2084d28d028221fc0ba8433001a08444838b4f0316164443e8345068e0ab42c5879b101a34ea024c0170a46005c0078907097600fc3dc93cf02e220b41048049145a0a3a04ec09d089a0c140a34017801a005c570800f120e04243fa82430b22399c0a2811906a2005c00781091cce2b440a28abf1a2a3dca0a2c00f030a042600b800d15c2003c58287170212184c30a861b15de2a547338ad1028a15ec08c8abf080616dc43e4145856e4a32084c00d002e2b840078b0502122c3410b81a5105a1644946888115a21c5c506890710fa3a541a3858b02b605145558e7324a200cc5778625056e389c81b8a9513321b2c1df867702a500ce7398c9b0b221c5c14187410b8e170c0cd87170066126c26084828507127c380891514a219f45e1900c828b003c2c589070f6a253461f886b061e313c0a2884482b71c5c3e888bf02b61cfc16c821b1f2906965688717141a15ec08c8abf10fa02040b0cc9b1f1a3b8c51388fc8213005c5828717001a2b8400780c11556042410b8ad105b228b455f834b105a16447378e95068e056c483858b0f3621d453691d71bca30c446880d102c1056e3e88b4f0e7a062c38041098c2a020c577401f844e164438b8e6f06820d0c7c6874102ce1c0200bc00f120e005c3fa8243003e399c0ad81a50536164408488a7126904265648aad05962e8c5d28c97087a0cf41268109073e045c00842438f721a4446441a5801e))) (q (q (ReplayFast.packedGroup 6 0x1a3400680371c56007c1a9800d01d61264a14874081d71e6c318858b218605942f2804d029e210c075405da4061812022c05d18fe01144828020808b017400f800d162205f40228aec82fb00342cb86b30dea302c406843d26560d4c132829f073e12f452c40458f3a18c42c590c30bd60114133405d8042017414240e580b6088c1928ea106de11c41a181ed127e0392059c14911f90176010805d001a07fc58c405d8042007c02e817d01650526611814882fb16d47988926816700340be805d824a0034010801f0b6a28245548e2b006e0f2c02e87df0235017602e85330a6a14a43a090a910ee1c6c38c90d30caa253c0598914823700346118a09023606a420b8eff19c60d9c3a080b5031a064c43d834108c211ac3298477088a1adc60a41a9801a308c50488fd0293290c91a8bbc823700345048149023505963cd858b02c905260cd819d06dd046e157868a808b2e9c08d8e108043003455f8ab5157a007c0a487e51a4e19dc458819d008a168c0109390808b00344f28abd0cfe269c91c8c23121a0112010c2730041068e69387e5116206745be867f034623f491c8c231265068e1938dbf10ad066615586a28293003455f8ab513ca2af44d3814904e2498c09287bf1ac63244334819d11fa1bf44d0800b03fa07ec43e83870c961f320a4c00d157e2ad44f28abd003e16d40a488af11620664931818a833300340ce8abd152e269c55c89e50cfe013c486896912461d840418ab10b2e302c359844508be29ac12c812b0c32011a0c5c19d0e7e19a41698a1a804b00340124187994602a2022c97106622f8c760401f801a01140b88215003e09bc59a8208808b003400f8045155e2b5c56f8b3515b501160228153850a2ad2031ca53121a20ac5f1860112c61c841784045803e011403180a901462e3c00680a90b222c2c38a81479cee0712031c00d22060e9c02a8063166a40ec589829b160d018e0069103074e34c45888b19126a018a022c01f008a028c1d38153001a02a42c88b110f02051c52b859a808b007c022818702a70e9c0a98b350c2a2ba45c780d6830f00340228b19001a007c1d38b111f0a018a022c00d157a007c55c87e5117a16e455c8045157d05f6a1493c682a740ec0be802702a505f643c88770e361c640288186829300347a38abc803f003400f8215069e052206cc6770cf61b0c06c81608223329c64b8ba3060228ca00fc01f03462aba016c4211be622ca00fc00d005a02a400f822b1605007e016801f045602a2077c67b00fa038a00fc00d005a02a448080a3003e225c567833f0315007e006802d0102162c00f8e7b0152164448080a30b362bb40778d4d1cee13b40be8ace81030034273402d805a2c1400f81a901022b940cc861b151600343128b03022e2e3c0884199801a2c0c4fc81990246038c1514199801a2c0c0038ac71516037c87f827302c2064633b87be82c316a436186250b161c244ea866e810300345818afd13f2163c30a806501021c7c39083a7239a107c03081d5132a3e9a040c58f0c2a246457e8f2713f202043dd858f10fa0d0c1a0842d14e64722040c00d0b1e2c0c43e834306822bf47e591cd0de64a2c994402d803e06a4016819903220e9c0b08b0d0e2a28340038081198640ec0328ad111fa289c43e83430e02042c827874082c30e9c00f80552076058414d85e7024608345514191801a2c645858715074e02040c8887d0b220a8e36180d883231c54415863f0322045c6118110833306a41d3801f03320a8c5068b0d15de1c5430a81538102054a151c05520760a6c57391cd04eb4a3c52f4199801a139c006801f16161c5457693110b3600b413a81a883230664138819113910666006871514122aa47158c9d033109d6006840d097a2724077402d8352007c016827482131c544158912805b00340848b19141a2a541d6861b00590426084814b00aa40ec016861b151a0a6e38a882b21aa297a084c00d1526186c1d68625001a103425e810907a909d600682cd04ea2c645068a95075a00b213ac2cd04ea019402a903b005a0eb41978a8d0b1e3c9c48c8912805b40ec032808102a621dc43c871500a21cd40168a8c82a740ec0328cc302a623f213ac00d059a2824549931116162bb438a887d26aa4d345b8849f02621eec0c741a9803e06a2115c67b0f7d06a655f800d156a2adc55e89d721aa15dc4f281251f5e1efc5c288b111ae23543b4868505a628ba00fc01f014b0104104800d1666085200fc0a5003e01ee480882f0f3618fc2c5807b10e621ac27682e70549007e00f8aaf014a003456f8ad701c20494850815d1535058611380812076019486b91fd11fa1c041c440c19232299a00fc0a50182007c07d800d0c2a166c57293170fb642840ae8a9c803f029406083a70352241430b801e82231b0c2d4860a803f00345818a090c522aa40b0801f159e1b0c2d48273022106a60d48905018106a600680c1014a2bb4a149311001a139c077815d877a0572077c00d160628245548e2b003e428473787dd0fbe0d040778741137217040ce8ce28183029455f80c10c2a2ac407dd3a90f363c2c7088336818303ec558801b001a2af455a89e5251e24644d38b68814b003406080a9014602940d4821504220104291867b081e22da0d4c0c10146068c0548901014a028c1e085910352) (ReplayFast.packedGroup 6 0xce205bce990b461a3431a80b70bbe3b6484280f51c610d6642e800713d22b041b18ac2837b035c008c011014901c645787c50cee2022008c1bd06a200445868ae1041a283455f841900e22bbc787861518c622c4342871d058230845d289bb0262080626092db0bee072448d86c080e3083455f827306bd00461a8807113ca2abc1218ab700222ac400d86151dae24643dd8c6d14cd00460388ab706a22abc0de8faf0e3a16a436185e70486279405587bb11ae235421e844706a63bdc49e80110ab215743e287cf0ee60b041008eaa80e30d44038835913fa088456c8ae708320d8e8e688b10fc64a3c5298b3a86b30d64128822704161c748ca8341068636bc088435986c600fc032835916650d8e4f68ad306c310645998c630f9236bc29a8a1b03360da41a0834302210d7e06c8c6280e30ce40de82730c4a01c20dec1bd05ff083455f82d1800e2b420dec1bd056708242918007042906f61af8351037a090c113815504ce100c15941bda72206f44f28aaf156e2ab4558801b0886185452a88b10892344406041bd800e4e4456489e915862b048e682ff1e4e22c43428a5f05aa0b443a68c6b037a1eec45d435f86a20d7c2d486c30486089c0aa833f08060dc477b822a86bf0d7c55b912f15590d7e9c88351069e001c458806517962b241acc7bb13810d566fa8bde86a3027c19c40eb984203ac47e434f844e001c560433b916619dc3764339804e0292006c00d0d5906b600681ac866f00343e1432f801a0f92196c00d0799000e0068002864f0034a16402f801a00ba17fc00d05fd08be006822e819700340654325801a33b2191c00d081900f6006803c8633003447b4315801a3432188c00d22e10c3e0069266861700346984305801a349217ec00d19d50be600692a685e3003498942ef801a4c4214bc00d052d0bb6006930485d70034a1442e7801a367a171c00d06710b7e006926e85b3003493e42d3801a4eb2165c00d27710b1e00683c8858b003437242b7801a3c52158c00d1e6d0abe0068866855b00342cd42a7801a49c2152c00d0ea10a7e0068f6c8537003416f4293801a49d2142c00d26e9099e006932a84ab00346e24253801a314a128c00d1411093e0068292842b003410a4243801a2af2115c00d1525089e0068ade844700345884221801a2c2a106c00d1631082e0068aec83ff003421c41d9801a2c0a0e2c00d155105560068ace82a71fc463c404f800a2c12013c02702a500d646a88af0c8e1f12013c027003e16d401a80a9014605540e28055041622440ec820d2076013c59989690fde24ac11081ff14822ba2110c2270c621dd2105c00d003e009c01a80a302aa071410586cd0b42187430384bd26090836003805503b22b2a0e2c035038a320c05141c5801a00d4480801f004e028c0aa81c50416225c567833f080618742d0836901a21784231849906662fc4719420b801a1c540548aed0b2e051a0e2c00d0e2a028c0548aa9038a163443d859719da343a0e2c715028e028a0aac00d0b6a2c2c4fe8926806b0034013801f02aa00d40e2910283b31c5481d87e51a4e2e4c60888b10cd208840ce847f18ed07162da8055124d00d60068155006a009c0e2805503b20bb455f41ff8e2a165c81c887d0262130461c830304a90766423827103ab275c86a8715277e075488a844714aa32c416741d58e2a20ac4eb8109010e10744be93c1116507160aa802719062ada0d4c1a90826449a0d4d39f0e2a20ac86a8913143e44c20aac00d004e2c2c38a8b19157a00d4138801f13ae00345858b1914123db420688d511ae12f435781cb146e26040aa8aed19da24da0aac82b031e259437a82530859046e5f6913911f900d601a8027003e16d40aa811a82d323f424d896d28e105560928e7b21422784493411b824a009c55f8ab7152e3ebc2eb88d502d209441279091143a22c45b688d7079e261a01ac00d004e2c2c38a8e2b15522af400f85b5278e00345858b8d0a661c5458c882b13ae28247b6840d11aa235c7da8e73039610b408d893c804f009c01a82850145009e01a80a3003e16d40138927006a028c00f800d015250a40a3859702aa2bb20a3c00d028d011600692b0806b007c0108035160a003458c85b5141a249a01ac1a9008a00d4010800d21a2211c00f85b525624b143df8fa1084231dc5f28531109a38cc9cc41a9808a00d40c9c00d1606211c93a88f724122ca45b382fd0ab213cc0e58e50831b1fac075c67f115d011601a8021003e03ac022417d8d66224486888b100b20a9c53540eb966a03aa029c5a100a503ae42393990dea2b9468f8cbe808b007c022803480a719642699048808b003459489ef0d5e402201ac035001a2c4401084190a7500d601a804500a603ac00f414f8d1a168c38489d50cde157c43f86711b0e176a075c79d0c62162c861868d0b46099407880eb029e38442d983eb19ed053e36491910e1103ae006826523261e74318858b218603c443f847b0bb638446c381d880a7007c3ce86310b16430c2d1868d003a384413983730302014a01bc00d159e4cac19f8403126a33c49e18df505f215844bb90fb06590076139801c806b00340108243001a008401a8905162100d6022801f006e049434685a30f36162c31890c3041603ac9848273006a05fc0c08e110e5e3cba01bc021003e)) (q (ReplayFast.packedGroup 6 0xe00180cd00c6007c031810b21a200b44fe8ad915ce14e413a410b801a2c1c5008adb15d2106479391cd18c622c43428a5f1b5e1eec073c74d05aa24cc6358d5e80c700344f28ab715723c7c55787ed176a111429c80ab00c5007e06680e7003e434401689fd15b22a8c52384191bea14e4032832b14a60cc45f18854805b434440b8bb50832318c59982570a6a00b452980ab17c620ac74e817c803f09c407380cd003e1ccc00390d1034227f456c8ac9083214e4055810b02a224ac546834112ba08b463541a1a1a209c45da841918c62ccc12b8535005a294c055882b02fb1aac82140e7801a10640668adb160e02ac5c78c6316661eec6fa82a3151e03fc3d688d5046e24ca066c00d019a0204110830b004e235435780e704161acc06140e78c3a24dc25e82ec819b003407385b5074e06840668419036243446318b3304ae14d40168ae7178a05f4474402d883237d491c8817023600b450d832b195906c61d3800d160e2804574882111aa1acc1b0402d8236286c016887906821dac4158eb883430e9c01380cd034206c2066c3a7019906c637681e50362083a0d0c00d0c461abc0d0830b11a90686013800d0dda19dc46a88b308323c7a0c2c0250a4505ee357807082b71abc12541439eae36cc086411584e61c9c44d410d89a61e5465c8d01036d03ee5be818d17f90196868853900ca243207ac5a10d1a283a078c6bd1d6d039e0d08ab681cb001c56540cd801a0284013400d801a03343b080e504120f1c1d183a5101a20bc708828f053206d425d91b508a20a2a072c00d019a07bc1ab8e62819b02940068003874e000a063c25d26c50036006819f018e003412380b906a2003405480252722032e88080fa818f0034063882f09b63612063c00d048e031c480889702aa02a4110871d06a2050c11340c7801a240444b824701520d4400dc007003502e6054820b0442165c38e814680df03440f240118996380a006c35101ca0034008833900de02e416680c701960a5402683530f22210c393858b050218dc2288f8681970d4c00c87910e4e3034064c26513ce36b41cf84bd020217da063c0190426082c5588a8715a619ec63840b980de003405c8338818b082c37a815b1be102e63c880b906a61c9c2c586490c7e1974140811308a236ec1cf8d0713d605ec4408dff01ce032c50340b98e4e30344f383bd1b5a387a037c35101ca004406282cd05fe01bc05c80f4818b00440728351001a057419c863f0b16197407883370f221c9c4458673018a03240668ea703c207c4086815909ca1e2c3c3838b101a078c3578d2b11aa031a07dc34f155d039619c800d0f22039436780fb0229055e2288012822b162c31284d30f2647aa072ce25067102e600389e903722b02006c00d014900de38e88af0f8a191c13d400d801a004419c8733013e00dc55f8243156e2abc558867b0d66473460592f725b611142238184806f027c01b820d00ef2e3c5704037813e00dc12882210416089c3598c0b1e4e0cbc46a8445088e13043b1818f0262465201bc09f037a2e3c04f8ad310421bd2006c33901ca00dc0088229001a0a5404a811f08a202e2006c625013e1e9c2c586cf012a07c431081151dea1c24307800d045e055c03b84e5144a1d6c39582bc8453189410ec3531c4e047c228944d22bd055e72f8c8d02ad0396072820d157e10640088339013e2d5a072c0370796004419c809f01ca27941218ab7155e070633d8591116622bc20d841d0f764074611811b12e214cc2948c1320c503963128339013e1e9c2c580370022039410e81c1052a013428184cf099600542b28d4a843b088456c822915190706138809f0e660704113822b0b22186c06f871d18e221f433c83410686171c3dd901d18461bcc75c84750ee507065c7809f13da224459987bb17da3082072c339013e00440728221037b2e3c56c40e5806e03941a9811718120054227839f049a0b7a072c3390022189c091809f171e27b454d8419116619fc3dd8c2301ca046a0dcc62b21fd061679384c1037103d610582671815031e168820c806f0ce404f8011006e090c556913d155d02de89e8ae0806f0ce40088037000e0cfc04f8221012f061411340378672027c00dc15523022b02008c3390022006c01b8273016e025c0bf83530756413448180c6806f0acc00dc3390022006c01b80b702fe1b2404b833901ae09cc2c5885d018e19dc347869312060adc45981c1080236242d7853f01ea013431b851881eb1e4411e8d870ebd031e0bf86c90f221c9c00e855f092648a462d40b7806e38443c887270b16031c05b8de31205031e32480f4816f162c70882730f221c9c063804d0c6e48a46f1807502f208cc05b866e818f384413981bd002a098c83981c10fee031a0dec27323261b14144825f049500de01b81f102fe1b2404b82730f22162c31f865d100a1c240e0868f1206146429f94010b5d03d63cc85ae806f162c31f865d006d02de3628518806f1c9c32487910e4e216c419401b85fe004419c8037155a035c42e8ab1155e1854121809315622794557801b239a4a3c76b891914ce287c761403780220ce442381bd01ea0944105815504ce00dc2018cf1126a36bc19f93c308d6158451d8953016e08ac2cc8d7f204a087205bc123016e07b4770822681eb06f4008939106b2) (ReplayFast.packedGroup 6 0x326051800d01922b2404f80dfa27a2b62064d12f019103666048c348193032404f800c8193028c4f481c11581028e05180c9050903365d180050569032e4ea870c8147003405180c915a210245708a0d161a1c740658f0f15de18544588081184226ec10086fa8197102445887d117a619dc15186c30b521e9c312858b01b2181c384887f099e275444a875681930324564932d081227f445880cb1842235c6fa8a42819303340518021014603245fd8f2710421c746538c9717461af41ec93290bd20c0448f86ff1dae26a44e085110f8903362f380c997f61c7464b8ba31056345a051c0c3001901de5868b1325ce02b445788b1021e0afc38e83d30c9621f2037c001047e4442010c03f13d9006e6328000801b009c010800d00ee2bf2006c01b001a27f4564932d15ce2f4c05180cb273e22f460587ef1435003600d871500aa4efc4eb800d00de06a406480f101960422037cac3252e2b040558daf0c2a299a006c05521aa00340d487db00dd032e2218a54819310242218354801b00042da87151056275c9df805521aa006c561800d1b5e046c0c781090b46264c20e88b30cee066c6568197271a2a0c30c813d04f209dc3a093ed025902e674a834712320442052c0010c6234ca040c6851f85006e013801b15fa2c1403bd25f1745006e00d8081161a2b8450680768103006c04089fd15924cb456c80a388122f4c52a8683273e33c449a8df51d3e11a2040d0d500aa02040d4812500dd020600187151056275c9df805521aa006c2f38ac1001a046c52980ab054623645ef892b125e051454181e903920f7443e861b026e0ea405a893080ef2b440928715198622bc33d806f8e2a4efc45788b12122104c63b849f11fa16e437d401b8036009e0aa820d053e24d200dc01b004338e4568401b8036008402a802700aa2b2454c8ac721aa01a64eb8f4d023500860108221041a00040ec871510560554224861d0b4238d4032827126d6100413381ff1bea2ed423482c31c290196000823b046245841f440599a4e1f9433b81268043168430e80210036000c1388055004e2c345828715277e10245e986770d0219fc2ed84990e821bf41a28e9503f632a2013c40917a622f4221846908d61a0433f8d11121a28ea010cac9158e00840c885da8043126409290908037168430e85e70d1a3e7c2ed86c31c4e0f54951855f1b0e144c772400d864e2b244f48ad1158e211c0ea400386ba00060068003000208241348001003612ec01280010565006e000821500360034001833910ba0844137821304120a346d78059247201944b8401b8672006c001800d11a60c6a00dc001042a003467081ce8003000c00680011cc600c40a54007a4720302000c001000e2a5c00680011572028c121914921de3332003c0010146000c0108007156200340008ab901462afc02c824313ca000ca0a880d11ae2c6c37a932f022a2abc29c8a52800f000c00080a3004200040518abf0006505405c880d265d00060038069044e0e9c006806f04160ab41778223004e006c10680a902ce00040e2832b037601dc012815480ef100c19f830718f611c41b881ed12a6255449981cd0f55000605482ad04160bbc00682230006279ca3e8077097a08ac0aa8147065e17dc20183070e461c9435880008037001c03483a7001a01bc10582ad05de088c01380030ec236bc02c92390036063c4b28077038a0cac12c8003074e009c003806900de0bbc10582ad044e003400d8077044648e46d78059031e264c492835307961ccc23380470f2a048c1539059052a19dc2988843094a11cc0ad8b8680ef0d4c064941480df001c00183a7004e01bc52d820c80df001c0348227001a088c12883a7004e000c3b09239003602e40e2832b00de2df46118591126625c40c7892112ca096403b816701021054486867918e2011a040c3a7001a001c1118003004e006c05c81c5247610f40a140778c36011a037c007074e009c040801b800600340aa82b11c3224d2003c00700d201bc00d802500ed006e034801b000d01be052806f000d02e6a0a89e71b5a40f2052c069000e10640068d2e80df10641d388b30d02434412b8df5247203ea003c069000e02a44d1800d08320e9c4598b330a6a095c5898adb15d24a3c5238df50d0a297c22280e6800f268c1d3800d000e16a40548b1300de2b2a040c5a900df000c01387270f2a050c22891ec80d30e9c013885d0007029400180a900de020411385910442000c034800d060a0bb45fc8765028d02060018069083201bc0548025019501be001806900de02e4037800300d2009404080df000601a420c83a7004e02a40c688b30d02001c45890d104ae2b0c016892b265204c437b836701a2086c51e406f800601a41d38027004a03340aa8403067e01bc1b440df800e2b22066c00300d210641d3833b004d02060018069004a003407240638dea030a001c0a5001a000c711820c805b282c42581971219000e00680cd00060944121822104460c2c1138bb511aa072c222802d05de082c793932907f900b60068223176a099c1a986af087a179c016822b022e18a41cf8fb70c1d00b6121800d044602045da84450396186c06f802d00c6007c194841521160b541b740638c36072c41f852f109a117c29983d0805b3b840b388791a89007e1288a2f1a35)))) (q (q (q (ReplayFast.packedGroup 6 0x29a007c125117a00040218125001e4a647d0800d0152295c3698ac3004e2a643a7859710b1015e000834b076e1e8c6de8bad072246cc8f888b0801f003c02d800f0086015a003cac115864a5c6798006801f010c006800f066e0a1405b83f680f300041a583b70f460ebc6de8f99175a099403c92ab245607742a0831101222542007c0430b4625ac33b8125050a18c42ed8499001e322c0fc40cd882206744088b2916ce0f3c29340b780020d2c9018d1c80a718c402940438002003402186d30491029e09280b68133000439393fc812b026404a864481374f34560406d800245844298074808700042c5800d0f36020c02c802d00860fbc026806d0e4e4ff491486370502192403a8519012a0cd40448019012622bc3e88cd510de126440685c307b22b82049c67b040a2b82044c9030d921f02036c00d005a020c02dc12500b622f4568405b804222f45608ac310062b1a021c001001a0d2c2c5879b004618fc1dc8281108602540f89121022636840ac870901d219dc32e87be805b000402c834b0b161e6c318802d009a059402186eb00b60cdc02f91610ba2176461883d711161dfc437405f800218c41a5858b0f360294397826b0f32464466e87090e9236ea02dc6310b161e6c346814f014a1b243cc4059800209941db87fa805b000442e834b0f360574016402f901a4f7a016c0f70772210c51a400d800200b402c822b00da082c30c800d0152165c01782230442055412886e3173a0224113809300b6076402f81c5047e436c3d782a501a23b243af405f8656017c09440898456186405486e3015208841118b9d0b2e094404480a1038a0c149948bf9174a0d1c4344089800218c4110825103b21c5474a887d068e02240e28ccf076e0e545198e3503860c1c2008c3c8113000411081d90e2a0d2c128832b013617dc1718c390606040436b824d12660e7c21e8967032a1274044909081371304519886928bd01b60168059045600bc111815504420034054806d044e186c049809b00020884111825101a60714195830505da3a747d883ba8137000c0548591044209440ec871509ae3a540f3887d212220641a381a48127058c33e8407013501b600086cd0c4a372c1118bd50b4224dc71a84bd0996070c039806d03ca12dc317808f1672365c1c782e10be501b646381d880b3000401680a7041600bc006822102aa088c12880a900b2089c1568b9d00b607641b6816f0389016e0018b9d0b2e1c5459e8e95232a0d1c10b805b080e303c183828280b3000431f802d0442012c3218e7d043609541738499112500b6017800d0152024c02c806d005e03341668021001a02a40738ad915822b4c54284090dc633cc45e8bd3031a2e7401686810ab60b22036c001001a0164036862501a60034366802f00b202a406f8093023e0034054818d00b22b644f68ac1117a10241958bd31f8200b4238867726b23a7208fc059005e003405480e795b619ec6da40cd800200bc0368059001a0db4053800101520d2c1dc80cd227a0be2066c00115822b0c33d91011aa642ea049c67b255101b602c802f001a02a44b5867b266d016602c802f0bba024c00084b700d9024e01780590142024c7808ac88127000402c84b7005e2b2c5e9867700db283c45e87d114210166017896b0cee02940fb8631001a02a4340867f00aa024c06680e71f82243408f8121024e01649688afc80b304b4036805915c904b64d68619053a2e7436b857d10aa3b0499f4127a5a22a2a090c001076e048208fc6310d9a2f542d0811f1f4633e47e940e7800601545648ac721961c5440c8c11277e1d3c37e40cd95fe38dc5654093800239f420092c4809704fc00040339402038c56d402f801a024c1108155005e012c019822b038a240438e82510152234c2c580cd0f4e027c10582cd1e1e025c19e8345068e1b8c9288a330ede1da42fb824d101a04041cf845923f100ce049804b005e00340aa81d9045608840e2890104a202a42c580cd0416165c30c81a7067a0d141a386e324a200cc5198227187217dc6f78631049a0404357839f08b640da025c00d1202039c0498221005e0714006815503b2240412880a90146489411382ad0416025c1a28347006500be049800d005e00041b6800d00020f0c480858b0f6a18fc4e4804b1a9a1414242940d09da27fc626410b8e260002064c7a90191037e54d913d15310326000834b047e208c31e90db272a0edc6308255035e3a1c03a89c5066620d42c19166814f04540064093801a042c09680a70f4e027c097800d0152032406f82cd227a024a064c2cd00420034054801915922a0c56180c915322b043f18b9d053a49443b88126825f0004480863d02ea21fc12d412d82160334006409380422b4c5e9840901261fe40df8b9d0d02049e49980ea822b0624000410b814e003407dc90101cf000431f858b0f4e0d2c0e383b9025e48a49fe837520ca04ec1888710814f0494053800d0152039645e80c8819b05cc48086cd1212142a064cca3158102de45e80768067494401940a7814e0034092800102e624042c586311c6a35cc82040a7801a028e00080f702e6190c73e82e923b101de00080a7158d009e54186191585003601380a3001a02dc03b8ad0816f003405180b713fa2b242258b06816f0334006c0a3001a0324568809f016d) (ReplayFast.packedGroup 6 0x1c5400383cb024a390439f92512006087ca3840778f7e015409288b1033a0064341807700df39ec57e841b00dd01de00181251cf6015400383cb0e7e16e439e93bf034e127c49581fd07ba0d2405d8077251e36bc8e48109098d01de573806f90562262033c007005a0a8c018806716aa2b82018c0310001019e3df80552762049473d88b110562e8c00c841b088e2da2018c79b00460a042289120805b000413980f70b4618e49c685e10d321a542548075252608d40c082dc80333e8456b80e10315005e2c48708801f003c50040078002001c1d080170152006434e8031005a08fc86d9395054a06bc20081ff05ca031c03380c9128e039a033c16b000100b601680318032001c1d9822a805b0494003801901a60004003871706960e84010402780020e541a586df138a29d48f284d5073100660038027003201e40168017015202dc84e80b88033006407d8016805b012c00c402780020db400cc0170152001c00c80b7004e00b405c867b12d500b60008019000e0d2c00b83a101ee190c73e8a35046a022c18881ff23a61154987863509da50fa013c0070032009c05c8017062a061c05b40278146005a00cc00100060d2c1c280170152129c00c86d3035a009c128815503b2089c11182ad0416088438a84d71d2a246c0229091170a0bd424f81070df6060a013c001002e06b41a58385024602a4013803312d6039433d8c7c804f000400b81ad094e0d2c1c280a900fe026c89e802680430234000401780ee019c003802d0d3a01bc01880b9004201e405b839d002e037c8ce858f0b9e29c203bc02d000e0ec454c4067800e00b401880b9004201e405b839d01de205c033919d19ea173c35d85390fda0212033c007005a1a741d0806680df0004003802d073a1a74010806f05ee001c010802d073a00c405c8079016e037c8ce85cf0b1e04ac48c88b900ed01e61d88aa480df02dc1d885fa80630004003802d0d3a39f432182e903fe06ac18880f70042093c1d086391a4617942788710805b0004003802d00624e5486d81af03fe0b9403c83a1047e0d2c63082a50042093c34387af00de3a1ca2282a909ea15c413084f11b421c3a018c001000e00b4010803123ea2eb40ee845d061a099406983a1242a086c487814c80f300044118007005a008403c803187660bf2016c021006200041b68001014e09c40108327055e129c14b85cf0c2a00b4078820c814f04d400040818d1e1b14289855e80ef00041a58007074201da016c6150b1e00b40ec80a7044100b6040802c81f3168430e8fd8814f1c5405340f18006163c76b802d161a2c145898c110e2a01449df8e950df900b602a928f01e222e4583802d15fd03ce000811301d20562010c0070042016434e839d0002008c1a583a10f3618fc32482811086341c0f88113087a056407484cd1aaa1e1a076c1c5076a08aa010c0070742008434e839d00ce467404a80df016e001c1d0869d01da2ecc09185cf07622a6c07180010f4e162c31f922927fa2fec03a86af100903b600380ef0b9e03b2077c3b1154503b60038f27076236bc3dd8a9915362a844b888bd1dae054a06fd19d0c2a02e61d88a9a812b00041a580f71cfa190c31a813f146a09541748311040e476403a85a303e6162c1cb8709012a3682033c0010696019c18b85a7022e18a4950837d007211740e9907b0c16183c079825509d2094c1c940218002001c01083b30e2608aa010c0070172037c08580cd050e000400383a1004208fc77392e48043001c1d98021059a2a0c5438a8b150a4e7c76b8daf0211037e0008007094e03340038287076644bc54140d387662a2a05cc001000e0d2c1c283a10172034c1d982b881a7001c1d0868d018103361d98a8c818300041ca86311a6638d412e823103860ccc15040b980020e541a5861d1c4e38d4032837d03fe0ccc150825d04c21bba05bc3b10389029e05c887c81271b14270409191b203bc3598ad28077000440a8c08805b4e7c084400d8f4e3732003c02d000e0244105803b02aa003442e8227055a067c00080030152165c1118251044a03b40e2832b037634d4236885905b64d4c49989ab097d0246006803b14b600b201dc00702aa00340168003000203b40ec82510da6071452b820b033e088c169832b1a6a155401d8469032a10042028091071a36fc29582928123000410582ad0c3239f4115403b8aaa110421f891f136240d4645402f887a235c40681da805b001c0168223041a099c5b3402d800200340168007041a099c0178c0b04160cdc1a5803a805f001c016800d041a05543c880990e4e48a403a8281011224d4772802e805b001c1068267001a00b4605805b8106082a016c007041a099c0aa800d005a089c06b82ad05de035c1058daf03b2094417593d301f100b6016800c8087163c0604027a5a22b5a007cbb11f41001e0068043001e217400380a9255219ec5608b6315b5001e006800f10ba010c01392a901260034007885d0086009c142802125520474342800719e21abc33b87950e4e024402d82cb0abd0246013800d001e2174021802125520a1408e8685000e22c4066929880b700043e882c50eb212d42558241047205dc03a4027801a003c3ca87270086134c7ab8f07255615d40864007801a003c42e804315a22b2c04d8006801f00041a5800f0772)) (q (ReplayFast.packedGroup 6 0x2c3410f925114f205a2004ce7b024a0084017800900d21a7445788b10836067402a806100de2b845558b0d152a077c7878aef0d0649442e0891b121a01ac4b8406f80c2002403b4061800e09cc092802f00c101a60038273005e0b34030cd7302c100f6017803c8013001c1398e7b024a0f2c2da85a3115e22c40ce80550836018439e873f0cd224ac497899300f2087c251800901e211e2030ce7b024a2bf4582928b02f609ea01ecfdf15c100ce0348f3a8043001c012802104e2049473d8033108e050402592c5115e1cfc20e841b0d0604bc0fe85b910f900ce73d8125004209c401988b100aa1efc01e819d0cf61a0c20d8061135201f4037873d093e1cfc1c381fb025d01f67878b050e7e060c43e4033804200ca01ec02f150a2b8456b803d15b100ce003808d207e031c0ab8015005e00ea010c04f024a001c0638e7b011a00cc010804a80f322bc458819d0b6a4efc0b3873f125633640974033800e023408f8032809f0094003404b95fe013c57e40359cf62c149458034807b0ecc0ea4033a2c20302017c033007a001c017804b05a60094187404b829e022c0198007018e012c012820d02da082c3598079044e236421e8e8519b501e601981d9005e04ec10d82eb0e7d012e019803d044602a40c9820c805f022c0198007018e05ac0258177004a0834017820b055a1acc5e088d8805f00cc003803d004a08340b5808b0446031c0858ea302ae10f45da82211b0600ba021c43d021900ce0198043000e009403e807919462b8203cc07d0066010c01e80791946175203cc033008605b46518ad280db068c54d4043800e09cc04e80c70116008c094804301c605542d7809b022e09ac9a380df271e0fb4040404381d201b4054816d007a0114021807900fe300c5778a0d1e1e0cac30a885710b2411a03fc079008603a4036807f0b9e054203fc16d15ca27c48ce8a9d1a4e0cac3418685134e333469a9239103a212452980da80f3010c074806d13da2a6c56b88af1162269c2968c76808703a403680a902da00f40918b1315b62a9403c8a0115d201fc45791cd11621a1420d928f008624745298daf064205ba074c15d013b001c03e809d01d200940be40e9813a00cc651409d800e09cc054809d00fa00cc0b680c70116054c0aa868f021205040ba86151162100406f80c9013603a42d784af0a2a125c280866a82eb2b9c0028aee82832b640028ae08213001c04e81550d1e00f4054824f162603fc46a863f0b0e408204ec007004a027403e8108813b01f404e803302da00f40548297055e173c0c38175167e31240a08c02830f00cc01e807d055e05b414b86151162424c2c785cf16262c1c57f928f1232106c489409d829e001c04e8025029e001c063813f021300cc01e8ca3055d02760548109000e031c09f8271006605b401e8297055e173c30a88b1212602740ba8b3f1892206420d8465071a215a04ec03d015205b414b85390066185445890930b1e001c1e5885902ea2cfc624809d0e2a30444b39195030707f409741758066054630a88b12126163c48c92390836299a084c007018e00cc0b6803d162628045838ae91162100420d841d02a236bc0848afe806705d40bb87d5006505f6019816d15a62b647918ae0806705b401e812300fe00ca0bbc00702d605543e8803d018e02a4347824f0c7e12d42c381650a961c1c2d785150cce03a41ed4175809605aa0b7c9570e9505b6042800682d700f4022412988a204a20a0c8190e9d000e001814080030894000416780060c220b2d0270001058e9ca800082b72094000415985ee00020aac6e70001008e011800082a7071c0004151930a00020a7c36d0001053679e8000829730b4000414782da00020a2c7370001050e4118000827f0e14000413d8c5e0002047c08f000104ee321800081d303a400041359c6a0002098c3e7000104be00186fc825b436c0004129a2420002093c3c50001047e9da8000823b1df4000411ba3ca000208bd1530001044e5d68000821b47d4000410b9a160002083d06f000103ee838800081ef41b400040f1800624c2077c0031271039e001893a81c731d400040e18696000206fc37d000103661bb800081a70e0c00040c986fe0002063c34d000102e62128000816f109c00040b58482000204dc2390001024611f8000811b0edc000408b8772000201ec007004a00f2028cae700a2163c48c405195ce2b642c7812b14c900f601e8007008f00040e392290dcd00f6028807d03b2042c05b81c5041a089c0918007079600c40428221055a0bbc10587bb0e2a04ac48c8933031e4f4c43e8921008e00f40458c8f017629ca01ec00304160ab41138251007a331c05a849f10d224e40fe827e811708843dd8971130625bc00383cb0d1206740cb829f08e23ed45bd86d880fb019c003406d80021a342d1938c80a301440858123000e00c4033808500da2bbc5068ae10c2a038a036c12300d201f403680e31166024456b8ad90836111c20e8108810b00041dc834d1a163a8c08b815701b101b603493b100fa22bc459841d05ae308c3dd810902362b5c8e68ae480d319ec33f89ed15362b5c0348ad880cf00043218e7d05d2109c036405180ce001c016810b054600c402a8077160a2aac5708f0f15de2c3405580510e2a3d34030892f123626a44ba8b051e9a) (ReplayFast.packedGroup 6 0x31c00583a1001e002c001802f050e00bc34e8007019a051400283b3151d003e0a6869c8017000c017800b026200d40078037007a2b8484e8b12806f003c01a802f0006002c09889dd227200dc570867b115e3ea43e888a4807b44e401789dd006f05240758c21131d00d60058003006a001c06382730e4e038c2d7809b04d6086415d87950b6100d6001800700531e441398727018e038c2d7809b04d632e450380210f1202dc6d683f8801f002c42e80028017002c017800f006e00fc93680291dae163c01a92e7162602b4426885916360e3201ac03f006a2b9c58380ab251e47346d7923919e63ad201bc00f0016000c0178037005200f45068b0d152a4b9c58980ad0c3222bc087884f057e030c58d868105e60a745dc403d8016003c0148037000603fc031402982ea2ba2007c00b000600a400792e70d36010c458400f9d3603fc0078005140200d2014c0030016001c1e580370052283458692e7162602b4457810f01ea2d1c0c68b1b0d020742014c00b005200de0a08ada8053002c74d80ff001e3a5c357861f1ad1003e583894708be34da005c029005e002c936803f0b6a000c01b8b0d152a2bbc78780ab171601140078ef30079011692887f91556010e2008162807b001c139802f152a000c06381e9020a02f4035846b2392034420084bd025a051c06987a70b161b6c08184ab030100de017926d007e16d4028803598ba02ac38e8ba31056111c007c93312e2308445788b10d062192005c0290006003c0178a9501562c342da803d141a179c00383cb003a19ec2c890ff115e2e9406a8c21058203bc4cb800b0aae483a007c003000e007433d85912202328c2e482d70156003c30d8fa90a6602ca007c02f001e2a3200ec0c704e616a400e8cff0e5213240c080cf028a056c06c866106261b52014c003005e001c063802900322b6457089ed15a637a494d87bb192e329c7938daf0dea4ca43d38145049a12f42c5891f009a2a6c27f89a910d212ac64380af05561cac04d8218801f208400740338b42187409a80f8805701cc05a80fa8053000c003801915b22b844f68de9253623543b486af097a1de400e9139001d007613985a91a91006604f8002801f1eec4e080368013164430d84b28007001c012800903b2001c1e5820d18ba000c11182d9061e0a4c18c920916523ec400c4003801207640078227005e08ac64d861b04a2211c00181c5023200a447e80dd0066164400e4029805600a4004820d18ba290c49988d50d76016a019c02f108e000c0268009038a00a4175800f044e08ac1d9861b03b2001c0638f1d03d6037409b81010f36035c2c5820b05de006c85a8c0f063e09e421e84990e7e09f43e89343073d00ae0048029041a308c6d780d70415000e0148009041a003c113802f045631740ec8c9b05d60ecc30d8251000e0f2c1388043182e23640158003126625dc47e81eb059d000e12881e903924e8c0014029801208340078227005e08ac62e81d919360bac30d8251000e0f2c1108323053e325c415827b174628dc0e5896f005204647da8a2f05f628ac06e86d916ca191c2e240298012003c175820d044220ac62e827b1746072c0438969064628dc4c08c97053e057c04b83fa803b19f42e2401b83d6424c238401983f6261a007c007004a003c004801904460834022830f16ce010c1694019800e00940178009045600640078761000e0f2c1068c230036082c2cb86b30c32302c6f7812b175e02fa00dc05d001d006600780070d1a006a007c007001e0094004820d053e235435786b304160c946b38322801f002411082eb03b2001c1e580a9041a0a7c46a85d713ae0c8c4158ba303960122004c04f003200a400780330f7e002433d8034801300243df8019258a100406b80070cee00bc127801d110a16bc13580530266198c4ea8dbb00961c2c8dc85691a79014e13980c706b5007600382730cee00bc063801d00a604cc02a809304da113c1cf405593aa093c335804b0e1614dc2b184f924fe1462029c273018e0c4c049866e8097093c065403595c22b5c0368ada806700240928056805300d40198029024a006401788af258a1a0433f800f0836243447e814915562a545778b13199a165c30c829d19a100d62d0812500320024017824f115e19dc30e8fd30bb604d4820814b09de014a019c125001200cc0178007018e0234089810d024211448a8808f0192100445840338012001c063808d207e055c32c80148053001c09280091ae6006a00cc125006622c47d087bf033a006433f867b083602cc5704019806a0494017800900663e843df88b100321a0c0ce8007079600a420d88fd009a012c5828aef1c823c3c7378d63093207f4073827d017617c2025c1251162106c3df8683033a3e84004804b10022b92025c8b1083623f44d0802f009a001c13984010e2e38cc24c849f04fa0e1c2688198806b035c0044033824a00bc01488af0cee013400486310dd6017a00dc5a304e6006c8d3814b0e5a060418e402980b20022010c17f0f36464c7c18753099a0602004c04f0042049473d800900964b14457819d00aa4efc39e866911fa268434d80ff1d2e05242798b6c801304940108009005200cc4574029801239ec0928021000e0f2c2da8035115e22c439f867f0d02106c01488fd12561cf44c981491556))) (q (q (ReplayFast.packedGroup 5 0x9f2005c0110016005e0048003002e005665182108017000c00b80a90976007c10982111b5e05c400a890b0012002c4d380ab0dfe23f200ac0030012002c21e8017015212ec00382110036008c2918273008205c44d388b10f7e1bfc52984010cee15343518d0911c22d2c010826d0029008e35f8008803f035c003401d8006001c3cd80e10c7e022c011803110860a0429181f101e6364c49a4017800e21740018009002e05c400380590c6201343758d5900bd006e02c8006802f005c03d8006802f019c05380070116056404a401180060b1a003c0070022000c054821100820614004867b081222d2008c0090006001c02080250a46102445a800702e6004433b80071202162c3188135208100460518006801b023430f8026800f000c0048007001a003e10880411945003604f800e800f000c0078017001a004425d848f028a011c00388c5020e09cc684817901fa047403a40078b161e9c3fb868f096a001c0b281031c96092a00bc00f003a0032007c003001e084c25d80170d660fc200bc003036612ec0078011042636bc79380170f7625c200bc0030012084400b87bf0012002c34186851219005e0048003134e05c2008c003001a09cc0d984bb005a429434685a30cde275489f400f8012000c0b884bb0366003c14792fb1e9a004400181b30976006c00b86b904f5006e3df8008802f002400586810cfe243480e8970801f003c00680190c3a168409a8065011a087408f903f01f607d48b08039002d006631280c7011a087481f800480230024001800d036605c438a84bb0d8616a41398041091e01c2007c085001b000c2918003052212ea005c003051900260018214800f1ca4006400580760052001c007004a003c01780050456002c113861b041a09440018007018e00040e280ed0022088c91c832b061e2d9c5948e9d1f6214bc378890d0012006c13984eb04150046017822b044e186c10680070052020c062400f800a0884017822b0016089c106800707961eec007822306160cb417882ed17f21c747d8855d146e25bc4c082fb1dba1f3c00f847d0012321a007c0050442083400582270f76001c1e5829f0e3a325c6538ba31056111c48f818f133e003c2c886f5174a080c09c80ee801f001410680030016089c017822b04422e8c22387bb0e3a20ac043896904f6329c51b8981097a325c14f861b04a2001c00e83fb04160bbc1388fb50f4e162c088810301aa3b22005c00310ba0064002822304420834001800b0286003c791820a801f001c0638033017202d4069813d0b421874713802b00e63bb428d934700221232005c0c300050016001802f000e) (ReplayFast.packedGroup 3 0xc0048211011a02440968127029e1ebc07b80fb01a203f443f8019059a40fc63390ff0101004e003800b000606cc25d8817000a02841478011199900360b8802525a2148a002c0090016000c002828f02e21f9475881b2800b001c004800b00060a6c05481710fca005400380090006002c14d8005001a04840b887e51ae60292006c0070012000c005829b015205c43f280e1004a04fc0724005802e02340708115001a001422d8012802f116408d4011800e002400184528017001c001826e800f001c0cf80030016010400b400b8006002c003879101321c9c9148075097600041408649011200747728d87009a)) (q (ReplayFast.packedGroup 2 0x1c0058003000a000442e909d0421000600580030012003400040078152000600280070006002c008800f00020fca007c003001605c425d8245000e001400184bb19c2231408640058006002400980a9001e002c00180050366050c147832b03ad004e001800b000a06cc25d88170026004449a85230162) (ReplayFast.packedGroup 0 0x12)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2476414 : (runProg 6 (evenMask 217) (s2476414,get4 s2476414 0) p2476414).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z742 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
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
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2316 := (m.upC 44 1 [46, 36, 60] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 60, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2568 := (m.upC 49 1 [48, 51, 53] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2685 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2686 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3144 := (m.upC 60 1 [62, 56, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3251 := (m.upC 62 1 [60, 54, 46] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h48 h52 h53 h58 h59 h61 h64 h91 h100 h112 h122 h123 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := posOk (f:=f) (i:=53) ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mpr h53)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u96 := (R u32 Z1587 32)
  have u36 := (R u100 Z1799 100)
  have u117 := (R u53 Z2700 53)
  have u57 := Z2912
  have u121 := Z2913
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u143 := (R Z3460 u205 205)
  have u148 := (R Z3512 u211 211)
  have u150 := (R Z3528 u207 207)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2476414 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2797,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u1 Z804 1),Z3931,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1481,Z2201⟩,⟨⟨(R u7 Z295 7),(R u121 Z2940 121),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R (R Z976 u52 52) u148 148),Z4016,(R (R Z976 u52 52) u148 148),(R (R Z976 u52 52) u148 148)⟩,(R u1 Z1659 1),Z2339⟩,⟨⟨Z474,(R u112 Z3298 112),Z474,Z474⟩,⟨(R u7 Z1127 7),Z4150,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u100 Z1849 100),(R u112 Z2477 112)⟩,⟨⟨Z625,Z3555,Z625,Z625⟩,(R Z1319 u122 122),(R u112 (R u100 Z2042 100) 112),Z2633⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u53 Z2817 53),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z854,Z3948,Z854,Z854⟩,Z1500,Z2252⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u121 Z3138 121),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z999,Z4041,Z999,Z999⟩,Z1710,(R u112 Z2367 112)⟩,⟨⟨Z522,Z3351,Z522,Z522⟩,(R u32 Z1168 32),Z1905,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z661 70),Z3661,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u121 Z2093 121),Z2682⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2855 u117 117),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z889,Z3974,Z889,Z889⟩,(R u32 Z1537 32),(R u112 Z2268 112)⟩,⟨⟨(R u65 Z396 65),Z3198,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R (R Z1056 u69 69) u117 117),Z4079,(R (R Z1056 u69 69) u117 117),(R (R Z1056 u69 69) u117 117)⟩,Z1760,(R Z2406 u48 48)⟩,⟨⟨Z556,Z3415,Z556,Z556⟩,(R u57 Z1225 57),(R u70 Z1946 70),(R (R (R Z2565 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3757,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u91 Z1411 91),Z2135,(R u53 Z2710 53)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2891,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u91 Z929 91),Z3996,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u32 Z1590 32),Z2309⟩,⟨⟨Z440,Z3241,Z440,Z440⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1827 100),Z2427⟩,⟨⟨Z580,Z3498,Z580,Z580⟩,Z1275,(R u7 Z1978 7),Z2594⟩,⟨⟨(R u71 Z732 71),Z3905,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R Z1450 u61 61) u157 157),(R Z2167 u122 122),(R u53 Z2761 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R Z2803 u117 117),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z824 65),Z3935,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1485 32),Z2218⟩,⟨⟨(R u71 Z301 71),(R u121 Z2944 121),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z980,Z4023,Z980,Z980⟩,(R u65 Z1675 65),(R Z2353 u48 48)⟩,⟨⟨(R Z495 u27 27),(R u112 Z3307 112),(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1139 71),Z4155,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u53 Z1860 53),(R u112 Z2483 112)⟩,⟨⟨(R Z632 u69 69),Z3602,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u91 Z1351 91),(R u112 Z2051 112),(R Z2642 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u53 Z2821 53),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z863,Z3958,Z863,Z863⟩,Z1514,(R u112 Z2256 112)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3155 u117 117),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1003,Z4046,Z1003,Z1003⟩,(R u100 Z1721 100),Z2372⟩,⟨⟨Z532,Z3373,Z532,Z532⟩,(R u32 Z1178 32),(R u6 Z1915 6),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z670 70),Z3670,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1389,(R u121 Z2102 121),Z2686⟩⟩,⟨⟨⟨(R Z164 u36 36),Z2862,(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z896,Z3978,Z896,Z896⟩,Z1549,Z2280⟩,⟨⟨(R u65 Z409 65),(R Z3205 u122 122),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u6 Z1065 6),Z4084,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1773 100),(R u112 Z2412 112)⟩,⟨⟨Z563,Z3427,Z563,Z563⟩,(R Z1237 u27 27),(R u70 Z1951 70),Z2570⟩,⟨⟨(R u7 Z704 7),Z3866,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1427 u96 96),(R (R Z2142 u58 58) u170 170),(R (R u53 Z2723 53) u181 181)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2903,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z937,Z4002,Z937,Z937⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2318⟩,⟨⟨Z450,Z3251,Z450,Z450⟩,⟨(R u70 Z1100 70),Z4128,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1832 100),(R u112 Z2464 112)⟩,⟨⟨(R Z601 u5 5),Z3505,(R Z601 u5 5),(R Z601 u5 5)⟩,(R (R Z1292 u58 58) u154 154),(R u71 Z1994 71),(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨(R u32 Z745 32),Z3911,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1454 u61 61) u157 157),Z2175,Z2766⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u53 Z2808 53),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z832 65),Z3940,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1490,(R Z2222 u123 123)⟩,⟨⟨(R u71 Z309 71),Z3096,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z984,Z4029,Z984,Z984⟩,(R u65 Z1682 65),(R u112 Z2358 112)⟩,⟨⟨Z504,Z3319,Z504,Z504⟩,⟨(R u71 Z1148 71),Z4163,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1874 u5 5),(R u112 Z2487 112)⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u91 Z1360 91),(R u57 Z2070 57),Z2674⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2838,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z873,Z3962,Z873,Z873⟩,Z1526,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨(R u1 Z370 1),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u53 Z1022 53),Z4053,(R u53 Z1022 53),(R u53 Z1022 53)⟩,Z1727,Z2393⟩,⟨⟨Z538,Z3380,Z538,Z538⟩,Z1196,(R u6 Z1923 6),(R Z2537 u117 117)⟩,⟨⟨(R u70 Z677 70),Z3696,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1393 32),(R u121 Z2109 121),(R u100 Z2690 100)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R Z2882 u52 52) u184 184),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z905,Z3982,Z905,Z905⟩,(R u91 Z1572 91),(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z421,(R Z3210 u122 122),Z421,Z421⟩,⟨(R u6 Z1073 6),Z4089,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1778 100),(R u112 Z2416 112)⟩,⟨⟨Z569,Z3446,Z569,Z569⟩,(R u121 Z1252 121),(R u7 Z1965 7),Z2580⟩,⟨⟨(R u71 Z717 71),Z3897,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1431,Z2148,Z2753⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2909,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z951,Z4008,Z951,Z951⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2326⟩,⟨⟨Z457,(R Z3260 u123 123),Z457,Z457⟩,⟨Z1110,Z4133,Z1110,Z1110⟩,(R u100 Z1838 100),(R u112 Z2468 112)⟩,⟨⟨Z609,Z3521,Z609,Z609⟩,Z1296,(R u71 Z2002 71),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R u112 Z772 112),Z3919,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1462,Z2188,Z2771⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2812,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z840,Z3944,Z840,Z840⟩,(R u32 Z1494 32),Z2233⟩,⟨⟨(R u71 Z313 71),(R (R Z3102 u122 122) u123 123),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z991,Z4034,Z991,Z991⟩,Z1693,Z2362⟩,⟨⟨(R u91 Z512 91),Z3323,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1155 71),Z4167,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R (R Z1901 u69 69) u117 117),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z650 6),Z3644,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R u91 Z1371 91) u123 123),(R u57 Z2078 57),Z2678⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2849,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z880,Z3968,Z880,Z880⟩,(R Z1531 u96 96),(R u100 Z2264 100)⟩,⟨⟨(R u1 Z379 1),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1035,Z4059,Z1035,Z1035⟩,Z1736,Z2398⟩,⟨⟨(R Z551 u140 140),Z3386,(R Z551 u140 140),(R Z551 u140 140)⟩,(R Z1214 u96 96),(R u70 Z1938 70),Z2551⟩,⟨⟨(R u7 Z688 7),Z3749,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u91 Z1404 91),Z2122,Z2695⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2886,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨(R Z924 u27 27),Z3988,(R Z924 u27 27),(R Z924 u27 27)⟩,(R u91 Z1578 91),Z2303⟩,⟨⟨Z431,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z431,Z431⟩,⟨(R Z1079 u150 150),Z4117,(R Z1079 u150 150),(R Z1079 u150 150)⟩,Z1786,Z2421⟩,⟨⟨Z576,Z3488,Z576,Z576⟩,(R u121 Z1260 121),(R u7 Z1973 7),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3901,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1439,Z2161,(R u53 Z2757 53)⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z2927 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z963,Z4012,Z963,Z963⟩,(R u1 Z1649 1),Z2334⟩,⟨⟨Z466,Z3292,Z466,Z466⟩,⟨(R u7 Z1120 7),Z4138,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1842 100),(R u112 Z2472 112)⟩,⟨⟨Z616,Z3546,Z616,Z616⟩,Z1309,Z2011,Z2626⟩,⟨⟨(R u1 Z795 1),Z3925,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1477,(R (R Z2195 u59 59) u171 171),Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z2800 u117 117),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z806 1),Z3932,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1482 32),Z2209⟩,⟨⟨(R u7 Z296 7),(R u121 Z2941 121),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R (R Z977 u52 52) u148 148),Z4018,(R (R Z977 u52 52) u148 148),(R (R Z977 u52 52) u148 148)⟩,(R Z1661 u161 161),Z2346⟩,⟨⟨Z478,Z3301,Z478,Z478⟩,⟨(R u7 Z1129 7),Z4151,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u100 Z1850 100),(R u112 Z2480 112)⟩,⟨⟨(R Z627 u69 69),Z3557,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1320 u122 122),(R u100 Z2043 100),Z2636⟩⟩,⟨⟨⟨Z35,(R u53 Z2818 53),Z35,Z35⟩,⟨Z856,Z3951,Z856,Z856⟩,Z1506,Z2253⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u121 Z3143 121),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1000,Z4042,Z1000,Z1000⟩,(R Z1715 u36 36),(R u112 Z2368 112)⟩,⟨⟨Z527,Z3352,Z527,Z527⟩,(R u32 Z1172 32),(R u6 Z1909 6),(R u57 (R u53 Z2505 53) 57)⟩,⟨⟨(R u70 Z664 70),Z3663,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1386 32),(R u121 Z2096 121),(R u100 Z2683 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z2856 u117 117),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z892,Z3975,Z892,Z892⟩,(R u32 Z1538 32),(R u100 Z2269 100)⟩,⟨⟨(R u65 Z399 65),Z3199,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1057,Z4080,Z1057,Z1057⟩,Z1763,(R u112 Z2409 112)⟩,⟨⟨Z559,Z3417,Z559,Z559⟩,(R u57 Z1226 57),(R u70 Z1947 70),(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1415,(R (R Z2138 u58 58) u170 170),(R u53 Z2712 53)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2896,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z931,Z3997,Z931,Z931⟩,(R u32 Z1595 32),Z2315⟩,⟨⟨Z442,Z3245,Z442,Z442⟩,⟨(R u70 Z1095 70),Z4123,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u100 Z1828 100),Z2434⟩,⟨⟨Z590,Z3500,Z590,Z590⟩,Z1277,(R u71 Z1988 71),Z2606⟩,⟨⟨Z735,Z3906,Z735,Z735⟩,(R (R Z1451 u61 61) u157 157),(R Z2168 u122 122),(R u53 Z2762 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R Z2804 u117 117),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z826 65),Z3936,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1486,(R Z2219 u123 123)⟩,⟨⟨(R u71 Z302 71),(R (R (R u121 Z2945 121) u122 122) u123 123),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z981,Z4025,Z981,Z981⟩,(R u65 Z1676 65),(R Z2355 u48 48)⟩,⟨⟨(R Z500 u27 27),(R Z3312 u96 96),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1142 71),Z4156,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1863,(R u112 Z2484 112)⟩,⟨⟨Z633,Z3611,Z633,Z633⟩,(R u91 Z1353 91),(R u112 (R u100 Z2054 100) 112),(R Z2644 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2823,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z866,Z3959,Z866,Z866⟩,Z1516,(R u100 Z2257 100)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3158,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1004,Z4047,Z1004,Z1004⟩,(R u100 Z1722 100),Z2374⟩,⟨⟨Z533,Z3375,Z533,Z533⟩,(R u32 Z1181 32),(R u6 Z1918 6),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z673 70),Z3689,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1390,(R u121 Z2104 121),(R u100 Z2687 100)⟩⟩,⟨⟨⟨(R u100 Z187 100),Z2863,(R u100 Z187 100),(R u100 Z187 100)⟩,⟨Z897,Z3979,Z897,Z897⟩,Z1550,Z2281⟩,⟨⟨(R u65 Z411 65),(R Z3206 u122 122),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u6 Z1067 6),Z4086,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1774 100),(R u112 Z2413 112)⟩,⟨⟨Z564,Z3441,Z564,Z564⟩,(R u121 (R u91 Z1246 91) 121),Z1952,Z2571⟩,⟨⟨(R u7 Z706 7),Z3868,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R (R Z2143 u58 58) u170 170),(R (R (R u53 Z2724 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2906,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z939 91),Z4003,(R u91 Z939 91),(R u91 Z939 91)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2323⟩,⟨⟨Z451,Z3252,Z451,Z451⟩,⟨(R u70 Z1102 70),Z4129,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1833 100),(R u112 Z2465 112)⟩,⟨⟨(R Z602 u5 5),Z3506,(R Z602 u5 5),(R Z602 u5 5)⟩,(R (R Z1293 u58 58) u154 154),(R u71 Z1997 71),(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨(R u32 Z751 32),Z3912,(R u32 Z751 32),(R u32 Z751 32)⟩,Z1456,Z2177,Z2767⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R u53 Z2809 53),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z834 65),Z3941,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1491,Z2223⟩,⟨⟨(R u71 Z310 71),(R (R Z3099 u122 122) u123 123),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z985,Z4030,Z985,Z985⟩,(R u65 Z1684 65),(R u112 Z2359 112)⟩,⟨⟨(R u91 Z506 91),Z3320,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1150 71),Z4164,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1880,Z2488⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u91 Z1365 91),(R u57 Z2072 57),Z2675⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2839,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z875,Z3965,Z875,Z875⟩,(R Z1528 u96 96),(R u112 Z2261 112)⟩,⟨⟨(R u1 Z373 1),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1025 u5 5),Z4054,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u100 Z1730 100),Z2394⟩,⟨⟨Z540,Z3382,Z540,Z540⟩,Z1202,(R u6 Z1924 6),Z2541⟩,⟨⟨(R u70 Z679 70),Z3742,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1394 32),Z2112,Z2691⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z2883 u64 64) u184 184),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z911,Z3983,Z911,Z911⟩,(R u91 Z1573 91),(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z424,Z3211,Z424,Z424⟩,⟨(R u6 Z1074 6),Z4113,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1780 100),(R u112 Z2418 112)⟩,⟨⟨Z572,Z3469,Z572,Z572⟩,(R u121 (R u91 Z1255 91) 121),(R u7 Z1967 7),Z2583⟩,⟨⟨(R u71 Z720 71),Z3898,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1433,Z2150,(R u53 Z2754 53)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2910,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z952,Z4009,Z952,Z952⟩,Z1640,Z2327⟩,⟨⟨Z459,(R Z3262 u123 123),Z459,Z459⟩,⟨(R u7 Z1113 7),Z4134,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u100 Z1839 100),(R u112 Z2469 112)⟩,⟨⟨Z610,Z3522,Z610,Z610⟩,Z1301,(R u71 Z2003 71),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨(R u112 Z778 112),Z3920,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1468,(R (R Z2191 u59 59) u171 171),Z2779⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2813,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z845,Z3945,Z845,Z845⟩,(R u32 Z1496 32),Z2239⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R Z3104 u122 122),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z992,Z4037,Z992,Z992⟩,Z1698,Z2363⟩,⟨⟨Z513,Z3324,Z513,Z513⟩,(R u71 Z1156 71),(R (R Z1902 u69 69) u117 117),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z651 6),Z3645,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R u91 Z1372 91) u123 123),(R u57 Z2080 57),(R u100 Z2679 100)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2850,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z882,Z3971,Z882,Z882⟩,(R Z1533 u96 96),Z2265⟩,⟨⟨(R u1 Z382 1),Z3186,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,Z1744,Z2399⟩,⟨⟨(R Z552 u140 140),Z3388,(R Z552 u140 140),(R Z552 u140 140)⟩,(R Z1215 u96 96),(R u70 Z1940 70),Z2560⟩,⟨⟨(R u7 Z691 7),Z3750,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u91 Z1405 91),Z2124,(R u53 Z2703 53)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2887,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z925,Z3993,Z925,Z925⟩,(R u91 Z1579 91),Z2305⟩,⟨⟨Z433,(R (R (R Z3235 u61 61) u64 64) u191 191),Z433,Z433⟩,⟨(R u70 Z1086 70),Z4119,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1789,Z2422⟩,⟨⟨Z577,Z3489,Z577,Z577⟩,(R u121 Z1261 121),(R u7 Z1974 7),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3902,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1440,(R Z2164 u122 122),(R u53 Z2758 53)⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z2928 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z972 u148 148),Z4013,(R Z972 u148 148),(R Z972 u148 148)⟩,(R u1 Z1650 1),Z2335⟩,⟨⟨Z468,(R u112 Z3293 112),Z468,Z468⟩,⟨(R u7 Z1122 7),Z4139,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1846 100),(R u112 Z2473 112)⟩,⟨⟨Z618,Z3547,Z618,Z618⟩,Z1312,Z2014,Z2627⟩,⟨⟨(R u1 Z798 1),Z3926,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1478,(R (R Z2196 u59 59) u171 171),Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R Z2801 u117 117),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u1 Z808 1),Z3933,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1483 32),Z2214⟩,⟨⟨(R u7 Z297 7),(R u121 Z2942 121),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z978,Z4021,Z978,Z978⟩,(R u65 Z1670 65),Z2348⟩,⟨⟨Z481,(R u112 Z3302 112),Z481,Z481⟩,⟨(R u7 Z1130 7),Z4152,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u100 Z1851 100),(R u112 Z2481 112)⟩,⟨⟨(R Z628 u69 69),Z3559,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1321 u122 122),(R u112 Z2045 112),Z2639⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u53 Z2819 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z858,Z3952,Z858,Z858⟩,Z1512,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u121 Z3144 121),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1001,Z4044,Z1001,Z1001⟩,(R Z1716 u36 36),(R u112 Z2369 112)⟩,⟨⟨Z528,Z3353,Z528,Z528⟩,(R u32 Z1174 32),(R u6 Z1912 6),(R u57 (R u53 Z2506 53) 57)⟩,⟨⟨(R u70 Z667 70),Z3665,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1387 32),(R u121 Z2098 121),Z2684⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2858 u117 117),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z894,Z3976,Z894,Z894⟩,(R u32 Z1543 32),Z2276⟩,⟨⟨(R u65 Z403 65),Z3200,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u6 Z1060 6),Z4081,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1768 u36 36),(R u112 Z2410 112)⟩,⟨⟨Z560,Z3424,Z560,Z560⟩,(R u57 Z1234 57),(R u70 Z1949 70),(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z701 7),Z3823,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1416,(R (R Z2140 u58 58) u170 170),(R (R (R u53 Z2721 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2899,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u91 Z933 91),Z3998,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u32 Z1598 32),Z2316⟩,⟨⟨Z443,Z3246,Z443,Z443⟩,⟨(R u70 Z1097 70),Z4125,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u100 Z1829 100),(R u112 Z2462 112)⟩,⟨⟨Z596,Z3501,Z596,Z596⟩,(R Z1290 u154 154),(R u71 Z1991 71),Z2610⟩,⟨⟨Z739,Z3907,Z739,Z739⟩,(R (R Z1452 u61 61) u157 157),(R Z2169 u122 122),Z2764⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2806,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z828 65),Z3937,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1487,(R Z2220 u123 123)⟩,⟨⟨(R u71 Z303 71),Z3052,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z982,Z4026,Z982,Z982⟩,(R u65 Z1679 65),(R u112 Z2356 112)⟩,⟨⟨Z501,Z3317,Z501,Z501⟩,⟨(R u71 Z1144 71),Z4157,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u53 Z1866 53),(R u112 Z2485 112)⟩,⟨⟨(R u6 Z638 6),Z3613,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u91 Z1354 91),Z2064,(R Z2645 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2824,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z868,Z3960,Z868,Z868⟩,Z1517,(R u100 Z2258 100)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3178,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u53 Z1013 53),Z4049,(R u53 Z1013 53),(R u53 Z1013 53)⟩,Z1724,Z2380⟩,⟨⟨Z534,Z3376,Z534,Z534⟩,Z1186,(R u6 Z1920 6),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z674 70),Z3690,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1391,(R u121 Z2106 121),Z2688⟩⟩,⟨⟨⟨Z188,(R (R (R Z2880 u52 52) u64 64) u184 184),Z188,Z188⟩,⟨Z898,Z3980,Z898,Z898⟩,(R Z1560 u27 27),Z2283⟩,⟨⟨(R u65 Z412 65),(R Z3207 u122 122),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u6 Z1069 6),Z4087,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u100 Z1775 100),(R u112 Z2414 112)⟩,⟨⟨Z565,Z3443,Z565,Z565⟩,(R u121 Z1249 121),Z1958,Z2573⟩,⟨⟨(R Z709 u143 143),Z3895,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1429,Z2145,(R (R (R u53 Z2725 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2907,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u91 Z942 91),Z4004,(R u91 Z942 91),(R u91 Z942 91)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2324⟩,⟨⟨Z453,(R Z3258 u123 123),Z453,Z453⟩,⟨(R u70 Z1103 70),Z4130,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1834 100),(R u112 Z2466 112)⟩,⟨⟨(R Z605 u5 5),Z3517,(R Z605 u5 5),(R Z605 u5 5)⟩,(R (R Z1294 u58 58) u154 154),(R u71 Z1999 71),(R (R Z2617 u52 52) u179 179)⟩,⟨⟨(R Z761 u48 48),Z3917,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1457,Z2181,Z2768⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u53 Z2810 53),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u65 Z835 65),Z3942,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1492 32),Z2226⟩,⟨⟨(R u71 Z311 71),(R (R Z3100 u122 122) u123 123),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z986,Z4031,Z986,Z986⟩,(R u65 Z1685 65),Z2360⟩,⟨⟨Z507,Z3321,Z507,Z507⟩,⟨(R u71 Z1152 71),Z4165,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1883,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z647 6),Z3641,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u91 Z1369 91),(R u57 Z2074 57),(R u100 Z2676 100)⟩⟩,⟨⟨⟨Z88,Z2840,Z88,Z88⟩,⟨Z876,Z3966,Z876,Z876⟩,(R Z1529 u96 96),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z376 1),(R (R (R Z3182 u61 61) u64 64) u190 190),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1031,Z4056,Z1031,Z1031⟩,(R u100 Z1731 100),Z2395⟩,⟨⟨(R Z548 u140 140),Z3384,(R Z548 u140 140),(R Z548 u140 140)⟩,(R Z1210 u96 96),(R u6 Z1925 6),Z2547⟩,⟨⟨Z682,Z3743,Z682,Z682⟩,Z1395,Z2117,(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R Z2884 u52 52) u64 64) u184 184),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R Z919 u27 27),Z3984,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1575,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z425,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z425,Z425⟩,⟨(R u6 Z1076 6),Z4114,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1783,Z2419⟩,⟨⟨Z574,Z3470,Z574,Z574⟩,(R u121 (R u91 Z1257 91) 121),(R u7 Z1968 7),Z2586⟩,⟨⟨(R u71 Z721 71),Z3899,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1434,Z2152,(R u53 Z2755 53)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z2911,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z954,Z4010,Z954,Z954⟩,(R u1 Z1644 1),Z2328⟩,⟨⟨Z460,(R Z3263 u123 123),Z460,Z460⟩,⟨(R u7 Z1116 7),Z4136,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u100 Z1840 100),(R u112 Z2470 112)⟩,⟨⟨Z612,Z3524,Z612,Z612⟩,Z1306,(R u71 Z2004 71),Z2623⟩,⟨⟨(R Z786 u96 96),Z3921,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1475,(R (R Z2193 u59 59) u171 171),Z2790⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2814,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z847,Z3946,Z847,Z847⟩,(R u32 Z1497 32),(R u112 Z2250 112)⟩,⟨⟨Z315,(R u121 Z3132 121),Z315,Z315⟩,⟨Z994,Z4038,Z994,Z994⟩,Z1699,Z2365⟩,⟨⟨(R u91 Z516 91),Z3327,(R u91 Z516 91),(R u91 Z516 91)⟩,Z1158,(R (R Z1903 u69 69) u117 117),(R u57 (R u53 Z2499 53) 57)⟩,⟨⟨(R u6 Z653 6),Z3649,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R u91 Z1373 91) u123 123),(R u57 Z2081 57),Z2680⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z2853 u117 117),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z884,Z3972,Z884,Z884⟩,Z1534,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨(R u1 Z386 1),Z3187,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R (R Z1053 u69 69) u117 117),Z4061,(R (R Z1053 u69 69) u117 117),(R (R Z1053 u69 69) u117 117)⟩,Z1746,Z2401⟩,⟨⟨(R Z553 u140 140),Z3390,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1216,(R u70 Z1941 70),(R (R (R Z2562 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z694 7),Z3754,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u91 Z1409 91),Z2126,(R u53 Z2704 53)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2888,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R u91 Z926 91),Z3994,(R u91 Z926 91),(R u91 Z926 91)⟩,(R Z1584 u96 96),Z2306⟩,⟨⟨Z434,(R (R (R Z3236 u59 59) u64 64) u191 191),Z434,Z434⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1798,Z2424⟩,⟨⟨Z578,Z3491,Z578,Z578⟩,Z1269,(R u7 Z1976 7),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3903,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1442,Z2165,(R u53 Z2759 53)⟩⟩,⟨⟨⟨(R u7 Z292 7),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R (R Z973 u52 52) u148 148),Z4014,(R (R Z973 u52 52) u148 148),(R (R Z973 u52 52) u148 148)⟩,(R u1 Z1653 1),Z2336⟩,⟨⟨Z469,Z3295,Z469,Z469⟩,⟨(R u7 Z1124 7),Z4147,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u100 Z1847 100),(R u112 Z2475 112)⟩,⟨⟨Z619,Z3550,Z619,Z619⟩,(R Z1317 u122 122),(R (R Z2033 u36 36) u48 48),Z2630⟩,⟨⟨(R u1 Z800 1),Z3927,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1479,Z2198,Z2794⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R Z2802 u117 117),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z821 65),Z3934,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1484 32),(R Z2217 u123 123)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u121 Z2943 121),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z979,Z4022,Z979,Z979⟩,(R u65 Z1673 65),(R Z2351 u48 48)⟩,⟨⟨Z487,(R u112 Z3304 112),Z487,Z487⟩,⟨(R Z1132 u151 151),Z4154,(R Z1132 u151 151),(R Z1132 u151 151)⟩,Z1852,(R u112 Z2482 112)⟩,⟨⟨(R Z631 u69 69),Z3560,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u91 Z1349 91),(R u112 (R u100 Z2048 100) 112),(R Z2641 u123 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u53 Z2820 53),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z860,Z3957,Z860,Z860⟩,Z1513,(R u112 Z2255 112)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u121 Z3150 121),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1002,Z4045,Z1002,Z1002⟩,(R u100 Z1720 100),(R u112 Z2371 112)⟩,⟨⟨Z529,Z3372,Z529,Z529⟩,Z1176,(R u6 Z1914 6),(R u121 Z2516 121)⟩,⟨⟨(R u70 Z668 70),Z3668,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u32 Z1388 32),(R u121 Z2100 121),(R u100 Z2685 100)⟩⟩,⟨⟨⟨(R Z163 u36 36),Z2859,(R Z163 u36 36),(R Z163 u36 36)⟩,⟨Z895,Z3977,Z895,Z895⟩,(R u32 Z1544 32),Z2278⟩,⟨⟨(R u65 Z405 65),Z3204,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1063 6),Z4083,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1769 u36 36),(R u112 Z2411 112)⟩,⟨⟨Z561,Z3425,Z561,Z561⟩,(R u57 Z1235 57),(R u70 Z1950 70),Z2568⟩,⟨⟨(R u7 Z703 7),Z3854,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1417,(R (R Z2141 u58 58) u170 170),(R (R (R u53 Z2722 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2902,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u91 Z935 91),Z4001,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u32 Z1601 32),Z2317⟩,⟨⟨Z448,Z3247,Z448,Z448⟩,⟨(R u70 Z1099 70),Z4126,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1831 100),(R u112 Z2463 112)⟩,⟨⟨Z599,Z3503,Z599,Z599⟩,(R (R Z1291 u58 58) u154 154),(R u71 Z1993 71),Z2613⟩,⟨⟨(R u32 Z742 32),Z3908,(R u32 Z742 32),(R u32 Z742 32)⟩,(R (R Z1453 u61 61) u157 157),Z2170,Z2765⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u53 Z2807 53),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z830 65),Z3938,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1488,(R Z2221 u123 123)⟩,⟨⟨(R u71 Z308 71),Z3095,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z983,Z4028,Z983,Z983⟩,(R u65 Z1681 65),(R u112 Z2357 112)⟩,⟨⟨(R u91 Z503 91),Z3318,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1146 71),Z4162,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u53 Z1869 53),(R u112 Z2486 112)⟩,⟨⟨(R u6 Z641 6),Z3632,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u91 Z1356 91),(R u57 Z2067 57),(R Z2646 u123 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2837,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z872,Z3961,Z872,Z872⟩,Z1525,Z2259⟩,⟨⟨Z368,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z368,Z368⟩,⟨(R u53 Z1019 53),Z4052,(R u53 Z1019 53),(R u53 Z1019 53)⟩,Z1725,Z2382⟩,⟨⟨Z537,Z3378,Z537,Z537⟩,Z1193,(R u6 Z1921 6),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z676 70),Z3691,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1392 32),(R u121 Z2107 121),(R u100 Z2689 100)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R Z2881 u52 52) u64 64) u184 184),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z902,Z3981,Z902,Z902⟩,(R u91 Z1571 91),Z2287⟩,⟨⟨Z417,(R Z3209 u122 122),Z417,Z417⟩,⟨(R u6 Z1071 6),Z4088,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u100 Z1777 100),(R u112 Z2415 112)⟩,⟨⟨Z567,Z3445,Z567,Z567⟩,(R u121 Z1251 121),(R u7 Z1962 7),Z2579⟩,⟨⟨(R u71 Z714 71),Z3896,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1430,Z2147,(R (R (R u53 Z2726 53) u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2908,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z947,Z4007,Z947,Z947⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2325⟩,⟨⟨Z454,(R Z3259 u123 123),Z454,Z454⟩,⟨Z1105,Z4131,Z1105,Z1105⟩,(R u100 Z1837 100),(R u112 Z2467 112)⟩,⟨⟨Z607,Z3519,Z607,Z607⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z2000 71),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R u112 Z769 112),Z3918,(R u112 Z769 112),(R u112 Z769 112)⟩,Z1460,Z2183,Z2770⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2811,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u65 Z837 65),Z3943,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1493 32),Z2227⟩,⟨⟨(R u71 Z312 71),(R (R Z3101 u122 122) u123 123),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z990,Z4032,Z990,Z990⟩,Z1687,Z2361⟩,⟨⟨(R u91 Z510 91),Z3322,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1153 71),Z4166,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1889,(R u57 (R u53 Z2493 53) 57)⟩,⟨⟨(R u6 Z648 6),Z3642,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R u91 Z1370 91) u123 123),(R u57 Z2076 57),Z2677⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2841,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z878,Z3967,Z878,Z878⟩,(R Z1530 u96 96),(R u100 Z2263 100)⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1032,Z4057,Z1032,Z1032⟩,(R u100 Z1733 100),Z2396⟩,⟨⟨(R Z550 u140 140),Z3385,(R Z550 u140 140),(R Z550 u140 140)⟩,(R Z1213 u96 96),(R u70 Z1935 70),Z2548⟩,⟨⟨Z686,Z3746,Z686,Z686⟩,(R u91 Z1403 91),Z2121,(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z2885 u52 52) u64 64) u184 184),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R Z922 u27 27),Z3987,(R Z922 u27 27),(R Z922 u27 27)⟩,Z1576,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z428,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z428,Z428⟩,⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1784,Z2420⟩,⟨⟨Z575,Z3472,Z575,Z575⟩,(R u121 (R u91 Z1258 91) 121),(R u7 Z1971 7),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3900,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1436,Z2156,(R u53 Z2756 53)⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z2926 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z957,Z4011,Z957,Z957⟩,(R u1 Z1647 1),Z2329⟩,⟨⟨Z463,Z3291,Z463,Z463⟩,⟨(R u7 Z1118 7),Z4137,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1841 100),(R u112 Z2471 112)⟩,⟨⟨Z613,Z3545,Z613,Z613⟩,Z1307,Z2005,Z2624⟩,⟨⟨Z792,Z3922,Z792,Z792⟩,Z1476,(R (R Z2194 u59 59) u171 171),Z2791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2815,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z849,Z3947,Z849,Z849⟩,Z1499,(R u100 Z2251 100)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u121 Z3137 121),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z998,Z4039,Z998,Z998⟩,Z1701,(R u112 Z2366 112)⟩,⟨⟨(R u91 Z519 91),Z3328,(R u91 Z519 91),(R u91 Z519 91)⟩,Z1163,(R (R Z1904 u69 69) u117 117),(R u57 Z2502 57)⟩,⟨⟨(R Z656 u142 142),Z3651,(R Z656 u142 142),(R Z656 u142 142)⟩,(R (R u91 Z1374 91) u123 123),(R u57 Z2083 57),(R u100 Z2681 100)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2854 u117 117),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z886,Z3973,Z886,Z886⟩,(R u32 Z1536 32),(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨(R Z391 u137 137),Z3193,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R (R Z1054 u69 69) u117 117),Z4062,(R (R Z1054 u69 69) u117 117),(R (R Z1054 u69 69) u117 117)⟩,Z1758,(R Z2404 u48 48)⟩,⟨⟨Z554,Z3413,Z554,Z554⟩,(R u57 Z1223 57),(R u70 Z1944 70),(R (R (R Z2563 u52 52) u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3756,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u91 Z1410 91),Z2132,(R u53 Z2707 53)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2890,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z928,Z3995,Z928,Z928⟩,(R u32 Z1589 32),Z2307⟩,⟨⟨Z437,(R (R (R Z3237 u59 59) u61 61) u191 191),Z437,Z437⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1826 100),Z2425⟩,⟨⟨Z579,Z3495,Z579,Z579⟩,Z1274,(R u7 Z1977 7),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z730 71),Z3904,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1445,(R Z2166 u122 122),(R u53 Z2760 53)⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u121 Z2939 121),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R (R Z975 u52 52) u148 148),Z4015,(R (R Z975 u52 52) u148 148),(R (R Z975 u52 52) u148 148)⟩,(R u1 Z1655 1),Z2337⟩,⟨⟨Z472,(R u112 Z3296 112),Z472,Z472⟩,⟨(R u7 Z1126 7),Z4149,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u100 Z1848 100),(R u112 Z2476 112)⟩,⟨⟨Z622,Z3553,Z622,Z622⟩,(R Z1318 u122 122),(R u100 Z2038 100),Z2632⟩,⟨⟨(R u1 Z802 1),Z3928,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1480,Z2200,Z2796⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2476414 ok2476414)
