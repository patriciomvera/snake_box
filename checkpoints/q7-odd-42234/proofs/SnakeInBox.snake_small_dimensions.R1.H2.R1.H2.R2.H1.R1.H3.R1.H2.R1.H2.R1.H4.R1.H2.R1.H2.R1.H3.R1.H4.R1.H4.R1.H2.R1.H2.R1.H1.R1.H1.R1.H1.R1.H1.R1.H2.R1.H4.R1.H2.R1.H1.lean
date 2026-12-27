import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 7584211053) (lf 155653) (lf 155653)) (node (lf 123708011454623) (lf 3506557) (lf 123708011454623) (lf 123708011454623)) (lf 1548349) (lf 1531274456545771588)) (node (node (lf 918828892453732484) (lf 1157563659344150720) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 3288670245) (lf 14630838362) (lf 3288670245) (lf 3288670245)) (lf 35738356228129) (lf 122610379350171)) (node (node (lf 6641530511650192507012) (lf 3162407) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468967) (lf 105564391079976) (lf 7449468967) (lf 7449468967)) (lf 8412634141899923931268) (lf 123710025195727)) (node (node (lf 120409073868947) (lf 3391829) (lf 120409073868947) (lf 120409073868947)) (node (lf 103366241058964) (lf 131955623329876) (lf 103366241058964) (lf 103366241058964)) (lf 13758980293) (lf 6913024039))) (node (node (node (lf 1335443) (lf 140753663295664) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 12080685108) (lf 3422871587) (lf 3422871587)) (lf 68723570810909) (lf 52232641470487)) (node (node (lf 1695879) (lf 3547567) (lf 1695879) (lf 1695879)) (node (lf 828759099802157192) (lf 10201735192) (lf 828759099802157192) (lf 828759099802157192)) (lf 106115557171377) (lf 68725718605853)) (node (node (lf 118208171532435) (lf 3309873) (lf 118208171532435) (lf 118208171532435)) (node (lf 62125695688745) (lf 117659824472116) (lf 62125695688745) (lf 62125695688745)) (lf 127007486189767) (lf 1585320401457250336)) (node (node (lf 10537361557) (lf 3342685) (lf 10537361557) (lf 10537361557)) (node (lf 4362543145) (lf 136354072559706) (lf 4362543145) (lf 4362543145)) (lf 7449862223) (lf 8121098343))) (node (node (node (lf 319495) (lf 2072701) (lf 319495) (lf 319495)) (node (lf 99517145063587) (lf 15301910628) (lf 99517145063587) (lf 99517145063587)) (lf 139101174472877) (lf 119311441764505)) (node (node (lf 1812111379) (lf 3326223) (lf 1812111379) (lf 1812111379)) (node (lf 1053937981860438178) (lf 14630920282) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 5033730115) (lf 121510733455517)) (node (node (lf 119307280507029) (lf 3178813) (lf 119307280507029) (lf 119307280507029)) (node (lf 132504104607917) (lf 126456320278586) (lf 132504104607917) (lf 132504104607917)) (lf 972891882211819716) (lf 123709622460577)) (node (node (lf 4228112411) (lf 3424615) (lf 4228112411) (lf 4228112411)) (node (lf 106115288703145) (lf 138553901154406) (lf 106115288703145) (lf 106115288703145)) (lf 62128917192781) (lf 131407411765419))) (node (node (node (lf 630801) (lf 770110) (lf 630801) (lf 630801)) (node (lf 6912532515) (lf 10201653272) (lf 6912532515) (lf 6912532515)) (lf 4362592303) (lf 136903761928345)) (node (node (lf 29139004497941) (lf 3162395) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879686315) (lf 98966247473176) (lf 11879686315) (lf 11879686315)) (lf 46734412161093) (lf 1826911)) (node (node (lf 50031738724379) (lf 3211591) (lf 50031738724379) (lf 50031738724379)) (node (lf 33538661834773) (lf 116561655005256) (lf 33538661834773) (lf 33538661834773)) (lf 129207314800843) (lf 6778806309)) (node (node (lf 8191210140627843104918) (lf 3506547) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 34638710399003) (lf 8855446076609906966672) (lf 7449927759)))) (node (node (node (node (lf 286727) (lf 62129856716849) (lf 286727) (lf 286727)) (node (lf 123708011454617) (lf 1105925) (lf 123708011454617) (lf 123708011454617)) (lf 68723839311931) (lf 1531274456545656852)) (node (node (lf 253959) (lf 3187075) (lf 253959) (lf 253959)) (node (lf 92919941079177) (lf 15301927012) (lf 92919941079177) (lf 92919941079177)) (lf 11806208975238779568160) (lf 122060556427418)) (node (node (lf 1237015) (lf 3408169) (lf 1237015) (lf 1237015)) (node (lf 11879702695) (lf 119858042454056) (lf 11879702695) (lf 11879702695)) (lf 1630279) (lf 122610245099727)) (node (node (lf 1286173) (lf 3359063) (lf 1286173) (lf 1286173)) (node (lf 4228276247) (lf 123159664394326) (lf 4228276247) (lf 4228276247)) (lf 14832738501) (lf 61029808365607))) (node (node (node (lf 1089541) (lf 203416228479026) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 12885991488) (lf 11208532131) (lf 11208532131)) (lf 106115557187765) (lf 1540282755446358038)) (node (node (lf 927837191354318982) (lf 3227913) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 1342104577880981547) (lf 12080783412) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 141300197728417) (lf 68725987057741)) (node (node (lf 963857191810515078) (lf 3473717) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 62126769446953) (lf 126455917625396) (lf 62126769446953) (lf 62126769446953)) (lf 8486466154191170060422) (lf 141302345490653)) (node (node (lf 12684894365) (lf 3342687) (lf 12684894365) (lf 12684894365)) (node (lf 8120639529) (lf 15705309280) (lf 8120639529) (lf 8120639529)) (lf 16040730831) (lf 8121016361))) (node (node (node (lf 1368199) (lf 208915598639164) (lf 1368199) (lf 1368199)) (node (lf 125906229436579) (lf 1917061) (lf 125906229436579) (lf 125906229436579)) (lf 7084401006900703232156) (lf 136903762043081)) (node (node (lf 3422740499) (lf 3195157) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 15302008932) (lf 1417261) (lf 1417261)) (lf 5570617411) (lf 139103322218709)) (node (node (lf 119307817394325) (lf 3350935) (lf 119307817394325) (lf 119307817394325)) (node (lf 8855301943827497320592) (lf 138550948364346) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 972891882211803272) (lf 9445746397716005191840)) (node (node (lf 6375858207) (lf 3309933) (lf 6375858207) (lf 6375858207)) (node (lf 136901614280873) (lf 136355548954736) (lf 136901614280873) (lf 136901614280873)) (lf 101553901350691461298487312) (lf 15772237994))) (node (node (node (lf 368669) (lf 141304224751857) (lf 368669) (lf 368669)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (lf 4228341791) (lf 9150562459341049888920)) (node (node (lf 83417800140907063963435012) (lf 3522847) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 116558433779736) (lf 12685025453) (lf 12685025453)) (lf 97926681079912863791333380) (lf 6510338135)) (node (node (lf 10404368998033204142098) (lf 3408201) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11363464596172608782372) (lf 125357748158536) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 1053962173398212802) (lf 7315693637)) (node (node (lf 53330676293663) (lf 3408249) (lf 53330676293663) (lf 53330676293663)) (lf 11584834534455803985946) (lf 5704933443) (lf 132507192090831)))) (node (node (node (node (lf 548899) (lf 141303419363505) (lf 548899) (lf 548899)) (node (lf 8265006124671624741008) (lf 1187845) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860077) (lf 120960776315076)) (node (node (lf 647199) (lf 3260675) (lf 647199) (lf 647199)) (node (lf 97318121808009) (lf 1917063) (lf 97318121808009) (lf 97318121808009)) (lf 106115691421873) (lf 1810525)) (node (node (lf 47830836387863) (lf 3195179) (lf 47830836387863) (lf 47830836387863)) (node (lf 12819226795) (lf 15704850472) (lf 12819226795) (lf 12819226795)) (lf 56630687883331) (lf 1008928926708908190)) (node (node (lf 6241361947) (lf 3539287) (lf 6241361947) (lf 6241361947)) (node (lf 1396146674166186006) (lf 131955757547606) (lf 1396146674166186006) (lf 1396146674166186006)) (lf 5436465223) (lf 16040911015))) (node (node (node (lf 565253) (lf 16644882646) (lf 565253) (lf 565253)) (node (lf 1351717) (lf 14228168788) (lf 1351717) (lf 1351717)) (lf 103916399665325) (lf 122610110881991)) (node (node (lf 401425) (lf 3260685) (lf 401425) (lf 401425)) (node (lf 102815948431523) (lf 12886089792) (lf 102815948431523) (lf 102815948431523)) (lf 7121298999747529801888) (lf 105180088500219139439820828)) (node (node (lf 31338296188951) (lf 3408183) (lf 31338296188951) (lf 31338296188951)) (node (lf 97318524526761) (lf 138550545711156) (lf 97318524526761) (lf 97318524526761)) (lf 44535120453701) (lf 141302345490641)) (node (node (lf 14832607389) (lf 3490145) (lf 14832607389) (lf 14832607389)) (node (lf 66524816023605) (lf 126459138850916) (lf 66524816023605) (lf 66524816023605)) (lf 14966972615) (lf 7584129065))) (node (node (node (lf 79791760533807327459983364) (lf 17181941980) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 125906229502117) (lf 16644087928) (lf 125906229502117) (lf 125906229502117)) (lf 9298010295745849426076) (lf 136904298930389)) (node (node (lf 10134659219) (lf 3211543) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 1917073) (lf 7315234859) (lf 7315234859)) (lf 13356277955) (lf 139103053717709)) (node (node (lf 101715631349897) (lf 3522881) (lf 101715631349897) (lf 101715631349897)) (node (lf 3557187603) (lf 119859653066816) (lf 3557187603) (lf 3557187603)) (lf 113813212455107) (lf 6913040483)) (node (node (lf 12819112095) (lf 3285391) (lf 12819112095) (lf 12819112095)) (lf 136902151184537) (lf 132505178595529) (lf 68727060930605))) (node (node (node (lf 1286289) (lf 141304224686273) (lf 1286289) (lf 1286289)) (node (lf 1035920284480454790) (lf 12886007872) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 106115691405471) (lf 52233044189211)) (node (node (lf 117108257235091) (lf 3277089) (lf 117108257235091) (lf 117108257235091)) (node (lf 3288719403) (lf 125354526933016) (lf 3288719403) (lf 3288719403)) (lf 117111747289283) (lf 6376087639)) (node (node (lf 102815008792731) (lf 3260747) (lf 102815008792731) (lf 102815008792731)) (node (lf 11363464596172608667668) (lf 136352864600136) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7315497035) (lf 13134568224772871192612)) (node (node (lf 53330676293657) (lf 3506553) (lf 53330676293657) (lf 53330676293657)) (lf 105016045559963) (lf 5839151123) (lf 131407411994831)))) (node (node (node (node (lf 1597573) (lf 140753663541424) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 10201636888) (lf 2885984291) (lf 2885984291)) (lf 68723839311925) (lf 120960574849172)) (node (node (lf 1433745) (lf 3416479) (lf 1433745) (lf 1433745)) (node (lf 828759099802173604) (lf 16644104312) (lf 828759099802173604) (lf 828759099802173604)) (lf 141300197744825) (lf 51133398294605)) (node (node (lf 84023517438318590189256710) (lf 3522861) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 16040583343) (lf 102266661453876) (lf 16040583343) (lf 16040583343)) (lf 113812943986883) (lf 53332690051105)) (node (node (lf 4093878293) (lf 3490139) (lf 4093878293) (lf 4093878293)) (node (lf 4362543157) (lf 125358956118106) (lf 4362543157) (lf 4362543157)) (lf 6375989323) (lf 7584145509))) (node (node (node (lf 1613957) (lf 17249018041) (lf 1613957) (lf 1613957)) (node (lf 55528894308389) (lf 14630821978) (lf 55528894308389) (lf 55528894308389)) (lf 139100906021021) (lf 999917878962077846)) (node (node (lf 1450129) (lf 3211535) (lf 1450129) (lf 1450129)) (node (lf 129204361715875) (lf 14228267092) (lf 129204361715875) (lf 129204361715875)) (lf 9445602264933327044768) (lf 139103322218715)) (node (node (lf 10330428896601853558792) (lf 3359035) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 132503030849705) (lf 117660227125306) (lf 132503030849705) (lf 132503030849705)) (lf 114912455614661) (lf 141302345474265)) (node (node (lf 2214846487) (lf 3309923) (lf 2214846487) (lf 2214846487)) (node (lf 35737953443865) (lf 138553766936676) (lf 35737953443865) (lf 35737953443865)) (lf 1712209) (lf 8121098313))) (node (node (node (lf 7379382255801213173892) (lf 140754468700348) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1368103) (lf 1187847) (lf 1368103) (lf 1368103)) (lf 4362592315) (lf 136903762026649)) (node (node (lf 1220629) (lf 3408153) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 16644186232) (lf 4094009381) (lf 4094009381)) (lf 1613893) (lf 9298167940976811344028)) (node (node (lf 7969822186296669536392) (lf 3195205) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959840803) (lf 15705047104) (lf 3959840803) (lf 3959840803)) (lf 129206375243971) (lf 6913024035)) (node (node (lf 14966579355) (lf 3482023) (lf 14966579355) (lf 14966579355)) (lf 1116998273120764056) (lf 132506252353741) (lf 1957999))) (node (node (node (lf 1417349) (lf 141303956119745) (lf 1417349) (lf 1417349)) (node (lf 26940786663461) (lf 14228185172) (lf 26940786663461) (lf 26940786663461)) (lf 105015844126878) (lf 12765570287955625000986)) (node (node (lf 99516339658901) (lf 3178789) (lf 99516339658901) (lf 99516339658901)) (node (lf 3154468903) (lf 136349643374616) (lf 3154468903) (lf 3154468903)) (lf 125907840344261) (lf 6376054863)) (node (node (lf 120409073885339) (lf 3260753) (lf 120409073885339) (lf 120409073885339)) (node (lf 103915996881045) (lf 123159530176596) (lf 103915996881045) (lf 103915996881045)) (lf 6241755205) (lf 15369535652)) (node (node (lf 106113677910173) (lf 3375485) (lf 106113677910173) (lf 106113677910173)) (lf 104466222637210) (lf 1744981) (lf 1080995317913600174))))) (node (node (node (node (node (lf 286725) (lf 62129856946225) (lf 286725) (lf 286725)) (node (lf 106113677893785) (lf 3539325) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026805) (lf 1531274456545771540)) (node (node (lf 253969) (lf 1157563658807279808) (lf 253969) (lf 253969)) (node (lf 89462576903014139050622984) (lf 15033171975) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 35738222010401) (lf 121510733373595)) (node (node (lf 7822122132367603810436) (lf 3211559) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449600047) (lf 109962437656616) (lf 7449600047) (lf 7449600047)) (lf 8412670170696942895236) (lf 123710025195679)) (node (node (lf 837756402579759250) (lf 3424597) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 846777897163456660) (lf 136353669906516) (lf 846777897163456660) (lf 846777897163456660)) (lf 14832738507) (lf 7449927751))) (node (node (node (lf 1597587) (lf 811091) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 12482723845) (lf 6644097059) (lf 6644097059)) (lf 95507501207548606221221916) (lf 47834326425623)) (node (node (lf 1433759) (lf 3383707) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 11274616849) (lf 1400875) (lf 1400875)) (lf 141300197728441) (lf 53332555767885)) (node (node (lf 711652314142883974) (lf 3375413) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 62126769446959) (lf 119858847760436) (lf 62126769446959) (lf 62126769446959)) (lf 127008023060679) (lf 1585320401323032608)) (node (node (lf 12684861595) (lf 3162463) (lf 12684861595) (lf 12684861595)) (node (lf 4362543129) (lf 138553095848026) (lf 4362543129) (lf 4362543129)) (lf 14027448523) (lf 7584145481))) (node (node (node (lf 581639) (lf 68726792364093) (lf 581639) (lf 581639)) (node (lf 125905424130211) (lf 15435874309) (lf 125905424130211) (lf 125905424130211)) (lf 139101174472861) (lf 123709622509769)) (node (node (lf 3422724115) (lf 3358995) (lf 3422724115) (lf 3422724115)) (node (lf 1053944579064430763) (lf 15033171985) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 5570601027) (lf 139103053766861)) (node (node (lf 119307817394327) (lf 3195197) (lf 119307817394327) (lf 119307817394327)) (node (lf 132504104607913) (lf 15704997946) (lf 132504104607913) (lf 132504104607913)) (lf 936859236700815496) (lf 141302345375905)) (node (node (lf 6375596059) (lf 3457383) (lf 6375596059) (lf 6375596059)) (node (lf 106115288703129) (lf 16108044400) (lf 106115288703129) (lf 106115288703129)) (lf 62128917192777) (lf 15973834954))) (node (node (node (lf 237573) (lf 7382745150) (lf 237573) (lf 237573)) (node (lf 6912598055) (lf 11274616839) (lf 6912598055) (lf 6912598055)) (lf 4362592287) (lf 9150593986187843240136)) (node (node (lf 46731190542357) (lf 3195163) (lf 46731190542357) (lf 46731190542357)) (node (lf 11611234469) (lf 102264782405656) (lf 11611234469) (lf 11611234469)) (lf 55531042054213) (lf 53332690034775)) (node (node (lf 50031738740763) (lf 3227975) (lf 50031738740763) (lf 50031738740763)) (node (lf 33538930286613) (lf 117661166649416) (lf 33538930286613) (lf 33538930286613)) (lf 129207314768067) (lf 59930162520133)) (node (node (lf 1318945) (lf 3539315) (lf 1318945) (lf 1318945)) (lf 33539064487963) (lf 8855446076609906933904) (lf 7449927727)))) (node (node (node (node (lf 548871) (lf 7584194609) (lf 548871) (lf 548871)) (node (lf 7084274890716363292816) (lf 1089543) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 121510599237829)) (node (node (lf 385031) (lf 3195139) (lf 385031) (lf 385031)) (node (lf 101716705222823) (lf 15435874311) (lf 101716705222823) (lf 101716705222823)) (lf 11806208975238779502624) (lf 999920078253801626)) (node (node (lf 1677910035) (lf 3424553) (lf 1677910035) (lf 1677910035)) (node (lf 12819243183) (lf 123156577386536) (lf 12819243183) (lf 12819243183)) (lf 47833655337027) (lf 122610245099679)) (node (node (lf 2214830107) (lf 3408215) (lf 2214830107) (lf 2214830107)) (node (lf 4228177943) (lf 125358687682646) (lf 4228177943) (lf 4228177943)) (lf 990906280989769924) (lf 61029808136231))) (node (node (node (lf 73733) (lf 2040039) (lf 73733) (lf 73733)) (node (lf 11476967587) (lf 13422362629) (lf 11476967587) (lf 11476967587)) (lf 106115557187757) (lf 1540278906820018198)) (node (node (lf 1187857) (lf 3178765) (lf 1187857) (lf 1187857)) (node (lf 1342104577746755618) (lf 12482723857) (lf 1342104577746755618) (lf 1342104577746755618)) (lf 106115288670369) (lf 68725987057693)) (node (node (lf 1253401) (lf 3506485) (lf 1253401) (lf 1253401)) (node (lf 91880723694654925561987088) (lf 15704948788) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 8486466157489772093574) (lf 123710025212065)) (node (node (lf 14832378013) (lf 3375457) (lf 14832378013) (lf 14832378013)) (node (lf 8120639513) (lf 131956428636256) (lf 8120639513) (lf 8120639513)) (lf 13893198023) (lf 6912811049))) (node (node (node (lf 1630343) (lf 1711436585126035516) (lf 1630343) (lf 1630343)) (node (lf 99517413531813) (lf 16107044869) (lf 99517413531813) (lf 99517413531813)) (lf 9298023808194401697964) (lf 119311441666201)) (node (node (lf 5570224147) (lf 3227925) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 15435874321) (lf 3288703019) (lf 3288703019)) (lf 6644359235) (lf 123709890928797)) (node (node (lf 101715094446217) (lf 3375425) (lf 101715094446217) (lf 101715094446217)) (node (lf 434227) (lf 109964048269376) (lf 434227) (lf 434227)) (lf 1663051) (lf 9445746397716005126304)) (node (node (lf 86441664369572614550798358) (lf 3342701) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 136901614280857) (lf 138554572243056) (lf 136901614280857) (lf 136901614280857)) (lf 114912858317001) (lf 130857655943338))) (node (node (node (lf 630813) (lf 141304224751841) (lf 630813) (lf 630813)) (node (lf 127005338443943) (lf 12482723847) (lf 127005338443943) (lf 127005338443943)) (lf 516143) (lf 9150593986187843141784)) (node (node (lf 83418980732527781374738436) (lf 3178785) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992677) (lf 117657945423896) (lf 12684992677) (lf 12684992677)) (lf 112713432342723) (lf 53332690001951)) (node (node (lf 10404369013426501156891) (lf 3457353) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 11363464596172608782356) (lf 126457259802696) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 1679437) (lf 7315693605)) (node (node (lf 35736342732825) (lf 3424633) (lf 35736342732825) (lf 35736342732825)) (lf 11584825526706189451290) (lf 5704933395) (lf 132507192090799)))) (node (node (node (node (lf 9518817198302440767492) (lf 132507191877809) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 8265006124671490523280) (lf 1089553) (lf 8265006124671490523280) (lf 8265006124671490523280)) (lf 68723570860061) (lf 990910679573102740)) (node (node (lf 647215) (lf 3285391) (lf 647215) (lf 647215)) (node (lf 101716168319113) (lf 16107044871) (lf 101716168319113) (lf 101716168319113)) (lf 106115691421857) (lf 53332555817045)) (node (node (lf 5838675991) (lf 3244331) (lf 5838675991) (lf 5838675991)) (node (lf 16040452267) (lf 131952670539816) (lf 16040452267) (lf 16040452267)) (lf 56630687948871) (lf 1008928926440472734)) (node (node (lf 2214830101) (lf 3359067) (lf 2214830101) (lf 2214830101)) (node (lf 1396149973103722518) (lf 136353804124246) (lf 1396149973103722518) (lf 1396149973103722518)) (lf 6376005711) (lf 131407143297191))) (node (node (node (lf 1122437) (lf 2039929) (lf 1122437) (lf 1122437)) (node (lf 29139809902627) (lf 14362001413) (lf 29139809902627) (lf 29139809902627)) (lf 103916399665309) (lf 14967054551)) (node (node (lf 663569) (lf 3293453) (lf 663569) (lf 663569)) (node (lf 129204227498147) (lf 13422362641) (lf 129204227498147) (lf 129204227498147)) (lf 9445602264933595545776) (lf 105181121531399715726917660)) (node (node (lf 84626873552489231146975240) (lf 3424567) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 106114751783085) (lf 105565599039546) (lf 106114751783085) (lf 106114751783085)) (lf 40136939708425) (lf 123710025113761)) (node (node (lf 8117414157133615939732) (lf 3514795) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 31339638497305) (lf 15705342052) (lf 31339638497305) (lf 31339638497305)) (lf 16040714439) (lf 8121000009))) (node (node (node (lf 79791760605864921497911300) (lf 17181941948) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 6641602578041397330052) (lf 16912449541) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 9298023808193998979228) (lf 123709622493337)) (node (node (lf 10403094675) (lf 3227927) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 16107044881) (lf 3288703013) (lf 3288703013)) (lf 13624713411) (lf 139103053717661)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 483379) (lf 123158187999296) (lf 483379) (lf 483379)) (lf 120410416455883) (lf 6778806339)) (node (node (lf 14966595743) (lf 3309935) (lf 14966595743) (lf 14966595743)) (lf 136901614182553) (lf 132506252353743) (lf 68726792429645))) (node (node (node (lf 1417361) (lf 141304224555201) (lf 1417361) (lf 1417361)) (node (lf 1035923583082487942) (lf 13422362631) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 105565935583406) (lf 51133398278171)) (node (node (lf 99516339626131) (lf 3293473) (lf 99516339626131) (lf 99516339626131)) (node (lf 3288719399) (lf 126454038577176) (lf 3288719399) (lf 3288719399)) (lf 125907840311491) (lf 52232909938719)) (node (node (lf 120407194837147) (lf 3342667) (lf 120407194837147) (lf 120407194837147)) (node (lf 103916265447589) (lf 138551887888456) (lf 103916265447589) (lf 103916265447589)) (lf 5436448837) (lf 1876164)) (node (node (lf 87045020344130017658339344) (lf 3539321) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 103916399583387) (lf 6107586627) (lf 131407411994799)))) (node (node (node (node (lf 1204359) (lf 132507124760752) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 11274616837) (lf 3422855203) (lf 3422855203)) (lf 68723839311917) (lf 990910679573102740)) (node (node (lf 1695889) (lf 3449251) (lf 1695889) (lf 1695889)) (node (lf 792726454291169416) (lf 16912449543) (lf 792726454291169416) (lf 792726454291169416)) (lf 106115691323553) (lf 68725718605909)) (node (node (lf 87421443301523) (lf 3522863) (lf 87421443301523) (lf 87421443301523)) (node (lf 8781505959783715651750) (lf 105565196386356) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 118210990497987) (lf 1585320401457348688)) (node (node (lf 6241361941) (lf 3178845) (lf 6241361941) (lf 6241361941)) (node (lf 3825639465) (lf 126458467762266) (lf 3825639465) (lf 3825639465)) (lf 7449731147) (lf 8121016421))) (node (node (node (lf 1105927) (lf 16711884985) (lf 1105927) (lf 1105927)) (node (lf 55528894341157) (lf 15033171973) (lf 55528894341157) (lf 55528894341157)) (lf 106115557138605) (lf 123709622509781)) (node (node (lf 1712273) (lf 3244303) (lf 1712273) (lf 1712273)) (node (lf 129205167055019) (lf 14362001425) (lf 129205167055019) (lf 129205167055019)) (lf 9445602263833815416992) (lf 123709890977949)) (node (node (lf 10330428900450345598984) (lf 3391803) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 132504104607919) (lf 119859250413626) (lf 132504104607919) (lf 132504104607919)) (lf 110514274869385) (lf 141302345474257)) (node (node (lf 4228128799) (lf 3391845) (lf 4228128799) (lf 4228128799)) (node (lf 66524816023593) (lf 15705358438) (lf 66524816023593) (lf 66524816023593)) (lf 53331750412361) (lf 8121098281))) (node (node (node (lf 7379454313395251101828) (lf 7449862207) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 2751782947) (lf 1105937) (lf 2751782947) (lf 2751782947)) (lf 4362592303) (lf 136904298930377)) (node (node (lf 29138736029715) (lf 3424537) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 16912449553) (lf 7315234853) (lf 7315234853)) (lf 46734143692867) (lf 9298167940976811278492)) (node (node (lf 7969822190145161576584) (lf 3227973) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3959840787) (lf 131954281152576) (lf 3959840787) (lf 3959840787)) (lf 129207314784459) (lf 13060754226330580041762)) (node (node (lf 12819095703) (lf 3359091) (lf 12819095703) (lf 12819095703)) (lf 1116994424494424216) (lf 132506252353737) (lf 7584211047))) (node (node (node (lf 1417373) (lf 141303419248833) (lf 1417373) (lf 1417373)) (node (lf 22542605918217) (lf 14362001415) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 12765561280206010400794)) (node (node (lf 117108525703317) (lf 3195173) (lf 117108525703317) (lf 117108525703317)) (node (lf 4228243499) (lf 138548666662936) (lf 4228243499) (lf 4228243499)) (lf 125908377215173) (lf 6376054815)) (node (node (lf 102815008776339) (lf 3342673) (lf 102815008776339) (lf 102815008776339)) (node (lf 103366442524836) (lf 125358553464916) (lf 103366442524836) (lf 103366442524836)) (lf 7315497029) (lf 15369535652)) (node (node (lf 123705863954589) (lf 3391869) (lf 123705863954589) (lf 123705863954589)) (lf 855787295844155546) (lf 51132995625029) (lf 1080995317645164718))))) (node (node (node (node (node (lf 548869) (lf 7584211025) (lf 548869) (lf 548869)) (node (lf 123705863938201) (lf 3383707) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026797) (lf 1531270608053633044)) (node (node (lf 385041) (lf 1157561459784024256) (lf 385041) (lf 385041)) (node (lf 97318121824421) (lf 15033491552) (lf 97318121824421) (lf 97318121824421)) (lf 35738221944865) (lf 122610245001371)) (node (node (lf 7822230220957683957892) (lf 3227943) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 91277957943850287122169894) (lf 116559507521576) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 8412670172895966150788) (lf 123710025162959)) (node (node (lf 981871590655615122) (lf 3490133) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 4228325399) (lf 138552693194836) (lf 4228325399) (lf 4228325399)) (lf 14027432133) (lf 7449927719))) (node (node (node (lf 1597603) (lf 811059) (lf 1597603) (lf 1597603)) (node (lf 6644129827) (lf 12483338298) (lf 6644129827) (lf 6644129827)) (lf 95509714830349899919622172) (lf 52232641372183)) (node (node (lf 1695903) (lf 3178761) (lf 1695903) (lf 1695903)) (node (lf 32438613270563) (lf 11275477032) (lf 32438613270563) (lf 32438613270563)) (lf 106115557105825) (lf 68725987057749)) (node (node (lf 963853893275631750) (lf 3391797) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 35737416605737) (lf 123157382692916) (lf 35737416605737) (lf 35737416605737)) (lf 7896134315035445444742) (lf 123710025212121)) (node (node (lf 14832345243) (lf 3277151) (lf 14832345243) (lf 14832345243)) (node (lf 8120705081) (lf 125359358771296) (lf 8120705081) (lf 8120705081)) (lf 14027448519) (lf 7584145449))) (node (node (node (lf 1122439) (lf 208915598770268) (lf 1122439) (lf 1122439)) (node (lf 99517413499043) (lf 15436128358) (lf 99517413499043) (lf 99517413499043)) (lf 139100905971885) (lf 136904298930391)) (node (node (lf 5570207763) (lf 3522835) (lf 5570207763) (lf 5570207763)) (node (lf 1053944578930204834) (lf 15033573472) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 6644342851) (lf 139103053766813)) (node (node (lf 101715094462601) (lf 3277117) (lf 101715094462601) (lf 101715094462601)) (node (lf 7084346957107568115856) (lf 131953878499386) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 972888033719779464) (lf 9445746397716005191888)) (node (node (lf 4228112407) (lf 3178861) (lf 4228112407) (lf 4228112407)) (node (lf 136902151184565) (lf 16644915320) (lf 136902151184565) (lf 136902151184565)) (lf 101553310987325458780586000) (lf 15973834922))) (node (node (node (lf 368645) (lf 7382745150) (lf 368645) (lf 368645)) (node (lf 88859811084653856798556166) (lf 11275395112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 516155) (lf 8265118743802991411352)) (node (node (lf 46732801155093) (lf 3244315) (lf 46732801155093) (lf 46732801155093)) (node (lf 12684992683) (lf 105563317338136) (lf 12684992683) (lf 12684992683)) (lf 55531042086981) (lf 6510338139)) (node (node (lf 50031738707987) (lf 3342663) (lf 50031738707987) (lf 50031738707987)) (node (lf 31339638464533) (lf 119860189937736) (lf 31339638464533) (lf 31339638464533)) (lf 981897982156300482) (lf 59930162520101)) (node (node (lf 35736342749209) (lf 3252619) (lf 35736342749209) (lf 35736342749209)) (lf 11584834534455804051498) (lf 5839167571) (lf 13503521126143398363182)))) (node (node (node (node (lf 286739) (lf 13577312605488510795824) (lf 286739) (lf 286739)) (node (lf 8264866511433774596240) (lf 1106053) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 33539064504349) (lf 119311307415701)) (node (node (lf 647175) (lf 3219847) (lf 647175) (lf 647175)) (node (lf 101716168335497) (lf 15436144742) (lf 101716168335497) (lf 101716168335497)) (lf 11806208975238511067168) (lf 120960977551514)) (node (node (lf 47830433718291) (lf 3457321) (lf 47830433718291) (lf 47830433718291)) (node (lf 16040468655) (lf 125355600674856) (lf 16040468655) (lf 16040468655)) (lf 47834058006599) (lf 1008928926708973774)) (node (node (lf 1946378261) (lf 3424599) (lf 1946378261) (lf 1946378261)) (node (lf 1396149973103820838) (lf 126458199326806) (lf 1396149973103820838) (lf 1396149973103820838)) (lf 1695823) (lf 13208364209366475784230))) (node (node (node (lf 172037) (lf 2040023) (lf 172037) (lf 172037)) (node (lf 11476983971) (lf 13422862408) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 1540282755446259734)) (node (node (lf 139273) (lf 3195149) (lf 139273) (lf 139273)) (node (lf 102816082665643) (lf 12483436602) (lf 102816082665643) (lf 102816082665643)) (lf 141300197695665) (lf 68725718556749)) (node (node (lf 18143619768341) (lf 3522869) (lf 18143619768341) (lf 18143619768341)) (node (lf 91882494582086001678942224) (lf 131953475846196) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 8486466157489704943750) (lf 123710025179345)) (node (node (lf 12684861589) (lf 3408225) (lf 12684861589) (lf 12684861589)) (node (lf 35737953542185) (lf 136354475212896) (lf 35737953542185) (lf 35737953542185)) (lf 14966972619) (lf 8121098341))) (node (node (node (lf 1122313) (lf 1711436585126035516) (lf 1122313) (lf 1122313)) (node (lf 125905692598437) (lf 16107217008) (lf 125905692598437) (lf 125905692598437)) (lf 9298023808194401697948) (lf 136903762043033)) (node (node (lf 5570256915) (lf 3277077) (lf 5570256915) (lf 5570256915)) (node (lf 3020251173) (lf 15436226662) (lf 3020251173) (lf 3020251173)) (lf 6644392003) (lf 139103322218701)) (node (node (lf 119307280490633) (lf 3408193) (lf 119307280490633) (lf 119307280490633)) (node (lf 3959857203) (lf 116561118134336) (lf 3959857203) (lf 3959857203)) (lf 1486230763086635074) (lf 9445746397715736690848)) (node (node (lf 10805829787) (lf 3162479) (lf 10805829787) (lf 10805829787)) (node (lf 106115288604825) (lf 138555109113976) (lf 106115288604825) (lf 106115288604825)) (lf 132505178595533) (lf 68727060930661))) (node (node (node (lf 630829) (lf 141304224751809) (lf 630829) (lf 630829)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 516127) (lf 9150593986187708924056)) (node (node (lf 86321931657363) (lf 3211553) (lf 86321931657363) (lf 86321931657363)) (node (lf 846773498580123812) (lf 119856968712216) (lf 846773498580123812) (lf 846773498580123812)) (lf 117111478853827) (lf 6510338127)) (node (node (lf 10404369013426366930962) (lf 3539273) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 11363446580124630417428) (lf 15705112648) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 5436448843) (lf 6778560549)) (node (node (lf 53328528777241) (lf 3449251) (lf 53328528777241) (lf 53328528777241)) (lf 11584834533905444192282) (lf 6107619411) (lf 132507192058063)))) (node (node (node (node (lf 1204357) (lf 141303419117745) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 1187973) (lf 1335331) (lf 1335331)) (lf 35738221977645) (lf 120960776315028)) (node (node (lf 9961593105864873607174) (lf 3326211) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 101716705222793) (lf 16107233392) (lf 101716705222793) (lf 101716705222793)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 5838659603) (lf 3260715) (lf 5838659603) (lf 5838659603)) (node (lf 12819226791) (lf 136350717116456) (lf 12819226791) (lf 12819226791)) (lf 98530627489893313900199942) (lf 1004422578034032798)) (node (node (lf 4093911069) (lf 3391835) (lf 4093911069) (lf 4093911069)) (node (lf 1396149972701069334) (lf 138552827412566) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 7449747535) (lf 15503777959))) (node (node (node (lf 1220741) (lf 25233924152) (lf 1220741) (lf 1220741)) (node (lf 55528894275619) (lf 14362386518) (lf 55528894275619) (lf 55528894275619)) (lf 139100906021045) (lf 14564384919)) (node (node (lf 1187977) (lf 3326221) (lf 1187977) (lf 1187977)) (node (lf 129205167038635) (lf 13422960712) (lf 129205167038635) (lf 129205167038635)) (lf 9445602264933595545760) (lf 123709890978005)) (node (node (lf 10330320810210796666888) (lf 3506487) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 132503030849709) (lf 109963645616186) (lf 132503030849709) (lf 132503030849709)) (lf 5436416071) (lf 141302345490593)) (node (node (lf 1302559) (lf 3195235) (lf 1302559) (lf 1302559)) (node (lf 66524279119913) (lf 131956697071716) (lf 66524279119913) (lf 66524279119913)) (lf 16040845519) (lf 8120999977))) (node (node (node (lf 110512261243017) (lf 140754468700348) (lf 110512261243017) (lf 110512261243017)) (node (lf 8412490009117514285188) (lf 16912523388) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1564735) (lf 136903762026697)) (node (node (lf 10403111059) (lf 3277079) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 16107315312) (lf 4094042157) (lf 4094042157)) (lf 13624729795) (lf 9298167940976811344076)) (node (node (lf 7969714099905612644488) (lf 3391811) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 417827) (lf 125357211287616) (lf 417827) (lf 417827)) (lf 129206509478091) (lf 6778806307)) (node (node (lf 10671579287) (lf 3342703) (lf 10671579287) (lf 10671579287)) (lf 864792845361676440) (lf 123709085556937) (lf 68726792429613))) (node (node (node (lf 1679505) (lf 141303956250849) (lf 1679505) (lf 1679505)) (node (lf 1035923583015338118) (lf 13422878792) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 105565935583390) (lf 52232909905947)) (node (node (lf 117108525670547) (lf 3424547) (lf 117108525670547) (lf 117108525670547)) (node (lf 4228259887) (lf 15704719384) (lf 4228259887) (lf 4228259887)) (lf 125908377182403) (lf 6376087631)) (node (node (lf 102814874558611) (lf 3178833) (lf 102814874558611) (lf 102814874558611)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (lf 6241787981) (lf 1876132)) (node (node (lf 87046200935750735069642768) (lf 3187075) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 105015911211163) (lf 6107586579) (lf 1080995317913796814)))) (node (node (node (node (lf 1335431) (lf 1153054011731607728) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 11275378728) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 1761367)) (node (node (lf 1302663) (lf 3482023) (lf 1302663) (lf 1302663)) (node (lf 828755251310133384) (lf 16912539772) (lf 828755251310133384) (lf 828755251310133384)) (lf 141300197744817) (lf 51133398294557)) (node (node (lf 118207768879251) (lf 3178801) (lf 118207768879251) (lf 118207768879251)) (node (lf 1450033) (lf 109963242962996) (lf 1450033) (lf 1450033)) (lf 127007083520195) (lf 1585320401457348640)) (node (node (lf 6241624093) (lf 3195229) (lf 6241624093) (lf 6241624093)) (node (lf 3825639449) (lf 15705260122) (lf 3825639449) (lf 3825639449)) (lf 6375989319) (lf 6913040457))) (node (node (node (lf 73735) (lf 141303956054201) (lf 73735) (lf 73735)) (node (lf 88255274378863047984037892) (lf 15033475168) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 106115557138589) (lf 119311441764553)) (node (node (lf 1204243) (lf 3260687) (lf 1204243) (lf 1204243)) (node (lf 129205167022243) (lf 14362484822) (lf 129205167022243) (lf 129205167022243)) (lf 1597507) (lf 121510733455565)) (node (node (lf 10330428900450345582600) (lf 3440955) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 106114751766697) (lf 123157785346106) (lf 106114751766697) (lf 106114751766697)) (lf 119311039013061) (lf 123709890896033)) (node (node (lf 6375612447) (lf 3457381) (lf 6375612447) (lf 6375612447)) (node (lf 66524816023577) (lf 131956831289446) (lf 66524816023577) (lf 66524816023577)) (lf 62128917192783) (lf 7583899689))) (node (node (node (lf 237585) (lf 901214) (lf 237585) (lf 237585)) (node (lf 3154452519) (lf 1187975) (lf 3154452519) (lf 3154452519)) (lf 4362592287) (lf 123709622395033)) (node (node (lf 46730922074131) (lf 3490073) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 16912621692) (lf 7315365933) (lf 7315365933)) (lf 46734412128323) (lf 9298154428528259072156)) (node (node (lf 7969822190145161560200) (lf 3342661) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 1482805) (lf 136352327729216) (lf 1482805) (lf 1482805)) (lf 120410416439491) (lf 1876069)) (node (node (lf 14966579351) (lf 3391859) (lf 14966579351) (lf 14966579351)) (lf 1116998273120665752) (lf 8265082710607389065360) (lf 7584211023))) (node (node (node (lf 1679517) (lf 1157563659344281824) (lf 1679517) (lf 1679517)) (node (lf 26940786663433) (lf 14362402902) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260921) (lf 12765570287405265141786)) (node (node (lf 117110136316053) (lf 3227941) (lf 117110136316053) (lf 117110136316053)) (node (lf 7449468971) (lf 98967321215016) (lf 7449468971) (lf 7449468971)) (lf 125908377247941) (lf 105784551419033653416149022)) (node (node (lf 120407194820755) (lf 3277139) (lf 120407194820755) (lf 120407194820755)) (node (lf 103366442524820) (lf 126458065109076) (lf 103366442524820) (lf 103366442524820)) (lf 7315628109) (lf 1892455)) (node (node (lf 106113677910169) (lf 3416479) (lf 106113677910169) (lf 106113677910169)) (lf 103366643761306) (lf 51132995624981) (lf 1076488969238724782))))) (node (node (node (node (node (lf 155655) (lf 7584210993) (lf 155655) (lf 155655)) (node (lf 123708011454621) (lf 57349) (lf 123708011454621) (lf 123708011454621)) (lf 35738222026781) (lf 12544200348022960848916)) (node (node (lf 647185) (lf 3162371) (lf 647185) (lf 647185)) (node (lf 101716168335525) (lf 15301640199) (lf 101716168335525) (lf 101716168335525)) (lf 11806208975238779568176) (lf 122060556427466)) (node (node (lf 7822230220957885309060) (lf 3309863) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 11879702699) (lf 117659019165736) (lf 11879702699) (lf 11879702699)) (lf 8412670172896167501956) (lf 123710025162911)) (node (node (lf 981886983818403986) (lf 3539285) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 3825524759) (lf 119861129461846) (lf 3825524759) (lf 3825524759)) (lf 14832771277) (lf 61029808365639))) (node (node (node (lf 873787397950718084) (lf 679987) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 87650737709102135901454371) (lf 12885426181) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 95509714816837451367415836) (lf 1540282755446358086)) (node (node (lf 1695919) (lf 3211529) (lf 1695919) (lf 1695919)) (node (lf 1342097980676988962) (lf 12080021521) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 141300197728433) (lf 53332555767837)) (node (node (lf 963857191877664902) (lf 3424565) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 62126769446957) (lf 125356405981236) (lf 62126769446957) (lf 62126769446957)) (lf 8486430125394151096454) (lf 123710025212113)) (node (node (lf 10805813397) (lf 3318163) (lf 10805813397) (lf 10805813397)) (node (lf 3825541145) (lf 126458870415456) (lf 3825541145) (lf 3825541145)) (lf 14966989007) (lf 8121016393))) (node (node (node (lf 1237127) (lf 208915598770236) (lf 1237127) (lf 1237127)) (node (lf 125905692565667) (lf 1916933) (lf 125905692565667) (lf 125905692565667)) (lf 139100905971869) (lf 123709622509721)) (node (node (lf 1812127763) (lf 3178773) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 15301640209) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 5033746499) (lf 123709890928845)) (node (node (lf 101715631349909) (lf 3309885) (lf 101715631349909) (lf 101715631349909)) (node (lf 8855234388183685070992) (lf 136351925076026) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 972891882211819656) (lf 8302034753247350751392)) (node (node (lf 6375596055) (lf 3195245) (lf 6375596055) (lf 6375596055)) (node (lf 101716973658265) (lf 16913350780) (lf 101716973658265) (lf 101716973658265)) (lf 101553901283135817486237712) (lf 130857655943338))) (node (node (node (lf 630789) (lf 7382745150) (lf 630789) (lf 630789)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 4228341807) (lf 9150593986187843240088)) (node (node (lf 46732801187861) (lf 3277083) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 109961363914776) (lf 11879686309) (lf 11879686309)) (lf 97926090784102505085681668) (lf 53332690001999)) (node (node (lf 10404224882845128286226) (lf 3375433) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 33538661720085) (lf 123158724870216) (lf 33538661720085) (lf 33538661720085)) (lf 1053955576194228418) (lf 55531981545509)) (node (node (lf 53328528793625) (lf 3375481) (lf 53328528793625) (lf 53328528793625)) (lf 11584834534455804051482) (lf 6107603027) (lf 132507192090855)))) (node (node (node (node (lf 548883) (lf 141303419363537) (lf 548883) (lf 548883)) (node (lf 8265006124671624773776) (lf 139269) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860085) (lf 121510330671253)) (node (node (lf 385055) (lf 3227907) (lf 385055) (lf 385055)) (node (lf 101716705222821) (lf 1916935) (lf 101716705222821) (lf 101716705222821)) (lf 11806208974138999439392) (lf 122060489179290)) (node (node (lf 2080579607) (lf 3162411) (lf 2080579607) (lf 2080579607)) (node (lf 11745452199) (lf 126455112319016) (lf 11745452199) (lf 11745452199)) (lf 56630687899719) (lf 1008928926708973726)) (node (node (lf 4093878299) (lf 3490135) (lf 4093878299) (lf 4093878299)) (node (lf 1396149973103820822) (lf 15705227350) (lf 1396149973103820822) (lf 1396149973103820822)) (lf 5436465227) (lf 16040911047))) (node (node (node (lf 303109) (lf 1892567) (lf 303109) (lf 303109)) (node (lf 93469629776035) (lf 14227767301) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472891) (lf 12617996332616565440534)) (node (node (lf 270353) (lf 3244301) (lf 270353) (lf 270353)) (node (lf 129204361732267) (lf 12885426193) (lf 129204361732267) (lf 129204361732267)) (lf 141300197630113) (lf 68725718556701)) (node (node (lf 31337759301653) (lf 3359031) (lf 31337759301653) (lf 31337759301653)) (node (lf 91882494649641645491191824) (lf 136351522422836) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 1646665) (lf 141302345490649)) (node (node (lf 14832345237) (lf 3440993) (lf 14832345237) (lf 14832345237)) (node (lf 35737953542169) (lf 138553498501216) (lf 35737953542169) (lf 35737953542169)) (lf 16040714443) (lf 7584129097))) (node (node (node (lf 40134926082057) (lf 141304224522429) (lf 40134926082057) (lf 40134926082057)) (node (lf 125906229469349) (lf 16643981317) (lf 125906229469349) (lf 125906229469349)) (lf 9298023808194401632412) (lf 123709622493385)) (node (node (lf 82814444134824463330082835) (lf 3162391) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 1916945) (lf 4094009387) (lf 4094009387)) (lf 97322144410151951708749891) (lf 139103322218653)) (node (node (lf 119309428007061) (lf 3440961) (lf 119309428007061) (lf 119309428007061)) (node (lf 3557187619) (lf 117660629778496) (lf 3557187619) (lf 3557187619)) (lf 1486237360290627659) (lf 9445746396616225063072)) (node (node (lf 10805829783) (lf 3211631) (lf 10805829783) (lf 10805829783)) (lf 136902151184553) (lf 123709085573321) (lf 68727060930637))) (node (node (node (lf 9887797121271134814212) (lf 141304224686305) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 783718705347707014) (lf 12885426183) (lf 783718705347707014) (lf 783718705347707014)) (lf 106115691405487) (lf 1794139)) (node (node (lf 99516071190675) (lf 3244321) (lf 99516071190675) (lf 99516071190675)) (node (lf 1433647) (lf 123155503644696) (lf 1433647) (lf 1433647)) (lf 125907571876035) (lf 6510338079)) (node (node (lf 87421711769747) (lf 3195211) (lf 87421711769747) (lf 87421711769747)) (node (lf 11363464594523139899412) (lf 131954818023496) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 5167996997) (lf 59930162274341)) (node (node (lf 53330676293661) (lf 3473785) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559979) (lf 5839151171) (lf 132507192058031)))) (node (node (node (node (lf 1335429) (lf 140753663541456) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 10200743941) (lf 2617548835) (lf 2617548835)) (lf 35738221977629) (lf 118761551593620)) (node (node (lf 1302673) (lf 3350935) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 16643981319) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115691389089) (lf 68725987057755)) (node (node (lf 5838725143) (lf 3309867) (lf 5838725143) (lf 5838725143)) (node (lf 16040452263) (lf 138549740404776) (lf 16040452263) (lf 16040452263)) (lf 98531217785703672605851654) (lf 1843297)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 1515577) (lf 123159932829786) (lf 1515577) (lf 1515577)) (lf 5302214727) (lf 130857387475110))) (node (node (node (lf 1351813) (lf 17249018073) (lf 1351813) (lf 1351813)) (node (lf 29140078370853) (lf 14630469637) (lf 29140078370853) (lf 29140078370853)) (lf 139100906021037) (lf 14430036119)) (node (node (lf 1319057) (lf 3162383) (lf 1319057) (lf 1319057)) (node (lf 102816082649251) (lf 14227767313) (lf 102816082649251) (lf 102816082649251)) (lf 9445602264933595480224) (lf 123709890977997)) (node (node (lf 10330428900450345598996) (lf 3522871) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 106114751783081) (lf 116560715481146) (lf 106114751783081) (lf 106114751783081)) (lf 12101424440460528091144) (lf 123709890961617)) (node (node (lf 2214846491) (lf 3260771) (lf 2214846491) (lf 2214846491)) (node (lf 66524279119897) (lf 136354743648356) (lf 66524279119897) (lf 66524279119897)) (lf 8781650092566125297862) (lf 6778593321))) (node (node (node (lf 6198790635083801870468) (lf 16980345020) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8412526040113556504708) (lf 139271) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 4362592315) (lf 119311307448473)) (node (node (lf 84672462880915) (lf 3375385) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 16643981329) (lf 7315267629) (lf 7315267629)) (lf 111063963566275) (lf 8265136760400524181660)) (node (node (lf 7969822190145161576596) (lf 3178821) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 417811) (lf 126456722931776) (lf 417811) (lf 417811)) (lf 120410282221763) (lf 6913024067)) (node (node (lf 12819095707) (lf 3457393) (lf 12819095707) (lf 12819095707)) (lf 1116998273120764072) (lf 132505178579145) (lf 13429734148748914294828))) (node (node (node (lf 1286277) (lf 141303956250817) (lf 1286277) (lf 1286277)) (node (lf 1384489) (lf 14227767303) (lf 1384489) (lf 1384489)) (lf 105565935485086) (lf 12765570287955625001034)) (node (node (lf 117110136283283) (lf 3522851) (lf 117110136283283) (lf 117110136283283)) (node (lf 7449485359) (lf 131951596797976) (lf 7449485359) (lf 7449485359)) (lf 117111747322053) (lf 6376087583)) (node (node (lf 120407060603027) (lf 3211601) (lf 120407060603027) (lf 120407060603027)) (node (lf 101716973625493) (lf 119860995244116) (lf 101716973625493) (lf 101716973625493)) (lf 7315529805) (lf 15369535652)) (node (node (lf 87046201075363972919820304) (lf 3219847) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466222637226) (lf 102157552558725185994768402) (lf 1080995317913796782)))) (node (node (node (node (lf 1597575) (lf 1153054011731607728) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 12080021509) (lf 2886000675) (lf 2886000675)) (lf 68723570810925) (lf 52232641470535)) (node (node (lf 1433735) (lf 3514795) (lf 1433735) (lf 1433735)) (node (lf 828759099802173576) (lf 10200743953) (lf 828759099802173576) (lf 828759099802173576)) (lf 141300197744801) (lf 68725718605901)) (node (node (lf 118208171548823) (lf 3211569) (lf 118208171548823) (lf 118208171548823)) (node (lf 35737416622121) (lf 116560312827956) (lf 35737416622121) (lf 35737416622121)) (lf 118211393167559) (lf 12986944728738600452128)) (node (node (lf 10805813403) (lf 3277149) (lf 10805813403) (lf 10805813403)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (lf 7449731143) (lf 6913040425))) (node (node (node (lf 188423) (lf 140754200232120) (lf 188423) (lf 188423)) (node (lf 95119098552483) (lf 15301640197) (lf 95119098552483) (lf 95119098552483)) (lf 139101174472885) (lf 136903762043093)) (node (node (lf 1543675923) (lf 3293455) (lf 1543675923) (lf 1543675923)) (node (lf 837765199746654370) (lf 14630469649) (lf 837765199746654370) (lf 837765199746654370)) (lf 4765294659) (lf 139103053766869)) (node (node (lf 88520954929301) (lf 3522875) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030833321) (lf 125356808634426) (lf 132503030833321) (lf 132503030833321)) (lf 119311039013001) (lf 141302345474209)) (node (node (lf 2080595991) (lf 3408231) (lf 2080595991) (lf 2080595991)) (node (lf 66524279021593) (lf 136354877866086) (lf 66524279021593) (lf 66524279021593)) (lf 53331750395977) (lf 8120770601))) (node (node (node (lf 368657) (lf 901182) (lf 368657) (lf 368657)) (node (lf 6912548903) (lf 10200743943) (lf 6912548903) (lf 6912548903)) (lf 532543) (lf 136904298930329)) (node (node (lf 46732801122323) (lf 3522841) (lf 46732801122323) (lf 46732801122323)) (node (lf 90673421238059478307651620) (lf 92369177608216) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 55531042021443) (lf 9298167940976408625308)) (node (node (lf 1269787) (lf 3162439) (lf 1269787) (lf 1269787)) (node (lf 33538661834789) (lf 138551351017536) (lf 33538661834789) (lf 33538661834789)) (lf 129206509461699) (lf 7315693667)) (node (node (lf 14966841503) (lf 3424627) (lf 14966841503) (lf 14966841503)) (lf 1531963) (lf 8855378520966094717072) (lf 7584210991))) (node (node (node (lf 1679533) (lf 1157563659344281792) (lf 1679533) (lf 1679533)) (node (lf 3288670247) (lf 14630469639) (lf 3288670247) (lf 3288670247)) (lf 35738356260897) (lf 122610379350219)) (node (node (lf 117110136348821) (lf 3309861) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243495) (lf 102265856147496) (lf 4228243495) (lf 4228243495)) (lf 7822338331541218279556) (lf 123710025195735)) (node (node (lf 120409073901723) (lf 3375445) (lf 120409073901723) (lf 120409073901723)) (node (lf 101167217803412) (lf 15705210964) (lf 101167217803412) (lf 101167217803412)) (lf 14027432139) (lf 7449927779)) (node (node (lf 123705863954585) (lf 3441021) (lf 123705863954585) (lf 123705863954585)) (lf 104466155389082) (lf 51132995510293) (lf 1974385))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x224e1e08ca68b9300bc0158455071611945118429096e12d418e83c119b5019e1d58a33105e290c22f8a3300ce283c018802d005620d464c89e913de27c445b88bd1132227444f8889112626044b588dd12ea269442f8861027a1f6c3f086e103c607c452586fd1476172462d8a2f0c7618e43a685090bb6343a4d1c9f5134501966968a4f143e28cc5ef8a2700ca294c4388a4b105e322a635c031005a330249cc42906f50196015802d1a5a293c1d5883513e2227c46e813d144e043c50f8c6b105e290c03284650f52288c50d8429078232fa032c83513d222644fd89e7114624e4513806500c6000c42f886119321f6c3f188b71172292c444888d10f625044888a3b054e1c64424842306a60fb2634c3c1068612c25efcd2d149e043c519810917be294c1d5802d005620d44f8889f11ba04f40f88a3b10de292c22f885f0fb631a25efca4f075628cc018802d005620d44f389e913e2228c44c889f125e260446e813d03e228ec5ef863b145e181462d8827141e281c22f885f10c20e342d086fd060223064d48897812a225c4604bdf805600b452783ab106a27c444f88dd027a07c44f7889d12d627a444c8981108211ec5198067141e00c443f845f0ffe217c43086e10b4220bc31c8a430a12326445b88bd1112224c4ba89a50b921bf429b8c5b14562f7c5174d2d822632ea695c40f07cd34a62e187209a4f26044fe89ac9a4b00c401686090d221a944288a529a47209c302489b924e0f9c44d893c9a4313442934d1f86960db268ec43510ad346e3f0885c921727b44854d1997da212268bc92306d931ae0898c6a9a2b13ec3b94bed97da249a689cbed130532be4308caf0dd228ea688ccd5145d343e29b8a2a997f1e6c65f4d0d9a022362685c3150151342644d89ae9a0f34044a64c6b98d628ca682c8dd113e27c441a4d038dda1c842cac59510b934064fe892499171e8452149bb93fa26ea635cc8b18d533fe09e8cfd93e2339e4d988dc98d7339c1d58c6a97bf1e6c3d48a3f17be286a67dc4fb0eed33e63638cf789ee184267ac92f140a252a679c89b13d523864fa88e099e310042444cef93d627b44a74ce7805a00ac673813c99db077c23b4ceb90c2168442f4ce98d22100442a4ce791ba227c4f8883518d5339604a81691172238e4fb88e29917044c6454ce38dd22182670c6270b3e217266fc7dd10b933761a184b899b70a0c50d4cd9886a0fe266bc3790ef1200e017802d08320dc44928803124d3356018802d199d200e44c889b129a27fc42f84871006211a669c24f0ee9334627e8080999f17943024ccd88122122665c89d121933264148923140a276a663ccbb149d331638485610d1d330e2788610991728cc4168c8a99831a943044cbf98ea28fa65ec8a1130d32ee4168a329923238c4fb88d09917322c6484cb98dc22172645c131149e117c513845502be00bc016838908ca288c6008c8a996f1b444284cb593d232ce4fe89fa996322644fd8848992328cc6488c6a98b700c40168c5a995f21d442f87db149532b6017802d06960db41c68ca99806248a648ca33192204c40df8ca899571b944304ca980c600044178a4319520d4c0b388e3111a22e464cca0f140e218442f85a1193132a61c68ca3994624ba653c343097532460898c90994b321c1b44ca3914632864f38834993f100c1f24c9d8ac61a3a64dc8b919331f8c04a4c97914224b2648ca330716324264ac3cf19270d0c14f4c91905e32345214c8f990a2602646c78510bd322e50f8c8986da321e4928c859132320e4f48834990311040404c7f913e261263ec36d18f7261463cc9b3125531de4fe898098eb093c1bd4c7389de009a638c91502d131be34b884898db222448782a6920b27944824c6b905a293a634c82f1485319e1f28c65914624e2631c34d18c300bc016836c98bf13ec2a4496393ca258a62ec0951172223448882a698b7179c3024c45988a249262cc43f097524564738893122a0a9a62bc43f10a531564e8891498a70d34207836898a31f3c3e8806e989f10ec0404c4d8b062142624c5b31891312e15e87ca98930c640544c4782f206040bf8c47004e0ac415b80810aa602a2623c17902fe155c2ae8081055a02a2622c9fd13d1310e08b811517e9270e4ec89c2988303643014c3f82e20fe261ec2310ef130ee3008c3989b21dca61bc0d906d930d61fc81df0d1130ce0c08688937b22744de4c3182260e3a617c4e30c0130b612f838c98572bbc614c113184f0394612c6290c06307660e898898472264492836a9843222c0094c1f81be180a60ec8a312fd306e45189890c4d301e009823b180d30663618080982f2eac3d68ba4982b2eac609c7a1174d304645c8c0f80de22344564c0d910e004a605c5630f9130260098c0780de221c4fa88aa980b279c601ca05125d300621483f897ff119442f4bfd8f9a2fee20c884697f314642ae84d697ef1e6c5d24bf584c2098c5f9c013012a222c4fb88b897e322e404a4bef908a2fb644d89fe97d7134c3e14be9874a2d6a5f3c0f70c2d2f96120837e97c71e845ad4be1874a20d25efc4fb17bb093c3bb4bdb96521e845964bd996fa1e845c04bd7872e0dec5eac39f074a2c6a5e8cbd117a72edc5df879917912f465e88bb10f422ed25e8c79b0f5a2ef25e7c03501a606840c180970101) (ReplayFast.packedGroup 6 0x206a392cdfb0e4938261fc8aac9c0f1f6442e4e058f322b22701c82f1c031e845664dfb9bf637fe4178acc9bfb02ec05a85230c92151a6fdc7a11be937e6072836c9bef170c38d4df5905a2b62499c9ed126527064f689c09be70e7c41a4df181ca37be64786029bdb264c33b885d0a9637ae3ec87c315a137a61de88349bcf336455648a38e4a01d403886df0dfe1b72392c6e10136025c3898725114637966538ab09bc7064c38e4de1931e26cc49a4ddf931627f44ee4cc7998e26026eec5e50a1e138c60ec627183a18026e6cdc3154132f60ad8aa0984b1e6c56448a395722af465e8ad9184a1b8434888a3154237346ecc3ab106937362f28dcc9b7f0eac6e688349147179405d80b7016a056c0aa83cd01b22a946d6897f1146262431385090f7e36fa6e3c3bd03e220d438e8d099a1227aa65ecab9016a309405b8cbd02b62a8455e85e50dc21a4404d80970e261c546e186b913122b74451897f13f236b46e38dd78802212265ecc25157a2ae43708691016e02d41cb8dd715523764550815507a60f4406c8aa515620d2c4158acd04be117c1c68937197a36b26edc36d1256227e44f89851b59322e6458dac9bb3375c6ce8aa89baf0e5c2f283cb07920f145508aa51562044c314898f113e24d44158acd04be117c1c94dd5822607c43148dd19312228c4d5871c9b3b17946144c2783e21c72612c10915722af42f286e10d2202dc05a8dd11552309c56c8629184a262406c80e511462a844f38d9d02b9309e55c86910dc237445548109157a17946ea8c2715413756554810915722af42f280b7016a025c52e8129069603440ae839707a62a946ea8935113e263c3144dd58722097c6e9c82b1599374605b80b5012e29746e88dd315b2049c1e5815c9ba7042455e85e5017602dc05a809714ba18a44c488a312fe180426c812702ba0f1c55287bf0a922ad26e8c109157a0364612c5e51849373e64489e69b9b36ec4f34dcb8f5a2b626e4c5e51b85371e06c80e506fa2aa26e2c7731591370e08986289b830d2c1b54dbf8a8e2ad26dec97f1b77044c45189890c5136ce6d9836a9b731f6440d4db78bca18026dacca9071d36ce64489229b6314242a14daf8802215a6d6c5e50c0536ae0f387209b531ae442a4da78ace1a3a6d2c4591955254605c80b50f6a0a8455248a1914225426d1c6e910b9368605c80b70132025c23c84b89b3f0d4c1c74d9d872e20d26cdc38d04f2121a6ccc5ef1111365e0898d9588ae0e3a6c9c86f10a136462f485eb1811363e09d8d7d925e281446b4c21872e0e4c1c8845f069635f2299c62b0a6604e2445c9f71115223644684df184136360f78c11982202526c5c1130c55362616c82d3091d361e08983909b0b0d2c1c74d8387920a826c0c0e106d5333e0728cce9aff100c2444d7d95520f045584d7b87620d3420183689af31b8434448ab915601ba6bbc6e10e952fbe5f789ea9aeb1794606c0e50c0522264448c0c9ae7115420084b69ae3143c3134d6f8f5a2b526b6c419109135ae072836a9ad302543f288bf134e274a431c45910c5113626985810a09112e226807b0895359e4388cb790a632dc6404d658ea22efc3f38bc49ac717644104c81888632026b0c5850ee535766ae86cd10a1357e10386cf0e91357642888530d9e32026adcc4d0ac935662c484fe9aaf2e943228b8a9aab35545b3864516c53556324865b1711354e3d587a50f3e2ed42ed8b689aa316242824d439a86354458187b116d135463de87af1619353e05b80bb157a2b14322874c9a87350c5da4d4d806e00e451687b71a971ddc5204d4990a2214c2208c189a8f0ecc6a2c04f0279350e5b787b71625350669f8b6b0f6e2c3a69fc79d0f3e2c0a69ec6e5174130663628c189a7716bc2d1881e9a730f34104815a9a6f19743a64d35887e0df2699c7050e8934c61a184b29a5f0ec441a4d2d805e00b468f4d25862e0a7a687c8211a0b0c3440b4cdb913227a45f04cc7913226b438e4cc184ce0a7265fc6e30e3932ee2328ce2995b31dc4f44a0f85d60202486c45f10bd200e5278803121a283a5efcc770c11283e1cb8063142e20b4415883f1466290c32c86610cbe283c5178a2b147625fc2f2850f0dd2306a486ca4f105a28cc4868bdf144d24364868a32913b1f6c42f4803949e200c44e8a1f00c6285c017802d105a28cc656834b06da24ac44f8985141e20fa656c3d107a6289c50d882b1486097c22f8cac941f19646884803949e227450f8cc7141e28ec43c886b10ea289c5298a4b08be200a507ccaf144e21dc5074caf8dd2329e22f8860993327b44c6489d9976018c50b83cb113a20fc41586590cc2197c5218a2f145628ec28785e51a4a1ba4645cc1d0c4d32265028988913b22745138cbb17bf21e443b8a3b141f292c374882b1486250e3ed885c913b32ec0318a170796250c41f845f1139250e65d890d88be20ac6578a42913b197c6718a3a80c7044c03145c98da2215a2cac9f71285018e0318d2d149e0edc033c02f005a0d2c64440658b261652031c1091a5a293c50f810f00ca019c51383ab146600b4015882f1486341409e806318ae294a031c1e31a5a293c1d587a91436289c0878063141e20d44f489ef113222744fd890d0b92217c4308c990fb622dc5258889112623ac20081f70e3221224b5c3c119b9)) (q (ReplayFast.packedGroup 6 0x20ac5668725017602dc03880750dbe38143a6865b156a3904740489f81ca227c5004e0598b220ac566861d017602d452e809b0e7221d456a8e83156a38142a4854709de14b2741c82b159a3a063d18ad49cff28144c4862a9cfb02ec05c8e7b8fce206a73cc65518bd39d63e684e3108a39c66898600930727b44c148db93da236a62ccabd18b237d2714c45f069635b41cc8e689c07209c3014c59957a316456e8e0315aa1a447388e29106a386e05d80b9016e27a44fe89fb1092100440e87d910be115422f8e1a9c5339c439280bb016e01c403a8e2907561b7c55086470e9939c67388e031c87390c56a4e3388aa38ca738ce0315aa01c403a8acd1cea117c7388ab09cef065438e4e759c062b5405d80b91ce736e442f4e2f9c5e2b32738c87b1c5e1b7a734c9ff1ccb24cc1c74c59957a380c56a89810132025c35f8ab9105e2b3462c883513d2279c4fe8a05127627744978e5d156211dc22f8ad11c82213c732838f10be0d2c1a987d915522ab43e1868319b139964c08a590156284442f87d90fc21f0c3e2868305460fe4556835307da21841c681c3018e1e245fa85e9105139764388e4098b302e405b8397074a0e7c5588aa910e2316249bc953126d38be3cd87a715922ad431e8e649bdb093c14b4dcb81ca18226b7c6431c5d32f63ec87c4984b0f3425849d9872e0eac65e49818e4a02ec05b807100ea26044ec8ac9184a1b5c36e874d10de39746e58ad4984b27645648e6915b235bc6128ded1c2320bc55e4ded9bda1b245628e11158139be05d80b514ba026c2a3854909da14b2612ce6915b22b344ec8c249cd339a44ec8e6d1c822b52736cac91bfb20ac6fe4e699cd239ae4168abc9cd337b43648ac510da32bc5584e67817602d42a34dfd8f322b326f6c7250176260405b807100ea1b6c3a689d915821a446f68e6715b137b656488751bda2b5455e87af0f3237f2733c9d915921eb43cd8ad51cb7390c566498d908a26344ff4e43817602e4721881a9bdb17b456e8ac910ea2b543e686f1108a27e45028dec93b326044ec807100ea1b7472d882d15b220bc5668e658f4e3992731c7d910bd26364f6898d0c4d396e39280bb130202dc038807513b21b6c3a686dd1cc62ac443d887915aa396c56c4e6598be2ad2731cabd158239863788ca69cbf1ee456c4e5b9c5e317e05d80b518bd36c6284862693b336c472d8ad093af27644eb4e5d90d61d3272dc09b00ea1f0c2b28e4789a61dca6d8c099013636c47238ad91cb320ac3fd4e5782ba2a82723cdb115aa1f644c08ac1017602d43488e47159a395c55c85e70ee613643dc8ab50a8e14242918abd0de2307272bc6c9158a3956372885c9ca708c43ba4e479b62391a728c5650f9136c64c08725017602dc038807515a21f9c5668e4f15b239446d886d69ca321bc3a64e4f817602e443488209b631e9c63cc77309f62ad24c0c7251b621c5c39c8981157a353c3218ad91c9e2ad24c2c98518f20daa727ce411c71393622c885e9bcf044c1d18dc308be30a66f0838e9303260456c807500e236c432886dd0cbe2a8455c8ac10bda1ce404c80970d221bc46148aa91c962ac423b81130746370c22f898b131e27f44d98995126a19e41c7815f06a6379a725c0b9016e0f1462c4e478f422b52621c38f18860e3245dc8bb0129260656086f11b622b042f6873914b202ac50886911c8e20d44f489e713fa28144c089fb132a262433b867910ba218431386290606167c0e284c7012a22e44fb88ad12de392c55c86c915ba38ac422884915aa063c6284e4b8c0239262b7854c9c8f36c439c8397017202dc430845509720e945584e4587562a826d8cac100e201d456286d70db636c432c8ad90c822af432b8ab51c7238463718e108a6b14d438d4e41817602e44104db1958a1a445508db115b2195431f8ab5157a1b8c72088691c55390e3f38ad09c831b8c2f68ad50b861c6c71fc9af13da26346e14e3b8bda1b8c6e14db18c162b143488db10c7a2ad4372885d0fb237ec71c4db1958a1b944198aa1157a19ac2f68db113da26bc71d4db1817602d44c68db10c4d38ee67186e510ba0c0c2f68a5901561c7438d81e700ca025445c89f712de38ec4f489e713fa28144ca89890cee189c2b68e3d898e153271dc71d03e22ac438d8ce308aa217405c80b71c6e2aa421f84b710e2201456a4e398f722b5271bc3b7106938d671a8ad4936326cc4d84e358f5a2b226d3c0230302369a719c109071d38c627a87729c5b17b46e14e09881e212266dccdb13f5321664289fa913322644fd88448e4b3824392809b012e1c4c35a87149c1338243708e2c9c5f1ee455a4e2d9c562b544178943159938ae05d80b91c4538267048df49c3b1fec3e14dfd959a37f455a4e098136025c39487110d0238743708833110238ac24c84a310c211947044e2b8e4a38a470e8add0dc21a4441a80b9016e27a444c89fb10c2212422a8401096138a605b80b5072e0e7c1d58aa915421904713c0fd02b9389622a88609c47381c40f4e218e3a212470fccb313593876392809b012e1afc36487109c3712dc5584e1986960da270bc15f0cf1385607b83809c2711fc38e48a387ae03f41ee472591461b843928ad51c2302ec05c8dfb0fb220844388e0b1561383e5528aa91c1b093c1504e0b88be21926fdc0bb0172) (ReplayFast.packedGroup 6 0x311e4c48a79157228c46238343066e0cf45c08ec307f20fdc4158b830f5a2dec76982c104d2090c3cb87770a4213e4054817101013b0e55c8bd917060f3c77e883f0cb63b0a623c989157228c425984b7079e0f345c18ed91d7a081c5c087ad16f63d047784989988e0d0c5c089891e062d843dc8f389e073c8c5c18c4706862e043d68b7b1312129c19b8a79157228c47818b7e9e4720ac4c4cc47068624bc5ec8b8310f220b44c48b78988f24bc78e8b83188e2d843dc87a717022df443d8f0f9e922de275dc397073e3c3a623cf1d157228c4623842d094612a421580811d763c8a7a3c369124f27b449349eb93da27ac41a4f2397062e043d68f2316f5311e6238f4710f62de44978f499b4620bc5ba4f479e3a3d165c18b810f5a31ce5bd8a3114f22ae41fc8f411d6e02040ba877318e61dd27a1c6f116ed3d061268774988f3c745c1892f14f22ae45188bd910f62de442e86e516ee2dfc1fb87c3188e0fe279dc77b04623292791cf3f16fd3c7643c8b79125e20b44c4cda316e924be53c8ab914621f644978343067a2e044c48b8317b21ee43d68b6116f62dfc769842d1de13b4e19b8f029d73067c25a4c3f8dd23c2a497cc3f0fb220645c0892f16c21e8c3dc8f3a925f30fc3ec892f085a2ae4518842b010220645c0880108522c7c2178b85069610044c48b83073e1eb45bd84f9108e27fc4f6877b124e3b4a4c4c7db10562df2497cc3f0fb212cc1e78b83125e2d843dc8819170124be3ec8c3f09660f3455c892f1db23af45c0492f987e12cc1e78b83079a3ae41e08b1f06962ba41cb8f1d16ea20d408989e7140a24bc4c48391071e3b7e12c8ef89d731f6440c8bd8987f1f6455c8a311dbe2e041a18877170630fc2008429085a12a42158b1f1d6a02041a58eb916c21ecc5bd883513d2206c4fe8585124a3c8a75cc7d91d7130fe76f8b8110f60d0c3ec8ab9187e14bc5bf87c31036168c2bf85dc9e7b3cb46b44f1593a61f9261fcb6116fe3b7c5c083430fb229e455c8a31187d3b7e3ec8a79157228c476f8337094e1f6c5be8b7f10562e0c3dc87ad16c22dec781c3f70eea0af414287970a42147478a4edf90022ae45188f03080210a4217842d095210ac58f8b8501020d2c42389ff13da249c79e87b90f5a3ad41b48b611dbe2dea79fc7c30b021dca79ec7db1e772df479cc82b17053b9677289e89e071f643ed8b7d16fe3ce478e887916ea2e0c79d8397079a0f045748b1f1c6e044c1a58f029e771f643ed8b7d16fe3ce443c8b830f5a2dec78e8b7509623b3c1048b1f15d20d2c1cf8e3702263c0e4f38a05125e26241c88f03071d3ce63ff8ab9146220ac43e885707ee1f0c2c182b5010206941fc4f3783b20fe2792c5ed16e931462ec874a91730ad41fb48ad873e0d2c42f846b08da025445c89f7115a3c946284e8b9d16025279ac5550f853cce16d83689e631aac797c42110913cb6181830107193cae2368f298dde2182793c0e108420daa792c4211e422122791ced30ef53c860cd836a9e2b3c540544f1f84560fda78ec7db1e3720bc5be4f159e2a0fe2459c06f134e22ca78cc6f10bda189a78bc1af0e8d3c560bd80269e271a5c5bb4f118e822082787cecf163d3c360e984b89e170d2c089839d072237843164f099966262a783c10907213c163548844916f1ba437c8095117a22dc4e889f511e222940298139027603840fb488b9116004a76cced9096d30fe3e282b510360aec2eb85d1010230fc0544f0384b2187477c883092b727944ad4f0188020fda4acc9f712b13b0e76c84b49d8301547608ec29dff10bc4294efd8cc220fa760c65d0412057476084b49df31f6442d8ef89df7034c0d081049df318b477bc5090f2d3bd611582569de701540a94ef19d6e0202777c22d07ed3bb63ed8da29dd70154330815a9dd31a5c4224ee782262ba2772c9fd13f6211a760c0d11d813b8e3f38b7e9dc32ae45188401085a10ac1b480811dbf08c476ec4f90ef53b6e2ea87469db33b1c1fc4ed7857a0fda76ac4011da708c41b44ed189de1dca767c24f12713b3621484b49d970e7c58f4ec98bb62082763c1cd033e0832762c20102fe0782761c055041219740ad4c73848631ca760c429085a041275fc5ed16ed3af643d85db103d3aee55c8a31096210b421580811d73175c40d4eb789f21dca75ac397073e2c7c21484b092bf27d44af4eb386a611941f344759852362a239c475014611ca73bc9ff135e1aac73b88489d6311b4757c6fb10c13ab65858bab167a0ca422c84869d5714942d28ea98b66206a753c6d30da20202367c6cd0d9e0202752c6e51b8d3a8e03e807f08913a861bf837b035a040a74fcb4308122d6274ec0390eed3a6e1d08e9986a6115c1c649dd93ba20a274bc2430ee9342e0248d0a9d2b00d401c8616985f179c6174e9385d21122748c63f0c293a3e3a88bba9d1b1e745b64e8b93ea22da744c4d30acd377e4148ddf0c4d3a1e01a80390c313a167028acd1d0a2b224e6c9f513993a1656c87ad1c853a061a683689b9b19846e64e2b8dd2382a702c82b159a38ac56a87db1302381435c8ac51b463162715ce4f1c0b3a0456a89811c0a1ad45628c590dd238ac43b8de49c571ba47154e838fb2368a740cc590c3a20ac7028e811cdf2b343d18e6f15693a06702882b159a19543d18ab49c0b))) (q (q (ReplayFast.packedGroup 6 0x269e50e89a6933b28944ce499994722662054ca150151265650a89949327284c4c940458066011201dca0b00752526014894893eb00dc77a49ed860e3c8a02dc03300b5015e019805680b300cc02c4051815a0142029c0ad00a5014601e805080a700f402940a9941a02a200fc01f0151007600e80a88037006c0544027952a009a4f2ca7d004d278e53c802693c329c401349df953a009a4eeca85004d276e54c802693a32a4401349c794ea009a4dcca69004d26de5308026936b2a3401349b39512009a4d3ca65004d2676536802693332a04013499594ba009a4c9ca5b004d027e04f8026813b0274013404b8096009a024c049004d01160228026807700ec01349499412009a050c0a1004d011e023802680df252403740139292004a04ac9a7012923ce4d388f29187274446148b193a222c244ac9d1112922464e8889092f327444bc497193a225c2447c9e5111d23f64f288fc91a7279446948cb93ca232a454c9e511511d6e4fb875a931f27dc4e3497d93ee26724b7c9f712dd24464fb891091f727dc47d48c993ee2322487c9f5121d24064fa8900919f27d446748e993da23a2113c9ed044d25564fe89dc899f27f4267495393fa265249dc9fd1275231650288c4916b281445a493f940a264a182c95306090b7e4a982de917b254c45e41cb92a6072a067c953019d246e4a9893e91bf254c46f49199366266247bc9b3131d20a64f1882891eb278441448e993be20a2462c9db10511d6e4da875a918726dc3ad48bf93721d6a2fbc97d0bed133e4aa84ce860b246c18242df92320b7a113c8f5044d22f647b8226839723a40e540cf918a033a45ac8c3019d025645f8094916322f404a406f916a01ba457c8af00dd2256458806e8027225400948919122004a447c88f00253d3e3d087a91626093c3d38cfb16dd2fd60208bf49e9b20d45d64eab80963aaa7a5c8711a91221e01788869e930f4c77e4eeb87a63baa6afc8731abd019e1cf8066823300fc08c432f81620cba196c0b1065907ce05781f283ef02bc0fb41f5815e07d2075c02d01d50cae058832a847b00bc11e42658082099228ac0430a29145e021851689d300c427444e78062139a2e2c0b30b89014601580508b8f02cc2e340538056014a074c02d01d13bd61718ef49e8b21b477f4f3b878a24e2791c0b91e453b3e1e08ece9c9721b47254d21809634826acc0391ab1354601c8d508bc702ec2f1452d809614b2292c04b0a4914a602585288a57012c29545278096149a281c0390a05016e022805a8bbb02ec2ee45e1817617822efc0bb0bbd040601a8100820700d40814105806a04121a3c0b9068d0d1605c8344841702dc1054211816e084202bc04500ad084e05b821280b3011402c420d816e0832624c04b1891048e0238122824f011c0934125808e0492139c04904e509be024826e8253011c09444ff807213fa083c035020d0d2605c8348841f02dc1074271809209c213ac04904e9141601c85048a0300e428045078072141a12bc03704ad095601b825484a700dc1294ec7816e3b1a77dc0351df53a262c08e88889b00e42264f398482092c16048878ea21d5c3ac8013047a221c4fa88f89e470b841a44f1d83e20ebc2444ee183621b7c03f84529db321c477f42939db20a4c770492d80aa056a149c2931db229e455c846f08e202a443d8b7908aa217c3ec892d16fd3c0e22a8ce29db30a4c53c8ab908de11c405484551e0620bc5ba886110be1bc43ec8ed916fd3c3e2b087c89e072df41498b810fb63bc622a885e9dcb1ba44324ee38e961d1410486689dc329e455c829308de11c405483431d753b665bb8ec38ac21f0a496c45519c621845ba86e512593b062da85a7103d3aee40c85a910413ad63d98b6093131eb45bd492f8f4e2d82496cb770ac233141fa87ca91bb01542a348b78ac216da456c39d18610a4e1498b61116e2df4456882b17061ee476148b7957228c43d187a70f3a2e045c18b7b06860f3c43b84b3085a10ac0408d6110410a4e4c488ad10562e0c1498ed916f50a4e4c488dd08562ae4518842d010222b427c88b70f1e1ddc6b082930a8522de4c4882b125e3c3c46e8429163e2e0c1cf842b157228c42168081125a26244978ec10baa22dc29186430a8127ee7728834925b23744568989094e3aec5c184a91d6a3b8c5bd8429163e0d2c4fd8953125a3b82771cb831db31eb4761cee3170123764c488ad1dc63b0a45bcae9170614bc23d8277156e28bc53b8b75022620d44f8885d13661bec46e88b71da711ac42f4ec39e8a3aee4158988988f01540ae4989957228c45be8989188e10b421580811d862e0c75d8bd89d870f3c7698b811d770d0c639c5d71041311e4c48ab9188e2e0c5ec83431d9212cc1e68ed8988f0f3c25983431d8526265be8ab914623c745c1879b16f63aec4c48401085210b42158b1f01020d2c27c8f3a93f727cc41a498996fa3c745c1879b18e522b64c488ad16c2311c5be882b17061ee44fd4c478f4627ee5c0892586862062456c92f156e28bc53b8c47080210a42178b1f170a3c0c1a18b811de220ac5c1839f105e2dd441a89e910ba27f437c89fb124a22b44234f03988e10ac55c8a31085a02044c4881917023bc44158b830f5a3adc5bd4ef1970226245be8bd917060f3c769c82d107e2dd432d8eed16f1) (ReplayFast.packedGroup 6 0x19bc815836b01be206482883290fbe121c4a6893b07ce31c41f25051905a2e42827c85310a2100434880e506d624ac63f89b1181a182438e871b200a07b42b988aaa09b214c42884411c0a3064825c82d1469412601b90478072352a77ec3d11df941164158a44a07340e4821c6e9208320b4583503f81ca3c7481ecd0706d540ee15987c4a07340d481bcf8b160140d650e8aa51a9140ce2f28628a0631794474502b869a1034803c0e706d53fa676a90071fd240aa817c1d3096d40b600f801b009140ae5e68b1715321ba4811d023172940a61b5818d07cd409e4718911054e0fac0608168a04b24445f850238f5240864178bc0a02b27a44f98d011276228480a4fe99f222e0c58283b514ee2adc5188ab91fd21bbc376883510a227a44f98c191a0224ec4509015169a407e2208852a02b0d3422c84032029401e76a9007203b2a6480dc6e9203320b45ca50079f22401a80bc2fd19c940561b583e7090e3c7424480c103160c7c07588cb1175401e7f48ff18dd220b45ba4fd581823f527f4ca3115723e2c6a48b4c9f9716b47444f918d7e214276acfcb1daa2cc45928b230dca3fa442e4ed59f963e445d78b0b1fe22eb41da8c87200e2e5c5bc8b0b0f6a2e941da85e71da9402e3ab875917e53b561a6883513d231dc30084d910a63b543bc50078d2221427f6cba70fb62eaa7d1c4d90c093e467e58f911fda402c7d186e517461ed48034ff58d4e1a8c6074fe7876a3f8e1a68ff49f473fb41da8fe3106a27a44f889b110ba3e8c7f38ba29f47218422c846708d23eec4a98c770bce1a4c8068f8d0cee1804301871d001602342b780e71f453f8e5c2885d0fb23f8c5bf500ba0162a62809c7db17fd364611982371b2140466548a48a01f31ec304500d8d26179c1a683b301ca30344bf8987127e325c33c83e106d540261d98c7d81ca31f460650079fca2e62802c5e90bd622227f6cb1716121b9442e87d91fc62c427e5cf911fda3f2c5858ba5105a1ed45d645f58bea223a7e5cfed1f2240247e587b517722b245208b990dca32dc7c58b549f973f2c4168bb69f97402c7c587b10f6e401c7e5882d2009402e372882d174140267f68f91161a20b458a879b105e2c3a803c82d1799401631e8e9515b22d746b38bc8a0072b2c5458c109fdf1efc5b44fed9fde2a643728a3915823fb45d150018be625527ffc2311af53fbe5d78a3d1fdd3ff62df871a9ff735ec140c281090d3fe66b085dc9fb32c547ec8bc89fef0ca42434fcb9f962d2a7fac40b1fe708dc1b44ff1905a3e427f7cac51ab62ea27f6cb9d1ab7356c7f5cea710a1356e42982eb05ca1de43e287c909ea16bc6ad4c1b9836279a7f4cb2b0fb23f8a7f3c7d9173a3f8e3e1885110a631347f14fe590a2214c3b985891fc706c436b4fe181ca3f7e34986029fbb3e2c5a94fdb88ca30b27ecc329075a121a7ebc3d1107d3f560b480eb1fa7232c4724fd1958228e465b4fcf88ca0e3a7e6c39906d53f2e5168ab5196d3f26234846718213f1e1da88349f8b0d4c4744fc396363f0622c8ce29f7f05946044fbd919622ba7ddc0b3015e1c827dcc34b12a925c647389710a993ede3da8ba09f6b2b0400f801b003a26627d9c7b5161d28161948a049f6313a4009895c9f57132c2c886030c02037c29885731f553ebe1a989549f5b0d344aa4f899f12059a2cbc7510eaa165a7d5c4e912ae257c44487590a2d3ea646988ba9f4f20ac5874fa18eaa1d4c3a880430c0236b427180df1f413e960f9889511e13e8e0f9854d12e223c22cbc0430b2e3e8628b801312c93e7e4158b8c9f3b1a8c7cdc4e50c013e663cf8bbe9f0f3e1c57e4f978ea225527cacb990f6a2c226edc0e51bb53e4e57f87b5167d3e467bc8a989f1f23ac0f94f8d8bce1a4c38d871d00ca22c447881f30316064c33c86031306265a7c5c45910c13e264718bf09f0f1ed45934f8592de15327c1c71d1a061a8c6084f819f020eec1d88afc9f032c041da8b1a9eff33cc7bec8351ef70ea41cf8afc9493100c5244f799eea2e5c7bbc6f117113dd637286e9170d3dce1a9838c9ee32eb434b8ba08b4f169c2d885469edf115c7b6c409090d3dae5278bad152e2b5c5e48af90e3a1c6c0f681e70b7b17042de8c109ed318a40898af49ecf14f440d4f6581fe10f41be4f63822618b27b0c3ab07522b7a7afc0811ebb13f43bc4f5b86260c5c1174f5995322d1a7abc2bd0f893d560ee81269ea716c42964f5197521a5c5ce4f2395323a7277ac09b012e1c4a74ecca716652a065408bc2953b00dc74e4a9988ca218254ac5b50ff62a4605187128e1f00dc01a837e8e1b1c3c052870c951b07740944a898f621eec5db405b816a016a542c3a107462b7a540c7cd176529f60898aec94f3185c0d7861094eb0d1c538c2e10f8929b64cc869713b929760108a5c8c47188c1c84a698ef228261158a0894cb08e46294a618cfe1f0a52ec0f714b70dfc1be82eb04a929562b1855b0cfe14043084a49869a0eb411c8368942b115c1d08486941b158c26b4a0985c6094a502c35308ae0e8412f838d19ea121a4fecbeb09fa15943e149f790e63572013ca4d004d279651a89e493c728c44f149e1945227824efca5513bd277651e89dc93b729444ed49d1949227424e3ca2d138d26e651089b8936f28644db49b5948a26d24d9ca411365)) (q (ReplayFast.packedGroup 6 0xdac44a80c111ce05a2008c00d002217da84dc9af11da426c5f84fe7990e3f9a850c6ed213701940f98720922b332c2328915212a426c4168eaf1711426e585909b0736217c84fc34d081e0bf41f2893d124e3a04532901ca1372c2c337909aa13b245c153509b950628ec561839b212d42661a689ff13f2249c4748c6507ce0f9411282a700d208dc0b480df06dd425e6759093869a103c4588e8b11ce424c70488470d5a1abc4558c679fc60b446338922a1270d344ff89f9124e319484983e6a12b2c2c1a6840f175a0ed47a689e912760f9442f82a30fb21f145d449158d4a38244fc88610dda1bbc42f840f069a31941f282fd07ce27fc49389830cde31ac60f89151546298c4588bf111ce05a4073836f0c060864833491587362452838c0e706dd245643086ef10be0bf4493866f1d023f8c849823312293df637686ef0d4a38244ff8cf320e23df458a50718cde41c2849c34d20560dac848c0df02d141c63528e0913fe249c4c1834d081e31ac83883b5152e2b5c5f888e3183e05a4073836f0c0608cc8334c1f8bd6307a838c6a51c1227fc4c18c6b140226c46798927069a103c41a8e8120563f8c1b58a9715ae08cc06f907099c31be467050898b3e189a83fc6f91a3541ee1da834d081e27a46598d01127638244238fe71d0240ac1b5857d0466037c45588e1121e05a415383eaa0e33b5482bc6ed20ad3b56745907b17e1332e76a8ccb166241fc59790712111423e59687db16514236071813ca11720ac5945089964a421e43090818dd220b4590507f966241fc84050858212367a841c0bf071d42065548a2115fa352458d8f81106a27cc450885f0fb2214c42884011832121c174832910322cb283fcb3120e311648388b1aa0fb3a2c5f88ff520fa419c6f7507d81c6037483dc8ab09ba222a83cc7550ea6222a838caa9144235226cdc6e92065332e76a8ccb175e366c7c88b789b372c2c5618a3b150619bc6cd8b5308060eb47f48a491d0240767298ba49fd30eb42018459069a248c4958d0118ca31fc4a683e707ca217c4308489090e070c17e85a103160c947458bf1112e23ac45588e3135207d40b486fd01ca17c46d685790c09366e5628a3d1a91332e76a8fe91b362c5c665901d15f541b67fa8c0d20cf17a42f5888aa03b419c80e5069838607b438c81690bd64022833c0e507662b6c54d834d0cde38dc4f48d0106da11941b35059845a0afa665cb170736332a80ccce32031332e3378b171996407680e8bcc99972b6c54d883513d234046658b5f08b2413e1b38d7a9997294c56d847b153604ac665904d906a27a46808fe3205627c44d8823306ce413c234846710b616fa6cdcfe91b363b5281cc403207d40d64c28dac9b3740e46cd904d162a40d47c0504d9b3640e41da83ad20ce2d727c1c4e30c09366e81c866f1b3611ec81a907120ce41b48348ccb88ca0cba2dfd05903e63e0a197c34d106a27a4680836d01ca037c7f1902b18c227c44d889ef199624ec42f88610dde1bb483c904d1d162fc445288eb123a22ac4718ff503e605a439183ed0b7e170410f8051065e0a0a83cc2f705fa0c0414183ed02d21efc47288a900a141de15283eaa0eb20bc5df507385fa3042838c47b069a19bc0178239046608dc833883513d227c463b8d01136240ac8369069209e0d9c42d846908ce3e0c82c81f301ca41340328d1b0e361a8c6c888b320df255430284c5117d413641a89e918ee4132834ca0b14b235221b3c83510c21bb4377885f13d23404815893b18ee08cc017834d20d224ec63b8237046608e4017834d0d463fd46c888b317e225543f182fd117e13141f283670c0941b650980ab1a9141a683090690bd21804835c4c512a941a6448888f11ce22ec0b49064a0cf294456c8d48a0cb0bf41f650639d162fc44558ff509ca1822827c83513d234048158c7710ba217c37786ed08ce413674588bb17e222ac7fa84dd20c2223a6cdd0390cde413482786ef0dda366c5ae8aaf14de2ffc42d883513d23404815893b069a214c42884010d220f9c1f2901720c317ac06f8dee89bb17a426e86009b370d3422c8403207e19bc81c904d10be413c37486ed0dde366c7408c9713e641826cdc66f2072413482786ef0dda1ba422c885f069a100c81f8d9b20c320d482fc34d152e2b5c82f8923180631941c78fa9018e0f9a82fc34d20560dac06f905e9b37279c4f98c031142366a82fca9715ae3ea482f89309f530e3c7968fa90231417e49d83e7202e0f9282ec4d90ef1413e1a6886108d2119c22c8b5d155e29bc513883513d227c468089b120563f8c7c19059209e07ca82cc8eb11da3a2c7fa905780ca1c6a827ca2714de2abc072836d0466413a826c34d0cde2a8c5318b1516021164201883510be21844f486ef0dda340449d902b06d60f9c1f280df202d40e681c839b2099414e4168b8ea09b414c54c86e92099414e81c8bff20a6415c374885b20b1416e0af8688a0b30f7c3ec885310a210043628e810892340417482e5129a20643ec90590f8a2d6282cc4870652414282bc3df1e45414e118823920a6214c42884411c0a411c60c505395321bbc11c823107be214c42886c50892414c3ba8b54a0ab1f6c5ab505390a60ba4200885b0dd21f648298d01129a121c194881920a1414e42982e9080208dc11987d9069a) (q (ReplayFast.packedGroup 6 0xd3483683b306ce2adc53b8b831c6e3f9c2328bff13d2279c680893b180636041c78f731e5a042c12d8bf111c624440b4911086cf0ecc37686ef0cde0d34072911b01162f345278a9708ca0d9c5ff408b8dda1bbc83e8467011541b637486ed0dde0d348368ab714ee2e0c83bc3b508ca2ffc41a89e913ce34046018fa9071e3dcc796800d001e02fc065825f17e20db44aa82390eb541b688b86e90dda1bbc337834d209e2f345278a9708ca0e6c5ff905f080610342058b5d10e22f243ef8e8b0b7a23ac0f98723135e260c4998c1f1f51413e1a68fc713ce300c232832f1ed700fc0208394865f0ed47e389e91a02318c827832e854b0ecc430845908ce11a442e834d01ca446c83b8bcd149e2a5c5ae887117921f7484388e31ed6102c11b8fe32012248c2f5906718ca0a941f5806902d13dae54b8a4f0766039488d812b1ed626bc4c1892720da4476119836ca0ef0ecc072911b1c6e41f44f889b120ad36061a6840d1b010d9e81c8b5d10e22f243ef83671306249c60f8fe320560db41198ed4a0730d3481c43678dc219bc1d980e52236022c5278a5115b22a5c49e86ef0dda2fc483b87d9069a1f6c5e28367081a41a688c83e486cf2f1454b83b301ca446c5f888e3135e24f4527866f069a16f4391836720d244641f643679222238c1a6823904660a9c833906d07da25fc0b488c5001e1d6a045c0e507661bb4377834d1c6e41f44f4808b1a020d9c1b6511b816602bc0568723027a236c4d75077869a0b24205823718324024344906702be41da83ec0e507660d3471b8fe713d227c463b8d0119ce318c1b6823320fa00fc01e8138a2330a8c3e245bf90c211642338469076a3f9c88a8fc713d227c468089b118c616fc38e871b153629bc0f9887111da2a4c2e08c0ea22f02cc0578ad71a131c8c6848fc6a09b0024153432f876a41341975115876a20d4622902a9fcf0ed47f3511390b62ffa888c2a707d9442e208884705a20f92843c46908ce2fc248ac9152216421c5924fcf86a63f3a887c45921f944361df8834a2172454881510990c2119c2348849108a1c6c82b8411220f15dc608510587ca0fa41ad8168a2072cbc5928a9915fa1ba45908f7b08ca20d44f38c031ee6097c87b51019a2a2c7287fc57f0bb943f620490fb83e2122287ccaa90036007c00e89b8a10f119484350f7905e2ca2665c7a91651245648a90f70736332a789c6a51e25332e48a8ccb21ef2c2c58490f188ca32aa665c9151996119487890f590c243ce4168f78a1e32eb443090ef8f5243ac7bc50ed93d224ec1f3867110c143ae4178ba6a1d32e5c5d687b5174a43a43df8d1516cd43a65bc869b1c1227fc6798f4c999724546658465195628dc55f90bf106a2e846558ce3105a2e1a7c7cfbb20ae1c7474581931f1d439e86380db0dca415c38d8bf1181e222c2b685f30ced43960d5815ca13b2e846428abf146e321c4f5909c9a7b1a9470489ff19e620d469e886094af15344b9806f14ae004a871c56d0e3543862cd84cd17e506fe0df80c702d1437e6428e08a19b0bec1534915922a19bc66590cd161611941cd8ce5958628ec541834d081e43744ff89f9124e31941b583e710be2184675818d0182427c0e18ce4a1bb0d342078e09108e15f463390d30322066c1f390db86d64356493893ca1a71ac444a899e9187321420787b5158628ec1a68e09108e27ac49e88c30336266e643836a918715f41a6840f0d62266c4d0899f11c201bc7f182d112460fac0b4800d001e03343d488c31189433648a866f1996119486690d521a6218286cc39d15bd435e00e89a6a1a71ba45838f7b21a54356430902914c62a8c1a6840f0dde1bb486a89ff13f2249c632836b07ce0f9442f80c1202d43563748b070dda1bbc8148a6314362a8c2078e09108e1aa4839883521a720b458a5073869a27a4680893b1d020f9442f82db20e543361cd90cca1a300744ed50cd8cde0d342079029215e4334867c861218720cc1a686e91b6a430c865c82d157536d64018db518c1430e377840f108e319c70486a920520d348618895000e00fc473838f02d224c449d83e6a0530d342079028a15f19bc1a6840f219a19bc7048691215e21848658067149d43364ff89f9124e31947408fe306d60f9c1f2885f10c208cc06082fd0dde31c2865d0bf2186432641a8a96a0533cc44ff89f9124e31948144ff19fe22182863cf3117da3c9a862c6ed0dde0d3420790c313fe27e44938c6506d60f9c1f2885f01b6405a861c6ed0dde103c70488470d52319c60788b317e2272442f834d081e0bf43ef83e50fae24f44938a6498cf0d346334fbd9f7a03aa860cab7145e19bc5c183b5106a42fe1a6840f13d232cc680893b1c123cc41f388610d521bbc2fb50bd940226c438e4ffd8d523ff285dc219059a0a9a85cc0bf0be218a2859cc0f21662fc285bc341104142d631f865915d542ce376905700ca1aa47d2872080c700b40158063027142c68138bf0a15f0d342078ad7156e1ed4563883513d234041b580d90c3213ec3df8ab2a15b24ac6738138a13b24f470486a91e62119c234834d081e3a047f185f7046622cc84e83eaa13711642338469213542ae27d8610a1533a047f190a784663022852c5f1018e18a284dc83513d234047f18c0f17e21bb484d50a389ea18422fbc34d1fc6) (ReplayFast.packedGroup 6 0x2d447a6c6e51e453c865cf8da516b535e62d285e0979f022c232901908ca217c04583df0fb235e435f8e8710c2338c37090b50d0e1a2430a86110b02134c34a80fb01e22f3c0c180a5013a40ec7444d798d7e2454045886910da35e47a68b5a9af31afc790886102be35e27a6c7bd0f622d2c5aa8655215534f62d585669187408c343408b922a022c420888111862c541cd8bad081e0d347a68465170634f43528e0913f231941f383e510be3df44304f4d95ae2a5c5278bad162a11ec207834d215e2e847b886e519563824234846713fe27e45008927127e26c4629836b1fc608cc8738f8e9187022c8398a3b15862c2c1da90e90cde230c5bc8f4d212a11a4233907a918717e41da866f19ca11a44614f7d85fa3df2839cf7b011642745318a1b154611944308ceb0dde20d4814840f13d232cc70488470d5241ca84ec08b217e42742328cab21822dda85fc6a521bd42760458a990dca42bc84e8835146e2afc85f50af88ca40a42fc8465215d44463bc90ef94121f2284dca090ee941f635380e71b5941de0dc838ea0df100c78e4ffb88063fea82fc5c31bee065c390489b8f7a2dc21f0c4651861022e04583e1175e2c2c5d68a9920de43bc5778b0b175e19bc82f86411135417e3708baf0d7e1a240af8b0b076a2b0c541834d17121bec37c8fe71f8e27a44f3893b1806417a837c6e1175a41bc8775075905e1ea45d3506f82562eb435f86890d2a18643da8ba509f61efc5b350658a9a19f21f0c3e11531408e0ec868ca02f07cc80ac8b111e13e3639085750e391a560d080d302010cbe197883487c3022c1a689150dc21b9437483e1162a2f345d08b930d7e1a240af846510be1a547908b5d10e22f243ed90749e430d342018f1d07ce1d6e49d894c8d2b1b945d086e917262be41cd86410eb6248c601838d105e097c5df43e18dd20f848118b1687c31a541db883513d2340449d86e90dca1b84045834d122a0f845848b070d7e1d6c344863d02be2c0c7c683e708063c827c6c4591e432c0443887b916250f8634a83b7106a27a437686ef0dca022c2fc891508ca0f8453f8abf202a2d4443887bb173d0f8649d86e1069a1afc344815f07c1226e37083b50f52119444d8f791e2b20bc5cd489b869a1afc3ad86891246057c63283e08eb71afc30a80d91b5e0daa34ac6ed0dde022c1a689150d2a2a6c56d8b1710fa0ed47e387ff13ce300c2328bff1e5a0e3404a825f1e291a5644d86910dd21bb437786e5069a1a547bc8a7f157e2c245768641076a3f1c30a89e913ce11945ff80d91a02300c7d4838f071a0db4796800d001e032c12f823917e21d6c4aa46958d221b8434a4d09869a3c8244dc6e90dda1bbc372834d1136342453f9077161134263748d09162e2e541da8fc713ce300c2328f7304be4082684c6e10d7e1a56344815f0d29226e05980af1a122a8a34acf7b106a27a449d8daf1d650f866d783e68117022c5d78bad07c22a622dfc69110ad0f865bc8b0b158628ec541834d122a16fc5cb86f50dee1ed45d291151fce3f1c1f089e90d3219c449d8c0f210e2fc4832885e87c3179c58583b51f8e27a463b8d0112a6180426c8ba90ef208c45048e810f921f142a587d90cf60f8442f45bf96160ed45bc8ac3150619bc88a8fc713d2340449d846510be33ac152840316a621c41b3c7bb17550a961a6836b07ce0f9406f81c3202d022e1a6891506ce022c430885d08d2119c22c82a5162e2a8c5318b09162a2c1458085e70d2621c458987dd210e25bc44d83b71be10a96430845908ce11a442e85bf07660a945c28a2f156e29dc5c18b77169a38dc4388fe713d227c45c08d0113621f746c09087181e16f434a871a854b218480682a517421a9c351906e8b7f218422c85bf170a44445c145bf90c216fc34986a70d4628dc53f8abf17420ed47e38cf3213516fe430845908ce11a442e834d0b7e2f345d08a9715ae2d744388bc90fba421c724c96f1137179c7c689af135a260c47489530c0219dc2628e488b7f3f1c2df832f93e226c47dd408b8dca1bbc3768a3714fe2afc5848ba316ee2e840458fe71f8e445419789f108ce116484389b111622d447fa88f110e207cc5cf85bd0e450d9e48a836711362a62837c0e5076621842338469069a38dc7f389e913e231dc68089b118c60db47dd8239046641f4459808d1a3636448374f21881a3c8244dc691069a1b8444d8b15160a1a240af8a6314362a8c37686ef08ca217c8278f7f1279413e1f683e7059e0bf47fa8bf091371bb4377904f0766226c5c28ab714ee2e0c7e3901522232d34438906d8f762e0267ec57d181d226e1d9871901ca226c0568ad7027a33f47e3489b87661bb437786e10d2219bc1a6808b179a293c54b868902be444c42f903916ba21c45e487df17e23fd4205889b1fc5413e37686ef0dc21a441a6904f156e29dc5c183b51fce3f1c4f489e70d1224ec601815f20bf11945ff8f731e5a0fb412d8c5ca09f1c64337904f01622b5c56d83b51f8e11944f988a1091a2abc43887bb15a5413e37486ed0dde413c5e68a4f152e11941cd8bff20be100c2058b5d1fea21c45f887df17910d9e48a8a99069a1bbc37686e906ce2a8c50d8a63162a2c147bd883508ca2ffc83089e913ce31dc6808c031f523dcc79680e5181a2fc41b6821720cd0d9e37686ef0cde))))) (q (q (q (ReplayFast.packedGroup 6 0x1d227fbcff7206d35ae1d78d6a9fef21ac89e4f838bca2c1251ccfd9069a413c54c8a391f062a6c56d8bcb16be116420183ad22513e0e7c1886b15820e6c8128d01129a451422c8ff6a04b44fc37b86f51fc60d34415914508b2100c7fb8e81129a08cc49d83e52272217c3ed82a715162b2c81251459056404c5ab513f96a21164415889d17353e0e4358ac1173e1bc48284ac18d72214251cca3915822f2a6aed15117e1353e35a8614958320ac8098bc0947321e43708717227e45143228a391a9e28d46ae4a39a292451432d86510cbe21e437086f1158228e41d991529473453c51c892b18fe3e0c8a9ca191ab93e0e6ae8a31145a17940728f82a28b21e48a291529183230437e51538e4a454a51cd14f147208e42008e80a2a71ec48a75151a0f2231251ccd5d10aa1ae451c514f948235728a2c879228945363789052a27f21e489f514b89aa16ac292514990f244b47028850a28f21e432d91458e4a44b289fcad5149a35727eccfd9162a2c4c89f8b0108b2217c3ec8b110f5a450e8578b0ca2831ee4581513f9fb22c5c8278873227b28745528d5ca277136406c8604a25344a47fb513988ce44de3ef885e958302dc05d8ac10d721d2a896ca9d13ed1c96392912ca26300d401c8a310d92186a392c0b701761c943a74ffb8d9218527eccfd91ff6413c89887bb14a22b646ae8bcca25b02dc05d874c9abf357c00a8a390d7244b43448201030544d63cc8b7ca267010c01f862aa2632f2c56a8a4d13ed44be5da879f177944b635c86ff0e9141c61a6840d20e144ae4588bf1134a1bf42f38c0f09c21a6430050818f7e2dba7fdd04f21023f667fd8465225634044a68fd8a2571194895885e9fb31eec7ec512b9ff61f643dd8b5d178a29248578bb6a253253c4a6892712763f8c7408f6b87ce3dac1f24ff788063fda893cb57105e2d3a892ca4917313fee5e48b5b08b23f1c5e483b513d227cc68088a11ff542064399080a247193c874c6b521553f665ae84031fb13fee5e48ffb16b542065e687bb1795413e48a808b164a43a4827908110ee44867c58b1a87730ee4887511fa226445c455911b8d521f3c42251178d5644562098848a09f022c596904f21d1444e20891038fa2211a845c2db108d27564ea87e4a09f2bf43d2908a817f0d4c1c78fa90bd602fc063904f1bdd43a60459102a1cf097c7b950df8c22436e26990cf8b021402865c689218f1a5430c50c588b243ea861ce1f0e3d43061238774a17b42f470450b58d221852858c8a9115d427e118905ca13b136484cc5e70c0142562859020a03b13ec80ac63d0c213ab605f8118986f08c461b4ce58c821852140c6bf0c29022e1a6891501162f3c5418a3b15862c2c7568baf081e425443b8b5308b20eb41408b7910c233ac42f909f213a33944ff89f91406249c63288a120560f9c24481c31fd340540fa4ce594762b0c1d68a831c121a6c7f48a49203a314a140c3ad08b2103c2fc8f8b19ca19bc7bc907b1c1227fc501892711420a046295095979e24540458ead175e103c5858ac315060d345d5846521322de44308ceb10be42c44fc8c6507ce070c84a9038a1632ea43ec840f108e1f345d290afa1361f1284ec40f069a0ecc8148923192e319450183e71c12070c34d9092844b08941535099873621842fc8ce5212b19bc879507b869a1a443388e9107ce036486d4ff1924e0daa7eac46708d23f52756cb0b15862a0c1a683df10da21a45a9845908060eb4756894f129a249c49d8fe31d020f9c1f288611ed733ac42f823303860bf462e4bcf979e022c2328ce3208132466598930979f2f3c0458c9108ca32ac207834d10c21bbc37686e91fe21a9470489ff1266217c7b590cb20730d344fc8c6507ca0bf41f389ff124e40e404a88b117e2245c47390990bd6419c0b4823320e12fb65f68e08a0530ecc6b5502797da0daa7ead027210d32465e7840f01160d342fc8c9115321b94377846520f60e6c81490cf13fe27e44938c6506d63f541f3507b8dca0ecc867834d0766431c372840f13fe280c49388a1207243f45578a6f2189410e27d8616a04317bc3134c9181162f3c48a8a990dd21bbc372840f069a4084232839b218640a44ff89f9124e24cc632836b071e0f9c0608119192206fa81cc02d005e0dba810c6ef0dca21dc207834d0766431c8108465218627fc4fc892718ca0dac6298fe307ce0f9406d823302d2239c62a885f0fbe0a9a810c34d0766431c3728a9314962b4c23290c4a037382470f871a8b7b02cc2de500d916608e4790c9c90fad39261d79038979f022c5e79043179e24540458b1710da40da5e7c08b122a2f3c7248f2116be406c7c54f7d8bca189a790ca990dd22e5443b8bcb08ca217c3ed90209c930d3443688691efa3c84724845908060eb41948487129e2534493893b06d63a047f183e710c2217c675818d0466070c37287df14fe2afc8584e49969a2d4434986e514de2abc1a6886110ba11a4233900d0fba39245f85073a0ce2552265c4cb0a2d3df6337834d20e62a6437786e91efa116420183ad0652217c24387df129e2534493893b1fc60dac74083e707ca03040c6823318e141ce5ad845919c641427bec82d169d2f3e5e78f7d21e22e8a811c93f135540664178b949f1f20ac5ab4f7d81163df422c90f49efb2454045886d07be) (ReplayFast.packedGroup 6 0xdc8d951b58bb615228d9c343054146c63a98755111142b6856836ca35f0ca450a51ad91ee362a8d5c9b50f46009a6d9c5e501ca36cc6e151a9879628628d3c15d02b2073c1074d798a8a35e42a451a583e2331c6ba51a392aa46864c58dc2a33f0c0c608519d98f618028cdc4e509be30228ccc7cd1a95465e46289f8a32b1a4c8c9c1e30e3946462d6868ca31f35344d3518d8032005c00a8113071e24d447b8dc3206617b44f18f911331462e31d8614a313097c3ab8391022a223a8c3c3cb230b03f41be518388020e028c0c5110a262fca8bfc445088e0202507c85310a21dd40d88a0ea2fb25fc4c38c0311be0e3c23f81369fd710dc7f5517b926e20a28bcc45507f13f862f38fe0a2ef179407289850c0945d62ed8546a2e7134429651718bb61d3a8b7c6e71ec545b63ec8818a2d70e3c611cc23126145a61fc83ff05ca114a8b3c3f905ca0ffa502c409140939a622f834b1cd22fea8b2c41d03d6123a8b1c38f228611747455161904a0da252acd4f0d6a1a543448a550d19457e0e9820aa2bb2b1400e801b13b9456e3aa834f11d1301e11a8c06a2b3107c3ea8846a2af1d541a78954a28b010c6079144a2ab300c462838f071a1d5c085810f17e9454e207869b22a30dac63d8602a29f0f0c49c412383aa048a8a2c59d03922fc28a1c38f05fe0e42285c5ef0a1618aa8a0c0db06a20daa668c6150c2e06c46684c4f9eca313a89ec0550a8943a627b9014a1bb007400f8046a12f08240ae50938dea346a848c0350072186a699c5d31a6541ee27e8772a0e31bc45c54d17918a345a826c5d90e9d40de2f386789fab03440804fa7868220727bfc209096928e64378854934b0d348278a39081e0ecc5518a1b14c62c4c2328f7f134a40dc7d38b150cbe1914430913919d62b7c58386fb01ca02547ea891713fe27e44938c6506de42ec1f25037881e0d344f48cf31966382488988610d5a1abc607907a9f4f38dc56f865d228126965318a1b15461c5c58286530ca22b7c58a8e3713d226944304f7f94c62a8c207834d1f4e3dfc58a88612272217c67587d9162241344ff89f9124e31941f283e7038622c404a88e7122e42ec1b7907101be40dc0b4504d881e211c3e691429eff3e9c5318aa3081e0d344308f7f13fe27e44938c6507ca0f9c89c8ceb20993dfe5318a1b1546103c1a68e0922261ab43578c0f1efe41ee49e83e7227233ac0e18bf0a073039471b8c4506d53e9e81c8b1510be1f6c7d35039960a298c551840f069a218489c8ceb207227fc4fc892718ca0f941f3904d838622ec47e8f7b0f5a0da410c82cd047940e65318a1b1546103c42391570f9a2c2458690e922813f9e28b862a9fc70dbc84883ea9b6b1eb45864c67843a08f22fbc5e50c52373c41a43b39472413c1d98a9918ce11941cd85f6934b103c1a68cb312763824423911322ae0f9c3e7819121a517de81c8fe71b6a103c1a6907b1fc63f9c6da89a5124617da4d2ce090d5e444c35688b3122e103c34d834d18ca424c1f29139209917de7f38e090d5e444c6da86ad112a2694207869b20f60d3438b836b0bfa45442fb914f0dfa0f9c021803f127a3264315507b8122023404986f5212d3f9e6da90391fcd36d6419834d1b6940e63d2882b15953f9e207834d0e2e33ac7f38fe393fe27e4493893318ca314c7f183e507ce44e411981c3054e245c04a803f071d3f9e2078e0921ba1bc48ab8a7720f629ea7b5c0e50271319e54c846515a6292c5498fe70736103c1a68f6b081e0d3470488470d5a1abc63388b3181e27243eb8a65124631941f283e710be33ac0e182fd17e13f9e1cd8ad31526103c1a687171fce3dae4ff89f9124e31946298fe31ed53f9e5c08ad31496103c70490dd0de241ec5c84d47805a00ac4018c61215a285a686c13b18bb237c4c8489b8eae23a21d9ca39081e413c54c8fe70f76293c54b8ad718ba226c6a38d0d07662be4323865317262e0c37d86f91faa40e442f4fd59c12444c35786ad22a9351e3dd8ad7152e293c207834d0de2455c5c989ff0c8e18ec4938af920522e0a686c7bb11362b5c54b8a4f1a1a27e484991529a1b1eec44d8ad7152e293c207834d0e2e437484989232052453c57c86fb0c8e2e4a44dcd471a1a0ecc57c865d1135351e3788b930c86226a686cad7152e103c1a68d0d13fe27e44938c6518a60dac7f18233228a2e0c814902b15f2191c5c986f91fa9343622c846915ae2a5c527840f069a1c5c704884722261f3c8a9913d0d5e1be444a8b9311e2190c32381f716e22be407290291a1a351a8a9d145170531761cd84651fce1eec56b8a97149e103c1a691530dea1bdc8ab89ff13f2249c6328c531fc60f9489c823318b9455e37b86f51c12444c34f86a122ab303c89c8bf0a2a73f9c3dd8ad7152e293c207834d1742454c4ff89f9124e424c1b58b8301b2353a8a9cfe70f762b5c54b8a4f081e0d3438b90dd229e45460e181c707ce399449e514fa272425a849c40f069a31941f3913919d6070c84951458c9e226a7f3c40f1792292c56983b50f6a3f1c7f389e91966340470488471a1215f4790c8b31e4144fe30a86911c1144f670491130d5e1ab47e450418d3e1a847e44ff793f224fc33b4fd99236280a51cd04f1fb228e458b90411fed44a663f88f4a08321ac5608b09206f1bc482050258412)) (q (ReplayFast.packedGroup 6 0x6400b8015006e0d0c8d9829b079a09644db883513ce300c1c8811313ca45ac51e86a513c618f4309516b807200cc2ed86430a91290687080390066006400b8015006e45ac1a18a41147a44c44e385db05363af42a183170f2609d2520c39f0696284c5058029106a27a44f389f11966300c4d88849108a3cc47959057083e2a7452087d3239545ae00c8017002a4812898c7b32091438617c8019002e00544ef842f23fa293484bc87110a541ce47a882918fe325c302876d06d9352e01c8035238134c6372886119d319e422a815f07f12f3e2128a25912a251248ac8711a610be651282f9122a33a450c8019002e00544ed89df23e626e41cf8bcf017e28f46518d4a9a9b00e401991b51a99352e1048017002a00648f989b9073e11941a9803500660e3c084815323c20f348c740bf88ca284c5058029106a27a44f3893b1806338c8f4885f19d602fa5e7c017002a00648f989b9073e11941a980350066278c6a58a3d179e0f34651838f021205643208ce31469352e00a8019002e278c329913099d3006400b801513be352c4f18ce9147a412e3648e869abf1bc449a88f71b85352e00a80170032277c8f98019002e00544ed89b9007200dc6a580e5075611941a98a13141600a471b89e913ce3404601836d1532217c675838f071a085c0e38f2d02162fc483c907299d300e401a8019002e005454c86e52411245600a801700320be44ef8a2510da47cc4dc8d5f147a2454674839d212e279482589e3217f18fc74a504b873a1b9423283531426282c01486930bce303463e897f180624fc4628867071e19dc10e8f2d021e042c8704ce9802a005c00c82f913be357c51e89150dca28941a98a19209633a42f6866122d5245600a801700320be44ef8d5f147a47cc4dc886d144a0d4c4cc8f91146224541ce839b1432412c50e86e90bca3d248b54915802a005c00c82f913be21b46af8a3d13323e4451891f3137228941a990bf122a039450c904b0cc21ba42f2916b945a00e400c8017002a00dc4158777136a290428791498ea2377a85fc017002a006417c89df10da357c51e8ce9136e36a484bca2508ca0d4c374918c99d300d4019801507a220b40ae815903fa04a248ac86d002e005400c91f313720d4c84b8a19209619842f28a2d122a24c463b8d010c0633a41b54915947a0f4443691f308ca0d4c0198037071e0e34084825923f242fc2528297122942fe2f286e910da21543488dad12fe32246b89044a12f21b400b8015003247cc4dc846506a642fc1b5840110aa1a448a48c0d212e25fa8a4c019002e00542f28da8a17f005c00a801908ca0d4c491909798060e3c0898da9905a27926afc017002a00648f989b910da28942328353217e43b46af90970c8a197c8b58a35136e266408980e51b520e3c2008c22a12f005c00a801923e626e487690bf10da425c4db80e5229223d44628c7f12460dac20091e510a945268a48a410ea241128b5ca2508ca0d4c00c8017002a191432f8a35136e1bc48c6509787a2425a6afd0ed10da006400b80150bca179c4f289990c8a1bfc6af50ed8032005c00a89e30ca244c217cca2505f243b4510916b23de29428b5d0ed144247c423283531426282c41a89e913ce32cc49d8c0310be2a64675838f071a3cb40e38095122e45aa905c6ad108945ae1a98465221600d400c8017002a00dc1bf8381078210044d383e504b60a9a876c7170032005c00a90bf22d6276c207846506a6284c505802913f620d44f48cb31a0224ec704910b10be2a6467590ed1a1215f415290d2a2d742fc207846506a6006400b801524161914328865f146a28c44db811301ca45aa905c87908ca20fc00c8017002a0f3c1e889b70032005c00a89a7217e0d4c01c882d146a044c3b9838f148224c46808a64a12f00d40199096a17f00d40198397073a0e7c50c8a510cbe425a17cca2508ca006400b8015147a0be44dc8ce313ca42fc4168a50a17f47c485f42f9944a11941a98a13141600d400c80170052005401b91ef06fe0e044ed8397080220d44f489e7196624ec6018849222e442c1f28f2b19d60e3435488ab05f23a2a054c2bb015142f60f190bc9853044c6148dc2a41347044cc51ada35a24d28a9c5e722a5481e24b8748a17f1c5c64290bea40b47f40135203822e18a285fca3d0032005c00a90bf1c1248064f186911d0d47fe44a8945084547f601c80370f5a352a8fdc9b5007200dc3cd8d4aa3f300d401983d102a5454e0729152a3df00d401b91eea3ef23144f351f5885e0fda8f9c035006e10fc1c051f1872e0e7c3878a20a3df0f141bf51ed88520fda8f5c30d068d47a62348f28a3cf0edc81c51e58032005c00a86910d7226642f38602a3c71f7437c8864a3c300d401982090cba05528efc8731b5147762468195090d15d62b985751b6d476e8ec8489032e064c6d651d9833a06646d651d7853628728eac7dd0dda21728e9c7d910c9337e37c8cdea3a3284c01485e50226370c1c79143228a18aa8e7c26b066e0c6a8e6c40f13f5466601c80372331472e6078bf1239311ac796885ea38f0aec3e251c58032005c00a86910d4a470e74389e2a3831afc30c51bf88be0e323b1ccb30ec621128dec7b5134d17fe2ff836c8ec731dc4aa87630c0146ee1b6876f0c1146e641a89daa36f09745f851b38066) (q (ReplayFast.packedGroup 6 0xe3c01c8a21006a006400b8015006e0dfc1e483cb134e26dc12f8113148a20bc4f24ff38d36212205fc38d0072288417c8a29006a00dc1c08401017d29b62f3869b0c0500e601c8a3514da28f417c8caf14513a5620a8ff299e310541b482d385a6121a067c0df019d02fe825848680ef1a94704403985f228a41cc803914323a545188019002e005403b864d13b63fd441a40778072286403b811f05f229b4019803502aa07340e881e31d2a28c451e8a290732006400b8015105a276c22f80bf106a26744f983f9114233c28dcc6410c2d01de01c8a190032005c00a80771d2a278a7fac2f91452117c5368a3d0c3a00e41cc8f2b10be33ac7fa91b8a20f1a946b64ff585f228a41cc89e718060d2c79689e91a02117c5368a3d0072284c50580291f522fc406f8ff5082a0daa03bc2f91452117c5368a3d007228641a583991426282c00c80170052005403b864d2372276c41a89e713e6300c4508f2b10c2217c67587191e5a12245f884151fe901de00a801700320be4514845f14da01dc107803914320d2c1cc8035006605540849107071d46e630e8a190696284c5058019002e005432689db106a41844f38c031e56217c8becceb1f513a563208e94a26323f411e5107926e27cc41691b894db005400c801714da2794416882f23f6276a876c223120a0992823c31908ed3a96493893311420da41c68279217d3a1e378886094db0be4514845f0032005c00a803914323a9430e865f14da0f4c4d38e87146217941a58399006e20ac4da825f071a24c44aa8751208d42fe20c84869d4b00e450c8019002e00544ed8ea50cba44c2853c34b0732117408b838ea00f08dc8534417882e401a825c31d04b200cc01b827f23ad33be41a8cef091140fe37c850d0c4d3a961ae82f90072286430e8a6d07ae006400b801513b609dc7438a310bca187401c8a1906960be451483991426282c01a80330052005441a89e913ce27cc6808c031912228481f8155021204a47529143072218a431581b5080216741b583691176037c10b8905230209926bfc39908ae35fa81fc1e306960be45148399006600dc054838d091a096418e829a9d4b18741a582f914520e6400c8017002a042409481d5071e076c22b83f913393a1e01c8a190ca63a52536c035006600540ac815d00f3073c094403994da005400c801705f228a41cc834b0072276c03c89df1a9648026d4c4df111d01e600a8019002e0be451483990072276c03c8a3d14da1a446d4840110aa21bc9024dc790c233ac4604da98696006400b80152072470a536c019002e005401c89db05f228a41cc8a6d146203946d489990bce37ba6d4c079147a005400b801905f228a41cc834b0072276c5368a311a96277c35c8daf207136263d080269a97106481c4a6d85f228a400a8019002e01e451e803913b6412c4ef8a2d99b635b203cc019002e005401c89db06ba0be409583d9069628a41cc8033006e07c471b89e713e227cc6018ce7114201e44ef80a9071a123412c831d052e269c13e813d01ca278c6a58e8713321a4475240a985f2117c51440798032005c00a803913b60be45148e3713e622844f889b113d2340465981f10e2e0d2c1cc835d1426282c03c80770052210420c8f2708a60da478e8d8908aa115c22d845d133a0fdc1fc8a2d0d5229b4607817f17e202a44e84a2d83e2284c50580291b8e21343918593220d00e617c8a2908be00e230dc41901ca1a941b5892713fe35b201cc2f91452005400b80190c36277c20c8039147a07c41a58399207e12244f1894f217e24cc6188a348c37006400b80151b520be45148039147a0d2c00c8017002a186c4f18d4b133217b43718de68c37044c17c8a2903e20d2c1cc8a13005203942f2813711b2235c63b8d01180632246ba836b071e450c819862b0d461a9c20a914480730d2c17c8a290732006400b8015105a28d4089803910d643b4072861b1b6626141b585330dc21a4449589c719ce196c09b81e30e91186e4168a35007243b4072811306960be4514839923de45f48f24039905a28d4089834b05f228a41cc8019002e00544ef84190072194432d8a31145a14ce07285e522ee0dac491892b1912339c299403985f228a400a80170032277c20c882d146a0d2c1cc8039006a186c34889850c2e278a4c2c0e5130a35d230dc2f9145210644168a3502260d2c1cc8039006a186c51880e506d6248c601845f071d47be00c8017002a100420c89df10d621526dec5e71aea1bc46de51e1931647466598953238b21242008d309afb04e46be8390a08b143c78542f985f24122309c877107d0be617c8a510c2641128d9d027108d184e3cc8a4d0f3e28741e791b285f30be401a80370c26288421483808c27006400b80150c2646d64d387b520914386236838f038e2182520c0c102cd184e8708613148102a62c680a88c27184c898d1311459440e20f9102a2d711b4087838e8c271a4400c8017002a45ac013918f236a0e7c01c80330032005c00a85450a12184c4f285230f4226d2309c613238a472e41a8dcf0c554716084811323c22862309c039006a006400b80150bca184c4f151b5873e0d2c00c8017002a1974321864f106a26dc51a8a3113ce40e435686af1806322420f91d0a31f471451e518d9dbe0e428b5c691073e0d2c01c80350066) (ReplayFast.packedGroup 6 0x1a3292bc275053549563228724a4a725544988c30a49f3bbc137524d8f762b5288ec6911bdd390e05b80b5012e395a190c34f22390c1623587df0642097418249d993b22ad49268acd0f72390a4ecd24d13b23a149288ac90c3a02ec05a80750a8e152428484d10a0a493c41a89e913ce340464486270c5a209c084886124a63d8c5505253816e02d404c8097013605540ad80d901fa43e41b6823908be2a941e68ab0a4a302ec05b86e10dd21d1c562524f816e02d404b839707562a8472bc15b02ba034409449d9817602dc05a8c5f0a8e152455c850909b217944ec898b11ee31dc4f88605106a03641cb83ab1cad27662f280bb016e02d4313862b0dc21ba40848ac50e8e1a443008c7713d2276441a524d8c3a1df405d80b501361e9c9228ab4a497171c390524981fa1852923c269053549162a391730a91490e27987c30b66135a920c43507ed188e4138622a19f2fac867523f835e356450ac02302051d6e22b8353142a1d6c1f2523d857a1f2291dc37b247310c42198080a46f1ba442e86270b3e145a89bc2bb07ee0c643e242f585ea44da209c84510921f3c20988aaa46b0fe41ff81b105ca0202919c3c90796015a918c42d02f206ca917c7650fad17d62f985f4a45b067c0c2522b92a619dc81b88610b360704060818d060622c445d8bf111ce223c83c816706b22552914c8510d9e489e21b88529f1319f433b81c103223e22912c5db0c9e1d12911cffd0e361c742dd819518214886438921f8686208290ecc851092486e38c8ceea433217c675803505ee2fc290bc5db10f61d3a90aca5106aa223a8c8d1910d11484e073920f1a4e36b24dbcaa1003a007c00d89b6a2930d2c8a4521186960e641c645c18b821a8c8d4520f83de1a9c38e50e7971a439c59c5021864e30427f5c4bf2041005600a8fea989f0054627517f802a45fa86ec01521b932de00a8cb6941f00545074cd1802a3342816c01520593d7e00a8f5e9ab700546ad409f802a027a04ec0150139011e00a8046814300540504049802a0122025c01500953a9e00a8ea68d9f00543674ea1802a3a826b3c0151acd352600a8d48990300546404f4b802a3d2a60cc0151831020600a8080a41b26d44d9879d138d4826378885ca40b16042b2520185d20d228fdc9eb129d47e63dd87ad134e093c4d951c3802a315c43691f3087e027c8fd91f923fa274400a885713b6009c05087c90b06470c2b251fd85c60afa8fcc43f23f20dea8fdd1f918ae21cc4ee91f3004e10fc49c91fb06f9470e00a8995183209448e151fb802a02744ca8857035e47ec22a8ce310be27943ed882f136947ee00a8cd907ee06141718c18a3f3315c43689db23e6009c1e087bb134d47ce4388c56a3e306940c24ded878237b28f7d1c3004d47961be8381079209528ebc1af06f9470e3d689b293ef00544fb51bd843e09928dac6fb08c621928d4c6e90e35213620c884c980f139426f8c06a31f0054024804b0f36463a8ccc20b0e95463e4da91838fce1e5a848c62b0b3a18a24b0c96117e2145c088862a817f18a405f8136a09708d41a7836ca093044c09b4d778cb6184a5f6cbed18a5354e3f991c69a9b143c54ec5ed0dc6189a13ec13b04fa1232526c42101c20dc251ec799004d28a62f68a28946b0c7440d4a318b72150a514c6f10c5128862e98816942707c409b4a0b8d4a186c387c82718190be62318c1085e717b4371862884431a946db40a98bca18aa01cc687006f16d43e14035837606f4430403399662532014c2010e8d005e17f80168033088410b8368802f0bcc2434015a092006400b80151416276c054870f0072288417c8a29006600dc41a89e713e6300c4508035090e122418e8a13138e00a451a8a3d14620a8412c83c7149928f600c8017002a282c8de89da805300a417c8a290032005c00a864b0c8626dc0f88a3c94a30d5c2f58954946300cc01b829a806b00e45108035006e460a50ec7230b26171a509c015002e006450587b313b5282e0148039144200d401b883b06fd02fe0f18d768053005400b80190072288405f8353133a412c4ef870f05f228a401a803708be00a451e837f0702463c200884913fe280c67988a1106a122452881f1235100a600a8017003200e451080bf06a6267482589df006a00dc1bf8381080200a40138a0b2332211a505c2f91452117c3878039144227fc5018cf3114220d42438a5106520f2450e40298072288401a8037070210041bf82f91452117c00a8017003202fc1a9899d2096277c3878029109227fc5018cf3114220d4430848914a21b840f183c910ea20ac54e874d134e354c4da40298072288401a8037070210041bf8015002e00640148a51079235344d34029802a005c00c8039144202fc1a9899d2096277c348909114621ab435782f91452117c3878a13141600a441a89e913e632cc450884710be33ac4308489090e0bdc0de82d71821412e01a80371feb10d41c04a4d936e291608983929433137c30040bf815202fc387c03914420e5c38740bf8072288417c8a29006a006400b8015006e02fc4998937129e27cc41a8a5106fe0e041e483cb0802269c4db8489090e0ca40f88a4d1a9a28f205fc019002e005405f894f19e629144ed8039144200d400c8017002a00dc1bf8ff514320f1c8da4ff585f237a45144a45871a)))) (q (q (ReplayFast.packedGroup 6 0x307490a812b0e2e29640558a1124fa39f444a8c0f1d1623c44b081f510be0bdc70d527fa4ea2f8456c4e7d8836296405589e913ce32cc60e88471d161f442308ad115aa217c73e87e3159949f60b6927515b248540de8add02561c5c0558a1111d622ac0fa83a5083620d44fd89f305ae2284247527b8d5a13843005271a4ea2b6405d80b713b231649384e43905a390a90ac46324ea2b6490a8860a4eb02dc0b6865f1c0a02ec938c74724ab1b846535251816e02d4038815d02b60344082521582da026404b809b0df61bdc55e8c591f6a191c934502184b23a161d283929c370e942464323864640826ddc6771adf152c3e142ab8ec613a20b6c16d017602e405b82ab15aa35bc3a586e11c4535be0b68e0505562b540de8add1b7617e40b687251ade18743348ad905562b5455080b9016e37a441a8ab1072e12e475e8e0188aa398a6ddc6911c350aae5508d6f0bca0aac56c8dd913ce27a463b816d017602dc6dd86e10e9638043be869118763a12155c16d017602dc702874b0dc2250c6e9427da2c643e20b6cd6f0bca2a840de8add0bf2026404b8071013605b4357869b0d5a3ed41558ad910f221d45588ad508ee458c554827d0802102455683f90302040c8dbc83906f909f622f83a3022629640558a1104fa32cc42387cd0fa22b246078cd3154a0ca4243894f129624cc64c8c1d072604448db427d88be0e8c08988d9126225344c58393090e370c315909110be005c19387db04f9458e1d180e508320d2c611927885572a841d58833037a2b740b686ad0d5e1a446b785e5154218742fc8a59017602dc0558a11106a27a44f389f113e6300c6448ce71142044c6e1862b21221b843a386690a5e0aac928841b115622bc8b18825242a144413e845b07260c0442f427d8156296450888ab22c60d544598907181e45145f8839303ca09f413252518226424438b8a5901562ac443d8ad502220c1445d88b1115223c40fb813b0f76014a182c7df1da50aae41a89e71912044c3158dc3180627cc0de8add015628444fd8305156221ec1558ad5228630c43e89144860b20d44f988a10156284492882d7181e2964055845f24321222155c353155a0d2c5548355022642440de8add14b202ac508887b15aa1f343e88111159222cc6078ecf122e2fc455282ab0609494622f8486a33f106c3e889faa11303941b8411182221bec3144ce18b42422260ecc8919c1258652c80ab08c2118c5f841cb84920e020b6c9611ade179455081bd15ba02ac5088c1d15aa21d443d8ad915620ef46f48def13d227cc06e80e318ee32cc3008849108a33342bd82dd112a303c473816d0396396c52c80ab20fe2fc4707c4611bd71f8c42f41cb82221bec01a8463039530767078deb156a35bc2f28aa1017602d46ec8ad91c0a196c92885490a8e13642848c1c9bd7025c04c809b12c23ed46b785e5037a2b742fc852f0f7239d456c8ac91c0a01d4568877309fe158c3438deb1971383e6b785e5037a2b744f48c771966180442284d90f9a37124b0c66f130206f456e8d6f154218742fc80bb017202dc05a809701361c543a3919f10f221ec56c866915aa14bc3d68ac912c220d48868e37072e383a4b0c6f10bca29640558a1113d2279c63b8cb312a6322453686011fe6211433b885d01c63fac2b782dd0fba1f7c3ed8c0f12c1467e6b78e61156135be05d80b7157a31646b78ad90c8a49543a388790dc23792722cd1314d935be5508d6f15920eac55e81bd15ba29640558099012e284404d8e450dc21bfc7da869b0bce20d46f789e918ee180442e84df2455391662c8abd017602dc93a87469adf2a847228d6f18b22af40de8add14b202ec05b80ab0132025c508809b24e2190c3a386e10dfe3ed434d85e7106a37bc4f480e318ee32cc4a986011fe6211481b867710ba21842b7919ea4e32a847228d6f156a2af493d927d24e140e62b19038a4e3025c04c809b1f6a17e4938527d837a2b742f3869b106a27a463b8c3aa4f706f456e8a590156026404b8a1101361b8437f8fb50d36179c41a8def13d2038c63b8cb312a618047f98845206e19dc42e886109c2467e16e81c10b36467a722c40118b22af40de8add0bf202ec05b8099012e026c722883513d232cc7f98fb50dfe1d1c321927198b201d4568926b8d0e158c27f877297df2fbc41a4e358812211a6b7caa1072e0edc1df8aa918ea2a921f4c41b090d06f61f4886f15aa21ac56c80b724d602ec93886e10e8e06f46b78abc837b0fa44358ad910de49c404b809901361bc47da81bd1c6949e622f8c30a4ef158c34352758c861ecc55a526f80a604f21f4d26b10a106f605b926b017649c4370874710e62ac40de8ab90ca61a24550815f1bd227a449d8ad110ae100448687d910b61f1415183f307d22ab20ded27110e62b54337926b15621c5c52c80ab0132025c04d885708020e9422f883513d227cc63b8d011142121c2448323065206f4552890d0b42225c4d486fd19a649d493790f8a4eb1be437d8a590156216c3ef848923b63fa2939c8eb03e949c64398de4a4d302ec05b92690e8d49be0728d23213e0dc2936c0e5154149ae35c8980a4d31bfc933c9d9157940e615e89949a470edc81c80e51a4549960f3871ca4c70b5c243526183020ff292fc275052d49764bb85c6a4b700cc24452598302) (ReplayFast.packedGroup 6 0x1ea45524c8f991e180272fc4651ee5316606c837c98434a6456c81bd159220d44f38c0319a62a9489d8add1cbe316455e882f10ae2b3421a845f04be308289dce5f157a4a6456c816d158a06f45648075156a20d44f489e718ee300c6698773154a136427d8ab90d4a18044178827159a097c8df4e5fa5322b6489d8e5f15b944ee94c8ad918f22ae441a89e918ee371426c8db70d2205b45628857086a32ec5564ef598f22ae272fc83513d231dc72cc075156a06f456487731cb213ec55c4c79837a2b2403a8c789cb706f4564877722760dfa72cc1bd159205b45628e418d4a38e661c8db69b1b10644fec3991c3101d64fe80b90176206c3ec8075121a2ac2568cdaf06d127f656a89fd0fb62b344158e5e93fb38e456c928b10b925460f48d8c80eb396c05d80b900ea21dc410407595a2371472d8e4100ea14bc27f809b013239643fd8e05037a2b240b6809b105a1f144fe8ef512a139664158e5a9c83371472d80990136390443b8e589c83396c6e280990136390472ccad11cb22faa95bc6e50d2e1c6a95acc771b6d4ace1b4837106a203aa958c39f06d54abe06d836c9cb72b6471c8ad90f4e396a956ca0907ed37160de8dc4a557008408052a98046060a953c64b0a914a961d48aa4a54704246cd52a18f0e368a94fc6a517dd4a76072839d06d546be20491aea50701c408280b7016a025c941529b873a37e2941d2512506054a6fac29f1bea09d294cd28b194d360e0de8ac9017202d46c152978dda346a94ac0fd25270f1c1bf529193fe33cc71b4d83849e360a947c40f108d4a3612783c106f54a2e0b68ac50dd239aa944c45f24214a1e114826ea50b21dc7eb52838c9a04a2940c22b04a928965128426a4d303f41c04e6f804204126cfc4571b3d38461e3865701fa311a6ffc34b072137f64918c031ee530867b98aac9553043c09d495195521a220dec75d017202d404c8097013639bc56c8dff21f237f44f489e71a02300c3da879b037a2a945668aa107560d2c4a88369080238441c7839108aa119412c8aad053627d41fb4951837a2a847378ad90f362b343da8aa51bfa279c60180b9016a08c44a8829b04b23084708c1131c2137f604d8099012e37fc87c8e6f15b238dc55081bd9bfe39bc56c81bd15621d7403987b5154a0f346fe89509bff39bc56c87ad15aa06f455880b724d210a46ff8c690f6a2a926ffce6f15b205b4562845519c637fa934c16d158a39bc56c8aad197637fe55e879b1bfd22b61a588aca36b14048b2c023020139be6e98e6f037a2ac43cc8ad510ee45941e7879f1549459605c80b71de212e2737c1bd156202ec05c87d90fb62b5443b881e9cdb1a94422498d8dd21794352898c9ccf0b5c16e848e9c5f15f42bb87229c370b541964dfd9bea095a505c3af141537ee0b6904e9beb02e405a82a104520a7a6dfc2a1053e08a412b41bd921a1f640de8dfb15a92aa604b80711552008415e818295530264039899503020afa4c0c6e5194d1c9626a8526837b1eb46fe8ad882db05b455c8725037a2ad44c08ad910ea39e47368ad4930305b455c81bd156a193c4c080b701761d1c04d809724d21c5455485231c5d2aa60b68ab9037a2ad43278e6692c3065c24441bd8e4a05b455c81bd15b2194443a882d105639bc56a41bd82da2ae40de8abd105e38ba0decdbf155206f456e8961155a1164204816d15721c5c0558a1113b2194c67789fb106a2a840f589e913e632cc4508ccd1d0e121c2be82d721a52aa60b68ab9016e02d41cb83bd07622a8455486531c4d25860b68ab912c22b64328872510ea2b546fa882b1cdd37d66fa89619c3626040b68ab9017602dc4b08abd0c7632e43a35039883237024b0c725037a36fc23d883310fe1ffc56e8e1b130205b455c871714b202ac04c809701362764329872f15420ef441a89e913e227cc6598ce71142217442f91b50df21bc422a846112c23a2c7da897d123a1a1c6199281207221242be86b100d245940cd81971a8b3514196528182da2ae44c087250e5e30cc34381bd15ba217c22a865315420ef44fd903988022b4481c83f69c371f646fd8e1a9c4717b43788d709c3736fc23d8ad50e4a06f43ed8dd310fd3796350869f181d36fe3928ab110f22b6443d8e389ae700840c14725930202ec05c80b70e961b843928e2315a91c9605d80b713021d2c3708de5037a2b7405d80b713021d2c6df816d15721c9431d8abd0ca22b64370865315423764430845513e2339c4f48cb30cde1c5c05c80ab142235cc25c84b7072e100442387cf0fa2434c0cd8197209136fe0b68ab90e4a18ec55e865115b2194c55080bb016e26043a586e10132025c04d8fb50bda36fa4c0c16d15721ad44c0416d9c3605b405d80b70132025c04d85e50bce2af462c8fb50c8e1bfc3a3527f838a18a293ac39f21f1386e0b692750cba2ad432f8ad91c72386c55880bb017249f643d88209ae702e405b89e9196621246b98860a4eb386c558816d037a2b7405d80b7016a026404b809b0e4a21e443d8ad915aa276462c874724d21b847da869b24e2180c06c815d079a1eec5525271930627fc42e88011089386e0de8add02da49c4323865d157a2ad42f2927f13d232cc90a8c7724f6386a90ac41d1cfb1abc4244e1ba4fe27cc450816d24e2191c55e85e5037a2b7493a8ad913ce)) (q (ReplayFast.packedGroup 6 0x76c06b5153a48a44ee038829500ad43fe1e98c46a1bb168c87f505988ca0d4c1ca4e758bca39d2816c11b0139405e8278b18a01f2064801c2e1068915b62b685c69f5709a414e4fa188ca219a789c5b101313c1e17583f69deb24fc430885d0cee0c0c2cd8d689d2b01c42ed865b0c261d141e883cf00ae15242a384d11aa139e61a98b189cd7160c2b34e698dc61c6a6cac3991b2939762f28e5ba32e211272ccb45167e1e645a04e4f967e08e457f4e4b80f61b7a721cb450f9a2cfa719c0d50305383658d8ae1163238161d1910e9bf71e743cc8b6e9beb2cb459487a31639374e038801b21b937363cc8b129b8b3c4c5bc869b172d36ce08e810502b936862c386de9b23168c2bf85e09b0711343478687034a162436f4cc783e2331c6064a1381ca0ebc5094d4b835a114a621c5e51bbe20a42898511126e310a685c65b0a8102fe1a585e5022603941ce8c31126224d463b8ce711ee180c34880be9847308c6184c7980e2007400f801b13bd317e2968c078a8a151c2c2850495bb392457d4ad996d61ebc5de4ad589b21512568cb8b159b1e7c5834ac980aa0a82562c055053d2af618b80968c37186c575409780e2025a55cc7b1161d2ad64118faa956317947d043b384ee0eca045c35d011526561d192788fef0d2c4ca47f580e2068404046d98fea029c3fb46d58daa01f436c4aad805e301a552c043230126961ae89a48aa315449214aa1869a454a52cc3bd1a9527661cc8e68932b0e746d94987815e405a392ca432005186e1d7861a8e1f0eb474a4597899a165a112c63b1ff506f6168822482db0c3c82c41238b561c9205dc22b23f902e606a8122816f13642a040b58a8a16942a440ab80e2007400d801f1369026e038801d0036007c4f0409980e2342a04bc01d205901d65c28d9b172901ce012825280e31c3c56e80730136026404b899521f201d455a81bd15920e641a5816d15b201c441a89e918ee340463c8ab90156192c55e8dc509b236dc34887750136026404b899521f208c456840ab80e611ec4ca816d07b22a8404d8099012e43e41cc8ad9106a27a4680834b037a2b2405c80b501ca37e41188777054213640558aa480e305b456c8075156a02ec05a854700e2148c933407182da06f45648075156a317c05d80b50a9213644c380730136026404b899521f20e6456c883513d234042a3834b08f602e405b807122e62b341ec863702aa0364082836d004208c492b498780e6026c04c8097132a43e41cc8ad9157220d44f4847b154a0f5c055925124d905b60de8ac91ca605b2495c8df130d05b60b68ac500e606f4564870f15ba026c04c8097132a43e403a8ab51cf22ae41a5839913b22a8407281f11bf224ac6738137022639aa4ecc1bd159201d455a8e79132a198492883d3154a374c72787a515a91c3e039809b0132025c4ca90f9037a2b240b68ac5083231e43ba8ab904621a9468c89fc80e7026c04c8097132a43e4039870f073a2a82387c073072e01d455a870f15b2198472140738136026404b899521f206f45648075156a1c3c56c8e7915722ac40b68ac500e60f44550834b01ca276456e86a50eea1dcc11884d9201e37e24ecc70f15b22ac44ec8e0510da284455689951bf52846217885480e727643878ad9156202e405b807315ba21b46d0842f097501ce04d8099012e265487c834b037a2b2403a8ab5105a2af473c8ab900e639644c38775192e08c41298df900424a0c55049d98e1e2b6455883cf10562b32387cef50136026404b899521f20e7c55881bd159227645528a1115ba1c3c348883513d234047298a58995b1b8454c4a598136026404b899521f20d2c568470f837a2b2404d8099012e265487c80b9016a20d44f489e718ee300c387823105421ddc1e684d91b962a82387cd010136026404b899521f20d2c03a8ab5017202dc387836d06d22a8406c8401079a3bcc71984b0942305b45628075156a026c04c8097132a43e405c80b7016a1a9450889e913ce31dc6808c0314b20d2c6568aa1079a0a8414f823104b20db406c8f071de532b604d8099012e265487c81bd159203946fc8c21a13e1822566c0b9016a02646fa4a598136026404b899524e9284604d8099012e26546f990f893b327645088adc8e1f340463b809b0132025c4ca90f90e1e37e2508cc791572026c04c8097132a43e41da827700ea2ad40de8ac9017602dc05a807300e21dd43b9825309b200840828a1113d231dc0558e5901ca2af4550864b0a8e18dc0aa4a118136026404b89951f8e43e24eccab11cba4932055cd0118ee026c04c8097132a43e40b68ac514b202ac50886050c12209c35186a71b220db24cac9d915b226549528995072e06f456480b9016a38324ecc16d158a20b455e8acd1562392c56e8e5912fe322437489d8959b360c55283a1132927660de8ac900ea2ad473c8ab9105a2af42f280bb016a189c2848acc932b265441581bd159201d455a899518422ac44168abd1c962b7472c897f191239e455c89d90ee6179405d80b5013645cc566cdcd0a8d2766945899595b230845588075156a06f4564816d159a2af44ec8dc509f613bc55c913b0cce17944ca83c3106a09246568e5aa2772b6455c8abd18422ac40b68ac5016e02d44ec88350cce279c1e180ef19124a8c0a94acd837a2b244178acd19a6) (q (ReplayFast.packedGroup 6 0x143c98a49d1803627429c7c0d3271d4eae48d8828a753035405c938f02b94e9e5408846a74b01f403f844ea7472d5420c8b26a74310644fd46318c6214929cfc1df03ae1a229cec31527370adc117539995022f1a9cbc86110be4ddc3ed9378a72b0c6418887c4a72721ec40e53918f322d129c7c1a103054e361a68d2aa71705640ad81a702094e265c085e517214b5696a8b0aa70f320442b53859672179459b536da6da2dea9c1c3c323094e061e49300a6ff0f241bd537d97722f043cf8b16a6f72e543748baea6df4dbc5c55379974e1ba45c6537797221ba45d553759d1e2eca9b9cb930dd22eb29b8c85710a210bc442536f8dd22e929b6c6a517494dae1bd8381078e040a9b4cbfb108a2d343528b52a6cb10e404051558a7a402e2c284fe937305e40d683fc936b4554462846b201513760d781b10d22006c00f84dd26ca267441a835313d2279c6598c03199a38244f089b906fa0f0c1e089b7134e119400d801f0f5230c44da44dd80f606c40d283fd058201f491a84550036007c42f88610fb21b843e1856509ba1aec4ee44dd80f6062403e801f003600ec4c9894907be05e4344869118321b0491a81af036231e44f1845508ee11ec43086ed0dde4d9441a89e713e233cc601885f18fe4a7c4ff884905ba137437489b5936a1656417932a89bb1f8c5f88595181e108c26e834b183e4d9e5fa838ca6cb0e5c1cf837d13714d8e16e8c10a6c30ad49ae808102f21a3c34686e11c4a48d251eca3d13654d7e040935d8ab61f0a933d23924cd4d6e18a8476a6b3075406a8128a6af2f0434d8b9aa6ab01f403f845098db21ec6365353849e0f041c1504d90f641329a8c5850b121d3a9a7c44510a546468c88e890d19266e30c80d91335433e86787c2a69b13ac2a1857f09ad4d2e04093111c254d261208faa9a6f176c69b53478c823efc07e86150b123a9c8bf934584960e0a9a1c641249146e60c989869f7f03f48dc416182c23efa9a0c44d0a850d9e1b38b0aa67f103c9478fd907cd4cf647081668203185c53c8100a6771cbc3948610a6730cdc14b53378832122299ac30b103942360f5908ca6671fcc3f88dd2a66323f4457532f8ac64b02996c01b00954cae00f801b003a2792994c7bb161d416e66683e70d22416a993c0570a8d0d2614f829d05ce0d22992c08109fa1842991cea1020601ec12a532199663ba298fc2e7068d16962d28524a63b194c9638614a637147c31c52798e0649e298cc7eb262f0ce440d4bcf9b3a044c6fc87f70d4a1a9c3518a1304762f3a98ac5e51bbd384e07c837c88fb1ba43529315109211f441a89f11362384c671447d88fa338a98ac6a50dd227fc5008cf3136220d467184810e394c4e34d867aa62310f421d8080a61f179c3498deea61b03ec04049018d121a1c0bc855b010109e620c8017090e0da4678827904ca240411e530b88be1e2442f4cfd8832253c4ff90bf09122fec6b682d72432065c67e5309890e341c1b448b9886e22e2983c3ab074a2b928afc74f22be1d12982c85310a21b448bf42c385ca0b0a981c86d196d4c06120837aa083102422c8ccd1c6a1224243869f0d42498c60792189bcb27a465991391bca41043ee92ff8dea2172820c4692226410474584129bcb44e44f48cb32226218467586f71d162fc46f2841285730ae400e52fd87fa075c0c252fb8d2e34c297cc42d0856020297bc85725eb10e421b8080a5e71ecc5b152f18f5a2e42451c37b11460e02977c86f24514bb61218cfa9ad3217c6758d68a4c70b7493142d385b20b4a975c3a106aa096c8df52e9830a02040eb843705620fda973cfb3161a1ea45d84fb38f363eca919cbb90f6a2c5a038c071246548d60389234a47701c491d522980e248a200ac071002945fe038917e996f01c465b512d80e244b2507c071141d33460388cd09ebf01c47af4d5b80e2356a00ec0710039006e038801a803f01c400f4ea780e23a9a367c0710d9d359e0388d6693ef01c44fb4c8180e232027a5c0711e9530660388c1880af01c402b405980e20162624c071189102060388080a5cb0b748ff51f187fa0fdc0eb91f0a3ef17948fb8834a5c717a42f58bf4a5c31fb42908796a5bf01c404b801b003e00740258796a5bb01c436086bd01014b6e0d49184989f03f462752d985d6095a868c071003e434296bc45f16b54b5612f8ba6a47301c491c4c4f80e246141bf8c4f25a70bac968c1b1089d4b3e88780331c694b3607c83c306f9087e5f08457043d435e038801f21ad38ce0d28e329e6f077c79b52cb80460084282807f04ad4b2630a86190c9e1402963c0710d8e1b2c04052c58d7a1a32961c6e91bcd4b063e487c306260afa95fc799167d4af63d48afea57701c400e801b003e267295cc7a117354a9603886c322fe214a6a4c07110da3522951c9af0dd2368c3528f2b20fe1f8c38d8e77109221145f8857505ba303a94cc0711d6e283a945c3cf0c254a0e012855f058149e6038855b01021aec0b986889c670754719526d8d362112933c17907f9495e15a87c4a4a31e6c594524d8f322c9a921c3431d7947f643d89249203240447c432788360c9c2434c6d84121d3210fc9f31142279c60189e9127632cc2048353199a38d48898f7307ce0f942be81911156005c10f8c6c948319ec33b81c314810486090809ca303) (ReplayFast.packedGroup 6 0xeac570556b8e061a22ab4c6b91b25559e35786ad1155431eaaa92dd218d55961cf8b1caa7f03fca9f5563927a0f9442f9561854632f2aafc40f069a0f928c4c7592311557635a948eaab7117c5af555990c2217496b87db2985555e9e5885eaaab4b743445553aa9e2dcaaa8c56724b1553e5b086a516cd55364999210aa970074160554996e6143c5ca550d85d64fdca868856a7e74fcc42855479a3a094460c5545a4720fe2aa1c56309ae1f0c2d994b6aa8348f415e822f0ac21f1418b87faaa7f4b7430c553d8d121a1c0bc8557010154ee0c08c3322ce0fe434792dd27d606c42c186de97f32fe4050553988563bbca63553787864d2a868c01b21a154d63f591c6a7d71adc9f555338c8e31b2a98cf0704a554be2b087e90f8553ae23794eaaa5b107c424552b8c22186407e866aaa530bac96e55278aba007a725c07f1c9554961fc83fd06220b02a91cc1d0e4954861758452aa3f0f1452d551d803e05fc347551b96ba106459755198dd22dd2a8bcb471c9a2d72a8ad2392931544e39e84b6aa23097c582550f965635b45ac54e3a79a0b8ca71550da7fa1a0c8b3550b8096011c31c550986824be4176550785ca1f22a82d2f907f5540e6938db6aa0310645ac54ff966a2c0c5b58e9b16953f767ee8b3ca9fb2d245b98bc1172a2ebc5c2850f0dd20d4c98a54fb8cb24922a7cc9a5165553de2da87f8a9eb1c04381801ea7934f245d454f397022e443fb8af6a9e310a41e294ef87ee0c1c25954ed97662db43db8b10a9d70cec25b54e99d8e12d29d6cb6916f62e2c9d68bb0a9cf2e0c2f28b929b0f361c57454e5822637faa71d23907ed51f621582ad28f9538622f8b5ca9bf329c5aa54dd969e2d346e48ae4a9b726bc38e54d98bca35c2a6bc3a507522c02a6ac8c30072513400f54d3971e1fdc57a54d1835a035aa67c68d07e61f22a66c6870d1216040bc8080a9974f2ca5e885ea99310dc42b426da73609b400e54c7856208baa62d3cb10b93b8e43d8ee2a987117c5ab549ba9362e02a60c2bd07fd52fe2149382a97b117c5ac54bb994e2d629cdd39b003952e691e80a1296f1f0ca2687faa96b2cfc57f879f168152ce1a98b429523029c54854b1a8361852a57c09f0142027451e54ad9cb252ae4d294a9965a404c59454a7a836464474494a5814a4e3aa51d44d00723872a50cbb1161e2d5c5248b28a93f1e7c582549da89e2df2a2ed45d1729526e5e586a51755513ea278bc0a9330e041bd83cb0205525e4ff89331d3552563ed8e4c9d37097c74d549390924f7458c8d6d1665519e9ee9467163152467c5905510b9523e3299248832f065c247548d873e2caaa45cb45134a2cb206ac0d5008d52269bc9444a90f2d2459e86a5166d52165a0845916ad520e0ee81d50d155206a24885ca8ff020407d931c8073158401c547d86660bb201bc561006d51ee59e86e91671415682a8b5aa8f30ba4228547786521d6aa3ad31d07b951ce54a8686a8e315843808686a8df0f940e08168a8db2e346e18af29ed33da45c7546b96f22e245928ccf15dd43361f590cd07cd51a60b98080a8cf1064599546598c2287a75cc1a31d71518e5e38b8f175208845bf546196fa2dd46b88b60a8bf3eec561545d97121a945ba545b926624f2a2cc1151549515e2f28de786a6379a068c0d1008d515622b8b4ca8a72a645a1545187ba296aa27c6a5174d44d689a8b7aa89b1f0c18987c8a8972ffc59f5449a88a1f6ca23ca991689511654c8b40a88708fc14b4a3d803602ac00e8a3ca883099c117543fa5622c9aa1ed2b1165950ee5ca8b851662333c57d5439847e08baa1bc0a30ff550d60be809ca8671f3494754318f362f02a17c24b06f550b63cc8b5aa26b44d45c0542b8b5e3a22a14c2e50701509e38187010039509622f8b32a847080490b5421881e0faaa0fc2b90f89507615987c8a8371a1ca0b868c9cf30d2c73c5419971e2ea4a078ce2a82f07649c75415a81e218252ec465169101e60ae8a5d00f20562a03d407167d504e86d85010b121a1aa08cb4908b22d7aa07cb4308b22d62a06c6bf1aa1502e00d8182a8131ad46a8540788ae2d52706ce0d164950166fb8b4aa8070f141be54018e0216da9efc31106160bb21fac4d30f924e545f583f50d1e077c9ef53ff873e2c9a9fec2b50f914fee3748ba8817302e431c53f9972a2cc44568afaa7ef4e5415a87c50f9215843fd53f583b6374a9f9d22718314fc68279045967a2bfc58c8b3516822ce4571825f0dd241129f7c67f0f8616d43fd53ed968e382459753eb8d7602029f4cb850bca2e529f3c1af03620e029e8c0a527a14f9659c811315c54f8e24b84990e994f862048b4ca7bf16d400f4f0f85663c3c00e53dd881e102458d53db97822f343d48b16a7b32cfc6668b54a7af4c441be53d586324cd29e9c6e9171d274600f801d13a14f460538478a79f3a7c42453cda4720e0213cc3ab15e1006600c8278a7972eec3ed8bc2a7931a945bf533f869a4cfa903c499240d4f1e2c084d309fd4f165a389a5165d439e8738b06a7874c441c053c1968e2cbc1a683e6a77f018c50b53bd966a2d043d58afea7774e1459c8dc315c54ee61a6840307cd318e6318a22a76f3a2426980a09c9f393c58c4d2b869a319469553b589a214929d9c3c706f94ec600d8026a75f2f541cc8b5ca75b)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x5b66b6b81b1035612eab6bc6df2697161c410419f905a4d2c348819f20120e5c1e896d59cf24fc482793851632393c63e8ae2ada75b4c5ca5009907e198473c93f1209e4e1457f8b191c9e402457156d394ba39e45298a9b15b62ee458b937b16621d441cd8c42a7e3413c59b419fa696016c0cf83d127e1067e725883f0cca5b4c36f952f26be160c3f5868f1c66067c77d8152ada7080c0d881af096a12ec0a993d106764fd29a5ce4b078a20b441f8d832696198402b96cf0dbe54bc99785d70a5a150ab67c43d23ad4d2e41683c51c9619949a5935d0fb25b3cb68cbff16815b3e6a096cd96d25b2e3d58b0cad932ca4593879d16395b1e5898b45177a2ed45968b5b202259b2b62c0e515e939265aa8b3f164e2dec5d28af108b23922b61d04f16815b068948600ad7f21b462b56bd96fe2e3c6cd8ba8ad771e7c57f56b9974a5ade3cf8b0aad6b21a49524e7596fa2f04a4e8e74ad671e7459a56b18f32269459356af862a09d2b56c7db17955aae3ed8bb4a4bf27d415789ed24bd50de0529436ac97592c57d56a98d6a194430856a78a1e1794b52c25f2d2d4ec600e93b0ad471e745b756a185ce0ba41c0569f8ab61adc343569d8ea256963cc95a4acd724ccb35563f803658fab4dc79d16c556965898faf2b4a2d6a95fd2bf168956a6ad49699a6de2a62ad4c79926ee2a62a50cb2915962a2c5218b0f16822d5ca4294a1075a56a267acdb71a2657021dccb89160e2d3c57583b919ea3a6a03cc0fd0796196403c56979b16044c1d395edabda2642b4ac7b7160d29265178ab714ee2c1458f8b4d14920eb422c95a8ad2723dc47a569184520122b47cb5526de3e2ab46cb4b2bb63e2ab45cb39166e2cd459e94872d113e0e7c18b06ad131ba46ee568788ca2cdab42cb6d0f562c42b41cb732d031eac58b567f96c21eac582567d85ce0bac25b567b8bb24c42b3cc39b165d38ce3438e330d1d59de12682ecaceb24f41f34fc59f8a27fa72ec6a51cb940c68188b92ace709443bc56718b5e159a66bccd710ad59be5de966d96b63a6c589566b97762d6474d8b10acd32ea40f88af4accf0e945ac566590ae1a24638c2eb03460202178c48709120bc40db8c70acc72c9c3a88b28acc31eec5884d2b9a5627e2b2fc5b30b5e135c050565da7d61a22b2dd3eb24f21a1ab2cd2771c964cbab2bc24d0ef1113e3e282e5089d59560e881db02b5594e9ec88451092390c3e6840916b5594608b9602a7af0f049eb564f887650ba7d7d3891f5d593619e84b0ac972e145ca8d751661502e74d8bbe833f07340cf940aac6b2d5c5a084092c69361e5be95111b0d592687c840f2575591e2a98686ac8b1024b21c93b20d159061da8a64ac7f007400f89b2ac7758ec5b4563da7922f1ab1dcbb116f653645c5563996c22d8c58e85e52bdd58de5a08b39166a4e146b8563586a60f9ab19d3c9279d58c6103874aac5f0f3425c44dd803a1372b16d3dd108d53562b194d4aa7f01eca9f562b969e333459c5629823a011ab13cb53199a2cf2b12c1b903e9588e30a86112c431a548c8561f8d461822b0ec88510a1586e6c885e12c3316a43e15617856a4982b0ac30f045a09d2b09cbff1671584632b8610ac1f1b0c428433193da0cc43e287c90b5e1feab06c45908060d34ab1560b8cba0f1c07c8205188d4a969528850ac13092c04056078f322eaa99cc2672671268603789a10d6558164fa8296ac070e7c6c2560187562bdaaffc2bd045d57f65e58b5f292a2d22afdc1a703520df2afcc6b70baa1d12afbc799172157d62f580e8abe7195c92455f184aa08ac933502f83be40ba188c31107f157be1a688c4abdb24dc1c9515d803e4572af5d2f908de12daaf4c02102052f7e5ef89e8abcf0f041258296abcb07c407455e382be4ee2af0c4030762121aaefcb39069a2c82aeecb3d069a2c92aedcb630dd22d9aaecc0b3015e1c8a890d1211631575e2878f62abab4be4ac855978822565aae9c343078221ec98884b2aba31aa43e98844ab9f10c4a1744118faa104442355cda2b222aa997c025265d572e43d8892ab932cf47048b24ab8f08fc15982ecab8b0f3410484baab87158c3e1529381de4a4aae0cb41199a2d5aadfd3eb120156f62ad923cab77156cadcc1af010156de4f186a513b94606a9d91810035499e933855b0f9156d62b1952f2a6a5472ad9d1d70101499e9338080a503176494055b188620cfc15a95af84960bb2ad3c9772b4d56b691e8ed70ab64be2ad5c9ff19fa0be623082f8ab53249c67e4dab80de303c4bd8bf10b8e36aaad3cbf10b8e07a438f55a592623a6aad1d2dd120156863da8afeab3f2a6459e559d815e02c424650d78036435aacdc5d70b154d96ac888b926c956668bf8856ab2f445c7e4559592ea171aac9d2392b230fe41fb81792b15563e3ea841b108d563637686ef17e2303c355841d1091562e15a8080a503156c35b858a92c327cc45089e9196610744b0884887d330644804325864a0fa273ec4211cf9187e171928085f3485417c45158d5e476442444c98b3a187c2648514ab1321ecac3c2091a6d56160e69583833e082aac0c5db0c861d12abfc51b009555f62ec8080aaf70eec1de8adeaaf3156c9c34c45988a35eaabbc0f70c3155d6ab982eb049245fc2ad92c0aae70944ab8cc1910ad55be5ff8b44aadb) (ReplayFast.packedGroup 6 0x197c5b48af10a1e46b46184cb1833e11d467a8cb11f860f4c69b969516c53f0e69f969a99631d4452485e519620f2c1e98e7912aa24c469b8f118f3a53fa69bc8750bb634dc3a281511aab15242a384d1281132c61cb8d3f1962525a69fc8750bb61d343a281ab041602948a9882099eb067c23a8a490e2e33d43ce8d5499eb196c32f9497072e32c623283530bca1d449294a4990ea2df45bd8a491d2a0f3c69f4a49905a2dd459b8cf5169a10241cb887528aa0d4c5248fc30bb61d143488cb094932dec59b83cb07a62922658cae9186232c44984cf58cb63f0a23ac19f10ea20fc32d84751f8a2d0223accf508e9355e1a1829f054208a496c8f11097533d60cf8875107e197c32d80590e8233d45878bb10f6e2daa67ac19f10ea20fc32f865b00b21d0438b8cf516f6355c5788b69161a1794232850f2d4933d60cf8875107e197c32d80591a7e1d061a1829f054208a413a8317062a207c3a084b88c8b11647ee4475833e21d441f865f0cb61c5c7e1864517622d546ab8af116d2115c1d185e502260d4c28784748c8b19bc0cf8875107e196c322865f1f864e945ab8af3171a2dac204845707460d4c2f28c3109c624c44998cf518ee32cc49d8955129e1abc302963522160f943aa80dd05e14e9643a883f0cbe191432d87512c7231c434486910e6e4e941a996d307465b52b69c3532da65b565a78b4b0bca5b92b69cccd1c9a280c3ec88a1103e0c747b753a595ca285c52f8a9f274a2baab1cc75110ea20fc32f86450cb639e4b1c8b1b15c22c84b47c5e528d558e6b1c968b87320e745725639a7ba1d44a4b80e506d6248c3ce96389f873f0c5be5689977257245e052d19406228470251d78d1e392c2c192d123ae1b7a926d24d1659581e5d29607174d067e0cf96889563290c5c693790bca3974313905715615a264169488ac4f2ee4ae4c7991795067e416819eab534decaa9d6ad10b9067e0cf95a9257d547e5aa879f160153f64748cfc833f20b40cf4d9599fa24cc6ca4fdd875e0394228cff119f9067e0cf8fdd167a2ebc5d38ba50ea211445a9840916f22e242f2868902be0d4c9d58eb2a8d70d4c4aa893113294e962f28751199a39347c589ff0fc21f8c37d898311d222ec300835906b636a27eec82d1fb931c630d837d06fe4e9463853f185d602027eec4511fba42f65a4937b1f162d7a7eec451217a3f74a2e50bd88a2067c344815f2dbe5ba4804c409199a3f647594fdd8d4a37f66578b4c88a3067c0a48451072e0f3c1e896c31fba2ebc5d28b3d164a2c2c96a8a6508ca37f27eec82d27e25b4c35296d488a3067c0a4887708f620fc4168451175e28ec5418ac3174a2de459e8ba7164a2e24aee840f0ea217947d688e9118a23644c589ff12fe248cae486af0d5a1e74aa9866115de51ac072811120520dbc585823104762ab41a182a1181e043402688ed03ee04d2228c19f105a21dc0a484512d862e34695c3431d062062228c877107e067c0a486890d0e39e4228945d1a561984763962714a62a6c56d8b8517724dec5988afb14ba1d441ce8c429a57547ca7e445182be21dc41f8d2b201219841a18ec71a7612ec25c81a303ae114404c82eb053134aea7e8fdd217a5a2c2328d2b1c1142f65909689164d3f7659b8b75163e3f7437490bcac4f1a949f883431e0612e2a8fc6a527e22dfc1a1855b0ac217744104fdda7e20d0c40c8e010971052643b83c5105a20fc34486872a3e0524988855b0afe3f72a8fc6650c360df4988855b0bae3f762a9881710420c343fe461b81a60684081414986fa05249c781d70969067e0cf88770d2219bca8f861b175e2a0c5618ba516f22cf45a98fdd2c4e1d4420484591c9a16844ff89f90fc631941a983e711d2070c2f288c0aa3f20b4b71461b905a186a87ec79d16e531064138c4106f93f0e5bd879d16c1186e0cf88770d22186cb6f90fd2a3d186e0cf88770c365b7c7e183cb07a6413a7e1c19f10ee392c6c18fc3209e5a3c02a85490a8a174440a852d0542009412b4fc39c964b441be837b035e1b7c2c185871c661a3c9c780a50146073405d815b0f921ff440d82910689186eb7696de87733f0c1a683b90c353f0e7e18b20addb1a44b765689ad122c72a8fd6db166d2b765af941115b9525e3ce8ae68c372e549bd8b5f234a2bea1dcd49313fe23a42f2861b169d067e348819f2a3e20b41dc4fc5ad662cfa1dcd6eb2dc63f141dc8baf16162d4ca4b96268773413c1e583b8addb5b6cb47866121f9547e41f882d2a3e3f14b75cb3928af5b7459e4fc5adc6515c5d78ba51f8a2de2a2bd6db2d1e3d2487ed0fd172a4dec57d945716bd43f623296e91f1633343748a0315d622841d190fcadd332ec5a756e78ea25b9627196c0ad1f5a34b7154fd97721d44a7e568dad1a1e74b47551faa3e5b8e5a093792dc33e2c5ab551faa3e2ebc5d28b79167a3f165c496270ea217947e2551faa3e19841dc96df96725b766578b3287735b6c1dc8a5315362b6c5dc8b17172a4dec5af875114ba0d4c1d08c428773119467183b8adb72dd47e08b4caa3f547cb45d68b167d547e69f968e833f1a440cf8397078a0f3c1e8882d2da9067e0cf83432db1067e416819f0d22547cb6190092d09547e0cf96cf0dbe160c2c3868f102e208418687fd014a4e3c0c180212a3d067e0cf8343079e)) (q (ReplayFast.packedGroup 6 0x26845a08d3b967a3bb45a249a1a9fe32ec5d340b78a1202da0a4c19f0306102c1e281492d9e1b7c44fc5890ee51036a4e8af3113e3822205c183033e19bc73c8d3b0e2e3f5c6ca8b4914a62b6c5c28b9516622bec1ce811314ba3f3c61189310816103463b8d75287615e44d04d95a1ce3654a54cb8d235b46b459c4d95a1ce21e4a548b41168a1e8c59a865b107e0f3c6ca54a9a9523f5cae48e79081e569420784651846404c57955c996fa2e04b43889cab4b572457b50e79fae39e499395a516ea2ce45908aeb08ca103c072839d06d6248c6018c6521ce4e34945815f0cb65152993cfd71f8a54bc3b9865b0bb645cca509326ab4b56945a155c988ca308aad2cb7f1cf22cac2078fd708ca560e57a8c2381ca0e746114d3b9a76560c59e94ad1671560e69d9583235a2e32ac1cd3b2b0652b45d355839a7653fea569013175552b637494491b4543fe33090fe9a77060c0cf8d3b18fb39e43b9877504623f14a2d94a1209e2b8c59b9487270a2c641ce8c7ca94321dc94583430a7a2082a2dc661250934ee5a1819f1a76060a877ce9b0d0d34ee827887706860f3cb6c86871a760ee674487728307067c1dc818316922f045af90ef28b65ab4726545b9782454c5b98cd32d0143be0c190ef281357f45e050ef8772060c0cf9153178e3f167e28c70950b197c2994183833e0ee40c18a8521de2d045a28cd31b2943be0cf83b903062a148778b5716b6334c3d28b00a1df067c1dc8183150a43bc669846528122ef45878353235e25347319644a8130d4c2328e4d0fb21f6cb2289312cd92a1643a915325a24f7466993bd19a611945428b57169a2d3c5728b4b2d4e2c02542ccd3150a59ac8b6c4590812253c243885f063a45b29eec65f079620fa0c1c183033e39e49ee8a2315562d04535938516662c6422f945aa7bb4f7482a8bfea7bb4f74a04949517214f769ee8a4315162b2c5949485073233f4a4bc9271ca627f2a04d409292a2cb2a04d4090bca39e422c949514962a4c569945b873233f449988e926164842a04d013170143be9e58e4c9fbb1d2cac1868a83070ee40c1819e98e31dcc3ba93c721dd060e8a98875030639e45ba8b3914662aec53d8b4f16424f7422b8fdd073233f457589330cbe439c299c3d3107d060e73c940928aa3bec9ac818318e22ccc5a68ae516962c6c9ee8113073a14ca0c1c8750cbe20fc1e9805b02aa08140ff81830ee6008c9e38d590d0d515674d868e99eb116467a54099f8a5a7c3b9877509fe282460553a5ad160e8c5704c719cf231c459b8b1922c62b8a638d3dd18e22bd465889311a0235ac5954c71945e2adc53b8b1f28aa2ba40898c70a2a721d432d85db0e8a4fac85ec77505ce20821dcd0bd2dc6454c1dc819f28324b463b98775278e094412492c0a3af03bc1be51ada0262e428a9c3b9033e4026b75904f28323f163b98775278e093412192c09d374f1c3b94e7184921dd2706d3c71b2f513405d87c887735bac0cf83b90c8a365c1e58cd31c1a057c7388b5316161024759945b1d3539c6b7486a5201138368eb86889b2f19147388d9717122d4c204846506a632c449995631751365e35296e925a23332322cd97166d0ee6b75904f1f8a220c7a48d971ce239e432286a529260ee44ff8a031046260c4508c0d1c193f160cf904f08ea19841e980551e925064b2c952f0eea14b41268547101e20543e2816d158911d66cb8e7108ea577432244758d4a0ee4411877309b211d2322d3dd14762a0c5618b530c8a2c92738caef15ca3f045754d97adb62de26cac7a515fd11d67389492842306cc0e88210833f20b423a8bb91782067c6ca90fd10f22ee474a95c89b2b11d45e0819f2bfa2ee45e090fd1a6f21d432d883f1a6e34fa23ac82d08e931c61a983991b292b663cf8b1288eb11d40cf8c7115b22ec459f8d9716d21e8c5da4d97976a21e432d883f078a0f3cb584ad99f8a067c23a8c711b2e2b627ebc8790cbe3f5a6cbc8791b2d3f1623a8dfb033e31c443c84751b2f196c41f83c5079e52b2638cc71176211d4b55940710bd31c623a8e5908ea31c456c8c7108ea37ea638c475033e31c46cb8bbd16ae1f3471a8a031142196c8d78b0f07a601547e2883e9b2f31c40cf865b08ea365cb4e80551f8b3f0c6aac73b1aa93f0e3438689089a4d6432d80551dd61d0c2a44d9798e2067c32d8475107e0f4c1e587992d8d31c623a8c71177a2d5c5c68af30f9a102442389ff126632c267ac409069a3f72658c3530746365a638c4752bee1d446388751196211d467a83c92b4931c60cf865b196211d441f8cf518e21a24347873b1d1f11342a084d50b5614b267ac5e51cf223a44ff962d0f9a2d6c57b9163165932c623a9134949314242dc854088eb067c43a8475072e29246588e95078a0f3c1e8882d1cf2350459f8b8b164e2bc45b48113081e14ca658c82d033e11d45248cb1167e4e1467a865f07a634dc57f87b7166933d659c8b4115c633d459a865b1a7d33d6271850f0f56362c57f898b079231dc6678b189963067c23a8a49072e32c45d88b57171a115c1a985e519ea30c457983cb07a6528267ac409126224cc4aa95631d1d32c60cf847514920e5c6588b551716115c1a985e519ea3f0c1e98d372d993f0e1cb8b8b0bca33d45788113186224d447b862b0a1e34fc5b44cf58cb6) (ReplayFast.packedGroup 6 0x189a0a2c6e106ba1d440a28d4913422cfc5a1885d0fb631f45a249a1828a392437095a9028a39244d04f0da95a5b32724c35d15bb19148274ab5978e103ca69464590ee0f3c1a18ec10e26077c7864145add61b840a28ab488eb02ec3e24145828a1b842328ce32d9905163a884752b4a05149ba447586ba191482784752d4e4024b46447586ba392423a8adc9a771c3c3708d3b15162e9c5be8a43171a2d042f2834d1f723eb447488f5135a27fc63f96b11a92513c8848bc09f732d0437096e09a771c3c37093ed1f7234ecad4c943172134ee7dc8d3b2c6e3ee43708d492b5259acb66c943175558deae48fb99e961b846568b39270a2cdca438d9d15c6516cb1b8fb9131559ae2f2966aaac7006c00f9562ad4f198402a85a70e2607740e98eeaad3b1e645aa55698036007c00e89c6aac700744f153ed8e1e3f263708f2295bb2b745d74ed58f3e2c4255acf8b169d246e2f785111bbd1c3e0a48bbf156a1c3c48d8ed51792404c5a34ed58ea22edc5e28b47225a2f34207834d1daa249c23295629dab1d445db8bc510f62d1c8968bcd081e0d345c98b8306ba3b547e48af92b0e3f1276ac97f130631944ff8ed492371c3c55a89f702922d1c1a68b93170617945df8bcd118a20a447489f91246246c76a8bc49fc70cf41268ac89f930394667909f06dd3b565a3840f069a2a5c56b8a4f06ba19bc42393ed1cfa41fcab186ad1f92421c23482db05a2238c7f1470f956a1c3c0a48b5d168e2efcab48ed4accb19740ff87488e1f0524b328bcd0e1e2d72997c4f901011c3e0a48bbf178a1d643ab8751168e1c3c76ad4951791164e2d0859310191c3e0a48bb7168e2e4c5c185e5177e2a5c56b8a4f20fe58344c189270e1e3b5407386af0c053b56201834d2d3a1ab47268c1f1f161f8c37d8ed48e1f05245a38ab52c1a249c5c18ad7149e2a5c67a8af92a5e0d341ae82c90e1e4cbc58a852d1f8a237632e85db11b95a7645588af111223f406f836b06de0eb411e566582922d740a48b83168e0d345c985e511d258345e24ab582922e0c5a38bbf17260d7433796a70ea22edc5e2969d08f616ec3ba969f209e1dcc27c824d18324e1a2ddcbad152e2b5c5278bcd0d4a103c3ac87570ea2179442489ff13f228044c18c9918ca26c411096b1183e2224447888b11d6255c47296650ae62ad4274862b0b7606fc843938cad4f05245c18b472d4e5a72b58c0e70d4e180ab53cbbf2d4b5a949b98942ad4b2eb45c985e52cd62f347a58bc8ad3f38345db569d829238ae7158b46a457179c9154413a226104a974c02125d1308e1a58c22ad371c5c04552cd887a4b329a3c3c7268d4c4e2f39312819f0d440674d5b9f22356ab4ac86f269f4d3c3678850a6cf0e3c08b811526cd44267dd9108a45700b491542a58b420a926d5cfbb1b552f3e1ce8bcea4473eec91152a398d64a8a6abc87b1aad46060c09180a43302c490c4ab580862ad2974d2e9030d087e1d2821e9aab1ce46aa54ef88de53ba9d4c1d5275128f600f8a3c9d2b21dc74a52138d4e484a1d9c35d076553c623794f0aa1301fca8454e380fe538aa53c60f294d39a63498e68819f17ac0674fe59ab63f92af3c33d2bcd50861a694209a17176c6854321876a0c829d2c47b27495a0635f8610a75f0d749d746318b6218c2941c0a7250548fe307923ea45b0734916520589a64812b36c117206559ae1a686a5232e3822564c3cd159159962f28c0d0e361c8c37581f2acbb02bc058848eacb31bac0f4c1e90e3959163d08b44ac7306dc0b4563588c21f8c4324e6590ba1e1c8fb4e2b96ba4dcc7c5448b865a122a146c0c1219905260a48ac1105a0a32560c86b158138363b98e0d0ee90a360a48d49051a58d47328b41167a2ce459987db1c55497e9bb8f8a9d1f55d43ba433186621dcc3ba84f9049a3064b32433187a6198402a8f491a923a3c3618c19109e0cc4ae3961b24be152422687c8ac6b2eac5a28b911f822d6a747c6610d0e36447474a318a1228c2b07c24f26fd57765928ae10226366aa06d38917222bdc9bb8dc2a58709443ba50ef8b56151a773cb4327962ffa732c465272d0a360a4886921de3b9c0a2c86910a6214460c82e518161ae4aee882d05d23aec29688190fd60baca06828d1e921984139883f0a8a05140a587c9045e1a0c06b8044851b21a4428885318320b94605940d2d6a39e435c95dd105a0ba475d852d05d610043628f4b020e4b0c23287c90d06413c4108c0b2c1e0e5c41d8545051a08bc02280d702123994ab1560f907e14fc15050ef829221a456090eeab4b21a477350ef82923d2cb5a886921de57f4aee8ee7105a2ea49ba8661107e0e5c73c95a514462aac5a08b3714d62ce459986e908be310aafec86910a157763618c1910a60ba4ac155a59e92413a877c82d21dd560e4108ebb0bb943be0a496b51cf23d2c96184651e965ad487754ff867e52a67318818a5872cf459c938516664b0c571510f8f322bc2877cb7f16562d642019583171d3b9eb078a0e88173b9c5ba4149905a0522019cccd0066443a0cfc19f0f561e8c589419f96de1e9458141839ce2093c150829d066e09d20a4c19f0306102c1e2814910f23f5c41f865b29524c4435b90eea9530dec1be82510c365972873d67f16f936663d28b1682930524a548149134136562f88d989343))) (q (q (ReplayFast.packedGroup 6 0x2784aa3d239010205e4a9249e18ee616044f054d188be4e5aa5cc6e92975525e41984cf0662284ca4b952f0ee654d43ba824904a252e4ac9923901020fd423b8f37013a03cc8c054b98ab62786279858924b2278465789dca92f0cc441984cf0aa2564ca16c455272d15462ad944d296e528c9f785510d1e0604a5c4ee1a47248ec1be825101f20202509d5470ee90cc67708b21169e0cc4509945d172a35b420c949713fd284e77083311066133cad28b8f14264fcc4278c19056a4ff49fb92138d060fea509c85729aa284c97a4ee19dc22e9c6578b569dc30cc441984cf285a484cab887d90fb62eac5d4952f0eea54d43e187c522ba0b8c0bf92d126be3b8479b81dd29a155c641984cf066250b49098dfd195e2d7c58d8aaf144e1f642f286e90fc641545ac952f0ee654d43e187c51c82026c26c898b036a4b441108627017a25fc3c38aa5069e2312909c7d92b4a4f2c909950d9d361f0aa16c90d1b462d4a909c7750ee613e4a8692f52ae13ee69bd8e0a9e3b35842f04e7582f20ffa6fdc34b07323ee4a56488d845209d2426ccb310990cc6446924d111a0cc45d88b5526de5aac7054331911a0cc4a168b5683db1a9c0f6871c866322341988c5dabee2e32509c55b2b7a49644f24331ab4e223473a8dfb18ba2ae43d78ba70dd22dac5dd833114262bca62ec7991bf5284e0898a1318ba40ca6fdc88d177a2b6444695a717564ddc9098bbd2af2253c4d78bc31bf622349bb8bbd2c6a2a4c5258bab1cea14bc96b88650fc20cc457b81f11e3a3e3420a8daa86635a9c198557995a6292c2f289331932189c2899578ab4f223489a55798a220d2c22f839926cd534e5e192bb8f322eea73ac88d1cea49369268b289ceb223473a9688a34b158ca8e4e75ac0e220c89a8e7517624dbca694e758d4a4aec5c6937916ae2ef48d28e7515e62dac7a48ab8a5775164afb488d9066133c446886927e5310e6538b4e911b2234505cb21164a32bc58d488d911a2ee45e087511885223695d888d14662aec53d945d171a2e245a78b8b1ada1d444ff89831266282c1a5845f073252b4795838f10be33ac0658fa8911b4aec2f2888d16aa2e949b7936d198e35b457889ff1402260c64c89b1044258ec313871b09b21984524488d8bca1ffcabc8ba716ae52746b689ff13f2260c8ad8c1d0442307c67184e308c22232abcc5e50ea2516451d8a83158652b45a954fd90ba53ce3ec8f56a95b0d2c22f839929f951666d186e90bca1e0c8a4488d8dd21a942f28d6d13fe28044c18c9913623e741108cd522663eec44695a698872e545e08b8516be294c54d8adb26f6117c1cc834b18854fb604d915d264f32bc9954ee1814605fc344868f0b063b8472586df07fa06bc8c092d10ace009416052d18ac60af404e52bb96ea37f66fe8b78a2e3196c41f49a1822e51620a4c14913422d0458c92bb0dc245c295dc14925761c048d692d116854aee0a4870116822cfc95f96b3235b21d432d85db107e01c492251a3a85a2d52267c4cf168e4dcc54c4e4198ee3902814c24f1ce23eb6150829d061209d256ec0bb0ee9133e2678add1f593f1665d8ba89e1b423c6d14add82921b84a228add1f8a46b40a48fc50dc23c327e2c14913422ce459e902910ee0f1441f8da316861f649688fc50a7a1dca814cb3f0c8a5aea7e2c877102d2b760a486e116322b744a18b2c9f5b3f240a44e4981de3b444d34e2b8dc255626ebc98b158331dc65989551bae310255ace1f1bed28165a78a05160d268665681488e1f0d4c8d145bb8dc23e2a267c70f028a2efc5a384cf0e061c0486893ed178a153c8098bc88a9f21ec19d87eb1031133e0a28b47177e2e4c5c1870f0cde153c5e284cf08f62a442dd8f4b006e52dc9f795788a9f05145a38b83177e5a94267ce2b028b1c3c370835d028a1c0c38084cf0a9e2d0495d8751167e2d0c4d0932722e126861ae91710a6252b22a7c7010e061b845608d4913422f042078b8d16fa1b842a749a19a9220941ae87511342392455a8fad081e3f5c4a194f2956b0d747eb90291f8a2ad2814c05906ba2ee45c58b6915e2103ca6c898b1a0240a463e8b0c9c9321e432d8e49134a45b61e7883e95832b048b654d392862ed28b6c6e12dc21b841ae875122da52b6a568fc5282952b6a038860a2db1b8438087032922196c1ae8875107e45b4985c65b10ea20fc2ed853110421dd400e82e7051e094a8b6c3970ea220945dc8b5522da24cc7dcd30b237d133e38781450dc2133c5a096e11f7235245e04fb996fa2e345a0840f0a9f3f5c3fb8af2899f1c3c0a287010e061b847dc8b39270a4aec2678b3716720d742a78b350a1e39e498a454f9c9245c2267cb370cde2b0459982ef1556288c5358b49295a2cd428794d9262a41fc4c5834f06a231dc93d886108c6225c5f889731116153c26d84cea95b14c48b8c9431689406e73c88e887ab0f5441f50098cb645c27dcccad0e1d3eb6b568a5d10cd39267eb8d578cb6176c9458d3b80ae4912687d28b15992686ab195c913422dec9938b7e934326847eb875d00b2439c63ec3cf1aae4a2a4d0c33b1d7a1fac5bf453190ea176c687440d867220620a2c70f0dc234ec0a28b41081a3524b70440d828a2e345be8ba71682208c370835d289e2f04b61840d20363824b5389ff16d6260c64c82210a62) (ReplayFast.packedGroup 6 0x6b408346459e8230621fac79f13650e5690993fc806f0e545c78395006e27945c683f5171620cc2678645159927961ca83f5091731745c543f5872a00dc41984cf1a92122c79d8429078a09241288d2b10ee53c41fa95252a8e06044f28ee589e61dca1fac251049254bc3b9932b07ea4fbc04e4d2b872a00dc41984cf09163b3c695448b872a00dc41984cf09163b945c74f39a04e2122781d12918193b96a978773294254d43ba8c712656282475b847102fe5412245c48b171d34ae9528b069563464c25a43959dca0e545d449dda8b62d9a1cac395174a20cc26780371a562ac44ee8f3d1a813b9669580371066133c2148ab110ee53c479d83951dca3c0c79c861e9dcb10a479d8ee50c3e3c0e78183f69e7b0f14214837d1e76516c30d83fd0c8a187a695cf3d17763cf401b8ab11e960e5441984cf07be2dfc5d48f691a561a943748ddd22aa516c9cb93ac9e7b0e5401b8ab11e961ffc9bf8f3c8c8b3d2c43b8343079e1914b6c952f12021a2403f807b085605fca9a88210976025c2ee8ac5041934ae43b8d2b21f93cf65458acb16fa2e9c5948bb1178252742f2834b0ec624c44c589ad1b36415c6d18f2b19c60e1479e537f872a00dc41984cf28b20a4c9bf545995620e5401b8833099e51645d296b713bb3d2c43b8343079e1914b6c8c3324ee277448082bd047e5422a2ccab1072a00dc7a58833099e0f7c7b48ee521fa1ba43528ddd0ea217948aa945b275a0d2c6ce88c511d22a7c52f897f13f24a8a9d6caa714ce57748c4c98b193231dc65992a2a2ab516458e50fd8d4a28fc5438ac7164e2c341a586e9073641fc6ce8da31d622bc43f188bb28b658ec9d68991126e4622772cf4b10ee0d0c1e786452db2240403f842b2b22206422a87d91dc93da65988bb914a64dec7b4945b21f92ac65588037078a20cc267842906fa03641ca96bf22aa534e89a960717622ef45e0949d0f9a36b46898e6ca2ab0e5401b8ab1226a581c1e28833099e10a41be80d906ba11ec1ef91550d4a36b44bf8c77130632244d689ff29a61e6442287d326ee27fc3528849108a40cca2f88031cee4b92a69d6ab1b45455601b8ab12d7e0e54b134f6995b62f3c57d4eed9b06581a558c395006e3524b0391351ed21a942f28eed16522ec45de834b0f9a1d8c736898b135a27fc4c18ab09ddb3bb45da945916593da61ca9688979f0d2c2f28dc31316264468088df179d0e5601b8833099e35247b48f3b08520f141248251072a21dca7891552a4a551c0c08d610ee6205c27980a10ff9455641f8251049254bc3b983f522aa205c3ec8da313ba4fbc8ae4f69806e0e546a48833099e534c5bf8ba917762f1ca8e945b0bca39044c586e91ed154762f28e4113161ba46b88b6ca9a754bc3b995350eea52846388a091d6e13bc97c92612a3a4574a6989dcaa3b1dd45048e830f89534e23895aca94321dc1a194a11ff22082a16c7d912494e5e6ce8af4872b0e545d48d83a796368a245c55125f250b4ac84395806e4e5c22a8833099e0cc62a895d4806f00dc5c78037169e2e341988833099e360ca2e8b9529a62e2c566845f171a2e2c3a88b75171229ec55d8a3304ee122c7368ca713fe1bbc376893310be1f8c45d88d31b52117c41385eb25c60e548df83a3023136a64c188e90c020d5c1aa8da889171e643e987d508be217c6758f2b194e1f8cac68bf1012a280c6078921114207bc20e848aa9a700dc41984cf0662360c6698b07254a54bc3b98fb92a6a4b0c3ba932b02fe0fd44f293ef2a3a0ddcabc43f589e60fd4ac952a5971a1e945c84d83ad6a284c9528a132d6a360a01bc037299f52e45d4549fa9a62eca9f6c357111d2786b5c8ba6806f20cc2678331006e27847dcc2bd2a6a1f143f4801d02fe0ff4ade92389bfb0d1440d49e1866200dcb5a89e11066133ca9a8dfd27da0604ad29543014a5474abc80f31f7220e4ab8961707f20d14b6b939e9f7354d4ad280a503025474abc80f301b248ec1bd807f0ab610049af92590fb21a447dc8b7d26ff527c5bd4c8b8bca322a6fec833099e0cc401b95352d6a0f24ad893ed03025694052951d27de55e49bf923b01b206b4200855b26be533c3ec86911bfa3ee66d6898313fe3ee2ad2d52f00354fbe0c080a52a3a55e41bc92611e6e4fbaabcc18101ae3d548c0551d81de046c06b53ed9066133c01b953527da54742f28dfcaa3b158c19880372d6a20cc2679579014a230ca8e86910dc23cdc200923926ba16243ec8a0d0a12189c4c58cb31f7321247dc8b5eaaf354bc00f53ed813e028404e93ecaae3060491c83750ab6035c7aa868eaa87187c12a82eb24c1499e21a95712c2e22e404f95a4806f278441984cf006e550441984cf0662278401b8241048a57c26c1c2bd004210d4920938107fa05e4a4c93f72be100de41984cf06624a94933803706f60e041e5861b07fa0fe415a82bb08ee360c052809d0ff603cc9af4037a472156c6c194af03021a3c01b94b6a4cf20cc267926704aa187c17593f707ed499e41984cf0792092c6c194af24ce4fbc01b8713296e3cdc2ad9238a7df0604480953b0d1e0fbc2ad95b29b07158ca519543289a4fbc6c152a5886a4a94abc95a790720deaad2c09d08ed55e6abc825527ee22e2abcc24b2ae3306468e5497849257fa4f0c833099e0cc4a4b8e712586)) (q (ReplayFast.packedGroup 6 0x52ea807c03722d248e42ec900ea2d30fe41fb81790302187ca4c4da7ad962ec2396c72b07e202fc01b92ef02921cb43f5937526fa369c5bf4a8d88aa1cde37088608e5b1cdc39583f100b602fc01b887522d21ccc2ec87270e5a029c1ea91c7151a008caa84a8d951a055477d8105035a0c428b4c0bf201f00dc43a88168e6f1cac1f8805b017e00dc43a92a50e6d369e6a0900e8e6f00dc6d385d901464bbc43a953b025245a435d873d0e6e04140aa83d4a2d31a240bc8081066a20626d3c875103e0cd49f589c68e570fc40a480370e56369a807cb8b16aa28fc5438ac7164e1794a5649c7938e197c3a2472b8e021c0c3954da787e2052405f803710ea369c8b48477014a05fc80787fd234a3ee4281939f013a4a049f592392c2d403e40b85d92472403c1fe5169806e02fc43a83f125de466440c840d1d7653c26d3c3f1029202fc01b92ef10ea369c1ea916908ee02940bf86890d1e4fac39b881710421ff43e082e907f9483686b963f23571edcab44da787e2016c05f803725de052443a865f22d2115423b80a502fe07fc0ed868902aa1adc35d93eb020a369cb0b82e9295145a68b49199a3560d128b4c819081a3aec395d0d72c7e1e7c055440d814a51643fe43f1817e00dc43a8a8500b20fc437087010e063a8419c840d079220fc14f872d062e207a206c0bf006e21d454283f10dc21c043818ea100b21cac977887508193a86653809a87e300dc05f8875150a016497783f101460ce475083c9053e0a849ad8267049654ec04f93eb2a793a8605f83f1014600dc43a872b017e0fc401b8875150a0164977840d86723a842064fdda46a1a22750c0a3014e0c4c55e83ff07ee0a6c0bc952087e300dc05f8875150a4bbc0a483f1079220fc7ee84772a763a84125824127d654f49064fdd82fe1a249f587371a0b0cfc41043f1806e02fc43a8a8525de0fc413e85d31fb90fc605f8037014a0fc43fe887529424fac19f881887e300dc05f83f108aa21d4a7f965a87e305fc43a8a8525de07eea9d812503c207ec8b44149806e02fc43a81490e021c0c1f8954129e24664a84954302f2186ca7180810bb234146b1554387f20ffc91c83071ac54666381887507aa1cb48cc9047266955061f8803702921c0c38080bf10ea4f7463889d12332542682392a5861620628ccd2ef233205e43ba9521255946668b486bb1beb3a6c34643f1817e00dc97781490e061c0443a8a8500b234ac13e83f10e57411c20643f1817e00dc977814910ea2a1402c8d2b0e061c0413e83391ac61cac0bc8875081a0c4c1ff4149817e00dc43a814907e2029c2e98477233237d44e393eb1d7646ae17082e907ed46662e98875150a3f764e393eb067e3aea4e3c74b2b0a1a221f8c037017e05241f892ef138e37d47ee94f123321adc35d93eb1b4e46aa8ccc87518664664952824904a2542215bcc33056e0ab4a84d53d013d466691c84330bb24662a78d569299702aca2ac7ab21ad3f766fa92ef10ea09f41ea945502f21dd43b9952114124f1c1fb86870e6e4f526fac05b25de21d432f93dd28aa05e49ac8efb0eea05543b9952114124f1c1fb8687208e11dc185873d103d271e01b8875150a0164695827d0672358c39586bb02f21a22395c339010210341268abd053509f604d8c792656558c13e89b687e321d43b993c72b6a356427f85d90e8a197c7ee414982fe515205fc037106602fc0a2c145029102fe01b80bf0e021c0ca658879138e1cac35b93eb066628f4055949f07e10cce19995ea938f00dc05f87010e06532c43c852b0dc2271c51e913508de53c424585e51fae443c6e1898b18ee34046fa8ccf069603943fb839d09b225541b684010ece2ecc15d8a0d1dae49844d949c7938e3a6ca5154cb9c5602fa935c059054102fe05f89c797760fc65e187a316d902fe4e3803724d602fc35b92f907e211c42378a3d092f11547318ec287e34facb0b8ed72a8502fe01b926b226a271c43c8c3324ee52bca65845508e211bc51e85610d16312c1f885a90e96082424b861b221e0df424580bf2d91532e61992772b5a52ba94ec34b2539443e579910f15ed49ae01b89c70aa249aca4fc55127d60ad49fb93fd0d0654124e3c0372a12271ca4f94cb0d6e4fac15a93f72a2b48d434187c8a99730cca3889012a86007489b82eb2a81271e01b93f32a12271ca6551ab84a254524e3c9c7272a11da4e3c551006e54ecac895932b4a271ca6081792a421dd24e3d1ab138d56962b192772af34ff49f55571a9864b5c22f969caa8752bc2b192770d6e141c3e18a0d2cbe14aa8d1d1a316ad547601a8488aa1300dc0bf86890d6e4fac91a93f7299552860bf956aa93b05fc3445459a34a05fca9d94c10139469605180a523494fce43593f29823291c5478acf1821512651f8a87158e3042746cbb31d1a2eea9f7c05515920a7c4fa822925b20fda9d6cb3106962cc494d8afaa72f09d414f537f97821e745dc52a5a932484e0bc8310a3273a243bd431186220ff28aac821102e0c341a251298f562c7287ed63d109140a619c829ea04f2d2c3ce8b549ed3039409e45e18a8e15142c285e09e7b59bc5a24e6b871e3f3ca124d85a892352654c942510c934ae1e49028806f20b401b419f833e2ef458787bd16d531763478e6b0d112b361cc83a115f927961cc8d84820f) (q (ReplayFast.packedGroup 6 0x12a472b55b58f3a2cfaa14c0bb285156ce5b587b3176156b692b95a2ab4b34843b955719b2a2552a64c6bf2991558e745911e92371d5c48d5551a1b614043e385852aa1555ea7a87a70f52334c5815551860e206a10fcbbd043e2d02aa5c7a70155550eaa1954b0f422dbaaa5c7a72a872dac3dc8bbcaa83092c14d50258ca64092a9ec33f04960a826dcc5b91b7154ee02c829aaa4f1e745d9552180b6054aa7ac79b29e9545604088572a130bac3ba54ffa9fe1e6c5dd54ff976253d63d38b68a9e702ac3d39568a9e32eeca76c79b1765527ea4e8bc2843f290c5658b57043e2f02a3cc4b528f212e2a4ec7a1177551f63d087b916d53176170881a82fb05f462e543f96da509e3d98bb2a8034c1c41a53f78f722da23d7c7af176d4fce3d68bb8850f0cf4258828705d94f8e74c8b52984b07f4612539b97724e8ca1f538b8f661ed458153358f722db2991c51d0a814c2e1358796a55b07bc24452a5a79a10c417183fca35746ac86b420f841e395a940d1730bc1484e06c90b4841f083c0d381ab0c29483676a8bb285e3086406082f0a4032c3c3d8c7b1176145a65a091538f462cd2807c0f10c2d3f7686d87ca9f870f24ae74f018eea1dcc129807f09fd1ef659a8b450f7a2bfa52dd32314b539d63f987ca9beb3dcc5a24d57971e58f464545078b12141a6aac61f07f934fe41581449a772c9c69bcb8b115a2bc2542c15100ad28f63c9881a94235b1459548b7814e029423b473585620ff2399cb7f17522e3c4c68bc68e5b21b450846d986962c9a1cac6c325ea306415a83948aa32dec5c5936f1ef90cc63ce80aa84fb0f4c5624149829257520fdc8751509052603f86b71201051641680bf806e20cc05f8144820f21e413e40bf806e02fc32d810703f6184ca2d85db078a355c3808e9527c605220fdc037020e21e405f81fb04fb0f148b841fb806e041c43c80bf0cb607ec238846f04fa28f438085cf27c620fa13ec46f08e2115443c865b22e209f438094f5003a006c055889d004d09f6237847127c6481c2e7949f13a107ee01b810710f202fc13e81fb0e021c0c51e8331081b21e432d916d1fae34ea198c5d50e664be4199921301010a5618383f683f7041c01b8879017e196c7a2827d052a1b64a9d95f925f23f741fb817f02f227d4040953928fa52bc0fd8a3c852b00dc05f810710f2196c8b68fd700ae575435b85d528e2491213ec037020e21e405f865b22da3f5c02b833102921c0438192450baa1ccc97c84b707ee0c1c170954a8293196c43c916d2bf21cb2083c037017e196c08388750bb620fc13e8149235a4f743808d3e84fb09f438181d10e99052601b80bf0cb6041c43a883f0bb6103469b8701248a052414a8820881b454c3808703261509f6823933508ed05261ea815120121adc3409234820f041c0a484552aad05260a48036820f1cd408380370aa245a491c8431081a09f242ad4f310bd154608380bf0aa21dd43b9824904a213e4aa347438f4a2c422a8c5512b251cd601b873508aa0524aab47418c360df239ac1070e6a334c13e4735806e334cac9807f081b1adc48083498dc255c44304149aab24e543708477014a1feca4e925727d5041e08384552aae041c9ca8037020e11dc9fb93eb2941041e083827d0692052415d81071e02122c89a910f2ae2308c92643498292028c0538107017e00dc1a487352ae25564370955705760fdc15d840d0d6e5452206d53b24ee027c2068f5b1ead1cd632d8055150a0f4c92287431cad0d269f980368293041c0a4827da79655c442f41fb8b9e1464a939400829300dc05f81fb0292041c3a08a3d0e021584a9d827d247a52ba13ec0370e0256920fdc107017e00dc9f981fb04e655c4aab8741147a1c04a9d827d1dae0af4206822e84fb173c38094af0a32398c45b41fb806e015454283d31aaa0d247e1942704e9052632d886b0d72215421c92f50baa457a083c1070e6a00da083c149017e07ec051812704fa060406b8107062109f605180a71da2027c1338243273507ee05f803702924fcc0fd827d0e0254ec74b8bf997f213bc05041fba7e61c0c0bf81fa8e831c0ca2c4149806e02fc0a48735a7e61cac3ba840d941239d4a9043f188be22720a4c0370cb6015454283d310d605240518e570e6a54ec094938a82930d2413a82431dde480415040bf806e20cc0a28037017e05242068f3b08520f141be87411fae016430d83fd07e2187a3a0cf3b1fae094430d93eb1be910360a480bf081a11c4237803710ea3f5c02c83f10e821c048078ec48e831d04ab14ec58ba61c0440f834109364fac3a54741936e4cacab480ab21f2435c08980e5073a013c1a5825f1af9103605f8037029210343a089c71b4f35046d34c7d85460c6a3a0c33b006e21d43a08d63062631c697c83f6881b02fc01b92ef1d8a052463889c718fa103490687e929d9369e6d38b6898e300dc43a8fd700b20fc463887fd0e02403e2d78ebb06824fac3434ec5817e052401b8741138e4bbc43a8fd718fa54ec0928ec51442483263ec7010e0648324e3c87518fa2a1402c4741806e21d47eb805907e2205c2ec872da5f21cae956877487e321d41e787412515052605f803710ea1cac39681490fd60c4c18c83f72472176435b91a5138d052601b80bf10ea05241f8872d0e564a9480751a58dc2) (ReplayFast.packedGroup 6 0x4fe02a83cd0236056407780fd1c6604fc8e1843f125a07f49b58519003e0cdc13e8ac5062a245213ec11b00aa0f340ac80ef01fa38cc09f91c3125a07f428c801f066e1474b8a80991bda09f45e85715823624b402a83cd02b203bc07e8e33027e470c0fe8519003e0cdc28d851d087e051c4368830a6d701541e6811b02b203bc07e8e33027e470c9b595e78102520e125833d15914dae27585449c670f3407c8e118406311a62fd5e7010114b60a08e330c0505062f385e5170d04fe120843f26d5046e08d8141079a015409f80a5023e07f40c18e110a5a009462f452d82820f3409f81fd188e03e406c8e11023e046c02a8183014a49140ea81db01a214b47d6854504960de428484d5010231a42ea858729060fe46cb885726ea3de489a848b0bca322cb5c9486827f011c08d8141079a015407e80ef01f204fc31b80d10a5a151428d81288c6f00941208e7119820074094851f180d14b606884eb2622020419e8636823705041e680552e22046c6e985210a5a03bc417812882370f3402a93490282046c0ed81fd013a311c28e80f90a8e15142c293112c9a0202b88c26b066e0a7ab0bc5210b96150a87fcbb917961eb45e64a318d261b8c51841418282011a719cdc50d262e8a31bd3970c6b029c0518337053e0264258452d879a015462385470a8a080c2c28143a6224d14040404780aa0f340a1829f2e2e0f341be805502860a7c2528c470c9619740a98e11066e0d0c1bf824108524f5c669852d1ba6046cb8880468a5b14849a087970fb216d471982859ef221720a1c3cd06fe09041be842927ae34d402a8285028643fc623865d0c6a09ac3c88795269a5c54b898479012e12e42e5887d1ece150a0a1c3cd06fe0a14120837d27ae015410481fd09523d240a181590c9620c41e6837f050a0df42548cd31e9210ec214816d0f221f1440c9616828701540a1852d04d61e5404b85cb0a8d14b613a80a7062e20642f086370a5a008c0944635879a015487f8153188e18d44185717879a0df46698343094e3d245e85715879a015402396911de6129414f5713823607f477957118a3a4d32957c3b706a24aba518c9e913ce27c463b8c89136236dc54e871b09b228c2b5ec5a90b6a1d32604c0c303323022a7bc4fb14f1506e1e28f64a5b703fc1e5865925b605727fcd3530ee6029c1868ff9102d4d4e3b98ebb10423fe629e8ff8a69f21ac9a751c1955a1812752c41908be35b467e8ea5140546961d7845f132a39264998cfc97f321bc91246458c8a2f123bbc2590f2d19165e191a50c8a27dc5e34645978e1ddc8d296170f761e845fc843f0c8a39249468b0e9c9310fc3708e49106a279c6018c892382514a724c43f072e0eac7388cd315be39241be4645887e5bb45ee8ecf26a63f2c322941a97f31e843dc8bbb0dc22db45bf8b2b073e0d2c41a89e718063224a29842f17f147065bf86e117f220bcb5e838910c12fe6370882f15222e3ca7b85e50c4e14243cb82591e6e0e3438984551dde0fe40c08bf8a0ef06ec83b4777978e585c8d291c10f725c4441a89e91a022cac5b6834b0eed5c4668a9564a3831afc61bc43f10ad1dde27d8777186e4702b28c46d2ca15c3e3d98b6cadcb5b945c1570d87462be2538ca7110314ec600f93b0ae1705a486657098f422d5ab83c7b916953fa63dc8b34836f06dc0c58fe8ae0b1ea4588570395c64a7458c57018f4e2d2ab7fcb01077e2b92905c7cf24155bf60fa848c84bb0ca412e8fe9091958be0fe962eadf7227c0405499a7ce5262b7cc8f70c553f4e7e980e8adef279c6019602aacf26245c053f789b218229aec7af27ed444e0b4821907d5104e8899567082508b6116826e988b311441a490196b61eb45aa44dda8b231e43e282b5120213749ae86deadeb223456454b3a9662552b79c39f16595bbe1cf96eea12322bc455888f212204548a156f182d20faa5fbcbf7174d1b9e17182c08a27144c37356ef869647da054c043007e02a453d50919d16222408a90908dcf1b9c7be56ed8f721eec581563b9b6a2f24b1d8bb49b6b2a246da8b14add31ebc5e493f7976a1ecc5b747afa7ee1ebc5b856e596e2138c5db56e38f362cfa82dc40920b54fde3d693f6adc30d4c3b156db874a2d52b66d6cd16f95b663ba824d01011bae3759202a68336449a056d78f5a2d6ab6ad59d0646303c2028486ada72d143d68b3ead931e6c5c551338d4a17944f489e713e233cc63b8c89136239dc6d68f7d206644cc38d871d0b225b22b67cb450f422d024d0c5e513d2279c4aa8c890eb23df44d09032ad9b1e6c5bd56cba9ae20d2b64c1b9025a261ab62c7a716c55aee5d387a716cd56cea7a95b29fdf3fbc58656b986a6377a9f1d3e3167931f618e8c7cad6b2e9c5bc8b6729b22e22b53cb791b5a2e22b52c31d091d5a7618387c4828f12dc0a384b2ad1b2e9c3d48b0aad131e6c71b8af0acdf195c89e566b84d6597e02a829a9f334b9c5db8f9916294e6e36c939aacb70154922563b8f6a2c4aa34d4692aa934de69b8b26a9cb2e5457d8b31076e5392b1bc52d0a812f569d78bd5165d55b61cf956cac23093414c492d879a24b2865d6112195589e1248778ac2f2f14afccbc32bef1eb45d941e783ce16f22b9c5790ae61c6aaf8c51d09ad34dea038d36abbb2cb43d68b26ab93015c2a155bd8946))))) (q (q (q (ReplayFast.packedGroup 6 0x83a198c01f003a006c32489b310560cc2324c52f0ee6007c41581451f6a0fd432490f919a6026c27f858500fe455443a8a5b93024572324c01d003e006c41581451f6a278c32486910d3657f44ef4649803a007c00d864913be21a44288d590ee5192600e801f0036278c41581451f6a179c1fa809b08321dd4118877313fa13648ce43f587ea1924ab443f5812e007c00e801b008a32541fa90f9105a4cac1e28877107e470c63c882b00965c9ca2d865522ba26dc4f18a5b028a3afc7ba8dc31e0339044c54649812e007c00e801b008a325441594ca87eb0d7400e801f07ea19248d58f012c7d19261fa8d3f1f6a007400f801b13c6012c022972728b6457438889b70d2636f499586492a150fd686b801d003e006c41580ab0f5655a468a83f4ae5337846ff57278cb645d2b92c6c910a149d622f8399069611428fcc83523f22f8404d51f9872e007c00e801b008a025c1d489a719260a7401391f924e95c8e3ec8796ae433f5c43c8695078a20fab8fc64f0d9242aab8ed1231331463e00f801d00361eb48c7571b8fb2012c04b8796ae334bbc4ce57178f8a0ad49af845500fa575422f809a89bb568c26e57138f5a5c4ab8ac7db105e02aab89c9d1003a007c00d918fa31e4ec240ac65900aa3d241e9820f014a028c9228815158a223644682a08a47190c29186389db716142c4874a8c6f1b1c76d411d8c9601541e3811f023a18dc02556f5a63642645d156c986a62d22766c4551d9948ae915885cad23209c1db836aacd316241c093e70c1e1b5a8d6d245014a169c3a2874d0356082a8b8c82d1056196c2ed8875235a45c403888172a0f16cc2a3531390f2196c8b644d383621de42c484d32a0e02021b0c3c12b9d0aae6598c770bce3fcc422860105ba06642bd88ab112a01bc466895d13964c4c15580e906c21e444aa42ab801e030c155531398ee179c300857b09c61f5a2ccc00f01824c4c81b85990a9958262c486daabcf19446a7557faafe1c72adec6e5174555feb348b58a56b4ad44c55483932e27fc33b8679221237b2a12cb5315de32c459e539796be4dec653536ba4e221829a6cca716a535560d28d54a6832e242f28b78a08f0ff41fb81d7208d3afe75f814116e94ce63ec8d56a65f1194a12532d94fa2e1a98dcb7309c62ee2965c69b16fd49c622f8b509d7f050475f51ef96be1a6c5a6503d814e0d126bfc34b1afd352e8b38d4b07f1403e38085cf0e8938ce4ff89971532289c55786970bda19e433b8ded908a21242b88da1831e4b926bfc403207a35fa6abcbff284a217a624d42f01012ad634b8ab51dd130fe32c900e980f2eac4a18ba695ab37145d18baf0d262e123e5c86b24511e468d887d688a3106422844af8a122b5224fcb39167a2c6461f8ae28923077438942879fc64cba024c055079a5c4414386570c96197402442878a8e595428e932c80930a1c02a83cd2e22011c0248257012e07f4248833d15920bac25d4491808e012402a83cd2e22095c04b8471057e075c0ef811b0f2a1e449a087cb0d1e127a12bc29f053a0cf412b40499fc601541e6971100924b7c2388c0680933f8c02a8a3d050e046c1e697111892150c26c84f90102012414f8491180e214c238829318f2457499593b10d4a088437492708093025c257804898930f3402a879318920a7c238833d180f015451e83cd2e2211e40fe81db02a6027407689da893f3de4a29428780aa0f34b888047093a127c14f8ac9012e59540ed865702a60a1c12b89db095e5a4451ec51d09de150a4edceb701010a1e03d824d020a4b2c3ca8542823701541e69711008e0d0c6498ac904d2025c0fe811b13b601ec17182eb050e12ecb2a887110f6195c32586df08aa4e7c7bc886093b701540238343079a324c56482690236020412b84af1da25a42257c3cd01da5c4a08dc07f0bae095c27c8a3d0a85011e1e680550236301c6ab97112692520c04080470686324c56489db012e07f40a980ef095e1474b4849db8bae1fb440d404793b603bc02349db980e520c0408d57079a01549a4813f0cc237b45ee8da10a3a276a6f6c4f909d6276a6d0cd57079a01549a4813f0cc22f744ed813f00aa355c32b865d17ba4d04af84d57827e192c3308830997f2e145ca8ba30d2632fa4edd1ef13b534e6b648b8c980f046c1e680f904063bca2e5c3cd00aa5bd414f44af879a0154a9e8081079a01541a185d7158a150c2758048827f046c1e6805502b234e4719892d01de07f46f684af2672172c09f8d57027e12bc08d892d03fa01541e6815901fa334cb88801f180d355e92285450bc21614a9e8080827f046c4968055079a05640778d391c6603f409f8ded095e07f499c85cb0096147426a8da1003e0cdc28480d9248a3eb414f818304962af418780810bae1f1c7bc8d57226936863438da12489172e31c851b2a1512be6f6811b263612bc71980550a42151c2e595e6895f029c08d892d03fa0f3402a934d1e9256f42579381272d4d3608d8055079a0564077934d03062f429a6c3cd00aa0d0c2e8829f1592151c1148519009137b602a85a7023624b40fe8055079a05640778d390e264ce4abf8055079a046c49681fd1a721c4c7198ded26994ce6120933900394d3602a83cd0236056407e882f0306301a6f6c713004a20bc7d6934d2c1109f628d85190e25) (ReplayFast.packedGroup 6 0x11dc022915d052e026c00e801f0036012c04b87970fb21fe44178e4d0b2a4cac4ce86e10de222e4adf8998852f007400f801b0096025ca8540458306026c6538183052e13743ec801f003a006c02280970dca266423b89d10f861f142ad9365057e02ec388c2e1053513763ec87170662434404d801f003a006c63c88811d421b84372885b13324b7c23b80ab074a1f6c90e89d12762102453884dd13390a5e0c182968b2b382c04d4297921a026a0c1c01f003a006c14b8183133a3b3c4d983312e2643420c1c33121a216548ae801b003e007414b91c318f247e44f38183136e0eac7958c0313d232cc1e08993008a252401d809706a62ffc796922d1d16447c8c741838662434400d801f003a0a5c1e08045008e55a4388899d17fe1f643d9963f25be060a388c297008e55a400d801f003a0cc48688ecf0f6626ca14bc33121a243e41cf90f90662434400f801d003620d44f48d010e22266414b8915133a269c21592f908024a744f189d125ba156cad1868d0dc20fcc42e87d90f8d269e00f801b003a16548ae90f90e220a5c48a899d1332277c4e88a5b105e269a52dc33121a220d44f48d0110be217422a801f003a006c370971707ee1fec15a83432b46296c4f149df93a216548ae833121a220d44f38c0306963cb400f801b003a1c4448a899d13d232cc4cc916b1a02012c4c98045129200ec04b89df08aa45f49d8834323063d2c0558c790fc20a6c7988e8b04620da420f88ab0ad656428bec7d9003a007c00d804b012e29463ed936093bf1f6419890d1106a279c601838f02160e348b5801f003a006c4c989490076218467586e125be02ac4da92e32b5a278a48ac33121a220d44f38c03069645ac4f4893b1a02007c00e801b132600ec5ff8fcf08ca36047b987d91e5a33ac5f892df11c6244405581bf04c20e561f68eb3059e0a9a14bd0f90662434441a834b0036007400f89e91a0201146e98097136e0e541e6840106d20dac11880d9052e12940a94395803a007c00d8a5113be43e42ca915d0662434441a89e7003a006c00f89b7079a52bc48a802729e61c444cc917d08ca27441ca899ca9e7300c19890d10dde11b4b2888652e2a4caaa57c34b0b2a457419890d1106a27c44d889e7180652bc37790770b7e1c72a57c45522fb16548ae834b22f94d863cb80aaa45b007c00e801b008a025c3ee918f99264ec28bec33121a220d44f38c03071a0e3c4f4801f003a006c4c9803b10be338c67587d91f524b7c06580ab0f122552528c9b70b2a457419890d1106a279c60189e921f2007400f801b0096264c01d8dd322fa115442f8ce310c233ac3ec932b0dc21bbc31c92df06960e347d4864101561e2452889e2a2fb16548ae833121a220d44f38c0313d224ec68090f9003e007400d899300760d2c870918f133a59249168bff08ca32ec1b580c122f9463e4db83cd003e007400d8045012e0fdc8c782c1067a0b8c14b522d803e007400d899d2c923aca8c7c01d003e006c87c87111332165423d83f72b2215ac2ad82b522ba0cc4868801f003a006c8c795a30dc2381c9b0518f869620d44f38c0321c227a46598f3113e226c44c98949007656dc424841f0f8642cc3ec8ed2872b0e5442b47118b2a457419890d1106a279c601847b003e007400d80450076374c33786e519561c4442e845506060d2c8708a99133a463c4db83cd295e277c21783f9245a06140d08152a95f1b944f889b113d232cc34b8f31264f415c8d5c9870e39463e19890d1106a279c372885d0fb232244f48c77003a007c00d804b1ba63f8471d89e3265618e496f863d29e516568c7932b1b1255a419890d12a96463c2ca4d898662434400e801f0036012c0228643105e02ac8ba8d88a31f46ac00e801f0036012c04b9327295e1e5c8c794550ff1463e00f801d003626cc198918f21a152bea579455868621ec764532793a246ac19890d1264e02aca2a8fb50de221743d087d924864ec2a2ac0ab066243448fc89e91a02007c00e801b2246278c52d83431b114c9e00e801f0036012c04b94550f2e26643ec885f10ba2ffc22a86e1029226728d5c01d003e006c0258097235651544cc93270dc21e5c3ec885f17fe11544ce814913a1542e8c189d0a9970cc48fc90d0a8ab1bc4993c01d003e006c02580972e4621728d5d56901560cc43d390d094b7007c00e801b008a025c14f829b072e0f041e6823121f226dc1a58df88663296c04d845f003a006c00f8331004e20ac44e80aaa34b1f2c7064a5ba34a296c8ae8879105a4cac00e801b003e0cc4013804b008a3f5c41f89b7072e0f3c1e290d721f2044c41580ab0f56097cab48dff0a8a24c449a84d918ee23dc66787991452278cb8e963ea34b20ac416932b003a007c00d8a5b22ba19441988027015605147da919d8de2250a52dc01d0036007c1988027105602ac3ed882d134f368c99543f593063f82198c01d003e006c0258045066255a4b93915d07ea026c41693268c9320ac40a433187ea007c00e801b008a0cc44168a5b136e19648ce89a703f6192252dc82b015620b49958a5b28a946763d5882b0155296e19883f50136007c00e801b233a277c4348f911f6a17b43788de7133a4bbc52d519d86620fd404d801f003a006c4c98949007632bc8ae88750ca220fc1e490f91eeb0d2c8d2464987a6)) (q (ReplayFast.packedGroup 6 0x1a447bc8ebf0a1a282c6638b4d16f22dd46ea8ae8998f3de4a1c94af21e6331c5a750f39d0e117caa5450d9a7e1b549d880710a1a2c94591898116353bae1fe83f703ae11da286cd3f2762532c69f93b11ef24dac69f8691276243cc36a88691d7e52bc7bc850d131626b4a4c86290e3a04240f18eeb130250145ad549993022d3a286cd3f1ef24ec462189531a7e1a449d88ebf1ef214345ac86770a961f0c4b8c7d9241114361ef8d3f0d224ec475f94af1ef20e6463b96b1183e36dc66a89530696255481b8677098a15bca7989af1266326485389a70c4e059ca4c850d12e153ceb2c871b02ce163c4b854af9ef24d32879cd3f0daa01c434890f3105a3afca79950b171230ac7a4882b16ce2e9c6ee94aeaa1753cc9d890f3105a542c3488d3f0daa01c4aa58ebf195e2c84663ccc715d5552e5a78b1b1b3a2b92a85d4f31a7e1a4436a93b121e620b47a4882b2a162d3c5a58b571bba1fe45aa550b93022d945c38b9b1bba1fe45cc54f39a7e4ec4a65cb4d16f226045bb54af8ff22e92a4cc95312aa40dc262816711ca256c447915709d130ae5928c2b171150e65918b51172e331c57650f39a7e43ca9d8cd3f1e8a1b529b2c6c102894d8632892230c2a428c07ac0f501394cae97c83f8a64b05145be8b9b1b7a1a443969356a5370d2c94d52778dde558a619d2771866027297ed55317813916722926ca5a30af41fe5181aa5e54d492b87c30f8a006c9af92d118660fa40d79180a5bf1f8c233885ea5031a5c7fb8ee8a4cf21ecb1850018eae4002388c23f0e2250e292cc51d245b13b42a040298e0e00a25f3c50117ce0272911d2c7264947e63ba877304a247c627e8080a3cb03fc3658614a3871f3493651b78aaa006a8c7d11f173145f60ee8e56a2eb11c41fb515d8fe21fcc00d512b88e2006a892d0f5106a1eb4b00511f8f5a2e7a87cc7ad21eb09e441a409f86860a6204ec09d013d435e47581f6989332247438a7d0c5502861e08f652622312204fc0a1013e006a868ca7b157628cc5ca8b39172237945c350418de22a627decc851dd13e7e3f3881b0afe1f0a648cc911c693e3e2ec88169d434be423884b69c7b082432e892c911b196402c888d053d38565c1869b1741382e3f787ed0035374e3a587490bb619a26c4c6f11745349e012807f258133761a98b3899b303fc0404c798c9e42aa52dcb5714a31ea458049e38dca3cac4ce922293bf300c54c86211f9d274607e89b78ca63fea4d9d2dd2be5047628d811c911708d4006904b06d206647de44bf9116419c25f8604934f00fc0208dfe933b2174181886093330f0c21f84b493270f3466e4949878a20f643c883e8ff321443b98589141d1f1e5b78af71e922c4a2cacb51224a2c22081c82d1d7d01c603887f908aa012c48a886b21e901c6038877d0206008c025886910da21ac05584352c1e1f1c02b882d0b2a0c441fc8857106e11dc3b980a5250235622cac04b086a040c06991b680e320b47cf804b10da01c43e385951f1d1f1e081804b086a03dc70a837d04a220f475386148b2b10d4055804b10d624542ca837d0c361f1c1fc4071809621ac48a80710ff21f1e22a87c6922b040c0118021009621b469f833118664964abb92671f951fe60818021086a336406994e323c91f1e6578e87172d19ee5bb919d1701165641c804a8207347402580ab086a0cc48f881031d4e0b8cad34103a93208ac1718103035e46da081c1030102227c8f243318d7e34fa055c43510a610d41e5837d01de0dec8c28d3f01f2025c11580ab05c60204435886d105a3de419880a30582156470387c286630614188847707f102ae050809f013a0cc204bc435015501c64368071012e2d42055d2fd248101c621a886d10d62d4c4348b5b00e21afc68e409790da21ac5a986e510da21a442e882b20a901c65aa8d3f169a2d4434986e50bce025c5a580ab0e3616e4038897f029324fc69840718c02180c26c80d906fa01c441e85488157179c34989ad0137254c69840978d2637dc6938c2e809710d442940278f9a3ba200dc01b08be012a00dc01b13a1007e9058c0e8037165442e86e110be115404b809b004e02ac00f801d003620bc9958da3241245740a489988b2b009c055801d003e006cb8d4097803e007400d899d08ca012e00f801b003a009c055804b012e5c8c42f44dd8ae6180214bc3a904be397a0dbc64f22e9009e01390d706621ea486841838cf615c442240278306026c22f8026807717b43788f891c7a189a013c01d003e006c025809710be1f6401d8a51004d01161d88cfc80770cc486881830136137463c885f052e02ac3f194cb13ce33ac43089f31142300c4f4893b1966011400f801d0036264c4a4803b074a16544ce835308124104870848907ce23043e381b68b2b0cc486881830136532c679801f003a006c4c989490076137463c83a519fa43e414b89d12b6216523e3cc89180630c4089882706ae0d54552862a8b2b060c04d94cb09ba31e419890d1074a258442f80ab0fc621843708ceb13a227a46598c77008a457400e801f0036012c4c989490076374c41895bf0c3a362431c8fb52ad218ec37b89e324da3fcc16e912a89bb532c4f38c03008a45740c1809b08be1374055859527625a5487c92110f0a026c00f801d00363934b8c459586621e8486844dd8306) (q (ReplayFast.packedGroup 6 0x2ac095882b177a19bc23d8a9310da21e45e58bab0dca1a5c09f8bb51a2a20b45c0925f17224e24720413f90562ef456c882b177a1d443ae80ab10da2f2c43c8bab0d2e0f4409f86e506960d744168b910bda3a1c4748a9908aa265c95f93ef094e34c209fc0ab105a2e4437885ed165a19bc23d882b177a04ac549813f1c2634547eb8bcb1702371492f8bab1c8339048d58117135a41fc296871d133a46e209fc0ab07a219844168b910de220ac5de8b2d027e2a6495f8429259a19bcb10861f23ae10a41fe9175030958868a79446a4bf2eac5c88b811b36573c4c540ab81562e7c828c82d17223d2696b8e86815741447a480ab10822d6c330882b15a62a4c5258145110655746a79737165941464158b5b20a220b468a8b91028a39845cf4e499c924842828cb13105644ba7d7c0a31dd51f1e1d0834b2c4102ae8288bcb16b614bc4158bbd025618740558b2d2e7a4e247d78f490f8e0e64888c25f165a0d2c8df893112aa1d445e1911117693ebe415861d10d64ddcaac40ab8c3a2d6c0558faf168a21ac92f4faf90562ef47098bb50ea202ac5a28f491e7a24c49828faeae7b34541ae882b2e7a3d2491396c6ae7b20ac30e866110d64b5c9bb8e87173e5a04b9c84f725ea52445a2573b811e02443f257398d7e215ab9bc0d924e9588611c8f46a3571ba44bf8c77130630744d68e771d6226748d555cf97022e7c5e58bab0d2e2b4c5498a4b18ee0aac2964d199a320da27a3ccfd08323d1aaa3c43d096154a6416871726ee329aa5cd2dd0c2218548c884f70fe946ce07e91a6a1df20b45c787d90692360ca5c4eed869234fc3288875107e34fc1e983c92c41360e43b892493b30f2432c80fd24924ecca94837e869334fc1a483d307925884396882b06920f2492683d3221e0f3c9cc882d272e122c08989d923450d2641583491b053306776848a8693330469f86512bce5aa435a883f294e46440698349285e4e04aa384f101390d2669f96a90d6a464441588792bce194434a90ef06921a1a877d0db1d12168c02a90ee99831cb45e38d3f2e6e5aa4af386b5294e46440bf80d3236655741e483792b9e48e4a6684f709e21c0402c809d1982006a8d9cd3f2e6e194439696a92bce1ad44159399080203648c89721249a0d2c8d9839916b15cde4158d83ac0e20b46c1848aac470e7457753b79c161e5a0bec45f163504060be868f276e0402b10d5e72d521ad4b10417d804602940be4be587922f92396cd3f1f221cb441b9680922b06b4175837908911cb635f872d294e3e444358e91122a4aee5d48caf171d24567c8886d16b11cb635f872d0cb21844b9c8bb3006e2f0c41592ba8e5b5cdc4358ba90d7e1cb448a96230c7e52e45c756238d7e588ab9cc4fd25ed5cde7c88d3e9c7f38fc390522790a2489c7534315862a09cab45c34b1d4b0eb475253a5a74a5a2c58d5735869a23d2b99c6f116115cc63668c80a933115ca4c572f9612179c58255c98bda2d9458487ab1735548605280a30ff94c967438b20a1532c2c6718b0681af035c04e4fa1ae062cda788c5090eed39465cd88698f3a2d92286d32515e5141e415834b16511296a2d8f2286130f241be4037ae5e21a44288853036220ac41680370b12020464092f505d24cbc41088190fb20c247c886c92e610c262c48507017e176c36b403790d22144429803700fe15ac9a586cd0d861b442c3881706125afc038932f0fb221a4428882d0d861b34b98430990d2205c3ec882d1d7e3de420086912e5e0c247a284a10686129441f882b0a1a3e845a0450d8a1a3e8459f450d9cf220b43a888f5118a31fc47b892310ce5a1cb608603015200c426f80d90a1a2c845838abb16720e6c8158c1f215114364168f7d0c521424084850d28b65722286d5210cc90c260d891550a1a112201bc82d105621a4428885303625cbc040917f19024bd417282eb05d24cbc73c882110323aec3ec80370d921ae42ed8ebf0612394443390712a761d4441489371e2154ee5c686f1173541c68388b989ca307eca9d4309861209d43fe80251ca100de43488190fb24cbc41680372e633de44334037905621a47c88036ae5f21a43fc4de795c22c6c5918b1916421bc46f34309862e0c2440c560fa6a6583c3ba4ff5886a3fd41fe80d30342025ab96c20910f612eab95c82f160d5c7640d84a7102d5c6e1048871078610fc25d83410d9e5c4ab8cc2090cba1d3ab8bc6f11f155c563648a3883cf1c740f3871aae2710fcb7cc87310b15bd63748b20acd3044c1d38dc31bc23f3a888d111141d439607c90e4ac931b944a1563f89e60202709d2c313b6111c709563183be1c4ab07cff905ce0d12afed66910ad03ce079809cab7f35848aa500b8a72402a709c3cb1c2556de25a84bb06160d1a888c851189b31342c49110ab4f16c40ee801aaaef5be447a5569a40a16bc3e255638fd21fac00d5279a4f2230aaa9cff71089552e3a8875504c9007e4a789ff064e485400f550b9d0e2e42a65cb23295f2c6c7308b20a9330d4c8bd8f72a8731f142d787c8a80b077c00d5089883242229d8c69507f143ce2c486169bab03ec0d886149b4319641e580fd02b1331ea5185812a2a436a617c5e7135e26b44c18cb312a65bd46178c5b24f621147f98679158e368236acb6f16d21e645b5450d905a34fc36a93b100e2) (ReplayFast.packedGroup 6 0x5a0414094b1122a112417487750542015486d4db18cb24a2c5a292bf1a2a454a685c9d9028925e635f93872c39163e2d082f71d15120e0cc848306c64b92048c5e70cf219dc2cc8167012215320f4cb370d36179c3ff89ff13f228044c18c99127e26c4536860109b2138c2728b352e8e19e433b80c1031a342c59e81e90e36059c2c785c712f2239a685c82d1a1636c459c574988f61a6c2f3835d14462aac42488450fa64b940cc818f0c0625fc49f90372e8f1bc4ba2c82d16715d0e12686ceae831abc406c0e31bdd171640687b90b895cfe41a89e919661ab4477857b10893abe2318eaeae7b1f7c230885ead471bbc01a871ca4cb1bbc93242ab98ee0aac536569d86a2037c1b6566d920e0992b28c1c303924f02b10d28f1fb33f64aaf55cf8ca640ae30a90a301e109761d0825c854b40ac15255bd8dd25112719c6e91c6539261cc8e48902b516c40a47919cca306a002c0050f2114b62fc852ca49718749254c09805a3022324c1fb0c9155463f59550a6bb20cc9ae4d7f873235fa1f0c35307c142261d7908897f30c34b4e41818fce1f0a07bc6c917f1027607b809c82eb05d404e416f82de02720bdc17b013903b6076809c81e303c404e40ef81de0272082c1810139034e069809c817b02f404e4023804604120c3c023030d06160118184824b008c092402180420612aa3cae915da3fcc57d54f396121a6c5825491a3de2d42a36c1e30e8d2b663d08ad883d31a4c0f453f18782551a379c6f32cd94fbe4868b5124122d3a33dcb7d0cf62dd29d6ce8715d94d865d18baf0dc62e5297ed5bd25f94c8e9d68b84a5b72e7c5cd87a316c94b3659189a516754a4e0558af6a4f303645364d5f9d7e2e8c9fc8afb1abe2e52930c69b1b790c6e15d831aa4bf35c45b24d999b322f02925d46d0c5235c40898ae6a41f1b2c9b04a05972a2e345028b38a3af2c243d28b9aa373092411751338de2117c5a7511196ae54ec65350b997962e545e0919d174542869ab8b7ca0a320b47fed50b173d3f963ed8d569e67115425a4e7599762c82606c6a5181939069f5927882ef05dc04e4e279ce203cc1be4e13a916323e6478de38f762bfa647c9a519962bf200ecc8f0039331e54c93ba9837179460d8834991f0ae473a49478f762c12479c5e5183923be2f28c8e8c9b13bc9914513841219743a34097835e3a9c35f80f705c6025a094c1290cae2e0447789e7191218749c486eb0c9a27c44d889e918ee23cc297871708f604ac9bb8a99168a144c4a38b2d2d62331c2c84da188d63cb44324cc78d222d1461fc42f10ad16467be8db70e3a1c6c7f581f30b2223ac4af8516928f10bc0558bc9078634d406c85bf1bdd144e30e871726ee23bc4f381290cae2e040558bc919123df49c486eb0c9a27c44d88c0313d231dc297847b0256144c2888947165a011c56cc7a91625251e30e871726ee2b4c5498a4b06965ac49b3846b1d16261c4ba8f8d249523be09480ab11de2f22479c7170252195c5e5861d170202ac5e4847b26ee095c477c8350c9b02ac5e483a9073e2c4c0238b2c84af2674899412981562f245b781290f7e2c4a094c0ab0e2e18743318cbb04ae187438b93770bf202ac5e4847b168a52fc596839f069604a44f489e713e234046018c89136259440558bc9165a04ac5698a93133a1934a1e836d05b221b42128941128e3a2c47990a090db06540ce871c8c9b267485c864d0336378a326c0eb118e232c74588ef2141095e30e871726ee2dbc0558bc908f604ac5698a93149604a44f489f119e634044d88e771d62267454c8ffd21662d14a5f8b2d073e0d2c20f8f3313f504a65e488352dd20e7c6698b2c815704ac4158bbd01562dbc0948b81028a2e7c12b864d0cbe2e445d5850f153a1a4c371898b1bba2ed456c95cf10da3f945e14ad982522e040558b6f04ae197c5d5864d172220ac0a28b9f0d262ef42878a9d131631dc6db84e109b61b8c64c89af12a6322c5ad86e30d26179c81b8677241e524406094f284af095c4158129028a2e7c56c886d20a12b6612b8129170220ac0a28b9f0bce2ef441f839707a60f2c1e88b1322222d6a12bc82b025205145cf80ab16de2ef412b898b105a388c5c8425798ee20ac0948145173e2e045e5869b0bce04ac5698a9314960aac30141298cb220ac5de8129165a04fc5ad8ad9173e2f9c96b839915a62a4c52582571796220c724883f04be0f4c58942578cb22b645cf8be504ae02ac415872d0d7e331a5f3cad31526292c6a780d924ea2f2c4358f9095b3414409fd3031796095c4158bbd01562dbc4168b911fae2eac09f84fd17ce2e7c2f686971a9a43c44c58ad916892f9e12b8659027e13d427e812917ca02043ba90c105d60934171809d24c2522a5f2c0fb0d82185256cd2f90135095e3b9813e8253196407e8617015604a412b80fd0796196494a918517ca092c04e84f11baa020212bc6590042008c61f92932492093c2c48be6825303f41e5805b25b604a4416807909fa46149f8837e825336841e586591c4e073c61f8fbf025104fe4158bbd176a5a8c055c0ab027e2e7c415814515b2095c5964ad987a226cc07e843b06f9095e05583d1105604fc5cf81451a2a2ed45de835d0f3e2c4c9898055105a0d245d593771722368ca4087d929fa471c13a8256827f02ac1e88661107e)))) (q (q (ReplayFast.packedGroup 6 0xab44158bc4855b0ab45ac83a5297a0adc4b08be08a470cb424642b7855a52f4b928ceb056e020c04292be856f0ab4a5e8b59074a2f8415b89f31142498a15bd725055a2d6415b8a47181e23b465386e1297a217c5d483a517c2279c4f98c03114230bc047830105ee2ecc742848d021207d40898b8f0a465c3a617c2ad16b252f46759725257e3abc7dd42b7855a2d646578fba855b3f145d4884115020adc3ec82ad014a4fec0da972513d230bc6598b9d17fe217442f8b430dda11542359745257e3cc45954fc595020adc156887b04023f148c483431042176441a8397073e12ec9888b2aa3135acc5884fc584022a0443d87d9036a5c944f48c7719662ffc42e885f16861b8423588130e962084348834110924b1c9f58b7f173a29b437a8199257d204e100887b1026176475042b795020adc5d4887b102e176ca1f42b78e2e0ab4a138b9d23121a447e280a308f611c40bf97450d122cacada82b7171d4626a138b9d0e2e0ab48c4883513d232cc424939108025876238817f07f1462615680a510822a048c483ab06862bd440d811b21ba17742c388c2a84f0ab40528841150230bc9fdc83523120eac57a811b287d30be372869713e233cc4d88e7720ae5b7a156c47b1502382c51093fb16860ab400d882f171e0adca138b2b16da174485292e110365874256928712710ab65408e0b14422ea442093fb16860ab45ce86e50d2e11ec19d881b0b724adc4d78cf3106a0e5c8c483ab073e09ac57a8b2b158a52fc5b68c2f16fd4fee5408a2117520ab48788b9ca7232d0c1a9846517521df441a89e718064724b9b42ad950228841568fc596863f147dd524f8ba2006a156ca811c160ab4237801b284e2db42e8964921490ab65408a2108f60ab459582b71f7720bc5c742b7873e2ea4b9293fb1b46019c41a89e713e233cc6018c891d6226c473b899d134e3eec95f859f17663d8c3ea90b2855b2a045108e0b085230041fb8179105e0ab4053942716da4b842e89391249d0ab600d871306760ab415b881b0b0e0202ba2c17f18015b7eb928f2b2dbd5cde67588612e4a2a043ff86ef257e01745478d68ae4b1f4c5d957038e0a1c1c00d56df933a4afab6ece0b01321e5ab59c7b517655a069048b9cac93127440d561da7222a02adac70b0e12006aa5ac8191d761ff290fd21f25cd52c682780cea9070d049634a2190f6382c5108e0b00360cec40c54578482027a9dece0b10354e461a1881aa57f2ecc3ea8c10a3132c448c483a91789480e32e9216a3831bec9015189a38246249cc945b1056369a8e0cb1107422d628c4cb11074e2bd28b4c87b262212d4259820722a70d0404050a58ba2205a06ac9ff19e620d44308ba10dca2eb2010c0d503aa008206ac0d503aa06127c9c0cf1f262d1a4a8c71b0e3a15dc4a8506593ce32244f489530bda00ec852800f20c941162c485009fcb21bcb924f01806a07da74ec39f069643826e8c343124a206c43d90dc9257117c02245ff8dee118c43044cf841221ec4c944a588323fca24fc7670bfd11fe3ba91f904a2092490740cf9056033a086c10d01ba18144958138819f2d04067849f028a2cec8ce9744819f033c24f814516762d14ba384a5105a127c59b8ae308fe2cf40a28b3b006e2d24ba38b41155629ac59c9189277511fe24f814516762cdc01b8b490d36033c4168b391b7a45c458c40cf899e2ccc0678b3d093e05144c08b3a819f133c0678fe52779033e41684cf16662b8c1d18b35093e2cdc02c8b41028a2cec2f380cf16724f9428787ab0c562bfc4c589911a56340446f893716325c0c45680e508fe4122267cb35093e2cdc0a28b3b0bce033c5a09169168a00dc5a4869b099e20b47eb8b3927ca143c315898b18ee38e2267c0cf093e2cf42678dd1105a19926e8c0cf167a133c8b48b4510ee4a2c41f882d078a41126d8c2312535127e0678b41093e2bfc3d58d151669326e32c9284893f5d1424f83c916320f4c1e78b411b622b8c5998a23155629ac01b8f751691127e24f882d1672326c43b887528ad326e0678d1522d22d1224fc0cf1a2a2cd45a0883f105a334c328865916722cf402c850f195e127c599825922a632545a247bd8d2e07a63718dd11a99033e4168b391cb200dc5a480cf14462aac53581e9167a194443a94b5251607ec41f8b3315c60f247ba8b1883d3033c72c882d03d22cd4a5a865516724a2cb6e41e9ab6a2d02067cb41028a2cec3de8b3f166e2b8c7808a23155629ac06792bf006e4e445a48b330d3607a442292152b1e1f4c60790931e46355c37b8c9a819f2d042f38751155629ac58c8e791d3a039446288290d361a744bf892316924a6c01b91c12902042c33880cea7230f146bb96b29d3b3a7458c4f01967a1a4c3728f2308f62d042f3875114462aac5358f2b21262674a4088bb006e36a45a489af13fe39dcba494831d3b39e478147bd905a2ce45a0814516761bc43de8e9c9a1721d441f47bd967e5acc59f945b2721133e5a0871710661ef401b945b16924a144168b350cb22ce42678f79166e3c04a6c47bd96822d143de81452c922cea3decd0b1a2a1ef2685cb410cb2342c9458b3b2c922d127f2cb4103f636c67f28b449a172d045118aab14d605146858b191b622ccc5f28b4929625cdcaf354b1967a20b4b6f4be58cb22f941e997390d7e) (ReplayFast.packedGroup 6 0x1c60388d3f062a5d24415874280e334fc0384f4395ee2d6c6588b9080e320b403847438e864b5c42f407180e23d0c5ce86f1171d3d6e89992709e8752ec038c82b00e13cf62ea84f90a913bbe7a18b7480e31dd43b9825104923cf427c808109de22dc03892391d1f05d41fc407180e2033c747932f1dde1f143ec8e4c9e7b051490294b69d1f033c0a282a328124cbc77784091d1e3cf45c08b9f2e9624c2777d05510bd3a3e2049477292a2c3a18ac7750ee6282427c84ef06e901c64168d3f062a3de40388eef1d1e52ea777c77514121dccab487c8949336dc26c871b14923df2747cf451d1d30ae6158b789d1f01c4067904f062b21ac8a3831480e301c47778e8f0e593bbeb5f934f00e238ac41694189c571dd46cb8773240a13e427780a701760dd270ec2470101283e07e8cd0940b03cca01453181e218521f8c2011d410dd63e287c90b5e159218ac14b0a621754415831524524d3c50780cf2d8e26941f843158cb620ac29885cf0baa20fc0a58a05028a3454b5495e709da03648d1937d062a0f54a7f80ab15722b1c5438a3f24e90c568f2837506ee02740408d992076529ca6383151ddd36667ad87fa940b052c4168a0525ae3ff2502c82d105628143ed9110940b20ac8eb882b1b32052c416882b0a62173c2ea8e2b29fe48242458a050ee648e43a19205226e3872715c14b105a20ac7158d152412122a715d209169e0d2cba84a859f220512298c65b107e052c715874d150a151c4158151105a16ac2d991ad0a6202aa715c82b1c5545c6a5580ce9c57052c71545318f861d0a0a8c65b105620b4922414b90ea176c3fe91710cb621d441f85db029640243a2815103fe169c298801a8297052c43a85db006e20ac0a286dd00f645523fec07f22a9052e8b8865b10ea20fc2ed87fd0c2e052c2a447fd90ea20b441591710cb620fc2ed84ed09ee5d4cb93814b02a2579c98e874d0ffa5d5605380a30e291ff640b96bd0aca20843fe82e10f915d4e8b985b3102d45c643a865b22e20f52ba8cb7514662e1c55d8a7b160e1a6c752574f814e4ed24acc95909d14ad695a8f7cae9b25fc6448a28ae9732cc7f9574990564f2a686cd0d14515d1e0898a28ae8b2d4434b8b5ead5b5ab45e0573796ae2a2c5658a4329861f1ab92c40f25395c3e3f387c4adbf03cc06b45ad986a0c44344868d0b5a006a61ac17f186954a620f908b22c12f9e5ad8d3f17ce2d6ca948baa97cf19445f34cd186fe0944668837c851b03ac006828cad675acc0a255fdab263ee4afe56b3a9763c8c43094fd08aa564cafec55b0d7a1a34a6a810499af335cadacea7088a56d266bd66f2bfa335ab37c6192bfb13f4acc55b59d4e09441c08ea704a2183c3bc55279a3a3a9c35f82512bfa1de2643cc8706e1547634b952c99971ea457e4acd95fa56d45978ccb2b6a2cbc5708b1b159a5474a93893713e637a2a93cae102262cbca9387d9163605f44ca8393104e0964a0089e7191257b677b862aab6b20ac5708b1b159a2bf459495b504be0514591882d1642044c0be95ed14515926594964915f956d657e8b292b6a59263cf8b26ab6b2ca468a9128aa4f05f442f551d905e2c82a7fcb2915fa1e945964ab98f322ae23a1c74317750fc658d83f1165153b635088aea7eb0c649fa54278f9a38d29fdc1fb01554e46100801aa57f1eac5834fd98d3633327e2c39b074e2b8276acaed01ca2dda560cfd91c112a0643a8651107d0ab631f81b9178a0ab47e292bf15ea2ecc5608b6d150220b43248ed4855b18fc5ac82ad03722f140a28b9d08be20b47438b8ea57f4afc0dc882d17894cf634a8616a57f18fc5ac81b9178a2a0495f887525754afe0dc8bc515022b045b6812b0c7e2d64156882d2576176c32d8821107e44ee89d91aca4b71a6c15551b3878e46ca794c4631e51148e01a8522a45b146c916520d8b661ff28d0c4632a39453692d88489583549c7e2486da97a3a1a31fcfc523422db40dc8bc510da483431f8b8f0a1e196402c8af515822cac8a68a810f563c2c588921f84b23252906d1a103722f1454082ad2516369a8d0c1b9178a21b45408fc50caa4a2c9064ac190da06e45e28a81078a2b045b68e958caa184a560cfc5150206e45e2886d105a2e3c1e2914d10ee5c945608c99107e1944758907f133a2ea473b92be95832a040dc8bc510da2b0464d8af495833f140dc8bc5105a2e3c287914d1ec521b64368b6d1d2a2eca436c1b9178a21b41e28b7f055a05145ce85e70d364534540937528b620b457a8b8f1582468274ac1b9178a2dfc1568145173a1a6c8a68fc51bba414a436cb2b10da2ea40dc8bc5055a05145ce8b7f229a2a0443b8a470ffe21743ec8817151e2b3c2dc869b256e26bc4d689831fc20aaa436c1b9178a2a044368e952626271a74acb1103722f145d982ad150221dc02b87b716da176c298865b1d2a205c2d387fca29b06e45e282ad243e05148a68b9ca43f2a040dc8bc51f8a487c5d48bb30ca24a2c76a521f83722f14374905290db06e45e28a81055a516c74643e38a3613b4b3741b9a9da3f12064c6e30d2e27a44f389f1196632244d8884905ba254c2f6862910da1c74aec89550cf206e406488ab07c64cf2797c6a11e5d3f161568bba99932a0443d82ad243e0ab454085db29fd30be9639024856f0d2c664929c855b)) (q (ReplayFast.packedGroup 6 0x19441d68d0110ea05845328b55107e0e5c8354a6588ea040c41583ad02c22d5c680840f069a1d444aa8a651f462c02532c65106ba07ec41693a5169e0dac2f680d91a9e2d420b0c475020620ac328893b1a02103c1a6928b1fae2a54629836b046203646a7816114ca1dd45cc8d7f150e3acc2328c612abd35fe800877517613186680865125163f5c54a836b018208cc06c823118c2223c48990bb05fa219c3ba86511a9e20b483841619a02103c1a68a9506d6314c6308765127632cc56f8a63161e2c24759846501b64004aaf82cd04320584444869f11f2212c3e9823c952b0d747e290d888eb040c1d68d01081e11d454a8b531afe2e946c08e811936588a6c0c231047249ac5854d7f88ea0eb454a8b5314762a0c081893b1a02103c68a8c9b105a2d9c5778b891d661194089839d2abe22b46298d812282086449a823119ce23dc9358a290a162c2c447804f11ca58e409d4a95952a394c23a8a95081e34041a6836f005a1d746598849251e15f479887ff0eca24ec6bf4a959966103c424928f0afa3cc423a87ff0eca24ec1a68a95147e35fe7908d6b88ca442a54accb3251e103c424857d1e6231bc23a8103075a1d948ac8a95146e2d444598895122e23346b58231047249ac5844d6b8bf224ec680840f069a3a042dd836e952b32cc94782ad081e21243488475020634041a683df29aa2a541b780d90c323a4430a86550a02436caa8941300fa01fc9a792c5118616d46b982bf1fb92a56659928f081e212434891590afa3cc43b2893b069a00bc11a88b3122e43340af8cad0d1111d63b2893b1a0232cc207928f109215f423a943322b22eac9498a4b18de1aac4598895122e239c7598465073a557c629914110c742ec338c08f02d111d6659840f10924a3c2be81030bf21d94680834d105611d45d38a3b174a2eac881882d0eea2e24118836f033646748694475905632cc20788490d22040c680834d07be31bc3388d15011620b496d96c70c3213f427a8863225e1dd454a8a9108e9218e0818cb3081e21243488c6f1a2a4b6c1a68d012d8e186449d8eb302be4642338cbb12d560f7ca2545bb873a0a32081cd3f020516561ce80ea820720ac1d68d011966040c5bb8b510b2a3f5cb928aec8b2b210456a8e088207040c1d68d010b2a2d345bd90f116f23f5c574839d20d51656659840f1fe5040e659840f02062df47f98b9a82070d343a8810312a90eb649d8cb3069a2fec22c8d6d2abe4e3415183ad0ce21d7415685952e1e16ec5be81450ea25d4c5bb45bb88b224ec6598863069a16ec82d4863869a32cc6b68bfb12761164aaf82a3075a19c43ae82ad0d22340420787c50f921fa4902861901b23f322cac47b1a0232cc207834d0bf201dc6b58ff30b2a5c3c0a245959a0232cc20788410b2a2e5c0fd95468ce30eb43ff8cb31ada24ec22c938d03222fec2be834d22161d94680839918c23c821d6ccb31ada24ec22c938d03222fec2be955f069a442c3b28d01081e0eb401680c1116622bc45588ff122e232c4708d7f10c62ff43388e81075e03ac7ec85fd02d2023c0de89548ce30864338823c90c72e046b592928ce335b40c8835d07be09dca4590bb011e1f7c0b4867110c535fe6598bfb1ada15f449d8459271a06441a6910b0eca103c680955f075a00b445788cb116623fc45580c101b21a442fc8e9101d60ebc6298219076608f463387cd152655c45c843ad86d60dbc1d683af005e086494988b317fa475a3b2cd8f155e1d9455b92b115ae02bc65984591ada1a44bab80d91afd5d5e7488abb19c63a1c56195e7157d363e3b28ab725622b5c05680af2eb65d5c4168c9b15762a7c0898d8f07c149ae94583cf0686196432a926aaeb75d6c06c8ad30eca2adc9588ad71a0232cc207928f10921f343488ac720d60e7454f86590c295d6e3b28ab725622b5c04380850106018402e805f1a02103c1a6836b06de08c4bab8ad310561c943cc97598eea2b1ababd75901164a2c32c9756aeb33f5cbabc39d153d5d4e3398954a563018402e8085010e017c04192b128923404659928f073e1dac62957518f4e1c92b63c0d91ca60dba958c39f1a0241ae7298c528ecb32cc70485f90d362afc3b28d3f15ad3e8e1cd8a648ecb3404207834d0eca17f49584765a0d60d34207869b19664a3c6808c7712aa5afc06f836f04621d945638fa30ef55afe1a6895519664a3c042808300ba24ecb5f88e5122605a40de9420ad7f0d344aa805f1a02103c47e8c67073e3a02633c76518cd41ae659869b251e0214041805d12763404207834d076a11941b5955f271a037c2fe816912aa239c62a81bc8987130c835568190e632daab4c33b10f608249ea84b8a9ff01fc03d86dca943363c6ff5495acfa1deaa3bcd530035506608283fc97bf45fc1bd8381072e03645ef883484b7096c1c85409ac52035a9bec46f289a156caea5357996639f2897d12f0ee94d3e46187130d0d48063aa83591189475e47f823ca35b1ad4a505147804a0dd2899c2eb035a0202897c243049a02040bb9554a0ab20ac0389055225e2c4a82ac071240201c43cc87a516193ff683887992a753e463cc87cd26ae2112038cd3f00e128169048b8e80e301c441697492d022e3a3a1d29317022e7c9308b9080e334fc03883151ce21dd43b9825109f213bc9888a050101) (q (ReplayFast.packedGroup 6 0x2a5c1a683ad08ea03344aa4089820606f45e4893b1a02103c420834d06ba0f7c0c486ab032234245d683e7072e21ec104845528f101de6808cb3081e212403b839f1a1101de659928f081e21242be80db05b600bc3b2893b069a225445988e7122e01dc0458277075a25540448595019a003410c83e507d611a40b440cd81b632cc94782db081e21242be8765005e22cc48b889511ce24ec1a690cd019a05a404781c11a9d0226003808900122a0c637970a80ef036c0178cb3251e103c424857d05b61d9444a88e7115601dc166893b069a0d7438b887b041216ec1d6867112aa3dec4c984552abe4e3410c80cd0ce6434c0b48089200901de659840f01b606f4680834d06ba2a4c1d9859500ee2eac1468e7d0ce20d94a1e428d837a0d74659928f081e21242be80db05b600bc3b28d01069a434c0cd943c80ef06f41ae8cb3251e103c424857d01b60b6c166812b005e1d9449d8d01069a01dc79888951166233448b828d28790b360de81031a02103c1a682cd17922a4c57b83b30b2a0edc8f385f2859b32cc20782cd05f6022c13b876f10c631bc541859490c732cc207884110922b542fc8d0111ca2bb23b7c0db04621dd433782fb1966103c1668849251e036c63b886326da1dbc47f86a51a462bba47fcd01081e2ba4472c3b70be745042f9486399660b34947866f05f6022c13b840f109215f406d82db005e1d9449d8d01069a17e41cf836b1a12225445983ad119a245c4aa828d018a17ce659928f081e21242be80db05b600bc0de8765127634041a683b71e4e225445990d31e42239c48b8235219a47a40b442fb9966040c166928f081e21242be80db005e1d941a68f71175a19bc79882fb075a255406d802f19664a3c20788490afa0b6c3b2889511ce040c49d835d07be3acc06681692ca22a6217dc35d04ee413a166c0db020623fc16682310472243a166c10311fe2be41ce88ff02062be4680840f069a0dac07291411e4e2a5c17d871701b600bc3b2893b19663acc232955f04320b342f9884b10c622bc86988fd111e19cc11e875312a9218e659840f069a1d9408180db05f623fc6808af91e4e45041b580e5170624ec75984652abe086416685f310961a4406c856b0d3e314c472891310c5314e54b802f11fa223c11e84bd0eba4b222f9cb1506862a5c43d8231124a515402c829b157a06d42f987d3121f1dd45db45f3805e225445783ad11ce223c4aa85f302d123fe6808cb3081e21242dd839f11c33424338c34d0eca036c0178cb3081e2124947857d075a255416d88b3122e1c5c49d8d0106d617f486985950ce6002486645bb81b632cc94782db081e21242be802f037a1d946809641076a3424790459581b632cc94782db081e21242be802f0eca11d4a7642fb8ba621ec06d823119664a3c40b87e90eea0ab2168c15302ae197402d40db9a020d34207836f005a06f43b28cb3251e21242be819b01b61d747908cb3069a24ec6b540db9a020d34207836f196621240cd802d1d02036c2fe80c50b2a32cc2078849251e15f43b2893b069a231c46688e1112a0b4488583eb08d219cc0b440db9a020d34207836f196621240cd928f0afa00b474081030eca255417d83b701b62a5c5db91b12b990bee1a68d01081e0dbc740810306ba0bec9ff8bb685f732cc207884903364a3c2be802d0eca24ec1a6915922ae225445988e7119a245c14690cd0d3619c20dec1030eca24ec6808cb3081e0d349478849220615f40de85f90b7619bc35082fb1d020dbc01680d9181e225445988cd122e0a341db8a971ee2314c5c98cdf210e3a1a17dc5bb127632cc20781030ffe440c424928f0afa1d94350802f1166245c17d867311fe0d341ae83df12aa319c13b87bb278916ee0de85f91966103c424928f0afa440c3b28d0106ba16ec6bf802f121e09dc1da904f1a121c5c869490f8b7635fc659928f0f9a103c42491031276363a2ddccb302064a3c3e6840f109206f42fc857d22061d9449d8d01069a293c5db877504623a041b7819b112a22cc46689170b7506f665987650206382452787ff1706104c48788e11cfa31842078849251e24ec680834d076636040de836e9c13318465987ff251e1f34881840f109224ec6bf83b31b1f36040c8942105f6086489889129b0300bc659928f0f9a103c424857d22061d9449d834d112a22cc1d688e711fe245c4aa823d05f6033410c946e8ce332cc73e840f10924a3c49d834d0bfa037c4aa8169038219c26bfccb3081e2124947857d22061d9449d8d01069a3a041b783b7005a066c44a88b311ce233448b828d037b17f406f89550ce2119c23481bd2de119c6aaf938d0ce206f2630ccb3081e040c3ff8849251e15f48818765127634041a6866f1fe61a8470a8a2f14ee225445988af119a245c1d984751d020dbc1db828c88eb32cc20788490d424a3c2be876512760d3423a8c609a9f42ecaaf42fb881e0d341f3942105f642ea630c3ad12a9314e348918b1c292fce3a88b8a94cb2a5c5278bf28a6348143bc44758ce617d410c9420875b0b6c9988c6682c313f4ac141039a0232cc207834d020611d4328816106d6036489f416188ea058443c81030ca20e5c41f416182c2040c23a8651075a3404659840f06ba2d6c94788490f9a1a445aa90a320d626943ba93a5048614c20b0c10308ea) (ReplayFast.packedGroup 6 0x34242328c11155e56744a789331d321e145ff4c11866e2aac041808500be021c02e806101621c946088ab3185e2adc684883508ca1e8456983531a12041c55189e913ce27c460189b117fe3dcc3ec87892486255456185e72bb22afc3528f4b15b530be04380850106018402e805f1a2a30d2608c083010a017c043805d00c25d423b2c055079a082471e8e5703ba076c617833d2c5d02c619b8aab0eca2acc05889e71a4502c64178abb1afe32ec56184651d0e02bc0588d09129e123455781071546300c4ef8fcf022a348c4f487b3158e334c4fb8aa72d7e2b6a3b2c337155611943b28d81155d1d9619b8aab020e2a8c4178abb1a122ffc65d87d91586490c56989f715b620d43d689e9158e1d94567ccd3154d0cde04380850106018402e805f066e11546c08aaf08de11c400d8acf1566304456987a115961484633879698230cdc5678ab308aa3604557846f08e2006c04380850106018402e805f25c21c946088adb25de3d2c5618abf0dca0cba608cd811efe2aba567c4551b022abc2378471003620cc5678abb10623a1c55f87b915a63d2c6088adb1ee22b0a608ce0b10f63b12567c087010a020c030805d00be363a1f4c3cd15890cde19b8e630106021402f808700ba01843928d0919f235fc60889af159e3dfc56d8d6b11722b0ca2f8cab0dc20fa455f4f7f820e2a8c7b8885f15861e843ec924315a5398e19b8d09016202bc4178abb1afe253c2468e87155e2afc56795d50ab6398c3e14d7f99e6348a608cd09182233e66bf8aae982330445618ab31ee22b6c77f887119f13dc6684832f106a1b844f889b12bb21a5c352885f157e2adc56787d92b5930465598d09020e2a8c6c08aaf106a27c46738c11153e133c67c4c11810e0214041806100ba017c6088abb1b1f20bcba84d819a1235fe8fd959c866f0cdc6738d7e866f0cdc6bfc9f11a4531860ba8080986b1e6ca244c119a1202b40578c60866f26c4043808501060184057805d0166017c19b8ac30e42576437086e90dca1a4455d8abf105e1c940838aa30f362b1c3ba8773049a53322ddc5bb18210cde22f8aaf1a12021c042808300c2017402f8d6b15b620d44f48cb31a020cdc2008429108e2a9c1a5836904621dd43b59448866f117c55783f907ee360443d8ad3066e06946bf4337820e2a8c6b58adb0f5a2b1c76783f91b1e0f3410484b12c9a0cdc70a8ab71df63dc455f9231186a020400d87012c8d3dc63d68ac718fe3a4634d85e718753856329931d1c1303ec9114d8187f2117c5578107154636047048ad30f5a2b1c7678d8f079a3dfa6c7caa71a1202b40578a9f0d2a04ec6c7813c9c1334240838aa3015a02bc1a184cf09662a7c1e0813b027a2a9c34a8d8f8226039455d918b156d36061fc83f708be2abc0838aa3034a35fc5698343096e1cf44104d7f8f5a2b1c56782b52df535ae43992289a9f1ba4197cd09065d348e41a8d099a120e945574d099a120e7c5534d099a120eac54f4d09820e2a8c0238ab3020e2a8c3d98cd3158d33e63dc8ad298df1ee45594c678fe23042629c0fd252a092c98e43bf867a510a083c10715ae020c042805f010e017403083bf0f521c92485c6e52989041e041808500be021c02e8061077e1c9408387a515a5041e4858aaf0106021402f808700ba01841df8725020e2a9c6298083010a017c043805d00c20efc39280ad015e516c4168a9f07362aec089825f2941041e041808500be021c02e8061077e1c944858aaf020e314e3d58ab2820f0f1405780b3020e516c416861315862a7c55d86550dd2051475f8e3e92170e845098083010a017c043805d00c20efc39280b1015a253c485879f158e1dd4118825f05050efe04380850106018402e805f077e3042489c4ed0c210efe4ec8c53122602b405787b50f7e2b1c5598eb7105e4b0ca9b8abb153e0efc88689f119ce3186089813a98a72abc4158ad70776287641a89f31142284e22f959c9227284cbac882b1225284e13b8a092e1e2b4c3dd89d990562b5a4e4c82f1575264e3ba899325861dcc6cb8e2b0b024f1c75395989327284caba49138f6a2b5a2bfc7e70f8a1f0c40c881714e20c1c2bf8345121f320484b48ff85ca1b3a472c85f10ba072443188e117e22afc9048aba91c329fc9048a7a90c71be437a8b8686570bd4195476fa86a55aa339ca1d0e3919c6100873d2ac64e4a2f9c3c32e5916ee2b095350035165615a83fc88eb158cabc94d487d70f0449c43d38c9e33e21b2c081258e33da17dc1790b590b363b9877509fa090c126920f01010a361e980fd230a49244ec82198c2e3754b044005805e22cc4e488ab0466401406f8955000a401a066c64f242d01de066828d1966103c03b88491a020d747c0808b0b762382066ccb3081e040c03b88491a0209dc06693af1a1103366598077251e103c424857d01b60b6c017876512760d3444a83ad11ce255410c846908b229bc2ca80cd001a444a10cccb3081e212406d893b2abe4e3410c82cc851b32cc0818077251e103c424857d01b60b6c01781bd0eca24ec1a68b5d08b2557c9c68219032222cc4e4828d12aa0b3633980cc851b0b6c91740898ca6191ca734077837a01dc16680db005e1d9449d8cb3081e4a3c42482db0afa0224232955f04324034659928f081e21242be80db05b600bc3b288af0206))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a2c054cc89105e02a253fc08d07522a5a52bd2c32a6d051604687b9152d0236003882b1515001e046814514ce001c54b87a70f521e6c5398a63150e269e12783c118ea3b74988408d800e2a5c5378041007e269c04689e71806281e22f8e84934f29bc470c3a5152d05160038a97073e02344f38c03134d02368648007800e20b453d400b934e299a004ccfb049a3a9a003c14514fe17b401f80430de218bc4c588f718ee32cc4f88007152e1e843d387a90f362a4c5398a63150e334c68a8a6714ee002454d929910e220d41d88a6e801317b401f80430d36472c53683631091001e021814514fe17b401f86f10c5e262c4a98cb3011a002c0048007140e23845418943152600dc54d86970cee19e45478ee910921f543e9818f14ad2a3e0a28a7f0bda00fc02186f10c5e23845418943152600dc54d898b12a632cc50388d691c3051430e88e1028a2a3c30e877d0fb21f6c549887514262a1c3ce879f14e6298c32d85db03f645b4542c83f2276207a509c8750ee6205c2e992050f85235e02e86971dd2212433b867905ba15c40c78f20828b051454b88d71506010c01f86e90c5a23dc4f8879b150e1ea453189c999a637cc53348d7828a2a5c01f804311ae2a4c3d38a73142629dc2f291cb0f521e6c5318a8728aa334c4e44a13828a2a5c891879b150d272653783b114cd235e0a287a1152d05163be81451392194435a88d714262a4a50ec86b1509284e3cc87a3150e42ac53948d7828a579c06c86b5006e2a0454d839711ae523c7eb8a6714de269c654903891af051454083972bce0364020803d007e010c52f8d7d0272209c73f88d693b321d40a286b52bce19442ed9009201e069c206915e93931df40a28a830dd227244c88937151e250c54989d914be338c22a8041007e010c785905914ce57f406749d98cb24a146578a6e93932a0c4b6c6e9007e010c31648df86aa4fb2371c05d191240cc08a88f310c226741c48d5c8b772f345ca8b850162306a2bfc17701ad14ce59b8b491fe62cea257d6f516490cbe15e82b502f605c42ac8080851b00dc4388c57165e14cc14684af065e214a299c871006e1fe45db44af806e2dc401b879d177d0cbe6408871006e175c94c8bb7065e488458a428d8fce0a32197c239065e00dc4388cb717061ffc7a581350bce10bc5a3834d08022314491839b06d10a36438828c865f21c401b8d650ea22efc5e2828d924a15fa0f4cc1f022a5d3209acb9f006e2e82083c1fd205a24b2059cbff019d02c66c48b94815f129c056c29f054209a496c40879a7e4fba042cad5172a4d845c2931b2569020e3718f0a80c31f345d2405f8d5a3e6a015c05d005642c4029405d80be01740308083010a021c0588ad7065e1c941468abf028a041c32880ad1566448c25789c8815b0a3455f80b115ae0cbc0a281072d521364af380d903d216ec55d8083010a017c043805d00c21c9405680af0166143c29b896d11be044c09a410781622b5c19785bb1576020c042805f010e01740308725020e2a8c5618da30fb21f6c5698d83195e2aba146c1e90b762aec05780b30bda284c0f4812b13b22b6c041808500be021c02e8061065e1c942dd8abb01622b5c0838aa30de20a34328865b156e2acc02c869b0a1e37746458ac701ca34ac553428d93b22b6c2dd8abb0106021402f808700ba01841978725051a1a6c55b84af233a2b4a257c0b115ae041c2578aa2851b02c456b810715460a3455b8a1d15a612be9458a81155e0f24555428d83d216ec55d80b115ae36f47438aa708be252455741e98106021402f808700ba018419787250b762aec0588ad7020e2a8c54f828d028a2afc37881e9158607ec4a18ad283d316ec55d80b115ae0cbc54f828d028a2afc3788ab713b22b6c34d8083010a017c043805d00c21c940838aa3015e02cc73481e9135e2acc4c18c990cc2015411084af1ef90a360588ad70cb2041c55189d90a662874569928b10ea2abc1468aab95562a9a299c0b115ae1964083853315452aae4ec8adb083202bc1cc845f15562b2e909914c9557276456d841907325974683903893b327640588ad7006e2b4c50ec083010a017c043805d00c20cbc39287990f462b1c68a8ab293b302c456b832f028a2afc01b89d915a5284e56186e91c7d27662dd8abb0106021402f808700ba0184197919d0e492726a24879915a516ee058882d15ad0cbe4ec80b1865e2b0c02f806101060214043805d016251243cd8acb1a9e2722197c05f00c2020c042808700ba02c4a2487ad15a61ecc559810715462874a2a8aae8163021c042808300c2017402f832f15a602c43d0872481630cbc5698c6f020e2a8c6698aa71a1202b40578d15156e02c454f8e3701ca33fa058c1071546334c553834b01620964684882f1576353c6918ac313ce300c1c881091c7a16ec557432f865e2abc0838aa30b762b3a197c32f10f6041c55183430162249475d88210fb22af44098bff155516ee05882591426117caa6894e865f2b0c05882591a12021c042808300c202bc02e80b300be20d419789e713e21b843728c0313622afc39186911cbe2aac344817f0b761a1a61ac63d29ed30be363904c942734245094c11ab6a186427e917f070128766848a1c87d30d0c1f4433780ee320a058c337155602c4041808500be021c02e80610e4a) (ReplayFast.packedGroup 6 0x11c104865d03f22724322807f0baa051443d85bb0a261b84baa834703720f0c41a84750852389425846f3973e1a6c5c045bb828a21ec4e486450baa15ac0fc865d0412010c02383c306ba11ec41986910d8e162441a89e908ea31dc65983df0a8214242dd8849108a12b4161896c895b2c1c3dd8b908587017466a84ac828b272432285d500fe07e432e82090086011c1e197190d8e0514adb8835085211d20a2c3c303f2272432285d513be051437997190b06197410493510e9a01fcb8e85412d7a569c38a815705861f9c7a9802525810b0e1bc82c32a4214743c9822f01dd277e1e186f3139219142ea82090cba1d3421484b508e2006c2da8816939321cc62b46458cba4c449c181f90412010c322921729fe54da322c3c3106a27a465984751dc219145ba8b8717222e548e18b8a8c8b20d44f389e918ee3afcab3918f000e33547588c890de228a43718109177249e40ab447593ce27a46598c7721a211d4084815701b21914b438e8716ed19166018cd511e6191459d8a6d16911916003805d1d620d4c54c91c90de202c47458413173d11d66448c031f9e28a459d41f98cba082432281f92b121c5c0218047106a279c601847513923ac44b3ccdd21c111d610486450cba259c02380430e2e55740fc95892622477c4ef801b0b9e1d1c348883513d232cc63b83c31dc2281c06c8475172a36b45c24a078706055c30f935907f911d69f586910036211466485611e1e11d4082868e93bf4c440da961d139320d44f389e9139201740038c03127619bc1e183531f9e472423289df1cbd259e3228043041219740fc95890e2e011c02e800707864c444b382ef106a279c60189e9127619bc4e483531f9e397c23290e113bf04246758dc702ae22c404a89df01f2239c48b88c50102088c16482a7037f0f941f6818f037d19161e188330dc21c04381801b0de6281c32289f715322d24214846f05760fda503c3c30e021c0c00d86f304121b840218047106a27a46598a9910ba1f645038401262210a44238e431e7e514a503c96713932bfc3dd8b4492db41b4582496788de0fdc18384b08de7176cab444ada3b24b92021c3a9008507e62ea86b70e8d06e607e938308764c720a2c65d041221ec63684b501524f440ef87148153176c63695692e05010e023814500862c5c00383c3008e34d406c8b0d007e2c1450d87ad25ce20bc5898b071f065c6c7a581f91ef225fc75886e28087010c0238145007e1bcc256898b0152259c58440a9808e2c1458687ad162602a40dc4967808e20bc58388e194520e1474341b9808e2c343d68b130de606e442289f9105e001c5828a1b160e3e0c8e086e30dc21ba4ac48b0a83732c343d68b13160a06e43b4875f00823ee47c18aff06a65b02256c6f3008e2c34582812b196612b447087ad108a2c4c0dc882f1f723e0cb708afe91c32c1441986910d4a2c2c104865d242e36d458946f3808e3ecc58644ad80ba001c5828a1b16121eb492d404380860f0c1be80ef01b2011c0a28043007e0f0c1bd861f04aa0b9c2568b0f0de6302c58846f3800e2c345828a1b16125cbc0fc897f19121eb4589882f0be62c1c7bc86f30dc507e6b978b09160a07e4536860316162c5c3489712895b1e6c58641f9960a2c24b978fde828b010c1e1837b04a23adca9b40438086036e75b93108087011c9888043162102a634886a516160236104920280872c343d692e716261f9c2eb971c808320bc973403f8cae03f49c19311001713dc30b4007811a2a5c01f8a6f0016001c02083a90756298c0238a5e8083001c0468a8f152d001e0038a8b008220bc53d404180862a0c02080db13cd010e00580a91a2a010c5038a628087023454b8043152605143d68a86828b002c68a80a88087002c01f945514dd010604690c8807b080c258400b94e6023454b87b9152629cc0058a7f150d002e5398007151600f402187750ee6136454f8a830016382c0a280410b7214dc417896714f6036e644896c808302a43b984f50eea41ec01f8a6f0082205c40d8a77068612b40408e2704a5002e5398a9f001602a43b984f50eea41ec020803f14de02a40a288e114c6093404081f9154501060548775046241ec0208a9b007e29bc0468a9726224be45338a6b01b6413c4f489c8953f001c545800b01521dcc27a8775046241ec5398041153600fc537808d152e28841008a9f0102051407a8aa3263a4c4497c8a5f14ce29ac71b80db13d105161218144954703d40b781b2953f00fc537820110f602a4046834105d64b0c12684bb205e40941ed400b81521dcc307860b153e002c5394a9f8152023454b839719a2299c1da8a9f14c5002e0468a97106a23844f38a631806334c0054a77849a05164708a62808300fc53780a9008229dc68a8145152621c483d8c812b0621641a08ea6828b01040548d15028a29ca53bc03f14de5a040544a07950e02343da8a9680832a1c01f8a6f0152023454b8d670f5a2a4a01fc08d152e0e94651808d152e010401f8a0691c302343df8a968153023454b88e114be02a46ec48e191c202a653b8007151602a44f34a7f811a1ecc54b48e194fe298c0468a9711c229cc41a87b3150e2a7e0468a97073e334c53348e194fe298c0468a97106a23845378047151f0e7c53348e1811a238253fc08d152e29fc6508a77000e)) (q (ReplayFast.packedGroup 6 0x20ac05f92dd105a20ac05f877504921dcc8c884f502ee47e201cc079105a20ac05f877506924b74a6a8039269e156c040852b01fe09242bf817709225552295c82d105602fc03c834925ba00e49a7855b29aa1dd4342808104a652c4ad181792c6253021a4c0790eea093412882e3048e0bac6059419296101e6416882b017e0d2444689990fd214ac3c8807f0bba26e49a793fd0f9250740678d972c2a0b9417089df00b6413c03c8381247e283404e49df904220e414c49b9869222344cc95630fb21f044dc817f13933bc41ff49b9933202ce3ec80b28f230d2444689992ac620b441580bf25ba230c2ad87c10f220204a3489b90dc226ce54c80ce933322343e1888d069226649af882d105602fc96e85ad019e119486d87912a7e03ec39b90c693331f0c3e290dd18b916b6416882b017e56b492b8a6126be05e434685ad035a1e42446d05317521ba44158349105a02fc6d394bb2516360c1e783431936223402c8d24869326641a48d42933320acb03882d0916266465791a3136632ec72c49b3905626cc2ad94a2936720b441595d508de11c400d8ec30ac251ca4ccc6e9105a20ac05f86bd1976033caac83319c4a575217dc43906620bea4abc4f70b151ff6a6480808f27360c94583cf06861fac32a888c8f23186430a865521b51a16897824d04861244342808101ea035a0d5c77309fa13d4322877510ea1944416882b2a421dbc96392230c2a26e40d381aa8edf20ac17582e7208e0fdc23794b48c8b20b441583750f8a1704ab1876f21823902275c82b09d6558a2baceeb273a0fda28bc1fb28b6052a289c877078a3adc961931101022184a0181a71e6506aeb5e87150e9101ce43a80730e7a06ac3fe90bd010101ce43a83d509d620fc01b96bd00360c4c3b987750a2653fc0398d588a2708c43488575105a4b1c1759047019e144c58b87ab1781144e1cb8bed299513ae32f8fd710ea20b401b87d9014a54840ff84eb0a261d242e085170eea1dcc50492050f91170635a80be8a2f00dc43a87490d2214cc28b85748b7701740038a3316422c1c5a7968b172915d602e8007163a2dcc5158b032d162d2a299c05d000e2c9c36c8a3f16aa2c347528bb88a2f1e745948b0f2e6e2f02289c8310cbe016c7eb81ff0dc2077c0ee81d902aa352c6a444eb90ea4f7225fc42922e911d69c58fee88774b1c66c92c8872b4b1c8c543578bda1bc4b34427d86a62d1a06dd6e3168102a632580a88017002c023827d01b60102177c7a9177909f61e1837b04fa01fc02382ef1d6e09521a3c1fd023e055a177c2490016011c020427d8016011c1e1882f06f654dc12892e684b703bc0fcd62902ad051602e800712760d4c5ff8a9908ca3f3c8e490e10b423ea404a80c7122e0e52021c42929dd00fe077837c8017002c01f89b308764e0a01fc00b028a010c02383c3025614bc01f827d2c7a20d44f889b113d232cc679847b03f2096c1a98347080210a44248b4884fb20d44f889b113d232cc679847b0a5e09f420093110852156c17781f910925b2412d42ef906a27a449d8691290e0d4c2328a9907ce1b840af868a84fb20d44f889b119e611ec297847505de2dd45bc81f90dd232ec430948708aa5874a7e959107f230cc082827d09d62832177c52f08f611d41a38c5928ba20d44f388f31d6227a463b8cd50bca3224297860509b215e42898353290e5874177877306ad0bbe177846b133a006c42f86e10ac21f646258c3286af0174003835706aa22ec5f888df097e137c2a8451380ba001c41a89e711e63ac44f48c7719aa17946448c03239247dc2618e8b112e2fc44ab896509d241e43a881151fcd11d641a89f1136233cc34881f9068f20d44f48c771882096e003805d106a279c60189e9196631dc87091c904b62e245d78a3b11e65cfc42488450a2a4d8a12dc05d000e20d44f38c03239243844f889b113d2415c74588bb17e2255c469834714662c1c5ca929f08ea17ac833811904b511d663b86010ec6130c2bd84e8868f0174003883513ce300c8e490e113e226c482b8e8b12ae27a463b91f72352179466a8db70dd213142ba86e309d107e65ba8b79170a3ac437481b8807f010c0a2800b0a5e10fc41a89e913ce31dc49d803f186e1a4460c81f9068e2dd45bc8cbb166d0d1e02e8007180610fc33783c3188243848e4834708ca2ffc7e78ceb0fb222c43e288e7054606fa1a3c05d000e32249c28b39167a307430086e9112e3fac3138791052b259428b41f9a29e0ad41228c0b283100fe0058f4b028a10fc5e18b8f175232ec5a1914f2ae657da005c1450086002c01f87ff1ef204ac23d81f910e220d454c89f11362218422a8eff13322cec59b9195167907e60038ebf1ef22b5441a89e913ce27c46798953136221844ce846d03f22e8c5ca8b85175e40dc60e930f197e06344c341f980ba001c0dc8b79172e28ec92d41b9800e267473b932680170514021800b08764e0c1e181f903720b9c49c400b828a010c023800b03f206e4214834708de0a520dccf7907863afc41a89e918ee32cc4a981b9087e07e469a80d910ae1a44b538def1a622dda0fcc8351ef2001c02e89f113622a64430885d133a567c5a28b3b16722cdc23687dd112e17044b99064837320cc43e8a9910c211542598401085214ca005c65701fa002ca9b41458086) (ReplayFast.packedGroup 6 0x1c02e82aa9117017444549e3800e278a0f3c00703cd007e02e801e9507001c02e927694ff0174003900694f7001c02e8c0894ef001c02e922a808b0174003804480770174003803a94e7001c02e919a94df001c02e927488a3001c02e845094d701746f64a6780ba001c7ba49a180ba2682531c00700ba4242530c0072da9097602e800704b9104e02e841294bf01745e74a5580ba4d9a512c0071b2928760038fb0941b001c6d44a0780ba001ca5649e1800e01746fd4323800e017419149df800e017467a49d980ba001cacb49b980ba47fa4dac00700ba56aa4d2c0071b55230602e800711810be6003805d05f1266602e80072b19261e02e80071ad1230e02e800719f922ee00391b09167001c02e89b4916301740038de4915f017497248ab80ba4b8a44bc00700ba3bd244ac05d14492246003805d2545223e003805d1f1117d600385f4911b001c90c4889800e0174556488780ba2a92441c05d228920ee00390669073001c8024837800e41e2152c05d000e0a9240ac05d000e418a3fec05d21a51e46003805d21651cb600389868b7b001c2de4685800e4422322c00700ba3ea2009c0070025170600388908b77001c44745ad800e22222bac00700ba2fc2299c00700ba22ea295c05d000e3a2a24bc00700ba225a227c00700ba22c204ac00700ba0252198c05d11290bee02e88b280df017403742b180ba22ba106c05d181d068602e88aa817f001c44340b380ba2fd201cc82d105602fc01c96a90b8202cc8c886512bce5c840d08eed041a0a060a58da68343068485192232182034a106c0b3105a20ac01c85c11dda2ecc2dd8bbb249a1e643ce82b116dd02ce416882b017e00e4af380d92d521704059820d05f60cc4926834b29460a0486d80cf2626468c1cc960d08063fc2198c3c9105a20ac05f865123ca02cc2e094712bce2874a6a94a3129202742ad8241270248ec6cc844e85f700e4059882b105a1704a3880bf0ca2579c17d91e529aa528c04e855b010209146cc903a85f7083401c80b3105649344d280cf050320ac41685c128e202fc8d6801b057602ccaf38a1d29aa528c9ca913726fa1f142ad8d4b22663664069420d807202cc415882d0b8251c405f96a92bce13f4166877508fe282489987c50ff644dc8b840b3905a20ac05f86512d52170405990a309fa1dd4166847f14121912059c82d105602fc32880b303f62a044ec83c914a902ce416882b017e5aa4059851709d6433a059c82d105602fcb5485c128e245cc02b972721b6230c03cd5630f8500e6415882d007202fc68a807901662b445c640b3905620b410682810166083cb5940b3905620b405f80391a2a01e465789e080f320b441580bf0072195403c852b05020bec10683c9107e220c059936525ba54bc7e1942f0496113c172837f101e302c3079636816720b441580bf0072195414083c9107e083403c852b05f6220c308861509da03fc04e80811f7202cc81d42fb8d7e5662140c20d105a20ac05f80390caa14ac1988497006e1afc14082fb17ca1a5434486e11b09125e106882d105602fc01c8d15092e20ac41680bf007234541068331141601e440a9397274a14cc5a98b4f041e2a640678e830b5914ce003805d105a14cc51d8b891eea2bba299c05d000e106422f8655105a32bc5198aeb24ea07c45654331841a20b441580bf0072345419886910d7e14cc2ba924d0b772ae45f34575905a20ac05f833125ba01e435f904f019e0ad492b87c90fb2558c33f85419de25162198c20d105a20ac05f80391a2a0cc424b42fb905a20ac05f82fb0ff9125e2459607195e468a198c82d105602fc01c86550c2a083403c8d15006e413c06785ad2ac605fc9cf8d4a841b01e4416882b017e00e432a852b041a0cc482780cf25f25874ac8846f092e006a198c82d105602fc01c86550a5601e468a87930916581c3748a990662033a106c82d105602fc01c86550a560284106452b8d7a33da106c82b105a02fc01c8d150caa0f14309848b2c0e083403c4349961e3734586420d8dd220aca408da31e761f64080c61f0f8901e6416882b017e00e432a8079041a04044168333a9764aec10742b1905a20ac05f8655297201fc3088615232213b4a5380d324720ac41228574841b20b441580bf0072345403c865529721cb4106881528b6413c7c9833306921a4429586108693533c2dd4333905a20ac05f8655014e174445b82732332459c199854109da04141588f07298d0cce2e88ea8841b00e403c882d105602fc32a94b900f601fc1a4834110ee4a2c02b904f019e4be4b0e820d0666006c2e89507103d0d26416882b017e00e468a94bb26f24dbc3cf820f08be217c85490ef1751083e5a986e9169d04061e2861280f320ac41680bf00723454660403980f21dcc342834900f21dd4126805b05d6091c17182e704a201fc01c882d105602fc27a860b0c1e1e441fe80d7019e53e4ac18839041e3d540808126841f20b48168c9b041d1e46416882b017e01e427a83490eea09341238251020a52c2342c34900f21dd412382e704a2093401c882d105602fc3b9919109ea034c0828615019e20dc9a994aa869300e403c882d105602fc96e83490eea1dcc8c884fd09ea02043fa817702f205cc30a8243019e20dc41d94ab1ff2583c23c8eb88a573a249a74349905a))) (q (q (ReplayFast.packedGroup 6 0xc2603980870156052c416882b06122e32166c073010e02ac0a58039105a20aca9d82cd06134afc5b142cd8de25ccc3d58b6484533f5c043419f932e27fc33c8677153229aa0a5c13500e6021c055882d00723afc4158cd302962e34a9d8b6b178242845d884e31b6e25fc4c18c8913fe492c7c893fa8297334c09a8073010e02ac01c882d1d7e20ac0a5928b09161b5446f850f29b2262c63b8229019e10a40cf937e84531194b5c88670ea25aaa0a5ccd3026a01cc04380ab007220b475f882b0cbe01640a5848b0daa237c887924b0226262c4c88c77126e4dfc0cf8429019e119438790590f12219a0cfccd300720c243ce80d914da2e620a5c3c510f20d0c64a82a1045209d418b8818826b01cc04380ab007220b475f882b16fa2dd47778b610a1e02c4669829316f6033c3a896b8816320ac03990e681570f149898d7720a9021e0398039010e2d344168eef194d021e0cf8073007220b441980b1015604d43ed8086815700e49388b51146e067c055882d00e63afc5d181fb1646052c5cf90550f320a066698b9883f70e64461893313c102c60558073007220b441581fb08be3d6c9978b4f0f9652440588b1b1b7a2b9428b9558816302ac039882b029602c48d1414b8cb621d40a583c9107d07ee0cf80ab0cb600e4416882b10be1f643ed905110ea176c28b8a84820716b40d040b199a601c2055c82d007220ac88880ab105a00e40398ebf105602c4081825f0f562d8c5a58b6515ce117c37886e31bc2492a081c82d00722c0422f8102816302c40fd9027007239844348b9883f702c4055803900e6334c0fd8b5115ca2d3458d86f11b7a1fdc3488daf292107ee66980b1015601cc01c882d08be07ec6af8281275a117c8b18abe850328bc5748a67163d07ee66980b1015620b401c80731d7e21ac3e58853234a10045bf845f1bce308c9d640b1815620b40398b7515d62d3c5b1879d1716334c59080e5156646945c740ab905a0a045a7845f016207ec055889d033d0a0601c8281169639845b242818162067c0fd87a30155067e416803910564442058c65f105602c41e58d0b033d06ae29581a0816320ac058819e82072c1c7438b08816320ac6d3877510ea01cc3b980b105ce455412985d9004a13fa058c8751ac628240398773103213fc3ec84eb004a094c3b78d5680e700e44158651069221d40588d150502040c0d581fb1c2a1dcc3ba90c109ea0b9c078881900e618520d5c10305020d2405888750ca20b341ea41038a0e0a040588d150692194401c882d10563f5c945872b107a097c0818b2115c22c74ae4850f2d2d040e416803901623454140850706923f5c328928b006e5a0c395883d15020e5c1a58c2d1262040c0d5483d960e5ccc57e8adf160622b46f095d68e5702c468a85070692194494584650357033cb428281069202c401c8a130eea28240d5450785020d240588a81072e345401c8651105a20ac5c68b9b2a762dac2f6850708fe3f5c9458af3161e044c0278a291a1a59a44c881e3019e24dc61792f918621154395447f994e2d5a140c47f01630d24058883d0ca22524140483d87922a02140c82b05020d22058c34910562adc05886c7258e0d2401b803910ea1944416882b107a290c5e08b8d17622e6ca9d850716522bcc53385ed02260e745ab928b0682015c587815104722dac0278a292cd23434856898b019e078c06c89551d42185c9ba9563219d20f605892c706921944415883d25160d0402b8da702a3176cb938ebd0b66054241ec651069202c43488a95006e20ac41e87512cc628fc5dc8b5514ce2bc241ed3a501624b1c3488349007220b4415883d15762c6c57286f10bda0d2c92988e908aa4cbc4cb8e1722cd20f601b845f107a2afe7438b22907b117c41e8e87265920f622f8e2910792a5601b882d17162e545908aeb073a2a545a7845f156638a420c812d22992a564168d0e81630d2401c8651105a20ac30a80d901622a545c68b8b1a1e2d3a54ac82b06922a5455bc1fb0a2e369a54ac82b105a00e41a486510c2a03640588abb0bda1a5454a8b5716362d549d28ae506961d440898abf10512a5632886150d2a20ac41680390692184406c80b1157621d455b928b2c9217b44158a9515862bcc0898abf132228a2561ca950696015c561811315be2bc411c87511a2d2b0e1a58abf132220a431787510a12143cb938b68957f0d2c64b893706d60e3c7e7840108aa0fe40674abb8692194401c882b17322e6c5a88ab9a5161e7c5844ab78dc21bc491287490e8a2d4410482070bb246d2058c0371566329c05886f1146e29bc5914ab394662e545378b20907b2f045dc8ba316621d442f6834b22f627921a4c039105a20ac1a4883d11be5562557c2b5155b44dc775483d859a2aaa1a4c83d079e0d24555c82b0f6334540cf4349907a0f3c4158349105620b42458aab0f622ef2555c0390f3e2e648ce8bb4954f2e349048b9a907b194441e48df89161bc47fe8b9e8dc7044c1d38392800f001c46f405d800e1b8a002c00700ba0012532c05d14c90eb602e83ac954b01747904a9f80ba3e92495c00700ba24aa54dc00700ba496a54bc00700ba371a4a8c00700ba2542241c05d0905163e02e80070b1d1f1e02e80070f8d2a4e003805d1c912a3e02e80071e8d2a2e003805d2d152a1e00391aa8557) (ReplayFast.packedGroup 6 0x249c46585bb043a45841b6842101d502c602180710bda0d2c23d8039006e20b40398f7910562b54058822914862e9c5be8b6b020236f40f48a872d6236dc93d84c519c63ac44ce81b9124e326481f82f30a661c941c285bb083e08741b441b9935e06e2114c47b1ef208a42f6907f05562de4a308b6119321ef46718e77006a11ac39642ab850a28ecb5a898b12860aaa142c1e90bda41fc1a5891b02022a1c63587590b763ac44ce8532845304ac6de86652cfe4a2c33d40b180e600e401b8ad5008601c42f6834b06ba11ec4168f79105602c4a2d8c2b21e2033c28681010ea208a46ce8b7b16fe0a4c18a422980e600e401b8ad5150e2ba471c8af0820317b4743895511d211b44c589ad1c7606e2058c52f00e600e401b8ad5008601c42f6834b105a3de4415874301621d743cc87cd226a581ca698a432aa639744c680df0b2d02c6039803700722b5402180710bda11ec41580b1174e2df45d88dbd150e38e2058c043007220b43a1919d00e3010c23d8039006e20b40398f7910562e5c5cd8ba300e23afc56a8b771b3a2bb45438db709b202c4a2d8943173d02c65cd8b651bba1dcc5cc4071807220ac5cd8073008620b47bc807116ca4b6c2878c9b15da01643d58f0b243e2c22038c03910562e6c32a8d1517321e6455c8b9e808700e4415804316460f1403880b1283647e45cc8e951ca102c601b803900862e8c4158b9b00e62e5c4168f791d7e2ddc05882291316326463b8cb3112102c6039803900862ddc01b8ad5105a3afc5918071078a2e8c4158b9b1ef2516c2898aed173237243a88dd680e300e44158b9b173e4b6c3cc80711731010e01b8073105617b40588043050a5ab41e483cf1fda38ec94981010fb6196457943cf80e600e44168f791056262c4a99481180e10a497d43c98162010c01b882b050a5ab403985ed08f600e44168f7915aa0f246e1898b193231dc688819e879320ac03980370162010c01c8ad5050a5ab42f6847b25261f6c5d38b7d150e180c06c9403085256f2142c073007220b41424101806e0f144158101221e334c5554101a49252fc07e90f3189d01c66698d1500e1010e01c882d00e63de4021810110b9010e0398039006e010c1e286130caa2b54a2d85ed175e2bec71d8e87131629744a984291a6104060398039105a3de40808429136504061e487d900860f14309865510ee500c1bd80d9079e249408043cf8c7e39145bf43c980860f1443b8eb725864c4404095fb096a11547434043807220b40398f790086217401c882d00e63de43ec8ba92b3e2184214925729fa1154a0183f90fea034c1a4c5590f85010e43b83c50bda00e401b882d00e63de4415804317821a5c5538349135a1c74671944503c63b321a4c7d9105600dc5e083491775010e01c882d00e63de442e8877078a17b401c8037105a01cc7bc87d900862dcc5b68697069226b465d8ce3019e11542148ab086931a5c01c882d00e63de4166c9531b75010e43b83c50bda00e441680731ef235c4671898b08aa11944a980cf1802010c49c842902be0fdc33e822b05c635bc16040b18bda00e401b882d00e63de44158b31164a2ca434b80b1059a2c746b8898b12a619dc6d1854b16560c263ec87c2859b1ffc34b85ed0a5e516c5708e3b131632649048e8720fe254c4d787e308da125c33b92b712f615b2058c07310563c345924037806e20b401c80731ef220ac05895588453497c5cd4151a84a2e220a5c82d007201cc7bc882b2ab104d62e088e681633d14039882d00723de44d940ab97e62e32043d01f0d9d01ce04389f7105a00e40558135029609dc058807304525a0c89487ab16c62d949308ae680e7021c7eb80b1026a052c12f82770156021c0398039105a20ac02b8fc502a201c446f924d0916443c08997291b91054632d88790bb635dcb938151081a16c4255874c8163052c13b8135015600e40438879105a01cc75f882b16ea3bbc58f80b106960e6c77e840b00ae361c498893512aa23dc3a8862f16f61424b9380708297021c416803900e6052c7778b05052626ca0a5c1350156021c416803900e63afc415814b170e2e8c5848b23079e4c4c5b2850f059a3a5c7eb805915da3eb46c582311316340494d42cda6262c8c5cc89c70f321d0a0a5c0ab010e21e40398039105a052c9898afd160e2c5ca798dbd1dfa2b7a0a5c135015620b40a58b2116622c74378869b0a1e377495a8c39164d052e0558087105a20ac0a58b95160e0f3c1668e971fae01645758fad01ca08c45368c7b25350b364e3848a8297021c0a58b730d3636f47eb8ae682971bc41a58135015600e4043882d00e63afc28794d922924c5448d898b0eb234040a58bb90eea3f5c1189322829731dc66a89530de21a6c03b8a6d24f607a407380130b8225cc4738090826b02ac01c808700e620b44158b8d17362df48508b291b7a3f5c57940ab810e20b401c80731d7e20ac0558135029608a416683092496262c63b834917362f045878af314da59a406c80cf0852500a1a4c073010e02ac0a58229026a0c2441680391d7e0b34415924b131631dc66a8991126e254c6a083490f56097c5b28b7315ce1a6c536867702260e9c30080dd072213042b7835514390d260398087015620ac0a58da7045204d4184882d00723afc166924b131631dc58b94f31875)) (q (ReplayFast.packedGroup 6 0x20f60b488e30ae920ce0728a9a905b0b7455241a7834e084a415d66914bd200e4c58c771b6e180c26f8a768fef05ec1fc47cb8bfe1ef64ce8574861f0c3c0fa479980ca14acaca430f889e23c2116c30f04591e4e2d688f88207037c07381028f1727a44f39001180629523b7c43f2d0232dc9818d672e724dc475382b511723fd424c80971a691d0e1188d1e8e6b359c1df472ba606359c1df96e88dd7585414c46e381e258a40ac46d581f6196a2f0d37326ee17263d6936e820f4c0c1df963b2dd20f340238657020d0efeb4093030eea1dcc27e84f5190225e41ba885705c63a9a083c0552d0232dc9818bd12e2202bc2e4854924b2151c27b85210036041c0fe8269077e4c3462345c98bc214e42e48d788bc33644b0c85e08cf7015492346658da23a9c35f92f525d21cd2330c6d11d4e1afc15991468cbf175c2a4465b879a384232cc2752c2a1fac3e243bb80aa0f1c87291b2853b14842e8854683ab07340ea815a84ff0a74173829e83a7169c248871303a6056a0e3c659006e2e841dd883513e622844f38c0308c600d4430848d038e09fc1c946598e2e2e1c65388c11c1e3c5232ac7bf16c9194620d8e6713f5192634888ee87e34e4c2e985d907e2006a31fc6ab035518be3ee85748c272824a984597835e111c1be456f83fe40b40aa456d874e30b22a6cc812df114fe370868b1ef1145e4b185328a2701bc4ae450d83be3c4a206c40d0a990026004901c8a0f0f1c9a244eb813a1852262d02d01ad12ae36884f72b3510364b7857486ff03f41e3824f06fd102e8aa9583207a17721ead26315490f4640d82e70ee90f2eb148154879324543bc43c5974a309c578439b891a0b5444a4385963a4a3c59a4315ae922f12142c24107d508a691c83108433550423a414b833a1ff209fc79b21e90406a468bc481630ab44224085873e3292041c27d118901ce09080d680e3241429940439ef659e458a40398492453a01bc073006e010c0418039175e32bc5af4039905a00e40398f7900864d34042812b010601cc01b8043007220b47bc882b0162289c5a88b572e8a17b40388b4d150e0a145368b1b033e03641e58c9906fa35342008b4b1092198450089b1149101c601c8043016220ac5ab8b51144e0214095808300e620b47bc85f900e22c6c114814b16963454324951e816332bc0414071810a196401b8073007201c2042c073008620b401b9397010600e47bc882b1066040404280b1027e28ec5928a6716a504fe657869716ae0c5458d410180e6010c0418ae5195e2bba058c35d010601cc0218039022602140588caf05e6326471940b19cc22d4a042cb97195e2d42041c073008600e44168f79188501c68c380fd043253ea021c07107a204ac416804300e600e44158b8d1ef22a64430885d019e11545c787d90fb64a4c43b945b01061f0c86e971c81071f1415a91c707f212d475c81fd0f8646dc0404071905a010c03980391ef201c459083c5010621dc54c8861019e115421494e907f1020e4168073007220ac5c68f792b5101c6038882d0072010c5c38073171243c4067882b171a3de442e8b8f0fb21f6ca7e91c7172209d443b8083251632541a1853f103d020e021882d10562e3401c80731ef221743ec8b8f0f8a0d745838a090eea1e7c5c54071905a00e4021807310562e347bc8b6312862e44038928b257d01c64168039008601cc7bc882b171a2d8c5c78943172219943c992be808700e401b882d00e63de4415804300e202c45e08baf0202021457d813f2a920164b41808304b2325485c40858cb2198456a8b852a924ad461c8084820301cc01b80b1175e01c40218039105604045b9813f15f6516c97e413f80e600dc5d7882b178217b41a58e3b131631dc7f08b851a2a3e5c5dc4101975e2f04297968325164bf2058c071008611ec01c882d00e63de40588385020217e432a865915ce2bbc50b8228820300e409f80710bda41fc021834b105a01cc7bc891b070a11ec41983c90736200c08b8115133a467429992930b761d646ef81010a1e2774577439b808620b401c80731ef204fc03883c9016220ac1ea839b08162ea45858793180d102e2f6834b21e2033c20588f511d224644ff91c4881717b4416803900e63de4205898b254218ba205c5ed23a10f56021882d007201cc7bc813f069601c42f683c907aa43c406791d11262262c1c8862f0f16368a1eac04300e604fc1a580710bda0f24058882b07aa1d743a8960712aa4a2c49892d507210f560398a3b105a00e47bc834b0bda2e9468a8b670a1e18bc4c58cb31a02254c4aa8845109254a433b919d0ae2108455243c9870a04fc0588071007201cc41586911ea21a5c30a861115de03ec1e48ba5214613f41ba80f1079f0acc04043c98eba581c94596b6870b04fc0218071069600e441680731ef2044c1ce85ed0c5248244c5899112aa24dc3c48390862b0d2c2f6839d025638ec0808d472412262c3a887db1966254c46b413f80e217b401c882d00e63de44158ba70d2e43c4067813f23c2370a09fc07310562e9c0388697148602c42fc80430bda11ec01c882d1ef22bcc1148b6b1a2a516c5d8813f0f9a2174aa994c505571f646b742298d2e08a44c58c99196626bc424951d13c508a61a58697020217b484a903f05e61bac08a834b19c626740dc83850a66) (q (ReplayFast.packedGroup 6 0x23f475f8cdf23822b2e182857494fb1bcc10d4a13806e4ae45d046cd85022b1a32ac7cd0f862e642d192050ee512762ea8412892700dc5d08bf316460e7c5f98b23006e2e842498ba3093a19545cf85d314ea0cdc59d4655893a00dc5d0849317462fcc51b8ac7037a2cec53a85cf082512763668493093a2e7c32a8ac68d9b00dc5d0845517e62c8c38b887b173e1e8456389e913ce300c42f886119d61f7c1a590e12c060e342998a97120a18844aa82230f76099232ac03717422e8c22a8bf316461c5c4f38c0310be218467587df0dc20d2c8709603152e29f4104874b15961d3432994fe893b127440f44938caa284c43984551902124c36687370e95195601b8ba1142632042ec85d50ca929d6237912a942721cc429465588262e7a24eca75225a00dc5d0849d0caa2e7c1858bf316462e8c3dc8b650b9e006c2388a131675308e3e781aa8cab00dc5d083430bb619545844a75893a00dc5d08a750686176c23a4a75806e463c5d0449d806e2e8460c918f093a44b45d1449d806e2e8460c8b9f09360c2c24e845517e62c8c51b8a75067a308c2388b3b037a20d2611c01b0b1a2b2e1a58037174228dc18288610dc21d2c963883516ee27a44f38c771966300c8818e7d2c0643845654a7594ea2e7260cc49d102d304601b87a71741302e01b8ba10f7e1ed45b28d1517312fce5f38b9f10f62fcc3ec885d10be2ffc3708455167610a46058c0f86860f042594c0b88522f9c5cf887b17ca210401b8ba116121efc3d487b516ca2e6c5cc800b0bb6382c68a805704023adc3ba8a3d0e961b741248e8e98131f4c1064bf397ce2e7c43d803717422fcc1a18b09180f1efc5b28bf58bb6205a5f9cbe7173e21ec40c4be78ffe00dc5d08be7231d2fc683b81f697cf00dc5d087bb0f722c244d38b6497cb27dc5d14bcf99a62c225b7ccc309d50de61bc861495b708243298c2f26224e0a209c7b916c90ea689c852b08250a0601b8ba105020ea4584428195b60a0456d803717421ecc5b2803717420e941d58b51008e2bb2588c0470777195c1dd95f295b700dc5d0839f16452b5e1a1972c93732f845a8483d806e1e845d04457833226e2178c457080600dc5d083b115ae27cc4508489069a27a4680836b032633c46bd893b07ca0bc49dc418d88060d344a7894d124e24ec1b583e527720bf40e180c1031a20f256bc0371a5e2e82569c91d06592b4616d8aa487172e6c4f48d0119660d2c1c58acf883e422c1b4438b96a22b3c1308259146e00dc5d087a91612279c6018e9d06962d444f48cb31cfa27c467385f90f421e9c3c28781173e2d9442f88c507d20e2c45588391daa2bb409b929721ad2b3e51b803717421ea458489e718060d2c8e48e9d13d232cc73e8c771bfe2b2c94b87a10f4e2e5c5cf945516c92b2e2fc852b0aea113c0d088fd11aa5cfc42290610af6372c08c4ac7806e20d45d04ac38f362e6255fc03717421ab455f8a2d16452afe01b8ba1157e2e646698b09105e1ea45cd484d8d5a0ec447788350af621344f44abf8fa61ab401b8ba119b6211255dc0371f6d2ae601b87ad1741220e08b838f039217da261c83513ce3074b9f81aa84f70d2c41a89e7180647244f48d0119662554a948e7d07220e3c13d8aeb2e7e472c44185f684f720d44f88ce713d234041a580e5253637bc09c827b09852ade1e680ed02a52ac65c28b83145a2d32555c6e11ef24b748654aa784863eaa54ac6110c2a13dc07a8080950b015414d966b04d2006c540c0f10add29fe67989b3037129de608860d0ef107461a184b3112624940e88e0a83071a7c0c14a6b8c2a184407d84fd2a291a164d789ff1cee1c6c42288490d0a15dc4574a5f979a376457d4a59a022502a514d57b2dfd000600780010a25060e4cb89ff0305116e131845b071923f647e869f0d3628bc10648fd946e2ddc356820c891f27cc45089e71806117483b84888377121c0dd848e875b2ddc35786ad196628dc4aa83ad108d130e35786ad1a0231dc302836d06d6127c10e841f22620ac210dcb771a024a6c01b8ba116ee039463b8a370c0a130c0728c770c061abc3568cb3076e340488182b112b623f40d08a2906d6450410d85ac945303941db8d0118ee180c356860506be255424f821d09d21efc11e46f39a022ddc01b8ba101ca1ecc5cc83b7104e0db484f8c77006e2e841db883513ce300c680803717420edc5bb80e5108228dc3028609104e17a42f5969115aa1ab43578a5906da100420f949114fe0ac458485bb042e28a43dc86f294ab3a742954a299a02039401b8ba1076e0db4118852f0256016443d834305360e3451484550ba612dc8fe8201157929262e985d910f6574c988889303a2081c04c8c5e94530d0c93e4a1380ee0e7c64142f993e622844f48cb305f20684106885f0b1e23b4b7e4197883a065a0dec9e9037a22c45914a11874a117c90d8ca693c70d2c8a144c38696130a4f0cfb91865277697a89c790ae5d0c3ba49b393e226c4b51498d868657124bcc1ef1c4125261268cfa923729bc06c861491bf544444ac45f152522462ff90930a5521e65088a6c90ef06bc3a747058036174c3829532875f008cb144273869a277c1d7803122ee28ca138c27104e60c5c7ab4875806200b430345138a2613a2435d711003521a658e80e515cd20fe060818d02cd) (ReplayFast.packedGroup 6 0x2d445cf841317464bbc59d82f10125104e0108b5108be00dc5d083a501ee2d945bb8a37158e33cc0228b230f66104c3ba8b988a270e041be824f28e9104e01b8ba10f66302c5cc824f161103de5bb841300422d4401b8ba1146e14c45cd83a5107a2e7c07b8ba324e2144c4f489f319e632cc450804510be2c8c5ce87d90bbe1a449638ccd24ae2cea2efc021082603dc5d185db0c9e2d44274874703c612242048f57167516be4898a948a6300dc5d08b771a2a2e64298911e8b5b2ae45cc453196ee104c07b8ba30a6200dc5bb8ba11a2a3e522a6cc0b161114c60108b51006e20bc5c38ba1146e49c428989e719e6300c495885f16461f646298aed265a2654742882704b23bdc6244513806e00844dc8ba082830a0401b8ba1170e28dc0a09215098513a648984ea893b125c4ea441380421b849b5437590321cc440d423386a6102474c8f6f07ca096463e4093ad2a2c8a00cc41915260d2c00c402181262954010421b92ee20d20dec03717421e8478a40878be22552010c1bd173e024c3ec8bf3164628dc0438ba30502284c3e687d10f9e2e645ce849d004208cc1ba8b9b0fe20d2c209820d0436217a209c1890842020468c93fd046214c210dc093037a021c5d18b9f14261f345cc8b9d006e2e84140841304360dd45cd87f108d61fcc00d81b50aea1eec3dc8b0916ca38f468a882f02122ddc5c388630bed0dd60de830d907a2e7a119c0871746284c209821b17e62c8c04981bd173e0a043ec87cd17321f3c3e8847b146e08cc5bb86cd13d232cc73e885f041a0e2c3ec846b105e2392119c07f00fa194c9114021810e2e8c50984130436024c3ec81bd173e1f345cc8b9d093a1f3c3e88717146e1a4401085f90ca61ff48518189005201fc9114029ab160dd2010c0871746284c209821b0412024c0de8b9f173a1f6424e89d70f9e1f4451b8b770d5e083436689e910be21740e4823300424be4258830d005216a43fd882f060a2392010c07d004108ce01b8ba1037a2e7c0438ba31426104c10d83cd0f762c22010c1bd173e1f3c3e88a3716ee1abc0d0884317e62c8c0498281173a1f6424e89d713d23404274836b0bfa2ddc5f98b23050234041b580df01b20da41048093146e25541d682330b5a09dc25e875705a22e6c0109333298240b2274cbf306962c8a10dc093037a2e7c5ce87d90f9a12744eb87cf0fa2086c576809317e62c8c34887390a9a144c96382b527fa0fec2d792052679104e5f98b23012606f45cf80871746284c5ce87d90f9a2e6424e89d70f9e1f44209869109d22bb42a68513258e1b2c36382b527fa0fec1ba85af240a0614b2b87790146080498f8ea08a272bb41408037174228dc5bb8ed51c6e37bc4f485e90de631dc65986091cfa144a2a6c691006e2e845f98b2308024a4442444e9882600dc5d08093037a2e7c0438ba314262e743ec87cd173212744eb820909d24be42c387b90e9a19745b244e9896e12d418683cd23d64c7c9fe85af0a61104e04981bd173e021c5d18a13173a1f6424e89d70a9a086c10487490e9612dc25a865d0b520f342ef807f23d5086e01b8ba117e62c8c0de8b9f0f9a2e643e787d1146e2bb42098b771daa38dc4f48c771966340410d8a7d1cfa17a4b48806f108625742748608882706f45cf8037174231e420949d7806e2e8453a87a10fe22e6a2a6c0930fb2127497c8087174606f45cf8a130f9a2e645f98b23006e2e843dc87a116ca2e6c68a882f0baa5c644eb449d97fe2cea043c03717422fcc5918873093a0824576808710b210042178b3b069a479c7e88b76810f21cc043449d90e606f45f9849d24524b3224ec87301261f6424e86cf08820cf477884b6893b21cc0de8b9f006e2e842a6849d0e95284e0de8b9f006e2e845f98b23146e0a043dd87b90f42463c5848b65173620bc68a8b871d7e2ddc1a589d7106a082432e80551c7a0f3472b89e713f604240da8c030842107c8a184c293af2ddc75f8281006e2e8451b932d04f506f643d8bf3164600dc5d081bd16ca515458483b513ae1a443d48c0b17362ddc5098be52b0e3b546f74be5812629563ec8cb8942720bc75f49d7837a2d942ed887b28aa2c2404987d9006e2e843d48b9b1c16080465c874a92ef00dc1cf8ba08cab21ec628854c837b06f45ce45c58686358a249cfcf22d6042c059432f869647220dec093006e2e843f387a71735024e0498b9f23fa2c2443d8037180e2e82049cbe517e62c8c51b8b9d0d9a27a40de8cb31a022cec197910301250cbe1408189084221244238e7d03361f345bb8371173208c43bc925723e1024e5ce865509262fcc5918a370d9a27a44f789e7037a32cc4eb8c0316763d5c04987c30f8a0aec17a8029109210041fc832b85760ad4197801b0aaa4a0c6304029946e1f3c1068d010e2e1a4442187fd060a2fcc59185750b1a1f7400d88e500524a743238aec85eb00dc74e8ba0812732cc01b8ba10ffe11ec38b884501261f743ef8a13006e2e845f98b23146e29540d04093806e2e8451b885d10be309c106832b12ee024c17a85c4984f00dc5d087ff14271ab45bb85938f72284c8c7432b83920684106852b123e164c3dd832a942734545b24655973a2fcc59189f7174600dc5d086cd142627a4659910313ce32243ff8655108e211421087b9231e2d944178d15170e))))) (q (q (q (ReplayFast.packedGroup 6 0x2e8c0028ad504b62122140c037174200a45a883a5050200a45a88037174200145cb8459106a27a44f389f113e626cc60189b11142393467184050289121622c888d090a238c10682cb220910163ec802916a211640028b97146e07c4862848d0e461014203831d05ee16e42de881b173d05166758353028a0034322428185022e8c0148b51006e2e840028b970ae610042df457388b2486c7c5428180522d4422c8037174200145cb82810a8b102490e88608a5b47ec70244e38cae410a26fc9590ae9096e0958037174200145bb802916a228dc1408dc5106a106c20e89e918ee32cc42287d30562232c12d86012bea182212dcb2302560a0401b8ba10f5a00145cb802916a220d44f48cb3108a2aec58483c7083628dc20e87d300de25ec15888cb034227c44d88c771082136427184df16ca19cc02a81e30ae6085400680e90a5a192c12d851b0a8915ce65988450fa620e43b18a7b1bdd0e2e07e93b2865715cc273430d90ae10044cd42f590ae05061fb82b51d4d04de1a885ba805300a45ce410f8dde5cec42e4029800a00dc1868ba317420a040148b9b106a27a4659810f164601dc59d8141108e10043668ad5026e164c5cf87e713ce300c3e187c506560bd41a591c922f2261a0a0c005061a1b3456a8137021e2c8c5d1803717420a040148b9b106a27a403b8b3b0b262e7c3f3925719661f0c0a091591732345486e863e8283043c591830d174600dc0028ba1050200a45cd838b106a27a403b8b3b0b262e7c3f387c313ce300c3668ad5026e1f1417a832b1aa6210c5cb866519663cc44f889b11a0228dc158820d154a24140a08575130e163468184551f6a078c70c81e1047208d408482651bfd05060028029173605044ce46cd8cca043c591830d174600dc0028ba1050220d44f48b9719663cc44f889b113ce300c51b89b3108a212482b82dd041a0cbc2ba466580522e6c1868ba3006e00145d08281106a27a44f889b119662e5c35488450aee050438d4593861a2e8c01b800517420a0441a89e919662e5c88d80050b262e5c377830d1746043c591803717420a0441a89e91966440c8ea8f31146e08345654593800a2e5c7958037000a0c345d18ba1050220d44ce810f164627a46599103172e3cc44f889b1146e164c2de820d0d521c6a2c9c005172e47543de438b80522e6c417838a8b233cac2ba438b800a1c32186c665006e2e845cf8593071600dc5d0810f164600a41cf883513ce27c44d8830d170e00145cb8eb1191227a463b8a99167610bc23d8b771b9241f442b86910f721642332c38b15323b6459d45dfa37a06fa1c5c0051ef20c3678a802980522e8c1c58ed906190e2e01b8ba1158630445b28e2b173900a60878b2300522cec03b89e90d9900a601b8ba1158620f45cf838b16ee34542ef885f08aa2e7409b877309ea13f40148175265518fe3ba881b0686094a2efc037174200143ec87a9173a2c241a183ad8f86437440d438b806e2e8414088350efa043c591847b0715043e08783ac8b5b042c459442388d637aa209c2dd128225d44e2842300d606640ca84130fad14c6214838106fa0f0412a44138c12138c339410f973a2f9c5cf87e70efa104c5d18005021e2cec4178f7905e253f422a91ed1802148e19587c2882747cc5f38b9e875b00dc5d08b9b0f361ea45e78b9885f31b4c332413785f2115442a813685e300145cb8ce3170d04de09b8b9b16760bc45cc80370f362e8217cc137173600dc5d08ac3004a0bc459d8ed72982068c83d802885e30be45d182f1064f19841248f5d2b310bc617c8ba316460bc439a8b5085f300dc5d08281190601dc5918137173600dc5d08c0b0f36555c58492ed173104de002813708aa21840a0c82f1ef104de09b8ba3006e00140a08b3b000a2e5c65d81bd905e2e1a0a0cf57057a489c3f391f5110904de01b8ba1000a2e5c3be8a37050220d408789e9167632cc7ab8ed729fa3cac3ec87e708021bb442f8b9f108e212423587cf0fa218fa087c35308ca0a0401b8ba1000a2e5c51b8a9901aa20d437786ed13ce300c8e48a83130d024e15a86ce804307940878136800b00840de80048043001401b8ba100422c8c0498b990f762f3a049c03717421eb4002402180422d4401b8ba10762024c17c8005170e20d44f48c7713e622848ed89e7180605045d182f116761c5c85388ad24220c9c2b585ad23c609744ee8b08864f024c01b8ba100422d440028b87076220d44f48d0113e6228417c834b19e2279c60188ad214e31dc8ed8717146e083447681f5091a478c1914141800a0be4140802116a200dc5d08093170e20d44f988a1064e27a46598eaf2e7a050217cc02124e1023e1568e34800b2e7c0028b23011e5a545d1408f80422d4422f803717420e94049883513e622844f38c0313d232cc2fc8717146e485442f8ca719d60eb420d808f0c3a3ac4b9f814105f2071e1808a44811f00845a880371742024c2fc83a5106a27a465989f31142117c90a83ad083633ac6538717146e2e1c0e38abf034208344d1891f0dfa023c29143ad8912211c243884924c623f4446400580422d445cf82f1167600149778ba2800b00845a88419069600dc5d083a5012617e441a8a2d13f627a435786ad1a0240e44fe85fd05b600141d640f78c76488a049c0f716ca00dc5d087b90042) (ReplayFast.packedGroup 6 0x23f2401c5ed10051d96374882a83f7117c0fd40038006222a197c39f065d09ce201827283a30f040e844a38cae1d92057c4a3015d166634d8598980f210487e49d9aba227625f9c0db019d2fa643d8eba821b17ac0864be7a1ea15025f2d6cd12ed2f56a7289b897a75b4c067421f843e15fa1b2c64f06c90e8eada966e80430e8c0104103805a040a539d1751f5d120e0168482806300c45394bd180fe4a9250ec03114391b5632b86d487330e6481c4bcf8c7a48b25e6c7ed21492f262c08d268c6f193c31b41438782050a5e2cbe913a92efe36890e8895b12b44bc4bb7aace25da5d6d5dd10752e8eb5d8a12974330545094b9facce1ce25ced56513452e6e9ff854097333b2c4bb436786ce284a5cbd2331371019e03389e097272f644bb4b8797b620ea5c1c4d120152dde7bd8a3696e313bc89e46878d0e0012345c68b00091a3e347800496cb27542bf8b5d8f46268a52cc81b102e0cec440483dac5220f209fc13f106a0eac5794255810203cc9e193d704a900de01b8a5894bf00dc52f4513806e144a558c0371561040601b810096a300dc5ea4043806e010a2f0c0370bc12d1e01b963a967700dc9b94083806e020a597c03728a109f601b827c94cb00dc5324089806e0222591c0371eb12c5601b9516961300dc6e94af9806e5ba2576c0372dc91ebe01b87ae95ab00dc6da4ac7806e5a7a561c03728152afe01b9030957700dca704ab9806e546a559c0372a552a5601b8ee2952700dc9d74a89806e2f4a541c037278129f601b93da914700dc4514a7b806e4f12531c03726e1293e01b8a88948b00dc6b24663806e198a1eec03707b921fe01b887e946f00dc58a4a13806e2eb24f0c037149d275e01b8b5c910b00dc4424667806e199a1ecc03707b10f5e01b83d687b700dc1ed49d5806e2f2243ec03710f9220601b8880937300dc5e649a3806e2dc2335c0370cd525e601b8b928cd300dc334466d806e19b24bbc037170520ee01b8b2e906300dc57c4809806e20c22bfc037177d150601b8bb6846700dc5e8421584825102090c037175a11ec65386e10dca001409087d92ac61504a8b4121806e11ec5d68bcd170625d465386e5000a1bbc37686e10d4a293c4bb89ff13f2280c4c18927126631944508809168e545c22c840912f208cc0af868f0d1204842ad8e4b042a02040c4857f0aea0bf413e83e48aff238c41d81690182180a119c037168e09f41f34121806e2d1c22c8bcd08f633143478c9d0d12156c725808101e615fc09096290036218c239823292f300dc5e68b47081211645d686e508f62cbc5ea82a49013268c7ab8c3312f2202472581b107f1202661989791c9606c440449a393c23ee472589790d1e156cac99239101125e6ae18104901333141888c9d1012006a4bbc037175a1b9400286e1179a2e0c3528ccd2302033a4bac03726e6329a4aecf29133a14aa4acc0371f31250659886971649247e3cd8af0922710744bc48fd8fa64c8494089ad21c513ae04e84eb208a185a47cc79b16ad23963d98b4a91a7494459348cf8ea61d54531488780aa19749224863806e4c1cb868b5c8e1f00dc5c98b470e1e2be23c5d4f510c502ae4f4877d06961e2c055895490c700dc5b8879d176d21565fc881a86e30ab41b845238a461f1241ec0ed01ad20260ef81db0d1e56ec06b47fb806e43fa3dec6010c06038c5394739806e2f12398cfbf0b120e2c94a934724724b4a271c79b0f4e2c9c2718b1c8de72ccc58c8b49145a033a373c35322f6367a366c0371b862e4a332c22b0dcd18fe02d91a68c5338b457845c7969e38ec57245b59c5a2e222d4cb8f1c762bd22c9cb4d0d262d4a2c6c5b50b521d1a213cab3169d0ec62f696930c5106c60d88452873716dc00d43719dd2211c592841916a50bc679a80808503424c3e54163869a058c4749674805f00b40178370819f033c5a3425b9d4e16ba10dc33f05d906f6106925c810f3454035c7c321ba205a014c88706a2021a002c037174206f45cd879b00520014938885e800b00145cb825b0dd200dc5d0802916a201ac591821b13ce3ca40de8b9b1c1e4a5c29988d30a56247447c89f31142300c4f48d010762216c3ed834b251227946168cf104c20cb411e848d06da07c4756425b80524daa0dec02924e200145cb8ce30379086e01b821b1741035673b8f8d034101ae0149271000a2e5c0148b511e52096c576828110c2217c67580d500d62e8a06ac02916a200145cb81f1006e2e841de8a37106a487406a89f113e6106c4d888a1091a0bdc4cc82d59c5e3c12035c02916a200145cb81f1006e2e841de835d108220d44f889f319ce26c4450848d09120bdc2c782d5123a25044ba842700d606640ce8723101235142e3425b85022cec1ae803717420014014812b24e2096c420843505e2549c1c58f9485e300dc5d0802916a20e941408005172e28dc5bb8be113ce27cc60188a11e52329c657885f19d60bc42a68def0d4e1c64351839b142115362a688c7018603a40cc92ac8187030c841454d919e14ac756830107250bc641382f0880b37bc70182f18bd6191212dc037174200a45a883a524e20d740028b97146e2e8c178854d16ee2b545f0929f01aa2afc4b0825b1092106c2028ca68a9b00a493882f105022cec9a18fbf0b1248e41c5854c880b2664b9e8aa484b7)) (q (ReplayFast.packedGroup 6 0x10c1ce8bff10ba2c6425786e5096238c474b9629020a03c406b44b1873e2e6c3cd90f688872d446b384430da636ba221cb511ace215c2218dae83e74b1c19e92c717fe217c58c8455085612c20c5c043073e0e745a88b9903165bcc0f98b3101db1ee45ce8805073a010c02a839f16a20e5c5c38bad1b5e20bc7f18aa71a92080c590877309de2adc076935924121b140d94805a11e20bc5908bad100a44b47f18d490ee62c94257885709b21a44a81871a9b5f5bcc1cf839d00862d443dc8bad173a3f8c4ed41f3873e07cc592818b095136ae4798eb10ae912a61ce8b510412010c1cf96f3072e1ee45ce865d170e24b45d643af841219746238e3d075e173c6c241f380860e7c0c596f317320e745a883970e2e1a943d68849173627fc4c18c990f722e745c3882f164212bc697822083172e64021839f073a04ac5a8847b072e0d0c254972d164a30cc59886a5109228044d890571b4e12bc0c58b1903e612c461281e30e4616e440d83171c162e746d4c7a7165107ce021839f16a20e7453a84711a8a36a45ce418b909227e47958a0113623194232835317fe3acc1f287d905fa206c29585b911d61c8c0c581f298670d0cb968b2510e23b6463090f1163112a61cf8b5109522cc46408b5110e2010c1a1922118e616145ce87b30ee62e6a254cb99073e30cc592804316a20d0c1ce83970d4a212450089b11b4e12bc6d58b9d105e0c5c2e58925014e12a46c24dab873e36a63d390f69b4f21746dc871a9867010c5a88c3310f61154a16885e9b2b11ac23687909af311546bc4d8f822e045453242ab8de217b44dc885d0556554a6c5c79d0afd2ad64dc89a313aa284c59d8ab496e305e496881b301da158c002492d80aa311c4968aa701a214745b84d3d9a7a5bca6c4ccff0035361632580551b0636140ae801b075e06b431a4d8782e61a226c2c11f1b07192c4964d8180aa4a9a2e7c0550b9e197462385a71e2d35fe2b086869afb338c65d845516324be42584d7b88aa119425892f9019d35e638b8b829aef006c70587ef14b241ec2ee4d71810205e43444d6f8f9e08326b5cd111ad315846b2c7010d0d357e91180fb07293576215842d2445353e2ad86868cab21ec640842f2e6217649e893d5280a19526a5c9f716a1056e0ad917d0e91352622189da875f39bc1d74d478ac21f0a18bc3e906860c5c2e587ed023535161a180a70ba24ef42e54d4383fa382a6a0d56d00862d44619958911ba14341f44d3f82f2001269ec7b917392ade02a84ef156e0a1a697c055154e3f8c26c871720663df408485090a8636446979617010257c455b4d2f8e2e3c7228bc5ed241226748e0923719c2145a3d2c7a50f4228da5bbc6b518f10ed61ae83b516ed0e76ab6883b073a20c2695ca7507f1349e35c86869a4b0414344430b86160c641ba4aa39c622a8a691c6f129b101ee03f807b0db9345e39d88189a231adc35d80808b67151c2d992449a1f080470545c590f61712685c6b70d76454c43d8ebb104229d4a894d0982fe1c0c3444d078ba61c043a54cff82fe0fe267ec3db096933e60bc963f020933de35c8d1c85c30b8419a8eea99eb53ac00d4cdb90f60d0c1008d631d41336698885d92a6533460b9868a89ab135469e4cc98dc21a22662d2870f2d330e20180ce82c334541a181610ee5330633b90230e39093e1be8381049e0f7265fc4ef13b62ade1018ab697072cec43047ef8fde09ac19c879710362e0c3b94313a96a206418c831307ed1a06340810510ae3b9497a45a39d2e168c0bc81051c8e1dccb6c85890d0d168e344868f0d8a1b0c72385672ce202042d18cb7867e206a654cabb10bd329642888530d864bd260ccd1520f638c497c8775194a11c42378e0b250e4edc2d28c191d5532963ba8f1f1c62184c1fc817523f131f63628c7c993b0df41bd8c9b8c3619924aecc1d12b932563728684991757a40e54c7d8d860202332c3fd0622199263acf2918df33ac2ba4c6d814619945394c678e161c2400d4c6190a621443618c8098bf1a1ca0b800498bb3f2c74494a50d1131667e5858121b650ac34495991ece068c7494c5790762d446e04c518cae33da627d6ed21022c4a625cb951372306c5c24afd8f762bf2624cb1f1a2a31063dc8b1c859b1a6c2f382cc986755b42678042985740b400d4c27906a20ea608c5e7232e3fca1d0c3a5074228da542c3cd097606b40ab423f91ba148402a85db24b20cfc542823f103603c42b78e0a9817081435d87469117208c44548038de2200a3b2c5e50ec9000e1a7800292271aac48942578dd2095a24fc825093d1c569cd85408a473d5c291470d98a62c42337c66f0e291b6e33786da8dbb19bc36e46d78cde1b5a0c3c66f030d061633781848acb19bc2b245698cde15a2346c66f0e19001634680048d131a2400248fda86a0012082c105000905de0bb80048cff19fc002455d8aba001235ec6bd00091b0636080048d8b1b1400246838d0600120b9c17300091a06340800482f305e4002417f82fe001235fc6bf0009155e2ab80048d871b0c002470b8e160012381c70300091c0638080048dff1bfc00246bb8d76001235cc6b900091ade35b80048d6b1ad400245618ac20012384c7090009154e2a980048ac7158c002455b8ab60012467c7ff0465222e41288ce81231a6c048482b8d52) (q (ReplayFast.packedGroup 6 0x3b404f839d00862d441cb80b5105e24b459d40b59a2a3f8c4ea8055072e15fc3ed8bff019e217c22a81d3142621f459d86e50c9607541018287010202d42ad94b683ab12d4216854283a734547f180550412197479e89cb010246742e78d8512f102be04f89d5015e20bc6a540af813e01244dc839d008603b402a8b51072e074c104865d1c7a395c0ed81dd03aa1a44b3287470baa0d8c54480af2c9a020436a8b990d362a645b880ce86c703b41ce809f009226e44ea804316a20e5c4968d150afe2e6434d90131396033a0eac0ed073a074c021839716a2027c02489b913aa07543e68541125a352a0eac09f12f201244ea8b5110ba1f643ed857f1532033c155871e83a7027c4bc8049137227541ce804301da01545a8839714260d8c32b8d1517362a243e6971103a60754155885d0fb21c7c59141d58d221a5c697868903aa006a1b1c09f142625e402489b913aa20ec1ce812b16a211ec5cc85e50d4a2a1c30196b106c607e4710404996a2129c6408857013e2d441ce87af00910bcea1c873880932e646c18b9b16a2129c04f8043073a03b422089d5072e0bcc6c18049105e027c544404996a2010c25386c501020cf46c18c81073a03b42208055013e0e5c59d81012b8e012459186751b6750e42f1404980aa5c44697961b0036012461242f38d22284c37286d71286080c0d7857f1de620bc084897910060bca6c1cb51094e320404f8043073a03b42208a1313aa04ac23d83971fc602040c4820310ae1a4436281af0dca311c779864b021225e41798c9903f2536a33ad6152c09150e32580551b66360a253c07f00fa03b44ed8b510cea150c03f8043073a03b402a83971b7e129c42b454396a2027c021839d01da110450989d50d221b4436185870b121b942a18d4b928615fa5e4c7730a81150e04f8a130dca2e641ce804300aa20bc3b9854312f22e6c28488031ef92e7665d80ce8ceb21443618675013e2d44021839d01da1104439cb9d142519d677f8b50888321cc33a97312e32175464040ed813e03b42208d4b14250076697855b2582001434381d900392e7687880ce888303b404f844112ee0e745a887af820e1ce2281cc9911c1110604f89d5173a03b44d184db0882040404f8b511346136c36186c5010234bc2f180cf0a062ffa2f1c2b527fa29d434195048a07027c4d184db0d861b1404085f90fb21f0c3e293c705c61de43d744db8dca179c3498df7135e26b44c189530c0219dc42e863709c2136c2cd8f8488832e74076804316a204042fc871714c634bc2f18857190211042ad858b25822f2474b8502928b158453a44258d4e1a8c2128331128936be4d187a313a92e7604f8b64913717d444d85ba81db027c1ce804301da2e743ec8daf062936d623296209b5f2be46bec7c30ee64f1c6bbcd471ad73d049634d478ca618547a08e08900b20146a2ce9b0d0d2e7604f839d16a203b44d189d500860e5c3d18b9d02013506121826905312e762bf8bff019e272c5ce885c9a7b090c611c2692bfd2e763788aa7905e25e24fac33d08560ad4b3b49cb8412110c53a89cb085659324e5c2091a221c842ad92f916e20202390d44d00361c0c34344438ac24ff46b540ed96a2027c41d89b914260e7423d80ed08851c7e6a98f570f8615842b1855b14ea006c97c87f68c5f1f7c3174637860a3cac317885c895312a438f885d135a1f7c3ee8cb3220621147958c2289533cc435590c2888727544bc89a30f460e7e417857e83f30c14795885d0fba1cb20c5ce311d2e03c40fc40ed93aa268c2e189e102561ba40c5839f01da1c821cfc6e9031626b46598cdf1d62440c1828da30aea2004782820c8317417c70f8f3081db337c75883050e59027e2218b9d154e272c221839f09522c64076863703161004021839d16a20e5c1a18d3d14ea3094705801b1aee09ac8e789f5013d34f6021863716a2110c3f68dd103020402697c7f11a8d30ce370868693970e5c5a88043073a062c2008ad7088634f2251c4a30f85110e1cf80430c6e0e745a883970236110c592892d1759110e5a88043073a18dc08d839f1396110c5cc49cb873e0e740218637105e2c84b7a8b5102365bcc0768b31143e04ac23d83970bca1a943d68a870d0a2e6c6db8c991a5d12a61cf863708ca20bc59084a919c62c92254c9cb095124b6104865d12592a9e3dc96f2939718dc5a8839d073e010c0c58401072e0d0cb968b25105e39d208dc11b014a3512221cd15175903b65a88043073a062c200839f072e03b46198b2c81db110c3ff839f16a2010c1ce80ed173119d643995c510b20cf43674637873e2e1c1cf8b29031610041ce804316a20e5c1a187a70f362e745cd8055062e3f8c2e586351036080c2eb80808827125c4e5852b0d4a39b416e84130fae445c271c72d1c5d12c63e192570947156c04041f39cae07740ed86370102128c057964c8387070c2ba8a9702ca19d441b88e8831707cc3ec818b00860e7c1ce8b51072e12c47188e9701e2138c5948d151e822e7498e87730f722c9427e8b2d01020d0c101882f1afa2c82258c39f073a010c5a88b9b175a1ecc3cd834310362e7459485d1023507ce0c5839f073a010c5a88397096207cc5cd8bad0f6635045ce41f38ca608247188e9701e207cc30a44b18962062a402ce311d2e3492258c39f164a) (ReplayFast.packedGroup 6 0x4cbca0089e913ce27c44f9893b1806339c4508cab1e4633ac9f193bf16a62cf437b80171f9e0d4c7598987018e40040594447a65e21da1d1c097064e4c14442804122fe10d43688445088e156c62f8687000a186430a81d90b0a19ac6b98c6726322cba193c041086a4cbc8bf840104161b5404b8327177e20d44f389f3180622840a88f2319c6083c87d8aea864f082c020843522fe1b442228097064e0e2e41795b2864f4cbc33588770427084c30a409780820c9cb4a804122fe1b442228af88083025c1c5804101fa0e8c1c0861f260a082c42b86c9110a5c3c973409790ae56d4753809713a104965718e3b1671025e020809710ad0106092820b14ee03f4330838b24d2335c30f8b990d7e2e6c020887697371154920932e973329dcaf9812496e3482442e86e5171129160028fcb0d111986364864f0c29157e2f688770de233a2283c86d0d7d084e62f8c5d0c21049642b8ea72b6a082c2838857024a1b24ada86bf041629149978cab030f2d9c3d98ba4824b215c5b88097824a198404e84bd0d924c1444295b50d7e082c36a8097105e4cbc41a89e713e2300c67393bf19564cbc5778b3d27c62e9c675835309250496330809d0d921afc3468ea70da64c14442855f042656d404b812508e6061c0f0455faac61f0c3e2855f055e006a5b8c8572b6a3a9c1058a770a0f03f4283847493a30e0412289d0948b56d43688ea705f2291253bc8570daa082c36486bf0d2220d44f889b117521b94abf49d193a20e02522d3cd13a3092c59748e5971e503c743455d8aba3592436c86d171d22d67a18b4490ef32ac7438b888e5f30cca0a45438dca52ea222d17f086a13f41e4c3c90c310f9e5b780808417150c4e885430d92082c42b8327888a111c1b2420b8e724c142a18abb0d920f9c193872f01fe215c21a917f122a082c4bc8e870b1b156c62f420b8c7618445b790db0f8620bc6cc943704161632397c6c9044a25e47438ffb0c321cbc86d86868a87150c1f3c9d71fca284c1f3887701fa284c68e8ce5019e3f044bc43e795761ce47f28a1313ae1b5441883e710ef260435f40978cc24c144278ea72b62228c04b8b2e87cf3474acc885704fa033c20090c5129a24ec1f3898102be156c0024327ab6a1ce442b83a3064e10d48bf891514ee2dba407c5570139141e22285068f5f0e94338476796760e9410746d590c619544e893470e1a335c36a83a512e91b564eb867191ca2d5232ac3a129ae275a2e7c9d10a87221498245278412194c61741c9839249fa191c40125ea121c244856b03d60c8a281c5030d2a001434485812675140e30a86190e5e160434344bb8ee63d0427e8ea7270d129e0408ea70c2a06b442b439dabbe0f9c59c436399561afc1b1839d1902218442f8ce30dc21a1c2ad8fbb2795110627695f087df2db43dc8bc2873b32ac1c3c6bf10ad0e0e80e836f905e08ca1b1c6bf110a21421a3c0812a6e0df43348876862f1adc6889311068219c425d4309a6020272179cd9718be0e0a110c55b0f9104062918c0081db13c41a1892510f6206c41785d70b0e2aca04fc4291a5e02266a98a751b1101260f98f570209010e3ec89d5062a1f6c38f857e8047027c024839d00862d4407681010112027c0118b3b1c0d04060248b51008602241a1881b21ba1f0c08041d39ba21f0a0c7ca87044102260c78023013e25e4024883b06960e740218b51072e515456b80890d22344435a82eb05ca2e642f281d32d821ce43e487c5278e29143bd854083a713643bd8aec81132d44024804323fa027c5a88049072e010c1ce8ad70412063c267865503a64be49e8845510f651543ec831910ce006c37081d70e9240943458089278e0bcc5228bc885e71f6404f8b5100920e5c021839d15ae08240c784cf0caa26e441d81d325f2033c03b89bf28aa268c011897906960bcc2bf87e702010bce2879577070e1e320e9c87b0d6e4d546838a74831f027c5a88049031e26e41468100831f008c5a8809f073a04ac23d818f019e0bcc4bc850303a50bce024809f073a010c5a8839715ae133c1f782f314e9074e4bc86f114261a5c79581b8831f027c011816ba08225e2011c16b00862d44024809f073a0e5c080882f0afe063c0118b9b03171e744d140238c8e133c43d8209105e0d0c492818b0a9e2fa4ab193f52e060d1c31c8a850046149a0c7c09f16a2010c1ce804902d604040e9818e83e7158c3e1418f8686063c40d41d394261f64ab187e917fe07f408f80cf14ea32e40f08e5502fd063e1a190dd031e17340e980cf06122ffa0e9c34314ea1f0cab1880f2c5d063e86e9583101e1f0a0b5c04316a2012404f839d01db046c18b83e92c2a1f1439c40b59fc6345404082031b0902be32b86d5105e015410481f31c790126080809f009226e41ce804301da01545a88397015e1b8405a869102d634545cc86a50d36284c4e582090cba38f49d4868882d702d434880af0dc2027c1ce804301da2d44544882f12f22cec3788e3d26b21a2205ac0af0dc2027c02489b913aa03b441d89e1073a010c13b8b51072e02d45cd8a890f9a20bc4bc8b3b0de21be437d82090cba38f4623810926b20c1406c85750a6624140b589770d6a1a220b5c8e3108a27fc4998927130627e41a585e51cb6181c41b954b0ece22d482c836f031e05aa05ac0af0092)))) (q (q (ReplayFast.packedGroup 6 0x34c00a8f4d1745034e020801501e20c3435f807901a6215c0a08ea308921b843858c670e125054ab185dd10a91126751868903465424040414196a220d44f4893b02823e2c1c5cb410f4e2cd2186c0791a2a01e4186838b0dca2174224838b0a860c32224c1d90fb23cfc97a4137869e04da1c5c0f1002a2e8a186c38b00f201045a886bf10ae4bd427e834b0619111e59484378f4e2c721c5c079008203c46d4910081e3010400a8b5100f2034c3ba823101e206b40a68c4505f33d3459e41ad80f238c43ba907b1a2a010497a88571d4e0be47a082e705c620bc3098a731d5622dcb6e40f180f2034c3b9907b0082005459280f116321164655814d9c621dd483d8d150d7e215ca8a82eb088a068c253970f0fce1a24318816d0f2d03c603c8d15002a010497a88571d4e1b4c305860f1e822b341eb863e81a7005403c88851ab6489c5a1845906c62ea204bc5ab0ac901e604b801500f2284c7a680f1029a01e44eb8097019e116439b86bf202a13b431e861504262efc34480d30fea39341598cbc829b01e44eb8097019e00540a64079802a025c03c81ad1e461b944178bf687071e6c5a041ad835a025c7e441ad81e201e435f901509da18f430a809704262efc417868901a61fd415987c50fb22ffc5f94079808200545a8809701e214bc41a89e913ce34046448383074621dc5b88c63280e01e418181ad16662d3c1a68469153a17b467089550a661d444b184ca835b0c0c42d89531f1617fc59c8a9d0bda33848ab800f035a145a1c1c041002a2d4441a89e9012e24ec35f81411e4507262b1844082831b84257820f28f61a2422c95e2812f03c400a8097142607245df92f502820ccc37281d990c2115417a41c9802a025c28341418e72025e04b838b0dca03c40e48bbf25ea18f40208cab08aa52ec0a0838303b10fce3cd90ea8717005407881c9177e4bd431e8ba9244e221425382b524ae29ccab141c98716025a014cb8f0606216c64489530bda3c640e48c1d0a66258c00792370f0e2ecc52391570051003e00784c7111d0e2e00a804116a220d44f3887716e20c0c42d8c8913d252bc03394df188617b478c81c922ae307404a89d3244e22143ff87e5035b1d44014409781e2005402086bf06660e0c0d6863d202a025c30a41ad802a03c419981ad29750cce35f9227110a215c2c692f4835b1afc0208857086e4bd427b8aaa81e303c40d68541134620bc6c541ad871603c20a7c0cf029b2cec7c540f1829a03c400a844680f301e45a9414d86661afc07880150082215c20081ad08923a4c17282eb0646186430880d90cd605340a782a1209e393c0678b1916a2321a199c73901e21afc199861921b61cba199c041002a2d4435f82130c1a505435f84af28f60d3418640f181e20fcc199450792ea275a1f9c6bf1d4e10dc00a887708aa0502199c50701e32be400a80410666215c97a843901e10e6e509898113ad03c62c6868d0b1a21dc5b884550fb23d5c1a480f10c2a186433590db0b0a3f740c082bb07e614a406b85b7185503c67ab80f10cd6069c34a91651faa18440f090db0b0a3f740c082bb0a520e6a2c6c55b000a0126024817f2ac50cce00a83328a0709a43cb450182f2291430c861101f619aa1d1cb210de244821cec61109ee4bda0d6c1ad034602ce30c90db000900563648d9301660054364971f0706194c3648041136e314430880fb010213b442b82eb01e23a4c119867b168d0e0e62892f6816702cc00a86530d921854977804110de03ecb8a8e9326722062191d0db0f91096e37f8225a1be1a1a059c0150ca61b245358af8802b1b2400a864f016621bc2ed915f0e9e06a451c40b3802a193c02080230d92096c4eb89d5064625e411280b3019e404c1cf432390760d2c418864f0d9226544988d011ff603640598cc306d5096e00a86c90706005468a80412802279c60180150c9e1b240ec88b50f5a34da0ecc6150167215c0d684372556096a04bc695148900563648d930d92010404b8abb002a089431d80b30c22076485184fd0e72215c1d184a683b3184406c804113aa20c44eb89e10046215c20081ad18ae45942ff8ceb1a0214044a683231d450056020883b069620c44eb86c912f222b44988e8712761ce442b8401002a033c1f295611c99025e364809703b20e74112863b0c222be442b90a309fa06b404083a385ca1f24a1c8564873b076404b86c915f2215c2008041004620d44f4893b073a41ec97a439d9cf24cbc6ab8e870fb241a459c41d9812e1b2457c886d044a18ec30884fd074606b4a8a409780821b2404b8857002a3c8c6ab86e10fb21a243e281a305ca112204bc041004602cc41a89e91276279c36483a308020054997885103b2057c04b839c888b06b40d18a450c310e8e364885683b31a24522933a802b1b2497a8503002902ce36482250dfe1a54344409798062cac57a8113297a580a03cc45916790106020917f0da202cc9a18097086a4cbc1d19305110a21dc368855b0d0e00140ec80788747010421a932f22fe1b440599343012e21dc020917f0da202cc07e8445086a173c1d1861918b212ae7e4868687471b44109858d0c290c9e22c8b4484172d4c41a8dcf0b8d02ce020917f086a0c9c9828097110a02cc5df84ab088e156a059d305012e22143ff8041086a100410586d50746) (ReplayFast.packedGroup 6 0x14a42bf875125de033c20185d50bce5cd4474882929321b9c15b816311ee24f464b826315060f941758e8102ca046485d8c5511a90bae3788d2310ce268c3ec8bf481571ce4049c0790126175405582e5ad2a21bc977885310a20b9475182eb0d9d02ae03c80ab09a617540499695004621bc00a863f169a2d545ab8b1b0bce1d441a587b312aa2d2c49885db25de4cbc6168b011a0a4c6436797032b0118fe03c85d52d2a008c3ff92ef265e39e42e780231941173e601810d1aae1e141c645298fce1f14172c86f10a223fc429410d980617fc088409396b201e417285cf021a024c29488348c571f645fa8b6c8a5327a4680877516863ffc59542e589a601e42ea810d002a024c0119375106a0b944f444d3821a4cbc03c9695004620d473c80230efa1ffc4f38c030747438408842e596fe179ca594111a392261a055c07910de0444b4a80ab25de214c4288ea30d9e1ae417282eb85d650e43e484d30ac902ae03c9695004614a441a810d00f25a544f48d01002a008c73c9465265e33ac2ea83a31d0e2dd45c685e70155175643786b910a114a603c81112d2a008c3ff80150efa1f9c3e282a30baa4cbc41a814d9cf2008c4f489e71276300c6ab8ceb029a2d340a78b4e829b39e4011862b0a520532315cb37193e2c7a2eac7e710de495c36788591f1e4bd2088c0790222173eb4a8022822301e4977932f002a20d44f48d0112762dfc4308d5716b22d0cb4a88e502222caa0d4d5850d11044620182a4821b4bbc03c4093ad2a01e603c89d51576173c44e857e80f3024c088882f0baa384c2ea80931cf201e40868111105e190c00a8e97138e1dd43fc877308023a8c427891509de54540d483cb0c561e84318cb7d1652479c579462b97022cb48f38af6879701541e545d5821a024c4c985d48127024c2ea42ef85de2c4a2eacbc3293a173e4178110845748245c84111821a04440d1c02319a61952088c22b12f22aec39c8e87021a275c03c86b902220f24a8a81a3082f495434443c98baa13e41e4422b8c56043420b8d571e461f6437087c30f8a08ac3ba8f3f1c8e02ec053856484571f1435c811105ca173c11587748c57105c049c10d012601e43b9877509f24bd44ee8a091559105e5ac810d00f21c5c31588e51aae00549978b7f17861e843ee87df082e291c5c78b432586179441a84c706a6276c4f489e713e618bc46281891276300c45088e3122229846cf8e99037e01b411182a68c57527c4368cf717861df438b8015121a105e5bf87dd0fbe2cac5c794bd2dde0d2c41a84c713d2279c4f985331a02300c4508905082e22b4944825d0b6d10e6b4e8836821b0dbc0864295968a292c6fa835321c20a521d0c1f51ccd0c9e2468e1b09110a564558954821b0a5419389d7019e043472642a193da0a7c150824b02d904361938979052a0432186c93304fa23a473587550c55043618687d913ae033c22c80791d0e1ae40868a93107610e4431960b074104364ea87df0fba275c757852b11d614cc45480cf0c5e116400a89770bca15044f080790a5e1c5c318894b149e201c24691dd14c2014c0fa84e5021a20dca35463184fa033c6019201118a39ac315c7531b1d0c9e14a8d57052a01e400a832716f62e2cb5585e5176a1f7c3ee8b3f280e2d5429787171d5e14ac24b88eb12ca201c1d28353106a47dc4f489e713e6132c63b8c031912228431591db132a589424645b784460992193d6d704660a54978877d1d5e1eb45e28b45064e20d44c389e706a6300c8e44439894601fcacc404192ee25e42f28040852b10e414a8ca888730a544bc89d5061a1f6c2bf843908932aec743429592020c3414a84490b6e2e2a1e4c55b0b150a561e483df061a01e429787db0fba1f7c318863f0f5a2e2c5d885e516a210e441a86f113d2306c4a985ff1d0e125c00782948c7f00544c4463199ee11247308b8a88931eb41e4c30d002a2e449c4844916a20f242dbd209087208ca1e4cb91106a279c6448ce1046610e42ff83c888932e447a48cf687931df421c849d08c2542a186d5f90e7101e61e4807916c9024e21a8d1d01262ab203cc82f00f22be41e48015157625e47068e87061910e635c84490b6e1c0c38092570946006c21c81790621184e1d28e9887930f24b838b5a8c1f179402e43c988be0f222dbc7f30fe216dc305c7030035173e0f984a30b8f05dc34444498d7216dc92b84488b6f1fcc3f8801b02fe1a2c2ad92f68a530e944b384c78df6045c2fb44498d72349c2ad856325ea0204692817925a10f261e4807887df0af43fb43c9802a2be442f83338fb25432186c4430d720444390855b25e9053e441814d9e5a1272088c6b910ad034e34e880c80f30fbc39c4041822220c200ac0791a2a034c00a8a1313ae0ccc0678da50082034c41d89d70666033c201834d002a01e41868d5b110a1afc0a688571d460f2427a814f089228dc4eb8459158632a4253c9310fb2590a224d6d90eea3a5c0bb8d970d12437498c8c668667005418680d31426275c4c08332861b034c39c41ad88b2100c1a69309063a474c40d4141975603c63dc8b6681a7034c00a80f116a63d3406980f11666010458d8b51106a27a4680834d00f21afc42b84011ca60da2078c0d300f203c468a8b4a81e3034c00a9227110a06b43d38b5681a701e468a830d01e2)) (q (ReplayFast.packedGroup 6 0x4965b8887710b6567c54c812487f74ddca2343f3802a0ece21f928c873714cc2ba85bb041a1a6460f438f879a24b2115c3b30b6e397a0e2cb910de22e041158e87183617dc181859f038a1272193cb1f0bca2c8217cc5e71e490a0658f8b210de20172131c9f70029086e46885750232278a0b2c1670cf904d6081876106d9026e1ee8c9c81171a4c03cc6e50bce27a44f389f1136631dc4a98897136213743008677133a424c260840c806f369434986e50bce17fc655899d10ba0a04240849d0b36330200ac03700f20e6c0458023006e098c3ff8079002a026c5138b4d16a6164c58d85e70dca418441a834b153227a44f389b312aa134c44b87590eae04d204dc08b006e098c3ff8079002a008c41a89e913ce17542ff85e701361b9434988971b4a0a0204dcc0300462c9422f834b2512217c4aa87890219022e01b80790736022c01b8079002a059410d8b4d16a6164c59985e70b4610d404d89e882cb059404583df1325086e01b808b19a601e422f898110ee069e83a8b0a811700dc1318079002a086c04581a713ae369450941a788ca069c1d28cab16a5069e3ff83df106a0b8c30186e50bce2d4c5d28353034d086e1cd80230ffe086c171c83513ce1754a6f934d0bce1e6c34989b3112d086e01187ff0dca2d4c5bc8ba5164a179c1a58835034f117c4f489e712aa1d44086408b806e01e41cd803700f20be413181650096347421a803700f2005404583970caa218c5eb837d0b2e090436b80ef0b060d240c0865910222b14ad9408b811634743488435006e01e40d3882f29be1e6c23f41a7906a27a462189530abd022e01b80790dca1bc45d283f3171100de0b2803700f200540d38993043620ec06782e30115086e00a8165006e069c4c980790436413c171c7751d2e0934706877309de3adcb6c8177195a1982165d70f0fde02ea10dc07916a239e499782630ffe00545118b33166e2cf45f089e7180646fc1c78ce3167220bc5a087a908b6329c0a6cbe113e6228437686ef11560c9a01bc14d157600dc43041a784c60594340816504c6012410d81a7272a33b20d3d2f507f60ad431f8856806f05340d3883b0696008c55d8541002a25dc03c8a1313ae27840b282630ffe1b8459d86ed0dde0adc417857f0ea2086c067803708061a0c49e894f07ca121c72682fd0596163c569421b80924bd42ca8660834f053455d826302ca069c17183970caa086c43082b78dc20ada10dd17f2b321b14040833f04961bac10d42e3829a2aec430814d04c6059417180cf0a82069c2bf875104fa0d7455d801512ee01e450989d713c21b8437686ef056e566434886c501020b24341893d129e26bc203868d0fc63932346c7510a5615d446388e31222068427296c10bd622ac0b48e5f07da24c485d89bb18ee1dc440a95e51c5d1a0e49988e91156397a340c6c30b19198615b86890c7f1b14040440783de101c244414d84c61ffc03c80150cc22d44033883513ce300c0a68681265e39e45f2863f16a62d5458d8b3316ae1d441c695ef23d24a5c455463f96a22fdc73c883513ce300c4f480671aae3ca4675863f0efe2554455838c8d030534340867a864f1bb4377844f012a2354490832703e21c647568dee8d03059422f885f10c21f6437081f31eae349436284b0829b00543308b51106a098c0b287ff0efa1f9c3e282a30d024cbc417814c8d03059413187e70f86156c0f980491aa63d5c25892f507f233b43628d248cc3069c330867b91f22d52330c26302ca0b8c5f089e91e4601e413187ff034e0594171932f17ee18fcb718d570dc20adcacc86c501020b2437786ed1c1e14ac48e86e9074a2f843d489e713e60cb460188a1091a07c40a2463f96822f841d283531532279c377811198060442171c049086a34741fe86c50d86562a0d3c26302ca01e43f38d2f0f8607cc3e2855b22fe5664362867f0d06128c25882b305c60abc2398381003603bc06881a703c105960b2873889bb1a8c26e42818d261b9465582810bfe238c26989ad13d21c74240883489a7179c63b84d28c072de48788b3682cb059403c8b5913022ea22eacb7913022d322d1c83528020e5c5a886551a3a3b842c48bdc82cb01e45d48b5904c61ffca5e8b9f17c227a44f389f31806228467181651686355c6758f2906a63cb40a2852b093a1ea40f8891d064d059603c8263175252f45ac8be119c62e3c4f48d0102ca20bc5dd85d51656168cb8245d5802a17545bf45a3994a168c74b8c670d020c44200884f13fa291461e45d582ca347434886c50d860204128905d17bd05960b2873889a7254c301883f206d0596a5d94f1105e4f4c0b242b78d86353a131c263056e134c55d886489a70adc42f807904c6284c37289d7110a116465280ce856f0adc0118079110a098c4eb84d304c614a665389d689a720ec4ea87dd14261b9442d8ca5019e100c0c68807090d0ade13180791426275c442898105c9098e03c88850ff208cc03c88850ff22404417826280cf019c50f4263856e098c3d68caf17150bae66a8a3285cb2144361917f10a50ade417807926ee4b5c430426380f222143fc8079182d059603c8ba882c752145a08b29130e217c17b95e081572dec049c7b5160901e603c886f01262aec055816310a20b9435c4163ad2a20ec1a58023002a25dc4eb886f0a82) (q (ReplayFast.packedGroup 6 0xa1c6c041e78096002400a802903b23f8c63e826314c5076607893348253084c078c023009600240958263086a03c45a28bab07f6119430e8835153227a44f386ef18060514ab740f18052012c21a80790012098c078904f1bc503c600a80f11fc604a2078c4351c1901e602580290976098c00481d90d7e298a025c26301e22eac0258b810d2601e41c340f1852e012c13180f1209e008c0f3883509462dfa14bc04b04c603c482780290046079c62781ed106a1e842518b7c83db42bc3b987750fe213e42778a090aca1f220f3c26306ce03c6078804b0012008c0f3890b266a0154417883516fe28c45c741e7842603c6014801500120f34025802301e2079c7f180551d2e1dcc6a489db197e13bc42b8203205a58a4348863505f2006c41a943913ce052415f41e781e21b94014804b06662172078c0230052012c0048263002a2de40788fe300aa3a5c3b98d49197e136427788572c521a444778b8881e3098c078404b83ce012a083c641020d079e01484bb0b7504a663e85be801300245e181290012098c57b83ab106a279c644940d180627a46808c7717022eac014801503ce2cb421f83f310ae2c4c348807903da20bc5a282971779079e072929d253610042f041298012012e01481e71785002613180091ec20ecc41a89e719120e7409483bf1752012ca2986e9171e20bc773404b802a10fc025855f09320fe430d94e318fa298a1dfc40d077d04a61ce83b3005204a40f68992825300541ce83b300123d8441a85a90dca32ac42e84550fb2040409445a984c600241b3439d84c60ecc004904f0b5200a45a1839d0d222dfc5958f61106a27a46808c7715ea0394610929a8b530ecc0048263209e3d8441a89e7191227a468080150b5217dc63e86c3080e120400483b304c6413c00a85a91ec220d44f48d010bee31f43618407105e323a2fbc857073a10047d045e190ae08c434885dfa7ee1de22d4c02907660024131904f1ec216a4372885d0fb242ba2d4c26315de2c945bc8b3d01ca179c88e8a62877f16a45d443b3801200a41b1cd15189d079e1df8014801300a400a83b304c600241b185df17524f4c0f345df86c600a42ddcd1526690d8e1318009004600a41b1883513d2254c25d80151e8216ec21a8c7d1c1a16fe6a488568b7700543728b7105f21f643e18f3f0a9632042df867689771cd400a40098052002425d882f2796242c2dd87a12da116ee1ce8775049a31f22dac4992c21079e011883513e226c44f38c0313d2340400a94531532079c14944bb84260026011802906c620bc004883513d2340425d87a117261dd457980e50e8512ee58f908f17fe12ea004c01500121caa25dc4a3086a2c621b1c02904c62bbc59283631a0227a471b4363802a12ec3ba8db116f1084e1318ba88053098c014821307f620bc2dd42138f5a00a459f82630f422ec4417969883b30d8c35f8641042504a63728cab1532128cb43402983b200a45e1410782522e42014c029002a16d40ec8029086a008c1318bab002a041c5c085c98d2601e441a41d9abee2d1c3d685c9004607622e4c0290b6a00520ecc263086a2e941ef801503b20a4c251883483b3098c5d286e5002a10bc0ec45b580164d722d1cc670b2d128e4f486e5084b1a4c795863711c6134a172c5e70d260522014c029168d0a56348868883db005421782e5073a1b143618081056a22e41fe84990e8101762f28f2b00b9049635f839c824716d4577402984c61094014945302464ddcab7882f2795048eafb8029884a098c0148123024a2ed45c08af717564ddc5a2846507561bb44178835177a27a44f3875118060a52092c123084a07b4131802921f2279c644812506de128a2c9d0131cbe3f3c1a984650bbd049637286f1167a2e2480990ea82471094a238263005207b4212812321f2279c0928c89094712045ff87d90945049621285a28247049409190f92c01048e4f385a30245109600a81ed0782098c014855f1a6a186c6008455086a218437286f117562e244178c1283db164cafc41e780ce008c00a847b10822bd4595834b1b42479c6fc81ed05b210940f345938052098c2c9836f0bc2008c41a812313cd16ee5da879b1779049609285a3905e52022c9c02904c600541ef82930b2610d22cbcd7f0d1205fc00d4593804620d44f48c170d261b944d9807909a62174471862e8abf005421f8939193634d2251c015078210fc61b86c5285e128a260cb3f0f662cd2240d47b2775048e6448cc681731a1c3448123017110d61ce80150d8a1b0c0408407856a36ca1cecc3f00290e1e011883486c7098ca298ba906c651ea014c3870d7e00a457c8263086a101c1ce85c90d7e10d4011839d1cf2520442e886108ff20d44f38c8918062a649f2918d16710e7631e882f0c2a520434a8cc8870f0e741c34435986e00521cec015186e1b4405043878052098c011836f024b20d44f38c89024900a600a802906c23a9c61b402995f2098c011838700521afc1ce8b2b106a279c6448c032bee2e4457b9377022637fc7b194c510ba096428497228053098c011883513ce27a41ef852f086a2dc443b8b2b00522ea221ac263081b20bc4858ba8873b18f41ce4387802a10bc1c38263081a21dc22a82f5802a10bc17a440d802a10bc13181d9105e1b9460a440797562d141b1c46506c5) (ReplayFast.packedGroup 6 0x8ec02f8102809b002441d834b0fce26e443d820906860f34267898d1f1e2fa46bd881f14ea02b42dc80cf009a01dc4988969071a14dc12c8509230501464d187b70a81004e21f80931076150408a80510046004c51b40518bb610d2009c00912f225dc4dc89e100262aec3e389d68027002411c834b0bb6197429787e7025621ec046958907663af47c786910dc207a418e86dd031202dc3aa87531176004c2e088a512e6239c02880911212262c1418f111e3102462f28c7712a601dc02f80911b5902de2f29315016e5b0221fc0930e710e1e03b8b42812700241c38b85163e008c5bd883513d233cc03b8b37012610360048b85145e0a4c1fac92b16990e1e4178387004610fc1fa8b8b2e7e5bbc263883513d2279c63b8cb31a02300c47985152a520cbca2443f589b610fc1c38023081a1f9c033883513d232cc73e915919e6279c269887b07e9157e41a89e71912470426144db887e0e1c011840d022a04ac3ff855f09b628fc5868fc7084e33cc1d9892b16a9157e2ed8115086b19743f3843489b704ac01187ff00ce20d421389e913ce33cc1d98cb322b239f4269c49f097724ac5a7449f9912300c2f2973f11e64704106832f0ae910fe0048bb905ea10343f381150cba176c217843580aa152422687c2885f00245cb4387964e103408a838713d2279c41780091912300c3ff8a1f02562cc454d8b21064e4704011860f0dc20a043f3877d0ffe19742ed83b3181605f4258885f130e39e4796440d80461032213c83500ce2a6c4f4440d84262cac08a840d08ea0ab44fd840108322d641e68ad6881b103408a4425aa0227ea206c2ad106a27ec4f48419196602c4348808d16b104564178114877f1a1c2b18d2485eb1ecc5b942818f662c7208ac009004604544dc8541107625dc418897922c6275c43d87390fce0a044928a36852f10b414b428180120d2c4dc82390f6e376c4d1869b076504560048023050204545178b7b15d22e145ba8a67106a2d3415bc9e900ee2cdc1498092822b00241408023022a28fc15b8bb8822b002414081150fce008c17a8067106a27a44f38cb31a02300c6448e7d22b20efc072840d06964a6c213876123ed0efe575973f077d103643d8023106a27a463b87e714da0ecc1fac92508e90efeb778e9d11150ece43d87e70bb63af47c78a7106760204688820724ce341c30542f580122e5457d811305ea556cb7b940085eb00243da87b3162e490c5b94281822a008c50f8b27163e2b8459083270226472c41a84c70a12279c1408c0307c22c6415f8b1b02fa40848c142bf8fce1c7a08acb2b16fe084c156802313f6019c41a841f084227a465980b10d5a068408a82b795e22e2c2f2811304f5045657a883513d2340463b80e5209620e4302849f02290a360228b32842700245e341ed80122d545dc82ad17f5079e0bf8d09024b459c6884115822a5d041a783510061005657197471671002600a89f700110456072907280f329d400d82010969002600a812500f207b46b380091426045437282b70d7e566208ac12500f200540f68d6700121dbc5914079824a04540f68079024a04540f6899303ce25dc5098125022a00542f3843f10ae1a440a4897f187504560f38115002a0bd40f6c73903cf005409291f30011049609283b309760afa092c3b3024a25dc5098115002a0afc14681e713aa25e410984db134646740f6857e8767049408a8015057e0bd61468b46857f1ce4092c015001221c41d98115202e0afc00482f502490afe00483bf024b002400a8d670012049415f43f3971e1ba402e412587ea0fcc00480151db204921fac115174a1ed458543f3905e045497343bf877e2ea217ac3bf002a21c41d9811505e90efe00a8871022a214c4288c4d19010ece77f801485eb5a6c5a14125822a413c58c8b39166e0ed4092426387ea265a109c009022a10d453d4115802a27dc00a8115244221c41a183bf07e504963788693106a26cc4f489e7133a134c4718daa822b002439c8009024a25dc08a875d042625e44ea8015225a284c59d87731d2e0ecc6cd8dc9021220c455b89a3158e136c21a4125822a002425d8738822b002439c800904c60454509821312f20bd40928b9c85eb084c4bc8e8708aa119417a80ce822b098c0048af904262cec509854112f200544bb85e50766366c6e481151062011c41d834b081a10d45ce440d801227844ea80150d2610344748a99132e033c2178d30881b20dc31b43b3842600244bb8b3b142625e44ea898b1976033c212843487631bc41d84213802a084c43887f907650fce00a88712b06161c42843b384260fcc1d942d98696039463b8d01253a0db482582d90eda20e4b0f81a087e700541a18871077f31cc48743b3876620bc74643b3905e084c00a95b305190e7640f930b249d04e6072834b11ea20a47818c7f19ce325c35186a70c0a4a6c11d88890056042c09c4333974a43c459f42bf802a21c4630429794ea12da109c26300121ce40f3c00914262754417857f0fb6395421a81d9a026033a094c64f0a9103c60008a1c80f310d44c9404b8786080c07c815c805313d40bb40098012012c00a800b189e012c6698028809703c45e1804b01e25982025c0f100f2012c004802904c6005409481d91fc631f40f394530dc21ba45c7864b0d121a1c77d8d910cb6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4c156882f14161f9c3e1855b1a5e1ad42ed8e7b26320cfc00d80810e06361a15bc009164e2cc43d982b717de2cb458e811b15c21df40098691019a2c9441a89e719123cac4178b21095e3d8c6d1899d05ff167c24e42b7856e328216ccb2d05b205f4417932485b300247c38b271662004c16c87b3163a2fbc0048691128203360668d0f24850a5e103829685b300247c38b27143e2cc415687d30fce47f4592875f105e2c84064c0c910690ade0048b2d18062cc43be82ad0fce1c7c58c8e79050711941d142818576168a0f6c64f011a508c02b8e0b053a3af40f4c33b003500c664485ed1d0e48248e0903f06061272009c01300622a240118013006225dc41d854113aa07b40f489ff124e24c44f0882f12f2179466f834b21c20c1447485750ec210e20f4c0091372278473e81e9105e25e47588cdf159507b600489b913c232cc6808e7d22b2482c0d0882f12f217941a5895511761d84b4e41e9a2b2482c1064051906627a2018c013176e004c11980090062004c011805117722ed436c80f1106a00245dc8a3f13d2279c659910324160c141068dab031f20bc5c54051806220bc028410380121fea028c013106a27a46808cb318ee040c8ac87ad00a25bbc5c8410380121eb45e54031975a004e01180090062004c08189d702421ce2081c0310206268c2a08d8b002600c44bb810315da11ec41d882f001226e450986a512f206f42f2818e82731edc51b41038062004c4bb8009020615fc29789b914261a9441d85410f3e28dc1a18139106201541f483cd0b962b2433a82672d5e08c496c8bed07ee033a09cc00913720d2c07885410ea2284c35289e101ca04e479c85eb0bd2107c16c8931135a45ac82b88ab071a11ac532881518f6412a081c83b020628dc08d8831105e06f600489b914261a9459d8d9d12f1040e004847b1372284c352854104720d2c0788d19083e20bc004834b1372284c35289e1167625e42f28765150e1d8c7ce89ad1b2a2182056ceb516f500c60568b7b00623ad2056c0230012004c01887ff015a28fc5dc936d174a2c9c5b48835145a27a44f389f118ee32cc9ab8c0313622124422841f154a138471789b320ae1824072832f0e5902b600980310502040c05695b2820720d44f48cb300be061c3d986a51ada2d2a02fc00905e90146412805e809b00245d78f2b14a64dec3078b948063008c0048031170a2dec58f8a2f106a33cc1fa8009170a2c7c15b88348063002400987ff009a00c451f8bb926da2e9441a89e913e228b463b8cb326ae26c44248845083e2a94b9f857b1c5e26cc82b8b8b0c1220bc0728bb108461cb2018c013006220d44f48cb3009a040c028879b174e441c5ab4103802600c40268103106a27a463b882f05d632cc73e915919e6134c4f340318026013429780ad0ffe002423d883513d227c463b8cb31a0226c402891591cfa00c4a32879b174e513c94f95d11366415c8dd81bd01ca2a7c3914031801220d44f48cb31cfa456463b8827069e0d44018879b289e180209ac213022b0e1c64140ad8026013441a89e918ee32cc68080ad020601dc8ac805f105e045202fc8230eaa017a08ac009196647dc4aa945d1672179c15f80b0820702b4009883513d23404a32882f00122ebc41a89e726f601745ca405f8ea6017c09a40ad80260d2c026c00916622c945938835009a11f43cd90f7164101360048b3104ae2c8441788d2802701342a08013015a362c4d140ad80460024009804d0a8215fc3a88977107626e405681030faa107c11d83691252248c49389bd118a27fc3b885fb1095040e056804d00261504004857f0f3e28dc3a88977107626e44f08103022a51544eb8a6f0012275c2f3861d13721c5c2fe8d6d13fe2aec49990e108b62a5a08ac009107626e446289f91246515455c88470ed60da2081c009137203c4297857f0ea227844bc8abf0bca41fc4aa88c511b2262c4df897f2382017c106802b136a15d44eb87e3133a217c37082ff2b121e3441886251ed502b602680ac81e3108435780e71e7102b61a5883a8127108435780e722a1013602680132d990136009804d2b65024634883be809b002404986430026013404892e70bb62ee45d88a3f0ffe03c409580ad00aa237441a85490a3627a46a88505196601dc54d808d167e16340f640f180122ee4578968901ca27a463b8a6d016e1a44516945516a9024e0048013009a024497385db0a5e2ee45d88a3f0ffe024c095865d015a015446e965b106a16cc2a485ab0b4e14644f492431aa232cc03b8a9b03da1a2c0248b3e812700245c585e517722bc4b4483b72e8227a4b9f8c771966340466780f10eae1d6404940f1adde2e2a05bc6ff0c86176cac087470d1221ecac24093aa5203c2048c0132b6601340098091015a024c028879b0f6a290c4f5865d0bb62c3c02a88dd0a92146c6a8892b011a2d5a049c04d012202b432e85db0026024c973879b00aa2374b2d85490b66169c28c92431aa220d45ab874713e6206c20c81e311425a92056cb51076a562446e83e90a1a133a049c009002650c2048c04d00260144973879b15e6290c0728a6f28aa2d5a028c009286101364698013905e0024049897712f2179441d85411372278408a843f0026268c57680230696014451b804d1576275c22888c3140e2a3c4c1915b0ea6) (ReplayFast.packedGroup 6 0x8fe0048bcb056e03345ad8419273227ea0a5c0090296033406482b700260bd411f8881084a20d40338cf30f660bea146d32f106a019c4f48cf300ee0a32212c82f106a27a403b96eb084a07243f38bcd0962148c7ab86c10d1203d424880d6887f2d4c22f88c2847f004c15b86b5047e046c212c2ad084908fe00982b728ce08fc9978e790e6e10fa19cc33906e910fe35a868721b6266a11fc23f0c9e176c997873703531ad40d4874685eb033417a83a287eb00249cb43a3801220bc9cb42f5801203340a5801305ea08fc417883513ce300c0f6c0092ab64fe2036c00916be294c5a49411069a100c7268f8b19d60634af091a109120bdc2c7891d065a01a40368cf121aa12120a5c009019a052c5dc8bb5274607b44fd42bf88be00620f6c009177207b4440838483db00240f68bb882972d1c00480cd0026032415b877d0bf20afc440842f070a20bc0a54385855a0dc63f3835f8f8a29c440c830706890c863f38d5309621b042d142bf856e10bc0f687b5074507b6156847502cb1f9c3e285db10362fe4801411b8fce34bc0f98d531eae182c69240cd81920adc0b280cd105e00245da81ed174a2ee451f847b0efa2e2c9b796991b4620d408d89e913ce27c467989fb1966300c6448eb1136239dc20f884519c60cbc24e86a91b2a167c8b741ed905e00245dc83b510f60d0c41a89fb239a279c2008b3f180657141908d3a819b059406482b7019a07b415f882f1756292c23d9377172220d46d189e913ce27c46798cb3191226c473b91592ba221844ce81a11d623654295859f1ec50afe41780cd08f620d403389e913ce27c46598077180632244d891590236211c210835f2ba20684795832f0f2214ac376885d0b3e45bc59c82bf171d0d7e066883513d201dc59e82bf1751046e1a182ad06563e7c6978e7b167a2ce4a3d8e790bba368c671811b08fd07b600482b7019205940668bcb105e00249bd8a9916920afc10941ad80122e5457d8bd51e223d8a066c0cd035a004c35a883513d201dc5a281ed178503360d68013076a20bc35a80cd0f662d8c41a834b10f627a44f38cb31806211c1c28401131a2b9c618832188aa33fc51041ad8012004c35a8bcb019a0bd20b2c0090026032415b85f9035a2ee45da8b0d02ca413c59f832b0f7e20bc0048ba5177228fc5c5936f1b4620d44fd89e913ce27c420f84211966340464489b1108a2674354835f03420cc451285f1119a0c8407589a51a06167c096862c86bf32248e08c1d28910cae15f82ac835b2d1c41781ad209e032415b877d002617e4217837102971ecc41a89e91966211c422819d22b227c44d889e7191226ec3da8a1b160e2c2c0a595d10342257c195877110461d4c91b432b846a1d841af8a2512a9052e0ce857902960ac4374895b1fd60caa1b8c2ad0fce1c7cad041ad819206b45a341ed8e3e354c8ae87030b2d06b600981658d6a07b423a40c982ca0324417818f97161bc4a6f40c9801203240b28bb517720d0c0c78ba50dca10d441a418f831e002443d8bb9076a1bc441a89fb13ce1004644898d0c5105960b28834815f004c1e680ae82cb00240d682b713d2279c4f88cf3196626c41fa843f02ca22041b887e7102e16e441784af96e221dc42d92b7269910fe525839996b64b5c4614165905e01dc4a98d011966004c3d9816514560bea0b2c165005a0e64513443985f600c425d42fb92562d2a0b2d1591e5e1df42ed864f24b205945fd83b7169d05963be82ad0fa60bec19889d311ce0594378892b224d059642e899d1e46310ca7e973b0fca17b405e859b02c90fd60d682b713d232cc8ac8f2f13e226c44f38c0301920fd421c8a4b17561a5c37295d1133a083474e90570ae910e61fa87b3105e0d0c4f38c8916e221dc42d84350246046c5b3443593e226c434b8da687eb27a4659915913ce300c3d9843506de0fd44f344359e5e004c1da88450d221a7c0668a2b041a0cbc74e85750dea21743ec91fc87eb1df45c883b7991217b43789209183a47044ce849c876b0ab41d9c7e723f906b60d68351801240641a7c0092ab63a1a0d6c83500122f2c06489e719121ecc5b981ad0012490c41787d924122e5211bc7f70035003e0078516835b00245d7811b15f638ec80c40c980120adc00980c9177206b411b93a313f508de0048bb5177211d411b8fbd174908de0f692c706823af43ec9209031d06b60048bb5177228fc3be8013055a11d44178b8b0bda1bc41a782d90bb62d540d683510afa15c47fb8d6c835b39ec5aa8b0d059208dc1a281ad1aa62cfa1a8c6f10bda2a943eb8f2f0d4227144fc9209139a5cec44b434f80122e2c37885ed17722e9434b88351366225c4f340c9856e004c064842f168e1ed423a8351069e0e8e9d08b0086a33ef4585434f83da4b1c1a08ebd0fb24824b9540c9856e032421787b50ebe2c0450d882f160e17b450340c9802600245cb8b470f6a11d43af87d3143620bc16c8b0701922c2a16cc87b03da176c85b92c68253176c09442b7964e1eb47c38b2700262cb416c82b702fa1ecc58e834f06a220bc505435180122cc42fc87170d6a176c3279259106a27a41a88898847f193c2ed8055047e152427b947e86a3002458d8a1f166227a44b08cb32b1e58b4653885f0ffa2c6437087d90ad6349434385031eae13521a7c0091662)) (q (ReplayFast.packedGroup 6 0x1dc72684591f1624c44a685a120de1144061864480d3000c0348b3b01c22a64067873912f22cec509812d00862172096c5170a8227543e6869705550386001806912f22cec509883b0a2e004c09685410afe1ce411380cf0ea225e459d8a130a2e278411a876b10c2115407084210d560d2c68c42278382145a096c77d1532033c154807b8e721ffc11389f910c2115409686970bda01ea154c77d0ffe150428b89e10e720cac3f386970bda1f0c2a58677132e246464c8a01133a217479880cd139e33843f2423590c2115409686970bda0d2c72d4227908a3ba434881e881c303840964069800601a44178a8880d3000c0098541073e284c3be879d0f3e268c51b80c50e7220c43a8883b0a2e2784034864107be032c7748e55264227fc3f087e30f0a24c4493834b21c20e4429985750216226c4888235044e0da416782a88c8320ec28b80cf038301dc4988bff0f0a397a034c51713c21dac03480cf019607044ff8927149a03820e0c51713c23cc4070c6e5252e2674070406980d2033494b91e908ca37ac2ba407b927e225c0e086788013002403d42ab80120aaa31fc009156918de00486da8c6b002436e462d8012312a314c00914b1048600481208c4b002437941b1801206c2307c00914bd180e0048ab08bfb002499145fb8012556a2fbc00923dd17d600493e88be300245ea421f8012087a2f7c0090e651786004964a8b970024b1e45c180124dea2dfc009293516ee00494868b7300249cc45b3801229f22d4c00914b9169e004944e8b3f0024a1d459b8012518a2c8c009282101d600480748acb00245294537801221fa293c00910f9146600488808a2f00244dc450d80122d7a282c0091661139e0048afa89c300245c244d580122f2a25dc0091781114e0048bae889700245b9443580122e52212c0090dbd0fa6004844a87c70024229433180122ee2190c009162d07d60048b4881c303342c840cb825a012453a8709019503363ea8c0880d3103c1a686ab01c23ce2001c0c9000608ca01dc6b50076165c2ad832080771ad43434011996635b45fd857d00ee254c68089e713e633cc64488a1008a41fc7578e0f0aea14ac4b7897d131e23ac3eb80691cce0b6c35881f5255e00ea001cc830012000c0088b550ffe2c9c5dc8a3f196634046b68bfb0afa1c546c6819b15a10046066801083d3012409689450009052e43d81e8802300240018bb900224e8c5aa8ba5084a2c9a008c00900062e945dc87ff164e28fc009801126de2e2c41a89e9176632cc4a98077167e218422a812d0bda235a096c11900924caa008c00900062e945dc80c925ce0d0c41a801101d71b9421a4011800603245d88ba500264b9ca7a80c5106a279c94b89e918062bc43d4861d147e2ecc0088823104a1e048b585ad0721031631e834300aa0f341f483e30a0900460048003174a2ee40648bb1164e004c2fc8cb31a0201dc59f811900924be496886d912aa03145f38acf0021031632c83e8802300245dc8f3113ce27c460189b1252e108c8708575089e512446488fb00221aa411e88451a3e03140758e2f025a13541fc4003819208cc25d80c900061e6c5d38b2916ae320c0048bc1083232cc5088d6c80071e6c00141198d7a1632087c04907f20c4453a8c670197158434740038296320c27388270006328c8e44003802617e406484bb0ffe2ca4270861d196645645218ba72ba23cc419884e71a020ac497383430006004403b87b5041a273c4818265021e20d44f889b113ce300c5a08a43041a234441387ff130e1c945dd845500920e4406581191a0604b41fc84012d21000e37285f5000610d471b44e7802617e406484bb0ffe2ca427084e7190514162e582670dc5139ead9863d196634041a589550ebe1d84422921306d913865218ba726f22e3441a89e913ce27c467989bb196634044d88e772ba245644ce82b10342256c2708823104e17bc512823500060da43d989a509ce415c421877089c332248e0952289b7319c34744d588aa580a25dc0c904661e6c066814b190603245948b5719662fec680876b1b19121641a847f876e279a190c2bb18e1033606480cd28aa56ca11fc87b131a149c97c41e98c761ad437f9025244a02e20a5c009019250c208dc87b2ac6205c40c85d303d1033697380c981920adc08d80cd064228fc5d2882f02962e2c41a8da313d233cc4008cb31cee211488186a9041a18da066c0cd0192004c11f832109762cfc23f84848977004c248c6b505f5121608d91cd056d11fe35a880105f6512a190c7ad019108feafb80c8829720bc9b740cd81921df4066811b0f5a28fc5d287b9105e2e2c5b887df0fba20d44f489e71162254c644800f99561b942f6800f1539033606487ff15f2032408d87ad019a20bc9d18b55147e032415b8b8b106a1bc44f48cb31e5e440c4238cdf1ade1f2a066c0c90f5a03340578af1105e2e2c41a8dcf2e8d046e00493f30191033656a80c98012032415b8013019a052c5dc8bb516aa4e8c08d8ba5047e27ec51682ad0ae60c8459f423fa6de537a08dc00917724e8c15b80130d6a20d44fd89e9055a01dc08d8b3e8297033415b814b047e00245d58bcb16b61064212ca11145908fe11f8af885f7342417acd2f28ed08fe004801301921ad40668b5b14962f2c15b823f03920f4c96480d914dd) (q (ReplayFast.packedGroup 6 0x27a46598c7719e611ec11c86a5253e31ac42484010c96053434286e10dca0a9c595414d93d232cc352884908020b7463b8c6b13e226c43ae87ff1e62053423d875d09f9192e8278aff0f525b0a320cb7d03e31ea4582407580d601d40f8860393ae0e36090873883e325dc41d823903e21ce41a18a130a2e1a941a5843f071a2cec5c1885d0b1b11543ec8236887f1b94352885d1b4e1f6416689ac871b0c6c20092f91a32163411885890ef50c6e02482a725a21c24633865914ea1fac18d41f19426145c352883b0472033c7298bec829b1ffc55285770af61c6c30086e10bce0a9a03ac075029a05865928453147610fc41a414d8ffe08e4035807502c21d74140808b09761ffc28681f104ee05320f8ccaf0869053641a89e70a1a383c2828565180618742fd886106960e340a689e4811720d44f889b113d232cc63b82390eba1ffc352929f18d626cc424905705ba022c5948b1b242a383c2958aa5118e15ec71786010c1207c4afa408b93d232cc352884908020b7463b8c6b220e4d5c12b8b4f2a1e27c44d889e918ee1ffc0458aa5009215dc2bd92d10e36182437080d901ca1a3c572856328110a0641a89f3114227a46808cb3163e13845178b7d169a180c9b48f31252e10647078f290d5214ac55288c70ca20b6c0f892b282c3058413b883513d232cc2a180b5011601b43529492816b138403b8b3680eb01ac05a8293050220d44f48c7705d601d45d38b2508a62e249a085bb906a279c64491c113d232cc73e8d0108465bbca9484c2871331dc34d8d75153501d60358281106a02d4149834308f608e43ae87ff00ea084c12b84fd164101d641a89e918ee0bac4f889b113ce322465987ff011616ec25d84350b8201d4671899d071226822ddc6a51092369c20086e1054d168612b8b8e850302d4035829305022ea414982811476114c5928ba70ffe20d44f38c030696108c74e85a10d36179c213909320c222ca2d0c61d00922a5c22a82370fd6319c2d185bb054d08de02494c10f8a1f0c25881f305761584216823685030d0c11c875d106a168410989f113621ffc045804905021b8415386890b771a3c2c192f8850321746d387d90d220a043e245a193e226c44f48cb3068611ec3ff80eb0d4a21246d384010dc20a9c59584fd93d232cc73686a510920b744f889b120ae26cc63b9357177631ac3528aa50af638bc211860901ca1cb2153c04904bf1a3c2b08d2a816b11ec0358161016a20d40df825f163e141412b8b2084bf20d44f38c89069a0cdc25d84350b8213847328f7c837f2cdc0fa8257167105865928453066e2cf205ac0b5026b04d459540b5868601ac05a8b1f0a0a2ca458c88350d4a03ac4f489e7136632cc49d8c03252e4b7c04a844f122e239c15340b58ffe02d41a683370976138441a89e913ce022c49d8c03252e47a496f844f11ce16a47e78bff2ac206fa05ac2390ffe2cdc2dd88350ee61dd474b808b13d213641268c770c124b0407293c70ac2156c57183cd016901ce12f889480d701cc11c883b00d6032e2bf8a371a2a030e3d589a280d7284c06589d70186033c40485191a2a1ce43b98e3109fa01aa061c45919c6030a065c809019634540b087388197284c06787731d2e38c427e8a992db21b8437286c10b8d021e28c808680e701cc065968c887f33cc21f40cb80e6413c065839f047220d428c80870426148e6798067008b2caca5e804516b1021e04387d90fd6217442f86e10dca11542cb8119009248d227dc6c10101032e4048073209e0e7c0658bbb04723454b4240cb847234540658ba304721b94655885d29fa11543ec92570a46094c7af842d07f10e7e95e8b4080e720241cf8519047213ec03984468a872c6c59285051632519c2b9949280e708e41cf851909f601cc07ac499097501ce11c839f0a3213ec1468773174613ec27e84f500d6560c19f80810a8616d2035c06b2db23a5cab1817501ea01ca27dc4fb0c7a407461a894919f6020432f829126950e7e1cf8b290c8210da153cb290a0a2c6473c84651cbe3f3c88581bf04c20a9a1cfc39f097608e43b984fb09331e9c225439f9012190411c839f02c2126441a84f509fa16841cf45b582f2192a2d0d2f906863a5cac185a1020a0ff418883f92c2a16d4160464b8d822912322c6c10d7a020224cc773047105861a1877302c23a5c71884fd0cb24be4b6c8175107a0fe402c8499053d190668a82388b4303ac5d4439f9a2a0da619b838a85530e1c4f441c386961f34a1980771b6a2ffc54c846513fe24c417e87dd267e0f840e14239873e000c034883b0a2e004c1548ab913c2145c2a089d70ffe08e41b480ce855301a4001854100260aa451b82d90f6e268a1cfc0030afe20ec28b89e1073e275c55d83b3991a22521cfc0030afe01a42a0879d13461e7ca2a8a3686d31ce44f0851714de03643f39257105e4c744bc82f194ce20c2167d25705e108e61a6807708b2253443090bf10be2a3c8d0858f05ee08e411d8ad285530ecc39c4235814e1fa41f84227a4123ac4317412d8dee2182034c00300d2275c0968227151104b600980030a8201a428c812d13ae089e4178974825b275c4ba857f0f3e1ce441d8a1313ae187406180cf146e14a437086e50232012434486c10102459c19f8455295103863f3806a81873ca428b89e1069a) (ReplayFast.packedGroup 6 0x58c0b08031008a287c58f85051652105c5908327106a27a44f389f318ee32cc64488a10a2a47040358b1b1c1e130c20d89fb02fa498a20bc04502c600c41d68b2a80d708dc5954045882e084c41a806b082e27a46808cf316b210640178044882f01ac0b18031088654d400d841709762d5c51686911a11105e018823902c6110ca9a801b036a01ac1d68161082e143421a883520fe27a44f88c7719ce383c227852b133e229424c850d0062110c2d9852f09c21c5c13b840700a6139c2f0859f211a15e435944178eba105c41a89e9196639f463b82eb19e6279c221953500361c0c02486891a220b2426944178e2e1ffc5178b4d16ea10360088834880f176c4434011802227a21d6c0490dfe1a2435d8d1109620ad43ec89c880d7058c0188237177600c40b1823700d65c1211bc44314ea08dcab18d090d6e101c688416382c200c438b8163107615fc4bb80cf05ae1ce411c82a510f6119442f87d9124a1f143e18a09278e1de2189c07712620d34232830f97fe43847968a9685af145c03b894d081e0d344f089d701e2277c22c8e4d2342122467587e3061d0a96189873882c705840b182a505ad06ee41a89f3114227a46598c7728ce27ec0dd8a1f163e2ca458d8b1916420c9c28a8e0f08b2105a0ddc07703750b5e07a8447106a0eb44f442a582c60584018840d05ae141428684e103ea164441a840313d23e2c7268d0112760a9216bd46705ae287c58f8b2916362c64590832708b220d44b089fb13e6228496f8417a4c6157a16bc717066e06eea338b331682288c59c8b372e7e20d4312907f13f627a44f98cf30d5e26d416d82d71a02228432890890376383c187440d881a084c189c87b0bb6046c76482010e060d04189440d90f6176c6418c7719660eb450f8b1f16522c645908327106a14544f38c8923824b7c26182c91a222cac08d82010e061d2a1d6c077270a2d045118b390b762cda189cd110e95058e3ff8313075a058c206844687ab22841ea440d8ffe0c4c1d681150ffe058418983ad02c6383411c43ad8a0a01b413b85b282c70c4ca33816316520eb458d43f58d2251b21d6c031199608e458c86430bb61bfc30e87171cf20e7c6f48ae11b02302c27c96d8873f116424792df152d058e18994670ffe0eb41cf8077129a07045ab91a102c50eb618983ad047200c432186ff0ffe0fd403b8931129a07045ab8e9d02c50fd62ed8e371d6e2b8c60596d8875b27a46798d0100ee318c4958b3286270c4c595831304260454189c161047200c4706887b0dfe560476483411a210586018816104710afe3d487a7160505864048d150c76098c0b090c11abd098e35a863b0dfe02e20b0c6b50c761bfcae780b882971eac51b407582962022035c3430b8a21ec97c8312806300c450981610dca14a4018806b0472098c018807512ee05845098517068610fc39c41618062284c41d89e10a2e01ac3be82390eba01d44bb86a502c2275c6b689ff1406249c45082be82c300c403a823900d60584131c0eb0e71058611c82630e7101d6018883b13c2145c11c807513ae2aec045c34b1ca62a3a03ac239006201ac03a904f0502033a03ac2391a2a0d0c03a8738807b1a6c5164031807a00c40b0403d807a00c404580b593021432045c06b007a1df43ff82cb1069021e12b8b4e807b00c403583a3047201ac01e80eb0062148c41a403d807a00c4035808707ea20bc0354087905e021c58f8b1b08fa2c82043c83513d2021c41a89e919663cc467989e7081a019c352952d09a5021e65994930a861a9405a403d847241ecb6c86c104ee00c43ff803d0a0a14340368179082d00f611c806b20f65b643608d15006220bc01e80870a0100f641a89e91966150c03b96ea806301ac01e803101150c6e1c489e8829b1a7c42240319476114c59287ff00622de4028c69b0bce20d40288dee806308e43be87ff1a2a2d9c41a89e7105e00c45c4408b807a08e4035808b029a03ac5d4414d84c62ea2045c03d00d608e4045904f05022cf2045c2391a2a0d0c03a8ba8807b1ffc045814d007a1724270403d81160534372823900d63454225883513ce300c6448cab10ba1f6401e87bf064100f622a907b06865b642d492f9105e06b41e6803c829b022c11c806b029a0c6c07582128637098c109414d811601ac11c814d209e0a040fa414d8472345483d83432db201d4360882f086a32ec28081f4811708e4035808b01d60534417847b106a16845bf414d811608e4035828102990b2e34b89f113621b9442e899d1366415c24e4281905e30620a6c23900d6022c07588350552405a075d09b2e1d022e035814d047220d41a1847b01d6098c045829304ae3eea131c7e70e3e0b2c3ba414d868608e4035907b2db220d411c8d1501d61b0403a808b0b6a05e430885010c661a22045c83505522caa03ac7e7075901ae0358075209e022c41d860312ee1ce4067847b1426145c352857f252e0d2c79580f104c605344bc8b830b1a368a131c5e70dca21744ce87d90f86152c660867704c61cb20a6c049029a10b497c84b10ab61fac26d414d86360a9c19d8c668117053403a808b174e2c942298a3b16a601cc585408b8ffe08e43ae806b00ea0534140904f0b661a94045862485030a045bc414d80ea5a3403a814d097613f63d48320829b01ac03a8641106a)))) (q (q (ReplayFast.packedGroup 6 0x393450187d9114228d4243424d866e03ee08a8017071608e468a80fa822b039c00b8031022a2ca458c9041164210dc0c9c20110f6176c0c9411581ce00c400b8115066e12ec24c8337048712eca2a84fc8463410421a4115840221ec3ff81f5144604541c58b370bb6064c59c81d7863620d20c9c7070c861d3208ac2391a2a0e2a073c01700621c5c073851713c220ec2bf80cf069a01dc207894d022a0fa44eb82d708b23e2c2ff8e4d12ee3a1c2288a8f266e121c169897901b208c40c9831d0b1e06841ca82ed0d3e0a8c5604115822a00c20e0cfdb146d06ee4bb8517154220c20d7ce2312f1045608d873881cf039c08a80f4822f18ec96383410236208440c8ebb296a045c39e8abd0632016425c967d05360f6a08ac0e7022a111a08bd2c70ee6430471888211d7658a43938d210c7104561b480e7802e00c408b80e7086a084c08d81c081cf005c11c8d15022e14bc07386910eba04545948b1916422c7c378973f1d0e23bc60d846708d204d683f851109bd045608b80310472345438b81bb0236045208bc0310c8608e468a80e7002e04d428284bb03ea13841a685e703ae14342c88403022e122424391e703c60c7427387a90642237402a851f0a363cf400d8635035e0f2c13382432cbd04d601882391a2a039c3488017026a2ca458c8b1f0bce093458d94931c9a27fc3bf901a849b046c5954135866e08e468a80fb1682046c1548e370f522b8c57f83cd0151039e073844701ce04d407a41d78236084a09ac36901cf04d407380310472345400b8717037610d40e0c5911d0d04d6018811b0269039e01882391a2a176c00b8643008a039c2828b19163e2c6ca33869b08b23e2c126914c81f707d459b869b0c49039e11c8031008a190c00b80e701f60d3468a85db097614342c884e10806179c08b95e109120c740f187470426558c1ba4117929e23a43bf8e4c81f700c400b8239008a039c1a68d1528ce03ec3708f8b10ba2d5c5a6877f182103ee02286430bb61d1c0f18077129a4cbc24481c116ad039e11c8d1503ea2d045118b37166601b62f381fa808b190c2ed887b0e8a5c0c19d8ec8802f00c411c804500da145c4f0883b002e20bc11b82e1011b25e417889d6802f01b441d8517047201140188717019e0d3403b840f129a005c0da808d0d221ad44bb882f12f2261481a80e701f6275c58a8459217e0c2c7c540fb80d61ce2046c04500da145c41d80cf00ee24c4183806d047200c4022883b002e02340da8517019e01dc4a6834d0e2e04ac41780fb12f225dc2f28093022e275c22c90bf1f160c2c7264117847220bc0ff80fb0e0621ec54a85d90d121a1c0b981d7278e5254040408d8a2e033c03b894d081e0d3441785db1a2a25e44bb81170d222614418808d13ae2c5422c90bf0fb228d208bcd1512ee20bc3818517051a20c413989d710f60804584401780da145c41d80cf00ee2534207834d13c201140188717002e045c35a89771442275c58a80f108b2468485f8f8b13be0c2e99b858f24e5045e022806d0a2e20ec03b8931022e0c1e41883e1154d045e03680450a2e20ec03b898b126208e4018882f01f625e44bb85e51cbe09649db8509229630cc31340178a2e033c03b894d1262103c3be87ff105e25e423283e11f9e397c4188117011a275c6ab8ceb002e1272146c5db0a2e01dc4a6808d0cba275c22c8f8b266e0936370946c80db08e4022803100da0b84146870302fe0934684868f0d6a3a6a126c17f0e06029411c82370bb6342435b8d110d1e093402b8165147a159a126c33f049a39ec8c9428d85c2382c14683070d6a3444216833500350c1e14680591c1608dc1c3801b06160f641d680eb07720c1c0bc844506210ee61dc8686875b09ac81443878ba61c046a2868920f605e41e88080851b382c2ed84170bb6382c1468057147a3adc07583d1010205e469f83ad0d110a3668a828d25c21c042ae82691a490b8611b80fb070e1c0c0bf82e11d361a3a170c1ff02fe1c0c05285db0cba19343a386b71a220b8473d85670d1d0e1e07d8e0b070e10b400d830b1a220cd619a88190e76206a185ce0b00360f5411b882f1a8a0c1c0bc8d3f22961e5cb6e822d07fd0c1e1ba830b066a0c1c1f183f6885b174c3808d45082f0f4468842e185d20b821eace0b051a174c3808805196e34421c3ce0b01f6176c32e864d070e3adc1e880eb1a2202046058d3f075b1c042b3438791ba1484146c7ef003508de11b81e788e2079a11bc87b1c160a341038236851b21ec705818d046f205c40c85d922a5063643d86bb085a341c67a416390f6171497c898c82c30f6c259406d808a00c438b82390eba1ffc0368a1f0a0a2c6441781611636519c22c81630bf220d44fd89e913e6258465988a12926498c2be87fc82c711645908505143e2c7cb9f883513f627cc4b083d482c308e40358b2a80db01143be80310ffe058411b81630a1a10d40fa859100da3e2c7268eaf19d60634af0831f130d03ee83d86b50ca618543ba95cf01f6387211bc82f008905f63df844a82c700c4022828d02c308e40358161042502362ed887b2b1202343818d111c163e9a0b0cc8304720e1c035d70f0a9e2b72022c161008a145c4f0883b0afe25dc03589d702c625e42f281fa82c701140b18031075a1ce2035c04502c600c411b8738808b) (ReplayFast.packedGroup 6 0x8e4004877d002e00c43ff8d1500da039c1eb808d1a2a016c04540e780da08e40048d1520f600f43be801700621ffcb6c86cb1a8e023603380e70a2e023441d40e780ce50044f38cf3180652bc21c81ec8117022c83d8e0b0ca6395c10287750102430417383d11a2e573a054c92719e60db4613406d847241ec018887b00da080405480e719b611c40d740e78472005c004803d00da039c07ac0f5022b1f6406840f58146029468a8e310eea149466240e7807a00c443d8017285a03469049612815321ec83d8653011626346ea96d88117194c68a805b1c2a38c48608a8080e73a1c4bc406d80122884018405182d6033a022c83b0376033a01ec82f001100be642884880230cdc41a8a2301162cda004c017006208e4004883b0afe00444eb802f13c2275c28b883b12f217b40fd402f8afe278428b802f00da25da017c9e10a2e18ec039891b1ad628da008c809006200242bf80e7002e08e402289a30e72046c66d814a8013005c018871704721d743ff80a9001200f407a8447005e014441a8a2d13d21a6c0088116805f1ffc0178485171900be06885f90e2e1d743ff8011906a27c40178ce700c60044b62402f883227a44f98cb31a0222847978d6d17f600bc2ff8e0f11221a7c47583a103410346b808b56807b00240548017006208e43ae852f1a2a00f42828b2916362c7c590869b0de25cfc74388ef183611842318134807b345401e85650976143421a84e10de23a1c83f862d10ba118423185110f0e14cc09b91f6807b34543ff8051022a1ffc68a8051007a345438b875d0ffe2dd4517840c80a3289c0288b4c811707044f440098012111c04580a9002e03440eb4115807a2df2068c08b0012005c0188499057e1ffc0a3823e8117002422382390152034452184bb16ae530c04540d180120afc01881150c76002438380a50152126411c9701145a1a4485186151d2e56940688638801302a400b82391a2a00240eb8b28801300c411c8d150bb6045405480170012141428685b309c2179c2b281b504ce139c71b8df1069627a434e91e712aa400463b84150eb2424c707839a801300c411c8d150bb6045405480e7002e1ffc08f8b1b02aa00245664155963e179c34d8a1f0eba099c5708de92e8227a463b8cb30c022124422857b08362a9208fc031047234542ed81150152039c00b823102c207c4004c6431a2a176c38381ff023e1d1c31c800903620554539853b14d1058668a85db04ce058434d85e71be2285c0fd4161945e0582133c6430e0e07fc08f80550e8e00240aa42318c861c1c2fb8b4d0bce37c457281ff023e1d1c004815500aa29420aacf3d2b72055208ac1150462111a129cb6b049b1efc5874231815208c452184bb16ae530c121c83519e6230a118c115015208c424c423f906a27a44f88ce7277e07044974231ae021e9c515816188be0eca0a3c2390ffe04ac6bb8427125d045608a8b29199600c411c8115028e2caa08ac031047234540548017022a075c0b085b3047234540f8c1f10d36179c6f887a915bd07c65a68a2f11bd075e25d8b7d007a2d5a0b0c1470426051c0b0869b0bce37c457a4161828e34545bf41478c86176c3ba956326321f0c40d801b0b560a442a34115806208e468a80a9002e04540a38a4309762df45ab8b0f0d362a2a0a3c2390062005c05481150b6608e401880170152045468a81f10bce1ea45808a1b03f5045668a85db11ba147c00d9319042620d44f48cf3196603ec2528b5881f72d34517892a8153039c00b8031047203ec2828b290f4e2c7408a80a8822f290c5be8389171903ee40480fb01ce005c018811708e2051c0b080f50ffe20d44f489f119ce4efc0e0892f16f9070663b883314d906be97c8cfc82c31c1c100887b0c8e047ca99874903c217640d28634828f1c1c100887b0c7630bc3a494831d41045e07d80f501f6039c00b8031022e051c08d883513d231dc43c8b7e828f21ec10487050676358caf54117806221ec11c81af022e18ec6ae887b1a66185400d8a750676051c0b041af8c76357443d823f022e34cc30a8a75276103ee01880fb048501160c9804481f700c411c8d1501ce005c3ff80a9032603ec08ac03108e208e466d820110f6045441a89e919663fcc20084b717ea0d04a908ed70fee094c277877a822b34540f840fb94862df40eb8b8c8153011408d852f10f618ac502404590f6011407d81af00ae02a408a92f909424d2a0d7c0450c8634542ed887b0a8e3cf428f863500360cec14b411590f6562410494eb2e0503ee02286431a2a21ec2e28343248618d410396bd052d039e00b87ff01f6145c4f0883b0afe033c1a68077081e24c44a680e713ae393422c8a8f0fc6121c1698891123a2b0c19640e781f6033c28b883b00ee262c2bf80e7002e00c411c8115134606bc100887b0a2e01dc498834d0afe1c1c11881bb0c8e54cc08f81c10e9217641a18a850c6908c6383820110f615fc31d8c2f0e921b2c7ed96d9146d04560678517107601dc498840f069a15fc05282391a2a064c4bb89790d3626144188407038103ee12684bb0932093428280fb022a1434201834d0976039c00b80310472345427091e70462139c383864303fe047c3d4832100aa11cc0aa8efb03c1093607d8115002e00c4a33824d16522c6c21b84590472176c68a8b1f1fe6)) (q (ReplayFast.packedGroup 6 0x47c1498cb3191230740df899d238215d2042c001002e02140e081d7266a124409e41d7866e3fa20e0c001002e032404282770e2e11ec2978d1500ce20d44f489e713e232cc673910303720a4c0df920b1cfa23b40158f011ed2070457541b9866e2cdc9f2938504f5021600080170012292c5c88af7106a0cdc4f489e7168a32cc6808c0319120d2c0898e9d115a0cbc79380851bfe096477c885d0df215d4106973f170212445e141af800203240048017071e06bc6208b2c835f000401880c9002e0e3c0d781d703da07ec1498067037220d20fdc0010192005c1c793351a7a35acae7414da412089c400814d041907c6106862e83db1ee45b190411669075e0d780010192005c1c781d7066e019c41a89e913ce32cc7f48293037e1ee40e08b6283af0f3435a95cf1a820cf470a41af80021df40048b91106a279c1db8009066e2d140d78016837714542af4035806a2aa209ec83513d232cc88189f119ce340403380170e2e11ec13b87b915ce2d84434834b1e4e06fc90588ed00563c0409e41b993d2279c6598c03037e49b41828e9d10024bfc2ba41ad9a2a051a0a5c21704c9005e00080230192005c00484d508a6141423d8031086a170441a89e713e2300c6448eb113624754182885d0a661f644b1814b089634a482f81f9025606b20a5c4350efa14bc68a84e10c5a132cb7741418f760c82083cee9108a1a6c5bc408d98d628ba00bc02300620024000847b019220d400b8b25165a2c8412b8c48802f00c4004883513e2339c4f38c0313d234046598001019211ec00b93bf011a2eac5778b8922060d2c1828e9d19be3c9c227857511e206fc1068f0116f21f3c8248d15108a036433590b4811b20d44f88ce7277e279c60189e919661df40468009106a279c6448c0315ee4ddc5c8834b23923a747b182ff10b9005e0188009000211ec095801706ce20d44f48d011a5a032408381359a2a04d2083c9e7180627a4659808d0295005e0958009002e050441a89e91a0234b44f38c03196602340188009106a11ec09589e90002032403b8cf302962d149bb8b911d62041c0dc8bc30d2234f481540178062002441a89e713d234046598001019211ec68a8017052634b40dd8bab171206fc0e0c3051b5506ee018883513d2340400080c91a5a11ec68a80170526279c6018cb318ee052c12b86a5037e47544d98c1f043504de57e8b2c811b0c1474e808c826b0024627408da2063cc4036d1d50aea446c1064031905e00060048031004600245c38001011a07045c686f110ba07040468001171a1bc43ec80092796000c036813516f901b641a82cd13d100060368001000607041a581ed011a2e340dd8009026e217437d86f9060a075c39287d1083e27ea0f6c0f116fa2ddca3e41d780060024b9f8b7d0d6a31e4aa141378fb24f2c8e387c503620ad4688408d80020704994806d000204dc0e0947d000634545be8155011a2bca09bc001026e05820b1c42b0bc63b5c692413783820d2c5218003000201b438b847b04ee058c09b8af30c622df407284211c6e27a44f88cb319ce06fc45388ed1e0204f43dc805282c707040dd806d02c62eea0e0c7a1000102362f3808c837f440c9058e7d041906ee04580010f420cdc5a041b19a1235a400d41378d6a31e4131400180122ef456c802304ee00245968bbd00da1c5c23d883513d201dc5a281b1026e0a4c0048b2d149620d44f48cb315ee000c3ae834b010a1e9c41a89e91a024a6c4f38c031d3a108c1a58cb31cfa03944f88ce713de270c0dd8d1b0fc2167400088230bd617a43c682610f2608f2000c83513d232cc73e80e518ee37c430289550d5a000405f41bb889e14cc47888a917e249ba0d8c009165a20d44f48077168a292c0368137052607040d7cbc302c70f344e54155879a0eba09bc009026d045e37d846910c101b601e815500122e1c0048ba1022e55b4036883513d232cc7988163220647543d083051e56446c39241638012045cab6883513d232cc79889f11362019c0018bbd08464a5c1a58f2b178615d4042820d0d5221142bb92b702c5021620f884705b602120b1c56b0d524be4422857713ea1c6c04086e102f2097a08bc11702ab05540b0c7a52651055600482ee829700242df937714fd051e3dc844a822f00240188009170e00245d0847b025601b40118067106a27a44f88cb313623cc40a382931cda1a9408b87cf1366440c1828790828f00240118137800604d668a9542822f008c352802f083e20d44f889b120ae26cc4f48cb31cda3cc403380030eba00245de842309c62a92036c009011601b4018408b80122f6a036c00900460cdcb674031806212ea01ec4bb001200c63d084d48013008c004401793d201dc0df8b3c80231a5c5bc4009802200f400b8009089225e2004c01100da00f4004877d002e1ffc075808b006103ae1a78434811704ac3ff8427008b2dd47308b4c802301b401e80090efa005c3ff80110063047c28b883b106225dc93089788023004400b806d001200c411c816301d61ce4109812b0ffe109c5bf401180da00f4004877d002e1ffc022812b022e4cbc039801101150116022811f906a11fc0734117847200c4004806b002e01b409587ff0e72084c008c42700222c7a073c2f912f210d45908aeb16ea023634d8df081173a1c21a406d807a) (q (ReplayFast.packedGroup 6 0x35b441a89e713e633cc45080fb032e134a00bc00116a2000c68a8043009e1ee45158016809f010c0008b510012292c96b82428027010c20c800116a200245258b81172220d4426847d145a27ec4f489e713e633cc3578d0111e6228446191a1136a11840094043801200041a58b5100062d6c3dc8b4b1a2a2d340788a27007a2d3c41a89e913ce32cc881849e807b20bc003401793d624aa009c65105b614ac8449272800f0024000800713aa15fc3ed8ca8800f00045a8808b007a20d40338cf3000e24acb84400d82c20bba003c00100120e62000c023001200044ea883b13c2145c003877d00261d74021808507be02244bc86f1002e25dc39c800d10b9005e0218089002e00049048978802f02a40098d150002268c021808912f21bc42f68a37010a005c38b800913aa20ec28b847b0fb20c543ef87dd0696495c96380af1062013c08986cd185234344c5899108da32cc49b852b1e5e23ac5f840af9eae573a006c34b01e21a6c2f387dd0fbe1f64166893121c218bc04a88e3037e27fc4fc88e9127e40dc33b8167099a003445f40a98086004c0038017000220ec04489790152482413b877d0012275441d87d9062a1f7c3ee8d7d12f21bc42f6834b1062044c3668e87076226442368937012a37fc48385b68153145c68a838f12ee49844184089905e001a042c043000e00040678077905e05aa021c0010e72001c00b804300a64be42218088808700040218979000e1df400489d51076145c53d80cf04ee0d3403b8931022e44e466f8095089e241c4738a991f9e08ac2c986212755010e00b8717000220ec28b861d00860c4c067401380021ce400980010a2e00244ea8007107615043e6882f12f20aac350869f2412278428b87d9100e1f34113820d0f8a456420f823b05460b7c50140138002278428b800913aa2b540098017000e20ec57c87170a8202bc41881c3019e00c62488738800f002400089d50afe00c44bc919d000200242bf80071b5d014e35b855b08861c82003c0010e72000441d800913aa001c4bb803100a6033c2bf8a89002e02143d240938d6e0f22042c9f51a220f2497c808102f20c440d8405392f215fc4f08517069a103c08b913919be0ea44ff8927157e0dac3ab875901be2992018c001001227542bf80310f49010e37f806900fe4ff42b1856114ea058a018c0310002001c00489d50afe2a2400b883b00861ce44bb883113ea01a45ae85e701ca09dc3ed871713c2145c23d852f069603c44a186f50dee3b4c22785330aea23c445481bf03ee014c4ff89f911b622cc085813280d31bfc6888d4f1ae1010e0008007001227542bf801702aa2d72003c00100122a244ea80070afd00c6000800913aa07642bf40178002284c28b803112ee1a9400489d51076278423d801716760d2c0de8b8301e211ac23681f90952388420f85bc802f20bc00b40318002284c00b882f12f2368c000883b001201a400b882f1676284c4bc8a99019e34544d189d5008620c408980311bee26bc4998c9910c23b7c6ff4043800220ec00485171532033c4ea85c313c211ec09580311bee12a44d68cb31e6207e2018c5170d2e010a00bc001001227542bf87a5000200244ea857f0fb6284c00b8da312f1005e13b8001002e25dc0428831000200244ea857f0f46145c41d8a130d4a0024072834b1e72107c07889d50afe1f6c4f080312416217442f89ff0dde1bb42358983138202a424b8c0d183e02fc4b284c911561e32018c20d00610216000800913aa15fc5ae83cd0002005c00489d50afe1f6c29380691fc62ffc06780850ad6020442f820308aa0752042c0010a2e278441d800913aa284c034857f002e25dc1a587db17fe033c07883cd0d4a149c42f803108aa08340ea841f040634641438c3c80633cac18292970ae9005e000857f0012275403480079a2a2d72000c023000e002426a814100020324003800909aa141400b877d04ee0d2c0188435010a138441a91f7098e27a44f38d01180623cc1828095120e024c1c78146812717f42f8821d04c902160048007035a1352003c023000d00ee234812c800f001c00481370062001c0428135106a27a44f389f11966300c673803b0126337c9df8e9d060a039a09ac007000204d40644085800e002409b8085000e00c4004813b106a27a46598d0122063cbc696814d095904ee0038001019200c40048363007502160038009026e001c0048c4f010a001c00080c90062345441a89e913ce32cc6808c031a5a3a74182809319be039e2ba81bf128d024e00484ac810b005c1048007000203240188009291600ec68a86530d6a016cae78d091cae3854123953904da1c04903403b869600245c88a4b271220d45c0809313d2279cb7784c71966340460195292392130a003c031035e02145908ae1106a279c644974700122cb45908ae1106a279c66f89f119ce322460189e9196631dc50f8001019209dc00b87170efa11ec1828eb102260f8404a85331632241c0738b1d0a16001c618839108aa09641328ef9044621748fb86e1163e00ec59540e780122cb41828cdf1d6214ac47588a5022614bc68a8053163e04ec28a8f00810b06bc00080c90062002404280e71a2a20d44f38c89023e1ee4573974716c5047e5c8974715ed039e00080850efa039c17c8067106a1bc40dc89e913ce) (ReplayFast.packedGroup 6 0x31ba09acaef19762baa086cae328f62ce442e8dc31ec61f6428487770c45037663b811b15362e02030c061175502a60058000811738d42fb403b93d232cc0834007800200ec0038cd30b6500ee04580a90076290c5a08bbd116220d201dc001011602a401d800717c659142048f4f01ba2e4a045c7ff015200ec003932f01162d045ab840906a604d45be8ff3021a27e209acd1516d60004669824c811700ec99780a9000e05140458001026a10243ff8cd30f522c141a98ff30b9e27e209ac1350001051600381378002334c68a80fa826b1ea46698b0081bb1a6c01740a9815200ec0a2821e815300040a28b4106a604dc5be803b265e04d438b87ff000e1d746698b0f01ba300c0548d5719d6053a06ecb571682290c4fc894b2b82019c71a832501b90516404803b028a32846018d5716b21e143098b42828b04d401d932f0dfe187438b8d571e4633ac3ec87e303e61f143e188c10ab615840da801b05720abc68885c7010104d601d8137026a1ea40a28b0516022bfc58584090d4a00ba0a2c007027b334c0004137800204dc0038b7719a603ea09dcb8f1686035457a4137800e3454000803b2aae04d65a08b57290a15145d3403b8076001c099c0010976334c27e412d8002158c179403b8076202208dc2eb145d00a608880010d6a081c21e80ff036618640e58028822347e4000410b8b16203c30c40f181de056201dc08b000e042c01d95431a2a2e4c34d883513d2279c6598c0317fe397c42288010f0a2ef201dc0010216022c0038cd301f6002c02b803b01b603c201dc03b1069042e000808b000e334c07d883513ce300c7e7810900021dcc75b877509de037c12480f302ee035a07dc2bf04a503c643d86430bb63b245fa854706764832073c00101b60204128967309fe28549e140db8326046a01dc00119a627c467389e7180633cc30e847b0076018c06d403b8076039a05cc0010492072c9f3861b0d11009607880250cda109405c40f18002037c27c962700fe156c96040e793ce300c4f48465028a2ffa012c00100fe156ca2692c118ce0094b138d590d0d03961bd800081bf0004961808081b7002496a8e5e8013000c004408b800e00045a087a919a62bfa003c03d000e036c5d887a1106a501c51f8b3f16aa27a44f9808b196622849ec8e3524c603762be8aa481b7001c3cd8a4316822d5ca428409106a33bc4fd89f301160334450888d090d022e22c8960800f0004003808b17622cfc5c596990f521e845868bb5068621ec06a8af115b6002cae2931120822a6435b85d90dc22a52045c08b000e1e6c5a08b8d16fa131c1a98465106a1eb408889e68117001c045879b168241045c6408b8002001c04586b5291e1e6c5a08b8d15e6035641a8c0507c102be000864f09d1022e003879b291102260018b8b0de228fc5d28697106a33cc34240678d5e4452027cb8916f24d040dd4007800e187401e804f265e019c5d88b55167e2dec2048353011220d44f4974b073d02265aa921d29bd019e01e804f265e001c1c1879b16ae08cc46795b30112190c2ed80670e2e2d5c204861d0dfe03244fc894b2b820fd4244404f8c3a02bc38b808b17622cfc51f883513d2279c601804f019311941a98c03061d022e0578717000e18743cd8a4316822df441a89e913ce31dc65980a90822022c4588a9a81532d042328353180651148e48ceb015103160018ff308ae29b205fc0010dfe21ec10483c30c8e0c5c3a440af800611ec003883513d2279c4f88c771966300c4d880af17622e9459f8a3f16f64db496f8f2b0f424a5c1a98e5f1f9e212420988ab0b5902be003879b0113290c04440a9a1c22302045c5e70d3629b490080dd0f79022641a89f1136227a46598c7713e61e6c5a08ba716fa104494f86a5222e47a482b95d1041a06843b4876b0ebe15d44ec860110be209c41c82fd060222f2003d2e7000e00f2042c0010496090496383e6808700041a183c10c76574c607896b0bb21b1c1bc82011a664e4c55e8298800f0004003863b01b6010c8f295b306ca0b2403f80a1265e233c33d8067176202144ff89331cbe1e146ab4085947e333471a86a10d3e2a92033c79b06a620d408689e6809f00ec3cd909328960d4c2328e5f028a400424940438002001c35a948f046602dcad94007807a001c973403d89761e6c1984007800e036c00095b31622010c3cd803c80872e942968af0807b10245d38af30ae600ca003c0db0cf600f411995b3018a0ccc3cd8a43000e04fa01ec0012b660284011c6bd21d100664cc852b01a9005e0018ba500131a5c64a400791621e6c1658ba680070d74000c02300861d74001803d12f200244ea800113ae20ec4f08517000e1df455d8a6f1186249c4998019214e25346598bfb1ada440c66f973d002d010e001803d12f200244ea800113ae20ec4f08517000e1df42a08a4f17fa27fc4938eaf19be5cf42998905112a052c6c640178f9e066c0d540038046000c0048b2d00022c6c2828a1f000e0adc3dc8b1d1a2a2c7c01e8b21064e20d44f4919f19664854009d73d0abd000e009800909aa1eec00184e100022d4401e8435106a279c601850d2dde429c003877d19be5cf494490ed0a65000e009800116a2002426a81ad0005004e0008b51190600f400b8013008600046598bfb10162d446808d2d2206))))) (q (q (q (ReplayFast.packedGroup 6 0x3d47388151027a049c3b98a21014a028c41793b504de04543cb4151802603d400380c9106a27a463b80bb0ee620bc0a840f5800e004c07a80c8824f1dcc9e3877303aa21ec51087030402065c76d808081eb0004079907b2622075404080ff0396334ca9b80f514424b1c1038aa281eb0004718882f03aa41ec04080ff0cd618540d280d701ea049a079c00120f64c440ea808101fe00a4360837d0c2a0f0c417866a817707543f3970f0eea1dcc0b680bb105e5d3c3cb40c980262be407980c90325052e000887b078617cc104833b0682341c25a801b03b61c0c0a98a9501f255f2079c01308ea000400383c101e603241568013106a27ec4f48401196602c40a5814fa6da1eccaa7414b90f62b5cae58c0f00b208049e8886a81e703cc642800101920ab442384012706000400980590782324c12c883513ce300c0648e5f16850326064801315f103260a780c902961ffc9978ca1000e1df46018e87003a2ce2064c01301922be200acc891806001c3be801d002905ce1658b7880231a6c008414b80262be4009814b08e905860f98173283e05da0a5c0c9000e004c096882f02963c8c370813b8fce34bc3e187c503e6452c281918304d605b400d833f14e223f473d873b0d1104b6000882f0fce1f0c3e281f32296140c8c1809d04d650a40b640f3802611d2064c01308ea004c044800681171f9c0448001021a1f140f9861f278603fc1e7809c81131f9c0e9401d86a60a0a009c0891a2a0074009814f05f2066c3b984d903ad004e000800701124b0c68a801d105e4cbc41a89e913ce31dc601811b000202243b9877509f213bc124808101e605dc0c480d7210a022468a808b00262d12044c08b003a022441a89e919663a7c9d34089803a022c044814f106a27a465996530336022c41a812d01922d1a096c08b003a20d44f48cb302c238d448040c98116390c0a78089003a14dc00389e913ce32ccb29869102521c5c06480010cba01541e382a102b61f140ff915c811300040458089029e04b43868b46825b0074997808b2802542c7438a33025902260458b470002001c0e4882f01160074386940113d232ccb298691011206ac0574013803a2ccc59b8b39270a467c0094129976e1a9403040d599160002064c12901920354578412981921eb4094401d803a001c054882f027502261fd87ad2d322cfa00ec0a90116001c3be801d011220d44f88ce7277e053c0e2812d93ce322445880148113022c68a8b47003a11ec044800107a60282044c0071a2a022c41783fb0f5a022200ec001000e02a4045801d134e1dcc3ba92c309f213bc1248081262220bc0bb80f301ae3d5409381db039e1a2405186bb263e149c25b401d811600745a3412981aa2bda00ec08b000e02a4417812900020f04003801d2c9e344200ec12d00fe0072096c00107824c441bd812d048205be125825482c3022cb69414d80021a24343861b02e6156c0a14129906a27c467393bf029a2f4a086c07f0d7a0072045c007037604a40b0810d02ca20d44f4816f01161dcc26c882f05f2066c0eb408b99660ab45a1808b279d05be0008161000e05bc0dd8057021a05942ed81931d6e075451e8e711e4602046888177199105be003810d02c206ec0b2816f03260756961800082df0004086865d000e20bc0b081bb02ca04a42ed81931d6e1dcc3ba864d0102136412481d505f205bc34881d7906a27a463b8cb30c0221249f08b3682df000410280ef0e8e075c1a2881b1c1640b40b7815706e606ca0ebc0a7014619ba0eacd11038705dc52241bb8002058466981bb032506f600085db0cba0f1c02a88dd26920a7428e81af01de15ba0ddc12902c204342ed80070ffe1df44178e7b067e20d44f489e719663c8c37081bb036f34440db41bb876e066cb1541b79cf60cfc3f38d2f0f8606bc2ad8d87010104a6003810d02c206ec2ed932f0382015c09481b709ee06f43c7881a837b00040de80010bb6193c92c8d15087507062ed8e73037f000407e96a1263906f617482e7114506ee003810d0bb605846ab87d9037232dc96341b98002176c32792591a2a02bc134850307a6184421d853b0e2106be7059317003506a600085db0c9e314c0d491e50e060d94705833f06e906b600085db0c9e49640d580af013a4b1cb508e7a8357000468a826904820f4c11782b30875066e2fb869b166e5c5c5ba41979a221c0c6684193855a3a7c4fd416b8d3602aa0b0c001000e0434005882f0bb605844d38057147a00049618eb701024c44713820710f62fd451087750fb209241bb816f0366034468841618002001c086800b028a20d44f48cb302c220bc058869114424b2c0b3c87b04021c0c58441638002490c68795ca82c321ec0aac7e717e90516a2a82d8807700ec41a410d821a05140a7814a82a313642cd414b906a27a465996eb13e622849978519000e58cc3f38819063a3c8c7b6820e828b0004086814f106a279cb7589f119ce300c68a932f02960eec0a893bf19c605120a5d6eb0a3220d44f48cb3000e3c8c10783851c6904360008007001620d44f389f11806322467393bf029e043409a814b134e055406a8b8e82ab1f9cb8787750ee608b405d87970a7218a20a7c82f000d053609a814b81aa051641a89e7180627a46598b891716337420891e92ba2445c23291c9041a) (ReplayFast.packedGroup 6 0x114c005850d000e04ac1dd84e1033617ec41a89e913ce27cc63b8c031142329c7958ce310be33ac370854d04261014024829480bb01740348007287e043e00095b100923444050c0050362156c11440698002001c02e8c53078e01540de865d0bb6582c46e953d0a9202042688d11089a01a408784071ea602846929359048205641bd80d90802000415680550cba176c2a484d9037a314cb668d390bca18146898846821f1bfc343406980020f1c02a953d2c1602040de806900920284203405d8016017408780e181c21ebc0a78117906a32d405840e18a320384ad940a980020124054410f80020f1c0058007230a100491c8119055a1ebc4fd405d80020f1c02a953d00160eec28c8007021600e4156810f105e0eb49a482c11dd6100460389fb13fe27e43b3898318864d34a6f811b00b9043e04680b113fe33cc086cbe10cf500e60008007009202a4003804900720ff418883f919da11dc34781db0f82158c0e784b08217000400583bb169a2de4b66882f2a32329a054c2bd25a2088491c408da6da1e6c2d340398002001c91c85d7000e01242ad881714aa1a3a005c00100160f0c0038ee108520df401c8ee501dd002e0468b470002002c046c0a90002011c0a58001000e10a41e18ad7297e011c149814f030e56cc04685e7011202c40a489f8811b00040038429008e52fc1e18ad72b66061c0a78293065621144ff89f91402260c64c89b1011a20bc085936f16d214d42a8410b8f66576c02e8b62815302a423a404b800210a4087400b808e2be2003c0070096535c0008cd3000e012c00580ed978a1eb4b6d40a18d6e1c042a9868a80fb045c1d4404b8096001c7b0800b009602a4627404b8016001c0259601027a1eb413c404b8002002c023813d15f100fe6298000802b000408680a080170004003800b29ae334c003800b002a00fca6b8863037a1eba01fc0070016005441787671e45002e0008015000e0e5c0d5807d1ec2002c01f8adb0412012c0ea8e7101da1fb4705810b0bb2227c3b98a9509e6077407782d082170004104916901024fd407c82d081db21ec7c780a794ae0002025c001000e01f40e1403f800201f40038f610016016c00a83970356029c331804b08ea075473880810ee6358427980ef007e05746a1971c814f0004003839708ea39c483d93111c6200fa03ec001035600540038397068601f443d808528aa01645248820810b000443d8343008e2b6c2678ad72622176440c934b1c16077c54a407d802a04f40038397032e06ac085814b00fa032433580a7010a1a940768089016103b600389ff193212041d58134814f000409e84eb014e1f6472a80d10d7a2dba068c0a10001029e00080ed014101f609e810b00fa1f645ff84c080fb029c1a18015103616142c381bb021637440038397032e06ac0688663011201fc162807d027a050c0fe815702960ab426b85090bdd055e00080ef205a055a0a1c01b04d6473c9db84550b4a4aa429f8860814f00540858007072e02240cb800126220d0c40d85dd014e4f441638c69040656bc04040d1835600540858007072e065c1a1814310361f640688e0a8297017c19840d1829600040b684f11566034435e416d800203f481680d701a223f20a5c00126223bc46124143800203f40a581430bba080c9e893f0829700042c385851565042e0008015027a06ac003839700160324085814b0fce05b20a5c0070192052c04286a504f202c44ff89f91306046c1f9416d80020d0c7cf931102da05bc28e879705120dea0b7c3431f3e065c09e8001262205bc1bd416d8002324ca9e816d2e1d073eb6f8000821700040cb8343014200042eb84f710361f6472a86bd0215070e7b0800b08e906ee3f685cd103506ae4178014832f00041349456802b0004003801529ae334c0cb419b874a14320cbc00703270e9433d417796022c2c23e8b0482970eac2734147aac620720a0c00115b60cec1a081151a22052cb3d8a94822b1c04305409980024c44ae995cb27a20c649c8408587562ba2021c001068621ec31d91e5010a010c14c93d10132080461780a0814700042678ad70146077c23c93110bb255a2051c00119b22b5a00ac001000e00547b0800b01f50056000800719a6005405140c987562bba051c3ab123e2bca00ac00119a6002cad940138ba21fa440d40078026005426a81470026005426a8007014604540648350822b004c00380a3002a13540fa85a9019214340008d1509c244e47268ceb04261f64961882f1e7e10d40408835098e32ec0c489e913ce27cc31780951276300c45088e3120e397c658825d0b25032600089a70281028e009801509aa1eb4198401d835a059200ac0130ffe07d4003877d106a279c601801c8027000400980c9022a001c00980c9002a02ec0bb80a30ee6136496581d7105e0be20bbc0010192004c00a81d50146334c3b993c702a6344425541538a3256fc2054015800205dc0008007019241ec0ea808101fe054c00987ff0146334c417883513ce064c98e801483271464205417782ee03220a9c0010192054c0bbc0130229054e00080070192004c0ea80bb20f6020407f86c10c3213d473881c28147028c0648013027a313a0a8d5370001049e2f2855e822b334c62740f580020f0c3298a0e814b2d843df8b048147000400380130192)) (q (ReplayFast.packedGroup 6 0x4f4a6b96cb13d231dc659895301ba046c42487cf0fa200dc022403b8136041a001c02f021a002c007800301da00ea001c00f021a00bc0948bb700061df4005800707be0184076883509460712094c82f000500be0058129036a00bc422809b93fe33cc09e96ca805f08740da8003025220bc005810d027a535cb65802f13d20b7463b8cb302360c1402789b300da026c20e8b4c843b000c417800f001604345ad8b81175611f45c841b5800604a4417800f001604342df87bb027a021a094c00b001e04a40da884513fe33cc10e41b5801e04349b687ad0b7d04a60078007021a000c03080e9036a04a4417810d0016003c5db809b043b03b441a409b801627a44f389f113e6017c63b8c031362228423e809a821b003c0868363021a003c5a340b383da1914059410d801e002c09e821d15f103a617a85b8806f04ac6f7819900de0ac44b988cb0b3203a2001c0370006002c007810d2d96094ca68805e821b04f4007800b006e000c89a9607091611f48d14037801e00dc1b1824a806f088401b4003801e002c128824d0c3a2e84086864114b62f8435289e913ce27cc4d98c7718062284675800284a7003c5ec4251827a092a127d23d01dd0936125800f04421ec2125c00f0465026e82b800382560e9422f885f00061012000c09b000109261a38000813f027c0004247862e0002080c1010001091618480008487093c0004241a686000210ac215000108fe39880008007000c2a6423d96de000211dcc0f000108e6588800084632924000422f89d20002115c531000107460e880008453000c342422795b600020cfc003033d088e142800084430dfc00042198432000210fd1ed0001072e0e58000843b0eec000421b80060b0a10bce270001083e2f9800084131c34000420387d600020ffc4bf0001027604e800083fb46e400040ef81de00020fdd1e5000107e6738800083ef0d840004047808e00020fad5450001047608e800083db2f4400041e1aa7a00020efd49700010776ad8800083b352fc00041d7a79a00020e9c8a30001070e9a4800083834c4400041bf9f7e00020d8c003115d06ae91c8000834f48ec000419b9eca00020cbcecf0001061e49c8000830731a4000417d9126000207fc0ff000103f607e800081f303e4000417b980200020bbc381000105c61be800081d3000c074416f886200020b6c433000105ae214800082bb0ddc000415784a200020a7c2490001052e12580008217090400040eb87820002054c3c7000101961e18000806f000400583bb2b65003e0058037001e0d44075400f800202a4007800725860192075c0370266003a054c037001e04f4190800b01521ea41a884ba8153001c007813d001600dc19080a902f90196738806481831464024953506be2ab463387c10d1d00de0008037000e003c09e800b0ffe04ac07d81d501d60304a6b8e71105e20d44f48c770236042c032cd110ee6019467c8a4481d7003c09e803703aa002c0a940c180024b0c07e907b2472144a01bc001000e002c00780eb0cba176c0a580371a2a334c3ae87ff0181052e0008cd303aa193475b9239010203e40e5817502961f9ca92414b80023adc91c81d502865492060c00b29ae04ac52d8641018220d20a4c00119a64b0c13881431d6e3b44a4b9563010205c441e4143800254d49618dfc8183000c34d85e7000e0f7c4f48cf318ee32cc4a9887524da3fcc90a82dd0181043622f8a5a82172a6c02240c1954a060c2bd85710c0e29040608fd2806f001c00780eb03aa00dc078cd1100c903ae00080070016003c0548cd329ae34543ff812b01d620d44f48c7702362a6c2ea40eb8002003c6698d1501d62c143d48f1a81d70004003800b001e02a466994d70ffe000466985c9034d02a6000851919a600dc05480491da20d7c07784c52ac500de0008eb7258648e4040817901f2072ca92400f806e10bc01b800f08e902b600086b5291d003e0078037015a03ac00594d725ce05ac0508bee81d700dc973800101fa003c2ed865d000e06fc92c80b5258e1b1c9e6881b10420914705873f0e5207040bd902d08aa078205ad48f000102b600780370016535c41a89e919664b9c0568165016102b6003869123120196032800081430594156406580920282007c03708ea00dc056800b29ae14bc00383df25ce1df44178877106a27a44f389f112a632244d88b71095e216c1818065269a003c62140ad8016146401b800700ba535c9738385007220d44f48cb327922112043c177160d017e0438b5280bb000407e86572be6185c36086bd09da02049e68245020a2f4201bc0370662017c0008007015a314c01b805d078e002c02a865d0bb623742a484d1042603ac226923d023a03c2056c03708a6017400580b4806f017401b810b0002314c3ff800b025602b43d785e70d3620d46f789e9005a2a6a085c03700ba00042ed865d00aa152426c81bd18a6002cb66869b213231dc4f4810c806f00dc02e800b0ffe042c3d781870b9202b2085c001078e002c8c284010f5e061c34b802e806f0174000800b07761ffc085813500d220bc0a18037055a2e7c01d40378ffe1f9c01b414396a639845c440378dca0b8c1668037131623845a74135974a1b94a6f40698f362e9c5ab86e5074a0b8a02ec00700ba0cc4034810f042501a602f80010006) (q (ReplayFast.packedGroup 6 0x18c03fc82f0006004c3ff800d0efa50044f383b725e6063a031c69100260034003882f007a00dc32785db015e06e492c810b04d21fb42b494c712ae070c04040378006218c01b403d8026000c0068863035a00de43b845f0415003e0098003001e218c08b80130006001c006800f10c60ab42fc8691006e0164338940113f627c4200819d0836339c00b93bf02fe05e401e87170ffa15ac040833f043209a40a7403d801a001c009800f002e05fc705882f00061464335822515221c4c2d88ec11dd6140c19f82c0806f004c0018863001a001c0d4851913f6100400b817f1c1600dc30a817102ee186429e828f103d00de006800701fe00dc0a5810b010204142ab8440806f0034003817f1c160394093879505160e7200bc31107f233b43444013806e003600b8133001a005c00980fb005b000c00381d51d6e3b4400dc1ab01020f7410b4013827a005a006c03d002e001c0cb80fb001a006c03186410d36179c009807f08f60f7c41a8def13d205bc01680e318ee32cc84c884900d306ec4224063800e05ac00181e700c603547688d0b020a06d2031c2070319006e00b803d0026001c0cb864101f601fc23d83df2d1a20d435289e913e205bc63b8cb319ce018c424884505ba3b4400d90990af6031200dc00702d6006c0e58177020a055ca92401b800e05ac001861b003619940c3401b81b205742ef4013802e001c0cb80fb001a05ac03081d504e23adc0ef8ed10102085c0868175003605ec24a8012807b04dc00b402f81fe044200bc017032600f401796cd119e08cc03494f1011b000c41a89f119ce4efc4f48cb318ee001c078869b153642647f9926d01a615ec3b4882c80d3005c0c9803d106a27a4659802f2d9a02340588017005e233cad982330a3200e40348134802f4b9c1198343000e05acad98017020e21ec75e8e010475041e01e802f2d9a000c04680b1196a04fa00bc47b007a00bcb6692e70466000c00383df01ba023400b8d39027e27a463b8cb31b6e2124422857b0435005e001803d005e001c973823301ba5b34046847b0096179c09f89e919e631dc65988752132041c3b48016805f53c401795b325ce08cc404800703ba061415e82150f923bac0d584f70b0640520c2c63d000e16bc0c281ab0102069453c831107f213b423b81db039d061631e84f70bae185c5e7809c805f08cc973802f000e56cc075819b03ee088c1b2800301a208ac04e820302d654946368ec7030a060c54681c483d3025c10941e5800e065c14041e3846e001a03fc0070006065c7b0401f97862dfca5e8305003e36aa010c02116b101b63ec82592bd900860018af5171e52f4089802110be3a141808986809f20bc001800703a605b409e83dd00fe00640298d11035602040bc81b48033000c4f88ce7277e26c44f38c8913d232cc63b8cf3281a017cb9e919f009e4754794801903de01b202fc05f169905b60038003022205b407f824283a704f4078851906e107460018b752e8e2ba204bc13d2e1e1f9c1168773013e1f0c3cb8f3f17d6025a0d3c1ab034d071635e85570d0d069e1fc83f702f2562a010c00303ca117401084890802036412140c1aa6a04f402480f10182168c633868f0b0606aa07bc63b03f603da03fc07f02ae069a0e1c0ff03ad06ee2bd81b082df000c57a40d38bce034a078c0f102de06ea06ec87b00c205ac07580dc837701242ca80f0805f00bc4044181800e043c00781e902d62024153867f030106d618881150d11068e0858c2282b7027c00340e982d603ac11180d100761b1c11e82450c1a15641a4878f09ad0016074809f1aa605fc00286bd0d8206ac5578080800b165c0028ced0ab607d20a7c10504d6157400d41198fce495c9638f57015d003e003800f023104a60bd829d14e9049e0bf92e1276e09b428e8104806f001c0b5800301a20d0c0dd81d114ea21ec01b83f8824b495c0808f5714ea08ac07f82ce824702dc12d401985aa006208cc119009206ac1fe861f03a5043e08c804903560c441fe85a3056a13ea086c16b03fe11c41f7410380063ddc09140f9847a08bc04082b5064503be003816b00920a9c546817a81bb0d0c11a807880c311bc15d821e807707dc11540379d8e060a017c00703ba000c0b580eb0686088c068822b048a54d4278855909ae09d428d8059053d003e0038003021e077408c80490356034404083f901fe1b041084003801e000c005c4d502061eec09e83208007018401d802f0006002c007812b000e00dc09e81a30ee61dd4b658c4f095a136427c84ef02ae053c4f481ab01de020406e820502ea1eec0d98649160900de030803b006e1df4017800b001e03b40e2809b8f5a063a030c003001e00fc1b18b468077000c007800700762d1c62787730eea13e40ab81ab1a2202040bc80f9040a06ca01dc003006e002c0078007015204f457c80ed0cba015441a81c313d232cc01d88450d2201843d68bb329be1b841df4061801e00dc00380a9027a2be402a800b0a6e000c017865d015a03b441a89e9196600ec422869102b6078c5db86af108e31dc08d89f311422d6c96b8b910836123442f82f7024d00ee2dc80e905f605fcb2a8124806f003c01b8232805f20bc017800f006f04f4006402f905e092a001c00b021a00bc001803b021a00bc09482f900060044005800f0256) (ReplayFast.packedGroup 6 0x2dc0168d10806f000c000897713ae033c204875118221a6c2f38ff306b60d6458a8f8b13fe1f843f186f71306286453240338002000c002802b12ee001c4eb80cf08b210242bf85410ea200cc4bc85e504fa020c5918abf13f21bec37c893d1c6a48541f28d57019a0bf42ba40338002000c01589770026001c4eb80cf081215fc2a087510c8e09f460886ff0316176c46e80550a9213442268d510d0d00ae000802b00a2000400380130afe150431d81fb0066062a01ac1eb229900ce00085db06ca00b619f881b0fb22c52015c013007e202435a863b0245004e000800713ae00442bf85410242004c007402192662b0a009c0011426150400980010006001441889d7019e116413e88631c0a4b3c019894f0afa1f543558933041a116c63a40138002150411c818a800f004c00389590002037439c4007800215fc2a0800f0002001c01080130afe000c00089770bce1a6c2a0827d28aa00044bb96e7134500860008007004225e437885ed0026089c2bf85410ea21c3a011c1470e71008600080130afe150400780eb0085004e00180050002001c23d85410afe284c008801307be05ac010897705ca25fc4fc8e6d2ba21f54062402180021504010800e801338ec64c8008804305ac092956308e205ec0e68182803f260c004400d801a28da009c00110e6001e0008007003200042bf8541001e000439c800101d609f40098977000e21ec2bf85410ea2091c00f89790bca008441881670226558cabb92430a1e268a010c001008e062a00fc87b01d6091c05186ff0d12353c0a6938f038205c200cc0f10e71004e03a80078002284c0038001002201240258d7902f500460008738800f00042bf85410ffe033c003878b001e000450989770a5e011c418800100061a94232854123d24a5c42f87e30f0a125c295897b002227fc5008983126626c472f9059025e04c430484e50ce5004600080030a8257440008003000a150403384110341001e00085410afe001c007c79f146d0036000879f0a81001e00080cf1426001c005ccbb12f1001e000857f0a82062c01180d0800b00044f040038a2e0006000800b000600340038001000a139c28683bd105e10d42fd816d022617d40078834800f0004002800d0bf6001c743882f0869001e0038001000a003421783310f66112c2fd850d0006139c0d4882f086a17d46f48113001f279c6018c8910be01b47424007800a003400083a2800b0004006800703d2001c006816b0002000c21783310026018c27081630c1e279c417804c8003000c002800f00220084514883513d231dc7488003000a0084514800d001e000441a89f119ce4efc4f38cf3003220bc256804f003e2d62010c003000a3d8423d8011000e0f7c41a89e913e231dc6598ce7277e008434d8ff3005629b2010c00d000e027c002966100022f0a008c001003200144b64001800200140018f61005a003400780110ffe00d4046883513e2339c4f988a113ce300c3be882f004100d6002800f002200040ea8152802300040168003000a3d843ff800d000e0f7c23d883513d227c463b8cb319ce4efc00881e30d36179c54d8a6d24da18047f980e3037500b600c800501490046003800f001a025c0b581f903aa0044a928179020a3b9406f4001806a00b40078eb7000e06ac00c80050006000201ac00f001a075475b8081031211ec01a882f00320be400180051ec2001c1ef883513d2279c63b8cb31912046c0e8869b0c0201a47f94011800600147b087ff00320034007877d002220d44f481730ee631dc84e4035801e00340ea8eb701020064001800500ae001c41781e302f2199c094402d801e00140068007012e00b200cc00f000a003400180071a2a313c83d802f035605c40f283dc801f00148c4800515aa2d1c0068003105e003c05580191452023441a808713e2017c3da89b126da4dbc1e24019800a003c0558003001a2d1c4178ad51ec20234058803c801f00145a38475001a20bc56a8003000e06047b081190161001609e800f2bf2003c0018005176e44944f48c77196600d4076801924da1a6c84c876906de063a00cc9e71912000c00680070346003c4178019006e1b841df86b71a2206ac0d382b502964f7c7754037994e537201ac00707be11ec01e8a6d0d36316c7f9802b908a42640cc81ba800b00340078af9000620bc002802b2802279c644809b023d00ae003800d0346034401d84f7013a1564af84005800e003441781a3001e2be40018005013e0724a008105013a27a406b8cb31eaa0244422400f827a003c03f802b006a000c43192cb022d00d6015807f001a003c41787ff0006218c022808d006d00ae01c943f00720ab403f8003001e09dc29788632802045c4fd89e713e2067467393bf0b961c5c5bf86ad16b2106c03781a1005626a40018c0308be329c42f8ceb15ea00d437e81c70a5502261aa966c807301fc007800701e2038428c803880ff003c03f806381d6018c044800c80ff001c006800f052605ac0b1807f0d36179c3ff800d0006001c1ef882f0162032417286e512fe27e44d5871d09ba29b47f98483108902c6006877d106a0b2c4f38c89020501fe075800f01de018e003816b0006061c64d8170807b056c006400f801e00f403f800c807b018c00780130006218c08b800d105e00f2031c00f001a)))) (q (q (ReplayFast.packedGroup 6 0xedc1ef89f90189006600085410046003400c87390002268c0158138803300040068979004a20c400e886313ae008c016802f0032033a017c00319220f82016c0010006008c2ed8007003a1ce40508d2f035e39ec381833f036d00960008023003a15040048977000e00344bc85e5004a2aec00887e701e200ac51b86552232000c00089d7019e102413e875b07ca0c7c49e8ceb061900ae07880070fce04ec19c8114804b0004011801d0e72001c0de81648047000400e802193ae00241c6401f800225d200ec0010a82006c006801d003e268c02c813910f6002400380eb068608c40f0881f1a22059c705401f80020a9400d401d8002003400d887b0012001c0328085003a016c0a0820f0382176435b8a950e06008a00ec0650bb65624ab48114803700040018005001225dc50986a508f6006c418800d12f22cec6e48c990451006e0008003000e00244bb8a130d4a11ec0958065105e25e42f28a871b5a0364007816b02e1003e0008b9c8013000400481d5003a03dc4bc801b001e112200ec001001e284c4eb89810037000439c800f000e002468a801783a602ea007c001000e002483d81d5010200bc68a813d01e6070451b81cb001e03d407b92c7040e20c44bc861903660d5c27a8175019d003e000800700123454017907b03820754040813d146e03cc0a88831001a25e433583570c2a3a1c06781a522f10026000800f00122aec00680728027000455d8013020a005a009c1ab10c21b840e28d24801f000400980070e721f9c0924009800200240038031002500260008007142600244eb8caf154d00260008003000a284c007883108f600344bc80090002000c00689791676284c00980070efa0cac03d40138002000c002800f106215042fc80cf00261c5c00d89d7081211640068979196224c4659893b1c6a563c6668eb31d0e1f4c0c887fc8037000400d8a370026033c0078831000e0514006897906ae022c39c401b8002000c00980cf001e20c4003801b13ae11640068979196224c4659808f1d0e0074096401b868621ec8fe88210bb20262009c0011426033c006800a801f000439c8013001e001c3f380348027000400780ad0026275c00380cf08b220bc039400f8002004c4eb8a131302000401580010026275c0678459001d004e00081d9019e1194113800f970600364178007800215fc003800f003e004c006801b12f21ce4000813d146e030c09e85db12e2050a00dc0010e720004003857f027a28dc0618007003e04f400680130bb63adc76881d50292006a006c0010026275c006838c8027000439c801f02d60034007800700c2008443d8013004a558c3f4810d0402204c79b80791da21d340328668804b21ec030816b0f86495c08083f117ea29d424d84950ba6155412440218002000c002816b08f625dc34d85e707be284c37282e512fe27e44d584dd1cda3fcc38e81950361007e0008003001e001c067800d12ee1a6c00f89d7199a04f44ff8021146d007e0018001001e007c4bc86f1000e00344bb869b0afe00944d1850f18724ad2012c001000e003c006801f12f21bc44bb85e7019e3adc76881d504fa07040408465042e05441cb8c291061007e000873900270004003813d146e003c006857f0026036c06140138002000c0028a1308f625dc34d877309b2007c84c400f90120004003800f0026030439c401380021ce40018001001e275c06784590812001c09e8a3704fa2b0c253885e801f0004007804b0e71003e00087390002033c5ff8001000e003409e8a370afe1f643f087e30f8a1f0c0f982a30ac2156c00786ff017e039c35d81610d11003e000800500060704067846504fa25dc23d857f14261a9405388310ada24c449a8933196624ec4d88229222e0fb493286e1089e009447380b9017a05a2006c001000e04f406540078002003c4bc802d241200040018541001e25e4016800712ee1a6c2bf88030f063c62003c001001e00b400980070afe1ce400085410066003201ac0b524ae4b1a006c001001900ce000897913ae1ffc0ee8033258e482400180392b1e1f843f18035108a212420e8036806b000c00286a10d3e083401a4039800225e437889ff193253f40578e23134500d6000803512f100de0008003000a25e406680359d5e15d2019c001000625e43788a13122658d400185ed20fe1a5c378882b00664c844c589ad1a9a59643cc91a88067000c00287d512a206844ae89aa805b000400980190002001c0078506805703f402e80b300921ce2007c0010afe15040078001006600b40158013000e15fc01a873903ba00e201ac0011062275c2a0875112ee218c55d8ca70dee1bd46f58003000a1a6c01a85e70a6615d4066803724d900d6001841d006900e631d92c703f618440408581247a03e2019c033005b000400389d714262604016402b800215fc2a0802b001d00de50689fe806700cc009402b800200ac009857f0f161ce4054803f0c8e176c46e80550a92047428d844d049e0562019c001003100ae0008013000e275c0168011024203f412081bf005616240d586371aaa075a016c0010026001c4eb838d0002043c39c402b847e0902009c0010afe15040078001019e001c4eb857f0a821d440158977006620c4009968f12f1004e0008007006615fc2a0802b006e004c0c580010bb6) (ReplayFast.packedGroup 4 0x68c009897713ae20bc4bc854104ee1f7c3ee80211266326401180411062218c04a8113132a02241c94023801a00040d189d7105e01540548ca7003e1b8432e83bf0d6e34440d3827f2caa4d6a010c003000a00244ff92152b1e482c75881f0802700340e4809d020a004c0f68644803b00240018001002a275c2a080cf04fa509c2048e4d13f21f646329068802b003404f8001001a20bc0238277019e005413e8bff001200044bc89770bca20c408985410fbe1f7400d8933193223a482c804100e2552a00dc009000600144ff807c8033002400180010f9a04f42a040178efa0032007c0090006009c7848e3a801b001c00080090afe2a2409e87a48013001c00089d4800f000400789d7001a25e473080010e7200640078007002e002200cc0010e7200640078009000e04f40b2401980020084007c0010e72006c0048007012e01aa004c0010012275c00c800d1cc225e2004c0030002006c007800912ee006434d85410046268c576801d2131008e0008739003621ec0aa8006803b260c4ff884b080204e443d800701d60d0c56b817d00b208041188e0b103d003e00080030a82001c39c87e708f6003c43d8bf513460ed409c400f8002000c00285410fa61f54004897700321a6c2f380070efa1ffc50986e5033e260c4178979001e)) (q (ReplayFast.packedGroup 3 0x27406b400b8002002c067846500020054039400b801a000400580cf105e25e400b80191c1a001a00cc029000d005e0008007001e28dc68a809303aa25dc0a885e510620e9cb3483e10df224cc00d400b8002284c067800b002b20bc00640139a220efa003c007168e003e09e800715f200040068013001e25dc00a89d71cc22a9a00ac003001a000400c926d13fe32640238831105e25e43788dc8801f001c00680010026005400c882f12f2003c31f80e90891003e0068001105e25e43788541041220c40078a1301d214a200ac00d0002033c03b8013800e2be400080151576217c00680090002005c00a8abb003a) (q (ReplayFast.packedGroup 2 0x354c0bf801f00a604540d58eeb25a20ad400940058002001400a897900063a1c90484550fb20402002c00d013e000e0048003000a00040678007001e28dc13e84650016275c32a8409065246bc182875b129e25341518933196624ec9758d9f237e3acc67590e1021209640af80c7075207f45328977097a) (ReplayFast.packedGroup 0 0x11000200144eb801512f2398400680010006005400289d705ea))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2471401 : (runProg 6 (evenMask 217) (s2471401,get4 s2471401 0) p2471401).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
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
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1029 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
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
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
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
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2865 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3771 := (m.bitC 48 3 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h44 h52 h53 h58 h59 h61 h63 h64 h91 h118 h122 h123 h125 h191
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u52 Z2860 52),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z775,Z3878,Z775,Z775⟩,Z1481,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3313 u127 127),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u52 Z964 52),Z3962,(R u52 Z964 52),(R u52 Z964 52)⟩,Z1593,Z2306⟩,⟨⟨Z468,Z3498,Z468,Z468⟩,⟨(R u7 Z1129 7),Z4035,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1742,Z2410⟩,⟨⟨Z625,Z3708,Z625,Z625⟩,⟨(R (R Z1320 u89 89) u122 122),Z4119,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u70 Z1938 70),(R u52 Z2598 52)⟩⟩,⟨⟨⟨(R u65 Z31 65),(R (R Z2911 u116 116) u118 118),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z806 1),Z3908,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1500,Z2183⟩,⟨⟨(R u71 Z310 71),Z3339,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z1003 u116 116),Z3980,(R Z1003 u116 116),(R Z1003 u116 116)⟩,Z1624,Z2339⟩,⟨⟨Z513,Z3550,Z513,Z513⟩,⟨Z1170,Z4053,Z1170,Z1170⟩,Z1778,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨(R u70 Z664 70),Z3749,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u27 Z1380 27),Z4137,(R u27 Z1380 27),(R u27 Z1380 27)⟩,(R u7 Z1978 7),(R u52 Z2652 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3158,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z873,Z3926,Z873,Z873⟩,Z1522,Z2253⟩,⟨⟨(R u1 Z373 1),Z3390,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1053 u69 69),Z3998,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u1 Z1647 1),Z2362⟩,⟨⟨Z557,Z3598,Z557,Z557⟩,⟨Z1204,Z4084,Z1204,Z1204⟩,(R Z1846 u116 116),Z2479⟩,⟨⟨(R u7 Z700 7),Z3787,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1412,Z4156,Z1412,Z1412⟩,Z2025,Z2742⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u27 Z913 27),Z3944,(R u27 Z913 27),(R u27 Z913 27)⟩,(R u63 Z1543 63),Z2269⟩,⟨⟨Z433,Z3441,Z433,Z433⟩,⟨(R u70 Z1086 70),Z4016,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1704,Z2382⟩,⟨⟨Z590,Z3644,Z590,Z590⟩,⟨Z1275,Z4102,Z1275,Z1275⟩,Z1892,(R u52 Z2545 52)⟩,⟨⟨Z735,Z3840,Z735,Z735⟩,Z1431,Z2061,(R u63 Z2823 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z10 1),Z2869,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z784,Z3896,Z784,Z784⟩,Z1485,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨(R u7 Z292 7),Z3318,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z980,Z3966,Z980,Z980⟩,(R Z1610 u64 64),(R (R Z2325 u105 105) u125 125)⟩,⟨⟨Z474,Z3509,Z474,Z474⟩,⟨(R u71 Z1142 71),Z4039,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1746,Z2419⟩,⟨⟨Z633,Z3716,Z633,Z633⟩,⟨(R u27 Z1334 27),Z4124,(R u27 Z1334 27),(R u27 Z1334 27)⟩,(R u70 Z1949 70),Z2607⟩⟩,⟨⟨⟨Z35,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z35,Z35⟩,⟨(R u65 Z821 65),Z3914,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1508,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3353,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3984,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,Z1629,Z2343⟩,⟨⟨(R Z526 u91 91),Z3568,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨Z1181,Z4057,Z1181,Z1181⟩,Z1796,Z2464⟩,⟨⟨(R u70 Z673 70),Z3757,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u27 Z1384 27),(R Z4142 u53 53),(R u27 Z1384 27),(R u27 Z1384 27)⟩,(R u71 Z1994 71),(R u52 Z2656 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R (R (R Z3181 u58 58) u61 61) u64 64),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z880,(R Z3930 u53 53),Z880,Z880⟩,Z1528,Z2257⟩,⟨⟨(R u1 Z382 1),Z3413,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4002,Z1057,Z1057⟩,(R u1 Z1655 1),Z2367⟩,⟨⟨Z566,Z3613,Z566,Z566⟩,⟨Z1213,Z4088,Z1213,Z1213⟩,(R Z1851 u116 116),Z2484⟩,⟨⟨(R u7 Z706 7),Z3816,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1416,Z4162,Z1416,Z1416⟩,Z2035,(R (R (R Z2751 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3301,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z928,Z3948,Z928,Z928⟩,(R u63 Z1550 63),Z2273⟩,⟨⟨Z442,Z3467,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4021,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1716,(R u63 Z2388 63)⟩,⟨⟨(R Z602 u5 5),Z3653,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1291 u58 58),Z4106,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R Z1904 u69 69),(R u52 Z2553 52)⟩,⟨⟨Z749,Z3859,Z749,Z749⟩,(R Z1452 u61 61),(R u57 Z2072 57),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2894,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z790,Z3900,Z790,Z790⟩,Z1490,(R (R Z2164 u105 105) u122 122)⟩,⟨⟨(R u7 Z296 7),Z3323,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z989,(R Z3970 u53 53),Z989,Z989⟩,Z1615,Z2329⟩,⟨⟨Z481,Z3519,Z481,Z481⟩,⟨(R u71 Z1150 71),(R Z4043 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1760,(R Z2432 u127 127)⟩,⟨⟨(R u6 Z642 6),Z3724,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R (R u27 Z1346 27) u59 59),Z4128,(R (R u27 Z1346 27) u59 59),(R (R u27 Z1346 27) u59 59)⟩,(R u7 Z1965 7),(R u123 Z2638 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R u123 (R Z3050 u91 91) 123) u127 127),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z845,Z3918,Z845,Z845⟩,Z1512,Z2201⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3376,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1035,Z3990,Z1035,Z1035⟩,Z1634,Z2351⟩,⟨⟨Z533,Z3574,Z533,Z533⟩,⟨Z1190,Z4061,Z1190,Z1190⟩,Z1800,Z2469⟩,⟨⟨(R u70 Z679 70),Z3762,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1388,Z4147,Z1388,Z1388⟩,(R u71 Z2002 71),(R u52 Z2660 52)⟩⟩,⟨⟨⟨Z163,(R (R (R Z3205 u118 118) u122 122) u125 125),Z163,Z163⟩,⟨Z889,Z3934,Z889,Z889⟩,Z1532,Z2261⟩,⟨⟨(R u65 Z396 65),Z3424,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),(R Z4006 u53 53),(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1670 65),Z2372⟩,⟨⟨Z570,Z3619,Z570,Z570⟩,⟨(R u57 Z1226 57),Z4093,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1879,(R u57 Z2490 57)⟩,⟨⟨(R u71 Z720 71),Z3823,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1420,Z2043,Z2768⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3305,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z948 u91 91),Z3954,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1563,Z2280⟩,⟨⟨Z451,Z3472,Z451,Z451⟩,⟨(R u7 Z1113 7),Z4025,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1724,(R u63 Z2394 63)⟩,⟨⟨Z609,Z3666,Z609,Z609⟩,⟨(R Z1295 u58 58),Z4110,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u6 Z1915 6),(R Z2566 u58 58)⟩,⟨⟨Z758,Z3863,Z758,Z758⟩,Z1457,(R u57 Z2080 57),Z2844⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z2907 u116 116) u118 118),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z798 1),Z3904,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1494,(R (R Z2168 u105 105) u122 122)⟩,⟨⟨(R u71 Z302 71),Z3331,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z999 u116 116),Z3974,(R Z999 u116 116),(R Z999 u116 116)⟩,Z1620,Z2334⟩,⟨⟨Z496,Z3534,Z496,Z496⟩,⟨(R u71 Z1156 71),Z4049,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1773,Z2439⟩,⟨⟨(R u6 Z650 6),Z3739,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨(R u27 Z1376 27),Z4133,(R u27 Z1376 27),(R u27 Z1376 27)⟩,(R u7 Z1973 7),(R u52 Z2648 52)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u123 Z3085 123),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z860,Z3922,Z860,Z860⟩,Z1517,(R Z2218 u105 105)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3384,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1043,Z3994,Z1043,Z1043⟩,Z1638,Z2358⟩,⟨⟨(R Z551 u44 44),Z3589,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1196,Z4080,Z1196,Z1196⟩,Z1826,Z2473⟩,⟨⟨(R u7 Z691 7),Z3773,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1392,Z4151,Z1392,Z1392⟩,Z2011,(R u52 Z2664 52)⟩⟩,⟨⟨⟨Z189,(R (R Z3210 u118 118) u122 122),Z189,Z189⟩,⟨Z898,Z3940,Z898,Z898⟩,(R u63 Z1538 63),Z2265⟩,⟨⟨Z421,Z3433,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4010,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1693,Z2378⟩,⟨⟨Z577,Z3633,Z577,Z577⟩,⟨(R u57 Z1234 57),(R Z4097 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1884,(R u57 Z2503 57)⟩,⟨⟨(R u71 Z727 71),Z3830,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1424 u91 91),Z2051,Z2806⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3309,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z952,Z3958,Z952,Z952⟩,(R (R Z1586 u91 91) u127 127),(R Z2299 u61 61)⟩,⟨⟨Z459,Z3488,Z459,Z459⟩,⟨(R u7 Z1122 7),Z4029,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1731,(R u63 Z2399 63)⟩,⟨⟨Z616,Z3692,Z616,Z616⟩,⟨Z1312,Z4115,Z1312,Z1312⟩,(R u6 Z1923 6),(R (R (R Z2592 u113 113) u118 118) u122 122)⟩,⟨⟨Z768,Z3873,Z768,Z768⟩,(R (R Z1477 u89 89) u125 125),Z2117,(R Z2856 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2863,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z777,Z3879,Z777,Z777⟩,Z1482,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨(R u7 Z285 7),(R Z3314 u127 127),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z972,Z3963,Z972,Z972⟩,Z1599,Z2311⟩,⟨⟨Z469,Z3500,Z469,Z469⟩,⟨(R u7 Z1130 7),Z4036,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1743,Z2412⟩,⟨⟨(R Z627 u69 69),Z3710,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R Z1321 u122 122),Z4120,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u70 Z1940 70),(R u52 Z2600 52)⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u57 Z2926 57),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z808 1),Z3911,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1502,Z2185⟩,⟨⟨(R u71 Z311 71),Z3341,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3981,Z1004,Z1004⟩,Z1626,Z2340⟩,⟨⟨(R Z521 u91 91),Z3563,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1172,Z4054,Z1172,Z1172⟩,Z1780,(R (R Z2461 u44 44) u64 64)⟩,⟨⟨(R u70 Z667 70),Z3750,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u27 Z1381 27),Z4138,(R u27 Z1381 27),(R u27 Z1381 27)⟩,(R u71 Z1988 71),(R u52 Z2653 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3178,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z875,Z3927,Z875,Z875⟩,Z1523,Z2254⟩,⟨⟨(R u1 Z376 1),Z3401,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1054 u69 69),Z3999,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u1 Z1649 1),Z2363⟩,⟨⟨Z560,Z3599,Z560,Z560⟩,⟨Z1207,(R Z4085 u53 53),Z1207,Z1207⟩,(R Z1848 u116 116),Z2481⟩,⟨⟨(R u7 Z701 7),Z3789,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1413,(R Z4158 u53 53),Z1413,Z1413⟩,Z2028,(R (R (R Z2747 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨(R u27 Z916 27),Z3945,(R u27 Z916 27),(R u27 Z916 27)⟩,(R u63 Z1544 63),Z2270⟩,⟨⟨Z434,Z3443,Z434,Z434⟩,⟨(R u70 Z1089 70),Z4018,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1707,Z2383⟩,⟨⟨Z596,Z3645,Z596,Z596⟩,⟨Z1281,Z4103,Z1281,Z1281⟩,Z1895,Z2547⟩,⟨⟨Z739,Z3841,Z739,Z739⟩,Z1434,Z2062,(R u63 Z2824 63)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u52 Z2872 52),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z786,Z3897,Z786,Z786⟩,Z1486,Z2154⟩,⟨⟨(R u7 Z293 7),Z3319,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z982,Z3967,Z982,Z982⟩,(R Z1611 u64 64),(R Z2326 u125 125)⟩,⟨⟨(R u27 Z477 27),Z3510,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1144 71),Z4040,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1748,Z2421⟩,⟨⟨(R u6 Z635 6),Z3718,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u27 Z1339 27),Z4125,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R Z1952 u118 118),Z2613⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u123 (R u121 Z3027 121) 123),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z824 65),Z3915,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1509,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨Z315,Z3372,Z315,Z315⟩,⟨(R (R Z1029 u5 5) u53 53),Z3987,(R (R Z1029 u5 5) u53 53),(R (R Z1029 u5 5) u53 53)⟩,Z1630,Z2345⟩,⟨⟨Z527,Z3569,Z527,Z527⟩,⟨Z1184,(R Z4058 u53 53),Z1184,Z1184⟩,Z1797,Z2465⟩,⟨⟨(R u70 Z674 70),Z3758,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u27 Z1385 27),Z4143,(R u27 Z1385 27),(R u27 Z1385 27)⟩,(R u71 Z1997 71),(R u52 Z2657 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R (R Z3183 u58 58) u61 61),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z882,Z3931,Z882,Z882⟩,Z1529,Z2258⟩,⟨⟨(R u1 Z383 1),Z3415,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4003,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u1 Z1656 1),Z2368⟩,⟨⟨Z567,Z3614,Z567,Z567⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4090,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,Z1852,Z2485⟩,⟨⟨Z709,Z3817,Z709,Z709⟩,⟨Z1417,Z4163,Z1417,Z1417⟩,Z2038,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3302,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z931,Z3951,Z931,Z931⟩,(R u63 (R u27 Z1552 27) 63),Z2274⟩,⟨⟨Z443,Z3469,Z443,Z443⟩,⟨(R u70 Z1100 70),Z4022,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1720,Z2389⟩,⟨⟨(R Z604 u5 5),Z3656,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R Z1292 u58 58),Z4107,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1905,(R u52 Z2554 52)⟩,⟨⟨Z751,Z3860,Z751,Z751⟩,(R Z1453 u61 61),(R u57 Z2074 57),Z2836⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2895,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z791,Z3901,Z791,Z791⟩,Z1491,(R Z2165 u105 105)⟩,⟨⟨(R u7 Z297 7),Z3324,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z991,Z3971,Z991,Z991⟩,Z1616,Z2330⟩,⟨⟨(R u27 Z484 27),Z3521,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1152 71),Z4044,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1763,(R Z2433 u127 127)⟩,⟨⟨(R u6 Z644 6),Z3733,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R (R u27 Z1347 27) u59 59),Z4129,(R (R u27 Z1347 27) u59 59),(R (R u27 Z1347 27) u59 59)⟩,(R u7 Z1967 7),Z2639⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3052,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z847,Z3919,Z847,Z847⟩,Z1513,(R u123 Z2202 123)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3378,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1037,Z3991,Z1037,Z1037⟩,Z1635,Z2353⟩,⟨⟨Z548,Z3575,Z548,Z548⟩,⟨Z1191,Z4077,Z1191,Z1191⟩,Z1803,Z2470⟩,⟨⟨Z682,Z3763,Z682,Z682⟩,⟨Z1389,(R Z4148 u53 53),Z1389,Z1389⟩,(R u71 Z2003 71),(R u52 Z2661 52)⟩⟩,⟨⟨⟨Z164,(R (R (R Z3206 u118 118) u122 122) u125 125),Z164,Z164⟩,⟨Z892,Z3935,Z892,Z892⟩,Z1533,Z2262⟩,⟨⟨(R u65 Z399 65),Z3425,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4007,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1673 65),Z2374⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4094,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,Z1880,(R u57 Z2496 57)⟩,⟨⟨(R u71 Z721 71),Z3824,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1421,Z2045,Z2770⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3306,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z949 u91 91),Z3955,(R Z949 u91 91),(R Z949 u91 91)⟩,(R (R Z1582 u91 91) u127 127),Z2283⟩,⟨⟨Z453,Z3473,Z453,Z453⟩,⟨(R u7 Z1116 7),Z4026,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1725,Z2395⟩,⟨⟨Z610,Z3670,Z610,Z610⟩,⟨Z1306,Z4111,Z1306,Z1306⟩,(R u6 Z1918 6),(R (R (R (R Z2588 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨Z760,Z3864,Z760,Z760⟩,Z1462,(R u57 Z2081 57),Z2845⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R (R Z2908 u116 116) u118 118),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z800 1),Z3905,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1496,(R Z2169 u122 122)⟩,⟨⟨(R u71 Z303 71),Z3333,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1000 u116 116),Z3975,(R Z1000 u116 116),(R Z1000 u116 116)⟩,Z1621,Z2335⟩,⟨⟨Z501,Z3543,Z501,Z501⟩,⟨Z1158,Z4050,Z1158,Z1158⟩,Z1774,(R (R Z2456 u44 44) u64 64)⟩,⟨⟨(R u6 Z651 6),Z3742,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u27 Z1377 27),Z4134,(R u27 Z1377 27),(R u27 Z1377 27)⟩,(R u7 Z1974 7),(R u52 Z2649 52)⟩⟩,⟨⟨⟨Z88,(R u123 Z3088 123),Z88,Z88⟩,⟨Z863,Z3923,Z863,Z863⟩,Z1518,Z2250⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3385,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1045,Z3995,Z1045,Z1045⟩,Z1639,Z2359⟩,⟨⟨(R Z552 u44 44),Z3591,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1198,Z4081,Z1198,Z1198⟩,Z1829,Z2475⟩,⟨⟨(R u7 Z694 7),Z3776,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1393,(R Z4153 u53 53),Z1393,Z1393⟩,Z2016,(R u52 Z2665 52)⟩⟩,⟨⟨⟨Z190,(R u63 Z3231 63),Z190,Z190⟩,⟨(R u27 Z900 27),Z3941,(R u27 Z900 27),(R u27 Z900 27)⟩,(R u27 Z1539 27),Z2266⟩,⟨⟨Z424,Z3434,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4011,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1695,Z2379⟩,⟨⟨Z578,Z3635,Z578,Z578⟩,⟨(R u57 Z1235 57),Z4098,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1886,(R Z2511 u53 53)⟩,⟨⟨(R u71 Z729 71),Z3833,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1425 u91 91),Z2054,(R u63 Z2811 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3310,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z954,Z3959,Z954,Z954⟩,Z1587,(R Z2301 u61 61)⟩,⟨⟨Z460,Z3489,Z460,Z460⟩,⟨(R u7 Z1124 7),Z4030,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1733,(R u63 Z2401 63)⟩,⟨⟨Z618,Z3696,Z618,Z618⟩,⟨(R (R Z1317 u89 89) u122 122),Z4116,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u6 Z1924 6),(R (R (R Z2593 u116 116) u118 118) u122 122)⟩,⟨⟨Z769,Z3874,Z769,Z769⟩,(R Z1478 u125 125),Z2122,(R Z2857 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u52 Z2865 52),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z778,Z3881,Z778,Z778⟩,Z1483,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨(R u7 Z286 7),(R Z3315 u127 127),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z978,Z3964,Z978,Z978⟩,Z1601,Z2317⟩,⟨⟨Z472,Z3501,Z472,Z472⟩,⟨Z1132,Z4037,Z1132,Z1132⟩,Z1744,Z2413⟩,⟨⟨(R Z628 u69 69),Z3713,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u27 Z1328 27),Z4121,(R u27 Z1328 27),(R u27 Z1328 27)⟩,(R u70 Z1944 70),(R u52 Z2601 52)⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u57 Z2927 57),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z811 1),Z3912,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1505,Z2188⟩,⟨⟨(R u71 Z312 71),Z3351,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1009,Z3982,Z1009,Z1009⟩,Z1627,Z2341⟩,⟨⟨(R Z524 u91 91),Z3564,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1174,Z4055,Z1174,Z1174⟩,Z1794,Z2462⟩,⟨⟨(R u70 Z668 70),Z3754,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u27 Z1382 27),Z4140,(R u27 Z1382 27),(R u27 Z1382 27)⟩,(R u71 Z1991 71),(R u52 Z2654 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R (R (R Z3179 u58 58) u61 61) u64 64),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z876,Z3928,Z876,Z876⟩,Z1525,Z2255⟩,⟨⟨(R u1 Z377 1),Z3410,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1055 u69 69),Z4000,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R u1 Z1650 1),Z2365⟩,⟨⟨Z561,Z3602,Z561,Z561⟩,⟨Z1210,Z4086,Z1210,Z1210⟩,(R Z1849 u116 116),Z2482⟩,⟨⟨(R u7 Z703 7),Z3810,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1414,(R Z4159 u53 53),Z1414,Z1414⟩,Z2033,(R (R (R Z2748 u113 113) u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z921,Z3946,Z921,Z921⟩,(R u63 (R u27 Z1547 27) 63),Z2271⟩,⟨⟨Z437,Z3445,Z437,Z437⟩,⟨(R u70 Z1091 70),Z4019,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1710,(R u63 Z2385 63)⟩,⟨⟨Z599,Z3651,Z599,Z599⟩,⟨Z1283,Z4104,Z1283,Z1283⟩,(R Z1900 u69 69),Z2548⟩,⟨⟨Z745,Z3854,Z745,Z745⟩,(R Z1450 u61 61),(R u57 Z2067 57),(R Z2829 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R Z2883 u64 64),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z787,Z3898,Z787,Z787⟩,Z1487,Z2158⟩,⟨⟨(R u7 Z294 7),Z3320,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z985,Z3968,Z985,Z985⟩,(R Z1612 u64 64),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨Z478,Z3512,Z478,Z478⟩,⟨(R u71 Z1146 71),Z4041,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1751,(R Z2429 u127 127)⟩,⟨⟨(R u6 Z638 6),Z3719,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u27 Z1344 27) u59 59),Z4126,(R (R u27 Z1344 27) u59 59),(R (R u27 Z1344 27) u59 59)⟩,Z1958,(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R u123 (R u121 Z3028 121) 123),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z830 65),Z3916,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3373,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1032,Z3988,Z1032,Z1032⟩,Z1631,Z2346⟩,⟨⟨Z528,Z3570,Z528,Z528⟩,⟨Z1186,Z4059,Z1186,Z1186⟩,Z1798,Z2466⟩,⟨⟨(R u70 Z676 70),Z3759,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨Z1386,Z4144,Z1386,Z1386⟩,(R u71 Z1999 71),(R u52 Z2658 52)⟩⟩,⟨⟨⟨Z141,(R (R Z3184 u58 58) u64 64),Z141,Z141⟩,⟨Z884,Z3932,Z884,Z884⟩,Z1530,Z2259⟩,⟨⟨(R u1 Z386 1),Z3417,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u6 Z1063 6),Z4004,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1659 1),Z2369⟩,⟨⟨Z568,Z3615,Z568,Z568⟩,⟨(R u57 Z1223 57),Z4091,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1875 u5 5) u53 53),Z2486⟩,⟨⟨(R u71 Z714 71),Z3818,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1418,Z4165,Z1418,Z1418⟩,Z2040,Z2764⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3303,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z937,Z3952,Z937,Z937⟩,(R u63 (R u27 Z1553 27) 63),Z2275⟩,⟨⟨Z448,Z3470,Z448,Z448⟩,⟨(R Z1105 u118 118),Z4023,(R Z1105 u118 118),(R Z1105 u118 118)⟩,Z1721,(R u63 Z2390 63)⟩,⟨⟨(R Z605 u5 5),Z3660,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R Z1293 u58 58),(R Z4108 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1909 6),(R u52 Z2557 52)⟩,⟨⟨Z752,Z3861,Z752,Z752⟩,(R Z1454 u61 61),(R u57 Z2076 57),Z2838⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2905,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,Z3902,Z792,Z792⟩,Z1492,(R (R Z2166 u105 105) u122 122)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3327,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z994,Z3972,Z994,Z994⟩,Z1618,Z2331⟩,⟨⟨(R u27 Z490 27),Z3522,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1153 71),Z4045,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1768,(R Z2434 u127 127)⟩,⟨⟨(R u6 Z647 6),Z3735,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R (R u27 Z1348 27) u59 59),Z4130,(R (R u27 Z1348 27) u59 59),(R (R u27 Z1348 27) u59 59)⟩,(R u7 Z1968 7),(R u123 Z2640 123)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z854,Z3920,Z854,Z854⟩,Z1514,(R u123 Z2206 123)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3380,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1039,Z3992,Z1039,Z1039⟩,Z1636,Z2356⟩,⟨⟨(R Z549 u44 44),Z3578,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨Z1193,Z4078,Z1193,Z1193⟩,(R u52 Z1805 52),Z2471⟩,⟨⟨Z686,Z3767,Z686,Z686⟩,⟨Z1390,Z4149,Z1390,Z1390⟩,(R u71 Z2004 71),(R u52 Z2662 52)⟩⟩,⟨⟨⟨Z187,(R (R Z3207 u122 122) u125 125),Z187,Z187⟩,⟨Z894,Z3936,Z894,Z894⟩,Z1534,Z2263⟩,⟨⟨(R u65 Z405 65),Z3427,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4008,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u65 Z1679 65),Z2376⟩,⟨⟨Z575,Z3623,Z575,Z575⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4095,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,Z1881,(R u57 Z2497 57)⟩,⟨⟨(R u71 Z723 71),Z3825,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1422 u91 91),Z2048,Z2771⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3307,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z950 u91 91),Z3956,(R Z950 u91 91),(R Z950 u91 91)⟩,(R (R Z1583 u91 91) u127 127),Z2289⟩,⟨⟨Z454,Z3481,Z454,Z454⟩,⟨(R u7 Z1118 7),(R Z4027 u53 53),(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1727,(R u63 Z2396 63)⟩,⟨⟨Z612,Z3689,Z612,Z612⟩,⟨Z1307,Z4113,Z1307,Z1307⟩,(R u6 Z1920 6),(R (R (R (R Z2589 u113 113) u116 116) u118 118) u122 122)⟩,⟨⟨Z761,Z3866,Z761,Z761⟩,Z1468,(R u57 Z2083 57),(R Z2853 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R Z2909 u118 118),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z802 1),Z3906,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,Z2170⟩,⟨⟨(R u71 Z308 71),Z3335,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1001 u116 116),Z3976,(R Z1001 u116 116),(R Z1001 u116 116)⟩,Z1622,Z2336⟩,⟨⟨Z504,Z3545,Z504,Z504⟩,⟨Z1163,Z4051,Z1163,Z1163⟩,Z1775,(R (R Z2458 u44 44) u64 64)⟩,⟨⟨(R u6 Z653 6),Z3743,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R u27 Z1378 27),(R Z4135 u53 53),(R u27 Z1378 27),(R u27 Z1378 27)⟩,(R u7 Z1976 7),(R u52 Z2650 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3097,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z868,Z3924,Z868,Z868⟩,Z1519,Z2251⟩,⟨⟨Z368,Z3386,Z368,Z368⟩,⟨Z1048,Z3996,Z1048,Z1048⟩,Z1640,Z2360⟩,⟨⟨(R Z553 u44 44),Z3593,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1200,Z4082,Z1200,Z1200⟩,Z1836,Z2476⟩,⟨⟨(R u7 Z695 7),Z3780,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1394,Z4154,Z1394,Z1394⟩,Z2019,(R u52 Z2666 52)⟩⟩,⟨⟨⟨(R u6 Z255 6),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u27 Z903 27),Z3942,(R u27 Z903 27),(R u27 Z903 27)⟩,(R u27 Z1540 27),Z2267⟩,⟨⟨Z425,Z3437,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4012,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1698,Z2380⟩,⟨⟨Z579,Z3641,Z579,Z579⟩,⟨Z1269,Z4099,Z1269,Z1269⟩,Z1889,Z2541⟩,⟨⟨(R u71 Z730 71),Z3835,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1426 u91 91),Z2059,(R u63 Z2814 63)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z3311 u127 127),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z957,Z3960,Z957,Z957⟩,Z1588,(R Z2302 u61 61)⟩,⟨⟨Z463,Z3491,Z463,Z463⟩,⟨(R u7 Z1126 7),Z4032,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1736,Z2404⟩,⟨⟨Z619,Z3703,Z619,Z619⟩,⟨(R (R Z1318 u89 89) u122 122),Z4117,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u6 Z1925 6),Z2594⟩,⟨⟨Z771,Z3875,Z771,Z771⟩,(R (R Z1479 u89 89) u125 125),Z2124,(R Z2858 u127 127)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u52 Z2866 52),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z781,Z3895,Z781,Z781⟩,Z1484,(R Z2142 u58 58)⟩,⟨⟨(R u7 Z287 7),Z3317,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z979,Z3965,Z979,Z979⟩,(R Z1609 u64 64),(R (R Z2323 u105 105) u125 125)⟩,⟨⟨Z473,Z3505,Z473,Z473⟩,⟨(R u71 Z1139 71),Z4038,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1745,Z2415⟩,⟨⟨(R Z631 u69 69),Z3715,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R u27 Z1330 27),Z4123,(R u27 Z1330 27),(R u27 Z1330 27)⟩,(R u70 Z1946 70),Z2606⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u57 Z2928 57),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z814,Z3913,Z814,Z814⟩,Z1506,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R u71 Z313 71),Z3352,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3983,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,Z1628,Z2342⟩,⟨⟨(R Z525 u91 91),Z3566,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1178,Z4056,Z1178,Z1178⟩,Z1795,Z2463⟩,⟨⟨(R u70 Z670 70),Z3756,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u27 Z1383 27),Z4141,(R u27 Z1383 27),(R u27 Z1383 27)⟩,(R u71 Z1993 71),(R u52 Z2655 52)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R (R (R Z3180 u58 58) u61 61) u64 64),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z878,(R Z3929 u53 53),Z878,Z878⟩,Z1526,Z2256⟩,⟨⟨(R u1 Z379 1),Z3412,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4001,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u1 Z1653 1),Z2366⟩,⟨⟨Z565,Z3603,Z565,Z565⟩,⟨Z1212,Z4087,Z1212,Z1212⟩,(R Z1850 u116 116),Z2483⟩,⟨⟨(R u7 Z704 7),Z3811,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1415,(R Z4160 u53 53),Z1415,Z1415⟩,Z2034,(R (R Z2750 u118 118) u125 125)⟩⟩,⟨⟨⟨(R u6 Z260 6),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z925,Z3947,Z925,Z925⟩,(R u63 Z1549 63),Z2272⟩,⟨⟨Z440,Z3446,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4020,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1715,Z2387⟩,⟨⟨(R Z601 u5 5),Z3652,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1286,Z4105,Z1286,Z1286⟩,(R Z1901 u69 69),Z2551⟩,⟨⟨Z746,Z3858,Z746,Z746⟩,(R Z1451 u61 61),(R u57 Z2070 57),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2893,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z789,Z3899,Z789,Z789⟩,Z1488,Z2161⟩,⟨⟨(R u7 Z295 7),Z3321,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z988,(R Z3969 u53 53),Z988,Z988⟩,(R Z1613 u64 64),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u27 Z480 27),Z3517,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1148 71),Z4042,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1754,(R Z2431 u127 127)⟩,⟨⟨(R u6 Z641 6),Z3722,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u27 Z1345 27) u59 59),(R Z4127 u53 53),(R (R u27 Z1345 27) u59 59),(R (R u27 Z1345 27) u59 59)⟩,(R u7 Z1962 7),(R u123 Z2637 123)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u123 (R u121 Z3039 121) 123),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R (R Z840 u89 89) u113 113),Z3917,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1511,(R Z2196 u59 59)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3375,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1034,Z3989,Z1034,Z1034⟩,Z1633,Z2348⟩,⟨⟨Z530,Z3572,Z530,Z530⟩,⟨Z1187,Z4060,Z1187,Z1187⟩,Z1799,Z2467⟩,⟨⟨(R u70 Z677 70),Z3760,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨Z1387,Z4145,Z1387,Z1387⟩,(R u71 Z2000 71),(R u52 Z2659 52)⟩⟩,⟨⟨⟨Z161,Z3200,Z161,Z161⟩,⟨Z886,Z3933,Z886,Z886⟩,Z1531,Z2260⟩,⟨⟨Z391,Z3422,Z391,Z391⟩,⟨(R u6 Z1065 6),(R Z4005 u53 53),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1661,Z2371⟩,⟨⟨Z569,Z3616,Z569,Z569⟩,⟨(R u57 Z1225 57),Z4092,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R (R Z1876 u5 5) u53 53),Z2487⟩,⟨⟨(R u71 Z717 71),Z3820,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1419,Z2042,Z2767⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3304,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z945 u91 91),Z3953,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1562,Z2276⟩,⟨⟨Z450,Z3471,Z450,Z450⟩,⟨Z1110,Z4024,Z1110,Z1110⟩,Z1722,(R u63 Z2392 63)⟩,⟨⟨Z607,Z3663,Z607,Z607⟩,⟨(R Z1294 u58 58),Z4109,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u6 Z1912 6),Z2560⟩,⟨⟨Z755,Z3862,Z755,Z755⟩,Z1456,(R u57 Z2078 57),Z2839⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z2906 u116 116) u118 118),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z795 1),Z3903,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1493,(R (R Z2167 u105 105) u122 122)⟩,⟨⟨(R u71 Z301 71),Z3328,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3973,Z998,Z998⟩,Z1619,Z2332⟩,⟨⟨(R u27 Z493 27),Z3524,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1155 71),Z4046,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1769,Z2435⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1375,Z4132,Z1375,Z1375⟩,(R u7 Z1971 7),(R (R Z2643 u113 113) u116 116)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u123 Z3084 123),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z856,Z3921,Z856,Z856⟩,Z1516,(R u123 Z2216 123)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3382,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1041,Z3993,Z1041,Z1041⟩,Z1637,Z2357⟩,⟨⟨(R Z550 u44 44),Z3579,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1194,Z4079,Z1194,Z1194⟩,(R Z1821 u44 44),Z2472⟩,⟨⟨(R u7 Z688 7),Z3771,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1391,Z4150,Z1391,Z1391⟩,Z2005,(R u52 Z2663 52)⟩⟩,⟨⟨⟨Z188,(R (R (R Z3209 u118 118) u122 122) u125 125),Z188,Z188⟩,⟨Z896,Z3939,Z896,Z896⟩,(R u27 Z1535 27),Z2264⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3432,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4009,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R (R Z1687 u105 105) u113 113),Z2377⟩,⟨⟨Z576,Z3632,Z576,Z576⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4096,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,Z1883,(R u57 Z2502 57)⟩,⟨⟨(R u71 Z726 71),Z3829,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1423 u91 91),Z2049,(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3308,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z951,Z3957,Z951,Z951⟩,(R (R Z1585 u91 91) u127 127),(R Z2297 u61 61)⟩,⟨⟨Z457,Z3486,Z457,Z457⟩,⟨(R u7 Z1120 7),Z4028,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1730,(R u63 Z2398 63)⟩,⟨⟨Z613,Z3690,Z613,Z613⟩,⟨Z1309,Z4114,Z1309,Z1309⟩,(R u6 Z1921 6),(R (R (R Z2591 u113 113) u116 116) u122 122)⟩,⟨⟨Z763,Z3868,Z763,Z763⟩,(R (R Z1476 u89 89) u125 125),Z2086,(R Z2854 u127 127)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z2910 u116 116),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z804 1),Z3907,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1499,Z2181⟩,⟨⟨(R u71 Z309 71),Z3337,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z1002 u116 116),Z3979,(R Z1002 u116 116),(R Z1002 u116 116)⟩,Z1623,Z2337⟩,⟨⟨Z507,Z3546,Z507,Z507⟩,⟨Z1168,Z4052,Z1168,Z1168⟩,Z1777,(R Z2459 u64 64)⟩,⟨⟨(R u70 Z661 70),Z3746,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u27 Z1379 27),Z4136,(R u27 Z1379 27),(R u27 Z1379 27)⟩,(R u7 Z1977 7),(R u52 Z2651 52)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R (R Z3104 u116 116) u122 122),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z872,Z3925,Z872,Z872⟩,Z1520,Z2252⟩,⟨⟨(R u1 Z370 1),Z3388,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R Z1051 u69 69),Z3997,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1644 1),Z2361⟩,⟨⟨Z554,Z3596,Z554,Z554⟩,⟨Z1202,Z4083,Z1202,Z1202⟩,Z1843,Z2477⟩,⟨⟨(R u7 Z697 7),Z3786,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1395,Z4155,Z1395,Z1395⟩,Z2022,(R u52 Z2667 52)⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u27 Z907 27),Z3943,(R u27 Z907 27),(R u27 Z907 27)⟩,(R u63 (R u27 Z1541 27) 63),Z2268⟩,⟨⟨Z431,Z3439,Z431,Z431⟩,⟨Z1079,Z4015,Z1079,Z1079⟩,Z1701,Z2381⟩,⟨⟨Z580,Z3642,Z580,Z580⟩,⟨Z1274,Z4100,Z1274,Z1274⟩,Z1890,(R u52 Z2542 52)⟩,⟨⟨(R u71 Z732 71),Z3837,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1428,Z2060,(R u63 Z2815 63)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z3312 u127 127),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u52 Z958 52),Z3961,(R u52 Z958 52),(R u52 Z958 52)⟩,Z1590,Z2304⟩,⟨⟨Z466,Z3495,Z466,Z466⟩,⟨(R u7 Z1127 7),Z4034,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1741,Z2409⟩,⟨⟨Z622,Z3707,Z622,Z622⟩,⟨(R (R Z1319 u89 89) u122 122),(R Z4118 u53 53),(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,(R u70 Z1935 70),(R u52 Z2595 52)⟩,⟨⟨Z772,Z3876,Z772,Z772⟩,(R (R Z1480 u89 89) u125 125),Z2135,Z2859⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
