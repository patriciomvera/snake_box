import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2477835 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 17114587327) (lf 155653) (lf 155653)) (node (lf 55528357437477) (lf 12215001142) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 68725718605901)) (node (node (lf 9961593105864873607174) (lf 3375401) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3020251173) (lf 136351656640566) (lf 3020251173) (lf 3020251173)) (lf 1026932878649892996) (lf 13134568224772871192612)) (node (node (lf 87421443301523) (lf 3309923) (lf 87421443301523) (lf 87421443301523)) (lf 12282388627) (lf 1053955576194228418) (lf 13355938164705535475786)) (node (node (lf 6241624093) (lf 10201636888) (lf 6241624093) (lf 6241624093)) (lf 94300641405253634983526424) (lf 6107586579) (lf 140203773485263))) (node (node (node (lf 1089541) (lf 3416479) (lf 1089541) (lf 1089541)) (node (lf 56627600613411) (lf 16644186232) (lf 56627600613411) (lf 56627600613411)) (lf 105015911309487) (lf 69825364451407)) (node (node (lf 1319057) (lf 3408183) (lf 1319057) (lf 1319057)) (node (lf 8707709976289488486564) (lf 128656283091016) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 118211393151171) (lf 61029808365607)) (node (node (lf 2214797335) (lf 3195245) (lf 2214797335) (lf 2214797335)) (lf 103916265447589) (lf 14027432139) (lf 8389501035)) (node (node (lf 2080595991) (lf 15301910628) (lf 2080595991) (lf 2080595991)) (lf 11584834534455803985946) (lf 6376054807) (lf 1657385142991847472))) (node (node (node (lf 1368199) (lf 3162383) (lf 1368199) (lf 1368199)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (lf 1441185969377509408) (lf 140202699612375)) (node (node (lf 12013723795) (lf 3473729) (lf 12013723795) (lf 12013723795)) (node (lf 12819226795) (lf 139652607492186) (lf 12819226795) (lf 12819226795)) (lf 114912455614661) (lf 1908841)) (node (node (lf 32437673631771) (lf 3473779) (lf 32437673631771) (lf 32437673631771)) (lf 11437260579666835849238) (lf 6375989323) (lf 139104127639781)) (node (node (lf 1318945) (lf 1105960) (lf 1318945) (lf 1318945)) (lf 846779546229620890) (lf 8120885321) (lf 1135043461982748852))) (node (node (node (lf 1286289) (lf 3293467) (lf 1286289) (lf 1286289)) (node (lf 10994736874783114616866) (lf 109963242962996) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1613893) (lf 6913040483)) (node (node (lf 99516339658901) (lf 3178833) (lf 99516339658901) (lf 99516339658901)) (lf 1466419) (lf 58829979639883) (lf 8121032777)) (node (node (lf 120407194820755) (lf 3539325) (lf 120407194820755) (lf 120407194820755)) (lf 3825655849) (lf 5436465225) (lf 7449960495)) (node (node (lf 6644097059) (lf 15436144742) (lf 6644097059) (lf 6644097059)) (lf 8389107741) (lf 121510733439179) (lf 16980549821)))) (node (node (node (node (lf 548899) (lf 2089209) (lf 548899) (lf 548899)) (node (lf 88255274378863047984037892) (lf 13422960712) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 8523341883) (lf 14832853197)) (node (node (lf 1302663) (lf 3522857) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 56630687899719) (lf 130307766132901)) (node (node (lf 118208171548823) (lf 3457381) (lf 118208171548823) (lf 118208171548823)) (lf 1482805) (lf 1679437) (lf 13355938164155175485482)) (node (node (lf 14832345243) (lf 12080685108) (lf 14832345243) (lf 14832345243)) (lf 136901614280857) (lf 14698569923) (lf 1144045712696983758))) (node (node (node (lf 565253) (lf 3547567) (lf 565253) (lf 565253)) (node (lf 56628003266595) (lf 17046839422) (lf 56628003266595) (lf 56628003266595)) (lf 140200551866527) (lf 12913148743045081579550)) (node (node (lf 1543675923) (lf 3178809) (lf 1543675923) (lf 1543675923)) (node (lf 4228259887) (lf 119861129461846) (lf 4228259887) (lf 4228259887)) (lf 7896134315035445444742) (lf 13208337187768711561254)) (node (node (lf 101715094462613) (lf 3285391) (lf 101715094462613) (lf 101715094462613)) (lf 103915996881045) (lf 14027432133) (lf 59930565189709)) (node (node (lf 6375596055) (lf 15704563818) (lf 6375596055) (lf 6375596055)) (lf 105016045559979) (lf 122609976631495) (lf 679987))) (node (node (node (lf 79791760533807327459983364) (lf 3293455) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727649128487) (lf 12482723880) (lf 57727649128487) (lf 57727649128487)) (lf 5033730115) (lf 140202699579599)) (node (node (lf 7748434236364146507923) (lf 3424579) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16040583343) (lf 138553766936676) (lf 16040583343) (lf 16040583343)) (lf 114912455614601) (lf 57731273498665)) (node (node (lf 50031738724379) (lf 3408249) (lf 50031738724379) (lf 50031738724379)) (lf 105015777091735) (lf 14027448523) (lf 139104127639725)) (node (node (lf 10625473221738958618640) (lf 12214919222) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 4094124077) (lf 598041) (lf 16712114361))) (node (node (node (lf 1417349) (lf 3277089) (lf 1417349) (lf 1417349)) (node (lf 129204227498147) (lf 126455917625396) (lf 129204227498147) (lf 129204227498147)) (lf 55530505183301) (lf 7181492323)) (node (node (lf 810733705035423876) (lf 3375445) (lf 810733705035423876) (lf 810733705035423876)) (lf 3557187603) (lf 12175328519692063703115) (lf 136904835916005)) (node (node (lf 981871590655615122) (lf 3441023) (lf 981871590655615122) (lf 981871590655615122)) (lf 66524279136297) (lf 14027448521) (lf 8523735119)) (node (node (lf 11476967587) (lf 16644104312) (lf 11476967587) (lf 11476967587)) (lf 103916399665325) (lf 122610245066907) (lf 139104664527069)))) (node (node (node (node (lf 1597573) (lf 3187075) (lf 1597573) (lf 1597573)) (node (lf 125906229436579) (lf 14630920282) (lf 125906229436579) (lf 125906229436579)) (lf 8523341871) (lf 139103053766813)) (node (node (lf 1695903) (lf 3260715) (lf 1695903) (lf 1695903)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 98531217785703672605851654) (lf 130307497435301)) (node (node (lf 118209782210711) (lf 3408231) (lf 118209782210711) (lf 118209782210711)) (lf 29140480991253) (lf 7315497035) (lf 131407411765419)) (node (node (lf 14832345237) (lf 12483338298) (lf 14832345237) (lf 14832345237)) (lf 136351858475160) (lf 6241804309) (lf 1144045712428351662))) (node (node (node (lf 1613957) (lf 3227913) (lf 1613957) (lf 1613957)) (node (lf 88859811084653856798556166) (lf 102264782405656) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 1144019321196298414) (lf 17114587355)) (node (node (lf 3422773267) (lf 3522875) (lf 3422773267) (lf 3422773267)) (node (lf 7449468971) (lf 136353804124246) (lf 7449468971) (lf 7449468971)) (lf 8486466157489704943750) (lf 131407277777063)) (node (node (lf 101715631349909) (lf 3408241) (lf 101715631349909) (lf 101715631349909)) (lf 9002839869819446395028) (lf 15906611405) (lf 8389501029)) (node (node (lf 12819112095) (lf 16912523388) (lf 12819112095) (lf 12819112095)) (lf 103916399583387) (lf 122060220809414) (lf 1728691))) (node (node (node (lf 368657) (lf 3277077) (lf 368657) (lf 368657)) (node (lf 89464347826474012186542088) (lf 15301640232) (lf 89464347826474012186542088) (lf 89464347826474012186542088)) (lf 97322144410151951708749891) (lf 1827025)) (node (node (lf 1946329107) (lf 3293511) (lf 1946329107) (lf 1946329107)) (node (lf 3288719401) (lf 138553901154406) (lf 3288719401) (lf 3288719401)) (lf 936859236700815496) (lf 66527500754985)) (node (node (lf 10404368998033204142098) (lf 3539321) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 828762948696850582) (lf 14966972619) (lf 1135037413930598572)) (node (node (lf 725166411895472272) (lf 13422878792) (lf 725166411895472272) (lf 725166411895472272)) (lf 33539064504349) (lf 52233044189259) (lf 2072701))) (node (node (node (lf 1679533) (lf 3227941) (lf 1679533) (lf 1679533)) (node (lf 129205167055019) (lf 139650057355316) (lf 129205167055019) (lf 129205167055019)) (lf 112713432342723) (lf 7181459491)) (node (node (lf 47832447000599) (lf 3424599) (lf 47832447000599) (lf 47832447000599)) (lf 3959840803) (lf 120410282221763) (lf 136355080093924)) (node (node (lf 2214830107) (lf 1105925) (lf 2214830107) (lf 2214830107)) (lf 8120639541) (lf 712787) (lf 69826438324303)) (node (node (lf 12013887651) (lf 17046757502) (lf 12013887651) (lf 12013887651)) (lf 139100906021021) (lf 999920078253867162) (lf 210015244632158)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (node (lf 1026919682161262724) (lf 15436226662) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 69823216705567) (lf 1826911)) (node (node (lf 270353) (lf 3424565) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 117661166649416) (lf 12685025453) (lf 12685025453)) (lf 127007083520195) (lf 1099005867796758692)) (node (node (lf 7896026205551489900678) (lf 3359083) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 11363464594523139899412) (lf 6241755205) (lf 129758144315562)) (node (node (lf 2214846491) (lf 14362386518) (lf 2214846491) (lf 2214846491)) (lf 33539064487979) (lf 565269) (lf 1657385143260479568))) (node (node (node (lf 319495) (lf 3244301) (lf 319495) (lf 319495)) (node (lf 127005875298467) (lf 125354526933016) (lf 127005875298467) (lf 127005875298467)) (lf 4228358193) (lf 14967038111)) (node (node (lf 10403094675) (lf 3350935) (lf 10403094675) (lf 10403094675)) (node (lf 11879702695) (lf 126458467762266) (lf 11879702695) (lf 11879702695)) (lf 5436416069) (lf 130857454854310)) (node (node (lf 828746454143238280) (lf 3539313) (lf 828746454143238280) (lf 828746454143238280)) (lf 34638307680295) (lf 5436465223) (lf 8389500973)) (node (node (lf 12819095703) (lf 1187975) (lf 12819095703) (lf 12819095703)) (lf 102816351084699) (lf 999917328870719638) (lf 16712114357))) (node (node (node (lf 368669) (lf 3162395) (lf 368669) (lf 368669)) (node (lf 58827831877675) (lf 16912449576) (lf 58827831877675) (lf 58827831877675)) (lf 13624729795) (lf 14832771233)) (node (node (lf 3557007381) (lf 3195211) (lf 3557007381) (lf 3557007381)) (node (lf 401453) (lf 139653681234026) (lf 401453) (lf 401453)) (lf 1044949476249731208) (lf 7047258153)) (node (node (lf 102814874558611) (lf 3391869) (lf 102814874558611) (lf 102814874558611)) (lf 3825655861) (lf 16040845519) (lf 1957999)) (node (node (lf 3422855203) (lf 14630838362) (lf 3422855203) (lf 3422855203)) (lf 4094074925) (lf 12765561280206010400794) (lf 208915598639164))) (node (node (node (lf 647185) (lf 3211559) (lf 647185) (lf 647185)) (node (lf 1053944578930204834) (lf 119858981978166) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 918844288368394372) (lf 55531981545509)) (node (node (lf 84022336846697872777953286) (lf 3440987) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 12148170915) (lf 129206509461699) (lf 1925227)) (node (node (lf 4093911069) (lf 1187845) (lf 4093911069) (lf 4093911069)) (lf 3825541145) (lf 6107619411) (lf 110621361574202983892762670)) (node (node (lf 55528088969251) (lf 1187880) (lf 55528088969251) (lf 55528088969251)) (lf 1135011022429913260) (lf 1810525) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286727) (lf 140203773386943) (lf 286727) (lf 286727)) (node (lf 55528894308389) (lf 12482723857) (lf 55528894308389) (lf 55528894308389)) (lf 4228341815) (lf 68725718605853)) (node (node (lf 1302673) (lf 3408169) (lf 1302673) (lf 1302673)) (node (lf 4094009387) (lf 138550679928886) (lf 4094009387) (lf 4094009387)) (lf 1630279) (lf 13134568226422339960868)) (node (node (lf 100615582834835) (lf 3375461) (lf 100615582834835) (lf 100615582834835)) (lf 12550824099) (lf 1053962173398221003) (lf 13355938164705535475754)) (node (node (lf 10805813403) (lf 327685) (lf 10805813403) (lf 10805813403)) (lf 101717107974297) (lf 14698602707) (lf 140203773485231))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (node (lf 30239724216359) (lf 16912449553) (lf 30239724216359) (lf 30239724216359)) (lf 105015911309471) (lf 69825364451359)) (node (node (lf 1450129) (lf 3424567) (lf 1450129) (lf 1450129)) (node (lf 1433647) (lf 136352864600136) (lf 1433647) (lf 1433647)) (lf 127007486173379) (lf 56631493189671)) (node (node (lf 3825410071) (lf 3309933) (lf 3825410071) (lf 3825410071)) (lf 103916265447573) (lf 13758980293) (lf 7315742797)) (node (node (lf 4228112411) (lf 15435874309) (lf 4228112411) (lf 4228112411)) (lf 11584825526706189451290) (lf 52232641470535) (lf 1657384043480219696))) (node (node (node (lf 1630343) (lf 3211535) (lf 1630343) (lf 1630343)) (node (lf 1035927981531652230) (lf 139648178307096) (lf 1035927981531652230) (lf 1035927981531652230)) (lf 1441184869865881632) (lf 122610245099679)) (node (node (lf 14161207443) (lf 3522881) (lf 14161207443) (lf 14161207443)) (node (lf 16040452267) (lf 126459138850916) (lf 16040452267) (lf 16040452267)) (lf 128106595147973) (lf 7047274597)) (node (node (lf 50029859676187) (lf 3539315) (lf 50029859676187) (lf 50029859676187)) (lf 11437260579116744491030) (lf 7449731147) (lf 130307900350669)) (node (node (lf 2214846493) (lf 12080021511) (lf 2214846493) (lf 2214846493)) (lf 855786745484361882) (lf 5839069209) (lf 2039929))) (node (node (node (lf 1417361) (lf 3178785) (lf 1417361) (lf 1417361)) (node (lf 102816082665643) (lf 117659824472116) (lf 102816082665643) (lf 102816082665643)) (lf 55530236715075) (lf 7181475939)) (node (node (lf 702645114753925252) (lf 3211601) (lf 702645114753925252) (lf 702645114753925252)) (lf 3691421747) (lf 58829979607107) (lf 8121032745)) (node (node (lf 120409073901723) (lf 3359103) (lf 120409073901723) (lf 120409073901723)) (lf 3825655833) (lf 5436448841) (lf 8523735143)) (node (node (lf 3422904355) (lf 15704342535) (lf 3422904355) (lf 3422904355)) (lf 68723570810925) (lf 121510733439131) (lf 16980484317)))) (node (node (node (node (lf 9518817198302440767492) (lf 2072825) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 88255274414894044026257412) (lf 14362001425) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 4228309039) (lf 16980353243)) (node (node (lf 1433735) (lf 3162411) (lf 1433735) (lf 1433735)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 56630687883331) (lf 134705812644037)) (node (node (lf 118209782161559) (lf 3506533) (lf 118209782161559) (lf 118209782161559)) (lf 31339638579237) (lf 5436448843) (lf 131407546245323)) (node (node (lf 10805813397) (lf 12214255621) (lf 10805813397) (lf 10805813397)) (lf 101717040857240) (lf 14698569875) (lf 1144045712696983726))) (node (node (node (lf 1122437) (lf 3383707) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 10200875032) (lf 56628540137507) (lf 56628540137507)) (lf 140200551833775) (lf 12913288357382309134366)) (node (node (lf 1812111379) (lf 3359035) (lf 1812111379) (lf 1812111379)) (node (lf 7449485359) (lf 125358687682646) (lf 7449485359) (lf 7449485359)) (lf 8486430125394151096454) (lf 13208364209916567142438)) (node (node (lf 88520954929289) (lf 3309935) (lf 88520954929289) (lf 88520954929289)) (lf 6936804533563976614036) (lf 15906513101) (lf 59930565189677)) (node (node (lf 6375858207) (lf 16643981317) (lf 6375858207) (lf 6375858207)) (lf 105016045559963) (lf 122609976631447) (lf 203416228479026))) (node (node (node (lf 684626317392527492) (lf 3326223) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 89462576903014139050622984) (lf 13422362664) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 5033746499) (lf 140202699579551)) (node (node (lf 1220629) (lf 3227973) (lf 1220629) (lf 1220629)) (node (lf 8781505959783715651750) (lf 139653278580836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 128107132035269) (lf 8121032807)) (node (node (lf 50031738740763) (lf 3424633) (lf 50031738740763) (lf 50031738740763)) (lf 105015642742935) (lf 14027448519) (lf 139104127590605)) (node (node (lf 10805829789) (lf 12482723847) (lf 10805829789) (lf 10805829789)) (lf 4094124061) (lf 991257) (lf 136905641238713))) (node (node (node (lf 1679493) (lf 3293473) (lf 1679493) (lf 1679493)) (node (lf 129205167038635) (lf 128654940913716) (lf 129205167038635) (lf 129205167038635)) (lf 6778593349) (lf 6913024067)) (node (node (lf 1237015) (lf 3391829) (lf 1237015) (lf 1237015)) (lf 3959873587) (lf 113813212455107) (lf 128108608659657)) (node (node (lf 981886983818403986) (lf 3473791) (lf 981886983818403986) (lf 981886983818403986)) (lf 66524279136281) (lf 14027432137) (lf 8523735087)) (node (node (lf 12013838499) (lf 16912449543) (lf 12013838499) (lf 12013838499)) (lf 103916399665309) (lf 122610245001371) (lf 1139544861982818492)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 125906229502117) (lf 15301640209) (lf 125906229502117) (lf 125906229502117)) (lf 8523341855) (lf 16980353229)) (node (node (lf 1695919) (lf 3309867) (lf 1695919) (lf 1695919)) (node (lf 11611234469) (lf 136351925076026) (lf 11611234469) (lf 11611234469)) (lf 98531217821735768226848774) (lf 1099008067021611204)) (node (node (lf 6715326495144419672198) (lf 3424615) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11363464596172608782372) (lf 5436448837) (lf 130857723322570)) (node (node (lf 14832607389) (lf 13422362629) (lf 14832607389) (lf 14832607389)) (lf 136351858458776) (lf 5570600981) (lf 7449976913))) (node (node (node (lf 1105927) (lf 3293449) (lf 1105927) (lf 1105927)) (node (lf 88859811120685952352403462) (lf 109961363914776) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1144019321196298398) (lf 14967070879)) (node (node (lf 5570256915) (lf 3277117) (lf 5570256915) (lf 5570256915)) (node (lf 4228243495) (lf 138552827412566) (lf 4228243495) (lf 4228243495)) (lf 1646665) (lf 128108608413863)) (node (node (lf 101715631349897) (lf 3441009) (lf 101715631349897) (lf 101715631349897)) (lf 9002857884217955877012) (lf 8707854109071898132676) (lf 7315693645)) (node (node (lf 10671579287) (lf 17046683653) (lf 10671579287) (lf 10671579287)) (lf 105015911276715) (lf 122060220809366) (lf 16376283314))) (node (node (node (lf 630801) (lf 3162391) (lf 630801) (lf 630801)) (node (lf 89464347826477860678582280) (lf 15435874344) (lf 89464347826477860678582280) (lf 89464347826477860678582280)) (lf 13356277955) (lf 14966988961)) (node (node (lf 3556941843) (lf 3342663) (lf 3556941843) (lf 3556941843)) (node (lf 401455) (lf 139653412798566) (lf 401455) (lf 401455)) (lf 8560226109437932765320) (lf 57731273269289)) (node (node (lf 87421711769747) (lf 3187075) (lf 87421711769747) (lf 87421711769747)) (lf 855785096552431766) (lf 16040714443) (lf 1067481769849749676)) (node (node (lf 1335331) (lf 14362001415) (lf 1335331) (lf 1335331)) (lf 68723570860085) (lf 52233044189211) (lf 68726792364093))) (node (node (node (lf 918828892453732484) (lf 3309861) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 129205167022243) (lf 102266795671606) (lf 129205167022243) (lf 129205167022243)) (lf 125907571876035) (lf 106993846205060452603936802)) (node (node (lf 30238650327059) (lf 3473751) (lf 30238650327059) (lf 30238650327059)) (lf 3959840787) (lf 129206375243971) (lf 128108541542600)) (node (node (lf 1946378261) (lf 1089543) (lf 1946378261) (lf 1946378261)) (lf 31339638497305) (lf 745555) (lf 69826438324271)) (node (node (lf 801734203301724323) (lf 10200743953) (lf 801734203301724323) (lf 801734203301724323)) (lf 139100905971885) (lf 999920078253801626) (lf 210015244632126)))) (node (node (node (node (lf 1597587) (lf 3293443) (lf 1597587) (lf 1597587)) (node (lf 1026919682631049348) (lf 15704342545) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 69823216672815) (lf 52232909938767)) (node (node (lf 401425) (lf 3473717) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 119860189937736) (lf 12684992677) (lf 12684992677)) (lf 118211393167559) (lf 1099008066820014244)) (node (node (lf 7896026205551422750854) (lf 3391851) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 11363464596172608667668) (lf 7315497029) (lf 130857655943338)) (node (node (lf 2214846487) (lf 14630469637) (lf 2214846487) (lf 2214846487)) (lf 34638576115755) (lf 1531274456344330260) (lf 1657385143260479536))) (node (node (node (lf 581639) (lf 3260685) (lf 581639) (lf 581639)) (node (lf 127005875364007) (lf 126454038577176) (lf 127005875364007) (lf 127005875364007)) (lf 1441185969646010416) (lf 17114587343)) (node (node (lf 12013707411) (lf 3375425) (lf 12013707411) (lf 12013707411)) (node (lf 12819243183) (lf 128657491050586) (lf 12819243183) (lf 12819243183)) (lf 44535120437257) (lf 127558852591782)) (node (node (lf 828750302635278472) (lf 3359091) (lf 828750302635278472) (lf 828750302635278472)) (lf 11437260579666835947558) (lf 6376005711) (lf 68726792429645)) (node (node (lf 14966579351) (lf 10200743943) (lf 14966579351) (lf 14966579351)) (lf 855787295844221098) (lf 712777) (lf 16980549861))) (node (node (node (lf 630813) (lf 3195163) (lf 630813) (lf 630813)) (node (lf 58827831894059) (lf 17046683688) (lf 58827831894059) (lf 58827831894059)) (lf 14161600707) (lf 1810593)) (node (node (lf 83417800140907063963435012) (lf 3244363) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 401449) (lf 138555109113976) (lf 401449) (lf 401449)) (lf 1663051) (lf 66527500738633)) (node (node (lf 120407060603027) (lf 3416479) (lf 120407060603027) (lf 120407060603027)) (lf 31339772813353) (lf 8781650092566125297862) (lf 7449960551)) (node (node (lf 6644080675) (lf 15301640199) (lf 6644080675) (lf 6644080675)) (lf 4094074909) (lf 12765570287405265141786) (lf 1711436585126035516))) (node (node (node (lf 385055) (lf 3227943) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 125356540198966) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 8412634141899923931268) (lf 13134568226422340206660)) (node (node (lf 84023517438318590189256710) (lf 3277151) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 12148170899) (lf 129207314800843) (lf 59930565173291)) (node (node (lf 6241394717) (lf 1089553) (lf 6241394717) (lf 6241394717)) (lf 8120639529) (lf 5839151171) (lf 140203773485287)) (node (node (lf 55528357404707) (lf 12080021521) (lf 55528357404707) (lf 55528357404707)) (lf 1135011022429913244) (lf 6241869901) (lf 1720444884026638398))))) (node (node (node (node (node (lf 286739) (lf 140203706269886) (lf 286739) (lf 286739)) (node (lf 55528894341157) (lf 12483436602) (lf 55528894341157) (lf 55528894341157)) (lf 4228341807) (lf 8389369933)) (node (node (lf 1433745) (lf 3424553) (lf 1433745) (lf 1433745)) (node (lf 7315234859) (lf 139650191573046) (lf 7315234859) (lf 7315234859)) (lf 56629748359235) (lf 134706081112293)) (node (node (lf 118207768879251) (lf 3391845) (lf 118207768879251) (lf 118207768879251)) (lf 12550824083) (lf 1053962173263995074) (lf 13355938164705535279146)) (node (node (lf 10537361557) (lf 1089576) (lf 10537361557) (lf 10537361557)) (lf 136901614297269) (lf 14430134467) (lf 140203773452495))) (node (node (node (lf 172037) (lf 3482023) (lf 172037) (lf 172037)) (node (lf 56628003282983) (lf 16912621692) (lf 56628003282983) (lf 56628003282983)) (lf 140200551866551) (lf 69825364418639)) (node (node (lf 1712273) (lf 3473719) (lf 1712273) (lf 1712273)) (node (lf 3288719403) (lf 138551887888456) (lf 3288719403) (lf 3288719403)) (lf 127008023044291) (lf 13208364209916567371846)) (node (node (lf 2214797333) (lf 3342701) (lf 2214797333) (lf 2214797333)) (lf 134702859493557) (lf 14832738507) (lf 7315742765)) (node (node (lf 6375596059) (lf 15436128358) (lf 6375596059) (lf 6375596059)) (lf 11584834533905444192282) (lf 47834326425623) (lf 811091))) (node (node (node (lf 1122313) (lf 3244303) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 12080021544) (lf 26940786663461) (lf 26940786663461)) (lf 1597507) (lf 140202699612367)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 12819226791) (lf 128658162139236) (lf 12819226791) (lf 12819226791)) (lf 110514274869385) (lf 66527500755045)) (node (node (lf 32437539397651) (lf 3252619) (lf 32437539397651) (lf 32437539397651)) (lf 101717107957911) (lf 6375989319) (lf 130307900350637)) (node (node (lf 2214846489) (lf 12080701492) (lf 2214846489) (lf 2214846489)) (lf 1548349) (lf 8120885273) (lf 206716307046456))) (node (node (node (lf 1679505) (lf 3211553) (lf 1679505) (lf 1679505)) (node (lf 129204361732267) (lf 119858847760436) (lf 129204361732267) (lf 129204361732267)) (lf 6778560579) (lf 6778806339)) (node (node (lf 810731505810817156) (lf 3244369) (lf 810731505810817156) (lf 810731505810817156)) (lf 3959857203) (lf 12175256455500821782594) (lf 7047028777)) (node (node (lf 120409073868947) (lf 3383707) (lf 120409073868947) (lf 120409073868947)) (lf 8120639543) (lf 12396576851988690042896) (lf 7449927759)) (node (node (lf 6644129827) (lf 15704580202) (lf 6644129827) (lf 6644129827)) (lf 68723570810909) (lf 121510733373595) (lf 16980484285)))) (node (node (node (node (lf 1204357) (lf 17047716088) (lf 1204357) (lf 1204357)) (node (lf 99517413499043) (lf 14362484822) (lf 99517413499043) (lf 99517413499043)) (lf 4228309023) (lf 14832853149)) (node (node (lf 1695879) (lf 3195179) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 56630687948871) (lf 134705812644005)) (node (node (lf 118208171532435) (lf 3539301) (lf 118208171532435) (lf 118208171532435)) (lf 33538661834789) (lf 5167996997) (lf 131407546245291)) (node (node (lf 12684894365) (lf 12214902838) (lf 12684894365) (lf 12684894365)) (lf 136351858475188) (lf 981902380672499858) (lf 1076488969238724782))) (node (node (node (lf 1220741) (lf 3178761) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 98966247473176) (lf 56628540203047) (lf 56628540203047)) (lf 140200551833759) (lf 14967070935)) (node (node (lf 1812127763) (lf 3391803) (lf 1812127763) (lf 1812127763)) (node (lf 3154468903) (lf 126458199326806) (lf 3154468903) (lf 3154468903)) (lf 8486466154191170060422) (lf 13208364209366475784230)) (node (node (lf 101715631349911) (lf 3342703) (lf 101715631349911) (lf 101715631349911)) (lf 9002857885867424759972) (lf 14832738501) (lf 68726792478797)) (node (node (lf 10805829787) (lf 16644087928) (lf 10805829787) (lf 10805829787)) (lf 103916399648939) (lf 118211661586583) (lf 2007251))) (node (node (node (lf 900799099506311300) (lf 3424531) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 89464347826477860678582308) (lf 14362001448) (lf 89464347826477860678582308) (lf 89464347826477860678582308)) (lf 5570617411) (lf 9371950412022486253726)) (node (node (lf 29138736029715) (lf 3211591) (lf 29138736029715) (lf 29138736029715)) (node (lf 1450033) (lf 128658296356966) (lf 1450033) (lf 1450033)) (lf 128106595131529) (lf 7047274569)) (node (node (lf 50031738707987) (lf 3449251) (lf 50031738707987) (lf 50031738707987)) (lf 855785096552530086) (lf 16040730831) (lf 139104127590573)) (node (node (lf 10805829785) (lf 12483354682) (lf 10805829785) (lf 10805829785)) (lf 8389107771) (lf 8120770585) (lf 16712016057))) (node (node (node (lf 1417373) (lf 3178789) (lf 1417373) (lf 1417373)) (node (lf 102816082649251) (lf 136351522422836) (lf 102816082649251) (lf 102816082649251)) (lf 6778626117) (lf 6913024035)) (node (node (lf 30238247673875) (lf 3424597) (lf 30238247673875) (lf 30238247673875)) (lf 3691405347) (lf 120410416455883) (lf 136904835915977)) (node (node (lf 981886983952621714) (lf 3539327) (lf 981886983952621714) (lf 981886983952621714)) (lf 3825639465) (lf 941365585509941392) (lf 69826438324327)) (node (node (lf 11476983971) (lf 16912539772) (lf 11476983971) (lf 11476983971)) (lf 139100906021045) (lf 120410684874907) (lf 2089087)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 810742502000967812) (lf 15302008932) (lf 810742502000967812) (lf 810742502000967812)) (lf 69823216705591) (lf 16980353181)) (node (node (lf 927837191354318982) (lf 3375413) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 12684992683) (lf 138550948364346) (lf 12684992683) (lf 12684992683)) (lf 113812943986883) (lf 1099008067021611172)) (node (node (lf 7895918115861830975622) (lf 3457383) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 11363464596172608782356) (lf 6241787981) (lf 130857723322538)) (node (node (lf 8117414157133615939732) (lf 13422862408) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1531963) (lf 761925) (lf 7449976881))) (node (node (node (lf 73735) (lf 3178765) (lf 73735) (lf 73735)) (node (lf 100617059360931) (lf 117657945423896) (lf 100617059360931) (lf 100617059360931)) (lf 1144019321196232862) (lf 14967038159)) (node (node (lf 82814444134824463330082835) (lf 3162431) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 7449468967) (lf 139652339056726) (lf 7449468967) (lf 7449468967)) (lf 44535120453701) (lf 131407143297191)) (node (node (lf 720660063086346376) (lf 3457393) (lf 720660063086346376) (lf 720660063086346376)) (lf 9002857885867424645268) (lf 1695823) (lf 7315693613)) (node (node (lf 12819095707) (lf 17046741118) (lf 12819095707) (lf 12819095707)) (lf 105015911276699) (lf 118211594469526) (lf 16980582645))) (node (node (node (lf 237573) (lf 3227927) (lf 237573) (lf 237573)) (node (lf 89464347826477860678565896) (lf 15704342568) (lf 89464347826477860678565896) (lf 89464347826477860678565896)) (lf 13624713411) (lf 1826977)) (node (node (lf 29139004497941) (lf 3490121) (lf 29139004497941) (lf 29139004497941)) (node (lf 3288703017) (lf 136355146301546) (lf 3288703017) (lf 3288703017)) (lf 1044945627757707400) (lf 8121032805)) (node (node (lf 102815008792731) (lf 3219847) (lf 102815008792731) (lf 102815008792731)) (lf 855784546461073558) (lf 14966972615) (lf 1135037413930401964)) (node (node (lf 2617548835) (lf 14362402902) (lf 2617548835) (lf 2617548835)) (lf 68723570860077) (lf 12765570287955625001034) (lf 208915598770268))) (node (node (node (lf 253969) (lf 3326245) (lf 253969) (lf 253969)) (node (lf 837765199746654370) (lf 109963377180726) (lf 837765199746654370) (lf 837765199746654370)) (lf 125907840311491) (lf 1876069)) (node (node (lf 47832446984211) (lf 3359067) (lf 47832446984211) (lf 47832446984211)) (lf 12282405043) (lf 129207314784459) (lf 136355080093896)) (node (node (lf 6241361947) (lf 1106053) (lf 6241361947) (lf 6241361947)) (lf 66524279119913) (lf 680003) (lf 69826438291535)) (node (node (lf 1351717) (lf 10201735192) (lf 1351717) (lf 1351717)) (lf 139100905971869) (lf 990912328639266970) (lf 210015244501054)))) (node (node (node (node (lf 1597603) (lf 3326211) (lf 1597603) (lf 1597603)) (node (lf 1368103) (lf 15704662122) (lf 1368103) (lf 1368103)) (lf 69823216672799) (lf 69825364451415)) (node (node (lf 663569) (lf 3522869) (lf 663569) (lf 663569)) (node (lf 15906218149) (lf 125357748158536) (lf 15906218149) (lf 15906218149)) (lf 127007486189767) (lf 1892455)) (node (node (lf 1253401) (lf 3441003) (lf 1253401) (lf 1253401)) (lf 101716973740197) (lf 7315628109) (lf 1941613)) (node (node (lf 4228128799) (lf 14630821978) (lf 4228128799) (lf 4228128799)) (lf 11584834534455804051498) (lf 1761367) (lf 13577299093589848621104))) (node (node (node (lf 1122439) (lf 3293453) (lf 1122439) (lf 1122439)) (node (lf 819750800901554310) (lf 128653061865496) (lf 819750800901554310) (lf 819750800901554310)) (lf 1441185969646010400) (lf 17114587295)) (node (node (lf 14161191059) (lf 3408193) (lf 14161191059) (lf 14161191059)) (node (lf 16040468655) (lf 136354072559706) (lf 16040468655) (lf 16040468655)) (lf 5436416009) (lf 1071984270166769830)) (node (node (lf 828750302635262088) (lf 3391859) (lf 828750302635262088) (lf 828750302635262088)) (lf 11437260579666835947542) (lf 7449747535) (lf 68726792429613)) (node (node (lf 14966841503) (lf 10201653272) (lf 14966841503) (lf 14966841503)) (lf 855787295844221082) (lf 991319) (lf 16980549813))) (node (node (node (lf 630829) (lf 3244315) (lf 630829) (lf 630829)) (node (lf 58827831861283) (lf 100067638165556) (lf 58827831861283) (lf 58827831861283)) (lf 14161633475) (lf 1712289)) (node (node (lf 99516071190675) (lf 3342667) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879694480) (lf 139654620758136) (lf 11879694480) (lf 11879694480)) (lf 58829979623499) (lf 66527500738601)) (node (node (lf 120409073885339) (lf 3441021) (lf 120409073885339) (lf 120409073885339)) (lf 31339772813337) (lf 1712209) (lf 8523735147)) (node (node (lf 2886000675) (lf 15301927012) (lf 2886000675) (lf 2886000675)) (lf 8389107765) (lf 122610379350219) (lf 1711436585126035516))) (node (node (node (lf 647199) (lf 3309863) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 126456051843126) (lf 1417261) (lf 1417261)) (lf 1026930679425286276) (lf 13134568226422340206628)) (node (node (lf 84023517546404981246148614) (lf 3318163) (lf 84023517546404981246148614) (lf 84023517546404981246148614)) (lf 12550856883) (lf 129207314768067) (lf 61030076801099)) (node (node (lf 4093878293) (lf 1187973) (lf 4093878293) (lf 4093878293)) (lf 8120639513) (lf 5839151123) (lf 131407411994831)) (node (node (lf 55528894275619) (lf 12080783412) (lf 55528894275619) (lf 55528894275619)) (lf 1135011022429847708) (lf 8389369947) (lf 17114718431))))) (node (node (node (node (node (lf 548883) (lf 2089213) (lf 548883) (lf 548883)) (node (lf 88253503491431971867082756) (lf 13422362641) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 4228341791) (lf 8389369885)) (node (node (lf 1695889) (lf 3457321) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 109963645616186) (lf 3288703013) (lf 3288703013)) (lf 56630151028807) (lf 130307766132933)) (node (node (lf 100615985504407) (lf 3424613) (lf 100615985504407) (lf 100615985504407)) (lf 6863008549520194945170) (lf 1053962173398212802) (lf 13355929156955920744490)) (node (node (lf 12684861595) (lf 12080021509) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 14430134419) (lf 140203773452463))) (node (node (node (lf 303109) (lf 3514795) (lf 303109) (lf 303109)) (node (lf 56628540153895) (lf 17046683665) (lf 56628540153895) (lf 56628540153895)) (lf 140200551866543) (lf 69825364418591)) (node (node (lf 1204243) (lf 3522871) (lf 1204243) (lf 1204243)) (node (lf 3288719399) (lf 139651399532616) (lf 3288719399) (lf 3288719399)) (lf 127008023109831) (lf 13208364209916567371814)) (node (node (lf 88520954929301) (lf 3211631) (lf 88520954929301) (lf 88520954929301)) (lf 101716973625493) (lf 15906480331) (lf 68726792478821)) (node (node (lf 4228112407) (lf 15704342533) (lf 4228112407) (lf 4228112407)) (lf 105016045559987) (lf 12617996332616565440534) (lf 811059))) (node (node (node (lf 40134926082057) (lf 3260687) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727112241189) (lf 12214255656) (lf 57727112241189) (lf 57727112241189)) (lf 4765294659) (lf 140202699612319)) (node (node (lf 14161240211) (lf 3391811) (lf 14161240211) (lf 14161240211)) (node (lf 16040452263) (lf 136354743648356) (lf 16040452263) (lf 16040452263)) (lf 128107132035271) (lf 57731273498697)) (node (node (lf 50029725442067) (lf 3375481) (lf 50029725442067) (lf 50029725442067)) (lf 105015777091751) (lf 7449862223) (lf 139104127639757)) (node (node (lf 2214830105) (lf 12214255623) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 991305) (lf 16712114409))) (node (node (node (lf 1286277) (lf 3244321) (lf 1286277) (lf 1286277)) (node (lf 102815948431523) (lf 125356405981236) (lf 102815948431523) (lf 102815948431523)) (lf 5167980613) (lf 6778806307)) (node (node (lf 810733704834072708) (lf 3342673) (lf 810733704834072708) (lf 810733704834072708)) (lf 3557187619) (lf 12175328513094859710530) (lf 66527500509225)) (node (node (lf 837756402579759250) (lf 3408255) (lf 837756402579759250) (lf 837756402579759250)) (lf 31339772715033) (lf 14027448525) (lf 7449927727)) (node (node (lf 11208532131) (lf 16643981319) (lf 11208532131) (lf 11208532131)) (lf 95509714816837451367415836) (lf 122610245066955) (lf 16980353213)))) (node (node (node (node (lf 1335429) (lf 3162371) (lf 1335429) (lf 1335429)) (node (lf 125905692565667) (lf 14630469649) (lf 125905692565667) (lf 125905692565667)) (lf 8523341879) (lf 139103053766861)) (node (node (lf 1433759) (lf 3244331) (lf 1433759) (lf 1433759)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 98530627489893313900199942) (lf 128108474179749)) (node (node (lf 118209782145171) (lf 3359079) (lf 118209782145171) (lf 118209782145171)) (lf 33538661834773) (lf 6241755211) (lf 130307900137643)) (node (node (lf 12684861589) (lf 12482723845) (lf 12684861589) (lf 12684861589)) (lf 1116994424628740248) (lf 680005) (lf 1144045712696787118))) (node (node (node (lf 1351813) (lf 3211529) (lf 1351813) (lf 1351813)) (node (lf 88858040197222780681601030) (lf 100065759117336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 860289795624386718) (lf 14967070927)) (node (node (lf 5570224147) (lf 3440955) (lf 5570224147) (lf 5570224147)) (node (lf 4228243499) (lf 128657222615126) (lf 4228243499) (lf 4228243499)) (lf 8486466157489772093574) (lf 131407277777095)) (node (node (lf 101715094462601) (lf 3375473) (lf 101715094462601) (lf 101715094462601)) (lf 9002857885867424759956) (lf 15906480325) (lf 68726792478765)) (node (node (lf 10805829783) (lf 16912449541) (lf 10805829783) (lf 10805829783)) (lf 103916399648923) (lf 122609976533143) (lf 2007219))) (node (node (node (lf 237585) (lf 3522835) (lf 237585) (lf 237585)) (node (lf 89464347790445215167578120) (lf 14630469672) (lf 89464347790445215167578120) (lf 89464347790445215167578120)) (lf 6644392003) (lf 1827037)) (node (node (lf 1677893651) (lf 3227975) (lf 1677893651) (lf 1677893651)) (node (lf 3288719401) (lf 136354877866086) (lf 3288719401) (lf 3288719401)) (lf 1044949476249747652) (lf 7047274537)) (node (node (lf 10404224882845128286226) (lf 3473785) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 855785096552530070) (lf 13893198023) (lf 1135037413930598604)) (node (node (lf 10805813401) (lf 13422362631) (lf 10805813401) (lf 10805813401)) (lf 33539064504365) (lf 1794139) (lf 136905574121656))) (node (node (node (lf 1679517) (lf 3195173) (lf 1679517) (lf 1679517)) (node (lf 129204361715875) (lf 138550545711156) (lf 129204361715875) (lf 129204361715875)) (lf 97926681079912863791333380) (lf 7181459523)) (node (node (lf 30238650343447) (lf 3359063) (lf 30238650343447) (lf 30238650343447)) (lf 3691405331) (lf 129206509478091) (lf 136904835899593)) (node (node (lf 1286173) (lf 57349) (lf 1286173) (lf 1286173)) (lf 3825639449) (lf 1728595) (lf 61030076833839)) (node (node (lf 12013854883) (lf 17046683655) (lf 12013854883) (lf 12013854883)) (lf 139100906021037) (lf 999920078253867210) (lf 69826438225983)))) (node (node (node (node (lf 1597575) (lf 3227907) (lf 1597575) (lf 1597575)) (node (lf 1026915284114751620) (lf 15435874321) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 69823216705583) (lf 1135028616763637916)) (node (node (lf 139273) (lf 3391797) (lf 139273) (lf 139273)) (node (lf 15906218155) (lf 139650460008506) (lf 15906218155) (lf 15906218155)) (lf 118210990497987) (lf 1062977070777794724)) (node (node (lf 7896026202252887867526) (lf 3539303) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 11363446580124630417428) (lf 7315529805) (lf 1071986469458493610)) (node (node (lf 1302559) (lf 14362001413) (lf 1302559) (lf 1302559)) (lf 34638710399019) (lf 761877) (lf 7449944113))) (node (node (node (lf 188423) (lf 3195149) (lf 188423) (lf 188423)) (node (lf 127005338427555) (lf 119856968712216) (lf 127005338427555) (lf 127005338427555)) (lf 1144019320927797406) (lf 17114587351)) (node (node (lf 10134659219) (lf 3309887) (lf 10134659219) (lf 10134659219)) (node (lf 7449600047) (lf 125358956118106) (lf 7449600047) (lf 7449600047)) (lf 5436416071) (lf 130857454854342)) (node (node (lf 828750302635278484) (lf 3482023) (lf 828750302635278484) (lf 828750302635278484)) (lf 1499191) (lf 5436465227) (lf 8389501005)) (node (node (lf 14966579355) (lf 1105937) (lf 14966579355) (lf 14966579355)) (lf 105015911211163) (lf 122060220711062) (lf 16712114405))) (node (node (node (lf 368645) (lf 3277079) (lf 368645) (lf 368645)) (node (lf 1400875) (lf 16643981352) (lf 1400875) (lf 1400875)) (lf 14161584323) (lf 1810641)) (node (node (lf 3556974613) (lf 3162443) (lf 3556974613) (lf 3556974613)) (node (lf 3288703017) (lf 138554169589866) (lf 3288703017) (lf 3288703017)) (lf 1044949476249747592) (lf 7047258185)) (node (node (lf 120407194837147) (lf 3375485) (lf 120407194837147) (lf 120407194837147)) (lf 1515577) (lf 16040714439) (lf 1135037413527748780)) (node (node (lf 2885984291) (lf 14630469639) (lf 2885984291) (lf 2885984291)) (lf 68723570860061) (lf 12765570287955625000986) (lf 208915598770236))) (node (node (node (lf 385041) (lf 3162407) (lf 385041) (lf 385041)) (node (lf 1053937981860438178) (lf 117659958689846) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 125907840344261) (lf 59930162520101)) (node (node (lf 47832447049751) (lf 3391835) (lf 47832447049751) (lf 47832447049751)) (lf 12550840499) (lf 120410416439491) (lf 136355080077512)) (node (node (lf 2214830101) (lf 139269) (lf 2214830101) (lf 2214830101)) (lf 66524279119897) (lf 679955) (lf 69826438291503)) (node (node (lf 29139809902627) (lf 327697) (lf 29139809902627) (lf 29139809902627)) (lf 851282596235411612) (lf 999919527894007962) (lf 1720444884026638398)))) (node (node (node (node (lf 873787397950718084) (lf 3350935) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 30239321546787) (lf 16643981329) (lf 30239321546787) (lf 30239321546787)) (lf 96114251522628260181950494) (lf 52232909938719)) (node (node (lf 1187977) (lf 3359031) (lf 1187977) (lf 1187977)) (node (lf 15906349229) (lf 126457259802696) (lf 15906349229) (lf 15906349229)) (lf 127008023060679) (lf 57731273482279)) (node (node (lf 18143619768329) (lf 3457387) (lf 18143619768329) (lf 18143619768329)) (lf 103915996995749) (lf 100344827939109294114947140) (lf 7315742821)) (node (node (lf 6375612447) (lf 15301640197) (lf 6375612447) (lf 6375612447)) (lf 11584834534455804051482) (lf 6376054855) (lf 1657385143260282928))) (node (node (node (lf 1237127) (lf 3326221) (lf 1237127) (lf 1237127)) (node (lf 1035923583015338118) (lf 136349643374616) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 1441185969645944864) (lf 122610245099727)) (node (node (lf 10403111059) (lf 3440961) (lf 10403111059) (lf 10403111059)) (node (lf 11745452199) (lf 138553095848026) (lf 11745452199) (lf 11745452199)) (lf 99135754491495030974873608) (lf 130857387475110)) (node (node (lf 1269787) (lf 3424627) (lf 1269787) (lf 1269787)) (lf 11437233557518980268054) (lf 5302214727) (lf 110016824868412175078228012)) (node (node (lf 8191210140627843104918) (lf 327687) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844155546) (lf 712729) (lf 16443547829))) (node (node (node (lf 9887797121271134814212) (lf 3277083) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 10994520702001000833058) (lf 102266661453876) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 945866985711370435) (lf 122060556337312)) (node (node (lf 99516339626131) (lf 3375437) (lf 99516339626131) (lf 99516339626131)) (node (lf 11879678096) (lf 139654889193596) (lf 11879678096) (lf 11879678096)) (lf 50033081278531) (lf 57731139051561)) (node (node (lf 102815008776339) (lf 3473789) (lf 102815008776339) (lf 102815008776339)) (lf 66524279136309) (lf 5436465229) (lf 7449960527)) (node (node (lf 3422871587) (lf 15435874311) (lf 3422871587) (lf 3422871587)) (lf 8389107757) (lf 122610379350171) (lf 16980549869))) (node (node (node (lf 647215) (lf 3326247) (lf 647215) (lf 647215)) (node (lf 3288703019) (lf 128655075131446) (lf 3288703019) (lf 3288703019)) (lf 1026932878448541828) (lf 13134550210374361710628)) (node (node (lf 84023517546408279781031942) (lf 3342687) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 12282388643) (lf 981897982156300482) (lf 61030076801067)) (node (node (lf 6241361941) (lf 10200743941) (lf 6241361941) (lf 6241361941)) (lf 66524279021593) (lf 6107586627) (lf 131407411994799)) (node (node (lf 29140078370853) (lf 12214255633) (lf 29140078370853) (lf 29140078370853)) (lf 1135011022027194524) (lf 6241869853) (lf 17114718399))))))
set_option maxRecDepth 524288 in
private def p2477835 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb6c1278883104224145d485bb132500064cb89ab00aa0d5c4c389090d821ee407f897f01d625e44b8802700460084000896f112e262c07e8bbb16ea0bd44298401043a2044454838105b6093c44188851042208c48288bf1752013409d81c1087e19545794ba98d821bbc3768bdc912f0d844c14055935601544c380eb112e202c40489af13662efc200840f0812262c5e0898e912f03fc4bf8055130e009c01283871316260c1718317112e208445e880b101226bc4d983dd05b6103c21d48f1881e1fd2477c94d11e120ae4b288ee80ab302407580551752262a02ac0550b42103c3fa8963105622046088bcb1305304607f897f12ef0e24484c7b90f9d09465b5890280ab265c3dc80ff12fe0e243e780eb000225bc484898b01fa2eec5ba88530802087440888630d8203fc02a8977004e008c4c18251110a208c45f82db0882066c0e44bdd9822268a484c7b901fe25fc1c487cf17ba3022412c9090fe620944b54bdd881e1b0407f897f01d625e44b88027004600844c182db04aa2204442882b1046258c45f8bdd088201340e0813a98232e044cf4c0f843a1aaa606c5670a652f9e24486a491ff14ec5f3484b91fe207e040881f1095301e1e9839e97f3048c3f84ba9901226cc40589af0052009c01187b917762dd41c287cf08020874360898304a22ea444189a310421ba44828bf897c7160c5f14c0588a612aa601c7750fe12fbe171831697a70e143e740ff82422fbc07f4b7b82ca0f0a07fc0ff0b9626aa444c829111120664a6888482472e3c48140ff980a262c4cb8123024203ac000896f17a6069c07f88551032211460484011776261c4bb896f08221024040898f0a6a2dec10e8983180e20ac4b18bc50c32188460185b2980f009c012802311022254125843906352f4e6038bd31365301e60382f516ea0e143dc87cf0d8208744b88027004600844c1825111022214415882312c622fc3fa843d0c322bce1e285b3065a079c5794c05932e048c09080eb180a103c6044c0b98021f62602cc05181320244d94c07930e202c5df89ae980b009c011898305b6110445d88bf1056208c4b1888517ba095437289929807160c4cd4b818052009c5c04c0195ee22625ffc76317fb19843524bfb8cc21aa25fcc99f0e621a0a5fbc6610ec62fd636186a697e70bf421283bc97df03c44c580eb004e00942e285a1024626ac4058bef135e10045dd898707ba0c6c44b898310420b6c45e844297e32f844414bef901226cc3fa8963105622ec22082db13052fb624f86b697d70b1404a4be997ca22f25f3c53d0fe12f964ad889697c718b42d94be192b624125efcaef0ec62e4a5eecba70fea268c30c8bdb893e16da5ecc89f12ca22ea5ebcaef17ab208c4a5485992a621625e9c5cb101226aa5e8c94b129a22fa5e7c1bd086d2f363fa85470fe5210e04081511086216e4aa885a97971b04013802317930b6c12a4bc78e621b0c5b34bc58ed21fc25e1c3ed07792f0617e834e977f009c01283dd0636225444b8bbf1131221e443843b104a23025dfc82b1042208c4b188bd12ba1fcc21d87950fad2ef64a78b430d4d2eee17a8385069d2ee61e687d8976f226c1288bb5904a221a5d9c74d00e52ec625285b8975f1f645d6c9491757256c4ac4ba9804e008c3dc83850f9e1b045d38251169f2d3c4b14ba78ec61fca5d2c6390b652e8e58a8894974320844884b9f8c3216ca5bfcb7f110d2e763ac86b8913b20a444e4b9b9056258c3f94b999292256c44b8316972f2084482867e91d7256c4754b959676226a5c9c7f31723251c5c7c96512c52e36398899e97172dac4a34b898f422e1e4a5894d12652e1632085b89707121c3524b818cc219fa5bfc937129d21ee4a2887a96fb0e74455c82b11552dee17e835516f325e44b884230842025246ac027004a0c5a413c82711a9233e4a288ce96ef17e42ea4b499692225a5bac2f5070a0d425b9c49f0dda1aea448c85f125222425b8c2e507a60c4a5b7c2e306b6089c18b8b6d8d5222545b5c965121d2da6235867e96cf198433e4b65854a097a5b1c6990d2a14bc23c4b558aae2d525b0c2730e352d7e331871f0e052d763dc87b296b7198c393870096b3198c3938b070e022d5e4ab891992ca24625aac2c901292d4e29385f496a3243c5a7c96511012d363d883af0be12d2e4828b4992b625225a3c0f701ea2c025a2c8a5168724dc48a4b4183ea1a6a59fc4290c96201259ec1650be12cee4128908967303c419e4b37844e0cea40ac81501a6204c0054b35842a1a6a599c58b0b12007a598c60f00e52cbe1f88746965b0c0c182801e96571c5438d829f0a4e01ca594c2c503e52c9e421883780be205441b4b258eb61a9a591c81101a62c86407800a963f13f438c4b1d8016017c407895310692c6e00588e112a6203a58cc33b162f251c58ac965113d2c4e36a867c961f2c3c4204b1191ae2c3e4a988e08e8f1d243a38072961b13ec32285ee961710543f94b098e622c1e1ee87d6960b127c2d84b0389ee117a580c22b045a2bfe0058081102625544214afd9086020257dc0cb01912be63ea8af79046257257ac4550e252bce2c28587003d2bc608585b495df1b2c3e24aed8daa1f12575c6cb14d12ba61b2837b148d2b9e1ab832d15cb0d941b88a5c95c72b8456386c3159d2b8636a86cb1585) (q (ReplayFast.packedGroup 6 0x338e17e87b299ab2bdc33e4b33929a241a18ec31d04222ccc3d9482198a6182c4104c5999aa25aa596c40f19bd227e16d84409043193c50688211442314c2c185b301d616c462c8a01144a17e44048a29081e337c4fe87b9113e1fcc4b3895b12b22ee44b18a04913f160c042806312fa26e403287590ec61d7450c8a1d094a2cb444f875699bf0b8c60e835919b131665128a0d1042288462985830bf2321c4fa8cdf0f7227f406b836f183a25744a6889918b227e266fca2519be27f4670c2f50f65337e1ee80d706de30744ae894d11320c5417087b299bb1cc45ff8c9b0fa920864108a0c99b719a43b68c6e99b32574633833c914f23144534b2d8f661c4c38a84fd03e22cb266acb430d49230e00d80bf1185334e062816699631d046564c5b85ea30b63df87b2922b19843988b209043314c2c1864f104216cc0858cd69043314c2c1864f104228642d8849f1961227e4be89b90f7e30b43d948219402334c0758cbd144a316c62985830c9e17e42d88cd514520d943e28947122a25943ac889f100a100419e82e305d62be44fe8a05142a1efc4104915890628044a78937122a1aac11389f899af172c4fa4cd594021d8c66a894b929625344b4885299ab1f141b489f899a7314c2c1864f0b6532f63058c5298b71b8463b8a0898a7193c050809f00c2019465e8a150c2e201c40587e70fc628a451086d50b7a28346298cd30fe625a44a6894b0b961f144fa835706ca316c09e8c5d1401334e04380650ec6318450c84ff08ba32ea668cb910fe1333e66087f4999b24d44604c618eb23182665cc650fe132f60308065197a185a664cbb9198f2eb43e24cc58eb21fca4b1c2f70f65228e4ab896512c625744a688a3081e0d043f9821d0eb21d8c50c8cbf8dd21ae263ec401081e102463e4cbd8fce202c5108a110c9e17e465e8a09100e28a42de8573141a31dc6298cbf0dd628644fc876306f6330e3f98cc197221f1265fc0a50142027c26b84d9093e118450c87630b9627d43f98969129a23b44a5859b15de032c1ab813c98ef029404f86c10d9631dc26b4cbd9016171c5104c538802314a65dc4a50b61314e0418061081e10245008a0505fa0ef40b48c53017e16ca65cc96b0f4224d649b8934965b2cb413a4cb785f61eca65ac4090fe532ce38f8cae8b1b006400e858c995f198c33e4ca78f4e0cea5a3c33d168e0cea422c8450101208603280610c2e20844048ca7144132ae39087d4994f01940308ca70c9e26e44be87b3165a0ed42fb84590b623292654c01b02ca230a410c80910412d5e5ab8702904332a441083bd1956314c3d94cab8bc61eca410c64f100a288465485f9010e02144dc806500c625f43d882fd165a0c0c17b8305140227f41af8807144a0f744108caf0f1a1d5413b83bf15f2179450a8cab08e632c62e38a08995f0bdc4fe82fd14020d7c4dc897d165a193c2fc877b195a286438e8aef175a1f72410c0850106018c0308169077e307413b89590ef6208450c894915dd32b63d884fd163e0ee42fb4cab8d261abc22f4ca980c601843f38ca905ee0ffa654c7e7101228843d9806500c2329e6098ca58b7a2832651c7310cf5328638e8694993f0f143ec4c9d87a61f6257ccaed0e622be264dcb6b12ad32664b0889d0625325e4b18c9592ca24ba649c7910e25324617b83bc991f03f43ec4c8d81fa1fc2645caf90f8932265eb895c990f028404f8c8582160e1c09d4c838eb619a43524c8185c60c4a62fc0a1013e0d5c1b2837d18be280263fc20316cd31f65028a0105fa0ef263dc2450f3531e6374879098ef127c50c4c75814a027c639c49f0dda135a638c0d7062d31be11386a69743089c3d586a7174224f2636c40f11e231ae19d8c6992d2319e4a688a298cb25a4631c94d122531863ae87131439317e4fa810b02753176030897d0216043c0714c5b8142027c1ab837d027627d262cc7b50f6e289450a83dd04060c6a62bc22718ab0b6c1294c5381060184628c0c702d1313e16d879a989b1d743f84c4b8b16059a5fccbf90cf931265a5867c988f08e435f4c4584721aea461c5010bed20a641488c298871db43524c4185d60cf257bcaf7120d30fe1c282f5065930f624486a898771db43534c398eb21a9a61bc4690cf530d60788c3388060cf2618c7270fad30be58b833c985b0be417d801e8e53198c394846d0cf530ae20783409853198c38f86d50cf5204e4aa8812964f2c9c0404c27851a0a1c2214c2585c60cf2611c76d10a530861e3843c983f0dc417283c7062520d641a805e95f32be44a546db8db62c86235867a902320445904c1d87ba1f6260dc0d70629096612c825d0bae17540a4814d09c6137458e4c1988121fda46bc95311ad0fee22a852308fd0fe61fd806d07f1305e0608112982b08dc35d4c138b06185a608c2370d7130262968478979714b423f4bc19782292c36c8a9c97831b9436b8a50977f1b040178031132a1b7c5d4c69913412cc65988a9f0dbe294a598c6c70d92292a579c611166125e624e86b692df18d4484c49b0b6d241610e86be915308e41a848978caa04ea442c21d0675214e20787f281ff087435c40558b7a265a000c05501fe0002411c7f5070303f43ea40ff86da260a07ecb8f12ad00064c38055135600041ab89090d8203ac0138023112e262c5ba821d1306) (ReplayFast.packedGroup 6 0x10ea4dbc4fd08bd26c638982970e352676149821492fb0bac2018361044e0cec4bacbd9087525c61008b6692cb1b245ca495b8d862ffa00fc999003d25564c6895492a726c44a9494d935a25324a2c9b51289250e4d48942928326544a0493f931224fa49ec981127924ee4d2893a925326844944921930a2482480c991120123f64ce88fc812b25f404a48f792fa23da47ac97b11e900f6015803c806725cc01948b9804222e2026c02b0099012e015804a8093025c01a8048812b25d404a4017802e025200ac0150129004e0098094803f275400f49559392007a4a9c9ed003d25364f4801e928b27c400f494393ca007a4a0c9d1003d24fe4e2801e927b26f400f493b93c2007a494c9dd003d24864e0801e9203273400f48fd93b2007a47bc9b9003d23d64db801e8117022c00f40898112007a021c043003d0106020801e807b00f400f40338066007a45cc971003d0236046801e807f00fc00f405f9172017a005c8b9001521d645c887490ff22e443f408191fa020240dc8fd1035234647e88d090d723f4435483391fa20ca430c8fd10c120ee494883a903b24a440e4817928a205a438c94510e121564a288549063251441848df92aa248246cc95511b122364aa888c90df255443748b592a622d2445c953111521de4a98876909f25344274847929a211a05ac94d016923264ad893c88a3256c22848c792b623da456c95b115921364b2884c918b259447a483f918a20fa458c8c511611eae4a187aa909f24fc3d5484d92761eaa424c9410f5519ce48086728a3f237c28f4451918e1142423c8c908a102d642680b4907f213c05a40819092020241dc8470101017e41f805e907320e402f481d9076017a005c81d0015206e40d800a902f205c00542518cc2094259ac7b716692c0601c8b009a43031469048c38b16230a48ac6cd122932a62c58ca8901f009c4074d018cc23402686c0431a1910ce37584329a370bfc68d4bc385ee2f0a63fc6c918fd03ee01b80fa839302640e4420b804e082a103c027040d08260138208846300e4118422f807208ba119c0390465123e01d848e892700ec249449180761242237c02908dd159604e85648093008c02440db804a036a60bc6ef1a6d30160218c04981300c46044bcb80622f2a2b6c03f182d12c602184b08953010c25444ad808612b2257c043095d12ae02184aa88fb00c423e404d807a013216ec0a50ad9039601680e481c700b407140e7805a039a051c0a305b90b7e05182de83a302840e8404b807a012a5b2c27f16c92d560218b54822700fc0894115807e045208cc03f0231045e01f811684870104121423d808208f208dc03f023511e6018847881d300b4074421b805e086a120c041048108fe020823e88ff00c423f447b806211ea240c0310901085e0178216843300bc10c4215805e08526a3c02d1a8d215e291885687f700c41fd480f8cc219ac336800b0412203c4a9886c9aef01c41ff4d7589f617ba6b9c4fb0e3135c625386be9adf325c3f94d6d89f61c4a25ac4b50f3135ae27d877d0e2524de27d855a923f24dc48f4d698c32197a44cc94d1131246e4ad891a9acf1d0c38985230d2535960db83bc9ac709ac1dd4d61894e156a420c8410101357e27787129abb0a5c13b4d5b8a461a6a6acc2b7056a0cea6abc17f062935560f483ba907b017c47e883c9aa72f543e24d518f620ef26a7c71d0d35353639087d69a970f146954d299a521e62409c8130015232e4a288ca9a9309c41dd4d47817206140734d4583de07b41dd4d438aca1dac5874d41992e1e6a4acc95b12b21f5a69fc22b0cda1a9a69ec76d0fe12c3e58780809a7709cc1dd4d398a56134269bc7b70f9d34d624b85b09a6719044024d318b061eca64ac4830aba1342487cc95121d34be27c845e9a5b157426b4d2b8f3634a63eb8d27975624c2692c4770d25348e1e183bb030e2caa3a8c71d0f451d3e3a780710ea1348606387b29227253448986a69a3f1b646274d1d85d610541cf4d1b84720d5268cc06f00da1d4a219c49d0d7510c6219808f0861345e20e8d158c4e1fd262cc7a718b21fca689c6ab1a23244c4a689690fe5343e16d84090875314617e87b307760f042118c509a1b108c5aa4d0b858609da684cb490625341e309861500e53416037807107ed340e0de84349a031b143e28b8b0d5133fe198832d031e038a67ec3cd15212d8e5b18cfb80621a6267cc36119ef0bac67ac403067524f649e87aa99cf089c67386a497d701045f54cf385ca0b8c5394b9584062e5463f4cf1837216e2677c5f10be611742804ced8cc2198c566484192a621025cacb950625215e22a850084a31a94128867a81f3020407c88471252215a675c2e50625314e2128354863b314c305831c99cf2d1419d4cdd85c62ce2483c7270fa923b616d87a291471b0c33d431d944a208418e8a190b3a029404f89b9010e17e44048a2919d628244518a150cc21cc43618cdd0faa120c4ae84d1129a1184483867a91471bbc26c84d708e612c218ecce718a6208405280a1013e25f403285f90c1628942b88809145233ac50484d709b21264230847f0f6e1f3c18e835712ba2534476859b0b7e032c4fa8135070e03ac4518a0099d716ec410431d92fa26e43ea8c1d0e3a27f418e869499d325344764ce790421bb4672c5bb1411))) (q (q (ReplayFast.packedGroup 6 0x32ca314c84b0c513ac622c854f095132ce1018cb29cdb1fc46268763159921ae17283cf14b227dc4df8a571b6610241e3886b0fea3b543f98bcd0eb21d743b18a5514a639b452887411d621c5452582570dc20e7442a87c49cdb0f1c1728aed12922f944568c1f073a0e7c0fe8205034a39b2435c3c705ca25a44b3896d11322f544568829183e0c54576839d073e10f40eb828102e606640928209039221ac4394ee391c21592770c6390c6a384276fcc291dbb048c62642b185623aea76dc3970fe53b6659d88489daf027404d87a09dab105c3b587f297671d2c5d94ed39c56080c5094ed1966619f2767c741005e00c434d4ecd8f5a16c2765c66911913b262b2805f11cd39362ed85d5029a05242fd8b1c87a30b941e88e4c96472c8c41a4ec788da1ccc7024ec58e3e19ea1e7c2e506da3afc76289e7143e10241e74ec593b22544761c8291d83102475d4ebf86da102475d8dd10fe93af627a82dc879f37941e382b1917e22f445d8899115a2e3c1e78ceb073e0ac41ce4ebb878e378a6f2c3c71bc939e617f8e789d730f5475bc7390fad31ee5fb873118f62d9a15ac2ab056a094a75ac2271b613ace33682210d4d3ac63dd87410dd63a3c38a4eaf88aa148c23d4ead84c20e72755c66f102d3aa63308ad29cfb39f40e446fb90be224c58f871909ea3a940fa831901a616440a8884f00f607960f286fa9cd7226418a42b1979a1fcc0fb81a505622bf43ae8e6a9d4f2eac4504ea58f6e1a5434d86ef08f130066008c9c9d470dcc60d4ea198020c5274dc7390e623a6c41b4e9f97562e7a74ec2d70e721e6a74dc99f0dd2268a74cc6e91a6d3a5e3768bec9d2b10246e7c3c71b9d39fe73f85ee9d271a6c748c99d0e313a3e4ce86949d1b162c745c3010f653a2644582609d0f2b543318ac69d0b158c39187989d070bfc3d94e818bae143c2ed4e7f836e17d273ec83b10d139ee11d86be9cf308d41a64e77915a22f273ac6d1044e1f1458b8db09aaf0b946ab4e738dd62fb2421c2e5062a0e7c1ce80d3034a210a738c7bb0e821faa6abc3d11aad39be28e88369cdb2bf4735c88d04c139a63a0869a9ccf095c38a4e6587aa1f5c142839c9cc71cf44b84dcb85d6372a730c9fd0026005c00a893e9cbf03f43fa4e5d834202b40a84e5b8cc21b2433f4e59802a248272bc01512991bee37d82609cab042c09c4e5399d60f3c728c1f71639392e3db869496fb0b941e9883b1082217c7258c9d0fae18143038835079e0a145be88949c970b944ae8957113222ac725839e9c9f1bfc1304e4d81b20c62725c2e51c2a0c5406981509c932d0c4244e478b0637c2722c76314d1390e3ae8a6a9c83127c35f4e3f8cce19944094e3d8aea15dc4094e3b88c21a6271cc7b71b8612945b14e3783da09d25cfc8a112ce0cf43fa80eb173d38d62b88ab49c67100c5424e31821638be24f85b49c5b08e42538e109c57025c04d82549c530e7c713c13f0be121565ea88ae81f70cf46ac885501f5389623586829c471d74557489182a222441304e218eba2b1270fc663155d387610e8c3a9c3715d4337884e9c3309a438a4e178ae2213a70ac2e507a2384e06c83149c23005c00980409c1f011c1294e0d8e0614443844e0b843a0932704c7450d35381e5f08e0584061a0a421c2b11085380e2a888569c0319ac3368afe9bff22c44b64dfd86ea0f3e17283ce8b270c5c3d285930cfd37ee3b18b0a9bf307a434d4df78aea15dc4084df581ae28aa2c0c581102d37ce50b89df164d37c608585b29bdf19bc6f6c57f119137ae112822115fd334666887c49bd311846f3c6990d260a7410a4de59b9e295a6f1c2db08753786085834e879f0f3c6efc1ff0625377612a825303aa08ca6edc5810afe052c57f4dd985b61e826ebc8d71069375623081f50d31374e11e801d03ce2d8a6e8c82912d9373e16d836d0875373637486ef153d372e20a833c9b9319a43b68dc79192259c3f84dc58aae12a26e1c6e90d6d370620c8417164d36fe0a68b1c9423284400b8013002a23f24bec2db12f936f617288c89b77231448c82590e05215642a88449b73361c6dbc8c912cd124601d853f0922002c4694db590b62bf26d9c37b06e229124e0c3c7138136c6175833a9b5f192432580169b5b100c1e6843a9b5709cc6914da99522100c1cf436b86d6291c1bf8a2e86d70dac1b48a2a9b4f29fc3938a7a9b4b06dc0b44da385860b1c0f94da1846e1afa6cfc0930aa21c6c4d882749b3b010c01f85b4823306ec08c4d9b91da28aa61dc669187536366c68d9988121fd26c8cd9115b21c9c5654d979b0e313453f4d958eb61c026c9c1b702cd364656c8d891595363e67687270cf536364788a729b17250c4948d898cc619ea67dc02f19f5361e20a87f49b0b00bc01683309b070be43d94d81837604526bfc6d90dc62b1a6bec32f066a0be410b404d813e01326bdcd79148e0d8c5154d7986f20d845174bff8e421cc45624bd994f6274452e4b95821e0d3a4f8c3d30e62274460087d693db01bc0b349e9805e00b419a49e58086010435f45a58cc2089c46486a90b4a0cfa4f0c71313621d5a4eeca81129a07b41a6499d83d226724ecc6e30f892756516838714b927461018b70939b29ec1c38a3893930cc4197829b042d271637687ce93830b941b689bd84060c4a4dcc40306c2) (ReplayFast.packedGroup 6 0x27a636e820312b331243e2489b913626243d7895913d20bdc034806710160ff24acc7cd1136262417a898d05ee264420183571eaa0b843d887af0022003c0068cfb1342202440589b512a60f343988959173d226e008800f001a226c7b6c80b12a53d9e16d824c9137226c7b389a11ed71b047b4c011001e00343988b0712ba3c9c4904f6791361b04008800f00d600340178ea50dd21c7449d8921101226d45dfc3dd16df0b6c5b6c7631a55226e3d7889b137b0d5c3e7489b8f5e33ec4d08f5505c200c40158011001e003444d84d509b21f3c241849f127619844de80d713020e1c490898d04061b241ee822716da0c4a4dec6611eaa1ec4008800f001a248410186c916de25541a286510b65226e4de889b167626143d78cfb134226542358bbf0e6238124dec7af19f626841708011001e003449083dd13793d56007800d00223d5449e85bf13313d5e0e0865e9eab003c00680111eae24fc40589531ece0f744908387131a3d543d788090f9a26d467d840f13421cc47ae4f67801e00340088f57127e00b40158809027a04e44da81cd02360bf415889909eaf202c7b38f5713013d9e4cc82f5131a0bdc4c88f55001a003c008880b12a60b840788809136a10541e6833d18ce248445f8f6585b626e27aac80b0f5e01a403383571ec6262417b8f549ec70db44c24f61855224ea7afc48919053d7610186d905b63c7445f843a9eb7255417a89889eb31ae435f86ed09513d5e3d7806900ce0bdc1c48f5587fa27a27a9c46d1ea3119458e4f4f85b624827a6c71d0e621a6c4d04f4b909a255a657c205195d3d263a2874300e53d1e113866b067e03d440b4f4588b6152c2584f438916123457f4f4187e60fd40394f3f88060cf445387aa9e770a6c79d4f3d88a612c279dc18707fd3ce61de829507853cde17183dd12c93cd61e6897c9e671e645c387c49e6305a46d28f2f835a197a796c2ad03ba097a795cc9107820b046ae4f2985b61b8c3d04f2787ba0db41018f1c99b3103c1718cd9160d3c9636c86630eba19ec791cd1f1db32f844984cb38cc63b646594f2187c2071c2214ef3867a3bcc20688409e3f1f5c3ea83e107be14547644f1d9666226433e8f1b8f4e0c4a78ccc19192e347a78bc38516ea0d3405b842302293c5621283ba9e2711ac2b98f119db219ea787c7ad0be217dc0c9852500e53c3633382e7109d31ee1f1873d0fad12d633382e711910aa639886610d861d8c25a87f305521a944888c63175624cc3eb84390f350aa636186610e620aa4499893116662eac33d85950fa92e061c2834c88d300ec78742a98ec612d43f8854508d200ec3f982a903561b0c33087311dae1e6442088e1170219ec59d895f0faa14542b24b818a8a144c2b244b58ec61b0c330873112d2259c4b58b3318c62eac49a8b670cf62e045fb8c7b0faa1f5c76b828d03aa14640c0883d10e62c1c10344698ec61b0c330873108d21fc44b4896b166624d425a867a88d31d8c78687630d861cc423484b70f3111a601d87630d8619843988933126224bc5998bab171e2d9c33d8b810faa1f5c3f9828d08d206041548f0f906e3c0a786c6c31dae24cc599891485531d8c361873105660aa45fb8f0b921e1e6a784c6491e0f1e144024f058366044a781c5451e0306ac57e4ef3867a0acc19f40cd819a0ba418a4b258cd22c9275fc6dd0f893a3e00a8017007d22be3108c028df718843f845d38c3a2aaa1bbc5730bad0ac61588003081226fc4c189f707a60b941bb8a570ba61fd476a87f3179a1d643ae876314aa294c37d895d12ae2264455839d073e069441d808115fa217c4498efb16e20c641e8835701a605442b9884f1c7e3a6452846fb87a61f5c38e873114a21c543db86e91d1d174e4c189f707a60b944b4896711322eac4568c9d0fae3ae41ce839f0bfa1814303871d0e621c8412b8a4f103a20f452886fb14a90dde4df89f707a60b9475f837712ba255c44c8bd511562e3c1ce839f1daa2f340d28afd10de36cc77943778c3226fc4c189f707a60b9464e8eb90ba618143038a4f106e22bc44c8ef115ca0ddc5158e47079d22be4578969073e3b545e681a515f93bfe5a483149d7f260c4fb83d305ca1fd44b4896711322f545d588ad193a3ae41ce85fd0c0a181c527883d10e63bcc5728377145616f475f4efb83ae0a041304ef395da0c4c0eb828104113b0e36a8a509d83172c5154ebf949a2df63168e4693e3076c10443cf8b7a2932001c2b1079e3afc204836d13e2000c50987b71df5000e7618ec1000622547794003993a181c75c8605107a224c1e987d70e4217f417288ab171e2df41ce8ed500060982779cef319393b0617288d517ca22f47604efb93e20f4c5098efb142e1ba476088bf117a22645d58b710fae3bf60fa8ca09df71b3c3b18d6f1dad3b0e76189609df31cc43d14ef78cd6213a2e9c6230c420f4c1728c9d1d72174c3008603073e20dc4588afd12da3b525bec3d305ca22ac5c7839f1daa2f340d28b7c902b386c33888149deb1cc43cc4ef385ca0f4c778c59706293bbe2fe8abc9ddb255c46285d49dd716f44f34ee991622582435c6e313b22dfc12942b190d60ac44058a589dcf0b4c21d4c1b86de306a158c86b05ca3afc40589eb144610241e3836d05612e6e5cd88ba88f7130c229847a9dcb16ec552484b8db2)) (q (ReplayFast.packedGroup 6 0x4400782cf13120e3c016802f18921f641e283330f723e3c4a64c49914e25745ea8b731f8104864c68121081e26d40068011001e100c4808401114e0b3c4c48c49129a201c5b989531292253c5d589351eb61eb43df89a10e621b5468b8c311b0a250a68bc00d0022003c4c684031202103c4da8401059e262403383c5087232443cd87591a2e20126c2c011001e00346c287dd100a17e42fe87810f0623f47c580949eb73d34008800f001a31244a688a716e625245d582cf13120e3c016802f06660f143eb4d858022003c0068631049223f2624cfab1319048609088a7859e26244c6838f06ae0d946c287b9135904861678989071e00b4008800f001a00bc0908c67114e22fc4a88b731f8626b25b9c2cf131231244cac7bf0f8a1b544d04121859e26244c68011001e003419e80eb024222fc45e8bd5132a253462487ad0f7e3f1c4d04995931a0cec10e833d059e26241c7802d0022003c006802f0f720cc41c48921127a089c07889a5003e2dcc2e48994849317f43ec412182423f144d64121859e26247ad87bf1342003400780110f5a263419e80eb0676048422082490f8a25247e3cfc711fa2f8c7b84fc78022003c0068573119219842e385bd134a2504717801e9eb7263419e82cf13120e3c016802f06660f147ad4fc5859e26241c7802d0022003c006802f1f871ee419983c51bc624826efc3d91bbd3efe21383ba9f6f0f64189828708753ebe069883e975309c41e149998a8a1a92167c06900ce0c245d483ff1f6e26d40068011001e0b3c00f8637133226047e18fbf131a0e3c0348011001e0034200840312020eec7d788049f8700b401581cd021204d27e0c80913593efe4c682e306b2003400780111752254c1ee899913020b3c00f8fbf01d60cf466f88a117ca3bc27dfc3dd005a00ac008800f001a04d45f181c111fa10f42fe8fbd917a2eac60e4fb7801a003c0088ba912a60f744cc8981059e2634171835912f625cc016802b081e3edc19e80eb026a070421e88bf117622645c783150fe62f3420e80a901f53ede1ee897b12e600844508c6717562f9445f8969160e30741898fb5087a1fd43f98bcd051e14740bd82ab033e2c9a5d4c98d100e26d4207899913020034008800f05c60d64184802d0056202c4a68ba90f8a251c58a833d01d60e3409c4fa9857e1c527d2c87b04613e26138871a9d370b2421b42cf9f120b3c7d44da584e2109c1e14d178c623692167c2cf0022003c0068f89124226341718359061201a4033840f1f6e254c1ff8fbb0fe63a6c68b833a9d3722846338bab117e2c1c3ca8fb49a2f0044007800d13322604490898d044e269410e897b12e6103c7dd8bcd1a2e2bf43f9875907ba0b8c1ac802d00563e9409a81c1087a22fc45e88991756384c58386b90e6e3a6a7ddc3dd081e0b8c1ac896912da2264633882906260cec7dcc2451f69397e2fe861d1cbe30727dbc80b1f110b3e008800f001a3e24490898d05c60d6420582cf04460cec63388bf1eda3ed61ee843a9f6709dc1e04f898022003c0068f889f630b8c1ac840d01ee0cf2728c1ff1ca1384e1ed8e12849309244c24c2186b2100c6104faf858602543c082769f5b1d743f94fa5931a16741718359071e0044007800d01d6046c0d9833d0372100c1de89009eff1fd45e6862893330044007800d1efe202c006800f0022254c1ee898d1f4a266407882e306b2035c18a8895162a0cf47d5c40f1f5320244da4fa581ae263417183591f4a3e9c18a8be5101226d42078b9e9f4f0044007800d07ba3db27d2cfa50022003c006858311fa17f47b64fa5801a003c008880b12a60f744c682e306b2035c7d1c3151132257460e47dd8e621f727b0c6ed1ec13a8675087d69f431d745af4f9f847a1ae27cec23d0d7d1dc63b888409f3700c401786c10d31107620e833d03521fd27ccc0ab029d3e5e1f18eb6916720744594ba997521b543dd89a09f2b18143ea4f93867a2e8e5d183149f2311242724f8f871e00b4017832b0f7e0d5c57c89a09f07058c7c185f697531b04018802f0daa2ea27c6c6470bdd3e2e0b185f09f071c441e14cb38db232ca7c0cb43129e2bba7bec7c51ef721344a34f798b9624f25dec22706d22ef44ec4f779b0a262244dc75b0cd22e821c7c011001e00341c789550022003c006889b129a00b40158f810b7a260400f810b1efa3e0a7adc121087905e6220817908750e3e1c782e10022003c0068f5b1eee251c58a8f79067a03ac3d88f7b0022003c006889b1f1316f44a64f838f6216ca7bccf79081e201c4da438f9f1226d4008800f001a3d6c7bb8947162a2e3c170802d0056103c19e8655071e04f47c14f89900e3de27c3c2d31ab21e6a7bcc00d0022003c4a98f8712020bf44c682f7127e226c4a6835f1eee25245d58f79160d3e1e7ad8f8712ba2f547bb4f879ef23e161e687d69f0724f47c0c011001e003444d8f7f8b9625327bec65502693dee2d9801e9ef31ebc7a6c031005e3d327bbc011001e003444d894d0f5e31263e28aed18913d6e008800f001a226c4a6837106ca3d6a7bac41b1ab21fca7b9c2710e293dc62de8998871f03ac19b8011001e003444d87b1005a00ac09a893d071e03c417b801f0b6618646c64121838203ac016802b024204d44c04f6f881e0cea7aac5c7132931263608cfb1341) (ReplayFast.packedGroup 6 0x162c2c489548b0314c40c980728aff15fc2c04fab830605a27d3c18302cd3de659988991e3619fa19aca01002a004c00b895485571fcc5e68f5b05562bf2195c3350f5e0caa7b5c029004e1a0a7b4c6b90d6e126411c80429ec72bb45a58c289e931054585833b1e8b1d644824f418186360279bc9f5002a005c009893c9e1f0b8c1ac833a9e031ec41a6835103720452770c4d91e8a1352072c0bd01c93a3e3ad8a6a9cab2ab475a8a889c5b0cc405e8af29c230b64593400d801a3c3a6d5c00d1e8136760068ee09a4700347474bb3801a2eca684c00d1e91341e0068e2c99ff00347084b35801a36aa045c00d011502260068088807f003401f408d801a0232020c00d00812cbe0068d9c8087003402149e5801a2792595c00d1a0d2c760068d2295e7003467f49a5801a2bca4d0c00d166901ce0068072931300345954747801a1d1a4c2c00d165d26060c98189077d25ee1ad8f3692e717044a048fd8c3a1fc2329c52309fd04860c3816680cf0a4c13a402d801a00b2018c35f05c634243e2402f8a763c02016c7590ec6279449d402b8c4e104c3fc4021840207e458e401183fa0b9c18b400f82220d3a006c1210022003c0068021131200ac1c283831ef22532015c02113120484016802b0022003c006802f129a172c2de89811caa007a010cf63024200c4016802b0022003c0068021129a171c2e585bd1282260400f810b026a019c4d2849f0b6e194c268406780ce2684008800f001a00844a689210dba080c3e2894917c225ec2cc8e5a80432614008800f001a00844b987b512a6019c4d086d911f925ce03389a10022003c00687cf10163dac4a9402180ce268410181210022003c0068387127a17242df80d71282007c7b4893b0d9225cc72d8595004222644ae8fa70fba3db24b9c90d113a25ca600cc0116e13dce3bf8f729f5306cc08a4f8f836605a27b8c61d18993da637680310056127c26a402180ce26847a68b670636008418b4f4d87b2081418d497b80ce26841018be117ca31fc72d831b062e0a44010c3db004125961e382e512c925ce7d3831a8043019c4d0897b0042146c232897310692f46088835481ab0f9406a831a96e7189460149b5847e0b1c7d449918eda1fca231c4630cca19fa4b9c97300420ba4173881091fb019c7b489a0871f104c59340958c3a1fd2017c38f005a00bc3dc833080cf0044007800d13221efc3db893f129a0dc4008800f001a26443db894d0f5a04842e385cb0b7a25044c0801f1c6224ec5778bad00cd01a62f785590e25019e008800f001a26443dd89530f7e24fc03389b500d23072035c7810c8a2012034cf4d17a22644006800f00221eec4a987ad00d617e42fe88fd0c6220142f782c70aa614043bd823e80cf01a403389910f7e1eec1ff8f4d17a20044007800d12a624fc1c7897b12e600c4010802f160e30747cb871d0e6e181c2fe8697106a23f45b98413081210444808841077a0eec29a8163057e02527adc19d033e1fd27a6c99117a204841c783550022003c00687b7129a3d340858f789e9b0044007800d13221edc7b8894c99f70d2c2dc4bd188020044007800d13221edc4a687bb12a61efc49f837107ba248416d89d917a210ea5b9c6c10022003c00689910f6e25343dd89530f7e24fc1b883dd0f8a3e3c4a849ad811e04524d4c2c5047d26464c889a9101626b24c8c00f001a00444d489ad1eb624fc4a98991136a33ec7a686c10dd224845df893a93232dcc200899096e726a44d68031005e2dcc34d4f9b8eb63dde16d83dd1a553d6e090838f005a00bc1c2833096e733ec3748121071e01a403587550f662dcc7aac7cd06992dce008800f00d608fc04982c7057e20145b9871a93230034007801112a63d34090838f00d2019c016802f084a0ff44c88333127e2c1c4b088291b9e26127a8c43b1d9f1f5c624cbab11792dce2f384fe935326a44d2802f00621a643758f54935300c40178d4f0022003c00689211f362dcc3e2894f126a25245d582db13521e6c3ad89431d9e1f5c4a949a98022003c006892105b62dcc7cd838f005a00bc1e28333127e0f744ec8953129e3b3c49a89a896e70e3c1ab83751eed26a64d4875b0f352636159898c932b077c0ea8312931b0a9c21d48a785de15dc46442cf81522c72090c995114e0044007800d059e26243dc894d16e625245f087bf1342263409082eb12023d6c4a982ed05de1e9c4bd897300422be439886d51892181c302867b07be3d424cac00d001e00441678989131a048417589011eb6254c1c7802d005e0ccc1e289951e9a1f5a4cac98d132a26d420788a712c23e3e414843b05b62612624c00d001e00441678989131a048417589011eb6254c3028607132a26d420788a712f625cc0108b731292251c4a88bab171e20a43eb87f3179a1fd421e843b0556067c1458b26932b04846248995078a00340078011059e26244c682eb12023d6c4a987d70e3a00c40178f8f1342345e3df869a932b00340078011059e26244c6812105d624047ad89531a2e3124302860705da0bbc3d388a7071e25ec4b9802d004200bc19987b90f7e25344d0899512922f847c783df0fa620e4438881708ca19ec34086dd040d3e3e006800f00220b3c4c4898d05d624047ad89531f171cc43eb4f5b871e00b401787bd1b0b0fb41994d17801a)))) (q (q (q (ReplayFast.packedGroup 6 0x1e263c480930f1539362b98e4c9ebb0db47ae4fef8e6234aa010c02700412ef63688bbc9e8700ec7a142b186120ac26f5c0391bd513ae2758feea02f1eb480b4cd986b2336278bc2fd1e2d27a61ba89e89c7339cc71c4df3934637ca82dc3951b193f9e3318fe692cb0db44b24ddf86da377a763c6d91d8d25c636489708923112c2484d9f8ab2367a621c6691885398e3648e629ebf1b347af4b218cc62c82017c09d005d3c0e01d8f02a0b31dec35f4f1585fa3c520f2c28503c938de15f8e36814b153c052406783d2019a782c0bf1e09415e26a854b09b1415603080150026005c49d497992f2414a7d4c0bf1f51414e0308013002e00544f2505195061ed45404beb80c22faa67fc01519fd413e10a869aa09b0e1c60b504b83ea118434b50498cde394a823c4010fe5411620a8db0a087100421d50418f7e00641088af2a07f0f74640c359190140f618187b2a077011c1bc8254a0730bf4212834ca06f0bd4085838306a12ede0238bb718e140d617a8af3201e00647ef503387a63a82818c3cd1ec932661ee8c98a05f0f4c3eb502d881e3c3a144c28d05120932815c1ef04792e7610e8b9ca04f0f347c28c491ec9407e0f4821691671ef41f687ea87cf22cc1f3500184e61c527e7c0eb170b160c5c24d6f9676253c3e24c4188063102672c01903ce2bca652c2e3067d321e33381d50cf931f67e7877898ef323c3f94c5d87be20da417c82f009128a63dc8bd2944b19843534a21843607ca50cc3870229285617a8b80941b160c6714a098b0616c2502c7270cc630c433e83c503ea0cb2500c1e7042d27f61bd8ebe93f31cd441a48f7881e198436482271a221a9a410c75d0fc335bc68f431d844e244a052c459095502862c387b2813f05ec21e408787ba0b8c18a40858f221c52041c01902cd01961f080638c0e1f62030d01f14520c7451087e1144a019405280a1013e0214041806300c2021c2de8a0d104231dc32f8a110c3217f42b988f713f223c43fa8a0102160e0c09a83ff1a8e31f24fcc31d194a288247bc6190b7a283405280a1013e04f409d80cb18ba16bc50085c711e228244b484d119d211842cd431da03e28a403287e1144a0294050809f0106021c18e865f0c3227e41c487b9027a03744fe8401081e10245008a05190e0bd41a6864d0f6617a42c483c303da23da4fec0a100ca1f84512901f14520c74052865f0c3227e41c487f512ce27f45068ce5143216ec8008a09182e28524fec8c7175627f24fcc0850106021c7309027070e28044fc90299f7623c2813c0a1013e018409e813b016e039a812c3870f9d33961c487b9138a33924fec0a1063a0294032865f0c32407c3f08a25010a020c0438c870c5a10dc50885fd049230745dc8377078a27f4502813f1921408e1b283409c230b4c70850218e720b643cd501f901228842de80a501422834410901b8c6e197a4fac5d50faa136c80d406580ca16fc4fa501d8b121eca809c36301ae0f741718ba3202540663b5841b0fe5335e06b831a967b162c59e4c7584220cca5e4c6e5143b011c1bc8bc880cb27d43f08a25014a028404f80850106021c0328a0d1042335c510865f101218643168a29142217f480c8a150b92282463a86ef14321e4426c876308e61fc427f8967175632ac3ea8a1d20371c743895019a002286463a85c91411405e3d8858701c60cca6b4c3df087532f629d85470f311f8605280a1197a202c4038a211ad21f8280ac75d1969404e2078b38a02313f42f74f3184ea1c6a630c2db0885317e37b86b68fc328a404380650fc228543dd8f310802103c2048a01140a0bf462f8c4d143a1d043f8875918c21c5413987b308ba13fc2c588f698ef02940508c770cbd317e65e80850106021c4b48bd5202239c41f68c5f1cc140464b5893512d22f543dd8a29010a020c0318061143a1d7462f89fd07da3fa45e18277003205a430587eb13f21c743718c4e98bf0dc462f4f3194521fd4652c96917aa317c1bd89f898ef18b46524c5f994a317c5048c770f89317e37087c48fc319d465e86d5014a0284042808300c6021c32f85bd141a18b462f87c5129e251c5da8b8f11e21fd43f88a01080210243b18a0514320bf43f08d1b06aa08744fc821705b6093479882031cc13cc6052806107da2f0c3de833301723cc23f0c409140a0bf404180610b56043c3d981690fc231f2807c331016e2bca806c28b0875402e38e87950fd60f1421d5009838a10f2803c16507814016393867c9ff71cc47fd867aa00717f43ea50019016202451282a914512c8636b8b209fff05942fa4ffd92622eac6554ffb9676257c3ea4ff985d639227fbc5791b6e02527fac0c301821eca442c40111093fce09e813b016e046a7f8c67f0f4e0c5a79ec4d71e7a13627f7c74308ea1c4c2ab845e9fdb0bdc17a8feb879a29ca7f4c3ed05ee0eea7f3c71f0e013f965398a9719b62a427f1c96d1fc320a421d4fdf86a226a41a74fdd8036038a7edc40305d626e473bce7707393f6613987189fa30cc4196818f1fa13f5e17b832d1fab0fa41f580729fa71efc17c8331065a1a5434c818f0a5e3f4614f80729f9f207c4964b298e160a745948b1c9f9b0c0c18289549f97109c3c188049f931f543ec873707ae20d27e3c38900953f1616d89d9170e1e6a590c71f16413f0e3db869a9f83) (ReplayFast.packedGroup 6 0x298437686b70906127424c85a71cc202242df80eb02be28b40e681bea19b01843d781e30fee1ee40d38a6b21823d247d38b3520e61eb474b8a610b663b342e484a7094a28b473090cb820202227d3c7b90f6a29bc3fb8f4903c6201453887b714ce1cc47d350c78f721ed453787f71e92078c4028a710f6e299c39881a714d61eb42fc85fd216229942f890ad1f4f426c52f48238f5a17c416e87c70d6e12a45f1865f036602fc7d341e38f721ed4537880914e2100486087f70f6e299c39887c70d721adc16288231e921ee43da8a6f0f5a17e42fe90b114ca153c0f147f78f72428c3dc87b514de1edc53381a714d642f43ac87311e920aa4534877d1cc2431c52e90cb080231741c087f6a1971ee43da8a6f0f6e299c1548a690e6243243ea895f126a42ca864cf490f72069c53587b514de1eb42fc85fd216229942f884fd0366058468d8088a18f1ee43da8a6f1e921eb486188f10bf217f44b38a65175617c47c2816314bd431649a879aa14f32343ea4f498f721ed453787b714ce069c53590a7217a3d22861c7d501fa23c285ec77f0f0629a41548a70a1771ebc0dd81bd069d429e3dc87b514de1edc53387310f721ed4537880914e2429c30c81a714d61f544ab8b8f0fea10047a490732173102452f50b7996a427607e8f848d8f11ac3634f498f723d2484e8a630c6a3982857c23b0d71429e3dc87b5216e29ba84ec7b91e9218e453141a78df21ee485781a70ab220243c4878f21760b1c85c86bb14c2127c85e41a79012069a62ec2c90f721ed453787ad0bf217f48588a650aa6078e2f881b51cc1069e85787590f6e1ee453386630f6a29bc0d38a6108d62c8436b89031ff6246485884db16b5069e3dc87b514de29c437c90af0f121d644fd89870f6e299c4e1909114c615c486184830aae1e3c15182c30592069c30286072162136c5ad909d123e1fcc3f8895f035618946188c5d15f9069e03087b90ae21ed453790af0eb21edc53387270cc627ec4e187af0f5a241c846895d12be255c477891f171e2d6c5af87f30fe2069c26d81e3073618743128a5f14ca2bf41dd83c30bde22340c38609214e097a861c7b90df242bc3c486ed0f6a29bc3db8a670cc61aec163878f0aa6153485884cf08c23fec36c8a44a15f42bc860c7b90f6a29bc3db8a67217f29a415490a2a15f42bc3dc90b914c23a5c85ecf4914c542e63db87b914ce198c3da8a6f08d61b5c85c50bb8f6e1ee453386630f6a29bc36086ed14c211ac85ccffb216f17f47a48a650c5a298a85ac1bd0d721adc2aa8beaa15f1ee485187b90f6a29bc3db8a670eba42bc5ad84db2162241c4af89350f721ed4537875d0f6e299c39390b39a3e2912858c7b90f6a29bc3d685f90bfa17bc53250af8f721ed4537875d0f6e299c39389fb130e247448f891b1666257c4b58931164230c45308e9714c61fcc62686251e3e10e43cf50ad80c205940ae81630f5e13ec27a84fd1cc201cc49f826f214a1c541648da321570a6c1dd484796661ee42b887b714ce119433d88470d82120c24586b714d142a60f18260a14f09f403941a78c4e1fd40d385a6a13b1ee43da8a6f0f6e299c39386630f5e25a44b3884f1756246c6188707078a095c84e50a580c213f427a815d02ca01cc594808a9e931ee47a490a3901229c27a4c7b90f6a29bc3db8a671e920aa4534509b9f0a426607e8d989e931ee43da8a6f1e9218642b889fb0f6e299c4e18731213229ac84d8a650bfa1f544ae895719d22e3c46287f50fe217542eb82b70ed2136c0d189e110762bf4284885111b2139c00384650b3605cc2df80daa1371ee430c862f0c66398484d8957171e1fd420090732143366452f509b8f7218bc3198e610f6a29bc3db8a670e621ebc3eb83c521361c6c2f583c11f0a297a84fc7af046e07ca84dc2bf0f8e1ae284cc7b90f6a29bc3db8a670e6218643d78663189a25a44b38b33109e2eac48d8b210fae1f547d08a61078a17f412b83990dda299452f86b90c5e18cc5f583ba9e9318643dc85710f6a29bc3db8a670f5e1d642ac8f49213229c43f8896912ce2eac48d909b0bfa29943198e6105860b243bf8bff14d63e843eb8663078a213c84ec3bb0732297a84dc7310fa942662ac863d0f0e39827a4c5590eb218643dc85710f6a29bc4fd89870f6e299c4e187af14d2198484c8a710c7a18c44018e6114ca0b0c3c185fd0e6229ac6558957118a36ec2eb8f4914bd42663dc8a690f6e299c3da82a914dd425e23584890d8f1b1c128509594be0bac52e50938a4a1402848c49f1d99423e1ac8c32a11b3d2c3ea508b951a080c5244bd997b2291a844c35906da291a843c5f70bde06240b350858e622a32841c0bf02cd4206534891514c141fe03080131a4541ee330907aa0fb19844514e8f9d1e29a283dc6c30d4941e613683baa0ef04242d950759c92320a839c0610f5e09c458e5071831e0ffa837c3c303da08fa836c429078e2a52835c795087541a6164878c9747126c7664b3997462ce2833c061002a005c0098952a0cb135426b852908fd418e0dc8b54a0c3118426a505f858e33fa82ec1110b6533fe0308cfe9e9304fc1e145a58d921692792c2eb1e9125ee398897a91371b3c44d4e398e3e3c926c7c6e91c71337637c8d8e995f0d7466e472b8e5632ba5cac30117291e2e030818500e5)) (q (ReplayFast.packedGroup 6 0xd4435d90630d7143766938798a1b7154c86cc5830bee2e142f781890db5435e05b8112a1ab109c1dd82c3100935960de8d64a1a71aec35b90d1858e08f2867c30100322dd41c280b7139143366328a24a193103c3fc49598daa256213ac7190e260b0c13a50c780c200540098017120143061608274a17f153c22c84fea17b007427c8276a16b018427a80730c1a055c2f8483f906e204c0688145107d420e08783549d9b0c14181893e9a47023c04984a90fef006c08a47e98f0e201236dc1b32105078e0f186db0aa2153c76681e30db61fdc4a38b8f104629c4200809514ca13ec7d68a6a8db71b6c3fb8947171e208c53884010fe61d643898e428db71fdc4a38b8f104629c420086db0fd2299404a87f51a46298a3f4d0b50fd21fdc4a38b8f104629c420087ad0bde18643fa46dba16a1fa438e87bb14ce078c3fb8947171e25245f0882314e210040808a6d0f5a15542f78a65012a298c253849b14d2298433086daa16b078c3fb8947171e25245d5882314e210043d68a6f0fea186485a871d0faa17e485e8a6b132229a485f84a70a9e298c2f7809514c942fe080882314e210043fb8947171e1fcc85e8a6b132229a485a87590d6e1a143e050bd94de1fdc4a48bab104629c485a871d0faa17e44a38b8f08021fd430c81e30f5a42f46ba8a64a17b29bc3fb8949175642d438e9002a173062c0e850b5904629c43fb8947171e10043fa86190fe61d640f190b514d61c4c27d854f14ca0254766cecd14c542d64118a7108021fdc4a38b8f1f5942b63908a6a83c704045368fa703c642d284fc6eb0d712e9e0ae83c083c71eb40f182c9058a3904534882314e21fdc4a38b8f08022e9a691c6191d991fde0808a6d0fee172c51647f7820229b484f87c50fee42b40808a6d213e1f1436090b51a462baa0f1ce6103c642460dc85b29a4701843d68bed212238bc16481bd1a4542d60808c5d14d942b60808a6d213e1f143708a61215a2e8c62e50b1893616c2856c10114da427c3e286c10ab242d4575509f820236cc536509d94da0d9452e4fa78b8e2982691c1051a45208e40088229d130f341244d4390ee21b2586c5731191208e40387ad14de350c212842d0856297c7308e890f0a208c7d3894917563e145dc87210bf229ac58685fd14c93e9e0808f8394da3d266d987c49d13350c215842d1cc2109452f8a6f020229b43d68a691d122524577837d145a37c462e4e899756246c7d38bb89a8729bc2008a5d0ffe350c4a489511756231c48d88291d123d247c18a5f0852109c7308f9914de3e9c6558a6b14be27ec4c380650faa1c7439b87130e2a207426d84fb09f209cc42f8a65011a15cc2ec85d5014e06940a74fa794d21eb42fc85fd14ca17bc58684db14d63a3c39086690e013e0e7a48a5d1a8629bc20089fb130e211a7a4ca5d02020d945364e8994ba350c4a38b15129e24d44a48bab0ffe04045368a6f080227ec4c38365108e297c21484271cc23a247c184a71e913e661ef82d908753e0e0808a6d0f5a1afc10e834101d616e47a4c5c114c53a26411853513f6261c530849d0d6e1bac5338a450e623c7c4764d43820229b47448a6906ca1f143708d429d130404536836515dd350e530909118bb16f4531484792a220a44a38b15129222b45d583cd05d62ee47c28eb91b620e7c1ce851d02ea1c8441a898d03ba3a22411c6c1020229b435b849d0fef29143738a608f9317642ea81a51f31078e31a86391cc1069e0dc80c882031ee43da8a6f0f6e299c85f81a70f72040453187b514de1edc53387311e9242443e487f714c1069e86087b90202298c7a481a714d61ed453787ad1d2e29843fb85f90bfa42c40f18a65215a17c23fbc0610f6e1ee453386d70202298c3da8a6f0e623d240d38a6b0f5a1f544ae8b331c4a17240fa85b31d9a28b40828109094e12946918b2f04de427a0f1cf490f72069c53587b514de17e42fe90b114ca13ec27a84fd104504063dc87b514de1edc53387310202202453882a914d23d242fc85fd14ca069c53590b10f5a17c485687c903c6189c3128a5f027e136c4fd898713863e1420483cd12ba255c5c788ab1daa0e7c42287a705e20bcc42388168f931ee44048a711e9242c43da8a6f0bfa29940d38a6b0f5a17e42f890ad14be13ec3db8a670eb242f462e8e612192297484e8b0a82031ee42dd8a610f72428c3dc85bf145a078c2d087b514de1edc53387310faa255c5c785711e92069c53582a90c3a18943138a6914ca04043ac90bd0efa1fcc730840121721ebc3d68f82820301843dc87b514de1edc53382a914d21bb439887d512ba319c0d38a6b0f5e1ae410e8101057e0b1411d8b1d0fee2972080c0610f721ed453787b714ce0aa453486ed0d6e126424e86b9043a1cc43ea895d18ce069c53587af1cc21f240dc8101020e010c52e8b350fef297c1a1c41505d60d0a3e4c7b90f6a29bc3db8a67055229a437686b7093a39840e684990d7212cc0d38a6b0fee010c0f6871b0e2a13d43ab806d01ce1f2409b47f78f6e1ee45338a450db207343da8a6f0e621f544ab8b8f12be24d44ae8ce91e9227ec4e187af0f5a058406481bf019610042cd87f308da350c47641e380c21ee43da8a6f0f6e299c3988f49034e29ac3d787f72182078c86387d512ba23bc7d39073166a433453185710b76) (ReplayFast.packedGroup 6 0x477c34791cd0606007423c91d10a463f642f98789076e1ac40f951df8d160c0c69851db8c5e473400e91db1019477631785eea3a72ac45558c29155d47361818093003a109432291db23a64734377868f0dd2090c0f98479076e148c2f951dba3b213b488b91c8a3b317bc2f987ad07561faa8e9d1d3239947565318a6d0b8229828e9c68f0d16191421283030126100436087ff0f6615bc2c191d10986132c37584770cbe156c12181c109f607cc1d4826700e6062c0e7833323a6475456d8a8315a229648ebc37105c62c628ead1d515022b3c56a8a5705c6226a8eacdb30f8a25444149178a3a728b453185c514d947463478303003a11e429185290be6156c1db84ad239f1acc0f951cd8c8a00743ff83fb08fe11f429484c30ab5472e1b28f62a3931fac345847ea38f1eb423f86ef223220328e2c3f100e5470e31981b10cbd47062948478a37f0d5c1af835106692c06580833aa37b0aa449451bb8a621c4a5d3cfd5174d46e60dc81b3078546de1628436a36b06cc05f811aa3672b442fe8ab8a363013409e46c58d8a28945c587c4a2e316f43168ab4a0231624808511d844a1dbc35350778c7218d483ac01522e136163349074998f1ef417b8d848993201426485bd0b9641da609c6d506e2331c58444c9900e16f43d8808f012229dc2c285870b0625542e385cb14ea28bc0e68109037e16dc24f878d1826197c264856b027604d46a381850f160c8c88e816a9827160c2c38189182605ac29885251fb141de53b9077145d46be2de8a76a35b0bcc42651ab8ef620128d4c7bf0f660be417d8042a34f0bec17c9182a34b16c42d984a72347042483f48b7916e107a6dfc1491b7d46861bd8de2a33f0b1411e519d8c96192467f519b82060e4a8ccc19d1cf9465e216863d100946563908f76a327041c1c9519190961c7c7915185836e0bf41e18d65052a09da6d7cdaf22bb192c32488010ffa414c325864922ba08ec8c282ff23061afa8c2c23b06aa45fc2d78da0a2bb0c04009823b210536be6d7801922d64614215842d22b946168b58301100a1ad48414dafa30a20143f491811a36460c2dc8daf0f6201041aa5185885610b43ff915b22ba414c0469185231f0d2c35f518d9dd20e7a8c5c2ff011146261e98d4ca30f10ac2168016a30b005c2508daea30712940215181822244d28bfcbd106aa420c89a917da2e600fa8bdc5cb0b8e28ca5e8c42d17a145e61ee843ca2ef129c68684210846414a8bad05f0d7545ce25286bea2e3004c00b8944a2df1c7c791867ca2db15640de82c9002945ae08785870b7145a63bf877d20fd459e4388838a2cb192c088842d011e346c35a8daf0b72161c044516389fa09d28b0c2db1fc33f844b0515f85b634aa8aec4a5094e004c021515b847200543c28d70a2b306340e85157802e004c00a801ea2ab253c862c7212189454e11d8d070b7145463718a52a29f2ee41cf914d8bf2389a8a5c781100945268a4819101c54526071914780de062c8a1514587fa01bc0c6819322870b7432f514195e6038c89fc06d042d44f635c823b12f144ee21587e8a2732eb45dc5137847610ac1a651358f0a1e1c83f50b58f7e084c7e8869a9b5f36bc2c285b88ee7013409c42ad884a2012155c63321690a060ea82ad05020aaa3b8c7730ee139be2fe85d89a8717c42f7815d09ea01ca350c3dd131a10ec1898fb7048a0aae1188d43041105fe20786a10cd605fa145c3dd117e25744b48fb5087a2c1c60e828b055605ec7374b4798ce213c3358b46a2671c6c4d88e36a26316242c5893a97d310ec5f483129ac70e1c02542cf87de358a0bfc3dd06b20b8c3f9896912ce25b444c8c67175620a419d833d183a2c1c7db8315132a05fc28e82cea25f07342168107037d332e3b68ccb187544b60a68e3ea2572eac5dc4dc58d72371435d439992d2259c48d884f07321c0a423c403108d44a61378014a24f25243e24f7b8cd23dea892c6bf0d721bac25451238cd243da890c2390de9447e5d987eaa23b01b413383bb078210a40b4511b8dd625e288cc7eb222f0fc488ac3ef00e5444e26e8b26a2232d8438a8985053e149c3ab510f8cc630c43938b56a21b1e1440285550d7d3c1e31d8f06a2170dec52651098912187454d500d85224032883c36105da087c7b7510584ce0eea881c7c5172232d2594c35706622b92030c0611651160603085809f8f01847e34fd180c23f427ebc0611fad3f4e0308fd2801b01840064dab80c236aa6cec0611b392ece0308bb29a1301846844d0780c2341a59ac06116690056030801480270184009401780c2005a6d7c0611b5d34360308d0c965701845954b1d80c22c724d2c0611349012e030804a96ab01845aa407380c201ca4c4c06113111d1e0308746930b01844c25101a1fe2b243da8ac6a1ff1eec3db8adaa1fb040453687bf158d2c66368822716321f1235ec06119fe004c00b801500861af287dc6610d8a19ea87cc37115dd43de17283711ef73dec57750058cc6401287ac3c321e7061c0b440cd86de0332878c29d0665395e03080171cad43be2de8ab4a1db1e9c19f484786ca211c3e24fd580c23f52875c29f053a0caa874cc491f09439e3dd8d66a1cb238447188e5108220dc11480d1102d438e37684cea1c3100c42350df80c21d1c38a4e5980c2005c72c506380c2))) (q (q (ReplayFast.packedGroup 6 0x1a3c3458a21085a49f43d885890b16010401e803f24f20d442f990cf02ce01bc0c381831d4a0ccc09a8392a4fb1ecc2f885ef018a49e293dc6310bdd49e642b8455011949de55a8aa70b822b7293ac2f50661422e8458a5ea4e72ccc631867b23e949be31f801700262cba935c10f0942010a934c4c324cf114c254526195ae1db456851ff87ba3d72762ca91151a3d8c5494d21a3fe202c69083fb23fe3b14510846123b2200430c921b24d147fe7628d2107f6486c510840124c2499c935926f24e2186423086c123fe11f2937d26124ce49ac1fd921b24de49c63178016a4df0fec23e86ed24da162c8988953237a2512936c2fd0bea1ecc0b287cb007e3f7a935c3fb167a17bc2c48f6188fa254c4a28f611251499e93083fb24361184933861924d318bc83a80170026395c4a18edf1251499e59e85ef0b12160c90a9265929a498e2de9156a4c30fec90d923f08c21b042129259066a005c009907f20ce11f44a18929170a1c9c8ab8d8b12062dac2de8e570dda396482a9253844e2c92762cd2107f648fc510840108c21b0416482c5084e108492885f50bde0eac30c8ec50fd61ed435f9252a4bf2abc2df8a3ca4bb0dc41ac8a809d8b48fc23086c124ba3b1437692369d8b18643168ec4a4bb1afc37951cb95b2364455a8ad3154e240c5b58f5e9d8b472c76287f512d22ccc8e985bd1d0d496e2de85c715313fb63e387b29a43288469083fb243610d41fd925913da3fb292cc6450bde48562c4858b01193fb631885f293db005c00989ed08fd34861fd8a2124a217d47f6808f242a1ed469081210fd548561fd8a2124a217bc4008619058a0b2420084610d824854929c62d23ce3b1691e87f512d22ccc8e985bd158e3b1456a523d956a16f456e5235830e1b6a90ad23f0d7d30a65658ad918522b727f6ca211fd947fe3769234a19f02e490a4fed87f649442fa85ef1002023c92284cd0c320b1420084610d8210c440686ed23ce488431683370fea25a44b38b331756493c8ff924d247a04041e28fed070a2dd4867832f022a049c929525785d649562b8889aa4a702fc08a9215027949462c4858b0115493e5648ec515ad49365ff87d6a4972bdc7c252498b7a2aca923c5c7154136466c88adea48b11f4240801b13d9490e265852909014906037807107f948fe261845308f948f65ff91cd0fea25a44b38b33175619ec3eb923387ba299a8e6cacb14e2364457b8b08a3872ffc9198ac89443473400e91c314421a3c909923b002a058c0de85f310ae13d413984790e2a1bac3c8523b86060b1491cc26d03e5484e2138429002928868e18303239a007420084610d8211fc1fd847d00e23f642619213037a45b400a8beb04da109c2108da1144248de30c9235a3ce487c91787f512d22ccc33d8bff24671c7c56b4a2191662882918cab10b7e28fa915c36b0f89472e56e8acb15b2472c542521986ae0cb28f7cadf159647bc90c52139fb20c0c20086c123b217cc0b183b7002a2fac1648427084207cc6d081f5243e479c917867f2456240c56b921315a148be5288ac3158a29ec916c99118ca336a915c2a914a648a671c8acca43f296c56f8ad315b22a146c8822712062dac592521d93fa293290cc9fd14b5470e8e6921d09961b0490f868f0dd61bbc90c8857244a470c00a52278b9628c2912c2c905821c5290cc4012432489430c81bd002a2fac16081f305c20be417f8631244e1fd44b48bd523e2295c549800314d9489e52d8add14e20dd452d8ad315ba2c6454252258be6055c00a8beb058207cc3d885eea43f473490e84c3003a118423f83fb243601bc90c81f500321b0400a8167059217cc3898619243e3684378880b23ce100491087f512d2259c5998bab0cfe2a345628ac924470f346a6522194b62b7c5658ad3152e2b6416d875b079a3fba90fc01902ce20042f9521d803a11f423c868f00de148c90cd219243706f40da85f2a433006400a8beb02ce0b042fa87b103e5485e216842b002948560c28166a4272e3c4c84c3d956a2b4c61e8aa6a41b060c32f520985ca301a8ffcbff205e29247028a8ca3ef29a45318a6b1ebe29828e6d1cd0126024400e86c123ee1a2c34791ff09da153c27d85490aa23a9423c86eb086a282432f8807085e0bfc3d9856f241a42e490992090b7a2a4c1e6920ea4272b6c54a8ad714de2b446d982e51ef548465298a8f1b9e29a285cc32d06660e0c85c520d878a483c2de8a4d15662ab49068aaea41f2b3c52b8ad515b6483616d875b0e4234aa0c5c1390276062c073520b8cd21a9a904cab115122ab4557912314c5481e56d8ad714b22a0c56892058eb62ef63348bbca4072a242e18a30a3ff473431791fea40315c454451ff8122007400c85f323fb059c037818308f247ee265865ea3ef473404883fb0032007423f806f02ce47da8fcc6450be547de31785f2a3e7479c8f951f5958a2aac5618a9d0912310a8f9c67f19ba29ac1018a54a3e32b943e251ef969636428edc7f323a32b143b68ac29997089c665497b94b62b2c5698a7112f62a128e6d1db239a1bbc31791d0a3d747ac55a51ed954a2acc2e18a40a3d72a9c2e18a42a3d3090c0f951cda3b6473400e847f07f611f429484c30dda18bc8f051e799da2b143348ac2a3cb0aa453351e3956616fc52051e19fb2477e3c4855aa3a3) (ReplayFast.packedGroup 6 0x1cc912840125f635cc93281b903620e3409d8d7b1cea3ad44ae9281152632745365265a44a10ba6b9d225085a35cc3d992cb0602499297dcc5b25ee10ba815c68b1ad61ecc3bd926920561afa510c58914414be61b48b18a5ef1ecc6c182fb01114bd644d89730b064bcc510c01b09fa2882979cc0925e3130c504489b9136193c4b952eb8c1a01ca946d2eb251a1f52977c57115654bb617c82fb165d4ab604592ac913725cc44d801b0b12115451052eb993a4ba66558a6aa5cf16ec53052e595624b8e2dd8aa2a5c30ccc196838301c54b7e54392dd8b762a2296dc5bb15654b660c8819306654b5e56b8aa515663d7c56852d599a617da44dcd210d1e1a2c4b9852d0d82302475284c309961bac44d92cf8c16203295fc1f301154a062e585bd1469226e305889a96530e0c196489b8a5a3a9450485f908021184306889b01964afc940856f1652481c96783cd15254b3e9038b2919fa2ba475a895d19554a0695b90cf250217da95fc0cb0bf2118421592bf0ade1ec42c580e701c60e0c19683c51653476c3ec895d19d2166a44dc52d1412183403985f908024b3c96a856f0f62226c59487c5128e2c542de8e5491372a4c56a8a57159e2a04175889aa5ab4adc903842f256e100404982c10576215c15085f7078a0fe40b380c525aa0d5c19852d58fb23ad44ae52cf941210ac95f858b0bc24b3a969ca57232a29b2968c38324e94b3e95c92170ffe156a95fd2bf25961eca6bac559002d34866ba8973259e177469081bd179600746cf8016a59f4b3c4b94d7384d235cc00a4ee99dd20e72967c3fb1796006c2c48a209ceb2a545418ad115b639d452c52cd97722a3275acc6717aa1f145498a57159e3ad454052cb85fe0c040464c79a38631e295fd2b710ae004c510ca210bed4ade04881b510ae17da937cac71ff62b6a6bac9730c1635d2914ca5324522b0a6bac46112e614b41fd8bcb090235d42fc86c1256e1bb493752b79aea2032953c5bd155d49be9378ac915ae2b7c71c8a58a4df470c2008f0ba3ce3c2a8edcab30b7a2b6a785c7d512ba255c5998b8f1b2219ec8ed4d75803628842c488010bed31e65f08bab0faa493a510c189036a059a1d4ce7107de0fc41d480730a461c624b9c973257e48946ba8a2125964a9c0de92bb18f21bac3778473011a1e4438992b90bce49ba63cd2a7037a35d44b992bf244a4aec9658a21253e1c4c2ac8017128231e478552a792e64afc912868f1aea28848088b3d254e4a1c046803f008613d47528e570b6e4ada965d2bf0d1635d44b992cb10061c4c38a85e707661eca965cd75085225cc95f92250d1e28848088b3d254e023401f804309ea2e147529264a5933f5419945c5956a171452152c786ca1f1295fcd7512e628841fd921b1ffe4a9c95f87131006156400b847d011a4b0431692b8a5831bb43c852bf85922bd404552a78be60edc38c4f0b80264afa6bac9731e1648945108d75037a367c00b8e8b0dde06f40098017254e4ae2956c0131cae19049564d7592e63c2c9128a2120223a2c26186ef250e35d401f92938b6e4ae26bac58b1aea004a943c1b50112162c2f84e8ba53e3a2c23c4f0b94423c2c4b951d9958e2b7456d82a9159d3c2e1fd921b1a423c2c90a8d9f0bdd3c2e1fd801708fe3a2e03882749a430b24389497394423484345868f250e3a2c9498f0b0fd60fbc1f883a700e6148c23b84751ffe4764020803f100210dc1a887cd12e54afe046894d0b8218b48ab4f0b944234843478e8b25264a1c34584010d824afc37486ef253e3ffc78592c1258a162400b862f25794b164aa894512862484916893aa58731944c852c193520bf43d98589242a44c44a989451286248401f876d0e422dd47bb8e609e173ffc2129259066a005c83390551cb2250c92982db0eb61c8478552bf944234843478e8b25264a1c95f92c1257649c495c52c1a57e2cf495e858925714afe2c1862d257b2cf493c85eea527024c16082bb24a2215c7ff85f501160eac0ae847525254aee00985511ffd25ce3458a0d253e25cc7ffc58b1ffd4ae64a692b78b7a007a350c9950d414ad605b85b4a3132a4c56a8adb231229b294ac57125294ace56b8a8315a2336c52c4ce786b6339a92bd2b324ae298a959ccf305622a449008a73151e226c524525794be29745358a4524ae29a2958d1f124f94abe5478fe514914ab63179262a5571e3c8294973803e25cc4a652a78b0649ba952d2a71529390e7218a70a53f148c22a8478a4d716cc9358a08a51f1d8c547527d95262b741588a6c9cab29dc72a8a4c9d174a1c690868b144249f421884350126494442b928f0fd617d40c38e8b02cd4a4e1508072a51f4a3c30c927d08623484347868b08024a4c377862d253e4a92954ca9515be4a9e1588a6ea54b4a643fa896d10524a8c2dd8a8714c2373c52552a395120ac4531529f870a0bd419683c5253e4a867728ab2a53f4a643fa896717561f5c390929d95424a6e2dd8aaea5332a9c94bc5bb15694a563908aaea52749f4406529185ea403c1a8528fa50e49f421a809310ae288492885eea51b1c84548528b8e422b6293ec80124f94a2654485c514614a1e048885724354a1617283c7073d4a0e3348db7132149f6510927d250616242c59251011210ba941c5f10bde06d4940c85724ff024c217527d9a42)) (q (ReplayFast.packedGroup 6 0x2a4a9a8c1bb26a14d560d98be2a6a72a5c56f928b1f094d460d985f280d313ec034534fa25207ca9a6c37114e142e617a90b8a6774a7c23c8e8b0e261c648de806f00324cec0488790a697061c66952358c5a48d29a4c2db1fb54d1e17c82fb25ee022c95b52358b0617c491a85b6a66f160c04893370c8617c28eec4fb23b94afe38a905f257e1e429a2c80d1f1b201c7c65343873a068c0a851fd8f620d5467f92b1008147ee40293270be53e368fe86471f1a160c2c591fb0996197c0e69231a50248c29a0c3a3073e0abc13051fb88f24a7c037852926793e368fe86470be23e340d691fb253d4ade72b8015218e419c19a88b911ea211a6d4c3cd1a9a36a272aca8914ee100c72a51fd82461a3c1d38631256e1ec42c58805255a47f42f9929f0aa61bac82f8e59002a41fc863905520ce0d541e6897d1f814ade31881230d1617bc2f8929f0996197c0c18cd30f654ac63d8823506a94ab63d88da324a14a265498a57159e3cd454051d3a53e3a2c8de8014a0b719149564803a2ce081a091cbcb1006162c92183fb08fe01bc99e81228b8b0b6c5284123900611fc038806f07f6162c5e581230e261c6499d82748247048c40183fb1796162c23f806f02ce17cc23e84cd0f5a48fc3f583a70d8218c432a862f1a0a1bc42c186190b161ec477f92ab20be49446d1931b06423fcc2e24f2f85d62a0277fd0531b422792401cbcb100639fc75784cb0c663cbc2f84ec59dfe1f12401c80323a61bc22e2d2310b8a251c91545c5971e4a2482d85c493db02dc01f480382462f2c1d392b70c6218bc31688570bea1bc430c84610d8211fc4f6806f19a61b6c3d987bd262648f4958927d128e2b945c78d971d89048e09188030b162f2c23f924307f601bc03887130e3209d499fd33b267b18cc98b533b82ce44a42ac85f2a37b1c4c16187189d53004c8de4ca395963aa465151bda0ce415400a91bd20e94ce6009906720aa0054494873121f54cde0478791219d4cd60478790a6671e0c132c2650e294cc60b08088a3170c048c5532f8e6240ba996d1ab1ad6191c3fe90590e2a0afc829532b84ca38da8e9cd6b179611fc1fd80710e3239fc894827482470e9c2308803179611fc92183fb247e01bc038858b0b061ec436086f1262e186431886330c5e4aac9288da1046e48f43ac8da30fe2086c4b4931b1666048c2de91d2a6271ebc9895329855229ea401c80310194c9e2a98856a64b103c539532387a60e8a990d1290e294c7e1348718a19f055c0b090cf00e5466e1aa834d233600fa98ecc6519694c562f793150be9433e70c8088963324ec4908901129a25541b28b18a12b433c1994b1988062c62679ccf321294c6e3d88355069a0e0c7a05319869e0d3401f823520fd4c5e2f98f2f02cd45c68b88adca62b06dc86751efa3de2b72091ca93158e2b5456d8a810e4e361c0918d88a62708ec1aa531186ca497452e530f882a2a02986ca95082a2a0a6c8cacb15b22b7c6c88af7120d4ba654a8ad115ae2a0c3b68b0a9b4f29ec53f8da71b114ade1fd85eea4f71024546523788122a3a7d9c409152939d62048a909aeb080c5374973952a2b6c52c8a8306d2100c73a480397960fec93d43b3a59a1f644838cfc874f25cc2968803261e162422a8d75256e0ecc345868f074d3c2e3b1875d1599339e8fb8c9b25d10ed66738a708767200c9878d750b124adc2298455076625cc29685f908c21b0424092430dda0ed43c48fb30f6a4c3420084211e153ece360801d0b120ed47d985f90802338c91b8f0aa61b005c983c62f0ab53c2e90f91c323ce3c2c63c8911256548de67183ef086e0aec9838fec9f6710044d2807302ba064c2fb8fb3246d0ed62c4801d084e4c3405185f703120edc1d583b500e60a843d987b904314c3e4b9852d07664c3c3478ea499cf2b4c5538a85156a2b6452d866909121d6c1718ce6a61f2f2c4b9530785ee4c1a1d9c3b3261e1a3c34588030b1235d495b845512e614b41d3c60d00e61ecc1da83a70bee49c415dc2c105760a827d9c42105fa3eca987c80307664c3c6bac4550b121c649128af5076e17dc0de8d74a61f25cc30588030766162495b89732486114c22a864f261e2032937cac715aa198c937530f884e005c2ad87850de14c362138645002d4c2e135871899472b2c6518adea56f06f495b53098f660c141818b2e9c3f387c555530786060862982cad515462b3c5588adb1956326c7af53038c8a1e0449b53018c822822964c2f725910ece4b983b3259d4bfe912826b25fb1c5438c92fb89f61e42916cadd15aa295c567922d15014bd63908a7ea4cb2eac44dcc1d25d10ece4b98bcb18121bac26584c30d1e1a2c401852d0d82109c051889b24ca1834039826b07661c642f087b2a4cb109421380a3085214b4318860d0c1601cc1d987b30b16178493287ff240e156c9318ee8a4cb3f54150826725713ba656a8a57159e29b4690c7211f350ece1d983a70541226e32092f2900725cc2968d210d1e226c9128ee91d4a200a774c01d1442367c0de8016900725cc40192ce9ae74a8c55a45dd8bba1c4c2ac87909007226c690868f12e614b44018a211d4a35ca75ac3cd1dd23272401c5dd10061c4a6b9c89b1a421a2c4b9852d0bf21b0497a8a210c1a182c0398c09099a1bac6b9858b0bc21c6413492b89ae7) (ReplayFast.packedGroup 6 0x4b640b285df0f16038c09482672525132609183a709921184360920508fe11f4921923f00e24eb437693bca3f7058c32391faa77b3ffc45982f710124d649ce8fd923ce1e249838ea904da0eec1e293b105be3c2c91482cb043a08d4353939b12222eac92653ada40a4eb409188b3074e132417b86c1101a11fc0388d4a99bb337457b8c30a777005411a9238a76b2b544fe8a54a767103c54053ada40a1bc29acc16326b14e9e2de8aaca58b16f4555520582460e9c2648fff05ee1a2c34792050dd21bbc752806f00e214a49628cd2a7130ec413691fb23f24e9a962c3c51ffe22cc17b8809246a4e949c48ce30bea0ec436093b1276608740f993ad25894e2691a84ad10121e2498383c51ffe0bdc9da86330bd24e241e193b3043a48e49dcd25104ed4ed636083c510124ec491a84ad0f124c1c7ff82f70be6058c1d887cd26324ecc10e81f3258a103c7e053b38d824ec4785939127664ed442953b792ba318c59253b592d2259c6318bab1a9a4b5a9d9ca7d15062c9464d8d4ca7232a845668aaf14fe12249c853b195be4ebe5698a5b15b24a2c9d4c75b22bd481609183a7099222cc17b92050dd611e403893a9101949a62c1868f24d24eaa9d6c40f12a948e691c8014a7573bfc95692aaa7531b046a553a78c8e00526a5cfff0c623c1c2f991ab100a1fa40b18759002a3964833894304ee0b6c3908d4b07754e967ec808d27471c4c8de8790a40b048c1d384c91ffe481437a53a18b8e2a92902c68f0d160bdc23b8fd525920eec648815d0f164b841358267129a24844a1893b240a2552264c2f70a460fec7ea868b0d1e0eec64892c902ca1e2c135826724f1048e091880b09914e7e9a88114a73b022c04680891d514e6e5688ac914b22a0c9ccc76311ed4e2e1548a8ca67f3cd456f53178562299a98ac7cd1d1708ec1a6496594b6259453844c9a62a048c92b847d0dda11fc038806f07f6490c5e58e8b074e4c5c36084c924424e2c61e531799261c4c13a87190b164cfa264c7cd09920d3c9a886db0be617d4317858b2631369e4ae89571666318c5c78da716164aba98ac12324ae11f437692431d160e9c5e583fb08fe01c4037924105be1ee498a821703d2079c00c8719267a4c5c3c4862f05963aa292bd2571016048a9cbca9715a6296c4be8a84a72b0ac45348a45145a2974113876306ce10546358b0aa7273eec4295391881e344a9c5cf3527164e3e15883cd14d24e36522897d14b94e2e5248a8f152e297c548876323294cee53f8acd12fa2952649d1bd00d2324a79aca9715a6296c79a8a84a4af048c37786e90d1e3a2c1d38ea518124cec92b525595a2296456b8ab324aa2a0a92bc5290dde4a7c604868f0d1601bc2649241262a1ecc26486e90f121bbc36085830b1612b49839257262e4cf49c45257a4ae21229c4d31923fa0e1c7a053158992334c199858b26294e1e5618a53138229a29c2caf70cf54e0e3989026a7031e0c00a537f81460a824b2c73112c94df616d8fee9d1720240914cd386660cb41c480e289931ec42fa8e7f19a5048e745860b1d16048c26486eb18114dee4148dcea13342645dc533395264bce5dc80fd19691326264880ca56f1d8c65a52118fb20f3460e8a5ea2734acc89c937899f3089c67c4f8d879a13361ee8a5e89933a2c29681230d1e1a2c1d384610d8218c460492f3099a130c26584c90c1a01cc558857115b62a4c2fc9289241e2ee4999930312ba33a432d859b2462032c09a810720fd1326296860d00e63e342fc92490c1a18c432d92b709924b54908934592ba4bde6d98d52899325cc96a895d17aa48ac3e283cf06ae0da42648ff2a5ab1f643ea872119f94ade999930301460a8413489b5256e36cc3e28947162a4b5472ac5bd1ca94b56402919b0e221ec48c592d4a56f484495b858b25ee004a95bc089256d484617a8c5b0b164b827c6c52d0c1a01cc14a83c50c6217e4230865b07f23e34908934518b617dc90391b50fb225745ea922b0f8a0d5c09d53458ade1ec440292ad0f1a48540f9824325024b44065934512924de63e2934786f60f3a9a2c8eb0b3548462fc85e110ae316c04892070fb225745ea922b0f8a0d5c7f94f8da6061c642f08c5b268e1eca745c1231f1a3a2c9a2868b0fd648441d383c50d1e1a2c94f84791a0a4de45498ad515ba295c3ae82db081232d44b688291eca10ec540835705ea0d3c93a834d224227b29bcd23524b5252e4a592c6a6eb2e3c42952358b0618b42f74e8ba46a048c7c693450d161fac9088e8aa3a736cc3e2895110524dd41588a4508124682745cd6b253e11e474591d300de14a400c933ca6ef251c4a88b8f105232d49baca4914e6103c8d0523582463e349a2868b0fd64cec908c6c109861bac23b8dab246a49f46d987c512a220a487793730ec648dc90853739b661f14974c947171e32d4959c5bd151130f69598c6525d1212654b8ad915a6296c5428e3505d6089c3348c3d10914dc61a6812906a94dbe2048a8682f705ec221536b8fea4dac73a536d870648c29b5c76d246d4da6390879a9b2f365c6268a90a61f2a4c987922ca6cf2b749b2cad915a6296c9028a84a6c7171c5535361952230ec547535f8b1647f29aeca91056229aa9adc0bf007d483e9078a93079a2b6a9acc6330be538ce7198a96987b2d0c61e53578812))))) (q (q (q (ReplayFast.packedGroup 6 0x380e3188e029ec30ae41504e038246115403485890bea057473f8f611c06416e23886f69c071b042308f610c5e005c1d3807304c647bc70182f720533f541dd4e038b121f046718e029dbb2b545638edd1b113d862c483a70d821a2c23a8ce300e63d8417b8fd50c893d868b88e038c32380c5368adb15aa295c5408fbb1899380e30c91f1128e2e3c6a5cc4d0a51191632283ba999723c453d4b4b8b8e29d2322c26324e114a64788a7e80d3162473f8069237a005a091cb4b0a52048c6a586451c0617bc2f892bd27562d3442b83b1237e0a6c04983fb0d16332a701cb4b1016048c32285291a96380c2fa83af02ba13246c58d7708fd362e34587b29997338c8f446459a962d2c294812309920e9c7038645257a4eac18191048c8b11847018fff1cfe332c3228d8b060641e400a4d8b8d82250c49f89530e423d846c58b3b12be2c1a7b0c9430e421b04374893b1f362482665cccb1d5f0c0c7f64ccb9c063ffc30c89431ec23ffc4a286c10dd224ec490926d199625526a5cd4b024614a499c83fb02462d2c29486ef277d352e5a5852902460e9c69d8e071a962cf42f78d4301160234135871510121e4496086e91d5d381e3da87ea9a972d2c40483a7024634ec5a58d4b1c0e3ffc7b04e078bd63abc1de86ed060a4e726a5c3a7024634ec5a5852909921a2c374806919c6324c2f583bd077e0c14138808920512d2e82d8d4b0a52048c26483a70d822d2c703905b0a5201a46a583a702462d2c8e484c90d8247ea8e4cfd90bd648ba69dc3031a75381e99c85230c624ce42f5922f00d218649e083c304d609c4039818f1c0e472495d4e07929a24fc49d89451c0e1d8c66853c1860a0eb4042c08b010947ee3188619274617ac1de83051d9a25344a28e0723f54efe94f93398bea0ec438c522f860648ba8e4c1bb01912d2e82d8d4b0a52048c26483a708c22cf42f785f11a86472427d816304d64efc99c83bb06063b344a6808b1276381c5a5533984d6058c59e8b4d05364afc0b18fcb1cae4154730837116974ce45a58aeea77f048c82d85291a8609ac38a868f277e0a8415e80a2a77f048c294868b169a1eca66ecacb15b2337456f505b9a96416c37853bd8b96290a82dc1230d1614a481e905aa75717bc2f8852302ba01ca996c40f14fd48fe6d98cd0a0b7352c294812309920e9c36092bd0c32380c7ff894d127e24ec4a18e070c6225143b68cd09c0f00fc020835706be0d4c4aa4d4b82460e9c6a58d6b1ee6381c1818273002a40ae0b183c29c0f352c82d902b024613243608e07247e472629481230bde350c29183ef2391381e6a5905b2056048c26484610d82381c91fc619247e0fec7ff523f929a24fc4a28921005a0dd46684e07967a253449f89211252254c1ba8e0713b1416e6b583a7265a1dec2618d33095140ae29481230d1640f42948d4b02463dcc3458ce320561324360905b0c3248fa814c6192576398483a833520ce40a472c523f8f660c144a6894515ca47ee0168cd0a0b714a4375929f0bdd40ae1d3877b1a6640aa6a0cc4d0eba350276fc5550ab21afa6a5d05b0a52048c264846108fe0fec91f80711ffe39fc2f7821b0c32352c76f862f23370c0c8cd51e18b9628f28cdd239046e005276fc94d1252250c76f89449a9719148cd87af1a95466e8cd92390d623bfa8cdc94d127e010401f808b233624a28e7c26703e5416e37581230a521a2c94f8fff1cfe17bc6a5905aa38f16fc00f505b8f66361618193ac9a971ecc181905a8a53352c4058d850b1614a46a591bf273a11fc03884c9043601bc91f83fb2486048c1d3935907fe473a6c2c8091a9514a66a5858b0b06048c377929f0a523f6495c45299a96202c6a5868f1d4a14a4038806f0b0646fc37784ad253e048c26483a70d8236144048789238d473e3d883bd1a8a17a48f09238a38f1ec49ac930724720ffc6a24b578e422d5c6a64d858b16160c3d8856f127e01044a0803f2262007c4a1835509123f041718d84a37f1ba4376847ca337250c8df8f629aeb35d452c4d4b9a96471c3784d4ba38e11fc038923f07f6490c2c587b10f5a048c26483a70d82086c6a587eb078a47ec9ac91cf1ad63f647b98e59129a24fc02089292336080c0188fc0a39f4d642c593ad275618bc8e751fb88fe01c4264821b247e0fec2c58123074e4cb48fd893f1252279449089430eb246426a5cd4b1019381e3988e0712914eb6045808d01124aaa6a5d1c708fe01c41fd8123074e1b043d88d4a9d573aac42253898eba2b7a934c40f14f9471e2c58583238e1bac95c91c724d21bac94f868f02460e9c7ec91fb1019473e9c487b10be6156c1d891cea7131ec4358855903e60ec42f951fb8f6247ec9c48d45221a48e2934c58b0dd6160c95c87ad02461fac37584790a524a7c347858b0f620e9c7ec938926b249a431785f3076207cc35986b1260d4e263d89389078607cc2f486b110094ae64a085bb003d4a4e1ee8d4ca38f1bd43d6812308ee44642c1858b257211dc26584c902460e9c3609293238e048a949c5830f6218c432f880503824a4c7ec85f302ba01cc13383bb078a476c7748db30f8a25244a88bab10523534630cc6114a94a4e3d893270bda48be13983c2a40b29ec207922e8993048c17b83a7099214b45e58c091faa1a2c34784c30dde0eec6488333065a) (q (ReplayFast.packedGroup 6 0x20343dd9367141a43ba978d30515aa2b3c40681210f761a6c3c486c10dea295c975899d14da1eec30587eb07e20fbc16f836d00e608545a2856b03ce2a0429984ed25e24c9e211842100294c1640681210f761a6c9758f0b0f121b0437a899d260a083c0f389a50fd60fc46d982df00e61f142b589470a662e3c276904725e14c568d08a54a60b1eec34d92eb042a0a6c981c60b0fd52d161138cdb05c62d147b752f186060f0c16581630029401e1829006a5d722cc10989a4a5cb107407d52e18b1213f422f87130aae4e8a967cfd904e607cc27d8715058e1e4293cc3810fe531e617b816518f22cf293bc49708bd49be2c485f10bde05742788072a4af320c56b52558bf2136c2f7524382ca2cf479c9138801b1ebc79c800c9e773cec1e14f03911a3c0a8f6cbab1a9900363d7800d0779475e89c85ee9caf004c72b51b58f620f0a7e6c2fd1f9935269128d48a273182497550aba15608527e5c4f70119381e27b80169b4f4b649704c798bee14947ea8bb799220f0416082768c8b0d6c1718227176d13263df87b30d361624108894c87672b4452c8adb1506475c53743a785360ffa0b3c5830bee059413382630086128423d4121824214b4091921f0242182c1d381230c8a0ecc8d58805264e1e1435787e9024217e40b38c7921b21b0423084c924dd31e623d8bca82cf0e9c0918645076646ac40293270f0a1abc3f481210bf21b043758c7921b2059a63cc6eb181211ee2c4801702c617da1d9d2cf0241059e26492e4824704843058e07101211ec090852d0246381c23f8589003a006c1fd86450bf20e9c23086c10bee183436d81670122023c9d1823f0f9a36441a98c3d1e16369c1d9447b824214b4091847f0b12490c1fd847b0c8a17e41d384610d8217dc306816300e64c2c3c4855b002e098c3c491c323ce364463c8f0b2452244449886a7043a0b2c166879a9c0f048c378429987ba29b2091c1210c160a64404812284f7381c11f4123824214b4322868f0246495c2c484550532007400d85f90d8217dc0c486db02ce01cc048808f274608fc13d80a305420f141fc8b75272e30f496a8f0b12ba255c6318b8f196a4aba14cc1210c160a62774c4091c65308e5488a97151e308c53942998246495c239845308aa162400d8645024217e41d385f7027e06240b38091011e0a6486c889b163e095c8ed92e525660f345dc89571b1622ac17083a291371e34402468b949a2ab45578a77044e482a264d13923b50a66091925708aa162432285f7003604840c48167012211cc22985f927460a6493b930523b63c2c97992b28533062436d85b682470a64404812289871ec42f18f388247048c305812082470a6432281210a5a0e9c36086f50986132c239930109921a2c9818fcb0c1a01cc98585e502463ce418293148d1717e477442998d1e1a2c32281210a5a0e9c93c86ef1d4a4a7c00d858908a6338c2fb818902c601cc98586590c16062403986c10b6246d414c46599faa0bdc66942998f120074120801b0bf2039c32c855b002e098c16582cd05320eec170925519ce226c4b0882921120f749d8843b1e164bc46954659809a17e42ae8659026a47b4673889b12be255c49a8b8f07ba4ec478587f30f324bc620792f4a4f304843058645024214b41d392f100e605740c98981077a1ec418183050bee49e427e84fb04e22cbc98ac08926294bc61d381210dea11cc93984c90c8a17e436092f11dd33ba48ed5315a4c6395a774cee9268a226a960cc1d14d540a696482f7052640a2939d30b04d6179427d81231e724f041df5271808600fc2db52458bee048c79c830524f1487e37486ed090147365698a5b15b22a1454b9253168a33e27b0ca8714962a7c67c8a749c0f0afc7b04cdd85ea4b82322c64f024109e6793895c82470c0c13383c28243048c00d858908aa191409082790bdd048670385f51cfe3fb41d7812084f3191440491cd024611540348645074e49b422a858908c209e492286ed0c321b0490f8cdd1cda1f1c6709270a48b023c92285f49b27479c9394279a4da11542c4801d003611cc31686c10dd24a6430c8e6d12d2318c3c485f51b2601b413c82df05960874120936118b60ac48fb526d8c5e18cc00b51cd8246115403483a70c8a162422a8e7f0c5e005c404862d0bea057430c84610d8249b496087af0f7249c48e68e6d262a352a960c61919c61ecc17b92711a9647368e68adea4e3470c4b4896716662eac8f79271159147be8f78d8914d549c6562929314cd487e90f9229240a0aa49cd526d803a1b0434584730dd211d46718789253209040398d4b1e16098c4b4896b0596318c49a82cd25ae1e6c3908acd14aa29fc1139390a3f70af415c86bea3df36247028a54a39345c454c85c9146945c62dd85bf1465425654e85c914711916091864508aa16242f74ea391323a8a83cc0912285416e09090949dbb39d491b8c3b1686253c7a493568c8b048c22a85890036191482d85f51cfe01a409087eb0d161ef431884610c321b04316923d1dba4d743ae923ea0b718c44064cdd952e2b7c1e68cdc9c074dac3f846459c06048c22a86450b1217d40ae907920b544564a38b8f2191441615f82c30d7d191609184550b1217d40ae8e031cfe0e9c03983ef0fd61ebc3224edd95aa2b1c38f8edca0f31a2c23a91150fd5) (ReplayFast.packedGroup 6 0x29eaa20c1b1037204eaa1fc7311f0950f62f8865f0db6073c782543b8faa1f641e69084a87306cc2d951a3a34616caa1bc013002a1cc449451bb89ea46ea906c569012247e49068c4aa86b2eac48d87d71b2a33f2a19c06f0a62312aa18c5bf1565509ea138acea85f10a49e98088a83f2a3c53e83cd283d50b629285f6a8574894a14c71500ce1a6aa13ccf91501399e1e68bab115a3e141ce871d1ccd50962158e56a84703dc593536ba6d617baa10ccfd14fe507e175839ea1231904848541d884e2cd4045541b84d61c52034c4fd00d1506658a8340936f16244db5417820a00fa153cb43126a1d9c51282a70f3550560cd81c8850b0a14378541386fa1f12a08c65109a1503e1359006a81b31944ad540b82ca0232a04d0f918b9501e65a885314e5501627684f10961500e1af8c24a80309cc0f952b7a56e2a52976cd3525d94ffe5188bb914814ff674d89e0a35b0aa45594df79bee46b440853fb842e07a49eb53f9843a1b128e7c303239d4fde00282f103ae0e741d1840702a14fd62458450a7e70c0c1e053f185820ef29f7c2e51099312e2f78c4b0be54fb612b87088b272f845f2859311914fae00c80e2a7d30c143d953e7878e0dc421d4c7b8e562bdc63d53e594d60f4c54853e3811a14028b1c01d22c54f8627e89b0a7bf49c408285b2a7bb069431453db97724eaa9ecc5c71539490e27a8fd8834f0c1492181a700254f5e5d384f50e312e9e17b8ba700e54f562f0930a966b0c0c59a53d3860a490a9e8c95d05160e3e208838ea78b1dd424686a4a6f708741a653778846108472b5373874242a41cf527789fa49da9b6c2f71faa4aba9abc0990136110272cc0131cb14c3e29c86a4a38b4abc16791c4a6071ef46d587eaa55f0ef41dd815d216949ce0cf8440a3db08943bb8a24a3a7147433d50e596fa43162e58a40a16b09ac039501f8c1214ca04fc951105225245d583e1013e1f62781c03b00721aa276ec7771ad310443f942d585aa35a275dc5cb1471018e1f280629c070a4c80f438f80ca0e3a6f2c46d0e7619ea6ebc5411f21345e6eb8f90998306b40c181d0984729446378a7a8733259c1cc91ec9693043c24b8042934b32d416d90c512d5184603890b4889b0dec1be8a2a850b0a1456e8ad3101a1eec091844d0e8249cc34d8a9703ea183c53890f91692307a226c28515ba1b04226861127a24732308c28515ba20343dd927317661d2c34492c901c24ef2226c28514b60b6c56e837b0dea12cc5698ad90cd21d6c4f789b3144e20343608a7121f2253c4a88935168620a4794879b19062c9428b85390e3a1c949398cc1152e0f1487b82e51d761134762840721ca1592307c60f13490a1640687bb0246184414287410d36308c567876314ae2a4c3a08cc1196a1024307896d26f629b2611c123101a0a143a087bb0d3618443608c22934b084c4d28e7098471d043dd8cc1078a0a6c307899d042a474c38a82ff0eb234c49b9460f85361d041088dab09ea09d2142c2850c222a4c6118f0b081232d44b5896d126a20a46f28a6d101a048c3608a5705b61e6c3d0871d0aba33041e28dab087610fc307853306ae0de40e084f11a2e28fc1088329026e040c4a6428598463b74142896917aa168e36085a2850b308c76e82f5101a1eec142874b0d1234c49b68fd0850b18449828e751c061bd476e8c231e1620340918cc11b56183c2b5853309b648dc36082850b474d5c9bc42858cd206ac2e78949129e246c5a187010e124d5c6218c3b050a0abc0ee85452792168c464839b14063c0c12f523f996a297a76ec6110d821bd42598f0b26ba3d2491f894f128e24d45a18b8f1dae4c1465a81ab1dba48dc15989cb149219a435282db1e5215143cd851710823b8a611c6110d82308c9874cc18f764c0a611ccc10c22203436092af17661a241fa8f0b184625a45ea87c524560d5c9e252af9e161eec30587eb078a4ddc9578c23081225b441492c7198746845234cc18c223c2c36093111982308e65a8c228c232034939874117661d2c344815d0c220fc466182f7198e2f0c79580e12476354421b935724613546048863319dd330e406927317660fc4308815d0e823c2c38e86c119862b3c56a86691aa20bf41e083bd04ae10043818991245b247c4b54d51a5e248b2661cf0b1aa20bf41de8db30802330a6a8cae523e2251c5c78f0b19a24c1430c84011aa217c2957d2af18ca308a713ce2724114f469ab90eea79f2b64945875b22bd4f36303860510690e5e5d5891b072e35328afc3cd22bd4bee97d8714a78f1efc9e353cb820600fa9e4ca0b13a618a29e3c6890e863f429e2c0e106554f0e3b18a7ca78319ac35253bf997a15144998c6318852ef65478a4915222ef453953b386ca2d2a97ec9b51e8e08d497e4b4197ca2eac8178b710e3a2d029d5c5c7150d4e5e2c18a090b6602949c8c5ef0bee183436d536b814a16c29b3c5f924694d868988cb712753d1e0f689b49b830f4c172839c87af19b47a343d586ea0dfc516439787aa0f5c1cb8e0d1b814d5e2c18c5a82471a1c09153459a8617cc3d8870f07814ce63fa87f10ec649a2982cf0b0fe54bc69d98adca57717ac22f808aa4b34aec59e4fcb9f964962939c121101a1eec978869b25c249cc4d28e7107e201cc27a8fff274949ce14d92ff24e639c2978d2f115ba))) (q (q (ReplayFast.packedGroup 6 0x9d427d933124a232dc04553318f2250a298ac1230f720e1417a8c5b278e162c2c4869b25fa0844988c03f16e9474e3dc838523a548864f689c89bcb11ac5534711818a1c444048ac915be29646f291c315ae3ecc4104de595be1d8c56480c514b24adc9cd896b126a347c38e92748e2337948e1927f24ee48845658711216d49fe40480c4a3972a9c23591caa443379436082a9244137960628de5101249fa946c5bb153949fe5658763151a03143608a51079a457c4be871d24ea29ea925c7310552492c5534c4b80de01c427a860928b2312a6f2c0c51012379286ed0dd0fa9379606286f309661b046f29277a7162a5a6f2cb1b19470aa499f4b1b8cc247c42b7858b0b124e740e992750e3a0aa452d89b313de457c7c2876512ba257c599884f126a328c6f282f311da119458d8564a4eb0bd497e8b75170206e49128434a497492c48a522383ea032c93a520f8c1a039a906c1e7008147ce2b88a4ca3e31ee467051e997c22eac50251d39c8e40d28e8c95d0fad464e23591f29ff3006c0894b1994962a845438a750ae23fe466d4afb95421db45534711a3a22b2a264c09100de18242768c4a850b4e445f140c5818a0a1458c86c1241d0a1614288070de2048c06282850d822b6c38887ad0f6216242c5894d15f61d643c087831cae295c549928922be10b438e869b0992079c1a6919306a91c463788123018a0a1457d87810f06395c8e990110be217bc0b0815709ea1c2c388894d00e6083c70487bf07f24dfa8e9c285018a1bc456d8afb0f021e0c72b875915260f345678a1f13ce26ac36085f90fb225744af89571132318c49a902123a62ac42b8928914ae316c8af8eb314da1cdc1b682e51c2a0c54426883901a619ac40b51d3818a2b6c5f1811125112bee0628adb050a1bd49448afb229946ee48c892e9f2703d40698f92a31b17848dd89e0a3170bac1e68f85080646328a6d197284a201270bce171561424616987671fdd41a65478a910eb63d1e6278a489b532b3453f8cf914a930be2018c2e9a430d9453f4cfd8eb62ab25dec09124fd03160628b19900e0a12448c43b087a0a940cc889090ab00fc2d945a38a32474a062c6c1018a1bd425985a3135e27ac5118ad1152a296456b875b0cd20dec16d87c5129e254449a8b4310523ca43cd8c83223a145c39285390aca23844718841106e101c0bc45a38de2031414286c10b461eb43d787bf163221543ac86851e9225244a78bab115a24d49468f850bf217bc2f88553027e41a482f8d2106aa1b6c0c1865f0aba1c845a0cf2914a9168e37886f5018a33f45a08bbd0d8236a42c18f470b16160c2c487b10d0a168c4a48bab25aa17e4848906926324d7c867c383022942462c587b10aa648542f9821120b536a65de86c118b6301c7a34b418de203145a04d219f0a33cc6d492f499fb1bc406282850d822d045de8d210b063d1c402840116822ef42d1894912a22eac414922319fa4c527a3d37912922eac9118e5599fa4cea690c2850de2031437a8b41177a1b044028401180e34849bc8949175622b496a85f90bde17c426d813f283e508433487212869348637880c518b62d02603d2ed0f652ef63608bbd151e2924548875b0b460b6c8aa4b4182461b0458c83cd1b663d244a48bab1682301a42ac80508020f347a4894917562154603cd4d14d52c665478a491522348452f485585ca2eac456928d229a301a411c10d19051a362ab855308be0232342c091011e1e32086c483260103163788123050a1b0437a8afb018a1eb43d786850d1a1efc4118783021a2152480c865039121563c1926328b2028c6d98f4907f20a844a387111e8e2c542f788550bee28840d983551ca9031637880c5050a1bd457d87831202048ca2b924892030a1406287830de21bd457d81230d82515c93189010b12162c044906d0d36084458c506d9a121c2c3069276963316242c580890f621e0c3ac86c10d3607d4033820f03ce1c6489c84f50bda01cc0e587ff1b663d241fc8949129e06545f28935019603949b8865f19e6157418b8f29148924063d994590e8a38241498213163e462c8f88ae5129216f4a2a40c5850a1bc437a8afb12020314402944712e52406091808f28521a2468487450c1a055ca2c90110be61ec42c5870f232e47a404440c5850a1bc437a8afb02461b0440284012856512c5f5871d0d121834808906d018a1ec42c593c720b60d5c2f987c50e1e25240f98bab1f0a2402062d0110f6617c417080c51b060bd458c506d9e9238664a48951175620a47c28a4914be0f748d04afb8f0213eca269139241921562fb931f2661208e14286f10d0a35b43df87af0f5a1b0440287130e2a489441184f509fa095c42a8a9520ce511c17290cf28b206e483693111c323b1457d808890ab0a14402840110aa465c84890cf19e617c42fc8eb52565215686390551b82215487c4d6d8f0235b2a2cd139055617ba93bc1570be5436e2ab90da918702fc46185f70a4a17c2086d2770b6641fc0d9810d022200fc2fb82430e2207caa2bc58324ee16cc3d9907f0366043401f85f703d61c2c34d545595122d04531545385262c7a5decbbd151e1d6c548545189364c02a27c211011136563348d94a89b13ec4d8544b9a1250aaa24c4fb13c1511e8cb842b20cd51169638334a887267c5098a8d108e) (ReplayFast.packedGroup 6 0x2a544b287b7018a29bc17283c71c5240945208c1b112a2e3c40492b715bd38a654a8a6f078e0b942b88ad113d62a0c404840306b23e4c56f92b7000625a44b68899109e20a46758fb7101d33164b287b7018a4e345e98809198a2a3c54b8a730ec6103c3f9896918ce318c5248ca78d9e089c1b08ca718dd33160628965271a2024998933f081238a453e8a5305d640c445e88bb1cce2e3c6624e298f6e26f41e694291c52162c2c4876308120f3465a90b712da1c744148695087608447a7542988120bac523876305b63f8c65a4e2988121d8c1e68e28a663515c6d48e35252a4cc26d4d45728523c2c65a90b712d24bd41758da8a8532a1456c935305d64f229c6c9650f6e0314404938d204a50a4a2d94638b7e28c2a2dc809018a25943db938d204a50a4a2d945d8b7e28b2a2dc7b7204a0ac4424538d901233cc9c6898f14062a3c4e59201152e297c539840f28b54e369c6945ca8c31a54a2fc1f51901517653482b115a54e361e68f35271938a665a92f312ce17e44568e289e6b0ac479a545b86b20a2c633884f02fe3c3aa2aca711d1e5154535545795a62b3478594558e4242daa23ca2d147a465451554299512265c50589d314c62ad49b58a349d231a4c34a929f1d214dae204936aa83f22945da824ca7bb222449c53c98cd23d2a6d4cc67109e19a46d4538784222d8a9b9d29f266f46f40338718a63b0e2460b4e47870a305a625cbbd100925964b28c4b1012160c2d8848315922b4454a8ca395be395498e895a98972594559857115a22b243308a95018a202456f92b712ce36f40808a6f27921f3a4b2cca31012160c9c38965133e2b0c50983cd1596387493d92f3216e32d42fc86070c0a1c745ff87210e72259c80891dd189620f44569337286e17c444982a3027e4dca4b2cca3272e328c2c185b30b6216742e7849712ca1cc47c28957171e22ac4048ad3246e4f74723810f147624ec50b89df13464dac53481011b054f765699237142e277c99c941f1daa2f349ee4965818a2024a2394290f9e1ee44b2544785523cd2713c3890f9d328e6518aab0ae22b0c54683cd1426267c06285cf10122b2c70e927b0fe642dc979896912ce1cdc39c85f90c0e22b440e883d10be224ca128a7b28521f3c3d68e270201509663382eb1a3a213c1ce8e5d03ca08b41a14ca399464e1e547880924ed45168a28aac99470314a128ca30e623e144ae8899288e0e1c3e787b9270d511e3988f8512c220a4a15ca7d2062294aa12cca31346277c50b8aad14761cc41e687d712ba319c61a8a7d10122b4c91b936b14d204041c28af323e14dae1e682e526d530d617583631869328e062866119462024a1487cf284a0aa471a5429870a2592a12c10105ca5082651c80919455086427895d287d4f3e7a58b08a7930e149cd537f909e0a2a9b8cc67211d4dae1b780d71cd739ac145533586b22e7a973c571253736646de8966a4ff0a6c0394af385ea162c2c48f01241a2bca05cc0b9030a038a901c6d314a147ce5558a63149a464455751d394ce1c7c53550b3a166299a1cbc38520690316062880b072d472e53382b115953b6656c871f1a3e3b645b34f5785b62fa21cbd27f072e3d5c534839715a60e5c8a4c2b1151d3d5e1cb8a8f15a62b447ab8acd1e161c84360915f14a53d5e1cb80c51eae1bbc6e69397204f16ec5564f57872e3d5c53e8a8f15a22b0c398902714a545162dd8a9e9eaf0e5c56880c5262a2b0c3988ad3151e1b0452991f1246e0f3485b82db1f0a1d644af8961231a24d441488ed087e15747ab4397818a20241cb4e49a3e6292c5268e4914a93f968ca8aae92eb25d47874d73a0fe004c0c54397872e03147f286ef272d0e5e1cb80c51ae63f92724c6691c9135ce3778d7325ce41a4377908185624a62834c5bb150d39267248be69fcb49fc7f2504185520e643638aa69fcb0e5c4b24f478b064daa742ca9d0b762aaa4b2d2a924ee3a144b28aca9db7472c5654e8585524c5a72ac76315bd38763b18aca987b024499a4b81a102299a5b9c5310ead2c6655a88498b7e290a1cccf0b0eb62b621cbd27f0d82480c1cb8adf073230f2388c5c914810e5e1cb858324061b041cc91cd1e1616c424187110e42320c5a18c6312d624cc65a90688e2339545484399818a0e5c38886ef070a0bd472391d32082084c7ef810f1c8e0bd41c285830f7249ac8a29149065d0e5e06287110dde4a8490180c50e221bbc36085cf072e21241cc8a99154219a458c43999e160e645488a491fca1c8463189331e8d0e66785839916e62abc3458c6526e12dce76d8e5487331c8472a4397872e2a5c9e78a5a872f0bd47858e851326273c5038a8715322a842b886690e420e643f98b7308020e5c5c089111c393a16785929b0b762a244cb89d3149a2abc334937112d2259c4b5839918c6246c49a85770aea310c7598d951d0a205c24388db09c94dc63f887f31daa4efc20c93c89db719a47af891116862eac48d896b1a9a3b6c381529b8e424a6a99dcb751776087420092c31649480e06287110dde048c3dc9397240632dc5598aa51a12170c8d88a40a407031438886ef02461ee465b8d09236247ac06286ef0f72048c65b8d090ec61c7490190b7150d480e37791b124064cc63b190b6a5c30be482051b1871203840e791b0996f1a6c97082130422)) (q (ReplayFast.packedGroup 6 0x4e8c40b846109b64fd2929c5711b32259c5d58db915064bd47c2524b818218c499f8385182e4a628d6d31518b640945794b1b963646b44058ad0a35b2b0c060863115a61864398909a96373064080880b018218c458d8ab51d5b46b45554b1b818218c430c85cf0ae22c6c3d3866123ce2b245658a13133e0f3484c909b0812366430286070e3a25a44b38bab115a39941ce883504ae2164445871924a6179c8f88a7a963715c406086310c5e18cc30c8ead163636644b4896b109e24d42dd82f305e2492c4d789eb1592395465186c3091a122c4098a5911c60b6c68f941d8f421ccc2b2524b9b32259c5d582f5070a3aa41e69099213649342fc871d283a01a416282c916ea4c849104b1b818218c456f8acb079a492c36184b316364ec2756cead1b724ca69948a829d5b2b7c5658a85079a1cc41758f4b0fad306606086310c5e18cc30c898713f629a47308a7105461024a1487a70cd219b44058a6f1c8a0f3484c909b18321ce4302860712ce20d4456888b1d5950a6060863114e2298c30c94290ae236e452e85bb14c24134a2e5429818218c45388a6914ce0aa44058a6e9b730bac6dc54259dc21ecaa0ec2f51cf249443d9538b843a285279ac6c31a3e243c63743d18f560f443188add05622a4a3d5c3d10c3218c43d587a71e6a2a3c330866b0cda202c54a8a971406263c4e587630fe225a44b3889917560f745838065183a3e5c9c0c51d11613a163308e849e6b202c3d386310c5e18cc30c8f351346285c82a8ad315a20a8c91b909921361fd4302860712ce2eac4568e651b82420641e889303c93cd63188f3521014b9e2dd8aa09e6b198431882b1156a2b7c5658849209a3cd27f9c6551fe548060bf8f6e8f570f4431886190f562ab454792e715a51eae1e886310c321eac5449201152e202c8348a9506124e2c3b187b70dde1fc44b4884f19e64094a3147ab90160f44318861905ca1eac5058ab5132e274c559909908120f1c30286071b3225a44b38899109e2eac45685770aea1644732839d063220e40eb8816a537306c52147ab8ae20b943d583d3109a23244ab889512ce16ec7c2871d27024a6c3988c1b1596290c3db904d0dde518454253819b322a9a847c5910629412e0098017002a2502805d00b0cf51eae55992e715bd0f46060830907a2201c93e459792ce32d21e8c0c1159e165c3348ad50cc22b1c336866b15262b6c5588571018a48c484787ab02de036430380651a12257467488990b36412c1e8508f85ca3ae44ae88991bbe295a72ec47700e51eae56d83c705ca279c50f89ab0f562b743b190b7196a1cdc4b4889911611eae56a8ac715b60f1c17289e71356173c9c08605183a25744ab889918ce22ac3d5888f1cba4d04847813f150244bca0e84fb1ada17cc3068d08a83b45343c18e568f5721c43d588169cbb21744478e5d26814e0656a8adb078e0b944f38a1f1356173c458881d106a225444c885f1116204458a88ab12ba4d0405387d7177204fc72e871d0bf2423c6b69011150225348a6912f270122c641a8839102221c43d5c0d3062a0c641b682088b2f03045498adb078e0b945588571143e26ac2e7884d0f56255c44a88b10fae2ee4032851d0b2e0c5418c836d051e207441c885f10e24fdc3988208a777101c942533d8e6a08145b35253882a50927e4ceb91f9126963ae89a490431c7c41043a98e820ea27e2c37b1f892ce61718b3895e7160c5794cbb8b0a32ea6c2c3051b09451e0de914680c30c0c03050838d9e494a737c5731cdd3ebe1748fae9c7b0c048414b01867a03dc07a8b009087151c421483f9c7a20fa78fc09d1e3d069e0b281a6a4d74d6499e417f807205fa4bac35912e93ad61728eb49f8b1b647e24af38f5a2bca848c6c321210a9e36182a6968b0db45a24da785ea369a5dbc2f7176d461690a926a99a71ee46694ea9802e3aa2888c2732221451e0479184832306448a350a58e1e4292030c27300c13cae17b8f2a80070c2400142298cda08a29c6c017286d41b6319906ca3db1b248f6502980e240a2943c1bd250d4d7e2c4935ea6e70bfc9dd5239860648e288ec66922394dc600e90d2a1b3190486c503385ca40ca847c2e3211d3ebe2bb8faea5db1ec4976534b8f7e360a998c78328390e6634e8398a6470b949914a2194424042897c63d225d341e11d8d069dd30e547744dd78a1a375a83bc63720ed42f604990bc9f2314347c84fab875e4d2a766c2f71d993d060d68faa8b5716ac7a0465388aa194a2c0c29f0b01473604c809b088537fe3a08dfe84531d9c11486a6931b1d9c4c686a69fa71d9457e4dff8f761a523b7c76f045a482a66cc7410d264dcc34a40c190160302603c409196a37fc9424bd38b122d8a5a4cad3239a1b3c52d49658a4e1d4a1a2c5b3169216c2183d463151103064b287b717a6160c0608c07272d03065e989650f6e03143e785830b6603041a287b281832f4c2c185b301d625943db80c5101216c466c93970f66030418381eb0d321a542608745227250f266cccf3267e4aa47e98a5f14e62a443908cd89fa73c2c65a9455216e25a49b892f49f271b343678a4a9e9f3d3c5414e298a4e1a4a662c2111fa52ce606b835d16712f4e4b287b7018a331454a8ad11c52202456f8e55196a25a46338f4f17a62a0a7a7ccf914b138a66628ad11566) (ReplayFast.packedGroup 6 0x2ccc42782e31701506e4ab8b8f26a13b6e5698edb0d862b2a9a8cf0b10a546360b194a726b1069e0738091011e1e4440581911ab64d4490d918d0c12183489c903d04d64e7480381a71faa03a290dc19102c62cf490d85f1250e2c6c3d8911107814d464058d5b0322039c950939f2652024404787911d7a17e48c69139207a09ac9ce9007034e03741e280cb26a13af60d8809124363af432f53518fb22574599906f17014ca6542932914f941be17183591f45356e0c8816327a648bc0444191811e024483740e79016039c0b18091032247ac7858d5b080206c43f9896912ce318c5d592d726a2529c90d53518bf218243069139183a1f6465480e323ee0f1417b82130665356e405939f02c64f4c08b81bf03964d443d8858907863ce4044913900e607a49ac85271ab54d4632d85f083230244047879109d6528c0e58d09283601ca073c091039a528c0269351288206e41c481350322039c59e860919514d460e6816327a606fca5287b11e7244e49a894a78cbe14846a854a5809a17c42fb87b3207a183494f82f701ce379c3e6813ca9470244047879109d60b7432f860d22723424a0d539f82c6023c17e84231b720f0c79c93d3077a041c89c926f273e022458d81ed1aa2285403783fea8cb470ca3254a18e622b2a8f2ca6914e24794537549f80de01b43ab4c9b9936310aa4ec9a713c6286c5934c71933e276c5098b268a6314c43aa435d86ba31c2a36c10b070e51b46f04f4f9e9e2a529f8d3f107814b0e2d985b1020a125c81e8b2e91ef23dc54e4afb95a22964552926115ae2a0c3698c6f081e4b0a47bca9f15f6292c47b8a74968b2b4452c8aa50da62d12a4dc5c915495266088907ea11f0b8c1ee840f06b22e7c5d58be51192423c3ec5497881e0cf2a4acb7517d62eeaa49cf9314a61b9454f4b4595ae29bc5688a59168a2a0a849c5f7212617c2a48cad714de464452c548f881e522a83dcc63126a41ec76cd48715990e5e5698acb14b62b641cc86c323223b6453881f5072d52365668a6b1e462952a45d2c3188552265618ac51a22310aa43ca53290b1c7c68f5483959a23dc52a548186b20d84522547f94b62b641cc9190a8fb297453f9191148d51ee3f58533222d30961ac8c24a8f329ec38f8a7e8ff31fe493487f91a7a4cb27e6c5830b6216cc461854f0bed3b36182830312863b347e68921128a24ec3678b44a8ef10842118ea884370a6c10d547584e64bf47ec8715266213ec1648790a8e70a7410d5471991e4ce2a37c29f07fd2d4e14f8b52a8db2fac1a8546b807e01041a85467926a313a649cc9328d217d2635cc6b0fe513aea3384eaa8d3057468444eb8e8613d427592152745519e3a19242a4272b7c9309212a8cb2b0c5288ac9158a4ea636793a8a8c30bbc40b5437a86e2b4a902cac31596294436792048ff33c2c3fc521395a22b2456f8a5911ee2a0a323cda5002a484c323545ba7362b7a5a9c75716e62d4a988c7b91d1a40740209310a8af1d6ca174fc180de3f029b0c7b90d2a1a6429786591f8301b43aa4c798b1616244a18fc112a624849b0875b0e4250ba191c2f70422500208cc2f718f2059408c8bb706460322a2acfd500e605745db543d870a0bdc3dc8ce31d1a3f7c2c4803ea86f2b7c56c8a8514b64a2c1cc942f8d9e420c4878c4e8bbb1ee41c48fd689d71d0c27a91bd2746324c2ee84eb0bee05949d24fd785ee3f547eb832f04260384039542985ee084413992cf0e8a1d0c5d352eb8e824bac9fac69b02421a52629ccff002e41fc19a8fcd18a54f0679c8276a6ff102c1698440a6630bf41a65315950641345525275954e4134542525389164f02925c82d106a01240ff8254a40305741e151ad85c60d649008c189e473c8c63f4b0185c6103c1ac8b00a1030b4c3cd4f618852191a6d2cf61060a05946d2464782c648bc0478647285e41be27e847a9ec31e0c138933109fa1c6a723c4270f0641ca6dcc2fd20de0d526d4c7f50fe2100465bc75916693066171840f06b24dfa58dc4fd04e60222430c0c10c6221845448a8f14be2a5c58d85bb150e391c30c87630fe225a46338a7318321e9c524822706c23dba60ccc6314921b3c6374b1b818218c44058a8f24ee2a52430c0c10c6218640808c191636202c4308ad315a2102484d87f50e3a25b4414945714a649d48188a7c90c30304318862f0c32492c65b86691b32259c5d58861070a305c92985bb235a2aba430ccb70182186492586311b32259c4568bab0f4e18bc3198ee910c2282c4cb8ab322ae2ee47c283cd00ca3994151860521020e72430c6190c6236644b48c670cd21e9431785bb1b5236e47a78ee90c3236644b3896911de319c4304db98dde3d82430c8ad17561e9c73287a50c32173c5dc8f85079a019473385f90c0a1c741ce839f0f2201a49d18695027e0a8c2f384f5042608440f280730116224c44580df014e0bec064886101d605442d380750d4620d41a1898a9b5336a456b4cb7a4960304318862f0c3236644b38bab1b720e1460b92530b762acc1e68f851a9a1c7465b8aaea4a72a941e68f851a9a1c745508cb7996e4a7c9d14db98182186492586311b3225a4633862f1b7229dc67c8a4c9b73494c2b88d990b76259c5d58db91192262c4ff89c7150629d417982f117723e140328eb90dde181438e88390d26)))) (q (q (q (ReplayFast.packedGroup 6 0x339e18183ba99bb3f541d585810a4e17ca669c2f719220eec0ae81651c06334a649d203158531663fa80fd0fad30665998c63232647d232cc29d0cb12f4e0b18b3d26b2354458d871497031c445524b79a27249ba5b7c943236a17c2502c01d1bcd250e59e826d04c649bc0454861a0ce455c83a83351e6e404c73040858f860214091c7ab10c10216091864f01091a2e1358d090e31048e042861902461a2c40592a1253224f447b85bf11ea0e2437987ce927b4ca499c88f712d2259c2b88b3317562e04171884f1d0a2c24561468b8246021430c82fd0d164a6440591c311ee4a847368b4512d2259c1c28b3318c62eaca4992e7140a47d2345c80b127905fe2dd8a4a8247202c04286330c3205fc091894323d63c2c736896918c6524c8b8868a968b39b44b4896718c62eac5b7494389d6250c17b942926da1ecc9288436824705fc091838525c250f2091c085101624f430c9493253239b44b48c6325ae259c5d58f0b02fe18cc31791f7288e2c1c38e81230f9a338c2c485ab0d264d7c23c932700e2085434b929f1ffe471a091c2fd0f9e048c67185890b163c0434d81e728d505fe40580850c6618645a2804d16f24a640bf87f917a60e247f94bd392ce2eac4b48c6323ee2c1c94992f51f7629525bcc6330c5e0e1c32a813b20fe338c2108e7924a12d160428633101613ac2ee893d1287250c3d9903d19260c1427e801e928716242c585e90bce007c5b08e9b245d24f604286330c5e0bf46718e8d203a17a449e4941834e1a4c2938072927f100497f94490e3a1d6493c8b44927744e4a078d3b09861a3247bcead155923d651d82a9147122e68088b3d274a51a42f94061967a17bc8ee8d430d1a00540308d4905364b3a27bc2130cb105fe5598ad115be2a9456b8b79150500ce89c8d42803f24fc4a98955128222e4019893b003e23d44a286cd0ec612242b8840f183205fc68940e789fa404489c858126150216073880b010a13dc994894323863b6c207930512d223dca49920508d6364a4a1d3292542250c3d885890b164e741398bd31d3610dc38d91110bda4fc25e9c58b0b1248bc59a8d3b0bda1d641e293a50e3a2d143eb937512ad250e81e93e90d1b4e7427e90110c1212044f089b70d1a12ba27bc80b010a4a8407389430f12470c76d8ce30b12162c9ce8c59080213dc5e94c598b16326c2f685e318b1326e17e83c304da07b46dc8a19266131662c484ad0b163c2c17e85f302ba523c983855d0ace01cc13383bb078a49344af893529261e624a1c2fd10160214950901d0236162c9ce827312861004a3b84fb274a1c6c38e8759168a13dc57d4b4595a62ad4553909715952bee3f9896912ce2ccc5d58b071701250e2c5939d245e34ec0ae85ed274a51bc27bc38515e61bcc812411b85fa407481e939d02ca4f4c2fb84fb28ed0216073811b22722bec4a18437010a4944107923a810b046c04289430bf2202c27b4943810a2bec200811b2272182417e8ce30b12162c2f1894304ce083c1e085811d492bee08d91390bf2021440584c319c613de3d982e105ee50dca498f0b168a339c27b9269265a465472444f7968a2f4c97a941b0e424b021dad269265a326c655411b901602140738b3d023615bc27b840112862bec21b923b0422524c1da8f0b168a2f4c3f992f512d21c846338acd134e278c50d91ad14d52bee4058b3d0802250c2c484ad0f621e249938afb02ba17b41d593070ace11e4039820f034e337475286c10e3a2f4c9d88adf07ba29c25e9cf0b0fe625a44b38c6317564b5c5b7cb0723ed2bee59e880b0be64a7c2a484ed15f601b4133820f07823a9432c946e95f701cc3aa869b0cbe07a40c683c0928716242b791311286250400f894507324a0c24486cd18b113de08d8589095a1ec459e80850f12039c40584f727aa529c0ae85ed15f60eec133826d00e600542b3930695f716241e28afb07fe0e9ca3780711d492bee108949317a6048c7e1871d27622bec5b78a7d159a506c6a64b6f95f6524c5b7941b0fad2dbe5b78a4695f72b4456b866915f5529e2f98f3907864a7c13681e9002a3f0c276875489ef162425687b1167a13dc0ae85ed007e523c983856700e611e4133820f07760a7c7e1548f8f624c648fe92bd870e3ea201fc589242a00fa27bc7b1167a17cc79c83c3277209b40f680151b724cc42a48115025a197a08dcce302350746366948a8237021481e92bd0be205742f78b3d01ce046c9ea84f709e249bc3d982dd034e0bdc32f8d47009a07443e68138a7ab250c4a0893b003e25144aa8b7989121b34a474085810a183489c8d0927aa4c2c13592ff207a13ec27e871527a6022c3c84085967a40440428b7902ba17b468493a496f302143d884eb202211e459e80e7101617cc27d82dd127a2de421b922527e23424a52c18d0cbd3a8e7ad843c96f348bc9b68f3907861c3c4d0493d8f625294200932708422de49888941006624ec00f895311ea2514a35802d1cc212243668357070e0f741458c591cb23a8c49e54a5a45e00fe01f91fc810b404459e91dd0be2350c81e87b307721d1404254a3a5fe09ac2c083c0834f1a6414e869281cf202c9cf816301ce4ca495081a717fe479c76d8f0b283649343ea83c50bf22cf49ac85f11aa213c42b787b100de02241de83c103d2100466987f312d2) (ReplayFast.packedGroup 6 0x462579c80b05ee1ecc63c821126c111c65688adf14b22a0c56b935118ca420a093c4eb26d9040e01f82f7010a202c1c28e85182e1f3c360810308021084a3b862f0ad211c43c491c3092a28040938ad31596296c56c83991a3e47a44984127870a0bdc9828967175649343ea83c50bf20cb419792590cbe483478b812716e9280656f8ac914b2208456b44718c5e0e1417b91f1203a13ec2c58af3242a4e941398cdd065a0f0419781e70bc62dd4093865e820702141c28c1710160bdc1a6834f19a63f541f486090ad6280480783310206049c32f862f1d524c64649847109e21d3c80f4381870223da45cc437012218cc0b187912436528ca2c44b1a44a4bfc21b91390c66350a1cbc40f18b100fe01f8401072e12c445c880b126f3cf46db897a917300fc1cb84b10802202c9948f3d12f623dc2b88c9b11722cb44308e45160e0b8c1ee895d1132319c4278c81126e19841018a52965b1c7491248b98c3225ec200843701221e4490d85f9227209ac45c88611c8a168459648b98e3a1c52258c397007e100404286ef10163cf45e988b919ce4c142fc896912ce3b846338bab086e3b3404982c122621f5c1e29007212e007491d84b11982083c0ae80730ad611dc2675131a5ea42b43909295134e278c50d91ac97a72b4c5428a7114b60f7416d822712e922e620088b905920b04912871b0e3a1d1468484fd2272057466083c518b21f5c30c895d12ae25846a18899171e20a492887f3182e48ec722835703ea44c245cc4eb080210dc12180910c66058c0c8879117a61c743a2913928b222e49a292870f621c3c1e28c1703e61f5c1ab81f512ba255c4b08899171e20a43f98e45226332047da82db148d3cf65688adf150629bc52c8e5529020b8c791c22718d53b8631981b1231936e655a8a8514e2290c1ee8b3899cf4c14932896699834fc4803830301152f4e31992ff22722f4a1cbc03f0802108c2108db910163304754862f19ce36dc1cb4ce78846108475482fd0802407408d84fb19ce162c90a8347274a09cca3981f2998302146dc880b009600fc210842308021bbc60b83471dc23c8c6608ad314e2296c945839920f53306025930512ce2eac79e87d50bf24964898862f0ad2135c32f854f198217ca898c01722613cf6390925e9e472b4456f8ad720ce29642b486cf09ae120ca454ee185fa1ecc80e8e8d1dc23c8c79e871d0e8a44e48b8913120e945c631784fb117144c67309055002a3964016907b8d9e3dda79ec695274a267497d4f23a0ce254c27d827303e61a447ec4db9810a00fc210842308024134812838710161b04754862f19ce470c6db8ad315be29c452d83991eed36de8e18f0b10c2196a673c11b09f648545b094750eb21c7432d886115a62b2c5388cad9e46296a430c7f312ce25ac5d589350fae0f74859465b95a22b245378f2314b10e062df88f482570b8c6db403f870204ac01f880b2652516c4bd840f11ee15c464d861910c2196a64dd32928b6103c99c896918ce24dc39882a918b20f7453449379586267c4ed8a13235a299a430c27127a6218469d83bb273a13f48088cad0e3617e438e875924f121869e98271126e44e42c084c3163e218249bd3d320222d340458f011b462cd224ac569092a381c9834381825600fc042880b2652090ca2d897b081e23dc2b883810cb7479c8e18f0b260a25a44b5884f126a0b8c85943818146364c754862f27a60e041818d3b04e63c040f943818ad218bc9ce8219092a404449b80e70bf244e43ac826b05421fcc38e8380825700fc042812b011e196c64d8e8d0229326e047809326be338a649c08f01260bf4138901d07860594a478861a07a022a32dc3871cf24944671412b85fa04ac4058e851d5218bc2b493d3022a36e41aa815d198208fc6a283ff0cbe130c81e412b85fa40941c3880b0d820d341a78e85047e33fc6a28103193618bc2b483c5207a05742f1946f0cbe4bf4090812b238651949d884d11e16120ca4887d712ba41ec4af403f810a1bbc4058c93009600fc0498f3d0cae194459e9130807f324c40580850dde00fc8b882430cb6218431793d319cd45c64058e8522e24f4c3178012a2e3202c7428ce3022a36e49af8cc10bc617a42b4865e9d0b18cc9cf403f9926202c2758d931d0a338c17e858b007e4abc64d8f0102ba34249674fc3a8ba298a766ca6925262b326a8cfc128dd196e377863302c64f4c08b81bf0cb619746a8935908ee50142674e859b2621843178ecc9b2718cc6ad4c93901602143778c931d0a024c7e1913100360c140b293f11e720f0c1ff806f227214046c95131a12e0c0c13683bb07863c040ae946f0d293f0e04982711f860b1c898909716f70c145bd51319fe634ea84bcde708e6022a7e1c271163a0c147e15013a7a6024c073808b1fe70c0c78092389f8709c459a871b1bce11540454e85a09a090c377880b19263a1431793d319ce3b3627d88b90c1a1a2c89c4ce79fe63b34673847308ee1a447e1808c99cf1a646f3899d19cd3b36349869508e6267476683ba9fe73fcc34c86931f820e9a7f9c47308ee3b340468f010d2a3f0e8e787549e032674756d201074d3a16730907520aa0cd472c9089081e0b8c724c2270ec631aa649c63302c6356c0e6918d2272130c92281a696632cc46498a9c9b2709b41d893b90be9)) (q (ReplayFast.packedGroup 6 0x1afa020c04100861aea45cc5ef0be2058c0b384590085228e24e90e290c3128c581485585ee2d723d5c017002a2152363c4a70b611af61d3919a8d5b460c2d8468d94d64cb452a82db12e9196e7128aa08cb3299c1718a7a8bcb2a9c2efc5c9148512be9e98d5b1ee6005c00a8043095d13de35d86b7058e1e3a275c01f1b0a4eb423e87b307021e3c5b78943255a05742f683bb0a6649fa258cb350efe0052257d1751dfd12b624c9370892b1e3c7ce43b5881e31aa1cbc6b9046e07b481586bc87031afc77f81ed20550a5e11c8c471a360d343c783871359059e35d905f0d6d046e374936104224eb2042c4a9010a2d8a081c5530a9e1ada073c6b90aae1aea060c477222d021690686ba807f17cc67785231c51007e40487c3007e040400f87ab0c5a030200fc01f007e18b40428ba30f5a16cc08d907f02061edc3dc81010f6a1ebc07384011d3624dc091803325fe2784036946f052d039e994862d0f5a039c8f39213211e50da08dc16303720032081c7b90f6a1ebc3d6834502224c9c9b9899d1e020eea042c01f007e1eb431685b109061edc3dc87b51e8e02942fc8609010a1eb42fb816302364ff40734085807e007c31687ad0b6202942fb81631e8e44e40b385f9090616cc3db87b902021ed43d78085080251dc5aa834b230a26c40f991e7238607d459883b509ee1f547858cd5291102163da862d0f5a16c40528f472272059c2fc84830f6e1ee408087af0776039c1e291c302061f6c4ae8b33166251948c98f271495007e01f87b70f7204043da801f0c3202148e183b509ee39b4093c96702332eac58340858f6e18cc3da862f1d521ee43d787ad010a09c408c84eb09623a6c1cb411987760f0c0ae85df0bd651bc093401f807e1ed43db81010232479c00f932905c60e0471a8acb279e2b7a1c0d32923ce23dc2b8884f081e25a4982401f823200fc3da87b70f72040400f84011b6e13da00fc03f0f6a3a143db81192386479c3c4801f0f7204043d787ad27a60ed427b8f0b095a024c24a939d095e120c2a785ef0bf244e41c087d504ce1792257c5690f6e4c1c1fd87c7099d12b608087b70f6a13dc78587b9076a3a148e191e70f5e1eb475484ad095e17e489c848307021f5413185e5870e25744af83bb2662318c49a83c5043a1ab476c946489ef2b4ca3f8aca895f1ed49e9800d1d0a1edc8e191e70f7204043d787ad095a17e489c85e507021f54131838712ba0eec98c8b33078a117ca328461114648a2256cf0b2386250c2f783bb09b60f14a328b5929190ed68e18adf24c2196a08cc03f0f6e1ee43da87af0f5a046409180e7117212c416483978eae0a7c4f08297a14a4fc2073c7ad02461ebc00693d302ba4abc073946f074e4b3c9ce412380e218246a14119807e1ed43db87b902021eb408c8123080251dc8ee84fb0c1244e44f092ff0eb21c744308ad3195a2b2a091c03f0f6a3a143db87b90f5e1eb4006815d0246477427d860922724abca37930a82471ebc754827120e60eec82f9012823300fc3da87b70f721eb45688e55023251dc8ee913925fe1c7432d4119807e1ed45688e550f6e1ee43d7800d0cb61c7497e8355257a0d3200fc03f0f6a1edc3dc92a1003e1864317863325323aa449e808523862d12042c4210f5e41cc138905f16f60d541a683871b01007e01f87b50f6e4a843dc8101003e3b6c8e183dd160e2574a499465183201861548a9e803f00fc3da87b725421ee43d787ad0232007c25684af010a404200fc06109d622e4258848104e21d5c14e829f136e48ec803801e80c34f4c6c9868d00c234ec59a808520be3fca08cc03f0f6a1edc95087b90f5e1eb474280610c1a44e4135808528ee24ec9e9946f074e039c95f4085a27209ac30686090bf224fc27d893b28de1c6201fc03f0c5a03042c18963007e18b406085830b62021424b93e9207a010a042c03f0c5a030440585830b62120c0428f470bf20464506811ba3864ca4081811b15a64104565411b881e339a081cadf24c2040a08cc03f0c5a03042c185b1014a17dc0b28f472272059c4058085090640f408d939d26522c7c38d871d0eb2040c08c8ad3154e1b1c5654119881e2bea081caa515a21b1c56440858b0618b42d8903d010a125c9f48042810b160c81e862d101616c42418f47014a17e430691390d1617dc0b2927108a628340d386c108e250dc1da8ce6807f1f0c01f812280d323d4520403f807e040c0348401023202144058471286e4ca49028f0b260a25aca4189350552521a042c03f020601a408c808510160e5c7e086591faa1d5427b8297200d1966042803f020601a408c83970dde18242938fff15e50e5e3778c648233202c1cb811909d63f543ab806d281e1962275c60909ea4d6474d843705821c6a1cbc4eb02321d1489c8ba704e21c3c9ac84368233489497f84b127ae10dc89c858b16364d62034c103007e0bdc08c8cd3078a0fb47ea83e92652516c034924d12ae2e3c9a8943680d31824a2d932909ea3ffc034871d072e2b4c5658a5b0cc23cd43ac8b35203a25121cbd329081e0e5c3eb861912ae49bc5c7939d196e1fca034c4f51ffe490c034939c824f3ffc03493a48233040c01f8085024e0462632c6950d260844109847728a92f4e3348702965b1b3c62741198dde0bdc98e8c1715e600642c581651e72) (ReplayFast.packedGroup 6 0x24c048880b0f86039c081821d047217bc21b85f91796351416683c51782470c258847b0faa25744ab8b3318ce2e3c64d83b8859b15a44514263803e021490a8855034e202c13186e90e9e048443093ad059a36143d942cd82ca007c37686e90d82202c3e181011f9a4f4c59e84010bf20b3494c8c65238628043ea895d12ae2ccc5c791ef057611ac1018a4a859b470c25787d512be255c49a8b8f0fe60a5a131c80b003e021490a8855034e14d404980910f86039c081821d0bde17dc2fc8609227204fc0b2808d0d5a1114251845f0d6e11843ac854d059a028c11e82fd19c604043db84af23861d3c24082190faa0a8426b895d12be25841db80451ac624d41a780eb07ba098a166c6b70eb2118409f821d10aa1f0c1e28fab07561ecc08087b72386120426b8045009608f425783870fb20d3c4ae895f12c203ac49a82639f5e0a5c1318c76852f296c68f8aca84c733a4598859b0826009440c841104c6276c5098a510b8a21141b6824b03ee205a131c0251e1a098c33189e314362bfa131cb330d020c4442741a7963613ec3be944d242a475a042c2630b06069c181801d010a007c16686ed09520a5c1c0919b011e058c3c783c103da1afa1c0c30303ce07a432d86be852f098c2c181a7003a007c16686ed0952021440586e923861b041818019078a0a5c8cd808f0f1e0e0435f8c470802087423d87d712ba2ccc63383b91faa182477043b99832390c63283b909d737948f74297878a098c2c181a7003a007c16686ed0952202c04286e90e9e470c36087ad060600640f3829b0d7e44e43ac893d09d60a5c2ae8d2908f50b360d38303010a007c166868d2336023c0b1878f078207b435c468d8606079c0f486b90cb724f41dd42cd84c61eb400f8583034e007404284f709521f3c00c880b059a196c7ea83eb06423f1c304856b233649ac42b84d88cb7470c1e28357003a13dc25483030032086c8cd808f0f1e0e5c35c8f69080208745d18c190fae390c632895d12c2319c41489b707731a34787893a859b007400c880b003e046c6a886950d26083c1d384c122725292131c1a70606021400f8fed04c50aee3f98c65200a196a131c01d2126058c00a826d06062154405893f077600745ac85010bde17dc30681630d79069e042801f135a202c00f808515e64eb40d386e910aa08643a791c30dda1b0459c8fed05fa11ec131816307724aac15d85f922720a8416684958faa257c49a895d166632a43cd42bba4de17bc150845923f5098e57993ad0dd2215410c880b0e9e17dc2f884592272125413182bb077d2ce6405801f10aa021437491c30dda1b041e28fed05fa0ebc5a685f70bf2136c23d87d912ba257c5998935123e32a445ccc190f3617145ad932d15b111ee56f8b391505069e042880b003e251427b8af32306010c45c845308b212642fc913908f617dc047893f16de069c405874f003e1ae415e913904c6251442a8cad04320a82656c01f0d721d6404788550f860f147d587b3020212c41aa834d070e348a0d3c7b7034d2dbe131808f10aa1f0c15c823b0246470c3a7821917820a841e28fab0f6604042588b6f0fb225745998ca998ca47bc2358aa70eba2a8264dd29919271fbc6a54c659c422b2a5b7cadf20a22ce62078a0089632f048e184af23e634ac2b885c528fa16ec1718aa11966292a257d4912201048e3db8de6810b007c0918019003a02143768eaf0b0612a425780150efe3bfa257c01f0246021475785830dda1ba440584b1264e09cc181801902c60f041e291110eb21ac459c81f319ba0fa49fd4085803e202c09184b104e60c0c25787ad127e108c0b183c1078a2dbc3ac808518ca33749218fd498cb10043e783571746306660c8a711926299a60ccc651926306452d4c938fe6259c640cbab1f1531965658a7b168a29425d1ca8314b229bc5648d7505c63d5a59cc1b1037210040268b391d7a483c09a4b39970236e43f9896717561f5c3988aab14ce29ec59c8a38810b007c258893f0362160c3d6801d003202148368fd90d2a1a4c2f081e70cbe130435d4b6f84e60c0c258893f02c60f040d885830f5a00745b086b70d7244442f084a903ce1a642c0c4c10cbd12c66ad84b0895f048c13983031016007c3e1803310aa1ecc03681010f6e12bc200893f0846058c2f883c10bf20f145d18988895f356c257829d2335048e00f8b6f0dda048c2c4858b0b064ae20c8c5890b160224490892924a21cc47bb82db1cc23fbc1e28cd28247007c5b786e90d82202c091803310aa06446328b3d281e004c2c08f7298cb31943ac877f1cc2419c72c8c79a71a3dda632c9e509fa27820c8c19101120c147f64b6f9016007c4a2812300662dbc49f93d3095e01043a284fd002e1dfc4f04b6f803e202c4a2812310aa00cc0368b6f04d61f0c0c88d9301124a1c2008305281e17e43d983c5131204043db8ba38eb22e8c63b8a5b159630663988f5c974744048288a591aea0b8c1ac8f5696df0bf45b7893f095e51bc9574b6f8846364a579c16515e62cf25acc06f1aed2d167dd87f2966315c471191f2963713ec3be8b609607154c2a78c4695f7099c1e04af3a85a32a24dbcde314b526b62c4858b275925162c4858b008124fe0b38beb16aa1ae249ec2c90f1d24ee3ae947c8d1b1a3453f47018e0248b43f94937858a))) (q (q (ReplayFast.packedGroup 6 0x1dec216905298a70cdc212806b1ab6314a677cad70d96482a1d1c151074500fe00685f1007e17cc67787b10242149c10c8df907853ab62168b4c9d531efc62d869904224852742c16308520ef24a2c7bf1b022d8c10889449cef0a4c13b48d191a221ca714c2d90e4a1e6a512c22d1449388e1e382e5080a096c73b8dce9c0f1c7c3b0825b189e46ec5af4b4d85ea041c5a642d78e4a0b5c3cd4db98dc21b8c5254db783ea032c6634d7f9afe3b0c52b4da1954611ac5634ca98bee32a42d84af3a10e2bcc22c85b09b272eac45683cd229d2bce0498af319ba022a6c2c94f128e2d0c58a8c83067a120c7e74d818f7e258a461c2f51aee0d542c588c29aef0bd41a690cf06a90f269ab8e11106e0f2421d4d63879220da6a1c01b0d7e162422c90869a471ba40b340f9806e03e268bcf651cce22f2010c4650db200848024b1196221592682cae10f89339e65485f699bb10ac11a82ff06a933564fd8ed313ed334e3988a5899832b2472d8a58996f2b245fe8ad09967497484e4cad8f5e4d3a654c54f08b2424a64dc685036a2012649c2110d35250e4a18fbe97332e643e24c8f8852058c79c4c798dd6215a625d3031b5643c260ccad70cc62b22606cd050fd52e8e378804b09a52dee7b08e5696df084c7044b5b95a22a3c8c58a7c96a73ae46248f98969b0e0c1a7493b8d9624ea59ecbb300e61fac14d869492771b8454f46418c82024c253895322d624ea4a0caf30b65215e08188570d263f044a04687989e2962090c68702412ce653a8f6514952cc656a8ac70e4e2b6a58dc3dd1d892bce9c88501212601bc36d4a1985ee4b241f482930781279622c86b6935b12a435b49538f0a312a49dd0871c0e2c0c9f1493794b22b2454a8a6f05b6080c1e382e517d122e67d48354914710ac402486186da28aa3e3c3dd20dd1af691994648d5b1b647fd468d834e040c2fb468185f62d7232dc77d289117ae25481668bd31edc5b18123042a01c423c45e3956630d452045558eba4a72275ca4915222a548ca8a5e89872a1c3728a488963040c22c8166824f007c0938120895f45044e444818efe1c6a1dcc38913890ede21387e8872f171421d43818f0a128c35b42cd9012010215ecc6718490aee64787f08437103c54141a78aaa156435b4041901601020c8cacb0dae2a9a093c52f243d01060938085003e01043d885890b0617a40c881a7011e06f41e1922f03da1e3c7ac41a7802a09b41e1893f05921bb42548da0832301042c585890f62049c042801f24a225144f2895301121b043748759059a064498884368083049c0428619003e215402083030f661edc15d86ed0f96086c0b181bd217648bc0d3421b803e0214093885500820c0c3d987b705761bb40808619002a466c136838104360eec99382bc85770c0c15d808f02c606f4917878f072d0aee181893f002a466c13683811d5a1a32020c01f00821ba43608855024e021415d82cd07033dcc3bf82710e3617ac27e8b5319810b363198e6120a6419c72c875918f10aee0428633003e010437686e910aa049c30c92ab05761acc0d38ce30f96108499841a788f6069c9269233057a29c45358a5d148a103c41042bd88f6069c8e18b068577010400f86e90e9e04843768127010a186488282bd16f64aec15d42bd927a24da15dd1c3077e0f0c1e282fd08f6069c3eb42638fb21cc49194219a7820f0a020c01f10aa049c042863302ce24fc0208263026608645bd87b700860ae62298de684c71dfc138871b16f613f402140418c6649b400980408433007c09380850c6624fc0b3862d10aa4aac0998b7b0086114c24c845904c6086415c82fd19c63a2c50c931285731d3c8e180850c32069c23d87d5249a17e41e285f50542057403986510a65098e15e82b90d71069e4ae895716662e3c6a58ad915962c845534133857e0b0c35c41278c5e021208dc4c32271021616687ad04c60c0c00e801f010a069c04980911016046c37491bf0e9e04cc09382bb1faa334c21b8b03070a17cc196832f041a1e2a15dc4ed1819049e00f80850122024c13182cd0266046c37686e90d820c0c0d3880b070208e458185f3077210041db81f303ea28042408c651c86470c09391ff14b5049e2408e432386049c583895d16660aea240c481092b52445644481a38612045388f7714b512063f9896912ce2ccc5d5924d2466049c8028a6a824f470c09343b984721f349984381803e0214048809304c60b34099880b034e046c374874f003a46fc3768583060614d421b83810772086c0f983b10be6153c2a986be87730c0c1dd83bd04ce05742f68c0d00e50e0618185cf043a07b46a283c302ba0e02099c3032272178c13384c3078210dc14d8239239d046e16685830f5a098c181801d0032007c04281a70126024440585cf01ce040c10e823903ce07b421b83c31a8a05742f181330236354434a41338a6a1d3c099847d070230347ea438197820f148e1847b0fae255c5c7895d18ce2ccc1ff827d07720e042408c65192613aa240c7d712be247c49a895d166622e46958ed70c0e18142e28f6b1a2e47ba1c0c7d712ae2e3c64d838087732f041dc43819782306424a91f30b8a16eca3e840f154d04ce24e85690f9e419432f813300950b3613183030f661f1c00f80850d8e098c18187b30f6e040442a801d034e) (ReplayFast.packedGroup 6 0x34860068a8114ae1b04318803f0f0a20142008ad5100e2b6c3908535143e279c4d581610cc631e656386eb25c52bce0068ac71502295c1b08ad5100e2b6c390803f0a6a287c4f389ab0c624a4c6558d4d15ca019453690fd0bf20f141ef82f71b0220e441a9215102e084407a832d06663bcc1c88131114a197c49a88c38aba23b20b0c3610ae2213c464908d117e24cc45086070c0a0b5419e8f87284500fe1f4800d1cae2b54318880715b61c8401f8af31d8604fc64d81b302c2058c5c28a932306462c68d8a80807f00344038adb15aa1c8401f8a931f0a257c49a895d12ae0f34558857107d2395c0cb8a1f13ce26ac31888c3229a1d6452b82db0f3e3484172889927de386c3388c789a4300342168ce794da2d349184c7986da384c63c83151c46157c0698afe918700344038adb15aa1c847c2896110522a0444dd03114ad00fe0068ab10ae200fc1f4800d1cae10a4318889a807f00344038adb07d2395c56a88c312be247c4ae86310852058c39088050eb232a401f8ac70cc62d7c427825705c20f0a654c95f126a1b046278a568c8318c46c9410d8b7a2bbc556400d821a0fa4318800d0b062bcc3208ca91a86160c3188b05248d32a657985830c6205940b187ab16fa339c566930114fe34842ab84a10936010c5778d33154225244a3840117c22c542d9891501d62b14a01934b14d5190600683e919522bcc2c186310c82350e64d87ab19fb18c4a2893968c832bcc2c186310c824d543d54ca9801a18c41f4858315e6058c3d58b7d19520432673c6311db132a698084830a9e126c91a85f91956257463185c7153e1b2c641400da54e003408685bd15120f346a6895d17aa442c647c9d9149931e617293ef062a034c82449538f7e0244318895318b60bd4746921504222c0c6fc400d801a4a9a572c7371f290036572800d0a6a04342de8997155a33f42e386cb0e42323c1ab836514ee109481c821d276e31e2647cf3315de2eb478f4c798c624f4c6558d4d0bf20f146a28fca96f303dc1a04ae5801a04341f486310f0a0ab49538785012216f453b85c706ca2a6488d8aab1ec6165457c478d9e3e23b208dc1c9088100361f48631001a1e3493184291009003608683e90c62498c2148163001a4a0489781cd231a17e489c811b191e17dc17b8ae50fa216f42e38af9153231e455548c382c618c46a68cab078a17e474287b10be104361f48631100e2de49248af31936419c08690e51db504363188ed9021a230a5bcc8070c62215c2c18b78971718c44028401232e2a5452c837b13b225444148dcf234229bc1e282f518b61efc2c59215160608446d38df896fb129c9804857900e492201fc631001a201c01f8857023617da5adc2db044639f4220494381fe0cea266c7210c622eac48d8cab24aa36521f4c08f0c62201c266858307d22b5456d872115e604fc4a18a931f0a462c4af8a81123e10ac45187e9058e2b3c71e8d9509b6421a4a1c4cd100e0fa456d8ad50e4218c421383b7128634cc567895f0eb224d45968a5695e7160c3188ca89287250c6a682f705310fa62668583011e18c41f4842b11460b1c71e8af3100e13341f4863108561fa445182c720720d5c17e90e516fa47844a1894192ba2f54411caef1a850fa6266880707d22e2c4a08823134e286c5488a7f1a422b348708aee90471c845ad86690d96339c488882299cf2eaca1a92d509b64d9a5adc5830c622d6c09f8ce7260125062c180930c6232ec4a04ced879a297a5c5cad7152a2a0c175840306ca2e2c56886cb1b0a2bba5c5c5830c622de658293a087d313342c188070c62109c1db8d330eb24c0424188c307d2269c4f18a1b14fe34845668aef0d9625244a78b7917562f9449a87a723ce33b4335866d00ca40846c08a6b07ba30749c08b0696f31a945c592c687d3201c31883b7099a4c0424188c307d21b2c641891116862eac4a7894315de0bdc57243e9900e18c41db84cd084e4f4c98084831186160c53e8d7705ee43544a183e912ba2de45ea808b258e4d2c5714d7786ca3b344ae8bd51a87276452948c395ae2a0c56886cb258e2e2c64144cd900e350c78b8d77118613341e88a6c899b3d1c9538721274e50244a48bab1f0a13346a64f4795662b5c54a8ad114de15c489148c38c62228c163842b011e024c4614d778c623c5c45182c70eb210ac6a18807011e4f4c6bb8f4715aa2b3c56d8a6d14ae1c8483d4f47a49216f45568a63149a1b2c7f24f179a86201c78b8ad515622a045678adb0ae219a43908f4715260bac7a58f849e8f350c78b8acf15aa201c56d8a811e8e250c4ae8c632106295a7a3cacf0cd20b8417b8e1714da3cd64ae92929e2f350c4038f170b7a265c5058a89156629dc55686cb108d3c5e6a188070b7a2abc5598a77155a1b2c96389491756250c94982f714c5250e3188cab1a9a17e41e289429a87201c04780930c620edc3c387e911460b146a1912523863c5c56a8ab115022a4c56d8ac70ae20bac7c286631e953c5e92485bd132e282c5448aab14ee1b54423465ba356356c21684fb1ad650cc32d4f0188b212a2770d16517a119060488583094e190427690d89db7436c5de8d329db3160c15685570b613b0e2c181b9036a339c5c247ab80261eaa75eceb9279a3f22512c76714493abe0f6823c9bf3416c8fc4d5ba356)) (q (ReplayFast.packedGroup 6 0x121c57f4447888e123a4aacb670f36321c14382451005254e3d687af1be20d441a786390c6a2faa3a7c10b05fa0e0c3de83ed116640dc197832d0c9e03740f3874e929b2f9446484b506360ba440883db1069251633888c891ef0f7473548a38906418244dcc4f192e32d243aca7723162a22269c49908e6134a42bc7bb00e62ecc69247ab8f62117a3a7c5b7092e49c2346c6490b61196e5678b2515a9191e2b98571155119062b584d11796197a318c8f7156918463758692899b15cc5604105820a45f2264c6e901ce449223ec809152d10be1ee82db1f7a10ea1f4c3dd081e307414589611132319c41483131f723dba1e8cc6705150e060f787b101ce1ae43bf870b1cfe0052150ca93206629b2142c7fd0ffe06fa0b8d45322c504860ce819b067903fe16d8179023503162b2820710ea239a035cde5159500ce88a92c6801b202400640219f0a457c4ae8a5514a2292c5998b20801b18c4006802101fe0244049878109f600cc4038805099201ac2178121018a0f4453682a128910486006802101fe00cc5498781100e2b6c318809308fa25844148805012210bc200865b289a295c89c8dcf12a629b207fc021050a00343188381229a03fc09081710ffe395c1e88ce687030084403828515b64a240108807050a2a4c56d8a81001a0bac201877b1cce22f444d4285804200346d28b7a807f084c34a4021801a008427d8033007e01ae3188583050900fe0068021007e01ac1c083e912922eac23ecf850e3a35b21f4c6cb26f10e06006802100664aca035c00d0042201c01f93a7012600cc04886310f0201ac21784010cb635aca26911b0e3a36e489c937912a6386201fc09300660244035842f100e00fc67e8856854300cc318878100d6288496584fb0122316c3df8d6d289a3aa42c58691227237e201fc0330f02024c3188b8b0cb500ce27d87810c622d8490a80330bee4f84a054021801a008401f81718c6204842c18be302221eaa01fc631001a0084090803f01fe0314959885705420e0417082e502e20d5c1bd8e59085a0d3c083923082e32bbc4a48bab1f0a1c7439885bd22ae298c0b88aaa870318c4090838106e20df42de915714c63ab451a43818d960f3431881210df2173c577894912a22eac5f288ad10523e1475c8065239a1c743989263032e16f44cb8aab1d7a2164445817114c63b1418980d327ee05449a042a18c6203fc9d341dd85b20a3c3cd417198b61efc2c4858b289e1a52090c783114503fe8d5842b1ab500fe3188da518a50086006803f100e008431885cf01fe160c5f1939109fa04845418a7314fa0f34365817120fe1e0c699840103ba2eac5dc8f850bf21c742f89321017e25520eec8bd198505c62c18631021206cc91585f1129217e489541218b9e201c01080ff17c603ac2c18365024205c41758403186619044504171900e00842e780ff17c603ac09083650b06263c5018a8f0d962bbc4a4894f128e25445f08bab16862c54414817105c20b8c1768cf315ca01940ee83411f32089c4018bc7185a510a0eec7a708020ce461c8d3282e30d94075833d080234cc3c190c70212489a090c36515a22a5457782eb185d03fe37c9249235e03fc1b2810d12a220a44a38b15129222b495983cd08062d4c67a8c33013e0e741cf81dd015a224201fc00d0c6200fc2c18b05169600843188583160a048417593aa82430d940908631235610043bd81711cce22844a48cf5258e087436086b882e318c42c18b05275504863188583160a201c9d0403fa35e00344038021249200fc07fc2eb256500fe1b28631235610043bd85bd132e282c5448e67108e228436080ff1b6100866d286471ec2005c83f801300862e14931400d8042160c0068ad5100e2b6c01f930116fa120c24d8acf154613343668911190500860068ad5100e2b6c3908021159e1d6c0908a8114ae1b3c16d8b2d22be34ac4988a93078a246c78a825717a504860068ad500422b3c3ad880715b61c84a178a568147224c12f4021801a2b544038adb0e4200fc29a8a1f13ce18c43c288050802028c2128a93079a3e144ab8961115620a40908a5705b6373c21d843f14da0d5c1bc817105e600845638c5b198a4852010c7211f0a257c49a895d16661b644768e07004105c61cf839d04b60582090c00d100e2b6c56a87210c6200fc3c28805084a2a4c7c289611052255c455895f126a257459983cd080214d450f89e70d8232a43b08a5705b623b46e7843b087e29b41ab837905ea05841cf82f300422b1c09089530c2244e2010cb2100421ca42b281c3161d05860cc81711cf9028e318803f0f0a20140068ab1100e02441f48bbd150231e41c0868d03a61adc4bc86b90206028c52b854b154608740f381ed0dca05841718a6d128a1d3c23e901f174e3f541504161801a2a0452b83610c6200fc3c28805177a100456a880715b61c8429a8a1f13ce26ac0b0833b0cde198c4508bab15e51a3601f83810c621e144028bbd001a48544a681650d1931e60068a810c6200fc3c2880508022ac44038adb15aa287c4f386c114ae0d8416d8d2105de0bb46bb895d12c22ccc414817918f200863908729004236226bbc00d14ae0b6c01f8ad5100e2b6c29a8a1f13ce26ac6a68ae500ca0f7c41c881718f21b04390867508ca1bdc6c484b317c23c7c6a1c9310f45) (ReplayFast.packedGroup 6 0x2b740718bdb0b0a02243ac856d15b60b6c5e584d10aba15ac2a68dab1b2e1e845fc892f171e30a26cbc6570fd530a608881b903662f0ca034bf9a2d2004c3a9829d1b452f2e23f8bcb0a5e19043f581af22b115b65638583157a1cc48018367a8ce257a071c5870b0a02243d886190c6a18e431b801302ce12bc77f8add0d822b1c3ac877f1b462b540fa871f0cc62fe205bcf6b24623db42da85b10c3206ec257862d0c6a18dc05b8013022615b479b91051cf61b043ac877f127a3a2c1ab80bf158e2b7455e8a5715aa1c7c78c8ca91526400c7f48ada817f172c6688a42816f3dac7b692310b6216d40dd801b01c6043c17d8019095e186407580b7158e28fc55e8a8114ae0d9c31a8013017e2b7456d87310bfa400c853895d0eba319c56a8dcb1ee62a4a05fc7bd1f5d02de7b58f9524623db42da810f06d61b042d881bb0036038c05f82fb003212bc30c87c51292251c5d58b8f1b3e02dc3de8d97220a4fc461491690e29365e009823d1dbd30a68e18947171e25245d58d97185216547b440b78b6a012c2d881bb003602dc17d8019095e0ccc10b807108fe50426cfc5b10b6a06ec25783c503763ebc3de8d9f1faa3eac926847a9f5745a43898f7309de004a6cfc1bb0c323eac8b48d9f0e2a1afc99580129f5f0e449104fab9b2e493456f4f959eda48c469ccb230b611d5e5218c591481038e9188f6d0b6a02dc08780191ed616c40dd84af01c6012c1c88f95065634e47ea44af8dd63cda071c0191f2a48c47b685b5016e043c17d80190722038c257832b0f7a49043ab4d398a5e34e27cac29d042d3cde0d3816681c701b414e90eb1c5a4ad4071456d8ada3cda716c7ad0f6238b2735c77b1cd641627b6d231093e3dae8bd8a3f0b922a8a798c0930efa3cc278ec527217e3c727b4c7d515bd3d867b5899e9ebb1df47acc77f00253d5e2fe8aa89e8f51045f54cf1a3061afc6788bea9e731ae4073878e9e6f1ec417c91830b6916262c58589011133c60de8cf0985325244a38be1171e365c6144f1d8e161ada290c5210e2530ce6198ea71f093c5e2fc87d49de717f45604d9d9b3a16e2774c61d157d3b6e5d586dd15fa20dc39d87d51db314544764ecd8bf620d2761cab70db2293a75ccac90db22962756c5bd0daa2aaa754c3831bc13a4e3ac86bb043a31aa742c639002539fe2b9908c9cd738dc38d4e67918a255a730c64b0c92004a72cc7f1056e1fd272bca8511fa29da71eca851a42339c7f194069c771e542214e35885a004a6f5c093086d37462358a329ae72abc4108a4c811b0e14197408b9d32380a044c08d011602240094cff94fe2c8453d4a1195ca20da494c7a705ce0ba440b8deb108a1ddc35349218eb62cb247bc7bb0e823a4a19ac37105150c763a387ea8087089c01ec7f318d625a43d3831c805b33fc60b4017881e0d6417188f6802738cc00a8017002600f483f802d22ae16ec2df904b1e6e010c09d8d73038252543dc83b9066a007c4048e5905b6284483a83610c3a103c4788dd10881010e00a8013002e38cc01691570b76412c2df8f3712420d5c1c38389066a398472c82e305b6010c37786ed1252415410182270cc209342c98882808738cc00a8017002600b48ab85bf1e6e0e1c19a83891cc20b8c72c8357007a010c2dd904b20ca369c00f90551422089c597880920e92cbe30e8c6c805b005c00980151c662cbc9389077005a1ec430c8e352096172479b946d07120cd47308e5911e23eec7b64e35802e004c00a8e3324e2010c01e8cff8f9a194426b402d802e004c00a8e33165e160c50887b124e200f483f8cff06a20cd483b880b0caa00b4833813b081e17f479b92790b924e3460b904a9c67248400b8015002641fc67f8e571c6a1ec471992710c3241dc01687f119a225a41ab8bd506a2511271ac0150026005c5978e33a4c6395a490ce3320aa005400b80130d9e2482719c01319fe005400b80430d821aea337c06d04d6437a2bdc57b0cde2322711c0eb0c322ee270cc1930c2d381e24f9065003a115c35b86bb160a0b1c6ce4df98a9a135a6f2c5af0376059a591c1a702ce06ec2da421f86da0b6c101840f11e20b8c636896917d2087c5998899109e0f641ed8ec7062e19945914ba7878a09222b6c2f505f215b48c18ba698e7127c6398e970a9a13da6d8d0e91b59369e6e190d10d753696348804b09b12ebe5d787c49b27283c0068a26800f001c0558e6f06ee36162a084e695ef1f5457b8e049aef3c748e84d6d8e6247fa6b1c957171e36326adc3cb1ac527961668ac0935b279408189ac895f272405b84ae9a6702b407d4d259c6a00343234d219fd62a0a67ec3c1077606d474d4cf588020eec673ce331dd24c92661cab7157e1c9c55d4c79954a11ac5644c538bfa364261cc40f14f121d643a8ab298673ba46d847db879a1f6a615d40712d2319c6154c2f8eb22012616cf3920e20ef25dcc8f1081e0af44b44ba7837616c25c5ca71150a021c56f4b85951a256c5474b7da7e210da57dc30315f506460c885c715b927e639989f8832312cc599880b03222b7c259806b15961cc47028a5a8317042c0c54b7b950a2b4c1138ca496a7084c0394b0f84061b643988f1c95e72264674836f1836035c3d482e506362a5c0fa80411582296c1018acb0f6e1bbc4058adf0bfa38ec2cd4a21890a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4aa478b85e5178233b41ee8f8a99db33b4522937d14cd3c5e9548b631f9e07d438e874320aa3c5c4ae889911b643c2880c80b220144162e4806080d301a452151018b062024a4990db220228b451d8a43148228ac1ee876305b634ac38e872121fa28f2880c5831012218486d9101293543f62c185870b0a2ea43d890fca203160c5d490f12926161c2c287b10ade1eb46a785fd23662b0452787631eee1c743908abb21fb09cc7ec87151f7a029427f8791059233e42db4d4f81ae524c60e895d19d222642cd88db0b9211840fa8a9f154e292c3b180611a9e3dda878c5c914c1438e39c83df16d9436e95490e321b648444ae895711322e3c8758a7114be391465a50eb87ba306c17290e98b922a1a430d0e510c228b2872c36f06f22912871ca2d148643861588a30a1b717f44cd89d7141e2994560936b151543662ab85b6a1a32ea48948fb8a19f1e043c18012a18f485c2538c46a177129c08985b68c8b28dc55c8a9b14ca29e43228a4e85f70bd417d918321a5429e27091129e030b0473d8f01090142962b98ab8a13b15cc55b50978ae6293a849ca2f0b9229d24c0ca9b0b9228da0f8c409151503260648088831306244c083bd03e209da847ca9705ca29c2843caad0c3a2ae22e9c5d3156d41fe376849f160a156405f5077820230fa020c6d90e3e313c4998bd513fa46445368a5f20ee01045325077a32220842088413138627ec36c871f189e24c448d8b5f1fce138457e888d20ee08040fc825e80831fb402050778cc645ba768ced1126541d637b8bc10de6202483a880b159141d651c837905b62f8c55b8acb20ea17f483b907f0802103c53d82fd1a360d545d486b30b6941fe2fe8a3906f20b6c2178a671f1e41e61e28fe1049141de546927b259a0f347f050758fa20b6c8e18ac518ca4da44988bab200541c652585c9145541be1588a48a0cf296c830ca49202a295282dcaa126de3eb282acd0320f210d2829d01719c541463678a56a0971bac27b4ec98a6e3b22824cb35175141061c486e905ea042c81b8ea9278e3f7c0f694411f7a2faa815c4a52351407e00e9386a03b2ea4671501385f20bec044500781c20e0c19740df81be022201fc74d007d130626091c08c7b18ec31e4fff87123a625a9cb530659221e372837905b60f34204888714393fce5d48d809fd7007422e82748c7b18f40094305860a02227f2c1bb00253f8e62484429f9f1a4c34a9337133a3f3632985530e293d361ee871d1a122c1c4b08829136e10046e2cd3b18ff061c9174a0581ce1aec6e292671409253600e8019241a1ac434a451b86da080c364866117c22f9463f867f1e9a0c5c28d84650f522532734c7bb1cd106be0d881af06a93bb677687d49f971b0c3b2930f0f313f26330866704610a5e33a829714b614f436c88ec942322fc4ae8f9900ca28427c5c7f318ee259c2fe8bab1f162ada6f5c0911bd53f065328a7114ba298c30e85fd21853efe17b83c09f7b1c542a987189ae31df46b84f8f9f1e1ee417b809304e20eec16489631f7316142c18f958e2a1c6c29384fe9f1f1ee417b8f951f1e0cb27cac7b905ee0e147ca8faf84e63eae5d487b29f2b0eec1e08f19036a3c1400986490f0216dc2a7871a9f1f380c19780b90781335e3db87b2825704ac4784ba98b0e161404448db87ba335a186c4211751093616d86d9049909660488093086902c6330846508da00a4631857317ee1d8c4ad884f1e061fc40ef896712d6231c48d893506ee175476b80b10a7e205c44788db09ce1c7c6a08b5f04b22d92185c1df0d8619842fd85ff12aa20e47a9887b0cfe200c186830a92ab1b0c99e873512a90c2e0ef880305c60c2c4c6822e81430c140504061954a018454e4f6d8622166a78cc3c1077606d421b4edf8ec623f26f6c3031bcb16343d94d9f8852109c0094d9794c2351e2dd8a6286bb0b8c1ae4cf980de2d647c783bc985b351c6164ca995a62a1452d8cf9152d30a617a83851fbe023c0dc823f14292fe634c86950a5e3f425e5c27327e52d063358dec8adb003451b85fd100e290223fcadb26662b721b5c2371b461ae2071c4a51a7102fe2da8de50b6102de9188f6d1ed602dc3d685850b0e022407180bf0dd608449708e730d2a0d5c02587590e3a135c2ae8f330dc63b0205fd2311eda3dac05b80e30b0e16143d88c290d8215b423f85b712de186431c80131dfe417c164875906aa0dac05f447fa46202dc2c28587011211fc11c8bf88c83290c3ae8a3c88ff02dc2d592311eda3dac07185850b0e30a42b686c10b061ec43d686bf08fe044c8b4875900962d042ae854d0c82004c49e83571d152d062688bcb101919063e2894f126a2d0479987a10e3e171223fc759009602247b592310122023c08881af037206cc3c78641245e11fc27f84d10aba0dac1c887c5201e253c99b89350e3a1e622b6cf6b1eda48c405b85850b0e0224614804b0d82038c31b8bdb1b3e416435f8759226a46040d7836b0c82201c23f91c309a2157479940e38b0e16140448583157a038c5ed856d1b2e2b1c6148d9f20b21afc56a87590e3e201c56d8ca92005367e11c86b1022606e4402456d8b0e1614044856d1b2f1bac9708c45072115b62c2856d1853012c832456d8b0e1614044856d0d7e311c5fcc1e7072238b22b6c7ad0f62161c52b804b0d82) (q (ReplayFast.packedGroup 6 0x9cc108858b9a7648ec78c45818e8202ec38e868105ea339c2c586c1267e0e0426491b30bfa16022c5c7b70b161f3a340c74101761edc38e858b278e1f3a2c5c38519ce4cfc1c084c9236617f452786cf0b03293c5458763113513263ea927912c220a43b1942b151d0e065688f4f18d22602155c6cf149d056e7468e830111055e0ad8088817700540068741101902168708a2c802b1d1489c80851a121d043db80150b16056c2f886810f6602ec32a83f9032900563a29139002a022480884fd24da007c37481330901005600a87b70e8a44e40428d0902ae007c37483810f6617b42fa877d2266039a00ac7b70e8a44e468482ab0b06007c37491130be613ec38589ad197e370c26481e7002a1a640e58580a22718cc31785e70beb004c894848085571d1489c85f50be24774155870b0c5a004c00f84c9803a08dc2644085859a0214006862d247a0214319862f1a1205743a291390026445431687410c32444c8ed5115a22a49442fa5115a45e45b45b051138e3a13f4387830507860f0420083c518b102160068741010a2032182c303060939ae009877d12f135f64d88e6a92a7042c4a943d187a23c3a678c2fd070e042c7548fdf12de4c9a64cc3f51af9302e6058312972b326460e4b558dda127c7498bec8b5f0e1c08585af0f6222a45d445af870e37c45788b55172a16ba5aacaf1094e37c40de946d16aa0bfc1808cf0a22324fc07381a70696454a2d7d1830b5e346a880c1bd127d43f637690f3893e31145d4907ea1b7103c53850bb8ad2135a83fd07f17d941d65c79406a0ab16fc55a42fb85f20bea1fbc45318110a6e0378d192605063e0c7829b06520fda7c9c2271e813d56162824292eb042431c85b68363004c08485b6831706c4026818a848f091c0d88975009a062c523880b05b629741b6858314f22a0c2fe842f1012160c53c8a830bfa29741ee8f930d3a2a146738b6d28e21c7497a861921f925d640589749e831d8c1da497592ea091a021c69d148a29c4722804292eb3e4c34e880912ea29145388e452902010e207804292eb160c404869d12ea1d8c77fc2e3066e1a74844840f1e7a31ac1ee822718ee399e2fe8a4e92eb0cdc5d48a5b15be50dc99f835b0f1e09cc5658f4d21fa3ef431c854a848f202c0d8804d031604742c185870b0a2ea43d887ad048e29745328a69148a29bc1b082db101217f44e189fb14ba29c41d387d90faa48441e287311dfe299a1d3c40f12ae25845c7882911e22f343f9844102f2188c3b58e7c848f06c4026818b023a160c2ce8247148e26fc4fb8a4f14b20b8c84485fd10120f7452d82491f46103c4ae895701a631dc6338b8f0ed24b92123c1b1009a062c2c185870b0a2ea43d887ad048e29e45418a7d0bfa0db43c78809085e29ec2008ce70dd23bfc5b183a703d2061c1e142478b06399c1238ad11346285c4ef91b319f11916372846b0c89091e3f6835b036201340c5811d0b0e16145d487b10f5a0b6c2078247255225d457b83c51dfe280469d82731e6f37ac67e8fb89dff1ba45b1920d03d233f465f497583ea080c56486e916c5091e20782db06b60b8c2ce83dd1f763ed457b8975179a1fcc45f81f50072091c3ac88191132319c6c78ed3062a107406980fa9ccf160c2c287ad1aee20245608adf0bfa0f743c78c1d159625743748b631132517a6bbc80915a5062e2c38387031533e61718b0f86da0fa257bc2e3081e2fa249bcdeb1f711e3e1b68b0907ba2c3c4ae46458e622bda2d4ce670bad12ae1e190f3077506c640485830b0e16145d487ad036216a42d586390c6a12ac4058f370f9e191486d44ab836218d431c878f101612aa3c7c1b10c6a18e400985ab0b52161c2c28ba91a463bfc8b6877f1a3635da255c8090d82004c2d586190b06161c2c28ba90f6215bc37990db0a9612ac322c38b264e47f22a5c5830b0e2ea4868916d245e43cc69d44aba1b609b425581f31e0a48ec6a244aba1b607d49068351286e11c43fc864512ce2eac46384ab078a0f0409f85fd0bad12ae1248470836320242c185870b0a2ea43d881b10f1e24dc40586f321b633e42db80a50956152c04880930aae37ac1218b611e8207cc79d8f189e8326741338f05077a3d040b481890cbd3c165ac8f5499f3044c78281b923720ef49178cf9133a3d566a88ea4926f06c43d689369e2f2ea43d893050fe609cc3ac8fb91bd62c724c0d2b715a11e3e0d887ad0f1e24de1c587ce8f1f161c0d88f1710122ea4374886110161e3c35785ad1aee3ee41398ce7126e41c42c1898110c217f483a842f05b6424c3988db114bd35de40588090bca218436091c320e241d4849847b1aee103c82a4d779c860f741018d768f1f202437485e50d82161c78b858317521ec42db81131e0a023c0dc878f0d7e07b41e18fb919ce41c482a8e2110424d723c7c86113021d643c7922f19ce24dc67685fd07ba31da78bc091217506c64048ba9220208e40d886e91eaa100478b9327094e35c46238759101641562f291c320e2444482a8494a22329ac4108a66a0ab1b047bb4f55975208e43d88f549e2f2ea411c87b104b21f341a885ad0222311c1648012836344044308ba9047220242c185850f5a202c62280e70d7216b43ac8d1b080224fc8bb82c9127a06c49548f17146e28b45158fcf8bfa10ba78bc8610802) (ReplayFast.packedGroup 6 0x12144085057a1d228c2791c7631e454146547880924ee3fd2813d33727e940463d386a3067d3c8e1b682e3081e3c8a13cc279160d164e0fe85930969401e3b188529c0f1b5c39a82011c49135602586ed093e381c26a4ff590162a527e7c6e312953f2e31c810917b53c6e39a83d9040a3c6c5894d15882634526b4c76b1ad13e6e3da8a950f6e2a34080878f14913d9e17480d3062d164e3d287a90b253d9643e82309d571c1438387610ebe3aaa7a7c89918353cde30e90989e2f06ec8b44b5b86c22d6a421ce151085255602e895487a30d641e84c2b866e30aa1ebc7a707ad2776a4989dc95ef0d6457b4ea98cc23f2a35ec7d10d793a3636590509b3b2ea46ce442f86da10ba5fac66117e9326e0db8c9a9c931b3c7cd4d7d8ef635f246dc36f11b534d62c28d349c671b0c99e4cb199620c122c0c2f90b01380617a900681c716140714a258d8628921a2cba906890c3617e830c86030bd4754416b861241da0b4c77b0e25056617f816881130564044415382a602220afc15f0111043e087808881bb0374044416582ca0222063c0c7011102f605e808882d30c0404440c381860222053c0a70111006e00d8168803300640b54a1d803205a20b6c01902d9044e00c8112822b006408a49dd94a628ec50e8a9e8d1f292c1bc8f668b0f28dc1248a4089574b541e685fd15150f563d687b10b0e2ea42c283d506a20d3c66e920d242e46744848809095515b66848fbc895744845b143d59752161c3d8800d02220f54212903903da43d46a243d589562ea408592e1244e04442c3810b0b5616143d8856f0ada201498c91350f02172c5168a3b145628f417283d51ef515b65d4842b22b6172c5168a3b078e0dc4403856d14821b2c5d744ab9752042c9708e010b5a16ac08885850b0e1ec451f8a6d0956035c54982e51ed60dbc1e38315112a2264455895d13ba10041a59217073a15a412b81f30096135c34784d093bb20144038e33231112ae0068337084a27742554e01982e062a6a7c259086a0b24868464b8b6e16d4325864921a10ece05087410e3a2b6c56886cb1a9e38043e2894f12a224d44148a590d0e0b6c44d87591caa157477f84011c923a341d94e338f061e047194eff9caa18dc6174e8d8eb2353c3a080a112e636043c58ba89c931d0456d8d091c0211040e086370cbe0ab454a93e714de1efc62d82f525b208445d44e0186f629626e2c3231751353e3a080a123b52e565608a850bfa0b8c1ac8b949a57187453c4d29860a1eca5dfca6505622a2a078c7f11b324a3a050c4cd01421d0405d880901e21edc684871d177e2b4455f8a591caa4aa43678ce30d0e24bc5c788fd0fe62acc2008dc517512efe26680bb01e21c745df8a6514d23914522900312be24d45964bbf899a028405d87410e3a2efc82686ef1a521edc8528ab914a646cc51d900301ae0dcc4ae8ce91132166c230869903ea236a694c6ef209a1edc05d8d0902de1d0438e82b11a9e305c1ab8d290d9e293c5be8a2b0bfa257406b83dd19d2226418d8dd50b3534a63b1904d160e0f747bb895d12ae34ac69489f7130626fc5278a2b19d22e3c2fe80d70b3622bc3f98513082638426a7c56f0ae6338c5454bbfa926013426680a1017603c43db8d090e3a353c700900312ae2e3c72482b10ec62efc47e8a49149a062c6714e49953e28ec0e78c85204d353e38e8d4f099938065278bbf1571353ea4985c9153e2efc52544cd81421d0405d880901e21edc684816f0e3a29c470084cd15822b7c2fe8a7115be1f544b0882912be24d45698a5b0d9e289c4f7889b07ba3ddc1b682db085e14f43b38d4f2332110a700c0bb15821d0438e8cf5a09a290c56f85fd0faa0f742c5caf312b913265278e49157102863a080bb101203c438e80a107d3524c2648f3d07d229c45608a5b150a0d6c7e743e99e7a0fa453c8a5d148e42247e743e9a902162c722876305c6277c50b89a314a646cc1f4458ba90249e48d98eff00850286404874101e202ec38e80a10993132410dc21b15bd132663f84c90b1649a263fd0db14b9162e3b1840f20f6291a264c9ef1366289c5698a711582296c54284cd0bfa1b3c17187c7081a3ddc205908d01a61d9470040a18e8203c440480bb0e3a3cf40508e8d1f822b0452d8a850bfa520421740a18e8203c44048f3d0e3a02ec2648c7f08e60c1434886ef0f6e34dc05087b306ae022467a8273078a162a63fc74101e22024684871d017613243db86ef1bce1a640f581e918fe3cf47a78d370f660d5c67a83c51e6e34ea67ac7d712ae25845c788291e2e26da63fc40118fe33d27a7c71d0e8202ec2648f3d1d1a3f0454294811e99132699f83811f1a339c3eb84c92366255c3b19074967329f45298f65151d26060e08442822f3fd408b40f1901203c23c5c21106462cd491d82428d132ce45434581842207ca078c58105ee03c41c293c7145103c62c082f70e8617740258fd50f6e02ec3a28d090e821c743408ff301e2100467a8c9104e21e2c0aa801325921a44344905723d630e44c08c698c3a103c53b498193021d8c634933881e33a3456f8ad3150a2b0452d8a43156a03c41138d7b0bfa0d0475387d49d1b26043b187f318d3259c4b58bab126a2cb45beca592006293a4c0cad114fa46cc84390c291371b3c47641838306072c5be468185ee))) (q (q (ReplayFast.packedGroup 6 0x347420e83e9161509e6405827887d32f34699427987d207ac37985af101209e415e8ce7255225ec5658a711ada296a4bdc2b119d909e640483e903d61bcc2d78247009a1b044bd8e9113aa225c08482792902103c4db91c319be388c53349b7a61245a47f684a519761afc1708619136d09e653d8a4714ba1cc413c49d59012091c0f583e90de616bc4bd8e910d822f6453d873113a93a46404824703d60fa437985af12f62b2c5388e518f1e296a5ecc3571012091c0f583e90de616bc4bd811d17b2470c728840f19be388e74f8a4497b30d5c98487b3094a0b842d885b50c3218e48b486bf136f0874636497b95be29bc5419309094a16c471185b487d307ac123880910161f3c81283e912f62b7c4db939a92f7202408e824703d6202c3e7902507d22f647288bc106ae25ec74889d492f726dc4bd4e9185523a444db8a689d3f20845354e9197b2337e1718cde9ca30d5c56589cd14ce2b2432c8cdf881e3a7c5834bd9936e47949948f3d0e6225ec5288f23158526de071930887d30d5c15e8cf319ce4aa47c683e91f0a1cc48e543e992ba25845d5889910522f645cf89b683d7337c81283e901c6091c2f48b6303d61eca1f4c80b1012007c1f4871d1d22422a66fc04d048e202c3e6889701d6042c5bd404394d22974a40804296f720243748f3d048e007c1f490851a52335c22282e116f639445384b7b9012007c66f8a5b15820f7484485fd0fb23a9c5bd4f3d84363cf266fc73719bd39465348a4514ba52047c94cdf803e337c52389ff1316271c53c83dd211217f47d18c0b01b2034c7284cdf803e103c66f8e671e4646ca845c471286e42b497a872114aa3c8c5665085857a4cfc9c792a8912f225c2d94e498e4239227e9c7671fa541fe2fe8a78a0ef0f141e983bb057941d606387b2a0d31ee45ae89c91c5a02f489f8fdc9f4f1ee417c8de49f070de46f14dd38e4224822f5cad10fa22b348d98caa857328146e98093011e08dc2f582b91a45374e6e98a04892312442d34ced94ce1cc46768f849a1f29948078fa699db25745ea8a67148a1b647c1896110522914676903114b933b64b08829072a1fb48f28a450b5e3e344308d0e934b0af43f692a9262e1cc47c282bd262e0ac45318a450db227ec4e1895712c22e3c45588291daa3e34676840905b634543b4843b087e210457e90e502c22694431888d073e0e840e480592151418e6278c97992e23f24eac11d0712291c13c89d4a0bb2a74525827914c1415e31c905c9d47104c7514e858c6a3a124a2c2ed12891c9e397872718e1414682881b3143941469ad81b30035300e8018a789333400c55d477598061dd44cc4ff5a0c60d321afc35f05c6107219ac40f06693e6e31184130fe928c61be8a309bab28c415e85cb152511f61ee824886c7127c3d68d38860f17f4a1d42bd9f36202c54a82bd1baa42143ea895d11320d8c1838a7308fa3fd451886ed1452297c84588da9feb0e1c4e24dd590162a5423e830714e6413451883630dda0af460b8a2906ae297c7c6921101ae25747d18ce911321ea42cd84c39baa236a0b8c0bb02b605c434a447d950e130c1838a7306c616bc96e43079fea0cdc4048ce7152e0d8c1838a4905b60d843768a870dd22a3423586c1057a280c4e5943b1ff642144ae895f12ae25843d390c318ce24d45c78829083a32f47b781790b922d6a183c47d066e0af41b1880b152a0c1c4048a9719ce41443db9057093e39cc83f86bb0eb22ea493c871d1299415e23e9056a0a328c41b184d521d10c1e183847da0ee3fd452482bd131e280c4e58cf908f93eee20681c5088106e61c282f504720d345ba81b9022913ae37288ec88d31bb42c1907e857b0d8c15e87b908d20ee44058a31152a17f4545900f0b7e2a22261c5c9146111a61b182bd25be1ee44058a950bfa2a2c2c1862d0b6212948098d30857b0d8c15e86e9151a292452f878f1fe90af652f8363131e280c4e584691f762a24404880b01c62a5c54a85fd15162f8c07584c314e6339c1ac82bd0515130e1b1810f022208e435c84c30eb245a42754fbba0d211a61b1880b152a17f4545900f151211a47dd9462978b18945e2500f893e160c31685b09f773e6c81244698bfa2a2c0068a9714be0d8c4c78a03139629cc67383d1043a1ae43ac87f31f7629221b1c01f151641d486d8a3120a2403c3778a8f10122a5c3b18469145229cc673940706c625a46338c63149243d636790e1966e1e9c637446990122a5c547876321b628c44c78a0314be035c1b7880b152a3e3460e8a49057631dc7d1895d12c21b3c16d8f7708221e9c63188291e42438c39b84690d49436e524900f20a2413453986ef151e202454b8f2320ef25dc52f500f803e2a2c80790758bfa3fd2807c01f151641dc8079075078a09247fa5075a0ea41dc17a8385150e41440b582111fbe1724518810b25b9403e23e8957171e257440c907505ea0e14543801f151641443db8a8f0ec63b7c3f98a8908022eec180900f1462292483dc1f5179141de83a801f15162a3c52f880b152a3e3460e895d12ae258444c8b8f105243ac5188a49009a202416d836d152e110c76f81c1190a2a2283ad05714920b6c5398361151e089c54386d3023a007c545898f1406272c404880b152e339c54a87631e820e9c8718d1305de0bb40328ae5106a) (ReplayFast.packedGroup 6 0x2eac5c7806515ca14a40778a0d293903be31180ef1576372c3794c539e161d7453f876b0ed2202c56b87ed0c824cb41bc82db0eb23eec8188f211f320af4a4e82cd0e6e18142aa90c30b9218745508aaf1ce613525bdc37905b622fc5088fbb15f925ee3ae87ed0c82202c56b87690ed6390c5bd85fd15760b3415e93e505ca035c1b78c1b20662f9445e897a96f71fb43208e4301ae1d744058ad71436269c4f18f0b028e1d645bd837325820f7400b878f12ba3e8c53f8e2119d21ea43db8cbf0b3608e46f44b7b8eba295208fc9611032319c4148c550682047c2204a0d87be3ada4ccc413038a45e24bdc7950e6e1ce471d8f21038a52722aac75d1575051e4058147001a28343ae8bd90dd2051c0068b7b15b20b3415e8999147a155456b800d15b209e43dc897a93331724550414797b21ba45bd86c11012051c9c48bd90dd2202463286c116f6051c8e1875d14b62b044cc880918a62a9a4ccc5fd120d051e4048c6523862b5c52a8abb15b21da43b5899910122b64550895d12be255c5998935171e2314476856318c219ec3418201028e180c7cd949c828f19943d28a1b134e278c7cd949d103e2bf446e8e3f09ce051c2ec4c6189722a82629c66312ba257c59989350cf612e4476439987322b4a5eccbd91e1635da5ecc80907312eee54f875b15412dee3768f0b16f6202456c4b7b8dda3c2c3ad8d7696472b443ad8ad6941b0e6456986e918ca1bb45068aa715be2b6459085fd16762b044af82cd26a528361cc8ad30dd21bb4360806b1b21275672a8ad0934329fc6418a7c930716142d885b50c723fe23d5c6e90d25049e3dc8d3120260bec27e84a5024e1eaa4bec4650cfd1dc63ae8fe68df73e6c42087710df525d685385d90baa053c3108db48c3f186c30f8844926f1fb404a861d19ce36a46a5490f8ed2188466848978f720ee2046c2f501191e2e24f878a8fc301c43a5904e8f172c143758b22895f38bc08484af0b611c5e4038a6e8de70b3415e45af871616bc51690f1020227122d7c38b0b5e1af460b8a608d7b172451645af94d229745228a672732428a021ca69148a1fb4367804287ef0f741fb86f31a990fde34e83dd06122aec52a8a1b13c616bc124836d0f1e10bc16d86cf12be255c4b08baf0d7a24d45c7882915aa31843db81c1033a1c5c1cc93af165a1e846b482bb0c3a22bc73a87370aba1864557884111c2197c2b284b307ed1c5e2d78a5506da0f743678baf10122b52379c95d17aa43e44af891f12ae1c843348e491b2a260c4fb89bf149e425c52b84e109c61bcc4048a5a8de72e3c6b4884d1f360ba41738afe8b5f399c2fe8e4915750fde405824704f2193c2d980eb07ee0e2c5bd8d3687ef091c32785b1101616bc29883f7207a26822d7c80b00e201b450686168adb0aa43c78a5287fb2b7c7288aca874f3e8456b427984f225dc360880b071220241d38fff2362013400f856d057a16bc673933f070211ec05086f3112e0ff41088213282e01cc279878b0eb21d8c38b8a5314fa0f3412b93488f170e04a03896712da2eac41483cd18ee0924733903114f10ff613c880b074e3ffc8d8801f009a15b415e88090b5e339c99f838112ee1b0423d80a107fa0e24379832d0d36404c94f8af508a646f42d886350f210ff61e283fd0426382414a929f0e2e1d6463b8e67236625f483f46f38f6216145d48211065a490475245af8712042c5dd903704b23d1a2b6cfff003e25dc360880b0712202417b856d02162eec2119037190a41047ef8401143a07b40e08fbf078a16bc56f8ad126762b5a2d7d3af1e164c1463b896d1cce20a416d843e8adb007c2b6847b08e115b617b8cd717520844139878b1b4615b43c8447ba86e3c2c1f48e6723660b6c2fe8a7915764da44878cda87d30fa45238a7d14fe4bd47fe892087d3103c785930524f225a43908c6718c62b346538a54874f09e44bb86c1101620241f482cd0de616bc357847b074e01ac6298ac08d5f16bc4bb8809126e1dfc3be86af12ea004a1d3c6f30b5e09e44bb83e90d8204744ea873110120b341d38e670bfa30e44108abb126e1d643f043a78e620b3440487d512ba257c5998935074e29d45238cff189e1d6449b43a78faa255c5c78809081e49e47d68759126e295455d8a1b13c60b6c1b083a6926f21545d48273126e2cd24eac2cd05ee0e2408e88091426276c2e28a5114f62adc1b085fd074e1f54124871d17fe0f147b9832d01163c62379c2790de625da4dbcadf15962b4c0358ac10cc219562fe8ffa87d309e44bb86f3057a202c40485af07d22b7c5658a852706296a1f4c27912ee0e2440485af19ce013440582bd0d8204742ce83e90caa29ec53a8a471a4227fc4e38a8305b650fc398846b1fde25744ab89610ed21dac59988ab105219ec21f87a702c20e7a32ac36114a2292c4c189f7137e2964669943f231611ac84d90b712ba06943b4876b16662bf4314912d0cf50fa62d782bd101620241f485c5159229ec6d68db1117e2ffc633865487d30fa416d8a59148e50fc4ae895718ce2e3c32a906687d3339c08e859d07d20f3469083cb13d6288c500865518ce22fc4b48441179a3b547ad8e7c8cab0bac7b78dcb043a03ac6b88897027619540e685b70d5e43421f4c43b117e22f445d8c67175622b45c7943f13d6288c54182eb1b96)) (q (ReplayFast.packedGroup 6 0x12644e283570eb21dfc00981cd0bbe0b342628d288bbf05042c5c2bd25520f344f244c58b1a02f46f390cb098a04d20f7c7b71b4e1aec6e18d2303de25348368de4899b17ac3778e97093e3f2c3be9174895b202c2f584698dde1edc050801f07fb1a54349899d08ee11cc5c543a18f4222bc6b486fb0a2e3b8a16bc2d707b207fc499889906350cc6367896912d6318c49a911d05ae2c9a14bcdff0e8226743498fcd0e3109866ff8741266e1a4c329847708e6024c0338b8a83d716245ae419185ea12b4809414183222b2c3db8141154e177c13c9298832325ec0a0873103d6064494c41b9870a0bd40dc906883230af40a08aa704c209e43dc8101032225748174261828217920f5c141154e19d413081eb252d09863e88141154e296c37282cd136d07ae553873103d60b3456085fd0faa25742e481910d5e290a0e1c109174905062668acb10162b7c398846915a6296c36484b31366050459d8be112be24c414b878c828311a456984cd10160ff453889ef1366289c52d84b315962b7c0f586f902820bdc08087310d9219845e38e630cf607d423081c30fae0f1419687cd07123f1c7c7942483870bdc52d82db15be1cc40f58ad30d92289c4d989ef12be258449a8829189e1e8c14b87590ece144c2b288e111c6210441b819702de070c1f08443087e0d5c1bc836108020cc45218a85142a2cd406e823f003e006c186414185b61cc43648661057a0f347c2915f212225744af89570eca2ccc49a88ab178e398c33d87a303f2144c2b288e111c6222c420883704c2101c0a083a0899b1bbc3db846910162b7c0f584cd0d261a5423b801f03ea2b042fe858b267e2e5453882110bba3fcc58c458b8dde28a48268a7114860f742c58c1c88d311a440583fd14e2225c26a8b1888d3296c16d81eb0dda202c56f8e9906ae11a45388a29150a2bcc38e87431b620af47ea82f70d02205438681331f3d2bce98e8a430f6e1bb434a82111b4e127c82a446990162b7c1ee8bd9209a290c579895d049211a45604bd98dda202c56f83dd1d320d5c3db8a5b05b62a145ec82e3057a339c6d88efd17d12f660f586ed10162b7c52d8a8506b60c241fe87b71d320e2c1668ac1172a17f40fa87c70d2a1a640658f4d1a1211cc6d381cf1a521314061813497171c5438c855309fd27962048cb5056225b452288291bc50aee2fe861d057525d664b87a092031aec0f690d2902b0eec67e8f19058a1ae2379c3bb0846108400945eb8bd625d42f581eb028e413437992f513ca29e2379c1eb0bd6051c82686ef0f6e0aac1dc8e990de62404390881513cb0b3485b82bc902b1c8440a8fc08557007c23d82ab157125d63db8abf003e0b341dc92a8920329fc9968a6b168a295240ac40f252603f43f945eb83d6205498e85eb0e4217f46558957171e3dc4480904d07d124060f581470b9e41343778e990de63f0472b8a4d1416265c4e98cf88bd74c740f588150ae6051c2e7904d0dde12cc98a89af13d6288c53782e304360d643f98c6b12d2259c4b6821d1132319c70d884f1756231c76588291f6e384c61286710bd62d5479c8ab305463ec407a82b110223b344ba484988e217f41f44815828e413456b85fd265a31dc1ee931d14d51bce24f8c7309ee04bc0d3890883d7202c379895f126a2b640a38adf0e4207ac4f28a5a83d72a9c0f58ab5109229c456f86f312c220a44ae8c6711322b641ee8af31486296c1fe82db06da49d4826844317160b8c7d88177102a24024f2c6e5189d07ae56c8adf0e42212453886f312c220a44ae8b3313ca2b040c88aa703d62f6456586ef19ea49d452d9437172a1e2c8188e97093e038c7e581f517520af474d86bb1e0a35125ecc84b14b507ae56f8a7114860f74579419194e212cc0c887b703d6177a4f2ca711132007c166900f057a423c55383d303221edc0f5929a90931bcc4af893515b2051c52d8849290a2b2a424c14715b21bcc4af893514b62124553880b0dca2b7c3908c4e90931bbc52d86f312ba318c56c884915a6420c5148a8490934c740258a430dde31cc82a446988d24152379c97b15b21c843e886f2828f03bc4048ad9134e1f4439081470de727947b44147901203bc52d89611052202407786f30eb2051c5ec8ad90ec21d7c4d38c4918a629c455a836120620af41668ac10bfa1ae410e8c6115963ffc4244c6185b6257c49a895d10321c8440485bb0cc61b643568aa70f463154230855d008a1362629c809156a1c8451389ef25260f74171835912ba3a846338fb115fa20564d989ef1a4a20544274c49901203bc54289a715b21bcc0a38c49145229c24f2d3530bfa2792624c8090fa24a4c1ee895d189212cc1fe927515e6290a624c8092531269e077880912f7202c56f41238d32079c09146f397b21bcc74c814717b21bcc07787591d2e1f3c3da810110122b645538adf03223cd2379c809028e2f643ac8bed01de179440583890eb22f6474b80ef101229c41fe87b703d519068188c490fb514a641d90a710be053c2ec40ef81de1d744058ad71e161fb452a85290c823a643c78c648c831d744058ad701de14a4184935d059a15542fe8a55070e4cb421745298fda051c0808e271c8503be3ae8a55028e25ec514875d0fda19041bc880b15ae286c4d389e30ed21dac53f932d16f6319c62988bd1176) (ReplayFast.packedGroup 6 0x8f426d8271090105c6207809481fb0334016889709aa1bb4514814123c603f40b880df8fe2037c3f9417192ce25ac5d5893502a61cc468f8b7c82a728e42df8aaa81fb05048f18d7b059a0af4673940712ce25b45d58829287e0f341cb40cd805a12cc0a0801f019a03f43f8896912ce25ac6318bab118e24d40a989af13d6288c52c8ac9157e2b4475c8cb705b6313c0b887a10e661cd429c856511c2238c42088370bfe050c1bb415380ca2b940a98a13156e2b0c528899f0b8a42742fe86cf21c61e8476485d481fb1d744ea8763214a46cc5298ab91346285c4ef8ac30e6203f40a94171a3da1ddc2088d10819b18640168141003e12cc0b892ed0306072c8d98a531572268c50b89df15861b6431186210e62054c4ae895f12ae33a449a88c5189e23b43b5884115fa23842b2846d0a1639bc85280cc839700b40a0801f0ec60aa455b8a510bfa1b3c0e59329081e0d8411387f31e8225a43d38c631845072e97982bd003e1ee41c2834519e2339450a84011f1649e41e28f8f2385060e976802d02821ee4568939b070a0d140c182bd19e2012c81a8ce51c0628542009327140215a424d8f8f09a23ef42978fd483070e1456487b902820e542048ca31402120c2d885b7021604446728d4f142905c631885d3210e18741548abe82a70aa439891b30fa903f67768957118a03962eb87310faa255c5c7895d19d21fc43fa8e590ed2068c57e88d9019a143423284e6819b1ab42cd80ab1c7d029e6799394805b1bbc1dc8015005a305c1c580a721e611a2053c80b005a00541dc886100961bbc259814101de054c00f80a7019a26bc4f58a2314b22afc5208ad715a20b6c2b980d70d9e0b5c07e8c6301ca495c88e85ff0bf6120c41a84d70df6157465c40fd94b21b3c16d8a2313d624cc4b483a10d0d03966748c630b36228c92b40cd90c2039406683f7157103961fb8acc819b17f465589611052255c4628b8f12be24d44ae88990e4215cc1ee83f7239a294c51d89a313be0b6c2178e9511b603344cc8f210f3e10440ff88ff0a51029e5378a4514ca42b45358a692006349c490402d87720054430880b0dde1edc0a0802d01de029c16691e301ca298c53290ad14d63dc407cc0fd2005039607280f912ae2e3c2df88fd146d03e61ee929304922aea072c647155228d41ee824912ba226426181ee814f0504077858a805b00b400a83b910161bbc3db80a7003e0b3405d817107f24fd430880e50b122674107933708ee1c5403985ed0bc21dfc0ca81cb1cd5029e00a880b0282029c15e92a925460ac453285fd1e6d029e405802d066e0ee400a86ef0f6e050467182fd0b1a0ff46f3871d0142342423084730112029c061830d1cd6065c21183c3077a1c341e2818d1b8606fc24186191f86191c0c187f11cb2478c3eb895d11de07bc4f98a350b4e1da407c41ef99d2035c2df8f570b35060e4b38bab0fae50c42c3402d802a0ee41c58c16802b0ee4025880b0dde05045148d7b002a03bc016801f059a054c15e8ce7196a25a44b3896d18ce2eac41481830bc62a0a0c1c3cd1a9a10ec16d8a54805b050400a86ef101628a41dc804b005a054c42482ab08e1054e3778c72805b202c1dc91e30dde28a40a0801501de12cc01680df0fe6259c4b58bab126a054c5278aa913362aec312872105b63c7c3cf41538c3a17f46558aae81bf31a461c402d802a050440583b90dde28a46a58967175600b406d8e670bf225b4414896b126a012c0778d7b05b61c846a68b2d18061e7c1e284ab2366103c2ae844109ae070424e865f0c9a44040db808f077e3abc79c40db8bfa2aea016ccab24bd0056377880b14520e040c883b91af6012c3db814101b6339c06f82110d2a0dac38e80151cd602440a986bb1b8607bc01685b7043a1d640758c2b1506291c69091611805054e37787b704221a5400a849f1f4d037e377880b1452036c67382bd0772012c0c18381182e06446bd87b7028207ac6d38499093e127485f85dd01be0ccc2668213027e01cc0a980130efe04cc65f8715043a1c7443a8327157e2a0c1758b2e864f35ec6198d2b2135037e19380df1a121a52266c04b0306064426645dd8f6e05041e283211c321a6434a84c10e3a34240c6865f0c323164a188756899b0ccc109933700e6369432b865d0329036e37783b90096060c4058a2907021edc0a088550ade3f543408da71fe6126405380bd018e036a0c1c56b08ee136206dc1911af60c247ea8a19102a4fc41de8073047a10040c1816f213e06543ac870d0bf2184423091e30fe625b4414935712d233a493c8f990e6e166c012881d10a2036c2df8125098b227c52644ad8b7e2aa21c0c0a10dde1edc34a869304260844256847700e611cc6f583811faa022464843818772202c05086ef0f6e1a543498213042212b402583810e2a155c6fc44ad803e194c9d14381857a007c0a082571c6e430450a8d7b07020f342568a531cce1d8c97944ad85b63f6c9e18e3c8773202c37787b70bd612b41dc80a1003e1a54349847708e617745c5933700ce024c32944ad901617ac37784ad098a15a40d38103093a1df42ad44c58f6e12b4826880b099a17ac37784c5197e048c0a085df057a4aa46798ce705620f345228d1714b9177e3db82cd1bda194c7c4823c898b12b4377904d101617ac26687b703de)))) (q (q (q (ReplayFast.packedGroup 6 0x1b643728a13002a281a14bc1191012289c3dc808b052e288c1b491cd26ae0f141e68401081e280c4ff808d204a02e46484119852e288c04d807900ee01d4029804f013a014408c8c710e621b643d18297144627ec028805300ea01dc03c804f023231c436c87310999046625f8297144627ec045809b013204641e283b9143e1edc34a871d0fae0db47f143b993f6022c28541ff83fe276208cc9fb01160ee408c8a1f0a170dd437189d90b16253c10e89350a521ae208cc4bf052e288c4fd808b013602743db850b0d2a1d6438e879f023224c22c5c09b012e0dd4435450b897e022c3db869501763c7438d43b9897e27ec14b8a230116026c04c81330b161ae40f6823d07ba0db422188bd06d20ee437186e51406287c503850b17e600b22c5c4bf13f6022c04d809d0eb21c3434a87b7143e0dd43718b8913b1142e35b850b1a1202240aa84a30025142e34b871308a6148c0b290be899b3c9c49944bf933a07d414b8a2313f6022c04d809701320f741b684bf0886287c45f88bd103222640ba824b207e0c4c501821d13fe0b8435c80e70d761bcc6868f3a897f0dd4255c6e307531f145bf8e2a852f12ac50987bb01161d0414b803f04c22cac45942619bfe0ea43dd87410d264cdc130929e87531eec975860e852f022c2558a130f761d043498dff13f60a5c4ce85cf1ad61c5438c8d930efe148c00180131406182c3198cb107524712255c4a90a150da6045809b012e22fc4608819126a0da2254c6d90116026c04b837b15da253c49a8bb506d33b5c5ce8252811701e403b807500a6013c02886c1095231c404584bf143e0da43de84cd13f50da6028805300ea01dc03c804f095231c404584bf143e1eb4360809b013a288c2c589fb09561cc43d18933016e16f45ea8a0b1d7e38c41b489fe8957022c028805300ea01dc03c804f095231c425f84ab143d162e028805300ea01dc03c804f095231c404584bf143e1b04266c3751da62ed44a78ebe897f1b0404d8097013a040437687b50406281c511873108d63814485890d17c2209c4448931097e093c3ce84831e89022e04584cd0a17202c50f44cd86f61332045ca23099a022c1bd8a1e81170144029807500ee01e402784a918e21334360809b013a1cc43d189311756022c1b689fa81171f5c1e2835706f20d847c289f313fe280c0b58e01059a022c62844cd80a2014c03a807700f2013c2548c710d82026c04c809d099a287c285880b14461cc440481410f4624cc498893910322eac4148e2b0fae11040fa83c5081e30fc4ff450b899a287c028805300ea01dc03c804f095231c43608cd5103224cc28585879016288a294c7591dad142e04d809d1df11336285894f176a1332286c11122d1142e028805300ea01dc03c804f09523afc63844d5894a1afc2d88f170b691336360809b012e094c10e84a919aa1f0c2de8a0b1ae202dc2e38a07093e3f2c7ac86be89871bac255c5c7140d12a63758a070dd2171c50f44498f662ea422d84a90a9e26c4798441993ae23f44e9441784261efc34a43a381660dd4893428f851e180c300883c851f1f643ea83e10e7620f20f2c1412479032608780c881672eac1dc8175074626ac1478ebd111621640318add09560f4c3ec902f115a2f94172800301660c642c880d3082e23240f2839e874712ac1d140b3804e2eac817873107a61f6428e8f971a9a0ee445682e5103a20f4193885f10e6224c4648209098602cc20c43a38746009c5d5902f0e620f4c3ec851d1f2e35341dc88ad17ca0b940318ebd107a216444588730986105c18a83750412001420cc1d72685105e5d5806307a61f6481788ad05ca164406988c902a2068c22443a387a62f941848db319d5079620b841903ca0e8a224cdc1241211240f244ab97560f4c124428f877222b45f28bab07a60b9481787d90a3a12ac1b888d516e20c546ab828f103a20f442f88931a9a130c05584cd04920542266c07b080e3bec6e044c387a60b941cf9323055e3bea255cbab07a605d43ec800d1ddd12062fe8ab688e3198455543a193ce26ac57f4327851e459c1d04175864e05d45d583d310120924560432782ea0c9a234c1a72201112603d815083970f4c172831513a237d20bacbab183a22b4204920902ea2c1c28e8dc105ca39941dc8be507a6072c01280ab107a20d444988591d1216440a8807b03ca23220e5c31506320db401381d7107a2c240e543f99012289a1fbcd53117d0ee65d58c9d0bfa0ac46c943a18cee27c21cbcba91c610e063e4859a86d70bd481b89a91bc10d16197832b0f7e085a193c00d02810b5ea0b8be285573dcc009420f8f6231d45d441ff970e1e8a0f7c66705e221320e5c8730411060e331883d1072224c40b84491fce1c1c3b0825e82a7042c1aa8d1b0476004c5d49056823f32d45a78bc881fb358ca1d40cd819a1ee4016889709aa012c3768a290322050407e875901de1ae408f82cd03d610c45ae8117046e44cc73583fb0bda179c26c865d037d047e0a080fd0ed21dac0778759019a00b444b84d50dda28a425991e30c8e1ae410e8d7b023e060c4b3896b175624d40a9873120062df44cd8ec30f19047e55589971416274c5268a35155229dc39882db0db2103c801811f16f5060e35c81cb0c3a060c3988cca839716fc51b41838c3a17f449b8d8d1dda) (ReplayFast.packedGroup 6 0x16f44f383a90b4e23cc5a186ab10121d8c4f743f7900e27aa1dcceeb0d3a007a1d4c61d03cf20240a040bf8dd6127c5f683630d76133c34c81e70a9a2ea405f43a385da518212cc259086a0b2478043698eda522c2258700852f09cc135815f02aa13cc0394263811e02443798f1884a742fc4f0424f9dd22aca0ffca77032316ec53a411981be2c2424040df84c61f5204ec0df059a501a04dc69908a62d8a04cce612349025e7a788be81172ea424f84ae80f31b2c3ad8f3280ef1eb45d481e70d2901d636a871f1e65014e0758bda80a30224039404f840e19fa00ac9f70116287c1bd809700ea01dc0288079009e014c00a8df30116287c36887631dae2f5c4994097944e01d403b805100f2013c02980151be6022c50f86d10136027408c8a23012e27ec1ba858b074607fc577821d044e280c50d894f13fe109417e89350f421e8c1aa87590e3a1c5438982ad04e215447f240978612022c50f8119144601d403b805100f2013c02980151be61b4404d8097013202741bd8aef0752253c4a88935176a20a44768253239a11043988221044e0f34105841f116a21b208cc807144d022e2c3808b141601d403b805100f2013c02980151be61b3c03a807700a201e402780531be6026c04e8809144e1d8c4ba801f141d022e045810113f601d403b805100f2013c02980151be61b3c04d8097023220640c88809144e1d8c1548ed7142624bc60b8b8f04f21fcc4f98401081e0de44ff938b04a5064604589fb00ea01dc0288079009e014c00a8df30d9e026c04b8357070a094c11389fe823301d403b805100f2013c02980151be61b3c04d809d12661e843b183f881170644503811914261edc12782790115093e0c88a070b9227ca0c8c11914261bbc03a807700a201e40278053002a37cc367819103ea093c49c8829182e0d5c1ee91cc849f1edc04d809d19421e8a0c8c11914261bbc3db830900ea01dc0288079009e014c00a8df30d9e026c04e84bf103224cc3d187a10e3a051c3b18a27001a0ff208cc07500ee014403c804f00a600546f986cf01360274101873102322f1a0b5c2f7187e28540f3823f01260afc379408b8b76282a00ac08b143e161c00a819113f6014403c805300ee013c03a949d0e4205aa045c19113f6093c04587b10f5e014403c805300ee013c03a8015293a026c04b809d0dc60a5c7a484ab129e25440fa8935176a20a43d187a104a6473438e8759043a0f1c34d86bf1406114c6944191849e022c00a82f705ea280c4ff83690322287c44b8a07028e1b9404d809908063b5c66684408323022c17a89ff05ee280c127809b0132064420183f708810da61b48a23101602da1b4c05100f2014c03b804f00ea0054a4e809b013a0ee40a3872106d21e7a1dcc24f00a201e40298077009e01d400a949d03fe287a0c8c08b0d821b9c0c88a0686d3022c17b8a0305ea27fc4f990131266319c61a8a0b094a260a127c08b06da27ec17a836113fd04665f08d42811704641278a1f011607d4028805300ea01dc03c804f18e21b741b4424f80a2014c03a807700f2013c08c8015293a093c3da810114461c9c0b5424f802a0144029807500ee01e4027811918e2022c0fa824f0db2014403c805300ee013c03a949d0136027471588191266051c38f879c849f014403c805300ee013c03a8015293a04646388663011607d404d809d137a1b040a3871f1da21e7208cc08b03ea005408c824f140e12a450f86e9028e1b941dc84bf937a38aa254c24f140e1b9c04581f506d30dec1d4424f81160da40fa824f0672287a127c6eb0dc6026c04b86bb0d6e08743ac824f07734f7476b4369893e282c19c85bd143d0ce6404802c82331edc3dd87bf143e288c1b489fa8117022c4fd8119143e0ce4511836980a201e40298077009e01d400a949d06ea07fe04d809d0dc61c840ff43398232287c04589fb06ea0ce4360805100f2014c03b804f00ea0054a4e84c3052d0ce61ba805100f2014c03b804f00ea0054a4e86e3052e1eec1b4429780f201dc03a8053009e01446388ed317e2212a08cc587011627ec028807900a601dc0278075002a527408c816b87ba0db476791cc823301e403b807500a6013c38e87270dd2392a045c08b143e04644f980150f720a5c49c882906f247349ab83c502d627fc20783f8852f014403c805300ee013c03a949d028e026c04e879f1dae1c7438f86c10d2a284a08cc0150116287c3dc805100f2014c03b804f00ea527404d809d0712271450381470dca1e844998b331642284c3748bf881170dec3e1805100f2014c03b804f00ea0054a4e809b012e04642e38a070116288c14b8c710dba198c75f8949129e25445da882904a602dc10e85c7140e16f4505809b013240dc4ff900f141e15cc464833908810a5e3de80b70dd6038401f88568117171c50385bd141600548078a0f0bfa022c3df86eb06d1022e028807900a601dc0278075011631c208cc6e3002a046451187bd06660f141fb91cc8233014403c805300ee013c03a949d0f8a25245f08bab02320ccc1e28d4c8233014403c805300ee013c03a949d0f7e31c45ff8d890b2a241a045cbff0dba322a00ac08b0232005450f837b052e284c3df83698136027437184ab13b207d44a78695126a1d4214bc0150952287a00ac1190f72022c40489bd052e)) (q (ReplayFast.packedGroup 6 0x1d643b18ab90dd23ffc35c902514ca087453c8c3907a1089645c87b711b6318c4798ab9099241341c38a9b04f22aa424486ab043a0894200933103e108964058abf149e0b6c4798ab911b6318c45c84c9209a2a6c3db82791552133487184890d56089410e87a70f4a494c759811d13361fcc4b5896d126a20a43d08c4f1f6a10ec22081790a2e158453283c502c214a45ba808d0bbe03ac06580b491e722e4527880b157e1edc3748fff204a299453c8c391689236e4058a4f05b62afc499895d12d21e846278e9d0a2e202c55f899b0fe623fc1c748d58a8e00ba264cab90ec6293c3678a791872089c26483a387461fca45cca370fda00b42e48a9a916b267485548b189424e8a452c5d310f608ba415c82b1bb9221e4438a6090eb21d43c0884891470f347ed488990921ffc400855a90eb30f421a48738b0e248c39f486b8ec6418a430c4012915215621288b917e521466b98aaa909310ac71a48478b4e3b8a422cc050d25210e8508a70908319a43b193bf0fe225a44b38c6312361a9429f8d94906f1d6438a81b5828e20da041c1b5030e0eac041483f95c2322a41ecbff0fa920ee1c6813690732b7456586c515a520de3ae8ad4906b1d9c840482b90f6174a413cb370a1511c62388aac814f029c15e481f96d62c5487045c38bbe14a20bfc5a70a5100f6a499145081e1d8c0bf8a4d044e0d8401e417f82fe1d8c11383611a264424864896918ce318c87a43a392d21e9c489428f949a28ac2e18a4a806b00d41d14015802a0a3a1d0c01507410c9e00a83268307005401a8182866b00d400a8334866300d400a83308c3f00d400a861e903b00d400a8f7e903700d400a8fd2902f005401a8eaa87a300d400a83d0902700544aa4811802a356a185c035002a0c2a407c01513f1200e00a8a108a3700d400a851a8f9b00d400a8a208f9300d400a8eda8f6b005401a89288f3b005401a8c7c8edb00d400a8f52802f00d400a8016843f005401a821e82c300d400a81608eaf005440143c9806a0f223a8c015006a2d6a393c035002a22c237dc01524951bbe00a8b008da700d400a8e108d9300d46fb46af806a00549e84629802a00d4314438f806a00541c746ad806a00546df428b802a00d41454681806a00545a34677802a211a32ec035002a20fa1f3c01507cd196601a80151b7515fe01a857e805f00d401743d7806a0f5a32bc035002a3932329c0151e8518c601a8e3e8c1f005401a8e528bdb005401a884281f700d400a80fa8bd700d440d400b806a002a2f2c0351025178e01a80151bb5178601a88168bbf00d440845dd806a005457e45d3806a005442245a7802a00d44204597806a005440f4595806a005441d4081806a0054040458b802a20722c3c0151079017e00a805e8aa3005441c4547802a20da294c0151069142e01a880e8553294c1548a50899b1b4c5f344c3948a05d60ba8596897f005401a899714c629345598cf914ed12be00a803514c22a944c98a4b19f229d2255c015006a299c53d8659133e29445878ac889531fd42078a46883f3cbc5494419a092258a20acd711eb10fde80983f6874b41442da434580e603841a240af802a00d445682eb1616361c20a8dcb1eea10742a380fb010202bc0568893119234741d282831c9d0fde06e8344875316f4125c6e31499062e2de8c8e81cb005401a85fd0ae61cc477687d512ae2e3c4628c4d01c900de3df8fd6806b26fc01b89e70dc600d201cc94d0d7500d601b89e706f600dc4f387c5007200d44a78bb518a9059e24f8e730dd61e1435d916502cd00ee31b8b0517b644ec5d4811122b500de0c589d3101227bc1d489df0496273c1fb882b006e00ec2b885a70b7e18744dd89d7112e0b344e182b113950fde1fb89c70496273c404880b13d6106406689c2883322544ab8c1d07fb0b8c1ac83dd1de10fde4ab83a913be092c4e786ed1012202c51489eb138600b4583873113b5092e0c585bb13a5062e0c589db0752277c404880b13de27ac4df86d90f1e092c08086ed04f2273c2e489ba8497062c4ed8039006a00dc3c789c312ee28a46bc89c718aa103ca0c888083170ea44ef86e907ee092c8798385139e062c4df89c31016415c0718d3913d6444468381590dca1ae41aa875922d23ddc39089e28497092c4e343f9975611f2125c3fd07ee26fc1d489df05b60d5c01c8035006e103c1a088a518ce2ed44b4824b0fe607d43ac8d8e87ef0ea474c89de877318d46f843a9937e0ee41d489eb07ee201c20c89ee87ef107c4f343a98772279c01c803b0752107c68043a98772279c20f89db0772279c1fb89c30752274c01c803b0952271c255800d07f2275c3e285fd129e2ebc5a183cd1e061aac4e586690eb20ab459f8d8113c619242a544ab87721f4440644a987f20ee44f38039006e1f144a7894716862c548768f0287f30ee41fc441f86f626fa1fbc3b913ce1b2c20f89ef001a275c1dc89e706e21f144a48bab08fa0fda1dcc3fd0772270c20fc9bf06da106601c803500761d8c36786ab16a231521dcc3b907fb20244f743b9937e0ea44e98039006a00ec3b186cf0d56245c5a1888912d631543f9837906c210044dd8301138d0ea61dc89ef10120ea41fcc6cb13cd0ee601d83b913ae15e401b861d0b4e23bc4b4859d0ec610621d4c3b913ae15e401c80370076) (ReplayFast.packedGroup 6 0x50419c82bd05fa051c04d838708fa255c5c7817515323b7c6e6417588fa257c49a895d18c617f42dd8a4d155a10bc16d876308021e841a684b7181d051e08e80ba819b02140f3802d048e09e4066847d12c220a44ae889919c600b44048141057a43ac74a8a2a819b00b413c80cc824702140f385fd005a20240a08123048e34dc1ab8147148a0b6c67182bd24223e342048fe0828f20240a082b119c60af2091d0250175033635e8a60817700b48e4409b946a16ec5194085805a20240a0801f059a1ba415e80cd010a281411c81230bd2114c6e1875902ea365a042c01f0dd20334812802d059a0af405d8809028218b4504809b028e0ac404281f5110e130a066c02d003e0b3415e88090282033413c82b10b5d033637482b8805b202401680cc91d323a46748b8f10062f346b48f9b0bb915b67e1856d146a28bc2078e5e8adb17f406b87c70b7e29da066c8090ada0af40a082b112ee1f4440480cd0ada050467682bc92ef1f4440480cd0ada24de4d281408adb20240a087d10ada033416681e70952147e17e80df9012050416681e70bfa15cc3e880df12ae2e3c46289370c3a025447e851f0baa175c200875909b604fc38983bd293e51ba49bca6309572aac3c78a4c895317f42b980df12ba33a444e8957171e1f4425f84ab0c3a039425446ed85c6103c99a456d926e15b437683628adb24dc08082cd03ce17f425988090ada0502120c24104863d541638b34926f1f4449b82cd03ce17f42598809028225e44bd87d112ed25ee40486ed093e43cc3e780e309ee0e2c832812f12dd25e63e8893712f21bb424f90f30f9e2fb435d838b0efa3f2c82f49798fa224dc16681e70bfa12cc404814112ef47942b6cc1d12ae2e3c4af893505520b6c2b6842f1586387420984110d9e2cb445785a70f421cdc771493790120332483cff304e60c8c38a82c70485227601480250b35225e05c8bca8a8714dc2a190dc901728d48268a988f57192c3fe85b68177007c16687b7017516660558173029d147e0a38c8d1079119e15f823e87b326d450a40bb8176241c94f87aa86b73b5440e40099016002219cc2b10281093e2fd84670ac6137428f40099012093c1ec8937001215cc19c8ac914b2033475c8a6f0b322a0c1ad82e3112e2b444ea86611741225e54183d910122b7c10d8b548b33093c1ec90fd07b220240668a6f06722b246ba8eb914b2093c49b80090ae612cc56f89af15a227541298be1096a33047198ec708ca22c428d42538cc2244449889670eea47b43f886230b4e347c16d88e12839093e12782cd10120f6406692a8849f202456f824f15660f6419c8ac9135e094c4b489671666225c5688a59019a35d45378e5b0b32146a44bc80915be093c559825312d216fc520881907b2225c53786ed10122b7c9778339159226bc52c92a91aea087c1b68a83049a0e1c17e821d1fe9094e404800915be0f6419c88f11b3223f43fa8a83152a1d644ea89a708020bf46d486ed019a2274857849904a625e45ac890d82be0ef244ec7590d6d1e967cd8e590bb90f661ec8b81070e2a942dd8ab312a609e21ecca5910122b7c541833918f22a9456489af0dbe25dc18482e306b6080c3d2889d059a002410d82db043e088c57b824f0c4618841ec83db048e2e7c2ee8be11d8e151a44ec97715060af419c8ac904060d6c55286df10122b7c63c83c71ef222fc74a47a586722b2410187a50ae619fc55f890d059a22744e082bc92ab25540e4497797020404552827925b5088e3b5822318d525562ca8868929b159402f88e6927337c45788619090650343f847119bd63e5219cc71115660ce4772471186722a943db82790e2124de807801e92530afc7574923884a2cd2490cadb15aa2b3c334875b16ad245e574818a9227023c2148218921716146c0445588aa1a4a17cc7bf05f231d2483c0bb204d23ce1bc81c891b722342ee48b9830e4142458c0d301b2170a429c5eb1ec9212e2508d2e8a1f2b2c7b18ad886eb0dd428746dda7960d42287c6dd04062e62272cac1081e079c55e837b05b627644a38951171e20a4220819f10a61dac3b48628895b1d8c87a43eb85ee042c1808383206e16dc8bb8953065a26a4108818285a316f455441e7901200260048141177e079c51b880b05a1079e0048141057a293c0f38ab703e2202c1bc8abf079a1322004c00914ca202c55f8a4f03ce1e3c55b40098012079c1f58389146e13947c784ac89cb05041f5838503ce30e41ab880b157e2adc52783c509931cc416d8f5087d7079c00482f70f72202c55f8a4f156e060c1e283eb0992272413989890eb21f3c360937c8993079c3dc818307d6202c19482d11fba38b469442d18f720334264418385ee0cbc1968e031f7e098c05c8185143a006c06e40098012299417b810103ce2adc55d86631016330c55f83950282293c4cd81471d860b6c71c8d1f1fde24cc49883df07c22ccc5d5891b23d240143ea838503f2168c53c88a70305002655d81e7156e202c55f83950282293c4cd8ec30eba212c63d890316762f8448c895f12622d7c3b88cab1a9a4da477a850f07ca0b4429b85291116235c12f800909c913363b485dc891343343f9422588b222c20f3c1e71172293c3db848911e62ae4367822506ae305c264ca9b04f216ec5544489901622e455f87b71336))) (q (q (ReplayFast.packedGroup 6 0x20240a087310dae17248018ffb12fe25744af8957166633a449a8b8f1456166c6cd8d691f36381c68f85630a7a169c2ee852901a218c2042c03d00221ee4016808d070a02745558a99010a1cc436b846b03ce191c80185fd12ba2ccc6748e252446166a04ec03d005a20240a0809d0142079c16685bb26dd02864048141005a18742dd8993153a0394525409d807a00b404e928c810b023401e8011005a20240a0801f059a0af404280219782008204ec80902821cc404d81e7059a00f4016801f011a004415e80850139026e07c8094810b01341c28809013602140dc409d9012050407790b681370bd412c81eb04722852046c03d00221ee40168809017604741c487cf0d82023416682bd19ce026c0c88809059a0af4673809b00220c2401681410f86028452885c506c240c44518db11176095c38e8b8f106e0272050c73105d615c41e6943f213642dc8c5895d12ae258431286270ed6058459988ab03de20a42d3839d206210fc344886d04fe081c712409b955629dc52683cd06c21322046c0110f720e243e786c1101200b40a081e70c8e17f40468aab14ee2a644cb840f0e6211ac526900324f2430c7fd836112ba1dac3b486230f4e199c33288e918ce174c2f0859b01520cf2046c1e70bfa00443dc8389101200b40a0861d01fa02344b380950b76103c53a408d975609241e28182807b0044016808d007a1ba43dc901f01360bec7d5409b805a023401e80111ffe472201ec011005a1ee44048141003e026c13c803d03fd02360168011009a1ee44048141070a029c7ff8279204a021400f949303ce191c2fe808d0c3a426415e80370a1203344b380951cda36a420080a107b103362fe801105ea00b4404814111d62eac44e9003049232ac03285bb0e3a1ce41e2805f149637345508d4911ce0b6c3b1801312ea14d42b2408d901205040168011014e3ffc3dc8279003e079c2fe864729260474556880b149a1d8c16d92f3057a03344758bab04920f14046816b019610042cd87f3097232e2066c809028200b400f81e70bfa2ab43b192f3057a293416d949300221ee44988967165a4da43f9871d155e10046718a150b1a26d2053c011070a3a6400f81e700220e1497087b9005a029c5d58e892392407415e40a780221ee41c2802d206a07d4a4992e105ea20240a088831222259c4ee87630fe632d420082bd142a087411f82c7057e029c61d8b1d1479029e00887b9070a40d40fa802d29261a3c008838525c2029c5d48c5a814f00443dc8385206a07d400f81e705ea3f7c614802d051e1fdc5e489ed110602345d58ba6813700b48e48809003e079c2fe801102820fa404d82bd1d120f3497989610ec620a459c409b8142241a042c1cd020e04ea008c011010a04043db87af0f5a00b44048141014e035406f81c302b6004c06687cb01c624fc0999077028e048c04d8c1105ae3e52066c0850f5a004406f81c3014e056c00980d5005a013408087af10121f4408c80cd04ae0afc1618175020a04e45f18c2d03ce0af467385fd1d6905d604287ad0022037c0e180a702b6004c06682bf133a1edc8cd8cad1f1a2ffc04d415b8c6a1b1a0a3c71d17fe1cc438a8a5114f61d649c940cd810a1ebc080811920ee00b43d680a701be03543db88090282048c066871d0e2a2ffa066c809028200b404287ad0f6e040405380d501be048c08c809b20e6033204dc8090fae25745998bab010a1edc0168bc120ba037c06a81010f5a026c0a0412397821dfc5ff924d20ba25745d5812282331f4401680850f5a004405380df01aa1edc026810110120504a208deb1d3646dc218843722e60b3416081e702323e542fe895d175612bc091cb330135037e04287b70f5e20243e880df126d035600880850f6e1ebc40481410fa20e1c4a980df1349029e008811d010a04043db87af005a1f444048141003e0aa403081e70bfa04643228957085e103c4e68ac3171e100453d8edf1bc212aa04dc6ed19fd00460428101005a026c05381e70ae617f4008895d0e62400a008cb3319d2226444e90710406048c06b83730b36004418d8f6701aa0f8c3b64123840622745198dd10dbe38142cd8b6908c6051a053c09b010a040401682cd057a0b941e9812312ba2ccc44c80a712fe28cc5158dd10dbe080c7028b6908c60c640a3c73d0e76199c45840a78136048c053895c82470b3415e8085265e0402053c08502020b3415e809b113243940e5409b810a1edc0169094810b026c042802d101205043e88123014e0b344d282470c5a2824252815a80432ffc0778020814f02140168bc1014e2a74398905c814f079c2fe80a7010a00b484a85c9145a19145154123814e0214016880902821f4488288f4814f00b404d8279010a20240a087d10a3e269204dc09b010a00b44048141014e09e409182cd0952079a091c02d010a026c05382790fa2202449b40a79012050405382cd019b0ac415e40a7805a20240a081e7023215b45d582470dda424a04dc02d14c21af40168a6104f2351a042c02d019a09e404d808507163a62042c02d019a091c40481410fa2021404d8279014e048ca49847a824720240508d29044a260a066c09b010a079c2fe802d101205043e880cd0b7612ba066c1e70bfa1f4440484bf0281026e01680cd1b2e202409186e9019a1b0404281e7005a) (ReplayFast.packedGroup 6 0x2cac109905284b308ac55b880702a2293c0f8817507da0fac56087bd05ea079c55e837b13b2251c5c78fab048e4b841088555208e060a115ca4f100e07c41f68ac10f7a079c55e837b13b2253c49a815104562ae41238abb0aaa5212123c2f512c62ea411c82731ae21bca115ca4f100e07c41f68ac105ea079c55e837b13b2253c49a87631a3e1c7438f822b15763ef437941f19516079c55e837b13b225444148947171e0b6c0a8859d158207c41ad8f5b088108ae38e871f11662aec1358b2a844b469c2d8422183ce171c55e405380a630920f5c271163906f64038abe83070e0c5e180b9198d05d60f38abd05a206f40f586191d0a18e431b8635158205d44a38b8f1b3231343fa8a8b157630e417e854b20e61eca0bac17503ce060c55e420b85fa1bcc0fdc8b9078506f630c81e7157a10040de81fb01262004560864d0396082c53c836503ce333c55e420b83ce2af41628421151601d46cc8a6512d240dc5ea9413146d07ee742815083d715640f581fa83ff0f741e882e30d4107ee0f38abd05a21d640f38abd0ffa2b0430c87f112d22f5474282c703964b1c6688a7906ae0df41a9810b146d07ae16481bd0025072e0f38abd0dc6293a0dcc57d119106762008fac80a309c41358297002613bc85e8050832314ac2904181988e463c6ce415183ce0b4455e40ef81ea194a053c1e7157a0d944cd86d50e620604053815115da2cec49a8b4304560bb44a4894721f62d9c69f8bab162a07ec19d840d1036064407787dc83230f8421c85470a261e8a0c0c1e7157a253c4fe8a4e817710342ee40a783ce2af436a8731133619dc5458ab9258e253c49a80bb0f36060477a836515f21454053418183ce2af49638947162a25245d58be106ca199c64382ed037219f47b78401087207f45608c3114ca2aec17b81778ef6033e0bb91aa8177079c55e86d5258e251c58a894f126a25245d58be106ca1cc4067853d0f4605440dc8401087202ec3ee4177963a09c431e415183ce2af41b28af90c0a029e4cd81e7157a1b54963894917561cc458387d707be0d9457c8181129e24d44a38b1502a23e1c5f0854710f206445b3817704620cec21c840d0f36029c3d1417783ce2af436a92c7129e24d43988d1f11da14f4067415183ce2af436a92c712922eac5f083650e621e9c57c87d70cfa06040bb40cf83ce2af436a92c7128e2c545c7894f126a252448d8bab17c2266c33b8365066e1cc40a883e107be06740678d69187206e40e587a702ee19f20e5c365067610743e481c39f4a174a0dccc8705da0cea0cec731195640146c486630ec21464294888b11ae3e4438381d704bd033e1b28af90daa0d94963815107be0f841ee8947162a253c49a894917c21cc406787a705da19f42d1819181521d5a067c7311f0e1de43ce8927125a10342a3887f0676033c643823082ef079c55e8aed12922f8414687310daa266c3d381d905de1db433d415199022522055c8b9077501d61ca8191129202cc55f807503e2201c5604075878e079c55e837103222544414843d05ca25245f2831502ee373c21d8fb7183e22b44cd839d250a075c0cc80ab054a22440a8885d10be21c42c585950412157c3af80748323079c55e837103072764527417b8b9628da0bac1e7157a0dec527416b88ca19e401a884c82c30f340f38abd0dc60dec0548bae82b72adc0068aca828f0c0ca00413b975216e209cc6eb093e2ea4088810f08e612c422f41278e321c5461e855320bd049614c89208247020445b41198cc21d8c36c896912d62ccc40c8c63126a19fc12a895b0f4211840228c94820b11b42328be10a3638cc45841018ae63b2a07ec9511052251c58a840d024210f2077c1e7157a02a452740e5963616447be40df8876067422140db83ce172c55e40cd86f61b4411387c5162e408a054c0cd0151035631b82ac819b0dec16d89d912a220a406a86e3129e24d40678bb50046033474e8f29189e151c3e98865088606740e480db11c600bc29d82b3011a159206dc37b05b627644a88829129e24d437180d5019a313c3e98443033a033c5da80231d3a151c43281c9023a07047948cd11de64a042ae85f9203503561f0817a819b0adc371837b13b2253c49a80cf05b62ed40118951105225245d580cd00fa067420684430fa60f7c1ee88ed0f1a14a42a8887710e212f41bd89d9129e2ed44a48be105b61b8c62a82551bba088448a820a819f1cdc76c40238046009c12a40cd856e10041bd89d912922eac2fe80bb0b4e283429440bb8fa21d943b4875f23663bcc2de80db235618dc55440a986f627644a789350dc6254441482db08761f4c62788ed0a7a25245d585fd1336171c3c640a78f2614f43eb85a707be14a2050c1c90885027639c82890fad02361bf8e0e810b172c2e38048807b13742fd85d4805b103c1e840219f3622bc2d3401f85b2438a008c011005a20240a0803d010a02340f3801f059a0af40938020811b00443dc802d010a09e401e809d12ba257c4b08ce9126a20a484a802d101205042b985fd178222740468a3314961cc416d83791a3e23b4790876b0ed20284236856511c2238c2d3854708263e62050c37905b617f42b9889d0b363fec06781250c62110401780e4813b17f400887b9005a021413c803d049220f4a1d83c51f1d023623585fd0ae6)) (q (ReplayFast.packedGroup 6 0x45400681a3034e02a456a8a57159e1c849d441fb9a4a02a41c241a785fa10940918355034e0f0c0068d1b04760edc0098087035a057c239847505ba386432f41a7884a0bf400680910126036c11f8785034e0ab20d1c2fd084a0f0c1aa800d03f6036c0d180931e1208fa0fdc2fd19363b8459f41a385fa10941aa905f01a904b619088b48247109417e800d024607ec1dd412385fa0034212812d036e0b0c15f83bf077a0f1481c82ad0c32095c08a83950c6e00241ab82a3066e003401987ed07a20e0c69280a915aa248452b8a6d1dde0e1435c8721085e1b0477685430346048a054c18b12922eac05487d887a3002491843bf825a003409f82fd084a06dc15f903906ae0b0c1568619022a00cc3f686371f5234941c183850316252446385d7015302a47334385801200340198ad505323bbc2d48d4c85f300249698ad483771eb422b869a836f086413b806d20a104b621282fd001a0624136812c831346e406d412d80120bf4006842505ae40e40968383031202dc0dd418985fa003421282d7207204b41c187bf0c7a0ab40f48267002606248ac8fd5063214b4298869a83132fcc05c82f8825b18f4156826705fa003421282d7207206dc083812d0312004a0dbc00905fa003421282d7072640e20c9c63d0559045608a82ad00120e1456d4115836e109417e811503260efc10c82c307850efe006905100da061c6858f14832700243ac8adb084a0bf41aa834f043a417c1ab878515a23e046774115836e109417e800d01b607b408a835481b70eec06d83c2822b0bf4006842505ae40e40db82670586004c1df8115070604b40c4c3190326062450e8bf2877f042c0048a410b962b6a0dbc1b7020e04448f141b7884a0bf41aa83bf055a451c0db81ed07850efe17e86851dc20dca1dbc6970d261efc45a43a585fa007421487bf1216316c5a684570d3626d481c832110a90e2e182890c871300243ac8adb069e0d541ab93f880a31c540288712870f0bf421281eb83d60dfa1c2c63724910dfe31e880486eb18f48d543738012476a1adc00910190d661758f3e8677070409b4339801a00ca18dc06d01c23262008c8bf12d205e42208bcd1f362552004c01100110aa611a8e8483c307a473b41a191b6097a056c84f0bb2076c22785e080030b8c1ac88f1177204ac636896912ce00040f08899118e175c2ea80ad0342113c2f0885d0b320aa40a743198ab2153432f431384d60eec1df830526162c7c22c83a48607433c74d419383260ffa0ddc68503760ab216bc1ed03f63512168c025004e0c6a15ec2bd152505060a08adc859b138c26e85c28573352438c87151e32154c37942b78ec24202154c3db062905f610189e906ea0c4c0be880e8373194c17481b8852f1b441c9937b18750a3e0858df11752346c8bb8c46851b0e0c17a87bd1b5638045a94289847227245d48bb101b902be5e682eb015e001407d427f8ade1eca13cc3011092042c324890884b30bdc1c184251c022fcc828834e845703ac620422188b23e720f3c7bb0f65072e17485e0837b1a9c355866b091d05ee2ca88fa82eb34d4a0b41519752051e1398fbc81cb09cc7f440db830e2872053c7e316e5021e0db891280eb1b748c384a30d7d00ce0a880a7010e36bc05381bd02a2021c06d8a37014e079c55e803314ca01d45458175076e02645d48a7905c6072c1b887c5128e2c544a48be517564a4c81f8abb03ea46ac4428146810f079c55e803314ca029c0a881cb06e21f144a48be5175605d40bd8a7901b628dc4038abf2526021c55d80cb01ca20148678109039a20ea072c03314ca05ec53c81e7157a0dc40e587c512922f944a38b15014e201c55f808701a640fc1ee82e3157225444148bab08023e6441380e50fb105ee053803314ca01d454582fd100e096455f40a7814e08ac55c40a78442029c53c81e7157a05440ba8bdb021605ea115c1e7157a05d40a881cb0066299403a8a8b06e21f144a78b43014e29e41108ac10ec605ec17e8df102162ea44b785b7264e120c607835483e31d8c3d382e705d235a43e686a482c308e47d540a7949e05440f38abd006629941b88ac1081e072c3e28947171e167427287f48067079c55e8a4f06f627644a7894716862c541158a7902c200cc55c80a7158230e425640a782c200cc11581e7157a293c1bd89d9129e2d0c53c8ab921062aec12082f702a2201c55f80a7156e1efc6e287b282c3293c54581f102c206f2019c22b14f2079c55e8a4f06f627644a48bab00662aec13c8ac1100e2afc0548caa84f3072c0f38abd0aaa252a019c151045629e452781cb0b3a079c55e8279157e1ef41f6880712c62b042728ba90b0a00cc1398d3b0eb21c4213cc2f702a208ac53c8175014e2adc3df8fab04e608845ed8e73237245a2115c1e7157a293c1bd89d912922eac0a8817505ea08ac55f816101522a2c6558abb04b209e43d68b050443088454d4279993e091a12cc1e7157a293c1bd89d912922eac0548cab1576058454581cb02a205d44cd8ab904b22b0415690cf17a209e41e28bae84f3109478a870d1a7626d212cc37b13b2251c5c7894f126a25245d5801f0ec62b9403287f30fe235a446a8f288457079c55e8a4f06f627644a7893502a205d43de8807158207c41f683eb04562adc12c8ab90ec62cb438e88b30c2a) (ReplayFast.packedGroup 6 0x173c5778949175616e22e7cdb3032516e64a8882914de16e430c8e8f14d21d9c3b287590326201420085cf070e297c7c68db320d63e122e7c7590c322014200895110522f5453789870672115c2fe88030faa17743ca92728b733a3c3ac847b0672201c53785b90b5e25222dccf49032516be2fe85731756231c4fa45ab933a1a6a2d1c5731e9609221b0cae903f60d8413d42c58f36145c3d041f1a06e0b141804105839e155432f40598d9a07c2014c0290209015e02c80568b2b1b3c435451f9d72147a269c07109a5014680080508b2301b4345458d8b9e185a00cc5cf003116262e78a1c82db173c0b6401b8b9e006a2c2c5cf0b1914162e7850489ff173c27f45078b9e141a019c5ef0065160e2f8803282cb0594019415782ae00ca0aec15d0065058e0b180328afb179c01944f189e200ca2b6c6430065157e31980328ab318bc01945578c5a00ca2aac60d0065154e30580328a9b182401944fb89f600ca2a5c63f006513b6276803289fb13f401944f589ea00ca2a1c589006514c62c180328a5f007425290d281631b0c058405780ae204a011c0230df514b6168860e8447106c11145218f4e209a020c75d0081001e2fe80068a3f306492740ef81ee03ba28cc2fd10a9140e164887489cb1eec3f044dd86e23c6a26accef0359134e3de8c4a84b31eec59e405580aa09da006c00d04b100f62b9803c811b1b9c046424f8e46093a261c02511610dae1c1836a8983161426a44bf8f76336225bc0290ed90bfe90e81a281b70bfc06d44b18c9242c2107c7ad041d0c9e0138326895f1efc80f403f8f7a00fa256c6eb09a512ae3df8b6e8497092c0d144a9a35e07ea20bc745082d12569d582bc8903491c11f447fa69a050223dcaeb0325114e22984c088d736cc13d44638be600ca22fc5f700650a5e5d582488013002414b4457801232ca21cc0091afd10de0048838885f0024490441f8012107a1d0c00907410ffe0048e8687d7002474643e9801211fa1f1c0091ed502de00480b687b3002432d42a180120a821dfc0091b410ede0048ba2876300249bb43938012509a1c8c0091c2d0e3600492f08533002414c438580124762192c00923110c86004897285f300249da42d780124a22163c00924f90b0e0049206857f002462f42a380120e4214fc009072509ee0048a5684ef00244d5423f80122b52105c009071907ee0048a80836f00243e041ad80122b6a0d3c0091545068e0048ab0832700245364189801228fa0c2c0090de904be0048ace825b0024563412580121bda091c0090de1041e0048ae281b7044445440d59cc22ea467d8804815715e48464087801202a404387c105fa003421280db01aa02ac16b9039010e1eb41c1832506fe2fcc42a81b30026155c34640d581b6021c21282fd001a024c10582bf207203540838383064a2152083c00901521f0404340d5801a036c212809304160b0c06a40db80120bf42128107069e0d5c054800d238635fc3e2894f126a036c15687590d0e322c2408fc51ccd041e0048a5701522cc45638adb001a036c15687591a3e24c47778bab1079036e06d82fd084a0d5411d863c81b70bf42128355001a036c08382fd084a08fc1aa4107801202a417e8425069e0d5404382bf07760c943e04087884a0bf40068087011e041c1aa8cdd057e0eec1e19075030e006a083c08701261094006820b05860ab431b808705fa1ecc00480a9001a024c212820b05860ab432882bf20720d5c13682570066030c22b845b0b564c6c73d812f09a2048c8ea8bbb164612ac2e08124810f0bf42128185077a0f14043800d0156062412b80a9020e04b43ac8192820f0bf40068425010e02ac16b90390f6602a408383830b560ab40d381a30025069e004804b221a155c2a686f109ae45ea083c00905fa0034212808701560b5c81c83570312095c0f48393020e48e488681a706fd061617e800d084a021c05582d720720d5c0c4825703d206cc828923900de061488692c90326069e00480a90eb2470c0d3812515b5069e8f38d051292246c3818a55158a27a453541a382221632096c00915b62b548878ac6815708640db80aa810f0bf43d982fd084a0d540068087047e036e0f680db19360f0a043c00905fa10941a78d1b0432031c04382770776061c1ff8383016d021e2128d1b05fa0d3c1ab80a9001a00cc036801b010e0ab43ac812d0247470c0918494825b01b41c18fdd2051048e0048d7f05f204562fe8c8a8153109417e812306aa02a46a28f1517e60afc6ae81e1022a1ecc34d8457018d04560548f1505fa109409183551a8a0afc13b81e11aba09ec05482fd084a048c1aa8f15057e045400987850325045617e842502460d540548f151a8a0afc13b8071001a01b430b87ad17e602441c58087035a140c15686b508be11cc8a140a985fa10940918355015207b415f83b1043102a617e842502460d3c0d3829f0eaa14bc0548d1b054604b434c87bf1aa102a6004800d05fa10940d3871d078a048c1a78357022a1f5c4af81a3015224d456a8acf1ba6295a0d3c123034e07ec151c2fd084a0d54358823b06fd07ee09182fd084a069c0d183c3030e04fc1e2834f06ae0d5408a800d0fda326c06d801b047e031c04982c71b16141c15686190c9e19442998fd503f5069e00482fd084a0f14091834f06ae))))) (q (q (q (ReplayFast.packedGroup 6 0x1ec417082f505fa2bc40c982bd03123a541e38096888b00b408f835182a60f8a198d499069d07461368ce2823f00b411081ad100e05040da823f0e46035487f8401076224f408f82c106a20504097899112da20a40d381d1090e09dc13d82db030a0b1c237818906f211040bc81c506610d4635f918f188e39ec6ce42c1828206d411f87230e4a03540168277096639cc097899112d225ac4b68c63126a20a40f983d91886087413d82c705b640dc3d081890a7215941bc88e302f2151a08fc8070802050438e8483023e127c097948b03e71b3c13d411f8906201c1d882bd080205040d381d1025e129413d815905b61b9408f811102160d2c1a4810f0026062497082c106f2064c0f983c703ea15b208fc40107620af440381410906069c0e8812f094a047c1a886b307c640dc22243518d7211a403b8df10a29047e0d3827b0dca0b6c24181d1025e12940ac869b0d2607d4359835106ae15b41e381930706047c0c4456d887622fc40c8899207633ac0c490370325155625e81a2864f05942c1426d975209b495882351cf2042c193454f8c72197a114c57308121fec4b388c7007a08a225cc57304ee231c1148377057a04fc1e0447b8b7e062201bc383006d01b6038806d0b190c9e2c0829e837715342aa807282370ef43d88582805b03540fd81bb03260b8c22b811b06720e3411f814104ee1c7433a802d035a43fc2a98363036a3eb4392872318d625a444c8e1b1c2612e2016c19305c609dc397872d05320a2c01680171132386c4ca80d90e4d06ee08d847b0e3a06ec122c5531165046e23d81fb047e09dc38e8573044206b406a90ff100e05041c68fad12d233a408d8193116617e4595861304264b24065859b08c21a6a08dcfad12da20a42b98967128a25a463388990e461c941719089205a30944648def1c26130c1c38547062e177c4328327048a03cc076811a8a2b17240c444bd8b76069a25dc6190b0512e64ca872688f707ec15e8403083e08fc11081ad0e4a1c8c40381411f5a25a44b68c671c3620a40fd82bd0806107c13b827b06c20b6c8839497137205e422088110a5221942ef80ed282911e623b8daa85470a8c197446f870633141b5444588f2302460642af8a8600ca0d0c2af034110ae284842b1c190d8e1e283dd0fd606b20bacba902ea16ca01cc6eb011639cc24f8363007110b629887b28857095c88b83ba872f0b8c15e808703f50e1e39287230a510d163df8c92867f3efc9f881e0811f023c0f0826286671ef41f68fe9178602e47018332865714c46f8810b26260a2215bc29f06990a262b6854b002509be17a8383060207c481b810b1a060a2211dc14902fd08a6463822909c61752114c8c711920ddc17886ac837708840d6418f955e1c84559415f90921e148ae84a7218e463c09d40d5847e1c7c09640bd955e1c7c5554075900e057c043871d002a08a43ff80d5016e470c1c1842d0ffe10ac42482f50672316c88d858500ea0d2c3b980bd08ba128c0dd88890426063c2b3834481ab10ac42484a7218e035435f4229802a0bd4114915d1e1220143f48ee1002508a600a8229047618f411488050f0a417c5a683d084530bd41a68383016d0886390823e82bf1c7400a82f50ef61c540af823b08563a2c137917f07060f420afc71d0ef61c540b491970c7a0dd400982ad0a9e13e458190c100ce1afc14a83470656037405b4015800e005411482b70442465c0af871d02d2116427c8e7b002508864038193148a1b8c5378db3067204544038a6f148a064c3718f4912a220a452e903114be0adc1148015003a001c38e81691ee6088215bc193148a1b8c4038a6f1b660ce485681148453001c3ac877b14d6201c52282db03261b8c53791551e9100564038193148a36cc4ec8951105225240af871d000e0054533833914de42b43bd81690e2a267411484ff0a461a6c0f191ab0c3216ba114c77b0c76452c2a7840120b2468449483871f19057e52281931b6627645d68339100e400c5374015832619d436a82290b9e2bb44a4894f17c22eac49a8bb5148a42cc476853d02be080400a8807130e3c7c53740158a7a291425c84bd23de0ad400a42298e621c5a00ac0070d3a261c19c87ed0df2201c3bc8a6f002a24aa0afc193129e24d436a88ed05b62ed44a48bab17c2261c34182550976201c3c68a6e815303ac084833f226a2412051c49f188a0e5a03cc48f119a234c2f282290b2d001e40385cf000e299c5378193067217f457c400794d2064c4c3847b0b72201c53785e914be001c5358db3015242b433485e715de01e452e8c8b07c20f7c4a4894f0a2a246c49a8b430b0e1c0c15b8d3f0145001e2f48a5f100e29bc2dc819308f619d4534898706721be40af845714ba2bbc4a4894f11d62eac46389351686408469f85730b7a17f4124806515ca298c64583c50a52154431b871d11ae232c2f785f10be62014867838b088a177c003859b0b8e11ba2f9c1e31b3e34a43c08af5109517c669d81e3207917be5d481511b3e34ea0afc5e914be201c53785b9032611ec5348987070e433c6d98aef1292253c5d588c7126a408421286f9067215cc2fe824900ca2b941e2852917e634ec46b813f02be175c2ec84451b0917a64038a6f032611ec19c85fd1b6633222f3ca6f032629a46a68db3191116e6403819314d2) (q (ReplayFast.packedGroup 6 0x2f84498890312322e3c78882e70341098e2ab85530a6200ca0cec06b047e04b40a081b5005a2f041df8d89120624645af8257171e06747f4406b890201ac9b141e78fd62cac30a826282631eec2ab85530a62079c2c183ab02ba447a035cdb90eba01ac3dd81310536171c530837112961f146688a751292253c4a3861905fa246c49a8b43171e3eb46b484d7080206ac54f81e70cd21dd490580210ae6232421581df114a2384102c5651e51079e3dd85530a62046c3f58583075e079a035c131040a11fc035420582620e542e38a9d0082292a0fec3710f8a25644a4894f128e08140fe891b126a2e3c0d04131826236e49b1875d0b8e292c1bd85b993b216b616d890f19a2253c4a38623126a2e3c1628f291ad2211a2a4c37b1495134e180833282630bdc1f687bd0536155c2a98531048a00cc2c1852705ba1d4c269829d01720cb46f8813089af0bf46718fab0472135c35f87590fe63344200861902760d361a6810b053d135e25385ad09ad046e5d987e502ba046a295c7bb19c6150c17e855317661f940ae83bd264e156458184628a4b00d42e942dd8a4a091214dd25b0aa906866268fad0eba32f40d581a080d701ac2874267a7d602e4795413185360fb43de87eb05ee16e4098865f0a560b742a487530126047c1338f188b733f749f583278a860c9a2dac15903cd12ee4a38b8f129222b45479237250a366409f84ba83970b9c0e5458d82964eea202c4051dcd076e0ed850b0016179416d892510361e6c162873e8aff1994429417b82f618aa1edc3db101d15b63998c368a7313cc389452582ba2eca28ac409151110f604a8bdf155907b67de84fe834306845af412783da049a0e2c43b038a10f20e3ca35012a290a0e2c1c5038d141e27f871a8a0b35bc341426384ce2bec131858889af4c9c68d44cd8f521762252c4a5155e405454444a5812a3dc473a44a186f6296a24bc6610eca2e0a0e3c1c70da502ee20580ba891313ec019447b8a4a1412234c4f50e3111162fe8e7e883713f4389422d88361ddc1168488886709c43c18714877315fc77b85e0800b00140a743879d0a2ea407193de86a346f47ec80130a86157c01940d589f616447ec80d486631dac26642298efa08a216fc71309ea01ca165ce85234502ae05581a2855f03dc07a83a084b719843b18dc6845313ec38940d58376150c27d85590065025e2ef880e80f72a0c0438a94805b1c7401680d5044206b487f823f0e4a025c0d1807b055e201c0a0812f0eb619a4391833704ee08a41d882bd06a2096c3f542298e3a00b406a8221035a43fc11f8097034601ec157880702821e2439183370452154c3f5825b057a445c12283ef097a11dc2b5853309e208d62d582fd0786058c0b28013046a0b7c165425b825e1d6c33481a30ae209dc65a896912ce25ac6318391123636f449a8f5f05e60bc40c981a71b5611dc2b583eb0a6630ec92993c509b6002c2f5870911ce21f412d85651bb208ba114c71d01aa08840d690ff047e1c9404b81a30ae201ec1578807028204bc3ad866904ee187447e8dc912d2259c1708c63118e16ec0d383310fd60ee415e822905e60bc42ff83870bbe0fac92943b9a22e22cc23b856b0a66141c00e84e4866309dc2fc861304520ddc15e813f222e0ef2157c09703461c7401680d5044206b487f807b097a201c37586110d2a11dc23982af100e0f4414682c6855f056467183b1222e1fac1de808f0aa618542c480c680f7025c06a822121fe06b4016871d01260abc198807b08661bac30882390d2a11dc23981e102b20ee415e8ce3222e031c1e043b983460e54163828d08f501ee1988141036a08fc04b82af01aa088487f81ad025e1e241dc807a83e71784472407b8ad2068c2b8807b0bf2154c327861d11fa25a44b38c63118e175426d855b090607cc621407b857a19a42b8872504ee1c743f588b3222e064c23b947b09b613b430e88fd1b92259c17382e9118e246c2ea85db0e1217fc1c388591116053c03d825e877308fc0978669066205040da8097055e15a40d185710e4a08840d680d504ee1c741dc8cb512d2259c6318391118e36f41788193260611dc1f5853324a6136c276861d0cad0ee611f812f0cd20cc40a081b5012e068c3928221035a09dc1a8c5f90aa6187411443318442201c0d642af812e15520e8c5bb0345047e2a982ae812f08fc01680d5044206b404b811f0c6a07442b4896f0b62042c5d485310096007426884d708ee1bac403850523bd04ee68d813a83a3035404b802d047e08840d6811f03a2042c1f141d18c6a16da08fc483094e126c250812f100e069c366814110c2056438e818507c611a41dc4097847e1c8c06a822121fe06b4016871d023e025c0e88351066206121a8c845066312940ac835085833a2c19841d18906201c0a081b5047e127c24b812f03a2127c09784b309061b0413d81411886318c4998b4312d60b6c6b4948b1a7a1e84209853b108d07460ac81410d2a1a4c23b81f32916102415e8ce3222e35545d44097844206b440380d5088a412c11081ad100e1e2401680d5044243fc222827b023e06b44038141012e0aa4088801303a2050415e840905810aa62da83550b6e0aa45d44445823e00b411081ad100e050406a871d034e09ec04b8445030a17240c48af108d3042c03b8354812f) (ReplayFast.packedGroup 6 0x1df4009871904ae1d6415e8409078a0fcc7ed827503f6036c1ab8b9b087503263a087bb1cd20d142558215165639c2041c7bb02820394064929f010610041c682fd09ad03263a087bb0e3216447ec8b2b1f560eb4738408385361d043dd8e690d2623dc4ce8fbd0e2a1ac40418613098213fa041c7411cd21eec4ce8fbd032609ec1b682db03ea39c41b183ef15ee2fa410a81fb05c24c9c26b4051857a154c114819d26060f141fa83f309ea11a413a85f504ae157c7ed846303f61b6c0418d1a803301ac0a081a700b22f041df812d04e20064200838d0826102420882bd05fa0b3c59582c10832064c028812f0ec6032438e83e3021624e41aa81271751032633082511e26121c24282e705d20e8200cc27100d604b41df8bc10282069c13b8059003204bc3b18157032605b42a985310aae160c09f8c07057a03240b2416d8cc21d8c2b987f312d225ac4b68b3319d2318c427893510522da45fa82e90622080c185859a82cb154c29882630582155c2c1848909fa0fbc13581630026059418283bb05924c820abc06b025a0064097866102821d8c13883bf1782069c13b80590f7a055c15e87f312d225b45998c63105241f45b4856d17ea256c24b871d0e6a07d40ea821d090a09b42b9884f083e0bcc81b92910bc206241ab8551079607120abc2f707da032409ac8b3165609ac15c40c98ec61c74412907c803301ac06482c7019209c402c87bd01d20f8c09a81551b560fd43098157003209bc21841578c6a1df427785671ac1055607487bd0fd62cac309864f02aa1ecc5d4801d263e09a40f641558f62089209ac0e90f7a1d243a38b2b07ea380407081cf032a0134092852f026a06cc0b6935a82132ea43de87eb165618541069016803305543bf8e8500260b2c0e68109175200640df41558a72064480987b321a207342a740e98f7a154c29882630aae09b46c1858309fa055c3a340c980b209c4035812d077e2f040a081a701ca064c02881fb08ae0f8c2e480c91ee6049413d852f070e0b6c101830504e62bdc1e282b881930b8c123871d04f60b6c702822316660042028c2fd030205540a98f73200201447428ba9077a0a3c88b83f101d214e4064418188420ec43be84a7030235c20e1cb8f162a2f346b48f9b038640b2072c7bd05ee0fb4072896304ca2ea41398cfc84e301ac2aa415585fa1d1c4c28d3b077a0eec0aa80890e1a09c400984a3057d0d0e3328667057a2e3c58a8d151ad2174c157887b1f920d0a18fc5530b760c7c2af85590cde0b7c00983f102ba09c49f8871b09fa0c12035c06b26c511d694f84750e2646f49d18fd9282e3a1486c441ba0260d147d5426d8aa6098c27a9302848f155c2dd40e58f7a0fb4123406b80d6102407293aa826314c413184fd0b69039692d805902621d043dd806b0802106c17e8ce302a22ea41368013166a03940a98c3c8837103c5a5413180d6102424a925b1782103c20083e30b8e2a740988a75129e0bf40858301176a292c6d9835514c20b6c1018e0a85832cac2ab853104c6160c27a815d00e5054e3be82c102a60a7a20cc2fd0f7a0fb41998e0106390c7e3bf877d08320a4e2af801280d7016403582930fe625a45ea85c71b7204c2149c7410f761d643898715253e39a414981e9165639c492d82159f560c7c10a43af8e82106c16f854302ae160a035d3d900d62e4c1d745cf929a1e822ddc553083219bc08f44198efe1df4009816308c6160c27a870b0f5a44621e4c37b14a101ae02c925b00d64f62132c7bd12c610645d48deb04e63ee2035c3af128e2e3c0358f9b0aae14c41328df107c509964a38b8f0eb2099458a8d8d03520d842e38a871b9629d21d7c5c713fa292a035c76b0ed21d8c3ac8bc1075e0f2403583370ba621ec418859d15da171c4a78947150e2ed440e857303de08cc2e5804918aa292a1e4c5c707922a7a23fc80f0857159436987a2875f1d8c3ac842b27662bb42e38947150e2a7c53a8b1505d60eba215c3610ed21dac2e987630eb22f045768949128e25445f08b151052171c4c98a9f14ea19bc59583af0f4e0b8c01a8a6108ca10aa1e4c7f50c320a3c1f142df8e8e0b7a0a2c811079205141cf442b8f7a402a1d7c1251285047e2a9811f09ea13f488b8073064e05745e5411f96c2047a14dc7410f7603542a9819d06a213d488b4265832e3e6c2ab85530a62098c2c1848909ea0574009874704ca01ca02cc48100b24d8c0a0419d8aa61faa02cc0590eba06740d382bd196a25ac49a824f0855040648d81011b2a136c131419d9b72171c82d896917aa04c62a487c480d7171c2a44059853601ac016823f034e05040da819d0f7604c41d78059049f1b9413d4059832608fc0a081b5034e00b413b824f05fa11fc4998931125e318c5c787f31f36100426b812f00b2040226bcfab04720d3468d447f836a10ae01683aa849f064c2b9814104ee115c1c681fb1f5a0b8c4b4896712d625b45c7810118d622646338945126a20a41278e131f6e3e1c6278fa50aa10ebe3dd82f7075e1b042578faa875f0fb40a081a7075e09ec6278933125e20645c787f30802324418080b9031241ec66343af82820e347d6896b126a0eae627827a833b01ac0a081b5047e00b414d839517820efc09683ff1b12240c5f0891912621dc471484db033a064c13185731b12))) (q (q (ReplayFast.packedGroup 6 0x259c463896918ce33a4599812d09661ef41f680c9063a1c7421c81830b7e0d5c18d8188830705bc1f687bd0c3a15c413b83950302104c2df81891c0203840fd8cc701ee07d419e87a70cf906063b587690662169c42d805908da17ec74085990b3505f630e8571025a12cc7cd809511e21e9404085a708020e3443e882d05fa10640c9843904f60b6c101836d024e220c6ee824d0092087408e82b6824f09dc5f08be5096a3d9c318897d074103161b682031292253c25a8bb504660932052d2c5018a029402080190966049c4a4894f128e2d0c5c785bd14c60dc44cb8be10daa1fc43f98d690b26104c207816d155a11c43628775114a080c0148e5a82db2f845f284dd11d61b5434e831f0ae6243c2ee85970ba6234c24981570f4e18c47098f6701a6151c33c85fb0b35055e2b988eb17c223240e5846508a219fc2e88f6c82ab13d4299413583be08ba062c0a5008201144b48bd5018a4b12022c04505ee1fcc200840f059e395c5958418823f2bb44a48be517c2169c0be88a5190e0f6c4ca40a5808202949628127128e2e3c08f41278b7a2bb41b88a62823f1d8c9d386d5063e15cc7cd83310b7a265c531837115da25245f08be5096a29341018f670c6225f42f240a5a58a010402280190966032438e8747014a25a45ea80c58b7a0bfa052c16f07da0bdc3de876b0ed23e6c2d3806b06ae0df419780e1038e1004199406b8daa15cc5768949129e2f8447589351ec2016423685fb0a0a36dc2cd404587da1ef42a98245008a0c74386815d1f7d01161f682f70f7a154c122831d0e92057408f93f11aca156400940418032010402280a500d6050205ec531160902960528a97017a12845658ad915da253c49a948514b502f656c84b30ebe296c2508acb0daa2b64331871f1366143c576895908ca11b44a78947126a07e406288ec814b029405e9317151902f636a80bc818b159436488e0817b03140938a6b017a2a42093c0c50966049c97b8968824f1c7c6b4923f1f5a0dc42098156818b1d749ae40bd86e2440a052c0a518ca2a3465a896917aa10e41e487c4814b1b5425980a5152239d417c8947171e2c5465a8d99260a1d6430c849f160a2ea48308c4706f63c9453f40a586121d7438f80a512d2259c4b58b3317aa246c49a8729026a27f43b88b5f0f3238a429b81d70189029638f875d1ad232d4a038fad0802104c1808a3102ad020e1b88c5c808b0794020804500d708fc09682bd08120292022c0450b7a02f2022c04100323ab495392c509664d1c3ae87c519a23d8c7998949128e14ec289856512362e3c4708771094a235c6eb40418082050456c8acb0e3e198c0228a7113d2296a022c041028201ac2ce801909660c2404184a115a60e6456c8acb0cc61c7c0a086d50f8a256428784371292253c0ea8be1126a2d0c02b94850d4a3aa410388d1088d010600c806b0966049c0228107008200b48e983710f8a253c4a38b43171e05545628acd12b6401c2418a7f05fa172c51e8af102162ea44b79327055105563e28947171e253c49a81548083049c1ca804082af3ccc7b188ff08da211a022c3950966127c21c8041005a474c7a48db31292253c4a38be117ca24d45da8b8f02aa2b1452a87350e660b6c101824d04aa087402286bf0eb23ca42ae84d108c219fc7f886670cca130a0aac75d0e3e1c8c7d68d690b8a104c3d088ff108d010621c8155008208fa0aacf491b6625244a7894717c22f9449a8b8f02aa2b145358a5523de13744f482031d8e11943d3866709860c5a0aac91b0eba42cc3cd82d90b8a04a62c981a0824f006403587bd05ee0fb404181071e16049c38e802d048a079c80e894b28f1049e00c806b01063c2c3c4810723ce16741ca84b3024e08fc097884102523eb4a45836912d2259c4b5848f18c6246c49a88cd07b21c0c714888d1e5904a620080db0719049e8f3859d0966049c5628acd05f225244a78be1126a2d0c33d879912b63aa423684470aca233c472412782522b0c4a5812714f504a61f682f70f7a04a47d6896916662f5458987c503ea4862094c3ed05ee1ef42008fe901b6095c9348bd3123a2ccc5ea8b6715de07d4573408387da0bdc3de80831a320554663832d04ce04a47e5896f1c5e466c5d44155810634641f682f7067e0a74047896504c6162410b41358cc62c4a093c0db08021084211870129163a1400984db090615a42ad40db85ee134a041c3ed05ee1ef445982450c9e079c5d48b0480d701ac04180bd00d6020c2de802c81070e54041823f02820106096804104f5020e87785bd155e2aac70f8a630daa07f2035c3ed05ee020c45982450bf22cac13e806b047e05040da812d07fe068c7b8861d12ce231c48d803d16be095c25c406ba1de0fb417b87bd00d610042078fe91c060cb40c191ae81070fb417b87bd0106050409680db08020e347f483331c062ca206dc23f014b208413d4083a1de1c741f682f70f7a01ac200840f1fd2380c1968183265a29ec523875d1f8901ae2de885080b3238423f401980b20064041806b030a12fa035c06b00b2006404184bd0346036c3a08b2b0fce193c1358591057202943d885b081b71d04738911701b611d41f140db8e821eec0c2869281930bdc1f681348107016400c806b028209c4041827b05b60b1c13d874101924a7c0aa91bd0e26) (ReplayFast.packedGroup 6 0x3a12038c0531596016c569866108721f144a78b43150a01c46378a5a80e3014c56580190082008c21c805b15a62a14028859d09661f144a78b43144a19842b989b312a220a44a488c9114e0bb4035840d14b60b6c066819b088101ae3b28573129e24d44a488c711d62f8440d817b008a17942ff84650bae05cc2cd405b80a62b2c00c8041004610e43e2894f176a127c0728a7114b6080c126821d0d7e10547e593bc80a701040118051003210e43e28947171e253c5a1859d0df212cc4878f9b1ad2174c467805300d60bf402d8ac31c3a2f7c0de8401043a0d540858eba80b70cdc3e2894917c22f744a38b8f1ad2243c7cd85a711c2174c43d894f168624d4259805b0fe6100406d8573018a19840388bf6818b15cc19b887b018a1f1202dc7c512922f845ee890f128e2e3c6b48f9b0ba6177446c8395129e24d446388eb09661d643b1857301da060402d85ff0bae17540b984e708ca166a076c573066e1f1443d8619014a031653480c514a5029606d84230842004c4b785690936042c2ad83fb076d01ae3e28947171e16740358a7b200e2b0a035c7c5128e2e3c99c894917c22f746b4890f1f36169c47085d310f6253c5a1893500d61fcc20792690cc22fdc2b98071808a0294464406b8f8a25245f08bdd121e251c5c78d691f36174c46785dd12a220a458a8be50ec61fbc2498a7d00d629a4171859302ae384c612902d038618c4076875080d71fbc3b187c512922f845ee8947171e35a44878f9b0b4e25444148a5305b605e4407806a80a70104011801908721f144a38b8f01ca014c17e805d0eb2411c0a9405d893e311c73d8ba91d0a2c12029c0410046039400c84390f8a251c58a8b8f00ba332c5338a7b0c32103c029405d8032010401180e5093e10e43e28947171e01446b4890f1f36169c47085dd10b60e544a789351292231c4758be10b3a12cc02e87590fe21fcc2078c7f131605b202ec6bf12521c5486f871b0e3a05bc26d8f61085615cc23685fb0701016608787bd1b050146160874902c9008e01181e4808b169c0c1805d00b1008e02080190966008c0388277025a068c15e8571008a32d44b4896712d6318c49a811906ae0d8421c82c704f60b6c1bc8c4f0f420b140c4871d00a204bc33092531d664f14464856505e607ca028c2f50f7a09ec67080510b0a272406e8feb08ba0fcc99b832c823301c40118045034615c400c84b3057a32d44b6882912d624d44b388c7081204b413b8439058e09ec3de82db189e1e8421d81790e3a1cd41e28195033a1fac312853716ed01fe169937f02f25052022c0710346008c02087590ec61da43b5812f008a25a44b6882900fe0d5c0c881930f7a0d84670827b05b60de40c4831b0e8e437c38980511c0611742c280dd25a101fe15e8409034615c4096807f058e09ec3de82f505b610ec1e283d107060c6c1968e0321bd01fe633841f03f6213ca4b8667023101160208759057a102404a855300fe06440c987bd008a0fd41b08e0104f604d61bc818880ff1dac3b48d150b4e218c2e9887b057a366430c8409012a1d8c3ac8571025a01040be813500fe22ec3cb844102f205120bec553008204bc0968019066e0b1c13d87bd19c20bd402282db0a860fd40e98c47047208cc35c84c70cbe07040d790b9088207d445f8819049901fe3b587691a2a169c43182bd081202542a983311b321d642b8807f05b60b1c022816f026a22ec22081458b7e072209ac1fb083e0af458a81ef109a525c08cc665055d01fe0fd841f10c621bc15e84090ae209dc03f8903117616fc2d08dcb06b222843338631115a051402e805b08da1ccc0e486831842081a03fc1fb083e0d0c4264071804601c403f92c4814b04d402d820480ff16f45448cb512d22f5417f4071a58a008c2de910b15da2e4454484090ed62bb44a88bd5105201c440e85cb00220b6c5264071951210247ad84c4808b1d1c16f80712605008e00c84b3014a09dc09681a30ae2008c022819302fa25a44b3896b12da319c6318935105201fc083812f0cc22fdc92993c50dde049c0d984b507220ba42f28879045e0b6c1018118824f06440c9407f814a068c011804502fa064c096804100320c7c21c81a30ae2259c25a819107a2047430e869d12d2319c40c84b3024e01fc0d0833704f60b6c101824d04aa08cc024883310f906862b88277071a07ec6128f0f043e04ac07a857e824f25b4414896b126a068c13b84b3024e104c13d82db20c605e40d04127896609dc4b5893512da20a40d981a312ce15c409341b388220b4c0bc879b03431cd40ca4127824e17720bec193025a010447e831f020e23f418f812f04ee1be40be4195858a173a0c1c5dd0b4e151c407846d20f905f601588fd0fe235a45e2817d1222167c5fe417d8bba23642e986610ae22f8425a88c90372072c23284510cf614442744045804602940968041008a25ac49a80c90e3a347c13d4023814a068c096804100321d643b187690ed604bc18f866f165605f40c18193032210e4011419186da09ea011c1a30ae225a40c98f0d12da20a4633881916661d8c3b584b30322104c7d885bf04f60b6c1018ec702f209340118877046506460c9896703461dac3b485710662049e093820304f5060e00c8041014a068c3ac87630ed21dac097831f0cde2cac0be896b126a)) (q (ReplayFast.packedGroup 6 0x6741f791170ad611dc29984f109da08d2014c52b00a100061b080230cea0064020814103460e340fd8001057a107c014823f00b202545978ff712d2259c4b6889918ce22b44148c4101ea019c0c983c700063edc675839d0a160a02033c2bd04c21bac02dc39304f5016601187410f760064029c553033a00f46d582c6807b15ac23b8154805315c413b8fad12d2259c4b68c671c3625144148c41186a03dc07a85df10c603fc13d40018ae207ec1c6814104ee008c1ca80290e820a6c02780c9012a1874097819312d225b45dc8001025619b433582e3113220a407a85ff0bf63edc2e14029872a07ec1c6814104ee008c3e8802d047e06d47d6896912ce25b463388c7123620a402981930052187401e85bf04f60b6c0bc843b08820f9c14187030e0a1e9c2708b2f02421d42029cfad12da20a42b88967128a25a4633889905c63ec4612902d195e15ec4278e1301ea177c2f5866910c621f403f81c9113e08c2020d0ef008a014c2188ce7004601043a087bb0032501c6c687590c321c4c38a8059087a1bac6ff90e708aa019c04984fe80b31d0438a87130f76154c0ce84f509f60a546d58073075e16ac0c68187264207a40df8dff022e132c082405380a643ba02bc7410f7619bc38a8b2b0b56030473840538082013c2de8a77155a103c5ef404f80461d0406487bb00321bac3088dff08ee11cc88b8305133a0ae2020c04121dd00a62a982f707da0b7412283bd27e200a479540418082013c8d740518f7606740608610809f103c3f9804592d22f540c540418eba4a9a014c74b179e37ac00e850108c5008e00c84b30082008c2ce843900a609dc0a0812d0052013c19b80af025e1d8c33081910326033402d8573057a32d44b4896b1666318c427893517ee087402b9037026a0112027c3610053014c096814104ee0064020802308721674259804f066e02bc09787630cc200a415e8cb512d2259c4b58b3318c624d44ad8bf70906087402b810f0ae636f44278193206e011416d8123009634b43d0404585e615cc3b18cb512d2318c5fb895b12da20a44b5893512ce231c599830b00b100a609680af025e198413b8439096601442b9805b032600a4427825b109a24cc4b486210c46240c44a8d691c260112014c6610ec60b9c13d82530052080c5cb405b85fa02bc3de83ed01b602941d88d0d0c6a25bc2d8810b06922ea444b832e809f014c09681410032008c020838d03f6013c15e841f00b604bc3308dfb12d2319c631884f1882256c2b980eb0906155c2db405b883e0af40a081fb00b61fcc6358969043a319c115811880b7127c20f82bd028207ec3ac876b1c82087449482c704f631b467b80e905b6186463385b70b6200445d48fb9023a0244089404f80a607ec1c6812d028209dc00c8041004610e42ce84b300a215cc03587f312d2259c4b5896d1666318c4638935105203140978661273208b44ad8bf71a7e213c453830b00ae0b8c02d804f0c4617541bb80b10896050c04b867a809f19842d3807910da119402740c580a60e340a080410046014400c8439025a07ec03587f312da20a44b48c67113215cc13b80e504f6064c101821f05c6384c816835d0c42188c3a8406b82821d643b1812f01ca390413d8193043a0b6c101941f2059014e0298019004601041e4837b06ca03146d980cd094215cc0578a530cc210e42ce84b30ec6037c5248cb512d2259c4b5896d1666318c42788c7126a20a45ee806a819b098c066870b04d9037e05780db014a34342108e850b6e0d2c06f40c586c2014a035c95b17ee0bcc185805700b3016c02c862302960dda02dc6210a7e175202cc2f305e2229403c82d3089606540a484cc80a70064020802308721f144a78b4300a60164565805b015e2b4c035843717fa120c062810f8a62155c2d840c5843a252433085731192423c81b93bc80d7016400c80410046016c0578ad300a62b2c21c84b30eb203342b987670cc22a5c4d987c5128e25242ce80c503de232453882f300d6065c2e58a43060207c421a40cd8aa614c42ab826320ae12242d984fd021e3a0c3ef9320815f017406680ae80b7014c02c8a9715960064020802308721f144a38b15129e2d0c4a48a8505d6310467b80eb043a016c08c8ad30cc22ff424185b7161a155a08ccbdb1c8203363bf8e8480b7006401184390f8a251c58a805300b22a5c5428cf7043a310456587591c822b4c33080eb152e0bac4a488c90ade15cc2ab85b280b3014c00c80410046016c21c87c5128e2e3c4a78b4300b232d43f88619015e2e1424185b70216489a057c05d0a1a2f6a02cc4390f8a251c5c78d6917aa1d643b1805d246e01642e5801105b6294a02cca8f128e2e3c6cc86190aa614c413184bb0b6613f402c8e4480b710e43e28947171e339c6c694070c322f7c21c87c5128e2e3c58a894917aa167402d8a8f14fa0bac20e80718b9602ba02dc7591ad2127c5ed8b050d7e03ac298821d2046291c16d85cb0021014e00c8041004610e43e2894f1686014c565805b15a601c4066843717fa03b610e8483277a0bf40858af112de0d549938ba881bf036c05290370842048c02590bb0f2103365698acb00a210e42598759014a29c4062c7670cc215cc4d987c512a220a44a4859d1192164c174806b14b60b6c28d830f01bd029606d80a50842) (ReplayFast.packedGroup 6 0x3652014c40905ca00a2010c23f005a1d8c13d83eb189e24c4497891b171e2f4c3f98cb504ae10047f482bc800700240a081fb000604bc01081931e4609ea014c02d047e3eb40808966804300240a08003025e1d8c1c6802300421d043f980c912d20af4633805a80430024001812f03f60e340a0823f1f5a25a4631908304f5000e00080230032000c028804e8013000401187bb003212cc3e88029007a00fc00483b30262010c6d98573004226cc5698a5b152e423c53890f90d960b6c1e38ec521ee25244a780d901a619b43358be5115a24d429685e50b1a206c16240219b66014c365876315de2f7c487894f128e24d45c7923f05622924208802105b63ca4470806680a72a3c1588a6880871eec01f805918b62ea408484790689002600c80230f76000401e803f0052014c6d9800915b22b4c52d8a970732423c53890f922461b2c16d83c71d8a25244a785750aee03645f28935058a14b2004cdb31e164d7402186cb15de2f7c668894f128e100430c8b43171e320c91f8483056216dc2d88a4902161ec4004403f8dd6038c0ac803e80a7000401e80290032008c3dd84b305ea00fc02c844d277a3c2c029804280b30a341b5874b08ee0d12029c6cb0b3a2bbc5ef8cd11292253c4a38e750356186448d8b43171e19a43ba8c3b1906087415984830b2e18a42d888d31752123c2c084e327d9010e91b8a53260a0dec5c889d8807b00a400080230032339c01e805100a633cc0218a8515a64be452d404388ae010c5ef914880a700640118001005200f4028874119ce1674130826d0d820d843e28949128e2e3c58a8ca9280e03c45ef862314fa01c454740518e8239cc375849f017e1df46ff80e3021e11dc27f9336807b00a400080230032013c6738b4906c23c2c3f9896917aa2bbc01e404f9ce61bac24f86bb1a7213dc5d48077012225bc089874d17662cac0e783188053000401187bb003200a43a0804f0192015c61e80450606489467181510f21011614d8741008a39c469d8b2b0c2a2ea41894045a22e0fc423b84e50b1248ba01eca5324d22e4c4ec4029804600a4022803d1b65011601187bb00020064014804105fa00fc028804515b22b4c57786cb129e2d0c64180ed1649011617e859d09663c2c0228aef0d962f7c4a78cd1121e10040d58b4300a608741a6835480a706f446984110b2d014601187bb00020064014804105fa00fc259805115a6296c1cc8aef129e24d4596871d0e9e4ef2028c3ed1e1601145ef840106022f0c05c820f18b5011652986e30b7101062988ce2807f1bac24f8c451f5500a61b0800326ca000c00c84b31e1600a457786cb129e251c49a8b43171e1fe48038a7f148e268488e8fad1e520b6c2a28413058a211a001c0190002008c37580bf01c611dc1829117000500a653e8fcf14a5000e375849f12022052000c023003200040018029007e01440208141057a04bc20487630fe625ac4b6893510520b1c3a083570f760984360827b06f20b6c0c487a1051a1574037861308ee0c7473483450a660f1419484f3087e4f2c19d40418032008c0008029000600fc04180510e820d5c3dd844d051a01bc309856b08ee0d1429989b509e64f2c1a98503289500fe9a38141005a06d415e8cb512d624d4163827b06f2313c0c486c1007e0a3403788568053000c01180290e8203242358db306da064a014c00306ae00040118019008205040d181b5005204bc093802d05fa1eec1f6832d04f60cfc2ca82dc8083000c0008023010600f617e83570f760fb4197832d089a038419f82130422023c1fb801b05b9000e0008023003200f40a081a30ae2010415e8409008a01440978763196a25a44b3896b12da226449a882900a601640c983c705ca000c6758dbd180e3edc0a6850a80b31d8c37c82bd081209dc33a87d104c21b0413d82db0b2a05e4162900d10e5014e3a087bb00a501160a082bd081200b411f81b51f5a25ac49a804500b204ba022c7bb0dd60b1c01f885707ea38041e84041807a068c2b8814104ee00040118675003212cc3e880410df21d0414d804f01921874097827b07d6064c02b87631dbe0b6c2ca896912ce25d444c8c63118e145c92980450aca14d429b87910bb604fc1864041807a068c0a080010046006401681b500521e2409780410b2a09ea020c1b5005204bc016804112d624d402ccb2d04f500a601682fd03461eec375802919c623f42c2896b126a09ec16d879f0aba01646f3847708e6445c06383c127e207846ae869480b31bac3dd83ed007e2edc42b80891c02012c256403d807a43ba028c06b00b1011647188e511be072c6ef873e807b008c00c804500a200f4035810d128e2e3c21e80f10c3a1452035c7410f761bac3088dff08ee11cc99b810309fd00f60288023008a1d0400087bb0032154c0ce803d078a36ac02c810d1292251c5f288ad171e03c403592e9021901ae3b187ef1c8a17b454740598aa61d0401e87bb033a1bac3088dff04b211cc99b818d02b21ecc2a1857d188a114c32f4051804601143a0801909660a6c02780c900ae1d640868947171e23f402c404580a216f45578a890eba011465a4067858a1592028c019096601442de8aaf0eba01661258a4d0b5a062a028c019004600040148789021a251c5c780418052154c3dd8e6d260a1864200811b1166)))) (q (q (q (ReplayFast.packedGroup 6 0x31419c800700d6115c01880bd04ee0a6409781fb05c6008433a847d0bfa168c033895d12be25843e38c0b0cd619b463389351052034c06b83b90bbe1794433886d00f602a4367869f0a163294a0a8c26815319b407182090a4202a47bb40e39f324084054c765017501ee39b8739098500c60a28059018a01ac22b8021028a029436583390ae6001c87c807b076619d405f82e31ef625245a088c900620f1c0418433078a17bc2e380930b9602a4050c4b1059500c633690f9129e24d417186cb019200c407e8ec501a617940ed881b03b901c63ad872117a61dbc69f825e80d7031400380fb032203ec09783eb00d603ec03881a3025e02f414c80c5000e0ce423e85fd12ba257c4b08c63126a20a405082bd084a0bf40f58759219e494c810819701c6168c7d1866d098609ec16d82c481c7494c3d382e705d22634352848d074101ae062833901f601c40d18579025e001c11f806b010e4f2407140ff8cc25082038c0fb025e031400380210c6e0fac038835706de0f546f8818880e303ec05e80c5000e0ce423e895f123e24d4097829904ee01c4110823f00d6021c08982a10eb636547148067057a097406982cc80e3031431b80fb017a001c19c847d12ba318c09780a1057a0bf4156875900e1028607d80bd018a001c19c847d12c220a44ab88ab12ba22642fe812f053209dc1728e15027616342d18c1b01a619b41dc8867014209ea07dc14500b203140a280a50d96001c87c83390ae601ec01083b30c6e03ec1e283c70106109417e82ad077a17bca1c90ce81f703140a280a50d96001c87c83390ae601ec31b894f1686008407d8083084a0bf4156812b00e103ee0628145014a1b2c00390f9067215cc03d86f9129e24d44a488ad17ca03241b880210cea0b9487b8c1f0b1a2d0418a80d30242076a03dc94f168602940628007021203fc07d86a300f5028616d80a0828b031400383710672250423e41118bfa2eba038d0cf17a2044410e86ab09061eaa015cd6900562f142ee4017866a005c2e5889918ce034c02b8c2500e222ea07ccd3f0289001637c85fd0ae61a7407c87f10e6e1ce44b489670b0e162c42788c70b5e217c1bb85d51eba113c0cb80050ce505262a6874309ea03541a8414581de1aaa09dc2e507a63e8a09cce7302721d6430c8cd081171bac0458e73093e30543c28e61036101167b980448273127c3758c45027204ea051c6eb014501e6487807902fd04d629885571be1009e012802717de262a031cf9715ca018c2a34131929202cc959412b821230bc1d984331cc104a62fe85a90fa9036606c80950121003e211800e81f303e43f841278b9a02a2090cdfd0111047e917854282371704048406d834a1752000c00100d90466000818e810f000404341178002527a089c001085d043600083a6821300045914069800201a2082c0011dfd040e000821a820300041f440618002018207fc00124ad03ee00084d481ef000460c40f580021a1a078c001254903b600093fe81d700041c240e98002147a072c0012385038e000832481bf000419040db80024c3206cc0011f65033600082c2819300044d740c580020d6a060c00115ad02fe0008a82817b00040d640b1800229ba054c001148102960008ad0812f000456f409380022a92048c0011565023e0008ac88113000452c408380022a5203fcf7306e901ee0008949128e23249f782e300f501e639b86011915000e001807384520aaa038cb8f081e23c43f98bcd0352168407d4057881e07fa010c001004206b409681930f1e09ea010c001036e00845648a6724660dc40008ac900ae056c2fe8439175d015e21c80011592267c5d787c50c0a17f44a4894717aa2eac0598b8f05160cd47cb8a8d071e29ec6718bc50a622aaa010c021020e015c19c801506e21f144a48bab08fa00043e28947067215cc568866121ee213454a82e105c6172c1b98a83148218dc212810b07120ab202bc00123ca304c000810723ca0dc43e2894917c22f744a38b8f129e2d0c4ea8adf15a21b143f986611dba1dd4207841300ae047a010c021002a0dc460980011d721f144a38b150b96171c1b98a41154a18dc24f803b17b62a0c17180a8804301c4609800100e20dc434e89af1d722b7c3e28949128e2f845f28593171e2c5426e8d6900422a0c10d82e3205a0d7c5e68e130b4e0204294887d1d8e08c2010c00106e23ae43e2802115ae016405793a08043251c5c79015004101c66d9800114de2be42fe85bd1a1e298a037c001249101ae00082e5072d019e1f2860701b23e8a02dc00127410166000837280af000433089af14b235d44be87b4806700cc27e832680a7000486240518aae02f2027c5311be101162988289008900864a48be10e3e1cac01040458912160c0b180128087148c27f40418ef6127c054864a807b35643ce402d977a467c00e84fe8053515c09740238ef605a438a892920b2427c22c929f08363ac2000c807000100864a38b8f129e24d44a4891b0251006623284b70bc21ab42ff861f06ed002602382b48007058c2af85828003006401187bb000200240a08003007e00843a08043058e015c6718c3d17520544993804480431eec01f812f0ec609dc016823f0cd200840c98029057a01042b9827b07d60b6c62788411a8224cc498862318c6213c48d87b509c6) (ReplayFast.packedGroup 6 0x341c6ce404d80060e0c17b90371bc2042c007804c805b00b422680c5005a2ba42e3934700ae152203bc6cb22a101862e38061154d01a62e5806880a30d9405f404186f6022201fc559052500b60168059005a016c00180770082028c01f4041805a016c0168059005a023c5768947162a25240418077007e014405f82eb17c2019c02080f701d2163c4644067816e000a028c0510126046c001809302be0c0409340518076016201fc02d00b600b404b808300ee0144375803f017e036c175806f093e3a4c739403f8006019c03b80510f7e00b404b808913b2251c5c7803f01b1019e016807700a202740374051805a025c0418077011e2bb44a38b8f162a014403380bf01b62c2c82280950eb20874720809080cf0144016808f15da251c5c78949012e020c03b857300ce02bc02c40679236023c06080f7021a3eb41cd88c880a300b403b805100b100b60038067005a01dc0628339019625245d590030e3a01d406bc0230161034e7cd8078819736e43e240b3800614c4815810e81631c84240402380061efc0114067805a00c45e08066815b2e347b040a995f229ea016c077005a031419c809f0152062c4a48bab0bfa4b52054c00300ee00b406280a3811602da04fc00306721bac3df877b082e359c84f86b71c6e127424c8506813b000c37582fb011900b621c802d17fe018e0628115067100b6062833900ee00b4031809c805b1dec19c849f1b5e39046be89290c6e1c548d585270059027657692c4811b000c3df842c810b10e4645404f8a96013a03bc07700a601dc02c807700b6031403b805701bd01de03b893b018a0ce43e28949175617f49ed407b80060614237407780ee031419c882312922eac2fe85cb01d901de0628077031625245d583391d124aca03bc11d0966031419c8057104625245d58e891046253c5da894917562a3c4c78a7314921b2c0328ae518ae089c04e806b8a8e20ba033c7c500c725245d5830680af09e4001404d92de2faa010c4072011005e298801598b6000a003c3090007000c0c98191000602f414c819304ee038c0a08339002a07ec1718017072a15cc12485fd00ce25744ab89610f8e302c63388c51052035c069800703463ec413d82db08860724431886710b2166405640078006064c00a81fb017a038c0a083390bfa1f1c06b818901960a64124896110520084003808b04f6082c02682db130204f200bc0210cea000c00a81fb000e038c0a08339032602f434e82bd0166100c45088bd1b9e17f46008eb505023c3a00ac00301c6050419c80bd0532064c13b8007002a0af417280b3117a36bc20281a30af209242fe80670b7e255c09d8c0111562314069858d04f60b6c0fb84430392218c2d385df0c36137c2ea401580ae001a001cdb3000600543718a44802b000c62e8003148a0b6c00a8a710f8a251c5c78d6912a220a405889870b3a018c63f809f1f322f343fa84411eb6005a031c003002a29c43e28947171e35a44a48bab0162261c03280631f3609241ef807880c71f144a38b8f12a220a40018a4500c60bf4003894f05b62ed400a8a710a6201ac6718a6103c601ec516829f26f60232031c003002a29c40588843247e3e343f791a0802f01e431440038006005c02c405785fa02a200bc00300b6000c00b8097000e00840458052802f000c0138003002e02fc207800706e200843e28947171e1fcc022c7591ce6016a00bc003000e00840138017012e059c02d40278dc6022200bc33700060dc4003869d0f8a253c4a38bb5171e35a404482db002e243c7cd85a70ba620b443d80851bb9005e001800706e203c417e853100d61ecc049807b024d000e1b88003002e43bc08483f90671009601380c4802f000c0518371002e009445e89670952103c3f987971f69009600180a317562f9460e83fd0951005e0318003802e36e400b800301460f741b887c5175e25245d58b07004a009e2fe8338804b1c742fc800702224a2c2fe8044802f000c00383710042005c4ec8a5b01163b0200bc0070dd6127c35d894917562c1c38e80770f15000e0518371004219d4003869d0226000c3708a7513260b8c20780168007009405183dd06e2008433a80070d3a1f145d780fd129225442fc853117562f944148b07004e015c38e800325e9044e00380a306e200843758e73093e1d6435d821d02261b8c52382e30769044e00380fd00a1009601286e320dd04464d98aa7150a2a5c3708676804b028c67987ed19ce0f741b887c51d8a2f54012828a815310940bb80868147028c05483dd06e20a5c084c9490315028e05483dd06e2008400380a302221b8c6dc816714b5028e0548021000e03f43718db901463b0207ec3dd06e21f145d78949128e25443018bab17ca2e3c4148f9705a23a8c07dcd6900f1038e3f680c4815302a41d480a906720f741b880070f8a2ebc4a485f917562c1c38e80e300c64a2c039800302c6108c08f406386e21f144a48bab1f2e0f745d78b070a3a2f9416889511052251c5c7894f126a2f5475180630d5e0cc42de88ff1e522932071c37102621f12054c007015201446dc40a98a620ce400383710f8a25245d580b3160e1c7494980a905fa338c03d829f001e01cc56c806b248d02a609a8dd480f714c46f8832b08420a22035c00700421bac09c8423222100c619c80c4800f)) (q (ReplayFast.packedGroup 6 0x4bc3b18ae52006003400f8b6d07c2151c015801703450106000800f005a04bc0a087630966003438e82210e7209ec1f582db009a068c2b88041009e17f430e88fd057625d44b3896b07c2231c49a85d50a6e0652027c001029203541d8801a80830004007802d05b6050415e8101079a102465a8607008225ac4b68865126a20a40ca843b087e01f4479404d801e0004110871d002e000c2fe8100801b0004097812d01d6041c3308339001a00de000800f025a0efc32a400d809a0f44007802d000203ac19c804d034615e413d812f025a19843988107001a0af4a1f83cd006e03fc4ae895f12ae424417982f1166624d44628e6311da144c00c404d8002003c13d812301d60ce4097812d0cc21cc40838057009617f43ea8ffb12be118449a88c309b1011600788f10b5e259a021c00f079a101c0a5839e8083003c01686050c0e151a01bc00f270a3e12016c00104ed003e05e8001801e0004033400f80ee0004033800e804f1dec05780ce801f0004007805280230ce404a8ce30b0a009a007c02d018a0ce40078095000202bc0088087245625245d58249078a049c05c80cb0852367c86b83d112de0f8a008c02d001e025400080af002200dc09380b917960f4401ccba9022100de0628001002248ac4a48bab174e0ce2008c0c50672003c04a8001005a338c0088585004e1d0c06d851908ce3c52013c09519c610940578433136a0dfc1aa90cf0242030a00ec0150a8608e4078401b81b602bc06583bb02ba42d2008c095000200b405780030f661d0c5d480db01d203c41a38d3a8007025400b8ce31752054400e800300863f62007c00100a60004033800f0672000422680110bfa20fa008c73100023aea007c0690003006c01380390022000400d800f00a21f144a78935006e011407a4037805a0004007801b0081004600d806f00360044000800f00a200b43e280370082022c02d4041812a02bc06687b3048201e2008c01b000200b4057808d00b1000600d800f00a21f144a4894f128e25445ea8be1126a2e3c4148089009a03d447687590a7a01642ae801b05b6023c028811d005a167402780110c6e201420084271b3e11040e0865f0082029465d80991ac200045d4847b014e051a020c97120fa144c0204011812e040c6b48010809f02fc19c8097020635a447884411eb618a2026c01b0112003c02887c512a220a44a38b15129e2d0c4a4808f017e0324016871d01ca1ccc39a80410802040c205840d00fe02943308227009a31bc5fd80910eca122c29285a4809b19840828c6e8083006c16d80c9005a0e548d0817901bd00e600d8058806f251c5c78bd50036014408e8097020635a43f987950021003e00d8059003600b401b800d012e027405780e11bc2042c03a800f080201045ef8083014900de00d8059013a00b405780e11bc2003c0278bea8037006c01c83a8803716f400d80310072442c08a401b8072006c3988037009a16f438e8aab0232008c55a404d8b7a00dc0188039023a29dc1b292c7128e2f545c78a4d14ee35a416d840f002100de01c802d003604c4390871d009a00dc9538f731eba357c009401b806201dc02a80390bfa16f48858c8a801b02bc04e8087084a0d3c07b90cf12460dfc9e58e47061a00340c3801a80ab00e408e806115d2245c4a4894f17562ed402a87370e720f3c25493a70b8e018e032806a80c3013404a871d007200b404e80370a1200c439c8061010e40e467185851369018601c90ef00724d1c01c818b121e25244a38bab171e01541c7843c809b00e439892c48073018402680391b72022c0624039805a02bc030804d00f602cc01c8ae90229013603b802d00c2013401c8ae900c501e60788ba8807300b403080af0e3a01e401c807b01ae01e4030871d007200b4057807b15d236e405980950bfa2ebc1e280b11f5e0ae203dc09502c2038203cc077005a018403d818502122ea403c811f0c6e4f7a03cc5c700f101ee0168061009a1c7401885fd15d22ebc1e28095015e12cc03c863721aa4b0c0ba82430226028c00191cf0182397203cc02d00c20134018811d15d217f45d787c5129e2ed42b9894911d622744a88829118e0a4439b807907c215442c5883110d20124049937f00f62b4c62b8a5a80f71f144a38b8f01a501e63e28947171e2a141f08f9b01f501ae0358c56809b013403d4061806201840428079005a1c740728f73026a3a147e58b0502a2004a03cc061006201e4042c5fd010901e60838061006200b4057871d01ca17f409a8ae901522ebc1e2829100f2528431b85ef21aa028203cc10715d21f144a48be1015a251c5c78f9b07c201e209ac73127b101e680c807880c300b4057809d009a03846f0810b00ea003c2128beb1d0a16dc2538060810b2ba40424131884603da095c48b0069000e1a28002824f0a8c0014037806e000a03ac1f10005001e003807482430e94001400d801a000a08fc90b0005046e25580028227083c00141119b02000a06ec0dd0005043e8098002821b0c040014109895e000a07ecfbf000503de5a6800281e30c8c00140eda78e000a074d2e10005038681b800281bf001c1f340db9faa000a06ccfd10005032e64880028183038400140b785ea000a057c2f70005028e1088002813b0e0c00140958f7e000a049c1c9033e06641bb40838472) (ReplayFast.packedGroup 6 0xaf41798019040209ea006c031001e0024002802d018a000400385fd107a2574599812d200a0ffc2228ffb0e522c840d3895f126a255c2b9875f0eb2003404381fb02d623942b288ed04f50036000800300ba107a004c005000208fa003c005001e00041104005801e000c000802d00161be413d8017000e00143f683390ef617f400680230e3a34243ea816f12ba257c4ab8961103224d44628829004e0d8416d8401084e367c214844105aa14d488d81a70dca13ac627856300be151c49688650ef20024049400d800600140038425004d0016000800f000600b40038395002e19d413d814105b600840d1800d0c3a006c0fd838d06c205c44b3896d1756231c414817905aa01142fe8ae50eb23d741bb858b000a065c42f82ef029d006e000800f0042068c006857902821874003801700361c743a1809b0252036c200813f0195006e000800d000e005c04a8ce3004216140d184bd0006001c7b98017012a1bac3088e6b08ee11cc21180db071500360018007015e005c00e800d0e86342406d801b02ba4fc45e580fd179e150c387845e801b000c00b8007003a02bc0398f7302c6052401f80db1e322f2c1358543001900860018001001e09ec16d8007015e005c04a808d1f5603c41398239046e3c641c6836120f1001e0018001001e002c00b827b0df20af406287ed0672027c0d386e5000e00840fd841f06c240c445f88bd1182319c4568935008613ac62785610079008600180290042005c062809f0ef60ce404a80b7002a161422490591cf61adc1ba834701d900a60018021002e031404f877b02d21c5475886bf1c6e4a7c08d402180060004007827b05b6001c06282bd1b5e07ec1b08db0800f000c00b80c50e3a001c01140178006031400b80211b3e00a482c80e7093a0492014c00f0006000409680c504f600842008017084a0d8426483c50852109c3bd8339125208f438a80fd022e1622010c003018a009c00bc00f0002000c062877b025a09ec15e8017024a1ae4a1f8961105240c40fd8daf135a44ca00bc00f0002002c15e80c50fda04b4398843904f61be4a1f83cd22be257c4b08935105223b4818855d0a7a07ec00b818906f20084202879c802f0004001877b232e02dc13d82db013a44dc1ba863d0026100424e855b09f210fc82c8c4703820d2c06e8136801b06ec019400b8d3a000e00780010006002c00b81a700520004006402985ae0904078803903a1005e0008017001b003413d40178002003c01684b30016000c0fd812f04f60b5c1f583610482089c0788017067200e42fe81a300521f544ae895f18ce318c49a889b165a20d429e802b0ba60f5c222812b0d5100ae000800303f610345bc40298002003c005800305ae09040788039034616fc000800f005a09ec09783eb00060d8416b80170016090407880390e6e1ce40d180af012a09fc19c81fb005200ac40f89571102018a015c001005a04bc00181fb044e0b6c205802b18ce318c63786ab01f24042015c001001e00b400181fb081617f447c893312ba1e84032802e8053003c000802d0e3a002c00182d7048203c401c81a3015e025413f812f03f609ec113836107d61d643b287670e26136c014802b18ce318c34083410f4e0bb407786a880570004007802d002e0ce40018361025e23e44018011103500a6000802d001e04bc3b387650e6e1ce4001836107d609ec0fd840d0176169c2a3882d00ca01244ae881918ad005e000812f000607ec13d822706c20fac0a0838d0ec60e8c7a0400d801e000411f8221000600a40fd400b805a0004007800303f604bc09680eb020e1cc43308339001a0e542fe84451ff61f5417782ed08ca11b44ae895f12ae17ac0058c63126a247c15388c51126237475483a10022139c3ad8e2900e1004600785fd0ae601b4737400d8002003c01680eb067204b43988107000607ec09782bd083e50fc1e68403231603fc4ae895f12ae42445998c63126a22ac5b38ea9073a075c2f140038002000c0d3800d012a02dc3d981d1000600345d481850211000e0078001016e04bc00b83390bfa000c3ea895f126a004415e8087084a09ec596875903d50046000800f002e0ce42fe80030faa257c49a812f002208fc6e9827a8023003c00083cd002e0ce42fe80030faa257c49a800d012a02dc09787b304f62cb43ac80110b0a00ac1e8800f000200343a18017067202dc04a87b3000604bc2fe87d512be24d413d8b2d0eb200442c283eb11da157404e80ed1fbe03649e5869108b6133a015c00f0002000c0978017067217f43ea895f126a003413d8b2d0eb20b6c05b80950f6625844148713136a11740618fdf06aa0d5c8214011a32e02dc04a87b30c6e0f548688805069225ba001c00f0002005c006871d044200ac15e8003002100ae0078001005a0034110827b05b604bc1f580b7002e02543d987370e721c8438e83390bfa15cc2598e8912ba257c4ab896118c624d4462882900561e8402081a324a6013475986ac809b003c2fe8e6f06ee150458884e680830004007802d0f420f3419c84b307aa015c1ab81891e42101421d802f8a8e065401785370ba900ae007802d0bfa15cc3ac87650ece1c4c26d8e6f0baa069411d401f801e0f347f187da802f000409781410ec6010413d82db165a24c44978bab171e0fac007802d0002))) (q (q (ReplayFast.packedGroup 4 0x19a008c031018a000c00686eb012a1d6473986b7093a126408780110f66367c2c280c706fe006609983c28023000c000800f000e00b40048031001a1d6473985fd1956255c462895f123e0af400c841f015619c437e86ff002239bc0a6881680330314001800d0dd61d6400bc6b7093a44f442480f700cd003621c8031001e002400280c5000200b400b81a30af200341ff812d0bfa20f47fd895d12be255c5998935123e40149b48b5f03ae00641ca808716ca07ec0b5888e8033001c0078001001a0af48af827a802f0004018800507fe005c5e08036802f10e4003800f001200140628001005a00c400683ff025a15cc2fe883d21ba3fec4ae895f0a2611945998935123e40149b48b5f1fce0a94143801703ae13841ca808704be07ec449888f006a02042c385eb01e6050c06880b4802f00140078031000e002407180c5000600b4000812d0bfa20f44ae8b33200a00344af893526d20a1c48f8b5f054a0ffc7fd846521ba144c4b089570ae612cc2ce82bd0cb232f412e856502f6238c0d4803b083e1972006c4390012001c0078005018a0004018802d001604b41ff85fd1ff6119441e895d166640143948b2112ae231447785730ec21d7c22281d9001a068c00b808703f605ac17782af0ba6187c2488010802f00b4018800103b2) (ReplayFast.packedGroup 3 0x68c00884bc8017001c004800f00020054655895f126a0eac004800f000e000400a8cab0ebe1d840098003018a003c000800b12c220a44ae88190022069c19b815f04f604341e682db03123e0c0238379080e20aa00ac025001d00460188005018a000c00680950dd6006c00880af010e1ecc2c290d3093a12646cf80c700320862008c031001e001c00085fd057a0044009c1fb0c8209ea008c00f001200c40008003000e031415e8011003600342fe8cab12be24d4375801504f6161416d879f0aba005c3c287871092004c07b818900960de4256801f0186031c0e08284802f000c00b80c480370314001800d0116)) (q (ReplayFast.packedGroup 2 0x4003800300260054655836704f5000e0008011034e1d640e880050012000400180c5000e003c0168031001a004c00580870022069c01c8015167e028c655827b06c2466c4af895712c20b6c7838935118a20a420084eb02f20b5422085630b161724434809280270004008824f034d002e00082bd0016) (ReplayFast.packedGroup 0 0x9001e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477835 : (runProg 6 (evenMask 217) (s2477835,get4 s2477835 0) p2477835).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1_H2_R1_H1_R1_H2_R1.H1 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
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
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z880 := (m.upC 17 1 [16, 25, 49] (by decide))
  have Z889 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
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
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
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
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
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
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1722 := (m.upC 33 1 [32, 35, 49] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1731 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1810 := (m.upC 35 0 [33, 39, 43] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1817 := (m.upC 35 0 [39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2232 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2243 := (m.upC 43 0 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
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
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2407 := (m.lowC 46 0 [47, 42, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2580 := (m.upC 49 1 [51, 53, 17] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2974 := (m.upC 57 1 [56, 59, 49] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2981 := (m.upC 57 1 [56, 49, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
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
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3864 := (m.bitC 59 5 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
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
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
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
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h42 h44 h56 h58 h59 h61 h84 h106 h112 h113 h123 h125 h128
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u108 := (R u44 Z2223 44)
  have u48 := (R u112 Z2435 112)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2477835 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R u128 Z3247 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨Z858,Z3986,Z858,Z858⟩,Z1534,Z2337⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3508,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1063 6),Z4074,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1745 u106 106),(R Z2566 u58 58)⟩,⟨⟨Z501,Z3773,Z501,Z501⟩,(R u121 Z1258 121),(R Z1901 u69 69),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3904,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1399,(R u57 Z2083 57),Z2846⟩⟩,⟨⟨⟨Z35,Z3331,Z35,Z35⟩,⟨Z902,Z4010,Z902,Z902⟩,Z1571,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3574,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1105,Z4108,Z1105,Z1105⟩,Z1783,Z2607⟩,⟨⟨(R u44 Z534 44),Z3811,(R u44 Z534 44),(R u44 Z534 44)⟩,Z1306,(R u70 Z1935 70),(R u56 Z2755 56)⟩,⟨⟨(R u7 Z697 7),Z3926,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1452 u61 61),(R u44 Z2177 44),(R (R u56 Z2884 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3382,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z948 u84 84),Z4030,(R Z948 u84 84),(R Z948 u84 84)⟩,(R (R u32 Z1612 32) u64 64),Z2420⟩,⟨⟨(R u65 Z408 65),Z3617,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1150 71),Z4139,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1826,Z2647⟩,⟨⟨Z583,Z3839,Z583,Z583⟩,(R Z1347 u59 59),(R u7 Z1973 7),Z2784⟩,⟨⟨Z739,(R Z3946 u84 84),Z739,Z739⟩,(R Z1479 u125 125),(R u44 Z2231 44),(R Z2998 u106 106)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3447,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1027 u5 5),Z4051,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1693,(R u57 Z2490 57)⟩,⟨⟨Z459,Z3689,Z459,Z459⟩,Z1216,Z1866,(R u56 Z2664 56)⟩,⟨⟨Z619,Z3879,Z619,Z619⟩,(R u32 Z1380 32),(R u56 Z2017 56),(R u56 Z2810 56)⟩,⟨⟨(R u1 Z808 1),Z3968,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u32 Z1497 32),Z2307,(R u128 Z3197 128)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u128 (R u112 Z3296 112) 128),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z868,Z3992,Z868,Z868⟩,(R u32 Z1538 32),(R u112 Z2357 112)⟩,⟨⟨(R u71 Z308 71),Z3515,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1754,Z2580⟩,⟨⟨Z507,Z3780,Z507,Z507⟩,Z1269,Z1905,(R Z2726 u61 61)⟩,⟨⟨(R u70 Z668 70),Z3908,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1417,(R u121 Z2107 121),(R Z2853 u120 120)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3339,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z911,Z4014,Z911,Z911⟩,Z1576,(R Z2404 u48 48)⟩,⟨⟨(R u1 Z370 1),Z3581,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1118 7),Z4123,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1794,(R Z2618 u59 59)⟩,⟨⟨Z556,Z3823,Z556,Z556⟩,Z1312,(R u70 Z1944 70),Z2759⟩,⟨⟨(R u7 Z704 7),Z3930,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1456,Z2207,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z163,Z3388,Z163,Z163⟩,⟨Z958,(R Z4034 u84 84),Z958,Z958⟩,(R u1 Z1647 1),Z2425⟩,⟨⟨Z417,Z3625,Z417,Z417⟩,⟨(R u71 Z1156 71),Z4151,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1832,Z2651⟩,⟨⟨Z590,Z3859,Z590,Z590⟩,Z1354,(R u71 Z1988 71),Z2788⟩,⟨⟨(R Z761 u48 48),Z3950,(R Z761 u48 48),(R Z761 u48 48)⟩,(R u32 Z1483 32),(R u44 (R u42 Z2238 42) 44),(R u128 Z3091 128)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3472,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1037,Z4057,Z1037,Z1037⟩,Z1705,(R u57 Z2499 57)⟩,⟨⟨(R Z473 u106 106),Z3707,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u57 Z1226 57),(R Z1876 u5 5),Z2675⟩,⟨⟨(R Z628 u69 69),Z3883,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1384,(R u112 Z2042 112),(R u56 Z2814 56)⟩,⟨⟨(R u65 Z824 65),Z3974,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1512,Z2315,Z3201⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3318,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z880,Z3998,Z880,Z880⟩,(R u32 Z1543 32),Z2365⟩,⟨⟨(R u71 Z312 71),Z3522,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1769,Z2586⟩,⟨⟨Z519,Z3786,Z519,Z519⟩,Z1277,(R u6 Z1915 6),Z2742⟩,⟨⟨(R u70 Z677 70),Z3912,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1426 u84 84) u96 96),(R u42 Z2124 42),(R Z2857 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3353,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z921,Z4018,Z921,Z921⟩,(R Z1582 u96 96),(R u112 Z2411 112)⟩,⟨⟨(R u1 Z385 1),Z3596,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u7 Z1126 7),Z4129,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1798,Z2627⟩,⟨⟨Z565,Z3827,Z565,Z565⟩,Z1319,(R u70 Z1951 70),(R u56 Z2764 56)⟩,⟨⟨(R u71 Z720 71),Z3936,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1462,(R (R Z2217 u108 108) u123 123),(R u121 Z2944 121)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3417,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z975,(R Z4041 u84 84),Z975,Z975⟩,Z1661,(R u128 (R u112 Z2469 112) 128)⟩,⟨⟨(R u42 Z428 42),Z3649,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨(R u56 Z1170 56),Z4156,(R u56 Z1170 56),(R u56 Z1170 56)⟩,(R Z1847 u108 108),Z2656⟩,⟨⟨(R Z602 u5 5),Z3864,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1372 u123 123),(R u71 Z1999 71),(R Z2801 u120 120)⟩,⟨⟨(R Z786 u96 96),Z3956,(R Z786 u96 96),(R Z786 u96 96)⟩,Z1487,Z2278,Z3158⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3491,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1045,Z4062,Z1045,Z1045⟩,Z1720,(R u57 Z2506 57)⟩,⟨⟨Z484,Z3719,Z484,Z484⟩,(R u57 Z1234 57),Z1883,(R (R Z2695 u84 84) u120 120)⟩,⟨⟨(R u6 Z635 6),Z3896,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u32 Z1388 32),(R u57 (R u42 Z2067 42) 57),Z2820⟩,⟨⟨(R u65 Z835 65),Z3978,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1517,(R Z2325 u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3322,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z895 u84 84),Z4004,(R Z895 u84 84),(R Z895 u84 84)⟩,Z1550,Z2382⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3566,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z4103,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1775,(R Z2591 u113 113)⟩,⟨⟨Z525,Z3801,Z525,Z525⟩,(R Z1294 u58 58),(R u6 Z1923 6),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u7 Z688 7),Z3920,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1433,(R u44 (R u42 Z2132 42) 44),(R (R u56 Z2880 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3375,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z939,Z4025,Z939,Z939⟩,(R u32 Z1589 32),(R u112 Z2415 112)⟩,⟨⟨(R u65 Z399 65),Z3613,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1142 71),Z4134,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u44 Z1810 44),(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R Z577 u108 108),Z3832,(R Z577 u108 108),(R Z577 u108 108)⟩,Z1333,(R u7 Z1965 7),(R u56 Z2768 56)⟩,⟨⟨(R u71 Z729 71),Z3942,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1471,(R Z2222 u123 123),(R u121 Z2976 121)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3441,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1013,(R Z4046 u84 84),Z1013,Z1013⟩,(R u65 Z1679 65),(R u112 Z2476 112)⟩,⟨⟨(R u42 Z440 42),Z3663,(R u42 Z440 42),(R u42 Z440 42)⟩,⟨(R u56 (R u32 Z1178 32) 56),Z4161,(R u56 (R u32 Z1178 32) 56),(R u56 (R u32 Z1178 32) 56)⟩,(R Z1851 u108 108),(R u56 Z2660 56)⟩,⟨⟨Z612,Z3874,Z612,Z612⟩,(R u32 Z1376 32),(R u71 Z2004 71),Z2806⟩,⟨⟨(R u1 Z800 1),Z3962,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u32 Z1492 32),(R Z2301 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3500,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R Z1055 u69 69),Z4068,(R Z1055 u69 69),(R Z1055 u69 69)⟩,(R Z1741 u106 106),Z2551⟩,⟨⟨Z495,Z3737,Z495,Z495⟩,(R u121 Z1251 121),Z1890,Z2700⟩,⟨⟨(R u6 Z647 6),Z3900,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1392 32),(R u57 Z2076 57),Z2832⟩,⟨⟨Z849,(R Z3982 u84 84),Z849,Z849⟩,(R Z1529 u96 96),Z2329,(R (R Z3236 u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3257,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z860,Z3987,Z860,Z860⟩,(R u32 Z1535 32),Z2339⟩,⟨⟨(R u71 Z301 71),Z3509,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1065 6),Z4075,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1746,(R Z2567 u58 58)⟩,⟨⟨Z503,Z3775,Z503,Z503⟩,(R u121 Z1260 121),(R Z1902 u69 69),(R Z2722 u61 61)⟩,⟨⟨(R u70 Z661 70),(R Z3905 u84 84),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1404,(R u121 Z2102 121),Z2847⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3333,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z903,Z4011,Z903,Z903⟩,Z1572,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3575,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1110,Z4110,Z1110,Z1110⟩,Z1784,Z2610⟩,⟨⟨(R u44 Z537 44),Z3816,(R u44 Z537 44),(R u44 Z537 44)⟩,Z1307,(R u70 Z1938 70),(R u56 Z2756 56)⟩,⟨⟨(R u7 Z700 7),Z3927,(R u7 Z700 7),(R u7 Z700 7)⟩,(R Z1453 u61 61),Z2181,(R (R u56 Z2885 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3384,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z949 u84 84),Z4031,(R Z949 u84 84),(R Z949 u84 84)⟩,(R (R u32 Z1613 32) u64 64),Z2421⟩,⟨⟨(R u65 Z409 65),Z3619,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u71 Z1152 71),Z4147,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1828,(R u56 Z2648 56)⟩,⟨⟨Z584,Z3841,Z584,Z584⟩,(R Z1348 u59 59),(R u7 Z1974 7),Z2785⟩,⟨⟨(R u32 Z742 32),Z3947,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1480 u125 125),(R u44 Z2232 44),Z3052⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3469,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z1032,Z4053,Z1032,Z1032⟩,Z1696,(R u57 Z2493 57)⟩,⟨⟨(R Z469 u106 106),Z3690,(R Z469 u106 106),(R Z469 u106 106)⟩,(R u57 Z1220 57),Z1869,(R u56 Z2665 56)⟩,⟨⟨Z622,Z3880,Z622,Z622⟩,(R u32 Z1381 32),(R u56 Z2023 56),(R u56 Z2811 56)⟩,⟨⟨(R u1 Z809 1),Z3969,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1499,Z2309,(R u128 Z3198 128)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u128 (R u112 Z3302 112) 128),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z870,Z3995,Z870,Z870⟩,(R u32 Z1539 32),(R u112 Z2358 112)⟩,⟨⟨(R u71 Z309 71),Z3517,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1760,Z2581⟩,⟨⟨Z510,Z3782,Z510,Z510⟩,Z1271,(R u6 Z1909 6),Z2729⟩,⟨⟨(R u70 Z670 70),Z3909,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1422 u84 84) u96 96),(R u121 Z2109 121),(R Z2854 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3341,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,(R Z4015 u84 84),Z913,Z913⟩,Z1578,(R Z2407 u48 48)⟩,⟨⟨(R u1 Z373 1),Z3589,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1120 7),Z4125,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1795,(R Z2619 u59 59)⟩,⟨⟨Z558,Z3824,Z558,Z558⟩,Z1316,(R u70 Z1947 70),Z2760⟩,⟨⟨(R u7 Z706 7),Z3933,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1457,Z2209,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩,⟨⟨⟨(R Z188 u84 84),Z3390,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z972,(R Z4036 u84 84),Z972,Z972⟩,(R u1 Z1653 1),Z2427⟩,⟨⟨Z421,Z3635,Z421,Z421⟩,⟨Z1158,Z4152,Z1158,Z1158⟩,Z1837,(R u56 Z2652 56)⟩,⟨⟨Z596,Z3860,Z596,Z596⟩,Z1365,(R u71 Z1991 71),Z2796⟩,⟨⟨(R u112 Z769 112),Z3951,(R u112 Z769 112),(R u112 Z769 112)⟩,(R u32 Z1484 32),(R u44 (R u42 Z2239 42) 44),Z3093⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3473,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1039,Z4058,Z1039,Z1039⟩,(R u42 Z1707 42),(R u57 Z2502 57)⟩,⟨⟨Z474,Z3708,Z474,Z474⟩,(R u57 Z1229 57),Z1879,Z2676⟩,⟨⟨(R Z631 u69 69),Z3884,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1385,(R u112 Z2048 112),(R u56 Z2815 56)⟩,⟨⟨(R u65 Z826 65),Z3975,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1513,Z2317,(R Z3209 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z889,Z4001,Z889,Z889⟩,(R u32 Z1544 32),(R u112 Z2369 112)⟩,⟨⟨(R u71 Z313 71),Z3524,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1089 70),Z4087,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1771,(R Z2588 u113 113)⟩,⟨⟨Z521,Z3787,Z521,Z521⟩,(R Z1291 u58 58),(R u6 Z1918 6),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u70 Z679 70),Z3915,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1427 u84 84) u96 96),(R u42 Z2126 42),(R u56 Z2862 56)⟩⟩,⟨⟨⟨Z88,Z3357,Z88,Z88⟩,⟨Z924,Z4020,Z924,Z924⟩,(R Z1583 u96 96),(R u112 Z2412 112)⟩,⟨⟨(R u1 Z386 1),Z3602,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u7 Z1127 7),Z4130,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1799,Z2630⟩,⟨⟨Z570,Z3828,Z570,Z570⟩,Z1320,Z1952,(R u56 Z2765 56)⟩,⟨⟨(R u71 Z723 71),Z3937,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1465,(R (R Z2219 u108 108) u123 123),(R (R (R u121 (R Z2945 u113 113) 121) u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3422,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z976,(R Z4042 u84 84),Z976,Z976⟩,(R u65 Z1670 65),(R u112 Z2470 112)⟩,⟨⟨(R u42 Z431 42),Z3651,(R u42 Z431 42),(R u42 Z431 42)⟩,⟨(R u56 (R u32 Z1172 32) 56),Z4157,(R u56 (R u32 Z1172 32) 56),(R u56 (R u32 Z1172 32) 56)⟩,Z1848,Z2657⟩,⟨⟨Z607,Z3866,Z607,Z607⟩,(R Z1373 u123 123),(R u71 Z2000 71),(R Z2802 u120 120)⟩,⟨⟨Z792,Z3959,Z792,Z792⟩,Z1488,Z2280,Z3178⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3495,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1048,Z4063,Z1048,Z1048⟩,Z1722,Z2511⟩,⟨⟨Z486,Z3721,Z486,Z486⟩,(R u57 Z1235 57),Z1884,(R (R Z2696 u84 84) u120 120)⟩,⟨⟨(R u6 Z638 6),Z3897,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1389,(R u57 (R u42 Z2070 42) 57),Z2821⟩,⟨⟨(R Z840 u113 113),Z3979,(R Z840 u113 113),(R Z840 u113 113)⟩,Z1525,(R Z2326 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3325,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z897 u84 84),Z4005,(R Z897 u84 84),(R Z897 u84 84)⟩,Z1552,Z2393⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3568,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z4104,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1777,(R Z2592 u113 113)⟩,⟨⟨Z526,Z3803,Z526,Z526⟩,(R Z1295 u58 58),(R u6 Z1924 6),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u7 Z691 7),Z3921,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1439,(R (R u42 Z2142 42) u58 58),(R (R u56 Z2881 56) u64 64)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3376,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z942,Z4026,Z942,Z942⟩,(R (R u32 Z1609 32) u64 64),(R u112 Z2416 112)⟩,⟨⟨(R u65 Z402 65),Z3614,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1144 71),Z4135,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1812,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨(R Z578 u108 108),Z3833,(R Z578 u108 108),(R Z578 u108 108)⟩,(R Z1344 u59 59),(R u7 Z1967 7),Z2770⟩,⟨⟨(R u71 Z730 71),Z3943,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1476 u125 125),(R u44 (R u42 Z2225 42) 44),(R u121 Z2977 121)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3443,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1019,(R Z4047 u84 84),Z1019,Z1019⟩,(R u65 Z1681 65),(R u128 (R u112 Z2477 112) 128)⟩,⟨⟨Z442,Z3665,Z442,Z442⟩,⟨(R u56 (R u32 Z1181 32) 56),Z4165,(R u56 (R u32 Z1181 32) 56),(R u56 (R u32 Z1181 32) 56)⟩,Z1852,Z2661⟩,⟨⟨Z613,Z3875,Z613,Z613⟩,Z1377,Z2005,(R u56 Z2807 56)⟩,⟨⟨(R u1 Z802 1),Z3965,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u32 Z1493 32),(R Z2302 u61 61),(R (R Z3182 u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3501,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z4070,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1742,(R Z2562 u58 58)⟩,⟨⟨Z496,Z3754,Z496,Z496⟩,(R u121 Z1252 121),Z1892,Z2707⟩,⟨⟨(R u6 Z648 6),Z3901,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1393 32),(R u57 Z2078 57),Z2843⟩,⟨⟨Z852,Z3983,Z852,Z852⟩,(R Z1530 u96 96),(R u42 Z2334 42),(R (R Z3237 u59 59) u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3263 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z863,Z3988,Z863,Z863⟩,(R u32 Z1536 32),(R u42 Z2346 42)⟩,⟨⟨(R u71 Z302 71),Z3510,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u6 Z1067 6),Z4076,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1749,Z2578⟩,⟨⟨Z504,Z3776,Z504,Z504⟩,(R u121 Z1261 121),(R Z1903 u69 69),(R Z2724 u61 61)⟩,⟨⟨(R u70 Z664 70),(R Z3906 u84 84),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1405,(R u121 Z2104 121),Z2849⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3335,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z905,Z4012,Z905,Z905⟩,Z1573,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3577,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1113 7),Z4111,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1786,(R Z2615 u59 59)⟩,⟨⟨(R u44 Z540 44),Z3817,(R u44 Z540 44),(R u44 Z540 44)⟩,Z1308,(R u70 Z1940 70),(R u56 Z2757 56)⟩,⟨⟨(R u7 Z701 7),Z3928,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1454 u61 61),Z2185,(R u57 Z2926 57)⟩⟩,⟨⟨⟨Z141,Z3385,Z141,Z141⟩,⟨Z952,(R Z4032 u84 84),Z952,Z952⟩,Z1640,Z2422⟩,⟨⟨(R u65 Z411 65),Z3620,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1153 71),Z4148,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1829,Z2649⟩,⟨⟨Z586,Z3854,Z586,Z586⟩,Z1351,(R u7 Z1976 7),Z2786⟩,⟨⟨(R u32 Z745 32),Z3948,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1481,(R u44 Z2233 44),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3470,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1034,Z4054,Z1034,Z1034⟩,(R u42 Z1701 42),(R u57 Z2496 57)⟩,⟨⟨(R Z471 u106 106),Z3691,(R Z471 u106 106),(R Z471 u106 106)⟩,(R u57 Z1223 57),(R Z1874 u5 5),(R u56 Z2666 56)⟩,⟨⟨Z625,Z3881,Z625,Z625⟩,(R u32 Z1382 32),(R Z2033 u48 48),(R u56 Z2812 56)⟩,⟨⟨(R u1 Z811 1),Z3970,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1500,Z2311,(R u128 Z3199 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u128 (R (R Z3312 u96 96) u120 120) 128),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z876,Z3996,Z876,Z876⟩,(R u32 Z1540 32),(R u112 Z2359 112)⟩,⟨⟨(R u71 Z310 71),Z3519,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1763,Z2582⟩,⟨⟨Z513,Z3783,Z513,Z513⟩,Z1274,(R u6 Z1912 6),Z2730⟩,⟨⟨(R u70 Z673 70),Z3910,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1423 u84 84) u96 96),(R Z2112 u106 106),(R Z2855 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3351,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z4016,Z916,Z916⟩,Z1579,(R u112 Z2409 112)⟩,⟨⟨(R u1 Z379 1),Z3591,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1122 7),Z4126,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1796,(R Z2620 u59 59)⟩,⟨⟨Z559,Z3825,Z559,Z559⟩,Z1317,(R u70 Z1949 70),Z2761⟩,⟨⟨(R u71 Z714 71),Z3934,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1459,Z2211,(R u121 Z2933 121)⟩⟩,⟨⟨⟨(R Z190 u84 84),Z3405,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z973,(R Z4038 u84 84),Z973,Z973⟩,(R u1 Z1655 1),Z2434⟩,⟨⟨Z424,Z3644,Z424,Z424⟩,⟨Z1163,Z4153,Z1163,Z1163⟩,Z1841,(R u56 Z2653 56)⟩,⟨⟨Z599,Z3861,Z599,Z599⟩,(R Z1370 u123 123),(R u71 Z1994 71),Z2797⟩,⟨⟨(R u112 Z772 112),Z3952,(R u112 Z772 112),(R u112 Z772 112)⟩,(R u32 Z1485 32),(R u44 Z2243 44),(R u128 Z3096 128)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3488,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1041,Z4060,Z1041,Z1041⟩,(R u42 Z1710 42),(R u57 Z2503 57)⟩,⟨⟨Z477,Z3710,Z477,Z477⟩,(R u57 Z1231 57),Z1880,Z2681⟩,⟨⟨(R Z632 u69 69),Z3886,(R Z632 u69 69),(R Z632 u69 69)⟩,(R u32 Z1386 32),(R Z2060 u120 120),Z2817⟩,⟨⟨(R u65 Z830 65),Z3976,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1514,Z2320,Z3211⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z892 u84 84),Z4002,(R Z892 u84 84),(R Z892 u84 84)⟩,Z1547,(R u112 Z2371 112)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3563,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1091 70),Z4088,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1773,(R Z2589 u113 113)⟩,⟨⟨Z522,Z3789,Z522,Z522⟩,(R Z1292 u58 58),(R u6 Z1920 6),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z682,Z3916,Z682,Z682⟩,Z1428,(R u44 (R u42 Z2128 42) 44),(R u56 Z2863 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3372,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z935,Z4022,Z935,Z935⟩,(R Z1584 u96 96),(R u112 Z2413 112)⟩,⟨⟨Z391,Z3606,Z391,Z391⟩,⟨(R u7 Z1129 7),Z4131,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1800,Z2639⟩,⟨⟨(R Z575 u108 108),Z3829,(R Z575 u108 108),(R Z575 u108 108)⟩,Z1321,Z1958,(R u56 Z2766 56)⟩,⟨⟨(R u71 Z726 71),Z3938,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1466,(R (R Z2220 u108 108) u123 123),(R u121 Z2973 121)⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3425,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z977,(R Z4043 u84 84),Z977,Z977⟩,(R u65 Z1673 65),(R u128 (R u112 Z2471 112) 128)⟩,⟨⟨Z433,Z3658,Z433,Z433⟩,⟨(R u32 Z1174 32),Z4159,(R u32 Z1174 32),(R u32 Z1174 32)⟩,(R Z1849 u108 108),(R u56 Z2658 56)⟩,⟨⟨Z609,Z3868,Z609,Z609⟩,(R Z1374 u123 123),(R u71 Z2002 71),(R Z2803 u120 120)⟩,⟨⟨(R u1 Z795 1),Z3960,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1490,(R Z2297 u61 61),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3496,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R Z1051 u69 69),Z4065,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1725,Z2541⟩,⟨⟨Z490,Z3733,Z490,Z490⟩,(R u121 Z1246 121),Z1886,(R (R Z2698 u84 84) u120 120)⟩,⟨⟨(R u6 Z642 6),Z3898,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1390,(R u57 (R u42 Z2072 42) 57),Z2823⟩,⟨⟨Z845,Z3980,Z845,Z845⟩,Z1526,(R Z2327 u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3327,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z898,Z4006,Z898,Z898⟩,Z1553,Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3570,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u70 Z1102 70),Z4106,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1778,Z2594⟩,⟨⟨Z527,Z3805,Z527,Z527⟩,Z1297,(R u6 Z1925 6),Z2753⟩,⟨⟨(R u7 Z694 7),Z3922,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1450 u61 61),Z2170,(R u56 Z2882 56)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3378,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R Z945 u84 84),Z4027,(R Z945 u84 84),(R Z945 u84 84)⟩,(R (R u32 Z1610 32) u64 64),(R u112 Z2418 112)⟩,⟨⟨(R u65 Z403 65),Z3615,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1146 71),Z4137,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u44 Z1817 44),(R Z2645 u123 123)⟩,⟨⟨(R Z579 u108 108),Z3835,(R Z579 u108 108),(R Z579 u108 108)⟩,(R Z1345 u59 59),(R u7 Z1968 7),Z2771⟩,⟨⟨(R u71 Z732 71),Z3944,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1477 u125 125),(R u44 (R u42 Z2226 42) 44),(R u121 Z2979 121)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3445,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z1022,Z4048,Z1022,Z1022⟩,(R u65 Z1684 65),(R u128 (R u112 Z2481 112) 128)⟩,⟨⟨Z450,Z3670,Z450,Z450⟩,⟨(R (R (R Z1214 u84 84) u96 96) u120 120),Z4166,(R (R (R Z1214 u84 84) u96 96) u120 120),(R (R (R Z1214 u84 84) u96 96) u120 120)⟩,Z1860,Z2662⟩,⟨⟨Z616,Z3876,Z616,Z616⟩,Z1378,Z2011,(R u56 Z2808 56)⟩,⟨⟨(R u1 Z804 1),Z3966,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u32 Z1494 32),Z2304,(R (R Z3184 u58 58) u64 64)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3505,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z4071,Z1057,Z1057⟩,(R Z1743 u106 106),(R Z2563 u58 58)⟩,⟨⟨Z498,Z3756,Z498,Z498⟩,(R u121 Z1255 121),Z1895,Z2712⟩,⟨⟨(R u6 Z650 6),Z3902,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1394 32),(R u57 Z2080 57),Z2844⟩,⟨⟨Z854,Z3984,Z854,Z854⟩,(R Z1531 u96 96),(R u42 Z2335 42),(R u128 Z3245 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R u128 (R u112 Z3293 112) 128),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z866,Z3991,Z866,Z866⟩,(R u32 Z1537 32),(R u42 Z2348 42)⟩,⟨⟨(R u71 Z303 71),Z3512,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z4078,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1752,Z2579⟩,⟨⟨Z506,Z3778,Z506,Z506⟩,Z1263,(R Z1904 u69 69),(R Z2725 u61 61)⟩,⟨⟨(R u70 Z667 70),Z3907,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,(R u121 Z2106 121),Z2850⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3337,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z907,Z4013,Z907,Z907⟩,Z1575,Z2401⟩,⟨⟨Z368,Z3579,Z368,Z368⟩,⟨(R u7 Z1116 7),Z4112,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1789,(R Z2616 u59 59)⟩,⟨⟨Z554,Z3820,Z554,Z554⟩,Z1309,(R u70 Z1941 70),Z2758⟩,⟨⟨(R u7 Z703 7),Z3929,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1455,(R Z2196 u59 59),(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z161,Z3386,Z161,Z161⟩,⟨Z955,(R Z4033 u84 84),Z955,Z955⟩,(R u1 Z1644 1),Z2424⟩,⟨⟨(R u65 Z412 65),Z3623,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1155 71),Z4150,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1831,Z2650⟩,⟨⟨Z587,Z3858,Z587,Z587⟩,Z1353,(R u7 Z1978 7),Z2787⟩,⟨⟨(R u32 Z751 32),Z3949,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),(R u44 (R u42 Z2237 42) 44),(R u128 Z3089 128)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3471,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1035,Z4056,Z1035,Z1035⟩,(R u42 Z1704 42),(R u57 Z2497 57)⟩,⟨⟨(R Z472 u106 106),Z3696,(R Z472 u106 106),(R Z472 u106 106)⟩,(R u57 Z1225 57),(R Z1875 u5 5),Z2667⟩,⟨⟨(R Z627 u69 69),Z3882,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1383,(R u112 Z2039 112),(R u56 Z2813 56)⟩,⟨⟨(R u65 Z821 65),Z3973,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1506,Z2313,(R u128 Z3200 128)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3317,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z878,Z3997,Z878,Z878⟩,(R u32 Z1541 32),Z2363⟩,⟨⟨(R u71 Z311 71),Z3521,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1768,Z2583⟩,⟨⟨Z516,Z3784,Z516,Z516⟩,Z1275,(R u6 Z1914 6),Z2736⟩,⟨⟨(R u70 Z676 70),Z3911,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1424 u96 96),(R u44 (R u42 Z2119 42) 44),(R Z2856 u120 120)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3352,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z919,Z4017,Z919,Z919⟩,(R Z1581 u96 96),(R u112 Z2410 112)⟩,⟨⟨(R u1 Z383 1),Z3593,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u7 Z1124 7),Z4127,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1797,Z2626⟩,⟨⟨Z561,Z3826,Z561,Z561⟩,Z1318,(R u70 Z1950 70),Z2762⟩,⟨⟨(R u71 Z717 71),Z3935,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1460,Z2214,(R u121 Z2934 121)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3410,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z974,(R Z4039 u84 84),Z974,Z974⟩,(R u1 Z1659 1),(R u128 (R u112 Z2464 112) 128)⟩,⟨⟨(R u42 Z425 42),Z3645,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u32 Z1168 32),Z4155,(R u32 Z1168 32),(R u32 Z1168 32)⟩,(R Z1846 u108 108),(R u56 Z2654 56)⟩,⟨⟨(R Z601 u5 5),Z3862,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1371 u123 123),(R u71 Z1997 71),(R Z2800 u120 120)⟩,⟨⟨(R u112 Z778 112),Z3955,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1486,Z2276,(R (R Z3102 u108 108) u123 123)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3489,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1043,Z4061,Z1043,Z1043⟩,Z1716,(R u57 Z2505 57)⟩,⟨⟨Z480,Z3716,Z480,Z480⟩,(R u57 Z1232 57),Z1881,Z2687⟩,⟨⟨Z633,Z3895,Z633,Z633⟩,(R u32 Z1387 32),Z2064,Z2819⟩,⟨⟨(R u65 Z832 65),Z3977,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1516,(R Z2323 u125 125),Z3231⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3321,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z894 u84 84),Z4003,(R Z894 u84 84),(R Z894 u84 84)⟩,Z1549,(R Z2380 u106 106)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3564,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1093 70),Z4089,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1774,(R Z2590 u113 113)⟩,⟨⟨Z524,Z3792,Z524,Z524⟩,(R Z1293 u58 58),(R u6 Z1921 6),(R Z2750 u125 125)⟩,⟨⟨Z686,Z3919,Z686,Z686⟩,Z1430,(R u44 (R u42 Z2130 42) 44),(R u56 Z2866 56)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3373,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z937,Z4023,Z937,Z937⟩,(R Z1585 u96 96),(R u112 Z2414 112)⟩,⟨⟨(R u65 Z396 65),Z3611,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u7 Z1130 7),Z4133,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u44 Z1804 44),(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R Z576 u108 108),Z3830,(R Z576 u108 108),(R Z576 u108 108)⟩,Z1322,(R u7 Z1962 7),(R u56 Z2767 56)⟩,⟨⟨(R u71 Z727 71),Z3941,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1468,(R (R Z2221 u108 108) u123 123),(R u121 Z2974 121)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3427,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1004,(R Z4045 u84 84),Z1004,Z1004⟩,(R u65 Z1675 65),(R u128 (R u112 Z2475 112) 128)⟩,⟨⟨(R u42 Z437 42),Z3661,(R u42 Z437 42),(R u42 Z437 42)⟩,⟨(R u56 Z1176 56),Z4160,(R u56 Z1176 56),(R u56 Z1176 56)⟩,(R Z1850 u108 108),(R u56 Z2659 56)⟩,⟨⟨Z610,Z3873,Z610,Z610⟩,Z1375,(R u71 Z2003 71),(R Z2805 u120 120)⟩,⟨⟨(R u1 Z798 1),Z3961,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1491,(R Z2299 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3498,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R Z1053 u69 69),Z4067,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1731,Z2548⟩,⟨⟨Z493,Z3735,Z493,Z493⟩,(R u121 Z1249 121),Z1889,(R (R Z2699 u84 84) u120 120)⟩,⟨⟨(R u6 Z644 6),Z3899,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1391,(R u57 (R u42 Z2074 42) 57),Z2824⟩,⟨⟨Z847,(R Z3981 u84 84),Z847,Z847⟩,(R Z1528 u96 96),(R Z2328 u125 125),(R (R Z3235 u61 61) u64 64)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3328,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z900,Z4009,Z900,Z900⟩,Z1560,Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3572,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u70 Z1103 70),Z4107,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1780,Z2598⟩,⟨⟨Z532,Z3806,Z532,Z532⟩,Z1300,Z1926,(R u56 Z2754 56)⟩,⟨⟨(R u7 Z695 7),Z3925,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1451 u61 61),(R u44 Z2175 44),(R (R u56 Z2883 56) u64 64)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3380,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z947 u84 84),Z4029,(R Z947 u84 84),(R Z947 u84 84)⟩,(R (R u32 Z1611 32) u64 64),Z2419⟩,⟨⟨(R u65 Z405 65),Z3616,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1148 71),Z4138,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1822,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z580,Z3837,Z580,Z580⟩,(R Z1346 u59 59),(R u7 Z1971 7),Z2778⟩,⟨⟨Z735,(R Z3945 u84 84),Z735,Z735⟩,(R Z1478 u125 125),(R u44 (R u42 Z2227 42) 44),(R u121 Z2981 121)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3446,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1025 u5 5),Z4049,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R Z1687 u113 113),(R u112 (R Z2483 u108 108) 112)⟩,⟨⟨Z453,Z3671,Z453,Z453⟩,⟨(R (R (R Z1215 u84 84) u96 96) u120 120),Z4167,(R (R (R Z1215 u84 84) u96 96) u120 120),(R (R (R Z1215 u84 84) u96 96) u120 120)⟩,Z1863,Z2663⟩,⟨⟨Z618,Z3877,Z618,Z618⟩,Z1379,(R u56 Z2014 56),(R u56 Z2809 56)⟩,⟨⟨(R u1 Z806 1),Z3967,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u32 Z1496 32),Z2306,(R u128 Z3195 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3506,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u6 Z1060 6),Z4072,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1744 u106 106),(R Z2565 u58 58)⟩,⟨⟨Z500,Z3757,Z500,Z500⟩,(R u121 Z1257 121),(R Z1900 u69 69),Z2713⟩,⟨⟨(R u6 Z651 6),Z3903,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1395,(R u57 Z2081 57),Z2845⟩,⟨⟨Z856,Z3985,Z856,Z856⟩,(R Z1533 u96 96),(R u42 Z2336 42),(R u128 Z3246 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477835 ok2477835)
