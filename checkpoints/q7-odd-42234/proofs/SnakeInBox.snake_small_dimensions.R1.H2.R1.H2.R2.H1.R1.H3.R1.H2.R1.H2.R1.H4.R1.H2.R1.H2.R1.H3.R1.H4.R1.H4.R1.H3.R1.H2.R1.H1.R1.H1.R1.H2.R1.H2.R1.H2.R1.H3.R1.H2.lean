import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1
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
private def s2115102 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 3326231) (lf 548883) (lf 548883)) (lf 128105521160357) (lf 47833655337027) (lf 7248584772)) (node (node (lf 46732801122323) (lf 3187075) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 6241787981) (lf 9150666052578913616040)) (node (node (lf 1269787) (lf 16644186232) (lf 1269787) (lf 1269787)) (lf 1515577) (lf 121510599237829) (lf 132507192090799)) (node (node (lf 88521290481808) (lf 117661166649416) (lf 88521290481808) (lf 88521290481808)) (lf 12685107357) (lf 999920078253801626) (lf 876635))) (node (node (node (lf 92369178460297) (lf 3195179) (lf 92369178460297) (lf 92369178460297)) (lf 129204361732267) (lf 117661570236615) (lf 1062975421309026468)) (node (node (lf 30238247673875) (lf 15435874309) (lf 30238247673875) (lf 30238247673875)) (lf 1080961228892078224) (lf 1695823) (lf 1941613)) (node (node (lf 2214830101) (lf 139648178307096) (lf 2214830101) (lf 2214830101)) (lf 3825541145) (lf 119311441748119) (lf 9372026984762097385646)) (node (node (lf 55528894341157) (lf 119861129461846) (lf 55528894341157) (lf 55528894341157)) (lf 69823216672799) (lf 14832853149) (lf 17114783967))) (node (node (node (lf 112161730035856) (lf 3293509) (lf 112161730035856) (lf 112161730035856)) (lf 7315234853) (lf 119311039013063) (lf 131407143297191)) (node (node (lf 100066162573463) (lf 15435874311) (lf 100066162573463) (lf 100066162573463)) (lf 103915996995749) (lf 16040714443) (lf 130307900350637)) (node (node (lf 14832607389) (lf 109963242962996) (lf 14832607389) (lf 14832607389)) (lf 1116994424628740248) (lf 9076798002144061472918) (lf 16175145169)) (node (node (lf 56628003282983) (lf 136354743648356) (lf 56628003282983) (lf 56628003282983)) (lf 4228259873) (lf 69825364418639) (lf 3252619))) (node (node (node (lf 139273) (lf 3277149) (lf 139273) (lf 139273)) (lf 3288719399) (lf 8560262142083443753096) (lf 128108608430249)) (node (node (lf 84122774184073) (lf 13422960712) (lf 84122774184073) (lf 84122774184073)) (lf 279253966913847318) (lf 1080978823360118928) (lf 69826572574823)) (node (node (lf 12819095707) (lf 126456051843126) (lf 12819095707) (lf 12819095707)) (lf 855787295844155546) (lf 1117012018828214424) (lf 17114783927)) (node (lf 1035927981531660455) (lf 46734412161093) (lf 6376103969) (lf 3326221)))) (node (node (node (node (lf 303109) (lf 3277083) (lf 303109) (lf 303109)) (lf 6789194545579406164104) (lf 56630687899719) (lf 59380406452260)) (node (node (lf 46732801187861) (lf 3309947) (lf 46732801187861) (lf 46732801187861)) (lf 7583703087) (lf 7315628109) (lf 495455339819909162)) (node (node (lf 10404368998033204142098) (lf 98966247473176) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 990910679573217476) (lf 140203907735759)) (node (node (lf 1466533) (lf 128656283091016) (lf 1466533) (lf 1466533)) (lf 1564735) (lf 6241869909) (lf 1941725))) (node (node (node (lf 368657) (lf 3309873) (lf 368657) (lf 368657)) (lf 12550791339) (lf 1646665) (lf 7382818886)) (node (node (lf 47832447000599) (lf 17046683653) (lf 47832447000599) (lf 47832447000599)) (lf 12550856883) (lf 5302214727) (lf 59930565189709)) (node (node (lf 6241361941) (lf 109962437656616) (lf 6241361941) (lf 6241361941)) (lf 101717107974313) (lf 119311441649815) (lf 62129856716849)) (node (node (lf 12148088997) (lf 131955757547606) (lf 12148088997) (lf 12148088997)) (lf 140200551866551) (lf 1826911) (lf 17114587327))) (node (node (node (lf 385055) (lf 3227975) (lf 385055) (lf 385055)) (lf 11611234469) (lf 128106595147913) (lf 9076843046387410583718)) (node (node (lf 117659959279767) (lf 17046683655) (lf 117659959279767) (lf 117659959279767)) (lf 101716973625493) (lf 8781650092566125297862) (lf 132507057823949)) (node (node (lf 2214846487) (lf 125356405981236) (lf 2214846487) (lf 2214846487)) (lf 4228358203) (lf 119311441764505) (lf 2023635)) (node (node (lf 10847144907794660253702) (lf 136354877866086) (lf 10847144907794660253702) (lf 10847144907794660253702)) (lf 34088887386144) (lf 140202699612375) (lf 3326211))) (node (node (node (lf 1187977) (lf 3277151) (lf 1187977) (lf 1187977)) (lf 4228243495) (lf 12175328519692063703115) (lf 136904835899593)) (node (node (lf 119307280507017) (lf 14362484822) (lf 119307280507017) (lf 119307280507017)) (lf 101717107859607) (lf 14698602707) (lf 69826572574767)) (node (node (lf 14966841503) (lf 139650191573046) (lf 14966841503) (lf 14966841503)) (lf 4094124085) (lf 122610379350227) (lf 9372063017957162926262)) (node (lf 26940786663433) (lf 97926090784102505085681668) (lf 6308986912) (lf 3260687)))) (node (node (node (node (lf 319495) (lf 3227941) (lf 319495) (lf 319495)) (lf 8560118009301034123400) (lf 56630687948871) (lf 125909316706469)) (node (node (lf 99516339658901) (lf 12080021509) (lf 99516339658901) (lf 99516339658901)) (lf 7583703081) (lf 14832738507) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 116558433779736) (lf 120409073901723) (lf 120409073901723)) (lf 66524279136297) (lf 990910679573102740) (lf 140203773485263)) (node (node (lf 1859751) (lf 117661971955796) (lf 1859751) (lf 1859751)) (lf 8523341883) (lf 51133398294557) (lf 15839494332))) (node (node (node (lf 630829) (lf 3244351) (lf 630829) (lf 630829)) (lf 1053944579064430763) (lf 44535120437257) (lf 128108608643271)) (node (node (lf 47832447049751) (lf 12080021511) (lf 47832447049751) (lf 47832447049751)) (lf 33538661720085) (lf 7449862223) (lf 13429734148749316948012)) (node (node (lf 10537361557) (lf 125355600674856) (lf 10537361557) (lf 10537361557)) (lf 136901614297257) (lf 118211661586583) (lf 508967238280806448)) (node (node (lf 15369412773) (lf 126458467762266) (lf 15369412773) (lf 15369412773)) (lf 140200551833759) (lf 6376087583) (lf 17114800369))) (node (node (node (lf 1302673) (lf 3195211) (lf 1302673) (lf 1302673)) (lf 12685025453) (lf 128106595131529) (lf 136904835916005)) (node (node (lf 31337759301653) (lf 11275477032) (lf 31337759301653) (lf 31337759301653)) (lf 828761849185206420) (lf 5436448841) (lf 15906676941)) (node (node (lf 6375596055) (lf 136351522422836) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 136903762026697) (lf 1728691)) (node (node (lf 15503532199) (lf 139653681234026) (lf 15503532199) (lf 15503532199)) (lf 5033730115) (lf 140202699579599) (lf 3227913))) (node (node (node (lf 1543675923) (lf 3309933) (lf 1543675923) (lf 1543675923)) (lf 12819243183) (lf 129207314800843) (lf 136905372803241)) (node (node (lf 119309428007061) (lf 15302008932) (lf 119309428007061) (lf 119309428007061)) (lf 105015642742935) (lf 6174711876) (lf 69826438291535)) (node (node (lf 2214846489) (lf 119859250413626) (lf 2214846489) (lf 2214846489)) (lf 33539064504349) (lf 121510733439131) (lf 16712130745)) (node (lf 252227970163589128) (lf 125908377215173) (lf 15504023779) (lf 3195157)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3211559) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 1342104577880981547) (lf 118211393167559) (lf 130307497435301)) (node (node (lf 98966516727957) (lf 14227767301) (lf 98966516727957) (lf 98966516727957)) (lf 132503030833321) (lf 14832738501) (lf 1071986469458690218)) (node (node (lf 119859250970779) (lf 126454038577176) (lf 119859250970779) (lf 119859250970779)) (lf 8120639541) (lf 6308945942) (lf 9372026984762366017742)) (node (node (lf 1351717) (lf 128657088397396) (lf 1351717) (lf 1351717)) (lf 8523341871) (lf 121510733455565) (lf 8523604031))) (node (node (node (lf 1679505) (lf 3350935) (lf 1679505) (lf 1679505)) (lf 3288703013) (lf 43985364615176) (lf 135805324288199)) (node (node (lf 100615985504407) (lf 14227767303) (lf 100615985504407) (lf 100615985504407)) (lf 32988905898004) (lf 14966989007) (lf 132507057873101)) (node (node (lf 12684894365) (lf 136350717116456) (lf 12684894365) (lf 12684894365)) (lf 136901614280857) (lf 9076798002144061571270) (lf 132507192107217)) (node (node (lf 125906229502117) (lf 139652607492186) (lf 125906229502117) (lf 125906229502117)) (lf 1144019321196232862) (lf 8523604047) (lf 3187075))) (node (node (node (lf 1695903) (lf 3211601) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 7969930299079227113608) (lf 132506789404873)) (node (node (lf 252219172996694036) (lf 12215001142) (lf 252219172996694036) (lf 252219172996694036)) (lf 34638307581975) (lf 101553901283135817486237712) (lf 62129856929895)) (node (node (lf 10805829783) (lf 116560447045686) (lf 10805829783) (lf 10805829783)) (lf 105015911276699) (lf 1117012018962530504) (lf 16712130775)) (node (lf 12282355879) (lf 55530236715075) (lf 1144036915530088606) (lf 3195149))) (node (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 1679437) (lf 9150666052579048063144)) (node (node (lf 7969822190145161576596) (lf 15704662122) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 9076653869361651925142) (lf 119311307530389) (lf 110621361574202983892762670)) (node (node (lf 270361) (lf 131953878499386) (lf 270361) (lf 270361)) (lf 103916399665325) (lf 122610245001371) (lf 1121531562716496056)) (node (lf 101716168335497) (lf 125358554284229) (lf 1892579) (lf 3162391))))) (node (node (node (node (node (lf 1161964988953313284) (lf 3162395) (lf 1161964988953313284) (lf 1161964988953313284)) (lf 128104447385737) (lf 56629748359235) (lf 7248584740)) (node (node (lf 29139004497941) (lf 3195259) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 7315529805) (lf 1925227)) (node (node (lf 17044376608787) (lf 17046683665) (lf 17044376608787) (lf 17044376608787)) (lf 3825655861) (lf 121510599237781) (lf 140203907735783)) (node (node (lf 88521156264080) (lf 119860189937736) (lf 88521156264080) (lf 88521156264080)) (lf 12685058221) (lf 990912328639266970) (lf 876603))) (node (node (node (lf 109961364504713) (lf 3244331) (lf 109961364504713) (lf 109961364504713)) (lf 12550774955) (lf 126457663258823) (lf 1062977070777794724)) (node (node (lf 47830433718291) (lf 15704342533) (lf 47830433718291) (lf 47830433718291)) (lf 12282405043) (lf 5436465223) (lf 62129722712165)) (node (node (lf 4093911069) (lf 98967321215016) (lf 4093911069) (lf 4093911069)) (lf 8120639529) (lf 122610110881991) (lf 1974385)) (node (node (lf 10773132750418941878276) (lf 125358687682646) (lf 10773132750418941878276) (lf 10773132750418941878276)) (lf 96114251522628260181950494) (lf 14832804045) (lf 17114783935))) (node (node (node (lf 253969) (lf 3342661) (lf 253969) (lf 253969)) (lf 7315365933) (lf 128107132035271) (lf 9076870068535266394310)) (node (node (lf 117658348617879) (lf 15704342535) (lf 117658348617879) (lf 117658348617879)) (lf 103915996995733) (lf 14966972615) (lf 15906726093)) (node (node (lf 8117414157133615939732) (lf 116560312827956) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 1116994424628641944) (lf 9076798001593970114710) (lf 16175145137)) (node (node (lf 56628540153895) (lf 139653278580836) (lf 56628540153895) (lf 56628540153895)) (lf 4094042145) (lf 69825364418591) (lf 3260675))) (node (node (node (lf 270353) (lf 3342685) (lf 270353) (lf 270353)) (lf 4228259887) (lf 1663051) (lf 136905372803301)) (node (node (lf 101715094462613) (lf 14227767313) (lf 101715094462613) (lf 101715094462613)) (lf 34088551759894) (lf 1080978823360086160) (lf 62129856897103)) (node (node (lf 14966579355) (lf 128655075131446) (lf 14966579355) (lf 14966579355)) (lf 846779546229620890) (lf 1794139) (lf 16577781975)) (node (lf 1384489) (lf 55530505183301) (lf 6376005665) (lf 3162383)))) (node (node (node (node (lf 565253) (lf 3326235) (lf 565253) (lf 565253)) (lf 8560118009301034123428) (lf 47834057990211) (lf 128108474425541)) (node (node (lf 83417800140907063963435012) (lf 1187845) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3288703017) (lf 3984911095072614334532) (lf 131407546245323)) (node (node (lf 10404369013426501156891) (lf 100065759117336) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825655849) (lf 990910679573217428) (lf 140203773485287)) (node (node (lf 1859749) (lf 131954818023496) (lf 1859749) (lf 1859749)) (lf 4228341815) (lf 6241869901) (lf 1941693))) (node (node (node (lf 630801) (lf 3195197) (lf 630801) (lf 630801)) (lf 15772016811) (lf 44535120453701) (lf 7382818854)) (node (node (lf 30238650327059) (lf 1187847) (lf 30238650327059) (lf 30238650327059)) (lf 1499315) (lf 6375989323) (lf 59930565189677)) (node (node (lf 6241624093) (lf 116559507521576) (lf 6241624093) (lf 6241624093)) (lf 101717107974297) (lf 135804250415255) (lf 62129722499121)) (node (node (lf 15369314469) (lf 136353804124246) (lf 15369314469) (lf 15369314469)) (lf 140200551866543) (lf 6376087639) (lf 1148553160883421374))) (node (node (node (lf 647199) (lf 3293511) (lf 647199) (lf 647199)) (lf 12684992683) (lf 128107132035269) (lf 9076870068535266164902)) (node (node (lf 1253401) (lf 10200743953) (lf 1253401) (lf 1253401)) (lf 103915996881045) (lf 1712209) (lf 132507057823917)) (node (node (lf 4228128799) (lf 126455917625396) (lf 4228128799) (lf 4228128799)) (lf 4228341787) (lf 136903762043081) (lf 2023603)) (node (node (lf 88859811120685952419553286) (lf 139653412798566) (lf 88859811120685952419553286) (lf 88859811120685952419553286)) (lf 34088618950688) (lf 122610245099679) (lf 3350935))) (node (node (node (lf 1319057) (lf 3318163) (lf 1319057) (lf 1319057)) (lf 7449468967) (lf 120410416455883) (lf 136904835899561)) (node (node (lf 119309428007063) (lf 14630469649) (lf 119309428007063) (lf 119309428007063)) (lf 135802102669479) (lf 119861130461395) (lf 69826438324327)) (node (node (lf 8191210140627843104918) (lf 109963645616186) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 4094124077) (lf 122610379350219) (lf 2039929)) (node (lf 26940786647049) (lf 97926681079912863791333380) (lf 51683221176352) (lf 3293455)))) (node (node (node (node (lf 581639) (lf 3309861) (lf 581639) (lf 581639)) (lf 8560118009301034107016) (lf 98530627489893313900199942) (lf 130307766132933)) (node (node (lf 117108525703317) (lf 12214255621) (lf 117108525703317) (lf 117108525703317)) (lf 91882494582086001678942224) (lf 15906480331) (lf 131407411962059)) (node (node (lf 102265185861787) (lf 117657945423896) (lf 102265185861787) (lf 102265185861787)) (lf 66524279136281) (lf 1761367) (lf 140203773485231)) (node (node (lf 1466539) (lf 119860995244116) (lf 1466539) (lf 1466539)) (lf 4228309039) (lf 6241820749) (lf 2089087))) (node (node (node (lf 9887797121271134814212) (lf 3277119) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1417261) (lf 43985364631620) (lf 135805726957799)) (node (node (lf 84022336846697872777953286) (lf 12214255623) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 32989107363876) (lf 4058707078566841499718) (lf 13429720636300764741676)) (node (node (lf 12684861595) (lf 126455112319016) (lf 12684861595) (lf 12684861595)) (lf 136901614297241) (lf 122609976533143) (lf 508967238280806448)) (node (node (lf 99517413531813) (lf 128657491050586) (lf 99517413531813) (lf 99517413531813)) (lf 860289795624386718) (lf 6376054863) (lf 2040049))) (node (node (node (lf 1433745) (lf 3293515) (lf 1433745) (lf 1433745)) (lf 15906250925) (lf 128107668971721) (lf 128108608659657)) (node (node (lf 18143619768329) (lf 12080021521) (lf 18143619768329) (lf 18143619768329)) (lf 846776247694688404) (lf 62127843418185) (lf 15906676909)) (node (node (lf 6375858207) (lf 139650057355316) (lf 6375858207) (lf 6375858207)) (lf 103916399648939) (lf 119311307448473) (lf 135255098540210)) (node (node (lf 100617059377319) (lf 136355548954736) (lf 100617059377319) (lf 100617059377319)) (lf 5033746499) (lf 140202699579551) (lf 3293449))) (node (node (node (lf 1812111379) (lf 3342701) (lf 1812111379) (lf 1812111379)) (lf 16040468655) (lf 119860593524939) (lf 132506789159081)) (node (node (lf 119309428007049) (lf 15435874321) (lf 119309428007049) (lf 119309428007049)) (lf 135801968320663) (lf 6174711828) (lf 69826438291503)) (node (node (lf 270367) (lf 125356808634426) (lf 270367) (lf 270367)) (lf 4094074925) (lf 121510733373595) (lf 16712016089)) (node (lf 252227970163572744) (lf 125908377247941) (lf 15772459235) (lf 3227925)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3227943) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1342130966160048171) (lf 127007486189767) (lf 1062977070778040516)) (node (node (lf 116558702772373) (lf 14362001413) (lf 116558702772373) (lf 116558702772373)) (lf 797232803100295312) (lf 15906480325) (lf 1071986469458493610)) (node (node (lf 1286173) (lf 128653061865496) (lf 1286173) (lf 1286173)) (lf 31339638497305) (lf 5839044630) (lf 9372026984762366017710)) (node (node (lf 29140078370853) (lf 131955623329876) (lf 29140078370853) (lf 29140078370853)) (lf 8523341855) (lf 14832853205) (lf 69826438225983))) (node (node (node (lf 1417373) (lf 3178821) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 119310502125765) (lf 135805324288167)) (node (node (lf 118208171548823) (lf 14362001415) (lf 118208171548823) (lf 118208171548823)) (lf 270246767524872212) (lf 16040730831) (lf 132507057873069)) (node (node (lf 14832378013) (lf 139649252048936) (lf 14832378013) (lf 14832378013)) (lf 136901614182553) (lf 8191327264458147414166) (lf 16175194345)) (node (node (lf 1026919682631073957) (lf 126459138850916) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 1144019320927797406) (lf 8523603999) (lf 3195139))) (node (node (node (lf 1695919) (lf 3260753) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 8560226109437932765320) (lf 132506789404841)) (node (node (lf 252215324504653832) (lf 12482723857) (lf 252215324504653832) (lf 252215324504653832)) (lf 34088619008038) (lf 114912858317001) (lf 69826572574827)) (node (node (lf 12819112095) (lf 117659958689846) (lf 12819112095) (lf 12819112095)) (lf 105015911211163) (lf 977398781112287384) (lf 16712130743)) (node (lf 15503581351) (lf 46734412128323) (lf 1144036915530023070) (lf 3244301))) (node (node (node (lf 29138736029715) (lf 3342703) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 5436448843) (lf 8855486620552901755048)) (node (node (lf 7969822186296669536392) (lf 16107044881) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 9076626847213796245654) (lf 121510330785989) (lf 132507192090855)) (node (node (lf 88521357631641) (lf 136351925076026) (lf 88521357631641) (lf 88521357631641)) (lf 103916399665309) (lf 120410684874907) (lf 1040491)) (node (lf 128105521160359) (lf 125358554316997) (lf 1925347) (lf 3211543))))) (node (node (node (node (node (lf 73733) (lf 3195163) (lf 73733) (lf 73733)) (lf 101716705222793) (lf 47834058006599) (lf 6778552356)) (node (node (lf 46731190542357) (lf 3219847) (lf 46731190542357) (lf 46731190542357)) (lf 3288719401) (lf 6241755205) (lf 7449976939)) (node (node (lf 32437673631771) (lf 17046839422) (lf 32437673631771) (lf 32437673631771)) (lf 31339772813353) (lf 119311307415701) (lf 132507192058063)) (node (node (lf 1368229) (lf 125357748158536) (lf 1368229) (lf 1368229)) (lf 12685058205) (lf 999919527894007962) (lf 745531))) (node (node (node (lf 109962438246537) (lf 3309867) (lf 109962438246537) (lf 109962438246537)) (lf 15772000427) (lf 126458200129735) (lf 1892455)) (node (node (lf 30238650343447) (lf 16107044869) (lf 30238650343447) (lf 30238650343447)) (lf 12550840499) (lf 6376005711) (lf 62129722712141)) (node (node (lf 6241394717) (lf 100066832859176) (lf 6241394717) (lf 6241394717)) (lf 8120639513) (lf 135804653084887) (lf 62129856946257)) (node (node (lf 10773348923201055662084) (lf 126458199326806) (lf 10773348923201055662084) (lf 10773348923201055662084)) (lf 105015911309487) (lf 14832803997) (lf 17114718431))) (node (node (node (lf 385041) (lf 3162439) (lf 385041) (lf 385041)) (lf 3984766962290204688420) (lf 128107668906183) (lf 9076870068535266394278)) (node (node (lf 117659959230615) (lf 16107044871) (lf 117659959230615) (lf 117659959230615)) (lf 103916265447589) (lf 16040714439) (lf 15906726061)) (node (node (lf 1302559) (lf 117659824472116) (lf 1302559) (lf 1302559)) (lf 1116994424494424216) (lf 119311441764553) (lf 8892402629997261095088)) (node (node (lf 56628540203047) (lf 128658296356966) (lf 56628540203047) (lf 56628540203047)) (lf 34088887451696) (lf 105785658223678075989245982) (lf 3285391))) (node (node (node (lf 401425) (lf 3211615) (lf 401425) (lf 401425)) (lf 7449485359) (lf 12175256455500821782594) (lf 132506789388489)) (node (node (lf 119307280507029) (lf 14228267092) (lf 119307280507029) (lf 119307280507029)) (lf 105015777091751) (lf 14430150867) (lf 62129856897071)) (node (node (lf 12819095703) (lf 131953610063926) (lf 12819095703) (lf 12819095703)) (lf 855786745484361882) (lf 6376104027) (lf 16577781943)) (node (lf 26940786663461) (lf 55531042054213) (lf 6241787937) (lf 3211535)))) (node (node (node (node (lf 73735) (lf 3178789) (lf 73735) (lf 73735)) (lf 8560081976655523119240) (lf 56630151012419) (lf 128108474425509)) (node (node (lf 83418980732527781374738436) (lf 10200743941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 62125695672361) (lf 14027432139) (lf 131407546245291)) (node (node (lf 120407194837147) (lf 102264782405656) (lf 120407194837147) (lf 120407194837147)) (lf 3825655833) (lf 972894631594852500) (lf 131407411994831)) (node (node (lf 1400999) (lf 136352864600136) (lf 1400999) (lf 1400999)) (lf 4228341807) (lf 6241869853) (lf 1810621))) (node (node (node (lf 368669) (lf 3277117) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 40136939708425) (lf 6912786470)) (node (node (lf 47830836371475) (lf 10200743943) (lf 47830836371475) (lf 47830836371475)) (lf 1532083) (lf 6375989319) (lf 62129722662989)) (node (node (lf 3394471143134332141588) (lf 117659019165736) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 136901614297269) (lf 122609976631495) (lf 62129789829200)) (node (node (lf 12148121765) (lf 139652339056726) (lf 12148121765) (lf 12148121765)) (lf 140200551866527) (lf 6376087631) (lf 2089209))) (node (node (node (lf 647215) (lf 3342663) (lf 647215) (lf 647215)) (lf 15906218155) (lf 128107668906181) (lf 9076870067985174806694)) (node (node (lf 18143619768341) (lf 10201735192) (lf 18143619768341) (lf 18143619768341)) (lf 846777897163571364) (lf 5436465225) (lf 16175177933)) (node (node (lf 6375612447) (lf 128654940913716) (lf 6375612447) (lf 6375612447)) (lf 279256166205571098) (lf 119311441666201) (lf 1859795)) (node (node (lf 11745435815) (lf 131957099724906) (lf 11745435815) (lf 11745435815)) (lf 32989107322912) (lf 140202699612367) (lf 3178761))) (node (node (node (lf 1450129) (lf 3342687) (lf 1450129) (lf 1450129)) (lf 7449600047) (lf 129206509478091) (lf 128108474212521)) (node (node (lf 101715094446217) (lf 14630920282) (lf 101715094446217) (lf 101715094446217)) (lf 105015642841239) (lf 1744981) (lf 61030076833871)) (node (node (lf 1318945) (lf 116560715481146) (lf 1318945) (lf 1318945)) (lf 4094124061) (lf 122610379350171) (lf 16712130793)) (node (lf 252227970163589156) (lf 117111747322053) (lf 6308888608) (lf 3326223)))) (node (node (node (node (lf 1122313) (lf 3326245) (lf 1122313) (lf 1122313)) (lf 1400875) (lf 98531217785703672605851654) (lf 130307766132901)) (node (node (lf 117110136316053) (lf 12482723845) (lf 117110136316053) (lf 117110136316053)) (lf 97318524526761) (lf 14027432133) (lf 131407411765419)) (node (node (lf 119857371906203) (lf 119856968712216) (lf 119857371906203) (lf 119857371906203)) (lf 3825639465) (lf 52232641372183) (lf 140203773452495)) (node (node (lf 1859755) (lf 125358553464916) (lf 1859755) (lf 1859755)) (lf 4228309023) (lf 6241820701) (lf 8523735135))) (node (node (node (lf 1286289) (lf 3309887) (lf 1286289) (lf 1286289)) (lf 3288703019) (lf 40136872591368) (lf 131407277777095)) (node (node (lf 84023517438318590189256710) (lf 12482723847) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 32989107363860) (lf 14027448523) (lf 132507057873125)) (node (node (lf 14832345243) (lf 128654135607336) (lf 14832345243) (lf 14832345243)) (lf 101716973658265) (lf 135804653068439) (lf 62129789599792)) (node (node (lf 125905692598437) (lf 131956025983066) (lf 125905692598437) (lf 125905692598437)) (lf 1144019321196298414) (lf 8523604055) (lf 17047683312))) (node (node (node (lf 1695889) (lf 3342667) (lf 1695889) (lf 1695889)) (lf 12684992677) (lf 128107132035209) (lf 128108608659625)) (node (node (lf 18143619751945) (lf 12080783412) (lf 18143619751945) (lf 18143619751945)) (lf 846777897163456660) (lf 7583965261) (lf 8855504637150434525356)) (node (node (lf 3468267126628559306774) (lf 102266795671606) (lf 3468267126628559306774) (lf 3468267126628559306774)) (lf 103916399648923) (lf 136903762026649) (lf 17114800375)) (node (node (lf 127005338443943) (lf 139654083887216) (lf 127005338443943) (lf 127005338443943)) (lf 40686628405315) (lf 1144036915530088654) (lf 3326217))) (node (node (node (lf 1812127763) (lf 3211631) (lf 1812127763) (lf 1812127763)) (lf 11745452199) (lf 128656686547147) (lf 136904835670185)) (node (node (lf 6789122479188201341064) (lf 15436226662) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 7010591510958326464662) (lf 5704810516) (lf 110620845065368920025317422)) (node (node (lf 2214830105) (lf 126456320278586) (lf 2214830105) (lf 2214830105)) (lf 4094074909) (lf 122610245066955) (lf 16712016057)) (node (lf 101716168335525) (lf 116561924391109) (lf 1876195) (lf 3277077)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3309863) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11745468587) (lf 127008023060679) (lf 1062977070778040484)) (node (node (lf 116560313417877) (lf 14630469637) (lf 116560313417877) (lf 116560313417877)) (lf 1080961229026328720) (lf 15906611405) (lf 1062978719843958954)) (node (node (lf 2214830107) (lf 131951596797976) (lf 2214830107) (lf 2214830107)) (lf 66524279119913) (lf 51682885550102) (lf 8855513644349823500462)) (node (node (lf 55528357437477) (lf 136353669906516) (lf 55528357437477) (lf 55528357437477)) (lf 34638576148527) (lf 121510733455517) (lf 69826371108926))) (node (node (node (lf 1679517) (lf 3195205) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 128106595147973) (lf 128108608413863)) (node (node (lf 118209782161559) (lf 14630469639) (lf 118209782161559) (lf 118209782161559)) (lf 101716973740197) (lf 13893198023) (lf 15906726117)) (node (node (lf 12684861589) (lf 100067638165556) (lf 12684861589) (lf 12684861589)) (lf 833265998702641304) (lf 9076798002144061571222) (lf 16175177961)) (node (node (lf 1368103) (lf 128658162139236) (lf 1368103) (lf 1368103)) (lf 4228358193) (lf 52232909938767) (lf 3219847))) (node (node (node (lf 113261375897744) (lf 3342673) (lf 113261375897744) (lf 113261375897744)) (lf 1433647) (lf 8560262138234951729288) (lf 136904835915977)) (node (node (lf 252219172996694024) (lf 12483436602) (lf 252219172996694024) (lf 252219172996694024)) (lf 34088619008022) (lf 132505178579145) (lf 62129856929871)) (node (node (lf 14966595743) (lf 119858981978166) (lf 14966595743) (lf 14966595743)) (lf 855787295844221098) (lf 1117012018962530456) (lf 17114783975)) (node (lf 15503646887) (lf 55530505150531) (lf 1144036915261587614) (lf 3260685))) (node (node (node (lf 46730922074131) (lf 3252619) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 5167996997) (lf 9150634525732254580904)) (node (node (lf 7969822190145161576584) (lf 16107315312) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 9076653869361651826838) (lf 121510330785941) (lf 140203907735787)) (node (node (lf 725166411895472272) (lf 139650460008506) (lf 725166411895472272) (lf 725166411895472272)) (lf 12685107381) (lf 999920078253867210) (lf 1040475)) (node (lf 128104447402121) (lf 1026937276964864197) (lf 1876069) (lf 3227927))))) (node (node (node (node (node (lf 172037) (lf 3244315) (lf 172037) (lf 172037)) (lf 128105521225897) (lf 56630151028807) (lf 59380406452260)) (node (node (lf 46732801155093) (lf 3277179) (lf 46732801155093) (lf 46732801155093)) (lf 62125695688745) (lf 7315497029) (lf 7449960523)) (node (node (lf 10404224882845128286226) (lf 92369177608216) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813337) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 1400997) (lf 126457259802696) (lf 1400997) (lf 1400997)) (lf 851282596235411612) (lf 1810525) (lf 1702429935492874298))) (node (node (node (lf 237585) (lf 3178801) (lf 237585) (lf 237585)) (lf 129205167038635) (lf 126458200178887) (lf 61029808136231)) (node (node (lf 47830836387863) (lf 16643981317) (lf 47830836387863) (lf 47830836387863)) (lf 1482931) (lf 7449747535) (lf 62129722712109)) (node (node (lf 4093878293) (lf 102265856147496) (lf 4093878293) (lf 4093878293)) (lf 66524279021593) (lf 122610110881943) (lf 62129856946225)) (node (node (lf 11611218085) (lf 128657222615126) (lf 11611218085) (lf 11611218085)) (lf 105015911309471) (lf 995415378645057692) (lf 17114718399))) (node (node (node (lf 647185) (lf 3211591) (lf 647185) (lf 647185)) (lf 11879686315) (lf 119310502125705) (lf 8781695141208057757862)) (node (node (lf 963870386419859607) (lf 16643981319) (lf 963870386419859607) (lf 963870386419859607)) (lf 103916265447573) (lf 16040845519) (lf 16175177957)) (node (node (lf 2214846491) (lf 119858847760436) (lf 2214846491) (lf 2214846491)) (lf 1531963) (lf 136903762043093) (lf 2023651)) (node (node (lf 10846928735012546469894) (lf 131956831289446) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 34088887451680) (lf 122610245099727) (lf 3318163))) (node (node (node (lf 663569) (lf 3244383) (lf 663569) (lf 663569)) (lf 3154468903) (lf 12175328513094859710530) (lf 132506789388457)) (node (node (lf 101715094462601) (lf 14362001425) (lf 101715094462601) (lf 101715094462601)) (lf 105015777091735) (lf 14698586323) (lf 69826572574799)) (node (node (lf 14966579351) (lf 136351656640566) (lf 14966579351) (lf 14966579351)) (lf 1548349) (lf 423388948615217178) (lf 16577650871)) (node (lf 22542605918217) (lf 55531042086981) (lf 6308986960) (lf 3244303)))) (node (node (node (node (lf 188423) (lf 3195173) (lf 188423) (lf 188423)) (lf 8560118005452542083208) (lf 56630687883331) (lf 130307497681093)) (node (node (lf 83418980840616371454885892) (lf 11274616837) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 7583703085) (lf 13758980293) (lf 130307900334283)) (node (node (lf 120409073885339) (lf 109961363914776) (lf 120409073885339) (lf 120409073885339)) (lf 8120639543) (lf 990909030104334484) (lf 131407411994799)) (node (node (lf 1466535) (lf 139651399532616) (lf 1466535) (lf 1466535)) (lf 4228341791) (lf 51133398294605) (lf 15906611389))) (node (node (node (lf 630813) (lf 3309885) (lf 630813) (lf 630813)) (lf 15772115115) (lf 44535120453641) (lf 60480052314150)) (node (node (lf 47832446984211) (lf 11274616839) (lf 47832446984211) (lf 47832446984211)) (lf 1482805) (lf 7449731143) (lf 62129722662957)) (node (node (lf 10805813403) (lf 119858042454056) (lf 10805813403) (lf 10805813403)) (lf 101717107875993) (lf 122609976631447) (lf 62129789829168)) (node (node (lf 15369347237) (lf 125358956118106) (lf 15369347237) (lf 15369347237)) (lf 140200551833775) (lf 8523604059) (lf 2089201))) (node (node (node (lf 9961593105864873607174) (lf 3162443) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879686309) (lf 119310502109321) (lf 132506789404901)) (node (node (lf 13745439023113) (lf 11274616849) (lf 13745439023113) (lf 13745439023113)) (lf 846777897163571348) (lf 7583965263) (lf 16175177901)) (node (node (lf 4228112407) (lf 131953475846196) (lf 4228112407) (lf 4228112407)) (lf 105016045559979) (lf 136903762043033) (lf 1859763)) (node (node (lf 12282306727) (lf 136355146301546) (lf 12282306727) (lf 12282306727)) (lf 4765294659) (lf 140202699612319) (lf 3211529))) (node (node (node (lf 1712273) (lf 3195245) (lf 1712273) (lf 1712273)) (lf 11879702699) (lf 129207314784459) (lf 136905372803273)) (node (node (lf 119307280490633) (lf 15301640209) (lf 119307280490633) (lf 119307280490633)) (lf 100617327796375) (lf 51132995510293) (lf 61030076833839)) (node (node (lf 2214846489) (lf 117660227125306) (lf 2214846489) (lf 2214846489)) (lf 33539064504365) (lf 121510733439179) (lf 16712130777)) (node (lf 252224121671548936) (lf 125907840344261) (lf 6174670880) (lf 3178773)))) (node (node (node (node (lf 40134926082057) (lf 3162407) (lf 40134926082057) (lf 40134926082057)) (lf 58827831877675) (lf 98531217821735768159698950) (lf 128108474179749)) (node (node (lf 117110136348821) (lf 13422362629) (lf 117110136348821) (lf 117110136348821)) (lf 132503030849705) (lf 15906513101) (lf 1071986469458690250)) (node (node (lf 119859250954395) (lf 125354526933016) (lf 119859250954395) (lf 119859250954395)) (lf 3825639449) (lf 6308945990) (lf 140203773452463)) (node (node (lf 1017911383730471076) (lf 126458065109076) (lf 1017911383730471076) (lf 1017911383730471076)) (lf 8523341879) (lf 12839352759550854397980) (lf 8523735103))) (node (node (node (lf 1417361) (lf 3326271) (lf 1417361) (lf 1417361)) (lf 3020251173) (lf 43985364631560) (lf 131407277777063)) (node (node (lf 84023517546408279781031942) (lf 13422362631) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 30789882642452) (lf 14027448519) (lf 16175177963)) (node (node (lf 10805813397) (lf 131952670539816) (lf 10805813397) (lf 10805813397)) (lf 136901614280873) (lf 135804116066455) (lf 62129655382064)) (node (node (lf 125906229469349) (lf 136354072559706) (lf 125906229469349) (lf 125906229469349)) (lf 1144019321196298398) (lf 6376054815) (lf 3162371))) (node (node (node (lf 1433759) (lf 3178833) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 8560262142083443769540) (lf 136905372803303)) (node (node (lf 144128933447761928) (lf 12214255633) (lf 144128933447761928) (lf 144128933447761928)) (lf 1499191) (lf 7583965257) (lf 1957999)) (node (node (lf 10805829787) (lf 109963377180726) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 136903761928345) (lf 16712130791)) (node (node (lf 127005875314855) (lf 139654620758136) (lf 127005875314855) (lf 127005875314855)) (lf 1613893) (lf 1004422578034032798) (lf 3178765))) (node (node (node (lf 14295127719955) (lf 3285391) (lf 14295127719955) (lf 14295127719955)) (lf 12819226795) (lf 128657491869899) (lf 9150666052579048063176)) (node (node (lf 7969714099905612644488) (lf 15704342545) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 9076653869361651925158) (lf 50583239688212) (lf 110621361578709332567638062)) (node (node (lf 270365) (lf 128655343566906) (lf 270365) (lf 270365)) (lf 11658617006051033448476) (lf 122610245066907) (lf 16711884985)) (node (lf 128104447402149) (lf 125358017413317) (lf 15772475619) (lf 3326229)))) (node (node (node (node (lf 110512261243017) (lf 3162411) (lf 110512261243017) (lf 110512261243017)) (lf 102816082665643) (lf 127008023109831) (lf 1044961022799544484)) (node (node (lf 1237015) (lf 15301640197) (lf 1237015) (lf 1237015)) (lf 1080961229026295952) (lf 8707854109071898132676) (lf 1071985919098699946)) (node (node (lf 1946378261) (lf 136349643374616) (lf 1946378261) (lf 1946378261)) (lf 66524279119897) (lf 119311441748167) (lf 9372026984762365821102)) (node (node (lf 55528894308389) (lf 139652204838996) (lf 55528894308389) (lf 55528894308389)) (lf 69823216672815) (lf 14832853197) (lf 17114783983))) (node (node (node (lf 1679533) (lf 3227973) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 110514274869385) (lf 131407143526599)) (node (node (lf 118209782210711) (lf 15301640199) (lf 118209782210711) (lf 118209782210711)) (lf 101716973740181) (lf 14966972619) (lf 130307900350669)) (node (node (lf 14832345237) (lf 102266661453876) (lf 14832345237) (lf 14832345237)) (lf 1116994424628740264) (lf 9076770979996205891734) (lf 16175177937)) (node (node (lf 30239724216359) (lf 131956697071716) (lf 30239724216359) (lf 30239724216359)) (lf 4228358177) (lf 52232909938719) (lf 3227907))) (node (node (node (lf 1187857) (lf 3244381) (lf 1187857) (lf 1187857)) (lf 3288719403) (lf 8560262142083443769480) (lf 136904835915945)) (node (node (lf 252219172996677640) (lf 13422362641) (lf 252219172996677640) (lf 252219172996677640)) (lf 30790016876566) (lf 941365585509941392) (lf 62129856929839)) (node (node (lf 10671579287) (lf 125356540198966) (lf 10671579287) (lf 10671579287)) (lf 855787295844221082) (lf 1117012018962432152) (lf 17114783959)) (node (lf 127005875364007) (lf 55531042021443) (lf 6376104017) (lf 3293453))) (node (node (node (lf 46731190509587) (lf 3162491) (lf 46731190509587) (lf 46731190509587)) (lf 16040583343) (lf 5436448837) (lf 9150666052579047833768)) (node (node (lf 7969822190145161560200) (lf 16643981329) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 9076653868811560468630) (lf 117112149942421) (lf 132507192090831)) (node (node (lf 88521290514576) (lf 116561655005256) (lf 88521290514576) (lf 88521290514576)) (lf 12685107373) (lf 999920078253867162) (lf 1040443)) (node (lf 101716705222821) (lf 1630279) (lf 59930162274341) (lf 3277079))))))
set_option maxRecDepth 524288 in
private def p2115102 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x16142be85a1022528762d08a1c953b106c3214a918a922a4254dc6590c892a2e0e6820e94cf073c17d46078c0e2ada4f3c1cf1511181e3038a6f1516181c5378aeb158a22344f38553112e2a7444d809f15da224c5448a6715352bb6537830f0c0d279e537860713ce2bae18c889095730aac17c49e7860229bc562888d013e222c04a89e701f21434285813b093201040d982d105460c3c4494a9d95722a744484ab98c0e0c645374a9d813e2b14446854909ca14f430383011116025407c8aeb0a152a2e191888e8c0f00240038607151529c638286428fdb1a8430d4607958a223400580070fda13d444c8553112e181c5698a7111511fb6562888d013e222c005800709ea226404a87ed1136181c4548a9d01f603e40b68af31572225c0128a6713ce22842858587093204ec0208ad30bde06cc45284cb05aa1c0c14c82590cb61d1255cc3f115012a7654e8a718f5e22923f6c00b000e13d444c8ac5111a2bb455c832b066a224c44787ed14e2228254ecac5111a0cd454e888e95f306f43264af783ba0bea579c16d0a1a14442738587113a2bc62d585e895df0ffc3264aed958a223404a809f1116139429f853d0a1a142c21e84c30932108c1fb8655004a03dc575c13b15d92b760de82da94cf002c0028a6695732b14446809f012a139407c850b0a7a05b4547c5870b5217a2538c09f151e06f45384a9d801200145744a6f953a0c044538ac5111a222c537874b0eb61d5444988a906060c2c3bf877d0ef622444478895113a228c1be82cf059a02440d989f90082167c3c84a6f914e2a74005800514de224418a888f157219d43388897150e229255cc8a7153a0c0457c4a6f914e2a741808ac5111a027c4458afb0ee62bc4537889b15e6224c54c8a6115722bba537c00b000e2b745374a9d914e2a743ad87590eae1d54449889b114222a41cb85b50f662294573c6e10f392a7600480071516229c57b87750ee62b14446809f1116002c0038a9d09ea226404a80fb15d6009256ec8a7158a223404f888b15ce139456e88a895ef2bdc57dc8a715f32b14446800b000e1de42aa8a6e95ef229c562888d0012001c19c8a8a95eb153c3bc4af386162bac4474af18cd22a02577c02501fa03ec09b815b02fd1cce350873295db05740bf4aeb8cd62a0254ecaa30cba2a7444788a1037a070c530889295d30a440f94ae786721d642a7809509ca297407c850b0ba604ec0bf46078012001c3bf877d0ef6225444e88a31516002c004837d152622642cd87910d421af4303889e90671fa443b883295cb06f43174ae394ee2242415c88510552b86204862895bf17cc3a94ac5958a229c1928ac895bb1dfc3bd889511462b6e1528ad98bf61d4a56bc59b0f212b560db86670be61ad430e4ad38016001454347ed83862a3a3e5c04f0f961fb2568c79d159f0f2c39485ec959b135c2f64acb8e9e1a62562c09f15920c34449831706422b12564c007000a2b1e0bc80de958b224444781cf14c12b0e2d485ec95830cb43bc4abf8d92010255ec3f10c352aae3668aaa95771b843144ab9837a075c33a88a1112e10243164ab79526226255ac6e10c552ace0eb864495630aa41d4835e955f10743214aad84f6017254ec009000a19d454e4aab8d9e0102554c75914b92a9e1f8861e954b0fb428448039102200a551c67515092016442880495430df41af4a9f8596188254ec1ef111d2a6e0eb88a095331d6c151832d05f12a5e2e384710b092a5636980409527002c00384f49523139429f4a8f801200140f74a8d8b96150a545c2b711212a26151832905f52a1e26b8438950b0cdc3bc4a83854e0b32538c00b000a29c444b843507fe19242f88a81913e29fe00580090c0929f62e4854294f7101c3144a7990fa206a53bc009000e0ada53ac41d14c529ce1f8846094e31d8c0058007083a298c537c4f5113129b62088517096218a2535c41d0c9129a63f3884990fa2122533c409086916f62de84110a2d29961ff862894c713942a2853e94c30a8c3ad832d05f5297e1f2860494bb13942a3853c94b7213c440883a94b3187c30e849b0d96010252bc61f0c3a126c1fa4a4b898a292a52ac717098a0172529c22f0d3d29460e8865f0c91293e37d869e949b1d5c3a94a4b84fe0172524c493049a0102523c22906c929160e1862a94871d441aa857e94831a8c3444a3f843e0d8251ec3d709e128ee111835c947317d43a94a37816202bc4f94a3584460d8a519c07909e528c63af83ad0ba61eaa517c079056d28b61af81690afd28ae05482dc94530f942784a2783860b6a512c79f0ea5288e2e785cd00b928863ae85f70ea5287e3dd8002940f000c0d08a06943b167c0204a1b870227e250cc2ad06c5285e34c869f04b2124c0204a1593f21a62509c2db0c0606f40cc819694231f94507c0330f7a1f62506c6d90c55282e3db80029413000c503c0330f6e281644087d69407000c42b88810f6d27fe4ff87e294030eac11489fc93ff220442b49fd855a0d724fdc3ff0a2d27e636286c3008127de23885cd0af927d620e853893e707144f8c003009e1eec44287e493df1f9402749ed83a219224f5c0bd0a7d27a60eb864893cf1d4404a89e583520b424f1c0950a1927864ed89dd061e06dc4efc3231249277618082cd13b70c3c18c893c93b304c408980510081) (ReplayFast.packedGroup 6 0x17b4095848100661f743e2882d0f060dda5bec039006e16d448287910f5e1b525b6c30116cf05e406c4b5796aa1f1c480808f0a26040c468819f11aa06645b388cd064e2d5c16682d5054601e446c80a905be079c06d4b6981522daa5b3c06b00d2014404a82d101ea0a8c0644b558f8e023c08188d1033e23545aa88f896bb026c1694b5791f2040c4688b53833e2d4c46a4b558a2606642ae8b5516ae03c45ae408f820623440cf88d511f223a4047854916da239435085ff09e2161c5a98790811f066408188d1033e1f1c4748b69011e00d404d8b6696f71a842c3879096f30f7c2784b6791f21f1c480810311a206640cf819d11d22da404788e516ca233418088d51156222c02f8b7906ce2d9c1be834300fa021446e817905ae00cc1e383cd0fae0e3c0f587b901ba1fe405b4b7985a60a8c1a1408f919a23a446884ed0a8a2384047834296ef2d541694b758b0e0f5c2874b738d421e42047c01706022354455888b00be0b5c151817901be037403c807105a60d9c1e383cd029e0a1405b87f90ffa1ee43e087ef0fce023c0278129099a17ba5b8c1c30c592db62a6854911c22c3c4724b69820623443e38901033e23540cc8b69119a15342a488e111ca0f945b68b6f80f213d25b6c06b00d203d416a809f017a0df446c88dd06222dae1c582dc96d3040c46887c71202067c46a8199064e2da41b3837d16ce237403c817905a20a8c46c838b078d2da647c8b5505992d9e1b38b6296cb1aa41f3860096c70c9c0bc83cd03d6037a5b0c03516bf026c16a47c78f8e23e430086a316b51f1e08188d1033e23540cc88f9006a1f1c47085510aae026c5aa8b5d96a60b4a5adc7b311f91f1e08188d107ca23942aa88cd002e2a3c474819f11aa066447c8b550f8e2d5e1668b5386fa2d4a3e3c1790f8d2d561528b538f062372595c36705991f1e180832d11b202a406e4103833201b403487c711ea040c480865f0eee084a547c54b0a8e23841f288e48207040c47c8b2d10371a8c30041038f8e23d40cc88f90bfa22ac445806d00d2017c01c803707ae17fc59588fd0daa040c46c81d7041a0824330830106520cbc47088d5119a2c3c1f183d90342239440d88e9151e055401987d70f721edc001807b0a3610b406d4a8f9156222c02f80a300061edc3dc87d70066020c50fc3750569206e466803509ca135c0bc85ef0b0e0b8e04c850e820717fc1eb88f503c622ac44581030ec60b8c40d8301151e238458783d909ae239439b872d0a92287c36f88cd03920284561c00310321eee44287ba951f01bc0348661083a116a50fc2390bfe22ac445805f161e0f8c26b88e50e5a152436e86db0dbe233448282db014a0e2402787e30f721f5c01981751585206e0cc806d00d2074410442e38bfe23d40cc806d00d20b8c5aa82130cc2238458788e50a922d4c46647bd82f20f32171c5ff11ea078c0cc88ab111601b4034805f037a083410486610602238458783e309ae239439b872d0a9208e413288cd0392205c3dc87d7101a00cc0d18155810605d406c41038bfe23d40f181991156222c036806900be23a417181bd041a198447083e307b2135c39b872d0472099436e81c9102e206440d87b90f7a1f043eb87bb0fce00cc001804f02ee02bc08185b7072a0552171c8e90ed60664036806b00d20b8c04f80a9119a287c1808309042603d446a8661012a156250fc8e9033217fc17180a9119a02bc058809f0ed622ac445805f05b60e245ab833511aa06841cb8393120a1d745478b5b07822b0c39684d7099e238402785530fca23943de83df143d2b0e36b872915861eaa5adc72f0e6e0f3436e847f16b305dc508ca11009d2a3e1c48367077a0efc39786d70f222a3c3d54b5780da01ac034821301ea198403c88e10ab2135c04a873711aa0ef415a42e391d214642d485b5120a0b8c5aac30105bd0b8e3ae806d00d2082410986370f560e241714b5386260b7a502c033140a205a5a7c0a90a352cf611f82390799210605482de8f8f23e459588fd0d461b640f181991156222c036806900be180431586290e5a1cbc0de83cf08fe10ac251823904122d3c18088d503460cd4194880d101e204c46688d90f721ef43e38b3d0f6e1f3c4208003003a0fa403e80da96a3135c3964b4f83c622ac445806d00d2017c31586290e5a1cbc0de83cf08fe10ac251820906022d3c3de87bb0fb220f4001803307d201fc15a812b09e52d3e13088ab00be1f9440c8847009e071c2098b4d872a02c416e4b2b965623e25a5c173072a0f2a5a4c7af12092d1e04182b4968b23345a1c08709e92d060bc85ec967f0da41e34b3d9156222c02f80a1014a27ca59dc6d7167306f43154b3786320da41594b3583322cce3508602966328dc46c4b2f8ef623e2596c8fd16571ebc58d4b298f5e23f2593c6a3161d2c962da8516964716242784b218cc2190a58fc7d700652c760cf8a5e96371dec4824b0d8b5216bc5864b19841a234258bc21103ae236258ac557119a2c4e04384f29623198419388d0961f0f943004b0d8afa23b2505c7b914152c2e20485169613021c15a4a9789d22a5a427c881109d2c1e24783fa85d3061417482d0960b139c2bf4b0383ae0842580c1db0c8929c620f8a7095ff12641fa4afd89320fea57dc5f10c3d2bce00b80de95db26b42a3899e95d7)) (q (ReplayFast.packedGroup 6 0x306e60d88ed187630d2622c4091887135c2194c3b80aa00e435e85f308e61a5a61bc76d0ea5306e0298055186e30ec60d89010f12310c3d687210ca230e430e4c4380a601543d6871e983730dc61d8789183530f618080ff119930ee02980550be617c438e4c1b91da308c6108039006a0e842d38c3b11ea1d744768587187a186c329863511c230cc60d4c3d984200e401a83a10b4e30ec47a875d11da161c1f884fb11c21d4c60d85390c6a062430e4c1b91d216ac60d4c3b806a00e42d38055186e014c31287210e3a23f461088ed0742161c61d88e1187a108c27d8c3f11d231062d58bac987f1d7c29c4c3d91c223f43b5861b0c4219fc0cc81b711aa2eb42d588e909ca2f7c517850c98770fc43108c3980aa00e40c384730d3930de4768c370dfa308a61bc8ed186b1e0447c4c3389ca14e2618c5f1036e195430f4c0d981a23e2617c2dd146e0b6a3f3c7e7009d30b60548c2b8812146a614c64f0c35309e03c809f01e9308647680350072161c2d38c210a92154c47488e10b561df460d8904984b1eb46114c218efa24144668587183223a42a28c2111c1308e3be890498431ebc47e8c1f89ae30760bc85ee962f0c9c58b88d0975723a42d58baa98372eb45944c0991b20c3c1c483a1183630744748c090a7930762c3806f00d601a45f6c5ab176a146428b8bad119a027c1ff8bed11c1306e2c384fd09ca2e7c47488cd183316ac5da4c1789ca27d260ac5fb11f1304e2fa88f0982311644704c0f89ce2f02529c7af14a5300e117835c94a71e342c3806f00d2015447e8c030e8e1d2c3af875d06ba0d7c47488f5174a294c47c86d9030e109c3c4859b11ca2b8427888e107ae188422c88f1181b023c605c6a30c05294e601878d0e960d7c3a3879f174a15cc5294c038f1a0e8402880350f560ab41af81150ae2300a604c09f05b9300e3a9805500a617e46014c078ebe14f2602c22f0d31300e2fd871c9803067c4684bff80d601a419c855517cd2ff60cc860297db2fb407b4bfb845e1a725fcc1950ea52f9633988d087432f941d0805500a2166c2eb4bf780a2038c0604bf58e421a5a5f9c2a506bd2f9e04a80fe97cb2f945f34bf180d601a405e8bef866603f25f3c3a100aa01442cd85da97cb1ebc47e85a90b0e2eb44708be517ce0e842a2806f00d601a407e80ff0a662fb6283845897d723e45f4c6d90c512f963d788fd0b0e0e842d48bad11c215142c385a917ca2f9e5da88cc97cb161c2d487af11fa0e8401c85c9175a23843af84e500de01a402a8be508b20f5c1f888f108e6206c47c85fb0ea6064c3c4869c97cb0c042e4806b00d2015401c83ff0a66107407b847300f2025446a82b511ea23f431486d70db20da447c88dd17c717ec5294be187fe2e625edc07917b52f7e035806906020c3c19288d9119a02f42a480fc952302f45484bdd867e02541a14bdb87ae14325ebc19f0c051ede1eb8458874300e401a87b7074217242d343a18b5200e401a89050b4e15ac2b683a111fa2e045eb86b70e762f662fd869697af2f4436b878d17ab1e743bf8389072e237446c82a906bd2f46037806d0f121d121d0c7b7007200d42d384e90b0e0e845e888d897a71dfc46e4bd18ece2f3e482877b11f21dfc46e82a915b12f360f2872e979717cc5e4c2ab0ea50e8648288e50b520e825e3c6a10c012f161568ad887432eb43bf88dd0ef623e428988ab00be13c42f384cf178a23d4370879d0c5618a413483a1079e104c534ca69009d2f163b18bc38bee2f061568752977f01bc034841d0cba152c22f4bbd8a961de25ddc087056d2eb626b85e69753067c15947c18bee1a5a3dbc05500a217743d087b70f5a2eb42ae88e50ab2014402a85d70ac623a42d4858700d601a401a82ad054e0aac04e88dd019203d446c88d51156222c03780690a32145c27884f300e202c41ff83cf07ae0224001845b0f7e1f0440388230212240446c88d506120cfc1c583690ce6198416d83c5069a23f447a81c50f060a3c10d47b797522eb42d485870f6e1d4a3dcc06f00d2015401c842707f6116a3dbc8e511d2146428b84f309e2179c2f48071079e11fc0bb85fb11f222ac445805f0bea000c47887b7011e1ee430187d70d5600ca5dcc06b00d20c041928bb781fa23325d6c8e5175a16a42c3806b00d22ed44668a3301ed2ed60bc85e89767067c3024bb1852207c25d7c3ff08b12eb62d48bab974223a25d4c039006a15a42d34ba786d223725d2c051006a04525d1c0a90a312e8604f8518973f01ac034805101ee03fc17380c8973b00d404e4b9b85221cba5ccc6d70c512e5e036806906622c0a5cac8f90f5a2c6a5c9c33105f52e464708b8f87ca13d25c6c3670f212e2e0b885ec962f01b4034830106262c5a596cb2d1713023c3014b878f5a24025c2c1dd0c992e0e0ee864897032c6c47c4b7f82f22b32596c8f90d462cb25bec4750b0929f63af8a7c96ef1bac3144b6d87ca2a1a5a9c4d70e6d040e375862a811f23e408188d116a6023a5b1cb2912092d5e31588f496ab0b6c0f283c4811f040c4688b55033e23540cc88f9011e233404a8b76811f040c468819f11aa066447c8b7716ae0c0403c808f158d1f1e1f186008f8b0f642008434811f040c468819f16ae023c3e3890116aa01e45b68503033a17f40698b6311f2222c02f8b7d0bd2) (ReplayFast.packedGroup 6 0x13c41ef84f30c5229b4316851b0a2e09ac51b80710b6e1f5e02780b30fd221dc3ff42ef857a0ffc5ef859b0f1e144c2c38c7d0ab2157447888e500de01a427883d707ce116c2798a03120a1ebc2c382bd0f1e2f7c2cd851311ca0e844808c7d0aba15641ff88f109e20f9c034806f07ae116c2798a03120a01e420784110c4a22ac036805f111623f433c8b310a3216dc177862b037a1f9460082090332180c35780330fae22043f1804f05121cd42f18b14980322ac02f888b065e0cd446c88d5010227ca58ac1bd115601b4034805f111608240cc86030d5e1cac01987d711021f8c0278269038a0f2c1e488d906320d9c58a88d48fcb06f403680690112235419a81a904110bbe03c88ab00da01ac034805f11161b5c372804f0fca22143ec8c010bde1c94394860303323204019812701120f3446a8301061e03d410488d905de0b42640c19900da01ac0348b3d047e0c0418783c901ea082446c838905e61eaa600c05f1116178c0bb80330d5e0a3c39b4b3180f20af42078411115601ac034805f1116161c04f851500e203d42f48301065e05cc46c89f318020b6a501c079081e104431288ab00d601a402f888b0b6a14642f3809f00e203d450188fd0cf21b841978b310c55280e21488ab00be222c3918a0309b131f64788c7d11c931fe04f851a98fb1894289806f00d2015427883d707ca238463dc42708b131e61d482fe98ef145c1fd8c1098eb1eb4482478f8f5a1e3a5eac3e508651e3e3c787b3172a014c02a89050e421e343c4878f11ea1ecc47e86e117be0af42da8bd50ae62f62639c66f18b131c63508c2185221cda608c06f00d20ffc2048c10962b0a8c1674a8f85520bfa3c7c7ad172a2f7c2fb8a8f0ea215bc2b8878f184223723c7c22f0d3a1e3c1b14a8f97be166c6388a8f172a17dc3ab85870ea623c4472803907f60a9c46a8b151452238258ac06f00d22c542304c71972a2a3c2fb8bdf0b0e166c35e88e518df28f430d4c69830a1922626c1850c892f3e2a88c4c951f1974470865111e22f7c2c3859b14522392318c5b517590af602883a117be23a415e89010eb213a454787530c62150c5e7854f05560302547c8e907420af44808bdf0c622f3c2fd84e90eb2150c2a7805101822fac4788a8f1877023c302463191d20af44808bcf0a9623843ac805507fe30ec21186310be223f447884d7151e10ca61dc2bd12022f7c474875909d20e843a98c3b0b0a319e1568c6698772f7c47484e9057a24043ac8753179e015401c8475055a237461d878918d930ee2a58055084600e423a870b18431dfc4824bcf857a24043d688e9057a24043ac8bdf09d22f3c6104b818bf62e02610c90507422f7c47482bd120213a43ac853d0b3601ac0348051006a23641cb8c2118d230ec3a94c69818203fc153809c9843236404f830105b9306e14883ca982f151460b4be58dd6291215ec8e9184224140298051057a1d2c3b383bb0ef623e43c6877f1806237215ec8e918d230844828bdf11b213a41d082bd1836150a5e8c30f05b90af615e88fd0c6223d41ff8b9917a223d41ff80550c5a108c0e18be498db31ac3a9463197be13a41d08055007218c43a982ad18ce161423a86b70df631ae0c986988c6318c431f8bd098d323a46108b8117be13a4631c5fb1791308615e8b2897d70aac51c452b919a02f446c42bd97be166c5f588ab00d601a402f888b0b0e239463188d9057a1d8c295875f11ea241437083970f3a16ec2dc86290c5613c427983cf00f227cc038807d05ba233418080f498271e2461042bd97d60af460985fb057930ee3bd8c14857b2f7c27482bd0ea60e845ef8c6311b213a42a1809f055a237415388d506122daa15ecbdf11ca13a41d0805500720ffc15e841d07ea238426b8753055a10cc1f288f118ce161423a86bd1875319e028803502250af66318bdf17d613a43a988f507fe1dac02a84230a9a111446c806d00d218b40de81c311a2084410682bd0681318e5ef8beb18c61d9c2748bc898cb021c27b4c638bf6304e6068c1298c31ca41e54c5f85461d4a62ec2a90ea5312636b872c984b0a9c3a94c218d2e15cc1af4beb97be13a41d08beb120a308429d853d07fe1d8c6124c2197d624141d08bdf09d2166c4728c210ece14e41ff8abb11ea107447084d7055610cc51c83e511e1309655d88f4984323645f5890518370c3c46c809f05ba0e5c46c4c098bf22f025f5c58707422f7c274859b11ca1d7c61f853d013e2fac05e88d9061e0b74600c3890716294c46e4beb89d201444668beb01812fde1c483ca97d7027c1ff875f02f20c942f780d909ae021c47088d5083a0a8c47a87530bf62faa5f6c6d911f12f7e01a80390b4e3084476806f00d601a42c38c4911fa2f7c5f688e897bf0e844768c21183623c461289010efa24140368069007213943af8bdf0a7a302447a8c1707ee143403c85f90ea6063c15582a703122fdc46a820918020ada604c3a1184223b46128901189223f43be890509ca30fc1ff875f0a7a18a436b86d90f5623e460482ed15b1305e3b18c1698b7067c15b4c5980de01a402a8c57884e117a624cc4911d9309661288ec98ab03dc4664c5383a21912628c0170869313e3288644989b19a45394c4b8dc223f2306c60d0ea531263d78c22988f28e461dc1890c4129ce037806914e5))) (q (q (ReplayFast.packedGroup 6 0x26b42d589b88443088434d44b98972130c22f4d6d89aa133c5084d6b815214726b4cd69124a0c9c4854d6986260c444834d6782c604526b2c6cb0082358e1f986209ac309e413e81969abf076c3264d5d845e33ec34c4d5b99f61a5a6acc4b909c5355e48e8c21120d35560b181129aa7015402885dc9aa32cb44784d4f89ae005c21b4d4d9276272c5b889689a97175426385db00ae059c39086350a7d352626387211a8f015c2ee45d98bf630922eac5d900b217526a2c73b0e7a1a5a6a1c167018535061f684589a7f0a9c3a9818b059934f615382ce9a7701a40124d399a72249418689069a730c84185890a9a6f139c2858509012e347469ac1130b0534ce48a80a912b934c60c984730d3d34be286813f0a1134b6322864d088a1a02695c967031a0bda694c6991a4f061c3104d2589ce11bc2b58d1987ee142252ec55114a319743bc4889862a2ea2443c38b06160f12442c551110719a43bc48818d2e093434f487f82f20c841e6487d87160c2c5134877833a180a435c76514b920e63ab8a5084df09bc68c401b80c2006a00cc06100310076030801c8037003400d4019801a006200ec00d003900ce41c8032800720e40014837907220da40ac8391029200641c88008fab20e43ea47f790721fda405c8391015013e435804e90a721ac429484b90d6212a3e9c86b0fa51f7643b87dc8f9321dc3e447c390ee1f0a42dc87710b51efe43e87be902321f440847fd90fa1ff23f9c87d0fe51f4643e87d08fd722143f5486f910a21ba428c88510a120864428820901f221440747f1910a1fc23f4c8810fd1207e440881e902f220440b47f991021fe23c3c8870f0d1fae44187868fd321fc3c347e191121e1a027c7eb009d1f763f4804e80671f8401947db8fb600ca3e4c7dd0065000e3e480028f871f0c00147bf8f7e000a51bc00f146d27ce00889f299ff17cc67f4c39831630e2639c55118e5055618b815485d30aac1744d238db22b8252ec2ab14b9333e19d8cce9a2f1d9468b4c938eca324a550c2a5154134861848a76816b003c05a4a4f8bee293a149c06505250236003808c834700240d141a58012069205bc00f016d02ce00780b2839300440e441c78022071a0e5c0110395104e0098412882f004c20b4415802610521f5c00b07d50fa600583e894a317e4528401b800a006a00cc0050031136603384d8803b001400e408b800e022a68fc66917790ed63ac83b49a3301b468c4bf18a9e2fc25cbc65f172d29d63b18a7489c701bc27144df80de137a270c06f09c10a6e036829a853f01b414f42a180da0a820c0c06b0301060e0358182853b01b414e417f80d605fa0bec06b02f9347624784749a3719ac3bc4d19848e0a7268bc2a9192534560bc8317078d344e238869c9a23107c3264d0f88e21a5a686c4710bee1c3434b4d0b803e03fa684c1bd1a0f0ffc3244a718ec629c2557c763155d34163b187529a0706d430e4c03855a300a680c3ef0c4533fe35f8697091e186a67ec16306bd33ee35c86bb008133e6350872e99ef089c1ae43a18742013a67ac4cb0bd933ce31382da99e309b413582da99df04a415a4ced99aa1912675cb730e6d1f7e019886b0fbd33a6141821299cf0b6406c4ce5837a027c16f48339066013a3ddc7bb00052b2e565835c907f21f441f4ce384c6098416d4ce1845a0d7266fc36706b9337603c82b4907b221441e4cdb8d46266266cc1310139335e00f80f4993b08bc64e4cd5831e06341ae4cd38dae33461ff8642999f007c2ab80fc999b02a46504ccb81522442664c24906b927b63b1874d13d9331e22f845d092a0fea662c77b133127fe26c89ff009d14ee3a4853a99870a941ae4cc187ae181265fc6750ef132f61b38cbb83320aca5dec759177932e63ac8778996f0ab41af4cb5842606141084cb38bf632c62748bc0995f17243d54cad8bf632ae274875282fb055c097817c99532ce417a4ca78efa264a652c9930efa267a651c1cf05ed32862da8518993f0fbc30d4c9d86ca0d740998a169937013c1d087cc99331a8439b4c978d7a1a6255fc6a10d311b2e3658abe992b08bc1b2484591022112649c1d705ed29760ee82fe876f00f401d86d4876b05940b48a5c85fb0edc02b83b485eb0bf43a582f495671d945594b838bf21d945c14c9185520d741b183a70229323e21084b7098a1d12646c3a71495322e2d285a3008132262d985ed190f128c28b4c85807a00fc1c34c8382d20ee2640c2d1059a04f404d4c7d87160b6a636c1ab0c3930061d48a8e940709441c347e389ca151c28547d98eaa1d7c4d5463988ea16021d0c8810fc50bbe4db85511305034647882ef07421e3c5ef88f5057a166c472851300de01a42c384f10fb20f5c1f288cd0aba238422c846107fe18d431c86610cb213cc28d851711a223f406680d10b6a24143d5838918351f6647a82bd17be166c472806f00d601a42c384f107ae0f9c1f283df11c213cc03c87d90b6a2414501845901ee0ffc63f47d980f2238406588f5115601bc035806900be222c28b85190bce17a41ff809f00e2128c090845b01ea10543308301108e234444287d90fe200cc0458b3183362c561b982b294072f7c3ae87af11fa30342fb870b0f121f9634b856f18d90bbe15e8bdf0b362394289878f11e222ac02f888b0b0e31f42ae80cb05de) (ReplayFast.packedGroup 6 0x1cd254ac6d115293ba6708819f11dd3b9e1f084329dcb004c007851a9dc700cc42e4de187ce1ab46f04ee1890a282272dc5f11cb53b7e1b48db49dbb22244d74edb8eae195c3bc4e638556398a012c0251db31dfc4a94ed78166146276ac58717193b4e190817907953b46357872e9d9f17dc35e86531cfb39f434c4ecd8a123b2e24783f69c9b0e447294b558ca63932012c77f004a2d52764c15f02253b1e2048432804b24ec01288891385397635686af1b971f443ed402592760c541b482b303320ad403c87b313aa0a443c189d10d7a17cc30e877312762414443887f079a372c4b4892102da1d6c07f8ea90049395e4c78b0b13952d563bf893b1206232445489d7063a2d544cf8dd71cae39744e1819f056e02043018605090e3b161ef8a089d87179c0a685ee9d8304042c24e5d96aa3972749c4d5090e1cb272ec77f13ae1ed43638b3703323a4c3c18d8713a2167c72e4e93966e066436383470f061e444e88c851cbb17cc310861d1b3b19941fa4b558efe24ec4eb831d0f6a0da45d489c3166e3a4c2d48e5d124236746e3896907162d526cecea10b520da418e82b500f22cdc0cc86c7120a35bc2cd857d0afe143c3c8848f026601041258ebb120a17cc50b873b1b3939761b4893b13ae0c7415a8079166e0d1c06581791a2a21fc1a28389071607ac4b480dd013e39743b38ab89cbb3a842d48d6f0b36397428783f10abd3a4e3bf893b13ae3a4c6c38921063a0da4760854919ba3aaa760c369063a248427688c9115226b415a80791c7e3aac2a9898f1d7a02343f78a0b1d7f100428b4ebd82ee04a42f44e93863a0da448188c911522ed40bc8b37056a17b41e3887f00f612041c5838d071e07ac74980dd0ff627bc64480b69d771e0c4e84eb987e23aca75bc2b507e63ad603c850e9d6713942a285089d6301c405a4eaf8be219fa756c5490a153aae273859b0a153aa62ab88829d4f12243964ea589ae24a2751c61d0c4219a41fa4ea189ca139c6b74e9f80ce35b274ec7570eb6258274dc0fb01fa04dc0bf4e998cba2aba528c55714a12fbe05e854f17dd3a5e34b8e958f1215f24fac54b13e929763ab8a5c9d270c6c5a3819b141d3a461b48da49d1f12dc2704e8d89ae3792745cd550b053a261b382b49d0f154471c4e858fc639845824e699cd215f235ac6b50c353a0e3f9808c9d03188473fc1870d3939f60c3861c9cf7165473cc08909e539de26a85e695231d9c5484e758c9e17c4363861c9ce70e4470c4e7189ae2eb409285ec9cdf134c352872c9cdb0d9c5b94e6b9cc2160a734c1630b05399e2f684810bd139960ef864c9cc7076417b4e618262026272fc013001a363c45b4e5d89ce166c284850b160a15f403c81310226123c15a805900a20d9c23a89f90f21396e3298aae99df1af43c8437186e233ba72cc6bd0c412d1e1b88b469caf0c746f74e55899a101421b44df891a137a729c179078d394646a805c9c9f370c31540cd819a17a2726c5f11579392e272850c9c9304ec07f4e47817a1d9c17c4e4582a616cc4f74e439a42224a720c7f9016538fe03885189c7b13342f64e3b87e2188a6e3c7671b8d38e61f8850880eb01d428c4dc58eb613a42a78dc49c6f12bc28b4e25874238944f74e358eae1932719c94f0dc2252a718c94d0db6253a717c179121138b61d089ef1bb213cc27883e707be2c7c03f87ba9c5719645574e29833a389e1d089ef1bb213cc042807d1c4b2c7c70387ba9c47054416e4e219bb22c4a70fc5f30c3938761d08e1b93de1f9c3df8b1f1bb2381a70cc3691a29385e1c589689c2b1d9405e8e138a9a107429f4e1180c201940f94e0f84ca09ac0f64e0d874227bc58f8dd907ce13da705c3a10fce27bc58f8dd91c0e1efc704c08109e5381e1ed84f09b070b746788d83016938163b38dc49c07020427a4e0191b223345f888e89bff0f943044dfd937e1b6c4de4dfb8a9611826fcc72f0e5a0a1c6b64df78bf6089434c4df586d237ce0b983c69be31ab426a848a9bdf0dc46f6c089056937ae43c87230de937a632281850c3d379e2f986c10c41379600b84389bc71ab426a872c9bc3067c3044ddf811a1fcc3f34ddd897e34726bec58f1af9376e37d86429bb316542c98a0e9baf0c740cd4db78b2636da6eac6a116a5374e358803310e527ae3b389ea9ba3135c36d872c9b9f23cc4608a109b9b067c5ed4dcb90fe221c490833312d1372621585e697b718145ed82b69b8f13942a48dc5817a14f26e1c1c113e137061b482b49b7f0e8441d4dbd8a9214226ddc199166d36e62c58db789a2179a6dac29107890dbe05e82f883370dbc0cd82b29b67211441d4db1852221fa6d7c9cd09ae26226d6c84f163d36ae1f5808b0fee210a6d4c3d703322bea6d3c30b05b5369614883150789368e26284209b432e8c4b24d9f8d7a186a6cec61d0c3e1a8436383f113aa366e4c78d9985222d4a6cbc55308ad36563538a0e9b2717c430d4d91813e0be26c7c4d7086d363603380630bd923b6476805c9b170fac6c4c0031085361e3bf8d858f0a26e26c1c7fd0fcd360600984a9082a000c4264d7f8b2635f61f384f09af7251c2d589449af3269c38589a49aef16242794d7586460c644914d739ae60c4418e893c9ae7248c184892491130da44444d718efe1df44b84d6f9ade16bc2da89a09adf)) (q (ReplayFast.packedGroup 6 0x17d431050778a8e142283ac49d02820102839c2a51e7141c6287861905a541be0ea8644a0db236402e506b982e29d4834c1670181419e00580090c1141960ee864495f30b6c36b8af8a0c7025c08a4f4389ce3d0c582506186060b6a82fc4d50b26402a82ec1770b2a17a282dc7510e92416617b82fb20af05940615055827a0262829c6d9129941464d48e9112dd413e491894b127a21f449f504d944e2692825c44d15fd412601b803507520e1a823c5fd01a20c940bc9045971a0f1a821c8ab00be222c3c887af06ce23f4801c3c7079a098c6c4c28f14212cb61eb851302f2032c276876b1156017c029805111160154287850900f2157c06c80df0852029c0518b2d11da16ac28b8c89176a4104242858d07d220ec42188450faa1054801801c965b05e41eb850f00f2036405185130ed6032c284855f085213b4455888b165a24142da8d88965b0f5c284850f02f201e406c80a30a261dac065855f085213b4455888b165a16a46c4cbb5090a3624820c3cf0a2d2cb658280cb0a1e142403c8b2d1cc2036405488d9207f1d842ec503d80a6014402a84e70a2e16ac4764ee187ae05e459e84ed1156017c0298051111601541e7903d00f2143c27388ed0b562ed471f8ebd1dc140f61e781791156222c06c80df0a2a028c2168bb5090a36266c483e8a0770f5c272850f00f2037c759842d11c140e63508727206f1e4481ac367079940c618081e3085240bc466854d065e23a481888d8a06701bc0368069206640d447a862d037a08343148199030e1b5c301818b0d421a643a28c0d11f940d6180875d0f5e23f460685f70e162abc3228ab311d206f446c82db07123cc43d5503387fe40cc47a875d0f5e23f460685f70e16190a819c06900de0ffc22d83d70bfa0344180806d0072180430286a1033208343d781bd11fa18ac39383fb0f22154c1b387bd119940c67cf88ab00be222c330867311ea23f45368c0d0d0640c42078c2f07260e2c4f787eb0b12382479a503194da3e7c455805f111618a428d862d0dca0b647d88e2ca05f017c445902d810e05e47f980df1c421f3c00e502b828204d41b04f479e8e13ca814c49b07ed409e2a98098a04b0f5c30050238aa603da810c48f08e5407e128829ca03b0c94729501b8266044a80cc1350229405e18482b2a02b17dc3b2864ca02717dc3ae864ca02317dc807c7630c9940362e1839b0f39402e2da85e6940f0f9c1ef8a06a01317dc37d8646a00b29b4207846907a9400e7ff90052002400a803c51b095a1462802c8771411400e6e189ef03da08f450750018382383c3154fff833a2822584c31f16113ff605480d89ff717dc3878f629ff3057c0614ff782be04527fac65b15653fce1b981a105753fc62048fef8b56145a7f6c5cb0a793fae0de809f05fd20ce41983a28b7f029c2df85189fd30a2c0ce81ec9fcf1dd42304fe5817e0bfa7f1c3890f553f86265845a9fbf06f41074fdd9416006420184349fb70a2474f4fd987320e6c5084fd78b5614627eac4710dfe1a5a789c65f1e253f4e2be84c70d2d3f4638885cd0f553f3e138829c9f9b0ea43d54fcb837a0bfa7e4c819038d3f1e1348fc6940b28140e34fc784c20f127e2c32905ed39662f98e589f87193c57d4fc18bde129426c4fbf8e560f327dec37d05a52de65bc87be9f771e7416d86270a2d3ee61488fb789ae1cd27dac3ab06b93ece2058ac303913ec61b982b31f5f08e41e24fad810201da7b4c02d06ea0ad41e681291ed20a4a7d5c3751f5305dc1e34e4b8a92392a7d3cdcb00313e9640881a49f4712b43144fa184fe0eea7cfc303169937b61ba8dec8b8317042028516967f0c0c1c58b3e9f3b00643e24f9b8cbe1de27ccc5ab17453e5e0438c5a9f2b12f43264f9387c612042194f918b363e3e273850e9f1b1f244164f8b87a211927c4c84908293e1e20886289f0b02c428c4f838b521eaa7c0c38f1be93dfe2c384f29efb0f2c09183c49ef70a2467887349ef311fc24084f09eef3dd41e38125024213ca7bac12b1ee7049c2794f718a9a14f27b7c735078217ba7b6c4cf1c593dae1448cf10e5d3da626b85ee9ecf283c0a889ee9ecb068458a4f63845a1a627b0c39705b53d7e27782b69ebb1bec7154f5b82ea17ba7acc16d01e93d5e05d817e9eab0a440f64f5385223d460e181ec9e9f0a444434f4d81fe03ec0ac817e9e971adc34b4e8f88ba3a3c2304f498cba10827a3ce0903423d160448ec587ce3b127a1c4bf0b053d060b083b29e7f05740bf4f3d8342180a35fc6c10d7e010279dc3391e7302541674f37896e109a79ac40f082227c2799c383070a0102798c5a90a2d3cbe1af824b06c9099e13382189e5b06dc30e4f2b85221cd2794cf030c013c9e16e8f15072a0e82792c3a906b93c8e23e83e89e4306dc36086bf059a0b4409e80409bb717dc6ed4f1f865a0bda78ec013141e3c5a78dc75f0ba21c543d54f1982be030278bc4ad02a627ba78ac2dd04d20b7a789c1d70662083a788c07b05693c3e00f845c9e1b0c745d44f0b8df61912784c53f1e0f130c2114f05898a108a781c3d70a113c061f98c289dff019c030843911bd3bf611b821a9df702043df4ed781023b5a77cc28907893bde18b8b089deb10f41fb4ef3897a1082778c19f18153bbe1eb8b6e9ddb003400888bf033e07ba775c06700ca) (ReplayFast.packedGroup 6 0x344350879111e22e0447288e906fa237484f8a6d0e9e1d343a388ab00be014c0288035111601541ef8113185e1dfc3c288d9120a23b417f87a90afd427e3a7874707120e2c17f88d8a13717d406886a10f220d9c84d82b2a13b08f41e2509b8bea23c45c088e51156017c445808f0bfe090434184f109ea122404480810fb62c7c3df884f0b12401284cc5f511e2180c84bc5fb011d424635087271a6f1e4468cc36707892e062fd8b8098b30bfc0fd82f8987706f41064b8191f22e0401c85f518b20fdc0378069212223a461d845f07fe107447a8d1917d223f268cc5f5007231641fb8b8100de01a422f841d11ea0ffc68c4c3ba12223a447c874d0bea2e0401c8c5907ee0f5c3a3843d0a7230ec33988d1170231641eb85f511e2034402880550c021814350819f0f221ebc46a85db06fa34da848d09111f130ee2fa8c3b11e1424658689011702100448285f518b20f5c47887af1877206c47e4b818bea31641eb88f118762e042fa80d111e22c3448085f711ea31641eb86010d421e441b38605033200e41fb8553119a113403680690f5e23f4192817920720f343158291037a2c6262cc5f501a21d3462c4ee38b362f7a6a8c06f00d20fc422d4d1996ee2d22672c5f911e931665978508982b048477184d8976f216426c4b958bf630323dcc66f0f712dbe1b382ba965f17ec6a84b0d8bf62e52443c6d91829120602a8039090217ec23a44818e9a2c320fac1f511a2100448287af11fa0a443b5851305ae276419f8b2f06020f14443838911ba0df41528a5309012cbe16b81f516de2cbc46e4b9f89ce1d4a5b7c51305ae2764180876b03ea0cfc1b388d100d601a41c582dd013e03dc03c8bdd057e23947bf8480965f144c4ec8401120a1dac19f836711a20a945978481880224140378069006e00e43d788fd0f220a443508b5311c2117c23083ff09021b541fd903d144112061eb84810c3223945b782d2965f03442f88a530f122e7c164861c83eb1004482805500a6014428982d713b20cd47288301145e1ebc47e836911ba0dd41b983671f3e1d7401b803903ea2edc35086d50bee2cba5dbc0d10f2107d63d788fd06ce0c043ae85f1165e1a8430e879103ea294c3d38644965f22ac4458f6b1d3e1cb439b86d7077a2c9656e8644945f01b40358069202e0ad40cc8079041a339407b49d980d601a4028908e8903194c5394401964a238420085b51d7d100665088ab1116100403887bf194210042da8071145d10062da80cf1942027c4ec88f5080219544688b2f090222ac035806900a6014401a888b00aa1dec47c8bb718b239443df80a3056a23343be836701ee23b404e859b19dd316646c809f1156222c60d88cd01461efa5dbcb2511c2276447a80cf0802193c47e85c119422edc5174c1b80d601a419580fc976f22ac02f80ad0fce1ba41cc879c945f328404f89d911ea033c200865511a22cbc455888b0f761fec5174b2f80d601a45db4a2f964a23844ec88f5019e100432788fd0b82120432a88d1194222ac02f8a2f014e005c3f386e9050e1e7413481f0945f02cc0a78149183512064ec88f5019e100432788fd19422c9447088ab00be222c05880af0b6a3afc2e089f1073e1ba43ce440199422c9447088f101a2100404f806b00d20f9427a8c5500f2235407b88cd01522364151877f14be23740cc8fbc819f276447a80cf0bee2cba067cb2511c2276447a8ca1013e316451788f101a216d4067840191ca014c028805500721df447684e71a31033e04f88ab00d601a402f888b07ca145c27884f507fe100403c81291c7e03dc46680a9019e236421c8765090219240de81d711a23ffc0f74a2f945e1af45974a2f93b223d4650809f18b2014c02880550c3618741eb81992126394462a88e5145e014c02880551d56424262ac06b00d213d403c808718a9424e0d8861c98b301ac0348c58a11f032407e464b8e8e192a781c7650ea52c962da851913b22c948478f02976f0c041938bb6a11f027c47a866111a216d4478806f00d601a484788cd01ee424c1eb89fb08b1424e03c805300a2015427a88e5012a2ecc728508f813e23d42da806f00d202a446c89fb08b21dec47c843d211e1e741c4886aa11f1d942fb86d717093c0e2da806f00d2393e4fd845e964b276447a806f00d2194c22f83ff164931de2c384f098b30c0407e8b1711992766455806f00d2017c44585b513b22c2c4708c5911ca146428b83ff081e1044608845f07ae19b433284f511a223f471f86e10f3a053c72749d981a2276262cc6250a26316433283f111fa304455d49d98b6a23c43b589d9119a31dc781806b00d240f458585191822238404f84ff20453c0e7818605211e18943c98513033e234428b840911c2316433987b493b323c43c9851300a201542ee8c77212627641eb8c110a2d2766065805300a2015430086a10efa23b401b80390f222c144ec837d1cc131de01c8c76a12b16242be88eca127142c029805100aa139c848c77d11d9423e46a908d812a142a845c81d038d330e1be8cc2a1130b7c05782db029e18ac6788f34a1070b44166813d2105421e15282cd06f70de41bd8040a10b0a9c2fa82d1059a187430f813d0936420e12c8040a1031f2c43d507f8cbe2a1283ec74b06be0d940a0824b008141ee19b8339004141de2729076a0f3)))) (q (q (q (ReplayFast.packedGroup 6 0xc2c1cb83c506ce33e43c850978dc22d6a726c23f0c052cce02880530dae1e4c1dd8e4d0f6623f436d88f916661dfc46e9095845e330a599c9d911a2014c028800300aa39443bf819f11ba2ccc6024e4d8f2624043da88d913b223442fe80d100a6014402a8e4d1ca2067c5eb8e6d202d39363bf877b11ba23e41be8ad18d6e1e424ecc9d911fa2b443d98900996b01b40348cb495a32b4436b89d911fa23641878e4d0b6a1dec28b8f6111f2189c7ad865b11e9393646c89d911fa2b4436b830f11d2393447a86eb11f2000c35b86990efe08bc46e4f6780a200d411781129eb701bc03686b70e89393600187630cb619140de8f6095a3276447e8ad11202319e46c839700a61e4c02883bb0bfa000c02a879d0ef61dfc3be85a90b6a23e446e88ed01a21adc47484e90afe319c1178cc30d320d7472886fb06ce23d480b81991672065a568cb5b13b3078c46c839713b22b4472689010eb223a42da879c9c9b1c8c58bc7930ed61ed2568c8ab00be1b9c37486e111ea1d5c480830f15a21f9c7b08a7903912766391879313b21ed2568c3970b7605cc56849d98e461e4c2fe800300da01ac034805300aa1e3c58b89d91c9a233419d854f01fe36245428aa30cbe238447a87210dc22d4435086a311f21a643c882cb031a0822726c9d90bfa2c5c47288d9072e22ac02f888b02f20c3472685b90b760f1c1e5823b051227bc6ec85ef09ae35b447083750cea152c54288d49c9b0e5c001879d0dae1b8447a865f18a5276646c88e90b6a27645d188cc93b323a446c8397067627642ab88e10b6a000c3ce8b0b0a2e1b5c47a83ff0cbe190a58bc8d9162e39344748ccd119a155419d89d89c9b1e3c01c83f720ed2c5e3c788d9072e014c028803500aa154455186751ca21de4181833b119a28ac47480990fc52c465888b169c6f01e415a809511a931763b38c5c9c53015401c84e708e62f8a6c4c06b00d200d404e80fe99cb0c3c1704c3d8caa23425e9c8ab00be222c5e8c2891b112ee60358069182213cc28d8079013e03da5cac3bb031a0d925c0c00300721b5c36d88f90d32061c7514b5d814e170c28c4b2f896238da586c1b105a52ba600b832115d128be1e7851a8fdb0f5c3f649e98ea22d72443c4a509621cb23cdc37d17a514ae15382d28903007406f43c98caa27a20a6c2910799035e04388cc811f0c3c5dc83250a55000e67280030bea2cba03ecfbf0bd9000e03e808f0bea23c458689010c4a2e0447280d10e9a1d1c029805100aa035c470842314be2c3c29f81990d42027c3c88367000602f446c814d1ca20c240cf88d105ba28bc33b839716910536586890106fa23741c58bd080070d9c586890117022394001808f0e9e014c0288055119a2c2446a837d190223741808e4d176a24142c485c911d9035e5868901170217d4478807d011e00e41fd80d10e9e1d1c037806d00d2118422c83ff0a6618a431681bd01ae1e441b3814d119a0f2417d88d90626070c46882090ce6066447e8603202e1c9c46a836706fa23741c583c4879323341b38b0d0e9e1d1c1808179078e0e2484f82ff11ba0df41a0414d86ce01ac034805300a2015407e80f7060201e416382b51ca1035e2fa8b8100720fec0378069029a118203ec0d700f905362fd85f5006e00e439e86d481af17d43a3808f0e9a14e41ff8b8100de18b4314803907f601a402a86250846118470288d9038617ec46888f90ce61b6447e407d919a17d40688003170223943a6805300a2015401c85fb08ea42545da40038b52023c2fa88f10c4a2e04472874d0e8e015400188e114be108c06b85388007000c03e85f501a2120448287af110e23f206bc5f5212e23c203ec5a9011e17d4478874d0e8e18a41ff90970a71000e21485f511e22e0447285a9011e144c3a687470c0a180c1f383df000618b431583ff095a104c29c879b108d000e2fa88f10c061a845c088e50c0a0f7c1f38429172a16a404785130e9a1d1c455805f11160f2431483ff095a104c29c884d109215343ea88cd029a1f9c0e08003003a01f40bc80d6829b17d4068879106ce2c344808153029a0c941e343c98bea03441358c3d02a605341e4848112090f262fa80d10d421e441b387af11fa1c9c1e44c3d89621b5c2fa80d10d421e441b385a90a262e044728747115601ac034805f13de1f74434879b090224142e287af0f56162447e838909e61c9c71483c500f230f23cdc5f501a21a843c88367161a24042a688cd1c5223f43d789050f364072714cb8111ca17d4478805f11161c943578dd91eb6283a5cac5f511e216a404786250e9a1d1c037806d00aa027c0a8853d0a860ffc21184450c5218b42a686d7096209ac4668e290c061a843a28b949c5306f45c088e50bea23c4455806d00d2017c4458199041a38a4468408f8bea23c45c088e51156017c44588e914da023c4708a5f161e0f942048b0b048213c427a86290c5a146c7c9812904d63d9a047c0550c4a109c2fa88f1170223a401c83fb00de01a422c808f013e14645ca87af0b6a2412047c74f0e8e023c18090992137064417d5099961a240418788d8972b2e5447e408f8bea23c45c088e511d2034402f888b03224264350879106ce426c46a837d11ba427c7bb83c5047a428427886050912023c3ed80330d06204443986b10522068a850d0990bea) (ReplayFast.packedGroup 6 0x1be25f8c737120a1a0c3ae862500be222c0bc828f0bda17bc2d488870f561be41c4887521620f1a5aec08f120a2c4447086d70e061c2c47e88f91653135c561c6a30e59072e0e58831971224020e5cb1111c2072c00b808f120a0c940de875d02f2037404f883105fe0e241e58291165120c6029805100aa0a8c1548e51111223720e5c2ab039510c656181c683970154029805111a22d74728808f120a0c9458888e105ae06f43ae86251156017c4458179179a0bfc04f80dd02aa2fc413481cb1032207440b8a79104e20c421881530746013c1b48b37096212b425283cd167a10cc1498e93141d10c602f888b0bda399c21887db034218125f8c08f120a2f340bc80cb00a200d470c83c711ba0d9c1af8115018613a48544bcd87120ea45cbce1911b92d760478905064a06f43ae8a890652027c17b838902f203641e3807906ce0b3a588c1bd16ba236454dcb9712022c44001808f120a2a6c47e875d0f6e2fc4155809f05fe0e241d488dd1c3205e41e588d505222a2446847b78006023c4828a9b11fa1d7403780690c9a1c2c47c8c0d0f6e206a5cbc003011e241454d88fd0eba2e5c32e88d10c8a0a4436b870b17fe23e25aecb5d011e241400181bd153623f43ae80a911d21074324864d0cc21b5c38588d111f21a8c5e68c0a96bb0c345ae4bf187fe107428d88e896e70f5c2304b5d8006023c48281bd153623f43ae86251e2a0b745ae838911ca2dcc5f888e9083a192432686610dae1c2c46888f903ca2ffe351872e97e322ac02f888b0a32401c2db87e71c4e29e40ce81c896bb000c0478905153623f43ae82dd07122d742fe80d100de01a447c8c0d10360f5c22c83ff083a23a481e85089713023c63a4b738006023c4828a9b11fa1d7460588f916bb1c2c3d5864d0b520ffc20e8d6b11d12a6e3ae8703153529d604f80a914ea23a25abc6d71c5240942874b33859a06644eccb730c051ee61fb8510811f27645ab808f18ce023c4ec87b911d22fc43ad878f000600d44688b3309ca1f8c62f8098966723940478b5716662ffa5adc0030ea52cce4ec82d7011e1ee470088e916ae1d6c36b80031d32238400b83e51bca10d426b83ff11fa195c32147b9811e16d459988cd0f7223845bf8b5a8f73144c0478b570dae27643dc8b8916b9319e5cb8bffa12e23d23dcc51313b22d5c04786d70bfa2e2447a86e10f7223f25c4c75b000619748324b338f2627645ab86d7011e2e2447a8b9716661d6c19987b311fa1b6c47c8bff0b6a014c0288c730a32027c54c83b906fa319a639c06b00d22e745d080f497ff1d6c0018bff004a428c46e4c4b8aaa3b6a5c4c08f212e2d5a5aec8f518e6312a047c901171223d45ab86d70dd623e437088fd1eb61bcc37888ab00be023c47485b50802429485f85ed217a032c2af842909b2215c5ae83a0a17b023c47485b512022e2447a8b570de21bcc37088fd0dae1bac47c8f5b0802429485f85ed0bd2017c44588cd0a2e2c2c31388e109b2154c339885911ca234485e8dd8a17f22ac02f888b02ee05cc1d08b1f0a2e189c20488e10ce6234485ec3231fd142967338179119a145c20488e10aa635fc472408f811e429446650bb847a090c1e650b58912120c2f7408f96ae2e2447a86eb0dc224044ec80bd216a023c85d50b593b202f42a68549216a238285dc06b00d2017c02980511116015407b80fd183601e41978e511fe623440cf8bd70c0a0aec855c48706ea374a5c4cb89215623a285cc23b052542d685a88e4a16f0f040f650b587ca13d41f289d900d601a4029805100aa01e407a832b065e39445d988d0a14b05e485290b49c7b16e471e50b593b21dfc85488dca16304ac5074b89920227645ab86d70bfa22ac02f888b0b6a2e2447e86e9216242d40bc8325176a17b43948725079a0f2c095839b1c9a35b285ac8e1080216d44ec8b570dae1d94001805f111623342a988e520ba417c28b83ff0c86193433081bd11a20c8c1488fe903e242ce50787cf003542c63b280030852145c1ff86430c9a075c3404b899202100428989d916ae1b5c3c98b890cb61964599855913b21d9485650a39c521d4a5c4c06f00da1d147ad86a117112d5e4ec87930bfa22ac02f805300a2222c02a90a307120e441cd839911ba0aa4858890116ae42cc28985b50a3217743be809f0ef623b4068851711f215fc7b3886b06ba330c47a83671ca23cd418c8071056942ce4ec90a307120e4446e82a916ae42a44744b57a1421d242da8519013e0bfc0de886b16ad42c6851839111ba27641c485fd0552000c3ad90b10ea5428685088e8a1630aa43c9800300a6014401b80550efa1dec47688f9045e0d94661857b0d3a2f8c35b8721172e0774857c1bb032d42b6001805300a201543be875309ce23b2855d0a113b142a60018c5ca14f0a8c78f50a580a6014402a84e909ca23b447285af0b1217a2850c00300a6014402a877f0efa237485088eca1472764001805300a201543ce877f0efa16d446e88ed11d24286154909f89d21d9c3a94cf98332297a633c0030ea600d41668185045e0bec648809f09d232844744b3385520a8c01288dc93b322ac02f888b11b20e5c4ec88d106162ccc67c890118ce1e747b088fd0b7216ec0df82911736378c1d08f7d21331abc58f4cf98f6623f44ec88d105222ccc2fe80d111b2)) (q (ReplayFast.packedGroup 6 0x625b6c08f120a0c046f682d7055e0cfc0f187af11fa05c402f888b181a1a0c2968a750d5a1abc50787cf00322d5c5b688e096af023c482903120652a6e047890505ae0abc19f81e3060224043d788fd0bfa03440b888cd1156017c5c88367202e38dc54d8c0d0a92154c47488e11f3e135c7bd8b570bfe10cc21c84051936006254dc06b00d201442858a9b01ed2e4604789050f5e17f4068803700721e4435086d517222d5e04789050f5e23f42fe80d102e223342a980f111c2135c5ab872c972300dc04789050f5e00e42fe80d10f221b540018b910f461e9c5f84b918bfa03443c88b910ea2139c5d2835e972317f435080d11e512dce2a9850a96bb02542874b2d812a0b4a58cc09f14fb13a453e4a9b89ca032253ac8ab00be222c04089e909e2281c30149e989de1802296cded011e017c4458ff309e6164c2c4851f8fbe1f82240c2a313c9079e19a8553012a342a0e5c3c7079a098c149417182e22d7447e4171811e24145c38325039623d404789050bfa03440b8848102f2079c3158629037a147c350879106ce0df41e683c711ba0a441c4838b11a223643b082a31f89147e301852d0c01079e0b881cb11ea1dac2fe80d10e4601b403481792072180c300819907ae14b43168e99037a143c2848b2d00f223a406f854503ce19dc58c44818bfa0344029805100aa3944240851f02f240e228fc05500a60144728848102e2072c47a85fd01a21c8c5eb86030c0223440cc851f0c5a14b60bc8ee1207623a228fc3d7039623d43b585fd01a201b403481bd0c4e083474c86771d662cb4474448182e213b40e588f51156017c445862b0c52378c2408bd70c061804396872f03420f3c26b84cf04c20fa441d8843102e282c1d08033038e02ac0aa4481839623d46f186290c5617f406888ab00be222c35086af0f220d9c788817900fa3f1c68a84ad02a63c743f38f3502aa1ff416c80b682e3014c028805511ca120436b851f1ca205c4350852c82e3072c47a862b161e1cb439784cf04c205c2296c5fd01a22e34584451f839623d424086d71bc618a431588e50bfa034402f888b055e147c35086af0f220d9c0bc807d1f8e411c1e68f1d0e5616542f7451f839623d431483ff0c5623943b580cb00de01a43018b0f0c021cb439788e107ae0f7c267823903ca068c22c880d0aba21142898412890323943b5808f120a032c0378069006a120428f88d50a5a29d4301860103320f5c22c855d181a1d7c54d878b13d2176254dc00300aa00e434b85d909d211ca53ac76b0bfa034439181cb0196000c03780690d421a8c3c888f906fa1a6434b88dd160e411c153818708b60e2c640867906522362296c1cb0ed617f4391800300da01a44708677164e2c3c52f84d707ca23e435081991bca1a64468818d0419147e47280871722239424084290a3e2f5c817451f885223940e5876b0bfa1c8c001806f00d21a8435188f90d2e2c1c22d867903c640ba240c8e5039623d43b5808f120a17f406887230006014c028805500720ffc3168629037a09ac37186d911f220c429684290a3e39440b886a10d321a5c23985c909d238020b8c0871156017c4458bd70c0606847108e270f9e05c4240452d80aa108a28fc08f120a1d7c2fe800300de01a401c852d0cf20fec15384610a3e1d4a296c00300a6014402a80390ebe0a9c3a984e90a6214b42398a890f562f8c1d9483180aa109a0e5c0cb1062238453a8f5b11aa2e245b98661207a41945c48901106223845b9866111a20c9c0e5841d0c7a23a454d884111b1419604789050eba000c32681dd0686063c822c185190140f631b86350f6d2dce5c48a75106223840478905019617f40378069207a1c0c38588fd16e623e27adc08f120a2e1c04789051eb61c2c53a88e51062238406585fd0ed60c7c81e86611f2e234281ec00300de01a401c8aaf0aba3e4a7adc83111c2023c482806f00d223e47ad88d10cc21ebc47e8b738d4618046068b729f270fec2304f5b90623d6c4704a759062238453a81dd15353d6e0cf808f120a01bc0368ef10c0623f435087030cb21d1253ac83111c2072c46c830d14ea0b7a714c367156131ce0c6864497e338a45e048319062023c4828b5d11fa135c2fe80d10eba05e419285ed0b522fc435086a311f21c2c3d5838920892fc65ae88fd09ae05e419285ed0b52023c48281cb0eba1cb436b87ab07122fc416d88d897e32d7447e84d702f20c942f685a9011e24143ae872d0dae1eac1c487370512308446885ef0bfa000c01b803903ae19341ff90471f262fc436a4b5d811e2d22588cb3d0c05072e0478905039623641868b1111c206f43ae800316ba193432283ff18e6196c46881bf002e10dc21a84cd07b23d6c7b3c17901b93d6e455805f1116029405089f09d33139481e88e898e706f4001808f120a1d745ae864d07fe19140e588d9061a2c4447086250bfa017c44588fd09ae2e2434081e308660f8c63988f90d46302c3968737047209ac0e48819102e203c5078827034605d47b44c739622238447e84d7037a000c04789050eba2d7432683ff08660f9447285fd01a2015401c8c730d421a5c34c842108e613942e48e019ece15fa6b5c8ab00be319a639c08f162223840e588d911fa135c0de8003120a1d745ae864d07fe0c34396826b08660f8c5f84c67a102) (ReplayFast.packedGroup 6 0x23c4001805300a200dc01a80550ebe1e44310836703320b043a884e9174a06c40c38e51070e405c1b2904911b10b060cc83670006014c0288037006a01543a982c11ca2306c1c34d6b835619fa60dd01718ba2362606c4d70e5a1cdc04788f10dae000c14888d10caa23d436c88f90d7a34a25dcc05500a601447288e0909da1dac04788f10006144c58984f1119a0f5c5dc88fd1ada241460d87491ad61af447c8c0d011e23c400188d105222d4c39788e10dae1b6447a86531bd135ae61388d105222d4c3978d6b11c135b604788ab1116402c82f85b509ae41046c54c1b80aa014c0288e51162623345dc88fd09e20f5c60d808f11e2000c468829116a61cbc47086d71ad61af447c86d911ea1d742968653031e19126b5c6d7011e23c4001861b0c42194c0c388f50d322fb25dcc4f107ae144c276876b011e23c400186c70c36193c33288f50ab22ee2675c05f11160a446108b5303e63de48594c1b89e20f5c02a805300a2394458988cd0a2613b43b5808f11e2309c35e86c711f2306c47e4c27811e23c4001861b0c4219b410085591b11306e27883d7011e23c40018c0d8f6e023c478866d0caa238469188f497e30b34169833901352ebe0d882d09757027c6504ba789d61d4a5cec7a10af92e2604788f100da01a40d5818f04192de621985df16152db604a8a75866a0b424f4c75f0bb11ede0d5861e8a5b1d743a94481847e08ec0f643bd831e1d4a0b8c6510eae1de2068c1870d31023e5c4808f120a0ef446c876100062f24028805300aa05c4466852d00d601a43db8901011e241407a809f077a236405e88e91fae23b42408e5106321ebc47e85fd01a222ac02f888b09ce401c28c88e50b6e29d4044808113d21a8435686af20861f6c2f08b7893d30154029805109023944455805f111627a42788f470c0529d60b888cd077a2364035852d00d21edc07a80bd11d224040478905013e14642db805100a601547eb88ed09ce239480384811ca20c643d788fd0bfa0344455805f11163fcc2798e2d0b2616542f085df0512326482147b7811e2414480805500a601442408e5106320ef446c87610a5a05c4466800300d601a403c8a750ea62e743db84e709ca03f45d588ec96af027c7eb4a7585522e9c15a47b789f22e72240c08f120a0ef446c87610a5a1ebc47e8171119a000c029805100aa0a8c3a98a750f1612041688079012a239427a84f307ae0f942c488e111da13a447487b718360be417d8c0d0f4e2cce0c686988f6f01bc034809f01ca2ebc28d448194ea023c48283bd11b21d8400182a30ea605c4466852d0f5e17f4037806b00d2014c028805500720b2c07a80ff013e02f44748fd70a3623b41ff84e7090215640c283fb08b61edc33c4a75877a2364151852d0bfa034459943bd8a5a29d41c4838b11ba0ef446a837d19860a94294c18705990ef604789050f5e23f41de88d10522240418782d70a5a05c4466800300d601a4028819f1de207b415b88f9037a070c03c88f501ea03fc3ae870b0c9a14a40644a75877a2344480830f0a5a05c4466806b00d2014c028805514ea39440cf82dd184e0ada53ac08f120a240418787af11fa0ef44688291078a0d9c1e5852d0bfa03440b888cd1a7a1e4403c80950d42239461085e509e50ef6480830f16da06f416d8a7511ba14b41de88d506fa0a945ab82cc877b023c482839507262db40de8901061e14b43d788fd0bfa03440b888cd115601ac034805f11160b7c04f80f500f23fcc15a836706ea0ef46b68cea96db29d446e852d120201b4034805300a20154104819916da0e245ab8e51030e405c1568cde96af06642fe80d116ad2e461be879096db01a4036852d0412066453a88dd12020c3c2fe80d102e2233403582dd013e03d403c82b711aa2d5e1be89d894eb2404187852d0bfa03440b888cd00da01ac034838b05b60b740de809f041203d40cc8b3711aa0b2c4ec452d9202023c48287af11fa17f40688171119a01b4035806900a6014402a83010a5a237453a88d907160b6c16e81bd013e2db446883351ca22cdc1b48b3f03320ad47e38177041a01e403880f717e22d5c5c888e097e3023c48287af02e223342fe88e5011a154c3f78677102e18940e44b6d91b20c04455805f11163d3c14881bf06ce0dac1b68b4b0f2235b46384a7582e22334029805100aa0cac1978e5111122342296c301011e24143d788fd02e22334455805f00a6014444580550a5a23643b0832b065e0aa41d48e5111a2067c1488ef103da23e40de82ff013e038c05e80eb11d23f5c4768eab11ca146462d851b0b5216dc04087ab0e1623d48008f348a5b0d1c180808f120a1ebc47e85fd01a205c446688ab00be00dc01c852d11aa0cd41be88d10f220a4435086d50e6e1cbc5a98683094e13545a58a751ad60e840e187cd1537006c0f84a75811e24143d788fd0522017c4458393037e0f147be8fe914cb3e341bb452d85ae0d1c180808f120a1ebc47e85fd00de01a4157833f03c62a6c4728ded16da2e444708bf10cc223d47008a750c0214b41eb86d914ca1162700c08f120a37b43d788fd02e22334455806b00d2017c44586a30d5a1abc29687db163e01e404080f7013e3c9c37187bf193710343144bf180de01a401c8f929723023c48287af11fa05c402f888b07ca135c21c8b0f1cba))) (q (q (ReplayFast.packedGroup 6 0x23c478806d00d206dc3368212857b144c15e803911c2023c75c88f08f3701e416740cf819e1e6c47240cf97da023c47880031692033c46c8bed011e23c40018053006e0f5c27a82a700f206c430e82d303ee0df446e823107162b740cb4bed819e236404788f100722384001866d0cca194c46888fd11ea0a440e181ed16c2066431083d707e2239427885870f220d9c1be8f4f11b9100606788d9011e23c401c88e1179e19a45f688e9184e313475481b1080131363aa8757120a23d42da8397212e1e72613c8e90672233446c8c23999a31d25f6c00300a6014402a8759054e32ac3d68c2311d9033e067879b811e23c401c88e107e2000c3cd8c270c411e6e04788f1007223841f880031ada23f40d8861f0cda194c46888f505222d82067c8e5011e23c401c88e10006033c33686650ca6234447e88f505222d84613879b1dde18825b0c6a103ee2fb4397479b85460b44169832b06ce21fc46640cf91ca0a8c04788f100722384001806f00d2014c0288055019e23a43b38cab11da162427883d70c36116c6b681f707fe107447e88f917d223d2067c79b1202239428982a3011e23c401c88e1000601bc0348b6106560ca42ae88d1019e118422f890507ae0ffc0d887af09e2145c30e88fd0bbe31c25b0c8e5011e23c40d8808f11e2000c30f8eef05a12d260d8861e8f370a8c04788f1007223845e7875b065a3aa41604401811e23c4001861d0f162d82160c1b11901035618182b280730b045a482c10f6635b4214803901aa1e6c3c840d592020af4771851319a100e604788f105821e4c06a84290006014c02880550072394420086670c9e234401288f511ba2d6c4748c3918ba23641cb8c498386418261cc4e507e9100604788f105821ecc4808d6d0006014c02880550c3a066459b877d11ba23b420088e909d230e2200c2c10f66240418c8d6d01aa10a428984010ab2140461ecb8d056530e600188e9057a31743c888d906ce405a160c08f11e238dc1608c4d0852000c3da8c3d0eae194430e8de909ca30e261ece3711fa135c06a83d711ea30f42728c48987b23f416088f501aa313471b8ee30f6a1e4426b83d71d8e23a40018037006a1d6461e87529a0f1e443c787b499a3156420042c185822e1a61ecc251c4d0b0662682c111f230f447a88fd0ed6135c06a83d70852023c47880031156017c029805100aa00e41fa8cd1054e0aac0c982ad0312394446c869911ba187418c86d707160da433f872d202e078c12081a51ef610cc6fa880f080e27ba668cc4d058223e461e88f511fa135c06a83d700063884624cec711d130f606a84290006015401c870b0d2e1a641fa847309ce2352160cc4d058238043c842c191fa31343d6890105821a94353808f11e2135c06a83d70006014c028805506ce30f447a875d1892234432a861d1e5a0664728901711b2075c6838432989322ac02f888b05220c8c79583cd0dbe1b745acc17316b130f60018037006a348c4748e371c420a9c71342c191fa135c1608b1b11e90b0606a842900720fd447e8c4d011e23c470087910eba135c1608c490caa366446842c1811e23c400184e5058218746108c3c989b23f426b80d507ae023c47880030d4207dc30988f91ba231243af8c4d0dae1b642198cd111e93126214805511d2108426b80031a4623d43ae8c490c8538de06a803908520fd26e8cdd11209389e15683869c431d7c27287529ba31a846b681f711fa374447c4e019dc623942c38a3d01a931363508d6d16a223f246ac1931441035646a88e91c0223d43b18003011e23c406a861b1ada23f426b86a10c3e1cb436b8c4c9c03000c04788f101aa186c6b688fd09ae07dc47c86a116371b6439648d58006023c47880d50c3607dc47c88d511ea144c2148b1b0006023c478861f0eba30e26f4c1890ea530e60018055186b10846344ba58842190a46ac0d5011e23c4001861b1ada07dc47e8d2311f1035606a890111aa23a404788f10cc623f432888f518ea2aee2048aba81ab23544748429011e23c4001876b01aa195432788fd174a185461a88f91872241420085590312061c34c8633215930e6001870b01a130d646884d70852000c02a818508421dec482875d0c9a1b5c7954c27811e06c44784ba581aa023c478865511a2193c47e80030c421a846cc40d591aa23a404788f1000623d45d288fd01aa348c47c862103ef023c35e88f081ab2e943b584290cfe023c47881b701aa015402980510632394206ac8d511d223d42048ba511fa135c02a805300a2023c478876b085219fc0db8e51086e348c47c820103ee18540cc8b5b120a035446c8bdf166e23725efc76105520ea417b40d580aa014c0288e510ed6405c1b382b7011e23c4677858717be166c2f78c2701aa23325d2c8d511d223d45a48b5b8b6a2c2a46ac08f11e2000c5d288fd0cc6199c48088d11ada2d6c18e83270622235446688d916c606143104b6385461d9c05e832b05f52d6e5d288fd1ada2d8c46c808f11e2000c029805100aa18840c48b5b09d223b461c8c3496b71d9c5ad4d6d811e1b1c4784b63811e23c447e864f11ea199c46881c31ec22d8a5d2c08f11e2000c26b8ba5120219ac32888d111ea0a4461087350d421b5c36c862101a223e260dc1b10c41303604e80f6974b1dac39187b5181a1a8428982bd011e) (ReplayFast.packedGroup 6 0x191a38cc71900b61c6a455c0091ffd222e0048a069063004c79a478f8022370a364c74f1a61183e4508dce8a630c5459844018d923c0215ec3d31b0107de0098f1681af1d8c70940cf8eae2942063c5f91abd023e2fd8bfa80df1c2c809406b87a23c8a034c2a91e49017e25e842280ab183c814405388ba12dc2304051953a00e6001805c806f24e40eb89c8806b2ab4001c0cf0072238404788f1000600dc334866d0cca194c48088d11aea23f447a829116c200d446c81c303da066431083d707e2113406b403580be241404788f10072238401b866511fa194c47a866d11a20a4402a805300a2033c7288b61006a233443f8bcd06ce0da446e8a530f2100d604788f10072238401b8653006a10044724035811e23c401c88e1006e19a4480803511d2017c48287610cca23f432988f50cda2344148805500a601440678e5116c2000c034844d0c4206640c48b37030a23741d4853105fd01a601a88e909da023c478803911c200dc02f89050ec2033c33288fd0cda194c47a88d100d601a46c4806f00f203dc04f82e70a32146c7c18c110dae0f5c79585df09e101be04788f100722384329806f00d213d41eb883108b100d601c88e1019e01ac0348035057a02f42a68c0c80bf023c478803911c200dc33486650f261ed201bc05500a601440678e51018e00dc18c8317120231c44664037818e017c48290a100be241401c88e100de01a42da80371c9d017e02f8b86806f144c04788f100be240402a805300a2033c728803911c22f3c47280c718e223343ad878f000600dc01a87ad0eee24146a9877b19422c4c47c809f0b1207dc67788ed0c3a0e1c521806d830a0bea02fc05f018e01540298051019e394401c88e1011e23c4001806d11ca35445a483ff03ee23e459b877b1d32237448282a90a6f1d843a94531813e03ac6508905030a2f7a036c06d011e23c4001853111fa35b430d83d718ee2e22298c05500a601440678e5100be0acc391806d0ed6031c02a805300a2033c728808f11e2000c01a836706d2237415485370ea614c40d58187030a032c6488345213e416a29bc76b018e1d843da453180aa014c02880cf1ca2031c1b488dd05520dcc1ba83670e4601b402f808f11e206ac0c388d11e4a33ac3508d0680db01540298051019e39443b5805f018e023c478800300da01a430e86a11ada2cdc47e82ab11ba37b41598bbb06ce0dcc3da8f25031a083467588d080bf031c04788f10072238400181990c3e0fc447283d700aa014c02880cf1ca237b4298805f120114c602a805300a2033c7288c711689017e04788f10072238400181990c3e0fc447283d709e201540298051019e394404788f10072238400181990c3e0fc447280c705560f5c2c488ed213e23a427a82b10006023c47881990c3e01540298051019e394401c88e107e2239430e8d6d11fa2c242c980c700be222c2988b3d079a1f6c1488fa48a6301540298051019e394404082d71156222c0b985e10a2e3b5c1ff87fb17061eec20788f4818f01540298051019e394401c88e1011e23c4001806d00d601a446c83031702031c29b88e51bda14c4065854d11d23e7c53983d709ea13c403c85870b262e2430e86a11ada23f45cb82b1177217842f28519013e03d419f820d037a41845e9c3c10e6d2ee66448bd307992e5e02a805300a2033c72883031f3e37b4455806d00d2017c44582b306e633ac6ec88d1041a06f48308393077e32244f74b8980aa014c02880cf1ca2023c47881990c3230f2539c05500a601440678e5111b20c0c5c08901018e00e4470853711ca14c42a688e91f3e37b404788f1000622ac037806900be222c30f861b08b606643508d6d07fe0acc5dc88fd0a2e0dcc2c98dd90b6617845e989ef07260f2a29bc05500a601440678e5111b20c0c01c88e1011e23c400183f11aa23b8c30f83ff03323a6475a82b68a63033c466805500a6014472888d90606023c4788003010e2eec0cc861f03eb0f5c27a40c79702240402a805300a2033c72888d90072238404788f100de01a4230845f14e60f5c4728531083a23a40fa80c718a914c65c0808f11e200e44708a7300de01a423083d701ae0154067845f00d600d42138bed0682303400185310a6e2e243a940d780aa014c02880cf1ca2239419f84f51b12035a5c0c8d9019e00e4470808f11e2000c5e787b311fa2e040cc861d172e23342ab8d89067623441488c2316c223d2611cb97119a033c04788f1007223845e785571b120cec00188d91702066430e81f70f66015402980510eae1eb43c583bb004a1c7c67688dc972f23645cb8c2311d12e5e0658003011e23c446c8b810332187402a805300a2033c728803911c201b40348d1f067a1eb43c5820d1712063448283bb06ba0e5c5cb4b81811e23c402a805300a2033c728803911c22f3c472830317022eec4664bbf8eb232c25c0c08f11e21ecc47e803911c22f3c06785571b120cec4688c7511ea2efc47487ad120a0e5c2da877b0f3a23e40fb8b8098eb1ecc47e829100aa014c02880cf1ca20c0c7a84c718072238404788f1189b1d6c1998ea8984f0f5c3114bed811e23c401c88e10cda32d25a4c03911c2023c47880031579100601c88e1011e23c4037806900aa0fc415e855318f5033e067840112022d2419188d09693033c180803911c2)) (q (ReplayFast.packedGroup 6 0x1c3401c47058e0a1c1c01c50dd90221f6a86dc0bf076221aa86cc7af1351435e1518329192543560ee85f900721c5468850d385460ca42a040b780e202da868c36d1d3d1f363e6801ca19f0844107824f0539433638887aaa1970a8c19488f4a1930c9c00b81eea18f198432350c5896e1082647c29b191d430e38a87170071430669d855901f542fe38082970e8942f60c7818904193b9e7bc8ee6a1670df45c882cf01222aaa2a0c1d70eca0bea29dc53b0a8142b6856857ea163139c58290ad8afa043c2378040a1531d3483a50a586660cc401050a38eb2151c6194cf786fe33da850c6750aa20cc43bc509d864a0c3c4855097864a246a843c7830f0225c2842c1cf20b5420e1b38369156225d254ec589153942060cb82cd20fb092c118507b96963a7a83ac18d0d3d41961488ed2a0a706a41664da38c8a368c324504980421162823c22b0071410e1c4838b12b60bdc194832b125a36c4489503d8ea206b481dc38305a5284e27284e71342284c80cc78512dd404e0c6823100b63584800c64d0c8a194c2104d7983ba073c33f4d679ace0e0c1c28d789acf1d441698aa709fa2a543c84a1389ca139c4d08a131acd3e961b181610229284e3d78a12954f1d4404b82d29427400427289a91426268c7d284e70ea21d243a69013154e06640c281ab035e06c44968c8b128a0a4480c879106ce0e041e2887f01aa0e24489895b06ca0bfc05c8114a0331a8435e86150e5e269c36b86d90c8a2692553c4e50ea2404c3a4874d032e40cc35086bd152a406455389a70702135c36b86d906c60d744c089a502c20eac81cc65300a140ce3a6862107e613ec818c791205f0e041bf8040a033139435086bd18422a9c4d3892d0db207444d24c978e9a325a809c4e50e921d341178187044606344d38c8b1af20e043c886a1154e1b5c36c89a50c8a1954329892d1b322602553c4e50e9a1cb439784d705222604496866d154d400627284e71ace26826bcc74d0082358e54a8d629427139427389a11426359e3be89ac94271ebc27290010ea21d243a689a914261a8435189a70d321b5c38987111af200e431587a7037a0d741b28cc3032e0d9c0af894503320bfc80b895a942713944d490010ea2139c4d088bb11361d24509835d06ca330c1b3838106fe04044a280411ace045464587ab028a1b5c396872f09ae0a3c14489811d3e0fb40bb858d025a01e404185110aa6244a509d00109ca0ea44ad83890ea23e943a68a12a003139427389a1045e3ffe3c089a69fe702ac7934fc5859a2f741694faf8e921d3438a87ab098619327d2c4e51f4a0c3c4ad4fa589ca3e9418c89449f4b0c042728faf20b6025476b8fa49f5f073c7d2c3231259079e4a58997126624640f389869f37090c84e4f97847e3eba7c9c5530a120fb4285864b046638e44a4809307ae24fc08b81131aaa01642be8d1d0bf627e411287910d320d9c7c989510f5a3b627c9c6d70bf6234c448877f12a61bf43cf870b129e1d4c4a582ab127a1814187887d0716068c1e3881302ee378c3ef4f8d822a01040b08a3b86fe28ea7bdcc7b1299000e00190749eb7000c83d4f35800641f2799c00321053ca600190869e4b000c8424f2380063cca54ac00315291afe00186be9e43000c7904d65800635926aec0031ab932760018c9c9ab7000c6ad46cb80061b2a646c003191933ee0018cfa9557000c5554a1d8006287252ac00314a929260018a4894b3000c52c402180060082011c0030045292e0018a4a8083000c0204a178006285a4fcc00313f1286e0018a1a9e2f0d8c1ae816120313c4615982b70c0a049c24387da9e0319643828eef8836191a771c6b70d353b86001859d0b32010276bc75113c93b4604a813902763ce43a8850a820b1f6c08287e69d6b0d9474cc13302290dbe197836e9cbb095c1694a238006288a727c8cd05fd322e0018c8a9c6f0e5c4ea4e278e8e1d24676437b80060dea709c25904ae0b52700c0030cba116c22b8557004128560018a149beb14e42a1854d01813746001838106fe0d440208a1d08de160246ec0030eca0bec32488dd0c89373e2608dc389d2161453e857d1b1304d47644d81818214f4272809a9adb0eac1ae82790f5533f60b48cfc9abf16642c14d53872e1e7260ccc19134535461478ed09a630e2c683c30f185d33b600183f11c72186c30f8d2f093a095c0204ceb8eae3e6a668c5f50c3532d625e847294d719845354cb18e2e1eaa63dc77b12a531560b48c5498ef193c3224c758efa254a638c6530c8931560b0857e9887043c1b14c3d883214e2611c77b1299304600f8208981b068c0e3881710192fee3c1893e97db1e144a34bcf8386068a269c4d307c610ca5e6cb1f1ed60e825dcc45708b62e5e00f855c840b000c102802089bf12d426f4b898efe24fa5c3c025127d2e060b98e9e96c3152c02f4b4983a2083a5a2c1df0c892cc64a987b1129d2ab62488474953b16ac2f34a7386062daa529c973033e249a528c303062a2492503c165076524164c3890187ca310a47ec94f20a6252a47cc4b5091a138247ac1d305ed23c6043831716cd23a610a869e91cb109c66348e184e2084246ec1651495236600f821291a3007c10848cd84fa00e202ec0030ba6017218dc31b1f2d0c1e1838a2a8e371aac79e464b800604c402046478c96) (ReplayFast.packedGroup 6 0x9dc13f91b90bea185c34c8d1d227645bc8da45238a4610828dec16902c22c128dcd1750e12015c8dc844d227646bc75551b980ae1c241fb803d022644ea8bac5fb237d1c2631e91b90e1217d430b915d22ea00e408881690b023474237822f07ea1a6432986650e4145d6156827b22cb08a40cb515d87560eb401c4709a37218f41eb83fb160e0fe401f915d02d200e401a917502d200e41d58229006a16a404782ad07122e448b28197033206ec3398709237947264d589671746247a384c6050e121e728b2c74d22c946f64e189d1103627528bac229055a17e43309175032d46e68dc874d0c160fec583803d23773a2c2be51b98c7a46e4228844d07ae46ec30b86530cda0fbc3348665237a34748df803902d246fc01c81610afe1ed43a891bf0072056c0b28389236607840cb822500821e447918367027a413c07b91c3a386471e4ce8b43123d470e6ba82b5233a470c04391c592b2289c49551c3920e289c48551c192f625b4584890ca37f09fc13b8698a37b46d48de8169007200d413b81970ea245bc2c151bd8b02043401c803504ee065c3a8857ca37718f41fd8b07236e00f408985812376160c27485dca377044c3d48580a3730fe41fa85f50c2e00f424791b5a36a46de0b481610b0146d601c8035022609dc2c18751032d46ce1d891b1875e00e28d7c131022546b61558f02a2d306a40cb463da2d218f402c91891e8546ae226850aa353252c4a2894d1a4625028cfc75d077a19328c7c753032e1d840f051698c7a016c02c91690bea185c8c7846b08e20fd422684510ca619b4332919ea34f13a43b38538a34b25ec8d1c783139d467e1c487911e460ecc155907d032e06f417882e5233e468607d80fd026e02728cfd19b233a28344a689351d2225da8cec9751296386448c519b92f2253c70c891ca3331b6452251979336253c5a1891ca32b13a461f518f8c7a016c02c918f0771464e226843d0a71464658589a6a31f18f402c915b2313044c8b7c1330f2145a631e805b00b22c1c1fd803d02260ee48adc5cd0b0118f68b4863c96ef18144de89a3137626142048b76956b067c49a4709937a1bac4dd463d956a18f4337866307f118f655a82ad00b601641c4915b0bea199430b866707ea00f4247808f0e1218f42e38b910f2202741dd8367069e065c17882e52182462c4eb89211aea394a31ecab522b619948b7873b0c791c2633285cd0e1245bc31e515b956a0f5c1fd8b0707f200f401f808f089a114432c867322ca1d348c4915b22ea016c3c882ad07120d9c1a7819703c20bc41728f3f01fa2e448c59182a31b1dec4e7518b8ef6253468a891aa307460c4a9515b956a2c1c39d915aa3131734384915aa30f18144e1518592662ecc4dd518392762ecc4e14ab5a2d22ad28bcc33720a545c62da89a2a2cf16d44d2515793aa16d44d44ae78bf2293255ad16722ae0e2455a86690ca20fd48b8848f0b52171c047917923022b9c72bce57135946064e5917f8ef627128bcc9a922ef145c8b9c9c70812262a55ad16722ae0ab41c483d707f62c1c1fc803f092a023c21e865d0cea45cc2d491650e9a2e443c881bb06ce0d3c0cb81bd22ee45e455a917d8ef626f255acab522f7206c4e25179938e2734375879ca2ef275449d8da512a545d65c881baa2e7023c38c84c8a2e345bc30b85f522ae0ab41fa863d091e023c2c0871906b618dc0cb516f8c2e17d4156805b09d231743a9857d0afe1d8c235835b07ea065c33681e0a2db16d44d5516b926e26fc5eb894ea2d345547a15167a2ae1ed28b2d1550b05458e16682d3066a026a8b0ccc5133d457e4d189a91036269a8abc5cd22ae45768aa8580973f1d742fc8b9e8c7b185c2fa82ad07ea123c24a858109920d6c212863d032d456e2be84e707f60fe424a843d099145664a7894d103625228abc46b206145561a88790a2a70e040205151942638e28a7c2a51cc145363b1853ea29727cc16d4d5b808211bc6ad5149854a1a6435c8cfb18870dec621514782ca057c1b2514584f60eea8a1c15f0191450607f8d1b1a7544fe3328abca27b0704844c6ef0c553ef61528fbc94d3070c31584af21120b7c16d8cf10826053c534513b89ce3d0c68e8582a273337428751378dfe1c0401c4b4983522d2289ac70b0f5544ce3a782d0a26317dc3858aaea25f17c432a81ab14ad1fb639687ed086544b6274912b8bf23092894ca13224f152484651258a92447404a850b0932322c791912383660b52890cc3f0a7a107c05d80389f4f05dc0bc8fa6a23f20d41d1511d812a392a5c0cb810795446e2c39090a233193432385f10d01445e2f886550c8944561918db4a18f10748635113960e116a888cc17221f174c2e88038a07317c481c510d81720d12885cfb91301435686a805d8ba21ea43d2805d22130aac0ef82ff0a66031a86ad0d50f5643ae875886aa1ab0ebc1d890d4a20f044401c510586ea0f3261ec5451879440e3d789c6a20320a40e550ff83a60bfa87ec50d1a5e026287dc1d305e943e628780e50a1143de19790ee9ddf198477750f58b122c4a777c7151ddd43ce33090f1883a2e0a877c3b121db02e417a50eb817e430a7f2c3b11fc943a61978d3b01ed439e1d283a700710f262f883c8a1cb21243ed50e3898e05a413f8038a1c33e5c14581f2a1bf17e432647078e1e))))) (q (q (q (q (ReplayFast.packedGroup 6 0x61c0c682150d2e480c1fd83f908a211e43c883670e121d443a48e8b05fa0f5c2e792870b0219e4642901f020249bc0f182af04120c0419a8ac90dae4ae446d897312da25e49068595256d4ae61a692b325624ad477592b70716257a95bc6050c021abc86ed0dd03454ad61c58964a5670e2c4ac52b189ea04a427852ad9a6a139c1fd92830ea21d243a68e8b1d76015c01f823100b20bf41eb85cf0f561c7431b819703324ab48e752af852224c2956c6050f0626f2941cd3509ce0fec01e8b070e9a480c9418697253e1a72952c32924b94a0e75d8d3509ce2c1c90183fb007a044c2c085a907f21144226879106ce1c2427487510e923a2c17e83d70b9a1e940bf8c8525564694941809b058e497484752838cf2457c28c809f01ee31646af928317464a92955c0c7007134d674587b5240634d47348b071d961134755807900b23474237879106ce114479185cf0afe055c0af8e611f2603f418082b4a55302bc41851e3935a46264b48ba31241357e8f189549a6b46249018e8b1abe19dc2268d351d5646ac8d787b51e864a163d292749a6b480c69a5283a13a25944af890b0c0205e403e4d5fa312480c74582fd1a1a4a0c6af86812356113421e9285250e177269ac3fb160e00f469a5239a4722652953cb43254b1e0c48d52a38ef6258a8c4d1891d161ed28c4d20324ae173468e91890b054a8638b80c6a53f044c82384c70b014a7634b82790d394a6e184831f12154a663bf8972a52f4a4c37092958efe25e2949c77f12e908863898220a523173c01c928f8e2649d2946c1a7032d4a2e02b872124e5499e2be84710a1646ac933928980ae1c826afc66125063b2c1fb924b1abe00f46aa5287a50e44d63ae9134a50f17dc68685cf0f4a01bc34c827500714a162fb8763246e172c3838699031a1932941c5f71a1a2bf4583869d1cd2411a940c03903a60bdc17f832f018549fe38b81d50c9949f63d592330af949e60d982cca4d346e48ac5247a48e44ec92d850aa467130468e4e8ba4c2480c93b9269246619cc01e848f1d16492a934d26124d2113490187910e7649e41f68eab1e4604f46fb8386a4f70e5c4aa5279960e2f6293bc74d09ce2c1c6a252758bf6411c34c52218bf64882939c10d24e337dc020526f82be063417f526d8ece2b62935c57d24b6160a934cecb0cfa1bec3e052678afe37dc3255265a35e0b4a931c96b12de2c2c4ba52618f5e3aea92fc7510e920bfc17b832b1a85497617b81d90071496e0b191aea4b3103c28b52578afa491c58352558efe25ea929c5c70b961d9c7318038a4a31d9c29f524f861e46e449e524d872225ca925cecb07ee12642be52498b9e00e2923c57d2356491602c8d1ca483490437086db1389490e4e3898b15c226a2920c9c70dd6273291fc2a90eb61d4a91ec27704e2096a91dc4f1132a266c91cc81b133148de3b18538a46b0aa4781463d844e1a7217ec63d0b360bf2919c6670ce60fda918c5b5134d47f60b491fca45f1d8c5e0522d8ef647ba8fac039226e11c434d5195855a14b2825c5c92329344e15291f485fb18f417e8afd15fe182c30b86530cda1994689904aa45746fc11392298d321a742388720a0970f5c82551fb943a0dfc51a504ba3f646fc914904aa44b0d6c2c2504b853e412a90dc22f06c547ee2c391f789e24582689c63d15fa2bfc332866d0c2e344c17e504b943a3744113825a9a270eac14f8a1d06fe088c12d42fd8c7a12648fd860b0c2e412c90d92251d463b8417e84e70cc646fc8fb8d12a45315ac34b84c70e41489690d91fb0c7a166c9125227931a27244e98c451355489657f92238cca1ed2910c2250d39487e3d185d8a43718f42cd904b23f6182c31e8aff0cda199490d858707120f5c278896d1256266c7488942a43b1d845e4521b8f4617642b787a70d2d48661888a26a42f1d8462f5215933e484e4a9921196262482907c77b133d47fe16982cd0656026a0a0c13f02820b4a8f0c32923ad412e8ff904aa35346a44a7504ba3f6185c305863d15fe412c22886530cda19948f08ebaa41b13c44b6520b92da48263bf899ea3c3161c8f083d709e226644cd8997125646644ac51e18b4212642c383d707621d840bf8bc90ea2478404e809b1e46481e19582cca3c30e248f084f1133624ac8328910a40b0cac8eb52038b362bf28fbc05900ae0aac2fd8df723ee1d4a689c225007217ec68952019d9216128fdd1fb23ff166c31e51fd80b2058468e8584a3f72bf431e51f9826a058408951f78c661c828fac37b05a547ce337865d0e4147c634b869b0e9a0d6c2c151ab89ce15f42bf8ecb235e46aa628c98f1276272c4d68c51124147be4c48935138a269c628891aa3db150c29c854f1e3138c67188952a3d7123c1fa51e992f6479e3bf89d6a09b256c826892ca3cb1dfc4b74c5188123142564cac91119478e4b78ba31219478607b82e701fd477e012897ca3bb0da458451db80b60eca8ecc60112bd475e15182d0a3ab294c49f51d3887a10828e8c9730efe270a8e7c97712e6206c4bc51cd866a0b3a8e5c77b232326248c889c4a3730c641818966a36b04cc7644ebb9d7645d63bf916f8ef625da75dcebb12f945560cc8208a1bf1d8c86f43fd889612541fe4709887a0fe231ec63d0e1246f401c917522de1c248aa913aa2df18f438491bd0072) (ReplayFast.packedGroup 6 0xd940cb8577037a07ec0fe87ab01fe1b5c96691a90c56265c5848918a62b05ec69ac3ef206105364e6814d126933260bd82fd054a34d498a84990a0e3b841bd8cc91a254c5e15285f9035207448b24d3582f60a9417e9315093234d457e5315972205ea97bc4e925ee15f297dc2d301e20b3296ac6d917354a2e0c38bf0a4cf04442e792d4a49300e40ec916497cb269449689a717ca256a923c997125626645f28958a4070d5c11492d522b649228b2d165007144ce3bd8963072e0f1a69ac37b0c2e0d745f98d130446192a0bdc2fd07ae05ec97d901324061e443b987750f6634d464283fb07ee139c75592470cea197409e9267008244cc827802524a725cc5d98926a267494c6a48df69a6b05ec80992030ee61e44791848f253e404c901817b0f220e14791848f1a6a1dd497d83f9251630dc935818b22654a2e3a6928b1d754bae01292eb252a25cc4938ef1127d4c4e97180c29a8f016c6a3529f89ce49ac285529d8dc22912945d29d0d2e1a748f98059253d404e97d817b0c16198c328866b2026139c2cd879107e630dc3b9850b260a04f47e9804125160aac6fb857f26161b5c2d493118efe4c3e6a98954a61b25947488924a02705ec33486510cc6182c97d8aff20263aea985c97d139624ec43e8968a613248c983ca4512794c16273926b22763474981c059235d4bfe43e893c97eb4a747e98bf4a5f71eb40bd520d937624cc444894aa3770e2c4b04d358ea246ea0bdcd3502f6166c57f86650f6a34d40bd859b15fe19b432985870c2e182c1eb920d09e2267290ec38325f548362d08a1d0b36161c90692ff1aea4c0c90e84f1132e24ac4ac92b3144d4c0e2c3856f09e24884980c78313314bfe1c192fb0a5601e427b8997125621f44ac52fd844a096a97dc2a323fd4be64938975244729144aa417b82f6488c75d4b79933e26b4278840916f14bde2928752a447488c69a864f02f61ed2911cd3502f6488c33387b4a4471e4491183670c2e182c17e867f0e76351434c848f23d6092c79184e71aca0634099813d0afe3aac012896b12ea25f449f92f70a92149c1a2890d05ea49ec68a52f78b522c2c4b752f5872225aa979cec90afd4bc64ea92ef93a2272c49d919912d14bb615582fea5d71dfc4bb4e179c2e25f2546c4e915194ba61c88974a5c7059c971516da2da275a973c15f0a854b963bf896ca5c7057c2c052df9cd21d2493792df05fd4b86049850a9fa711c47e94a87a08e2a1a96fc1670b014b062da896ea5230c644a9528ba51646ba921c2a306520b32809d1eb07ea1a5c34e929d007a4a7c02c8720950f1a64466819682f734d417e87910f5e05ec543901320364702913c97923871e0c4e651c18afe160c2e68d1c969f406c2c14a8782f627dc948817b13ee34d43c883670f5e185c30585fd05fa0f5c2bf91350afa04cc2478ec900823c8c119824b04a2044c50a814502ae1b5c3cf87530556063c5a7867f0846078c53e91c10196489c92792431dd64b04543896f1302226c4d2894509ae0e2c53982b508660b6c0388407080627ca543ceeb25820c3c8e182b3034a204c3e98019254e2a1c4c352a79dca18ac53681c5009d470e4a08c4512954706011834104112d3e1eb844d08a20fc43368cd9209e03dc8e091c325664ad45a792a59272357e4e4887d12cd2d3e584890b1e9e241a0bdcd350f5e1e4430b82fd07ae1d243a884e709d205ec5a7901b25aa16a42e687a523a64aac95383f50cfe321495292ad09ea4b2c03c8a751abe1e0c95e52dd934a2e8c48c52bd934e2e8c48d52a786ce0f5c22684510cda0fbc79192bd0192413c19f91a1232e357c95392d6a57b4af495d809f0a324b6e3c1896ea5774aec01c52bd934e146495e8038a5ab1eac9198580969f1d2469a86170c160bf47e88b4f0d2e15d43d54b4fa50600e20bdcd3509d2139c3a887490f220d9c3d786170c1617f417e83d700ae173c809901f0f561a0c89a86d702f60fd433f91eb08f2321434e8581031a49bc9138b4f14ea0cd403c820909ea00544bf8a8713352d3e157909d15922d3c4b789a91226410c7294b4fa5aa24744b29173169d4b5677f92c125aa25fc4cb8c2d12214b5627892d525b2135c2ef8ba3121d4b5627a92b10f924b543fa8ba31c7e022a0bdc4e90dae1a0c02b84e70ea21d243c883670c2e182c2fe82fd07ae19b41f78f23259e1a740cb857b037a07840bd8939133a274c4a88291062a2d0c48f80b902d605b41e6417b828a35d496d80b902d605b40bd92d100823b941198c8925ba23ec45289791336253c9588e0b071a0f1a96ecd750c564b4a96dc3451572027c96d8991128a23c448952db9aea2b248cb851925ae13c496a85df25b31cd411e872ca5af24446d8892aa5ab3bac95884f10b26177c019872d10e61aca969c14d12654b46496814d13514b3e34a82250b02043402052cd931a27244d584090c5d404e2e7805700b2185c3058d1d0afa1d243a884e709d21eac38e86530c6e0fd40cb803f20254b2e4ab896512c2258c691895aa583255c4ad84d725814b2619f80f4a58f10245b852c592de256c1c5904ca587255c5858960a583255c7638960a57f04bc08952bd813e4aee3a887492573076417f52ad932e2644585897ea5071d446b04e8b8e2600e269ace8b0f6a4a0c02b8d350e9a139c58392ad0d3a)) (q (ReplayFast.packedGroup 6 0x28741bf860b02f60bf4512835d0992087c98a531b89ae25fa932d28724c9367630b860b250e040c24c8ea31b394c661bd82a517e136766ce87b4a62b00e497bc11123e5367694381030932367296fc92b03862562966c4f113311db668982a504921db293fd27f0c794a1e2cd8102a4ff15cc8f9526595fe040a924c92b133226547788942a47325ac494898710fa255a64ac17313dd28fe1bf8a3e8ad31d9c62f417b82060bf40bd84990ada3cd42b4923907f60ab464a52398ada3b848f9c2ad1e5d47be1999312a14f1d6c85351c9854a1d4a8e0c989126a253458e89989e7f406c9324e65871625ca664c7651cc930de4a1819f12552a1e4788918947725344cc88f11235277e3ae927e8edb0dec1ae4451872e259a0fec30f13bd040e0fe817b0f22040c1bf927c82071e4451d810303fa05ec66482fd0b5237742c18e69021e0d541ab837f0f5a1db43b987750f6630dc64a8ae703221c6417b84510b8e00e41408283054219d479f877b13962a1c4c74f3f93a236bc4e692410e692a1e4ea84d70db21cd2228c37f00820f5c0648f3f07f20274228867501f6460c3bd8a869e7f0fb48b291c10ef63cfc4c751c1a396272a8b2c9c513a226244d3924115c132563058752950f4af44b14a3b83fa05ec51d8c950afa15fc8568a430222095423885fb150d32560bd82fd084928ee0bd82fd18050bae39091f30ca23b2a081c10302f60bf41758425884a023a4fec3570d3910962bc82f3855a3252175c10302f607f485682270afe04442be847105fa27f452182550bf632746b08038820728ec21282f303fa05ec17e82eb0b5237742c18e69020619cc3c883570e761d0c8cb80390b8e472c8b25197839a0a028b2c98f139616a479fcb0b1359040e179810319920f5c8f74c5192661bac49a42eb82f60ab40fe82fd05d528ee17987b4889b073c17b8201032d0bce3d7817b03fa47040878111055a040c2128cc905fa0f5c33c8677089a114421e904b05e616a42e6803904520d741b3837f008205fc1f6809d14762e763b092809477450c8ac80f72392465c91c8b091236206c48b42f3855a0bae51d927c820710940fe817b19920f5c3058617055a1d4c5ce86670cca34ec943879106ce0dfc1c08d6524fa3cfc8f5809d0b0639a41ab8197037a040c02d85c703c2156417582f323423142081c2ad2492177419f92f701fe4b348c6918b245a040c4a6916513314b364eb8953133e2c24490528782f607f415687530f420ab42be927d1a3a088c02d918e973b2e743da527d8afa15fc247810f008146561cb8962973b05ec0fe860b055a1d4c17e8b9d2382043c156848f232910960bd82fd084a34347fd9277855a08bc31dc0390c6f04441b2442583fa05ec664863b0c6e196432d83f907ee44ec01f81bb055a17e42125267939e26f44a6893512c61c260cf90168c6f07f40bd82fd0c6e44ec08887090f69491e26184c70c99465651d80408e131d7493e85c90b9a474c01c8717255518de31d81fd02f633241fd83f9160e1c2401f86611cd215f40dd86370f694596584891a8c6f1d742e686370e9e465231bc5f922ca18dc955463b82f618ec89d83f3021e0104901c37f0f21308e11181968c77194c0bd81fd0c16185c8f58583055a10963a9863b0f220d5c0cb41fd82f6139c2128b07011e10942738cc903fa0fe433a83d7184647be8c1917d0ef625348e3cbb312694616778892498471eb40fe442589ce07f40bd866923d6023c3a681fd09ce185c751803d09d20ff433491eb0cd6198c3a8874919920bf41eb87ad0ee61dd42128989138a269c6d78ec6884b027469d8c2325c646842124c2382fe4504061842585f21dec4e5898f135a25a4616892087fb194432e83f883fb13a4273875102f6332417e83d703fa0fec1fc83fd160e1c2401e803f08f21134228809d084a1e441b391c70f5e49dc339873b0376460c8c28d7518460444971858106ca16a479f818d1b1a03dc96f8ac9231645f4923922d17ca181430092b109ea3b9428b8519048201c42078a089847139c8c2809d02fe308a8c2d18d2305308e8c18c2309ce13a43a88749230a480c264857706ca06348f7809f05fe03dc8be9247259a2d0c0cf8906a4071d443a69165249206f48be92cd02062ad28e3c17b09ce07f4583808f0f6a0f5c66487490ea207f4212817b0cf21e441b384e707f600f404e83f9089a2c1c3a682fd2406499c0bf83650aee1eac36b9287032e06641008bdf1a1645648e392cd8c0a405c4af52878cf206f40fd8d0b232e18ac8bdd17b1375109627381fd07f219643da8cc909ce0fec01f83f90cc206ec3848b0702f60bf494384249c6f38dc4b241fd83fa113427384e90ab148b61cb896083fb48b40fe44258ea21d243a69267084a33547d79164a45b05ec3c884e70ca647ac327861705fa023c3da84258ea21d243a6920306ca065c2bb86370f5507f627484e702f61e44664931507ea00f404e849523d6185c1eb808f03fa1ebc333873b1a76109479f8c5101ee027c8f7c5a90a32269c3bd89ac98a348b46285133a586256a212cd3b09d2139c1b3809d084a1d443a68581099204448b2924902fe06f406480f71a7213a4628913323de040c0bc891883fb139c8f5817b011e13a43c8836719920fd401e809d0ea21d243a682fd0cfe1ed4933920302fe) (ReplayFast.packedGroup 6 0x13a49ca859b160a15f42848f8f08de15249ba8e60a72b16a427486830e4629fc9c5877f272725ac4b688db27230f9452f8a29161e4ac4244938f8482374a9c6c06700c617ba9c5c6b7215a0dfc14c92fc99470aac651538388de4e0a9c4c06700c2239c2048436a70f100c1ea538586f206cc15282cca7071d0424f53818366458a9bec5fb1faa4dde01c870124e94bf60d392fca6e7006421c532998864896237869c98870a94621804088a31d342b7863c847b1cf411e8451231947c682e8c498bce283c25188591829114611e92550a4a19f411e810326f64dcc4a88c4908a20aa48a98169074a00e423886ff1dc647c41138a1c989308f4292867d02064dec9b9895108a20aa48a99225074a0e9c3a6932888a324e44e4896708a231229b9d375143a1cec6fb5225874e0e9401c84710dfe489434d4c9d8bf60ab464e4b8b8066283c42e8b8aa1631bc47c34b8b93de13645c54c1593de13640b985ea8d733b84858423d8a4a19f411e8c150d72139c2cd86b702061e449ba85091f1e154c82a536d803607ca35cc6b908de13741f68599093d47d611980409df7018c03283ca982b08f434185250cfa1c8c60a88f3114224cc4dd89970d6e040c9bd877f1afe25d49b9894b033e0c745eb82b304863c4260ad1f50a4a08f433e84290e461adc081937b1df6227c47789950efe25cc60a8ad1a05e2b4260ac58709e2179c23f936d182942ae01289729df71adc081937b1df624ac3bf8d7f124e4dcc49188cf115e223c35b86830e46417418c8f650fbe21c435886010c06222c0408e091daa0ad277dc6b702064dec34187230efe3bec471889912da4dcc4a18c3717ae0c8c1598531215618129b9c6b71e464dd41528a1d0e76089c9be8ee29df71adc6c68efaa6db1bc49b4c4a30c5130562c38a1d09e617a42f3823318293bee9b493611afe29fc3bf83231df641749b683890f2e0e6c1cb93770c52161c9b9937f8946179a9bec57306c54dee35b846f09ba167c24f537989ba127a9bbd375127e24f41549153a6be33dc8a953759e461e429b9ca1d046638b29b8c6b926694dbe42b84d8a6db1dfc3ce935b0de24d2a9afc35f06ba043c9b151f58a4a08f433e85a926be47d48b384e91ec64a4a8fac5a923ea16d449684e91ec64d663bf8926a3eb0c8c9ac85b5132213a42d4936d09d21adc2d4877f144e25b44ac82a9215a089c1bf8cf706c60e940b091f4a6db0e241c8839712da25641548cf721594d9e0bc90b50bde11fc30053598d6e4d640338063206f01942f78587206d4d669b4936108524d640ce860507be16d42dc85bb0fce21242099366a6d713642f75359a6d24d8453f85b926b14da60e086f30c554d9e3ca8628a6cb12243005363844e01029b0c013002218b29afc5a90a4a08f44dd893122e213a47b18973004a21f44af935d8ece17627b1c6b7215a089c1bf85fb055a300c7ea8f6306c6058401c50ad943a42b29a9c46f093d47de0858fac847b14949a9877b047a47dc2cd873d0efe2e444bb51ff87ae2f1c08151f7926a27144de88a3118623dc157899906461dfc82e897723fe1e7437886f323ee4d6c9a551f787ce164c8fb534b941e29946f989eea3ff0a941be8389232a330c550810f030e47fa11ec77b126a271429289bd1146230c47b867d085216d42dc85bb0646269c9a58999047a1e5431581c126b94d2e2cd934b1d654d76716935b9f3621da11ec3230b7616e41cc93590fce21dc0ce823d04861f440f9887f00354d662dd8e2ca6af37649aac1770bdd12ae2558f8a87a70f4c23253538a4a1dec47b88c3114626f44a6893517ae067c18e86a102064d4c77d89989e230c74358887126a21f7a77dc19f063a18141ef8bd70a623c4477d82b6a6a7166c7c7879100f22dba9a8c08906ea0aea9a7cf8f0aa639829a6c931148a257a9a5c73d02054d261918325120d4d1e39684d7131d149629287b4a68b20c43145343943a1e429a0c965222a249299fc9cd16a22622999c5f31835149636385250c263aec36385f32666188299ec1ab0c414cee2a989e29e4306dc2f98f210c41278e27389e2a45306340ec9228a673150c222853c8ad313a42b4532d89ce025c9964c478ece13a42f98c46a66f0c7419389088c27184c081445188a2275a93fcee11609149608185250be61884999927f143a33bc1c08041266b11bc047527f8be60954915927f19dd4cce2f9873b01a114d63bd89a68a4b1ed42fa81030c42066499781870a4a254c4eb81af030a28743c887410e761d0c1b38381202e01044b4849f08d6439c99845258cce040c310932f030e199469d82ad035e061450e87910e821cec3a183670702010424f846b26620e241a8933302d215d42ee8a39213e149429a833f0a1246848c553338afe13a48e5d1cb24631dec9185331855a0d941409106a65f2e440dc8a1ca65b3b84287532b89ce3b8428790270a114ca67ea8038a64f1d441b24f638e023d8a992c05f0a854c8e284850f012a157a990cf2f1dc14c7e12a8ee0a63b05048ff5315931e3edc4ea5287a2fa270a0bdc4f1132d040e0818499250e05ec1fd50138eb2150a0bdc17b20254b2679191fea4cb0e4470b4d9d9a764b22305cf2325f50bf649689a5148a256a0bdc2fd0206287422591f30ae605ea225c7510ae23cba0bdcd9d24ca0ab4225843d0206))) (q (q (ReplayFast.packedGroup 6 0x282a9c5c5ff09e93b0e37287251d8627ba9c3c81707423e7c0e353818102222a9bdc603111618023eac7d510854dae730850aa6b713a480d857ea3ff23e427084bb0d2d47c650e86c51bed46362a98508a30726644d385b52016403482e879d07323a7a5b9c4e716e5459e12a82510411427e2da8d529fbb40bc94a4f7393f21e427b1c319129509be362826f052a285434e84c10e413d7e2749084950706cc5414b5f83662d7a0fdc03d26ea0e1416682d303f604c42c085fb0d22065a788c09113f107a60f487b49c27427c194818b190136fe0d482d2982b06cc0204b7991021ae2568ce131dc127fe18482dc8d9f08bc0cb4525826e04e4167423d8efe24320f5c10f22c507a611e89d703d6139c2cd935106ce1cf408181e912a64a4489c41e983d6166c9a8873d02063e3c3a184e703d219cc5bc82cb2646025416385c70b96008c10481cd007107ae11e81e90ce6263c0f18b790b5214944e189cb119222a4481899f07ca297c587905d1b6e090458f87db0fa207ac4a984f50102021c7ee41eb8a4a08f44e181e90ce6263c4cf8b79161e1c8c2d48db714be0904454890320ba1f7c43886b10d061b3c75d41e9847a14944eb8b790cfa10a449d85a91386272c4648903064647fc4ff84ed09ce166c28793511d66142403c8367135a154c4908179203a21fc73385ed01be03640a7826303d607a4302862b2082129c6df83e893ff08f460a91df15a2149411e89c3231a27fa60ac23d0a4a275c33e893b0646267c4e191ff085222a448187230d9e254c8c1819f17ae459c24382a91ebe1a0c60a8f1107124d6a7afc9d712760c8c7af8f72982b4dec8a946cf96f20df48f88a1d0ad615b460a86cf1ec5459e4e1893b033e272c30283df119222a44819166a653154c846531d87fe18b28b3c96914d2353267dc18b030e4ca25bcc23d0a4a270c67d8b79231a0d9c4eb931d12a64a4478682b5127601e48ff8f8f0ce6263c45489030e46267c75d868322ce164c9c7531d99f608f429289c316f24634568cad11d7546364eb85870b36167c791916696f333ec11e852513962de467d838106fe287481786cd02060df429284e7160a4cac2be835706a2044433e846b0e761d0c8cb803896f340bc366837f143a4cd44eb837d25222de267dccfb26a227fe11e897d0a4a270c4e589d70b0e166c50e899f0466459c98e8b6526fa232445489030e4610a4339893b064644f48c6885902ee0db42f789ff078d216658f8a0f074221640b9936aa2cf267c4be895306d2459a98ec9d7133e08cc2c3897d1386272c98e937d9452263a98ec99f0b0e270c46488a912061c8c214867312760c8c43e8969263a0f9c9b3918709ee24840cc807924094c762c3931d20ba05dc1b685ef078e12941c689ff871e27fa98ec2a30fbe21c4358860303324c7267dccfb182a4d4639e879096f3254c4e189d10e3623244548903133e2d947b98595163e3d7c339898f07ca2de427a84e9010215f45058463270d3d7e4a989c31276460c0cf8f5e9ee727444e18b6512a61c6c46488a912063dca8f8c73d1721305611e89d10a4a270c4eb88c91152240c2c3859b0b3e28742d0899f04662d9460a895325223dce7048a29131e19cc49d9183033e0f7c9a88a08982b08f44cf82a5182a0d8c1248a331a25305611e89cb0a4a270c1a3899f0466275c5b282af1ee60a940808c15270219f260ac2af04660d1c46488a912061c8c214867312760c8c89e918d182a05dc09683c700f20e243b64c15963e283c9a583a110b2054c60a518d8dda18a425691f09ee722a44818f7314c9308e1568c22a2cf254c9488a290566263c0cf8673127533ee11782ad18060d8c0b0810f19f64df23a0c27706bd0d4e0898580843f087c1ae423d86a646342928353047a459c8be8ebb0ce61d04273859b0e7a040c5c8879106ce1dec212894c8e831c8c2d487410ef629fc47b93971331459e1a9852522fa0d4c8b38ebaa7072d0c00c525589ce14228b3c525047a19cc1a9925522ce139c582857d021e3b2c39e85091f1e2e4404c85492395459e33987230e821dec53f88f71332297c587824122ce16542c98dd2a4ab161c2cd917d22cf1d043bd8a2913311d063bd898888a30f7c958435386a611443a0925495a31adc081938326e91d0635b81030e824e0c35b874120610d4e8b3823d0a4a11441a992990d6e1d0499a8ad08e8328742b5856d1ec50d4e339938b0d6e040c1a984e70f223e3c1b38741027a4d4c9ba804106fe2e24212c31922710d4e34186730e460d4c3bf889527250d4e9c586b706a61e741c4842486a71b5c1a9846f17c50d4e35b835322a605a49be538f94522c3c52f8595271d0d4e3a7869906a61e429c5c6b70b0e28742cd856b0ada4e547b1c37f044e18f43a7836288a3459c11e86730a4a11444dd898516163d8c4d144518ce64e2c22886830e4629fc6c6877f273225ac4b6939787ca2c3c52f8db7272d4e6635b87910e76374464e44518b0e11449cac77f12d628a44b651678a4a08f48b391710b523d8e2748f6325314e461b483190789459e2d4916727171adc08184e70b362c142be87911f1e11bc39d864b24e60dfc8d751678ce61adc081939522ce1a0c339872314fe4e2c9c4879515c24e444c85397a5624e3a9c5c5b51301114650e86b708a24e2a9cac5a90d6e) (ReplayFast.packedGroup 6 0x139c2748693020a1e9c08e834b007205140d481fb13f2458c081937506ce407c23793530b021a742658455020208540c6820906020cd4564834d25664ad4775873525b2098c1c5904312c2257c4598a6d1c593b06237835286971b5c3c9897511b600e44b78955028a4a9c3f0411d89d21d2419493d1210904160f4817b0e221c4c1a484e709d21a4c3a887490e9a4f0c0f186830ac64d3c967924f007204143c893e113f104160a286d70d06158c1b38ec10696041408e83c6a59f1c4496789f90d16160408687a725014b3e38987110f221e9c6428039259e11329a7c79327e91a4e50e856f0d8a48821a4c1e902f61b5c9e1867703c61a0c3c98563069215fc2be879f02021a4c237868b0ea6040c3c8937506ce406c0a293cd055648049fa924f0d063b06571934f1296234c49e89450c5618a41c582dd081e3b029a7cae3056a504495992b507160e340408eeb12c24d144ad5201a69e49521a4c1e902f60d247b6c79f0bb13b065368a3686931e3450e86c50b36161c0f4817b0e261c4434193c30f26158c1a493f51eda493c76092b307160e3c49e91699c12503a760cae304661b5c7608efb1292252c4a788b112862514728893d0c56378c5368f77028a07145084f6d83d20e763cf87a70b420e741558a249d834e441b48b370506066412d82150d2a3b041a6439d8e9e1a4c9008c5886931e340bd81e90f3e287436282330b36161c38987110dae4f0c33b86830f26158c99c809f0072051405f80bb249e4bf414193f515c60d2416e839d05be4acc95a8e6500223bac7b687348693256449e8b13121505ee0f493f3278619dc1a4874d0e921d443d5888102f623a634889f9035207ea348d37508de1a5a0bdc1e311d2493c440838909d21d3434187930ac64fd40bd86a113f21e2c348417b8ac61e4c34193f507121e4434c916906ce321410a824b028a0d34020811b020b2b8ca038efb078a3e5c0bd89491296253c4588943128a068c1448d7f14da04120bdcf971df60ad40398109100e20243f988110f9206948aa940d1182265c9c0817aa2ab12149b248e991020e243a683b122d21a844fc86c50f163f3c27481e30d061e4c2b193f50d220c04842801f0632252430181cf22a91a46571811b1df623a44a489430c0635fc7cb87db10221a42474c74d06d20f1c15a816d00f2050c080857b11d20d328b4c6991a1e411a440c74d143a15bc44046919292068c301434983d2078c9fc834923e215fc4fb857d08de4dd44fc868f0d22043401c81cd22d148f691e83b2869307a49f993c30cee1a0c3c9856327ea493ca0194090e8e3a5c238846f23e215fc1a4810d27dd0d2608086830692394449e825d07164eda1a4c1010d06504495983491bde0ad4040838b12be22cc46b9400a8230da49c893b704be0d32a07d411127a0e2ca075411a81e2cdc959838b1bda13c44af88b311ae222aa04d24f0ac61e4c34193f50f5650241d987e58fca3152a07c23315c63beca038199281e25244a5894f1162250c4a2893d09e235fc5368f770bfe2f32a07cefb04664e441b48283078e0ad412d8121042a0d34084880710121fcc3e4940d137635fc4cb540da6c2503470387c2a81b26549b3808ca8130e24571825d281215fc08093b795c63beca038f97281a25244a588b11286251449e8d7f14da3ddc9db82dca81b3e5c77d939106d20f1c15a834d0242086c4128823103e1f7c4088827034a0a4c356860107ce0f744cb88b913222564a05ca6d1a6150261c48a1d0f121e3491e8199280f3bec59b8949129622c44a18945127a1814a02ca6d07be341aa01c75f267232bc9d1809f140e0e2402d82dd12be256445988d7127a37b41b482b50102500693a86a126f54fe69fc81e8a7ff28743c693fd8366490a9fcc7610f560ec41d793f913ee00e29fdc2891c154fe63b087e58f121f929fbc369129d4fd64b9889511b625b449f8787063235fc7b28ded0f914fce273859b0afe46ac9f8c57d021a11bc9f7c9f924e54fb64e68f2b12694fae19580c2a7d31d44260858103623cfa9f3cf3f25061604260871ca7cb016402b871ca7c725d44bc896b12de348c4bb4d0f8e22343a9f0c68b021a16029efc277032d373e2628dcea7bb108c23a8dc2a093157482453db924e3d444aa53d9906218b29ebc41920954be697c897512f21b644bb53d588e222029e9c40f146d4f4601c80b9054631628d8d3cf2362423a9e7c15b02ca03f29e6c4e90afe057c99c5169854e45a29e5c71d0f554f2699c8ec916f946ae8d5939aa78f1d7c61e53c58be630129e1c7af03d14afe0ab92bea5ff4bfc49153c1a09a24b4188895aa77f0c8c6eb8f811bde382a9decb051f1e05848d7539ba7362c129ddc5f31a512de62388b78a7731d7c6574105902204129c4c8f32712237a9dbc0b114214ed63558876a75b4eb44c253218ada4c829d9ca370c594ec620c8df49f9b1d847e653af9346257c9cf8916a7434e844d353ad93762c2c4d153ab9e8e2cda9d4c78324c54e9e4cb899115c225fa9d2c11316f94e8e2e4816502c24c942c253a19236258c9cfc1791ff94c963af933926494e761d58c9ca73746bc7c747e58bf61f92996c03b26594e663a582ce85ab0cd416a80faa72f1d2c04891cc85ab080c16a5395854e06a453a539381262dca9c7c6e50c5609843975005a00a)) (q (ReplayFast.packedGroup 6 0x1e443508783267d40ee33681e90afa017c2bf932520963b242b080eb01d204cc10486150f212df60f493c3020a08dc33681e30c260b549f285fd143a167c2d086d3036a18843a3874f16fa4be42c28101235e4a9c81d8caea54f478495352f9898211d2953c1e302023b2412f838918b12df66e793dc85ab4f0c08282d516fa493a8b4c791152a18548b44a9f9f1e4cb454a8a9f0f21493e97c8783249d495e4e3896510fa24da927c9c512c621f449a51f9952a1e443108255070d2df60f4823706971d845f542ed92f2445449342d583d20d2c2bf81012786041411b82ed0c2617f40f1866d16fa32bc0db82d50f561d1c3a58621152a1e2c8b4c13105a50b563368613278617f408081e3195e4c8c2ac9143071231548d7901b05aa42749f1878312c63f264d38a2b12353d1e0bc891a995f4f8c965838b04bd2df60f181010bfa1d849a787ab235e0e2412f860d836e478212fd3e323520c641b48b3727223e5c1a6878304be069410d881f10190d2e11b8613143a1b4c1a581b920f10d2e0f493c3020a08dc3098e2f0c1a2874369859f25f22df43a3862103320d2a5bec1e90f56476c8fc8b7c8c1b2874369876120f20aac30642ed83d21d7c6578f470afe15f499282ed1d92476c9ad4f4783d21d7c657859f0b4238bc33f933905da476c9e442ed8ebe32bc1768a389c5f1e2450e8613036a41e2218c59b273508de9e18679020a07a411b84e909ce1d443a684311e8e4f9471781a927cd38be7e48e2f12e625dc49f91cf0e364d927e4c1e305ae3f24717c783137a271447b88c3114625344cc89a71c5e0c647c08a6d071a3d947164f4789ce13a43a481e30f560e247a382af21024e8c4b9897912ee255491e881b061e3e5c9b25081a79a0ca43a8874d0352073c8404f47a2d2493c5718f4712e622d44ba88db12da25544b79405239d45a616b8fc91e8f495c99e443183c6161c50e85a1086206cc1c19162886348ec7a382d7086108de9e1810522d24f9433c81e30cee07a49e892a70afe15f4080846309824edc8d58237055e503211bd24f27ea08da9dbc75f27b54a9e9e893c3020a45a433b81e90b0e166c50e859f0b4208cca0993b69e8f48ec9538f46a827373c9e453d1a78604148b493e528264f442bf4fc99f9224faa09c2d7278619e40f181050b0e166c50e923b08624eae1c193fc886310c43c1800b137a23dc461894d27562662a08c99b129e23c448e53dba6723b249adc03d08e9495e3c18e2f937a27344e288f71186228c4cc89a71c5e0c647d88a6d05123e047164fc992e622544ba897911b625b44bb84310d461c6c5068dd9271e3f2291ec973181625e28b4d3c30cf2078c082867703d245a4157923d0afe15f49ad93db08c6495ca06540f861e258aa06c23727471e0c4de89cd11ee228c4cc93a3256235fc95b423792e625d44bc89770d46206c60586d926ca08dc3445257a4ae3e3ca05d32900f2502684e93a10f065002a03d01d1239500e4d286d9135150064aa896f273e243291ed169278619e450e83830366490c119859b0b0e04140f4923d276f48ec9b287832747002c4de89c511ee230c4cc89a712c60f7ca055365801625cc45a897512f2236c4b6897712aa25bc35183df271e28345368e2d146e16dc28c523d943a1d7c65793a30f1248f28b4d3c30cf2078c082867703d245a492b857f020248049ed924f26b64edc1b387910d424fd44b9893f12aa25bc9b28603056202bc03b53b7a49e4fd44b6893f239e4edc9fcc4ef05694fd63c1933d12c60e2ca0852a7a54e4fbe1c593e18f06258a9b2c973116a25e446d896d12ee24fc3519364a6b715fc3af933927463b249ad92fea7b74d3c9e8d01b02264bfe1db8790a2d31e248b44c2f932e22e44718991185e2562953d23b249e4cf41b492fea3b701648ed51698b42167c50e859b0b0e4f0c082867703d2158c953805b279a493c9e4923b0b0e45a297fc3c71df62cdc97f82b4a7931d7c9e453cd8ec20ebc3d552a78b42167c2cd8587278604140f492a7274a4d3c92793a32476161c2cd8a1d0ac645a63c69168a67b1e0c4a65169a2d24cf44a6894b129e25142088be8a7471d7c9d18caea76f25cc45a897911b625b44bb893f0d4638249b2cded26f54d3e3b083b10f554a9e50e859b0b0e4f0c08281e90ac6016425092a7249e0ecc9dc878d24764cf67a3800b22d225244a588d31162250c49e894507be34c28b4cf4706d20ad499e92b3071e45a299ecb3706d23bec1e392ff8f0604844de88c3270226627a3c00b12e622d44bc88db12da25dc49f8f4718154a9e9e181050cf2078c2c3859b05ae10c40f487610f560e243c68a1d05561d4c0ca818b04b60a0c3c18e2e97ff252447e8bff129d38be9c8894c944b4e4471783ca886325cc44a88b512ea25e44b68977127e1b64351938f09e218ac70483df086104169e181050cf21af42f981e90c2618840d881870d3a11bc34c87131aea0664687867f11f2289427384e90af615bc2138cef20920d9c12a87a7008200e409c816b01720acc827504399de15fc12a8133008128969e181050cf207a42f986bd0c2618840cc81b1030e1a646ba8a2505560d241a5cb3725fe252a1a4c97512f2249c14893da820b0414309817b8d7a17cc99e410583d205ec38987110dae4f0c33b86830ac60d243a687490ea2) (ReplayFast.packedGroup 6 0x3bc44d3504b92921a8c4a64fd99736248a5adc10516b619a48258f6d8cc619ac3348f6d268a3f648ef86e1004a4f9a7b6c6131d761af499942c18c260cb415181b105822ebc83c8f1f81222a525adc1051e3e1d647b68b5aa67338dc8cd51d192a624ec18d89209e3f04145ad86750ce2505476fd3f326892d6e78f8b5b1dbe4f247ec4f1f820a4ce433a875b1e3e47428f2c9731292270c7398916a3a3474408293390cea505ca0a940d1d8f1b849d3941f07ca135c76391e4a83f1dfc4b55339a82e1c8c5ad81050cf610a4a0e875b09d24ce42a582370a7212f41558cab0bf64bcaa0ed1d124172e1c7ecc02512e92e1e391920b170e00948ef889511b625bc45a892723aa1b842da82910a2e1044a0e8fd906ce1e44350935a9fb30a4418a941f0b2a164c7ec541f85220c542da84f120ba0f9c7eccbd7078a1abc7ec541d862a16d42c38a1d09e22c4c82e823328370f9ca0cc7db0fa24db2a0bc1051dbe19c49a24edf820a3b7c33793449dbf04145afc7b30cf52d6e0828b5b1dbe19d45af93d128293b7e76f941496b72d6ca0ac97528271dfc4e553d1a7a24fce8e893f3281b26b44c7899f280b102448053f38dc21dfc9f3c96f15c225aa5afc105066e19d43ac934f073a167c2d08a1d0a9e3c8c5af4b5b9d763b7c9f991d1020a4ffc19b867527ce1dfc4b78b5b12d54f9e15189ad131e267c204851b0dd6027c7918385153211bc9f353f5a6a64dd29f9c1050eb63db29f3d1b706a54bce23a803d0b3e4bca76fcedf1d754f7665089a6a7b71a8c5cd53d18f664d1276fc1050f663b7c3ba93451b124f269e1897d124e4a744aa53c38efe4c2a83dd07b184136263d982a3188e1d346c486c313f21e2c79982cf030a024482d4bcb89ce2f2a9dbc3b100714e8e1d78e62a6cb0f944c5534f8eb213a42bf857d00be47b2656c75b19594d1694a89d4a59f26fc37089c2a51301649445211a422267a927c5f51849459e1538d3f0ea606448b35229a4821b644e851ff820a1d5478f51c389d217628b4c1b120f142a62748c24a1030a9c160504b8eb23c7a7b6c6751e3f1dcc1ce4ef987ca263a76fc4e9020a1d642ec4d8985461d6c9148a611e3e05948df83b899f3066403c91d6988f1d6c2ec46eb99f20b321cec4e90a7a14e402f823685ab2624375898e823b0c144a84105820a04748d242378afa36242c241fb93921b6457089aa82f71a9458f411d823a184c082897b278627240f485f30d7a343c310817b0cfe24e40c3887d0d321a744b3871308de1d846238039084e0ec4155875309ce47fc824818501720bfa08ec105234a041411b93c30cf225ec4e989c903d21c4438982d50e9a1d243a884e709d21a4c1ce81a90f4e07ec08e89f922c6259c9ba8367071611bc34e8581042a3166080834c873b26ac38987110072051436b897b11fe229c4a88369259e316216ac23703d23db4082823703d21c4c388803913924f0c33c89d312a23b7c4d5897b12a20da438987110072051436b88ff114e0b542bf8c5502be0e7462cc96723720e2c6df8ef926890e763b082ab18b10b564d5897b12a20da44e088ff118e161c2cd899d073a259c8dc838b1b7e0b5276fd3c30cee04144bd81e90ebe4ce405d80bf123e259c6fbc38b1c3108de0828237234932be3c1897a91d313cc40ac0892701185640a81a2846f4f0c33b8679020a07a49f982370e9a1d4444088e90e921eac1c484e9135622043a6899d138225ec4e988ff118e229c4a883691c32247c00f861504be259c8dc8dbf195e37dc76f89f89bef36fc3c88df7190a010476fc11b26f532be2b186a10d5e1ab43c886991bee49d464282150082051408d8b1f100632ba6dfc0af05b932be084834c8c2b1d3402d847127aa476c14e869f21520cbc0c38208846f07a48f8857d08de15fc4fb93c30cf218544fc878b046e04c41538dbe846f04140f491f113ee1a844bd825f27e626744e088ff118e25448dc8369046e4fe4300423789e6020411b4615a4e649d2226c6010c064e0415a42d589e60354044888b09e1097e9a793cd007108de279808926f504169e18105046e184c16a874d04be4f945be8a1d089a4fa40d892830e3911360f493c3020a08dc30982d50e9a097c5be8a1d0dae13a43a8874923f200f497c8581020204cc3c887a70d4218549418231089a4d6c8e18b9b209511362fe93c303c619b42268cae96fb1b4c5be425f85aa13a427387510e9a07a49e18105046e184c12f8e2f1dbe19fc8408a950c2a1b443c5916905a6160431c809111f212f482450818e9a306a76fc74d1c5e1d243d58751210206dc8ed86210da21e2c8b486389c5f28743c481b90c41097e0f482d50e921eac1c493c3020a08dc309825f1aea38bc92786a126ca3b7c825536592ea25e44bb86d926b5493e3c8836705da470c88a904a9c5f1d3450e878916fb06bc310425f85aa07a49e1810509d21d243d583890ea21d3411b86130bfa078c3368e2f04be4f8c8d491f902022cdc01e803b0c72066402d91db046235e40cb42d5a786041416a81e9046e1e7c5be8beb249d4d6e4bc8b9b124d4cf651d93258f0640ea953cb3712993b7e3c189cd1dbe2532825c783126928961488a24a07725b449f88f112192df69e18105046e184c16a93e508621b5c3368b7d0afe15f4260871d119a09cc81d901b27c6)))) (q (q (q (ReplayFast.packedGroup 6 0xabc3bf9438a8d31b6459454678d7a4eea9d1d3a3007148263d69208a8cb0da477b8889120d518e704937aa8c3125c27042b9963e1f6c505881101020ad415c83150349509e57e84609e7b35fc6fd8a0f1bb239e26fdc6af1e792e1e10289c9135625ec1578b87131a10244ce8b5b284e274c6fd890128bf482c4e05427840a25ec3d791e6a5d71e4c97550d58ec64352964c2a32591416e274905a953f38bc54f526f855649ba7d3c0631f4d44261d79108a24b0cd489252298e4648a25c2c7651709452e16e80b1015e452a5e6d067179940b618b902ca6973bec9a54f6982ee3da25c5cd8d17154cde00294269bf33bac6fc4a25a66e2892617c899185d487601d921ca25b1d8c89653e980b24fa27c6cf8d022d3e4e9948f92a403166c90042eb89820baa937c16124dd3e9e0028fa6a2131c5c884519f8bf2467a890c763224142ce15290b2a2833aa48a0476d807e1db2982c507260947b63ac91eca1d343a407c512589ca44926e1c5c91b854e7618c8faaa72716749c952658e264e72914c625245145e61539178970b17e45c24c3d89ca30f2638c5f118e13f963af8fe4a253144c894436f8ece0dba658c75d196129ae3b18a6a9abb17ec6ae5255868e49925bec5f516f912ae2cd925488fb11f425552838e9a4a0a291c4c30a450f263b283c8975f0a9c5d750a18eb642827c5c47d1f1510062f884008a5f14bc6a1400384b2000aa2ecb1f1c16282c2db9258a8b73a4c1f54e2d8d5e38fc27785b71d8638b41c682890e6a51662f183caa8af08e41208b3d0bc61cda6f9c38f1be5515659b819906323e041b482b50112020445d88e711364e0464d89a319761e0c4d34c9b9eca4dec3568e0b163e1b8c64d8a0aa8a3018c03283cc9c3f17d430f4cbb8d7a387a5c3cb87040a04144ce895123ce50a448f8dfb28a239ec65d545192a20c0418a91b9127250fe00f943b8ec2328c0e783af219d50de2db943382e617a265dc68306d2158c80285f30d7a32ec30e500593a60da44ce89ab139223fc46388a71382401404082b4a7031b947e3862aa00b0da415a82b303424e0480286ad26f5509637189eea533274c47f88c713821a8c9bd5261810235fc7b29381200b00cc58f885520092e1e10281050e4649843d786b7253225d44bd896d12de24fc4be85b50632328428b905d08221bcc45a88db112a1a0c5c389730be6387c30d819907ae4bf615992f59daa13c25c3cb871eca02b470546f387321bcc3ce5299840a49843d786b70e4604148f392091db21a0c1b48319166e29dc15a8def0332020470f877f1192240c5c389c2a3cb35fc7b28a6d163e0e848dac6ef1d4707143154dfb840a468a5c3cd7f1eca374c9bd4205a86e2e1c3ac84e90bb204143d99437170e13a43ac87ad040a0e74905854f23ca37eca198ea312ea25b4486893f12d61b8404383e516a213dc35085870afa15fc3c891b516c1429697a89411c32243a751c77f1bf71eb408287b3286e2e1c1028759073a153c4be94351c2e32b61558cac840b13a43ac854b0a7a1de411b88f908de3a8c5838dfb214a039c19e8f19040a15fc50e878d0f124bf2751c7590be61af47518edf831232aa5c3c7b3286e1eb476f8b87020a482c9a292931d8f3b1c94c520b8be6362635e9424970f2e1c76f87b3252a36243bf897512de2554370909e9b1350dc3d68d88970f3b7c3d694370f6604145c385f30d7a1874855826f030e1a6436b8c4d004a25bc84f8954a15717cc35e861b07ae1dfc4b6890d168624fa842c36901a92e1e21487ad286e1ecc0828b8704de42ac9059344970f3b7c3d687b3020a50fc5c38975132e252ca148918970f50cc8f28429170e0cc4842877f12da25bc486893f0b6a05e404383171626145c2c383ff0afa23e4583845b002a037aa19d43b12f13b7e3d694370f66041476f909328660414a1b8edf21261ecca2883390aae404c3bc8a1d0f1a1d2ca29c1ad0599424e2f986bd212551463d68921286e3b7c4d6944f1b130cb46c4544f92fa2da44b44edf8f5a50dc08291df1dbe50f62f986bd18d93b7e3d687b3020a50dc8ef943d04de3b7c4e5426f8676155c3bc87470e9209bc35e861b0c3a0fbc0da8a1d208509be19d85570ef21d1c80985a1143a1e343c4826f25f951364dd944b938e27145948986a893348c4c75447a7e615f48f5861f0c461d3c3688f32a7e71d3452b50138aae1de43a4857d11f24fca5b0c7590a7a2d848094fe187fe3f82680c78b1a023c8a6d0c9a9123a455c6d052dda5ba2582a22c99112222da44ac5443a8821e440998386a883124c36a543f8efe50baa1ec99f287225f2a19c99f28662752a1dc391233550e6490942912a52bd63ac8af4a86f1eb475d5435924238644a95433938626b44e59431a80a263a8e8d1d1138550be4b7897d121a33344aa4ba9937a2ea449a4ccb99962642a16c4930c3550ae0db924298bf17cc62f4f2583623c92a12c61b284a1872a14c3691ded509e610828f1f4d50968f58e7ea847476c3d554218f56507e0b094178afe2ab42c254158716242aa06c33b1d512da61868b68a7e72c1c22b84bd084d3f7e0cc8fdea0b70a8c822905aa79304c404d533386761de2519ca33059d04160828b5b09ce166c3b9850b160a1424098810313f24c125adc1050f5a2d6a92bd25712f141e64d18945125a) (ReplayFast.packedGroup 6 0x1eb4232889b11ce22ec4d289ad13521b84446918389ae2d4435686af22ef1cd41448b930b7616e44f7935717a12e4e5c985ec911b1ecc23289a9134a1eb44d686e127461dac174888d20f224b418a8291148a2f5c39a895b0d420aa4809838928b21e72809d33522a522364d68981111a16a44d489a50dc245dc0bb859506ea17bc265901312260c5c7df93fea02719d400f833b0aae509c8095177935a16e42dd89a9134a1b846f188bb11ce226c5e887350e5e177c2f186a30d5e460c74f826f0732244c18b83ca911b26a44d289ad0dc2354c3ce8f6d12b511969d187b30f5a45dc232888d1266067c4e585b520ba2304450905f27a21ba437386030d5e1c94307942f82e617b29e8c2910b6a40343ce873517360e643578e9e911b272c2da905d111a135c82f85ed02e62e4c37486e70c1e0a3c3578b5297271e741e08734911b272c3b582e9130e1dec4e2826f123223c4054809f17262582232d17727461eb43b582e91dca223454984650b6a1b8482e8c959b1a2e1a232cee5068e158c4548903127611943418c950b6616dc9e886e5283b1fac4f75355a6aa283a9e8c291062a1cd42f183cd07960d9c1c48c02992b3b9482e93d10dca1b8c5eb8de11bf61c945078c950bd94f4682e8bd71bc61abc28f488da74645dc77287ad111a50c42da86e120ba2c2c6c68897170d22369d191771dca1ecc3d6876b05d20d1c2b1846504de4f442da86e120ba36345c38a6f11e222329ffc72d0bbe2c4a9e8c92111e2027c05489691727073c5c944659dca48a477584650b6a1dec82e88a3170d11969148eeb1bc63b9445489d10d4611925c9c75b05522e4a8bbd3a30f5a1ecc3b582e922ee24dc18a915720ba23ec45289d50ef627349898bd71f36374c241848920154f0e0bc8e6717154c4e1c48e370552454c3619334a2ef1ecc3d693a322ae41744ea877b139a45dc3d987ad22ae271c4ea86f3118a22943b582e908524c4c3ce86f104de24740bc8d151cce0dcc5c5426f8cea51ac13753138cea0e2471b875b05520cc43bc8cf722a60be42ab8a1d08de4c4a9d1c7b30f5a26444cb8899117226544cf899b0b6a1b849d1892b062a0a445eb86af0e6a40343798e9f220b05dc88253a393361b849c3c5b5270d4e560bc801501b94e1e6a9879d12b23db61c48f6ca667021427952a598421cb436c8934a44b0a2439744658e5e1cb41478289099e48942db905d0a2e1f7c019840f104a2154232925d84321a22912ce7b1d3d479e01c83ad1d81468e8ae8c02a14f155c33a93329e6f3b1c8ae8ed9a4ca49da763c4710e222f8a760c11105e53546314862b175610449c3883a97572b843148de3081e0fa25c3c5170822417c379900d0742354458f4b5b9f622c7a472c81505650ba6174897b11ca479a54cc6bd0362424c541c6130c4123961748b8712a225ec4728a8314461e943c189cf0be61af42b5869095070ba45c3895112f623945ad9093234523961748b8712a226744bd87af13a627244d589c10f06273c47285a916b62a0c54c8baa950725ec952897b12ce2a0c19a8d4796d2247a541c96713a625ec4e48ec116d2247c04889f91506007c5d5d40513192a0e6a38a1d0f1a2a0a472c2e9170e25444bd8783139e1ebc4e489ab1616263479b876111ca2a661748b8712a21ebc4e98a9917560cac2ae80211d8e161c76c4a9986522a6279bc2e913562e1c4a8897b0f5e1e0c4e789671746247c6af89391e6e17342e787a5272a0244802c9f924e915ae2b58a1d0f12088279bc99d1746247c19a89c916b62e8c48f8b0b131a3b0400f8079012227e427985871a8f1e441658d470426015c80f4ed996b63b62763c2e90aba2d6c4e089c913562674a028ec713193b66663842700b212f425b835308c200f41fd4ec7804213c41eb8cc71e6e11825d5cec71db22eac8d78d470afe1e44788905a9db30a8c50e878d28a53b1e15191d7059e061c2fd8f230f16489254cd3ff15313b0615389e491cb1ea42e68a23219619e4731832b0aba00844724d47870a3b047914bab85461d841d885d905f202e482d4a9985461d844f28a99235e160423891b324b92a663b083b119451ad62f986b485d33b1c1028b8705d225bc49f8ed9200a351c4be8c8317562a62802c32d0eb608142e685cf27453b6610285a912aa1ecc4bc87ad12fa2ae63708d5285d33b6410287ad1a8e320c3d98d49157200948538a99032206341748d430122285475d4ab98f5a2ae41024f6d8eb60cc46514ed98f5a51bc76c87ad27853b665c387ad1db2401419b8f6d1e49401610287ad27a251ac3bf944f12413aa651b8a0c970f3aa44bd8b8723ce17342e78a23200a1e0c4e794138e26482635e9274a1f70cbc87d50059d5226744bd8b870ac6479c3d785a920ba288c3c1900506020c548dc89390ec20ebc65150ab93861af44e84ef79dee248273ec6bd1cf93aa67548ec792ea1eb4a094ea9970e16a415787b3241225e485587ad12fa4c3c3ad83331d8e3db4754920b1d753b1e4be897912de16a47638b0b28d65072987c6e1261d42ae2d4896f12f20abc3d6897d285e2ae4585941d1eda42ac8b74ab98eb6351c1988ab90772328a55cc16902ce2ae2904cb87241216a415787ad004a50e4a35946d28df1dfc4d6546d8efe2c2c4c7546b8aae007c33a84b90bba059c0ae8ccea873)) (q (ReplayFast.packedGroup 6 0x384e45088f3123240b44a54cd18c5226ea556c4e90a7a3c6406085850afe0164556471985824cd429a871904de1d6427482a918ba384c8d39287074a513c299908b19a14926924899a99a3272c66889c2a11709bc94380212872422c3ba8cc6a89f064417f508b874a422c0de877b248218ac4e254398b521deca13c9cd13122dfc48d51a789d2317415491a703220654a13841921ce4cc41ae82510541509e3ac84e90a7a0aa433d91710ef21e34173835c9c2709bc15482c1266a14d43ac83310ef219d447a928722c2384c9a952878b8e172c01c48f585520e9447a4e13a2e2384c2c3917d177f1dec4a6898912360f9463242c18a6a4cd413782c1250e2efc4e58cd193aa24ec4e8922927b52efe668875909d250e45df9426a8730ce4a135431938e4f6c4995427a50e49048c2877b138a291449a53c586060c2c4915185927a258c8c28964a6af4f144b14bbf86fa34fa160c535266a09bc19d8af50cea0b043ac9357177d4ffe3c8849f205d4d5e3a79353032a4d5c9e8c5a918854f164af896112ca51a44ab53a3a096253a9c3c30305b94dc64af89630d4625929abc4e90a7214f48b8842301761e3402d83bb06b94d4e4e589c313aa263ca3489d0a68706d431153358bea2efa997c93d11e2242a621cc43262b1dec8ca5313897a16125dfcbbf04dd340e2d08a1d152a340a93bcf190b0948ae12a81baa2ff095c0dd517189d214e402f857ca29309cc1084f37874a433a6e2c0bd14cd33461548dc50666391c2e390e68a6b14d41374cb38ee6433a3eac03505f514d63ac8cb28583153c3ac84e91b8a02f42e384230a7d09be3d682c1135a14d4137876b05d21ecc2fd87d485831ecc3d682c08dff3d1c0a642c18dfe1dac174826f054a0df48bc8cd117220b043508e9d9396275449d9229173533462d08a1d035a2fc2160c2c104de1dac174837d0dfe0a945c883b717e2061c661838919a133ee1ff851a99a316d4621d2410f391bfe3b582e904de310c15285fb045e33448a486ff007204441b1937106f53346380822d2291310e3b582e91e6e17ec3b582e904de1f5611782a506fa330c1b1810f13f22fc49158cfa8c7b2e6c49444dd89ba116a160c26f0ed60b041744573854a0dec79482cf0372024402042c1854a0df43d68573058218f43c485a1265e2fc231ecb91152a1b44369810f18862a8411483bb02d2016431c42c1865a0b0479245738be61af499784658c42040c30e426f8f5a09bc4d684650ed60ba43d985350be61af43ea878d143a089c31e922b06c315cc1b047d58d7a33bc99a902e84df119413787ad0ed60ba44e58cd10dae1ecc92085f30d7a1a5c34c846f044e1f52668c9cb0f66427c4b08e9d19a20aa438c86bd15be023c2b7846f206133467b6917e8e67161c1e283cb06ce1794399879084df1dac174846519a209ba82fc3731d3d40361d48c9c99a31b5c3d987ad19a227549208f6d8be61af46024cd18f5a1b5c2fe86d90dc248a485593c4911b499493b47d5a05e4d0a137c7ad08ca1dac174826f12a616d43bd879d213e25341c4893d0d7a3db2137cae104de2234232876b05d24c4c3ea909f12762324454898f05221cd45cd86a106062d2c3348cd107ae0fbc8178791143a403411985e3170e0f341ba8e9ea01b0a4439a8b9b060613c4537c6a10b0e179403ec79106ce01f23eac76b0faa403453785b5127625a44909065052221fc3ad82a907120d9c1af8ff919aa0bfa537ceeb20ba417c18b817911e22c4c2f68e67001e29bc0538587099e2f443978e6d0799417e483892112162e6c3bd879d17260aa4350891b0712132c67b9153143a0fbc9a9500d912e22dc494898f121e0c545cd82910b6a403437981790e6a417485d8e9e8fab3bac2fe917126ae2e6c14885b50ef64034379905f0e6a133c772804f10e214c4359426f8faa09bc570894084df1eb41374b8787260a241e5426f8faa11943b582e912a616d43bd879d129a0e5c3d985f304de2e1c49e53138f6627548ab877b0f3a4c4c4e647d595c21f5296bc4d7270d4b3e48188c9115227545e893149943202408547d58ed60ba4232888d19421f52845c75b05520bda650c7ad1dca078c65093570b6a403428b8d8d0de61044027908b0c55328680985fd05ae1ecc65084f109ea161c03c92d7213e263a650cee51cf62a4c96785931b1602bc6508519200e240c4ea85b70bbe4e1e5e88734a59f2a4c7048d8b1ef23a4c80589d48fab1eb49678b131686164c0bc8317010e078c2fe90130faa037a967c9210b6a354c9675357931e31344b452cfa59e242a96bc33b281a007ca3585570e9215fc8a180fa8fab00743ea83ea9a9f10246a747cd8f9a0372967c5f5170d45c64948c4d1249404e20786289ebf198c35a488d88ca265c4469171111a404c49582910e6a4c6c7af8c4d12b21eb484f899e9ebf24ac148873509aa2e6c4a185fd25ae1eb41b983751ebe267a809d387202549de7e89276a2e31b84809c7ad133d3d7e47188990fbe21c4359868319892e1e91f83311ebd22363d9899a88cb1ecc3d6846511a622c4448894b128a250c4a4894f12a638cc2da905d170d11963d987ad0ed60ba423289c3137645c496789bf111a24c4148872f0ef6354c3ce86a1137a257c1c48f6d8552404a446cd530f3a3db44af417582ea17a2232d3a30f66) (ReplayFast.packedGroup 6 0x17e414d46eb8d4624da14dc29b252e1d5c1568753163a27f402d80590776077461a865f0ca219746d08dd106b60d442b881970f221dd435082570daa06ec24b8e350dae13241ff91610dd6263c58789c28dd737f446886db0dd6262a71ad22322c245f43bd86eb131137466c485809b43130425e8b849b130ab48fd4ba99b6a24ea525d327006a292c32249fda52e17e414d8389252e1d5c15690e715ce32ac58e8d1713fa197c328865d1a7610849558e35022205940ad818d06c60d9c1c0837d013a1dcc07b8d3917524c3a4fec29b252e0ab45738b1d1a2e1d5c3228035022227f268bc27f0e3d27f694b829b055a2b9c58e90e7071206f40c6836306fa27f44a9906112d127f63bd89fd12c52c761568dd10d2608bc3c88363021e27e214dc7b305352bf6062818302d523464e6933513790fee0c2861c85374a5c14d84e906c317e46d0429ba52e17e4468805b00b20d8494b87570536197420d805109760fec41c8afd1c010fee46892970eae016c02c829b0cba014425d870d186a06f420d8361055a47bc41c8e0107f6126c5c88b1d22fe275258ed17d230a1dec4fec94d232a418214dc29b252e1d5c6c4429ba52e23448a9836107f227f486284bd27fe160414d8059076e05fc66c8b1d0cbe34ec3b9877501fe345a58ec757186a1e2c66a49fd8536234402c929722a60ab48f780c923a220e469d8361163a13042c0810f19b227f258ec8d100b24a5c8a982ad23de03248e888391a760d8471a8cd506ce0e040bf809d0ee603dc69c8ba9133e263c4a9893b163a270a8f7c75703ba2e1443582f7098247ba8e8d29711a20d841fc8757186a4ce43218cd509761e2c9ff517f92a6274449d8ef11385454e3868c9c91a34a5c2fc92970eae362446849fd82fe1dcc07b8d1691a323441b092970eae27f48a9865d17821d4431d871f04524a0c1ae837f198606ea31dc64503b6063431d5153a52e1d5c4fe88d106c2138c8a9875108420fe431b871f263208a4941857b27fe330c8bf46378eae38d4955818d0c6d454e94b8da18eae2f0268bd24917e61dec8e848d1a52e17e494b87571b124a5c68b928b0cbe1d5c4fe8bc10ea220e40e886450dae1c7c02b9319045209cc98b810f06ba4a34468804106ce11e452183011b424f449519153242a427c4a28b1312254a8e95193d19322267c84f8958a547454c95189ad128a244c1cb8d14a547165484f88a91192240c8f185b70b66400e2f09002a2a74a8c4b44a438ef2111c10849fd94861d448a986c308de1e444fe858094871d4c8568a43269f1b143c84d178662345a945d28b252d4d1e5a88956a66b24044c453278c922334321528b884220e21b0d2970eae4a1c1b04c698be210846348a5686c34a5c32885f10eae0d8402c805b186a4ce4945841b207212ec0e88e0107de4c9a945d33525154ce626084bd0c854cd62cf9327a05e3352945c57d030a4fca61ac645098a19221b0d2970ca217c461a83610ca217c43ab8d351b1328742258bc09a6b18e40878a951a6a186a1b0c6bd197636243c6818706c21a726c4c6bd19de186c1f7902e986b4a5c32885f10eae4a2c6c48c34a5174a5c32885f10b3e28741fa92e8986b17c431c810f152a30d430e46398b0218e4247942c91a319d419d88d085370df414d47198eb61c628e0c9a3130a26ec4af92c712612fce8e089bc85370a945f9835d021e4a2a123c29b048e09441ae531984524c9c2bf53118e923cd42bf530f935a25a4987895297531dec5d4894ca61f0c1c49052efa5d2186c2498040a5d3187c12b861aa59f0cec68d52978f5a0812943c4e911e949de45188c311ee2842914c89f117e23bc5085223a68e27528c1c7590a9632fa3eac759017a0ccc3ea8e46852f0a5c0e98210840b1ecc10247418e820d8a47ac5f517810b564c382d5125229144ab453589d214e429e805f24ed0b0622f845d092a1382102c53511ea0b04137875909d208148ef89d50bb24bba76fd223124d2d862f98edf19752bd619c8af4840b23d416082050b52469a29ac8f5058208142d4826f0eb22d842a58aa3230614d28f6c80d0349469e94b9310a30719d4852c33b15e92d861608ebb058208142d488f516c209bc3ac84e90bb214d2659c6030c0a1a841eb93f4977f42944b545358a6a25f470b94348a6b4ce45df853496c30b0410288f50b5209bc3ac854f0676346c75d84e90bb22d82656c10327e92efe3bf930e96c32d844be8e171396267c45488c9120627544b4898f12a6270c1818bbf0dc60da47c083c51b6e41745e84bbf931e27541818b510d5a3e0482e8a7b259d2d869729293252a1dfc3708895116a236c4b5918312e52ab64b58fb9124d23d61608ebb195a09ba38cc331197d14d6974919c858314d413793350582152c9a9871927a223d238cc535266a09bc160854b26a6153c38c9161287209bc2748c5d248251345568cb3013e2d842c2857d021e161c2cf818b26322efa659d241196618f44c5891d126e422e0bc8321002e0372659c9cd13123ee449a463d8d4651a431e4aad937e24c47dc898491eb09bc2a584e9269e287455683ff11e92ab6920917d0c52512a47ac54f0eb247b42a180c102ca47ca38cc759066223d42a7854b0046073c65942c18a6a09bc3ac84e905821c6455685a90b96030429f83ff1886272c4ea92290c51))) (q (q (ReplayFast.packedGroup 6 0x2926273859b0afa15fc0878a491f9a0ea466192331cc23e42305c59b0c15309e0dc8c26973b088c034460b8f5e182a538c5f5035e1872305ca710c6a139c42f857d00be15fc305875f22e2150c2a4815f00723c6426082ab1f9a28e476584308c171eb453884e710be15fc2be863519be04145ce924f260a48cc68e8eab00b2182c3d58beb0765182e2af848f0e8e1d2c3b0914319d200ec09782311ad606c43054d6b93b636740d58197037a4b2c63e93e299d32a54020879104aa18725cececb1739337e42f87ad14e2139c2bf857d0c6a043c08882ad1492337c3d1835107521d4c3c880550d422a549918f91095619dc73092cb032203c407790cf1d4a45ac87c86d919d1337e1ae902f08d600e2524c35714921e42538c7af00b6139c42f857d1a3a015c2bf86350f5a3e44255939b00f204c41d58229198602642a480f101de29c454a85f50c4235ac30d4a718756015c02d867719d229c436b88cd11c218a45ef93351d4a2c748e090f90d4645ca538c7ab1f9a1d2c66f8a7099d3261c4e289c713761a8c60584d716a64dac0cc8ce8a5cf4e2445088c1130e27144e389bb09ae1a8c5d68e7115861cdc2f691550dba49a60b98bd090bf1ebc42f524f89ce3e3c284926b0abe024c2fa92eea3571d8417f50f9938a269c4c492c71269406e1568039045245741ae485f8f5a172431a863b10be1e84273924f0b92217c80d87a10f4a1ea42e785cd0c6a139c01c8a3917d6063c0c9828105064f8c965838b272246a280dc85f09ce303e3d088f490bf166c42f85cf181e348689d901b25fe3552607c85f0b9218d43d684e7173b4c8c31d93e323522de61b4842490bf166c3d0885e94e318ec4ed82b52351217e3d6863514e2303c3a78a2316f208a41ae836703220fdc23c803f07ae17242e785cd0b52139c276856319861e9431d933105060a845ce926922b24b2c8af93891a42405c1e682b500f238fc090850b0abe032c04687f50fe61f2442f81a10b2e51b44df4b798c6a303c3d68a710b92139c7c7850900f2157c07885090abe43e43a782f90c764c8c3a789db23520ad41b3819506b929c62e6915c8c7726344d589cf13a6348c4e44635a74a18d431d85c914e2166c89a85f70eba139c4fb857f277a05843098a4a94e318d49d285c90c76139ca46463b8e1617dc2e4917f16f228c401c4635a74a17243ae84e70c6a17c431d87030c9e4ee45389421149518ee9d286350c761d742e4859b0be2139c3a9857d24664be2604c75d28f518ee3ae86350be2139c3a993a50b92302431d859d0b324c4c655c1d1222d18ee9dc84e70b9215f42bf948b277a058401c861328f118d62cd875d274a172431a85f919560a9ca424635a74a18d42e484e723561c542fc863b1dc24b9c1d692f6a5cf1c543ae8a55264d18ee3ae863aa35717248bf84e7146200e42cd947c8c6b166c9d285c90eba139c2be857f1d963024a35863525ce46aaa35c5c929114e96a49859b274a3024a3591350e1617dc3ae84e713ee4ef421086130c85524e9d28c0909ce51aca46d24b226a166c9de53a5a92617c49d2946b18121d743d684e70b3615f4a4693391a39524e2cd9492a8431d7402c9420a9273024a3587ad09ce15f47659323290b139c2be8ecb0afe1ebca428430a92335d415a4ea59d4a45aaa47c9c1290f24e47788950a74b166ca4353138f5a1d7427387ab283e063c9d2811326264462a43d4870c261d7427385f10ea651ac604857d277a1eac97cc18925f2124c310548d89ce15fc991939b021a47e2a45c4e70afa016c02b8d1d2735521e3d79486a83f0164a0f54878b36521aa44c75d277a1eaaa43c7ad09ce51ac2be8ecb264615fc60491ab290b510c02c803f08e951663ae9458a9070ab4a40c5f90a5951ae3ae946aa8ff2d4c4a04c098eba3022a3ed4790af930262738c08a8f31d74a3c547b89ce23d2a3cc5f9267118ee2bf81110c7551de0889416a8eb2624a39cd99126951c64c28d99126151be1488b5317ae2502a36cbad13095056a0a890ca5e74bcc11b546b8b9a51662e791eea8970a94689837904920d8aa1cc179122d508e38a942286c3139c1b04afd82222bf28a4d149211d50d62738ae785562b9a752d33f0e5a1cbc7ec92af1de23a92a16c1d7219d4fce21382c09ff33fe417f53d189ce2f129b5c9c7184224ca99ad18512bd45260bf81370276142a568c4e724fe3b849b548e1807223348a44035a3b60ecc01a88e093c71554273908d012a0ce456885550672278c0818778a62f154455152a39d961a6c76580550d3d4a8619b9384a51b2d444e68d2312ca4b1c49b528b922e257c4b98b69134541be90689748e1f1c3c83749f58eae27d2911c1d70662237464951fb85b625928f7c03908424a828e8c339019d290e19b8a428c7717e4156803922ba1c5c31d45258a4a05fa8bfc3ab196145863d68f49a52e17e414d4b958be21d343ab841d0a96331c29f877901ce008214dc7b3053518de28b895a877b130c263864285370a6c94b8757077a0ab45738cab0aee2e5402b816905e61c7c31d8f490c6d454e4688998a18b145c4d44b958eae00e41148365149609fc32e8421018d0ef614d92970eae491c1de805b00b21d442bb81dd172938d64a48dfd9346257c1838916963b41e44d446bb844e1aec34c49fd8816282a14dc7b3252e) (ReplayFast.packedGroup 6 0x3e442a9885f24d611bc1bc932d13f24dd21bcc07924960de44bd89671a8e26aa1bcc9db28022de4484893d153e25120bec7ad02fa46941b8843107e2182c0be837907da139c2cd857f0afa491452d443186e20de499d817d0c16139c2cd857f08623acc7c88079181229243b094089813139c2cd8f9100f20dc4759933b0eba17e43a982a328110de61b8837907e205f430584e70b3615fc2be8d1d2886016401d8112979f194c2f892e886f3166c1bc4b9f897a505a524d3e502c21eaa1bcc37109ce182c1bc47d389ce0de68c68f8682fb2f3c0be8c090fa60a9477083792572480480d47d38c1605f45e7837107e23024273857d0afe3e3c3e9803f240211d23e9c64b092645a231ac59b152a2e420becbcf0c1605f43e9837107da1eb427382a50b3615f4994927d1a3a247c5248d21278e18d23e9c17d179e182c3d683712676247c2cd8eb31f22292431ac9ab00f249c20becbcf06e205f41f6837b07ae0a9430584e70b362e442be932924fa1a8412b8475149234844ee93c700f218049d7421f8756087a0f3c2291f6905f63d6860b179e2e7c1b8933b09ce0a941578347085213b42cd857f06fa2e447598f91149215f40be909d0d42510412b807908c608cc7e281e303ce4ebc9d0860303462034409881f0fa600745638cdf135218d448e4cdf8db24e3c92e4b9f854a2e7a5e7c60b06e2337c1f8859b179d4be61548a38a5ef17d43108199056d480602d837107e2139c2fa92e9035e088c156866d231d337e3058cdf24012f3e273857f021e2f3a900c7ad1382273c4e986a306e2139c2cd857f204a480295cc3ad02223cba66fc59b19bd48ce10a868899bf182c273857d06e215fc0878bcf2466347425e919f055a3f349e384a124fa088c1eb8cdf205e0d743c883890d4218048af89bd137e227c47788bf204f257c4dd8d070db2404a54fc179204d182e2cd860b153e4ae2977c5f10a592a7e1b883f10bea2a7a95cc60b09ce0dc41f88f8f1c72154c73085830b9a0dc466f84749a8726a44a7891d063e05e47fe80d912ca027c54746358152036a305c6350c15296e9ba83b70225182e2cd8a5b0c161eb44e78caf0f5a3e3c03c85c906e24cec6a1891f054a1eb451183ab0b9226ac66182750f420bfc938c17912ce409e1868ffc94b7296c31ac37107da1eb430589cf195e173c2e6863494b7166c3058a5b204d493e1d782fea04f1eb48d24a5b94460eac1b884e709563e4490085530b0628fca2090550f2101ae0358a5b1f1512a62548f8a8c17166c3054b018eba17e45804e5d8eba479a305c5cf0b9a182c01c4d21a6ea3c8c72e460b8c16173c69084e706e2409c3d087a92652182c2e48d431f1e502c15192b8890b121423f85e6a3cf19840ea85f90c8937f64af8e651bf943e66428790a04f182c2e78d210b9a0dc466f860b09ce3e3c23a926a9a4b19e4010845a99bf00f41f68bce8c17173c2e6860b00712f3e2738509204e3e3a305c60b06e22e443c8902f06fe0e041f6932a8c170eac305822919852b1e563890a8df31b64506872f04722f3a0f3c1e7134a4e7c4b0460b8b9e17341b8860b0c6b40bc80d460b89ce0fb424992010b050dc62cd86350f5a34944e486f900b226341b884e721f226ac30586d715c1182e305837109ce4fc42bf46f98c6a337c1b881050df2182a360c6c114e1379e0dc8de6a2e33b1c8f34d258c16139c69289e922e1492e3b08c62a41320445e752038be64ba28b8c7ad0c160dc46928cdf0c6a0414273859b2126492c9914d2599be349287cc57f0846057c53e4f8789ce15fc7308f8e9ce3135c96c8fb70c56378c3148261163e101c1d04d258c6a0dc4082860b09ce166c2bf857d0df211bc086804113f217ec3c8927314e20d9c12882550f3e3b2c3a98c631f1e14240c789db013203bc89c820d209d337e30583710d7229d62cd86c524051be6273859b0862492c1f9904319750dc63d787ad0b9218d43058371131a288c4e489ab13a64994389840909ae10cc1eb859b09ce3e44255926b0abe11bc66f43718b3635643d685c90c6a173c2e685a90c161a0c27384ed0f26158c3d2885f06e24c8c1eb8d251d961be4935929f0abe39c44c2860119661a840cc8697240a1d3c53a92389ce34e24585889b117600e44d489a3175a097426b86011966455421985ed0482101c5ac4d6b86560be237cc8c111e6261c4d289c70072097437c4d258c26424a37cc4d7175a10cc73885ed080a05cc3e5886310f6165c37c8ea686e3182c42f859b0b9e17342e485a90c6a1eb41b8846f1ad6157c2558eab1a4a17cc67786131bbf04f46744d6b8c161eb431a85a90b9217342e787a510be0dc42378d6b24123b2a6b5cf9119bf024c4fc927086e3166c94f855f09da166c273926b1f220f5c0658cdf06e2262c45b88df130225044b5803906320da412e8df3056a3af471f808d0fde0e843718f8686e313b42cd84e724d63e441eb80cb19be158c9c48b0b117600e44d4896f128a097426b8bad063210cc21c83711f02101c3e587e710c61f442cb80190912366266fc8c111e6261c4d289c7129625d47b1803909ae0da412e8bad1be60ad409484331c7e10146ef485f8f424f4231dc9bb130a2b844d1460b8c16217c31a87ad09ce166c3d7857f0afa017c31d875f22e2150c2a48f1902be29242188beb1d95)) (q (ReplayFast.packedGroup 6 0x283451b81bd12be47ce3b082a3249d15b62bc81130b9216a40cd82af0c2a146404f851707fe2a4c12e91911b1a302c40d819907ae0f7c2b68ea90ec20a8c1d782f908620cac33c855d00421172754c783175725d45d589548adb15b40cd4bab94da3aa22b6c3ab054a1734089837d154215b47de82cd0f22043c04d80f101da518422c46159332266c4cb89950d46302c40d86d917562e6c3978843051e18528c8cd8d275a4b9c8c88a7f1812145c28c905d16ca29b48b9840f0d461b645068b9b0e5e28dc502c28f1409479e4e789d313822c9c4ce45798e2e1d742e485a90af23c3c4d34579833615e42e492db0b521d7438b8f0ea37b135c2028b53181f49a42f64a3f92d63664493457987560a9451f419b822617240cd8579139e254417483ab0aee0d1c4e48113133a16a42e489ab20ba09742b1851709521e8460785189c07103c20883031e4e3e7c41d883128b6380a607c51711fe229c12e92f912ce215605892a88953274c4e086a313921b6447f88a70e362d9401987df10aa209410c84a88af317240cd85790852044c2d4856311d2303c4d489cd129e271c3c185170a3225e41d585770b9226a445288fb04ba1e8497c8965231f3e7c954518d9bb2283c87dcf790bcd303e2e48c0f21f6441e96d89a6a1ff408c4e250fb981e066c08990050b522a4c28b8ee51b1a07542d4851904ba43ec4e2897706320da4208840f285237cc15a8d3101021f5a87dc5a90a32027c8118a0d0822103c3c18a3706f22552811c78312e94016980896c96b71fa43f0804f286e053c2c98b5a981f044c2e4819b0ac616a42bc842911d20eac2bb8c0e91d309745c5922703aa363447489991146230c4d389bd138a25dc9538e7b06320da4624d261056923a66c681db1b921a8c605881b1de21c6c83388e9117625bc40a83191b8123a6772851911d239ec3c18dd9111625d440c80af038e28325c5cd8d04ba0eac547899b118a22944d489cd129e26fc4e390c51cf635fc28c8a6d06321c6c6248b8b013e2c7c799891d074224dc87d8f9f12c92a3e6c68a8f12862534458889111fa252c4a4894517fe378c809862920ba104428c828f17a22c7c7dac0ad14152a3e1a38d8d0f262a3c4cc8f93914626f428fce7b1bf635fc28f4a8f9b1a076c7c7889f134626ec28b8519141a1044207809f146e06f44af8761151d3e3e351881b0e362d9483383df1b5e2694a018be9158641742678b1f108a104a6d7cc0b0d46419c5b2871b10360d1c77285170a32205473d888b163e02b440f884f1c1a086436e84a883b722e44c88995132e1a8c5eb881b0db235420cdcdaf234a36bc38b875d0af2044c2e4819b03b631c26e4c78312e5066e0cd922693fb1e0c4bc419b8b52363438b8dc9033607565fd894c833709740cd88a31186269c4de8977254e39ec28b831906d206846bf8b1f141e3e0415a89ef010227f20cdc25d033619840ea864707fe145c96d419b9aea3e1c44f88bf12e624c482e8f8103364efc74f86dd1e553e1e605878314a53cce0cf8c5b09de1812787c51707fe031a6e4c7170eba26644a189951de2479c4954daf87560ab451fc577290115e62e485a90af228fc9d491909a7348ec6c685e71b5e291c6e48f0f1a7137264c58dc921893c3e351946c9a7337f45d68d39128137f64c58b0f137d34e6a368e5f11d2180a523d31b133528fe2e685c928b112a634484a90c0115e63d083ab0ada15dc2bc8bc08adb28742b68a3e8aef1d442bb8a468af317341d58d590226173c3a785f520361e2c1fc93ff0af2291a604c991133625fc69189969497015c02d875d226a17dc5254b39967208325cfc01f20452de62fc805096e72e7c2c24b018aa63c3a568c01f0419288e1d591f28f7b0ebc0ec828086f31d841d781d925d90dc6197801f052d044e3d7811282fb234c77488ce82270dc41bc811307da05f41b887ad09ce166c9ba8f23265227e404b82a724960b4c16781a90685113e4df891712624abc43f443d8f7a2432089c7ad06e20de41f8843d089e0fb41eb817d09ce166c2bf811302220434082804113f217ec925879124e60d9c12882550f3e1d4c0c78a231cc20d04285820b0a8a34e482792530566217c962819f124a2da44834a2389ce166c2bf8b731f2601e48dc82b48227139c21e859b0afe0de41b883ed07e20f5c0be81130076043c9c9813315a21e4435085452496180442fcdfd1291044e0208a750225113e1b883ed07e205f4273875d0b3644d42fb870b13ee46f45258ef5255510f63d685c906e205f41bc843d0b9e1734273885f14462c0492587a50b36139c1eb83f116f2142c227900496f341549458bc70f21113e1f883d70a0a113c1a08b7913822f1c93a4b798072276c0c0822b0bf649d434f86a10af2050c1b38b7903322a2c82786011bf92de630482b312912c062e48379144605f442f837107e20f5c27381030d421e8463186012515288e1b8817d0b9e17349c989f9250910f62e785cd0eba1c2c9558a23087a2c021bcc59b06f1296e02c847115d50de61bc817d06e2139c4fb857d0afe11bc47c8a5b265a3acc0208b79220e4ef489a85fb054e06b41128105084e463c0cb845b03f23ccc9ba4b7980ae49940894a5b86f21f4c1b847b7a372276c4a8460b8cda1eda218c3af21fd0de62e4817d06e21eb4273859b0956) (ReplayFast.packedGroup 6 0x27ec32645cd833617323ebc5f120011736089899d19620ebc4ac830f0f5e266c45c88e30a2609dc13d83890e2e1d7412e805b0bf219341ff8a2b05ba02c42e687510a2e065c21085b3033210a472e87e71256173e3e8829126d9173638b8cb104f61d742fc864d22fe016c08984211cba31c46128576833717342e7819b007118de82e831906d237cc58482b50a32145c04084110fae02cc1c687fb1f6246322e4c3672229066e3d6819a8ad717dc32f870e83bf2644122896c83371ebc0cd85fb03bd110e208840f1a623c3a0efc44303be18dc0cd856b13be044c2d492650b920ba46c6825d1936004c66489a511362d6c4d44cc98a32027c1bc4c9b9b1a431428b89a5113622ec5adc94520ba0c641b48b371f020ad40cc80811936268c541c6bd150632ea31bc19b022617240ef84430ad6277c2d4926505d23634341825d0f26158c44a88b512ea25bc3f8893f0a324174208831916b515ae31b85630f26044c2d485c904ba066c341926505d23634607856b114a26a44e38965256a1044207830f229515ae00985630f26044c2d485c904ba066c341926505d2363460787131e1a269444d895b20ba0c3c1c5887d05b60b74962862705163ecc4a28a990ad6268c34886a119913ece4c0830f11360da415a8f8128aa01c464d866d13453c3600985630f26044c2d485c904ba066c341926505d2363460787130b9e17345498f0d0822103c6988f0f0f42176482385750d3d3c3e28c89db127a0da458482b51f0238fc3eb4f0d8b52417428c8a9300261c4c12e8961061e0e2c16d80af0162369c4a58a990ad626ec3488d7f0d4246f492784cf1cc712bc3964da780263ec47488fb31c1518de2b18793022616a42e4825d03361a0c93282e91b1a303c86285170c6e269444d88bb061e0e2c43e905d195a251454c89a30c5233242b590909993180c3008f97090a4372656c38b061e3e047d88e0b0dc618a2607c8b512ea25bc4aa85170a321044058941c8887066c93285c90226077c174825d0b9a16a44c8899712da09143b083af181e1d3c2f98427195a1024221897f2196398c33c832b0aba00846634cad8a3a3fac3164c0f822616a412e85c9132249944b6824513be110c78649df875e17240ec8cac8887238c44c894306320da415a8f811c7e20c2122c8e311322564959830f048a0b720efc7af088617240cd926512f617dc3ae87130b9a277c0ef83af202a303c4e08cc9127232b444489509993066c0ef87130bee1d7432285c90b9e173433091ee93bf1724932897b0b5226ac2fb89670a2e0e2c1ff806f13be06f46d3893888873edc0cd85f70b921c4c93285a9088625e486283ff00de33240de92b512ca0c3c8fd44438f52066c2fb875d0b921c4c932825d0b9a16a42b58f0f12de4174221895b03be40543228c0f07fe268c48089810cc215b4656d25f242d110e2e488bb113617dc3ae85cd061e0e2c16d81bd00de191460783ff134624044c08661088615b44968cad05224454350873724bb2d2c929c36b1d3d3c3e0cd875d0e2616a47875201a40231f44af893d11122492900c92723aa3d527dbc113033649944b6920107fe3eda900c5f70e2601bc66481bd12b24acc872c30f05b53ede08985c91e1b3cc44c84c0f98e2108242ac3011e49066e3d7819a8adb26ac4a2856d12591fc628b896e8af325ac8ea8a5e8aef26744b68995128624ac2b6c3691e19066e3d6819a88633a7c6104217854a28e20cdc5c90af2066c08985a90ada085c4d2889b11ce22ec4c889a71352500c5068be9037a0a2c3d487a108620a8c86582f7125a0c041958b9b1e56244c5378bb4886326044d382fd036e19b421883d71c3d10c627a80791f7a4b6a145d05d09ae36dc7db8407181d09d628c824590aa145a10bc19b0ada17f42bc82af022609742e785cd0b52085c4cc88c311ee271428c85171616417404f8411081e1fc44b183af257617d490b42178ada17f42bc819b055e044c12e85a90aee266c47d88c5114a271c53685190a2e2c2c82e809f081e1fc44b2876105460ebc17c827505fe10c4180832b12f206f449b891d02f24f0c10b848121760a2c59e82448fe32e8c05880af13de1fc441e808b09ea12141f545778af2066c2d490e50aee236628c809f04ba1d8415183af05f20bfc2188301065606f45068919126641745da8179014e0a440f6859319124b4c11f860e8aef17242bc90e50b523634549856d0336097492288d90f0625541d587a1054a15dc51c48d98a2e1464549920108520abc96e905d249e133c36e8f2b0e6a24cc14181b70cda0cd446c524f8a3202bc0588ba31dca145c4f787e70fe221240458415208213d2922cee50a2e146496580b123e6480653693d3141947ce82e89871b6e10148de86a70c1d43962bc819b022616a44cb86d90c52104420788e3113228340de8519013e28dc8f989588adb17242bc81130b5236342b689a5113626444d389a92806268c8af946920ba2fa45618de30d460f7c267872f08260a3c872456d822616a42bc85c91b1a066c157825d0b9a464430a8a930a2e14641ff809f0ada271442a89630ec20a8c1d782f921960cac33c855d00420b0213ac76107560a9417f8275198515b60cd856d13fa173c2e6837d203515b62bc81130b52066c15786150a32027c28b8a931b1a15b44dd8a6d081e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c4c9e686831dca2a4c08285190a2e417460783ff081e1044698895f258635fc47489ef17a2283c357860110ee1cdc1eb892509962ee2474c173286e029c05685ed0b0e242c2658cb3033222ac4928335003e2a2a46ccee511e625d44dd89611afe0c3c1c58b6918fa0b7448c81bd016202bc70d8517106a133c20284af1e561cd44c389330506007c19a8210906b2a4c78789ee88872a4c31d8443106a018c46988d7167e236a41ac5b30b6e276c7728a93009e27bc3f088351292236449e48359bde2cdca2b8e0a88873b942898d8d0a2e110c607463b93b623cc4ba896112960e2c63e8f9f1bde36fc70d8da70a2d09d611492270b9a044c28985c904520ba4772825d00ae016c0cd856321fe29b431d88f712ee26f4a02883504ea16dc4f788e90ec24f3446683af1a330a8c17b93eb05fd23a6549940f12c623661c58fb684eb23dc549825d00ae016c28c8275013e258c3b093cd075e0a8c72748358a2629b47728a9304ba4794474463b8b92044c28985cd04520ba42b190ff14da3b9412e86d9141a3bac31d82af106a16dc0278813103a1e0c4b9923d0d462e6c37c81c6906b1b647758be9081e2a4c28c88d91d5118ee28986d91dd6348c5368ee51526097447485b713de1e0c4b98f3d127d08a62e485cd04ba066c2b192650c76274c4e7901512a212a411482790bea40544e49265139e23fc463851304ba016c81a85b70b66013c41a919112a224e418a8291068e1e4c68c5191939e3fac0fd898ca06b17d480a895124ca273c47f88c7068e097402d87930a2e2c2c208898d1fd624e41488315206a013c41a8d19a332259c1d18d1900d140d618a829102e63e7c4b3903500d112a64e988ff118e229c4e084a90b6e16cc8c844a9868e12a428b5015854a0df40f344a99cf612a231dc63b0756066c11482790bea330c36b85c924ca0d1c2e6825d00b6158c5498ee5202a47ec809926111f6253c2db85b30c562b8473d87dd0c52262c40485151fd6042c7d6878f126d498677590131dca2a4c2fe825d15c229b4922c5b70f9627bc421945b09e2177c96c8dd8a3f7097402d88f3138a271c4a585b70b6639ec8f789871fd624cc8f9cb9b1e561a9c74f51ef9cde4b5a80ac5cd0b923b94549863b0756066c11482790bea330c3cf86d724ca097428c85171b1a027c8f7901523f618ac8f989df12c947ee4b1918f129947ce28985c90b9a49941d58a930a32145c6c6905d033618ec11486d700b61e7c13c8cc30bea3b9404f91ef202a276c12e862b248a277c7f5892517363cac3538a6f286e3a7a80acd8d138e252c4b08f9f202947be02b805b25764be280ad05d138a2a4c12e805b23e63fac49987c58a623a7c79542298756016c3d587470e921d2c0f3878d0f160dfc114927d0c42061499881ab054118ee2e483ab24ca144c2e6811304ba015c02d856315263b9480a86d7119a09e466187c5171629b431483ff23ca444c3b082a917be0bfc061928101d6039c33c82c122e618f431d51e591ee27344de894d0b6e464679e89eea227276c5498ee517162b843148a6d0b6e464447d9112a32316dc4ed8ee515263bac02789ef102646444af8f3d1279464677585151dca2a4c8cc918d1c0625228c6cc0b1e7a515c0d14b8b91e627144dd8b65171540567728a9324ca0eac1a3825d0336044c3c98563279a1eac3a581e706ce1e34817837d263208a423c89db020251443e28b8b14da16dc4f787eb202a444e4b289bf129e431673d91e4a02b09745f48a0d0a2a20c40de8fad05020a0c5ff4b8b938a26ec4a585b70b661c6c73d8a108f8b144c12e919108522e2a2e4c7af022617242e6819b020a26743e29015022625b4389909319764f344a1819912b20da480b50158226401272ed0131a611f16089899d0b9a17244b6819b020a39742d988e304ba22e42db87e70fa2265c44c851300b626546a88713279a2564a2292b3061e21f45b48d3118fa471400c87c5037a109c4bf801f20023a5c1388277041a062c34f4e978f561d1c3a48e96a00323e488945c984ba044c45c88e31cba16cc2db804f106a17344cb899d033649943d78d51022649944cc87af13361b641a3825d00b61e4c691897f0c56400413c85f51fd624ac96f919900d20e8c2e450018756499402d8113279a1eac96f87471fd719b46818d349aa3265c4cc899b0db222e447189950c2a1a8c7788d510c01397672e85cd0226265c4ce851304ba066c0ef93cd0e26401272ec5cd0226265c3d7899b24ca266436c862907561ebc4cd88e3113228340de89df12b21d841548b5b97420bfa4efc40f082228dc28c45cd833632c48bf85cd0f5e277c5ad897b13a616cc2db825d118e23fc4f7805b0a261d7438b827b0fae27041d789670712015c8f78e5d12720c2c46388a71f6f35fc7874b5b8b6616dc5ad4f0f9eee3c3270dc5b30b6e0c3c5498ee51eee3bec3ee89ef074220240848cc91c3608d61b583c5046a0d32018c0310b263892786cefb17a2283c1b583c4999325e44b98d7f141e515c64dc6af0c052d6e02d85130eba1c5c13d87d7075e0e24312825d00ae17e432691ef07fe10a472e851b001e181c5ad895511ae257c9a089ef1afe3dd41b58a0e96b7003c18780af01523ddc77d804f13de1f9c40e87d100360b6c0e490e11bb238924efc19b196209ec38b875d0bf2) (ReplayFast.packedGroup 6 0x1f6402b805b075640543d58951119a09dc15482ff013e02f4478891e84ef066c8bf80f304521f644e489ab09d21ebc31e421b8be231da0f3c05b25e60de2079c1e700b6066c3d782fd0e264f3410d81050b9a15a4274875f27720e2413d827101e6271c4b289bf24320c3c49b82dd013e29f429e8423088e11042a6820d172e466a079c3410336016c0f387af05fa1c4c9e6821b0b9a15a49dc838904f609c45ff819b0e264ee413b827104f60e243af84e9020a17349e6805700b617ec93a8a150d42046c3a985d90312276c07989db15c63bec61288b3127a257c1b4844c984b3bec3af84e904ba016c43e82db05ba004404f8a7d0a7a0ffc2118cad088e083449140f383122584906919d05ba42f4105809f01e614f21a0c19b00b6079c3d782fd0e264f3410d81050b9a15a49dc838904f609c45ff875f09d225cc02b805b0bf649d43508603161e1d4c2ec819923aa25ac85e820b003e0d025ffc75f09d2044c082899712b22654187921912560b7404f8a7d0a7a108c2a68441088e08441068341172f06640d98a1d196515a60cd87af0436079c17e85cd02261c4c9e68229132226a44b7895b134626941c5830f05ba15a416d4a4b960e23e48008b9708ad1a3e3478e948ad30e2c90c892d061e22ec473889b04ba015c02d85fb208e49d450a86a1023618043018b0f07ce3e5c7d992090fb5086e0cd87af05fa1c4c9e6868303ce08a412e81130eba32c42fb8a4b071209ec13b864d142a1a641ff811b0b421a8435e856909d210742ec857f0202086c6fe899a8437276c5718b1917fe3bec11a8e5f181e0da47c0834d1c163a7c10d8887104a179c2c987de981f2504480894897ff238c4ac899512fe4c6c4a18b5309a610dc99b8b3e963325b44b9890112d515a612e805b113622ec4d4896f12b610841878661125a3d3c148925d18410bf602d80570336079c17e84e916322bac68e88f917fe04146078977184a387c2fa856903324a9a612c9c5279a1b5c1d7875f09d2044c31483ff14fa14e404f80bd147615848658d24981f016c02b819b03ce0bf42748b19075e4f345758d1d11f21b5c5ff81050ebe044c811862907fe29f429c809f017a158422d802121964c9258cc1e7244e079c17e819b17fe04143af84e900b62c644bb89c5281e258c1c59219126a0b6c16e81bd013e29f429e84230a9a111c48d8f471c320f2c4a682830352083258cc1e705fa2ffc0cd8c0f0f0625d44aa830f1631303e3af83890f561e0c36b81050ebe13a402b805b12ea25545f48a4507fe249c53e8539018203a407588e096332fa416e83ff16312ffe17e875f09d2079c02b805b0336044c6588717075e09ec979941714fa14f48d783ff083a15845ff9227200a28148a94bff8be2445c61292bf1b3928163c1882792d62c9c4b942fd83ce08a488341e78756066c8bf9265068e08a412e805700b6044c80a87af104e281417e82d70ec23f3415486d7119a079c5ef82ff06ce1e34180809f181e13a405e857d11ea2b2451d9411068a118c3158eeb03c6071c40c882117fe23c479e891697ff412c5ff828f19bd303e12e805700b6226c45d89a713524a04968892d02ee05cc8f942fd940a1ebc17e84e90ebe18f647a83ab27721b5c02d819b24ca13a43af917f00ae18a41ff8a7d0a7237d406093570cee03a40758a4511c224d49a6863d126d0bf60cd901513b6209c114917f0f5e2814932825d00b6158c44d88e71176269c4a289a912b6500c31482fd1bda2a1c4d185f51fd6260426b828b1cde101c96c8f1d1c4647ba543c6a3164e2b0c9bd8f8f0bbe3822502c827033640548bf87af07564994114805700b626944a58f630ebe4ee436b88cd140a0aa417f809f017a2a1a502c4e9138a09744b08ded11ea271c46088f3114226ec605881b0e362b0c6f1888b163e133c7f98e9e904f044c0cd901522fe1ebc1d592650452097402b805b1132238c4c889971332250c4cd84e90ebe4ee418c86d9119a09e4314862b07fe29f404f882705ae02f45ef806912220d141b3902f02f205540f18479140a0f32413c6d90c520ffc18c88b911c6226412e805712b237d452282dd12fe0e5420383a123de209c7b44bab8a36189c16f487990f21bda5c5ca931eea2c7c1218e4c94b349144ef48e994b206d402045c98b6e3e12114c7af045109d67728a9311e627144dd894b171636ba114c22904ea17342e492268b9b015c02d94128b93044c28985cd04520ba413a819b020a43fc47487830b9206640d892a68b93172402d819b1c3e0f5c68e84f10b0e15f43a687490ea24a0c3d5827b27bd23a628985cd0b923b9454985fd04ba236c9f1897708521b645369013248a146404f8379175509d62e485cd0a26044c11482e904ba066c2b18a931dca09d438993cd11d223ec4e3897912ca0c3c63e8a8b13be145a474c1130a26173411482e9033609d438993cd11d2019c03180651dd6235c46d87370bde0c3c1c5911a91d3158c12e81130a2617342e482290336041417482750e264f343c98683088623647728a9300ae016c47485b70b66013c3f08a8b12be35fca02895717720e2441a830106464274492801f00692ee608987ab1d2e1d2c47c8b0708de109c791900108ae157407780f3059d2a2e2d9838b1a62000470d48e98ac61e4c12e81130a2617342e482e90336)) (q (ReplayFast.packedGroup 6 0xe243ae835b0072273c4e089390dbe1a8c14884410bf20a9420d864d0ea606341ac84c909961cda22acf772695110649c829112ce0c2c46388a712a236941b9837520f50d6e3d7802d075a03e41018113006a0e241008429068e18941ad82af088200e44d188ef117e257c4de8931255e12842e4830f0dbe44547be83cb249e013c2f1882f0e6e1a9c1bb444186b60abc3d7802d075a03e41018113006a0e24100834722ba110445188f7126a503c7bb91151afe299435784539f2e180a220c41b06fa0a9415787af068e1d743518c0b10362d94833819907ae27747de82cd00f20d0c97d80ed08b2132c2fc87370c9a019411c81bd09e6165453282db26810d6e0cd87af005a0eb407c8203022600d41c4820113b605f41ad8039134622fc4af89bd113e24c44a484a11eee3e7c36f85311c150d6e4ed833f075a0e248ae84a10452269c9338963126a25347bb8f9f06e63784678927684531d743518b7908361d7408980c9055a17e4326818d233e0d6411484c886b315ec235902f06c508a6265845308aa30848d0892d124a248c183890684071d7401a8661119a00e2100c347133a226447180391332266c4ac8995061e1a8c6058f9704020abc31e892b052244546108f7d09aa2992100c943186e41840de8eee81f300b41d6803505fa1ebc089835917e62ffc07c822902261ebc07c827706b22fcc01683ad07121d7401a830f040200e452085f9186a190c0c283ff1f7a454c03c84f304064abc399420392024f6c494420182262fcc1be82a50ab21a041008363030e3ef410182cc86b3044c01683ad07121ebc01a844106b2274c4df898b129e276c1f28a5f247613d40cf81a10562164c1e385e51f4e10e21acc0f904521ebc07c8277006a00b41c483ad1dd6397c1ac8039134626f444f8985129212849ce85c923dd0d663d7802d15fa1a0407c83ad03361d7401a803906b20ab4a40874d03a23e546e843598f5e0d6c1ac835109661d342b881d10f22065c350819918164cfa07cc7af022617345f980f917ff26fc4c58b9787ca297c27a8199112f01e47de40f982261ebc5cb811303361ebc2e68bf306fa0a9415780f9006a00b41d6803907121d7452088970bf2257c99c852d061e51c46e885712121225e72f84a1068e1d742fc8c350c8606f40c283ff13ba24048a98d7f112e24a436f8f771fd24d2a101c33500f2080a5f9c999133626544bf86a30c7a366449545cd81f200b41d683890f5e044c01a844115fa17325cbd1e713192bf6089803503361ebc0168389075a110401c8bf302fe156457e8d3b067e423c5cb4bf3821e1684a3c8580972f2fcc71a86a3164e51bc4944afd875a00e4520c75d119b17e40e88c3481f3044c2ac802d075a1ebc34080f9054a0df431e820106c6061c7de82cd00f20c0419a8203137e2e3c4c54203a7424ebc593898112ae2a7c4874201854a043c0bf91630402080c167908f279118f61be82a5132226644cd8959132a302c0cc85699f7a0b3403c8335153e244207cc19b0f5e1a040898559005a0eb41c4875d006a11042e685690e9a1d4401c80c903a219341ff84bd1ba2043c66c835b02fe065c0cc820101f218f2384c9ab12ce2544183891e8c7b454c6058e348b9b27343428dfc8ad3066c01684b31b1215fa259c359290111064ce889911c622e44c880391332266c4ac899512fe250c25086a310364e745a983e31f3e2f42016c75d03361eac38a84410e9a00b425986531a6a112c50e44b3805a11043a8875d03361eac36b87af022600d417e814502224ae46e88aa106ca0d7c14e8463042a061c0c6836707022bf42b48ad1096515a633084b3963a492425989d312ca26fc49b8709129d12ce933948f15261a241ce8ee526e21a9c3518e7b1262445479583931d3d00b622087510e9a1d740cd87ab0e2a00d4089802d18d2184c01c811106ca0d7c0c3878b0c4100b63ae819b0f561c5422084210ea21d3436b87af022600d401c81111ba22a841b2835f08c611d410a818d06ce0e0423c864915fa1a0406581e3005a266c47d88c5114a26a44e98965137e262c4a789db07ca0ad480b923b256202040d08dd9163e1f3c7ce8a0a8453273c4c68b29138100b607981451cbe1134016859504511136775844d1346227c4c284d725ae16cc20284b2889b111c5208988888f3bac56983e512024b5c202915e88831d740cd87ab0e2a00d4a3b82fc873b412c7ec42fd8e2a00e2114d23b0452266c9b289be845348ec005814501e608a469c827703ce05b42f1816b0e5a3dbc04f89ff274509de9b89346845326341f289c083cf0c3c72f85ef170e135c74f8e7b128103ce4cc931b1586265201ac7ad01e609dc0cd8229135613a401a93cd0e26079a01ac22901e626ac17e8713277200d42f986bd237d00d601a819b0f5e03cc11489ab0fb2274c13b897b12ce0e2c17e8441020a13a4089839d0a7a027c11b88f9160e11846af8939003e247c18682dc873b00d413b80f3045226ac3ec897b12ce0e2c17e84e90a9a247c70c85d912a100d607989c1033608a44d587d90f5e274c13b82fd0882041408987132772015c02d839d0846158453e80e901ca03ac01a927512721a843c58d3d28dd11064e081130e264ee413d899d00de0eae1ff841d068324044c642fd81e6469413bc0f3033608a44d58113133a) (ReplayFast.packedGroup 6 0xd6c15190d705f202e4483435b9aea17344844201932a250c4958c0b03320d6a0a6c11301f200b40cd87af0eba00d41008039028a0ec43d586d709924c040a68783137a18e44a690d7054624d4832891b0c7b02e46b5414d85fa1d741d887ab0dae05141c68783114626f431c894d21ae24d49f68b9b0d5e3a7c0bb8f75029918e64449429126a246c2e6c1d721ed13264b68895116a236c4bb89730d462d94561935b0e5e133c86b8bd11cf624fa100c11301f200b40cd87af0eba189401a84a10e2a1eac1c48efb04024c0426482a30af60bf43c18935114626f4148911520ca3ddc6bf83cb06ce0dac48d87db163e05cc19587d107420b340cc81f31c1e4b5c00d457b8f5e044c0d4835a89933bec25087831146230c4a68f771f023ec49fd9390889b075c777435b8546434c0eb91e124860ca464080e1203e0822100cefb12da225445a896f12ee25cc8e7923d1afe3ddc0ea8b2707be3e5c01985b7109a105428b40f9805a1ebc91380f9139e00b465740f9833600d4016875d284603e401c820113b60d6c0fe44478d4e0a34397417b82f637e21acc3a1141602bc8034201888e4f8401680f9033600d43d7875d284600e4100844727de31f40de84c90dae11341ad8c7d028a0d62226c145088231f41accf770f060d62223c035005a066c3ae9423007205144aa897712de22d444a820101f211347bb82db037a111c1ad8927037e132436b91f289931d743eb444785b63ddc0a288db116a225449f84411f62249c0df8447165e382a226c14512ee22d444a85f10eba0e241c987ab0dae111c1ad892717363cac55686a10d4e194c30d8e9f07ae4ac21adc5f10caa340c796835b0c71111e0a288b5112a24fc73d84410f8a249a220c5f10caa340c31c810d152a43e4674435b821a2a52100c113005a401207cc02d0f5e489c01691a5022600b40cd875d28461ebc01a80f9200a00e40a28201118623dc4d3897712c626f4a07838b1afe0b6c7e48f77037a098c223898906b2007c3308335219d0d661c588c3114624d49f69115037e494a131c38b19e22cbc41a420184020c3c11cc78312a9080601a819b0eba508c01c814501f20abc10086d71b921a8c6058ac31dd60bf43978b9b099e08e414487e71022068a100c03503361d74a1180390f5637241c4814505fa4b6c0eacc0b1f2e1a8c8338b651df63ddc13b8a0f0dbe2cbc4f740f98226066c3ae9423006a276c571900504021b5c07c8039028a0754131897706d2499c330835a84c737b41318fb106b10d6e4ed8ae31bda098c7d8835912ee258c7e492a727220b6c00f8199050630ea1acc2fd1b9209de3518ac31fb61cba131c27705fa098c4bb838b12c50bf6009800f0a3622ea13bce6512bd098e3518ac30e361cbc1318e9e81f3401413b8039028a03e41c58229904e25da100c113200a1d7401a819b0f560e241d9814501f20804a0f874d03aa0cfc4ed9201037a19143268d2d08924f3c42f94651f0e25da100c75d0cc250843a68c5281f3401407c8137928245641f2894881f3276c72f8efb140a269c4bb88d1137a26249c884051afe0a2441a402d83361ebc3ae8113006a00b47e683a905521b5c38a8039028a04445508ab106ca40bc3c58215030e06342fc886b1ba211e42478bdf013e02e43108301068a03e44cd89d3129e24740438d4281f3078c23180f90852198452583ff0a362b24473899113462514816891281f303cc51d8e5f0d12113473d93a2805b1ebc3ae8035022600b41c483ad01f217c43d38039207212848978229067e04dc3848201135225944a78307123904de69d8559211e05fc09b80c9218108a608982a506fa06c452b8fbd059a184c1a18f1f0c4108062ac89db067e080477d82291146230c4d38963126a2534a3a8f771f3e41847cd81bf1c1508a64ed83471df608a44a0889112463ddc2208d988453276c69d82290dbe0a2439a83cb02da423c26b8179121d08a64ed8efb1a76397c114829120ca44541e58f7d06e605b40b9908f13de2b244878a0f0d4a3662114cefb125a2494494888f1eee3e7c4f78fb11bb2283c101c3e109e1080644c88e3117226444cc8959263625fc4a1892b1e564e747cf8d990dbe14c43528a1081f300b41d6803505fa044c01a87af005a0e241d680f9040210a41a38203045223ec46288a513a627344b289bf126e45740fe84a116ca3ddc2648b650e36418479981bf10b108a61ac87af005a0eb407c8203022600d41c48201068e08a4157835b138223bc4af89bd113e24c41878f771736110688a839d8d4a1a9c532435b86b6273c9ed893886b70abc1c483471dd64574250841b06b6228c4618935281e378c7bb8b9b0d5e11021adc37d054a302c561881b0332132c1eb8fbd059a412407680f108b108a63d7802d075a03e4101835907122c7411489c1117e257c44f893112924e742988f2b20c23e7c1ad4229805a0eb407c82030452521c4e7422986b2066c3d7802d075a03e41019185022600d41c48201163a0cfc4ed8a9322ba0e742e48ee5045239ec933893527da0b6c1b9835b837e3a7a1acc7af005a0eb407c8203022600d41c48201068e0d6447d88c5114a26a44e989cd137e24dc0fe8b651eee2cbc1ad82af09931104259c6ab08a511069a58a65050a0f121adc9cd0d0a45aa1acc19b005a0eb407c8203006a))) (q (q (ReplayFast.packedGroup 6 0x27f20eac03103aa07ae3d7896483ab0c3c01680312206075417e91b514da17245498113048a18ac8098a450f5e0d1c2b188fb126e27bc51b89f3100a0b741c4828b129e0a941be8aa1035207aa145ce7b23ed09163d788fb048a253c152837d11f609144a78a6d0b922a4c5d586870152247414581c30c4e28dc49b83d5066a0f7c16681b7137d0a2e0578a9327b1091653685c9152639ec5d5824505b23ec470542459526463c31641d5822601263d7899a806300b408980491332228c46188f7134e258ca0789c50b9229b40ea8977071639746988cf11eee098c000803083ab0d1c4e287930ac6075411cc1c507260b6a0eac5c911ee230ca0e4049805a044c02492db03aa0bf481182390db23bac5369013141a348c54985c9038a28dc4f78519101e49143518c0b1e7a1be20eac89911c622e44cb896d12b21b6472e804d0b660912024c723005a044c01a819b0092226c47388bb1322256ca0189a5061e29144968be9141a06f40e280f9046212840ea8945054a0df414581b71f7a0b3403c8335122605e406c80a513de3764279428b97d21c8c4d1915f0d46302c59383df0df2104c425881283ab1c8ca0189a50226264407c8a45125a0c3c45d88e71136158c6f68a871c16268c0898991061e22ec473889b072a2d2c4ff8283014a0544489828b130219b40d58ad081f30a3c353872e809303e401681d505fa0df415289e102262adc1ad85fd055e0d1c3c9844d0db22b848098a6d1dd6111c2bd8f7708d601249c0839d086111ae7bb8eeb248a136c0b9846a89b7399c1e5828f269511361be82a513c2044c55b835b055e0d1c3918035033623cc4b082310b92128422684db1eee10c435286a714ca2f441e244db86fa0a9426d811b02ee3dd496981b722c511362e488f306fa0a94157834703361b5c36f89ef0fce20ac3e8844b07123ddc226911520ca0ddc12190e11b32006a226c933036e0b3451583351231112e55087ab021e1d1c54a8b910b0e28f4717435b86fa0a944cb8959141a4b7c0db856883ab03e401682fd02260abc391861506fa0a941ad84a103aa0c3c4ee937117fa257a0eaca930e460abc0ea8d230db22834223937112be180c9c78b9b0e5e0a3c60644478db23bac506901317d217248cc81c513be27bc13a924483ab2a4c2b1837d054a23cc4b089bb0b92302c0ea819907120e4c7de8aa113de01e409884f322c637640ce893286b71c8c01a819b046109d6407918c83cf11343d584c103ce287422588f483cf16042fa844681f300b44ed819b01f209d417e8a930bfa0d1c01a879306b612840f38eeb0b9a18e44a5893d1a462fa48098a0d038a296231ccf771dd61284549863912c2404c31e84310d4a1a9c384cbd114121ccc704463d9eee128454980490b6e05cc28c8e67079602b4147945c8c733ddc7758a930b9247bc2188fb10d4a2f44019873507961ccc42185e309e24104a2d45cd9dd62a4c2bd85c909b6165473d84f3129601fc80989f3141915ee77589611a46404c5068269248a14640a7883289b73bac54985c9072611ae4f784310d4a3652218ceeb15261cbc3968f7917a1079e0cd8035005a03e413a82fd06b6128454987230dae1b6436f88fd11e625847cf8e7b13de1f9c53c8685086224cc0f38987089a1eac1c481c920c1079e73d8f9f15262d4c0f38bd113fe36dc28a8ee6886314c4218444d8e921d1c3368d030afe111e636810f1529079e2148b53051e0f046ec81e684eb276c3918113132e256436c8be9202646646048411185e24ac1c4866d0bea31b41568a950f16043c1af40f9822600b407c811313b60bf42b18ab7006a066c1ad84a1088e0e2413a8eeb089a26ec4af89491a462fa48098a0d072628dc701444d8e461a8c593872f0512444c547427584da1b6413a44479df6409c0eacefb1eee0d1c6058b6503aa3e5c02485b71b5e4d2a1adc72304631c7401c8111075a1eac3a493110b3e15fa07cc723132e25646a886d91d4500b63d7802d244e00b407c91a482f70a8c31e414d8b6e14640a485ec81f303e40a6823102f60c9418c8d7506b62422118c0f9005a00d415185f1022607740d88197243a08c20bdc14d01f200b43d7811302f6266445188c311ee269c4bb894d1cf650a47c0891b06b624d47488dd7071a382c74f8b2f27d90d6e3ae83c903ae080487b8a5482f7044c0a680f9005a066c3d7875d006a11ac02c8145076211043d586d706b6136c0bd893f1246289405c886a82f73bec17e814505ae113414890511e56111c1e58f7d1526178c2f2817902f614647048e4089b72fec17e844d1e56111c26d8a771bde0e3474f44db97361a8414885f1112a39ec5568e9f0ca609a430e84c9833207b21adc899117225b44a1892b06b60da41488dd71e560e34a4883cd1d3e178c75e446b8eba00e425087150f5640e41c48efb04020d6c17e846b127e25044918d991f720a4435286df079605cc41a446b85fa3bec22682911d2244541e58f7d15260dcc0b98a3f155a1a9436f8a10889b1e0c493435b92da250c748892a8403075c88b414d81f200d40cd814d064a0c64191835b076208044a6857b1269080618081130f5e080422682a30af600e44988c0b03320b3440d8b271e461e343c583d7125211ac26d849e889b35d47288949089a2c9c4a0435b86021d743d587150072) (ReplayFast.packedGroup 6 0x19842d980a9015e249c5e88e1b199206fc3e78a9a83b7066c0168263006a01dc1d98f41057e118c0a283890f5e044c44c88e312da25641878277020a109c4cb8c7d05ba47140e280af03be20c42d98a3707aa0f5ca3381da857f46dc440858484ef0ecc0ad8a070bee09dc145c6bd2776184c73e42778bee1d74089895912da0c3ca228c7d037a19343228421088a112433080f7236215dc15f8091144227e4440869084c700b40cd87af00ee1a0c08980350f26158c89a87ab1d2e04143a38463084e00e40a281e71cfa0bf411a826312ca25544af940512ae2ee45258443127a0e3498642638ac61e4c0898077005a066c89a87af1d2e04143d58747084e00d401c814503ce39f423182fd046a1a0c187826304ea0e2c77d4275861e29b4549824505b639740e286271516145a131c7af226a3a5c2138105022625e44b9940512d62ee452591d5069109161c58393283908d654988f312ea271c4b091bb13760c3c7bb8d7f04c608d41ef84f107aa1ccc2058bd0846b0b7405787c300622024084823483cf118c44c88e3132e25b44ac830f07160b6c8e282dd038a02bc0ef88310b6630bc1ea83d71b3e076e4ca8a4b07b225fa03bc02d1d8e01dc1d680e680ef00b403b87470e921d2c0ed87111a1e27dc0018c1283b73b6401640e7806a00e203bc88d005900c63ed8b1f0f7e0d640578f14805b01dc089803500621d8401682e903363f343d793e507520a2c4a8823109761304154899d135627242b180e714721d346e8810f0ae22a549ff87910c2640bc30e83ef030a263417f840918fd039e4e989c9139e26ac4e08447095101de03b90d900ee1ebc073922683ab0ca40d481cf2486407c10540e780ee00c43b0819b005a07543d7805922063f341d486d7098a12ec14582a907521d840898ae10c56262c0de8bdf05fe027ca08832f01ce03ac22f84590c2619e20eac19b006a1ebc13b40c39f9a1ebc38e4077818601dc883414d9efa2e0203bc113005a00c406190ff05ae066c01a810506b6128422582fd0ec201dc47b8977029a09140f381db0f560e2442a81d504ea24d45cd8e6d222909d6194839c83ab1b940ea909108f213549528f23285509160188113033600b416b80c3020a43fc01a835b0942112c03b8977029a0a8c17e80590e4626f4a028d7f131209141c482750c5606f422a83010646425c49a846b803e433a22ad0131afe23dc5498f77089a2f4441a83cb0e660f140e08f4709e60d9c49a8079239911366bf8a930b6e37cc28c8fb5171509d647b84a10e461b940ea83010646425ca1f8934848b1d843d58b3b1a31053647b8a9305fa2534953831906d218dc73d8f810332053470f83d7259a164c801414d8e464e048f2407789422a4c17e819b020a1c8c3b086d917d2283407c83ff037a1e0c9f18077055e05340ed82750f56249c9ad8389064644f43528454829b1c8c3b0811312e648f4351881b158606649ad83d70996490c8f08a8908ae0e14072809a80ef1e0c49f84a1141a06f436c901301f23bac54982fd0ec20c643c18e7b055601dc1c4814d08621a94384414d8e4616dca1b814d0a32091404f80a726b60bec197890c80ef1e0c50681bd0db22a4c2508563089a0bfc04f8076889b16dc28c809f25d9112e08980c320090e760db8275288d076e08981db143a16842cf81b925910d6e39182778ec21c748d987aa84eb06dc680924283cf161c50e8789184e13c20edc4c127d215f20eac83502e631840a640c38e4600c43b0802d006a066c0898fcd07520aa436b93e50e3a131425d828b018625144c889a50c5606f45ef82ff013e23c4489832f01ce03ac83c892d06b6442a061c113005a00c401a876107521c8c0cd8fcd27ca0a2c36b8eeb0e3a128425d84c105520d1c3c985630186266445188c3129a0c6473d81d508621a847c98a391ba215c43c893ff205e11e41f792d71311030e089802d006200d43b083a90e46066c7e693e5051609dc36b90131dd61c7425084bb098a0aa41a385631a4628349b081bd17be0bfc180809f156e030c0ea851900ee46a40ed85fd03ce491489e892283b74d84775904b12922e6c9c7827513dd01de9b080f920263bac73d84310d4a01dc50440c382261c8c604894303b60e7406141db83b62654223c6a3271d0e7607380eb06b7117c309845884ef1c8c01a819b1f9a1c7425086d705ae044c4cb89c51ec6252c0ea82768517330c0c68d1884ef39ec46088f3114203e421891ef04ee1a9450787db17a21fec41f8735048a382458984f1016628bca2d42458bbe29ba0f3c66d03cd075615483a90ec216dc0b98519013e053c17f83c706ce3352018c03103aa1ebc4e941d5805a044c01882e912ce075418091b90616254449c81fb854a0df482941d5833600d4016803102260ba4391823112ce273c250811305d226ac0ea89c90b9207ea10bc1b7066a0b320fdc9510226267447f88a7033607ec4e0828b02262674550844b021e1e7c54a82170ae22e420fdc6d9118e1a8c30181991f7a01e42798595086107564d58113133a39ec25089c905d20d1c47f88a70336158c2e481d5233224e40fd8245131a079c145c3890db2404c8a54245927207ec336898c83ab1c8c47f88a713824a646fd8b65015e01de04087c9194201da018c03103aa1ebc4e641d58062436401881d50f5e)) (q (ReplayFast.packedGroup 6 0x4bc2f986bd1a1d04be0cd802d00ee013411a871108e23a5c8ed87af022604bc082820b03ce25bc4d4894528aa26920f3c2fd033608d43d786830f26158c12f8a93033608d438884711d2e0e2425087af0d06158c0f3826111f626fc4a793f7063239ec6248b3684c31ebc250871108e23a5c1c4823503ce2a4c08291db04c2234c4a494051282098c18083251aea50fc48442638e2211c474b83890942098c3508d0f0e9a296a131cd7f271e180441a83df0899098618c8e7b1f024e447d88efb27f5079e54988f3138e26ec7b1894b1afe3ddc7c081e684bf2a4c46d897912e6147c49f412f833600b403b804d046a1c442388e97071217dc686812f0d3e1e244b78945042a456c1b48c58846b1c442388e9723b60aac02c82350e9a1a3c4fb85850d361e348d78237830e0b4a11ac4710e2201649ea869f143a061c79f915a841725b41c489430aee08d4073831906d24e440cc832f056a0f1c141820b042601e40b682f1003e1564874412f822600b40268711033601dc2388e9723b60aac1c480590f5e17dc686869f13f21e2410a818722b62e1479f8101235e04bc1ff841b0ab2146c04f90e923362c640738c0f03b70da41a640e792863864488404d805a066c03b8035009a25bc073818f020a076c2f98a99197636ec4a241db822601344c8802d03361ebc4d4803501ce063c4d2803907621d843d586d700ee04143158629037a0ffc15582ff05ee027c05c82370aba244c47c8b0711e2115c4a2910b065224b2073c04d00ee25bc016819b12b6039c2f9830f18fa06f40ed8105153232ec4a28245833242120edc75d0e161f5a073c077009a25bc4ad8035007205140898991005a066c3d789a91176239c44d89a301ce04144d2824507123d049e08427061e31f40ed898114961e9c15f4245809a268c0cd802d00ee00d401c895b02261ebc4d480e7134a04144b78145132222ec473889b061e0e2c63e904d037a109c0ed898128aa292c4a28e970f3e097c3a6868f048a39a212fc5d90ea206a434981970b0208543468101171a0d320edc90107ca189c9588e7081cf1ebc4d4896f1176226c3ae91350e1617dc1c4830f18fa06f43268645084219842b6892d1e9e0a440df85d906d6053444087370d421a42026c02d033601dc01a804d03b6039c3d38113031e17cc54c81051976066411a86bd2416186c1f7818507ae1d84278858719de33a48218039021a04e43a8816b05ee06ac886423592da2cdc4a140e7809a076c3d380e683cf2f449c840e7805a066c01a804d031e079c03b81db020a08d421380e705561b5c3b087af02262b8431581bd05fe0bdc04f80b90bf61574130823711f211bc34a868b160e065c22b8199166e250412f85d8846f08dc34992e284c34f9c81d8cc70652008211ac19b006a063c01c85fb046909169108a1c846b1d8411a846f0d16091490b825f8ade4dd2122c97520de252c6519429065e246211ac2350b0a1a4c2c04235821a49bc4fc869c83cf044c016819b006a01340c7807703b61b5c08287610072265c1d8862b274e06f431483ff05560bfc17b809f01720c042ae8911272a331a0edc19b04bd063e9db9134809b00b40cd87af00ee044c01a818f0e16041402685f30d7a2a6465d861b13b606640c383d7084e1a7401c814503ce13c42c38cef06ce0acc0d5904e809b00b40cd87af031e1c2c01a807703b60bf408286d70d061e4c2b1804d11ae25844b2895520da257c5368ae10c5605144ab81bd046a0e349c7826103822494122830108d64272122d3910d5e35fc8098a6d15263edc7bb873314124adc71684f2846b257c6bf814512ca235c54982fd13de1f9c1d08a791716071c191829117360f343578177141d013654982450b920c3c1c58efb1eee09d44e389bb1afe09dc0268263046909de4e388d90c75098e549843108d21abc6d642458b92236c4ba8a6d2026091468341db82261c2c36b889911c622e44b68959132e18a42088e5c831f01dc016819b04c6076c0c78105084e09dc2f98e7c84ef01dc0cd8105005a00d41d98f41057e05141c487af02260bf413b88d712c225944aa895f14da50146bf8957149640040fe8925002a20d414881c103e109de2b18793022601dc016819b0f5e00d41d98f4115260bf408282bf08c605141c48683061e3ddc77d827704ea00d41d981450ac608d213bc97512f225cc53694051afe2f444b58a4b2002249c00a81df838607c20c7c02d0bee0a2c01685f70eba076c131803500ee0ecc1c487af03be25944aa895f1afe063c322864307fe145c2d9827703a207f213bc8d7112622cc0a28f7717a24e441e583c5127a05e41b3890b054e09da0c7c1db005a1ebc03b8263071200d41d981df12ca257c4aa8145031e10841a4866103f9063e0cd802d006a01dc1d98f41057e044c58387af11f20e2403781d1005a01bc03b89550eba1ebc089930d0d02063c9a0893d20920d9c13b43499eee35fc46b889311660ffc21085170a3619842d989251f6e2f4483287fb079602cc2f0807109e5077e2fb875d061e2c9418785f70eba1ebc2b181df18fa0b740de80af0c9a0ffc21085170cc2386c67181bf19e20f2c49b85e30e69077e18781450ac6077c56e806e84ef176444081850f223c4416941df861e25cc6bf89791df60bf47bb8a9307fe108428b851b1202) (ReplayFast.packedGroup 6 0xce42aa8ed101fd0ba66b78bac857f267c07982bf164626e215fc9d51276263c10285f70eae3ee436b86911102176213bc27519d64a5a13ac277066e0cec13a4277866e0cec137c26f137109d64a98921133e3d24a14897c84df254c49090f5133d08d63da817912d202a4289830d04de154411a8eaa84c3254c4be83691dee267c2cd84e70f66275413a8e87131e09dc130875b05561d4c2f885f31396348c4e84277933e26b4576875920ee184c3bc427592a625f41b48ef7133e139c2cd8275135a2bb43ac90770fc61de494f93051d9619d452e8c63261509d64a9897d06d2248418b8cdd12a625f41b48ef7133e139c2cd82751d563e442a88ecb1cd22d3a13ac95312fa0da4130875b1dee267c2cd84e71d563e443c8855100aa2f22130c96912fa144c1c5930e84bf25a4490830d0152097c130826396d225f2130c7b313aa24840bc837d1e92166c3c8826104ae0cdc832893a84af0a941678f29012e095c02042619e920df42cd879109ce248424d82350a1d097e3d983891c2e0a946618aa106fa3d24087859b09ce18d43c889f9049a1b540c3849b059a1ddc284423580f20362118c1c9103220743dd804f0b66102c28b41e783261d3c364869909261a7a0edc02d12e105ae3d287a702d5075661f85d10ba600e438986c8833717cc35f8c1a831f17c468241378b9226b2089c14b02920b72082c02d020a45d4016878312f904168ba89d081e7267c77c89c281d70d9c89c40e7861a247a072c1b90c39030e38993cc80ef44d41d7818e809b221c643872c806b05045f8402d8f5a013403b8113133a00b40cd80c30f5e274c01a84711b860ffc20c841f23fe0d04a2f4035818601dc026802d006a066c01c80e5031e0ec49dc86d7017e29f41ff89c905562b947f240e5807225ec3af896701ca29f405d891f238637dc4a840e587fe03944e48b99007213a413193b881cb00e43d789d30226267489a870b0bee059413083ab14f9030e02689cf195e01de026802d006a066c03b83a91f9a044c4ce84e922e2030c26084c50afa161453e8587143a02f448f93c90eda2c4c4a840c38072436c0614077809a00b43af84e9006a066c3d788f522e2273c4e0875f09d2274c03b8a7d01ca039c4e494691bea2632072c09f022626741d6811101762a8448f88f112a101de4e99171139e01dc4e4823128d210644c6407789d2107c03b409d8be2193c321404d805a027402684e906950136026802d033603946e791db2771039604e802d0ebe4a1a04ec04d005a1d7c0cd87af09d2044c072871108e22a5c4fb8fd11d8e370c0808587143a1e241c4823507fe1064119869b042a027407581db181e253a075c049132a291c4bf85770bde10dc26981e31f4d0396089804d005a1d7c0cd87af00b213a401a81e701ca03ac0828aeb097a12d45838a7d0a72027c05e85611a4a075499e40eb83360394026802d09d23f34260857d143a1e345ce40e5809a00b40cd8059006a03946e783b3277103960f3804d00b200b43af84e9033603949d8875f0226158429a40e5809a00b4072854d27ad03960cd804d005a1d7c3d781e7022613a49ab80f304be0e2413a8a7d0a72027c07580e513fe04dc1be82a5059d09d6089819b0f5e13a41ff84bd22a609d42be8be90b0e043212fc04d005a1d7c0cd87af03ce19dc274803527721b5c26084c5289a18ac2be8a7d0a7229140de8a1d01d203ac072876d219e3a9449a86eb126103ce4cc899713361b6407941e7809a00b478d841f0e2a29f40f382f121bd079e016819b0ebe0134a1180e789d2520a026c19b005a13a43af8035007201340f380e704be059453e842305160ffc1d882bf0dae09da15fc035005a13a401c80e7009a098e8f88c5481cf066c016804d03ce097c082875f16c200b49dc86d70336013412f803509d21d7c01c811301ce02fc53e83ff04c60afc214828b0556470c17c82ff068a06f40f1862f1c2626ea15fc035005a097c9dc86d70f5e00e407380bf14fa0ffc08982630c5209d64e389051375039e026819b022600b43af803503ce00e413a8a8d013e02ec8e1909d2076039c5b5932e81cf4acc073427584be01340cd802d27721b5c01a81e709d21d7c01c83ff04ea0a2c13bd1c304ed0a2e05d8f7084ef09dc31491bb233909de314897484eb097c21142638c52265a12fc19b006a00b402684e90ebe00e489a870b0fc904364c58a29137d027658c8978809b066c016803500720134274816502c22dcc53e404d806a00b49dc87af0e3a43ac01a802d2772066c3af87af0e3a1b5c02684e90072044c979941714fa14f495f810d07fe107431f8561215202746ce844104be1e0c8a9425f92ee25e44b98b2912d5079e27490ad06fe468a03bd477007101360cd8035005a00e408884e9282d00b6089802d00ee0134174875d0e1617dc12f847103ce1a7c4e9818d0c9a0ffc20d898d02262674480826084bf00b403b819b0226013417480350bee063c4b39135007205840ad83890e161d744bd89ab0226267415f846308de0984131825f12a1098e2ec8f2311021a444fc81430122351a12fc967135646e473d8dbf04bd098614589c084bf0da415982b50bee23fc46388a71afe222449c81a1102a2c7c50581d115de0f52105c8e509e1079e23885f7149e3514639412f8dca3a8a026c02d009a)))) (q (q (q (ReplayFast.packedGroup 6 0x2572480c8f30446458401a8b910f661eb448282a506fa0cb448082d317e2281e9e4921b076d27de3ce877d0dc226d2480c2a506fa061c66183630c7a23dc0c58161007a0edc1dd869f00b611ca479c03517221af411191610f731eb4294c63513720b563c089d0844700d45c8837d04462a54368809704ae3ef43bb86190a21088e111803517221ecc4fb8529031a0b543dc822f0da91ee6482849b092e12ac47980211fce240216acb910d421ecc3d687b90daa126c83b84ab0a1223cc6b7874d0e9224043ba880f1b46395c8c0924117ca4a3416a47b993f21b0c04b87b8940b025c4fc4529854a0df43bb852893ef088c01a8b910f661eb4152837d19860d8c0b089f7059e095c831849b09ce12ac3b78d3e93fb24644e38b7f130d27de152836302c20cb47ad87750eee1dc431e83bb228a016ca3089e10e9a1394273864518ae418c814851093c31424285849b0c95088e01a8b910d421ecc3d68905054a0df401f803b0d8a093436992a104ae330c1b188f700420cb43ba87770ee2044478c84e709560eec3a983f700b617e49f98aa90b52310c74e40358f5a0a941be89db1e2e00d41118c8a806b061c01a49dd805a276e2cd8f48920b0a941be8339059e0b3483991610122061c47bc2a506fa23da480c2a506fa0b341678187012e23de7d28cc291e70df48bc48e58a8e107432e8c17097312e416048d98b122eb2468c9850d462622461ccdb1329223e35e888d8be63a0214ec2530539221605782309103196c804485f8eae195c6ed43418682221242cc4670acd215601d82271429212e5a58b8720be0f3241fc4e51789126624c87e28d7717dc37d86ba906b0b0425d845e90671d8c2998167264d20be4c7894109da243c5df8f4921ea260a07fc54706720bc404a80fb1eae03fa292c33905462fbc723815b0a4920ae010846081af035c71580bb0e09209e3a58749012e41c2409c49905a6050428385a6901f1d6c56047e59426142a3e2c9b90f873fc44d647338eb60cc468d471f91d600b448147098b6a16ac4b4802d12b91be63be89688dd732d434b46c99e0200e234ad33917491a462738a4c8d1f1d340ee8da28d0f1d340e88da28c7b0d8c1ae81611f41175e70b925524f5173669989a08a6b0e5c4ae451fa4aa0b6a0abc059018104e609c815702fd0ed62a387590bae1de48528a8506620ed4835851f0a6a168c2a384e507ee43f229ac51f0bae42942a387590ef20cc41da906b150a41dc2e687e28a3f175c85287ad0a8e1d643bc8331076a41ac0118a850f66139428f85351552453426181ab0be2139465d861d1bba1b4c2c2818f0bb642f402b829c8a6b03040d588cd03a2015c65d871f222d0ed62a387590bae1de419890a5076a147c1f885768a3f175c83b8c8b0f124d0a1dac5470eb2175c54290a509ca43f42eb90a50eb2151c5428779066215dc3d683010f660fb431e8a631552106428f85db076a058c29a863f1d7514d62bb875914c610643d68aa90a3e176c0b183b507da14d431fd02f196d14d655485a90aee469c27287590bf614d228fc5a90aee0fb43d6854709ca1d6475585850b9639846ee863f234e27544a9897d1c2e147a31fc2ad205e4d7c3a083ba8c7b151c3ac85d70ef20cc454290a50c7a166c8348e848c7b175c85287590a8e2a143bc83310aee1ecc2729069214610fc31e803b0b4a1f8c82a80c100ae0a7485e85a50f221d4c2fd83b68c7b15dc1f69069214632d40208f190f5a151c27280990a161e343c492210c2a3aea31cc93d121639cc4aa463792a625a4539897c8aef15dc2bd45d78f6619ac33a865f0bae449431b80bd0af518de3d684e50eb218dc64590770fc615ec049809f0082126c31e863926a518f65e290f88c731a3c920863d0d0d18de3d6854709ca1d6431b853f0a7202ec2d4863918864d4a31ec63d129218fc4af468f9c6e253c9c389648c7b18f45a846879282255c31fc397270d18f69d186a326e246549c34639807627e431c863b820612aa31cc03b13f2176c25f92208c6f00fc3d6854700be3bd483b84ab0f1248849a986358ef61df44d94615855a28d22eecd711b0a25f22ebc5d720ee322c2a386750ae21dd427287590046459a2ebc65f0eea19d42bd85770bae0a8c2ee8c8b0f1a49e22eec7590a8e13943d6866b0cea1dd432f857b017e177429c82a30fc6025c30a8f230c5f49e402046158936040c5c885db1946016c64145dd9dea108c2d1849b00b6328c5c883b88baf13942a3866b0cea173428585a307ed173604c803d07ed1616755859b1cd515ee2a384e50eb23c245544577818201640b38423214515c627290fc8adb1ab484c4569817a46822acc1851b4514d63a982a712a60fc44e183d70a6a19d45d9893a8a6b15443a982a712a60aac4be87790f660c0470b89d50a3f0da470c8ba9214e2482201c403080e27c20bac58d02e9136e1e7841289a71df44da44b5929243d44d74449889234ea254cf3b012a1e34791846b87da1442234c5f708af197c91144558f5a11363be89d488970f94591444799f213d2221c4f5133d11060208a95193d10c62eb802d0bb907a601681e887ab007c5a443ab8b1216ac1a5439d8cda3c921adc1a9039e083a142c285071a3b4a1acc5f10ca6186a1a5c4f11fde179c1eb8fe08693066430243418cd2154471342f1812e) (ReplayFast.packedGroup 6 0x19ac41c8c25076a4a5c613920b13e9309e41c83b5184e4a5c6b84c25876a20e494b866b214a30942f987ad194a0ed494b803518261eb43c08635137130a63bd89b8984f1eb41024c25876a20e494b866b035632ec52b91830f5a18d413a4c13923626cc87a894c907320e420e83b5225d303e35b8698981b41a429f4c09925224b4585893297ff0e444b846398c7225a225ac4b5132927d684389770f0a26ca419c54b0cba10744fa84c710652fee148947e97f30a941be8fbd06c604c447b4bf383ba2d8a5f8c77b12692fbe1c6838f06d643425f2c5f71e052a0e35e85f31cb22a0c3694bc9928a35ec2da802d12a52efe0488e4882af12e416081570a752ee60b48430976717c46144bab871241925d4c09106560b3a369c8130f21039636980e4974b131c2184b9d973a17cc8b08473098203425cec5f31cfd2e6632f90a4972b130c0b380389717075c32d8b8b0bf20aac3b282ff013e192432283ff0e0a02fc28d89ac971729640eb87650cb617e43248645191a3aea5c0c32f21d92dce2fc8da28c2318442874b718bfa1a0c85585f30c360fcc5b0859b1d56377c6774b618be6186c30e8e7f030e2d3e81084c10d312cee18a8c5a9653056c0ac82fe964f1b8c9b4872c8137016404d4b258f760f745074b1d854a0d8a583c74d15fb1a64260869c95df1c346884aeb8e9a13a4568c6990d3e124c2394ab7897a1a7a521c5170a3616ac69948858aaa0ce404a80fa906b08142ad463f80b2016c1dc42bf92a61d5c2768723057e263c102865d23a2152c20e8021172a20d432142bf92a613b4391842909ae18fc57a865f0ca224ec4e18b271842274435082be8c7f307c490426193aa08144c782610c6f267c174d29705d20c1e2c489b884c326b4102898f1396275426b855504c212ac3e24261939610241eb8432846b2fd42478ce91d95088e2c38c40840b19d4111899f076a42842a887b3040a29743bc8749046a007c8a4805927e508d6111899f040a29743d990a112d20ed44d68921046a0982102c20512a6088c4cf90a112d215441da89ad06762484054863704c212ac75583ed1cc20c1c1c4863e84c322144d6422389da09d4276820504464a5c7a480cf04c1088e8c182051ade2b42102c33723061ecc102899f14ba4c5c850855113961d243a582230f1a2a947914205866e460c4d6803509da2adc6b78205019e290c12f4ab7866e13b401a897d156e13b4572d2971b0d2b462768ad1252e460c4d68ae51742155c00f91a095cb26e42c4921295a313b40678ab7242a16244dc8f4904c12ade0679183006a478c521c7b323a21d5c33a82a321a6435c0eb8c8102ca06cc1dc8fcf04fe290c3234aa998ea251a226c44d13690eee1b1835d02c20eea54dc77d13952a6637c895c91b312d446c882e896b12d448b48d99532253c46c894695330f946328bad12392a5e3be89d0951f253c4848c1f12812a3660f89d4943308bc50c48e1a19e015c4704a8b8e9a2a261f8860a906745344199236950f05943d543bd877a4c9a542c751190129f62fb870b20ea01ba1a5c5f7092632d41a54a738b5e263a537d067113d296e3c2896c910306a4921468b8b1225722b0c5430a7a10742b044df854e414a246c9af1366302c4da434b8d16190a131c5110a1e13942af41ff8cb6296c2fb86b70df61a5c52c865b13ae098c4c784df0e8a42fc1418299069600f40ff8953110240bc3c881351e6a0eec02c848c83ff00f43a58f2326ea050409f81ff2731123601e874b0e921adc440902f19fa123485689c320421ad2440c97d0bae4e42246c03d205e1e442c385a514dd0d2e35b86fb0cb617dc34b826309be1d1414c8763008211b421081d11101098e3b189ad14b225a44eb830f0d6e17dc37d86990cb618941a582631242007c246829910aa09242eb8add15a112364d686b70d2e01046ad848f091a35bc4fd845a84c71adc34c82630f22092c6ad88859f3226e2131c6b70d2e1244020885504c50d2e4d6896900760d2c49080a9110a1e4450e8d6f0a31221601e8385205e175c987434b807600f44d68969061e078c48188c91152007c53989531f3e0d2c3c88367205e25f428f8b6b1f8e22121a5c9ad0b0e322c50e899f137235bc1a54a73807a3c8c9cb4a6f9452267a531c48d0d2d296e0e88a4094b31d940eb865b1481293e49e8b711245292e54b84710b8e13a42be813513f23432520c5f71e1528fe3bf8785135a00b44d04a3b92ea25845b489188fc7139c3ac90770fc61d4c765926b229e160a51bc32b1c8d28d664283f6945f0ca49c28c8b17210e7619a839c940f003c00882df116524163368abc91e72ec468484348ee31c9c1e6429f9dba24ba111c7ad1e76189401a82230e923a8498b8771053e23cc480cc8b09fa40f2479c749262e008427380350f221dd44fc809727e6016408c81818302050a3b8cea1006a0b3c04b84fd1ee60a7e31291a725e1088e01a82230ee201648d7829e8ee31894111809711e600fc2708f3b22f206b42138021059a1dd422f429f8446025c479805b22f206b4166829f120a166c6b7890104b61dc45fc49018c4a1b1448049058c4a1e447a186c51ade240662192f091e7322c020879109361422111c2d30a1606b4645409b80b60eea01ac7b3120a0a941be80351722088c4798901059e281c04d4a258efa)) (q (ReplayFast.packedGroup 6 0x40c1288cbb0426007c76549e393c64a5a5e5c75b17960d82664cd7112f927d62fb8105820a27d2663c1d70eca4bb20edc1db12f908a64b5897307ca4ac430089730d5a1abc4b588db112a135c4b88a0f0f9e161c114897307ca13b4391843914be180435083f906a624fc0cf938286a74dd49fa803d08de0d4a65bc6af033a37fa659c54b0eb22a8c010865d083a203c0ab4caf8362359a656c081056d2c965928600994f0a445a58f7d029a0e842b68c20994b1dfc4aa4c87885613c2504d361141109863d9826083ab00b40ea430786060c1a641c2ab24d92fd60168bf48a3f0b5c28f4a4982c6292213bc02d04ed16162738584989313a4347468789d21a1a61cc2ab1b892fb62738ca497531a4c64347b9854e1ee2584c2a317510a6e016829a94af139c82d4a3789ca4f1a3e0c2a3146d1dce38587c08a4324cc48c898715d2271a25ac3211ea90bb620c854d0a750b463a887670a420bec0c682f923660b4417683f587522fb2176c6bf160d0b463a887670a420be41d8802d0752046417d8379221e46cc1c48185031a07740de84e50e9a00f416882cd096a0bb420c853b0a9a1ebc441919b161228343b942ed94ae0fd46bc873d0c410b463a887670a420bec1bc910f05f246cc1d48389030a06340e781dd037a13943a68367027a0b443d7888305da12d44a8897b187235e452b4c39883214ec70c854d123d12d668f84b485db0bb447e862b12950bb60168c3905da35d46248db5126531265068e911269220e35e8b068a431d4401680bf0a420ea45ef818d1d6a3352290c52109ca02f48408883121a24fc4b6808709e613944b6802d0b1225c2441c0bd11052fb601689f49107139401688830f0a2452441c02d110647745f64883805a1e144c945218a42139405e9081110602fc3a88767123e26744a88c49285225ea624c02d05ae0ea46958c4891071d9c44184b49613252c4e489971232420c584458f8b1250ca101c58f040531862c7847f09e123de3bf8970846b08d448e488598c224f20b5c7130e2205ac01c470f837a403a386c76518c5092638780390e1a014209fc13f1916166c12488f682b3144c2d5815922ad0e7e1cf8cf10f391496422841489a71d1c3a7909a889b01e47ac4123824604ac2f442358f5a2754226823509a5115605e83331a7614948d042358aaa221422a89b509ce329411a810313f20d8211ac55508aa26d42738ca5005a2214641844d06c2166c4fc85fb04693296049859d0a15321e2d18c8b0d8a48841128b0708e522162aa84ab190d056601689b481930ce42aa8d3b17ce22140ac80ff0191328604a9204993f1e144bc4c97860a3732641c44d19064a5c643c4551369320e2ab87ad13aa1df44da84ab15ee0fb47ee4c7f81261442226c7ad18fe1132640d20b06c131fe3d689d518fe1d5c3be89b527a20d8263fc7ad268931de17c80fd01f64f3c049817e95ef15541b0859b1d56024c7b9444d93aa4a547a4844c93d719742fc88328fab1d5c19980bd0faa1d4457b47d58a9e38144f58c770a9e27ac20f8e0502d20aac3ea4c778a6621aa269d29709a531ce04a8f4c98d305dc2f649e3866e139c4f18555012a42343a591cd263e0b42632c7050c8d31861cb89528e131c244ad4c598aaa0cec6754aaf89d2153c05d8fec906720cc5574c57804a45bc8ef4c559b3624ea528c90d13cb25544edcccd12dd138e3ab907e876f00f41db937486a7138c6ac805906a51ee619b89e48e3304f412a82cb070d0d863dc802d1d761ecc8b084ed0e32151c2a8836122ca1dec4ea8aed2892272a38cc7b9005a3aec4ed803522c2139c3d985091d560f5c89d810f022239840bf8a5118aa0ed419d8ceb04c21dec4e689a7138a2aec4c48ccf0e32032262acf7b18aa471c4de4c558ef6275440d89c294a30fcc54a903086c31ee40168ebb06c2458231ac4e509d21eb465284e90f5a1d643a684e5096a1c8c31a8c5714a21df437c87811276272c8ef89d1045e325c36b8a4494a3251c4dc89b1125e257429a8a51144d1fb613d81e08c6b31543288a57030a313c32486d707fe18d44ea898f09ae1fb231ac651241618d262acc55194e315e62a8c570b0e16244da8983128e24bc29a8a5105220f141b38dd50f21315e62b877d135d315e514877d1305315613f88d9933e15a607984f0896b066c3a88759066612d46e28d3a896b153c27283330ad10c1e1cb83c483371ecc27284e90336253c4848947128625042c48c1e83371ecc3d684e509d2066c62a8307096a329c46c83e51686245262ac92104fe2a3246cc5890b5e2362183c7ad060d31261b28e9906b9310e2748aeb21c60bcc74c8c0288af1d443a6845698772e244a9423d847a248261cc9b518271e044e64aeba08e2baa57fc7111d1520be8d9841f17091dce6098998860f13a4060852884ff0c1c4cf419b905e25fa060c7590f6617cc35e8c2f0ca2030494b819b0f5a1dcc2bd82eb15fe47ac72c8187160e1a642398721007a124402b827f022a0bcc8fc4aff8d7a223c0478c3915fe3214677457b8d7a17cc02f8f050d2d0bae29c853f02ce352c2ed84bf0d2d066e0608c2f0eea4202060cc2f0d7a1d643d9854709ca2b7c3d680c10ae234bc0cd40c18ca217cc2bd82ab0326030434e869900ae0baa617c7591976482c272818915bd309e3c089c4984b) (ReplayFast.packedGroup 6 0xcf41a087b1128a1eb44a987e31552251c57a829b1c612bd619e8edb0a8e2bce012916101f52aa63d68c748f6324f44848aa912822bcc01687b1128e253c2d58b7e95e7242449e8ac1999a254a554c7570cba1de42a58945199a2aa2337cf9912890d061a09297128e250c484866f128216243be8c1f166119be4a5833d127a248c56089450eb2152c3374ac186824a5c4a3893d1f3224221a0c923127a252c0e1833d12124f141a085510cde1d543ac8885128a02a4170466f8ef219bc4a7929d15531eb44a94341927a248c9e2833d0682252c4a092c7128a1d642a385710ef219ec39e87b102062aa21a0c94b038624241a08941002e4b1c4a28cb90cc62ec44a747e386c22b0414dc5f70efa1dfc4a380fb10660a6c4ee80c10fc52b06984894a955f17e49174aad8dca5092535c915010e264a530c77f01f5294632f8ab294970aa47fd808f045e36848738039228e21aa145c75f221e28dc145803893eb0cd463949eb8c5a09ac31449e586563ce24f1c5470eb21de456083330ae1276e0bc8af291cb0e9c63248dd804a03ea29fc76313da14fa373c32f0dcd0ef63b189ed229a14e405d85f907791b9e05e86318556150227fc1ad05a512662f385e909062d6222bc6e30e4a4d54761443d91ba0bda0edc66103d105c632a81e8824b13cc2788e091e8903ee4f1817112aa076c06780fb1219033e19980ce81f7278c0ed817112aa1ecc07d896d024a032c589893f196608a21fdc45715cd076e4b583fb03b625ca1fdc7ad12fa278c32880fb241645ba0edc0fb03b625b20b8c9e302e219744b580fb12da19444b981db824a28a20b8c171121a0fec0ed896e87f710f40b882d70f66278c1fd854b083a055c01081f913ea29aa1fdc1710f6625e4486812507f510f60b8890d05ae1ecc4bc812513c61d5c3bc87ad12fa29442a583fa82e31ecc4bc812513c610f449f8af523a225bc0b8896a887b10f44f187ad12fa12644f584e91ae112664f187570f5a25f45cc82af0f6625e407d8c570bee30bc3be8971155e292c99383ff163110f607d896d024a10f42ab896b093228a44b9443d81f625b44f1875712de032c3bc833b0f5a25f42da905d06c210f427f8ecf0dae427a27fc429112a03ec4b681250f5a25f43d98979124e0a4418182af11b625cc8ea830709e20dcca0d443d8f6610f224ccc8101f703ec4f187570f5a25f437389550ef6115c631897681f703ec01084ff12aa1ecc24c897889ff278c27f943512e113fe3d68cda81f7278c07d83330faa312c52e843d92d625e44b7812502e31eb4318897c81f733744aa89e318b2249c3d98979052203ec49f843d060d03ee4f180fb02e231648e880c88933243409289e30e46076c4b788e507f7307c4b541db999a3e640ed417193c6243407d895502e2249c271854712de1b9c0168f9912e105c648687ad01f61ecc4bc85d720c903ee4f183fb01f613fc57340fb93c603ec1fd89e5065a29740b8822909320fda07dc32d14ba31642aa80951a7603ec1788be7017205fa1fdc32d07f6155404a851113b614324f2c54704530cb4151875704510fee4f1832d07f62b9c4edc2a309fa1e3416743fb865a0a8c3ab90770453077417b905714c1049667c822912da278c3ab87ad12fa04941fd858b12e2139c1b089db18c625524edc7ad12fa04941fd858b12e208a44b689db0f162bdc48683610d7a278c2fb85870dce3334493896f155a1f8a4edc22912da278c3ab87ad12fa04941fd858b12e2139c1b085f70ea611e42c3879126ea0aac1b3893f12aa175c3738da5124d1b9e4be89e318b2276a092c22912da278c3ab858d024a04ac4b884e706c217dc3a982ab054e25542eb893f06060f1a1fdc22912da0fec4b586e7121a2ab449390a1076a2792556c90d02f21c8c4f181e3004223944b785b5199a255467a89e314ba0cb42a8865d08c20fc497585f7235a139c6b846e793c608a44b68a5d06021e4c19985d713c608a44b68c59124e0a441e2843d86ce2bdc6b843fb845225b44f184d7087a1b9c62c8d0313c610a455686db12ee17dc26b892718421a8436b8757112a236c45a86e912e619441fd8c4e8dcf08a44b684290e46278c3ab890d00461b9c32f83b512de33344aa8331285a1dec2b589768dcf135c44a88db124e30842e0c321002e0a440bc80df15d221fc85d82b114c910f621486e7155a0ed42e0896e8453161c4f184ed0b1225c43d9836112f210f441c82289a0716eca1746e989ae2f4496b87370dd20e842b648398ca2482a21ec9e30f6600b44be89790eae10f44b9883923a2429c067893f23aa249c199829112aa2766183836713b120e6016897d13c60d842fb883312de16d432e8a5113f62e0a419c65d09d220ca21ec9e30cba0d843d9802d12fa25e43ab8cef21260d9c21e8839214e2944680c2ab08d110f649f802d12fa249c1488315060e2554626843c91e70c8400b85f111e636a457444558a9e115267cc7b312f1337e2798079067245040b685ee99bb1eb44be4cc9a8c217d455e4cb98a8e32e24f1c7ad0f6625f44bc8cdb12e225d437089e30eb633242738c6306c1278e664897512aa3b7c4f189db876a276c4864cdb8efa25f2664d2970f5a332266cc5550ef1333e4b58ff112dd278e94b89e317db15545f6833b06c22bdc2cd84ab1d564a7c4fc8719070e))) (q (q (ReplayFast.packedGroup 6 0x1e4436281bb18c61d34367464189ce325c516896887f309bc94b827f1372267c4e189cb1276088c4a980c10852240c45487b313aa0d8418a91df242643d41fc8333104e35bc278905d07ce2f5c148819f0d5e50621fcc93b0522270c4a9819f1ea225a2137c7b30eae088c1b0826f004a2f1407d426f86c217dc060865d0eae088c4a989c312761d4413781dd186a0fe444480fa87f308bc5258a1b16e909be137875101820d842fb82230cba1d5c01280fb045e2e643c5902f2456023c34c83ed032e23e43208e0084df0d842fb89d50446254c49d8315018219743ab89c3033e09bc20e864905d306f47aa426f933e275411189531276270c06089ad04be033c4b491df22c226e46b7827f12760a4418a819f115223242f48a9d04de0dcc1df814d037e3d52137c93b062a240c464820b09e5097e4ea8953124209bc8b080fb06d236c2111c0c10446097c8e887b31965097e060822323a208a411180c123a20ba412f89ac84470a9c111803526150ba64d68d6f2311088e060803506c203ec62382230aa22b92111c93b0f662754148803501f6030445488c9044612a4750892102f217b48328bef10fd088e01a8ae501f503fe94b827e8183088c4a980ff1242263c06089ad0f6600d44ea836105d22dfc6b783f90c6e08a412f43f9931e27545bf85a91d42166c62a857d0d423b2c1a942e98f662754111895301fe2484060898f12760ba46578b1885d31ecc1b089d5131e20e431b422386c2088c35e80ff1242263c06089ad12760ba44ea84d71a9e0fe46f242e99276263c07f8921002e03044d682e917f63d7a31fc9cb0c6b1bec34c43f9901e272a111c93b01fe24844c789c3033e088a174c3ff0812217c4e542238f662ba44ea40ff8f6603fc4b482e90192254c49d83050aaa03044c789ad13aa0d8411189cb03860fe44e185f30d7a18d42328d6f161518d649d829109910fe664b8ea11615088e1b089d501fe0ba4064893b0aaa03044d6898f0bee2dc42fe802501f60fe44dc8223045e18d49518c7f142918d636b8fb887f317dc33742e9933e030407f89690196263c4d6893b120622a418587b313aa0d8426b86371072270c0798a9d1372458407d91df055e13c42c98595196e110c3ed87f3011601c45b540ff81fe267c060898f0f662754174898f01fe1ecc4ea84d706c224ec41c86350b0e09fc8b08c210d420fe41a991de8c6b03fc46c457b8dae151e1ff8b8481ff1ecc3ad8af7131e03044d680ff139619ec5e582eb9fe226e207fc3611a760bc43ad85550666030407f875103ba31dc17b80b90e0e2e142108da117c618fa07fc5f7247e2372060c0c10a9e151c4cf84e501fe1f545488f071c0903fe4b48d3b0182151c4cf80ff12a613942a7893b0f6627541b08683192e270c8558c2f0c760baa2b8c5f1245d151e27683610ae2151c13f457181821d64276898f0f66275426b83610a9e15c46178651252e337c175cc2f0ca217cc35e87b30eb215ec31a82ea8ae313b42b44547a2c24a5c3d891de8183151c49d87b31242263c4ea836109ae03040798de48a8f24ec4c78921002e151c2728be70ae2494404f86108ae324ec4c78921002e0ffc5fd85708c2305e419080dc8ae32f9c2728ae70a8e2f9c4f1857116be151c4f184e50cc618425fdc3d708692f9e5f384e50a8e1d6460690a297cf24ec490898f002e0ffc3d98d8f13a92dc64e1865116e12eae34c869d098211ca390cd610e411bae36b83610dd6190a5ccc35d0c7a0eec13d864496eb439c1ae4b03866e346a3a7c021096d03b633483f1197203b472540a7814e028c4f842738e9e2c0c139942c901f0f5c4074b5980b6015c218917e96630bbc5bf891496330c8400b817909ae037c6f28c1f00f22dd257bc33319b129466b785ec8e9f1d5c7898a5103ae0cc4581874f05ee093c7e7466f855a19ba57ac989183e246a560cc1f122d2aa601a8a60888f111c302410d8b120432547c9bb137a1b644df42f1867215541788c72949f261c36c8988945b139c3ad8c62904f0aa405e8e4709a608bc87382ed21c612fc34f480f8ca2364a3f1ca8d131d1d0694b87590e820d823d8c7590e8317dc85446d38da61d042bf8583097e00e2369c11114591a463308b02896f0fc4334855108c2117425b8cc88cdf1a448b046118eb6203c33d8c5f06c1170615692ee86831d7432682ff0e2a4eda14dcc8b0706322c0dc852b1916141c5be4243854a090c645859b0f1206e43698b7c84870a946578b91152a1b4404b88271a2618443a940cd8b5603347eb423f8486251c63a8243128e248c14d823f12960084484893d260e1b5c337894310fa3e644a287af11fa17041a085450cf2055c1ff8a4e8cdf1b5c49185890cde2ed43af85a90f5e1eac5d5894e86831af42f987af0d32061c72c8cbb07e219fa121c23f12960a6c4a88923005a221490c893c847f0d04484893d0cde0d04484893d278a248c469889111621ec44a782910fc605e4832839507260e2c43f85c1047e090c093858d02ea16a460b84f31285090e5328e9f216a308211fc41d0902090c11f81bd173601bc36b894d1cb6302c4a445c1921205e44a788d3112225045fd8a8f216a16342e047e398ea0d023d8c3410f5e31d21a0c947068224f4484802d15810d064a38945005a3dec274802d12a617dc9178b888537) (ReplayFast.packedGroup 6 0xb4c166807906560c5a0efc2f111fe0c8c02180450052011c013802b0006183c032806300ce38440cf87351842077ca2883cb0db20da435983a3106e21ca178c2f109c50d4e87a88e285e3010c0228029008e009c01580030c1e1ecc175c8fb0dc23baa13fc1c311ad077e02180450052011c013802b0006183c0328061060a077a001c00306a60bc446982eb04fe1d440148047005601140138043000649dc032806707fa23ec774873528a21b6c1b489030b82236a1fec2f111a609fc0c4851e85e309fc00182a502090bae13f8441063a0c4446982a311ad09fe1fe88ff04fe06641918e1084ff09fc46983fd11fe0c740148047005601140138043000649dc0f1806500c2019c178851f11f63ba42f8865311be07c40de84371dfe0ffc1eb86210d421cc436b86db05d64462178c2f111f6147e18e8029008e00ac0228027008639d4914819f1c210bc618e8ee90be20bc2271c7ad1205110647f83fd80060d8213fc00304fe0d4e1b088fe84ff0c8c13f80790052011c0158045004e010c001927700c2018c06f88cb04ee0b3419588d71df60e5c3c0871e84ff0c8c13f40e581220394220431781be232a178c06500ce38440cc8c990c390bae3ae8902857f17dc31a42758df61ed2130ccbb0bee1d5c3d683ef0c82088c41c4003800617dc0f182eb11fe1d5c1308301062a0c84185877911a6232c46b8557054634ec3a98c49057d098613088fb00ca019c39b8eeb0d4209d43c8858727190bae3b5826111f6000c2fb806500c20c8c77581f10dae06f4322875d0f6909863d988ff0f5e240c191800300ca018403181f1079606f41cb8a410eca235a11ac3e51dfd000e11a800311fd08d61918234800708d418080030bee078c32b865d1a76098446980350616235c1518753057e295c273869307fa0d4c4fc878b16110afe03388eb0642232c17887d511c62a744734261862a08d611a81e302fa38440cc8261054e09fe169827786ce5142130c0791c22018411a81e302fa00a40158043008a011c013922900c6037c465809511c64e2c0328067161e237c32c873711f5000e014802b008601140238027046a48a42fb81e300ca019c3a4874b0eae1d94319876311fe235c47383110006237c32c88fb1dd61cdc0be8e110d4217fc0cc827505a61e442c3807904c213dc471427580c60d9c3b84003862200a40158043008a011c013922903c60184033817d1c2210e40cc83d707ca238c13082d30a1e000c0a086970d321244125804084c3018c03c80951ffa232a11ac65311be193c11a88fb0bee019403080671c2210e40cc83d71932188211ac651064623fa102c5f71eb9066e7e085e881ff043c36940c18182066c3d989d506c203fc11a8c5909c62dc449083b50bfa05e4102898f09ae29442558ecb0b0908d61b080c1046a270c335943c846b08d44e580ff0f660d840cd80c10bfa08144c787c5057e139c2558ecb0afa4a7c6a48be2846b03041da80ff833603044cf827704fe03fc11a8759259e270c102937c846b098406080ff0676066c67540ff8182066c13b827f01fe1d5c908823481ff248407f826181821ecc4ea8637040a263a07fc0c104ea197c07f826084eb1d640cd80c104ea1de2130c7b3018219d43f14235933e066c060895309c62a8c581929701e609fc278419b8f661ddc11a875701820d842b5819b0aa21554490826112a60c5c32f802309da2bb4a1690cf12d206f44204261818208d432f819b0aa215540118337169108d60cd8555143a0d842768aed0aa2263c4e58a2d05d5066e0608205046a066c2a789ad131e267c06087b304c227541b087570cbe135c2fb8a9d13724584343897d0e1a25a46d18303037a147a0cdc19b0ab508d64a9898f0e82032c2a789ad149a26e413f8c410f6608d2526c0c1252e1d5c32f83610d0e17dc1538a4c8e83254c4c789210ab61d04546419b9242263c157819b167e25a45739297151b09fc3d98a8c967f24840bc8b3f12fa1ecc8b0827f0fc528764e5892112d213b42a88aed185a263a4f8c5f308c920d646388a713e1097e10a825e8ad30fac6d98414857f166c2b4802d01824a5c13b916112fa1ecc5b085870bae24844cf89d50182386415f88348ad300b40608277143a267c2c385570ad12d861b0859b005a0304680929696bf00e41d38ec096bb1bb45224a1d943a2df4016859b133e161c51e4b4f899e16b42f34af38ea22c32572c17501462822561c1990a55278e0d6852a8ac31d8c2b048d98be606ac232485f9cd210c42be480f995e0a6c5ae47b18d420d62390c4151b660fa22c7c5b10b1d1c1e26786dd158519be0cf831d1936173e2e787da8cd317ec5d5466384aa04f4020464189ce37a21fcc91d12ca2da44d442238cd2088c1b083ef8be632ec35e81870c36097e5a7869c84472bcc55480c18182088c33483610be6190430e81b112761ecc4ea80c1044619a41b082910be6190430e861b07de0fe44a98b9d062a03ec5b08369078a4a5c2eb80cf04bd190611186bd06c10fe62f986690d7a2af2111c7b3044509be154866f0f22142491583810e9a08bc50b8b070e41088e49d89c30446254c13789cb07f203042a8836113aa190418a819f1eaa22240de81c301f625a4331866f8b4a322c3c682271921198e3ad85510cc60d9c81782bb07da01e428846638552)) (q (ReplayFast.packedGroup 6 0x1b4e001800d1a611ae60068003277d1a4e001902c8d0f00340018a688cd7000c0068bcc8caf000c5324641801a000c4554637801a000c44546358006003479341f7800607da319c0031061183e0018f1c8ad7000c6ec455b801a000c705455780060034706454f801a000c7124541801a3a7a28fc00d0006360a271c00d00063912234c00d0f75110600687be887700345054435801a000c4f7441f801a000c3f343a1800600341d043fd801a000c3e543bd801a000c3ee404f801a000c02743a380061f221a9c0030fbd00ce0018032866f000c3ed43278006283a189c003163d0c26001878e85d7000c4f941af8b364dd45028eaa81ff1d5c94b81af0aa20c241b08755018229843ab929701fe0baa184c7490b322a920d7c36106121af44f881b10eb21d5c94b83090e921af43a381af1dc23f4c42f846f11b201043aa88dd0d72043c5dc82f2835f0c2435e81af13e10c263ab92970e921d1c3d983610b361dbc2558ecb17ea160c36289e085fb03ec92a87b3127a18e45f6930c85e31d540608a610eaa03043ad82f1144a03fe1c0874b0e92277407f42f18eb61d5406082f1144a1ecc3ab87490e8e0d844ee89f917e90bc63ad875501821d5c512929706c211bc175ca75008109ce04784910cd109260b08118836b1ecc4b240db8d3e12fc56840d783622a0a063c6610bee0922033c7a5018e443a015c5f901ad004e3bd89b280231e144be400f8b0e2e42006c067118e0034459830f140d0036007800d00ce231c7728a12801b0bf400688c900ce231c06d936111821d9400785491b8e4424015400d80ce231c0da88af0646003417588ac801b019c463800f1dca284c45d81b5115e0c8c9b088c10022003400982731c2a17c445b82f103322ec421a88c507ae193c30f42f1802200340f74273801e00440068eed03de22c40cc8ca0836b4d84460827321a622c417888ad065e150415481b485e3019c463831905d509ce03388c701b602f417e400f80ce231c00780db915a0c94175400f81b622bc13988c900ce231c9b088c10022003c17e86e711660e5c67240db85fa019c46393611182036c1888327063a22cc4568bf31161036e9b088c1002200340f7819901b622c47768bb11cea231206dc273119206d418488b3001a00440f78199001e0bc43e088ad112e036a178d3611182004400683a5074e00e45d8841f118a1c145c2427380ce231c17888af04e622cc18883098022003c16f427380220bc4457800d1dca22ec1849361118209cc45b83130cb22ec44624313a6c243c4460427385e222bc18488b9066e4d844608011001a07bc0cc8273118a13c451483d71f8622fa184c0670646231a178c8b9005a22f42c48067118e0bc44588ee511764d844608b13115a1b9c4598309140d0bc69b088c11dca22ec17890f31166019c463834b115a0c4c175434b8cc210742a683bc85e322e419b88b705e213c219bc02d0b1222f2178d36111820f5c1f28c31117d019e17e87b3118a4d844608067117a0d842fb88331cbd0bae006800f1ecd09ce2148e5e846b1d9c1978c38836b1dfc45a417d9c7606d464540678f5a1df44644065854e09fa031c3ad1805018602b805916ea0eea023c9b50f6626da022c69f06961a62021c65f0e1617dc3ab8c528057443c8904029855211a2002c003000a372c00e4027800600140068a10800705f4013806111fe000c4678029066e0cec46988cb076a4a5c1a988ea8053018447f8003119e0ed4013806111fe000c46788e3252e23ac01488df08963094477402980c223fc0019183119d009e03088ff0f660194014802711c500a61d18003119e018447f865f18b20ed452e88cb11ce008c666827311ad009e032806300ce009c47382f10bd9009e00188cf00c223fc0238045008600ac0138029184a460c11a922880cb0e8c00188cf00c223fc032806306020cc417588d68747018427188fe862f33cc3ce42eb872e0f2a13bc74d1b45077e14d850f07e63c8c295417d85d6239a030c1df00c2240c3d7827680c3018446b817d072e3bea13bc8fb00c2235c032806704ee0e241cb89030e6a1b5c3d585a91b19077e0ef827782fa3bea0efc27712061c7c3af81df11cd09de030839711ad018613b88d302fa000c467806500c2018c6c685a905e2239c9c6945107961d9c2c3836706d20e2446d82a906be0dbc73088cb01ba037c04f808711c61394287850b0f221d4c2a1843b00a90bae1788d8c84ef09dc0be82a300ca018c03385ed28a20f2c1b3838913ca1f0447188e7153a0baa178c5ab05d716d438f427791960a8c00188cf065205f4030806301be01e4167827702fb0c3c46b817d12061c7c18c88d3064a232c17588e70f820ea43c288da85d705f438f81df80c6019c2d585ec82fb018c03381df02fa239a0efc30f11ae0c9446583010006077c467427f83522db211ac23511bd077e3b38c3882fb16d42f6400385e223fc191817d03be010c0228029008e009c015800305d6183a0bec17d11a609dc02180450052011c013802b0006183c032806103e2070c46b82a31c220664031831682fb078c0318067055e05f4363903683bf240c0ef87af11f5077e17888ff008601140148047004e00ac001860f00ca018419181df03e209fc46982f111fe0c8c708819905460bc447f832300c2018ca288367062f) (ReplayFast.packedGroup 6 0x23dc1548ba6805335bc4d080c1005226c43b5804701d226bc44e86e120ba1d02014c0e9135e004c49782f10ed6033c48a815706020cb44a380250052067c07d809f008e0aa40fc838905d20bfa0fcc01320ca24ba0abc0cf122a0304009892f01d226bc178876b0052027c023832114c200d4154894705f603b60cf82e8805324544788229128d004e07687ad018200a4680801280531eb406082f10052260c853891501da197c3d9895d199a26842a59183083a14fc4f68157246e059c0fc85db098e431a014c7ad01821dac023826113260cc42c9859501d226bc44e80290b7216ec374402981da197c01490a5122a05e43b58acd008d00a606080ed0cbe0bc44d08d6f0ef626cc2fb833b01da00a46b8433b8a6a1e74669851681db26c43d6876b008e03041308993066203a44d787b3113a0cec076894686771b842c985951bf61d6c18984cf0bbe27dc379839b07410986130891507de19c44da8c5913620cec37587ad01822aec1da89a084c309844d883fb076a26844ae8ccd0e6509861da89a10f6626d41308abb13064284666895c8e67010c06043318f660cc21f7c2f106763362198c3ef132626d41da87ad134203041988915067631643758abb13610cc61f78993199a257419886eb15761dec3bf89b1136600a407d46eb85e21dac4c182ef197d187604a87b887df0fbc48a80e9135e0bc48538a2913050fbe5898947006a03ec3d6877f01810f2609786328087010c1b040e981d209863d680c084471b5c7c140e981d203b601a8d7081d31dac023879301d23094497826101da3ee44c140ed984a03b411142618ed6011c1b086e1136219441f740e985e218744d885f10ca203a436b836119fe1af437540e98c3a26c432885f10f2635bc4d087b305e20984399833b259e503462c88dd15660f240eb874f098a03a447048dd9aa625723a7c6510be21ecc55983c903ae131417a920b1a2d1cce32885f1122a33344ae82ab2445098630e89b10ca209841b0461d8f2626844a387b30ed6011c370861d125e4a74570895d1306088c626874e8c3b1dac02387931ade1ecc178861d12ba0cc439988dd122a2cc44fb8d7113260e241548d9111e1237630e895d0ed6011c37087931ade31344c184d7172518763b580470dc21e4c6b78d528863016c02b84308c23107c53c81c68ab317c42ac861c816f05e41908611016e037a46dc5ab12292366155905891af3e6c0a648d386a621c435944a98aa20a9c25440ed876a1ecc25b80ed00411eee0bb81730f7505f6336817c919f0254645878d1181232e2e88a369193139475648c783524782462c2a313c9230619a9122917f0ea47fc8ab0917b02545d748bb8f124b844fc48b98f22096c645415982b226a245bc96512161c245bf89568d1f1a3c8d6417d8f1205f245ac51116fa322a076c0ed096d1f3631a87cc9167025419a8ed7265122c62d186cd07da4de2457c75104fd1a3e3b284e50d1d22b63a488ab83a22dca445c7f3066d21ce3b286448d83188475786228c3f1c64310459d87e2223a2cccacd08ea2d4a2b8c093028514061e584938476195a23ac1730e3d11961d080ad08750cfe2a9851084030fb475941e98ea20c94191891704fe24c20b8c947198625c20b4c7650401016608880590b362c1208ec62b139503fe27380ff1789016602c81691d810166156811100b2139ca3b816906ca065408e80ff0ea5047627382ad00b251dc0b493211cd211d401e811106ca061c0ca818d19fa1d4c0888169154200b427381112276142428780790b960d9c0b3816902e2026407880ef05ea1da408e833f041d047608e92670ef607a44a9433f805a0cfc32d87b4867f044489d836702e20474016926718f6139c2878079005a1dec0f4c9c31276067c15d41718222016427381e902e20ab447a8f2f06ca1d1c7708e691d8211d4249818708c907a627380ff11e905c6088816924fe139c2ce861f03d2139c0b4811124fe0cfc2ce861f02e214341d38b050b3205940ad8571179e3674280459d822205a493f84e70c261b048fe45018a022f3c2af433f82220e9c0b48b0524fe166427385030a0e187c0f486530b3a05c469d833f279d16760888b050b3a026230fc059240651da2ccc599289606e47948bdd0a0e17d40b8861e8eb34a6c1594757935645b42d5802d136d04766b98939023a259a3aac6330c510bc63d980ff0eaa03043be89b50eb21d5c4d88d6f15720bc242fca3b1349212e3be80c0908310ec189483587420c4a001c003106919be0018ae48b9f000c33740a78006173a006c00d0006029a22bc003001a115a24cc00d00061262092c003001a049241cc00d00062ab2374c00d00061ba241bc003001a2c92419c003001a329a418c00d17dd15b6001856c902b003400194628807003400184028fcf000c0068c668fc7003442547df80064eca3eec00d00063b12118c00d000608c23edc00321b91f5600189de8063003400180308f97003478647c9801a000c70e420b80060034105414d801a05323e2c003001a46f23dfc00d000639723ddc00d000647ba3c7c00322950ae6006800305711dde006800325ad1dc60018a088edf00346c5475b800600348bb474b8006374a3a0c00d19291cc6006800321891c7e006800317a11c36001800d10291b9e00680031d851b6e001800d26f5))))) (q (q (q (q (ReplayFast.packedGroup 6 0x139c50985170a3602a446d41038ea206d40f586531516040c0f782870aa20d12143c3f1116907be0f583f10aa622d20f5c6530be22af4545874907e22bec0c28c7109f207ac1f886cb0e72024c41541eb89f22a2c1f886530be22af427e86d100423a3a0dac6530be21d940d7c1dd0879040e1f881b115f5034e2fa8a88819f013c88f40c98dbe10d2021c78112c5005e00b803592c600b43c0895c802f005c49280350aa61524384802d12ba256c7f7913307fe07440374035921600d4021895680b331ac7104043805a257402187af12ca135c2b28c1c80872dfc0f540358086258400b89250a8a17ec384802d12b6242c4ae803512ce224c7eb8fef0b7e16f40ba80a3081e0c940bc8af11cce161c02c895f01921e443d78367050a2592064c8930d42180c59e877080b31af44824043802e24943ae870b0bee010c3308c528087242c016895d006a259c44989570f5e259426b8615064a05e460e85ed0b1a16a42d685b1226a1c7c5fb40178f5e010c4af86bd005a2574021895f12ca01644ab803512ce17cc0f184d701921d7c2a4890b002e379421b83d707fe186c360867f03321c2c88c81bd219103260f18709005a256c4ae80351fde44cc1ff875d0e162ccc88c4059806a259c2f981e31126154c1f88545121635a44ad87090b7e3f5c7f7817501461af45aa862112c206642de840f061207b40f78287051a034c022c5410bd9010e0f1802d12ba00d444987af12ca010c2a9854512160d0c4ad87091b6205e483285bf02ea2ed41b385ed1062161c7b989550f2200f43508257173624f41368dfb0a81010e01a89670f5e25940f185fd005a25744ab8681008625847f88a1312b62c642a4890a808700b43ae870b0bee34b40c68044806b01643c98a99019e257c3fe8043124a03241788361006a154425583ed035e24f419e8bd70ef21a8408140358f6625943fe8035019215dc17e40cf8ffa00d44b080c900860084492890b0f66259406789571a9e15dc4ad40cf8f6612da01ac043124a032448581b512ae1ecc4b283390ca2257c01a80cf12b100d60da8957008624943d98965006a032448584e516310ce60da89570f66259426b80c91216010c4928291002e0bc44798b5315d210e42ff895e836b1ecc06480430cba00d45de8cb3067900d63d6833912d200d40da42fd8e46032445b41b5836a1c8c02180c9116e0cf452e4035806a329202cc7ad12d1010e17e804312ae1ff43d689690fc62894178805906c1010e17e865f008610a445682f10f5a25a43bd877f12c62f0c07d404385fa0ed40218968876b06d43c982fd0e460ed44ac80c912160f6449e8cb312ae307c896868a87b3032448583b512b230944af808707b2255c1f284f70d1645844aa85d71c310f66157895905fa197c064890b0a9610744f692370b5218e45da91610d150cc61ec860085fb0bf417884a90aaa0cc433a931706021eb44b48a250f66154406483610b0a3aac238807927e6005456345558952256c38492c289530ed417ec7ad101d032606482fd127903263fe8555095203222aac61d0ff90bf617e87750ffa15543098671066233ac4b2895712c21eb41da89691576256a309c2fd0ffa155431d87ad0df2004c30984aa8c7718ec17ec7fd0aaa0bc417e87788c7724944af87ad0ffa15545eb86a10df218ec009480f92d24a5c51247fd8f5a0ce63fe8a9885fb0bf44ae87ad0df10bf6273802d06720bc41b08bc505f91ff601691610fc732944b447b985462f923adc3f3101d044e1ca8113078d1d3e393883902970f140a583cc8e830c3c15a8fb113fe345419b80711d051cce11a89188dd7029431a46e98bca0f3409587e28cf71c4c887461589aa162c60e453f809e20a227eca95012622d2229cf9b08a513ee2a2915088cb2534043891a84fb01c416e41e183c21fb413e8c9c88ab05dc38f43fb8e1620bc89a411f80e6047c08343ef87fa217219dc3a126dd0cce2fb923486630bc42a88cbe865b1394631431f805a17dc38586450c86106c0c68ad0863b14c4018431b854e2c32142c71f079903a60408089108102de00b828501d202da183c601271e12141f4846510750c165cd8b5112510bbe48a8971063e2d1a174c18d0c8d09ce45a80790e9a13f4310879103322dba137c5a50b46322c2cd902f1f1a1852130c5f5227d093e2d18c8b0b3608943344229863a316a108c74d0a1507e600f8335177e27d202cc059018d055e75880e98ffa107a053c20f049e0842023c32f1a1500a641c8f2a80271eb40608013125e03a44d7876b0052264c1b08d71008e1ecc01a8947033e029c4d8929d12ba2f5c3508157122a2ba41778cc104dd055e17880350f66155457b867b04de0fb4817879109f62f12053cd7106c2004c07480a702ae322c3c4822704e5029e15480350bee292c36281dd045e42ba014c0c10052029c2c381578ed6011c074801312ba24bc4d78d71006a251c0cf829113b1029e060876b008e03a4009802912ba26bc497889d1ae200d44a38b1314520a440cf830706ea0dcc18284f107ce029a014c0c1155200a2067c3e51d1900a60748013005226bc276892f128e033c4c1815714d62cea0abc0c1066623dc3bd88271365033e2768013125e03a44d784290636115448a402989da0304178876b134200a44c1804715761dec4d889b30bee) (ReplayFast.packedGroup 6 0x1e842ea415d8ebe12aa06dc5fb01b6064c0c38c9d12e2057425f86970ea627e43c58aa7092d057664e85dd193a25c42fd80db031a064c115815b136200e40b382ff12ba058c0ae81870b52443c4d081b50d2e11cc01e84911ee632145d1887d03cf24545b6892e836b064c11285fb0ea62ea436189f90f160ce40a1415b8bf608c43ae870b02b644d406d818d045601bc3229247221e0c4421087d723a61dcc222825f0f1214420adc5fb04621c2c0f384e5071209d4188869f04562f8c124877307fe05a44ae8013136e2ea44fc878b076606d40ad8570862308c4385875d0bf612f465a8ad108424084248818d0206191412f84450a2109d6118816912ba004c4db806f037a0744497831105b5079e38585fb1442467c0c98ab703cd08c613a8389002626dc4dc85fb09f214744ae852d046226843b18bc111ed08c600989b70bf626e413a838909f214744ae852d0c4a22743bf85b50b9225c4515879d045e245436b85170a3233c416d869907fe02bc11881bd0d7a22ec35b864703c6154c340452d8e92284c75085170f3a0ffc57c451da35a284c75085170af61e7227cc013136e0c04142895d0eca0aac0ee91ad05f6284c7508ba0850b004c18789b684eb26e400988f704ea327212fc0790bf6004c4db89af0eba05a43858285226a16a406d818d0456491c3268645221e0ffc21089a10cc224bc114894704be1472142c28512e205a44ae870b002626dc8ed804503ce251c04a8a21122a2da450942858e161d742fd8c9d17c608bc1c4915d097a1a6499c806f0e7a07444da892f20ca27e4049891482d305a43ae805d08620a140ee84f912e20aa417f8167172a430c5c244f983ba0a140b4875d00ba26842d48045128e0a8c5ad441b8f5e1232142c7a902d3004c4db816903ae24bc191816903ae24bc0de828512e21d7400989b70f5e26d40228291128e0a8c27c87ab03da0e241728199165644520b4c2fd002626dc14289710eba01144a382a302d20c04191832505f624bc48a80bd035244ac65084ea82d30a144b88013008a251c391875d09f21eac8d981690bee01bc322841b097a1dcc34f86bd0f16061c921868082d30a144b88045128e0a8c3ae84f90f560e240b4891516c60cac4d082fb013e33ec5c24169808a251c391817920ca0f1c497836702d2490c28dc199091913e602289470eba227436b87150e2e46cc01c90d702f624bc48a8f2b20ca20c46d842858eba22748bf82a907523f3438a8703007226d40a290db134207745ef82ff0602027c0af80b9156224541b3817906fa40bc4a38479200e055414244b7808e0bfa0b7c16f014a0362255c77f13710bc60a782f0895304c47de4497808a251a105c20b09e512261bd83f3183511c619588bc8673192c09e809714320ce221ecebf081218a428e86e30fbd0f667e5853486bb0cac550834da7923ef219cc947008a25c2177d36317550a7e24b8a6284bf02542e641f984fe24520a3c55303f222ca084c0af0c65030e05283a080e70e5421a404786ba0d941c08ff6808b0d1c0238bff13720e2c4ae8761071a0e3c1c48013136e2cdc0cc831906d20ad421e889d020a01cc1e68b3d052224bc08489af018616a402240c3a26a030c4d840459d7a0112061c92f12ba1d8400989b7113a1eac06190cd0dae00e431581bd0c22071c5c08b27102e0bbc2b641098e460e2465d8e590cda0f5c4c18acd09ae16a421985ef0f5607dc09486d707b101ce02383c1002626dc18c8369056a04841a38bff13720e2c4ae8761020a1e0c1c6838f07122cdc0cc843d113a01cc4c18109125e0a7c2988cbb1cb2150432983f10e6a26c44c986e30d7104261a38047071625740bc891502da004c4db831906d20ad403c832f046a335c4d0809f06721462039c89d16a6135c12087350dae1eac2d48bad09120c4c1d183530742218443884af0b2e2f543594047802626dc59b819906320da415a843d068e3ec41e383c51d2224bc1448783020a011c4d785f319761af472c86550cda26c44c1807304be0d32039c121028e01cc0848809100a0ef441c8a7a808f05b40908369113a011c77e834d028e01cc08488071012200c22083a30ada0f743004047802626dc03c8319113a2094411881f06a615b430083e707ba0f8c4c98441130601c403d8b6b122a25742a98046887b0d1c17e85dc876b1cd4397824109060c9a19cc5130b5225c41b48013136e0c646b78df30b660ce44da83b507120e2c1c6895d09c61d843d586d7087a0f342f085e31edd10f64b8838b12ba0e3400989b706320da415a8079067226d46f98291051e0f0449783d9023639ec09482ef132617bc19784d71306007c2a98f4c87b326d444e8541064e3a9c2f743b5802626dc18c8369056a2cdc7d58fb1078a3864144804f104a0ed4039834d0f063bf21dac3a10fde22742ad808c867b0d2c4d8433992e21dfc3d789b885fb1ebc4da404d965e0132178c1530a310a3642c8786850f13d4958808a83df0ab4367410381a6040a0f5c5a91ade3b843e941038ca617c408183f115f6062429686530be2040c6768abd152a0fc45e78c8b0a1e1af4368855315f6025c0c481870cc639841b18c5682070fc40f588b50ca617c42738abd0aa21af408189b70f02273a081c6530be20fc457d8749030a1924081855307fe139c5218a12836b)) (q (ReplayFast.packedGroup 6 0x143c0ef83f30c324dd21b5c327176d0d3e2f385170946126219cc5fb18090bb62fc8c5c85c30b843f7827d0116049c7d442e18ff20e84758826b05c10b461518f23161218ba10bc32b242e0b4427540e5854e004c4db89b90f5e26d419c8915042e24bc1488323113a03944d082ed12ba0e2c5a58c7d16d621f47a78f7d037e02bc4d8836b0a821d742f88f2b0e6e1d4c8488caf0b0e2cbc2a7899285db27941958b0913260b3c54a80791efe1e42072c9b90672245410b892f069e260c07289b110fa25743e091b3017a174417640e58be2063c32980e515e50d3e4dc875f0a26004c4db87af136a0c8c44e8d9909ae3ee435086d70f22161c14d85ef0bce264c0b981770b5212c43d585c50712219443688670f960ff44248e0707c21b9420b843286731ebc4da8013136e22741928179044624bc0db82d324862a0c03c895d13660e2c63e8b6b01be05bc5c383cb037a028400a8283041a195433689b11306100c5f4422382f222748328db107120e2c418895d0bda3cac3b082228623070c3f3415d894a0572177c2a50ec20cac1d48b0915623fdc17c4287866e1f743f98286859335fc44e8169065626c416489a116c61f040de8389236618ac1e383c51f3612840b9817704ca20d2164c16913621d846bf889d14da0ae4164838905f20bdc04f81bd0a32088c31542c9878a3e6c7bb831307423f1c132862a857305cc17883c6803728a40cd801b078607ca142c095239909d6148817920ca36c41b388310e6e2dec2f7425f82d21d843d7837d00d22ac40c38fbd20c6018c524424980f202545b38914846312141f440eb81d61e42115c5f10e16301210ac001063237b47048ed5057107e63c88acb044e322a0dad05d0db506c63b185f715ba2bba0b3c013136e16a43cc8c330a761d9c04f89ff12b905762e283bd10d1056e37186e682871b844fb85190712027c65440db845e2c1a035c0691f9a08b48874047808e26cc6148013136e284c3a8874d008e26cc27687af136a036c4a38caf135e123435187071036066403589b102d225740828fbd00f2025454f891481b71ebc4da8013136e284c3a8874d008e26cc2768045063225c413780db0f220d9c8178479028626bc24686a30e0e206c7788dfb03320f5c497806b136205a40e8895d032e17241a782b50cd63ebc0bb812908ee17bc26593fe8287004c4db804512e21d4413787af01b61e441b38749206606640c38185202e25741d484b681b726d400989b714261d2402389b301b61a840a189b11a464b544c180d3125d050e081898316a2366436b8cab125d036e00989b7008a25c418c89b514261d443a68047136613b444e89af091a1a8c383881b1de237ec0cc892f00d626c40b481d112ba065c61185c91ed6085436a83a1086a11e4189885106ea05dc7c582b5079a1a2409487290bdd01ae36c862b1a4606f40359233032d011e00989b702861d44023832306320c9449781f9128d011e0a18ba9002626dc50980db008e0e240ad89b10bf622740b3894702ba1ebc53689af0f4e26d40d88971036a061c0f3879126ea0d9c23c83c7078a37cc22a41e793f21e2c55341b595a22c1c50a86a10f16180c0cc8aa6836308bc5c88b3517f1059e0a18013136e284c06d8793008e0e240ad89b10d0622747d580451f6225c43f587e9062608bc8ae83a90f5e220c4ae89b5135e172441c8de28287036c02385fb243e251c02289710f462f0206dc5dd045e26e4023838902b626c42fd8013136e050c4ae828501b6284c7508fba81b7004c2fd80470bba08bc06d8143874e1ed489b8c0e81b7004c0ad85dd0bf62f0411789b90ed206c43da404781b6011c6b78ea11906036c0238ea11ade050c4dc815b03621dfc0b38970836317ec00989b70d6e14d4127869d0d321e44260902106ce14242a4901d1229011e0a180db1372056c2fd8013136e011c3a481b1136a1adc127869d0d321e443bf84c120420d9c2128170808f050c06d89b902b626c42fd81b1136a1adc34c877f0dae25c43ce862b055a011c1ec41b193721c8c6b88167993a300c1799289070204520a1c0db045e177206dc15b136217ec0d88947054e38844d0909512e2059c0a1818701b61d844ae887d16d2079a06dc1670286089464581b1128e42544b8815b1362004c4db85fb054e38844d080db0f5e26d444e90cd0f56411c36b868d14da051431587bf0f2225741b3817b270224546d8861082cf004c4db8301050a0c8c4ae892f0ec2328a0a1c1b1128e42544b88167135e056c4d88013136e17ec1538e211342036c44e8a6d036a17643d58ba90dae2bfc31587bf037a25740cb82f716520bfc16282c902be050c7b941b5802626dc53687af136a22743cf87610d3228544ae86a102360e2c2e486d30c02114c1ee866a8363056c4d887af136a1e4c00989b70bf61a0c022831912e20ab464e8c031c421b5c57f83670c5226840a2938108220ef43c3416782ce25c4022894702bb1af40ae416782ce17ec00989b7055a32741178c0305e62bfc1b38133228e1afc17783f3091218844a38199030a405c8d5895c82cf056c2fd8d8712e2327460182f30266045435f82ef25120fcc39d86b482bb093c0d8937507e6396206dc0db18060bcc0b18e9881b7036c0ad815d0f4a131c94485da82bb1bf46b889b881b732744b880db02ba) (ReplayFast.packedGroup 6 0x1a844c1810306b228f44c940e58262067407a892f022625741ec831b0226257407a892f02e226d41488013136e0c8c09880e51f7a06640f681c3136206744d78187091a180c2fb870b157d03960ce80f5125e044c4ae83d902e226d41488013136e0c8c3c9813112e204140728c7d16d60e2c111887d037a027c1e58915136205b43ae85f70e1601bc6968645089203da089c0f5125e05c44da813f033a04c408989af047625c408282230be6085c48a423b86fa0c6a0b8c7af0339044e089891501ea24bc0ce8131044636c44b883671f7a061c0344113802626dc07a892f033a0a8c09f8993064604c41959205059e06641b382c90c0503d607a8131118d03d60ce8013136e04fc4c982af113a2574187811301ea13c427a85930b2a09f40b88367078e0f143d78179136a022c147888a82e304fc4c9895d022603d4278858704761e4408286a10d7a18044d74113833a04c4157838907160e4c1ca817112e20df47de8199036e106c4b887930d06018c11687eb11da128421a40f5802626dc09f899312ba0c3c0ce8131113a0b7404f824906ce0df47918113078e0f14843847902da05e40bb89150f5e0cd466b80f5136a260c00a828f0e3e0f9426b843711a6398a124c2a7027e264c0ce879312ba08ec4b880e5135e1ebc4da8013136e0c3c16e8131113a0b4c8e68199122a326c0bc80a1078e0db43ee423b802626dc09f8993061e04c4157889d068e0a947de91cd036e24544d781791afe0f1c1e5823b1eea195a0cec131002604fc4c9889d1372177429482a506fa3ef43da82cf0e461adc1808b910b0e13cc0ce8535049247340db8915135e05e40428bb5145235fc2f783c7079616e411d836a849326e429a895d0a521adc2ee8013136e24bc90c89b11ff6061c1dd419d802604fc4c985dd0a5226e43da86b71722161c098837d054a0b3c18084f109e6361c157889d06520cac497891502f202145da85ef0f3211fc7698493078d04c6009813f132601e409885dd0a521ed435b8f7f172104c603c8013136e04fc4c982490b0e164c2ca825f12ba0c3c27a83d7076604c44d783e505861a841ee860303320fa4152819d059a078c19a891502f2037c59e800487d30b0c35080790492161c00989b7027e264c12f895d09ea0f5c1d98131135e0f74301830f0b2a22744b8810516d60e2c7b98f9701221f74050891487bb0df479186c302090b0e09f899300f2004c4db825f12ba13d4124858707ae0ecc09889af07ca260c1878b910f2225c41b382c705861c6463e838b033a06f41e383c502f20a0c6088914826304c45c88791020a1c6472c4131952a1af40988105054a2a843d18a38876701e400989b7027e264c12f895d09ea0f5c18782490b2a161c44e874d0ea206741d98335058e24543c881790d421ebc06c89b501420f744d786bd0c1630c44d9898313620f8626b8b1a87bb180c59e87dc87671d440ce8079002626dc09f899304be257427a83d7061e09242c383b306ce0df438c8971020a2a1463e838b1e4206f41e289af05060f94104801f13050ece3c882cd0d4206640db8603135d067600989b704be257418780790492161c497819d07b20b341d987af033202444da891520ca12d40bc8ce687b30d9c1be89711e9e0bf21d9c791059a3dcc54a8aab0a3506764978013136e04fc4c9825f12ba0c3c03c82490b2a161c44e82c706861e4404886a10f5e3dcc54a89b5091a26bc1488c211ed606745a5854084bf01e400989b7027e1d8412f891527920c940bc80d9013e0f6449783b30546411417d43d98ec2279a1d9c2c715621ebc4b882231369097e0b489b100f2092409f8993113a1ebc1958091136a0ecc90b85f509a626bc04f80bd134229b412f8518876704fc3a684eb0f822d8c1d491b3031a04143888a1484bf16542c985df0b6e1c7c39b87350d5e15ac41c4249827e13cc4c9413f802626dc02383b30b0e0f6404a8503122a0c945da85a90492027c09f8c070b9a097c1ee413f87b20ecc64585dd0a5204fc1138bf887b30ecc64585a30b4a0f642ee8529044e27e433443d987660a6c4d787af136a0f644d981050d462ff47de43d98766322c0238013136e0f644b882a51f7a1db412f8a2103660e244ae89b1243224ba1ecc6830f5e26d41d985a31e46322c1ec89a107c224541118b69125e4ff44ae43e1802626dc1d985870f5e50dc14d89b50f26322c11985a31e4626bc023889d118224bc19183e107ae14342a9898307c62eb47dc8d990b66115c2ff8e0f0fcd0f861d985a31e460a6c1f089ae87b30ecc14d85a31e4626bc1ec8915223a0f5c1f0cac30c090f663d789b50766168c7918c8b044624bc0d9852a8767011c00989b707b226848948915064a05e41f0850f0a16077c1eb8545135e0ecc765802317221e442ee810506ce18041a487af0ee60f344da89b10cee0a0c3938291167224ba1f0c09707c21774294837d1ee50f861ec89a1008e1d7c2ec87af136a004c4db83d9134244a448a8325049201e444e89b3020a0a941be8b911c42090c1d985f9135e097c4d8870712ba28345f4816f01420f3c17543d9808e004c4db83d9012a025c48a8325049234cc1ee837d1ee6097c29443dd8bba40fc08243d9808e143c1eb81df07662e449ba85dd020a0fb424787af13061dcc4da8c4513610ece5e389ae83bf))) (q (q (ReplayFast.packedGroup 6 0x3d20a8c9071f3224b207fc36101fe05420cec9a3188226120a5c49d09221a6a07fc7ad01fe052a0bec16924564d3c0dd41698bf607ba0adc37b04ad05463d691610297212c00941138e3e0c0c1e68b8706e620d207dc0fb12f5030606089d681cb0dfc023c227029501160cc8e58802703d429480e5128e01144b88047135e08bc07a85290d7a17cc009869d0d321304810861b0e761ed2023c01301ea1ed400989b701ca251c0b38113130603d4294804512e21adc0ad84791afe40bc4c987910b0e322c0a8804701ea15142a98d6f176a2452023c0e5128e004c4db8319008e2f6a0a8c0f50a5203944a3804512e2089c35b8199033e05420b3c3191ec9056e39181131306004c4db80e5128e0c6407a89b902521dec44e874b06260d4c0198bd710522174431892f02b605f448a816702d20e6c29a83bf074208d464489a082fb05e43498597033505a600989b701ca251c18c80f5137204a444e83130e46260c0b3816906d6340c1d0416981ea26e42dc879d165e1bc419e89a082cf03d429489b902ce257452c8235136235bc379416781ea26e40728947002626dc18c839f04720cf46b7415b925e19cc39180e5128e004c4db83190566072c0cc8179122a007c0ad83c505060a4c1098ce3065e25720adc179122a05cc07a8529137214d41cc8a59046a0e844d890b1134104a61ba8fab056a1e6475e411381ea26e43bd852901ca251c00989b70632227407c8993008e1ed439186b702520f5c1f180eb1916056c119811282b703d42948013136e03944a3804512e222744dc877b01f2264c18c80470f6a1adc09483d701d6322c113878d0c062f5c0cc8151925e052e14c825a825303d4009889d136e03944a389b90ef603e44c987b50e460c6430286010342044c8aa84d1183a402c2f38433122a26841ff854902cd044e3a586b11f5605dc438839b073238f402740f99cf635fc58783e514be28a41208b43033e15ac3a587cf09ae4dca07ac2fd01ea26bc0728947002626dc18c8045113a37ec07c881b0d4604fc089814b02a20c4c383812907421b640b989b10bda05a43948b4b12b9054e156826e82a3121440d414b81ca251c00989b706320dd475e82b48253207c42782191f161a22089c0e5128e03d44d780f90d4604fc40d8dfb008a052c08981290dae207c427821908fa1a220a5c0f5135e03944a380f90d46221c2d4813f1de2206c6fd804512e210d4027882110a2207410c847d0d121b5c36c8fcd136207244ae875d1fc6418209fc6df244904a607a89af002626dc0728947063237ec44e815302263eac36b8de3062503e607a89af002626dc3c980e5128e0c64022889d0fd21fac07c89b1027e15b41ba8fab02ee0ad49c083cd0e9e04a4395862903ee17aa09fc0f91362227400989b701ca251c18c80f5135e1e4c02287e90fd626cc6fd938f164e10d40a2817315fe044c093ce670bd20c4c0948a1e822703944a3804512e216a40a881531f9a4e1c4ae40f9913a004c4db80e5128e0c6407a89af0f2601143f48127125e1f8442987eb136637ec0b4875d12ba03e408984630ee604c4350847d0c01049e0cf8bd704520acc093856c822705a44ae875d0f26004c4db80e5128e01143f587e9136603d44d783191bf6227407c8113130604c42d4913507123eac189856d22aa0f8c24541318bce31a48aa8312822717dc385875d01ca251c02289710cc2031c8988643075a26841ff8f31226903e60728947002626dc18c889d099e135c26a89830626031c7d58145072610d207ac79301ca251c022897101ea1a0c3d786bd0fd21fac4da80f9045626c207cc6bd0be603e449781310226135c4c189050cda31bc4c941318d7a03944a38013136e01144b88319113a161c3c88367205e0acc15a8479033204a465d83130cda09041478b531305044e08985e70bde0a240b9843510723e8a089c73702b61cd207cc0e5128e004c4db804512e20c6444e8531052203e43c8858700520dd418984d51842056c795402985224e041e6814b02ee150401440f986ce40bc1e6847902ee0c4a07ac9b301ea26c4089813101f224bc17e8013136e03944a3913d0a621e4c0228971063222748cc86d9141a0a444ae8f2b037a053415487610752133c06782ff02963fdc71440f98f5e26d40f189b301ea26c408980e5128e004c4db889d17d21b6407c813f132605f435284d5163505f673d85fd063208541898337102210ec0d283cf25f904fe0898013136e03944a3804512e20c64023813f02e31e441b38eb7205d04fe36c8be9113a161c0be898309ae101c3dd85ee826303944a3804512e2227401d83810f5e1e444da858719162fa436c899301f213c427983cf1d2603a2089c0e5128e011444e86a1152a1b1c08d89b517d21b645938b1b141a03e426a8313103e213c13383d30d1103d60988a950236004c4db80e5128e1a844d987af136a05a44ae80f5125e19542f88319113a044c671828f03a21d74324864514aa1b5c0a285410e5904c64d987af136a05a44ae80f5125e19542f88c6c822726cc3d789b502d2257407a892f0caa17c408986a118d9044e4d987af136a05a44ae80f5125e1d7439786d7195503d60728947002626dc18c889d0a620a445a580f50d0a1b7c61091050a8103d61488013136e03944a38319113a3cac5cd8fb90dd2) (ReplayFast.packedGroup 6 0x25143af807f1286104e5098bc480ff35dc2c484f107be163c209830b109a211403f83fd0ada4e3a1a7c3ff056e1ebc4a7894b042a1284593841122ba1a844a2834f128616245a7434f8ebe08042a2902f186619ec0fc430b882611a44234309874215b45a942b789560852053c0a7076509067e3908883e31bb453d40538f5e014a06dc0db2345014e4a7894b1122085402989411fe225140a686d711fa1af42f9869700b247ac9dd414d89ae3cac39687350512053420380a30b62107c3e881f103de05e4749937283e317bc85a81898b1a1c7a0a6c4d70e6a0a2496c8f2b086e10cc7498fa7159a17bc2d885ad0b1a009a051c4d70bda36e40f740538766050c4a7894b1122085402980150312248c14880a3128a2f240f881f31fde3f5c0e086271e562e6c120834f029a16340a785408147014c1d9894f014606240108923002a050c4a58bb1037a070c49e80bd056e14ec1bc910e83130854185849c81470854185849d0145014e10a83b3129e0c2c0a1894b1122014c051866d031215342a28909128605e42c48d770b1e2d3c2f780850996135422d871f07fe0f2c1e68be9071220c41b3894d180624fa0c4c94517923fbc1d583ff1286116c2a984cb16822422051c3b3129e050c21485fd1296224410a8923052206244a28bc91fde3f5c2de840f0842154c484817920ca21fc2df8175014617b473388310612120432b4421928a2f244a184210b1235dc54e84f120ba318406585619c7e36aa0c4c94f12460a4410a830b112215342b1823f12120d14832887f071220c41b3893f19aa2f7a029c2150616014c2b0894f1296158c265845907fe2fa44a686bd129e248c14883b3028617cc4918e590332061c0f68699037a070c57f81891fca24f22b1c923129e308479586a10dae4eec47e4561842a253c1858053124625147f783ff08b2132c47c8f2b153a23f42ce894286170f5c1f88b231285014e336805308c251840d5862283fb07f420b830b088906be3b285f9035d09ee5b1827b0f81157e07393ae8abb0a5c37f430d8ec20c322aac03f1a41077e65781de896b1d8c25a45518ac6169a08bc563022d04562b181148233158c08c44eb8ac613aa239c56308e5004e2c180128a9f15fc009454b8b42004a087c10f0025044608880128a6b15d4009452d8ade004a295c59b002514a62cf80128a3b172c009451b8b8e004a237c46f002513a6274801289cf139c00944fb94fe1cc21dac30b1065002600483b489f3419c41b41d58ea207521fdc0e7158d04260588108861b0aa445f42ef8cce23a20efc29b03bd00b601682ee82df0c340b7431f80ba0fea074c75d063d001e00380e889eb0f3c390400d958a0032005c00b0fb9134600487da898f002c3b742c38ba20b0a168c32b05a1130e28984fa84ef1d2413b428b89ca0a2a1adc32906b512de3b28b44896b17dc577449d8bea182a226ce43084908062d1820083ff1ebc0ff43b1a81e106a1b8d291018101763ae805c852f425c20d41db9de62f8a0a1c319014d03d62be80128173160400940a79aea03fc1808325121211344a28bc901ea02e41d88941003e127494880a71ec60dc44a7851902861dfc04f81db127e3cdc17a40a78cc2029c14b86c8893b113407f8761128a03d45e483010a32027c24e82fa89571e044a643b1889a0ec44a2444d81fe35d4192823512110ec62898bc91616252c6ba80ff0602146404f863081eb144c5e48d7501fe075c7b180f51616250207acd7501fe075c7b181bd064a24241b880f5252238cc31540f5805a03d407f87611aea0c94484801f06023f5c04f849d05f20ec474d855312861624279844d15e1127601680f505521e1449f40b981fe0c64192890901720c0487782f5063203fc1d38c3a86e30dc43d7895286e31e4c7bd80ff1aea19cc1b88b890efa004c2fd86b71faa2d7a053c1d705561a440538fcf1925125e3bd841a89271dfc06040ff81fe1eda246c0ff0ead098e07f826283b703fc0ed448b81fe1582001c0ff000507fe07f81fe891303fc692447f81fe367223ec0ff264511de07f8fc488eb03fc8f4403781fe00da22ac0ff1a59112607f8bdc868703fc1a1434581fe0d12222c0ff1271109607f88a6884303fc2ae441b81fe273a20bc0ff12cd0fa607f89d287bb03fc4c643d981fe157a1e9c0ff13550eee07f899c876703fc4a8437b81fe247a1b0c0ff0cfd0d6607f89c8869303fc33b433d81fe270218dc0ff0d010c0e07f867885fb03fc33e42c99f361d2a161c4190a9a30fa15bc75f083246cc97642998a16143c2a2902884df443c3d48ce081cf03fc84e80e712cd099e84e923910be3fc4962425f8ec2436c524425b825e1d5212bc6f704930ff443d4223837a05a2072c4e5124203944b48dc7152202f43b38c5d09860aa40c890e705fd039611189d51242030418782491386095c4a9825b00f2024c11482b7056a2aac49d819906ce2b5c3c88c8b01ca14a212dc2ad124209bc46442578492270c06082a5225244741be859b07ae0d2440942498492090e1be824284930304187895304ae01e4744824884af054c464424980f2024c54a87910a0e4bda115c0ff0f69088e07f87230f6908662988540842f23444c54215805a03d20f7c17708e903fe3b580ff0f5a03020ddc931122e422c4c240ff81fe29820d2c02d0f0a)) (q (ReplayFast.packedGroup 6 0x4dd403c836700a609440a182b484a3139410085770a1614243c8825104aa092c81793751d7200ec07d833d00a61d7c2728889088a15ec29e85392326026421f80e3042515ee88787a90f4a465a2bbc0411916142c09e87908aeb121427a45738b2e0e8c43045718f2608aa2b7c6031329158e0098d5501e915760878d5c8a67058405c452f845a1c4c34c44038c5618a40e284028a431a5c23780408a0b1e44058c77d0a55000e05880af0005130623780f4897f10ec2b644bb8dae2f6225cc10f002512de29b822a89571df4060449f97220fd224ec77d09cd02760af82fe80a3193c2f887650e0a3fd404e84b700a2323a24cc32b0ae512061ac8905148a111223dca911e0e371a236c21508cf1e0420d442b8836125c06084218f02085220cc667082b17d463643f58efe03ea1d9c4e51b790ebe819818503560d1446c418f89d2063a1c1c135022a06b4294804086bb061c58e423786fa330c55093c9046d0c26274876322550b7e28e851b00710b162ca9332854303d492d801284f3377468e93030a9d097624b80c08407154c55241d9832a0f1a0ddc2a906fa27920cac17702e620d20a0c37d054a2cb2096c32b054613cc28c8079013e01b4902405d80ba016c02982a3042a043409685ab032a05041808fd71fde2b240dd86a30d5e1ab44e2891b081e19ba0ddcfd70b562a3c4de89bb122e404c35386a50cdd0656151832b02831d8410a8fd7013e0fd417c410d9826085202dc05d0f5e1a840298141075e015c02d82791986041202dc6a100ae080c13d8761075e432c010830304ba0a8c10a87ab0b524d240ec82ff0a4e14bc29984b90ea6085c5649427021a27f40f8805b07ee00fc0ca82a10f79016e2848587191608cc24c405780ae016c94741418f5e0174029910f0a261a843b08215017e080c0a086d70e3a128426284bb09820c2416f84e5187a30cc2a1809f0376322c9ba8791093e0d9c1eb8505118e4d242ae844f0d4650c430282c5126e18ac0f283cc8377085c35082a3007e0e0c9ba88810b0e140c16981990a4218a40dd82c50c0a10ac2f742df81d2080c540810d08520d3c16282df21760d744e6891d0d5216242f78d77010a0daa1aec6a3138a01fc314434f8f0226f2086c0e9042e112c086858915810c263d387c08283443c35080bf02810b7e14b83250d462472162cf470d4605e448e41419f9a041205fc761065a1d84151821502821c4457f87a71fca05ec05f82f9030a0d742fd818d0d3a11cc01e8183022e05aa0a0d10f0ec20a8c3d591b324961d345838697030e0894236804102824dd203bc4190a85017603b83f500b9080e20d83e90d460cf202ec0530546017403b86a10ec2080c2fc81dd22560bdc92f890119621e445c882c520fa065a101c05d0ec244ac2758214825b269c35189a281d3230c4cd405d80ba3c6c65890db007101de02986a100cf17dc38586990ec20a8c3a9831f00ce46cc03b818d24bd019e6d0877280a7014c31283b3112208540a18203128203a44a483090cb219844a78923069e019c4a28fef07fe1e044a685f70e1601bc0de8fe90246410430086a11665048e7f7812318d23084795856d165e1492091cfef1fae133c26a8415108e11a4193807100ea05dc2c68123025908fe0c686990d3e1b0c25f847280cf014c101894106120ecc0a186610eba107486a893d047e15342fc82df00ce14ea1a7c0530406250418483b3028619842d48bc9083a435449e823f0a9a17e429d82df813e02ec16f90c30e1d0c2610a84ab00a6080c4a0875d042a17dc38591310c8625141ff8fee856f128c20a8847109a214440080b300ea159c3c0847b08cd03a610a80530406250432980e9095508c626b8c690461080e10a8203095508c62cc86dd16a106262c5818881931a9c35281770f760c9c06442038766050c0298625112208543c986830f5e253c26b82310b5216c42d68bc9226a0e2415b86a11f360c244a185890896080c2f7817711a50c2602985f70e16016215bcb5316a20a243f342318f5e0ecc0a1894f00a61c2c2fb86830c4a224410a8bad159a16240bc89431212055c4a28a131c42152445d8c6a82af2b340b98bad0b0e135c63482151b721e4c7f784050f8a1ddc3f3826d2121053e20a808b0fee2132053c4850bd2163426840a389ae2b340518c6902e60c22029c2b700a625244a582150f0a24fc053844b1fe2250c4a2875f107d029e210809f029e1b5c053414f842a1e1449f894b112218ac31481bd069e16ac3ea893d0ec23002053c2150f0a24fc15b87af129e014c4a483b3014e252c44886e30dca053c2d485b1179216ac2b28fcd083e104c1a7893d128618b416c8d7709e20f7c13e8440829f08543c2893f0f5e253c0298949014e252c44881571fde103c21b81310292053c56741318dca1b8c41c83a1107a08c430086af0e4a04c221bcfef081e35dc2c78e3f08d220e20abc2b70f5e253c4a586e50dc60ecc10a89450826250c6bb85890b1e2ed40ab4421842a1e1449f82b70f5e253c029894907661a0c4a587931fae25141a7862913d61b5c3718413128635dc2c4842109e20f7c1f3858f0b5220e41de880510a2047c1464421842a029c7eb89450ebe1e1449f87ab1f9a0e2416e893c88271d7c209434f842a1e1449f8941069e0adc3d7894f00a625244a583b31122) (ReplayFast.packedGroup 6 0x39e073822a849b056c115847d154e2aaa0adc4e50a1e025c13840bf82b610ac05f836706fa3c8c3c6878b049a07a414c87af0ec21764128837b07d236c4222429986fa11d20f4c09503d109361ee8475042a015c1e98067059102fe0ad842b067e1d840b2824d1752176202bc057017d093615187610f5e0fa4462837b0f223dcc350809705a60b3c14c8329088a061414885d9049a419219fc42b018208ac35b8504861b1e447b99029012e098a140c8c527fa0084151854521aa0c0c747850709fd094e791837d195e1b441f985f50c3e143a126c7610712497c3d586d70e5d084618683a919a900ee1518201119638842a286d5236608441268253007606443d28281221d0c861be810484a30ca4128429989ca0a6217dd02904c50b2e1538f73012e0a6e16982cf03520d0a10fc46f0541056e10f83e90856059420b80650456056c14d8ba90f1a233c2228291054e2cb451081991ea20d6214dc095082e23241e9829b06fa3c8c3c580fb03d20f7417d82a705950bee3a68749115e111418d887d06b20bde3b9870b0d290b2e10a8a2105933fc41ac429b812a0cf43c886a105360a9c2a98b2d0a2206641eb860885371e441f483dd09ae0a9c35083e9050a3084222415b843e10ac115815b1752105c10a837b1f321f642ec415b843e10ac115815b05130854121c78501f5056e1be8b911ee61b0c0ad8097068606a4689421f8f5e030421586b70162127a104c8cb043e45748879111279506be3ae81af0f5e0a940a08285030a0c6c5b940e189ca1d7c07081bb868634fa070c7af01c106be272912682cb0a6c0ef85f50486025c54a93750f220fcc30f40e78d8e0a6c9ba81df0bea1e4401e803f05963592032c30100ca039c0dd934904121d840d780e703764d2403281650402008c10487af0602094415185370bea43541a4835a84130a241044295a26e3b8a144c0e703764d240b2803d00ca28bc138caab0455082607381bb064a08f20e9c2510b46008c23e83f3039e06a40d7835b04121d943a183488377019465081a901ce01940dd81d30f5e083c1919358841f0c8c49d41e987da0cfa0e9c06519420a8c0c584b700ca05943ad82a3060232840c2818701ce066401e874905ee08ac8d981d313f22c1a0e9c2af00ba180c0f441b380460d2413f820f03a6407a0b2c0e700ca0a8c1808f23118a0b3c1668097008206cc9a440e780ca0594151830101ce027c1388ca1037603ec0c282fb0ec2124a138c30106f60c84222827109bd09fe0118349042509c6032837b06421114180816501ce027c15182710e8e299a138c37d01f60c04032837b0642111412c849284a31d24128425985461d84128853682cb11c41bd8321088a18340db942b0bea025c6b18f2281cf01940738165088a0c841bd8ca1012a23142a982551e46322c235416581ce019415183012756322c12c80c104e21d240b2809700821df411588b108de0972138c30100ca039c9d58c8b11660a8c1288165012e010410081ae84b34eac64582a30ec209440b28097008208049d58c8b0ec222cc0d74165859e143c1f68f2281cf019415180e702ca111413f806501ce059422287af0602008c12c90d5069250ea12cc165088a0c040328761035d094627288af035f073c46c41658f5e0f7403282a30602078c190831b06f6025412881af07a630ac1ac40e780ca0a8c18080e707a61d9c272875302ca11142698321017a0dea0b2c0650ece0c04892802304b20df446382a302c9096618084de82cb1c640e78ca305f608240b2827107710946151830123ae0b3c12a8c8b11920dec19088c70889039e060877d01820c0429584e701ce025c04a837b064211140fd82a10ef6106c7b9846f1e45039e273852b0a26030403282a306020b3c2878f231d96126c00980f502c62e945ec849680cb039c03281fc843b1e0427342178dc629ea0dfc62103320aea0d3ce890f2103a645187230591023614486a101d2258c1d8808d072634da074c42b05121a8402e8319034e0f140748b8c834f26f41c4826904da18ac4e290d5134e16ac28c809f0c0a331c55a40e9885601740d380e92722085a046c42b137a069c07486ad0d5e228c1d1882d066e1fcc144896307620e4c5c383c502f23d1c046821d00a60ddc4678c7d037e24d2046c27d0119087618c86a1056a0d9c1b48791042f054c8e741cd8b6210d2039c39300e506b618c8fab0e81069e5918214828f16ac3ea40e3842a051c071810c828f261410b860081c745ec26b843308722b240a684070db22a3c37280a31e8e2bd430286010b6242d42c69457004d0386272854504020a9c05d8f2303660b4c04cc099007502ee36a8576813308042a2875f09ca08742248099017609643c68250817703fc02980790ba6232c2a284e5203637044b98927192e255204ccf231a7d00ee01d82010f5e15143af84e5182e14f404c80e3034e051c79192431b024f945434099842a119c60b87af060615143af84e50a7a14e41ff82011196138404c82af054e025479181ad1a7e008423b82e708c2016c3d583d70dae18046684099982e0c0c2a2875f09ca14f401d8079042a014c0a180991b8202ec070828b022a118451183d7239d038e01d875f09ca087429e8099003e0a2c07181a7039a0a54104421da21e0a5410e857a84a31394100850b0f22)))) (q (q (q (ReplayFast.packedGroup 6 0xca412c405d802a00ec00687610f5e085479185a304a60df41b380bf00ca2b2404d831b089e03841c4805d0d8617642fd82f7142602647f8890f131636c4494405d8ec2085415182af00ba18041eb826308fa0b1c5098b5705f10386a039115203a241a04dc32903a5003607080151e460034100842908f20df41b38065013608f43be822b12fa26b4391838d1be6029c0bc8c89067617b2070c0151e4600341f685a306fa139c28782a108de0412062c4cd0b5a17b202ac7670659003600a837d00760a8c00681050ece139456c400d802a3c8c1be836700ca0f6402a809b047a1df44be898f135a0e342d58fef1fae3afc202800c8137394c11e40558b46139c010821f0a1500ee00a8f2306fa0d9c032803b042a1ebc062820101c2505402a817915920f3404d870912b62ed42df8c89031103861e381790f0a2432062c01506fa00ec3d78065017e0d9c791802301c250540bc83cd050603dc05f80151e46168c129803b0f5e008c3618385030608541be85fb018a045c0b58a150d2e061c0c68ecb1de6098c03782c704fe099a070c47901c203de27289e881c32b241269115078a0f1c147817903de3e9c4878e551225026e1c5809680ab4ad44bc403b802a0df42eb8367017e00ec3be901d124100ee01180151e460df42d1838509ce11bc2b1402386420052010c4e703ce142a00ac0650046008402a8095118a154c15381df05a60a140cc8187007608543d7809b191616942d189010f1214341eb801505860a2c2398220802b085400a87850c0a25ca00ac063163a05fc8a180f70c0a00544df8931255e07ca04dc02100aa02540ef8023054e0a1401d87af0f260b4c0cc8553118a1a0c05f80650f2214443f286a107ae18244af89bf12624abc2e48b9b03da2cbc1358310807701541538285004202541698187118a00ec2958c8b0b461e24115809b057e1df498540df89c223e4388869a80ab00840f28054812f24347cc896e80ab00843c88f7319de1a8435b80970076015415182d3059e0664194818700d229bc3018917137e24c413a89728133271c4ba893304ea246202ac2cb004100ee02a80218046037c10a87af02ca008404a8553054e2cb40cc803b120214341eb8605069d00ee153809503d21e442aa86d48043037c0b287af042a008c157802100760a8c02e82d3033202642c38c8b0b460a043018c19122d026606f81650f5e00ec01082a3059e0ca41698199055e017405f87910aaa1b540c2818b0936485c2888a130132180c17d40998ec2085422a87a716ae21aa01dc02101be05943d78023053a02643c8803b0a1d02663a8829a80770fb44f186d48043037c0b280230076322c2d189010a0e140c010809904e100863d782a327fa14dc01085f904ed00ee06f81650f5e008c3c882e70076038217dc9bf12622a3c5cd42e781be09c4108810484e3037c01a8079042a039e3c0891b153e269a06fc02301be02542a982a7165a039c0cc82e70a562404138850c85cf037c01182a7165a066404a80e70aa64ca428884e704e30f5c3be918681bf037c138829d93c6322a138c02301be09c411580e7017e1e449a886a10e7e0a7415182cf06520b9c1eb877d04a10b9e010850f08b6284c75089fa853b0a9c14d427181be039c27387910a1e1a841eb82a705a6066413882508533004c6ee854e84ef0c0c74740df81be09da13cc921014e2ed213bc097049f08ac5558790841b029c2f341e789ce0a8413c850883771df4008409b854a33dc1138061013611cc14a40238376008c0f2cc8b0d8a093a0ddc0df004506be6ab890f09ae24720adc09f180d037e0a98104816f2b242d785b10b5a29cc4908969139605e460e80d901be028421782eb0c59029e2d585af1359008e0118cef061a029c10a802319de1e4435b86a1017e44a405b847d03ce22bc0c28199063609dc3018140816f02dc0114141930a268c7f889ba816f33bc14c40a7804601563c886b70455008e032815b0f5e05943c883b70d42050415188c50ec2008c27290d51c420154131850900f206ec14e9427035e180c0cc9243059a029c3d4852705fe06f44fe8a0d123a262c4ed8936814f059427287af00ca43540d786010c06509c03c85130ec20b5c10a82af041a150c1ff84230942131405b87ab07123e5c4fe81730c5a0f2c0f280a6853b01e435088c521aa1394289876105ae08542d485b10b5a220412f80b707fe150c1068d3e84bf2624a3989cc816f02dc1828be9149e366449940b7923a262c4bc80b7126d08363b0809f05ce1eac36b830516ce24720ddc2151562097c08a4023817e1ebc0b280230ec21a8410a81bb142608341a4835b0b563fbca138c0913fa4b548b9420d8e9a1a3c0ee831b065223620ddc2a30a6e015423e4141828204120d7c985137e50e4566414182b605943d78791017e0a940a0912909ca38843af80230bf20d2450081bb03520a740c8820c82830a940ad87910d421ebc0b280bf05f60a140a081af0332180c8e042fb8d42085417d80790abe0cfc812847c867f284c2d58781284d09361fc897882b7039c3c886a102b6270c300860307ae0664126415b81ce1e441158aab0d42056c553819904e3180c8be415b82b6039c3c8822b155611f47658270853340a43c8415b81ce1e44115815b0d9a0fda138c1050efa12e2128c6011385) (ReplayFast.packedGroup 6 0x11e0b387af042a13b47f78fd700ca011c0368989012a261c20780b12496255a058cf9f015e04c412d4047931627348b98ebf1b720ccc0238964814f00340a180210f5e2b8c10a878100a605642b285ab0b6206744c089a702ce135c2f78177012a26940a68839064e026635687c6812b1d745e240938b7a103c25f830680db08540328fd71fde2c2c030406582ee16345784061842a36e45668157080a1f140a480c8808f3e7c018402180ca011c010897d138601843c284e680c300341b8895312fa0da415a807900c2151428587850a550186006837112a625f41b482b500f203040b3822b0e46477c0f189ad0f0a3e041b488a909da14ac2858553124205e470c8b470162072c1c685b30a7d008624e804707ea1df403280610a8a00340a180470a5600842858079162e1dfc35b81a7127d01863be800d0286011c03284ed0a56041402a8c3b14ee2c5c3bf86b712de25cc3c885190252059c1b3809f01620acc15a816d02f2294c03c8b9f121901563bf92c0808f003402384e709ca3a840a9805512a622a41b8822b135a3fbc3c089d10d6e1e4419c83670dae1bec89b82b5023a272c0a28e3f1f8e18ca02ac49d008f019404a822b008e0804072902f00aa01b42c38c8b176a16a43c082ad13a2089c04c8061226d01b604a804700ca08048178eb30f220f5c350825080ab020c02a4047801a02541b889c304561c8c45480c112a6019421489ad00da029c3c089d10d6e024c19989cb0b7a059c05b89210aa6019c5ed8dcd19161e340cc8047127502de0bc80ef02ea0dac2f64093814e26b40608fef115210a48c4855300ce059c2c38af1041a05dc251836b090a120c300406d935a0304454800d12a613b4295806d012624840bc80c312d20aa405b8389273a02fc68a40c382f202a40b38155016101562a2800d0a56024c02a4095812a1df40414095812a125a04cc227040221547718747187a11ca04ac77d00ca00342958083012602542a280559d660154285409580ca14ac0498083001a050c276806d012a2b2404c82a9016e0e243bd918b02523d1c05fc3730161024e2a982030a1640bc049824e816f14ac00680b7205e0e041f6820305c502de295824f021e0d7a04cc00d02861dec4d38963232a145c7cf839f0f3a15c418b84af009e37aa04ac083001a3dea041c52b04561adc3c880f7205d01b6295800d0b52153c087824f06fe40bc1f681ea80cb0194273806d093a0042036c06509ca3a843a680830456263c4d6806d045e1adc585863e81071274032c00d012a026405b895301820dc44be89c306d20ad40b387851152254c276852b017e019449085a902f2020c05840b78efa025404c80b71906041205fc52b11920ecc76582a0816f02641fa800d013214ac07f8105162e30ec35b8791146a03aa04cc095001a026405f895306e20394115811113a21adc05b8767107d02de4e880c1131e05e4062822b0e46270c454896902ce045c4e5823901de02dc09380c30c6902de06585b1086a21bc19386b10106163419880b682231e0404c40f184d20472077c58b26cd02fe3be8099812a0034276852b00ca16a428e82df017e02644e8895311520dc407289c3176a05e438d80b11d7a04ac15a4099812a003429580650a3a0b7c05f8099092d02fe295822d04560a5435b846f206102660068143012a14ac03285a909da3dec3bd88a3137a059c09480b11e8e23240498079049e0d9c04c40b18bd2399c2b9406580ca153c07a85491cc23b2c131409581620254008877d012b02c4082852b016208ac00686b70f220d9c6428095070e280c125825507ee143c284807907b203bc07885fb142e1cec109802523aa03ec49f8143057502c611580bf0a56322c08880b1131e26b47f886bb1395044605f852b05aa02c405fc22b017e1adc3c8902f01ee04444c789ad1fe2272c08bc6fb067104463be80f788de004c070c55d022244da05fc25d01c227443c080e113a200344a981431386263c38d89ad115202fc1278367205e11e415a80790a1e3b2c07a85a91d7e3af471f884081c31df4006822b017e2aac127902f01ee142c28783d907ae3b2c14c849501ea04e41a8835506ae04442918431174a03845c2813d022e06645bb413d848e0bf43a24117839e0cbc6518747032d03868a1847f2396196c07040f7817e093c1b3800d00f20262070c1d10c8d02fe08782990a1e142404983d88137123c81740999ef60c6415a4095827a04cc2878ecb002501b610e89d080cf080c45d903080cb139c76680f480bb11bc04740559cc20a62011c4e7027a04cc14c850e802b0c9c039400d817e005479185a304a6003404a9129004601541518ca10656066402e809f00ca284c4d18cc10a1d01967eb821480bb1d840364055817e00541be8f230b4600340119129042a406403280151e46168c00681e900461ebc1be81050d06069401dc2150b5622544bc895512d610f40ab4023802a3c8c1be8023045606ec36185a309ce11bc07a801302c644dc5ec400d802a3c8c2d1825306fa0194157803b054600343d7805d09ca080402d805521aa388407183d70a1e01e438c82c70366134c04f8b67035d017600a803b001a0e140c187610f5e085479185a304a60df405f805d07da008c36185d900ce1d345098099022e3fbc7eb83ff013e12240b5829e8133)) (q (ReplayFast.packedGroup 6 0x1ebc341875d042a1e144b7895500763fbc04b855307fe2f6c5908a5280cf28842fb870b042a064c8cf8a150d3e00f425e8472808f00140824037855617e410a8fef1fae0ffc04f837901bd00160068021042a1ebc00287490ea2139403380bf008e109419e83d307d2123401b835900d2105c28b804d825e04247eb403780a618943858037193a2f8c8ae83ad097a031c03780ed0889011e05f80670852001427287510e921d340108215001a050c50980e3150201a402689bb12be3f5c0238fee80d308bc3d7800d0752403403482f315fe1c448178a1b02be109c1f6808f05fe0be447c81cf068a0c0c6cb404d8042001450982151fde003400280bf00421d343a480670852284c272814301c603f43d78a8100a6085407b842902a613b46fd85ab1fae01344b085bd016e103c6f183070d4201f43c8819506ce4e02026c0651fae16ac6fd83ff1f3e02bc1e4804d25b903f60a981e102f901362a98153003e0134350808f0f2223e46a0902e809b013430084850cd503de4e38965008e3f5a071c00d028608bc10a84ed0c4a1c2c50a900d193a0ce45f18381071245743508463097a2864250864d020206f42d58fef0ace162c27a82db23b102fe010821508ce00143a484e5001a284c01082150f5e3f5c303809f1fde019c21487510e9a014c27680bf182603bc1a780e3008503be10a83a905fe063466a83650702292408a40e38b561e044e280b1881e02c205fc2151fde0ffc7eb809f16b2037c1a7821500a6304c3128fef07fe3f5c30385ab085213b407180cb0aa602fc4b180af01de24d47f782bd0b5601946fd81230b9e0f3c2c58df081df007c33088cd0581038e10a80350f024af206fc1dd0681019e00284e50e921d3401087af042a019c07183d307ba3fc41ac870b03b6037a071c00500ce139401087af0ea21d243a6800d042a050c50980e31fde0ffc06f8141042a3f5c303809f1fde16ac276806d130e02dc31581bd0faa31e44ab40e3842a3fbc1ff917301bf01bc38581d10636190a033c00509ca008410a806701be0f4c16483dc81bf019c00280210f5e003410a814314262a047f785ab22e601b4046406780420854233800500421ebc10a800d0286284c06f889f130a019c4df40df801a050c01087af000a284c3128749042a13b408685ab1fae3fbc303806d131202fe40d87070ae902ee10a80678b5601b2002c021000a1d7c5e28066812b06542f785ed0b1a0252033c06708da008204ac3270399019e01080050a26019c2098201205e15143af87af01760ab4104406780ce00843d780951502001410a8985137626fc0a680df151d019e04a800d000a00843d78053042a019c06f847b011a2a046098dfb0132135c613814d042e1b9436c80a3032a258c2d880bf0bdd019e0108005042a019c06fc75f1789019e046800d0042014c0a187af042a0254540816701c600143af83e31826019c2d485b10b5a309c0a686d70db21eac1c48fab0dca49da05fc58d022502565578004811b1e044c44067a84e1a8c118400580420034002830101fe2f7c15481910a6d011e11c8108800b0084023800507a611b419e848d00ce492c20b4067842a3fbc00680530f5e0ffc5d1837b0aa622ec6e6806717b6111464585a50b461e340cc801f044e037c45c845f08b2081c2838f4c800b011c01087af001a014c10a8143017e00144d189a91bf63ffc04a89a5011a492c4ad407d8d4201f2046c89b0472030c2c3808d1226154c033408d818605e404685ed0c521ca437440c38bd2179c5a784d5032902360bc81750bda049c2a084a30dd500160068021008e050c05f82150f022b8c0468005137626f4061924b12bd030e28b840f0b7a1f547cc878f0c56245c1c486d70aa622ec033878d03f1001601080ef2496001205bc517081e04c41788173159d00160778021011a00340a180b7042a02fc0298047018600340a18021042a145c20785bd15c61e047eb8429068e014c3c984ed00ca37ec05880171b9a0c1c356856d07460014427843b1c7e01d41fd828d0b0e019a061c51707fe3f5c04f92dd0aa622ec0338dcd17b6161c645878d018624ca077c021011a00340a18ae3042a1e0405b8053008e02fc7eb809f0a2e10a427689c5081e02c402182a90ec20ea4a278536811b008410a8781016e00340a180bf0a2e0ffc02980471fae027c3d7875d012a26f40b38065011a258c15483a9198e0be41a289350aa63732046c9bd042a3e7c95e85531b9a24d4330801f16020b041eb84a10c0202343569276816f00340a18021042a02fc28b83ff00a6011c7eb809f08521ebc45289bf0f02059c4e68095138e16f405b891d0aa6019c45d8dcd17b6161c645878d126e030e0cc8af10bce089c00f816d099622e407e820708bd02fe0068143008e00843d78053042a16a40ac85ab0b6216b44d187810aca269c04a89a5017e04bc9c0895b06ce3f340318afe817f37ec44d84290742107c42480a70c0618040cc84db044618b2053c56d0d5a115c7d5817706ea3efc7b740478042085402383dd07a63fc41ac8781012a106a01bc053060203fc18a803717bd011e053800d028600843d78ae3042a1e040238985134626fc5858156808f029c006814300421ebc57182150f02014c0b38047130226a44d38db9175a2b342c68173064e02544d288390299) (ReplayFast.packedGroup 6 0x8e46bf80ed809e03ae0ca88290105039e3b38b63017a06f498e854281cb45f491884e90b5208ac00083090286025c3bf80e5018a1dec4a6919512c60b7407c809f131200ac24540e585da039411a8e150af10396245809f207502965b280a481c714a426040df97ae071a069c6290b7235fc07c81291eca0c9c3a588470193136c30040c78d7a1a6434b818723d63962062c44d112102fe82e83130b2639da058c2f1019e09b407840a58e360c4a050c5911cf102661c0811505e5025e0008cc4812725f48498cbb048a254a046c41d2021020e1e590b9078d01ee25184a50a2d00fe4fc8035007e4dd2036c92b186e3d52033c00107124654006c2a5001901866618237030e481a02fc33507a9016611a896880ab1fe41d083930165002600482b2808f0c3c63e403b99e21f9a01bc5c31f0900d64fc852080432d34678801784921bd2006c7c1046d00160dc88968003003410a80050002005c23686bd0be60fc4693869915fe1e7c72c81850f4e1b5c01084170046090a010c1030901005e0028001001a005c14485f30d7a008401a84e50ebe2f0201ac35907ba0f4c2468b0a80431c2c19c4017800a11b4006c00501820fd400280c1001a1df42738082801b0974002c00d000a014c3c981430002005c01a83f102061ebc01086bd0be639644828d2703321a6436b8aff028a29dc59b897512f2249c1488b9b1e5607b426781c10386033c46b4035802e00340028053028600040108035006e00ec0d285f314ee1af410a897512d6053436b8058807708543c28ccf12e900de00281a5001a050c0028017004200d400086bd0be61c2c34c889512d602ec50988d4806b00143d78017193e0852010c105002f003400280530286000400b83f100421af42f98f6d1cb2349c3cf8aff0f4e06640c28023006a09cc031855306ce1d6201ac5f31eda1e7c5e040238552451c17f40218002005c1f88005001a014c0a1802100461d24272903302a6066413987910aa60d9c1d790170069008e010801702a600041f8800d000a014c0a180ea8043000400287af002e034c081800d042a050c3c4878b098600843a48751142616ac7eb8fef013e181c07780f7004600d496e815123324af2011c3f10aa613f2010c3f1042a38e4287855300f208440738034802f0004006800500a6050c00b86bd1eda2bfc0119033197a018a00bc0050f5e00340a18001002e011c010874d2066054c0d5879106c240bc1f9861a8043001410a808d000200340a1800500a6005c0238171191608cc2c387af0042085401b875f00aa00ec569814d175a1b5c36c85a91f9a1eac4b18af5071215240ad938680ab085445089c7138a135c5d68c1f169e17bc2d485b1123203242a48e0516a6301c4b083c1013e4e1a01bc037113626944d489a70d4a115c0a64021842a019401040478f5e085454a811b011a011c0108a12808f2a5408d86a10f5e008401b875f11e900ee3d7810c806f26944d483e1134d008610a85ab1fe23f5c7f788a100c2271a00bc005001a014c0a180010eba00842e084e5142640cc2ac81530332185c3c8827306ce405c01b8016804300143ae80010f5e003402981430d422a5408d85c109ca284c010825f006e113401d898b1252255c09f8c211f3e086201dc44d042a16ac0368db91d7e24dc4b28f9f0639008e2f980530046322c42a879f1789008e2f986bd0f220d9c81783f30a1e01e40df40218caa22aa002c00104561b1c13080230376008c010800104560034002897d23be2cdc333819919760412002c00d000a008c295800104561b1c3c8803b008e147428d93770209011e642836709ce153c07a813300be3b242a1853b0e8e1d9c2a482ef0bae009480e890c807701543bf92628047000411586c704c2008c010822b0e4600140068143000200ec27280471152263c4e580e502f2031403389d10be631744b4823900ea01ec1ca80a5270d01ee0278879080501d603d80a101b1019e3c08022808f1df4011403b95361df43e1898e80470084000822b0d8e00340a1852b09ce05c2010c021001a30ea010c00d12a61df400684e701063dea002c001045639d40cc80210046001459b8cda804700043638401205e054c3c84021800208ac00689530efa001632786c71cea10042f881030a56139c3c88ce904aa008c0998577057e1bec2a7852305d100060108001000a0a22000c005004208540008068805311a421d802923d9000601082150f0a0034010821500a600140a180670076041434187af15021e4c4ba89791bf600043b0832c800313b44b780470b563f5c0328ff10b7a000403a8e3f060e15b415a86a10d5a213c1b387910746161c146407d829a1b9403e404792de16ac7f78fd700ca3fc4049403b800a003403381430042014c01d80471502059c3d782150f0a25544ba89790472025c03e896a812f232c10a820108e615143af84e50bf61d4c0c981d517c21a7a03ec4d70132085c04a403b800a003403381430042014c10a844d008e1a0c3d78c9f0f0a0854276896f12aa00ec4ba85ab1fde3f5c21480b080cf0014010821500ce01a63c2897280cf0084002806721aa08543c2803712dd019e023802100d213940334069808e003400280210286014c03485f70e1608545098fef07fe29f4037818d047e285489a803d23b611ca034c5f70e16))) (q (q (ReplayFast.packedGroup 6 0x34115877b0042003c4a98e7b139625a41878239115200ac49d92190a6229141ca86ed0ab500ae3638418801f08ac00686c7001e0f5c8b4402192d208ac00686c71cea2ecc0cc83d7001e254c97a80d4801f13c400781048037000490740198ec6086a00ac85b09b1003612e802113a21e040008021133e270c4e888a904561c8c006905d002a050c4a9801913962d9438d8353064e20a4015801b127600c4490805912761c8c8da8293169610d437681f10c52263c1ff840d0ce6153400f800703ea1172018c087171e1a4a015c99f1152417405287f916ca1c6c39189ad0a322c2c536898f06d617b40b98179032a006c27d89210dde24ec4b480b3003e18ac339832f1fbe32b200cc021002a254c0a18001133e003482e822b0056267c4e18d7f1152059c19387cf06a620a4391801b12762e2c4b48031124200641a5898f01e628a452f8b8f08720ac42f281ca806305e403a8bbb0c6e2d0a015c021002a254c0a18001001a08ac4cf89c31afe417445489ad02ce145c28c8723003624ec5c58969026e2e8c4d680af1152059c1938313133e00c4005840b0886181421a805505623f1c8304015801a0004010899f13862744454822b0e46021408287831afe2e5c00a89cb00be26b40158179124201dc019893b12d24ed489e8a450dda065202fc9c3139635fc157905d115229b402f892100ee24ec9da913d0626195c15c83a080bf272c53689c31afe41744548ba30162019a00ac0010042267c4e189d1001a02146bf8105055e4174454822b061226b428c851700be25a48c480af026e2e8c03b80151276102c644864101520b6485b40858002267c4e1822b0602083c192830f124225a45c582d1139600cc4d684470a2e0f5c07983ff0ce6007c26e403389d2039c13d82de80570d1c4cf89c316ca0abc82e88a90bda00cc03080ad06d62d744b4400d800200844cf89c313a222a411587230056272c5b281050f0600340a18f7b1cf61c6c0528353064e006c41487cf1276025c3498921010a26b411a8969236a0a4c5a583a10dda3e8a042ce7b014a200c38d8b65066e16dc042810b0dde27ac80985151f5a1102006c22b00020034107832500ee2482006c99f13862e5c3c189cb16ca16a44548723001a248403b893b276a44f404289ad09d2039c4b48d4d24321a1c228860e810b16dc53683fd086a065442e856b03350036157899f1386272c5b288a902f20b1400680330cae0c9c4d6824109c6407203bc2a506fa0cd48e690b3059a02442948c14801b0d1c15784e90a26267c4e18b650b5222a40bc80cb0ece003403083a7074a1654042803909ee0364079809f00ed032e4e189cb02f200cc5b288a912d246d406580ad064e078c90c81f71a99032e0bc8595010a17bc0b7815c815b195c1a9910080c30abc1a3800d07120392019c6ab162100ae01089c313a200044cf88a904561c8c082802b1716083c49d93b50036017c4a9401b9afe39ec114819f00660cdc0438605056621743e8801a80bf1d944cf89c300c22e5c1d383a5131e1c1432c8b7880570004010899f138635fc454822b0e4625a4187805f09d20c247bd8e7b02ce00cc19b885d0fa200ac114819f010e1814159801b89de006a015c8a9012e263c349802b1241025e1f28a291686177c9b9405f804225a41878001133e270c6bf8105115226b409b85b3002a2f2473d816706260c9c1d0807319c60f2c2f08124802b00844b4830f0002267c4e18d7f13a222a41158723055e0a941be8b9700be24ec04b80150b2a05dc7bb819b07260fba00ad3b5002a02a618782dd096602bc143409781962a7c1a1879a80bf263c32c81e3012e017c490409782f202a43e6406782f2140480e40218efa45f400080d30042331482e822b0e46025c3bd88a3015a35fc033894d01f2059c3a58bd717e21a4c11a891a80cf00040698021198a08ac3918097020a1dec4e28d7f015a13a4451905d0efe0abc033800d074a0b7c07382971e8e03962298657078d02b60698021000208ac3918cc50ef6271437988a320ba269c9ee8a6d1afe03944a681670e9649dc05681b481cb0004115872301a6008404b8cc5020a1dec4e286f327ba269c6bf809f20ba0aa43bf80e50f3a18ac1c481bd046e0cac17a40e5855e2714115879701ca0c0419182972166314429482d081cb29b4451845324ee195c15c4097998a1dec82e88a3137a0ec48ca8963138a35fc3ce8453073e1bc490c835301d500868be80d3012e00843bf80e509d21dec176897681cb034c82e822b0e462a4c3bd89a7020a4f7428b809f1afe0ffc072894d01f2059c4c4874b0cb22f5c49a81d711ca331a072c0d30ef635fc00093dd013e0414154905d0456434c030837d126a0e241d283a7064603a401c8b0f0c0626240cc8f0105ca0b32010c02104561c8c82e877b11460ec48ca89630f3a0c2436b894d1afe059c7b080f90e9606f44c48bd7218e24d2010c62504561c8c3bd89a7076246544b185170f3a12bc010406185520df403040d38efa45f4000822b0e4603940778143198a16d43ca877b1146253406989c481df45f42dc85bb01ca00042d4923109d233143ca80ef0f321d9c157877b1146271431483ff0a86039c3bf809f052e246c7a38d7f01b2114c1e380850cad03be1158723262a45f43bd88a30762258c4e28453148a) (ReplayFast.packedGroup 6 0x18f409a814b0aa1004e3be800f800a08ac000800f0042006c00b8025002603ea00bc6b70831004e000822b000a003c00980210036050c15580190d6e25f449f92c112de020c03389750de6005a00cc4e90ece2b7a00bc96d1cf625d444a896f24c600345368665086a32ec19381991629004e0098475000208ac002800f0026006c00b80250cce1dfc0498968802f050c2eb80050d0608ac391800112fa255444a896d127e3ec46f68f6105ba005c0de896f003225d490c8239124e013c333879d24161bc4214800d0ab60dac68140198df6006200dc5f30d6e424c3328d4508de47ac9ba8de70035003e00780c107ea004e11580050d6e0174002822b01c200da007c22b000a00843418723000200c4454899f138625f4007814312a6059c6f68054801f00c4000899f000a270c115800f004225f402f89cb006600ac1c4838f071a00bc82e80130b0e027403a85e7094e18a2009c6b726ea00d4237803d0dae1c0489b811d05be058c0de8012807b1adc055402f804225f41c6838f1386272c34187230b5200d42c3854b0a520104119803d0c5212b40fb83a100ea21bc42b802f02ee1ac4587819a807b12c412b40358d6e00f401f86d7037a0472019c03104560014007820f064a021449085a900ee0b42015c2a3133e270c010897d006a114c01580330b0e1e345da8921065628ca019c9c311521adc341872326ea11e4237874b0c020f5c9bc80f28057270c4e58453004225f401a82af11521adc34187230b5200cc08e8629037a12b401f805900ea070401540598b6e02944d6403f8d6e4dd404b803d08de14cc89b40338b520a8c4e586830dae00f42c3854b0a521e34020803304ca0f2c0bc89210656514a019c4b1115202b437b85b710ea26b4193803326ce2482018c22b000a003c01082d70d061c8c0008059072249341cc889512da00fc49f808312ea39ec3cb8d7f02ce00c201fc021072225b41c88021007e25d41cd839907121adc05487970c5618a40de809d26ea025c23780ab0e0244dc16f81630027497c00940aba6ea11bc5ec409da0ba161c9bf8074812f0a8c35b9375007a11bc071913701721d2404e40758a9614a48fa80ac80b308ac00280210d6e1a0c3918075012e050c3bf8973127e225402c4097812e01d41158005001e02ac19183250efe008435b8927121a0b4423780770b5212ec3ce40ab80421dfc05540ad874229fc6bf831281570abc4b9889508a635fc05486f30f3a4174378865703b102a696080a589d24d7204bc22b000a003c01092930107008437d805f05562f9427492c10a8e1fc203bc46f0a521adc01e80e3017244dc3a4816102f500fe35b86fb0bee1ee434b85350a5a00f69ba803d01c61d3401f407584560014010800125c9017e35b86fb0bee296434b802508de1ee4296937480431adc070805d006d006e2a58040801f0014341822b0e46000401088a9133e270c4b4830f001e272c00d85d712fa114c43e8035005601561b48d7f04164fe43a58600805735fc015403582ee0db41e3402b89a2008e3a5860280370c3c4548683068e006c4a98e7b1eca1f846bf8352801f001411581ff001e00ac8ef4021800a1a0c11587230002008c01a80210bae4b940a180c50efe25544b9893f12ea005c16e8a2708a635fc73d8239009e1d2c092879d0c021b6c27786f10156155a010c0350002008c0a180c5000a1a0c115872300421e5c3cc922d07320e5c442895912be39ec7b2800d006318ac193874b1032037a010c00504561adc07080350046050c06286830e460084018805512be24f402ccd7f08a639ec3a58601102a3b549fc4055800a08ac35b86830e46005c51382dd04720154027c5b90b760ef402787ff1052020c0bc85e11d6213ca018c0c5137625844a58d7f002e0b6c16e8e7b1f620c9c3a589a50ff620645eb84e9006201641cf81c880b316a42dd854f1d623dfa010c00504561adc07080350002008c0a180c50e4626544ac8997144e114c11c802100ab1e74028c6d7067100860108479006f40bc50c40358002008c0a1822b000a00ac97285d7018a1a0c391877f12aa25cc49f801701f225bc102896a8057001411586b7022d008e11580050036175c0008723001e4b94157877f12aa25cc44a8975061e486487281c51afe114c010879d20ba1bc40ca80ac804316e42dd80ec80371adc070837d17222c742a5852926c5003e11580050d6e1bec2fb8f4b0d3211bc9ba854b044a00d2002c00504b900362c990fa800b001454b8781000b041400d800d0046006c002800113322744451822b001a1b1c4d3800f0b6a27140108143129a145c82e841108122624379806700be015449a40219722161c2948bb50932246a00dc105000a08ac39189d1232a258c1d88017134e003400d89c50056486449a401b855a063a00bc5b5006e1e7428b8b2f19e20c5c00b400f8d8e008473a4005801a003c01181050ef6006c0078051139626b4454822b001a1b1c002814312a639ec53680591616263c02f893b227a019c21a85310ad643ec1934067a86e3b5415c405f8cca1b1c20a405994da39ec45485b7005624ec89e80558a62156a002c22b0d8e2e442c3854b0a5213cc002804080a308ac00686c71cea0084082402389d21d9c5f540218be2193c3b281dd14e2061c5c1887300a23234011400f8036)) (q (ReplayFast.packedGroup 6 0x1410a8001001e0eec21282af067a162400b87af21aa016c1f4835908da015c4fc878b02362c2400d837b088a05e42c4858f0bde2e6c37288770a81006e19482a31465005e0028215001e090c00b800500361ebc00783e9067a085400083bb00061d7c1be82a500c62bfc1378d6d0f5600e41c4801f0fda112c1ee802b0586036c59a816880571114832837a803f006c000801f06fa28640d4834c802f003c00282150006006c00b8242802316b40e64003800a085400780030022090a001c00f000a08540018243004f00141be801b0d7a00660318aff0671000e0078005042a00041dd8417091a0cf401384450f5e0fa400c83590b12109409780030d5e030a001c359025e0f4c92c8b9b0dc6000c28c4019801e001400d82150032090a013c00f07a6001410a8417091a2e8c1bd8243003f0cd40fd401b8856003e00282150002003c00f87610546006c35e8adf00ae13aa012c9a50b1e0082011c58f1ffe00862c484f109e616ac7f78fd7153a03348208c87056d007e002800f042a000400d87af0d7a17cc00f8021004a008c2c484f107ae39640cc81b724ae1e140fe895512ea3d4c4934025800a08540108001001e006c35e801f0f5e17f401290930b1235dc27883d7111a396423181b703fa0d8496284291fde3f5c54e85ab15e20f3c0a4807118c2159c09083eb0f0a041c4058842804b003c00d837d054a035a010c001000a003c00d86bd003e1ebc2f98215113225644cd8997061e0084011909312da4acc02391c5036e19b472c8a4712fe0f5c21986270299008e3af837d01b64722010c001000a003c00d86bd003e265c3d78959061e266c44c821513223fbc7eb85ab0b7a103c0a38ccb255a1b4c1ce896d12560df4152829109922a0a00fc5f30eba1c2c3b98699031a31c48f591688037004c0078105000a085411d80791aed00563c08998802700044cc84210009003e0098011054600140078215003600542798079003e015c3c5878913f20b4c58481851fca04640c0401f802a001410a801b002600443b0878509e625bc2d580cd025a243200dc005042a162400ac001000a0854009801114b5004e0028215002601a40098005001e0abc000801f002a001410a801b0f0a255200dc005042a1ebc27883df0b1e13cc5498d7d14521a0c3c980210a261d7c0118c9f169e0094097807f086a0ef4314801b0f0a201442886d70712047c3d585a9051900963c2897480470c3c00282150b1e35f451487af0e16008c5a785f70e1608543c2896b2262023433081bd031a249c16d8a1517623fa41c9811b004d008e4bc898b008e06f404640218b1e2a4c0108c9f0f0a25bc2d58fd7015e10dc12d402189e20f7c2798a29193e2d3c0108a3f12dd00867cc8fef1fae0194057814e803f004c00282150002162400aca5b0429004e002800f0f5e0abc10a800106fa0a940318aff0026227c4df899512be16241878d7709e2163c5a780150a261d7c13780170f5626ec1c4827d00360f3c1858c1f05c2100a00dc30f04fa18a431682e105d605e416283db0e3e0f2a00ac58909e235dc0ce89a3085216ac7cc8065208200342b0401380260014007801b06fa005427980791f7a06643af86030d42036c56d40158026001400787af042a006c1578d7d152613c427983df00f23ef40cc8019002a2594384895b12c2417471f8c9b0ee1005627883df09e62a4c6be8a290c06007c00a89a9169e1abc03f84570c5100562d58f991fde2a740328a6d1c7e051c045862b0fea1c9400a401f9452271c4d28b4f0d5e16ac7f78525017d006600282a5042a000400c401b802600142c482148027001400782a500022564009801b0002001400787af133608540098b4f061e22641be82a500c62bfc157875f04de1eac1c48017132e04bc22980c3076a16c41d0880d003e1ab42b680950e563df200fc1a30add005e1be82a500c61d7c1378d6d0072288400b89f901b5006e3d78959061e266c44c8215132216ac2e48bad1fae02bc00d8997016e096a00dc215003313ac5104013801e161c009858717221a841be800f1ee6000400282150b1616343d7830f13362264152806315fe0abc3af826f1ada1eac01c83890942005c4cb856f025e114c1da84d0802f0df425a818509522862009cb910d420df47b98001000a08544c885ab174624440488fbd033215ba008c2a3000a00041be83a9005a08da007c005042a0d3c0028215000204143c0837d133235dc03c8fbd03320d7430186a11722061c1c183ad1985001600784ab0022003c11580050d6e0004009899f0b1213c41eb80170be6006430d4017933e254c2c484f11aee028445486830e46270c6be870d0c06059c3a54011801e12ac00b800f000a08ac0008013133e1624008820f064a2b5449089c31452263c00f8673046a0eac4d64011801e0004009899f0b1208ac00286b709e20f5c8b4800f002600440008013001e267c4e18d7f1aee01e42c488a9002e0a8c1be82cf065609e44908179058a018200bc005002e17cc007822b0002004c4cf858909e20f5c35a80198cca1cec0634017801e08ac002800100321e1400b401981fe1a0c391877d1152267c4e189531aee16240448081041613c431b837307ce008a00bc00f19b6003c11580050d6e00041be8b91054a161c009899f09e601e47de818706c6) (q (ReplayFast.packedGroup 6 0x7410a8001013206147f284ea80070024002821500020eec0018053082e1624005800d01f60da4007400d8016001410a800100120eec20b8589001a003e002800100120eec003800300a613c400780d4801b001c002800900161af45c6821500020eec2c484f107ae001c2f986bd000a08540008d27111e2bf4248915d20561542005c42b001300143d78001000600140298143000e17f410a80111aee43d42c4808109e20f5c00580130d7a17cc72c8199166e0acc1b38cef0012003400b896f111a243405e84910aa204d409d816b01a10026002800300a6050c00382150022162427883d7002639640cc82b306ce2cdc2f986bd00160b5c004802512ea036c62e4013800a002c3b0800300a6050c10a80110b1213c46bb808115c6001c2fe8c13169e004c3c0800d08ca269c08280bd05520ea417f836f037a24d43168bb1079e10b41854013800a08540048c268017000c002805302860854008858909e20f5c6bb80810b1e39ec5718009000e17f43c980130d061af472c8199166e0acc1b383730036005400f800d12aa002c4ad401f8b122d3c1b9858f0472156a00ac589169e13c46bb808121ea2584015803b002a3a4c193401b800a000c0298143000e0854008858909e20f5c0048ae3002639640cc82b306e60d9c59b86bd0be635dc040858f1cf625944e38979047214bc3e484a100c600e2009c58909e235dc040858f21ea39ec6098b4f184e1e044b182390f0a10d41d08805023e007c05f854124ee16ac2f78e93090e2f4c28f401180060004002805302860854008801300360acc0cc8a5b003b001c72c86bd000a0ea4601809b011d006e002800300a600041b3836912da005e1d48c028023001c0008005042a000c029800902862b8c4ac89970f02266435e899b0f0a25b400882b3033232ec028862b029a4b7c336897e8023001c0008005042a000c029800902862b8c4cb82390f02266435e899b06ce0dcc6778587018616ac4c8800b8ebe036c47a4009800a1ebc0058011000a435416b8215001218940114011800e001400086bd0e1600443b98ecf23d500563fd8435016a3c52005c005042a000c02981430012001c3c9858909e20f5c008804301421e040054011800e17c400286bd0e1634a2005c58909e2163c5498625139a2d3c01d83d71d261c7c3bb872f0f622622004c001000a002c00480070be20014000870b1cb6031a005c005000600044cd88990286001c2f8875d042a26442d580bb0a2e25fc1ff86530c861c2c00a4007800a1ebc0028001042a000c0298007067a0fa41dd8589077639e46fd8e09001613c2003c0050006050c0088017000e014c00d87af042a43d448b858909e238246bb89bb15261d844df878512e60aa41d4800d134602f41b782ff12624abc0de85310c5a07b41e782b1005100362c484f10b562c2c820800d098d006e00b80030022001c0028053042a35f40508a9305ae162487a844b1c1213c431b83df0f02059c301874b0b9e1dc449987330049005e00287af000200444cb80030286001c16b800500a608543c9899b002e05dc2c68fab06ea17a45a793810b621e1406740178002001400180530286001c008899b132a085444c89971bf601f400b8991002a296c00e83270036051457f900c803b11e46f1902f0dae01aa00dc3a905521d843e788390c5606f45ef82ff013e02f4488834502f203740f1801c802f26544cb88990ec208542d58fd7016e027c31581bd1802296a008c00705ae001410a8625002e00442c7802121aa268a008c017000a001c00187af00a60854549801b1bf6004200dc62505ae08542c790d5004226a200bc001000e265400080030286001402482150012005c03783ff1fde0c7c4c84017837a075c0364009802a0852003c003000a000400d87af0286014c10a80c5000e0024050801712be26fc4dd85891aee163c5a782391c1213c41de843510121e1408f855b003f0dcc159945708d20f442b340178012059c008c589024900264ac8995132e266c00b807d001208e40bb858d00ca3eac1ba85ef079a2d3c1ca87290e56107c31486011092136a004c239002e00245a780c30b6200441d08541014e17bc39b84f907820f0c13e82b48013005c03e823922aa159418988450012007c0258b4b012a1ca439580c90c51007e193854110721cd42f683c1078606b2004c04d1fdd001e0a1801f042a1624278878500a6028431280c50f5e163c003895f137e25cc5a7802b13461e4c341862500763a4c013871f022601cc1df8008805716245a784f10b563fbc6209041001a15a2003c58909e235dc6be83df02ce001a00fc5f70e161d740a180c5042a25644ca878512da007c4c88a31004e0e2489a8f1b18862f02013c70b146217dc3ae81b115d62f0200fc7af133617dc385875d042a16ac7f783ff00de190c0de806d21ca19841c9897f080a028a00dc01b00060014029821500262a4c05087810b12258c4de89c51c1213c400b8d7d07be1dc200dc003000a014c10a801b00261e042c487af114626f44e68a2909e626242328089010e13c41a583e70b9e24d200dc6250006050c0028053042a000400a87810b12228c4de89a7145213cc2788e090b5602241f383df0c6e145c1598373153a0cdc03d8f88802f06841b980d4801f0f5c0224003801e001414480270006) (ReplayFast.packedGroup 0 0x9000a0854001800b0486001400386bd00320ea4154876115be))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2115102 : (runProg 6 (evenMask 217) (s2115102,get4 s2115102 0) p2115102).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H3_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z573 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z581 := (m.upC 12 0 [13, 14, 8] (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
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
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2206 := (m.upC 42 1 [43, 58, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
  have Z2216 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2573 := (m.upC 49 1 [48, 53, 33] (by decide))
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
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2628 := (m.upC 50 1 [51, 58, 34] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2714 := (m.upC 52 0 [54, 60, 36] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3612 := (m.bitC 30 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3745 := (m.bitC 45 2 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h81 h122 h126 h128 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u81 := posOk (f:=f) (i:=81) ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mpr h81)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u81 (R u65 Z22 65) 81)
  have u67 := (R u81 (R u65 Z26 65) 81)
  have u73 := (R u81 (R u65 Z31 65) 81)
  have u97 := (R u81 (R u65 Z33 65) 81)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u17 := (R u81 Z792 81)
  have u96 := (R u32 Z1587 32)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u64 := (R u128 Z3264 128)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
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
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u166 := (R Z3672 u207 207)
  have u167 := (R Z3680 u205 205)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2115102 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z3430,(R u1 Z16 1),(R u1 Z16 1)⟩,Z992,Z1748,(R (R (R (R Z2562 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z431,Z3866,Z431,Z431⟩,Z1158,(R u6 Z1920 6),Z2699⟩,⟨⟨Z580,Z4010,Z580,Z580⟩,Z1375,Z2154,Z2836⟩,⟨⟨(R (R Z790 u96 96) u112 112),Z4103,(R (R Z790 u96 96) u112 112),(R (R Z790 u96 96) u112 112)⟩,(R u126 Z1517 126),(R Z2326 u125 125),(R u61 (R u57 Z3122 57) 61)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3519,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1034,(R (R Z1794 u67 67) u97 97),(R Z2592 u122 122)⟩,⟨⟨Z477,Z3927,Z477,Z477⟩,(R Z1215 u96 96),Z1958,Z2753⟩,⟨⟨(R u6 Z644 6),Z4031,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1392 32),Z2200,Z2857⟩,⟨⟨Z863,Z4123,Z863,Z863⟩,Z1553,(R u126 Z2365 126),(R u128 Z3243 128)⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3639,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R u6 Z1076 6),Z1830,Z2639⟩,⟨⟨(R (R Z521 u67 67) u73 73),Z3967,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1300,(R u71 Z2000 71),Z2786⟩,⟨⟨(R u70 Z679 70),Z4051,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1424 u96 96),Z2221,(R u128 Z2902 128)⟩,⟨⟨Z905,Z4150,Z905,Z905⟩,(R u32 Z1595 32),Z2399,Z3322⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3746,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u7 Z1116 7),Z1851,Z2683⟩,⟨⟨Z555,Z3992,Z555,Z555⟩,(R (R Z1347 u59 59) u155 155),(R Z2061 u112 112),Z2811⟩,⟨⟨(R u71 Z726 71),Z4071,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1478 u125 125),(R Z2275 u112 112),(R u121 Z3038 121)⟩,⟨(R Z949 u67 67),Z1704,(R u48 Z2439 48),Z3380⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3446,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z998,Z1754,(R (R (R Z2567 u52 52) u58 58) u178 178)⟩,⟨⟨Z440,Z3871,Z440,Z440⟩,(R u32 Z1172 32),(R u6 Z1925 6),(R (R Z2723 u49 49) u181 181)⟩,⟨⟨(R Z602 u5 5),Z4016,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R Z2164 u122 122),Z2840⟩,⟨⟨(R u81 (R u65 Z826 65) 81),Z4108,(R u81 (R u65 Z826 65) 81),(R u81 (R u65 Z826 65) 81)⟩,Z1534,(R u48 Z2330 48),(R u128 (R u126 Z3198 126) 128)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3550,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u81 Z1041 81),Z1799,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z484,Z3937,Z484,Z484⟩,(R u121 Z1255 121),(R u7 Z1971 7),Z2759⟩,⟨⟨(R u6 Z651 6),Z4036,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1403,Z2205,Z2869⟩,⟨⟨(R u81 Z873 81),Z4128,(R u81 Z873 81),(R u81 Z873 81)⟩,Z1573,Z2382,(R u128 Z3247 128)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3645,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1089 70),Z1835,Z2644⟩,⟨⟨(R (R Z526 u67 67) u73 73),Z3977,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1309,Z2005,Z2791⟩,⟨⟨(R u7 Z691 7),Z4056,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u61 Z1432 61),Z2253,(R u121 Z2937 121)⟩,⟨⟨(R Z921 u17 17),Z4155,(R Z921 u17 17),(R Z921 u17 17)⟩,(R (R (R u32 Z1611 32) u64 64) u160 160),Z2420,Z3327⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3754,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u7 Z1127 7),(R Z1876 u5 5),Z2687⟩,⟨⟨Z562,Z3996,Z562,Z562⟩,Z1356,(R u121 Z2102 121),Z2815⟩,⟨⟨(R u71 Z732 71),Z4076,(R u71 Z732 71),(R u71 Z732 71)⟩,(R u32 Z1482 32),Z2303,Z3050⟩,⟨Z957,Z1715,(R (R (R u48 (R Z2458 u44 44) 48) u64 64) u176 176),Z3386⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3491,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1002,Z1763,Z2577⟩,⟨⟨Z459,Z3907,Z459,Z459⟩,(R u32 Z1181 32),(R u70 Z1940 70),Z2736⟩,⟨⟨Z622,Z4021,Z622,Z622⟩,Z1384,(R Z2169 u122 122),Z2846⟩,⟨⟨(R u81 (R u65 Z834 65) 81),Z4113,(R u81 (R u65 Z834 65) 81),(R u81 (R u65 Z834 65) 81)⟩,(R u32 Z1538 32),Z2336,(R u126 (R (R Z3209 u122 122) u125 125) 126)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3609,(R u6 Z263 6),(R u6 Z263 6)⟩,(R Z1054 u69 69),Z1812,Z2623⟩,⟨⟨Z493,Z3947,Z493,Z493⟩,Z1286,(R u7 Z1978 7),(R Z2777 u62 62)⟩,⟨⟨(R u70 Z664 70),Z4041,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1410,Z2211,(R (R Z2882 u52 52) u184 184)⟩,⟨⟨(R u81 Z880 81),Z4134,(R u81 Z880 81),(R u81 Z880 81)⟩,Z1579,(R u48 Z2386 48),(R u128 Z3295 128)⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3663,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u70 Z1097 70),Z1841,Z2675⟩,⟨⟨Z530,Z3982,Z530,Z530⟩,(R Z1319 u122 122),(R u48 Z2022 48),(R u126 Z2796 126)⟩,⟨⟨(R u7 Z704 7),Z4060,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,Z2263,(R u121 Z2944 121)⟩,⟨⟨(R u81 Z928 81),Z4161,(R u81 Z928 81),(R u81 Z928 81)⟩,(R u1 Z1647 1),Z2425,Z3353⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3816,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u71 Z1144 71),Z1892,Z2691⟩,⟨⟨Z569,Z4002,Z569,Z569⟩,Z1365,(R (R (R (R Z2138 u41 41) u44 44) u58 58) u170 170),Z2823⟩,⟨⟨(R u48 Z746 48),Z4081,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1487,Z2309,(R u128 Z3085 128)⟩,⟨(R (R Z976 u52 52) u148 148),Z1733,(R u121 Z2516 121),Z3413⟩⟩⟩,⟨⟨⟨⟨Z162,Z3500,Z162,Z162⟩,(R (R Z1025 u5 5) u17 17),Z1777,Z2586⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z3917,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1202,(R u70 Z1949 70),(R Z2748 u125 125)⟩,⟨⟨(R (R Z632 u69 69) u73 73),Z4026,(R (R Z632 u69 69) u73 73),(R (R Z632 u69 69) u73 73)⟩,(R u32 Z1388 32),(R (R (R (R Z2193 u41 41) u44 44) u59 59) u171 171),Z2853⟩,⟨⟨Z845,Z4118,Z845,Z845⟩,(R u32 Z1543 32),Z2360,(R u61 Z3227 61)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3613,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1069 6),(R (R (R Z1825 u44 44) u52 52) u164 164),Z2628⟩,⟨⟨Z506,Z3957,Z506,Z506⟩,(R (R (R Z1294 u25 25) u58 58) u154 154),(R u71 Z1993 71),Z2782⟩,⟨⟨(R u70 Z673 70),Z4045,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1417,Z2217,Z2888⟩,⟨⟨Z889,Z4139,Z889,Z889⟩,(R Z1584 u96 96),(R u48 Z2390 48),Z3318⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3690,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),Z1847,Z2679⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3986,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,Z1339,Z2034,Z2807⟩,⟨⟨(R u71 Z717 71),Z4066,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1466,(R Z2270 u112 112),(R u121 Z3028 121)⟩,⟨(R u81 Z935 81),Z1696,(R Z2431 u112 112),Z3373⟩⟩,⟨⟨⟨Z421,Z3824,Z421,Z421⟩,(R u71 Z1152 71),Z1905,Z2695⟩,⟨⟨Z576,Z4006,Z576,Z576⟩,Z1371,Z2147,Z2832⟩,⟨⟨(R u48 (R u32 Z758 32) 48),Z4086,(R u48 (R u32 Z758 32) 48),(R u48 (R u32 Z758 32) 48)⟩,Z1512,Z2317,(R Z3102 u122 122)⟩,⟨Z985,(R (R Z1743 u66 66) u97 97),(R u121 (R u81 Z2529 81) 121),Z3422⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u17 17),Z3441,(R (R (R u1 Z18 1) u5 5) u17 17),(R (R (R u1 Z18 1) u5 5) u17 17)⟩,Z993,Z1749,(R (R (R (R Z2563 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z433,Z3867,Z433,Z433⟩,Z1163,(R u6 Z1921 6),Z2700⟩,⟨⟨Z581,Z4013,Z581,Z581⟩,(R u32 Z1376 32),Z2156,Z2837⟩,⟨⟨(R (R Z791 u96 96) u112 112),Z4104,(R (R Z791 u96 96) u112 112),(R (R Z791 u96 96) u112 112)⟩,(R u126 Z1525 126),(R Z2327 u125 125),(R u61 (R u57 Z3123 57) 61)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3521,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R u81 Z1035 81),(R (R Z1795 u67 67) u97 97),(R Z2593 u122 122)⟩,⟨⟨Z478,Z3929,Z478,Z478⟩,(R u121 Z1246 121),(R u7 Z1965 7),Z2754⟩,⟨⟨(R u6 Z647 6),Z4032,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1393 32),Z2201,Z2859⟩,⟨⟨(R Z866 u17 17),Z4125,(R Z866 u17 17),(R Z866 u17 17)⟩,Z1560,(R u126 Z2372 126),(R u128 Z3244 128)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3641,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u6 Z1077 6),Z1831,Z2641⟩,⟨⟨(R (R Z522 u67 67) u73 73),Z3969,(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1301,(R u71 Z2002 71),(R u126 Z2787 126)⟩,⟨⟨Z682,Z4052,Z682,Z682⟩,(R Z1426 u96 96),Z2222,(R u128 Z2903 128)⟩,⟨⟨Z907,Z4152,Z907,Z907⟩,(R u32 Z1601 32),Z2401,Z3323⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3749,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u7 Z1118 7),Z1852,Z2684⟩,⟨⟨Z556,Z3993,Z556,Z556⟩,(R (R (R Z1348 u25 25) u59 59) u155 155),(R Z2062 u112 112),Z2812⟩,⟨⟨(R u71 Z727 71),Z4072,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1479 u125 125),Z2276,(R u121 Z3039 121)⟩,⟨Z951,Z1705,(R u48 Z2444 48),Z3382⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3449,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z999,Z1757,Z2570⟩,⟨⟨Z442,Z3900,Z442,Z442⟩,(R u32 Z1174 32),(R Z1926 u166 166),Z2729⟩,⟨⟨(R Z604 u5 5),Z4017,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u32 Z1380 32),(R Z2166 u122 122),Z2843⟩,⟨⟨(R u81 (R u65 Z828 65) 81),Z4109,(R u81 (R u65 Z828 65) 81),(R u81 (R u65 Z828 65) 81)⟩,(R u32 Z1535 32),(R u48 Z2331 48),(R u128 (R u126 Z3199 126) 128)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3599,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u81 Z1043 81),Z1800,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z486,Z3940,Z486,Z486⟩,(R u121 (R u81 Z1257 81) 121),(R u7 Z1973 7),Z2760⟩,⟨⟨(R u6 Z653 6),Z4037,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1404,Z2206,Z2875⟩,⟨⟨(R u81 Z875 81),Z4129,(R u81 Z875 81),(R u81 Z875 81)⟩,Z1575,(R u48 Z2383 48),(R Z3263 u125 125)⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3649,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1091 70),Z1837,Z2645⟩,⟨⟨Z527,Z3979,Z527,Z527⟩,Z1312,Z2011,Z2792⟩,⟨⟨(R u7 Z694 7),Z4057,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u61 Z1444 61),Z2257,(R u121 Z2938 121)⟩,⟨⟨Z923,Z4157,Z923,Z923⟩,(R (R (R u32 Z1612 32) u64 64) u160 160),Z2421,Z3328⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3756,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u7 Z1129 7),Z1880,Z2688⟩,⟨⟨Z563,Z3997,Z563,Z563⟩,Z1357,(R (R Z2112 u73 73) u97 97),Z2817⟩,⟨⟨Z735,Z4078,Z735,Z735⟩,(R u32 Z1483 32),Z2304,Z3052⟩,⟨Z963,Z1716,(R (R (R u48 Z2459 48) u64 64) u176 176),Z3388⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3495,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1003,Z1768,Z2579⟩,⟨⟨Z460,Z3909,Z460,Z460⟩,Z1186,(R u70 Z1941 70),Z2738⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4022,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1385,Z2170,Z2847⟩,⟨⟨(R u81 (R u65 Z835 65) 81),Z4114,(R u81 (R u65 Z835 65) 81),(R u81 (R u65 Z835 65) 81)⟩,(R u32 Z1539 32),(R u48 Z2340 48),Z3211⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3610,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1057,(R (R (R Z1820 u44 44) u52 52) u164 164),Z2625⟩,⟨⟨Z495,Z3949,Z495,Z495⟩,(R (R (R Z1291 u25 25) u58 58) u154 154),(R Z1979 u167 167),(R Z2778 u62 62)⟩,⟨⟨(R u70 Z667 70),Z4042,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1411,Z2214,(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z882,Z4135,Z882,Z882⟩,(R Z1581 u96 96),(R u48 Z2387 48),(R u128 (R u126 Z3301 126) 128)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3668,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u70 Z1099 70),Z1842,Z2676⟩,⟨⟨Z532,Z3983,Z532,Z532⟩,(R Z1320 u122 122),Z2023,(R u126 Z2797 126)⟩,⟨⟨(R u7 Z706 7),Z4062,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1459,Z2264,(R (R (R u121 Z2945 121) u122 122) u125 125)⟩,⟨⟨Z929,Z4162,Z929,Z929⟩,(R u1 Z1653 1),Z2427,Z3357⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3817,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u71 Z1146 71),(R (R Z1900 u69 69) u97 97),Z2692⟩,⟨⟨Z573,Z4003,Z573,Z573⟩,Z1368,(R (R (R (R Z2140 u41 41) u44 44) u58 58) u170 170),Z2824⟩,⟨⟨(R u48 (R u32 Z749 32) 48),Z4083,(R u48 (R u32 Z749 32) 48),(R u48 (R u32 Z749 32) 48)⟩,(R u32 Z1492 32),Z2311,(R u128 Z3095 128)⟩,⟨(R (R Z977 u52 52) u148 148),Z1736,(R u121 Z2519 121),Z3415⟩⟩⟩,⟨⟨⟨⟨Z163,Z3501,Z163,Z163⟩,(R (R Z1027 u5 5) u17 17),Z1778,(R Z2588 u122 122)⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z3919,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1210 u96 96),(R u70 Z1950 70),(R Z2750 u125 125)⟩,⟨⟨Z633,Z4027,Z633,Z633⟩,Z1389,(R (R (R (R Z2194 u41 41) u44 44) u59 59) u171 171),Z2854⟩,⟨⟨Z856,Z4119,Z856,Z856⟩,(R u32 Z1544 32),(R u126 Z2361 126),Z3231⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3632,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1827,Z2629⟩,⟨⟨Z507,Z3959,Z507,Z507⟩,(R (R Z1295 u58 58) u154 154),(R u71 Z1994 71),Z2783⟩,⟨⟨(R u70 Z674 70),Z4047,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1421,Z2218,(R u128 Z2890 128)⟩,⟨⟨(R Z897 u66 66),Z4147,(R Z897 u66 66),(R Z897 u66 66)⟩,(R Z1585 u96 96),(R u48 Z2392 48),Z3319⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3692,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,Z1848,Z2680⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3987,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),Z2038,Z2808⟩,⟨⟨(R u71 Z720 71),Z4067,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1468,(R Z2271 u112 112),(R u121 Z3029 121)⟩,⟨(R u81 Z937 81),Z1698,(R Z2432 u112 112),Z3375⟩⟩,⟨⟨⟨Z424,Z3825,Z424,Z424⟩,(R u71 Z1153 71),(R u6 Z1909 6),Z2696⟩,⟨⟨Z577,Z4007,Z577,Z577⟩,Z1372,Z2148,Z2833⟩,⟨⟨Z766,Z4087,Z766,Z766⟩,Z1513,Z2320,(R u61 (R u57 Z3116 57) 61)⟩,⟨Z986,(R (R Z1744 u66 66) u97 97),(R u121 (R u81 Z2532 81) 121),Z3424⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3443,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z994,Z1751,(R (R (R (R Z2565 u49 49) u52 52) u58 58) u178 178)⟩,⟨⟨Z434,Z3868,Z434,Z434⟩,(R u32 Z1168 32),(R u6 Z1923 6),(R u61 Z2702 61)⟩,⟨⟨Z583,Z4014,Z583,Z583⟩,Z1377,Z2158,Z2838⟩,⟨⟨(R u81 (R u65 Z821 65) 81),Z4106,(R u81 (R u65 Z821 65) 81),(R u81 (R u65 Z821 65) 81)⟩,(R u126 Z1526 126),(R Z2328 u125 125),(R u61 (R u57 Z3124 57) 61)⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3524,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R u81 Z1037 81),(R (R Z1796 u67 67) u97 97),Z2594⟩,⟨⟨Z480,Z3931,Z480,Z480⟩,(R u121 Z1249 121),(R u7 Z1967 7),Z2756⟩,⟨⟨(R u6 Z648 6),Z4033,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1394 32),Z2202,Z2862⟩,⟨⟨(R Z868 u17 17),Z4126,(R Z868 u17 17),(R Z868 u17 17)⟩,Z1571,(R u126 Z2374 126),(R u128 Z3245 128)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3642,(R u7 Z286 7),(R u7 Z286 7)⟩,(R Z1079 u150 150),Z1833,Z2642⟩,⟨⟨(R (R Z524 u67 67) u73 73),Z3971,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1306,(R u71 Z2003 71),(R u126 Z2788 126)⟩,⟨⟨Z686,Z4053,Z686,Z686⟩,(R Z1427 u96 96),Z2251,Z2908⟩,⟨⟨Z916,Z4153,Z916,Z916⟩,(R (R (R u32 Z1609 32) u64 64) u160 160),Z2408,Z3324⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3752,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u7 Z1120 7),(R Z1874 u5 5),Z2685⟩,⟨⟨Z557,Z3994,Z557,Z557⟩,Z1353,(R u121 Z2093 121),Z2813⟩,⟨⟨(R u71 Z729 71),Z4073,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1480 u125 125),(R u61 Z2279 61),(R u121 Z3040 121)⟩,⟨Z952,Z1707,(R u48 Z2450 48),Z3384⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3488,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1000,Z1758,Z2571⟩,⟨⟨Z443,Z3903,Z443,Z443⟩,Z1176,(R u70 Z1935 70),Z2730⟩,⟨⟨Z610,Z4018,Z610,Z610⟩,(R u32 Z1381 32),(R Z2167 u122 122),Z2844⟩,⟨⟨(R u81 (R u65 Z830 65) 81),Z4110,(R u81 (R u65 Z830 65) 81),(R u81 (R u65 Z830 65) 81)⟩,(R u32 Z1536 32),(R u48 Z2333 48),(R u128 (R u126 Z3200 126) 128)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3602,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,Z1803,(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179)⟩,⟨⟨Z487,Z3943,Z487,Z487⟩,(R u121 (R u81 Z1260 81) 121),(R u7 Z1976 7),Z2765⟩,⟨⟨(R Z656 u142 142),Z4038,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1405,Z2207,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u81 Z876 81),Z4131,(R u81 Z876 81),(R u81 Z876 81)⟩,Z1576,(R u48 Z2384 48),(R u128 (R u126 Z3291 126) 128)⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3651,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u70 Z1093 70),Z1839,Z2646⟩,⟨⟨Z528,Z3980,Z528,Z528⟩,(R Z1317 u122 122),(R u48 Z2016 48),(R u126 Z2793 126)⟩,⟨⟨(R u7 Z695 7),Z4058,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1449 u25 25) u157 157),Z2258,(R u121 Z2942 121)⟩,⟨⟨(R u81 Z925 81),Z4158,(R u81 Z925 81),(R u81 Z925 81)⟩,(R (R (R u32 Z1613 32) u64 64) u160 160),Z2422,Z3351⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3757,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u7 Z1130 7),Z1881,Z2689⟩,⟨⟨Z567,Z3998,Z567,Z567⟩,Z1360,Z2117,Z2818⟩,⟨⟨Z739,Z4079,Z739,Z739⟩,(R u32 Z1484 32),Z2306,(R u128 Z3083 128)⟩,⟨(R (R Z973 u52 52) u148 148),Z1730,(R (R (R u48 (R Z2460 u44 44) 48) u64 64) u176 176),Z3390⟩⟩⟩,⟨⟨⟨⟨Z141,Z3496,Z141,Z141⟩,Z1004,Z1769,Z2580⟩,⟨⟨Z463,Z3911,Z463,Z463⟩,Z1190,(R u70 Z1944 70),Z2742⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4023,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,(R u32 Z1386 32),Z2188,Z2849⟩,⟨⟨(R u81 (R u65 Z837 65) 81),Z4116,(R u81 (R u65 Z837 65) 81),(R u81 (R u65 Z837 65) 81)⟩,(R u32 Z1540 32),(R u48 Z2342 48),(R u61 Z3225 61)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3611,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1060 6),(R (R (R Z1823 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨Z496,Z3951,Z496,Z496⟩,(R (R (R Z1292 u25 25) u58 58) u154 154),(R u71 Z1988 71),Z2780⟩,⟨⟨(R u70 Z668 70),Z4043,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1415,Z2215,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨Z884,Z4136,Z884,Z884⟩,(R Z1582 u96 96),(R u48 Z2388 48),(R u128 (R (R Z3315 u96 96) u112 112) 128)⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3670,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u70 Z1100 70),Z1844,Z2677⟩,⟨⟨Z538,Z3984,Z538,Z538⟩,(R Z1321 u122 122),(R u48 Z2025 48),Z2802⟩,⟨⟨(R Z709 u143 143),Z4063,(R Z709 u143 143),(R Z709 u143 143)⟩,Z1460,Z2265,(R u121 Z3026 121)⟩,⟨⟨Z931,Z4164,Z931,Z931⟩,(R (R (R Z1661 u41 41) u49 49) u161 161),(R Z2429 u112 112),Z3359⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3820,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u71 Z1148 71),(R (R Z1901 u69 69) u97 97),Z2693⟩,⟨⟨Z574,Z4004,Z574,Z574⟩,Z1369,(R (R (R (R Z2141 u41 41) u44 44) u58 58) u170 170),Z2829⟩,⟨⟨(R u48 Z752 48),Z4084,(R u48 Z752 48),(R u48 Z752 48)⟩,(R u32 Z1493 32),Z2313,(R u128 Z3096 128)⟩,⟨Z979,(R (R Z1741 u66 66) u97 97),(R u121 (R u81 Z2523 81) 121),Z3417⟩⟩⟩,⟨⟨⟨⟨Z164,Z3505,Z164,Z164⟩,(R u81 Z1031 81),Z1780,(R Z2589 u122 122)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z3921,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1213 u96 96),(R u70 Z1951 70),(R Z2751 u125 125)⟩,⟨⟨(R u6 Z635 6),Z4028,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1390,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2855⟩,⟨⟨Z858,Z4120,Z858,Z858⟩,Z1545,Z2362,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3633,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z1828,Z2630⟩,⟨⟨Z510,Z3961,Z510,Z510⟩,Z1297,(R u71 Z1997 71),(R u126 Z2784 126)⟩,⟨⟨(R u70 Z676 70),Z4048,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1422 u96 96),Z2219,(R u128 Z2896 128)⟩,⟨⟨Z898,Z4148,Z898,Z898⟩,(R u32 Z1589 32),Z2393,Z3320⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z3696,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1110,Z1849,Z2681⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3988,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),Z2049,Z2809⟩,⟨⟨(R u71 Z721 71),Z4068,(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1476 u125 125),(R Z2272 u112 112),(R u121 Z3036 121)⟩,⟨(R u81 Z939 81),Z1699,(R Z2433 u112 112),Z3376⟩⟩,⟨⟨⟨Z425,Z3854,Z425,Z425⟩,(R u71 Z1155 71),(R u6 Z1912 6),Z2697⟩,⟨⟨Z578,Z4008,Z578,Z578⟩,Z1373,Z2150,Z2834⟩,⟨⟨(R Z787 u112 112),Z4089,(R Z787 u112 112),(R Z787 u112 112)⟩,(R u126 Z1514 126),(R Z2323 u125 125),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z987,(R Z1745 u66 66),Z2541,Z3425⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3445,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z995,Z1752,(R (R (R Z2566 u49 49) u58 58) u178 178)⟩,⟨⟨Z437,Z3870,Z437,Z437⟩,Z1170,(R u6 Z1924 6),(R u61 Z2714 61)⟩,⟨⟨(R Z601 u5 5),Z4015,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1378,Z2161,Z2839⟩,⟨⟨(R u81 (R u65 Z824 65) 81),Z4107,(R u81 (R u65 Z824 65) 81),(R u81 (R u65 Z824 65) 81)⟩,(R Z1528 u96 96),Z2329,(R (R u61 Z3129 61) u62 62)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3545,(R u6 Z255 6),(R u6 Z255 6)⟩,Z1039,(R (R Z1798 u67 67) u97 97),Z2613⟩,⟨⟨Z481,Z3933,Z481,Z481⟩,(R u121 (R u81 Z1251 81) 121),(R u7 Z1968 7),Z2757⟩,⟨⟨(R u6 Z650 6),Z4034,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1395,Z2203,Z2863⟩,⟨⟨(R u81 Z872 81),Z4127,(R u81 Z872 81),(R u81 Z872 81)⟩,Z1572,(R Z2377 u112 112),(R u128 Z3246 128)⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3644,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1086 70),Z1834,Z2643⟩,⟨⟨(R Z525 u67 67),Z3973,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1307,(R u71 Z2004 71),(R u126 Z2790 126)⟩,⟨⟨(R u7 Z688 7),Z4054,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1428,Z2252,(R u121 Z2936 121)⟩,⟨⟨(R Z919 u17 17),Z4154,(R Z919 u17 17),(R Z919 u17 17)⟩,(R (R (R u32 Z1610 32) u64 64) u160 160),Z2419,Z3326⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3753,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u7 Z1122 7),(R Z1875 u5 5),Z2686⟩,⟨⟨Z561,Z3995,Z561,Z561⟩,Z1354,(R u121 Z2096 121),Z2814⟩,⟨⟨(R u71 Z730 71),Z4074,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1481,(R (R Z2298 u41 41) u173 173),(R u121 Z3041 121)⟩,⟨Z954,Z1710,(R (R (R u48 (R Z2456 u44 44) 48) u64 64) u176 176),Z3385⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3489,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1001,Z1760,Z2573⟩,⟨⟨Z446,Z3905,Z446,Z446⟩,(R u32 Z1178 32),(R u70 Z1938 70),Z2732⟩,⟨⟨Z616,Z4020,Z616,Z616⟩,(R u32 Z1382 32),(R Z2168 u122 122),Z2845⟩,⟨⟨(R u81 (R u65 Z832 65) 81),Z4112,(R u81 (R u65 Z832 65) 81),(R u81 (R u65 Z832 65) 81)⟩,(R u32 Z1537 32),Z2334,(R u126 Z3204 126)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3603,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u81 Z1048 81),Z1806,(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨Z490,Z3945,Z490,Z490⟩,Z1269,(R u7 Z1977 7),Z2766⟩,⟨⟨(R u70 Z661 70),Z4039,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1409,Z2209,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u81 Z878 81),Z4133,(R u81 Z878 81),(R u81 Z878 81)⟩,Z1578,(R u48 Z2385 48),(R u128 (R u126 Z3292 126) 128)⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3661,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u70 Z1095 70),Z1840,Z2674⟩,⟨⟨Z529,Z3981,Z529,Z529⟩,(R Z1318 u122 122),(R u48 Z2019 48),(R u126 Z2794 126)⟩,⟨⟨(R u7 Z703 7),Z4059,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1456,Z2259,(R u121 Z2943 121)⟩,⟨⟨(R u81 Z926 81),Z4159,(R u81 Z926 81),(R u81 Z926 81)⟩,(R u1 Z1644 1),Z2424,Z3352⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z3811,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1139 71),Z1886,Z2690⟩,⟨⟨Z568,Z4001,Z568,Z568⟩,Z1362,Z2135,Z2819⟩,⟨⟨(R u32 Z745 32),Z4080,(R u32 Z745 32),(R u32 Z745 32)⟩,Z1486,Z2307,(R u128 Z3084 128)⟩,⟨(R (R Z975 u52 52) u148 148),Z1731,(R (R (R u48 (R Z2461 u44 44) 48) u64 64) u176 176),Z3412⟩⟩⟩,⟨⟨⟨⟨Z161,Z3498,Z161,Z161⟩,Z1013,Z1772,Z2583⟩,⟨⟨Z466,Z3915,Z466,Z466⟩,Z1196,(R u70 Z1947 70),(R Z2747 u125 125)⟩,⟨⟨(R (R Z631 u69 69) u73 73),Z4025,(R (R Z631 u69 69) u73 73),(R (R Z631 u69 69) u73 73)⟩,(R u32 Z1387 32),(R (R (R (R Z2191 u41 41) u44 44) u59 59) u171 171),Z2850⟩,⟨⟨(R u81 Z840 81),Z4117,(R u81 Z840 81),(R u81 Z840 81)⟩,(R u32 Z1541 32),(R Z2354 u62 62),(R u61 Z3226 61)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3612,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1063 6),(R (R (R Z1824 u44 44) u52 52) u164 164),Z2627⟩,⟨⟨Z500,Z3955,Z500,Z500⟩,(R (R (R Z1293 u25 25) u58 58) u154 154),(R u71 Z1991 71),(R u126 Z2781 126)⟩,⟨⟨(R u70 Z670 70),Z4044,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1416,Z2216,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨⟨Z886,Z4137,Z886,Z886⟩,(R Z1583 u96 96),(R u48 Z2389 48),Z3317⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3689,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),Z1846,Z2678⟩,⟨⟨(R (R Z549 u44 44) u140 140),Z3985,(R (R Z549 u44 44) u140 140),(R (R Z549 u44 44) u140 140)⟩,Z1322,(R u48 Z2028 48),Z2806⟩,⟨⟨(R u71 Z714 71),Z4065,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,Z2269,(R u121 Z3027 121)⟩,⟨⟨Z933,Z4166,Z933,Z933⟩,Z1693,(R Z2430 u112 112),Z3372⟩⟩,⟨⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z3823,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,(R u71 Z1150 71),(R (R Z1904 u69 69) u97 97),Z2694⟩,⟨⟨Z575,Z4005,Z575,Z575⟩,Z1370,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2830⟩,⟨⟨(R u48 (R u32 Z755 32) 48),Z4085,(R u48 (R u32 Z755 32) 48),(R u48 (R u32 Z755 32) 48)⟩,(R Z1506 u62 62),Z2315,(R u128 Z3097 128)⟩,⟨Z981,(R (R Z1742 u66 66) u97 97),(R u121 Z2525 121),Z3420⟩⟩⟩,⟨⟨⟨⟨Z187,Z3517,Z187,Z187⟩,Z1032,Z1789,(R Z2591 u122 122)⟩,⟨⟨Z474,Z3925,Z474,Z474⟩,(R Z1214 u96 96),Z1952,(R Z2752 u125 125)⟩,⟨⟨(R u6 Z638 6),Z4029,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1391,Z2198,Z2856⟩,⟨⟨Z860,Z4122,Z860,Z860⟩,Z1552,(R u126 Z2363 126),(R u128 Z3242 128)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3635,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1829,Z2632⟩,⟨⟨Z519,Z3965,Z519,Z519⟩,Z1298,(R u71 Z1999 71),Z2785⟩,⟨⟨(R u70 Z677 70),Z4049,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1423 u96 96),Z2220,(R u128 Z2899 128)⟩,⟨⟨Z903,Z4149,Z903,Z903⟩,(R u32 Z1590 32),Z2395,Z3321⟩⟩,⟨⟨⟨Z315,Z3745,Z315,Z315⟩,(R u7 Z1113 7),Z1850,Z2682⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3991,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R (R (R Z1346 u25 25) u59 59) u155 155),(R Z2059 u112 112),Z2810⟩,⟨⟨(R u71 Z723 71),Z4070,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1477 u125 125),(R Z2274 u112 112),(R u121 Z3037 121)⟩,⟨Z942,Z1701,(R u48 Z2437 48),Z3378⟩⟩,⟨⟨⟨Z428,Z3865,Z428,Z428⟩,(R u71 Z1156 71),(R u6 Z1918 6),Z2698⟩,⟨⟨Z579,Z4009,Z579,Z579⟩,Z1374,Z2152,Z2835⟩,⟨⟨(R (R Z789 u96 96) u112 112),Z4102,(R (R Z789 u96 96) u112 112),(R (R Z789 u96 96) u112 112)⟩,(R u126 Z1516 126),(R Z2325 u125 125),(R u61 (R u57 Z3118 57) 61)⟩,⟨Z988,Z1746,Z2560,Z3427⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2115102 ok2115102)
