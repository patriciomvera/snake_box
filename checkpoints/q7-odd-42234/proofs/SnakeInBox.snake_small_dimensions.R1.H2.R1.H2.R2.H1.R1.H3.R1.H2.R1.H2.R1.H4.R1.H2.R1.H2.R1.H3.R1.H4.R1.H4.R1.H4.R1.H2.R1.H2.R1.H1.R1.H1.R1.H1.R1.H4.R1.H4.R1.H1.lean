import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1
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
private def s2311546 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 140203773485287) (lf 155655) (lf 155655)) (node (lf 55528357437477) (lf 15033171985) (lf 55528357437477) (lf 55528357437477)) (lf 1564735) (lf 5973286937)) (node (node (lf 647215) (lf 8523595838) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 126456722931776) (lf 1400875) (lf 1400875)) (lf 141300197695665) (lf 12913153249393756454942)) (node (node (lf 12282224791) (lf 3178789) (lf 12282224791) (lf 12282224791)) (lf 11215841098488869093392) (lf 3837319124235667931144) (lf 59930162274341)) (node (node (lf 1302559) (lf 1089543) (lf 1302559) (lf 1302559)) (lf 532537) (lf 5436465223) (lf 59930565173323))) (node (node (node (lf 873787397950718084) (lf 132507192107185) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 56628003282983) (lf 102264782405656) (lf 56628003282983) (lf 56628003282983)) (lf 96111964126363120197550110) (lf 423388948615282714)) (node (node (lf 663569) (lf 141304358904001) (lf 663569) (lf 663569)) (node (lf 1053937981860438178) (lf 128657491050586) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 13356277955) (lf 17114587343)) (node (node (lf 6789122479188201341064) (lf 3260721) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 483379) (lf 8560262142083443769540) (lf 1892455)) (node (node (lf 14966579355) (lf 16912523388) (lf 14966579355) (lf 14966579355)) (lf 1531963) (lf 16040714439) (lf 129758144315562))) (node (node (node (lf 9740061028098951421958) (lf 9445818464107210014896) (lf 9740061028098951421958) (lf 9740061028098951421958)) (node (lf 127005875298467) (lf 123156577386536) (lf 127005875298467) (lf 127005875298467)) (lf 140200551833775) (lf 6241869901)) (node (node (lf 10403094675) (lf 3260675) (lf 10403094675) (lf 10403094675)) (node (lf 15906218155) (lf 16108011622) (lf 15906218155) (lf 15906218155)) (lf 125907571876035) (lf 141302345490653)) (node (node (lf 102814874558611) (lf 3260743) (lf 102814874558611) (lf 102814874558611)) (lf 30789681315860) (lf 129206375243971) (lf 1071984270166769830)) (node (node (lf 123705863954589) (lf 13422362631) (lf 123705863954589) (lf 123705863954589)) (lf 103366643761306) (lf 8265082710607389065360) (lf 132507057873069))) (node (node (node (lf 1679505) (lf 68726725247036) (lf 1679505) (lf 1679505)) (node (lf 3837174995301750325256) (lf 138550679928886) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 292768064398032928) (lf 139103053766813)) (node (node (lf 1237015) (lf 3244303) (lf 1237015) (lf 1237015)) (lf 7449600047) (lf 13893181639) (lf 9445746396616225063072)) (node (node (lf 4093911069) (lf 3318163) (lf 4093911069) (lf 4093911069)) (lf 104465954168998) (lf 6241755205) (lf 128108608659657)) (node (node (lf 6644080675) (lf 17046683655) (lf 6644080675) (lf 6644080675)) (lf 68723839311901) (lf 48384015106068) (lf 61030076833839)))) (node (node (node (node (lf 548883) (lf 140203773485231) (lf 548883) (lf 548883)) (node (lf 95119098552483) (lf 15435874321) (lf 95119098552483) (lf 95119098552483)) (lf 35738356211759) (lf 6510288921)) (node (node (lf 1695889) (lf 141304358887615) (lf 1695889) (lf 1695889)) (node (lf 10994736874783114616866) (lf 139650862661696) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 9445602264933595545760) (lf 140202833862875)) (node (node (lf 18143619768329) (lf 3162407) (lf 18143619768329) (lf 18143619768329)) (lf 132503030849709) (lf 119310502125765) (lf 486444291670442020)) (node (node (lf 2080595991) (lf 10201636888) (lf 2080595991) (lf 2080595991)) (lf 35737953443865) (lf 7449731147) (lf 495455339820105802))) (node (node (node (lf 1613957) (lf 141303419363537) (lf 1613957) (lf 1613957)) (node (lf 56628540203047) (lf 123155503644696) (lf 56628540203047) (lf 56628540203047)) (lf 106115691405471) (lf 122610379350219)) (node (node (lf 1712273) (lf 141304224555201) (lf 1712273) (lf 1712273)) (node (lf 3020251173) (lf 125359358771296) (lf 3020251173) (lf 3020251173)) (lf 1613893) (lf 53332690051161)) (node (node (lf 7969822190145161576584) (lf 3309885) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 3691405347) (lf 8560262142083443769480) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 1105937) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 279256166205636650) (lf 53331750412361) (lf 59930565189709))) (node (node (node (lf 6198790635083801870468) (lf 9445818463007429755056) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 8486322024707362447494) (lf 16107503656) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 9371810785588751548574) (lf 6510321741)) (node (node (lf 1677893651) (lf 3178761) (lf 1677893651) (lf 1677893651)) (node (lf 15906218149) (lf 138554169589866) (lf 15906218149) (lf 15906218149)) (lf 8412634141899923931268) (lf 141302345490593)) (node (node (lf 120407194820755) (lf 3244363) (lf 120407194820755) (lf 120407194820755)) (lf 34638307680295) (lf 129207314800843) (lf 1908841)) (node (node (lf 106113677893785) (lf 15033171975) (lf 106113677893785) (lf 106113677893785)) (lf 35738222026797) (lf 680003) (lf 139104127639757))) (node (node (node (lf 1417373) (lf 17249050813) (lf 1417373) (lf 1417373)) (node (lf 128104984289447) (lf 119859250413626) (lf 128104984289447) (lf 128104984289447)) (lf 106115691421857) (lf 1008927827197264028)) (node (node (lf 30238650327059) (lf 3211543) (lf 30238650327059) (lf 30238650327059)) (lf 12819243183) (lf 127007486173379) (lf 6778806307)) (node (node (lf 6241624093) (lf 3195245) (lf 6241624093) (lf 6241624093)) (lf 104465886920854) (lf 13758980293) (lf 128108608430249)) (node (node (lf 6644129827) (lf 11274616849) (lf 6644129827) (lf 6644129827)) (lf 106115557187757) (lf 14966907031) (lf 69826438291503)))) (node (node (node (node (lf 1335429) (lf 9372026984762366017710) (lf 1335429) (lf 1335429)) (node (lf 774711505958748292) (lf 1966097) (lf 774711505958748292) (lf 774711505958748292)) (lf 69823350956063) (lf 14564270233)) (node (node (lf 1433759) (lf 140754603065534) (lf 1433759) (lf 1433759)) (node (lf 102815948431523) (lf 126457259802696) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 15101321375)) (node (node (lf 3246879176145877778440) (lf 3162411) (lf 3246879176145877778440) (lf 3246879176145877778440)) (lf 106114751766697) (lf 128107132035271) (lf 15638241477)) (node (node (lf 6375596055) (lf 12885991488) (lf 6375596055) (lf 6375596055)) (lf 106115288719529) (lf 14027448523) (lf 495454789460115498))) (node (node (node (lf 319495) (lf 132507057856689) (lf 319495) (lf 319495)) (node (lf 96218610196643) (lf 16107372568) (lf 96218610196643) (lf 96218610196643)) (lf 140200686117047) (lf 122060556427466)) (node (node (lf 3422724115) (lf 1157564758318907584) (lf 3422724115) (lf 3422724115)) (node (lf 4094042157) (lf 138553498501216) (lf 4094042157) (lf 4094042157)) (lf 55530505150531) (lf 436900847076180048)) (node (node (lf 50031738740763) (lf 3277119) (lf 50031738740763) (lf 50031738740763)) (lf 4094058533) (lf 58829979607107) (lf 495453140528185382)) (node (node (lf 35736342732825) (lf 11274616839) (lf 35736342732825) (lf 35736342732825)) (lf 279255615845777434) (lf 114912858317001) (lf 68726792429645))) (node (node (node (lf 368657) (lf 6577340466) (lf 368657) (lf 368657)) (node (lf 22542605918217) (lf 105565330604086) (lf 22542605918217) (lf 22542605918217)) (lf 1581121) (lf 68725987057693)) (node (node (lf 1946361877) (lf 3178765) (lf 1946361877) (lf 1946361877)) (node (lf 3288719399) (lf 139654889193596) (lf 3288719399) (lf 3288719399)) (lf 1630279) (lf 141302345474257)) (node (node (lf 981871590655615122) (lf 3178833) (lf 981871590655615122) (lf 981871590655615122)) (lf 279253966913945622) (lf 1053962173398221003) (lf 7047274569)) (node (node (lf 7084274890716363292816) (lf 15435874311) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 4094124061) (lf 5973368853) (lf 132507057823917))) (node (node (node (lf 253969) (lf 16980484285) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 128655343566906) (lf 128105521160357) (lf 128105521160357)) (lf 106115691323553) (lf 1826911)) (node (node (lf 87421443301523) (lf 3195163) (lf 87421443301523) (lf 87421443301523)) (lf 16040452267) (lf 1646665) (lf 7181459523)) (node (node (lf 14832345243) (lf 3162479) (lf 14832345243) (lf 14832345243)) (lf 3825655833) (lf 14832771277) (lf 132506789159081)) (node (node (lf 11476983971) (lf 12482723857) (lf 11476983971) (lf 11476983971)) (lf 139100906021021) (lf 14497136790) (lf 140203907735787)))) (node (node (node (node (lf 1597575) (lf 9372022478413690945710) (lf 1597575) (lf 1597575)) (node (lf 1368103) (lf 17046683665) (lf 1368103) (lf 1368103)) (lf 69823216705583) (lf 52233044189211)) (node (node (lf 1187857) (lf 141304359002353) (lf 1187857) (lf 1187857)) (node (lf 129204361715875) (lf 139651399532616) (lf 129204361715875) (lf 129204361715875)) (lf 6644342851) (lf 17114587355)) (node (node (lf 119307817394327) (lf 3309867) (lf 119307817394327) (lf 119307817394327)) (lf 7084346957107568115856) (lf 128107132035269) (lf 15906676901)) (node (node (lf 12819112095) (lf 15301910628) (lf 12819112095) (lf 12819112095)) (lf 105565532897448) (lf 13893198023) (lf 131407411765419))) (node (node (node (lf 1368199) (lf 141303419314353) (lf 1368199) (lf 1368199)) (node (lf 127005338443943) (lf 102265856147496) (lf 127005338443943) (lf 127005338443943)) (lf 105015911309471) (lf 122060489179290)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 7315365933) (lf 16107995236) (lf 7315365933) (lf 7315365933)) (lf 6778593349) (lf 436900846807679008)) (node (node (lf 10404369013426501156891) (lf 3342661) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 3825508373) (lf 113813212455107) (lf 128108608413863)) (node (node (lf 87045020344130017658339344) (lf 12482723847) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 105015911211163) (lf 123709085556937) (lf 13429788191944442740780))) (node (node (node (lf 630829) (lf 68726792364093) (lf 630829) (lf 630829)) (node (lf 57727649128485) (lf 125356540198966) (lf 57727649128485) (lf 57727649128485)) (lf 2398355985748246003744) (lf 123709890977997)) (node (node (lf 86321931657363) (lf 3293453) (lf 86321931657363) (lf 86321931657363)) (lf 4228243499) (lf 12027736546106338197510) (lf 8302034753247350751392)) (node (node (lf 1946378261) (lf 3342685) (lf 1946378261) (lf 1946378261)) (lf 105015777091751) (lf 7315497035) (lf 7047258153)) (node (node (lf 1335331) (lf 1966087) (lf 1335331) (lf 1335331)) (lf 4362575917) (lf 5973254165) (lf 9298240007367613317292))) (node (node (node (lf 385031) (lf 2089087) (lf 385031) (lf 385031)) (node (lf 8560081976655523119240) (lf 109964048269376) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 141300197728441) (lf 69825498701903)) (node (node (lf 10671562903) (lf 3211553) (lf 10671562903) (lf 10671562903)) (lf 8781505959783715651750) (lf 57729259970569) (lf 59930162520133)) (node (node (lf 12684861589) (lf 3342703) (lf 12684861589) (lf 12684861589)) (lf 3825655849) (lf 15906611405) (lf 1080992019110232232)) (node (node (lf 2751766563) (lf 13422362641) (lf 2751766563) (lf 2751766563)) (lf 1135012671898730668) (lf 6510288969) (lf 132507192058063))))) (node (node (node (node (node (lf 286727) (lf 131407411994831) (lf 286727) (lf 286727)) (node (lf 6778331173) (lf 15033573472) (lf 6778331173) (lf 6778331173)) (lf 35738356244535) (lf 729113)) (node (node (lf 9961593105864873607174) (lf 69826371108926) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 58827026554915) (lf 128655746220096) (lf 58827026554915) (lf 58827026554915)) (lf 141300197695649) (lf 12913288357382577569822)) (node (node (lf 6715326495144419672198) (lf 3195173) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 11215908654132681342992) (lf 3837319128084159971336) (lf 486445941139456068)) (node (node (lf 2214846487) (lf 1106053) (lf 2214846487) (lf 2214846487)) (lf 3825541145) (lf 6376005711) (lf 59930565173291))) (node (node (node (lf 1122437) (lf 141303419363561) (lf 1122437) (lf 1122437)) (node (lf 56628540153895) (lf 105563317338136) (lf 56628540153895) (lf 56628540153895)) (lf 96114251527134608856825886) (lf 423388948615217178)) (node (node (lf 1187977) (lf 141304358772929) (lf 1187977) (lf 1187977)) (node (lf 1053944579064430763) (lf 16107913306) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 13624713411) (lf 17114587295)) (node (node (lf 7969714099905612644488) (lf 3309873) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 417827) (lf 7969930299079227113608) (lf 57731273482279)) (node (node (lf 12819095703) (lf 17046741118) (lf 12819095703) (lf 12819095703)) (lf 34638710399019) (lf 16040845519) (lf 130857655943338))) (node (node (node (lf 9740205143287027277830) (lf 8892402629997261095088) (lf 9740205143287027277830) (lf 9740205143287027277830)) (node (lf 127005875364007) (lf 125355600674856) (lf 127005875364007) (lf 127005875364007)) (lf 140200551833759) (lf 8389369947)) (node (node (lf 10403111059) (lf 3293443) (lf 10403111059) (lf 10403111059)) (node (lf 12685025453) (lf 138553901154406) (lf 12685025453) (lf 12685025453)) (lf 125907840311491) (lf 123710025212065)) (node (node (lf 120407060603027) (lf 3342663) (lf 120407060603027) (lf 120407060603027)) (lf 32988704571412) (lf 129207314784459) (lf 127558852591782)) (node (node (lf 106113677910169) (lf 13422878792) (lf 106113677910169) (lf 106113677910169)) (lf 104466155389082) (lf 8855378520966094717072) (lf 139104127639781))) (node (node (node (lf 1286277) (lf 68726725247036) (lf 1286277) (lf 1286277)) (node (lf 3837174995301750308872) (lf 139650191573046) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 292766964886405152) (lf 139103322218701)) (node (node (lf 17044108140563) (lf 3260687) (lf 17044108140563) (lf 17044108140563)) (lf 4058562945784431853606) (lf 127007486189767) (lf 6913040483)) (node (node (lf 6241394717) (lf 3342687) (lf 6241394717) (lf 6241394717)) (lf 104465954168982) (lf 7315497029) (lf 128108608659625)) (node (node (lf 2886000675) (lf 17046757502) (lf 2886000675) (lf 2886000675)) (lf 8389107757) (lf 50583441014804) (lf 69826438324303)))) (node (node (node (node (lf 548899) (lf 140203773452495) (lf 548899) (lf 548899)) (node (lf 125905424130211) (lf 15436226662) (lf 125905424130211) (lf 125905424130211)) (lf 35738356211743) (lf 5973286937)) (node (node (lf 1302663) (lf 141304358756543) (lf 1302663) (lf 1302663)) (node (lf 10994736881380318609451) (lf 119860189937736) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 9445602264933595480224) (lf 123710025195679)) (node (node (lf 48930482233367) (lf 3211559) (lf 48930482233367) (lf 48930482233367)) (lf 106114751783081) (lf 128106595147973) (lf 486445941139210276)) (node (node (lf 4228112411) (lf 11275378728) (lf 4228112411) (lf 4228112411)) (lf 4362543145) (lf 6375989319) (lf 495455339820105770))) (node (node (node (lf 1105927) (lf 132507191877809) (lf 1105927) (lf 1105927)) (node (lf 88858040197222780681601030) (lf 125354526933016) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 140200686117051) (lf 122610379350171)) (node (node (lf 1204243) (lf 141303419248833) (lf 1204243) (lf 1204243)) (node (lf 4094009387) (lf 126458870415456) (lf 4094009387) (lf 4094009387)) (lf 4899512387) (lf 53332690051153)) (node (node (lf 7969822190145161560200) (lf 3162431) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 3691405331) (lf 8560262142083443753096) (lf 495453140528414790)) (node (node (lf 1318945) (lf 1187975) (lf 1318945) (lf 1318945)) (lf 279256166205636634) (lf 53331750395977) (lf 59930565189677))) (node (node (node (lf 7379382255801213173892) (lf 811091) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 8486322024707295297670) (lf 138549740404776) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 9371810785588751483038) (lf 8389402717)) (node (node (lf 1677893651) (lf 3211529) (lf 1677893651) (lf 1677893651)) (node (lf 15906349229) (lf 139653681234026) (lf 15906349229) (lf 15906349229)) (lf 1026930679425286276) (lf 123709890961617)) (node (node (lf 120409073901723) (lf 3260747) (lf 120409073901723) (lf 120409073901723)) (lf 30239992635415) (lf 129207314768067) (lf 7047274597)) (node (node (lf 123705863938201) (lf 15033491552) (lf 123705863938201) (lf 123705863938201)) (lf 35738222026781) (lf 679955) (lf 139104127639725))) (node (node (node (lf 1679517) (lf 141304224653533) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 123157785346106) (lf 128105521160359) (lf 128105521160359)) (lf 141300197744829) (lf 1135030266232520860)) (node (node (lf 10256524826167014998022) (lf 3227927) (lf 10256524826167014998022) (lf 10256524826167014998022)) (lf 16040468655) (lf 15503777987) (lf 7181492323)) (node (node (lf 10805813403) (lf 3244397) (lf 10805813403) (lf 10805813403)) (lf 1515577) (lf 14832738507) (lf 132506789388489)) (node (node (lf 3615787041520735256611) (lf 11275477032) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115557187741) (lf 14899937478) (lf 13503516619794991923246)))) (node (node (node (node (lf 1597573) (lf 8855513644349823500462) (lf 1597573) (lf 1597573)) (node (lf 1026913085091496068) (lf 1966225) (lf 1026913085091496068) (lf 1026913085091496068)) (lf 34638576148527) (lf 123709622395033)) (node (node (lf 1695903) (lf 140754602934462) (lf 1695903) (lf 1695903)) (node (lf 129204227498147) (lf 128656283091016) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 140202833862863)) (node (node (lf 3246879176145877762056) (lf 3195179) (lf 3246879176145877762056) (lf 3246879176145877762056)) (lf 132503030833321) (lf 114912455614601) (lf 15638241445)) (node (node (lf 6375858207) (lf 13422862408) (lf 6375858207) (lf 6375858207)) (lf 106115288719513) (lf 14027448519) (lf 131407546245323))) (node (node (node (lf 581639) (lf 141303419347121) (lf 581639) (lf 581639)) (node (lf 100616656707747) (lf 138548666662936) (lf 100616656707747) (lf 100616656707747)) (lf 140200686117039) (lf 122060556427418)) (node (node (lf 5570207763) (lf 1157563658807279808) (lf 5570207763) (lf 5570207763)) (node (lf 7315267629) (lf 139653010145376) (lf 7315267629) (lf 7315267629)) (lf 6778560579) (lf 3579091739248066953248)) (node (node (lf 50031738707987) (lf 3309887) (lf 50031738707987) (lf 50031738707987)) (lf 4094058517) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 53328528777241) (lf 11275395112) (lf 53328528777241) (lf 53328528777241)) (lf 105016045559979) (lf 123709085573321) (lf 68726792429613))) (node (node (node (lf 630801) (lf 2072805) (lf 630801) (lf 630801)) (node (lf 26940786663433) (lf 109963377180726) (lf 26940786663433) (lf 26940786663433)) (lf 35738356260913) (lf 8389369933)) (node (node (lf 1946361877) (lf 3195149) (lf 1946361877) (lf 1946361877)) (lf 4228259887) (lf 56629748359235) (lf 123709890896033)) (node (node (lf 981886983952621714) (lf 3211601) (lf 981886983952621714) (lf 981886983952621714)) (lf 252231819058266134) (lf 1053962173398212802) (lf 7047274537)) (node (node (lf 8264866511433774596240) (lf 15436144742) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 8389107771) (lf 6241804357) (lf 139104396091597))) (node (node (node (lf 385041) (lf 16980353213) (lf 385041) (lf 385041)) (node (lf 128105521225897) (lf 16107651130) (lf 128105521225897) (lf 128105521225897)) (lf 141300197744817) (lf 53332690034767)) (node (node (lf 100615582834835) (lf 3244315) (lf 100615582834835) (lf 100615582834835)) (lf 12819226791) (lf 40136939708425) (lf 7181459491)) (node (node (lf 10805813397) (lf 3211631) (lf 10805813397) (lf 10805813397)) (lf 466999) (lf 15906513101) (lf 1080992019110461640)) (node (node (lf 93469629776035) (lf 12483436602) (lf 93469629776035) (lf 93469629776035)) (lf 139101174472877) (lf 122060287819926) (lf 132507192090831)))) (node (node (node (node (lf 1335443) (lf 132507192107241) (lf 1335443) (lf 1335443)) (node (lf 30239321546787) (lf 17046839422) (lf 30239321546787) (lf 30239321546787)) (lf 69823216705567) (lf 51133398278171)) (node (node (lf 139273) (lf 141304359002337) (lf 139273) (lf 139273)) (node (lf 129205167055019) (lf 123159932829786) (lf 129205167055019) (lf 129205167055019)) (lf 5033746499) (lf 14967070879)) (node (node (lf 119307280507017) (lf 3326251) (lf 119307280507017) (lf 119307280507017)) (lf 8855234388183685070992) (lf 128107668906181) (lf 130307497435301)) (node (node (lf 14966595743) (lf 15436128358) (lf 14966595743) (lf 14966595743)) (lf 105565532897432) (lf 14966972619) (lf 130857723322570))) (node (node (node (lf 1630343) (lf 132506789224625) (lf 1630343) (lf 1630343)) (node (lf 127005875314855) (lf 105564391079976) (lf 127005875314855) (lf 127005875314855)) (lf 140200551866551) (lf 1810525)) (node (node (lf 5570256915) (lf 3219847) (lf 5570256915) (lf 5570256915)) (node (lf 11879686315) (lf 138553766936676) (lf 11879686315) (lf 11879686315)) (lf 6778626117) (lf 436899747296051232)) (node (node (lf 87421711769747) (lf 3162439) (lf 87421711769747) (lf 87421711769747)) (lf 4093943829) (lf 120410416455883) (lf 131407143297191)) (node (node (lf 87046200935750735069642768) (lf 12483354682) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 104466222637226) (lf 132505178579145) (lf 132507057873125))) (node (node (node (lf 1207006484530167824) (lf 8389492828) (lf 1207006484530167824) (lf 1207006484530167824)) (node (lf 2066251531580122365960) (lf 126456051843126) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 292768064666533936) (lf 139103322218715)) (node (node (lf 83572884127876) (lf 3326221) (lf 83572884127876) (lf 83572884127876)) (lf 7449468971) (lf 113812943986883) (lf 9445746397716005191840)) (node (node (lf 4093878299) (lf 3211615) (lf 4093878299) (lf 4093878299)) (lf 105015777091735) (lf 5436448837) (lf 57731139051561)) (node (node (lf 2617548835) (lf 1966215) (lf 2617548835) (lf 2617548835)) (lf 4362575901) (lf 6241689621) (lf 1957999))) (node (node (node (lf 647175) (lf 69826438225983) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 119859653066816) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115557105825) (lf 69825498701855)) (node (node (lf 12282175639) (lf 3244321) (lf 12282175639) (lf 12282175639)) (lf 1450033) (lf 3837319128084159971396) (lf 59930162520101)) (node (node (lf 14832345237) (lf 3252619) (lf 14832345237) (lf 14832345237)) (lf 3825655833) (lf 8707854109071898132676) (lf 1080992018976014504)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 1135012671898730652) (lf 794713) (lf 132507192058031))))) (node (node (node (node (node (lf 548871) (lf 131407411994799) (lf 548871) (lf 548871)) (node (lf 6778363941) (lf 15301640209) (lf 6778363941) (lf 6778363941)) (lf 35738356244511) (lf 6510288969)) (node (node (lf 1302673) (lf 69826371108926) (lf 1302673) (lf 1302673)) (node (lf 58827831861283) (lf 16107700288) (lf 58827831861283) (lf 58827831861283)) (lf 7121298999747529801888) (lf 15101321435)) (node (node (lf 1253401) (lf 3227941) (lf 1253401) (lf 1253401)) (lf 97318524526761) (lf 3837319128084159954952) (lf 486445941139456036)) (node (node (lf 4228128799) (lf 1089553) (lf 4228128799) (lf 4228128799)) (lf 466985) (lf 7449747535) (lf 61030076801099))) (node (node (node (lf 1220741) (lf 132507192074449) (lf 1220741) (lf 1220741)) (node (lf 30239724199971) (lf 109961363914776) (lf 30239724199971) (lf 30239724199971)) (lf 106115691405495) (lf 414381199000682522)) (node (node (lf 1319057) (lf 141304224686305) (lf 1319057) (lf 1319057)) (node (lf 1417261) (lf 138553095848026) (lf 1417261) (lf 1417261)) (lf 13624729795) (lf 9371954918371161129118)) (node (node (lf 7969822190145161576596) (lf 3178813) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 417811) (lf 8560226109437932765320) (lf 61029942616103)) (node (node (lf 14966579351) (lf 139271) (lf 14966579351) (lf 14966579351)) (lf 34638576115755) (lf 8781650092566125297862) (lf 1941613))) (node (node (node (lf 9740205152083120300038) (lf 9445818464107209818288) (lf 9740205152083120300038) (lf 9740205152083120300038)) (node (lf 6715398561535624495238) (lf 126455112319016) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 7084410014100092207262) (lf 6241869853)) (node (node (lf 84672462880915) (lf 3326211) (lf 84672462880915) (lf 84672462880915)) (node (lf 15906250925) (lf 139653412798566) (lf 15906250925) (lf 15906250925)) (lf 125907840344261) (lf 141302345490641)) (node (node (lf 120409073885339) (lf 3162443) (lf 120409073885339) (lf 120409073885339)) (lf 32989107224596) (lf 120410416439491) (lf 1071984270166769830)) (node (node (lf 123705863954585) (lf 14630469639) (lf 123705863954585) (lf 123705863954585)) (lf 1548349) (lf 8855446076609906966672) (lf 130307900350669))) (node (node (node (lf 1417349) (lf 17249050861) (lf 1417349) (lf 1417349)) (node (lf 97318121824421) (lf 105565599039546) (lf 97318121824421) (lf 97318121824421)) (lf 106115691421881) (lf 139103322218653)) (node (node (lf 30238247673875) (lf 3293455) (lf 30238247673875) (lf 30238247673875)) (lf 11879702699) (lf 15503794375) (lf 7181475939)) (node (node (lf 4093878293) (lf 3309923) (lf 4093878293) (lf 4093878293)) (lf 101167352037526) (lf 7315628109) (lf 132506789404873)) (node (node (lf 3422871587) (lf 10200743953) (lf 3422871587) (lf 3422871587)) (lf 8389107741) (lf 14967054535) (lf 69826438324271)))) (node (node (node (node (lf 1161964990027153414) (lf 140203773452463) (lf 1161964990027153414) (lf 1161964990027153414)) (node (lf 125905692565667) (lf 15704342545) (lf 125905692565667) (lf 125905692565667)) (lf 69823350956087) (lf 15101272265)) (node (node (lf 1433735) (lf 140203773386943) (lf 1433735) (lf 1433735)) (node (lf 102816082665643) (lf 123158724870216) (lf 102816082665643) (lf 102816082665643)) (lf 9445602264933327044768) (lf 15101321423)) (node (node (lf 3246879176145877778452) (lf 3227943) (lf 3246879176145877778452) (lf 3246879176145877778452)) (lf 132503030849705) (lf 110514274869385) (lf 15906709733)) (node (node (lf 6375596059) (lf 12214902838) (lf 6375596059) (lf 6375596059)) (lf 4362543129) (lf 7449731143) (lf 495455339819909162))) (node (node (node (lf 73735) (lf 141303419347177) (lf 73735) (lf 73735)) (node (lf 88859811084653856798556166) (lf 126454038577176) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 106115691372719) (lf 121510733373595)) (node (node (lf 1543675923) (lf 1157564759124345056) (lf 1543675923) (lf 1543675923)) (node (lf 7315234859) (lf 128657893703776) (lf 7315234859) (lf 7315234859)) (lf 55530236715075) (lf 53332690051105)) (node (node (lf 1269787) (lf 3211583) (lf 1269787) (lf 1269787)) (lf 3959840803) (lf 1663051) (lf 495453140528414758)) (node (node (lf 53328528793625) (lf 10200743943) (lf 53328528793625) (lf 53328528793625)) (lf 279256166205571098) (lf 12396576851988690042896) (lf 68726792478797))) (node (node (node (lf 7379454313395251101828) (lf 811059) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 1384489) (lf 139649252048936) (lf 1384489) (lf 1384489)) (lf 9371810785588483047582) (lf 6510321693)) (node (node (lf 1946329107) (lf 3227913) (lf 1946329107) (lf 1946329107)) (node (lf 8707709976289488486564) (lf 16913399932) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1026932878448541828) (lf 141302345474265)) (node (node (lf 120409073868947) (lf 3293515) (lf 120409073868947) (lf 120409073868947)) (lf 34638307581975) (lf 981897982156300482) (lf 57731273498697)) (node (node (lf 123708011454621) (lf 15301640199) (lf 123708011454621) (lf 123708011454621)) (lf 68723839311931) (lf 6107586627) (lf 139104396091621))) (node (node (node (lf 1679533) (lf 141304224522429) (lf 1679533) (lf 1679533)) (node (lf 101716705222821) (lf 125356808634426) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389105) (lf 1135028616763637916)) (node (node (lf 10256632915856673923078) (lf 3277079) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 11745452199) (lf 15503843527) (lf 6913024067)) (node (node (lf 10537361557) (lf 3309933) (lf 10537361557) (lf 10537361557)) (lf 4362543159) (lf 15906480331) (lf 132506789388457)) (node (node (lf 11208532131) (lf 12214255633) (lf 11208532131) (lf 11208532131)) (lf 139101174472891) (lf 122060287819926) (lf 13503584176538449985582)))) (node (node (node (node (lf 1204359) (lf 9372026984762365821102) (lf 1204359) (lf 1204359)) (node (lf 1026915284114751620) (lf 16912449553) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 34638576148511) (lf 123159866572952)) (node (node (lf 1695919) (lf 1153061708313116862) (lf 1695919) (lf 1695919)) (node (lf 129205167038635) (lf 16107765832) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 140202833862815)) (node (node (lf 88520954929289) (lf 3244331) (lf 88520954929289) (lf 88520954929289)) (lf 132504104607917) (lf 128107668906183) (lf 128108474179749)) (node (node (lf 10805829787) (lf 14630821978) (lf 10805829787) (lf 10805829787)) (lf 101717107875993) (lf 14966989007) (lf 131407546245291))) (node (node (node (lf 1122439) (lf 132507057660081) (lf 1122439) (lf 1122439)) (node (lf 127004935774371) (lf 139648178307096) (lf 127004935774371) (lf 127004935774371)) (lf 140200686117023) (lf 999920078253801626)) (node (node (lf 1812127763) (lf 3162371) (lf 1812127763) (lf 1812127763)) (node (lf 4094009381) (lf 126459138850916) (lf 4094009381) (lf 4094009381)) (lf 5167980613) (lf 436900847076180000)) (node (node (lf 10404224882845128286226) (lf 3350935) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 3422855189) (lf 12175328513094859710530) (lf 131407277777095)) (node (node (lf 53330676293661) (lf 12214255623) (lf 53330676293661) (lf 53330676293661)) (lf 105016045559963) (lf 132505178595529) (lf 13429720636300764741676))) (node (node (node (lf 368669) (lf 2064612) (lf 368669) (lf 368669)) (node (lf 57727649128487) (lf 119858981978166) (lf 57727649128487) (lf 57727649128487)) (lf 35738356260897) (lf 8389369885)) (node (node (lf 204821) (lf 3244301) (lf 204821) (lf 204821)) (lf 7449485359) (lf 56630151028807) (lf 141302345441441)) (node (node (lf 1286173) (lf 3342673) (lf 1286173) (lf 1286173)) (lf 279253966913847318) (lf 1679437) (lf 57731273269289)) (node (node (lf 8265006124671624773776) (lf 15704342535) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 68723570860077) (lf 6241804309) (lf 139104396091565))) (node (node (node (lf 647185) (lf 139104127525053) (lf 647185) (lf 647185)) (node (lf 6789194545579406164104) (lf 138550948364346) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 141300197744801) (lf 69825498701915)) (node (node (lf 10268893331) (lf 3277083) (lf 10268893331) (lf 10268893331)) (lf 16040452263) (lf 44535120453641) (lf 106993846205060452603936802)) (node (node (lf 12684894365) (lf 3285391) (lf 12684894365) (lf 12684894365)) (lf 35737953558569) (lf 14832738501) (lf 1080992019110461608)) (node (node (lf 1351717) (lf 12885426193) (lf 1351717) (lf 1351717)) (lf 139101174472861) (lf 14899789974) (lf 132507192090799)))) (node (node (node (node (lf 1597587) (lf 141303419363565) (lf 1597587) (lf 1597587)) (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 69823216672815) (lf 52232909905947)) (node (node (lf 270353) (lf 141304359002305) (lf 270353) (lf 270353)) (node (lf 129205167022243) (lf 125358956118106) (lf 129205167022243) (lf 129205167022243)) (lf 5570617411) (lf 140202699612367)) (node (node (lf 119309428007063) (lf 3178801) (lf 119309428007063) (lf 119309428007063)) (lf 8855301943827497320592) (lf 128106595131529) (lf 15369543845)) (node (node (lf 10671579287) (lf 15704563818) (lf 10671579287) (lf 10671579287)) (lf 101717040758936) (lf 16040714443) (lf 130857723322538))) (node (node (node (lf 1122313) (lf 141303419117745) (lf 1122313) (lf 1122313)) (node (lf 100617059360931) (lf 109962437656616) (lf 100617059360931) (lf 100617059360931)) (lf 140200551866543) (lf 6510321755)) (node (node (lf 3025491222364862709779) (lf 3227907) (lf 3025491222364862709779) (lf 3025491222364862709779)) (node (lf 11611234469) (lf 139653278580836) (lf 11611234469) (lf 11611234469)) (lf 11953940561512800755778) (lf 123710025212121)) (node (node (lf 102815008792731) (lf 3211591) (lf 102815008792731) (lf 102815008792731)) (lf 32989107339300) (lf 129206509478091) (lf 130857454854342)) (node (node (lf 87046201075363972919820304) (lf 12885426183) (lf 87046201075363972919820304) (lf 87046201075363972919820304)) (lf 104466222637210) (lf 132506252353741) (lf 139104396091627))) (node (node (node (lf 1286289) (lf 8389492796) (lf 1286289) (lf 1286289)) (node (lf 3837174995301750325284) (lf 128655075131446) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 292768064666533920) (lf 123709890977949)) (node (node (lf 85771907383428) (lf 3162383) (lf 85771907383428) (lf 85771907383428)) (lf 4228243495) (lf 13490512067) (lf 9445746397716005126304)) (node (node (lf 6241361947) (lf 3277151) (lf 6241361947) (lf 6241361947)) (lf 101717107859607) (lf 6241787981) (lf 7047028777)) (node (node (lf 2885984291) (lf 16912449543) (lf 2885984291) (lf 2885984291)) (lf 8389140541) (lf 50583441129540) (lf 69826438324327))) (node (node (node (lf 385055) (lf 8523726942) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 123158187999296) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 141300197728433) (lf 69825364451407)) (node (node (lf 10671546515) (lf 3277089) (lf 10671546515) (lf 10671546515)) (lf 35737416622121) (lf 3246987285079943315464) (lf 55531981545509)) (node (node (lf 14832607389) (lf 3187075) (lf 14832607389) (lf 14832607389)) (lf 4362543145) (lf 1695823) (lf 1925227)) (node (node (lf 6778298403) (lf 14630469649) (lf 6778298403) (lf 6778298403)) (lf 1135011022429847708) (lf 6510288921) (lf 140203907735759))))) (node (node (node (node (node (lf 286739) (lf 140203773485263) (lf 286739) (lf 286739)) (node (lf 10773348923201055662114) (lf 15302008932) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 69823350956091) (lf 53332287234073)) (node (node (lf 1433745) (lf 141304358887647) (lf 1433745) (lf 1433745)) (node (lf 10994520702001000833058) (lf 138551351017536) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 9445602264933595545776) (lf 123710025195727)) (node (node (lf 18143619768341) (lf 3309861) (lf 18143619768341) (lf 18143619768341)) (lf 106114751783085) (lf 114912455614661) (lf 468429893160960036)) (node (node (lf 6375612447) (lf 1187973) (lf 6375612447) (lf 6375612447)) (lf 466969) (lf 6375989323) (lf 61030076801067))) (node (node (node (lf 1351813) (lf 132507192074417) (lf 1351813) (lf 1351813)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 106115691405487) (lf 423388398255423514)) (node (node (lf 1450129) (lf 141304224686273) (lf 1450129) (lf 1450129)) (node (lf 3288703019) (lf 139652607492186) (lf 3288703019) (lf 3288703019)) (lf 111063963566275) (lf 1843297)) (node (node (lf 7969822186296669536392) (lf 3277117) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 3959873587) (lf 8560262138234951729288) (lf 61029808365607)) (node (node (lf 14966841503) (lf 1187847) (lf 14966841503) (lf 14966841503)) (lf 2287666513556575436826) (lf 1712209) (lf 68726792478821))) (node (node (node (lf 110512261243017) (lf 9445818464106941382832) (lf 110512261243017) (lf 110512261243017)) (node (lf 8486285992611741450374) (lf 128654135607336) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 9371810785588751548590) (lf 68725718605853)) (node (node (lf 1220629) (lf 3350935) (lf 1220629) (lf 1220629)) (node (lf 12684992677) (lf 16108044394) (lf 12684992677) (lf 12684992677)) (lf 918844288368394372) (lf 123710025113761)) (node (node (lf 102815008776339) (lf 3195211) (lf 102815008776339) (lf 102815008776339)) (lf 1499191) (lf 129206509461699) (lf 130857387475110)) (node (node (lf 123708011454623) (lf 14630838362) (lf 123708011454623) (lf 123708011454623)) (lf 4362575931) (lf 745555) (lf 130307900350637))) (node (node (node (lf 1679493) (lf 17249050845) (lf 1679493) (lf 1679493)) (node (lf 101716168335525) (lf 109963645616186) (lf 101716168335525) (lf 101716168335525)) (lf 106115691421873) (lf 1135030266232520908)) (node (node (lf 30238650343447) (lf 3326223) (lf 30238650343447) (lf 30238650343447)) (lf 11879702695) (lf 13893165251) (lf 6778806339)) (node (node (lf 6241361941) (lf 3178861) (lf 6241361941) (lf 6241361941)) (lf 855785096552431766) (lf 14027432139) (lf 132506789404841)) (node (node (lf 6644097059) (lf 10201735192) (lf 6644097059) (lf 6644097059)) (lf 95509714830349899919622172) (lf 14967054487) (lf 69826438291535)))) (node (node (node (node (lf 1204357) (lf 9372026984762366017742) (lf 1204357) (lf 1204357)) (node (lf 125905692598437) (lf 15704662122) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 15101272217)) (node (node (lf 1695879) (lf 140754603065566) (lf 1695879) (lf 1695879)) (node (lf 129204361732267) (lf 125357748158536) (lf 129204361732267) (lf 129204361732267)) (lf 9445602263833815416992) (lf 17114603743)) (node (node (lf 3246879172297385738248) (lf 3309863) (lf 3246879172297385738248) (lf 3246879172297385738248)) (lf 132504104607919) (lf 119311039013063) (lf 130307766132933)) (node (node (lf 4228112407) (lf 12483338298) (lf 4228112407) (lf 4228112407)) (lf 3825541145) (lf 7449862223) (lf 486447590205374506))) (node (node (node (lf 188423) (lf 132507057856721) (lf 188423) (lf 188423)) (node (lf 88859811120685952352403462) (lf 128653061865496) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 106115691372703) (lf 122610245001371)) (node (node (lf 1812111379) (lf 1157564759124213952) (lf 1812111379) (lf 1812111379)) (node (lf 3288703013) (lf 16107962464) (lf 3288703013) (lf 3288703013)) (lf 5167947843) (lf 53332689952801)) (node (node (lf 50031738724379) (lf 3244351) (lf 50031738724379) (lf 50031738724379)) (lf 3959840787) (lf 58829979623499) (lf 468430992672604198)) (node (node (lf 53330676293663) (lf 10201653272) (lf 53330676293663) (lf 53330676293663)) (lf 270248416591036442) (lf 12396644407632502292496) (lf 68726792478765))) (node (node (node (lf 237585) (lf 679987) (lf 237585) (lf 237585)) (node (lf 26940786663461) (lf 102266795671606) (lf 26940786663461) (lf 26940786663461)) (lf 9371806279240076607646) (lf 68725987057741)) (node (node (lf 172051) (lf 3260681) (lf 172051) (lf 172051)) (node (lf 1433647) (lf 17047617662) (lf 1433647) (lf 1433647)) (lf 1026932878649892996) (lf 123709890961569)) (node (node (lf 837756402579759250) (lf 3342667) (lf 837756402579759250) (lf 837756402579759250)) (lf 279253966913945638) (lf 1053955576194228418) (lf 57731273498665)) (node (node (lf 123708011454617) (lf 15301927012) (lf 123708011454617) (lf 123708011454617)) (lf 4094124077) (lf 6107586579) (lf 132507057823949))) (node (node (node (lf 918828892453732484) (lf 16980484317) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128104984289445) (lf 126456320278586) (lf 128104984289445) (lf 128104984289445)) (lf 141300197744825) (lf 1135030266232406172)) (node (node (lf 10256632915856606773254) (lf 3162395) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 12819226795) (lf 8486430125394151096454) (lf 6913024035)) (node (node (lf 12684861595) (lf 3342701) (lf 12684861595) (lf 12684861595)) (lf 3825655849) (lf 14027432133) (lf 128108474212521)) (node (node (lf 11476967587) (lf 12215001142) (lf 11476967587) (lf 11476967587)) (lf 139100906021037) (lf 14899937430) (lf 132507192090855)))) (node (node (node (node (lf 1335431) (lf 9372026984762097385646) (lf 1335431) (lf 1335431)) (node (lf 1026915284316102788) (lf 16912621692) (lf 1026915284316102788) (lf 1026915284316102788)) (lf 69823216705591) (lf 1794139)) (node (node (lf 927837191354318982) (lf 140203706269886) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 102816082649251) (lf 138551887888456) (lf 102816082649251) (lf 102816082649251)) (lf 5570601027) (lf 14967070927)) (node (node (lf 101715631349911) (lf 3260715) (lf 101715631349911) (lf 101715631349911)) (lf 132504104607913) (lf 119310502125705) (lf 15906676933)) (node (node (lf 10805829783) (lf 15033475168) (lf 10805829783) (lf 10805829783)) (lf 106115288604825) (lf 16040730831) (lf 130307900137643))) (node (node (node (lf 1237127) (lf 141303419314385) (lf 1237127) (lf 1237127)) (node (lf 100617059377319) (lf 100066832859176) (lf 100617059377319) (lf 100617059377319)) (lf 105015911309487) (lf 120960977551514)) (node (node (lf 3422740499) (lf 3187075) (lf 3422740499) (lf 3422740499)) (node (lf 7315234853) (lf 128658162139236) (lf 7315234853) (lf 7315234853)) (lf 55530505183301) (lf 436900847076114464)) (node (node (lf 10404368998033204142098) (lf 3227973) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 4094107669) (lf 12175328519692063703115) (lf 131407277777063)) (node (node (lf 53330676293657) (lf 12214919222) (lf 53330676293657) (lf 53330676293657)) (lf 103916399583387) (lf 132506252353743) (lf 13429788191944845393964))) (node (node (node (lf 630813) (lf 2072701) (lf 630813) (lf 630813)) (node (lf 26940786647049) (lf 123157516910646) (lf 26940786647049) (lf 26940786647049)) (lf 35738356162593) (lf 105181121531399715726917660)) (node (node (lf 237589) (lf 3260685) (lf 237589) (lf 237589)) (lf 3154468903) (lf 12027628456416746422278) (lf 9445746397716005191888)) (node (node (lf 2214830107) (lf 3277149) (lf 2214830107) (lf 2214830107)) (lf 279253416822489110) (lf 5167996997) (lf 7047258185)) (node (node (lf 8265006124671624741008) (lf 15704580202) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 68723570860061) (lf 5570600981) (lf 9298226494919463764140))) (node (node (node (lf 253959) (lf 1153060608667254972) (lf 253959) (lf 253959)) (node (lf 8560118009301034123428) (lf 139650460008506) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557171377) (lf 53332690034719)) (node (node (lf 100615985504407) (lf 3178785) (lf 100615985504407) (lf 100615985504407)) (lf 16040583343) (lf 44535120437257) (lf 1876069)) (node (node (lf 14832378013) (lf 3309935) (lf 14832378013) (lf 14832378013)) (lf 4362543159) (lf 15906480325) (lf 1049465172316979368)) (node (node (lf 24741763391523) (lf 12886089792) (lf 24741763391523) (lf 24741763391523)) (lf 864795044787617948) (lf 1777753) (lf 140203907735783)))) (node (node (node (node (lf 1597603) (lf 132507192107217) (lf 1597603) (lf 1597603)) (node (lf 30239724216359) (lf 100065759117336) (lf 30239724216359) (lf 30239724216359)) (lf 69823216672799) (lf 423388948615282762)) (node (node (lf 401425) (lf 141304358904033) (lf 401425) (lf 401425)) (node (lf 837765199746654370) (lf 126458467762266) (lf 837765199746654370) (lf 837765199746654370)) (lf 3615931174303144902723) (lf 140202699612319)) (node (node (lf 119309428007061) (lf 3211569) (lf 119309428007061) (lf 119309428007061)) (lf 450611) (lf 128107668971721) (lf 1062977070777794724)) (node (node (lf 12819095707) (lf 1966213) (lf 12819095707) (lf 12819095707)) (lf 105565532782744) (lf 14966972615) (lf 1071986469458493610))) (node (node (node (lf 40134926082057) (lf 9445818464107210014928) (lf 40134926082057) (lf 40134926082057)) (node (lf 127005338427555) (lf 119858042454056) (lf 127005338427555) (lf 127005338427555)) (lf 140200551866527) (lf 68725987057755)) (node (node (lf 10134659219) (lf 3252619) (lf 10134659219) (lf 10134659219)) (node (lf 12684992683) (lf 128658296356966) (lf 12684992683) (lf 12684992683)) (lf 112713432342723) (lf 123710025212113)) (node (node (lf 120407194837147) (lf 3227975) (lf 120407194837147) (lf 120407194837147)) (lf 32989107339284) (lf 120410282221763) (lf 130857454854310)) (node (node (lf 106113677910173) (lf 12886007872) (lf 106113677910173) (lf 106113677910173)) (lf 855787295844155546) (lf 132506252353737) (lf 132507057873101))) (node (node (node (lf 1417361) (lf 8389361724) (lf 1417361) (lf 1417361)) (node (lf 3837174991453258285064) (lf 16107618358) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 292768064666468384) (lf 139103053766861)) (node (node (lf 85772108734596) (lf 3211535) (lf 85772108734596) (lf 85772108734596)) (lf 7449468967) (lf 127007083520195) (lf 9445746397715736690848)) (node (node (lf 2214830101) (lf 3293535) (lf 2214830101) (lf 2214830101)) (lf 105015642742935) (lf 7315529805) (lf 132506789404901)) (node (node (lf 3422855203) (lf 16912539772) (lf 3422855203) (lf 3422855203)) (lf 68723839311917) (lf 50583441129492) (lf 61030076833871))) (node (node (node (lf 647199) (lf 8523726910) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 125357211287616) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 141300197728417) (lf 69825364451359)) (node (node (lf 12282159251) (lf 3293473) (lf 12282159251) (lf 12282159251)) (lf 35737416605737) (lf 3837283095438648967176) (lf 57731139018789)) (node (node (lf 8117414157133615939732) (lf 3219847) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362543129) (lf 5436465227) (lf 61030211084331)) (node (node (lf 3020234789) (lf 14630920282) (lf 3020234789) (lf 3020234789)) (lf 1135012671898615964) (lf 729161) (lf 140203907735727))))))
set_option maxRecDepth 524288 in
private def p2311546 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9461e8c37112130f619080a7014a30f42008c3e988302a40538749181530f619086e5014e02941d5812d187a30fe246836b067e0cf406a820313ce0e5c4f54c3d911a18cc59a89fe985b283c6168c0e98771d243b2876713f627ac618c203167130b66168853140e029c0528c311876309c2474c3b8fb61b9405480a708de30dc50d87dd1416284c42288470f4a1d9461ccc2113f530de215888f13e60c8459a869913fd30c620086e5014e029443f8a1b085610c44f989ef0642227459a848f13fe1a64447837306a203842fa84d1186230d637280a9014e1e9450988490fee1d243958a0a986327bc37289f306422cd44ff80a7014602143c48c210a5a27ec30889e701aa0dc41a78341043207d41ce82790a2a2f7a616c0a7014a30a62458c27914e284a60ac0a7014a0dac1b98485084a27ba607cc151406303c5078a170c96309c61489fb180a27dc6168a1b0152029c044808700c2017c42d885f0f4a0f141e98a1313e61dac42187db10fe21f420086710cea0eec4ff82a10c62007c2a74c2d942e3054501864b186230b4619c3c510bd30c621589f3185f0f4c42f4c2d814e029424588a1142530a650180a7014a0264278861510b6217c60287a50f5a1ebc1e283e507a627dc509805b13e6234445b88dd1852286c4508c2b8856122a614c0a9014e30a43ed87dd10861d7c5054c29934e029c052809910fe21f420081930cf212140418393083a27ba613ca17141e281c3d38c15184b280c60ec64b10b5305650b85f7182a183430789fb183a279a611c7a718431d5c5fe4c1d870e03545078c1d0f5e284c45589f707ba301419f8655109e17844d38099096a12ac2ed805b068a0cfc46881df183f0c945834c1d90ba0f744fb8c1b9156284a60cc4a90a492c1e45b8b06982f10041e2848a982b303c05480a50dba19c450b80a700c2017c60a864313fe1a2450d887d0fb6284c42288470e1a1f5a60ac5f70d0a183c4ff89e71827171c6064c118f4e216a607ca1700c2017431d866f0d7a1b345ff860d13f5301e60389ee981b03542ef4c0b9092284a5ffc0a9014e2ffc3a48a13109230263d2885a97ff2ffc42d4c07886212325ffc0a9014e1e945098bff109130161ee885e97ff283c05480a70112021c5ff8a070ebe1c343b68a0b108a27ac37587db10320e14449872d044627bc218843b0c1e27dc4f989e7079a300e1908c0181aa0cfa5ffc6e50f4e2ff625c870292ef020c3f588e512c225da4a2c97d12890fee251856909990fe61fd806907f12e8e2de8ba297f70e445fcc23b04f92d5e1fa8b5697ef08fc3a14bf58ff608fc39f4bf387220d825f8c1cd0cca1b6a5e0c4ed17812fbe2bc806f0cca1f5a5f6c575098d2fae2758beb0e7a17d43fd87f90202025a5f5c01f09d61cf43a187fb04892fa62ba84cc97cf1fec4234be58fee282a5f1c05f00c202a43eb884897c30e0c01f811297bf18e431885f5018619840a74bdd8bde143c2fa4bdb832e068c2454b138cc22c4a5ecc4e7094d2f5e218889297ab184c36f4bd389c61cf25e8c7650e7d2f3e27285f0979b19c45da4bcb862e121a5e4c23306c92f1e11d8364978b1f6c43f4bc38d1a13842f94bc18ff21cf25dfc7db10f92ef610c8746977708641a74bb985aa11825dbc40d10fd2ed620688809263020c21088e312ea24c25d9c40711012e1e2c18b8697630c2c24248e78106231c4734baf87a60eaa5d6c4a109dd2eae0a683c297531f3c0374ba78fce21f25d2c7d310912e8e3e7884897031f4c5c04ba18dc61caa5cfc6e30e5d2e762128362973708ec39f4b9988760ef25cbc6a1172b202c4474b9389ca1cf25c8c7e910fd2e3e1798096971b13443954b8b8cfa1f8c4424b898cf21ae45c3c58510f92e1630685ee97071a142f74b818faa01ba5bfc7dd0e652df6193834e91df25f44774b7b8ce222025bcc1a708992dde440858f10fd2dd6041813711be23c64bf88f096e711e41de4b7187da0ef25b7c40111012db618b848c96d71bac3964b69879a217a5b3c6970a9218e25b2c67110f92d8e3fb889096c319d44404b5f8d3617d25aec317091d2d6e1e383a896b3152c31c4b5787e601ba5aac4d10be92d4e42585e096a31a642fa4b4f8c7e217a5a6c4d50e552d2e3758b34969325ec4864b47909e17825a2c58f0e552d0e2728742927f25ec49f4b418dd6214259fc7dd10fd2cf63fb8846922f25d448b4b3b86420f4c19e4b3989721c1a59bc6e30e092cd62e38850965b16845964b33853a1e8a598c7ef0f452cbe37287a70f112cb617b809696571b943c84b29851a0efa593c7fd164b22644474b2381aa28a2590c13d07792c7e21f86a3112d2c760a68632963710a41de4b1984460d3a58bc8b900192c5606785de95ff00341028afe9627197c0374b1187e22bea587c79d0f460b2c2b6806e961b237c585c05b1176234a584c8b7019e2c1e45a800c960b152c3d04b0381ae2c060068aff80b622d44be88d095fb23744be895095f71f2c3e4806e95f3152457bc69d0c612bd620b887e95e70f7442e4af189ca17aa577c4b91519136e26d8aed8a8a129a575c3b90c652ba6113822915cf003404188b912fe237a572c8df01052b8e06380c495c30c9c4284adf89461e6a56ec39502512b6e07d85f095b3139456bc23b0e852b561b9838114a12b4e55c874b1581) (q (ReplayFast.packedGroup 6 0x2342677c67510f933a639584d10bd5337e4ff805d00c218ec66f860d0cda27ec2e38ce919db214c5034ceb880e21fa674c5f71919339e190833e99cb1dac4244ce38dca1c12603c36b180d2386470808297cb1d245f24ce18de621425f2c8470ea22f9266fc05d00c219a264ac0a9014e1d2464a4cdd8fba21f266dc4171101336644e8bd699af00740a68c7a99ab18ec42d4cd381c20d42668c7990a9d333e1e28ccd8c76217a665c1f50e09332660289f6998f282c1118352998b283c3f8884499871fdc3f88a0b0dd6283a660c7650ed6282c3718a06997f216c3ed87a5108932f640b879a99770f142424cb9884a27ca65bc401069d32d618f833c996313446444caf821e03842f84c9d8fb6224245bc203166d1af6030805d0d7a1a3c34c86688d7b3274338806100ba286c35e8a030cd218a450988b70f7a02a40538caf196132ce101870699632efc4224caf995e1ef4411879a995f2efc65648d1877a27ca45bca0f143618ec4d3809910fa22043ed82e10fc61f7450585fb0d6a061404188dd116e234465687490ebe1d9450389fb0dca318c25c8b391842178c15b815f00b532b605480a7108e21ac4214ca9977e1e6a650c7a50e05324e2fe8c92988b03541a0487584461cb2360c20306791af650d868513fe171c35e8c4513ee32a44f7831f0d0a27fc3608c9d0ce218ec05380a5194221d45b7848a99571ef440c4ca98c76329c65189e6994f02940518ca581f60e4c0944ca38c063032650c5c70ce2187c428887d0a5a1e143ed8ca0988b1a144ff85c70d823274338863b0152029c310887d110204b43ed8401080e27cc1de8875188932863cd8a0e993f03ec0944c9d80c2017433786850cd9326e1e383aa99330c7c4284c97814a028c1b5838d0252279a64ac84710921fdc3e68a0b0e96281a649c1b70d6932461018344991f02a405387f10f7a2112646c4b90bb9322e3ed884299131f6c3954c878eae2ce2642c2410e8d320e1208742990318f42ef4c7f8c76177a63ec5c70bbd31ee2a7863898f31f743954c77864e0d4263ac0a7014608ec13a4c738fba1cb2638c34f049e116a25bc4b70e0531be197885098db1e9c42e4c6b84461cba634c64d18cf17242e58b0098cb100c1a84c638dca1ea425d870298c3095c0894c0b8152029c3d28c0a98bf269c04c80cb01a62c0262ec36b18b70c7c1a94b17836203440864b0d88020da245cc97f117122ee45d84b3162d246e5868082918f246c29988c7129d1f5e05480a700c2017c3fb8b3d0fae210a62cc2b5055e118a629c3211669313e18f8350989b1e443c585590a65312e3d38af2987f1f745db4c07814e02941c08373180e27da616c0d1067d303e1e3845c917f269c04c80e501ce2ba21adc5f7141e303c4298a07185a27dc61f8c4d141622fc50d8c4b06b627aa625c74b0dca02a4053808500ba080c59b87a51426226442288770fb61cb410c822313de30e44f9843b077a224c1b480c30c56054261cc38106420f1c19e435b917e286c6078853140e283c37280a9014e0d6c3ed8a131132211442387a50ee230e21adcc4f117e286c2fb8c0f185a27dc4298a07187e3134505874b141e1b9405380a30e5a1cac10c84d118a607d413c827506b62d546258c5793f61dc4509435b823a0d6c1cd4c538dca02a40518707167212a44fd8a130ee21492627c8bf143617dc6078c2d13ee214c5038c3f189a282c3a58a0f0dca02a405380a3189e1cb410c8a131132314c13c884903ea1e9459b4c538ee222644fd8c4b1125313e3ed8891121b226450948bf8bee303c61689f710a6281c61f8c4d14161d2c50786e5134e0264043805f0fba1cb4395887d10fe086416e858b032610042068407010627bc4f988e106d20d841dd88bf023a0a84486839f03b209341154c4d90a6281c5078c4d0e921d5c3ac89fb13d6284c59e8a1b10a6281c37280a9014e313c43288430fb621fc2068ad913dd313e05480a71092211c3d287db0f1621fc1408401080e314259ec0a9014e226459e4c4d90a6281c1c08a0f014e028c62781f5040631344f58c5304f231563b38a1298a7021c02f8219046a08ec15089ef069e10042018c51877627ca627c6e50152028c59c870713f612a45098c3b09ca149261fcc0f141e214c50386e50152029c4348871187e284c61d8848989b0c7c4f7884f014e028c0fa8203066a27ac2f0823b04f212e43b489fa987f303c4348871187e02a40538089010e2064622c845142530fe6078853140e30b44fb8381078a017c02e83f710d221c46208a0f134e0264622843b13de0c7c61f4c45988a282c6078853140e30b44fb8381078a17dc43488711882283c37280a9014e0224043889311221f6c409872d1092086462589fb0ee227ac1018223068a27bc06a836106d204744f34c4b89721a6434789ff1406171c31e85dc988b303c616886900be01741fb8c45063e27bc21d8c499122311e3fb8a12988b303c4298a07185a27dc1c083c510d221c46208a0f134e026461f4c438ed21cf261bc23b06d130b66078853140e283c4d380a7014a026461683c510e621a443883ed13e60c846208c37187e0dac246840114360c845078853140e1b941d58b35025a27fc44086710c6530fe3728851067e0cf42e585c90bae035c0fe8205001a1c0c45a87a9116e30f6468805a986f) (ReplayFast.packedGroup 6 0x32461c8c300192306460800c917b22f40064c358dca2cd25fec7db18691d363a68bfc97d700645f54ae980622ba2688c0191a21351e3718d46962f0dfc58b4be3814e2f8a5bfc6eb16fd353e01d8d4e9a8b0e4c6a248b78e9e22da64ac89919292fc64548bf081d700bc0754303813e0c0a180c09f060106e604e81b8837b02740de41bb813a06ea077c02f01dd03b601780ec845b00c4116422b806208aa117c031045d135e01984d689b300cc26c45af814216ba2d6c0a10b59362615e8d88863b029c18e4d41815235025d6c03b1759323e44c8c8e97db00a45f64be980522fa2277c03b09dd132e01484ca809b00d402645c1815217022e2c0a90b89170e05485c281b7009406d40dd804a037218dc0a706350c66053831883a302940e841d7814a075a024c0350091012e01a804a83a702940e94b2d80762cb2081c0370205092601c8248848b00e412244c78052131a06fc02501bd085e013821683ab02940ea424b8072092a123c039048d133601484cc899300a426444cf8052133a10ac0270429084e01382128423009c1084d69814a35a2060c025018134ae2b48d2a87f700a41fd48b58dc61bb4377800d040e22d44be8900863b0aec18e4ded836e0dfc22e4deb82fa19bc6f4c06d07fd379e02381289bcb1a5c3184de389da1d1a6f0c1cd091d377e2a4879a9bbb07242474ddb8b4616544234dd99082165c4244dd797761cfa6eac54910061e6a6e9c0470a51373e2728dce9ba313942fa4dcf8c1a14826e6c60d0bd5372e0d0819d0be9372617883ba9b8f107443f4dc5808e04aa6e1c5a30b4217d26d5c20f04fd1e5e3cb863691bf05ac24448d39b5a1f8c04188df12fe234c6d587af0f5a016a6e0c4c1094d36fe0d083bc9b7b16f436e4dbb8f7e1f040374db9852a0eea46ec8dd010536de29e879a9b6b0b041504db38d1e224a6d8c6e50fd536be15b833c9b5b19441f2885e9b57217442d83e507c6193c02d4da985c20b7c1a74da7883e369633d88809b4703441f2833e9b430c7c1b983e510be367e0b3833e91b3016c4b088d89b3b212c3814d9b82f61b626ccc6150bdd365e4208573108d365607083529b27073424548b9917200326b8c73101c235c249bc97b126d364616982d1069d363e14d83ba9aef07d46bb4d8d878a0eea6c5c3c5018e0cfa060c0c102da03726c4c1ef0429361e02381209b0b07c41dd4d838c761ad26c0c801112d35fe17683c29afb1f6c5b24d7b844e1bbc3964d7990ba35de3d2871e9aeb19d466e4d738b5a2bf657e80829ae313445b285f49adf0a741dd4d6d833a0ef26b5c699112d35a60ca816b03a5359e0d586b89acb05ac1de4d638f761ef442a4d618c7e216a6afc547094d357645585bf108d356e1e183bb02de2c3a5d4c7d1175124ee4be893a9ab308ec1b04d57864e105c1d54d5595ea21fc6a9c40714a111261208368888f112404884469aa3194442f81610d69353e21c8b2c9a9b0bc41504d4b8cc619940374d498c7a19d4649446b88f211ac1b043f780d601b41fb4d478e961cba6a2c42f01ee0d8a6a1ca71079a2a0a6a0c5730b812ff63718bfc9a7f0c9c69ec403069d34ee25c8a8a971f00e45c74d398ffe10f44484d37861a1ffc4234d358bf2171c6464d3386420c7c5274d3188861a8c4494d2f834617d2696c6e30dca2afa46ec97d11b934ae251854e9a530ddc1a84d27912e223c21588b29a4b1d9467a497192fa25c268bc3210679332621d8368983308643974bff8dc61d3c65947358e6a285c60c8bff1436285c50980a9014e029431d885b10be1e941e288450fb621fc200848b1991330605480a70f4a211442487ef0ebe283c3d38a06995b10046694cab8dd61f7443a4c198c763324509805d00c222ac337473598322ffc50d89ef0d7a1cd42f585f501c2345c620c31f06e60d4239acbff1436284c26887351881306650986bd183217d42f78cab10ce02a4053886f06b61fbc4224cab89a22ffc50d8a131883282c4338cf719561d2439586e319d930665ff8a1b1426306426887351416219c429886f19ee281c6208ba08e6b02a4053886710de211439a8848983303ec66f865b14261af42f5861518321d9465687ef06b530665ff8a1318321d244338caa9833282c66080fb19be196c35e85eb0c2a280c2fd8a130c7630646924cc197fe286c509886719ed306605480a31096330460c85dc9a4b2ffc50d8d0914161cb410c80fb19be196c35e85eb0c2a2ffc50980a7014a0d8443388731956122c3b8839e97ff284c35e8bff1132323c64a8cf9111e282c3ed8cc30e561344691c35b0bd534862688d1f81c217d25ffca171a3e284c35e80a9014a18ec44f86df111e18343f88bff13f5347e02e80610cdd347600e80c318f5346e4f380fb13dd346660b887e9a2f10044f780a7014a105c20689f313ee0fb4242811d1a0d345606a85e29a2712e427d4d11803a13ac08185f49a1f20044474d0d8fb61e72685c4b90bc53426200887e9a0f02144d581031a0b030c1de4d03836e33fa680c1b7071a33fe06a810c99bf1af405480a500ba018466f86690cda1b7c67ec8a5142533ee101834099f322643fb888e99ef02a405387db0fba21143de8a0e995702a40538087011232b4655884899eb02a405387a50f4e210c3f78a0e99e708d439f4cf1807e097a468c401080e))) (q (q (ReplayFast.packedGroup 6 0x355420c88dd11c22b9447b8c3d1d2212bc58a88bd03f20d0406a8a23037203ec35d85ef0b56184453c4b158b962c52257c5c9095e1772763c12d07553b061e38d170c2e3b0c203887f078e3b1c33c867b0642080c42989cd140a3b0271ec3511b5238f40754ecf93ca26b4766c3ab16ea0ea2763c3211102106c20c840713ea26f42fd8eb51cc238bc7658ec703713b2e47b88f911ba3a44764cb870d613b1e06a834104063b164298a7e9d870c8430b89e9136228ec20383c710fe220433d86791d833ad419f83ab0752033c5ba4ebf89721c2a75ec21918e53aee149879c9d730f1c0d7845c9d6f291c3de8a489d0b08147424eb586420f44759c0d7067d3ac60cd848a9d5f006400a80389d5b00fc1304eab8f1615643c84ea98b5600fc2824ea789d61d1a73fc2030dc622dc3f48e7e9ca71b943f28e529d4b1f345094ea38406345a750c2030e152dd616d8b749d3f166c6954005800a2ac45208e9995363a6474ec85315513a6e37686ef15cd393e2e385dd0c42187c440887d0262155c2c48e4e9d330e142e38a0113920c8410188511d1e0d0437386e90dc61b9406b80cf15562ab45838c3d0c8212ec2ee85ff151a2abc74bc4e50eca15fe3f7873c800b00144f08a19149a2b4455385c7070a17ec2bf8e9590a62af24a0c55b0d7515fe1018e38800b15fc002867512813a4e4298a9c9d2319343248b0a9d1f0e14730c3211cc100162bf85fb000a25064a08a9d1c87214c5524941870a17ec19082030eb2390c3c2c34102af212c2eb8706800b220420384190836391443e83210b8e18f4745815710a2187c2ee85df0d6a001403d87850aae035c4a04e8d83f207fc6334e8b8c7a171c6064e898b92172c5834e878c92399a2bfc321149628fc2bf8e8590a6290a2bfc6751102106420d85fb0b8e26c44f4857e9d0703ec0924c0d8bfa3032740c5cf117939fe3838ae50ac62c2a73ec8e111d603ba73dc7b700b625ba73cca0913a2246a73bc75d151d39d607d85ee99d31f743758ce89ce71bc4738c5cd10a139be0dc86ba9cdb07e40f54e6b844208745734e6999ba2aaa733c5ab0d6139961c98e6381f60d8a730c3cf1cbf07fc19e4e5d9946055a72dc2fd1235396620b8b189caf105c1a84e55843207aa729c70515ca1ea45854e518836393e20c891a9c9b0f1419e4e4b955a392637288509c8f04cc5804e458142027435c49ff93fe006400a801712bd390e4e289fd147e080c1c28e389c8312f400689389c7f0c844284e319c6204d271ec8eb11c138ee0dc88c511f925060dc8535128223f271cc32110a20d0468b86e70dd2035c06783cf160e30f471bc6491c6b12ec2ee4e338dc621420abc5c70c7a1ac435a8b8711ae23f40dc81570c4138c64788ae48aff18f442885df0c42187c37386e90d6202bc2bf8ae69c5f1ad45c48649123538b61c08385147538ae1c28373146d1b061e386c09c531a8435180189c4f16542cf85289c4b100c1e6845a9c470a746ad4e2194ba1e9c52c4e1f8342054270ec38f007e098a70dcab30c7e2a9a70ccabd0eb2293270bc19b03a5385617882f503e5384e11f87469c2336ec3cd4e0f8eca1cf2706c59f0b36129a6fec03b006e17c2639c6eb18e5354e6a98dfc9c17101c20b8a509aa7220466d8d529c07380c704cacb0f4e2af2703ccdb14bd38160d0814e9c072b2c6fc8abc9c0334b46ffc7a70e0537f65328bb5149d37ee4bf89691bf31b943814df7958e1e9c55c4df581221a92635cabd149a2b1453186e318d537ce411882d0f3537c66f886050c1628a26f8ca8d1bdf18245124d89814601324dfc9e3137d2dc607f836293c70f4c42e49df85761e724edc95f0c7e26a24ebc06b029d274e01d80390e8d1f663cd89cb0fb1271e0f789c6939f080c59d49bf937e216a360c32106fa1b024e5c79b05821e8a4e3c2bd0421270e193840306ea2c624dfca6b0c7e29a24dbc201166d00864cf8020936726444db49af931a26ca4d5c9a1135d26a64cb89aa932b268c4d4497f933a25fa4bec99312f925ee4c4897a92eb266c4ba4969933225a24b2c98b12c925864c7896092bf26544af49bb884a2dc204bc987012d25364c3894c926b261449a4035804600d2015c9810055260e0138d88863b0b9418e404d80460132024c0230091012e011804a8087026c021404181360102022c09b0089010e0168042808300b40204045805a011204bc983012d006600c8096802f005c04b4015802a025a010c9db004126de4df8020936726dc01049af93be00824d5c9cb004126a64f1802092ff275c010497d938600824bdc9af004125d64e9802092d3273c0104965936600824b0c9bb0041257e4e38020929b26ac010493593520082046c08d0041022e0458020807700ec01040398072008201ac035004100ae0158020811f023c0104037806e008202dc93500b5003649a800c8107258404148c392c2230a4a5c961129923fe4b088fe928f25844af48d792ea235a462c975118923064ba88c0928325d44a5492b92ea2502490c9751241233e4ba88ce917b25ec45e490592f62412475c97b11d523364bd88cc922725fc4b4491192fe251a484c97f1225240e4bf890291cb25f449548e392fa244246dc97d12111bd64b286f48107239404148d791c6020a02dc8db00b5235646a805a918b235c02d400d918a) (ReplayFast.packedGroup 6 0x3b4643d84070cf219ec3388ed09e83101c2008e631e7f28cc51188a714613cf61ea885d055a0ea279dc41b08322b9279ccb870b1a140a79bc7b3136d395e1938e569e6b159c2e04f1f879a3c360db845c9cdf3b2446e8e3b11ee157c7374e1b9dbe12e43d881fb18ce1772002c0051e1a3c7c70d8c2e9e3f3c340028f35070a3c340028f1f1e6b290479a8a3e9e3f3c340028f1f137f26fc54d8f2d87a60c846178f1d8756186444049bf87a6345c0fc8321067e39847518a9b140227241d089bf185e159432388d9123225b47968f1d1ce61ed2794c643185d3c7e78680051e3e3cd44fe8f289e3f3cd44fe89c51e3d3cd631f8c2e8313062405a81369e67063c0c281109e631b8c3a787069e5f062c78c4f2d815e02cc1d7885105b23c8a795c01712c93ca619083d3185e36b41d588810c9e19ec78c4e678c9e399a71dcb0b1c762b92793c31510913c962d486b89c7719e47648b870c9e38ec35c4f238f060a22790c0fb024d3c7e617864f1b5a106420d832107a6345c7308f1903f22c2c46c83af15ca246433c828911a621f278ecd171cc23c6e0fc8b009e330c84730833f118a02bc47a81369e2f39845854f0d800a3c3478acf0915653c4e0c286b49e1b00147868f091e230c841e9885d075221fc3d2877f05021f6c3ce8aac9e1f1e1c1444f0d800a3c347848a409e1b106420d86171e1227245008f0b870a0c841e98c2f10ba3a3c68b8eb5067e15940fc80cf0baa30f446a88bd10a223bc47186f1026e0a241d74f098c9630ba764c6791d913bf646e8efd15c93c1e2fd88dd15ca3a4477b85df0bba12ec2598c3d1e0b033445c4f0389721402780c4b91dee177277fc5fb11ba2b947488eff1dee177a77fc0d301963bf661e84af11713bee3b28b929cab13943a348bb8bae2144383832d1175175e37486e71171001600285d71caa2ac2762c7dd155939565598a411caa29f41e3837d1d463a7272ac8531552080c50089c906420e1475183c50682033c06a8a291caa220443f86710b1e3b1452b8e3d03220d42762cd450726280c4cb80fb0bea0d8c1b284d1085a086476d8d47155539563ac8401082e295c1c9848705f6097410c80fb06cd175e00285d714962b4472a8ec514653be67488c0d1def17242e588b89deb237457288e1117a30f474884ae9d8b03541c185fd142a2774190861707423b4c75a8e61067e0d0455d83c5078e07e471c8a871d8a100420d84190fb621ec7618e2f174e1f8c0d58ac315922b342458315061e1eec3af879d0e7e3bce0f8829e9cab292c1c28a4b0c2e28544ee8e55150e101c778ce39187139560828a1513ba11447778d17142a17ec730845113ba04147778ee70832106c75a8ecb0cf22b9474888dd187a2324761841714c20e4c2008321078a3954428848703ce0bec12d85dd096a010a777ce611d6a07e471c8ec50836106443d8eca9cab212c2288e611d6a041450a89dd06423b9c200841b082e10641d18ecb14c219e41c980fb1d8639541b345d78bae0012772c0d7019e30f446a8b07119a0874021825e8baf175c7728a4c9dd70f1c6f64ee99512100c5314ee5870a28644f08ed31d29175e2eb8ee51c56214c7748eeb11013bb607d8bce9dd7290c1c38a1d0bf619c407d85f50bde13443088a3d0eae12e427d86ab0bba178c425833916713ba61c38a1d06d610047314ee5870a175a76dced9048217d434b8eae979f18445e74ed9848213b47574ec1897217822ebc3210c2e3b0422885d71db617ec75a8e610682033c06a8ee51d9a3b64773841b08323b2c33c8ec311ba2b9400588c911ee247461e8e9103721aec2d580430606096c13182191cd61d244298ab516862a3a765c5fb1d9606e47174ee7864217ec1a080d5019e398475a887f110219ec33c8ee71d86237457288c911ee247461e88f11d2206e409b86bb076216ac0f180430606096a773c2d505b60b7c12d83b104ba04dc3ae88f3119a010a772c7591dc63b4c016803104bd3b8e04d809f04c53b8609686329dbf12e43ad85dd10962ce276ec2d505be097276dc4510642185c10181f903fe17ec75a8ecd1db23b1471c887b083610647178ecb037203547618b87174e1f8c35886491d1a236437ac8510bc2126437a4ec38bf63b0a76cc853139938e62fd88810cf219ec43f8eb503f20c8471c81ff03f2080c19086491d223a3446c8ae510a21f943f482db0dea12641d4833b0bc13b364298a049c732c5471c85c91d6f1774742c49910a138e646088bd11ea238409b8ed88baf0c844f489eb131626c442985fb14863a141a08e3901aa212c2eb8a1d0e0e1d243a58757148a28f4524861109ca383c3a185eb17821fec34d80171d5d3a162fd8853148626c44f483210c2e3a140fe8ec51d6e19c433d867910f63b3431d8e910c662b940968ed985b60ec2766c1fd1d6a0c8458a8ed506763b3276ac5df0bc63a2425d8c3c9d8f21dc31983c51d8d3ade4f489b10bf63a144298a4303fa3b1475a845106422204200841b083238bc76581ab0372035419f83c509163b5443b8ed70fc63ada76bc8dd15ca30f474884bb0bc53b564c589eb16260c545244ec58bf63ad443e887f0cf619e420c8ec391ba23845728c3d1d2212bc58a88bc9d833b0c76089f5137a3b14769c5fb0642080c3ac87851c713b462fd8e611d6a26f44fa832110fe)) (q (ReplayFast.packedGroup 6 0x1222777c18303791af67cf80a501521af43704e9d86422b3454a83851d3a19c44298ab904060d04777860f01aa28c2777c38504061d7450889d907423e8c55185ff1dbe2ce432086e70dd23e6274ec385152a28444ec84511b121a9c4408cdb10fa106c20c8a5f1f0a28c4616860b1d3a237447088f711d63bba7c1cf9d1f062b3263cc6eb18f13e8e5f8865b1f3618cc0e3814f01862e0a7d0c5c70642033c09980bc9f3f029405486de9f3b2b341c289d908a213c41908e8f10a62ae41018759068203540ab80cf1176232c48f804304c6097c16883029f37196c34286da9f330c847308eb506823e5e5848c3c9f2b0c847c04f799da63de47c5cf8b1f113e4e46b8ae512ba1a042e38b0b1f2312d47c7c6410bb93e363078e749f170e1419089d914222a1420383c71cc230e419f83ab07522ddc43f81f9031a02bc0ac82db0106235c57288b9123223d41448e73026d3e265d98a849f0f2e1c2c585029f0b073c1c9860f193d3bbe0de8eee9f070e1454283c71d46214c55c4f8181aa33ea7bfc0d50bc13df63388f7b8c1a2bc27bcc8a915993dde32883d710bd3dd66a88e6718793dce15b885c9ee3098412f82af06053dbe3d7885c9edb04241304f6b87123da60db84609e8317ec19383511c7a172c05680b51e82177a7b3c6111ce93d96377821d0e593d8e251856909913c362038f0c9da7001478a8ed29ec3233446a4ed3800a293450c89e115660e147b08ed315793d86002885315a13d7e2e385dc9ebb175446a8f5b90a21bc445e4f5981c20d8a7abc1b502ce1ad27aac3531ea702b40754f2385a609820f4c1e91e453cbe46c891907a60c847974f5187063002797cb3b1e5e0ebc0fc82889e9f0f4c6178dad10ba193c3d98c3c9e9b049c094817303a93d2649e84d69e8f3bdc4284f458f3621ac3184f17870630b478b4f438b261712788c3c5067d3b9e2cc854e937f3b9c3184005800a3d0c4e48a0114820e144df86171e22106c20c8f0a9e873c240024eff880e3baa777c03f17c2044406480ee9dcf068431b4ecf8372235c47e4ecb8d72157435a4e9d8eba00fc79c4e9984861d1a72ec0e1021d38e611e83609b3f163427d4c719e8a294237aca79114e2a5203dc22316f901e61908d9e800b0c8403c8ab114820e140028cdb110210042038a7d00f6295c7328a28800b29041c28321000a01ee06a834104063a72002ca41000a01ec74c46a98ec22e4a03dca290ce229041c28a011392185c37a8f3f00f631c443f8b7716ea0f1c3544b7586420cfc1d583a9019e06345ba4c718c7619c420b840714ae29f431980c11d9d1bd62fb8e7514ae1aa420b8a41070a0c841e38c71187101ee5208a01139201ec354ca7d114e2aba12cc8d712ba1a0203dcb151d1e3cfc1908407078e30e443f8b7707520eac0fc82db031a3bf203cc00504b201e4440841b0832101c03d89e9136228fc2e3863d0bf6397203dceef00f63d221abc3d1067d01e633a89c513fa28fc55280791dce101c53d88a715450966002825906ae22042038f470d5201ee326864901aa17f41c188810832106c43e83211d1e0d04722820303f23bfc46c807b174e1f8c74686f49b3f0f446cf46a98c9a220420384190836100466d85fb1d1e39147658e3913690d5e31d83210ce219ec33c835713d226c4319812d0d5228741c380d5067e0f3c7488f3b1e851aa64d889e90cf219ec3548f4390fe3d061d883ab05560b6c7488ae48d53105c7a18a3686af1aa41ab4ef18aca2c2a354c3830d521ab406a8ef10136044a778c61700f13b3e07d85ef0c22362477843578d5a185c7678357013e28544f68385082e11844fa88a714210d5e33c83211d1e3a441ab8417136a3cea767c6a90d5619c4767809b13ca03ec2f785f50c2213444fc875d0a053bc607d8393024211d47314ecf8c92193433c867b0c2e0c847478e91187a23bc7678ee7000204dc1d583c71e813b3e20084071e7638e64de8e651359096600282591c72336c51b89ed1e923b3a71cc3210cf619e471c89e9136228dc2fd8e2b082e2bd458a8e3d16fa36a406a8c0d15ca0d040ed8ef69c7338e477880a1013a17ec35d4ef18c2e0c847a683579dce00bc018835713693b9e1c28ef11dcd3d3620b8e0b14c23d164538a5e84b3001412c8f451102101c7a48f479e8e292a7a4c8810832106c7a44f4b83f20d027a4c5fd05fa3b2477f4f45864238e4525838701aa0cfc1e38f46985b0c841e88c2c9c73185c2fe82fd00f33d1406a83830cf219ec1908eff00f238e41a04f45883219e433d8eff81aa17f41c183211d1e0d040fc8eff005e00b40874259800a09645258f451102101c7a3ca3b114e29227a2c5fb143a26c44f483210cf619e47a1887f1492229c51d8e2d078e2c5461c8eb50752077415482db1df93d0e20084071cca28ea12cc00504b23bbe2fd8e451d9d3b46140879c9d9f2204203841908363a3c79f8eef1d951abe433863284b300142fd8ed110fe096417ec0a1013a1aea12ccf3f0cf219ec30b832104b226b458a8ee7078e3b3a12cc6790cf60c847a183c706fa116c22e83a907560bf417f86af0c2e2c5409b88f5122e235c68b8033000600b401882590512140c63989c11dda27427a1c6171e833b9c777c9dd137a229c4ec4ee7870a3bbc7734f3f870a3ad2768c4071e820dac76883931e7d) (ReplayFast.packedGroup 6 0x58422d50639136223a830c6110bdd417e06b85dea0bb171c651505b83fa3bda82ccbb51321415e20f8ae49f63073c36d86dd0c263ec282ac80d012d414e0118f84a0a308dc2168366a09f08141ec833ca09b2c2c825cae5209310746d4887ea0573b2443e8881130a260443d82e11aa240ac35a5047930a004c008800f0fb61fbc43f887d12ea10747f3874b1741411614d879ca08739244ce410b8356038401280230bee042c0918988a08310341a7503f8df2216a81ec5d310a140ee42890398dfa178281bcea1040640d62ed8340a06717a436f46f990a21be42ee503186821c042f1502f93363bec272881f0a4940b62d681b30d7540ae0c2891a9a1b343443f4ce38406338a814c1cf0919407e0118027203d409e3ac82030e0940963498b26a04706ac09050218356117280fc31704fd40763ff87fd012d406e37386e9160d40662e585c915fd405e44890158d461a8421980969e4300940118f20a027192c4cb50118f7a1e6a7a1c0290046019c2938f430a55403e170891aa01b12ec805c4b3160140260ce8632a00f009401181c301ee0482802c19b03a9400e3d983df10c540061028ce29fff1f1c3e2806e8eab1d543974ffd88020ef27fdc7bb107d3fe61de82bf07850b5e16b81e3050d3fde426833c9feb10ec1dd4ff39406005c00a89a89fe318cc31c817d0ad601ba57fc1fd15fd3fbe1f18fed8f6621727f5c6e9064621427f3c0331fcd3fa624984d69fcf2c2c79f4fe390a20d441a786ed01ca039c5744fe18d42202c44b4fdd914636ca7ecc19d02053cfe2c5819315c93cbe1a882dd06a53c660648325067d22ee3b780470a4d01361178ed311760132785c017003200da45dc419083630bc7f08f2f0c86184c78c89f913823c2a026c22f07a63e7479f8fc71da60e84117885711760fe445586bd07a6105c2008a591fc601347ee4f3f9fc63f1c76983a1045e215c45d83f91156105c2008f3f1b123c645298fd914493f960e7812a9fb30e4c0e7848d02560b0c0bc83fc9e7f0e8442b8fd907f1268633e8ba6917708bc1e98fc706423b4c4d08f51080e106420b841b08023cbc30988ba9e5f30bc32189ad13ca3c2a4d0c22f07a6101c20b84011f8e3b4c7978fe11f3a29fc45589a09e5f3f8c1178407082e10047e38ed31fca22ee78c8a79115622ea78cc38507a6106420d83210eba17fc7478f3f185e217419f86430ca617542ed88511f0e3c647978783075d3f9611784070832106c7f28f29137a27d47854fe5845e3f667698fc711561af42df8c2f0c761b840e7898900923f627f1c22f1fc30f4c7efc3211ea13f767ce8a2a9fb71fbc39f4fd991561af42df876b0a561c5c2628849062a01bc0e68fb50dc13e761c28ea29177294c7ce8a24845f3f1c1908ed3117608bc1e28fd9070a30043078a329fb30f1419083851d460cfc06a88531fa3183c5154f878142026c28289f88f1b19f443e422f8bee101c20c84170836100419086a71fbe277450a8a871fa222ac1c28e8f185a0354600822f06820e8c55d81f503f23f647ee878d1fb6183454b875d1f0d1e363d287bb0f1a2b227efc8a50bee101c20c84170836100419086a7070a3a3c79f822f10a6273450289a101aa30041a083a303f23f6431d8fdd10ee1e943de8ab70f1b1f8c43e85870f193f36101875919c522ee7e38ed3080e105c200832107420e1445d83c518023f3450b8a61150e28cc455804d839e0e4c24682c307fa05f40bc86e1025616fc0264fcd86420e141e28c011d46101c20b8853114a1af453f899914560fcc7e681cf1a963f5e2de86e09f9b2d5c0118025131a26240e78393025522ee1c28407082e100419088bb1d4630047e888a510a6268653f8a591f3a28aa45dc385080e106420b841b08020c8435383d1079e08bc7e689dd142a268450b8a8715763f44455860301aa0d040fa81f91fb218ec45d8fdd1fae3f6e43e8ba70fb63f6c5614fdd9ca23cec2b08ef70bc13f6e3af873d107e1c7c2df85bd0942131a7ecc0d50c062c542ef8ef71f913f5e33886d70db616fc0d58be1152d22ee45588bb17513f3620b8419080e0f3c1178401114a1af44298a7f133229647e6863b0cb6352c54e83150b8e121c1c98ca314553f3645286bd10ee2e0445dc1cd1f9908be1c283210dee080c3ac83411f4e033c0ab88bb10a2242c48f86e90dc608ba7eac31509153f4e2e386209fa329845438a3311563e727e7c31510893f3624588350dc13e8e3428fa2845f08bc7e5c30304b93f2647488f901de06f40864fc79c9e29227e2c3a91f87077415482889f83180c67f4fbf83c2081a7dec0d5021d3eee06788bc9f6f12241738e9d85860c6a727ce9d1c9e0f4c19089d914220e147518e8f185e217403c856511b225b43da8fb71f730ea43bf887e9f6f30bc1e9885d0aca0e1403c841b0832394433e8f0a9c9f3e247278e9c9d07073c7414e4f910228444ec8401082e297c72786031cca28c2727c41908363a3c79f8f0b0c86393a741c3931d053ed631d8c2e9f670dfc6004fb18b22170a7d7c50b094213227d6c0d51d813eae36d86e10b2a170a7c5c8f903793a7674e8a489f07033c2eb4f798d221a347574e9d9f163e0c7bc8e9d1da53ea63d28ea09f4f00b401889cd0406097a7c3c03f1f0d3e9605280a90e6a1b727cfcee3040628127cec1cf0726)))) (q (q (ReplayFast.packedGroup 6 0x30144d546838b2e025a129c0130022003c4c682e3020a0e6c18f899106da008c0138609036e1a0c1a7846104320bec13a896504a6257606a81128d070b8c4c8898d081226144c0840b2102324c30481b70d76160c46b895d081a30342e38682a103003c0088013131a0b8c4c8840312c210344d1840b0812100418f836d130a2604033863b180218f4324864d078a0f644af8b0b0d320eec5728631112e15f4668504787ba300278ece1f012e39b617883c29bf704340d586da93b7180468549299dee2b9227fc99900260044007899d0f4e37ea171cf1d131a019401480130022003c01382e312ca13fc4cc89291356276c3a4875d0ea61c7c4cf897d13361e943dd86a90ff61fe415080970852363442e49db931a276c4d18f1d0026004400782e312ca13fc4cc892913560dcc18f8985130200a40139037208e1c7c840897504460d4c1a78c73083a25fc6b887db0fce1e74572899f05021dac4c985ff1cda1bbc37688b9019e2c541a086530caa07fc5854e6d930221447368ef6a103009c4c689db13463c740098011001e0b8c4b284ff133200a449489ab208e1c7c3af8020a08f0c7c1b99037130a26040098011001e1e9442d885d0c76194c321865507c630f44af899f0f7626748238da9209b1f8c46e5047930a2604009806710fe21f420e867111ba18c42be854e9253004c008800f12ca40cc27fc3a109fe24a449282030eb20dcc18f845106820cf40b283e705620ae41318ea109722c2646480d5008524a6101875906e60c7c4c08341067a24a4584902692530594228898513020ae41f3892911b2158c3838b098dd21b9c58444ff84060dcc18f834101aa13fa81bc41f06a2064444050138f623a847a0c56110b513fe101875909fe3d027a3c0af02693d061b9831f10b6267c1a08f41132e17ec0ab86f89e8326240e788ab02ae3d1c37c44ff86e6080c18f8759067a216481b42e39e8213fc809898d13b6268c7a084ff1e3a413482383730c76093418f89850026004400786530c8619544af860f12f6415c60080d50d0a0f141f18859068218c43198c3d11aa14b40a58905040e076c0f081dd069e21443c7840105c625fc1dd857d2101411e1b985f7208e264c18f8fef0caa423c846c60f13114136823899306e60c7c0098011001e41344bd860b1b46267c18b908d13323fbc847c9851302194c06a8341097230f40fe8e890bc142361b9831f00ca008c00880270eda40bc3dd82790f4a086442e834f078a100483fc3bb05da0a8282bc41f01ce0d42823c0130022003c8238020a09b0e5c7f250478ee2404c821c029004616fc306852a89ff3d0478e83a113b6268c4c680290046004c008800f004e41bc18b9043132e22ac27f897d0ee216fc13c8d5d0a4a0bd439d824aa08741bc0098011001e410c302860912fa26243b8907ea08741bc1b9831f130a260442f885b1b5a369c76483e30f4a40bc4cc87b1209913fe27f8999181240ba27fc24d06e60c7c4c280130022003c3ab885f10b63fbc1f287a50f621e9c61e88d5161625fc4669047108a21042d3876712ea1b8c4289043068207f4380905709f613fc3058040a0af26144c084d509a62c1c05c83511e5e415a821c6e311c60c7c4c080b306761c1c2568b07044e07ac1a782d9051540be01480270eda1c7a7a0c24d131a0dcc18f8f1d0742276c4d184510026004400789ab07da3d044bd899f114e180c06a9043205e18ec32d89971802177c2f183411b4e3b2415a82e3124a25441f3805702c21aec844c11309ee16b2817c0d50c0626144c0887710a61e943de8999133a1b94428902f184240043828c63067e07f477b8e891196422461e502f8052008c0098011001e1d243ab874b205e25f2821c0130022003c4af85c710a6266484588770f7a410a845c0d50c06018c03390670cd1188633a88810c42100409683bc85c726144c08e8911ba076c0ee841d1b2236a41715089808a0584089508781aa180c4c28ca30bc205a42b0908587ce2314493507d8b8e40ea819c85313313d060098011001e0e5c0108f1d07da008c0088027062e407c5e582750ece109c1254bcb914e2f2a78ec98d13b6263c78e8f409e8f00a401280230026004400785f70bfe40cc0914f419e8e26244d183731e8241f44cb503392fa16fc8198522a0ff0e5c80f507d839e0dcc20b8327004a008c1a880e1202b183c0914f41882e26144c08da510fe2ddc7a04f478026004400789ab1346214c4cc80d506f6105c193898513020d0466d887f16ee0d441a781db032236a40728ae50bae3d1a78ec98f131a276c4d1837307a6105c1938985130230bc43f8cdb16ee3c7403c8b749fcb00940118fe493b741f480a89daa0e70f4c63649dba0fe41f4839889111461a644ed5083892a14ca4edc997001e004400989ab00c6387c4ed90831e12263a841cc330779420614d8096a0ff41cc83e9017913a405a83ed0730022003c0098897111e10ac451889d131e265c78489aaa0f3052c83c8638a0f7052c31950798f320f0a83bc3c510ed41ce83986a3086a004c008800f20eb224c4508020a0e741cc3ff906ea0e7025c3fe906ea0e30fb41dd506f802600440078020a0db10ac449506b80260044007863b0c62276a75cc4051d71369620d8da4a0d30e1c600506780260044007863b0cb631f44af506588c2) (q (ReplayFast.packedGroup 6 0x190c4cb895f218625ec06a8f511e320d14427909709561782861c0fb0c1e2e0a860c43b112d42fe00780110026214c4d587a515e542de0098011001e42da85ec0130022003c42989ab0052009c3af871f0f4a42f45798990a17b0044007801310a626ac01380290ebe1c7c3d2810b217a10944f1898ea17b0044007801310a626ac01380290ebe1c7c3dd87a500ca42fc3fd90bca17f003c008801310a626ac01380290e3e1e9408580650e7e090c85ec2a110ba003c008801310a626ac1e283d30776258285dc2f3048d42e617a8246a16f17fc2fd897d132e1dac82150b5864a2142859c24706d142c61b08369215f03ec1cf50ab914242aa856c10b07221db480f50ab88622242168c2dd05a2116a854c32b214f172c42850a58b0216ba851c1b719261aec2c185ac96a712e45a98c20a11f192c42f50058966177272fc62f0f3d2636321885e92572e0c4af49038b8e190c2ef468387b2397a27ec43d07750b8e1ec833d055f0abc22d40bd819e02f2129c3db036a1172085c2e313222634085898f08060f1c60781ab1205042e4c680130022003c1298989200a17dc17189910d06265c495861113260244032806309fa067c0d081950296257c31e85c70bba12e44cc810b081a268c4498897211e21a41ff508f80ca00441dd82a110a6334e3f888b28217094c4c4900505c61a0c49580f90bee26344c8836d132e2c54012802302420e64126831f1d6618444c9818106a2042c1a744fd92564014847843f19a6268a085c10b07b213f2847c92b05c626444c6806500c60ef41e283ff211e10344d186a32146224a847c2e304a61a0c4958991131a0db418f8997067e033c19e8181130a423c1a8845b035603ac157810b1d2223a2851c0130022003c851500585c6094c4c48683125603e4031802500464012847c2e3132226341b680130022003c22e8c0f078a423a840c6751769401609190050bdd334e1718991131a1034341899704a60db46d3887f16ee334c840509f8ece1cfa669c2e3132226341b6831f1b521034341899704a626144c08e3d15ca033c74883d9067d24ae1718991131a24ac4d1840d0d06265c129831f06da26144c08cd32102369c440887f16ee1ab46d4845d15ca0f647484cd385c626444c6892b13461034341806303aa094c6698988a1030c7c4c289810bee2c546d3887f203b2ddc71e492b85c626443418997001e004c008892b0d32257c31e899f203a420284ac31f06da3192849c29b0785407617189910d0624ac350809700c6075444c901d1a7222444c78401078e240a495d09f05c61a0c03181d5214a0f1484982e313220f6c1ec825313121a0c4cb898d063e0db44c28025004617ec4958351069e038484a8123024218441cc8993049a17d42688853133212e427d85010b563d84020492b8d06265c1298989131a0c7c171899106da261401280230bf60d441a7846101c206bc09181210c220e644c9824d09fa001c2e580cf162a17841a0864909722354467c905040d13f64c2898101d623a44768e911616233c49585ab1d0e12d42578041117213f4113858b09b1429684f82e30d06018c0ea80130022003c48184011126428e44c80209e03162c39549038d06265c129898d063e0b8c4c8836d130a0d4419e833f08ba116c08582af015a06bc74888e901d5042e341899705c626444c6836d08ba06bc22d825313120c7c4c08025004603840858123024218441cc8993049a2c5407588e9067a0d3c48182af03b63c04103509f85c61a0c4cb89910026004400789ab20b3192c6024cd3863e0db4012802319a6048a341c06500c60b8c34183ff213e268c34782531312428c8499058a0ab202c82a509385c626444c68065002600440078401080625841dd9093112d428e30780250046071407c8122a0b3263418f82e313220db4007801100261a0c4d582531312334c1ee860f004a008c82c509f85c62644007801100261a0c4d583dd04a62624307898d063e0db40128023081a0d440709059a042048a341c6831346427c3389058a13f0b8c4c8898d0d06268c206831f06da334c84f50a185da1e7284fc25313123c7630785ee930f0bdc226468384a62624307868f1136223c4498f1d05ee427c4c3811701f21a0c36f49878c1e261c0128023024617cc0e28b2ca13f263412989890c1e0c7c171899106da00940118cd3024d3c761718991131a018c0098011001e100420188931122258434986950d123c7284ec29b087a0f0a84dc643180942661ee845aa12f26144c08f1b83fe3c6a759c3db1d65425617d82190046009c3a4825504f2262a607c36d0806303a849c2f1012e201c150508f877a2582805c6e71179094e4c6831f05c626441b680130022003c12990471355094e1718991131a094c4cb900b080210344d19033913636ca805c8531332263418f80d505c626441b680130022003c129899720660d04101898b03fa180c84783db07b204141cd89851302008c0138351069e0384072821904f609d43a482fb08c20424849895f0b8e190480585e0a1271a145c185f50c1a13447818992a12322045bb8258a11f0c7c600503380260044007903320ba257a819c253132e003c008801305c626444c6836d063e411c4d5865b01aa041434286331fb240cc4be860d170540ce4ed9032a0b326341719058a103) (ReplayFast.packedGroup 6 0x25842128361043237ec8744fe5838e12326fdd02f13321d644c2820320263fbc6d6825d11b2248c18182d505a621fa4cec065205e266482989ce80cb117c829902f1332004c008800f135601944ce897b1bf6263c1908fc91f0225927e4c0130022003c80f4dfb80260044007845f1f92268c4ce810b084a2e744dd83ed033a37ec6b48489114e0082032c45f1f92268c008800f002613fc829810b133a3f9480c8065084a263c7698cbb8ee20082032c06303a63f24009800f002225ec085836100ca32ec4c7406580ca0fb41dd8489090a0bb44538269063532ee1908ed3180209a465d501988be042c217900782020d8a7e4c10b086233647e481a506c53f9622f88a920a6267481789990022003c009810b1bf610bc0e38361091212341e283ed04d2263c75189649bf713fc306845f1152004c007801112f613fc829810b1fca401c1b180e101aa419c6fd50079152042c21680970b661b5c32d908a9fcb19c45b7810b0052008c1b183610bd21a3429180970d8e0b9c246499d89fe117c08590071f923f944ce4fc9821610c466c889d06c2224417a90d0933b117c085899d1cc5264e0a7863292570a7c3ce44ff932641bc3a480130022003c22f8451021613fc790897b2142268c80c8997205e266425c80130022003c06a8fc90bc203842e3892aa03340bc4cc84b9130a260406a8b530bc617842b2864d1096406459c50a18026003c008897b0216018c218836306c20404850899703a643c44d5889d112212341349054a1e340bc4cc864b21df03544ed50a1821610c47ee44ff932641bc3a480130022003c22f810b09fe0d8c07080fb12f6185435390a11fba268a850c45f08a23f22846c2f521413f2681789990972414c0858347130a03545a985e30bc204342b2884b0b9642dc0b18b391f92081458544ffa05e26644c984b900260044007845f0216018c2008425085a10bc218814f012e268c440867109fe26ac846895f0c66196c4ce8614a11b171c33a85e1132e035484644ffa05e004c008800f09fe2d9c4af85c70c861772873c489090a20e445650cf840633ec4268b38a0df117c0098011001e41bc4c5901fa03e0082837c99320de414c81789990eae12e481789990406004c008800f1d421c1c79887a50dca266c4bf87ef0afe1cfc268821909f609742d382fb1085410e25686e70e0d3b964c083251a070c8c583445f8026004400780211a06263c4c88011001e004c1e38321205e2664829810b08be25f48218ee506c60d84360833f1316035411b90e713113b964c78991078e3b94817899920a6008c01384011f3a262c13f82fb08b5410e7728029004643ba681cee50052008c0098011001e117c4be9043132e340c86790ef8b6a13842924d039322414c0858d0306c5433e0858439086e025a22fcee500260044007899120a640bc4cc810b0046009c3ab84b91f2e262c13d823b04fe25d417d86e318422ce40fe820521c6035419d898908be433a876c6850c6143ae2db883e9a07042c0098011001e038407d8d0312f543a68218996a1cf03dc04b4ee5a0a6004c008800f0e9240bc4cc89911302267c772898b0ee21d9c4c9897509721b8c3818b39056e07f487180cf01aa035c873855f0aca12bc2828b0711920102873c98513022c2c61e88cb21cb2c1c02084d30a01438e4c289810bc2178c4278e890aca3acc61e4ee58e9240bc4cc89851302004c008800f04063e5c4be876512ea22dc79884bb096643841928323160e22f4584834507b20f6c46a4b09a05e266425984bb040626144c080d516123b941598262a1c340bc4cc8203130a26041a0868301aa3b927cbd02f1332080c4c2898109722ce476f8ea11096213437486e70aca178475986831f2d437e4018de2a1bb192c82390db909e303286cc43b1121435e208891aa1ab0f746f650d39132224a85cc38713123c84085499d821610944c78997133a3b4a82ac01120aa42e2868c5a3012d43363f9879aa0a743348298997070e26241b583851316433c4cec10b200e018c0098011001e10042188425085a268c0a78097110221fc33a895f01f62d9c1b2899d04761f744ba50cf9cc6042a811c0fb0c1e17c222fc10b004a008c200835f2046117a829d053219b0e044c85053802600440079053070e25ea829d05302153f963098fe4a19718c4864c5a30f35431e403869d112d42f61a28323049a081a85bc185030e2202856c35f0be940be0098011001e40bc0105097912e208c449502fa05e004c008800f07020e144d990ad131540be85b80130022003c42989ab0216008c81789b3212e265c7c290bd12f6257c06a8902a12f004c008800f205e26cc8568965216e214c4d5810b0052009c7848dad0c96258442d8b150f4a1c7c3b58993212e2624862c393217f03ec5ce5097801e004400988531356192c06a8c0d0bc6213c2e484b5212e0d0285ec0130022003c81789b3215a259485b88531356042c014802300ce009c4558f850d0a25ec06a90bd0e3e410c3d287bb1326216c5f0863b035618c436e85b70a9d42f6008800f0026008c0858f8512f6035445590ad12ca42dc85e870d0ed6264c01f810f01c217d427785a1012a16dc123884506d211b41b2502fa16e004c007801110a626ac0858029004e0f7485f871f205e1dac4b2899315e630142b286550c96))) (q (q (ReplayFast.packedGroup 6 0x3ffe43f8b77216e0b545724d3d950e29d469e8a6096a717fc5a94ff18b7e22ac3704fc9a1520ca445e4f978ac63de602d896f0f693d0e37d8ff69e43279c00b8019002a25ea785c31f06da0d3a77cc1b50c9a1ad264acc951425003e0078ff09dcb003c7bc4edb801e3c2a76cc00f1ffd3b560078ed89d5f003c7574e5f801e3b6a711c00f1c450236007808c9c23003c708408b801e022a01bc00f006d023e007808e8073003c01c4dfd801e37f201dc00f0075274e00789d29753003c5d44d4b801e352a6adc00f1ab536ee0078dba97df003c5f74b81801e2e025abc00f16ad2c4e0078b1280df003c0374b0f801e2c3a57dc00f15f52c460078b109c3f03540db80270bce044c77c88cb008937ee0be8171077d35e62b4854c997705bc0a74b098fb61d1a57fc2bd053d268e2fd85de933f05cc245499b82ee074a4ccc3731969265e1d881e3045926461ee8862931f12ec2598afe93131fbc3a0410b8dc62624085898b131d042e59b89b70215263e7358ae504ba0acc585498b84423b7439649898402042e0fd8b0080cf03541c3834503ea35e2032c391084a3562014c00f007200dc18f8321135e33244b0402783fa0c8c1a040258862008e1c8836680270c84724401181aa025a007c027001e0dac2fb90b8801f009c2fb810b0052009401180130022003c2ff86030bf625f44c4899701f6048c032899b09ca17cc363852280cb40bc4cc80130022003c01386031312042c2fb8f21072a259410180230bf6265c7c2899100ce17647984063900a4112013c0631336042c01389890026003c008905300ca0e4c4c8902f13320e544b287591f2e3bb44be4985900222424c0c8991121255e32586ba8eb71ecc1ef885c8a4f207c36e41b18ece2e6a013d02f13320194829810b0026004400780d5004e26cc1c889650eb2080c1a08345109a213c19087050bbe0ae442c9086804f0354817899920a6179c228810500ca009c126839e812f1d6c867402780c6266c829898b01aa40bc4cc89850052008c0098011001e06c41a08eb303fa009c25d84b9161625f44658769008a13940898527036e18344cb4027821608ec81789990052008c0098011001e009c2f090e310961c0c610874912fa139413c8525133e20ac3a2406380ca414c81789990216004c008800f00c6264404b824d072a25ec06a85e703620d0400780130022042c032809700c626441ca897b205e2664829824d01aa179c0d88eb3208e1d2c3718985130207f476a895721c61c0a4abd02f1332261425d84b9161623144658957008a044c0db907d0cad06c606a902f1332261442785e1097612e42598ee5119230f402281b10225179e1ec8205068913fe27785f481a30bfc100825c812f40bc4cc80130022003c4b282030e9e018c4c886e320a6409c7988f9700ce158c2598b091dca4382033d02f1332080c45b8f31068a0d0415c83db205e26644c2856309663b9461e4063a05e2664371872100ca414c0858063002600440078393072225ec4b2874b204e179c04b895f00ce258421280d102a226ec1de89ab078a2632068c10b0022024408090b280cf268c4d080130022003c4b2804d00ce19fc440409788a2004c008800f00ca042c1c9897b205e26641c8896504061b8c829902709fe025c06a8341068a213c1909086812f003c009801120a60194085839112ca40bc4cc86e3204e1e9439089cf0f4e267c4b0897f084a034404b829b0fea263c72f83c2812f042c0078013002201941c88965205e266482989cf12c210943908247012e26760808368931f042c2128391205e0a6c3fa830f05f22104422835d17ba1dda04bc10b001e004c00880650722259481789990dc6409c3d3897f133e1e9404b87378a924332068c10b001e004c008806507222594817899920a6273c4b084250dc6409c3d3897f0e96179c4d1899f072625ec101845109fe3cc42b188ab08f2265c1dd83bd0536052c04b857d0d2e1524068906b0cf640aa2f3c10b0026004400784310bce1a6483a45e7821610c4817899904063cc42b180130022003c2f389ab0f4e267c4bf88a10fe222422f3d02f1332080c79886e3021626144c08063001e336480b8e1f0fb626ec3958f65131e124c7cc40d1a05e26640098011001e1b8c4b2902704061d2c0858347130a260403384ff01a21cb443f8221126113fe15c845f81aa0d12068c98513021fa457289130fba40bc4cc82031e62158c73f87b707ca03441a2406790f2004c008800f205e26643a58965130a26040268c2d1d1e39fc43f406588be042c27f8065134610c41b18361133a1cdc03388911126069482a40678432042c218902f133200a401180130022019c00788a11146179c4ba82471a8e02542688cba8bcf3d0c014802300ce179c44b873b101632ee2e285248e6f117c0858065134610c44ce836306c240bc65d88a10eea090c39b8897034a3f8404b4cbb88be042c03289a30862004427f899d06c2267c3b2824705ea22424cec013001e004422f899d09fd019627f845f002600440078065133b32ec7e4406580260044007802100260044007896500ca13fc22f845120a640bc4cc810b133a1d944ba86e3139e409c4b087a5084a0d8410c82471bf60bd41738997115616fc4225019a11a091a4cec06509fe117c22890530216004c008800f133a) (ReplayFast.packedGroup 6 0x2644a6888116ee19c433d8083124639d42f785eb13ce038427281b7022227ec230845d007e367e1588300929b101c4f9841115b221ec0608a0318761f6c68d8721134e026477c894d226a27ec25c8e871b3e239c46e8979187a0adc6d88c209b3f16a46cf494d929a2ee689989fa929b03045018087010a022425c8b391d7e212c42686e50f4a1be42f08a0f0c7a031c4ff879d0f360a742a5894d225203fc06244578182280c61d8ad90fb6346c4d380990bee44d44fd8bb913ce03ec86e913d080221ec2088ef906c60da41b58395043227ac06882031c5e115c12e513d8972030450189a7013244f45a985e30bc21934425888116ee2ce433d82b71dad44f625c80c1140630ec4d380a5014602640638121072a27ac10180cf0e0e410c374888116ee22f433d88e0a1bb30ec56c87db1a36114443c8a1321ba1d9c4f5838b1cfb080c76e4bb9a26a27ec2fb80c1140630ec56c87db068e114443c81b7071a284c86e876713d600fc0898111015a44ec7928e7d081e2ee2792c6791e4944ee0608a03227319ec89bc411110139f64d380991cf944d656c87db22673bec50950dda24a0d6a68dc7490eb2346a56ccc3b21ba1d243ac874b0eae27ac5058ad913f5437643e80c1140630ec43f840713e6100439a8087010a0224338867513fe18cc318814d21ba038407d89e7225718246804d238a9613ac69150ff8dc61cb286ec5f506d2134425282190e6225342248a0aa02f0dfc86e4e5b8c7a1ad261dcc3b21fd3146371874f10e930ee3ed8e5b0e6a405c4f7808710f20214228844d0182280c044908113fe30ec3728bb5141e19c431886330a9644ac3ce88711da6314261dd13314161f6c509901713d602a405390270f4a30ec421513393de405c4f59131881a44be1118f0a9cb7284c06089ef1cb6103422888790152029c5e2912d915e211272dca1713de405c4f58375081a030450189a701321e9442d885d1b4e2ed45bb81690c9e1ab41ef8e5b08c1448e13f827d03da085280bc0c1140627bc50990ff0fb60ddc206845110f2269c04c87352246282c371874b0fce1fa43ee8a0f224a1dc44fd912d142e12dc6d38bb511ba405c1ef83e1187944b604280870112030450189ef210227fc3de879b0f3a152c8958bcd0c6544ae042805d2252006c14e814ea253021c02f894d029a0a7a893c4a509dd449606080a9014e211c42187bd115d448e2288879018202a40538767108e210c43288aea243076c382511f82c6117260dc3dd063e0cfa5f2c01b029d1af605480a717c9030606089f71836284c455860f0d79030660d860f018144661f08cdf8caa217a468c653096a1772060d1191436337c2288c1b01520294051805f00ba1cd436c8671176a22044f780fb02460ffc06088d0a23b0294051805d025604a405f80dca233446460d511b86ee0d5288cc60f0152029439a868f0db1445e3a8872aa22b40fc25e511383e20f0a888c40b08b9443e7ff845ca10f0e446ac500f934e0264207841115c93e962078b9098bf212c37386e918be178267ec4b90eae30845a9885d10b61c2c37386e90ca60ad462f4c1b93ce180c39a8cdf142e269c05480a50132021c04280891836183436c86710d1e1a1450d89ff0c86171c2ef80d30bba263442d8fd30c3e21f44408557201d306e4f38fa513f6306c4f38cfd19be285c4fb8603134e02641ee90fd180a2bcc25a8655210d44362e386431945442e0f288509f4b180c39a8cdf142e269c05480a50132021c04280890d7a1b747d2860d0ce21a1450d89fb13fe190c2e385df01a617744c6885b1fa6187c43e8881096a403e15c818b0b12403a033c3dd00cd44261e6885c99fb0e1c4f34cdf99fa337a752c54b0c61337e66f87a50d7a3a94503860f0c1a279c4fd910781aa2d4a752cea519bd4416022811295af1d8c56b4cdf90a6337c50351038e8e1cf4135877a99bf1af42fb8cdf10ee0f14307860d13ce27ec25c90fca203171c7d650ff976e27ba66fc65b19bd346e5cd89ea992f0ddc64b838d1a3543f61c390fb980203545a350f98566116a87bc169067d43d61b4826b06c543ce07f8368a1e305341e050e98f62216a871c7a70e094386321885aa1a3053431b4cc58152029c3d287a7198930ae05380a518553e963478fa499730c7c1908cb913dd3d2e1918f4aa19f0e3c01f810e99f70e1467d47c58f8a130c866c79b0b42129a85dc317108142e62ff8c8ca167293c53b8cab14e142861b290bb06c5423614e87a0a11710f44048896a10f12ac2ed8345067e0adc0ef832516013a0634d81490c65373e2bc817d00dd17362e68e808e8b05ac0a845778b7e1d944f784e50c1a373c845908d210e13341fd85770e8a428481586910db2065c2f950a18ff21a342d247458ff61d141738842a11b422c4f7876509ca18342df8dcf210e2fa2845c9ef0eca139430685bf210e14a43548bc10e861fec81586910be603e407e8049046a00d2843c01f0e7a17ac3a187fb1dc90cb619688509c6319d42fd8cef0bba12ec25c8fd311023b24358818b05c235ca313c6270c3e062c0ae8e30a0fb1d9c83ac2390e7d12de3d884b6a0df0f4c1f1842111ca30f2835ce670d621ad42d481611235419e21a8892a0ab2274829c80d205f10cc448502b93de005c00a8019135d407e45383171091405e42f86ad08b9)) (q (ReplayFast.packedGroup 6 0x2a4053870514261e943fb876510850176509805f1436042444c8a1700ba27ac3b38cf519f901763ab810900be286c45089f7071a030450181b71132285c303805d007e034408980c11406181c4d3809901a6192c70d885a8213017c50d87f70eae0304501860700ba02a40538847108a1d9c3d289eb071e00fc12f8201184212e47548c5e80bb017c50d821900ba1d24623873e80bb01744f7837b0182280c08489fb0c0e08640ab87470e7e1344509876713d6086c10f803f0a0614042d485ab095a22fc27b8110917f269c04c80e701ca2b9a27bc0c11406181c01f805f134e02640db81ad03662b940418b0b117224cc10080e506563874087835105620a9c05783af0845115e374912082af017c6238a1a80bb13dc22b89f70432017c50d843106c209340ab81091f2a27cc02e84791891017602f8a1b08620da437b8735010a0174044806118563fd41de8d05114205443bd86990c621cfc6918cd089ef27ac10c805f1436115c4fb84f588622fca22bc05f1436055c08489fb0182280c3038219036e115c1b480e119fd115e0608a03080210ec77589f282af0dac1c7838d13d627dc2188d588213017c50d8219142601fe3fb8bd080bf017c509875713f61d2c50587490152028c5c984e50fde0d6c294405f82ae279c1c3805f13d6080c03f81091416017c4f582030182280c4d3809908ae285c6d68fef20263fac46a84f5109a0c9481388bd2086284c69289fa89eb02640608a0302ae279c1c38457142e3fbc6d6805f13d6404c46a8feb0406269c1a088510192402a22bc05f13d6080c0ab89e7070e311422b89f7018221e402f8ed313e60fb405380a5197230a2084c0c110f2017c76989f313d6115c4fb88b70f4a042450b873507da309c43b41098212017c4f588b704063cc42b186e302ae279c0608a030c12269c04c8dad1fde3fac4288c3d00b60c9458389550926410c39587e71cfe16b40d6867b0d71042602f89eb0406055c4f3838700ff213c622405f8182280c22b89f70dee269c04c807f0742369427a810909ee27bc02f8a171e9e31d446e405f87221c8405380a500be22042008c270919017e39a80c11406029c0518087010a017c02e80890ce219d44ff86330c62053c00d80ff042a17bc2fa827f0a2a449a27bc07f06420424371885108ae27dc0608a0309ea055c4f38387185a36944d38099082e336c57a835116fa19d46d487dd117e2b9424b88f112121c1c0c48fc30761042622b89f70182280c03f84f502ae279c1c38c2d1b4a0c8412689a70132282c08489ef082e336c57a835116fa19d46d48ae511c223c45a48189132d042622b89f7014e028c08444f58182280c05380a30cf22e9c66d8a0b13de042662a8bfa80ff055c4f380c11406182422b89f7014e029404c89f315fa285c6d68fef09ea01fc040867916ee2e247648ba710fa10043278a0b0fb6236450989330ece108467a885d078a2e4c242873f13f6086479c810918b913d60608a0302ae279c304838715fa285c7f78dad049a115c4fb89a7013231843d8805b11b22c2c4aa890f18ae27bc1c88425129a35641e28a0b1e8631d457281ad0cf61ae444085ad1e6613dc27a87070e5e07f41154c758fd221fc16e90fe98af0e1c4d3809918ad31860608a031b5a0e1c4d3809910ba216c1e2864f129a2c2c4f78c57863e415c8254afd82ae279c1c3845713ee029c05283ed129a27bc57e8c29063e0e1c39a845713ee029c051840108de0d3c43b82190f4a311406a81f516a6315c13c4afd87da25344f7831f014e0294051848508020d3c10c827515b307d4622494d814e02941c884250909055e22b89f71b622b6408280c11406269c04c8afd13de0dcc6d3894d072e27ac101834101ae033c0ab88510bae23a447c80eb03723cbc5c48ae4929b0dcc22b89f715b2029c05280a3129a07d410189eb04ea08641a78353080203842428d8b02412bf60608a0308ae27dc43c86f7014e0294051805f00ba0e4c65380fb024218445ce80c701ba27ec4f9801b09723b4c10a83630bc631d413f84010c96282c3b9887f142e229c67b4ad999720c7c73289ee929b0c7c05380a5014626641a083c5018e1214656812092830f547f644578182280c2fd80c11406115c505874b0dc625344f381b71c5e1c0c56c856112812b660608a0308ae282c3a5894d13ce0e340db8e2f166e316456c87e90fce269c04c8afd0cf621ec04188dd08c211744918c3d060205946304afd8182280c22b8a0b0e9625344f3838d036e38bc59b8c5915b21fa43f389a701322bf468d8c3c95fb115c50586e30182280c3a58e2f0e0625344f3838d15b21fa43f389a7013244ec57e81b70d723d5c8444e2f8182280c22b8a0b129a279c0db838d15b2284c3f487e70fba1f6c2288879134e02a405380990f4a30ec42288af10ae325c3db89671a3744ec46e4c9785660ae42314c3b8aca157c35d494d95b2115c50587dd187603ec68d8c971299346e61d80fb0182280c22b8a0b0e962b643f487e70dc6026430889fb190e308489e82b710f6403c77c8e871615253637180a5014602640918129018e0e542f389eb0406409c79883450ac60f6c1ee8e7a88af2b643ed8c3b08a221e468d8457192e36c44a687e51426283c89287671cfa27aa6d8c0c10bf6280a4a6c457192e03045018c3b134e) (ReplayFast.packedGroup 6 0x53a67bc05d1126315c4474cf5980a2a12676c05d002a3b6a671caab1502405c5164cd18c96190c54d4cc781ea03740954b038b9207f45814cc58b22159c2e24cc387f618e431881710aea19ba660c0f90bdd32e611b8360996b07540eb8173008e049a657c05d0536356a656c44118ed329e21a843f150e0f1c53a4c958d42323e403888e98ef20244484c6185ee204a62fc4e10bd5317602e8017003200544d54c5783462cb262ac04704fd3126023827c988f0bd40304c2b820217ba030c05d00c1309602e86a31c52005c00a902b007200dc1b44be387ba2f8a5c7c24d171d30561c18f80980f21e47e348118efa3802407c7ab200119ae40780951021199e333806b0cd508be43c822e97fb21347e44be387ca41ba026c24d00992f4e30190fc971f21e47274aff8ea621d2002c87900091f160188e6a8a7314e43e24a1b813a3b3a50bc37f208d1a0e1be8682942717e474349b78e9e26da507c75d1c39281e3a78f3694071fec83e49fb80663cfa4fbc8010e8d27be1c8905083d30ab40f449eb85da3bca4f3c599224d274e0f78afe929b030c7ec415780ba005c00a801912e9030602e8017002a00644d940a997a6029e02e80150032005c4e940a580ba2e3a030c0171d5d01760608a0300ba281c6158060814719342ef409987ba0dfc22f406193ee0174503809913d62ff40608a030bf60174503806113f61dbc05380a50146055c32587a5015225344f7831f141e279c1cb827f04fa07d410c8341018e36546c34a0f80ba281c06a8c450bc627ce0fa89a789521c7a4a6cc2f13e630cc4a640a98182280c3258c2f13e630cc60a409993ee03045018385134e309450b85fb0182280c0ab87a50c9601844fd805d140e02a405280a3141e1c7c25480990bba031c06a884f13ce18442948ca5024613944f780e1198d283e0608a030c9601844fd805d140e07d438e8a0f17c6279a507c0c11406436c62249a780c227ec02e8a070ed6284a04cc0c11406269c04c85e10bc6213c324864d1d1a0d02505cd0906c11f5e1938b408e6b105c5be46bd84322df22d4c36d196903261e2899880c30304501806113ee01746158a068113217c35a82b9216e41aa043c6750c7e1ac2030c061184a285a030c0c11406017450389a70152029c052809902ae1e940308a1311421af46038845109233043ed8cc30fe21db45058a0f13d61ebc3d68f650e56311c6d684d3044630f458389ef0862399424587d713cd0216064834080c3284c50d806102ae1e942d4805d140e02a40538711108501860608a030b5213c40438085011201843ed887d19de1cd433889ff0c62309e25184c68b5316a402e8a0710a6285c0ab87a50e3e0304501864b09e202a40538c2f13e630144fb8a131092210c45087db143621fc200885f10fa0f1433883bb184e271a614c43b06c116a602e8a0714261db44f5838514260174503875f1416030450186050eda27ac3a489a7013230a44f78853142e192c7848c05162a27cc4fb84251cca279c62480d5007e30342688113109617243978503035a16a47354c498182280c30284f113ce185406a803f195d30a602e8a0714261d7c50587490eda27ac111831f06a60d3c0c784010182280c61489f7184a285c3258c491142311c4484c498182280c50b815713ee10041a389a7014a026450d841d1b5a217c1e282b921ce39bc082839c985301745038a130e921d7c505876d13d6088c18f834f0802410450d8c47112220b46144c478fb6330c3964c298182280c50980a9014e211444c8c289857214c614d059142d309e06080a7014a253424283971a0e3662612c05d19d9302e00e814e97fb214c50b4be38152028c308852a97a30c845a04bb98cf22e9a5c6c40d1e15265e12b8504921b2324021826080bf2e34291405d80ba017c50d890d142e284c02f8a1b00ba22844fb83dd0182423c50144f7853a1e7202ec05f143601743a48c9509ed017602e8a17132e055a02ec05d14252cf6119836095fb006c06e435b880631da084ce910bb9017602f8a1b0152029c6478a0f00ba282c59e87f70ece21144f587a519c5017602e89fb00be286c6478a0f0dca1bdc05480a7014601841ad8afd09a2137439584cd0fb614ac42287710f4a042257ec0a9014614a42918771095232cc4f5405d80be286c6478a0f0dca1cd402e89e70182280c4d380a9014e02641ad911d18422ce41018c07040a07f43d289eb10ee21141cb8395078a1f6c5fe89f713de1cb426a82d11e0e06bc88844f789ee284a4cbc05f1436331450948bf8c5e0ef23ebc3c51e31181e22e846305a60c02256c42b1121017639a8a1300be286c256805d14161b8c1c3874b191e02a4051860713f61f5c381835b095214ac3b881088faf017c50d88990f4a302c43b8771078a27ac101845e8c0f030450185fd1426017c50d84ad1132017450586e3070e308425c87a510ee0f1487d44ad895a285a27bc05f14361bdc05480a7108e1fc45f144ad8182280c32585fd14260174082805f143602640448c11141e1fc40ab87a50f661ec4662879b114227dc649867122322c2c4a990a309e2449c12fc6150bd5055e0608c24821322dc4f540d19b3a177202ec05f14360344400805d1771034602e89fb00be286c37b8a0f01a227ac3b487d71425034602e89fb0eb2080c372805f1436))))) (q (q (q (ReplayFast.packedGroup 6 0x47fe3258aa8a3fb1b9438351fb863e0d3a8fcc31f163147de57991f590b6192c53e51f38e2213328f8c3f100dd3f8e2b784c69d373f8c428841d1d3547be03791ed8a8638428f5c1a3033a0f0a8f4c06b00da0ff27a7c8ab1e9d479e3a590fe882b17ec3428ab28827104c20a8ae4a3cb064408851e384421f843964fcb843a3f2a8c9c01723253f5e4558fd6a3c30c2c8efc42d0919477618b876704f9476e43b806d1532214c55e8757156617e4152863b13c228642e085970b221e6c56586e523b312e46318b0396722c542f18b030bb9475e58983f30cc2196c4dd84250296121c245839303a547563f987f519d9474e422883f05ca0aec3b6831897ab16fc5ea51d18d421a8c81551a3846a468a8e7c73d0e8e1d8c12251cd8bd617bc27680f919d9391e3b1873e825f04bc723516f89ca45ba8dfc6a30d4201828dbc68f19f146a6079839e9bc7110c34a8896984b06841e18dbf057e0a82443cde30d4246dc4458887184a384e1218369235217a470951b79bc61a8435191b71122110405351b79bc61a84406888d1849378e8db8de3111e1fdc8df51b78036463c8db8441088645fa8dbd18f112e1cec8794de39bc6225c8d68449235e17d26f1c441088622246f1917f014e023c8db91cb86be1d1a8dfcb97112646fc22084431bc6005401051c98296055a8e3c0fb0c1e17cc6d9888f08862cb28e2c0fb23870e4c1b349818ffe26028e0c23706d146fe2208443003146f611b8366a3771a4c83151aba31e1a8c8d551b9846626728dbc01909ce38a28daceeb145946ce11d8b42a36303dc1b3509f8fee427a8d7c4eb007546b6080916aa357463c3508014a35326741b490f322d63a9c01b51a78c0617fc512499d888626728cac4ed1a9e10dc21c80a6a32346448ca51a5988e1d0a8d1c7630e854686080842f06d14636276842f085a46328cfc42507793c467888876a33708ec1c88767233546765ab8876a337315c84351998c7a30328cbc2e9108946560d385a305ee464e00a8019132946462d181a705ee005a8c7c0ff0be9463600b917ea31720144018ceca3131fe43fd8cec858b211c41f82c50631461e48288d4a30b1a8c080873b0be9460e3fb88a1112946062a590dca2ff13ac27680150075378e12080171016378a8bec17503a145ee1218ed50be945e64598892a2ef2da41d591758c763b82852c501214a14128b9c807112d45c6668885e99e30e3c678516f8ed21d028b6c63b16d145ae405880d19d945a6459888ea2cf36240944e299c5217d2640c5fb190141be345906ea2cb1fd41868842a2c70e5c0e78124a2c30b9c18d504d8fca41328afc393173945763b3901ea2b734e444887fd19d942663218624907320e441682cc9de318cc31881450a8601ba0b1c3dd213211745798c0505663ffc0b18ef09b730fbc6dc5159a2b2288c1bb8a1ea2b30e341bd8a5085330a6400b5157880e2d828aac80d112120de41b86daa2a70fac1f4806ea2a30fc41f7806ea1f310941b0497790fe2ddc4bb4375857243e2157c2b5055d086e1ba8329043641028a7c7f30fea00526e7cdcf14861d4c55a4dcf8e961d64522405d80ba373a007c05d001d3b9602e8ee49db7017476d4ed980ba3b6276ac05d1da9397e02e8e5e9c4701747114e1180ba384200bc05d002d005602e80148033017400c4e2980ba38a25d4c05d1751353e02e8d4e9a9701746a54d5b80ba356a6ddc05d1b752fae02e8bea97df01745f74b8180ba2e025abc05d16ad2c4e02e8b1280930174024404b80ba012a596c05d165901be02e806e961f01745874afb80ba2bea588c05d162145362e485cb15d1452e02e83bb077a0a540a2806ea2931d2c1028b3705720cf28a3c05d00c2005400c801700761d028a2c6e30e961c0a64fc395193d438e37290e2a2870b1c10a5141872a398a78cc37f1e311a0e45c8b0b06461a0a89fc891188e0da289ecacf081a2a1289dca5704462aaa89ac6db0dbe15c42e151338c963042894c98d147d449e02e8afb0f3944962f585f50c22040a890c05d00de2c4c29f86308a4f20742934f2b80ba00647954c5780ba0d943a18c570e7d44762ce91118c722d4431890fd82e233f205fc0bf020536fe0d38dbea1f70bd412250dd8f421e6c178829ea1b7017400b801500322582856c2ef053d1d561118754a1471664252854ca1131974319507d803e151c150506f80ba150c037865d20a304fc3194b438ed22d0a825c20b1c29411e40688969c6318f42e38e3099fb067467e4fc9834e3f2280bc75f0e7d344e2ff87571a25404e2008b7aa01f229441f500b828a0f02800c05d10de2c4c7f6c2950f393f663468c5e98931dc46244fc9833e18ca7e3c8ab21753e0685687469e9f073c36f4f478c4a187c0c68f469e7f1ff44474f398ee2212279bc28105993cce18488449de70c542474ecf8dca3082757c05d108220fc18a85bd1a962d5c43b4ea981fa022a743c1a301892c860488069063210a423b8b209cd7164479a4e4f834a069c1b14e2f85760c6270ec05d0d8e07346dd88449c3708dc5f94e01846a09ea6ffc0fd029203126d8c2430e7d36760d3873f0e7a36662cf80a49b2b0b1c1dd4c518fba31426c5c88110fa187c170858912ed34963728dfe9a4715ac2a74d1b94da080c51c4d078c7218c40b8814e99ff01a43374cfd8186) (q (ReplayFast.packedGroup 6 0x128c0ea8715076a2c4c41c8cc3852a1e8241cc3b503aa1c5458983ef0aea133c3b887650a3648dc95184a10946007c254851d1986109c22380190b46084c31c83b91071330e1f792b50e924aac20082ef05d2484c16643b58e2a15d4267876503aa4a8c25184a1246e4ad420084a90e924adc66186390cba052c1dc83b500de2c1441c921383ea484a41cc839059a465c41385a500314ade0ea92a30946128491b92b50952069c915923915be1fcc00c52b5887a10fc00c869d0ffa1692959c76d0ee2132228ec1a70a394abe715927310fe22045bb885b10be0f949588b3f255e19ec55552b1957e291c8fc8a5ca55f2cfc3d687e51cf148f6531831f24794ab64a685f2a557497422681a3034e17ca92ec4390bd61a5c00b925ca5531a649528b2d111d4a9e3f8879ca54b1a642f552a38e2a4a863888be8a53f48e414a879d0f42152440b529d834633b294dc87f14ba1f7452d5299873a123a94bcb1914b94a561bc8b18a50b00742a59284a52729347a88a34a5231974037528f834e1a5c052801905ee1d1a946cc2f14e54a2e1909068a323024c8c841d58e220752944c1f301194a1e2d18018a497068c0cf80c50115223644690d594ea2ac45438eeb146522364468a6b14ca4354510488d87a6223203dca7514c22b0c03d8a4aa40729b45b48a7e83ab075438a85752406069c314869724f6006426652038e2a15d47d79203246715d4267519785ee465a910ced314e229b453a8d1b21c5464604a844e9bdb1d1c696488d90be2ac45438ded14651476049819f1a5618e20eac7150aea12a41fd922f246e2fa4267801d0a3614748c8888d0c721a640d386711626075400c844b0b46492c223c3151bed0756330865b16261d2417b82f305d21d1c91087750ce20bdc179874705d20bbc20081d5088e2d5c91982cc83ab069c200842d03aa327c913522190ce2112446c71517d248dc1fd840109521d244469221250d48ae338840124554a1e38a8be907f60074942d1910c71223600e91910c7618e40d3888b111a1a7400c82e9108a4a0e6f2928190b62b328c8c171033e053a38ac7110e2a10041fd86310f3622345e29190a4f3005493c527f80762d4293ec0370be5339e6738a76a4f70bdc3cd47158e221c5293ccb7b1329498e58e92630c6149de00a859b21a149d659f8a6f06420f4c7dc89e2a4e72b245308ac31956292a859ca6f216628e2613c569184d326e1908c9aa4e33b4c53b526f864249b61e39068a4d72a0c59f8a80a4d329dc5448a3524cf0c8450b5265812a1112931cd2b0946023a930c373067d497e1b98a62a4bb1a5c6fec019002a37f292dcced01fe139c01d525993c629ca91fc7a71f9948c65648c0b8fba2b0a4ebc5190ade170238ac9d707f618c460592310e2a48fc92bc6970031495655e8acb0dca483291fc3fb0996146c31b814d1bf9302e4eb83fb245e1c5420082f705e6109c21e84370c6e18c40a683b50ce202342488c0b10ee1d1c56a923f24a719c491784a90e92229492480e10be217dc28d84cf0aaa49466968f871102493e0178abd15962acc5448707101e3be40fe8c3d1d122c1c05685e0a49322046278a62981712a4338922a93af0fec91892371816493c924844b24a2275c31886710b46492c4538df708ce21da924c3fb24624922927c3fb246210042548749249e4884318525187f618da927c3fb24932bdc31b89d7803200544eb84cc9bef229c4224c0b81220fec31b8df70c62302c920867105d20bdc91b8401095248fc3a488450eca1dc44528d2d1da629b468d870698170244219888b10ee0fdc0b78c0b099937de1fd8631249237dc338924b880248fa6fbc2f305ee1a242548749249634b45668df70e06493660e8aa8a49748bc3a3524985d20bdc91b84a9108a1d24200888b2441491e2ff8a92a483132c267801d13ad48de28c856f099d48ce0fa9241246548be28584a1099537966fb8acc8e2b379400f922f246e1c549219247002e052c0d386351a56150c14e84c70f3a1d843b58816a48f0bcc922c29703e5490e21e843f002d48de9178de5080212a41fd908d0c62069c00b80a5087a48da920cd2d0e0e4844441523f91022b3a91bc2970ce21d240f981f5110248ce55e91fd159548be6f292330a16146c91b8715245e34ac91c8017034e48e400b81a30be548ee8348a20a4730bdc177879ca45f48bc91d81a7247148f65268385149a2b1458c8a62a47718d409f9239802e029417781f2a46f007c26683fb00d648ba909cd2d242548d64558844a4271c1c9098abca467007c263806b0ad248be9179231834e067c31a522f8036053c31b522d9da629d2915c749243d48a61908baea36b2aac53791b51501489e5398a85155e3bac518513ba27629028b4c43122d1489628d850b0bd5488e5688ac918e62b0a910c671243f2204701521d8e0e204490dc203148d48663d39026a42f38b490b8ac9167e2b0a90bc87f2422204450689d502c62a0a701ce0315a14856908887ea42734b443f870724232adc3ee8ab4a40f2b449038ab29bcb1c446f2520ba4162b42907c707157932ce5228cb3156948365268cb3157944b618c912ca417293455e8e09204d48265678ac118e62b1a696cd2d156e1bac55a52078c961772902d08d0cd61692901c51b0bd548065638a491f9a2ae26f2c3fb1bc9) (ReplayFast.packedGroup 6 0x132c97085692591132e1fd81d50a1613248f9922b0996434401044cb83aa142c45f91f287f7075428584c923e648ac33884cb07f64acc2b490d10c6e0edc3cf87db0fe24d5a1fdc4cb03aa142c26491f324561c441fd87770a322fa2915d08d0c5e4d6a5f4c4a925c215a48a892b525c218bc1e1829505361e6403783eb02f248ac5f49276899747cc33884c90a1607546b784cb256601ac036856921a226fc046808f26964d348f744cb87f61c448f984c90a16075425484cb256b4ad491552c9a5c218bc9ad83c3052a0a6c037817900424b2493b5367917e4d1a265c671117e132a970c637076e1e82964c1a501894ad634f814d213a49da915c96912ea2ffc4b24d2b8076133601b85f48993133438892c9099219c41fd8d2b0e2212a43a49217a4aa34b443e93550e0e080c7b1ca450fba291a659cabd1596204456844c9899a0fec695850b09921c4469681d509521d2495a93670ee20a441dd83ef058e0fa49058f63196608649b64f639a5a4d5490e93690e0d32ce696920b242e21ec3968cb2899b0fec3888d2b0a1613240ea92d3099934ae26487110a160754695814b25c248ac3b88f6315ee005c3ff829704620c3417c522b8e220fec9158776a6e71ffc450928ea5c31c441fd92e0899b13349b3537197a628ba9b7c31f20d14d9e31886330ad2051403752bb8e924db410c92089d3f2b5474f83b510fe4d845b5926394ba10345414e9f943227845628acb15a24d9c5b544c987f6142c93186711d3e43444ba897f0d3233744ca4367806e00e41b5837306ce26ba1fdc50b03aa13246ea80630e224aec1fd829d002e052c1e152bb8eca1d9c95d43fb8e220fec28551f38c6215a48f943fb80420fec86853598d0a3bc2909c671232640ac5da80c0899743449ac879a89931c4428584cb0eca4ad47b189bf0e921d9c8689213099201b410b936ea42712a490952d78b3e168c3a344cd85220eec1e283ef25ad132e388850b099a132c1fd806d0ed243444df8631042e00849b7c697047f491411f8016a6db0a440f9521392d22594909897ea6d72d9436b53698406292a9b3cacf10f6058c542536590fe4d8e89e8a5ea6c32a042068a5aa6bf2a4453c8c3f14a54d760db8a2ca6b70a741e1521594b229fc2069214a6b31f6c9abc87d13294d56908887ca6a7005c9228e1505ce21129a8c017047a49129a7cc75123549169228016a69b1f6c43e9192a6971fc48f75349a11a023c9a3c79b25e2205a9a2d21125d94d0e1218360a683105c90a4cbda5e2432c65e533f956a29143608a80a67b2a042018a5aa6772b343258aaea5e74bcc561450b8e22142a99cca75266f217c984c3d326114cd65398b6915094cce99392709a1b0a04686533194e2291c72c8a5ca65f1f7463c8c7310fa00cc16e858b03260962995ca67080e29e2951c87d11024cac951532d80c233b41b3532b8fba4c72994caf314c94c9e6038a72a64b030c01b53239da629aa774cee914ed4c865388c7314dd4c7e53a864b14d54c76537840715014c6e2068a64a58b4b1443f4273a1ce09cc24550cb8a92432a98cc28f060f0c1c1664e59864e0de472c528985324a2298bc29903e5008e01b8039004543262a490c8a62b0e0454453138702058a971c09325c61a6c3195311a61e1a2c9718632a61f15243438630a5131e746239289102d34ae31986370d3a34aa986c18b026d4c2e1d783ab05b20a2296fc01502864b7a984c3dd14c94c1e3f8889491bf05bc46f530584d21212981c3990241267e0bc899ea60301a40a1808d053d4bfe7228a00a5fb121c24583971ad14bee8478aaea5f32a142018a5ea5ef17840b385dca5eb34cc42852f38c962aaa978c79b05e21e82977c373070e287a976ca6d15ea296296fd2df00dd4bae9308a5ea5d30054973c01700414b9610481f2a5c7024440b92bca5c348ac3b952df90124b76147879ca5b7052404552d9977e2b3a96bcde510ba2b3296ac897259a18c2969c67125a32b3c967c3b510f94b362ce8d2aa597380c703ce0714e54b263b884caa58f2994962c40d149d4b0e1e983aea5830a643ce512d85261e825f4c9bf0a86024495e8633034a1a2c0628be922594af609f814917d201ba8d4c36906c246a401b4c6b9da631aa95dcf630eee1fbc3cd4c6b94da28e468d8f3114dd2fa675d808a8a172fa4265851b099a0fec31b806b0a164af2209ca1913c22af453b8ac5149a298c193822306f2214438385c918d643fc1a781fb11721634209521fa576487a605cc0b10f94afe1218368a57b33f42f852bb90fa4a8c95b87dd10222b0a95cce031a4b487c6928e2194ea105c5304d259c42105c6928a6c9c43388452c4d259a4a29c2710ca5d1c4237e295bca6d080e29fa95acf63099215d431852ab94ea101c54352a394e2101c541528f861e2112943c015029d497653a8a4b14c22a1c1bc840300f548ae28d850b2549484e10191fc8e2b100c53f451da406217c6088d42876b2b043ee8ac683ab1c440ea92a3076a128c3d0923915be0ee431c81a7250d0ed638a8575099e146c91b83b52546128425181d50a3a484c91592a50cd64974947842700321a5c2d2528f96260fbc22682ef0bd618ac1e0525d886e4972915d28f0bd5484e0ea92a30a3a1c542ba84cf0a36128425485eb245610f434e801890730dcc52c43b5a546))) (q (q (ReplayFast.packedGroup 6 0x135426982dd03c60ab4143891901063e4c4614711928e1dac3b681d50e9218ec3888faf15a11c4645787111a0a10048e9ce2d250534166f583bd077605c4337806d0ae2474c17882a11b0a42c2388cdeb0c7638b493992831c2e41fc42f885b08024d8443d81930dd64d7c38887ad18e600cc26884d509a60b74006c5f51a0a185c1de83bb0c5a0a042538791006e14cc0ec894f11ce00347c9d0a913d9251e92b8f930ed61db43a4929921da279c29686a70742185c2fa85eb01c217dc4a39220a5734cbc59f4947a4a2492459f87dd265e1bac43e8071142a251c3c452a1863e311294cc60f039e16524a3c6eb18e631e43c887af0b160b5c340894712314a0e9359283167e28244e8816315854a0e50689d502c62b2292bcf930c66052c3b590ed13ce2c743b687490bea17ac07085f70c1e0e7c081871324ae08641b083b9086e49f60f98ced0a8a00da92bd2572443293454c92211469495e9248c7324a32a4c5239221145d49265228a91145a488606a90cea25f2b0c5258a87225e29821ffc2c707fd3e4e7c986590cba01bc3b5876d244217ac4f3924f0e26275a910c6590cba01bc18a88ab22a64884367860f084a4a624b2c9af12ea25948f9c37923f13e4e32c865d00de0a9431d86a70ed61db43a491f313ba28545618ac914962b4454b8a870dd61f7460585ff18f2478c7b28b3f09a613544fd841111723bdc7c980cd0bbd47ce3b586590cba01bc31d924913ce217c83f9251080247ca928d24f1b1a217a388cc7926c21c42927c639029a0a44146803b09ce146a924c6590cba01bc3b681d50bd617d436686cb0c1e49240d19197089a33b407f835f0e264db45768036877f0b1c1df5249873e18ec7fc814d0c5a25341b084a7006e30cc6c251f38e223ebe6028a888e2347cc43f451b8032052c31c43fb8bd6183c68841d587f615d438881d5099e146c7d785ea8827104c12352419c163ba291bcd892605488632e86cf0d9a3f54037521f9b661b3495252178da6122a83fcc0515053cce54986051559385e9ba84ca965300ec93e4213a2a60a546b7821313af0c548a982cc8a33454c1df430994d62da453e41d5a42e1a640ea83fb0c561464589907f1f762ca418484a125a619c45678e0710fa1f6c74c441385da4d32184d21713ae07541fd862b0a322c4c83f8fbb16520c2432d8661094215d431d87490e22133c28d87650ee2385c696867109524a8c3388ab3082a2a242ee8c930b9628d456d84129c2f229c5ab848b090e385c08b85f096530fbc59449d787f6146432d8b1320fe1a7434f889913ae00643ff8f328a33485c83f83fb0c5619c42ba863b03aa1a14337817d0a321a647dd928309422b3c90f92d10ec64c9a90fc3bf05da0bc43a392ce8a330fec2ba86850cde05f40bb921720fe18ac33881d509521d2434c869b0e22133c7018765077a146490f4e6f93aa2ab452e8da71cdd485e83f83fb0c524bc47dd507fa5420fea7ddc6970d36006275ec6870d160062702c64b14ad350e3258aac9a4b0eec1728486860f454c183806e99670c3c24543fb87f6128c25f863098d73af41b048bf87224c145f94837862e0e442424595906e1b6225fc3fb0946007425f85950c6e26fc2648cbb10ee1c4434c84a9137e18dc92088bf0d0a4b4c3b49332917f19c43a488990eca485a2cac6990b291c5638a8a6c8b2b0fec2518637097e13244df867103aa12a43a487110b2a22fc5668de51c0621744408d431bf24ada45fc01d1c0a05ac65d84a9117e2fa69938ace917f1d2445f88ad04e522fe338868700320c2c24283912595165625481d507f612fc25189bf099218dc00e8cbb1c0a05ac388851900d212843a48be90ece380c63588af0b2a02543fd89d7117d31ae338868700321fec74c8d2497d319c42548749243e32ca28cc67117d214643b2877118d514663a485190ece48825f4c8ab0d0e122c18780188a331d243bb8317090a0e4495c44bf8d320fec2518711137e12845f484bf0a3219c43bd87730d2e006411c92d90e8d14661fd8be900da128c28c8711246e13244df84a1003e07547dd907f24ae1fec3a382e710d2211283fc877104641fc3a34be987f6128c31b81450a3226fc0ea806f07de2fa41dd4fbb87f6128c28c8711099226fc24881d509521d249ab8555097e1ddc92783c507da1a5c00c86850ce23eec8e0914101c237c49bb8bd314693eee696867115aa492450c89e115962af45448ab3241e10545318ef9101e07f418f88d51f760cfa924cad526ea2a0c9238a5d081a4944924524f87f64d5c25f85550946132431b85190e2204b40ea8877114a229c3bb8671249e43d48a080e11be24ddc5448ab31a0228d29bbd25310fa1f745558a811a0228b2929ca83155a3404517524f914a229c6968671092212a43a48ad524a64dd450c89e1157a2a24559920f082a298c9278ef9101e07f418f88d5187a22f474480bca6eb21f444087dd26c1494e4538acb150629742069252a6af0fec2518711099219c42548749099e485e3b89216a69b0b9c166534b851a0eea95ac8ad25f90c1e1468306a56729fc5da8a58a45717fc54651f38fba2b0c1ee8a8097d30a3492b48bf908a0b9c3a3459580320c6428545198e222152285c5950b462112265ca83176a2972264c9bf21964bc400c43fb8992142c0ea91f307f6) (ReplayFast.packedGroup 6 0x2592139c7fd10890036429800c846338b49ba926325610036118800d04e643249a386290a96124491c81a724ee4b9a248d0c9268e152c314854325924d9a139c1d5001a08c4139847f0b4a4d2424885430a920a74106879d1de201bc40b92391bf516960a690e7163a18e494f92390a8615240379283002912460ea847f004109ce1398acc88ff152c253879b0b424d1a139c49108fe09ca248d08d053a07cc2a4879d05ea205a23fc14d21ce2c7431c92390c76152400a8c0508522a12139c2730a9243340474273a68e152c6954231801a2b3c00683b520f23424118426b8c6618c40a2853f00dd08c6389826b08fe1dbc00683b50cd61d246718145029601bc2488273077607cc1e282190462005c29d86310c7615c42d284d110be1cc45614273828a01bc2aa814b076a19ac3a48297076e07c400b857d0a7618c431d92070ae24b443aa85a509a221fc0c98273158631e45644273876a1d2443f88ad19ea217c42d8c0517e609cc1f283e314be35a420e81051cf231e45068e6e89230514037814b21ce12441dd83c5159a3b6c5ec808c9db72f64047808897b314fc76d4491828a01bc15083b7011a0b9429f86310c76481c95a8cf5159909ae23f876f001a075410792bb1ff205340a58491078a0edc1f482c317b209ac01c8acd076a4d9411b932d0a8a3b6e666863097b30ed433582f926ca43d476d8bd9006d12467fc814b029a1d241dd828d092243d476d80370a8a493c2534491829a0ed4248887c97b315145ec4491876a21fc0c98490a40b18ec29686308923284454a8ac1158e008452f86eb18e631e424890a909aa2ba2873c14d163a3fe41de8639240e05f42b5866e88ff003423f90798ce24b3a57fc281077511fe0068aff08fe3a7e0a58ce39ff241e257fc3b51a1111fe389847e8c5f481c28f447f801a11fa2d8c3e91b0a4db223fc779076a07543a48d0915fe41e40a2806f0c5e16c4922935110fa08646c28acd1d3e0f1442f908f0c762abc2dc860d0dae11fc36c45b18b6214ec27092048c5f0ed4684907919c618ba83cc00f0779338e0a68145011a01bc29f8bab89ba129a317c62f05422eaa57fc749076a34243bc866b03aa01b40348ff9029a338c04a828d060e0eec43e82c305f2086474f935115fe00e228fc6dd0a3e1b6a57fc4dd15fe17aa671c3b51a123fe40a6862f052207cc00b83bb04320fa462f84e115ff17dc308860d0bea03849298c7319c62b0a317c24709b6055c00c8ced1e5625fc1b486eb15fe40aa26dc4db011d00363b6800d0e6e41ac31791930d361cdc83591930296439c83c8633077a3fe40be91eea1cf100421c923c877f271c1df82108c5f439c006876d20d64a4414e82470d361cdc8359291053a0a5400c8ced16ca1f6c93c879b23de100431783bd06d20fac90952919afa1e72941c1a302f60312873d0e7001949f69038ef0a4af0da44d7522ba472363a903c6592521439e3b590e6a387183c7a750e79e26422639b906b0112052c31c89e70bd617d407c8614a0d748e40d64d959b2a0842789c7371e26100491c887f01121f6c0d1879b1edf279c2fa4f13835a02240a5907921123fe48f741ad8fea32ba044c01919da13fa006c0890ed62a643b68acb035a0032659c425238506b65628749149a1bac20a91e315a2278450c86710d0a1a5c34d8ab32326192c42f885b0d6a0f143d781ab20d606140d781ad151228d421390e7072648f24a3c427196524b61f18f6e81130034338876b0d0a1d5443e888125fe0b8404487dd13a22b0c55588d325e63c4a044c88110fa0b8497f89d515922a4c556864b01123072388c8dd123a0c0a006c71108a2251c3b5876d07421d240068a1913c22b145658ab3149a2a6456886eb0eaa192c58a8dad10be216c8f183c505721eb458588d5187a24b4915842507760a0492888bd1d1212ac903525183f24926191821d03d548ae5268385158a48f45318423063e088c0c783529f27471430a400d8e22251c3b5876d03aa1d24006863113ce3e4c2f585f501f618527c9c749128e1dac3b6927303aa1c4400686330c62279c58e85eb0bea185408c8713023a48ac87383c510be4bcc3258f92a457052c21383b9049249f2910c545011d3ebe2a28018801b18ec67f800d2442217c1e28faea4431d5450a8ab115862b245258a971d921f7463c8c73162a21f4269867b0f893ebe2128755077a0eec0a6862d2442361473283690c2a03847d785eaa4430a84176808d06d2471425380e11f5f13449288c79249133fe0368cfe801b18ec3aa927310b6217c15c92af08020f141de81710cde01b42aa800c8eab17ec915400d880218ec42f83c50776271c1de814b0c5a053442d82b90eaa07646c292450afa003452d8aab07ca369c20e8e78801b18ec42d885f05723e4c0068a0d13aa29746d3841d07ca3b0a006c4010c76217c1e283bb05021f743758c7918e621f43c8803309a20b7433d849b00193e4e5208aad1956295a3aac85b10be0ae415082cf011a129c268875514b62aac1f28da71d9239e23aac85b10be0ae463c8a0d13aa2a4c5238a5d155a1d546d38ec907ca2c543778efc918734145594711928e1dac3b687490e2218c429689e7074217d42f5861501f6230c5598ad11a0b416454448c3a3a64d8470b887b0326498c375935f18f231cc3c887890066)) (q (ReplayFast.packedGroup 6 0x64c2078c4aa47b184c910c195243b05ac0e84c4b8ce2185c4e786791556196c4528a0b8b7e183436b49cf93a2282412c8e791e0e0c8c75948c7801a34b43a488c708a2273c30b8c4b13d226c43ee8c730432282c90cd21510f9282e1b58a0b1c55485663c858b18e6203c6318b3f03260b747f3808315ca3ad406b8933004e108477b8c9898971f741c2887d23ce31e46258b3e939f1f7450289cd148621f463c91e31956273a463c00d0eee1d246398b3f0fba21f463c8e2d1a5a185c46382dd0326162c018880f189627a451d88dd010610346318c3d121e035c013822a9897203c16e858b1f3e013481382031895484e16b8790918f2cfc2008c7909a231cc10c87dd10fa19c490a85eb06c218441cf4231801a1d241188451118e277450a8ac315762b24525923110fa479c1108223139e31e2463c231001a1ddc3a488c6939f2cfc2c58193009a24c2463cd2d118e28344ea8ab7157e291c1c2902704061e943d987b1243a273c4c584b3240a2ab4674c61723a61f6c67452058bf6192c6d68b1511b2235448c88bd051649228e9c8ab0b7e18343428fcf1cff481c36b4ce990fa1cac7b2887f0b16064c597cf0704b12bfe3f38e7e918f34b44638a4524322ad2463cb2f1a5a1f741a38ce91da6231c8718c6d0f4e346c1e2878b084a2bfa463c7dd14862aa48ff887d0cf6478c4638b3e99d318343428ce8965f2cbc5228ab52163080c8714b2f9a5a1f7443e8671165e302e521887514b108c60068d2d0e92185c8e98231142a2b0c55d8ac925562a1c5258c0b246231cc63c93690742103c40790270b16312e4fd87070f522424488849305ae14cc5954b2f9822481459742318e9200347169213189631cc10c86170462474c20090b0a42734b455b8a83148e41fc90e83dd0406382e2ed834498972a046258ab4918f216c42f8c110f5a28145f14231a3a634b490a82311c16498c9b09273243a31d4871887b0f4e31cc63c8c1118da124c2b082b503b62cbc3c5858b118e0a1a8f9c5ff14cd43263538614a02b29bc3ee8a709dc33f24052400d90a6003203dcee12451003603d800d159d17b6342860d0bd922fe31c81711db103ce0798036801b003403d88bf0ede4c9a28ac5f50a2a17ba45fc8bf00f60034387901514e61c34389847f0ef247cc20090f501fe040401b92890a92432468351f3864247ca80ac07b117e003480a8d3323e6105c52f51f3959a47961e989e30f4a02ca80ac00d00f629ca45fc00d00f64c9c3b7901514e60ed4967887f19d6100487a841b083219c43a48617228203fc0808d0713ce17ac30a86a7117e277450a8ac315922a5c12c84d518f122fe20090f5020203fc617863b0c6633f465d816b117e2a1280aca73076a2bd452f4e6786e6294a03dc00d00f62b4453b876b0eda3b4c19083d31cce430c9494e67949a0e1453b83d306422b146c48a6304460cfc9498c5b16fa031c0708ee9039e4052686c1430c650f5e473895507ad02ce68683a880f7003405987bb0e6e1dac3b6874900f5160e2c185029ae30f4c117c321075101ee30b8d7113ba28545618a7514962a5c916822f070a1a9c03d90c31466182c01f887f11022ddc3f48259216e47926b8cd711cce29bc1e983211da6430c83cd0691459399e6b88e671da61a1486191f320f21f6c3cd854b13ce463c2fa8101258200da8f9ca1d219b0f4c9455079809a21fa733c34713e2299c83c87db0fd21e743cd854b13ce17fc86686710d0a2204535931f0d6a399c42f818517c543368c785f512c2040414c507994720e1453389f113720d1c43e887f080241e453590cd14424c7c7329336a19b19e40c98385007e3c8c041893320b2108283cc19313e226e430b86a721862884305803f1e4609645c384d50a053c8e1108f229ae341e46b88a6ea0f33b4c34290790fb61e6c4f385eb0bea183c4a690b39f6a18ca83cd0cd10fd35c66998e2b137227c451c8a4f04462c6481b8353083a03846b887db0fce1e6c46b854b13ce23b42f88b5f0bea4b0434289610c2a02ac08280ea87af1404281855b0b5d0e8e1ea83d707463aac728470f8e1e0752059c749001a1db43b580b3158a29dc5688acb149a0c841e98385067e2d042ea8c2e8167185c0598a1515862b2491686a7257102ce859861701663b4c61786a720f247cc4f492b9148d47ce1e9804d070a2cfc43f888116ee01e450689d516e902ce4f88a6714de28e453893210fba49d463c887d09a2162c2698671032617ac3e285f7064a17d45a080e101f602cc8678a20a16742cc8f99079948a41e455f51f3a6621f7493a90cd95ea013451b5079809a49d2006c70d00193b6e8a9919e9cdf4d8c44042c187d20b041dd4aeb876a21fa335c64b156516967378a9689231db400684910e263b6c200843d087610fc1248dfb0b4a19ac34e8aeb03e53b6e34c90969cdf192c5464dfba4ee2c72335c66b17b30064676927e8cd7488457b45a5a056055c8f98f2a89231db4006863b0e261244903866b114237ac2d28401087644bc56a8c05150228ec8fc8a508cd7481c69c89650cd637ac21590970c561a7c1e18017054119ae4b285a5080210ec21f92430cd5259634e8f3e8cd734e415090f1078225943158f3f003116961de862b212d12460368cff0d12227c84b888f1a72100421d843f104a1ff49a98cd70032) (ReplayFast.packedGroup 6 0x1547f6902d042542d65d38e5111013c1e4a885ac84273c1c7f68055001a08c43bb84f10e9221f43ed87e72392084c6718881080213c43a490b50d2e1a6c62e922d1b07454c6c7421380aa21f43ed82310426338e03591ec84271d24006877709e201547f68f0723921b8c674887d0fd21f9c440840104621df485a8ab10bf648b49b488b71e621e942b184b30426338c77881851b0542d63718ce9216947263718ce910fa1f9c85a8a869e0f3fb402a82310e923c1c816d2ff0bf628027f6c6851fd93c1e3718ce90efa40b47834fed801a08c43bb805523923fb42df895b10fa1f6c3178a87174e1d243718ce909e242d28e4c74925753fb63a486e319d21df47f6902d940e312a7f6c7491e0f4b4c3718ce90efa2e9c4408c4b02c33d049414055801a08c43bb86712572058428f805512ae273e7698a6e92af1ef4957829507de1cdc91591c90781032e20080cb26390156338851f00aa255c7698a3892af1ef4957829507de43c439b922b0782052c7954055870a0152065cdb9255d02de0db860918761aec2ad914480ab1d2495d874925a61b8c67486710a3e13c44ab805500b20a944db820105663cc413184b3139e19e433d85fb021623742e588c90086032c2ef86ad10a202dc08649cf9da64abc53549578e921b8c67486710a3e1ef42788f071da629ac4e792af0fb63fb21f0cdb91625058695c8671001a08c43bb84f10e920f8450489d1148a2b0c4ab8aab25e6307433c867b0bf6217c3d887b302c207ec4b98379071e296c7b38a2c92e73b7443f82d305ba09720fdc1fb0e02178c2ee816518cd05864e88a0911ba058473c49578ce2209c540838b12ad209e2df895b115618bc3ed88270fe61fd443f81570802071c2458ccf0db9256e3df81d523a5255e35389d1141219c43be87490c2e114488c875b165e296c9b0887f16ee25cc03e8da90d0221344ab895a92e709643f5903712e621344abd27516150f8695c800d04621ddc278874912ae26c44f48a4b23aa290433c867b0bf6192c7a08c1d18ea1ecc57288dd07c24c1458589512059475694885bf0d4e27a437186710e92185c65091d323aa19c41bb8b2f146d4a462df86a713d226c437186710e92185c65091d31cfe475651d862f0fb64a2c43f4e7f98ea3d0488c875b251623645858b7712462b94180818708c12cbe2df860d170604048ea92910f8220b473f4957965e4ae4006823112ae1dda982c6790cf617ec32588dd1c76217c0b0c95102c24c0e2d686ba92af1d2496986e319d21df42788957142a2ac433c867b1e0e01644db82010e0e12cc67152e781c204324abc957140e1d243718ce909e2185c783928b16ee42d2948c5eb0bde138426e80ff25822ca2783d2d30dc633a433c867b1e0e4a4447049578142027450085fb12ad0f8633c867b15ca2c2c32883e110bd4b6642d863b1de12cbe006877725722cbc11852d384421fa487f4fcf8aca1c0a317c5bf115618bc3e08fce8c5f01bc0e6862ea5a30a5403752cb8f4a1c128e9c7bf0a8619642bd511f87c2447c42f4f418f623d048a24b2f8e921b8c67486710efa4aec59789cf18961f6c8e98a86965f1d243718b2f19d300cc018872e965f185c3538a07251621fc3ed8b7718ea19c412c90b70322474c7168b2f19d142d63719275140e080c66f8707161630f446a84b3127a49e474490b5117933a663a86e319d2058c52890c31f82288a964c60302214a2e3718c7510f6064c87f872b00624a2a95dc3851f3d4ae6338800d04621ddc42a851f25624ad67698a6ca5631ef4957829507de2c1487889691ade1cdc83583c1033e005a957cb131de1147e3de865b114a16fc43b851f0dae05d430986330c6206542a18b5703a14a4e2a1857a99bf0f9466f5291927e49e28e9c8ab0b7e18348e986d70f82481a945c58b04b143a632790e8a513016c585895515ca16b485b86b899431d242548ca103a933a63428ce8a507446486b527f86ea26da674c8ab0b7e281c674860d0f4a335436b4f078cf63c1a597cb1904460ca459752798016087426b872ea4eb12ec3d88702965f0d540c88b2ea217161c84150e38fba479c63c8b3f187e162c207819301062384487893f045612748854811a1c620446088c6d18f231d459f82b50ac205a47f3449d8b16127426b52539156231e0e78bd48463003469687490462215c4638a0d13aa2adc55f8a47204e080c3d287070ac612cc6258a83114e307c1528e8f162629c4927c3ed10ed307e1c287b712ce25b446c80d71e96307c1a04c4b84060e1438384b3204e158c4c589cf0fce338c2088c4a99c70e1446e89670f6e01548a483250215312e1ba87b712ce25b446e88d9216e0f6c22e49cf84060e1438384b313163d94395872d10fa21fc2c5819313f61f1477b90b4918f00341188d2d0eee1d244638a45156a409c3d287ab0f5207544e788a719c6493c4408401009a29bc1f6887718960ef2927c7db114e27445048671249e2aac32d85bf246a21dc23d86dca49f1f8c3f28385040619ec7298f0701ae3d2a671c87d10fe19c4200804d14de0fb4671887718970eec0a5814d16260a3414884db02ad273e5228385156a080c54089d11412312c3f189cf11021044729924981ae0f6c1a249cf8fc61f9430b887b139e42dc33d845d15560f1432d88a510ed312e540887d10fe)))) (q (q (q (ReplayFast.packedGroup 6 0xc841e98c2f20d218ec8ff8a2b1c1601bc0e585958c1e16524bdc4cd0efa01543b8824d0e9225ec4ee8ac3152e29d43718c870e9a264e15b899292f7133413880550ee209343a4897b182e4c7c325861715562804190928b23c9305e42f885b0572453a4bdd18103aa19c4705920700de34340aa86a70ce21d2430b933120a21a9c338874912ea25f460b84b907a64a645e9897aa663185c4dc89f114de25847f78f4118ea47c461e928b03022ddc46e5051a0a247c639b91f1002d4cbe97b88d8a303007c8c051f18fea4b02138c4cd001a09c455d8a6d140a0a943be8c2f13c6337c8e9c6531ef132c62a584a7196238428a7c85b0f62474c33c867b185e453a8e9cc2f14d5453e4dc89f123a629ba138c069099a19c402a877104e233fc319863119fa3dba4c9c96b0aca0c840fe87b710a23a244b3427184e2133402a8671229e19c475286a7062601a43a4861723e222ac4c98ebb0e6e20943fa86dd038e005a4c9c08b132547c612683f90526305c4ba429384120a4c166514f8c664c3c0a48015229e4b72138c2a5099a1df402a8771049a1d2431d827112d727745618a970dc617fc25c8c870bba07f42e585c9117a3a24068896b1192178c3db80d523e14c66020850484e318ec1898671266e217c45583c504e2152c942873725e2122c0e3801884e318ec99b831304e2071c369932f246a4ae43f987f5002d09c6189863b266e22ac42f83c50ce21dc4245848f080209c41c8887f2632113c8c887db17b613bc91a86cb0be54cbe0e386d3229e48d296cc397039e123a95ccc2f12c14a3e2a589caa11329bc5b48a809de3299c5b48a78899b19c400680550ee213343d287c113ae1d3455d49d78f4a4b623a6cac30e9a2a5a266c00d21122aec02a87710ce24a440ea928f23fe217c1e289d71de24ae414e829b12d213340a6866f0a8618e295cd2b921e219bc4b4908d8a8642324ebc06d052a275a947cabb1c1649f4948829513ae18ec58e8633261e25a40a5928e93af301442f8a7f078a275c878820912d14c860bd806ea3a736b49a750898ce201543b891d3211126a632589a8a60b21fc20083c2899b05ec0a286390a92279c2668e87a1ce3a1c00a52b9828a05f41e052918a961cdc835851aa50701ac8f75277828a18e28e9c1d50ce201543b8927724fa2a442ff8ac30972382c14a8313160a474c58e897504123aec97289d70fb608cc9b0887ea3a70a54582863b0bba212c8e9527783aa19c402a87710e9249f43718e0b0d4e19c41268617052a0c4c582928324ee2c7460b82091d7607cc3ed821923cd4a3e8358016a4ef0a54582863b24ed4a0e8a98e7ea4ef474c152824d13ba285454b8a870bfe321c25c8e7f070207f42ee83c5109e3a240688eb320d2232461e91f18082157c28251d3986639fe16690f103ea0824643897c9c1716f48e94c17805624d44d589b3070239fa5d5c6cd0bd518be0a286328b033be43588b0b0b02254c31749138cb622942df86dd10ee1b5c0ba86130c66052c0e84827829a439c5b383c30d360a6c00a46b7881e4a0a317cae50b5a06bc35b43498a962eaa118d1532295084e1a488508403027404f846080ab08c4006877700aa08045228ab504261ef40ea91d50c5e22042008ed3239229ba317c7bd0cb6229428f88770d161a1c1e28f9d02ae41ac537421393a228242788ac3042615543df85430b7607542bd895b0c762aac2fd8d51183a21f44408ec9104d084e56189d1141213c43a48213150218bc55592f30bf6354460e887d11023b243d888278f660b84944462f9156209c31787a51062206c440885d1c3a305a317c8ab0b7e209c345868710fa055c3ed928e84270e2c5d98a6f110210048a583c510ba217c7a182031c161c1a100c055001a08c43bb82130f7a07548ea82010c5e244a75ed1510f7a21dc411914b0e6e37cc91592b11f924b042a5927712d1244e440840112262d5c8a592b4922710048e492b68c5f1ef40ea91d50cb622942df851f10ee1a2c3438b570c5e1fd48a78ebd002e25a2100c7bd03aa475427887491226080452085fb23e13cae00a8f2aa3e329044f489b10dc621f45d388810fd210048f686490c9a4a2476982a5147201bc1f8914a8403244c3de81d50e920802625c5810e5508068ea84f1189640b4371887d0fd233a41004c4b8dc633a48168c4aa3ab1ef42a185bb0cbe15ea100c88108022e9c37187bd23aa17ec8f6863b0c92193494489b704020ae479885db23e2229c8ce51f19c5a0d128f6c6b50d6242dc46e89510b5a12ec2af8702a3ab29f45ab914b2645312e37188570efa312a8e4d14b1b7247c2489c7bd0e92196c45285bf0a3e21dc4ad868b0d0e2d5c31787db0fea453c623888321fe3af400b8f2b0802088c8d489ae8c5f21143ce82e505860c62109c055001a08c43bb84f1042628144e68abb0c5e2aa48ff85fb1aa2307442f887d174e1ac415c87e90abe4a22317ca430d4e16fc4ad89130c5e29fa489c9cd140a1df41c58bb310fa29b43f387e922322204200841115ca237448988f722960f1442e885f0ca61ed40ff8c97068a3fb606a81ba8427015400682310eee13c43a48213136227a45258fed148217ec6a88f41183a31d45d387b325113fb67f68a3b0c5f16fc4ad887d0fb61a143174fed93d226c443e87e70fd21d6c0b088808427) (ReplayFast.packedGroup 6 0x386c99649418f7a07544a08ebd00d601b4949882523dd250658986291985209e413894112ae29bc3de8e5092831dc44ab87490d0a21f43ed8ce30f7a25024c9c3171bed250634b869b1281255e43e88810fb610048e48db9250524a68a88876904f2c4c314887d0fb6272a065c10902c21ef402a8771001a032c9588a6d176621f453f87db114e0c5c49488771bee264c31840cb8f7a1dc43a480cb104e255c5378e51976621f454087db114e0c5c43b8df70f36264e2b38b56904f1d243b886e305b6032c43e87db104e3a943de86330c62150c2a492bd128317043aa8881080221f43f487db174e4bfc3718ce912822ecc66d8f3b1ca23eec4c98a789ca32a3429b8c2389721d324a0c75514ce436c6108c87061a0adc6fb8940904f1b8c41340cb8f7a18ec589865b0eaa308c55586b110fa22042d387db088e032a611c6e319d2209c32d875525fe2c4c152863b10fa22045d387db0fd224a49958941161f308c79d4941a5fe29ac5328a131df2435a494c65b1626197c3de89288e9b214482d8706821300340b087bd03aa01543b8874902122a3c2ff8ab5139a281433892b114da1d3455486791cfe18ec5898b0f054a212c37686ef0bbe177425a894110fe3cec7828e509cff19c49588a6d0f7a3a9473f840110f64adc4eb92ec9cff0c84319812d1d8e326c4538a7e961f19c49588a6d0cc232c44a0887f25da100495b89d787222cf45b8802292832c4c152865f155219ec33c89cd140a1ef412687db10f61fa4041892306021bd453f8929888e1cdc2e046f5878e0e0422d41098ee21d240844537864229aa16dc7bd0ee2196c452895b10ee1cdc413863302de01bc15f8b0f104a1fd436e8195250d042633885370212274454884b90e9a2aac33c82db10961b9c2f085dd0d56344c26c8f8312790b6e33d8679097219c44ab8a6f13a228243de8c8718420adc16d887f1e763a444eb42db93a22824338877d0fb621ec4bb82cf05b61bd475286330c62150c2a492bd02ad1bd631d85dd0bc6213c19d83a8821319c4371853719d2185c3a686f51252250443f872b21fe064c16e858b1cfe12e46438c211f0e076c15b8ae51dee04224a0c6710c62150c2a485c10f7a18cc0968ea50dea1b8c4138ce90fb621ec2c787e9257a250433d84b9190e30847c382b71e262b927ddc6e3190e308415b8f139d22308a4a0ca6b1fe6326c1868df714f924a637a86710dc6209c674863b128221fc39590ff03260b742c584b9190e3e1c2ee81db125139fe500825892832c4c189863b0dc633a43de861710f6163c3f489410cf60bf431d86e319d22b94611c6e319d212e464389d7a0b617724a0ca6b1402096425c8c87031a17740fa884f07560ec41e28f368deb19c4371882719d21ef43be89f9151a299c33c867b12820c8442886f510f6106439588e71286127237ac3210c6604b47638c9b0de92506533865f1626250443f8af508024cac4c9ca5316ae0e445e54941854a19ec33c89f90dc633a442b87e911ce2b944a1896f0642214424e8ef7173e076c22b87070ac61eda413c7bd25224abc1f78313052a39fa3a6c7bd0cb6229498788771d4a18cc277816f0bea3c4c67e45378bee1d5432d930f1d4a13bc2f5427199ba2a4a0b0c16104e201543b8800d0e924d543a68d2d0a6e2a446118abe8a6f185c43e8ba70fba28344ea853715251d36918887c8a6f12e43718b3924ea3fbc66f81fd187a23544a28e890a6e214419288bd093f134c24f41618efa09c400680550ee209343a4882702c21d3455d8a6d07a60c848348a2b185e336c8ff90c314b11d363be88270dc625044ee8a970e9a29d44c98c869283250437191e4928327044fc8a671e82250466f90b4904f28245488ab5158617fc7f78cdf10fa22041708827187a25c43f5896b8b1a16146894827896e212c468416182c22aec43e88810fb61004711882712d2152c4e5879b0f460a6c7dd89d682c31df43b8824d0e921b8c0b089dd142a2a5c3a685ff0972321c10281fd12d615943db896712da3a2499741618dc61dc43a481610eaa31d46748ba7205a41447a086e30972321c8a78c2082c31b8c3b8874912b631d45d3888102c247966748f410dc617fc25c8c8718423e1c8a7c2b7214b337c0fe8c3d1d122144118c3350bc1058620089f913823fbc0b0823114f1256e2de895aa0a316948f68a8c960712e458148118bc6177406b8c66874731cc63c8b3f05ba162c4fd84d3032623844848911169231340f1822b082e0b5c3d582a90e0909c6138800d1a5a01543b887490c2e204450289cd156a48445478ab7157631cc63c8b3f05ba162c269819313f6096448489110c96307442f87af0f5a0e8c2999212902309c40068d2d00aa1dc412687491022277450a8ac315922a5c3a68c7318f22cfc64384b918c617fc3d5914e90234144408864b152630847f790a490231e9c61089f910222a428a7c2dd03b63f9c4fd8ef725ed40f6198903ca14b1e9c3d88859141a2a4c92384b90caa2f4c58588cb12a6010485250519822217c5499247167212e460bc33b0bc51336047854e84e319c400682710f4a20b441787c11b76133455d8c17249913361388dbb0f8220bc41687a5099a01543b88671182e1d34705c85b13c64c7a60bd20712f71b740b5863284e31334006897b14da2aec13881d50ce2)) (q (ReplayFast.packedGroup 6 0x1b8c31d8b13054a1d324a0cc3d161623744a981af26051d3655987490bf629dc54489e114324c5493883c706422c543608c391d6a1dc4834898f03fa2a643a689411021270e3358b2f00aa2acc5448ac5001a218c4e19315093f1d2455e8acb101e1b8c4f08a1918c617ec2c0864d187a23546118771153212e464381fd1d1217840678631160e14b424f4c23957a27845269255040612cc2ed8f4b06820c9445e45818bf62b2c3a48abd18c6203c37189e114321602597c8a512e9270e02a8acb1512003455e8ac50dc6278450c87490c762c4c32d82a5156617ec63193150b032c548ec8a990ee2293492a820323c612cc2c092490dc630f449d9279160d16063ef872b0b161602431c7bd1ca24a445898863184519ae02a800d157a2cbc33589c290c718b40a6912d132919ae56883c518da2b2c6348ccf0f4a0b2c431927d0cd5333e56883c518da2b2c7528b1d132a41ec8f84c69999e2b42597cc691387003402a8abd15a22a2453b91090f661ec47048b69158a1b8c4f08a190c962acc4e18a990bfe12e48528c8693872a243b88a4d13862cbc5314c6980aa31a4728800d00aa38745688e0910ba05a454483df158a387456883a1157a1b8c50c87490c2e194c61e88e3128a3ac45658abd0dc629348f18e029d632b447048abd1cff1dc46108a989c072b443298acb1c122af43718e030966174c5a0870503be0a1c3c5878f0fbe14ca728cb1d1d4a265414e8d6f0782067c0a28dbb23e131a66348a889c3b2c3c5684c698c7630145684c23852a0f0228fc65d240e36ec28f82950fe61fd48c9814b07812c3e704885a8a3f0a549488ebb21e2265227fc4ff0a3d264e0d38eb08c5f21dc3178b8092eb196c43b882f12ea2e024bdc2ef077925d632d897a92b70c3c3fa8e1c8f0b1ef439b878510ee18dc4df92e125e20fd494347858f7a150c8ce46ab8faa0fcc43b451f92b61ef4037887702de18ca27fc7d510ee0fbc034863319fa3a9428f873709fd0e8e67e85f4855b203c371832101aa0e1c4288c631d6a009c633427180323fca0b0d153084e122a084c78510a1032e47182d680ab0034065816100aa042433893550ee21d2415686711a5a09c4440887d202a0b8420d8321074628244e88abf0fc612e43a68ae487470c844408cdd19d22e9c5068c231e750ab63b887491a5a0934156867104e20e8c50489d1157e17fc6318c21110221f43d287ab0fb61f943f18b030d56264c55546ab914a1a1c345887702ae454418685bd10890e8e338827110ae33746748a0d248e321c6108685056e3af2138c27115210ab630b863b1626196c1528e508213032c0b080550ee200343a48b0f02120ab455b9211156a2734502861718e631e466e8b3f25da086416e84d10b1610040c992b70bd647148648258855b1d241d08ab7151e484455a8a051a5a185c6398c7919ba2cfc16e858b09a627ec48489110c62313429682d7055a1e22084c749001a01543b8816101962c3c08483a314de2afc54889d1141234b42ff84b9190e318c61087ab0d562aac4abc32103fa2c0c63488508d571e9453788a510ee0f141908bd31f7228b4200931d072e073c5b643a381961d2400680550ee234b412686ab12ae185c3ee8ce919ba0e8c2ff8f0492af1aac06581090e92003402a877102c22c3c5388d2d049a12e46438c210f4a0adc4ab8cdb11024a8c52e8401114e0c5c1c8848d16e218cc43b81951975255e3d28a71141a215c30b897512ae2ab24bac9d5141a22941908ec70e9a21ec20c89fb0e551aae06581090e9201543b88a930fba299c6398b3f15ea0864200932b17e6294a084c749001a01543b8816101962c3c696824d02122a4455f86ab13a228242ff8c8703ea318c610887d11021e943d587db0fca1f8c4ba8aab1606264e3268e79216e104435c8a810b4e264a355ca910e92274450485ff0972321c0fa8c6318421e943d581fd160625d4555864d0d563a4461e850511963a247bf804092eb2c74452887707de003c8a8863104d6052c2de853b26a625d2084c1610e92003402a877101962c3c084827119ba34b442b8a0d13aa491c25c8c8718421e9415b863113ce39fc75ecaad14261edc581896d0c9a236273fc8a510ee17ac1e2860f26e104260b08749001a01543b880cb161e34b43b8824d0e92185c0848e7f0eaa33a475e87dd07463c1625c8f869d7b215c5068aad190e308415b895792ae19343248e7a9cff22943178b810c6621dc0a583ed22a2338e2de86dd0dae183c0e8410993822a4c3ee8ce30c6214b43c487ab0211338e4fc89c1114a18bc5c0887707da438c53c4b0f9a5a093430b863b1626196c1528e51161e2ad49088ab7268a21fc5b5872b08024adc10c84d11f2617aa587c755049a185c6718ce912ae4bfc66e8881174e2a4c5878a709ca334b41d08e51140a2ad49088a8f156e2aa443f8b6b0e56337433c82dd09a627ec484891105ae3132728c75519c633a44ab92ff19ba2a4c5568a131605338e50489d11522476455f495799d204243aa8ce909723e1c2ee884f12ae1f741d149578972178c5568b0301aa1d344a0c5ab104f232c98c41098eaa27e45498a8d167e31e463986790cf6318c16e88e711ba30f44a184d7093a12cc97b40cb8212058402a800d0196209c4a08a6d1766336c4408a7f14b210041c886970d36) (ReplayFast.packedGroup 6 0x171616d800f0e92254c3cb452385da07c4125405f801e017c560447f842a09d41858473102e472449540b3829a023a02fc00d001e1dcc308800f001a1dd43b982db0166017c56384510e92276450886e319ba19c490a8e7505330dcc52f405f8c220a6450386e3072e011c3a4805f0f922bec0e4812b02da328439584d10a462d9c2e2405f8dc61d240ea847f197a331402f447f8dc6197c589831121fe1cac10c84d104ea148c4c18cc50b8a165c3cf42998c221fa43f387db140e2abc4ec8a110dc60e5c02384f10e922c0c14c87a515f605540e4812b018e17ec38282051dae451433d84bb25110a663a481d508fe32f43ce90cb198a150c4c1852309a21cbc9718219053209d4010830b00292c0e4ec8a1109e218ec58987cb1d7617ec0ea8b03069203d40104b03824e04a406381ab0bc61ad435d84bb0cf635ca503c8a9039e184c7cd40b3801e02cc0068d2d0ee613c43ba824d0e921d324cac84f0bbd0c764ca8880816702cc18e82db001e1d2443889c3997a1e5c2a1915081670c7416d800f0e9202cc458887715f60c143cb4957881a31023cbca8512ae0f1c5394305828a1e5c80540b3863a0b6c006800f01661dd2137cd55258a2992059c617142227645608a85070209bc0598155060a29cc20383c719d63e244cacb7716e90c16034935881672a1457d8cbd0166150c539806f052a0c14166426f8e9207d44c1826f18722cdc53987a521e22c14010900b05264234037495987022a024abca1113b22b045428a730dc60e042038321021221440fe8ef7221e1bd218ec00f05b62c4c3e5895312ad0c163e5831d060a449c3d0859d102d255e54280b314e5254e58987cb0cbe4a7c8e440b3880e0f1c19080b292271e9466548638b724a4a3a6c3b5142227645608a85158e438c43e465788023632317caab0c1228b22c2c8510b030cd438344ff80b6127e4ac8656882b260c13a42db801a2152156c64f10b507ee28885ea80ab28845118b691465003e006874900aa2b1455e86e3001e07ec156877105b60c5c45384150d0a1a5c34d9193074629dc5598a9913c2286461087a5093e155463185c115961fd46fb449f967208144ab43a387da109c97e83bc85b7015454482ad0ee22a64126800f0ce2003455e8ac50dc6278450c8749082a12e43428ab3190e308477c8a13056e30f446a88cd03fa3a242f080cf01aa4392156c1fb10ae003402a8abd158a1b8c4f08a190e92293415688a70e990ab602a800f0d0a49c402a8a89001a003c0fd87770d0a2acc526838b0e9219c420a8ef9157a2b143718ca110ae278450c920d0406409c2b184b305b61df41568c1f080249fa16dcabd149a1b8c8138749241a158c1c58a19159616044078c2311a90ab68ea91c883f7003402a8abd158a1b8c56881fb0ee22a641568ab30c0a192c25c8c87182e217a156c685001d07ee02a8ad1001e00341568685156629dc32581fb10bd0ab602a8a4d15a20ab455983a1001a0154562864b070a127a156c2ad00aa00343bb8ad1001e1a1c34585bf23260d9c18787a51c121fd491a42ad801a1ddc2788055149a2b440078abd158a1d245448a070d0a2acc33886e31432105493a864b1df21ac458589530b5a1614625400f801a015455e8ac513c228643a4800f05b6229c27f8ab30bf6244c3b88317153212e43178a7710c618c4319878513ce2b2c1568a35072e25d41fa83a292eb229c43b848f03922e02431c317156617ec453863b162621cc4378d1523b628d422383971796123c8cb81c323262cb42ce8bde8c5f229c3a483ed10c62b2c31786e313c2286431d8b13054a4762489c05505b6003c4538857001a2af456286e313c228643a48a4d0e9b080c1c288b70e0e1e9425d84b30e9a244c53b8e611f32307c142925092270fb4212887707762c4c15d91d68e9b2af45268203158a1b8c531831f021113fe02a82db001e229c0068abd158a278450c87490cb625d427f83ed16ae2b2c53b85bd0dba073c1568a3485b7015416d8a7715a23c543a6805505b62b44007929914ee0c841e99069146919ae3358c3c8e9b015416d8a771f6a2b420fdcab30e923ddc55e8ac50dc649d450c83d5187a24ec42d85fb13c21ddc52684f103f6483c259866b043b08747b28b9f0b1a135a335ce8918de2c1a28fc60d0dbd0d9e55e8ac5116e293216dc055001e003455e8ac50dc60b6c1b38b1d1ca23a948a989950f7e42321b3cad1157a382473f920a85b718ec02a8ad1186618ec02a83a115a2003c0068abd158a1b8c3a482db156632846088acb093e497c212919f1ade05c40a68cb106cd127e55e874918221b8c93a85fb13c228647f78b0315321dc4526920d040612cc4c5920485b718ec568851f161d003e02a800d157a2b14371866b1386003c53b83c5262a0c847ce833f149a452453b8a890e9230e43b88a9913c228642ff849f05b62acc3a6864912ad127e53b832113c2286456588510baa4762007c9c30cd601540068ac522a21f4c1f883ef22422c4c58e8995211a075498a8a89157a1b8c24f8ab307e20fbc8908b13163a26548a887d3114a16f4489800f0af62a640a5853b190e07d49a949c38cd60154544800d158a2cbc55989c318d218cc318931524e2127c3b887bd1d4a1cdc2a189e710ee208c2fa879d257a33f414c930098d301540068abd158a))) (q (q (ReplayFast.packedGroup 6 0x1de4044800d14e61c346aa928d0c7618c4319859d025a318440987131a5135ce5a08a809aab228c1344d2987a634cc97c83aa8e27183428a90c3254a03fc1cf84dd1c7200ea386c89708022eba0fdc07b03f62b32335c2850cd507ee006807b199e02240fd876f0e1a1c4c6948a73069231844098fdd05e20bac1fc82cd240e18c44f392a50c1e350e5429267146134a644b840114e62ebe190928d22ea2eba587c5a10b3a129c0474ae381260244409470f91462f5a124c60f0205022666781fb0e1e01ec00680890ef22c3c3898ae310120922673c8f90375329e4519066961f201c2a489cb240e18c2044c00d15c620240fd870d1a521dbc6678089161e36cc65389e70c7218c40ce8ccb8d9a2e0a653c5f5243e4022571c00d03f61c346948ccf111e225c3cd879d114648e42a1854b0502350c53a8c5d19960c8495e8ce70346329c56a8ebb067e2b8c0454d43801a225c2008b0f1ae2436a694c8071bbd339e903906f0c61305e60b8acc8693168488e424986921454676819d01fa040401b863904921e640f948bf99fe152c75288bf2301333e03d8acd00f6305e99d928c939715244e54b2fa2d2225a134c26911251f6644982f7165d07ee0fd807b0ee60034449888f04d30bdc5878515165a447467641fb84d22b0c55d86e3001a07ec4518a8714ea01ec3ec8c170ee5332e6f1844118b9305e56187490c1a4a942f784d101c21cac3ed889708022c3c62e844114c20c9c694426980f62b0400681fb00f61dcc13487db0e92183495284d117e72e8455c4269801a07ec45187d904d2225a288c199034604a2134c07b0ee600343068b0f0a2a4a946768511088209a431d933484d318cc36c8cfd039625320fdc07b159a01ec0fd8de52676216a0fdc07b11661f643b98775001a1d2413487db1012222460b8ac31576317437190ff0e5631ec10c84d10c762ac42fd8a75142a277488885f517e6150c07c8a610cde28cc193815506f607ec06a9030982f01ec3b987d9001a09a44048c171d4a4ba463dc633033a145260bc63b25190a4e28a92a519fa137463d426980f61f640068c17112d082610481f304d20a4a662c19f112d32c61888484982f22cc21984351037006497447d980f61dcc3ec84e11b991f6603d87d91bca1dcc006851509c244442f5859d0c22225c8b4894d0c6618ec94047d980f60034403854910361f642bc86309037152400688070f3512463ff8433112901ee60b800d10a61a6460b807b001a1dac6588cc50922206c4474bd9802a2f62662c82d092132c63f887bb21161cdc6584cbd887e439c0454cb1963e022203dc00d0d3201ea4b2d2f3211101ee60b8853001a425c006807b12c932862b5863898df0f4c86d407b982e1db40068749105a227c4508823194201ec4ee8a1515862a1c53a8ac914962ac492e86eb23c6110c2208c5d0afa0e2c61c8e8f1d723ad40fc8ec280f7003444f840118de18ec03d931e9943100439b92390f3a0a046508b2f24b9328699b8d71263d31be00688a1266d218e44c886298d336ec39b4c4b879a44241d487a51da1308e2008894982f003460b896497bf005c00c896892cb1a644b28bde983f1eac4db434b8e5e0d2c4284c17801a226442a4c118d82291a4b2c74d0a2a259484b87ff25392f7e34c874d12ca425c3ff8b0f01112d9e2208890965f110c62e4b0f8d32068c0cf8b0f0c712ca628e931f23fe350c3d39109226629f2587c5151edd2c0e0e686dc940f0e5c24649c3887a388c04649b393c64ca24a9c3d31f39053e980814e90c71fc444744c98a9613222d2ca970b4a3bc23cbc6b506111d3634c888e8c5f25845b489b2893f03d401b447f878a0fb46734305864229da0fdc6e303f50b6e3718108801f033c4c7400d801a003c56741fb81560c94853405f830606ea006c00d001e017c55c41d5909e3aca055c6e3166e263c381405f801e2b043a4800f001a1dcc02f87750156093437181fa815711fc007800d0ee61dd416d805f01561b8c3a484f103aa2bec3cb8b11060911fe00782db00be02ac3d28afb02aa1a9c42b87490c2e28444ec8a31166e451410286030976263c02d849f162907561268b130f9634b423f81d483f713c40fd45c58d0a37320fdc3b503f502ae00780ab001a34b402f877309e21dd43a48ac108ff0ed412681fb8e9a114450889d914622b1c1c392188157003c0558ac083ab28b41c389d1141218ec589865b054a2aac31780d51946009c2f18ef71d1212ec4658c3d008a06cc08940ab8156017c16d800d001e1dcc3ba81fb03aa150c65e41d583aa17141a486e30e924b8c865847f0f2f28444ec8a31155e29cc1c3860301aa0c844288109067e17242e581fd040a0f4445e898f11aa18a632485e288ff2d5c43b914b245611bc052929f002e37ec01a847e8b8b22a4431860d10ee45447d141fb801a003c3b982db0156017c3a481fb1162270c43b41fb83aa0d2443186850c1a4c44319921d03f61b62055c2db1626196c32f863b0dc6017c006800f0eea1d242e28b57062202ac2fb8b150f2d02ae00780ab0d2e18a49a340ab85b6197c2e28b57001a003c3ba8b1306220a4c3b981d50692196c31d86e300be1d2459480ab0f2d24ae2fd8a28902f0e1c5104797942227645188aaf070e182406a8ca3109e04242f181f5131e0b34616829514e5) (ReplayFast.packedGroup 6 0x29d4530840321a94a4e99f8a6e8d3b1a745ca5291900a41d2945d1f5094a4812944c54b1a0d4a1e40287a2a50b29cc5be8a5ea507052c940c43f24ed49fe21e9046a4f32c4c6f5527781223fe25facbf5002d49d615d82a0a4cf2a1c2068a60a4cb167c2d1873c9ff33fe41e1525585d60b9c39f525185da0bc439f524d852a1f043ce4ca1829a328458e473b8e76210a6f4c06b1bd1492653e8f0b14ad49062ce85991909335e14883c09943328466b514f94a22984702914ea43b48140528b2d0e7d48664bd8e86a42b00e401d874295db13a4576520f8032005c695520d812a024c7d78630a4170c7c52c52058e86311c39e51f58b3a166439e51ed8e7e16843a14d1d9a3a2a428f2cd931751478e18c82bb05860eea8f0c2c904290ffe048809505e2311c1e183bb04f205141ff51db8f7641aa135cb1d052e0a34135808ca3b30a5476c87a0a3af42dc22e451b8a36052c873935b0115146e04880930a3547561018108a39303541a150e5861e10b487251c793aa283448d519d939a281448d518194c20c7c5308a3306e30dc46225175861a08dc13e496592ca2b0a3cbc64b00aa06dc3cb497b92f60f028b4c849107e0bac18c4c15863e3052730c10119d937be7308a7e8bf317e46f7514f980a2982896c3511cae4c6a890ca6b14fa49b451445d18ba20cfa691c6391a4618ca65cc9d114122aac5408a2d06ff17f41bf4c4f886e32e21b6c36d189d4476107871ea223294452b912b143d443e4a68638a2170b1c10b50fd8bd6279c3184bc981f62f22868c86d22a2150c86850e5891a121c0ba81d2a1c712745bf50d78a9218da65ec9c3002e490c65e4cc980c233b4664902a9ff33fe41504263919230f402181ff04c51a7e34f90cf887e224a0d9c64d03661ad284ec43f1979270e4e1814d213932f60a5935b01221a7c65e851b8a96146a4e1c8090536270c2a587a2a19710f44048caea193220443e84010fb6388a85ac40d06da058a853c00f067931a62a4927718d142962a5829d011509ee13f827b05ce092a84cd10923e94236455830f0f761fd4420508b872a46f2844ca891f6628d2841c8471a8335044204c77886631da83ec5d5067d25f600a8019002e25f283dc7bb2471418e58a80aaa0b70c441078c54a0a31f6c7684dd38c2616fc6e9502d987a23545838905019e0cfc1a1837d040d10162028c9a974b16ec5d240a381ae028a57fc74f15fd234e3f288d2a01717fc68a4e138882384a804c60b219d33c63ae8cf09fff1a9c0024c25834e309270fc5c7213102f619280bc8e9b20043a68985172e223c35180a705de1e8c91c856d014a428c3a3410b8e9e042a1bfc37f1c3d2dd62c78b749ca71f8c7294e87829a3a1a7f9c09f1ffd0e8e18583a2809b21e40264711813e1c421fdc4eb07f534962138d249c2720347094c258122309263ac74b18e9256e364895a9f9f1d3c9694fbb8dd6478a7dac69922213abe4558eae817b172c05e4fa391523e8a72fc2431cbd1e164538784938720244e14ca78d2a329a7cdc6ef24a1111e3ea84469f330c849614f93a50a3a927c3c39123c13a0e3078e829f071a3c8e34f4b870a3d2a76ac2431da93d161d092408d57229c35544919142124279bc557221535e604a907c8e8b155c8414195832a1d12251c4a31af10176165805c98ab0e5c62a4f1f813a027c2314f15835e1ad2789c40f0fd2220a77fc7e104522daa778c7bb0e6d3b1e5468a791dfe289275ecd2d10a13aee4248dd90b813ac61428c4c870731ec44b40118706004273fc32714a23c7c50f4e6194f243bc5114e518af215c44244e1d9dd628aa704c2f30495380e9768abc9bf712e454c4bdf802a2f7a6f2c1ed007134a669485ee9bc700740814d298bd6279c1494d1d95261f7454c4d01a4222af2630c88f11260d246304ccba1da332c149c63121fa18e2134c20f0599053e44e8892801f035c00740898112003403d814f0526214c1344cbb988a288a28aca6b14ca34045104293a0c6196c44d851484d301ec3b98089001a32ec13482928a2b18c42ce8c6111250a4e03d814f19762b8c3b98515052618cc318859d1a390a4e28a807b029e32ec57187730112003432f866106920a4a28ac07b029e32ec3b9800d1a5218c42ce86310c66145407d80e119fa01ac2a784dd254a36362fb8d549a5334a465d4d55955e2a146808a30997701ec3b9814f011200344478897113a219c7e486330c6232ec63d8d1d8a2a33f4061806b224a13742a74cbb801a022444788670c6218cc44b8fc9113a01ec0a7877311123ebc28a80ff06be33f401b8069054607cc0fa8a7318722a1263dc09324c90a4e28a82930c22347408148898882225a0a7c08900f6053c42987748413030461c90da829f0224429807b0ee60224006814f041209a644e8268841300340a78809100e01ec3b980891a5218cc7528631025a150c3c98799111231ec65d8fc9041221a44494cbb81821c4c64d4209827e05240378209011531ee63d90da91133554623801519da32ec1b4888910ed35567e4819d21e934a6044800d00f61dcc4338268999f2274447414f81120034447889710ce21947a286331d4a2be47e4879d0a864b7c960814e8ef315847e747138182100c815470d864230e41e386f503ea0ea417d8f3683f70f1c542408980f62b34667807b03f6)) (q (ReplayFast.packedGroup 6 0x1476592851d036e2ac22d2c699054e429c8d686af112635ac60b88131142328440e80890fb6134455d85a509ba4ac469185ef02921424308803b0e3e082c699925d266e192c89045a589a2259498c884b222e169255dc9651a5a1cac3a58abb23fe480a443c347110d305e6508699054e429c8d686af1ed2460c60b51ad8346067c98d8b508d5f1a6415390a71ad6434c40986af235a46145a8844921e646ba357c69921a6224c44e8ca10d5e348c0968a8514e64be464d46af854e35ac34c90d31026224c85384eb16be067435750a7802a483a582d2af0f960a541f790f1160a429c6b78d2a99430a9c34c8ca1241e052c941801f1a45429e21f9243003234aa6f9d0a70bb92cc62a48807265a18e40a18e109397152459889cb1be627ac39f52a5826e07741d74cd3912e334c449529991424c1a924cab114ae0c9c6254b299a662b5469e9249069e192c5948a50a51307c412252859b02200422180a6a4f7088c1305233868e10ec863851b19912bde403888f0a922bdc957886b052a1e7a909cd2d15a61cb456051bd98aa07b41255177894a0a4a899c7f726693da644b88930fee22ca79ac75316d52ca65b48a4e964b29f45438b2515052bbe15e82a095db08ec7234913864e392238ac71514b120b63d582af0e09143e447850f011e08d43a385990cd7219c318450fa41a48cc57644fda65e2ae21d3cab90eae2a52184caef15510a9e1d383090a2e2ca427e8809054e1a6444484911ad641ec447882d0802259428785fb14ae355453e45178bf629aa184cb2909fa20246b5907b0d320e9c1538b291012222427e84911ad61004447882d12ca02241748091012a3da428790990f4a47c493d88430cd63cd45ee80e1018603d431991590c760c245b48e7f06a22942287c8091ad6223c41680891f260ba417984010922222404a8a6115762a1c92e83270dc61d2c1bb835101c22d442f784ef0a2e143c13c891322c93da634c8809092235ac447882d011229d498f8a65181229ac1748091012a47c493d88430cd63cd42d38bdd0d7603d494c4d55864e44ca416d34d105a48e2594c3a7054e1a6427e84910ffe22246b5840116520254823896501120ba417982cf1aaa3da48bb91bd14a145de27e83a70d322ca404487ff054e35ac1748491012a411c4448401059e25946aa82f31ed20c9c899937514f944ce1e691769ed30224048809514c22a1c92e832706ee0d440708b510bde4a9427785170c220e6c13e4d5594d626e44f88a75263e29c45328a4f2232216c375837721521e943d687af1086231446c8c3d0b4e23b448c86bb0d6206bc0db88dd01d61f7c2c3921306a92ca634c83a7054e13f43ff8d6b05e61004248809501224dec691812d202e2ca496f4d0d94d629d4538913314d913f61d38c17054f1a641d384fd054e20244478d551a1a19aa6aac091012a21949604d0d9012225c44782ef1a1a48e2335c09125120232153c3a7012a1a643358c61113a411c1538ac715821bac4298ac111121f6c569872b09a22d4407080fb1aa90a9e34c8095074e19ac630889d059e02444ec8aaf158229cc5428ac714be4be4375832706ee4a54428928506a2089c0708e8916a217bc48e92a51a4613bc0968611054e28c41808f68a54b00749bc50478bee1d5495285ef09ba4ac2335c3a70122025434c9047101a4154200844105e64dec9588d2316a204b42728853157228444ec8a73150a2b1c52f8a950dca321c19383770eae214463183ab0762172415783cb0cd50e9e21e83a70ffe35aa1d3c3a7087a024404a86991ad6224c62382f111664bb421e89c3074e4e046b587db0d32439c048809514222764566933b158e297c375831f10a2217c42d8cdf078a0f8c3d692e3187a0234744937f25fa35ea9c0c43d0d3249fc6b587ff15810e9e21e8699112621a41d3537f89ba4492592d13314fd13f63ff8b24874f09ac27e8b12854f0f2422d82a7074d4df61e48b0aa6f700749bc87469a1b449c4358d0ca6f3129468353778fe23fea8dece0516d10b2e1b591bd1c5905d6243848d22a60b2c0ba83fca633259498c8aad14e23c2456453198dd64c649b393758c964cda9b8ce3f14c94db69798a9126d31d5c55a53678a6e21429afca671a361b94643529f8ed24a7a9abca9518422ae29a9d2fd15814d3e6178a4ea69b024404a921d1b014d2618a8840a68b20cc172879ca67f04444f2499b9336122a99ac8a1111d4c6e98d8638a667011c13c5331872a011c8ba4f9f9f3e27a2997c75914914cb604985491a0d4cae1cd8276a38311048e05329841e09da98dc599094a348a662cae31989379e1cb8de689fb10f49a5426b84d613f22adc5610ab61ac298cce3f14e94c463ba930d8092149295ecea50c6218cc2a1813f1b764af2981cd6b111e10d445953019d4a18cc277819d16a14bfe98683aea5fb1d4454a4dab862236aa645c5a719154bce3a58751151d4bb62358ff4a5d30c4c13f82c910854b8e00b829724860eea8c7cab114ea3bac5434faf8d3202542768383231e3eba166c311090a099c16652e193c6299296fca7519362a1a576caed00314b4e2e08842a58b1d5c3ac8a3ca58708e472350d5a1aa2a1a958c2930a9e348c0358cfca53f08e43a05241836e28aa1c1c80b07053ebe6838faf2482133294cc1b714411c4e38990daa1ab) (ReplayFast.packedGroup 6 0x46b48538b2d0b3a4aa41a48b510c72183c21d894c87ff015444f889b15990e0e21d90c10b3a168490f90ec84cb01543448265054f36cc17b888e84d70154344863326362eaa132c0551136228c44f826b218609945668d4314e5099613580550d12222417a82f12186226c451889f1fea30a41e2836b159a28445638a85146209943d387ad0f5e446446a8905073e41a406a90bc84d7015444d88a3113e09ac56682a394e64be402a868914e62a146aa8a5e84db04b496f426b80aa227c5638055113e228c44d868924fe024421e90e7049213445668d6b0fb62b0452f86eb0e561d243a992fd14922a1421e8d6b05d60f7418f90691462011c1ff424980aa1a245a882490bd5099602a868910ba216c31d83c504d5053e0e18a0681131ffc5b3407ba30a267202ac2a70d3201540a7807b069235ac1c18b2f08622cc426d80890a1e09945a88fb5235603ec1af853b0b22151426686af04da07cc15182bb0fa2210a136c71d04164c32132c699069235ac2188b3109b6022404982a709c2166427385931a0e18c431c829319fe2fb40a18ba910861c7c18c826d04ca0d9226dc09309da3ebc29d8fb4870701ec0a7869900aa0d244478383114235ac2008a73175e2b3203dc14f00aa0a9c34c807b246610ec86090e711263f843fe859d0b42165c45986310c722d442f5863b028a03ec2fb866f0c2a15542ba84f109ea1bdc26d81d913b228c406a85df162a172472085e289eb43043ed93112426086427a407b829e015434c850f00f6201c7788d2680f7053c02a869900f610ac6b590e71fc21ff42ce86310c7218ec0a2866f0aaa15d458781d915822b345088ac713b2297c375885f063e214466f83e318cd01ee34c850f00f62d44070814f00aa16946b588930ffa22ca2d2c4011882453a241c75f0e7901ee0a78055054e1a6427085a10b3213b427385931ad6349c3188639085601ec67f8bed028a120c5d4871f1086082c18c450f829e2152241c2a70d32023c58e8cff054249e4878414f90a6053a1c1c34918f635aa0a7c0550d322c9c0a78807192a2be48638af7199e2c4c436886b080229cc3868a84829f015434c8b27029e120c66c8383069231846b584010cd616645a880fb244d0e0e34c848300aa10ec1c190c089071a6402a8b2714be120c200850f16a214760708c408a1f1a642d085990cd6223a241c0550d3235ac1c1c8930b3a19aa0a7c0551fc213b44058b5123961a6402a84ed16a21a7444e8093054e0e0c0a7810310ce2c720a7c4ed0bd62d444058b27012603d4308850f0ef61cf202ac2a70d32429c28e814f213a16940448055088604044498cd316a217bc42a88630d5e14241b183690722120c12381a903da04fc76c871e80ab1a6428e82a7214e053c84e87b3086a4a6402a8796841b12a42f140558d320a9c853851d029e42742d280550f6610d494c8d6b10c61abc044874d09ba3a0431989bf0076067409f85430f2617bc0378509041a1c7a431d09d01f22aec5a89301117e13ba3d9c51d0b4a1a6415390a7029e427466984011f26068c0cf8b510c6613bc31d8abb11191c56301892a80ab14740a78699054e429c84e85a500aa10d494c8d6b0fb62b4c38a84d10f2f2d7c0ce86330e9b18ec9468acc8e2b2fcc56046af8c2a34a202ac5a50a3a1a6415390a7029e427466981a316a213444b280550fb61fc45698bf280ab053c34c82a7214e1474669819f0c6618e42a1866f02aa42747c985a503462d442778abb0bde17dc4b284f10c76134402a8a6d0e2a1d2c3a640558d320a9c853851d029e334c0d185ef0bee42747c985a516a213bc55d9159033e18cc31d80550c72150c337817b02aa10044b286af05fa1e5c0ec87b316d2463a3d9c9bd150e29fc84c8e7f0dc621443d987b118cd1e5e7c98dff1a551c5602a8a6b137227c45328a6d14ea1e5c05b8d472006163c16f89408b4b147434c82a7214e053c84e8d8110024a142008435034606640cf93031df617bc31c86330c2a150c337817b0b491abe9248a7c8b4b2ca491b8219213d053e4298699054e429c28e8b05029e3e4c2d281a316a213bc55d84d1088610d44318ad30d5e1f6c38a46af8d320a9c853814f1f92219c447414f90a635ac3ed86990a3a053c2d28863054e429c5698b2502022d4426886af09e22aec1b18369073e0864126873119722ad2592c51d0d32218c0a782a7214e2c945af85eb01c203e46c64b258b4a147434c886315a635ac3ed814f054e2c1485384d10d5e1c5455dc0f920c11c56699874d22422aec39586e314fe1c5470e4abba67a46d23a6ca6d174229ba357c5a50a3a1a6444982a7214e219c98045a58d320a9c28e90a71b021d344338fc88a3b1a6415390a7194246b46b588930d5e305c0448813103a14740808b510bde169455d8cff164a13742848d230e3e05246f28368964b2eb427786150e3e007c8a08210957704045a891ad1d024b544df871f094a37944ce45a58d320a9c853851d02022d4426891ad112635ac60b881311421abc3ed8ca11a5a169426e8d23029200ec8dc8dcf0e5625922d2cd2d1a1a16945558f0915851696979872a8a3b1a6415390a7235a35ac4498c17102620a440e88a11942022435790470b4a3ed45af85eb259a038407c819d0c2a456431985250c7600f402a81110a3a1c7c0fa93372301)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x31c13a847b0241008e01291930032005c00a8b5100450af600b8019002a0af44d58017002a0064790839716be2f2c0104b5f95ee09c401291931b4e00942009193063e0d3c1a88019002e005449a802b10fe2ddc3ed8e3d014e02e40ab872710a10af60129193057a2d462008a06857b00948c98019002e005449a802b004640ac18f9037057a25846378b5f15ea105c19f80af20390af679083970032005c00a803500c20eec5a882a106220af413a4b51802e006400a802320562bdc138802523262be40b6895f08a2452c2aa854316a12d7e00c8017002a25846378d5696a30c7c81b8dad126a00ac4d48c1d10be1e941f1879b1c761f6c6e3416d95ee09c4012919315f2114400c8017002a00d40158ced0c2e19d45b0887d08020b84011902b063e40dc66d89611d163c841cb8b5113560fb41de819502a205b40904b518cea18fc582cdad1d92286c35a4025804a2c144be805513fe2bdc1388b511d163c825a8cced165f18446f34025960a25f46768061004a2bdc0d5805513fe09c457c80170032005401d91250ce2396a582c05513fe2bdc1388af90c7a171c2ee84b917be206c18b8b0495ef006457b8b2e9667217c31d8fd695ef206c18b8af717be2c163b68b0495ef1a144ff8b2912fa2be457b860f22023c82598cb65214d2cbe00b80151a552ca600b8019002a00ec01a860d00422c962df87710a512c3e00b8019002a00ec03089f70e8613343b186e512d12c2618b87711ab926263b38988960b006400b8015006a018413e827906d60e441cb81f520564a847904af98bee2bde00b8dfc95cf01a414a91269577171c0094a078032005c00a88810ce234aa4efcb0910f915d630684e50be515be2b785750db921ae3258ad0858b34f453a832714c103d6841886b058900de07c80f517ea00da4e1c71d24aa1fec6a0497f8bd206949024965a4ca48140d285f081a7034c2ef4957a1f61d0a4a0cbcf1df603e48c44359909e0e1c19f41f386b2100461c83c7064207d41d4833f0502031c0f9924a92572b5c275823b0ec647b457690f3242a11248258e6083a31b5c36f817703a122fe4fe8055143122262e3898d10b6177415c81650ac630f402d893912de22fc495833311121444428492b801202c488a48bf8b8e177425588898bba158c58a886d89be2c1a435c5c100da0c62431c3cb26f920a62bf87ef21461e6a3e8ce0514c11ece3728a828f4f0f041dd819f130d1e667748f45258d1e5e2de91688f2729542068a7a8e9b190c543473b9e8a2df238ed25517cd1c365448a6318362b42366ca7d12ae295a357c0d50c02178234fc4d309aa2b9a34ecab9142227645518e31155d1a666688aa50c7a2ac2344ce7506ca0d8c348868d014919ae18f8b348a7721447f58345064a2c1c1ed8c3c8a23406c37887b489bf3fac1918ce10f690b368fa854e858f2e6c56b842f165903c602383970a760c5c8ee8c5500c2070c07882c9057a0b1c16686110a2103c60238317072e477462a82350cd6070c5fd853b00de08540788de509be13042928689029e123c0d1817902411a2641491ce81e30e5c06c80f08cd701ac03685bb042a13145d4873b0a4916961cb8047237a09f22cbc055001914ee11c830b04f9147604a8091061609f4052848481e303c40e18d86810b0e1c19280848a1f165c2d186de89eb02c40b28b0089b717bc07c90a68707263c2f0434988a24cda132c9e314d106160c2818306a105263028a94816737ec55e40558292015434480b3191e0992136c7c113be2102132c149016601543448d0f00aa1a246d982a7214e068c0cf8b8316a218e430689e6816705241328549016601543448cca8167152440380550d122ccc93e8639251e02ca132c14904ca0154344838304da0d2408090a687ff04dc985438390122222136cd8108824a12132c14904da0154451889b04ca1a241a482930a960e0c5308a51149e0ffc676880916d2442431d87a50c664b0406189ae87ff0154344819d07fd0e0e02a88a3113609941a480e107062a1c532832709b633b44048d6b08022b541a844db80aa1a240ce90b287070d24070837706b6015444d8265069229bc18f837700aa1a24149854b01c20d441a984010432088c6b58a3910121e6486d906f01fa4b94695434980aa1a245c18b510c1a1b3475284ee84db052402a88a3113609943448d8108022004136834914a2293c6998c4a86930154451889b04ca09b43448d81080220041a48a6525c21e943ce82811ae10d26699826d00aa1a246c084011002312c02a868904da0ddc6c0840106a203845c1860f142e2882136c0550d123604200889b114629845438a7506ee0c9c63280e117061b34136863284cb270c65e909d17b1052602a868902920e0c1328349111d09960a4826500aa1a246d991ad214d0ffe8b686328707052413280550d121a7c1358db3111e429c59692a90b3a2d44307910e85471eb43d788d484d710ec44942498a3a17ba0a4c0551146227c1ff826504922a14135812d00aa227c3448149198a429c1a48d6b0802326c539414984d60154451889f0d12136c85391ad033a05245a891af08920a8a124c0551146227c54280550d120994135814b214e05341c182490b3243b431d8c0507fd0e0e02a86890705133600c8015002e25fa1ffc26500aa1a241ff8db3111e) (q (ReplayFast.packedGroup 6 0xc84110c85312d21b8c8ea41f78052464c15e82d3002e006400a8af9004a3cac3a98029232624d401581f710fe22045bb87e9063a0de4111929506aa017c4268bfd0696064424988e70bba258c32183de83ef005c00c801519da01840c6802923262be40128f2b0ea608845d3887d0fd2006400b8015126a00ac20f8ae504460de466e84cd10361f6c1d082d3127e23ac228845f0e5e42a4257884f1dee17241a984d701d600fc678826103ee1c42257caf9004a3cac3a980292326005c00c80152152088c397887d0fd22e9c01d8935005633b44288bfd09a6124c24d897d0bba189c4d485ed12bd117e015884b109a1bbc376924d06a622f405689030bbe257c31d93591351088616980170032005457c80251e561d4c0149193126a00ac43d81931eca088418e83790446017c43a8225109a1bb44738353117a258c05689030bbe0f7e3258680863b006400b801519da01840c6422195f2009479587530052464c7b282d3126e005c00c8015005633b40308fcf0442107439689af10961bb465988bd1e420e140678b151e461784329803f09790b4e00b8019002a009479587530052464c2288935005633b4030838519be0af41d08289063a21f40c983df04421074169872d135e09744258cb303fe3c8446a84558ca6328a1efc92f11c210841118224863b00a48c980170032005415e8289126a00ac67680610fce1fa4470841f031b06344d742bd99be009479583850032005c00a893500562584637804d1e5a0c7443f42898052281c8c94225974e1f9c2c58730841321341918325117a1f1447087e90e590636212836880bf213c425875310ea21ec94a40298032005c00a805f12d21b8c0128f2b0ea60e1401491d480bf006400b801500be214c4d5405f80aa27fc321805f002e006400a805513fe2be44c6890302ca190c42d82b9126a171c2ee856311b225b461e88ef11aa1bdc01583a119923d1c24a8bfd16821ed202fc019002a005c95c40358dca19aa012caf9001a03040c68377004a464c02a89ff006a18f413886450c82171c1ef824d0032005c00a893500523c2c17188d5120a017c1a085e103b6081c25c8b2912f9017e012919300aa27fc01a86450032005c00a89350c820f7c00680c1031a0ddc01482e31616247c47c8c410c7a093406a805f08c23644180418d804a464c02a89ff0b8e0f7c00680c1049a006400b8015005633244b0838100520f1c4288209067e0b8c58780cf051100d6012919300aa27fc2e383df001a030457c8019002e005449a802b006a06346648961070200a41e385df01ae21446f985dd04120b8c30f849903c2155c816418d804a464c00c8017002a00a4012919300aa27fc2e382bd004a464c00680c106ee00d402a89ff0b8e0f7c57c8019002e005449a802b1d661774428861f09321bbc37182e30aae117c8164035804a464c02a89ff0b8e0f7c00680c115f2006400b8015006a33b40c689af199225841c08029078e41a42ef8f21018e0e548108120831b005c00c801508aa26ac012919300aa27fc2e383df001a030457c8935068e0ddc2ef85dd031a2584222835b064e2df40c880ad10a22c3c24c815715d219cc8198270831b2be400680c106ee00948c9805513fe171c2ef83df0742089422e845b02be061c0c682af0b510636012919300aa27fc2e38af90bba0034060837707be006400b8015126a00ac257818d187a235447788dd1e8e364424a8bfc895f00948c9805513fe171c00c8017002a24d42c386731e8e09c447a8b29118a12d44be42258742089457c8025232601544ff85c7001a03041bb85df02ca17741ef8019002e005449a802b08be12d40c6897d0ce62ca41384225801a0f64060418d8b8e177425785570c4a3d1c057818d11e623c445e8ae517fa08941a7445f8bbe05942ee8935005630f40148f0b162a21440f38499160d1156012919300aa27fc2e3800d01822be400c8017002a24d401589030bba44643178b6910b6217c66482b90ac630f446a88ef128a3d1c24a858717fa14d43c0885087bf00948c9805513fe00340608af90032005c00a89350056100422a8c5d0b8e190c4c691190c5e216c2ee83c507be33242b183bd187a1024205812d11ba3f4c2c38e1e88ab00340608025232610048198af900aa09c44ff863d08be115435a867121a6206a22fc025232601544ff85c7001a030422f8cc906ee10048198af904e218f42ef8019002e00540148935005637cc4298bde88bf00342008ced00c20da438942bd82ae2c3c4284289916a055a0b6c565187a0adc22f4025801a2d440608019002e00546768061176a220458689ae8047029c0ab400d8032005c00a800d06e6008c4d7400d804640ac15e800d078a4dba006c2bd001a00945989192801b00948c980170032005401d80610fb6003426687dd02ae206c3b38740801b2bdc13880252326008c815831f1b521f6c00c8015002e05b4144896112be415c01d8935006a00ac0308a070802206c18b89890f0a055c0068c5d0fce09e46d688dd03ea0cf41f18c3d0aaa452a3c2d0010f092d4633890a685130c7c82b8019002e005449a802b15ea395c20b8c2d16fa1f6c6d48b7715ca029c478890902ae062459f82270762355c1558288857b008c815831f002a005c00c803519da018479082bd072e0f1419e833f03ea) (ReplayFast.packedGroup 6 0x10c42128a4d180e28e207bca1d039e03dc09083fd96be352a090ca1d039e03dc31d8a4b024212242128c2f1471048650e81cf16520ff400a85b701ee017409084010862119c5268bc5246904861e28a4b143a073c090848c87fb287407b81cf085e2cc4244848d14960f14090c2c3240e44a207bc1cf16522db45b48015085e03dc244848d05862eac3098d89024205e48af83fc9757073c7f8916696d3073c5b44b6d839e2ca4598801516d316dc30786e096bf0fcc7794b5190ee119c2854b31839e10bc2f686630b7a393c36e4b29861e477a349cbd7194e1a4a592c1cf163b184c370495792ae1cf2587c8a910ed1a4e3498014960732546568d3100292be62838fe28d2b1a4c34a801483e71d9c11d81f315ef0da439f81010e2507ce57b8af907222a2411d87670e861cfc8f6921d1a9e29dc1b581f295f308ec3b38c571ab12bde3b3823b09d61d0a412c3952361208e41288230dc2066c36b4ad78fe61fd400a49bfa0de26fa29dc5e70682009c1a2832507b640321bec37d04061d3c37188b70e0e179c1a085630966213c29d4a078332065c1b4422d8dc61ba4116402181260082258c8b909622c2a3d1c79d0b3a1e822b6c79d0f4615b42a649cb834e00524d7c391173926ae21b90928897024c04a844a93532a5469a8ab8889b0f041dd819f0899264621f843d00292626351801485830ef4160817100dd0dc618f837092ff3a9458e803a92fb0a741e049699de21eec8ed924d0f361e7400a91ef214a2c74957817b1d0d25963f4841910fd258e4558b0292c31bb4738418d886a10cc0c6495f88d245f249ac4eb10d317ac346883d8be225fc2f548298c0628c240ac9650bd51fee3b087c1a4ca48123dfc85d15491ed621483ba8f0b200c36ac80500291b4621480148d9301bc334831125b1156e39f91ed1029072e2fa85ef09ca1852047c1a71a5d022e3b3831704ed00ee045803a811b23dc0de403b811e023400a403980722acc01d87a50f7a2b44435885a8383216c568403b8fde1d9c01d883f00721e6c77d8e6a80771e0453187670fde070445387bd15121e743cd8a031fb61cf48fa8219046a129401d8015039601b44f5814710d20c7c1bb8cb70779072e3b381c10f7a1fbc3ce879b1fb61cf411a8a0323ea00540e582190f02298c4538a8906ee01bc5738d3f14ed072e252803b00d601a409d90a313d619848688dbf0c6507065688039115e07043d2876715661e043f78a031fb61cf411a8d61154e072c2ad8c691395072e5598d61154e00548d78cd51d0107063b3831701fa00e43f788430e7a164c77d85c081fb1fbc3df88430ace1e6a01cc7670fde070401c80fd0f7e16f442140fd8382229401c8ad10ece280c0e587a519aa22943b380391406072c3d287c11b761fbc39e86c9002a4c3c07e46c98f0a03f409f863683971fbc42186d10d8a16dc00a92bd105103f656890e1154d00e645588a5107a20cc01c86c90daa0c343b387ef0f3647d400a81970bdd00e618683130fde072c03780391b6e005201cc7ef0ece1cfc18987ef039647bc553806f061a0bec3c08a6315120ddc56882351c4a1e6c53b856b0a8200e40a380fd0bee3b9436c40fd807203f406280c71205072e18987670fde01ac0e587fb0f35072e18680151baa01ac3b3882883831e0453187670fde1ed417d831706260c345448377125e01bc0e08015089a16dc41f87a50f7a2b447128a77126a072c93286dc8397072c8be9221077924d666a8ad083831fbc3b381c10e7d24be3df85bd107d07063da8317061a0c4c3b387ef046a07043de8d4b0f3a1e6c41f887713d6159c8a841c195122b4449787a51b7620d40e089910c763b9436e492f8fde1e6c41f85670ff51ed63b387ef1082365c42385b7140600543da87c10fde1e8c3fdc7850afd1ed63b387ef108e16dc42087a51b7616fc3dd8abd0f7a280c00a8a990f82365c3c08a630e7e07045688219046a27ac3da813d15120ddc3fd8c20903713ac25347fb909a21741a783c51ff91ed6048829f0f67454c214848a8f0b41bc851478184761d9c7ed47138ff61fe400a46819dca17d2317c3931a120d8a2f6c8a916ae1222271c4e31c1d156e04a92d724ca1d9c12245579146414a266c6a10d46139494f8014895f4ccc995431b85760c6a22fc7f71df50f7e44f868f11290de63d98a7e86ab184c0238b24865707b4122431d808e39d407d8c9f033632d2170caed125608ec56b8b2d03460d92012d1d10d461a8401242d3805e00c462d89b4854f21f4170888085130e5c5b64271802a1a4c64741579f664dbc52840c188860052010c0950899006625c8a24802f1a3c1534015802e006400a8021014f008c8c980c102ae1fdc05342218ca6086e3d6885a83ef0d0419e816505724212011cb310fb6008c060c019002e00546768061004a26bc58682888057156c2ee4029807e0f5a012c0251e560634060838b0ea62be40149193002e006400a803b126a00ac6768223081a086c1aa9041109a213c1958bb5044a21fc397867103221fa457288d70be622e447684d3092603ac4be860d04e217747b582ff1d21063600b8019002a0b4c4b080251e560e14676806103ee47e40c641f7804a3cac3a980150032005c0fb89ab070a33b4030840104420c7c92b42d3804a3cac3a980150032005c0fb89ab070a))) (q (q (ReplayFast.packedGroup 6 0x334a37ec6fd206934be200892a9a57293c53287991e1534a65278689014d349e0fe8cad1fd5348e2e392f49a1b073c1c9848c9a0f29c4539889b0d1e01545348bed19f234cc5a58a6e98eb430c51040c983ea03225f7c58f05aa2372598cb3514d1003618b85bf0ee22c2442487bd0f9a1f545c08bef12c607342d1899309160bdc00646b7a232088461e86b7209a21fa341c753049a27c44dc8a6d1a361b8c7e788b70e0e2b942b1837d19da12cc06b868292373d0463a891a93bf103c43f4443814e293c04486951126223c22187fd21b50d2633885e913bd0af634d90da837342dc0dc42638cf642dc35a40a7814e29ac5278263057a0d24436c1050bf6192c42b8855102e03542ef884f18ae178c42d8c450b2e12a46bb4349857a17ec325885710aa03543b185df09324c241ac42bd8c96215c42a834914ca0af4317c76309310af6510864b069229945988a771a8a216c3d2914101f61004216862f16c20af43ed90151bbe29a224cc2c7210d098e51c8385014e098c52742b19112240a131ca6b0bf6215c51c864b13e226e41a48a6504c6213c2e38e0b1b5a29a43d282b11442035462285e30ac63a32158c05514ee0e4c6a280fb0c5e0d943ed8e5f214240540f8879c84c717ec3258b150bbe177460e85630c96177405189f11372217c60e83e3066630f446c885112da126443640a794d6293c53a885314da17ec0538a391a361d641c28cad1c6e028c1c2875919da27c44dc844b0972181c06a82630e0a1ba41588ff684c712cc25c8ced195a27c44dc82631fd64032131c2b905660cf468182628c0f0e147a58341068a403442682b9204d112e1c287591d421c1c8fe8e7b05723d0a053ca7314ea29ac4298a6d014e29dc02a889914d218f42258d351a0d112e04490ab072210c45eb87fd06c6069400640a794e629d4535885314da27c44dc844b102e0e045328317233629bc7188a690b2e029c8a0444b94ea29ac539885314da27c44dc844b0722229c18b919b14de38c45348597014e45041b18487091a04041fa81d2814f229c200842d085e2cfc0538a710f7a3762225ca7514d6214c5368a650c0e29ac43c85fb10a629b468384b90bba32cc31d863d144229a41ca80fb22820d942258ee09a0f29941268a6b13e226e4533837f144233fe1ca86110639181e539884b109e3acc3038cad190e31143a58a671442250453746078b96213c12685fb13e226e410281fd131e3bdc744891f187a19242f1833b2476181c8a084011fe6116a678c33510a133b619280cf068132b6425884f021109c644d8271195a335634a88928563406c80682b104c512c62eb87050e0607f42584cd38c1a21a25baceb516e92b8e02a8ae2999f21e4737473b868e1cea662c1a11989332e29b912096e317fc5b84cc98ea632aa165c2cb15a90bae17593448bfb051c93b41b38bfa06ca0a6c7ef1c210506400879a8077050401d413b827600ea0a3c147007503fe07f803a81b3036401d40db829a00ea00ec01d01b5037600e80dc82a300740a84153803a054a00dc01b02a1040e00d8102997b292c6788a969973289c4c68a32996f1d3453d4cb5a6122632659c6031efd3286105827504ee1dbc0254bc38d1e22ca5cec63d1e292dc62e38f90845f0f1c1174b59a2c6362256ec04715b926fe0e68faa9347499c56848df8b8e29ea17cc29b05f109c6656844304e11f0e3258c0c897f4a4425f417b8f861eec0bd87a524b22b323e4cb71167a00ea34ed207137d050e0a1803a899f17bc2fa860d09dd05ee267817b1db21e9442e8145078a1e9434e81a719aa435c4bd80148d3b0f141de44cf8f861eec566417b9db205140bd897d02fa18ca0bdced9028a2d643e387c312fe133c01d805d02f64862267c97f0a9218e40b8814d00de14e401d44bf802a200c05443e18c1a2f0a08ac84f1345030e1908a73063e297c0ca889d159e22a4212907113760fb4429886710ca2e741b080c3033a3614176801500760f84150806d00d20aec0a88485241a35a47068119022a133c25f8e2687c3132434e4195884a41c44dd83ed1a4a121c24488df06360aec0378b9d167a030c01d82a1032a1f241f084c8993f468c8e74883883a36a44414c8f87c636bc42e468981f61a221afd18d085e1d0c3e0835f22f531be0d3921c98d32aac7628ab298cf06d435c4c6589d61cf2571c43b04d622442d18ae3102644fc1788ff507860fc406181508bf31a3c44740198bf230342ee801914550afe18a82bf132531860cc913498bb1a8479f480998ba2ab2403c8071012005262eca2f1d162a825a1c2351685315e5348e8b1441302e6808c0a8d5f287425c86ae8d9f1b3c1fe4c558cc62d5a625c30f1bed305e0d2915a97f7171c54f4bf38126024440c4beda04a260404480c097cf0c8451c4bdf94f6101c53440c5818a00ea4c0c9810d2a434a5ecc891034e223a5d7c43509152eae0b883bc92970bd41738840907b168c41e42878b0e0a1c48c894b010619fc79b4b6d912610d400a4b69839e22ac2474b5f81224392349c0890d2511f61878433091903de07b8387143a38b4715847d14723b4c598c4311cc911f61c38a1d1c5a38ac1b590be8583210c23e883e824315e402e82c081ef0e1c50e8e2d1c560dac07b88ab0242398a07bca1d039e03dc090848d09120b0c8b083610243) (ReplayFast.packedGroup 6 0x29c527806714ce17fc1b9885b0f4a05ec510885f07c62c546998c050d0626e42e385c914d2015453b9037209208f42af822114e629c41498a6b0d763b2450d42938d0a183c5c185eb01f20a4c25291f1093d08f602a8a7714421a0c0338a670bfe27c44dc88d51c7622f453581d90d0a183c5c185eb22ee127a0bdc68300ce299c2ff89f1137203541b885e31206177c0fa84a9096a29a438f8e8d0ee9029e079885514ea1a0c0338a670bfe27c44dc8b1510b61e940538a21102e03542ef85e31206213c2e484a9096a29a462281f51e3620f2053c347014e29d40798c0514ca183c34440f390aa29d431d931f0c8629a407980d51442019c87686852186183c3198b8321fa17ac0ce83fb0b32436c958932502f6201496040f394ea190c534805514ee194c325931f0c762154341806713e226e4079823d149e34cc39b8373216a0f8c98488d5118a2c2c48288fd10da0d0481b904915ca15f487686850c6612644a68cfd039e183c03586db0db222ac2e1449980ce309c29681f50dee299c2ff8b830c1e28845f08a39040e1d6c0f081dd0e3e1e3c0bd8a70847b03cc53a864314d2015453b86530c964c7c31d88550d06019c53385ff13e22bcc42e8a6507c6231447e886d047a28e45f08c74847b015453b806714ce0e443ad849914de1d4411e836106c62cf410c823718e629c40bd930f09923aa486d486da16e06f211ec05514ee100411e8b3f261e29c2079ca750c8629a442a806714ce17fc3d2885901e6172c19285e106860cfc25481f5070a20f638f877594721d6e3b1859681e729d442c87370f4a4c7c42a868300ce299c2ff89f1137203cc53882a314e61d6c19f884f0646178425588bc8eb70e141c08817147229943b688ab062e073c6a28dd91f0e436a079c7a514ea190c534863b09922164329931f0d06019c53389f113721d6c25585d30e6e1dd407988d5117a0c8c42881e1068503ce3d282a5056e1a74539834515ae47c41b5879d01e642b41b147758d0627c44dc8a21102e48ec681816c8eb7019c53385ff17a61784510884f21860cfc1b98a4e8d071a0c536885319be29d239bca4f1a664982341c06714ce17fc25c87370d06029a39bc0d706e60c7c87b85e28d07019c53384b901ae17fc52785e10bc6171c0b48a6906b231d22e2c373063e40da257c7e71699114e1c98b6886f71fbc7ed826d13d509263b383172176210c4558e6a847b10b421790da841328e43c08a4e80cf019c1048a6f0eca29ca104c2091472019c3b88a728413019c390859714d20e141bd8347014e08f43b5824914ee26841048683088719fc89b420980ce1d241c2823d0ed629b445b86e3049a346c38385630e42165c534837b068e029c1248a771342262c4f889b9088607dc4278323064a12cc45e8209129219fc66e88810a6a189a221c067047a1dac38c423d86f60d1c0538067049a1c842cb8a690eea214c11e8a7514ca190c2e38ca31442184c344437b80ce29cc1c28749149e34cc58c822318b6063c12689b90ed629b468d86e32292479c6a3833d131609742c684530e210af62df901f001b21c40064249913e110a033c37b14de13c44f889b9107a29dc0338a6b014e0d1c1b9824908a20af4536874b1a661b8c6d38bb910a2349c2e4914d1dee3d2439742bd814e0d1c53589f11372214c28b8d3314ea4c7c60e886d162a337c42f8da71d920f8c15e841d1c76286c61d42bd9c7a21fa124c06714ca09244298a75263e3012124c37b14de20f403380a7068e1e645328a6b09e229b4124861114420d1c4f889b91a664a541bf424986f629bc41e8a7700ce029c5328a6b14da30fc538908114d20d1c3cc8373176e1f6c3f38a7304921ef4699879d0e6e3c2c6209295130608640708a39095e17bc17282bc849327c44dc8a750eb6447c6d3891a80cf0dec537883d14ee183403383470b8a1e646a986710491171653988ab00ce0dcc1bd8a6f107a29dc2e2860d0b7e2bc42f788c70dbe038451081ab1f812bc6338868d0d22337486d908d14e122260e788ab0511171603383470c1a0dec5378a6d0dc634cc38c8a751f462cc2033c60d00ce0dac694881680cf293c306837b14de27c44dc80670d1228842e28a6d0dc61d2c4448a751f4622a453480d50c06171c65188510c76191419280ab07061e9483b83449113293c2e2871990ae21522e2c60d00ce1a24510885314ea180c06a890314d217143428b8309c2137408092b121b64234539468987261a22033ca730b7e0dec537883d14ee299403386710d0a1a449518a6915ae08f4286c8551ac6403a11ec853213629d2033c60d06f629bc41e8a7718be17ac2f78e7509a213740808a2101fe436c11e87190e961d4c5368a3910a6082c1868a7504f21434033471998f229c498b8ad703ea4b043d28719166e29b241ec83d11121a3c2f585ef19ee226c53a88a300aa32d4534488980aa29a4578851714d6171c53a863f13e226e444485de95e3029c1a38a6b13e226e442b88531a6629b428b83730e96171c31e85dd0bbe2c545a084bb01ae02ac8a48e7a907b015453485f70c1a1844535883d144100960c68025112520f631e8c1286f7334c535883d0c220dec53b805518ad20f65c984e5107a2bc21bdccd3172613943a182190fb618440538a2106f621f43388d318396038462d4cd389ca)) (q (ReplayFast.packedGroup 6 0x191e34e86471b221c6234ec5b7012622ac0b381f507a60e844f1885f0f4a18ec6ec883f062a168c2ce85a10e32258c38f806f0986191c31a8be5264a17d2323c3d310ae0c848348cb88ab3194c7ae4527839e0d0c5b44023862e1574246883d038e2cc4011804b22e90d0e2db8dd9108e376c02e852682cf0c841e9834303d2278c42f856502ce1c6437b86470ab223147bc88f510a21e0c1d483af031602bc48d455986420f4c42f89e31e7a472432584010f5e0a9438c85591a2e04bc42b8385187203dc3b68b3b184628d45148a2f1972288c778908d0d3a008a611c40122812cee1c280f706e6295c528888925dd25be18b88ab1a19191e19083d30686175442f455987a6345c1c38a3106e6297c61c8a8506420d0c42b885f018e3a0c99d44df87a6217c32389e30aca07a41908dd509bd04be1e98055025e156248dc98d026d21867e18d708ab3263455144df8df62142097cde500aa07a41e9832113c6217c3d28565025e15643d7871910c20cfc03c82a300b625bc26f891b131a271248dc3210baa033c7ad44df8f5e15942ea84de90c3227c1b5838501ee0c5c3b6891b10821ffc00a84351fc904be097886107a6217c4f185651bca227c0f48321070230e4428833f00f2315c7a181e111aa3de45a086f10f061c641d483af0802100c05788bd13a226d43fb875f194904be43083d310be278c2b287a51bca227c02a81e9064226f453d8851167604bc541879d0502350c61183a89a870c846f2889f13c6218459d88510d2a350c448412f8de61ebc0974d438f4a10046b892390f062a0a59dc7f10fee35cc541486187a6217c02a8857196e0f4c42f8321070241f241ec48723d205d22acc5590e311a4e7ee84331079156637b8de5113e01540f483d31b8e1a4c6a18aa114ba21841b985c71d6a4dbc59d8a2f056e073c7bc8db70ab2177430f92470ce22f526fec76d217537ee3b68317072209fa6f2c0551bbf0f4c8b8412f9ce61e0c0974dd58c3617340ee8f98825f04bc1d746fb856e461c37d4dc7994e2b5c63b883c934b1d9c85d4917870a0dcc1c389e913da279418b84311a1907a6617864313fa192c50083d3064241a44f281e90baa26920f4c91706420f4c321906913ca27f43258a0103d2033c4d2c33f06e6430c4f641e9864221444f1807300e2013c4d288f3122a04dc0f48f98934b0c8442889e9134a01441e989050df6345c61c837313ea27b46ea88bd0dde3fac6e34dd58dce1bb46e3ca050c5e282237dc6fb1f7d245e32188bf13c601cc038804f07a60c841c2804d067e35c491480cf0baa04dc42888f5122e07a224bc4971d0936de2b1856110c136ce18788ab039e2da4246805d232d36be2fd8b150bba028c8064d9d870a29326c8c75f0b2d0cce19981148a373bc48ed8015085236fc28d4d5d870a2c543ac82031fde216c6568d5d0df136363b385969b0f25340e54d7781c2072a6b5c49f0189358e6df81a8973b19dc5ce432d8dd20cb26aec84f064640342ee4d5581f60da412180151a9f183c6094af18f5a2bc26a1c643154113162dc84c50a5535060e387b28f4f1e743d0859d0a990bce1dd87a7089a0bcc39f4d3d877610e421b80149a5722446ce888e935318f44d44d2994f618fc54344d9927e136268dc7ef0f39340e259870698df1bdc70c874b00722b1262bc3e31ee63fda3c6c44311ba41343c64bf78ed22e6a5e7d2511c5e210a3fdc4e50ec21d0c4ab821903e22f3c3fd8f7b0bea253408181a317ee117c429917897ef3b4c1e18d2a8ff72f3c3b0874312ae07c45fb898924ca1fec3e08c6f0d22068476983c318ae29aa5e7cbcf0c22340a685cbcf0c221394681c6a90ec203e42f585a3234933de34a90cf0029083e107827899c3191c46a4c6181263182669c2f7253910f6448888f087a1a525b3d1bb17b22d9c00a4ca59b6212c2642c0d5144d31d66d388d28563190c1584c2b85f62112609c69118552f1e39782df0e552ebe20891d682cb05946854b838c22011c9988ca5038639d4713801493131a844c44b3191560c5c4f54af18f5e337459f8fe718f127ae2df8f38923716dc13948c7913e34e441ec695111d20ae3ab8504904f071c455882b0b7a1eca3a0c31f20911a066428c6501fe1d04121868090334bcc9b44273914209ca3e0c69b0d2e00523bac8411bb220623adc8ab0e2643ac3898015061e2102194c32919c11cde1ca86828e1717c42f580f90f811a262b885c0806f13ac27680368d0703ec5e345858c263fc22aec42d085e0052264c31500dd12c634a8894895b1d942da883e893322843fb84ac852719d466d415182a2067400d4151a64a06740a8423d89da17aa104c1c7175d05ee7a793730d29029e5d387e71e01019e4f889b900ce299c2ff8683014e214c5368757097203cc2ee8cb30bc2033c02c817b137227c40338a670bfe1a0c053885314da1d5c25c80f30bba32cc2f080cf00b2215c102880f190e1c2c53886e3057229bc539844b133208220bdcc3d2036161202cc0590aca15742588ea1104d03ce25c87570bfe212c3838c21040608140fe8e89119230f42b2855f0bc6141406a8040814f29d4341806714ce17fc4f889b910aa03cc0538a4f1a660dcc58a885f10b60f8c3d2817b047a23442ee885111aa12ac47588bd03ce0d3c1a9818f01d508f653a885501e6) (ReplayFast.packedGroup 6 0x1cc0288075009e014c0978e790ea6027c04d809d04c2086411189ed053e279415489f508c2100417e836885530b24038807300a201d40278053025e39e422c87dd141a1f6c04f809b0ea628441548a1504c2088c4f68219049a3e7c00187bb13e210947118d5b0f3646841b480ff0536151c00a42fd81c24b2214fc07100e6014403a804f00a604bc73c809f01361d4c1548a1504c2088c4f6809d05fa11844fa8393217e0a7a17ec07100e6014403a804f00a604bc73c809f01361d4c1548a1504c2088c4f6821908020bf222cc2c900e201cc0288075009e014c0978e790ea60aa450a887f0802027c04d8261044627b410c82fd13ca180c22c42fda38a0bf222cc07100e6014403a804f00a604bc73c809f01361d4c130822313da086404e811101c20da2164c07100e6014403a804f00a604bc73c8753049a0b2450a845913ea0e2c4298f9e88b30e141648a15143222fc22c8a010c7a17ec038807300a201d40278053025e39e43a9809f0136027405082610d66088c3388cd913d911661648a151422286444c807100e6014403a804f00a604bc73c8753049a2fb44298e2b1f3d0b265088a1900e201cc0288075009e014c0978e790ea6027c04d838500060b2413089f113da086421d8369058227d44508c1720d90ffe31e86ba87a719d496743af81aa0dbe3008be085fb0b044fa42c980e201cc0288075009e014c0978e79013e026c1b7927a85830f7478f429f83d227c209bc63b10ed04be028807500a601cc0278071026e471c1c282c1142a284491f8a0503d227c4097875d13f2139470787db0e261fdc50c887f10fa1004338829f1d3e27f214fc6710cea3dec500412f94221d7c04f809b04c208643a184d1025e0a7a054c71d01510b061c282a980a201d40298073009e01c4429919d04061d64771429f89ca27e212dc5fb042f192c17e41379422085c1548137049a1fbc164825b058228143dd871f202e15fc928879b15be07c42b48af92146210c5e7851b062a0a7a160c24d0dee1d641c28f9e84b70b2410b8137049a01d4039807100a6013c028825b0fde1eec38f857f15be2be41608bce85930144029807100e601d4027833904b7467416482190406027c04d838504b50b2609b8fda842f09344e383af042e0b2468d8a10875f09344e38a1106731eec68d42a99d9a284409b824d0eb209b445389f5071604dc04f809b04c208647ed426d8fde1ef43ce879b108220fc13682e50b22159c18c801516ae01bc43b817116360dea09bc749026e4aea0c5c4b90a09059e04f809d080611620aec101231504de3af8a10825f17fc04d80a10a0504966378ace8177071c3698ad7246901f62fd8ab280ef000c53b4023862201ba001c12f00ee000c6ce8eb5004501e646c896d187a07e474480cf10a2144478d4023825e01dc00183d30642367419f8167149a07e4747895313c207a44f1885f0aca3de40678558800704bc03b824d00f2000c03e93151079000e03c824d025e01dc0b381e907a60c845598b4f13c6217c15b8565118a1bec47a88510046000c00381dd25fd01f60978077159e0c5c03c816703d20c8445580bb06d60e1c92f8a3512de157420085271ae248a46c681dd05522a9c099807c817704bc03b83d306420cfc05d812f00ee2b3c09b8abd0eda0f4c0b381f506420cfc06388ab062e073c1cb88890a4e09dc05281a30c1e049209bc12f00ee0f4c0b381f5159e0c8419f8137015e22ac18b807903d208140fe807d02ba28d41cb88890a4e09dc200855d04320d3c531415d86420f4c600413787a60c8419f812f00ee2b3c1d58401111202ee06a8a3480fb09344f087491b1a1db43b88767154e2af454c8ac5116a258425b8b0080f304bc03b8acf07a60c8442f8f7702ba01e455983ab070e4c5492f840112de28d203bc07707a6000442f8e2d0f06246a03bc3d30002217c190824d00ee057403c83ab06d60e1c56a83810802398c51140778002278c1e9885f0aca059c15b81e90642231437d88f510a2008c20d8407137a137c00180072549008e1e9885f02ce35c491481dd0c36000a000c02308a20f4c190885f06720004328815d00f20eac1b584011cc62cea000c9e307a6217c2b28167056e07a419088c511aa236447a890512321c04002824d0df6214400084df0006001c0ee83a9075e106c09b400382ce278c15b83d310be15940f488d91232235448288c511ea0c841038c6d261602ec09b807d03162182000c00100ee000c4e48207169e31b41ff470182ce278c1e9885f0aca0adc0f488c511ea30f419c8023064222ac0e787830df620f442880f7051210046b8922903ba02ec30d813700ee3a2219cc3d30046059c19089d9171e137c5518f09155e337c41e833921864baa011c3d30642008c34ed0691461008e0118ddf004600141e9885f13c61e940b381f51b1a1c0438f84a90d391c061e9802310be278c0b391ff0e021a763258bd31451191e3ee878880471a7432383d310ae0e8442f87830046246e03c883c804722ac1b592ef004603da41ec32103d2059c1e9885f13c6159437d907d10a11e0e0b389e3056e0f4c42f856503d20c843c1469d82ce07a41e9832113c6217c2b282b70d3a1e0e4a9804d070a01e47dc8f788d3b43344d68a1d09be363451344df82ce278c15b83d310be15940f484df19c1)))) (q (q (q (ReplayFast.packedGroup 6 0x14c038807300ea013c10b919d013e1d5c4fc8a110b7e028409789e90e96282411a82390e9207a4452800d13ea06fc41f87bd0fa636d40b382011a560bca100c05100a601c40398075009e085c8ce809f1422229409789e90eae27e400689f5014208640f489ed053e11f20b3c1e913da0a7c1e2915102cd06fe028805300e201cc03a804f042e467404f8a110e9628243fb84de82cf059c4f8409f8142086414f81e913da0ffc09789e91422028410c829f00a2014c038807300ea013c10b919d037e471c04f8c7314121d9c11a8239040227d418b84b703d227b41608a15114e0fb424383970592316c4fc80e117820eec15e81cb002a0afc15042c1842e1c6204fca11037e12dc50c855913ea0b0420085650fee027a2b2c0a1053e3c7c1e281e90a460eea2acca1900a2014c038807300ea013c10b919d014208644508499085639e464e91e6896f0144029807100e601d40278217233a471c37280a1043207a44f6829f13e20c9c39a88510b8e22fa0dfca11053e0144029807100e601d40278217233a028410c81e913da06fc73c91e70fb612dc4fa855913e21cd45be8a19080222844484559853e028410c81e913da0ffc028805300e201cc03a804f042e46740508219037e39e48f387db03d2388c657824a896f0a7c0508219037e07a429189ed1a7e3c7c160865713e106fe50887ef037e27d4100809f143106fe050821903d227b414f81bf13e21cd45be8a19080222845b141bf825e27a43b3831701fa15fc3f780a1046a08e4926915300de31948bf803b085206fc7548d62813f028409789e9047208640f489ed053e027c04e84b7080211845be89f5085627c225bc0a1237e225a10bc217142111f669f89f087ff10048fd425b9a32217210bc25b025e27a43b680a1043207a44f6829f0136027410b89f5062e22ac5d183ff0e6a27c48a992d90ac90ffe12d812f13d2085c4fa88ab062e286445f820910a627e450a85ff120626341e292d901aa279210bc0a1043207a44f6829f1a7e080410b425b9402214c12d8a14859317fc23e40a1896e2794050855914020ffc4fc81e913da04bc4f485ff08fa281472387db1422427c164887f143112de1ff89f9053e026c04e860b12b902861ff89f90bfe0282164c401025e27a444489f5081a100c10bca190c0227c2050c07100e6014403a804f00a639e42ac8a0103d227b450884b70592286430089f101421004201821713e902860f489ed0ab2280450882c9143218044f883270d1e0ffc4fc87510142026c14f850309a2347c1a842c994221564500812f13d201d4039807100a6013c028820113ea22ac10b8401167e283443f87db21761eec164919c842f0a7c04d8559140204bc4f4809d1112085a25bc07100e6014403a804f00a628441ff89f9025e27a43b684b68ab30ffc4fc860505922814050809d0d76192c4298a1485930ffc16444df84022862104c7710b7e34dc34a8b0916620c5c3fe8015038e082402e86dc87ff15644fa84df1402080445f809d014217ec1ff420183d227b414f820089bf27d40f489ed053e137c50c8201881a080226fc9f5142215e450a829f09be2602300c89f118e34e43fe8cf68af307a44f6829f013e02742308e25080210344f88a19113e34e466a45598ab228422b2c9e50c0625722acc12f13d20bf44f2860313ca0a7c04d809d12b90bf618b82fc801b0034598450d8fa62d5a17ec39718910b0614f8200855300ec03741e9853e027c04e81e913ea0aa42308401058204bc4f4809b013a0d841b483950a210b06508807100e6014403a804f00a604bc4f4823b1cf208640f489f5053e0aa41608a1505fa22945f68853143246743a591e718e61f6c50682c90ee216fc28642a985520bf40f489f5053e04bc4f480fb1a9e3e3434680152116137e200820085fb07a409789e914020bf42fb86090c0a27944fc839506390bf60f489f5053e04bc4f4809f0136027423084012282085a0f4c12f13d20e440f48a1505fa137c09789e9053e026c04e836322821446070933e89bf07a450a84df05fb109421889f1000228620f4c85305fa07a426fc12f13d2450415441e985fa07a4500855d142216dc34685f71e9e0aa217ec05100a601c40398075009e46740f48a0105fa10944f88003142a22a409789e90722284418b84df0fa62e045ab8de089bf04bc4f48b3105910bf614f8a11025e27a404d809d12de085e4ae89e483d307a450a8a11013a028410b89e509be0bf435c4217853e026c04e860912b907a609789e907220a7c04d809d1422085c4f2860903d227c408884251eb1085e17e8216896f467423ec09b014212e441542a98c06279214fc2a914220a7c500838713ca0dcc4f684b7142a11f426fc07500e601c4029804f0142014433880fb1cea214c2fa8611233a134468989f8896f0dcc4f6838713ca0a7c500836b217e192c61789f088fb391417ec12f13d2181417e877113f10bf609789e90c0a2e0c4fc429f85fa0a7a22cc5bd115611f421a8695002a1b742bc827285fb0bf41c389e487571db45d142fd94220dac1c089f5025e27a403a807300e2014c0278051062e22ac4448b69122e1004212855d078a28644f8852706421db43b38d8d233a39e44fe86e31c7e0eac30e8880859327e43ab8f0485530e044fa429f86e627b2097c38500e2) (ReplayFast.packedGroup 6 0x13c0008f1a86fb0004027837c8d3f0004027869e8a77013c000853a89eb000402784f4922f013c000931292070004027900c8707013c000838282db013c0b641f7809e07da014c001009e00a2473c001009e3bd2470c04f000237ca151c04f054523760008e4091b3013c73d48d7809e000485a400f809e000400744ff809e13fa055c04f000202aa1bfc001009e0dfa388c0010e210966027800104b10f5e027800107ad2046027800110212356027800112ed058e027800102c5234e000901a918b0004027904c918300040278e9a917f013c8a648bd8002013c6c548b9809e000471846278002013c31345cd8002173245ac00117f9223e0278be290c300047f9483d8002013c4c7410b809e0004085482b809e27ea412c04f1ee91f160278fe68f07000477b470b80023a22380c04f1d211b560278f168da7013c0008e528baf00042eb46b9809e00045ba46b3809e000457f46578002013c761461b809e000476b458f8002013c79d45858002013c746457f8002013c71d45798002286a2b2c001009e3bf22acc001009e38f22a0c0011181148600088b88a37000445e451380022c1a288c001009e2b92281c001009e238226fc04f0002237225fc001009e239a25bc001009e235a041c001009e020a248c04f118911f602788d880b7013c02d43ff809e235218ec04f16150c6e0278c3c85c3013c3e242d3800222d2165c04f0002234a164c04f15d10b1e9628e7714850b06422919706310af63b8852085571da425f429fa1be1b52104c5c71c6500b64508c5d005902d60278001064e2bd466d84171cae412481b858f1c7a020c05c80b5123221446ab83b105563c3a0f4c2e5063506fe00082a7160906263218aa282cf007c86e415b87520ec40ad81888143171c64040718c26073c7f885bf1e9e36cc019c68d0d220052018c4e512ad00be0e78584805b124400a4001841200044d8807113c202844e88031005e00b439b89bd02ce26d2016c0a113a200044d88201138200b44e6839705c207a2016c5ff005a00cc0df41298ece08ec0d882c7104a1c4a000c001135a0e1414f400180021d744e089d9014225044e84001870a04a44da8fa7053e26b400089bd10a6277482c909b1392430c4e24001a18a26e403889e10002214c4ee429f805a00bc3018fbc80e301c44d880a113a20e1444382d280e301c44e48055138a18f42e380a113a2328c4d6873703d326d41b982d280e302844e8802d00661a3c7bd89c10bfe01c43a487631e062732038c0a113a21a3c7bd89c100e226b41c381e880e3183c038880d20e907a62ff81e8846b0e1c7de42018ed21394308870a837f1d5c781412f9122223c91c8988814304bc05089e113b208044d68235037e0b4c5eb8239811226220dfc1bf070a26c20dfc12f037e0dcc4da41bf81f606fc5eb4235937a0e0410089ad13b202844f0812f006200cc11a8d47139a04a44da823913621d4c67486eb1606275211cc9c9025e00b4019876d19fe27043a8860519d2140c37585a726ee2752094c031025108d64de8201135a276405089e1025e00c40178f830c0226d44dc8403223506fe4f78988814302844da8373006202844da8129805e316a050c1bf0412085c4e48129080202848a089b0842f1a347c64129825227043a88031006631e44ea8b9f16c227644e68ef1138902860508385042d06fe0df8235136106fe09489c10ea202840978031005a00cc2818b7f173e1cc42d389d913aa27343ed87bb0eda20fa094c0a1041203ec30882bd07c204a410b81bf1362273456e81c5002a3e3414f867104710afe1ca8bc8857b08243088adb09c208d44d883952282157418e42358142082410b836b0716398c2ae89bc814302842fd89c88143082411a80fb025e0f840508015038a1a445ea89d8814308242fb80a1046a0a7c11c86711ce90a7e3a4875313b24cc44d84239825e00c4639887d13aa1f6c4ec85bf0ed63fea11ac5ff138102860188033014104a61b580fb025e0f8411a81c50d2204a436f85130be508d607d812f002a08d416591c505ce343211ac55d070226f210bc753025e00c4016803304c22dfc5cf873105f627644ea89cd0fb61eec42088450ed627042d38502841326b4100c603070e07a6016802f1f7906fe01880331a8d059e206911a825f04bc4f08055138a00c40198167137a351c4e68853213627720b3c12f13c222844ec412f90f200c40198b7f13aa27640b3874b139a214c4ee8003137206fc4de88af07ba04bc4c68733138a1f6c3428968837f013c4ee8cdf139a27644ea88ab139217ec3258c1d10be0ae41e28f790a36157c04389c482cf013c4ec803300622dfc5cf8ce9139a212c42989dd19be04bc4de88ab139217ec3258c1d10be177415c8f96825f013c66f8381180a2bcc62b91d28143351c4e6409f894238a204ec29d052a051c09e854100dd026e04880931a7a113203ac771217501ce8418593108d01c64c491cc80a7194c71a4051809e3d84022404f81422804028805300e201cc03a804f042e467404f874b14121d5c4fc829f0136027427285fb1c8a19c42f585f50c221442050c05100a601c40398075009e085c8ce809f14221d2c504875713f204bc4f480a1142a059c4fa8317115608245848b3114321f6c38987a5038e096a0b3c0a1142a15e450840a180a2)) (q (ReplayFast.packedGroup 6 0x32de50f8a5124da293a652c713202d32763b084e5020203fc260928b094d082e10587631c0132363f788429903098c764893091ff0a6c00a41b9884224c44998f2511fe06e20dfc263037d31d68aa8694978f1b8c5cf8bc713f131be6b08a60989323c45ba4c3d98ba34e400a8989219d24e6004893897c3194c18e48cf8816061422e46fb8caa194c42886fb10b91bf632a86530bc20d0419f86fd03c20f8c46783fe942f180c06a83870bbe195432987c30bc20f7419888510dfa07845f084bc83bf03541c385ff00b6177c2f084ab0caa1f0c4688c4903be21340f08a17067e0f8c18e83ff11f224145f0c20717c21626777900883bf19541c3885103be0cc41928513031305b442e405b81aa312454e83871096213c2e485cb06b2368c1a083e31546062425a805b12361db451f405b83ea12a425a871f07fe016c3d287bb0a36253c55081dd0f161e3c2c4874483130e1c06a85ff10ae17842f1884f0b92172c1ac863b0d32194c32a8a1706820f141f18cb712360ffc51f851b03b6062406a8387068207d46248a9d09e2041402588ab1bf60c5c3b68a55174609e41a78c3d080216dc2458bef038e311a624c5ff097217844ed865501e530f618b80d5000629a42ff88ab187a312454e84b916a6178442c835898930c5c455876d10922ea40e689630f6605846ed8014987b0e1c06a85ff13b6178c58a85df153a12d4255884b109e0d643b68da306820f8c424884707fe1e943dd87db0a362a840ee878a9847289c64285bf151616f460589f50c762a2c4ed8e9298171e943de87cd15423b3c54e44358c1a10d2600c2232235181e34790c088cf0c74673438f871e3ab221ac4e50eca320c49a80ff0be109ce101864d0896176c303405d886610d400a846700ba09ca5fece3f14dd2d7629786410c3d26c61cb8ddc82ef0ed43ed8879114e2d7431d817717fa30f44d881cf0c1e2fec6a583fd182e3d8c152831506d60e4c68e848b1846296c200831f181526c65ae8c3d02ee18ec1da88a70fb621e463489b1062e0e5c03a8845091e34742d381ab0c0a1aea4d8c3b516ba1f6c0bb8bfd0c7626c44298dce936321e46348f63070a214c68082031802203c6938cad136130f60bb83b50fb621e45ab83ed0ae2198c80a8df718d20c5c7ff4b5d876a229c3ed887916ba1f7461e887716ae31bc18b90bb00ea21142cb85a70b7a2a846348f33189219d46b34c3d96ba1f741da88a7170207241fa8c4917f63d8c1c28c2296bb0ed4453887916ba3d8c61e8c6f876a229c43c87d310ee0fb480a8fff18d2073c3078fd696bb0ed445387db10f20c5c1cb897516ae1f4c42285bd16ba31a2624c3b510f231a445387db18923d8c18b8397051225d42008b571b2e165c5b08aa098930ed443c88a7049a31243e9887707da001480a4c49914e30f65ab88770f4a1f346808d2d204d308e1da87db10f2073c3078c171a3a308c7eb89f50f4a1f346808d2d1841308e0e783b5114e1f743318d4b07fa2d5c18a83930916297420091f8982f16fc7f88447888e352a605cc17153e17fc6058b34982f1f7494b4c0b909617742ef8497096a2ba437986ef157d2fee18b92d890671214419848896bb0ed445386a70fb621e443b83ed202a3b4c19090bb0eda165c6968bfb10a105de1da88790f9a2e0468086610cca31a460087dd16ba05dc5164b5d90f20ed45c0866518d219843e68d0118021f745fd863b181905de43c83b51702199463486610f9a340460087dd153e19d40bb805d16ba40545b78baa96bb21e44538cdb14b60e4c5ae8ed2980322e45504bfd914e165c9a48b12966f1d2c1ba82af166d2fbe455876d062e479485d4be5948a3374523421b8c9e086a5f1c4431342137a5ebc0d5145d2f5605683508f2f01b43cb4bcf8f3a38bc4224bc9802a16dc34691c281bb037424f45358a6a3d1a49cc93909792ec67098988944b03545124b75815e056409a4b4f8c7a3232357c6af1479245628d89148bb33cc42ec837c9637051c1de4b0f88860a9c2884b0b970e137c7834b0785da4a22582c4d117412c0674e848895ff24242884af182de0542480c51312012ba606780d700f101ce18b876700e61cf20a7c435029d2b96542837714bd2b762738d5e82d7048c0b580c48497092c29187f50f39286e0018a6a9433000c0334a158dc63262508c0fb0c261dc46e9933115ba0714506c4e1002928266c48f84940b48d42db85bd1a820052500c42915ad27f64e38d9493f71eec3b6879b0b2220fa4fcc503169208aa4facb57161d27c63e9887693db24fc281493980b624e24f4c1a71b31279607f90a093c310dc71c44418a6a2444288435d86ba0312060c441018127765e087131b6200524ecc095072215745d849cd939a00524eac1ff07c626624e8cc0b1569273621c8ff893930dcc52e49c5a5de0cf24e0c7af0f5a0c6a4dec51b0a0515062a088f4937306bc07540798a260c6a027c4df06350006000804f00f11bee02786fa936b013c7bc49b18002013c6d749ad8002013c6ae40f38002013c07940598002013c02c42b18002013c158498f809e2bc24c0c001009e42423c6c001009e1e324bbc001009e31d2225c04f0895181e02780010c0d25a6027800117dd24c6000804f12611ade000804f0d6d0a1e000804f050d218e027886292a7000402790629237) (ReplayFast.packedGroup 6 0x2a74286887707da27d418b826505ee1eb43df85ed08ca11640d3844e8a1b18ec28690ef144d1efe13284b10e322a943ad8a9d1156071c2348ad710ee1b3c55047ad89621c64552875b153a22ac132855d0fe6168c55086cf10ee11a42f6475b91560dcc1c2838714aa28fc513896f039e14342ae8b510bd91bf613287130dfa0dcc1c2838714aa28fc513842f12dd1bf613287ef154212c438c8aa5153a22ac367887713ea0f141f685bd14d245747518a3e8d9f1d5c31d8d4b054a17fc25c8d2718c620422f6c8ab1b7a27d2258c8ab04ca12c43a4875d0ea228fc54f831710a61c4c4248aa5104e102a258c4b11c850eae18b83aa896312c455088ab04ca1f6c22886a70d9e2a7c3fb875f0eb62a9c0c081c710fa19c4001892d14d2209c36e86df109218ec18b885b10be28fc3d683e5063a23e40de83af0bd91b3e37582650fb61a9c0018a6916d61cac26a840310fa21fc0c982dd04b112c637b88ab04ca1f6c228877d10a61fc456b8aa5154e071c43e8671000629a421488270dba18ec42f83c507ca0f8c37e84890916155418b8315164201ba132c26515461b3c55287bf142e12c455087bb00060aa453446c78b7e1dac41f44b1934e2c9c54f826515461efc50b8bef147e1b3c55288ab08a2000c5348b7b154e225425893730d8e251a5bdc7531f761bac0538cab167e33740c98930964f099455187bf142e2fbc3678aa511561d7c3ad883f1082071c2de8315091201bc0018b2114d1269e3678aa504ca2a8c45587bf142e2ea40e6848b106a0c3c3d289a710b5285e367871915490aa61dd8d6f05521e6a4d6c09d0f351efe3678aa515461efc2de915308151efe1e289ad0f4a1b3c3df49ad878a2a8c3678aa51156211423d830f10be269e31d80330db91b3e7498265154620ec45589a7135a1b3c3638835091526b64d38aa31156099422388770f4a1ef45c08aa1039a1b942458317204e28fa4d3caa311560f141f68b5714d216f43e98845062e3e7451f483b915620ec5ab86630b7a1f4c36e847b108920ee45586c90d9e2e0441a8d928d9f16f44558eaf13ea20ec90b46c99156111c43b896317010aa61de809d85360a5404e80150a7a35e415445ed8c1e289a236cf4b0e15008e4548b570bda121c0e6802284cb09943918373070a0e1c5528a55147e289c2ae846d1545143645486651a96198c1f986c888db22a418b85b7246a14345fd42658d9e2a941328aa30b6e1b44205426584ca2a8a174d037130109962368aa70d9e2a9417484010d4e48d43d2826510fe109452a831f206e36a44c046cf88da2a9c17484010d9e2a8c91a844717022dec4b14995915221dc36e81cd15f51b3e20086cf0aba29544ca8b570b7a2a8a4cacaa3063e22a42df8a8b18163abc43b863b132a2a7c58c8a3f17f6308a4cac5ff0ebe1d9c54e8a3f04063b7a368c4270da11b3e2db8aa288db228c2fc42e988da0ba455185b7107620d400a8eaf0852102c552446d954611b4174869508e3404c553446d862e28fc238846d08e6114436f86dd0bee1b3c31d8aa5132a000c42d8cdf14d21e944d68425107e2a7452a875f01192656215840a926f2a743a58a9e8d2706140de45579146155c653869310160052490cb39151520de6b4883690b318ec2bd4723870e289c1b98a55070229ec1b590bf081515960198f8c8817000c53444038c022a9a1adc40b0a210d3634a88b285a3226c138843d15c6224c4068694815b0f1c1d0838108a202b45538bdf049f33ac35c8bb2815b2a8c1d080ad0ce215943478a9a815b2a8c1e3832107021c8c42c8a550806233c61c833f1a7e0d6c171845b05a2093c056810706992166198800315491c8e0018aa5181e0cc452a456594d20f1c1c08321000630e419f8aa517663ae4553808914aa100c69f835b05c6116c775824f05a202b41a6c0eb060224844764089913202244c48331a1a62c9c06041df94f6289c0fa81df07ba2bcc5458bd30f4a1dac4d3405b800629a466f83dd06620cec53d834d0ca62f8446588f900b612f68628a2680b7337c1ff893708fa241c1ee8a7b06760cc402d85e1092e285a02dc00314d2161402d8a3f008a39744d7434d87ba29ec0018a6919be216c2ef85e3206217242b190c507fe289c49b805b0979079e52a800314d2079c42c90c5190a26541a042518dde146a0f3ca5510be33441a280c71d063212046ca9f063e33846478aa7063e41242e28a7b19be33a4113808d0a222f8458a8564811b29ec674808d154e339c51f831f2092171466f80a717722ddc42581e7153610041288cd9144d02361138219154e339c51f85c5063e29ec66f87510e4a1c8c5518a8b10fe214417e834d117e1c2c6428a27021a2ee40464ce9954e339c51f831f2092171466f8c5b19d22e9c3f382251772162c8f3875115362dfc54e8aa3151622ac55083170f7627aa674c4df0a2212dc18d8be111da216c58a85631a2a03aa673c31f2092171466f80030ea627541118cab044a14444848be105162c547cd856499c32a9c18f90490b8a29ec54f85ff0c06338451f87530446089426f88c9123a010c7b84ce1954e171418f90490bf626042008603144e2a6c66cc889154533562158fdc99732a7402a8abc8dfb12444da892710b60f9a0f3c34d03ce22045bb865704b1094618f80d506e2177c08782510df9))) (q (q (ReplayFast.packedGroup 6 0x1e9c553808d10ae000454d811b147e3b4c53490c510a6321454e8cfb109e0c9408a8e3704e5046e0128a9f236608ec44087bf161a012c08d8e74811b19c4046881f804a2a7c1b98385070e295451f8a27047603ec8e2918d0be91efe0128a9f072208ec8ee8aa2811b009454f86710dfa00043d38a9b154e19e433d808d15421eb67498025153e000454d86e50f5a1efc51f8a55063e412442885110f0607f40138c87190a080454547bf804a2a7c0008a9b0dca1eb451f8065236629a45458eb501e638fa3d6c6e504061d64656870719da349c40780a312051e9e44e9055172a2db2046c671004a2a7c00087ad154e1e9c0468a5514d2141400247ad913a343a3d3c31f004a1df4338800115362a9c14f867b14d2105c3add04911a91bf600085fb1535141611d90df0aba421a046c025153e000454d8671053e2954032808d218a28fc513838510a6072c6428a9d01c2043467d8c910d5a0cca14fc3ed004a2a7c18f83730a0a0a7c27684eb0d9d0a7e1b985f501c2316c10c87471ada0a7a367cd6f077a0eec0a3829b13fd141620086d100b72eec86f402580022a6c02d8aa5004a17ec2828401085610943688aa714aa15f418f8373069e089c1148b6f0cf622fc051865722923a4a299caa10dd614ca282c50515451b1618f88bf10a1141602d8aa5004a0fb4453802d0a0a19c442983bd07762a74140874b0dc614cc3de8d6f10ee02740b8879b02a21f6c58285f48a672a9c0008a9b0cf22a843ee887f1d561e4463c8b6b05ba126c29989111055141602d8aa5004a00b455388a707da337455087bd10a635bc43b8a9d077a0eec0b8874b013a05443cd87db15ae2e846df8b548a031cb439886ed09ad00963678a9d004a12e40008a9b0c0a1b8c3a58a69167208140fe80411192232c38587010bb901063a586e31672080c25c850100820e1c6598c2d01e514063a586e3167207f41028c210972181428285010abe134c4088ae90c9a03cc2f0402580022a6c3628aa115161b3c54e86e30e9629a402d8aa5004a2a9c7698e3f12ca36945dc85c9097e2a8c4a188a70f7a135c6448074804b22742c08c9518ee0092362c00115361b3c54e874b14d20c843628aa70df700b455146cf80b6390a362c7dd0dd621443958cdd12ca36945dc89ed0939199616e8930897b1e6c735884283cf0a9c640408d80022a6c30484bc80b7000454d87230c9617ec551872108a2216c42f83e3005a02340f3805b14a9079e3918001153617ec3908451011a079a2d4c41d172100b6450802d13121ffc817402d9142419c0164581913a2c0a286cff521820a6c4c444b19542231443e447182de006a233ca6919b62952201c1a12501077e34c8c0483a322645b141ad815a29ea0bdcae71a9504de2088258800306b454e813702f62a8c0008a55080629ec7c68a2703be02620d6c1370dee1c620afc5810bc104de552813702f60e0453d4137800229540bd813710a62a7420084031f1a057c08083690bea0d8c10c84d1073e351c11d8a9e82bf2a8c0008a55114a2fb4553817b026e2f7c4298a9d08063e346428027144e29ec208840f0802057c4ff81ad1542119c54585bf0c1a0742233caa3114a214c54e8c0b09721b3c83b8bd282bf289c301840302f615f42db851103a21e0c3068d3b0bc104de0008a55154622945f68aa702f6100c53d86a710fe1f6c09b8981030242dc0af8a9f167e2a843de80ad14d241ac8088ae7214e352c29e892882bf000452a8aa3114a05ec53d8435151617fc605846108ba0bec1e28845108221dc2d387490ebe1d9c31d8a9d147e3b7c25c8996826f000452a87db154622945f68aa702f6100c53d82cf1f4a1f9454f8aa10f7a1e048088bcf0b7a16dc85189ff020f04042fa4001863e05ec53d837715461a9c0568a6900022a944528853153a1804553840d02be2a2c2ff8c0b09723acc17180f3020e04dc2ee415f82f629ec0568a690c022a9c206840306da03845c2400182f629ec1ee831f06ee301442e86550ca6306c2d485d5056e000437d410786da0c7c1e2915108ba0cfc4678555020e057c233446590821b14421445395e20f0a201c46514aa05ec53d868f154e00cc22984030ce202b45348caf154221f43ee8a9f06934afc121834888cb1a3c553817b179a29ea229c68f08e1100e6be868f154d05ee0bd8aa284cb4b443d3417b84ca22ac0bd87a5103e116455284530c76119436e8963038e100c6dd8ba90e262a74696885d0e0a2a7c81e914488cb09943388465154e1ffc34a4465977e099222cc81f104222ac3e98b8116ae19940e6848b0dba0bdc0d385a30029114e604817a880705ec13281cd038e2ea4389893682f7100c31d845915162cc42298459151616fc13287db24a6184c0bd867110fa2a9a229ca3f070a16fc5138049190a328c30185e3109e12a4622860d0a56080c3b58a9c8807114c552800314d2116454585bf115609943ed860d26d6100a229c45915162cc451f85bf1156114c43b8b25078a0fb45138fdf14d1114e22c8a8b166228fc2df88ab0c76352c1f9831510921d243b58765153a2a7c3718203070a09943ed8cad194621d4513845314a911662588a9d0eae1bf454f86e308b230c451f445989621c64552875b153a22ac2868877078a0fb4534845906422224642833e88b312c438c8aa51156) (ReplayFast.packedGroup 6 0x1a40a8419d887601540ec8297033907668f58470833b067430086950e1e027c0d0c0550002190c67a419d80aa10ec0f58c2903b2027c4c490c104d6067408080fb002a1ff44598479173204b40a8815500aa3344000880910be0f8c42d82a3158217345a081a10c4906763fb916b116606745b9409f8876015404f840321821a94238829713111a9621d86a506d21acc6bf8ff88d67100c860812d0d66180456646b38ce2015400086991fa51a9620190c100aa000434780fb15623a2c5194403813e10ec35284030d6639b47fc46b380aa0544034816f1a9a3fd2201c43b06d2100c62346a5813e10ec02a86a508e30eec23883c28d4b027c178801508071ff456641a1864a01e204fc10108760da404f90c1184a0684889409f88760da410c8ac90fb6027c2fe82330892292c79a8ac2813f01ec04f426793fa1c7a04fc093003e100c3ec843b06c60da40488813048e207484b8267013e1c7a328c9ad0f39167606c80c4869b22441a688968a6712fc4bc452f913e1b72256c7ff0029115e580848c84e709cc3d3444d80aa00021aed24114fd07be0f78aee8197032c5bf428b8c7a29f20f5c1f108a636120d6c093012227320d2c9a1161d02e60d7841108b901e6298852f00f102de91587a10f3a11342ce8d3c815b0e0482740658d62319c3bc831a804b0f741c08c0510ba194432787af02c60c7489c840f034900060008065154900060128a7b070206b40568001153644e41ae8a9f17723e9428889091d261b8c256877d016e02e419181fd03d6452414540b9815a009453d80b700022a6c89c835d153e3e9474986e31a8e1d2c5dc85110dfa1e0c42883250a42124c0af40b7895a1df41ae8a9f1d26000454d802514f602b437e8857016e2204299874b0dc60e04191802703fa115c8a48f570e0e158c46c40b786ba2a7c749874b004a29ec1c08d2700022a6c056835d153e3a4c3a586e3004a29ec89c8fa51772140c5a4851109be0e04258853304a621fc18d87290d661de411580b7063e0db41a580b90ab114ce10c802514f6000454d80ad06ba2a7c7d28bb9227210043c9840d13f20da41b0824d215d12c63a586e30702452459b8205064a21ec383852109262e82256c35d153e3a4c3a580011536009453d80ad22723e945dc8511121206b443c8aa119ba203c63982d70a65126611581e300163132233c24d0ea60e7c635435d804a02b41ae8793035a29a420086fd10ae29ec0008a9b08ce289c8a08a3f1dda2a2c08f867110a62a741018ef9142612e42254467815a009453d835d081a103c37e8001153644e40db8b890a22140c475912b077e2c5407743db87b62c5c78c80ee877f44ac38080ef07b23c621aec0ad035a29a44408671077e295408f8a27004a29ec00084211535047e07d8e750bea13ac8ca8e6306d2112408f835d028e3b52210c105081735dc89543bf815a00040128a7b110219c41b680e1039602b40128a7b0702000454d831f05c61d0443f8b7704a644e408283038ab2001c32b42ad9aa23b2c18d42a998760ab2058c0b117a906b601281ac853f2ddc19380b5000e156212ec84b2071046e2e580aa815b0194552802514f602b4534811b154d077e385885082372a8c046c899187901ce192851a80cb215c000802503be29ea012c025153e02340328aa722662a8a032c073154a046c5508723004a2a7c046800314d22a8c12e87e50e8221fc52a840100ca28fc91f8a9d0ebe27745f58101089217f212ec001153601cc5528025153e046c6d68aa1043624b4551831d000629a40d281811b4e29540328a3f247e2a74124c75f13b906960cd86790a21046e00080730d3206940128a9f011a01cc55280010e461bf40018a6902362a8c3f78a9b1b5a2a9c131885b10be3b243d282b9078a1e6c3ce831d053a144404e919f0e8229520d2c025153e01cc552800115461fbc54d85550c9e43a442d8a9d0f4a1d7c3cd90a30e79046e2158d80811b02340d28073154a102c551800100e602340c08671154a2a6c08d8aa103370b2c43e411b8236009454f875f011a069c0d087bb26b61fbc74b879b184e09241df871e823702340d38181012619c40008073154a1c8c0128a9f08a22a6c54e811b000629a40cd90b104062a8437d8aa721d222044b98fef1b5a21f423e87db124624cc181842104ba266410c83c51d4e1b3a0cdc08d147e066c0d2c6a3154d066e0398aa50002000c5348a9d011a069c0c080930ce2009454f8a9b21d23fbc6d6887d06361f6c2588aa3062e1d9c07e8c6522a61b3a08dca9d011a06940d38671000201cc5528025153e2a6c3ac8aa30eae28fc5458c3714aa000c5348499154e21f474b8977154102360398aa50e32000437d86a50b46009454f84ed09062a8a039c025153e000408d827300e602546fa407390a6009454f811b04e6000454e8aa3114e01cc55086e5011a1a94389819b147e1d6410190270f4a12b4490419b862e1d9c6ed408d914e009454f811b04e62a9c04681a703360a7c18b8993091a0fb41c88466853f009454f811b04e60004769829f14d101ce55188a7004a2a7c08d827300021fbc3de8e97202201cc2cd8ed313fe29a421483ed05510a7e1f68dbe84e741544c4411b804a2a7c3d38aa70dfa023440f811b14aa336c534829f154221f42e287e30f59046e0128a9f0dfa)) (q (ReplayFast.packedGroup 6 0x28ca30bcc75112502fe400889b237602fc4c2460781c203e41a9916b1779180615d844c8b9f21442e3844c8b9b1bac3ef8b4c8b3b4c244c6844c8b334bbc4448e2a861738ac451843306160dac81492ee8b2f0294652459183e200522c6c05315aa38b41c381d7144508763a7821c8aef4c54386456d8fe627ea21dc4f70ca10cde961833685a310ec168456180d247622a9c6170cd9154630b86688037185c00d454d8c2e15422a5c6170a99152630b8552800318dc00045458c6600022a1d2db0001036e06d80008287050c000453f8a8a000229ec661000114ae3168000827f04fc00045278c5600020a2c1450001052e0a580008a2b14fc00045098cbe000227ac69b0001138e345800089831a1c00044a38d0a0002250c65d0001120e32d800088f3196400044718a920002235c6970001114e2a58000887f150c000442d803e13ac4ab40598ac2016210ec00b0439104e470833e88070dcc3a043fd812a270a1fcc7150a290f96455852687ab01ac4df417d82fa2eaa1dcc5c716b90e3e3ae838e87670e0459d409b8f6a026a1cac1a718c10d363b88b82866f2bb464f431391520ff2078c76901e10bbe2168e1a85a31804168400d91520032176c7f909c50b963b7905a857718f469a4239886a15da0f8c60d1fb1027614e809c83d71fdc80b41bf89e220620d1c89b16cd00e600e8038833b128457c41998332257a030c7130361014e7168ad506d60e041c38a2300a61a0c540405380a60e041c38a2314fa38b456a9141033a10040f5405383460b941c081f10e420e1c5118e2d15aa0dac4f38053037e313c8a08061033906fe5328003150e06fc5448899047106fe0df92a280a7068c172838115aa014c5438331262a337454181bf8f7a32a2029c1a305ca0e0453e81f114f218141c38ad510ae000c5328053262a06fc66e863b1a522a0c864897e80a7014c03d41a3870229f40f88a790c0a1d44390838714462b541b5867101f617d426889e705760bb40d1885f066e177c1b2884b18310bb60f887210ce20e0456a8387144603ec71685f513ce13441728a7d14f21d44198931518f219d454180010f7a165c3188b130cbe0c4c4338eba85cb0e0454242bb8c760a2c135c6310001099631a800083e30e041c38a231c5a33fc56a4061834e167c03041eb9c5a2b5411b80fb0bea46fc3e0931516c200020ecc6390001075e7c68033046e06720d1c381150d06862fa859317ba13ba0cec0fb072a0d920c2c843107e0c3c457415394c2381442d4151893e16720a0c279072e012a097c6e30cd5015638a8cff0ea9007602a801d10a9016e4c4888b1b1d014e02980558f7a22643f8812e80a7007402a877d00a605440168a7f150e34a402d8a8102821fc40a941418e961b8c02a800110f2294456a831f10be216c1f283e30f620c6c1ff885112e217341138d7b173e16346d487ec80b700b402987f1028219c48608d8114a22b542008991063e016a0a0c05502a200b46948a8700a60e843f88001033a213c2e78e9714f2181442f83c507ca0f8c6b0850d104a1e9435a8a5115aa23bc0a08185026a14b4311419d80aa05440168d29000206743d281410a5a187a0cecd61150d054e619850c82a3027c0168a7c80a700b400e809f00aa29f453f8a8714ca34a446f832d0bf6177484785df00a640fc25983d509e902fe02a8d0f034e1a5405282ef13ee4a1c252856c803b007404fc89f0fe217e200ec7f10f761e6c296809f025e226400e80bf05de225c338805500021a642e3861e817f1fc43dd809f0f3602fc0ce80551312274c44b81510946005438f81a30ebe3dba0a8c7f1112e1eec04f879b017e00b42cc8c7b01f617d205fcb1f09ee0a6c00a898902a100763dd87f1025e2264016879b013e015400e889720f6054c21d843f07720ecc00a81d70a8e166429e85f50cce099405f817e82a71fc400e889708021eec0978899005a015434c888c803b1eec3f8812f113200b43cd809f00aa1a8c4c486a11116075c14d82eb051e0bb40d0876b1086199c2b3854d00de0fe400e815302fd068673588430eda0e7c03383610d3230bc86a419d8ed601540168611033a159c2c890a3094622ec4e3871e833b184442182e505760c6402385290a56138425141518a8e166424f85f4813f1eec953407b90aa07ac7fa843b02a20da417681ef1b0a36d403d81d9047643d40ce407b83d63fd421d815106d2361417682a103de36d404f807b082626bc0d0407b83d610ec0a883691fea0bb403d8fe1002901ee0f5807b173107ae21d815106d207ac0f882ed076e3fe20f5c1eb08760f0c0a8836904d6470411d89af198a0d346e1801484d707ac0a8843b07860da402a807b08e209ac04a8fe1048d01ee662807b163d09ae21d836306d2311c89f90c108f22f0a0f5c09f0c020f1402a917083b3091c3fb84830ebe43042cf8c25228d067638f89890bde43042fa85090ffa2eb20a8c43b00aa054422983ba82a3067421d805503b2025417882ed05ca430486c8c2902a20ef423581eb118e03fc2f480fb1bd20e7c2a8876d094e130438b92d283d7015421d819d03b20bc486c82ed02a20ef42358bc32181054602a843b033a076417890c1012a027c000932502a201ac2a881eb0bd203ec2538cd10e2a12a47af41eb833a015421d81d905e2181a0eccff90542) (ReplayFast.packedGroup 6 0x6a21b9c06309ee1e6c2388453087e1b4400a9153163501061b9804087e70fcc3cd447591524b6443b83111a9510ce2bc8c3a88571e6c92683f3887e01ba1eac03309b50ede0a58ad708750ece3d88074868722a4241887681e303c406e423d90fa322c358405d862e2e04453805c83db1a3411e41538f96054a0dcc1c90a7a05fe0a2897d02fe0364229800082a7352c45487a707aa15cc037412b975207241f5883281bb18440238b2f029e04ac00a80dd02f214720a7c0f9165d03f6238826a81e3011c3b785b30c2637147138d9a80bb0fd44d8404195aa38ac1b592ef0082297c18b876d00ba298c22688a1029e03c43d287cd0f9e05d4219801518de0f9452b40f191420c5c85d8dd909590176715804114be1db456a831701e20d0c530805d0d4e054c0dc87db10860ecc52d81ed076e17040c080fd059627221d9c05d0d4e03c40a98e2b0082297c3b68ad5062e06e43ed88431cd61f743cd89c883db38ac0208a5f0eda2f020dcc05d068638ac52f8ad506d606e468483b2837321fc9778ad5038603c4733805d0c0a0d0c530838708a207b400a82cf000636b40dc867b10f90ede501801483db38ac0208a5f0eda07b45e08a5a83db054c0788e6700ba18141a18a6114be0e1c56a84510ea233bc0018dad10fa064c0dc82dd18e627243f981ec87670c5c24283c50d4e2984702885e82a701741a187a50d4e054a02ec34314c238ac0208a5f15aa0c5c977836b14ae2da41d5805c8687214c020430b8d860a66238818b898209aa02ed1530f5d010614c804110724bbc7158ad506d60c5c02e8a63003a22840a789c91362121c2158433149e00543fe818b20e629820c5c44d16d225d45c08df70ae2154202ecad525de0dac0208e2b062e062c4ba805c831b10fc135418b81e2399c977836b00822b54715831716d2295c302863b031606ac35d85a7031a2f2c02e418d95aa4bbc0e4863b1c560c5c2008475031a2e045e28df6831b298465f887e83170dac0208ad51c560c5c24788a700bb1c64530404190724bbc7158ad5078a062c52f876714b6010452b83b3039e017492f818d14c233340e78b6f0ce216520c6c8ab16ae0fd41f68b8118aa16f48c89197139617b202ed2ef15aa073c1858695031a16dc02e852e80832b541db83ed149e03c473380410c02298a020c0f11cce296c5dc8da512ca137c464804083170a6441c80f11cce1d5c9778ad51c560dac18b83430f422d5c1f985a70b7a448c52b803d0c0a062a1a1ce2b15aa0c5c9778a61076e295c1d981cf11560d0c36887ae876f29841e28ad518da2724001885f10ba293c31d863f0f4a454c21f800102960edc56b879e81e303c414c42fd998e379a06ecafd01b907b6238879a81e34bbc2cc8e2b0f5a0dac56a80f10f9a1e940a940f185ca1ec43b882fd008e0c5c13f81ed1bfa210c45385b50b7629843e880f100de38240e4848507d64d3a3d6cad51c564bbc3d8836b0ee20bf4023831704fe07b48919143130647843d647b185fa1dc418b82f50b4a1fe407847ad8f5a0bf402383170ee209fc0f692e90b6a03c47048a6107761ebe0018a4e8f5b0bf402383170ee209fc0f6845118e22f2c24780751c12070c38945998b32297a3d3c8a91a961b822ccd2ef1c562b542cc925306aa27a417e47a1914e0c5c80f87d317022d5c4d84793828a00021c2c38501ed1d3e530807b14e91d0636883bc8e47120c13547178c7631f42414389a6860e221e6c5f506d2090c01943899cc20d8a12ac0810dd6162c2c38c7916fe1e4416b81e3079a101c115838904aa116a387c0db0a890b9e7c68c1322fa1b6a08bc8a50b7e465c17389eb108a0bd408b42e7914a16fc8cb830d05ce045e2df88a506d20d841cf811716390c6600a87131d310b0e04a85b70ff2211441f82c30ece0c62036c06d00d2154a361c479094201ba35fc8ab10ee352c36186bf088e0c542d1855d09151c362db8962875722ac1d546fd861e0bc442244c988f2128426488ab1bb2212436892168df7052c27185448d9f16dc26086dc8d6b212c2e585c904d614b43c882d703c62452359c14703511a9620e84de8d4716fc67246a18eda22ac18b81c717461eca34dc5f71982469a252c4a51dcd05be251826b0a8a05bc67e8b850bea12944f384ed0a9d0b360ec85450ad60b32343c01517ea494434346998ce213d431986b10e26169c0c2442d885a2fac27a89dc8ab708ec2ad41418bfa3fe42758dca81170c5c0a0808a8d2f18cc2a2468b8eda1dd442082f71b911a162aa86851d5516c629e85b08d0f036c1e14685850245441dd46838b5a1ac2336c52d04d519a621283bb21f234942438d8524e9199e43f87e50a4d16c6284806e8a4f44e45bb851083df02440f7809a860f229c1f6863920e20ef429e85091306052c293806f060e16c418a801501b6121c24584e703a6045c2fa4661914e0c5c1d187748017144448886e516563134005849b18f22dfc3a789f88cbf047c07d92bf0c65197650184370486196e1cf83608cb344e4462887e8ca3052c1de4639914e493a31bc8a707da18b48ae88770ff21a2231ac0e1225518ce27a846b002918b645389a4836b193406941af836a06bc02743b187520ec4431862c8c630f141d6462d82621442315ca31036e2aba312c0c110162ec42768f808c2f226c30b4623997a))))) (q (q (q (ReplayFast.packedGroup 6 0x29323e6c7ef0f7a2294031924d1a9621dc8a885bd125e1f2e3b38bce8f83190457447b78dae1b7491e85448f6b120c37d46b9878e1ae23d9c877078a454422d85bd1855033642980cc8f5f298c5658ac514ee171c3eb47ada28210dc2b2479590fa19f433f8b41064631cc7d289f88d8b04cc169466580e62d0214ec29d1459189e0c9866485e3128c2f541fb83f6189c17846898aea3954313c8050065176625185ee85e307ec0ae8574853b075c52241fb89ca3a643d640cd950a03343448ae4819b2ae45428acf053a033429781fa850f18343a48ad309ca21a20fdca730d4e2ecc3388f7b15820a1c85b81fa850f1b8c43f87e918a62602066c287053a0e0417880cd0afa19f443e8881174e1f6c200936315823bb43d7839f07110bc656982f109f9033606682870702171c55c829d09e221f4338867f10fe44f42078503169224fc7bd8ac10dc62e8487f88511fd22ffc3d940cd95720a1c14e84f10fb61ed436286270f6e2b043f485110a06137c47b80cd1052075c524821d84061762066c93f0fb6189c1c085c715721a9c3008795149208743e092f70c8a12cc2ef80cd0a351f0655c87c1063a04144db81bb192d1e561c085c703ae1f021c0c3810f961e523e0cab90dc60e3c3d388508f6f0a7414387db0f6a2ae43be87210f5e14cc73e8a488f6b1d245c98ad28d8b297c9b187db15720a7430682870c4e1ed456087b70d8a29223dfc4611b3e11723dbcc01044603845cf8ccf09a219c42f947b5850e1df439084030a651b1652f936305e22b0437186c51e151ece0f2822a8f17130400a4287853a0a1c3c58ace8f5f139494f87ad80663dea3c5ca8514e633ac1da8a731efa3e22143cacf053a1eb41438a8505222b4c1da8d2d15722b0429d9209176e21fc6938fa5049a029c20889f8850f0a743d683a1076a2b4c6968a85158e2ae4560829110fa349c8a2880f0f161e247d282868f5b0bc49008a851c5a14ea3b4c6e715d114ee27e8ac7157229243d586e50406349c67687071206035c29d42f189ca18347bd8b430ed21a4401989350be24a7c99280ff05e2261c1e147a7896601ca3cac4830b4e0e04251854501fa114c1f782950296005406d83bb05ee4b0239ec231167113a657d8b111ade0ef41dd813d00761e5414d801509d21cf48818d590ef50a76567829d15091e7e2e289808e47138c00a4719802a052c2a246018b8e12ec7c743f395f60fca2b8c015053610dc6ad422d869e21446eb822d049a1dea1c0c4a309061c8c21f845322a201bc387814512f90a76429829d0a5e29cc2b8877d0d4e215c1c086010d130e2c1c68a4903ae28c2300c8570d4e15c43be829d14e614bc54a8b7719d6220455c86770c02061c0fdc1fb08b919de67585af85aa1bd21c0ca9516ee33ac4408ab915ca297c72b85c10322180214ec571053a10449b1840f0702214c54a8ab90b5e194643e8b870b16344a2d7c6a7097e25542d7825910f916be55c84b90d4e171c5b885af1a261344811838f996628c21c0c4011b72352c42b87db1c46214c3ed8a950efa2ae425c896b010614cc4b686e3228a321c3d282b70f6e2dc425183e50e1d0a762b8865110a60e0443f8a95157225ac3ed877d0d4e215c31386010fb60b3c3f482d505be00cc560845b023e0f14518838f149208ec86f8ea7002a34f421c829d163519465728a5f10a621fc55c8a950efa1a9c42b87db0b82189c4b586008c4f060422184a30906169c2a280fd087e051400a8afb25ba01ba2e0cab9152a0b546d49065109a213c2e090b88c0312e4041853312da451459b87b716e226022e0cab9074e2a5464393570ef20abc46c45338a661faa2adc76315da24ac17b855a8b4f128c391459b895601ca2cccf8d234d15c62b885c710a615ca2cacacf150a4d8c52f887f063e23141718eb3063515ce54a85ff158e2ae437285508ae32a1435388570522214c54a85ff158e0e9c55c84b90dca203c6938c63102215440ea84fe8aa3214454a8c87099b0cd476044059322202c21e4073864601ca180c2e3060104c609884048937226467c87f70ece2e5c4c484cd061a420a004c0090936189a2a6caa90eae2a3229cc53914f9151e53e8bb514ad000621f83b7000114ae11b827885230e042c6402180de4544148852b0776128c010854f04d514e6559840714d514be567840714e514ae1488cd70136006a147cad71c22449c2a3828f0029148e40d854d0126166c6884469956629f46348bb714ad062e29f818a889f1dcc2918278881310241c68a7d16c22a22204ca2916c228d21adc6770a210a26204835a84ef171c659427582ee21f2132c01f012a14e415040318ec200c20d3c27504ee1dc4025419f83860c5c4248ebb051215c40d3819f04c90f96229879a85cb1d9c18b88891f8e0f943898cd30d223c720e4c8a708d2464422788770d12465a06ec77105ca01bc0e480dc829f070c0a7451d8f46146220ac52308290bf6308804705f9146614a8cc30da214ac28c44db87da0dcc03188030da2194400a44ad8c9a19241f38491124d0fa66bd82290dda146a114cd7b0e5a1cac114869e8623183c1ea426986220fa414a8268890f073c18586d1090e0fa46584487839e1b0c243843f22a605fc0374487a5e20054271826a861711c42b0830a890b018c1b988030da200540e180f90296) (q (ReplayFast.packedGroup 6 0x229442b87210fde1f343c0879d04da38b414087490eca019c0968a7f147629e475a82031d1e004475f8edf19da016446c412d819a004c3de877d114a101c5d98ceb16ee19c408b84430b5e14ca08bc4830a8a21dc0968630805321dc8a885bd00661b5a009c85300262b2c5448021019a2af437280290bee17fc54c811714ee4c5418283c70ba22142014c01315962af41608ac5005229dc3a586e5262a0c144288d2707df318c4078eb50e160c6a014c013157a0b04562874b15961b9498a8c63101e00a42e38b41065a349c0afc3251206057a014c0cd262a2af454480210d4e215c0148a9901662ce40fe881109fe3acc06b8b468583004c55e8a89004203340f98a4d05821b0453b42c1819a008400983ef03e6293470c8abd15960ec416043ef8bfe10d454c43b18406171c3728e4906460c944078707065a240a0b7c0fb08cd004e42980131a5a05bc1f783b10b8e4dc21d8c3ef02de004c01080cd0762373c9b683f70c0613043a58a11145513065088a2c87ef0a442e38d2d1c7e29c4536807914dd0ec62e38d2d076217dc3018bfd07ee38fc53843f78fba31e467584d115b628821d8c5c71a5a21441fb83b1064229c21d8cb3f07624ada1fbcabf12b22ad498e82b314dd0fbe0b780131a5a008406683a107de2a0c53f8a810b1a01e42fb85ff022e29e203cc7dd0e96171c4288d27101e0cb41b0832518e601e447182d716550fbe0098021019a0fbc9b6860d022d0fbe01080cd052205bc00983ef0bee17fc1fb8117982622942df81f1002a10dc26086e1022e2e044388d648983352c439934a87ef469c68e8b651f190fbe22185c71a5a214435383ef156e2afc3008325065a029c7d280ab238e12dc2f38c9711fa3fb21f7c5c7068e0fbc30681f11826005421b83b11a022ad443e87950ce23e3423343ef8886171c696885106460c941d88d01156a2a3c3958fa50d3d0ec62218361076223144ef43b18f1a0d861968601065f203c18d432d8b8e191482f42c38c76352c38b85dd054a12cc57442178f4a2e04382870302aa20f20b7c0131a5a008406688a50906128c2d3854514163e3429689e7009648842fa86cf0dba040400a85bd0a9e007c161816f10ee1e948f0882f106a14ac94982170c8e2a0a161c483114a025c494421789064a8c338854500ce04b42038c9a81b71ddc3cb40298906229404b887722a216f43da87b70982045c00a40138042033401480db042e10d42e382c300262adc53692b719d60f1c1908e3f0f0e0ea2009c5c70632004c6084319a6be29c2161c7370522469c1618a6d14560f1c60142c38b8e0b0c203887f0fb606c2161ca671f5a2882159c5c7088618041968b7710fe1b943f288c510a2140c288832f0a36218c259845b25ee37e4159831a842f0ec454140db8052229424180db0946169c7c68545094a48842fa86cf02020c62014c2c10b8e00a45418a7f0dca10d453c84b90bfe1d5c39e8b3480530b04452802908020b0c10b839f0cba0d841c4803323c609042db87f91ff22114910886f0db9085e10b8d5480530a442e387210d4e10d4221887f16ee22043ed867103623e3416391a707de2adc5478a4314561f9465980290a0612ac26c43ef8d5e080c76e85330a0639243d391fc85871d9c11d8af68583229424187b50e2606c404b887707de4544161910b0b7a1e5c9a8831905821ce491791a90a2a15ea04bc7b509062e04438814512f61e2c2a24021819a025c3ec88530042298c562812f1579008606680970fb2008453f8a51025e2a021a5c60d0f7a41ac0f883d48043033404b87d9004201043be83f70f3234cc1a58a590412296a1a5c2af04de44b41a787290e4e1c942e3834a87ef1f6402087bd114a41ac01983f714b2296c2e3874b0dc60df442884010822103c0538db90a06352c0398a0b0966294c38385ff09990fde020840d06fb1ef4452887f0fb649346a587b2812f033401087bd114a1fbc3e68e970f3a1e64140885306f61d243b38b070e8e1344033804106fa29fc53c8a3b0972080c6568feb012e410c7508e8f1a26157c574437d80ce34cc5ad42af88861d6a010c0cd00420abc3ec87af10a60abc010879925360abc06687d9004234b413785c715c24052157c0210f3203341be82af14c62b2c53b85c712263a52157c85306fa34cc1578a59186a2972157cd3300821c84137903720921f6c46a8efb055e0ec653f8abb14c90abe1bb872104de2ddc22182af109a412446a86e50f0e29b45478b7107610abe1bb85c710a20c9c5388a6714da47cc3f284b916e2321c28892f7055e0c721bec8a50906128c2d3854501b612943eb85ea81b70fdc4f84021819a036c5318acb063e00843ec8b4b1589008606d8acb10a62af43728a630cd6008206dc0cd10a6036c3ec8d2d06fa19ac528437d9a5a1f7c52c8a5d14b6171c3ee874b10fa1e5433e867f1f9e409c26f87ab0f520df406b831a8fbf34b433547d9914a120c25185a70a8a282c4f382f10faf17d4307894c81b7033442980210472036c541803514fd036e20680da847308e45298a5914ba12e437287570b8e17fc2f08707066a2cd206dc721008221fc5bb84430fb63bec2e3831f10a2412446a82e31d661b948ce8b71151d008606688a50906128c3da854507f6051406d8ce300411f4e3de88a50906000449447d18d82) (ReplayFast.packedGroup 6 0x14c0ac887f035e2944116823126e2163c2e4878312223ac20d7c6e5083a0c7c25b84bf0a222144476894f0b921e0c62681fd004e078c1b88f5482b3014c53f8a830dca19ec33c867110f61f9425b851111da0564528822d04624dc47ff83210f061cdc0fe8cba82b3310485480e102b203aa074c0b10ce2008400881af156e014c0748ceb10fe29b4206822d14b103a633d86790ce221ec3f28421145606c40748737256906c62fd81d514b2482c1718302835f02c433d86790ce2008400881af19d608c40d8926310fd06c643f840f081a137c0d84231845a08c439b8eed063108c60e580e107f108b608f81cb0cba040438980151df613b412f41b180a617ec0ea81b11282294c3ab81d798c60cba0d8cd77222106be39080b10cf619e43388021002221ec02981af0a660b5420184210dea2974517811f14e106be43d87db0cf619e43f288c50cce06bc37285fb1df606c416380cc835f247437285fb019a1d5c3ac87bf036e06445298941143d0646854831f0ab1059672b829f01c2056608281ca802702b43d5884f00e612cc00940cd92a2318c4168701063603340d785ad02ca1172058c01114fa2ab455480b115561d2c59f8411081e09642c58c78816300445548aad14fa014c0588a6b0a721ae467540b180a629f4338815910fe1004208840f081a096452b857d170e162c08f83891a2602c41cf41598ce21f8c3f28259030e0644366811f14521c54591810c80b314240c6402190a62a1402c8011159e014c010815883ab07540514159955e2b4c55c8ac110fa045e37185fb0e56349c43f8fa510561e0c25880a31c6e1f12010c011159e01643ed802100a62abc5698ab9158222e408a8f89020e29ca08ac7e90fce19ec43d8d2704a62cdc32b405990a60162088cda51ffe0c8475a8d270e6e195c1028cba80b30164542410795ce0fcc29e83f1028a15144bd863281d3047c2058a2a81b73f4c6248b0e819b06bc38086ba816f03a426f4059816e2ae40108011159e01646758a7300a64d9406683a713522a5425c91391a4e21fc3288401081e197c2888783071d033627280cd100a200c6778633020e005202cc0b715721c84010877d00222b3c3ed8059019a26a454a896b00a644e429982cf081e0b5433b863308c229cc08f862a819b39545c984e5048609047768a311a9218cc2fa9225020203fc56e8014817308145744059816e17ec3ed8ab900421c843be8acf10ae4d8c52f8ae50172086416f87471caa134454a8d1312d601642d5853306ea19ec77c88d88173297c5c68ace80b31f6c55c84f10b82016205bc011155d02c68d98a8c80b313c45a98c210162212c42685d7121608b2010c853004100a62fd8a7c80432a140088acf00420ed46758ad31a5a2abc5638ab924122b0466e8bb710fe0b7445c80a722721444005890903c612c416b402190a600440108acf150a2abc5638ab90a5e29cc01487a90f5633ac32c86670efe0c6c431870107520eb40ac811480532b3c5578ac70a5e29cc2fd9139110221fc32c8671123a1f9455c86e5155e4d5c27285eb0bea18440708a310c560e3478684610f7e04441e583c90eb2095c369402190a60044567805300422abc014863b15722a14563853b0f52093489c85950e6e28c4877837e80530044458802900422b3c0298aaf10ee0f148a8855515722a1405c85fb1e862a14563853b0b2a1cdc8d98a310aa203541ac402980221e94010d20115722a141268aaf158e1b949ab8c2104020dfc518401390a208c438440118042214c0088abd1512004c3018029146a29dc0eb87d0802700444298abd151200840098a77060a0f1c360908903ae2932009c0cd0026004498a8853157a049454487bd0efa229442b83a10f9a1f4c56285c70c020cb4371805911b20a9405685e7040a352c59c870710ee2a6425484b30bb645442df80730af623cc2968f4680b31b8c38287030156254c00783250c763c42008c0cd0026214c3de8021114a00442fb85ff00b200a405b8a7f150229943718c530906128c1738876816f033400980110bfe016406d8029819a004c3de80291a9621cc14a80b680531ef483585f7114a00a202cc0cd0026214c01088a50f9a1e04136876500ce2a3c53c86c11479004606680210026214c452801100b2045c53f8a8114ca16343a586e3064204246938e3f040a080c75a85c70e160c6c51d84830ef2075c2518a0b1bdd045e06680210026004402c80db8efa036c22181171f4a2684288890900ce101c096c321078e3f1461c4117a63a29bc33b88d481b71ef44528067080e2ecc67586710fb63b4408b405990a61ef43be88a510ae1f4c2e3805914fe2a042c6874b0dc63fac4288601065a0b0c192887701560f1446c82b716720d1453c80d50696288a02cc2910fa6214c02c8fa508862684281893f0f7a41ac452837d080236e46a5887722a216f40968dcf0f2e2f3c06d87db15ae208c27885010c26086432d412d8b7a15541e28fa50886268426f85c707420d1c126832d0636002401981d70dba28ac0d580d518b20d12004c5030a223fac3a580ad09622f1c004807280b3214c3e985c70f7a41ac4528ab512b23fac300832d058621dc1e291510b7a04b451680590f2e2f3c06d8ad70c26208a096c0d51e320e0c1a24059849a0a72008c0cd0042004c42987bd0efa))) (q (q (ReplayFast.packedGroup 6 0x93a0acc00100ca019a08fc03900220084009800114d6220467580530d7101963c08ed280031ef41db80650a120002032c9ab22a20ef41e08439052a005403784710a7a1e4a01cc0130042004401c875500fa3a5c09c802906ee10340328517064e17ec08f8aaa80cb004401c813900fa103403241398bf6295a032c013002200e401081bf00f900e6009801102722a245598abd14c600e456286e306ee04943be8857063e07548a490a91a4e21440ac80ab0f061c2c46c855f051201942c58b4482b30ddc18f834f044e2c641a8914903aa1b8c854885101561e0c07988d9187623a41bf89b88073004c010801100720644938413980261df40088053035e06c43cc8d33027229f453f8a5114ca2a04371834f1c7e36945dc88be827304e4137913916ee05643f4851102de08c6484812c836306bc0088053002600840d88a7d14fe2944540831f037e107420f82138dc61d2c5dc8d2710a207ce3c18510836f19e433d84b7010623b449187bf036e1ab47a985de83cb19c433d85451ea631fa0d8c013004206bc0088053036244e40df9361081e10345dc85030a2229640ea874b0dc6349c3c1865710a2076e1028d0300e506fe3de887f11021f6c33883e509ee1c3c29e842a8363295c555840d1f4a1e7a0d7c01100a6008400987bd0efa1c843f7879d050206443cc826f1aa606bc3388a7d14a2299433d8164835f34cc029826f035e44e446a8da905aa1bd452741af96b629aa0c8c01300421ef43f7879b087e0f941db806309ee10ac8a883bd16f214f4387416f949e29b41bb86e30b52220433c867b0a4e2cdc281870102de214445f904082df213c80288b482b3296c5378377064e336c33d875a8273295c5358aab06ee0c9c08fc5a905d100ae324802a822f171c30f80b10a6201cc47940ed8c7a19d40d2844311e202c62e380b081d33b4c28b40d38bf62ab2066c5110a0624445a480cc817b1034854887f0fca0c7c785825305c6156447381db06e1004e429801300222acc2fd8abd15962a2405e8ef900a6034c562874b01b7075c40786e51a4e036a069c0130022014c5448ab30bf602f477c8abd0042034c2fd8ef9109e03cc54c8941146a06dc622837f1d961612069cabd15961b947f58851063e0c9453181f31c32034c52640bd80262af405e8ac50e96004455985fb15961b9454480531a4e075440781d701b71c2c42883251206178419a91fc817b19c40098021002202f40f9822d24e1034e4078203120647f205ec6710026004455985fb157a2b2c3728a890042298c1bb831f10a207540798a9909ca25042fa8635146902c62ef8b751fa5004e058801300220a9c05e8a7d150629fc14583b90bf60aec3588263161502f60588011002621f42218bb3017a2aa455b863d0bf6171c3f180db0bbd02f60588011002602f445c8aac817b0044153887d19ba1e343f189510772034c05e8aaa81a718f42fd82bb0d0502f6008887d054e1e345da87db14ae034c07483608163004c05880bd1506337454040bd8162004c9aa8011002602c46968e170222047c55f8f130e9617ec77c8bb3068e44e405384b70a06144402988f511da045c693813901da195c05e82051a06146a08fc5fb1df20d1c66e888110fa0a9c89c84010fc6231425b851111da075c08b8dcf228228b2088ce69155902c608f80b114fe2a0c0088a7d002621f415387db0fc605640298ed302221cdc11d875722de3b1a08fc0b114fe004c5288a830dca004453e887d054e369c3f1851100a60c7c42887831a4e07f43ab8759197629e41008a3a8163004c058811f156e4acc1a38bb3110221f4153913914da10043f184b70a2223b408b865f1455047e00980b1023e2ecc0acc01300420044440840104620d24319411f899617ec77c80210dca2ed443e82a722721f8c25b851111da045c50f894114a603cc6438cf11d81045e1df8c928163004401080130a8e2aa444084010a72101c118865f0cba18ca009c011002619d433e867f14fa2ab455485c701622aac634874b08d22edc5a08b6b167e3e9410c81e5080227e40b783688163004c33a801115522ab453e8671004202c45db8a5719d608c2058c6750b8e2aa4372867f0ce21f6c43d88c50162326452b40b1955229f406980e901620e2c2048737148103a638a8eed0ea9034e55487590a9a2fdc52040b18c02171c37282b3105a29ac18d811f0c8a034c5144013816219e433d80e91a5a004c5418a7f15021f743a5872b16d649ac16e882b022a24c400583a5050a1e0c4284115917e084a009c0e91a5a02c433d86790ce2004402985fb02b2004c55b8d01156a21fc7d28401010612fc281890f129e23340668dcf037e1d4c8a0804514560d744ae40cd868e1cac5b584d1093205bc2fa4013802202c407480530cf219ec0ac8d2d019a004c08b8abe802733ac1a3887f081e020c25f890f1232253c0c8840f0a0610042fd931d03aa1a140098e78819b014c0ac8d2d0cf619e443d81150fba1f9446280cd0ccd05660ac8ab7156a30fc52c41599a5a056443f9361022f1d2c08b415982b2045655f874b022906468f384990016307c16b40cd923a17ec0668dcf26da1d6467f935d0f7d056643d85fb0cf619e43ee87e5118a296c288891d06ee03343ac87bf036e0642074c0b10cf619e43388021002203a45418a7f0dca) (ReplayFast.packedGroup 6 0x60c36a8f8a80ff140c288851b063a190458a4055959e2ae40928055015a02c42e380b10c023fac161807f00ce0c8471f8b8f0dc60a7406a825d070e311203fc00111520fb4212819520e221dc1c881e900fd02c600084830702004c05880c300cd056600c88fe815b055c2e380ad14bd055e00088a90906169c25180b10a8a10fc2298fb1129a133a092cab900aa04940ac80011152055c28281fb0ef60d7c2e3860102ba13b41c4836b1a4e301c161806707da13a443b415d8d0205741e6415782ae056614383a682af04942e38a5f00020c7c0208d270c020b0c0ab8c41069e038410c8689152a12e42f080c701aa28c40e7860f16b2048a0abca5f000222a4200841714e60fb41dd8019077a21dc6b7829b15f600cc1fd803a824b000424185a7094602c421f8f7b0b862d5c4ca4055959e015455c410b97ae3b045494055821600044548ac7024a2b4c1da815700aa213c2e385c91a4e120c2518c63101e1c2c9048ae903ae0d5c35a4157870e0e1451881cf1f0e1592092cac70d4e215c02a85c709463e347bd8a31074e2a5406a8c63101e276c08b83588217042c567411782d213fa085c10b01d70ed46968ad31572297c5638041063e042407590a91a4e08142e385c918c6144c9048ae90636120c25186b507a24baa085cab914be2b1c020831f01d6171c2e484a31ef60e9c54a84b91a4e318c407870b10222ba40eb816925d503ae7248ab88187301c05fc2ef002902c62418298815b2854560407f9b262bea02ac001158e015431d8e4901860e4c6518a3080ab000445486e51c92030c190839114e613f452483ed04064b2c43b401380260002010ce4d10ed006600083ed085221dc1de813d15f5004e27180590a8a27d409f8afa802302cc2ee400f8ad2152a004c31f173a18f474585c71ce60ca4290851b11d223cc07590951e5e0084058400190a600440008013001e00a402a88870011003e009800f00322a12007c001089a004403f85c70026003c5548ab50c7a2e7455c801d06622adc69686711c7e045c5a0400f8022014c03f801300021134007801981120002007c32d0b8e2b4c557863d01422e7458a85dd107a30e405f800f015a0062007c5c70c7a17742598601065a01cc00788f3129219cc29a40bf865a036a00cc32d00323fac0af885080ff004c4438000802700440298001089a004c03f85f70e2a1d5409c831f0b8e17ec55488510dc62aac27286070be102ae281808d92c20944428407f889a171c00e844d00a62a1455c80bf0033213430080ad1fd61b9c574825d0681004e000844d0b8e004400c8139063e004c75e40198002113400880130b8e34b442880ab011a34ca009c0110002113400c8139063e004a00cc001089a171c00880ab113207443fb8cf9011a126c62e8bd91a660e64052807f1b1221446f685e50bd23d34665863d003102ae2e380ab10a20de455c85c710a21ba43738e4b0c0202b457480a0802f036c52e40118002005c13882d11a0e0c840088d2d0b9d005e00b800105221134085801d024a34cc8198401166a055c53f8a59156a29b458c82e318721b1464d41578dc62b02092c89b219610f434a90cf100d042e00b8001089a34b46918001002e34b4226808d0183171c05fc85101570c7c52f4017800202fc0558d071a66185c63d889b089a171c34785f9002e46dc66984450aea0e54307885106f20f1c0ab8a308157226c2028616804319cc1ad40138b8e17ec7258aa88023068c30b880b0181003e58a8124800302ac0108013002200043aa8e9710a6015401480098bf62aa4520821d1555000600880ab00020084004885315663a2c51a85c70c7a177405080cf065a2a245ce8abd0166180400784b3187229dc08581258b8e17742598feb0a8202c2085cab300a6028406786710ce608b467f8ac50216293208fc63d0055002600988570022008400080ab10a61df4004811f051600aa08fc77d22ae047a004ca7d1552110c2e38feb065a002458a85df0bba240c00784b3015a30e428d853711e60494058400994fa00242038c9b0c322eca004c0530c020cb42e38a7d08860d1c5358125054e22040ac8aab1342069418e8009040a179c2ed844a82b321f4153877d0e4214cc4b58e9715190496300832d0b8e3fac53e84430ce219f41168aab1f4a2f8c28884b1063500ae33a85c704c622f401585dd0c3e0a9c4d084950881047e31e86750b8e098c08f40ab90a602aa08fc0ed117902ae00080130022215c020877d01562a245598abd14c601f42e380a10c7a049418f80d7019e104c2ee883d07b212ec46c831b11a61c12055c0ab256622e42a340ab80821df433a8a7d1552295c2e3831f081a214437182ae8003214c00040658672280c4e940398cf219ec45f81b68003004c0108011007200040558a8914fa29fc5328065150236944b280530642084a055c021002600e4000877d0022215c08f8ab3157a01f453b812500ca2b140299271060a02b475983c7067e422406780ab11b238dc0798cff1531047e010801300720004008811f080e14e495b840f0822145c029815914de07540b7c6e30e96029c69382130a06076c32b411f8042004c01c80010efa004408f816f00a606444b282310a4d06465368b3704a61d2c6938b7722723e9432b416f8042004c01c80010022014c0ac8a6f078e)) (q (ReplayFast.packedGroup 6 0x348a075c041109621340ae80d5067e1c5c83b40c183a2002c3b38001062e229c060820109ca2e945ab80eb0e26211c94f85b5002903ae5ed89930395014606a8c0d0c9219342f08371040a20f402880e5021d03060e8800100160c5c3b380eb018209cc45381b500ba1e8431b862d1cd634cc3ed8713033e06dc55e8acb006a298a0dbc1b7155229641498a6c836f171c72481b6836b1d5400083170ece03ac0608615036a03040ed41b5836a07b65548e8b145506d62e381b50cd6295c7458a1e83b71d9c50188150c6613ac0e5894d05990746000827303b6074455e408b8ece022c5be41db8016000400681db234e0c5c3b380eb0d4e0304139885703a22a640598acb14c628d43ab80d518c6203c2f089db26de171c08b41db800201741cb82e483a3000400583170ece003407580410182229c5018bc1006600540e3869b062204fc0e88a59145603540ed8067082e1c5c2f684590d7a1cfa0edc00107da0756368848a81170dc410c808a827f00040e384830a8a17b409f8b8083a3171c0da866b047106d6372810a81d70e4439b804b17f1022e0fa808a8183000445387ef0f7a2692058c60d01d5002e42981d10002002c44e81b501822b8c058844c83a300040058581018106fe5549199145506e62fd83b0818306d400581b91a5a030422641b98002227464a8c7713122db2097caa914ae04bc55541b5801609cc000400b80162b3a0d7c4b50bc506568628a6a832341745144057856a0354745800108a2215c2568c0d162a3b242f1884b0b92137c28184bf124a259c28d894f07ce07743a280570f721e3a0b7c63b041903ce28c84710ac1002e429800101e605bc0058023a18a4c9a005c0f302de008c0c8824d155e0d1c39b800a832303cc0b78023155e093455c83470002141486280fb15a62b0453989ef11721b8c31985ef0bea18442688da517722a545e381fd190d05be011815714622ae455780f30002114442b838702de13f452493271da6080c0c88ac724021ea40fb884f070e06d406d41919d1606ba0b7c023155e03cc1a3824d02de0644005cac715722b4c1da8ac124120f4c57592cf17720b740c9800b03c627e20c8c16f158e28c41c38023155e03cc8d9819482df008c5578a31070e2ae407980010a0a2b040c88a73185a25946d2816e836f33bc55641b380021094838414f81f606cc0a789ef141906ce3088ada835f000421289bb1b7241c414d809d035d06c6000839107da10944dd8d6920e227646588b3d054106be0a58145002a2bec037879b0b4601620c8c00107da05ec00c40f3804603cc0208a5f14e60c9c5578cdb0cf605940d740f39572064456386e500462abc52f80f300820c7c6d381af032a080427e91d51491065655c85fb074e2a5406d8d27101e318c25c864d1021064655c802314be03cc020831f036200640c884fd1492065410182db158106c63be8023155e17ec08f419595f6136c000419180020fb40dc401980020fb400c417b8b8e18f43104169982a28ba079c0f31572297c5248c15146103ce07980230e2a2abc0b4867b0cf2010455c8a5f158e28c4372831f01aa2144201802703e505a60208ab914be2b1c518831f110603548349057188a06cc43e82b50fc6186a079c02302f634cc0798169155e0644338867b032a06be0208ab914be2b042018212832b2d0c6e882ab129a3aa422981d8832305ec703416982d219d470341698e2a171c0b4417b8efa008c00083ed032200660bd8019245603f631980fd0e31064638a85c7023e05a60208aa914ae28a4591831f20763112079c02302d206445578615032a06bc079419580462abc30a81950a1203cc33881cb0bd6253425281d8832b2abc07986711b0e1512079ca95157228c42b981b301e50646011804b02d2064438a8041032a18ec0d88067155e098c0b28a5e8363008c0b4804b0322185470381af8ce206962f585ef13ce25340ec4195804605a402581910e2a01040ca8067155e36940b28a59143e294c06a8ec11d6a03ca0b2ccdb15ea105c33881648347296450f910714a5065630a81950ce2381a0cac26b0a8a279c956419180020fb40bd801910ee136c0c8846f08e61b4420a87a283231dcc00083ed1ade36e4838821504f61204227401982f600044328afb074600643c98471002905ee000853d0a122bec03782950a3905a651885c71d160c24659415fa1be1b420abca310c122aba011cacf10a6008a061c5ff152901562fb80eb234d008e06180011152008c02a81cf07263e1407d8d8907c215746868fb7238903ae609859080ab20a402a402380aa17dc0a9859902a600041c888a901d61b5c331802318be15720a9c00105de00ca075c001072216cc2dc855d0045030e06180550bee0004075815702a6180c2e3815d039e4c9c00088a902b21a34287817b0db5054e00080eb0186055c02a85f71152180c2e3815d039e0e5c0a98e070ce22fc42f586df15f60bf44f38593268d054e00081cf07da056423a81f102a505765168a2b142a287a075c0eb018701542fb80c302ba07b40ac932682bb01542fb8ab914be2b1c37285ff063e2a542728b3505e1056600088a90da236e48388d4b02b1030e0618054824b000445484830b4e128c17886d70ace1292061c8290bfe080454a405590a60152058cac7158229cc2e38bd0815b) (ReplayFast.packedGroup 6 0x3400d8011089a01640058001114e3b4c03383ed002e0174368846b09da2f0417685eb0bea185408c811d091e0c5441885b10c71017600083ed060e0ef40a28b80802f01040068dcf1a5a01e402e885101460c7c00b405d909e042402e921a80f334b44e8405d8b92172c6938cad01b6318c407852104061934408893d148a3b2425c84d718f101660208aa91482295c55682030eb20c7c37281088023002c02c801100a31c544a0875480230164028800b02a6003403c8e1900ba18f42e38e97002101e6028800b02a60034769811f0002114403ac67510fa1f8c1538b610c7a171c0508c811fa6187c1318329015e14c44de405980a217ec00d80410016054c02880590efa003442b8075157a298c5268ac5063e0cb430088b72292236203ac00b02a6014402c877d023d01660068dcf00b2017655e8acb0372293202cc00d1b9e000433a8cef01422f94680817703722f5a028c00b02a6000400d800d1552295c18f8051155630d455687bd00ba1fbc03183ed09ee10ec122815f077901462e3801b14ae0c7c7198aa88037214c000800b114e0034044807500b20fb421289bb036643140288d691306251c2458315054236148d09245003605f431c87a510622f0403c817b06cd01e65548a41116e2aaa03ac00b001a00043de805907da10944dd81b30c7235bc04e829b02e240440a68ad7048e468202ec05d157a2acc5268e1914ee0c1403e863d0b8e3fac37c80d1065a2c54747890280bb1df49918fff0a2e047a02cc00b0112003402bced300cd014600088a707da10944dd81b7028a052c1c98b8103a618e424583150b61009e00083ed012e0d0a00cc4e3027d004e00087bd09060d0c355801307ea2b5c1f9400d90a60034060800b02a6000418b88a7004e017400c8d2d00a2015c5598abd153202cc3aa936d00b203ec4f780750b8e2d3a02ccacb14c60c7c4078b3918c607f4408864d03be075a02bc00d0002002c453802700ba0144060801902ee0c5c02c80fb218a27bc02b80758c6617d46a29141165a00542c98df680af33bc02b4059a6da1d54000817702a6215c02c807500f22ad455b8e03167e10041834079800205dc02c804104ea21fc33d8401060e019c6998af50832084c52d407580822aa45558aad151a0c2452b8ba1101e318c693831f09a62ba44088117067d0166677812e80a3053c1d94019804e0034060800b02a601e400c805115662af415d8a9880a3002c060800d004e006403c80010efa014200cc07900020e5c02e8153062e229c00c80eb0c6601645ab89751362123c5e585b1038607241478ad701f606846fb40518eaa0144862811f00af2aa455585370411014608f812e804f0034060800b02a6000422888570e2a015c03c8d2d00ea1e945c08155004e2b2c5598abd146a2b141c380d50e96254c0cc9145101e0cfc2e98e3f0959009e00581530182003402b807900ea2e043ea8001062e1dc44538ba516ae1c5402885b1033e068c033802726822962013cd3300822e040aa87a51a5a046c42885cb042e1d2c52d80271459046e55593670e96046a0d1c39105de123c3198d690a89067e000814507461a5a013c31f01aa4dbc1a08027056a1bfc3858629063501d600083170ee2229c5d28b5700ea1dd443b8bf305ee266a028c00b00ae01e400083170ee2229c5d28b5709e2003438a80c11a5a003400581530002171c028839103622f2c2008b6126cd01462e3824d0082067c0f6874b1556296c0288a2c833f171c696800110a2482c699866103330c9410b407980020c5c3b888a7174a2d5c3de8075203e2b5c5ed899317b9015e060800b02a600044538057157a2a640598a35158a4db4659900b070e035437185cb0c76066202bc00d0c2a1c54060800b033e01e402b8001114e0e440d88b5f0c6617bc2f589e704d6076429e8cfc80af03049b68041001a068c5548ab514b22adc515920b24220dc49b790571dfe2bd402b41a381824db4696800d0082000400588a7034a18cc1d18d3300ce214469381091d6a172c3858205107a075c18d8703155a2f5c3249030833f003430a80c1001601e407586330bde17ac0d2810113ce2b5c80840eb8f7a00043fa92f11cd6312a03cc00d0b8e1c540df88b9151a2c8c760400d8016003400081cf00ba0e5c30783131fae27d2006c00b000200340608153114e03ac03c8d2d157a02cc51a936d036a32cc1c380d50906172c0ccc21708fe21da0a9c02d000101e6075800b000200340608317114e067c1c8815302ba01e424185a70a8a279c2fa82ef036e33f4386801480f3067c0a980c1001603ac00088a7062e0e440ae800d234e068c1778079002a20ec2db84470d92066436e40798002229c1c881b708b201e41908816836f00041f6866880f3171c0008391001a4db46968079156a2adc6398e3f043243e453640798b8e0004006810b0c02171c0008d271c7e0b0c03c863914dd068e2e38ebc833f03040058001001a03ac69691a70fb2171c0cf88510f4a0c7c0d1419f8002171c428920b1a6618e431d87170bba12e451240eb8016000400680c1062e067c07587d8836b02cc13b8a34833f00043de8317114e0e44177815d15ae00542db8df682bb071c217848c81d700043de91a7114e03ac0ae8ad71bee1e6c2de85b70a96279c4fa8de30d9617c20aec09302b2)))) (q (q (q (ReplayFast.packedGroup 6 0x4b7a0d1c001225d0686000933a833f00049164199800248c20cac00124e50626000931e82f70004710417780024aaa0b4c0010589057e0008dea82b300045644153800222b20a7c001115d05360008a60827f00045434139800228ca097c001159904b60008ac2824b0004558411d80022b4208dc001152d0466000866e822f0004525410b800229d2084c2c907d221ec1a740e39156038a052c6750149034600092ab167e0342083c67103b103de319847103b103ae31981d881d3000456180a70a062d2425f894f159248c46ba849918e5038e91a8a050b7a360a04bc8ab15ae20fc42085b7012d036e00088511c7e0c7c3a740d3900a109c65740b9847602e486f87850ae103460008a8714ea4aac09640c1800629ca057c0af107d02ee53e8a57081a058a05cc14b020213d421c8a07035102de0008a8714ea4aac19083c719d62ecc37a8baf05aa25a448e8300816713ac2fe917e815f39ac3cd40a994f2235c52940a59ac218fc3d2823c81472c6c00a409f839a003204ec29b01f9025e1878014811b150c0d440898b8e023203cc837233d01860ca8a2880ab22ac0e78b290ac900d618b8b0911560e440ae81a7046e311c0198c5e804f18ec32184a31ece005a010c1451b760eda00dc653096a402a00cc3870bfe337c4688ca3196621442558323064a01cc28983ff07c6062200bc4a30c1a16fc50586d90a8a22ac910401389463dea008c00110a900361f581d4801722ac18b839102ba0182000c8530016000400888a9001a005c3de8013006a015403c801914862f9c2e3801b0c7631546a58ca3062a008450e401b8022004c2e38001006a019c3de88a910ee27d41e285551a4e38fc68b833f0dce02e200cc001002222a400b805500261ef400d85c7003218ec62a8d4b19460c540108a2a8033000400888a9006a019c3de887700320f140134079801a1d241368dce804f0c847a88fd08037006c00b40218176122c91c80888037000400880350f7a027c454800d004231546a583150176123c2459239004e00046a5831518aa22a43de80bb0916006c35f842f0d962b5c3644021800200d4033832104061ef44548020806b00043de863902b2352c3f98ae6804f4644188839c8037000445486bf0dbe16dc2ae40198f7a0004454887713ea16f47eb86d7038e256c23d850b0029005e00080111152003400b802700ce006404e801b1486291c07b80788037004400b801b089a0034000803519722b2c1c28fcd012e1e941a1409d8e92373c16387130b7e02a203cc6e51a4e0fbc71f40358022005c02a80190036120c00088a9006a2adc04b834300f211645c08a59039a33243678ab5002a0c3c245921d014a20bc3a389630bca1b8204bc011004e019c353800110ae0f145ab855506423a3c75a833d067e07e427f8ae90b0a3ada03cc483000222a41a1845917020734367855d091620ec187872280ab00341c240358eb2004401380670002349c75a82031d1e345c67683c512063ea41a1401b8bee049200bc00d0002005c00d8055005a293200dc017000200b455e4017801a006c00b8a43006a291a00bc01b068e010400080111152015455b920b0b8e005c53683ed00f2073c04b4079802200041f68347241622a4006839d1a4a3af401785b70ff21a34364402f8da200540e38488802f00446648ab500f200bc54785ff166a1bcc3788417002e0cb474784b517161cd472b83ff0636087c05b851a805f184c017407980020044353845100b228aa02ac01b000200444548079039e01541f68097928e022600081cf1152183c18880330b6e143c36440558022006c03c8347008234cc02a8a710b8e02242fb9247005e3af2044c2030b8e1d646938e3f0c023a3c3b48340805f00040e788a9005e16fc3b28c171a9611647934079806a05a202ac3471a6630d200dc011001a000402a81cf003601e451b401b8022000402a81cf001a006c03c8a58803700440008055039e22a43ac801b07da251c04480970762297204bc5f70bfe0f540f88a5281130e4c334401b8022000402a81cf001a006c03c8a5c803701540088001003630d42ff8d330642299c1c9807080f30e4c189802f14110156008800d000201545218a47146e1b942e3885117ce10944dd800d143a012404486ae80ab00341c2801100aa01e455b8a711f2a28ba03cc01100aa01e45158abb144101e60088055001a0e14353800108a2025c53680598642035430185c7194619143208e730bc23a3c1a086d5123623e47d0893901c606f41d74055801a01240008055156e297451785c70c0610944dd80890215015600083ed115201e45158a1f0eb206cc1d891a700aa16fc02c407980f2296404bc7590c060ec203cc5c700f102262df860301aa00041f688a9194618ec31c84591702178441d81cd027a12a44a3848b002a20c42cf852480f3000421283ed1152328c31d863908b22e0441d81cd00bb251c0194059928e1bf40e68b8080371d641d8401190a6004200bc5c7065239cc2f085dd1d1e1f02008c00b0022113400d800d002e01f438a87550272250402e805901d1017600680d30bf62aa45208c511555005e0058011089a003400b805700b300040838a0100b9005e008844d00360104006800108a2215c00b8abd14c6293470c8acb063e080c3728cad1c7e318c0fb8704802f) (ReplayFast.packedGroup 6 0x1d7c3f787bb191a01841b980650e3e141c62140838eaa342c38a40798006293c0fb8a7080c31d7c3f781f28073008401c83eb22a610ac21f87f501d500e603c80ef061e18ca003c039000e230c08e40078072001c7698061155604945358a7d14820f74898875310be295c32a864323ee3e944c7807d1559018600380391da617ec030819f025a04fc08b8bb901da3e9489c8753010201f40ac81990dd62cfc66e84010ce2033203ec02100f902060df81a280fb26ac07b818880c317ec325812b038100e600380110dee11440308ac5023a2acc0d98a4d24e201f43a98cdf10b6217c15c83c5066600e4565821b16823eec4e0831d0e16161448f8fca80c311440038ed30022020c555812514d607ec3dd80610562027452b85a90b8a0832030caab14821d4c09284510c0617fc0308a57227616a42e289d5044a0202041c0071da611440088083033e04b408b8bb90ea607f43a985fb177211443be87bb01ba047c0a68021063e088c94a85c52092316c20084df0a2212fc25b80a3123a250c47687db1ee23d9443e87310a021e0c2798cb303c9020e0038ed308a2004437b8c1d0106192c42f83c5057217ec37b8dad007202f455f8a4503f243144e08a2d01aa11b43e140bd8c96217c1998dad057217ec764826308a21bdc05e82051696056a05ecdad0c96217c1e282b90bf63b24228834703b6271c05e85e3218a022205ec7a50dee12a42b1871f136a1d240ef408981aa2f5c5bd8a1c810717ec325885f183a0ae476482631da628e44e7875316f636b44da8563187617742f1884b01aa0cec4c585788103137c388890c80f30084077897d08d618cc12586d10fea0be2003c0110dee001c562811d156606cc03e8f09162a301453b8a8919be06e442f82b9078a0ccc01c8acb0dd627041518b4111ca251438580890b9201e45318227069e316c0c7842301021f841418c4c80731df44da855f0ac61ac42ee86710b8e03ba003c24d000e053c08380391556049453e83dd180a217432986550176245c46b8fa5175e020c6348aad02221bac49689c10d6e1f1446d858716fe1e440f1822a8107049453e8c050c860044010856d031100e60038107074209342fd812b025a04fc5dc80ed1f4a44e42888083097e12dc488890f128623b401c815903321bac59f80bd19ba126420081bf01d22dfc3a88fe9228212742ee83bf027100e609f83a101da053c1268011004215b409f8fa5074203b40c481bf029a220418f834f00720db20c4c9ab01fa00540af8439077904ae00886f7183a192c42f83c505723b2413183a120b2337c1998a81022a41fc93586eb0fba35d40c441158efa047c4da80210abe158c4be86b10bc619c406380d503b2288c2298d6a820f041c092853902c629f2083c24d26ea02da04ec7bb084a027206ec4250efa1eec08f809d814600843ed8edb10fa10fc0834007800e027408a8aad18d2049455584510022044443f81930802037466f8221125a124418d88fd037a04ac52b831f0b522d043e281858e16089c5bf412b874243144d7806116464b9a06ec3a1062e1db430187550e2a01841cb85a50f6204ac04a81850b76037208ac09d024a2aac008876d0f7604541048a570b521714158820d8042260420080a30fea18cc07e820d01dd028e010935b0f3a1e6c21583e5053611c41f580a284131eec134842500da01e44eb87a304ca454a08ac3a1062e180c3aa871500c216943d89044813b0c5c008876d0dee08240968bb9013a05643758cdd1aea2cfc33d84010426053418f9049022a214425f8c7316fe17244a1875109ad084e036807913ae454c29f84e70986129a04ec5fb0efa1eec08f8021013a19c40778545041b07642b59152813b21f411e87db0c7602743ce42098bf60e8418b8451014a307432587a510be08f41e2867101de01e4102cc1d0c96217c15c85fb1d92098c66f833303f2056c37587dd167e06265a081f703d224c42e4894505b231320adc5fb0c9626d452e8563187616a42f180d50af101e621290c500f103be010804583b211c43a04007800e286c092400780221bdc0228451049a03bc001812d02b2066437585fb177236944b28b3f15ea03a404184b70a0605ec3a8890711da2334003811a81df0624085851714de29c413186eb03ee066c33c81e910be2cfc0ef893b09be0ccc3a882dd21c62142022c0110f761df418b876d0dee019c1908003025a17ec08f8bb91b4a259404184b70a06241c47a88ed119a03bc1c88007097a1fcc56b855d200d001e12684f1008a001a077c14d02f6395c57a905102b5001e190824d068e0d3409c9069046a31141e780ef000e081a0f4cdad043607a20fbcdad03ed080e9318917150507f60ac8cab03bd07ee5558aad16f629020fccdad157e296c0fbc92d0436074c18d41e78cea18fc0f38b6083e71eec25e41ed967e05620f4c92d0635077e59f8cdd0c4e31ca0edc425077502be3f780630f3602bc73587ca83af1094862919f077635a40f4848a81a7034c0eac85b1ac218ec07e41d39b4e0b2c43e887f0cf21a92036c9af05de3982000c00100d9074600086988393000431141c38002154a0c2c001030901ee000807a8383000499c41bf8002268a0dcc001038106de000874c836b00042bb41b3800221aa0bac00102e906c60008de8834f000491141a58002)) (q (ReplayFast.packedGroup 6 0x4fc0bb83c70b8e1bd422e82fb03561b645a081590f762b5c2324027996a042a010c60d0b7e22ac7f886d7039a00cc5d4830f0d450036008800d000a009c010402b91560eac8a98bfa804f1d7c2518bc1004e10b4015814b0df60b3425087ef0f7610aa015c75f0b2e1a1a013c75f1782128c0098a03002a052c37d81d909421b0c6138ba9223900860268005001a009c008875f0042286409c813f24de042a010c60f0041009e0088a19021600ac0bd8011005605343af80270642004c08d84a30d4e395c39a80e1043217642fa901700ae183c26887db0e26045c09c888503021d7401f821f0b060f5a01cc5c508062602015c75f1782128c00582490aba10b40e3810108920232013c0130bee469c010c869006e176200fc8ab0ebe0dec19c401790b61e2431d866c801b007c0028011002e2b1400680050946047454483dd180a18ec2a2802115961bac0158f8d004e28d454c80d506b20062015ca63036a0c7c2ea8b40801b2b1403a800d149a1d4c03a8acb0d4e00ac0308a99234e28d406a803f1e963eec2e683af021e060c1eb85110a06134c3c18664802f01e401c80050946005c0968abf15020f7401e8a91180a217446b86550546296c7c68a2d20f2166c5e9403d950204b446b8c05004e296a00bc079007200143538077027e06640ac86eb002e046c3a8887d0e5613547d28137167d005e00280110c1a1dac09f84a3187e2cfc0a684011ece119c2ec8139002e02c408b80e10c0608d43618237061a00f41074077800a01e401c801f0742004437b808909461a9c04183471f1a337c03b8c0515e63e9448b863b0ca609ac29680970dd61f744968cdd13821e443e280ca812f28bc4da82b7013101de53c807715050226002801f007201e41d086a701060d1c013907f10be02c41108b3f19ba0b3c0c9888e8107337c70b807d07ba2bcc7d28baf13020964101887b0b0e162c375892d1382032c3c8407d9c2e337c5288a8324d60c7c2018221125a2d043e28185063501e60028011003e1eec01084a30a8a1284361842b052a1f6c9824039803e00140088075001a00e4522812d00ea2afc22886a7005601845488a2d19be0884496807c80eb1eec18586d101462b5c37d847901e61b0a01cc451003e0e8400286a70022128c015803900c2469c006807502b204e408b811b007e1d4c63c8d21046901d666f808900ea0cfc1f180831ec628f452380790ea21bac2e290a90451020e5bd8a93145e006c03ec3af063a23e44364079947a291c03bc7510dd6029c0ef4075909e177c31d826b13ce17d4070807516f62a4c8048a2e80eb213c4268a3d00322872006c3ab0eda00348a984a117521322030c4a31156073c8e1860f0db616f42db86c322a61b447ea403989461eec01080391db611e42a2401f803e013603b811c803f001400f8a19094604fc08580b706420f1c126906901023e3409c401f80220014015804d003e04b408d810b033205643758751064238fc2e485cb0e5a12bc10c80571b12045c0ca82e11f0a106c09c8885030e0eba02bc02b1156128c3b6831700ae073c30783970db64ca43614057809604e456c8278803f0044002802b009a114400f8051800629bc51c8b7b14e1007e00288ab00220c5c02887a51752073400f4051862e00443b68005115642ec3ba82f705ea2224025827d04f20e440fa80031a663114510402b9156128c505802b09422ea2026c011000a1eec01586a7143204b408d810b12ca01446c481171cb201340a689811f0a42dc1d7813880a31eec455876d062e42ec00387db038e21fc200817b07221232015c8ab0946282c35183150d8500968a9806f051a34f2006c317075622ac8a9868b17520734367800c803f278c80a825a800f1eec04b4005800a00940928a7d2136009409280051566001c00880030176007c5354025800a001c008802500a219d4030813f0bf6028431e826301ae033c7e991571d9204d44788b0e804b001402880070056001400880251da6042c0a7875f1782007c3fd81bf07fa21fc3ed80f4804b001c015800500224dd40a7801f0ff647dc3d280af0049007e3af807d049213d400f4025840600940f481d314a100ae002802b00a3341408e402b800e0014015824d016e014409f913900221d7c5e08a03002a18cc0a5822d0a8a06fc0a6863b16ee21fc18f8b1508421562015c0110ebe1bdc9ba80511782280c3198015045a052c2a281d90c76057c2b5811902aa216c42f82b9180a045452881f7040500160038005005604940308010805700140928011000e1d7c0018a6b0056027200fc14b035a007c166402b824a000c535875f00f1001622880070022015c08e80830cea17ec050863d01aa00ac09c807507420014440812902f5020e02b8011000e1d7c0418ed3013a042a041c11d0ebe020c0858079940618cc03c40839b4a0594317814c80af001c008805700c3020c15840578022001c03080570ebe02765e0842d0da21a1c04884f500f1003e3af87ef06721eec1b9879b138e47d438f8adf001d015e030805680cb18fc33a887d054e098c764819b0a65018600880070ebe020c03081b3185e216c53b87a514060ac40e8807880c3004404183170ebe029403080650c9630743d28a03047a19c403ccbc10da200540a581d90a8a05f42b5811880cb18bc03c4061862e) (ReplayFast.packedGroup 6 0x1c7a007c057001e1f6c1378d2f10fd003e39f8b9b04321e64699834f196d002e008875f17821c4c00a8249240a48745fa86a918ca1cfc501925524a208646c483990016003c00f8ba900760f0a00fc75f10860674133400f9a66003c3d2806713c604fc9368138801f34cc008875f1086067438f81f503924c244e2400b8ebe31943078037024e17bc06c8ba908c9001e0088005001a00040038021001600ac08e400b8022001c34881c7012222ac3af8bc100161b44350803f17d6003c2a4801f073a00bc1e283eb22a616f42b7803d1752216201ec85f20ba04e200fc10108921aca005c011000e0144228875f0d4e1bdc00f803d021605640238ba9004204e4005817b029a022c02c811680171a440e3800b085e04045f58449027606a2023c011000e01443af803d023617fc2e3810b0642008409c80d50bc227cc622403d8d221a6c158402181221d7c5e08310800f22ac3af8bc10e2600541249205243a2fd43548c650e7e1c741878a03129616f46c48ba902ea267c1ce860f006e05aa000c007001a0124003800d00ba00040108181000e00f4006800500c204fc08d85c70bfe2dc419689a11f4a2f8c28188f7123a0c6c1ec80470272183c0268c130101011e659859b1f650006003800d00ba0014008876b0b7e0084003803d001a01cc09f8001008e01d404040018b8e18340c08001182604e40a6860319460c7c322906910a225841ec86ef13423e9403f4075873e01c2039c0050042001c006909b00e901c6080843906c5011e34880728003183434881c501f2011c36c800100e101d634881b70b8e328c511807381f22e12038c4c52642048a010c007001a0084024c11d21362a22010c007001a01740248021000e003400286a700c204fc08d81171f4a110c5f188f70bfe2dc4196831b07b20bfc0ff8463141e06ea030c643180a29e42ff82b08093001c006805d0042001c01e800d000a012409f811b0ea226847d2844317c6140c47b891d11d6013409c860b00c20d1c1ed85c716e232cc18d84ab07b201cc8344061827e110c4d081bf029a0db4440831f01ca2584084404d827e093435381050f5a06fc0a687bf063e3acc0dd404980e21eb415885ff01510086002860d00221dac2df8007007a0034010805d00c20e7c024852909c2137400a807501020014026801080eb27844f2406180ea093427886f700c204fc09c81590b8e180c06a86eb194621443208323064a0c7c2f08fa51342110c46e89f909262dfa030c6430b8e328c84d8a228043001c006802100bb04b484d8a8080430044002800d000e008401e805d022e02043a980fb07c2005421b836904320bd465781a680bb0044002800d000e008401e804d8c860e846028a3b16f601d483f40218ed616fc508835509c20054010804d025a2a049b08162809b01340df81ec809b426c03e40218f764592003c007023a00f40068005004210a401f802ba21a28d2010c00700220014006803d00422a6408e88ab0c86171c2ff8ca3146a43140e7802b17920cb44688b150bba298c526894709560c7c1e2891b0679001e0268451007a003400286a700221bdc00381810d4210a401f80710272046c08b80d50b8e328c659864509563d2c03b83ae807f1a440e388ab0c1e03e48e186db035216f40b881c2800f0134228803d001a001435380110dee0174096811b0ea2171c2ff832d00c2012c09c80d5196612ac0038117075e00fc7a58235030601de0de807700e623ea003c76d062e001c0ac8b4118e60c7c10c814d072209f2030d0c500562f240ca809500c10176026803d001a001402e8071a34e0ac2030cad711560054368830f013e2ea4071405d9156183c0e78bc9061e251c0b083c5166501360028011007a0034010c0510ed622ac010804d00c20124038805d22a611dc7284061804218343b585bf115614a426284e103860054187809e80bb22ac92981cf00b90136010860d11560eac18b8b0903860734287809e807b0134030803d0302003403c8083025a04fc0bb832112c230e411781a512ca26840ee81331379020e001807980c2009c0064061807a00140e388ab08a20604049800d0d4e004437b80610642000c09685c700a2046c2ff8b350dde1bac3488159065a1eec03b81390c1e03e436d85f30002279c0b384ee80ef03546598c45067e12d415a831d08fa23e448381bd075e081a028c8ab038e0142030c1c71156042c03080518b7e1a4428f403d801a001401e805114320474096810b12ca268403b813f01a2110c57f4077825a046c08583210c76171c2ff8b351946177c3778139018e02d4741814c80a30034028811d1e5229da028c00500220034028812d021601dc09f8177078e117422d85c706420cfc0678e3f12c21bbc290886080ef171c190812d0ed6001c5a0815880a3001401e863b001a000c02840758ed616fc3dd8ad70d8e210c0f882eb0029014600880270ed6001c228805118122cc201ec04d007a003403a812d027e042c0bb8321034a04c44d089651766187409980aa807b0134228803d001a0014353801100ea04b4085811b0642171c2ff8b350dd6056419680070eda362408b8e59029a3e1409c80d5196600fc1b784b5015a08d203ac03d001a000c030d1f30561015e934811c807b0134008800500421834006802700060c843b585bf025a))) (q (q (ReplayFast.packedGroup 6 0x15e200dc001004500360008acf00360014008862f00061d8c37b80010e422abc4148a5f14e607dc6d68065063e2b1c010929103aa00344da401b8002006c567401d82922aba00dc005002218bc00182010ec600043908aaf14be2a5453981f70c0a2b1c032929103aa18cc3d28484800b0004002812e802f128c7c64015802a1b0c23c812101e500263ed83b5195e356c00482950d8500562518545028a03f40c682990049002637d829900290016000801714622b04004838501820e845248753004e0014353845101aa0ac47a5844d09462b3c5bd8ac700362a5400e8a5f063e088c82b85a918b6089428880e50f06230200ec4250039006e06a8f4b19be0ebc00d886d11ee23e4385831d18ae006200ecb851b9a07c405884d109ba32bc14d80ff0fb6385469e872b03ea0f147fb4017820a00045608009070a29243a980c1004e001430790c514be0c7c11189d5252a368462d80e1031e0ac422684a3159e17cc2d4822509a212dc288872f11da0c744258f530ca6177a004c00100120e1c518802900810026126802700022b0400286a708a2000c539800914620354158801700020ac42268acf19be28c400886f714be0c7c2d485c5004200743a8801b005a013a00ec3710b8a16a418f8cdf01aa00745d387e70b1600bc42585cb0b921ccc1138901040d00be66f80d519461784428865312720b4a016c7e7014e35ec42586ed08aa002a00ec4b70a0623f446686932209005e1c884250f9201b429f818b09ce05bc25340098002009c0168001158200140088027000629cc158802f158e1bac1da800914be16a466f84a3003a4d4c4c78016805f0e5c0e784870f8e3b6436183eb02fd00761cb81cf003900a600190c514e5009e000882900020304002802719aa2b3a013c10500022b040138385018229243a98451218a297c11189d50b52171411285030e222334130804309e2030a013c005002200044148397039e030c00ec76f01e20bf2002c001000a04ba005c47d07fe241c013400580022abc228800b000a007497780011582297c5248a3102ae0c7c4ea8029005b2b3c015c2b1089900a6111835301ca039c94a8753044a107446084df0e22017c7b682ac803b000400e8aae804f081c042851a803b00740008aaf00022b3c50c8001001600142fd8dad00222b0452f85a917720c7c0fb8da7158e1444010831d0c9e216c2af8087001900861f1885d056e2712006c5550c9e454c42d87a50abe09a4358806f0ce205140224005801600142268431004200343218190801b113431f885b10be1e941e2800d00f635bc2869019133a201a010c0050042000c5358391189e01ec218806d131245ca010c0050862113431f885f078a003403d806d1606016c8b94005800a007e0008acf264e054c0eb83c525f500160008acf00220d1c005800108a22abc0ab800303ce29cc212806d13ae11ac29f84e7000a097a005c00700022abc005801d889a17ec158400d889a000431f928c801700040978001155e002c0008acf0bf60414228864b10be0f8c7648263183a36b400886f700022b0452f81f70b5210cc4da400b800e00268628a18800f04bc000c0010522001c000804123360e12003c001052200b4000836b000e0a44455804100aa0e1418b815d070e04e4008876d0756002402591a722ea36ac019801500de0ac42db84a112c500262df860d1662002c01a871b0579001e003800100a600241c2831700221db41c38a35145204e438a80a4800f00041b58041002200241c28053062e00343b68007009618548ba86330bd617bc080925a800f00040208053070a0dac18b800d0016001c08080ff000a14fc05f400d84663282003c0070c6617d2005c4dd09c215744eb40098002010402990c501f6001c008836b070a0d343aa800900160ac4092400b8eaa002c08e812d19de1f7408f400b8eaa0004029845100820d1c00181e714ed002615f83170eda03ec31985f51cc615742d084e70b26210c5d4814302a1001e029804113de0e12000c0010012227c0038011187a003400587f703d60f7c10c862502d1002e000800d003a0564005844c801b0004004889f187a001c2ce4009801a000422f8007003a113400f813f02b2049408d8605110e053405080cf0011007e000845f001f11343aa82b0801b000400e844d001a001c000844d213600a4158400d82b2002e09686eb0b8e036a003c02d0001001626e8dc0800300440028001001a001c0058021003e003c1cf86910ebe2fac0388f7b234e0244017802b0fb61cfc10c8b07004e1e9417983c510ba04fc0a6831f208100be158811c805721fc15881be804f1d7c583832b0e3e131c0d882f2803f00440028001001a001c00580210ebe1a447bd804b001e009c1cd820b0122007c3dd8ba90f9e36d401787db104200ac13f871b0a4500be09e8c651d5203140bc809a803f012c013839b0416024400f87db0fde00ac275808f028100ae7548147018a031c06f8173036a34240d44027887224aa00fc75f1782319467981471d52031406f817900d6152c263871f0f3607ba007c011000a00040068007001600843af86911ef6015c013800f17d60e7c015801f0f4a26cc09f926f027100ae80b87db04de04041b2401f801e0e7c10c873b003e34cc65b401f820209041b1924b01be01ac03484c70422) (ReplayFast.packedGroup 4 0x74518860b0d3a00e406a8cdf078a0f8c200841d083e0dc40108491063a23f4288801b10da2e1c524810d0ec6007c07087db0bea21f426885870032002a010c653035d00663ed86a707fe124448288fd040e21b40f081dd02261e4427c8ac70bc61e1431d86fa801707d430586f709f612a424b84b50e3e002c3d281e110b6174c00c401f8ec60cdc67992c318ca2c6c8bf401d8c1e0bc42ec84eb09da03e424f83d50da20a5c11f80c90775006e06a8589075d005600280110c5e00040068be9218a28c488690c5146210943178a490026005454a80d5201203841e68449257e02ca006c001001a04ba007c6a91afa0072006c01f001e0014006801b1be200aa00dc041002200043b086a909ca20343a18989043234c452f400f8036003c006401f800a221c006401b800a342c008400d801a0e1400d800d003e0e740108df10002001400886f702a62b3c3908aaf17d2297c5248dad063e41242e281f713aa2354563840101a61e944da8063055206ac22b401f801a007a010c01b000a0044006800102a62b3c3b086a909ca1f6c3a1887f10fa0bd42008671003a0e7401884570396065c081401d89ca1d846418c9d0be9006e0068001159e0414002801108a2006c6858001155e297c00e8a491b5a0c7c4ea8da7209215fc32782a91d92)) (q (ReplayFast.packedGroup 3 0x2400080b90ab5002e004800f00210026003800d00160022006c00500022a12005d09b089900260008acf0012001456a800d000d00260008acf000e00141488001000a2a141ee8ac100221bdc1a3800b0006058c88c909b180a2bcc5398fa5175e100400b86531462002404c816d10fa0adc46d88e309be09544da400d800a00049b181631509002e0028001025e2abc82c8a84800b002c00685570009002e000812f001601041c280050c5e0042005c0150002297c567800b0032443451840198002005452f8acf0016001400880138562342c061400b80020c7c00280110dee003435384510026128c0018a9514e6) (ReplayFast.packedGroup 2 0x38003001a0f7400880090002297c002831f159e1a74009844c800b21e4001800d000a0a44000936302c5000e001909b0019000e0028291001a0f74000800310be11340088acf14e606840b1800f0016005c2008a49152a0e7c518836301aa0384804400f889a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2311546 : (runProg 6 (evenMask 217) (s2311546,get4 s2311546 0) p2311546).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H4_R1_H4_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z499 := (m.lowC 10 0 [11, 14, 2, 26, 42] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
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
  have Z846 := (m.upC 17 0 [16, 19, 21] (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z875 := (m.upC 17 1 [16, 19, 49] (by decide))
  have Z878 := (m.upC 17 1 [16, 21, 49] (by decide))
  have Z884 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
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
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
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
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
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
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2578 := (m.upC 49 1 [51, 53, 57] (by decide))
  have Z2579 := (m.upC 49 1 [51, 53, 33] (by decide))
  have Z2581 := (m.upC 49 1 [51, 57, 33] (by decide))
  have Z2582 := (m.upC 49 1 [51, 57, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2584 := (m.upC 49 1 [53, 57, 33] (by decide))
  have Z2585 := (m.upC 49 1 [53, 57, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2587 := (m.upC 49 1 [57, 33, 17] (by decide))
  have Z2590 := (m.lowC 49 1 [48, 51, 53, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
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
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2779 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2977 := (m.upC 57 1 [56, 61, 49] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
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
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3755 := (m.bitC 46 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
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
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h2 h26 h42 h56 h58 h59 h60 h61 h64 h107 h122 h125 h188
  have u2 := negOk (f:=f) (i:=2) (fun eq => h2 ((cell (p:=z) (x:=1) (s:=0) (by decide) (by decide)).mp eq))
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u43 := (R u107 Z2170 107)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u122 (R u121 Z2930 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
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
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2311546 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z2843,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z858,Z3999,Z858,Z858⟩,Z1534,(R u42 Z2238 42)⟩,⟨⟨(R u7 Z297 7),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z4096,Z1004,Z1004⟩,Z1631,(R Z2404 u43 43)⟩,⟨⟨(R u107 Z519 107),Z3488,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1186 u56 56),(R Z1823 u164 164),Z2560⟩,⟨⟨Z686,Z3897,Z686,Z686⟩,(R u60 (R u26 Z1388 26) 60),(R u7 Z1965 7),Z2706⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2889,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z905,Z4018,Z905,Z905⟩,Z1555,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3299,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1053 u69 69),Z4135,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u65 Z1670 65),(R u107 Z2425 107)⟩,⟨⟨Z574,Z3548,Z574,Z574⟩,(R u57 (R u26 Z1223 26) 57),Z1846,Z2594⟩,⟨⟨(R u71 Z727 71),Z3936,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1428,(R u71 Z2003 71),(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R Z162 u2 2),Z2907,(R Z162 u2 2),(R Z162 u2 2)⟩,⟨Z939,Z4040,Z939,Z939⟩,Z1578,(R u42 Z2334 42)⟩,⟨⟨(R u65 Z399 65),Z3323,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1093 70),(R Z4154 u56 56),(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1722,Z2464⟩,⟨⟨Z612,Z3647,Z612,Z612⟩,(R (R (R u26 Z1293 26) u58 58) u154 154),Z1884,(R Z2643 u113 113)⟩,⟨⟨Z769,Z3955,Z769,Z769⟩,(R (R Z1479 u89 89) u125 125),Z2059,Z2783⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R (R Z3183 u58 58) u61 61) u190 190),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z976 u148 148),Z4075,(R Z976 u148 148),(R Z976 u148 148)⟩,(R (R Z1612 u64 64) u160 160),Z2365⟩,⟨⟨Z474,Z3385,Z474,Z474⟩,(R u7 Z1130 7),(R u107 Z1777 107),Z2487⟩,⟨⟨(R u6 Z647 6),Z3756,(R u6 Z647 6),(R u6 Z647 6)⟩,(R (R Z1370 u89 89) u123 123),(R u6 Z1923 6),Z2676⟩,⟨⟨(R u1 Z802 1),Z3977,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1497,(R (R (R u42 Z2141 42) u58 58) u170 170),Z2819⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2847,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z872,Z4003,Z872,Z872⟩,Z1539,(R u60 Z2242 60)⟩,⟨⟨(R u71 Z303 71),Z3246,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z1027 u5 5),Z4101,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1636,Z2411⟩,⟨⟨Z532,Z3498,Z532,Z532⟩,Z1193,Z1827,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u7 Z697 7),Z3904,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1392,(R u7 Z1974 7),(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2893,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z916,Z4024,Z916,Z916⟩,Z1563,Z2304⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3306,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1063 6),Z4140,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1693,Z2436⟩,⟨⟨Z578,Z3603,Z578,Z578⟩,(R u57 Z1231 57),Z1850,Z2613⟩,⟨⟨Z735,Z3941,Z735,Z735⟩,(R (R Z1450 u61 61) u157 157),Z2016,Z2759⟩⟩,⟨⟨⟨Z188,Z2911,Z188,Z188⟩,⟨Z949,(R Z4044 u56 56),Z949,Z949⟩,Z1583,(R u42 Z2340 42)⟩,⟨⟨(R u26 Z424 26),Z3351,(R u26 Z424 26),(R u26 Z424 26)⟩,⟨(R u70 Z1102 70),Z4160,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1742,Z2471⟩,⟨⟨Z619,Z3665,Z619,Z619⟩,Z1333,Z1892,Z2647⟩,⟨⟨Z777,Z3963,Z777,Z777⟩,Z1483,(R u57 (R u42 Z2072 42) 57),Z2787⟩⟩,⟨⟨⟨(R u70 Z277 70),(R u122 Z3197 122),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z984,Z4081,Z984,Z984⟩,Z1616,(R Z2377 u106 106)⟩,⟨⟨Z486,Z3424,Z486,Z486⟩,(R u71 Z1144 71),Z1784,(R u57 Z2497 57)⟩,⟨⟨(R u6 Z653 6),Z3811,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1374 u89 89) u123 123),(R u70 Z1938 70),Z2683⟩,⟨⟨(R u1 Z811 1),Z3981,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1509,(R u107 Z2214 107),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2854,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z892 u90 90),(R Z4007 u56 56),(R Z892 u90 90),(R Z892 u90 90)⟩,Z1544,(R u107 Z2258 107)⟩,⟨⟨(R u71 Z311 71),(R (R Z3259 u123 123) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1035,Z4107,Z1035,Z1035⟩,Z1640,(R u107 Z2415 107)⟩,⟨⟨(R Z552 u140 140),Z3517,(R Z552 u140 140),(R Z552 u140 140)⟩,Z1200,Z1831,(R u122 Z2581 122)⟩,⟨⟨(R u7 Z704 7),Z3914,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1406,(R u71 Z1988 71),(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2898,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z925,(R Z4028 u56 56),Z925,Z925⟩,Z1567,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u1 Z376 1),(R Z3315 u124 124),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1071 6),Z4145,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1699,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨Z596,Z3610,Z596,Z596⟩,(R u26 Z1274 26),Z1869,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z751,Z3945,Z751,Z751⟩,(R (R Z1454 u61 61) u157 157),Z2038,Z2770⟩⟩,⟨⟨⟨(R u6 Z256 6),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z954,Z4064,Z954,Z954⟩,Z1587,Z2345⟩,⟨⟨(R u26 Z433 26),Z3372,(R u26 Z433 26),(R u26 Z433 26)⟩,⟨(R u7 Z1116 7),Z4167,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1746,Z2475⟩,⟨⟨(R Z628 u69 69),Z3689,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1345 u59 59) u155 155),(R Z1902 u69 69),(R u60 Z2655 60)⟩,⟨⟨Z786,Z3967,Z786,Z786⟩,(R u26 Z1487 26),(R u42 Z2121 42),Z2792⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u122 Z3202 122),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z4085,Z992,Z992⟩,Z1621,Z2382⟩,⟨⟨Z501,Z3443,Z501,Z501⟩,(R u71 Z1152 71),Z1799,(R u57 Z2505 57)⟩,⟨⟨(R u70 Z668 70),Z3818,(R u70 Z668 70),(R u70 Z668 70)⟩,(R u26 Z1378 26),(R u70 Z1946 70),Z2692⟩,⟨⟨(R u65 Z830 65),Z3987,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1517,(R (R u107 (R Z2220 u105 105) 107) u123 123),Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2858,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z898,Z4013,Z898,Z898⟩,Z1549,Z2280⟩,⟨⟨Z315,Z3292,Z315,Z315⟩,⟨Z1043,Z4112,Z1043,Z1043⟩,(R u1 Z1650 1),(R u107 Z2420 107)⟩,⟨⟨Z560,Z3524,Z560,Z560⟩,Z1210,Z1837,(R u122 Z2585 122)⟩,⟨⟨(R u71 Z720 71),Z3926,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1423 u90 90) u124 124),(R u71 Z1997 71),Z2742⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2903,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z931,Z4034,Z931,Z931⟩,Z1572,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1077 6),(R Z4149 u56 56),(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u42 Z1707 42),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R Z604 u5 5),Z3641,(R Z604 u5 5),(R Z604 u5 5)⟩,(R u26 Z1283 26),Z1879,Z2630⟩,⟨⟨Z760,Z3951,Z760,Z760⟩,Z1468,Z2048,(R Z2779 u56 56)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3178,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z964,Z4070,Z964,Z964⟩,(R Z1608 u160 160),Z2357⟩,⟨⟨Z448,Z3378,Z448,Z448⟩,(R u7 Z1124 7),(R Z1772 u43 43),Z2483⟩,⟨⟨(R u6 Z638 6),Z3749,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1353,(R u6 Z1915 6),(R u60 Z2662 60)⟩,⟨⟨Z792,(R Z3971 u56 56),Z792,Z792⟩,(R u26 Z1492 26),(R u42 Z2132 42),Z2805⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3211,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z1000,Z4090,Z1000,Z1000⟩,Z1626,Z2390⟩,⟨⟨(R u107 Z507 107),Z3470,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1158,Z1815,Z2547⟩,⟨⟨(R u70 Z676 70),Z3825,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u60 Z1384 60),(R u70 Z1951 70),(R Z2698 u124 124)⟩,⟨⟨(R u26 Z847 26),Z3991,(R u26 Z847 26),(R u26 Z847 26)⟩,(R Z1529 u90 90),(R u42 Z2234 42),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2844,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u26 Z860 26),Z4000,(R u26 Z860 26),(R u26 Z860 26)⟩,Z1535,(R u60 (R u42 Z2239 42) 60)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1017,Z4097,Z1017,Z1017⟩,Z1632,(R Z2408 u43 43)⟩,⟨⟨Z521,Z3489,Z521,Z521⟩,(R Z1187 u56 56),(R Z1824 u164 164),(R (R Z2562 u58 58) u178 178)⟩,⟨⟨(R u7 Z691 7),Z3898,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u26 Z1389 26),(R u7 Z1967 7),Z2707⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z2890,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z907,Z4019,Z907,Z907⟩,Z1558,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3300,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R Z1054 u69 69),(R Z4136 u56 56),(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u65 Z1673 65),(R u107 Z2427 107)⟩,⟨⟨Z575,Z3550,Z575,Z575⟩,(R u57 (R u26 Z1225 26) 57),Z1847,Z2598⟩,⟨⟨(R u71 Z729 71),Z3938,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1430,(R u71 Z2004 71),(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R Z163 u2 2),Z2908,(R Z163 u2 2),(R Z163 u2 2)⟩,⟨Z942,Z4041,Z942,Z942⟩,Z1579,(R u42 Z2335 42)⟩,⟨⟨(R u65 Z405 65),Z3325,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1097 70),Z4156,(R u70 Z1097 70),(R u70 Z1097 70)⟩,Z1725,Z2465⟩,⟨⟨Z613,Z3651,Z613,Z613⟩,(R (R (R u26 Z1294 26) u58 58) u154 154),Z1886,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z771,Z3956,Z771,Z771⟩,(R (R Z1480 u89 89) u125 125),Z2060,Z2784⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3184 u58 58) u64 64) u190 190),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z977 u148 148),Z4076,(R Z977 u148 148),(R Z977 u148 148)⟩,(R (R Z1613 u64 64) u160 160),Z2369⟩,⟨⟨Z475,Z3386,Z475,Z475⟩,(R Z1132 u151 151),Z1778,(R u57 Z2490 57)⟩,⟨⟨(R u6 Z648 6),Z3757,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1371 u89 89) u123 123),(R u6 Z1924 6),Z2677⟩,⟨⟨(R u1 Z804 1),Z3978,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u26 Z1499 26),(R (R (R u42 Z2143 42) u58 58) u170 170),Z2820⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2849,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z875,Z4004,Z875,Z875⟩,Z1540,(R u60 Z2243 60)⟩,⟨⟨(R u71 Z308 71),Z3247,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z1028 u5 5),Z4104,(R Z1028 u5 5),(R Z1028 u5 5)⟩,Z1637,Z2412⟩,⟨⟨Z534,Z3500,Z534,Z534⟩,Z1194,Z1828,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u7 Z700 7),Z3906,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u60 Z1393 60),(R u7 Z1976 7),(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z88,Z2895,Z88,Z88⟩,⟨Z919,Z4025,Z919,Z919⟩,Z1564,Z2306⟩,⟨⟨Z368,Z3310,Z368,Z368⟩,⟨(R u6 Z1065 6),Z4141,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u42 Z1695 42),Z2437⟩,⟨⟨Z579,Z3606,Z579,Z579⟩,(R u57 Z1232 57),Z1851,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z739,Z3942,Z739,Z739⟩,(R (R Z1451 u61 61) u157 157),Z2022,Z2760⟩⟩,⟨⟨⟨Z189,(R u57 Z2926 57),Z189,Z189⟩,⟨Z950,Z4046,Z950,Z950⟩,Z1584,(R u42 Z2341 42)⟩,⟨⟨(R u42 Z425 42),Z3352,(R u42 Z425 42),(R u42 Z425 42)⟩,⟨(R u70 Z1103 70),Z4161,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1743 u106 106),Z2472⟩,⟨⟨Z622,Z3666,Z622,Z622⟩,Z1336,Z1895,(R u60 Z2649 60)⟩,⟨⟨Z778,Z3964,Z778,Z778⟩,Z1484,(R u57 (R u42 Z2074 42) 57),Z2788⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3198,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4082,Z986,Z986⟩,Z1617,(R Z2378 u106 106)⟩,⟨⟨(R Z496 u43 43),Z3425,(R Z496 u43 43),(R Z496 u43 43)⟩,(R u71 Z1146 71),(R u107 Z1786 107),(R u57 Z2499 57)⟩,⟨⟨(R u70 Z661 70),Z3813,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1375,(R u70 Z1940 70),Z2685⟩,⟨⟨(R Z814 u145 145),Z3982,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1510,(R (R u107 (R Z2217 u105 105) 107) u123 123),(R Z2829 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2855,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z895 u90 90),(R Z4008 u56 56),(R Z895 u90 90),(R Z895 u90 90)⟩,Z1545,Z2267⟩,⟨⟨(R u71 Z312 71),(R (R Z3260 u123 123) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1037,Z4108,Z1037,Z1037⟩,(R u1 Z1644 1),Z2416⟩,⟨⟨(R Z553 u140 140),Z3519,(R Z553 u140 140),(R Z553 u140 140)⟩,Z1202,Z1832,(R u122 Z2582 122)⟩,⟨⟨(R u7 Z706 7),Z3916,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1407,(R u71 Z1991 71),Z2729⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2900,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z926,Z4030,Z926,Z926⟩,Z1569,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u1 Z377 1),(R Z3316 u124 124),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1073 6),Z4146,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u42 Z1701 42),(R Z2457 u176 176)⟩,⟨⟨Z599,Z3611,Z599,Z599⟩,(R u26 Z1275 26),(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z752,Z3946,Z752,Z752⟩,Z1456,Z2042,Z2771⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u122 (R u121 Z2977 121) 122),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z957,Z4065,Z957,Z957⟩,Z1589,(R u42 Z2346 42)⟩,⟨⟨(R u42 Z434 42),Z3373,(R u42 Z434 42),(R u42 Z434 42)⟩,(R u7 Z1118 7),Z1749,Z2476⟩,⟨⟨(R Z632 u69 69),Z3690,(R Z632 u69 69),(R Z632 u69 69)⟩,(R (R Z1346 u59 59) u155 155),(R Z1904 u69 69),(R u60 Z2656 60)⟩,⟨⟨Z787,Z3968,Z787,Z787⟩,(R u26 Z1488 26),(R u42 Z2122 42),Z2793⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u122 Z3203 122),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z995,(R Z4086 u56 56),Z995,Z995⟩,Z1622,Z2384⟩,⟨⟨Z503,Z3445,Z503,Z503⟩,(R u71 Z1153 71),Z1803,(R u57 Z2506 57)⟩,⟨⟨(R u70 Z670 70),Z3820,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u60 (R u26 Z1379 26) 60),(R u70 Z1947 70),(R Z2694 u124 124)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z3988,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1522,(R (R u107 Z2221 107) u123 123),Z2835⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2886,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z900,Z4014,Z900,Z900⟩,Z1550,Z2283⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3293,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z1045,Z4132,Z1045,Z1045⟩,(R u1 Z1653 1),(R u107 Z2421 107)⟩,⟨⟨Z562,Z3525,Z562,Z562⟩,Z1212,Z1839,Z2586⟩,⟨⟨(R u71 Z721 71),Z3928,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1424 u90 90) u124 124),(R u71 Z1999 71),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2904,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z933,Z4035,Z933,Z933⟩,Z1573,Z2329⟩,⟨⟨(R u1 Z386 1),Z3320,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1086 70),Z4151,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u42 Z1710 42),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨Z607,Z3642,Z607,Z607⟩,(R u26 Z1286 26),Z1880,Z2639⟩,⟨⟨Z761,Z3952,Z761,Z761⟩,(R (R Z1476 u89 89) u125 125),Z2049,Z2780⟩⟩,⟨⟨⟨(R u6 (R (R Z264 u2 2) u5 5) 6),(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),(R u6 (R (R Z264 u2 2) u5 5) 6),(R u6 (R (R Z264 u2 2) u5 5) 6)⟩,⟨(R Z972 u148 148),Z4071,(R Z972 u148 148),(R Z972 u148 148)⟩,(R (R Z1609 u64 64) u160 160),Z2358⟩,⟨⟨(R (R Z471 u90 90) u106 106),Z3380,(R (R Z471 u90 90) u106 106),(R (R Z471 u90 90) u106 106)⟩,(R u7 Z1126 7),Z1773,Z2484⟩,⟨⟨(R u6 Z641 6),Z3752,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1354,(R u6 Z1918 6),Z2663⟩,⟨⟨(R u1 Z795 1),(R Z3972 u56 56),(R u1 Z795 1),(R u1 Z795 1)⟩,(R u26 Z1493 26),(R u42 Z2135 42),Z2806⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3231,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z4093,Z1001,Z1001⟩,Z1627,Z2392⟩,⟨⟨(R u107 Z510 107),Z3471,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1163,(R Z1820 u164 164),Z2548⟩,⟨⟨(R u70 Z677 70),Z3854,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u60 Z1385 60),Z1952,(R Z2699 u124 124)⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,(R Z1530 u90 90),(R u60 (R u42 Z2235 42) 60),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z2845,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u26 Z863 26),Z4001,(R u26 Z863 26),(R u26 Z863 26)⟩,Z1537,(R u60 Z2240 60)⟩,⟨⟨(R u71 Z301 71),(R (R (R Z3237 u59 59) u61 61) u191 191),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1022,(R Z4098 u56 56),Z1022,Z1022⟩,Z1634,(R u107 Z2409 107)⟩,⟨⟨Z527,Z3491,Z527,Z527⟩,Z1190,(R Z1825 u164 164),(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u7 Z694 7),Z3901,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u60 (R u26 Z1390 26) 60),(R u7 Z1968 7),Z2712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z2891,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z909,Z4020,Z909,Z909⟩,Z1561,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3304,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1057,Z4138,Z1057,Z1057⟩,(R u65 Z1679 65),Z2432⟩,⟨⟨Z576,Z3598,Z576,Z576⟩,(R u57 (R u26 Z1226 26) 57),Z1848,Z2601⟩,⟨⟨(R u71 Z730 71),Z3939,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1439,Z2005,Z2753⟩⟩,⟨⟨⟨(R Z164 u2 2),Z2909,(R Z164 u2 2),(R Z164 u2 2)⟩,⟨Z945,Z4042,Z945,Z945⟩,Z1581,(R u42 Z2336 42)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3327,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u70 Z1099 70),Z4157,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1731,Z2469⟩,⟨⟨Z616,Z3661,Z616,Z616⟩,(R (R (R u26 Z1295 26) u58 58) u154 154),Z1889,(R Z2645 u123 123)⟩,⟨⟨Z772,Z3961,Z772,Z772⟩,Z1481,Z2061,Z2785⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u122 Z3195 122),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z978,Z4077,Z978,Z978⟩,Z1614,Z2371⟩,⟨⟨Z477,Z3388,Z477,Z477⟩,(R u71 Z1139 71),(R u107 Z1780 107),(R u57 Z2493 57)⟩,⟨⟨(R u6 Z650 6),Z3773,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1372 u89 89) u123 123),(R u6 Z1925 6),Z2679⟩,⟨⟨(R u1 Z806 1),Z3979,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u26 Z1500 26),(R u107 Z2201 107),Z2821⟩⟩⟩,⟨⟨⟨⟨(R (R (R u1 Z18 1) u2 2) u5 5),Z2850,(R (R (R u1 Z18 1) u2 2) u5 5),(R (R (R u1 Z18 1) u2 2) u5 5)⟩,⟨Z878,Z4005,Z878,Z878⟩,Z1541,(R u107 Z2254 107)⟩,⟨⟨(R u71 Z309 71),Z3257,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1032,Z4105,Z1032,Z1032⟩,Z1638,(R u107 Z2413 107)⟩,⟨⟨(R Z550 u140 140),Z3501,(R Z550 u140 140),(R Z550 u140 140)⟩,Z1196,Z1829,(R u122 Z2578 122)⟩,⟨⟨(R u7 Z701 7),Z3910,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u60 Z1394 60),(R u7 Z1977 7),(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2896,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z921,Z4026,Z921,Z921⟩,Z1565,Z2311⟩,⟨⟨(R u1 Z370 1),(R Z3311 u124 124),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1067 6),Z4142,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1696,Z2439⟩,⟨⟨Z580,Z3608,Z580,Z580⟩,(R u57 Z1234 57),Z1852,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z746,Z3943,Z746,Z746⟩,(R (R Z1452 u61 61) u157 157),(R Z2034 u56 56),Z2761⟩⟩,⟨⟨⟨Z190,(R u57 Z2927 57),Z190,Z190⟩,⟨Z951,Z4047,Z951,Z951⟩,Z1585,(R u42 Z2342 42)⟩,⟨⟨(R u42 Z428 42),Z3353,(R u42 Z428 42),(R u42 Z428 42)⟩,⟨Z1105,(R Z4163 u56 56),Z1105,Z1105⟩,(R Z1744 u106 106),Z2473⟩,⟨⟨Z625,Z3668,Z625,Z625⟩,Z1339,(R Z1900 u69 69),Z2650⟩,⟨⟨Z781,Z3965,Z781,Z781⟩,Z1485,(R u57 Z2081 57),Z2790⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3200,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z988,Z4083,Z988,Z988⟩,Z1618,(R Z2380 u106 106)⟩,⟨⟨(R Z499 u43 43),Z3427,(R Z499 u43 43),(R Z499 u43 43)⟩,(R u71 Z1148 71),(R u107 Z1789 107),(R u57 Z2502 57)⟩,⟨⟨(R u70 Z664 70),Z3816,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u26 Z1376 26),(R u70 Z1941 70),Z2686⟩,⟨⟨(R u65 Z821 65),Z3985,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1511,(R u107 (R Z2218 u105 105) 107),(R Z2830 u56 56)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2856,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z896 u90 90),Z4011,(R Z896 u90 90),(R Z896 u90 90)⟩,Z1546,(R (R Z2275 u106 106) u124 124)⟩,⟨⟨(R u71 Z313 71),(R Z3261 u125 125),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1039,(R Z4109 u56 56),Z1039,Z1039⟩,(R u1 Z1647 1),Z2418⟩,⟨⟨Z558,Z3521,Z558,Z558⟩,Z1204,Z1833,Z2583⟩,⟨⟨(R u71 Z714 71),Z3922,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1409,(R u71 Z1993 71),Z2730⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2901,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z928,Z4031,Z928,Z928⟩,Z1570,(R Z2326 u125 125)⟩,⟨⟨(R u1 Z379 1),Z3317,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u6 Z1074 6),Z4147,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u42 Z1704 42),(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R Z601 u5 5),Z3613,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u26 Z1277 26),(R Z1875 u5 5),Z2626⟩,⟨⟨Z755,Z3949,Z755,Z755⟩,Z1457,Z2043,(R Z2776 u56 56)⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R u122 (R (R Z2998 u90 90) u106 106) 122) u124 124),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z958,Z4068,Z958,Z958⟩,Z1590,(R u42 Z2348 42)⟩,⟨⟨(R u42 (R u26 Z437 26) 42),Z3375,(R u42 (R u26 Z437 26) 42),(R u42 (R u26 Z437 26) 42)⟩,(R u7 Z1120 7),Z1752,Z2480⟩,⟨⟨Z633,Z3696,Z633,Z633⟩,(R (R Z1347 u59 59) u155 155),Z1905,Z2657⟩,⟨⟨Z789,Z3969,Z789,Z789⟩,Z1490,(R u42 Z2124 42),Z2794⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3204,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z998,Z4088,Z998,Z998⟩,Z1623,Z2385⟩,⟨⟨(R u107 Z504 107),Z3446,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u71 Z1155 71),Z1806,Z2511⟩,⟨⟨(R u70 Z673 70),Z3823,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1380,(R u70 Z1949 70),(R Z2695 u124 124)⟩,⟨⟨Z845,Z3989,Z845,Z845⟩,Z1523,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2836⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2887,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z902,Z4015,Z902,Z902⟩,Z1552,Z2289⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3294,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1048,Z4133,Z1048,Z1048⟩,(R u1 Z1655 1),Z2422⟩,⟨⟨Z563,Z3545,Z563,Z563⟩,Z1213,Z1841,(R u122 Z2587 122)⟩,⟨⟨(R u71 Z723 71),Z3930,(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R Z1425 u90 90) u124 124),(R u71 Z2000 71),(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨Z141,Z2905,Z141,Z141⟩,⟨Z935,Z4036,Z935,Z935⟩,Z1575,(R u42 Z2330 42)⟩,⟨⟨(R Z391 u137 137),Z3321,(R Z391 u137 137),(R Z391 u137 137)⟩,⟨(R u70 Z1089 70),Z4152,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1716 u2 2),Z2462⟩,⟨⟨Z609,Z3644,Z609,Z609⟩,(R (R (R u26 Z1291 26) u58 58) u154 154),Z1881,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z763,Z3953,Z763,Z763⟩,(R (R Z1477 u89 89) u125 125),Z2051,Z2781⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z973 u148 148),Z4072,(R Z973 u148 148),(R Z973 u148 148)⟩,(R (R Z1610 u64 64) u160 160),Z2359⟩,⟨⟨(R (R Z472 u90 90) u106 106),Z3382,(R (R Z472 u90 90) u106 106),(R (R Z472 u90 90) u106 106)⟩,(R u7 Z1127 7),(R u107 Z1774 107),Z2485⟩,⟨⟨(R u6 Z642 6),Z3754,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1356,(R u6 Z1920 6),(R u60 Z2667 60)⟩,⟨⟨(R u1 Z798 1),Z3975,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u26 Z1494 26),(R (R (R u42 Z2138 42) u58 58) u170 170),Z2817⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z4094,Z1002,Z1002⟩,Z1628,Z2396⟩,⟨⟨(R u107 Z513 107),Z3472,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1168,(R Z1821 u164 164),Z2551⟩,⟨⟨(R u70 Z679 70),Z3866,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u26 Z1386 26),Z1958,Z2700⟩,⟨⟨(R u26 Z854 26),Z3997,(R u26 Z854 26),(R u26 Z854 26)⟩,(R Z1532 u90 90),(R u42 Z2236 42),Z2840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2846,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R Z868 u2 2),Z4002,(R Z868 u2 2),(R Z868 u2 2)⟩,Z1538,Z2241⟩,⟨⟨(R u71 Z302 71),Z3245,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z1025 u5 5),Z4100,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1635,Z2410⟩,⟨⟨Z528,Z3495,Z528,Z528⟩,Z1191,Z1826,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u7 Z695 7),Z3902,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u60 (R u26 Z1391 26) 60),(R u7 Z1973 7),Z2713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z2892,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z913,Z4023,Z913,Z913⟩,Z1562,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3305,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1060 6),Z4139,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R (R Z1687 u105 105) u113 113),Z2435⟩,⟨⟨Z577,Z3602,Z577,Z577⟩,(R u57 Z1229 57),Z1849,Z2607⟩,⟨⟨(R u71 Z732 71),Z3940,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1449 u157 157),Z2011,Z2758⟩⟩,⟨⟨⟨Z187,Z2910,Z187,Z187⟩,⟨Z947,Z4043,Z947,Z947⟩,Z1582,Z2339⟩,⟨⟨Z421,Z3328,Z421,Z421⟩,⟨(R u70 Z1100 70),(R Z4158 u56 56),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1741 u106 106),Z2470⟩,⟨⟨Z618,Z3663,Z618,Z618⟩,Z1322,Z1890,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z775,Z3962,Z775,Z775⟩,(R u26 Z1482 26),(R u57 (R u42 Z2070 42) 57),Z2786⟩⟩,⟨⟨⟨(R u70 Z276 70),(R u122 Z3196 122),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z979,Z4078,Z979,Z979⟩,Z1615,(R Z2376 u106 106)⟩,⟨⟨Z480,Z3390,Z480,Z480⟩,(R u71 Z1142 71),(R u107 Z1783 107),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z651 6),Z3810,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1373 u123 123),(R u70 Z1935 70),Z2680⟩,⟨⟨(R u1 Z808 1),Z3980,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1505,(R u107 Z2203 107),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2853,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z884,Z4006,Z884,Z884⟩,Z1543,(R u107 Z2256 107)⟩,⟨⟨(R u71 Z310 71),(R (R Z3258 u123 123) u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1034,Z4106,Z1034,Z1034⟩,Z1639,(R u107 Z2414 107)⟩,⟨⟨(R Z551 u140 140),Z3505,(R Z551 u140 140),(R Z551 u140 140)⟩,Z1198,Z1830,Z2579⟩,⟨⟨(R u7 Z703 7),Z3912,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u60 Z1395 60),(R u7 Z1978 7),(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2897,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z924,Z4027,Z924,Z924⟩,Z1566,Z2317⟩,⟨⟨(R u1 Z373 1),(R Z3313 u124 124),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1069 6),(R Z4143 u56 56),(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u42 Z1698 42),Z2444⟩,⟨⟨Z590,Z3609,Z590,Z590⟩,(R u57 Z1235 57),Z1860,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z749,Z3944,Z749,Z749⟩,(R (R Z1453 u61 61) u157 157),(R Z2035 u56 56),Z2762⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2928 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z952,Z4063,Z952,Z952⟩,Z1586,Z2343⟩,⟨⟨(R u42 (R u26 Z431 26) 42),Z3355,(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z1110,(R Z4164 u56 56),Z1110,Z1110⟩,(R Z1745 u106 106),Z2474⟩,⟨⟨(R Z627 u69 69),Z3670,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1344 u59 59) u155 155),(R Z1901 u69 69),Z2651⟩,⟨⟨Z784,Z3966,Z784,Z784⟩,(R u26 Z1486 26),(R u57 Z2083 57),Z2791⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u122 Z3201 122),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z990,Z4084,Z990,Z990⟩,Z1620,(R Z2381 u106 106)⟩,⟨⟨(R Z500 u43 43),Z3441,(R Z500 u43 43),(R Z500 u43 43)⟩,(R u71 Z1150 71),Z1795,(R u57 Z2503 57)⟩,⟨⟨(R u70 Z667 70),Z3817,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u26 Z1377 26),(R u70 Z1944 70),Z2689⟩,⟨⟨(R u65 Z824 65),Z3986,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1516,(R (R u107 (R Z2219 u105 105) 107) u123 123),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2857,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R Z897 u90 90),Z4012,(R Z897 u90 90),(R Z897 u90 90)⟩,Z1547,Z2276⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R (R Z3263 u123 123) u125 125),(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1041,Z4111,Z1041,Z1041⟩,(R u1 Z1649 1),(R u107 Z2419 107)⟩,⟨⟨Z559,Z3522,Z559,Z559⟩,Z1207,Z1834,(R u122 Z2584 122)⟩,⟨⟨(R u71 Z717 71),Z3924,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1418,(R u71 Z1994 71),Z2736⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2902,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z929,Z4033,Z929,Z929⟩,Z1571,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u1 Z382 1),Z3318,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u6 Z1076 6),Z4148,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1705,(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R Z602 u5 5),Z3635,(R Z602 u5 5),(R Z602 u5 5)⟩,(R u26 Z1281 26),(R Z1876 u5 5),Z2627⟩,⟨⟨Z758,Z3950,Z758,Z758⟩,Z1462,Z2045,(R Z2777 u56 56)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3158,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z963,Z4069,Z963,Z963⟩,Z1595,Z2353⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z3376,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,(R u7 Z1122 7),(R Z1768 u43 43),Z2482⟩,⟨⟨(R u6 Z635 6),Z3746,(R u6 Z635 6),(R u6 Z635 6)⟩,(R (R Z1348 u59 59) u155 155),(R u6 Z1912 6),(R u60 Z2661 60)⟩,⟨⟨Z790,Z3970,Z790,Z790⟩,Z1491,(R u42 Z2126 42),Z2804⟩⟩,⟨⟨⟨(R u7 Z292 7),(R Z3208 u125 125),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨Z999,Z4089,Z999,Z999⟩,Z1624,Z2386⟩,⟨⟨Z506,Z3469,Z506,Z506⟩,(R u71 Z1156 71),Z1812,Z2541⟩,⟨⟨(R u70 Z674 70),Z3824,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u60 Z1382 60),(R u70 Z1950 70),(R Z2697 u124 124)⟩,⟨⟨Z846,Z3990,Z846,Z846⟩,(R Z1528 u90 90),Z2223,Z2837⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2888,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z903,Z4017,Z903,Z903⟩,Z1553,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3298,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1051 u69 69),Z4134,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R Z1661 u161 161),Z2424⟩,⟨⟨Z569,Z3546,Z569,Z569⟩,(R u57 (R u26 Z1220 26) 57),Z1842,(R Z2590 u113 113)⟩,⟨⟨(R u71 Z726 71),(R Z3932 u56 56),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R Z1427 u90 90) u124 124),(R u71 Z2002 71),(R Z2750 u125 125)⟩⟩,⟨⟨⟨Z161,Z2906,Z161,Z161⟩,⟨Z937,Z4039,Z937,Z937⟩,Z1576,Z2332⟩,⟨⟨(R u65 Z396 65),Z3322,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1091 70),Z4153,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1720,Z2463⟩,⟨⟨Z610,Z3645,Z610,Z610⟩,(R (R (R u26 Z1292 26) u58 58) u154 154),Z1883,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z768,Z3954,Z768,Z768⟩,(R Z1478 u125 125),Z2054,Z2782⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z975 u148 148),(R Z4073 u56 56),(R Z975 u148 148),(R Z975 u148 148)⟩,(R (R Z1611 u64 64) u160 160),Z2363⟩,⟨⟨(R (R Z473 u90 90) u106 106),Z3384,(R (R Z473 u90 90) u106 106),(R (R Z473 u90 90) u106 106)⟩,(R u7 Z1129 7),Z1775,Z2486⟩,⟨⟨(R u6 Z644 6),Z3755,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1365,(R u6 Z1921 6),Z2674⟩,⟨⟨(R u1 Z800 1),Z3976,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1496,(R (R (R u42 Z2140 42) u58 58) u170 170),Z2818⟩⟩,⟨⟨⟨(R u7 Z296 7),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z4095,Z1003,Z1003⟩,Z1629,Z2398⟩,⟨⟨(R u107 Z516 107),Z3473,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1174,(R Z1822 u164 164),Z2557⟩,⟨⟨Z682,Z3868,Z682,Z682⟩,(R u26 Z1387 26),(R u7 Z1962 7),Z2704⟩,⟨⟨(R u26 Z856 26),Z3998,(R u26 Z856 26),(R u26 Z856 26)⟩,(R Z1533 u90 90),(R u60 (R u42 Z2237 42) 60),Z2841⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2311546 ok2311546)
