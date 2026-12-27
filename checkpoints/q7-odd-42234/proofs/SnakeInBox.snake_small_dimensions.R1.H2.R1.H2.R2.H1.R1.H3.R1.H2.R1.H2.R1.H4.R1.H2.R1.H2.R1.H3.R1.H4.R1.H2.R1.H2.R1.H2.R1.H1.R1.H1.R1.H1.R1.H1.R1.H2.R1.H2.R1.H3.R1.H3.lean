import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1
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
private def s2477948 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3211559) (lf 286725) (lf 286725)) (node (lf 90673421238059478307651620) (lf 126458065109076) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 7315529805) (lf 125909316706469)) (node (node (lf 139273) (lf 3178833) (lf 139273) (lf 139273)) (lf 466985) (lf 14295916691) (lf 131407411962059)) (node (node (lf 12684861589) (lf 3424627) (lf 12684861589) (lf 12684861589)) (lf 4228358177) (lf 990912328639266970) (lf 140203773452463)) (node (node (lf 15503532199) (lf 15033491552) (lf 15503532199) (lf 15503532199)) (lf 6912794691) (lf 9371954918371161129118) (lf 141304358756543))) (node (node (node (lf 172037) (lf 3457325) (lf 172037) (lf 172037)) (node (lf 7449485359) (lf 138553498501216) (lf 7449485359) (lf 7449485359)) (lf 1695823) (lf 1612349146650951718)) (node (node (lf 117108525670547) (lf 3391835) (lf 117108525670547) (lf 117108525670547)) (lf 34638576050203) (lf 121510330785989) (lf 59930565189677)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 5033730115) (lf 68725987057693) (lf 811091)) (node (node (lf 10920724719606218145800) (lf 14630920282) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 1477224663142154308) (lf 141302345490649) (lf 3187075))) (node (node (node (lf 368657) (lf 3309887) (lf 368657) (lf 368657)) (node (lf 16040583343) (lf 139654889193596) (lf 16040583343) (lf 16040583343)) (lf 14966972619) (lf 136904835916005)) (node (node (lf 155037179543579) (lf 3539297) (lf 155037179543579) (lf 155037179543579)) (lf 4094124077) (lf 778311) (lf 139104127590605)) (node (node (lf 15235080355) (lf 1187973) (lf 15235080355) (lf 15235080355)) (lf 46734143692867) (lf 139103322218709) (lf 136904835801273)) (node (node (lf 32438747504683) (lf 109962437656616) (lf 32438747504683) (lf 32438747504683)) (lf 7969930299079227113608) (lf 7181475939) (lf 3227913))) (node (node (node (lf 918828892453732484) (lf 3211591) (lf 918828892453732484) (lf 918828892453732484)) (lf 12685090965) (lf 123709085573325) (lf 1925227)) (node (node (lf 1946378261) (lf 3457387) (lf 1946378261) (lf 1946378261)) (lf 1564735) (lf 12765570287955625000986) (lf 8523735119)) (node (node (lf 125905692598437) (lf 15436128358) (lf 125905692598437) (lf 125905692598437)) (lf 125908377182403) (lf 69825498701903) (lf 139104127525053)) (node (node (lf 837765199746654370) (lf 128655343566906) (lf 837765199746654370) (lf 837765199746654370)) (lf 129206375243971) (lf 15772442787) (lf 3375385)))) (node (node (node (node (lf 1204357) (lf 3375401) (lf 1204357) (lf 1204357)) (node (lf 15906218155) (lf 139652204838996) (lf 15906218155) (lf 15906218155)) (lf 100344827939109294114947140) (lf 130307497435301)) (node (node (lf 1187977) (lf 3375445) (lf 1187977) (lf 1187977)) (lf 1515689) (lf 1744981) (lf 1071986469458690250)) (node (node (lf 10805829787) (lf 3375481) (lf 10805829787) (lf 10805829787)) (lf 4094107697) (lf 53332555817037) (lf 1144045712696787118)) (node (node (lf 15503581351) (lf 16644104312) (lf 15503581351) (lf 15503581351)) (lf 127007083520195) (lf 53332690051153) (lf 140754602934462))) (node (node (node (lf 1220741) (lf 3162419) (lf 1220741) (lf 1220741)) (node (lf 7449468967) (lf 136354743648356) (lf 7449468967) (lf 7449468967)) (lf 7449747535) (lf 128108608643239)) (node (node (lf 270357) (lf 3277149) (lf 270357) (lf 270357)) (lf 11584834534455803985946) (lf 121510599237781) (lf 7315693645)) (node (node (lf 1335331) (lf 3359103) (lf 1335331) (lf 1335331)) (lf 97322144410151951708749891) (lf 105181121531399715726983196) (lf 1859795)) (node (node (lf 128105521160359) (lf 15302008932) (lf 128105521160359) (lf 128105521160359)) (lf 1477224663142154248) (lf 141302345474257) (lf 3260675))) (node (node (node (lf 368669) (lf 3440961) (lf 368669) (lf 368669)) (lf 3288719401) (lf 16040845519) (lf 136904835915945)) (node (node (lf 102814874558611) (lf 3457381) (lf 102814874558611) (lf 102814874558611)) (lf 68723570860061) (lf 136903762026697) (lf 1067481769849749676)) (node (node (lf 55528088969251) (lf 12483338298) (lf 55528088969251) (lf 55528088969251)) (lf 55531042021443) (lf 139103053717709) (lf 136904768684216)) (node (node (lf 10994520702001000833058) (lf 125355600674856) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 8560262142083443753096) (lf 6913024067) (lf 3244301))) (node (node (node (lf 148439304618000) (lf 3408201) (lf 148439304618000) (lf 148439304618000)) (lf 12617973908) (lf 1008921229322190992) (lf 13355938164705535475786)) (node (node (lf 4093911069) (lf 3211631) (lf 4093911069) (lf 4093911069)) (lf 69823216705583) (lf 122610379350219) (lf 61030076833839)) (node (node (lf 1368103) (lf 16644087928) (lf 1368103) (lf 1368103)) (lf 125908377247941) (lf 8523604047) (lf 1153060608667254972)) (node (node (lf 1053944579064422562) (lf 116561655005256) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 129207314800843) (lf 55531981545509) (lf 3490073)))) (node (node (node (node (lf 1335431) (lf 3506473) (lf 1335431) (lf 1335431)) (node (lf 12684992677) (lf 128657491050586) (lf 12684992677) (lf 12684992677)) (lf 15906480331) (lf 1062975421309026468)) (node (node (lf 10403094675) (lf 3490133) (lf 10403094675) (lf 10403094675)) (lf 1531963) (lf 1531274456545771588) (lf 1071985919098699946)) (node (node (lf 14966579355) (lf 3473785) (lf 14966579355) (lf 14966579355)) (lf 11806195463340117327904) (lf 68725718605909) (lf 7449747505)) (node (node (lf 31338833174565) (lf 11275477032) (lf 31338833174565) (lf 31338833174565)) (lf 1035937878814244998) (lf 12986944728738600452128) (lf 141304359002337))) (node (node (node (lf 1368199) (lf 3309875) (lf 1368199) (lf 1368199)) (node (lf 11879702695) (lf 136354877866086) (lf 11879702695) (lf 11879702695)) (lf 6375989319) (lf 131407143526567)) (node (node (lf 466977) (lf 3318163) (lf 466977) (lf 466977)) (lf 103916399583387) (lf 8117540287063797563540) (lf 68726792429645)) (node (node (lf 2886000675) (lf 3473791) (lf 2886000675) (lf 2886000675)) (lf 15235326147) (lf 139103322218715) (lf 25233924152)) (node (node (lf 128105521225897) (lf 15704662122) (lf 128105521225897) (lf 128105521225897)) (lf 128106595147973) (lf 9445746397716005191888) (lf 3350935))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (lf 401453) (lf 5436465225) (lf 128108474212521)) (node (node (lf 120407194820755) (lf 3408231) (lf 120407194820755) (lf 120407194820755)) (lf 12685107373) (lf 136354476007636) (lf 1957999)) (node (node (lf 10773348923200854310916) (lf 14228168788) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 55531042086981) (lf 9298154428528259072156) (lf 208915598770236)) (node (node (lf 129204361732267) (lf 138549740404776) (lf 129204361732267) (lf 129204361732267)) (lf 58829979607107) (lf 15504023779) (lf 3162383))) (node (node (node (lf 1302663) (lf 3539273) (lf 1302663) (lf 1302663)) (lf 12819308711) (lf 696403) (lf 13355929156955920744490)) (node (node (lf 6241624093) (lf 3408241) (lf 6241624093) (lf 6241624093)) (lf 17114325179) (lf 121510733373595) (lf 69826438291503)) (node (node (lf 56628003266595) (lf 17046741118) (lf 56628003266595) (lf 56628003266595)) (lf 8412670172895966150788) (lf 123710025195679) (lf 210015244632158)) (node (node (lf 4094009387) (lf 126457259802696) (lf 4094009387) (lf 4094009387)) (lf 1053962173398212802) (lf 1603336999258325028) (lf 3277083)))) (node (node (node (node (lf 1597603) (lf 3244331) (lf 1597603) (lf 1597603)) (node (lf 1433647) (lf 125359358771296) (lf 1433647) (lf 1433647)) (lf 14832738501) (lf 61029808136231)) (node (node (lf 1220629) (lf 3473751) (lf 1220629) (lf 1220629)) (lf 33539064487979) (lf 1531274456545656852) (lf 7315742797)) (node (node (lf 270365) (lf 3219847) (lf 270365) (lf 270365)) (lf 1441185969377509408) (lf 53332555767885) (lf 1657385143260282928)) (node (node (lf 89462576903014139050622984) (lf 13422960712) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 44535120453701) (lf 1585320401323032608) (lf 141304291885280))) (node (node (node (lf 9740205152083120300036) (lf 3195197) (lf 9740205152083120300036) (lf 9740205152083120300036)) (node (lf 12819226795) (lf 138554169589866) (lf 12819226795) (lf 12819226795)) (lf 14027448519) (lf 1071984270166999206)) (node (node (lf 1261038684136964104) (lf 3440993) (lf 1261038684136964104) (lf 1261038684136964104)) (lf 855787295844155546) (lf 990910679573102740) (lf 130307900350669)) (node (node (lf 11208532131) (lf 1106053) (lf 11208532131) (lf 11208532131)) (lf 14161633475) (lf 121510733455517) (lf 25233924152)) (node (node (lf 8560118005452542083208) (lf 16912621692) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 128107668906181) (lf 9445746397715736690848) (lf 3514795))) (node (node (node (lf 1417349) (lf 3195205) (lf 1417349) (lf 1417349)) (lf 97318323159184) (lf 6510223437) (lf 1049465172316979368)) (node (node (lf 981871590655615122) (lf 3539303) (lf 981871590655615122) (lf 981871590655615122)) (lf 139100906021021) (lf 52233044189259) (lf 7449960495)) (node (node (lf 11611185315) (lf 15033475168) (lf 11611185315) (lf 11611185315)) (lf 117111478853827) (lf 53332690034767) (lf 1711436585126035516)) (node (node (lf 102816082649251) (lf 119859250413626) (lf 102816082649251) (lf 102816082649251)) (lf 12175328519692063694914) (lf 15772475619) (lf 3293455))) (node (node (node (lf 1695903) (lf 3293515) (lf 1695903) (lf 1695903)) (lf 1507494) (lf 680003) (lf 131407546245291)) (node (node (lf 12684861595) (lf 3506545) (lf 12684861595) (lf 12684861595)) (lf 17114325151) (lf 120410684874907) (lf 131407411994799)) (node (node (lf 11342766243) (lf 12483354682) (lf 11342766243) (lf 11342766243)) (lf 56629748359235) (lf 140202699612319) (lf 1720444884026638398)) (node (node (lf 7315267629) (lf 139651399532616) (lf 7315267629) (lf 7315267629)) (lf 6241755211) (lf 128108474425541) (lf 3227941))))) (node (node (node (node (node (lf 548869) (lf 3227943) (lf 548869) (lf 548869)) (node (lf 11879686315) (lf 128657088397396) (lf 11879686315) (lf 11879686315)) (lf 6241755205) (lf 130307766132933)) (node (node (lf 270353) (lf 3211601) (lf 270353) (lf 270353)) (lf 8120639529) (lf 14698569923) (lf 131407411962027)) (node (node (lf 14832345237) (lf 3473779) (lf 14832345237) (lf 14832345237)) (lf 4228325425) (lf 999919527894007962) (lf 1144045712696983758)) (node (node (lf 11745419427) (lf 15301927012) (lf 11745419427) (lf 11745419427)) (lf 6912860231) (lf 1144037465621381278) (lf 140203773386943))) (node (node (node (lf 303109) (lf 3522861) (lf 303109) (lf 303109)) (node (lf 3154468903) (lf 139653010145376) (lf 3154468903) (lf 3154468903)) (lf 5436465227) (lf 13208364209366475784230)) (node (node (lf 14295408787) (lf 3440987) (lf 14295408787) (lf 14295408787)) (lf 32439015923739) (lf 121510330785941) (lf 68726792478797)) (node (node (lf 88521290514576) (lf 3473789) (lf 88521290514576) (lf 88521290514576)) (lf 6644342851) (lf 68725718556749) (lf 811059)) (node (node (lf 10920724719606218129416) (lf 15033171985) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 12101424440460528091144) (lf 123710025179297) (lf 3195139))) (node (node (node (lf 630801) (lf 3350935) (lf 630801) (lf 630801)) (lf 8781505959783715651750) (lf 16040714443) (lf 128108608659657)) (node (node (lf 87421711769747) (lf 3375461) (lf 87421711769747) (lf 87421711769747)) (lf 4094124061) (lf 188022797254726) (lf 139104127590573)) (node (node (lf 15235113123) (lf 11274616837) (lf 15235113123) (lf 15235113123)) (lf 55530236715075) (lf 123709890928797) (lf 140754200363224)) (node (node (lf 58827831877675) (lf 116559507521576) (lf 58827831877675) (lf 58827831877675)) (lf 8560226109437932765320) (lf 6778806339) (lf 3326217))) (node (node (node (lf 385041) (lf 3227975) (lf 385041) (lf 385041)) (lf 12416491669) (lf 123709085573321) (lf 61030211084387)) (node (node (lf 4093878299) (lf 3506539) (lf 4093878299) (lf 4093878299)) (lf 4228341807) (lf 12765561280206010400794) (lf 8523735087)) (node (node (lf 15369314469) (lf 15704342533) (lf 15369314469) (lf 15369314469)) (lf 117111747322053) (lf 6376087631) (lf 140754468831452)) (node (node (lf 1053937981860438178) (lf 136351925076026) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 129207314784459) (lf 8634112179769926238370) (lf 3408153)))) (node (node (node (node (lf 1335429) (lf 3408169) (lf 1335429) (lf 1335429)) (node (lf 11879686309) (lf 123159932829786) (lf 11879686309) (lf 11879686309)) (lf 14027432139) (lf 1062977070778040516)) (node (node (lf 1319057) (lf 3391829) (lf 1319057) (lf 1319057)) (lf 2039993) (lf 51132995625029) (lf 1071986469458690218)) (node (node (lf 12819112095) (lf 3408249) (lf 12819112095) (lf 12819112095)) (lf 4094107681) (lf 68725987057755) (lf 1144045712428351662)) (node (node (lf 8486285992611741450374) (lf 16912539772) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 127007486189767) (lf 53332690051105) (lf 1153061708313116862))) (node (node (node (lf 1351813) (lf 3195187) (lf 1351813) (lf 1351813)) (node (lf 7449600047) (lf 138553766936676) (lf 7449600047) (lf 7449600047)) (lf 5302214727) (lf 131407277777095)) (node (node (lf 172041) (lf 3342685) (lf 172041) (lf 172041)) (lf 11584825526706189451290) (lf 119311307415701) (lf 7315693613)) (node (node (lf 2617548835) (lf 3383707) (lf 2617548835) (lf 2617548835)) (lf 13356277955) (lf 105181121531399715726917660) (lf 1851602)) (node (node (lf 128105521160357) (lf 15435874321) (lf 128105521160357) (lf 128105521160357)) (lf 1477224663142137864) (lf 141302345441489) (lf 3285391))) (node (node (node (lf 630813) (lf 3473729) (lf 630813) (lf 630813)) (lf 401455) (lf 8781650092566125297862) (lf 128108608430249)) (node (node (lf 120407060603027) (lf 3506533) (lf 120407060603027) (lf 120407060603027)) (lf 8389107757) (lf 136904298930377) (lf 1135037413930401964)) (node (node (lf 55528357404707) (lf 13422362629) (lf 55528357404707) (lf 55528357404707)) (lf 46734412161093) (lf 139103053717661) (lf 2072701)) (node (node (lf 10994736874783114616866) (lf 126455112319016) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 1663051) (lf 6913024035) (lf 3260685))) (node (node (node (lf 1302673) (lf 3424585) (lf 1302673) (lf 1302673)) (lf 12349374612) (lf 1008921229322158224) (lf 13355938164705535475754)) (node (node (lf 6241394717) (lf 3285391) (lf 6241394717) (lf 6241394717)) (lf 1432213954964701230) (lf 122610379350171) (lf 69826438324303)) (node (node (lf 25841275035683) (lf 16912449541) (lf 25841275035683) (lf 25841275035683)) (lf 7822338331541218279556) (lf 12913288357932669026382) (lf 139104060407996)) (node (node (lf 1417261) (lf 119860189937736) (lf 1417261) (lf 1417261)) (lf 129207314768067) (lf 59930162274341) (lf 3522841)))) (node (node (node (node (lf 1597575) (lf 3522857) (lf 1597575) (lf 1597575)) (node (lf 15906218149) (lf 136354072559706) (lf 15906218149) (lf 15906218149)) (lf 14027432133) (lf 1062977070777794724)) (node (node (lf 14161191059) (lf 3359063) (lf 14161191059) (lf 14161191059)) (lf 34638710399027) (lf 1531274456545771540) (lf 1941613)) (node (node (lf 14966841503) (lf 3506553) (lf 14966841503) (lf 14966841503)) (lf 1441185969646010416) (lf 51133398294557) (lf 7315529777)) (node (node (lf 22542605918217) (lf 12482723857) (lf 22542605918217) (lf 22542605918217)) (lf 1035941177416278150) (lf 1585320401457348640) (lf 141304358969569))) (node (node (node (lf 1630343) (lf 3359035) (lf 1630343) (lf 1630343)) (node (lf 12819243183) (lf 138553901154406) (lf 12819243183) (lf 12819243183)) (lf 7449731143) (lf 127008828350631)) (node (node (lf 466953) (lf 3342687) (lf 466953) (lf 466953)) (lf 105015911211163) (lf 990910679573217428) (lf 68726792429613)) (node (node (lf 3422871587) (lf 3506559) (lf 3422871587) (lf 3422871587)) (lf 13624729795) (lf 123709890977949) (lf 25233924152)) (node (node (lf 6789194545579406164104) (lf 16643981329) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 128107132035271) (lf 8302034753247350751392) (lf 3416479))) (node (node (node (lf 1417361) (lf 3391811) (lf 1417361) (lf 1417361)) (lf 401449) (lf 6510223439) (lf 136904835670185)) (node (node (lf 120409073901723) (lf 3424615) (lf 120409073901723) (lf 120409073901723)) (lf 12685107357) (lf 136354006204616) (lf 7449960551)) (node (node (lf 95119098552483) (lf 14630469637) (lf 95119098552483) (lf 95119098552483)) (lf 97926090784102505085681668) (lf 9298167940976408625308) (lf 208915598639164)) (node (node (lf 102815948431523) (lf 139649252048936) (lf 102815948431523) (lf 102815948431523)) (lf 12175256455500821782594) (lf 15772459235) (lf 3211535))) (node (node (node (lf 1433735) (lf 3162443) (lf 1433735) (lf 1433735)) (lf 12752191654) (lf 6107603027) (lf 13355938164155175485482)) (node (node (lf 85837127663781805736280084) (lf 3441009) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 140200551866543) (lf 122610245066955) (lf 110621361574202983892762670)) (node (node (lf 1324083581899038754) (lf 1105937) (lf 1324083581899038754) (lf 1324083581899038754)) (lf 8412670172896167501956) (lf 140202833862863) (lf 210015244632126)) (node (node (lf 7315234859) (lf 128656283091016) (lf 7315234859) (lf 7315234859)) (lf 1679437) (lf 13134568224772871192612) (lf 3522845)))) (node (node (node (node (lf 873787397950718084) (lf 3260715) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 3288719403) (lf 126458870415456) (lf 3288719403) (lf 3288719403)) (lf 15906480325) (lf 1612349146651181126)) (node (node (lf 5704491029) (lf 3490135) (lf 5704491029) (lf 5704491029)) (lf 33539064487963) (lf 121510599237843) (lf 7315742765)) (node (node (lf 6509830173) (lf 3375485) (lf 6509830173) (lf 6509830173)) (lf 1441184869865881632) (lf 68725987057749) (lf 1657385143260282928)) (node (node (lf 10920724719606218145828) (lf 14227767313) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 40136939708425) (lf 123710025212121) (lf 141304291852512))) (node (node (node (lf 756683911430455428) (lf 3277117) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 16040452267) (lf 139653681234026) (lf 16040452267) (lf 16040452267)) (lf 14966989007) (lf 1044962122311188646)) (node (node (lf 1269787) (lf 3473761) (lf 1269787) (lf 1269787)) (lf 103366643761306) (lf 6376022087) (lf 130307900350637)) (node (node (lf 11476967587) (lf 139269) (lf 11476967587) (lf 11476967587)) (lf 15235375299) (lf 139103053766861) (lf 141303956185305)) (node (node (lf 8560118009301034123400) (lf 17046683665) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 119310502109321) (lf 9445746396616225063072) (lf 3547567))) (node (node (node (lf 1417373) (lf 3227973) (lf 1417373) (lf 1417373)) (lf 3959840803) (lf 6510223433) (lf 9150634525732254580904)) (node (node (lf 981886983818403986) (lf 3359083) (lf 981886983818403986) (lf 981886983818403986)) (lf 16980091053) (lf 52233044189211) (lf 8523735143)) (node (node (lf 125905692565667) (lf 15301640197) (lf 125905692565667) (lf 125905692565667)) (lf 125907571876035) (lf 69825498701915) (lf 141304224653533)) (node (node (lf 129204361715875) (lf 123157785346106) (lf 129204361715875) (lf 129204361715875)) (lf 120410416455883) (lf 15504007363) (lf 3326223))) (node (node (node (lf 1695919) (lf 3342667) (lf 1695919) (lf 1695919)) (lf 12752191654) (lf 6107586627) (lf 130307900334283)) (node (node (lf 14832345243) (lf 3539313) (lf 14832345243) (lf 14832345243)) (lf 1144019321196232862) (lf 999920078253867210) (lf 140203773485263)) (node (node (lf 127004935774371) (lf 13422878792) (lf 127004935774371) (lf 127004935774371)) (lf 5302198343) (lf 1144037465621479630) (lf 1720444884026638398)) (node (node (lf 4094009381) (lf 119860995244116) (lf 4094009381) (lf 4094009381)) (lf 7315497035) (lf 128108474425509) (lf 3309861))))) (node (node (node (node (node (lf 548899) (lf 3309863) (lf 548899) (lf 548899)) (node (lf 11611234469) (lf 136353669906516) (lf 11611234469) (lf 11611234469)) (lf 7315497029) (lf 130307766132901)) (node (node (lf 401425) (lf 3244369) (lf 401425) (lf 401425)) (lf 991289) (lf 14698569875) (lf 131407411765419)) (node (node (lf 14832607389) (lf 3506547) (lf 14832607389) (lf 14832607389)) (lf 4228325409) (lf 1810525) (lf 1144045712696983726)) (node (node (lf 127005338427555) (lf 15436144742) (lf 127005338427555) (lf 127005338427555)) (lf 12027736546106405347394) (lf 1144036915530023070) (lf 140754603065566))) (node (node (node (lf 565253) (lf 3440943) (lf 565253) (lf 565253)) (node (lf 4228243499) (lf 126459138850916) (lf 4228243499) (lf 4228243499)) (lf 5436465223) (lf 131407277777123)) (node (node (lf 14295474325) (lf 3178845) (lf 14295474325) (lf 14295474325)) (lf 11584834534455804051498) (lf 117112149942421) (lf 68726792478765)) (node (node (lf 123156108132496) (lf 3506557) (lf 123156108132496) (lf 123156108132496)) (lf 5033746499) (lf 68725718556701) (lf 679987)) (node (node (lf 128104447402149) (lf 15033573472) (lf 128104447402149) (lf 128104447402149)) (lf 12101424440460528091144) (lf 141302345490641) (lf 3219847))) (node (node (node (lf 237573) (lf 3375425) (lf 237573) (lf 237573)) (lf 1450033) (lf 14966972615) (lf 128108608659625)) (node (node (lf 102815008792731) (lf 3391845) (lf 102815008792731) (lf 102815008792731)) (lf 8389107771) (lf 123709622493385) (lf 1135037413930598604)) (node (node (lf 1017906985415508131) (lf 11275378728) (lf 1017906985415508131) (lf 1017906985415508131)) (lf 46734412128323) (lf 139103322218701) (lf 140754200363192)) (node (node (lf 58827831894059) (lf 119858042454056) (lf 58827831894059) (lf 58827831894059)) (lf 8560262138234951729288) (lf 6778806307) (lf 3178765))) (node (node (node (lf 647185) (lf 3342663) (lf 647185) (lf 647185)) (lf 12684927125) (lf 123709085556937) (lf 61030211084363)) (node (node (lf 6241361947) (lf 3309933) (lf 6241361947) (lf 6241361947)) (lf 8523341883) (lf 12765570287405265141786) (lf 69826438324327)) (node (node (lf 15369347237) (lf 15704563818) (lf 15369347237) (lf 15369347237)) (lf 125907840344261) (lf 8523604059) (lf 140754468831420)) (node (node (lf 1053944579064430763) (lf 138550948364346) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 120410416439491) (lf 1876069) (lf 3424537)))) (node (node (node (node (lf 1597573) (lf 3424553) (lf 1597573) (lf 1597573)) (node (lf 12685025453) (lf 125358956118106) (lf 12685025453) (lf 12685025453)) (lf 13758980293) (lf 1062977070778040484)) (node (node (lf 1450129) (lf 3424597) (lf 1450129) (lf 1450129)) (lf 16711622825) (lf 46734814781461) (lf 1071986469458493610)) (node (node (lf 14966595743) (lf 3424633) (lf 14966595743) (lf 14966595743)) (lf 4094042145) (lf 53332555816989) (lf 7449976913)) (node (node (lf 1384489) (lf 17046757502) (lf 1384489) (lf 1384489)) (lf 127007486173379) (lf 53332555735073) (lf 140203706269886))) (node (node (node (lf 1613957) (lf 3227955) (lf 1613957) (lf 1613957)) (node (lf 91277957943850287122169894) (lf 139653278580836) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 6375989323) (lf 131407277777063)) (node (node (lf 466965) (lf 3162463) (lf 466965) (lf 466965)) (lf 105016045559979) (lf 121510330671253) (lf 8389501005)) (node (node (lf 2885984291) (lf 3408255) (lf 2885984291) (lf 2885984291)) (lf 13624713411) (lf 123709890978005) (lf 2039929)) (node (node (lf 128104447385737) (lf 15436226662) (lf 128104447385737) (lf 128104447385737)) (lf 114912455614661) (lf 141302345441441) (lf 3293443))) (node (node (node (lf 630829) (lf 3506497) (lf 630829) (lf 630829)) (lf 3288703017) (lf 1712209) (lf 136904835899593)) (node (node (lf 120409073885339) (lf 3539301) (lf 120409073885339) (lf 120409073885339)) (lf 8389107741) (lf 1117015867454554312) (lf 9298226494919463764140)) (node (node (lf 55528357437477) (lf 13422862408) (lf 55528357437477) (lf 55528357437477)) (lf 55530505183301) (lf 8265136760400524181660) (lf 68726792364093)) (node (node (lf 10994736881380184383522) (lf 128654135607336) (lf 10994736881380184383522) (lf 10994736881380184383522)) (lf 58829979623499) (lf 7181459523) (lf 3293453))) (node (node (node (lf 1433745) (lf 3457353) (lf 1433745) (lf 1433745)) (lf 12617810068) (lf 1008921229187940496) (lf 109411845445267746617638954)) (node (node (lf 4093878293) (lf 3342703) (lf 4093878293) (lf 4093878293)) (lf 12819325103) (lf 121510733439179) (lf 69826438324271)) (node (node (lf 56627600613411) (lf 16912523388) (lf 56627600613411) (lf 56627600613411)) (lf 8412634141899923931268) (lf 123710025195727) (lf 2089087)) (node (node (lf 3288703019) (lf 123158724870216) (lf 3288703019) (lf 3288703019)) (lf 981897982156300482) (lf 1603340847750594628) (lf 3162395)))) (node (node (node (node (lf 1335443) (lf 3162411) (lf 1335443) (lf 1335443)) (node (lf 15906349229) (lf 138553095848026) (lf 15906349229) (lf 15906349229)) (lf 14832771277) (lf 1892455)) (node (node (lf 14161240211) (lf 3408215) (lf 14161240211) (lf 14161240211)) (lf 34638710399019) (lf 1531270608053633044) (lf 7315742821)) (node (node (lf 999903581619609754) (lf 3539321) (lf 999903581619609754) (lf 999903581619609754)) (lf 1441185969646010400) (lf 68725718605901) (lf 202317522370640)) (node (node (lf 31339370061863) (lf 12483436602) (lf 31339370061863) (lf 31339370061863)) (lf 1035941177349128326) (lf 12986944728738600452128) (lf 141304224751841))) (node (node (node (lf 1122313) (lf 3391803) (lf 1122313) (lf 1122313)) (node (lf 16040468655) (lf 139653412798566) (lf 16040468655) (lf 16040468655)) (lf 7449862223) (lf 131407143297191)) (node (node (lf 2214764553) (lf 3375457) (lf 2214764553) (lf 2214764553)) (lf 104466222637226) (lf 972894631594852500) (lf 110016824868412175078228012)) (node (node (lf 6644097059) (lf 3539327) (lf 6644097059) (lf 6644097059)) (lf 14161600707) (lf 121510733455565) (lf 25233924152)) (node (node (lf 8560118009301034123428) (lf 16644186232) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 128107668906183) (lf 9445746397716005191840) (lf 3449251))) (node (node (node (lf 1679505) (lf 3490115) (lf 1679505) (lf 1679505)) (lf 97318457409680) (lf 53331750395977) (lf 1117020816129425608)) (node (node (lf 120409073868947) (lf 3457383) (lf 120409073868947) (lf 120409073868947)) (lf 16980091067) (lf 136354476007624) (lf 8523735147)) (node (node (lf 11342749859) (lf 14630821978) (lf 11342749859) (lf 11342749859)) (lf 97926681079912863791333380) (lf 1826911) (lf 1711436585126035516)) (node (node (lf 129204227498147) (lf 109963645616186) (lf 129204227498147) (lf 129204227498147)) (lf 12175328513094859710530) (lf 15369789635) (lf 3244303))) (node (node (node (lf 1695879) (lf 3195211) (lf 1695879) (lf 1695879)) (lf 12752191654) (lf 5704933443) (lf 131407546245347)) (node (node (lf 10805813403) (lf 3457393) (lf 10805813403) (lf 10805813403)) (lf 140200551866527) (lf 122610245066907) (lf 140203773485287)) (node (node (lf 1324114368627269666) (lf 1187975) (lf 1324114368627269666) (lf 1324114368627269666)) (lf 1630279) (lf 140202833862815) (lf 210015244501054)) (node (node (lf 3288703013) (lf 136352864600136) (lf 3288703013) (lf 3288703013)) (lf 5436448843) (lf 1603340847750348836) (lf 3178789)))) (node (node (node (node (lf 1089541) (lf 3309867) (lf 1089541) (lf 1089541)) (node (lf 3288719399) (lf 128657893703776) (lf 3288719399) (lf 3288719399)) (lf 15906611405) (lf 1612349146651181094)) (node (node (lf 1243039678521843716) (lf 3539287) (lf 1243039678521843716) (lf 1243039678521843716)) (lf 34638576115755) (lf 119311307530437) (lf 68726792478821)) (node (node (lf 6509830173) (lf 3391869) (lf 6509830173) (lf 6509830173)) (lf 1597507) (lf 53332555767837) (lf 202317522141232)) (node (node (lf 10920688686960707141640) (lf 14228267092) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 44535120453641) (lf 141302345490653) (lf 141304157634784))) (node (node (node (lf 900799099506311300) (lf 3162431) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 12819226791) (lf 138555109113976) (lf 12819226791) (lf 12819226791)) (lf 16040730831) (lf 1071984270166769830)) (node (node (lf 50031738724379) (lf 3490145) (lf 50031738724379) (lf 50031738724379)) (lf 104466155389082) (lf 778323) (lf 139104127639757)) (node (node (lf 15235063971) (lf 1187845) (lf 15235063971) (lf 15235063971)) (lf 8338874188302428700867) (lf 139103053766813) (lf 141303956185273)) (node (node (lf 8560118009301034107016) (lf 17046839422) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 128107668971721) (lf 1859683) (lf 3383707))) (node (node (node (lf 1679517) (lf 3342661) (lf 1679517) (lf 1679517)) (lf 168229171781666) (lf 101553310987325458780586000) (lf 1117020816129196200)) (node (node (lf 1286173) (lf 3391851) (lf 1286173) (lf 1286173)) (lf 16980091037) (lf 51133398278219) (lf 7449927759)) (node (node (lf 15369281699) (lf 15301910628) (lf 15369281699) (lf 15369281699)) (lf 117111747289283) (lf 6510338127) (lf 141304224653501)) (node (node (lf 129205167055019) (lf 125356808634426) (lf 129205167055019) (lf 129205167055019)) (lf 129206509478091) (lf 15504007331) (lf 3178773))) (node (node (node (lf 927837191354318982) (lf 3375437) (lf 927837191354318982) (lf 927837191354318982)) (lf 1556646) (lf 14698586323) (lf 130307900334251)) (node (node (lf 10805813397) (lf 3359091) (lf 10805813397) (lf 10805813397)) (lf 4228358201) (lf 999920078253867162) (lf 140203773485231)) (node (node (lf 11745435815) (lf 14228185172) (lf 11745435815) (lf 11745435815)) (lf 56630151028807) (lf 1008928926708908190) (lf 141304358887647)) (node (node (lf 7315234853) (lf 123159530176596) (lf 7315234853) (lf 7315234853)) (lf 5436448837) (lf 130307497681093) (lf 3326245))))) (node (node (node (node (node (lf 141841429446660) (lf 3326247) (lf 141841429446660) (lf 141841429446660)) (node (lf 12684992683) (lf 138552693194836) (lf 12684992683) (lf 12684992683)) (lf 7315628109) (lf 128108474179749)) (node (node (lf 663569) (lf 3342673) (lf 663569) (lf 663569)) (lf 8120639529) (lf 981901281160872082) (lf 129207851638955)) (node (node (lf 8117414157133615939732) (lf 3252619) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228259873) (lf 53332555817045) (lf 1076488969238724782)) (node (node (lf 15503515811) (lf 15704580202) (lf 15503515811) (lf 15503515811)) (lf 113812943986883) (lf 1843297) (lf 140754603065534))) (node (node (node (lf 1122437) (lf 3457327) (lf 1122437) (lf 1122437)) (node (lf 4228243495) (lf 128658162139236) (lf 4228243495) (lf 4228243495)) (lf 6376005711) (lf 128108608643271)) (node (node (lf 954848892909928580) (lf 3195229) (lf 954848892909928580) (lf 954848892909928580)) (lf 11584834534455804051482) (lf 121510599237829) (lf 8389501029)) (node (node (lf 123156108116112) (lf 3539325) (lf 123156108116112) (lf 123156108116112)) (lf 6644392003) (lf 105180088500219139439820828) (lf 203416228479026)) (node (node (lf 101716168335497) (lf 15301640209) (lf 101716168335497) (lf 101716168335497)) (lf 1477220814650114056) (lf 141302345474265) (lf 3227907))) (node (node (node (lf 368645) (lf 3408193) (lf 368645) (lf 368645)) (lf 3288719401) (lf 16040714439) (lf 136904835915977)) (node (node (lf 120407194837147) (lf 3424613) (lf 120407194837147) (lf 120407194837147)) (lf 68723570860077) (lf 136904298930389) (lf 1135037413930598572)) (node (node (lf 1351717) (lf 12482723845) (lf 1351717) (lf 1351717)) (lf 55530505150531) (lf 139103322218653) (lf 140754200232120)) (node (node (lf 58827831861283) (lf 123156577386536) (lf 58827831861283) (lf 58827831861283)) (lf 8560262142083443769480) (lf 7181492323) (lf 3195149))) (node (node (node (lf 647215) (lf 3375433) (lf 647215) (lf 647215)) (lf 12617973924) (lf 941365585509941392) (lf 61030076801099)) (node (node (lf 2214830101) (lf 3342701) (lf 2214830101) (lf 2214830101)) (lf 8523341871) (lf 122610379350227) (lf 61030076833871)) (node (node (lf 8412490009117514285188) (lf 16643981317) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 125908377215173) (lf 69825364451407) (lf 140754468700348)) (node (node (lf 1053944578930204834) (lf 139650460008506) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 129206509461699) (lf 59930162520133) (lf 3473689)))) (node (node (node (node (lf 1204359) (lf 3457321) (lf 1204359) (lf 1204359)) (node (lf 15906250925) (lf 126458467762266) (lf 15906250925) (lf 15906250925)) (lf 14832738507) (lf 1044961022799544484)) (node (node (lf 1712273) (lf 3473749) (lf 1712273) (lf 1712273)) (lf 16711622825) (lf 51132995510293) (lf 1062978719843958954)) (node (node (lf 12819095707) (lf 3449251) (lf 12819095707) (lf 12819095707)) (lf 3825606689) (lf 51133398294605) (lf 7449976881)) (node (node (lf 26940786663461) (lf 11274616849) (lf 26940786663461) (lf 26940786663461)) (lf 927851487757353094) (lf 1585320401457348688) (lf 141304359002361))) (node (node (node (lf 1122439) (lf 3277107) (lf 1122439) (lf 1122439)) (node (lf 11879702699) (lf 128658296356966) (lf 11879702699) (lf 11879702699)) (lf 7449731147) (lf 128108608413863)) (node (node (lf 270345) (lf 3211615) (lf 270345) (lf 270345)) (lf 105016045559963) (lf 990910679573217476) (lf 8389500973)) (node (node (lf 3422855203) (lf 3441023) (lf 3422855203) (lf 3422855203)) (lf 14161584323) (lf 123709890977997) (lf 3080313)) (node (node (lf 101716705222793) (lf 15704342545) (lf 101716705222793) (lf 101716705222793)) (lf 119310502125765) (lf 141302345375905) (lf 3326211))) (node (node (node (lf 9887797121271134814212) (lf 3522881) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 3288703017) (lf 53331750412361) (lf 136904835899561)) (node (node (lf 102815008776339) (lf 3359079) (lf 102815008776339) (lf 102815008776339)) (lf 11658900734477227884572) (lf 123159866671304) (lf 1135037413527748780)) (node (node (lf 10773096719422698307588) (lf 14227767301) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 55531042054213) (lf 9298167940976811278492) (lf 208915598770268)) (node (node (lf 102816082665643) (lf 136350717116456) (lf 102816082665643) (lf 102816082665643)) (lf 58829979639883) (lf 7181459491) (lf 3326221))) (node (node (node (lf 1695889) (lf 3490121) (lf 1695889) (lf 1695889)) (lf 103366442385556) (lf 1728595) (lf 13355938164705535279146)) (node (node (lf 6241361941) (lf 3375473) (lf 6241361941) (lf 6241361941)) (lf 12819325087) (lf 121510733439131) (lf 69826438291535)) (node (node (lf 56628003282983) (lf 17046683653) (lf 56628003282983) (lf 56628003282983)) (lf 8412670170696942895236) (lf 140202833862875) (lf 69826438225983)) (node (node (lf 3020251173) (lf 125357748158536) (lf 3020251173) (lf 3020251173)) (lf 1053955576194228418) (lf 1603340847750594596) (lf 3195163)))) (node (node (node (node (lf 1597587) (lf 3195179) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 139652607492186) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 15906513101) (lf 61029808365639)) (node (node (lf 115459056894099) (lf 3424599) (lf 115459056894099) (lf 115459056894099)) (lf 34638710399003) (lf 12544200348022960848916) (lf 8389501035)) (node (node (lf 1318945) (lf 3187075) (lf 1318945) (lf 1318945)) (lf 1441185969645944864) (lf 68725718605853) (lf 202317522370608)) (node (node (lf 26940786647049) (lf 13422362641) (lf 26940786647049) (lf 26940786647049)) (lf 1646665) (lf 1585320401457250336) (lf 141304291885304))) (node (node (node (lf 4899282953) (lf 3178813) (lf 4899282953) (lf 4899282953)) (node (lf 11745452199) (lf 136355146301546) (lf 11745452199) (lf 11745452199)) (lf 14027448523) (lf 1071984270166999238)) (node (node (lf 3825475593) (lf 3408225) (lf 3825475593) (lf 3825475593)) (lf 104466222637210) (lf 990909030104334484) (lf 139104127639781)) (node (node (lf 3422904355) (lf 1105925) (lf 3422904355) (lf 3422904355)) (lf 15235342531) (lf 139103053766869) (lf 25233924152)) (node (node (lf 8560081976655523119240) (lf 16912449553) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 128107132035269) (lf 9445746397716005126304) (lf 3482023))) (node (node (node (lf 1286277) (lf 3178821) (lf 1286277) (lf 1286277)) (lf 97318457376912) (lf 5436448841) (lf 1117020816129425576)) (node (node (lf 837756402579759250) (lf 3506535) (lf 837756402579759250) (lf 837756402579759250)) (lf 139100906021037) (lf 1794139) (lf 7449960527)) (node (node (lf 125905424130211) (lf 15033171973) (lf 125905424130211) (lf 125905424130211)) (lf 97926681115943859833552900) (lf 6510338139) (lf 1711436585126035516)) (node (node (lf 129205167038635) (lf 116560715481146) (lf 129205167038635) (lf 129205167038635)) (lf 12175328519692063703115) (lf 15369789603) (lf 3260687))) (node (node (node (lf 1433759) (lf 3244363) (lf 1433759) (lf 1433759)) (lf 1556664) (lf 745555) (lf 131407546245323)) (node (node (lf 10537361557) (lf 3482023) (lf 10537361557) (lf 10537361557)) (lf 17114325167) (lf 122610245001371) (lf 131407411994831)) (node (node (lf 96218610196643) (lf 11275395112) (lf 96218610196643) (lf 96218610196643)) (lf 4899528771) (lf 140202699612367) (lf 1720444884026638398)) (node (node (lf 4094042157) (lf 138551887888456) (lf 4094042157) (lf 4094042157)) (lf 5167996997) (lf 130307766132963) (lf 3195173)))) (node (node (node (node (lf 73733) (lf 3326251) (lf 73733) (lf 73733)) (node (lf 4228259887) (lf 136354475212896) (lf 4228259887) (lf 4228259887)) (lf 8707854109071898132676) (lf 1612345298024710182)) (node (node (lf 10537312403) (lf 3359067) (lf 10537312403) (lf 10537312403)) (lf 34638576115739) (lf 119311307530389) (lf 59930565189709)) (node (node (lf 794657) (lf 3416479) (lf 794657) (lf 794657)) (lf 4765294659) (lf 68725987057741) (lf 202317387923504)) (node (node (lf 10920724715757726105608) (lf 14630469649) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 44535120437257) (lf 123710025179345) (lf 3162371))) (node (node (node (lf 237585) (lf 3277119) (lf 237585) (lf 237585)) (node (lf 16040452263) (lf 139654620758136) (lf 16040452263) (lf 16040452263)) (lf 13893198023) (lf 1071983720075411622)) (node (node (lf 155035032059931) (lf 3514795) (lf 155035032059931) (lf 155035032059931)) (lf 1548349) (lf 680007) (lf 139104127639725)) (node (node (lf 11476983971) (lf 1089553) (lf 11476983971) (lf 11476983971)) (lf 1613893) (lf 123709890928845) (lf 141303956054201)) (node (node (lf 1400875) (lf 102265856147496) (lf 1400875) (lf 1400875)) (lf 8560262142083443769540) (lf 6913040483) (lf 3178761))) (node (node (node (lf 1679533) (lf 3162439) (lf 1679533) (lf 1679533)) (lf 12685090981) (lf 114912858317001) (lf 1117020815994978472)) (node (node (lf 2214830107) (lf 3441003) (lf 2214830107) (lf 2214830107)) (lf 1135011022429847708) (lf 12765570287955625001034) (lf 7449927727)) (node (node (lf 11611218085) (lf 15435874309) (lf 11611218085) (lf 11611218085)) (lf 125907840311491) (lf 8523620447) (lf 141304224522429)) (node (node (lf 129205167022243) (lf 126456320278586) (lf 129205167022243) (lf 129205167022243)) (lf 120410282221763) (lf 15772442819) (lf 3227925))) (node (node (node (lf 1187857) (lf 3457357) (lf 1187857) (lf 1187857)) (lf 1515577) (lf 14295916739) (lf 130307900137643)) (node (node (lf 12684894365) (lf 3391859) (lf 12684894365) (lf 12684894365)) (lf 4228358193) (lf 999920078253801626) (lf 140203773452495)) (node (node (lf 127005338443943) (lf 14630838362) (lf 127005338443943) (lf 127005338443943)) (lf 6912811079) (lf 1144037465621479582) (lf 141304358887615)) (node (node (lf 7315365933) (lf 125358553464916) (lf 7315365933) (lf 7315365933)) (lf 6241787981) (lf 130307497681061) (lf 3162407))))))
set_option maxRecDepth 524288 in
private def p2477948 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x8400f80b90fc21f943f387bd0f6a1edc4948849101e21b45ca8b7c9713060431c4b7d804a008c00f8aeb051605a43a28b89033e2df44a54b7f95d605a45bf4b978abe1dd25cac0bb062a0c645ca896f0f1e25ac5cb82c505e2251a5cac04512761dd43b985690aca08845ca4bc18dfe1e125dfc181167d2ef659488b4977708f403e4bb98f6a22e2448c8910ea61ee44924a95952a24a25dbc50b0b252ed61ba861a97670a2c3a34bb18ac2165c5d7c4290ee12e26011801f0ca62e225d6c91f11892eae45f87e897532b9c45a4ba78dca188a5d2c363095d2e8e495884497431cc45cfc7b512192e7648b87ec9737243448788489733194c5984b97857e0b1415b8946972b01a406087d3172724643f74b91804606040b1895f12b62e3e3538ae0971b1ccc59587749717130c2198770970f1b843b84b818aca2da63de89290ee92d4e1c284c2968b0a245a9894295e32bc40588b45060e2da25bbc2d5056d2da61708b690e6a2dda5b4c2e10046007c48887b7101e06645b44b6b84ca18425a2cb6b023e255c57880b1168a259c5c0896b170e2dfa5c4c19f12852e1e4ab879312de02ec022893b15d60a2c5c182bf058a0c344a380bf16220aec3f78421037e1e943e980690dc61dcc116893111ee209a5c1c79312de008c00f8b8316ea253c2638749170a250c0cf8253101e0c4c3db884a970b1e4c4b781810c9e194c4af895b12962d5c1bf85bf12622abc30f4b75804a00845ba4b839112222c44687bd0f661ed4494884712421dcc189870f0ea12e063ca8b7f804a008c010801f15d60a2c3a384c70996253c4a58471092a222c3d9880b10d2067c5bec3a712860dfc0c0895e968b2dac08f895715e202c449e8937168a25bc17882f705f2251c03e8b7d12d60b14399890b121a24443d987b50f6e2474424886d0ea20c4c3498025003e1a5c5a987130d4e258c4a183ab12b6174c4a581630ca218325bec5730f221e1436886ff0df6257c4b18b7b8e66171c4888aaf0c392de61b4806096d702ec058811f12ae2dac4b78b4516ef2dcc4b34b7588e212525b9c28b04ed2d1605880bb004a0084399890912161ef43d9892911161dd425e8565092a254c4a7847d16892dc6162875296df1edc4074b6b96d6259c3c98b6e96d72dac5b7c93d126e1e243c385730aea01f45b6c23f04f92dae3c8873312d624343da884916d6251c13b82b7057e0c4c129828912852dae162831304a62da65ad894296cf0d742574b658d8601825b1c75316c3242c5afc91f12392d763d9891d0ea52d6e144827696b3008c00f8b57033e2ade55b892895db00940108aec96af1b6c3b94b558ab61dd25a9c023003e2d46581819e96272c4c4074b4192761ccc48487bd12521dd43b9843516812d26368863895e32bc45a44b4388fa2d0a5a7c7b3169b242c3994b4b87d6140a139c28904e52d264a18b4782d22cfa5a2c11f12ae1dd42aa856512a62d0e29684fc96831bc40344b3f851209e259ec7b911212cee24a8b39919223dc4474b3790d22cd648f888a96672ca44334b31851e1d22597c6db0e722cb63b98b2b92122ca64958928964f1a9c4ad4b258c362c8e57389089643009401185f1163f2ac439a4b1d921a243c4794b1b86fa186a58cc5bf0be12c4e47b8910961f2c3c4944803920e200a578c16916262bc258bc16915d52c563de8832962702c4011801f04a6068c581c80f0f6e2c0a588c93d126e0bbc176807c961f1ef4586c9090e692c2e1b383c8961321bc4084b078c821d0a582c6e10ee52c0e488873496030e9c437c7b910dd2bfe35b876495fb13243a14afb8706130c21a861a95f3225c487892e90c7241c4314af792960dfc1d34af588ee158c579c38309852bc6575896695df141426f4aed88e61252575c28b04f12ba61c185c70dce186a573c92b119d2b9620c806095c70d3c2f84ae18b7e17ba56fc6ad0d5e013a56ec4730e4d2ad62078ab495b7086c0e44ad986420fdc1e9835515af21cc48b885695ab183c306841b06d52b0e2238ac295a71c04223807c95a3077c3484acf8b821a543354acd82f6192431d4acb9116231424a85f101322b260a3826c958f170434e8668958b246c46dc92b11b52b0e120807c9583177400d4abf882208240304abd83b20af255dc6d314352ae64678ab79256202255ac4110ec52ace2eb872a9563231448f890a955f23dc46a4a5994b2001a556c09909252aae06a84fc95530bc415b4aa786ea112a552c7b711912a8e1a7849095432a544494a9f883a1a2254ec2f10f152a6e178878c953317643954a978f46001a54ac7bd11112a4e30e8a9182d209f2547c4850906006a546c53b00c12a2e16c8a6295131a2c348821508220182543c7d3150b013c3d287c695071b4c30e4a818f421e7c0034a7f8bbe0fac3474a7d8bbe178400d4a7b800e29e6027879f122e1f1253bc06908ba29ae53587d094eb29ac40a4a738f1e1e1a538c89314df1ef4484872e94db21cc535c917110129a61ba84c294cf233c30d4a6585e20ad2531c6bf0d7a0182530c3e90aee13ea52fc34f13d929761c38a5b87ca0cf252cc0690f4624643e94a578fa601a252ac74f14a71ed44904a5191fa24ac4844a4f86620cb43444a4d82f618ea525c1810c7529260aa826a948f0a143994a4582c6183a521c029012203dc06b806b00c1) (ReplayFast.packedGroup 6 0x313c4cc834f133a131c4d28a6786fe116c38a88ef1256299a627c08d0112194c6274c5b927a1cbc484890d0f7a1ed446788f30c3a186c38a8717063e109454b821d00fe295a62cc6730cd60fec1e94a6f94de233a62bc11f0b2d31561bf861e98a705cc628c801152f1e9454b4c4f851a06f2626c6d102d21872625c2f104f931260a3869315c1311e1bf8998988b157c3b84c4385c209f2620c7c5009d30ce2aa855b186530fe0db8990987b1a5c61dca55121930e63258c37850e264261ac34f0bd930ce27d89a098630b8415a4c2f967617b2616c4c3092a0dd419f83c298570dfc2614c298d3a1d3a613cc1d111530964898b3d0925308e34b8c218e9e307e48e8c1d8f66306e485872e98330f0c4cc4c17869e17b460acb39092130163958339180a13b43b14c138386071c27084df017a0f441e68a7a8eef0b943bb4c11922e21ca607c32d081a0dc2606c47d09f9302e0c081ba9813061431d4c07830a18e2602cab507d91b3620e80610a8e1b32601c41906d5300620c837097ff17443074bfd806e02e2546c53d15192fee1c5863697f31cd45f58b7497ef2ac43974bf5925e2fce5cf872e97e323dc4364bef8d26182a5f6c5570b252fae59a890a97d308440304be782d206725f2c6db10552f8e2ec863696032c0430d4bc391861b6c3de89290ef52ede0b48278975f1ef45c8c89309852e163a78b839652246a5bfc6930e352df62af8b9715f32be42614b21921e225a448caa1098520fe495889290732b9c46141999072257a000c19912ce0a14000483997a6256a419c7d711d620fa25ec461083d011648c8838800306644b38045000225bc010801f0e66242448589130f7a1ecc3dc8833111624743f48b750172253c08b811f12ae224449e893705f20bc417b894700fa15cc25e8785087a16dc282854116e225aa456c5c710570dfc30d44bd85c21e443bf896b058a1d4435382a90d261a5c4ad81bf12c6174c34540018332259c399890b0f66222c5ba894f12121ef4494800112be224417087750aca254c23e872b0b7a1744590895a800306644b3873312161ecc4458b75129e24243de892911fa22b43e987a51056000444882e10eea12f42b2872712a616f45acc47d0e550006000872304ba2c84172895b0eea1dcc2b286e512a6258c5a2c47d1683174c3954b338e5e24243de892916ad2bde12981a29287109c5d748ad96820b84448c27d04ee05a45a247e1922e22b23edc0690f621f6a0ccc04503321f845db481b88b6165a3f0c7e116e62bac0b482e10502250c0c0895f1036255c3c984c712de253c5ab8a9516e9206e170889112d61e3c4b78b97103624a44a587bd09922224588489185c22bdc4a382c51122253c264894b06fe2ccc3de8833119e0a9c391861e9667009400f8867074d2bde1708025003e0bc44b78b9712521ef4433888916ea2bdc4a747ed97ae1dc23f0c27f0e922bac3f0828112851f86012801f173219244a58b3312bd0c36467892b10cd06660cc830d023e2dfc4ab430d8042007c05c87e70f6e203c4368b7c8333008c00f87e112ae1e544b58bc316e62bac14587ed05c205a4263894f17062dd415f830d1116223c13387b30f6e202c46481991722250a3f6c79312de1e544b580250046007c5b98aeb05161d241708169170a250c0cf8b591016257c3d98641118a1fb25e1c021003e02e43f187e50fce1ecc3da87b7111621244078bc317c51f8608f801f004202e43f287b510921f843de892916e60b8418a8b9712de1e3c178896b058a251a5f1c023003e2dcc575828b05c205a43a48315057e067c13381a512852f8606a850297bf222c48f88b69037009400f845b0db6206c1d54bdd8dde1dc25edc28b0e912f6606a82bc90271eec409480d921e20325ebcb2911852f5611e82fa979f157c3bc4af196762b8a022caf1008a2f3c4b34bd3804a008c58c4bd186ce182a5e7c021003e0a145e3c0b9172b1fa43dc89130e69011602281cd85c22dca022caf1172a07344b78045176f09fc012801f0502250c57581810e8a257c329894b16672f1c1bf8b019602235a022cb95127a24dc00e878f0f2625ac4ab828112862bac5b98169030205e40be82f905e2257c03e894708420b1402287bd1126233c5e38b311122253c264894b06fe187c2de87210e56130c547855712a5224628d889116e924ee529888c808b011449d8845116a0c5c12580690fa61e943f780c10aae2eda0e6caf1172a07345994bcd86fe2f2e36d8bc98b7e186a5e3c1690302194c327895f1296256c1bf8bc58b7e187a57bc4c915ed2cce13f8025003e0a044a18aeb03021d144af865312960dfc36d83a710372ccc3b947ed92b61a9c2fa41cd972a0a044a18aeb16e606044af8b570302257c0b4827f008e24ec0008929125a24bc3de87b30f6a211445a883511a607343f68317103625ac3ca89570abe092c36d859708a601a430e87d30e46171c3d282a5102e072a40dc9290f7a22240b4881b170a2cc45e1c4c716232dd44a7481b8e961db43cc47ed857e099c0b1895b061316fc36d861c839b24a43de8845008a24ec4a380bf16221fb43f787f108421e843d287ab106e1f4c40d80690de207341258316839b24c43db882712521ef4461827f008e0114012802300020afc18482cf04ce08b40b181cd12b6171c34e85f2972b)) (q (ReplayFast.packedGroup 6 0x24bc3de87b51112225c61647ed8abe170434a86d50fda17ba62fc99913621a7c658899d098e26942e085e500aa014c364869508b617bc46188c50f7a1ecc49488f1194226c434a84c7134a01bc03585f30e2a328c3688c5e999f09dc666c2e10ee933162aa8cc18da21e1265fc28d04f132c62e08471069e2bc2654c2bf0ed5213e04c869f1962213c65485f31369319614787448be726c42e0869f0be626944dc85ef118a231c3d987b511e22484643874f01e2146c28f899d099226643e8c9b1127a01fc22d8c1d0e2a08840fb8c648f431e843e8806899730234044827f1815213e658884f0d3e26c42e085e51972330465f4a518e4e294439a4cc180aa014c3c786c90ec932ee0c38aea997326c434f8cb1197617044278cc5197233043b34ccb830e18fa664c1870c75330602a80511981331666289a1198f14c43b34cc5811e022c037806b09ae331425485850b6d331626b8099011e022c037806b133a11cc2c285b70a0a124c44787b7119217ba661c11f103532ee42785e500aa014c0288cb919761b243b58cc18952153265fcca7136932f6399890b0f6623142f74cbb80aa014c2d388289973213c2f2805500a632e42988828997326c44de884f0bca01bc036805500a601444a089a50d921b543b5811f0a0a12a40538015002e024c04881e307de0aec28189950aaa164c5de8776996f32c465ac69f136232ce2e085ee99631a544d84caf87de140a5aac2e516a9213e4d88695109d32b62388492909f213c4da869f195326c42e08ca797ee17ba59dcc35069e2cea427c9b10d2a213a64fc5e30e55213e04c869f1362170464f85f313491eee3dd884e993f0afc64f869f136217046538ca312521ef446185ee994f161c15f8c9f0bca01540298ca71952133c2548cab8d921d8a654c74100da25d402889410992194c32380a7002a062c13c4ca784c21d12652c6e50c35328e3c78ca1990a26f264fc69f136217044dc869d190e32764908c9b8f6a231c2f74c8f988a26f263fc4710a36325424945f38996131c4cc899d08e20d3c59d85f28d3f26c434f87b30fc6202c42388d1159626d46478c7e99331b543b94c9592761d5a63fc5c1028e31fc648c991192202640a3828104ce0afc575827702d20b8464a80af192f094c0d04c95850202e40cb831099270a0405c4c91828e09aa647cacb051626d2642c6d5188932060c7871698ff023404481b3037a05a43248a831359294e52988c698f70a2c1334c71934a316e22d8714983b116c38f4acb983a1a7a3f4c6e50c391e9614387388f47141425b469f9362316c4c88c71136a2b2c3d187a5057e09fc39a89110f6e21b448687b5109205240a688c50f56170449e807f023e04644d284c5133200dc34f47ab84a60c6a3d2c14704da31c44da8c5b13221e8c13f873512261ee43f489110f6e21b45658149029a23144d885c1127a01fc04c87a50172047c08c89a5098a266434fc7ab000e1e7c3d087c5009e1a7c41bc34d0bd91eae1a18377074d1e9662d89910f4626c463889b5159609fc39a80990146127c254890d0f6a22e44248149029a247447f88c50b82179449e807f006e065c0578999098a269464083190f5620dc4dc87a50e4e1f1453cc479150120de02a805310531b243b547ab85c226c449e807f00de01ac02a80510526265412e8829105e1e843d587c5106e1ea4003831d07de1e9416780f1056e164c06c855509f51e962e0869d059a17b43a78403009d1e8e0a38267159631c44da8c5b1322051c143873512261ee43f489110f6e21b44078149127a01fc63d89a5098a266401b826b013229e41bb837b000e1e8c13c87a502d21f4c0d0824700d129e601b83a707520ff453c4c7b828e31e46424a79850e05240a6893d00fe32144d284c5133200dc1a180b9000e046453c4acb98e226d462d8991118a222c0a389b1133a11c46418acb18f609ac1338099057e124c1438735121a244c3da87b910921fa463f4acb9362222c62d8991029a0524462899d190617042388147127a01fc037805500a2250463e8505191e09b456580a70692005c0498091000e0fbc3cf87a10f8a013c2898501134131f66418c7d09260d2463b4c8f9362231462d899118e226d44ce8c8304fe0afc39a89130f721fa448687b5109231ac63fc149029a24f403f8349091e001c3cf87a10f8a013c08c8c7e991b18b413e4c8b8a0a0cfc25b4c898d261daa643c69d0ea1321615f8c809907170434f83510bd93206143811f0e72243448987b50f7221243f48c7f8636065c05c4c7d8b8217b424c84910d3e31fa638c8c518e231f263fc47518ed31f663589b098f711c424a8c79813209aa638cc5b132205240a6888b127a01fc63889990992132c4ce89a506a20d242388c770926147453d4c77927a01fc04d8a7a98eb14843a74c71869e26742f5891d028e179402a80530d9231c2639c2bf04cd31c6145826b04ce12a415f8b7318e21d444dc4c7180da01ac16a82fb18df1e3c3b14c6d85e22652635c5c118d31a542f64c5b98b626b40a3808d01120604633c2890365319636b881e98c7047c18d4a87823a207e54380688f63207c1e987b110f531860fd81f50635316e4d885c10d2a1b4c62d4c5f8f0a1d8c29b857c98bb0c341d04c5b918a051c2f68c4f136a1cbc48487bd119e18740958c5a989f) (ReplayFast.packedGroup 6 0x1a0c0f14d6d828e17ba6b5c6a7135135a66af85929acf0afc3a94d65983e35744dc8d5b0f661414037805516e226543a787530d261a9c34b82bf135226c42e98b591aca1a241f6847f0e5535963c1872b19ce0ada6b1c14718f5358617887869abf20fc45a4b6396c61cd26aec7b300de01ac29b85410af9356e3d9806f00d6160c29685849ab31b6c3b84d578e621a9c61d4d5595ce246a6a9c7151aa324a46a7c92b11dd3536037806d0d261a9c34b89a9136219042e9870b0d11352e5c187529a932e0c3b84ba1974224826a3c74f0d4e1a5c4d48d45968226c26a1ccb10db635064d88a99135934fe40981a29a7b164c3a98d3b96be22da69cc6d30b8e186a69bc2bf0d261d9269acd3306311ee63dc88bc9a630b84698871682871e3c38f871d0d261b443698143136134ce1708d318da21e1a697c80d117134b6051826c86030c042c94d2b9a0e1caa694cbf50ee1349e2ef872a9a4b19043854d238d2617b2690cd1f17721cba68fc45b0b1d34764978d1b921e234a68cc6b70d11345e61287349a2b227c47e892909be1c9c3b883cb0b7a199c36886891361344e36d86d51a2326b44d88d0f8bb21a2267ec099092d33d615b89948f7b0dfc22d84c311261ef445a858e8f7330743dc88f88f6b193426747b38f6a01ac0378cf50afa13ac67e85550a0a1eca683c015002e178a680c895123e23fa3d9c72b1a0226d43d98a990ba22b044d4884f012d1ece4ce89a508e201bc4ba8d070baa0e54267808f011219341e1811f067e124444587b31a1b22dc2c94d07935a26744d48d091332341c3a08653023e264414082530b2622dc45e87b30f72222c4268cad0636342e15f8c7c9a1311c41bf834f1543130c55084909a0f023c0448d031a0b0cdc19883c29a07023c044806f12ea01544a0839506e20f0a680c72d09a12b064ba89410bb62b0267ac7b5133a11c42aa8505011e02242cd8cf5136a0a1439a890912161ef43d988931116130c2488375067e0f044cc837f069e26b44d48cff8ba21caa67eccf5136a155428289a519f70a1467cc11f0e66164c5dccbb9121933d667a859d176533de238864d0c8226644d6837f112322446564cf580de01ac02a80510b06154c679c78f176533c64458cef8f6633b645b87b7823e164a3dac50500de01ac02a805109ce15442c2854d0f22166c3da87b699d720fc48447b7933a33b413f8cf1195a0264136814719de33ac48887b7101e02ac13e828902d2067c4c84cef8eca15543c18cef11261ef44848cea99e32674676888b0f66242c6754cef8e522674238808f011201544a084c306ea09c431f89ad06fe26641e083c70c060cbc1b84ced8e8e26d41428c7d19c732b45a7cb4f111531f604c82688f6b139c02a80510a9a166c2a8806b00de16143c88ce313421ca44ce85550a0a1d843da82770f0e1b440378c0519da22543d988a108e224f403f806d00a60b5412f899503c21a3c4d88c13112a1ecc47f88dd11261ef4461888909220cfc30889a90b822b74335825b0d4231f2676c27f0f0e01bc6028471011e0224036897500a60b5412f81e10d1e26c42618375176609f414489b5031618b430683c71352266439985c10d2a24445528c3499d709fc5d98ce98e6a26d2673c06b00a2025406c4ce5878e26623dac99d0f6a2ecc4da47b5857e0b841428733121624343d987b51116212465680a90629338e00c801509ce121a0a1c06f00da014c3c387850eca1d8c67182ad03c2050c602868899c701bc02a868d0d1613a419d83ec99c30a3c66fc99119bb094c38b4ca1811e022c3c984cb0b6e26642828aa28fdb213c34f89b10b82023c04589bd0fda269426584c713322674238834f15c6230c46388c90f7a1ed43db89291242223c24885050daa32842aa85b70e7e1e5413489b9057e321a650c1cd0ef51fb64de89b10d3e1fb262fc6d118891f4634f89b10fa226f462f87ed1349317e62f873b0d3e26c42e085e500aa014c26584c713322674238834f15c623243db888f09221b24282876298bf1f444de89b10e761a7c2e0808f011626e434e85ef1186231c3de87b51252248465089a50daa1dc43a785550a0a16da3e8c69f1362170462f89b90d3a17bc46387b512421f444cc84c9099626744d28cdb8a361d3a3e8c9b10b821a7c62f89b90d3a17bc46487b7111e1cec047808b0fa22674238834f0922141428d8511134a268463ac56f0b6d1f464d885c10d3e26e434e85ef118e1ed449088c50f6623c426389a518ea321c3a7851f0fa1317e34f89b10b82317c66cc6950bdd317e46487b7111e1cec2f2805500a61b243b1850518be269426584c7133226741a78cd788e2124262fc73b00a6179402a86c90ec6141446287b3116e161c62f899d099214dc4cc89a119ab116c655c5570b1d317e28288c90f6e223c3a0873b109e1794037806d00aa014c0288941091211c4248854d069e266432386530e0e1e1413584e702ce30b609e872a8be71a7c4d885c10bca01540298c5f0992132c4ce89a50be61cec65545f3936230b466a878f13721a742f94cd598be13244ce84cb134a1a7c4d885c10bca01540298cab8d2a17bc46487b7111e32b4282851b195626e2669c08d011233461468c0a985b317c26589a5099226744d889bd0abe30b4658c6d50ee1328e3688770985b11c404780891252))) (q (q (ReplayFast.packedGroup 6 0x156c6904b0b811e02245854d199a3226b4321864513322644047808b0b7226943c289bd0ab6347c45c8d41921e24343d24d19811e022c2dc89a50f0a26f436d808f0112156c3b8892f125a24a4487891f1256234c45088b51a3e26641b383c106ea186c2de87210b8e137c4d883cb1a31203e05b849b13421ecc047808b101e26c46a0864d0c82193c4cc89ad13221b4c6c989a508b6366c3c2864d1332116c3278d991321367e47b88f51b3b094c38e4d9b8f1e36664de855b0ee2094c498871d1b2f23dc47a4d938f2a16e26a0c0b7101e26c424d89a100a2015428287430f1e1d6c3ca89bd134a15342ad8d41094233fc4d68d93196135063a18795134a1e3c04780890c160f243948d411331365619f83671b1a26626c9c92f067e0d9c487899910d636361bf8d4788b60e82407c06f00aa1adc2e9868907da0ce439540b7893601b4028806f00aa32dc05b89b5101e33cc38586410c161d0c3ca854d09421caa407c06d00de1d6c35b8b070e0d02de65b86d1093626843d9808f01160224036805100de0154282880f0d261d6c35b85b90e0e26942a680b71a8e266432183c89a8f116c38a88f511ee22ec66a40b78a0a0cfc1b3899908b61c5447988f5121e23dc435890d11760eac39c80b70b3132de036806f0ba61744383480f8da226842828cb7135a351c4de8d8d133a11cc4078d91867e363e3978beb0921203e30586110c8619140a3899913220a0c129872f1216244448f88f7111623d440784910e3a0e7c0d14d8d8a0a15044d2855b0ee224a449588b51a3e26643218bd09a8f126c3d98cb7135a26842828d8d0c16190c6a34d8d89360154028808b011e1ecc684854d134214141b38d47933234de045808f1a1226942ab8d20996f126c3d9808f011601b4028806f00aa18543858cb70a9a34263c885b8996f185424d89a10a0a15044d28cb7133211dc2ab87bc99ef357c2614cb7811e02241b383c1196e0cd43954cb792ea01bc1ca4ca380de015400c813b07da1a3a436c55b1a511f162e881630c8a183a3b0c2e50ee5126e43685a713421ecc0298051128201542828477093626d426384cb133a15444cc87c513520d3c2488889111e24ac47b8893113e233c49488c9192226f42b284c309be34241ba83cb135a328c3f685d90c6e18fc3a08649030e059c344876104cd32463c286d1164a26b4602c37f17912c9637a8cb695bf1b6c1bf8acb95f21dc23e2c49b136a0154028886d098e15444ce89a10b4e1f144de856500da01ac282828b0e8a33dc63e887385aa1f8e17d8b728f8b21b42d3805500a2126c4da84c70aa21ecc3c484cb133226743e28c6c8fab005400c84868f8b14141488667195a222c48f87e31016211c14587450c9e26441408253006e32440d146678f661e14036805300de0264145826904d61d143b0815d0c8217ec60281e10d1e1c1a24dc9a108ee21b42d387b300a2015428286670aca158c4de849b133a15443c2878905c20bc414289950da201fc49e873512162444486891f11ee243c462888b11fe23d446a8849195a124419f8873135a1f144d485bf06a20d24393861d04b6001c3d38c77120e0b043ea8313043a01a23e2c735121a243c424806d00de1c1c35b85d30eca184415f831302c61f12439c6d10dea1fbc4d488731322094c38b8d37062521ce04680890c8a060414481ba8fdf26c434a8acb19651f4e322860a8f8f1f54034449b90da141424d854113721cbc485891f123a351a3cfcb250e5d199e43689a108ee01fc49e85050f3e26f4142873512162434484891f121e24ac445891d114223fc497889309be13843b88775098608ac219832500d21f4c48c87ef0f8e21d4333899d0a8226e43a7875301c62b7a333ccad092203841fb80bf07aa0a7c33387268f3f0a1443689a108ee169c3d985050e6a242c48f888b0f3e15044ce8cad09220cfc04c89091256224c2618375121a243c424872d011e022426980a907861e24170831506320afc1368c7d03561f1612989908f3f268423b89091256224c261890b123e23fc450891d00fe24f428289b90e9e1d4c26f84e107f60afc07181ff08560c9405d804f0f8a2aa448b89950f3e21cc14d800707aa173c393486d9342014402a854d10da153a6c1c8b91a3d21b64d2849b0f6614146c189b50992266423b855710da35064de855708ee116c2c788b9117a243c45f88971266130c658837f1a8121b626489990f1e1e14368845b05161d146c689ad06fe130c44c88f710da23541d4861b006e16fc4c8864f135136363c787450dea362e32087d18fa226a26c4c37f1b0f130c44c8d8591ee235430d4d83934a36062828d7f8e5e35f6486890f117235ee2ab87b69af335ec48788b91af135ee486872e9af3156c3db4d77977a164a5dccbb90e7132e61438cb9132135d645f88bc94fb0bc453e4d738d2e1d3a6b8c01701aa32ba6b7c3c11331356e562866a94fb356c3d9806d00d6014c028878d056a0adc53e80d919ce00546b7872a94fb13bc06a8a7d0e55356e3af82bf1ab61e4c4dc89b50a0a359660f87529abb1a9c2f64a7d80de01b44ba8941158229f43834d5b8ebe2dcc3ce47b39ab635944da87b30f022dca3d9cd65136a0a2c6ad87b31aba01bc036806b00a601445d984c70952126c2be826904d613ac16f872b05e21e1c09e82bd1adf) (ReplayFast.packedGroup 6 0x1f444d689bd0db611c405b850506fe370c4d48a8f1256222448d84911ae61d3c19f89b10d26174c3058d4d09da1caa547c8cf125218843b9816918851f463e887b3193a339405b8c9d1b9225044ba8a8f191e14dc02a848306e232844d2899d08e2362c28289bd0abe30643ba8dd585c2372e0c3827c9833023c044892f1252243c4958897116a130c68f83751831372654c87d0993b32843e885d9016e014402a8dc8991f1f446c58ca1134a176405b894112ea14146e589b90a6e1adc4ce860b0c1a11c419f8491111224ac4948c9d0da21bd46474c9d8bb218e464e872a9b971f4465085d9016e014402a874b1b9136862648da09943362c3e885d9016e023c044894100aa1414298852d137226742388dcb1332132c1e383c907120cfc1b88dd51941372e3e880b70a6226e4296899d08e2362c2ec85051ba6372c4d44ca1928225d46504dcb928225d46e5888d121e2484650c74f0d2632826e5c94112ea124419f8dca9ba71a9c6e94dd5927612426e6c90f1119362e05b85050c82191c4d489991b1626e43538dcd134a14b44ce84711ba70d3c6e7c49114aa22326e6cd8b00aa1f442ec80b700a2161c6e4cb590aa5342638a8d0911e1362e32389990c8226a43e880b70f6614142988537134a2674238834f0922222c48f88b7164a33963c78cdf8dea1e12592c9bd0abe347a3e8c0b70a0a26c43e886410c92191c4d489911332170434a8b250a6e26742388c16964b1a542e089b9016e14143a78921123a243c48f88c710d622dc2f6834f133a14b44d2845b1a3e00dc26083a88fa31f443a189b10fa22c944dc8697016e141466f899d0a5a26943a4827f19ca29f44ca82c50eaa247448f884719a626441298c6299cb26944dc8697137a157c5c28cb099bf26c43e88b2513721a5c02a80510a0a12242a9874f0f26248c4de88f70daa23d46698cde993b04e45474b25816e023c04485050a6214dc4d2899d0e8611c43c789bd0daa157c3b8892f1252243c4958897116a130c68f837519c91f4659285d113521f4464e85f31b8e1d7c39f8c7c993b2c9428285d1135226e44d886950d3e16f464e874e8fa32c942e887d0964b362c02880551b9a2c942d38553094e26e44d880530a0a1b2c6e786970c1629f44d489950d3e170464e8b70964b37344d887b300a601543658dcf0f0a02dc4dc87b300a225044ba80551ba626742a98471164a26a4650cdc90c192c965928b391941374e28284a70c1626a46b98a531649374648788c69b9f01540298dcd0d9601b4028806f0e1218dc6e88553094e373a6e8c97500de132c1c7832b1b9f182c3f689a89b9b02dc29b899d1b1611c429889a5136201b40378dcd0f1e26f4384855f0daa18dc3b8837515f137366c58dc69b97183c6e4c15d151e1caa6e3c28b0e891f9648787e49b0b36144984dc584a60c626e1c6a7179637066aa874e9b7f243c4354dbd814609a26ddc1630c211a1e34382bc9b731b6c36a89ad0bb226c26d1c6d30c35364e2df86a71869346636887149a13247c68c45518b7a2b046d189ac89371b4c4d8429f823e166205bc7b3011e022c02880550a0a268424d80b70a9a15442dc8d091b261d7c3ad89bd053e26d26dbc6db1a51360655788989a232cac3b840b7816e26d46888541134a36044d040b7893602dc5d94db59b2e212a6d9c9ad0dca26c26d5c27f1a87047c18a4cf59322194c1e340b7816e34442a089a513421e3c4de855b0ebe126c28284771b56350c497892d1252243c48f892b112e228442284e1017633d468f899914d2023c04483c70ca626441298db1823e0c62689c6d11a25350e4d0855b172e1dc467a8ce71a8536ae23b855b1b6502de6888541134a26843c789bd0ab61d7c05b849b0a0a11dc6d58db11332116c2c78db3916e22f448f88bf114224cc2708b97017633d26d8c08f01120f1c6d7c6531b5136ae4d483751b5626b436d8bcb1b5b34743b84dab84fe1d243248da985022642688c0b7093626843d9808f0116014402a85050a9e16e46d48d11136936a605b89a91372369e2828da58d4e3082688c477137226a402980550f261b3c4de86a70aca1d3c48d892b113e24a426f877119620f2c36886db1a21368e36d861a901f190431c40b78f66023c24d808b00a2015405b854f0b7226e4282880f137a1e4c53e89b5132a366660f8b70901f268405b85051b32203a6d0c64d1615366e56f89ac9b330afc2b289b90ea6248448d890f12562434494877505c21cbc5b989b49a3324743a7480f9342159424d805100aa02dc2a8880f125e243c4868d191a6f291c4da4d1985161d241348267094634562fd872a99eb0b841728cf4901f01b4035805300a21dd417082e5132a0ad415b80d919ce00545a081e2816f02dc3ad875f101e26d44d085051a2a266468c89bd053f1cbc2b2847712162434484891f121e24ac450892f053d346640789b5093626843d9808f0116022402880551a1226942a6836716160f04328837513220a0c23b8557098633ac39c4d15901e26d424d89a10f66141469b880f136a02dc3ad875f134214144de8d19134a15044ce84730e5e242c4868909123e243c49588a1125e159414fcd1509c21dd405d82e1053e33d268cc5870f3502de40789b5016e126c4d087b3011e022c02880550a0a16e44d2854d1a322c2c4cc8785137a)) (q (ReplayFast.packedGroup 6 0x354c62248f591ea23dc45d4e2f97e20ea2716cb5f112938ae15f8df69c532e0c6b94e278b7e27fa419c83300d1389628284fa9c47142c6b9485b920e216a710c88310b3246442c4e1f8d2a280a70ec13f0569386e2e985d703c60ad270cc3750c6d385e6228e159aa21c5a709c50b0e9d38465c18750923b247c48e87509c1f081415a4e0d8dea1e32705c6d10f19382623285b29c0f1b943b84a6b94d601a2702c1df0569380e2aa87709c0309140b481b29bff0dd46fec44d078137ee32787449a9f1c54467cd4f119d37e623b89fa9bef1c5c3a88df596be23c26f9c3650c1537c615e82b501f22a22363c6930e3d1b16362805f0d8d37be04a8d2a90bf245c42f4ded8bde17d42e183529bd7060413a4de980ba016c3644de388fa14dc3b38c0d174713ec10a80f9156a0182449cba31125378649088b90a421d4c0748592999317746644d858e4636143b94ddf84a60b941894dc585de2b0a6d7c54b0a9201826d5c5450a8e0182685c5071af134062ae859719ef10942614cf382260bea670c45b0da61a5c38a4ca18e622c8c30f4c9184d6099c08080a698db0b144f04ad595aa00b43074c178b7e305a47fc8ff0e4d313e0ab860c977700c45dd4c19805200b425a4aa388e62a8a5c8c2f90f112b761a78add0bda2a944814b25931201f2486c4fd09fe0ce41f748d58b7e170451748d381f21402464c32d07dd231e50984c913d520e630d88390bd923163938d01098522f6014802d096d225e31589b9028626a428286a7137230844da488b8f3a1e123e8cb7118d918ae4d487d10f66050c4da80b70a6226944d68537133a11c404780890a0a1cbc6c7890b121a242419f834f09a2247c487892b13320f041e4888b1092224c1ba862b0c96124c2618991015202b42af89bd0f1a22361708dc48fa302dc29b81430a6226944da87b30a0a13443e8486b89222ce42f847d1935226743e889bd0b7e1854238808f011201ac028897500de1cbc6c78911067e0d3c47b8d6f133223541e0861f072a05a400b84830666140c62580d68fa311c42af872f1b1e242419f892b1ade2e420a1c7d1135a22344d485bf028602dc4358537133a11c429889a500da250403780550a0a33cc4de870b0abe1b6c6c38ddf1ade32c41b889b1149e1d6c5d9488d828602dc4358537133a11c429889a50fa226b4047808912ea01bc2828c1913320dfc44689bd164a157c67b488d828633cc4354667869e0e8459b8490828721ac6f0878f016e1ecc3c482e10fa226b465085050a62269429b899d1bc611c433388d1119e234c48f892b121e231444588ef108a050c4d485bf09220d3c4cc8daf057e1d943498ce10bde051c1334667816e21ac29889a51bc21e3c3d9878905c21f444d68ca10a0a14dc4ce8de30cce222c446888f123e243c47b884711e2050c46489a90b7e32444cc8daf057e1d9434985ef0bda1c5c0a38253189e2642333c0b710d614c44d28de10f1e1ecc3c482e10fa226b465085050a6e26746f184711a16243c46388970cce130c1bf8999023e164c45e88bf109a36bc15f87650d261adc14582671352051c5704d0b8f1e11c404780891092050c4d485bf0c361244249837506fe0cfc4cc83c30e82342c6d7414391e621243c786b70eca0afc6d587450c9a193c4cc899108b6094c0a146679bc213043334de78d5617ba333c7b3016e1f444d6886b0f1e32843c48537133a11c4282861b0b7e124c4d482f10ccd36be08f8dab062a36bc3a24de18fa226b443580b70a6e26744de8531134a157c36d85051bc124a64978929121e24ac44688b50926379605485929bc726b4036806f13621c1c3698d45137a157c6f0c7711bbf24bc494890f1256223445a8d958b26362e0548cac9a8b1e3c3c24cef8abe1eda647cb8518892a3e349874e94fb33bc48e486b816e2a3c29689a513721f444d687b3191e351436886d30db632844d889bd14fa1e344ca82e1058a362c490891d121e247c463886b11a6211c6d58b45135216fc6ca82791ade05a430f4ddd8d263706129871e9b1726e43d987d1135a351465086db137a29f44ca850516e135163e88a8f137202dc23e89ad0a0a37744cc837f1b8226a46c588d1123e24746b98d449b171f444d68ddd13320dfc54780b708fa362a6eec5050fa226b44dc8a8f191e36844d485bf0d4e37046b7833f1bb717b452aca55118d37064dc86a70fa226b42df85051b82186a6b7c08f01120dd41bf8d6e9b2b0cfc6ca89a91bb316fc6ae4dd784c6183a6e4c45b06fe186c467892b10ce327601b83a8991f1f444d68a8f099226641bf80b70a5a269422d84a9094e26e423e87b300a601442828c9d123e24746478dc90e7e1cec6eb861b0db626f453e82df04d1375e2de85bf0e9e2fbc4d44dc986fe32846c5cd4d0c35323e467892b116a219c6474d4d8b7a1caa64ec869116e323e1d480af0b312a3e4dc87d1135a1ecc047808b00a20154282899d0aa611c454785b9099626641bf8c8f135232746508b170c413396170827a99431b4436d878513793276238806d12ea234448f888b09260264575828b0e8a09ac327815d0315323e1a78491111e23dc4648d92951f1f444d6808f011225d403785050b4e1e4c4de8a8f133230644d485bf0d4e370c3a7837512420f04487833f118e17b260cc64d07920f1c1ad8394951f) (q (ReplayFast.packedGroup 6 0x215a77bc253120d3bd622d89f29de730446204ef197be12425d7cbaf12113bbe6ba858e925311c428389291d2d3bb619f814717fd3bae082854c9dd3133c3a14ee78f7624d2772cadf13ed3b8e2e38d889dc3190432689f09dbf171c3728edd90a624b43b84edb888e0e3a717c89908b600dc7174ed98ba2190431b4ed793f23b561298c1c9da7092440f4ed188fe0d8419e4ecf90a6306a766c5d10c153b2e124871c9d930ba440f4eaf829a0b0412681c31d5d3b1e12983128fbf1f7c3e44ec585c62962761c4c91d83191c3a14ebf810e020c2cb4ebd82de05b452c4ebb8b7e17044ef86f513c13ae650c8557141926864d08013001e004443f4eb786aa001c42e4eb58b7e170450086f514053ace2df85c1141e1bd45084eb19062236c609866a9d3b3a7405f4eaf8d421f3a756c16903413aae429892c9d5310ac1c2800710c93a9e28c8ea586a21242751c3d51d431e9c43b4e9f93fa155c4fd4e9b8b863a6a74ecb9314ad3a6e2e28a589d331ccc4848b291d2f0b943ba4e959d2a157c2b28a0a9d2b288c2ab8a169d2707443464e91858a0c4a747c1df1be13a3622c8453103d3a2e08880d89d130a1c01b81a29d0f288c2858a169d0b0da43084e83847608fc0a24e81830a18fa73fc07b08821a4448781e09cfb1114220833c9cf710ec2354e79888a0e523f4c5c70fd139de50e850b142139be7378a3b0d3a28b273aca3b146a39ce36986689ce3044406b4e6f947632745164e6d80de01ac2c14e6b909e26a2734c8d50d3a17b264ec5c10bd92aee22d8c9c931b112438580770b05262e015802904d515fe2f0872a8af715fc03c857a931301d40388582930f11fc693498586c60f024c1c5db0c6d260655d8a1c92ff1cac09e826692fb1a5c3538a268a9f25ec2a784ae92f712d408184ae92f3120439549458f6614d44a2497790fe142c47e4941802a25024bac6390c7e0ed432f497380ba035a4b6c033006218fa4aac689121e1b3a4a2c4e90a72243c0304941814624e613582690422059a49bc47d07d60f8c274836d095d24ae26486470e91247e1f5833c9233132448bc64d0e91243e34482090d21241e08f82810635241652785d306d20fb43444903829a2b82480c59511ea1c7a00dc951003523fe4b6890091fb256447f48f792d223f2475c97111ed22fe4b288ea9163253445f48a792c222c2450c95d114d227e4a288a09137252444f487f92aa226a03ec94100f921f64a0887e908724fc43e402f804e00ba117c01d1085080e11782028077009c01d403d804e00f201cc081007101f649c807c8027004c03e4011802201f2007c00f00f9006e4be801a9203262c00d48ff9302006a47ec989003523de4c6801a91d7261c00d48bf92f6006a458c9850035229e4c1801a914325dc00d489f92f2006a44dc97f003521fe4ba801a90fb25cc00d407380e6006a038c071003500ce019801a806300c400d402f805e006a421c937003501d603a801a809f210c02740079086001a3fec8430ff9201e42188068f87210c3e14069916201a23d6c8b10f5921e645888788f9723ac3e547af91d61eba3d4c8eb0f511fce48387f28f4f241c3d347f9920e1fe23efc9070fbd1f0648387c090eb24644534855923221d240bc919102d1fde48c87f6907b245c41e4815922e20523ffc9170ffd20b6487882c90a7247c47f4329923e0ca2428c91f114120d648f8834904f24ac41348319256227a100c851040103ce42880f28fd721443f54821917e2082417c8bf1135208e47b8822845b23dc11647cf91ee1f3a393c9050e4d20b64808726904f23f4393482592061c9a204c87d0811208e43f84088653214c194482190aa0ca212ec82f04b91fce416825c8fb320c412e422d904e08b23ebc8250459080641182008f9f208410040f38fe603ca034c7d900d11f2e3eb8068809f1f3c02747c98f92013a3d7c7cb009d001e3d780068f5b1eb400347a98f52001a3d3c7a7000d2b462f08ad0907316fc41c4d71890a35c2650c5bf1941391e2e98e46994704f46514e678da622b25d3c5c7174d37160198dc4981317746044ad380662b4a04ec021013905460118150829f008c0a74355804a0d5256cc02515b10d4e012835288bb021c22e4acd8bba2b3201cc01f0071080e0468202980700b46014cd38c92334a600c02d180111ae047846a872b00cc1ca438f80660e3a1c8c03307210e4e019839286df00b41b7446d811e11b2234c08f08d1119e0478466814f00a40534257811a095a12cc08d04b1048e0458122824b022c092403b805e00ea093c08b024d00f6017803c95b707b456d4ac380662b0a1b5c02d06d509560468254831700c40c54371805a0dc21b6c02d06d90dce016837282cf00ac0b348c9881a2322607c02d181d399632787488407080c12a4e6387d213ea730c3e90d1d397e26985b09cbb35443b94e5b87d21a2272cc3e90bb21bdc3444e5787d2112a72ac32b0c75238647b88e0923b24743994e5382d20dd431d4e518cf21832727c67f0a01393623b8af89c9715944fd48dd923e2372724c3650c25391e35c8689081a182a48ec91d1215391608882b69c87075c15a4e418412078a71fc44d0b2d0d5e1d483ab063e0d5a3e6c04f11621f3271ec5651c7711dc2614e398e4217b271bc6970ea138d628589fa9c670cfc1d04e3188b6) (ReplayFast.packedGroup 6 0x1a9c129892d12622d7c6cb907d0e3d420e2e086d50bda3374840cbad11e13fbe22e8fef110541fe1668119063541f6353875105960b34162874f20f60ffc2118429084e149c6208cdd08ee2e744788851017e139283dc7510e9e0b3416583ff203941e63bb8d5119b941262a087630ece08548248061082e04362d885bb021a048a824c0ff0202412283ac3f706a540ce81985eca0df058c35d86b904ce09ac08080609b872694008800f11f93206359875097a71a9c2df86db19021dcc8378bd30c3620e46e188d11a3600942018bad16be23cc5708751205e1c5407881fb1882250c3d04bd38db632043b9906f05c21dc42df86a720ea23cc4788dd11a362e7c5af8ae10bda2f4c184874f0ea205a420180f103f641c439789b320ef0a2c13a50758db632043b8843106fe1dcc83785bf0d4e40bc38a87a1110241d42f68aa512461d3c1ff858908b941d621883fd0abe1172640c6db0b7e1a9c497892d1262374468d8b5f1b2e2b842f68bd3061232043a78751205e07ec095840301e241ce3e687fb029d41c65429068a0df1b6c3538227043e0c24467c8cf0e2d41b637f878ca0d7176c2ee88bea0d310c452b506783020a340dc5065868629ea5bcc4b3096a04145bc4a838b8e2a0a831c6050c0e107a2b3c56717b93d9604380811ec941862b38770a0bf15a45ee505d8aca283282dc47309c141662b28a14a0af15042968a1495971b841bd8acaa0ab1a9c38f50538d4e1c52828c5150a2e3b22827c91b1062137a5d7c471175d413659e8726a097092c18950498f2a150425c85bb0b6a10ec2098743076e119a823c43708cd41161d8832b06d9410e23e852d09654106199843f071d40fe68d8b21201d40f63b88cb10db628ba81dc88108b940e66358bd7196140de19f903581321252819caa5104940c66cb8714a05f021c042871ca05b0ba4815c6e30ee52d963608b64a0530d3c635502781fa16ea812c34b074140862e986b7005600b430847b3a042022c04787b30b75408e4788714a043022c04785b8a03f171c429501d88ba013c443501b89ca137c05e90198a1e29ea80bc44d0b7540562018a7aa0271314296847d1ec1404649a87bb2015403e1bf900d8c361c84261500b85023e2a804c1910625401e7c790031882401628f86ad0e9d400e29082c90ea511567d78455103d4006127871e9b17164c6e68d8a99030c243538c8115c136566e68d751b293ffe69d874e9ffb088411481a09ff724d47fcc7bb1fef0a046d84ff58b9605b430e4ff3865a3fc6206836c9fdf2164542814d1bd93fb61728d429f03190c7c04feb8e961e627f4c37f07413f9e3e087c89fcb1eec4604fe38f76241a7e2cfc507413f8622c84050e293cbe0a38f2e9fbf11cc2484fdd8b9a1e9a7edc3771f953f6608e80ef0b253f5e2e8865c9fab11f429b84b29fa711f429b8f609fa310342804fcf8c1a1844326836a9f9b11f474a4fcb88f2130a7e4c24f0d5e1c5a7e3c0871d193f1641f88669f8711c42614fc18eb613ea7dfc83111692ed62de8bb49f7b3bfc40f4fbb887211a27dcce710a013ede2648f609f6b3e8427d4fb3890a1caa7d4c50d1f513ec651b85c114513ebe22d8d1f01d6165a7d6c4570d321c527d5c2bf19113ea605e84e09f4f13841fc84e49f4b17645ac4fa3806e0e9a7d0c1110a013e7e0c489749f3b165c1ff85929f37062431f4f99830609d27cbca2517c6289a7cac6b70ed53e4e7848a569f231adc3084ecb8dc63b2a7c7c2c70d5e1d427c6c6b312053e2e1728f869f13372c0f04f87858a350a7c2c73312162d7c5b84e358a3638d27c1cb291d2a1dd27c0c5d117a13dfe2b386e11a213df65c187749ef71b6c5004f79844e087c0d048a98aba295a293c5270f5e22a27bbc011113d3dd600888f69ee724946ba859288ab147c22a40b381660ea27b8c0ab07513dbe52987509edb1b945184f6b889e165a7b4c0af03453d9e1b386129ecb0eac4cb4f638bb218e27b0c367095d3d7e1b084ae9ebb05d40cd4f5b8f5e1fc40604f59955e20925c5c56917152be62b48af917b90d163d0834514ad3d5e620834915013d562ec863e9ea7026c05c4f518f763b1a7a7c7670eca1b0c5464f4d81360d166208345152d3d2e42a8a569e9310cc2614f478b8a170c54b4f458dca28727a1c6d5143911d623a8a969e83157c6ac4f3f867e183a79ec5d30c193cee09f81e09e730fa43484f378daa28da79ac34f09293cce040808503453cc61108229033512663d08a5718823c241a88498868b11d41a284909e5f0cfc3084f2d869e17d2795c95d0d6e1b544b24f298daa289a793c5e103aa1a2a792c47110593c8e009800f00613c8601b81a09e3f19ac1fd86729e3b03041554f1b902e295a78cc5d30d76184278bc03707553c5635484590e293c4e3708a5897471d9c3b18ba309f9378e531876491a714dc3b38763042a11f445e8de311a61adc360806101f2040428084b71e23110446448d38a6e1d9c3b1821508fa22f46f188d30202018455a8501012239c2469c21508fa14dc45e84b3096e132420d836d00c20cb44694f0f8dda1dca786c6db14353c2e19f84949e13147428c8a849e0f04ec3084f0588ea2a02781c9ab103d11ee23d88529e031e8442b4d119a221cc277fc50908ab11542c74efd828e183277dc1a3034204ac0ba4ef990be))))) (q (q (q (ReplayFast.packedGroup 6 0x25dc2cc826d19f62dc421382bf0abe241c18a82470f4720cc1754475801a002c00488f712b200b401485570f4633ea0c9c00d0016002445e887f0326006c60c88f70e5e242c5af800d001600240168029005609b425b82bf0a0a15043a988fe8327262c89c896903262a9423a4969931644e45b7847592221ce44b4419380ae257423b800d0016002444f85bf131644e449f801d22d205340a4828b11ee1cbc48589111212244c48a8b35155e20fc5d587bb15f6064c650861d070211d46568513203111d649f801d212e091c11581a1016a0c620c9c05712ba05240a6893f003a05bc0c98a570f4211d404d8f4d0a1e2a128b4c98b22d225a61458968a2d3015c4ae800d0016002444f8b1906920d442df8477227224fc00e872f121624444848b35155e20fc57d916d0c3a45ac8b48f31195a295c2898a84a2db015c4ae872f121220fc23b800d0016002444f85bf12222abc57d893f003a3af28b4c0ab033d22f645e895122cf015c4ae84d7001a002c004889f0b7e262c89c828b11ee1cbc4888b6f155e0f5c8b4861d0dbe459c0a490bea2d709340a6819aa2d30f5c006800b0012227c0b7816d22cf24fc00e909687af11c402b895d001a002c004889f0b7e1cbc4888aaf121220fc57d890b175a244c89c893f003a328430d816f1d7a295c1a4882110aa17b41fd866507ad459602b802d004e458223ac05712ba11c424a83490b7e24fc00e80b902323af40cf81a1029a091c23a516386fe0d3c7d148bd8a5a22f24bbc58712ed458632b83c481e7046404d80f2a21f062c11f910ea2bf14446c7515d8dca1dca8adc3430b8617c28acc2f104ed455e1568276a2ab191c1e1515384963f1a8a8c2e104ed434608f89251aea43428a7c4c7229b1e4c3a3514b8aca1dd28a4c51b19ad419e3249066a28f06046f59131036545162e587a6a28713ec8a0c4490d1144fe37d85770f1944c61198254a1cf0de41be8ebca18f08f40c5405780ae25a4810c02900563d46145826a9e57094c18989658ea225365af884680af015c170913d001a002c0049131113e44e403ec7391ea2245202bc02d0056431c4b08bff191a003400580091e56431c4b085d1005600b45ff864300b2015c4a486110d262534006800b001244c444f91392042259439c89111212365c59490e70f1a01f476a8958a1cf3a2c4b84059831209f202bc057005a00ac86389610ba22ffc3218059001a002c15e90e703c601ec11b838f0c7d439e006800b00124084795c8ff227a00b401590c712c2174430886932272247202bd0c712c2174402b872a9d171b543b0405780160024006802b227a00b486389610ba218443499131113e44e42f280570f1a25c4398890b12222d7c6cb875111fe3cac66e405780ae002427a8e8aa18f003400580092262227c89c872d005a00a4015861504a61cc448889151b2e2abc3dd90c70d26184430985bd0ba619744b283970da61a6434d871d0c361874212816f213e24fc18d90e714ed431e006800b001244c444f91390e6224446cb890b16be094c89e87170da622fc81090c6a27b00a4015909ea27716f430d513984fe262a89bc717226b2fcc47951338da61c5a898c029005644be144826aa25b20040b9512b844e08741894f918ba63e42894c599224f1c4c18d5125805200ac891c2d504d901f62b9807ca243042c0914475927e007430f861d0866295c5428351163217b40a4840708ea124288fc5110ea5447623985110925446e129911988b61c7288bc2f3056944560fa8312a227077415e51118862186a887c2370d153cae016802b1e5544360ee82f30579442e39a8b9b062944262b4837b098533ae6758c2aa19b19243a4497792b200340058009219a25da7b5c55d1ed5441e11d82bca20b1a9c3ac51038daa2b3a375c6eb0f4144064a1845ca1ff100c3a750fd869a0ffc1d050fb805a00a487cc53721ef11f425b50f58ab61dd427090f385c202ec15b483b8f5e20ea878c5230e9d4336006800b0012146c866847d003543be11187a0a1db10bc875c32107a543a613f81b2a1cf24fc00e811d1d19439617090e38aaa1e32870c4730925437e18c80e9062543763c88784a1b70ff41ff8cd6a1b3435c18a80eb01ce32b286bc0f101da32b286acfab06253cae4ae8f2b0c212b2e2b48acaa1a715bc3c450d188b61662867c1dd0d154336006800b0012141428d88bd0035432e7fa816f212d432608d8598a18f1d4447f50c58226044415c407d8aea01f2861c5c30b8a2a02860c1b9037a08c412a50bf84a6066a85ec6db1bed42ee2e185c514f542e608b90b78b6e1cec2d94c19898e30623dec4710f793eee1e28fbb079142d631c863f0c8e0e3a6c1cb211b0542ce4928d75053d42c66ba87b6a15f3ffc68f50ad9d7a187a855c2f70f0d42a632987489eaf0d447ab50a7904e246a852c4410a01168e09381230b46042c3c450a38d660b2c3ac50a18d761ae40304311848e08ac7988311028e427e15f826c9b03360430f509d861a0ea284dc335213310e41ca509787020e0c52c509585b60b740304ae58eca1d8c16d82dd15c92fa63b287630c1a04145f4509385ae0b646d7806108361d8a848c8d30a6e1d9c3b182d705b2106c030508f856e081c15e508d8e2a422e58e8730a113088c09881c8a10f0adc15d82391c8142160b1860ca0fb) (ReplayFast.packedGroup 6 0x14c037805505aa05e40f0826b0132290c8ba87290bbe19ec280887d1342028c4ce8473167545d6348872b0672024c24f84f3090d45ce34985bf0da231c430e517184d645be0498c9098e3234468d8bad11e617b41a7899d229e31c28b6c79118e945a62f2862b050a047c39c89150f7632a66548314a02b094440f47c3867e1cd44898d751756242441f8911155e2dbc4858bad023e12242c3872d00fe01b4035893d00de12dc257809909aa02e41cb9015134211dc2ab84c31a0233ec7e584030a1a0d4c42b885d10be1f0c1c289590071405619f84af096e213c39a872d0b0e13541cb8909107e122449e90150aaa33ec2018fcb06a6215c54081290146459e4c3887c9f970c7c7e55015981a13ec25b84af109e02441f5857f10f93f66036806b00de11bc23e84c319f3155c4d0439b867e1ce448a87bb023e31844898d75091201fc036806b127a01bc18f839b013212dc240847f08fa21f44d081290aae33e47ec901487370c7c39c89131756047c49e80b909820e6c67c840306a6215c42e8a810f86052401c51658d261c3c8b0c76b15cb0afc18d400980122b92848c0092121424e0049092a12b002484a4b6580122d92850c0092141378e0048de2a0df00248374be980122fa25bcc00916f141260049048974700245d14f4f80123d3a791c0091e453a3e0048e8e80e70024039494580122512038c00900e101d60048074806300240184033801200ca4b6c00912d936be0048dae9b5700246d54df1801237c2648c00919211b3600486cc951b00245464abf80122afa030c00900c12a260048a8894c700245314a8b80122a2a63ac08f011631d289ec85706a92ea61bf845b023e157c5e58ba90b2d44e620d836ca24b0db425b5031a062244287dcbf718d5433e3698ee298bb171c1bf8c5d1b4542fe2b28770a04317047675019881a0fb27a6c20d04a9262600489889d8303e406b4e3f97ea1dd26ffc20503c12fae0048bea9a6703ec06c4ca1884e295a4b4c27f04f521fe4b4898b11ee0a1439c80090d6e228443e8a6305ba1af435f8033005e01d44858b35194214142a58dab151a040c00d837108d221fc134826d08e6059c0d5849107860d3c4584ca1801224543dd887d14c60b743b3879111fa00240188b3f04fa227c618c2e11833094c7fb49698012262c47b8285006200cc475873112d21b4436d8f55114d25a64758909165225a25f5c6d10db625b4453498b801200c4575497784d209b4147816692e3194c2674969801221f43b0889b05aa25a435b86bf14c625c43bc914b0aaa21fc06682bb0cfe2a3427f497180120b5401882e116ee03dc13d826d0512059a4b4c00900e63904618877292c3157c2c7495d8f221d8a4acc5bf1292015c0cb895880af2b84481805692b33af452b819b03f22a120cbc16f1e621872015c5ef029a0524015871f032e02e40758a7a805729ec07580b9032e1e9c38b8885005525260a68057829229ea014c4cb1d8100765f58494801b2e843a7400b8bb21be48674009803a25844c5913900ae2574006800b00120a2c14488f7113e1ce448a87bb005244f44b4811f12b225dc4a489710f22094c34a8313117e0b8458cc6f50f0d25264c58029224a252489e9139001a002c004828b11ee0a2444f8739122a1eec6ef4977931600a48928949227a44e4006800b00120a2c47b8289113e1ce448a87bb12ee377c4b84977931625a408f8959005244f489c800d0016002414588f70512227c39c89150f7624446cb879104a63374699831292d3262c89e9139001a002c004828b11ee0a2444f89518e7224543dd87aa927f094c66e8dc1120e00ae214845c805300a4015909f001a002c00488ff131644e414588f700ae257439c890b16be1a9c3a848bd8d6620ce165875088eb02ac0d143d78aca32c2188c79509961d0a00ec98b051200720c9c37f005b11dc2ab84c2803b262c145801c804f203485f401d832611bc30a800d0016002447b872f121220fc0138959003a130c6158375062100760138959001a002c00488f703261854014802b04da0afc0168119003a0dd41bf831191624594262895122ce121a00ec19308de015c4ae800d0016002444f85bf0e5e24445578909107e2bec48a87bb12162eb489c893f003a32840b4816f14ae09f475e82e1062609340c78a85068e2c62016c029005609b415f805712ba0034005800911ee1cbc48a87bb22720c5417084c115223282013c193001a002c00488f7004e155c43f847d12a213041eb4027832611bc02b895d001a002c00485bf11ee1cbc4888aaf121220fc57d89150f762dbc89c84c30702009c00d847d10fe015c4ae800d0016002447b889f0b7e24fc014801d023e33ec28685091d7a18748b58311103d009e0068009001623dc3978909107e064c2378c2b1162130c1ba8587122635d401680270912134408f8e3f0781064e006800b0012227c02b895d005a009c0c9895908ea1224238902111ee1cbc488890912262fc441f8d7509a2047c8b188b11066130c6ff859690670034004800b00ae257444f8475204223dc397891117e2458c4588489032613444ac8615005a009c2ab83d706ea458223ac98b05160024006800b0036064c4ac88f70e5e242c489891516be35d43dd847510fe43ec47f800d0016002447b889f227224fc014802b023e)) (q (ReplayFast.packedGroup 6 0x2ecc0a18729011e022c036806b21ce26e434b8bb5134a16cc3c98555137a32c44968b5f0e9e1d4428882c5134247d64ca91ef81aa14025dac5d31362439c4dc8bb323de17444d686d3011e022428d91ed1ae6266449083c71a362ed2873cbb323de1d242e885d5011e022403787950f1e26944de828d1322439c4cc8395078d439e22d85d1135a174c4d886d30b7a01fc49e82530e3a23cc68d8ca521ce18728f7c5d1135a174c4d886d30c9a193c4cc899123de26e43ca89a504a6116c38e91f391e647c668d8e66a3df193c4c885fb0e7a17444d685d313621b4c34b825318e637da8f6cce10a3623c45af8d72a3d7116c1a78715210217b28f4cd1d0ee5479e5948c44a3cb0dfc41c51e38a3647861a78ddaa3bf248c3a751dd86620db28ebc4c7099626744cc847106fe475a8edc55508e236228ebc34f098617b45d68894a3a70cc489c51cf8aca26828e5c69713613866288899c9617472c4d68b0b1332333470c864513220a1c39c8913105e473c8eb8fdaa39f33348e589ad1c3219144c882870e7224445b78b0b1332474c8e751d9930e47528e7d1cb135a333470c864513220a1c39c8909239e475e3b6806d00d601bc39685650abe47444d089a50f6614c43cb51d3900624f401b87a723a6094c77d51d3849205ac0d051cfa39626b46668e190c8a26441438b0b1332472c4d68ccd1c3247145948645132201fc39c891116de00dc3e386e304921de411381a0a38b2ca45c34e19a39626b44d4872f12122ca444b91d11616242c4cc8b3512222dbc5f8883f1c3226743ba82e112262eac13e827702d2060413f8991238a00dc0d08099060e02e270cc471069e4424248849501de02b405583ab07fe01fc49e87750ee20b84115827d14ae05a40c08a8522d6264212ec7a904b933368e589ad19721ccc4848b29199a17642e889b1112e47446584ccd961626648e589ad19721ccc4848b29107e24445f88b6f12162cd40378ccd1352225c8e88e19133a1dc43688637071e11fc19584aea37b0ac43b54e1980fe24f4238834f0986124424a837506ee03bc05583ab07fe18ec0b48181132225240cf4ccd9616472c4d68cb90e662424594883f199a47443b886d1237a26742388e19098546f68de847f1ebd46f60378f13871e18da666cf1313722c2c4cc91cb135a32e439989091652242c5af8b3500fe24f4282874f0ea607fc8de87750ee208ac3708ccd0d5a295c4ce90d7150946f678989b9239626b465c87331212242c5af85050e9e1a4c05b883f0abe13044d2852d133a473c19f860a9e27472c4d68cb90e662424594806d00d601bc78986b7136232c42b2855f23a2268429889a49e272c2c8e589ad19721ccc4888b6f0c1a051c3058cb913320154842815d13223c4c1b5832b006e067c0b4863a9e270d8443e8481014612cc7ea80b6999b141405b852d134a157c6904b0ba39626b458591d30e5e242441f8b2912222dbc4858bad0c96264414389ad0c96264444b91d113520e5c047808900aa33341e0833f23ae3c4c1b884c3063a26b465889b10bb201fc49e87710eea1b44370863f02d246f2666c62f199a09f28ebccb113620d641d887710bb21b4431f818723ab25e443e4f1380fe24f439084790ee217c43718f12a3a7472c585889723a226a44d6808f011201fc49e83c707920dd419f8cb90e66242c4848bad165220fc261872108f21dc43ba82e1045609f40c089910be23c4e0a48f12a3a3023c04585550abe47362d989a49617472c4d6808f0112190c58583c7079226741ba833f239e20bc48991cca39f11c48e589ad011e022c26185550abe26942d9850509222cd448591cd99721cca8e5cdb70e5e24245738b290abe2694035806d00de15944d0808b0aaa023c2d9852d133a11c429889b90a0a15a403f893d0e5e363c485833f166a2d7c6b784930e9e1d4c076840503fe2a1452b86f10c42089c3b94a4380a601543b58c0d05aa290a8e4c12f212d471e27d89a0a38b17948e291c70966141405b852d134a157c67d51c780fe01b4035893d00de11bc240847d08fe268443e8565229604a426182e7212d4716036806b00de26b444b84b3090211f423f89a110fa37548a551c380d220140b951c185aa0ad28dfc6950cd146f61c2886110ca2a5c3ed8149043e066a7f8ca4f1fe146ee49a87bb062546e613c90c704ed46de00b80a6a36b077c34751ad84d6099c08091aca367099c8d8c2d105a601828d7c5d704d6099c306860f0202106c8d6c21500c146ae3ed88eca353087c81551a78c922cc28d2c74f0ea61ab41648c40a01b2b9c41f900ca3470a3c01d51a180760f0a8cfc2530e6e467658e8716a3371a5461a51998bae18423e5c41d020a0182217c85109be416c3ba842f01c208ac3e587c714ae1fc43d38f47017e465e12d8852a32b0b5c3b24e9d89ca137c0728e9ca3271fc405f519194c60b743b3518f82fe18e28c6c6b1106d462e5d087532313162c885518797361cca8c2c773160a088452b5183804a008c2fa51818c7218dc1c48187006545fe3988ab118d545f605180a501b1429623e90a5181945ee5ef8caca2f3047428e8592a1370f2484d83c4a2ef0ee4601517382d2193c4d48649135a194c4cc874122e6050c39d805300aa193c36486cf0ece06944d48649135a16fc32989990e823514349806d00d6) (q (ReplayFast.packedGroup 6 0x174c4d88551136a30f439950e78a2a1d3a6aec5bd1ab936ce4d48551136a36cc397890b166a2eb42ef85e110fa1ca42de90e7239a12dc6aec33f1ab947362ef85e110fa26a42ec89ad133a15444da872f12162cd48738b5f0cea1d2c036806b00a6014403791cd028e09b415f82df239e447c4d051cf8e522aaa8e6c551136a1cbc4858bad171d439e33a872900da01ac03780990122028c27e899d223a2682807c09109f936ce4d48551136a16f48e646758aa226d42de8675201e36cc4d490e70bb247364d8869f0d3a329a873c675137a36cc4d48bd3135936ce2a889b5137a155469485d10ba636ca807c551136a19d458589bc99d733ac39747ed89aa12ba33ac7ed0ce939b65b889949b9f0e5c26a46758e5219d4257899d1b9e3866036806b00de146c28889a50ade268233ac5550aa226d4394806d00d601bc33a89991b9e1cbc484883f1c3215bc4d084770a2230ac4ce89ad096e17642e88e6a9c33154426a4dcf8aa226d460f8d6b9ae626c42e98d6b0e9d19d62a889b500da01ac03780551b9e26a42e985d50bae26c41f7887d0cea1cbc2b784c5121626844ce8b5f1bb714446b94dcf8aa226d4036806b00de1a9c397890b175a2d7c3f785e10bbe21f43a78dcf134a15bc2628e191341373e394851b133a36e605184b69a071a9c6ed47ed8fda26a42a889b5067e16f465bc6a717ee17b23f6c551136a0cc419f85550b7a01b4035806f0ba2174c2eb89ad1362232443e86d30cea15bc4d084771b1226641b3915f133919d62e989b10ba226b42aa872900d601bc4d2857d23ea15444da85bd00fe24f436986970e5e242c4848b5f11ba4034803866b0702071c54045518e52023c044806f0286154433a89a90ba2174c2ea89b10fda26647db84cb0c9a26741ca89a508e20f0c19f85fd196e39b463789b919b3146c67a4cb799b219d44d485d1135a174c4d887ed1332193404780890baa01bc2a88395078617f43698cb70c020cfc0a187291f6e267423884cb134a01541f7808d00da01ac27d89a10a0e33d44dc8d450ec61dac4de873f057e1dc40de893513221eec77b4cf58d2e373a66cc5510fda266426589a500aa01bc33a89a90ba617541f781430e5201b4035893f8aaa13ec67c47ed927e26f43f689a508b619d44d485d1135a174c4d886d302862b044dc878f0ec61a4c619d1f30e292b068f98ce0927f1fb44d28675135217444d685d313621b4c02a806f0baa0fbc0a18c330ee247c449747ed8cea26a42e889ad0ba626c4369805500de17541f7855102861ca42de806d00d6131c4ce84710fda0dfc6c385a10f2613ec8e789bc910b14443a747ed8286023c04591db0b6d19d62f2855102861ca402a87ed135a19d44dc86a717a626f444291dd127e267425b8e6b12e3028c2f085df10f924fe3f6867513721a9c4d68bd3137a22144cc81430b7a01b4035806f127e478c8f089a50a2231d44d048858bca1544047808900aa13248fd88851a060cdc1e148858aa213244ce84cb134a146c0a1872900da01ac03787410e7647fc67685550aae1e144d087070d0213ea33ac7ed135a17942a881430e5216f4035805300de015456087630d261b2433d86750bc2177c43f8cd9137a35142aa91d7051615f43a28501012246e4442897099b3050c560876705aa26543b186930fda26b404680891b721d8449789311a36365c5e5830919ba0dfc0b489911332194c14781ba95831fb44d685e50aa2023c04480550e7644ec3c789a5137a36e42af91f7125e2c8468d8bcb201e0dd44cc84c923f60f0a3f6c5e50aa2050c2de805300aa17642ee89b10d9239ac4bb82bf0fda2b045528923190e31bc4dc4ac193621a7c66c48858e5213248ee84b68aa3050c3948885133a12cc2a880a3158115463948143110a26742578331096615445dac5e1014621f22a8cbb5135226b402a8729028622144ce84af06620db419f8bb31362341c34a86d30aa226f43c789b91cd22eb44788cdd173226422a8c6d3176a26a434a80550e52050c442899d095e0cc41b6808f01124744658892f1262346c6cb855119ba0dd467a4bb58e52050c442899d095e0cc425985bd011e022c036806b00de01542e885d30bae3edc4d689b107de21f44cc86d3012214044d084771b1215542ab91cc910b2ed44d48bb30b7a439c4428999069e17b45528923127e26b42ec89b123f226948f58db9137a1e3c4dc92018a3635ca8fccbb3176a26a48738885133224fc4d685d913620d3c3c989bd2106469c4c8493f927e269489dc7950f2626e45e989bc927f16f48f191eb13721b6c3c789bc910b439c02a8489176a47ec4d48bb30286023c0448053072e0f241e0873d0ca6189c1ba8991135a47e44de878f0f2626e44d2851b23fe211c46888f1227637043698459136217840b38885154a248c6398758910b26444d485bd00fe24f42f785ed02920d243d38057110a0b3449f51ff8b7a2eb45af85ef0eb247f60a38c72a3f347448fc8aaf126247da8fdc33106e147e6047808907920f043138375179626b28fbcdb90ee1439e5da89a909122ecc0a1872900da01ac03780550d4e1a544dc89b10f2a1e3c2ec85e10bbe26944de89ad10fa0dc46dc8d6f17962abc4988761132a1dc42aa855b15562682619c7291865323e28d8c8e976b175c2ea887d00aa01bc2e983ef1362) (ReplayFast.packedGroup 6 0x1caa8edcbcd0ec5473e31f86370352197a892cbcd0ed5290e5e6876b0ede155415f808b179a023c2d989a90e5e242c5d687ef1a260fac48a87bb12122ca403f893d050a25c4189831504a2094c8c281190fee2a14521899d06a217b42fa8f898b8a053a521c08b179a023c2d98055098a11f452191248ceb26f433a89b10daa3e24349875d148e26c403680531216242446e8b290ee61d841708995056a06fc0f1866b0b8e372c4d64f8993621b545e6876b0e5e24245948bb58ec20b544ca46758d6e26f4036806b0cea265417d82e5176a311e5fa8772976b0c3c03680530da21b6c3458f89135919d65e68c468aa326f45e68551135219d417082e5132a2ed46588c47136133e619c83ed090a21f25dacbcd176a311e16a8f94979b14c405b4bb59262365c4de806d00d6014c02889b10daa0b548e08b7703c600540ae80d904ce14c4144876b1322213e3498cdc8ceb38fc4de455196161cbc4848b290eea0b843978911155e15444d8872d0cea2664269884f179a26b2427c30f1b96476233ac2e505ce1cbc484883f165201fc49e8397098a267423884c30ee21b6c3708a570fb601a47a38865104e0e1400287d88c4f0b5464445518cc232c44978dd10fde2c2a187c6751372311c4d4884f133a2ed44d685d91362473c67c862713320d3c18787b30f2240e44de430f934a15444da884f133a311c4d48627133233e45da89ad0bb226c42de8695186a116c4658aa5175a35d448888f10b2e1ce41878c1c8c4f473c5da89ad00aa311c42791fb011e02241e48627078133e68e7805500de2ed44d685d90bb60fbc33a89b9188e18ac394808f011601b403585550b6613ec67c89a4a39f2ed44d685d9188e26a434f8551136a16f46538bb5135a17644d88c470d2a26a28cbc34f187d449e8938596976b311c4d48551136a213c4ce85bd00fe24f4238872f121624444848bad166a2fc4557883f15f62ed44cc8ae3186a0d3c1bf81fd19ae125430d861f21fa03bc114881e976b01bc30a8c67188e213c02a91fb011e02245da83c298cf0cdc1ca4bb58aa226d41428c47135215444da884f133a1cbc48a87bb12222abc4858b350cea26e431585bd00fe24f45da8c670d261dac15f8c4321b20c4c0fc919719ae30fc20387c90ff225c4129861d0256053a8cbcc670cea26e4623862b0d261dac15f8551136a213c4ce872f122a1eec621831303f2242c59a90d9109e267462389a906920d4433a89b90c561a4c3b582d5132a15444da872f121611c42de807f127a1f248cb87a6a39b07e41894c67988e26a42a889b50e5e24543dd890b166a2eb42de85ed15c209f462389a9028e213c4ce834906a201fc49e82e118ce264486c894898cf02340448c66a1f71e443b34bb58b7a15444da884f133a1cbc4888aaf08e2242441f8afb122a1eec4858b350c2a01b40b481410c3a062c0d281a904ee1b7c170826b109e267486c847100fe24f404c8cad092a100c13382bf202a0c4a4b8c6930e1e1dac15f8312909f311c33a89b90c561ca4427833112e212cc5da90faa38f09f40d48276a1f726c462389a90aa226d442790cb867e43ea4b8cc47109e0cfc2a889b5135216f44b8869f187f1cbc55885f092e319d44dc8c470c5626a42a889b50bb226b4427833f0b7a1cbc4858bad0bda1a4c3b582bf0be2051c48a87bb12222abc02a91dd098a26941dc808d01120a1408f9165063618741298169187d213e33a89b9188e18ac39484b7135212bc4b8884e9b7314dc05b4c4780aa01bc2e985d507de26c42e889ad0cea26e42a889b50e52023c044806d00d636e449791cd0a0a432c27d89a1188e0e54537899907860d9c2fe899d0ec6141c8e389a4a197174c4d885d1135a15444da91cf219629bc4c886511331473e2e885d500de0e542aa91cd0a0a36e44978551136a26b42e989b10cea26e4047808923ee26f4537899907860f1c1b385fd12ba1342537ca6f1ccd471e2a889b500aa01bc2e985d507de26c433a89b90e5201b40358791137a32c458585550aca169c8e351cd8ba2175403783950ba6311c2a889b5135a26c404780890e5e242c4888b35155e399c4cc83c3067e0d9c66b899c988f16f42e889ad0aa226d43978911155e174c4d886d30c36432c4c88651188d432e2de85d1135a15444da872f12222abc2e989b10da6187430d807f127a432a6dccb9f0aa234da6b5c4d5096919d633a8d6b1352174c4d88551136a14146114d6b8aa226d46d386749abb1a9c3a74c3d81aa0aea33ac551136a2fdc3948c3d0cea26742578d6b1aba26a26b5c729095e15444da872f12222abc8e746759ad6026433a8551136a1ca4036806b00de01546dc85d30baa0fbc27d89a1184e44726dcc551136a19d4045808f187a16cc4d2851b091226a45f989210e9e1a748e689b09ad719d4045808f187a16cc4d28551136a1ca42de84b3133a146c6b5827f050e2644134826b057e051c0b189a90ea6473449089b11ba236ce34e85ee9ad719d4045808f187a16cc4d287290966267428d8551136a1cd44858b5f1ad530f66d985d50bae21f42a889b5011a022461e827f050e26440b181bd04d6194405184d2987b01ac036806f0e5219d402a8db30ba617541f784fb134215444da85d710fa1ccc61e8911133a2abc6dc91cf8ba226b42e989b106ce399c4cc4c3d8a22)))) (q (q (ReplayFast.packedGroup 6 0x366e09f82bc9a2704e457541359b3626d48ab89ad19a62644129802b13721e4c4de920900d601b403781350a22268428284890516368c68989a90d4e1d4449387bb22a20c4a689c02b1372122418786410e92132c4cc80371a2637dc3a886d1124218e44068eac9a270c3c3498d130c1a24bc0a3880d0345455e01589b91b3626d43c989bd00d601b403781350a22268424486150db62f4c38589a9240e2644129828b22ae37dc6d1c2bf1b45455e4dc830f00a60144349869713621a2c6d1915705bd481e0468089051a481a904c08d011209fc140899119a626b45e989a9240f058c32781bc9b370a146cd52058fb622cc2b55203851245628ffc2cb0d5e24728fcc02b0e5a1e5a8fbc6af0ea207dc38b4d9b8e6a242441f8911155e365c2388d9b1e9247dc26184271b3a264459f8169030218844d651f7870610944d68d9d177e26427a4c4351e912e2e41f8b291715366e015872d1b361e5a555c4851555474603f82e714ad366e01589b900d601b403781350a222684244830f00a601446cd899505be0b1448e86a713521cac2428483014e21f4892c15d04d9366e244872d011604d4282808f00d601b4037802b137214444d0856f0b66134c1cb8735121624446cb8b5f0b0e01fc49e82f10f1a1b446cd89b10d2e380e83d87149b370c3c3958485090621f413e81df1c3a0af415f84f9176a1a3a550c07f20be295c23ac2e70de21dca09ac475026a26f43c98d36826b11d409a899915421cbc4da864d0c8e26a489d89ac954311c404780890e5e26d40a184cb23a20f241e3833f06ea2a8209ac47500d601b40378135134211c401589b909120c3c1cb872f1ba626d44d481431b3645d4689874f124237344068491067e183c0b1814713222bde01b828115ed344e18780550d261a5c4d8860b06d6120c1f584fb1a26380a6cdc1430e7619048e88d9a88eb11c401589b9061e242c4888b3516be2dbc24984910e9e0cfc34986a7135218440a3816313220a041298474826b11c401589b900fe24f489289bd0f2626d46d28a47050a26a44858d17166a2d7c428809b0922447c3a78b71080a07fc349804f0f5e04d442e87f123e30d548edc0bf0642138a8ebc6e3103d449604584d7016e023c037806b0eda16142d98565005626e423891d7135244944da84cb1ba62662892c07f127a291c1429124a3af00ac04584d7016e023c037806b0eda16142d985650f2e11c401589b9061e01bc265873b13322b7c4d691750ee21b4476c872b066a0e3a8bac92f125a37345af849122db1d3c5f7c33f17dd449668b890b12122cd459484910ee20d24217419f861e1caa09ac4730a220c3c3998d17121624444848b3516be2dbc248911f0e9e0cfc1a5834103fe184463b814702c6264401b819f026a04cc4134bb58d2600ac48e89b894870b143a84873814e09b233ac2cb0625154621384350e2900ae4398795136a1e442a889bd061e01b4035806f0aca26840158b59133900ae4398795136a01bc036806b0f2215444de8565134219d401591250e5e24245948a43176900ae4398795136a1e442a8806b00da01bc4de856513421d7401584891b470c3c0288269179b1cac24280a6805721cc3ca89b501162f3404787910aa215542d9867513521a4c142872f12222dbc4858bad00562b844d689b5061e0a244c8919f04a61b440cd816912e900ae4398795136a022c5e6808f0f2215442aa85b30b0e19d44d486930eba368c142839708e21cbc4858bad12262eac4888d97166a01fc49e81471d3212542498351069217a4015828913213a6604c826c9b4712242694cb587d613ea439c873136a0a14047808b179a16dc65a876710e626d44de855505aa3a644ca4d3183c21a4265acbcd0ece01ac036806f179a45b44d08477011e022c2db8873136a476c34987b31b4634c414289a90aaa1cd44858909175a20fc2618375196a0c3c036805316321bd47aa82f1030e09c40c08f3b02ce45d41354d319b46476c15f806b00da01bc5e6916d134211dc43989b50d26023c04585b70aaa0a1418787391222242448a8d97107e1eec2618d3106ea094c4c88a4b8c8a292a698cd310625368e8ed806b00da01bc5e6916d134211dc43989b50d26023c04585b70aaa01fc49e89ad1b4626a435b89b10b8e1b4c6c382850e6a0b544858911132a23744298d970cd6096c38b821b212d368e43989b5135a01ac036806f179a45b44d08477011e022c2db85550f66368c2628ceb1331368e4d685bf10e626d42f2806b00da01bc5e6916d134211dc047808b0b6e476c34985550f660c3c04484d3050a1cd44858909175a20fc2f68ae109860cfc0a383750786195c395828922e121ce8ed8693011e022c5e685b70aaa1ecc26384cb133a2664238887322da1d9c8f891f7135a30ac44c8aaf1b46475c4d44da386fe1adc6d189b0a3ef266418791f923ee26a28fcc99d08e21a4c18785e5069e17b4465828b167a334c24a872b01321f5449c51f193321a4c18791f113521adc4d885c7135a47de320874523eb097c3078ad523e70cbc39551f1933a11c42f2834f0b8216fc4d889ad0dea47c446188cb051620fc59e874509861254324837501323d540c38938a3e30c3c2fa814722df0a2c135916f0e5521ce047808b179a16dc035806f0b0a331c036806b10e5478e1c791e18906) (ReplayFast.packedGroup 6 0x241c7fb871f0e3a03b41a681ff045641c2446c7e3137a489c01589a508b6179444b811f050a1ce448989151aea1eec2cb8555111a1a4c34a89b10dea1e341708ca8911b00ac4d2845b023e0a1439c89131aea165c2aa87e3137a489c4888d970e2a1b443c682e10e3e092c6e089910b3224543dd8bf10bca0c3c0298055030218fc1ba916921fa2234364522780562694396845b0fc626f44dc86a70f3a047c14287391222244c6cb8d750e2a46ae66285969fb300ac7ec89a49d1b171409585ee968f46ac379488d8e3e26f433086150056269403f893d023e09442cb85990aaa15443c686f305c223a474683148d3f00ac4d292271332179444b87e3137a015444689b519a6264408f8281006e2d1c36886f51362116c12985c10e3a23cc6e887e5101a466c05c81a3133a026434f921a968f489c4cc888d136a334c4c880370fc626f401589a502d20c3c31f837508b617ac1d485551b7e351447989b90d4e3702446cb47050a00ac4d28169023e1ce448a87bb111a09f25a3cb471321489e0b4808ba44e26d4045802b134a489c4da8733122a1eec13e82e1023e0c641298b3f1321489e18787e3137a00ac4d28cd30c8e264431c82530da21bd44d886950e2e23ec3dd922598863fda911c33f079148862e08695194d487e015855f134948763788773044e47e2640c2c71901486e25c84b308fe0db290ccd1d0ef148262af8d8a9b9f0f1c19583708fc700ac4d2855f2412266490c8dcf24361f8a90cc9910bd700dc140811f04a6116c2cb88b9117620346df8d9703463c5c2f58c1ca413373c3f186d124324824187864712f2460290dccd3241148664ce802b134a047c3f18dcf0da24824238802b134a157c187806d00d601bc32386370c720dd40c384c3164222e490bc5930a0e30e44d052158abe11c428d84c31c5a1d3a904c6db1359479e0fc81ff0635474620384010b313a360788a849b9f00ac4d289b50fc61cbc48a87bb122635d44858bad00fe24f42af8b0b0dc21b8c6e7811f050a33ec268859709121164388870d06360c6407891d11d1a21640fd8dec9b9f00ac6e747e3805626943f189b50e5e479c48451f98b7e18723f1c1cd0fc5472e15e9167827e09f25e7c47d13411f8e01589a50fc626b42df8bcf136a157c3bc8e5d925e346c58b861c979f00ac5e789a48fc700ac4d287e31322334c4da8bcf8e5e24245948bce8fc71794029818d1cba24bc4968b9f16be1e944da87e313721a9c3a882bf0516099c689cd1302cd44ee34e85c1190e47f42f749958272059a3f1c5e51cba24bc5cf87a5136a24c46cb88970fc6265416a884f0ed51f8e035806d0eda0a443f14e5d80562f3c4d24ce78d56310261cc7b30e552ed636a89059cba33723d9c485090621f209ac8b50b2d022e61c8cb8805700ac4dc8ce7132a0b1489d89b5050a47e44de8bb50116247205bc0eb0629022e01589b919ce02dc09a899d061e023c04586970d4e26c44d487b30b662414308897902ba459a482c30f093b127439547b38f6604d44ce830f00da014c037877d0ade1a2c4828f0703c144ee67389950f661e4c4de82e5011602dc0478135133a131c2d98555005626e41628775126a1eec89d899104a64824189513b8f6604d44ce84c719a60a344d68e652275339e0cf87b323f226f43c989b50e5e242c5af82f1005626e409a899d08fa120423f887d19ce0adc15e82bf03be472c3a851f9811602dc0478135133a47e44da84c70b661db4187806b00de2d642c2513ba27626a28fcc7b30eda47e2909c4770aca30aa908c5170a2a2a12907c70b0d15483600a80d68f67023c04580b70b6e483c2b789bd026a26743d984c7136a13144cc85550e5e24444848b6f16521dc43ba86db05c226b4142920d04f9483e09a899d0f66131c4da84c51332023c04580b70b6e1554036806b00de268423b872f122224245b7883f185626b4907818113220a1c906520f826a26743d9808f011602dc2db806f00d6161403689a108ee155426389b50e5e242441f84c306ea13144cc8c2b135a0c3c31f878304f948360b481811322482e01b8c96816f04d44ce852d016d405617087729c3311c46c74da3859a14943a94c758a460d2c2484aa184964052431c6af04a21c5a3ecc4df0e9e0f2c3498688826b218c69b87d9137a04d43d98471005626e4047808b00da01ac0378143099616dc63a89990aaa38644d08aa1112a30ac4d68da312423734248834f13523d461458e6d8c821d126d1cb71132a31f61788b72954311c41878b3516be124c248911f0e9e0cfc1a782bf0d2626a4305874118f9218e01589b9026a1f644de890b16be218c2aa808f01162a82431c90b16be1f644de8135005626e4047808b10c62a862db85050fa31f443c4486390a22d7c3ec89bd005626e4036806b00de15bc70c89a120b6447c05d82bf155239b23ecc02b137204d43d984710912023c045807f127a368c4da84d30e5e242c4848b3516be2ca441f8b8b050a47fc3ec85550b6e14147a8874f0ea626b435682cd150a2a823ecc397061e01fc3ba877109860b9417386d10db60dd43e38069135a18dc4318643070a26a400285c30fb2214a8abc6e30ee13d461878505112e1d3c248864317dd368e09a808f0116050c2db84890eda01bc0358585061e014439584850906029c43e8d131ea1)) (q (ReplayFast.packedGroup 6 0x15542ab87851f82268267cc0b3011626a401589a5061e182c3498d37136230ce22d893f8da630ca059c08b13520c3c05989b50c9e19044c889ad06fe24fc308815d187233e458584c299f30dfc0158e2f134930e601589a500da01ac0378c38927f00ac4d2845b0d2634dc4d88e671a3624fa585c46f0e5502ce0158397011626a439680b30c8a38e43028e6b136233e458589bc99f3022c4d4830f00de015437a868b0d1204ec67c8b409dab0ce41f64e6b932200ac4d2808b135201b4035806f02ba350434d86990f4a24444898d971aea39ac61cc55718722682735c02b134a116c03f893d1f5e31046ce86d90dae1e8271cc0b3011626a43228991061e18443498d419c7235044794e3980563b544d240b3811626a418789ad1c7202cc5738e671362184469bc08b13521a4c35b8d36816700ac4d2845b06fe242443380b30e7138e639683970cba022c0b189a89b9f0bc413a4c39861e30e26d4c6df1f2536566488015237134de0db89b899d300ac4d2892f0f6601fc49e8de123ae1dc23d9c561170d1d6600b80d68c5724846ca8924836f1d643158921173e33a431589270f7624946ba89211b9a00ac4d281b7133a146c04589a9061e01b4035806f1a6e057439587b31af6268269bccd31322267401589a5061e01fc49e8d37057e1cac237811f120e124c24885990b26091c126809b07fa35be5428ca09a6f26741368d27813232b23acc02b134a06dc4ce851b011626a4187806d00d601bc13f8d271c261d644d082bf04ce057461c4d2792422e7c69b8cd31b5132a628d800c836f06dc65489b519a7022c90389a8997315845ee4ca9811626a40db81630e5e242c5af875118ef0afc638c28904cd30862828c20979f00ac3f64a4d811626a4322830f00de120443e838f14992c2e26a8b0a911b07ec0fb819a836f22344da819f036e3082446c991011626a46d08999050222325a4c169169124fe4798dc0912f19043a4488d8056269401b807f127a116c08f82531b8223cc47c88fb101a36fc6ba87bb0342068c78b83a90b32165c18d831920fe089c0fd840320e120ee4c887ef9b2e37023f1c13b02cd1f4616a876a8f8720ec167473383be1a2a34fcb35175a32a22f9c17904e9022e34f808b154a244439785f28d3f022c552892313721a9c315c30f0e561d3c0dbc02b134a01b4035806f0a36142c5e7899c81170c3c395802b011626b40db89b90d4e2e3c2df85ed0c561e7419f8147011a022434f8991051e06f40d9826b0e7605a40498d6f0c3e324446b882f1fb11a7e01589a5023e094c140828b04ce09ac15f809306363244424849f164235bc7ec462b811626b431589b5005626940db89b90e5e242c5af85bf0d4e17b43f189bd0d3e33ec2aa87d08d3f0a1401589a500da01ac03785050a36142c4ce89a108fa1f0a315c08b135a16fc0db89b90d4e17b45c781470056269408f862b13223e340a4828b0116179401589a50e8a1d1c32c84c9133a099c1a883490a360afc63b8cad12764412315c7e3137a16fc01589a5011a022414781b30e8a05a4329899908b60dfc30f88d718e235d48d541b7836e17ce4da87e3137a1794315878f0ec61f8c4de808b0bca0a2c5d9874515d645cc32c91b909920e6e00a8cb8836f0a1401589a5011626b439789150f76244455785e50c5616fc0db811f0be647e430d816907361a4c3b582bf06360c5412982e104e626421cdc08b135a16fc570839b0bd917ce0db802b134a022c4d6872f122a1eec484883f0bca18ac2df811f22ca2b842f6839b1fb21f0a1cdc02b073626920dbc02b134a022c4d6872f1222365c0db86d11e2a2abc2df861b23f2267448a87bb122635d42f2862b00fe24f42f986930d561dac15f811f224e44ac18d90710e2614742cc45f3811626b4015872f12222abc2df861b06ea2674396808f011230d42f6869f133106de4ce802b011626b439685bf011e02242f981b70e661cb42f2862b01160c3c047808900da014c34986950ed626c416a868b0d120784607801502760f0c64882890cad06de01589a5011626b4397891117e21cb42f2862b0b7e0c3c046808900da014c4cc8655233630d4571845b069e26c434981471e2e1a2c3b5899105aa3cec0db47338bda1a7e19f8cd28be72674045872f121220fc2f2862b08e20dd401589a500da01ac037839509860cd4199893e81171a7c4cc888d0be626d43f7864b13220a1c399890b175a022c44b8d2681171a7c4cc87ef0c5e022a693c02b011e0224669c4d1078132e609c8c90995338e424848978bca015419f837118d60cbc69389b08fdf17cc4da888d0d3e26643f189bd0bca023c0448cb9112e1bd44d8873312162eb43f7922318d517ce669869f133222343f189bd19521bd42f980990bca022c0c3828b127132a634f899919a6191c18786390bca061c8c0828b1272024c395489780560c3c047808900aa18dc1c484d106e20f222f9c5e5011e022402a86470be6373c1e4488d8d3e26642f28897111a022c0c385e5061e475423f83591cd522364c387e3137a1bd434f8999061e01bc02a8a9908fa12041f6887d0d2204fc045469f8d3e22344da8ca919a62642735c4af1cd612da8b4c34f21fb146c6814ca98056269408f845b00fe24f4140803704a617ac0d0881116de20345d5886f109623cc05c8f170752) (q (ReplayFast.packedGroup 6 0x18e2915c0cd057548a6089810f09f9489e162911ea44b09fc13c52238596487e1288312a42f115c1a683a0a40f422440a8c40a3b302fc27151d782d247e28eac5c114a1474e0818096835f00ac0d7803aa37f096c54b51b588e2374a8d5cd970e2d466e0848122a2e71d845c18a42a2cb24846e68cd6a2c305ec0dc50a781a2025a841c6e5188941d62228582a0d7062431c503790a624b43bd501b8a3630a449188e1159e365c4908dd10d3a170468185ef0e2a1c5c1a4812d08a6086c52c4fef829e3f6654087f49f8b04dc0e54f5994863cee5c18e969e472d7c5214f0387d60e3a768c34f23c93aa62388c169d03103c1f74e7fa14e1d3a734c50309f603ec06b4e3980b6154a717c6a713b9351e1a78d469bff16fc2f64ddd9c6a27f42888a0a836b05a412281b49b73368428184fb01f610542a94da1886e102c2344d41981e140c27d80fb0832154a69bcf591a7134660be827499d30a3415e813f0315333617b8ccc99a71bec3c24ccd8dfa1e1a652c47106fe0d3c22d8fc51855328e1208706994300ac0088013001e23fa637c3c5078e104c1b84c39847e02260158088986f00c413e4bfb9c6a1d3a5ddc69521052a1e3308e688e0b00ac07b80608e071c0c03d8704949b021c7f749bd88e6406a4dcc6a71bed25260118948936b257c78149b18b8246fa4d6c3251d5126a62248e7e934b171c652499d810e32824ccc5dd1d0126462f091b4927f1bd47aa487d864241d241dc5d51da117f611b8f3a899b17f48e9449b827637fa187c5d920d506de1e284390791067e0158011001e004c453414397f6023a059c2f904f9023e015800f002600444b6408d939e0604518408b80562eea044c0111e4501fe19f861280db1e9c035c5c90702186a028c5c914f500ae03589b5005630dc015827f00a2266404589a9011a02240b186510379014e0c58aea8057022c4d4805113320c3c035805306ce00ac4dc81b70d2618440ae8fd923b226c2015c08b135201444cc8367005626944da830f1b7201b430586510e72264448a8253023e1eec8b0406d811626a4028899906ce0c3c395897908fe21f40ae860f0ca2190c39c8991135a24441298d97011d014e03589b5133a022c4d4805113320c3c02986510c861ce44c889ad1216244448a8253166a365c3dd808f08e201b403f90370c21023e3498d3709361c5a036c06b136a1ce448a87bb011626a402889990c8619444c8825300da05740c5802b244a269203fc02b134a09b4037c2bf120d014e03589b5133a00ac4d28735122635d4484883f1222365c4858b3508e2022c4d4805113320c3c047808900de0a242688991023e0f241e38053067e0dd40ae8491098618342c48ddc80df26d44ce802b134a1cd44898d75011626a402a811f00a501ae04589a900a2266401589a51b42334c145899d1322047c02a805311821eec12991511fed015600a815d1921014e01589a5061e01b4035806f1872485a028c08b1352014c02884cd072e00ac18780551b721d8c3cd807f0c823334306407f80a226f44d686db016600ac4d2845b067e157c1bf83a1201a219a02ac9b9036e1abc3568051011626a4059805306c226f41cb80550da21b6c4d6921f00fe26d43978b9f19d101fe04589a900de0e3c76c405580a226f401589a508b6015401589a50ee224cc6ba8c5680ab487c4de4053816601541cb836b065e067a028c0b3072e0c3c02a805123e60daa028c4cd107626d40a1808b135201fc4d880b3061e014c028806f00aa0d840cf847d09020fb443e91b505be293241dc02b134a133403f89b1107626b422d80b3067e24fa526c47d094a328c136493f8e5e24445f88fe8907702cc1cb830f00de015437a8a4f0d120dac7d283ec80ff13347ec89b9028626d403f8e390ed501fe2668fd91372050c4da883b0d321a6c01589a5011626a422d830f057e24fc4d6807f132224f6322908480ff00ac4d2807f127a094c1418739122224546cb87bb1b3a0c6c36c86d7150d24fe01589a508b602cc19f8c5c8287050c637483b8056269422d883b127e26b241dc0b3072e0154526836b065600ac4d2845b011626a468c872f0c8a20ec48844cd8166022c4d486931a6e180c4d88e2f136a133404589a901660d841cb806f071e3462526c08b135202cc1b08397061e35043958a4d1321346601589a508b60c3c537872f135a244431b8d971a3113364da802b134a34dc4d8808b135202cc301845b072e133453789ac9c5f34dc02980550d9645943c78e2ea2cb050c02980551a6e1b2c04589a90166180c18787430e8a1d9c24e80b3011626a43018397061e47d2717cd3713621a4c01589a508b638ba7ecc697036d3ba61bc8a809cd72cd466b4e399b72267423885051b2202ca67cc5cb15012f3e01b8281034502ce0598397011626a401589a5061e014c02a8cf9135a182c3498d3713621b2c22d8bcf1c5e1e3c774830f011626a43078ccd999a1caa717c02b1c5e26925e7c02b134a0c3c04589a90166182c22d8cf9135a0e5c5e784cc9c5f26f436a8d5319092f3e0298055061e022c4d4860b1a6e1b2c6dc860f179e3336187806f090211fc1c7887d027218ea266c02b134a26d402980551a6e1b2c349830f00da01ac037899d099a11c43978ccd122224244de8d97107e1c54368863706ea0e3c26183350666) (ReplayFast.packedGroup 6 0x17b460c87bb11994d5e9aa83db25314d5627f82af0ed54d4e28d8c22a6a3181c2eb801906d6103420984ff08960acc1c8862f02894d3e0aa934f214a0d8c15980cd236601840d88216a69f05546078d4109fe1ca41598267035205129a6c4fb08fa0dc41b784130762112a96dc3db003200549a684fd05660abc066876b0f2e1934329872b027a4b6a9a6c47d06e2193494c8796a6970b6403053498ae2042c2d9534788260daa5f5cbeb0db61b5418788a6a68b0ffc2935343837e135c421822f00ea01cc72081e3117e07ac02f82070daa0fbc3b584fb1942155434b8771125a2d7c46e866f0ea21d3c07883f90a4d4d06066810105754cfe650933d97a62282915d1b124554cee5198511141d4ce68fc933796461cc265ac48319694cd646e88d0a66705bc374861ca60300449804d378b8e34da998c6a7194d4cbe23e90a511921402996c53708fa3d3c3b186b716ca03e408090a50a02232425b516182aa4582995c5d10c8a055c56a53298506094c8454bef9b2e2fc438a8bef0741210642082eaa117422c60e53278c7e18f42e8865ea64b17443228638a64702f453d532185063b1a98fcc0f07854c7659a8490a537174494d531b85f215d43c653198ba2190c91e531782220af4722820703c54c564e88abb14414c4e6209311973a02fa987c23704f94c3617b82f900254c2e2d0859d095d4c263259282a60f15cc86e4b6196c2290a941c6ff25054c0e08f8a22a5ff4bfc9815305987218ea525c5d114954c0e089844904824c06007801311d54bfe2248113048200427a9c1191ea54bf61f5924ea5f70a246f552f9858a1a5c97bc2531bed4bd607f8122a357244434b91aaa5e70b0c7e352f1863a0f52644c50519114bbe3ce8788a30f461c60c4255837606e41058254a5db1bec3c652eb85123462974c06125cf0da425752e580ba03f423385b2a5c7016c0b34b51850e00dc5a852e182ba09aa96fc18905ee09d291cc165235a1842812ca3513a61f1451646ed8ae248e2375c6ed0dd53b8e86d902486171b947714305830209e217ec55f0a360c143a982fd0e6a24244898b291aea0c061808b9685fb157c17e830b1aee2e5a182c51b0abe248448d8925173e2ca46ba8735172e0c142c952dd8a22138a96dc07b00f2018406c83e904ae1b1410b52d7a5ae13f296cc47d181a4b5e27d80cd07c6018296ac285023e442a969c7290d22243c2fe52d1890612144534e4385ae390a87dc54121f54b3e32984c916614b3614491aca59709e40bc8030a5931d943b1854921293bc6283834f1de232aa963c14504ce4b1610381e4a5870bdc91a52c182ae183a6d6c6e51b5a1fa295fc6b90c823b6431c923b027e1a4295ec15504cd3b6e31c8edb0c7548460ae8610a0a3242c4848b5f165240b490890510dc24182828cf8f20a21e848d2521192122ca4816890b16be3e3c58287a114ae48448d252bb8c22129413652b980760f0295bc72305494ad60ed8010a56715044ae52b184121d92957c64b071d4ab60ac82db04d94aae2e38a50a55304fc0f2807b1d064a9e31f86390c860e3a952c7010f0d4a8e0c381790cb94a3e95182db05ba4a3a951c26d253a128c950cb650ed54a7e15d810f01b14a76052826ca537190c0a152998ed64a5e16c929585ae0182949c7670ec60b645b25291879a207a947c72900c23a165b28e84a51b1704643869d1ab541b62b9906ca39b07fc8e6511583f64452945c0d900c2043c16b928983a60ad2943cb2b0ec11f2e3c3878904761124007402b80561f2a8d1c02b234546b601591aca36700ac8d95191805646428d7c02b235d00260158008a12300ac84850938056424a84ac02b21292d960158b64a14300ac8504de38056378a837c02b20dd2fa60158be896f300ac5bc5049805641225d1c02b17453d3e0158f4e91a700ac4694e8f80563a3a008c02b0021003e015800e802700ac0094daf805636ba6e2c02b1b8936ae0158daa9be300ac6f846cd80561b32546c02b15192b4e0158ad2957f00ac55f403b805600ea01ec02b00792b0e0158ac280c300ac0304a8980562a22531c02b14c52a2e0158a8a9a670aec15a810f1a654a162388a50a5070e2c31e5281942a452c520527f805602240078013002200cc31e527d805614e429a80609b6717046d9527b8bba176c47b52798baa175c47b5277805642543b29275842609b27bac02b00263dd2592c02b0aee15e459252738f0e49c661c827ca4df00ac6d786caa4db00ac0b190850c1e106c8d6526b961e452a8d8c02b236149a608282dea4cf0854109826ea4cb146c61451a18056191c8d0526385c21e32930c02b14c61a2a92fc02b0906018454683df09f53dde01580131eed497617982b504761e32722c1131c89113e1be844f0751496e25984b7098a0db292cc02b0a7e150c03052578db6486690c8308a4ab14d428052538056003c009887ea4a3098413b524f8d1e1a2411d81e0a49b1f542bf524b85f249260158011001e004c44d52478d121a342f0924584720782921c02b0a7614f484a8de2a48300ac8c88762a47f040c134523d80560d9c7b0860b0c1e25ec20e821300c13d0655789311e8148ee21f833307d90f9e00c83e703c548e601583e300c214cc06384fca46f192431c52358e021e32919c0fd024548c6170914aa45f0d3c1d0522d8c86)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x4fa658593e8a76702449d953e9a7ca0bdc03b823d00f62bac607850127aa0ee427d93d30f2e160c2dd93e781ea048a9bcca05147a11c49bc53e58906121403953e3945631a451c53e192fa1d429efc07727bb01ec2c153db94a6290a9eccbf527854f5e7378a40a7ab0dbc1b9801712e54f4e1db841306e54f2e02e805f05bd3a461d8832b06dd2c2e9e58b0b1d224f3c9a453cb96163a449e780110472022c9e585d70c0e05129e8c9f7147229bc51953cf8226043c60653cd871e26629dbc97d276e28aa9e5d3cb0bc24f029e5c0771d2211f400c8015265e035c9d993c980ba4d369d3836c9d232c2c00c8e91269a175c30393bb278e0044069811309fe23241f181df06d61a2c321870aa78f08f49e2c1d902894eee17982f500214d367488b0b181e4d340899348a76f1a5451c53838ed60abc2804fb994824e0c7dc53b18eea24bc5cf872f1452273c5dd8a36a69b13fc069934985da00427dcc7a513a53a4600c80151d221ca42fc8371181e01747dc84fa9d232c2c9db83b707720cfc9dd86070c86194432693b111924f04008934902264f04008810f09fa11bc9ca870b0d1604fc17082790f3609fc3b1934d278624bc49a8b9f0f761ce44e789e3147a094c74853c38eea1dcc36d937ca783090411c868aa7772c2c9db83b10772006419f8371181e4ed402e93b1028e005400880d7048213fc3448555272a26642c193bb0ca62ecc3ca88d505c24ef43ba892f125a37445af85f113ba289c51593bf858a38da9dec9d3148228b451a89e71476094c36982c513714eee0aa8656a773230c5528b2912221dd43988a3ea76f00641b7836b0bae181c20693b1a7624ed6089810f09fd4ec6008808b047205129cac2f905ee0042585cb0b272a4ec41dc807908fa005485284b3276703dc06b53b1a72a4ec423e8ab2a76301e45859395003200541b6805d01ae429262aca3518aa27e29d3c3b909654e6e5158c6b1471317622d8c5ca72b2c2c03d807900324e542eb860727360f6c221843708823f3c1b583b905f64e9c2d992f5275f48cc13653ad9462273c51b8a3d2757094c36993a98d2e37da00ec01d0e5d4e9e44593a5a12a1daa9d1c5c70c394e8650185c714014e6e585807b00f24e6c17d539f88e2275a9cec01906d64a8c0a2805f03c94e6e9ca8607161601e400a9399a7264e5e06b80f701f209b29cacb0b00f601e400c801506e2303c02e80d727260bea9b3d36713fd4e4e2bb84fea7231cf413c538f944e28944f7837f13494e366d88a1ca71728fc520872f27072ac47374f6d9eda28da9c0ca270dca28929a6ca3f148228249af8a22985b1cbc5184bd78e5e28a2585cbd708fa2acc5858bd708fa4d8c85282af0ed6033415982f1067e4e042aa84410ada26449c1865306c60184616934ca7074e0c9a75389851e4af29a7d34f13ed4e0e46a897d270640f44978dd11a364e1e2f68a27144a399c4f75385851e099a9c1ca2313f228ec51a8e6f210233829c0cb0b17ae11f485282af019a0acc00c84fb07b60db4030865302b24d329bfca410abe28829bec55f14354d3603d8257042d2f5e585801917ae1934303836b00ba4d329abc62106fe27ca9a8cee718314d3632786410bae4d329a7ca41147228845198f411ccd4d3600a80a704da0ab40a282711b292f5e58582f100320cfc1b88c0f06de104c4c883b90762191c9a8856d11aa4d343e88a41147228ac51086950bda2f5c642534d8e964b6a46ac8d5144e171c51252db8f322eca585d34d0bae181c58590a506ce0acc951814496174d342eb82f105c20cfc96d8445088215b4224899126ea4d3c5858b2aa69f175c66552dba69a175c17882e1067e4d5c9a783b907620edc321935107d21cac23792db16574df45208a3d147228843978b2b19094df69bc872f1216242459a8b2926f61dcc5cb8980a6f7288c8a48a08a6f328dc5028cd9143d4d7e28d8d8ea6a32644381844aa69f181c2eb82f100320dac9a8840d132213fc38182b30c5a05129a6c2f100324d34852935f07b613dc21b836d07724d3c96dd2db0b614d3e9a6847d214a0abc9af84f700320f6c1b6876b26c64d3c32b536f8abe287a9afd34d214a0abc3b580cd056611f417882e1067e264427d85550ada4dbc1b1806126be4d829bbc90b12122eb4594903d1cdd4d7e4be855505c24ddc0a3935f1cde17d471f8a28a6ef085c122935f1cde1dd44978931173e365c3978f370e2d4dc63ba8bd70bd94dbe32a865f0bba05ec0a2814726de4d7c4be8e6f0bea289c4f78a190daa38c29afc8c3154a2ca4488872f146e326451f534d80320dc4607836f00ba0ec49af8729269a13d42249370a6eb1e6c3b15371802a332c32b937105764dce09d8872a6e30ab40aa935d82f205129a6c33f05e2303c00c836f06e201741dc935f08de1ca44c8841326ae13fc9a682b3055e1b44381862d028a051c9ae87970b614d769ae936f947a4da651c922114554d76170935d11864da45948a0926db31144fe535d92fa4d7473785f526d7157c50c536991962cf49ad535f8a020abc9b1865702aa4d7a9b3c51b14314d7e00a8872a6bb4d7c9ae847126b7125424880990a3609a413f935aa6cb170461f53638bba1caa9b0ca41147240e4515535f93fe282481c8a02a6bb22244478b29154a1dd4737535b943228748bf8a1ea6b3) (ReplayFast.packedGroup 6 0xc2c7e885f92782181c65b8b0b05c232d4555943126aa01d447583e3282e3f3c3218f751666067aa09d1b104d93f4665b943308fa504c3b582d705b20abc7e88060a82750e4a1993cf196e50eca1f942506162c2c170944106b2228403a88eb11fe504c323943ca82723ac03a8555282551069e794250aaa11f41708ff3286a1404368844925fe0acc009868f116216f42ec819f0ef624bc68d882aa87f0bb465b543ba8664f3c23e8cb706162c2c65a8aab25b2303427d8073114201d40eb82af1fe61dac650943911d650ec34585d9287b2f4c0cf543b91d601cc03a82e10da250dc6238f74a8730bc465b5433996e0c2c58582e1181e4ed48f79431286650d43c18449002615541b78075285250de323870aa86b1a24346872905661402a19c241149e01caa18c4fb09fe1ca4159868ea18f003ca004cb7a18e32dca17c5f916b150b63d086ad1881431e1858cb70bf24f04585833f218e044c4d480131fe21934a178ca1285a1d8aa17c113001e004c2aa82e1285250860078f750026006c2b794211b85431e1858cb70bf24f04585833f196a3fc41dc83b70ca20d9432693551cc6431c84a8f949cc71214731800ea6ab043c038848509f9431e170801b11fe01d444d889f11ee11c43978d8f122a146c3dd8dc30b66045c162828306293fc6a0b90c706d532de1858b0b26aa4f3c7f88cb70ec64e9ca16c78105f532de7f88b0b06164d549e78cb705f5504e71f8f74996f3fc4585830b26aa4f3c23e8a6119422c2c1859355279e3fc423e8a610026003c450808b006624fc0cf85bf067e32dc57588f6a74f11f427d84fd1fe64ecc9d34ff196160c2c9aa847d048230545278ff100e60ee405184b2a6e328a451f8a3d17a628c29aacc0f276a30549a693b109f626a422491fb00be491a9a6cc0f12e6004c28083710e52431e02f924e982b0904749924686172c2c60a860726e24d34a0990c70ec61dac15782d705b24cbc030840d06ca0d7c9aa85550f020c2a863cc150bf22d64863540191d6155471f88f6a18f2c2c60a94010c82193c863542b9a3a4572863d0c715d5233e12986d30d2e233aa00cb0b182a50049a6542991ee38fc475542795564fec27d541380f608e411993e5119247bc2808073055e03341af9412a84b003c22091eea8474dec52054018bf20bb430382f1284615549b8833f23c20c2c1dc83b706ca46c43cb93af0b765002185c5f9282e47bc03a9419061547be24291ee861723ac00d88bf11620c2c4535423867e2aac9fd84fb09fe11bc24182af11ee006c74c801ca84311c49af541f947627e45378a34960300dc580541d8ea6146ca0dce371405503e5028a37281e28f29a9d35314810c2e238830aa6a728ec5048a3f26a6288aa0cc709011d505e206832d06d5505636d89de96472c8c5415413842e0182a08ca3b13f228d41bf84710b8e1b4c6c3540f93ea287c8f68a30a69b4d345858c150bf24dc417d940da7ca1caaa05c09f012d502651f8a3713ea28c4a03d15d06fe34744d25315a62a27daa02c69713c1500e34b8a3aa69b30542fc8b59182a17e4585833f269a1e042b7876328031cac66cc46f0906121447f88bf0036336447e53ff8bf21caa9fec46f0906121447f801b11fa4d7c47b537180f223249da4eab8b8e3aac8ae534d982a181c2fc8b0b05f21cac24293fb272e13fa60acc1508fa4d34585932f01aa4fec27d82af0ed64f3c2aa82e1067e0bb417893fd0ada4c040099370a7fb11f4395833113114fee464832d00e94fe69ee82faa7e711f427d53719942228445f85c10d3a4dc281fd03f125d4fc626a84b2a69b4d3460a93cf08fa2c2c17d93f127ba4fe426393f2a7f311f49fc865507720d6425980a300e54fe699793b320862efc1dc865ea7ef0ec49f553f389664ecc9975011a0223a5a9f8cc1508fa01ec46484faa7d70cac1c753c99246290a7f4c8cb154a21bc488873513ea3fa4518534d982a11f4997810f27664d342bb82f70026003c9e480d6a7170ee426a538393c227748bf89e2a69b3054997810f276611f427d840d065a4d3260acb0b181e30549c593550ec61e049f5879527054fae60a8c0f27164fac585833f26aa1d8c3c08555276a1e6c2b693f327714e0e9f8848327054fc660793f1090a26229f8c50101aa26229c5d3eb182a2c2c178938b27e24fd624183310e554fc61b786470bc61cac24292d111fe4cf4475538b85e2303c9da82e1067e4fc42aa938b26024fce009800f117e40e445053f1955613ec24188f7006222fc450827904fe45fa9f7c2831eed4fae1768c1498d328ec9eb8a3513f2230c5738e66982b303c9da8b0b18d2305417d8c0f276a4fa44b993eb09fd305660793b51d220bec60793e9067e25cc60a53e98aee4f5627d93b18906121403a4c15a726140427f8013001e022c650872908de1e0c2b7801b1b8622fc450863f0a36305454349738026003c4b98370a2d328b45048a3b13f2290451185c122d14e2e2aa856d27161dd4497892d173e2d7c3978a05145228dc51e9265143d31a66078b0b27ca14049f4807727aa31a43238def1d821daa634c077181e2c2c9f2850127d213ec9f593b327aa1554170833f276223549dc8775125e37445cf872f145231a451b53b9947e2fdc9f653b1867e192c49c827f27724ec49f6ca2d18d628ea9f5c7810ec5)) (q (ReplayFast.packedGroup 6 0x51be395862904f93ee67dc8a3ea8db022413e546b87720edc2d8546989f63984607546785ca2772a32cff306da106427d546385ca2792a2dc6e50ec1516617289e0a8a3060c13e544d8a6e30029acc5770af2513299fc00f01ad431e2968c009cc313ec9d380791191079e0f382430c521caa5f0d3f90ea630a463644e78db61b54517430ba7ea0c2a1b9c56d08950c2e273830b08325144863830b0832139c1b9833f208a0dc41b6847d0a5a14dc93e83b70ca6191c0eb8e61289217845f083e905de0bb4980819f001e4cfa5f0c68d048250dc2248be100e9398617082f305ea395c730819f001e370c6508f7711421a9c2df9358a18f0c2c20c84e7218e51462fc860728a1431e185841909ce0dcc282833f06e20db429685370c8e0bc446a93b705c232dc49693c3218e2902273d3f509cd515611c8233042d3f467e8945513fe31ac50154559fa2500470c8c6b146d4f664788716987f0bcc2bb80129657075c34744e786e60c2c28282e1165614b429b927d09ce516461f85f906ce1914a24945527b2516a61fc30b16561064a2c84ad06e60cfc1b6864b187d518636a945f8d2e38c2a2ec55f1439516e51d8a3f18462902a2cc30b165614dc282847d27fe0cfc32b872b0b7a1764a195457a2ba4df2a1dc5e1287530fe93e91b12826051c10281590576035445088f7114e16fc61f5455946e27d45188a3d1ae635547334e578aee1bec72b4b2b86160dcc20c8c01180617e4303864309ce2cac299872b090a514e8d88872a8934f040eb94438d161a3c1f4870a9657300419f872b08de12142768b2b2782264434480750e152cae1708b2b182b2a3416b879b1e9d139e1788373861610641b985f90c0e139c9e0944328a23052a21c019161626a40898012982b305427383730bf24f04303830b0832512423e84ed18061a2434786430e164ec40ea80610a66510aa24d3ff06e5510e5e6879b2885305627383730bf2181c185841928922c2c60a945196b23f3aa27c94d0ea5512627487830d11305618584e716163054a244b0b89062c2aa24c4e706e617e49e0830b0a0a0cfc395848509da1a2437d82f9272a30e47ba9225169e006aa21d2430aa52c2e00b83eb161550f62ce859b176516e6299806089cf16e418583730bf2139aa1ac471140d139e273872aa84301cca1045b9861616e400b848328854f5e1458d94a2ef280c8bb8a08a3f7248448d8b9f16521cbc3b98a3ea30f38645035177a2ba28025e6c1031799448623e8cfe8b7316e460ad42f06e5262651c89f71cce28ca2dcc3730c0e17e41858419180645dc7e783b1076e19444c485b90a621e6c00445b98832305408185530f2e16e40859232982b106460a85330f2e44842dc4c158aa62f36082826c931310647e789890a6214f45468505067e1cac24280a705c22f325a7cb4f19ad2f362378bcd255a23da5e6cd8f13fa270c527c285230d262620c8fcf131214cc5e68a4e97874c844e14a4f9312141419f872b08de12142768a4f11fe006c67a88be949f0be49ca844b0efe16e497a826c9313141419f937905c21cac2378d8f287a275c1628a0686e70c2c5e18373022613a460a8989149e1124009498997860c2c1b984e9182a044c8fd927d1cc212b429684eb09ce0cfc4c48537022614143c18577128a003c65085bd289d262604b8988a3f7106460091fb003226a4009437397860c2c1b993d708fa12b493e8359286a5144a298f2728920beaa28c57f28a1514e12082fa9cc3075400885e11cc15146087943aa86b0c2c5e1837327ae0d641db8419208a0cfc93e85370a5a11f4a1a5449982a01cc2788096a877025c03854358a0a0be417b94350c8e512437d93952875512672b8f2728773284007819f114250e62df8d02a86b0bdc17c888b0e561bec3409438a7f32dc44ee4373883251441b94bc386162f0c296943b286a044c9fc5435a8922f0c23e943b286a0beaa28c47d1fe60db400b8b0aa8930c2c5e1852d08324114253943b0a6e141419f92db047a0904a249432a8770c2c5e185370a0a0cfca1d81130f0615dc9fb808b28920bdc009800f19420044a27cd03114151366508b252897004c008800f117e228434e8bf7193951262de863f11a950ee5e1847d061650ec00b9443865a2c2aa1dcbc308fa0c2c29b852d08320db417b943b2886191c39594478bc651160a08aeaa86750cc60d8cb7a76e32daa21c72b11161bfc22194419a0e2c2aa1fd3c9154a2a1aa1ec72f12162d7c3a992d5144150eea1a88c92873003c585cb0b0a0550d603c810f1192140aa19ca291a4b340c51e4bc38616303c600801709062c2c5e18d250a0550c603d82fa9a4b349408982fb022614c49ee540193fe38645144fd191962a9459e89110e5e335c5024bc3861610641b98c01181e0cfc7e894010aaa141417094310ca6191c9de88d528664f8c5e18a32a8674edc17090c6a86315549b085550a0a0b849db874f1efa4ee2a00c30b27af303c60080171616120c28150c791aa1d3c490891b1ba22ca49eb85ed27021dca7e8c0171616120c2818d258aee4c3265bcbad16be1d3c9f14b0b81f6043c06b430b86163f445a2830b1fa217e49e08cb716160b84a1c943102265094692864d06b65002692d431022632dc1858fd10bf24f04a1c8b0b05c2505ca1a8449002634948635431a872) (q (ReplayFast.packedGroup 6 0x1e5c2dd85b10ae24eba954d41706d63fc4344868f295a017400a94af00f21c2a907c3e90ada13ea8fdc1e7279647ec3218cff08fa0daa8fdd3cb00a2079c30385f9255247ec1b5865d08fa44bca3f810101460fa416f82072956483a8fdc33f06ce1944a1189e3147a287c5188a3f140a0b9436d851b23f6359aa11c72f12162cd4a11872f12122ca4a5993c305060b944df4a95a966278c51e8a1f140a3a5c54a9148a9671ce44848b2927860b944f289db05fa275a954d3cb00a21e5c0f3860725520dac32e847d225e12aca3f810107d2119c08652a987720edc2dd8bd781fe0432028c05117ad495650d882b13d90146028876b0616121492a92a91d8252cc2bb94b584fa0224a288030a9671e34a4784fea553079c2fc830b227e49c434484f30f1949560f3805108fa17e41858579255252cc3b58f5b86ca42524a8c7ab138d1a1638e81f90e290a9e77b89c280a3079c30385f90616135c92a80770af24aa43308e0d17ae11f424287890f1a01c436881290f3a52d41dc83b70ca20d942d982570d0a045c090814500c205a40f5821704ee0afc13f8051147a25444e84051854e259c4d989cf146228141298df706361ab442488471a362d7c30e8da300a10a9e39789150f76000415387ab137d0a9e39789150f7624445578d97121620d45af891d0ea6101c8178f5b29721874310872307060aac15381cb044a3c6aa5cc7ab1395072e15582a7044a072a7adc0e51eb51a1634281d509fe031c03054b583ce17e418594b3a82e52cc3474b3788b60dfc8a48b3707414aa62bc807700f2181c2fc88c909f611f4242878d00e21c1c321862d06d6051402f92a8a4ab079c2fc8b59061649542b794b5090a1e34a5c84ff2977110c93854b981ae017407a836b07720edc2d954b5a4aa15bc27d84fd282e0ee41db9495a7ce16ca92ac30b24aa2f5a9afcf750022370c650935f00354956242833f25de15dc92a9451002151e65008c2b13d151a69d18a38a84328745418a1aa7173a0c9f24ebf9d7e268a92ac577284223fa5ebd3ff03cf2f5ca2681e708fa12143b1837106de4f4c607805d07724954a5b879b24aa2f5c0f3872908fa303c9c5868f289a0c2ca5a53dd803a03bc6c7538b97ae51340f3848508fa4f4c607837100ba0dbc1dc9255296e01c49ba807700f20c2c2bc878d1b961c1a9adc253139149565eb81e708fa303ca26848506e2017406b84ff1d220c2c92a856d1cc21214394927112e549565eb944d0ec61e6c5eb81e708fa303ca26848506e2017406b84ff0ec63a44394830b0aee1df44b98e61a38e195a4b9c08f133225b20f3cbd7289a079c7da807911920f8c9d241e797ae51340f389731cc21dac3b193a70b42410ca3f83e3212939860f3897317ae51341858c0f1cc213ec32b856d291125ce0f38bd7289a0c2c4b9865524aa1dac9a6c36321294956a268371181e017427d850101ae4f7400a8577269a1bf4a3c497383ce2f5ca26830b1cb2398492a865f274e0ec49ad858283cf2f5ca26830b28d2079c2b688c90a024e2c4b9946f25d6195a9c5d4730b421d8a0f3cbd7289a51a40f38655077251cc1b88c0f00ba14046f780d683cf079c5eb944d26e9079e5eb944d28d20c2c2bb88c90a0251fc0f3938b1fa9079e9fb837106de25cc02f864b0e0209644cc81e697af0c2c5eb94950e5211f41b88c0f00be1a3c8b3924ea96f15c4a4954b58af252cea4084fea963146c50d54af81ae4ad422484fea95b1a2411d868ea92b0c2c8e39494a67b003c650819f00224cf498054ab83a2529403953dd98020dc4607805d00be14047da8e71002a26349ee54a997ee528aa53c6fd1d2552960bb8144a947003c650819f0022376445054a182be44baa4fc153028952764018172a93701dc385549981a201c2a1cca29147a50e451852558c9639642ec8e611fe60db4a32868924aa017437c8111267d4d6e9ad8e0ca92b2f5c54c8656a6b7176472c8b190af21df449f868b046e023a730c5d91cb230041b88c0f00be1a3c7da92b5249d2f5e185833f276e398423e848518020dc41b793d3181e01741dc935b0c962354a4594930aaa15bc5eb549389fe16cc08480d6a9174edca49535b890a11f423787290cae522c9ad856f0ae215b4a0c93e5030a09f29add3b726b5522e9db84ff01ae04242d9935ba6f23f44397890b175a2cd45af939b0ea24d9c15f8c9d26b6280aa44d2eb28d94d66380817f0c7d3986185833f29124d647309491077251bc32a543382be099a8cdc797233616da9b0c269035609b2730ce61067e0dc41b793d3181e01741dc864b09f64d849bbc79702194d862aa936126f24ddc3974bd7a772139c3b8892f1ba22e7c2f68bd69cc30cfc73093598a0a10641b6864b11aa50ca730d495067e3984a45856f07724d6432a8701292f1e743c35495a76e0cfc600836f181e192c27d88d50ade524e9bc94330e5e242c5d693e30bda4d9aa48ce61265e51c4259548f88862322a46c20704d952261859488a917398499784b30af24ecaa44d46f0cad521e2b8946aa7bb1a349ee81e0a90b178495a868aa90717840ea868ea903034413e813f00e151fe27d94710a0151f69d9826ca8f7443c13e5479981e4d34987868ca8ef28cc61589f6a8eb2874a2c8b96a8e74cbc7ea947182224eca32dd46f0cb60a2489781a504f5) (ReplayFast.packedGroup 6 0xdbc9e98e9100ba017c5dd86530c8e32a471589911f720afc46a93b7196e17b45528bad124623c49f089d1146628e487ec6d319b93ee69b982b49cc3146c5014cb791aa4edc5128a2b1392289c9b386d304a632dc9ec4e2b8036229c45088ff11fa16fc87e4ca9a3de1f440f3935329fa26443818373267a076412c818304852eee66c836f00a20c2c9fd91ef0fa20cfc730864b177638ac4c893b719524de4a45872f0b82242c59a94d4995328a451589ff139228641418ca89c5723dc00d88a111fe23f428d8da4977733641b78e610c9601443e8830b27f647bc9a995051c56192c19f87971f7251ac2b6950b113e22fc5dd88a0aa17177400881d9057a13d43954e2b86e2017c715550580a20c2c9fd91ef132230daa07ca8714a6321a9fec8f700e601d403894a8a6ef050413e536da43a207a9afd097134939861858cd91cc14d4e069857109fd33661858b7319b1472e9f281e29aab355471b506d948228d44e98a3b28061b4c97b4cd98bf2014418593fb0fa20cfc9af86430c8a0dac02f841320da4ddc9fe833f27f617e4322864306d6017c83693530e56336427a91caa6a7190c9a991ef0c0e0dac02e84130bf20cfc27d84ff08de336406993790e5e242c4848b3516525354a079505089618bc0a282b104da026400e86d526d954163168145056221caa07c6070bf24fdca0753fd93224ff45a053778c0e1e5c32285f900a247bc2d894b30aaa15b49fb9377281e1caa9e2d3c50021503e4b9938b28314dde34494ad0da23ddc7ba9377260141b63958e2b0f3a2c643c38789254a336437f8579002138ae8f7856f20da13fc706878d246a034c36880111eee328445f81e304a61a5c71582b4a6ef0a0c688535f80a21f4430385f906164fec8f7833f2a0a0dac02e841310e60afc9af93772a12503c9a7872f12162cd45af8e3729a954264c880752a0f1a24a56870aa6bf014418593fb23de1f44a82860706d6017443982bf082617e419f83912a0e4d7ca07872f1216244459a8b5f17e2535471b94e0a6bf395ca568991003601c4238935eaa0f0c2c9fd856f09fe16cc0698122aa0b181c1b291b128260adca81c0cd014d4fee2068c0f2362181c15a82b72826035438281d703a64feaa80c1e10d1953fe23e947f096553f6039807500e24cf2a7dcbd313b953e60c48274a9ef3fcca3f54f586162dcaa08d411141153ce23e947f265e2324a78c079276553be242947e80a30c2c5b98050a9db294c2f654eb851609ac395813d127152c6238886a966f27544f289db13be2cdc4eb50d394022a56a588a3283cf1e4c869405183ce014454a85370a7a2a3430385f929d30b6c7ad54e791fe308e61188be9e773cec5b854e393c650be5b88b830ec14aa636d8760952b01440f38a95285e4aa2a70ca33144236344fb54939fe22622954c4190c0e2f342a94a9580a2079c30385f9067e2a542968a05147a278c282916516e12a5654a852d0a663d6a7f8c7530e9e1a5c6364f5b8e5612144394a95857e14b4282833f0e5611bc3978d8f12162d74503405180a22a543b1879b03ce4aa40288ff1152a1dac7ad874b0bf20c2c5ac8645057e17e419f941706d601741f984132926278c51b8a3f139e1b5412982e50ec224d43dd831304fe09daa49c5870c2a135ca7094e313c226fc14186d51a2233fc2aa848509a6524aa72cee70ec1538e67f84d70c2a161ca70872f12122ca424287610da2372c4b654e193ce28244e989f9297e0a0c129872f1c324f7448889150a562dbc3dd88a526421ffc17194df806e3bea954c1e7152a1dac7ad830b16b619727f8d2a903ce2a543b58f5b1fe14aa60f38051152a1dac7ad85f925520da484a54dd81560e9aa2dca1b28b6276aa6dc9e11472287480589cca9b30b944ea54d781d60c6aa68c4ff29a2035aa6aca39143a4524501539d8eea4e74a2c54d1890a13eaa11c08904f54e7637294caa08f1a5c38b4e5fa46616d254ac1e70616014454a939d2846397c32294d506d2411aa55c9e10fd2277a823d4c109ce534423e872f12122ca4a5e87710aaa52ac82384faa9ab505c1b5841300ba530427383910e06534469485550896534c27d85010aaa4cfc688817d12d1534e24294b49cbf079c18585f900a22a549ce942316b2397aa43c86f11f1397e19f87971cbe4de4a43872e9cbf0dac209865d00b250642b68e5ea84701449ce8a9503ce181c19f83b9076e0d9c32186510f2e508c2dd8bd7275d4eb69d689e3058a28f2a68c9e305ca5022a67c9e513b6146c4eb54cd89a616caa65c2e513bd4e7654a8079119201440f3830b273a11f47da54c99222531e5f88f16a98b4dbc51f5487921624245af8b29290e530e4f38a412806290aa60d41f147d52fe2388a08a90f51d436a94bca73b01e446480770c0e17e4a438651273a01c42428fb4a90f01e446480770c0e17e419f9487273a01c406884ff04ee15542b8827f26f21ce49a98909165232c4a3a54878f2e0cfc32194872847508c9bc54bd8ec231144ed54b38ae213fc08485b6a2870fa48a14ff18bf20c2c7f8514187d24502a57c2e523f7157c4ed4a95952a079c2fc830b23f63fc68908dcb1fe147ee54a91fb03ce181c638865ca9571e5c60685b701ea466a54ad1fb00a2079c303833f07720edc1b386430ca252ac133827f284628fc9b78a94a957)))) (q (q (ReplayFast.packedGroup 6 0x32da779c4e70ee50c9e337866b064e171c1e989ab1de555b62aa8a3f146e32c44978d1b2ad9559e46e8668aa5b47bc38184ff09f6034c24182b325d60e44a4483732a59552693e8c0caa8727dc4f4851b13d95096a128aaaa9ab55249f4545d86fe27da9a4c65129813056176827c8f631ec49a48c1526e94d2629887d0a2830bbc9a44dad8ed63d3c298879a96d32ca45b4937d22ba5172121c2bd0486034c00849698fa2059454647b180a21ec42e98dad2ace535490388eb090a550c8a089692782044c98052078906481aab3d567228225a49e081131ee936b62e9899103be36b41f183e90d16056c030870b019a4f041855567aace120cab4c48511ed559e903954311ed53563d885d300a218440ae94d5168150a61709428a9ab120c24292d12a121cbc1f184f90db624248d88b29202a0ada4b4d1412a0e0fac27984e907c625a4a6a554381aa557c555850328920f8c8e98060a40f0fac19e8689088e541a6d6c99103be05141f4868b047e1c2a3d8c7b1147e29046d685d50bae23ac60d8a351476171ca018b5f11ba35cc73a8505079647ba6d6c291147e0144308816313a61cbc61bca3b146a1b4c2e3940312de26ec485891116be23746cb8aaf1ae638dc73a866b1f92187407883f9240d1ec626b84e70f6216f461b8555207a24bc49689311a3623746cb952512ce28c451e8a372a7a36b434b86690cd61c5421183f527df0c941e981311d4130de39484e7186e55ca5c2cb850ee530de2fd85d70baa1ca461b827f2366017caba956700ea01c4039865127dd30de27387290e622424594877305c2557caae47b189ce0a4402884d70c22058c61b8555207a24bc49689311a362e7c46e8d970e5e28c44e78a3d146e54f47fa86970b8e3854334866b0e2a2b6c21183f5064a1ec243cc879103930de028861102ba059461b8a3d146e1a5caa184852a7d550e51e957511ee55a4aba88f70a0a550c278874f067a24841ba8d1b2a7930de2739571186d55de93e84b6aaeb0354aa18aaa986f0574aba8483090a30daabac1630cba0574aaf8a5d02ca55d427e84fb019a034c03083df00e6078c15a825f284555d6282927d0b721cbc485890916be2ca481e937f0e9e1a5c50182fd143955ce51e8a3724f2557c55582e10a0a38a43b9557185c2311aab3c5d70baa559aab7d5630cd155b651889f51cce28daa92c5552a4955ae241956989fa13ec06683df00c1559e4588bbb114d559669c8a38aac71414ab0c3cb09f5557e06a8aab211e0adc281927d0b7204142078552aabb175caadc5d5186d556640b9068aaaf16e4aa94a5d94ba01d2aaac0510c21554e2db83bd0b693dd60078f74965b1b4459652d7a5ae16e629785b8aaa314b4257554f8d4a29eaaa6c8031df5552e3728d86aa930f9403a554787ca004a71cc05f1c7155165e68872aa87140c20791b12a830adc15d823903c554fe93c872b0c22120c0ae88f6aa7b28c44d28a36aa771d3c35393f8aa73120c00980d30a0554de2418cfeaa6b425443954e3a9c628faa99c4ef211d54c60398706aa5f27f422d89e8a6af4e8c9ab552d8e060e4422593010022067c6e184e7116222fc2e394f4aa57171c30f417782ee527aa94c2c513cd549e2f589d2aa4b2fd481e552399f628828c3d18714795486275908f24f9547e0e982bcaa3b33744e8551ba83a38dc50e550fa76e543aa8cc4490e11545e2b685710025543e51c89f7140e28aca878a209cc3398450e551588ce53326b7c7170e2a46a40fb8d6eaa270a241345511880e1d429ced39d0ee1543e2e086d523d54a563b5835d25295436a8689f2a7eb0afc10b4051a7ea0142a86ca03145e542e2388c2aa287120c7da9143295a004a7a0ca2d271e3d0450c5505945e28ec4f98a1d09ce53d67a0882a8d0f13dc3434969a91613dc1858555057a075c0308101012e23dc45388eb12d21b6c68854d5aa0e13dc15b548b8a0251be158868e835705e413a81ab0289512e51b8a3d281e28a24b4c03112d1506606982bca7f71114665c5dd1995385665886d51c294f6622284490c7d4f4e2ee93c5030a00429b9c2d70ed54d0e0e981449a93139c6a44d5b8d2e356c71b430da9c20c344c452898c82191c1b74fdd80e601d403894189f733f743e34e918daa2902707c8dd0cd532de45892d1177729bc45f4b238e5232da3d5cb230e5d196e3d589cc8617077c15e405180a20c2c5dd865b083212b493e8cd9a362383ca09465ba9ea2eec23e8cd9077201442558e910616196a748c6071c570da4a094cd9977611f425980a5061601443e88cd919fe028c71592fb0cbd38ae19f83632362018415a82b703a6075c0e780d311ee23fc03a944a99b333645dd847d0966028c05280510fa20c2c19f8e2b0caa0d8c9fe91b125120182715c60706ce0da48d991b100c209fc15a81d703a623dc45888ff11fa229c45f845b0da61a5c8464cd9861601445dd87d119b211f4a374cd988fa12cc66c80a3014a11f432a83632362018415a81d703a653f42b7942699b3161c05180a508fa12241b491b100c20ad415b81d703a6034ca13856f268623aa5ddc05106162eec20c8c012362181c15b826d179a03540534bbb97760ee41b7860700a20c2c9fd91ef19b21d046484cd997760ee42694cb7802232a60bb93c49777014418593fb23de1f4419f8cd906e2) (ReplayFast.packedGroup 6 0x146c47e5597a45656561f1868ea45748ac030559380622cfaac8d0950ecd54f61ba953cab1f034c84795489d1f1784747556785ce559aac6c6ef0706186aac5c2ef05da3dd296cd27d25b1560e8d89582ab13020c0428318ab0f003c7bb5585884a186a9a5d5831c864d2aac1c2b7056a0334abc5581922635d44858bad023e47442cc83fd1bfd247e2ef891eaaff158452b8a850a420b343a9557d82de1bc48fc5187940e0d448c3957b880e17b2abcc1d700c102de48a87bb12162d7c16680b70ea543fe5af8bad0d6243fc6ff557785ce1dca33ac3e3083d09361268674a8032d7c59a89ff134e256cab18523280255d6202874eaaa311f426295509a470cfc6918050aae3033406a88730fc708143f155679b46207aab1ca57150a556629290d70ea552ae1a886b10bd9516e78490c8a85310b4875541f975a2d7c89d540ba6663fd484b53e791ba2d7c6149563158d4d2608493e6a47305748dc47b180be48e2174d2cd279631c20f9c2e90c0607cc2e986b70f6244de9e386109b5b028c87b41f383e64d240f98a3514761b4c51f89d304a636b434991369b5b07cc51a86d313a619741cb85c7147e26ec1748dad212a0fcc29d87630f36161c39789111b2e2abc6ce93331a7250262128a76a78f4f1ca054b239642542a0f9c60305d207cc35b85d30c222c8ca04540b82ca2a347ca54098d6e36b49e3c2110d6e174c0ae909507c6493a9afd4c5207907ce0f98b2313c6139c1728761126224d46cb87bb26be1944a04535f85d2273c12987170d2636b415f922985020c4a0f9cb2305d2180c0f9828902c609ac63882dd212a2d9429d86110e5251fc1ed91c7167e48a404541f397ea139c59182e9273a3bcc2aa94cb28b2171c0f9869316ca1b04302853d05ba46b4136827f01ee13fc39c83cb2ace242a0f9cb231de651649ce865d09ce0ba43018dad212a14ec3b1879b08ca107c1e581f2a5ef1d844eb41f3a9961cbc2e3890b1222237455786690ce626943f481f3044a04c425d8853053a264caac81c8a553287477a871496470ba43d886930d6e17dc5b286c10c0a139c066853d05b23d3c5bb908705760b849e381bf0f364a1c008856d09fe0f2c5918a31146e4574782866ea50f01e42b8890ca40f0f2c3344b2397ea2c8c7794f0591c224c2591c2e1056d2bce2af945a85d3180c1748a3f15e6194414491c3283d2bce1748a411646279c51f8a3512de26ec4e9928715e61b4436f86dd1e0a09fc398890b122a0b141298b5f0f761d4483f91ff28593c162e986032ae629ac9b7868b02ca0574922827a95e7274c4f38a3512de26ec26b920704fe1cc448589111212245416282531c06365c557883f0f7641fc18989070e3a1ab47fa8b5f05c63e3c5b88c41150a149c3d08f05133a2bca903c5d30c0655cc9038a6b02ca057492792a911d54a1e4e98a4113ce28d451d94031bbf1b4c7014d558a4a148c62042e98c063554174828923850ba659182e913c628f44e79287126a1eec97b827f058a377a97bc2e9164635542e986032ae6481c535816502ba493c47b92a987c61214a058060a50f0ba459189e3255228c26aac2e9146228f451b92870ca227d40b1828904ce0afc6aa8e66a50f0ba451e8b2313c6273c51b869714621b6c701c2c525ed0ba6701860305d20a24ab891c382c6174c837861085d3380c591865d05d21cba535c6110bae46e2174c90916520ba45358a3322031b6ca31877294d72424594890b16be180c9438a6b1d2e174c30881650da21a241f1806102ba481c2aa876f27861b6c2dc92d12852229a535c69314850ba64848b2912222abc2738ef305d229ac4b589b7146627448e18a3894d72424594903d05d2139c4888d97072e40bc535869726be28ba535c90b16be24446cb902f12122ca43a787150aa20ffc2c48a6b22014d7e4858b5f1f1e0ba44848b290d5a1a5c4b1855f20be28743d08ec9202646942928a02a3873fd49af4e039646380c32891c29c072c8c4f2865d137e0e5c3d289df0db6264c4a3860309ae242c488890916be23746cb8aaf16521dc42aa94ab188a417c4ed95750d26380aabac5d3240e18440b2815d249e16e444d83e3090a50a403054ab93be1b6c4c994ab13c205bc2e38697134a35cc334906928860c941fc885507a555ce30286b92359510e2a8843111e6346c4d2536fa21e4dbc0c19442a38706344ea872f13be1b6c4c9891112122abc59487730ee20dfc41585690c42172c11391c2aae31cbc2739286aadb27544ef8a6f13c1502e065940aaa5b4b44395552588fa0294abb5429819613f29b7c13f221d42b608c881e996f0d0485646038c060142591c7b10c0a2c8c35c8cb7214141b660f8750996f03348d88bcd057630dc33f855523de140424182bb056e077ca144c3789fe19fc15d4b238f6218142fb86931646194465b805d0822107420b8c37146e273c51f82531c2a15548cd936e986f47bc148906d08fa13ec397855512122ca481e8a41186e274a836c873057e41b4a9695252337466c27f552d8e5e242c4848b5f16521d449bf903c996f1b2c8d8941300b6082461e8b59014d2c8e38186930cba53049668c710822107420b82bf23de2c8cab6940909f654b41708483035623da591cb230aaa40f4497892d1a362d7c3a88988964747bc27f84fb01a6120c1c8844b1646)) (q (ReplayFast.packedGroup 6 0x1e4225939329a20ed407a85b2954f28cc5158a390e5e1b4c485891111ba2abc4d88d3907962a9ab0cd3b711aa2f8427d961787961cbc4858b5f2c2a1d4416289deac2b2d7c46e87511ce631b25f0c50517c1584ea3e86c500a2195403c879d096311f42968b43098a4ecc258547d87d201e4a3e96110d9e084c10a8c710cad584602e841d29a151f61f481f30df601ec03c86890d1a1ca42f0849b03c2081ca3e8502ac1f14b44454cb786fe32dab06c2f91ee9582e17a80712abf1214aaf4a9594022a54acf560982ca49f43f65607881e140ab02c7290bf651f427e5603981a43dc08793b2ac03175c0f455ff8ba64f04afec68b09361842876cbad16be2374876535d87d24d72afdc2f71ee957e612d8a7aabef14143f655b1935656c44cb55f58022004c45055f38da22a6a876cc29150e321c34e8db3004a100c15f80f103f60ad462081bf182219ac8768670abe357bc4f74e619cc228e2af7ca252a1627faaf6ca01180a27a2657d33f002632ba5f0cc1f17c157ae17c8ca0abd3290c4ee55e789f63fcc3f655e597c2533c9b38e610d3a290aaf1c2f31d1e01ca9d3d3a72bc311f427e93b3096d574e00780132ba5450e2ef83eb2285549602d9524abbf028c04b55d3ab3623faac1c2f12b0557462c990ca923f120c48f556191fe5664acd53b991fe226cacc8d98a1972dc44ed4d298132338a672caaf1b2e1b7c8fc821d0e2d31de36f8a5683e706b467281f3146a31dc32b818d0f36490c51d86d3145a1a5451f896f186e2824397890b122248845d68d97155e4fb438b8a83069209440958fee99cb07cc0d6865519ca28ec5168a3f1a52432caa84d2989ae28245168a3b0d2a28d42df8a3f12de52fc9dc872f06a20d2448589111212488446e8853155e20fc73a812f15f63a841e94bf397e6237a672cc7703e619540d68a3f19ca298c3498a2d146a16fc32b82852ac232f2672c5312ba130de29b847d0ece1d8c16a909508361044599d47f21ed06b60f9865718ee06b45148a250db619546948a251666289c1428731122224245578b29150605a41448ce522b92cce51295d3186e519c59955dd94c614f4aecca8b0ecd575e10e8fc6aad3075c61e553d8a764a5c3b254ef837e2b3a9afc0d500e92bce46e8ace841b14ec3b141b3842208340d941ad95e631dc0f986572bae56cc14481ad0f361d9c3b182d5212a10449af826b259651fa0d6c1f30cae2bccaeb828918ee56cc51b869514621b6c2df8655035a0b544f18761125e24b46e888dd1a4617bc3349551028e0f2c13594ef192106b60f9865718e207cc63b876b1bd21d9c51b86950caa195c0af8155035a54f403085a1082213ec92f9568abaf2bcc51886db0b7e31dc0f986550cae490c3cd85312ba6017461b93a513c61a4c3b0892f1ba217bcab0c1472bad4d7e3498a310b7e051c2f788c316524d7aa9eca310b7e051c0af85ef00c2230c232841b15ce54f41e04e4f819a393c9154af398ee07cc32b95610f36490c3978909165256cc3b382d528ea2bcc81e556198ee14c40f986570e5e242c48488dd1652576427395dd05aa1dcc9ce8289259651642aa95611361577646a876b0d26329caedc14718e157660f986570caa31dc39789091652242c5d685312ba601749d28693186e575c0a3815515c2532c96887750aaa32d427e80cb10fd575e16e8c70abab32d402e93a505ba099c13681a9013e03dc43f84ff0bc219fc0a24c378a6201749d282dd00b603349a5922b186e08e40ef856d0ae2494aae9c53114c65746028876b0a62490484a875d08ca19d2ad9c53b2b662a32ae7c4690781490e9219240a6bb243c96c4e998bc2077c9ae4c779d3207cc5168a41146a16fc9b88657050a4cc40a386a718ee2472ae6d5ab24f9558e2608bca9157013c455852aa597120c24292caa683077c0a24e9983e64dc474c9341144a1b6c694d36b1a51500628f874ea6834d045198a1b26fa1cbc353890b12122d7c59488bd0e9e1dc43d9851f0a421b8c4da53418e5e2f4c4848b290db64dfc3b8519b8bc2051274cc79703e6195474c84c50a5a11f482184af014a0edc0864e998b0e07cc9b88655072e3a642aa8db723353a662c381f326e219541cb8e99233728945198a011b4a148c3538a0112be26ac397890b122224242388b3516be365c5c588bd20f61c5437195629d3307cc9b8919b1d3207cc9b8872f12122ca45e991009d3307cc9b88e99233728ac36d89ff08e21cbc48589111212365c5948b8b10c61dcc17394009d3316fc0f993710cae1954397890b11ba2d7c59a95cb1d324d0415f91b105a611948cd83cb07c64edc27393e10cd228e29a0caab0e5e24245949341276e3bcc65382e1028e0adc0668872a6832aac65a94fd02aa077c439934104d93a66282852f0b7232b48d8815f1d31572e5e98a06ab933c041a955c782ce04f409d9596ab8b0d244a455c384720adaae0c159237156fe0e782b4a40f236c9034dc38026370aadec015014d56ee5fa8760ab73026489755b7a1123162adac55f13d956ce84a95a8ab63021c040837f075156be23e84ae96472c8c49755ad886610a491755ab85a250caad4c15f18e1569e03a83eeab4b49f4aa484fb07c61c1487b52fd8032177c97e55a388fa1fb2ad0c5df07d6243aacfcb7113bd56765b889d6ab372dc444d55998036) (q (ReplayFast.packedGroup 6 0x4fd4afc84fb0d021caaafcc1ab03d2490a9fac1ab27ea1ca42418485281655ec531887f02aa5752abdd3a507c61a22a69c4032af5502e3948a8d09da243a9fac1f303563dde92181e90f1a298417c93f49ad70d24afc41e9951a1d7cad441ab9ad6161c7bb81e90cba0e5c0d589b71466274451c86d30b8e0a0c12987311222365c5578d9d0e2e34e49998401281146ae6ce89cc835746ac0d58f772816120cb1a872f12162d7c7f885052c0a328ca695605890a110c9d884ff02ba4e5aa05d6350e561cbc2ea890b16be3fc4a058505088658149e583eea35707a47bb81f30f1a0b848d5872f121624545af87bb277e31b499089cca357277c4df89e10da61cbc12991aa83d306ac301962b03d158ee9cb938b09fe110c383562b8e52058c174861083d33ddc0f496352c561caab1cc44708860cf403a563580f201dc383562b83563ddc2fd81e9225e0a249d982770a0658a62218ca283d306ac3288f7727a235ac0f9878d263607a2affc157028907a60f493f581162cfa0f4c1ab0c063ddc03d81e90e564ec40ab81790c22051410481e483d301ec03c81ab1eee180c39485d70bf607a4638912f27963d349d9810109fa018428293f4aaaf169c27d55438a5a580a7bbc1ab1ad657fc0f985d32a8619741da86fd1eee3284b1286032aae1caa7bbc1f32bfe1bf46b581ab0ba6550c32e83b50c063ddc5a095572c4b428433b85332c55555e241848500e21bf42e986110936056c34783e309f2018409095572c3b1dfc08a4f779872003c7bb872f122a1eec924827d058a0b8499055ff83e635ac0d585d32a8619741da931b2c3a07cc6b581ab0ba6550c32e83b50c061e34aff84b101161a4c3028533196a1cac2429573272e09fc27f87310cfe242c0a28b5f1486226a1dac6fb07d2201c2dc83b4ac03140ca419498ab4b2cd46934e5b8df6396aaa1c1f31ad606ac2e986032c5216e465a95a52a861214b00962500e2055c30890a10cee58ae06384feac4b30e459f560183e606ac301878d2bfe1814aff86b92599550e0f98d6b0356180cb1486510b72550cad284fb09fa0f8c233806101ea5332ad2c60300f201ec37d83e92bfa398c27f8605272d550e30190132b4a19726b5d62b2c4a35ac6518b6d0e0d43a6b0b872a9ad735ac32e962b2c4a1b440d5860300f210f422390e92c65502e39485fb0a0613ec9d98505213e1d4a874c6032bc21cbc485891116be2abc874896b136e28cc4e88a391a72171ca0550e98a0a3fc26b5d62b03561944aa196252c5635ac3838235047e08ec03b81ab0ca2180caf0850524fa05849fa8a33144227dc4c4845b06fe235c557886f12220ea439c803521d14fd60b0872f12162d7cb0087530bee4fd26b5c1ab0ca258ac6b595438e5e242c4888b5f155e2624aa18ff09ad75894221807903561944301847d0a064ecc6b5563389a24ae2b15d633035658ac328962503e61bf437d86032c6a0f062e982f91682120c242839500e2134401d83c108d21ae4b1bc611027209f2b1ac01300224ee600793b8ac672d140d55631840a29fab17c1651e3158ae0f981ab0cba589437e86fb2c56328417c91c6ac57180c0f986fb0dfa1974ad28393123e1cbc4858b5f0ba658ac6dd962d8d26428433b874f018e141427f562b8022003cacc9600ab4b11f4ad2962982c23c62b12c88b03e558562fd8266aa87550c8698e671cc158063a786931b7557f62e995fcaaa711b41c88e56a8d705740384e738b8e39ca8c3c53924fa428478c82050d15201e1f4890e89634284aff42739e321844b008216835707cc32b8655031a06ac13984b128d628cc51585bf0f0a1cbc4858911175a23748c38806a8d707cc32a81ab04e651acaa9872f12162d7cb0a556faade1d3ab0ac78904824c3417c9618aaa701e437d8443276e1cbc4858b5f0e9e1414aa993932bd703d4a68546b83e606ac3c244b18a5a2d0ca359553021212c2139c1ab0cae06340f98273146628ac510872f121624445d688dd1b2e222c3688f15100f51f451585bf155e1b448fc84d708421bec9db8a3927363394746866902e6201c875547d8f120904af54c218df62a9e1f4895484e706ac0f987890f0a0904139872f12162d7c55386fb261a0be4a3e4aa796be5792139c1f303561e243c2824104e60be4553427388fa1bec22193b7184213ea0d5c72f2c2a28ac0f9879d0356195c4888aaf146616fcb0e86d10efe18740b48272ac3b1e3498d82f7194158560f9879d0356195cb0e93b72c2a1cbab0dc2c513b9585646a962512162d7cb0a8ff10796141427d84832c36589e651870700ee5222b0dd31b2c361e32b12ca2513be1a9cb11cc1f148558760f986572c3a58863bf91c6ac3f2a2410382deac3b07cc0d5872f0f1a242c5af953b0a0a32d417c961b85ee58669248d5d1485585e24194d2ac2738bc3a7547d801e00446ae95990e9d0c8e1aa8323063e186a6aec00f00221a9c4504be1944a434c6ae4a9f87c62a7a553c013001e00444508da50a0a4e9a0d5c657031a135c210947d11aa4edcb098aa70da21cbc4858911175a237455781ab146628ac51c939b15062b3c6729187136243ac0988173100f201c43d41ab8cae51f40f98aa708861dfc03d807917c258649f494d10e52016c0f281aa954f07cc32a879d08c651f49db88d5154e2f84b0b83b588c6) (ReplayFast.packedGroup 6 0x23f2b13c51b2a7624846e88dcd171e527c65655b38906121439489c300361a9ca9fce030da21e34aa182f9272a0fa4553805d29a154c650494bf14461a9c28d874f124237446e6828b171e124ca4fc14718f14dae0a9936b0ca6527ca98536b97a627bc4ff8a1926ce4dac3de553197a638a65138a1926ce38a4642549f8eda4eb67f7828b090a120ca7e8d95270304e413c52c788fa3fba81acb3520694ac61458fef090a120c9588d9495e30d3c13482670132051c57852b184f2475e09c8030a26f133c5d94b7d86fe2df27f7c28b0afe46e262acb1718a93e4e415941f11a106ae59a84910356125269bd3811459338603c805d0a5e0f6ca6848af958a290a1dac47d0a6e2e8a106c6c1041909ce1088610835703bc45541538356054c1da89e3146e09cc457865113ea28f434b8a310da6171c456837f11a2346c5af88dd11e619a43358ce10796287c69b847d0a5a13ea69bca3d140a11c471b82991a6d22ce1628cdd1bea1d52457c1ab076a4eb4139c1ab076a28dc0a9860303e6564c50f82730ca227d445796352c9a281422d8a310da6171c4d98967115a0dfc23888d71a36361c6ba88f30aba1c74342811f04963e4c2cc48af835607cc1da9593143e054c139865113ea116c5188a370da6180c4d98967115e22b446b8d1b1aea23cc38e8685023e092c7b585990a0a295c78487ed140922be13981f3076a4b1a139c15303e60ed4301865d04e658d4b269593115e328c93848af888e10f4b194273835622bc32e815303e60ed4ac986032c8209cc9fa95e12cc213ea457c1ab02a607cc1da86030e52121424188f72cc622bc3c6964303ca0574a9f81450d8209c48d648af82a6180c39484830356121447b9663151a0ed4b1a9664876b054c30185d3076a1adc89b43b582a6174c30181ab03e628f47f78483090a23dc45783b50da21bec37e8f75139e278c70182f90d2658da1dac3b5115f06ac7f78483090a23dc51e81530ba6180c51881f30ca2055c4fa861106fe22bc36886fb0dfa19e47ba81452c5a05a44908d1b0c4122be0a986031fde174c0d58483090a23dc0ab861121420374349865113ea11f4502846f13c628c40f9876d09ae1e1451e89b312ce4f243ce8a431b2e161c4908dcd164231d461585510ad622bc4598a850fb61b7c4314fef9682054a1dac1ab02a6174c0f983b50cb93dde12d909682a73ddc32b81ab13c6135c8eb96351fde56cc39484852a6258ec242847d0e522a34b238153271605e4a4f92c5256156ce0d591d70cae28a451b86951eee58d451895b309fa13ec9d983cb1ce6237c6e88ae12c43051c89755b3a3ae135c0d589e32b66195a8ebc1ab1eee195c0f991d72c4e120c24288f72c42597e54684ed0d7e520ab13d1d703563ddc0f986fd0df63dd432b92430afe07a4a4cccb5293213f28ebc1ab1eee28a432b89e3147a1a9c521892103e61bf437d8f7505f228c45148d1b0da20a248eb82749eef3ddc32b81f3258e589ab23ca8d0a7a1d7c0a98872ac4f07cc0d589e309ae3ddc7f7964709ae06ac4f186571eee56cead98feeabf71ff40a755d58e2e502e46d88ee9fdf28a451b869514621b4c4d98a3d14860b14491944b1a2a365c47087151ce60ff42118f4b21d53dde32b81ab1fde3ddc3948483090a502c47b957b02aa575453153f5ac824fd27bbcfef03e63ddc32b4fef835619540f98fef0e520ed63c2879d076a50e2aa1c72909da2a7c4aa4fef835607cc7f78a612873222c98d93f5abf61e327f7c1ab145228f435385050e9e50e44908a3d145228c46e88b8f067e278c2df8657031a259c0f987850f1a1e74aa185b9140a07ac1a48f2504b63fba68ac24b0dbe26e20d5c1ab27ea589c3018d150e52597cb1a95312cc62a34b32d60502ba4e2c38356638d86056c308565f9a2a11f439481ab03e64fd4ac996270c061e14b2c92c70cba597c360875d2c9e13fc48696619b4210fcb19565f8e521dac308815d04be46e2b2cca8d0eb605943084d15835607cc9fa8d152c6a59645d184fb0efe52eab2ec29d2509596e66e89beacb306ac29d8a8d27ea3454b1a96270e56059416d85d504da5954b2bd3b30a05595622183eeac9f1dac5b286052c9d594e87b952516ca59465b5876a9a2b06ac68a84fd03e6589c27d96412c861cac2fb876b1d82003c1ed9094ac9f03dc1365615823e2872a2ac163225d34560d581f32c4e180ca2a8273951a1b0cb21878504ae1d7c68a8272a8ab2a34361860302c218443c2878d0ebe515413981b12c29593629b95e0ab271e4429890dd2c6a59342428cc70f123b04ac98ca2ac9b14c43c88ba2ac4f195c9fa81ab03e6589c242847d0e52593496396352a6258ee0aa963aab27110c27f5531890a120c9d89530a58f121424196432b260a24394815502f24b1ab26ca8d0a7a057c16d8872ac4f4fd4b2786572c9a13ec2219626ac9f4fd40d581f32c8e593632b95b30355592e16d95a8ac93275c9cf8492ac8f13f4b208def1d82035cb22cde90ed5590e17b878cac830be43c6563f80f2005c1f280d70a054fd60d593f50cae1adc2e98603226d58f67ca84fd2c57084407c8060abf30f8ca6853f583e606ac9fa86fd2bf258acb10c6fb2c42298c33b84ff018e03e4a44877f0ecd5886b108762ac5711f42428729151a14f427686bf0d1e126c1038872abf3))))) (q (q (q (ReplayFast.packedGroup 6 0x6445f08153076e308450d43b78a5a54c41db8ff327e530860c88a33144a1a9c51a8be102a63084329828f288e27c451784e708b6507c8114c21832228cc51286a7146a2f844ef89cb1f26139c7014be197c2054c0c88a3313be3084301864f13963b240f387930f0a1b441208e0125f228ba700c5d30df6067cb128e009d9306440a98c210c9e272c7708a331436434c22d8ec9145e1a5c6b987ef8fde248a764c15327f23082700c61102ba54b2610c15317c206445128c210ca627c4700879323da1b1402892b89c03280451990d3236930860c88a33144a1a9c5f0815313be272c61087930f0a1b447014c2183222f845198a250d4e054c869874f124237446108a2f1b66051c9eb4c21a1a628042388a33144a1a9c3a789211b9a124c04c828b1fde24e413487291ee24f2c6104be1832228cc51a89df02a62f8451784e70d2e3b243278e009d93054c0c889df146a28cc5f08a2f09ce1a5c50089ab12be289446a90b90ca60a3c4f8941f069e23c4496940f1a063eb438a80f1058e11447648772a17306444ef8a3514662f8451784e70d2e380670189ca97c306445198a351402277c4d5895f02a6380451286a708e22f8485c865313e20d3c8b98a4315961b8c4908a571ba2550e7a385eca173064451981531c0228943538a3513be272c7f794cb058a45cc1298a430da2248c49395431b2e1eec6e08317089a42e25f0ca3317c2246c5948a352c7707349e154878f0a1beca3e4fe39fc6249a9d3d48707510ede2969551076e42dc5a18109274d31a66348a2cac5325ac4db9629145558de36d8a40ac5b1b6c516549b80f2526ab14c9f714821b6c0d55627883a1b3aafec8dd1ce557d60b2826aab9f180c85090ee995f01c403a8073195d499e23e9266a88f054c147865308fa511c933cff328ca014427d835d0d9e12b4933544782a6194c147847d2a4a573ca709446ab9f247cb1f8392ab6700cc03a95ceaa7f139c3698a3a9f27196423e8f9300a20d8c1ac86cf042a084c69694478afe53f27c9c1530cb2132423e84b5014615fc4c394fc8f631e643a341918322054c1458f930c06193ca9285f70f620b7c91c826694d70a2c8dc45f78bf617dc5354f9382a6064423e8f930e564d3c36280512a4a511ca7dd63f261a2dca9b5c28b0f121e14b14936aa69f11f42bf8fef130e194ca3291ed0e7612d4051898aa3db47b43c44f93a9f61b1402895311f264b6e26492da9f2753ec36280512a623e4c9a7553188fa14b426384ae9f2723541458f412a0a2f4c4fc86d31f2553ee145847d0afe3fbc4c3865328ca53f4a70cdad014649f40af826aa7f3193c14593f8a883280c4f48ac113f94fe6301957327f1427684e861a8323054c0c8942f8c9e4f8aa06c4370816119a9fcd23914d54f8e14593bd80aa46e28f2caeb16e605a4170942b150543be2e9861102ca057492783e9281a1c2cafe4e018ba6193c1459573166d34de1a789f88323054c26b81910b0e34dc4b589b71456281c70087930f0a1b440d5936f13ed380651589b712d6161c0a984d714821b6c0d589f70ca6274470093b71472518c5da41ab88e20d3c60291e511a21aac35481aa9c03290436d815313a244044988fef1b2e1ca466e8693166d34de0c88e010d8a4edc02892b91b5243bc5168d3722e54dbe2658bb2a573054c0f387930f0a58d46518ac3087a110c95c828f26d74b2c395944109f54ae632c84cb257143be700815321de194c5e98c69941227e41a78c68a1df38045e993bc9c0306440a98e0113fe4dac2388153145a4dbc32989ef06fe2b2c36d89dd134e256ca3382c522e61d84a178d850d5e1ab4497892d0a4a346c41a8c410c4243bc152536f945a1b6c4ee81531392380c3498b370e523fba700c19102a638049b5c1e70f2647b63c286fb20370be461c8aea9c03054c70086531b521a9c5e98a0926d627e2700d2b102a536a6a7d89e6966f4dbc575419182a62cdc4f28a2b140e11c46d4865313a2380451c86d3276e28ac2df89b712d6094c66e88f311e223ec6e88d1b105a23743dd93e3190617bc8fc866b0692064402b829d21bd36a651084710b7e26dc4b589f7069e0dfc22d8ca529c2199c2ae886910ce2eb45738ae30bda30140fe8da89c032cdc51581531c023fbc3948485090623fc7b880790df60fa472d9611154d3dc69ca8b729c0329049bf86db1bbf1dc44978d1b162e0c2259bcb371bbe251c4c989e113ae27744ed86d32035377e59b81531bbe194c70089ef13fe289c8f68a189c03054c6ef86531c01377e59b93b71ee2289c6ef89c89ee3054c59b93b705163ce4b1389c71302380a79cca031bbe270a59bc1531e72194c7b889d713aa27741a78b369ee338044f789ff14324d9c1bf847108b64fe44908dcd1b7e3dc424953db801e57d2700c28f1c021a9cb1389ed26d74f6c6c94e0193fa27a422d86a706fe290c49089231ba236fc68d8d97171e0ea45e28c1d028e00d47004f39a6d6054ca9889e71c5e533c4ee89bf05163fbc39484850906226c79c8dd11b9a2e3ca4f96489e7323cc4908cdd220a1b4415f878d04ce4e5409d8f38aa634dac0a99531145a27fc9b3828b1fde1ca4242848327f222844908dcd195a02641358269027205649e590770d9e396c9ca553182a64daca98828b1fde56cc24184850e521a9cb1389c72a7e) (ReplayFast.packedGroup 6 0xa2c79ccec9168106d616283b70af215dcb4386a70ea224844918dd11a36365c5c78147036a0a2c17b8f9927ca4bac7f741b5a882280c79c86d3208e4e8c147865303695a5e4d88c8307a55a560658106ad27542c44c8aaf17c95a4632987429dcb1c847728a40ad1f1adc79e849b0d155a362808def1d815a1e00780132d0d57f61e595fcad171b4ca965689801e004c00888b0ad0f004400d56858da6280ab41c28d1ee25a063298c64acff105c234567d80224e54a28567b88f20e044625679996a23dc2429498acef50e437e8f74acb31b6c8b9442f88e610baa48c47d292146967c791a4a5170054945519f8506467a824c795209117de2fc85f6aca75964b2954738a6e51ca98bc113262d50ee2ef943aa5bb11cc96e53c18dea1e4c3c2856f0bb215cc3c38113011618fc04782390d224f04208923aaceb562440f442f804210ba02bd18300ad29368c18a4ca0f7021c83d5491a92212baa74c05b29d1528e00994a2ac0b01e4b024e4f9c9e0182b04c47d2c1159ce06a8096a96f4d4ca5b4ef188e23bc295fc5dd257d461604291849bdb460c6f641b399fe06caad9c02f2b654a2e94580daa38b15a48e25049898e412257cc38315f142062d390808bef17442fb5473a8e656baa40c10f29014cf6009933ca62f01dc98b52e582064b9293bc05f24ed05c62e581709abb004c6ae56258ae258928c3c5d3230d5966b2c820c94bb4ec452e4cd980be3362a79c4ad29e54d560899354a8771ca4a1d532b80324caa999c5c72665494e00892529957141c65555e38dfa578aa9fc6152a7d2c2e5858cb4987f044c61f522d8ba248b2937c41d24dd598e2eb9662ace315bc86e55af8a6e56baa14c3f728514e2e394938aa5ff11141c743e780f60f9a875c3f721d540663c192fe865b0cb480c402b842a00aab37ca851882295c0b88a8089333f841aa414b89321f1c0a587a6ab9f020c042831a9e7b1adc79e41718dbe05c430e55058dbe44ac30e52b98dba295a7c9c5d30d6e182c95c860c876f3e4cae792432a0a0a2c76483b703d213f427d8c0d07c64254134566d8ba61adc9e3860cacd723544295669ac9213eca0b86130d8246b2b24c72909062b52ae7d6492b9e054c1458ec9235e13f4606966784d659960b191b89c931d747249094acc3303427e5649ab9e0a2c76484fd09f61cac606833b0bc604f4135564788221b22ae7d5cb1f261d6c3af8a8d0a761e540a995cf02ca183430987290baa4e14133826d06d600ec39f8c0d0a063684464962b887e0f1aae7d5cb1f261d7c29e828b1d921cac1348d07014d572e0a98dc6aa5b1a548f555059f26054ca59c78f1b8d517e208860a9acf359c0c8544782c631c28d7c15d235d4fe62e48cf8a3db10643054f9382a647b41458dc71d921d247c985a709f94fce22e871ca7af28d451784e70d2e45ca14fc45b053d4e063cc8dc6a6d71cac936848324722b529a7c81311f54b2e0ae8ad4a573505c933d4ad247f126c34751ed85163b247c99079a0f213f2863c79918c93b9e7738b96a173175430550818b520f241e3832b218d41e62818e39081e49a491f8552a09b3b2427e50239442286450d8bd314454036ae589fe9f172dc449387bb1f153e4e606826904d64f2cb1541c184220182060c3830f521e9c3f887c901820b0415481c10f8d3b26242848304f2475c6484c0d812203dc05341918e4a2ab4134415382a60644055847d11a614dc39d84b3181a12bc07b805114c653ca055c1531d9202ac0c8878f0419199e238837f08b6199a7b8c4cf0e8d3d0600b84852caa140a764c0ab0322054c3c787891a8a490c65184431d9214ec770909518e206440a980ab0f1e490c6a287891946110c7648ee127ad3b263c787890ec637a47644ee18a762a3484a82130ec902ae0a9942f01552f8680688ef0e3908367a7820d21292df682684908157054c0c88ba316fa277c5008a35144a286c1728be10ca627c49e1834f08b611c44978dcd1b7e125405583aa97c32df45128a3502a606444ef828b1746272c1db937d145e139c34a907897471e542988cc70ec642542088417296658425bec15317c20a3c329819116fa3b843ca853125962e8a770d53f11aa3d04a82869523ca27e450491eb14452df65f081530322194c92187951dc227bc516946713fe28642388b7c9dc306440a9924303d21e5414786531ee23b844eb89d513b6157c6524f718b7e27e4a5f8a0915e2425416e8b7307c63b22770c5bf0db639743b046758cea4e92764d3b529a13086109826697c32f840a981910cb23084700c79526dd3086a9f828b1c0236540a38c209c03279c4ee89bf13b627842af82530d2a3852610cc2113a627244e687610d2a24bc6e88ae098433804516946718422862700cec905ca380450e8bb58d2a2ed2764ca3b0d2a33748408ae09c030b94610d3510ec12f860a9819124861cf41dbcfef0e5212142418b3710fe1af49c091ac832306440a98be10c0611f40d9c64f051617dc39541919d922f8461081530322277c51983b714363804329828f24ce5494a70847d26d653ec395873b114e0504257897f007a06cc93e4ec997c230849a781529c03289435389cb1c06290c36889270f1a1eec6184c219842054c0c88be10c0654c450d8ee1146628d47008a2f09ce517a700cc210c062f84a9295ce9843)) (q (ReplayFast.packedGroup 6 0x20961db856f104a29a64ef8da913c9123e1db856f0ada15542478be514d228d45198f3b1eb2141434993d70ba6450ca8383e31f9e058c59b4be58f2a0832534c3b70ade15b42aa8a6917ca3a5c497892d16422d7c14588e3196e0a2c471872115be27a25f2ca69076e15bc2b685551d2e24bc4968b211a362d7c14588e317ca32dea8589f7058a290c71b869313e643bc2e994172a0d2f965f289e8994b193c8424a69876e15bc2aa828b11c63ce4a0848e38996245a247c48f104b1e542988767212a2ad492083b70ae20a2c764968c891f0edc2b7856d0ae2123a2ffc71d0d521172247c28b267a09dc11e8aea836b403450441ad8a362cd45af916d22910306328926c815706d450f89e3146228140558a3f035a531406085bf0b8e3b845148a372cda28f2060ca3f298a28c4502847105ca3a5c496892f1642130c50f89331aea45e46e684d72d3628f4060814b8f360832060c381106a281423889b312ce28a4753885304b60302055c1b5143e278c5188a05029616f42df85c7145228dc1e08a3d0a363b847d9872b16e215542418921015623dc6e6815d1e7e45221e0c6b7278e5554b36414b836a278c51889b312ce281426b83c1147a052c106848f139e17fc2aa8b250efa08644128a370ba61adc1b8957a904b11c43698d8707060e0452b909710aa071c7fa933518b117fe0da83c1147a28c40a5848f139e287c055966d146e1b4c412803b0bfe37244fa45ff89a228dc51888e314d2097c3b585ff0c1231be84d872a94d31b4c1068e490ed609b43498c0d19ba13fcafe88f091c7083429d853d151a1d7c0b28f5b10e609b439480911e82140c9fa8da12c5520968d791b8891f08340b1828903d231c484a875d091e2c94393c78125d5123e055861306ca59a21b8c4e9151a1d6ca53414b836a28141e08a3d1452287c51887270aaa02ac247827f0512134401d89cf029620942828589196a0dc44fa837f069e458c01b8fe910e242742f687bb0da2498c4b8437181560dc2412c03b036a13440558a29143e28c4502866713ea209465a837198de0e5403c843f087253441e4805d06e12096921803b0a7a1d6c3af882504da21cc60684851f66140c1f4889c904b051c3f194b114fe0cfc63790990791052e14489cf1452287c5188a05146e1b4cb458695029627d466e8fd111f20cfc6ba95f4891f06d450f8555091e20944718a6920f24ecc8264a69a4862a343af95c104cd238e921826b127209a43f185e1212a1d74aca4825a48607a472b448f8aba15545148a05146226cc4b38a370da61a540a58fd1104a0d244e78cdd2d4623ca0a5c69514621b4c2ae89b312ce14742c4871511e623c46e88dcd1a3623742f685ef15062b3c1a4848f0446052a412ca37145228142388a311366135c7e8834911c6223c4128cad0322026416e82db04d6497c0aa85e31f6623da471c6950da62a944708ce51e965a5a393c1b5140a278c1e08a3d1452287c51884d7194a27d447192430e4e1e042bb8579164a4bac32b84d1007643a444ec5df18ce31ba393c4d7036a28c44f18a1f140a0f0451e8a2911c632944fa847101561c9c14484d10076273c08f825314d2141465a8c6f06ea0e542618447113a498c7fc4a6988e233c42c98cd711720cfc5908a6907891c9e9218a050e4e32dc2828e5720f242c43b582670d7e059c764857ea1630b74afc9094a0f30be413b4e57996a395c83c93b309fa13fc24283e911ee4e5413b5079acf20be42f94e5784d609a40aa82dd212a59e4afc4cb7a48628146788191212a1d7c1f18ec909f51c9e2388727118a35d41ba827904ee08f417c877f0112395c21b844d25a638942c748e3940a259c4d98a2908e228dc36996a10d2a361c4e7838307020a2465b825b15021e9c43b88e30a3a146462083d304a257544d848e39fa243ac4d890b111c532de2388825155e2edc54143c1836a28144f18a1f146226cc4b3874b2d36146c5b885550aba248449280ab1b9a346c7928d75229232b412d833f01325a9c5148cb704d646bc83c81630ba62d049b593b1078259da65bc33f1366259c50282892bea273c65b89f4abeb287c14484d10076047c1e4844d0b3141e60c891af2bea4f2c16f926901f241e49d8890cad4f0b141a48a971a2a295ab52c78f24815a7e1458ec90e555a762bc85772a370a2c13b8f9981162baa770c5cb0b9216fc162851b0ea624844928dcd164235d48a48b752a16163c86d8eb6836b0edc0da8cf31436277c1db85770af2067c14582f725d63e6483b89cb25a208fc12987870f1e28cc1628fe32a3506d61db81b519e60edc2bb85792d3a49220dac1b51dc233cc1db4ee1ad3e1e3cb52820d24860a2c6ca8ec91dc21caca7587671a0e040405356a58f1e5a0ab51cd1b1d7a2a0ab50c6950da611c46c38cdd070223cc47c8dd11aea320c2f7917912915a7e1db85790aee5a7cb4e8ca0ad3f0edc2bc85770aaa0a2cb4d8dc305ee3e6483b93e502d2546c4908d1b25d63fbca10551b858a290c5b8951b0d4e2d049b3569d85ee2dca6b3cb3516be359c429569b8a365102b4cc7811a32508aa20ca7d16e106d61db81b519e74f7c6798b72836b0edc2bb85792d0e06d4503878f05ee41dc11f8786836b0edc2bc85772d0e06d44ff9441058a27f450186d305ee4bac83b82a702d2212468d93a2a883) (q (ReplayFast.packedGroup 6 0x2baaa7eca41145627445da8a38870f0f7c20f437388c60e1caa38372a96b54cc39554538f6a06cc2658b98a89317542eb8072a87b17542eb8074989f313ca08ca5d06b601d2a03d3490b6d4cd615b9571056938467088774a39707746f8513b91962cf466b4eab857a399655581d9039e55ac0394391aabe585ca8441b38f6a123c3da81b3287a0e422fdc5d303ae428434741b383661ed41c885550b0e135c2fd94111cca06d4b14903d125e24b41458dd11642346c5af950d22764e3a732c7b50f2a33a616a876692d30a3465f808b04ed17ee0d987b5072215b441285fb267a33a434385e123de53f22fdc7952bb906ce3da83910ae215b475585fb12d2556c8f78dc7282e06ca4b4c483090a585c1709141280d17ee3da83911cca168414580551b2a1d242fd89689ccb0a34b5c85a11cc93aae2e98ce98f6a0e442b8856d1f662094b694cb7ada2182c208806098d34cd433443919d5632dc3da9353072231a427393b709ae161c0da96292d9a1cac67482e105da1dcc145892d16be4f843a782bf0a0a25fc27d95470bc533a63958cb7072234ac3da935318d2135c2c381b52c5233a49bb94fc99d3139c9db833b09f614143a789211246346c6cb8ce919ba4e3c5e989ca996f1ed49a98391196e3aae1458ec8996f20942bf94fd01aa557c28183e926790e463da9449196e0b841c885b90a5e472c3948483090a13bc75581d302b60aec0158fcea3971ed41c8852f28922acc14595f8996f1ed41c885b926a6557ca99950887235124b6a8cb70f6a2aac1708eab09060e4439487032282472c06684f9055e0dcc230806102b621ca8e5caab26a613fca0b843707b6472c02d815b28a5472e03086cb0c16184485b813b01fe0aea755c48308de4b4445f88b111d654fc755837f1b0932deb6a94490e065b34241839115561ed465b80cd09f2472ca5a837308c201841b581d302b60ad410a9198a397120c9d894b4996f423c15e91cb03b232dab6acaab2892556e559872b2a1217541709407917e22c4453940711d55426559955b0e5551263da85d32a1214cc2dc90a11656075ca2484f1057954262e98aab196a2d04b6a80cd09f24284a8456d5996a2aac2e996cd09fe0fa4b69d4b5228258aab68c60f0426182ab14d62914655b3e7a580d32abe0c2c0384f4b80ee01e47a556cd81a601dc1778cb6a6a71e542988cc7201a0b6494b8417156a16dc9a98122ad971a9c51656c980ba016c3674d499a921d3ab63c963135e207ab62c95b134e207ab61c41d0d952a5654a8a32aba3146c08f95d0ab87570c15d56c1878e0f142098468ad7f28644f6902914395af64ea911b137d5aee0448254ad730a346fd4e818a063a0427e4ef5943a585477a8596a85728744f985eb139934661768d18934b50ac4d256b793965ad634a8cdcad671dac20f9296ad63165c5de8e0686bf182c3b5835f252d5abe29e8a8d16ca0584306533d85da0bbc99e4235846a06eaaeed5dd20195ab6018827885730ae459550d38fc6303415d493b836a408c5128a3321a61a9c656893b19b55aae516962d18895aa60b19384ad4f516caca56a3839a2e5ab41d6150cb5324617885f28f6b32443da53ad955655ac45f4c918e5a31f405547b599221ed49d693b7204606d4b4196a3146a28b45208a3b13a654fc9328df519b95a8e9db84e70abe1dc4496893116be365c66d951ca75b4eb439680ab05aa0a2c764897ea75b4eb453596838f325a0ab46c9ff1412280c5da89c2acf32ed44e353ad99224eb453555f589ce1de29d6c72d01560b54147938504d2057cafa4f3985de2dca448c471112132463da872d0156324479f93ad1e72571e7f48f5b9eb656527f4cf3f00224eec7f453ad8f1e490a648c7b50e5a02ac64887290bbe178472787992d064eb2ab4c7e302ce084461e4e4f85aa393cab4898a9c9f2a343e886bd1c9d32463da872d015658ac00a95c72cf24eb41478c90836b06d450056798e5a02ac3da962b2b8e05549d655c783be005416a91c127120aec0668a6310e65124ae3562b9f6620944c5560b8af2582ab13c05d00b61b2a3dac72d015631f43da55fd8ba605749a055f9a36246cc13481652beb3034aa04969851650bc8dc47b58e5a02ac4b487990f69578e34b82531c291ed65d987b51b8d50be327828f24d948ae35c922a92d3575416a828b285e46bc133896916ca033484355d58ba61adc4b495c18c22014430642b989e20ae2acac089189554f684781e2aa730a34732550788b62a8438e54b19e1216243424abb86fe2aeaa2dc57905ea1e229facaa118394f5e290851f15414dae38b8db50635046e08d8592a4bf22e4479871d049644342b08a5728b62a82886c92f11e622e48868596a2db1aac7e3510d8ef20c1c38e50c9a1922a12877c37f1a8d43a630e8169189542c66838fb2a13b1e3cb4050999b821c5436989cca09b092c38b500daa7a1d8a7fcc2f51fd13cfe79f80d522193fa6069830b1eb701dc2bc960b1e970faca9c4f3f8dfa0774af185df07d61a4279cc577227e0fa437d8ad127624fa42818e392c4e0acc3464ee18b7e20ac30d8f1507020d4a72bce392c4d37261788ce9851a09da65bc27719d209f25f2c7750ee20b843688e8e904b177c8f0448f876e15bc2aa848f13be275c4f388250db61dc44978b212a16275459bc28b11c5) (ReplayFast.packedGroup 6 0x16e427781d305760844a0c54b786be06cc8f182b89d8f3b1c1af510799ba274a6b8d10707d21bdc40393b10b7213ea15cc2b9003206cca5b8647071e35c4a8693d300ee1c24665550d857200640d994b70c8e0e3c6b881390c7e57e46e554b7857235c40d994b72a1a4f4c03b80d30e120aec09f8638aa1b04e409d86392bf20ad2a5bc1b303820ae400c8d711d560e3c2658749002a46c4169825f234614bc23293d3296e23241e442b99ae20ae40d9546f8daa27ca99acf29145935c60d981c106be4d4c8a08d70a01b0eb42d94d71ad9e54321afc1c126a606ccb5786490c821cac241848512da23fc47588a1113e1b44353835f05c224121afc483090a227c450825313720afc99a42b381aa35c455541c183660acc03d835f0e52176c2ee85d900ea03545558503081e070461ece390aa6078c0828c3c83830acc1af8729036617742ed807501aa140c21f84431556103c2ec807b03822a3494b8c3d1c82081480691e10c524e428f0c63d22ab09c4133510787d2441a763d36303650d7e763835f0566070417081b3030e2b34a7e86490c82191c395846f220e4edc8b4968d2a1e38a48aa8e610a3659e28aac74f1242246c6e68b2909220d3c8aa51078dee2b42763c1c106be06cc39582b3030e53f45668ec7055e13bc9c887669d8f13fc29d8a8d252e395e0e982ba86bf0acc9d8872a856706cc8f082b30e521764883835f01aa35c6b038d70856707048a082b294ff3b1c4e942b383665abc15982b98e56120c2428fdc856747841598483090a01c415c42b38366191c32091e103825b3406980d5056651bc65a8e5714fd5b360d986470c82478428184fd081e0fac2a981032ce601c4a3756af83665926395963989061214a1b54538722022c5618638a3c306ccb1c864723c217442ec835f28a614ec6b85639836647842e885d90bba176c1af853b180211a46b8802f00660f0ca2951e1838206cc8a091e0abf30904384545f8daa1a542e08f058cd23c143b951e19f66478439584831fba00c49c895dca3c34784a1b544d824e0452a1bc031006618ea9c5c38b2341296e1c68a5aa20f06cc39485db0bba174488352a993fa3214501515593da32144f94acd888610fc665435f955606cc39485db0bba17642e8963928a61924ab842b9890606cc9f2803312da4c14a1b864128dd07060d981c10572176c2ee807501aa557c555908f15190ae60e0807b00f20d7c0d982b90c8e0e2c0a1843d22aa4aa4aaf938b00322b3460091a0a7174ec46a08a5ca553517c8aa42b983820d7c0d991550572517caaf91692a1e38a4954838d00664d8c27782bd027e41da954c35f28be06cc15c91692a1e4edc282874f1246365caaf807b00f24aa424195471a820cf2954c0750e5613bc15b82bd057e06fc09f863f0da24a3495442b99cb20ae472b515583824e2c8aa5419830e4d0a9c5c07b00f2120caa384faa3c7061ca7e5155955606cc6e5807483830d7c0d9944d2abe070439485db0bba441ea298d411b7200cc017915483835134aaf835f0366070472b91e30c8e4e2c75583891fba1caca0c84ef220e1c229c5d55f2d9e002c009801100664c128f1c35f289a070472b955f2716478c0d991e11fba1cacafc84ef157a1c229c5d55f06be06ccb67800b002651ba0e0d44d2abe1e640d996490382191c3a28eab07123f7439594190e124e2c732825f05693aae31d8637047e1c220e0c1c1071e0ccc24184fa838311aca26835f2c921b14aaf91e103663f741b7872b2bf21c247558e652716033427c82b5083e0702b24d55f06be06ccb678cb528de191c98280332a1b3a3c37c8010a60b4c144b9546f871e25cc37c96872d12370c65093db0a3646d2a26c35f03665434a3785db0bba1764b1c853b289a11a46b8945300664682b1cc1b30bb217742ed8729155613eca139453006636848d0546fa8be51bab14c6d514053d0e7a18a22a8df06cc555946f2c72191c39584831fba58a4a0cc639030a04fca0c927eac7306cca378aab0e56120c1c78fdd2bf258a63848e65238157e631f8973027e5062ab8caab09f6509c019802f1b420f0a15cc53b252e2a3429e8a6303ae0ae2a86cdeb036551be9a586bd07c61daca3784fe9bd70a346f554538bba176c2de830f11d623f400d88a111621b54a9643918c7630e431b435f836619042e8835f0f32557c1c894fd28a6061ca08439183660d7c3cc94532abe19042e88391230201dcb678708a8a706cc583c4cf160d4f562e8838f28a62b521afc1b30c8217441af807900f653f4aad950d07164a6c21e93d528be4684555836528224a5c70e53d58ba25abc0bd93d4aa1b1744a2f950caab7110c21f8636aa1b2aac27d848323ae5922a7ec639088e18ea1afc1b306be575432085d128be0edc0668b650c161daca5ac365252d0d7e0d98641296a57541af54b583661744a2fd4b515190d7e2e88aab076e03345b2860d0c160d7c9f59453a3ae18ea1dbc4ff121a1034a2f41b383661ed42b783b705e2079a99ec4431566140c06a943d2c714ac617a82f32b29123e1468d1883671ed40d9848ea1a7434c13443738b8e19aa0d9d4530f6a06cc2658e0105165b3448b8b7305c20bb499e92b10e064edc1b994fd2a1a28d451689d3147654fc66e941f11e154361458ef3125a2d7c9f0874f057e1414133942523ae)))) (q (q (ReplayFast.packedGroup 6 0x17442bb87011ffe0e3c7cd4fffadba0d84b0489f5146e287c51e8d1f0d2e3ffab04d6dd2db61cbc4858b5f0e9e1a4cb048610adbb4edcb6e89f5143e42bc51e56dd8e5e242c5af874f2db7288469089f6adb31a54818d0310e5d52462b792ff122e2d642e884d529215b5e2bb8579011d563e051950894b7176c52d8012a6b30bcca9052ffab1e11f467f857725fe245c32f96d727ee0144b3c913926b24f5ab6bc5790aee565448b856f08fa0bcc95287ed2dab14dc3ce52ffa5fe563a159c5db0565563e6008a9b05e21bfcac795949ae34edc4fa8a1f1ae228f2b69cc2319415b362b789170ba2582430756bb82fe4c9297fc5790aee5654380818925fe18e2b4ec9170ade568a4bdc4d52b5d245e4bd89172b9b13243238bdaaad315dc2bc9532aa13504c1688205057553ee1998982a9c3164c2c7811d1f8d508e2ed872aa5ff18f42ed92fe92f7245c23e8a99051625ea683c2f700b125ee23e891719fe11f448b9159229e25ec7f994f31a0e129ca1184fa9a0f1d247ea956892f7245c8ac803d229e25ec68394238aee15e4a7087450f0253e4a1154e18af215dc2aa86490e763e646e195872d1217ac9ed4f9985ee4a92683c47d122e4d8c9618d071eb654944a094fb2d5925eeb4e897a9eb7060412a4d07922e1cecacc878920361e124bdc91708fa1d244bd8d0729f64d8cb564d079f6618a413c49179f321e4c23e8f5b259e245c7f78d06a56328649ad89071391245e26489170c9a0d9c8d181b725613d6e23e950916820a2ca84847d1f323d6cae68fee9eb711f4a848fef1f3211f43c78f5b2d761d24b66857f29c2261cb5656cd88fa51942538cb4ad771964ae681529eb70bc479f857f227e3d6aa84cf990f1e11f4683950915660a2c39585d52d5a028c135826902ca1804a9282dead3316f42e38fb3114d54267cc878f08fa0bc4a8480d52abe54849978dacaa130bc4a8455cd8aee15e4b4c4d0788fa0a2c3958d0715d60504018833b237205f4198952527ae53ecae684faa7af15dc2bc8012a6bb11f42bb86fb07d24d7428185df26bd00be0078013005d3dae22d88b711e23dac2cc93d718395abe1708e0aad1b174c91e4235ad7630e411a52b188fa13247db8367247a14d46338469077d3e667cc92b12d1a3334146874502a615dc2bc969181122baab46d1e11f31572e6af8596a8b716fc53352b188fa3fbc7cc4be186fe116c5f051e19e7e516c8f0913f2b29478679f945b256247843c252b18df64ac27cccf990aee1e2417895caac570a3cad555cb9f3215dcae54f99ac561c1c3c287870af23e62b3cc4cd00a158aeb1590aaac7f4244ad7562b80ee0904938560789925a42accc57717812bf63268afcaad31b140284d4f9a9e20aa8c7c6f9231d54f637b8aa6aa670e3c1c8552d830232fa3a1c7950e85543e36a91b513e55436aad8333072152de3248181051a48dc31d8ac304f5513624183eb1cd150663a285a10e914f36349860b276d4d4e86685a10e894a2637c8690981f140c27d80fb2c7d006e0e0801b0af20bd406981e7056e0b4ca26423b85ea3b1a00dc1c1036608ec1c6801b181e15dcaca923585164b7a1c6c2f11b95006e0e082f103660e3400d85772b2a4b7c39e92a4871b07040d9838d0aee565438080730312176c31c51e18aee565285ac9d113ee17ac5104999803200441c78701133130f64e189e90bd627fa187c70100e60e244c1401b8366191c320823b181e07046008c3d0bb61894187801b00ea22844588d45069e3284238959919e930f611d8c0f036607046008c3d0026370c047968727b65a2436886f520eb22fc7eec5c12a5930f60e081b30dfe4ec403a8a5b1a8a3502607c1b30382300400a848501aa2aac00785030dfe0fa41ed8d451879300617992348b3f4d6c18942a7854e27f21c6c23b038206cc15c85bd0e52176c2ec85d1061e23f40198031005e006c039807527b618f4368952d116255c460083c3082a11a215cd4370566514c91a801285671bfc1c68636847707040f381b30ade1e4c5e092b0838306cc0e082b30bba176411d80d302263b1a11dc1b3056613bc0e082b920ea0ae40d982b30ba217642ee85db038208ec03d844900ea18f406a942511d6060413895690e8a1e643af91e0857306cc15985d90bba176c0e0856d05720e3c11dc23b011657e431e423b847649fc31e8073046e2f6211dd51904762f6403942b983660704159859f057217442ec85dd0bb6132c3a48c0f006647bc78891a30791303e1e383bf005e303c8f74ec780ee23aa6a5cd4b0ee135c622d8d0897d71114224863685670acc0e081b30e56120c27a8beb1ae201dc08982bd061604fc38490b49ae300440ec82bd28a6090432393cc97d71cac2428483036658ac7ee48ebaa7a0af22cfc59f0b4a1d0a2cdca09147628b481489f8897b08dc11d86388573166c2ce8742856707040d993d90e56061c9d841c183660ae42ec85d103824d4c9db85dd0bb61ca425e82b3061e01cc03888ff11d622843848beb24fe4f9c32488f119ba561a25ec1c126a606cc15c85dd0bb61ca403a80d52abe2aac2818443087e12f4277c62915d512f631e82710e8a169c3a4435faa6616e215ccec706be00640d981c1057235c49a994b70c824a2436284ef097a46c4566828b09fe099c13481590e0912f61ed84bc89df) (ReplayFast.packedGroup 6 0x90e98791c0816702cc29688af11fa39c40a98a9d0486245c23e8d71237a23f40598e71122e2a7445783b5147a27d451889e31452348435386d127922abc6024d718166090c47e847d0a5a298448b8a9d076a59da690c917153a11f412180b30a5a298447e83b5287102ce48b8a9d1ce222bc47e8153048611f469080771ae2174c8de853924fa42840ad860d02c2062c05951bd996a13ec27e83e3018e034403090a102b623da6b8c917153a27d450f845b11fa28a46b885050a6e28f4353944b1a1135c647e8d709a4339c48de88af122e2a7473888fd02a6090c7ba86fd1a4250e2738ca9d11fa090c48b92d91e7e4d747388f279ff23dd254eca9d08fa2d041214bef81a6565254ec47d04862a7429688fd196a2d0c5f780d11bdf15fc0384d5d93aa30144ee4bef91fa2a7423e852d1aba2fbc1214d5d953a090c296847d14c224da607cf2708fa01ec1f48c0f00ea1a34051849b29192fbe65a94652bc12a7648b824311fa2a74457815327a237bc8de8bef1aba23f4121891708fa222c2bf89870e5601c434080d10a0535760a996891b86067c1bf845b0e5e242c4888b5f17e20e8419f95e10a0a49f43a78d5d2913174cb684bef922e090c47e8a9d115e054c9e88a330e5e24445f7944b8da2222a9e8c47d0a6e59b465a94650fd94d7637d83e915a24d729b9cc0514312fbe5578a2113ee0dfc4158c0508b616f45f78a2aa37b23f412188af08fa29841f48c0f0a6a554a54ec24311fa4b647388def153a1becae34a9d922e090c47e92d91ce21e7454e4e718a6e1afc9b94def922e22bc47e82431e7e054c37e80771116348623e85372c9a32d4a3283692c7a3cf24bdc5c92cf524de79f959491fb245c2b788af0aaa090c47e89f5164a287c518837f08b624dc1d0833f12f631a63ce8ccc98af3e3c4a69222926f116c5f888bb18ad23f648b856f0af215dc2aa824311fa1e7469089371bde1414b6d872f12162d7c6344def8ade245c23e87ed11fa1cbc4858bad067e22bc12185770af2245c2b7879d08fa37bc5a094a29bdf33341214d21922e15bc2bc85770aaa090c457847d1e7e370cb44819f06fe116c3978d21122214145f88e7098d334848654937999a5a2247ec24308fa14dc47e932d0ec61d9c53180f9020214047f990f891fb090c18685370ade245c47e83e309aa56bc7ea89370ba63e5430181011ffd23f629b84d529fd0c363be87810a6e11f4395934b0d0e1af434691bd0a01090e23e8243061a14b427d83cb076a22bc48b88fd13ea28dc5188a3d0b8e1b4c34b8c691ccd23f623e8243061a0ed42c388af0912135c6f793d1289628bc4b189af13e631b4142872f123a47fc488891511fa1ab455787bb0e56149c2de907f0e1e20aaa25d3d12ada4d66162869720d937be23e8243061a14b45a184fb01a62a6c17894ba861b22bc48b830d1bde0c34457891726b14e1e23e853709f613f406691dd05e247029acc9f5146228dc50f845b0a6e11f41bf8e6711ae21bc738c3a117770cfc3f6430d915e2eec18685371ce132be6968cae9ce31414738407f82ca01fa5ddc917061a14dc3ce82f104861e220adc5d702b61832186c47d048613ec48b8bbb061a523c4454bbb922e2eecad194f309aa3f527ffcb6500c21dac108860c9777090c48b8fff08fa13f427d88af1556033406991dd17760abc395876b099a1fb25ddd547056a4a5c1ed819f2d1200445dd51dd85622afc3b54fff922e11f412184fb00f623243f64ab18e5e2ac46ff4c5d802207649dd82b48487245c2b788af18ba141429b82431bde39c639788fd921624445af8aaf2925090e62e84eb24fa15dc12193bb2a3d090e45785770726090c62e84e9107614dc2b7857911fa4d640074c5d922e15bc23e8c5d1ffd23f645f88fd1162229c56088fe9bdf28dc51e86972c113176121856f115e245c23e8ab32b460cfc788836123de22fc47e88b118ba229a121c56f0aaa245cab482430ade15e445789172d3a0cfc9978c3f11aa4e1a61fcdef1d825914738430d922e568a121c9170ade1554ab48917115e30fc2b78b592c4e5a7419f83310bc6076415a82bf04860c34a2590938e5e09664858b5f27c1090e48b88af187e2d64b13969d0662178c0ec82b50282477402f85790aee424c3be824329120962b13c5790aee4f5c00885e2987f15e42bb8c3f05e64eec592819f001e2eecb445387a76e5824397890b12222eb45579386ac1f399c513560993ea28dc50f8c33146122be7d288aeabd30be404555e78dea1e1448b96d4996f1744aad88c90c16589c65b549199ba273a9f8c78d05ee060493f843f0c7935c648b847d2bcd26662ed85dd00e122be23e8cff122e22bc28285370a5a4edc4cc86d11ae21cbc485891116be365c3a78a2118b627da4ccc917133222bc29b960ea5ff1c0444548af922e266497f847d09f60f2c7f993f1076a4edca4886d12bd2242c3978a37145228f44f188af136157a69db8b5f11ba58249f08c6d158e57a2b04ca39136228aaa48d6030f190ed63c883b4a7e311f44cc84fb1fe6245c3f64999922e15bc2aa899929224fc4ab4c5050a6e5b72a48c5d12d9a0d84ab453f1922e15bc97f847d1fff5a74a7993f09333245c2b785770af226642aa94910a0a14dcb6e85d11ffe5824592800f2da5582648b85550ade524428285372dba)) (q (ReplayFast.packedGroup 6 0x73e01880b326ba3fa47fc8d70835f245c37e888a81af05fc018847d14c232d427e95251b5a035c5f78def2bc1035e03b8f3f01ad05fe01885770af205fc0d781cf24fa14d42748469076a229c9eb80890022003c019893f03a1229e01884e9076a49f42bb86fd294e251401582130bb2177c6338d2d03a10ed693e85390ba6461c8508f190dfa48fa0e7c1af02fe00c423e81cf2a4a36b487b947f07d60f8c6d08e7900c258bc0e8c5790aee00c405989171a4205dc5928ca10e5e242c5af961882ef01cc0e885e102ed0c3632892c0839f00c4059847d0bb21bd4b6b81cf1b5a15fc4b641cf802e0fac1da41af8af215dc49b803082ff00c423e853721f205fca3f83e32a4a298c9d2417f861a5772018c0b308fa00c4296856f098a2d0c27d817f119201e4231949482ff00c4aa880b2806302cc48b847d006206bc47e8a3702fe0cfc1b38363114e28a446a81cf14621a5451e86d31a062a1c28288c3240e13ea47ec0b302fe0d9c01881af114e0d8c0e7833f11fa23549db847d09f60f2c397890b175a23742f68a271ce62892453c0b306ce0d8c0e7891708fa222ca47872b09f614e456241cfa9e614dc0e7417f835e00c448b847d2a4a229c0bf888b0e562b1452e90b12c6a14d4734833b2ca92b1648b888b08fa4bfc37f85db0c623a0413e810f267d05fe059847d02fe054ca92847d15662b1493e853502ca5b4430985d5005632ba562c47d09fa090caf0417f82fe190c2e88ab31ce225e4a1b4a5d922e229c0d780312bc2580cb1a879d0f15229e0d7803108fa14dc27e964d048611f429b8dad2c9a2664395462591161bfc7ba82f925dd095e21f83331d01090eb1a810f0f19085e02e83df00e2035a0d8c0b306ce49f429a816505a223dc7328d252826317400984a92b6506be01881af01660d9ca9281b11ee506de0ae9198836314dc5b287d0835f245c0d78a3714521a5450f896708fa353401880b3072e122426b9387147a2b1451886d327ce234447887170e2a114c61f85050a4213ec1e58243150607dcaeb41af88fa353401880b3035e0d641b18da7276e06c493e84ad2a12504c06a814702b2329c45041b181660d8c1ac891708fa3e7c27d41af8166369c36288a724fa14d447b81af0c4a0354ac741af85a239940e981590022085c8d9941304ae06bc25481b1036d1896453927d05a2399447b8505122e369c018862501662d4c52e8075066e222c21e95a91a41399617995be914f369c48b80310c4a11f427d84fd01a61cbc48588dd114e017c1688e652a8e3e7eb2a888a9ccb399488b48a788fa13f427d83cb21ee36b49db89170e0a0f6c45393bb25dd229eab593ad1ce6229a6d3c031270d1896059891708fa300439585dd0bb63e7c445960b0dfe18949ed8ca11b4e55c27cfc47d0a6e1f4427d8dad0822569a7b9d12101660d9c48b847d11160bc4395933d0e0e557ca244d71802656ca692c47d287a1caa61fc5c11ae6340c49188e115ae2b1a562c917147a11f4600888b0da21bfc7ba80d309fa140c28283cb1ae62b1456348f785ea034c847472785e24bba275c1bf0cdd090e3348ac527c100c648b847d0aaa00c41218a37143e13ac282927d0a6e059451e86970e5649e469682bf023e3dcc3aa44eb81660d9c48b847d1b5a49e43954243806211f412185050a6e13ac39595df0baa175ca734243816600c41b3847d1b5a090c393872b0bae175447f889b26b222fa393c031048615e42bb89170f3a56541799272848702cc1b38dad265a594c3c0955c82ff190c65b4031922e00c451b8a290b8205fc19f8d2502fe3c44059836306b20cfc48b8031146e28a434a8b25265e30fc4f194f3039e28f46b8943e839f4e9460486c882ff245c0188b25043228a450f8a3712ce15540bf850524fa14dc0f58a3d185224946ba94e082ff02cc0188917146e28a434a8b2508fa36b425790f702fe28c40e789e328fe0f2c6d08e791ce6348447089230486290c51e4243922e2c943938c36839f245c51b8a310da636b4a928a290d2a170459289b309ae0bcc1218a3d0d8a43b44788715089a073c15e82b509ee0e1e20f91b0839f073c0ec8061070e23da121c917164a0bcc121417f8e0205fc93d8f9e9a4b141429b8d24987f28a42bc857723de033447b806118ba0afc94b8211147a4f4ca074c0785ee09f256bc87d15ae43aa47ec505180e306a018c91700621df461b85790f0615dc47e4c07a76e2eb45af874f273500c60188537276e14142aa872f12162d7c3a7952296a74f6c6d28ca0877322bc60343b5915e39c2018c5790aee1554059839708fa12241da803127ae370c007801124924f6c45f822f0d2a1704397890b1212244c5d688dd107e35d42f6833f1f960c3c1a9885710be43dca3f83cb0ce219a473981c70dae29e45a940318af215dc0598917006236b40518363265e032c03083b918134e9484a9274806315e42bb891700620ee617b88fc80630ed42bc80b328e600c41ac932f07720ebc0398c09187d00c623e8c370f020ed487b947f04fa1cac0c1833b006139e61998e78861f100c1fe858e82ff192c0bf830f0bba18e296cc2f725d546f651c85c1145539c61c4833c9ae31e747cc4d218cae2a7601d83c2876b15e42bb83b52b2923f63ce9272915f176c2ee8072876b0ed41798917292d0ed63e882f30d8a) (q (ReplayFast.packedGroup 6 0x3c6e18013002249249ed847116ea2cfc42188bf113e48848bf827d1d4e094c757814906920b8486f8a7a987f1a6c127871696a7094c17082e305261e3418d86d1023a2d4a15cc5d1001e004404782b90da2190c61f4da78aba3f0a6cfc735122a1eec910911512162eb434a918319065624484883f1222365c59a847121b2367c54286d91e92295a6cfc6952db2454c38b4d7197de2782695c125164a2a6c17886ff2b2a034c6e588ea9a4b4364b3a4caf801e303a634c0992245318e2ee817b29f931761a7801c987f17447ba8dc300265a24a99872f08b619144888d9f2b0d308e4fa834f1451297e4fe8a5f1431303eb438dc300260044b44907527b519ee33d8fc0980f275c4ed89dd1a8e27525f7c9d5205227725ecd3b309f92af65ba8abd14ad2f2603b807b2c860bdc93844998fb6295c42e8499296238625d7cfad2a0d2d4e66e8d9d0d363f1a5a1cfc71b392c9617b812500ee01ec9389642958b368498f4abda1b22a1eac48aa1150a0b04189457785822a121b8c5d1254d04961b885770af20494b4843c18c8217441c843718af215dc0928dc300625a1c2aa837119425654b4d924886e304942bb85791b862c941b883c0928b1344b6043c18aaa00c42bb85792d0e067c3978909107e3f0caca92490022003c9eb8a8727b6251445f85d3078125160cf872f12222abc008800f10860224b4c894526662272543c0310aee15e4b43801127ae003c42180890aaa2a1c45f92430f0209f2543c5bf01125a8444ecb3f2b0d21fe36f91f886e304942bb857906e2370a27bc00f0022308a1b8cb250af215dc1b8877d0f0649ca1b8d3d70af215dc0078011011200cc49f88bf2b2a49240189687108608bc2aa96d70b7a174413e827927b61cbc170827f244245fc4898915250a0d441a48d750f76096c8bc911514f508f615f9320824b13dc0928031036608f458c85d90dfa062431c873d25bd0cc62ec8649231d08f601881b30bb21bf42bc8577047a08e4a29893f0d22191c781412589ee31a427b80311a0e21fc2e985e10bbe01cc66683710aee15e496c865709a2049401d889d1cf60cc433a8a630eba032c04f810694f31adcaaa8f3c90ff13dc666837105ee1bf4abd827d1f6620940c1887e94db290c4eb4a5dab8a36ca4b6c7a10596310249bc9db1442432c521825b1b46148caa748fd858a242c4848b9f16be20d441f8de114861a943518c41126e214c261825b11f924de5ce872514f2071c78e48fd87022a02446c17d18951f2e5d7873489ef00c427b9235036513de6838031111a02ac17984f70af223f439587cb24f123f65188031140a28dc2e380ab05e623f45af8bad143e28a434a92650bde28f40a38936911b341c01885790aee15544b68a030e5e258c4d78a1d145e24444848913122a2dbc557883f1aea1eec7e1917907060e0417b96170e5609dc13e92d90b7a09fc0b489cd2d0658544468f9d2cdd25b6683855512da11c43978909107e24543dd89131aea24445578b6f04320bdc13b827d25b209fc0b48a832842272c8bc8cfb023e094c0cd85191a0252e40fd89b4928b11c4397890b166a2dd44a247cb81aa2f645bb879d0f9525b6683803114021cbc4888aaf150605a460349459eee214a49bc2f309ee00c45bb91231a56540a48fc72f12222abc6cb890b175a27f45018a0113fe1a549108c6b0da62a0c7708cdd0e2e3a3442e82512bf5245e1bd93f491fb23445488a82914f29b422e44f789ea2af49f2433186620dba274c9e91cce28021daca1b13fa542c4f64257ad7e27f20e8ccad13f906be54282e31151069e897803a82ff0604941417784ae140a06bc1e314c902ce17b94508063035c2b780b3168613140188091208500c6018847d01ae15bc29684fb07c602cc8098b43196a496c6f795832765035e01880b308fa035c1b3836302ee069c051817f09d207440d790a7001e398c37d8c0f24f906be05980d706c6069c018817702fe06ba0e8c8fd0d9d05fe00a847d0a6e52640bf41a781ae05dc27b803101660d641b188a7034e0ed41b3833f122e11f46f781d089ef00c4059835906c6229c0d3836708fa01dc79f86fd00e65214367821504264e5c13684ad09f905de05980d706c600c423e85770af205dc051800f0dfa025c27b80cb00c23a4c47ec215042634b20bfc0a30a6e4e9484a81252d2a298a0bbc5790aee02cc06b836306b20d9c19f8031122e05dc453817f29522c920bfc0310166035c1ac847d02fd229e23e8537274a15fc43f44e99e7e13a21dac0b306c60d9c018847d2bce38342ec86f514c24f3c1da43b98dfa590a1dac08b28a6411431f43b198c6276a0e8c01127f9069e23e935d03a105fe2bf807282ef15e42bb85d90dea25ccb6b896d07620ee206bc0310166245c0bf80d724fa14d4af38177002e028c0d38153291206c41da88a70df6303a453c469072a34821dac0a3294106c60159274834f11f4b394177816600c40bf80d72bce14dc29a927d0a0a245c23e81b102a60744a44846902ee0ed445383bf0952069a453cc670e55069ea44891f07863484038815f0bc2075413581a70289073e5158bc9146505de03b944d072a05dc69041b18a6e14d401889171e7e4d747fc81cf0362067c9ed8f75194212a42df9331028e504a274d35d1ff2003a1dacb531ee9074603c83e91cd1) (ReplayFast.packedGroup 6 0x13b42bf49379f6601c2450c8a10a0613fc242965f00e122c6592946c8d031ca42f086810cf65264b008a8c89db13b49d248a1818e5204531868e872b049459288fd02a600c43c68b0b272a0be41ca800f033e1cbc4888bf1126e22c46e1800f2d0e00bc4508ac521de5a2249bce690e521a44487924491fb383437a85d905f2023a458c5d32d1d189603f8b25024a1894393c2f1227e5b3caca462580fe2c9409282f1227e390c9a59595151a0f8c06984fe89ef004c27b40d1876e13fc4868603082223ac78382bc80ff01fc092803101a2189439380aa8c4b0494592807f0c4a0346068872e835f0be4986800f2d5903460d78abd1162049447e815300fe00c4485891116be2abc54a95e501a2188c2828f191115188e5af8ff081a32cd45ba8b5f08e22c94092803101a2398428d901f0b8e268c6e182f9126e1e341c086d11522188a068c03116be57945928125219606b439485d50bae3a04ab080d12ba52af609284d7164a01fc0d788fd11622af44f24c638e56183c0ae93b097b30a2493694550e522f6255eca391466171c238896b136e222c383872f0da6108448589111212245446e8aaf0f764e8c035880091fb06bc03f8b25024a2af447e4c4d8bba24e255ec79d17821e2498682f909ee146c6e148fd80fe049447e491f8f1a0be463193f127d123f63ce888b178251f20d7c07f116200c426b894f133627f45038a0313ae247c50093a11b32147c2908285058a1cd448e88fd0d4a06bc8c5491f80622c94092879d03d32f040f48788916301fc092872690e7034c17a82b684af41ec38a407f80fe00c4592825710e602aa0f4c2f92d0d01fe01882571b4e37bc26b8125164a054c45884211ce207a439789150f7624446cb891f135e2784626807f1dc21e341708285157a34944e68cdd1f564c82692c20d05123c7255ec6df0e5e24543dd89111b2e2af44b883f308b2426484a9446989b00c409282571b4e054c6f78b251162108426b8e7103d2247c3978911155e23545138c4d05c20a14397847112162cd475389af16ea24543dd90d915424e32626c78d189a09f248fc4d708421cbc4858b3516ea24543dd8911155e365c46e890908e204940a985c70da62a0c8178b3900d605a4400956d123e08347708e930f1a26fcb2d82e105064ccc34c8d24923f277434a8b3f2cb52006413825b1d8a20020f4c4d70062095c6d38def024a2c940a988b1084239c4501891f041a3b843c682e11e0609fc14189c303d23c760b18e932cd13c0e10686d30062253c39c8911122a365c55787bb167213a474989c304a636749998945a1be3f1a400c25b152e001c400887b18b2071414c89449dc308340188f19151a14f429d875f02ca54d413680911e8139c64fe895713b628744c084710e5e171c4858911122a214c46e8aaf0f76096c541806b152e001c400887b18b2071414c829d128b4c840b948b18e0e1e3417c9395261a003c0178033117e29bc4a288b09bdf04945928a1b1ce237ba749c1631c9231c2738c4210062280451789df1356257c0a984d70e5e242c4888915166a365c3dd8e711d263b84781807f1e321e3417090d90cb62a8486a407f841a1414546875b00fe386278cc4432c0a13ea781c6d10db21e341708abc9dc3083413f8283235e272c968926d03d2058ca1e900f04d52af648a87bb12162cd455e4e9387e6146422c8699212a32b46e080992a26272a738c8dd175a28bc23889ab12be2894b358c6b04b60d2400387a710f65a5c36c87c69bdf1c1cb20819e9b4f00c4592887385e20b548e08b77019a035413e8873027e367e10281e29a570e0c6d34b3984a21a6c38b465ba05e2dd438b871521b62a8215cc2f50f19095e6958257146e0ae40188a0513c6287c4d98967024a2c945148bbf139e2ce47ba84210dfe498c5a982810cb52d4e34a86d9038a3374a058ace8cb7094c238889f14ae2d4c424884b1b9a3abc5428f090cb52d4e86f8a869673094c34a82f90f1a1b4466e88f111f623743dd8acf18320a54483489f9d4e2ce4641465b813632b212bc257057317447d98d2b024a2c9467f84830cb64ec403882b88cb71744018818702ba0514a7481e4893306049924257850a00c46958125164a1cd44888d9704ae227c17c878d0da2367c6f784990cb6287497d8e788cb7196c17c92fb1ce1196e6b58a1889331cd417c878d0da224543dd89111b2e242c59a82e30932258c50e8a2725f627348d5919f0d563f1c08e90d70cb5126639a89090f1a1b4448588dd1d264bec39a89111b2e40bc17189150f76244c6ba890b11ba2cd45ba8ee11392367461f911b16a6114c7e3928522f2173424c4ee18b8259745674e93943211c42e08acf053a209a6f7c7351222365c48588dd133627f450189ff1bde45fc17189b12db23c54190845308b657226cfc9e113ba1a5497d965a84af00c469581250dfe1e341708d9f1bde095c5df8e711cf3293c4e64e719ad6293c4e44d6b8e6a242c59a89150f7643645ba9589175a1704910917f19064a1488a8d6a84af1cd448a87bb2b12242c59a8bad143a095c50c90d91cc648848bf8c832b8a271a731c181261137be39a89150f7624446cb894f13fa280c4ff8695244244545df89c304a6467c6e090df0db23f1a6cfc9d713b627846cf89dc913f1cd448a87bb12162cd448896870112))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x34412b866d0f0a2f242828c1f1fe12f2621e844300f200bc2b793932bd616da12bc0d1024a095c03f88be842f00bc2b780130022085a12bc1250cda00c40688b25005e15bc3c4939504ae09fc0d74b2581a22c925c8c02f0ade55ba592c02f0ade21ce178878881a300bc018866d024a15bc2c3876d09ae03444398a0312c626bc4f08c6d21262c940a98a2f0e5e242c4888909122a2d7c6cb883f0f762dc46d1835f11623e3c2828a850fc2220c5c88079084215ac22e8bc9139a46acb579320979300bc2b78bd897231c1c98d88bf8026003c00888be964b0a144f08963135e00c45018c6d0e961cd448e91ff1216244448a93b70d4e1ab45af8b6f0f76368c45887c90ffe1fe42e8861519fe2efc7d98483139a22fc129932102520b8c0a88f5c849309243d048738cda0344439490d80f217443958fb327620574566939890e70a1401882578d2e247439a91ff059a0b1448589111212275c4a38993273e2d7c6cb883f06be310412b86d7064f154467b871484af2a843d086d9208d0346017866d0e9615bc068887304ae28bc3978911155e243413f82831b9e0bc454d89cd02d205e4aaf86d123f24ec403a8327144d24360188a03005e1cbc484883f1222365c4858b5f135e258c210874b0ade161c3b684d71b4647fc1af8c41150a1f8444182f11536557c368890d0d264edca1e856b13e611748d58651189d15ae2b5950a921b1cbc4858b5f1b4624446cb8b350cb50d7e35690f0864f1754395425784ae09fc8ac42578cda1a5c018802f0b0e0344210887304ae135c39a91ff123a242c15f82cd166a2d7c46e8b751ae6148c1af86d10efe0ad40df832684af253c50086970da629bc397890b12222d7c6cb825690e7034437f835f805e15bc54d42b9a0f63702068c02f024a15bc068870705725652068c1250cda56543a5802f0ade0bd4aaf899901a62aa439582bd11d60afc1af813f01a2373c9db827f1239200671b82bf10e519b6336890d100200bc2b7959928fa1e12486c02f0ade2434ac98b25024a565452dc02f0ade1e24298967108864e4c1578cc6921b2c940178531024a15bcacc8a5b001e331c76084ff156a2432592c02f0ade1e24298810f276a2ad49434a5bab320494b53466d805e1e443368801947228cc36985c712d626dc0188a0709ae1cbc238879f12162444484891507060e0446e8aaf0f76187452d880113c9296e51c8a330da6171c3978911155e43a2336c1250cda00bc3c88a5b0da21dfc37f8ca125f6274414187371222365c66e8693276e17443958483090a01c40ae95c096171cacb1c8ad382ba183255ec147179d296e017856f0062281c4f28a3926361e3465082e111ee28ac6b5827f05060c144e848f7805e15bc3c682e1263600c42e8849913a20a0c39b89150f764c8415f872b090a4ec4566815d2a8a4e62336c125005e1e4451c856f05e22a6caaf86d10dfe328406988f713320af42dc81bf01a213fc52393b7237a0f2c48588dd0cd924de017856f0f22034465b835f0a0522869db8a2b186a27da312c2f70f1115e638087848567172c53d4125805e15bc5e4407f8af22e42017c031024a2c9403f81b3005e1bd43128ed911fa00c40d9838b05651896018807f00362c9409281b3005e1894047c5d91c1a23f417c83e91cb25844a9e402f806201fc0d9802f0c821744592808f1f66460437f8a5b126e0be44504a95929a1d5252dc5d10c82050c56983c0811f00bc03f808f056700c40d985d10c820acca7e8ad51f66475a047c03100fe06cc01785d10c822c940478937090612149ea4937806201fc0d98625005e190465b85d1024a13ec2818e392d86031c8f68060811f004ca99402f805e04940478b90923f192463248a19b9658e20bbcd972a39023e047877f02ed154e199838e82ef2dcc03f408f805e0494b20402f811e00bc03f8031003606cc592812517821e1400980110da2085c65787290c8e514a047c02f0c4a01fc01881b3164a04943bf808f0c8e050c93f872902fe35046dc938a811f00c403f8b25005e1dfc0d981770e52120c242808f00ea061c9c894fc82ef00c403f81b3164a18940928d4114b636e400d802f0efe05dc66588a1042e112c03a83db09e2474c2a94217801e3a0410b8e68914300c400d84fd09f64ecc10b94eb006206cc324891e842f003c10b83ee82ef00c403f801b0c4a06cc59281251a82296c1c78177087e4ecc73484fb002a38e49348976805f01fc018801b03662c94092878d0da21bfc5698caf001e004c008802f0c8e50dc56288a08c4b049403f878f0f120be4312803100fe06cc0928d450dea1b443c78bc100362c940078089002200bc1e08c0f0c8e2b1431d88a18e5239a2312c03100fe04943c787890366351417c8ad289db034c7404395940e36944ff407f964a0494018807f0c4a0e5405586f5114213b444548a180fe18940928031072a02ac59288fc872b01fc092839511421bec44548b19f1e35548d248a1824a2c9403f8031072a18949778b0b272a0be49dc4681983e566a1cac125164a01fc31284ed072919ee1a4966e89db1bec1f4878500f213b4394867b14c2140c346875f2766126c13644ed87d21bec03c88070d223ecc546849b27310e5603f8625072a13b43bf924289db01fc0928625072a1e2441288b10d0222841f18677126e) (ReplayFast.packedGroup 6 0x19ec14090952362285c74a8a4113ce142c2c988c10f7607347c3467b8cf6549430187e1898e1c9e3cc87448cf75494052805d2122425439f82688cdb161c74a87bc8af311cc50b456f8f2a1d943b183c18a8a4252175cb99259e132c0d98a09144632ac50b421784d246cc052821300c107a62e8864129fa0dc20f3c77d2c3906be2e990a10c2205940ae924f081e01820d3d63125f9023e211866880ff282469b8a2c8063308c502402f811e00bc2b787930f0a1b4401881b32b3215e400d93c11746079c03f947d03d222fc10b8c3924922b0c34b87290c760f04a5b864701a3290c7018921139a27244e08dd12051023e017856f0062034433081a712ce28140d786fb07d21c9cb38878d13c6338451e82e1058a1f8423889211236374458a808f1462054c41e8a29154e16fc3538d15171e1ca42f6882d025e483c28183490b7202ec3d681eb055220747e2408f81a206bc393802f0df659c42b7807b011d06be0d381af005e15bc06887850f121bf4b0641af834e00bc3c881af13c628f40188a0501a215bca1c887907721b440a98f750cda5894175466d94620b144d98967145216fc3538d1527921d445528aaf12422e3c30d91c91e4915ae080961e835f069c0688f3f1e4d069e068802f0ade069c66980d1034e06ba159c1650c1906be92191e10ad600bc2b78cdf02a600c426b8ccd00fe0acc3c496870022067c33684710e4606bc13f88fc8ad700bc2b79486834f03442b5867b034e1cbc4858b5f0fc3290c5b886930a0a396c3948a60834f201c068856b0e4e00bc2b787910cf61f840a9872f12162eb4018872713ae00bc03c856f0df633841f48791107a38bc55389dd15c21ca46c9814709f6140c4ea93b3034e4202403c0d10ad61c9c017856f0f2219ec3f081530df633841f4883d154e28943948e251b491f8603d8727005e15bc37d808f8bb2023c40385b9121919ee1428031005e1e44393856f227e1f84519872f122a1eec4888aaf12162cd40a98a0705c2436441e8a2b0b7e19ea41ec727005e1bec1f480790ba62d0472d880718c6121430485b9273119ee017879112d626dc0188a070ade1c9c67083e90df610845158aa70e5213ec28285b9169e07ac1a8867a8fc31c9c37d807b005e15bc47b808e8e4f0fa437d802f0ade2b449d892d70a0656849af456b805e15bc06883b90f221c9c43c81530062135c159856b0fc220f433687230e4a23f413f828320f22276044889c91fb0b14398890b1222242448a8b5f155e20fc3dd8f8f06be368cae7950517f22bec40f466d850a20f41628731121624543dd95cf16be2cd42388b750cda22c241ec02f0ade0ee40189687050a00c4398890b16be290c34986a705d627fa3f0c02f0ade0ee443c8153033e291c4858b5f14861a4c3538a2505d7174c175456b805e15bc3c88727077221e40a98a3319421cbc98d8911155e15ac2de85bf14565894175456b805e4c6c36882f915250bae5a08483090a51ac30642b3877221e42c389d7128e264c4f2939f13be4924175931b0e5e1b4448589111212245459a8b5f1b2e2abc41f87bb10c60a1486c82b30e460d7c57d882b150a2a8444193f285671cbc4888aaf00d6365c43189150f76242c59a90d90e5e242c5af8993128e0d7c1598a5085d7264c4a3876d05c21e34368872f1222365c4318909107e242c5af835f1b463104542883d0fc2220c1758067049615ac9f948799c1a0bdc47e4727805e15bc79f87268cdb4fe442946238f8a2772092d0db08b903460688a370cda04943118a3d0d2e00c4acc8a310da6108450289b312ce00bc2b784d708e221cc3c289e31722290c5e4825b1242248c28285b91ba2373468d8d9711c2399c66e8e73139e2f64144815f15b233f41354623ab3200bc2b78a5b2b2504960688a37005e1e4451e86970c4628c43698125139e094c66e8e031bee23c44f182bf11ba29940df8372824b03444b389b30062281451b866d005e1e4451e862314622e443698697084201e42b784d7024a24844918dd11a3623847338e7306e627d41e5813710f22f641448a2901825154394965690f303444b389b30062281451b866d005e1e4451e862314622e4434b86d3024a248c4708373026e06fc4908d1b1cce27d47398dd1084215bc26b829105e2557c43c8a2924f250440bc95fe90f3365c6ff8ce510c643ac43c81c8824b03440178791147a28dc34b866d00f204946b98a430a0a278c1449425192253525eccdff00d63a848754b918da6171c2388697084200bc2c3901f105a39fc46888f111be248429285231cce0dcc71b8a43172241ec16593b10e363104094881515b5188e0688a37005e1e4451e8697006219b4502856f0dfe1e3417082f113c60b145218921124e37443dd8bd90dfe398c24c862297b3273c592c2532451297634b8c8314ba327249bcd97100311346e0466d81a204947ba807f01a200bc3c881250ade19b438394388cdb03440178791147a28dc34b866d13c6290c4918d97024a3dd42b794390da2524417c92fa8cdb19b409280d11eea0bd4017856f0e0e1e32336c0d1005e1e4451e8031024a3dd451b8801124623842b782f52abe034c34b8a0524f61e34368866d126e28a456781bf057919b64918d971242374466e89cf0c8a192c311ca29205227d212bc62312150346592802f0ade)) (q (ReplayFast.packedGroup 6 0x80e5e6878f0f2a0b5465087d10406006c243828b04ce09a404c80a7181a01746f482bb056e19f433c81df0cfe1f8c170898b05de25a4395833515d615ec22581690302113423682eb146a283c500858314350bae74a87791412288c50b82eb0a0e45ea2c1c58322951de636d92570ef227fc50c8a0d0b0724cc6ba8caa890f160c65087d10d861adc16a820300363034aa08019090e2aca2c1c2d50d01080e65087d1179a0b541018b650d82029410b91230e7e182425c4203913632843e882d50b06080c4bf889d00c21b2405281df12ed22765e6841b082e56bc44e803b11fe1cf41e4497f979a1f444bf86c9083656bc44e88ff0e7a2f6a4bfca630d7a029490d4203979a080c16a873f0e7613241338217007a04ec3f186bd03c608dc0dd4583979a32843e886930f1e1e5416a91c105760b84087828b04d2085c8be86bd0822106c23e84fb2b5e15549ef85830e761324a8c844512fe1cacb568aeb130616f40b48b69144630ce51d8a35186627e25b4c4e72bea2da449788b51a3618746e1ca1b198627c2699c4af0966106c382489b99421f4416a805f113532865e6878f05aa1d6c70f8d33194236bc1028c7a9943551409d82051316370c0818ca104d2175439e91f30c15370e4c580a700c209a44bb84190e7a42e25e6c2d50ece370c5e6802f1c3f14dc0e04dc385aa1d943b3841d09ee00546508de300c2421c04892769943016c0818976979b0b543b28767083a13dc69982091b5e0184aa28103027625da45fc2d5117d25ce22d8ef0928332b44fd48ff85aa099c13489410fc6029445fd29f2381227616a828f271250cc13482170146029435e908701b201dc08781e32381226e1458216908722e46e6849301321a06145826889ef0b543b2876715fe2d9436180fb179a0574aa042739db60cd431d422f8d4e384a0cfcbcf1e5e3c5a044c2db0ec900ce4f7869513e5004e70f89fe801f003c008801300662274ac38681033e2cb4980889b1fd24f6c2e88973260a1b443219689011223fc65089111b2e337488d86931b8625743c885411b5615143b2836b04e502267f493db0d02067c0098b2d2602003c00880330ba24c14321968912e61b44044893f117e226c44e95872a363dd4421822f0e5e1a5c27b908d123a244407883ff08a2365c7e48ed3208d3fa644e95870022004c00780330d02067c0448b2d260224fc45f86950b82546c7ba889b0e6a242c5d685ef029a31ac48a87bb1222365c421822f04a633746e086d10dae1b641fe9327072e3fa486f894520393fa60448c429f830d7c5424ca1aa361cd47ba4681aa363dd4009800f002232843409301045e2274ac382830e7224445578fc11fea01ac17388431fd215a452c4fe99f82546c7ba889d2b0e0a0c3408d1126013f0634086db26013dde18784909943546c7ba889d2b0e0a0c3408b2f260130c65ee86ef0862188244dc89d2b0e546c1418f748d031a04a8d8f75113a561c3d289111b2e226c349925321fa22fa44dc89b1b8626863c8895d07821d9244dd51b1eea2274ac3872f122a1eec0448c3104f91a0665095952a363dd439789150f76242441f802f13422274ac380130022003c421822f0112226c57a86810a2a145c14182c504fa0b84189824d1da51a06009800f0022546c3408f74913b063444e4b5788ee159474e84c3064a0f52596c0891886004400780131eee2424594803301122cb464c88bf1eaa2d5c0cf4b2d965a3dda7d5c2d5288d3e7e531876a9eef546c3978f749ee715546c34f6f851a1d1a7aec4770aca2b7a7a0d0fb0a8208544ae498588ca261279fc54109653c9e26285411ec13c7602d81d724c1382620984190b6d14fe29f8e089e33282428d8a409e271a6c8004f078136124a217c42f0ee13c0e22d85eb1e2e21c46df87bb11e630643b7911a9ddf10641368bcd095a1532770c3cf0dce19a2762c99f005e26ea760c42d07a9038e08e80e306353a86777893290cf219c55d461984a6116c01b811f0b3222e445d880d1b7e365c64b83a90c324462743c6db29ea157c3908ade9ce3180ca984e69898e410a731cc29142115de16185769cb729042ad8a149cb3006c50b4e39830e09e2712d4fb1332556c78949998bba2664457807524fd37e67438a409be71ca42419639030e3b6a6f7c47113f936e6a5f802f1b25369e5068a150d3a28426ccc9f7069e28aa6c9c4711bf108060e182009ad7275c90a89e49aab0b143aa4d41948258dc3b84d3790ae21743d0804f08661a12673c6a919cd219e433883f03253496263874286f30de41be8a5899fb10543948fb68237143408d418f95c21c5c74681f5031e41ca670ca1b1ab2288a663c9ff141a141c50c4caf9bba28545108507140d32463b2876305ae36aa632c02b2591318e3248744989f026449c4c0f869e2eb459a8f2d17f3527c24a4bd9aab60fba123c313062a091c8564bc9941252fc24a4b9187120d6c1e14b1580c22d946f94ad9940e28542838bec958716fc653457d8afa00bc2c14a93883a1532530ca31150628da0f9c02f03e5296e23884931bba141c50a490d82aa05e40dc48fd8d4e3dbc5c748f7848e0b8c7fb48798ba2190c305483d945a52fc504807f185d201e3b184170b7519ee33d80a505162f6c13582690c0e041425c467b814a01742638a23023e515414589d304d2) (q (ReplayFast.packedGroup 6 0x4bf62e588530266187a781c9dd13aa26fc78189da9d1726fc74589cca5e727cca6c8c98a5d30b8c16092f294f31adc2e98f9114f23bba7fdc2e51ff62d5296fc7b9053d052e017814aa5af335447a911aa03b108c80e52d18da22a22549c76715261d92877c2dd21dd4b0692082eb005615ba750cea11d2d43061ba92c0927b00f410747bd8aae1ef2107c5d1051e058c49e81bd041e058c86052cb8032175c96552c18da23b62953d2672ab60cb294fc7d515654a1e089857ca50b1e542b7927505ba2d92775c7631dd61d9293fc2e116ed49ee93f82db05ba2d9493d527f8f2249d293dcdab12b93bbe777876aa4f300bc3c8854c95ff303489141af89ee1adc9208aff001204140d752758eca1d9c3618daa813f027c03852718d860aca934c375005949961d69346a3df15cc8f75263823659ba930c78f24a71e243c39635249311242be46058516371c2b78e011b2a181432c523f853e047c26c8596a46b156cb58521b97220e24234843d1db1485688d8d510ec1481e3268b14a3df15d400751ed8032177476d494d929a0c6a8f0c601096d475e5208a23142e37e47098d3b9a7633528e9c4c92d19027604e80b8a303006400a91d70c5a1832223c015199246042238708a3931e543b1410b821609f2827d04f0e9d46f6325828d0e8a1d248d5c4cb0f31469636e95850e29463e88389d3085237027e0c8491242488c6d18fc0868f2a5c1a38a84a30f1ca434584430d1d460e345869108220fb28bdc7292362098425984190969444e1769112a2a70a2c7648cff00a653ac67996609d03274c02989e70912161c14591211d921cac67f94eb0bb617646798c0d1d022dcc89fc07928614486129811f0b0e285c74a8593116e230442887bb20b6241c14b8c18833f094c6e08693033d43760d9866d8cda42de2838a169d275a0474992cf14113a4e3ca84891d263a5480dcbbf0f693a4e3ca8a2308e212243298bbf036628d450b8507023e3a4c2c98a2d1172373480d8490977b2ef43ba501b8b7e1e3c609828d08e60d24012901b105a1e9c12d805313cd406e6e68473092602644dd8351004a3744135809b028e379c3e44c138b7e0d241a880251a3611cc18486db179620b43b88133125a24c442888dd1b2e137c817842b0f4e206443b83d50d2a38545678c1315b5063e355818e878349041e082ea811330840444f358c92193c263873b203606cc6c98587051e1d2c5b9827905c206949c2826b212a02642a2924111aa20f427390dd0ef624bc6e68b211a3657c4af68f35216d20f65168a3b0d2a20f286ec56509ce254c4cf89fb13d6283c0d58a0ca16f192402989f113d627e42b294d9162e495a80dc28f00ea15cc2ba951a80eb15bc86e878920361bec21e8de90b4642dc015854500e944664fb89ef17a627c288bc6db217d43c63ea9362a1df37a43b250ed91722c840c950e9853e288a7afc4c7213212cc7af80a1814201c2555ccb5155601c26a0cd411465435614591af2cc9434e8d791b90ba22ffc306841b23592d2e2418b4aa173077c15d50b18a16413c709447b8b9211ea856d56d13c508d612a807704690c36240847f00e21ca41b3830ca14f538c51e4e838bba06147418638a133496497450938c1a182c0b2836900c142460528543096542066d585b124821d8c20b86c8a0f3084c0b34f398c8a3ce25efc5d90dea2f7c49f4d318bb201ec37b8d30a0eb084c36750458e9e2902813c8f50e35403e2ad89fca00328b450c855b14193fe68c1895a992b44742888c949fd31bdc37c800e9f6f18e4a7e87089eeb121424180709e731744936407598421b22039ca0d24422842038c07100ea01cc0074ef189aa12e2769c40b0d11394e06385009c9f28142888a129c9b0ffc6e04e1f898a3d826ebd027021934b6052810c9a1309843b44cd388e639fa650c2892b5636bc3e84be992222abc48588dd15061b4c0988ace82ff0bdc17c817f001d2f7e2fe8690979b20c448d4b69a17e2cce2b28e4c931749f4599497f8ca22f424b4c45b0a16342247fc00f0ae6334a44ecc9116ca151c16c876690871594aa5467d96de2fc464b8e53074d16a6326891906ce2bf48d183c90b523edc25c87291bad160e20c8be88af71e1c51f44a38e1e0c6a207c2f9001d0bae3b385471bc5080e6d784a32559014e16a82030b06014c5e682eb0ef2080c00a878f0f2a0b5433e8c0d0126027c15d889d1086018453187d1081e105439585bd0d063a542bd8d931e722baca8d816908960dd46c084c280a70bac30a820305aa23fcae180152d52014a47fc2d504060244340489d85aa0aecaa0805b1085226e5ef84929087017c104854d0fa119f63bc8203002a2f343ca82d512ee017c02d854d18110bae175867d04062f3416a8481014634b413481650e7e36bc259467d85aa080c17580150516099c1348165181a024c5a0954085d72f343ca878f0ef23a5410182d50cfa0b841758a23142e11dc08f85831412141c42185928ef3080c00b8015179a1e3c0e0847d1c3e2aac8f78dad1c9e3c4233ec203002a0b545bb809119b225da175ce950b062bac0b482ea8b07028c34042eb85d6282c50d914b125e20341458bbf04ce271c0a3848784a60a040cd42eb85d6283c1458bbf08db434c13342eba29624cc49a8d750f760bac5008c19177e270a175c5070f6d) (ReplayFast.packedGroup 6 0xbe447f45438a863d7a7d9c15d02893c663c98ee58f121e1c37e91ee92f325e44c380709c4b132c23183c89adf277c50789cb14362f661298ffa96971ae4145957321aa46b2242ca41146628547ae89f6875b4cec50040978d762d2c04b848517b20eb43da4bd9890a190401786b7012e4e02242cb4b005e174c5ec8cff090a120c038815d030e051433c8371227e09f25ecc0970d6e00bc5ec8a41147a4dfc616cdb714652f6604b86b716961aec850869317b21cbc4858b5f0e9e0eb4613ca43299d13e678c8a22875b174c23e84f912f20eb25ecc02f146202ac51f8a1f2a4a0d9c74389f48e0b2904b1b8c468ddb3ecc2bf8070846b53f411a40cb8db628849bf89f71dca53d2063c9e713aa3a1c4ed40978d762d2c06384f908fa42841d680a508fa032c04b43ad956601c2063c0c7005e004435b8b4b0d261bb4063802f00221adc5a590a101ba1c144ef8a01146628d4616890b12122d7c59490f907591c163498705005e279cb118a408e0b307c382872f12122ca488047058db6037434987510e0a251c4c989d70e5e0d7c48889091b6e365c5948d6e8e0b1a4c3a786db1f1e1c141ff90308e0b1b6c06e869313161c1489a902e9317253c6138b748e0b2a1439789111212365c5948715205a26743b846ed947a28fc4f1965914610eb6816835f1f1e26d20f4c0cb00e1076e04f8268830b055ca52401183d2076c1f48677075a00440c2898a875b076c33b83e90dda07a400c80c70d7616e485086b90ba604842b8837102721c1456a8bff0c6e0eb41d785b28e0b190ca8a41db8dda07a406386bb0b722d2c85085d303b61c1434885fd131601e42b684ff01ea18fc94d84392999262e00c83708e0b07a437b96250021076e0ed92888ddb07a435d85b92142174c23e920f0dda394c8a980108ddb1aec2dc847d241e07a400c86ed0cee00440c2837089f311f41f58361131507a60f4953700e107a62e98fb2818f174c7d986bb0b72174c0638071090632d41f595171ebe06cc32084bd2511031e0f486bb1696428435c85d30e0a031c73481b30c821cac27c951b0dee4b4ca7e41e98d7616e485085d3156611f40d9864117b213fc1f486771c4a203c76c81e9099604e40088bff024240328a9d2b5251107a600c818503d12d2e85080cd0d761ae48d891c9217219fc8a98503169612140385153a142033435c91b12172570c7229153001d47262e9922b2b2d454e9d88b40a1f311c45c54fd5801e1bdc0a14f4f8e4a124a245c7210e9e122c2f64bdf8bb2243c5ef4f4584f205048dc4ed781d203c42c94b238aca2c8c8a54e7b88fe15246d786bf290607548c383ec9c63138426f80e1064229ea624cc4902890b5e6de82d7151636bc3b14dbd8ece152c6f14dad8226514a679c14720cd2f562778658933313243d8477994363d145114633823a165a277c4ef02b6029c36286330ca6014401780a72a62408c9db8c3309ce38c488c4633851a029c017872702b6131c3a444ef82b6029c0178649234e131c86341c19b7a26620add52d03650566265803c814f029c54682db02b2057c9c241598ef2029c54682db02b206cc0e0815a81130b6c3a0873b01110706277872a82b700ec3bc80a7151a056c16d81590a6206cc01781c10e5653ac5ed8cf315d630342678633158a140a5d1ce811445056e0538a8d0ef206cc32085d10d86056cb244b0b8c8249c20acc483090a55140ac8070876f288c76b89d2814f1de41db80a6915f3264a3a43b7802e005401781c1005e2dcc575935517a9029e3bc81b31332029c32083b716ca2c2a1dbc7790366029c3208999115e2e8c8f18779115e029c0d98ba30c8226646d683b7018e514c6e54dad915e1de40d98999014e2e8c00c8dad0c824f5401793df088d36b60d986410f2a00a49ea4ba38c822664b1c85011f6a13ec07c8beb1e9e1e542be49998bb6177403840a78ef206cc61080a7133229245d14c2180ba37a49d24ba380e2120ca1149998ef200bc0e0899917462f662b685712a3526663bc81b3005e454a235c46b1cf601e4a6848af8ef206cc0178bd9115e01741ef80a700e22664524c28f149126660178779036626648e4915297b326643b1873d0ef206cc9d283df00e23b249b149998ef206cc0178411115e190436482150ece1cf461048af915e53ec4cc8bd8915f110c384965500ee22bca8647798a6e3f5487c8dad0ed61de49c5c0a516c91de67ea87790a6e36b43b5847d21f251fc20886c92527084c63d4dad9faa14dc23e877921f251fc469875d1b5a4e941ef872b288a01c27eac77929e63f54264929306d2425429b847d0ed6133439552938a6e11f43bc94f31faa13247f984fb11a61e547da857d005e44fc39f8276a32b4a4c6d786c323294e1e17888730f0e1124b1a9272a6bf1e5444e535d948227e46e98a2c979b2f3427053598d5e0b2c85e534b94420a7c4fb53478df61bf4007533f94321a5450e50b7a16e2822948c3cf252126a62ec8b190dea337c089857d27f626a26c0c37f1b0230aa807d00f13f54cf6507847314014cc6506847313fd4cb623b8a16a64b270461589caa63f176ca86530f85ca2762986c09700e14c263c381130f094c164ef89d5182e275a2bcc57914114c061478268a5ff159450745838b061d8a45fc2d522460aec04880f7117d3c6e2168f1b0391)))) (q (q (ReplayFast.packedGroup 6 0x251c4c99681137e047c7818dd11b9a203475384930922026c1a4894900ae121c355816d1ead3c0e45c8bec9ae306cc4ec89d713ba277c4ea8f0313ca35c428389db21173b942b74d7193ae11cc60b869513c23b946b889da9e07275c23989dd1c5e14449824d718a0e199a5f7c5650b7e5a4a5f4cd97155e1c741cc8d3888cf119c03c843b1cbd29d62ad91528adf15bc5f7839713c600bc4ec858724f62fa44ef828514e92fa63c88ac894eb278436989dd0d2a278c9c18737211a242c4888be907fa23746cb8ec9159e1c5c22e8a7515b52fbe2b789e30f2255b4564cf9923de2f0492587888adf15bc93d89dc8adf15bc5398d4505ee47ba366c5e513aa2fbc1a7913a8adf278434a85e50f221b442b78de90d9a1d9c84a8417209204344eb84cb0b4627542db8ed123de1e0c95289de8d9b15bc2f286cd00564a4a1d8c4350761120e22d8c5b0e3e15441d8c2210f410dbe28289d91ae227944ea89dd069e12244a3899324860ec434986a90d56450c1b7846b0b0e1e549cf88ab27ba278a1d8cd7113ca2764921850513aa27741a785ed1bfe3cb439089df028e0ec44f1879513b63c0c00c848322860fac65a86bf1a623ed42be43b18e4227944ea89dd069e251c4c993dd003a026456483b121753c0e244836f248600bc4f389d513ba0d3c2c3846b0eba09b404c801d13c64e147814675a18617b2235d3a50cea01741f1846a95930fcc354909515923cb21d8c9d513ba41941d889bea0cb1aac0a68f2c876327742df89df13aa0d3c6b890650e5e24543dd8909107e24446cb890b10a22fbc1d85065a48649044ec85050c4711cc6c743b18c460ec4349875d2bb63cb21d8c489273e007404c8e190a0a4f749d2876b07e60afc1d8962115c50ec6142874b128e264c2e285c321861e9c4528c4119ce21dc128871721160ec41898f490a561e441158b5713cd188e19f834f0c4515ae4ee818d04a615ac83289e51c5e596c6fb88f3057e37445cf8b8f0f4a051c63d89e2a0cb094c0c689470f221e3c4ed89e30f4a0a0c99c8911122a05a40b78d970f76596c38e86ab188625123d1c7a119cd15ae4c9876d0dba1b7c2b589e313ba1e9448a87bb0f4624446cb890b16be2eb401789d90b7e251c87285870f2227947178f8d171e0b346ff874f1b82052428a906520f543964c9876d13c61e9448a87bb0f460afc4898d7512162d7c14186d104a600bc4ec894713b61e7411793e7197a1a4c35486ab0e1a1dac3e1850501d2437c8728594a7cf264c3d289131aea00bc4ec8947029a293c08f82e10f1a15543d0811b1f3a31023d1c7a3264115ae36989e10da2063401789d90c2a27743c9878f13b6279411789211ba22e3c7f7828b028e1ca463d856b04d54f967f780a6a2db1b6c4df8253128e1dc449789311266346c6cb8d752afa596c38e811b22d94c4e4a384730a0e124c3a980ed09221d3c202899309c207fc9894e3193ca11cc4ed850b092244741cb894713261d4c3a781ff01da1014027885d06aa0014ae88fbf1c614f6e23980bf09c14a3e947815d01454f5e04d8d16a7ab1cd44858b5f0a4655d45a7536da1fe4db29e9c81f27a31b8cabb4ee58f2223fe47f8ee4a79f47bc3c453c9a142424a7dcc66f0ce21b6436b8fb8a77701c425b53b99f960d524b4c6970daa25a29dac399092118a631493b3830e4ec6051872aa75b116c510539995ee0a7c4e34e31804238c2123c281048d063e026818e984f1d2c61340cb8196290252dc48914b54e5e3a595e4a34b16fc8d248438b8e210a7afc0a31ebd090e08882429dc31704b4545438146150a5efc6f517bd2f565ea81f29d93171c7704ec7819e3b1a759cf75284d39ee06d8e7a9a1f11f476444818dea343a06dd65f1ee903660178eb2814711fc06c4071814601c2064c0c900e1030e0618070819f033c03840d581aa01c204ac09500e1024e049807081b312040384091812201c200bc01701b1005600a80daa72b005406c539393962bdc4f84b5193a22d444fb4619850218629c8c9d115ee27da9c6c9c50a22270a69acff1058a276428889d68c2f045c2d943f588e6143c1a58d8e868b11cc28783fd1b1d08f635b8b4b271a242441f86b7169628f404b8a1514662bd4850938d122a1eec4848b2912222abc6cb890b01ba1a4c1fa82e125020bc44f28285047a2cd423b89b712d6281c32d86df14ae2a1c30b804d0a1e4bf41a2423d8d6e42842e980a512f251540ae89d1047a09b21fac6b7169628f439786b7012e28545198af51a6a161c23b89b712d61a4c4858911121221446cb8aaf1652445c52093910e2a1c5c035824b14ae2a5c2e5882b0c3613043ed888707e94e465198af50b0e11dc4db86df1c161f6c2aa91ef110e30ac1fa8dc125b227421fac45d07ea0ffc26f4d358d6e2d2c51e8097142a28cc4db896b214203743498a21241e1e748188285148e33ec4888909122a14246cb8b29107e1eec6a08af5154234d438b538d8e5e28f28dfc07b00ee15f41dc46178702185c8df8ecea457155c53e520f942a155c5104d419cb635028f1c55708b633542cb850b2061474e50b8a0f1d0e27aa8e4c64f061a474a8a9c7711d2e505289ac8ef22032ca485f50d5898e475a670c91b124a2ca46ba859319c137d66fa8c1ca063047c510500d983227127fdc77f04f93c6678c88ff999a) (ReplayFast.packedGroup 6 0x76a6b5c42f13ba258402b86410eda4e024b0c42f13ba015c3208d5c885f015c21789db1af610bc4ed821113ae27541a785e50b822784390813509223734490961313ca179e3ca83c0885f015c217952d137d10be2e185c50e42251c4c9855f085e22d45948b8b22ae2962217c21113ae04d439080570b7a17044f0818d1f4227544c9913b092644342f3833f0abe170c4b0844d23420dd47e18d6b112a2c84395892f085e276406d8892a277157c678510d8abe1c8481accf109213e8610889d7026a0d3c22d8491298e223a776c441250d2e9e2ab8ba69cab17440d64d37853e2e1633e88ba90270c3491e46ed8bb21bb22a1c60d212605940ae8542901f094c407880b10122dbc5af8b2910961d3c9e88b05239a41fca16480f806e17443208af7192e051c0b4860d101e1a4c3688b848423015c69b8211094a0dba108c057051624ac01e8d37026a09a413582111caa131c409864925f644c4605481393aa276c22d8147067e26fc78b887117e2204c45d93989cab0a2c13582690422469c44b8cbb02cd34de02b8d371caa32ec051836f096d395602b828b1256275426389db08b604d4254826904d60afc082821124fa36bc4ec89e50aae163c45b8b5f0eaa1a5c71789e10c8217449e44d378f46015a1b7d3630e56176c038413580ae0dbc4eb813515ab131c3d1cbdb0c522baa1abc57f00e104d61b789d700ae276c1ab89e715aa04d428f89e50a121e8a56ac36f13ae015c290850d13ca1e8e4ec847d0ac32a64053435793b60dbc4eb850500ae00bc4ec850b13ca1e3c3b186930aae3b0c4ea845b00ae047c2cb88bb1b2e370448f89be826b0dbc4eb813513aa573402b41358ac20dbc09a89db08b60e5c02b803d023e0d5c324855f0b2e22d41468b291eb6321419889e086af116c1cb8947132626fcb5e8dc1006e1b8c56a887107521e8c69b835695ab0a04129811f0f76241c8f3874d0f8515864ed845b11f235d408f855f0b2d04d64ed856108b6047c8e2813486df141402b89471326122456a85870a0e146428e851b299e276401780a713ce224c4ea8d3f13ba0dbc4618bad1ba223c472a47a388b62a84a8387a30e3d395641f845b0abe47147e1910d122e1e8e37187a29a7f19047c94cb59a7e2332449c02f13ce015c053855f0b0e191ca9689bf196a3dd46648dcb06ea0b847e18893183132d62ec86ed071232d41f589831f42492256ac05713b62b546bdc6471ab92b5602b89db15aa0a3c324891f0f2a00f449e89e522c214444ec84ef170f3dd454c4ad593aa12249cf805713b626fc1298b870c82174401b82810cfa223c6bd849501323bb457b81a1028e05a456a8e550c1d3bb602b89bf0c8219f4491884b050200dc129894713262044406886f11e63c5c1d3845108ae0dd476c86d10516371c13487950f260afc66e89e513ce0c4c718c6af2acd35ee02b89db137e190433e8931050217444a38993067e2ffc30581470d262bdc4068dc716e623cc3ca879305c2596c4f289e7160a1b8c7e08a568cfb0a0401b85d116de19f47768af699fb248c49888bd27a52e1e4ee834f00ae26fc1298489273e00dc140828b15d605a40c381a1127240d44054311829a207a063c569170d015e02b80c713ae06cc4ec8cfd0c9a35ec288850713ca0c444ed4d7b80ae33f432680c7036627644eb85e52276276c08f8a7513ce35ec45c88b71b9a2d7c2ab94b31c6135ee06381b313b244ec6bbcd7b13b529d62ad8d7714e944ee02b8b3719f935762658bda99fb275406381b313b2275c4ef8cfd0f7a276a67ec9d5018e06cc4ec89d700ae277c67e8d5d057e447c4f2927b1eba279a6aec28b00ae31ecb54923899fb0a2c4ea80c700ae24844068d5d13ce1e4cb5c8cfd1b29357648d8b29018e06cc4ec911713bd33f64df8bb7828e2bda5d3c5071a3e22e445b8dcd16be214498947bd8a0e1ef224ec64d17a1031e02b80c7093a1e4c4f384c713be16a45ed89d51ce23d744ec449d9b7a031e5d389d513b612744df89df1aba031a5d3c057099219345ed456b87920f1421c967f08d233f45e8449d80ae193ca9c828d259e131c4ea856b098e276c4f3855f13be27541bf8057174e27845a585d3093a182a5d3ce07125e346c5db8ba6a1cb49b4a2a91af211717540384bef8a1635a22b5c9db00ae5ae44ef802f0f1e276487691e280af277c4ee805717de00bc4ec856b051a4b3c8a789d513b6422c3c789e5219f142c85dd0d1045d422e96789d5051a453c4ed802f13b211dc2ab8193219e22544f08b5f045e31944f2456b80ae2fbc2b589db0f2636f62638bb29ad3155c6b481928ad726fc5f7802f13b2277c2b5886713a915ae4ef89bf17de15ac02b8da989922eca632cdbd18ca49026aec02f10ce27625f7c9e713be36a44f28bef13b2277c02b847d11a61e544ed89dd1752275496793e497df277c6d489e517de276c824805697df279c2ad89df0db61dc44978d1b00ae27748b692cf1ab9015e4eb81b313b2015c4f38bef13b6141c2ad811f0b2622d459491529e07156c2838473222e24bc6e68c1309212fbe0d9805713ce277c4ec89d713ba3c0c5f789d49e0736a470089e49ae3155c288862b045d015e0d989d913ae015c4f285111ae20a2c78189db245654ea781c4cb2299015e4eb81b313b2277c4ee84731ae2422c4ed85070f1e)) (q (ReplayFast.packedGroup 6 0x219c85d50b1a0c22f549db90bb1e26139c8588a35141e01d44c08e130a164342858c6d32a7e01d48588980a17727c436989f2a163289c73b90bb1421422e23b8d808bf317e425a50618c9a4edc3238f1311aa139c8308a3b144e00bc03a8a11130208bc49089271ba21eec2f7814718f60afc3298ef71399418632693b70c8e3c4c46a84e70da61b5c36c8a35144a00bc03a8a0f1302142c1178d03124237446d981470c8e0a2c135809918f60afc0178a0f13560e5c2ab847718fe42c443ecf0110f93c4e51986d314712b5656a8a3b2a7e28d4320864713f2290434b91691e26475a56ad53f146a19043238649107b28ec99a85c12a7e28d456a883d0516313e65d8c4e95ab54fc56a8a349e2700bca9f8a350c8e27e499a8a3b09de274c0538a410d8a203c7a1845b006e3c4c6148921124a36fc6ba83a90982347a789c02f14761b6436b93350b8213bc4e980a7148226ec4b793b70a42147c78985ed0bde0d0c4a44f138a3e148422d8bad11e23c4c40f5033898e203c3a446ed86de53aa1b6c47d0dda15fc0178ff306da519402f898d27be5402343c8250d0d2aaeb1b8a328d0f11f4395857f155603548898501214a003c9aa86869d9b19047664fa181323bba78cd0e913f13bbe15f8680995301ec6544ebb8daa26c2756c7a10dd641825bcc26b02ca2de41344e318ac61f1a68ed1171a3a0c226fec64b17112d665ac801a9bcb18fc13e86ff081d35ae36887111d5a18fa6aecd5d1a1b36bc16d8d0c9abb4a3c6ae8b65014a0b7425b860904d935766b58d5d2ca235de2eb908a9ad74a3c25b8d5d86d24e92686cdaf02ca34341364d4b86c21842686cdaf02ca152c5b284ad1a19327e8ca8c9f1b5e14dc3ad81651dde09b4686c6112cc6422a64fd28f0fa22d9436080a5282647843954c778aae379263ac5651a95317e8818a38980f29045168a3500fe285c2df8bdd8a22340a467c8cf1ccd2e9e36f92b89617025464f48a1905a40cc479833f1bfa1c623c9c6a714850bce3c3878505e647ba302d307261242ac00740758f2601d45d943ad8e5624e48b8809325c646da03ac07516e61e4c17b82f923de2f04007407596e61e4c17b91ef075a1814b5c828d00ea1d12302c793075a131c30243ad96e60bdc17c800f0f263c6463e84c70996161c1d68dc705164ef432c47578d2e43f21d6c42100521db46dc802f2d7223549db875710d2225446883ad131257c42748a431242246c6e88dcd16ea56c42f6834f13d627c44f985110da63ac23abd3b711aa00a45d68f231142281a1d6c02f10d223444c482c5161627c450083ad0ead2c2e162876d1616252c4cb89ef13e6345469c86d3251a1f1c1c081c70f4d2c2e46a837f2c1e3014b4295b110d62c2c90244e989d2280a3abca2512fa0d3c8b28756961725f42888ea8960f4a949e746759ba219d2564c64917112a8e2ec872b014626445668961a282372a449d13519b921ae30f82290c35203e02895308f53035498646ef88e60d3c8af46cd85de3b1a217c8510cca137a11ac6dd0e1a432463b421188320db209acbdd0dde444206dc64503e5015e097814e805304d4366802913ca38bc3a789251aea015c4ec842f1aed015e02b82350c8e00bc6ae89e7042200a44f281350d9a38bc3a789251aea24844eb920913b500a602b82350422275c01489db0f522764053889301b62a62014c79500511ea614589db0422275c23984d700ae08d432387450f1e3a5436680570422275c09a811f0b2622e41458cbb1b9a54b462784928d9b08d402b85d10d9a1ea43ca81da8f5308d402b86471b8d1b3611a80570d9a279c3d4879300511ea64ed8057046a191c36689e7005e27644f285d10422275c09a87a88d9b279411a80570ba2191c10889d7026a10bc4ed81ad0abe33b2217c2351af6015a11ac96113ce275410889d7026a015c11a89db0abe347c45c88b51b9a2c845948cd71f860d3c1ba89dd18be3b6211ac21113ae27549cf842f026a015c11a89dd069e1b3443589e1028e17648b74235846a2a8c94289e4846b08444eb89d5273e04d402b879513ca374c4ee86410ba200f4407828d030208d45c4480f92c2279c108939f13ae275409a80571ba627743208acb128e264c4df867d0502223c491880f18ea38c43a74aa38422275c4ea939f026a015c6e98f5113b9258602b89610f262b224b0c02f13b2275410889d713b625845d389e492c308444eb813500ae1e3c4d489e10d9a2c1c4ee442f8422275c09a8057085e279c01789d912c227742e08ebb13c24f044ed8b0b13aa2a8c4478dcd17e22484603822f06ea27945ef893f14e6351422095e8961710bc4f3805712c227742e089e11d7616f4323906b1faa0be45b94961885e279c02b8641005e27642de821113ae04d46e387930f1e276c4f287a9823e155c0d68d0c885f10bc3d489d8885f258421789dd00ae19042de8df3034e2c2a3d4c057085e2774320896113aa08444eb87210b7a04d44a387a90aca27847c989e522ea1dc43688ed917120dd44df84c30cfa22623d4c5650b9a173c39083d7125e24b46e688510f52124c27087f1013602fa585c9e10422275c21789dd00ae190439085bd026a029c4f29175039a32620d3c0970dda069c306496180ae10bc4ee85bd12c235ac0edc64116160a2c9369207235e00ec02e82dd2436) (q (ReplayFast.packedGroup 6 0xc445fc81bb034a1b4452e8be70c7a40c4ae68d3b9442281c6578ad9117223046e687bb195a026434082bf1dee2744661c17f25f52f9e0dd8a5d06222fe47a18a411d262f9c50490b71d012f9e5fc95cd0621297601780a714811f7e7e18e6b11291bb6264931906ce028c09c8bfe8ceb330c46343118cea2fe40d286d10c7a1b440d28bf90dda1f7c0dd8db90cea00bc6578311144228744f689fd138e1a5c6b98cf504a62484491833f14be20346cb85d11b82183c31c839f028e2f9a3efc4cf234d0c466578a5d0fbe280c5088a391ba633541888a268fbf32bc3ef89c3138a274469d92008fbf116c12987df142a483c66a88b7117621446cb84df0cca37023efc6970fbd29764f9899713d227044f589f70db21b5c67a85570d2e48048278921124a0f441e68dd11aea45e43d08a5d227934961458cbb189a4ec231ecd4514e61e3c17b81130e8a003c13884450c791bb636881a517f200f41058d250e5217443764d25a76618e25c2c281006e047c22d8bab10de35d405c8f17053e02646454b098c6e2c2431c467597f206ec0d289f91e86116c69289d3023e371c3cc80a7142e3a5433a8597170a28b2584c37502d22c22692cbf9034a09d601e820ba0ce06041468c0b04ea082c8984cbf8ba24212627c07104d131362ee85db00e23132607c9f3053e2872584c3a91612325a5fcc1bb21922fe40d294b31e252fe660786d303764324017807517f2313c4c0961517da2842627c1bb219201d44c0802f0da6284445b8b5f045e30bc46087bb1176365c36f8bf9034a5854627870f197e31b4a0e84a3120e09fc87289cc997f06ec63e90c8989f258c3aa82bf05960b34b5489cd1f8e3702607c1bb219201d44c0802f17f228bc5078697023e155c23b8593116e2d7c4288d550eaa13844ef82bf01762aa25fcc9811cee142c3698a0e8623395445b41bb8daa06ec51c84e70eda06941888a1d17f258a460789cd234e132c49e933509de543c288896c981f069427386d5062228745fc9629037628e44d789630dc21b8c30a828117b6132ca378037039a094c0348a57100a3f044068efa97f3069436a8311143a131c5ed4ad58bb6177403843118b0e06ec3b681a5270106ee27381a506222b5414692cf030200f40dc81bb04ea057c8984ad5834a029c1888d250eda3d0c4b6855b15aa2bc62648bda95ab1b544e684e728de50ac7948b851de90e9e1ba8e3c8623029c4b696290daa1db418887951e8658542ad85070b2622d4594805328e90c466e381a581121b5456a83a7062206948248a1c834b022427386490622029c323876d0c824cd42c381a495ab0c44053808908ee25b636a8a10874f0224b1483a712da2b5256ecbad166a2fe42f84ad581121db42738641266a191c4f9834f0c9227343918311006e014c1458af1057e51641408253062621244238dbf181e1c341d543a7811258a43b684e70c824cd432386490622029c4b68963135e28444e689f3069e0e9c5d68b3510a6419424a85c30b8a1e9c248809b0a1e1f221d3c08909ce19244e6864713e600dc3b68641266a0d3c18880a71422202c43483ab074e1c341ba8add0b7a0a046b5496d8daa02220d2ca110ab650aa044c96d0da20c443c793092156003c2108a7305e200a46a2855500ea029c04496b92d02192456a88d525921a4c65f8169034a4b341f990bb1302313c4af89ab141e11dc6e188b7117621446cb8fa927e9313e369908b1421022618886d10112313c6a2878f261242ac007844500ea0a2c5d984cf1bea19643768ccb014537d62fb8d13a51e1caa627c6470c9a30be51286d3144d022618886d10f1e1794617864705162ecc26480891a263652617c5e51a8a1e3c98490ab001e111432c8ccb15aa028c3764ad58f1e01d489b496d8622029c51d90c90c92190432393350d2a17044b69049141215e403f828b189e30ba4b6d0c90c824cd432389f90c920c440538a171e8619d62ab952686230c440178ad50daa42c43208311005e4cd49db86c520c2192451c8a3b0dc61b844b68a1d101e58a400d802913e627344d78963069e46d429185251bea24846e8867520ca31026fac7a1116125b6188802f147642c432093350c9241842c3855f28551fbe2ab8faf1f790c468588641062201d483086490fde1b5456a47ef80ea4cd49db8a39139a284451d86e10dc61fbc3a788bd0a2e1454b6347ef9242248c6e88b211b2e37043f785ed135e258c74d47ef80ea28ec4f983991c790c468588641276e192483083111472289c4f989cd14222874117845b0fdd1f7e6fa8d72862342c432090610c921b5c36c87df144227b432489c70c82286450589571346433c28b8515062225b46434311924237441888db2a19f0a0412985c11a0630a41a68921124e37443dd8db320fe0c423efc7df13a227144e090cf13911f7e9db87df12d626dc50a8a2b13ee116c6e088f311f220346df8d75216a2bdc9a5814d0a1a142483893148fbf434428585210a3e146c4cf895313d6283422d8dc10502047c01b88f311e21f945af88bd0fbe0272868c25305024b7c4f5894b13de08bc4908923124e37446cb87bb1b66370483f814d1f8d42c627390c9005e42c2864d53f146942c6858906121763c4c27390c9146a28bc50780751302142c69d8d72a193193c3698a112a7e01d44c086d3139a) (ReplayFast.packedGroup 6 0x35ec53f446b93f2274c5118a2d0bd615547e68537107a13ec3498ff308d5344e105801100a6288c2e98d13041627e469f8a7e907b27e451189d3107a0eda712cfcd170936f6531929494ff282486e8a3494ef094c5118a4109f2186496f8a350d4e28b43d1c6411a6d1cfe88f8fa12239150e40d8a22802329dc4fc89d304161e8c51685d31c4a29046de8543098e1cfc2d085a70e7636e450493e30cfa223c00880550c160cfca0b84910a22285c7ba84fa8a87150c6de820b0f4628b471285d314ee27e44e9801102ba1834308873d25c2099c15f81011cb2129484c81d5006e0a047d98169192e2dbc42581cd14fd39662e9861100323f3ca0b89912795150e6de820b0f4628b42e980110a86396473bcf750e55150e051867b0a86426439e816516f218441b080709cb3285c10587a3145a38945208a090af2144472c864127c539ae77787529cb32824008820b0f4628b42e98a7713f2274c305860d067e051c57b931d1015004610587a3145a38945208a7713f2274c3498b4b21420044320867b142e2824288867d23bd36f66de87a3145a3d449f14e258f2a06ba3d1c20b0f46179c52047a394ee27e42f2820b0f4628248da8511142e06cc6bdc5d9075b0a2c65d83ac8f47131c53b85e517b61e8c32c4c6f8a2246d259bd2c7036529de9b78b37145a1e5452086a713a60e5c2c3896f14ee2a945d6892311e2463c15c4a779af628d459b936f0f2a161c1cb8a2d14821a9c2df84cb171e17b40a3833f14ee1d4415f82670e7a468c71283c518ce31ba53bc9d304a629043538a351376248c6cb8cdd0e3e463c36f83fd14ed395608793949a1317848bd807104d931d64bc81df151242e2619c68b0d1e110c1f64bcf8a2231d2450d1350e391fbeb1f81b28ddb0ad417782ed001d19b6ae1800e8417082c4918d971476069445089d30cda5ad4516466d9142274c10589231b2e069433689f90dda446c51146ed8fde12240d28a3b041624844918d971142274c33689f9179e2034376864105162edc6ca47ef9142274c10589231b2e28ec0d287ef179f2904579c69719b92b1e62d8a228fdf282433d87ef251e2d9426387950a823cfc68487468cdb19345638bdb1b8e132c3368798958f0a2c053864d11c61c9a450c8a12a722bcc0538a3b0416248468d8bcf158d2bce51d820b1242346c4509539179e19b45794bcf8c9e132c49e89f91cce28d2579cac7114313bc50b8a3b041628b414789211a3637444508c6315e629043ca866d8cda1fba579d1a70d2a1d2c8de89f92052435450448a1946a399c4fc8b99259e3a4c2658a09148235c4511420b95e62f3c5208a3b145a17041058a091142131c0d28c33259e0a3c8d389f9283e28d4468882a98672f3c5208af3147628b434a81a5220e2fe6478828b283d2f3e1058a0920922282579c20b14122284824820b14122284263953915e62e8e3208bda95e722841058a09098e16a44fc8a35148228ec46789d29143082c5048a230fde228455c8ac713f2274c22d8037034a28ec520869718b623cc6df83a906ea0eac19f8a0915e619046194af39476290434b8c330ba232dc5ff8ecd2da220ec0ae96c301464eea563c64f218d2ae63cc8afc914328ec10587ef14821a5c5118a09137625bc0d28a2d045e30a450b85050a42147c23e84ef13a622844fc84c9095e0cfc64e88c3175a236c4788ac7159e3f24823871507961f340278453103a21ec1e9800515b60a44a7f48a188fa29723f7ca3b0fde28d42e380a71412069455c89d304a606940538a3b0b8e2ae401d89d3142e288c433855708ee27e42648053005206945118a3b0b8e361c1ba8281023e2f6c3268a2d0d2a1c5c9b588a111e20a645794ab99d2627e49968e951b111fbe5048a231572191c4fc8641145a19244e980a7142e26ec4b78a3b034a446c47888f911ba35d40298acf136200a40e181c5079e1fba55cc1a515723a4c13a4ab99446274c55c8cbb01452ae652e8af113f1297688d883d970a23e2105ca3b041620f452e866d8cda3a4c4e98489144642dc89083108cdb2ae451a8a230cda27e255cc489144642dc51d81a5174628b455c89f91446116c24490b70af2285c4dd896f1d2a335445c88b7117637344288d9719ae32b426f84e1067e0d2c1e780e11d9a1a4c550871a9573122451190b715712e8e5118fdd13f22ae67498ba294bb288c9008a40907b082c5118a3b24022972188c0530051082e2448a3b034a082c52e8a41142e15e4376883d0c82193c3268a3513a627e41298310907b06945168a3b107a38044fc483d80a600a44dd896f20520d3c46188cb11b62cf456789b10922070c0e383f907a2144c53d4311851636540a38bcf157222b2105ca3b0d2e1d2c2448e550e9d06961888075037635ac3a58a3b17f206945ed84c7099628244fc803d0416274c41e867d124635cc72ad4c30a2239626b5c1bb062201d40d28a410ddb1e546e3431186222fe431e874b0dda46f4376831117f2069449bc17f1bd51bb631e831117f206ec0d286d1126e27344e989c70d2e00bc4e285570a16047c2c988b716be08bc5fd89c90dda48b25f3c07b00ee15f46004ac5805e4e0249bc63d0e9606949c0863d0e960c445fc81a50da200ec5b982f105ee0be4007929b07164a0c9db827112561d149cb8ac50f02248c49b844a8c7b))))) (q (q (q (ReplayFast.packedGroup 6 0x274a06dc14b145a28fc51180fb0e5e24446cb8397076e058c4858b5f1482384c50b80db183a091401e82890379052e5118a3f01f61cbc4858b5f148208bc50b83970bca116c4888d970d4e2b1c9948c1d049609440a5807f08fa0cfcafb8da482971a9c397891117e2242c5d68c6b074217b46ff85f508661714379814f0ffa23b207dc79b147e288c07d814b13f208342f2872f12162eb41bc8a0900fe4fb41009243142d0de65118a3f029627e43cd80fb041a1cbc4898d751222365c4858bad0bca30dc6328a1714764fb434a834d13f2288c60e8251137625bc08f8f190a8614342418c40841b279c4dd896f145a06bc1068a3b142e1534311953f06f228249478d0d096e35dc0528a5d16ca36ec4e943798b8e11cc39782010f3e3b3c488825b17d2092c1bc4623945a116c51a85d1204a0a0c39c89111b2e2dbc5f8819e8a9b083450b833f0402282468683692b2108062838622829703ec4f3879b147e288c4b78397029621f451681af14761da450490b70af22fdcac8854d01ba33a46c88a35145a0804349887899d31cbc2e3953f1b1e244448488270f3e365c12d831f1fc23ada100ca2d12de28d481285d10c860a0c12987370c1e244448a81471b2e33746e086d91f8e0b041004bf7947628b41cb896f07e61b041b28879146a432439785c70f3e363c4848827063e096c75b4769a51e0d9c68684b71aee02945b28b6b0ed121f60a5879b147e33a45048c6517ee17949f68a3b147e285c1cb8a230e5e123448589111212244c46e883f1aea21f430a8e95005a0c3c7e58d41870a3be41a9487d9476170434a89bb146a39d4672887c99d328fc0a58a1714461cbc2838d7c83ef17140f7c25b104d052e07d89e70f3628fc51189bb12de135c0a59243186e28b451d8a090e5e242c5d693ed03ee07bc6dc9020891b114c36b96d883df0d2439789111b2e242c46e8b350d2a1704653825b1e9e001c28e887b1eae07bc59c86710dae43aa0fbc3491222365c34a85c1194e051c4dd896f01321234810825b04da09ac54b82bf04fe0a240fb918f14ad07de48a87bb173e092c89582e30db207143eb40fb8f36394c51d8ce9147e39640fb828501f507de06e82d51bc503eeaee82d70af228b45048a231a821cdc4858915166a1eec7538e6b057e2a4c07d82910e9626ec4b787c316ee07dc1708db09cd715e45048d1701321cdc48a87bb12162eb46c789bb12de0b5489187651526051c34980fb0bde2ddc2e282e1243e3d5a72cce5314761e6c0d74e538f36394c27b8a2c9ca719842f282d521de1d943b3841d00c2084c0d88209117e0aec61b8c0c99d314146744d41abb21d8a670c7af0f921fc48ed87a698670f8c35e853b291504167ba81050202394c1f5930c81d303a407680b8956f1d8455b8af6970700642f08c32927739647408caf065a004474a867b0c8e06d48118b831276047c330809919c239ac6a04e819d0206ca72cce591d03191c33d4e598b0e0cb41cb8011036606d47408e9b0ee224bc49689311a362d7c4288d971cb226dc4e88a2b1466073c1298cdd0de21c7435494089cb3368c1af8e59134e2834512895b26b64cc428893590e3a407426f4e9b836a1b5455586db267a4cec507895f135628943538d7b209d1bc6abe86f105ce47a252ac6b114aa52aa740c32d002206cc73bd05d25fe159472dcbd3142939665e986a726761d3a6bdc6a70e9e246c594877122ae1b8452b88551af60fdc1a483d49af73d1c6814d4192d627445158a1514662aac6a08473125e24b44988d1b10a2365c0e78ff509be3c54192842b1d45304e81c8c13125d35c681190010ab6396c6a4cbd3141d24ee74a893b1ab232bc6c9892d16be24bc6e6849303a2281c4fd822f13fd2e0e0d98e95276e06d48118caf1a9228ac50a8f03146522165c188849a7f14442b28f3a865b0cb4326867a9a2728442888a028cf7371c8d58bda88d724bc4988d1b1b2e4ccc61f881e865b1934029832d2cda029a196c32d0ba2175c535432d8c9a49c490382dd065a183c1ad826d253e027a196c64d24e2481c02e803b02ba0cb4942921b14d50cb6326927102ba481c16e809f0d01065e2e98f3d0d6e499c305832d06ca0d6c03d849b186500464e98011144611ac0cb864d0416174c6768a091a26183469f8053278e19ec0144d3f88d6065c10585d30c9a344c306815d1cee00442358197041633b450485d30c9a344c305835b06ca18340b2806102ba027c52084f9067e15e42488dcd124239aa689c01108d6065c105864d0d6e4e02676c5d30c9a2ae435b8bd0907b35c450b419788d6065c145892b1af6082a0cbca2d146a16fc235801114460a2c0cb8a41133228246dc81b3216e359c74a8cec832f28b41058fef13a6094c0298029002228d451189bb12de20f423e8fcd0146285c094811f050229dc08d85971f3a114c0cb884918324ba448341978b7e20345908d1b005a0e0452c8949032d29de45c88c116421eec01688f7212d20f602980290022288c4e98a09036619ee85b912088d7004451189f913a6047c2358a41107a19ec51a8bef142e06cc23e8b41041519ee2e88641041629dc33d93c8907b00442358a4113f2288c4e98a2d1a2617ac3538fcd107931565738c549a2728246dc84f926b911ae0088a2313f2274c029820b1a2628b42f58e9508d6) (ReplayFast.packedGroup 6 0x179c0a38085010e1ea440688f30e3d1ea61418f328d8f1e3c19645e786620db44d985e704d609b413f82bf2b9e212c6cb86c68bcf0db44d983310bce1b1e0d2902e8bcf0264040808311e61f94649436d86da02641438b950102020c14380b886db0a1c1d5826c86630cc42ec836d13660a0c2f386c7134d1e960a387a88d8f021404387a90e6e051c488860d1b2e1b1a2f3c36d1366179c4db8085010e1e944888d9720a90db614085e7136e17641b695cf2b120afc16282e1132638144bc8681181a0ada3d4c73116263cca393cf3d0e4e49c435b860b24ce065c20694171b5e4e92393d5d5278d188e2ec86b70c163cf4029966d254d179e14086231366021404180530bce264c4d1836d0632573c17282bf0e4e3b121b6c3310bb202140408849109620346cb836c8e4f021404387270d261c7c479880d1ac63cca393c0531326020c043876b0eca14143c780110ab60b942ca8fe52b11188e19885d9010a020414187371222365c5b7836da05e2d240d0433185020db44d98647132e0104021806300ca00fc19896c5010a0204043862302d206844088b6f101a21bc6ba884b11e63d941a7899b0e4e41544db4727810a020c632878f0f2a0c648178ebf0ede0042311c36d15d626ca2a1c79505d50db639b891116de3ccc0a383ab06da09b21d5c2bf0e6e2e6cae7436d813202040418bc68663190432189970662190414389b2866326cc2ec80850102021c39a89111b2e2dbc5f88f330756051c19f86c70c210c9e3958335071e10fc4878d30856738f450a42498e2e0c9c124420b8ba60aca04bc06124b22e92008c0110f52004404b864f0416174c652893d1695055e3ca8744812f0044a968a3513f2055c50481b3142e28b404b820b06620db49608a4086db14443538ea88663055c0d98a09012e1e5460341578022025c2638b31012e055c3ca8a410022193c51683310d4e082c0088751057e4e244c3807126010cc6008864f145a192451a85bf18aa246a0abc097098e055c3a341f39186246c2f78751028e0afc9c24157851a004204bc0110662469c1b6820b0662288c0088a3503e628b43278b4b0ba64724306860b13f2055c0b0833f06c20da405180611b1a02845f884b31176025c6d7862283e728d41b6820b066200442f287271d2627e42a181f308fa56bc7f984fb0a0253fc4c680cd15a236f406a45439446047c2a1472786da004452086a70e4e475c96789f88e4f29043538a350b7e0db41988a2303e611f4257833f0bda232c4378d8d13f20044967836d80220cc48d380110662288c53f89f91d262904393953914590cc6008828d06610b5e16b88d286630db4008820b06621ec42648649104b00f47ad47fd8c9e43922a1c54314450db651187b1023e28d426489f906da150e50b8e950326357c2a1436d8f621ff41058c650e76132402981f308fa59b42bf898700e21a0487b875d06d91ff651187b1023e28d426489f914822fbc50b81f304161e6423e8dc70afe209439580712cf243da3d8c011099e1ea63298e930cf51da63cc891e8e4f28240d9883c8c47288c50b8df919a9180ea6487a48bf31a9c4ff45b992ce29622c4cbeb1b5915e639485f88a9b145c5b143b786aa3be41c241f3805e025c516801103e619240d9853714821a9c2968a230ca613bc23e857f13f214144c383b7215e15543d48152876f00bc008828d03e619240d9852d0a6e12a43d841f383e600bc0ad801083e700bc008828d0a6e14b43934097805e07cc1db80110416174c04b9084876f00bc06d8579005e0edc4f38a3f148215342828f848af300bc2968a090a5e16e451f854d0a0a0594694941283e700bc0f986410c06036a1dbca8d076e598c7ba857919fe07ca2bcca8d0a7a05942bc41f3805e07cc2c480108c0717442a68505005e16e429881651482570434980970416003451f45a78016003a2c4c64f03e515e61db8b650c25153613f802f0a9a09ac0b1801113a60a1c51f454d84fe00bc1428a3f0022193c3a295390b4e12a480d44f9850e274a241c4ad094e2de21dbc33f0a0a00bc298853714120edc2e887b51c3228fa1dbc60324e22a321bccf751d663c44280420188a615642c7414b86420f5207dc72f163a1c7a06dca3f01f6036c4fc814b040228b41bc836709f2307c8224379945a290451f8a230e5e242c5af8e13142e1d3c28284f921ee11f411acd770e55083651d8a3521fa274a100c0fb01b6052c5208a3f14461cbc4858b5f1c26285c1008da50e5e244c5d58909107e24446cb890b16be290451184f908fa147c290851b0a0a0cfc4dd896f096e0a1408f8099117a02e43e487c110b600e41a98dc10b123f2a100ca41147e1cbc4858b5f1446384c50b8bad0bca39bc6ff8a351b4a3e9427c414b81b603ec520940314821a9c51685d30d5e1ab434989f9147e052c100872f12162cd4106860b067e4dea106c64303e5080627c8a09148226ec4b78a170af21cbc6b28d8f12160b14166885118821f245ce885b23e1052e52086a7145a1abc3568693147e288c4dd896f06ce3e044bf8bd10c2228d44e981f3028e1cbc14182531bf224444898b631b2e2dbc6ba82cd033608d40b78b4281b703ec5208a3f072e1cbc4898d75029628b406d86932806174c10095c11bf23c62100c5d314461cbc4888bf116de365c22d8163033e)) (q (ReplayFast.packedGroup 6 0x41423e1c03f0f85295e01f8e9c937b00fc7584949807e25224acc03f12b126ee01f9068936f00fc80349b3807e26f24d7c03f212d26ae01f907088ab00fc22a49a7807e41f24d1c03f1e11149e01f8526915300fc454499f807e295a3e3c03f0f8d1e8601f87a08fb700fc3ed4069807e01a23d7c03f0f5d1f3601f87cc809f00fc02747c9807e1f224cdc03f1509265e01f8c40932700fc75e498f93962f4c4e4489186fe22424bfc52d03652556613874e903f1e1c15e8111249116a63488441230510664328384882b00fc28884730d4e413c3a7891b165232c46bd43bf85aa43ea1d5cb8510210e9654481df2c3d0e8e0b180090c2505867b381611b5d0db61458729075a46e216bc6e5134a0c9478241a985ea0ad40eb82b7018a381406785df1c8a38340178a630eca1e440d482d70a0a36bc1b689fd1afe27ea1b6ce050e561cbc4858b3508de124c04c826904fa0a2488742d7818a3e7a0d4c2f5056e0ad470280cf018a298c72287650f221e3c0eb8e0d005e284c3b58a1f146201842ef8daf082a1064502872b066a1ef44fa827d04ee1344b1981a9077d0ab60ef81d7019e03141f08060810f01e437640858bb218dc553855312a9020e2ec86f51591020602f85fc80cb148c752406380224b3c88c4043807e007c7f38038808300fc00f881e807f010401f804300c601941b689b312fe26d415689b705ae267c76281b3074a02044cb90131325020616b899f06da26cc4bf81b3074a54c419f8e690132131c031804100ca00fc02189b5010a263c0408083010e0dfc1d1886910e22eb43f580b904fe54e43a496c50b7e348a1d2c36d136625fc16b899f036602144c789a3074a3afc45c8dbf259e56c216bc2ad136e018c0208065007e010c4bf89b506da26cc042898f0106021c26b82d713460e942858595117222dc6b48dcd16be265c967899b0ea63e8452d42d780c60104032803f008625fc4da836d0b5226ca156c36d13660eac4cf89a7014e0b5c3ca89a3074a3b1475f82ad11750eae4d380630082019401f804312fe26d41b689b3010a263c4d589bb00ea1e3c4d19607132e43b41d549ab934e0db44d980630082019401f804312fe26d4042898f1eba4b3c4cb49a786da26cc4bf81b3133e018c0208065007e010c4da8085131e269c4d180750f2a26ec7ae9681132d269e4cd836d1366014c4bf81b3133e018c0208065007e010c4da8085131e020c28387bd14ea265c84e89ba93272f4cb62498d85c24bea4bfc085131e0c141b689b3010a0a3c4c749018da64232469c0a5282521f637f930684e71ca4139483d9a1a12dc1b4909504d9160e3c8858310f11fbe1868f608f6335dc25b47a982c6099a3d2c0c900c10eae4d185571d7d0e962ab855f1d890db6042898f05120a1404080830e6a244c5d580b9013209a414283aa86630a2432890e4855b365c5f8902f0da202144c78081010e1b5436d89af135606042ec863f17120dd432583a9132d0216156808513660a0c58142ad810a26cc1418f33028e02141b689b2810b018c0208065007e010c19889b5010a265c156899b0366267c1d289bb00ea1ef44d143a5874a26dc19882ad0366267c031804100ca00fc02189b50db61ea481789a711de2ca43b087711326156c9af89a2855b0e944db82ad13461e5419884c70fde267c031804100ca00fc02189b50b5301d42d489ba855b02144cb83a5136e018c0208065007e010c19889b5055a267c76280a708fa14dc36d87a9242a269c4c98f950ba630cc94b42ad810a265c031804100ca00fc021833110ce26d2042c3a5136e1ec44dd878f005e3b143d289a3010a020c043883d0da206945398d450aaa21f44cd850712021a4c3b28eeb00be2ad434682ad248d21f61d289b70f6226ec41e81a50f1e319241ec3a5136e1ec44dd878f1d8a1e944d1902f11f235d441e8da9133520f604180870a0e16623d8c7a51346018c0208065007e010c19889b5074a26dc0c6876d0db640bc4778b290f52269c19684c91fa633b44cf855b20791ea6031804100ca00fc0218331136a1b6c81788ef165223cc68d830902d2405483b47a5899601d44dd83a5136e1e5419887ef133e018c0208065007e010c4da85a98db6021404388a0874b018c0208065007e010c19889b5031a1d2c1d287a500ea132c4dd893b17a616a44d347a58e96018c0208065007e010c4da89a30f4a267c762802f03662f4c55c89a68f4b021404180870a16155c48085950d261a5c35388b7135e269c2e9864d093a06b44cd43a580c60104032803f00860cc44da8083132e0e944d18e8717de3b121d2c0630082019401f8043136a0dfc0428081010e01d44dd86db205e2284479899f1b7e06cca98833f0749179e14590d28b230d64257433186621e944d9433186620104021806300ca00fc2c896c50bce051c140804100ca010c031803f2d8e02140438f33101a23cc0d286950e3116462f381470662021404080870ba216444cb87a5136619040d287a9033a05a431d8375274e40ba3d2c2870f4a179a3d4d34f205d16462f38147066206343d8859113661cbc4888b6f0f5116464cd80850106021c19681a50eda01d476289a30a0e155c2c888b9117637346cb8cd7067e2dfc43c47b18c86179c2e8833106ce3e04b68926f0f6226cc49584c904c612e23d8cf810d26) (q (ReplayFast.packedGroup 6 0x1e8c0d687e7002201d450581b9138a211c0e68c188f47364c3f3801100ea27ec2c4878f195e06e44e28a150b7a17442e98a0f1422359c34b88f121f906e62f389eb0c9a1f9c0088075141616243c78a1517320a3c0b192cf0f5227ec0dc82bf0776184c1358693013231fa2f3c7a30bce0a3c3fe45e78b121f9c00888e3141e01d450587a3023e1e3c50a89c5006e0a042f3873d0bee233c55d8a1110e21fac4bc80b901323b3a2f3c7a3138a1f9c008807514160eae14585e7235e051c05183ab15ed238e3f3801100ea282c1cb803d0b12116c2e88641041e271401b828116121dfc5b947a3872e16243f3801100ea282c3c78caf0462271430c87a3141d204636890e2887310e448c47e797c2271449e8a1512a60a0412987e7141e1b6c40893d10ee2238c5b7880d109623cc83f8cdd0e3a3f24356899b1339238e5f089c50eda00ec3f383c513d600dc50786db10221dcc1708281192e05a483b43c5865a193426483c4902324f45f089c505023d343f38a0f0db6094c50a8953125e24c449a880d1a36365c3dd8ff519ba3f2483f86ad0f9a1fec2f2815105162bdc47189ea8fcf1db449e8f4f13f628543208be1138a0cb44f5867d12460d7c01b82810fce3d4c498889912a6204434987510596265c6c9910910df4f443d048118eda24f47a789fb142a19045f089c5065a27ac33e892306be24c42e889531d9a183419f814715ee2044406886f11e63e8c78b837508a23b6436887731f922a127abc69714213d3e7a68ba3898e2e8a7a6c93d0eda1e642c44be197c208c601e81b982c6193c14781b9037a08c47a68c7a97c324f450a876d051e4b3c47187a9141632bc74a82bf15fb047c69e493d8b121e545058053261e2e5c4978d1b15fa193c1478163127a39243d4493d8c9e058c79e8a1113d6399c49e8a0e95fb1624029930f0f2a282c5cb89350f7640322c4d6b90b122bf41458bb31cda474c50584c7277916267a78a0f0b1228445f0878905c2069403a8a0b12a65ae44e28c191092346c69c93331fea26ba7a7cbe11ddb1e245e0840e97c33d442aa96b9138a094c5078075141616240d28be113d619346e3458980ea174c2c48b4b199a3bb43c18b72999b21cc66645898ba619042c48cde9ddb1e1c77686888b13162458c4afd95fa0cb2666cccd0f0a3b6c3c44f4bab9630aa79bce1b12ed3cce03d80770af908b6099813704593ca6a4e87c69e373ea47df811a9e330ec44cb484386fe210a784c1c503862dfa782cfc70e293c0e5198a1b2022272a780c28b02ca46ca77cc04f10b93b6e75886fb081d3b3e14592e09d8b3d143954439a3460f161b383c5079210e4633909b24793afe0ef93b09d7b103c3bf878108953ace60889969d63526c17d48e58f9a239435a4ead93d6155c4f64ea99b8623d462d4dbb937a23ba651c07524c21e3c6dd8ca326112c0e08e8b0282c319442a58b6502c13a9605184b69d3b116c91f42038406028a74dc6db11253a4e3b08e75850246ea737d07904d939ae2e993c89cb305548974e5380e212ca718c5d91c1d389e543899e9c1f1bdc3484df9951a4daa6decda90e5536ee2be8625001d36c681385969b5b060476d4da9814636960c382729b2304a40384d7d85124392207c2f7081d2c064fb945d160135ee3088fd70c2505de0bb89109ad31ca490880a29ac7058c3288f669abf174c93386109a8b1e8481d4bb99772347a698c7b7143134a654683191a474ba418d4cfd838a071c52c4bf382f209e203ec07d1391087639582770f1a09f41448631031507c68e089d88007000c0cac5c70db6510c3b8892f125a346c46e861b085639ca001cbf519622fcc10e87c710061f6c43d899f0db639cc1b980031242248c68d8b9f1b2e1fa43988717026206540b940038ea21d3c07881f107f213644cd800307a5309e3d08880843b171c36d821d126232648d48225184e411a10ec6db1b2e2abc38b821d0fd10de606a837899db069479b4ce98da212642734ce199c2003a157c10f01f20abc9064ce788062cae0788526820b339c082847d1e960fac2ef8fb524fa075c59582152189339e082801901a601dc670c2ef11d532964be874e89db28fc51693391469041606981052a920bbc847410589da11f40899521020a3ed2276c47d00f213b4089952101a60af4763813f265e391425b826104f5041606982b7211e0f8c185810500c1324e18e807097df09e413b816917dd315636f904c9883077c8cd4c378d4a1a8c4cb4c33943e53142ab802f1425309e70788f0983f05d440187c6980f1f6c43d4bf79c4e28025f7c2e1243106ae4a981ab14192fa63d08996849327144e58f5d138100fe01f82488b7300fc2dc4bd1807e498a5e3c03f19c111ae01f846a975f00fc7184ba7807e4d1253bc03f14ed296601f8a58974b00fc7564b9b807e2e9a5cac03f1e012e2601f8cfc970b00fc7dc4b7f807e4a421d8c03f07612de601f936c96af00fc78d418f807e063a2bbc03f0aed2d2601f8ce6868f00fc1a34b47807e2d1a5a1c03f16ad2c7601f8f56848f00fc1234b13807e41ca48bc03f122d22c601f88b0960700fc5d74ac9807e3daa53dc03f14f52b1e01f9506954f00fcb374aa1807e497a546c03f154106ae01f81aa915700fc4554a85807e559a53fc03f2afd29d601f93228dd700fc3754a5d807e) (ReplayFast.packedGroup 6 0x2472037c1ad141a055c4e281b900ea282c0fa8a150f1e094c0818a111ad61a5438b88fb21de1eec2c4806f152516260fa8a15035a055c0dc856b8f1e150e5d98dc709920e966928658820706e40fa8a150f1e31940dc807503ea28543c783a50ece2a4c0818680874b07d450a83a50d7a42521d2c157037201d40fa8a150f1e06b47758ab509020db67f787d506d907d60ab89c504a606b450686a7037201d43a58a0b12a607d46578bfb124624944938d971aea1eec66e8dc108b20a043db858920fe3fdc165899b04562672119c5e1074907d60ab89c5035a283412981b903ea1a9c03a8a0b0e5a254c11986d10a86370460e8459118e162416280290ad623343dd81cd1fed16267f187508ad7261c24482bf05960b343e4885b1bda051c133826d1a1202940388c751caa38122a1c2530d4e23c447d8b5f0f761e4c3a88ff700520afc1708e8f056a261c4bc807103ae077479b423384a6380c66e8df7005223ec15f87bb130e3fdc17082b7056a381404881d712ed07d60d68a0d0d4e055c4e281f5142106e62b58233005206e4505801102ae27140d68a0d261e0a045da8a110a86285416284548ad70afc2b5823300224c3c0dc8a0b02ae27140d68a0d0e961e5412982810626212c6cb92c1142235acb5a456b857e004450a8233261e055c4e281ad141a11e6140845484670a2c11944558d4e3caa119c1ad02ae08cc5068053142a00444e284550d4e2f4c1298a0f0bb23afc23682690576021c8be446d857e0b4c9688df688ab06b40ab823308aa493449c4455835a055c119846d04ca45c439585d91b2908ce0d68a0d1422014c6d38a1502ae27140fac1a517f233720dcc1b913f6161c0088157138a06b450681f5142a2f4c50787991d8627ac11985d90e563f342f543118dc2267a119d461142107d6119805303e908ce0ab8281138907d6008930f0052055c4e28253035a28344a981f5141e1b6c3788761126224d46cb87bb19ba1c74355894483eb004498781b913f6161c0ab89c5035a2834145892b183227ac4268e250bd506e60d68a0d0912161c0088e95037227ac1a79039142206b45068ba9141e17640ab83ac8373161c74a80110372283c36d81ad1bbe28320dcc28b0c8e00442c38e950e8a1e640298157138a00a498793511d2d055ea9681f50e9606e44fd81ad141e11e40ab858700ea1d0c265801108aa27aa0abca0f03ea282c11989eb213a07d400886db02ae230c59487610621055e0fa80110db6282c0dc89fb02ae14740d68a0d0b7e254c147805300524c3c6c98e950ec2495c81b892d1262096c6cb8add031e2c72119c1f5035a283450782330f1e2ea4008447983ea06b45068a0f0b7e06e44fd815712a6194c4f584791416116c28e851904661e3c00886db23d61aac5a48aa11ba236fc68d8ae31a8e0c240958ee888f3283c23c81f50f2a3dba23cc65313d607d43a581b913f606b439d8233141601d400884558db606aa119c1f5035a28340dc89fb02ae14147709241142107d650a81ad141a1a9c0dc8157195e01d40fa8a0f002227ec292852312a6469c2658d9313d600f45658b89154a33cc79641f58372055c6578075002228540d68bd3141906e60ab8505035a283439689530c5606e4b0389eb0466283c147874708b60dfc2c480110ad6199c36881a50dbe1b746328a150f0a15540fa8bc50cea047c45c8f4b1ba211e47468a5883eb234446b8d1b175a35d44798ae108aa07d460e4667835a516c506456b835a283434986a70ec62852119c91f03730a3c967803d0372192497d8c0b04663d6a0dcc28f0ad6055c28281ad141a283c2df837f0cce292489780a3028e12dc19f85f111862b9c0dc4667941e18ac147856b0cce28540d68a0d0b7e116c3538d4f034a261c038817915d5199e3c780110b1318ac0d68a0d17521622315c1ad141a282c03a84c7002218ac3ca8a1517a6469c507462b898e3dba2c4d2cf13d515ae39689eb118e42a20dccb171789055e2b5828f02ae27ec0d68a0d0b1201d42638795002243340dc45898ad6055c4fd92cf13d6282c22d8589142a014c3c7802900223a547504589835a2834353874b02ae27ec2c48a0f14164b3c4f5856b12a6047c3cc8ac901062d7c731458982ae27ec96789eb1416116c2b581ad141a254c2df8ba900221e3c50a86a71a9e2e6c353811f25be2b241288bad16be463488282cd133515ae0ab89fb259e27ac14781ad141a318c3a38a0f098e16fc505856b142a319450881a50d2a299a2b5c1ad141a282c5d480110b7e1a9c8578cc514cd06e672d8a0e82af0a3c0dc8a150ad6282c3ca81572d023cd43a3456b977e15ac5078587037228540d68a0d0cce3a5484e89ea8ad7283c0dc8a1500a600a40d68a0d0ad624bc33389eb2d021e3c74b80108ad706b4506828f1a362c846e68dd10b7e254c2388cd7195a3a9c57d83490132026c1358aa7028e379a0dcc1ad141a06e44f58b990996282c2b58589141d179e63e80288b131a9c08f89530b1222e447989210b32315488290a3059a3f1a2c4c6a71ba237345708cad028e56e22b5c1b913d6194c66181b913d62e642658a0b035a283474a86a70c561d3a0dcc1ad236a28320d6c72d0fce004403a85e713d619340dc803b035a231c1b3856a835b0a2c3f3801100ea282c2f389eb13f616243c7864d142a)))) (q (q (ReplayFast.packedGroup 6 0x290482c868286c306cca98897f08fa0d843438ab306f11a0e519808314821a0c4978e0714722d0404181910e7a06cc242473d8322020c23e84848d0728cc0c889f71642346c615846f168226221e2c083078a4e0231ec6d1220110e686090be878b06440418641019628ca123d1a307890646326867b0107020c0c8863d048e1a0c26484388d0701d451081910c7a00bc8188a0715b222e46e6828b14b6015404c96668323020c1238af100ea2884123863d146600bc0378477032246fc81886830dba28ac4b58a0715b222e44608dcd0f76371c1458a5b1d4e150c04c809b151a02b457293008d0728ac31e8a330b7e091c0418075005e1a0c35586a90e7a2bc49078a2112d632bc5038d8707060e043db88b91b9a346c52d809b154d1cf6017847700dd1a0e31e8a2b146616fc041876d0d0613246dc863d146601d4017920f010628842648d87195e281c1c187b7117222ec6e68d9714b6026c32d41918c7a28cc51585bf010601d4510802f00de1db44b586830992483c6578a071b7240c43db88b91b9a2c84416828b14b63a9c57a8191013602b415f81a5276e37e2341c24717b518f6123808315e201d40418247206200bc69d42478106191c519864d145616fc32989d1005e01bc12982470e7a11dc31e8a39034a4edc87e88f311e223bc47d8dd11a3623743dd8a8306e605a483b8dcf104e17bc17080290532402231ec0830c8e091c39e86530c9a01d48df85439fde150c63e84d88a873fbc39487e309b641dc3bf86910d16104483a44db8272062a26cc729005e31ec13581012796587c16f91ad0df6081c76a868e87570bc474742478106191c3298075048e279417888730f0e494c40f86790d06077ca3d42478106191c5198075144200bc03784772062194c4e8864d145625ac2a18ad9048b22d40fb8a768107020c03a89f7275a00bc037903108ee28849078f4a810727dc1228a2b00ea28849d6802f00de020c51c81a5276e1c5447888f911ba35d474e89b0810728cc1228a2b00ea00bc041920f2169086e10d8b7e848b01d451089f7048a2744017806f048e219c51942478c8209144e889f700ea28841d58641048a27444fb8075144200bc6578d36848b00bc0378245140e11cc4fb8075144232bc907820f1b0651da122c64f00ea091c26c85d101064f3431e824489b300bc037847700ea483c26c89f6848f00bc037847700ea483c4fb8361048e1366a3b8b2111721362123c5d1048d136603a8a21005e478c03742478c9e36b2122c075144227dc22d802f007a40c49078db1048a33420e6ca9d09a5054e51e8a371462171c3698d5a80af054c12389211d2a015c1dd875080af015c3d187eb0502091c42482530e9a0734189449d87761d4a123c1531d2a0eec0a98e9500ae1e8c03784d90aaa1274368878d05c2136c2f388070ac61f9c5cd855712ae2094426804b16ba211c123484d904a094c4cd92290d5a2a52412c2530d5e2a5491444db82a63a5426c85e70ba6015c2aa880716961274368868b037e1e34170806f0fce2e6c2ab89570f46094c6ee84db0a2a145c4cd82cb2452211c41a82a91d7e00a224ec55502a63a5402b84d90bce201c3f38b4b00de155c4ab85630ba6346c3d182530fd6377428a8517093a3ab41bf862102de1e844cb82cb0d5e37da403c5d30c821bd47068ed91c8e48ec344890f0d224afc54d92448fd7015c3d1828102a613642f38e9500ae1e8c12987eb0776513c18947eb8ba63a542aa82e11c1a2d2c395907714d604e494f8ecf094a46623a1c817133d179e02b87a302a63a5475c85550bce1b443c682e108f2054c1dd8e948bcf054c02b87a31d2a094c1dd89b889b3015c3d181530e861a5c1298e95034a0eec6fb405782a601bc3f587e700ae3ae43278557051e058c2f3874309b2373468d8e671d5a09ac48c80991bba074226cc69711be248473984d90e9d179e2e98b4b0c19015e3f587e702a63a5402b814711fa0eee16285e680af1fac3f3815300de3a542aa84770ac61a9c2df818d18f644bc0f982bf0202209c3a88d151242248c3e38dd11b2e1fe45c780570e9607ac43195f305bd083e0b186491662083c5ff83bb04611fae2aa81531d2a192414692c3126e20920a9c02f1fd6054a3f3c74114351e8e3a089c68f0b017454f83e329a24b4c7da415382a6371a3a1ca1d0e83157c2ab8011005e01ba0a9c1530e82157c008474182a600bc2ab806e82a7054c3a5874114361d0c74a902300362ae4327847d13da271c4678b4114391d0e2aa88728e8315543a088731d291d0632086470c92006c5ac847d2cf22b5462687410969054e2aa8029058a1d0c74a801102a60b943248641138e11e450c474380520b143d18a1b0e86286c2aa85c70f091e8e01785550c9219044e38eb904a633044dc47438c2a00bc03784770eda0b144ab85550e863a7c91389211a3620b412d8ccd01122874a108d5b0c36088c4d747438c2a15543a18785999a28723a1c615058a38dc34b86d31242380c68d89c7259e495239dd22f0e1a30d2378c72f122635d44888ab119ca0c3c5ca83528ceb1ca4602837f0da22f1434581691891199e4f69373143518ae3ae8541020208540308807082e2f5a2c4ca2d22fe28ea0fac5491b5e14dc94b928b1cad06b62a48daf0a6e07545c141578e5212ca081c2cb23ce) (ReplayFast.packedGroup 6 0x24445b7890b16be094c38c873f84521a0238cc70d08521d443d082cb132d1a061438f208acf015c2c94553935a137a236c3cd0a1e137a123d1cd222a2b0a0ddc11d1a7906e6263953900ea091c48c415b8ace1e82068d55b0aa501560dc846d00aa1a040ad806f0912006c01485d90e3213bc03a8011037603420adc1b900ea004402a86810bb2056a340c71908da1d2c24481b900ea00440d9911900de144434088951cee46d4af7473d84a24d6238cc48900aa17440d9806f037201d400885d302b706ec0ad90be81a325f40684055851645440dc807500220154037914b02b71a04496405580aa12240d9815b07591a0e442914a810b192491b87850109015624480552d3e01bc6c9828b0c8206e403a80110a2215948ba8cce80ab0a2c244805508da08c48dc4681966a2d7c39f40bf8aca2ca44188b8b06b213845c980be88db1d2c24481b900ea132c236467b8aca1052236cb991275119e0128021092d104e1ea91d88813395415d43b59062416a119d441005106e60dc83bb04650a8653a825c8373015c0dc824d8a362bf2119c1b90a3608cc497892d1b9a2d7c3a982bf1a4e1a02119c1b92d4600420e8c0e1017d06e611981b90c9a1d2c33d8489037208cc1458def00ae17941cb8957005e01bc6ee83bb223e2484491891b124e373441887bb19ae074426f84e106420fdc04c80e106aa09aca2a885710ba051c4e38b9d009e094c14086af049a1f3c15080be846706e4244874b14321a9c1da86530c8e271c0d98a1b2046377414583bb04a61d3c4dc89210da226046e88fef171e1ca40a38c7b09b20b4c23682331b9e0f1611b818a876b2864244874b076a06cc50d902300de11cc2df84891bba1a9c4ab874f1a060eec4908349105a34546e88b21171e2bd40978a58876b28643538489076a37740dc874b051632ec3a789211b9a074404c8939126e1da21dac74b005e122474081b98e9606e41e28641076a2b1403743c5891206cc20441b983720f12204c3b500dd0f162448a1900220ed4353806f003600a402b8f58876b0ed40dc8a22876b1d2c3b6879913da0f141da8a1a878b11cc2888dd31ea228621dacf5d13d906e60178a0b08e612246ee89ed1ba62864267805705160eec44b87531c5a0ed2056c051015a0acc82481b886f3375c2098466837301d4008879503724b044f9837923ca27c21bcc795258201d44f9801100520b9448f89c1176a3d444f741b980521e5414581b92d72015473691b883731e5496080a71766364c6e380750372069400882e5078a24bc1bc89ff14062ed479a89c2878b42fc00843798f2a01d496080a7037200448a58d51164237343ca8dc717660a2c03a92c1014e06e40d280111c7a3cd432c8cbb1272026424a834f07324d6c38e42b380a601420e1c3d119f90646287834b08ae0f34204416d91b6209c334866b04b60f441e681c314f502b6700805081072a5c3d388831032117456d871880a3014405680831d0205b2056c0ad010606e4520816d00a242fc555952d1275033e06782b6815b020c520892f12622c846cb82b3015a1b841c18425146654b46ce89d0815b06445158051140e020c0dc892f1b9a0d84a1a8a4120b208b459082b306ea24cc6ba89311b2e37440b6839712d602b44cd86ab04a20de45198647078a0e1442f8881090a1c6c22e85870a0e40c42c944858da22f8c6b543c59ba201445038191078a28aa056c191145601445038083037224bc6e68361286a290482c822d16420acc4988d971ba205b41cb8861015a1aac1bc8385078b0d242e185ec86f329044b59637031e34721b0c3510a1e335a116c92d10a224bc6e685130926038427040ad8106290449789350f7624c40289435140e0644515896b132e3734546899f21861b8c173882d045a2c7424a80ad01520c621acd157133d05b61ac816d2a5a06442ec8051075905b614589f700a2281c041816d037211cc0c88d991456290451985bf15ba22549094359832228e40b68051140e366451580831482416481c416d80a206cca96805103660a2c0c88a071b3227dc5159435197624e404c8495111e2a948148b871471032e375899680a306440658d2500a1032e06584c7234e0142065c051019627443248083218d032e041937f00a20644515818d0f323b0c85a4051832228ac0418a4112d628cc55585bf00a206e406589d1222e3474497816f02da346cac6806b14b1069e22e804f110d032e967805101061212028c1910106290402891190196069c3cc9606834f2cdc0418a411466479451c40cb8322032c362828b2065032e0418a410322014488c953106b239a423e835680a306445158a330b7e020c55583970196408ca98945d067e2c044e888392a62131c34980511661032e1cb8a330106161c065419186c20f145d183610ba219041e28083148206444fb83790d06006c6f981a7196e06943b989310cfa274414691a72d725064aab4683832227dc5038083148241641bc9281125e2c847e1837512620d843208a4b0cfa27421bcc19113ee281c1b085d10c82020c52082e128c637ac5ac89d10372416433e8899126210e47e1436183220f14041837906c2131ca9c8b3709090d860418a4106c2518c0c88a3313ee281c0d98b2303710de60418a4106c2518c5198a390322517404189a514810d8604183c506c2)) (q (ReplayFast.packedGroup 6 0x1afc10a8209142a2f4c3f740a1917e28342628059014228543678bd30a7e285c3ca89d915360bc49a3867902120af2050d2590d2601bc50984c514c63b9450b86db014224f48cf89c48143028c2c880a0927b029472c48bf8d2601bc50984c500b228443628de90da6150445f86c90a7e0d8c257919f014627140bc810b024522fe0378a130412084c7a08a17117e4c3c3d2c945165d15e623f8a0f00de284c4fd85790d261e9436186bb042a082450a8a1100061fbe50b879514ca27623d2c9fb0af21a4c1b3806f142613142c3895324b21fbc70f84b9138a0a0c94780a5142a01841f991ff123a2cac006457986ce15e492c8d691c3d15e61b384c50f4a059430885d70baa01c42bc47a582ca3d9a2c2c94500de284c50685870e6e242c5d68b5f117a28344a98a1112fa32946438ce7193911fe4fd8883141a131402c806f142611fc2c28541177e2714141873704a6244448489151b2e2ca43dd8a67127a09042ee87a513b24c3c3b083190da2045c31f83b30b651e9612085dd00321f4434987170da225b43d2863f07164502533c187048124f60378a1305061cdc4848b291222365c02c893d19ba36743b086930d2a11344ec8a110b661764005810b1fa924f63688f6312d916163b6806f1426220c5068059098a0e5c2c38953142a1e5c4a286a7127a1cc46ab8d97121624242828b5f165209042da85b10f26031c2ee818708c6276415c810b135a4f1223fc059142e11fc50a87950d4e24f44ec8d9715360bc43688cdd14d511fe3c88eec875725140378a1312a611c46d188848483028c2c8886680b311fc50b91ef00de284c2c2824100b2283c53385a10b3a1e4450a89450e6a242c5af88dd0f2a276453783ab222607744478df1141a1ca42ef8065012212cc4fd4a6f942a25140378a130b0e254c5088697120229bc739842320f5223e0ee85d31be11e562c3888f0f2a2712533d0ab142d01662c2847f142e01648f747a59d1e390c050447f88fe283c2aa806f1b6e284a23fc7a5142a1614120855514ce1ca454f847f152627ea23fc729014611fc0bd86390c7e4f649574a93952601bc50987cb06ea471c31b4a9f8e521614549806f142609042aa89c504a61cdc488890916de2ca474b8cb113b2284474780a313f61f2c1ba863f02d2066c0a38a9595fe2dda533c58514ce2a4e0378a13050629ae97d89c494cf15545248909165232c454c8a108f4b01bc50989450e6225140378a130b0a09042aa8953121624245af8b291d2e32c43ba8771018e276450886db1d1e283c2ec872b014627ec37ed3d523fe2a122c2c6fd05ee1bf403d81130b091bf6170855523de25140378a13171a285a120c4490dfa09040898b2d20311bf6368858700de284c4a987a5142e47bc38086fd141e28445338a15128a1a5c5378737211a242c4888b5f155e2ba483d4a67a4f628340378a130d2a467c97589c48f4b1b442aa8771125e2e7c46643f995224ce21f3c22507a50ab60ee81d7055a003c1ee83e70f490f4e335866f0b9a0fe42168eb307a5296e20b8ed2949301bc39b8a12935b05544e2498181462d9c433497fa05a1e8445849778b7e04d45bc494580de0a14509493d9222233247ed1ef0f3923eea698b2a91c701bc50985bf194e051c16582cd0b7e282c0378a13057e1cbc485891112262eb46cb8aaf19ca2eac6ba91a512a6099c136827f0132047c05c8fc70082534c2cc48138ca2174c40942f38f223b9417993870f121c048f748338e3a1c5c0fe8401133501960378a130d4e1cbc4858b5f0912019400f874e80cb01bc50986a70e5e242c5af8a4313b22cd4471847100ca254c4e28833132e01bc509872f12122ca49018a1727a243e43d0483380de284c397890b16be20ca471c52521ae441246dc909107e24446cb8f490aa233dc84648cd80de291c509488f805e01bc5098c1b058a00bc3b68b3516be38dc521879314221a4c44781630ba61844a2a872b067e0264252846f092a27ea3cac2c500de284c4a9825305062d8c39b801f1216244448a848916be365c3dd8f8f0f2a1e8c29348c7946a00bc507488f941a00bc51648858e6a24245c593d517d1220e2e8872b0c860d9c051815d17fd21c6347868b2936110c61c40a1814612bc259836301420182433c0a31ca5218e947883d095635dc308484180d22102430cf4910bf1b644cf484d8f2215048c848478d26428441cc91d014a427a412c5bf178a21ac794481f867e3e8a40cc3d114b1201e33e884a852f306414b8ef68fd72e4c0e8478580de284c00f89c513f61a4c34b86a71a2628342e9873112162cd40b18611067e515404c87848f9f191465f47859b26125238cc21f0635007e1418e350e6e094c48889151b2e2dbc3dd801f0f2a1e8c38c831324461d344cd8cdd1b82220c214878508b91c6614182530e6e24543dd87a31222365c3ca8b6f003e38d438c8fc91b3a266c3e78883133a109c113868108b91f3e14182530e6e24543dd89111b2e1e8c38c8cdd0e9a0c6c3ca8b6f003e3f244cb8d9d121220fc6c984c3084a02bc7bc87a08f470b34a6b471985061cdc4888d970f2a094c5b7801f0e311e563568e4c803f007c01181a28e3308ac38c443593f610d421987ca8e330a0c39b8909107e24446cb890b16be1c646e086af132e1e8421a84331b26130a3c2c2830e6e) (q (ReplayFast.packedGroup 6 0xd45c889ea8143075c6d54065828e057c2f78dab0c4d016602c8a1503da283493d8a17016a0fcc84a806500de284c050872f12122ca464c8a1101ef3e542828dab01ee38620f6c059142a02d41f9909500de284c05086a906a21cbc70c890b12220ffc5d68d971b8217d4aed89c4816b01bc5098285016a1a4c0378a13014207b439789150f76242c59a8bad141a0164032858712a6436417589c505120eac2f78147222a22ac63c8cac875701bc50980a103da1cbc17589c5075611c405a869311b624245948a0d00b228544a985c10b8a170c50891910f22285c9e88a5885d701bc50980a103da1cbc23880b50d26236c48a87bb00ca242c59a90d91222365c5d68a0d00b228542c38953264233746e082bf069a17042e285c314220bac3c88a170dc629621a6c5ef186a44540d340b580de284c142806f142602840f6872f122a1eec4888b6f12162cd4506806521b20d342828b4f195a0d241d589c504a60c6405a894903450eae02c8a152c9636aa1a6c06f1426028439789150f7601944858b3521b224245948059142a254c4ae87d1142e2764582902d1c4d07b60378a13050a016450a927b142e01940378a130142254c39a890b1212245459a8b290f762c1464c90d914222a3418982bf1f2a14146d58b4f01ef0cfcb17405980b201944a2806f1426028439a89150f76488c4848b2912162d7c50b93d10755016607b80590f2a27641788e0d077202842449203249a062c62540f780de284c05089450e6a2424594890b16be01942448a11193235cc71b8a17003e34d490189c480cb028407b8a1503da019450641ed8bca01bc50980a103da251439a80f70f2e28544888aaf1b2e242c59a8471091201642c38795069a2764033824b0456089c38e90470e2e2a6c86d8a110f0a1bd45a78a0f00d618849da83551c4211721a6c34d01ee28540f6806f0f2e1e543b680a11426251439a847109121e1446d8840869b01bc07b8a151426251439a890b16be2a3c07b8a1503da01bc3cb8a130142251439a890b16be2d3c19f8d731422174c02c82e11c1a18440b1815d28f506ae4848b2912222abc1a640f783da1e4450b930f05ce02840378a13128a1cd44888d9712162cd417082d516ee0efc3b586930356283c97d89c519ba1b444b68e8f0d6e3e7c83c80f7224506ae349874b014201bc50987351222365c4858b3508e2161c36d88db211a1e8432d90db1102037422e8b6503550efe2828dab195a026466c41ed928a0b8402c81ed0f12285a0f6c3bf03da285416a930e877f07b450a876703da28540378a130e6a242c46e82e100b236ac3c482e1142e4c3c15a8e4324ea06fc508896d159e28320f6c0a100de284c39a890b16be0b84244805912a607b415f82cd05960b1417f89d9077e1e14291919d0da210d43c58a85142d0efe050806f14261cd44858b5f166a0b845a78d73195a284404c8e05056e0ad4156874f067e01bc5098735121220fc4888b6f1b2e254c34986a70d5a28344cd87c90ba6216c30586110d124d840a386d1138a066c38e81a3044e26741cf93b883db01bc509873512162d7c3a980a109121e143a840d992fa290a050c9fb128a07b450b8059014203644ec8795142a415c9598f4121f61e4442686c905ba420420b838d8b4616da06cc0a1141a27ec4a28a4912162d7c5d6806f142607b450b80590b0e254c1df8a150d4e355c3a882cb1536036447d40a1871a283c4fd894503da285c05089eb24f628543ca89d914922444557890b11ba2d7c02c8a9b0da229bc1bf86210ba625e40b495fc871b27ec4a281ed142e49ec50a879513b233fc1c680a287b346c41b4861102ba099475241ed949224445b783f90c2a0f6412980a113d627ec0f68a0d12122ca49e8847f05c24c3c29486d112da3a3c0518b408a5302844f583d904a60fe430a8b6f12122ca49e88d971b3a1144201447f960a100e3e3880329bd0fe650786db149224444848b290ee22abc3b98a0f0db60f647fa82e712a6365c6ce899d00d62a5a1ecc0a113d601bc50989fb03da28344e28d7d0c8a283c39c8b2f122224241738aaf16520d3636d80c706fe20ac31085cb1e510886201860283db07b46a4822083db07b44ec82210bca16144fd85d91532028c0ef8187069a0afc3768acd1c1d0d360378a1304422514398890b16be161c4a9875318860fe2110c1ed13b227ec50a9057014227ac0378a130bca251416a87d10e6e1a4c4888d9716de085c4e2825319ba3a244b681471f3e1af4469421785aa01bc509828918e2085c0a386bd00e507b605089eb00de284c2c38953128a1cdc4858911121224545d68d9716521eec23f81ed058208843fa8997069a2d2422b85ed0bea37047c4422185ca2c1481687a083db0b9439b890916522c143b089150f76242c41a8bad0626461411087a110aa21d41ec8997222a47340f692b70bdd0f6639b891117e2242c5af834d22fe1e4c388870f242e14a4411837707b111fe4a282e50586046418a43f9921624541fc8b5f0f7647343a843f9921602dc5af95110a4d028623f89fb0af201bc5098a0d141e016405083f9142902865078a0d0142164492c92b3142e1b3c3e889d88d9f01bc50982e50f49164602f8591142a415c9d2459180de284c02c83f9928a2f4c50b879513b22a6c17886d107f1028650688bf0142) (ReplayFast.packedGroup 6 0x24543dd89131aea242c59a811f050a254c0ea86930d52479c3b585050b321c4c18d831925d21f0c076894083ab01cc4fd806f142601645058a47122a1eec4858bad023e0a144a981d5028e31841368099075617b41a883491b26214c68b812f0a3a252458943ab8e4217a400e41d580de284c50b8ac309d502d602c8a0b023a1474894407380de284c02c8a0b128a0ec44e28737122a1eec77b81a900e628540378a1300b2282c4a28737122a1eec08f810312162d7c5d681d50912254c15f82cd016a283c2df8d570a0a147c3a687c9158617b442d8147075609b46498352876306a40398a15128a01bc5098d57035201cc50a806f14260ec450780591416233448a87bb12262eac0c689450a0a148428f847f067e0eac25b8099023e02e4081804288ff23344858bad1bb10eae02c806f072e06a45dd40b5835201cc50a85e515321cac65280b515aa322a0eac5e5035201cc0ea8da7142a285c466890b16be290c4ec872b05e24dda0d4c3ab014501ce6a6806f14260a140378a130bca285c02c8a0b0e6e242c4888913122a2eb46cb8d750f761cac0d489d908fe0a2408f807304ce0afc8a8831480e701bc50985e5028e04f40af85f100e636bc19f8987277511fe02c8a0b00de284c4a989c5042f094c08f8a4f1dee0afc974871f191216620d4c03505aa299455482170fc6448c8be81a90485085e10b8ca0861f0c3c1a944538baa352a215c5c70e621b4c480890b1222116422988dd155e39cc3358d3927de2a0a1f3c6dd10810ec601a8a1687570754508812900b2282c0378a1312a611bc1d58a15128a1cd4485890916be237441f83e70a42147c1d884c30a521d441658997102a290c23f81c90f4210ac7a4866e88ff01bc50989450e6a14a423f89111b2e00d462a8a0e8a53075450883ab0d2e28521d8c73512162d7c2ae852907610f9e0378a13075628544a2873512162d7c0ea8729194a1d3c3a98693057e44940ae84a50c210ec639a89150f76242c46e85210a3e162c0818997102a1e842a5874d07ce0c641d88adb07a50f9e11583e68a971c648c54529a0060b145b88a432316147c35282e3133622a223fc06f142601644a28735121207545088a171f9a14a21d5c06f142601640ea8a1108fe285c7e6852912120eaa294c05914162ca484187751baa283a23fc8cd12162eb40378a1300b21ca40ea8a110912282c9478a0d00e61a542468c6b028e11fc275c035141d11fe4888aaf1216237436993a31cce05a456b84eb028907d62a581f483ab07542bf43ab928a1cd20eac3ab1cf601bc50981d505c201645059241149e4b544e282bf02aa1dac21aca630eba4a721d5c06f1426251439a89150f7628544a281d505c2016450583ab1f0e27621d5c3ab05e207521d5c06f14262fd40ea82e1142e0bae02c8b97141507560378a13086a28341758a0f03aa28544a2873712162d7c02c86a711c61d420eac05903aa3a544668909165207541758a171ab2283a0eac52908fe07546d78435141a0bac507806f1426016439789150f76242441f8911155e0eac2df8129141615fc3c6846f0da219e457d91f90ed60afca828ef71e5114a60378a1304fe0a0c2f989c488ff10d450682eb141e0eac0378a130e5e242441f8911155e16fc2f089530afe1e3423786d115f601ac8fc8169132626b40a2443585d6283c2f0815d08fe1adc21a447f80b2282c0378a13142a251442387350c22244419f836717e236344f54435835a05749d283691f210fe6148805914161cc44848b29261e2e5a1d5c3ab1c0a0c2c08883b981f24e521d5c3ab0da20bac507812900b227641dc877d07f2319450a43f980de284c02c8a0b12a6251439a890b12222d7c55789b7077f01ac54043b98892526c2c043ab8bc200648b385a885d700d402c806f1426285c6e582e1128a1cd47c1890883db044411d40b5941a28444be8c9c806b01bc5098059006a02d42aa8a0b03da32bc67d41ed83da276417882eb1422176437a8e8f12f10bae0f689d905e24bec4e2806f00b202d43ce81ed13b20bc40378a13016a28544a287351222365c3c386d115e507b60378a1300b202d450a89450e6a24543dd8a0b03da0b847c341ed816a01bc50989450e6a242c5af8dcb075502d60f680b504f907b60378a1300b2282c4a280350aaa254c0c089c5023e07b45248253149e244c48a8d750f76348c2cb41ed80b2282c08f8181138a05a44a2874b006a15544a98a4904a62444489891516de35d43dd84871f3a0c6c6308ed70f8502d602c8945006a0b8417887830f0226a452489150f7607b201ac06f14260bac0c089c505060bac0c089c502d200d44ec806f1426094c5248911122a02d45b787bb0f1a066c1708271028e31cc99043ab80b228545b88a43195e028c54c8f5685d701bc5098285006a276402c806f149202d43c682f7081e0bac2ec8cdf127e222c31c838b087e120434886b70eba126c638865e85d700d44ec89150f7602d43c682e103db0164505806f1426047c60c8315138a0afc24c8c71028e01ca05ac9150f7624446cb8059141601bc50989530da21bfc20792fb138a367452792e91ded00d6178827d00de284c54d8c010dfe003c1788e0d14221b440b48181030e18b44e28ec704ee09fc39c89111b2e2dbc66e80350d2a283201ac0591416367464b911b089a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24bc590874b2232484c124c793144906e61c881b90812131c5ed8075002219047388248881301d4008801b005202b416282e5098e094c5ed8e71006a39d48a543918722006c01480ad00ea00442048035058a0b942b2914b1eb224d435387bb0b3d102600d81b9098e0e9623e90430a5a53dca9843918372131c13f83a50e9106e60568075002206e41c8827f12560a044c74391815a01d400881b9051624ac00d8029058a0b944c7845504a62894189962d29c906e644181b8865b132419642b38276367a0f9c743039104164c18391089210f42d9405399aa27ba00dc01b00a611f408289870d0e15fc29a927d01aa075c8d882ba820b0a2c02980a7003600bc082891909921d24362880f1331041600d805308fa1cac15981f3020a17447a242b3898e54c4b3c8748820b014c053805100ae006c23e872b005e004408282b30bba176c06a840905c2546c85285051efa3292204d4f911d50ace0f98053003611f476241f380a6029c017801b259e0a340f987e10e9107ce327864917a9035e02d80f901ad014e63e80530565018e50e8a1b0b8e4952029c06300a61d2c01a801103e635c4811850b023e164c45a8b292c75099e5af8e1283e7018c0f985d3087107ce3a580530022018c01a801b15721e64b5c81f304ce28bc4b489f084cf004401a81f30ab6142c81e89331aea303c008803503e6156c81e89311b2e1d5c12441f3943a286c4e386971d35018e02980630c821d2c9c0406380a61d2c00d8799123e3492029c74b002200d400d872d098e014c03191a704ce07cc4e4828b189a224c3688ced15463afc9d896c915121022133cba30035018e031801b098e54e40dc803500220a2c5ed85f70872069424e92591ebe057413383d90d26224c124449d80be3c0221cc01b16963afc9d888711f65018e00d80530e96004401a8a2500c6272474d801b0d2625f47f7872901463afc02c918709d61c2a031ca2500223d7403141f380361a4c551897c80a700442f2801b098e2f4c3538053234e4bfcb1592590872235481e8b2903e510e64c3886702b3055474c40538d4e00445e985e50036131c2c3803509121cb4029898f25fe257c4498ced17b63fbc32c80a3072e269c5f240538bca349400dc01b02b214a200dc49d0022014c028801b0a3e01547258d9302b200d42ec828b00a201542ae801113861d243a28799099627a41d6867d113224c421c84c28abb19041d6449d8036014c0288075195e1274029805100ea015c02a801b1b2632bc01a81591236249c41887bb09c202ec55482bf054d147e0ac805300a201544e1801b0aba01d41788caf00ea015c00d8d9300aa27f450180350d2e388c491891b1b2e20c487e84e1140202ec5f3851f11d5157600d815900a6014402a80111c96280caf189c28a971a5c70a4529851602d228fc01b21e113ae1768b6c890b1d2c45c88b516422ca471e877106ea1212247cb33229511fe317827c82b3014c23f805100aa123c14684eb00ea06d48d3864902b23d6a275c05100aa11fc1468dc90f32318c0da447f851a1cb423f9159076111fe028805509d6006c807847e89d754e4265823088ff014402a847f003632bc57e89fc88ff0afcb54444f925e24cc6ba80110a0e156c6c5440988120ad2221d03f0ee110ae01489e287f335dc03743b1802228fa1d5c3d1079a29ea1cdc68f0d16110c37642eb8db2413211ac58f0c66534c4cb41f18fc6299205ac279073646e2037c4b7107a0da430493a480b31784399403580de284c1428b0d00b2282c08f806f14260a1401a8953165208d417380b5142a1cd44858913122a2e7c5af8d750f762ec40d4c10301db1e840768de11f3a265a05acb29046a0b8405a89d916ee07c416a80350eda0164037827704fa0a2470e823703160bac6068ad503521caa175d1230fc61e6c27b423585d600d2076ca7f23a2500205ac06f14260a140378a1307f200d2039c2e5161e462474b403580b201cc50680b5142a23344858b5f01da2dc465781a9046a016405a8a0b142a01bc5098073141a285c01a8a0f119a242c5af80ed16e232bc0d485050a3e400c48a87bb12222fc44a2895328aa12dc4e2836713d6047c47b80370206113c5f440ed816a285c0378a1300b2282c4ec82f101da32bc67d855525dd03b64ec8a1705e201cc50680b5142a23344858b5f00de284c02c8a0b03521cac0768d77096e3364282875319f60afc2aa925d1c3503b66bb86011c5502d60398a0d01da27641d890950756087c0378a1300b2282c08f8285016a1cd210fc7291a1a0da43d840b580de284c02c8a0b13f624543dd89131aea24445578073141a03b44ec83b10756174c50885d1141e42541f982bf12a60c6c18a821f04a210ac69c9127016a26aa1d5c073141a03b44ec83b1212a1b0415f8a1700de284c02c8a0b050a047c52489150f760c5417083ab138a471c84243b1942e0eaca2389c4875701bc50982850e7224543dd89131aea24446cb80591416047c0378a1312a6293c77b81d585c24ba42cb88111b3903b60398a0d142e01bc509805905aa327c1788aa9181a1cbca2a9123122227140a38b6f1522121a039c0ed00e601bc5098059050a28546578d5681db01bc50980591416291c48a87bb023e0a1407682bf062a0b8477b8b5b138903b63a5807300de284c02c8a0b148e) (ReplayFast.packedGroup 6 0x39241074055815604e402a8a2f144a257c46a808900ea006c0148085259e06cc500933d0fce00d428387b7116a069434a89bc810b02ac51280ab139604e45178089034a0214b5b40558156065c01a817d09120a2c05a805500a200d404480ab00ea006cb40878f1d2a00442279152832f04e40558075005e1ed405392da82fb02ac09c88d5011201d400d802909ae0a2c0be819709922ecc119878f00a24edc28583bb0eaa248448d89271ba220c43dd8ff9256217bc2f68147067e09ac63d80a527960b7c2a781eb08de028c2f384e109be04a419083f714e908ce09c81a501562354044801b0022156c72e9152832f04e40558089140627fc4e1820f0e9635ac34a8cdd010b36d4042417d89ae04e496796811406083c3c791e5002104e60be828b003602ac09c81b3011201d4119819704ea3dc43c7805100aa54eca9790b284eb1414b528cae832f06cc01a808900ea006c0148197002108ce14580ab0272174ca1780b4832f156c172811f177a0a320bec28b003602ac09c81b3006a022403a820f1b26065c11996810f1e004474a9153125e373468d8b3f16e605a40be913f1d620bec08782750e5650ec04c82970926280468e89fe852f00d42838cc70612280213ac72922e2057c2fe88710d7a3b54348423383660db20cbc01b0c9a065a107c07500a232bc0c1c075003600a45b889251aea022408f8566827302ac00d820f259e0a2c11991b90e5209e409c813f030609ac63d80a515123b6c5b94233841e4b3c0558fee841f006c1078c650f1e0044055808900ea157c8a989331aea370c04480ab041e08cc632878f0036004414787fd0abe1b6c13a8bef13dd09d636d903f22a508ce10780ab04664a3c5a04233851619647f791b90e92127c13c813904d5083e11980ab003609d4107828b1fde46e4575813909b1083e0288089005e00d4285807500ae006cb5c820e84eb014403a80570466006c0558089002209d4b5c9153223224cc6ba8e871b8508ce11980750f3109d60558011003600a40448b37006a2d540288089006a02ac008801b005201d402b89350f7624bc590847720164c92119c02f006a014403a80570112142c00d8232841f29f4a9d41e783ce4d1a0edcaf713d1070e04480350ab6006c014892913d248544e141b98cd63c2433440ab80ea006c01481c304ea02ac0288caf00aa0b145b889270f76083c0dc82a68157070c03a80ab0c8217445ed81db099d02ae0e18275006a022400d8029052e191c0558dc70f1e00445df8bd9138502ae14b864704ea00d404485070e821cb43db8dc7090a02aa14bc1c300ea006c0148275006a02243a084cf234e30f428387b7117222dc4608dcd10a21eec6568cd720b60264196834f052e2702196c0751dde4ac2146c5970b26141ca974275805e0a2c1078d0f0ac1083e0e1828b00ea1da449d87991ee1070e65d8bbf038502ae3c783b081130a2c03a80ab0022006c01482e504ea1dd474a8089138e083c50c8bb5143a4f0c2ec8fa5075909d60448075138e006c01480ab0022094c1728281125e24d440687bb06260afc63d8147162e066a107c0ab002201d400d802905ca02244e3828112ae17941078a1b1e1a4f0c129892f126224d468d8d970f76337438e831321be473420082c511ca171cac6846a841f225c73686410156004403a801b00520b9404489c70f320cb431189ed115e19f449840ab841e02240558279030e070e0518cff1a4902ae03a820f015602244e389571436070c48c89ed006e0dfc58b8281192e2024573883f0c3e18847a485cb0b921b7c52c41c380ea286c10780ab0112271c50c85bf04ea014402b8aeb02d246e40c1828d0e8e150c0e1428d899236044f64275811215aa107c075011227f402a80510f1e1d143a384cf0c8e02d2055c0750156286c3908089138e0a044ab801b0052094c107801105ca3c343b0892f126224d468d8d970f76186c30e8cdd0e3a0c4c0b78425080215dc4cf41c3803600a450e81a525f102ae03a8089138e094c00d8029015628740d281c300a20b149d441c3814e070a107c02f038711dc01a40ab88de2a62044c0752a5a286c14680ab005e00d423b820f00a21e3cb5c96810e8a1d1c50c84cf14361e3c0178035003600a43b6895718ca4b240448a1d1946018c349842111a2237456781c31ce5083e146801b0052015402b89fd259e27b4615889516be1e4c3fe8a1881570a34a9680750156408c3cc8dfa815754b400d8029002201d417293c3125e346c786872d041e00d405580a7168a4b3c333420faa5a006c014801100ea0b949e1892f1a360a3450d8f5d13da194cb408aeb02d20c2450c87a902c639220dcc649126e09d2056c11f1e950216129801b00521cb460c890705c20b9415f82c520ee0ec463d805109b608fc5394075815a01543a580750022006c014872d03720b9416283a5051e1024324820f234e4d4c4ff84cb0d4e45cc70886d119da392c2ec8084881302b402a8075002206cc50080350812132c1c889e8881302b402a874b00ea54e40da43a5837202b402a89c3050202b402a81b91386006c01482c500ea0044172874b074a24ec22a825313d227fc1898641100d0e960dc852887230dfc24741b98372131c00d92cf2a720e9400d8029015a01d400884c7037254e48d392cf006a0b948a5892d16be)) (q (ReplayFast.packedGroup 6 0x34c01a44f389e600d229bc53700690f7e1ef80348a7714ec01a45718ae200d22b6c56d006914ce29980348a6314c401a452f8a5e00d2296c52d00690fa61f4803487b70f6c01a43eb87d600d21f1c3e3006916e67ba803488fb11f401a402180422f1a0c7c51127b5011e023818e8b531c141184113822608c2011c0231065169631590fa888f1774223422d88e608b22cfc477108516465a88230872b0e54107458ba6d208c22c2c40f24e5025e262809680df3434037446d88e611b20c8c699032116061438bfc8aff0c7c6a0457b800229622bcc2d5193d15ae2ec8fd48acf17748c04347804a0d1a2b0c025163915760118b128a9f017ca844543804a3ada29fc2dd253914a63258cc28a3f174c39344a185120302241c4a10905140e03b8ca889ff174462644ef851224320c2c5d7030905fe325817e89db0a2493644eb898a14fa26dc64317211366262898489ab1764944420b8d76082a269c7910c09134673d80a2899f175c7d944cb931608fa264c28504650cae1959264898f13fc01a449d8a0600d2242cc2d046100460088f6c88d70044276444f802230ca21cc0111af510260088ef082a700440a940db8022036a1fbc0110b710eee0088fb08773004485343ad802242b21d5c01114c10e96008857a8063004401843878022308a1bcc0111a410db6008958a866700443f6432d80223f4217dc01126f10b7e0089370855b0044a6042a780224c9a150c01126e90a5e00892a2811b0044046428f8022473a145c01112e909d6008879684d700444e742438022287a11fc01112cd08ee008879a847300442684233802228da118c0111479085600889f48423004426a420f802228120f6c0110cb9078e0088a30839b004432a41c3802228a20ddc0110cbd06e600886568227517408941b3859a06ea0cbd0a314a63e320bec38112b1055e051807102ad05de04f810682af219c10884b481a3034431b4113944229c4016408b869e363a017c02f0bb2337c08991ef011608e449f92890666460a0a0c01109a5035e2ab90ca803f007c178802f01ae01dc13e80b3046e062415a82bd161603e400b4109802228f451b928d1451035e00f82f1005e09f4084818102f223ac1218b0b01ae005a084c2f104fa04243958141031618c4055410985e209f40178109031604fc0be824305790426008846f05e209dc13f827d003e00bc6e588eb0146025419783350212078c15a82bf01f2005c03081ed153621cc368862d276e1e7401d8157032e1cdc48e8176832f004451e8031032d055e23283c282130bc402d91b719b1007e178827d003e38745328aa9046e39041599203031617443958611065e025200fc2f104fa007c09f8237056223aa00fc2f104ee055c10a86cb0836007c0dc825f17fd007e008802f05e20af4121817d01f2005c048809502ae0854365841b2d861a4c15f827704fe042425b87510512248c00f8d97146e28c43ab89ce82af055c0d981b985e209f43168189015506ce00882f102ae471c15e80f904fa00bc121817d002e062c04a807b047e4ffc93983f115361e742ce85a5070d055e17882770512055a0d2c02f0eda36e40cb873512162d7c3a98e371a25065e0088a371c9e33d4502415780220bc415e80f9057e09dc13f827d021200bc0cb81a5048605f400b8c3924e6097c0488a9b0afa16742d0860d02ae007c51b89cf275628c20d2c2f104ee174412f860c832f0bc4017807900f605f40c586ff0ba22fac54d401f8e6e242c5af8753003e4e320c1c5d5065e1842084c01105e209f40b48a3d147204240c487ab146504260848a9b23de02d46b04109821200443688a3d05e209f413b8169187209fc37f8a33266e51a20bec2b507720af2084c2f104fa042454d93170222366a084c01105e209dc13f827d02d228f451c86d102123b1c6e58b7b1465042600882f104fa01dc03c80190baa07b411d947d018a0424b1a86350c5a292c0be860b1c820ad4015821500c21e7420b84110b6620ec0e6417d8baa47ca09cc68b055a1a2205ac0110f3902ae008878711fa1e32053c011163223f47064075805e00d442884df09c22d7c5d6807511aa32944298199011228e467d90fb143902261e883cd054101d6008896713c628dc05e83aa80af2fcc051405580221e5c1bc40519a1a1d9a014c8dd0371006e1bf84771189004609c80ab00a2006c0088057014e4e744998d75125e2c8402a808900ea069405a803502fa060c4f880330051060e9098dc282fb015c02a8230816b0a3c3da87fd09dd029e2af808880a302240178035016a029c02840b58272015c0d280ab00ea01540178035051e02243c78dfb0e8e133c96486930e8200a475489f0805323540c6801b00521d0423b8d8706fe0e044a589f313de3c6c23b80b504b61eb40b687fb118623bc2f78b39029d02d623b882d11be06e2042c02f0069015e042805100ae02240178035014f142c0c14057815604e402a808500a2004403a801b00ae4e744978d1b126a1eeca6d80291e061b9458b9356810b04e405380ab00ea006c05a878f002235bc09c80a7006a02d43c780851aba08ca05ac085051601540558dc71bea1962042c139034a029c02a8075226e1e3c0e1801080ab02ac02a864d010a0a2c6e3891903661b1c107408580aa1934055828f259e5a043d481630366) (q (ReplayFast.packedGroup 6 0x1d846388935057e42543dd831707e607e411d83dc8c3f0b54638447f810a1c940d281c3048608fc227861f041e11fc28387b7013222e46e68b211a3651540048cd7098609ac0f18fcb0706264c1d5461f8486113c6ae8085023e08c42858d3d058a187a311c4f707ba10aa30fc01f085516be34d8699132d114e22980708b5b113c7034591879613ea1dac3b51111147603b82b3010d13fe16a91c116ee3034134826d05121f8a065c0cb0ee1126e375877288ff11cc283889b0f6d111628e8f06885f2efc13543dd8e4a090c11f8765212a1d8c282853b0ab62d540b5892c85f713eca38803485f33c4446494f109f90bde3db8242854f04745f4428d817a2fa20edc27f062506962f2825682d7214408d83d109bd04e61c083490fbd046e428885320b6096c53a4115801223543498085276e268499f84770aae046c488890912262abc41f8d75005a000409c86950d561aa408a8a2f1a020e045e84139805a155c46a8c2f144e2894035869b0d320e0c5e8411b948e095a08ac6952c2900be0b581508013046c01781150012103c37f9307143a04e41708bbf1cf100265df8695005e045408d8139081e1bfc98382e1001227245278a18801300240178115023604e420786ff260e0bdc17c8cff0ba24a6c237928f0e5e24543dd89131aea242441f891116de365c4858851081e10843498085099606944fe952f13d2155c3028596834b02140d28cab0aae00b4283844d09be0dd41e58ebc834b0b844e389ed04a64c8415f876b0a0a363c19f8611028e3a22004c02f022a046c09c840f0dfe4c1c34982f705f202143b692c900121d8c5e08db90a0a15540ed85d1253618440a3872f12162444484891310a2365c5b7883f1aea137c0d287b70cca363c4e389ed1f860e646ce41398466103c37f930704860be417b8693010a1a540e18cff0f9e4a6c237928f04d60854107844f0a0e347c96b842f116d046e08a802f0272081c08d825784661a540e142078f222c1a08dcdcb022a00bc09c820725f60214051872b0bb613fc56a827f267e11dc39c8913000224543dd8d751222365c485885101461d2c2ab930d0176095cb0a89cd0baa3e748f3821702361f0a12bc74b0d2a1a6c34c84e113924ac428682170f85081e009876d1b7202140ed8507267d076e009872f122635d44858b35092631dc99f4139822a1a4c93d8cff251e0214280846f027221e41b2833f065e4e9484a80930a0a09a413f81db041e113c1218cf119ad076e39a890b166a12446bf89fc82730454349927b19fe4a3c042846f0ba24bec017813903b611fc3c682a70aaa05a413b827f040e1cd44898d751dea095c4f6811f0519095e1038735122600046ba8909107e24445b78d9704ae482c4e342579036130c1bd8604840f09ac1078243042a00dc2838d1f1a5e325a0edc693022a33fc2e88c8d027106960ed89c282734a3c305832f18061dac8fa8276822b00bc349801f022a0694583878725f64edc37f8cff0ba209f46e58277007605a43168635014609fc9e6860d04720cfc0a396c105f604e42c841a59f32007c042840f05f21bfc5e08445276e174494d8206822b00bc08a877f034a0be417b801f0d2602149db8cff2536081c3e7837504ae08c44e889f7148e24445b78bf127223cbc7d142578d261f3c170808104ae1cbc485891516be1eec7f885110e9a2f0c05184cf02ba4b1495d4257866a09c40c3862f0146024c9e6836b279609a2103ccff0c7e18dc0b4818104e218a48b881470b220204397890b16be3fc4288874d283504560178115034b17449db4115805e09f40c4811523de02d208ac27d030e4edc67f80a302d24bec00f86930f1a1bfc316863518724f34306833f065e051c01d809504ee045405a827f0b5a16bc1e38591010204e60d287370e9a095a040c697046500be68386930dea1764017805b1ac20bc409c8b770169016e2ec86f50d16120404289a9016a1cac19c805b081e0fb4040827c80b7176437a868b0902110497683dd159a49149d2897900b649e2017c6930bb21bd43458481005e4c6c8f780a7001e2a6c21f8acd248a126c31f820722a9182635381c3050a01f22c1c6430ba2160a017c6f50f224c1c0178b18874314241d046058d361a6408e8b031336217a300c739122635d45dc850508b618cc0428eff122a1eec484883f1222365c3b6802d06f6245c5638b47045625c2187c8190547237442887250e4619c415184e2846b1b7c36e8b9b0f4221641878dff0d561c3411a45fb829e1e843fa45f78b8e1b9c58d45f382da24222acc2cb13350ea6288847316be21443ec437d8e5e144461d404188b61c5438e804106fa047c2cc91d107431434546404188b61c74125868507520e847f0811f103616642ac850d008117362e785cd166a214466b846d0a8517a6397890b166a436a2f3c71708021c722ebc1dd0dd9011e02480468bab1324b4145218e4a47620d9c521036516962d292b28b93017c604413980b204e2037d28f00dd000e34b800285e70bc417944d780b617ea00ac4d70029170e26b9394802f135c00b450189ae1f521f6c4d707d90fc626b83f0806b140401a44fb89f600d227ec4fd0069035606a803483d307a401a43e587ca00d229ac535006914e629c80348a7b14f401a44f189e200d227ac4f500690336066803481a7) (ReplayFast.packedGroup 6 0x1bdc1df45af8d120f8c03044d5801e4ad426a458388a21b846a980c68a8b16fc36d8edc87f711cc397850718490fe638096ba877f0fa434443a786aa16e41cec3e9061b15b427d42a195022d2212bc52d08fa387a0cec06b0af5006e1b38651003629120b0c23b0ecd006e00d8161061a0fe20c2c2e11de505ae2b28db68037194418683671ac629146bb84b703625b0a003c6930036095c0408231000e083c2a092b307621dac0b5819d03c633b4119854103f23c9c10a88ad06fe2abc4d2893105ca40f485f842b0aaa4a5c16c84fb09fa0f6c1ef80d323ba03540c2800e83f30c340fc847c833b1a4c00d8257010208c4003820f046605ac2a0876b057e4acc1d88ced251e09ac12981e30d264acc1d8823f1e4e0854456837f11b22abc4d287bb12620b9c140831b018e1e8408c85ae82d74a3c67f40078d26006c12b8081046208cc34d82a1033a49ec1d881e30da6171c34c823f02d60db421583fb000e1daa0b5c6930036095c04082310466067493d83b10d3205ac298876b000e0274215400783c61b4c2e38587047e1d84497892d1262346c79288dd1b2e399c12d8215212a0d94232841f0fd201acac683cb000e1eb43398887100a071422e82b19b3a05ca0b5c6930036095c040823104661a6c238819d24f60ec40f186d30b8e08fc2b290bf1dbe24bc4968d1b10a20ac43e8842b02d6096c28983bf0b5d0ac611f85050a8a05ac82d842b01764a5c15b419d85420204118801b033a103c103419d8d26006c12b808104620a84158819d0c3e00641c78ccb0e1257e4a28419d8036020411883b119da1a4c12b82a105620e9c135821504660ec42b28471047e094c85f88a1125e08b44068b210b5e38f47ed839d1502173c4168133025e06721d3c5d1149619149f5860a856317442c1864310f23aac306836506b60dd4158815d074e151e2dc872a874f160c21583b105ca123a158c72b06da4a5c3b582b70a3a14c42a385c301290a8612b80810462006c34982a105621744321887906ca1a4c93890951b561daa158c2b1076233b411982a104ae0204118801b0e06189c23184710d2610ac648862d0a0a14c42ce8565217e24bc4968b2110a2137c1e583a7089518b62158471047e1a4c3b5929706ca5acc1e583db0aca42fc496885109be139428993110b5d189e11981e30b8e0ac41d88ced00360a84231869b010208c412b823f0d26189c3b0892f125a346c792885104b64e941b2841f00d60f2c1ed85651365189e11981e30b8e0ac41d88ced0d360204118801b047e0fee28285310aca05aa158c257010208c493d801a8543095c040823100361a4c316887d0d26095c040807b003608c431682a10ba201e424483b119da18bc1fd8acd030e4f6415886270a021caa313c531098e1dac07c920c856317440c393d9159a1cac2808531098e1dac1589297028a118483143fb8762085413585d108e21a4c313872b07f616e485f892f04a6373445093b50c6314143e84627842a1a4c3138439028e10ac1d88ab704d5189e21583b104d61224349913f04a61d84172893519fe1eec19786270ed609dc15f81da876b144c05e83b5092118be1d88ced042a01ec31682a104d61744244860d0c16051c317842b156e0ec2317c72b065e300c3e8447f8a6211fa1fdc72b16d216e2150c5d1054219141fd462d842a01e423884890466078c2e386d31cce0dfc46b8aaf1b0e20bc498855524f60ec490985310ed6050497a87610b6610ac23092968c57141487085308c4f36ac60181650871188e06a84fc8b5b03bc455416b88e60b943bd892d10a211b40b5459588e608fc428816b20b610ac05d82ba87bb248449783dc83df07bc5404579a2ae2e921aac52f0a6601820fcc5c708ee15946c482148123005c04841a581a60ada065c56d0b65027629887d0803706940e180810462357411981f903c61a6434d81a50b8e032c1d88085013a090c107850708e6078c11f844f1e4a2df44bd88a3104e006c82d8889072e124c1aa80e11df1006e227801b0429126e26f8fbf0b250a8624c81810dfe103c13e41f9819600241d840cb834a027411980cb041e07e415081c3089e090c349857908e2126c19f88b510f2347c10a457988e2335c24d888885431db412186930a0a146c150823089372ca441386630ee111fe2dc84fa87f706047db41f984660274065820f03c6171c792892f0b5907ce11281f281970204118876d0d2608ec964409d834a08cc23f83b103f209ac311809d0486047c39281c3047e126c17282e7085615e41fd82310d4a165467788b716be1d4c53f82cd01951656496893316be35d453f85928937070c24d842b0af21a5c118449b8502090c0e18f8b04624a3c9a8915d19fe078a04ec623091207e4135828108fe0ec40d281c3048608cc2ca842b05ca3064422809d165200dc8ae82151106078a04ec11f109221143f28b290172126c07787dd013916560d281c30c4615e40408230880311f439543fb8d260fcc200840707f61a8c11892970ed614dc2ad85951f7e137a311c20f08fe0ec439181a5038608cc3498081047608c434d86990c45187e2dc8cfe83f302040fc43dd950a45720fcc1a503861a4c11881f902c64a3c6868c7110c64b9c84a41f9841e0694118847f0762090c08f8723038608cc34987cf02c6004430f842b05ca)))) (q (q (ReplayFast.packedGroup 6 0x1c427e8411241a01e41f74185830a13ec01a81110eb1061619d872a82cf11f43b5806f18421d9c1c881bb02ce44e425b930b00e213ec55f9041238233240c2416788fa1dac0378c210ece006484381670dda477410484fb0b4234ca0b3c3e5061901be9c5806e81c7084433140ad945a2ac451a405184760142014c0b10052319407182bf05aa42543af821f0eba10ac056836302ce021477289870486113c02d8357014604a433e81e3023e11dc11f826b1dee29dc424859716421134261837506f10d5e1ab84b682cf4254632875f06c60b54215875d05ba0b6c15f83b10cde090c2628097048212e4394826104f217f40c38870815b08540b380851dca090c22d844f08ee016c05681e282cf31941d88167042a112423e8f5d03c605e65df817888932a640f18f5d07c60bec206416788560ec417286650485038e0148c6501c6059c2a08ee5098a1dac7cf8f950762090484886930d7a029400c85e11cb211f421a826b0fc6224c74d86d103c609163488acd07d9059e0718029047e090c08f8449010a35740e181670a0a36bc26895a91532191c13587e303c62994215844f08ee09142c941678386261c0428243023e1dac7cf86930d7e1af4052826d04d2051c144844f04d626543f181670c9217842268c43183221244258dd11b2e17d466e833f0da212e4348828b07da10fc1bc44498052070611d8c6481c700a410a80e30a823b943b58f9f1f2a0ec435f86bd014a09b41348147051209ac0dd816715ee00642f0880924b636f4594847d222e078a071c215048635744c380e30a0a36bc26895a9153209ac30c81e281c71dac7cf9139014a1022014c23f016208cc00380290a0a150429b8daf048607ac16d95a904d6047c129844f08ee164c24d88b7117623044288d970f76138417580e316fd00a601480070382425416d82dd089213141b18097097211f413085a500ae14fe1d8826b19da224a224c0290382087c1dd81c305aa10ac16e82db212a085401e853f0f224acc2698417021a168c2db84490aeb15d42c2453f800e08cc1d88ced05ca1d845da892f04d6374468d82890bde19540a39146843f425494786c106d2087c5b584b68383070429f45ab82aa31c229fc3bb038643ec1d88ced000e08cc29f842b05ca1d845da85ea8a7f070c87d83b119da08cc610839104d65ad45da851d91e20b8446e94ef23810e46144964b18e2055413486352a82147400b865c84cb260403041c1a1f60ec46768007251e511c793826b042a3374479880d15ee051c29f92a082f306ec6d440298486001c119823f0162047c2d582bf05aa10ac0e083b1089e02146ae847703863c6c014826b16a63bdc3438648805302c412185ab05aa07041d88d5d010a05e484a842b05b6001c14480570a520e4413280288b57090c08f8007046608fc0b080851aba1dac0e1844f08ee08dc2158f1b0b5609ac5a986490d0a3064343c84b1d5e3f1a342d2e91f8e3bdc757884a8c93165c47a8dc08b5735743b582892c96015c13486350b561b2211bcc4b14ca0bc470e82371c8117ae497826b1ba235b46384179848602c410a817905aa42540e083b1010a35740e18649089e08442f5898104d64d8c33ec28900ad070621582bf19da3fb44228b290abe1dda0bcc215048605846ae81c302f2113c2f5826b0512070432b466f85ca19967738fec8cc71024259832f2271197e1f182fa8cb3120437a80d08c8f261c1ab826c88bf06ec8f68166837b152410881bc8723196432340b1850a09fc140826b2c9602c484a8061014a09a2058c27f050209ac02b964b1b5e02c41348659096e12cc16a841b08560e4495982108163017413f828104d6015cb258daf016218d422f80970ed616ae208841702c21cac3b38277066e3af222fc28104d6592c6d78f9f04662efc0f1827f042a117c3b38179076208ec2cf865c88bf0a041358bbf08560e440bcc08521f61922058c28104d6592c6d7827f02f202c425581bd97e626020bcc2d50856099402e827f050209ac02b865f177e592c6d786930822298c17d80298466078c369805d038616fc11f827704f244c40b48179012e113c121847707563c6c01488d082f300f40e681bc81630a04135964b1b5e09fc02b84af05aa2efc0f180b10cc609dc13c876302f201c44c3833b04660bec20f844d0b56090c91a83b1081e117c199466384fe0a04135865780ae1caa1c8c3b105ca0ec410a865f050209ac5df81e30722195a32fc28104d651540b194471aee029474290948cb309a49a684b68caf0ec40e1827f0a6e11f432b80a5050209ac32c865d08560bec17283cb28be08cc7cf83e321291976052847d0a6e0b54ad5809d0ece18d4030841106ba4c2c27d465988fa14dc10883331fe60bec01a95ab1a661f4232bc47d0a6e09fc13484b3096e42547f9841b09f61d8c2d0823a8cab004460281e28ca70fcc327c1191519103623e84b3096e168420684fa8c9b28748bf8a188c93090c119800703c608543698c5b11e223e446e8d751d3a39ca323c211096519062158233000e19ac0e28669079e0fda31fc23107f6288231ad2bd00e1177e2f085df189d18ce1f1868e8c5f1444669462d87d6177c344401b9026006a313c5d10fa5187e704836a8b9f52b44c8800f0b7215c427d44d787d2135c4c883a686231b8c18843bf8bb2) (ReplayFast.packedGroup 6 0x38f2044c909107e2ca409480870112032e4f389f914460b8c2ab802d1fb60dec2bd408985c2372c06540879212245459487bb22964c0c18a406f8a9211f4043865f0965010e00b90950a920b7416d804306c6131404b80e3130212e439486bd04c209e40c3813f10e1010e00b90950a92087c1f982d5057e00a4058808900de010c33080010e7224543dd8911155e365c4858851175a2424091883f020e28b44f389f905c611dc3d087c703ee1fd40ab831b04a2094c0a7915b0f4d055e3d083070232265c5a48717168e0dfc4818824820f0b9c172899f10aa2d0a037c017212a152416a847d00de041c17d83df00e24d8c09ec2ad05ca0eb2044c017212a0fcc15f802901621ce4484891516521eec000808902460c4c327831482471ce4484883f1efe27e41bd85631c75022684a854905aa11f4037810705f60f7c03893630111043e48a87bb1a85041e84a854905aa11f41f182fb00dd021e23e80870965038e84a854905ba0b6c1b184c5012e11944c0847d021a00643ae841f07e2110403c812309d5022677982ac80df11f42a484b7081a106c96440438e7200044848b29030a27e40b389e6802f010c632801700de15046d78549040634343ad95a9153200ec044872b0372191c102810701c60de425383c681c7319c21f80e2820f11a46d080e38df61a32044c06f0a820704021406f808600a4058876b1f3e3e5434986bd014a01bc87d826d04d2261c0a382890fc641e439c8a65121624444898915175a365c6ba87bb1ff2022405c8ac31432272410b89dc8173286c4ef8217139502262f080850dea091203dc3ed0d2101be0218f9f014a1dac35e86931f2a319400b8029016208ec2628f3f0972090423e8435067e0cbc72c813b028e01bc03a8a2d13923a6c5124075963e17d2037c05107da13540908107021e372a028cacd1c61010e02890fb1aba02140148043022a09b40a3806f0a0a080c6a68ca71afe2862037c0511aba010c134828904da051c08a802901621d9c3b585c920f21b244ca813d0e72106c48884b91b2e01bc46a8ca700e901be145877f1b95010e0288d5d002e010c6d78549040612b425490fb01c5010e028876b0d2643ec6ae8017005202c411b806f11aa1ce44858911175a365c044803b037201d42f68043067e127c84d4075939230bc66e40438d2600a40288d5d21f608dc03788d501621ce44858bad0bda0cfc39589111b2e037c0dc803b121220fc042801700861b2420b92690785010e39c89111b2e037c0dc89150f76244c6ba8bab121220fc4858099072e07ac0218d9111aa2eb42f68ff9010a122403d808508ee155c03a407b8a121434027885d06a60c7c016404380be07ac01d8085072e0064682844d08d201ec21d811f043a166405c82e10a12143460c804281bf287450d90fd138d02263b587670512592c31a86570d92591c19b8277082e3af2037cad50e56028c0c3827904c6051410481e51e664b0a028c0891b5e005c028806f047649da044c01700a201bc0b04035806a3c4427e406f8a821314044824109724ab41b1882880a3005c037805101be36bc2a48203095a12a4071d5a900763eec1b781b881bf01bc0b040cba73a52bc8a5406f802e0e5c01480b10b0e1504262824100de021c04485ab0e72242c4888909175a365c5948185147628b49f689d313ce1a5423b88db16a637043d083fd207502269478f26810f11f417d82f9095d01be00b8541098a090405287d100de0e4401d80870d92106c20b84d9079206e41c58960810f074c72b80870dda4d242e184630195005e04480171b5e1afc0d68d0d0a82261c10881568113005c686808904061504282802901621ce44898d7501be04546a6826d028e329c4f7829f1431037e01480b1002e343404485410e72242441f8911155e242c6d781eb040614dc28281152b521cac56a83e50936037c1d684770aae07dc03a40df9b5e07d46258e650315022600b8d0d0a6e1504282802901621ce44898d7501120cfc256826d028e0cec5f6811f0675022600b85410406022410884b48113005c2a08d0d1b5e07ac10185370a0a02c40148739122600046ba8909107e2444557890b10a20dbc071849b0aae164c23b961523aa137c27083cd0112037c3d781f72325038e3bc8666802f005c7cf8f950ed602940bc90fb01c5126e4f78193144905e600b8f950ed61a4c7cf80a500ba319401480b104761ce44888b6f04da09a40a38289037641e400c85e124b636f423e9393158627bc7ae8a2c802f005c87d876b005202c46ae8739122635d4484883f12222abc6cb803d0d26021424d846f014605e40e683e509de155c77a932521fa370a24dc72b099a0cca1f2c3e50c99112639c89131aea242c5d6864d193a155c77a43e5943a27b450d8d390732240219dca1d26ca2862186c9db1e861d820b3c47714761ce44888d97121228b42c4869503ee236c1a1807785d6296200bc76704761dac0378693005202c439c890b175a005c51d8a2d0b820ab42f7814718e209b40dd8ad51b79005e0b3802901621dac037873912122ca461081850722005c0dd8da900ed06168a583d728b1005e3b5806f1842005c89c84b700e24d8c03bc4e7217d005e00c9087002e01dc720808682cf00a4058876b00de1ce44848b2918421d9c23e8167030a44e425b930b05f6)) (q (ReplayFast.packedGroup 6 0x1e8439789150f762424594890b166a2eb4265914b21b2080c5a485bd0bb230d44f8411d93fe1b6c50085d913d2253c37086d10e5e242c484891516521eec8a585310406275c1888211042e03741428bad1e8e0474543421794c616ba108c05f0d7e4e92101cf1d03a615c42b6800f03ba0bb46f841d38a62074c1f183eb252e01840b380cd2171074e568847e805f174c35b84d70a62079c2e783e3252d007600a801d005e08cc51d89f313c2280ca2c872f1212245459487bb0ee64f4458281d319d2273414182532642437c16096c7069617a430141f5a1b213047718a8683a708cc39789091652242c5d68963144e0d3c58293d108e24f744cf87a103232d2409ecf47186900be09e89f9076200740c8801514121cbc4888b6f1b2e279c4b785e51b720ab430a81d316723eb40f284f913a6094c6ce8451005e0b8c3e3899f1006266c77d839f27b900be39789111b2e367422882531f5a2ce448a87bb16de242c59a8b9f21b2266c3e487f9133e07143eb802f15ed079e298876a83cb174432284ec83a7185400a8db907621cbc484883f12222dbc3688f490db2126427c89d304a6100a0e0c51327ad04f600e81910daa04f4003842b0ec224c46cb81c119ba09aa0e0c2150daa10ac3b0892f1a36399c0f18b21002a083c172932b14960dd48208fc3091e06f62aa847e827b005400e81910daa1cbc4848b2925e6061497b86d50e5e24245948c991222365c7d682e516724f4409e939f128e2b2c4cf899b19fe03749ee85b916ca0cfc0db41ad8032061c1b8913f1b95064600e8015037a1cbc4858bad0b362424594890b175a4bcc36a8c9928ce40a497b41058d26051c79640c596ca1d7406682b6811333fc2dc8531113a2d943ae80cd00670adc8a0856d159a131a00ec033002a00741d88ced042a08cc06281e30b3e0dfc044927f1349031610a820f08e208cc5658007047e031485f8565165208b470a81911519031600382d5013a0224361954116ee4cac170890504d5007601980150e5e04144858a09055a2cd407a87d1002a36e400e889d0eb633fc28080c483270d041e883771041007600a872f1222365c4fc8a0914760b5404e80890d261b0caa082eb02524cac89284f90132236c0d6801c820b00cc08284e70e5e242459482d51de60b8415b90bf0113022404e41058e5e00cc0828192835b0d042bd410592122ca44858b35002a06b467f8501018a03d66d5862b02ca31a2062ccff0ba20b543e88b65210e032406280f52c9e0cd40a0810483270054397890916520b54298809d0d862d94066954116ee44941708e3f0ee605042aa86d125ca332c21f84c6806700540de872f121624445d68b35155e0b540c988d509d20ab49c78033028e448c04c862b0fa230840bc40338bde465c01941bd8386001c119821507620eec1078031205233b42c18471065a232c5d68b3b01de2cf4478865a83270054397890b12122cd459481930a0a36ac298832d00fe06b43158099246233620d6c3d71405064e00a8c2105aa1dac27f817904d2448c2e4828904e2117a0bcd5bd181a421a0b3c5b90c45055e171904a81671774042802d06ea02cc0c38de4827f31542bd41278e6a242441f84c30702244c6ba890b175a08d208ec6a9106d043e1c082a10de1043608e850d17d9041e0428eff103618041bd8605122d032e1928a5681731424ac040b1873e3272044c0cd16c9021e273806f97ea42fa021c56522a500d60ef8e050dda0b84028914b13f228b433a8a34805300d425b401794460b944ed4015802e010c03782dd024e021484a8549043e0fcc16a82bf005202c42448087072e0d8c39c890b122224244898915175a365c557883f1aea1eec000808918ca1af44c3835700b61ca405180e3002a4ac405c8af5019600b41ba837903ce296a065c5bf138e254408c95050f42215c4cb8b49029a37b2044c0290162005c021806f212a152410f87390112021416a81150196047c0588029002e0b5484a8549043e010c042806f0e72022408a80cb1226000448a87bb1aea242441f82bf063611dc5f68d010741032e39c8001121224446cb890b11ba28644ed8a1d05d617049108477104e04bc46d829d0f8e1e9c1e88b84811300a400b82bf212a152410f804300de021c1b1808507e602c448a87bb2642032c4c383570e520224071c2890cad032e48a87bb0626094499083151212043cb0a8a190b82488408c8477104e04bc2ae4087802e010c03780850eda42542a4821f07e60b5415f80290162084439c8981121624444848913122a04a45d68d97155e20fc6ba87bb0002021c0dd92b101960b8407186610d7a178432c80b915ea041c0c98ef71381041e2df89ed12a254140ab40e3810a0454224833f24a21022065d32101134b544e34087851206f2037d0950a920b743c889a1082e04342d185b70ae615d2021c06f0086005c16a802901621cd448481c11652061406d406f8086005c84a806f06c6152416a82bf005202c423e84b704c20bec1f183df00e204a49b18735122224240438aaf16520b84000808913ce28ec46382e304f626bc0b4952a81130b948fd939c810f242448a8b290f760c54b0a930328ae4e72037c043002e42542a483f305aa0afc01480b104222604094806f0e6a02243308909107e2ca44858851010e032c85f81070866) (q (ReplayFast.packedGroup 6 0x161c00a8bbf099602a4397890b1222242448a8bad166a365c59487bb19322c148a58a27139a337414182531b821b4486c8319089a436c08b834d0b7a1cac2dc818719960a2c1ba85b30aaa1f2a054d629233e270a011c8810421007600a801d00460ec405d80a90209028616a87d101420e6a082c1e30db6085435b820f08e23d741bf802f03ce3e4c21582bf159607b41728761031a3614497892d1a3620d497e8621054a088c79440a9803a02ec35b80230762005405482e105ca10ac7218dab0fa102a6107821508e2174c35b83b1020a3e4c322826b04a604748a5848f125e24c449a8dcd101a36fc6cb87bb0322335c24a85051f2a0afc0548316832309ac2e98399033d047629883bf03ce4e9416d83e3249e13542b884c7055e372a082c6b7005e452c4978dcd027502ee0118015076202ec17082e501ef13fc21540bb802a008c107821508e2070c1c383b1047e161c3a580bb03c61b6c5918c051da2234435586a9166a335c2d6849481770054011820f042a11c40e183870762007407b842b017615941da820f08e2452c4978dcd092a026466b850503860d8449a87bb1ba2123c1bb9241020a1dac15f8a99177e1404135893904a6076a082c6930eba17b479685c5028e25242ae826f04fe445205dc023003a0ec42988015042a083c1c381c301ee10ac2ec9241020a0afc3ae909505ba0b6c1df83e30c66085ca5681bf0da2003c3b08571125a131c41a80bb0551041608281bb153236942dc410598e22a640aa85b881ef11c416a8035229624bc6e88dcd19ae125428280990ed60414136403585aa14c41228f9f0ae215b40c84023823a00544fc872f12162cd44888bf1003a00d40118a3506fe03dc19f94dd179103de08e801d006a008c2e986b71f2203d630580ad82c607b2011c0151b7228244fc872f12222dbc6cb86610c2a02b417080f51f26279c32282e309f2274c12980f727ba066c091899f168e008c57b419b8d6e174c2a381ad0ace09f207bc0f5015a174c35b833f01ee3e44298926707c64e9207ac015141202b46dc86b7005e03d407bc9f90e5e185435b891116de365c330833f1f22189c0a384f913a6048c129819b0346089c1cf8b470e3902b600a8a090e5e24543dd80ad1f2619144e99321057e03da056c0151b721adc504872f122a1eec4858b35015a03d63188d8e815b1adc00a8a09067e189c4e99321057e03d47ca4035823a00545168a0913f21cbc4888aaf17e2242c5d68035146a01fe2df8c0506fe1cea01ac11d006a007400a807f145a27e4397890b166a2f2404c8219015a2824397890913ce36e40fb890b166a0d840458505179202649ee85d91222365c5d6896f153217242808273233e1c5c79682510ab909ce34986ab1692493c3e483cb0f4e430c1bb8328843327e45168a091b72022c282872f12162cd403f8bc90132176430a891117e2198436895ad015a2d1c10c92411532172428081e1064e1a2c31b875d26c206ea056ca990b72061c72c81bb04e500d608e801d015a005403f8a2d141227e4397890916522444557890b166a2eb46dc8bc90116301404c8505146a00d4147829c854308ac504896f1b724f745a387a1053f2d246ff40ad802a01fc5168a0913f21cbc4888bf1015a27e45168015141236e404585050e5e242c59a807f1792026448886d112122ca45578bad053a00d616a87d11532448c1348035051241e2056ca35015a0dfc386922e853b176478e8245042e15c42b682d903230334336413b81ea1f4208ec01d0276047417382e5002a1cbc4858911121221445b78b29107e06447c989d5238a1f1c401829d0c2a06ac0c681ec853b277c32289bf0506094ca6f419185ce0b9401790bf005e174c33086d10dc20c4478e88551b563e5494b83f3168504ee08e801d05ce0b9417080150e5e242c4888909166a365c5578b29107e064409d829d13ba251c13c89d4853b005427f428f8df21bdc101823684f30d3c238827884f72a345a4871684f347149ee87a1040b2d2432d413b802a27a44ff92f7180a42fc09d8a01048a1be437b82038ae2003a0c8c72f121220fc4858851166a2eb417086d10db61b843b783110f422e4c42a813b040a080c4ee894713aa4e7c0c842058b7a17640cc8a2513e20d3c61a847127ba2d22101c2e10cc2080c10289ef043f0d845a1420588e63a3c1fa82050d120f2c82084e5043e074462e42058cc2298c54582b70176032497884e483230d3c9ee81908277275c50085d9040638f41ba828f04ed047600e8015023a311c35b85d30da21a2c34494171f2208146d5813b0e5e242459487750aaa452c2e986b70c5a085c2dc81e909f9047608e8c4684c7196c54686ab04c3069c38e42458a62176411b8f1d03a508de37c86f7001e034c26383e30cee4a62108cb4903eb1174546871e823b005400e811d0dc21b6c368872f121624444848915166a2fc459487bb0422256c4f78a250bb2452c101853113ba0c4474b8555043e410427d92d3244a07d210fca250cc23e5c7aa81810375084600e8015023a005437186e10db61b442c3874b0622084414287a10e5e24543dd89091652242c59a8bad099611c48a590d91692087c4ea8235950e0d44aa1421f90ea1fdc48a87bb1222365c4858bad011630d4796852b0b8a445422b821d9b82053a108c015050a) (ReplayFast.packedGroup 6 0x3d240228a350dbe023c1b087a110824364011406585aa019463840458da20a441d8896f0cc21d2c30a85d9006a37f41b089d3168e08ac11490d9264245ac3e14027803a161c00a8179008a083c2158471004e019c13f80750ec224c46cb892f1a36374449681c3047e0e5c0c6830503c616fc184806b008e5634429825b15021eb43fa8881100a053c0b98ae1049617fa033c04502f210ac0138761126a1eec4988d97002a083c23881c3047e004c00e83970b0e041407d8067043104162158761126a1eec4988d97125a214417281c3047e161c135825319ba1c7418990df0d261aac15f81d303ce1dac2b4842315dd03ee3b089350f7624bc68d892d041e11c40e1823f031a03ec0f185bf061201ac082885281f72c846e68dd105ca083c11f85d90c96060431d83751f8615a44cf87a1010d009e0228179002600742c386d10db61b8437181e30bb2009c4978931126a365c3dd80fb1b9a176421582e5002a083c0e1823f072e37f4135825321be1e840118b4921b61c7a013c0130db6078c2ec86d1003a009c07dcdfd00eb0a0413540278dc61b843e3880308563a5c2aa82e522961b6c36885310026078c2ec801d1bfa09ac54c807504a616e416e81291996061c0ba863905160ecc2d9811702164ebc18c8147004e2122043d0d9169208d2022c179003a0114043801517ea0e5c2c392f70ec21dc43b989470ad20b9c3d0872f0f7e2204485891112262cd46cb8bab040a012c22e8d9d0e3a00e41818f52808b05e4009801d002a01144ff962d144a17644ee94670da20c44512895b0e5e24543dd80fb0aee4c846fe89c881f71cbc4858b35144a08442f480fb1bfa4d6a022c179003a01143978909165200547bd84cb072e161c8a9828503370c443fb85690dc61dbc39789150f7624446cb890b166a2eb486c821c808b05e45fa80130cc2005402285651d2e455c4eb86e1033501161428044843b1e844408b4903ea0d442f4821f0be901d6531821700be4e92022c01d0026087439789150f7624446cb890b166a1b8c37087a111020c440228531002a132c00985d90da200741cb85870e9637f454c85b90252332c0c383750c720a2c3e583b30aaa1dbc2d990d912e2045c0fa807522160134167421f8bda171405d421d802a275c74b8555050a0b9429885d90da21cdc48889151b2e1eec4b88dfd1532270c2dc82531b82061c18c844d0516185a10cc2e70496437c38b86ab03a7179c1304191933e1e844cd8b4906a237fa0bcc179002a06441078471038608fc1488013011e074c2b2892f1262346c6cb821903c60c2403585450266097210cc5d901421a4c66e842e82f300540c881c30522004c00e85870db6078c01a81791262365c4968851125e37342b2820f08e208fc1cb822d0dc61b8418887a11726008c1a8850f1f4e074424b4179802a05e2108c405080e335a0f5c3e3083d076e099817283a7076c3b941bd8fb6032c20c419b86222154397890b12122cd4428883f043d0646009808f002a2fd40bcc1db2295023e16a8531013a023c7cf8679019a0aea047c2d50a6202747cf86bf019a074cae18e450ada003a043d5bb13b9004e043801d072e161c00a8013076225bc51d8a09145a36e44f386950b821cbc91090211216244412d8bad11ba365c9f68c8306922a043fa88810176117436b808e817703ec6e08251029d004e043801d002a004c46a84e7017608fc0038233041e070c0f1842b05ca1d845da82d7125e24c468d8f2519ca0eac082c25b18a502ee05d8179144d02ee27380bb2b76278205dc3970b0e1a5405d4013810e004c11981c308560b940cd4013810e041400a801309961cbc4858909122a2cd459490f90f764f443d08191144e067ea338c9883231a545a4945909924362082c087003a161c00a810512c6280c51389e128b21cbc238890b1222242448a8b351b2e2ca487c81f70f7640b44cf84c900eb1fdc86c8a87009a0d4486d821d00e904160828179a8ce2fd464c4105872e02ee14286d50e6e34448bf908d1216242421383fd08ba237459488811d7606146089428815315942bc4087802a02ec043800704660ec41078ced0386078c0bc826b01521f4404e85050aca304c85f40a99bd204140544179976a147487e40a99bd202a4b23811d028e055457088c3165240f485f81bc823b0b5408e40a985aa05e42e440878176235400a80a90fa202746d581eb010e28ec5168db9219228d43978695233e48843cf9021122204bc1c18ce50bf502a616a80151bd2064405d801d002a0e5c2738de90d2623542c3821105c20b9c8e081bf041201841f980a90e5e11c44888d970e2a1c5c18188db1a8902a616a8a0313fe02a45678c71033e237a108c4e70b0e0844397890b1222242459a8d9716521c5438b8b0521b6092c6a2421191aa0b544ff80a922ee31c4497819f9ba2019205dc2d5002a02ec3e8809d0a0a36ac0f5819f04660ec41078ced03860eec1eb8565125a214446e846d159e06fc2ca419f802a067c51d8a09145a4884397814712165694891419f802a067c1708b77181a33620cfc5651c7d02ee00a80bb0762070c0cf81db85c213fa0cfc23303372ed421740bb802a37a416a80bb032328ec5169221028e04760bc9122817700546f48105177e02ec17091c10fc62a52082c2d51b5605e40d840bb8d26))))) (q (q (q (ReplayFast.packedGroup 6 0x28644fe89570bb218546f7872f12121f6c4cf87a1107e2194443808916924f741a7834914be0e146fe8fc3138e0a0c0cd40898e5e24446cb890b166a2eb42ec808913da37f44e381251b8102264ab813c80eb02244998d751262365c00980db00ea08cc6768007002a083c121844f22f208fc59c82eb1e09022603a82330026090c64280da810f58a497b407580ea004c5fa808381b60c34642947480eb004c11d84f7002608ec03a82d50ec901d603a8de9083a01841098015023901d600982d502c1011623985c7069e305c2f6851302da230a021c5f70b8e11cc1bf8193132654aa01cc3490ac21e9c53a8513175e416a013c0371ff90076069857109f9004e009801d004e0a1403a802f8ca251540b19447020239245b283a2804f004c00e8587002a00bc1d88027085600e404481e30db61d8449889351b2e1eec02286db0ba6198421582e5047e17943a584a104d6094c74d90df0bce47344724039876210ac1728015041e11c411f8007046633b464c892f125a24c449a88dd1b2e1eec01c81e30b8e0dcc66e8f2504d60a64a238313062a425457c865280730ec421582e50466326449a87bb1262365c4978b211b9a33b40038015041e08fc1cb86430ba20284250927104d62c5412980dd0e360c4c1608e3d084a0312013c01300720a4400a802f041e11c41d8823f002600741cb8587000e08cc676802703c6010c2b290bf1dbe24b4498885111ba365c2368e7306e63b241e881370105010e6768007011e24c46cb8cdd1f5609aa013c0070c8617440138cff217e140449880fb1b2e041413582530e3611342e8864305aa49c4aa08b15019200ec26d402f802600741cb8587002a010c4b78a090e6a244448489151b2e20fc3dd802f13ce021c0448a35008a2bd405789d304a6013403380c399ba36742f381d3239a11741718c26815f174c250404d8dbe1cd4484883f15ea24543dd891116de365c4858b3504a6019c3d08881015e013416081f5063607f47b440af932e03141088dc0808b1adc022408981ce02ba043c043005e279c00a8a090e6a242441f8911155e365c6dc896f003a0e5c2c38a3b010e432451a85c715064aac57d806b1672096c04e8a970496094c8964087808628ec017801514121cd44888d9712162cd44b78013003a0e5c2c386430ba2128493889d31b562c5406e82dd01121b446ce8c3f010e0312044c5d10c8641ac31b81ad02860e2409080c302ed00be00a804314121cd44858b350026007401786b7027500be5048db9005e1cd4484883f12222abc6cb890b12de0e5c2c38a3b01fe432451a901f00d62a0c57a8b390112027207fca090e6a24446cb890b166a190c2e88cff0a0203ec36880fe820b292c6e292fa81ff2efc09d884f13a503ee835863702860e24366402f8e6a242441f8911155e365c4b783970b0e00bc0138a3b219228d42e3806b15062bec59c809d01124aaa062d0db034d027639a89150f7624446cb890b166a179c38e81d308ba436444082270f410226099896f0496094c62881da8087004c00e8089013a0314073873512122ca402140e78ba61adc32188791e7a0d941ad92672ab60fb2062c01301121adc00e80458a62079c0229094815f14c435b804503ce174c32188791e7a3ffc93380ff153216e42798cc9075e0cac2d9409d802600e4044c089013a2c3c0c2409d8026022400a801d013a11c439a890b1222242446e8d97155e2ca487c93d1133e205c42a80a109ce3bcc3b094592996171c955806b0c3a2ce462c8133039102862e886430a8e05747418446813b58a458792f681130a44009801d072e022401a801d00261cd44848b29011f009c298889d1de60b8406287d0811300545019629011d009e0448026811f0b54a2387371386244448482531b2e2ca438b83d70d260272022c46506ca07aa01cc5d30d6e028201ac4730e6a15946db890b12121f2c4288b2921f24f440de402783ce52d443c4013804e0ec41428035004e0ec400a8a2d14121cbc484883f12222abc6cb8db90026011401c80871b3a274c5df8a350b7e2bea043c425084e1f2a01cc013004e28b401a804513ce0ec400a8a090e5e24543dd8913175624446cb890b166a00741d8896f072e161c02390d900ce0b8c12987c70f8200e47a9404784c61aa432d404593ce0ec400a8a090e5e24543dd8909107e24446cb890b175a36e44b7801d072e161c7a48045146a1b7c02389d304a60194033c2c30636039c0758ce280cb1e840c8804d0045011e4f3818d0b0e011451a86df076228243978909107e36e47a489150f76244c5d589111b2e242c59a8bad12de19841cb8b9b0f8e1e843e0808700720a841a88f53004501161d8872f121220fc6dc8f490da2198430a85d91bfa274c5a383b10e5e094c48a87bb12222dbc1718ffd015e0c6201ac02707620a141488027076200545168a090e5e24543dd8909107e24445578d9712162cd45d68db912de004c00e8045006a28d423585bf15f6011c03289d302de019a032c3b10e5e242c5d685bf00c9019e42090d9032100d61d8801514121cbc4888d9712162cd44b7801d072e161c01a806706c2098c210856311b61f2c34984250016367400789d305de4bea033c5d901ba298c050404585220ec4504872f122a1eec484883f12222dbc6cb890b166a36e44b783970b0e) (ReplayFast.packedGroup 6 0x46dc2f180930e5500ae00980f724f6005c00a823f041e070c772823313421a4c0f182f30856021426986d1008a085401581b907761e4487784732b22106c2328a9d01760dd47b9402b802649ec772879121de03dc26989a1012218943838463017636ac01595a8812315cc8f7840f25d5014e3dc8cd4808732d42f740178026021400a801724f6010c35b85d3035e2d0428091bf00a6016c8878c4b0a3e07b4031c0630c0e0d9484a8a7880c7174cb1781e11ff61a2a02dd45502c6060c04940538dea016c2408a9b05aa1104722857c80871cbc00a8013010a1db46dc80910086244c6ba80c91215010e048890b166a2dd4484883f12222abc6cb89130026005c029927b010a287450d8af500c6271c0218a1b138e0a0c50e80df0da6094c541869b0139018e03b801324f6276c48580150eda36e450e8a1b203e096c4888aaf031a00bc03189ed0dd20dfc794952a81231cbc009801724f600544fe80850aae01dc4eb805314024e84501894f0eda36e448589111212214c557883f04b651e4016802f13864ccc4d74077802649ec00a82d505e2299454a82b31e664972029c013002e49ec042876d002a18540048db900a601dc0f2872f1216244c59a8d75015e0242064cb35015f141c0644091943a271c141891116de365c1298dc111b60bac1a287db00d2221c40294df08b901de00a80130eda36e4004801724f627f44eb80770e6a09fc1418f39138501de00980850aae005448589111212244c4288d97107e35d47d4802d06ea292c4e1801505060dd400980850aae253c2e88615020e33744f486d10c8618da029c01324f6005416a82f117ce29941598a94802f00540098091002e27fc39789131aea021450c85070aae34c200bc053002e004c04280af00ed032663b849280a7005c009808508e602bc02980910e5e242c4888aaf1b2e24240458013010a11cc07f89db03ee2cd4248834909262bb41b0883f10a2198404f8a1b0b7e2bec54087a710ee0f5427180e10045027e07f8013013e26a200bc0af01fe024400980530cc202143b6801513fa275c397890b1212244c4288d75040220fc4a78db903ee155c016858f09be116400b40af8122004c0298085015e141c39780ff13b611cc48481f7107e24445578bf11b2e242c59a8bad12ae143c28985052482027c50d85bf00fe2bec14280b38b7e02cc6ff85f10d5603142ae804d1b3902ce1a48a810045027e00991bf01fe021400a86f50bb22a6402d85010eba1afc53181e10d220ce404f8bbf1cdd02be009876d002a36e400a80910026014c04289fd0a1a141492080ff002a275c048801300a61cbc484808503ee20fc4888aaf13fa253c2ab802d015e28045fb8ceb15f6043a057c085005a0dd454c80b300b62f7c5df833920f2024c3ae826c80a70244009801501fe014a03bc72f07f6244c6ba8c7680a7021408a80af12b628644ff8a2713ba141c239872f121624444898d971aea01dc4298053072e155c2e640778a0e0804151825b07a201da057c115010a1db408084730e5e242c4888909122624545d68b351b2e2dbc6ba87bb015e28744f0850703ee0fec10080c9013203ec0a380e7158627345a382831e6103ee897826d057e1752057c1010e5e0214239890b0b82214c59a8aed1222365c46e8bad1212045407d81f7015e141c15183d1079e2a5c4cf81c50db219aa057c08508e607dc08a85c1186a2bb41b08c6b01920d2436b80ae81f7276c659848d01f604bc3f94101822a1db450189fd13ae36e439789111b2e0bac4858bad18d6242424685c1129e021481081f7061e1cbc484883f1222365c4a780850a1a14242f986d3005a245c2bf40ff8026005417884fe81f70bac3e3409180261e441e0809081770e342d84091802626843498791010a005487780910ade134c36880bb12b627fc51384730e5e242c48888dd1b2e2abc07b88d5144a17cc42986690e2a34e402593dd04b60f441cc854281ef134c10386ff081d02ee3688085017611cc397890b122224245d68b351b2e07dc064c717010a2bb41b0847319ba094406489cd01ce051c2ae912f0a262ab2073c5ef1e5a235429489f281934884635814f06923f6205dc6d1010a280c75a92210e5e242c48888dd1b2e26c43358cdd16720bac1e781c70bf502be0fb85c1244207bc3fa888108ba02ea048c9a10f22021416a87671b5608240d891c105760bd42e18090811f14647bb408988e62cd4044406f8b821a84037408990a2124c0e8905a80eb28747038a1a80df05342f74017864a3a8a009c01300ea08ec0d78075002e004c06d8015048608ec920808f0a0a156c03789331aea0bda037c08f0ab61dd45aa82e101ed005e03a80130476036c920808f0a0a35e4009823b00ea023c00b80db1e1a01ba00bcbf50112005c03a80130476036c436808e8113005c0448075002608ec06d86e10e5e242c4289241011e14145aa855b07f6416c3f583588143268c2cc408fa48214f429d90951bc5022600a801700ea004c11d80db0e5e157c4858e9710a2275c9208a9905aa14145f2846f21ea16e200bc075002608ec0d7801301b600544fe80751432291c485891112122cd46cb8b2901121dcc00b8b290ee60b8472187710aaa4f444ab85d9217e09e487c804701ba085c030853b046d0226009801500ea036c37186e10da2)) (q (ReplayFast.packedGroup 6 0x290c1be89d681b325f439b800d1216142c5af80d913b501ce0398104815b048409f926b024101ce03980ad146a25bc4f380b7858a1cc47c280e71216242448a851716be20fc3dd8f8f02ae265c57a87a080ab058c25094550c2212ac02a40ad80e602dc4af80ad13bd02de0398219128e2cbc073873d05ce0402056ca5d0e6101ce0728073146a25bc4f382c50e623e144858911121224545af8bf1155e1eec0a18a431f1e174c35680eb00d602b45048db9116233e40f740ad8d5a1a4c06d858712de28d424482570a4e27e406e87a306fe02b43898e3280e708dc4af89df299601cc05b8a010e6a11c44858909171608aa05bc58718ae0b1424487311f0a247405b86ad0a4d08de11b87311216242459a8b5f16522c441308219273e11d412242619ef64bda11bc0e5027611f439889091652454c2aa82370db652f210cc2e5165d01ce4ef94cb14360b14039918b1e7507ae46d80c480bf0da402f85d30d7202b46b48096815b424c056861083971b6c8fb40e581ca04160948121027e2cba072c0e513ce28b439b890b16be1e4a072c0e5144a519c59740e581ca257c4ef94cb058a04141368a00820b0b144af848904c2161c39b926b16c6247413786b30d62149a072c73112122ca42df8911155e04d490e890b175a2d7c083819921fe20d40f581050432099434e899f12ee205c1648b6301ca09cc39284bf03960aac0988bc484e720fc41a85bf10a607dc7e289af0552186c3b784c284df0b9405b4241898a0902136c7371f0a242c4848915016e148c5af8b290f76320474b87611e320c4a132c73712162eb42df8b5f020e242400687511bfe0b245958349132e122c0f7426387d2112a0afc15f02aa49641324261858a286c0398f8a84bb1b5c1fb424f8b7208a2126cda304974f4444242459b4647fc442423fa7a208b211dc88f015501060e4804084734f44063899e846f14b412b84fb09fa5034a0340eb89462e6c075899a844304f4027899b1356239c4cf8d390d6a15420fdc25301df011483f81d281d314bc2e986b907c6135c2e740458e6e244c5d5891116de242c5af81fb006e0114074875301d603bc2c0404592122ca4063822113362424594891116de0c444cf8773235201120fdc6af049e1d440fd8e8884431ab422b82210019063e760818e846b174420042318f66267c802899a845b3dfc0738be884572d7c594897e845300741ce800e844f131400d42259682007a10fc511179a1d3a10ec9dd045e276a10ccb5f200625da10bc6d112361a2441883cb09bd084e172914a84132d7c46e874f0cd214142c8408f811e083a103cc3721ce265a102c01f0855004e009863e83fb004c24241eb802629a2089c0130225007e009801e8213004c08440ab802602aa053c013014d0156009805483cf004cb6441538026054a0f0c01328b9076e0098c5e83a3004c74841cf80262aaa0e4c0131e2507160099390837b004c2d441b5802640c20d8c013077106be0098d98835b004ca1a41a7802655920d1c01328d1066e00983948327004c0e7418b8026162a0c1c0132a3906060098cb682f3004c9e64177802606d20bac013204505ce0098e6082db004c174416780264dfa0b0c01305bd056e0098988829f004c9cd414d80264eda0a1c013298504fe0099462827b004c4b5413b802609d209cc013147104de0098230816b004c05a41338026281a094c013146504960098a208243004c520411d802627da08dc0131455045e00989d0822b004c4f2410f8bc2140a083c6b30ea207ec2f741058e6224245948911155e242c08282c90a9904165af8c8112ed040639889091652056c4cb80ff859a153207dc181189503de0098a2b14724e6c62f8ebb19623264112842d180e50a2073c6ad0a2a0032070c3bf0b4d037e6ab86a70e6e242c5af875101e224245948f7f045e145406f886f132d037e39b891116de365c4858bad03f6093c2fa871f03460e7c52640c989ba19c205dc0f10bde534c0fd8526815f46941fb409f933e0c444a19052802f11cc00b409d8b960ac2049ca990b7238140ef80512281024639a89111b2e242c59a890908e243e40628ecb1109023e00982430462113c12640778a462952031c3bf0c5a0e3c66585b91531017627d83eb02cd014e4ee89d7186a2752022c2270d0100be6588ebb0aaa1642015c007226608ca00bc47b228a214a00ac507040212442ab802d19aa3f2c04783b68027005400b820f002602140158243089e141c022802f00a6078c02e86b7035e2d048df85010f7a062c10a8c4b00c6147a02ec01703c60054107844f002602141218507005e09ac239823f00ee001c119842b0b8e1b4c6dd90fc80a7004c0048017002a083c015844f010a090c2838045005e09ac239825300ba014c10a405d8ba2083c227802f0486190c9388b1500ba08e401d9035067e3eea017d455005e079404c82151122078a022c017002a083c0e18013010a00ac121844f008a078c07f842b047e16fc283813908e640d43db8351117222dc45d88b51642046c6cb81f71a561aac09f4045802e03fc21581c300260054107802b0486113c04f8233077601141358009038602141078473113e141c23990350692141c2398f1b0f6e252464d88b8808b02142948973042900ae00980150f2249ec77280f721de00ac6d592772b7a) (q (ReplayFast.packedGroup 6 0x176401c8083037618e406892d31531020e00b85d901c501ee39b890b16be01ec04189e680f701f439b890b16be54ec2888bad0186297403d8087137d026e4a7809a81bb27544eb86ef13b9030e5938ff8810f251c06f89dc80fb021439b890b16be24245948b35002e01ec0268b1100fa279c4eb89dd273e22f4126407d8e6e242c5af807d01071e4c516407d8e6e242c5af8a43058a1a9ca33807c80f72efc00b4073802e013623e8a988073005c026888300720214024873712162d7c7f8851114064efc4eb4049810a190c2e886f50416391c91686370bfa0e2c1c4807a8073005c026888300921cdc485890916be2ca47f88039002e0134441873712122ca4024890b16be050c59a8b111fe2021c29280c31d2e155428286430ba201cc0758181098d01ce00b804d1106037439b89091652242c59a8b1100922d7c7f88143010e149406180830b0e0e5c039875081d71a4c0bc860d06ca0d6c0b2815d03d2018206ec04d03ca005a024c017009a220c06e84770e6e242c4848b5f165200e43a7869310f20cfc02440dd802e036402640c3802e013444180c313cd036632185d1153216e40c3815d245a3944267404d81ba25f439b890b16be290c06e897d009a1cdc4858b5f175a3fe44888d97002e021406c85870a520e5c4df82b908ee236a06ec017009a1bd404280090e6e242c5af810126360374059c6f50bb225e4665838b2cf9013602680b30e6e242c5d68b5f1ff2006c39b890b16be00343a880f112122ca452180c393ae4e7c8ff824a8167005c5df8e2f058a1a9c3049467145901360598737121624245af8b29009a02f60c28142809b005c39b890b16be54ec28280b3020209040c385dd098a24446cb813b009a02f431c8f5507164fdc1d98d2d097102f63688fe90e2a042c80b404d81661cdc000804c8167005c23e8737121624245af8b292a76141454c80b7028631b404184c5095e0cfc8bf819e8137282452e89d680e70b1c078873512122ca448588dd00e61b546588c99052a0f4a039ca0301222732026ce2f0d4e297451640498e6a242c59a8b5f09225672020c51114d900e62888a090426275a00dca4313cd005e0398085002e04a400d811d007204cc39a890b12222eb45b78bf1155e01fc0ad811b047a174c395850100b607b477e81c48073005c094801b03c20474039808508ee1ce4485891112122fc4557883f02b62bd402092fd0071010610c80bd103e045a01cc1290236026c412401b802e01cc04284770252045409e80410b0e0e5c39c890b1222242448a8bad166a21446cb883f0f762bd400d8133009200e408d804d022e058ca2a865102da02647858612809b094c02680c28037131404281290e72242441f8af512222abc23b813d0166006c1b38117017a07240358993034502f611e8104816713140948739122a1eec4888aaf121204f408d81f70136045c412828900ae26bc848809702ae0afcad4409b8252046c2df8739122a1eec4888aaf12162eb409e82530136064c5e2886b173605a43d0827d05c2091c86f8347053d026e1c089af132621fa024c0bd0a260b0c0794039907e2bd423b836103ee02cc02482c327ba055c01c401780e602143b681270226005c39b890b166a2d7c6dc809b024e01cc3b68db9002e1cdc000808501ce24543dd8909107e2444557890b16be28044eb89e9148647fc5b882c506fe2bd4075815725fa067204dc51109223fc43a7833f0ba61a4c07a8610802f044c0938073010a1db46dc873512162cd45af8851162207542888d170922447c1af8ff12b3e1d3c04d833f0d2607fc3d787c91abe1fc400b83cb25ba0a6c29041d5824e1cd44858b35162224543dd8909107e24446cb8b5f00e602141cb80410b0e28044eb82c523fe290c5b880e715ea03ac28b8a8d03a5049e0ea8737122a1eec484883f12222fc45b7890b16be044c2f28073010a039c00082011f1e08640f78517024e1f244f8939313961fe40a880370256325a0f7c1d50e6e242c5af8113001a2d8c7f88693057e07ba093cf8f0002021428b8127132d08660b1945501ae05b4229420193aa277c1d6837f0ba625e40ae80d703da26fc40f860e83ab044c02083670e6e242c5af820103aa0d9c70f8d690d262d82100c50524b258bc7f841d580e6010408982270e6e242441f89111b2e242c5af8367072e161c04289df128e26fc3ab89e1168235a43498af50571044e03980850e6e242c5af953b0a2e14545d6819912222abc6cb81131f1e265c12489150f76242441f8085024f0b1457a81570f41044e0cc89df13ba38bc2df91a518aa041c5f440d785122fca05bc2590e6d01060398085016e04f408a81250e72242c4898915166a35d43dd81b5008204cc2398507088a08042cc83451a51010605b8073022a06d439c89150f76244c6ba891117e2365c09280d7025204f40428113022e0a241988057023a2d040204113827a3bdc0ea8c1881af01cc05b8129010a044c05b8073022a04a40928739010a046c05c85bf0912244c6ba8909107e24446cb813d072e11dc2ab802d021a2bd41c081f7024e2a0413d40138a0e31dc00940b780e6021406b8073010a286c4ed8957016d035e28587371216244c5af8d7501ae1eda0f7c5d3288e25e40f68ad2820b35a45a04101aa7608742858793143103963d0820681bb) (ReplayFast.packedGroup 6 0x1cbc4848b2920be24543dd89111b2e2724b1682530e7a03ba03cc17501b6047c0818bb127a203b2027c09b002a007c04d80850cc201e4012c4730a220054148872f1aca363c48582cd059600945af88510e9e101402787af10f61fc48ec8321031d01e603c809b010a253c2fc89ff17ee2804523828501ce355c48589110a2e2eb45af8d97155e339408391a517d1026e03c818d013625f446a80b1050a000c39b80b7001a32f416682cb12162424291855d175a2d7c097848b104d026e03c828502ee02f4288809a817b05dc397890b16be2cd4aac8471175a06644848b290e9e3594b65821103fe2e2c542902b00f9026e00a81590b720a24282851b02ea34641144005800a104a03cc0792406005203cc0bd00f22354144809b000501e605e813b050a00348368505057e03442858175002a0a2402b81592b5209a42ef8241014a18d4030835d07c20cf41c980791cfa118491985b681a3005423e828902b256a413485df00ba029431a8e4500c20d741f08e7d067a15f41208392800728945168003144d02f63538a250e5e24444848aaf165202f4064c0150512038c6e782f1111a16f40b480ab0da2187205ec6a7144a25f400a96cb2d56445c6db817508fa1554296822900ba055408740b381be270a02cc5d90dea01644bc40b1940228240018a02815b1a9c9b340a98d2603840a6409ba0da47f465340878a5e15b41ed84c681071bdc1f4890e80e7014c143898e80a70a1c08b40418506270a00dc9c705fa270a00ac2850029005e2b68202802b006c00b804100a6005439c8909107e24445b78d97010a18540f280090306019e08e84771e92045c12981c5006e1a040958ffd183d0056020801b00a6045400b83970092220c09c8133010a179439a89131aea242441f84770c2a242c59a8015122a1eec4888d97027a0794004811704a6370417588db00ce0d143d0888103e9014e020801b022a005c08d80850eda04f430a800900a6047439b890b122224545d68d9716de1eec23b88db00e62efc08b81832642094c6e082c30582115c02787cd11da201439f86f301623bea039c11b00a60474004873712162eb4042847711b624445b78d970eda185417092fb022e060c17182531b822d1c3e380b12a99014e004811b010a1db409e8615072e14a408b8737121624444848915175a2cd44288d97107e1eec23b81f70306094c6e086d10852014c189831921be0b040398125018a293409983fd029e4c6c059407388ee155c016858d0aa5014e2148737122a1eec48582e30fb62d1c44385c122fe214c1fe82931dee1172020c0410036014c08e8121022a005c30a81e5022e04fc39c825312122ca48168b0500d220144888b6f29bd014e02980170082006c09080d902721cdc4848b29027e3262020c04100a7006c05640418036046c39b890b11ba04844848b29175a03dc08a902d122a1eec4888d97027a005c5df8117009a04cc09f825326422c1486f899f0f4215dc5a483511b820ffc34f403981f2131a00dc0170036021401c873512162d7c004804080732e8401c8751057e006c042874f0a2a145c029801703ca1cdc48889091b2e20fc000807318da290c16589bf133601ee66e847710c101ce2e886f5168225e40ae8187224a4a7425284b104f900e600b8009003701cc39a890b16be006c04d911f2a52005c02980730e6a242c5af801b013614443a786930f9e447c0ff8b3508e6119c043401b802e00e402980730e6a242459489111b2e242c5af813b010601ec3a787510036141415f801918da1b5464c82ff208d006654c80630b72428400c8187224a133c07e81410cf216ec2da843b06e1020e00b80530e6a24543dd89091652242c5af86930f9e020c7f88143280a1d3417293211d15020e00b803900a601cc349813b0106018e54c80630b723fa42b38019036e15c4085861e8107005c34980390e6a242459480db00c61b44a5e404180821d3a03dcba112a901ce039807b0e6e242c4848b5f165202f203dc083002e014c054873712162d7c521807a815319140b188391cd5020e02980170d261f3c0398001010607fca9480878e6e24543dd8909165229744df93d104a641fc11640838072014c00b86930f9e1cdc00089150f7624445b7890b16be01cc30a8753080e145c03d86af14ba1f244e989f9100600dc12981571df501ce5d0808300e6122401c8ff102861d440788c6d0daa1cd448889091b2e2ca49798c5b211a47dc0008ba68107005c029807300721a4c3e787372806242459492f300021a5c02289cc80fb11c4442407b807200044f389d5008a26fa029c07b12fa1cdc4858b5f148601ec4be87371216020c0c688dd175a014c042800d0a2a02dc63680f113ba01f48ff85c10aba04bc09680c914a1020e03d897d0e6e242c5af8a4300f625f401c873712162d7c3a88c6d175a3fe40298085001a145428b89d513ba26fc03e82cb193a05243e483430f4d014e03d803901062d344be8bad16be1d4463682c513ba17040294083810601ec4be8737001a242c4848517175a2d7c5948ff90ea231b452189e701520b2c103408380f625f401c8735123a242c6368bad16be32947fc961b0a0a11f424485c1193a02ec19f8587066501f64f08db313b901ee01c807d0e6e242c5af953b0a2201ec06e879313fd01ee03d80170dea)))) (q (q (ReplayFast.packedGroup 6 0x286c6f08230808b000c33087371212242c4288015008a012c02040458e6e244c0008909165211d448a87bb1aea24446cb890b16be2e7c00181cb0db636dc01680c7008a07ec4e34045831a0cc40d595b4808311f4074852d2362026a017c7a1133e30dc006891d0a46156200ec73712122ca400e937d1f9a00ba00ed0bf003a1de2017c73712122ca44898001002a24543dd8d7512222abc48588dd16be2e7c1488475005a01d450e877920be15542e387e900d6082403487db0d4a207443d95b6805b11d465c811f035100762858d7880070a1400e8015003e000c00e801500371bd42ec82f10027472c05340038006006c00e81330e5e242c094808502360094484883f12222abc5f88d97166a2eb409e80130b0e2bd403f80470dbe0192012c4730381004e001801b02661cbc4898d75003a02140098124803b000c08d801505220484523890b1222242446e8d971652007409c8027031607440ed8ebb19622ce4012402785ce3c3a011c139148e048409289091652420c094401d8006006c0998a4712122ca44888d9712162cd41428121023604f49e880270b0e00b42398f7f06c21e844cf801d072e0704011402d8006046c00d8133050a291c48589111b2e2abc4848b29005a009c2c3812127a224543dd8b35027a00bc08b8253035a43e43d088a500662d246e090db0a56022c01140338232435c18d402f8bb20054090898d00f61dcc3ba85b90da2155402e835505a2075c48784f1057500b609081292ac607f2013c0030242006c0998a4712122ca49e88015122a1eec4898d7512222abc6cb890b166a0a1408d813d024a06d468587b30f42009c016898d022e024c77b402da7a21ecc4cf87730632094438880a0804f048409e812903fa073c5e58f1504f612ec2224025825a2d5a00ec003003604cc239872f12162eb408d813d035e4f745a495428037005400d802f0036000c142873712122ca44888d970242007409c814d03a232644c68182803b01f400dc0030236005400d801f003a000c08d801b002a009c01281b90076000c08b801d02520a1439b8911155e365c0c98d9d06ea078422684c5078d009e4c388ff05e21b447058e8f0b3a168443340258006046c00d8129050a1cdc4888aaf01910076001811b0036021409482850e6e244c6ba8909107e24445578b6f12162eb409e81250172032408b802d021a2bd40be401b82520a1439b8909165224445578121039e04ec5e587710aaa059c0f084c50aca005423e852d003a397c2594003802a006c00f80030066006c042876d0c2a1984012872f009e253c0cd890b122241b416682cb050a039c2858b5f1b2e2dbc4cd88e90082270c6e08cdd08521bcc01382b8808303ec00a4033802a006c001802f803e02142ec80590dea25e40f38e8f18ea0bd42e1401b80f21cbc4858bad16be030c0228091194a006c28880408037000c03c872f12162d7c0488ca527c20afc0228909165224446cb88dd002a141409d802f0e5216e40c3801b006613d49a48dcb013e16d48a0843d0515006e06d8173003638a436a96b4805f0054282802f003a028c054801703123052054d349027613ec04f85b5281a102c21b83bd263e0fba051d5c3002e13f204fc13b280d00be28280db02e600bc9b34091808a01e4397890b175a030c3308091004a01060208a09016627fa048c079002a000c048906d01270afc049409b873a175c1144091802a000c34980a90016034c17782b706160afc2dc8d650a0a08a4056407b8bb205540bd934080f3011403c809112fa0a1439b800d016e242c48889090a2e14545d68d97107e030c165899b0136274c03d8a3a81372ca411f4079812200544be807900050246001807d802a01462ec897903be061c71c80511882097c3764079850a0034282802988fa1cac9b18ad50bb603540144045977e000e0018015003e000c0428661008a0a1439b890b12222eb45af8d97155e0664027800d0ea2145428b851113fe280416591a519ca2fa2027c0250bf1011600a8003009e1cbc4858b5f008a1d4415f81f100e70bc470280a30c8d011602782850e5e242c5d68199122a1eec484883f12222abc5b78003010a1a9c4e48a2526b647fc0738af520fe5b143e4817102de1fe40a884868007013c022897d11aa000c03980b7001a1cdc078890b122224245d68b5f1b2e2ca40cc810729a6266c1068ef305ce027a039c07309f101160228661009e0a1439b890b1222242448a8bad10a2365c3dd81990096274c5168a352d96094c7c68cdd01ce2e6c83f899a809720fc23b8b29002a0a448a585651c7a2e2c17383590196295c42a83d50096145405f4045809e1cbc48589111212244c48a8b9f175a2cd45af8d9717e22ca46ba87bb033202ec0bb84712ab20a1403c8587008a274c5168a352d963e348b181eb1b810116027872f12162cd45af9559175a066403e89cb23fe0114048407d8e5e242c59a8b5f2ab224245948475013622f403e40bb8e5e242c5d68199122a1eec4898d7512122ca45af8b9f09120a1403c8587017a28b451a96cb0b7e1d4405d800c817b013c397890b175a06645cf8b5f12122ca44898d75122a1eec14280790b0e24446cb80bd1396289435380c7008a0ae205ec04f0e5e2424594890b175a06645cf8b5f122635d448a87bb050a01e42c38bd30137) (ReplayFast.packedGroup 6 0x131434980811ad258bc8488096803b0e5c00e80050006078c1d886db0486083c6478003000200140f1873d041e090c36d802f0bca1ab42278c45036624bc3e48dcd1a36216c1919148803b000c12181e307621b6c017833104d6094c70b8003000a09ac1218c45126624d46ba87bb003a1d3477b402f800a000c0f181c302c21a9c2df8bd3010a00bc10a8031007609ac12988cf04660a0401b8043028e00f42158073057e34546fb83e708a900f6002800303c616fc14082530d4e00dc0218149058a00447018d1506861b741fb4031800600140e1820f00622f7201dc0050006058496c8289005e073410a81e303861a9c01e825502d20dfc5e288d104ee2d7c1788033948610aa017c003000a00040b0808503c6070c2df86a7005e09ac1298477050200ec10785110e9e065c4908923124e37446e68b211a3633943dd803315f6064201dc003000a00bc1358281007601142c3825303720e5c0f181c30b7e1a9c0b08489098a012c215801f05e2013c4908923124e374468d8d970f7617b48d28dc120fe0ff4526404f800600140e186a70ea21d3c15f85051c0a0902025c0050d4e1e4c0088923067e365c40083c8808b0004001800504a6058404281e303862f4c3538243016a142c11781971246249c6cb87bb19ba31546e086d10dba11641d28d61054e0b8421582c5062d00be002800302c202140f181c30b7e1a9c23b802f041e1444317874f1a06248449183491ba22c8468d8ce515c22bec09783f6805f00140018161005e035c04284770512078c0e185bf0d4e131402b90910482025c0af8505286656ac897874f1cfe0afc21580711242248c12d8d15063a346c6cb80ae805f00140018161010a070c121850b005e08ba01fce87048500d68509259014a12e2017c9251aea0072016c91b124a2ca46ba80050006083c121851b0762113c180808e805311f4026840126c600a456a85db0a6a14e406a854f00c10076001844f05ed005669f820e80230014a768a42800f000c00283b1000e00448b94005826e000e0028015003e00140018015003a0bc437a888f014d009604282250a02009200ec015000a007c00e8005010a000c00a82250a02009e01286b92362511c62583c514c9009611282f10ba6016ca3d401d800a005400f8005000600542e9801d0042008e1788e0512f100868d882d300bd007600280150006174c05a800d85e221cc6b08979268e04441854005803a00140068133024204f400181e5022e014c39a890b1222242448a8b351b2e2dbc594883f0f764f441298021027207446588d9d1672179c4ce8033133500860f280530c2a0054148800f006a42fc1cb8066803b0014094800d0266048400185e5002a0a441428a471216244448488dd1b2e2abc5948475039e07f40de82e1003a04e40d381a30b8e2ce421889bb102e21548448f1f0ce60884192802518b10076090801502ce445c027400d800a000c0068883023a04842f281e5046a01f408b8053027200dc39c89111212365c5b78b29004e2e943fa81d1038a2ce464b812b02a100360028129024205ac0068005050a000c00e8257266e056a00ec0050046003600281cf0242000c00a8a4712122ca485f87710082059a002c2850e6e242c5af8005003a00340168a3b1bb62822006c01d0e6e000c006800112222dbc2f2888303ca03fc01689d313f2094c57b80e723fe00dc0d0812b0f921fe40a8401d800a1cdc00089111b2e242c5af801d147600845048db91b46500c17588db005d00860018235001900760068005000608d409d80150ba233fc2dc815d030e4d0c0a281d91f6e190c0a0801d06aa005c2d885b5281a4d24263401d80060034002873712122ca411a8cff08de00044858b5f2552368c17e8a1d1716009c01740058e6e000c0068001121621445af8b35002a0a44330803f003a11dc07f807d1412144488f837d223a3f7c165869304220cfc4cb802110f22e74608812300090076001801d001900fe001800d003a00b639b800112122ca407f91ff047d007600a800f99fe16e40c395fc801b1cdc4888d9712162d7c59a800d16ea003caac8471003a0ab4a0180db21920e5c84688db0b0e47dc062401d8e6e242c59a8b7512122ca45af8ef321f21bf2007c00d0e6e242c59a8b750912242441f89111b2e21445af80150522198400e8a3501b636e46d1835f23fe265c4cd8b9d1822003c2888af51fbe052c8ec400f8006005407491b1288e274c02382ed05de003c26b8b9b0d2600fa00ec00d0e6e242c4848b5f003a2ca46d190f927aa4f448ff89b4803b1cdc4858b3516ea24245948911155e365c5af8da308ea0d7c0e586db165e36dc4cb899b150a1ffc4ce8135013a30c2006c7371222365c48588dd16be000c01680b1003a25bc51a82ad2806036c51d90c9001a0dcc38b8e7304ae47dc28b821a803b00b4058873712122ca4001903d09ce155485f847d003a14b412b84fd09f6503404f402d8e6e242441f8911155e000c00a802d01b625bc51a8a0900822bd48ff80ff01ce265c4cd87c90f422e6c0b8806c805b000c00a86610e6e24543dd89131aea2424594890b10a22d7c5cf80451402253c597802d00960b844fe804f81d2011e8d882b7056a0334abc40458006198439b89091652242c4288b5f173e0054022895f00964f448ff804126fa)) (q (ReplayFast.packedGroup 6 0x1c00080150042003c10785110012004c67f850108ee0ec42b2829100160854565801705960b3400c83f313361ebc1ac87f1011224b200cc0070006085400a801319fe00741358019176e10e2010c0070006001410783b1001e15942ec880b101218f41d44019865e0daa00bc00700060014007820f0a2211dc1d885650bb2447c10b8bce8017001c004800b0026190c43c856b06ca0d6c17791b1019d005600380510011003e0038013001e002600380170026005402486f5010a176439580090a020c9c49f8f9b0c6e029c13895728013000c0038005001210ac162801d04d617644bc8dcb05c225945924017800e004c00a80490dea176424086590d1641047aa86290bfa505cb174009800e002400ac0050006005c215801502760ec417282c5003200741358b251702211200cc003000a001c1d880130bb2013454c80630b721a4c850815d030e384429981450aaa006433f8038802b000c00280070762004c441801501b1005e001800508560b140478003000e00141218017042a116c1d8804d0a16156c7504017800a000c003801311060b140474013802e004c17880208027001c00b80210dea17640094021800a000c006842b002e1db40e186a7003a09ac3308793058a380c49189271b2e1eec6e084290502055c5a34017800a000c010801d002e06ec10a81c3004631bc1074023800e36a454c40218006008c012802706da001c37b83e915a2008200bc00300020014015820f002e0ec433d81c2805700040028003000e005c016839700460ec40e1801d04d617642448565134e00aa016c003000a000401183b103861a9c2ad8267125a00b420a820e805b001c00183b10ab61764015cbe512f1005e0118025004e000c00382ed06da005c1c586f708c6098a013c003000e001400e826b04a6070c01386d11fd226e415f81a4804f001c023852f0bb237c474781dd049d00960028003004a083c0e186a7048600b466d4025800e00a4011c005000610ac1d881c3003a09ac17282c508f1008600385d901060e9a00ecbbf000d003630a8007805e00740038025003e00340198026801b00bc0038025003e174c0068023004202d2012c0050006001c042801d042a078c2158025041e489c4908d1b0056399c119402b800a000c2158007010a00941079227124220346e68511003a085401785d3195a3f7c04c833f28aa09ac0f68253157a183a012c0050006007410a802f03c6009411982190061009600180050856078c00e8215005e174c4bc80e302ba09ac0f6837f0c1a183c349833f1f463c8c43440078006001400081e3005e0ec436d8007041e1cf40128291005602041198195006a09ac1448163288e46cc15f83f30ea2054c1ee891b1a362ca43f48773026207ca01ac005000600ac0408007041e078c1d886db008500ae001802b04860094003820f0762007410a802f03c600cc2388f5d15be00ec2dc8555214214cc02e403382ba4b2c14b8c408057000c0f183b1003a3a1c10a4025800a000400183b103c6007410a80070e7a083c36d842b03620b1417287610a461494497892d132e2c8468d88352a160dfc2b48d850c421e8411182a4800f001400181e30762007410a800708560094119802b0063233c135402b800a000c01781e3003a08541d88007085600941198ac104861b6c144816328aa511cad581f9236635dc92c83d90b3e110c20b84110aaa027c24e40258006007410a802f03c63a1c1218f5d0081001e002800303c60ec436d802f058a0b943b08007126a1eec0128b2504d60a2483785d30512015424191c2804b000c1d881e3003a00fc10a401d800a000c017801d010a00ac1078511004a1d3c4918d97006210ac00f82f10ba612841358cdd0da208ea018c003000a0074042802b041e1444012874f1246365c4908dcd005e078c01882330eae09aca2a8099223900c600280030062161c00e80850056083c28880250e9e248c6cb89211b9a0e5c01781e30ba612841358cdd1b82315436e90db1a8900c6001802b041e000c0028243089e5a6a012c005000600ac00e802f0d2602040188025085500c60028003000200c42c3802f0102174c250826b04a6078c00e86ad0d5e1a5c34980850056083c1cb92271242248c48d8d1b1b2e20c4019871d00d600d47fa8a74806b001428892dd20b610b445383d48067001400086d10dba1b7c34483cb051a4b72018c003000a0204349802b041e00740178243089e0094b4d842a80570014001801d005e078c198836704d6094c1408031006e131401a802b11e22d7c00f8032806b2d04b1780351ad100de0028003010a090c05a850b023e00dc215801f0ba6003201bc005058a25346aa4031800600143498105010100760028003005e078c1d886db003a00c4107803722e610ac01e826b0087094c66e88f111de2d7c59480050002000c0f1835f0e7a42f4166899b047100f60018005041e0a240b19455288e030432891af2366026460682bf0ba634646708c95010d00de0018005000200c4107801d0b0e078c1d886db072e00bc34980810d5e174c250826b04a611c401b803b0a22159485f8bcf114224b449882cd10a2365c26f842303a500ee00180e909ae0db402340378006001412983b108560b141728e928063000c00e81e3076200bc113825704d63a6c001800506ce) (q (ReplayFast.packedGroup 4 0xb146e08ef707fa1172000c0130012007c002800b001e000c00a80090856005c1dd82150002070c1628793002204244918343038e238432040178026002400f800b000a000c0098007000210ac701852904d50006002800b001e002400180150776070c000821508ee005c4908dd1105a36cc64e812f0686003c00186d904b9005e00280090026000c0e187930409000600980070006003c00580050002070c00b89211ba2327449387bb1246365c36c86d70a5209ac140806f04a637044cf907f07fa266a00bc003001200040028015001e1b6436b81c318524f8428b82cb01c9005604280138012001c001800b002a004c0f2853e802b00240038003000a0004007800b0026079413585d1076233b467f85b902ba061c0a281bf04a633746fb854b11e20b2c1668b5f11ba0f4c6b94013800e004c5df800900060014000800f03860ec4676826b04a65ad45da89b911e20b9c16582cd11ba2dfc4d840138012001c001800f000a00041dd81c300260ec46768029041e00741358253176a01dc4dc854b05ce0b2c166856917d1004e004800b000a000c21583b119da45ca007c009000608ca005c009000a000c0404009800e002c00d80088017000c002800f08ee0ec42b2800900260054107800b0d261ae4341821f236243ca005c003000a) (ReplayFast.packedGroup 3 0x24009801f001600140038003001a10ac00081e51c0609aa006c0030856003c003800b000a000c00680110002079413586d90dae085452182531242203414084028023001400780150016000c003801300120004441820f0a2235cc4918d970022005c67f850119ba09ac1fc87c502fe23ac1ad8094802f000c215800b000a001c00a800300220004441820f0a22174425088b304d5004600a8013000e000444186430ba21b4431b8389002233fc1788501012a02ac25e82bc8023000c2158015001a001c001800f000a002c00086d1245a1b6436b8883041e14446b989270f76248c6cb8473072e02343ed888719ea))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2477948 : (runProg 6 (evenMask 217) (s2477948,get4 s2477948 0) p2477948).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H3_R1.H3 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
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
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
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
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z535 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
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
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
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
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1442 := (m.upC 28 0 [30, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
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
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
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
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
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
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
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
  have Z2574 := (m.upC 49 1 [48, 53, 17] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2687 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2688 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2689 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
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
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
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
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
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
  intro h11 h12 h32 h43 h44 h52 h56 h58 h59 h61 h64 h90 h91 h122 h123 h125
  have u11 := posOk (f:=f) (i:=11) ((cell (p:=z) (x:=10) (s:=0) (by decide) (by decide)).mpr h11)
  have u12 := posOk (f:=f) (i:=12) ((cell (p:=z) (x:=11) (s:=0) (by decide) (by decide)).mpr h12)
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u75 := (R u11 Z474 11)
  have u9 := (R u43 (R u12 (R u11 Z478 11) 12) 43)
  have u15 := (R u43 (R u12 (R u11 Z481 11) 12) 43)
  have u27 := (R u43 (R u12 (R u11 Z484 11) 12) 43)
  have u76 := (R u12 Z527 12)
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u107 := (R u43 Z2170 43)
  have u120 := (R u56 Z2859 56)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u3 := (R u11 (R u7 (R u1 Z99 1) 7) 11)
  have u89 := (R u121 (R u91 (R u90 Z1246 90) 91) 121)
  have good : Claims4 f s2477948 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3500,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z1079,Z4117,Z1079,Z1079⟩,(R u6 Z1921 6),Z2577⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3689,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u32 (R u12 Z1392 12) 32),(R u121 Z2100 121),Z2738⟩,⟨⟨(R u70 Z676 70),Z3837,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u32 Z1590 32),(R Z2327 u125 125),Z2850⟩,⟨⟨(R u91 Z933 91),Z3964,(R u91 Z933 91),(R u91 Z933 91)⟩,(R u43 Z1760 43),Z2432,Z3247⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3531,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u7 Z1120 7),Z4145,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1958,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨Z454,Z3735,Z454,Z454⟩,Z1442,Z2148,Z2760⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,(R u1 Z1647 1),Z2345,(R u57 Z2926 57)⟩,⟨⟨(R Z976 u52 52),Z3998,(R Z976 u52 52),(R Z976 u52 52)⟩,(R (R Z1820 u44 44) u52 52),Z2467,Z3318⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3611,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u71 Z1156 71),Z4167,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u71 Z1999 71),Z2675⟩,⟨⟨(R (R (R Z602 u5 5) u9 9) u15 15),Z3764,(R (R (R Z602 u5 5) u9 9) u15 15),(R (R (R Z602 u5 5) u9 9) u15 15)⟩,(R u32 Z1483 32),(R u43 (R u11 Z2188 11) 43),Z2796⟩,⟨⟨(R u65 Z834 65),Z3902,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1695,Z2367,Z3098⟩,⟨⟨Z1006,Z4036,Z1006,Z1006⟩,Z1847,(R u57 Z2493 57),Z3353⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3644,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u90 Z1307 90),Z2039,Z2700⟩,⟨⟨(R u6 Z638 6),Z3806,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1534,(R Z2299 u61 61),(R u56 Z2814 56)⟩,⟨⟨Z884,Z3928,Z884,Z884⟩,Z1727,Z2390,Z3204⟩,⟨⟨(R Z1051 u69 69),Z4085,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1884,(R u121 Z2532 121),Z3432⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3508,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u70 Z1093 70),Z4122,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1926,Z2586⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3707,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u91 (R u90 Z1403 90) 91),Z2117,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z714 71),Z3858,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1598 32),Z2331,(R Z2856 u120 120)⟩,⟨⟨(R u91 Z942 91),Z3974,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1775,Z2437,(R (R Z3260 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3553,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u7 Z1129 7),Z4150,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u7 Z1968 7),Z2624⟩,⟨⟨(R u12 (R u11 Z528 11) 12),Z3746,(R u12 (R u11 Z528 11) 12),(R u12 (R u11 Z528 11) 12)⟩,(R Z1452 u61 61),Z2156,(R u56 Z2765 56)⟩,⟨⟨Z792,Z3880,Z792,Z792⟩,Z1661,Z2352,(R u121 Z2942 121)⟩,⟨⟨Z986,Z4002,Z986,Z986⟩,(R (R Z1824 u44 44) u52 52),Z2475,Z3323⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3616,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u56 Z1170 56),(R u71 Z2004 71),Z2682⟩,⟨⟨Z612,Z3780,Z612,Z612⟩,Z1491,Z2263,(R Z2802 u120 120)⟩,⟨⟨Z849,Z3912,Z849,Z849⟩,Z1701,Z2372,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z1025 u5 5),Z4041,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1851,(R u57 Z2502 57),Z3375⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),Z3653,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u15 15)⟩,(R (R u90 (R Z1318 u89 89) 90) u122 122),(R Z2061 u120 120),(R Z2721 u61 61)⟩,⟨⟨(R u6 Z647 6),Z3820,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1549,Z2304,Z2819⟩,⟨⟨Z898,Z3934,Z898,Z898⟩,Z1736,(R u43 Z2399 43),(R Z3208 u125 125)⟩,⟨⟨(R Z1056 u69 69),Z4102,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1892,Z2551,Z3437⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3514,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u70 Z1100 70),Z4135,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u70 Z1941 70),(R Z2592 u122 122)⟩,⟨⟨(R u65 Z399 65),Z3713,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1428,(R (R Z2138 u44 44) u58 58),(R Z2752 u125 125)⟩,⟨⟨(R u71 Z727 71),Z3862,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u32 Z1608 32),Z2335,(R u56 Z2869 56)⟩,⟨⟨Z953,Z3982,Z953,Z953⟩,(R Z1796 u107 107),(R Z2457 u44 44),Z3293⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3560,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u71 Z1142 71),Z4155,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u7 Z1976 7),Z2633⟩,⟨⟨(R u12 (R u11 Z533 11) 12),Z3756,(R u12 (R u11 Z533 11) 12),(R u12 (R u11 Z533 11) 12)⟩,Z1462,Z2165,Z2770⟩,⟨⟨(R u1 Z804 1),Z3884,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u65 Z1676 65),Z2358,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z995,Z4006,Z995,Z995⟩,Z1828,Z2482,Z3328⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3620,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u56 (R u32 Z1178 32) 56),(R u56 Z2017 56),Z2689⟩,⟨⟨Z619,Z3786,Z619,Z619⟩,(R u90 Z1512 90),(R (R Z2272 u76 76) u107 107),Z2806⟩,⟨⟨(R Z870 u26 26),Z3918,(R Z870 u26 26),(R Z870 u26 26)⟩,Z1710,Z2380,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z1034,Z4046,Z1034,Z1034⟩,Z1869,(R u121 Z2516 121),Z3382⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3660,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u91 Z1353 91),(R u57 (R u43 Z2067 43) 57),(R Z2725 u61 61)⟩,⟨⟨(R u6 Z653 6),Z3827,(R u6 Z653 6),(R u6 Z653 6)⟩,(R u91 Z1573 91),Z2311,Z2824⟩,⟨⟨Z911,Z3938,Z911,Z911⟩,Z1744,Z2412,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1065 6),Z4107,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R Z1904 u69 69),(R (R Z2565 u52 52) u58 58),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3521,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z1110,Z4140,Z1110,Z1110⟩,(R u70 Z1949 70),Z2613⟩,⟨⟨Z421,Z3721,Z421,Z421⟩,Z1433,(R (R Z2143 u44 44) u58 58),(R u56 Z2756 56)⟩,⟨⟨(R u32 (R u12 Z751 12) 32),Z3868,(R u32 (R u12 Z751 12) 32),(R u32 (R u12 Z751 12) 32)⟩,(R (R u32 Z1612 32) u64 64),Z2340,(R u56 (R Z2882 u52 52) 56)⟩,⟨⟨Z972,Z3992,Z972,Z972⟩,Z1800,(R (R Z2461 u44 44) u64 64),(R (R Z3314 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z164 u3 3),Z3599,(R Z164 u3 3),(R Z164 u3 3)⟩,⟨(R u71 Z1150 71),Z4160,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u71 Z1991 71),(R Z2642 u123 123)⟩,⟨⟨(R (R u12 Z553 12) u44 44),Z3760,(R (R u12 Z553 12) u44 44),(R (R u12 Z553 12) u44 44)⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2785⟩,⟨⟨(R u65 Z821 65),Z3898,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u65 Z1684 65),Z2362,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z1001,Z4012,Z1001,Z1001⟩,Z1839,Z2486,Z3337⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3633,(R u70 Z275 70),(R u70 Z275 70)⟩,(R (R Z1215 u96 96) u120 120),(R u56 Z2025 56),(R Z2696 u120 120)⟩,⟨⟨(R Z628 u69 69),Z3792,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1517,Z2278,(R u56 Z2810 56)⟩,⟨⟨(R u90 Z876 90),Z3924,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1721,Z2384,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z1041,Z4081,Z1041,Z1041⟩,(R Z1878 u5 5),(R u121 Z2525 121),Z3388⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3668,(R u71 Z312 71),(R u71 Z312 71)⟩,(R (R u91 (R (R Z1372 u75 75) u89 89) 91) u123 123),(R u57 (R u43 Z2078 43) 57),Z2730⟩,⟨⟨(R u70 Z667 70),Z3831,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u91 Z1579 91),Z2320,Z2845⟩,⟨⟨(R u91 Z926 91),Z3952,(R u91 Z926 91),(R u91 Z926 91)⟩,Z1749,Z2424,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R u6 Z1073 6),Z4112,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u6 Z1914 6),Z2570,Z3491⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3501,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u70 Z1086 70),Z4118,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u6 Z1923 6),Z2579⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3690,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u32 Z1393 32),(R u121 Z2107 121),Z2739⟩,⟨⟨(R u70 Z677 70),Z3839,(R u70 Z677 70),(R u70 Z677 70)⟩,(R u32 Z1592 32),(R Z2328 u125 125),(R Z2853 u120 120)⟩,⟨⟨(R u91 Z935 91),Z3966,(R u91 Z935 91),(R u91 Z935 91)⟩,(R u43 Z1763 43),(R Z2433 u107 107),Z3257⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3534,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u7 Z1122 7),Z4146,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u7 Z1962 7),(R Z2620 u59 59)⟩,⟨⟨(R u90 Z457 90),Z3737,(R u90 Z457 90),(R u90 Z457 90)⟩,Z1445,Z2150,Z2761⟩,⟨⟨(R (R Z786 u76 76) u96 96),Z3877,(R (R Z786 u76 76) u96 96),(R (R Z786 u76 76) u96 96)⟩,(R u1 Z1650 1),Z2346,(R u57 Z2927 57)⟩,⟨⟨(R Z977 u52 52),Z3999,(R Z977 u52 52),(R Z977 u52 52)⟩,(R Z1821 u44 44),Z2468,Z3319⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3613,(R u6 Z257 6),(R u6 Z257 6)⟩,Z1158,(R u71 Z2000 71),Z2676⟩,⟨⟨Z607,Z3775,Z607,Z607⟩,(R u32 Z1484 32),(R (R (R u43 Z2191 43) u44 44) u59 59),Z2797⟩,⟨⟨(R u65 Z837 65),Z3905,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1696,Z2368,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z1013,Z4037,Z1013,Z1013⟩,Z1848,(R u57 Z2496 57),Z3359⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3645,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u90 Z1309 90),Z2042,Z2701⟩,⟨⟨(R u6 Z641 6),Z3808,(R u6 Z641 6),(R u6 Z641 6)⟩,(R u32 Z1536 32),(R Z2301 u61 61),(R u56 Z2815 56)⟩,⟨⟨(R u90 Z886 90),Z3929,(R u90 Z886 90),(R u90 Z886 90)⟩,Z1730,(R u43 Z2393 43),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨(R Z1053 u69 69),Z4087,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1886,Z2537,Z3433⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3509,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u70 Z1095 70),Z4132,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u70 Z1935 70),(R Z2588 u122 122)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3708,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u91 (R u90 Z1405 90) 91),Z2122,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z720 71),Z3859,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1599 32),Z2332,(R Z2857 u120 120)⟩,⟨⟨Z947,Z3976,Z947,Z947⟩,Z1778,Z2439,(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3555,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u7 Z1130 7),Z4151,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u7 Z1971 7),Z2626⟩,⟨⟨(R u12 (R u11 Z529 11) 12),Z3749,(R u12 (R u11 Z529 11) 12),(R u12 (R u11 Z529 11) 12)⟩,(R Z1453 u61 61),Z2158,(R u56 Z2766 56)⟩,⟨⟨(R u1 Z795 1),Z3881,(R u1 Z795 1),(R u1 Z795 1)⟩,(R u65 Z1670 65),Z2353,(R (R (R (R u121 (R Z2945 u89 89) 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z992,Z4003,Z992,Z992⟩,(R (R Z1825 u44 44) u52 52),Z2478,Z3324⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3617,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u56 (R u32 Z1172 32) 56),Z2005,Z2683⟩,⟨⟨Z613,Z3782,Z613,Z613⟩,(R u32 Z1496 32),Z2266,(R Z2803 u120 120)⟩,⟨⟨Z852,Z3915,Z852,Z852⟩,Z1704,Z2374,Z3158⟩,⟨⟨(R Z1027 u5 5),Z4042,(R Z1027 u5 5),(R Z1027 u5 5)⟩,Z1852,(R u57 Z2503 57),Z3376⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3654,(R u71 Z301 71),(R u71 Z301 71)⟩,(R (R u90 (R Z1319 u89 89) 90) u122 122),(R Z2062 u120 120),(R Z2722 u61 61)⟩,⟨⟨(R u6 Z648 6),Z3823,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1560 u15 15) u27 27),Z2306,Z2820⟩,⟨⟨Z899,Z3935,Z899,Z899⟩,Z1741,(R Z2406 u15 15),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z1057,Z4104,Z1057,Z1057⟩,Z1895,Z2560,Z3439⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3515,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u70 Z1102 70),Z4137,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u70 Z1944 70),(R Z2593 u122 122)⟩,⟨⟨(R u65 Z403 65),Z3716,(R u65 Z403 65),(R u65 Z403 65)⟩,Z1429,(R (R Z2140 u44 44) u58 58),Z2753⟩,⟨⟨(R u71 Z732 71),Z3863,(R u71 Z732 71),(R u71 Z732 71)⟩,(R (R u32 Z1609 32) u64 64),Z2336,(R u56 Z2875 56)⟩,⟨⟨Z954,Z3987,Z954,Z954⟩,(R Z1797 u107 107),(R (R Z2458 u44 44) u64 64),Z3296⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3589,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u71 Z1144 71),Z4156,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u7 Z1977 7),Z2636⟩,⟨⟨(R u12 (R u11 Z535 11) 12),Z3757,(R u12 (R u11 Z535 11) 12),(R u12 (R u11 Z535 11) 12)⟩,Z1468,(R Z2166 u122 122),Z2771⟩,⟨⟨(R u1 Z806 1),Z3885,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u65 Z1679 65),Z2359,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z998,Z4009,Z998,Z998⟩,Z1831,Z2483,Z3331⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3623,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u56 (R u32 Z1181 32) 56),(R u56 Z2019 56),Z2693⟩,⟨⟨Z622,Z3787,Z622,Z622⟩,(R u90 Z1513 90),(R (R Z2273 u76 76) u107 107),(R u56 Z2807 56)⟩,⟨⟨Z872,Z3921,Z872,Z872⟩,Z1715,Z2381,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z1035,Z4047,Z1035,Z1035⟩,(R Z1874 u5 5),(R u121 Z2519 121),Z3384⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3661,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u91 (R (R Z1369 u75 75) u89 89) 91),(R u57 Z2070 57),(R Z2726 u61 61)⟩,⟨⟨Z656,Z3828,Z656,Z656⟩,Z1575,Z2313,Z2832⟩,⟨⟨(R (R Z919 u3 3) u27 27),Z3941,(R (R Z919 u3 3) u27 27),(R (R Z919 u3 3) u27 27)⟩,Z1745,Z2416,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1067 6),Z4108,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1905,(R Z2566 u58 58),Z3458⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3522,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u7 Z1113 7),Z4141,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u70 Z1950 70),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u12 Z434 12),Z3722,(R u12 Z434 12),(R u12 Z434 12)⟩,Z1434,Z2144,(R u56 Z2757 56)⟩,⟨⟨(R u12 Z752 12),Z3873,(R u12 Z752 12),(R u12 Z752 12)⟩,(R (R u32 Z1613 32) u64 64),Z2341,(R (R u56 Z2883 56) u64 64)⟩,⟨⟨(R Z973 u52 52),Z3993,(R Z973 u52 52),(R Z973 u52 52)⟩,Z1803,Z2462,(R (R Z3315 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z188 u76 76),Z3602,(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u71 Z1152 71),Z4161,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u71 Z1993 71),(R Z2644 u123 123)⟩,⟨⟨Z580,Z3761,Z580,Z580⟩,(R (R Z1479 u89 89) u125 125),(R u43 Z2181 43),Z2786⟩,⟨⟨(R u65 Z824 65),Z3899,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u65 Z1685 65),Z2363,Z3095⟩,⟨⟨Z1002,Z4013,Z1002,Z1002⟩,Z1840,Z2487,Z3339⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3635,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1234 57),(R u56 Z2028 56),Z2697⟩,⟨⟨(R Z631 u69 69),Z3801,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u90 Z1525 90),Z2280,(R u56 Z2811 56)⟩,⟨⟨Z878,Z3925,Z878,Z878⟩,Z1722,Z2385,Z3198⟩,⟨⟨Z1043,Z4082,Z1043,Z1043⟩,Z1880,(R u121 Z2528 121),Z3390⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3670,(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R u91 (R Z1373 u75 75) 91) u123 123),(R u57 Z2081 57),Z2732⟩,⟨⟨(R u70 Z668 70),Z3832,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1584 u96 96),(R Z2323 u125 125),Z2846⟩,⟨⟨Z928,Z3956,Z928,Z928⟩,(R u43 Z1751 43),(R Z2429 u107 107),(R (R Z3237 u59 59) u61 61)⟩,⟨⟨(R u6 Z1074 6),Z4114,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u6 Z1915 6),Z2571,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3505,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u70 Z1089 70),Z4120,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u6 Z1924 6),Z2580⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3691,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u32 (R u12 Z1394 12) 32),(R u121 Z2109 121),Z2742⟩,⟨⟨(R u70 Z679 70),Z3840,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1593 32),Z2329,(R Z2854 u120 120)⟩,⟨⟨Z937,Z3968,Z937,Z937⟩,(R Z1769 u3 3),(R Z2434 u107 107),(R (R Z3258 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3539,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u7 Z1124 7),Z4147,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u7 Z1965 7),Z2621⟩,⟨⟨(R u90 Z466 90),Z3742,(R u90 Z466 90),(R u90 Z466 90)⟩,(R Z1450 u61 61),Z2152,Z2762⟩,⟨⟨(R (R Z790 u76 76) u96 96),Z3878,(R (R Z790 u76 76) u96 96),(R (R Z790 u76 76) u96 96)⟩,(R u1 Z1653 1),Z2348,(R u57 Z2928 57)⟩,⟨⟨Z981,Z4000,Z981,Z981⟩,(R Z1822 u52 52),Z2469,Z3320⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3614,(R u6 Z258 6),(R u6 Z258 6)⟩,Z1163,(R u71 Z2002 71),Z2677⟩,⟨⟨Z609,Z3776,Z609,Z609⟩,(R u32 Z1485 32),Z2260,(R Z2800 u120 120)⟩,⟨⟨(R Z840 u89 89),Z3906,(R Z840 u89 89),(R Z840 u89 89)⟩,Z1698,Z2369,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z1019,Z4039,Z1019,Z1019⟩,Z1849,(R u57 Z2497 57),Z3372⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3651,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u90 Z1312 90),Z2048,Z2703⟩,⟨⟨(R u6 Z642 6),Z3816,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u32 Z1538 32),(R Z2302 u61 61),Z2817⟩,⟨⟨(R u90 Z889 90),Z3930,(R u90 Z889 90),(R u90 Z889 90)⟩,Z1731,(R u43 Z2394 43),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z1054 u69 69),Z4088,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1889,Z2541,Z3434⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3510,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u70 Z1097 70),Z4133,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u70 Z1938 70),(R Z2589 u122 122)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3710,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u91 Z1410 91),Z2126,(R Z2750 u125 125)⟩,⟨⟨(R u71 Z721 71),Z3860,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1601 32),Z2333,(R u56 Z2862 56)⟩,⟨⟨Z951,Z3978,Z951,Z951⟩,Z1784,Z2450,(R (R Z3263 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3557,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z1132,Z4152,Z1132,Z1132⟩,(R u7 Z1973 7),Z2627⟩,⟨⟨(R u12 (R u11 Z530 11) 12),Z3750,(R u12 (R u11 Z530 11) 12),(R u12 (R u11 Z530 11) 12)⟩,Z1456,Z2161,(R u56 Z2767 56)⟩,⟨⟨(R u1 Z798 1),Z3882,(R u1 Z798 1),(R u1 Z798 1)⟩,(R u65 Z1673 65),Z2356,Z3052⟩,⟨⟨Z993,Z4004,Z993,Z993⟩,Z1826,Z2480,Z3325⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3618,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u32 Z1174 32),Z2011,Z2687⟩,⟨⟨Z616,Z3783,Z616,Z616⟩,(R u32 Z1497 32),(R Z2270 u107 107),Z2804⟩,⟨⟨Z858,Z3916,Z858,Z858⟩,Z1705,Z2377,Z3178⟩,⟨⟨(R Z1029 u5 5),Z4043,(R Z1029 u5 5),(R Z1029 u5 5)⟩,Z1860,(R u57 Z2505 57),Z3378⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3656,(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R u90 (R Z1320 u89 89) 90) u122 122),(R Z2063 u120 120),Z2723⟩,⟨⟨(R u6 Z650 6),Z3825,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u91 Z1571 91),Z2307,Z2821⟩,⟨⟨Z902,Z3936,Z902,Z902⟩,Z1742,Z2410,Z3211⟩,⟨⟨(R u6 Z1060 6),Z4105,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R Z1900 u69 69),(R (R Z2562 u52 52) u58 58),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3517,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u70 Z1103 70),Z4138,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u70 Z1946 70),Z2594⟩,⟨⟨(R u65 Z412 65),Z3718,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1430,(R (R Z2141 u44 44) u58 58),(R u56 Z2754 56)⟩,⟨⟨(R Z735 u75 75),Z3864,(R Z735 u75 75),(R Z735 u75 75)⟩,(R (R u32 Z1610 32) u64 64),Z2337,(R (R u56 (R Z2880 u52 52) 56) u64 64)⟩,⟨⟨Z956,Z3988,Z956,Z956⟩,(R Z1798 u107 107),(R Z2459 u64 64),Z3302⟩⟩,⟨⟨⟨Z141,Z3591,Z141,Z141⟩,⟨(R u71 Z1146 71),Z4157,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u7 Z1978 7),Z2639⟩,⟨⟨(R u12 Z538 12),Z3758,(R u12 Z538 12),(R u12 Z538 12)⟩,(R (R Z1476 u89 89) u125 125),(R Z2167 u122 122),Z2778⟩,⟨⟨(R u1 Z808 1),Z3886,(R u1 Z808 1),(R u1 Z808 1)⟩,(R u65 Z1681 65),Z2360,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z999,Z4010,Z999,Z999⟩,Z1833,Z2484,Z3333⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3629,(R u70 Z273 70),(R u70 Z273 70)⟩,(R (R Z1213 u96 96) u120 120),Z2022,(R Z2694 u120 120)⟩,⟨⟨Z625,Z3789,Z625,Z625⟩,(R u90 Z1514 90),(R (R Z2274 u76 76) u107 107),(R u56 Z2808 56)⟩,⟨⟨(R u90 Z873 90),Z3922,(R u90 Z873 90),(R u90 Z873 90)⟩,Z1716,Z2382,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z1037,Z4078,Z1037,Z1037⟩,(R Z1875 u5 5),(R u121 Z2522 121),Z3385⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3663,(R u71 Z310 71),(R u71 Z310 71)⟩,(R (R u91 (R Z1370 u89 89) 91) u123 123),(R u57 Z2072 57),Z2727⟩,⟨⟨(R u70 Z661 70),Z3829,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1576,Z2315,Z2843⟩,⟨⟨(R (R Z924 u3 3) u27 27),Z3942,(R (R Z924 u3 3) u27 27),(R (R Z924 u3 3) u27 27)⟩,Z1746,Z2418,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨(R u6 Z1069 6),Z4110,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u6 Z1909 6),(R (R Z2567 u52 52) u58 58),Z3488⟩⟩⟩,⟨⟨⟨⟨Z35,Z3524,Z35,Z35⟩,⟨(R u7 Z1116 7),Z4142,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u70 Z1951 70),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R (R Z446 u9 9) u26 26),Z3724,(R (R Z446 u9 9) u26 26),(R (R Z446 u9 9) u26 26)⟩,Z1439,Z2145,Z2758⟩,⟨⟨(R u32 Z755 32),Z3874,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1640,Z2342,(R (R u56 (R Z2884 u52 52) 56) u64 64)⟩,⟨⟨(R Z974 u52 52),Z3994,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1806,Z2464,(R (R Z3316 u96 96) u120 120)⟩⟩,⟨⟨⟨(R Z189 u76 76),Z3606,(R Z189 u76 76),(R Z189 u76 76)⟩,⟨(R u71 Z1153 71),Z4165,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u71 Z1994 71),(R Z2645 u123 123)⟩,⟨⟨Z590,Z3762,Z590,Z590⟩,(R (R Z1480 u89 89) u125 125),(R u43 (R u11 Z2183 11) 43),Z2787⟩,⟨⟨(R u65 Z828 65),Z3900,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1687,Z2365,Z3096⟩,⟨⟨Z1003,Z4014,Z1003,Z1003⟩,Z1842,Z2488,Z3341⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3641,(R u70 Z278 70),(R u70 Z278 70)⟩,(R (R (R Z1237 u9 9) u26 26) u27 27),Z2033,(R Z2698 u120 120)⟩,⟨⟨Z633,Z3803,Z633,Z633⟩,(R u90 Z1526 90),Z2281,(R u56 Z2812 56)⟩,⟨⟨(R u90 Z880 90),Z3926,(R u90 Z880 90),(R u90 Z880 90)⟩,Z1724,(R u43 Z2387 43),Z3199⟩,⟨⟨Z1045,Z4083,Z1045,Z1045⟩,Z1881,(R u121 Z2529 121),Z3412⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3671,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R (R u91 (R (R Z1374 u75 75) u89 89) 91) u123 123),(R u121 Z2096 121),Z2733⟩,⟨⟨(R u70 Z670 70),Z3833,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u32 Z1588 32),(R Z2325 u125 125),Z2847⟩,⟨⟨(R u91 Z929 91),Z3958,(R u91 Z929 91),(R u91 Z929 91)⟩,Z1752,(R Z2430 u107 107),Z3245⟩,⟨⟨(R u6 Z1076 6),Z4115,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u6 Z1918 6),Z2573,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),Z3506,(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9),(R (R (R (R u1 Z18 1) u3 3) u5 5) u9 9)⟩,⟨(R u70 Z1091 70),Z4121,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u6 Z1925 6),Z2583⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3696,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u12 Z1395 12),(R Z2112 u107 107),Z2745⟩,⟨⟨Z682,Z3854,Z682,Z682⟩,(R u32 Z1595 32),Z2330,(R Z2855 u120 120)⟩,⟨⟨(R u91 Z939 91),Z3970,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1773,Z2435,(R (R Z3259 u123 123) u125 125)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3540,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u7 Z1127 7),Z4148,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u7 Z1967 7),Z2623⟩,⟨⟨(R Z469 u76 76),Z3743,(R Z469 u76 76),(R Z469 u76 76)⟩,(R Z1451 u61 61),Z2154,(R u56 Z2764 56)⟩,⟨⟨(R (R Z791 u76 76) u96 96),Z3879,(R (R Z791 u76 76) u96 96),(R (R Z791 u76 76) u96 96)⟩,(R u1 Z1659 1),Z2351,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z985,Z4001,Z985,Z985⟩,(R (R Z1823 u44 44) u52 52),Z2473,Z3321⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3615,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u32 Z1168 32),(R u71 Z2003 71),Z2681⟩,⟨⟨Z610,Z3778,Z610,Z610⟩,Z1490,Z2261,(R Z2801 u120 120)⟩,⟨⟨Z845,Z3911,Z845,Z845⟩,Z1699,Z2371,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨Z1022,Z4040,Z1022,Z1022⟩,Z1850,(R u57 Z2499 57),Z3373⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3652,(R u7 Z297 7),(R u7 Z297 7)⟩,(R (R u90 (R Z1317 u89 89) 90) u122 122),(R Z2060 u120 120),Z2712⟩,⟨⟨(R u6 Z644 6),Z3817,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1543 32),Z2303,Z2818⟩,⟨⟨Z894,Z3933,Z894,Z894⟩,Z1733,Z2396,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z1055 u69 69),Z4089,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1890,Z2547,Z3436⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3512,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u70 Z1099 70),Z4134,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u70 Z1940 70),(R Z2591 u122 122)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3712,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u90 Z1416 90),Z2135,(R Z2751 u125 125)⟩,⟨⟨(R u71 Z726 71),Z3861,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1604 32),Z2334,(R u56 Z2863 56)⟩,⟨⟨Z952,Z3981,Z952,Z952⟩,(R Z1794 u107 107),(R (R Z2456 u44 44) u64 64),Z3291⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3559,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u71 Z1139 71),Z4153,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u7 Z1974 7),Z2630⟩,⟨⟨(R u12 (R u11 Z532 11) 12),Z3752,(R u12 (R u11 Z532 11) 12),(R u12 (R u11 Z532 11) 12)⟩,Z1457,(R Z2164 u122 122),(R u56 Z2768 56)⟩,⟨⟨(R u1 Z800 1),Z3883,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u65 Z1675 65),Z2357,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z994,Z4005,Z994,Z994⟩,Z1827,Z2481,Z3327⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3619,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u56 Z1176 56),Z2016,Z2688⟩,⟨⟨Z618,Z3784,Z618,Z618⟩,(R Z1506 u26 26),(R (R Z2271 u76 76) u107 107),(R Z2805 u120 120)⟩,⟨⟨(R Z866 u26 26),Z3917,(R Z866 u26 26),(R Z866 u26 26)⟩,Z1707,Z2379,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z1032,Z4045,Z1032,Z1032⟩,Z1866,(R u57 Z2506 57),Z3380⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3658,(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R u90 Z1321 90) u122 122),Z2064,(R Z2724 u61 61)⟩,⟨⟨(R u6 Z651 6),Z3826,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u91 Z1572 91),Z2309,Z2823⟩,⟨⟨Z905,Z3937,Z905,Z905⟩,Z1743,Z2411,Z3231⟩,⟨⟨(R u6 Z1063 6),Z4106,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R Z1901 u69 69),(R (R Z2563 u52 52) u58 58),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3519,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1105,Z4139,Z1105,Z1105⟩,(R u70 Z1947 70),Z2606⟩,⟨⟨(R (R Z417 u75 75) u89 89),Z3719,(R (R Z417 u75 75) u89 89),(R (R Z417 u75 75) u89 89)⟩,Z1431,(R Z2142 u58 58),(R u56 Z2755 56)⟩,⟨⟨Z739,Z3866,Z739,Z739⟩,(R (R u32 Z1611 32) u64 64),Z2339,(R (R u56 (R Z2881 u52 52) 56) u64 64)⟩,⟨⟨Z963,Z3991,Z963,Z963⟩,Z1799,(R (R Z2460 u44 44) u64 64),(R (R Z3312 u96 96) u120 120)⟩⟩,⟨⟨⟨(R u12 Z161 12),Z3598,(R u12 Z161 12),(R u12 Z161 12)⟩,⟨(R u71 Z1148 71),Z4159,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u71 Z1988 71),(R Z2641 u123 123)⟩,⟨⟨(R u12 Z544 12),Z3759,(R u12 Z544 12),(R u12 Z544 12)⟩,(R (R Z1477 u89 89) u125 125),(R Z2168 u122 122),Z2784⟩,⟨⟨(R u1 Z809 1),Z3896,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u65 Z1682 65),Z2361,(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨Z1000,Z4011,Z1000,Z1000⟩,Z1837,Z2485,Z3335⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3632,(R u70 Z274 70),(R u70 Z274 70)⟩,(R (R Z1214 u96 96) u120 120),(R u56 Z2023 56),(R Z2695 u120 120)⟩,⟨⟨(R Z627 u69 69),Z3791,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1516,Z2276,(R u56 Z2809 56)⟩,⟨⟨Z875,Z3923,Z875,Z875⟩,Z1718,(R u43 Z2383 43),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z1039,Z4079,Z1039,Z1039⟩,(R Z1876 u5 5),(R u121 Z2523 121),Z3386⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3665,(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R u91 (R (R Z1371 u75 75) u89 89) 91) u123 123),(R u57 (R u43 Z2076 43) 57),Z2729⟩,⟨⟨(R u70 Z664 70),Z3830,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u91 Z1578 91),Z2317,Z2844⟩,⟨⟨Z925,Z3946,Z925,Z925⟩,(R u43 Z1748 43),Z2422,(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u6 Z1071 6),Z4111,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u6 Z1912 6),Z2568,Z3489⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3525,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u7 Z1118 7),Z4144,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1952,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨(R u90 Z453 90),Z3733,(R u90 Z453 90),(R u90 Z453 90)⟩,Z1440,Z2147,Z2759⟩,⟨⟨(R u32 (R u12 Z758 12) 32),Z3875,(R u32 (R u12 Z758 12) 32),(R u32 (R u12 Z758 12) 32)⟩,(R u1 Z1644 1),Z2343,(R (R u56 (R Z2885 u52 52) 56) u64 64)⟩,⟨⟨(R Z975 u52 52),Z3997,(R Z975 u52 52),(R Z975 u52 52)⟩,Z1812,Z2466,Z3317⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3610,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u71 Z1155 71),Z4166,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u71 Z1997 71),(R Z2646 u123 123)⟩,⟨⟨(R (R (R Z601 u5 5) u9 9) u15 15),Z3763,(R (R (R Z601 u5 5) u9 9) u15 15),(R (R (R Z601 u5 5) u9 9) u15 15)⟩,Z1481,(R u43 (R u11 Z2185 11) 43),Z2788⟩,⟨⟨(R u65 Z830 65),Z3901,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1693,Z2366,Z3097⟩,⟨⟨Z1004,Z4034,Z1004,Z1004⟩,Z1846,(R u57 Z2490 57),Z3351⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3642,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u90 Z1306 90),Z2038,(R Z2699 u120 120)⟩,⟨⟨(R u6 Z635 6),Z3805,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1531 u96 96),(R Z2297 u61 61),(R u56 Z2813 56)⟩,⟨⟨(R u90 Z882 90),Z3927,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1725,(R u43 Z2388 43),Z3200⟩,⟨⟨Z1048,Z4084,Z1048,Z1048⟩,Z1883,(R u121 Z2531 121),Z3415⟩⟩,⟨⟨⟨Z315,Z3675,Z315,Z315⟩,Z1375,(R u121 Z2098 121),Z2736⟩,⟨⟨(R u70 Z673 70),Z3835,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u32 Z1589 32),(R Z2326 u125 125),Z2849⟩,⟨⟨Z931,Z3962,Z931,Z931⟩,(R u43 Z1754 43),(R Z2431 u107 107),Z3246⟩,⟨⟨(R u6 Z1077 6),Z4116,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u6 Z1920 6),Z2574,Z3498⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2477948 ok2477948)
