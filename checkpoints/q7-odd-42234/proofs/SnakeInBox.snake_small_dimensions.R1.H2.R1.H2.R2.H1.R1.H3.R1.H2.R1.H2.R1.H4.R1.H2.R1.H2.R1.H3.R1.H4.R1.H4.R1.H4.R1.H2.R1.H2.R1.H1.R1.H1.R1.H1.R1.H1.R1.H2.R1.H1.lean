import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2437587 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139104127590605) (lf 286739) (lf 286739)) (node (lf 127005875298467) (lf 100066832859176) (lf 127005875298467) (lf 127005875298467)) (lf 35738356211743) (lf 972894631594852500)) (node (node (lf 99516339626131) (lf 141303419347177) (lf 99516339626131) (lf 99516339626131)) (node (lf 11611234469) (lf 123158724870216) (lf 11611234469) (lf 11611234469)) (lf 6644359235) (lf 105181121517887267174711324)) (node (node (lf 120409073901723) (lf 1157564759124345024) (lf 120409073901723) (lf 120409073901723)) (lf 3691405331) (lf 119311039013063) (lf 55531981545509)) (node (node (lf 1008911880453079196) (lf 3178809) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 4362543145) (lf 7449731143) (lf 128108608430249))) (node (node (node (lf 13423149193) (lf 69826572574799) (lf 13423149193) (lf 13423149193)) (node (lf 97318121824421) (lf 105565196386356) (lf 97318121824421) (lf 97318121824421)) (lf 106115691405487) (lf 123709622493385)) (node (node (lf 87421443301523) (lf 2023635) (lf 87421443301523) (lf 87421443301523)) (node (lf 7449468971) (lf 1785946) (lf 7449468971) (lf 7449468971)) (lf 55530505183301) (lf 140202833862815)) (node (node (lf 1286299) (lf 3260681) (lf 1286299) (lf 1286299)) (lf 30789882757156) (lf 8560226109437932765320) (lf 1892455)) (node (node (lf 12013854883) (lf 3162443) (lf 12013854883) (lf 12013854883)) (lf 833265998702641304) (lf 53331750412361) (lf 495455339820105770))) (node (node (node (lf 1204243) (lf 132507192058063) (lf 1204243) (lf 1204243)) (node (lf 8560081976655523119240) (lf 119858981978166) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 9371810785588751548590) (lf 423388948615282762)) (node (node (lf 119307280507029) (lf 69826438225983) (lf 119307280507029) (lf 119307280507029)) (node (lf 1450033) (lf 131956428636256) (lf 1450033) (lf 1450033)) (lf 954875284611965122) (lf 436900847076114464)) (node (node (lf 10805829783) (lf 3195157) (lf 10805829783) (lf 10805829783)) (lf 279253966913945622) (lf 120410416439491) (lf 135805189808295)) (node (node (lf 99517145063587) (lf 3318163) (lf 99517145063587) (lf 99517145063587)) (lf 105015911276699) (lf 132506252353741) (lf 68727060930667))) (node (node (node (lf 14161240211) (lf 1974385) (lf 14161240211) (lf 14161240211)) (node (lf 102816082649251) (lf 131953878499386) (lf 102816082649251) (lf 102816082649251)) (lf 141300197744825) (lf 68725987057755)) (node (node (lf 7969822190145161576584) (lf 1153061708850118878) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 132504104607919) (lf 139654083887216) (lf 132504104607919) (lf 132504104607919)) (lf 127007486173379) (lf 1153045214564843680)) (node (node (lf 53328528777241) (lf 3309861) (lf 53328528777241) (lf 53328528777241)) (lf 35737953558581) (lf 14027432139) (lf 57731273269289)) (node (node (lf 56628003282983) (lf 98966247473176) (lf 56628003282983) (lf 56628003282983)) (lf 16980123821) (lf 14698569923) (lf 110016824881924623630434348)))) (node (node (node (node (lf 1335443) (lf 8855504637150434525356) (lf 1335443) (lf 1335443)) (node (lf 1035927981128999074) (lf 116559507521576) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 34638576148527) (lf 118761551593620)) (node (node (lf 117108525703317) (lf 141303419314353) (lf 117108525703317) (lf 117108525703317)) (node (lf 1450157) (lf 131954818023496) (lf 1450157) (lf 1450157)) (lf 14161584323) (lf 69825498701915)) (node (node (lf 981886983952629915) (lf 3162371) (lf 981886983952629915) (lf 981886983952629915)) (lf 12282405043) (lf 119310502125705) (lf 468429893160960036)) (node (node (lf 2885984291) (lf 3211583) (lf 2885984291) (lf 2885984291)) (lf 106115288719541) (lf 14966989007) (lf 132506789159081))) (node (node (node (lf 147339658756124) (lf 61030076833839) (lf 147339658756124) (lf 147339658756124)) (node (lf 128104984289447) (lf 123157382692916) (lf 128104984289447) (lf 128104984289447)) (lf 106115691372703) (lf 123159866671304)) (node (node (lf 86871620378770) (lf 17114783975) (lf 86871620378770) (lf 86871620378770)) (node (lf 4058562945784431853606) (lf 1917034) (lf 4058562945784431853606) (lf 4058562945784431853606)) (lf 11953940561512800755778) (lf 1008928926708908190)) (node (node (lf 1302559) (lf 3195149) (lf 1302559) (lf 1302559)) (lf 30789882642452) (lf 1663051) (lf 495453140528414790)) (node (node (lf 29139809902627) (lf 3342667) (lf 29139809902627) (lf 29139809902627)) (lf 34638576115755) (lf 62127843418185) (lf 495454789460115498))) (node (node (node (lf 5570207763) (lf 140203773485287) (lf 5570207763) (lf 5570207763)) (node (lf 1400875) (lf 128655075131446) (lf 1400875) (lf 1400875)) (lf 9371806279240076607646) (lf 423388398255423514)) (node (node (lf 101715094462601) (lf 69826371108926) (lf 101715094462601) (lf 101715094462601)) (node (lf 35737416605737) (lf 128658162139236) (lf 35737416605737) (lf 35737416605737)) (lf 1026937276964864197) (lf 141302345490649)) (node (node (lf 12819095707) (lf 3227927) (lf 12819095707) (lf 12819095707)) (lf 135802505339063) (lf 981897982156300482) (lf 1108013067185733798)) (node (node (lf 125906229436579) (lf 3195245) (lf 125906229436579) (lf 125906229436579)) (lf 12953542837) (lf 1080987069898670284) (lf 59930565189709))) (node (node (node (lf 46730922074131) (lf 508967238281003088) (lf 46730922074131) (lf 46730922074131)) (node (lf 837765199746654370) (lf 116561118134336) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953460897) (lf 51133398294557)) (node (node (lf 50031738740763) (lf 1148553160883421374) (lf 50031738740763) (lf 50031738740763)) (lf 132504104607913) (lf 126457663250626) (lf 7181475939)) (node (node (lf 10625756950164884652056) (lf 3309863) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35737953558553) (lf 15906513101) (lf 7047258185)) (node (node (lf 56628540203047) (lf 109961363914776) (lf 56628540203047) (lf 56628540203047)) (lf 864793395117523100) (lf 51132995624981) (lf 132507057873101)))) (node (node (node (node (lf 1122313) (lf 1957999) (lf 1122313) (lf 1122313)) (node (lf 26940786663461) (lf 125355600674856) (lf 26940786663461) (lf 26940786663461)) (lf 69823216705567) (lf 53332287332377)) (node (node (lf 954848893111279762) (lf 8892402629997261095088) (lf 954848893111279762) (lf 954848893111279762)) (node (lf 1941677) (lf 119860995244116) (lf 1941677) (lf 1941677)) (lf 945866985711370435) (lf 69825364451407)) (node (node (lf 1946378261) (lf 3227907) (lf 1946378261) (lf 1946378261)) (lf 12550856883) (lf 114912455598217) (lf 130307766132901)) (node (node (lf 3422871587) (lf 3178821) (lf 3422871587) (lf 3422871587)) (lf 106115288719513) (lf 16040714443) (lf 1080992019110232232))) (node (node (node (lf 13691617436) (lf 69826438291503) (lf 13691617436) (lf 13691617436)) (node (lf 101716705222821) (lf 131953475846196) (lf 101716705222821) (lf 101716705222821)) (lf 105015911309487) (lf 1794139)) (node (node (lf 1253401) (lf 2072701) (lf 1253401) (lf 1253401)) (node (lf 16040468655) (lf 123159932829786) (lf 16040468655) (lf 16040468655)) (lf 125907571876035) (lf 1843297)) (node (node (lf 6375612447) (lf 3326221) (lf 6375612447) (lf 6375612447)) (lf 12416622757) (lf 12175256455500821782594) (lf 495452590436827174)) (node (node (lf 29140078370853) (lf 3342673) (lf 29140078370853) (lf 29140078370853)) (lf 34088820293658) (lf 12396716465226540220488) (lf 131407411765419))) (node (node (node (lf 10134659219) (lf 140203773485231) (lf 10134659219) (lf 10134659219)) (node (lf 10994520702001000833058) (lf 105565599039546) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 35738289111072) (lf 120410684874907)) (node (node (lf 119307817394325) (lf 141304358953151) (lf 119307817394325) (lf 119307817394325)) (node (lf 11215908654132681343016) (lf 128658296356966) (lf 11215908654132681343016) (lf 11215908654132681343016)) (lf 56630151012419) (lf 141302345490593)) (node (node (lf 14966841503) (lf 3244315) (lf 14966841503) (lf 14966841503)) (lf 135801968320663) (lf 5167996997) (lf 7047274597)) (node (node (lf 125906229502117) (lf 3162479) (lf 125906229502117) (lf 125906229502117)) (lf 12550840493) (lf 5704933443) (lf 68727060930661))) (node (node (node (lf 46731190542357) (lf 508966138500743216) (lf 46731190542357) (lf 46731190542357)) (node (lf 1417261) (lf 125357211287616) (lf 1417261) (lf 1417261)) (lf 9445602264933327044768) (lf 68725987057749)) (node (node (lf 87421711769747) (lf 141304358904033) (lf 87421711769747) (lf 87421711769747)) (lf 1080969475564863656) (lf 3837319128084159971396) (lf 6913024067)) (node (node (lf 123705863954585) (lf 3260715) (lf 123705863954585) (lf 123705863954585)) (lf 3825655833) (lf 5436465227) (lf 7584161833)) (node (node (lf 96218610196643) (lf 123155503644696) (lf 96218610196643) (lf 96218610196643)) (lf 1135009372759752860) (lf 414379549934632980) (lf 130307900350637)))) (node (node (node (node (lf 145140367032329) (lf 62129856929839) (lf 145140367032329) (lf 145140367032329)) (node (lf 3837174995301750325284) (lf 138549740404776) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 96114251527134608856825886) (lf 6510288969)) (node (node (lf 30238247673875) (lf 811091) (lf 30238247673875) (lf 30238247673875)) (node (lf 4228259887) (lf 128657088397396) (lf 4228259887) (lf 4228259887)) (lf 46734412128323) (lf 123710025195727)) (node (node (lf 6241361941) (lf 3350935) (lf 6241361941) (lf 6241361941)) (lf 12550824083) (lf 128107668971721) (lf 129757943210148)) (node (node (lf 11208532131) (lf 3162439) (lf 11208532131) (lf 11208532131)) (lf 101716973658265) (lf 8781650092566125297862) (lf 61030211084331))) (node (node (node (lf 1433759) (lf 140203907735787) (lf 1433759) (lf 1433759)) (node (lf 128105521225897) (lf 105565330604086) (lf 128105521225897) (lf 128105521225897)) (lf 140200551866527) (lf 51133398278219)) (node (node (lf 3246879176145877778452) (lf 8389492828) (lf 3246879176145877778452) (lf 3246879176145877778452)) (node (lf 12819226791) (lf 139652607492186) (lf 12819226791) (lf 12819226791)) (lf 117111747322053) (lf 53332689952801)) (node (node (lf 4228112407) (lf 3260687) (lf 4228112407) (lf 4228112407)) (lf 1499191) (lf 129206509478091) (lf 128108608413863)) (node (node (lf 10773132750418941878306) (lf 3342685) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 12819325099) (lf 132505178595529) (lf 129758144315562))) (node (node (node (lf 10403111059) (lf 9372026984762366017710) (lf 10403111059) (lf 10403111059)) (node (lf 129204361732267) (lf 123157785346106) (lf 129204361732267) (lf 129204361732267)) (lf 12953575601) (lf 120410617757850)) (node (node (lf 6789122479188201341064) (lf 140204310388959) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 97318524526761) (lf 131957099724906) (lf 97318524526761) (lf 97318524526761)) (lf 1468229558850871362) (lf 141302345375905)) (node (node (lf 35736342749209) (lf 3277089) (lf 35736342749209) (lf 35736342749209)) (lf 9076626847213796245654) (lf 7315529805) (lf 62129454243913)) (node (node (lf 1026919682631073957) (lf 3252619) (lf 1026919682631073957) (lf 1026919682631073957)) (lf 16980074653) (lf 12470404363979179180050) (lf 68727060930605))) (node (node (node (lf 10182981046451145187346) (lf 132507192107185) (lf 10182981046451145187346) (lf 10182981046451145187346)) (node (lf 3288703013) (lf 138551351017536) (lf 3288703013) (lf 3288703013)) (lf 5570601027) (lf 68725718556749)) (node (node (lf 120407060603027) (lf 141304224686273) (lf 120407060603027) (lf 120407060603027)) (lf 3557187619) (lf 114912455614661) (lf 106993846205060452603936802)) (node (node (lf 123708011454621) (lf 3244337) (lf 123708011454621) (lf 123708011454621)) (lf 31339638497305) (lf 5302214727) (lf 128108608659657)) (node (node (lf 127005338443943) (lf 131951596797976) (lf 127005338443943) (lf 127005338443943)) (lf 35738356244527) (lf 119311307530437) (lf 132507057823949))))) (node (node (node (node (node (lf 548883) (lf 139104127590573) (lf 548883) (lf 548883)) (node (lf 127005875364007) (lf 102265856147496) (lf 127005875364007) (lf 127005875364007)) (lf 69823350956087) (lf 118761551708308)) (node (node (lf 117108525670547) (lf 132507057856721) (lf 117108525670547) (lf 117108525670547)) (node (lf 1417387) (lf 125357748158536) (lf 1417387) (lf 1417387)) (lf 3615931174303144902723) (lf 105181121531399715324264476)) (node (node (lf 120409073868947) (lf 1157564759124213952) (lf 120409073868947) (lf 120409073868947)) (lf 3959840803) (lf 128107132035271) (lf 59930162274341)) (node (node (lf 1008911880453062808) (lf 3211577) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 4362543129) (lf 7449862223) (lf 132506789388489))) (node (node (node (lf 368669) (lf 69826572574767) (lf 368669) (lf 368669)) (node (lf 92919941079177) (lf 109963242962996) (lf 92919941079177) (lf 92919941079177)) (lf 106115691405471) (lf 123709622493337)) (node (node (lf 100615582834835) (lf 2023603) (lf 100615582834835) (lf 100615582834835)) (node (lf 4228243495) (lf 1835104) (lf 4228243495) (lf 4228243495)) (lf 55531042054213) (lf 140202699612367)) (node (node (lf 10805813397) (lf 3293449) (lf 10805813397) (lf 10805813397)) (lf 30789882757140) (lf 8560262138234951729288) (lf 61029808365607)) (node (node (lf 12013887651) (lf 3195211) (lf 12013887651) (lf 12013887651)) (lf 864792845495894168) (lf 62127843434569) (lf 4058770143806306730026))) (node (node (node (lf 1543675923) (lf 132507192058031) (lf 1543675923) (lf 1543675923)) (node (lf 8560118005452542083208) (lf 123157516910646) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 9371810785588751548574) (lf 423388948615282714)) (node (node (lf 88520954929289) (lf 8523726942) (lf 88520954929289) (lf 88520954929289)) (node (lf 35737416622121) (lf 138553498501216) (lf 35737416622121) (lf 35737416622121)) (lf 1026932878649893058) (lf 436900846807679008)) (node (node (lf 12819112095) (lf 3227925) (lf 12819112095) (lf 12819112095)) (lf 252231819058266134) (lf 129206509461699) (lf 1108016365787996358)) (node (node (lf 125905424130211) (lf 3342687) (lf 125905424130211) (lf 125905424130211)) (lf 105015911211163) (lf 132506252353737) (lf 62129722712141))) (node (node (node (lf 7748434236364146507923) (lf 62129856946257) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 129204361715875) (lf 138550948364346) (lf 129204361715875) (lf 129204361715875)) (lf 106115691323553) (lf 53332555816989)) (node (node (lf 7969822190145161560200) (lf 1153061708850118846) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 106114751766697) (lf 139654889193596) (lf 106114751766697) (lf 106114751766697)) (lf 113263121064130) (lf 9445746397715736690848)) (node (node (lf 53330676293661) (lf 3162407) (lf 53330676293661) (lf 53330676293661)) (lf 31339772813337) (lf 13758980293) (lf 7584161893)) (node (node (lf 56628540153895) (lf 100065759117336) (lf 56628540153895) (lf 56628540153895)) (lf 16980123805) (lf 14698569875) (lf 110016824868412175078228012)))) (node (node (node (node (lf 1597587) (lf 9298240007368015970476) (lf 1597587) (lf 1597587)) (node (lf 1035927981531660455) (lf 1376296) (lf 1035927981531660455) (lf 1035927981531660455)) (lf 34638576148511) (lf 1777753)) (node (node (lf 117110136316053) (lf 132506789224625) (lf 117110136316053) (lf 117110136316053)) (node (lf 15906250925) (lf 138551887888456) (lf 15906250925) (lf 15906250925)) (lf 13624729795) (lf 53332690034719)) (node (node (lf 981886983818403986) (lf 3187075) (lf 981886983818403986) (lf 981886983818403986)) (lf 12550840499) (lf 128106595147913) (lf 486444291670442020)) (node (node (lf 3422855203) (lf 3277119) (lf 3422855203) (lf 3422855203)) (lf 101717107974313) (lf 16040730831) (lf 1080992019110461640))) (node (node (node (lf 1417373) (lf 69826438324303) (lf 1417373) (lf 1417373)) (node (lf 101716168335497) (lf 125356405981236) (lf 101716168335497) (lf 101716168335497)) (lf 140200686117047) (lf 123159866671256)) (node (node (lf 100065759912082) (lf 17114783927) (lf 100065759912082) (lf 100065759912082)) (node (lf 11879702699) (lf 1966192) (lf 11879702699) (lf 11879702699)) (lf 11953940565911115702338) (lf 1144037465621479582)) (node (node (lf 2214846491) (lf 3244301) (lf 2214846491) (lf 2214846491)) (lf 12416622771) (lf 58829979623499) (lf 495453140528414758)) (node (node (lf 55528088969251) (lf 3178833) (lf 55528088969251) (lf 55528088969251)) (lf 32439015923739) (lf 62128917192781) (lf 131407546245323))) (node (node (node (lf 1812127763) (lf 131407411994831) (lf 1812127763) (lf 1812127763)) (node (lf 58827831877675) (lf 131953610063926) (lf 58827831877675) (lf 58827831877675)) (lf 1581121) (lf 122610245066955)) (node (node (lf 119307280507017) (lf 69826371108926) (lf 119307280507017) (lf 119307280507017)) (node (lf 62125695672361) (lf 131956697071716) (lf 62125695672361) (lf 62125695672361)) (lf 1630279) (lf 123710025179297)) (node (node (lf 14966579355) (lf 3277079) (lf 14966579355) (lf 14966579355)) (lf 101717107859607) (lf 1053955576194228418) (lf 1108016365720617126)) (node (node (lf 99517413531813) (lf 3244397) (lf 99517413531813) (lf 99517413531813)) (lf 12953542829) (lf 1080987069898670280) (lf 59930565189677))) (node (node (node (lf 46731190509587) (lf 508967238281003056) (lf 46731190509587) (lf 46731190509587)) (node (lf 1053937981860438178) (lf 1572928) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 17248559281) (lf 68725718605901)) (node (node (lf 50031738707987) (lf 141304359002353) (lf 50031738707987) (lf 50031738707987)) (lf 864788446912544936) (lf 1646665) (lf 6778806339)) (node (node (lf 10625756967207516225564) (lf 3162411) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 4362543159) (lf 15906480325) (lf 7047258153)) (node (node (lf 10846928735012546469922) (lf 116558433779736) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 1135012671697354924) (lf 46734814781461) (lf 132507057873069)))) (node (node (node (node (lf 40134926082057) (lf 62129856929895) (lf 40134926082057) (lf 40134926082057)) (node (lf 57727649128487) (lf 126455112319016) (lf 57727649128487) (lf 57727649128487)) (lf 69823216672815) (lf 5973385289)) (node (node (lf 954862087519248530) (lf 9445818464107209818288) (lf 954862087519248530) (lf 954862087519248530)) (node (lf 1433647) (lf 123159530176596) (lf 1433647) (lf 1433647)) (lf 1613893) (lf 69825364451359)) (node (node (lf 6241361947) (lf 3260675) (lf 6241361947) (lf 6241361947)) (lf 12282388643) (lf 128107668906181) (lf 128108474179749)) (node (node (lf 6644097059) (lf 3195205) (lf 6644097059) (lf 6644097059)) (lf 101717107875993) (lf 14966972615) (lf 1080992018976014504))) (node (node (node (lf 385055) (lf 110620845065368920025317422) (lf 385055) (lf 385055)) (node (lf 128104984289445) (lf 138550545711156) (lf 128104984289445) (lf 128104984289445)) (lf 105015911309471) (lf 52233044189267)) (node (node (lf 18143619768341) (lf 8389492828) (lf 18143619768341) (lf 18143619768341)) (node (lf 11745452199) (lf 128657491050586) (lf 11745452199) (lf 11745452199)) (lf 117111747289283) (lf 53332690051153)) (node (node (lf 2080595991) (lf 3162383) (lf 2080595991) (lf 2080595991)) (lf 12416622741) (lf 12175328513094859710530) (lf 135805726957799)) (node (node (lf 55528357437477) (lf 3277139) (lf 55528357437477) (lf 55528357437477)) (lf 34088820228122) (lf 12396716473473078771788) (lf 130857723322570))) (node (node (node (lf 10403094675) (lf 140203773452495) (lf 10403094675) (lf 10403094675)) (node (lf 10994736874783114616866) (lf 109963645616186) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 292768064398032928) (lf 122060489244874)) (node (node (lf 119307280490633) (lf 141304358887647) (lf 119307280490633) (lf 119307280490633)) (node (lf 11216124826914795126824) (lf 131956831289446) (lf 11216124826914795126824) (lf 11216124826914795126824)) (lf 1468216364308684866) (lf 141302345441489)) (node (node (lf 8191210140627843104918) (lf 3277083) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 7010591510958326464662) (lf 7315497035) (lf 57731273498697)) (node (node (lf 810742502202319010) (lf 3285391) (lf 810742502202319010) (lf 810742502202319010)) (lf 12550840477) (lf 5704933395) (lf 62129722662989))) (node (node (node (lf 46732801155093) (lf 132507192107241) (lf 46732801155093) (lf 46732801155093)) (node (lf 3288703019) (lf 126456722931776) (lf 3288703019) (lf 3288703019)) (lf 1597507) (lf 53332555767837)) (node (node (lf 102815008792731) (lf 141304358904001) (lf 102815008792731) (lf 102815008792731)) (lf 1466419) (lf 3837319124235667931144) (lf 6913024035)) (node (node (lf 123708011454623) (lf 3309867) (lf 123708011454623) (lf 123708011454623)) (lf 35737953542185) (lf 5436465223) (lf 62129453998121)) (node (node (lf 100616656707747) (lf 125354526933016) (lf 100616656707747) (lf 100616656707747)) (lf 1135012671294636188) (lf 396363501956268052) (lf 139104127639757)))) (node (node (node (node (lf 110512261243017) (lf 69826572574823) (lf 110512261243017) (lf 110512261243017)) (node (lf 3837174991453258285064) (lf 139649252048936) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 96114251527134608588390430) (lf 53332287234073)) (node (node (lf 30238650343447) (lf 811059) (lf 30238650343447) (lf 30238650343447)) (node (lf 7449485359) (lf 131955623329876) (lf 7449485359) (lf 7449485359)) (lf 55530505150531) (lf 140202833862875)) (node (node (lf 414348759850500116) (lf 3178761) (lf 414348759850500116) (lf 414348759850500116)) (lf 6863008549520194945170) (lf 128107668906121) (lf 127558718357668)) (node (node (lf 11476967587) (lf 3211591) (lf 11476967587) (lf 11476967587)) (lf 106115288604825) (lf 1712209) (lf 59930565173291))) (node (node (node (lf 1695903) (lf 132507192090831) (lf 1695903) (lf 1695903)) (node (lf 128104984289417) (lf 109963377180726) (lf 128104984289417) (lf 128104984289417)) (lf 140200551833775) (lf 51133398278171)) (node (node (lf 3246879176145877778440) (lf 17249050861) (lf 3246879176145877778440) (lf 3246879176145877778440)) (node (lf 16040452263) (lf 125359358771296) (lf 16040452263) (lf 16040452263)) (lf 125907840344261) (lf 53332555735073)) (node (node (lf 6375596055) (lf 3293455) (lf 6375596055) (lf 6375596055)) (lf 34638307680295) (lf 120410282221763) (lf 135805726941383)) (node (node (lf 10773348923201055662114) (lf 3162463) (lf 10773348923201055662114) (lf 10773348923201055662114)) (lf 12819325083) (lf 132506252353743) (lf 130857655943338))) (node (node (node (lf 12013723795) (lf 8855513644349823500462) (lf 12013723795) (lf 12013723795)) (node (lf 102815948431523) (lf 125356808634426) (lf 102815948431523) (lf 102815948431523)) (lf 12953575585) (lf 999919527894007962)) (node (node (lf 7969714099905612644488) (lf 140204310388927) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 132503030849709) (lf 138554169589866) (lf 132503030849709) (lf 132503030849709)) (lf 113812943986883) (lf 1153045214564909264)) (node (node (lf 53328528793625) (lf 3293473) (lf 53328528793625) (lf 53328528793625)) (lf 9076653869361651826838) (lf 6241755205) (lf 62129454243881)) (node (node (lf 1368103) (lf 3187075) (lf 1368103) (lf 1368103)) (lf 12953493677) (lf 14698586323) (lf 68726792429645))) (node (node (node (lf 86321931657363) (lf 141303419363561) (lf 86321931657363) (lf 86321931657363)) (node (lf 7315267629) (lf 139650862661696) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 68725718556701)) (node (node (lf 120409073885339) (lf 141304224555201) (lf 120409073885339) (lf 120409073885339)) (lf 3557187603) (lf 119310502125765) (lf 1876069)) (node (node (lf 123708011454617) (lf 3309873) (lf 123708011454617) (lf 123708011454617)) (lf 3825639465) (lf 6375989323) (lf 128108608659625)) (node (node (lf 127005875314855) (lf 138548666662936) (lf 127005875314855) (lf 127005875314855)) (lf 35738356244511) (lf 119311307530389) (lf 132507057823917))))) (node (node (node (node (node (lf 548899) (lf 9298240007368016167116) (lf 548899) (lf 548899)) (node (lf 819750800968704162) (lf 105564391079976) (lf 819750800968704162) (lf 819750800968704162)) (lf 69823350956079) (lf 972894631594852500)) (node (node (lf 117110136283283) (lf 141303419347121) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218155) (lf 126457259802696) (lf 15906218155) (lf 15906218155)) (lf 13356277955) (lf 1826911)) (node (node (lf 837756402579759250) (lf 1157564758318907584) (lf 837756402579759250) (lf 837756402579759250)) (lf 3959840787) (lf 114912455614601) (lf 486445941139456068)) (node (node (lf 1335331) (lf 3309881) (lf 1335331) (lf 1335331)) (lf 3825541145) (lf 14027448523) (lf 132506789388457))) (node (node (node (lf 630813) (lf 69826438324327) (lf 630813) (lf 630813)) (node (lf 128104447402149) (lf 116560312827956) (lf 128104447402149) (lf 128104447402149)) (lf 140200686117051) (lf 119311307448473)) (node (node (lf 100615985504407) (lf 1728691) (lf 100615985504407) (lf 100615985504407)) (node (lf 7449468967) (lf 1867876) (lf 7449468967) (lf 7449468967)) (lf 55531042086981) (lf 140202699612319)) (node (node (lf 1319069) (lf 3326217) (lf 1319069) (lf 1319069)) (lf 252230719546621972) (lf 8560262142083443769480) (lf 56631493189671)) (node (node (lf 801734203301724323) (lf 3244363) (lf 801734203301724323) (lf 801734203301724323)) (lf 864792845361676440) (lf 62128917192783) (lf 495455339819909162))) (node (node (node (lf 1812111379) (lf 140203907735759) (lf 1812111379) (lf 1812111379)) (node (lf 8560118009301034123400) (lf 125356540198966) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 9371810785588751483038) (lf 423388948615217178)) (node (node (lf 101715631349911) (lf 8523726910) (lf 101715631349911) (lf 101715631349911)) (node (lf 62125695688745) (lf 139653010145376) (lf 62125695688745) (lf 62125695688745)) (lf 1026937276696404162) (lf 436899747296051232)) (node (node (lf 14966595743) (lf 3277077) (lf 14966595743) (lf 14966595743)) (lf 279253416822489110) (lf 129207314800843) (lf 1108016365787996326)) (node (node (lf 99517413499043) (lf 3309923) (lf 99517413499043) (lf 99517413499043)) (lf 102816351084699) (lf 1008921229322191048) (lf 62129722712109))) (node (node (node (lf 1220629) (lf 62129856946225) (lf 1220629) (lf 1220629)) (node (lf 129205167055019) (lf 139650460008506) (lf 129205167055019) (lf 129205167055019)) (lf 141300197744801) (lf 51133398294605)) (node (node (lf 1269787) (lf 1153061708849987774) (lf 1269787) (lf 1269787)) (lf 132503030833321) (lf 126457260597442) (lf 1153045214162190496)) (node (node (lf 53330676293657) (lf 3211559) (lf 53330676293657) (lf 53330676293657)) (lf 3825655861) (lf 15906480331) (lf 62129454227529)) (node (node (lf 56628003266595) (lf 102264782405656) (lf 56628003266595) (lf 56628003266595)) (lf 16980025517) (lf 981901281160872082) (lf 132507057873125)))) (node (node (node (node (lf 1597603) (lf 9298226494919463764140) (lf 1597603) (lf 1597603)) (node (lf 1035927981531652258) (lf 119858042454056) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 69823216705591) (lf 53332287332425)) (node (node (lf 117110136348821) (lf 9445818464107210014928) (lf 117110136348821) (lf 117110136348821)) (node (lf 1417381) (lf 139651399532616) (lf 1417381) (lf 1417381)) (lf 14161600707) (lf 69825498701903)) (node (node (lf 1286173) (lf 3195139) (lf 1286173) (lf 1286173)) (lf 12148170915) (lf 119311039013061) (lf 486445941139210276)) (node (node (lf 6644080675) (lf 3309887) (lf 6644080675) (lf 6644080675)) (lf 101717107974297) (lf 13893198023) (lf 1080992019110461608))) (node (node (node (lf 1679517) (lf 69826438324271) (lf 1679517) (lf 1679517)) (node (lf 128105521160359) (lf 126455917625396) (lf 128105521160359) (lf 128105521160359)) (lf 140200686117039) (lf 119311240331416)) (node (node (lf 100066162573463) (lf 16577781943) (lf 100066162573463) (lf 100066162573463)) (node (lf 11879702695) (lf 2064508) (lf 11879702695) (lf 11879702695)) (lf 112713432342723) (lf 1144037465621381278)) (node (node (lf 2214846487) (lf 3260685) (lf 2214846487) (lf 2214846487)) (lf 12148170917) (lf 58829979639883) (lf 468430992672604198)) (node (node (lf 29140078338083) (lf 3211601) (lf 29140078338083) (lf 29140078338083)) (lf 279255615845777434) (lf 62128917192777) (lf 131407546245291))) (node (node (node (lf 3422740499) (lf 131407411994799) (lf 3422740499) (lf 3422740499)) (node (lf 58827831894059) (lf 138550679928886) (lf 58827831894059) (lf 58827831894059)) (lf 35738356162593) (lf 122610245066907)) (node (node (lf 119309428007063) (lf 141304358953199) (lf 119309428007063) (lf 119309428007063)) (node (lf 62126769446957) (lf 138553766936676) (lf 62126769446957) (lf 62126769446957)) (lf 56629748359235) (lf 141302345490641)) (node (node (lf 12819095703) (lf 3162395) (lf 12819095703) (lf 12819095703)) (lf 105015642841255) (lf 1053962173398212802) (lf 1908841)) (node (node (lf 125905692598437) (lf 3309933) (lf 125905692598437) (lf 125905692598437)) (lf 12953542813) (lf 1728595) (lf 68726792478797))) (node (node (node (lf 46732801122323) (lf 508967238280806448) (lf 46732801122323) (lf 46732801122323)) (node (lf 1053944579064430763) (lf 119859653066816) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 17248559265) (lf 68725718605853)) (node (node (lf 10404224882845128286226) (lf 141304359002337) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1080961229026328744) (lf 44535120453701) (lf 6778806307)) (node (node (lf 123705863954589) (lf 3195179) (lf 123705863954589) (lf 123705863954589)) (lf 31339772715033) (lf 1062963875027697860) (lf 57731139051561)) (node (node (lf 10847144907794660253730) (lf 1245208) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 1135012671697354908) (lf 51132995510293) (lf 139104127639781)))) (node (node (node (node (lf 145138219417609) (lf 69826572574827) (lf 145138219417609) (lf 145138219417609)) (node (lf 31339370061861) (lf 128654135607336) (lf 31339370061861) (lf 31339370061861)) (lf 69823216672799) (lf 48933972287513)) (node (node (lf 954862087519273109) (lf 9445818464106941382832) (lf 954862087519273109) (lf 954862087519273109)) (node (lf 3288719403) (lf 125358553464916) (lf 3288719403) (lf 3288719403)) (lf 46734143692867) (lf 12913153249393756454942)) (node (node (lf 2214830101) (lf 3293443) (lf 2214830101) (lf 2214830101)) (lf 12282388627) (lf 119310502109321) (lf 130307497435301)) (node (node (lf 6644129827) (lf 3227973) (lf 6644129827) (lf 6644129827)) (lf 106115288703145) (lf 16040714439) (lf 1925227))) (node (node (node (lf 647215) (lf 110621361574202983892762670) (lf 647215) (lf 647215)) (node (lf 128105521160357) (lf 139650057355316) (lf 128105521160357) (lf 128105521160357)) (lf 140200551866551) (lf 52233044189259)) (node (node (lf 18143619751945) (lf 1024108) (lf 18143619751945) (lf 18143619751945)) (node (lf 12819226795) (lf 131956025983066) (lf 12819226795) (lf 12819226795)) (lf 125907840311491) (lf 53332690051105)) (node (node (lf 4228112411) (lf 3211535) (lf 4228112411) (lf 4228112411)) (lf 12148056213) (lf 113813212455107) (lf 131407277777063)) (node (node (lf 55528894308389) (lf 3178845) (lf 55528894308389) (lf 55528894308389)) (lf 32438948806682) (lf 114912858317001) (lf 130857723322538))) (node (node (node (lf 12013707411) (lf 140203773452463) (lf 12013707411) (lf 12013707411)) (node (lf 10994736881380318609451) (lf 116560715481146) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 35737886392352) (lf 122060489244826)) (node (node (lf 119309428007061) (lf 141304358887615) (lf 119309428007061) (lf 119309428007061)) (node (lf 11216124835161333678124) (lf 138553901154406) (lf 11216124835161333678124) (lf 11216124835161333678124)) (lf 12027736546106405347394) (lf 123709622460577)) (node (node (lf 1318945) (lf 3178785) (lf 1318945) (lf 1318945)) (lf 9076653869361651925158) (lf 5436448837) (lf 57731273498665)) (node (node (lf 1026915284316102818) (lf 3309935) (lf 1026915284316102818) (lf 1026915284316102818)) (lf 16980074677) (lf 6107586627) (lf 62129722662957))) (node (node (node (lf 46732801187861) (lf 141303419363565) (lf 46732801187861) (lf 46732801187861)) (node (lf 3020251173) (lf 128655746220096) (lf 3020251173) (lf 3020251173)) (lf 4765294659) (lf 68725987057741)) (node (node (lf 120407194837147) (lf 141304358772929) (lf 120407194837147) (lf 120407194837147)) (lf 3691421747) (lf 3837319128084159971336) (lf 7181459523)) (node (node (lf 106113677893785) (lf 3178801) (lf 106113677893785) (lf 106113677893785)) (lf 35737953542169) (lf 6376005711) (lf 7047028777)) (node (node (lf 127004935774371) (lf 126454038577176) (lf 127004935774371) (lf 127004935774371)) (lf 1564735) (lf 414377900465750036) (lf 139104127639725)))) (node (node (node (node (lf 11275534473) (lf 62129856897103) (lf 11275534473) (lf 11275534473)) (node (lf 3837174995301750325256) (lf 100067638165556) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 96114251522628260181950494) (lf 6510288921)) (node (node (lf 1252017190694215698) (lf 679987) (lf 1252017190694215698) (lf 1252017190694215698)) (node (lf 3154468903) (lf 138552693194836) (lf 3154468903) (lf 3154468903)) (lf 55531042021443) (lf 123710025195679)) (node (node (lf 10805813403) (lf 3211529) (lf 10805813403) (lf 10805813403)) (lf 1482805) (lf 8560262142083443769540) (lf 129757741613220)) (node (node (lf 12013838499) (lf 3227975) (lf 12013838499) (lf 12013838499)) (lf 864792845495992488) (lf 53331750412365) (lf 61030076801067))) (node (node (node (lf 1695919) (lf 132507192090799) (lf 1695919) (lf 1695919)) (node (lf 6789194545579406164104) (lf 116560447045686) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 140200551833759) (lf 52232909905995)) (node (node (lf 3246879176145877762056) (lf 17181941996) (lf 3246879176145877762056) (lf 3246879176145877762056)) (node (lf 16040583343) (lf 126458870415456) (lf 16040583343) (lf 16040583343)) (lf 125908377215173) (lf 436900847076180048)) (node (node (lf 6375858207) (lf 3326223) (lf 6375858207) (lf 6375858207)) (lf 34638307581975) (lf 129206375243971) (lf 135805726941351)) (node (node (lf 10773348927599370608674) (lf 3211615) (lf 10773348927599370608674) (lf 10773348927599370608674)) (lf 12550824091) (lf 123709085556937) (lf 1941613))) (node (node (node (lf 14161207443) (lf 9372026984762365821102) (lf 14161207443) (lf 14161207443)) (node (lf 129204227498147) (lf 126456320278586) (lf 129204227498147) (lf 129204227498147)) (lf 17248559295) (lf 53332555817045)) (node (node (lf 7969822190145161576596) (lf 140204310257855) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 106114751783081) (lf 139653681234026) (lf 106114751783081) (lf 106114751783081)) (lf 127007083520195) (lf 1013431976446263456)) (node (node (lf 53330676293663) (lf 3178789) (lf 53330676293663) (lf 53330676293663)) (lf 9076653868811560468630) (lf 7315497029) (lf 7047274569)) (node (node (lf 30239321546787) (lf 3219847) (lf 30239321546787) (lf 30239321546787)) (lf 12953493661) (lf 14295916739) (lf 68726792429613))) (node (node (node (lf 99516071190675) (lf 132507192074449) (lf 99516071190675) (lf 99516071190675)) (node (lf 7315234853) (lf 116561655005256) (lf 7315234853) (lf 7315234853)) (lf 5033746499) (lf 105180088500219139439820828)) (node (node (lf 102815008776339) (lf 141303419248833) (lf 102815008776339) (lf 102815008776339)) (lf 3959873587) (lf 128106595147973) (lf 59930162520133)) (node (node (lf 864779649745649816) (lf 3195187) (lf 864779649745649816) (lf 864779649745649816)) (lf 3825639449) (lf 7449731147) (lf 132506789404873)) (node (node (lf 100617059360931) (lf 139648178307096) (lf 100617059360931) (lf 100617059360931)) (lf 69823350956091) (lf 119311307415701) (lf 139104396091597))))) (node (node (node (node (node (lf 141841429446674) (lf 9298240007368016167084) (lf 141841429446674) (lf 141841429446674)) (node (lf 1035923583082487970) (lf 109962437656616) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 69823350956063) (lf 117112082825364)) (node (node (lf 99516339658901) (lf 141303419314385) (lf 99516339658901) (lf 99516339658901)) (node (lf 11879686309) (lf 128656283091016) (lf 11879686309) (lf 11879686309)) (lf 13624713411) (lf 53332690034767)) (node (node (lf 981871590655615122) (lf 1157563658807279808) (lf 981871590655615122) (lf 981871590655615122)) (lf 92484965266054652776169490) (lf 128107668906183) (lf 486445941139456036)) (node (node (lf 2617548835) (lf 3162431) (lf 2617548835) (lf 2617548835)) (lf 94298575369917379513745432) (lf 14027448519) (lf 128108474212521))) (node (node (node (lf 630829) (lf 61030076833871) (lf 630829) (lf 630829)) (node (lf 101716705222823) (lf 1474612) (lf 101716705222823) (lf 101716705222823)) (lf 106115691372719) (lf 123709622395033)) (node (node (lf 100615985488019) (lf 16510501042) (lf 100615985488019) (lf 100615985488019)) (node (lf 7449600047) (lf 1884262) (lf 7449600047) (lf 7449600047)) (lf 11953868503918762827842) (lf 1144037465621479630)) (node (node (lf 1286293) (lf 3178765) (lf 1286293) (lf 1286293)) (lf 29140413874196) (lf 8560262142083443753096) (lf 61029808136231)) (node (node (lf 1351717) (lf 3293515) (lf 1351717) (lf 1351717)) (lf 1531963) (lf 53331750395977) (lf 486447590205374506))) (node (node (node (lf 3422724115) (lf 140203907735727) (lf 3422724115) (lf 3422724115)) (node (lf 8560118009301034107016) (lf 126456051843126) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 9371810785588483047582) (lf 414381199000682522)) (node (node (lf 119307817394327) (lf 8523595838) (lf 119307817394327) (lf 119307817394327)) (node (lf 62126769446959) (lf 126459138850916) (lf 62126769446959) (lf 62126769446959)) (lf 1026937276964839618) (lf 123710025179345)) (node (node (lf 10671579287) (lf 3211543) (lf 10671579287) (lf 10671579287)) (lf 105015777091751) (lf 129207314768067) (lf 1071984270166769830)) (node (node (lf 125905692565667) (lf 3178861) (lf 125905692565667) (lf 125905692565667)) (lf 855786745484361882) (lf 1080978823360118984) (lf 68726792478821))) (node (node (node (lf 29138736029715) (lf 62129722499121) (lf 29138736029715) (lf 29138736029715)) (node (lf 129205167022243) (lf 109964048269376) (lf 129205167022243) (lf 129205167022243)) (lf 17248559289) (lf 68725718605909)) (node (node (lf 50031738724379) (lf 1153061708313116862) (lf 50031738724379) (lf 50031738724379)) (lf 132504104607917) (lf 126457663258823) (lf 6913040483)) (node (node (lf 10625612834976808796184) (lf 3227943) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35737953558569) (lf 14027432133) (lf 62129454227497)) (node (node (lf 56628540137507) (lf 105563317338136) (lf 56628540137507) (lf 56628540137507)) (lf 16980025501) (lf 1744981) (lf 139104396091627)))) (node (node (node (node (lf 13020446866) (lf 9298240007367613317292) (lf 13020446866) (lf 13020446866)) (node (lf 1384489) (lf 123156577386536) (lf 1384489) (lf 1384489)) (lf 69823216705583) (lf 6510288981)) (node (node (lf 810733705035423890) (lf 9445818464107210014896) (lf 810733705035423890) (lf 810733705035423890)) (node (lf 15906218149) (lf 1736788) (lf 15906218149) (lf 15906218149)) (lf 14161633475) (lf 69825498701855)) (node (node (lf 2214830107) (lf 3219847) (lf 2214830107) (lf 2214830107)) (lf 12148170899) (lf 128107132035269) (lf 130307766132933)) (node (node (lf 2886000675) (lf 3350935) (lf 2886000675) (lf 2886000675)) (lf 106115288719529) (lf 14966972619) (lf 1049465172316979368))) (node (node (node (lf 1679533) (lf 69826438291535) (lf 1679533) (lf 1679533)) (node (lf 128104447402121) (lf 128654940913716) (lf 128104447402121) (lf 128104447402121)) (lf 140200686117023) (lf 123159866572952)) (node (node (lf 100066162565266) (lf 139654554501302) (lf 100066162565266) (lf 100066162565266)) (node (lf 12819243183) (lf 2080894) (lf 12819243183) (lf 12819243183)) (lf 117111478853827) (lf 1144036915530023070)) (node (node (lf 4228128799) (lf 3293453) (lf 4228128799) (lf 4228128799)) (lf 12148170901) (lf 58829979607107) (lf 495453140528185382)) (node (node (lf 55528894275619) (lf 3244369) (lf 55528894275619) (lf 55528894275619)) (lf 34088820293674) (lf 12396644407632502292552) (lf 130307900137643))) (node (node (node (lf 5570256915) (lf 140203773485263) (lf 5570256915) (lf 5570256915)) (node (lf 58827831861283) (lf 139650191573046) (lf 58827831861283) (lf 58827831861283)) (lf 35738289111088) (lf 122610245001371)) (node (node (lf 88520954912905) (lf 141304358953183) (lf 88520954912905) (lf 88520954912905)) (node (lf 62126769446953) (lf 139653278580836) (lf 62126769446953) (lf 62126769446953)) (lf 56630151028807) (lf 123710025113761)) (node (node (lf 14966579351) (lf 3195163) (lf 14966579351) (lf 14966579351)) (lf 105015642742935) (lf 1679437) (lf 62129454243941)) (node (node (lf 125906229469349) (lf 3342701) (lf 125906229469349) (lf 125906229469349)) (lf 16980123835) (lf 6107603027) (lf 68726792478765))) (node (node (node (lf 29139004497941) (lf 508967238012370992) (lf 29139004497941) (lf 29139004497941)) (node (lf 1053944578930204834) (lf 123158187999296) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 141300197630113) (lf 53332555767885)) (node (node (lf 10404368998033204142098) (lf 141304359002305) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1080969475564880044) (lf 44535120453641) (lf 7181492323)) (node (node (lf 106113677910169) (lf 3244331) (lf 106113677910169) (lf 106113677910169)) (lf 3825655849) (lf 1695823) (lf 7584161865)) (node (node (lf 10847144912193109418018) (lf 119856968712216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 1135012671697289372) (lf 414379549934633028) (lf 130307900350669)))) (node (node (node (node (lf 145140366901257) (lf 62129856929871) (lf 145140366901257) (lf 145140366901257)) (node (lf 2066251531580122365960) (lf 131952670539816) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 96111964126363120197550110) (lf 5973385241)) (node (node (lf 1237015) (lf 9445818463007429755056) (lf 1237015) (lf 1237015)) (node (lf 3288719399) (lf 126458065109076) (lf 3288719399) (lf 3288719399)) (lf 55530236715075) (lf 12913288357382577569822)) (node (node (lf 6241394717) (lf 3326211) (lf 6241394717) (lf 6241394717)) (lf 12550824099) (lf 128106595131529) (lf 129757943210180)) (node (node (lf 3615787041520735256611) (lf 3342661) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 106115288703129) (lf 16040845519) (lf 61030211084363))) (node (node (node (lf 148439304618014) (lf 132507192090855) (lf 148439304618014) (lf 148439304618014)) (node (lf 128104447385737) (lf 102266795671606) (lf 128104447385737) (lf 128104447385737)) (lf 140200551866543) (lf 52233044189211)) (node (node (lf 48930482233365) (lf 1024092) (lf 48930482233365) (lf 48930482233365)) (node (lf 16040452267) (lf 138553095848026) (lf 16040452267) (lf 16040452267)) (lf 125908377182403) (lf 53332690018385)) (node (node (lf 6375596059) (lf 3244303) (lf 6375596059) (lf 6375596059)) (lf 828761849185206420) (lf 120410416455883) (lf 135805324288167)) (node (node (lf 55528894341157) (lf 3277149) (lf 55528894341157) (lf 55528894341157)) (lf 279255615845777434) (lf 123709085573321) (lf 1071986469458493610))) (node (node (node (lf 14161191059) (lf 9372026984762366017742) (lf 14161191059) (lf 14161191059)) (node (lf 102816082665643) (lf 1523770) (lf 102816082665643) (lf 102816082665643)) (lf 12953575609) (lf 122060489179290)) (node (node (lf 119309428072601) (lf 141304358756543) (lf 119309428072601) (lf 119309428072601)) (node (lf 11216124835161333661736) (lf 139653412798566) (lf 11216124835161333661736) (lf 11216124835161333661736)) (lf 1468229558850879559) (lf 141302345441441)) (node (node (lf 35736342749213) (lf 3211553) (lf 35736342749213) (lf 35736342749213)) (lf 9076653869361651925142) (lf 6241787981) (lf 7584161895)) (node (node (lf 1026919682631049378) (lf 3342703) (lf 1026919682631049378) (lf 1026919682631049378)) (lf 16980074669) (lf 6107586579) (lf 68727060930637))) (node (node (node (lf 10182836931263069331474) (lf 132507192107217) (lf 10182836931263069331474) (lf 10182836931263069331474)) (node (lf 7315234859) (lf 131954281152576) (lf 7315234859) (lf 7315234859)) (lf 5033730115) (lf 68725987057693)) (node (node (lf 102814874558611) (lf 141304224686305) (lf 102814874558611) (lf 102814874558611)) (lf 3959857203) (lf 3837319128084159954952) (lf 7181459491)) (node (node (lf 123705863938201) (lf 3211569) (lf 123705863938201) (lf 123705863938201)) (lf 4362543157) (lf 7449747535) (lf 132506789404901)) (node (node (lf 100617059377319) (lf 128653061865496) (lf 100617059377319) (lf 100617059377319)) (lf 35738356244535) (lf 414379549934518292) (lf 139104396091621)))) (node (node (node (node (lf 13423018121) (lf 62129856897071) (lf 13423018121) (lf 13423018121)) (node (lf 3837174995301750308872) (lf 102266661453876) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 106115691405495) (lf 5973286937)) (node (node (lf 1252030385236402194) (lf 6577340466) (lf 1252030385236402194) (lf 1252030385236402194)) (node (lf 4228243499) (lf 139652204838996) (lf 4228243499) (lf 4228243499)) (lf 46734412161093) (lf 140202833862863)) (node (node (lf 10537361557) (lf 3227913) (lf 10537361557) (lf 10537361557)) (lf 29140480991253) (lf 7969930299079227113608) (lf 1062977070777794724)) (node (node (lf 11476983971) (lf 3342663) (lf 11476983971) (lf 11476983971)) (lf 864792845495992472) (lf 62127843434573) (lf 495455339820105802))) (node (node (node (lf 13825851550) (lf 140203907735783) (lf 13825851550) (lf 13825851550)) (node (lf 8560118009301034123428) (lf 1490998) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 7084410014100092207262) (lf 52232909905947)) (node (node (lf 84122774184073) (lf 2089087) (lf 84122774184073) (lf 84122774184073)) (node (lf 8781505959783715651750) (lf 128657893703776) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 125908377247941) (lf 436900847076180000)) (node (node (lf 10805829787) (lf 3178773) (lf 10805829787) (lf 10805829787)) (lf 279253966913945638) (lf 129207314784459) (lf 131407143297191)) (node (node (lf 95119098552483) (lf 3277151) (lf 95119098552483) (lf 95119098552483)) (lf 12550758555) (lf 132505178579145) (lf 62129722712165))) (node (node (node (lf 12013756563) (lf 9372026984762097385646) (lf 12013756563) (lf 12013756563)) (node (lf 129205167038635) (lf 128655343566906) (lf 129205167038635) (lf 129205167038635)) (lf 106115691389105) (lf 53332555817037)) (node (node (lf 7969822186296669536392) (lf 140203773386943) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 132503030849705) (lf 138554572243056) (lf 132503030849705) (lf 132503030849705)) (lf 127007486189767) (lf 1153045214564909216)) (node (node (lf 35736342732825) (lf 3227941) (lf 35736342732825) (lf 35736342732825)) (lf 1515577) (lf 7315628109) (lf 7047274537)) (node (node (lf 56627600613411) (lf 92369177608216) (lf 56627600613411) (lf 56627600613411)) (lf 16980123829) (lf 14295916691) (lf 110016382146554406048989228))) (node (node (node (lf 117108257235091) (lf 132507192074417) (lf 117108257235091) (lf 117108257235091)) (node (lf 11879686315) (lf 1638472) (lf 11879686315) (lf 11879686315)) (lf 5570617411) (lf 105181121531399715726917660)) (node (node (lf 120407194820755) (lf 1157564759124345056) (lf 120407194820755) (lf 120407194820755)) (lf 3691405347) (lf 110514274869385) (lf 59930162520101)) (node (node (lf 1008894837821505688) (lf 3227955) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35737953443865) (lf 6375989319) (lf 132506789404841)) (node (node (lf 127005338427555) (lf 98967321215016) (lf 127005338427555) (lf 127005338427555)) (lf 35738356211759) (lf 118761551708356) (lf 139104396091565))))))
set_option maxRecDepth 524288 in
private def p2437587 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1b9c3aa8cb69a131bbc4128cae9a0f0bd41b283409a0b017c0824d03894613c2680c8110f6933fe1fa88c499fb06d41924cdd91d620fc66e4cfb8636229a67cc1f50e8933de009821a99eb187c679c01309e533c61fa835499df16b42784ced8d12230a675c1cf0ef61c6a674c3fd118932fe65f871c8bcb002400685e499cf0bdc1914ce58dd21c1a671c77b0e2d24de49b803699c31ddc38b4cdf8dee227a66ec8a911c1336e41288c299b310344634cd791de305266ac7d10e09334e0d3870699a31ef438c4ccf91b21eca666c85f0f65332e04580e299931f444594cc790261bbc3944cc58b5a186435e4cc385ea0c8264bc4cb192d33061fa886b1022238a65fc1cf0f2132f630e8ca299770e7404583a2997306d45be4cb7836a1c22600cc01112532d63de87049967206c4614cb180e60c92657c1e30e5532b630685ad0d7932ae0da83209953185c6204ca781aa03340314ca585ea227a651c1650d7d32860da8328993f0b3c10e4c4b8dd2312a64ec2cf10d5326e25185ee993320444484c9790221ca264ac8151185324e37487bf0e0d32463b48b7e991f056c3614c8d84021d2a645c2010e91322632e85f0990f05945f74c8591d622f2641c54b0cb13206412872898ff128c5f54c7d85fa0d0263dc5ad10d131e62d6887098ef20943954c7584020692639c4a10e0931c6342865298df0c1444f4c6d8ce631ae2e885d3163131a61fb834098cf1ba43e484a50e09319637487bf0ec61c12631c15f00de02e2630c00712ca24364ee890c98bf058c592cb25006d317617a834098b71ea43d085530a6131663e388b498af20945fe4c5582ba10042294c5380de0c8a628c0450645313e0ed872a989b0ddc5c04c4b8f7e310a624c7810e85249e4938028988f1a143704c458ce222ca621c76918712c7e17d890b92162c7a620c0730be130fe2158470987b01cc1914c3b8f8222ca61cc4a30e0930de01b8833127627044ea49a193b626821f6c4870ac6131a1f5c3ed00560faa1a5c19906960cda60fc8f9183d2f762e08bdc986b0e3c619c1fb04892e561f18b94986315a42b38716985f210c616c1ff0e8930ae1c78354984f309c614c8011179309e5d288bc984b2d5c2a44c19983230945038767150530963b987651421308e4218894983330645654c21917a307640088031839307e45e87ff0ffa30761f1803098370de400980bc98332a243b68a16982f16442c28894982b10ac4724c13873605ec0704c118c4e1b8a607c4df0e852da64218b68981b1a145fc4c0b85be2252604c1f10485301e2e685f2980b20444624c038f7a1c5a600c81111852ffe25e860897fb100c4624bfb83b61d125fcc403118d2fde167821e97eb00dc20b898b9272274c4c54bf387fa231a5f8c1cf0f0a1f9438c4bc98aea2f224ddc395176524f64ed89ba923300dc48c893c97df16b43614bed913a17ca5f5c5ad09ed2fa608183c697cf1fe40184be5905e230a464c68d11912f8e38e8be18f7a22d25efc4bd0e2d2f763fc8896978f1ff45e34bdb915610ac5cc4bd990361b9c3944bd78dce1cb25d8c41f17612f560fd874497a7214c4704bd1906223125e7c2b9007d2f36265872897971a343618bc98aee230a5e3c7ff00612f1625e871a8e6320943984bc3897217fa5e0c2fd067d25364ed894c977f1a144634bbd918e160c4624bbb806e03bc49a894f93ba253a5dcc3111156119c1ab4bb787ea231a5dac82111852ece174847097630c441ab4baf866a1c725d6c8450b76224a5d5c6ef0e552ea625f8030974f12cc2ff4ba5900600c25d1c68511852e8641f88e2973f0bd41924b9d8612229a5cdc689118d2e66184838906ad2e5e2ed8654972b0f840184b938b9a227a5c8c81b11892e3e258800e971b198445b4b8b899e1ca24b3c9d912cd2e2647788bc933b27644ce4b878dde227a5c2c82511892e0e47b88bc92e3254c4e9897097030bdc1904b7f89461c225bec6e70e0d2dee25f8b7987ba0f6c0184b77852a09425bac71b0e3215ac3fd803096e71c6c38c856b09812dc62ca8b6296df21542ca803e96db099c3dd4b6b8dd21efc3d04b69908200fa5b3c8370f752d9637487c70f3d2d8e15e803e96c314dc01f4b5f8dd21ea25aec1db03492d6e13083c696b3159432c4b578aca22f25aac8a5077a19523d1c7bf0f452d4e42288eb11c12d463df8704969f27c40398a28969b204c4344b4b80ca17c25a4c1a706412d1e1908b45834e1c725a1c1030ca92d060f1833e967f1a9459ec6a3007d2cee45488a6967301b42f84b17800e06dc58b4b378bc62cd62f0800e96670f643fa4b31862e2cbe18c800e965b1ed43dd8291165715940184b2983b62c9e0d381a4964b24d4591c029121f243c4944b2190261caa58fc909000d2c762a387b8963701d458cc007162f00a448489db124d2c563b18706962724cc4ed89aa8feb1fd43f98030962315143518652961f228c5804b0d881a2312585c7d111692c260f381e9160f001c01b890d13ba24d2582c935006d2c0e24387b2960307ec3a44aff83820cda57ec08b0c092bee0e7871a95f328b43ab8a3095ef0ddc51c4af594720e045004af3952e1d5c54d4af19546186453f4aef95da28e41bb8a1c95db0d941b58a2095d72bac563875715952bae3a8876315a52ba65478ae78c1e2a8a572c11f0061) (ReplayFast.packedGroup 6 0x39be44f86e7154d39b65548849154d39ae4aa81669cd3173c32e86bd0d7e2f24496895902ce043c3214e67929e2c12732c6bf179619bc5924e639cc60e041bb89fe9cc728141bd8a209cc3231c72fc3fd14d5397672e836f06f6287272ec9ff06ca280272dcaaf15461a245504e5984b21eda72bc5890b26149272ac3f7089d394e502876714ed39461338be69c9f16ac2d28b249c9b297c53a8e4b87ee0ec2724c50d0a262242723ce4714020e144f14e4786e20dbc4ef4e4594921f1c5224e438296041a720cac50cc22ae271fc807006238f625f871c9c770adc15d81a49c7307fc3a54e3784ce36bc3da4e359b5e1eca719c03d0b1e38c63dd89d904d138be3be87429c5b164c2c78490815b053c0564e2b8b12172a714c59309d131de3778c769c2f354c70b4e2787fa103451c4d53918e33646a94e1d9c3a389656e87c7159d388e66c8a4b192a2922710c8130f3d387e0a581049c3b2b7470a8ace9c37346c70cc7c70e09385e5288bf9146d385637487049c03380456c87c71595384e2cb885f1c2300e435646ab861a229a353c6ab00761a9a707c87b11021eca706c5dd114d382e0a780a89c1312e428f4e07829e02ba702c1dd0685380e7018a0106d2277a701c37f06ce278a700c7c10fa22b226ffc5db096e151c30387b313b219643f78ae49bfb0acc01f4dfb948a37a450e4df59bea2a8a6fcc30f0bbe229a6fbc27f0f6937d630e89ec9be7121c2598dec9bcf00241878de69be31f445154def8e8a1d2c28387929bdb1ecc4ec880e9bd71c744e4c19b139137a60da8b809bcf02146f2c337051a07526f0c5db0a8e14fc26185fe9bbf0bdc1b98caa9aa30fdc1b3844e98730c4c5ecc315001d27762ed84b713b7151c24849d98f660a143dd49d382ca0dfc22a49c98502074a4e2c2fd07ee0d9c5a049c183662df24d9c2f51bc1269e47d8c2693471d3c5ec498f915a35424c3c2ab1bbd00a64c78028800f263c0034925931e249201bc9c1006d24564e0891492ff27044d3495b9382256a491c9c1124524b64e9892c922f274c48b491393a6244a490c9d3124124c64ec893092232764488495f93b2257a4a4c9d91291250e4ec8942923f276448f430793ba0c1a4bec9dd139125b64ee89a292d727744b6494193ba25024b1c9db130d24ee4ed896a9273276c4b146f9938a1be22ecc9b30bb10c1e4be8306926325fc1834037927600da496c939006d00a64988028925724ac0144917925a00a2003c917000d245648a80069227244c00349119222001a4c5c81b13151d4e3a98c389ac7017c6b14d398dce34e2631c37518c50d2e189834a977310d45dc47318dde1cc26aec74f1ab92e864548ba09aa30c4c6a84ddd915a37726adc8ad1ab534d61c88d349bc722b45ce4cb98eaa32e26c2c2811b09335e4558cd696ef09cc5bb4d198ac63462484c6e70de21bcc00381bb1212276c4ae4de191360bfc0dc87069bbf09fc1774ddd8622356a6edc16506ea11426ecc02f07e5375e00d80e09bab20544624dd38dc21b6c0bd862c9ba315143d94dcf8b2e162444a4dcd911e162c44b4dcb8a8a212c3d94dc9803614926e3c5450b31366e6cd8a9a9b8b104c4624dc38036038a6e0c1cd048d36fe0e680308f5b1eb438c40f781ee003a6dcc8a911c524d66a5882b125300dc49a89dd125236e445a4dbd8fca1ecc4488dbb8b0a15842e24db98f9e1f340144db789761c7a6dac7ef0f66158c38b4db3907a36c641d803e9b5f1fa43f580309b5b09e41904dab823222da499c933006d12ae27a84f708ea12aa6d4c2a7054a0cfa6d3c4151b4b1a3c4634da385ea0d946d0c8b71b3f0464191492f805227044974d9d91321c1207ec0fd001d366e54c8d998f8222d26cbc6611521365644785691129364e3448c949b231b9c54a490d921a001a6c7c47f113d36363308c3a921f0b44014890f12ed26564ec89949b170a6414b833e9b130194191499393ba264a6c3c053023e024a6c2c19b03ad360e00d80d89b0321244744d7f902223a26bec811174535ee0f386f30e55262e40e881f006e262c20c4d798d12336a6bbc5b116272c4c01b4d758b2e00fa6b9c4b10e2d35c63e08a989adf0b040ed823c9adb19846644d6b90d6069c160823c9ad319844594d6791fa170c44a4d6589761c5a5f3c3c702422cb2403c7fb17cd2016402802f100d358e03088a69ac30b446afc037126625d24ccc9db13313576373881b0e55356e0fd83549ab31d9c64e4d5785fa10341d84d55961a23146a9c3fd14713546100835c9a9f00b401588089a9b176c5cb84438ca60a44220c12116ae00c21adc443007211021a9c35b11460d4a5eac8ad17a9352e33b88b6991722b46454d4989c6161c2ca88909a8f10cc5b84d45856e09aa6a1c68919793506233845d06a934fe016802f07d134f60a884449a7716b440987590f8221a269cc7510e5934de19b8127012134d621480a506ad34ce2b485c498731b9c61c4d3185fa34be1fb833e9a5b070c38c4d2b908e10dc4714d2985be211c44a4d278c1a173c64d4d25887a2392691c28907d1348617b82f5146d347e0058cfb801a33ea68ec6550cae123c2a54d1b8dce1ba4568493393b624ca68cc4870a95345e0938bc69a2b23a44708425120d27464ed89d09a270b3c4384d118e9e1c12687c84911c1343616784529a17)) (q (ReplayFast.packedGroup 6 0x3bdc0144f8f9a9a3e3c7cf8a0a9d2b3a5403c4f9f8c620dec7cec2f7116e352c1d888c70cea1a3c7c14f8f9f1e282a764c6751d913e5e5918f9716093e3e6a6837b1f1d3e6e144810d07e13e662d086c29f2f1a3479f8bc90cea39dc3614f958f36094a7c9c53f0b893e4625e871e9f1f18c47c6c8b70cea352c207841105ee2e0477b8f8303522c8c49783b5160a25cc3468253126a230a7c5c4bd0bfd3e265c08ef71f0f06a458c4f85896e17fa7c1c2f71dee0c8c48b80451f03254c0774f7f9b12180a2ecc001000a17627bacd4d1eea3df67b78ac49eeb35347ba8f6f1ef13dee4a689269ef30bdc45a83af118a1ef43cc824910221ed455f4f7780da03ba7bacd4d1eea3dbc5074f75881e10443188f7386f60bdc45b88b51df22e0479583230abe06a403685e9124e24ac488889f129a24ec37a80ef1ee3094c1da4f6f8ce222da79fc68d1e7d35366a68a269e0f22f42ed8f0708853db672786bc9ed71ba45174f699462206c5164f6780e202f27b2c16513c101ae3078933160a3bec7ab85f10bde129424e892700d624327b1c4a309e512663078933160a3bec24c8f570be112660388069124e12644864f6192da2c127afc6ed0dd624326a6cd4d15453d764128abe9eb704ec1a04f599582205455f4d4d9a9a2ab2620cefb18823d5e2e885d312193d56025809e9e8f067c1344f3b9e96313273ecef71e5606a47a58f470822103c4608e649a9b353473e8f3b155d3d4e53d83f7149d3cee505837b1e753d0625185f29e773cec5058de918422a92732c60f1e82059c732421785ee183c192807300da3bdc79588c5118e1a3c3468f531e8624cc582891b12aa25d4493894f1df6059c07786c5076e169c2d5818f002e0b5410b4f5385360a841528217076e0864077877512a2247c00b4f5185360a9410c4f4f913e17cc23d86f89e87183c7a14f4b8c1e231c346868f118a3cac0d482f71e9606c417b8efb160a0a841d74f4b96723d2c2e885ef1e9b11ec44f4f4b922624444a9893701de0a841db4f3d9e7a19527a4c933160a249c77d84a50bed3d1e3078f2b11862314347868d081e3d0e4998937160a249c77d84991672244279dcf3b14d52ce62e98b388933174424c85ee9e7b03941d84f3b9e7a3d0c347868d07fa3cec4624e7b868236a473d809c9e770ff417b86311e753d16249871c9e870bdc4638411081e0ff43078f2b1dee39947a08c3d02cd3d064aa895712663bec79fcbc90d793cf617b8631140a0ff446288c70d1e1a3479dcf2b06460ec41d7806d1e253ce6251870c9e6f20545544f35903629ca4b8c0ef12e2094a799cacb102a2b22798c6e915513cbe12e87b49e5b05742284f2b85ee3ca603a83229a9b39f46a68aac9e4f004c10e4f2592d62c12791c7e51e153c863f8871c9e3f004c27b4f0b8eee1c626a6c3a71a9a286c54f85db06f622f422182911bd22b3c61087ed1e160fa26a6cd4d151d3c763e98f1b8b5621a278cc6e90f921e82788c1ff007d3b8e0da86e7197220c47714e9785ee0ff47884d4d9d2e0dec45e8f190d0a353278cce97074e231c1fe8f191bd230847408c1f159232545654f19917a0a443de85db07d2110c09081270cb2181c2c784931a321fb43f38a711ca63c5e0da870c9e0f0f8c5ca8b570ad6196478386069d2f176c2218685118e0ff45028e81183e3a5c50a4f1595be206c56a4f1385422eea788c3230762113c6ed8451008a043c16180791e1f250c49b4443917a110c32a4f0d97e629a2785c121024e19643038f098b1e3462783c0531c3d3c1614681d29d43173c2f786430c82231c46180e90aa215f47504f03905a2312780c8370e853bfe40a8b0c9dfb2af440d8ac09df719cc3378b229df30dec77bc2f71d8117ae19288990bd61c2277ac65f16453bce40d8b0c9de306a40d88c6a9ddf19742e78c409ddb17442e9890a9dd719bc7644ee98b5a186c35e4c418c223102773cbf314413b962eb89109dc71c24582855d16453b863f08029139d3b7e2d6881510d13b7616a821e9db71dd45414ed98dea3b5e2ea889e9dab059c3624ed383c2077c5834ed182c61afa767c1a718993b3666d8abc9d97197c764c5a70d793b1e38d8717051e074a762cc310b893b0e167844e9d8306c41904ebf843e08740c381ee9d7b0b3c4e94ebb8fda22f2748cad90b5a2a1a73ece91155e2ba472d8a8f1542289c55185cf0cba17c432188c700e603a473e4eb99532325454d4e69995239a275bc205001a06645b94eb5881a2d02759c2cf06e6113a758c40d06813abe2ca84e29d533a045434e919d222ab47548aae9d5b1dc41678c789d53396c4638cd911860ff451f881114d63a045548c95104a2aac7548aa69d571f144934ea98fee1ddc4568717111a1d0c25e84bf1d4f161c2e24ea5858a21ba751c4111d43103c5924e9f8dd2227a74ec0791226251274dc7bd19713a660758b189d2f325450b4e95928624aa749c6e70dd229744248a5e9d232a945058a271d1f0dec6f44e8d89523a2e003899689ab12042b985f10bde01b4276855509a93a2637386e9152e212454c4e87918e2aba742c2f7113d399e73380ec9d0724444a84e81917a39fe1f187f489ab12a44c8899912161bcc26a4e7d881e0ff47344e7b929224da73cc313040d39de0b3891712b139d63378e73894a17ba738c9111349) (ReplayFast.packedGroup 6 0x403e26e800ea01b40246a589271fa319d43eb88b29e9f0c4c7a74ee98b5a186c7748ec90d8619dc7e8500b9a963b2449350098fb222d2803c27d116940163e788b4a0070dfc0b28452a0031bcc0ef872a9f8f1fb43bc8fc70f693ffe2438ffd8ac6130a7fdc6551ff33c4c3034f959f2a289a7fbc77917bd3fd648f892a9fe70fe41fd8b069fe3059403c4fef8d7a04c43624fed8b5615744344f45834e3d127f5c5cf0bdd3fa644f86f512213f9e0b181190d7d3f96021809c9fc71b9c56b4d4d9e2635343034fe1853208727efc5db0c053e560878aae832b06547ca4fa5925e25cc17b8fa49fab16b45034fa597023e947ea4fdd8bb6396a7edc2cb0fb221aa7ecc82304a63f5e49789729fab0ed40d482529fa7037c070812303013f460ad8b249f9f149c38b85230ad23f362c385c89f4316342a54a0d941a194a7c1c7e50e2d3de64a18078976b0a0c3da410f821e3e0c507837b176a18c47d08a931ef210442078f729f43179c1bd86311f413e0e7c18fcb86f6282a7c1ca0b1f06043a7e4c71d13921ee27e3c9c90e313f162f18315114d3f0e49d82529f7f1ddc3fb87189777198c5dd410f821e2a8a75cc5a90f8621a2735c313114d399612483ae9a9b12f43174bbb81ce190a087caad021e282a506c14b0cb1043e0878a0d1a9a2eec7358eb90d4e0dec77c82f71cc93ae66a68a0d1d713ef60b3892d12b13eee36185570d7d3ebe3ba80131f5d3bd6101874a97772834463810f1a9a3bd47dd8bbb1df2230c4108c951022231c1fe840f08223ec4496895915522a847de810d0cc6039c3fa86450a521eca7dece4f1646059c32f86c09f773534735ce6b1d713d3e0fe83549cd70dec7da8ef91186231c43088211cd6241277ac5db0ca62e5c77a80b11e26181c2b18eb910c22e544824f3b958e22b43a14f13823e014c0474ef586f60bdc75c8ef91ccb367c30588c31042231c1fe840f0822399275ccbbb118d3996732892d15ce25647dd4e9781f2003a735cf4f1f6139a60f18bc097770ff45dd4d9f8bb63dfa506ca0d021d2eee55588f914d52b9e17b8d9e941b396c55685db0d0a194c505837b0d1a1a3c2f38e9714d60bdc19180650c0e158c5ca410f821e2a8a4dfc2f706460ec41d7806d026e3c4a10bc92d137e1a52087cd4d021e085c4638411081e0ff45738a0d1412173c32e860f1cd12b9e46383fd081e10444618bbb06f22b9c54e8a9114d2187447c8ef9153620847da8fb11646393c32f86bc95cf2b9c7df4bbb918e0ff44618bbb153a2a44534837b11f22a6c4108fb11df239ac3318ef49cd72ba4732c8c7081e10441fe82f71cd60c8a10bc6890d1e1a345068ab71522183c75c8ef91daa085c20783fd1f6224b45368efb12b223e40b38ab51c9e1b12087cd4d021e3cec50588c707fa103c20888c31cca0de45738a9d14d23be447c8a9b10423ed45828f4f9646153c5ca4ae78ce619bc039861106f2231c207841111860bdc77c8325036a06a4573892f17ca20ac7788f4e9ccb231c1fe840f0822230c17b8e65153a29a41bd88f915362084496895915d23be46cf8fbb82ce3d2e72786c29ccb19cc46383fd081e104477c8e649e77282c7a58f3a9edb157c5914f3b951e1a343188ef91df63ec410bc37b1e76085a087c2f71a9a043c7de8fbb118e0ff4207841106f23efc54e8a690c3a3be447c8a9b1f6a3db27dfc8c7081e10447df4fc183520c927dfc6111e7e2b9a7dec2f71e963eee5048fb986fa30f27dbc7ed0e393d2e7a58a8e9f6b0bdc6294f4b8c623ae675c807306f20bdc7a583249d73103c346868f15cf01cc1bc82f71df20c940d48498821f282c6a68ae7118e230c208840f07fa20445dd8a9d14d223e454d8eb9104224cc4aa8ae905ee1afc0b3810d021e1fd41da8e7d84921ed25ddc8c707fa103c2088ef91daa3992573ca8f1a9a183c5738ed50d1a1a3c17b8e7d06e6113c1d882c30c622ce45dd4e7d8c62085e1bd8e7d042d2b9e5738ed586f63caa573cef907fa103c346868f155a2b9c53588f912662aac72789551da93ece45a8277075d3a964118ea49f6310442078b049f5f2f242c084f49f5b1f744e04eb185fa3ac26a6cd4d144d3e361d783b3060a03ba720c6251f15363e0b284509a9b35346c78f8d1c8222da7c6cd8f1a9a3eb41bd8f8c9b2f19c46cb4f8d9b1e35347c68fad941e2e345064f8d9b1e35347c68bb5976a2ac47d1c2f7116e3e761d88637118d2ed65c081a905ee0c8c77b8de91562103c20888b5116e157c3368b23125e2c144b989cd0d223e8c7c48ed9176a1f7a7c7c667116d3e366a68f839f062e347ce4e6b9e7e1afc49981151cd53e0e5c68f8c9eeb2a5c40d8a9a9b1f3e3c50d837b1eea3e3c54f85db14362b143188d4d1b1e3e0a7d5c133009603ba7c1c8b705ee0c8c0328ef7153e37a45678d4b0cea180c303892b0c1612f44a183b1151a3e0c0228133025601e400980ba9b1f3dd47c78a9f0bb6286c5628d8f1a993ea609c812f01753e9e37387550e113e9609a8f829b1f22dc6a588b50cea2a7c6f48acf05ee2e0477b8323035224ac4978065128625cc30186070c16124c25e8a8d0eea3e8c03c8f89002613cc2408d8e9f47011402483b5113e0a7c7ca4f8f9eea18c46a68f8f141e0dec7d0467d8cfa26de48b89b69f430bdc45b88b51b3e3e7e2af867d1372))) (q (q (ReplayFast.packedGroup 6 0x1bc48aac6f31221454e32991518b2e1eca8a7c84f0d4623a28a6c12f0262231a8a5c2af05dd4526474887b11c9451e21a88e8a28b0ae41035143828e02a28a0c1db06b944fe17d889ea27723cc89d513d82e61b7289dc42b11c544e64b281eaa26b0a8c89a51378322061c1905135852e113a899c30507f60ec2898c3010ba6227a897c5730b6544b636285750b6144ae2518c43113217ca433c86708a944a624e85eea24f173c33385f0a24b16b4437512398c207b2890c321223f09e42274197835e065a885d10b126d44760b18450a2371a245fc511985ea445e1b08c68a22b09941e351139fea0052888c95f0375443e2bf8728a21b0acc3da510b92ce07b2884c265086e0f1a7c3c1b11f0d441e1b083f708a144164638bbd042d440e486906ca203100c5c850ff9eae2c1287ec81516d543ee4158932a1f32f242d750f7882a0d0409d88c6a1eb1f6c78b90f38ab622ca878c04501d943be20a90ed81360d02875c5db0c0d43a633c88b288af115c19b50e788ee14c2872c8a111c1438e3528652a06b1a8447247678ece40d2870c2b105d93cb61fd8f2c9b4b10446d248c99042232286fc8ed11c1437677d90db80ea17c286cc5cf1951435e410868d118543560d78f56a1a70b1c6d4886aa1a307dc2138352a19f06dc19050cd882636a446250cb84ca1ed2864c6851c2d431e201833e8dfb1bf445950c58e0217ca861c5ed06491bf644f86fd0bdd340668088c4a18318a406f50bf8ed606d438350bd8d3e2d4a85dc15508a142e63428cd8a16f3bb44ae81b8a16b1bac376890aa1670b3c10c50b1903621aa6a8c2cf1aa142be07180df02820602856c7e70f653f362918fcd0a4d42ae252849d163142a62c78658a14f060c0be86cb02862392852c145030133960db8ce4a1471fc43f78030a14300b4015880ca13f12342c384e8a13b0f941f38030a1370f5c1ec8031213315ac45e509781f6196284ac48509d1424e45183c705060fca848c283078d423e09f86dca11b0a740c78250a117073c38c5089859e1dc443750878e0e421644d8320a10705140be50818aa2129a83fc1cf0fe21fbc19b907d824e00c258bc1af162d41ee3ee88b4a0e71bb417c889ea0e31b9c3a7881b0e52206c461857f20e62314838813d0e9e1b9c3e88919133e1c142bf847509a541e6591906ca0e7206c3a786e70fa221a42768704a0e30a8c6ae506f90a623a2836c57f20bb04f4582502b86820a8c1a14f7380ce0bec1914ef78f0e006c2914ed595ba2b5c590c6ef16413a8638887130ad937a66f4904f1f2a417477b860b0d623be476a8ea1205641b277bc3a711620fac47e840f08223bdc7b9906d93da188c5474ef78c1622d43de82f71df20dec3588c3d1dee170c3c1888d10223b54461505d9d1e41b48278f95074e37a445883eb11fa10341fa8a4520e241748375071a05641b66f4907320da413c7ca83a71bd222c41f588fd081a0fd4838802120f20fac51e89eb072205ec23880e3051241ea83cc3a7116241e41f5507b824e0fc283cc37b11fa0bdc19180650c06177c4f6817b0dbe038c06d83911c0d41c61d388b120e20faa836c2f706f230f483650778d222f92836d04f1f2a0e9c6f488b107d61ac48368ef720eb187c53f506d816200748278f95116a1ef48365073881e10447b9cf8f1ee541c67ca904f11fa170c45a87bd0dca05ec00e906ca0df3a3c4f94faf906e1d1277bc379081e104477c88b7116a3ed45c087bd0abe069c7858ef700261dd47d788c3203622dc45a855f1df23a8a7d7cfaf16493bde5428ea31dee2f92815c379205541b647e85c30f0614943728897111a16540b9906b85c200fa834c4930bfd37a68278f951bd22ab2833c4bf19c137a61bd8de9154a41963fb8b82a0c71fdc45e50618d22230a82fc1b50ed6339282ec17b072211c414483f1024e1b9407185c30041416e2e086e4a0b3173c321505780a2023a82ac5c10db5414e30f8f1ea0a30b9c449504f8542282a826c3af2097062413a8252a0931d8c5084fd980e602e27d2c18d037533460d38cd09def19f43488ea28c6f0a2417642a185423e5477b863720913dc62d488688c6f0bdc1bd88b7116a4024190902915ce1f5c3e081a90c6e0ebc7ec88c48c6f2b9c17b89271f4a24ec31b8f70a0930bdc358837b1bd23be445b88b515ce157c49789cd0fbe3b547cfc3af0f32231276ac8b7116a157c1bd8ae70822103c75186911ee63e7a750c40f08223be476a8f730cce3a8277bc2a11556231c1bd88c310423bdc45b88b515ce1f5c75150478cd619b4751504581d6039c03c5043858e113a820c17b0dbd40fe1ba8c3ca07b0a441f4503b89fa12142615039891640de2c684e2a06b06d464950339186325440d8ad0a06339943da42a18542282a817c9ab0b5d40b624980650be50a861508aad1f2a397c1bd902b9bd22a92814c40f204f208c4624ba590022e92812c1230dc932063778c80a03b16bc01489b09cbf0f8c4d342a186f6407472f82a0a047127c810c6650bdd0a861bd82f714ee0ff477b8c4d06460ec41d78bbd118a06a409b804502220a8401b892d160a24344b9895304a63b64077501d86f6397c80e501f87fa3b0a80ecbf314ed406e5e4857f09e9397e72f8ec314d540667e38a96a02f18845ff501580e633f2809c0730be5404631085db1f15) (ReplayFast.packedGroup 6 0xfb432952f183ee0d52977c26517cd4bb609383f2a5d710ec97352e9909e2382973c85111c54b9615e885aa5c713a429185250ace131a970c7bd0f66380296fc42d007d4b760a68b70a5b7006c12352d98036091296bc2bb007d4b563e387d1155220e455544d5913213528d1c7d1197137a618e8de88543083c150501586f24052827c8bf209d043e18e810e9c371e5470d4ce58e9e468a42cc7cb19c9215e42b803d10b137a61078de8a5a71d9463d4bed8c2e2fb2150c8bf0541480e3af8caea09f0c74827410f917e043a29ac535240530f617b8c3ca3ff1ba48ff4ec186e63b02833c7f920cd3bae3068eea93831d544e04e338b2e38ca7d6c7551f59478e42191e2a33721248cd50d1871e4342840c47721013d560998f54832b09dc0ca4f4785663d1a8d0c19b23414b4629185870a4d303e607803ea28701648a152cf9156229a966c6730be14b2e0d384930e3d4b260d38b80a58f12f430352c5871210ac1aa52c385fa2e1a960c40d178140b6816871ca57f0c241aa83f5089d4af600481c91a6d4aee1b08cc2a57325f458252b783c6472a95ac317114d317e0ae8c5ea5671a2433086bc80cf019c1925269a04e49a2958cd190ca54abe009837f043d4ab64558311086a0d52955c009011d3b7e3b98edea5530bdc5c352a78c0e12f43178602a54b1a345f252a381164a861cc8336a53f100c8e5529d8622229a718c48b1c6107560cd81d4979b2f3428f44d189a21ca294dc6250c054a6613387b4a52f07cc1aa529587ee31f2949c3990c4a022c6e1529188a2115414c82d2a51f20e4479842511c54a363a88b7c9b3b36742f7528b85ea0d0a935c48b09c5275e376926a906b275c41a52898f7e21a2630cc6103d54a1e2158c2a99271d8c649528592664a0e41888c5054649da940c00b011d49fe2af85590d893e663468f98a4fb1a3c93dc407118d49e60fd8792a4ef1b9c3954fd982ca0e0c7ec527583320752939c7d5124d49c63738755195d49be4818892a4db1f9c45e526b830e1c1a934c82310dd499e08b8450a4cb18d43cf4ccb8c46332a931c2f5064549860818b96a4bf19b43358b229be712dc6f9525d8012041264fc013193d496e33d88b6a4b322d492bc27b08a9127e33c849f0bdd46d616391b4a4ab422400a52538fb20b344354e7986ae39e41a94c0587ea3012928c19f078d493e2f088a6a49b208c6e2524ba3ae1142924c38f1ab52d0e2f18b42a48f10145e852458ee62fde009837f17ed300e2498c02a487064444f52418aea160c434523f902a33a291ec5470ca52c063bd8b0099833304227523b859e1152195c33106561c6c5b992398912229a91bc81517f948d63b88c9c90cf219c3615233866e014469b4bed86fa30f40398bec82b7056c35f523180b21952917c27b089d48b6432844ea4570d741168356a4531f6c45952278cd622ca6d5cdab065148963e38706a44701fc31752218cce22ca90fc671187548760818658a4370834120521985ea2e1a90bc6671951485602e805b114d3f0617c8fc0a4270e6c070521181c6038402880aea41f22b4453520d8116180a905c70911360c92904c525212a149a903c48b0f65481601b896903d5480e3f784b50f661654248520185d2223a8bfc8a922fd47fe3df879ea3fb184c64d4ffd96063ff28fdca3714ca342452f514586b245141ab51f9801602428fbc2670f7147be19b812723dd47d61e883d3006147ce18683370e321c6c09391f18ad647be1488030a3db1d3438c871b0fca41fc569830d061e1dbc00784b11509275e48c89d6a04f0a648134ee58baa3b928f5c303113d399e3248641026a044c73351e9917a0f645e351e787ce1fd28f2c5c30c421b6a8f1c77f23c307e43a251df8fb631ca8eec42f11c9476e4778855085a238a8ecc6b508a1475e4628bbd229a0a6c58251d594f2298c6978a4ca257184c89551d38b8623f437251d18052273c3ef51cf8dfe4212854c5db21522e5a8e6c05d1c15472e17a8361067d47260b191c78ce61afa8e2c8a511420d541ac814d0151427e293909f0a45470e093808ea383204c51751bf95563acc53551bd91ca382c1ae51bb93fe28b450e8a21138a287a8dccaa71cd2295a8dbc33700ae34da8dac2cd164931060398165230e45dc05e8c41123a00628d9ca29233e290a8d8c56b098546be312808ea35b189406d51ab8086242a8d4c5630a91469e14482eea34b048408251a38fa22df28d0c28104d1467e1b28cc2a0bb15d482e519d915a1d2a8cdc8a90e9546660c781eca32f23b445e4b17894a127458b51959b12181a8c9c2a32205463e41b874683571b9c8c481ab231a463a8c8c5c30efa14820d5cb7d138206aa8c7ced3160a086413d8b22a31b07847a8872aa31723ec7405189836606ae0d58b189bbb0e3c20f8ddca30f06bc17c8324a30b0e3c1a9518380e61db28c0c84d219545fe42488e2a2fb23ac471517b828e041a8bcc8770dc133f63bf8bd48edb1db467e5177836e0ca28bac2c9036608628b9c66d116d45c634988c6a2df396c461510da21a081a8b6c17308e1443615d910ca2d7199c2f74cfd836a33f444d8b7e892f125c3758708a2d3132c69c51678b7622328b2c2c71c9d458e21a88e2a2c3101c592515f91d6239260ac8ab182945762ca88e6a2b720ec3d9515983f6356c8a5823ca2af)) (q (ReplayFast.packedGroup 6 0x4ede61d87c10c6a1e929dac3d91c794ece2958b249c7b00c45d28e3c934f0fd42ed85df0bba003c45288a1078e048408381471b322ab45d289a7271a29ac25f84030e3a28fc0cc835ca73f2abc2ed811b154a177c2ee800f114a099c9cf83f5118a20443da93b18f7a1fb49d6c8b515594e7e0078267078e2f9c0908107214600ec01c814723ee217c8d4898f0e3a28fc0d381c916ef467c513411b874e177c2ee800f030a176c55088a50df64e7c08d8aaf275a2aac3b18b7715524ec440888c507ea0f1c0908107007600e40a3885f131e28fc2018a6b079e2c2c5564b778dd21efc64a88150f421a4c348886b052a2c144b58b76a7632db43da8b330522159440753ad82362abc2ed8aa1273e3094556928598b222d445b8aa90f7a1f743ed866d0f6a249c4088837118a230c553813d0d221d449424c25955e176c55085df0bba003c4528c1f273a29ac5518e5b17f22e6c4618a3f07ea20441e38e5107b22aa40838825028e263c553411ba75a2ab49d493ad155a4e7c2ef85dd001e176c45288a115561d8c08d87bd0f7e2aa43da91f7102221444278e6d184a00fc93b88d503b60f1c1ea81a5028e289c0d3835d1367467c51f411b95561d8c9cf88a5275a2ab41e78a6b0bb62a842ef88a113660f1c1ea83d907ae039451380311c86041c47288e9025223b44088aa310d221ac2d682cd058e29fc72784b902c6198c08d806500de182431289ec93672aac3b193ad155a0f3c535938b07ea10d421c8437147e00fc2b783d907aa0f5c228844f0062289c16782cd0a9e0bd41918341022a04b44d953ada73e177c2ee800f0bb64eb49d7cb0b15554eb69d692d511694eb65508c5915521ed43f48b6d0f7a15242c78d6921ca23c4551539f8bbe1774007826715524e7c9d5cc5915594e9e34f803ea73f4e7c55785df0bba003c1338aa904924ea455593a716d54ea647591e8a74f177c2ee800f04ce2aa437485cd113e4e7c557819f114a228440893a714164ea451f82f527494ea621a92ad11d20d741c98e0aa74f177c2ee800f04ce2aa41dc88111142238c4758aab0ece4e961ea8a26a747052c01f539f8bbe1774007826715521ba42ed8aa1033e0e9c45085cd117e227c9cf8811105620944168815154e2aac3a2877f14164e8c556939d1546396c1ea8b9b144e42fc17d87971ccd4e8e2ef85dd001e099c9d0cc5915514e7e45f85df0bba003c1338aa90dd209245b587a111862aac3e38fdd155a4e7647b91e8a7372f1453f539994161dac55253939142214c47485930e9541be450869f20dd4e2e9c98a3f06ca4e2c513539386be177c2ee800f114a22849c98a2706f60ddc5058a6b03e64e5e20f8354a7270d7c2ef85dd001e2294450939306aa471420f808b14d64dc49cac38114154e4e0f983c92723282c9c7c38114d54e2e1b583c914d50d9e4628bbd186d07761b382ff03ba431a9c4c6250bfe12e43018ae504e24e24257800f1f1628ac0448493143e042c0828e1f088600ec3298d190fea09743da83e114424e2c5148811030a33a451a8839119a212451888a7145a2be418986e7143a1c241b589c507ee06e4228896102c63c74497538b8c4a4e2a9c6c3d700614e2e9c485ff0c0612bc25c808915ca003c1eb8a1f1c3e042c08284430076194c47688fb1a3228d451087f504ba1ed44088ce8a71301849c1538786be0cdc72e5385907a00fa6d8c7b30f720adc6d8538380fe4a6a9c0d37f14221d7c563537f8ea21dac509537d959a1dac50c537b8ba2174c584537981f600c29bbc77d10824dd626f8746a6e71b9c3a88704a6e322942ee85df066e4dbe0e0800ea44b1ba4912536d851a075a9b5c3751ee54da647192d706b94d9e0e7908b0e3615ac8f7536595c2100c53b53639486078c55e4fc386d63f0a885cb0d103640a466c8583081a0bf45e090f722154d864a08956a6bf0fdc7e1535d8fea1ed29adc5e100624d6629d8652a2f321d48bc52dd915a0d643a492dd0e894d5e45187490e860aec10253558c06181c31084c2a6a71ee43d982b704d14d4646d87b2a69f0ad4134534da3ce22f29a5c00d0a8609aa9a4c53f006203d432a5347838638ea9a2c317001d4d0e00580a8a683215447452f9828e4be299fc12302f94cf63e08a2ea6771ddc3a24d038c261da468153398ef21d1299bcb9114614cd64128a2ea5b31e2496c533386e22872982c151260924e649c895ca6632574997c99909a54cb6429803ea65710f4994c43b007d4c9e0f181e703714c96166844e9367249c495893312be26cc869532382f61b8a7ebcfd721193f0e17e88b7116a40245e083b1075e157c08987c1124e44d40c78fc2a643006c31550f18c8e190409b90f0a63f020c031531d8d3e4c6e42288e0a6331e2444b5317885e4b7a98ac1db24ed4c4e70a8a2e868b103417e8344a6230284007530f84fe0baa367c6cf02f236bc449530d83ee30aa985c1f504854c261018744a60f164c5e753058d3200fa981c82524e14c0646388c30c820a9c2be8c36a5ff1ba470c51a394c2296c50191a314b94bf652d81b5140537ee6fd8a009be337c451852fb94c21f4452d52f980b20412677ca21143a278450f836986d20fdc6c747658eca128c3068cee9a231b9c68851c1946247045164d979b2e2a4c3338ab0a5ef17440d78b1aa5eb16142b085c8a5e7) (ReplayFast.packedGroup 6 0x29ac95f93d5155635fc55285df0bba003c45288a1144e39bc1bd8365141628fc0f98c2b034a10ac1248aaf21fa2aa46a08e809cdf046c52b8a2705ee309453592bf27aa2aac6bf8aa50bb62a842ef85dd001e229445085cd1cde2abc4778e8115522e1c55391db217606940fa910b8ece282a85dc3e104d939be51382f715560614150904f113e1b9c374910b154e2aa451f81f5231630ac5518c7587ea2e6a612d2bf27aa046c52b85df0bba003c4528c75155e39bc51382f7184a4e2c12481a49cdf046c52b8c75155e0ff495f93d51556177c2ee800f030a3304674881b154e39bc51f8ec3221539be2ef85dd001e22941008e6f066e0e2c9e24e6f8bbe022c19991c498eb4afc6bf8aa50236295c2ef85dd1cde289c63a8cc1914a4f6263ac5dd0bbe046c52b8d7f154a4f5455592bf1cde289c3b1800f114a22849c983e521760cdc63a8aa319820fdc51f81f3071a282c75e89ec9983076c9f2844e98eb076c5558a5711da465c9a687bd18ea33049f2cbc1059e28fc0f98a0aa17717742ef811b14ae35fc55293d5257e39bc51383e5213a003c45288a100ca022c2fd833327ca23b48cb934d0ad231d485d86e4a7cb27b45518df502ca114405c83f507ee025c1ab8a3ea727295c2ef85dd001e22940d28249114246f41d7844f05fa0b3c51f8a0b07160cdc04591c4a37b0fd41fb8a3f06aa0e2c1c68a0b13da46f416788ed13a62a8a737c00f114a22842e682f71cde06941248e8f14160ebc44f83f50dce1ba45538aa91cda4e4c8cd874525931e0427152bf8236295c0d392bf144e4b249f1cc4d14d54b2695f811b14ae4f8c9648a26a7c7046c52b92bf144e0bdc2ef85dd001e06646bf8aa5114a22842e6837b06ca282c51f8c2b08ba3a049eece9f15514afe95f83df14d54afe2ef85dd001e0704505819927aa2aac08d8a5711420e0416783311aa24afc51f501f8702407a9ead3dd0ffa4f5484e8a26a7ab35fc55293dd0fce1ffc60f8a6b0236177c2ee800f14ae17347378ecf14ae0bdc45281a5049209b471d82b527aa4f86450917c9cdf0bdc7478a0b03ea39ba9efc3fd17354f7660f8a6b0bb62a8408d8a57190a22f455788f707fa4f6e5cd8aa2a7b30d7c1c18337011627b26bfc11b14ae177c2ee800f1afe072451381c3034e282c1bd8b80a7af2e1c55353cf87ee29aa721c19f04da00f471d8e3d8e961d143bc84e29aff046c52b8b29144e0bdc2ef85dd001e229445085cd1c7a00ac1f18a6b1c862aac6bf87ed11762aa463a92a9154e4f3c0d2824904da0ad49e993d5a7162aba9e9c8a127a3215447153cf86ee07d49e2cec3141531d652b83f507fa0fdc5578a3f11c6239471d859704da31d442d4d7f8236295c5948a271c7a390c555939b07c629ac1bb802b021a0bdc2ed8aa10bbe17740078185114a22842f3871d0e32124c25e8a7f1afe0694124938b155e465c5518af10b5a0c8c1d783b509ee13c41fc80eb09964f142668aa723361d2c42a826ca78b242c486893f20da01e405a86c2a7170ff41d74e438fee321438c88bd155e1e1447b810e9c7b2ca4513811b14ae177c2ee800f114a2e9471e871d0e320a0c1f084bd034a29ac45e8d7f0f0a321447b8f949aff076c6618a3f07ee472a661c20103e61e42612c1db07fa413c0f991cb147d2ca61f283e71c79269e350803e8237176c55089a716522abc08d83f5077223145de88c7184a20443498aad116a22dc3de855f0cda1ed455487cf105a2c9208dc11b154a269c5948aaf0bbe177400788a5198604341ec8121155a0f1c45a88b704ce066c3de855f15521c6478587cf0e9a1e145538b231416209463b8c81170a230c0f0906c9987046c55289a71652176c550938b0bbe177400788a511424f141e38c25020e390c5568147027e22dc3308aa31afe069c0cc81c906ba289c6618a3e9aff201c5ba871d1afe17e49e6c8870dbd4f160cd825b1c7d4e7e342859311861d2c8bdc825154d35fe36e86e10bf21c74440871a9653046c55289a722f6177c2ee800f114a47d45138d7f07ea10d41dc8425147e29ac95d8b29239535fe08d8aa5134e45ec2ef85dd001e176c55088a5114235fc1ec8121024a2ab41e388b5116e066c3de86610e3a1c6455185f911e2238c43e86e49aff003c4038031279a071c1418aa90e323c2c0d283c70e9a2a9c0ed8e430dde35fc395517b8bbe177400785db114a2284016802f1c7e069c0cc819b0392289c8cf8a3f086a0d748bd83c6934f4e7c5568be1114222942ed85df0bba003c9c5811b154a2aac4d3939f155a4f1438e84bf279a366455453cd84ce1ed48fb884f0a914f2e1e693c9879600c29e3d219147d4f1655081a70332066c0e181c91416289c3b893c514d610941e383cd020e467c0a3835d147d4f1680488b5059e22dc3eb821f089e115419486610cda245c09780b5278725640b4539f934e2aac08d8aa52716177c2ee800f0bb62294450939f079e29ac9dc8aa32786069c0cc81c30392282c51382cf07b2113c4e992bb07ea27b451f83c706ba029408353c3a76a4efa9e0c779181d4efe38e93bd897e4eee1ec938ca77323b49dbc8bd276b0f645d2539f8bbe1774007819b04b64ed24d3caab02362a942ef85dd001e176c5508aaf273e2aa464a88151fba23144d382490336096c9db93b515594e6e3a6876f2735)))) (q (q (q (ReplayFast.packedGroup 6 0x3042a44c78526cd521e3108f8aa90b4ffc45354838e861d2c3bd8204a9031deca3fc1c316e5300e4348c0309e1444e0b18165222551f648e8014883b263420e547b8ef61d1274cc0e71d3151e61c08ec2a8ef0ae410254758f7a1ed4722547387da1482a38c8eb184951be05183a4a8db10f435088e8a8d73f140075469954629fc2d69088a8cf052c1889465878e0a0c1355463998a2a12a30c101007d307660e8b88a2fb211c8be545f803e08f2a2ec97b2521516e0fb835ca8b306bc4855457887a00faa2ac607018217faa29c6c90bfd51463c084dd161d513e1c99442a89b1e049ba50df8d3e437aa25c2dd047930f661e89f4a893376c4fa54478c2e3f62a22c43d014e0d729bac85326e9510e21e9441814a0d4aa1fc6170c2627a2a1ec165158950ee4ce892aa7f30e3c9fc5439a5ba49225b1c2010612322c3a5859716c6263c0a7803f16d238ec0e4879296c7165c0a88b629ecf057c7b34b2784922c9aa1bc2e304d950d62148427007d50ce426884b007d50c644a888d05160baaa17c95f125550b641f88f311cd50ae2a39352a8530c241c58d5aa84f1f0464e5425824a05f2a11c65d19795086184838b27f1507e6cc8aaaa83b1f04435541b87ba05faa0cc771142544be279912f09ed505e1228243050e0bbaa0ac30907164bc2a09c031097e17faa08cd97116d33de1c28cf6a81f1d141018c0e9a930bac6a4540d8c46180aa05c1c9066d502621d8354a80f214c42a803ea80b241c47050c180424302644c60f1911500e01080df01b21b5c31453498d3a4d22a00c2df112124e60c3829d04ea24e29ffc30f061a003a87dc82d21f54ff61c88bb0a7f710bc47153f983f622b41ac53f5a7ea19529fbc5db172e4fd632980fb27e714fc018493983da24e40dd4f6d889e114445a88b704f6475c08b8f6ca7e31eec9f7c9d91e8d4fb62f1800ea7d70e2c18491eea7d34f9c4f3836b13c54f9e1c1837114714f964fb838314e9420e37290830db547168e281f3001d4e6e0d29285850609b287ec8ad08764d0282ac171087a02940a950378ee221a2801c1c30e353e8e5558eaf90362a9a736c7bf155133061679002984b22f43fe909c95ff1d1475787488bf7072438e411b8bb62a8408d8a57184a2ab47368aaf0bf6330457f903714d628fc1fa93e51f464e6c51345fba1fa2aac7368aaf184a2ab408d8a570bbe177400785db15424fa453593e7033e06642fd840d147e07cc5058de9144e0f741ed92851c7e2a922fdc5df0bba003c2ed8aa10236295c6128aad1cda2abc9f48a6b27ce06640ed90fd155622945cd88c71f462f045518685144e28fc47e8389066e2de42fd9054a7d30ff445b88b508a2113c335866d245e2c8c8eb53e7a1fa2aac7368aaf0236295c45288a10b9a4f6440893e5147e0bf420690f7067e36a444f8723154e0d9c3a286e90eee2a929f2d0fd155639b45578c25155a176c550811b14ae177c45288a127ca0fd421384291736231c01f8aa30d0a16ec47e8fa3144e0e248e2862326454f96557835518560e245058a2705ee22dc6f48f9ca7b32abc4628b0d07ea28fc1aa8c2b0712282c9eacde9144d4e6e57f8a3f06be177c2ee800f114a06640f983371416022c1c289eca06f2bfc51f835f0bbe177400788a5114240da87ece6d155e3094556811b14ae176c5509047a1fa411c92fc82120c1411e8049047116d43f68149009118e2ef43498b0524be22da81bc35506ae07cc505837b070a289c4f6808b06953fde422803e95ff0d7c2ef85dd001e22941b2837106de289c4f68a0b01162bfa736ce6d184a2ab42ed8aa11fee2aac9c9903591e6228487e8847108a00fc21790349fef39b408d8a570b9a3fdc216842b085e28fc01f82fd206e2a8c47a90fd10a6213c9c5caa7170e2aa281bcc25155a176c5c68aa09fef39b46128aad0bb62a8408d8a570b9a3fdc51f82fd113e4e4c45088f521fa23942cb86a1007e21449e98aa90dde2a9a7fbce6d184a2ab42ed8aa1116a1f045549393114223d487e88e525d6165c4d34e6d984a2ab42ed8aa10236295c2ef85dd001e061445288a114d633049c593d50d6223c45558ff71f8628fc7368721116a22dc8048d990fa21f5c3368aa5125624bc48b892712be259c4b98959206e0fd41fc83fb126615bc40e84e92736083c167908908aa166c2d1816914fe02c431084bd27af007428f539b830a282c0dd81f317020d541c58a26a06f113c16382cf10ca07ac129872b11360eba736c11b14ae30945568a6b27164f544788aab1f8639b451f4fc387ee3f0a7fbc5df0bba003c3b18771154a282c0e1939a9cdb177c2ee800f154e08049c593d511e22aac6128aad116a36643de87d1155239b455287b3233a3fdc81b53d5984a2ab42ed939315414e2e6128aad0bb62a849c59393971a2a8a9c5cc25155a2f849c54cc18bbe177400783770702289c50581c119814e2e6128aad0236295c2ef85dd001e29ac9c58aa9114217346cc8aab2726239447082bd107e211401f8aa7087a4b0e9618a3ea7271a7c350803f108e238c157843b112628fc2e182fd09c638e49eb538b91424e2c4288839109e00fc55586a111ca0fd421e8fc3147d4e2e87287b50d3e1a8495fc263007d43f645090e511c635fe0a8869f25bd30966128a6b07be35fa85dcaa31cdf364c5544d7f984a) (ReplayFast.packedGroup 6 0x2d0452755598cae03d401f8bcf056a06944528652aaa7111caa8850f09fa003424984c707da553c016954d001200fc08282bd0f66554c32c88a11c72069c1fa95578e9a532ea6494caaaab23f444954cb8e12532c56755538012041432b803f055e0af446b8893117a531aaa8c00d098a1304389802d0ac65536aa6954f82a2052432b554d801200fc5e78105056a196445281a4aa3f043c5318a0314b6547c52f554b823e0412a1bc3130f22330c1c781a5286e08f2a13cf9514c542a63a69524888f509c223803b0012469485455498a26180aaa3c2f7076155061d88a56aa5322a43a581a1114d544645381a51156082aa13c447007a00ec006874d2a521c4ca8885370a8a16442c2858f0982144c28b87790f0e1e0ca138445172a1196a8386db08ca1b72a13d5410db61b748cb88f5284d550e5098a731d6628b2a13c15507ea550c5058aad154e2aa45358813284d550e50b8a7707021142aa0c00907ea550484e8b89087e0c4c94281a503b60d3c1a3954301be03840918092aa87550ca248b2114ea28bc7598a14a8932af453994491459551652b8aa715524aa4513554394ee28c45608ddb13f15506a0294dfa9be54e2a9fcf6f154554f654c86ef152d54e656f8adb1432293456a953190261bbc9015363a6c6283aa02c8ab08565012a88c4472a5200ec01e95310892111438995112a721a642cb87b32a6612ec5ca9506aa773e5452b5533862600342608cc32a6554e601d80092a6f469432b5505aa062a9ca82953597222b7aa82cae917225412a99c1a5005e09b2a88c03b088e00f4a9884452a52003400483f509261e0c60f84c1005a041432b86590d0a1a642e68ae92a2154c6223803b001254be8d2952aa9db53b454a5529888e00f401d83ed00120034263802d020a54ac22295290cae1a642cb87b32a0e54b622e88bcaa571a8c32b552987da00f401d83f50926545c22286570cb21a1434c85cd15d2307ca8855278d0a54964639518aa475324a90c7091c3628bca67c1b51429111ea67844688c3118422f8892aa3f1f1c85f551d9cc6547456d8b8515a9547646294c31c363db453a551b970a2a9aa8cce1d15c55366a6188c4a9975324462870929872b244128ac6a97b23c436d4447a97a0c5c01e803b001a00241fa849329861e0c38987850eee1304016802f0ace532ca6c86850d32165ca8c83d5183e22f40498447077206941a783472806231c53d8ac513fa398c6c7551995d20c5c01e83f52a1a107c45788a70b9a5446463950395c62a7ca818ac4a9b352f4a61800d0f065362a7fd4ff154d532e3c186a3108a532aa61d4bd007a0034249874d098e0fb4262802f0ace47dc3be87892a2e530c34c85972a2207641ea83c92a1954462cb803d0d0a532418b83f507720694105841f2a1a0f54463950faa1e28d2a61c00d297a0fb4a8b874d092613143be91f729920fd432b94c307862044a8c81a7118a5442a8cd4c9062e06940ed872b154d542ea858ae2aa2f1a8c42294c2aa2b0eec32c55138e122b32a88c709159d32de5098cb7158d543e50d8cb7159d5436175926eaa17286c5678e25217e28d2a84cacd15aa28646858a32a9ff31dc55454e995c22b4c63b8ad8a9af082c0d254c99a362b243778ac6a97b533ca6494bd0b1e1a648fb94f92a0d52f6a7494c929ae53fc28984fd0a1e1de4a808545297a541ea6f8aacaa0b2a6c56095038ce217baa80d1f710ae1662a7fc71329920c5c00684c12996158c8fb865710ae0f0c39a81a4a97b1b6c36e8465297953f624994e6a9f72b6450b8acb20be28c2a74d4cf29d153e645e83cf120953de0f981a4a9d753ac56054e989260fb4a7454f595be2b6c6498acca9d347dca7354c1a9821d34a7454f3915e229aa76c671157553a6a7494eca9e31c1c55254ef8dd21c22a76ca951532319454d54e99c022ba4a7494eb0ce217bc44c8cd5154953ae55d8c65157d53a66228ac0a9cf2a9455594e598ca2aa2a71c9f718ca27caa70caa3151e18444f654df954653765478aab243e2aa2a6bd4d729b714dc9dd54c9a992533e1dd90a8a993532438986a3086a0c5c01e94cf17a6536c3c3820b034a0f0c32b86550b224392a6dc00d29b313042b194d78776195aa6ac2f5067d534e51d8a4b1492291c69d8a42a9a328a45198a31145e487c51254cf8e261a8c21a8317007a2354a6587790f0e082c1dc81a4a99b0bd45a054cb8e260c5c00684c10ac6159c32b85990786139439c81a4a9931a8c1dd865721520fb2a63d4c1298b380445a4bd391522f4aa61c6530bb6131c262856709fa1662a60cadf15b6319456654bf946228bc6328a2aa97b14dca5dd3bb120152e61ec8030a96f1a740a186dca96b1434a59c567098152c65d18652a95f00c429f8e34a95b05340a383c6a957051c02c80aea95300b401783f0a94f1d4493b537f83b608040f98ad726fe49daa52c78317bd48f62f0923ca94710242058b04a9430784a4fc8290e55416e47e905aa93b0b74a4dc42708e15266174877f04894bde5bf8b390bee4bdc2f754978bb642a468c8658a92b524c1b285db10c2465425f8b9514f624148838323222e01940598fdf0c4627f2a49c5db117a1fb45d28121024e42a432c8d190c0d5246449888d055609fc3c282eaa91f173c550548d895a14842b08490a91707049854c118b86)) (q (ReplayFast.packedGroup 6 0x1952232d5d508ca1302ab9ce33007d54d63298545007d54b6257800e9ffb3ff43d955278bb6194c32a8fff2b0655229c3d55f06914ac65328ce714694876522837113e5119601793528693111c232834891bf2d0cad7865288cb1194ac888dea383003c743c03f0b1e2cd62f1921c91bf2d0cad78b3488cb56f421b8b3d086e56f45a195af2b0d0d26ac7952d270e0fd423283490d0a56ca1a4c8df2b1e0d2422393872b7a119495883f51d0e12fc5bc83f52a4e2abca9a95cb238255cc568881b15b1549e2ed88ad2a4d119646f8349097e4e1cac783f50f0a1ddcaed95dd0d0a2de423255ddab7a4ac69588448abb74e1c46f8785069212fcac795bd07ea109caed868516f2231c532803f0d323e52aedc4472b1e237c1a484bf0bb6194ca4b8d190b221614ad780f90062117482855d9955e231499a8aa9170a2b54ab9cb8514ba0bdc7cf88b4aad31e641d74457ab862aaa1a4d3872b7a0d24224803d1a32111c59b958f11be1c4c1fa95691146194c32c86852b06115cab995b2ab935724571555baab62b8aab9c6850f0a1ddc232c8c708c955a62239569270e5642aadcadd153e2b8490f8ac4a60b032c11e51fb94ba47ec501446594ca293c17e955a86934e1cac795bd11be1c4c1fa84272ae622841a484652bb21e0c98255d9abaa196407295832b561a144638a652a8e28d2232c6532baa1e0c2325573a70e0fd4aec86852ae656ca982d3052a0d55ce46f93872bb2111c3c18b372baa1a141fa88a705e619640729572ab6756cc55655d9888e2cdc223952688cb34642c295d50a261192aebd5c5155d57562b184870981574e52e881b14c1574656d8ad516422b7aae7cb790712158cad595830cad57365318ae314320a8451955cb918a572656e95419b322b829c3d58f11be111c1fa842b270e12fca4b80e516f25504ae3cd21144d4e1e216842b2b7a1c4c1fa8b372b8e228c45488dd0ca619542b184872b0613043c39387237328fc8dc8a0aab8f56f459e9526ab8b295c8278a26ab871f0455455b3916a231cadf558fab861a14ad9958e9d0f1a147434f7d9efa2a7aae1d5bd2b66111401e8d19088e55f2ae0ca5f0f822982adfcadd0f822b82ad9d5b311ba1a8c68c8447166e196407288a705e60fd4aa055bd80763464aa755bb9f2a2992adcc2f71f7156de53a8b8514e556ce22395b3166e195432981491a3256d601e843eab67111c4559569966e549e45386550ca6017cad748dfaa4e55a446f55b19206224c3c555af890e003a46fd5272ae2176c46f9497117a560c22e8fdf0a263ffc32988d70d921114ad6c03d0d5956ae1848336ab534bf450f5335a66a28b2ad3c365064554165278365146942a61c48de491bf237ca9383f5092642a4a8255a5ab06525aad1c4fd2b3d568636386c911254ac62ed803d2561567e24284e2ab3b0164054559b95b6564e4128ad4a4df565493748dfaa4e525c0a495930d46237c46b869b2b2a00fc15788932b33124ca63559794be296c6328a60ab2b143c2b385c4ab27549ca82d4970292560c2ed86530ac6121ca8255918d0a563e1fa8e86ab1b460c4fb558b959e2b74374950eab134fb432c95858206003a306c60d15452cd659a8652aa4f549ca8ac3ed088e2cdca8a4af795da2bda854c6852151555e534836b1479549e1f6954f2aea111c24995572a4e5624222803f166e194c34285972b0a116447c558987da553cac3552787da553c1fa84930e9a562459b95270ca556261f69587807e55fe351957d966e194a47cc8f91125555e01c83ed088e2cdcabe86532afe1a1415782bd007a55d41fa84932aae224c47b86acaaff235c45e557d87da111c59b86532afa55fc34284932b0b0fd4aab558380a6552aabfc2b9057a1a6c46e84930e9a55fca648e0196a238043828a952b03311455d557fa96e1d2aabec2af057a55d424988930e9a0fd446b952696a32b3456d8b5115bd55ee5438613153155e65318a3314f255de6ef8a18aaeb143c2b384c8aa9b00b401783eea96f13f424284c4888f111ca5b9571007e557caa694b72ad30eeca4b554d888e52dcab8803f056a0af4ab487130f6a3464a4b81212a9954d6571953515a955ce46383b114c955c60a8956f82922e5aab6c2cf14e155ae0bc8030aab33804aac8accaad3557c01c94b70bb600340049497020a552c0169505aa92130aa5bc447001a52dca8287132ac655a401f810102a2195c68c853f04ce13043da87790f06217aab4c3170572559e13081a4aac710dcaa8c439007d5416a5b8447001a0fd424983ed098a47dc27e950502a200fc5e784372aa1556656d87bf15bd555e4639553959e2b746328ae0aaa3098434283170e9a06940d388c7159e53bc56e5505a3ee0c5c1fa86570ca604041e188a1007e2f3c15e8437034a38e40d39556a96f111caa8850f0a2e144c24995530e261de43c384bb0f06556468c955f007e52dc0a8955f007e05241fa865515d21734ab1956706b62e54a82556795d20fd42148905117a5412ab2cfa31189558e452955f007e050c0a683f5265610bc10581a504ba1ec401890e5120e427409391bb01b651266908e6306465124ab18073147a2d04504556393be2d044f1556194aa3ee44f2555f857a0ad43da5559aa9a55640a8803f179e0ad40d288a52abb048432c555b943628d41bd8a1b15ae) (ReplayFast.packedGroup 6 0x59aab2fc3ed0f654dfe7258cef2cc21df4289874d2cbe12e43018c392cc659b4b3388110f6221ecb3786850d3a59c4042937f001d59c67ca88c314c94dfe046937f006159be61c84b90e9a1954b1d8ae500a6003ca9d937f838a06940ed8a6b26fe296c93b8a5ca6ff33a49bf8aceaccf124cb2c869d2cce596e7ca965aacdb33bcb3085132cbe180cb31854509724e14b3383eaacd71ed495f92252cd359440185667811a0214b32d6570061598e32996470cb159867ff878f106e1ecab2fc4c707da00b401786532cbb196470f965580124d4a725ccef10720d245888e4b0a1e595447988e711261a94835565b94b6280cad48fa714b9595672587890a1e144c67788392caa1ecc3da853f07da180cb2c88cf11260aac98756598caa2b9402996579e5e003ab2ace4b0a260d24677883911c6229c70787b507da068c3018055001d594e7fe8602aca3020c007522584b200fa7fec085001d392e67788391ff933be1a484930e9a33bc91288a1114a176c2f184c7098a0fb4016802f0efa1e24b248c1f1a7e392c32b8685155e53fc0ed8e1729972294450835d06aa0e348e64e4b81ca041497c8039001e09b4b288e4b041606940d394c929961c24b19565186ba593e0ed94ff155d59161aa800f2c5307f401f5225a44a2e0cb14563f881a28f2b14d2252c5258fc289877d19de1e243a69644ac9b1604a515645ac965914557564ba92e3f7cb23c14b2b0559163428493098e0fb42a7865902961ab4574856f118e230c60f8f4f2c662094a778a971426297455e8a7303664724751563fa44a58a43428cef06923ffc2618659005a307c0728e1f25f234fc029805f2a3e385c725ca65149e29ec17e8e4aaa3f483c3c7838b2bd608941a9522599de1d34b1492252a3e143c3be84930d3a1a64a8c86852c7e23f4600d06b180158feb239524ab27564c461551f99de58a491283490926130c016802f2a3e1a143a6963eac87210c1709554aa3f1a6468c869d0d0a547c3c786591c3e00fc00482df03ee09bc15f88112c6f230c557551f915a196497c8d05007e080c1ae5225ac521a14677834909261d34b2185130a1e1df43c496370d0a124cb25964d2a3e593c9069224aa3f5324a8f9644ac9f30e49128de7001e382c1a98199066e023470f9496ac8b549446194c3266a0e24b228f4eac9b124ca8c564b898e0fb432c802d005e387c97c814b00121ab401e8597040e54341a983892449590e34284930e9a3ffc26184c52a3200b432c8e1f2c961dfcb21564b8e9a58fc3c7874d115a37e49125637ac6e5462b24caa52c822ab2b23c8c31e9e58ccb22c8251c362b52b1bd6392c6e231ab21c8c32986566cb20ce1b155158fea8c95252c6e58f6531840d149958deb1a840d2c6d58ee289850f0db558e65318ad515b629344128b0cac6f58dc52d5635ac6a2912b1bd2ff14bd58d65248e451c2958ce52d83fd14e158c65098a5d1bd228b2b17cfff0ca5588e97c922aaa27298c1fe8a789e9f297c1fe8a7499df0d24249874d19de22842ed9149098a1a6c642877d0f122cfc4238b3711c623cc7a796232ae53d3ea6488a511423d3c0fe835d2c4647345668a19071a544ab10c1b5146533be6428cef0a26143ca5e93870f120d24b1088f32c522cfc423962d85c2224ab15c6a5007d52f634d94bcac4358843a696290d4a55ccb1594972b06180ab15c4932c4558a6b1392f2aae7298c50c8a4d14f20dbc1fb9572ac4f194ca93803b1a31544e51981b52a25589617b83b4ac473864b0fce1b1549386654c8f6f157d33be1a496212992124c3a68fff098613143c7802d005e159c32c951721c6194c0729583020a4be434d8009007e09bc42382df057e224c116822f03ee23ac46788f31bf2429406c8aad1c3233bc6908a572c3e39345244e1999de551c52d8e1914bd58863be88a9107e3ffc26188e9005a19643528d05114d587e45a8c591c8a58761fb8a7099df33bc514561bac36206c40a8ad0ac372b4c4128ad8ac331a642cc56178e66229ab0aca750f8229dab09cc6515312cf621b8b3cac2329141b28a2aac1f0c449074cd5959e2b8466a8ae2ac1b1e143c484c29e6f2aac79b88c4aa2b0544a8a560b9662229ab04cf31154953365688a15299a2922b03d51b1551371e351884f1b8d581641c87b4ac0747dc007560194921f0452555ff90263272afec8af290957ee5bc843eabf310bc01f55f786de2d02afac8ab173934ee53f8aa315522a9c69d8aaaabe74274a9d55f194aa2a7c8278a24abdf5714ae455ed943a4cd458655eb871656aaaf4c1a5001d579e30b89ecabcb166401f532391ea4c8aaf1c38d2b55578645b8aaca1530c2485455df829a0524007831500c55776355800eabb72b0c53c8a331bb627eaadec063001d563e427803eaae7298c5268ad51cd22862a96c1fb0e9548967ca8a5f14b6298cad49224aa2b00ec0a48d190cb54e1e4558d759872229a5a8d559116a2d42223d55911650d2622383492ae64e1caaf8d75096e55c48e095b29aeb0d249c3955f2ae6111cac781511d0e2e3cac781510692557caea8d74a70f5454ab895732b1e4e1c7438349088e54b4ab88fff1aeb35d43d955b39686003aa8ad5152ae70d24aaf84472b1e0544ab9559182a200faac7c3492abe111c91e958f001e54d62f19534ab1f0524ac3c00f0bc6))) (q (q (ReplayFast.packedGroup 6 0x22842e6887f0692124c3a686a52cf62e2432b878d1a7e0394a37820f063a2ba452b83b511360bf451e8a4b148a596438487050faa5adea1781b8ad4f29dc1fb8a4aad175a2c51e56598be604642f75655ab8e227aab6d56d1421591684785db098e00bc01683ed0bc633bc3d987b91fc64d4a9d1c38b2c89484e01f8e39001d423e66a887f242600ec5068d190a7e3ffc5ca85130a1e22f49d189050d3a423c32a53a399aa484c50683ed1ffe144c7ef8065117a00ec68c853f0a2e427435286552cb204fc0a38f13119a4e2407088a706be0bcc191521399aa21fc67793a32426595445e95270d921a1434c8fdf00ca598c093853f1ffe00c484e851705120a3414196a70f1a4d7440892d7047a0d7c46192b0ad4f3354b2a8cef2746549c45e86c91fbe598c29f86992d4d5956b2a8ceead6b295c6a98aaea74733bc66a887f27461e2c289965509723f7c45e9527172a4274093890507d2234cb59c28326b95ac61918a26ad5701440075655898e0fb4016802f0cb25954082568b87ee29a2b3cc16510cd59d617e8a3ea74733bc43f83491b9659d49d187932a4e13f4b3d86acace7592c36488bcacbb0e8c6f25613ac262a52809ca45149231945254cd590fe0d242498cef19aa176c2f184c7098a55d41f6802d005e144c28b87b30f725ab49a9819f1fc6404ca81c69d2ce5404e01d91a10492178c2ed88a5114217343a68ae92a061e3442f86a511ca195c48380e5027e051ca379013012602441ca80e0a027036cb2e95c72cf22a74519901313f559e645b968b29da3a2437396778ce22af2b2ec395066d540e40885db114a22842e6874d10921e04b3b9503299651bc32b550395d2540cb2e88c515562c2cb1e4fe3820a4afc2cb865699ab33547f1869d2c5e1954289850f211d3f8e43f8cef19aa484c3a696790d0a1a64b55878b0a2600fc24996ad07da00fc3018fe32d5f5ab429f926f0f6a0964b3456ad8f660adc3dc56ab99de3354b3c869910fe59d49d187930a2612e4b53c03f109a49bc3da82592cd2180ab3cc6532a4e0fb2b35c36506fa278ab2eca5b161a2912909c69b2c5e194c32a85130a1e0fb436e813f2a4d3356677887f06921d34b3c93a324265974b53803b0072053c42f8cd5176a00e413487b499ab1a142498f2f0f6a3d1c0d18aad114e22bc8c28cd5118e59ac5f996a9a5f622d2b53c87f19de59e49d192132cba384c6e886acad4b0a0c13456a3ad42206c5258cd914c15a8652e8cd9148d5a7e0df823c9fc720444618cd5959e3f8c66a569790a200fab2ec87f19de59e49d1878b0a2613f42878dc724261a94b2e84b90c065a5cb4ec0312d375a1c01f5699948a569c515569781065a5601f88512d2749bc00756918fa24dcab2ec4c707da00b4017965cad1722dca768705076a4bea979d4ed116d484e43f8cef2cf24e8c909878b25e612e4289968aad1f06fc0d251ada35a037c1cd8180ad1b00e442f95fcad17194c2a286032a4e5964b44c03910bd5a1e428968584b21ed2b41c03f2d0303fc007567f85c606fc0d084670479484e67786550ca659e49d1887f0f16144c97984b90a2e0d2430195272cb22b94029813f10221ec400781bf2426228c45588cd034a076c116822908e259f6b3e8acd294e2b52b3ec8b525f659f45228acb1f8629c2b3ed4a70fa22b4a909c147027e52144728f132426241a9d1c7811b963ffcb1787b30cb221349d1567bacf636064548d80acf333bc43f87930f1a144c27e967509720d24249874d2cf259ecb3b8603290a021404687332cc959ee6e5917f0d4a234c8cd8dfd0f6959e6677865510fe1e4c3c685132cea12e4249874d0c065964029800f0e6621243559677ab9a3e5497d8a5b2b521c32b3acdcb098e0fb401787b9141a4afc9a956738cae1b7409f8104ace300fc0fb835506ba0e4cace566f90aa07e43a5566d91d2387c329566b94e658cc53c965fa0e229dab2dc6852aa6589eb0d88c2ab5b589ca4b96470c05387e2c88d1899df53f443fccef10fe392c70f960d0ac628346d853d988061142938ca6514f6293c1d6c2fd07ee0eb2725c5db24da0fb47074e1f99de598443f8c8524da21ec47b965f097257ca69bca511977100c51b487f99de0d242498cbb114222942ed85e3098e13141f6802f0efa1e243d987b91c1e4d4c7a3883910fe20ec0cd92bf1a6e1a74b1d4d37acb6553470f847102de34da70fc8110712387c52d8a0314ba49c451b4e1f90224f6265dccbb1c9633bc2498e1f141a14fc7ff960d0a261df4ab58b792cb555ae0b991d29c3f32ec7258cef2ad658343c482e9005a00bc2b184c52c5e1964b318e1f0c0600246d995a10f6e56b41345667876a2992ab5ccef1b6633bcb30850f0a2632ec725965f0972549c30196630a8a1ab447e91d320a255aa937d2bf0f6932ee7258cef197658343c4802d005e158c262962f0cb2598c5068e1f001236cc3db82690c0600f416f95a124dd57f607a80ff2cc951be0a380ff06ba067c007537f86ba0d54a37800e9977392c67796610efa145c289937f2cd6599c4088a0d07da180c65d966d0d0a1a74afe9670acdb195408f805325f204fc07088af290a023ab33d66b19de59843be850f0a26392cb3684b92cce180ab36c039098e0fb401786530d3a5432b35ccef1b6633bcb3085132cbe12e430196630a8a) (ReplayFast.packedGroup 6 0x1a9446788d32b46229c93787b30f6a59ec17985630492261c141909d00623d1c007810d024e0494020831500b63f6426087910bce083c96180b112422984b5383ae92432bc4577892100f25ac2490c93f128a253449080152db25a2e1da9545875e04d40774fd98a26145c25e87871fb1361e1d68b1110fe2f6445e9197190a30741a484930e9a19546c0865301ca04842b192f900624274b438283007e4d74094813f119a229c1798c391b0e2bc4577954514c228c4b539546aa8b28fc5518a5714fe2a9c5358a270b5a0fdc88b832309e20cfca24c043099e133458452c3803e0e7c11e4d878a26145c25e87871b0e3f668dd80db2ac25124b4596a71f72278c4ef8d5113cd0eb643f8bd9117a321460e83490b9a228445285db0bc60eb47ec91a52d821a8c46995a32426551426087911a7e4e8c9615545897642742e69544ad9b00fcb66800eadb7296455e8a2925522afab60c8e91c3e195a7ecc8a110fe1c4c1a4914f17d61ecc32588e897d75b1c01f43ad90fe2f648cb85db15d2178c45288a10b9a321460e87130692124c3a680390d4a335400791a711d236047ec84c10f22575469f87b90cae09240cf80e528de0eb4b6092a10732019411e85f3002229f45f58a9aad834fa452b8aab14d627b48de8d8e875b296453783ad14853f6601c85db114a228438983490f0e12ec84e94d30f720694328820b0072398c7ec80a502a60554b4a4fd995d20e9473c809715462a3c5358a271fb227b2721c86f04f621a25ecc87f0e260d245ec80390d4a333c66a8d811c86228445285db0bc62394474800f2d8a23d4b3f85130a1e1e1c25d86dd29a605540a081a504160d5c1af9694abcf579c54756bf876a0ec414f8252ad2b282c555923b14d559feaa684c0a9a71ec412e8657260b03d40184e4386922f64352887f199e33546c08795007200ec38986fb21c619542b180f5027e03fcafe8031001e1ec41388e43114622ac46681a52a2208b4114878708e213042e383eb0dc20cdc0458aad27d25af452b8d4b116a22dc2af8029139e1f7c8d9ca3f26be29aa721cbd90d4a195407f800f01ea438c2b1803104e20d2443f8ccf19aa04fc0728d810f2a00ec37d84930e9a18c445388e5290a0bcc61c8e430bce12f43c885c723661ac447a86dd0c462ab452b93e9076222d445b96a70fae19f45738a26a367083c179818504e2241cb3f8011155a2bc455596d9076a0ec414f825312de24ec4af81bb201a46ca721d5d50a26143c36e96c499ab1a9401c803b0e26346432988a1114a176c2f188e9001e216c3bc8735098206940178e42999f1a9401d83492292228487186550ac6346441c95fc97b321fc1a48cd50bb612fc5ec869b172e333c58896951d2b00fc07c96870061333e34d8653199e0394b368cef115623d46fecaad147e22d46fe87c114be0bf47264dfd94c20bf4b5383b0999f1a6c4788cef194f20e44734bd990fe335425e84bf0bb61c4c1a48e951622534c5ec88a31152333c3c893052d7e00fc42896872d5e0b743da80310c0637f407c8ca6ad7f335474a8bd90bb62c448d28b9711b25a4a982c5db1622241cb4a803f10a25a1cb5787b511ce3d1c30189870c9e329e3178ca7260a018a5ecd4d319aa176c74a8b1110fe12f425f87130692124c3a68631114e0bccb5f89072d82234cad1926f0f6a59ec124879117b2003c0208055007e37f43019687055618bc018839b021a08f40088aab155a2bc451f96d52db3294c5f58a58adab402445a88b7076a0ebc2af840b1f03245c7c056c18bb62c44b6054d399aa176c74a8b112b2a21fc389883924de1ed4a6996d5172e233c449949105ce0b8413456d5907249bc74b969b1c7d534e74a887f107233542ed8b1124de1e143bb8349114e238c4798d75001e0c3c847ce632d713a5643f8cd5097a12fc2ed85e70e26525cac18603211e5b5445188a911561e4431780b12542571c5138aad29a60d940908031020a09c402088b5116e0c8c2af81191d29423e43f8cd50bb6525c3898349211e1a8caca96d5119e236444981211c7e0b6c01f56d7873a0362b6ac8a72da70484682508f897a1e1401087770bb6525cac186030e26194cb368d1919de228c455803d11e652ac105862f211e060406c835f2d73295c51f8a6b07ee46e2961ca5715524b0c5534cd590fe1c4c1a496c50d36335445085e311d25b1ca9c86570b2200faa9cc105005a047426085130a1e1b7266ad6c50d3621fc66a86530caa5754289850f0f0e1e0c36e811d1a0a229c45596b92d9e54e2b68ca57279e28fab67c45711695b3645288a103fa0d72b65ca8f2d7617bab64cabf16422af2b63c8a51c762cdab5ccb112c8a12ec32a96b9119a5a769378e972d395b1655696c3ad7622dab60d69711d15afeb4b88e2ad7b2b0452c8a6f26be290ab5dcaa30ce22a3ab5ccb1106925a5c4734ccf999e194ab22d5d52a075ab401f508f9a3200f401580f904da0694ad74cef9a32387c35188e699ab1de445495d50982229c32c802d1a0921fe43f8cd5211e228445285db0bc622f426384c52aea0fb401685130a2e591401d8039001e540c67787b30f72067cb5c890510be0f7c233846d1a821e0404980e32b8e3e54ab08a1ead73591466a908f0bb60fb467787b90bc6003c1249575098e00b426285132a0606142a794b7114a)) (q (ReplayFast.packedGroup 6 0x176cb66838f2e0e5694301959d11fe18bc06380a301965274a1b800eab3b188cace9496ae0f21fc1a4805b08ca2d8c3bd96cd155e1d348c2970383b653fab66caaf2c365bdaa58d5d50982159c0168aaf2c36139442b88c30d0a195c2cc92f92962178cb6656ff94c2413c51855ef94be413c5174b6390fe0d24389805b08ca02546c38b632bde1e42b76c059001d57be2ed95cf915a35d299ed33d14612d8e3c888ad18a25bb4af783891732573cad586ad0b262d8cb5556ed898200b4aea8791115a5bb44568b9929515bb697c86570d32568c01f82030e965b1c32c409588ca016c43f871306921d3401d8d19012a1e0c3bb87852dda5bfa7a9cf5314c95bfe01d8d1900721304017856704da5bfc1059703001e03fc32b8685155e47ec66c88c32d4220945245703834a229450656ffae0a3354aa696ff2e055c164508a0cae072e64a9d570194c629643388a54adff23f4b7756fd9e9e31dcb7cca5d07fa29ca04ac4650076346402d887f06920254b76c5db14195abe5579385ac3644f651f8b0d14ad33560a796ec98a32aac66a95c8812b00ec68c80390e26124c04a8c510f0e1304017856704da4e14a83869d02e644f432b80e501fe051c0078a0d0c16173445281a50c5a08b411780d900ca5abc55756ed828e195a628c095007634642498c510982159c9c296ed2ab65ba6b7486570d0a231c711963d29ba2962b74c0e5155a5374b7456ed8d3a44f4b77865701ca051c506860b0b9a18b4ae495c5072e500c03296af8be62954a99cd5714794e1648096ef2ab6487e5558cd595522054b7b4c51812a144c287877919aa44f4a6f40958076346401c8713012a1e1ca99800f0bc6283204acc3900721c4c628921f0f221304a9988ad005a003c69a85e301fe029c0318b990129487e289850f097644f45bc95f12b9a3e5452f8a59243e2982628c03b1a3200e43898c512a66003c07f86570d0a1a74aad8a6b15522fcc912cc9514c131463bc8cd488cb21fc23285db22a6016c62887132df25abc9c287b524de4894b7656af8bb6454c9c296aea44b3a5c9128e3ead5f176c8a9926f0f6a00fc00796af0556096430195a11c7e03e45cb56f990fe11942ed9153097e016c62887852de65654b7c96fb96f254eab7cd6f312065be4a4887b4adf3204455796f794d65bd66748a56ade71a745cb95fd027e21ecb65c87d0dc1119643f8c510f06124caea84c108ca1ecc3dc8e0f0ace20ec95f96ef141a17345749637ad962ab2a37ca0d114251bcb1b835cade3336450e4cbb94d633a465d88c4addf1a7432b813f0dc15bb63568b96adc7022430156df80625b56044940ca2a715148a94eb585fa0dbc75a56a3ad46230ab33c8ad1b96575423296450f720c4c4c7946f2c6f053c32b51518a8a4542a2fca3506ee29ea7cdd5651e6a0ff4ae94f359e6a29da78fc3771ed9361e02d887f0ef25b8c66a4c5180b621fc1a484930e9a517c6c3844b18a21de43bd8f9b2d8a12fc5bc8f952b9a294c5018a59143e29945308a370b5a18648cf88b5036222dc6a58f1f1b4e49342af8f969f37372c31886b12c6e179c2ed84bf16f2573472e9667172e1a14b7986030d961b2431183a12dda3e6c238568d85120fc2b33c8b72b8e1ac431880e52dda04641918a35143e355c50e56378926575426096450f7200b42b3869d141a05cc89e82490cae1734370860b0c5a039497c8467280601942f98a55147a0bf41da4c519b0e517c02d887f2dbe3f8c25f96372d1a1a145bc86311c261ed4124828300620434b7796a32a0a571c5328ae115c628d4527966718a25b52b77d6f12b8e230cb778a6515c22b8c5279667008a5b52b79d5c700ca049c1f882830f6a2044b7796f191865412b77c8c3064628d2b46c5db0ca619542a2968d2da653cab74ca591aae290ab1bcb790bb6179c35896eb115e229cb698b970d0a18c4b1b88110f6a0a0c018810d2dd25bb645a88b70abe19f43ec827d1496467c51856e994c65b9e5718cd914995b96573867c9fc7575426084650f661ee4b56802d00123f8c01d885eadbf361c02d96e49b0f016ca2f887f2a9a0fac6c387790982176c9ff88a70e661ed4141803102422e5c3428aad1c2e5b665328ae114f63f0c527545f90fe0d24b6c945f0ef222b4b6f8b7906120e242b183550e6a1ecab6fd4a90982176c6ba545fadb2016c43f871306925b9cb768791071e5ba4a5484c10bb65bbc61c945f0a8a1ecc7098652a8bf517cb6f56ef807600e4b46885f172e1ed40a782831e8e0d4ab76c4bd0f0e12ec5bc95f11f2a57347b78a58adcf5b6402d887f0e260d24b7387912dd252a426085db2dc25baca2f8c392dbd517e1c7803f03ee434416e80a328bd5baeb70869d2d1a1952b74cb7907b60c24af585632cc61ee49a988a1033e30aab73c05b2db25b9643f96e38f0e12ec5bc95d6adc3151434c8652adbf5b7495f800eadbb1ed496b95e8a27b1a7489e56d990fe55341f58d870ef2378c2ed84c09b0f016c66acaaf2aca2f6653583ad87fa295a02dc87f06922f6460e88bd190a0eb402d8cd51b0e3f640908d05114e233c3298563213a571c07296b1947e295c9e783b0a5872b4c5c38ad89fb3195432c86a31a31361e45588a706260c54ad78921a34a196202dc3ad10fe2f6445e9197190a3074389834909261d343188b111b0e) (q (ReplayFast.packedGroup 6 0x1a6c32985cd2af62aac6cc85f315393cc63388a989b8f040435296c09b7336e4262805b2dd22cd41ea84931b8e1df4b92800f23ee5302700cf311c015ca601d803902025c1442e83c7033e1d2ab92cdb9098a371c3be972529f95c9e185803f03fe098415f83c70e661934453572580b65ba4b838dcb2e47460401f5721a986230ab8fc68523f55c7601f93d31c760ab4449571b807e07f49e94dc79b72016cb7483d5166a371c00791f72e332a94b14d3ab1c45371e6dc805b2dd2124c3a697071b8e36c4b1494c9034e5c5e3848aa4ac53124c02d83492dd20f546dc97071b8e13143c495751b6252dca5e9707166a0c2c3a68aa52a3258a43298699001e00fc9e981fd260558a63a694bd2a322cd455293032c52003a981caa714162aa49818a3eac530c2cb14864d24a2532ab14d7070cae1b6c1df887b034a5864b144dc780b65ba4b838db9296e55d459a830b09261d343c68dc7001e47dc0e0971190ae5864b15570782021a7432b562ba7a607c401f4dc787aa1a6c32b81011b8e2d46a648b509b8f371ca815567877e0984b60952b2c55556e5718ad715c2286c53d8add2b7e57fa6dcc71300b60d24b748b3507aa0c2cb838f0b0ef213042b383c91b72559cb01830b2dd20f246dc955b2e221a14b8b960f2e295c5e342830b166e19341e3819f29965c565358aa917f2325452557118ef22cd438984c10ace0c2c3298657166e0404b7797112e27166439c970cae230c2c39a970d877e0692b77c7132b462faaab3c7131e16240402d8b350db65bbc34c95a317d6229c39b800f27a7559c01f4beb91422fac9094db991522cec83789071b7223949e988532c5541be454869b20de195c9a09460ae0f1c4c02d96e906161d34b8387830982153c1e4970d2e1e0c2c18e83a70c622abc8fd8685154e194c2e68b37030a29ac5548c7719022e1462b88250dde076c2bf813d080a227c0d28b05049225b418387a9000614c29ecd71127b2076caf453d998ee29cc9ec8a46ae2329d49ec8a48ae1f2cd4b01570d999e1e0c26085670e26016c59a83492e1a229c32988d90d46233c0078893292200fc15681a4ae1b228459b91490d465c2e3268b5b007d5c2641c94aeae0f016c1ea96e9166a580cb7dd6cf15595bae3d996ad10bd55ee54c957b0be55ba62b191f49a17296c5018d0b14b95abe66a80a89c2300f4708567784060d52b39c9ff195e2872b33c5db2cc6525c68c96458076560ab11c9c5143957ce53a8a4915a2271450a4ccdad5a454c66655d994ca2b5c50d8a7b138a293a8d1d1a3143d56765638a1314e6377c51653a3a37e282a306ca7f0c1a2a3a9bfd6bb155949c656f86711581407eb3b8ad49a0b229432c8a0d1a093fde40d8ce89fc7211c7fb487f814a00fa04acc3926fd016e43f805b012a22f47f187770ef6407c48290c987be54ea80fc87f1fc61dec3bb805b012a22f4b57834911f6407c3bd87772baa13040168d3f14ae2abc9388de32192194a938caaf14d60ff42f18bf30d0a003c32b80e525f2263c6ab8a0128f2292a7f1c05b1fc621fc04a88bd069249c49d184bf213a2e5448295618f0a54ea9d1d6af2baa130401693a3183e5762a4aca5707fa546a9d1caaf2c361e449c288c30d0a194c32b88a1114a588a938c05b1fc621fc04a88bd2d5e0d243a686310d6223dc47d879124e2176cb3986531a322abcb0d88c511863d3cace96f8a4e3215c38995d50982159c69f84e52c322abc9c283092bd60e2cb3188a10bc64e8c91580a523893f8e7f18dcb10fe1dec3bb805b012a22f4b57834924e224145ca83df07c20f8c2338563097e4d4cb3396451f2a0024ae38cd5143e024c8609560a4e322f447d9271203f176c25f909d292a573cb7f901f2be6280a80fd04f1442407c4ff54958bb629945708a3505ee5254ae78a4ea4e3372caea96672c8a1ecc3dc869d1022092432b80e524e235545018a612be7294451b840328f13f8e43f805b012a5abcaf987851fc612fc5578a570bb622f45ca89052dd65ba2680c2491a015ba62ed8b9522a65b343428655024200fc018825926ba20446748a6aad9b2fcc79a88c2abe722f4b57879111ee383c2b195f2ad5f1de43c384bb0f0642745ca8aaf2dfe58c440d96f92a8558c652b95a5a09e11966748a208197103451f409580b621fc06587770f0a119404a84bf2b4a5becaeccaaf22f72aa48bd96f6ab4b1d343c187770f0a176c31884bf2b4a2abc3588aa92bb258c44128c8118ee230c151857f2d5d569635885e716f22abca9895a4a0eb41d44f655a5955256946408c77104a2e1415195cd099e230cb57c13d042d573652983fd14cd56965098a732df227d41c08ad5116a22dc228922f0f9a057c33e559d8ade31dc5c2813d2a730a8c10b55318c464832a58c11708a9025602d887f01961ddc3c1809508ca5754260802d155e47ec34292258cae52c408251fb918645ec5544e239c322b6a628c8c31552231c41296f881970254232805b10fe032c6284d879b32292a628cd8723f631445578b7b2b9a57bc6cc96fe9b0f361caea8aaf2dd22abca9886851c46489452f55319b0e575432b95392963178c32951fb8ef65aba6c3c7790f0e361cb0d874d23f650de5868a3e9b0f2b8456e8ad7143654c45274b63a67e1b7a065c05b012a119443f87130692361c5b1877b2962) (ReplayFast.packedGroup 6 0x3912981d4c92a1e289ca6488a5114232dca6785990c9a0f1c0cf939e9c8b4c0c72254cfa99222949e9971b03b63914a8f8c77299d536602d85db045e0fb42f1960317d608bc3c6805b16a2176ca5b83ed2aea178c6dc8349001e5364a7c88572e0e58646e3803f1b0a08cc11282bea9b3124c6dc88a1114a178c1178beb00b6003ca64878d0bb60fb41a4874d2ace0f1c32688e9102253640d281a7046a4ab4a5f951f8e12467c52254d98e9a076ca648aab0e562b1c6328ad096a3176c11783ed0bc6016cb01822f17d62d442ed8db9098a1e24249874d29922a94b8b95231a2b588450c4b5197d608bc02d874d0bb60fb42f1960309262d425f5c5db045e131c01794b707da55d4262805b1b721df43c081d929b23454a7c97070bc6003ca928beaa9b308bc2ed84c7005e36e4262878103b21df4a5b83ed2aea178c02d834909265364b0185e3114a003cb948beb0e9a176ca928e00a0bf2b3450c8a3320be2b6a700ce01154953661178d159b72176c263802f098a1e040ec94b707da178c02d83492cf63454007422f8bc6003ca6c822ea977550440a88c1296b3db453b5365a6ca292a117c5e3001e016c6dc8713045e144c2ed94b52baa18a4a5d9707098200bc01688a52a3e5c941f9962b91fa374aae8ca730806291aa8fc5db2baa016c6dc84e5098200bc01688a106921e446e386992a02547c47254bb89ca5c1c2f1939d232e52ea117c5e3001e08bca6cd4d90bb61de426085672baa1ddc38985e300b647dcae897072dde549634c9524aba3176ca835271a4e22a6aa92d525114a5c4c32b5525914a1cd42cb81a5077e195aa6cc5e3001e016c2ed87790982159caea87770e26178c452834923ee3454a7c97072dde1a6432b83bf034a1ce439a96189a2b22944509567078e0694326873511d108be38985e31a2a08bca6c800f00b6176caea97070982159c017802d114a36e4a9283f311fa374c34c971caa4b176caea805b2e0e36e42608567005e00b427287911b8e1a6436d95012a3f23d41f954d98bb62ba411785cd092658da117c5db1a2a13042b384e52baa1c4c2f1805b045e4e748cb970729771e44b0188572c32003c6e3c8a52c5508be2f1800f0bb6016c1e788bd1b72178c68a84c1005a024c2b395d50e26229445083490e9a47dc1178c850f0a21ec0108dc70c9a42941e38261033e52ec06d8cd5007e4e7e554939f155d52ee1d28355155e4f66b0393c994d6100c51f4dc78042176c2f1809309ca229432b859902020efc9e9971b0302076c05780db1cc6178c4528aaf27b22a8c5548a6b18ee05944fa422f8bb6575402d91f7079e36e42f184c1005a024c45288a10692124c3a6879129f2371cab38181078e069432681db045a08bc47480e31022289c5548bab152e2fb44fa4d158bb6016c25d93bb0e26016c1a484fd0a1e1e1c25d87832976178c00788a51a2a2abc55393c923ee537cb8f86572a020404b8d53c9955e2294294865129b20f1c72882492c36388c37787a89a2b22944508d150c9619348fb9567078d345645088e51a2a241ca6c865701f64f22a5dc5e3001e1e0c25d87870a1e22943898db900b60d243a6951f29761a6434e970aa977143c02d86dd0db611b4a5d551f914a228434d86dd11ca23a40aa88f5102253648fb865701f600c412d81a503b6574473195191b322eac569551995b229d491d8a14a9b3229470f865126df099c1e34e45948a29c420194d89b73016c6dc85db1c8a144c2fe906f1ffe130cb178b35005e159ca8c936f001e176c50683d50616229c59d862f0e661ab401e83c92a3e0704950551faa1a1e4a9b7c30b0f1e4dbc3c792a10c5d54666dc85db1c8a144c02d85fd20de58bc26185671ffe283459a83d506160d24249874d2a625abc34c951f2d821a6cb74877f2cc25464a928de507920e8aa92c69b0d321a1401f97252c86069ca92970d159a53bc56d570dac6a22d42018a710f8e29d2b74d72d0f255b061a48db90bb6016c72285130bfa41bc18595311ffe2cd4b57951f0f165b04a794e4580b60f546dc84931c8a41bca6096e90efe59843a692ff955a2aa497f8aa4add336e42ed860300b63914837808529823ffc32c800f0f260c2c0e081f52e1939166dc85db0c060214007805b1b72176c3a6849306920f549068603010a5c9c83791f50ac6194c34284b9003e1e3c50685672dd25c448fb95170b2e5464b578aad0f1e0f2419995b104520d4c46188b529861f1c7228bf914e95c9e6dc85db0c060214046920d00b60d24837972b2e5e1df47ff84c32c5e28342b3800f0d325c9c01f888905c2420ab97c05b1b725cac2ed860320de0214a608fff0f2658bc50686992e5b003c18581c103ea4f4ab95c5db0c0641bc042920d2dd253047ff878f003e58bc5068699001e5c460e0803f03e20b7c199823cadd341bc3c594c1897247d2837c4bf23e936e61a4805b2dd20c2c1ea8b351b72144ca5a84c5098200bc1e494c10eee1dec314862d05e25c1c8378901001e0c2cb8886e10d325c9ab88c0d101ae502a837d06f167553066dc85130c520d2402d96e9166a36e428984c50e2652d4249874d29825c3cb60800f06165c1cb8897258d321b24b8e57118616195c1df964f03495b0634d91492af7228432954c18c5a0f542728b350c160c2c3c892a100ca580c00797072e22)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1d2c85287930406144c28b946e86934ea43c584ad271908ee5f592b929f22fac1a4805b090e1314a9185e10cb203ec97f84ad25720efc1de849329760f540058093141a1a6401f878b0f2607e41ea88bd114e583c36486d10e660afc11d946ea573016ca9184ad090e178432c80fb17d64bfca5d83d5098a124c3a692b90efe4e7407d83cf214a562c010800b01261a142f086292c1e52ac72580db118e4dbca7795252ab628842018a1caab706d45f689deaa4b28940da8a08aa47016c24385e10cb203ec5f594bb25fe131424984c929ce1df495c54bb89664e3295cc86100b6121c2f0865901f62fac97f83d51162131450684930e9a52ec2a784ad0f1e083c1e792b9273a1ab295cc6850ade1a6495c551f9186231c41295d0a977016c24385e10cb203ec9c68beaa5ff12d49c64beb80b6121c26285e10cb203ec5068beb0d461a6c01f959529764bfca7e55038f265366454966ea5ff016c2f084870cb203ec2628beb0d362834351803f2b2a52ec242884729b222a43a582032e321dfc249874d096647d472592ff15495366a8f94bb896e12d40189507108e0b6c44988cf1e230ef44534beb80b6121c2628f112b921a145f54f1180b6121c26294bb0eee3c429b7ca7117f229128e0c1f7057d2bd657a915386d60dbc5024db98b12165c4494cb794ea2fe452444c58bc228348a99502845f1efc555405b898a08bc02d8349238232da597d36f0c9e388c59783c704be09940188127001e36e474351c1a6de158c3278e2326de193c59783c72382097c0a7800f0062049c03151c1a6de193c1e3826523814dbe32c8ed5877e1ee2711c31726dd36e60a78062999f1a9418c810322123a1a65bc4c5045e016c329865527ea151412f810116862d5414696dc898b3b5443084c5199e5364711822f00b636e41a484930e9a32dc3428f090cb22834a9188b12a4a083cb06854f183e426c1df939d10f62224aa0803f0ade4ae655794c9118e2a94384870504fa230c99a82a72ab6209453a87e1080e4ae2aadcabd14e60ddc2038933164a25d40b19290aa8307c415f5525996e1a142628ccf1c4636e4249874d2b1653244619721266a1c240da8a13104a2852a91c4c51c46547e249874d2c9154765569517916a542e55287c7155132de76a84c5199e016ca6c83171c4653241178db909261d34b1793790f120f5c14683cb2a16545c65b81db2605545ea6497212a4234543844cb7a992542ca8e88c10e5632dc5164ed5898a388c667805b045e124cb2d8ed4a9c707cc1aa82350349333ea6c8e23045e016c1a48fd90202538c66787891ffe545c01f884704c207c416f82be999f538c02d822f29b2388c2628db906921d343c7850f199e32147ec80fb09262cfc423826129d20fcc16d82bf03fa5424a87d61f1c9553a642388f32c59333e02d822f26f20a3466754e380b608bc7ec80fb0202536418b80091c4613146dc834909261e343c585130a2e3b54351869b2b320f5c1e78031030212e4049946f115659c2a37d4ab297e036c555961317da538a76ac49328de4de2711c4c50e2653647118785199e016c117874d29763b529e9c2f51f713b5618b93792c9e4c0a667c05b045e0c5c4538ccf1daa1a8c34d88cf2b2a5c7276ac3170ca64de468c825b007a5442711c05b045e536418b88a70e2613146dc93d31c4653e41eb93790d321a74b8d88ae9c471c4c71187871daa4de4a5dc68523f62aba9bcc6530caa158c9bc4ed5862e1d3498181db19860f2ca5d94e920663b52a5dcaef2976586c46295d11756537e524840314e952ee56b8add15c652ec5d54e238e261d343c884bd0976388c3428f090cb203ec01883cb2c4e556a711c791062e1d3432a80fb00624c0c0ed83cb1202556cb1d961b154e2eac71153d380b608bca6c8317114e1c4c2628db91fb222ac080950f0ca61a8c34d88cf27a600fc45e81f10f2212f4a6f550f9fb203ec18b88a71156061438986fb0e9a158c68c8031007a15bc138825b260654440ed820f079628fc5778a2725160bd48cf833f037604e44ae893307fe0a9c5398bab14e9536602d822f11be3c24ac454b7807e04041e34e45824e180a39bc319114d1316262822f00b60d2439b83172c2e394239bc22f098a016c8c08dcb06921cdcac485630c9e2d4445183c7050600c4093803f029e56f25a8cb2f114d1cdead9805a898b08bc02d8db90e6e2d443be877f098a3ffc2619497166a00bc0ec8e449e231d3478852ffa9de38543e38d149e23124c97f4e4b959228bc50a8a49036a467a5a8c737045e016c1a4849316a2525c08081031e22003ca5b87812c5e392ca7c94c6a99f164c2cb874a9c9707d418b8699007e392c13082332c2e0afaa5bd49701f6124c3c984b9006251be1eb94c69e2322a4b3686a32b4600fc42a921296a31cdc117805b1b72124c3a684c7098a0fb40178781166a283432981d916a2003c788939f862e392a788c69929f23802725cf1127a51cde117805b0e26392ca4b84bf020603ec0189345114e1cdc007930384b60692725c77900b608bc38995d5166a1964722d345114e1cdc1df95e897d72aa464a8aaa96a34d1459d422f8bc6176c452805b1b720d24249874d045e131c262957507da52dc0178beb16a222f41e794d9190a392c3c4887b29920764a87800f260604041e3819f28de) (ReplayFast.packedGroup 6 0x18c49ea961b2c722c346c38a48ab9728941b28a3ca7ab586c5318a5314c2297c51b87c110d2230cae585ad0b461054209821693872abc38793d513861f9438e971d14ae07443f281c926a614fc01885472e6e231c342973b9d2e5ce659b8654ae6f0ff43f293530a7e00c41ee8a6aae6b176cb99c08d0c0d5cbe07c86549a0334041d753d5ae3a270c3f2878514ae282cb9788110f6a09249ea8a272e630bdc1d7572fa7aa2312b96c37b070a27827f0c1e11fc1270e4e18aaeae57057c59249c3955a5c743c28a0b0e9a2a9c52b8aa90c6220943778c81170a5284461857f116e22d42af87cf0822246475189c30cee1a52b94ca0306de28da387c70f00b55c9e87d8926ad5f0d741aa83912d5d5c76b308332ae1f586c46256618f7a4eb2b1dc8b515c556464458a8aa6b3152c59a4d4581f60fca445ca7d0ce22a02211c33300b61c7421181c9111610dc21c8d451d0f3a1c5a14d45a95e00fa445c05b0e3a108c0e481d106160ccc8fa83c91a8a221c2b6888b166e229c4678654911747d429b81c9020604041df86512bea222a6a2c33326b20f1c6a28b370ac219629acc10302020efca57888b11564d62445c785041200fc423800f057e14ec4458ea08847016c38e87850666272414681d3062e108c47888f32c5a03ec1e383f511ae10d495b8b972cf5108e0e989c9084610dc21283bb2ac60baca9588450b0a224a211c199062e0f1c07d81012c5a564401f86a30845564642382e1057d52beb6e957ea6b334ac01f531b8d464c6a67fc8451125108e42288e68667016c19984230e3a0f5445e8cff22a20a341ec80310a7e5c3a67fc78510f62cbe4e487b488472abc199805b0e3a4d64b0d84230386073445e94f907b200c4597800f17462d0a597c5e1295e14ec3668ea088470ccc02d871d07aa4d64b0d88570f22272459781c7033222f4a7c88fb07b20bc401885bd0ada14dc67f94cc8843108c210803ea6b32abc3c2805b06661c741ea89c926b2071c0cc88bd110e21ec44483d9006215b429b9661299b0c5c1e382bf28c14d663c2833300b62cbe38e83d51e09217ea668a2e8667016c199935910be45440078b2f168545462f0971c90bf0c5c8fb82672c7614fc2a287b5038e00c442f80fb2abe388a597d151165e557cac84b2fa2a25bac2a3864b0a7e2cbab8ec54709221ecc2ca96eaac7747dc13381a50a8a1ed415d885ea6b30cccae483332e3a4d6402d871d03922cdc0e48b4303a2195432980fb2c754d66199961b2e3a33fc9ac5725ae3e1e7a9accb5526b15c862f094af8caa194c07d853b00614d66a5797212e32070cb9283c7020603ec018800f0bc24d62b92cb37077e1952b90d4af00b6073438e571f8a52194aa57c333295e5c763429626a95f0cccb8e805b295e040438e89c91e0a0c5c1e3571dac3633faa57d71900b60ccc3c8828d03a60c5c00489c9078e0484b168031235e074c0cc89c90f22215ca57803f057e11ac2348d7d2a0d46be2ed8607235e17faa57c74d295d5c6602d871caa031b6c23686dca95f16d429b950109962a9c6408aa89afb1b8428c86de86672abcb8c83330f0a016c6be871d03a20f4c8fa94af0a7e21f42b64d7d9bd635f2b8dd0cb007d35f66be87b4ae330ccc02d97190e3a07440e48b3727e95c6619990cb22b61e1402d9718980b30143da57198e3a27243da8811118a0fd401f9713020222941e35713807e040432a50cb907a432a8adc54522b55c4678983c686672abcb8f8332ae175b04461563794320e144fd4333955e0cccb859636ae1b17fc303808b0c5d5c2e3a68aad154e176c329852915521bbc412879f0f9e20946408c77170a1f3455188c30546352c83c5707926625d416a4333ac6e176c02d8b97168617fc30381010c4602a47898aaf061653cc3a68aa7155231dc5c281db07ea0ccc1a956ef8e3a072459b56e9a03e22dab6ec541001d5b5e2a0803eac6f58dcb624d459a8a5242b60c825155159ee9bf88b6ab6f398cadb56378f0658dcb37d62b2cb717049e55649a0a200c2b1bcb430f0a016cb2496370616596ab30c3f52c0d596e02d88a70e3a1784b27c1c9001d58de3a6963707ea596c188964f155d596e557874d2c9e5c0c1aa835d074a0334062936eac9f398cadb951f11825792b24cb4311421c74329865501f658b40e881c92c7700c429d800eac6f398c55795b7ab6e58dc5c28f6d15a958de7b68adaa56f2b5450c8a79149a4adc519562d851a0fcab10c5e1007e040432d561f8b5a29fab0ec84711cd586651f8a5714d60fdcb0bd547144d389e7138f52ac27297c5328a5d14a2315c51b560380425b5aaf4c8ab102257965058aa7155228fc0f18baaab2b2a4c2d68a7cab1b28240f18a3cab171394af2557590722c0aab3c6ef0e59556e0f8968eaa4b2a1c30c8abeaa47542c459551faa3e2aa2a37caad155630ec55453d1ac4e2aba9e6c30b114d4c4e521867114793cc67988abe9e2f4c4c70a8f171429024e5438a15145e563454c405b80b6121c2f080930ca54dbe9e686dca5ff0dbc51e52b991524f4277acaad26fe30ea049c05b0bc2121c50680931243002c4904bebac3a296a399d55911690d264568ef484773254af7409380b6121c2f0865901f62fac1ea800b2976024c97f84c5141a1214249823b0d461a6c01f93a9069222a442a91db2cde)) (q (ReplayFast.packedGroup 6 0x5d462e188fd2e9e1fac828574f806205e46be574d84be3cbc58e800ea4cf1fa4ba2513fa4ce22da879c7db21e64dca78cc6e707523eb40da925b0e122c8c493892b093a266c78c8eed227e2442ba5c6e72506230409e9117a22e1ca2ba4c3d727e95d1e47b926cae8b14fc2b65743933a3c62914c67524515d060148b2313622c142d8914d0d855cfe2ed86210bfd32d63a68493196a016ab9bcb230b6219dc0b186c083ab0a040ea5521a4b64582001c0031551490e1c0868f0d1a2304202900100d624dc4e081b304f6247c10f89d3002d01ae347806a9e3300140ef84d30e590ea625287db0e09000e0018aa6860f307c1ea96f880070c1c11994c90f1e13ac3a688251df2000c46183a9183e2814769c825294e32045c28c570afe101409e8037126e25a44ce81eb08fe490a1d4cc591431000e66d831d299213ac3188c7719022e1409e857f03be078c0f0882520da24dc1d4896b133a33a423f8003113d0ea609e857f03c6078401b8937131a267420b847f0752227a001c003004e094478c447f8afe11fc26943a9860a0ea4769847d16bd000e4b6896b00053be61198aa4982315ac02d4b1f91fa05ec608430784665324430874d2a4222c41838ac915a228bc50a90bf036a0dec3de805b0e125c742ae8a99093a463453a8b1f1df23f061e78a5e963f0dec3f089c7139a24bc03a8fc1163e0c928c6c1b506f61c2424e90bf0aba4634b9b882f2e82101cb9f574186f624cc4e387e10046433c17d81aaae7f48bc3f089c712665cf68a68450ae6f06d41bd8709093a463480087290e56230c462857f027a41b47698f57227d0c1e1838aa6ae3b43acb18c0650651575e09f811d02f90c1ea908c1f060d56de4618c810afe31dc42c8c67170a04f41519079006e2c147958075131a461c20b8f5719490c1e412952104661e3c3a688c30d0a0c1c2ed84430caa220402d85ff2b2743ac3128f12860f31dc5c282a3104a230c640857f1cc653243188aa52b2627fc5108a2520da342480083fd18ce25ac4b68f57113e000e18380030a621e7c3d487cb2119564e151813d0afe2164ac98a05141224cc01b840318ce249c4b48075230e07aaac9c859054615fc6f490bf036a575aa90c2330e9a548422595b715aa2b3456d8a192b3628cc46194a703c2078cac98c80ab6f08cca8b499391861ca4462906d08ea264c2535593970a15fc09e8de917e93b8e4178ee2aa4308cca64874d0c6256dca908ad5159a2b6ca898a791432564cacd8a3318ee320468a83a7080a216485f857f2baf41b438487c912d625b423a908d0a622d7aa90caa92a4208cc9f5882511861a142ed8aa52b0f5c7c5b255218e9a08cc731952118b22a92a90d4c9159228bc50a8a99116e54840da943f8bda0ca29f5cc59158d4546a1f89eb0c3e29f2864d43506ad3cd6529861314a93086aa693ea96270e041c189de866702148754233955e1c3c1198c210fda1c740d38b1322a20ccc86481cf038607349a9853f172a00c409095871ed23cd46268a56ab0f230c3429586a1931c3c1198c210fda1c7458983332bae462c86455d78fda45ec4e487b5102258c28bdc28d0fda575a610c2330e1e30841ef917b039e0f9c5d2871ca2f73084119917b2dfb0f9c5d2517b86662c4cb878f4f18a21e44610961b04661c3c84e88bd120a1ac42de856d0a5245eaad2ca55270b33a4534517badf21d34377813d0c621ea4640829f222f15fc10b4c21a70a2c4c1998233222e45ec610970f2c4e0fd434288bb2b495b7656c8abf1d2221a2ad2cc210e1e0f8cad282250e3956968c292f90caa22844528d4088cb119450f517b866645ea88bcb13066608cc3a6879109d6445c61088fb2a75445eb0d8e632bde5bfc461970f2b4a04f4b7e96f90546280c52886ef0e520b3c844857f10d611542ac89330d7240ba099c2fd2a8e445c099804b161158e65258a0128f228e29c2cb1306664e12b09cd552c2541fe01d869d1a390cce11993b506652c4e119870f0fee0ccc589907f0e3a0744aebc1c926a6558629f909ca0ff08cc3fb8333183e45ea589c23320ca1fdc1999560846708cc5574afd8cf619e449349c38c4a2bf2119c2331626270a6c3c1cf20fe1c72589c1cf0e1e2f8c55649c39b0e08ccb8e89c316261e4287cc0a3001d2c4e27590f9155a2c4c4088be10f6614fcae18b792d99570e460956496271c3c3a688c51186103c208868515562c4c3de91510e3a07440e493530a7e5cec01850f9ae1e2ab4b138411081e586c275874d1556570c589c8b310d249042ab86b3162643e278ad72f00612bf62ed8afc84675c744e182330f0e5712119d71d138608cc3c88a570e1e3c5455695d70bc2178c00781c317c53c564628f1505ee3da2aebc70f2e3a270c11987912c72295c1fa95d711865b347b4838f116a2d143de837d22a21c740e18225001e0d4c05189ecabaf1a1491e88b50f7a1c7432986550386073429f95d7001d2d1645a8b810f7a2d12b1cc9c304665c74ae38d8701963c52aebc0f900613c564628f1527ab22d43de8d009b0f5c7452b4233ae3a270c42b95d70e9a1e1c6c393d52c361c3c46283f507fa289c556962714d60bdc45a86850f7a08cc2f0871d03864fb2119c70f0ca6195407283b504921c740e182250466461415f814700b25b7401f53d594c629846cc8a5e9b0f) (ReplayFast.packedGroup 6 0x2312933c05b1dba1a140019267180b00c491e8b4301f6003c1338c051c45499e342825f163a2d0c00781bf062e3cbc0d2881103b6529a80fc0150ab213da78cd1f51dbb17049334e51862e3942647cf6d13631014a90430780522c8c4d88b050b62323a026c20706a5000e77c82330f1e000c0268c01060e1f9c936805b213a43ac47b812700620f5ca9d430784661e3c001804d180221841838edd0f7a22044418daf203e3c64a5cc8b515a93c66119878f284e3e543de874d0dce52e49e58cb51e3152e650f90bf1405509e2ed9735011a552280fc6210dca048c7ef4ee3a6e6567276ec30704661e3c001804d1802016c76e8a131dc628b40da837b2e393b8e46391f516f25be276ec74d046621843c78003009a3004183805b1dc63c6476e8a19141e407c7ca97371405407e27589c313be18746a590f325062f94ba082712e6a00c276ec74d046621843c78003009a3004183805b1dc652e47ca886118023c6422584eb2a965cdcad48a1f284e0decbab90f31f5a407c6a580b1125e3b74495573798024f2aaa5d3cb14b152e63a6805b16f23c6280fcfad21e62f94bb889e50c3a352cba04f1989d6407c50c8a0f140a3c644ef89c31cc6230c41788311eda43cc203907b2eb5407e2f384eb203e398c461882f106252e45378a2114f206d46a590f520f65d04497892b0c3a3b764bd891f002e3b72a5cc8c70dce1e542038b05126625044be89ab29722b0c5198d15217e3e9cbb2855d05f61f8401182c922ee274c03c54b9a1e63eb45919737145222dca1fc1b524c30464194501f89d6270c5f288c72eaa47d48798fad203e29bc9218a50a03f2fcc52c89e51e3332f430e88c30cee19d4417883120f65d02771c05b04665cfc3c7430784661e3c001804d18020c1c5534c018fd214fc2df85ed897215b2183c003009a1a1418387eb172e2b943738cb521d50c1e505805b0dce08cc3c78003009a1a14183874d0c625d5c2f6844b279630044608729195e2ab47d690f30afe04f401b898d082e490c10b4c01918a30047ca9427143e29647d68d4b0d1e3b8a600c8c5102230022f6c74d2eae08cc3c78003009a1a1418385ed14f229bc7d690f32eb917b602d82330f1e000c0268685060e17b478c88c12ded3c661c088c5102230047b6942698031a144c9cb97247a0ccc87595fd2a9517b63a697570dce08cc3c78003009a1a1418385e709d617b446091f5155a3eb487989932eba3e9c0da8a288bdb000c0268685118a2044930974d27ed0c1e2ed8621172e47949b796e1247a220443d88fd023a04fc02d817d24de18040d9c07f001d013600182330f1e01340d98a13158e30043f3805b0bda5d1c46383071f2a4eec52e4c0198021fa429f85bf00b615b2600cad5152e13ac430874d1e3229cc6008abd203e183c6a58c451186231c79f87db0fba0a9cba04c0197c223f42e197510d3a1a646004f1987022fcc52e91f5116a22dc51691cf036a50fc38441b3809a08cc001878f1e321f9c02d85ed0366231c60f93bb2c6506ce3f3805b0bda13ac430874d2e8e06cc5048a0f0c1e283c37388c317ca20c4a86866f0ce64274ba08f9504e252e450141b3ae8e1f9c02d874d03655d961c08320a31b15cc39441b38bda06cc8c68c1f14d146365f993bb14a906ce2f684eb231a230c41881b28bdb1f9cbb641b397ca1b9c43097650c1e54343378673213a5d040d98fa70bda2e5473183291441543635f86bd229a24cc4d585b1094a1564382518d8dce1f9c458879510c22fcc8c6976d213a4eec50f4f1984663c64552538f865201cc0b44f1994164e3c02682330f1e3c64a868a9caee343cc7d68d4b2edf2f9475188c6aa1b13ac4308a93118620bc8798fad1062352c5749740a487352c7514f19a4864e3c373804d0466000c3c788c3105e32d4a868f190fd25db629f85bf0ad93c66275874d155a3c647b78b7914515dae52c9767a4b63a8aa86ca791ede29ba921d38f009a08cc001878f09d621843a6975724862a74549907b21e62f944638407160a24cc4d59736a487112c48188611186490c408802f0fd214fc2df950d11260aac3db538f800608cc3c785c32e860134275874d271e230c5f288c72ece204454e8a6921e63eb447e9769021a3a8c9e58a54aed336bcb24576797ca29ac5568f1916f2289a9c7c861151e490e22586e70f2a231c9c78fad24854e3e22597570dce1e545f288c70356490ebaa918d146506ae8799520809b08cc001878f1df24e3c5538a0b009a0e0460f8a6a809b0134547406b87fa5d2452a406982ca187493f86c50aaa4dca026c74d2eae1b9cba384eb10c201ac0118027138206cc13d8fa7043e127492197650d1a1a3c30781ab1266174c48d801700d217c435a889f009a02e2bb2cc1f14dd490e4e086e711621e548c6922f24865d94514406bae8e01aabb2c3fd07aa29629c7d38f154d5d8e7a888c505320a8c10c57518b865d0c47e975110765d8641e803f2ebf05cc37057438fd2016c933538f94164e3c77c82330f1e2ab45478fad00d71d342758aa32eae1b9c346868f00d65d0c49b575d8d1a1a3cbadcb052eb3352c591538f84661e3c77c86e7000632d49c7575783c220c493b5755a3ea544aba9c55f0e094e3e2e192670e9a4a0c35886850c625d2c4628bbd1022085c8a69751271e1a14ba8845114d5))) (q (q (ReplayFast.packedGroup 6 0x1b9c4e38a8b153a1d4c5318a33192209f49f949c78f2a271c5f289cb14aa28944e8c2f721e622dc83d88c71f623a8c4b5811902260c9c0d796be93971b9c5f28613094632448798c43118e1f74a869767143d271e5298a7d21e641ec92d976e8aef2a145638a9715aa184c83d925b1186231c153849f124e274441985810aee340a24fd1df1132127a0d5caa50f2a1e2410788610e9a1b9c0d58a8b153a1d4c5198613094632440db81af1396157c3f089c7139a3bb4b8d41ab8dce1e24430874d035618349418be526de2a3c87986e709463244621827d2a1a3dbc514536fa6de29f20d5c7890e9a471c9418be5118e4f540d58a8eab030ddca2ec8b7080e19f401b811728b906ae87986e70c26128c6488c4304fa06aca8693cb1441543692d81af124e3bb444f94c3863e17ca9eaca7d20f606ac786d3cb14cd3b763ca8c050466000c3c488611dba3c3456a8acd15162a743a98a630dce2f94648827d118e544c7d88f1912fa2b0c77587e09e1b3b74602823327aa3c3454b88c72df23c64b7453d5952a231cb198f191ede2aea78cd1c716f13c3676e8c051e322f9478690f3118e4f545498a5527db41ec92153d5918e43cc3738c430fba3dbcbb54f0d9e323b7460291c727da00c40868be51186231c4188b7927aa3c3452a53d58dce43cc62187dd1d464f529f6c27117ca230c463883107b64f545f98a6921e65d9a9eaca550356294278ccedd180a000c3c48a531e32471c5f98b7914cd471e2e097429e3329f47b78a809dbb08cc00187891dba2a2c54e8613159a1d4c56a86e7192209f43ca8c0510c22f944618f1910622b0c77587e1138e2734499892f229a471a76ec233154a2a9c60293d51dba2a3a78cccb51e313b763a686e717ca32d46219283118e1f740d591f51ede3b741e48a6ea7ab000c602878914fa1b9c430874d196a4a0c5f291f51dba18349b7d5912a1a2a0297bc4a325ed3be62fb85ef00ea31aa602c23300061e24107874d0c623014a648ef9158e530c5418ac9159a31dc6408b85054615fc83684cd027a24dc4b5896d12ce316c0c781eb081a40148464ef9980a08cca6480030f12083c3a686311df22b5456d8a8b2b3644be63b8c81170a0a8c2bf906d099a04f449b896b12da259c62d818f03d6103484687cb04ea1c1a77ccc05274126b6591891d135a00548974c058d0a000c3c48233180a1ef444088831b5e3be49b78acd152a5b84ac04ef9980a36bc3de86850466000c3c48ef926df176c5cb8653023e407e7ff90ea9df322d43a94c059df2407c02d8c050f2a1a140018789041e21843a693d526de2b545458a9d14c61b9c648875304fa4fb418e93f385ee06bc4e5889f1dda157c4e387e0a7db2a745458ad50dce3244309875304fa128c531879510c24fb456193f31cea596477053f3913a42dc0c3818924ee23041d753ed953a2a2c56a86e7192209f43ca88610c621ac476e93ed0062157c0868ee0a7ab50ac2ed8b970ca614fc01880f501f254cc007536f980a407ca15868500061e24107874d2d0a4dbc45b970127e6003ca99812927aa1a346a586710cea2a5c941893320f6249a9eac631157a5c7417b974b27a94dbea15805b0d0a3b7401896f3021a1ac4342874d2e6e003ca99816d01ea4dbc32a85cd114222943168a2705ee227c9ea86e7081a5be469a8a46ae6f18c452e800f20f643cc9419533124e5d2c0948bbd12655a1680f80032d0a59ea9f9c5e30caa194c07c93f2aa67456ca99571d8c1a2af45408a93001e1b9c87984a3030a310c5bf87dd037242dc4b0971bacb224baa15c00d28555a1602d86851dba00c4b4296f38bc65cbab42c685247a016c76e80310f12003cb42887b10fa5b8636d86e102ee18b2b42d15b061a07043c4926f02da4dbc3168087254156c60079533807e20f4937501f8466407c5524c978a8e124464b8e34a03f08cc3428c05203e54cc02d80030f122e5ca9f95b100a643aaad8cb97247a0b94015802f00b60414afe8149027e21ec1f584710736552e8e190eaaa7f176cb8655338bb600bc5cb923d2de6560c9aa501f980a1a1480f8aad0466000c3c4923d05ca00ac017954b001e178c32a865301ca4be407f85451b6654d42e295b121a2295ca9f9532aa9709747978811116e5c045869313187207ccb47501f980a000c80f86b100561a143a686312a96178c32a96e101ca4be407f803f07d64344ae38a571aae0ec4ba58a46aa971a1491e83eb11fa003c797915b10fa5d8280fd01f005e2de280fc685247a1d3480f800f04ba0c34797968f1022076c46292772df1407e2f186552dc203fc01f8db32d09272e56a8a8b153a28cc3738613094632442f781af0ba617444888eed1b3a272c48d85f70fc201cc80f5549802a13da9f6cad515162a7453186e70c26128c64885ef113a42dc0c3818924ee23042c18831076e04dc10b4c058d0a08cc0018789180a1ef43f593f717c22b343a9cad515161d4c54e5267824a1b82602c233154a1a1460285db172e194c08085452e3530163a680030d0a3014933931527ea552413393ecaa9322943da87b910221944462952187ea0f1a98ac54722b6432cb105267a47a2d0c9338a972dd22b52933c25f001e0c5c797968f10224c52602c05b0d0a000c76e9267180a3b7412f8b1d1686003c18b8f2f2d1e4f2c40881f32ba2) (ReplayFast.packedGroup 6 0xc8c03a8ce9118e2ef44df56f190360a241468d5d03b608f4b74c3931975341660892430466000c3c5874d15a628c43738cb52dd2241445e87f51666049c8758d04add3189c68088bb0fea2ccc0bb8a610dbe1a14b664d0194ee51749dd8d0114c15a1623a9613a65e249aacdc4031a0d56060d38b7d14e628b46268a5caa1b08cc001878b0c4e1e3400d8bcca49702247ef4bcd90361d34434859b0e9a1b9c40d8cb5179934165698a7714622a6c53086e706ee0ff417b85eb113e06bc7ab924b139534061fe82f71a01304692183df2486000c6088905269a586c1ea96f69823490c11980030f1613ac3c6820f0e9a304468294c92c363b4c1ea9613118a31441c591c51e9e1a148b0d71f23fd341611980030f16490ca868cd3805a4272608c74d2b025434a64909d182242742de83d52b02006c313851f2b2215b43de88bb19a6458471485e11a0a598c95055918a6e14ec274550d8fea016ca8655818c4e0e6404381771b8554369a6909d117651762de97449da7586c5698a7715b23b4c461544b9da6336a9f9c9d927ed490e9218aaea7db24ac0c5895f03714f5618f8708a6df32cc56a531fa0e22b02981c1f1289519fe01489b90cfd47162f085e323894bde13381a4a52f19d4459526799662b2a86acaa721aa2a92921d243154d3fde4f289e71fee27e2921c233154a000c86a51618b7a1b6a897ca9b20e22a7286acaab20e22ab2035cb7f036e01aa84bcd171179402e2e980769e1b189490641df83be40045eb858109a531be7768c6f12153b9e17d89109d0f0c5c981400380062aba636c001060606241d783b507f603ba602c2ab11252ed64419267178d25f61418b2c8d9f0b8441e86ce928349b445e8bc71a2e0484a4b90ea91f306d41bd8320910f069c19445eb8bd6227a0d5c0090121000e1198003154901ae17b81af25ee31b444f4003954e01acb85874d0466000c3c4806b2992083c3188a7f2c0e23048978aa880d701ac0d5800304662a9444390d52015221e3f3805b11f222f4875888710f6049cba28bb5006123e63c490d50e9a1f9c02d9161212e23e452a8bf3180923e63f3909d118620443ca8dd10c1a230c418881117ca231c37388b110c23c342e28129160a25044be8ee71d0e573417488f8a2c343548e38b951cc3398452b50d58fce016c9dd90978a7e15b444388bca01729745f98c1f14e53c362e2860d118e230c418881117ca1b9c45888611e1a2fcc7d8894112fa3b9c7438b9514cd3b9e5408a290b4e128c7734f0d8c1a294c01f8c4319220b7c13e88f91e193c66728800e9e1b296452a8a511dd647248b04ee7913e4354384406b846606ac001806b15493846072954693970ddc227406b8d0a38443c489cb00d538463f3805b0bb62e5c329923d117a43ac29f887b15ca57f41eb958280d72a9c37397470e9a1f9c3c4806b0b9a22f444f887b1c1e1ed429f8283213a00c41ec89d194ae0bdc51345a794b20bdc514406b8dce1a143ca88b110c2194c2d389d10a7e23143949277213a01ac1518a271546324483681b7128225f47084edd8dc2325e09f803e93975d1c57845a78d0a194c29f909d0caa03944e886e72e921e5445888611182160c4188c970d1e272c6488c4304fa24b448c8b051df625144e785a6939729544e58a249d0f1b9c6488c4304fa384677d85a6992f2964aa38a2880d701ac602cb9514d1169e37384a31922310c2f785f70fc2174c7ab80250b4e49fc0d784f7016a01da4e8c6850dce5d245408a530d1a1a3c329853f213a288c17b889f1396230420787291232267c23f49cb85ee3cf20d5cc05035647ea3a9c117252115de1899296835708cc552875303561e5460280030f1215dc55385db0dce32d4b868aad17ca231c87989cb27da295a4e5ca5913a228a22bbc753180a231c1fa88c3102206ac0018c971396544c2bb963c992f0fd4b5085772df1272e8e386b1118e0fd446188110bce1e5410788610c621b9c5f28cb51396325c2bb8e1113a2295a708d6f1143d325e8798be51186231c1538c9713a241ecac08a50992f3b9c50f49cb8bb617fc875808d1b5e00c44c982e52b411d4e76e89cb035630143a6875315aa1b9c65a8c970bb6230c463881107ea3944007810306322d0c8488e111d0e3c340a7931f07e5325e2ed8547212e325a3a9cedd13961d4c0d58c0500061e2410788c310222bc47868aa71186231c15385e710c218c45f290f3144e41ec78c4f0d8bb63c349e54f199e32402c499840714d53c66ac08a6e9e1b1fa429f8659077e1eda4e5c1ab0bb6000c3c4823313965c3276ec1ab180a2ab455388c3102243cc83d91c70d62179c31888b5116e1ef433e810d0062340e12f87b49397016c7ff90971b5d1d4e60280030f122a2c3a989cb1446294c542879517ca27424e5c78914a62a1483d8be5118e573478c8a81248619d445b475380061e245458a8503563014430875313962a04879907b1a962a045f288c310622bc4ba049cb8f122a2c54286e7238e43cc65a907b0d62288c54585e7041e21843188be51186231c41889c70c4627a41be945d1e19271e2ed85fe8ea7176c3c491f50fd2471c02d970c8aef0e3c1748789238e23f4238817902e605ec0189769003e0a342dd823d03ee00fa0d5c795180a08cc0018789041e21843a68edd0aee06ac55287950aee)) (q (ReplayFast.packedGroup 6 0x10ec50e54279bbe282247cc2f711f2282a9facddf14294e165a988ab265d01ae00191031fee25043a68ae9078653249a8868514ae51c453f8aa5151e2a8c5138eeb00d54d46001910325d63fda997c03b007a211421f88e6a5d74bac4508442a5d723844398c84a5375b5c2a5524385fa0ec28e3c43b11c5440e00188eb1fef2ab41e195169c3322dca7688b50f8e38627f7ca7914c628cc7c9c3771e330bdc8ca4e7182f21b826b7c39b08e1340e21b8f1887870f0c3f39660999f00fc441c8ab25d50f0e4418d6f000620e444188f31a0a0f0c2ed805b1f262c445d6869b199e00fca7485190bfd333e00188f310721e3c73882e911252eb62ed897d8caa560c303488387862eb44a0897d11060faa5d6c883000623ac1f5897d8786176c001897d27ea333c2628b110d4a56c21e1c0031072340c3c483c311e60ba44498f93175a39c673886a30b893e4e0168fee9ce320e447088e726a2456c7c94bad907223cc34d8bad262e239a1e1c003190a5b1400188391ce21a6c8e383c2898b151c2624e71800623ac7fb4d0380061e3c6818d6f183e39c447988391a0a54cc3da934f11ce1a6cb624e71907223cc68290510b725a6a6b7c00312fa0f34b844d03800632144418d03000620e46b791032636238447186a50d3600fc21d8e70a207000c7fbc8f12d8935be73188ab2d71340e4418d0300065c2407d8d6f0006490c7fb86a50d4620e488187b4a48754cc21c8e22a207099401f4d6f9142456c8658d6e9fef000c8a495630a8a2cdc32d4d038006340c01588392d65340e1f5897d800620e468148839106176c4be8daf2e6a509c7ff955c92fb220c02d9735000625f47f7c02f2e1125f6018883912f93be6a1380309da74c6c9954d05885e1a9447349db8bc2276a441c88300063414b624e71acf655ca734ce472d7135be01f86a50ca93416475934c9a0328e45288e69140931c603e800e9107000c41c869b11e2471c872888316f231c2441c8831b5e5b846be811d0ca931c647888390d360f0e47088ab21ca239c9a8955f0f6a151c32a95fd078610fa608c08924952f3640f9277052e21aa4bfc81f10c63fbc582492580da2c5a339c7d31df1000e0018aae8aeb04b40b445178bb622f41ea909d0ad61594119d66321d5000e1198003154912664bf897a853b2274794406f8dce2df458b870480072a9c3a6823300061e343c584eb1822341414e87bd041e18c428b961b1a0235bc55584990bce176c5e6857518e200944fb937313460df40b0806f0c3a11d405e84a7003224944cb4499ac361b9c5e6857510d2126433986b319b62a626b7c74d000608cc3c59243182234143c684eb053a145cb0d8d010f7a083c3588d6f0aeb15d4012937310d2268c2b985af08ea4cbc4d54d6f8dce13ac769944b0c423f7cb9f83cf2ccd3406373929a8a2f1d3411980030f1a1e2c275924318220a743de820f0fea043428b8d6f179b206c2ba8b7d26e621a47f689a3036e1694b42457590362df49b98869134606dc2aa85748a2f1b9c3a68a311ed2145c514870710d63c746ae827913ae5ada28bc4eb0e9a1ac46808a250c425cfc28b8bcc9a031b9c383937310d621a44d184a504f215d62b9901c8933586c10791032c3628c45148a2f1cda28946ce8c6723fe21ac4d19627170a435c873902712da41b214ecd051822490c11980030f1a083c3c5874d0c62016c68094c92c360a745698a2d15a21efc6328869162a230c63885550aea06bc2e691ff113e439c23b82fb1ce10a76b0d84eb270a4a6c555829d21d63c4c5cb868520650a767fb961b053a1efc8ff88690a52166c2b68b94853b3574b0d89f7157e2a641be829d00e6461cb0d90332e1e435c359868f0546390c24c5385ac3613acb9f929b1fee464e47d88bc9fef512c4d18d5d1fee0df489b8f73270a2fb424e903323265c3aa25d61b1da62a6c225945ca53728c451787bf0e0e069c63888a50bc2178c5b58d5d001e2d761248b5ca207512c2258a8f28ba0a764d18d5d253627c44fb860f0f7e31945b58cdb170a2ce44eb849d053a440aa2ec9f915b20df4adb544b9da6268c7fb929b270b29a4a258a98a5370df40398ca9230e3d5c819899b08fd3fde4f3944b13ed3406553805b0466000c3c58d010a7e4a6cba24d018466000c3c592431822341402d8b951a02517473f4d019a0239fe48288bc9a035cfc9dd8ff71a02206c2328a5705ee39fa680cd01146139fe7dc93849cdb28a430e89e09ad7287c1be89e49a0b34145534c71a3fe32542948c709a0b39fc6b7823300061e343c58d050736006c3a68d5d03b639b440d8d6b16f939fe11980030f16490c6828b951cfe14fc02d856d253716d4b754d6f80062aaa6aac6250bfd34165538a6b0466000c3c6820f0f163414a6484eb0e9a512c5544d059822490c11980030f1618c46828d550f7a1fd45998127249635bcb85524b8bb64a6a6b7c23300061e2c3c68c110e9a560440d801b0e9a21ac6ae924b1add35560018d55120a22f4921550d851a0a2411e524b90365ba26aacd051822490c11980030f1618c43138d550f7a1fd4599924b2a1a5c2a6aac23300061e2c3138d050f1a006c60892430c62016ca2e93bb2e7e5c2c40d96f107d205dc09380e301b60e4c04b8d5514a2287cacd8a36ae1729cc5168a972df229741bb96f385ee) (q (ReplayFast.packedGroup 6 0x1ac01f9685280a1c748d08b1d2d5e178c00781c92b03397445b9701168a5602b57c8a7033a5116a22800ead0b10f447289072d0a22942f085e31a6a13a4007862b003a147c97a85c90fde1c740cc96aead0b229c91e8c389df3000c116870f10e6213c428956f007e501438e91a10f7214fcb4281d11df15a162ed8f8b2b262e5ab11ca57168a289aab7c22d10e61c3c001884f10a201ac3c884e713b600fca02871d0386003c2f1944581fe1952a02d0a30f5603d432b535f839a3c82439c87315594b7e5f0969c876f03941db487390e65b1294dc3951b0d236e5f0929a90e708b4035870f11b62eb42ed870f10e63e2c5cb865321d6189407a80ff0a523c4c96f80310aca14ecb27871ca5bf074438e87bd154e2aac8b0caa91c431bbc71048738bb63e2c5cb85190a0e21ca46dc003045a01ac28d870f0bb65c3451f8a2706ca2d1452b487381ea428c4ee97452bf91ec6851929a8a3722aca0288e8845b2ab4001806b0f16146c11687b110e6204439996e111b62394450916110a200fc0b98d7ca2c35324aac97251551236e15e95f890e700ec2c88d7d2a56047491247b1800601ac28d88e711c222ac3d896e11a0a4b7a3d8c0030a3643940358b1129891cce45588e5057a515a116caad00d645840358873288a588c001806b0e6622ac439944510a200fc46d88a31142146c3c6935f247a2e5c32980ff01ea04fc29f87b1001e00c4171968f045a11c29afc81100d61e2c3c6874d2d6648f45cb865301fe03d429f87ab0f62003c018805b2d1e17fc0ed862524ee4fa45698a7314ba4d7c52354458006146c473956f2a4d21ce01d95268e67146c035800311ca238415e87331c32213ca2b95f92dc11cce001851b11ca238415e87332ade00fa399c5db0b22194a28dcaad00d646ac39980030a3623d4439806b0f1a5a1446a88cd28895bc601f80a5061248aaa22d6e1154a2144408874d0dce49dc65a872903b6132c4ed803f18720d549159445046a003c0d287b119a95a16001851b11ea01acb4288ab2dc15ba6596828307dd5b869d796b39596296c5388fc314895a16001851b11ea21cc0359684ad37050c0a680e0ad0b23a49d78acb14b629c47e18a45265351b4994449989320b42b3dc8b32c532a94945c7d11555146e556806b0a3645865558aa526fe332228dc06b0a36176c9458adf15aa2b3456d881322c1588e42d80392a4d4a2e03594c50a3701ac3c5851b0c422e5ca93813f0dba143cb9f451b955a000c035878d0f1621cc48396230a3646ae56990e396162b1a28dc5db0e9a58a44088851119a00fc91e8b9721c603fc07a853f0f56003c018805b030a119c1ed85770a36076cae392770e562b2c55d8a4514565844b4c86f1201a46ac945451baa1a146c2ff562991d2549c91e8b972e0a03d429f8031052257f2a93d5271759588e98b890690e72ab403588730e6534062db803b0b3254ac9128507023a1b72439c54500d600ec4398d012bd30a444074d01805a4892439c5450006213c3d94423908e10b4473406b80d6000c6808ed310e61a6cb6280030d363b4c3c187850e1e176caf48423100e17fc8759315811218ba439c06b1a02000c98a96292c46108c439956311cd58a6001806b1a024c54422962321ca108c40380fb0ca9588e4408422a62b20e43f293150f6a099cad94d0180d6000c76980031a021a6c03587830f0a1c3cb1496c50bb61a6c35286a32c465c342ed92df21d617fc31780d501a2022423882e707e1588e34d85db0d465c342ed967b11564cacb1155e98bb61a6c41c87e52bd21ed2b14c0031a021a6cb62806b0bb6000c38787850f063404479869b2c525c34b3dce632b8e46548dd56298006340434d806b0f06176c387878511e6235c46795f52c47176c73190eb0bfe18bca2a80d506ae0bcc8ca8a26abd35c346f54d0180d6000c6808ed38fee3212680c06b0f0a000c3a68ed32292340447388392bd13b7676e8654aabb19c454b4d01800623c4b6280031da6452400188ab00d61e143878783114223c4440871d2e1a3974ae381a711e634048758065064a287c50e83f71441340600188ab00d61c3c440871d034e23cc3c295c71cba2e5c87580e500ca58a41928d01143e588c4ff4ed3800601acaae83f50f0a3b4cad8562994ba490c5234ed391563b4aadbc5370061563652a958d178228f2ad8d1b92b3b282cacdc36f147d561e41c87e52535557600188f12aba5b12ac0ca250ce228a2aaec06b0e1e4fce5cb90eb0292560a94dd55f22071ed47fbd1a10e3921f62a293f287871f9c642406b954a3fdc001806b07865324aae869b183e4a6c2128aa910fa1e24881529b800601acaae8ff707865324554887d0b861e24479869b22060fd434d8c150db6189c8a3ce47237121f634d88f32c5621f42e085bb21ca34144738653085a4a6a881c8f30e9a4524450910315aa451c50c555d80d6307c7fb83c32c5151761fa88e6a27722ac89d544b884a04049d5cfe311cd451e60a88e7149a20446575103ab0e2044473406b800601ac1e18aa92752451a7fbd10312823fda9a8c2f5232927063e589c0a5d7002c2a55147a7562a9247cc8ab228d01ae00191031fee01ac34d92ea80d7000c7fb806b0f124d4435186a511f222aca38908e91f351c452b959d289623e4552544b93fe288401f89c522fa) (ReplayFast.packedGroup 6 0x34060018fab114223a41fa806b045a194458e85cd10e63074387874d2486398c9eb87bd1a022aac50595431d861bbc4098e85193a2882680ca5d14c2297c4098d00a7af398c38e81a72b022aac5058b812b69490e7d5800300d608b43288b1d114223a41fa88a510e63074387878716ba295c5138a6b2c2e0394626802d005634740d3803d166e479c1368cc303493eae116800300d619447d588110f5e490c22186550ca62354466859125ae1d34b69812125f20d74af24d0194c234045014ec395b23b0c53a4c61859e3182921c003045a01ac3288b1d10e63eac3d78c1d0886195432988d5119a03942c892432da24f5ab0cca5726b70fdc51f5243ada659c289cc5910a953eae116800300d6194458e8873183a1c3c22186550ca644e47d596192486234445d812107ca427438e82f126b614dc0e4820904de0afcb415685a1d65cd45d28baea48719540728c1d11d20fd4921565595a629dc52589c5142d490eac092432c71586632a8c1d0e1e0484b0bcba50e3a0a341f44faba27208b432a80e5000601ac3288b1d10e6194c60e88ab1f5646f447483f5007e14dc84e958115560ec417b89ff2b6b51e45105139800608b432a80e500d6194458e88730886307438791392c32073cac9c8bb0e394f5e52b967507614b9655f816513ed44e607288ab1f5623a4ac183f516ba33ee0e795ea96bb585c52b4b2799f6152a58ec8ed1d261ebc58e88a10bc623948d28b2725c92c76476844290e701ac3c6865100061d3489c85e30bb6178445285cd16ba20443d78b1d166e07044394b278b22195a58ed4c92caa083ca648339163a2aa47428aab1456003c5b58c9303e62c9a5aec5cd114a178c2f094c927ae564c52b8aa91556227c17e8a47148a2cdc4098b2116d607045ae5593a37a003c45281c103e64e6a9ebca57144e5324742513980d619449eb4b1d943e296c52e8a6114b2295452f8b1d0f7e21646498b211df62f340d79138aa6f29dc6498a70a7af4f5c329553594ea0dac52454e3954e204c55553d78a524d7e5548cd395562a946698aa6a653358c8d251e7807656d28dec8ab087623a27d5c8ab1ecb10f44744cd3902647fa630c9cb08a63d945144b1d94b629745308a5914aa297c50f88130c1e1efc6498bcd1b3a06bca538b39093a3182328c22d00d6000c669878d0fda465c116806b19a61e343f680030e1e1c748bd89c90f7214fc3da8851163a307473181a71ba21e4497a8fab0bb6194427488bd27ae0a3446a8031007e04940a980a52b8e0c848dd4fab845a01ac669878d0fda1c3c38e917b13921ee429f8d7d8caa0a34a9a4cd3845a000c669870f0fda4d7c60e871d2856073c0e1973b07d1334e116806b00061e2c66988ed1afa3a4c4278851192e195c3d5c7ab232d3a4e4768d21a1ca110a669c22d00063a0400191e710a2213c035822d2b26228445285e31a424d3446a8e9314ae334c3fa909d07ca14fc32b87b901ca09247a383b505fa0ecc55591bd14713a4e450838b2de24712690c74d000608b48f3884f10a2564c2ed8ae90bc6178445288a10b9a01ac3c584eb1a423a4c57795c70f2a18c444f96d1075e54dc84283b104ea4ca27bdcf7b1f553a4e74987f50f56534e09086569d27214442788bd11aa34fc01f800f29a6538a690c811041e296c52e8a5914aa3a4c50f8a51007e49dc1bb889f03b63104690944f13c9564e00191e7045a110c32a923d119a039445382f318725ac2a6bd593138d0ede12483b6a6530c841918189008a04445358971889e114414a812b12e1479e116800323ce3a064778e80a3cf000c11693291142439447494d723ce588e84e853f0f65535e1fa94d72b8e295c45d9030aac3156cba954d7887610f445d94d6aa6f28ac3738a2ca9af1ed46e892bf2d494ca6116932929ae571c52b96d11e79535e00188ab11d22c44995540594d60ddc5135329aac2194a8eecb8714e5440e1c680a89df3178c2c895369a033274528422d845a2ab2439d1a52d8e195c2c8885a8f5f00ec01c885a845b01ac11696ce8e2323d460a428191ea4772116caad00061c444288873045a01ac77c87911a021c3c14088a1115600fca02956f0e3a07443d7428180061c444288873045a01ac77c87911a021c3c01f82810bc2178c00794050e3a07242f085e3001e214438e91a1038e1ee429f803102da35f446dc8f507d50a06453956f0fe23c8414081d1163a30e43d7ce5d2c451c460018873045a01ac77c87911a021c4446d87af114222acb4295730fde1fc447a974e8f5f2384474932911ea55ca388c70f0072440c38890a30fe203d4ab7923d0cae228445285e30f5e51b4a6b800e91b7000c439822d00d63be43c88d0111b62284b4290a302421952b42c7b30a7e151cb4e8654ab032984501947914a1340642785451a0137464278dd09df33be4556556fa692194a77cc003045a1c3c91e8ef92ade178cac08851007e003c0e194050e395606ab788a111b7000c116870f11b623a2ab7c22d0e1e4d7c32986550a7e54d609080309df300ec01e85452a6a54da439d6c510e601ac77c958110b600e4ab75581ad8a00ecab7c22d0e1e2eb29ebc62b27ad3be65568ef9045a55bc3c3887300062144427870f2d0a2284455803f280a1c748d08b1d2b020724a2256859df208b4ab7878710e6000c428884f0e1e))))) (q (q (q (ReplayFast.packedGroup 6 0x5b5c32957fb94560bd4522535789ba4d5aa5bc81515313d667ac8ac49c071d140ff819f296d024e53a8e0301255cee3a492d70e852dce271973b16e55fe62c8858d0e855fde3a285950e915206a408b371686195432980fb2b5e2caabfacd1d01f62e9438b97f389764eeab9dd5810e91347632b8d1d0ac65ceaa66cdb31b5e1eda6a2c317299a0f1c1448d44afe35f644fd57ef8dde1e82bf6c75b19395fae29d856c9b8f00e401e8b370386371abf4c5b70db92fa618c8be8afcf16ec34c88952fcb118c37057e384920afa049c09315915f8645192eeafbf0a2417557dd91421952bd6c00d1d8d095e5a1826104ae5eb2bedc25f21461ee2595d7d716561c5abecc9f513f241c44f9565facbe29cabebc71b051e1c5ab10d62102022d0c711800eac4300e401d9620afab01cc19357b185c2109cbd857d3805a00ac4075445a88a2a5a1b1c36319615f4616f97cf83ee0912be6c897111a0ac417550159472279c5028a7114420bd480a4379953a27ec5198acd14320de454557cb8f8e28babe4c2df04895f0e52289f32f8628aabe3c07301795f160ed81a704815f0e17a903e8b93149429185670b915f064ae81baad071b9c5be87090f7a124cb41574395762b045408c4b157d31063df8b6b16fa092c85b889e8ee75d0c5698a130ee62a12308c61118814bc6188843125e15bbeb778a48af7f15b49dd56ef948a291c5218a4b25a628ea62ed6ef14610d861b08c5caf7b291452487bf14955eee29d93baaf73073438c57b7851a0762bdac2b104895ece14883f2899315ac26457b188e204940bf551994ea4b94a8c55ff8eb657fabd7cb432f5b5c8400757ab86022442897d12f152d2d665ac880eaf531fe46b257a7805a00ac40557a58616072497b57a3805607445ba57a18e3a016c38c51258eb2449235dc6bb10cd5e7e2d691b510dd5e76352979b8872239278dc7d71e355e660b086beaf2f0b1c4355795807e56ce21c95b2af27558cad99109807e340e681831902064422ad9c1011c4600e435295b32c43151cb104d0390a2099468185470f755e4646388c307ea2044728578f88060d847b6512fa25e2a7ab2fd65f14e145ee3f6917b2e325d52bc6c24704860ab4106578b82ca058c03b5789862a02a2bc3c1cf24655e1647e82e10fca20f44474531a3fe319c298578394e240fc4f95781912a34ce699888ea5cf10b497352d390264b4a74ec36125760c8c0d78e9caeff1f94aaf577d85ee40fc6ef89deaef715a42e4577985c6073496d4dc98c4e170c6e4577787f6551a966c0752599437673a977521ba2c8abbac7d5036e2df2bb8c8b12ee124d64168934ab5b176cad651ad803646b2b78d4152de13a5607f8e94976b22045da4cf78eea33dabb9c6b1021d519e0a89466ad632184b584c8d915a3232612c8f7184931061ba8c40937f160c4df57718bce4dfa630d72d18c156b6ad685fe9df300ec77c51ad8c4a46b274acdd11d294e267869388a6d322ac9b451ed839e47b26f4c8bf1bd12f363a78bccac97592c4e3576f8ede31e2a33c03928cd1b463a8928285430c7415041e58de60792367c6d10d9d4e164759384aeaf1d54bab5481801a5202a50c6ef29414d5e00693569a07214468142818d420a02b58c7212d6159de4569676967b054459e546d915651b282ac6a120a94e0e2ef9382a93b0e3ca4e528791564a1a9a0c8a92681389e1d38e26884723cc2114e938d363a4a57bc31d15ed502e2c984e2960322b4580534b861a502a873c03d269515462a890e6a3b722a48ed56d3877a5b4a8d4c48723515db65918927160a079448552db87364b6abb5cc4d034e0ddc79682f70eae0c8c03a806d2eca1344552976915523a146638b210ba217a489b890d13362c1423f85a50d7913463ab90cf00de06bc3e98f43124e2074268890aaed31fb438c576782ba1afa0f2c81f03ca1caabb2c81f226a1caabb0c81d160920a641481e91755456e3f2915aaeb70114b5f57258fda1c5cb928718aeab1fb48bd8718aea72b1c55e8ad315a24b4c5425751a992227aba7d74f0ca6575438d574f8bc22dcaba6c8bb1b6e4272ba5c12107d15d262b28808a5a71efc9695745912e37342e25743ae861d843ac8a16ae872a243ad8a06ae8347cc0e7824704860b74106573b8aca1c5a8f9c1c923e55cde0e48b72ae4b5754b8ed6ad23421ee2b8dd1e711d1460e453819d0e310de61bc9182a63f2b0c55d8abd263e2b12897d12f15290246029811f01215c2e5078ddb13bd5956b2a8a60ae132a94513970594161d9c55456ef94561efc51756d1945627fc6ac8a20985330a484e5683ae8a42726b8cd712d055b1e7ca8a1e82670fdc09956c195be206c571568980765a22b58d61b10262b72b57c5850ac2171a95ec30d25795a962518a8ca44b00b4017853f2ade4892b41ca09193a29a2b1fc1a700ca56aaadaca0b14d6377c51355818332003aaa1d63f14a9534eb608aaea66b4cd451a54459532209454f53d7958e2b445b28ad4a487176c2214faba7e6239a761d62b1a0317045bc49258f5e3412439d23d2889194603a8924845b01ac001822d0ca22c744398fab1a021ebc59b8ec31df20724b63885a9d8708b4001806b0ca22c74439870f1f5634042f08c1d2c2e00b489c94d29a033eac116800300d6194458e88730e1e439468088bb2ddd) (ReplayFast.packedGroup 6 0x2caaabccb0f164e22241e288a90bb6307432998652ff23462587c889078a22a42ed8b0f2a4e194c2948fff27e6239447488f12af153663b78a82a27322a447496d13005306645497fe961f22241e288a90bb6194c7ff93f311d220fc1e28889164e176c3298fff2e1a2c3caac852929b2204487e88b515be1d8c5664b0f8bb6194c7ff86551152337492188ef21d62eb4ba5806500a600ecbff802f0a962044006848b114e0bcc18d8b0f18323174731832298333064a7d4b27964e1c3c45485db114e1dec3bb874d11120f14329865500be4fcc5d690eb0bfe23a407a88110e6a44e4007853b0062568ca9382810c46023c0e8871d0f7a619e45a8adf1432327453c55a38c5e568c06a9442a27300340ce91390aca1c72c32c5db0caa5c345d680f52c2d614e2ed8653007a00e468c8bac964f22241e288a9164e20fc8a488e111e2220402d83f51282176c32a970d01ca60ae513985f2a8e296c62c8a5eab5b22a442a934111c210b44834b2791120f142ed86530a523ffc593952729b255e640894c515be2b6c8ff8acca9b322a4a6c552791da490a593c5db1112194c7ff85290e9a0f144548b2721fa2044a6cd3f311d143f6aac96dd0f3e1ba45658a8318f62aea593c5db1112194c7ff970d0caa0f144549243138e43ac477952727e618bc02980d52e9600ec474802f21fa2c9a444d4d911121ddcc28547594220dbc5224889a9b21a94351883f111200fc911869b1282618c45483c50c02138c3a382ad0406614c26191b10ace2242300c0210bb6002cc1587430e8a598c32c84850406180408294ab2e1a0e74317811d01b1488e479982ea3ab22dcabc8acc91131a8c352803f111247548d8805aa3ab22a435186a51c722224007869b078a488cad64889a9b2250435283c500162224725c05b292e428408248898d365364005877f107e22a435186a51c720f142ed970d111260bc7ea88e31c0e0ae43a5848b2cc6196430081050c5e0474b0148898efe250441f86a51152176c479888911ae398cc3283490e96571c0ed82b323aa22d4a3a833f1c9631645f558658016122c39c8659057e0414015826e928323ac4a05863915221548f0585191521a8c3528e3930a212dcc16586194ce28ec6a88a06b09f290c6988a6ea9b3536435286a3078a22a42ed982d2e7660ac2428232a9b31a8c35294d9007d488e91190eaa9b3215445486a30d4a38e434d83c50bb65364453986109c6613c90958618bb612dcad190eb0692122cb3154d9878a1a8c35285db0f265364490c4e309162482c2fd54714c5613e02a805f1fb1568e00584b72e1a0c6a59ec5db281612142458232878b0f144248d03167e21f4aa88d80878b22a4c2783c5167a45242ed83bb0ca92cf61e293a90d36613c3bf877711522cf45d0888100b6176cb86960f114e0bcc72e8e4b232a28cc62c8a2a878b22a42ed83c5256a22a42ed88a70632607c32a94af28c10f1635186a5007e22a4ad185db114e0c2c18c984f0ef61a6c35286a31c7238ac42a84372572003c25b90eb0bfe18bc044985b120e0f2c0e9871d0f7a60543a685db0922196439c83c5057e0b0453f8aab10e216b445a8ac2b0b72e94bdd97beab471a8cc27879330b6568ca6c8b3eb0b71a94351803f11521a943518e390d36176cc2d800f02063f64c2ed2230bfd616e34d85db086e4ae4b86984f0f2607e442a8e2b0e9a22a4a6c848b0cb2616c8ed88a72f7e583c17983c50f7a0afc1608aef232a28a45188c791445616e40289070ada4f2ac27c8a90bb6613cc2e985b2c5d617625b960ab0b7613c45486a30d4a567cb9d581d91526072c2cc8a92ff1613ec27981f1152176c32a865302025fe401f58578b8a2242c29c5db2e1a43ac03288a723c60bcc57798532d3161563b4876b140d614ec298a331a2a0c92c29c32318b228bac28c69b0d4a1a8c45497d70e365ceca9f81d3167e2dbc0fc947ab09f22a435186a51c061a6c2ed86a5115243ac2ff862f00fe003cc1588a72da619623b3ca7114ea28143b38a20b09b28a485f8a0eb09716ac62f58499bbe282aaedd5db14f1611e26e851cb05b1a8c352982cb08b015418d584383f21d1abffc8e92e37052432a56d190a65c6a1b4c36914ed55b608097fe9fab10ec95c4c1998325b74434886b2da255b43b38fd5141d43f687e88530e6a510c01f5095a12a1722c20c0650c0560fe351884f10f960f66fc85db0d56479c27389dd001d60ee005800d06363832bdac03f25ae5ed2c1bc5db306d60e612c82d9057d60deb318602abb7298c52683f72bb50da64fc8a4b15820da4530583593b60ccc00758339ffe1eea7ecc5db1fb243aac18c6a317a560be21692b8b05b138cb9d582baff2122cb9d58298f7a1c5caac5827909a1eeac12ca611782292a71cc00d007e138c42a8e389c070c5c01f956310aa380ac11c855001e13743a15821824a0602c0fc4372681607642984e10e854d666ec9358b03700e4007831928c96066617803eb02f151c50658158a764f2ac09ca7908062932c08c5930b2e1d0ac07c2b1055a1d12c06c2b3056e1d12c05d709155552dea5b8a9a9e2f128c53f4e5394e2394c78b580984be1fac3da5807951220545434f339e662b3a6ecc02d1bb160162c8858d1919600eb9d8bcf16e21d12c00c81523fd5ffe055818302a55ff601e803b0bc2)) (q (ReplayFast.packedGroup 6 0xf04007411f869a2cf4035811f0bb60b6432a865304b616144798c1529562d54b338d1919de305c301845f05d2118c317802101b12d562ed82d90caa5c341e2814917590f1647989410bb619544738845192e00fc87585ff01ea3c4c06a83c48b0b096c1a68b3d00d6176c16c86550ca616147ff8d190ac600ec5aa97a3006235d607c91a496ab096c2c285db05b2194c7ff8d19090e2cf44a0834d00d619540728b552cda35d48f34dfd889e2942668d85f14652d56455885f144e2bbc52b88b511bf33445c0485f94f229345198a6307ee617a2c2cb3d1282096c1a6806b0bb60b6432a80e52e1a5f2c2c283f53055161659e89410bb65c341a6806b04b65f2c16c86530a5219545d690eb0bfe019478980d51fde592c42f95c70b09217ea6488ab288623a40ed881127ae1d443954585aaf222d212dc34d167a01ac2ed82d90caa194c07d81010b0a096c4798425275516162ed8fff11be4de440383c1838e1c6212dc5db05b2194c32a80fb069a2cf40358b2b167a25042ed970d05b2194c08f8655020203ec1a6806b1fc623e412d83f5078200fc29b85850062217c172889511a22d525b0c7510eba2a0a5aac5db114d217e5778aa5256e316442f425b8bb60b643298655020203ec5a1834d00d623a445190eb0bfe3c4c06a80d3007e14dc2c294af0062096c9a297b72a212cf616c8b3d207a5bea59ec11f0bb60b643298b3d120e2d845aa8e1f19de545428d843e96ab0d3416c8b61045a2cf42ed865501ca194c29497cb1bfa2bac5aa851a96c32cf4483811f0bb60b643298655020200fc2c883bb11cd2cf608f85db05b219540728653069a2d841168b3d2f96599c70f85631fbe4d1c47483f5213a2d72783c7571e0d4d1e3178563114622aca5590fd005603e408e826d2b5e29ac84e8aef2b8e580c0e181a503b628fc6978a56a1fb2e94018828d0e312cf67ff8b3c96c30b6408f85db0caa194c0808b612775047e16c85db0ca600f468c8039023e2eb25aac81121f9047e2ed82d90ca600f468c811f085a108c32a834d168603ec12b950316561e4416e83cb2e422d5400793472a81540e16c811f0846220481ec8ef2485047e08f834d00d625042ed82d90ca600f468c80390caa5c345d68847007a03ecbd983f31bb20b6cc2b411f823e241c2ed82d90ca600f468c80392e1a2eb421b88e51156172e81e8a3e823f00f42e585db05b2194c68c80390caa0d3487589c7175a019408f805307aa023c06a80d32a06616c5d2800f0e3a1c5c0e18790aa0700e401e878b2a065ed4c05550391f222229d6c15d2369460e4558e6a9fb3540c01f42d985b20d340358fd912821a6c2ed93ad2f96525c25b84bf0d4a1a8c01f869b0d461714b308847111a224446782db006203e48c1800eaf97176c87585ff2cc618bc0448b2aac9729c45158a5b05ee56261bb8322aaf32bbcb4c83232f95540e42388f305c25e027ecc2d9069a01aca8193ad11b2233c16c869b0d463b14446880701f6049c7ec55038bb6540c7848b35275a12dc95a800ea7d74fac568550385b20d34035869b0bb64eb487585ff0c5e02244038716a75b0b649c6c9412a394d161728247051e22428f1c1e3141544e64098aa896ef0e649b3460194e63f0c56a42d985b25bea1e2d68d08e10b6634d83c505b23074b25862f0c0212fc84e869b078a0b6460e964b0c5e180425b9493119e234c46b86a50d46176c5bb800f007e229c73581a1034629ac15f82c114ae28fc1fb89cb144d2dde34d83c505b23074b25862f0c02525c07284bf2926234c46b86a50d460d3407c803f00620a0c14482bf1556295c5bb8aa89e0f1dbc5424b7783b6289c53582f707620fdc51f81f70ee62c8455346018bb65c3487580892c2d0b661e28f0705b21c3c78484b7097e525c59a80fb0062003c0e383cb0e3247d4bd942d9869a1a6c2ed970d05b222ac51f88dd119e228c87585ff0c5e035406886a309ce40f42388b3f147e176cb86860105560ab40d281a716ed40f65779351144d0b661e28f07167e176c95a90eb0d3617fc317807f01a6022406a834d0d46139c3528437001e1804248853b1656241c018879111c6073416c92d70479180687585db0bfe18bc03f8601001d3c1e1e2869b1c56176ca4988cf256a3c1c78484b72b113c1e2ed90eb0bfe18bc044807f30b6003a1e2d4fd078937fe6a7903c878b22041e2869b0bb62c3c59ed70d164f295c5138f9314d52c3e4778f06878b1a6c1e288ab29fa176cb868a3f144e0bd41b29194911328fc5779263144d0f16a7e83c5110355649d646018bb6605424843c5869a1a8c273869b0bb6229c87589c70e6e18bc9a28089092214ec9c6434d8bb60d341e2869b172e2c4491e8d810292138c5e7919a878b18041a683c51102360491e88491152176c58893f309c61c3c3a14881869a176c59d884911521a8c35298511bfe138c909870f00aa43aa300c34d078a176c300962f27e63602300c34d10920f1445486a30d4a2cfc444922323c62204300982c91032124587854709c6466c5e782b322fe22043da4b0fb04e383c15a917e91131a8c3528b3f078a2cf445495032e750d361e288a90bb622245938b0f114e0d34abc95272ffd0d36454883f11c223a460c874511e60d3489c5579aaf222a458785db164e2224bffc6532b475fe468c87172f4e) (ReplayFast.packedGroup 6 0x3940d395472c4a467c14f841a8d2f04a4408822d0c621a5c52b49dd8fa22a9234bcc1715462aac6a585ad201221a480687d10fae24f45918957154a16b443487bd18061c6426781a7144e1a5c5c086c306fa059a46cc34d020601fc43e812b13b6326440884e7045a176c5428abd15a62b5446c876f0b5a21a445587d1158e460c4ee946a993321f44ed812b00fe08cc081803f155a176c5b2c8b50f7a1ecc91e86550a7e57f24edc1030bb62c4246ccad3145a2b54523919f116a069c3de87d10e322b1a439c34d00fe21f40958907020621cc46c822d0bb6276c45a87bd247a194c32a853f029203d407f88e50062003c45583c125aa5aca4edc87d02562ab246cc2330206563c439c87d0256241c119807f0bb6146c473971b087d18065698a5d0c02291a095c34d00fe08b408185db2486195481e923d0ca604ac29f80f510e603fc01887f52bfa0f04144828d119a3ffc4538e6b21d617fc17981a115de023c0699195048246ea43ec07f02064fdc1e5810300fe4fdc1eb8233120e040c43e884f2f2921f6081807f11ce10e443e803e8b4324cc806423380fe08cc81e8aad0206214401c803d00fe176c91e86530caa14fc96f4233869a01fc0818d03045a214401c812b120e239cb30955e8257176c5d6962f097e35f4bb4407f80fe1a6c1a686a50d4604ac0358fd882571a94351803f14fe1a1434d8af100fe0b6414981031a062c3c4288233069a176c52b970d182e2ab43ca84931be62a8c5558ec91a9616b4804900d0d8613c427b8b23127605542678011123a2c14774812f025627b400a83b301160e5c107825301b256c40c290f8862b124cb86423385b2305c35286a3007e040c428807f0d36047c58786a50d4618c4556823315122a045118a53201a352c17b88b5129a1ef4262926f001e01043da82492d1508ce342869b15e201fc16c8103023e2c3c1498233155a295c2498aa31556289c7648d4b0b5a402436184f11646133c582812f0256551a119c69b069a040c03f811f161e2ab442886a309ce1a944ed88b50f7a49bc11942d9869a2a9a03fc6a30d4a00fc535869b0bb6040c352834d00fe250416c8315155a168408f88b50f7a54cc007830f010a180c3178b6514160e04b5c88ab0876028c4dc45a1869a040c03f89410d460b6424984e7098a27743de94b9078b4dcc45a8acc862b0b6424981030d461a6c03f834d12822bc43528685023e2a9c556803f14fe29ac3ae88b505262a8c7648a57144e352c626837704fa3cb45918b050b42133c27842d982061a8c34d807f069a250435284e713b62ab445a87bd2a6608ce00785db30ba43aa03fc69b00fe176cb86834d02060c5411982d9114622ac46c8a3f1be60f145b2862f306e180c6f0808d0e1e428c8454b6581164a84aa681cf09850f168a996b885b31a8c352869b120e00fc081834d10a2220c6f988e3307a0ad47ff91b10f6d08ce35286a32212040a03fc07f062a1a6c578834d02061a8c3528907023e0f141198493199e0b6203fc69b0bb601fc5aac62f0bfd08ce5448a8b14ce294c01f8fc3110628ea03fc103069a1a8c27389db0d4a0c5408f85db046614fcb4b90eb1fde01fc04488b500621ef4b2b42338bb608ca1e2cad314ba00fc3008883148d0c5608185db062a524c45e87f50242049c80f8658862b1a6c7158af1069a1a9435186850206176c469811f062a5c3424983c515d63ffc5538b5515122a0c68887bd0f652d565518a6b007e2aac5528cc5052616b43738d112d06558427886c304fa133c62f49b9871a0d5a1e2c70f2ea90c56081811f0d361a943518685069a0f1429f83150c5e271c7ef8de10e1e049c87e431582060d3434286a30d4a1a6c46988cf023e0f1429f854715e2176c55389b909263ffc3f6870f0e32229c93781a7001e0c5416c8a3b233e288a4dcd0eb00fe02243fa9664878b2bc4c1b862f14fe179c2ed966321d6124c0588aa7116218c43ae8aa314d600fc5558a57144e0a4c2d68cc506ee13c427b8ae71e5a133c48c89371372247c34080150abe3ab216cc75d15de571c51f8aa314d62aac52b8a27223216b479683f709e2472ca248322823f340c59f4103823e2d5447a85db05b2194c5cb834d020601ac2118b651932211470f8edd007e170407a842f00620f6c1e24c9991ea176c3298fab11ce5f9c68c4c978c4641025b2c8f52895040e08f82d916aa1c4447a85db0ca6549c358834d0bce18c4492810316ca2eb42b18b7896cb2ab452b8a3f16ca2b645178365233e22d413e87d72dca22da5b2cb651559305e3ab875d15112d9652b88b7144e0d948cf88b515ce09f43e6867c820723d42ed8653172e10940818cef0bfe181c31183c923852d562ed82d9023e194c2949527069a305c1168c972df623c45aa85c10b763464b9a8fab00622044bd18aad154a2d945544c97982e176c16c811f0ca62e5c64c88f116aa16ec68c8fab108e325c36f86231ff1326616c811f2a4e305c35885e70c6232643118dc114ae2ab456c8a2f27ca402445a95e10fae5b926e0ca57155a578445a933d0f9a1f3c53583772dc932662ed8fdf2cce17fa60bcaa905b2047ca938c17283e2ab260bcb970202176c32988f116aa17042dd854b2dae10dcb0e4b5591e22e5ca5e86e10c46575a59ec2e31b81161617281cb048d117e2cd8c9884b7))) (q (q (ReplayFast.packedGroup 6 0x14a4a628adb15be388456a4c5d91522fa42ed8d7c989f2fa402885db0ca614a4627968526bd313e2ed8dc121d52fa65f4807f189e12f4acc4c4f80fe2fa425e817f2cce124c02885db0caa40f47ef865330a6492c28a85131a325d2c01d802b020a00246278d6311560e7c1069597154a505cb2a8c652be5313e5f485db00a2194c68c8e1f00fe05fcb338fdf0a2613ec32a80e5249640f425e849311521d1cb3696d107ea07ecacb8c4f2a8e3172627ce5329f6551c63089fe97d301445ebc25700fd2ee63bc97d695cb1ebc0a488e88d2f0e6c6eb42578bb6355434b417f80a2095c0bf807f097a176c329865521d60f4457285650bf65eba12bc17f04ae530403f49c3954e0d369b98aa484af01440bf834d07a2176c32a81010ca64bd4875807f13860c2c57285372b22106cbd7803f03e2070412b81a4869b0c2c2ed8b3a82ff01440bf807f097a0d32204c8ab25390d362ed8655168603ec8d7423188720404848417f80a2176c03f8b430caa03eca7e91ae80a305fc02896fb00fe12f4b42405182fe01fc25e90eb00ca176c7c586250d463c4c32c92f5046208e46778b3f17722fa4204805500a20d345178a5f13ee0bdc1be9194869b10b41a688ab21a20d745eb801d03b614843a68c4f14623c645304c4f9642366456a4c2d8f822ab2204c5db097a43ac7c586251e2619648d7840900565e9c2a58bdf0e3a00343c381d297d33fbc6f88d991d912ee60bf85db00fe12f48758f8b0c4a2cfc11880650d4a1a8c21b8be9185a0c640288bb9069b0d345178c4f14912ee65dc9368869b0d345188a4b189f59ac9a8434d869a3664b359263149930b625e90eb0bb630b47c54be9920e01fc25e90eb0bb63e2c3128f13086e2fa415b88e3024e424a11cc8a90ef2568a118c5db02fe01fc25e86a50d463074a4988d711a6233c6f08ccf114e08e46f88ec9167e08c43ab88130dde313a764ca2f14be3e4c53a4df1946229dc7c98a60847328b45398f9314b908c62ed84bd21d63e2c3128f130cb20154b0b84091c1600ac2a5800d063609bc1a982bf074a08e4118871a999f1de438d93390332333a6f0c17f2926176c46787370bb605fc03f8f8b0c4a12f4aa54be997d21dca667c77926724f040fc8ec68af315e42a84c2d8c4a470a43ec8ab0876505447190a9120d18064548c2c8a2f22a460141859166417a0bfc6a50d4600fc43e817f29fa0cca0bfc5db00fe21f478686a50d46382c28b817f061210ec5ed890726d105fe0c286a510e6145caac85db00fe21f478681850d4a43acb9a966302fe14a497a8de10c0210b4677841b072a0b7466788cf08e118061b491610c01333e2ed8cce9bc3176c6e0c8a9199d145e43e81850d4a145c4678dc12652525a6e0c5db10fa145c4678d7d999e43aa677c48b1c51333e19788a69933156c2aa86bc98071e048f04bd786be398c72e842d06ad2f3656d86e915992eb68d58ad493b71374248487d830a21f4a7e89da961f2ceca644aed8e0a2bac3b1874703f253ea4edc07f0082002c35184eb0bb643acb3180550a96153c4ed8b3b29924b3c2f395c7298e227c23c84a713225314a7a8acd28b228ca4edcb0f1a7d21f60c286a50f1a21ce8d294968f1b01fc3b9d0eb024e46ba20dc78d003a1482204c02d097246ba0c2c1852a390d365178a311b3228ca0c2c18500fe176c45e83d5119e4eec1ec84b90e6e46ba12dc781047d061640283d5030908ce4098b2110d609e4993418580fe4eec2ed84b90aca535c32c412b85564682081c42d10a2239a07fd0a32d0d01fe03f81030bb62e5c588923d0ca614fc07f883911b2102443e87e52d3903fe0c2810300fe04ac91e8b97069a176c119822d083655bc07f87f104b5106e08185db16225a5c09585db00fe194c5cb952702062c4429f923d25be2ab20c2c5db020604ac588807f0ca614fc2e3923d2a4e2e5c1a68aeb0ee600e409495b32ade03fc09f8edd04e2003c36e88f5030a0974311841b063a1aac18681c5115623340d295110c024fa43da81db041e1ef455696b30dce1c1c93b8bd7037216044ae8933103e0a9cc12441b80fe04ac2ed81031622194c29f85c7172e1dcca93923d01fe003c0c295b300723b7447a956f04e204a407286b10f2a179c45f8631155a295c20d8df11169106e17b88b7116a5894aa396bf0abe0a7c4b596e513122bb41bb841a8ee701fc2ed823310e504ae03f8103069a04ac41c806b13b61dcc3f2915b1f0636d4aba969d172d276e2ed88d9a47a194c32a853f01ea36bcafe477382561dcc03f887d8bb621ceb178bac8ee7040c03f8839081360249fb42d983a23c82119c1031a0660fcbca412b869a01fc43e822d0256040c4398c0304661dcc5758c1723da0e543004233825601fc43e834d045a08cc4ed88d9007e300c09482d914fe2bc45e68409092654fa204ca3f1556295c55185ad201a13c42678933103e102443495b10f7a422a601c5db11560c247069484979b2aac55185ad201a2a943e88869179a2074499496392be4c9a46cc10300fe04ac43e834d045a2ab4439c5db2eaa58bcb8646978bb63fea14bc5ad1c86449437394a71e3a1ca414b8927099e24ca095c873089621f4095834d00fe08b411985db117e2bc44ed8c99007e04a446c8aad0d2e2a245408a2314a6403445a89630f7a1f4454186550e32) (ReplayFast.packedGroup 6 0x54249c0950e80c71e34a4b807f095e003c7848625306e01fc3128051108e1a943518941086e03ec13097b307e642946a2805b05b607f40f88891073a1444908405585be4702028c0550d3601fc5cb862100a2014c7ef405180a2176c02a869b0ca614fc03f90112a4e2e5c91e8b110c420214b9f849300c656cc0079571027e1aac8c18d810dbe233447a95fd0f7a52e49b980ac80c7018c01f408580a2015434d8b9700fe4044a9385db1622018c01f80550d36549c2ed8051162256cc03f8621172e04fc46d86de80c700e4428817f0835015603f80ff097a12e402a808500a2018c84e95e909f9021603f80ff097a018c08f8055097212bc02885db034242740478811010a56cc0078b65061a460c12e81c5034a076c5bc967c815b5acc566408581fe0154031808500a2068401f408f81fe0154031808500a201fc25784b9034200fc0078b6500561dca042c05100fe12bc25c909d034212f401c834c80c7015403f80ff097212f402885db0d461a940478009061e021401f8851213a21f49c180ad00c6193c07c803105223962047c6a50d4600fc028807f01fe12bc25c8055011e1a9435184bd069b214400795e924dd023e2ed934d001e233c355405581fe124c03f84bd06d2015408f8051011e12e45d684fd0f7a0d3227ece95172d047e03f84b9097a01442ed88a91b0221245889571023d0da602a808f00fe03fc25c80510bb6195407c87f51d290c1e00d920884731dac50b411f979e600c81d874a80ab023c28b80ff092601fc25e80510d46023c352803f1a06047c11c8df500aa2bac342885100120da42168aa5092612f41b48bad0bb618c49b986e7196a0c1cb358a310fa228ca183c493097a4dcc373870904fa069c27e829309d6179c51381b50e1a0b744c981db2bc22ab4395872d0abe2b9c33e87d10b020c1c4fc4993897212bcc1c82412cd23172386ca190fa2285a27eca6114c65a4452d436986d2270c55287d12bb5015635186a5007e214402a423980fe4e0c047411f80a21a8c04786a5007e21446818685001203fc03f8e812706015427e95c7097a37d42498aef13861ef402d811f047214546cf44fd8a2e023a11cca3114522784b3c8a20823f0e7c577936d2f1a5ae202ac07f0bb622a459d80551fbe13ec2898742811f014408f808f0343176c12c408f80fe03fc08f84fd097212bc02885db03421c34ad9800f23062d940158993011e08e24c9c5db00a201fc07f84af0e1a003c8c181a12b66047c27e8b3e847312e45b2822d097a2bac24985db175a264c408823903b62ab46048be918bb14543014c099c8e468c8f18dfa97d306fc120824305c60e7a5b2d305172d2cfe11684bd15d612e424985db0c4a304484a803100362eb44c98811167e01949254b3fab8e5a6472e95c70dce0c8cb3949939e5e1ef49b98b6515991c3603f80ff097a047c27e84af09260144007803f257e21445f487b4834301fc07f811f09fa12e425780510bb6490c32a903d0e1a040407a800f045a00c43fa91832bfa571c144828d119a229c0d08993073e08fc84749938bb61954925938900ca2bdc191470d8bb6047c32a80ff00fe12e4090803107ae041227ec07f097212bc25e80510bb622a46c08849162255c4c01903b2425047e02880ff092601fc25e84af09fa047c35286a3167e2144007926f0f7a0f145d6411f80fe014407f84af09fa1a9435185db1d02047c4c98c5d18125a5c2ed91c30c0612bc25e84930a2a1c32604c8ab1cd6003a386caeb073e00fc57795c7001e49bc3de870d034e30248dd8d0b1dc62a92386c70d064228aa62ec0ff00a201fc25e84af09fa124c02d8be98f7a270a4c9c07f00a212bc35286a318221fd445e88d32d2513f635286a3115221249098b3f001e13f4300480f8dce2a923b9c25d1659145e4558fc484b31514329422b873e08fa07fc0ff00a201fc2ed8b11247a194c32a853f25ea0964b9a83330062106ca3093f3001e3604355830d038a097411684e911563c84a8881a516f214840ed822b23de42744c988112cf9106e01c8d030209096607f8bd6847349dc55240ff8472014403f85db0a2e03fc7869735066643acb3185470a7e4bd4677803105b21a94351805100fe106c01f800f04b20c34aad417f805a00ac6f6880f0a8e5a4a07fc6a50d4600fc11c85db21d6598c028853f00fe05fc3b9808301fe00c2402c787200505fe02888510472176c87596630a7e151c03f817f0d4a1a8c402808300620a44b434b598876516a593d66b26662782402c5db0bfe18948758f13164e46ba28bc05100fe176c45488050a2e0cccaee4517967e08e43528516964f003c0158b5924dd20162a389da8a2f014442488a900fe176c2ff90eb1676333cb3180550a8e003c28b81a11bdd08e635286a3221201420bfc0510bb643ac08f96630a7e42747408b2680a301fc2ed80510d3618845cb90112a4e194c402817f1a32016c01d85b70b1a1b6c36e852511ea04740be80cf1fbd05fe028973f00fd014603f8239097a01440bf8be918ba12e484e849315d65324aac85db0ca614a43828ac9159638845634c5d8bb622a45ce807f09724274ad685db189f22a4b3695152bf508e65f4817f00a2313c62e973500fe176c11c822d1656194a11cc8a904721aac4ed8c619bf2003a62ecc5d189e556402885db0ca6)) (q (ReplayFast.packedGroup 6 0x1d5caf281cf0f0e5d322c0d1c90b5a3bac89284cf0b0107fe2e985d11dda3d5c488899b03fe134c2d286bd1c8619bc49541ff8b5a3bac721892681f3017c0288ae90d0a2bac5538a8f15462aa455594e314d62a94a7392d32392331c9448f1d0f7e12742d2886b09a60b34a1d405f80b6215445486a50d46017c555876f0ec629fc0ff8aa480bf2aa4555805b00be2154454805115d21a9435186850a2a2a8c52b8a6b239218040ff86291c7229fc59b85ad1bc6229c3618a3f05e60c3c0aa816506d60fdc00780af13da03e419f4601863a2a94b0494e70f7e324c633849d0c0228fc101843b0c9b532cafa460186d60bf41fb9131113e0cfc88f918913ae42da2c0d3ad0d851436c278a5883ff4ce43bc81ff2e762cdc26e948481f3076c3a5947b09160084b3180da80bf2154454843711c60f54483405b95560144342805b09d6017c2868ae901f22a3c5538aa31552295c5138a6b0dde0bdc1bb92a91ede0c8c2e985d1155a17a47f3976b0d7a1e1c2d58f89141503e602f80f90eae2a9a07ccaa900a21a1421b805b09d6017c2868aa7198e366455693b7119e132c07c45798f863aaa07cc0f9114e03e459884b12f76124228ac051151d144616097e28a1b2ba45758aab144e2aa45478aa50633319442c8c67093a2a9c55194e314d6331c94491c90b4a584a02fc05f10aa22a402d83192672076c10195c715de28fc19f93cf14ad0c6655588551152289c5548c0322162a9202fc05b00be10dc07c88a90d4a1a8c3bc8e0330460c6459d44e78ec62a9220dc7813085017e02d88a910aa10dc471890729ce124c02f80f91675017e07c8319062e003cbdd89da80b70144342805b00be295c5558a6b144e2aa4551837705ee2a3c53f8323198a17a418dd2a9154d0a165448c431595018eaca8a9a80bf1a8c45486a51c722cdc42a805b00a2017c48388e31faa0fd415c94d115ee1d2c271848b0cb2039466894dd2d79017e35188a90d4a38e459b885500c6017c15c874b114e5b4c271848b0cb109be6ff88bc80c71a8c45486a51c722cdc02d88a70d4622a43528e39166e2154031982d0406002c18d405f8d4622a43528e39166e215402d82850e1e1decb0b88a7005a00ac13782f1057e080c18d800b00be320a142c6a311521a9471c8b3710aa016c3c981f900c508be142826e80c724843a5405b85261a14028805b1022234c42a850d074e2ba431893b727762baca6497530a9e01fc5358a2715521cac552872906ee2a3c89b88592392249c49d89a104a208bc3d285791c29016e21b80f90d46014403188a31152233c45584e70a1a016c20d450d9a762ab220dc8bd07b21ef45d28889161e5bbc5138aa5233e2a3c3288aec80c710dc07c873700c50fae60b8a850ede2b4a031c43711c6018c07cc8a50c9a2d6c59b4063920e3c4432c88a7062e5eec007405b80a25b1402d88a9119e4edc3c5405b8d4a1a8c02d8e39062e1e2c3c88dc7114d016e7158b3700c6016c9dd97eb16a1020e9318a3e80ff5d0c5494063886e22ec471405180fe0144031869b11e24792031c5db00c62c4407c808300a220e446c803e81f301fc1f580511282176c041865500c648f441c808f09fa340c25e84930072560c60085db0c06106c07c800f154a54cc3de9373297113f601c803d1152600c6c043eb80c6340c01c85db12fa020e03f8051011e018c35186a5010600fc02888f300fe300441c85db05c20fac44a812721d6143430140838d4a1a8c041803e86670b0422a408380c6340c041807f00a2023c60088391282176c199888307d60234b9a86030a1a13ec44688951a521ef4156919b116a55ca199c5db010601fc0318051011e233c3558333095e318220dcdaf00620b6c72443338bb61aac681807f0c0e0cccc1a9663304633ba1f5cdaf00620b6c4474369a57e1eea1a6c88505561ed2041c05112820fac35286a32212018e03f808300c60d34082c4b916f1018e041806300fe014404785db0ca61954786834d1a3200ec1b496670c06145420d93291a3200ec03f84b9097a014445581050746379c8d241059a3200f401d8d75006204140e582e50012486a20dd6670bb6195403f8f0d0ca634648a1858d007a387c25c84bd1152313c646942126ea59b418483471bc90da6041807f29820d362ed808300fe018c3298051011e2504b9a8b2b2a39020e031807f010612f424980511282023c2ed86531a3261645528aad27d61d44b2041f183f64dd2041cbd700c701fc02886a30d4a018c01f884701063c2425c9497166a60dc07c803105b60a4472441a1810a2a920bfc1f9023f006c120408f8efa01aa041c0630666018c04786a30d4a00fc028807f0f06211c00580090bb6047c87580832cc6201c2a5871f005e16fca0081d2823f002c028894100fe2cd42a585bf0aca53a46ec4063823e018c352807f097247d4439411f80c65cd4028807f011e03fe40394a4811f4e3402840858ea22a9a031c6a50d4600fc02888470f1a3c2403f84b9097a2504031922311e60b840358895111e143440683cb306d018e3c6949701ca01fc257800f00a2211c25e849312821a940318e0b010a392c300808f015b22ac21d81fd06260d72047d5c710be4fac55287511c363934b1a4085a92e0144423807f097a124c35286a3128210dc07d82612c5a35149cf81fd03e2) (q (ReplayFast.packedGroup 6 0x1e04c0544fd91520154474885300b65c4a268c85f15961da45444293953256549448a9480bf29543078a5880b7017c02a873709fa1a8c02d822d10e62bac0288851237a3a045748a8f15462aac52b8a6b147e2a9455382fd07ee0dac1a0833f05262cdc02a86a30e6e016c428805109fa08b44398aeb15d22a3c5518aab14ae3a0453591bd147e2a94553836b07ee0bf41a0833f05261c340ed95f71416134446c48d187da4bd435d93210a39134626888d1088523664288725307214fc78a44d190a223a415a84d08e1b48f4007429387ee0bf4afb8a0b0dce0dac1498039007a4afc937935d0f7a043468887071886129488f870d12c624aa27ec0550e6e016c42891bd1d021a8c454934109fa0ae491e874b007a2aac52b8a6b147e235e27187811aa2282a467ca5914860fdc537485f8ec653623c6c1332a8e288c6258a2a8c03299c6258a708267294c6258a5a80b71a8c01c805500a22ba45478aa315522aac52b805b045a2a9ca7187571642076c09988ab0876335c535853110be289a298c757198e1bbcbb582f706ee3cb479484cf0ee504ce5538aa915561d5c0288a8f1642076c66386ef29c618c451f95e505fa35ec898889f0ba224444d28531183a29ac1b58133144e30a40e781ff0582449430041ff9eae266c11f82410732004400f89ed09d63d9c23f81fe82670bf444f85d12ed6133c099453195562a9c3ab94e3154a334c94485710a61016e52b803d11524d0442a83f508760ae451f805b05fa38f4b04889f0b9a3cf2351c0512d8a10dc02a8d03007200f41e78737119e1a8c45588f90622204496b82b7078e4ab41af8aa3052600e401e8aa914d62aacb3896951416058c0ae878d2fd91a8e02a83d5079e2bbc28a981f0e6e233c551860f1a060a4c01e8aa9144e29ac5558a3f0dde538c3ab82f50e5257947948319154a1a8c53f85ad0b023ae42678e4320f23d6c3b943198eae183c3df8c4b251201bc18c86b31671233e02a981f154d222668c8b2a910b2af43ab8ac090fb36fc5ba4737908e1cda439c039007a21443f68db524de5a1ca15969d2e71217e184885f06ba178c918485f86120d54881835c901b32743c6d0890f8a393a3b9ceb92f3d1cde4758d208e4b55ec47446bba5ea51ca351c7872fe919368da844e80b7016c3a544d1ae5e4d7202dc5e10916194a02ac6a50d4600fc02d80551d02017a24ccf6f1559016e02896c500aa0f0c02a8d0300b6214435286a309321d3457587ed2eaa5da49379687285622f457c81a7166e003c46788a70a2e0bcc577832089331454028805b15d21aec53580550c9a1264342829315562a9c5518a2723920ddc17b8c4d1e5a0c8c0d3806d09a22a943f697192ed1134637384d08d7701546818a568c9b29ac3268aab0d0a0a4c02a8d0314ae21445538aa3147e47241b583f705fa27145e083412d72079c39287270b021c34513917b154a588c3de86ba8e1b29fc17e836b25760c8c796976b008613443c38aa48c9b1a1414980551a06295c5558a3f154e2a8c535836b07ee0bf44e28bc1068247240f3864d144e45ec55286e70e5248b435dcb7d1a22447c64c96b68c9b0bf41fb836b25760c8c796912100863d0c484881d0e51126621d88ab061219347e2924f03fa003a02dc05b00aa0f0c02f405b80a25b1428a8aab00aa2144681805b0876295c51f8aa3093229aa02dc0551152214468186a3154629ac52b8499147e080c8ce874500b6132c552876514fe1e0432681d6893322a4351836b07ee2f040ed919b0e8a016c2658aa50eca29fc3c083f1a8f2282a049c0931a5e291450e8ddf1401024e50195a92165016e3f69339098a138a02ac05b00aa024c60f884711e60b840358aad04eb2f84447409380a22a3c5548aa300b62a9c02a844b052618c455594e30eae3bd45908c1d154a539c3df8c932512127443597ef042209d42d284990a61023e23893cb16f20a4409283f080b7014402a922323b6541a02ac05b00a201540358093011e5b140288a8f14ae29ac553884711d651c41bc8a27147e571c1fb8fb92bee27b4505801b189a472c16f97c486f322ac8e3425b957a1d74540409380a2016c04994712d8903e65b08a850ed22b1a049c0512d8a023c02d805500d6211c35188eb2f020b7c15793e122fa22ac8318092811f014402d93a92d89015602d80550eee22a402886a30d4a600c8be96c480ab016c02a947100bf0144b6240559152016c351805f011e30bcc1180f900aa295cada8aa4845f4fd451741d7b092289a02ac8a9185e211c16f81f90836075c0bf824104b60e7c282843b00aa08bc44841d7908e36140eb82bf051e235c44740f9801610dc8be935880bf0144454805b0d4a1a8c71c8b3701f2017c049843b22fa4dfc8ea409380a2024c1bc95c7073a1aecada8a2b1f7227ca35dc02100a218a435286a32422060408e8123005a430432c92eb1c0d0de652f8a5b030b294cad486e91921024e5348a55152a509c512405f915210dc8be960f00be0e7435d809306f20614be19014830b1ba43e3984d0ce2061235dc0210c52608490840f98efe618a02fca99152a316454e405b80be016c0288ae90d0a03e45538a8f15462aa455594e314d61d5c5908cc703b6160477a8c2911ae233c3008309282a0d54505835f071a327484489ed0d7632f2300ca7f154e) (ReplayFast.packedGroup 6 0x1bbc4308aa529ce1efc649849d2fda275c85b85808d4722ac42d8f65007d15462a88c288b03227c18283031fe616022a8c1cf0aa25d3a2c0c3050606243400389651352316c126947903d515460e7974c8633164477c8652819321840ff88ab00fe016c02a805111f210d4188881110b616542c583d5144e2a3c5518a6b15522a9c3ab8bab03b64ab41ae8097288e27b41c980c9019a5c2450594690a4a1c3c28f41ff955207fc03f8051151e28fc5558a6b154e51c41b586ef144e0bd479493a914ae3b4c1fb8d2f1d0a2a9489081e70ea2319c63541ff9552218403f805115d2015418c822d151e2a8c52b8a3f14d6538c553853105fa0fdc1b587570dde289cafb95e5170e17446bd8cc7164231047ab81db154a266c0e781ff0582449443785a509a50c66430807f00a22ba402d8055147e2a9c3ab8cc71642076c0f485510ade0c649d242338eae331c4308aa529ce1efc6498c4b093a4cc4119431994d62184a718aa70eae2a8c0288a8f0c0235ec377920314160dac02d805505ea3ca418c8f430b022a922a8c85b0aa200fa2c0c051151e0dac094840118aa00fc68382c1013604ec4f6858114fe1e1c08f8b43038652ba300c2cd0f8a21aa2a8c10108725f74474423183d249da03fc05b00aa22a403f88ef03af23945e995f880ff015466e807f1555024e184885e80ff29ac03f80930462075c1c183771cc60b2c4f0423180fe145c118805b1bc617840078309040207240d283e504d9075e0eb8aa8859722a458081fb017e513c5b741d780a2024c03f823100aa3374454805b0aa200ec094843d0d4623a440881d70596289c8df8a032a8e5c2c22880e5014a05540a942cb944e282c3b882cf21123274165855914ae0bdc79583f91f72245c22a8e4f2785075e5498a55141218040eb4551915200fc42988e907ea02fc3c641d7944a3acc50440bf83f651ea049c07f00b60154049838306ee0e040eb843d017e28bc3b38a14817f014466e80bf0aa21d9c01f8a1130623194625909d1176124c50385370b6a15b23b3c7a5007d1546731803f14561d9c6258a2283af0d7c45488e910a600fc0eb830928520d5c05289de83af398c3d189e0817f2a545128a091926069c05f409380a201fc11880551152016c31881d7007e10f4474881114ae2a3c0498551157e2b244068a2f28520c2450a8cc113ee217e05289b88aa304a4551885f0ec6319494491ff16d616942a8824d1ec1217e21e885f145650a49e2485f85ee3accbc187a31421024e21e812901262aa2406cddf2b7228544fb87a383f6513a049c8a911d22044551809328521e8c5528a0b0f7e3272049caa5144e1d8c17b8f290125075e028807f04620154454805b10a623a41fa8a57151e075c9e287a599ba0144a1080bf2ffa07040078b372461075e5548aa51896075c53f876783f6513205fc309284207ecaf5838b246602fc8d3823c80ff015466e8aab00fe29aa165c7c5059621aa300c2cf0ee20fd41fc88e908aa20440b1880c80ff08c403f805500b6337445496d1007e1d9c9ad87a50c020fc23d2c6a30f1b4e8c51347678462295a300c77b2116180468e46a38ef6347407a8d3f21f9180607a8ba48a173acc1cec939075d01fe02a8cdd155608c402a8cdd155201fc53542ef85fa3a7a14cc36b147d01fe02d805511525b4401f812900fe0c74318829910222a943b187bf192631949448aa310d635642d28279058e24dc48c895f135206e42a881890f490a6602d805511525b4401f88e9154a01543748a57147e0bf444f85cd2e3501fe028805511525b4402d8a8f00fe204401f8129144e29ac57795c71e520a648908aa91546139c55287bf251245944354299919e04cc3b180930527297c1fb8a4882672fac52240938f7e4a2442c886b0532393a03fc051151e22a402d80550c6223a41fa843f025201fc0998767144e0e743d18aef2b8e024c0ed87450e9637bc285969b154a5df48858a5e826722a43c08c1919f22cda03fca8f10be01fc14982ef1d6604ca177ca23297e128c51542938c0229d2099caa915de571c794912102661e344e58c4d058e0ebc1918e4f049e01b47a180ef102e254494491108463015466e88a900a2016c11888f9086a0c44408885311ca00fc08083d5078e51949dd88bb0492066c0cf898f0cae158c95680a50e3a0e94555820f0a520a4c2758a8f154629ac5528a270c2227b2149c85f052508c602a8cdd1152016c028823107ea10e417793b711aa4f043518aab07e229aa386c76f0ee2281a351c77b29010bbe118843900b64cb402a8cdd05de2aaa27ec7cb223e1c1a177c3d500aa08c421c82ef09fa016c55287a307ea55445548aef0f7e137c454874b03b6536c2cc86a31472535451046a38b36344c50544fd9152016c3c08c0e85df014402a8cdd151e539c78b8aa4846322a402a88e910a61c3411887792fe908c638684fd0bc6178445288a900aa23a466e805b265a0404c0d823107aa0f1c177819b033e0f64ab686a3023e602a11cc7a304722b2a3d1c77120911c3627e85e30bc22294454805511d2214c472805b00a21c345b9870f007e0404c0d83c70336564a386c8a900aa23a442984fd0bc2138c452881119ba014402d803f0202606c32b83c70a5209240cf87490e9a2aac149c293154a1c3454386e90f451c3625194e68d47))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2a6a028c06b00aa1a6c0288103109e0964470410380d6014408e80550d3607fc0818aab10721a920ffc06b00a2047422181ff00aa1a6c13a9793045a2aac41c90e511ce0eecab7843f17c2557a1ddc7eb1bee223a0ffc06b00a2178a08ec06b00a207fc02a869b04ea110cbc9822d0c62178c08e83bb1142489408185810e66145401f956f04e22de43fd87572b8e04a440887950c6228fc1f88a27052e35ec191925b129a24ec7bb96be8ff721845238a2d06ca52e451688df23551eae0e887188e67015434d86312f2607fc221811d02061a96682803e8b035e4c52b43bb8c620154bc981ff0b02110c08e92e70775178e0ff8aac8b0307fcbc9844b0c620474221c8830d4909d64548d0e83ff015434d84430e66239401f80551d261eacaa7405180d601443fd88b50f7a3742028c05511e22aac02a88f514d6015434d806b04ea1604387822d1156295c3fd805105ee22d43de87d1144e178c552405180aa1a6c40688ab00a20ddc1c1803f144e07fc4f6405180a2015434d880d11561e5431888b52012496c3de87d1007e04a45528297129a24ec2f18a2706460c840368c6d01de5afa028c0550d3620344558051007e10f442f83770706289404989ea90bf014445580550d6218c445b88b52012157c3de87d10cfa2a545738a250bc72e742f085e32c9e1c62406c85123791c3e6c0843b0e1d160602a869b1a06160213ac05511e201ac555805511ea23b4bc98631023b1e545568a3f14d604741b58a5707ee40246978c69227e0ebc1d8818f009625c20a4c77b2115047617e8a5680d72aa4406811d30620524035941e823b2aa44068275023a1a9442f803f154e28fc53586ef124a341440889092406282a484c03f00aa05cc2178051151e0ba44dd87a5144e4f4c4f648db93ca4f4c50f485f84ea047402a88a9077700fc1408a6a823b047440682750776217c352c6a5007d217e52b8aa7147e0bf41fb8b870b9a015434d8f3c8777052440680550d3622a4470883f283d04765548275029220346cc885f077600fc555806b80aa1a6c03585bb26362114446889511420a2c37086530caa0474adb48d98f9a1f3c49548d7915610d4472485f8776217a466ca05070a279a439c7d721d105263fd814915590eee02a869b02025f74bce41498292110c13a80550d3621cc1dd8b1d217a00fa1ddc14904ea00fc02a869b088623947498591077654aa439c14904ea217ec18803e8293015434d844311ca0524aa78b5720fd1fee02a88ed15591cde5fd833e8e67015434d8e9308860af4472427580aa1a6c406873300aa1a6c406873710be21cc11688cd04ea108c555427591621fec42388e7055e09d2466caa9101a015434d88730e6e22c442f88610ff610b447288a1154e1f0402a869b2e3e388242fc80d00aa1a6c21b88e711ca211c45588a10e6e014442f93cb0792194c2b095011ba6189c4668d991536292c51893d313f1233654c8a49145e4f4c4fb485f901a1cdc02a869b086e239c15b88e511460f1c0908847116222d43de95592f420a34b1681c92f5d1cde42f873715591cce01e8733237921ce454885511c11cde02a869b1d261cdc42a8b1c90bf203402a869b086e239455684439142015434d8442901b015447688f12df51fee52b8aab14d62ab47e18a3e8f4b05bc6b746a591561a9469247a3908e0de23c6cd7115391d9e3fd88908ecb2a7454d8cc915291c963a181f50f251a8e3bb87428a2f298452d8a632e02332212cc8a104b10ede077818907690a5e8048afd116d015602880552d8908c640f823080ff23cc653405b833e081202ac05500fe1a8c02d884f1d02151439291e70a8a00ec28b952e80b701fc02a86a300b6295c14b8cd70e1e29ac11683b722f65da47678a26876f0144547807f00aa0f0c555805b052e1c3c553875719ae00fc21e88ab11d22044351822d14d62a8c55286e724ee1ca40ed84cb076e30e41ae8355012e029466a862b13da4bd41f694470a3a289ca34838b14150ede2f09816852f1a8c52b807f00aa28fc17e8297183a29ac1b58d2f03b60edc116917b2ed2289c393c1a725750ede4548849247a38f214bc6a314ae28fc17e805b007e04a40288a8f00fe01541e18aab15462ba45528767045a2a9c1db83f5085e48f4ad88a6b09d20dac697829714fe2344aa743b7954a015403f86a31546016c01f8a3f00a22ba41e18aab0ece2a9c373822d14ae0bf40948a8f1d0229ac1b583f71a5e46e40ed923d09d20a5c53f976b11a2289c392934d119a521445285e3001e07040d283b70cad0a5e3b187650946133c393937b2cb20a5a3b3c3c31556295c17e88a91b022124217923d14d60dac69781db0e96235c3a2470fa8ae3602351c07f2f26213c2a28b6d2afd16064558435229e588401f4551a5b606641064531aab231121f8ca3f06ca289a18cc0ef076908ce454883f11e623820ffc43d012503260e7871e80ff0144b6280c900fe307c555407f80fe014402a80c9079e3074a648cd711de016c4308925007e15bc5478a3f15522a9c55294e714ae08cc64983651e5644c458b40c983fe22ac02d805501922aac8af8b5328ad03260ff88ab067201fc0288ae900b601543188861019208b45478aa314d62aa4a718aa714ae14c43ab8a2716421a8c2b78581063223a41fa855107e116063ab8aa90c02) (ReplayFast.packedGroup 6 0x189400d800308b21aecabe4459803616fc2908449895a003a060c0a10736006c06f8c130182022c1ef84e908921cf422c80030d591cf627480a10d2e05bc00d839b0f02178401f445988b21ab690485230b92159c2c280308893028400d839b01be01f4224869702de13a41f683df0116304c007848d0916194c22c80a10d2e006c1cd80df00fa304c060808b07be1124274816f07da003c26e848d0916194c01f90d124125e34ba081cb006216fc3fd44e98e7a11241ef801b0736028406f807d011601940608c130d5a01440018ae909d21d0417180310b6a14dc29384930976194c603912e8e831cf4050801b0736037c001807d0182091496d8199001e072c59b84db291a00c239ec0c100361e0426f85250b6a00c4371c1cb05c64b6a356c3df0142006c1cd80df00fa022c609845909d21fec354d74106122dda274c39b00360ba42dc824525b614940cc84db001d11663c387890ff511261ef80a10d2e055400d839b01be022c0328c130d0a13a472b87870f121e040018ae90892116435f8d97153913a6050869702de006c609820c87db0704981803e841b1aa402886ac81830e6c04381751b8502861ef84e9014216f45bc40a1818208341f683df09d21e243c380a10a624c8c455842b0d3e5bc2274c4e900ca1cf4050820d00061e243c386e289d31cf4050820d00061e243c380c1073613a46e1473d87361cf21f6c39b07da1cf60458503a6e23c321f6c0a1041a000c3c4878701820e6c00d83ed242213a60bd83df0ff5000e028800287db08343c38789014203041cd801b007605bc6e1806507da140c274848b029e1b7439e43ed80ca0fb239eccd507be1b8e574846e87db2de40a787870f120f7c1968ae907da147c97a8cd508df11245478459a91e1d042f843ed89260fb466a8a8f15d2523c2f9444995822b0c55d8d9719910cb62de86dc841b0284060839b0036083401d80a502de5d04949832d001a4b8a196c0c1073608340b78dc30142029400d83352f19083605080c10736006c1968dc30e7a1e34224803f1cae136c2ca84590012028c1ef820d048a0ba423784630b03239c298444981821cf4050839b00360b7496d8245038207dc371432d81820e6c00d807d08925aac196852309b600fc05782dd2f9d0cb6b5584ad16f10286060839b00361e042f080a1007e137c39e40a18f020e6c00d948b0182028400784dd0b0103061cd801b0c4e18940608781291623441ef832d16f1234600d839b01821e042f0803f16f203043c0801b11a224222f0c1f905ba0912196c0a1001e1374a4685e10659242626f88df8b6a1482468c0c110be1e041cd801b2916189431384ad001e017402c83df07da1964196485f96f212ec67547fb955a1fae6cb967a8183030402886250c4e12661ef832da8222ab2060c01b073603043c686250c4e0cb41ef84988f1b33ec3c39740893344bc24c931e865b0ba43c492db16f207040e780c10f1a003c1ef84ad0a62006c3c485bf065a14823c6c1cf01820e6c00d80a307be14c43c485bf065a07040e785210ad60f7c29882e91122091415d820c8e83365c32e8ab68e7b006c2c0c5250a46159c5bc432d86a20e6c00d832d048a4b6c0cc85810dc634d405181f7007e136c22c46e3841a00f401c878c8b030c3c184820d007202ba196c39b00361604184830d065a5e322c0c2e907be2ddc298d0d5155d11660078449815e111e0e081f304850d461cd801b1142228c9b3833716f207041a8824505820ba416e845908d611a406c8dc3088e112401f8531115e028c00784db291914c600d839b06a2091423480d905ba228c9b38b79066e070416082e908b211ac6e18447089200fc45095f5015e002c3718e2922b9112645080a50142053c457800f11ce5234242848b102214042b687bd15d621ac55544478736006c1a8824508d2370c31380d925260b7417488a3066e07045bc9367114222a45578447007e02842c0800e888f137c35d87471022165c329916e86a30e6c451833703820f245bc83df26ce228400d82210a6203646e183510c4e111c45481f90e7a1d04a46800f0d36112401f84710b6a23fc290856b1c91111e00d839b01b20d4445183370382111c01c820c8a630e6c4518337044207040d383dd07b60f245bc83df26ce006c0bd816f08b611b43f591ad0ff614c401e81f7057622bc02886a911cd14c67a3820d007e22ac2da885f0a4216545968d95263e44bc29894f490bf124c1f6856b26a6225c5758e008ff7006c1cd88a316f20cdc0e0822102f605bc23687eb07ba46b41ef936707b60f247a388a9115a07e439e8741155e00fc5968d9511a216d42cc85210d0a124c80988c7081a145a3f5c01b018e1fac0fc8741007e16d429247eb86a2083401e82bb1b2a17243c6c4e90e67002c057444787360f6c1e48f4707ba0f7c00d929301b2370c1a88627115e0834028803d05761aa45968423155a365c22346e387361a6c1ed83c911460f7c9b3801b05d20b74234803f252603646e185b50146189c29088d1115e15ac028935328de1a966cb8aac8d3702842f1c16f1b05160626e948c80cf0df417d80668ae31de438b4515917a15a437244438b16165c37142598bba177c007422d914654b20ffc8f723c904b6097812d068104762b8879e82070144557406b953e5a9456740558f1a)) (q (ReplayFast.packedGroup 6 0xfa726c17b0c4e1b92725c00d2e6d304e25a80308147028c609800e9c7317943554e2782a20832712c2eb1121386e1f38ba5232d3826504947915350206040800e9c0f200c3d54e0398625f32700c4f92965269e34f89a69bff1ebc6fdc597041937c62c9814f007d37be1c994409bdb003457f412b911a223c2dd91a902561eda6f3d7f70e922bfcacf97ac9bc3003400495810e6a1c62506d34914190dce1b98ca09baf2fb4039837d0e060ca26e8c14302820d726e3c74f103a46344344c03a4b6300a24dc90d09362c8a6e0c7b50f7615942a44dbf871e2ec26cfc4312229365e01d803d0889365632e8ab89b0b0c7c2fa461b8b5a186a1b1c2f506c5360e34785a09afb20c420788c49aeb23f47384d718de23b5a6b7c8f111424c722efc5df0bba003c6b2c4bd10092d960df8b652d1d147626e84af0a392ea65d4877920e92f160a086dc9753579c3058bc51f1641d20e8c7190e2e07445d44d63811a180a5e2c5df0bba003c83a81c91789356636d934d117a15a44044d55a8661ecc8c08539007d35163bd93669a7722948db4d37951e184c53f4d33a08e2952697c667154121763a297f710b934a64fe8371149d032e46380cb14ad3496525837113f134861ef96609a3b1dfc174823e9a2350d4a144d0f8ad6181a685c1c104b1341631786089a0720dc3f488910ac315843d94cef9f1e2a7a66ac7e90b822232668c8ad03f61dfc7d74ccf8dc21b7c2e1862c96cf210447988a904ea4a3c2c794cf27de2d9a660c4df1c5d32d60288aa0994f11c4090968c994723d4c17422b952a1d8c54d411f823e08aa641d67514ad31b604680308b470bf4434886b0b46362ca5190ed160931ae539875f14092d0e313801b168531a68129082971f06641024b77835e0c820f8c43b087a07c401f430f87321e1c0e78b7723e61c6c1878b8e98c3230c15388c697670e6c5d94c5d8f0e2f7a62ac03f0d3e4ba2627c86508a9310681f93d3147130a68f388e30b2e239260cc56b0bfd304e91c871698132bfc24687488c37059430d86c4980f1f344594c0390e62c8a600cc990bdd2fee0f18beb97ca20bc2bf872e97d31fb47e44bd791521dec3a44bad835e3b9444f4b97966622f25b9d0f7042d2d9613f824096c324d446288c308261a344994b519e7e3ef435f4b438b861e242924b3f85d21e246b34b358efe463a58ec42b06a52c461489196961f16f4704446d8c1611b257ec7790e8d2bb6015825f26b92ade2b386e09387188c7c249b9953e19c457149a18b0a603c4218d32932701c42f8497d803a149a4b8c11b0c05258e2ee84b70c0d250652780511481249612683ae92434b9453a48dfa6ee00fa3fdcaa3155a198455047418e822a8a3f5c58f06a11e369898a4c8e832ab433097af15411cf655786e380a2523c54746bb9ea6389c69b46ad9782295a354ce2515c51a6e4f68aa3194629aa2f1ca790cce29a22c2d80f1845160601e82ea8aa307dc9434181a1224bb209fc125027e0602274c7d324e5133626684cf160d11be331979888db046c2ff445ba0e60be466f87de88b358fc2f94449aff2152a161c44f08a20b0cb954351829e08320b7cbd5160210a45b840c189ba12c429040a180622e946b2407d8736006c050892106a21e042f0948b08da00c406082e929324b6c224803f02de036403e845909ba5602224c5bf121221042b588908183030431283df124211b401880a106a2006c1cd87810bc2189c224807d0d3600fc42f8d8308de137c48486bb034e15ac234824507923d1c27487b708b513a600d83510f020e6c2f0844900fa1a6c01f846f034e217c1ef884b08b75314a7a4449924211b401883510736006c3c0948b0892403c490846d00620d441cd801b0f02522c2f080a1001e116c2f180c1124211b4018801b06a21e0429085690b3618943138ceb0d76276c450874310220cd41ef846d06a20e6c00d878129164b6c1e482c126a655644368aaa88db0d443c086e286a30f7c1a843ed88520d4a1a8c0c10c4a189c1cd801b07da01943c6846d09d20ba41a892d889d32ab400d839b07da01943c684e900360e6c1f680650f1a030431386250fd511b63c480030ff5116e256803f09b6237a1a8c3ed00ca11bc110835101420e6c6c1816f16f2006c3c680c10c4e116c2368b990aa200f415d820d1b2a1602237c0a10736360c23492da87db030431286270c160e6c00d83ed099611bc3c686ad05d24b640ed8aa71a722a92237c0c107da13ec2838afb066a1894313860b0e7a4b6a1f6c39b00360fb43c386a887db03042c289210e820fb401e80c10c4a189c30580a10736006c3c68d8308de1cf41a8855108b62e62490c0a10736021c0ba8d828e830e6c00d87410f0e5d04468c30926cd1d06050801b073605bc06c80c10b0b1894313860b08de161439ec2e90d5915461cd801b0aa209121f6c0c10c4a189c305839b00360fb403e803f0f1a2de416e873d08df1e24001846e8e7b091496b86ad0b7e22442b585208d5b11bc274c0510a610fb627483ed000600fc050801b0736036416e8585866a4b6a1f6c0c10c4a189c30583ed0f0e1e2423743ed80360e6c1f680c10c4a189c30580a108b211bcba090d1007d11661cd801b0b0a116401844e980360e6c1f680c10c4a189c30580d10f1a2de4274846f0f121162274c627041a) (ReplayFast.packedGroup 6 0x46a29a4c4dd16614d1e184935727fd4d1696f87b4a67b071c01853338bba180c2ff808929754cc62498fb6a65b0c2c6fc826716594ca63da87b90b221522991d03f2bc94c8601e959ea63b00f401c820d303d4c6e0f89428a633101c0ac845088b311643845313ad622b5a982ca8510262a1a981d6c115a94bd65218ac51eb22c32976d4352cee00fa975c8370f69438624e8708a00f401c8424c33914a17fa1bcc78118650bb621591ab05120bb48708378a21322a447a982f22113c0e2028f02a0c3470449990fb20c14ba6789818092c7258c19b52e580f20004bad52e38f022f5296fd80d261e224296acb311675258e4b193fe975f5bf496f92d5175d4b7e59492db8c0e4b5625f909ca5a74ffc95bc4b70e394aa63ea8b148b3b1a1c32f859d0d794a764d3979b007d4a4e1e68806a51f19b44955289903e5d82943c061114d10de47188e1086e269a93dc8e106f2269a93bd0df1dd60de401f5273950e36645444eb7945a30f454b4de79d6e379a931c9ef00e62a426e4d04f1441111e00d84470b86189c6e48527090a1cb663890f901bd0a9639682a50e51493e203973ca49706cc06f523d91fa0ba491e52438f9e336c5c29079190148f62e19318a47353a442385c30f1e223a67fc5bb19fd48ce4788d2b134e238290dc6a124353d867b08532a463173c912c4a322d5488e3bf81fb0e8d48565b48bcf0e8d33fe4798cfea2cf23f45b491672429486e217942ca42b2da401f82e1111d337e17f8cde9a3b070468e5213aa162ab2864c62723a53a5618490c88f8f58dc74a838513ee1f1c4f9521185ce00c2901c9a711cd47be3be85b911193b8e99d8ee3171d051e8f78147216147beb768147001530fe47a8c3ea21f1af435f855918bd3fc60248ff097cb2f94417910ea3db315447151e3a5ba0d528f0c4a30ed2184c44c8709188606d40db81af1dda246c493855f0ab217dc27b8073002905ae8a6816aa3ab0d9417a90f6a38f20bc5c551c38efe0ba4900889111fa36ea8e0c69324f546fe0bd88fd1765430e38090c2a34b21a443888211ac1328e47a8ca3234946f68bf842b1e4146ee2ef8f8aa373053405451b78d563ff28d7c19903a51d6e3ad8b41113632ba5b1c5c7007616245b151ad835e17ac83951ab82f60e4423851a5934e22a45e98281007d442e455910aa34755847394e7f972a39fa8c7c1fb115a03c41ae518d8b060a6c49949bb91e610ac5ed89bb0282506a8c1c7691c292ca659481c904b145f63748b149df322ac77c49938cf6264a8bdd0f30da22c928b7c7d5036e421458a51659046458620288c4a2bb1a3c8a686be82b71a3c0ad514f8ef605bc924512f85f601b419245eb913222742f551159136375c85f510b91da31544419109934e2392881c8a919ba1dfc5d08c291f91126e7af87070e0a06bc24d50eda1460742875c8f51c99422e690908a924b0bf4488890d126e528c49250e989762de2007c0a7001e56f2872c6230c06041c0d950dd8402430612c88a6a17b2b0c2d68ade85870dfc16149bf9e5626fa3a7c74f21b9016602880589b8f1b9c6e34ccd80a23332572c14b15c942de3b19288a047184c8114bef801a51fa1a6c61917dd0ac6158834ca04b1d3cbba430d861a4092859c8371c693e162ed8f0c84631d3c1184d9f8622367a085c8490f65041e2ee8f8481e3514461c400f81e2003a03dc07b001d0186030800e80af015c007405380a6003a02ec05d001d0106020800e8017002c08340098012042a858c009020d02a600480a8815f00240574bf795be2fdc50c50a5943233dc5454bf797ee2a2a84bc9eb13de3e3c4fd50958bc629b2849c9f913ce3acc4ef5091838608f411f8787003d423e32e9766a047173c811507f8b9e19942aa85eea0bf00f401c820d1019396647a88831cb12ffe0448bfea093230cb6695d2a083604c5714f939f26287281fcaa70eb6282a055d215015540f60bb8fee98ab220c21e8c54938b28fc5538a5714162714535503bb0c2294a812c1c9034937e66fc8e0d001d26e64dc8ac48b43435c8148da50b41407e4998296a02b2b8cb6088c49b0732cc34690291b05404e2ab8868a023230c82e88c48ae715cc397500f8fda2ab2806c4b1308d400e0bd8ffb8c4e1b72156c8ab06aa0ab472c4ff39a4205227f1cfe315c13fbe36f86e50d3e171a7f1c05115693f6604595e29f930544c014f5d957a3d745624fc582c61b0a7d5cb690e8d3e4e51084031469216e093828d066a0fa202cc311086a235c47185970f5e216c9b482b7078e0f6402c810685730ae41054f77acbe29e27b5d7f113f93d9e3ec90b09ecb213cb4b4f5b95762afc3df8ac09b2b365454f4f538b1e1eca79ec52d27653cbe15a834924d6609a790d17f109209d40a8820d185238cc2c98c8c9c170d5c1aa8e0b0012081a78bc0c706a539e601f80a5085239e278ad543153d3c4684b86029df342f477c87a328ad3bd677a86e9021e297a605cb69181600fa77cd17d134e457a46dca3711b6295277acf6b14553bae471815111c132ae53282f71469029e053800e940328745228cab14013b8e15d82ad111d3b7601c97b09daf1e0cbd44ecf8f463962764c2e1085a11c2755c89108d6223274aca150f8e2842749cdfb11c539c6170949a9cb322ac60a8281274d394e455842b19ae0a04471869f0562))) (q (q (ReplayFast.packedGroup 6 0x11e403292e5202e33d45464851852e179c05b88b7116a157c804831d10a2083c1bd8f9515ce1ac433e4851957222d43e888b7201236645a2429790a202dc43088b50fa240246cc88b715720a5c54f82a1168b2d140899625192e0624888896e968b22d43e888b70abe40246cc82f7122e24bc9e2895312c225cc44f81bb192e013c5a24297957222d43e888b70abe40246cc82f724b60a5c497894d1276258464b8a6d06460dec0dd8001168b0624aa24a6da4b622dc45a82f70bd201b444f80ef026a29b255cc0b71162218445b88b50abe1ef48048d9905ee0c745c0832706be0dec1be81191416245c497892b12a625144b992e50bd201b444f8a6d07ea0c64ae48ab92a0a131461c8d5b22ae2b5a18cc40f0822065418c4a6dae62551c7d2819490a302dc43088b7116a157c8048d9905ee3e3c3368a9f122e24bc495894512e60a8416e8b81064e108e1be92e485bb22dc33688b50abe0bdc9f78850816f22c417b805108460b7445a88b70abe29045c0832315ce09f448b892f12a625cc05b90950fbe366464b804514da03bc55acf8f151d29b601983fb139f412cb9847df956a187e7c78a9a816f4fac21182dd148222dc57388b50abe2e0413e8029139e24ac35885e70cfa02dc53b845b175a1f7a05bc2dd116e4fac5208ae705ee22d42af8b8104fa1ac42f3867d125e25cc4b08917128a0c8c0328d990fa24b9464b863b14da227c30f80b70dfe48ec5a24c9785ee0ec4b12829f209529b616e88b527d629045c0827d116e2b9c17b855f0bce1ac433e863b113e063474c93eb05ba290445a8b8104fa22dc57382f70abe245c4a2892f12e60c8c2f38d9925ca3dcc53689610dfe1dc43e88b2312ca0194378847919e62d147e182cf1d6611541fc80b51d7d2d16538901714cd29b616e88b514822e0413e88b715ce157c49789610dfe12047c44a4186ee29aa428d3c5113d211e47a92e714d910b647a88a9109222e216ed3eb11ea108c42382dd085a269c428827514822aaa536c8f511720a04ac74a4180a22a8480488b715ce0bdc45a855f122e2514191892f12e63e3c9728f7312562e049f7889f031a24443788aa690a3211c554442d908e2aa401e93eb108e0b7447a805110a24b9c45088b71a5e108c02882f7116a1ef43d991a9232a2d1454d87d115290b7647a835f06f60df45058a41134e10b416e847102f627dc441966a94830d9447a8051063a3054b358a41192e3e3cae54847a7d623d421188b1063a0e9c6cc884706be0dec1b2837d142e292c4fc842b02f6329ca4e9055134e00fc901858b0dc1211e02884231b322ad45c0845b916a22dc336900688474fac02882f710c222d445b87bd0abe29b421187950f9e542c4238b8106462b9c46c8029139e442422d82f71d6e2a442f4806d1fd1116e3e7855f08b63adc2f48a90a2134fac45a87bd14da108c3ca950b2212211e478835f06f6282c174878519fe223c423803f085e45b2884c8b50bce1f3c45b855f0d622e04573867d200f236475bc55f05ee47749f7889e94db29b475b88b7116a157c43082f706ee313444f832315ce401c8e7818d1256474437a879b076a2bde022891094db3adc45b88b50abe1ef49f588f100a20bdc536889f2212477453a87b504922bdca2e83ae95ef0bdc9f588f1116a1ef475b9109116e157c0288a6d113e477453a87b31162425434f89a70d4249bc44191a904b22bdc8ca51dd8dee1f3c9eb5109907220fc8ee8a749d6f29ac45b88b50abe4fac35882f706ee31341918ae704fa17a433e93ef125539f6a54808e901f203c5534d7f91e23b3a559c8f111ce507c98b48b991c635fc47046c7915649ea211d3eb00a20bdc21186c72a162acc56494271d1e22e45c08a150cd619b40db892b27de5d443bf921b22cd1b1e9f588f100a222fc17b831d10721ecc2948e7d2212238c03f920327ee2284342869f29d20b841af91a90d8e48e419185ff07361cf49318eb7113e19043738667152939f61fa8e7d2e614fde41c88f100fe480c3678ec888474fac478831d0846069c5c093f7284f23c4a13837d02f627daa13c37b06ca0df45058a4913ee10ac5d94423a7d623c4211842f085a00fc4d3941f99fe16ecbf25417890a1662211d3eb11e2505c21188e7108a00fc38c88f102e65b2aa0bd3eb0d3e269c42394170e39506e39e889ea82f01448d487b315514fde41c87b5139248063c29200a7eb1e14174871f1b9a225c25f84bd0b894fce3c282e9071e091a9ebced90f364f5a9f7c63b1dca0624b1253eb91624f8602887fb116d4f5e74c83b4975b0bdc1bb8c4d239e2eb29e2c27d285e1bfa7e4d8111f9133c6124819f19e20eba7d2c03301dd3d363bf92008dff1bfc7d2447988f23d329e1c60f167217bc96690aaa7670dec50d53ab949e0dbc50d53a78eee000a9d1c77f00054e7e2d286870d794e364ca84a8a7131c5cbeb880aa7071de400153799652022c303508f8d16423a9bac6ed23d54dc639e8e9e9b3b169440b90b685530b1c89a83f91032093415446738ce636725a3c2f3168d4db6374892f125625cc488847723fe1e9c40c8250a6cf2e4c8ca4d95820636529afc9171256254c488847721e121fe456967710fe0d5a994c00d2651490e3e69242a6b70a3483e53599566199c54c53578b7a12ec2934d0d9a1a282a9a8d1a1007a) (ReplayFast.packedGroup 6 0x1e140e783dd16e937363fc8db69b9712dc61c4d2f85fe5eaa157c77d18460abc5d04d2b951e342e32e8aa299eb365c22282bd1e5d03f63a6871715d503ce133825f01fa03cc29e803099e31a141fa8d80994f00bc7a34c978fa22aea619c6791ce5306e7fa801897db22a45d94b4d8eae2d325d9c8f1246634ac422929c975b0ba41cd92d8968b03dc0184ae796ae4eea55cc8a10c4650340449412956305ec1c786270f0e006c6e1977926ae41f2428c38b10a12a4641d953094db2efc3704a0d8b8223f476489ef934e1b824f3c8411a21277e3c28bdc939f38c461c489581e2453a428c78711a120ee68592a28e070b8c0f9969e8c2b30e42578c328bd30c449cb44c591560c2496244818d12589a22dc0730c2a306a211c4af0bfd0ede3f292ea864f5da43f687172e3a158c84e4319a8661d2a16ed02705a10a8687c95bc852f44b435f427794ca000451a4119a7624e0c5ef40ef916e19b4335892e816f18844508bc2809f2f0c0184049adaa201a000c0b700022aba001c62123a500060008003116e0c74bb98e63021e0c9c2f44001800622dc107800114822b9a000c8b5116e157c08c827d05ee245c9e289530001000e001844b05ee22dc24080490cee044c57383270762282c1fa82e904ee108c5514049916a22dc2af811904fa0bdc48b89530092043c10793c50003227c16e804f000206241d783b5082203ba027c119116a09f445b855f125e25cc495895f122e254c17b81bb18b25afc02780ef006604d44e74049823222d445b855f04fa249c240800305ee1ac447e817b064e4f1444f8a0b17660fd4b989547031218ec776867c8007046414b82f7000627e415088b5116e0b741be8fb918a63dcc13e855f122e24ac18c867c8007000c087820f00920b7445888b70d4a179c087820f116a157c08c827d05ee27bc558837d18a63dcc48b892b06330c644a9895f18b20eda024c003021e0ba445b88b50f7a04640d386312746012437d871f0926131422d93f51f22007c233824688b7043c10788b5116e157c08c827d05ee2a4c4f5845b1a960df47b988d9122e257c4a983b7837636941db40498c62000c45b88b50232542c3ca804929da1c0c22d84c58ce22fb44f8445b93d60df47b983188093000c45a950b0f2a18c4087820f116e157c08c827d05ee179c22d966b06462b9c48b892f278a25144b9889f25ca012418c445b8bce000c45a87bd2a1613143ca810f274618c41748119034e0e3c11f81f3008227b418cc8b5116e157c08c827d052e0bdc1be8c53122e24bc33e91d112a625cc0d796bf1b4a03ba001c45b00061ac445883a7116e0c9c18c85e995ce17a218cc8fd063a0d7cb358319141517a617b8119116e22d42af93c5113e09f435883230bd20b7433e4327823222d413e88b70abe0a5c17b8e8f1bd20decaa3832315ce47444f385e9064d116e3588119052e0bdc45a88b70abe09f422d8e8f1bd20dec5738f9f23a1116e22d89df05ba4e8c4f742dd823222d413e88b70abe0b74947445b823222d413e88b70abe0bdc1be8fb918a619f416e892a80071ac441d856f02320a5c45a88b70abe09f400188950bce21444f7845b0cda474449581b505b9214608c88b504fa22dc2af82f706fa314c428867c912b046445a827d116e157c45882f7212e0df47dc8c53152221467518f9c80071ef49d380031b96542a41dc5bb11fa04640d388b50f7a373444682e71076165ca858d7510a21c7c01884bb1ba521462dd88fd10a2373438f82e7097e35d401848519aea201a3cdc0d901ba189c01043278c7619f218cc2e9286a11c473e8173247a00fc00f97d0825716ec6e688951b9e45e208cc2f7064e2e0414b88b5116e157c08c83190df62144095891723a2254c4a2837d113e1e6c1d783b5026a011453680ee93cf22d417b889f1bd21e6cb98412b85ee22dc45a8fb302565f5433885e707ea1f3c138831909022e041af88b106f63134505878504ee2ae44f889f7212e279c8ad91c52f0a283401f4ab987ea5dc455c8a6a84ef0dec5058365168904ae17b8327116a09dc1da804501ca3ecc09a83f50f9e0c6445b81190f7a12040328b8106be22c41bd8c4d06ca0df45058079127e25340778631171a04ac5a2ca43147246fcb35412b825627ac53486a515730ba4211c8fd235504ae3c283a708461c6438b81c3096e30e4ade90f9014e27c44fb89e71b6623f4095485185ee0c9c45b8119116a2e042f4804910a209dc7d983b5026a18ec077895112862ae2428c0490bd204642af8917128a2ae218cc2f7064e22dc08c8b81063217a4024885115730df403c4851916e22d42af80b705ee24fc4a2894d122e41ec13b8fb3159e0ed4208863b01dd0c665c0837d05ee227c45a950b0f2a0c9c45b81190abe12045c08297016e0c744288acf23a20decb0882771f66282c66883b5158e011437986f1122624544a9894512e60c64536cf8f00f1214645b8119116a157c17b907b20e6245c4978953128a25cc97296bf0cce29b2240c2971555108e45088a504b2070c67894f6852f0bdc45a88b71b3240242af82970bce2144336848117020c9c48b892f128a25cc211448190a202dc4308d99201222dc45a855f0cda24bc4b98c9701d618ec4b08917128a0a5c2f387d105ee0c7444f86ff041e0a847ca93b3159e1dc47c483230902)) (q (ReplayFast.packedGroup 6 0x2d1aa46c8a926754ece45493b286e7129424e8373204a2c6a9bcc4bf26f13a4e4558e931829522e6dc938496a722ac9958db916a54946a33925106b93b8e66e883f1742488c2c9932a96271ddc785883f11523b8a466cb13119907a60f483ff067d5216200812d08a15206432928928ff113c0978454a4a7494c395892b030e4442a39c42f00fd141e6d78db3111a414428380310a72166296fc3b7106e4b7aa37caa128d7199c5474f7982d21152793c3851e4d376e1b582f5064644846838ddb1256010c7bc546986d6100c8ec8bf8a23f3b943244d6185ea40aa2cec0270b3a3c743e985ab0cbe21c435e86c505361a2c0b28d6092fb1e0c25e86210b8646ec4be4b7d8ea248bc88f8b7ca8c34a944158ad0a8bb4ba43014f91839a3e42603c675180d516e8e09077126549aebfc926a9ecf0b347b3434180860d02a2cc2652a41515e3da930f11250ae60b880a501c1082e5858aa48413082410582b905763942a28c53321e1513e511807313d10116022811101d9513651d911b14cd326e32e8c9a98d34a048d841238246060a5b1cc690ace2d8aa25c89f0f3e1e84181852f0a56092c58c5449a3823184582544783e64bda693ca9d15861a946934d77979235daa21d0b50e11510602888490e8a1d0c26f84dd1b82016e159805aa87706641035439886a3942a17c03908725192243c4870e2d50ae0908146a653242c4ae4b1b80da2c6a968c9331fe91e9621787a49cff29dc1b58a4a999b3a0460f8aab155e2a9c53f918b1546206c740918b183e046c6768aa118f61ef473f853f1999492e5938328a41b0e3c07881fb287143ae3f68717028b12fc5ca40cf9176049c14880310a2a15a436d81450ad617fc2ee82591f3e033ca1283df2555033e36d8145024e00c4875808b019e0fa4587843716de38a2236d4e7092611b28b4c6091fbf0194443c8870e3932961c989c7a1f20d62381c00114b116d60008a5685171b9c652427f9bea2ba4305811b04fe0a2c9068a2682072ab45528aab21aa35b40818aa085170a2c4b8437b89be16e4292428b80ca28fc17a95a684ff2ba408d8df515e2182c13f85b5144e3e2c5058aa5036a1dac1bd828a8b6b182c9064523836a0a2e1458493210a1c22145c11b2c62181213fc27f08da2ba213fcaf10a461e245558787154a3f7c4e38df500360e4c574860b092612e425780310b6a06cc0f981bf047a09fc145932929c916d61c980df215e1c0c87c45239fbe2ba408d8df515e2182c29185b49fbf37d4574860b011225c22dac01b072616d401f81f7050e013a291cdf515e2006c1c98ae90c165a6c052918f1bde037c553909f03b607cc55281b3095e45a429145b580360e4c2da803125a212bc14381f321f2492a143c243050e09122dac4b90b6a149a4e3c60b15e237d44e38ae89823395c1a8820d028a03824e3c01b07263f7c4e38c11097212bc01891ed0365111e3c48446a84f1df441f82af2861507ebf09202a7ef4a2484453f5acb655529f7c82116094f5e00a891f126d4ece13a8fc922fd4ec601e803904194a6e5d58aa881b705c498880da9c7b22a401e88551c792d065bd929a86db0db45a053a7a556181a9d1d18d124d4e5e7539430a60f1a1432b8e5a9f1305449834445888a213c995431386263e2284fc4bd213e3e2a222d68908891f8e49789cd0fc51dce0b1815d0ee54e0e12c8606a6ff00f44228e24a5cf0704af552e583b634c2963c08b258e483296cc08b1bc60e34963d34b04b14b16b7187f4990f27b45358c8714fd4a7625b8b308a07022c1cc85029077229441d528f915a09641008c08a4f7022c1cc81cf12c51606be697450b021712931c8a124760962884c4bf22111d8653f8761154d48ee0fa8dec8ecf00ac3b3828716e948e64568744a4371e14468c38b11a147b60f9950ca3bb17ec12c51d3ae3a1c72817c933205d471642d871ca373286c9ef8a02a2db1894304515ba8f228428abc8a507060e044f9883b1421453e408961b017f22b405f512d8bbe4b1a84bc311212e00fa6e6c1cf1b9a47d2884c7f90e3d43260d8919ea12f10cca325095acd60c8283ec8f30856239a82ac8b3200f352c7fac7cf0f9a249a7c0c6490c8a3b94331892a9b23058c0ae8f8084f3364454b421b8436087413c97069fd33bfc5544fc389462dfc382827d2d6d3e96556978f144d3e7e4508c1900613e765098a1120e2285a76dd8551db628427c4c35923720d52636cc6d26a93e16455883923d93ac699583549cfb5a8456b4e058ebe2b4a2c1c2fd161a33642068eb121ee160c73d804b1aad0cb61ef832d1e5e01445568499951e3e3c550432d89323e141968a3f1cfa01f405884eb155e0f7c9bf8ae9151e381417e83c9116e298a702caa3219a43dc79f8933126e2c144c8894914162ab46228f890ba63d5c04e8e049f1317bc37e84790aba12a224cc32d1e5e12625a8cc611a962d42797c62501162de425c811b0c093b3e505877115553b2600693529913320c87b432d991205ec313832d16f13ade2068eb3a1ee4412644c685147e2abc66c83c914ad1cce2e78c88865f05ec9ff83970e660cbc06e4e7dab3639f2399c8a305021cca73ec07d141539ce0bd90c89c63542c6b44c7b8ede31ea6f4c62311da2c44a9885ff2dc6426c1f44dd3915a34d45b4940e85db23d476782ec9b9f) (q (ReplayFast.packedGroup 6 0x1c72066d46504d600ac0a340c5886a0c4402880cd04c20312066d4ad046903160288aad1156031471c8be12a0503169f089a711f20c4402884352a4e4ab412080a5018a03342c5803e848322ac9f08bb3134e1c444c388f9033609043d780a884830c4402884352a4e4ab41d2800d280e214c5eb877b09c60904282850917894f869f08aac846b54241e34225844a08d49565141902222ac8a040f38f6a03cc3d952f791c64bdc4745543a2fe4bdc6c051639156458aaa0c8f1283e2ecaa9fc38313f954ce41f9222aa5f20fc36340718c2e17bc2f8807121554eb60fd88ad210f03c48f14cad8cba32b27b9d705154918de31b84709633421c42c8f731f6a06bc58c4f8182c64eb2322cf810cbe1912a96c6c30d7e1974aca4f2581d20eca669c63d19a5094679282508ec31d84505552b94d21974537458b8b2e162c36e4fa59f4a29aaa93c19f29a9425e01d8039212d51f6246873900ba0d72867d07728913e66297852b163120be43081b7035e06d47cc882f219e1aec5cd8aae905f20bc44f86e715ae5be45cd482f8b9e3b942ea85d712f224344898945105e29ec948832302ca058c03c482f8d122e6c46196f9105e51247d88a50a19f33445578689173631844618f4f0dd220ac44f8ee5126e369452b4f99a372281272ace5512e127361bb90ce8fc33b843f0911d02c6273420384051f3200da9fbc8192f2d4a5e16787572eca1154a3f81631c9e4fda94ac5ad169924d61bb88b7116a19dc33a87cf1eda2c8c93e8405126949663f287b5294a1ecc6dd94908d0307ac0c7800518b516c62d886bd1f8a1a0204fcc6326d6027a8ecd2591f7724cc8ec8d4b1f76249a8ecd75d23af49fc94b4341808e0d027c6c3fd23ae253c59182731f1936461fe91d917e5012e17e83f7252a0ebc1d88451089e09cc0258d90a18b2264862445988b24dd424e8c6e84a7094c1d7431582360c52253cc99094d457e21a88ab11d6457c72d88e291cf20e447593bb07b22d5c71a45c5907223ac47388931b7215842e25253a78a494a49ac9350d1a2c1249ac935118546668cc83ae83af23bc8ed88a903ad3246395872f0de2134a339c4a30c321b9c3a885ad19224dcc0da81b7035e19cc27b8dd71df651f2168ce4305a154861518bf4aa3b19d47de86c4aa2b3184a4e55118c4a108a4bfc81d12fd2f462098bd08d4b17fc352550f87120c241aa550da0f645eaa84c121216150be0a5942e9d2723ac5d049c7915254244e34b1d885623bc58e814f1d255426454932b09c21d2a24ac61306ee008c79480750652227417c82fb0be617c42518495022e242c22a895d059e06eaa83c81b11360be417d9165099a1ca262ac8ab18aa2392a82ceed27ab227c17d90ab27aa17caa81d1f5270712fc38e81c9066a4e0aa7dd60f0ef64a3a255c75d095552ce311838d258d126e01686230112182499984c280870d8417a845106465214059804302d2126c4ab5141a282529a211c259084652ca8a2d6ab29f645127c8c7871f2153f62e188f1284d53ee0d98ffd0749539612c8423295d536e89b92048a230fdc28854d9a32e18840678602a593228412c85dd03ea1d143a594cf2591395699981b28d9b223c36688908a230bf46988e55075e076c28854d786225356a1583c6a9a30e44188887e93bf0ba44ef50e785ea43325a2c5c30f06223212fc75f29421bbc5f28d09170a336c09e8bf481e7099412f80f3007e14e48738b448ac315a42b05277915649daa63d3f502f236ba7cfc02f11423e7c2ff85630f715306ad58ba70c0606644508312a7c7022c54888a528192e9e12c8ba7295d4e9e0bd862320b62de2506ca0d16f1407e814901ea70b1b9c5f2917aa6770a8c90252f7934e241a4ebc9d705fe0cfa7f3c8ed1156442c21b805911ca21544d34f4b9fce3d2a928c86f10d609f42ac8b22a49722ac8af93852655396e21a88ab062221146fd8351029649425dcc49d0e0234bc44f407b873601ec06c473b862e4bda290ca5727c6289a08cc1191aca12f4675877902363e2c312871b034e2ee45ef87bd225a019429096512d56028439d918f116a492c519473b8ef2046c7c584bd023233ac8968d650a42594439d8b2b290e4b5455786251e264c1c5db452182363e2c31284bd023233ac896852125011cee08c84bd19d63594896873b01e2611239dc77902363e2c31284bd023233ac5ef8bb9225a3c4ca4387bd114e22a44568e5b16560284983873a9cb7148408c473b94ae22d4b734521824e44b208cc779023612f438d811920ce4d6c30342578d0a095c72d419d96d24cea08cc77902362f7c08c84bd0c0e20049ad871a82331de408d84bd02320674b9990ec833b1de425e871b0392046c5ef97a70c0e2cac4ed8ffc82331de408d8f8b0c4a007425e8bb90e362f7c8d78ec7139200340ce81192f4e4e9a08cc7790236521c25e8bdf023214843a384df1b81148642588a72ef61cec29054bf84b2378aa5ec7b90f6a5a242c892d6a617070c3bd930aa97320dc4484bc5829e2f12a59c2590bfe180c25c9668a95f0964b29417f803609040bf81f5007e06cc06d549da2ba3cfc5fa4b51a2ba2d42a4dd08b24f64fa296dcb2925b617f438e549985d2340c5bc441d806e1072a25c89f060a512aa4bc81916094ae695c89a6a92751c49d495c6a91f1984662529da53a) (ReplayFast.packedGroup 6 0x1fc43d547fb91da49da3efc8eb1df11c4603f8aae8d4b1214700467589623bda32dc8ab2811141e00d86270572141a32bcb6919f9141e0fd801b0a0d0a1e00d8781050d194e662834d0cee19d48048c61229a3e5a2e2c6531541144632b8aa08a0f1e0414397d111bd141632d8aa086f323ac46b924a850f07ec0788379050e452c6ad4499897a18942ef85fe88cf1d5c3954463a6de2b7a230c891111a0b844814439a4fa3184499442f8bae173c17a919f035e3b944bc929102c6059474e43c394c655dc56642b5a4d61d0a13ad039233508d66b48aa280ff0f0c03f423391523c820cfc89f01a30bd451f407f80fe4f82057c8f300fe20e4454823316ce4fec106407f80fe29ac41c80af2a8203440cf8a3e81a323c4901836b0a22295a057c0af01a22fb455340d1815e20e4478807f033e479c553805180a209d40a889a7179e0ad48cd982709163702057c0af033e23c41fa80d12ac649b411a43078f120c1a1e2c93b1216412c24b423580a208d4550426b947e0dac535423584d608d4552426b913a2ab452b88b70c760ec211ac6e702fb320c44f40d180fe20e447880af00761a7c6b785bb0db61b8411a80d102fa18b499f802d0c0e4d547ff941681a320e4478869f11c2228c03f819f265e35bc0bb80c701a238dc6d78e3501e6150cade42358076189ca12407f91e220e445c807f085e237498b82350b761b6c6ba850684830f746d74235848201fc65193170b7620e447888b911ba02bc3c782351119090603f93170b7620e447888b911ba0ba467f82359aea36ba03fc0af11e2462c41c88b91142328c0cf954100fe1ecc71a87bd154e0f7409395c7046a124c1e24235917e08d203fc8f11072480c03f869f2a8202bc45c88a11946067c02888bf235209046d783dd024e571c11ac6070469090617088bf29d2568468095c70bfe08d639e80e1901e227a057c83900a21f9411a87b3015e23c40709201048201fc901858f29d246a46808dea848320e405788f101c222e43f288dd1565038605788f110721f943d9823500a252442dd91a901c25dfc01f84392b0d038605788f110721f9411a87b300a22d14120819f2a8203843c289c4815f02bc47395e1015e239c23340af815e09ac41c87e50f6608d402880e10eee1e14230807f22760fd48a3446190721f943d98051046a11848d0871d01c21e0caea95750f0a1ddc0578e69115630e408d88a688c320e43f287b300a208d40708783015e18bc135803d056a0aac8d488e90b8a228455686a5116d03863f280e0815f20e43f287b3046a0144057878301c31c649a88f82815f20e43f287b3046a36ec05788910556468438c40af90721f943d98dbb04d608d43c28021093201fc479913b29d251cc82884611126468413484630e3a02bc07095d50bfa036224cc8390fca1ecc6dd8235292223ac9f0446780a21fea159cab5155909ae41c87e50f6608d4028858f276246a47fb424191521a8c3bb926a846b1f94b024227803630420cfc8f11f0902b64d38710801710d418888ab00a2067c01c822706ba02b4159800b078d089e0cf80531156014421a94d7056e23e49d88bb31101067e1888051086a067c11388ab114e046c2f24227a85651920cfc435062222ac028835d033e07ec0f99465044e2b94005d2870242002a113c311086a014c4558357071636fc1ae81f304d6089c9158bb3046a519c72d8241041909ae85097b2846b22ac188843506ba07ec02988f92a2e2b348a08ad4833f22ac18888a711560c4421a835d03b6014c0288aa104d6081c0cf8235078e2b940a58bb311f22044a6493810e562b547188abc84d722ac188843506ae014c028898f28ca0184090800b285e23e446b8811107e119caac823930cd09062c48890818b17bc5474053862210d445580c506ba014c0cf82b3077e5192029c8ab062210d4062835706ba09041358291101615ac029898f03f6261c282871a80a701441888435115609041e38ae5046a0484005805300c209ac148880b0ad62ab4303849884d70904062826b0fbe261e4558311086a0d5c1ae87350406458c23392f68fbf03141208311086a22ac135922b078e04841ab835d155a01445728791046a002c1038061007a4da42338907290e1262135c241062210d41e38121115603141ab835d03b62ab41358b5903f60e2c6df83f325ee20442848f9124e62aac6cc876f25362b42284c051116e1f7c6cc935884d709041888435078e22ac062835700a21424572823504d514261888435115603141ab898f04d7141438c4241862210d41e38121018a2ab4403824104d514161988f0484d722ac5d98311086a0d74282826b05764ec447c450591560c4421a83c706ba01440cc82350296452438c426b9156081c41f86a311f2164ca33803e8483048440388ab17660c4421a835706ba0e2c1c98dbf03e60fcc06682591f2218bca2e40cd80a25042062c43506220144a6a80c5086a0c444558051019a0adc47c824124664ec2120c8ab0622014421a80c5019a0adc8b182b30482350495688f9155a241c364826b282a0e4c0c091cd0c061262135c05104d643e4083849884d700e40289343074a52bc24c424180a20c4421a80c5019a0adc47c93b1018a0144b7680e5062210d406682b722c623e43428aad154222fc36481070e7a51bc32141478912))))) (q (q (q (ReplayFast.packedGroup 6 0x2a3c5058a6b154629fc1c082cf211e0eac229434f96b2374c1f282ea868f23b43d340a380aa098c0518e9306572aac101caa90f7e2a92051ca27061201543de88ab196a378c70d8b290bca22f44758203213a0e34049967706ae501c87c80a311d24f0424781471c563a82101c055144e1ef41018571056712ec84e420380aa289c3de88bd11de23ac1848e1b1bc62ca45748cb50bca50a445582030e9a0acca3e88e90e961a148e681db06ae0d7c1958a6715122a044f481652a590cae1958a6f141e2b0464f89f08657321c4fc8a7728462a6a159ca2711561ef402a8de3061232d459485e504062154429803f0e6a0d541ae80a70662051a101cb2906121c5c244805d06560d5a02ac2630f7a22ac513805504062e843d388e511c650a4aac88531bf6378c1a880932996263c00e81db0e6a1cfc12c87190c56069c2e4880c84073f543de88ab196a10ac995843d10a62f4c2c986c7191a484c6f1814927820964a678203004218a41a3834f1fa50156131800b0f7a289c02a82b324260e3421e88d5087610ac4558309196a378c0a492d9278217944e3834f2806015c42d81468567235421e843b265610ac00587bd115632d49098de317524f041018149091a132c2c386d90b120acc57f8a7913f62864545874d17ee3d1467946d982921ddcbd1937e85671ef40a483f50b1222dc33386d90566096236cce090bc50d66189805d06b1162624682010e720964b3f98288407378c184874b03b607ec1a386a31ade34ec0d3874900c322dc3338d9a80ab289c13187bd115601540ed820300c220fc47485891e16484a2c4d4290612069c2c486d90e8637c419883568db31ddc3be950b0e911626184838d10fe60443bb921280c3015410082030f7a55646f18061134e234c48387eb17b601741a8981d028e16247508b7880c3015410095591bc609640ed94290f7a22ac47488530e6a1cfc96b98290e32024c24481a7003a029c0308bdb02a6241c36b86d90a4a20362848749a14a27ea02ac00b11560c2402a88a7299609644749341107e5564159d285061901564558cb500aa17945ce4055955a0c24455835d2a1e50a465a950b1bc61fc402e94cb091a23a43a488110e9a22dc333805484c71ef44558a27061232d442487b518f220344418263276223b46fc82b298f31ef4085884900fe31e4387916307aa1faa387c8490f6a042c03f88ab061232d472d87eb114e123c74b932b0e1e152465394ca9d2f042c29c909c8fd7241c28d87eb17b531e63de88490f6a042c03f8ca300a251b44d39543007e23e4c028283269d25f63e887c3a2b629c23d3c8a925722392028c849115223b486f805122fd1dce02d82050f6a1eec00687f30b1e15221fdc65f1d610eae3e287c302c61dcc591949682bb227444d87a70756191a0abc5ad0c320d3474b8fc502ba055a139c4d31336267c48681e51231055e49984e918f104c61fd80e907660ec4227845104e6093c44e830502ae04c47cc864891cf1bbc89a949e904f1bbc4138b8a81ff25f447380fe98ab315444189a68e3f1e1c38f4ed18e2e1c743c389c89d3b16b430c908910d221bc1638e9d099e3a5c3458937123e3b447c081651fda5522768c6c524fe3ac633191b49d3b16b443782c71c86422430c84f509e23fb4889834d0d8a1a2c343866316493a5e2d686c31d963e026b5d311007d2f3e21588f3108a238a2acc31d06fa35ac00089fa833b2f3c0ce428f8efa0c2445691e2837f22b410091e282ff21ac2ac886e81b72d0c26f801b0b861474172817f051e06fc44881b301b62da267fc1770db91d6631185db19fd0b763ac950685af0b7416b41df8eaa077a156c38905592dde17c8b769ab330946ac4e958df63bd273cd3e52a3119de33b8ed09c031ddc70040cf819e465a734c89b2185016645580589bd71f7c6f5469b9bea1a6a6e6c77b1b99396e45491bc81e74a640794b5991d63b8a357c43516b100ae01597da8c6318c435740098c620022550c6312161179631885e48a9318c42a4454d8c621532084c63102111a9e31886a68cb3196455046558caa2a82729d681154138e6ac28aa09c633a5c55045418a822a82327c64f154103d607a8aa081f703ec550410182022a82325c64b154114ee29d8aa08d3b1a7455046998d322a822a2c545154114de29b8aa08a8f151c550453f8a7e2a8259bcb371541176e2ed8aa0990f41d464341df800a077a156c30905590d961b290e69c031f9496f4deb91e2440a4d0c03d1341374e475948a9b9b2344a4d4d278f125262222c6311a4d0af615e84449b830e9cb51432f86120cba18cc8ad063136fe3be8dd286eb0dd498c4d6f915a43726adc37722dd35061c88e789327185c4c94a019cba280267fc8f71e21013e310804e90fb1e1443e4cc18eea3c9a652c8a92881305608c909e982330e46524c098f063732007cc39001d2ffe4558eb097af1dd48294447871a111a4ddcd7f1375109e213930c862f0c5ca234b67a86a53425acd39d1fcd0dee3be837a968b1e0498d4b0f8f024832572c8f318292ace4508c0893870e2474a4987908247ba473c62517fd237e3bc900c91bb22b498448b991da394a440c841198107c63c081f090731e1cbbc40c18ef20302405c621161d17762ee89c282df1dec0b7437999ae0de23f8c83f29191bfe13e86fe8f57) (ReplayFast.packedGroup 6 0xd7c46691af03ee069c42d81cf23c6181c1c185630ad654dcb8e93e483ef4274016802f06be09ac46691af009e007c612830922b207dc40092db282507de00f878b2386090c0fb91a6a3c730944fc909d005a00bc1af826b119a46bc02789e90ede0f540d3885b039e181c4f984930e121b9c6f189f4a387007c3c58246a35f22848d751bd861222ac96791af84b220ec189c1f30625464e29d8ffca0b7176ca988f0d120a5c3445e856b213930ae0bd862320b52e2e45288a103e630aa354c6a92c752076373881d171545be100831282bf057c8da4fb18bb6339c78986590caa158ca294ce78bb6180c30386c90ac617123eac7bd2326307c45f87bd157e339cb0d8ced0bb653e43ea8b9514be2b2425f8f1899cf307c8b787bd23522b243eacabf15b2451c3e987d5117e1ef4a7c8a5f1702435c17b8ce71f6206bc751896b02225afa8d4c14519c545be18e88bf0f7a53e4af747e1950e29d445f8abf120a549443087e0a2b71ef45c14079868201e28a5c68b160945261bb911d1bb5391672280309d63188c47d817b1d6215a445e51479736176c8a38b95118e1a142e2853f1e6d276e25789daa28f176c45f8905177e110645e82910b8a110432a4e378a8a1712054c00d1662107c456820106aa0d741c880a88f13003471b8b6d005a1522064c785019108fe11e823f0f12007a8a2c53f0f712d060e792d31681450607d91031c6e38e2889d1c30f650d165848937068a252404e51038a8e1eca873c53f2dd5393647d8e4d0b7a2e5234bcec50a7e4d4c32c85c502961a5a2fbc66f1fda17da86fcab7098143767c88bef0b8a575438b5011a49a4042861c1c303ea08fa858c1c303ea1cea852d04b213f3f9c829d6ad23ee00fc59b869d0b89412e2a291f71e4d403601a86949fef1ecc7f3c53f27953f5641193ee9d8b212c7624fd396a21b0c7e2c6850b893e667cc87b28ceb05ec31386749f431eccc048f998a7e00c27c8c5db16be34b442242d18b5a0b44892445f9186117c35e4dc3882610547cb4697807e4afcc1346758036370c34b930b2d56137433a4f8581ea19525f7cbef166d3d162e2853f1729232646485ad0c32194c6a59009118a1a3c411951d1f2d250615a923b17ed194e30c948f0ca62502793cb371e4b1514790c6990b893c5e1e583cd2825357e347868d118221bc72190271abe0b5a5a8c6890cc22d42788c53f0b893be686b8da520523ef277bc81510d53bd61f180a09dc7189460a457f90361d5c394889f196617442e9857f0d1e09ca762c5450f653ac647d86e49cb703ec32c459b863a04642258e970b363e545548aaf2c362314b138aa7155604f4377875716422f941518bf506724c8a2cdc59b1cbe028a402c5db290d166e74b801d0896046425e8e5b0c4230543a68aa9154e1bbc40287290996147c2cd886915c2285c827825e900b20944024e5b863a396c5574e979d6244b425e87870e36069c57d8e969d6312643c384bd15f63a867248a269d2f01941948a269cb7095cb134e4986fa27b2402d31315c10bc645695cf1bc639ac78292b683fb0c441e381011c7200fc40281fd05e20afa715cb371bc5387e580877b2b3e1c5a398c17b2bcd15ee2d78911135d0dfe2e785c4842700d4377857f0af6320439887a9211a063c1fe81eb06fe084c2274e098f0a0b7c44748e5830256f2422ce390ca91b1e45588e50d8e21149954df18b86224c44682890f120baa6a4c777115a33f435197df0d4a2242607c777115a2da467e86a311ba303cacf84e11a91035e37086db284a035c78b4d9ba3d631ba2cacc6120c11496292859524112cf600f8b3d0061347e0fd91848b2323f42dd85911aea59224efc8fd13bd0aee17082bb112534663bb9166856f0b8415b889299e723f434e8173199d329e2dd86990dc1327e07d8c13982638e25eec78511fa0ba45ee93ca990f03d4288448b89163e82465c6850ca91e661d883af01d2039c3cc824d124e232c348893298f3124c6704b8f971e1d1a62dcc39228908863b38891044246ba5b7c8a90ef634b405f81fb16021c5c429848516de4cac61c80a706b930b62448d1e84c7052445487771e161fc441f8717039251dc10286a304c6603c44884f91d891d56598803f303260343aa407b896202840ba807a97ef2cdc2e24bd3915a07ec42e48438ef6210c0fc82df0e8e2244352871697871e1469686551c72121c2e2429fa0ce4f2a128c29f04a12d7e25b8716938f1decbdc48d38a9e4eea441c5db2c1d21564d88b84901b38e432c47eb84b24efc00683a58332070c1d283588eab38e41e347498bb63c4c953473f8a52171239cc8c5105a1cd693e847d977a2c12002cb0512da1ba45af8c5b000a11f464087310eaa4812386c5c52c8e196236ccf091a32591432a45c99e12158c7ff8e1f0caa427472481211a4516263128bc28b0f51949d8865488a71e6479290fa887b542ca388aac835706ac97340a381462aaa21dc27f20ea52cc69b426390a6098c35143ab91e2480a1abc70d142e1dd454442638b26161ca1686d8814730b455440558f7a289c02a80a308564cac21d8435069e2aac1318aa901464cac42987bf06ae02fc5524357944e098c02a80a308564cac3de843b086a0d3c1958a2700aa028c21588ab2656214c86f843b0ade10f41fa8cb51bc64f045948af10e1a)) (q (ReplayFast.packedGroup 6 0x5c434f89a71542558c5ad42438012009c51391970f7a23b465a83f1073e126c9db95c714ae2aac1918a3f279e2aa419f83410762092c76c913701d2090c492874d102e167c4344243867e076c1918341212a069c00f85a304860d5a2d1caab003e2aa419f83b11db2076c89b80e90486243449290932076205c2d1449b804e23b40048a27232e2c441f8880904de353c2b58569210628fc17a919f232a069c45088a504b210dc8538e3b13dd009e24d802700120fc42ee8d072b8e046c6c4940c9a0f046c634c589277517760048a268937126c01388f720c600243118a270bba180c3049159170517769ce80092b8e0fc46c445759ffe1ee224dc0270c4600241f8849b0aea571c2ee8a35064601944b845dd804e188c0c7849b0aea046c0048d3f0fda1774311940d1c8a06cc12e87b5102232ea2bac11b16ad126e0c78027016200241f886b10bce31a451a8a7b149e0bd424d86bb14ca0d848838323022a15d49b080788937188c24d87f506460194301860904b23ffc8fb4c6980120fc40c78027016231a451f858314ad31a624d93bb0c46046c72a82671f3e4ad25b5d1f703652d5e9de85fe8087046c8344027804e188402188f71653170c84181250dc9010e013862100120fc40c78043097a1fb48b48a2680872abc00480270c420fc435883650d762aac5528cbb13da1d8c5138a6b147e295c6ad922d1f6a010a1b2c971024e0f5c9558422804f009cba388f7273a1aec00495c707e22abc4638bbd0d0a1fcc4f68693144e29ac51f8aa906ca341c94f8ed9126e026489b89108fe7176c2204027831e009c55787ed00121fccae386bb197620448188a568fe70fc43f9402780121ac455784d107e21fcc35d8aa515561aac5138a6b147e009c01287d300851fce9dd854f27921aae4f68aab177a3cf22e4cd4f18d10f9e2ed812702423c2430343c58bb619547849452862b176c9dd8fb116ae426c7fc865884a33c4c32a418fa38a29aa025c25116d50026025915714d60f54b0c800907aa427459483c5009651c43c583e7062a1e542688cb50a9e113c2288a7f154a2a8c51f8aab14ae320c0b18bc11b160b341d883af124e03ac0c743158f1617240998e6505260c5463245c98a9e113c2288aa9154a2a8c5558d9d1f010bbe55d8a5914860bbc55f43e7a386465a025ca6b213a0f54355804b269a24141f387f280971aac1ea804b07cf47bc06c9201155e088e5f98a5681b32b141fe8a5880970f14025838d1fb21aac84e878b01162ca41f383d50bb6416c84c86070ffa172478485c5027e4be49d88d3d01b20d4c11180208097427435583d50d76012c9a6890523de1fce3f985db0a7e171432c814b1b61012e1ea86bb0d5647bc84e83c50d56022c594854f07aa00242ed905b2132181c3fe85c90b8a1a1435d92031c2e293c0258a648d5742741e2878b01162ca41f283d50c4654c49f191c3174e18244508b8309263ffc3558fd92e3a48aa355c7930d561ecc3dc88111e8e37b465d95d88d5746c4aa943c58d560f148abc30902364b3a490c239168a2baa37ac38b23791aae35586f507aa455a355c6f5213a4a1c25c83c507aa00242ed86070e1a14fc29d8ffd0d5629ac1d684511242546ca1e89fca50f1bd484e83d50c5e42648abd267155d42662ed86d922ae180a37acc2521321bd2906cae107fa298284cc3d514d60eb61d68aae8deb42741e2854f00121bd455589ed19ce3cf6535815f889e11440ac815e99cf497c55746f5a13a0f542ed8ce7254e1c3429d8ffd0d5648321e2c3d500121bd45359619250e2a8a0c7c18f07893996b538a608deb3994a388cb5213a153c1ea88ed232e4d343de8a57147e2aac9e7824b85fa0ebc1d88aa9049e092c12680e901ce3a6479e89270dea24cc40b879e9ccb42641f383d50d762abc462881114ae320c7328b2ca54f42741ea85db0a7e1c34673509987aa1aec0049099154629ac943cd8f13d91b662ed86d90c05426661283d52465339e2ed860719ce426275eca7315a62af45098ebd13e949fe2a487baa4ef230c939c68915453c2632c8f090ca949ae584833ea4cf2f649ed524ba36229aa91fd147155d48de62b8abca467487c557522ba43e554a906d70f155d1b662ed870d0db217fa904c89d0c8d480e4638ac49a732c2469c52018d122aba8f7d3db155d47ae52c8f5919d1479e5548aab247e295a8f1caa915562a9caff8a0a8d5722b43554f218a823c828e2d1b1155d470e04586232a62456430451b1955228fc91b8aaa9a0b18bc68251a78d12547a3c5c08b0f152ca684e83d51652200425f91c50c0d3416682860322b312248d851578a7e1c32608c10b10920ad2004c00903ed158e1c18a6a83ef29ac084c38313d9002684e81f7005a09ac184835f1fb2022c1ea8009235e07043038563096643e4ade813f01b2088c60883531156577c6cb8109041a1712004d09d01161e2c1358fd9034e4de41ea8edb00121ff408d86070926158c9ca8a7129de5c7453a478b897245b2004d09d26f208e41358fd90612022c1af8de503ee069c1ea802d0f2606fc08d8607259e124c2b18aaf120a416c9a6800929924c1c3849267158d07de84e826b061230941ea81f71fb2022ca598623152254c40d382390c12124c2b1856b09725c743c9928f29921c248ab8a7083ef0f54612909d04d6) (ReplayFast.packedGroup 6 0xc8206cc0d914dd035667e8a0a81a7034c0a58aae81a7020c0ff8027001249b43f3836907d2348c141828d0aea181c2ff80650c5e034c06a8b2d10f6091c7ca95a9143e5014194414b804e020c0ff8009077e181c2498fff1e1217140a58685041a37ec6288e17118e164c91196331f2a3a54ad48edb0e110efe00494050db217f45138f1914ad048e5378bf91485020e0ff80270012020c3f393bb07b211cc3538aaf08e64f6c93b83f51022394424d8b310246180c303862f1ffe159cc1990b304ca0efc27295bd0b3235aa091ce510366048a24dc53d0f65048e31781231e264a0482b85ff02a63ffc2b3983321660994ac544738a7e196409fd141020236ca041caaf0012009c0ff91e9116204fc93b93db1182020c303849308464eec2a785148847009c1ded3db24ee23041a4ca6b17f228fa041c0270012501409f93db24ee23040ff91e9116201941a493bb0a9e0ef4249851501050ef6032940527b60fd493b88c10bfe515406a80832c1e108a1a4c065004e0024a02813f27b60fd493b88c1054e20440ff91e9074e22c43178f130bfe124c1de8311078e4eec1ec88bb0a9e12cc2b392ab28ca010401e82ab2b3e22441a4874d15462a94a648a2728c21c2438281b70fc20c8c3cb889d1ccd0ef6a028af127b649dc46082a7144e2a945358aa3196e45dc2ca944d1d9620ac8c189270cc6443a09fc009004e07fc1288bc7277611cc30186070c5e124c7ff8f092976159c2e2813f077a0efc0808e3928161a149d88dfb093632342b194f7034e03e4a6497168ac75f7c3c78890893752acb01951f074b1dfc1d24473804e4eec2a781ff23d20024458806508e6124c7ff85c50d0a126c28ad60f01f25324a028aa50e121c1413e87e1095f336c553449ba80a020a239c3150bfe515406a85cb2c1e581c1fa842386a6076c07c94fe874b07d43a34083918e020c7c943158c5e3c4c137cf090bfd094607d8f090c0e4c542ff41ff83fe009c482800904a222f469f82910fea049c09086071ffe130c983800d090a2abc46388c30d762044c199049069209a2128c00904dd07fe0138905172e2abc0ff924b24ee583cb0d41ff804e24145cb8aaf0fe61a14b8a960f27a1010e2e481270fe9009e004802700861f7c3578b11232e1fec476910b1a7e00c44048127024a057c80b8259001a229469f88ab1fde188c2fc83a50e3638ec661939a82bf181c25b93868087010c128815f0eb2188c47b81ff0b861b940bb8171178e18c401e85971be10946021825102bf41940af42dd94d6295c55394d319d1094647b86211651057e08d804302be124c7ff8251155e0024021939d2e8e289c14388c72b9a58cc7a7876922b63852143ca6b14ae58241fe8e850c7e2d72128d39d001219645c181210ffe0fa20afc0430c0e345c5c140438236010a04fc393050d010e0138043013e18842ff84af0c0618540af80890366013c128920f0fea097442d94bd0349094602186210c06002404f8065243e14520afc60300ca126a04fc6210bfe12e49dd40438236027c5578043004e487cb7b87ed10221ecc3da903905063d1c8ce8f9a81af2044b7b409f8086027c3118b56813f009c021960f0672002418a809f0fda0f5c9dd83d9097e504c16e8606813f41d45138aaf2c36589c348869314fe29ac5558aa913da1dbc8b29061125a252c4698601013e249a021c11b0086188c004940d0bfe022424980d724561fd41f482830ae9035e02186230bfe3ffc249940d29ce4b149998b6a8087046c0af804309a2002401382511a7e108c303935508e6035c40896f7146a29eca2f8ae1151a2b3c4fe8cab14ca0c844e6936b035e3ed4488890b09d23dc449540d7801a3ffcc198b0313b23d1c9a78269117600f401c85c70c62035a211c00902be34fc09392810986108a24dc00909351456a2f92b0893727445138e490645108e004815f13a2289c724919484a300241b483e90fea0a0c45e85750c0e514c1284369824e0484125c6071ffe19620afc11b0012010c013960f02be092c7898d9f05ba17fc7ff8369267e00fc2c587b286d300ecb7542dd972e1b5c36986c90485092e004802700860c54b07815f2776153c55783d90c0e52ec7ff91f700821344513831120ea092c6cf95bd012e029c01f8a7f14d62aac55289ed154e203c2b791c11ab6318c16e8d712ed9092e7ff8ed484870f649dd8f130bfa415c6cf97bf0a7200fc219815282bf2ccc02140cf97222a9a021c0cf0086539a067d2330012009c188811b02be22f43698315144e539c249860714824eec2a783d900123c4c2fe928125565efc2a6803d0ade51941fa80ce82bf353c013831100120c5445d93bb2136153c2b486071e264aac84b933f0dc218c401e856f28ca0fd44f68563019f2aac4f686ab02be29ea013c027019e5d1c9ce8a5700123b4c8cb8d170ffa524c5138aa51d1e090c2e6889f29921ba46f58a1484872a943de860726aa124c616937311522a9a067c02711da465c5888cb50486188421194d9019e182400688a1097a12e484d8c29006220242a481250dbe1a847b283688487009c8cb87bd0012090c02887f50fda2ccc09395c7154e2a94373937309262e4c3034243804e23b48cb82430c46092c5d288012079092e6f48259114a188c4769197162232d4004880904de353c2b485150db6))) (q (q (ReplayFast.packedGroup 6 0x8840048027280a1bec2ed8d3f021e048c5468a652b7632ac56b875d189a3cb41078785232a069cbb483e71e122b7401880e511ce209c13883b5126e0624888412380120fe42ed81230445043e00483f90106095469f85db0bba009ca028ac50b4e29648ca810f096e58345f990fd0d0a048432a43f987f209541108009004e020c1b2920108722abc93b979110220f5c9dd83d91c7e36d43c28f0488732a9c5548d79155d10be17c8ee687f7448416943f98bba020c12a87f7001250142ed828da77612fc7ef8606844300240138083023209543fb90671f7e069c2ee83f9051a31343bb8a6514b21a244618e17102222b491c87431d4e08821fcc08320ce4eea146c7770fee2d7c7df90670232176c87e828d07ce048497588370caa502c7a3874684ab009c0418aaf120a3aec9db825507fa48fc8f5425594b2297c530881519da230c34287f28407059430d83fb08a9052e074977681c30fe482140d3921a242c94b97c081072a9453580e10672034c0048027280a052c0418a27196a09543ca807f15d610bc21c880f040510e60a58a56832f1b9c30c8e9d103e065a217c5a714b22af456089cd1bbe31343738d712eca3a140d785d71dca24344b789652d7e07ac0749289294d0956a648aa314ae080e5138e8f05ee32d42f3889f139a313419185d70baa06bc7728913128a08c44bc80651e5a4a4422883f9126e1a1c7a5860b12e103860708a6a832f16b40cb881d040508c60b18ff081c3052c00495c701a6020c5138cb504aa1e5403f8aab14ae313407081af1dca2a9c51f896f04620fdc82642558012020c513814b2b8e009ca0289cd01a632d4a648255113e21842ea96b9154628fc107842e81a7034c55241a3922a1be2069c08301a60024013814b034629ac42488a9144e417c52b8ddf0236282c59d83bf877e08b2154c07f1555068e53580090296020c0d18cb50baa175c3909405144e295c51f8c4d1bbe34c40d782a88347034c004814b010622a4c1d95c7004e50145138aa3023629ac13f807f1556068c020843883472cec4248cb5034654a49ae87bb005a16342a44439913e1bac8398763139a1e5465a85e7216a245449f897314ae3a3cb5f83231d32167482242a9a26a448a069caa5087200240a58083144e034c5ac8a6b3092295a069c009004e052c0418a27196a50145358aa314ae2744555960915523134796889f0552367406944398012020c5138027280a052c65a83ff04aa2a921ffc8a911d62e8466e8c291c4d09565358aa314ae2aac5548a3f1b3a3cb412a43e9a0722db2121d19b10921c920a5c11b0295080e62f86c50d86198c591914a82af1a2c34383fe8297055c275808327520e9c0048a27196a009c2f3940504fe0fa45518a6b154a080c1218aa7101e4ea455587631ab613ac65a85e7048e28fc4558e6b07ae54444f6846f029624ac4a48995089a227c6b884391dc911360b285e7113a113424990810c0e19240328f55017111363b188670e09091e3b18d5b05ea07a444f8d71048e197c33186390c7624ac3228995087306bc2538708848f1afc35e939f3095080e5558aa50ec6356c55494e70406324c6ce8c9927ee108c0d78c5f05f6091c9b6424384864d2459d442395562a94b048aa929ce227c6498ed9094e175c0d78e8a84874c744548cb50486583c424919b18921dca1f4c027001250140ab80832752289c65a868514d62aac551868b0d0e2a942758cb507d22a9c40783ff081228fa1ffc76305ea35c444f85d704e634e21f4ccb504860954b078a3e84872cec6c082431661095617a8aa50ec658245548203113e324c76c90d30bae06bc583424393b6150cab141978fa631ca0abca6b154a00240138083275213440cb8aa315e2289c65a815714fe2aac5538ecb069a356c40e8e9d103e317a0abd60f004e020c00493a9280a13440cb8aa315e20e9c5138cb5048629fc5558a3f1d9633142d6834d1ab60bd420083ff16ee198c2268157124e24ac191886f0afa253477280450c91090e65a85e714fe28fc7659148832f0024a028083275213441d38a27196a1a1455583650d161a1c53f8aa51ab6090c4078aa71d3a204494494e3103e23e44b58937147e095417a8d71113e175c7728b09032d090e5558a7f0b5a2a9434284d11152583c51f824307ea36041f488e88487447412143e99552204485b424391522a946ad83a7196a0bd48e581db07d2090c6c043e9954a2aa4a7382031d3e12844eb85d726d90d960138aa28487582c8cd84e12ac5020e557811b004e020c93380090106048c73041838a8e276a091c685144e29ac52b865507fa3842041c11b155e048c004802701061a9c93b842307d22e5c4828c6906ca1f9c9dd83d9097216fc0c182430c0d0fa6a69960f154d048e013808309ca0fa4091843906222edc272800927760f6425c85890c0e3c4c95585868873009c13f808309d6230c65b8815105629ac2f388b1087226ac4da88d30b6113965cb84e51209048e01381231186583c7ae8efd09cb1f9c23993ba893738e49d8946487d300249dd84b904ad020e08d8082877f39ac4e788a6848f198c35f41ff9ffe1c320a5c65f00d1034e49b81af1dc9020e004802703fe020c069814b146a517c6558a65159e2b144178b80829707fc0698083004e0024a028a2727b658cc06c89d1105e) (ReplayFast.packedGroup 6 0x28fa14cd4b72b4904760af8009023a487c56e8acf0e7a32ac74f411d82be034c27586b100120c7414c8a7b15ba2a7c5708acf0e7a29943df87630dd2324c74f83032aa6319c24e8c6f12ba26ac1b285af102e04721b2c8711a260b340dc4299a43e057e1ea832b074e057a025d07310b2012a0afcaaf15522aac5529609144e1d8c0af428d87b20d92108c36b1a61034e5578a6b01a6084414c83fd1556295c0048405080e1ac4101828d118629fc54786910ede408c4968b0512b20f545138a41092a46d4928938f08a90a363f683f51022206c72887b315da57541ea8fb70e2e074c3bd8aa684230a6455580d309a2100c20283fd080e0024146843714ae002453f8d3704222a921ecc84d10960b4c1ec42118d62128c21c88c30d0a084410b881d154d11366cf803e8873173c17888c32cb21a4449991b509d221aa21bc009151d0b4e34e803e851b34dc408881b11823f544a78a8f147e295c1468a7f0b9e2ccc3d985292072192416980451e810a6655580d300120a6446287ed10221eccaea881b28f22a9c6718a0a88631fb488182a9166e38c432a4299853223121fcd01d10dd084610883d9909a212c01f810103e214421cec6b122090dde2e782f10c9a114433481150be10bc62e784a520410a6614c8aa485a72b1c79d927923390a660698aab09a20024547829910362044169812923820e7452b8aa717e622b467a81372a8e289c6f19429166e1e4c1008dec85a70a640048d371046208440d86b1126e247c4ce82f105a60e041c18377002a0f6425184f709e6218c62186eb09b10f665428a0714460ed6a149421029a33d2169cd3705a50bc600482f106ee4e92178cd370d620b4e1698a7e8533002435882f1075a0a6455243ad947e0dac64442999a6e208c410829885e32a9440882f1073b47041b2caed07b20aa2178cd3710462084358829994fe0a64169c4a3220a173c81196590c990aa63fa8f98851b0c44108869d0d3200fc132843117cd08460f88b6d17ed080e3f6904b20a607c629f93ba81a72aa455780d3155629ac1d68dd4835b2cdc5ce415f962a06dc0d7804a82970b3c92f88c30d2605fc8449165205d034e55780d3155603f63b78a7e81a700241ea814b01fa2a3c5138a6b2c362aac53f8aa9154e3ae437791c701a5052e5138a8f1556339c5358a7f1552408c06940fd955200241ea8d3715562a3c35888b1192a20546ea93bb0a9e289c5358a7f23621254300916501a6583c83c8b230cfe2f242e684f5123a32a492a40d3992a375409e881522ca12543008b24809732546ea8815248204f40254083966e2112020ce9307fe07c499585b9284d009e454956310a610da004ca6b0012010451388bf004e501404181ad029612f408c8ed301a61fb47db8c5d1da203f40d387b510223d940948c4d14ba29645308a03059e422410c85a503c2078c20e844e81a7020c0048027280a010465a8a27035a052c7698aab15463a5c08c84bd0df6295c17b8c4d0646019430486251cf23b6475e88130eae2c843778b870c0244dc2eb80d2829706b40048041144e009ca02808302be0d94108828d1e0e01fc65a827f14ae31340a580e1034e5da47db87910926083c53f8cb50b5a13dc2788aa7099e080c9eb428d8106057c3f68041001209b642487b5021622a460890390ef6466c4e4805b256e30e46b742558b1a520a108c15f055201020afc041004e057c55182111e0e29fc5538231996a44e474e42118082020c7698aaa82bf046c0af8083035a00240208a27280a084459d82f30e421bec11895cf096e2d1a118ca57147e31341fb8bc11aa20e72108c15f010601040d6802704222dbc178421187fe2aaa0afc11b010608c40d680090082009ca028211174a09540af95cf011218bc083425594fe1ef44548c7b1d5a204452b8a0b147e4b94a3d42118106010459d82f30fee1c840d68009144e501437d8a61232a12dcae796a71496272c1d791cb2576084449c42318082009c12a8231190a2b02118c1ad004e296400485a701061c840208a27280a1bec62681a704624adcae78c391ade09640d28e3d250909560048041144e06b40138a590b4e020c39094050df6200c3fb8ac10646019462681a70462057c94788a504b2330c00681a51c7a09b2118ca59119e142c2864223862252b41ae41ad810606b425e8009144e50141118231114222949df81a722d218943f589b28463020c0d68e970106046425e80090082289ca0291951f16181c1ec82f50c4a28fc95592811156316a111d3b5010506b60418009280a09540d641c38fda4a6412c8230835b0d9402093a9010606b4111828d04b24efc0e18791277612fc38b428d81060024a028041144e06b41b2828d04474ea41d382d30f7a2a145448a87182e4c143778b4d0b5618041118b2085a71ef49d48aa715564a5455441ad80820024a028083023606b212ac11b144e08c63f6828c84471ef45d287a1021a3f5a110cce3165d06b64548a27114e4b5417984b72329043e3bd923a808329ac04182550fee52941fc85dd010609543fb88610442002401394050bce043c1118ac5151a2994add8cab15ae1d7410787851a5a0c8c5af80411ae231340a581a72ed22b745c388e7104e24dc01b8943122225ec11881ad05a61152111c02724cd048e0d39768821f0fe42ee808304aa)) (q (ReplayFast.packedGroup 6 0x7761ec814b0fee05245358a3f1416100c0ee87391eae227c1ea8c82835b07240d64465a4022b1208ec11d10b21ba48d68eed113e0bec85585f3063e53ba1b0c5d30ba2249c8c489991dda2dfc0ef4005800a2aba0fec5f101ab011482c4005800a03548fd415f9d9a2afa06aca6b154a00141ec843706920014554860f23922fcc0a588c324fa204487d815f144e04743b580d482bf0f5452b4005814249cc002411d98ce07f2002c3d90d1e1a345358aa9154a582408e8aa7104a1d445fe872917562e149238ce920da00dc002896b12da25a484689c10d0104760048a8f154a0284535827f0d1e1a340a58465280a289c14e815f19d2231452b8405126e24cc4698927139a1f2c44e842f093a04720afca6b280a289c13f868f0d1a204441688c1125a252c0af87690ed6184450584510d6a2ce404e836119fa28fa232c009151e2a94535814b07aa295c674881108ca09ac67e939088cb1a344168a6b07fa057c3b4876b14fe282c228816513da160c1cc8a3f03f60a3a0afcc6709fa317c228414b829602844828ebb02bd0cee347868d118a15fc19d82a305ee2fd214ec29d259911063f687b50f662724aea8fb682bf29ac1ec84371556052c0508905155e4d34a02934d154a183c0af8a2688631d345ea823887b3028455143d794d2183c537414b829648ca1d6ca2f1b2628a20afc7631ab6459493e90d7235a2c147a18f572599052e0508905276e057a08ec89f29861c2a055c2f7209a3132050c0a12e8e2abc0509065015629aa072c42f125502ae0508c25280a04740d080e5001204740508c25151e173c0a58339144e2a945548aa7075a534c10780aa83fb216449341238b9e19a486d40e594d6048c08e80a111ee309469f8c510d0a039459b8b83001a2f1c09081250a22329c2a540e58caa295c07283fd19d2551c99a4185830a297a08ec0a1029604740fe939d086e173c51396091d0a295a0feca6b184a4e740fe8e630d62295c1fe8a2719d2272c228829b229a44120fec77f11ee22f40fe887719f90eb63748a0b0ed606d485f87cb0f9246b4384849d16360ca21b3c53b0ad90d6e8e082dda19a0d9a145c5cf0515052e0a5974701410af665d8bbd14d60fc41d68c370536113a143c77f28ad052e050906502950a0e3708203abae19520fec8f7117a2f1c0928ca70dc21a74605419182021a7432a414b955e052c09182dc82972abc08e80a102461aecae38cbb1c2e2044342819102960fc447b88bd08822ed445087371401052e08e81230142385c0c886851976204447b877f029506461438a26829711044508cf9166d048e9ce80a0823b309405040d394ba413c51640cf88ea09ca055c8c30d221a4c5c382f918ee491c90240a18012034c08e80ab0296033c05081230322517c5208f6908c9064600481230fda0d7c0c888cd213a00b42de84bb0bf615b4886853d21f20d4c15e87b0814302840fe945f1482586c23241fda72206463c38cfb039e049cba68c2681430d7c3bc93ad1cc6381c84e802d0141052e06783d52809033e0678aae824707f414140cf8156047406981910296048c55581fd17b2033a0fec7ed0ef222b42b89769097612c4b8e97f90a91048e0a5811d03221fb405580d30012063c84e81fd04060a0c824835b08ca5bd45288dc917021e1c091435b903623047b489bf14b90a0e3f6818f0ef215c4bb490fd09625c740928c39241e2cdc3258c8b09f61a9436e42038fda00245348a552be20ff43c38d2d17222cdc54b80f1241d07f653b8a9b14c24834b798a30829704740c880d309d61ac410183d5094a20445558a6b02960f5c3c380a1005a4eea0c8ca6b23ce29ac055811d01a613ac3588009086e2aac0fe8aa9102a052c10788150b9e0ce48e09165118a230c1fa8691126e259c1418aa70dde1d5c5c381910e550a0eb078b01231e179426e805c82973b3c0a58a0a83fb034c08e80ab0506215c14193b72e1e0fd445d83d507ae4eec2de84bb0ada14ec29b8ed103f90a0e9da8482831f16f425d83d881570474069818f092a02ac53d8a4f02a61de43c395d882a70c9cbb48727146902ae24a835b0d7604740c787ed01a632ec70b88110d0a1ecc3da80ab2aca1de4bb48db5090e468401e854881571fb43da87b30a7e1514141909d006210c47688125024249bc0cd865502a65da445080ab0a1e144c67f4495892a2aba252c7ed0f6a5fcc768449594d6063c24a8aab147e12868808aa6892b04743f680d309075fcc2b8446f827a548221cc16924ad047608e8aae87f322b43c081fb210d047608e96f7154a29ac7d18811023a034c0048aab151e0fe41c0836b14164b8c51f43f994ae0ff4411882110220fe41ce83770c2e160c2278a3f059e4b8c50543f994ae0ff41d6914d25c634321b9c2a9005e42720f6c17f07f104765358aa507aa10dc0f68aab023a034c2758a2714821d8c46188c522ca46b4203840308722a9c40794a717ca48140da83731f4d10e66ad87630e420a342e7925f160a246449b899f09ae10e444d8f5f1e5244bc0368b230e0219942fa44398b9e227c217849d09061c2431a8d8487b314fc2b64191832207aa0f6caab023a034c1ea8437154a206c55387631046208440d8811051a173c8e08fd5006e25a45138a4120e607b450581b5225e3d7c870890c83db083c97181ed253e) (q (ReplayFast.packedGroup 6 0x324c6cd895d135616bc1b240a1800a22fc0048a99147a2a541ea8a5705fa4dc2034cb3903590016050800915d2066c0508069029600143f3800902a62a7c56285cf0cba17bc24981b10e2e1e0c3c295bb17d2110443d8ae683632a7c5628a350b9e19742f7873300da29ec8478acf0ca2313423281ad8b9e17bc24e90731d0607f20a9c005001202840a580690f2a2184551815314d254ac03b4153a7be21843ca8153151d066e5578069029600143ca8861014200240cd8a6914de54ac1eb80778d12173c8ae930100ee17bc3208c6120ee11dc7b041538cba1a242e7915d02a5066e050800915d201a40a580050f2a218400491c1151e173c0cd806901420f5406c93da83371a2432e930127be0b220a9c2c92601035620193da80d300140a580a1001201a40a981b101aa06b47ca819a835b06c43f387851a5a5c94bb48717166e3b5cb8e84b110fa1514718865526b6003c106419b8296066c00241538012052c0028069035a03543f380a114ae3e543c28d2d2e4a1c5c59b8ed7096221f471886550d0a054c53d8cd91471054e004814b000a1f9c03481ad01aa028452b8f950f0a34b459b97250e2e12c476b887d1c6219543428d5302a6293a0f8c3b71086468206ad34d064e035470741ad829606c4002406994d62abc0a5800500d20ff40cdc1b114ad01a60a5800503621e5421b83d9033606b4a0281f117e636946be911d177a1cd44b580ab08a228ac35a8b7d00d107c652d8a1f16fa44743a891ad177a49f49238f42835b052c00281b114ae33a4408821e80d324cc49f860f0ea21b9c7a48927234601a4805419b886e052c00281ad036202840cd940503e228b4b798a5c83e306c40f88a568337052c002819b154d087e84e802d06e507c63f3883719a21ecc06a8f9483631f9c9dd853f08e647dc59b41ad814200245748aaf000a1e540a58861014200240d6940503e20af435d95c70362087c5378a71147228845288a730dce0cfc7428da5254a4dea10fd405043e571c65d927d177a088c4188b0508ea25ac24180ab113e28749bd833e857b07c400480a1035a5014002814b057a29a45378a711472288453982f5090e104c20a83458dce1d4495291ad21fe227a15ec00502961f9c09f81f1001202840d69405057a49f41a284872ba210142018f93254a24dc5828a45053a1d4437391ad1eae3d0c44f81b721c210ba243c7e7118a231c408868522064a640414345947a09e45128bf905ea227c34285cd0ca90af65218abd1452100c92391d5220907c60d6814b000a1e54430872103e21aec15e41f1800a052c3f3883703e21eca0d6c0a1001206b41ea81b10d76121c5378a711472294453986e705fa2f44463889f0d1a1a3c2e885d326f60d149f392c0890f0f5470b80a10012052c43081ad000a0f540d886bb043e1e5411184751976120c3428c83113e1734788909c89071b9c3918211148911d651b8a5b06d61b9c5e888c70d1a1a3c39a8b7d126e3bec1a4889f26f6431a1a4c89d225234ba111ca4714ba0dac17e8cd90d1e0b7210fca4314b22af41b582fd17a23aca0d8ca9314d228f4201836b14aa363c2c141ad829600140cdc837215a035629f909c80ef19bc60040058142002457481ad0336052c00287f70142002406a81b114f62a7c56e8ac50cba173c53285f10bde423c032849319c22b5c3778b871d0a32ac1828cfb14361d7ca509201197a19045dd80770a5a3c3a0d8c0d50336028493340d581aa06c456b819b00122a7c0508ac50cba173c56e8a7b074e2e1c84783d5146a48040eec5cf0c8207f4297842f12a106c60cd800901aa2a7c0508ac50cba173c0a580050fee077206ac3a70336087c0d8822301aa29d456882c98cba1a2486791c1129e07f62e781fc81ab19743448d7911863184539882b23822c14399894f01a9088e0d8819b01423d740509276836302840d88aa2843f066c0508009152606c4a228cec8363066c34481ad029600143fb80090eee3384461881111ba35220d6c0a100122ba40cd814b000a1fdc0508009035a06c454f8add158a293c53285cf0cba0bf45c38ad703bb31e42f741b18d764f6a0d6c19b014206b456e8a75157e446c52441ad833600240d68a9f149e173c0d88ad7170e0bd41ea8a34835b066c0508009035a06c48d383488363173c0a580050fee02840048fbf19c2069c1ea84930bde1974a958a43257628a20d6ca9314d2446c51e419b814200245748aa9033607740d886ef000a06b456b949514e506b60a588ad1f7e06b40d39405210a289a0cdc1b10dde052c00281dd154e1fdc0cd8fbe83bb2abc0d886ef000a087c0ee86bb113632ec3ce83af14ad07760a583d5280a0774513421f88ea29ca0eecfbf034e42120d8caaf03ba10dc002814b0142088c164940514d652542578685144e2a9c10f8825170a491c09e88d31546282c346829d0ebe2c1449b8b231902400448f81b0859329ac0ee800504460f54a4a422382961fdc4568fbf035a069c290819b99c21ddc456960f166e08041e0819b191648e46078d47044507760ee8aae843f1fdc5e187851a5a2cda0eec1dd090506c676081b105920bec10f89d3099a005a241ca6b08eb28fc62b8aa6869329bc91b8a4283bb10dc0a580051f7e069c1ec81dd14d650141a4927d0d1a28fc513840322620bd41b18e7b1189) (ReplayFast.packedGroup 6 0x9e454b8a9b00e2065c0ab8246833f501403f8a27196a22fc390819f0b9e2a4c5348a3d152a08ac54d821102c6198c88e8cf10d7d08462ea85d7113a1e54118939f046616ac78e86bd0d160842119c071124e2ddc485423180e2088e319863b0c722ddc322419f944e32d45479405033d08466d48834836341cc0d1889f05ea290c525865d1ab64f0a0cfc19f154a29ac0d1c89b05e2273483986eb16364314192419bac12002400288bf0e7a008c0cf8a2680e306dc95d4027800a008c513802722161abc52b82f702a6532445f80092835009e0028023144e22fc0048027033601c439e8a57101e3a120cdc02702bb008c0028a27117e002439e8a3f05ea4e2a0a5c279113d01c64768b9680df01c4091889f15d65fec17a82fb2f7a01bc5234071953228f490c8a96804f001465a80710b9e014401380232b8e033a038c005004e008cae388bf00121cf4004800500a201c2013c8ed004e0d1a099c68722950286455869f134e4caca0a40238266008c305800500122ba45358d372bce309470d814b02a60cac8f1814b02a630943fd87af1c36465c47688ab0036427401785690ad6356405085248267008c002800902662ba40a5c8ed269904ce0118005117e00245748a3f0e7a386c1ea8a5705fa033eb04889e80e32a6474f8a948047001465a80090046386c03888ab0612033c03f87ed269a229c2f2905f0266015c88683d5064e1e4415983091156229c8e982d9091e09a402e87b511aa0d7202bccfb039e051c02b413387aa1c3a067ca6b0012001465a8071029622fc39e843702662a9c011865d0be2019467d85ef07aa22ac70d908f1552295c5058b870ebe0c140678aab11d60de43d187f707ca1a14175869b1ba62d4c049803e819f2aa40028cb5198e08c49cf80ce829701c400280231c361bec18e8cb5117e002402a873d07aa10dc0c5815d1546295c535865d0bde2aac5548a0b1d9e3ab4689939f029641fc10f8ed9271905763fb815c83170c241c58d4480e3001465a84370b9e008c03887ed01d6386c1ea8aa30cba17bc2498fb7039e2712075c8a91092042c0a487b500b6466c99c903880e329ac1ea818b000a32d421b85cf00e2008c37d85ef092603ac3fb80c9138903ae51f836b01d62aa42e7819399062e1a0c5ca6b000a008c70d843707aa0ffc0388cb50e42173c37d85ef092633ac57a8a3f01d7173c2f885ef14ae0fdc17e8d310682227c5558479032603ac0d14133800a008c70d8aa281d70bf476c8cdf01d501c60048023000a386c6958cb480472a940d88437000a32d40c5807100fe04cc01183d503362bac5558a5714d6173c9ba939f0bde12748fe908f154e1b9c44f8305121a2c1413982a483370f540028233000a0f5445d870e8267008c002807100fe1e5465a800907aa066c5388abb15962a54522813314b6173c32e836b05fa1ccc44f83410bde2f04847939f042211e40c981a283370f5401180710012088c5478a6b147e001465a807f03360dac8478aab273e295c1fb83768337173c5608a4314b2233c1b582fd0bde227c24e86e70dda066a111c3d500460014038807f196a0024a958a8f0b9e19745608a4314b2233c1b582fd113e1b9c37686eb0335084644d847b24d506c60118aa2831710dc00280231a1632d20aec00511d61e8c749834f265501c6011821107aa0024002822300e22a920a5c65d273e0c140ae83030a5614bc74689110ede087a038c32b196a22fc54785cf029629d456c8abf14be1d8c32e908f26ea1ccc9cf807100ca062c0d381b1251a285441a83811ea1062eaf195eb1cf1052e5478a6b196a173c374889f063a0cac19c818b26ea0c140a5865d211e0574297852d121a2c1412687a110322aaa0a5ccb50b9e4dd418e832b0dd2310c1788ac118ca01c424e88170295062e5308a590ec645f46ce8733043e062c023893084230844111d4710009084655280090046001465a831d042210dc2e78223074e4dd4177865d273e0a1453a95350526423c1bb42858ec6173c32e85ef093a4e7c3df8e9f05fa0c1451c8911043d088e11183d514bd088e0048005196a008c18e82110ec610dc2e78c930f7e31941ea82ef146e36745dc8a51043f4fdc847893684232b0453b8a9b15b2292c2e7865d0dd21ccc8fe8cdf2262227c17885ef069212744d78913052e2514bc54023800a23b49a680228143147c34f8b712de1008e00291970f7a30943588cb500120f5452b80a10ff620440118acb152a2b242e7815329922bac563944b113e1e7c4348cc7004a596418283030a5e13b474641538ff60d1c429932a8047204418e8cb502a6173c9ba82f100461d8c434807114ea3a7c6258c6523fe0c1424e852d0af501c63b1886b196a0bc42e7831d246a0b340388a150362069cb5b95eb0cd22d2a0d8c763162a3ce4a648b45150d01c66498e9f18ca06e4182849d2651008e65a85cf26ea2b64374944b113e0a140118669060a24842f880710e0e01944fc81a72bc5054e4088cb515322a6c534822b1d12324c85b8c6523fe1e8491a860127ee1554297852d049e06e474c895d126644cc48540a1800a30941ea8a57196a02842e7815314e22b2c5648a4502660dac17e8b87035b337c76c819b842203ae17e80e11aa20ec4075912282a7001465a80a107aa2aa42e78c831d3d052e3b193750dd2)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x54c0ab404b800a3a140254027955e00148c58aa5000e008c555802702a6033c51340e5a3160012067c123019d009e0728023000a04cc8c58acb145622b400288fb1e662b244628c9507ea1a140048027071e2e542bb88bd0aca2fda099c00523162aac09985cd02af2aa464a98010d0a1cfa099c023144e4f74091c763000a0bdc025cfc10f7e012a072caaf01ca2aac0118aa5000e0fc40998a3f02a6497c926812282a7173c5474123944e0bd48ea889f160a3d7c0918a8e82670fc4358828d2b8e295c0738a3e824701b4862912e81cf40a475b40e595562abc034c069147d02ce17a80ce80d300247f48a5680130f3c0024007800a397c003800523160f3c011800900d101c683494e680d32abca648a272c36295c17b889f1186334c5544009955e2aac0118009000a0f3c8c58a27004e2e541f18eb1071e22b4a738493062609643039057250230e49fc4027a09e57bc52d92fd1925002600283cf23162aac554800914ad008e1ef800480132abc77f8a3e800f001447d83cf2316176c45e8e5f05225d245ca870d1a1d001601380051da601a400380050012008c8858ae88047001c0048ae900e2008c0028a2700d222fc004815314ae1cf418d8aa881572a5c5c38a9880e30014034800700121abc5744069800e00245748027000a23b475d806902ba008c013800511da34fc003860b11520d1c8cb8ba5024a1b7c7f787791f9101a6003800915d2009c9dc800480a307f459c8e82800f001c0138ed3000901063ae8a7c800f29ac0118005144e29040288027196a01a421b85cf0cba17bc2498071000a008c5138a4100a232d421b85cf0cba17bc399806d211e0a740348041004e1bec961939f000e0104553407196923eda003c757000e227a034c023000a289c5208051008232d445f82f31136227417a82f705f210dc14e865d211e17bc2498071015602cc9cf80e5058e44d422782a700d102ce00288ab004e008c65a800914c22b643f688a71f6e1c5c11285e51e0902ae847865d1496291c9cf80e50eae5d92038c0050046289c0288cb51482010421b908f0cba0a7417c82f705ea226c45f81dd0d0e2aac0728819226a01a62338aa680a301040118005144e009c65a800900a229a45378a730b9e23b49db8a5105ee2e1c0558a7480a32a8c0028051221601a40028cb50b9e008c51388ed004e4edc52b82f700824e2a034c0050046289c4768027276e442c52b82f7008222fc0048a9715321cf45c34051954601440028cb50b9e009c47693b70046571c5138a411f72227c091832106460634036807100d202ae3f6919680d3008c0028a271482009c4768cb5276e571c52b829300d101c6013800511da008c9db95c7144e2904190818d196a01043778a57148e0fdc0344051804e00144768cb5276e008cae38a271482002451e8a5506460fdc75d83af076244641a091071532093c07380b300d1010601380051da629ac0208071000a0ce465a8023144e290421b81230b9e009c45f80510e663bbc32e908f00da2aac55489ed273e0b2c7678a0b0156227c76c86f71222242c2bc821e81570b3c17b82f9063e039489a821880e3009c011800500121fb442480ab16de042c7e395d4808300240028cb50046289c5208041086e173c0388a6f2a5628e453b8eef167217bc17a939f092602ac53a8cdf1db204b6486809d01d31a2c09686be813b251c582809d1ac101c60028cb50046289c52084370246173c01386fb00a21ccc32e908f00da17bc24980ab00e2292c524939f01d23b6444f86f7121a242c5828579058e2064bb7886d0b563a32074c005196a008c5138a410cba4e7c2e785ef0e6601b48478123117e571c17b82f903ba0394163881908aa1ae443688d30f8a4d7a072cf43083a4c92038c73300da01c455440ab804e008c00287ed109208847db407185ea423c32e8eef0b9e3b6466f890d1222251c4a8809d223240ac09981fc80a32a8c020c027000a3b4c002834707ea23b401393b70046054c65a805114ae571c3588721144e290445f8009232e2e94086873d0082227c6208321064606340368a6b00d30ec407483af08a2113c0b4829512aa24ec4858ed9015501065348a3d153606b454c4027804e002457480710046009ca028005144e32d40048041086e173c091806914de54ac5388a731cea2ce42f781570dce2c5c24e8a7725520394190406980d22a92003c6f10de624340039289132e3fb4bcf84a880d310dc0138023280a01040388005144e32d40348157800a008c65a85cf00fe346c8af89d1113d01a609185cf15d6055c32e8733211e2ce42f78b17189a047403489cd032d01a62e7865d0bde12741788123085e01a44a889a50d0e514208ec1230239055e2e7819b158101065528437001200140388023004e50145138cb502ae23ac03f883f16b2458c0208edb0246047453a8edb030a047411741578dc65014513815714d621242188a27196a5014555819b9ab6065e09181a320e64f520abc6e3196a2aac3b181570cba1ccc2f7865119262aa20abc123023a2afa038c023004e0014004819b15d201fca028a27196a067c03885cf02ae29c455d97fb148a2b2c563865d211e4e7c0f48b39126e35c48aa889e82af01c42e7815714de54ac51c87330bde0bd4328832082af173c0d8407195d62a4c5348a3d152a) (ReplayFast.packedGroup 6 0x48c011819b02c2453c1078007028a0014225801f048e0fac12780092e1e40cc031cd5f0b5a3a440318a2314a62a1417b81338dde15fa091c023033605841078007028a0ce4002818d112a002409181330b9e1204b6d418da29e0ce4225801f048e0fac6768abf14522a4c55e8c951baa173c377907717561a4c742952082c3001c0a294e10336008c3f6823100120a340c68f952be2287c52c89e500e605840028b950976221a0b0ca030ee2287c03987950df622c42208a531022116c2d68c7b0bee058472187e2851b0024002838f051a1fb445e801f050b00145ca83e108d6451429f8f472e3a08f2118c0230fda001c0a294e103360ce4002844b050a3e541188689118631844638cb310225274220865d20310a160118005050a0a363c39769039a3bd2142c0050046066c3f6823b000e051469582850d1232cca31428593e228a486c8a92847702fc44a884b1c3d05160118baf028908ce08c862e828b051401180070466002436c823b2c362e8c2ed8d4d0ca908ee1428023033608cc00485db028a573c25b86071e261954342823a850b00241198007028a008c74b862f0db1093e55f8a81157a2e44461813d2d92209ca9c4233828a008c119824f04e70464240424f849e08cc344814503360ce400380050896451c64a90d7075a3184543904f17ea45341a6424f84661a240a2819b004609368a788c2848f0e3c3bd85e117a508ce0a281c3800e3d6493b4145804600143f6822d175e05144e481c3228a2e520e1c0230fda08b45d7814513921ed44088ced038505160a280048387008c5d7822d031a001c514904f24ee296440881c28337066c5554225902233b20cdc00507be066c11280071f2a002446d4231800e53e452c419b80462ebc0118005033608c42cd8a268463066c003862f2176176c18a8602833708940118007000a1fb40cd8ccd097a3b443da88111c2649dc2ed8f448337008c00290eb000e1de4317822f0012066a117c7ed000a49dc40887b5139205160a28fb6844b00141ef8225147e289c4f693d3151d0896117800707e2083c011800508963a5c0738a7f0ede08c4b0d9607044a2a8c1108c948463008c00293b5235108be011822f0012067a117c22d0fda00143bd89c700123bd4b92422d8fda001462e91a9199908ae5428a3b1de6294a112c005145e1f54b6e42118916396a065c3f106420024ae3402380462aaa013d43510fd008e00283df154a087c065802700460ce400380050ec601c47ca820f01e2586ca648ced2052369486b893712322a9c4b389a915521a046ae40f181623cdc107844b07ea49240788a7f0b5a357c1a68cc5022e3be20dbcddd14ad032e55280270046001c002821f019601c47ca81b7041e112c1088aa7101e289c17b86730afd084651290d72052369449b899d126625d43b18f75152e09e446189a305a211fc74241b7841e1d8c1c880b107f209fc8148da521ae24cc48d8015151e31fc53f419790360cec46140cb800e008c013821f001200148a383f500e23e540cb8ccd0c4a032c0cdd0991729065e002924903f6347c4528c391bde50cc1168157890a5152038c00914ad009e013807113e628ac54a95b90012296a038c007004e00140388f95079e0634ad495f11406279450f9115196101c60038023004e0014004838f00e2055c0cb868f14ae289c5538a8f13da2744814837d0689065e0ab88c31966065c7b4837d13e9065e0ab88c319663da47ba8c3d14ad055e6ee8a2714ae2a3cadc89ec80e3083c3b1833913e228a4549837d235a066c1fc8abd1dfa1b9c5c894a719662f94151813d2409009e55280070012009c03895ef1f2a56a46494071800e0024013819700e2589c2408fdd02ad01c60038009004e065c8a383f50046001492488a501e218bc03841978ec62afc4f88f591eb6296451485a706fa53ac85b84790aaa2c62013cea10012001ca9d821f000e451c1fa800900460014013820f0896295c4f690291b4a1d8c75788c3144e357c5538fb5204a393a065ceaf19d9009e002838f07f2492468f862f18724d0c01c8027102233b40cb4027914a22b41df402395562a94011800700120fc43b18aa30196009c51b8a1d147a3cac8148da521ae46b47a181b71701009e0038009004e3e54ad4919f143d009e003800907e2571c55180cb041e1d8c86b924d21ee2c1449b89670422287c0138a54844316b46af411d823a2922013c2f5235a3d5c44f80271ebd087e0038aa284233bcc96082fd081a46620feca4314b23bcc55e41dd8a8e14120d8ce370caa040401f419f94ae50dcae18dc083372aec4f88a8114522d3c6eb912a81cf001c0c28a3f0336295a065c0cb0012001c01183f12b8e067c51f8a570336039a0c1c5db0305032e0048007019506b606884228347228c59884dd1891067e5258ac114c2066e2069146819749dc9ed88c10195065e2ed85ff03fe180a0c2d2f514b1001e0028e5f01ca06140ae8006831b5cb4505418588da001a0aec0051a6e3934af34007800a397c0034133ac362bcc54c8a972a7a289465982f70d221a4c44f863d164240a43d4824f2409048e5308a1f14be297452a87570dde32cc2e7889f0d221a4c17c8b2126765c3a067c39b0ce9012e1518cc0804f01b41914007800a462c5578027000e008c5558a2729922bac552804b0b9a)) (q (ReplayFast.packedGroup 6 0x2d0c18385270a4a395c26d84c7167e15ac53986dd1122055419940e794823f2c58f8b43175a3e248df4085955e189c2e1907b023a2a9c37390f317ca323c5358a0b11fa05ec59f8443060d01a651380512bce01dc0428e4920f6496c8d680d31132226c3738c330dfa01a44fa40d3a0f6496c1d49505124d032e7d488c681671c249b9827d27d901460028051144e2fb40698051144e2fb403f8cb50b9e02cc5138bed0196000452d40cb944e32d42e788f117da01fca9795c70002032a056c8f10c4e170c15789a70db50146547800500a2289c073807b106e34dc5568aa5155e04745058cd1167e02b208ec76b036a46b483d925b21ea44bc49390ab28850146552812d023a01dc51380e700f620dc557812311fa0144097cbe11e99014683d8edb00a246b46198a0b14fe06d43b68497163504b603b811d00f620dc7c78be101e1047603b8a2700f604747c780ab155e048e535978f147d04767c7811c81e33b1488184e318723234078411d915a20dc3be8e2f1f5e13741008c3901e32cdc90740e794820fc40388fca81cb0e4c587850681a72a740008a5481973a7c52f40b3800a2f347428a6280d301a449340ad9f4a28fa055c8fd106e1df42e18d6719aa0eec170803102f235d465382d280d301cc8c38eed0be639a403440879256125c488407baa2e01de0028aac80e323f4174838f0046195a037c2e90efe30d2034c89f13260be417d90aa80c71cc437240598ed6282a028ca0b036a17aa003c68d1056230a002c005183e001a021c5cf1935008e0b9842908e1002655494e32bc9001e00283df000e001460e8007000a289c47788bf0086018c02894c900b2295c17b941b000e289c028800511de018c021805914ae0bdc00494c91f96008a031caab000e289c0048005008623bc215917f1ee5010e0038a270012010c0318acb142e2b4c0028e9b1711018e0288a2700123dca021c007144e00240218f731555010e454800503ae476c4778cb510923bac3b994cf007d0026002800711de002421588ab008602b445c82810aa243448d597888087001466b88ab11de10ac4718063008637fa031c005071e335c0fd8b1c8047008c5c44051800e010e740800480132aac004804300a20574003805101ca53245138cb5117e1cf40374051800e01441f88005144e32d445f827f0e7a0f3cae3814b154a28fc32e939f16723bbc0748aa70e9e0272028c007144e32d455d8a4315260a2c55e404380120fc40038005144e32d445f8ca30e7a010c273827f0166291408e8a3c808722a400281d723b623bc42493b3079e3bac3c0803f0b26090c719400987e2001c0028a2717123a0400483cf2992571c011cb950ad64d9a004c007000a083c65181d704fe1a14551802301620e6c00487810c4a089a004c3f1000e289c0028b890f7a23bc65a84d100862a0c75480091475010e1f88005089616b46628c7b1d9621c4331829b079e243cae38dac8047001c5138005194609fc65a8e811546075c34285e7004613ac0d64023800e00146518aa303ae2e243de862f14fe31ec4088d052592010c2ff4011872e05d404380e2801336743df917d035e1d8c42c82f51db23a7c2eb82230259001e557800507be2aac00380092a76001c011801100a2018c00484eb043e01dc002889500d22a3c5538aa913a204ca031c00700e201dc003821f002201440558023000a112c1078069229e002446188c500f60fac031407b94fe295c3b780f080d300143f688bd047600245ca83e107c6117429f82a926a65bacb448dfb171638da008caab00d22aac011805100ee02ac0038071000a0e6c0a280090fda22f430697250ef608ac0fe85ad050a1d340088237266213da03bcaab0156008c02885db1c82001c03b807b2a76008c02880770156001c002844b041e3a5c0658157229e2a8c8a388c3044229fa065c051004601dc00380e700f7176ca7c8251174901de002822d172a12fc29f8be880a3008c0038005025e01ec5608a9b0d1201dc56c8051049a0f3cb7f40518cba173c30786891462292c66c82f522ba337c76c805080ef001c03d8ac1025e2a6c32e860f0f2a01da03dc00700f63e54091812f00f6008c10f868901960584659800901a505863f687791f8e15c4bb4884b097612c44e485490f71032e112844080f701ec73781c300f704bc0558023000a1fb4065823b00f6087c3448ced19663dd46568a8480f7001441c8787003634b438b807b096243e2065c023000a02ac065814590721e1c77a40cb843e1a2401187ed025e230c40887b32baa3edc67181a701963da2097caab028a070c05580b10046001422582730d1204bc6764145828a008c003822e82af3a5c002874d07d64a3c580816f1a3e055cae74145828a1a24011822d1d2e02ac05880050896230c097c8231042601c1a68cc5118e04bc08b8fbc828b008c11681c281572aac00283df000e02ac038cf9500e1048e00495ef1b262962055c161000e05140cd833900460014225820f229e048c0c684eb112a002411880ab15f228945178a2d143e1bbc659857f0d1e1a341818bab20524812055c19705ee02ac7dc89f7026627d2055c2f715322a5c579970f015632cc208840f0d1a24b45d585d92409065e52f8a5514ba1d5c3778197175508c655f8885157a29643778cb3172210442079116831b) (ReplayFast.packedGroup 6 0x141f74225800a2b32111c0051431087ea3f8f78836b3f9c09a41459256409c151899d028904d62ed85c48223230c93288b280f7176c0da400380062a9201bc6890221000e002807b006e000c5618025020500de001807b006e04d45858ac0826b32d46b68aaa80f700140018037196a01fc556950b1ad2316455f40378006009401b800502064c7a01bc025154e001403d800300a2179c01b8ae3146a2b1453d80011a9648a445b86a914ca198403485db0cb219542a38545166204d401f835102a2388c4724135800a2b8c0008a651b3e099452783c707ea376a01bc0050ea200dc5198a29144241ec93e8d4b270900de0028aad0ea2218483d8037270a2a8c93e8a6a806f352c53788b7287e00da03dc07700f6289c5578751000241ec00180510da22a8c6a593850d1e369c09a42198fd211ca09accdb118e112c13f949d0cc2176c10f8aa8802f186400b400380ee4ebc001807700fe4e82001c02501a601dc0018051026a01ec5578861041e08642ed80371442000462c8a5114ea064403486550cb21a1434c8547118e00fc5989458806f41ec92787510dce2f949419385006e25ec3a988b684331d4494190f320f606bc5354135955e01ec09a800300ee014410c85db144e000410fc1b514ad08663a886e720f62f941018a2722e645ec094869323aa36cc46383f505d223f452b8a3f071e531c2384203a2e6077e83d87510dce2f94879917b1d4645c20dac0691fce196209fcc2b279504d69d0807680f700945534003955e0014012807700f6289c2988025270201440018aa720f6282c0da85230c4636ac9c28a6b06ea27b202cc8fd1b66223444785bb20d5000e5059381154e23f40008cb90f7a046c52b80030f1e29fc02c813e800706d47d390f320f600042f384eb000645cc9c2892712561a4c4cc8995118e077c8408135223d04fe0c8813f1b661954447869920d5000e0018a56835f516c8b98926800723f42ed819123ca000c34c86cf007d009655281af00ee009455581fd80fe545a0f7c83f11e63d320f5d01110dd06be585807681b7295c6ee8a3e812b1f5c9134025804a082c03b4025955e00140d7809500a200942ed80db15be29dc0f58ac1116e3644a3488b51eda298452587bd2a160fd445681fb06223b148c0835d06a206c20f5c00515be289c02880250bb6000445a94c514c21ef40d1c191032f3b14b9140f38002298206dc005035e02540128a2700a21dfc03b80db120603cca8b883717c2060e0cb888c81e7000452b9517106e068c5f08183106e176c4c38fa101e64a6432a965106a256f208aca6f1486100c7b640db8efe01442ed81ef03222da406d9517022a36bc72d8545056a40e401f92152fc1036e02885db03222da43bf80db0c42170c0fe8699007e07e416f841b184607ac1cf824509fe514a0f7c051144e07bca8b8cd10d76571c5df85db0b8a3ffc8ca41ef81b618842e181ef0d762efc0fec5db04061b720f7c77f0c42170c28e88ad03f630e432b869d1ba21b720f5ccd10efe18842e1851d0bb606445b488ad19f238e413741d9800a29e4531951305ee33a45f989cb249e0a6c8c6897507f506be5558005012a00940d7890300ee075e45a87bd2a1620dc3da87b303861df46dd8c0528ad070e3da83bb111e0aac17541af944e01dc45a87bd2a1604542da41ad906e1ed43be85c302ae2244158930e822b20dc762910323024a641698082812b009451380771556000445a87bd2a1620dc7fb8a56804b2a945578077004a289c04a81151555065e6dd87b2822b22d4a858cd10245025603b8a27012a0092088cd690cc21ef422f409580023164555877f05d22aa452b88373012065a012caa5004a2aba02cd0f520f645cc49581b5092e10bc1904025804a011e45a8076808b47040eb4025944e070c01280590fb61f74390800122e62c8c493894d008e3db48e08405160a1a44461857d141606d46508321008a22743244047835e2812012c0050386289c02885e715be4df450c8d1514f20f0c1d391c1004a02540f5804702c6498434486c10d7e318430c8d76812b001453c922f012a4102012c0250aba157c2a987092416226437686eb21e2191c57b8950812b00144568a7914324df43de82710f9648bc8ba81d915b60fd40ed873b106e46749038094808f47040d681eb239e32841908709008e044408a889d05f24824228864308ee10143488b0683d74704770892703af43ec8b09060835b49840d641c3944e1c84225805900ee282c0d7c7dd22e61f6c497897b12d206d48cf81b52ec60b5410c8b7703dd06b64db868281b718842e185db0efe006c06d852709725b7a0cdc69d1f09065e68183cd0061063620690f705b905d62e1877d2689058647e839102f6188c7388ca7057200fa0aec77d0c4239ccab5801d16d20dec8358d6682af170c3be888c828b449464841339f1e32d2028c051154904b64d88b2317ca2f245f589650de642240f5405180a24ebc03b411d918a04f43098035204e0a8c43784670e5e1354333869481cf00d481381ec81a70014298406f80de007c0fd8657085237ba028c0052d8a2a3c0288077010b32d4333807f2a4501a607d8daf027d01465528051144e01a469b8077154e1b9c07c925b01a641cc8f08a7e80d3289c03480e70c4e170c0288077010a1d349c087510036))) (q (q (ReplayFast.packedGroup 6 0x1d65538003001e066403a8bdd074e06ca03ac7e500d2412c210825f1c4636cc59b819080b31d743778be506b900de5578037001e000c0cc8a2700ea03fc02c85db01da057a0b0c75f0eba281a0afc76114d62a9c53f8aa9141627b4a699247249e32049b59001099903b602490e5256a2ae41e081c70e9a5c0c74340758bb606441a687e51b6622bc881960a80b301d402c83e7100d01663c285db03223e4402c8b5f0d0a1a6471c88c3007e0f144088e0880eb0d340af406d8b6a01da02cc7851a5900de03b800f000600dc1a380ff004223f42ed819100b200fc17083cd0842201c03688af256a43941d084711e2e4f2c36a86cb097e15b429d808280db01642ed8191007e0f340b0841f062223f440393cb0b8212fc15b97110c0d01662ed85bb0d3235d42e288070a6e164201bc00f0006016401b8bdd04ee16d4af68a1e806f1e144ef85db006e066c43e405985d21e144ef80ff071e01640bd81791679016647e8ca7286a11c201bc7e500b1003e55180370302003c1288689171a093c13782430c1e1ccc32e915d00ea01b482c93df1e7e03b44a79448801f06040078b8d045d003e001800f0232419c0c0803704e61ddc34481d304de446c4618271102222b405f88dd272e1a8a0e9cb8d030306041288077001e06040e9803704e6000c3bb8a27116a1ef40e188b70ce23cc449a8a68838720dc0e1418183a6000c00787770bb601bc03b8181146a56ecb078a4f233e0d440f841818006003c0e9806f0bb600dc12d960f0301096e7ca96c714a224d452f4251864e08ba0e9c1d303b35b0c03b41818302095a0e9c003001e419c2ed887d03a608bc51a8711116a1ef4671800106ea29920e9c003001e419c43e85db0232083c01b886103a6093c13781d901f653ec32a8c0d04e1074e001800f20ce21f42ed8119006e096c0e9825084b716d412d43659fea489c49341f1834e2dd201bcaa300ee00dcb614181830228fa01bc003001e0a7c01b85b52d8d01be1db89c91e4500de007806f155e000c57482e90eee00dc0f88347074e2aa40c080da868f16d451341f1906e1f947fb81f11e4501be1748003001e1ddc833811910fa498c037827f068e28d400093cb14c90d4608c8250868f043400181190eee00dc1a382510b6a287c50e8a2f1b4a2c348028c072e4d0d1e3bb88371b7906ce22581b2864f365445b400f9546003c5478f6f00ed097e1e68fa08333295c513800100ed057e457815e8303352c0cc400f955e06040078f950006295c55181d314d601dc5548935144d074e13981d304b23f74bc84257945e537c78f8a7483a74964408883d11861a1434481b083032abc0078f951546000c2258a570302073655381b39416097c5544181830201ea0ccd005180e0d1c49341838d121984a8a8b9a83031a240a8c8c32f222044c0481d3079a38fa007ca270332000c3c2800f045e2b1400088b7116a299433087bd1f22176c6968b5f253a38e432c858f041a0d440a881812b79003e03b82570332000c0008a57001e22bc08a815f2c0e29ac49a94de82bf1e143f281b316be2cc2007c2730f0a083c19c8311001e581c0af83f5116e22d433087bd1f2234b45af849a801f0c443c287e51f0606cc38c81831a5a2d7c25f88a1039a36cc0189651001d095e0cc800314d601dcbc78a3f0002295c1888499097a095c46383f5064e44b212dca211452093c50f8d91116d057e55e8f5d02be096c55f8a8114de23145d5813d104e239ca6d41998332289a122d005180e2c8a0ccc077000616d41b9819883671e143f288a71a5a09620ccc199048a000c17487851f062abc1b281b30bb62d520d9c7851f0622bc2da82e906ca176c95a929316be06cc30340e99ad2198407492d086eb03ec784424580060664457824486cb09fc01b8f5d24ed09162ef84bd0f0a1c6c45381a705e60c94032912c83330ba400187850b6a107c1ba80f7033209fc25e85df1aca095c1b28aae833303dc1c782e90f0a007c317824527e606641bbc2591e2d03de1888785252634b45af825921f206ccade871701ee12fc43e43758f0a3e0c1b9c4bf27950d96188815f006e1d242c3435d970a336c2378c76869b176c0c880691e4a1132132c5db03223c94a19803f08425f84132834c850f20dc8c087b3030636ec143434f851638b21a6d8270a8e582a1a4d0fb1b8a24ca1a3cda716c100160028558814700140514345800a118a1a0c00508c1002e002800a80a70014029433f800a4bda19dc0052a850cce0028444864f00149744323800a5f4a081c00502050c7e0029388863700149094315800a1f1a183c00526050c1600289b8860700147b542fb800a405217bc00521790bc6002904085df00147bb42dd800a178a0c0c00503010b66002874085ab00143c6408f800a023a168c0050ec90b3600285168597001486a42c9800a3762163c00529e90af6002982885670014bd342b1800a4c7a155c0050a350aa600296e8854b0014610429d800a49c214dc0052e010a5e00295c8852b0014b1e4293800a5532148c00529510a3600290a0851700146f94285800a2402140c00511fd09ce002890284e30014526426f800a29e2127c005146509360028906848f00144fd4243800a2a7211dc00515bd08de0028ad484630014561422f800a2b8a116c005151508ae00283f2844f) (ReplayFast.packedGroup 6 0x1b60028a2d143a28c47798a1e80a31c0cae38005155e0fc4028819900022974530875710362e446d08f1b2012370a028c3f10006182c30c80512376000452940518002017a007c39b000a003c65a8a27115610ac2bb806d00160c4497893fd1a6a43e47b2803f11d2150c3d987bd01ee01445479221201d03de12c834e801f289c55180770b6a09fc1d380f7000a2abc19c820f0162112c09583eb16a201ec408961b2aca003c1538a8f0ce25272095c499011d048e11b800504761d5c1188aaf05ee0bec6af834481ef0014069408f9ede2a3a03dd56511862aac53f82211545003e9e587ef097e14fc2b0856c800b003c5138a4100f600140078d7f07e101ee007940500f6003c0028a271f96003c1f8835f11e610ac03f800b05d211c4148812510f901ee0079405000a003c1f8842b11e601fc0058a2706be0df47e582e90522023c03d824713ee31644f9407b85d223cc57287a51b720832002ca2700f6003c7e58a4101ee048c4ef93cb0009048e007837d1f96290407b83f113e60df4123835f11fa3f2c1748023000a316445a89f70f7a36cc9fa40f791fa0ba400783f1237e05eca1a812b0b761e1402886230dc901ee513800f06fa27b403d800f1f9650141f881d901ee01b203dc00f280a0fc40288aaf00ee545c000827f08960ce452b807b03062a8a07dc1f3212102d66a58da52709003e09780b5001e23c441f80030eee22a43d38fc911c102d603b800f196a01fc51380b501f6054c51f8aa905ea2e1c7c78a9681f702d4007807f196a002c03840b5825e003c65a8a270246000c07f80fb00fe02d45548a6b116a1ef40b087850e32069c95d8a3e81f704bc0078123144e03ec1a38bb31142188c5358a3f05ea6104ac4419b9f1e06465c68a92827f201c6db8030824701dc097800f1946048c0078a27027e2a9c65a8153278e01fc554413f825e048c0078a2700fe32d400180ff03222aa409f8161954e41d40b08a7f147e27b4505882705ea20a40f18b8706da004c76c8cf70bae3ea40d48b06827f04bc091800f144e04fcae38623206a3dfa0c8c12f0006289c5ee85b483032ad465a412f80ee4fac007412380ee03ee0078a2700fe02d600585b4806f054c03b8a2713da485c547400f801e044401b404996d20122038c0fb144d003e0078071155e289c0918076808f1ef4023400f800602d408c800f0eee419c097887d17aa20444208b691c3e05b43de91790d0a230c45a822e825f1ddc0c04071816a000c83393cb0006003c05a819100e204bc03b819b102244f413b419b807200ec5f081190eee2d7c78584e3171d066651b8001143904be001800f016a01c403b827700ee003c05a88fd227a204409740718eee01c40c04191816a003c001877700ee2f848b34181823222b49478e6b114e372c763415180e617cc9658cb081f70004076cf8f14a902d601b800f0d62000c37d886101f603b403b8a2702a234dc53588b70cce2a9c05a8a9e82a32abc5538a6b0bce1ac437d8861016a060483a40b5916e22d40a8866b0cda41dc923945b132226ac49385b304fa495c53f8329016a12aa0c0c0b102a345cc45b88b52382491ca2d866b12aa10e4493411f823e0ce402c411f94ce281451c8a750eba342207dcaaf033200dc007807701f62ad40018bdd08960e9c0e68bdd02e623f40a8965b188d03ee01b807701f62ad2088cab500ed03ee0cc800f00062f74001844b074e07343f28db302a203ec3d986850a72164207dcdb3007e0b841e6880727e903b603b8037001e000c7c780ff151d01be377924302210126456940e806f000c01b800f0332012403780fb032101be001818102021a743bb81910a22228459b848f1dae11243f290b10359012602480ed00de03ee3bb88a1166e176c61781b080df03b400f8b6903021ddc08f803f03a623741cf819b00de03ec1f381c681f719542e280fb1111066e0fc97c8823f1ddc2dd8699033a195483380fb0ece00c2076c77701da228444081f081db170c5b4877701da00740608ed700de1d9c01880fb1cb6066c32a40ed82322da4076803f1086106c3f288070ff20842076d3770d323c840fa808280931ddc02480ed0072047c0c881b197de06c208fc1710d3a170c7fd40ed80921ddc076811f0366074c0f8c8a130322cda0e9cb690eee00fc46e811f030206740e380fb1cb60ad481c88a30e8e485402d83c6838f1ddc40386cd05b608aa0d9c777007a1a640ce81b191422cdc55982011bcd067632a85c501f65754595411f8eee2fbc08f803f03f2210c7d588072072396a08fc6990eee437432a80fb100d03b65b4804903021ddc2e1862711be047c07688a11dae1d9c037803119fe396c0cdc6990a9503b644080ec823f189c2e18b690eee2f545a1801b09be149c01f81f910860b7c38a811e83030a7c0cd8cf30301066e73981810d3a59ba0c0c8fd0eee2da41e68807111a223c2e0921081db1ddc0ce87548093419c2ed86230092180c78590e501124cf203ac4bb279500de5578a27006e003c03a80ed154e01dc3588861151e29ac92d88b5116e491c927978f0abe2aa4412900519b6490c46c8ff510aa24bc48b875f12ce24ec4bd8959042605a4948405994ce016453a415f9c462cda076c00f0006066403a80770fca432c3f2904b007e1a740348a6b1e3e0fd47118b370361)) (q (ReplayFast.packedGroup 6 0x1ef41368aa8802f4fac513800f002e0fc47e580339bba16d200bca27002e2a8c0028aaf013a2aaa00bcaa3002e003c0028aaf004a09fc00081b7003a0ce4225818300ea0d5c555900921ae04744f6888300660264b0f9268806700cc347815b1dd2222a03ac1190ef216d431580751f9d005e55780171546006c04ec123147d005e5518005001e0a040128017013a000452b8005155e09fc00d844b01622d441c8800f115a0a04188841f176217a45b39677040218dc59b90f902aa1504b0f8fd2813b0e4445687790b6a0c4420f8bb116ce59dc0df90f90c6e12c406380c312123f3200bcaa3001e2abc00081b701620274107844b0036048c51d876f002d0276551827f001e00945578119151e000400d867101ce435c06d915d16720272091d24d23aa026208ed0d7201227945018a530b5a3a9404c868f1dd102ee9108a92813340246a5812a80f3497c04a8b2480a740240738873006b3f540474017948628ec2d686531abe2322007c077154e289c00b83f1001e16d401a8aaf1cb2002a01ac01707e216d405d837d1f96006c007803513da0c4419c8ab122e6402453f907110360e9c3ab86b10896230c46290770d262fd4813817f124e0f2c49e811d151e046c55c88a6806b00141654017944e2a9c1a380030df6006c00780bb00a604f48048757012a45cc59189891256112c35883a701322abc51f82f51af635c47728b87025e2aa47b28129002e078c3ad872f083200d46c58fe102c2048a00bc92b12220bd448b8945125e25845918989128e06ec00b8b9f225e3f9403c902b083104f605d800f068e112c358801b00061bec1d380991022204c097caaf155223d4212941f108d014e22586b100061bec1d3809900a62aba091cb05058a07b204cd1730eae0254804881b1722497c461813d164624bc4c48b0512c249340f282a30132119c0dd9084817732d4557801b068e0e9c00786b10896366440d88c30d0a02ec0368a8e817706d4554401785ea2c8c3ab80bb002d01b65c887571036230c09e900910e6496c0748413042e2fec03640e98136039e8048c02813704f44c489bd201a105a04cc75710362e444618693082e49a40f080e71fc213bc397406d8eae206c926808e80cf18848dd40539cb2014a014d0a5079a428a00bc92f12562584033400f80ee003c002844b00da2c9c00b802914522af456088851486283c9b189f105ea000486495f71b420d0c04d8099131632bc6bd86f1122224ac3eb88b30aae40da014ca270896003c036801700a2006c5938aaf1f2a04bc0918757103632cc5c882f50d1e1a342098da1160a402478d8b22802f003c0368b2700061bec002820f002e32d45138029157a2b044428a4313e2025417a8d711b424024497892b1646258405d80678376019c48840bb83ce35ec1a1809b251100a600b8a27196a083c007806d164e000c37d8661003637d40008d4b201235a46c6939f0fae24bc014891712562c8c4b089a912a62a9c51f875712fe0bd46bd8d711dca06ec29990f106490066414882701d1005e107800f00da2c9c002844b155e005c7b48af9145228b450e8e6d13c228c44618b91082a104c3468933126e246c4ce82211abe006464886b9067a02ea00bcaaf041e112c55180011a96006c8048aa70eae206c5c880171e36104c047406d954601445138aaf00da3e5400d8aa308960ce455381238eae206c5c888c30d1e1a348048d4b1e3605145fa406d841e2abc00d8aa3000a5594804844b00020ce46a58aa7002f435c3ab881b19663c6c347822116462fd44cd82a31921003e03b800f01620014225806d1cba005c45f8cb5144e048c55e8ac1110a290c5079363012a432417a95f7000236846b8892f00520d0c4c6899f0272262c20c872f006a362c7f084d302c313bc437402b805600c2091c44b001e01b40588051002f39740028f95155e005c5148efd157a2b044428a43141e4d8c4618b9105ea432409e84131b421cbc5f59079012a085a00bc005002e3da457c8a2d143a28c44ff88c317221a3c3468413160a3f6c78d9758802f397400b8123025f291c50982f5249a36848648da70257435c7e88b2482471d5c40d8b9111861a3c3468d4b20123c6c09181451f2d048e346868f1036186435b92691abe24dc5fa81e3133a324200bce5d000a2b4c5258a170ebe0bd40f195f72192368420a841317d624dc7de8b052e0e247c591821d002e475a036c00f00da0d1c21588ab0722002c18892ad20be34d41038f651ca101b65518aaf04fe352c058844b001e006c8048aa721ae1d5c40d8cb31e361a3c5058f9700523a940f0899f0b5a3242007c0771546003c028cb8d1969006e0028aaa801f003c1f88003041e00142258aaf00a20c1c1278231046e08ec09182710eae2e4411682f5082a104c461878700361a347718b051abe35ec54786b30d6e2ce42bf86f112190146513844b0162003c0288005155e0fc4107806d1dfa2af4560888514862e4417a84131b424024047854f2795023e591890f03d501b6047800f000a2abc22580b107e201b4001820f09320fac5558d4b2012435c0958a47249a369c7de91d7164904ae40d8b9119663c6c1108dc3147501b6001820f08960014305860f0c322a3c8dd83eb150a2a2440d8b9111861adc6af4051800a2abc0368051052a03de11b8b910475) (q (ReplayFast.packedGroup 6 0x40078a41000601b445b88b51b321ef40298cb51152199c0388a991092042c8c0808880a7006c55740378c3e3f8a00dc02b003602ec029402b805601b400d800f1482000c08c88b51b3201d2015caaf005600dc00080b9001e290403680bb0bb622d46cc924f22ca1ef412b80990346045201bc8bf000202e40078a41000a4d947b6402b8002003c45f86bb017229047b6400180da22b404d8001017a00ac1888cef086a002c424808e80570004038809a8003026c03688ad001e29040018005017a0004188802b116a1ef4adf960f1c1a09648fb980505921522000c037017a003c520800300da046400088b51b3229943de826d14bd00de01b80bd813602ec00d4037801e29040018005006e2b8205dc0b9001e290445b866d2012493c054d16500f1026e04d8cb5155e014e2da800f1482001405c801b1b32402445b88b50abe1ef4001806d1eda493c8b283f5013202a40738c8f1faa2f2402980a32112068c50590b1166d02a654c8a93032e068c080815e8137176c036800f1482220c2f38cb50172001445b8001116a298453287d70fb245949278099241e19f41798da081130cec94c82552ac501b603b8aa7003601b451380b9001e022457780030df632d43ab8095116e19843369009116a2c8c05f895701a235c41909253059e3e1c22a947f26d605a2047c00f000a4bbc19f408980ee02240c0806c811301dc036800f144e2904001802b068d00de01b802b8622003c0058435115632d4706840904b250e4711884f059204842a4802a80db001400780bd15de000c37d806d045e28d456b8ae114f6293c3ab82f5290a22dc8cf8da1201222d40f487d7017e24ac5918d7b12be2c140dd81e30ae64222036c0bd01121ac404d80a90196023c036808f017a02a404d80890d62030c0078aef10361d5c7b38b910176230c45b84050cf219ec4958b2320f222d44af905d0e52422437f908480db003c5398a3914d20004063806c819702f4054809b01121ac42f3808f017202ec061d78f148d02ee0078aef0eae3d9c5c888b7080602ec3eb88b4811f02f40078aef011e02a205ec0bd155d02fe6279481022e2c8a05ec077001e501405e83390186006c04486b1154e402440d87571722230c05c88b7116a491c2af80bb24b6039c647905d017d030e002800f15f228b45108a311ed228947b38b91080a21cc92d812c817f2f9484493c5210902f603b8a270bce0ce404486b1001e290405c801b201222dc45a855f154e02ee927916510361d5c0d780bb0cfa0b3ca5840bb835e19f46d0889b05f2119c5f292048173003c53540a9801e001417880f68137003c0028a2d1f264cda047c00f000a4d94a5a4089955e014c03b4073957e1f045604053800a2aac0079009154629ac6a5916524fa04aa025c42b249100963f7853f2096414a00bc7ef031d003e01280171946003a01bc00501e5009603b8025144d00d634c80338b6e400a012c02507e23f2c019800e805310448b84025955e289c01a800f004a014c0148119006d00a60298029006a001483a91731556339c04a9009164627b45058a7f0026030c0254053801e005c3588029006a112c029801b011e579c002802513da28fc5058ecf151e0bd48ea924d1b460224073807306c621cc3bc8b0501763bc40a887bd2481023e00d80170d62112c19c95e7000a413c4f68a8f01ce01cc92d8957017605ac04d80b9118a04ec7ea4053806a00a40078025000a04641ab80531106006c044d075201227b451f8a7f14160bd4877924d1b4602f2025cfd5160a2314813804a806b289c55780350036032c0148035156a0e4400b800f004a046431180210572014c0548376806b289c5578029006a006c51f808f002e003c01286230bb6180c2ff8089097e00c41e58052811f014c002924d23aa005c7678a8f01ce3f548088b0510d215bc3de909f0145014e00295c4806b0014014800f002e57141c888ad17622d9c2f4820121f22cdc7904029944e2abc014800f000a00d401980cb155500d60078025041e005c225801b017e033c2da80db006a0994029403581fa49348ea9009000a368c04780350fae16a48d24035964600d2047d24d000a2a1cc0387c11876404c04740db801e009400b80bf147d033e0078017004a006c10786b1089613ac08c95e720122a3c073887324b6255c60d816b2f8e27b205fc77b115a07ec44a816f16022bfc8c28ab32072450c9a1869d0a0900a65138aaf001e009400b80cf017e006c01480cb819628fa014c01b001e009400b80cf017e083c225800501d2000406d8a8f2012039c92d802910e603f401ac97705ae043c8ea924d0069043eb008ef71491036e529876f01b503a6067839b0ef6498c872810f21860b8c55c40bf8ef600144568ddd03f602fc0b78b011bde2bfc242943305220c7a065c2f51b42402406540bd802602f459187d70b5222cc2ad8bd6817b3f54582901b1185014e8a89009002e1ac4225820f00a61dbc51d89e914fa513c17a8c5301ce21cc4ab8c1b02d602f2029c20f08962a3c073925b01d24754926805281d3496c4ab816b137a00044f18073017202ec074813b177a1a5206dca3714aa47549268da300a5032e92691d500f1031e92f80e7249a475458240c38d26032a05dc95702d6230c46380b902723f5200bc01700ed02766b480ba80eb) (ReplayFast.packedGroup 6 0x40278cb5147e0bf409180630f220f74876412381462aa44598e210c722e1a004c001002e00640768151009e0cb40338621003a00243a68c148013005c076815102460064033804f0011048e42388a1290d013e00088f517b652cc06d8b79005e12fc027812282a3006455590e3002e03b400c8193155606648048cb5012a2a9400187d1199233946e3866d164624ac4af8a3f29460542071c0010c46022c1cb817b065e038c548802083330064b54419391ea3154a62404f8b7a188402791cd0db505be0be8cb48207040c0b740ed81da01da0c8c001097a022c8b6418f8d8a1a2c73b417f898a05fc5ed4183800232d41968309115613145ed8d3502fe02743de950b20be3d946a08f53055505fe000808b069642a20bec8b70cc205be5608b0b157505ae64b8ac082c30584541416982062a8a0b0ca891ada2a020a2c503033504c63338190823b0ccc116401980ee006408e8aa70eba29fa00cc019002e01fc65a811d154e295c5548a7f14d6209c45b88e7200a19ac336813116490476076814501fe060400b40eda7d6005a026d4890001006600c804d0ebe2a9a026c001028a373c5054019954e00040a28dcf0896005c03f8861003201346bf80ed1552295c53f882713da28fc41495b11416102c0f18013043503b600b804d1afe051403f8cb501fe054c0c98aa8809b000400c81451b9e005c03f80ed14ae2a8c6a58aa92b62282c51f81e3009903b600088f31b9e01fc1848389115610ac2628edd03b6382c83e881125350066000801700fe00649d38aa90dde058200cc001072e051400b807f196a047419680ed258e182c51f8aa914ae0bf4551801914fd03b600b807f196a03b43068f8f153228f45498a7d05fa00666a58018823b00041cb8dcf196a131457280e908764ec4103943b26963f6408e40a1814223c43634161802e35fc65a815302f9057e000839502f628320adc07f02ab542c04e8cb482a34c9c356414583fa005e00b8076818f00043a6875f0eae234450b40379eea569200bcaaf154e005c01b86fb14ae29ac1fe80c6802f005c03b404d848a559cb268baa802f2abc00b804d027b295c8238aaa825f000425f802f0fde04848ee804e825312ec5f0812e822f00b409e401780020f74000803714ae013408b812916f2153c00b8139027b034429f813b21465baa09dc03b0d324974288413987d62aac54796272e1e402492d81359d46028c9204017802e5b3a097c001039e1c7a094c001100a036c5bc84bf02472f84090c001197e074208bc04d14ae55942068a3f022e49dc5c68efc822f00040268a57006e0e2406d8b7901ce428c068853f0f664d2cb448e132b061442073caa7155636646c18abe819f000425f85db0c0e17fc5ef85fb0a320d9c7fe404d800200dc6e780cf022e01347c780e6809b036c000939301d234dc680838911fa201c026962b0d0a230c408888d0e2656ac08ec065224e2a3a026c00116f2201c9c980e91a02373c2fd804d02a658ac2b686850a52230c3208667288901360008d01071258ac2b6853d0b1e50d43188039014e013208bc037022b00041ee880727062de2087cb7b0c0d033e000810f115e00dc52b943710222a9c412811515521f9488187b30f6a4ffc29f88a7166e176c2fd825d019d04560748036821f000401b810f11fa340408a80db100e03a4b1586850d321a744619435007e204417082bb056e0afa08ac0011a02176c1ee880716f212fc2fd81138ada464c303410f806e03de07b96c281fb00041c491f30022201c5bc8717096a1cb207bc0010bb60f744038b79097e5294b8640f39c0a285a074ced70195039e54b8f152b19036e1ee800081a300bc851853f26a5033eaea8ec90981032e5bc800080c700041ca81cf12c602348518b40806f01dc557803700c62b1c5388a5b2c66031e5c888b7018e22d45c2922f016b157c8e84063954e00dc3a886d120f6295c10180b500c5031e1fe913e80c729ac55183fd249e0e7201bc077154a2abc55380bf154e00dc03180c70d6202f2063c75120f601c4061c0b5154500de5538037017f080c52b4037806e1ac403180bd94ae02e605c8a3e80a7000431094e4806f018c01b8aa7286e41ec3a8882500a602d455f4063954a2a9c0318aae817700041c4830907ba36bc5bc80010bb614fc386971d066d018e52b80bb01a600043a8907b016a2a8c45a8389011e23f468082e9151e018c92d8a0b00021b9c3a890f320f6249c1b0845880c7182c03140bb8ea2080c83d80b5116a2a8c06980012a16176c792808f16f20b8429f803f0d3a04d205cc40d05fa33648668bbd16e5026e00088fd05d23404baf8088813322dc89f867920f62fcc674924f2746113a047c0011a0223f41c4802301131ef4a858db31125017e45a8a590536294402f975d221d01d655e955d116d01c614d88b680db41ec05a8a0f1d6a290a029c79500a62b1c55d8a451afa4a946d282fd2582103458281e71f6625ac12940538f2a179c83d88b7116a157c3e880531a9602d44978e7d148e275434682fd219a20cc5864053948619f40898d56806f297451b8a6514b2296c373875120f62f946d38d4b22f500ae5328a59030618744f2401b80020c247358e0d1ffa42a2007ca7314e2294453d8a6f0ea2001683d80b480070c74000ca2700ee0014015801b006e))))) (q (q (q (ReplayFast.packedGroup 6 0x244308cb50f2a00ac0f0caaf03a700243908a57007228fa0dbc77f293106b6000818d81562de2040c001106e3484889403985fa0632015c00107120c240158ec5004d006e0048039036e046400d8cb500c200044548cb50ef221243d58db526721d0c7a384df09ba49fa00dc039003648cc00481b7023200e404080979f1e06b2040c001001206dc3bc87ab0072006c0e986bb03c24d1cb1c8be1000200240db87790ae21c6425d84b1039200c459b80811c6256f452b809718f907860008009036e2f840a441d380021de44568175166e08040e493390f5a0c320dbd517036e074c00488490072006c0eed6b3116a07663de92fb0fa21ed4b538a4b04920bf41d741b7800600240db81d383a600e400d96e083a722d400481b50036074c3e8897d2c662b3a0e9c0391555073645a87d1053906660cc8aaa836b00041c583f882eb378c000401b800205d40048039003604643bc885f036a329428441b5800606da0bac0090072006c65a8ca302f9006e5f0801a81cb052c072401b800200240ba8039003653120ccd047155d05de5578b8d14b2411c560401b803600e409ec13d155d05468238a56803700040048175003606640a5c6b114ae02e455740e582a20b32055c5db005e1a5a00dc001001202ac00d802b02ea00e4072402b80020e2418488ad1d8a50d44e1950f2cee450c100803f166e029c0a781dc803700040048b0f071222b419c80390896046400d802b00a6050e456916e80572abc0159047171a2b0200dc5db003502ae000803900120cb41cb88ad061234d401380ab028605dca85814b1166199c0d6ca57153e411c54d4177800205d68748570829700041968009072e0c2401380390156542c45980352d75050e01e8009115a00e4a1993c11d8a039655580ad1166199c6998a9e815b4bec3e89047159d02ae00083970612009c26f88ad1a6a01f408c8fd907b649d418c94c480730004004814b0b8602ac01c883f11e253f41578b45015a269c1d591e5087e050c667403997c200e2060d46b116500e60da8ab5000202ac004803901ca05d41d1801d029606b42e1877d2a2e2abc76b80dd018247cc70b8031166e38c446540398012052c0558175035a1df401c951701bb5e8c00040398002052c3138009015605d40d685c30efa545c76b8ce11e16237c01881c9039a00040bb8c710dba00e4175889116d24c4419880dc807300f401c8630839b2cdc0ddce311e1105d65f0800100120524a8b81b501ca02ac0a585c300121df43888e170d0a2ad4a5c82e5106e3b143da87b302ea3d1c29f8faf006222847c241b58012052c05581b503760464a8b41bb837606b400088370b861df4310851d0fd236bc6b188a11f5e22042a493f08377000431085db1ac636bc0d641b58012052c08c81712a2d02de00085c30efa188428e93ff0232014c0fa83a519f2228405b85ff18da13fc5b2417596d2500401f41718b861df4310851d106e014c00093ff023207d467c81c1114202dc0d2825d18d9039600080ab0296170c004877d115a057407281712bce00740ba8e012f463b5c0608049110200c42a5803905d606c40a9946b11661ef46708891092620442f795a5153d06c634e8c8682eb02ac004814b2a2e03940ae88ad106e06c4a3588b30f7a05d20d8c8ad0efa3ebc10080491e02137459b869d02f3394c32a41718002002405588ad0296170c3be8627009200e40b880931a7a1b72072c15d0c42039400e837b0002188418488ad0b861df40298201303237445e286dd1f92263a0b6c6210b86479484186e502da18c20aec00103f60e2c14740e580020464184877d01ca06d2055c14b0012328c07480010012052c0d8832d0156545a0abc77d16d2459c6b3828d05c20b9c018803f0ad62422055c8fd02ba20dc05581570f7a36bc45981790cce333c54f8a55217228f20aec00102ba348491e41b1836200220a5c0010012052c65a807f0376073404e87bd04c6542a0e6c14b00fe002408c950b038f08d465a41bb800600240a581b780aa22d20d9c83f2275052e00080090efa052c0db86bb037622d43de81c702925e8c76b81b300622abc5358aa9021a2ef47fa8a3f249e0d220e3c8b50f7a1aec13980091c3220dc44782c1089e29aa0ddc1b714ae002408c8150836f00040a5827300121df445681b7116a1ef40dd8e1903163384bd197cd155e13e4b7b88110d4506ee3be883719a223744478df705d506de0a5827300120464a8b8001115a1df441b8cd11f5e3c0446e820109ba50c412c8ffd0a0213e430241b581160e340df8de482970004004814b03620cb452b89ed02a2217c0d98a3f05fa2abc55196bb155250dc87790fb20a906ce3be8837076e3c8c3f28f8300b6468457e84f9068106c60749517035300043be8309071206fc4568f011102012426e81a3814e270a0cec9f1188a27aa0a5c14b0011066652b8151955e2a8c5528a3f190641ec6d292291a9610348668b2308f9052e00081190efa2de445a85bf0f7a542c41b8eaa802f00041848dbe801301dc00b80090301048e65a88b70cce2a545858a9a81db28f417e814a803300040bd839711ea10ac1568c3e8013006400480ed155646cc52b40ed8002455c00b40638002188c04595310c120a4c24484c2809f00041c58312801305440768019002e00245558a57154e) (ReplayFast.packedGroup 6 0xcd411f81f31ffa14ec386410d8006083c19c827f0896002405883871302260c4c2895b14ae36946a581671796475c4998b231afa41ec56340f5941e0dbc52140e19a520384078ca4306e227c2070cd4b1b4a03941b88a4701c22912072cda51a9627d44f980e1a54a543206bc7831ae502f6507838513e101c655e81df158900a67f9800080370004184838900561ef479c912b034e019419b400d82ea050c12c400980ee22d40018001017a00240068cb500e200a400d87bd00aa0524085960103b25704b0a83f705fa22dc89f8fb3075e0ec45e0863b226a227c493893b032902f60048029001a22d401cc00300021ef402a814904c623c4589400d8072038404b88b500720384038800d052e0764ae0829924b658541fe844f249e3e34228400d8012006c014803901c21ef4038828501ae1ac400680bd2db1003600088ad061205d40788b372866378400685fb0d3a374486f40d780121ef400d803900e22abc0d980d701e1038607080391569038645a80010052006c01c80090eee392c07280710f7a3384aea80d90d7603845328add153e293c80287cd05fa31f41d8925b1ef5038659b8fc51c2d03667158000819b09cc7018580807301c407a8039246502e6000814919d60acc8f840398f2a22d407a80cd00e202e435d96d900722314432904700e237f203cd1c100f102e6000801b01ea00a400487bd02920d5c05c94b3067203340388721116e157c3368aab14ae27b43ec90471256286c5468a7b12ce004c16780e11d7d02e600080f5005200243de8149019a01c405c8b8d15820364a3c8a6e81eb22d400080090052419c3bb80dd00620434066886100e21ef478581c904b2378c35d8aaf03a6295c89e87cf08a60d92066c0f5019a01c491940f5819a176c038800902ea1aecb6c8be10012176c0ba80711d8a231470b88110d0a03d432a40cd8002176c004802900361ddc06e80e520ce00c40468607096e06ec0e48be11e1501c6066813d00e200240a5842d0a11052e5f0813d00e2025c0c2814b019906160388009027a025c01588b500e2028a066c13d019a0612075c0eb000106165f081ad00e204f40ee94dd0309077609e81ad155e06ce45b829b05aa2c3420682fd102240c20d6c071001205dc45a802b014504f60d98009194601c409e81ac821f043c00041b397c206cc45a41d98fae1f3456c41b3800600040048029003601c47f981b300aa028c085c10b10921ed402d8274836706b40388176835b01c400488b50f7a06b405141b18002176c5bc8ba70c0e022c11941a394fa1dd4504417394361dd4546407180020024014801b0eee07647258071000207843bb88a911e61fc40d981dc80e322d40008009003600a407280710eee076472587bd0e2e124c0d181731a6e03160a980c482e7157c3338a99153e295478a8a3d0f9e0bf43cc4071916a0764004801b005203943bb87bd0e2e57540b98071036222da0f3c0010eee392c71541b18f7a1ddc38b95d502e60c1479881b105aa103458682fd2ad106c600087771c96068a0a7c14f1385068e00088ad0eee1c5c5bc8c31096a3aac42081a316d103f60f080210eee18a407e41738eee1c5c06e88fd1a321a740b981b1156e00c20f0c0010eee422a0eec205134234042c241d9800200a40048161a0ce2de2072c77701ba20dc1db8f231f063d1c8d093210e8d02b60008d2103dd02ae000830907123404b15869d0d324bb2035c06b1c39026600089e719f900a6a8b8009013202ac01488b70cce02b40b080e5039b2c2c54a40e5815a002442488a90052006c0e6879301c907360148009015602b442481dd03331bd400041618006212456588b500aa0762056c0ad0053026455a807f155e02ac00d809903324e4c52b88b7005219ac03189ed14d62a9450583fd02c106664308795001233440e9871082f33cd45298a552462296a0b0cbbd20f60b0a05cca052372283a057c6611a8502ae055801b015e1e4c00480b911522124072c745056a4fc205cc0ab015b026455580ad116902be00d80ab0012026405781532d520664216816102620b448fe8aa4815f00240558099015e10b40be40af8012013c05580990f2a00e455790471616296a027c0011a4222b41848d11084e2de4425802f0a721edc8d082691fb2013a01cc0090e422b8401c8a60815700041208099003602ac69b8153151e29fc9128aa4815702ac00480af10c21e540f040ab8012006c04080ab27260262055c00107120f7441b88fd274e34040a1964320a242a413480311ffa14f43db409997c205e465a801b01ca002405c80ab14ae02645708b0b159d026645a8099159658cc3e140998fa22a6c53b920d013102ae2ed8175015502e60bc8cb50036039445b800903c65acc05581cd0d625aa405c96d8815700047628cb5050a176c05585c703ce54c45578e170d0a0a0a0f3c001155e5bdcb8688110516130a0f1c3b5000103965f08cb502f2002401581e301c900e601c8a4a83c700040c6800882f32f8400481e302f2006c41b8ec50f661ed481c81e900b61d2c45080f50caa32d40f181e903cd03d607a82a883d3002441b801b01e103d688180f524de38c20f3c6852d6905e60f18009003633443888e170d0a2f8441b877f1282228476287b3220640e41d28b3503f205e401f41e383c60796120800083c7)) (q (ReplayFast.packedGroup 6 0x36945559029201204aa014c001061206fc85440159e5e0002006c0050012011c00a800d005202aa006c001009e011c00686b1041e112c058807d005201dc00280092d522abc061c0031a6e030c8049029208e0734439925b125e26141c3840d19b2441409b8d56818713445448acb1536128c24f907b24b626b2055c03b243a2c2c692404f8002002400a800d014e00ec0028d25008e3734585921c802b01dc5578001002a00241af8047115a0014006818b285210a418493f9268607ec1ac96a91a222aac8238f25298900560008003009e011ca1483f503f6062c4568339041e112c00480b100fa0e1c4c28923002a001455784d11a6e2314408874b099629fc5528f63151d013e0008047285210a418493f9031622b4006800500120d7c053804f06264d0c19596ab2bd6069c45a82c6814f4f8c000404780ee0004023801116f2003409480678a9e001404b8117155e04e452b4047800200445bc83dd001a001403384bf008e0482006c00d005202ac03b80052a2e00340bb80a68157001403b8aab154a5aec66440a7800234840c6407b81020022006c009001a01ec040ca3f06e227b203dc001001a0014557820f089600241af808107d6004406d8b790c5e026495e807b060e586c0bb80d0813300048d784bf18320482040c00110a2004600280d2801b0014557819f0002001403e83eb155e083c225800d24f601dc03d8efd1ede3dd2006c005155e0ac40868076800b0024006826b000a0034ace8008800b0004002877f05d2004447e8d011a42225a008c00503c2004403b80812a2d0046000800503c20034004835f065a00ec07880110132002400680f1007601b43389522813306dc0004011800200440f08d211a4e542c5bc800104b216fc25c8d6902250176111836f04e100ee1388371048d005e08e8224802300040fa8d1c801b0024006835f000a4e4400083090efe07ec96e9428801b000400288ad002223f4680800d002e1ddc07480db100e2234b158841029e2da200bc00d000a00241af80110132005c0a1801d001e00ec55a80aa8077000445681a902ae00ec4e18b79014e12b426e9190802f0034004835f002204440724011955e0004002809900120d7c006801101d203f405e81e71bc631d4000877723e622b45cc805d091212349a18ce10d46050443a887908e1004603b80050132002400880bd171a545c0f2802a80230004006800501320c24004835f002e009c3148021108200440cd80c3118e2a9406f8b3718b2601471a8aa881bf000404c8017004218a40088309004e22b469a80df300a497498340df80021a1400888ad061234d401380f701be43e497c85410a0903de0008c712b06150498340c380020c24004835f004e22b41fa950f1732080487c8b3709c2150424884c900563862006c001000a0584002800900ee0d7c006800101320c241af83dd115a009c69a808b1fb242a40ea9805299a545a007c223070a091a002c005001e02ee1358008816709bc1b58270801f0014004800f272101d61c08a08801f01dc0028075000202ec107800f000a00241af8447018603e405940c380020c2402640b3954e2ad45578d3701862a9400192470dce43cc52b83fd17e629fc547839d24b6128c09b80b30761030e533800314a229c453486e716fe127c83d925b238e4e147e18ea30312231c09b83b2817f27cc1c18a7081770014007800106122a4403a408faa7e29ea044c9f5070629ca03ac1f7001101c613783810445003e002800f27220022007c0770002003c90d805f971a01c2007c001061200241af800f00be013403a875125e5017e000800500ea3df4b7b805f104a4bcc5f88aa880bf22d437387dd0fb64a0c5f280c300bd003e00080050012486c0188109001d00c6000800906be46bc2818fd90526072c1b48030800b01dc0478ab5000a022400480e1011e045409e80bf154d0016000800501ee023e0008089000a23f4004835f011e391c9d5832d02f602ec2388b7907ea170453640bb80024e9c170809b1d85023e0008089000a00241af8d0101b6039407081050176043c04788072aaa20445d1962a8177002408a835f01ca02ec18a88b4820b00241af800501d20414087808e827b28441c289f2821f039447e82e1013611a466741058002176c31081050bfd03960008d0111fa05ec73886e101371a641694089800200246e780e50112043c694809b017e4872087c0010112001407bd3a71569026e4fa8371148d022600080051b9e22d400082e911fa340404d869d0111039600280011b9e0ba4047c08f1169038650d838513f901b651e837113d500169c9800501c201b40048e472d8600042ed80a58116043a036c00100124eac723832d0ec22a9cb9480a506de01b452240e1800200141078dcf01c22abc052c0a51545038600480e113ca0dc451b40a580062a9c952827f089600240588a571a9635f46d289331f7a26048eb83871f2e0bf42068fb280e32aec52c917300e100169c98005155d00be1c28a0a800b03dc09e8009270200bc05e8a5701ca0e145098005142100be004835f2a2e032c016802f0fd214fc71a91451b663d1c05283ec827b2a8c55780011b9e00241af810d027a545c065802d005e1fa429f81ab26a504f600091af16f204f4317970d03fe530209ec00116f246bc17484b90c0e) (ReplayFast.packedGroup 6 0x1c742608147114d004600695570011003e0068005196a0024008807100323e3c00740198002004400c8009001a2bd41848071000a0d7c0458fd91bca071493a82270cb62ffc092801b0c46018c4d397e8803705bc002401980120044002807f0636003445a80708023002400680110166006473f8b0b2d650066004800d002202cc00bc1fd00090046000830900222a4400b80770246001200bc001002202840024011800a32d40088019003605f400b401b8332001200cc011000a32d403f80192a2e005a00cc001000a01fc008800d10763f640d382932e1a130c242953301f2532421e94f08023001465a801102fa01da008c0770002001403f850300310036004800d002200bc4f6401180ee00240068011003600cc011c1330009007e063803515a5006e006800505da32d40cd801180020044004835f01164d2c00082590149004603b800d000a32d4004801100360bb40198667003e00ac6649474803f00240068011000a006c17680850065006e008800d000a32d4004801b1f1e00ca00dc003000a32d400880b1001a112c00d8023013a01540c1401b800a056c008c001001a0014008832d01c600340028011001232d45c680f4802305fc000400d800a32d4004800d0022006c01d8f8f00d9006e03b800100fa0014008801b039e34dc65a801f09261c743de80c0803f054c8b58a8e803701dc000807d003602c4008844b000a007c6518023800a32d430681310c3e02741688cc90fae1f640b58a830b5a523c92d818e803f000403e8011001a001465a817902a63e3c076401b800201f40088005196a01fc0af8dcf0c1a00641128243045a010c118401982aa0012008c001001a0024008927b010100460028011015a005603b820b15550046006807b0022029c0b44011801a0014004807f0022545c01d401180ee001403f950b014e071a006c001000a00241af830917b6003400a9787002100560008005001a26ec455800906be10ac2bb8309009613145ed83dd16f2004467d885111a202647fe82290c5e4d0c47a8022802301dc002800d00020c2402589bb0326040a006c005196a003400c8011033601da008c00100320c24025927b02d1003600083090aa222ac69a8bcf007d0016004800d000a4e42007c07514d10016000800d000a00241af800f27d2023c18480150022073c67d818b0526049c044822723f20a2400d801f07d6130411e8d8703b631dc9f2401b80020024006800f27d22144008401580020024006800f27d20d7c00881cf19f6214415292b7011a007c7fe91ed044d00460008009001a003c9f4808f000a00440fd9429284206d46cb814d2686138c18c921e8023023c17783830605003e00680bb001a0014007809f00ee0004004835f0612351400681e32a2d003e000800d000a003c00881cf19f60c3c152806505261c7424995d50982051c69b8aaf006e41242f9868506fd003e0008309001a49ec548807700be00c2006c001000a00241af800d002a006c01380e100524af4023803d1c8e003c82380d8807b0024002800d004e00a481f8027002a0024006804f008e00f400d80050052003c070900924b621cc82380cb022e5c3c09a9626809f28241c289ea808f00244f28385140500f60048005001a009c014800f01c202f42d08a56804f003400480272b3900ce97f8a088057292c1b78a16804f01dc00080cb005a0c2400a800d000a00241af8033115a009c69a802b02f600f404b86990a6e144201ed58325f21e6a015c001061200241af8033004e15bc065800515560014557854f003600540bb8a57201200ac547925b1d463cda015c7ef005500ce557801b019600cc00a8067000a02ac0a885bd022e586c5d190028067000400d8005155e036c5bc854f155600cc52b80e72146411c87340338ade00ca01ac0c7283100ce0028aaf002a559445a88b70fb20a6c2088ea3203e352c549401b801a0014004801b008e003a014c9f9070a285a00dc00100521ac4002800d002a112c00480b100365ca49d5805d065a566c061401b800200241af800d002200a40028239002a0c24013803d003608bc5678a9f15c21f44910809b006a00cc035401b803601da01ac02b0a8a0c8c09d8f268037001400a8097000200540148005001a08e4008800906be0c24013856f006a1e4c0df8b37009e02ac4398a5724b640247518dd514fe2a9400d8aa881570014555404f95363c9411c8a09152a1f4454c94b7283a08548be4029800a003400a8009155e013c0078e47017a00a40bb94c500561ef40ce8c45070a2822027c07700020024002800d2b3a0c241af80d3004e05dca62854510964b8445a401580020034004835f002a00740078e4707ba013c5bc80ab019e03440a194be81a3001425f8791025e0af445a40cf8c4204642de880b020e38a4a8040ab8002013c004800d002a2de425f800f017a02ac5c685db2e1902ae000804f02320024002800d002a038405e83dd16f2003c5c68a57019e428c073404f801a002400a800f000a011e9d7813c8053003cbec83851f39005603b800100120d7c0068005002a0084023802901164d2c0bb804f00022dec0d8404f80020014006800906be0054010804700521e4406d8be103a1011e000817b199500a603b8001000a0034004835f002a2abc3c9808b002200a4b9480f51a96))) (q (q (ReplayFast.packedGroup 6 0x1464ee8018806f0fac05f8033a07e03ca017d1c1015100a60048af500221ac400680b10cce19ac33682dd153628243ec82cf122e256410f402181d62aba008c011116d00660068aaa80235aec45a88b70f7a0064014819100420044019800d0cc200bc039810b155d00a60108235001a00845c6816a8043019400285db004203043034021801a00140148065003200dc0808021116900de2ed824a80670064006800500be00dc05d809700d622d445b832b02d61984010853f02021962008c01103360064456803d000a017c0198175166e015c10081a507720d52019c005003222b400f8011001a0084016d6bb116500863de81970655007e21980748023006405080050032007c03580cb0021007e04b960e803301440cd801900a209fc004800d196a2abc0198a6b0806559200cc05104fe0024006824d000a02ac557808d0032282c00f8aa3005a008430f927710c64aca010c0050012003412680ab011a006400f8aaf00a2282c010802d80120034068402180120034028803d000a0934055808d00d60064067802d096a12ec01086290f2242bc040808a81a331145348a9b1eea3272067c00d0012001412680ab155e55941fa808d003201ac3de80c901462cdc01e910d21ce0d4c29a90f8815710d445588d722c601d46fd401980a20034002807b00d6011c45b829d116a1ef43e0871d1e6212d400c808a811b00340694051801200340028051011a4e4c65a8aaf115e4f6401a80d2811b0034056816880a3001401e808d00ba014405580d124ea4ab406740d1800a016400681910f222f8404240cf801a2e3415840ab800a01ac03280290bb6181c25f801080a30014035808d00ca003402388b50156025c195816b116e1984303853f09662032019c009001a28e45218a4b147a0b548ae900922ca496c095400d80ee0034002805100660602028caa300a20032000c18b0001032e3c58000819317ec00040c781920002061cbf1000103068378000817f0c3c00040bd95f6000205dcd45000102cea598000815b49ec00040aba5ce0002053d65d00010296604800081434b64000409f90a2000204cc7ab0001025e41d800081274cb4000408f9ffa0002046cfd90001022e6388000811334ec000408583a20002040ce4b000101fe0a4800080fb2ea4000407b99f6000203ac093000101c66c3800080db4a84000406ba3ea0002034cceb0001019e046800080cb022c0004003800606f2031c0030371017e185800080bb0f44000405987a6000202bc1c90001011e0e78000807b0e34000403787320002019c00117662284a98400d80ee2abc0008037000a0c2c006804700661d343b080dd00aa392c55a803d166e338400d8c9f1e110156000906723e900d6000830b04125e946fc403380660034000800523ea1fe4a818ab48067000401b800506160034023800900661ddcbd1803d1e16338406681c9006a2cdcaea801b1e12396c609403d80020f4c4034033806e0014006800900661ac402588af14d6013c01e80008097000400486b1000a0ce48fa80250096013e02788c529a62a9a027caa7080e101453f94d31552230c4138216809700141d3805914e500ce0008009000a00cc45793d9007b003c59b93cc8067000401b800506160034023802100120e348fa802d0a9e1fe401e80490c5242bc032804b04fe2a3c5518c450ce217c455487cf113200ca025c00f00d214fc59b86588093540c000404780020e64026404380021f9486587ab1c4900fe504875f152d00f60048a6a8077283c3af8abc806f0034011c00500023b5c8fa400d80ee003455a8022801b00340008623011625c201ac0010bb654c2019caa9154e2f9442a40319166548c3de8286805f0024330802b94de005e06a8a42801b4e4c00640118002022c7ec81d5116a046c3de950b0aea181a006c011002e0034a8595231e6253b444586e918862a3a00bc001000a005c0048273061600ac0eb85db29e500ae000808b000a0c2c1c68de5001e545a008caaf002e00ac0088009077900460008005006200443be88ad005d0046004938104fe3e3c0084031800200143c591f4805f01242198092805700a4006952300525aea008ca6914122a545498a9724fa5d5c7d6922900224e12014c0010bb63c3200bc0770052005c000800506162a4455a40178052005c5c68ac4802f00ac014802f001209cc002809d2a2e3e3c3de8287002d00be000800506164a8c1e886a70382001416c88b6805700040a28029804601da013ca7f0ed22a92011c0052a2e006e0008069001e2cdc32c853f23e90036002800d001f003c00040198002070418b401781f218345348a9514fa2a4c13c8a9720f648a48e3927d250645ec008d75d0ced003e13391f50fd24512006cb37000200148fa82191c31002600083c9000b0004004835f000a003400788cd27d20c244558011039e33ec1528127044e0a2407d8057114d00460088009001a003c0028cb5017e005c00c8b0b0c3d0066000800d0022005c004800f000a4fa44558309119a32d41af91af02fa38348db829326a90046007800d001209bc1c18246801f002400693910002003c0068005196a00240e7927b061e00440598243045a33ec15285cf0c2640b2008c001001e49ec00c802300210066000800d001e073c187927b000a0c2445582a50526) (ReplayFast.packedGroup 6 0x6c5358403015e278a00bc019002e00760138000802f1984004801100021d34006800502ba006c00b86210b8602dc28e88410a9a05b443a85ed00d5005e53580171589006e004801102ba1c440b8802a80330064a8b40118002004400d82370eae1d7c3ae823b04460094116401b803632d4000801d003e0074000801b00661d8465a801101fe2e3401d401d803632d4000801d00423e3c579402180020fac74b8010803b006c65a8f8f000a004401a8047004200e200dc0110002001400d82370eae1d7c3ae823b04460294116401b80360044000803307d6001403580010e9a12ec05e401b80360004017803f1f1e0024017801b116e000401f8761002219c401d85c3001a0074000874d000a01ac02e80210ff24d5c02b80d72f9a1b2404140398002010454b402f802200a6002804700021d340284025808e0086000874d000a017402c813e803f3e3c01f401b8022000400d83eb1d2e00ca00dc009002200043a6800d000a00d43b08c6b097a03fc01d801b003e19849008cbd13d9007e2ed86068037019c4038084802700147c7801a80230684000c00100ed003e01c8bed0139000600780008007000c002400f800a0084001c8b50f7a0122000c18100ee000c000835f0042003400488cd27d2003c00982850022008403d800d000a017c038809f0c5a2d8c0cd401380420d7c002805f001a0134466400f801a00249f488cd00f60014048835f008e0224035800f002600469f280111b320e0c4fc40138a7e1962007c059100e030c00f400380020024010800d000a2334023806b097e2f8a000c0250002000c030800300120004012800d0042003c03e801322e6001c54f866711663fac3de8c78800f00a400340139f1e29a2001c009000200940068021001e1bec08c8043017200448b9802f13fa286c5708a8d059e491404a9009002608740c3892b12be000a017d173005e2b64014c0450095001e7c78a9880032abc004800f004a001c9258009001e0094010804f000e0a14002805f001a22b40ba8b3700ae08040d2826110ba1de4316800101361b6c36f96af2bae1442000c021001e00940048007000a05d459b8201115a015c02f81a504c221743bc80010051001e010800500a6001c018c6b114d62aa4781800d13da28fc01884032209001e5358aa915463c0c93e80071266401c45a40538eee05d459b805700a301645ba404f800a220c925804380aa0012014ca7f15562a8c0518aa91dbe282a012caaf0042003c0028009004a00a40278aab076e1ddc0618837007a016c7c180430d4a1d1a027ca6b005f45cc017403d800222b43bb88371c023e0c3528742805300840078009004a29ac8b98029155600be804802e805300143f28048804b003403e8005003600945558a6b22ca402455190d724fa3eec0b1812a801f2abc014800f007a2aaa014caaf001200a419c800f154e29ac92d9247155621cc804881b025a2e42014c00f2d9e2abc5478aa7001e00840048a6b000a491c014802522e62aac80480788053013c0288028809f491c010800d155609fc83a9009100a45cc03c401194ea366453b400f801e00440048aaf14d62aa45538f0324b61bbc5c28be5080e24a2007c0111f1e00843f28005001e2cdc239806a80973fd445a403182b21004228401f9e12031a008ca8f000a008401a801100122abc027801f01fe012c8b98aa715522094018401f801a29ac93b801f015e3d72027c005004200d4008800900a61ac407f804f0095014e5358aa7005209fc028caa3248e4a940b2927d23b1012e00283a7023e29ca01ac0470f0a44240354031a48e01ba00fc9f513ee35e44f84011951e00843f280c30f2a002443086fb000a5294535801122e600a45058a7f116a22dc00f80b4805300344f6402180ee00840c08030804300140188021006a5314454802910920c8c049403583fa00c645a96292a2e00dc0028021106e0024006801900960074018805100a600d4006800500be1ecc94c80a7011e14f4035405380be22b486083e91919014641b862100a60dec3c44031803200141398051154619840184051800a1df401a81c28097002400c80210f2a2184390800d041e334438893e9154a4e4c0b88a6b147e29fc83d840301de44fc1ad896111360bfc18091df00c6021a010c8b5154a4a2c0fe951701a6008401bcab50036001201ac7e900d5008645b8005001200445538a6b0cd62abc92381af20f62a9200fc27b04fa4aba008c5db002100662ed800500230864035400d80ee22d4008800d00321f4400f80350f7a2a9401080a2806b007c00c87d10f7a00440048aa5147e01fc8a98a6b141628fc1678403089d007e0028011115a007c3de800d00d6355405140299152017c424929921810096012806a802300a400888b48053003401b8aea8023019401a8011009600a445b404b802232d400c8aaf007b002451f84a114d5004601a80650f7a001401e806b0a9e004400c87d90096002c95684090bca4432025caaf151e0064004800d24be55944d88a6a80230014028806b0f7a0044006800900be32d401282852b7e012c31384bb0b7a03242b686db166e14ec327808b054100d603280510022003400280b303221e4400c87c1155200d404c8ab880cb01443de800d000a017c0568047017e01ac036871d096a575404591f708ad)) (q (ReplayFast.packedGroup 2 0xc00a81a30001001e00080170022000c006807d002a0014004803d00a6002c00c8173000e22cc3de8ce109260312003c0030cda001c16e40198046005a001c003002f00549cc8000802b0044002801500fe01a42b5806a802b005401481fd2a2e00dc00e80170032548c004800d00220574388817127b6) (q (ReplayFast.packedGroup 1 0x1c0078cb4800f00640058f8f0032000400a8173001a001c723800b0012006c00980308037005400b8009003200043a680dd000603343de802c8017) (ReplayFast.packedGroup 0 0x770006005476780008007000c00b8011000a))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2437587 : (runProg 6 (evenMask 217) (s2437587,get4 s2437587 0) p2437587).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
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
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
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
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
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
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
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
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2281 := (m.upC 44 0 [45, 40, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2287 := (m.upC 44 0 [46, 40, 36] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2320 := (m.upC 44 1 [40, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2355 := (m.lowC 45 0 [47, 41, 37, 61, 13] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2629 := (m.upC 50 1 [51, 58, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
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
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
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
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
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
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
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
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h43 h58 h59 h60 h61 h64 h94 h107 h110 h113 h122 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u30 := (R u94 Z1481 94)
  have u57 := Z2912
  have u121 := Z2913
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
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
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
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2437587 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z2796,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z939,Z4033,Z939,Z939⟩,Z1540,(R Z2165 u110 110)⟩,⟨⟨Z453,Z2896,Z453,Z453⟩,⟨(R u70 Z1089 70),Z4105,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u1 Z1656 1),Z2354⟩,⟨⟨Z622,(R Z3312 u124 124),Z622,Z622⟩,(R u57 Z1232 57),Z1830,Z2551⟩,⟨⟨(R Z789 u72 72),Z3581,(R Z789 u72 72),(R Z789 u72 72)⟩,(R u60 Z1393 60),(R u7 Z1977 7),Z2683⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z2814,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,⟨Z978,Z4050,Z978,Z978⟩,Z1562,Z2260⟩,⟨⟨Z501,(R u121 Z2937 121),Z501,Z501⟩,⟨(R u7 Z1126 7),(R (R Z4123 u43 43) u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1705,Z2418⟩,⟨⟨(R u94 (R u70 Z667 70) 94),Z3355,(R u94 (R u70 Z667 70) 94),(R u94 (R u70 Z667 70) 94)⟩,(R (R (R Z1291 u30 30) u58 58) u154 154),Z1848,Z2594⟩,⟨⟨(R u65 Z832 65),Z3661,(R u65 Z832 65),(R u65 Z832 65)⟩,(R Z1425 u124 124),Z2016,(R (R Z2722 u61 61) u181 181)⟩⟩,⟨⟨⟨Z368,Z2838,Z368,Z368⟩,⟨Z1000,Z4068,Z1000,Z1000⟩,Z1582,(R (R Z2297 u61 61) u173 173)⟩,⟨⟨Z557,Z3231,Z557,Z557⟩,⟨Z1163,Z4143,Z1163,Z1163⟩,(R Z1741 u66 66),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨(R u71 Z717 71),Z3413,(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R Z1345 u59 59) u155 155),Z1889,Z2640⟩,⟨⟨Z873,Z3756,Z873,Z873⟩,Z1466,Z2051,Z2755⟩⟩,⟨⟨⟨(R u65 Z412 65),Z2859,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨Z1041,Z4086,Z1041,Z1041⟩,Z1620,Z2332⟩,⟨⟨Z578,(R Z3258 u125 125),Z578,Z578⟩,⟨Z1198,Z4164,Z1198,Z1198⟩,Z1784,(R Z2485 u110 110)⟩,⟨⟨Z752,Z3495,Z752,Z752⟩,Z1376,(R u70 Z1935 70),Z2657⟩,⟨⟨Z905,Z4016,Z905,Z905⟩,(R u94 Z1522 94),(R u121 Z2107 121),Z2777⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2802,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z948 u67 67),Z4037,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1545,(R (R Z2169 u110 110) u122 122)⟩,⟨⟨Z460,Z2903,Z460,Z460⟩,⟨(R u94 (R u70 Z1097 70) 94),Z4109,(R u94 (R u70 Z1097 70) 94),(R u94 (R u70 Z1097 70) 94)⟩,(R u65 Z1675 65),Z2385⟩,⟨⟨(R Z630 u69 69),Z3317,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u121 Z1246 121),Z1834,(R (R Z2565 u58 58) u178 178)⟩,⟨⟨(R u1 Z798 1),Z3608,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1402,(R u71 Z1993 71),Z2692⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2819,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z984,Z4055,Z984,Z984⟩,Z1566,(R (R Z2270 u107 107) u124 124)⟩,⟨⟨(R (R Z522 u67 67) u107 107),(R u121 Z3036 121),(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,⟨(R Z1132 u151 151),(R (R Z4127 u43 43) u107 107),(R Z1132 u151 151),(R Z1132 u151 151)⟩,(R Z1716 u2 2),(R Z2430 u107 107)⟩,⟨⟨Z686,Z3373,Z686,Z686⟩,(R (R (R Z1295 u30 30) u58 58) u154 154),Z1852,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨Z847,Z3670,Z847,Z847⟩,Z1439,Z2023,(R (R Z2726 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z377 1),Z2843,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1004,Z4072,Z1004,Z1004⟩,Z1586,(R (R Z2302 u61 61) u173 173)⟩,⟨⟨Z561,(R (R (R Z3236 u59 59) u64 64) u191 191),Z561,Z561⟩,⟨Z1174,Z4148,Z1174,Z1174⟩,(R Z1745 u66 66),Z2467⟩,⟨⟨(R u71 Z726 71),Z3425,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1355,(R Z1900 u69 69),(R Z2644 u113 113)⟩,⟨⟨Z880,Z3811,Z880,Z880⟩,(R u94 Z1508 94),(R Z2061 u72 72),Z2759⟩⟩,⟨⟨⟨Z425,(R (R Z2880 u64 64) u184 184),Z425,Z425⟩,⟨(R Z1051 u69 69),Z4091,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u94 Z1627 94),Z2336⟩,⟨⟨Z596,(R Z3263 u125 125),Z596,Z596⟩,Z1207,(R (R Z1798 u67 67) u107 107),(R u57 Z2493 57)⟩,⟨⟨(R Z761 u8 8),Z3505,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1381,(R u70 Z1947 70),(R u60 Z2661 60)⟩,⟨⟨Z916,Z4020,Z916,Z916⟩,(R u94 Z1528 94),Z2124,Z2782⟩⟩⟩,⟨⟨⟨⟨Z141,Z2806,Z141,Z141⟩,⟨Z952,Z4041,Z952,Z952⟩,Z1550,Z2236⟩,⟨⟨(R Z469 u66 66),Z2908,(R Z469 u66 66),(R Z469 u66 66)⟩,⟨(R u94 (R u70 Z1103 70) 94),Z4114,(R u94 (R u70 Z1103 70) 94),(R u94 (R u70 Z1103 70) 94)⟩,(R Z1687 u113 113),Z2396⟩,⟨⟨(R u6 Z638 6),Z3321,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u121 Z1255 121),Z1838,Z2580⟩,⟨⟨(R u1 Z806 1),Z3632,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1407,(R u71 Z2000 71),(R Z2698 u124 124)⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z2824,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z988,Z4059,Z988,Z988⟩,Z1571,Z2276⟩,⟨⟨Z527,Z3158,Z527,Z527⟩,⟨(R u71 Z1146 71),Z4132,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1722,Z2435⟩,⟨⟨(R u7 Z695 7),Z3380,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u94 Z1306 94),(R Z1874 u5 5),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z856,Z3696,Z856,Z856⟩,(R (R (R Z1451 u30 30) u61 61) u157 157),(R Z2034 u8 8),Z2742⟩⟩,⟨⟨⟨(R u65 Z396 65),Z2847,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R Z1025 u5 5),Z4077,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R (R Z1610 u30 30) u64 64) u160 160),Z2320⟩,⟨⟨Z566,Z3244,Z566,Z566⟩,⟨(R Z1184 u8 8),Z4153,(R Z1184 u8 8),(R Z1184 u8 8)⟩,Z1758,Z2471⟩,⟨⟨(R u71 Z732 71),Z3445,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1368,(R u6 Z1912 6),(R u60 Z2649 60)⟩,⟨⟨Z889,Z3818,Z889,Z889⟩,(R u94 Z1512 94),(R u57 Z2072 57),Z2764⟩⟩,⟨⟨⟨Z434,(R (R Z2885 u64 64) u184 184),Z434,Z434⟩,⟨Z1057,Z4095,Z1057,Z1057⟩,Z1638,Z2341⟩,⟨⟨Z607,Z3298,Z607,Z607⟩,(R Z1215 u72 72),(R Z1820 u164 164),(R u57 Z2502 57)⟩,⟨⟨Z772,Z3522,Z772,Z772⟩,(R u60 Z1385 60),(R u7 Z1962 7),(R u60 Z2665 60)⟩,⟨⟨Z925,Z4024,Z925,Z925⟩,(R u94 Z1532 94),(R (R Z2140 u58 58) u170 170),Z2786⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z2810,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,⟨(R Z973 u148 148),Z4046,(R Z973 u148 148),(R Z973 u148 148)⟩,Z1558,(R u60 Z2240 60)⟩,⟨⟨Z477,(R u57 Z2926 57),Z477,Z477⟩,⟨(R u7 Z1118 7),Z4118,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1698,Z2410⟩,⟨⟨(R u6 Z651 6),Z3328,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u121 Z1261 121),Z1842,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u65 Z821 65),Z3642,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1415,Z2005,Z2704⟩⟩,⟨⟨⟨(R u71 Z311 71),Z2834,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z995,Z4064,Z995,Z995⟩,Z1576,Z2281⟩,⟨⟨(R Z550 u140 140),(R (R (R (R Z3183 u30 30) u58 58) u61 61) u190 190),(R Z550 u140 140),(R Z550 u140 140)⟩,⟨(R u71 Z1153 71),Z4139,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1730,Z2444⟩,⟨⟨(R u7 Z703 7),Z3386,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1322,Z1881,Z2630⟩,⟨⟨(R Z866 u2 2),Z3749,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u94 Z1456 94),Z2043,(R (R Z2751 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z405 65),Z2854,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1034,Z4082,Z1034,Z1034⟩,(R u94 Z1615 94),(R (R Z2327 u110 110) u125 125)⟩,⟨⟨Z574,Z3254,Z574,Z574⟩,⟨Z1190,Z4158,Z1190,Z1190⟩,(R (R Z1772 u3 3) u43 43),Z2481⟩,⟨⟨Z745,Z3472,Z745,Z745⟩,Z1372,(R u6 Z1921 6),Z2653⟩,⟨⟨(R Z897 u66 66),Z3854,(R Z897 u66 66),(R Z897 u66 66)⟩,(R u94 Z1517 94),(R Z2086 u43 43),Z2768⟩⟩,⟨⟨⟨(R Z443 u2 2),Z2889,(R Z443 u2 2),(R Z443 u2 2)⟩,⟨(R u6 Z1069 6),Z4100,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1649 1),Z2346⟩,⟨⟨Z613,Z3305,Z613,Z613⟩,(R u57 Z1225 57),Z1826,Z2511⟩,⟨⟨Z781,Z3547,Z781,Z781⟩,Z1389,(R u7 Z1971 7),Z2676⟩,⟨⟨Z931,Z4028,Z931,Z931⟩,Z1536,Z2145,Z2791⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2797,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z942,Z4034,Z942,Z942⟩,Z1541,(R (R Z2166 u110 110) u122 122)⟩,⟨⟨Z454,Z2897,Z454,Z454⟩,⟨(R u94 (R u70 Z1091 70) 94),Z4106,(R u94 (R u70 Z1091 70) 94),(R u94 (R u70 Z1091 70) 94)⟩,(R Z1661 u161 161),Z2355⟩,⟨⟨Z625,(R Z3313 u124 124),Z625,Z625⟩,(R u57 Z1234 57),Z1831,Z2560⟩,⟨⟨(R Z791 u72 72),Z3582,(R Z791 u72 72),(R Z791 u72 72)⟩,(R u60 Z1394 60),(R u7 Z1978 7),Z2685⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2815,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z980,Z4051,Z980,Z980⟩,Z1563,Z2262⟩,⟨⟨Z503,(R u121 Z2938 121),Z503,Z503⟩,⟨(R u7 Z1127 7),(R (R Z4124 u43 43) u107 107),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1707,Z2422⟩,⟨⟨(R u70 Z670 70),Z3357,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R (R Z1292 u30 30) u58 58) u154 154),Z1849,Z2607⟩,⟨⟨(R u65 Z835 65),Z3663,(R u65 Z835 65),(R u65 Z835 65)⟩,(R Z1426 u124 124),Z2017,(R Z2723 u181 181)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z2839,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1001,Z4069,Z1001,Z1001⟩,Z1583,(R (R Z2299 u61 61) u173 173)⟩,⟨⟨Z558,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191),Z558,Z558⟩,⟨Z1168,Z4145,Z1168,Z1168⟩,(R Z1742 u66 66),(R (R Z2460 u64 64) u176 176)⟩,⟨⟨(R u71 Z720 71),Z3415,(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R Z1346 u59 59) u155 155),Z1890,(R Z2641 u113 113)⟩,⟨⟨Z875,Z3757,Z875,Z875⟩,Z1468,Z2054,Z2756⟩⟩,⟨⟨⟨Z417,Z2862,Z417,Z417⟩,⟨Z1043,Z4088,Z1043,Z1043⟩,Z1621,Z2333⟩,⟨⟨Z579,(R Z3259 u125 125),Z579,Z579⟩,⟨Z1200,Z4167,Z1200,Z1200⟩,(R (R Z1794 u67 67) u107 107),Z2486⟩,⟨⟨Z755,Z3498,Z755,Z755⟩,Z1378,(R u70 Z1938 70),(R u60 Z2658 60)⟩,⟨⟨Z907,Z4017,Z907,Z907⟩,(R u94 Z1523 94),(R u121 Z2109 121),Z2778⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2803,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z949 u67 67),(R (R Z4038 u43 43) u107 107),(R Z949 u67 67),(R Z949 u67 67)⟩,Z1546,Z2223⟩,⟨⟨Z463,Z2904,Z463,Z463⟩,⟨(R u70 Z1099 70),Z4111,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1679 65),Z2386⟩,⟨⟨(R Z631 u69 69),Z3318,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u121 Z1249 121),Z1835,(R (R Z2566 u58 58) u178 178)⟩,⟨⟨(R u1 Z800 1),Z3610,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1403,(R u71 Z1994 71),(R Z2694 u124 124)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2820,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z985,Z4056,Z985,Z985⟩,Z1567,(R (R Z2272 u107 107) u124 124)⟩,⟨⟨(R (R Z524 u67 67) u107 107),(R u121 Z3038 121),(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,⟨(R u71 Z1139 71),(R (R Z4128 u43 43) u107 107),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1718 u2 2),(R Z2431 u107 107)⟩,⟨⟨(R u7 Z688 7),Z3375,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u94 Z1296 94),Z1860,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨Z849,Z3689,Z849,Z849⟩,Z1445,Z2025,Z2729⟩⟩,⟨⟨⟨(R u1 Z379 1),Z2844,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1013,Z4073,Z1013,Z1013⟩,Z1587,Z2313⟩,⟨⟨Z562,(R (R (R Z3237 u59 59) u61 61) u191 191),Z562,Z562⟩,⟨Z1176,Z4149,Z1176,Z1176⟩,Z1746,Z2468⟩,⟨⟨(R u71 Z727 71),Z3427,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1356,(R Z1901 u69 69),(R Z2646 u113 113)⟩,⟨⟨Z882,Z3813,Z882,Z882⟩,(R u94 Z1509 94),(R Z2062 u72 72),Z2760⟩⟩,⟨⟨⟨Z428,(R (R Z2881 u64 64) u184 184),Z428,Z428⟩,⟨(R Z1053 u69 69),(R (R Z4092 u43 43) u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u94 Z1628 94),Z2337⟩,⟨⟨Z599,Z3292,Z599,Z599⟩,(R Z1210 u72 72),Z1799,(R u57 Z2496 57)⟩,⟨⟨(R Z763 u8 8),Z3517,(R Z763 u8 8),(R Z763 u8 8)⟩,(R u60 Z1382 60),(R u70 Z1950 70),(R u60 Z2662 60)⟩,⟨⟨(R Z919 u3 3),Z4021,(R Z919 u3 3),(R Z919 u3 3)⟩,(R u94 Z1529 94),Z2126,Z2783⟩⟩⟩,⟨⟨⟨⟨Z161,Z2807,Z161,Z161⟩,⟨Z958,Z4042,Z958,Z958⟩,Z1552,(R u60 Z2237 60)⟩,⟨⟨(R Z472 u66 66),Z2909,(R Z472 u66 66),(R Z472 u66 66)⟩,⟨Z1110,Z4115,Z1110,Z1110⟩,Z1693,Z2398⟩,⟨⟨(R u6 Z642 6),Z3323,(R u6 Z642 6),(R u6 Z642 6)⟩,(R u121 Z1257 121),Z1839,Z2583⟩,⟨⟨(R u1 Z808 1),Z3633,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1409,(R u71 Z2002 71),(R Z2699 u124 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),Z2829,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z990,Z4061,Z990,Z990⟩,Z1572,Z2277⟩,⟨⟨Z528,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190),Z528,Z528⟩,⟨(R u71 Z1148 71),Z4135,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1724,Z2437⟩,⟨⟨(R u7 Z697 7),Z3382,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u94 Z1307 94),(R Z1875 u5 5),Z2625⟩,⟨⟨Z858,Z3703,Z858,Z858⟩,(R (R (R Z1452 u30 30) u61 61) u157 157),(R Z2035 u8 8),(R (R Z2747 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z399 65),Z2849,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z1027 u5 5),Z4078,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R (R Z1612 u64 64) u160 160),(R (R Z2323 u110 110) u125 125)⟩,⟨⟨Z568,Z3245,Z568,Z568⟩,⟨(R Z1186 u8 8),Z4154,(R Z1186 u8 8),(R Z1186 u8 8)⟩,(R (R Z1768 u3 3) u43 43),Z2478⟩,⟨⟨Z735,Z3446,Z735,Z735⟩,Z1369,(R u6 Z1915 6),Z2650⟩,⟨⟨(R Z892 u66 66),Z3823,(R Z892 u66 66),(R Z892 u66 66)⟩,(R u94 Z1513 94),(R u57 Z2074 57),Z2765⟩⟩,⟨⟨⟨Z437,Z2886,Z437,Z437⟩,⟨(R u6 Z1060 6),Z4096,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1640,Z2342⟩,⟨⟨Z609,Z3299,Z609,Z609⟩,Z1216,(R Z1823 u164 164),(R u57 Z2503 57)⟩,⟨⟨Z775,Z3524,Z775,Z775⟩,Z1386,(R u7 Z1965 7),Z2666⟩,⟨⟨Z926,Z4025,Z926,Z926⟩,(R u94 Z1533 94),(R (R Z2141 u58 58) u170 170),Z2787⟩⟩⟩,⟨⟨⟨⟨Z187,Z2811,Z187,Z187⟩,⟨(R Z975 u148 148),Z4047,(R Z975 u148 148),(R Z975 u148 148)⟩,Z1559,Z2241⟩,⟨⟨Z480,(R u57 Z2927 57),Z480,Z480⟩,⟨(R u7 Z1120 7),Z4119,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1699,Z2411⟩,⟨⟨(R (R Z656 u30 30) u142 142),Z3351,(R (R Z656 u30 30) u142 142),(R (R Z656 u30 30) u142 142)⟩,Z1263,Z1845,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨(R u65 Z824 65),Z3644,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1418,Z2011,Z2707⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2835,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z996,Z4065,Z996,Z996⟩,Z1578,Z2283⟩,⟨⟨(R Z552 u140 140),(R u94 Z3199 94),(R Z552 u140 140),(R Z552 u140 140)⟩,⟨(R u71 Z1155 71),Z4140,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1731,Z2450⟩,⟨⟨(R u7 Z704 7),Z3388,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1333,Z1883,Z2637⟩,⟨⟨(R Z868 u2 2),Z3750,(R Z868 u2 2),(R Z868 u2 2)⟩,(R u94 Z1457 94),Z2045,(R (R Z2752 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z408 65),Z2855,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1035,Z4083,Z1035,Z1035⟩,(R u94 Z1616 94),(R Z2328 u125 125)⟩,⟨⟨Z575,Z3255,Z575,Z575⟩,⟨Z1193,Z4160,Z1193,Z1193⟩,Z1773,(R Z2482 u110 110)⟩,⟨⟨Z746,Z3473,Z746,Z746⟩,Z1373,(R u6 Z1923 6),Z2654⟩,⟨⟨Z898,Z3866,Z898,Z898⟩,(R u94 Z1518 94),(R u121 Z2096 121),Z2770⟩⟩,⟨⟨⟨Z448,Z2890,Z448,Z448⟩,⟨(R u6 Z1073 6),Z4101,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),Z2348⟩,⟨⟨Z616,Z3306,Z616,Z616⟩,(R u57 Z1226 57),Z1827,Z2541⟩,⟨⟨Z784,Z3550,Z784,Z784⟩,(R u60 Z1390 60),(R u7 Z1973 7),Z2677⟩,⟨⟨Z933,Z4030,Z933,Z933⟩,Z1537,Z2147,Z2792⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2800,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R Z945 u67 67),Z4035,(R Z945 u67 67),(R Z945 u67 67)⟩,Z1543,(R Z2167 u122 122)⟩,⟨⟨Z457,Z2900,Z457,Z457⟩,⟨(R u70 Z1093 70),Z4107,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1670 65),Z2382⟩,⟨⟨(R Z627 u69 69),(R Z3315 u124 124),(R Z627 u69 69),(R Z627 u69 69)⟩,(R u57 Z1235 57),Z1832,(R (R Z2562 u58 58) u178 178)⟩,⟨⟨Z792,Z3586,Z792,Z792⟩,(R u60 Z1395 60),(R u71 Z1988 71),Z2686⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2817,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z981,Z4052,Z981,Z981⟩,Z1564,Z2264⟩,⟨⟨Z506,(R u121 Z2944 121),Z506,Z506⟩,⟨(R u7 Z1129 7),(R (R Z4125 u43 43) u107 107),(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1710,Z2424⟩,⟨⟨(R u94 (R u70 Z673 70) 94),Z3359,(R u94 (R u70 Z673 70) 94),(R u94 (R u70 Z673 70) 94)⟩,(R (R Z1293 u58 58) u154 154),Z1850,Z2610⟩,⟨⟨(R Z840 u113 113),Z3665,(R Z840 u113 113),(R Z840 u113 113)⟩,(R Z1427 u124 124),Z2019,(R (R Z2724 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z373 1),Z2840,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1002,Z4070,Z1002,Z1002⟩,Z1584,(R (R Z2300 u61 61) u173 173)⟩,⟨⟨Z559,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191),Z559,Z559⟩,⟨Z1170,Z4146,Z1170,Z1170⟩,(R Z1743 u66 66),(R (R Z2461 u64 64) u176 176)⟩,⟨⟨(R u71 Z721 71),Z3417,(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R Z1348 u59 59) u155 155),Z1892,(R Z2642 u113 113)⟩,⟨⟨Z876,Z3773,Z876,Z876⟩,Z1471,(R Z2059 u72 72),Z2757⟩⟩,⟨⟨⟨Z421,Z2863,Z421,Z421⟩,⟨Z1045,Z4089,Z1045,Z1045⟩,Z1623,Z2334⟩,⟨⟨Z580,(R Z3260 u125 125),Z580,Z580⟩,Z1202,(R (R Z1796 u67 67) u107 107),(R Z2487 u110 110)⟩,⟨⟨Z758,Z3500,Z758,Z758⟩,(R u60 Z1379 60),(R u70 Z1941 70),Z2659⟩,⟨⟨Z911,Z4018,Z911,Z911⟩,(R u94 Z1525 94),(R Z2112 u107 107),Z2780⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2804,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z950 u67 67),Z4039,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1547,Z2234⟩,⟨⟨Z466,Z2906,Z466,Z466⟩,⟨(R u94 (R u70 Z1100 70) 94),Z4112,(R u94 (R u70 Z1100 70) 94),(R u94 (R u70 Z1100 70) 94)⟩,(R u65 Z1681 65),Z2390⟩,⟨⟨Z633,Z3319,Z633,Z633⟩,(R u121 Z1251 121),Z1836,(R (R Z2567 u58 58) u178 178)⟩,⟨⟨(R u1 Z802 1),Z3611,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1404,(R u71 Z1997 71),(R Z2695 u124 124)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2821,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z986,Z4057,Z986,Z986⟩,Z1569,(R (R Z2273 u107 107) u124 124)⟩,⟨⟨(R (R Z525 u67 67) u107 107),(R u121 Z3040 121),(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,⟨(R u71 Z1142 71),(R (R Z4130 u43 43) u107 107),(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1720,(R Z2433 u107 107)⟩,⟨⟨(R u7 Z691 7),Z3376,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u94 Z1300 94),Z1866,(R (R Z2618 u59 59) u179 179)⟩,⟨⟨Z850,Z3690,Z850,Z850⟩,(R (R Z1449 u30 30) u157 157),Z2028,Z2730⟩⟩,⟨⟨⟨(R u1 Z382 1),Z2845,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1019,Z4075,Z1019,Z1019⟩,Z1595,Z2315⟩,⟨⟨Z563,Z3242,Z563,Z563⟩,⟨Z1178,Z4151,Z1178,Z1178⟩,Z1749,Z2469⟩,⟨⟨(R u71 Z729 71),Z3441,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1359,(R Z1904 u69 69),Z2647⟩,⟨⟨Z884,Z3816,Z884,Z884⟩,(R u94 Z1510 94),Z2064,Z2761⟩⟩,⟨⟨⟨Z431,(R (R Z2883 u64 64) u184 184),Z431,Z431⟩,⟨(R Z1054 u69 69),Z4093,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u94 Z1629 94),Z2339⟩,⟨⟨(R Z601 u5 5),Z3293,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1212 u72 72),Z1800,(R u57 Z2497 57)⟩,⟨⟨Z769,Z3519,Z769,Z769⟩,Z1383,(R Z1952 u110 110),Z2663⟩,⟨⟨(R Z921 u3 3),(R (R Z4022 u43 43) u107 107),(R Z921 u3 3),(R Z921 u3 3)⟩,(R u94 Z1530 94),Z2135,Z2784⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z2808,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,⟨Z962,Z4043,Z962,Z962⟩,Z1553,Z2238⟩,⟨⟨(R Z473 u66 66),Z2910,(R Z473 u66 66),(R Z473 u66 66)⟩,⟨(R u7 Z1113 7),Z4116,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1695,(R Z2404 u43 43)⟩,⟨⟨(R u6 Z644 6),Z3325,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u121 Z1258 121),Z1840,Z2586⟩,⟨⟨(R u1 Z811 1),Z3635,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1412,(R u71 Z2003 71),Z2700⟩⟩,⟨⟨⟨(R u7 Z297 7),Z2832,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z992,Z4062,Z992,Z992⟩,Z1573,Z2278⟩,⟨⟨Z538,(R (R (R (R (R Z3180 u30 30) u58 58) u61 61) u64 64) u190 190),Z538,Z538⟩,⟨(R u71 Z1150 71),Z4136,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1725,Z2439⟩,⟨⟨(R u7 Z700 7),Z3384,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u94 Z1312 94),Z1879,Z2627⟩,⟨⟨Z860,Z3742,Z860,Z860⟩,(R (R (R Z1453 u30 30) u61 61) u157 157),Z2038,(R (R Z2748 u113 113) u125 125)⟩⟩,⟨⟨⟨(R u65 Z402 65),Z2850,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R Z1028 u5 5),Z4079,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R (R (R Z1613 u30 30) u64 64) u160 160),(R (R Z2325 u110 110) u125 125)⟩,⟨⟨Z569,Z3246,Z569,Z569⟩,⟨(R Z1187 u8 8),Z4156,(R Z1187 u8 8),(R Z1187 u8 8)⟩,(R Z1769 u3 3),Z2479⟩,⟨⟨Z739,Z3469,Z739,Z739⟩,Z1370,(R u6 Z1918 6),Z2651⟩,⟨⟨(R Z894 u66 66),Z3824,(R Z894 u66 66),(R Z894 u66 66)⟩,(R u94 Z1514 94),(R u57 Z2081 57),Z2766⟩⟩,⟨⟨⟨Z440,Z2887,Z440,Z440⟩,⟨(R u6 Z1063 6),Z4097,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u1 Z1644 1),Z2343⟩,⟨⟨Z610,Z3300,Z610,Z610⟩,(R u57 Z1220 57),(R Z1824 u164 164),(R u57 Z2505 57)⟩,⟨⟨Z777,Z3545,Z777,Z777⟩,Z1387,(R u7 Z1967 7),(R u60 Z2667 60)⟩,⟨⟨Z928,Z4026,Z928,Z928⟩,Z1534,(R (R Z2142 u58 58) u170 170),Z2788⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z2812,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,⟨(R Z976 u148 148),Z4048,(R Z976 u148 148),(R Z976 u148 148)⟩,Z1560,(R u60 Z2242 60)⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R u57 Z2928 57),(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,⟨(R u7 Z1122 7),Z4121,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1701,Z2412⟩,⟨⟨(R u70 Z661 70),Z3352,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1269,Z1846,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u65 Z826 65),Z3645,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1423 u124 124),Z2013,Z2713⟩⟩,⟨⟨⟨(R u71 Z313 71),Z2836,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z998,Z4066,Z998,Z998⟩,Z1579,Z2287⟩,⟨⟨(R Z553 u140 140),(R (R (R Z3205 u110 110) u122 122) u125 125),(R Z553 u140 140),(R Z553 u140 140)⟩,⟨(R u71 Z1156 71),Z4141,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1733,(R (R Z2456 u64 64) u176 176)⟩,⟨⟨(R u7 Z706 7),Z3390,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1339,Z1884,Z2638⟩,⟨⟨(R Z870 u2 2),Z3752,(R Z870 u2 2),(R Z870 u2 2)⟩,(R u94 Z1460 94),Z2048,Z2753⟩⟩,⟨⟨⟨(R u65 Z409 65),Z2856,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1037,Z4084,Z1037,Z1037⟩,(R u94 Z1617 94),Z2330⟩,⟨⟨Z576,Z3256,Z576,Z576⟩,⟨Z1194,Z4161,Z1194,Z1194⟩,Z1775,(R Z2483 u110 110)⟩,⟨⟨Z749,Z3488,Z749,Z749⟩,Z1374,(R u6 Z1924 6),(R u60 Z2655 60)⟩,⟨⟨Z900,Z3868,Z900,Z900⟩,(R u94 Z1519 94),(R u121 Z2098 121),Z2771⟩⟩,⟨⟨⟨Z450,Z2891,Z450,Z450⟩,⟨(R u6 Z1076 6),Z4102,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1653 1),Z2351⟩,⟨⟨Z618,Z3310,Z618,Z618⟩,(R u57 Z1229 57),Z1828,Z2547⟩,⟨⟨(R Z786 u72 72),Z3555,(R Z786 u72 72),(R Z786 u72 72)⟩,(R u60 Z1391 60),(R u7 Z1974 7),Z2679⟩,⟨⟨Z935,Z4031,Z935,Z935⟩,Z1538,Z2158,Z2793⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z2801,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R Z947 u67 67),Z4036,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1544,(R (R Z2168 u110 110) u122 122)⟩,⟨⟨Z459,Z2902,Z459,Z459⟩,⟨(R u70 Z1095 70),Z4108,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1673 65),Z2384⟩,⟨⟨(R Z628 u69 69),(R Z3316 u124 124),(R Z628 u69 69),(R Z628 u69 69)⟩,Z1237,Z1833,(R (R Z2563 u58 58) u178 178)⟩,⟨⟨(R u1 Z795 1),Z3606,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1396,(R u71 Z1991 71),Z2689⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2818,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z982,(R (R Z4053 u43 43) u107 107),Z982,Z982⟩,Z1565,Z2267⟩,⟨⟨Z512,(R (R (R u121 (R Z2945 u113 113) 121) u122 122) u125 125),Z512,Z512⟩,⟨(R u7 Z1130 7),(R (R Z4126 u43 43) u107 107),(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R Z1715 u2 2),(R Z2429 u107 107)⟩,⟨⟨(R u94 (R u70 Z676 70) 94),Z3372,(R u94 (R u70 Z676 70) 94),(R u94 (R u70 Z676 70) 94)⟩,(R (R (R Z1294 u30 30) u58 58) u154 154),Z1851,Z2613⟩,⟨⟨Z845,Z3668,Z845,Z845⟩,Z1428,Z2022,(R (R Z2725 u61 61) u181 181)⟩⟩,⟨⟨⟨(R u1 Z376 1),Z2841,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1003,Z4071,Z1003,Z1003⟩,Z1585,(R (R Z2301 u61 61) u173 173)⟩,⟨⟨Z560,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191),Z560,Z560⟩,⟨Z1172,Z4147,Z1172,Z1172⟩,(R Z1744 u66 66),Z2466⟩,⟨⟨(R u71 Z723 71),Z3424,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1353,Z1895,(R Z2643 u113 113)⟩,⟨⟨Z878,Z3810,Z878,Z878⟩,(R Z1480 u125 125),(R Z2060 u72 72),Z2758⟩⟩,⟨⟨⟨Z424,Z2875,Z424,Z424⟩,⟨Z1048,Z4090,Z1048,Z1048⟩,(R u94 Z1626 94),Z2335⟩,⟨⟨Z590,(R Z3261 u125 125),Z590,Z590⟩,Z1204,(R (R Z1797 u67 67) u107 107),(R u57 Z2490 57)⟩,⟨⟨(R Z760 u8 8),Z3501,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1380,(R u70 Z1944 70),Z2660⟩,⟨⟨Z913,Z4019,Z913,Z913⟩,(R u94 Z1526 94),Z2117,Z2781⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z2805,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨Z951,Z4040,Z951,Z951⟩,Z1549,(R u60 Z2235 60)⟩,⟨⟨(R Z468 u66 66),Z2907,(R Z468 u66 66),(R Z468 u66 66)⟩,⟨(R u70 Z1102 70),(R (R Z4113 u43 43) u107 107),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u65 Z1684 65),Z2392⟩,⟨⟨(R u6 Z635 6),Z3320,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u121 Z1252 121),Z1837,Z2579⟩,⟨⟨(R u1 Z804 1),Z3613,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1406,(R u71 Z1999 71),(R Z2697 u124 124)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z2823,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z987,Z4058,Z987,Z987⟩,Z1570,(R (R Z2274 u107 107) u124 124)⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R (R Z3050 u107 107) u124 124),(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,⟨(R u71 Z1144 71),(R (R Z4131 u43 43) u107 107),(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1721,(R Z2434 u107 107)⟩,⟨⟨(R u7 Z694 7),Z3378,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u94 Z1301 94),Z1869,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨Z854,Z3691,Z854,Z854⟩,(R (R (R Z1450 u30 30) u61 61) u157 157),(R Z2033 u8 8),Z2736⟩⟩,⟨⟨⟨(R u1 Z386 1),Z2846,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1022,Z4076,Z1022,Z1022⟩,(R (R (R Z1609 u30 30) u64 64) u160 160),Z2317⟩,⟨⟨Z564,Z3243,Z564,Z564⟩,⟨Z1181,Z4152,Z1181,Z1181⟩,Z1752,Z2470⟩,⟨⟨(R u71 Z730 71),Z3443,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1365,Z1905,Z2648⟩,⟨⟨Z886,Z3817,Z886,Z886⟩,(R u94 Z1511 94),(R u57 Z2070 57),Z2762⟩⟩,⟨⟨⟨Z433,(R (R Z2884 u64 64) u184 184),Z433,Z433⟩,⟨(R Z1055 u69 69),Z4094,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1633,Z2340⟩,⟨⟨(R Z602 u5 5),Z3294,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1213 u72 72),Z1806,(R u57 Z2499 57)⟩,⟨⟨Z771,Z3521,Z771,Z771⟩,(R u60 Z1384 60),Z1958,(R u60 Z2664 60)⟩,⟨⟨(R Z924 u3 3),Z4023,(R Z924 u3 3),(R Z924 u3 3)⟩,(R u94 Z1531 94),(R (R Z2138 u58 58) u170 170),Z2785⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z2809,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,⟨(R Z972 u148 148),Z4044,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1555,(R u60 Z2239 60)⟩,⟨⟨Z474,Z2911,Z474,Z474⟩,⟨(R u7 Z1116 7),Z4117,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1696,(R Z2408 u43 43)⟩,⟨⟨(R u6 Z648 6),Z3327,(R u6 Z648 6),(R u6 Z648 6)⟩,(R u121 Z1260 121),Z1841,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R Z814 u145 145),Z3641,(R Z814 u145 145),(R Z814 u145 145)⟩,Z1413,(R u71 Z2004 71),Z2703⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z2833,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z993,Z4063,Z993,Z993⟩,Z1575,Z2280⟩,⟨⟨Z540,(R (R (R (R (R Z3181 u30 30) u58 58) u61 61) u64 64) u190 190),Z540,Z540⟩,⟨(R u71 Z1152 71),Z4138,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1727,Z2440⟩,⟨⟨(R u7 Z701 7),Z3385,(R u7 Z701 7),(R u7 Z701 7)⟩,(R Z1319 u122 122),Z1880,Z2629⟩,⟨⟨Z863,Z3746,Z863,Z863⟩,(R (R Z1454 u61 61) u157 157),Z2042,(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u65 Z403 65),Z2853,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1032,(R (R Z4080 u43 43) u107 107),Z1032,Z1032⟩,(R u94 Z1614 94),(R (R Z2326 u110 110) u125 125)⟩,⟨⟨Z572,Z3247,Z572,Z572⟩,⟨(R Z1189 u8 8),Z4157,(R Z1189 u8 8),(R Z1189 u8 8)⟩,(R (R Z1771 u3 3) u43 43),Z2480⟩,⟨⟨Z742,Z3470,Z742,Z742⟩,Z1371,(R u6 Z1920 6),(R u60 Z2652 60)⟩,⟨⟨(R Z896 u66 66),Z3825,(R Z896 u66 66),(R Z896 u66 66)⟩,(R u94 Z1516 94),(R u57 Z2083 57),Z2767⟩⟩,⟨⟨⟨(R Z442 u2 2),Z2888,(R Z442 u2 2),(R Z442 u2 2)⟩,⟨(R u6 Z1067 6),Z4098,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u1 Z1647 1),Z2345⟩,⟨⟨Z612,Z3304,Z612,Z612⟩,(R u57 Z1223 57),(R Z1825 u164 164),(R u57 Z2506 57)⟩,⟨⟨Z778,Z3546,Z778,Z778⟩,(R u60 Z1388 60),(R u7 Z1968 7),Z2674⟩,⟨⟨Z929,Z4027,Z929,Z929⟩,Z1535,(R (R Z2143 u58 58) u170 170),Z2790⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z2813,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,⟨(R Z977 u148 148),Z4049,(R Z977 u148 148),(R Z977 u148 148)⟩,Z1561,(R u60 Z2243 60)⟩,⟨⟨(R (R Z500 u3 3) u43 43),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185),(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,⟨(R u7 Z1124 7),Z4122,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1704,Z2416⟩,⟨⟨(R u70 Z664 70),Z3353,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1277,Z1847,(R Z2593 u122 122)⟩,⟨⟨(R u65 Z830 65),Z3651,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1424 u124 124),Z2014,(R (R Z2721 u61 61) u181 181)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z2837,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z999,(R (R Z4067 u43 43) u107 107),Z999,Z999⟩,Z1581,Z2289⟩,⟨⟨Z555,Z3211,Z555,Z555⟩,⟨Z1158,Z4142,Z1158,Z1158⟩,Z1736,(R (R Z2458 u64 64) u176 176)⟩,⟨⟨(R u71 Z714 71),Z3412,(R u71 Z714 71),(R u71 Z714 71)⟩,(R (R Z1344 u59 59) u155 155),Z1886,Z2639⟩,⟨⟨Z872,Z3754,Z872,Z872⟩,(R u94 Z1462 94),Z2049,Z2754⟩⟩,⟨⟨⟨(R u65 Z411 65),Z2857,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨Z1039,Z4085,Z1039,Z1039⟩,Z1618,Z2331⟩,⟨⟨Z577,Z3257,Z577,Z577⟩,⟨Z1196,Z4163,Z1196,Z1196⟩,Z1778,(R Z2484 u110 110)⟩,⟨⟨Z751,Z3491,Z751,Z751⟩,Z1375,(R u6 Z1925 6),(R u60 Z2656 60)⟩,⟨⟨Z902,Z4015,Z902,Z902⟩,(R u94 Z1520 94),(R u121 Z2100 121),Z2776⟩⟩,⟨⟨⟨Z451,Z2892,Z451,Z451⟩,⟨(R u70 Z1086 70),(R (R Z4103 u43 43) u107 107),(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u1 Z1655 1),Z2353⟩,⟨⟨Z619,(R Z3311 u124 124),Z619,Z619⟩,(R u57 Z1231 57),Z1829,Z2548⟩,⟨⟨(R Z787 u72 72),Z3557,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1392,(R u7 Z1976 7),Z2680⟩,⟨⟨Z937,Z4032,Z937,Z937⟩,Z1539,(R (R Z2164 u110 110) u122 122),Z2794⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2437587 ok2437587)
