import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 811091) (lf 286725) (lf 286725)) (node (lf 6644097059) (lf 3506547) (lf 6644097059) (lf 6644097059)) (lf 139100906021021) (lf 68725987057749)) (node (node (lf 647215) (lf 141304358756543) (lf 647215) (lf 647215)) (node (lf 1044936280432214152) (lf 1187847) (lf 1044936280432214152) (lf 1044936280432214152)) (lf 11953868503918561476612) (lf 15772442819)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 16174686383) (lf 100065759117336) (lf 16174686383) (lf 16174686383)) (lf 7315628109) (lf 16712016103)) (node (node (lf 1286173) (lf 3342661) (lf 1286173) (lf 1286173)) (node (lf 1515577) (lf 16107044950) (lf 1515577) (lf 1515577)) (lf 5704933445) (lf 69826438291503))) (node (node (node (lf 1597603) (lf 16577781943) (lf 1597603) (lf 1597603)) (node (lf 10773132750418740527108) (lf 3441021) (lf 10773132750418740527108) (lf 10773132750418740527108)) (lf 8523341871) (lf 69825364451415)) (node (node (lf 663569) (lf 141304224751857) (lf 663569) (lf 663569)) (node (lf 1417261) (lf 14630838362) (lf 1417261) (lf 1417261)) (lf 12027736550504854511622) (lf 128108474425541)) (node (node (lf 711652314142883974) (lf 3178789) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 12148170915) (lf 12080300084) (lf 12148170915) (lf 12148170915)) (lf 7449731147) (lf 131407411962059)) (node (node (lf 12684894365) (lf 3424597) (lf 12684894365) (lf 12684894365)) (node (lf 136901614297241) (lf 136354475212896) (lf 136901614297241) (lf 136901614297241)) (lf 5839151127) (lf 140203773485263))) (node (node (node (lf 1122439) (lf 8389615707) (lf 1122439) (lf 1122439)) (node (lf 56628540203047) (lf 1187973) (lf 56628540203047) (lf 56628540203047)) (lf 1144019321196298398) (lf 1144036915530023070)) (node (node (lf 10403094675) (lf 3293443) (lf 10403094675) (lf 10403094675)) (node (lf 15906250925) (lf 17046757502) (lf 15906250925) (lf 15906250925)) (lf 1044949476048404616) (lf 56631493189671)) (node (node (lf 88520954912905) (lf 3211569) (lf 88520954912905) (lf 88520954912905)) (node (lf 11363464594523139899412) (lf 126456051843126) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 62127843434573) (lf 68726792429613)) (node (node (lf 12819112095) (lf 3375457) (lf 12819112095) (lf 12819112095)) (node (lf 103916399648939) (lf 16913350780) (lf 103916399648939) (lf 103916399648939)) (lf 6510256153) (lf 62129722695761))) (node (node (node (lf 1286289) (lf 17181941948) (lf 1286289) (lf 1286289)) (node (lf 12416589991) (lf 15033475168) (lf 12416589991) (lf 12416589991)) (lf 5570617411) (lf 1153045214564843680)) (node (node (lf 46732801187861) (lf 3326221) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879702699) (lf 15033573472) (lf 11879702699) (lf 11879702699)) (lf 120410416439491) (lf 9076870068535266164902)) (node (node (lf 10404224882845128286226) (lf 3178809) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 11437260579666835947558) (lf 139650460008506) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 6107603027) (lf 139104396091565)) (node (node (lf 87046200935750735069642768) (lf 3211625) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8389107771) (lf 122610245001371) (lf 132507057856721)))) (node (node (node (node (lf 286739) (lf 2023651) (lf 286739) (lf 286739)) (node (lf 11476967587) (lf 3408249) (lf 11476967587) (lf 11476967587)) (lf 1135011022429913260) (lf 68725718556701)) (node (node (lf 1695889) (lf 140203773386943) (lf 1695889) (lf 1695889)) (node (lf 102816082665643) (lf 10201653272) (lf 102816082665643) (lf 102816082665643)) (lf 117111747289283) (lf 59930430972003)) (node (node (lf 30238650343447) (lf 3244315) (lf 30238650343447) (lf 30238650343447)) (node (lf 3691421747) (lf 119856968712216) (lf 3691421747) (lf 3691421747)) (lf 15906480331) (lf 16175145189)) (node (node (lf 6241361947) (lf 3342663) (lf 6241361947) (lf 6241361947)) (node (lf 3825655833) (lf 123159932829786) (lf 3825655833) (lf 3825655833)) (lf 46734814781461) (lf 132507192090855))) (node (node (node (lf 172037) (lf 206716307046456) (lf 172037) (lf 172037)) (node (lf 15369281699) (lf 3359103) (lf 15369281699) (lf 15369281699)) (lf 69823216705567) (lf 69825364418639)) (node (node (lf 1712273) (lf 1157564759124410608) (lf 1712273) (lf 1712273)) (node (lf 3288703013) (lf 15301927012) (lf 3288703013) (lf 3288703013)) (lf 127007486173379) (lf 1062977070778040484)) (node (node (lf 1253401) (lf 3162407) (lf 1253401) (lf 1253401)) (node (lf 12282388627) (lf 126455917625396) (lf 12282388627) (lf 12282388627)) (lf 14027448523) (lf 1071986469458690250)) (node (node (lf 2214846491) (lf 3473751) (lf 2214846491) (lf 2214846491)) (node (lf 16711622809) (lf 15705342052) (lf 16711622809) (lf 16711622809)) (lf 52232641470535) (lf 9372026984762366017742))) (node (node (node (lf 1122313) (lf 8255135803) (lf 1122313) (lf 1122313)) (node (lf 12282290339) (lf 12080685108) (lf 12282290339) (lf 12282290339)) (lf 4228325425) (lf 6510338129)) (node (node (lf 12013723795) (lf 3449251) (lf 12013723795) (lf 12013723795)) (node (lf 8707709976289488486564) (lf 12080783412) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1663051) (lf 13208337187768711561254)) (node (node (lf 720660063086346376) (lf 3375413) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 103916265447573) (lf 138550679928886) (lf 103916265447573) (lf 103916265447573)) (lf 12396716465226540220432) (lf 139104396091627)) (node (node (lf 14966579355) (lf 3539297) (lf 14966579355) (lf 14966579355)) (node (lf 105015911276699) (lf 139654083887216) (lf 105015911276699) (lf 105015911276699)) (lf 1794139) (lf 13577312605488510795824))) (node (node (node (lf 1679493) (lf 69826438225983) (lf 1679493) (lf 1679493)) (node (lf 15637880999) (lf 15436128358) (lf 15637880999) (lf 15637880999)) (lf 13624713411) (lf 6913040483)) (node (node (lf 99516071190675) (lf 3260687) (lf 99516071190675) (lf 99516071190675)) (node (lf 11745452199) (lf 15436226662) (lf 11745452199) (lf 11745452199)) (lf 981897982156300482) (lf 66527500755045)) (node (node (lf 120407194837147) (lf 3522875) (lf 120407194837147) (lf 120407194837147)) (node (lf 11437260579116744491030) (lf 125358553464916) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 5839151171) (lf 9298240007368016167084)) (node (node (lf 123705863938201) (lf 3285391) (lf 123705863938201) (lf 123705863938201)) (lf 68723570860061) (lf 122060489179290) (lf 141303419314385)))) (node (node (node (node (lf 1204357) (lf 1859763) (lf 1204357) (lf 1204357)) (node (lf 12013854883) (lf 3506553) (lf 12013854883) (lf 12013854883)) (lf 1564735) (lf 53332690034775)) (node (node (lf 1433759) (lf 1153061708313116862) (lf 1433759) (lf 1433759)) (node (lf 129205167038635) (lf 12214919222) (lf 129205167038635) (lf 129205167038635)) (lf 15369609413) (lf 59930430971941)) (node (node (lf 47832446984211) (lf 3522845) (lf 47832446984211) (lf 47832446984211)) (node (lf 3959873587) (lf 15704719384) (lf 3959873587) (lf 3959873587)) (lf 1062963875027697860) (lf 16712081641)) (node (node (lf 4093878293) (lf 3342667) (lf 4093878293) (lf 4093878293)) (node (lf 66524279119897) (lf 131956025983066) (lf 66524279119897) (lf 66524279119897)) (lf 117112149942421) (lf 140203907735783))) (node (node (node (lf 1220741) (lf 141303956185273) (lf 1220741) (lf 1220741)) (node (lf 12148121765) (lf 3473791) (lf 12148121765) (lf 12148121765)) (lf 105015911309471) (lf 140202833862875)) (node (node (lf 3422724115) (lf 1157563659344281824) (lf 3422724115) (lf 3422724115)) (node (lf 7315234853) (lf 1917063) (lf 7315234853) (lf 7315234853)) (lf 13356277897) (lf 1892455)) (node (node (lf 3825410071) (lf 3309863) (lf 3825410071) (lf 3825410071)) (node (lf 33538930286643) (lf 138550545711156) (lf 33538930286643) (lf 33538930286643)) (lf 13893198023) (lf 1071985919098699946)) (node (node (lf 2080595991) (lf 3391835) (lf 2080595991) (lf 2080595991)) (node (lf 94902964506261946789871642) (lf 139653278580836) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 12617996332616565440534) (lf 9372026984762097385646))) (node (node (node (lf 368657) (lf 68726792364093) (lf 368657) (lf 368657)) (node (lf 15503646887) (lf 12483338298) (lf 15503646887) (lf 15503646887)) (lf 1441185969645944864) (lf 53332555735073)) (node (node (lf 7748434236364146507923) (lf 3178761) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 4228259887) (lf 12483436602) (lf 4228259887) (lf 4228259887)) (lf 1486230763086635074) (lf 128108608413863)) (node (node (lf 828750302635262088) (lf 3506485) (lf 828750302635262088) (lf 828750302635262088)) (node (lf 846777897163571348) (lf 119859250413626) (lf 846777897163571348) (lf 846777897163571348)) (lf 132506252353743) (lf 130307900350669)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 855787295844221082) (lf 51133398278171) (lf 141303419363565))) (node (node (node (lf 918828892453732484) (lf 14093884496544365527102) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 15637880997) (lf 16107217008) (lf 15637880997) (lf 15637880997)) (lf 14161600707) (lf 6913024035)) (node (node (lf 117110136283283) (lf 3391763) (lf 117110136283283) (lf 117110136283283)) (node (lf 16040452263) (lf 16107315312) (lf 16040452263) (lf 16040452263)) (lf 5167996997) (lf 132506789404901)) (node (node (lf 102815008776339) (lf 3440961) (lf 102815008776339) (lf 102815008776339)) (node (lf 105015642742935) (lf 136353669906516) (lf 105015642742935) (lf 105015642742935)) (lf 14698586323) (lf 9298240007367613317292)) (node (node (lf 1008894837687255184) (lf 3408241) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 8389107757) (lf 53332555817037) (lf 9445818464107210014896)))) (node (node (node (node (lf 1335431) (lf 16712130791) (lf 1335431) (lf 1335431)) (node (lf 1351717) (lf 3342715) (lf 1351717) (lf 1351717)) (lf 8523341883) (lf 69825498701911)) (node (node (lf 1187857) (lf 141304359002337) (lf 1187857) (lf 1187857)) (node (lf 129205167022243) (lf 14228185172) (lf 129205167022243) (lf 129205167022243)) (lf 1630279) (lf 13134568226422340206628)) (node (node (lf 87421443301523) (lf 3211553) (lf 87421443301523) (lf 87421443301523)) (node (lf 3959840787) (lf 139648178307096) (lf 3959840787) (lf 3959840787)) (lf 6376005711) (lf 131407546245323)) (node (node (lf 10805813403) (lf 3211601) (lf 10805813403) (lf 10805813403)) (node (lf 101717107974297) (lf 125359358771296) (lf 101717107974297) (lf 101717107974297)) (lf 117112082825364) (lf 140203907735727))) (node (node (node (lf 73735) (lf 136905708339384) (lf 73735) (lf 73735)) (node (lf 8412526040113556504708) (lf 1105925) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 140200551833775) (lf 140202699612367)) (node (node (lf 3422773267) (lf 3219847) (lf 3422773267) (lf 3422773267)) (node (lf 12684992683) (lf 16644104312) (lf 12684992683) (lf 12684992683)) (lf 15637979273) (lf 61029942616103)) (node (node (lf 84122774184073) (lf 3244331) (lf 84122774184073) (lf 84122774184073)) (node (lf 29140480991253) (lf 12214517814) (lf 29140480991253) (lf 29140480991253)) (lf 16040714439) (lf 62129722662957)) (node (node (lf 6375858207) (lf 3342685) (lf 6375858207) (lf 6375858207)) (node (lf 94905178115550791936065562) (lf 138553901154406) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 8120967255) (lf 62129856946257))) (node (node (node (lf 368669) (lf 1711436585126035516) (lf 368669) (lf 368669)) (node (lf 127005875364007) (lf 1089622) (lf 127005875364007) (lf 127005875364007)) (lf 4765294659) (lf 141302345375905)) (node (node (lf 46731190509587) (lf 3195149) (lf 46731190509587) (lf 46731190509587)) (node (lf 7449468971) (lf 1187926) (lf 7449468971) (lf 7449468971)) (lf 129206509478091) (lf 9076870068535266394310)) (node (node (lf 50029725442067) (lf 3424567) (lf 50029725442067) (lf 50029725442067)) (node (lf 1499191) (lf 15704997946) (lf 1499191) (lf 1499191)) (lf 16175079633) (lf 139104396091621)) (node (node (lf 6509830175) (lf 3424615) (lf 6509830175) (lf 6509830175)) (lf 1548349) (lf 104576584816600607743361050) (lf 132507192074449))) (node (node (node (lf 385031) (lf 141304358953183) (lf 385031) (lf 385031)) (node (lf 1044936280432230564) (lf 16912523388) (lf 1044936280432230564) (lf 1044936280432230564)) (lf 1613893) (lf 15369789603)) (node (node (lf 117110136348821) (lf 3227925) (lf 117110136348821) (lf 117110136348821)) (node (lf 7583703087) (lf 16912621692) (lf 7583703087) (lf 7583703087)) (lf 6241787981) (lf 136905372803303)) (node (node (lf 837756402579759250) (lf 3457347) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 9076653869361651925142) (lf 15033172054) (lf 9076653869361651925142) (lf 9076653869361651925142)) (lf 14698569875) (lf 62129856897071)) (node (node (lf 3422855203) (lf 3359091) (lf 3422855203) (lf 3422855203)) (lf 103916399665325) (lf 68725718605909) (lf 9445818463007429755056))))) (node (node (node (node (node (lf 155655) (lf 811059) (lf 155655) (lf 155655)) (node (lf 6644129827) (lf 3539315) (lf 6644129827) (lf 6644129827)) (lf 139100905971885) (lf 68725987057741)) (node (node (lf 9961593105864873607174) (lf 140204310388959) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1400875) (lf 1105937) (lf 1400875) (lf 1400875)) (lf 13758931139) (lf 15772442787)) (node (node (lf 7822230220957885309060) (lf 3490073) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 16174686381) (lf 102264782405656) (lf 16174686381) (lf 16174686381)) (lf 100344827939109294114947140) (lf 1908967)) (node (node (lf 2214830107) (lf 3162439) (lf 2214830107) (lf 2214830107)) (node (lf 3825655861) (lf 16643981398) (lf 3825655861) (lf 3825655861)) (lf 5704933397) (lf 13503521126143398363182))) (node (node (node (lf 873787397950718084) (lf 1144050661371723958) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 10773348923200854310916) (lf 3473789) (lf 10773348923200854310916) (lf 10773348923200854310916)) (lf 8523341855) (lf 52232909938719)) (node (node (lf 1187977) (lf 141304224751841) (lf 1187977) (lf 1187977)) (node (lf 3020251173) (lf 15033171975) (lf 3020251173) (lf 3020251173)) (lf 13893165251) (lf 128108474179749)) (node (node (lf 819738705199775878) (lf 3195173) (lf 819738705199775878) (lf 819738705199775878)) (node (lf 12148170899) (lf 119858847760436) (lf 12148170899) (lf 12148170899)) (lf 6375989319) (lf 131407411962027)) (node (node (lf 12684861589) (lf 3359063) (lf 12684861589) (lf 12684861589)) (node (lf 12416622745) (lf 138553498501216) (lf 12416622745) (lf 12416622745)) (lf 6376054855) (lf 140203773485231))) (node (node (node (lf 1237127) (lf 8389615675) (lf 1237127) (lf 1237127)) (node (lf 10846928735012479320070) (lf 10200743941) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 1144019321196232862) (lf 1843297)) (node (node (lf 12013707411) (lf 3326211) (lf 12013707411) (lf 12013707411)) (node (lf 12684992677) (lf 10200743953) (lf 12684992677) (lf 12684992677)) (lf 127556637982856) (lf 13208364209916567371846)) (node (node (lf 101715631349909) (lf 3244337) (lf 101715631349909) (lf 101715631349909)) (node (lf 11363464596172608667668) (lf 15704965174) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 62128917192783) (lf 13429734148748914294828)) (node (node (lf 14966595743) (lf 3408225) (lf 14966595743) (lf 14966595743)) (node (lf 103916399648923) (lf 17047568510) (lf 103916399648923) (lf 103916399648923)) (lf 8120868889) (lf 62129722695729))) (node (node (node (lf 1417361) (lf 16980476092) (lf 1417361) (lf 1417361)) (node (lf 11879637129) (lf 15301640197) (lf 11879637129) (lf 11879637129)) (lf 6644392003) (lf 1153045214564843680)) (node (node (lf 83417800140907063963435012) (lf 3162383) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11879702695) (lf 15301640209) (lf 11879702695) (lf 11879702695)) (lf 129206509461699) (lf 9076870067985174806694)) (node (node (lf 10404368998033204142098) (lf 3359035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 11437260579666835947542) (lf 14227783764) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 5704933443) (lf 139104127590605)) (node (node (lf 88521357631641) (lf 3195245) (lf 88521357631641) (lf 88521357631641)) (lf 33539064504349) (lf 120410684874907) (lf 141303419347153)))) (node (node (node (node (lf 548883) (lf 2023635) (lf 548883) (lf 548883)) (node (lf 12013838499) (lf 3424633) (lf 12013838499) (lf 12013838499)) (lf 1135011022429913244) (lf 105180088500219139439820828)) (node (node (lf 1302663) (lf 1153061708850118878) (lf 1302663) (lf 1302663)) (node (lf 129204361732267) (lf 12080021511) (lf 129204361732267) (lf 129204361732267)) (lf 125907840311491) (lf 57731139264549)) (node (node (lf 47830836387863) (lf 3277083) (lf 47830836387863) (lf 47830836387863)) (node (lf 3959857203) (lf 123155503644696) (lf 3959857203) (lf 3959857203)) (lf 14027432133) (lf 16712016101)) (node (node (lf 2214830101) (lf 3162443) (lf 2214830101) (lf 2214830101)) (node (lf 8120639543) (lf 125358956118106) (lf 8120639543) (lf 8120639543)) (lf 6241820741) (lf 140203907735787))) (node (node (node (lf 303109) (lf 141303956300009) (lf 303109) (lf 303109)) (node (lf 99517413499043) (lf 3383707) (lf 99517413499043) (lf 99517413499043)) (lf 69823216672815) (lf 69825364418591)) (node (node (lf 1204243) (lf 1157564759124410592) (lf 1204243) (lf 1204243)) (node (lf 4094042157) (lf 15435874311) (lf 4094042157) (lf 4094042157)) (lf 1035941177349128326) (lf 1044961022799544484)) (node (node (lf 18143619768341) (lf 3211559) (lf 18143619768341) (lf 18143619768341)) (node (lf 12550824099) (lf 15704948788) (lf 12550824099) (lf 12550824099)) (lf 14027448519) (lf 1071986469458690218)) (node (node (lf 2214846487) (lf 3490135) (lf 2214846487) (lf 2214846487)) (node (lf 1116994424628740248) (lf 131956697071716) (lf 1116994424628740248) (lf 1116994424628740248)) (lf 52232641470487) (lf 9372026984762366017710))) (node (node (node (lf 1188959098322862084) (lf 13946306041455445753914) (lf 1188959098322862084) (lf 1188959098322862084)) (node (lf 15503515811) (lf 12214255621) (lf 15503515811) (lf 15503515811)) (lf 4228325409) (lf 6510338081)) (node (node (lf 14161207443) (lf 3482023) (lf 14161207443) (lf 14161207443)) (node (lf 1433647) (lf 12214255633) (lf 1433647) (lf 1433647)) (lf 50033081294923) (lf 13208364209916567142438)) (node (node (lf 828750302635278484) (lf 3391797) (lf 828750302635278484) (lf 828750302635278484)) (node (lf 101716973625493) (lf 139650191573046) (lf 101716973625493) (lf 101716973625493)) (lf 14027448525) (lf 132507057873101)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (node (lf 105015911211163) (lf 138555109113976) (lf 105015911211163) (lf 105015911211163)) (lf 52233044189267) (lf 13577312605488242360368))) (node (node (node (lf 1417373) (lf 1720444884832075870) (lf 1417373) (lf 1417373)) (node (lf 12416589989) (lf 1916933) (lf 12416589989) (lf 12416589989)) (lf 14161584323) (lf 6778806339)) (node (node (lf 117108257235091) (lf 3293455) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226795) (lf 1916945) (lf 12819226795) (lf 12819226795)) (lf 1053955576194228418) (lf 66528037642343)) (node (node (lf 102814874558611) (lf 3350935) (lf 102814874558611) (lf 102814874558611)) (node (lf 105015777091751) (lf 126458065109076) (lf 105015777091751) (lf 105015777091751)) (lf 5839151123) (lf 8855504637150434525356)) (node (node (lf 725166411895472272) (lf 3309935) (lf 725166411895472272) (lf 725166411895472272)) (lf 4094074925) (lf 120410617757850) (lf 141303419314353)))) (node (node (node (node (lf 1335429) (lf 1728691) (lf 1335429) (lf 1335429)) (node (lf 15235080355) (lf 3539321) (lf 15235080355) (lf 15235080355)) (lf 4228341815) (lf 53332690034767)) (node (node (lf 1695903) (lf 1148553160883421374) (lf 1695903) (lf 1695903)) (node (lf 102816082649251) (lf 12482723847) (lf 102816082649251) (lf 102816082649251)) (lf 15369674949) (lf 57731139018789)) (node (node (lf 47832447049751) (lf 3408159) (lf 47832447049751) (lf 47832447049751)) (node (lf 3691405347) (lf 131951596797976) (lf 3691405347) (lf 3691405347)) (lf 1695823) (lf 16712081641)) (node (node (lf 6241361941) (lf 3391821) (lf 6241361941) (lf 6241361941)) (node (lf 8120639513) (lf 136354072559706) (lf 8120639513) (lf 8120639513)) (lf 14295908548) (lf 132507192058063))) (node (node (node (lf 1351813) (lf 140754200477928) (lf 1351813) (lf 1351813)) (node (lf 15369347237) (lf 3506559) (lf 15369347237) (lf 15369347237)) (lf 140200551866551) (lf 123710025195679)) (node (node (lf 5570207763) (lf 3162371) (lf 5570207763) (lf 5570207763)) (node (lf 7315365933) (lf 16107044871) (lf 7315365933) (lf 7315365933)) (lf 14027382921) (lf 61029942616163)) (node (node (lf 2214797333) (lf 3326247) (lf 2214797333) (lf 2214797333)) (node (lf 31339638579237) (lf 139650057355316) (lf 31339638579237) (lf 31339638579237)) (lf 14966972619) (lf 1941613)) (node (node (lf 4228112411) (lf 3490139) (lf 4228112411) (lf 4228112411)) (node (lf 94905178124558541550665770) (lf 15705358438) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 6510272597) (lf 9372022478413690945710))) (node (node (node (lf 630801) (lf 1711436586065690716) (lf 630801) (lf 630801)) (node (lf 100617059360931) (lf 14227767301) (lf 100617059360931) (lf 100617059360931)) (lf 1441185969377509408) (lf 12986944728738600452128)) (node (node (lf 1220629) (lf 3211529) (lf 1220629) (lf 1220629)) (node (lf 7449485359) (lf 14227767313) (lf 7449485359) (lf 7449485359)) (lf 1486237360290627659) (lf 131407143526599)) (node (node (lf 1269787) (lf 3522869) (lf 1269787) (lf 1269787)) (node (lf 828761849185206420) (lf 123157785346106) (lf 828761849185206420) (lf 828761849185206420)) (lf 15101206733) (lf 130307900350637)) (node (node (lf 1318945) (lf 3539301) (lf 1318945) (lf 1318945)) (lf 855787295844155546) (lf 52232909905947) (lf 132507192107217))) (node (node (node (lf 253969) (lf 1720444884026638398) (lf 253969) (lf 253969)) (node (lf 12416589961) (lf 16643981317) (lf 12416589961) (lf 12416589961)) (lf 15235342531) (lf 15504023779)) (node (node (lf 99516339658901) (lf 3490067) (lf 99516339658901) (lf 99516339658901)) (node (lf 16040583343) (lf 16643981329) (lf 16040583343) (lf 16040583343)) (lf 6241755211) (lf 136904835916005)) (node (node (lf 120407194820755) (lf 3522881) (lf 120407194820755) (lf 120407194820755)) (node (lf 135802505322663) (lf 138552693194836) (lf 135802505322663) (lf 135802505322663)) (lf 14295916739) (lf 1957999)) (node (node (lf 1335331) (lf 3441009) (lf 1335331) (lf 1335331)) (lf 8389107741) (lf 68725987057755) (lf 8892402629997261095088)))) (node (node (node (node (lf 1597575) (lf 16712130743) (lf 1597575) (lf 1597575)) (node (lf 55528357404707) (lf 3375485) (lf 55528357404707) (lf 55528357404707)) (lf 4228309039) (lf 69825498701903)) (node (node (lf 139273) (lf 141304358969585) (lf 139273) (lf 139273)) (node (lf 837765199746654370) (lf 704519) (lf 837765199746654370) (lf 837765199746654370)) (lf 56630687883331) (lf 13134550210374361710628)) (node (node (lf 100615582834835) (lf 3244321) (lf 100615582834835) (lf 100615582834835)) (node (lf 92484965266054652776169490) (lf 100067638165556) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 7449747535) (lf 131407546245291)) (node (node (lf 10537361557) (lf 3342673) (lf 10537361557) (lf 10537361557)) (node (lf 136901614297269) (lf 126458870415456) (lf 136901614297269) (lf 136901614297269)) (lf 14295793812) (lf 140203773485287))) (node (node (node (lf 188423) (lf 1153058410315186360) (lf 188423) (lf 188423)) (node (lf 1368103) (lf 1089543) (lf 1368103) (lf 1368103)) (lf 140200551833759) (lf 140202699612319)) (node (node (lf 5570256915) (lf 3227907) (lf 5570256915) (lf 5570256915)) (node (lf 15906218155) (lf 16912449543) (lf 15906218155) (lf 15906218155)) (lf 15638077577) (lf 57731273252903)) (node (node (lf 101715094462613) (lf 3260715) (lf 101715094462613) (lf 101715094462613)) (node (lf 11363464596172608782372) (lf 119858981978166) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 16040845519) (lf 68727060930637)) (node (node (lf 86441664369572614550798358) (lf 3162463) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 94905178124557991190806554) (lf 139653412798566) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 6510272537) (lf 62129856946225))) (node (node (node (lf 630813) (lf 141304224653501) (lf 630813) (lf 630813)) (node (lf 8486322024707295297670) (lf 14630469637) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 5033730115) (lf 140752589668560)) (node (node (lf 46732801122323) (lf 3244301) (lf 46732801122323) (lf 46732801122323)) (node (lf 4228243495) (lf 14630469649) (lf 4228243495) (lf 4228243495)) (lf 120410282221763) (lf 9076870068535266394278)) (node (node (lf 50031738724379) (lf 3473719) (lf 50031738724379) (lf 50031738724379)) (node (lf 34638441930775) (lf 131953878499386) (lf 34638441930775) (lf 34638441930775)) (lf 8855446076609906966672) (lf 132507057823949)) (node (node (lf 2214830105) (lf 3457383) (lf 2214830105) (lf 2214830105)) (lf 4094124085) (lf 104576584825607806998102042) (lf 141303419363537))) (node (node (node (lf 647175) (lf 141304358953151) (lf 647175) (lf 647175)) (node (lf 1044931881714614408) (lf 17046683653) (lf 1044931881714614408) (lf 1044931881714614408)) (lf 55530505150531) (lf 15772475619)) (node (node (lf 6641530511650192507012) (lf 3277077) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7583703085) (lf 17046683665) (lf 7583703085) (lf 7583703085)) (lf 7315529805) (lf 16175145191)) (node (node (lf 981871590655615122) (lf 3178821) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 9076626847213796245654) (lf 15301640278) (lf 9076626847213796245654) (lf 9076626847213796245654)) (lf 981901281160872082) (lf 69826572574799)) (node (node (lf 6644080675) (lf 3391859) (lf 6644080675) (lf 6644080675)) (lf 103916399665309) (lf 51133398294557) (lf 1007715))))) (node (node (node (node (node (lf 286727) (lf 679987) (lf 286727) (lf 286727)) (node (lf 87650737709102135901454371) (lf 3252619) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 139100905971869) (lf 68725987057693)) (node (node (lf 1302673) (lf 140204310388927) (lf 1302673) (lf 1302673)) (node (lf 1342097980676988962) (lf 1187975) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 14295802051) (lf 8634112179769926238370)) (node (node (lf 1237015) (lf 3162395) (lf 1237015) (lf 1237015)) (node (lf 1080961229026328720) (lf 116558433779736) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 14027432139) (lf 136905372803301)) (node (node (lf 1946378261) (lf 3211591) (lf 1946378261) (lf 1946378261)) (node (lf 31339772813337) (lf 16912449622) (lf 31339772813337) (lf 31339772813337)) (lf 51132995625029) (lf 13503584177088541343790))) (node (node (node (lf 1089541) (lf 2039929) (lf 1089541) (lf 1089541)) (node (lf 11611185315) (lf 3506557) (lf 11611185315) (lf 11611185315)) (lf 69823216705591) (lf 69825364451407)) (node (node (lf 1319057) (lf 141304224686305) (lf 1319057) (lf 1319057)) (node (lf 4094009387) (lf 15033491552) (lf 4094009387) (lf 4094009387)) (lf 15503777987) (lf 130307497435301)) (node (node (lf 819742003801809030) (lf 3227941) (lf 819742003801809030) (lf 819742003801809030)) (node (lf 12550856883) (lf 123157382692916) (lf 12550856883) (lf 12550856883)) (lf 7449862223) (lf 131407411765419)) (node (node (lf 846764701413228692) (lf 3408215) (lf 846764701413228692) (lf 846764701413228692)) (node (lf 16711622837) (lf 139653010145376) (lf 16711622837) (lf 16711622837)) (lf 6376054807) (lf 140203773452495))) (node (node (node (lf 1368199) (lf 8523833435) (lf 1368199) (lf 1368199)) (node (lf 10847144907794593103878) (lf 10201636888) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 1144019320927797406) (lf 6510338141)) (node (node (lf 14161191059) (lf 3350935) (lf 14161191059) (lf 14161191059)) (node (lf 15906218149) (lf 10201735192) (lf 15906218149) (lf 15906218149)) (lf 127557309087880) (lf 13208364209916567371814)) (node (node (lf 101715094446217) (lf 3309873) (lf 101715094446217) (lf 101715094446217)) (node (lf 103915996995733) (lf 131953610063926) (lf 103915996995733) (lf 103915996995733)) (lf 62128917192781) (lf 13429788193594314162220)) (node (node (lf 10671579287) (lf 3490145) (lf 10671579287) (lf 10671579287)) (node (lf 103916399583387) (lf 136355548954736) (lf 103916399583387) (lf 103916399583387)) (lf 8120967193) (lf 13577312605488510992464))) (node (node (node (lf 1679505) (lf 140754468831420) (lf 1679505) (lf 1679505)) (node (lf 15637815463) (lf 15301910628) (lf 15637815463) (lf 15637815463)) (lf 97322144410151951708749891) (lf 140752589553824)) (node (node (lf 83418980732527781374738436) (lf 3211535) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12819243183) (lf 15302008932) (lf 12819243183) (lf 12819243183)) (lf 129207314800843) (lf 1908841)) (node (node (lf 87421711769747) (lf 3391803) (lf 87421711769747) (lf 87421711769747)) (node (lf 11437233557518980268054) (lf 119860995244116) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 5704933395) (lf 139104127590573)) (node (node (lf 123705863954589) (lf 3309933) (lf 123705863954589) (lf 123705863954589)) (lf 68723570860085) (lf 122060489244874) (lf 141303419347121)))) (node (node (node (node (lf 548899) (lf 2023603) (lf 548899) (lf 548899)) (node (lf 15235063971) (lf 3449251) (lf 15235063971) (lf 15235063971)) (lf 1135011022429847708) (lf 105181121531399715726917660)) (node (node (lf 1433735) (lf 1153061708850118846) (lf 1433735) (lf 1433735)) (node (lf 102815948431523) (lf 12080701492) (lf 102815948431523) (lf 102815948431523)) (lf 125908377182403) (lf 59930162520101)) (node (node (lf 47832447000599) (lf 3293467) (lf 47832447000599) (lf 47832447000599)) (node (lf 3557187619) (lf 125354526933016) (lf 3557187619) (lf 3557187619)) (lf 15906513101) (lf 16712016101)) (node (node (lf 4093911069) (lf 3195211) (lf 4093911069) (lf 4093911069)) (node (lf 3825639449) (lf 126458467762266) (lf 3825639449) (lf 3825639449)) (lf 6241820693) (lf 132507192090831))) (node (node (node (lf 565253) (lf 141303956299961) (lf 565253) (lf 565253)) (node (lf 125905692565667) (lf 3408255) (lf 125905692565667) (lf 125905692565667)) (lf 69823216672799) (lf 105784551419033653416149022)) (node (node (lf 1543675923) (lf 1157564759124345056) (lf 1543675923) (lf 1543675923)) (node (lf 7315267629) (lf 15436144742) (lf 7315267629) (lf 7315267629)) (lf 14027382981) (lf 1062975421309026468)) (node (node (lf 1677910037) (lf 3227943) (lf 1677910037) (lf 1677910037)) (node (lf 12550824083) (lf 131953475846196) (lf 12550824083) (lf 12550824083)) (lf 14966989007) (lf 1071986469458493610)) (node (node (lf 4228128799) (lf 3211609) (lf 4228128799) (lf 4228128799)) (node (lf 1531963) (lf 136354743648356) (lf 1531963) (lf 1531963)) (lf 47834326425623) (lf 8855513644349823500462))) (node (node (node (lf 1253513) (lf 2072701) (lf 1253513) (lf 1253513)) (node (lf 12282355879) (lf 12214902838) (lf 12282355879) (lf 12282355879)) (lf 1441185969646010416) (lf 53332689952801)) (node (node (lf 12013756563) (lf 3547567) (lf 12013756563) (lf 12013756563)) (node (lf 3288719403) (lf 12215001142) (lf 3288719403) (lf 3288719403)) (lf 50032947060803) (lf 13208364209366475784230)) (node (node (lf 828746454143238280) (lf 3424565) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 103915996881045) (lf 116560715481146) (lf 103915996881045) (lf 103915996881045)) (lf 15101206735) (lf 132507057873069)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (node (lf 102816351084699) (lf 139654620758136) (lf 102816351084699) (lf 102816351084699)) (lf 52233044189259) (lf 13577312604388730732592))) (node (node (node (lf 1679517) (lf 1720444884832075838) (lf 1679517) (lf 1679517)) (node (lf 15637815461) (lf 1917061) (lf 15637815461) (lf 15637815461)) (lf 15235326147) (lf 6778806307)) (node (node (lf 99516339626131) (lf 3326223) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452267) (lf 1917073) (lf 16040452267) (lf 16040452267)) (lf 1053962173398212802) (lf 66528037642341)) (node (node (lf 120407060603027) (lf 3375425) (lf 120407060603027) (lf 120407060603027)) (node (lf 105015777091735) (lf 15705210964) (lf 105015777091735) (lf 105015777091735)) (lf 6107586627) (lf 9298240007368015970476)) (node (node (lf 1008894837821505680) (lf 3342703) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 4094074909) (lf 999919527894007962) (lf 141303419117745)))) (node (node (node (node (lf 1597573) (lf 135255098540210) (lf 1597573) (lf 1597573)) (node (lf 15235113123) (lf 3187075) (lf 15235113123) (lf 15235113123)) (lf 4228341807) (lf 69825498701915)) (node (node (lf 1695919) (lf 141304359002361) (lf 1695919) (lf 1695919)) (node (lf 129204361715875) (lf 12483354682) (lf 129204361715875) (lf 129204361715875)) (lf 125908377247941) (lf 59930162274341)) (node (node (lf 84022336846697872777953286) (lf 3490079) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 3691405331) (lf 136349643374616) (lf 3691405331) (lf 3691405331)) (lf 5436465227) (lf 1974505)) (node (node (lf 6241624093) (lf 3490127) (lf 6241624093) (lf 6241624093)) (node (lf 11511308765289750364184) (lf 138553095848026) (lf 11511308765289750364184) (lf 11511308765289750364184)) (lf 14295908500) (lf 132507192058031))) (node (node (node (lf 1613957) (lf 1153058410315186360) (lf 1613957) (lf 1613957)) (node (lf 15369412773) (lf 3539327) (lf 15369412773) (lf 15369412773)) (lf 140200551866543) (lf 140202833862863)) (node (node (lf 1812127763) (lf 3187075) (lf 1812127763) (lf 1812127763)) (node (lf 11879686315) (lf 16107233392) (lf 11879686315) (lf 11879686315)) (lf 15638077637) (lf 57731273482279)) (node (node (lf 3825410069) (lf 3162411) (lf 3825410069) (lf 3825410069)) (node (lf 33538661834789) (lf 102266795671606) (lf 33538661834789) (lf 33538661834789)) (lf 16040714443) (lf 68727060930661)) (node (node (lf 6375596059) (lf 3195229) (lf 6375596059) (lf 6375596059)) (node (lf 94905178124558541550665754) (lf 131956831289446) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 8120885333) (lf 1974385))) (node (node (node (lf 237573) (lf 1711436586065690684) (lf 237573) (lf 237573)) (node (lf 127005338427555) (lf 14228168788) (lf 127005338427555) (lf 127005338427555)) (lf 1441184869865881632) (lf 141302345490641)) (node (node (lf 29138736029715) (lf 3227913) (lf 29138736029715) (lf 29138736029715)) (node (lf 3154468903) (lf 14228267092) (lf 3154468903) (lf 3154468903)) (lf 113813212455107) (lf 131407143297191)) (node (node (lf 50029859676187) (lf 3359031) (lf 50029859676187) (lf 50029859676187)) (node (lf 846776247694688404) (lf 125356808634426) (lf 846776247694688404) (lf 846776247694688404)) (lf 16174948557) (lf 139104127639757)) (node (node (lf 2214846493) (lf 3359079) (lf 2214846493) (lf 2214846493)) (lf 846779546229620890) (lf 104576584825608357357961290) (lf 132507192107185))) (node (node (node (lf 385041) (lf 14093884496544365527102) (lf 385041) (lf 385041)) (node (lf 15637881009) (lf 16644087928) (lf 15637881009) (lf 15637881009)) (lf 14161633475) (lf 15772459235)) (node (node (lf 117108525703317) (lf 3522835) (lf 117108525703317) (lf 117108525703317)) (node (lf 8781505959783715651750) (lf 16644186232) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7315497035) (lf 15638257893)) (node (node (lf 120409073901723) (lf 3547567) (lf 120409073901723) (lf 120409073901723)) (node (lf 7010591510958326464662) (lf 139652204838996) (lf 7010591510958326464662) (lf 7010591510958326464662)) (lf 14295916691) (lf 69826572574823)) (node (node (lf 2617548835) (lf 3457393) (lf 2617548835) (lf 2617548835)) (lf 68723570810925) (lf 53332555816989) (lf 9445818464107209818288)))) (node (node (node (node (lf 1335443) (lf 17114783975) (lf 1335443) (lf 1335443)) (node (lf 55528894275619) (lf 3391869) (lf 55528894275619) (lf 55528894275619)) (lf 4228309023) (lf 69825498701855)) (node (node (lf 270353) (lf 141304358969569) (lf 270353) (lf 270353)) (node (lf 1053937981860438178) (lf 1106006) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 56630687948871) (lf 13134568224772871192612)) (node (node (lf 100615985504407) (lf 3277089) (lf 100615985504407) (lf 100615985504407)) (node (lf 12282405043) (lf 102266661453876) (lf 12282405043) (lf 12282405043)) (lf 5302214727) (lf 130307900334251)) (node (node (lf 12684861595) (lf 3375445) (lf 12684861595) (lf 12684861595)) (node (lf 12416639129) (lf 15705309280) (lf 12416639129) (lf 12416639129)) (lf 6376054867) (lf 131407411994831))) (node (node (node (lf 319495) (lf 140754200363192) (lf 319495) (lf 319495)) (node (lf 56628003266595) (lf 1187845) (lf 56628003266595) (lf 56628003266595)) (lf 860289795624386718) (lf 1008928926708908190)) (node (node (lf 82814444134824463330082835) (lf 3260675) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879686309) (lf 16912539772) (lf 11879686309) (lf 11879686309)) (lf 127557309087940) (lf 61029808365639)) (node (node (lf 101715631349911) (lf 3309867) (lf 101715631349911) (lf 101715631349911)) (node (lf 11363464596172608782356) (lf 123157516910646) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 8781650092566125297862) (lf 68727060930605)) (node (node (lf 10805829787) (lf 3318163) (lf 10805829787) (lf 10805829787)) (node (lf 105016045559979) (lf 16108044400) (lf 105016045559979) (lf 105016045559979)) (lf 8120885273) (lf 62129856913457))) (node (node (node (lf 630829) (lf 17181941996) (lf 630829) (lf 630829)) (node (lf 12416508069) (lf 14630821978) (lf 12416508069) (lf 12416508069)) (lf 5570601027) (lf 123709957996704)) (node (node (lf 29139004497941) (lf 3260685) (lf 29139004497941) (lf 29139004497941)) (node (lf 7449468967) (lf 14630920282) (lf 7449468967) (lf 7449468967)) (lf 129206375243971) (lf 8781695141208057757862)) (node (node (lf 50031738740763) (lf 3506487) (lf 50031738740763) (lf 50031738740763)) (node (lf 34638307581975) (lf 136351925076026) (lf 34638307581975) (lf 34638307581975)) (lf 1728595) (lf 132507057823917)) (node (node (lf 6509830173) (lf 3506535) (lf 6509830173) (lf 6509830173)) (lf 4094124077) (lf 122610245066955) (lf 141303419363505))) (node (node (node (lf 385055) (lf 141304358887647) (lf 385055) (lf 385055)) (node (lf 1044936279761125512) (lf 17046741118) (lf 1044936279761125512) (lf 1044936279761125512)) (lf 55531042021443) (lf 15504007363)) (node (node (lf 7822122132367603810436) (lf 3211543) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 11216124826914795126800) (lf 17046839422) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 6241755205) (lf 16175145191)) (node (node (lf 981886983818403986) (lf 3195205) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 9076653869361651826838) (lf 15435874390) (lf 9076653869361651826838) (lf 9076653869361651826838)) (lf 1744981) (lf 69826572574767)) (node (node (lf 2886000675) (lf 3424627) (lf 2886000675) (lf 2886000675)) (lf 139100906021045) (lf 68725718605901) (lf 1007699))))) (node (node (node (node (node (lf 548871) (lf 1666398938913718322) (lf 548871) (lf 548871)) (node (lf 11208532131) (lf 3375481) (lf 11208532131) (lf 11208532131)) (lf 851282596235411612) (lf 68725718556749)) (node (node (lf 1433745) (lf 140204310257855) (lf 1433745) (lf 1433745)) (node (lf 1342104577880981547) (lf 10200743943) (lf 1342104577880981547) (lf 1342104577880981547)) (lf 15369543875) (lf 1876069)) (node (node (lf 47830433718291) (lf 3195163) (lf 47830433718291) (lf 47830433718291)) (node (lf 1466419) (lf 10201251864) (lf 1466419) (lf 1466419)) (lf 13758980293) (lf 16175145189)) (node (node (lf 4093878299) (lf 3227975) (lf 4093878299) (lf 4093878299)) (node (lf 66524279136309) (lf 17046683734) (lf 66524279136309) (lf 66524279136309)) (lf 51132995624981) (lf 13503584176538181550126))) (node (node (node (lf 73733) (lf 8121032761) (lf 73733) (lf 73733)) (node (lf 12148056227) (lf 3539325) (lf 12148056227) (lf 12148056227)) (lf 69823216705583) (lf 69825364451359)) (node (node (lf 1450129) (lf 141303956250849) (lf 1450129) (lf 1450129)) (node (lf 7315234859) (lf 15301640199) (lf 7315234859) (lf 7315234859)) (lf 15503843527) (lf 1062977070778040516)) (node (node (lf 819742003734659206) (lf 3309861) (lf 819742003734659206) (lf 819742003734659206)) (node (lf 12282388643) (lf 125356405981236) (lf 12282388643) (lf 12282388643)) (lf 100949364644900102929465414) (lf 129207851638955)) (node (node (lf 1302559) (lf 3424599) (lf 1302559) (lf 1302559)) (node (lf 136901614280857) (lf 126459138850916) (lf 136901614280857) (lf 136901614280857)) (lf 5839052823) (lf 140203773452463))) (node (node (node (lf 1630343) (lf 8523833403) (lf 1630343) (lf 1630343)) (node (lf 11745419427) (lf 12080021509) (lf 11745419427) (lf 11745419427)) (lf 4228358193) (lf 53332690051153)) (node (node (lf 10403111059) (lf 3416479) (lf 10403111059) (lf 10403111059)) (node (lf 15906349229) (lf 12080021521) (lf 15906349229) (lf 15906349229)) (lf 127557309071496) (lf 108202919607636519910162470)) (node (node (lf 6789122479188201341064) (lf 3162419) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 103916265447589) (lf 136351656640566) (lf 103916265447589) (lf 103916265447589)) (lf 12396644407632502292496) (lf 132507057873125)) (node (node (lf 12819095707) (lf 3514795) (lf 12819095707) (lf 12819095707)) (node (lf 105015911276715) (lf 138554572243056) (lf 105015911276715) (lf 105015911276715)) (lf 1549304248956256280) (lf 13577312605488510992432))) (node (node (node (lf 1417349) (lf 2089087) (lf 1417349) (lf 1417349)) (node (lf 12416508041) (lf 15435874309) (lf 12416508041) (lf 12416508041)) (lf 13356277955) (lf 1859683)) (node (node (lf 86321931657363) (lf 3244303) (lf 86321931657363) (lf 86321931657363)) (node (lf 16040468655) (lf 15435874321) (lf 16040468655) (lf 16040468655)) (lf 129207314768067) (lf 62129454243941)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 11437260579666835849238) (lf 123159530176596) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 6107619411) (lf 9298240007368016167116)) (node (node (lf 123705863954585) (lf 3342701) (lf 123705863954585) (lf 123705863954585)) (lf 68723570860077) (lf 122060489244826) (lf 132507057660081)))) (node (node (node (node (lf 9518817198302440767492) (lf 1859795) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 11476983971) (lf 3473785) (lf 11476983971) (lf 11476983971)) (lf 1135011022027194524) (lf 1826911)) (node (node (lf 1695879) (lf 1153061708849987774) (lf 1695879) (lf 1695879)) (node (lf 129204227498147) (lf 12214255623) (lf 129204227498147) (lf 129204227498147)) (lf 14295867589) (lf 55531981545509)) (node (node (lf 30238650327059) (lf 3440925) (lf 30238650327059) (lf 30238650327059)) (node (lf 3557187603) (lf 126454038577176) (lf 3557187603) (lf 3557187603)) (lf 15906480325) (lf 1908965)) (node (node (lf 6241394717) (lf 3244363) (lf 6241394717) (lf 6241394717)) (node (lf 8120639541) (lf 15705260122) (lf 8120639541) (lf 8120639541)) (lf 12544200348022960848916) (lf 132507192090799))) (node (node (node (lf 1122437) (lf 136905775456441) (lf 1122437) (lf 1122437)) (node (lf 125906229436579) (lf 3441023) (lf 125906229436579) (lf 125906229436579)) (lf 105015911309487) (lf 123710025195727)) (node (node (lf 1812111379) (lf 1157564758855909600) (lf 1812111379) (lf 1812111379)) (node (lf 4094009381) (lf 1916935) (lf 4094009381) (lf 4094009381)) (lf 15637995717) (lf 1062977070777794724)) (node (node (lf 2214797335) (lf 3260711) (lf 2214797335) (lf 2214797335)) (node (lf 1482805) (lf 136351522422836) (lf 1482805) (lf 1482805)) (lf 16040730831) (lf 1062978719843958954)) (node (node (lf 6375612447) (lf 3359067) (lf 6375612447) (lf 6375612447)) (node (lf 34638576115739) (lf 138553766936676) (lf 34638576115739) (lf 34638576115739)) (lf 52232641372183) (lf 9372026984762365821102))) (node (node (node (lf 237585) (lf 68727731888189) (lf 237585) (lf 237585)) (node (lf 15503581351) (lf 12482723845) (lf 15503581351) (lf 15503581351)) (lf 1441185969646010400) (lf 6510321697)) (node (node (lf 14161240211) (lf 3383707) (lf 14161240211) (lf 14161240211)) (node (lf 3288719399) (lf 12482723857) (lf 3288719399) (lf 3288719399)) (lf 50033081278531) (lf 128108608643271)) (node (node (lf 828750302635278472) (lf 3473717) (lf 828750302635278472) (lf 828750302635278472)) (node (lf 846777897163571364) (lf 12482953274) (lf 846777897163571364) (lf 846777897163571364)) (lf 16174948559) (lf 139104127639781)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (node (lf 855787295844221098) (lf 139654889193596) (lf 855787295844221098) (lf 855787295844221098)) (lf 52233044189211) (lf 132507192107241))) (node (node (node (lf 1679533) (lf 1720444884831944766) (lf 1679533) (lf 1679533)) (node (lf 12416491657) (lf 16107044869) (lf 12416491657) (lf 12416491657)) (lf 13624729795) (lf 6913024067)) (node (node (lf 117108525670547) (lf 3358995) (lf 117108525670547) (lf 117108525670547)) (node (lf 12819226791) (lf 16107044881) (lf 12819226791) (lf 12819226791)) (lf 1679437) (lf 1621357445551800420)) (node (node (lf 120409073885339) (lf 3408193) (lf 120409073885339) (lf 120409073885339)) (node (lf 105015642841239) (lf 131955623329876) (lf 105015642841239) (lf 105015642841239)) (lf 6107586579) (lf 9298226494919463764140)) (node (node (lf 1008894837821472912) (lf 3375473) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 8389107765) (lf 53332555817045) (lf 9445818464107210014928)))) (node (node (node (node (lf 1204359) (lf 17114800375) (lf 1204359) (lf 1204359)) (node (lf 8338730055520019054755) (lf 3219847) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 4228341791) (lf 53332690034719)) (node (node (lf 927837191354318982) (lf 141304359002353) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 129205167055019) (lf 14227767303) (lf 129205167055019) (lf 129205167055019)) (lf 8412670172895966150788) (lf 13134568226422340206660)) (node (node (lf 84023517438318590189256710) (lf 3178785) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 3959840803) (lf 138548666662936) (lf 3959840803) (lf 3959840803)) (lf 5436465223) (lf 2040041)) (node (node (lf 85837127663781805736280084) (lf 3178833) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12416639157) (lf 139652607492186) (lf 12416639157) (lf 12416639157)) (lf 117112082825364) (lf 140203907735759))) (node (node (node (lf 1105927) (lf 140754200477880) (lf 1105927) (lf 1105927)) (node (lf 125906229502117) (lf 57349) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 140202833862815)) (node (node (lf 5570224147) (lf 3195139) (lf 5570224147) (lf 5570224147)) (node (lf 11611234469) (lf 16643981319) (lf 11611234469) (lf 11611234469)) (lf 14027366537) (lf 61029942616135)) (node (node (lf 84626873552489231146975240) (lf 3195179) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 33538661834773) (lf 116560447045686) (lf 33538661834773) (lf 33538661834773)) (lf 14966972615) (lf 62129722662989)) (node (node (lf 6375596055) (lf 3277149) (lf 6375596055) (lf 6375596055)) (node (lf 94905178124558541550600218) (lf 136354877866086) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 5839167513) (lf 62129856946281))) (node (node (node (lf 368645) (lf 1711436586065559612) (lf 368645) (lf 368645)) (node (lf 127005875298467) (lf 704517) (lf 127005875298467) (lf 127005875298467)) (lf 1597507) (lf 141302345490593)) (node (node (lf 29139004465171) (lf 3178765) (lf 29139004465171) (lf 29139004465171)) (node (lf 4228243499) (lf 704529) (lf 4228243499) (lf 4228243499)) (lf 120410416455883) (lf 135805189808295)) (node (node (lf 32437539397651) (lf 3408183) (lf 32437539397651) (lf 32437539397651)) (node (lf 846777897163456660) (lf 126456320278586) (lf 846777897163456660) (lf 846777897163456660)) (lf 132506252353741) (lf 139104127639725)) (node (node (lf 2214846489) (lf 3408231) (lf 2214846489) (lf 2214846489)) (lf 855786745484361882) (lf 104576584825608357357961242) (lf 141303419363561))) (node (node (node (lf 647185) (lf 141304358953199) (lf 647185) (lf 647185)) (node (lf 828759099600830600) (lf 16912449541) (lf 828759099600830600) (lf 828759099600830600)) (lf 8338874188302428700867) (lf 15369789635)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 1450033) (lf 16912449553) (lf 1450033) (lf 1450033)) (lf 5436448837) (lf 15638257893)) (node (node (lf 120409073868947) (lf 3391811) (lf 120409073868947) (lf 120409073868947)) (node (lf 9076653869361651925158) (lf 14630469718) (lf 9076653869361651925158) (lf 9076653869361651925158)) (lf 14698569923) (lf 62129856897103)) (node (node (lf 2885984291) (lf 3482023) (lf 2885984291) (lf 2885984291)) (lf 68723570810909) (lf 51133398294605) (lf 9445818464106941382832)))) (node (node (node (node (lf 1597587) (lf 17114783927) (lf 1597587) (lf 1597587)) (node (lf 55528894341157) (lf 3416479) (lf 55528894341157) (lf 55528894341157)) (lf 8523341879) (lf 52232909938767)) (node (node (lf 401425) (lf 141304358904033) (lf 401425) (lf 401425)) (node (lf 1053944579064430763) (lf 14630469639) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12027664488512300269574) (lf 13134568226422339960868)) (node (node (lf 100615985488019) (lf 3424547) (lf 100615985488019) (lf 100615985488019)) (node (lf 12550840499) (lf 116560312827956) (lf 12550840499) (lf 12550840499)) (lf 6375989323) (lf 130307900137643)) (node (node (lf 10805813397) (lf 3391829) (lf 10805813397) (lf 10805813397)) (node (lf 16711622839) (lf 131956428636256) (lf 16711622839) (lf 16711622839)) (lf 5839151175) (lf 131407411994799))) (node (node (node (lf 581639) (lf 8523849851) (lf 581639) (lf 581639)) (node (lf 56628540137507) (lf 1089553) (lf 56628540137507) (lf 56628540137507)) (lf 1144019321196298414) (lf 1144037465621381278)) (node (node (lf 10134659219) (lf 3285391) (lf 10134659219) (lf 10134659219)) (node (lf 12685025453) (lf 17046683655) (lf 12685025453) (lf 12685025453)) (lf 114362498449544) (lf 61029808365607)) (node (node (lf 101715094462601) (lf 3178801) (lf 101715094462601) (lf 101715094462601)) (node (lf 11363446580124630417428) (lf 125356540198966) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 1712209) (lf 68726792429645)) (node (node (lf 10805829783) (lf 3342687) (lf 10805829783) (lf 10805829783)) (node (lf 105016045559963) (lf 16644915320) (lf 105016045559963) (lf 105016045559963)) (lf 8120967253) (lf 62129856716849))) (node (node (node (lf 9887797121271134814212) (lf 140754468831420) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 15637733541) (lf 15033171973) (lf 15637733541) (lf 15637733541)) (lf 6644342851) (lf 140752589668512)) (node (node (lf 46732801155093) (lf 3293453) (lf 46732801155093) (lf 46732801155093)) (node (lf 7449600047) (lf 15033171985) (lf 7449600047) (lf 7449600047)) (lf 129207314784459) (lf 9076843046387410583718)) (node (node (lf 50031738707987) (lf 3522871) (lf 50031738707987) (lf 50031738707987)) (node (lf 93694038668630720082395158) (lf 138550948364346) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (lf 5839167571) (lf 139104396091597)) (node (node (lf 6509830169) (lf 3539303) (lf 6509830169) (lf 6509830169)) (lf 4094124061) (lf 122610245066907) (lf 141303419347177))) (node (node (node (lf 647199) (lf 141304358887615) (lf 647199) (lf 647199)) (node (lf 1044936280432230536) (lf 139271) (lf 1044936280432230536) (lf 1044936280432230536)) (lf 55531042086981) (lf 15504007331)) (node (node (lf 7822230218758660702340) (lf 3227927) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11879702701) (lf 98966247473176) (lf 11879702701) (lf 11879702701)) (lf 7315497029) (lf 16712016103)) (node (node (lf 981886983952621714) (lf 3227973) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 9076653868811560468630) (lf 1917014) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 6241820755) (lf 69826438291535)) (node (node (lf 3422871587) (lf 3473779) (lf 3422871587) (lf 3422871587)) (lf 139100906021037) (lf 68725718605853) (lf 1007667))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x217a627c8110e3a217c44083d098630f44406888c985f236414b829915c22a9453083c5185e2e946188ba310822e2447785ed189318ec31c8096986330bc5d288d9077a0f141e083d9052e0a641488ae114c210041fe8c3700e22c946188c489897231c4a5833c9893312c5cf8c4d1736312440b8895102a1c8c4464c4d903a19ec40a4c4b912e1e2c44688090e5131265d0838f07b21ffc37588291412231c4a5833d01a63124404872910ee2172624cae1154a298440a8723183e224c06881cd012e14b4288848f17a130c62778b2515c22a9440787290ee630b43c5879b034e2e7c5cd8c3110b9311e5e88c458e2e20ca61fc3a9106d30e63728832986329845528b7910161ffc3fd8adf1546297c44a8ba117ca1bac1c78a071412233c46389d512961b14361833b067a08ec24e849b03ea30c401180ab0196003c1bf88b7167a22e41208bfc986308644078adf1546297c2b9846b16ce1ab407080db1732306e007821f183530be46c83c505322a945308845171217ac477c5790aee008a46cc8d911de203c6178c31174a21142f58b88986330bc46c88ef10220f541eb880f15c22a945308437086a30b404b872d186e2e8c4208b890c7217b2617c8d911de20441ea83d715c22a945308c27174a10dc21a809709b2139461848ef91b22b845528a6111de2e9461f8c2d0e6230bc1ea83d306560cb461c8022985f2a9457088ef174a30fc61687310e5623645308c37186a2e8c4208b8909ca025c21a8c2f07ad30fe4778ba511b22b845528a61086e0f4c1eb881306560cb40118c350e5e30dc5d18841171218ec2f64c378802304261acae114c2139c26e8c31971221045d1840107fe01c2477c8d915c22a94530883f108a2e8c5c488ef09ce309c1ea8c2f86560cb40114c27907e2e8c2008c3091df1cbc608840107aa204c2f548d995c22a9453088ef033a23640ba8177183e30946168ba5107e30c45d18c11185d30963958731058e142403848d991de06745708a61171223644208c2491df2b8453088ef02ee05ac5c4884118862e8a477cae1154a298460f88ef02ea05bc613802306560f3c61a872b0e6230442728ba3012e20fc61b48ef987e2e845308aa5183e1ffc3fd8b89108a21045d28ba311de008c19583cf082230d4219872b167a1ccc3a4874f07162e7c5cc86ed17d6281c50488cf118e25544e6836118661a62477cc4502f6066c0c08b8910822e8c61f8ba114c22a9460f815311de0f3c61a8c390e6123be22b87ff0ffa1fec56f8aa314be204c192831f10c62cf459287330e921d3c1c38b9f17321bb45f58a071412233c46388ef139a1a6434b821d043e11e42cc8b6708fe017c46b88b51166003c06d80bd02222de2622cb8910822e8c5308ae102ce310e60888629883034c2cb4c3f94c22a9460f8c3f0656008c61d8c2795c22a94530817502de30842738c110e622e8c41f8c26987f29845528c1f15c20f3c0e38c350e561cc42848c39004630ec0b784e500e2025c1628c3d85de085a61dcb89108a21045d28ba3112a218261ccae1154a139c2718b89012e211461bc435174930d60e38ae1154a298417980970f4214d45d28c2f107e21145d18b8902de304246ccb8910822e8c4228ba5185e2b845528a6107b20efc0ce83c307fe0ff40388b2509ba136446c81710392008c341872b0ee61e2c3cd8b9f173630d45d08817112a223a61ac7ff0ff60e3c3758829140e282446788c713aa252c362833b186708ec10c821691b32e244208ba3108a2e943ff8ae1154a025c0bd87a3019e1cac33a867b10ba2e6444b8895173e2f545d0838f17d6281c5048a0b119e231c464895513aa252c4b8833b067a087c46c4c3195c2298441f884517462e241ff84df00e130be5708aa514c21cbc39686810d06008c0bb817117122114613cc2d174923665308ae1171221045d18b9d182221145d28aa502f6031c61388d90e5a30b63d187a1012d236606984ef15c22a9456f8a5f09b2141c04b87a30e560bd440482f70b320dfc226845516ce2cf420e818b01be017c0f088d9142e2462613c0d309de1ffc3fd8ae1154a2b7c5518a5f0476309c26c8507012e0b2c127824d17362cf436283610b321ddc20e8b6701060384615c8e51853017c45c88d8984f1fec397872d0cf61dcc3628b9a984b30445d14c239166003a610c68109ce1cba60fc6810d06008a60ec00f1837017c4598a1511ad30661b08c17940e3056515895498271bb434c4c118eae1d540384c0f89ca18e42f24c0d902220345f84c0b884a21b2604c735180f0fbc42a4c058946300e2708476980308fc1208bff801e020c45b8a1711c92ff6472808297f7214c5fcc8c914412fde23684690e512fd61ce814e97e71bac4144bf184a21b7a5f5c6ed10512f965528a6117ca203c5f58bd10ae615d401188290dda2e641148bef8dca2fb624986aa97d72a94530838107260e3c5858b2517a2204c2b9857501ee008c5f4c22706a52f965f28393071e2c2c5928bd117cf03dc2ca4be590521bb45ed8b9897c703dc2cb4be1846a1aaa5efcb290dd62cb25eecb6b0dd62dba5edcbd117b3124c2c94bd787160e3c58d4bd597aa2eb45db86e717892f565ea8ba70dd62eaa5eac6e90dda2ed25e9cb7b0b722e625e8cbd117a62d8c2dc8b6697a716fc2da8b7897a32dc45c185b31741) (ReplayFast.packedGroup 6 0x295c2d2841f10de28a446789cb1a4634746528a6e9a4726742d0813114860e9c0828a39005a00a441c880b1032346c52985b30b1e297c4518a77009a34862fc8a5b029e195c32c85e5098a131c23485310955346e07b8c72994b1b9438687011a36298c533835d0cd21dd46528c869a3f31d44e54d1d8dca1be43828d199a32299a68dc6e50e1a1c045318a67190e1dd44e8886d119628c268ccc8714c5345e40482350e121aa268ac55918f9344e33a881499af08d438486750e8e1aa24dfc51919ad26ee50a89ba91db26fc462c083118a23b2688c3e50769343e2b386110bad3436408872a9a170c2419f4cff873620e2098c12f14ae043409885bd0b7633fc5254d0987fa218a683c17707ad34163ad80709a071dfc4354d0199f6215a67fca7314be320c6744c87805a00ac6434cfd89261a9a66ac75f19a933ee5fc894c99f31dd467bc6690d8533d633486c899e719a43ba86e70d8933c612886da99df0c9421983d099cf18644374131821a292c08285bd0b7616940988a7314be206c674889d19ce29ec2088419149e33b6192839f06f133ae4b7845499d3206c1cf883699cf228c44e8a7714f621bc51488cf12da113c1f78ccb148d33963d2888a938321ac64989c099c70bbc04b4ce18df220ca66fc4990d8533761cd883699b7252c4b74cd98b1e294a66bc51b10d5252e50f894a939b287c4e64cd58ec201c2481c9c71205325e5f98775192d334e388883299a3123c2c9495592aa28ac4b648c99192282a667c93f120b28544824ccd941628344b84ccb8e2e326a664c1cf0889331e437852510d92396041816311ca241e50b8906998b1cd43738c709987139c2f54cc18ef621aa65fc3fd07a132f61928378918f00ac01483ef068625244a5894d119e231c4648a2912de2884436844d0f76215265dc2350e1e1aa265cc81b063a0e6c1bc4cb787c2215a65ac4890b2532ce3b2807099631e444464caf90ae32b65048cab943e2872654c89b1065329e60a8948994b273436288c713ad328e30a886e994315643314c9f8ae2179a4a9c8cd12a5327618e839706f5267e50f899e99370e9441c4c9998ae253a64bc86d192b281c649ca2b1451324639a8a62991f31d45034c8d8f96322e5058a0d13e522fe45f8162991317cc42b4c878cd21a6a642c8b5126a0a12641c89d114629ec41f8a7699030ca41938022925b28144964963919e258a63fc02b00520cfa63ec493098d30b63798832930f28144c348b9917224dc142493b985a252a45fc90b117e24ec1424c7b863a206c1cd837a98f3229c4194c7786160f9419d4c7594562752639c80b0b2931c6334869898df205c44e883698db03c42ca4c6b861228a451788cf119225244b68959067a113c095836298d31aac354850f0eba01c262ec53918b9319e3d38539012d319614c873098c7092c38086de98c31e243984c5f9032205262ec2f3012d316e40b889b1115316633f802298a7142415d8070879b0f345ce4c518a1217aa627c50910b9312640983c30bcd311e3cb8c35912e222a618c9cd185b287c5044c278226044460049db9616037c592495b92b623be4fb89da879b23bc5d283cd184e313a46cc2190d590f364778ba515c22a9446c8297186a025c21b83cd0e4a309c6168c31174530d66168ba3184e23bc5d288d9079a1c7c1488ae114c21364038840118a503260648814984f30b45d188ef174a23641e687270e3e0a5c14c829115c22a94530886310ba30d41e083c5077a100401180710aea13642838815012e166443c80bf01d607c40e848ef879a236414b829915c22a945308845184e2e2427384e511de008c04b8177065a30ba618cc51111930b646c8299154a29844208b8911de30b2617c3d1039e179a616c3cd11b20a5c14c8ae1154a298441f8841174a2e242738c4900462f960bb85e6879b236414b829915c22a945308c2f079a202c407881311de2e244228841174a2e8c61687290e6630443a7874917322e7c61883d1086e10cc04b8b3d17ca008c2ba8841174621145d28c51188d315e46589d097cb06045bc880b08ae15cc2388b6717ca311a61dc10d06c52f9620887ff0ff62b7c5518a5f1102225429e8ba10a7e1bb41c58be5140e282450588cf118e23244aa89cd13e60d8c1b086970d321f3408881f508fe0bec60e4c3194c22a9446c8299079a23bc61780cf004630ec6184c2d94c22a9446c8299079a23bc5c48841174621145d28813185e2b8438d8c2d10be10dc44a83d1019e008c618c57317a10f3646c829715c22a945308c31079a2e9441f884517462e240ba817702de025c60f8c1118ab1ca429d85e4879b236414b8ae1154a0f345d18841171231242f243cd91b230c41e68c2f052e0a643fd8ae1154a29844318861189a1ccc608871d0e9e1d2444a8b9b02d6059c40a8b99173e2e845ea8023012e207c59e838b17e6282446389cd0d2e11e4251847698a7217c628c89517a1313e40b8bd0986323646178c310bda2e244228ba510822e8c62783d1101a218c38d8892989f0f1c430887b10c61c7440a4c31985e17ac5c4884510822e945d18c3111022182618c8d90bd62e244208ba3185e21145d28c4f18a21ca43a48b9f0e9e2e6439987fb07a230c4192831f112a2cf45928ba107061bb45f58a09118e273434b84790b262f42628c71b10fa)) (q (ReplayFast.packedGroup 6 0x38fe21d888e9c7b0afc2034e3b86160c2459a4e399572025a71bc817170538d62f385e908ea13aa719c6691765238e50a88e29c6311a42754d1f8d86347c34b4e2f8062068c66a4e2d806200d42cc4e2b9162222a714c083022a23a44f489009c4f0c2c19d4e2588660dfa70ec8951c3932a640b8ca89bfb1c446fe4d75907e35d2711c83f10a5388638b8dfc9b1f02a40518d8e9c3f1b9c34b4e1d902e222a70dcad91c3316cc56a49a1941a268270bc79b1115273e50689ce9c2b0c246ae83831c25320664088149b7f20fc39a8cf91b7e214a60fc08700c629045428c1e9c2728844ac836292bf25d44af4e118e4e0f5a707c77515d2383633d8aec983f085460f829c9c1703340bc4c8194822a146404e09810a0184192832902f1381e18e88149c0b0c9440a4e038ee61caa700c41108a5362e6c58af49bff225c3c8881d111537f605480a3150a022426284c7090a12aa6fdcc9510d5378e6f1886e9bf3205c6224cd39036334a670c81919c137ce24c8df29bef206437f88329beb1b9c67c8d9b10dd37ce38b84c49be320646f7c6ff1071374e05480a70e66374c3f94ded84961b6a6f5ccb71bd332b44144de78de61b6a6c4c38f1b1137963858c7c9b4b104420f84191b49378e64a88289bc328c43e589f593ee27d26efcd8b15a936266c48ac89bbb1c1c67e4ddb8ce608d437b86aa9bb31064436457b803a00842bd4dd786c6309c1b048e791ce020a6eac6f10d4d262e50a898b09a1374e3c48aec938b271c4e24dd192de113a6e4cdc915c1373e2da8ad49b9b1cd434b4dcb95ea37262dc8ad89b8f0e8468e4d9390860f9442b4d8987160e4c6c98acd158a046c07b8d88996f210c65b4c7d8152028c63e4dc5886622326e1c5bd158937062dc8ae094172fac39a8a0a9b7f31d450d4dbd944e254c19d4dbb8f8a28a65148db9945627ba6dbc7b10e5136d618f83d09b67348442b4db19a4221aa6d7ca0b1051270e65589c298cb1a0c6324dad86120cea6c3c4991b0d36ae07883549b531a1440a4da78e460f5a6d2cad1159a0c941e84da38e661a5a6d0c41f1a52367e1b08d9d945e256650689589b3728bc4ecca0d13b1366633d87289b2f19d45764685803a007c3424c59950a290433e8c589b2b0c7433988149b27029405183810726053c5624d91958a16dc56c4d8f893212fa6c6c5b315c1362e2da8ad89b1302940518085150a0484093839902a1337640d8cdc9b0f1dcc3614d85814e028c1cf8d549b0715e40bc4d81874a20d26bfcc310d3135f612b86e29af7095c36f485f912e217a6bcc89710b935de342881492e7113c466c8cd12e535d630c886a9ae70c441b14bf997f2273a6b8c39b063a0d3a6b7c569116935b60868d6b88260d8a6b4c73310c522de50b88b6985730ac0414d67855e0aa422a4d6586120d8a6b1c0dd067935861ed844e9abf0e3c18583db0675308e3998c7097f71c0c36c48d791ae017a505cbfb141522d645a8c229abb0fbc42b4d5b81be0cf26acc0830f0623ac4de89ea90e31064438440b88d2141c24b4409881601ac2044d578cd22edc3c48bbe919f20fc42b8a1b119e28a46054d5584a209fa6a9c7951aa3095436d4d4f989e13a26a6c7950fed352e5bd86e716f9352633986aa9a8f1e5c2a787f69a8b129c36c4d43901e165a6a0c6fb0db534fe50788289a7b21144374d3b908a34a269bc7f905ce1fba69ac5b514a534ce026814c994b294c2da8a569887124c2cd4a3d8f221b6a4e8c23b06c1232e2128ce6918f107c436482b8cce0d6e11d86da826320ac1c0835b14e604c45218a3d004a231c406881b102e292c53d8383108e20fc5238a4f14ee29ac1fe835101e6310a463ca730e2e231a415c35b0ffe29cc0988a43005600a44158c3f102e29ec423883f149e29dc6988a47067e253c46589d10752329441e4d3187fa2182691c3a7106d320e1d3883490570d6c3ff8a73005600a46418a5f1a62206c40c88171056292c52b8a6714f620fc20f861914ee2284537877510e628a44678949067e348c5234d3194e60d6c3ff87fb005a00ac01488c70dca34cc523833f129e232c4e8869b1a69231e53988c71071267633d86d8918f34c4539435b94e6231c4ce8d371a76206c525835b102e29ec40c8a6714ae16943888ca514de272c3ba88cf145221d269dc381106d34de1c0883c933b231c539899d1a6e206c1c18a4a9a6f1c5c69b4d399a42214a69bc381107134866498a1a933b231c53981311486291c69b880b1036206440b882b1a36292c53d8a5314ae157c1c081311486041451c802d005216942d98d2914be28a402688a3119e29dc4ce8d210b1d34de5238d33999629ca652c6e50e161bfc68c48c794e6231c6528a470262290c0158029075234cc40d88191496299c184833f129e232c4e8883d0dca321c69ac70b14c534ce0988c3f148534963c58c5a997b15643c487ee918f29cc6528a47020a295c6988d2514be228c453889d14ee29bc53d88c70822107c20c8a4b149e206c65e4d259a6234946988ca5148e00ac0148309067e25244678a291a5e29ec40b8d1c9a6304c41d48a429a5f18646944d2d99320d0a694c41f10dd269e50689a6934728ac4d14ca58262290c6948ca514f634ae40b8cca9a530e9c693c717107932960988a43074e3294692ca4b1036347638b8838994b) (ReplayFast.packedGroup 6 0x1b40bc4a39808e01143714a2b8b5a0d9250fc729140a1dc250ccaff07422c6a50bc729140a1dc4287859a942b2cfc1d08b0c941b139c23b4a058e520aec3984a0392aa1132500c3091dd127fe3738cf8804729c401149fd94b228024fdca5513fd27e652689fc93ef29e44fd49e994c227e24f1ca7513ed271e53e89e8937b29b44f149b59492271a4d9ca45137926c653489b4935f29944d949ab94a226c24caca5d135d25ae4108e608a9320642a442e1948226aa04dca3f132901060178040806f28ec01b4025804a25aa04bc0331d3500e61708ee6804f026c01c80268037006c04b40198032025a00bc017012d008e55a802294032a7401149ff9532008a4feca91004527ee55e802293f32a9401149f79572008a4f4cac10045278e5588022938f2a3401149bd9512008a4dacaad004526ce554802293632a5401149af9542008a4d5ca85004526565418022811b0234011408b8116008a023c047004501160228022808301040114037806e008a4b5ca390045023e04780228087010c011405f92d6017a007c96b001d24ce4b58932810726f404148c1937a2302486c9bd121923764f488dc918727a446148bd93d222f2497c9e9125d22ee50288ba924b281449248ff940a23fa47cca0511f1235650288d49327285c4f1498d942e26d24bcca17131924de50b89369247285c491431b942a0c6a49aca15126924a650a8928922328344884205941a08124bbca1f13f5140e50f850291e7287c47940bd943e02f24baca1f1361259650f8964921f28ac4874969945626ba0cbc975032d23a64ba88e8928f25d44b44527938e149a0ddc9c7037523864e388e0923f271c4d94915938e26aa232c9f708c9212e50c884a900f280c40349139402201a488c9fd100d243e4fc880691eb27fc4034527932a149a281c9930a0511964bc846491e725dc232431b928e0c6a102c91f040906ee48a81ba91e3244c0dd41979222065a475c90f032d02f647880bc91d323d405e48e191e602f2041c8eb01052376474808280bf238402f48db91b6017a461c8dd00bd003e461800e9183230400748bd917a003a45dc8bb001d36fe3758a710dca08d424986ab101e19dc55a8679004603c42cc4da98dce36fa635c38518d5347e3348d1e984f00ec6134c01807a3002066c0cd1b512f6e4128bda916700ac4594e4f8cd2393a761c6751d8521c642388709197211c4654d278752349a658c81d196139660238e589cc30c9c7304e9587523a52732c8211dc936564108e64997f0c7c65f4d5390423652633c67f1aa5318e0238c66822f00ec08b4c618cf6318217ec09f05f9078604e81e081cb00a40724c0b908e302a110c02b0441088e0158222822b00ec08a4245807a0912121c03d0485127e01f849e894300fc2504481805a12022a3c0a10a8d152633f8c62809702842a44027804e012a071c02901c53bb641f8c069dd720fc4364e9b856e3a6a773c0a71dcd36163808d848957011c255455b8152156a07dc03101f503fe01880fe81fb00c407e4101806204020f5c0a503d507be05281ee83e302940f84c5d808e3172090c0430241049602181248247010c09141278086049a081c03102050c16053830483db02940f6425b808a096a24bc035092d08e601982389d3b00c474e4e318a0e38c2205c035081522ce334866f0ce2003c11188b3142a2482774c8030626088434c4ee7856a0c12772c3251cc93b8e0ef838d089d3b86037840e9dbf13942f24edd8e1a20f276dc4e50e513b66272867b0f3a1ca276bc04d09893b56272853c9da70e1461d4ed1809a0542767c71f0bd53b3619d894d941a2532765c62116c920ee40c883a9d93205c4464ec78ea23b1624886ae9d871d4439485070d4d3b060e483d09d7f159c5b14ebd8e961d340384ebb85220f3a471c8e301053ae615d829c9d6f181475ac3f710ad3ace16f82dd06c13ac62168eaf8c3a21ba756c0dd07ee0cf2755c1930679237e02f89bd11bd3aa62f98b649cd739ac3e24ea7907e2152752c66916d122de45b800e9a1b34341e7497f940a25fa751c3d9079d3a86069833c92fb285c4be4e9f8e2e2f4274ec0c10336040274dc2090471051e02681469d3312642624e978422083c1e74e95809a053a749c8410be6214a748c70f10713a3e0868b049d1b01342634e8b894a1b62744c8191071287650f8a1d10a93a1e3b988929d0b08fc33886c49d07154c32e4e8189be179273fc299079d39f618f83ce9cf711e434d4e7996c639de2de8b049ceb1c3441a4db98e6a39b24eacdb913a920ee38b883a9ce7159c5b24e718ab21fda737c74b0e5139b63e38e6b90aa39a665589f09a0b1244353476987ae0f3c0ce8c248ebb1d7468247678ece01bc3b44da9819e36a24c1ca151305399e34c869f0cd61202732c25106ed398e18884250769398612b837e9cbf01b4035876a9cbb15c44308c9f08831794163819d189e01c221fc4a70dbd0df62208091087d0dd61be880d06e933c64108cf09cb718ac4374dbb9b76302a6bdc67f104235ea72cc43118b9395e49d833a9cab09c413784c69ca701b403784069ca3073c2214e4f8dd220a464786c89c9b0d4c1a781a301f9392e1f08b589c930c44723c41306c136063898d8093f727ec4034e4584521aa2671c04519c5390e3cc84351119390618087990fed))) (q (q (ReplayFast.packedGroup 6 0x1dd45d94fc387663f0c41450a1932e151a84fcc5711e94276050809f0f95426e42384270efa21b2659c7631965426633a874f006600d43565097806200d42cd8a54a12b02940548664a12716d45b750918a9a198a847c54700be266a7f1c30b07c63f8a846cb6f211716d45c050898b862dba843c5bd170142162de8b84a107206437c8838a103193c227507f8c0a0fa442b507d87ce41ee39e8854a0f316cc58f50778562215283ac9ed0f053ed64048fb4a013106480450038dea400a4e1c9c30ca541ce14283b29a871c2c2498d430d5541c60ef80e4939323344e4506f815a045a836c669177541ae2b88bd8a03f407c0f0420384060a12834c94d0679419e39d87c4a0cb141c2f55063834e18fa830c70b0d5133ee67d8d92a0bf18045b1505d99f60cf282dc5711e39416640d9057874241563888838a0a7269c2d850518be6364a827cbd9154d3c3e0508f0ea09b27943a1504b9032206c5a0504981a616527ddc38d1f753dee7bd8b72a08f19a44885045946a233481950438a56156a820c49908ed40fe74d85eaa07b0f6419e503b8a6213aa810d0210bc940e63a386a6a06f23e40724f938af23e4a81ac567170540a62fa9028a0671064818c3db1dc540be193902d8d062052815c28307653b964238ee4a053056c2eb44f38bae13cc2ed5027822a16c2812c9750bb5408e0e480d0a04307242f5501f91ba247280ec2590dc5406e0cd80c101f5405e185901691cb0c2c19e83b50766036c0da88e4a0331d3c431501787c63aaa80ac5011851358e18583e31ac53eee1858fbaa0270a0c395501187ce215415383b2a01f32ac65b500d8b762c827b4c3111ed1306660c8828a0170f84804c1df089d401e5648017003600644da50058b762e1a754c6011d51400e3398cfca003124c6a44fff972616e45bb4ffd9a4221ba7fdcb6b0eea2dba53fc4d11322017c53f800e9ff306c405a81629fef16545ba4ff585ae0a124dbc60b118626da7f9c01913c53d367a680e49fe307dc15182849fdf2fe442a4fed8b722b5a7f5c4930d5d3fa67cf8b709fcf12342c94fcd9f9a2e927f2c0db06813f8e07083409fc320643714fdf88fe30aa7eecb2d0eea2ca27edc5c115fd3f66336866b116d3f5e33a8b9c9fab158c2b288b69fa719d43544fd1841e0a6a7ddc3db1f753f3e2af8b869f9b16cc5c34fcb88262d2a7e4c3b51f8f054c2f3445f88be25da7e2c15307693f0e46489669e5f0d8c7598f2f022d192e325844e9f831d3c5bf4fbf8e1620ca7dec67514d93eee06f8ee31f73336c19e4fb78d063ed6147872a9f670f6c0ec844e9f63157c4884faf86160f8c7d6c0e106793eae00d801700893ea617b87cc9f4f19cc37886a89f4b1cdc2a287c49f47068c2ca48e585b22392220c86110ba11042f34fa18a6638c272ecf9b076938b6430885d058e15c47168e5d1f3e068c0388c4f0bd6030474d4f9f8ae216527cec7890db13e6e4a38a349f331bcc3828b9b0eea2e7a7cbc74f17853e562e08b188b130cfc40085890d353e4e19488149f2317045844f8f8eea302a7c6c5630aca22d27c5c56f11751d163a2805f13cd3e265738aab18553e1e2b689769f0b0f6c19e4dfb9bf620a27c1c38f10513e062b7856d02ba2ffa7bfcb731efb2e8c7bdc5b317093de65d28b870b662dd27bbcb6d1eeb16cc5ce4f7399ce3b8c7b8c8cd14693dbe5e18f6d8e9e21727b5c81b10653da621283629ecf25dc516886a9ecb19cc37988190db13d8e5e68ba50b722e1a7b0c0f50b353d7e5038c931dc93d765d18bcb0b722e127adc429084e30aa7acc81106f13d5e07288bd11f53d5637c88349ea70c447954f5190360e8441b4f4f82be30727a6c8f911b53d2e05a85da9e932e645bd861117152b7656e801b002e00644ca498b9e622da24bdc98b12f53d1e3348b8d1e8b1e6c5c74f438f362caa7a0c30b12ed3cfe2d98b989e7b205c4474f3b96a63ce65a68f378b662d3a791cf2302c13cd658f8b250b662c82799c84710922e5a798cb990b662dea797c8ff11cd3cb667c8f2b92ee28b2794c9770cd22df2793cb230c222c82792cb7f0f362df2791c90717f93c86423884516a13c7e4238e609e3b3c7478f8b890c422de278fc6150c322dda78ecba5170e18445cb4f1b86220d8278cc28b0e593c5e5d085f317253c56296853709893c4e20983e108993c4614c87689e1f15142a18c2a9e1b07240bd4f0b974a17cc5cb4f098eba01c4783c4950d593c1617682f1042d3c0e12a86e29e030a6475e872a9dff3af43944efd812a14cc77dc731140a0a6a77cc6fb0db13bde4218b589deb14dc29984769de707340924ef183be194a777c53709553ba64208b8e9dcf2e742f98b8e9cc33984772c41910dd3a6e0e481789cc334a459a4a9995322ef267cc42510dd2b0629d87b1012218fa55ec6830642205255cc08f011618fa55ac843107e2d82558c5730d022052556c1cd02412aa624784be954b121425f4a4194e22902550c1cd024d2a7633e86d895331cd45d44a95973217145864a91973217cc5c54a8d9612043459d4a7194e22de42de8b0a95131a043418022950b0c8c2ba8814950721044218b5094f30ad43954a718b7217145834a5d93d216e44fe4a5188d2122450f4a4d9086364c4298a498e6a2c9a520cba1170616ec58a4a3f964a2c842dc8b2e9477) (ReplayFast.packedGroup 6 0x16e44f1519d8c02364a8cdc78b116146664208d5ca32f0a5c1eb5195924a088a8c9c5230d8529664b78cab1ab900c60088015002600c44fe4a55925a0912522c2f3088900c652c8a4514aa0ea40185191852e10d41eb518f907e17e43108ffd22a1463642286211b4143761f7844c94ab437452a8015002600442da89e2a3170c241c1841d02260d8a7d6c3ed1f5935861c184131ac146263458828806300c40178011029a05440df8126a30f288442b518590de331c4764a5994b200d4018859b0b6e29528c1c73510b146062d989fca27b1bfc89e517fa0ba21528bec42d06c606dc437517b815e058283dc3f520f545e62de89fca2ef1abc3b686750d5545d601a80330e121aba8b9c5710b3145c630a884510de175c208815307a145be3038852a2db17144d9516b9016222a8b4c82922cf243c5034fb3882e3eca8b2c84708523aba8b1c77b0c5221ca0c6c453031a11328b0c8991115457e3bd861b10d53ace17c8eb30f8d4576318888ea2b7087c1f5833aa2b310ac759886ca2af0a5c395515594ba278a8a9c41f06c137664238dd8a2a320fc6ae514f8ab2131a6bfcd7f105145360e781c907a5452e31a8c46a293278c8a3c5b513f945163a386aca287248411051418cd619b445a4a7d80ce00bc019827d05020b8c1824a69802a004c008889d114e29f4011858b0e0229a2736c83f0eea39b289ed13d004544fe0e9865ca27b162c4d8513b94b216dc1d48a44a273188469d513782a205340df81eca087130c82184c6a26b1bfc36d51338e6a008a898c47f08fa3072897c90f143544b629985eaa257071c21e5129912a20da893c74107e2216288bc7530ea201c288ac3a7222703dc1a850ed80da01ac3b74f6f88e214ac25548d3893612745ff40498806101403840278092009c88b88191776206c5a58b87105a0e0408683091ede44545d8866915fa29f44818b970ace43b44698b60a1db104c79983631fef257c40349039c5a234e43088d190ba0ffc200850f00e111960b785ea81bb16dc58c4027970e445c0138bb109262dd42db804987522c62013cbcf222e206c5a5830910322e1c417882d10160e0457d8abf07522c641f7810d08ca087c7fb833d129230544698bc901ba009c02488d12212144c2dd8137174a23562ac84c4804f009c06e48d38e6a444a09bc4670955037640d8b4b070220645c3911707522c64086830907de0cf44a48c1506c610748768951120620bc4168afb157e29ec06e813703a6077c5d288d30e661cd439f8bc9185223542898bfc91a720b488990d31791147e2b3891088cb2e1c0868bcf07de2eec334847906120e0457d8abf14f60cec4a7894912a2252c62b8c151346240c4b7869d0d360d9487683630e661cd43a0873f0d7608fc20e8bc911a6009c06e8c2911ae2ff428988d501aa22d42b484650a3e16c246acb87070204dc0ef85b7174a2dd42ac84850ff212ac13984c481bb03740ed813691a70fbc46988d51852250c0ed82fd08a944963b987f0a22f2e1c40583a9222e2c62891c2bb07a944861b18c4b9896255a88fc59316e9447640683d107ae0ae4207511b87de0cf288cc3d105720f5a889c81b169620645dd8b8710160e041d48b190dce19a418483ef22261a5c23c91178b2644562db8b74a227274c4a9833d1fef034c06f8ff6a2231f146458828a21f06f432e510d9b6a0f541758eb8a21708d435450d98cce203c86c86969c27107c1848e131dd944261b190ed083a238a883c9cf129a1a64882c803067542a642e8861058e42a403891038a1a440632d8665038607aa854c1a1034642a287fc433079d43f62788480a1f70f344248b52a13f427c34b50f9908643de1e68b52a1e72b8400c801713d13e76336830d1221306e10e8c1a9b5319ec7ce49d587ea1d0442a49858cda0c344bb458b907e1cd433486e70eea43cc435858b0d86347c6d489d713b200b427e89cd195627cc6388855213a1f140ca82af00be26fc323899b0a8d162e3ba883f21e621ac37386690e6a148c4ea89f313e2273c655869710a611642c589850b46127a2c5c4fd12fa162c24050f587360dda877c03f21dd275641f877521e621ac291803f10da27540dc86e70cd21cd484e87c511c623144cb898921ea1a5c62b8a2310a613e43238546a1eb148c22c84f7093e18642a350f38eea1b9c334883f0e6a28bc5168a31139e276465589f518e21a5c6438cf310a6215484e82af03ea13f40ca88df124e3bb411050ef985243ba4eac7750dce1cd416d82d119e627543e350f18cfa19fc4de50ef8a4606e45fe50ed86c60b6c1b250eb81aa0c3c19e50e98e1e439e02684c29df7204477d50e58032006c02150e38c4a340a870c7890db5437e2de8b7aa1bb00c401a859aa1b7208440a50d988f2164a6eac4951ba9435e3108b7aa1ab034c2cc8b6ca1a7156433250d1914a2172867c5610bad43365ca86211709432e5048828a1931e245e050c7914a2182862cff1076524ee49d833c83f707ec11150c3831226da860c0db117542fe3378910a17b1cd43e250bb91be413285cc219216f124c35650b58bfa17fc7ad50b3943625a42ea50b18b6a2a5a857c947144d42b60af815b01c942ae17c844c9ab70e346ad50a99146166c2ca8665101612d441950a7858e101a476c8ed0c5942963108b7e985b206461650a390d6)) (q (ReplayFast.packedGroup 6 0x17841e78177183e1ca204cca071926283c4778a810152029404c88a50cba2bc4307877519e627fc4399097093a108404192379262090a91ac6e9014a028c0438085011220a41c085bd24672b140a880f724630e3c803448b8ea2122c394853908ed48be1f08b34a3f31bdc8fc522d87fa39f28e7c81d239d28ae4028a2aa4570a64397522186a60d3c0d19220a4530c7c1a7922787f20fec0385225864219e4911c353069e1aa435581a30a1e48861638070a43f23144f64c3d8d061c641628c3d0ed14876195832d13f1486e21a82970f46224c404872aa4330a5c1e782f30e55485e3808c9aa42b214c42b873b07d2235a909c68d0e85484648f8a32a41f19d433d8b3f0b162d027c5c56d1f15483618f9112a41706640bd520990c221742008cd4a40f30442028860a40b273c4a691050d35480e37e9201849e1b6a8ffcacd0032005c00d89f8a3fb21b4663803505a62ff28fdc3230cf620341908a39063e3bec284846908de1b646ed91f98dfa1dc28fbc02d00561a7a8faca431586237a8f9d1b7062622ea8f8c68d220944b62b8912d193d2ab60658aaca3df2b1400c801b002e26ca8f6c30907060d828f5c81310160ddc1bd81cb02413dbe2638f6f098544ee4248976a22f0bec615490387b21152008c0111205234600888d08093004402450e580224392659c011196542a600891169f570044854444180221102788c0111f553c260088f089e0300447804eff80223c42046c01101193af60088efe8117004404540438022010a047c011011d01160088044808f00440234a39802228e23aec0110eb91da600887689caf004475e4e4d8022393266ac01119a9314e0088c5298d300446344071802201c2612c011184930460088c10986f004461b434580220d14170913b00220d1440985930a1e27f42ca8047008203d40d189b310c2395c26285bd23d31c5c4f14e5780220d1404787e30ab6228c72b89e2a3b32114310886a9caf26f4008881313fa0d141708c110b2a03d42de89b2868b21744318e5711460044409808b008616540d1834503da3a5407d4e5790c647640118e5713c5478e28384e8a3c30afc1824e57802220344098811008a011c2ca834523c226d44a5838f14122fcc72b8828a3c30f6418380d3068a26d48efc38f06792ae60088ab8a3b343448ec885ca3bb06740bc51d9914245528b6c2b70535442600891e09caf1b9436f89b098370e1c1848e571051265600884790a7e011c02084be8a87265400891df0e9e26bc8ec89e305c2304420287490046478c5f58011140e305450789f5141227343a789af0e92008c8ec89e30dda0b84608840503021ccc01b809b004a218444c89e9183627e48b691110f8e3e942a182f905f6235c46f91dd124e28048844c1b80220114021881f1939265600882e1182210148ec89e323be1d3c3a4802323c626bc0228047138e306c4fc8beb132a1dcc3ba89b123cf19ec41086e2a3c70e041c9835101e626ca4cac9c7140e324c4ca89fc983700448ec89e3138e1d3c1708c110e92008c4d7808b011a0d641c5916d083e11145f58a071926302c43689ab108a306c65f516d8022477c8ec89e30e92008c3a789af05c2304439991e300220e2c5f58a09139a1dcc20288610dda0114023889913d247944d88c7104320d54079916ca3cb19ec40e86e2a3c700443a480230ee6011402389c70eea26c433d87030db9477e00891d913c60b8460884050e92008c3a789af1022203418f831d135627e443091df138e211c212838b17d6281c649886d23c31dcc3ba8a391361477e44c8a5ca3bb00441c58beb141e27d437681810086010401b802522221f1c17d8f0f021226cc1d180f30299476e1d28350a3b30e9400887490eae02341828011008a010438b827e932b00441708dd913560c7c1fe89bd1822476443990990c1e26540b783d50e3e17a28ecc011008a010c208841f13f20e5c1ba514983fa091289dcc111379425e315842310e5306e0b7899494d3226442e4a6587de2162530c47f08fa306a018c67b0f121b72017c5530a210056008804500860c1c184830b13f226ac40f8e2480270874186833e802300540098011212e452484b8031005e2982018c015002600448c0402fa27600c440d802f14ca00540098011107220dc4518a6913ed44ee89d9096a3af206c8eac71318f133ee67d8c76a3a704b42d851d18cf61e7c8ab51cf8f3622328e6c8971119472e0e28120a39307140bd47d38fa619828e3c6fd19e147164518832a3870fac10f834289a71a5c27a84d2a3830fcc2ff8856a37f189c43751798c52340a8bbc58b004545d617b844ca28b108c6155099908a29d6310886e94db225c44741af8cde19c445d40698a761ca2033c7a10c72224a01ac1ad035e21ba019c2e5060900be84c802f14ea29b43868067006a01a401991769f7b32ac4b74a7d84760dfa536cfbd228a29b2017c01300220054018802f073a45e2017c035005e00cc53e91750e120a043f384c694fb1c3c53e51bd9256090a8dcc2db237146ee0ff81f5067546e6167844ca133426453651b7862a15944bb51b5815a30728d9c23b06cd451601a8033228946c62ac865aa35f0ff41aa51ad821a0d9a8bcd179136546ae2fc884110ad46a64538ce0a34f0fac19d91a5855211328d1c0db11d1468652a88e6a33f) (ReplayFast.packedGroup 6 0x206456c8dfd1c312ba6566841f00c22b8405480a31b4a370484a8af510322b6457486191ba621ca84ac7b5083e01845708867104a0e2c5f586ed115e281c5098c93119a3bac4398af910ba218439983d9222219342274dc180c22b843ba8ae91032372a6d2caa51b132bd4640cad900c23702552c06115c21c5c41c83a9158a16ec56c40a581862052030c0a9014a48fc57c806115aa425432e860f154a2bd444e88a71bca2bf45788ae5107e162c574881919022b346948a2d195630246658ac89903018456a80a50152197484a8aa515ea22740448085247e2be46f28ae515fa229c578858b15d219042b880a30dfe131c242881901323202552cda5247e2be405280a900c22b5432e860f212a02640518087010a022444f8ad90c622bc456e8d891082159c552849924c6131c37288291412281c655894b134616c42de8105158a052406980f7200e0fbc6048c0706862b9446cc73311b1498e84a889f014a02a40308ad50cba18c443e923f013202240328493090a498a552d095113e0294054806115aa1974318887d247e0264051808900ca12fc552849324c713a450f8aeca4c3063c2274d8980c2362456a525f863e205292dc3ef248f0c2419e4d918bfe17f46144a51891a29426c5c7b10e55209e1f986cf8c12215a030cd8b15fa01843678af480c336442be8061074e491c40d8826a48f36442be8061074e42544538af124b62ba49238e9115c901861d480a5014601840a8814f017e040292ec3a11071496e1d38deea4b30e2c1b3511785f2445a92bc73d05f61f1a6c5d095113a362a92ac20f07ad494e63d8444a4a315dc40a524f8712037c1f7830918963d7a215c77d08563baa926c0df06852f962bc8be4a497210c922c3e110a9146628c85250f8948fe84a88a31132369457a4f5f883e30ea707c4e70bc938364238f5e97e31bdc5f84ddf9926305443787ff187531661fe8d688133316457a80991bbd365e156844c95a3226443044738e661eec43183d90899026662c8af51b2e2b942398af91022203c40486670152028c04380850112383423c846d0b2a034c576867b0d062ba417086e9017e03ac0788ac5200e0e444148a09139a252c34b873310c60f6419e830b06122b445668e0f098a2b6404c8afd086648f61bf826906f1383e6cb8ae50112021c042880f0b2a38342368aed0d060b84078900718b22bd433d8ae901d62b141c880630472029c0518499095e393c11d827a9c1b203c2c94dc982ee0f52239cc5915ea02a405284730cba3722704cc3121b111ce62c8af508e6369657e86cf81322b62239cda50152028c26384bf08e61b3c7774df38e6a48fc34b4da598b22bd40328ad91b2e2b949218da515e2370444f90949b4b316457a8ad908da11e4408880f1012199c37687350d2e315c50788290b7a16e41c08595158a2b8441380eb212a0b84440821306ed3166706880f248a2b542c9846d1b2e2b9462c8af10b2a034c23c923d0cce02a40518087010a022457486e715da1a0c17080eb01e22b148038da515fa38247078dd3945e27646f989fe9b4b225457c838d0e6a0fbc34b89d318ae254c511833d0ffe302262cd23d114e2b8444d8afd1142203c9228ad50b2a202438888390702492c62c8dd31b49492e9228dfd15a9369657c883f010e021403180610112030407580f1158a401c20781df07de301c6d292499f7a113a923c8a3113a2be42c58afca48b01942be8d97248602a40518717098d490e23684969c1f383c4358aed108e490c5684e099c122b62921c6830d020b84408880f010e0214044886b10e621142088add02ee38442f5524182ee17aa91fcc571446214a91ec809188931f64bb895718752a862b38f2b2131032606580c8950315c440a4827814a028c0429232813302a405280850112219c04c8ae90b6a16f42dc8ad5158a2b8484a8c7d15ca2a0432e86e50dda209c3208af1114a2be441f8dd3247a48fc55080bf1f3d48fe05380a304a20e7413f523d814a028c04380850112053c0a483a3073a034c8038acd061248ee1f7917e98fb1bd463e523988561df443952358ae63f9a919c151029e02fc09346e190121b82704c0a9014a183c30c865d15c1026643380a9014a021404485b50b722b54570809915ca41ac320865c8133026484a4a8190ce022404280a5015219743208a810b6a16f456a8ac50ae238245f38ac89c13219c0448085014a02a432e86410ae228244a589cd014e028c1c78f9f0b26034c0758479090a0b846c782190e06373e125827a9b1f1a6c401833e950302940518087010a022441483810b6a16f49198ad48133026491a8dce8133281c64988250dd2026457c883f10ce22a45408ac90152029404280890cba183c320886b0ee62bb435880a9014602246c78dc3898a04dc2634d8f8d621a1c05480a3011201943ef8c1f097e2fdc24b85710b2a03dc6e14c1f895611cc23787288133281c6498a0f11de28244e6866901520294452865d15e2183c3ba8cf313fe21cc6c7841f08f21a6c0fa80989503281c6498a0f11de28244e68669015202945408af9114a1974578860f0eea27fc4398d8f083e11e434d821d01312a061978a0719262824655886701520294042806300c20224426883f1dda103c3998aed0cba183c3208d2910d621bc5668773082210646d28ad11c12)))) (q (q (q (ReplayFast.packedGroup 6 0x1c2612c061184930460308c10986f018461b53578ac6159460053558df61e4c9a9c4a70db94d465ca9099179d4d3e0308de5002e006c00c80470db94d3633486e90d2d4d2e40985730aea0d4c1138042a6930e3c5f9516786160e3c8b38bf2a68f0b0c11c5345871a43aa7f9c06100363fca71cc0610c7218ec71c5343911a4a041bf5341901e143c2cc522380c208d4911533f8b6a2e1a99ec41f17914cee4058bd8990b0e2c6428828a44f01849135339858e0b141ab53379f7a492a8d0cc0b0eea426c67c8525084a0c444238f1b22fa468299ac41319094cce0308c110e554cc6030840107fe0efc03884df0bd11f4e3e887d2a50f0184410837b0dbe4a1c36d4e699cd21f12760c1cf1d8140463ff9010a65f21cc6cd809895ab1dd456a8cf2a65b107c439532ba6522f3c4208b96a65320fc4228b94a64f2f1c41f8bc8a64b1fec6bfc6ed1afd4c8e03080170036150a990c72f0e520bb414d531f80c2006400b801b13554c6639493190e594c76209931b8716375a98cc683262f0bac14d520780c2481c42e53158eb22172811c811101e073481153138a6211bc27453118042138c14e530f80c2137c03881690bcd4c3640c9134a61730a445b80d902ae23a2984c2291e094c1e196832b13694c1600f8120a6071e9c44952b3838a4aca3f1c65f0fc61972980c19f03d54bee0e792faa5ff17e471152fd8dea1b6a97dc1c70bcd4be60b783d4a5ef0a4439552f58e2a4a0a979c04d24654bc617b818ca5df0bec97252ed92522482975c23f04414ba61f882fb08994b9e50988cd141232ac1f9926110b14b9646b88db11c624945008eb2990b284c4668a07182a28244b28cab10860f841888cb7249641f478d83b5076614040c488d7237207f4642517b8bb217540da917aa5c71e5c44552e18e2a1fe296fc04d097d4b760f38662a5b70ea476852d9945a302a96bc42506220da296ac11901154b4e41f8e231a4234a2968c58b16594b3e2c58b28a59b3764965cd2124954b26125827ca58f096436d52c592ee28b443a52c3815622d2960c06109ce137c0b7817700e230f404652bfa4964af66908ee4a5772c741888b1aa5730e0c6b552b7a25e214a524ca4916594ad65ad873516a94ace0638178a5632c6c57f8b1d255f0e24209900aa55b018400b90e4a5574a9c5b552a98cd2387a953cb9b0b822c3a754cea916ce17e45c452a5896212cc28852a385ee09e2950c5290a0a156a94fc40b0bc94a760e98e94a53709341bb4d3383da07bc0cf8d32a533068c207529588724a5294bc7a111154a563d1888ca5270bcc3d652918e2e12f2625cc4b18754a3e03080190036005c4fb528d898613142858496a5173eec58b528985ca09fa943c1cb18b94a160268280a507013413f528185e237928f9c5c1160d37960308de49ebf1cd45bf878b1701122e340848a8f570e247af46e180c2066c03846dd8dc21b723d4c7a9012a1eaa808c80323e529860158a6091a700fc46944d590864042245c4d50915384e1c18e1294a311b45284f8994ce3e2278fc3ad1e3d41fe421907e9bab1d6c6ea507d908641f2814c84920513bf629d8efca4c7210c93152038f2a480a871c84521c53c0e33f8f0299f3211c67c4e63908e398a915c683245547963cd91e4a1fb116c87e50ff864a43fa013c817004d080e15382029fa30ba47e8516d841245b2878c67b21e114ae261852b098d49fe0308019002e006c4d84d459a8a49ea93ec0610f4a318c67186dea397031c8e5527b80c2005c00d801914713c460e6837e9c3709445db4ce380c2338a6f2c0191e21320640d83a11d212bd63fd886a95cb086423c86ae95c3109478d406384763c6a030c06315ca01845708c8115ea379470d527987de49de1c18daca4eb0cac40a527388ea13a2938c81f064a10cc1bb40fb803a03ea937c83f1a5d1af635e8d74a4db210c1f2917ea4d7037c1c2833ca4d331ac69452678c36340a932c0f707460d4a6dec3ef1b79498e1f288549d13207440a4d89883e47b257ec3251a252a963798e8880c736240318afd102e2a9291fc3a91a393bee2378efaa43f210c6044cdf99be12fa8fdc2990e5543d63fd8696a12b04441b24ed384920dda6b9c4131ae538861d180f71da137be227845505a20bf26e5c30906c9363644a88329b0b19b40fa86989a83487c3c34cff903a1e446a04af991c62bc63c08eeb05b60262576c9cd0d2d2ba61848ed295b3007c07d4ad59b3621ca566cdb310d92b263008e22958b252c1a142e1855a0acc22a40a985560bf2053c399069d028e40d8cfe813319a4362406380c6320457a8ad91b1a388456a4089863a43d2031c0631b0a3622043c39b21050216410839b1bdd019639c88d680c72b34343806115c2026405480a70146021c0428063011201945748af115da1dcc6408af50e261fdc3f988a10e661dbc57c8ac515920e9413f8dcb04b647ec70c8add18be15e42bb82e09c3317cc69d8d211c452b1620f8ac514423bb26e5c0a701460a04103827e9b4b0a0413f8207047134ee30a8d3a95db01845708dcb15d22bc4566841f1b4a21b4576883f15f237f64508dd38e9221726d2cae915e21c4c566841f145e36945628c9b15912b164ac8ac515b137063898c9a958b029c0518383061247b461d823b158a0ea413f4d8d80c236326d2c06115c2) (ReplayFast.packedGroup 6 0x8bc5908c33003210bc93c8b38a6df204c407821705de30cc00c4dd58aea15cc4fe881326e530ce2a8865c8fb315d42b989fd10261f649b9864716f61f8c6ea88130ae215d42b989fd0fb24dec0388bed1412252c503841108662ce46198219045e2c849b6927707de2e12619cc150aea15cc4fe8813101e4d9c61951c9902603e41aa4c3387aa085c0cd823b26f91f663238b7b0fc637545f68a07182a28244a585750ae627f4409880f07b2489c59087d9082210cc1de8b3924ee30cc8f647d987b2191c5bd87e31baa2fb45048cab0aea15cc4fe857116ee204c405880f239210040ce81a1170a0f5c420885510ae082439985f30d522de444f888d0fb219928e4c9fd0eba4dd26eac5750ae627f42b888131016203c036806f1baa3c245be8219040e0824117936526f22c841ec8c1b167210cc1bf91c907ad1f8e3238b7b17da281c60a8a09195615d42b989fd0ae22ddc409880f0fc64dbc5c2884104524ddc399885507b24dec9bf875116fd4dfe038876d0532085c1e783d521fe08ec208819b16724df61aa91ed16414dee035828d26f30f3c1ea843702f54dde2b885750ae627f43238b7b0fc608a440786ad092a4dd65bf82990e5648ac3d084e8a6e74d9c1e7536f8c8e2dec2ba857313fa08a47e0936ea6e31bd46a2536f901e1ab424a932590c64bbe200920b87fe01c2783c86110ba10046594bef901e2fba3f1c7e316fd2be6407807119663c1a3f1cb870ae22ddc4228b810c8e2dec5f68a07192615d42b989fd1026202c40782990fc6104443687730eea31943958b7d0ea24c4c12586e28fc727f414c83cf07ae1da41ec819d02f642a40498091038a48ac3d891e312d61ab43538b39043208bc3728c1b1641191e5f68a07192615d42b989fd0ae22ddc409868726de191c5c388450fc62be45bf8d4f0ee621b420883d7033a05ec0498091038a1ec44b58ea3883e2ce26a7c80f18ca1cac61b82c70a121dc257ccb810ae22ddc5c388450aea15cc4fe88131016203c1ea83cf038e10440bd886d00da1dcc3ba8b7f16fa319498986e31e06095c22247e38c8e2e1c2b88b77108a4dbc5f68a071926283c4778a09195615d4409880f11d62e1457c83d907aa0f3c0e38411241621b443787730c1e416c5bf880f0fc61caa57cc84515ae2a6c52b885510ae2dfc39987410e7e17fc39588d70ee61e24436886b16fa06e431286e915f123ae5c3857116ee21142ba857313fa204c407936316f23c74651886b08221dcc77f8b7e8c8f3a8c5c2936d1d462e149b78bed141e23bc2ba857313fa15c4409880b101e2e0437686470e662dfc395922b0ee61e8c3d08f251a9e006404c887f04760f3c1eb922d042e0f640e28b2104320dfc60d8b388c8f2e04376936f10263a8c5c28bed141e27d4464857116ee2a6c52b85751016191c1e783d707b210041ff815300e23c340bd888f1126069c44c877316f21f143e382fb05f23c3c24781dd0bea23ac069859a8c8f2e04376936f1d462e145f68a13119a281c60a8a0f13ea28244ba894b139a4d6c2ba857313fa2b5c54d8a57082210cc21b843516720064289864707b210041fe83ff089e11340388b2105f613bc184833d06c6062c0d592e48c8f10d42ba857313fa10dc00c851308662ce42088b810dda204c343935b0ae22ddc56b8a9b14ae157440783d510c621840a9817b1cbe226443f818118ca2de426486470ffe4c9461983608c8f17642ed85f10c8e185c97787cc9d474dbc5f68a09195627342ba857313fa15c45bb881310823a8c5c086ed0e6a21541ec83d5079e071c0bd819b18122c841aa82190d3e3d7e23c859a9d472ddc420881326e21e5c3cc8f5f0032215421b8ea2a6e32ddc4078b7f0e561d2c632873309d214cc749916b113e2de29b7c5750ae64d9c4fe536d912e48229b1c8a524112fb69ad880b101e4d8c372936516fa4da436d8bed16f62fac5c0878916fd2fb69b186e5101e15cc2ba8bed13f94dae11486aaa6d34d945be85750ae6092c4fe536785322dfa9b2c6e50aea15cc4fe880f0dd22dec5f6c22917d94d8e414935ba6b64d861c58b38a6b74d6c9aec38f16414d6e1c085750ae627f4409880b04920dec8f580f7269535664368cc71ab1365e1598d96a34b0abc8d24a198b26123c2ca86e126b612144da80f50252054c58e817d02f23a6c220809301221794718868318220a3c431872b07b21dcc9ae9361165e228444a87b1166637c46ec8a19145a25947315361904a28fa9aec8a326ba2cba9afc17b00e2071c1ff828d079d4d769ad85930b2a2f64242848f01ea1b8459389b526ba0ffc4318c1116554d7658e8e9b02fa4acc0bc8441012606f42f28899114a19747188b33165a12dc3418c11051e1bb40a7872b07021dcc4148c951bb14d6e0678c3ca6b30f2c98b4c898b922a0c6444c3d81d61652030c061187948860309220a4530184914520980c24822912c06124490046030801091a30184468404980c20122872c06121c932ce0308cb2a15301848544fab80c23eaa220c061088138b60308e2c9e1301847844f0180c23c0277fc0611dfd3af60308ebc8033018400c401780c2005a00dc06100351d76030875c9cb3018472c476980c21da272bc0611cad38be0308e2e99ab018466a4c6380c2318a629c06118a531a60308c6898bb018462e407180c2)) (q (ReplayFast.packedGroup 6 0x20e44538bfd0dca2e0416c82d50e6a1b145bd8aa516f93c365168cab24893c26407855d0ae2191c5c28a2d201e0f84651829f170615d42b989fd03e6204c95f8d9106220c2c59c8b21073633744538b810e6a2dec11786ad0b220d4a6c8cb770bfe17f45168965195628bc4248ad71536295c1d983b512221354141815f11b62dfc45d872f0e5619ac337853516f62df48f186f30d4d328e4338b7710920eb45bc8f1d10de28b4619ccab1911191e32388670ae22ddc424829f1706202c2ae8839106e228c78e886f145e28d44668c3316420c2c386870116f6411c5be4c33853e2e0c40588370aea15cc4fe8813101e30cc583911501ee012442d83530b360824283872f16fd30ce405883711462de4409812918662ce412491ea98670e2480483d917db089c1a74647853e2e0c32383a516411fa6430885d0ebe0122323c571053e2e0c32383db0702219c5bb884911462de478e886f146a233480483a9160d191e14f8b83101620cc389829f1706191c1cf8b388c8f2e0414f8b83101620cc1ed88670ae20ea43808b071f562df46358f1d0eea21c214fd35b17da284c4668a071926282465587e9170e0a7c5c28647169e15c45bb8ad71536295c42483e1083232dc925844f089a17f42ff8d97185247f25f7c8491412281c6558c9321362fbc619877b0c4a21aa619c42920fa212485a88e324292fbe5038c9321362824655907d109221bc663862711c62ff46c89214947b21244b28947145a289c84d886f20fa215c31385fd0bfe30aa3f4c29f170a15c45bb8647169e21242ba857313fa07cc56b8a571026202c1f0935b0fd228f444f8b8117de321459c8c3317e628245078a131956252c4b288ef119a215442b907d0e6a1cec2ff88db11be2494496893d194610440f98223049231dc1bb83971641328e22682f90f76090c14286c510060eca619c7e9147a227c5c08bef26b637a46194c85882632125f7c5750ae627f43768b7b04522fba619cb7d0fd228f444f8b81053e2e143238b4f07c215c45bb884910aa1ccc39a900316f528f63f4935b053e2e143238b4f07c220942b88b7716f222c46448a3d1bd11fa69ad829f170a191c5a783e10aea15cc4fe857116ee202c40787e916f2322451088c918662df49b2882898671ac46198f25111530ce619863d012a1e9429b888d0dc6095c21e4c338d62073c792888c8fd34d6c14f8b850c8e2d3c1f0857116ee21242ba857313fa204c405880f0fd21ccc42a8a21129a23247848b8119462fcc5bf863516fa473c31b8c329e134d6c4148a3d9016203c372936526d228f45be47e9853e2e143238b4f0aea15cc4fe87e916fd30ce00c8ce305d630cc10b4ca3911e222c17988eb003214bc32d48eb8382197a3f4cad714ae202c3f487a30f161e84792801917021bac31b888f082210ec6428b388fd3203c8b5872b0c6a18dc3f1c29500310a7e7e088eb16f6328c5c086ed0ae22ddc3238b4f109215d42b989fd1026203c14f8b871e122c84185838f07b61f8c3f48283042d3c263238b4f053e2e1c7e088eb16f6328c5c086ed0aea15cc4fe81f315ae2a6c7868829140e324c60a8dd90eea2dfc5be8f0923422ce2784c5750ae627f440982571e120e5c1a94f098aea03dc07c91eb18220d24431429f9f8223ac5bd8ca3170215c45bb8647169e21242ba85731e122c8414f8f0d90263c3214fc5730aea191c5a7857116ee21244758b7b19462e047e08f0916421bb44fe88291412281c4b28c15053e4d9c2099188a6cf08ec78d918984922ce285bc1d3089d0a7e5a785750ae627f42b888131016203c10b90b707b2472443188610576304444c829f012a024478282eb0c7a224a85bc5750ae627f44078813042e0a0c2b88b771092202c85b83b306222ce41cb835301ee47aa85bc41108262ce41cb83769e131bb44fe880b0aba203c185838f1e1220a450489770cd22df47928fc38e061b6a7e0c8eb16f6328c5c08647169e08647e08b21071e357c4a58a0917d53f062ba8573044e27f2651cca30e922dfa794c96707653c2618588291412092c7944dad902608ac2018354994723ac5bd857116ee191c5a788490aea15cc4fe88130aba35e4431885d170e0f64452841916f2328c5178a35129a23346198dad16423c24786c38107260d4c07b8b069e132de420c9009089e2c1c0e98e209b5b23244a6830b071e357c8c48910986708641138d5f164123ae2ba857313fa08a47e088ea95f31e9c44648eb901e42da3f4c4191f851f8e1c7823b083220a41248a07167230548f647d98fb2100c2028af88fb3472465988628c8f15c45bb880f17da28245038cab1296324c3238b7b0fc61f645c3884518660f643f48411077a21b44758773170a2154399872b16fd1fa65f68a091296281c649864716f61f8c3ec8c330aea15cc4fe88130fd206749b383d68fd32fb4504894b140e324c3238b7b0fc61f645c38c3307b215c45bb884519564d6c2ba857313fa204c4058f0907ae23ac0bd8f0d170a07140de88570be62de43f48219040e08bc1bf8b211b5a2ce23f4c80f18d219743f4865e9e13203c7844c338aea15cc4fe85711026203c619936f079e3c26104828d1e114dbe9b38dd587aa071c0bd4c338ae22ddc5c388450aea15cc4fe88131baa1044437860f20b64d8c5c2936707aa071c0cc936f0432) (ReplayFast.packedGroup 6 0x3442a05c81d0dc6084440a5409a81219e4351940b09ca4184a0e541f8b6a2efaa0ecb6d177e506e2da8b7ea83305340a7819f0201505e5cd8b57165240c4587541596b62cb45cf8fbb1625504e5b7855f1701504640f8e2aa8175024351867920c2502aa07c55f16fd502e13293ed281550365a7855f1699502e049801d0bd205e40cc84b50cba2f42a04c265012a024c010801d092e102c0368179280e110a9f4d3e916d1501e31c85e884cb1c541325405907e2f029e1d3c316e9500e5c294018b722e8a1b9c815042e0dcc4114bed874a2fb29ffc3a5069d4fee5e78b850c322e8a9f7d3ef16f54fe65cd861916f94fde5e48b810c322e7a9f1c67f18bd099638b8264a7bf38cc5d453dd8b162c9a704c83f17850996132849327da099470484af096a1bd49ef93dd17a14f7e91587a90a79099670493e3225a4fec2f0852904ca4f769ee865a84cb38249f1912d07960efc9fd85e109ae05bc03884e510c60cac372870327be08941648265177e085c5e08bbd27f22a6450493f7139a2f0c86c93ef16fd4ff65c1861917414fee9f1912d077e218c0b783cb0ae2382491585e50c5e123c0388bc10c1e1b945de8703044a0b2413a9229177e4fdc9fcc829071e28fa9fbca0719262f0c41f90a2a7eb2f4c5d653e3a7da4f8a9f9c8af10b94fc62c58b9aa7c7382401084970a164f8c5e888a90cb54fbe30c8b98a7db18bc5e853eb904620529f4c60117314f9e1a78355074603f2704c63927c61c5c70453e5a7ca4f9c58285bb16cd4f9e2d985b716154f965bc91f316c54f8e9f084d726494f862f483bf10c5382638786391c120efc2f4912d0815382631c8e09096a4f8432d8bd0a7c318e4195912d0ae2123c1e5816f0bca01c429a822511160b244048265042d4f7e11393df225a123c1e5816f245201c413a82c8a7bf089c195840b253e17a440783cb069e09a410b4ce5903a3392704c63900421b9443f8e090bca15c424b850b095e14f2704c87b116218e4195809309ca14a420585711f3e205432e930101ee19fc5df8b2b17822a645d98bbd175238249a453dd89ae00849ee85e7077e218c38b88a8a7bb15c424b870b264a22a29edc40100e14426884877521e226c29ecc381070e0dec8ff53d782de068c1ea53d598020d828bbd177135d4f4e03884df1d794f4618f872b0e96395c97cd22725f14f3e0e581c507ad4f361778444a79707140638126a7932ee42fc8b8ca78f1ba404c93c5991e20a29e1c5bf17494f0619683d69c1f15dc707538980324e228d7c31f235d4efe2b8912d277b38c42f553bb8ae2218442e874f196606740d1912d0bd638c42cc53b98e121fba964c22725914ede1c78de918114ed618c890ea7671e6c44953b190220d4a9d7c6730dee1b621abc23106ad4bf633992fc9e9f056c7a753718ce64dc29d6c0f510b606929d5c329064e0d129d4c43b0c6e224a9d3c1c9064a0f5c76082b905394e9685783b4a7470c9c04553a191ae24140b051cd8f3247329cfc9451bdd4e760ef83ef181237ba9cdc4390876006a9ccc24d06e9303638184a518194e5e31a9160a72b10ec08f837ea6a71e949a95393823a0dd29c8c01b13794e3e1f7844ea71b4a0436f4bf18ce62fc29c5c4c90ba94e2600b801b138d4e1e29d81cf05e600629c2c7930f2a4ab29c1c92511b54e063ae87f2a6ff139c990537d863a0e5c6ca537b834207aa9bcc01b002e00644fe5377863a0e5c8c453759162223a619c3e1201630cc4b75373853e16529b7c27f04fa0af41825369863a0e5c94d536780e212542c95365845e0d4a9adc7a50f4e4ab2987c43311254bb6319930ea48b1e3c35fc3010fe50a8e0fa82d505461afa4e0c9c10ca5082e108820b04f546d61918321138d46860798350a3130944410837aa16b16d45bd45d98bf21762823c76705911fae3f587df0591403e80785e6a02b15c464f900f8bca05bc26f80709f830fbc8dc833b234e1afe12292ed0445173e41f841f0d7e19bc2e74f2987de20fc4b88a21145e43742278eed1aba0ab48fe818f20293c961f78971089e074c32f4f0d901e1cc45028fd09e13113466d833a9d770ffc75d4ce18e2e328e1cf8838947b0e4c1c58b008fc347ac12480448c8f1c4465445cf87de0e0c184886d145e28b451a894d12b232ac466836106c6357460391a7067a46ec0c9850123690ede0f3843b023a0742042c4190ae22ddc424829f170615d42b989fd101615744078647170a0f8465183b710da21bc30785cf0fc22e043ba8a3d16fa0c441858b39010a2c823f0c29f1706202c45388330fc2196a51ec73316ee2124437862710da1dcc6638ad71536295c84d877517fa2dfc5be8ce116f6215451e8a21076a24440af8fd899c31d443798f650db64c4c10787308b9f15c45bb8849076e21b4407855d0c8e2e141f08ca3053e2e0c40585cf19c136465c0877516f93386424886d0ee6331c6c88b81114e33844198b7d0e0a2dec5bf86690e5624441418f289b231dcc4248ad71536295c51e8b7f20260eca2e7c29f17060c441858b3916420e6c66e88a717021dd46f88b7c876f203c2ae85710c8e2e141f08ca316ee212414f8b830aea15cc4fe81f315ae2a6c52b880b145e28b44ec8cab12ca3c343998f0910ae364431386250bfa17fc2e7880306220c2c1db8b3916420a9c1cd8cdd1852))) (q (q (ReplayFast.packedGroup 6 0x20fc047860f0ae23fcc4378a2f119220a42de89b317ce48c25fbd4b1289a490c3eb91e9293e262c13288890c7218c45fb9486a3d31f5ca58944d0ae2490c4c58265012a0bcc21a82eb284e52cca5a881102ee137c1ea84b5187a165407780710c7e0ffc88087170e2a22a23f5cb870b7a2c623ebd4b1289a490c4c582651c1e2f9480a8c9f011a26bc0478291077e218c25a928f0fd6271c3eb872b0cf649fc2c5871500451f5e046808f296e3fcc52e865b0fae22a23f5c2651316490c5f28e0f011a023ca268c9f077e218c94780470792405414880450ae2179423c86e5086647948ff927f0cd252e4404872111161fac62b8a0f23d252ee1c588288fd71b9486c869b0e6a08643f58022a97315c43958885102952c6921898b04ca102ca149241296252cca5a88890a76006c0479147296f1c4437f87b0a96b1ca4396880f079617aaa59c2f317ee0232a58c5e50bd2203c1e5872ea487490c249898b24861a84a13826529623bf438581cf002e006c8a354b19316490ca57c6a1284e0994707870b2632451ca51c5791dbe005a98cc1c7011615e42f35243a63209944c59243289a110c132898b2486513498c8571181e006c00b943f0c62521e8f4801b002e2972a1fc571287e179a98cc2651316490ca268571012a0bcca1394a317ee2024408867b09be02342ca9409193e183c98c863f0e2e15c42ca80bf01e2034c17784110dca521c431885d114a0f641be837b070252a4a56cb5d179a2cbc772830b295741a451754a9a94a20a45048a071296324c43787ff108e529e19e8b1ca94b2d845dd8bc916662fcc185893aa90f521c1be5455975a2f345e59455176d521e05f82e505d60bbc1bd8271290d4c662b88c3d0c621c5c5205243881650a4a5194a528e2179477e853b248601bc98c54a5881628ec00d85eb092e203c0379320a9470bcc78c9318a8f32f94a3c94a197ca51ec2f2549f802e14cc920549d937a49062bc9240a28f278c8a389faa93746ec7e05499979a51b4414549797661dd45de4dab864636aaa4ac857292718045b65491a6f2523e2da89faa91b1ebc93d548b96ae1dd45ad548996ba2cbc18583b4a90f03c40778409059201c2a42c5791379520e5a794818b7a2c0aa3fc30b07b60ed29f0c0950879262e387898b0ae24f8413293bf02ee51ec2f2944d28fe520422284850119520621a9475272151fe217843328fe18bc9c8547f890a2ae2a3dce3108d2023aa3bc31d06a551b65a58387166551060638120a87f50242ca543587460d429f0c98b277e071c89ed4091f3d262e132840b131644f49f0885d110250fc4519434a87f262c205913d28820994a3d93e110ba2204a1488af0c5e51aaa1ad43f0aee50d2a1fc40b287e15e455c543f8bd605dc55c513da882262c132841128ee51b4a3d913d0c1e11e4372943ea8fb005c0114e059036381289ec40b17ca17942bb89f7138e44f44d7547b84ca262ca20871128db102ca14946d17ca1794a3cc577137951de205942928ea51aaa20c98b08160994208843528b617ac2f283bf10c65102a37c38f07062d1aa20c4790dca1c54a0e86ff2881262e132898b081650a4221840b28ea28eca3754758c7251ce2f294718aee15e4047546fa80e51aa51dc01b002e28ec24b546da7da51ae00d9465802e26f24c5c40b04ca516c2f585e513165194048837d283a1bfc40d80cd28d3477443154679786211c5ac5465910221724c5c2650e2a262aa1fc6ff287d502606094089317102ca2d85eb0bca262c04880950e2e0df420585eb0972179425a88a90c7e19940cc81eb02f24acc060839d0299262ea30945b0dca18c44438bd10dfe262aa31c947100d518677b8bc093172f049ef8479153203344c5846d0119262e40a830728ba262aa2fcb990b662da2a2ec697213e315ca068a232495516e2bb85790119516654c8854a8af024404a863ea8ab162c5e2545396e616fc5d1544f96e650b62da8b84a84716d45b64e9f80da01bc206426584ca3a7ca2680192846514ca16944ea8a719e43519446a8a30fbc593544fa8463a7c9df83bf10c615c41328e310bca183ca268019086a104423c86e50e061c54a1f542384ca3a7ca269423003151360e7944b838e327aa24c8ad106d508ea11942d8d06509aa11c0911d3e15c400e9423277d3a7e1328e9f285a19e43519443288e00640ba81cf0bd238c414c872b0dea1c1c3d8544786560bbca22c293042d510e21a8437003150b674f840b0e2e50b2a20c60f287f38249ef8bc3175221bc51789cf0d2e50f654c8bc0a8772e0ca1cc5b7162950de51e8828a86b218c1df85eaa85b48aca0e503fa8362db2704ce0928593a7e010801d1d3e203c3508497081601b481f85e49d3f1c3c74f5433956a211c5af543190de21b49fb877527f150be2e18b02a84f0bcc175872aa83f18c45e84e9f84ca12bc0108479092e102ca14806d284e007400c817905e617a43948e9f0bd6202c7818717283e218c1138e52a83f086420886e5283e2ad4a16d405179d507e9ef8bbf283e183c34d89cb192621bca15d33f16e9507e5b4941f16f53a7e00e81790bd218c474f5427a84e50a60e781c70bd1509e00e801919c605e417585eb1026085aa12c43b08720062a11c5952813066c0bc413982721652132d40904ca024c00e912d02f2066c7cf54218616) (ReplayFast.packedGroup 6 0xb0c15c8703294e544c99980bf1012204491e92bb15122d745e68b2f1e3e51bca554a89a5762a2461e8a3d27e252a4a5284192915529e3b9928104ee0e04a5693f1a94a20a46fd8a090ffe211c4a594a6a56728ec76c8ed51b9a09943728497081601b403784b90bca17aca858e0b02f24acc307862f003a4c84404885d21ca195c0a4912da87644b45039436a25b324ca418f1f0fd53b6651d8dcd0e2a099476c8bd110c6123c7cf885d287e0f6402480d32812068c4578407225a21e443e82b92a264ccc40880bf247a4aec9f8951913c54fc6a8c8a89951226c44fc89b526920e2c49d40bf817e010a76cca3b04ca3b64a9c943f095e54ec31f4a3b9b9a0994a7694fd0c6218bc71885eb29f2125c51d870300da01bc0bc92b310c603344118407072e4e626e6d3f11b9a203c2b88579092e12d4205806d00de1ca439793211d365434a9bc6332a6d54362b88bd0a2ef18045cd4e9b82f21f8c29d85e89b9b3a6c6e686330bce12d48874dcd8e2a4fc474d8ed504ca11e437295550c1e18bc381945520da12e425a917710122044341808d2a1a123c2ca8c3d2a1603c407787210e4e01c417f82f5049a373441495472ab32c84a93c5bd15fd54363078479092e102c03685eb2a164acca208dcd105250ac1c0814d295e4fae5b4952716e545de83684792aae102c836955709be51542ca950d0ee60bc4173917710520e0413b955900e2089404680bf01860dd49f55559833e22a4332550daaae137ca89872b05165432aabc72905da1cbaaaac5e5287e102aaa3c38707222c0294fcb5518162cfa76ac6310bca179c25a840b0cba06f4a1f4e9ba7e21c54381929f1daa3a6caaa809301221ec4aa38ab92a3354642ca5547891e3edc03895470b29555638a93f10e064a7c76a8e9b0c7e1394a874dcd9412281c8bb89cd19263734aa9d54f0eea2d1467c8b5aaa9f2d5c67c8b40a2ef282450389cd19263734a19886aa0db005c8bb4dcd976241b46e65177a51e49fc00c917727113a6e24b840b00da01bc2f590211d360074560863f0e5a025414d554d802e554276ac6e508f21c549f88703253e12bc25a8ed517a2553caa68811091e18ec2ca9547018601c4a9f955180322972aa7c63b16ba2eb471c8bcb176e2f143d186690e6a544c34b859513c6315c0788a2324c62cbaaa6d3f1095e12d476a929f0c762f4424785952a8e01c45208c3d14ba1a0c3f182250032552e1238216aa932d14596838706794dd600b9374aa8f03d45205543aa2602329bad28f24fe00644d780230e6a4d3294fc71527e21c0c9ba929f091e550aaa2c225042d550e2f284e50b2a50fca84954181221ec2a9fc7a305161caaa9ec17301154e8e19493a2a6eb4fc42f385e50e2a4a7c24784b904ca1654a1f95090dc203040de81c50e4a1c84045822526ea203410b8269029e2902a9dd53b276720749d9553b8cf63b648e7863b10fa479440e872b05d249eaa9cc67b1db2125c205806f0e5e40843f19320a7e354d49f855378bd219740de8178aa6b15c4a0e50e5a8824392a99cbf924c55106126837706fe0e74a2055318f4e093c371552f9126548c2f253f18e2a0994a7093f0aa5b08c41a7552b967e162c5a25529a8de2caaa8dd26316494fc6a8d8497096a102c03687030bca17ac8108e9b256603349f8862f29c6208c12688a922020e741ba552796de162c5b553f196da2f045e18bbf0b7e2e649f88b9eaa4b2cdc2df8b3caa37546ca0f54e1a9c24efca7b8594aa4714d471855218c6618bc00c551f903a5476458888caa3753849df85950c765022a0fc40b283e1792a8cc0eb1481545e20f8b34aa2b0f941dc55138d061f8c39555118d060a3c397550faa161652a83c16902e6541c038550d80e20a6c077808caa171794a7b85eaaa13179ca1f86e10182541e7db808aaa0b50241aa52bb9c764aeaa81c81310160dfc1bb8399155954065bf8b9d29ca339aa7fc425166d53f6a7694f917a153ee7b89008a9f34efc7cf94f783925022515cc75182a28ac36450e5802e43946f2837ea9eb539443754f397422c542e08b70a9e30e2ca378b1aa9df12d432d54ed8bca538420554eb88322d52a74c41916bd539e5f38a40a9cb10645ac54e3802e05e2a70c5e5287e024c71852b1a5622c92a6fc62f0a7953765df8b6d0b862c42a6dcb3f070e2c9aa6cc32521b5535e148872e9b9b2ec45e48dcd179d535630c8b9ca9a70234222546590221a0ca3254d1970a2cc45a48ae9162d3b5631c87a11da9467e9bc919f21e5533e5df94cda87a20a4a65ca0929932bb45d449b3863e26caa63c28d13795316a1382910e561cbc27287b0a9872efc5ce85bf16d953065ae8d93165d52fe40f8e069f2b3e545ba54bd874e4f92a5cd33f179951de1cb9476a96b2d3c0868b02a9670bcc44554b1842e0232a57c5c30b6a2c1aa1dd43b16e1521e1f28d93108642bc1d9546581a2022a921c2190d3548c600d91e980325192832c3270652023a5fbc0950885262e72588568faf2dcc350cb850b6a2f2a132c7d70926262c3eb86a1284e490c1328bf7039e527c3858487228d2fde4c594af0fad26ce91383548faf490ca5885710fae218c1ff8401077e419403847d797ee52c4a2692430fae47a4a4f826508221b9424289af011e271c4fb89fd13661c4437f80230b1649fa4d9c9c713ee)) (q (ReplayFast.packedGroup 6 0x20442f08e109cff0cac73f4d8ba90a1784a0e8c550c1e362c1eb8291052e01c40d194b127da527aa58c9e3136a26c401189c713ee27e43ba95aa9b170cb41e0808d1b154c1e30794c70bc20f44406832d260e278c01189c713ee27e4add549d83460342a42c5eb283f0f14397541d865656e29f6c1cd01a1486e31d832d02ee4644a4f421382021c0c12f8a190d46099423c8be50bca179c80795c909ca05d4148870f0e2a486c1e7832b260e278c04689b1004627e4109521b852205d45f28c490586486ca5886832b45486e0ba921b00323fcc93f900700460e3c109d37518622fca080c7150e061c3ca0f8a19293a097c351826504263e842f5902102de4fb4431826514321a8c381870f293a507c12f82131f4240842f5816f27da1ea419583c5020220249f9862f0032208c12394852839040650c825f04ca1a8c381870f293a507c1098fa10bd605bc81093ed07fe01c424783c509721ea4195810127e509d6124837704e2085a080c01d020218bc00c90e5048e4f2c17a8275283207aca6753ed8c1e0cac7048bc12a5251641ec83cf051a0a4c0388019091e4fb2a94ca1b192653f65e194cda92e21aa109c32b27be11e437295cd051a0f3c1ff82bf28aa084c4049545049254a4a664213a8aa089425c93df08f21b9440a82132b89507e38a8a1904be53f40b78175293a0cac00e870f0e061a8c13286e5097254bc31c863100320a4c1e7941f07fe01c40f6848f0202533ca6ec81f21c9533e9e5814929b9507ea7e81752a5e18e400c824702de4f7c23c941f091e01c411282ff04ee0e04a67552f86564f7c23c952f2b9a207c14683cf07fe54a4a6755cd8bca179c283816f00e1527612f8a1929423e84a4e49f9808601141c0838706ea27e2ae5c17507ad572612f8a19201e571e1ff8862ab870cb440a55bba21256aaa56c32b0cfe511412a8018a9570a3410b5147901a0cacae0425f8e2e097a136cb7f0b6e2c4212fc5711432451c12f936317a1097e50c914710c6217438185710e1e102c2bc880f04be1ca439795a710fa56ea12fc7030e1e28648a38571095e102c25a85790d4609944de94ab27e61ea4ad994df2b6a006404b826d04be0bd2a55d4ad228f1c5438185710e1e12e4257840b096a15e440786a31432099437291472b46569c3d48bd12b66537c83695b50526091ca42c26d05e9451e2b8840b0af2451c4058571092e01bc0368479295652149ef95c32b6a02545df840f060a3a5cae2c27707025332ae1c813012e103c1e755c1811a023c045948cab7f4cf45a255bd883e2d02addc3c50bd156d6409880f2b6956e614c83d6ab6f107c5a1547b9a522d0a351c26514321a8c2b8859501e203e418f848f244e01c4a3d83ceab6b006412394448d471c5c35154ab82ea18eca55518193f646044f4541d8032094ca2246a3943209943519241283a451e9159146ab6705d431985e8ab632dacad7c5b516f956b685a8b68a88b511400c55ab907e37eaad4c78b27a5569e915808f298f1ca4aab87b0a8f70a44a6346a3863e141c20592270d460f3c6da89b302ee1b84148828d28f556962d98b7cab470234047808b20d956862c58b54ab3f09641bb559d9b3a0da2acdc5712a164efc7189599812650226dbd55718aa36daacbd40f16d9543e2b8950eab2b2e8cac9cb852b2316ec58b558f97f21a5aac6c7a30031562e2098b40ab13104c5a14a198e2e28628bbd17716d53b6676c8b84a2ef45dc5dc558787420de28aec817113a457295ed2bd196d561665b8d211bb1560e3ba8dd8ab032ad442b83e116c2454458e557faae62d32abec85707c2357458e557b87c20fbc58e55798646278aabbc11d25594eae41093ab102955d65038c931bb255ce2da8b4e82770ddc09d837eaae3063c22a556f9bca4ab41ba556da92e37eaab5c0c700853f2e7e58b60aad3202c810556796be2d4c3008b4caacb10645ab5561839a55829fed3fd1799558e6499501178555860e285e89f9f3f3c5ba555faaa621aaaaec6330bd206f4330555b80e2555607a859498ab139462a55478fc652c2034c4e500d154fe1c78b32aa774c7c7729388aa730c741cb834eaa6f0e1c49d5535a02e26da705c19d1c155466038951581f21652a84c4e50c5e1792a58c72b250252c43d854fd8bce17ac31c8e30a95f0ecc0d98162a95b29a4a8654ab9126548c2f442ad8f960ab43e2543ba87639e6a578e789feb0ee47fa83b4a9531c9414785e9294f05a403854a5908654529f8c01702da54fc03852b398fe291a50cc70f1431443e409880b04a60dfa82fc10d16153c0e4098f0528b53b6682f8b789dab4e0c1104e9b88262cda50cca190af215c425a840b092e01b474d953717a13a6e50c8571092e01bc036840b0af2203c76a87290e5e3a6c9904ed5aa6a28626e6c311168d28ee93d8f03147128666e68715147612d442e8a19115e18cc88785e69433373451d902108163e7c069885d012638c426f886307b212e402484af034e0994372863b2a76179ca8481bd038a05cc80d87730e4221dc0458a19029e20540f98381073a0c1c49d8a7315e62d745d68bb717062d1c334833d129e25244778c150d8a1b0c95c824115130444469493b927620a251dcdcd0e2a09943728a3b1db23b549598863287e0f64307862f1f3e034ca8581a309be01c402484b9057e) (q (ReplayFast.packedGroup 6 0x5abc3728829115254fcb4d942aad5f1c549db870f17622eec3349455141227346d196ad970e16d4aec8b74ad5732ac42a882712ee0fc446d81f9124a0882b54c58b173d584eb098b68ad4f2c3c2de8b7cad4b16d45b556a3891e5762b50c65d096a5762306c05f137218323f0c5770af21f82b4fc3871ac95a762e18b12acc70a6410b53b78e2a1c3ca2a93b72cc64fd2b4cc73b0c06388ab31d6632d232e6c2dc8b7cacc75a44b318ba2ad23162c5cf96638b725a3ab2fc683042d4ede38a88a90e1e515437296912d32183cb4d93b70dca597c5d58baf164e1dd441f838f1bf5597e2be86430dca1724334965f178e2cc4b319348acbf162c41f8aef14de2acc596838f105237ec5048a1311921dfc3c08cab2c36233479496252cbd5a6e2b895f91f3e164c07c84b522015a66a7795d8a76f2ed45d38bb9165220fc9db5697871e2bfab48c7150e1e5154b4895b0ab072f1cac18b5ead231c5438794552b5a1c3c38a94552d225a4ab4ac5530cb55a4e5b7858b16e55a462da968f9702162c5c2568d9c5e21729dacb750b862c627c6cf8d276a22d2b45c74b2c955a2611d93c6a9570caca55568780120c5c0fb83b32d0b0ee420b8162ad07126c47956819cae5942b3fc32b07a959f617583d09b0717946c185e8acf70a241e7567990c2374c42e8cd51c5e06749df9172958b2b1450450f3803643ca2c4c9cd129616244bb5677803a03f2342c6852b8559d618596739222157c5c1567181a624eab37c3ff0522535c40883d4acdb0f6c1c7844cacd72d3c1858b20acd32d4c1858b24accf063c6f74ed3864e3b4ab32cee51639598e50489cd1b465762b2fc83f07de597ab30c3a31629597e6ae8423136e020c0c7939eac630f9cb18565d8c061cfc711565b81320b6c43656478e9a591ab2cc3f904620c7c1a743e78e820f9c7535657a376090ab2ac85324c6559ab29c9d511ad594634195d32ca200629bfc0210d024dfab28c78f2a250b26112828f0591593e34084e71409593665b8b56ac97137c915564993f618044f452f9863e4be4038564787f20c0c148823105912fe65fc8eec9dff1a0c1958efeac8b20fc5108f29228b10848a256438efe12743615641813208ec1bb563f886210bc7f9563d8ae25452b1dc10117c558e62478510ac6f027404f8452ac6b145c36153dbac523aec9ed56338092218ab18d07f1eb558be4cb804aac5b16d456b562ba44e0c7cb14c3d1079e05bcb0e5627ac4e2daa87bc84721ed589e2df8b9aac4b1d041f88ea6941b1a045065623907e186c30e8bfd1852588630283f310ad587e2808696ac3b0a440385261942623345048cab07e6498442b561b9956273439f934d09fa388ab0cc03f007a1b22b0bc8a51ba5585626f8510ac27170c58646cf87ee1b3a6d1c6e508f2368c0805145904e45122d4c5230b52118424f561187da113ab07c1bd033207aab06d01905861d3c33a822f0092137c990560b9bb22d32b04cb5b18162d12868c0930c6638d23acc75921a1581e2da8b74ac0b182430388d68237046c0214be397a22f8c52056038cde1b0a5f1c57117c523664a58cab24c6236463b56018ae203e42cc55ff92ce28bc1d9886d1c070a0c70155fd920e3fe2afdc3e506160ecaafcc57117cd57de80785e910261c7c1ea55f596620e1c5a455f38ae250aaaf8d5ef264e20fc5dc8b490eea4cb2af7c86f10d656fc3ba95bcabdb525c4364a1994322f32af5c4eb248157a60b7840ea93f527c5f252e38c724b8aaf3c3c909c217b2af2c431085e0062af1c32b07ae0bd40ba80189b930cb46e455e18af2278a69ccd3910d9577e5ce95dd8b722dfaaedc5770bce17940b784db00e157662b88592980b301404755d782021ab27f9c0171fe5575640983d6a43b0c9490e51578f1e455aae9c4e50f1a1ca2ae8c5710202164aae7c4e1003557366da83d505d60a72ae4c8bb127157165958aeb155e29ac7948bc0ab770b0c20755b98cee19e402155ab8aee006c0ba85ecaa632ce42da8b36aa5f0fbc597552988323f2aa82d4971785524600c9490a9fb2f0c8a88b2aa99f091caa254b1973a2db4a49c5b316fd040638b81008113206c04454698a761eba9f6c62f0c66006a983cb3d0c022cda90dd4931739362e5b78b810b6e2c4a080c10108d215dc6c585e49c234774a824d8b820211a42bb801f1c22362c2f5902128d12be640e8af8a417104c5aa501d904240728aac8630912482a708c1010906040423485770bd605bc6c5920b10c5378640e95309b1704046c58631090a2f426c5c7030e2a0404234846d04ca183c23c86e51b1612145b6945527be50f47048de1145e53f26f0c9cf0d2e42d26c5c4870201286620f8b4693f334a459f46a3849a0bd2132c57720423154aab801a84bf37844354213902e226c72141018e2e0404381825f14321a8c13284790dca084c38793ed0e2a4c1c6c58e11248217ac81089e3136a02344d88023011e0f144fc8bf30e5a28243d889cd10fa21749ba4d8ba90a141c97793ed1b1618c490d9154a60f1c0c38a82651432040410993ed0c1e1a8c37293071c22218c92091550c6252c2983c7030e2a099450c810104264fb412f8c55260e4904a6794c6a60f040412f8c550e061c541328a1904264fb435186e50bc2218c1e89307065a533e3189154a7db48ac2f0941c9c23) (ReplayFast.packedGroup 6 0xe445d38bab0eea1b946ec8b5508c21ccc6088757186e337c3e3816f2bee183c32b886b10e606943ff84472ce126c65d58ba706e62c9c3ba804d2692281c6498dd916aa11843aa8c110eae30dc0b781e92bee183c3178633265a5b141ce8b3e88c30404b5c932486e75aecb5e963d2c25015602a8bbf00aa2edc38a912d276e0dcc4d8846094e319a453849b1965e2f144578cdf13622d7266fcc3710c129c66388a610d2d11861b987152dc10dce02a8bb70e2a2f143ba912d08c24edc1b98733182250ec7cf95d9203603bc25c8485193e278c66f860f1bb221cc5ae8411283926c61ed82d486e74edc02a8bb70e2a2f1489681012d72218c1ec92ef05a9015602a8bb3276e0154b6a86e5225a11846088b29161e0e444148a09139a1ccc2e18b6b0ae23e7caec90d92036068c0cf80ef08f212142f58fc50d3e26c438f8219283a0cac1b94055a25a118453880552db2375e2b885952112576202ac6e50e2a44b4b6a8a71292e2cac3998643177a4d243348a09141e281c84789cd13ea23bc60a804f00aa016c638934d0f8e1f14b0c89ff19e6087416785170a8e11644cb8929130622d44718243093e0c3c1c5841d1bad422680d93be94e311845388715276e44b423096d50e6630440c096cb0dca190c8449349211f1dd45048a0f139a27d44778c8718e24d3484e87c513fe087c27b908ea11319a43728b13072220a450489cd1b46576484456cb965a2bfc37285c3163e576425c96cb072620a2847c517211d5b5eb6b8b0eadb35b6458285bf16155b662e285c316cd5b5e2e18b6aadab118408095d928755b261488dc8ad8f0ba4107825aad8757645e84f4182ee023a4dec8471e81118623089bd177d337e37296c8937b11845d98715225a11845de804d137a1cccb6149bd8e2a5b842308bb30e2a26f48968461177a525c02693b716564d245048a0f140e27344778c9319be37642a992ef16b15b0e59596cb269126f623096c717661ccc38787150dca44b42308bbd009a5b54b658571187a5764414848f090a0e04a78876b137a0b141608dbb849209da230d12d276e1c54b618bb7178a2cbcb6b83d91b7622bc16a8c3710b90b563ba8669165e2adc5398b5d108e10641858dd9145e28b44a689d91222259467989ff08c252241d980bb03fa0b544608931127a090c7f892769b771dd402686e52db21ccc42d8c11186e07a40d18b5d0cca0544423853f073a36ec5a356d98eea19a408096b92bb24bbc5b88b5d108e0c2c6ec9673145d5b5e38a96c3276e5b5c38a8bc5176e1dd402693b70dca5b1c3998c110eae5b645ae8dd92d9328bc51889cf13b227d4b6456d983d205bcafb81a50c5e18cc0738ff3052e0f54409832b0bd6139c04656c790c64edab61d12d276e1b942e496c307b25b64b6e87152d8e5b86457885d276d5b7e16182bf04ed5b1eb6c96c307b244b49db86e50b925b1cb6ec733182230dcb6996d52dbd5b1eb6c96c307b2013489693b70dca172408096b925de5764b6f87752dba101c0f481a302a205241c0839d020a20a45038c93182a376458e96c716695b7e5738aab16522dacab28b57071e211c18588291276282450380e1129625946498dd910de331c47256ddada21dd433482bf058628245078a07139a27d44778c93182a321c84e8cf313fe08ec13b839d1bb22c745a78b352c86126c20f8c272d3d5b66b61912d276e1c543728bb5165a19a41c788291412281c46489cd12ca324c6d196d9115e217460881a322e657fab6dc4df25dd5b66b6c885b182230dc0f48b5b0cbe183c77256d987b25ae49778b5b108e4c8c20c830b1dca0ed4407860f1f8d5b0e9db87152d865b5e4578860ad8f107cb4f56c3a25a4edc38a86e52d865b040f488630e665b1c7e296d32da93f16594956516ae0e3c1ed830b108e20a449d8a0901a625947e281a4adab013489696cb2da15b4e07a8f9eada34d24b67cb1f2d9b16d459056cb8eea1b945048a0f139a27d447796c98f8a14fc66f56c783d201ac036804d0dca05bcafb81a50c5e18cc07a88610caa5b141c088291412283c4e688ef2b62337e37286690eea368c66f56c5829e48cc9568325085e58a2b61c6e50b922bbc5598b2d071e20a45048a071296259464996c103025b0c5ad884708320f6c1858dd91dca331c1da88e50c1e054c64f8b6ead8707a40b781a501ea4232b60cc1110c55a6e1c78b28abff2e7c2df8b6ea647211c20c83db061657fa896d69b177e5a6cb608bb70e2a2f143ba8669276e1b9490388af2d7601b499196332c7a2d743998dd9145e273c34c821922595b0638a969b276e2efc97cd207115e5af4b5d4ecf82de3b3c97c569ba76e1c54b4d88af10ba2184024850f17c55a6e9db870f0e2a1b94b6095f92d363e7caec80f90202123cb5d885b0ed64f7c1188da32a72315c5079436ad834edcb60943aa25b01b4b1984050dca54e4896860f1c1e09a419183210a8509a6707806d2c6610141a7835504d203b40cd85430bd21a0c38f8216a64701b4b19840500d60c7c0b793db25f257dc17582990c5e18cc99156c1ad7a5aec81f56bf89ae136c25556bb98220404b5d8862ad7b0e8c07981e91da15aee903804910b65ae62a99614ad675acc43156b7863e5ad61fe8d092d6750d40798c10ad6308c403856af940a40529dbd3b71ec64edc38a870f28aa)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1e8c3d08ff30876207c5db8bad13b21dcc5ae86e529de0e5c18e9640a9df2dc45e58843176e2eb43349675165d3f1e1388fc7177d26c607089b0a243044406d91209f8f53bc4258fc72d422f42a77c271176e2eb43348715178a212c5e587352b1215748b58b5d1796210c458924b29de2884a088dcd122156261388bad0e2a2f145e5873516ba212c60785e702a65044a86cb47274b0c4442183e12496104c9d25411903e50449d496c511254e5655b8a73168e0c4420983b5076624440fb8ff108ba02ecae44bdb85f21de46dc427190962f6c2b8871504e24e54a868bd0a9db56245ac4bdb84e2212c38a93952a1a2f6ca76570d96fe30ec588570b973a077c5885709846a51daa86c8992d42584ca86880b0af2218444791dd2e124a4aa86c899088153b6a8694ecae1314d42f4570788065a52b61c38b168553b69ca94ed2d854f8604993e0adff207c21c8892adf740642f396f18586067403854e3a00e357c98f539584e2212c9ca88990cbe5a843d087a329c617a4b77c71914d15a8644c916b08814e56a8696a0a1cb202c1cb93950fc109d63d0827518221c642f48169033a439443f886084eb1e8c3d0885d10c621fc729923d255a010ca548274ad435a842f2871902025b0a45fc44d089e0b340d488beaddb58cc26f8728ac3f13f4b0f56e9964e19a459456a184e23f1c5e85695846254e2a1fc3db16593f1e2b885e7287e383c2f2816909be3044a834d11861625947e38d10ac27024c04887aca63b42a438c931ca923006c00b9490a9df1394b764edb8f423b6a9acd2ed0bc94c760b485e8a08f07a432e42718e1e09c24cac22f011516162728a0484e309c498e9359289e212c38a8271263a4d6437294ef2c261614ad8908d28765a540268995208e44ce0f3865ea08f20a41c0908d250248cc0f496d129e201c43d182ed05ce5b7c1189046932b1dcc40f96a1111e288451182f32736509421d89cf13ea005c8999375132a1f122c2d3590dca282465596a10c8617242c295b0ad43207c44782f3273610ecb7d5613a6b21e8429785390ece0404b7554ef90961c54138931d26b2190c37288911116203440f94ef2b62584c414908d28760e04b4a804d2e065c040f48ce300e25b4411896df069d584e2e48584a9df212c138916b263a4d64607903ea6b3327ca77865f037a4d62ab7c81f111e0bccb09544b87b624ea98ecbd10e2a55bca25931d0f5a0244a1f531da63a512c40596f0a897212c1388891289650faab7c093287d55862728a1ea63b2f444258271111e222c179931d28964eda98ec5710a6a1792138c2712d42513a740c311263909c6b5095b1207e212cb7796a12dd21c543728e810f4621fc43b827110520e04846943b2da24e54a5d9530a9e352ec8ff5395aade047418e923c84e3190c37285c91412283c4e68cab11de1614ad687a30ee61b9433480991b461b0c11d8499141a5bec9d18377247a4e5413880430d06085c39295609d03212cb7786432d421c5437285c92dfe2024405880d103e16144149437070253c4b5e96f9069e08c47408070adf3309415c840c8b0b5c1450496f90b095c165318ae317562d546428b3e8b0b32ac4e68669190e1612b7fc84b2dde5a84b7487150dca224cb7f8829211a50ec1c096d1009a5af4b8097030cb2383c6c184ab08165baab81d701029e48cc21c92acae0307040e5814eadff224c3218a0919565be4b7f8a6315c62eac5aa8c85167e383c9d484392df55bfe65589cd0b9219a46438e0f2e025bec21c8585adfe32acb7b8b5b18121612b80ccab2dee19a42e481c70876179c2ae89771c761614b7fd6ab2dfb1cd492545858cd232ac4e68b5b159e4ad466288550b0a4d32b7dd31f2266492ab7cc8432afd5bde429885707c24ad2899c017003244cc4d756efad422f42b55d4132d562d12b50d6ef2d42327ab7acc57141e4d22b79c5712de3179438c95d0ad4350fc0de96a0addf1c5445856ed8a9a024ca038d8303321972b75d2df28755ba6b7596e9207d5bae38a96e90ece040404993598ae24d6464f56e9909613943d0871501265b9cb728a1eadcf01b46c156e5901e303ab71cb730b6e2e12b70cbe501155b7633a95d2a9c706f40cc94e2abf7210cafd56af89ca5abab6cc7491af15b5672b95d2ad970f844218cab12ca492c1d9873320255b1621c8ff2ad570c444bb458589fa0abc0ca89b70b0a5aaab5dc019003626bab5cc773261d5ab690d8bc0a61f207c9874c47988e207c04980950f2e10f4448567188722232b09c43b251d5186a30921b13154ede00b801b2aa14ed621a8eff01194a5640f9294a6b350242cc4ccf82c6333c17e42658d02139c13252f9901a0d428b9c81f111a4b8ca124a0d8aee2832896cb851db232dc5a750d98c764c62847c4372886006c844c01713f53f1665b8b5294c322049ac85ec859f23bc4fa877901320b3c3e349b181b62982425c055178601543878bb1177619a438a8bc9179a2afc53d8afb276e213437285c913621ccc60881811f8a2ccca9f93491afe282410f89cd1b464d34aec8b7514e211fc06d830f0aca017c49d897707b6212a7e2d3b70e2a01545e689b118224be4b1e93b493630404b564461835607821b9d50b22e5015602a870f0e2a4edc5d693f517521b941b98b2713622c341c88829141e281c4fa8c93161a) (ReplayFast.packedGroup 6 0x2dec2af8ba716aa0f84a5e8bab10862b8c5318e5d04d21724792889d17625724a75886d259a56145178a2d0e761cf430489651186237c485893d2e6e5cb459f573792b20c44731891107663fe4101824125ad3c9672e8269107a0e7c1c08b55167e0c4490583a9074a2c345938c3b12b23c9279bd4bd1cba09a479b8b572e5252a2b99c81b073620d279bcf3704d2497479b8e5d04d25ccc1d488392e6b202c2f285e708164f2c0268e950cb2131ab99cf3704d25cc61d4883c9e6f39744219693297a09a479b8a6715562b9c5da8b7d161e1cd41f08855144225646b6904b16823dac44e8bbb2aca5cbc64d8b28ae5f0f84185964c9adb0c441c48d6c9e6f09a479b972d9036328a79bce5d297a09a479b968f170e5ca640b889d10653cde3348e5d2d2652f41348f372e5a22744168c9b2e515cb63349693297a09a41d29729102e20ca79bce5d2d2652f4134883d113a5ca441c880b101a3cdc2f3572b881612f4237853109555ca62af884325762444510924b0e6a2f245898b45249e2cb2b49d4bd1cba09a45a68b6b16d22dbcb4988430dce19a439a8b7507c2205c44e888b10aa1dcc5108a23139e27644fa86970d861f1423c84990a7e12f2b8bcb4f2ceb16dc581559796f616dc58654bd9cba4aae45391b0a1871064b264fbb89aa430c1da4e5da5562dcc72e8fbb074a2cc27ddcba316be3eec1d48b169f773eec209839f16914aae95594bd1cb94aaeacb8e5d2cea0ea49555675ae2e59d4b948b98aceb5c5cb3a8b7b0b6e0ea45865675ae2e0ea433486012e562cb458e8b21149a210cb3a8a20ae5718042e08b0310860c2c8f95717969a2da45b38b1f16de210c604839f0752289c74d971716095ca687c8b9f2cd22de459286690abe44bc6044e5d84d2397440b8838ab2f39741348ca8a8c35184510959712213ec67d88a2ead532e8c5cc8b9b2d522e92b90d69316d13976b918e5cae3f2444794571b9e52256495c564d871a037ca31d0691e51397672e8b53174a2e8c87c8b9b173219a41f08b6716f2157cb26880b1036179c59e81530622518c73156f1aa023484a30564d84d220e2ab3c55f22ef3b944de8a2c9cbb39745dc8bbb22ee5594b268ab51436324c6738b7c9e6f03f41a883531d3e5bc272ecf7b04d23cdcab38ed91072202c40d85e702a63972ab1c08105f93cde1348f37107147aeab18a1aa1cb0c742bc857723d643947264f37ae3e202c40d85e702a63cdcb8d8b609e6f3cdcb9083e1196e42bc7314e5d956a18049838b751d360c4493783e11cb903f6060819b01f95c9e1d48838a4bb206c92e571fae3e2d32945cbcf29d24a2a8f9d57d144224442af91f2ae4b09a441e972387524f92b8dcbcf17622d2c7e78ab52e355c862d98b38ae3f2dcc5ba8b632e3b186495e571b996e19a4188912eae332d3c5b18b791f762c1ab8bc8cd20615056a0a8b6eae2b06740d08e350bd214a4330427190c209c402457138342197a9d1d3a3169d5576451886110ba0124284850d2aba5b9ab88c5b3166d5c3e45087e8ade716cc5cd56e396d656945cd4a03940647b2ab7c88b0f4255bab62d2ad002e5062b5dc5b7162d59d6334855f122216ccb34564185de096ab0acbc70eea2f3aae4cbab0eea2ec2aa0c0932a8156865af8b73179e2e8c58b8b3129d23eeaac4d6e3162d53fe5ba94ef81ba2e1a134c71704d151f600c947c98f7010c63d4db985f636e26c1c06d00de137c9ac8d829cd339a442954a9a72a2d82a49d49317394f9e00b96baa74716cc5a95395ab422d6a985c5b3173d4bee2dd8b0ca1cb081c0224fc794423a9a613d4ff1699135e049806d09ae360a4efc1c10cc512ee18886690abe23d4403909f11de11fc23e86c30d8a3a1424e8241184e4c2c5fe42758ae21102138c76310b909a63878271177e09c47e38bad0e2a2d745e28bb710961e843d1939525f6203c40588130aee15c42bc8b711706278c13a9207044e21fc13490e518224f9c5a381012c660f648f083110826137cb0a872f0bd212ec141820f02a609dc1d883810746259c58a8959187509d64f181f317061e8c3d08ff3034e1dcc3348b5d15e62adc53986e5165e0c2c1ed8275168e51bc20994ef2242234c36189d713be27344a5895f24ee3ebc8f6821914e208ec399821710c6394ca5452fba72a09c47e3884b0f461e847f992fb240e21dc55e963aa5f756241388fc710962edc5d6871516ba2f145c18b2f07b60c2c3d187a11fe6069c3b9866915e62adc53986e51c1e179c2f292fb2c7605a40e284df0e3207cc9d1807102022d1ca3782a12bb2104ca778b712242234c68f86c308fa11fc4eb88bb12963ebc46d5589a72a1cccae49588ac77383ca9e85e6ab93212c90388992c755626399810104e23f1c42587a30f423fcc5db8bad0cd21c545ae8bc5165e0c2cac48e0f0bce4bec0a981c52bb24e8c5b88b472ce6104c4b3947eab132e0c5ae8b2f07b60c2c5d6873302021cdc39c87a30f423fcc0d387730cd22bcc55b8a730dca1ff470785e70bca4bec0b981c50992278c0f993a3168e51bc20995d916e24484a7788d30d86275c4a592771f5e1a5446d88f3117553be17c8241089a026463a896ca747207c9d1923ca72b09c47e38bb7175a19a438a8b5d178a1b945e588430e6a492c1f08a2114362f6c4e78963198a1a5c9ca96f31096)) (q (ReplayFast.packedGroup 6 0x1c22e7c03d0b9d47f604f91fc9ccf47dc7334a038706280a9f8cedb27e13bde185948693173bdc4c5535fa6be05f29eccde527b14d0e40f9342940347dc5004f9b908e3e6a5edc6e717b50b3e37382cea28f20448a355cd863e5732a20c09128815d5ea7c95d8a0db006c836540b8cfe502a6a7c2991a9d4e9e04893a6a5831c7c960406185320182578c6e915e1443618f910c847b19c411e531d8c664c72623c897188d3016a388c04a633073c98c5465901e5192a22c32b2889176642085d8a4fb207493e52b986124ae28d1c56523454ed63d193b4aa0b1ac4a82559f9042567aa52c30b29495086421942097db0c845f653a9903e4ea21dbc637076d30f62ba8c3c9afb19fc6be53098cf24c22b50c5710bd54c0e40e93029e031a0c7805529875a54a29b2c6312d413c0e4078f0297e320845f8531186424d92670c81b19c1382e04a931087870f0c705543390ce50ca8f1c46923c55d561858601108644bc6c95753813a027c22a4fd38e9e3f4aba8c81f1da6092421c936e847b1de411e86c4ae9f1de48dc86c4ae9b1ddc5fe56dd88421e04439555d85fa1142890c7472db93dae0578ff4828f09a40a38f6b114644827b5c1472aba3dac134972b27c93ec6423830b1f615cae1d488391012202cb95874f0d4e1aa424896faae570ea4b954f9b883237647cd947eae5720e440585e525425caa94ec95925762c7c59b92b91ac2041494e4ec590b63b14024573d8b662c92804cb7916722c1c1c49008ae732d8c5828d6d166d5c965c38b6116323f3c5a583111fee35b2b8ac5090ed555760a3955d114652c2abec53109893ec620c8dd91f62560aa0ac419282955760a397252aba218442e82c71ca65c5420351218882202c4194f6b828e37f40a388a104d23dac0a388a11a4e051cb8792bb2afa5a4ca94970f22415c665908b252e2f16ec57f5693ae2e2d32ac1d719164155f60a38269102e3632890cb4316da2cac1ed912116fd3a3e7478b62aadf356c585540f8a121a9a961c2352a7135be2b58d6ea4db19d47035225845e48928f5c6c106d146d611a92230d56121c8da51219622312e06f838518953976b798b6a828f397413491eb028e2d7c5dc8b8522425a4c5e792ab2c2a376451789592e7244966b6957d162d44860a38bb9170a2dcc5af91eb04d22cc418583db2e9a448492e8b171ab6252464991252b062f3a892c81b113a55bc5e0512196be2cc41ed830b16e6157c5dc8abb16925a4c209838322422f3ca199583145e28d44a68911119a389c8d388b2828f09a40a380a31cba051c134912524da2d62892c2691cba47ac0a3969325564494936c675074a488c4068ccaa24b2db4a0790c3956a2f0ca4b8dd9259a28bc3998b4306222444333910a9b0710641f08971144228bc226924b10da0bdc39991249a230e9c41e414784d25cb40a348cf8b6e2bfa06ec0dd16e9051eba6974f156a47ac72e92bb1a22051c5278acf16ae2a4ca068b61163a2cd420f90c2828f0f8433a8269119e051c52b8b8115ae2a6c59c8b21170e1dd42098383259a3ca4399894d136b1aa410c9276919f0f8433a92bb14ce2aac5738b6b16522eec5a0972f2aca0e0c5878f371e520ea4082894d24ee0cf410c80d30d52052c0f490a8828f19d495d8ab50c8609a42e488cf0abe051c5968a4715162b1c59987751bb24b34ac28a2f0e661cec39e860912221aa470788d70cde19c411492c31369051e2e48643119e157c1f092bb156a09a42db8e9b1016051c20c8d830eea376451689651f91360e5378ab315de430c5a2414784d24aec2e48643119e157c33a83e10b6e3a6c4058d83156a009c5e48b4b1f962c641c1912124da1ccc354823300e2179c0f48e9d2796051a936c38307c2492c93693a51442286c51380e11222258c46686712e7a0eca74dcab51d361064b9395359602290c5438ac321870e0c79489591222173c8f64e9bae4e2c62467c3e114a62b4c54b8b75163e2cdc74d8b6f0eea233c1c18f29259a14044a6873d2a6934465ac974d2e9e2dfc595826921860ea441c880b156a54145e184191bb23444516574fad2647aaba6d2ab23d55d2e95d8b63169e295c56b8a9b16722c845c383e108265934b988b06ae5f1064b97574987060e2457f50c3a576430c5a68b61163a2cd49278b02a1870f84ba4974b14962b2c5478b4b1636430c580574b962235b44ab894b1ab62caaba4ca5315a62a5c5ba8b1f166e3a6c582810d1e6d47ae8f58f7eae831dcc3e5571daaae45b439751eb84d239748f593e52afb0e9c90dc8391012203491151ebae822ad41348f3b23d622b469397471ed65c7495d85c12e9147aeba08e5d04d24f941d4804d1a4e20e440491eb0e8e383cb6e86a9095608cc26287db0fda1cac7e892f4a3d72ad48f5921b2af95d261f08a5f15462b7c59290c317495c765858b0716321804b8e574796ce2d8c5ba8b1f160a10648198f7119cd5d161d38e90ae870e6c7485741902e3974b91d7231d215cfe0d281c103dd5cf697488beae77402cb8dc3a91d21402e74d8b37160a0e245b38b63166e2c148058f2592aa35b272ecf2516e62e142af8bb9175e19a45af8e5d04d25c6c5e794332556560c5178a2d122226f41888b312e73028c5a45737903620e2b8dce5d2d2709a4b9454bd874e20e279bc31107065c6a792d6931e6e) (ReplayFast.packedGroup 6 0x157ca09877510e228bc96d894d1ab62c1aac2c8472adf1c5c831d063106537f6a9d830b121e25dc4a48a2d06164b6c6748dfd2a52362c3ba8874aa772dd45b7884708321dd443a8a2f12b24b6c95ccce92e7144b64518861065e217416384072113068486949b585aa1604318862f0c66183c18586430b92371c4da8ad7170e295c54d8b85108e4af420c83db0c0e18247728a2f145a25344888cab12ca15942b1858709aa0ecc1a088db03ee22ea831c027107937f66ad8b18936b157c1858dfd07ca210c487897714362524516924b2a761ccc69b917717862f2439a8d5b17622c64640870b0cea26d45a54d37914e1c442ac8d369f77356c5864f3b860242226e3c30b15a6294c5ba8b7307b6211c95e8419257e3b942808a2d195625947dd458185aa1604b7191dd0c7618e440b86690cce418c6e38895225a2dec5bf8f3b26f144b644a88170cd2199ca3085b317322e7479dc74f0f46509c4464dc7a0c63cec40b86710cde19a440187fb0b924f94ab78a5715362de489683db1442286c5138dc7129a25644b188cd167249dc95c8d6108260e0c8d281dd2b1a5612ab7d3e5102e19a42d9971b173151862d990f2a0c719a45a68b6d16d24f948318b7328bb22547b65063902e418a2c0c5812dc550565168ee4a3bb4dfc9f250098bd603348ee4fb1a1e63a662d993789513005c00d8e988b03160479d46b3848208fc544458185aa1acc80485811f624dfe02687171e2a18fc0e681c31d293ec61978fcd282a1dd47d8458185aa40242c093e526fe3d5c5c25425912a3efa9bfcf57253b16cc5d1528ba3de4a5458851f387060e3458050098c1e0cbc8048b75108e3b94ba38a2f146a233494e900b9036371a804c58116e64f947abc8951a4d3a6600c89fa9a970e0c93b833d043a3d5a359cf3b05aa1acc2c0860f0c8e352c6fe88a11a4d37f65c29567179d352e1858d4b1142334c6fe94672e4a218473083d9145e28d448888cd0abe40226a5d28b17451ace2c086b316e5307e45093148d6737f45b645819e761acc4268c1f115a3a64805858107523b7260fc6b3102e307c805971b0b03210c18591f32826157c5bd8d4b0e6a1604a2e51f390860c2cbaa890f173e2e6450d8c08983f18e440b884306161acc5b693e520c62dbc5b487350dce517438b8d27009a11e443e84c3098e307c8b9c50d0ab5443e00c8327284a443c40a506399025cea359cf3b0c1e0c2c42186b31d32418c2af89112eaa28bc7728ba4a0c7213476c92bd170d3a66421830b0c1e17245ba8ad316c62d9c52992bd1dca4afc20c85010c0a28bc5168911195625942ae856b284213540a988d70bd62414299906302c51ace35986390c763a6444d8d272015422638987f0a017210c185884d065e402c2af8ed923e62de2805c3e110860c2c4879755129255ba74cc89b102e1e2c4468e991a4e402a74cc78b252a45cc9cd90888d67210c185884d28c10b560a38bb704d20cbc35982d50cd22eb45df8fd32032383c72996fb0452578216ad75d0d66051c5ae8b8316e2157c5db82d5175a1d645e28bbf0e9e29a45e689bd0eea380e5168dd885ab5d743598147176e2b945df82d5179a4d9444c87a30f423fcc899943a85ab2f145ae83db065e0b52572c8a523611ace0a38bb71d322efc3348bad0ce219bc3338b5d1796210cbae8b8316e2157c134943b1c062f14359937f030203843048827215228844d0894d0b1e2b947f146b38cd22eb4150873d05f641f451189f5009a1acc29f865d098e07a424880708d671f3435987c8a6ff2f145e583db06162adc5798a7326fe2f343ba92cd1bb21cec517894d2ed14dfe5df8bcb10860f6c1858ab714e617249bf86071aba288450d894d12b2258cac689392b0a3fd495c8153168e0edcbb284e50bd15d96a0887a31fe5563649297671175561648489391ff23fd29bfcbbf1796210c1ed830b156e2bcc53985c92ed2230c46b8949129a242c49a88b5182a258c5108ff5015621540a98ff90e664ae476d8e0f168e278ca0883b72b19380e0a38bb71d322efc3348bad0ce219bc3338bcb16ba0f6cbae830b16e22adc5798a7304d21d1cbb2937f179a4c8c4a68e030c0e1824bb44e03883256147018ef6a6ff1d1c0a38b5d04d25d74bb28bcd16e22bcc5398ab72e5e2c5489082a126fe12acbb5c5591dad5da646b88db116a2494bb3c0db04460d02bb2c7472ec7227c3c597618ab21fba74cc14716ba2f2c42183db2eba0c2c5c18b710abe2edc5798a7304d21724487880711ea286c4a4894711de356c58a8855196e209c280858d067a0d041c082190562230c46d804d1216249413e96870476088c39a8691178a1b242ac8e98aebf105ca3f575d828e2f42badc739043e31c2b26c3ef2c99521e2b89486a42b41f490a543190ce50c2619c3ad18654fc60b993f0a6bf00749af53d9a55a4f62550c84515413eae4518faa98970c246255147865a451a9d3c1cf274d01861958060acdf1d5cb3754658d0251922ecc5610bb1468e18791a2aa0b1ed4a824d7d904235f2bacc8a50fd153863cd8817113a222c318867b0c6a22340e78ce31fc249ec1758731284e142498953d586c6044c08893d4a5cb47dc97248e58a4a23928a2c83f22894e761c6939c9b0720fc6c14f37883e3cdaa43d4e10b254dd600d9374a42b210c90a4ecf9d9e))) (q (q (ReplayFast.packedGroup 6 0x25644018c390c5e18cca948f3b0d822b5c52b8b8526f232dc92583e1104e13541658607149a0eca360c60f0c623b945178959100230e431790c30e161b048928b488d8354a43078ee5145a28bc4d3895912ca32ac40184d51002199c30785c9196e492c1f088272d96181c39983b3076a1ec413294c70d52054c16585dd09be08dc117820300e2023449e893501da02ac19180d1121a04140b185b100e61b0446b92d71495430e5e0870b21853d4e7a9907390365d0a7a9cd37028e183c43a86311dca28bc4ac862f1e763d4c5c292bf0e662dfc804c6750e1a442a7a9cf530cea157c7728a2d195630e479696ab12ee292c5658a8f16920c6418b8cb72496209c83e870b0c0e1ccc46d86a7298e22ec23c84c92d053d4e2af8f2d16853ceeb9c83a70e1a486a69bc70519bb229c1d2883c90eb051c3188bc30cea0e9438691b48b0321c40a386310c1e16045b58b7d1776157c43a8bb91146279c9038b4127be3cb243acb6b174e051c3188bbb108e2df42af86330c5e49fc5738a671556183c95e92bf0c0e182439987350e82235c5da8bb3114e5944132808d19ba02ac8a08f528b0321c40a386310c1e34dc2c0970f1146217443092071cbe01249ef94670a1e14345e1949713ce21d45bf49e7914621840248c4f240e051c319881b07363d44872900890eb157ca948875145a279cb554d239016348a4f3d52910ea28bc4888311167e37d424c92df220116060a386310c5e18cc3078581170e2e145bd9379257e5a3c39988a716fe1e3c79d4581828e18c461c8d370c5e18cc30785810cce200c334866f0ce24f7c5d78bb115c6298c55392bd257e106477286070c121ccc51682651956259426a88db00be22ec4f380ab0e8626bc3da8321044e551a61cc843108e2f3a2c0cd370abe051c318860f187241cc2c052b98f961cdc2a350739036332a2c0c58120e63cb45a4858b167d41ce5e78bb116960f8439a83111b0744bc42a4c399a6e051c318862f0c66183c4538cdd1b06157c79691ff18722d226c1c8a72e4a1c4c6884d37828e18c43078b75108e34dcb8788a316de481c8518a2f12b2349c95c4d37828e18cc3178a890c622dd43078b732e4230e695f87331a6d21c60a386310c5e18cc3078a47158e2ca458f900716660b2c4238419272a200c33896e91656360c61c8b31165a3f741f092bd257e21c439e86070c1228b446b8965126a41ca9cac1470c622ccc590860f272a2c7c2af8f2d163632044675395828e18c45998419108e2c7c2af86330c5e401c594860f164e4e5459888a3273221d4517891119d24aea9cccb331656374c7ee5395a57e162c3998d37165926d64da8bd09e5b211c1888f2ca53b08d438786ab244a488c2439578a25b08d49129039850209f4171825a9f2f19d481c4f5396ae2d047a9954e9a574a745b949b580aa26d46958f349d370e947484dc7863a488a4dad1dd028d16065e488472bde5aac51642d5a55e2c1a02ac0dd05aa16043188bcd00aa2d745b88b830abe2edc30789b50cd219bc3388bad177e371c3a7826510ba3bbc32a84c5009a50e26e3cbcd08320f6c1858ab715e629cc5e592bf257a3b942808609145e28b44a68cab12ca1354bb449b5a2ee2f322c0c0dd17a109b61ce939881bb0b5430785810c6618bc31889b50ff6200c06e8b57263e19a4337867116aa2d646c18b5f16c22d345678a4f152630e45ad877510d628bc516894d195609b26c1c8a31ed909b61f78eed104e357483d85012ed1037640186310c1e0cbc06e88a310c221741ec82c7080e06841368b6b17763b94517894d1ab6349c587426d900619a46e38d831146434c74d874f1a4e09b274dd5c910e228bc4a68d271f75371e5b6874f16d1360e7cb8bb081bb200c3fd86310c5e18cc321860f0b92371c06e8a6715ce49fc5dd8bb90596559495e92bf10de181c3048a2d1956259426a95fb149b237c49e820281bb19a42e4860f0c8618c46e3832f0812200c40086670ff618bc3198d8301ba3b945178a2d0e2e253465589651d36195c32a8a4d225a0f6c6ad8b1719020ea4979512d87ca492c39986a70d52124409b8487043208cc11484c5068201c402080d31fbf05b40d24a4d8ce219bc33488030ff60cbc5d794eb15c62a9c5318bab149a0f9436784d50c0e5da274dc717065e20f4693839f2a523a6cba58b849d375aec2db953481bb2e1c5e78bb10e1603742db8c811d36009c6938dfd809a195c9194d838cd2199c4538711107a37f46c1826b0e661d1c95f8bc084d7229c388883d0ab21fe413586a89b070e043348803175e2b8c5538a632e5e360c50a89590b9f173c8a94dfda7122ec45e18c398e8e34da4dac2d50b0218c430789b516d62df45ab9567177527be3899730936b0b542c086310c5e18cc30789b5169e503498f82cb16c22d341978dfd1146217443082c7080e06040d0873311462d845678a4f15260cbc869866516b614fc3ba8c3928ce1d3c5aa86e70f8a27cc4f789cf13b2324c34b975b2c86425c7ef4c3990d628bc518891113ea4aec3e2881b187137f65af9433065e37f45ad93950eea1c2c4358a2f12224aec92e96749bfb2d7ca19832f114e34dc3888733107a3bb4510891125760e84b3a49b585aa1604318860f136a228c42e8861058e0f6419784070342068c89688a32a760c2cac28dfd1f9e) (ReplayFast.packedGroup 6 0x25647eb8b3d064a10cc7c98f531dfe27a27ebc55f06120e0c8c5890f067a239c337867121813e663b987751f323f5c5cf8b9d0e8e448435491570e521cac87982b702ea29349e98579065a344476081cd2939487616982df05ba280a712cde500364ab48ff921d1c494dfe9878b449c0b307c9ca937f17923814a4b537fa72a3814a824a6198ca1cc4a388a609c0b1d3c33a870b0d4e124499247e1a6fe28bc51080b7281a2c9441289b5079a1f845d293951746504c60347e1904a26d41e6886d083e2cf4208881b2e360e7c9fd824d064a206c1bc8ed30fc238148e58d132b724f04a4ad119053950e620d82f908a54fee40d832506ed4e665e793fb26594dfe674973d19d24e643da9439016e50345d28adf1546297c4ac855f25be2cf418485cf0f562e8c585937f1ee951d624d9602a8734fac05b54138e662e7433a90c31db6486c87953ef90360e7c748539999d25cf49f79398a81b16cc67453ef99d216cc3238b9ea73302dc4ac8ce90abe4f942d98a5f15462b7c5d28b9f183e2e8c2e78c811679173e18483830b9e3ec2928c63b20e710dc447505986122442674c0b7104a26d45b58b1f20e633a44b88a21145e49443bb877516da2dd433a8817272a41645b98a6516ce180c30283ef2e362a5c5698a53160a38141c681df1dc62cdc22a841d222d49465b38b1f24a22dd440b939516e60fbc5b690c32e362c14771841100ce4e62928cd7524a22dca674c825136a02dc8398ce916d61dd49f58b74a4a318649288b6c99d302dc41289b520e625349f58ce90f6a4f949bf8b6c99d31c2c5ba8b670f6a2c7c5b988ad07de35d441f8a2d19563bb4a4a87330cea1aa410c927719d22cda702ce05073e1f829f5c8172e4541663998b6d0cea430c76d9059273346d45445395912a3c1a839cb1f16ce2dbc60f8b731e6a2dd441f861920e6288451791511dda49bc3998b3716da099440d867520123e4cb24507396de307c5b983ef0e0a2534839877316da19d43a3912122ae1aa4394872b1512086452692770af2381459b5073a0e62d9a96fcc8127c941ce5b78c1f16e63cd45ba8d75145a32ac8a88603107e3adc776894d0e0a1a1c839873307de0ac493b8b6d166e19d4132881b1f261aa411489faa0e72b4c52990ba9e6b205c109889b25c64164544863b1e7902de79a92df016e3cc27bdc8cd08a502de05b939520e64e647bd53b589be592c9da5399a7324f929dad24113f94e669bf8b7ea72b4b7cb7992df016e41cc41289b5272a2e941e68717276a28bca18841f27314ed638b83cd0cd2157c488830927335cb459e53958b664b7a9bfc71726fe5caa96fc0b720e63dec41289b516c62dac5b38b6916ea2dbc3ba86190dce19a45698a530e2e2db49288a2f12b227644ff964309364a44b968b36a5230c2420f838327a949469968873166e104440d8325073e4f6c7a983791da6137c9208042a0e73dec41289b5112a217466f94b0a0af0be43e34f7b816e20944da8f7b16522c9c5988b2d0b162ccc59590c3211e486c8034f7b816e41ccb5490571ef5486e21b91b4a187430c1968177232146d60ba941d224b024431d96e121cb139cad550c38f460a5c9da868109ce1cc2847c4e50f423194a3a5073902e1c5cb9393e4a0b310d48475057ad523de441f93eb0c02415c5d393ef2b9236c48a85057ab4a16ccb474ffd93b22564184918b122215a42b588d311761b0c3bb88e6816f20944da80b719db228490440b79e6a3dfc3238f79107e33b452b8ad715363b6405b8b6299db191c7bc8ffd19d93cee272878d1ea631940474ced8c8e3de46768825136a2dac5b4866916da415c272878d10360c946328f532482023a676cf35104a26d43238f3b0c7e07340e7860f19da3dfa79fc32d1d82446494c80d099db3de441f8ced1db22d8c5bc8d5d1436324c2e08d29160e2ce440d83252b0d33b682c8f3f2de6157c33485b314be2a8c56f8fb119da2cf282ccb6b16d219a482b8ced903633b282bc3ef16ce2a5c5698a53166e279c184926f083e3ec46358605145e15a42b5894d1a953cee79a8f7f0c8e3de441f8f3b20ae295c56b8a9b1db202de5be8b7916f635743348a211436256464985c1160e02dc82c8b38816f20fc184841f07063ec4758836310da331c05b8f2ea0af3cec3238f791ffb3cfcb79855f0cd216cc52f8aa315be3ec47fe8b3ca01321bc43584110ee63bfa7fec81b0b6e415c5854fb1907e0c2420f83832e3d3cee3238f79107e20944da8b6316d62d9c5b4866916da3cec40d83251ea63ec45168cab180e35743998be52c92594414c84312b953ec641f8ce71aea10443b98be51dfe27ea7a9c68124a13cee5b18b670c3220fc59b89e7061249bc20f8a2f1bfa2f9470789110e6659242ae8d112ca137f641f8ffd180d34de7d88a889a2305d42f34a4d89ce0a6404549e796c62d9c5b98b3716ea49bc6909150921b5a3c5bd4871aa562d222c0d72116e9051e0a386330b022c745a6887120e62d3c38585b716060e9c6fe8d1090e3051c3188b6116ae183c5aa88712e1e228c4f3885d16b621849038b350092519c20f850f0a1a37d424c929090e32d5c5af94a90d831c4466e4581828e18c430788710b0221d43608bbb17724afc3999009176521d645182708d8341cc7a98d37028e183c43a86311dca28b44b28cab145e)) (q (ReplayFast.packedGroup 6 0x48c0e881e5223a20cc32c90d12b661244b55d6bf0979158eb47924f0c5e158ab47c6332825341e1968d068ac713942b1568b99021c2c034804d2e620ea4b4580912466195c5f2812728315a2e9b7825b04523a5c8f08280ad07489c1df85090bd159f61ec9675907e21bc6908ea6ac9b20344049649852e1da2b01c16f1a6d29360ba8be52b6643442f38a4d101e1caa566c83f1599578615f83ceabab3a3c70955cd858a08e2adcc2892baa179aad5c091012a0bb494083d7079e09ec0b795baab4f009c599556796ea2e1c5a59567166556965c28b731662312c58b558d85ca1fda144cbe505260a24aed808ca49f4a3c9bc8a89271247fc8f7924f200d561e2db9546ab0b19d414890a90e5d55e64518c50aacf312c58c556591463c1aaaed5350d4e14240385553907e34e2aa7d5470b6e24364868b7ca4d70c249355547961e2c4c2c58b0c8ac7383c5f286752b4e158c2f4553b806a113aa9ac6ab058a1a9a463d497118d50360ba940d2b6554ae872817517ca50a42f39319149a204c6a783d4a93f2d2c4388b40a93b0c241c18564a8c32cdc2db8b00a82743940ba8be5283a022a872c09101264392a06c65d0a0a43429fdc8a310c22174977850d0cb54f465e4873517614b465948b3316624b4459353c180da01ac3b853b594d62abc5758c2aa733298c5538ae318554e56180824d04fd49d633c9274a6af59f41ea52e3ad5a215a816c32b20594a6e30094fca4a70c24b26455b9692357458d450b898a130c285855aa3bb107c1b151b7aaa63c7ca8b8872a36b1c341d2912ca35f359458f51819bca4dba73ac39f1ce94306261846d251940e6192842f253535961c18d649f3311141e74f7786122bfa081c1a302053d4e1848b2a9b8356dc6e04eb1909a20fc6d995f09b3f0b9c13f4d37858e103a63dc2c32431314666f885c9583010c022837a94c319d46db85630bd527f66cf886c8acb417442b420589ca51c42f540b7816e08122b1c16f2151081633a875109be2984a3894c6816f1d44b254069904a26d403480b716fe430c8478e4d224a4de205bc06916fe01a45c38b7d016e20944da89fd1db22e145608b7b2d1e3b3c6288b39083e2df45bd8669107e2d8c5bc8a9b15ae295c18f83ad074a1c4c1028ac925a6288450d861d0c36273c4ac8c9310da1e0447388ff0ac6244418a831327ca22ec026847d2072086434e4563883e20142b2935706d2454c143c389022d08162c58669107e1cfc3a08c7b145e28b44d08cab236e215c41383d911b6235c8ed834f126a034c10c82050b1e244423e9010840b23fc4ac841f100a158c45d823f06d2454c1028389050e01f408b4c7b883e20fc4368cc71d6234a43c0962317fa020c5138c29128a23340ee83f32ab9314641289b51d9e0c7c69b8c7a958320944da8f99016d27f66288f530d0227f42bc8ac09e6b0c5445d406980d23dda6e0d49710e501a641289b5016e01a47678dc1102e430c79a889b1a4a4b8c31d94609d9f0c7c341829921824f443c6801902ea0f54b4592269b8302dc0348ecf1012370279dc86b107e3cea69bc681101220944da831f1a6e46042179368a303527c218811f19713b3e41289b5016e01a4860831f1d9e15e40bb949f27ca0466074811901a13b3e41289b5016e01a4860831f18f63b3c8c050c18f1e0a5c9e84ecf89ce02dc0348825136a3b3c04991dd2b553cee9cc8b489d9f006c22296d500da58aa69bcf3b011a022c69b4069904a26d403490c3211e393489290f30b662a22726d0c30032510c8da4d23874a1c5c9b74069a18220944da80b700d2203c340868315825aa42d9858095830c7c1fe8ac12d923aec022808d0116010c9294ac19a121d547674069a18220944da80b700d2007414c8c51115a46bc41289b5063e4ffc1d283f907f639346128ac11a46403a2c0c58116d546be05b90c1044e01a2628c3fd17d901a641289b5016e0c7c63d8f53272a01a41a78355074e03f41ea8db505220a5c22291af263101a691383f909be46bcad1857902ee31442f68069298d4e5641289b5063e08c48d795a30af205dc628939500d218fca638ec109be489a628cc510ee14e562bc900ea35f139c2bb91af0ee2143c70790211dea18fa8d7c57709ce36da7a9c31f18f60ff490393b5235e0d3c1d3882d01fa20547a99395197d4ed618f8c7b07fa0c7c1d2823106a25adc68480fd0eaa3b3c65f8577272b516c98c844498f7206c7c98f53008a31ea96fc63b2dc144863ad8d04a18320944da80b71f322db441289b5016e3e647ba4fd780da01ac3b64f99863e19d44f44e058cea0c7c117966299d3489c038816f2b99298633a875109be36da4f4c70d074a488a3f0c74f1a11084e35681010d5102de41289b5016e084c3f0881716fe19d486189e9086e4de431c8edb09ca1e84445875314c127a68618067236a4de23f0c21316c62c845bc8b7d016e2e1c3f08ed9170a45441f78a21129a170458389e916fe1dd433a8b810e0a1d1c3548219190249dc59c49e9970a3b648a88a1b192620fc436841f25be2ce23f0c213016e20944da8b7f0e9e406413293b525dd084e67496f319d202dc41289b50fc21dcc702940d164a3e645d2881713d22e7c109889b18b64b8c31d90f293d32e8c1f78adf1546297c1e6877328261de43bb8b9d180e19d45108a1b129a) (ReplayFast.packedGroup 6 0x559c7958819280a0254049844504ae507aac6c5350a6235f2ac3c28d07a9559e14494051e562064a3894df102a579c04754059e561bfca02954f9e562064a95c8ad1065156e5a493070ab5548637f8f2aa8d715dc2bc94c498bb4b3c6718c5d0db55016a028f2b0dfe0a24795946b2a4254d440c952b0db554d617987aeaa573cac125946aaa430cac998829910c60f540b78c10a8d72064a6f870128d5537e2bc95c285130a245f28f2b0df2206487894df012602543c98d44a9bf33b45f28f2b0df22064a6f832b18ce4f6c00c878902ea44641e883d7041e54840368e34aa43103c0449055074e07c609181f103a1537e5f28f2b0df251ae40c94c50aee51aaa62c045008e1b7aa35c5e50bce05d4967946188de011aa0fc6ff087d300e2548c02a81f1294178538d863e317a2a4c32b27c50a261448f2b094e2f949c68549011d4e3604a80930aee573c2f24f03964e0c2459f42899e562f94878828898932f94a0991d100360064023938c93cf279c58f428998922f944568f2b1032503c37f883505e212948a395c1102a4f6c3d78f032b720a240b783cf068e56ea178c6df0db20bc43d7540f97ca3cac40c94131c1e1bfc9c68047281b3bfc3cf8018a71b4e3451d54059e564f765f290f0a7b71b6c12a820f2b964d3a624cf2b0e023124407867d0cfe19ec5f285e52942011c02092a109813126795870110322f9462493db0aee570412586db0f5e0b9c4ef93e4a7b720542f285e727ba451a624cc4910264f6c3aa84df10c6507c2f44c49902a403c624875710c54f762378175259f1b7c94086d8a55712942438a0ca50714d429886d8a49f451c40a511d8bd238d4283940e9e5702dc0348cdd902e22746224a61a88651aa4efc71707524a0a3d4c8a713dd158e037900e828f01341d4941881bb0cacaf183cf07ae0afcaf440b780d2209405b80dd028d09aeaa38b16816f01a405b88a70e221564419881b0ac6337413545638f5218cc4ef426b8ac601a405b8711114e20cc40d880d101220f49b1855904d64aac31786331b861c446938273249e1fdc3fc82ed21da231e69b83ce84d7229c135875d02de434c0d083d08ac701a405b8711114e20cc40d85590ac64aac31987a9948a5634222456380d202dc38888a71066206c41e93630ab25a3c955862f1b861c446938273249e1e3c3fb40b7816e0c7c0348717199633841d28809101620f44f488a30b02158c3d488c71782553c5e148c7918e298417982e505de0bac13c87310462137c3b84a61888a024c31987b12a55231ea1394c5088a18cc8074563816e0c7c0348ccb101227a438b83a5107a228c2c08ce10ac6231c5e18717074a20f44518e09063e332c40489e90ece527c20f95ed145a32aca2c83d927fe36d45f6823102ee568c67484830aa6136c28848c780d20c7c665880913d21c5c1d2883d114616042b1949f101658acb47806f09be403ca8494c70bd6183c88e873301fa4be41ec94ef0edb107cb3a45638e2e0e9441e88a317821c5c1d2883d11462e14665880b2d1e542488e96ba816f01a42b18ce10f5202da081cfb1165902de05b8ce10ac610440348a612b1230849ee945107de4b3c59640b780d255943858ce10ac61ea405b8f2b088a049417588c70eda0cb40bb8dc902060342795c63303825032610cb75170e2d2c5998b1907de312a05bc0690ac6104467095650f52562433a80b705e60baca1387310e6642a4273816f118e179c3078c2107b259d4a7f4c21a6ae3724195808c918f024404a945b045256d205bc0b70cea01a42b1841119c255943d49589088a024c319817521ca1ec446387330ea64d64ad993192bee204c38f822907b2085c11d9567107e3a9c5108a1b12b2324c4368fdd23da2936a308b38918f18cc52647a9809a0ea4b808445012a44722b1cce10ac601a4a908a61293e1604a77890d0abe1ea49ef9587280a2cc44638c0586123caa3d4c56319c254840348a610b0253bc9ee83d9121a1ea414b94df0c1e39fc6e495f12b4628b46108cab0e6616dc6028b16a9bf01a4a908a6117ca33842b193dd07b239fc70795a2a7bb2434a4f858129be551c20f8c4b165a4f7459455218f52024404a8ce100d2447638b804d2e620ea46e18659246543464518d268f531c5c034952114c233842b195350f524344836862f0a9a2f9488e95a3065656941e8960f0cb956969bd865ca9bf107cad2511d8a9a128cae794dea1a32984049863302ea2f9409181d103ca447441986590bd2434471896aaaa6b01a4a908a610ac65a3c836862f09ca2f94a9a95a31cfe5074b01922aaa6b01a43178e0eaa4333842b180690e2e0134b9883a910724dbcb9a952104b52986451886108024bbc2a991008ac75a2c03495650e1633842b18091024a29843b68579065a05dc068810326ad1db63b686770cf202323b6c091012a1db40468247045251123b6c6430b92121c35395350e66576c3b6860f09de53fc70495f1178228b46558ea710a606546028a5315a60fc44db4c059dda233e4678b2094c30a5c602945b14c24c26683808c94c3139c5304c0586564c2477f456380d23384b4595650e16158cb56924f0c5e2f94b648c052d7e08a47eb96b70d563a5c24894ab00e15b2633b8679011d5afe7228c04ad6f3f5c69b4c05980a121c04756adaaca1c2c319817517ca)))) (q (q (q (ReplayFast.packedGroup 6 0x2c04586866919965d2470f4f3b9e7643062dd8b389e4b3cfc95a873517322c345bd8f25167d28765bc8b3d16a643e45858d6d07c228744ab5083969e403e2dd8b029e774cdc9574e1fa49628845138f3b139e2334069859708f2387c58692af167d3cfe5898b45173e2e045ad8f259e4a4aba79dd2bb1442289c4a688cd22364ac26d9c3a52cb134461b18955271d004600895d899db0c8c62f4ca38f3e4802624c79d2ac13086128839f15734a1c6ca49e790321c0465144a98f3e1cc20f8c047008a0234a6286dd0cf61eba044cf2b10320b8c25480930c7610dc0ba92512766457444a8be515720cac1e883d713ce083c1fd8089198607c255cc1750c764b7c2bb85e689533cac37f84a88da7312459344a985c612a431c86d31e5620646108ab9003e0cb40bb801726ae10d48618af9112a33b49f28cc3874e37c2610c67f06560064a2187a727b52ae617184a90c723cac40c8ab90ce65314967801b18c6480255cc2e3095218e479588191572006ca6280470082430255cc7a7011a129454e44a985c63cac5308be50dfe12a2530c435260512a625480191e56206433f82e30f4a3512254c2e31e56206487894c509523174981801a89531e9425486d88da70b8c79594e1113a18c48ae8ce5086a2982171cf2b04de0b8c33e867f0cf61b4c0ba81cf15711b4e6618c210da63cac37c826f0c7e14dc29d8d0784a21b72610ccc31e5630841714ced8c9657aa661cf2b23521b4ea9086d2984343c40bb867b0cfe204413794571841319e4ac8d649843111452446d384de1b4c61085370c7d308679582e30cf619fc33e881104de308404a853b011e05dc52495a5088930866108ce32a6a1b72610cc21269e1b7404682e91a0d3086a3482ed26111b4e795881904de0b8c807862f0ce619ec33f867d102220cc41c88a318421b4c023934f02ee49049ab84eb074a192a610c4c5097a0104205924095730244045832d1491156e633801885cf20fc6d9886a85c709bc3078f2b10320b9c37c8ced07860b8c1958c67003218cc0ba81cf039a3b04a0e93db12d60f643b98bc31c12344479d42e39e56206413782e70df20f0c676946b271a0b8c3c48da90ac64f4c0b7855b1e7e1294a6245df883e2d222adcc5d21064d3a171cf2b10320b9c37c946b271a33b413782e302ea3cfca62855b08de40822adcf2b04de0b9c17193a719da206437c946b271a18cc704860f0db21b7c3b9823b17863cec5178a2d12b232ac2ad85df16da4a6c5ce45df9b122cc2171c8190df20f0c62e82e3298a005c7be8d0685c7206437c83c3003618fc3ca82e3114e403c3fb43c38a6e14ec36c42e784de3cac40c8c2105ce0cac9f185df25c602440e7941d0f5e1bfc9ed42e79e56206417394df04de0f0c2bb95c12af22ae21e1cf2b10320b9ca6f8c21078605d40458cc30dfe0b9c61083c31e562064a6f940f01150f0e13783c32af218fa1e1cf2b04de2064a6f88152b8218fc451886125de0f0c26d85ea85cf30841378f2b1032493c40985df05ce4b8c04881cf07ae507410787af22694b8e40c801905260f5c37f8c5ca49f3cac2a482e79e561bfc173954e9e7f07340e78f3ea1cb215c39a9450949352541eb42e79e56308413788190c664b3c62e82e71492420e3cf82970e62341c273804685cf18cc9f6801729890b8e17382e30db5403e32a88329efb0ba417686da949309bc795863310323084a468c5d259e093c98682ed1a0e2922610c26f1e56206429b853b05131c0436c426f9e564f74144826f1842229c2a8865a9dc32dec59f8ae91619353e5c38b3316962ba458c4c219e561bfc6108f2b04de2064695c24b087d3086795826f28e20a2461093fb103234ac37987670202300c9274d2b9e5609bca388819087e4a0c2f68177011e12a436c852f10321314133883898932da47818fba9843559c272947284df3cac40c826f0df231e4144456385221d34395426f9e561bfc7958819051230842b1883927f60e94195824b261a1ebc1738f052a6a09bcad54c219e561bfc2b18f2b10320bc45f28a49894a011a2b1cf2b0dfe3cac14493fb0ac634ac14c832b1032312462e843102ea0f541ec8d4f0ee63b8452496832c96489a524cf2b103231740e081cb082220e41c0824b1d2a085cac48219184220fc4368a2f145a25346558ea714920cec78183090e6a2d12770cf2b103234ac62e81c1263a1aa435382070cba12b436f4d4f85320cac40c8d2b18ba05d41ea81c10db21b6c6a782071a9238d6256865c9a57504ca064c49ab46158e79586ff05124fec795881928d6158c8078d2b18ba2f9462494c50ea6139c00d879f143d34ae795881928d64394ae1808a85133cac9ee82889a2328b465592e31efd0a2614494b093cf38d4325c06d1dc10a26688832b280a33b479586f90512104440c8ecf0f120a6478095670db61cac0b795e504761ccc1ea83d91ef234ac4f3908307023df441f88532cea28845138959119a192c76cd41f167934ae76c8d2b107e2154b3a93071442256430c941fa3da2c92688cf2b280a1be440c946b1a221e4c94186d90bda12a47a04d11a80a0a2479588190df2344462e5405a80a507c4078f2b0cfe19f404781770bda14c429a809501260a2422286ff2b4b206436e836b1071559e2729566ab470cac9f18f2aaacf1e74632541f8512) (ReplayFast.packedGroup 6 0x1bb48f2843326ea30c4a7844b9819a0a2c3188c9f20d64f8c2b88c0f1c1e05e402295d908f212e4045944d27660a2c31893e30ae20334607921b193e06f4204865d0a7e011483593d317aa4d642f285952d06034c95d8bd71052282450789cd1956252c4fa921f1dc21dcc38c82c905ee1f2c44195488973401c6f28ff30032008c02391e524fe5bd49ba417981221e8c0bc808d0d06550a145c0cd008a15c425c828b0a860c8c43c94a302e604645204879abb2124c24784b90a86033414588791b5601143d18e2b147536ae6d5877090f300742b8963b10f1150e02295d9051612e424784850a86022c8cf8321045649945204d3fae0a2eba2a1d5d909720a2c2a18045019a121469f95511fe5150e0668485091e150c69f84930ae2024486187a3011a544c1908771058a38442f34543ac660124608854301f20c842f0c22706a90a2e25c95d9091e033402285710c7218ec145832301e2005c3d188792a3a30f477980d10bc205b40388f191b570b1c1628daa90f303c4b198049187a07bc7ef8c10851718ec31c95d9090a011414595511c710a2e06695d9090a123c25c88790c7618e424987a3011a544c145877090f315c4b1992070a8621e455e4e2b901238aa51dd3f1193d12e602295eb019a12e451d8d3f8ae23b7a51dc04514820334aec8e4d243612e451d8d3ea7a72f145d68bcb0e6a54ca8cfd4a7193d3b863418fb70e664d345938b552b722eba726d4872bb2011425c8a3b090a033469f90c31c9a467a69fc2691a7d35467708b26947712140668571103a4ecc33d879b181e513462e84af147512e6a4380cd2bb212146a88639097234fe02681368973576424796d300e201140668479092612146a893d32d1e18ec31c810109721ccc16282c11a7e54ce5e28b2f16ba2eb45e58bb72a664aa269fcbd527ea2974b488019048e4d3413b8c57070234fab47c6392186393452e8e38a7a70114aec8a41019a12146a8863b0c725b4c608885d020221f409b95130081354631d8639103a19ec3cd8a3b27a628e42578d50ad172ebc67b8bb89c3f387c5205683903e40bab3dc04d1b8559861d5827882f302448618178a99f51bc5eb8b2e8517023414586830642533aaa1c06d00d6287c3b884e72a854dae387936a819b15c40668631193e41ac9f185e50ece5764718810101261534298865d098a06640f581411f3d539e25886de819b576406694ddab363e7aa65d613038e224a066d4e70199532621a967a819b41ac02280cd177d521e0228a40a8172ef43768ba8a4172cc460d8b48819b15c406685e525420114aec8e310a62482c3b381011daf3b5c520520b808a15c42f295d92a465284718853128162f54195920b261e11e4b5192ef17ae218c41487332995033683580cca3d319cc7444883978e2cb41f28b5a819b01140668bbe841b12c413d40cd8c7618e48f49487110618ec31c85710f4e5324a6e8485091e3e842f580cd011a0c8440a820d1c22580e9139494a9bb578ca64c0452bd60114a4387a717aa4f7c43e9603111218ec31c95d908f212147d093bf011a543c19594c9141220a4a6e8bd6a99350f4a64560390ba2184b5182c70ed5578e0228be29aa32074af18d50aa3b207c21c951ca43f487c5dc55f7894a11daaf5cc3d1481482e3338e8927bd3b8659f920b1dc1547e59686ed164d521ea43863b0c7247a4a8f94e7808a15c4a7355e38cfa19fc046551f808a547c5ea95e3287a10d4458888d103e2f5c4148a09139a2f549ef95d908f21a5c9fa551fabc610d4022951eabc7578caf4c8632d464bbaaf3c70304f1578e3b3863b0c72573cb5184eb25de4904a4a808cab9f1214aec55c7a4363fcaae1c5632029487e5da8b2916ae487c5d355c19c1e17942f384df02d2395ca8355bb9ade25daadcd2630e661ca470785e709be541aadac7572b8d56ce40283b4ab572ee45ab93a516813896712881f23fd3ef683e8fbd25d156961cc8378ab471074600554f968e35b4b30551b860608c4140422d8cf208b4354550d996601c443182c30d51314e1e28c5310c553861c78c4ca9bf0c2462654b186060a0416287f2a92b0cac00c829328860f3aa46c3a3244551ce72f90a6a83f0b1cb8a520191a221828f4d20123d1503e0b985e6a81b2f2ca868b5ca80b2f1c3768baea7f719f433f808aa7c7226413a53dd912e59e29edd51b16a54f4e40e86390c7649ea601c67d1806006a9c6c32b06893d06339848d24ea205419694c4989b0fbc49d4a1d849e4bf2022c817143a1bfc2b88f410cf61e6c62686d90db612941088045018616527a0cf41290d4c269df8592a607093c36e52e383ba113a96fc0f121e13d5640b889b1ea94ac63c88c5aa55f4494919529b88722be250ecce1143904de09b850aa40318e431d801aa2370fbca4e505d87de2994184838320b9287650e8f419bf2226c44e88170ae24804861902d22363d0400b801b226a011c38b850a9e8315c47a052518b7647ba900d23f2401493e4e78cc4a4032e748aecb110b762dfa7a0c6390f421394b5785ed0d023d0289ac01700360102892c1ed033e165288dc09322493cfe0fb80af117d3cee3738df29b3f46049408d9e9e4b4f8421e8ce32511287640b923f1439387e0758596943b37e444e889b0ae2205c44a8bd92b2a15c479f8f25143a420c50e8f3b161e)) (q (ReplayFast.packedGroup 6 0xa0266fc63926ca5bbca14406799be4cc443240638c72011444f908d21b218e444c80631c8e227c832913d24da019c5048cab24961cccb728eda80cf423c31c863104d2025404994a300ce10f470784d7008a5b4473c8c9d092e504e2a68e8ca4f7210c9f1880f2d9549b686c8063211e0114abf513da1b2018c31c889f11320114ad89065812a423c04986390c621e84a518067087a4dc46244e11808a513a64ed08f0c7218c4a518e0f20ca1394049867524da3b6ca3885790d4a3842031c0450c72227c031908c917f006ca3e40638c7218c486c80631c4a22fc6b58269103e0114abf8e47227a49ec4ca830706163b5c1c08c9d08760de408e943a993b4ab46f28c9c9daf2fcc5048cab24961ccc39a85b526f22c8476b8b7a932b49ec31c86311c4a207c4ca838f072616d49bc8b212a0e2c1a83ed10b158d2656375927b07c2210c31c86311c4a207c2e48bf31412284c655894b12ca2334925907d104e5d4c39987352b46069c2da8a5716f6485433a8905126a2654590893b0676036cb4381631fe949ee31c86311c4a207c0228a89087649ec1c78393163e51cc582527b808a2b4c529881f0c72190c2e48bf3141232ac4a58cb7249641f428087330e6a26dc5b490170cea265458f513d8c7218c46b580452b613b5e33a89949c8f011431c8899289d265693685770af226543544e258f465bfa6b5d3b3087249ea45fc6390c62430c7124063808a18e444f90d900c6423431c889f1132486c02285c903fb513ca98913d03fa0c44ab941fda27a0e2cad28a13119a281c60a8a0912ca3b5c42183e108263ef47238d6b24c20ecc1da81fd016a22fa76bd5732279018e31c889f008a42340229531008a18e486c8899113e486c031944e86b71bdc8854063808a018c188957e80c70e2c31c86312766104433d879b103a018c2da8a5715ae2d3cb658c8512ae1b941ad8f1a80c70e2c31c86312766104433d879b008a2d3476b96cb2826255c031521b808a430c90d9490a03f4f5422687bb28e9060e0d48183203d56e61858d5aa7c718e431893e2ab57207c219888eab4b16d45f98b7ca2df1cec8b755a38b6a4de2ac5c22f0d5120ae4bb882b06c1508e31c863126ca1104179888ea83f20743d3888a8883202c31c863108814ac61868223068544f65298ad3169a2cdc5ee8c84991f1b0c64794baa1b343645df511da25e492a86ccb7f008a508a76bca531c7f2b4c5a68b3716de2da43768c848c77207c31d8e3e981f1e647704639808a18e489e8c0f1e563b5c3cd90d91eca4ac493d911ca56301142538f2aa23b01146078f2b1dae1e6c86c80890c724ecc707913d102e10f433d86f30db6092c98c50d9808a303c044913d0c723cac76b93b3102e1e6c88e92b1189210f4707867b0dfe1b6c12590d8989319ec9d9927b08761394b738c48a23b01146078f2b0c72225470e8f3d19ca1e6cac581c7283e1bcc339911ca83f562c0228c0f1e5618e470e879b112a3cf46ff941eab1701146078f2b0c7238743cd889519ca44f4918541f90ba2184a0f9428aaa32594a3f51afa35e2cdaaa7c24b19fd5536ac59416a947202c76f5215a0fa581490a519b9126466c44754078ef2528a708ce11280d504e40e879b25f949ee40f93b30f3619ec21d927a9c4b0d6440f843300ce504c7125543840e096aa99c16307714e6e40f843b2736005c560551d871e2caaa83c43b28e551c6a5f86ab045e51c2a7cc2b7053953c611a94a787460d3aa51c241013151ce18e9472a90f094497e5473823a5692a06c2a3076550262da8a9a9a5719fc69553f196d62cdc5b486e929754f8e4b28fc987c23f229eecb5308262cf29e9c04d22594ede5d993598dd22ea29a9c23300e14c0e4918220a43f58dc88b8c2907ba11328cfc3dd185118e689e86390c76467c8794c9d993a401a8cfc0450c7218ec74c8a88a27b011476b8c0f1e56205c8924e29807638a2892c67b0e02328a7efc74f2bae3f4a78cd24b16993b8640f96709daf524c0228b6c9c9b15ac402838b2b464f526d5c7032605303e0228bd0819b2184a39885c808b0334022863101bb227c8d840458ae2037460780451c9a36ac066878b2b824edc7f94e4d8ae236ac2f380dd2186024489e4e398122025440e93b30cf63172715c2f708a936ae6d595d9090a011431d86392a9a38e270fc7e30e6136ae06695d9090a18ec06e8045148230f4b699681011934fe15a827a9457427c51589ca9863553c5ae40dd81ba576402280cd0e2a15c42f28e310a62153c76b4a3b84a24d4a441c29d21fd03760228a4101ba18ec2b891251c4121e637496908d47093c2a1c04d04f5037631c863b01ba005c351854329f11a8e06e80450ae2387a2a1c01f019a4f740bb9241065a10d41e8864b09d5037631d86392462150c06e86390c76123c242808d2c0653e22a1d5e301bb18ec31c80dd2461094e40f843904a60c9c1bf40ddabb212140468fa101ba543a25cc04d0291037606687990c724f7421a8293048e0372145c39d009a4e520bcc3010d4503361458631193e03340608f9e819b03342b8828b0c62179426f804520d64f8c64f81531c1e303c25c95f92bb2165423c81792436022ca2681bd157a5a0c9d9865f10ee2f54a8387332b565034a1b8a09139a4d3469f417982f237949f38ff30032502401180472c56) (ReplayFast.packedGroup 6 0x4845568c6cab03025c01c8276a66f4cdc78955619b863c5432d4caf995e20a2a94c573091a1662a90cadb008a2beaa83c8412a0d545e30c86112a0f2d2c0228b3a9f8f441c7e354ffa1822c02a71cc931a51534e2dd8b10a33f286c6498e6087bf0f7c8cf54c3979e18545ca54ad9b521e249898728a8c343c46d487891e02518475e5491a6aa4ab2a3ecb3d161635b45a94f0b9e162f3aa38cb79170a17cc5bb54638df2508e40c8c9aa60f4c1c5a454118fb613129f1cb77277716ec584539b8be62e5c93696748edb2cf45d2876d17454e366948b389f9f3f3c9b2c0451b714d863998ea6a6632564b86522fa45e2d22739c3d5079e071c5224db99ce636e45b1531f8ee644f27e5cfcb2a52545a979cf1b296a0d9a945ca8d16ed49ee2fc8b6ca4db107c59d4e739b7239ca920d5291e353ee61848fb8a437446494c83d0a2d734a420f8c67145d451e5998b4b24b62f3a7dcc3db1f7235827c2d1b7145e28d44ec88cd2186211ca94954d1f0a2c9c6fa8b2ca1872d6c5aa89ff16ad3e1686191b7145e253495d8f84a26b44d459e513d9bb2545c436513596362c048198b34a22b2c9488a8b3ca25756fc5968d651689445620f8d64a1eb21145c750d98656561a861cb19161e2c345898b032a5237d2847d52d00e13e161c68f849b0f3dc48184a0d941a361cb27451f972e4cac28f40658e6e019211bc23700e1419691f8b189f3304a4a7f4f95939e4d3423c85b91e4b0a7c2c94edb98e21f1c6c282a91da93b5e7548b95174617bc5b94e7987de518a723d11501ee012471cc48f0b35308633d8701184138de94184ea9c23073431e4dc180e232cc682463f9022204c23b463d8c7a011431f484b808a212a6dcc5610abe2dda486c90d170d360e113824904f9337e00f8126993b1cd47f78cc498a719cc37a86a698930864b8e86670d3530c642e850d0cc9198e297853b0cc5271e2b98575138d2a262b08b9694f3228c42e4947875237c231cc6391be23caa31cc39f0c720b8c7e583a516662d2c5ba83a916322d841ed8c4b170d18e61d28b33004e2dd41cf8b4b07522c6406f8b971f2a2e948e28bcf26560fbc2fc949c8c6316ec58c44d7863e0d4491480f9058a01c225dc81925f911067308d212b0109c61c6841f0f5609a64ac8f28842308444068813102210fc36d879f0e32408400c4055978201542b885e5193e0114aec8f9f1c62141c242959b03360304049809525de4e346298f9880c706b40d5836280ab2efc031805520d6423202ac06300aa2f0413486eb20d656c2134c4bb0c66183c1348dc1145e23244148bd704e2195c22044bb808a22bc9dd94c280c72efc02a8bbd1782183c0318ba90232370451788c927e22fac2da936080c701145ea860f2bb211e40314441905250dc1c092f284d301145e14119808a50aa02acbbf207e5d5c02a8bc10c6618bc2b880450b263e849df8f9f24821214247914725de1b8443182bb058a0f3ca5694d280c72f0c5a18063177e019ea5d8c952659018e5e18b431752107c5df96c3297628245038a13139a324c4668d2908e643d202acbc1008a22bc90095d8808b011431c972900a90116022952100ab18e4318804521b2018c0338093012a1e8484793652946224c26b888b113e10f408c826900aa2cbc64e9561101e542208cd0d900ce423c31c87a126ca18c404a94a31116224c049843d113e521c624406780c618e431890d90232385c02284bb0882019c02a8b2f103e2d1c5ae83111796210c134880d101620245b88b830abe2edc20993e312ae30c49118bad0cd2201c4a38fc88977018c08c86390c62436470b8b83008a2dc4445888f0f461e2c7f984370876337c5ae826900aa2d1c5e584bb165d0466022806316e218e4318889f11322f145e5806716ba210c1f081191012202c406881d103e38dc5db826900aa2d1c2af8b2f08260c449f189571862488c5d686690e6a360a08cc0630c7222640338045113e43643188119282235ac712887f1fe601545979473287518ee1c48b14823318e444f80631132019c5e581190c6209a431d8ff316ba2d1c1888413008a2dc486c8b8300aa2cbc25d889324f607044ab8d6d18622c5451cc04d2e0512ee0d383e110862f143b98a39175a2f546dc84ba94734c744cac675221512ee5db8843178a2bcc55b8a73175a2f5439a84ba8233018c31c889900ce2d745e58b4721b20c44209879b24f6255c31d8631276644ac707867b1fe62e0c6b68b150e061b6c11d824b23da51ac51c8b2f0646046231dc0630c7222640338b5d168e0c442098bcb008a436431880910f46224c93d89570c7609a45a38b5d170601546b68b2f162a30c40268f248c7718e486c86310e0638e2033c06321b2430cae34063a1b218e4318806300ce1e84a51888a80cf436403180670c7218c470b921b04d20114846878b111645ac404863b2b52179c0cc865e8c771d3453c87f080cf4364031806683fb08dc354406780ce486c70886390c62385c13487b5008a17240fe881f252a18ecabf888f1512006493f8995060e0c2c9cd83811dad019e31c86312db21104a11888f19be019c45f4e17903a385a033c6390c6201149b292070882508c3cd888f0822019c1348cdf263e2a2400c900724fe10f489a934907b60e3c5048a130b86252c466928b29c6113410c82f7073a))) (q (q (ReplayFast.packedGroup 6 0x1143a8875326264c5c39851ff807600f46e58a8e85bf21ac16f886ea3df1c3c67e51b5802a18d494b5181937a2c6a884cb4b23b22ce2879c3a511a9429e5a28b3f0dce2d02836c39f1685402e5618d2715e53fce3dd8454993332649544027914621841ec8c511c76356c4a48c930afa37dc7958ff3114637dc38b8833107a418c01384190cd22e3484c8b7c9fe715f46fb8f2b1c762d5c5a886690ac2243c790956e9bcb10ec00a4027914631446f2881920163cac7f980271e42206c71d832f1b72205c430885d058e101c0d0865f0c1e244451795eea017202c4518c511f5616545f3886110ba03d48534ff39146314440b881b1f96206479592072b4e4aec5918aa1164137964518dd29bab4f84446853b111d36ce6d9880b199536ce8ed80f115822fb40454d318a1e164a560c4850b25297604a844493f721cc4fd886e8c630e6c1a844d78c622e92046cd3109ae228c04693e493f721143ba8b9089af36cc684831f07fa135c03889f781f2476a26bc50f2bb2135a4f1c0f91821023e2c985950a1e1b82046c3fd10c20c7c1fe83a706a203cc906808901d2278c1a78209056e2254805808d01220a74608808b0d0201c404988a109ba1ca46f887b0811b0c7c0bd9357088a36d2045c08f011a022c00a49e3863e0ff46ea922c89af0c7c1fe83a517da54b41a884d701e203e43aa910d02f602440e3829d2459254639a8e9291e3185477248e1802a0caca4a8045052610d4200817b07ad22fe8b78c289063340c3bf85230d950a9640e86f70ce61b7a138c21d1f1625da0f8c2c10609051e1c78f28820f0ff4961409b8776398c1528284808f156438a84c480631bf40184041909205740eb84170c46042caa888f0806f0c2c2b3815f020e035487588e112a10096388923f103230f2011c30904e1005e4878a1b1ab90056956801b0032379400b801503e222fc01191ef004a206c7a883a115820dd444d8325088500960f888bf002a00943239388804b005401191ef075247fc01191ef03e222fc00d8019002e0104956814f029a00940cf89f703da22946e99390804707c445f80170032006c00a9379008e01042dd802321e500960a3801b0032005c04d8041004a00dc956814d01ee034c803882f883e0e0c1848e78905b561403841f18f6a051c00a80190036005c023804113c620b441788310986142c8e28493113a07c4836482f8f6a278c4168c45002920b60a380150032006c00b80470082202c99d8819105e205c416850b20da00442ca8fab0c82050c32f49e3802a1ed400d8019002e010438b918091ab4cec748434592e2114a0a3c0150032006c00b8047008237944fd93790b6616dc87991ef0046051c69196c4828f006400b801b002a27ec9bc85b7075247ba011c71111a900561a288131016006400b801b13c6008c7f9814700824ab49bc8a5d0b6a16f44fd91ef0ae22b744d7801527121884884884510d628bc464882907024f640a680f7200d26be07a81e9029100567f98019002e006c4f1834514ba4de42da89fb0b7a47bc02080471356204c405814700e226bc74c928f0b36006c00c801701a603dc80393d9002a313274ccad1058e29a24d7c019002e006c011804700824ab46f28479092616444d7814d07022fac5049231139a47949ba8c1114d126ae2a98aa8868b3fcc00c801700364de42da85bd13f647bc5f39007236a47fc7f993790b7a47bc00c801b002e16d44fd8a5d1d32051c184859501a603d449d8c4d07b20f6c4fb89ab068a2b44431844518223ae41e751b59fe64de42de91ef073a3fcc9bc85bd23de006400d80170b6a27ec52e8e9913c6051c02092ad1bca053c0a6837503a607a407b8411200e20a450988cd089e4e3c22983d913ee0bdcad1859310c609dc2478c11058a1daa74cc0190036005c02092ad07020e3c1c9900723de05349bc80f7291d278e38a8ff30032006c00b8047008213142ac8a5c828f006400d8017008e010437289e324fe051c7f986e90dd6571a0a3c9e324fe1b9400c801b002e011c02092ad1d32008c37393e70986338424991b513f6051c8f785b726f13a6600c801b002e011c02086e51d324a344f18ce1098a15648799379187a494274cc0190036005c02386e5008213142ac90f30986124c74c89fa93c71b9400c801b002e011c0208de50dba56a44f188191066504440c86e50036005c00c8047106601040f8889d0a1556a600b80190036011c3729379008256a42da84c3004627ec376849327cd571e45f93e709861314249855913f616fc87955a98032006c00b8047008229742ac86fb0989568e249804700821c3c261425f908a18843ba825eab0f01ac1489332a5ef20243a992f6aa87550c41b4be997460d645f4554390721c4c45650c9820a183c8b54c3d809a48fc69383a91016550a5f4d593170a190c5a48f7f28062f2c5f48c3d01ea03ac864804d247e1c5c69383a9101622b4aa1d2af012602446e187ed25ea5186aa18280a193190c5e786ff1bee2064456946121922cc2a30ce0928c250ca61ec643179e564c7bf940317962fa41d48c3ca1930c241c18619083e34bc8b58a2f145a16844ac90c9105530f65a48b310612107c5c28df11772166c2498baf0cd22a845ca8571009a3b440a681bf255d2fa607b859b187a0e9c07b848513ee0c845f44c6d839a) (ReplayFast.packedGroup 6 0x1bf46ca918903964a1c9c2867f04a21bf436e9355002a0c049ca95e7096657343f95063873a4e4a7cac8a720c53d46389972c9bd3238c69cc93f1bdd1e3e3c6878f00292fa64518f50951b07040df837e94bb42cc42948bf8dce1ddcb1a87c490b319a43368244906b25c451092e9104e22fa3eac09314b91f3e5918b3316362c8458f86210bf24b4a3b6ca8d1c262cea2f6c8b708f630a20a2c7471cae1d2439984110ee61e3c38d878d0f121f3c3e887d50e321e2c00a81c7039e1db442c8145175e2ee41be83d5102620342f6932b10662fa23e9c31f07a905163c587890e92395c3a387190f1e1e3400a876d10b205141be87490e8e1e3c38d87890f9e1f443ea878b0f1a00540e38e570e321db442c95c707aa096c18f95cd1666418c94741458f161e243a48e570e8e1c643c7878d002a1db442c81c1039e071c3ea87d10f9e1c6c3b98733082220fc6f4837d2b8e0f5412d8813101a0c7c2f695cd028a20d44368d39145e28b44648cab034a1f4c42a8ed71e2e514407a86e9286d05164068833075609ec0a281a49d530c447fb8f1a9bd3071c3b98733107e10441be83d5063e21b46f48b2890b3104439987730f9e1f443ea84311f2a3aa49658bbb10b22ec2754c431156a1dcc399841116c23aa44368b1d1bd328b46558eec90b319a421884110e661dcc3e787d10faa3e549658de92e662f3492586e910b228826f4ccd3179a492c374953f1bd14b2e2188ab50ee61ccc20892cb10d93aa62188ab50382073c0e387730e66104469c81a528521f4c07c8ea89f2b2f3c5d78bb92866334c5f4c669179e2f2c43686e9145e21664e789d9119231c43628829043208ec1c082788edb07040e787d10f9e1dcc399841107b250a43e9932b0eda10c4204973310b221545e78bcb17462ebc5dc886d298628bc7ca937490b3286c649886d1ec51db61ec876d07f60df23b6c4111e3a1db45f4939b159a2164a4a8bb116662eec5a58a210cd20c2428f4be997d22d22b41c80f2d031cac29a872eacff1cac398850909d130166028d28a833222c4468e43249b073c00a519787de49327e6c42f232d2fde0498bf689af1c5c7e68b332ce250645ba8ce120c62284b3f8df11072202c26b804d255e024c09b859289af1c5c7e68b33170e59c426b567f9f9a2ccc38b96710752401658c9005174950662be87171f9a2cccb388f789f9b1c5c1d2883d1f9a2dd46658db3901620346d98cd100913f364518fcc9a67013438b94191d2a007c69980930956142ab38c8a320c55986954873709a107fe0ff86e70cd217dc2fd8edb11b644c4496869b1daa0cd4b304edb8dce5d6c39c8edaacc307fc76a830906665d3c1214fdb963e2c9491f8fdaac770ce42c7560587aa0f3c0e38444ac071dd48ec4e75903639d2af5c437086a0052af1cd2727c93f9e9b385951fce575e077808a97cb383c5f2808a9d3b3a7490d55c7853259faae0c781084e21b2ad4c5f321663a4a7c3c66f1f0d568e9b780911b3d4dae2ba85730116203c249936a9a7f089469f9544aadf129424284bca10f421c58942f5802a09543f1879f05e9554633f82551e0a1b6a800c6f5200153160df865ca00350ec5ec85750ae6022c1179000a95b0f0c96747e78dee1f9a4aac95517151b5e33d850926261b5aa4acb8705ce2e12a47d1f714c551ae0e69232a483092c10b511f8f3a40ae3cf80148f5f1b6c21f87ae9ce315e42bb808a9b532cec2f78b3c938f3c8443549558dda2e423f3c67324451f9640985928daf1c6436c403180623d8a260c7890cf61d2c3f985050e5100c637e8789179a1f9c01884c10e96155c3f944c1979a1f9c37e86d721c2092c26089c72855130637e90e1006219ec901824b0fca395c2608b868fdb05a42f547e58f1219ec3f986550aa200543f2946b2b811f9633d94ac8daf15645c3880b179a1f9c01886fd0f121fcc72b84c18b6a16f45ba9555163100c645287ed0fca0c0c01884c100e207a43f544c18f1219ec4aa86fd0f1219ec26090e080630c0c3c4867b006201c437e86d70db625564058729170e141c2da911e8daf0c0c3c4867b006201c437e84c184c61ca428384c680630c0ca088b4b07162f3c37e87890cf601b4738809312aa1cac39482990062098c36b8da910164bb48f184c080631bf43c4867b00621b6c405948e92ab0c0c17b941116962d8455a8fcb06220f84789895512de08ec4b2902b298939c618080150f1219ec39485330cb91f9e37e8789179a39c41818301248201c43f380150aa22e1c2de866503d22c62920c74b0aae1fba3f3ce710dfa1e24bb08e570fce079433249559e2625549204e718dfa1e2473846d78dae5252a62c6fd0f1219ec01886db1016523c39854958cf64c4ca35948fa5da4c4aa08c82104a21bf487053e796e217e45c953e18f2a1e4c00a53d9894e3be2870c67b21c14e460228b76a7132d5c5a08d6d161d4de633d8ebca6eb3b5c1739452a55b2e0458985bb173d4a5e5b486ed16dd4a3e2a1966088db11b4010806f0a1e4c82946cb4f06222ce26cecd9d213116ae6498c1519f216ac7b44047809a011a93fc561256d49460f3865c9e9b08740048013067606447a64a3b887210ec51d8014a46325a450d522d874601343878235291a48948968d49101a0c8c24394c4a41b0114906872b0e524c5c0379312a41b)) (q (ReplayFast.packedGroup 6 0x40cb8d912d11aa205c5968b6f17022f24adf930a820745dc5c88359009a391c4a38bb5175619a4081917b165a48fc5c08809101a205c5e495bf1542188418892d31d6252a43998a9907b248645f68d2384b6348a8bdc103128e2ed45d586691c8e45dc5c88841156629bc1f7830907063574a4e8d011442289c069821f043a244446692db1f16074c4a1c9431bdd45de723894715de2acc53780451e5645ec5e441039a4e391c4a38aef156629bc8bb8bc902062e44795917babf23e7c59680d3105d040e7238d2722ee2f244a38bb5175619a45778ab314de17e45b7923f1702202c2b38be7020545de022889d172217cc5cf44cb899645ea134c26923d9391e5c08bc722ee2cb469388a3173e16cc5b78e47101a48fa8bbd17716de16cc8688b9ea2ef33848bb8d26a7ef21146025177968a0e0c1848947176a545c5d58669112a228c5e495bf27ee2a845c88f9f2bb252b4069848f07b24bbc19e8b5b129216ac8bb5517a6765c6aa6ecf4d1add01fe03e807f0f054c2e8c78bc711464c2aa56c5491f3e03d4b604d019a020cea766cf2907de3b326decdbd1ab952860e78c5ca83f33845a2540f8ae2164c2ca93bf091e1b829dec0f7226d4e169c283a922b94e16244871310721ac47958489103600948ae52f389121c4c453883d25e60b8a244c71705c61224979c3a9074a375a674c2250501326e2dd826a8913326c1718f9f2bb220e4406881b2b364efc06092f32a5a2fb4674848901154bce17195d9277e15240528045293e3e7ca1e857125a2406c5e092170bca183c5e18dfd883e37f290bce310a520134abe4c9b8a922f0417195d91f3e566c64d848f244d326e17185490ece57640808f9f0cc60114052943d07b2034c64d881b293e4b44184838322fd326e64d883925a20e041cf917f0612527a878c5491781408eba48b01071a2c6a6e4c41f166505ce59e95171671029605282e321aa251c2b88f9f2bb2406ca9185ea814b0b8c6f8839f0702152486a8701103220cc4a38571008a43c490b801520461b6c36c823b04960984252808b02e602943199384814b022c02288330a92565445680a5095a1fcc39990ed1a6e3ae46e492f327b6492c84152f39f9628845138959119a4bcc6a740a5811615c40528596a42f129c36e8267098a15342a788aca047408c00a50f185c643544a380950ae23e7caec901b2779408e878867f102215c40b9940f039e408c524959b0b250b8e90b8549283e4d0ca508f2b008a0b8c33191a92de25682a50d41f1e56011417185490cc6279ca1e8b1117822db495d8b2b01be0e3491d540f8af2503aa0fd0d51e554d0e79587011a3f011431c45499a3e152490bc9471e55435640c92169a3f15249f28f2b114637da2a4c5492bb1313e0d182c3069a101a2a4d4dd0ae243542c98f9f01ea347c5d48479189e228c5ce8045178602dc5de866316fe18642a493df299a2ecc51786e7139e1a5c39995e88a9315c486a8593277e05d47cf80eb10321524878808b2942119c38094aca1ab02346eb46638cc601147049467011a313c45180890ae2164c7cf93bf02de05dc0ba901b03da3a5467081269a3f12546599324989f0044044483b875220ea331d68d0d0a22546fb866291c33cf4672941f0f5b10dc00a46859dd22f02331d68d284a5a3440b80b72d7e22543d68a79247e397c3428437086a07ac00a8663272d1eb64708b6d0f5a2dfa470d6bf2d1a225440b88e1079a30fc8ae48e1ad1a225440b8c3f1f551a1639996bf011a2cac05b968d112a031c5a1838317662bac5578685177a1ffc3fd8f3d111a14ec3b99613002a2384176808b1e0e21845d48e5f07b24bbc373817b189e143c1eb88130c7e12643618d1f13ae27344a58c71067a26c486a4685ad7e5a3444a8685011a43d45958b6d16fe1eb438b96708f5b5afc2d983cc8d0b15d47838684818f0c9421995ab111a14ecb0987ad26860bb487f83d70802031c0bd568da1ea2f0a135c26b163139b639e83f11cd948263d087a3002947360b383d69dfb19ec8e7879b1c2e073c31e8dd51dfa14dc6be514b8afa4f9205bc711016d38be59c85671675309e6138b749b0f4f7cb5f8976983f2184b468594981f3f2c5a78b79160e2c8459c8d871a511ece04980910f6527be8a591cd181e3792450c41916a11fa684c8b20816f22844f796ad0e92228490496af102e519c3f48cd32576307c4308e2f18e620649ef80b71b72201c4a983d92d914fee068808aa047408c9fd56c9a5762cac5888d5b16d95b1689a8b4aa39b47349c98a6cad8722340e7888a98b7005431e879918b5047e5b0830b1665010e08f8042ad7f2d644248b8e95132a245ba56bb90322ca4184904aad6f2df43108b8ca1af435c5c556af914220ca979d2f322695ab6450885cad572b3c5498082a2431c1c89056a38c423b9286dc67b21b53c9e5908f270c3201145995425902e50929cdcba51bb22d4a908d2110ba907f63859745101220340fe939b080a4682b48c1cf0c795a3e3108b8e86470c84191808aad0f2b442028cb314d158d6079839906a11d96076808a83fb1d940fe53938c6a4e4aa61c8951e7a2234b0994958a7618f2a14c809101a27a28d0c3a723414c86010847526414e6e3858dc0a72718dc00a432d865a022a9c2c5931c6217a29bac5372597073400a50b384a2) (q (ReplayFast.packedGroup 6 0x44ac8ee8beb167d02fe33e867f017d42be93190af2bf54bb6021816527f54ab62ca923501d53b2644a8ec8a03f03fc40a4fafaea6407a7c2c8671f0923967d788e49db7017476d4fc990863f22220cab5088109a61c18268981f219c6074e4d8ad23932758c8671d61031e02280c6a55755345ab4d1186123442929c8672bdd22fe33488bea47702dca6140258f5200928fcc5770b2536de0228db69fcf03fc7f34fb987063ee28dac1c92995465e42395c0a2ef0e348cb50739bee2f42806c6e72eb53f3618e96349f271e249bc4f478dce501a601c577180536661928fcc981b1e6c6cc4575981a03c2194c0451e8d03fe2b9832881e30c9c07f408b81e2022a0b5c16b011505960b2808a82e305c404540e781ce022a075c0eb011503a6074808a82ef05dc04540c38186022a067c0cf01150316062808a865315d404540c18182022a07fc3290115032e065808a815702ac045401f803e03fa0bec01f02f905ee00f817a803b00740bd417f803a05fa090c01d0241048e00e8122824f00740934f65960a2c248d58b169cd74cac5e796150bbe21b2526c74f170a09545e58a4d0b7a2c5a5fac095012218f47124a4d8e9e09545e590a9289e03d46214753809a2fd212ac06921521d4c3a787470e6608446f38e6b0e3e4cac12a8b31172a2e145e7862127de2d248b59589020a07a474a42558e1a09541d4925d03d201345264dbd972e2d2c5ba85f906120e0c6de4a4da4660244182946126dd095699593ef18721f3c7b294ef04aa1dd46038a1b192621b420f8a4c9ecb2dd4aea8b368e3f1d1c3a78de70e3e39aa786cb7310822d92735d3eb1cd53a8e08192ac9cd722b4af14d13865a344a6f3d36b17b137264358ee5291535160d081992b8d33b60818b128bbf177c5e74c5f9b922c6a61cca6f15662bbc5e38bc902062cb45898b45267a494c5b74c3383820692616d0730029309e0b3941c97c756445d140c98192048a542d00d15fd26d694a843b23691c7e38597288de7104c6194657913a205c79e888d0f464e4a31cca851562022a1b9c6211d4509565dc8b4116d64f24b5b92d2842350a474d40ef8206362a034d0a902d203b407782112c7a01a2108c0ef10321bcc022874f0e8e05a4a9540ef81da05a45e8849317c503b63a9837304aa09bc3a8874f0cea47e407682110452092c10b871f2a1d03b6137837301da15c4854808b01de165225dc8211f2640bc045437382d20dcc25d94f30e9e05a4022874704aa22b461644bb86e609543a787530ea247e425d863917962064b9346398ea21d4c3a791f9008a195c31c8bcc8caf1ccc3a7826f008a03440b487472caa286c64987510ea647e43588675128e2d74026865719f22d1c410839d1c36328c9b74657808a4ff2324cca31a8912ee4a38b2e86e720940b48bd084ab01143a7874702d209bc12a906b2bfe589c9e1945301a21ccc3ba86eb2af621547358a1b192621ac324939a84ab41ac0b4826f136905a683581690e8e0dcc0b4804500321d3c1378733097600643a7826f2b620464a27957f0e6609522bcc5b515a512ee5e58bcd16ba09545db437396de422c5e2416d82da022a12ac7752599034661c8ab516bd006633a80d106e6139438f87190976006412a92fd101a08a410b44bb86e61c640688753215219d40f2863325da202c97e82070dea352471a86d886e703443a9826f0cea0dcc25d87311fa215e4049862f29464dc22bcc0192ad24bf225dc0d10f3a4c7400c4373852a12a2068c26f21520344076808b01de3e7a076c57109ce12341b940d181a24aac04540d18af25424854816d02d217ac38c874f04de1ccc0b685790bce18cc022860f09762034410865701da034409281e9034a3f2c1ec8c27179659d45e64c278c1e0114993945a8caf1f5c67686570b6a2cbc5e68b5d18be2d1a32bcb4d163e2dd4613865699db2c845c38b39169e317e212865787ca59d225dca1d002905a63a9826f21521d3c33a8169003a15e40b685e71fce3cac40c8ced102a37dc0618657081206920b4c7530cea05a404585771c1e139c9f68fe71e5620643798f7d095105a6137804521521d440b484bb064208bc91083a707360df462f963d1e55317e11783210cea206462f86f32aa24c2c0918d4503ca07420b4c75304de42a43a886750dc205a47cf8f2b10321bcc10888150bc648ec3ce8f0d087d12ee854867522ee202c2b88f2b0de64c2c2f484e50e32379c7b284bb040e00646a481e51c694c2e319862f0bba48ee00a87e3095145de3a990a90bd654249768719002a12ec79596d322ee3e7a25dc255097545de5ec80fe9c7750ccaaf8e3b1f96408c517923b12b25342137c26f22ee0222137c26f215205bc022930b0c6618bc00a8297283e139c19693d72a2e2f345c385b51f3e2dd2a8bc26f261618cc31790a902de0054a0f84e7065a0a5c9eb874f0c1e45eca4ecbcb28b72e142da8f9f16e5507e96d945b0bd54c9eb3a942aa61745dc5e852dba83a4e1c632517b8e66139c38f832d07ae0f54208967ca2ef42a40b785710bd6139c38f832d27ae1652137d0a902de011464f826f17a242a40b78be52b8e01143a78747193e09bc4549712a25b583c32f432d86560cb26a2c0150f3a3512829cbc710824c9c0228b909c8f414c5174103a83e1c5c0268d270752251c1ac91771722) (ReplayFast.packedGroup 6 0x3f2c79c8b1d07063ca44ac8d65128e52d279cd0d50741345e55e808a998337dc1d04ca996a6420c4a383a098430f6422848858aea3082220c62919810e8644283a10f6a3ce21d0c3a122523cac5a88b4d16b602dc6548b5f0bf222146408647166a2d8496984410e66345cba2488596062214894cde70741415633a870b19f9403e08285b08e0b1c1463c4eada6763efa5f4cdc72e1248945ebc67701150e865eb8ead166a2d3c5f480b716be2d845278acf15260e845a988a70e261ea441e8b03074a008c58e43a19d5a2fa41d087110c862d3c61e900e9d5b206c5f480b719a6229c637c39f2a852fa65ab94a916be2fa4756908316a52fa61d08c6f1f550e86b498bd716ae2d345a79129166a0e8440d905529522d7c5f493a2a2532d5c5aa8b4d1e562d445eb8b610c423c842b08669180a2c741d391291d5a2d7a894d4a90b661c445a98df9914e20f25ebcdf9102e2d546658b1d0c8e2f5a6fcc8951bf13ce61d48f391d5a205c8944f399e722d84861c817247d3ce663783a916ae219c8db4ead98de2d4c1d48ead11aa3ce2756cb5716c24cf45a88c6f16a602dc7568a2f13b22d6c5aa90c319e6126411d8c6f0752013438b84c3026e02549b74c6fa67a2d445ab8c6f21a22d7a637c84d0f522d7c5ad80270752293c5678a9318de2d84a54877527de5c6c89e8b35285228bc5a78b1d12b2159c2e7533d87522d5c5278acf152601147958fdf16c215c458e923916be4cf43d48f9f2952034c9f7882f16694cf658e8b5f16c2293c5678a932a86206c59a9285a09220ba91cd6d307521524a5695d91f3e3044627840702020afc94251b796be22b476e94a89fbf57e47954ead9e4218546e44bd796ae2d6c3438b5f03564ad4a5483ef1812205c5ed8a211446289c4e7894d13b227d44668cdd16a648fc80683ef065e1b9c5278acf15262c0c1c68ee321d6338459a92bb083a3ab445f8c1717f9162610e8589130922e62ac88898e2a3902013c1ab004e195e99e96be83572d7c06880451505009e0d58b61004e29a20d5c02714f22d7432b88a50355195e42e8027804e043c5b08f210cae2d744518be91c5a5a4a442cb4d0b6e2d3a32bc027021e2d843a481ab82d255fa087c81f2639009e60881810e9e2d543a487330c862cd40138b5d11720e2c0878899035610445eb8b4f110a3f7a087c7fb16b62fac50489cd0d2e284c4668a07182a324c50789f51afe2cd43ff8acf15262d847e58169021e47748d28b4d036e146423f92e483571ccc3a78b550ff6009c5ae88b9166a0e2c3a48b5b17d628244e68697140e305450788ef13ea35fc6088181159e2a4c9038b1d043e06ac5b091cf16ae2d3c45f918b25ca13dc888877317ad06ae0b481aa804f30443a78b551146218490381a303422c74444865716c23c847cf8b4d1e56009c41d8b0291130df45eb88890cbd2f5e0228a8316be21841ec8dd3240e2174399874f182206040d18bd7111a10445a78fdf808a2a0c5af931d166a2d5443083d916b6481c58e8fdf16ba48fc5818fab004e2d327efc3830ffe1fec5278acf1526190c45c8beb1afe28245038a13043e273460a88cd231630ecb4f844f0222078460b891897af2d545ad8b1d0ffe1fec5678a931016205c40f881d16ba2f5c5ea8beb1afe24ec50489cd0d2e11e44d88599169932f60d18c1091731b9437686e916b62d5c4528749197906ae423957e82d3211c5ad886728ce3c84a1987ff0ff615c40d58b5302d2218c45c86751fbe313c2ca48b990c60f642b88b550dda3e7ca8591b709be0e3c45c51b781a6542c49d84df117358cc58e41698e6605a46088b552da61bb4581839317d628244e6869708f257620d5cf212866211c43394670c8620942e28f9f160603d460893f2821f2d4ca19886728ce585c20f887328a62c74a198f2110ce519c1c587ff06b22d6c8db92390cf6522c5aa88b917d628244a589cd280e284c46686ed0ef6107c5278acf1526518449589312d5611cc08781ab2c22305aa45cfdf203208641ec8f090f7a306aa30c775083e1bb45f58a09140e284c4e68c15119a454c239945b9b0a0912a29cb5328663c84433946707161ffc3fd8359149e2b3c549975916b63f2c8db932d0cf61dcc3bd96ed0e6600646088b5503021bb45f58d7f1412283c5038a13139a27d460a88cd0d2e47748a991a508f23614b008b4d226211fc08792e4a87f0944410857506fd507e29282d311c532a63888b4f195218845b047d98fb208bc07f49ef903e27ba69cc18f1a714f5e3c093d69857586c5788c2aa80f1ce41f5821f220a304a72dc4231cb54fae3be93d7884221b29e1c38f27372fac6568c08a6f325445ad533d808a519a993c30f01b60cfa2c4c7fd100220142c4531d913226d494a930ba726223a94fcdff0dfa4e4c2ac8e40a43b24c41224c179fb21a6434b821d0bd922e64338fcb25762f5c9858c171172259c4b88a2f1052547c8fe969f12ae252c94f8ab315de2d6cb04943f1ac214947319549243a04cc0c1529f90ce3f2c5f58b55253e1ef4b3651fd967e1bb45a248b9a61628bc4b8896717ae219c7e592bb1412281c4a58c152256477459a8a8f167e2c6c4238d5f2cda426c1ed91a7043a113c1d988b923f9305e9858a2f17ae219c7e58f1f2cca2d6c5aa8b3517d6305cb4f530b97ae4aec43389591192))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x4e163bc974c9aef05ec19640cf819e35da9acc56718f94d2e446888b086a4e4a770c88b1dc24e4a978d2ef0b36050c61852e1944224442b38b7aa4b317e465b4f759612037c5b24a9981122c7c97f8b2294531c0467841019452476203cca991d5e2efc92c8b1125c20d647578bbf00f249645888025153101e60808bc300f23abc5df925916222bac5578a990e224f7c5358b6d1e562e3c2b092f11f622cac1d3883d16fe229c7ba52f19d5e2efc92c8b1115324b86388925d168504067578100a4b32a647578bbf24b2229ca6a52599d5e2efc54c80790e6653543fcc7110ab21fe441e827384e655828e0c45505ee1fd2757d5df15321c540ed8bc31bd31564470c89f1c8221469c991b08aa30e8c9de41db904a154403c93df107e23845048a0f140e32ac4778c9303b61b944259193171e46dc8e0885083b737a45ce81db072649645884de98aa220fc4708a0719264f5c5048cab2a46499c69c9621298534e62118eae83b715449ac8551107e23845038c9327ae284c4668a0f11de01e49ef952315321ed4b0c919325c2108c69c94c31622016402783f303b637a2970c551107e23845038c9327ae284c4668a6b2a462a643da963724c2365c61494c3128200d4a964d39a5c234e459588e1140e324c50788ef107e01e49ef855123264f5ca918a992b6e108c6c194c3173a0fcc3028cae9a7323845038c93141e23bc41f807927be15448c9961927ae284c4668a0919562324535952315321ed41f78d5d2ea6051c21194c311c6016469c52e191c22324426839d074656dcae248e191c240fa92cca9907020e2c1c78b431656360e0268d830ab25dac263846701d2046c0a648e191c220a41c08393071e2c44595804d01ee49260a6934b17cd0b7636482dd0d853d56211953a9d6b17cc5ce4d3b8732444a641d24910ad29d69c28b9c942b56dc53a410182022efa4c5c0eb029923869ac855090a301e49ef85512c3229aca5a46f98ab24b82379c5ff1d69154603c8bb28203191c54c4079a7d22d0c54c81010f222f0c3b98079177e198c20f886d0aa22cac1f78c6b128e2c422a8ca9900f2518c5df410180f22efc33193e916862a640808bc30de6229c5ce86f9171e17cc69d8a2d195635742a846f980f202945df46f380f237dc5df4551a8c62caa080ca9900f22efc37c88190e66011444d8b8f0fde15445ce8851074204045958f5519061bcc588485191362064470852d28311bce1c093e90de62d0a2a8ca9929da01e69f48b43153257745ce807917861e4440e8ca916b2104c54c95dd173a213403c8bc30f2220746548b5907c24fa45a18311008a2e3c342838b0aa225c44b78959119232ac4b294bb13160ed437285d1105515463998a99173a227c42680450d0a2e3c50a8ca916b20e2c53595232c6e365c61489190aa21b944148a09140e32ac60a898b10a235cc2278461021a2dfa654c89f1c864e4c44545519532227c39987f10fde0bdc2a88f1328322d6250ac38b24c20fcc2ff94bb10ae1b9451387f1119a4bc203cd5dd173a4fa45a1838b15321ccc41f95b700f24984a5d86e50ab228545888b7f0b6a2db44b987730fe60bdc0c6897112da25646498d29213216945c78d652bf22caa4b9c3f31dd62b3451a818f12e501e69f495b7168601e45178a3511922334a5d86e51952285403e95dd173a2a642ac8a6b27d22d0c1c596372a46365c61489190e662c440f08453271e0bdc59587f307465dac36a92f499532a64a9b81a727c229ac9f495b716860e2c03c8a35119a58dca918d971852246446b8929145e2324a5d86e512b257745ce86b10e6615643f982f71952114c230806324b20c4c122553794d64fa4adb8b43071601e451a88cd2c6e548c6cb8c2912822464aee8a990f6a2dfc2de81e12a5b0bf42294079a7d256dc41f9523198e01e40398075298501e69f495b7107e331ca9180792986396c5bf4079a7d256dc7758b4314d601e416e826916562dfc2da85bd21322db458895f9171d54ae2b38b7eaa471cfc5d455178a6e14c42f254f3a3562db2683c6fd1a0d53be50a8b10a9db46a45df54d596fe16ec5ce54cb8a9e13129f4cb7f15321ccc501839f177e0e747a8c5bd162128562de8b7e940709449aa85750df636548c481cb002a4f8417293951b5612cc3f9410194062f0c0808b7e94072a6444d871307ca0c2c1d68b7f008a2e3c6448a2115321ccc32b85671222199c9ef879119fe1fc48e3823b05ee2d0ca768a0282030f94185864329aa4af42f986010c0a2e3c05293df142a2d0c2128f2d19f215ac2b48a2f129a25645748101155e29ac6a54a159ea22a62080c04517862b8c5318aa716221ccc9f485710b2616545f3810101a62cac4178b43142a5cdaa61cba90e824ed2a5acba90e822bac6158bb291234e4c44854a98df6153c3f754a3a946071400e54a3aad607140bd548bad6e37f2a33c80b0b253d664048f58a327340c3bf9192a8c34a1c1bb54538e06212aa19c6f710954e8e58e83a116ba2cd495d9536a67b07e41104eab86120e1c1fb8eab195d489620f8146a36f189c211886ea25319a44e68cab12ee331419ac33510a9420e1f791aa9e73151c3e64d439146481a25dc67b0975330610c8d42995310740eb8452913b072c09043a18742279c65483a1149e2b3c5498b351982228c44e8b5f16c2) (ReplayFast.packedGroup 6 0x1c4c2b883e50616202440d872b0f1e18cc2ca80d3187a31e2637ccab1dda1ccc4b284192bf60a0c3468c810d0e01e4637880910161cac397878d1ab7478c2c94c79a3e60cf2637c68d0e2631e4346871319564544433884d1e3a51c46378ee5145e25646408cab22a2259420c942103123bb428095fb0616135422f894b10860f9441c838118fe31dc8f891ff11ae07dcadd4ced929632ac1f2830b0afa46746ad91ab19da3cac73ac67b2aa133b665583e5109a2e243d48f6499031a343da8cab22a2259420c942103123bb4280830b09aa117c4a58c8118fe42ea640ccab22a23bb4399868d19020e341c183810f6a259420c94210312140418584d512960f941d6871319da1ea4b9b8b37167e2cf441c905110165ab459d4ceda3ea4132640c38d0706252c65583e5109a0c2c2be919d19022c047dd8b0b114e39d2640c7a917323204983468d995645444b284192842062477685012bf60c2c26a845f1296210c1f2868d005202bc46f88db11ae249c49e88f9120a3ee46768c0920c2389c1c680e524b2161c0b1807d040625da830c1f7044533b65b78d5b19d93ee66558eed22a214044b284192842062418584d508be0f94421894b2bf61a3401488db11f2237c49388d7015e15f4072838d18ee07dc11181fb0e6a2accadd8b808d1b0cf41a0838d005607dc67688df1812567a22fc94b1956210c1f2830b013a027c22f8ad30d1a2bccb578eed08323ee4399845115de25b46048c9315c62bac8ef867501a60d0410c9060ad5f2beca908cdd20a22b7a7dcc45f15a61a34579809f013a252c1f2884d0616219c20c845112da324c38991df01a60cf47dc8381159637e4b16c81b18dd477e56b90991f3e2b6a346c94b07ca0c2c34680d323bd2a962e889768d1b0e3c65596af15b6252c029804f00ea01dc0288073154a4e64421830b18ee1a34b1689768d1b1a3493156af88be3e7c5694aa5904a117c569894b19560f9418583ad154a2b6c2b892630e6650ccb56c5952d57034c1a0821904261abc33a959a954b2a94b16c56715ad2a96655926310860c2c4bb866708be2b4c39991ee91b3124c46c445f9956364c2be894b0c0217e456f8adb2c5a2bcc795845f01be251c561445f8afa3cac04e83e506160cf41c08aa525e622147dc8aca83f71a340fd445d88ba117ab49c5ff195d59f62428ad90b2d569e1d295a6ace30e748e55665a3a20052b2ac32d07a951e673894791f4217aab1ed0210c7a1792b1ac67500d2084a28ec49f0a3a148c2ea56278cda588618b890eab3f249c1114f0ba6563c2c42b8bcea90b137c3aa94848fdb39c40d187ed09ce4feaabbc8212b3e55dc1bc561982ea18cc64f561581d6165ab08c0210d0655f2b04c2c3034601c2b00ce7102ee17acb6d8c2ea33f467cb7b437390d60dcc43655ff921a435cb5b86212bf3162c5ca53c98b161cd49e48e22abdf16dc67655e9a656022406855e38b6e2ce2aefcd2125fd57765898b451ada2e021b9c37324d91d9633a834b0eca42a435455d58aa612442634ecb9d962d8aae2c5390a5e1312ae0c6751fa61d3cb8e86a723c61244243809522da55f2927d24f12a156de1968814a49f493c51051558ae616542c980f5182245522abc55722015356a6a8b4aab5703ac2ca55a1838e0072ac8c31f0c720a6461295c6aafb1cac397853509d155ae78287b0aad317e431082e685df0f3c739960505de1b6a008c0111e55559e1e784312a0b10bc00a54fd812a024432054d58612243aa5ed2a91775508e451946724020332836c8a328ce218453c850f00913ab64568eac98fb29acab38b7f18fa2e7440c923f29a53eae40c8fab25f9298604a80910c7a2982822ca3b26f93b2640c8e1d29423b227d5cbd9092603fc1038d489dcf03a49fd438596f22cf45c48b25070a2c2a6ebc5371c3931f65358bbd2a0a31f440b87171b1a2f0263ec66314d62ef4a828cdd173a01147738dd7102e31f491f8b109baf29ac5de9505102e1c5c6eb94bd1621375e5358bbd2a0a3374a6a4c7d965635741c68a25144e2714466877307de077c9c7845508221efc449860f0ca523c682288f094d72ef4a4b8947292e43545958dd716da2c4463e8bc1292e037c5758a6b155e20bc4f38b429baf219c5888c7d17822bac5358aaf292e206438b866310720e046eb8fab165653f451388cd20da107c4178e1502564e3a7d5c7172846525a6ebc717292e206441c83a50e2e525c40c883907022c4463e8bc10ef61df45958fab144e23346eb8b8f0bfa4bc42ff93b525d2107c83652f18846075c9c74fab98fa2f041f794970cc63bb4a2c8733200531f638b9497103247145ce915d128e525a41bc8a3106e480443092f11f550e162b38385061231f2ab3ccdd17855416a828bbaaac358545dc55518f121caaaa6c8250dd200c45dd4c2f985e4d5c2f385eb0a660052617c175185d552604a8247288941de1fa9077220954ee3818d54a9db406c90d4353a9da0d4a7b5c0e500123daaa9bc61f0c46239aa96d6031b3633caa94c70319e12a060448819150140aea0e8eff2ace05d4815552390ce42643108fcb201251ea312c8450ef618946fd4631863a18c2a76d52906452f5e33c8bd6a98719fc40a54b598a22caa616d393185949ee93d8b8ea833066ca5153e9a65645aa9dec5ff11b535de1e78d7707a5)) (q (ReplayFast.packedGroup 6 0x140422f802b11be24f4461890b12ca0c2c7fa80bb02c601f40d9904c854f210c185845f016600ac65583e510ae498c2808f0b12ee0ac446f893d0c8625944a5833d0b0e26dc15385d1000a3fd2153c0b31956498c158884307ca215c280802b08be23649de420381fe1652059c94b06160f941a08cab1086215c2c6894b1abe316c5b882d71956498c39980b318b62efc09ac6751bb902ce4a5830b07ca0d04655884310ae064c0148e270406161c05982a7026a0392153ccab10860f9442b92630a02105c22f8965061623dc47d89051186275415384d517620ee421485d102c5080e4a5830b07ca0d04655884310ae064c93185010052389c62d845f12ee080c1c880d5156e2eb48a096528407210c18589771956498c03c894b07ca0d0442b81930a020b5c0148e27035e105c62d845f12ca0cbc2138bad154e2ec485d94db054e1354a0883b9174e02bc338866f117a230448588fb127a080c8d580e4884f32ac42183e510ae064c93185010052117c4b2830b13aa261446188df121623ec49e8f6b1fea17e421342d7835e252c62d8d5f178906be22f8965129632ac42183e50616498c42b907b0a0231bc2be81af0bfe0b5c71383410052230c46f88fb127a04d47b542d7835e259465583e5108641ec42b92630a02117c2ff802b11be24f416b85d1124e0c2c80941af835e0eb46558c5b24c61ccc39a83e518de15f44a5830b17262eb4a1996ab1fd131be655845f18b63e54539841716e2485449a890510861b3c5e68c7907ca215c931896512960c2c63783410b0e036c213897704060ed27cacc79035f32ac9318735108641ec1f2885712ca06bc6378189294a0b5c0fb9195127131be0158cab24c61cd442183e510ae140483d845f12ca0c2c46188df1e16242c493893d12ee088c16b80bb03ee52ba213ccab10861b3c1f2885724c62594185858701b625dc0b181b318dd06be655884307ca105c42b92630a021ccc83d845f12ca252c185832f1c4e0d041c083910052064c46188df11b6242c47d893d1ed6161c06d897718de10441018abf17862e5ca36826501e236540d78bba8407109c21482032a6531beafd942118de080a63cccab10860f9462d885724c6140483d845f12ca252c18585c9235617fc9f38a53152e230c46f88db11f624f446c8e2706820e447b548d99956210c1f288570bfe498c280845f12ca0c2c63c8fc8882f117c4b2894b1956210c1f2830b24c6215c28088d9071e31fc63b833d202e0ac446188df121623ec49e903505ae02bc20b8163235642b47ca8b62882f01f420b904d9fe257ea81accab10860f9442b894b04e223641c7901708be0c2c63f92630a0231dc15886430afa26dc46f893d124e259416b85d1202707ec4bb42d790860f9418583b5294a0b5c7f84f958b7a23667ca8cab10860f946668c5b10ae498c0228bc527ce1cd45d68bbf0cea23627cacc5b1956210c1f28ccd10ae01145c985ff24c6140422f8a73178a41ec46f893d118623ec8d5896512960c2c1c68f6b06823e547e4cf0b12ed3ee62da8b769b472dbc39a8b68999b316c7e48bbf1f923ee465592630e6609c444f878b1b4633327e4cfb91956210c1f2885724c614043da845f12960c2c1c7897718fe405c83b91f121753eee07f85929f7332ac42183e510ae498c28082710c86011462d845f12ca252c1858fb927ce0e3c6af8c7f067a405c1588587136e236c54b8c789f7315f47cac2710c86011462d8f651956210c1f2885724c6140422f896512960c2c1c78d5f18fe405c15889b711b6159c54d8c789ecb40d45c94ee196d217e45c54e758cd22dea5ffcab714e62ffa6d1c81f1dc1333662d896510860c2c5a389770826199c80995fa9903034c2ae859484e309c40228cab10860f9442b8a911902498c3998045171e19d442691ef1dad32060228cab10860f9442b82711522213476b92630e660c2ca38856712ee199c8f74c798ba23e2c0fb94a484e3011462d845f12ca252c655884307ca0c2c1388b9314b62e2475b926310ae275428086011852237c46d8941127a23e41c78d5f067a1a447b58829199a4e72138c04518b6117c655884307ca0eb4931885713aa32242808f170bfe2a8c52f88db1296210c1f2830b071e357c8f8827098b739d463c8cab24c601e46d18cdd12ca1ccc62d8c810e6a2e648288b8a9e170ac49c181fa98b7205c66e889b1a4a1e2c4468411039e57ec141872d0a66316a73acda318f21a3465583e5109a2ec49318f0b0e6a2f243898f94954b368c3468cab07ca2a945cb91ab16e92a966d18cab109a33745524da38d1a368c3808d1f1b461c0440c894b07ca0c2c2b88ea09b4731e434680451762252c4e683e506162eec79586690ae216542c980d31b460cf4750881b07062d2a6c9c3c3294133b6a95897698f34fbc63c4c81973e41445c84c79929632ac42183e5061631e438688390702498c42b8c77067a1ccc10c80d30d52203c33986750b2a3cac93d4c798d1a252c6558809102e2d2c38692630e661aa410c927898df01f40b14aa59dae364a346c9651956210c1858eed0832454439995fb28420a0c3468c810d0e01e46768e7518de2dac7958669154a2d92637c41912ca32ac7768c810d0e01e4637830b0ae23f2439995fb05061a3473a894b07ca1c4c63c8ea1907216541c08ea098f3) (ReplayFast.packedGroup 6 0x1f22575cfc90dda2fac645909c8af3400c2bc434591c22b9c381834500ee01d40398053009e014480286da932b014403b805300ea013c03988e115ce1c0c1a290e1276923861a28c99132a1c542ac88e115ee229403b807500e6014c02780511f2923867e48f1312e225b44ac88c9192620a457588e115f5390e9c9865a95d71ba457182391596107c7758aeb0d721d1c33a91ed20f930b644f8ca91c861e5c6164f1384722b2c7e4809f013a114c7898411083e2b3c57d889f1c864c2a4cacfc9013e028457786eb202e413457b8bf3141e284c4fa88cd0f9a38b43998735132a2b1a826c6eb04722b2c7e4809f014232345f98413083e283c5678afb13ea22643e587732695405e80b904d15ed2f5e5eb8598a09b2bbc81ac6eb1f92027c0508bf3141e284c4fa88cd0f9a5d4c39983d910c5405e57786eb04722b2c7e48825013e028442688b1191a2fcc208841f141e2bec4fa974111193de63078af715be17cc329499595d62b8c3878994868b01dc03a807300a6013c02883451ef23e2480b9521159e212456b856704722b2c1888fc9082658dc4b889591192392441486b51221405e1a28acf1ef201cc03a805100ee013c0298f8904722b2c7e484252c6e32344b8896d12b2324c72486b918153e566e993b49ef308e45658345159e207457d842515ae3f24b1b897112da25646498f690b4a3b92646c23915963f247ca43459f92027c03b807500e6014c04e804f00a240d47bc8f89068a405c6468aef101208e45658fc9013a253446488290dd22b8c99d8ad30b7e170c56f8ac326c648b457b8ac7107e0fbc92d858d190532367e4809f014232327bcd03515ae41345778fc9013e01dc03a807300a6027402780510b6a2b4c99d93991ef22faa826cad7103a2bec81a880d04722b2c7e4809d0b7216f42da8adf15862b4c9b18fed15ee2b1c9c78d11107e25b42d294e29f2b3e54a5d4c8d8eea1bac6468bf2a06b08e4565841f202f203411c8acb1f9201dc03a807300a6013c0288afb2a42207456b8f890b7216f42da856715be2b0c5698fed11b22b1c184933b27321ba4334901315ee21048b45013a5de2b426aac3d11a2b05ac0384c6f86ee59c41bf42399f922b5c2de85b515862b4c1ce8239101e202c40980ff04923b4c208963712e2232441486e51a2a4a1c573423995ae16d45698c6f158e3f2404f809d0472284c466975308a638b41ec83db08222bdc5678863064a0f3c1e88ab98576023a11ccad70b7a2b0c026839d0b6a2b4c6378fc910521b9468a8ae704a22f646aa827d057a08e433f8575157134563728ad70b7a2b0c02685b515a632646378ac70dd24d245718d1515dd401633d93b49ed70e5c3878be898df31bc7b58ac29fdb3f9c5f34efb9df603c27f4c70f1b8d3f9e932822701fd3f261c9838b071e2b0c5658ac718df0c7456b85b518de2b4c932822704053e6607884850fc93e5604e809f1ef33dec5094f6b8b7a2b5a716c3ef2ea536f61f78ac69a3f2b0c2dd8ad68fc33f4cae087e12c1933a62d98ad299333fb456f4c7991462182637c5b50b7a2b4c07b8ac2974b2a7c8ec8a9a956b55343768bc8951318cc2f3494f81161652421c0a31ec5147e28f85ff0bfa237a28fc85710a60fcc39f88de89af334403844d582de30ba16bcb752972028e38b84d7179e028c1f782d716ea4d0c26a95e9172e2f0c8d58a1b08be202440d88191b7a53545dd82190cd22ec412a86a888bf0b5c7cc906485af135c5e780a307de0cbc53d8abf08be33845e48b4b1bce0c241c18bb10e6a210c91f8b1905ae301c8bf8a2101a603544ac8f9f170e353c086851f08360d947ec892b10b10b5e42184d7179e117c5e48bc31bce2ec439a80a319c22d2c18482d707de1c5c55a932b0ae25764a8496191d4211e400a894f224a315ca5e484389ae2f3c22f8bc91bce2ec439a80a319c22d2c1c1832f10322eec421932b1f3e576406984791932451a421c45f1bce2ec440c8bbb0cd22e1c26b8bcf17921cd40518ce116960e0c18483ef180e45fc51080d31f3e147a051c4d7179e0b5c38b8b33074a332c05190d5107a202c406942916962eec5c388a7176219a45e487350dce210ca8a89e52cb208c45b080d124ca109c58c8c151ad9279603888d9891e519a421c2d70e2e2ccc1d2883d114e43545dd8ccb28522ec45e486e709ae2f3c39a8669170e028c5a5880d14f62afc57d8b7526861354af48b97084e17e463a890f1be6214c7a38315062611fc23e8a23117627d44c79537117e134452e44d59a3e2a2222fc2d7114e1c4c41995a71079109e4e58a1b0d32215410c83d927fd105e11482331fcd0b5e26b82d7200a22b469343b98e2e0ea4b69804d01d633a403842d79ef2401405b8713128e0ea4aa1881b18790a9e6288e2c835f139c19640bb8a52478a059c41718b606bc5e6832f077202cca9f82a681670ee420b81af016600ac22f89651956210c1f2830b075a2e94644926310ae0ac428088c31e16242c4bb82d7017600240fb96848773105c0d78c5b179a252c655884307ca0cbc42b953f202d0b5e655884307ca215c05989652bf650840fb83b8835f32ac931884307ca215c28080b3056200ac0d7845f12ca0c2c20c95fb284207dc0c488df13ca0b5c4bb83b98ba202ea16bc2b1242502ee0598cab24c60ac442183e510ae))) (q (q (ReplayFast.packedGroup 6 0x2a3c55f803d007634a420f959c95b72b6c38b8ab695b71b9401e803f15b62a2c3878aa719ea23bc507871526922aca56dc5b50b7216f454b8aa3150e2b5e07b8e211fda01341d181e706460c7466f814c95a7203c33c86772c292b3e405880f154e1aac56780ff152e16d42db8ab7247e2a1a567c229154d2b2e1898f34958f202c46c85950cca01c407a930095871bec6a682e519612966666896f141220a4b3686e505ee1fda514c5b316c9285e5b185ef16f1276e738816d27f5265618e825126fa0e5c9bb9287017e0d42470ca8310922e5246ac7fb10821b0c5c6457982ce5b0222fcf2716490d1614c829102e2059c26e8070854f024404995672c0909c65c880b71725097e605817310d508e60508c091dc102868728e22813f0dcc044913c813b1b54ad14077812e57343954051928e1c0433d879b00ee337404f809d013e33740228051171201d62dd8b7680a3027c66e879b0cf628a40288053a1822cf2028c09f19ba1c043cd867b10321b6c11d824b00ee011403a838901422de4086805321aa407c59280511b960e8413889568143027c66e87010f3619ec03b804500ea17cc2dd81df07121c0440c86db04961b649f290d5203e2c8425283ef19060cb420983a0813f3374380879b0cf628a440c86d90db6092c03b804500ea2c2c5848b01162e17cc86a8aff22364f9406980ff0b2e379c32384a5094e123c2748a1680eb01d45848841162d01d603a809d970a16ec5d1407790321b646eb8ec880eb21049f190f880e701bc7e8405396ce1c0440c90d51b1a2c945d18ed72236251c4ed40518cf62064380832d00a2117c3cd8e8a80a32de402890f706b234a4517895900a6251c82f4053a1aa4452028c0190cf6219c52f8aa30c1e3c740448a81128e405418f8325161656d45928b3d00462e8a027cccb25a10066028804f00a601cc03a807700322bcc04e8f8901422bdc04f8adb2a423cac11c871720d6097c1a242398472265456b409f84722b5c4ca801915e6337457d809f01422bdc039807500a201dc0278053013a3e2415385f915a6097c577858b1bce2b8a12fc01904be2bca153c01915e6337457d809f0af22b4c1538aef04bf229c6fc883319a60e94405825e854f00645798cdd15f6028457b884115ae01cc03a805100ee013c029809d1f12580c1538a2d074a32ac6ae8ac6813f006457986e50e26027a2bcc5790473028457b807300ea014403b804f00a602747c48ad700322bcc56183a911aa2b4c7958adb0bf208e457d862111c22b7c3d48aef0b161dd457182e71d2250a46de48e195ae2b0c46a8ce884732b0c46a8ad300322bcc56b8cdd0471235600c8af311aa430c57d48d580322bcc1d482a715de1c4c41c880b10362f9c12fcacb04be2b1a153c0a115ee01cc03a805100ee013c029809d1f1200641538af2813f027c57742a78b162354571425fa092028457b83ef07065d4c66d925a8143027400c8af311c2028456d8549054e097c5618fdf295a48e4977885b1f3e4554b2580ea84bf2b5c00c8af301422b6c4708549054e228c4ca40a195ae006457980a11586097c57d8cdd1329097e0508ac311c2006457980b715de2b5c039807500a201dc0278053013a3e244228621013e1b9c6708ae315964cec74d810d22d62b1a050c8e100322bcc05b8aef00e601d40288077009e014c04e8f890752028457d809f0dca1b9c41c933b15c5028600c8f5715e5027e56b807300ea014403b804f00a602747c4809f0142097a4cac5bb15bd23865698ad711c208e400c8af31146402a470cad30af316dc56b4345a732162c57742398b662b7a080c3831a21027600c8af31be2040400c8af3013e02741c083a507520e7c5638ac31596107c184845312e225643d58ad6820300645798afb19ba2b7c0808af7112a20ec68f410195f600645798cdd15be548442085f3020200645798381074a2b1c52c8e2c820300646f88af2803332644ca8af700a2014c039807500ee013c08093990af21bb457785590dd22b9c372823915963f2404f88e100322bec44f8a110fde2b3c39993368033265457b8019047608e45658fc9068a107c41f897112da256464983671a52169456b4a11903a30b24cac05100a601cc03a8077009e04049cc85790dda2bbc9b1805100a601cc03a8077009e04049cc85790dda2bbc45286e915ce006411d823915963f24567929f1c922bec4ac897106892386028805300e601d403b804f02024e642bc86ed15de1ba45738789276915e6028805300e601d403b804f276a0144029807300ea01dc027810127323f2400c823b0af23e249e3877304725b1c4ca8aef1052284c4668a07182a2b2c7249753191a2b3c1ec8411079e343418f8749158e38b457b4579932a2bbc7e488291426233450889c5140e305400c823b04722b2c04e80a10f1223847248345191a2b3c57d9521082230b42bc8f791125238640e88e0932b3f24028805300e601d403b804f02024e644148a13119a283c4fa809f01422bac3e687730e6a2bdc81a8ae70af223861a28afa8af33f2404f809d103a38044468899193104060808ad6868b08e45658fc9013e027420f84528033326403b807500e6014c027805100324ed2080c5b51bce2b4a00cc99515de0d143b98aeb15c62384573809f01421e6c57d8ad70af200643998adb0202) (ReplayFast.packedGroup 6 0x2a2c59e8b3b0be638bc4388b45151e2d0c3c68513167e205c0518173107e2ce4525880d1012132427184d90baa29744ba891f0e7e28b45128ce710ae1044b1883d90742158c0038d54951f4cec52c4a8b9516206c4388b45114e29644058b431cae16540cf90d29517206c4388b45114e20643fc487194b2213440d904b102e028c3da933b10e12a1e40b881b101a2024b0294471cf9296640b80a3109a206c59c904b103220344048f2b166e2cec2fc862114b221c45a2877513d20b9c1f78b1a94b3206c59c8b370b6616dc59e87a9160128de29d8640913b0dec44e837692bb207c3c59295136a2242470cdcd16b91d6638a84bc8c932f345ae8bb7175a2d1c3348f2c8a4b1cc4299967e8777211caaf42b38e0619ec32441ab91c206aa04dc019000625941888c0b19f210947b4915922fa14947978083016a24f404d416596ca18445b34101a40e43d203dc3b30776061c7fc403f907e541a01ec1cf0c8100eeaeb81650349000e001803d156e1d64543400380062a2c01d8be700f5000e01d803f1566000c55f82b3151e107c01e8ab7071647fc4ac8a2f182a01ec54d85b921322a8c0808a9f15762294b3c4003807600fc559803d156e0acc547838b00f6000c555879112ba093c54d85b91546268c508889f1122156455d8a93082229624aec0031556207437e90e1155d00fe01e8ab705662a3c1c591ff12be284c03d8beb209d00ee01e8ab705662a3c1c5807b00062aac01d803f101e1574409829f01fe15c47f3824b153e2a2c8ff895d12be245450985b10c422afc67f936b15662fac55349a391323a645688be70b26555446884068eb316f454d42b380062aac12887030aea0acc25384a50eb2268c543839d2aee046c4d4c67f250d268e54d803d0b7a2ada3acca9b00062aac2ba803d156e46241ce85bd150d0ace0018aab0e06094441086df0cf62aba03dca97007a502455b403d80f6268c54d803b007e00f455f8045153e159c57585b0807b000c5558df107020acc551807b1346305437f8a9b007a00ec01f86190b6216ec4028a8706ca497454742b380062aac37f881919ba471455f8abb23522acc3ac8aa70e6a0aca3acc00315561d6466e8abf00f6324c37f906b1f561dcc5d247599536337455f8003155601ec60a803d152e16dc5438cc3151636244f38a8e80f7286c54d8003155600f401d803f19c22a3c03d8aa30b762a1c6618a8b06120e0c1b2895d12b224545178df70eb22afc30c8d2f0ffa16c23acc045112a2a7c55d85f3233101ee6708a8f00062aac37f88190c8633748e28abf157601ec080c019083e20fc54d894912da286c01d8a3722d64544776830907060fbc0808621031e365c280833d0b1a26da159c003155600ec4f390d5151e384c545400380062a6a003c78d1dfd001661282992df1000e01d803f0eb22a7c2b38003157e00145758cdd102e16c455189a51956001c44a8abb108217cc6ae807b99962a2a003c00500062afc40b8adb1065001655b8acf0dd22a9c2da8de7152d000e5678aaf00062adc37586e915662a9c33a87471bba42c2001c03f0eb22a7c2b3803b0c4216c44d488ef134e28bc4d289751956211403d8007000a000c51b8adf15462b8c55980b7157617cc2ea85d705663a4c42b87410e7e061c53f42b38eb22a7c2b3803b007e18842d889a7145e26a44778adf15462b8c55980b7157626944ba8cab146e0aca56fc03f0eb22a7c2b3803b0c4216c44d38a2f174a2b6c35887730eea2acc45382738ab220f413987f6959f1d6454f856715b61ac401e803b146e00fc5678ab715be2aec57585b1134a26a4655897511de33d436486cb154e199c3b98aaf04aa2bbc55f877515660acc55188a72ec10ace00c88410be63a4c42b85d50bae0acc27a818721752bbe4208cdd15461ca42f9938a95d7188430880a319ba2a8a56fcacf156e2bac56f8aae95d702dc5598759153e159c01d803f1146225455f8f1d1c8e580a56fcacf156e1d6454f856715b600f401d803f1eda2a9c67a89dd122a20cc2d888170c422afa567c759153e159c56d86b1007600fca048a970b7216f45518a8715be275c4ee88ef139a245450785b10c1e188455f8acf154e19a4575934d08f22bbc55d8841195620a41c0885512ee0f64198830722262a2a577c8990cbe164c2cd81411edd2bae3998aeb14d22aea575c733154e1cd4757976315652b3e56d8687159d2b7e56d803d007e33d45538acf89262b3c5ec475995be2adc3ac85b915451d6656f8ab715d62aec3ac8045157e00f401f8aef15661dd4365940913ae23bc54b89cd141e28c483595d9154e11e49a693491bb21ccc5458d0915252bbe56f8ab715d62aec452967921611d6637586e915661d645534aeb95be2adc8588571155e54245758ab315be2adc56d86b10ab2370c2de804d150d2bae56f8ab7008a2afc2c59409154e41ac54b4adf808a2afc56d86b11e5615c456f8aeb1566004455d858b209d0046451801095d73cac7cf80d30ae202dc6fc88a715760e04419881b151e2b9c5f38a8b23fe329c92d4ae7914e3cac7cf855921a6067c8804adf808a2afc56d8aa30c322b7c4d489a711de28bc5718ab315ce16ec5434ae7816e2aec92e926f151d2b8e01e803f0eea2bd43664adf808a2afc551861915b600ec01f85b10ffa20142dd8a8724ba)) (q (ReplayFast.packedGroup 6 0x23121ddc00300322372041c0030032020a1dcc01911850ebe00c88de80bf006402f429b8032236a12fc019185108b600c88d68367000c459418780323002008c8191e56205c40d880d101620240c38f9f2bb200449df959b02ea06cc04782c7058a0aec1e792f3246a03049e682168367206479581872bb200449df8f9f2ba24bcc0cd880b246a4d9c11680c08023206479581871f3e034c0088007102e028c40481b304be0ebc968830907720a6c1d0838326460f6c83443b984be061c0d988191016542479595d90022205c406850f0ee20b1c1dc87b10e320bccb14950e8773061c0d988190022097c79595d90a1e1dc416082c70e66205c1d792d11f3e034c051881b101a202c52883b92036327c617860f1c750ebe40c8f2b2bb220344059515074a0ebc28796b124410ebe1d288191e56202ca8a81b32a123e7c0088817101a20241328db70116137c1138bed245255acb7c429b9032202ca848f2b2c32005414b81b31f3e004440b880d101209946db942724321cac26f921b2c1255ac060425f90324cec79541b390321ea4573418790323cac38b81b3074a20f440b818711b20a6c45680a3103620347ef9595107e4cec003880b1012164c2ca848501f2022c0388e57051e3b3c5f68fb72a8a0e847e583d90ee608ec188825f13fa28bc516895913b225941b483b502a6327c3078389160e2c3458786690d9a16b4796429bac66278c7cf41b38032206479588d9030e4cec00388170146206c405829b016e3e7c0d980d307424aec7e5950b2472211ca1884e52046406c5178a350bce25344ac88cd0c1e18f41b18361282e303c7c281a725661aca14dc8191e564cec40b829b2d5222b44868d2719350a6e40c881b102e3cac99d829b0e2e30f4aca902300060064003881701460ebc52f8b7900462c2a1d7c0190006001c40b80a3267615f440c880b075e295c94243af8032000c1f7841f107e0c2469786190b7628bc516967514862c34587894d12b232ac39f87410b9e3adca6e88d685371c5c5908b2525a230f4b8b41b389aa06ca0c3c18710323caca07806f1016164c2ca93bf090a566c0609227051a08ac543418790323cac14d8711103630f440c8f2b267643c403c8663102e028c40d81871436324ca3d8a7527f1061e406880b10aa0f64abd81870b290a6e8788817014620642a48f2b26765aa44868619287a001c14d8dfd25a10a6e40b88190a923cac99d890d1fbe326a0c3d01b185d001e40b80a3103620648258007169202dc5a28775030e0e8414d8f2b0022376451a88cd0b0a48e4b62429b9036061c0038b4905361c2cae08b428537206c0038b49016e2ce440b80a31676188440c818707420eec5168e2f20962cfc33491811036001c5a4829b167a350c5a1429b9036001c5a480b71672205c0518b3b0c4220640c383a1077628b44ba8e2f209640a414d83af16365c442c2c81b000e36cc5a4429b9036161459c4187902e028c825881b1672001c5a480b7030e135459d8819011a2c6c0c0806d00d60a6c59e8e2f075e161699d9710875f2d145258b3f214e0eba26ac401101a202c26a43af8032000c3348775108a580c5178a31139e27644888f9d13ea4034a3a830f1f4a307214dc0b714f255e4ab2876a830f206c0038b49101620240c3829b2af25b0497794851b52334459b429b90362d0a0c3c81b1686206c0038b49030e0a6c7178b39102e028c59d8621108a412c05b8b452c0628b44ba85d702a620644049579182259bc59e8729298e01c429785b32c722cda14dc0b71032202c4048549182236da0c3c81b000e2d2405b8b452096205c05184c9030e152426f81b3ab6a01c20c3cb39167638bc42286212422580a003c80b14b2001c0d98d5b0032206c5458b3d03662cec2f98e2f000e412c5478b3f0cd221c45a28b43102e028c0b9883f1672292c404829b07420ebc1488297002a069c2c28ebd00e21dcc2778d7505ce28bc5168911195625d474985d70e8202e40c393a08b0b206c52c829b07422a2c59e81b3167617cc40b80a3107e20342c2885707b20fbc4fb8b1a8b0b206c5458b3d03662cec2f98e2f102e028c52c880d1016286c64989691f4645c21d7c80d10121cbc3988e57028a47343c7429b90362a2c59e81b3167617cc40b80a302e64af20d9c0071516202cb1e8a59103606cc4388b4516861e3c4068725289a0a6cae583a08537206c0d98b390ee62a2c59e8817014635d4516881901662c6c7ef85bb160106ce1d7881b14b22d0c40b8a8b10121cac39484df09ce06cc0388fb7052231cc1d080a3011603ac58d8c5b12de44d20d9c0190006206c52c8871168a2a3c5a18809075e1ca4273872b000e412c59f8669102e028c545883f1672292c0c08585074206cc39f874111ae0a6c0f98d6f18e603e458d92bb12224c8a14dc06b053605b4a2b8c9e8b0b203440495c305323844aeb89da875f001c40d8871168a2d0c40b80a3151605cc40587331cae58f40d983a102de45ea0d9c81b102e028c5458173257d001e40d8a5910e22d145a1880b10121e3400395d30b0a139404785ea800f0064001881b10e22d145478b430f1a144c8258b3f0cd2205c0518a8b167a05cc41f8b3910122cec71785f3000e3af439481810e66388c95b8a1b192625a467382df0bae0ebc05c81b31e45001e00180191036) (ReplayFast.packedGroup 6 0x20642d0870b1aca04444f1933b174d1c2e4d389590ce219bc36681110da747ac2d846c190324cecb7445a187062ba42be897506c20d8c1008113022223dc8d38273045a039419e833f07b606cc5c685f109e617540b08463116a242a28fd253146a233451989c5145e25644a68a2d04e2147c2b3926d0b42359228fca5716f22ddc5be8b811f0e15bc20f8d891aca0e0c3ba823f234e1b3445a890104e608b42a285f113823bc40ec811684e70fb497142719642159c59142559d4a2daa080ce7516f903be00889e51b72001c40b80a3101a202464680ef14a6107c0808b7303fe2c7c36089e92e41040640b80a313ca00440778b65108a001c20f8ecb1146326458f916b1a4e3a3a077c011000e205c051881b01de2ddc9368255114604045918d271612312c1ec8c788203205c0518011104a09541388c8d0eea228c4f28db9000e206c40c8875011a481c08083a1227a0c446c38a2c84ab205c0518011103649b452d8c8d13ca36e4003880d10122e540ff8b230d822e442c589e9171507fe1c189f712b2173a077c007102e028c20f88170146211464689e50022001c40d8819101a202436982550d8227a40ff851f01de17e42c5919f25a63ac4399943d07b2565c5f69219009a348a0ffcbaf0cd229dc05190cd170a21146dc8bc71cd6558456a8df5154228bc5168a31146a562438b804d0932126c24e8315139e27644ba89f5119a130c46f81ff0baa11e44c7966084ab1b4c40b80a3108a32344f28011000e206c40c825504e62e14ac48acb0f5228bc735427384aa1b4c64689e5102e028c40c85f90e161dcc3ba80ef114e1c44139470b8146554c566873307de4b4445387f884ab1b4c64689e5102e028c40c870b114e1fe412a8cbc8e171c2c40b80a3108a001c40d8819101a202461c877510da28b465589df06124aec5908b31153246ac3998b2b0b6e0f643548aff243208a41d4804d04b64dba4efc8170146206c61c8775108a21b451a88cd145a32ac5178959129a1c2c0088db9103220244888f870ce232f412a86a70d5212442438233045202acabe80712d8e00e40c089df2046534497492b322de330e366822c997b2f045bf918f16551b4e40b80a3108a3234003881b016e228c64c8ca70eea1b4c43695651dba28bc7b68d2725760e049984ca7abde2e02369cc991146205c0518845191a00444f28db9000e206c40c877510da28bc4a68ca718a231e495d83d91222349c33486d2994f1dd4422886d145e36e49ef8c9b9ea6244264cc8a3016e205c0518845002227946dc8007103221d40469207074231f49ef8311214a4b12646c9e5102e028c40d881916d656f46468b0f0f52434440b80a310322df40088b8d16d632345878103213228b4655880d10122ee49e4918f174e27a45944c8d903216dc5be4c8b94a62c140118b1e9907161411649e5a676279436089e5016e205c008932b000e028c40d88191016164c2ca847901a602dc6428c83219a188452d882f1645321652b8b85105e2c82641c41f016e320c642886f22d628bc5168b231652291cb748b27139e25644d38cab0ace58942d88019124e1aec3d4902306cd1aee35d92eb0d3532165dc8baf172a2cc4334856706123fdc6b24c83821a2094098841f016e21bc5178acb105e1ea457f4acb97722ebc5ca8b310cd2159c82c49e58022001c40b80a310322094405933b15964cac486851f083e2794968830922d60e0c098859501a62bac64149e5a8ce205c56588190146206c008933b0a3e57c45178959000e107c486880b101254542ca8be704d604346b6838906ce0e8411d89e5090a022c11594aa99072ee45d78b950cd22a8261ec80b1a6201c2565d33b10161654451906d10ba218465e94228a3f243431095ff1721000e0018aca8033006428f4bff80322ffa615c0191e1530a600c90ba983b000c00c9224982f000c00c95369817000c00c91849803000c00c938497fb00640018c1697df0064001941e974b00640018c2a84d3000c00c826895f700640018ecc95ef006476d43df80320f7a0ffc003003207fa032c01900c917b600c80030bd92bd600c8f4c906b006441a4af38032000c6a041478032000c0a34aef80060064898482f800600644174aeb8006006473c40238032000c0114183800600640c14ae780323b52571c0191c992b7e001921e95b7006490a4acf80324f5255fc0191c512aee0018d6e956f000c00c97689567000c6a5474580321d12557c01925212aae00180191ff92a9e00180191e6d2a8e00c80031f61173e00180190b9d2a7e0018019222d2a6e00180192e5d2a5e0018f8c9363006400189b08c1b00643064a718032000c5384a938032000c7404a8f8006006498d4a8b80060064b2248ed8032000c4764a87800600648a24a758032000cb114a598032000c6ac4a51800600647a749f78032000c79449e3800645024edc019190926de00c800317dd239e00c933491cb006400192e491c7000c7c548df80064042469c01911a5237600c90ee91b7000c7ea48d780063f62462c01900062392461c01900063d6a460c019136d22f60018f0e9177000c00c8f2e916f000c460400f8006003a45ac003117922ce00188b690e3000c00c8f80907b000c45d46cd800622d2359c00300322ff22d6c0030032239a2c2c0190006238a26ac0030032)))) (q (q (q (ReplayFast.packedGroup 6 0x284c4a58c15119a0d8c1b092e92516044c11f824106a61acc591892307de088c19d478587161ba4a5d8a09141e281c50989cd11de3054466836306c22a3c0888113048251d435984d5124627b43c287351afe4ba49738bfd25d533a644988090ed118fe31f832c99b716b4496824299b3079c96a8148913b33643d089c0864f0c9c44e453d938221fc440853c99b355042214cd3800e337491d8895016e2b2c94996c2999b03fc2cc402f891e00ba190c321298532f6113947699330c7469d435787460d5a646c67b187131e607b8be7262203fa61cc79d0e612fb6aaa8c1097d30bbc14c82bb0ed52b565858b79167a043488a4acb800e18f400a94b31e792a6607b83a3009a492253fc67d2bed28a64098fe686a703dc1d1823506a527a6003870493cb208436d49df8e120e5c5f449c1887237924ccc2492dbd263e33a971d0d59240662786ac91f303d40d248f78d061cba46fc17728f122d663e8bbe90eb19dc33c80e890372084a434819a1be2c3240bd22726ad1fb60ca88c08f5b573c28f471180f2214a369c175012244641e88a490fda103a133c14b04ce052228fc175193e1b4c1968571039e073428f90208da715c40ba93088a3f05d41e8911909be50743f6807089eb15c42468d13277d0e9e2b8862f0bca14a432e42b78ef2415a115c7a30f421eb20c3c23b030e02ac0fec2992cbd03be73881770bd5038e470890e80972e845c193fd0c2201145c940258ae230ba008ce8511a633da003c0ef03fa00947bf81fd004a20640778ba30096004440b80a32656001c6978a2f09ea4cec5654025809603bc0088007102e028c40c802514be2e245cd8567083e038c27a81ff1649038e40b801101de3c740fe932b0146001c0128d29145a25d46558a2f12b2012c5c4856710322e6c52f822b1036203440588091dae4b4c2e78fc510ae175c2ea8733164a0f640a984c9074e46841e8935707aa4be41a78445056e0824074970100e2120c9528476804b08ac025881703fa004499580070146206c9378a2d1956038c27a86d30be63574012851e8da713d440b8011000e028c4058a5b16461af6824882e89eb346c11540e3800e205c051804b24de28b465580ef03fa00449958f1d1dae4af496988571aba0fc41f98a2901de205c0fe8011265628b46558ed710ae0f641d08db912ea28bc4d0822b02523c7440d880d0bae17540a984f507a24d5c22281a70d7a0584484890b11f20ee4071802d19b11af6077801103fa3b5c6dc8a2d0096205c995800710320c5408889770b661af45b5422b81de4f94077881703fa5654025800701461b4c11585bb14be008c59246d381de205c0fe9595009600449958f1d000e028c40c880916122c3c5858a430ace107c93785f3145a32ac4ba933b0bae1754aa38b0d099219a4b128e1915424af442b94d30e661cfc18a83f30e5208b43c78905034e0582115c04b102e001c00880ef0e22159c08681fd26563c7405188191016202499d87f90da617cc2ca8593173603e4242848f0cd2107c6948389011601c47968a2f04560e844ac91b329551fe62dd8b988e2316ec5c446d3821a159c2dd8a5f17362e6420f8d2925a619a439f8741145e28b455089a7195625d418983150b62215c2ea849d09360fcc53f404b81de205c0fe801126563c7400380a314ae2de45bb9471170a107c6948a2d146628d465589c5119a35745908711160e1b4c1c481df1de24f943da8453089e0aac1f9933b16f6388c00c873f128a097c4cc956300951c460fe8b85102e004499580ef28e23c7405180071a5228b46558d5d1642202c5f381fd170a205c008932b01de51c478e80a3000e34a45168cab12ea2ddc40d880d1b7232dc42b85d707420f640a983d126ae11140e581c11d291b4e0fe88171032203440489e912191af62b38817002203bc78e80a30da6269451686bd0b611b4e2b38817002207f499580ef1e3a001c051880d195625d442b85d707b2054c8b883d1145e10444ac89a70da5147e077881703fa206459292d11d5a41e20fec00703fa0c441d0808d06122c840778b2520f2001c0fe8311074202341848817002203bcb5d8b251642028c05b8b2d10361c5c59185bb15fe01341d4880b26764abc59380912a5a08ec9b741fd816e205c00880ef1e3a001c051881b103207f47908845011a2e345bb8b2317221dd428f926d265a28bc4ac89d9267635945c585a713fd147e0088817014607f44228b7701de28a487b41fd816e205c00880ef1e3a001c051881b1032494c517851f1b7224440fe870ba7ca16860518f1d24a628bc4ac85c10b421b0688a85b3083e46ba2e0c0a316f22d8c59085c1083e359458385a1820a0ea469941fd816e206404685a10d8207f408046c181de206472e80b7011a1684077866903fa517a2d0c3a10022206c40b80ef1e3a028c40c9253145e256440688090b425ce433489e92b2d147e6d9851e8b434e245be451f903602dc40b801101de3c74051881924a628bc003851f1222168499d81008b43205c0518007083e206c40b801101de3c74051881924a628bc003851f122215f451a88cd12b2253451685a114be2e6c59291150e162ba41c1811111ee469c0d99277067e0fb407245a19222205c07780111e3a001c05188250d821684098916a8b4324444ac894d102e03bc0088f1d000e) (ReplayFast.packedGroup 6 0x43ec10782c90e6655f209bc1ed0b722094520812728062f4405d848f00e25b4c5c48de71732078c5cd8669009a082c51f838f026e1d244318d7925de3d8cb348b5308322a8209bc479173619a43748b9f026e2fac04a8a09060a2734921827a83c720945e88127280602ec0f685b91bce2e641058a410e0619ec25d848f00e203d4b6985951712202c07f90fb0566092c0f190e10db63b445cf87730f360e0428f44bb8e0601342cd8593098e03d407f80712d823044282922b080d049e05d81ed0b7220945e88de717322904026820b147e049c2cd80d301ea01c47dd850b0a562e6c38184c70a7e15542868505173e48ac39a86ed16a612ec059827f13e23ea2295d0f91bce2e6402688250cd2169c295854b09b2514c2888aa917121ccc29c856718ca15422d3c6690d62008487c804d104a12ac8738aa90e2a514c9509173173e2e2491587350ace1546b34912f27b5142e2cd80d31bce2e64125824917362cf43748309070e313225dc381073a537c59e4127817607b42dc882517a2379c5cc820b147e2904247807101ea12ec285804d024e05340a4839d03a6351459e8b53016625bc6b04127a1f2213409381d3027a3514abd838f27362e7c5a992f501660bdc67541279a464f2c09381a50396309c204450b81ea080a0ccc14903324fea275c39d02360dea25dc82514822f4405d848f00e203d40c0847903da16e46f38b99041628fc101823b0b7243e452f81f3049609245cd8b3d0dd219a4184838705921d0439f822d1576201c47a895f11de0d942d38cf4859308ec125824917362cf4374934d06120e1c51540bb83da16e45ce81ed0b720b245c485670aa2500c87c882517a2379c5cc820b147e02ec38a8703173e2e6c39a912914124d2205dc2c900de2094520804d09764c4c87380bb098912ee2a8882517a2379c520804d03da16e427580ff0976142a275c82517a22b044128a41009a2f440f685b90aa213ac28580eb0fb5142e035806f044a1a0ca888a051cae0b04821850b026e1b5413d47db904a16545e8451f9ec63c743768dfa89d7379c026852b090a56ac25dc06b0d060a3ca888a051872395c3d096a8859301bc4128a41009a2f442b8945309d60b2478a8ede859320945e88a4100de514c2758551008a3d8c2b894031bce082c51f81ed0b7258f427384bb2d520c0c3a68f9f01d60b24b28851f081112ee2b885b90b2a15c452f80d3097620bc59e44eb8ae21f6cb1e84eb1c6211bc87347db809a14ac78a92170bc915464128bd1148201342a8857128a657647cf848501d61f6c90b963d1e2a17923edc04500d63044341828f1f6e21749f996d52aa21f6c6e14551904a07b42dc8bd114822e74035806f2d82304415c961101fe164c2ca848501d5082e4128a4115322f420f6c82514822f4414f81ed04162f9c51f42b5875e2512105c20b1e4909d65c28b7b170224344a8939084174dcc0698485091e11e459c8309070e0ad45bd829f0aa22df41058b810dda2fac13a893b16fe282403889cd1296363c10c867b07b21654b6080eb170a092c1f294ab169d082e59c855116fa2de415a885f009a1214247829f04ea01c4181859501d6082c125867f1a7d1d8625394ca8aa32de415a885f091e2dec37487610aa209d4038476186120e1c15a8b7b0dd211e45c08829127628241ec89cd269a1ccc39a876090bf11e45bd83870612209437287150e06514c5c08b7d16ee2fcc49d8a0907b22734655934d12a21ccc3b0c86317091546181804d070e0c24414893b1412281c1ec894b182a0cfc10c827b04760fbc6c48b85170e1d8442f42b5853e2f620f6c1ed104a3c945e841ed8aa207b44128a41009a0e745e8848f090a01c44c580eb0492089413b82b5058258445bf498b873a44da2a8c82514822f4413ac0f526e507b64128a41009a0e745e896d328a609d417f81ed002a04743a942ff809a0e7417f80710a56121415e82490236262a15ec27d057a09fa17fc48f0a96131a13ac24d04fe0bfc172807111b23e641bb41ed904a2f4452096d303da2094520839d009a514c4cc8045170e2f44b698a570f5a04745a7814d0aa209d420c80d3147e59ac5c2838f15d5266678a8e110c7a070c0a74275809a0e7413a8f9f2bb25b4c457848f090a335403880eb1332218a691c39d1da1347e38a8d829a1b01d45c98c3f9f722d921a9d32b0d0a4d2c1a988a3ac9a2242002c68300091db60518663265655e479042118ef61aca03ac2111716001c03a8b09187e251c68e8b8d0e262e446868b8919ba228cafc80a280eb01d4094821117162e2466e80a30f0a229c4518b91172a4cac39a858b171a43544f38b23167649b41f7876d1c2631ac08493eb1815347600397269a1b2ddc2dd8b0919830ea40038d1c842308440518cdd1712001c6f38b652e363e42108cd0d172a001c52d923f16120844591838d27de2cec9368309105e2bec0698cc11ee934365bb80072e36343445193bb171134360038fbe8f0b001c6224353909a4cac3428a83086e10d400a87a10a2621042198b3b0822296c99487ff0ff62024003881d10f62e4c5c68b770f0a2e2c686905306a634462da8f0c9a1b1d1c38487290a521fba1a9c8410ff61ffc426932914b610449958a8308662cec21b8435002a144c0038b93103a2e345bb878517160e2c5f98a09140e)) (q (ReplayFast.packedGroup 6 0x1934232808900ea17e4af480a3000e329c0508a211436253464986a9247e184c03a46a9994e155466e857d109a4b4459389e70e6a1f3a309c55519ba21341f78613121a2c1c4f3926b1671184e2fc884d0afa155466e95e9014618842db86131a52551c4428b008c9b001c8ea45158a2a1484734463183a6052a30fd2fb16f5186600388388c2f02bc0c281608c2731f46d887108c23058c48386b28b5301445ce4555800e48fc8a5454b84ea001c38b91c48a3b05c41e8427584ea001c91f95888a17001c3b9899d18f911468db82df0d6507f612481fc85c73cac44282e285530aa40f0427584ea001c22891d5174511466609592884f139400a42d5937e1614b1742a98776247213ac451170a109c6608b17055209d4003870121aa279c5988b490bbe0c24574895712b2252c51793510ae21224750836905a9117e0c684598a8e017c4cd442784ea109c03a82a9175e2ee43348bcf000e33840278b490bbe0c245508b8488a33304aca442784ea55847cf8cc104ea2f3c0038ccb19c2406c2ef8b49193e53443078959145e4cb21b4c67b000e57642b887ad2a1256dc23392ce85ab0f6c1d042a9a7de001c91f8b49170a2c5c0868275179e5624879906b166243349f44275998209d2143c4331dfd09d65c28cdd17c505ce33b84690d4d059616a8f1d04ea3d24386816508be08d4143416585aa01d41b482751e9205cc51090831bce05920b9c3ef05aa09d47a4870d1e3a25342138173055249da213c2d504ea4fbc7a4440d833a528a1b4c2d504ea3d24386807510823c74426947106d2142c33a871f2216117c6ae8a21129a49e49f7817286d30b5478e82751e921c34154c219050f142c33a871f0d5109d62aa854b05aa01d442087851e3a226c33482751d46117c39a86e718120fbc5108a2314362f6c4e789d913ea4aa46628c870a3208741438b790c2e16b435988e3055241642a58cdb0d910aa6420845911660c3c487428793b2159c3118aab1222336c18788d30d9109d62aa854b05aa01d442087851e3a226c13a8219050e05cc15483690c2232745cf436996f2493c5c042a987b20f8431883a1086633bca0c8cb8850f09d410c832f0aaa152c16a807510821e1478e889b050e18442b386230c3e297c5cf8735198a0aa44e58c5707e20fcc63a8a231e8e214c2c285fd045909d61d285550a960b5403a88410f0a3c7444d860f04ea18442b386230c3e297c5cf836902e60aa41ec83e1069e0c7c1d042a98dce1cd4334885517b6288451185ad0b0a273c48889f5124a000c4cb92a9198a280423d82a91e710da63738735065e19a418e8d7128ee109c1ec81a3121e21545ed8a21144616b44e789f5124a33141b4933c84eb0cbc2aa854b0cd21a1c16a807510821e1478e889b109a183c5bc8b8128e2185c30982750e6a1b9c9278a211446286c4e789d913ea258c4b482b70b5a24944c3828702e635c4a3b83d903460da4110800d03f236140fb840d0ee61b1c2d4851c881b001c9878893074210441d94369909a0a8492b96b908190a1e16a807516f2184c30b87851e3a226c5c087350aaa152c3738687109a09d451189f5056e16b449288ff144e233451089d912b2273c9278669000e183c2d387731126104414383f105521f343268450850f088450092eb00120da414383608b4f1b1492b92ea8aab0b5478e80510a150b563c2884d008a22b43898ce102e615541d080a31a3a119422f8c5b12ae25bc56a84bb05a9155600380890a1615c4307902d17c9154692593a51442174c488454b973612ec5be452b916e487228fc06920a9142e5ce8b7f0977186430880a3008a01d2232c007199506be1d4947c804b15c4b60816f08ca06bc01244b79e663c845b0412390b6068c16380711862143432d81c30a1e164c2b98c3d26f6196c0e181a300e203dc0a0840713564d2c6318eee80ab218c6f381e315a2218445280552bb21f942c9880b053e03fc0918bc317523d44b468bbd17d6281c649968f214651ec437830584ae104409d41238b7a078c5688c1101ea066c40c908716122c64ae38beb0c423834581405583c6218445287331bce2b4423c8591090a0154608951501ea575c0cd819f1032421c34195c70dda2fac5048a07139a324c60a869725521fecb5393ab1f960df40918d4f1cc244f430787730cba327c0e8854d0fc659fa02ac4850a1e164423c81e310c222943998de715a2209472f94ef0ed603ac16082c5057612dc02a959b060a1b945ea83a7809a373a182c6571052282450389cd19262dfc5e184bb060a085c0789523171d0156075884d104a4364196935f00aa559c3179517074e17940a0958d1096131225bc479114a2b4425a854d096e12b4412850b17aa19fc178880d2481142e4148a09139a09ec25dcba90d2e092c71943058cce1a5c86b94f48417166c069880f0d5a218c10c83d9158a20a20f6c49315a637720f1c1ed0b7202ee05d8b9c826f203c2ca41278e2a155426340bb817620945e88a41009a082c093940303c604dc2cd859301ea01c4b608c11080e15cc07f829924565a0c28282c989562aa209bc1ed0b7220945e88de71732078c5cd8669024e500c05d820b147e290423c848f090a01c407a96d30b2a2e24407855d01fe43ec1c782c9026e1c545cf8beb22ce28245a989cd25de35a49a642c99712) (ReplayFast.packedGroup 6 0x242c482883d0772019423d869681ab01d45c986ed01a60e3c52d893d127224d41d780650d2e11ec41e80ad01aa35cc5848d2316752a0e1ed807517260e3c47f8a13119a113c1858a0912960cf40c591a71abe25941d98f3f28fd23fe308807517260e3c3fbcbeb17161e666f38c3e8c2301d45c98799172e0eb425b88a1059a37641ed838f1dca331c0c287f7089d06161ed830b12e225bc4a68965067a0ecca3f82d9036a02bc0c286108fef01d45c98799172e0eb445084b7059a331c7728dd907b60e3c01a8a830fee25bc2268bef05a6245c49f8c0b05fa16f402c81e08fef0f6c185894b12ca0cf41d9947f02660b640c142cd87b60c2c1c78a2f145a28d44a68965119a0cf41d9947f089e469c226818b059a06a40578cce8f332e441d6807517260e3c3fb8a8317124e4c5bb8c3110521b9418087988fef2e443fb81d315062e2444f8ca08fef0f6c1d6807517260e3c3fb88290dca316c47f8b95016625bc22a82f70f322dda62dc07517260e3c3fb8829167635844b780b3172a225c6ff8b8d0dd24c545c547f7875a282450980b3119a2e546b088ff16751e6603a8b930b722e242de889f161215646a387f70f324e4c96e8014988f01d40f18b9281af002406b8223117a1bb403287c4987324fc17e4c3196a228240598b9515062e244528dd3171d2a0e03a8ffe94db190c0f148ff903e29b462389c08f2f10cc40f83250f2e525470881c911fd0d4e1a98a82814f0f6410c80751726170c5848c3116760c740534c3180ea2e4c37685c31612296c4ed8b51063e0f6410c94a697c701d45c9882929760e3c1c98b3b16462c241928be2984f011403a8b9314b6276c59d8ba3141220a41c7839316462c2418e8be39fda30fa5d1c04510ce32ac05996fd16462e3c5758b3d872e19d47f44b018b6a2d9257cc5bd16112bae5c5804517612b1619596628187379c0618ac515a7379c9f240c381862074b8d86f50ce649f46c9887f2266099e6f38bd0818719cc37a881d1bce4bf436c8a1d26e2092c25281cb0382030c062826715a5030e40e8a1d26e207040e586f50ce61b6497e8de715a62074252824b0ce62054061826695a74f94562ccdd28752aae5108a1b12b2324c4378d4e95531bd42498d49045e4dac3398cfd1fae1664aae95f701150dc61b89286954b1cbc39595410a6a4a02535c7890fe5297e0e694c4945703fc2c98595091e575c038494f81fe253a351c04d04f61a8c1258015140b03ac66c402598a200941969600933b2be49c9498b864618e248ec66919ea0b7466d459d9baa334a029ccc116020da40294025804a216c1324369923a152c86a8b1b19ba2d2c6608b011be20e048d48b45007e262c59f8c09144e23349788a1b19262ce49f584410d66152c48e809f166e46a45a290d516361c04003803f13162cfc6048a1b192633745a5836918fa483c6608b010ee61b64252930d049603fcadb8e6125762ce41f78a21129a4d1452588d70b3a24421b4c70106e644f41b480a49317152c04f8de7166d2476003891d167a152c66e864d109a527c74d80231635247666094fe92071c4c68e48ffa74e49541bf48d59382223a467cdff0f2232c46838537138121d6120841b06c12196303825e90bf1ac460086b30f8a145c46a4063942623345038c15083a018c227480780ea3ee45c947bb8f7630040d6c44d035a11521a9c84d26563ba444f878b06a51fd61f995708f731ee428d88550b0a0fc411647e590ea4ec23edc38b061228244a5833d142623345038c15234e5a7c771829b015a40da322c38b083e1f6c3228d288fb728d446690808f9f008c2a547a985fe0a2c00a40f381e621d46344711a5de4062382c559114a19940e981e919aa1fd443282f712051bfe1198fea884f109c39646d5853239fc32596108047172c66e80a30daa008c5d38a6719c22d04326882f176a034c39a8f9f2915008e66e80a30daa0fbc41f8007109a1934670923f293e551c20f8c6b10da1dd4537802312191b566f385ca89eb001caec857109ea48d493a81768c27107c4178c8103fd172e04f8f2b16d6184c2e546c7883e09a2309c09f19ba028c30993ef166d184e04f8a53083e36e40ff45cb8c263374051809f16d63cac5b283ef14a620fc4268b690b0219a43d48b0523ae2cdc551841f0b9649a2354d1b721c61612309ccdd013e213430986870c9a1602309c09f16d2337405191511436324c5b58f2b16ca001c3828b6f2c062d8a2aac41f166d0b8e17d8e6c84bb577c84c4213815a0d8a081cc5d1efa0f4a076c1e7023a053a04fc84d0afa155466e95e90146001c0818e910e0a338491f846505c601d47958089074203b404f8a2f145a25645528b2115fe35b458d40ed8ce6001c3b98a6b25fa03b412e821285c721342aa8cdd000e15f42328ce1014648fcaf488cf05c62c1c580841f231d0b8e2fc80df2236578a081c555000e4754426857d0aaa337423286130742028c003810325a22c9c5968b210dfe1cd4b7e8839259a4afc51083810ee629ac31089590cf601d436d82e304762b8458d410388ca184c1d08007247e040c2be8aa5145a25bc2aa8cdd01462134af486430d52551c58689e70e6a10648118b0121364e946638183271d1aa62aa8cdd01462a6c2db8a568207155466e80a314de040c54d8b128c2721342be855519ba))) (q (q (ReplayFast.packedGroup 6 0x1a1c339887d1646400418f948c90fb0fbc134830929351ece03a94bb1725035603a8b9310ce1dcc307832510fa4ca43c38dfb01aa12dc63a87b3146d31d612888211e224f8206acc69171a208406a4c6980ea2e4c56dc6e90a362e2a43ec1a918a22e3a25bd4fd28d106a603a8b9310fa2e5c56d84b7265643d40d4838b071e0e4c59d8b2316120c94b5a41a990fa2b6c99588a517222e5c87a84b70ee6183c5c48a0719264cb459d81a91042550451b4b8980ea2e4c41486e512aa1c443a786751a092b6e43e8b970ee6183c03a8b9310d628bc4648b890f0e20a428d8b8b0dd22b6a5c4c77300ea2e4c43e8b970c1e14ec5bb94fd146e1ec45c48dfb0b6a318e27b8954971301d45c9838b07262e2262ec2f324992e2659d8b891611316e9c987a3171d30fe2b5897698635874abe4b8984a2418a579c2f3039e14ec00a4adb971a1e245c74a838612456253ac55927710d1614b8291068a005426c8e0b1a29299603a8b930f0e1ed45f98a65049e2e32532c07517262e445f98829171a255440e92fc931b3e5c5c7497d8dd22e3247fc73f04bd217e07b8e388f0f1e1c40387db16c9213e07f8cb5129d1f96113834d04051f6e03a8b9307160e4c59d8b090f7f0c747f647b9a136161456d47a98cd2464c5d247878f0e2c8a3ccc7150f511e1e03a838f1725169e38782350fca371c916451b80ea1e645c944f79bce2d92194d39303c5086e08888d2814f01d45c9838b14b61bb439a810909f2029c5f58c5713ea23bc334800d047e0c4c5048a07269a31c47428cab182a086c1b0841d180225f419491831a1a587c2be848086530fcc223825f09ee1f32084c07517261bb45078a232dfa2f8c5a840a780ea2e4c3768735297628244e684f918e2283c4fa88ef117e0b3c2c58669140e3054655838b06b2296c47f83290b4e1f3417d851b2c3e460c532844716460884053836312422c2408485848a371bb439a94bb141227346388a0f059e23bc4fa8cab07161e1c427806310be146c98147878e6a1e1c8c145a780ea2e4c3768735297628244e684f918e24d346558a5b09ee169c8c191270f0f29941f98ae68ca3107435945a78e6a01d45c986ed297628244e684f9269a13dc2c5832911fe31c450782cf0cd2284c46688ef13ea0e2c427806310be248c4c6851b0b4e34343df857d08aa1fd4328860a8a371bb4a5d8a0f13ea1cd447788bf140e3054504894b139a0e2ca038c4d0326239227cc07517261bb4a5d8a0f13ea282465589cd14b6276c5a8838b0e6a1ed45c6851b24ae1f1c85e82f90f0e23fc27c87fb0d321a5c3ed84f716460fbc6268a6500c626c40c988bd118113e63da807517261bb439a8a5b13b62d445c694bb141e27d428d8787217a0e2c50584f90f711f6e3da807517261bb439a8a5b13b62d445c694bb141e27d428d87c70f0e23fc17c90bd24ae281c60a8a09139a0e2c42686990d2e13dc3dc8ee926561e6c541478780ea2e4ca5d8a07182a28244e6838b109a19b46c2831312661a648a98411043a2e5c5918b8f063e19ec3cd8a752765146e5c6807517261bb4a5d8a09139a296c4ed8b510e6a1e1c3bd8b8f172e19ec40e851b03e619b434c821d164630fc18f86388a3701d45c986ed2976283c4fa87350f0e146c3e682fb14b6276c3bd8b97171e02043b98b8d140e30545048cab139a2d441c5884d0f6a23fc19487fb0d321a5c5418b2307de313453289b10326587c46087db0c86104445891ce9507207433d832f063e08844908929048a0d84208889314eb1da48e7829714ab4e4c458432994b601d45c986ed13b62e5ca5d8a09195627345a8838b0e6a213434387b5180e282c591831f0f7213bcb0f84f90cce19a41949111171a2e3c3c38e89143e144c93947b994b601d45c986ed297628246558735180e21541f8838b1416065450789f5140e305447f8eb3139a097c4958ae718e209141b08447083a1f1c3dc87cc91ff01d45c986ed2976282465589cd07161cd452d87ff10060c2450588550d32587c0ca83f115cd1e1e03a8b930dda52ec5038c151926282465589cd14b60e2c1ac873511fe0fcc1f88787107e4fac9368d291c4624cc52a88030d32587c53a8a8294ab20fc1c5836122fa27b652a85ac9267361418983608f0f1bb4a5d8a07182a283c4fa8a09139a0e2c39a893314161ffc3c349338dda0e2ca5d88ff07e20fcc1f78a07182a283c4fa8a09139a1cd4499880306261a64b0f8ae692671cd43c3ceb30f0e2bcc4f6841d1266516c1b04a8380ea2e4c5f58a09139a0abc39a86ed14b61ffc40181f9062a282c34b8aef120b587c3f648ff940e305450789f5141232ac39a88551d4e1ffc759806315e5029e52d807517261bb459d89db16a20c7c0538fed16c91e9e1d1870f27a5195e33486119bce2e2a1d8d47503661b1436181f511a622cc8c591bc83531dcc3da83250c1e14ec435968d01aa53f43d84163881a0f3a06ac53b04a21e7c965837e818f226440f810f2696031c44787a7272502be1d688ff141202cc5ca80af1142104c5cb8b3b188e043c5c740af80ea2e4c47f8a091296357c10c80b3172a0e3c18583db067a284c4668a07182a25944e68611075a469c227844d15060be43fd8657015e2e2c3878fd2815f074c0c583db061601d45c98a5b043a1bb406a8ff1076206a405781631212) (ReplayFast.packedGroup 6 0x2c006831b08b901de10c9538807701dc01d9411171d00ee03b8b651bce01d45c98b9112aa03540ed8f990e06094401d8b51015e2c8c4be937d072e26a201dc2510e063e64410803d00764bbc741848f0aa62a34746937a80771c0c17a803d080e00ec431440784a21c0c7cc882101261534695843f0cba55bc2759301026d00ee12887031f3220846f3803d2ace00e415d80970a86101c741876b00e20acc55882990075101e546960f26ae2b7217ac3fd1329076e433807517262e446f3895510422e2c01e8b9511524ca43c38829273628245918cab063a25f432f865b2dfa19fc12b854d16a22a34113944481ab00f45cb80d5172a309c5a88f45261d0356410889919ca235203bc70316ca01dc06a8b9103b6379c5c58b3b0d6213e45ca803d14d20df45c7886323a24bbc22281c11d05076e03a8b931bce2e2c59d838b17222fac5038c150d6213e45ca841116ee076c433837d171e19ec61b875518220bd4a8a8bed16462ba458442f59016204c5f480fe83b71ac46f38b8b09f22e545cb8ad11132048c40d819fa402166a06acb65007a2b945ca80d501ba2e5a03bcb6500ea2e4c59d838b1bce2e2c01e86b1033e15642a98b9109f22fac5ca8a07182a076c5cb926d00ee04149e58d731aca2d4465f8b2283b72b4474c8a6920264ecc0248e5f080d01de6f38b8b1676067c2ac8b910d6213e45ca8b8f00ee314440d407780ea2e4c0cf8559172249b46f38b8b16760e2c5f58b8f0cf61ac427c8b9514262334504896512aa154c2a6853f007a19640ed844d05ee146c56e82f5049e1e7c4be8077251d146e0e881531cc62d44977857883b719ec03a8b9307160f64431873322221dcc0ed880b1bda03fa0edc07517260e2c02a8594833f01d45c98b3b0716379c5c5803d03b62e54572865d0cb62e440e9889917d62e5c509926d119a113c5c783d92d8207940cf8c730565076e59d8de71716029c5c880d5172e227c3c88e411121035659d926d01aa01d45c98b7714b616f42d28b0915ae2c8c6338c1c81ab379c5c580a717220d4c03a884d17260e2c5bb8a5b1a521ecc5168cab0b7a2c2456b8b2306122bec3488eec807b01d45c9860f007a2ddc3f887f7172e53f406a85590c162e3437d851b0b6a16f45b28b0915ae5dac0268b230a6e4dd426383ef287e26bc8f1926d1f26076cb3a460b8fe203541a987f7172e2ddc30787db1172281c6498e5b1a060b7c305497d81fe2b044a748b98f0e01d45c98adb10511f6e3c3884d00ea2e4c9368adb0f65182e26a89b9010625143058b230fe201d45c98b77072e347c57c460b8fe203541a9878700ea2e4c3fb8b970f6a2ddc32183ef0b6a2d9430886e9105232bc5048a131956586c46696250c160bf43fa470589aa41d206acb9500ea2e4c3fb8b970fe22ddc06a860f0b6a16f45b28b0926c62d4477280af146a2c8c46687db0e091fde3f8889f11724e4a3f8cb8f00ea2e4c5bb85bd161216d45b287f1172e1fdc40f93931722035498e8b951f322994504897d17462d424bec81f050e03fc2ca8ab101d5239e14b86750ed11fde03a8b9316760e2c3f88b9727262e4401e80d514b61fdc5ca8a6511ce2d444be880f102659245c7497d97222cec3fb8b95014e2e2c5ec8d0c8fef1fc45cb8b77007a035444c888d10161fda443cad114d2048c2ca47f780ea2e4c2da85bd16ca268c58447f19722183c03a8b930fee2e343ba86eb00ce2cec443807517261fdc5c68b7717221dd437587f116022e5403a8b93007a03543078f990b2612145c7897d16a23c840578dfb138f1f6c591497d9dfe3aec515488780ea2e4c3fb8b8d16ee183c5c887750dd600f406a880f1016204c4438b6501fe15cc0338b3b12fa083c2928b8e92fb0dfc1bb81cd073a04823fbc07517262ddc06a87f716022286405880f01fe092c7e1488780ea16d45c947f7807a221c3f88b950fee2e42443c07517260e2c1c78b3b26fa2c8a3fbc07517262ddc3fb8a07171e2c043078c931dca2d4406a867b007a3bfc5bb94d9167649b42ca8ddf1612455407547f780ea1fdc5c947f180ea2e4c5bb87870fe216d463188288fe320fc03a8b9317222ddc01e80d50c1e281c6498ee510de21ac5a88b8f24da1dd41928eff171a208433d881501fe2c0237cc7f10caa1fca25bc3252ace103620683d6807b073c37c80950c8200f45c886f901aa221c4408439086a2cec5a884b710362e2a25bc0751726287425b8b8d172a1bac613481b96a202bc59180a7172a481c5c7403d8df200f444088b8807b1be404a803c8f6701d45c993291bc51be60e7841101aa4e4c56e8e51088a14dc37c8b910a362e2c3d98b970c1e2f8c5038c9310de4d8c99547b380ea2e4c3748d0717191be603a8b9301aa183c3da87870df22554375881b17191be63da807517262e5c4148a07192627ec5c78b8d04a2479a06ac53b18ba035462d8b96896f5a1c78381a9964602bc5a840d580ea2e4c0d487730c1e03545a889c7114228bc51a88c9119a12dc5ca878710520f84966844d0e660bdc3e186f9172112de06a8b51015e2c8c43381a9240e5d6425b40d580ea2e4c0d487730c1e035459d926d071621cc51788c90f662e3c51b8b951eda2e245c5878912f928de372860f0ee601d45c98873146a2334517894d18d22e343c4895500ea2e4c358838b14b6)) (q (ReplayFast.packedGroup 6 0x30409b4075804a3bfc003807504062ac406083d68407009477f80ff10220cb439884690b2501d60128eff04050096003802507922ac403a80c1026e407a0a2d1e30b3101d601283cb000e40b42b883c915621a0cad0806d2afa071c67087452cfe14943ea8d250e461c7a012c007004a01d41c2902d0d060a64ae381452c2248ac27c94272d06141c28294430c9602dc3d8800704961c0441c8e550cb105161c295c7186e1ccc1ec82990d06008403a8025082234dc0a2871d28861e842928d250e3f1c7c9e0471d84ea0594b3a80a2828b0e14ae38c3700ea34dc01282990d0600846708cdd0faa59fc0a28de727811bfe035831a870b0e1407f8ac0870b03fc03a8025007610446708007065a344cadb86670cf61bfc39383d5070a09d438e864b1082337421b84e90a6634943c3438587b2001c07f95b70cf6199c01d8ce100a602dc41b872325de028c28386cb108a50c42cc9023070a28bc0698a85129a491a37fc00701fe56dc33d86671a260cb403a80250076104467086ff19ba10dc391827510821e1444d87878f0e17cc36583848f0f00ec13a884119ba199c029878701a603ac88d8a8507091e1e01d82751082337433380ff00a64fec0828ea3024a585423c8e1516523cec5934723912a314237fc6ff000e03fcadb832d19c21f5438e8723002a072ca3295d718225b041de872c8e470bac9ab8c370e591c76670800701fe56dc33d86671a2601d4012841104ea1c74365803b014621140b28385155617cc6ae8a848e3b1c7413a46ff800e03fcadb867b0cce0cb403a8025082233843b987230e8a0f5421b81cb28ca55041ec80a301d602dc13a864d007621141c285f3159901d6012803b011a09d44208007063e2ac42088ce10dfe203c2ae80ff2b8e0f6491383fb2b221dcc9c382f30e8a024c0e08437014621b45168cab12ea1e1c91580750992141c282865d02ca17542f98a911d4e1cd45cf9463095652dc25e4787a6c209d237fc007063e2ac4670902d24be345c9fd81cb0dfe1d143c383bd23b51e1e3e9872d2682489a3a2d20914891bfe39387d3244e141c2cc402599c201143d68445004a0bac3e9922709be5a82012c0070ae240b40128275008a33843ea8c9f0bd6139c68995b70cf61bfc38ec0230c9a4b4237fc7ad0c791b86035819d11051b5669b86d48da3083c2068e968d9703fcad546598d062b1232bce9310aa0fbc592439b864a436a043c39b010e5122238c4710da2032c1bf46118d021c740b583d48c170764211844e8b5f00a401583428af30c24550454387422d7229ac0a31799146e1c7915a89ff0fb419e41358e8e04d227cc68323f513de469830f187d084e27f8744816302c4109409b863a01247e6908e8013331c188809b001222ea22ec80f092a2f5a21fc31f103e0e642198fcd19de528c1bc440781ee50d21a9c67f2a9d0d36187883c83b7062c19e407ba29201ea0d4c6c50d9619bc24f41478a8a419a084c2992d05037673f941d039202be0ce801c807700ec62340ad84323164609403b900e00ea053c079249501de40f89b5111d01d691384950d5a08bc1a68ccc80c70e6463c403d940e30546b2830914262334504894b139a113c19e8063025602b40f08bfd123100ee5b2803d00ea2e4c52d803b171a01dc59d838b014e2e445728b95015e2e5c93688b9140e284c4648c93119a051c7758b23171e1dcc01e8ae5172a15644be865d03a6113c1f08b511a8a3c02057c03d01b9029e03a8b9316760e2c5f98a07182a04245cb81db16ee029c5a880af1ada2c8c56b8b08814f1dcc5c7803d05ea10dc21a80150a9a029c8b081a8814f00f417a8437101621ec4438ac7172a4bdc0538b8a85eb224c77f880d19d20b46148831a83b7195c03a8b930dd60e2c5f98a0f11de323c24c8b7728ea127452d807517260e2c5f98a07182a2e5c5bb8a9316a216f4584804d1356404c0d4cb95014e1842084c07517262cec1c58bf3140e3054375926d0eea325c03387fb0ffe323c1b185af16ed01de01d8b6500ee13dc5c7807517262e2c5c68b910dd60d6401e81a9172a1e1c39a81090b16315c4fa88ef059e2e5c45f8c2716a24c3c3b99209278e069c6c28cda83532e345c88b8b03b606a4534831b172e218c34182d116a234249778401053248ac2478c250a6a166caf287b101f612dc13642d180ea2e4c423841905a106a6037806b05ea2e54b60963307fe06a217ac07517261bac01e87870b162e5c40f8c2716a20c94987843305221dcc3d084b714fa4f1a0edcb8b00ea2e4c5c886eb171e0bd43ab82c705762e542c581da85eb2e3c5c5807517262e44375803d1f320bd45ca87710b163a0c5cb8c2716a24c3c21992090e3606f41eb42f58e661d5460882f5063703fc5608a2a85eb01d45c982f50b3632f423c8b232dea4aa217ac6e1034603e4ae381a885a302bc4e38c9683b72e5c61390ff16a1035638786fe80ef2d9403b8b8b0e0e124c4c64077807a2b945ca83530f0e01d45c987b500762e343218a5b0dd219a44148a09141e281c5098cab11de324c466807710aa32bc3a0873f118246c4930818f0fea227c1688b972326108c041939e80ef190c03a803d15ca2e541a98b9300762e3437486690f0e20a450489cd06b2296c1ec83e107e60fc41f78b23120a36bc39f822d00be260403b869b0902) (q (ReplayFast.packedGroup 6 0x4fbcb8d80531f96408c05240238112023400f8cdd004633846f8894700a63f2c1c080a58a96007cabd884d19ba028c1d08a5716422c1c642868d154e04ac6e8408d8a96213466e800721aa3a6c4864089800e332c66e80a30a96007c1d08089004633846f8894700a63f2c95d8381011a251c00385711f3e4bcc80d8a890565022666e80a30a96007c1d0800727de5c6c0298fcb2576408c044808d807642645178a2d12b21a3461d8afe8113007c7cf95d9082e58d4acd40238a96213466e802325a101d600f8007112a1672027cb250166255a012c20929f1007e027802500ea337400f949280eb0224027c385009e02dc13a808d02ca007c03a868700f202947198ce10cc6014c32380a3173a107c69792d31c3259d451786030c0a00ec1f783f1139e15c42c98479090a237c34e81f3040700ac573408d8c9a013e03a8687014a001c0468cdd0a9620dc011804e811b007c5bf80750d0e007c244822b007602947198ce10cc6014c003808d04ea332c2b3865719362882046c007247e02340038203188908ae03a8687003e50f40468b2b19c2014c1c1873314f2001c4128b7f045614d40d8c895188901d611c882500ea14d466e80251e62027ca12827480eb0294670801f0cc6014c433841f036209d42a580b70a920234a188a2f12b208e42e086c10b4201d49538e8e8473007c6f38ba88457023400f8b2b0e66007c2a4803b0ace02943318ce100a6107c05b9431146a23344338f1d075a209405a886307b2113c3278b9c83633384029841f047228bc51a894d119a08ac23281b106120e0c63f861310f908e60528ce1003e198caf6947b175227a40b2422b813e00920d8c01f1655040e1848ab2814b43543808007106606c46f38ce104723374051801f0362029401d822b128e014c0818667102204dc069901b2436321420885791655040e670823919ba028c00f81b1235231f433180a506e628b4655822b04ea01e475383d90e02001c081881301fe0bbc12582930f5d040e670823919ba028c00f81b1235231f433180a506e628b4655822b04ea01e475383d9145e269c4ac803b128e408c3808053000e16542c980d3203632142b3862104d24c040818467153a11a496742698126024417887af093208ec2d89153021a3dda081c701000e09a404a810284d30cb466e8ce1088a0f42052c1b1003e13d4052423984561c040d8801f000e08e402285710f5a02944568f410ce6480c5408c03065908e64a382392e3233840298947045609d400f8663007601e432b8289047628844d381650e02001c18483850ace244433386df093209a42d84385803e2dfa144c01f0cc633840298275007601e432b8a2120465c644ac8dcb04d309a482f8b7884d301e401d85f329a62c1c096905c8473379c0d8422b8362251c00388371bee080e67088950146007c05b8c7d0a92198c1b98a2f12b2457456a41b18112009404f8275112a152c8394089804a027c13a8ce100a6028c00f808d011200ec2b083ad104a06c42f78615016a2caa0d8c025013e152c00f8b9c804b2db400fc025003e06c42a5809f19ba028c6708053000e1194b8d8c8b16c506c600f854b013e55e466e8025000e06c42c085cb114e360458f41b199c2014c00f8cdd0146152c04f8025083e294c044876d000e19ec38090d5163e09a411d930d0ee643844368b6f145a32ac11c41318e66132452e40dd8cf60a5c8e886d7095103162f686b2803f009400f8275013e2d9c5b185bb19822c1200fc01f011a02dc012808919c2031406e886318a20f6444a80a3007621140298d29146a23345178959129a107c0988b2515aa3b6493b83830b420ea411d8219089a1c0495141318076285c02980a3108a34a451789590d82001c2f7923f1d1d03760628025011a314444a80a3011236e401d8ce100a60eb400388251fb602d64228309070634a48b593f71b4228bc5168131040225344ba85d70baa02d40d88463107a242430b84ff02c103160128089000e183c78e8e1d112a08ac44740758d620a2200fcc5100ea30dc60880dd011a02dc012808919c22254062832d040633840128089016e023444a80c5065a0e1438d8c3718220a243cf801502ce0f4c0e081a51982007a1c2c79d0511031644a8c3719c2031438d8e72818b01d461b8c1101ba225404680b7004a022467080c50faa080c0b583d081bb204430840c5982230dc03a8025000e037414b801502ce0e1419695b707a203146194385912a023405b808919c2080e14484a504050a2601d80a3108a1c2c0294203800e0a2206ec025011200ec44a80a3108a33840298c11186e023405b80072cfe1cc4264847508de205406e83d302a636e478e85db12ea28b469441ef8222235a06ec0890076028c4228ce100a6001c1e480dd0382069400f82890b41037601d80a3108a014c6718fe10b4207bc00f81a480eb009404480070af640b2012cce1004a01d43b982030aba15c401d80ff1cfe50740ce815301ba0e143918c110146416c915884506e613248128a2c870b009410180ff0ae211941c240dd804a080c07f941d0ae239fc0ce801d037a037400388370cba0e14913850d0a0a48aa1c2d41d1cfe067436a4203800e40b41c28ac1040656da234c53b0a5e19721c2c007004a01d456082d1865a369cadb4075804a3bfc16880748407) (ReplayFast.packedGroup 6 0x1a040ba82651cae143c77a801b052e12a4a2a803f107e028c8fc8b72807f01c4132850f23f20462002c185008a034419680052b8e39c46174005835e01140688005008a03440d780ef107e14d41ec8b33027e319427c823909ca01a401f81b11762086455a8c1a827f011406881af01de192c115832d17ca081409f8d99002a073c0e686d2827f001c1028be51ce2011441f8b330a6a0f6419685c90ffe00fc09f807103464fec08281cd002a0a5c1eb84111aca255c4af894b14260ceca4c8219156a58d4575413f800e08147388045107e2ccc29a832d0ffe0a4488c82bf05860b1c395931919c619ec33a884b17622ad4626827904f6034c1d5813f27f508ae02280ef107e14d4a9f8045035e001406840ef800e06bc02280d1065a2f2c0778393071e0e2c58b8b31169208e41348e711dcd03be02281af01a208ac002d22707f6137c00280ee845706bc02280d1065a08ac6cc82391ce209a49fd81a3243634dc1de8431084d09a6003804501a206bc11c8bcb023601d211ccc65283a1394af2422b835e0114068832d045608e20d8c04501a2507432c81b119c508e6003949c8457001c3258b3117960f643ff80d30346582490d893b00e234dc00283bd0dca0afc395867b2c824a3a0d7c04501a20cb40d784e50e421c9438c83d7284e00540d8c7ad000e01143eb883f05ad06be2f4804501a24b6c077418589ce15dc2f5417990520c94afa41658ff6282450789cd11de1a5c23c8a0c816f05d40b7857709ce1a0413795852aae01c42458014814b001c02280d102de05dc1328e5717ca139c34081751ce22f2c66f9305280654249f6829728a60934026839d2b461cc2051c0070d41022600387d6810f0a5c217817880eb421458b4053800e2efa028c251104215d43399460809f19d48548c3080470c447fb8d72803f187c5cc40079982008c027801f0742338441280a30a6a06bc1ed80530826001c5838ee312de02cc0d882748047338402981af0706007c1d0807512b2013c0438465004620940518535008a3a8c01d8413257602940038ae90ace0d8c088805119822c3c38b8d8d04ea17cc7de8cfb03662442028c947104a028c29a8051011101d6027801f074233840118825014614d4022803b00a606bc1ed8971144235846448275112a01d4028883b2e1501d641280a30a6a007c02781af07420f6c022803b010e119467080231d4628846448275112a001c6ea8acb2d861dcc029841312e240c405b85670706113417c80a512ce51fc0af8fb3257601d40b28b0d14864aac33486e712ee275c0084165904a028c29a801f009e06bc1d083db008a00ec5108c891eae09d205bcf57160d028e6708053035e007c1d08413010e013c01180a5014625c451790332862339c4a38b06814706bc6708053009e0e0c00f83a107b6104c05280a3030a185430d8165160e3b8c63580b682cb008c0c2816504ea219c78e804f0c3a186c30a80a319c2014c00f83a1082625640d7838308ca4aec1ed894d067a02c47b48129247222ec8378b631f3623f47d695fc830b028c6708053035e0e0c232801f257625641d08f69020a0f6c4a6833d01a6008c0528cf9181e28d41d488cd0c623582051c1af030a33840298383003e0e841ed894d0826256423292bb067a02c42d7804f0046028c4658a2d146a2334139822b27ca15f455985690cd626f2115cce100a606bc1c1801f0742013c1ed88cb146a23346b081d3129a256423292bb1ed2041419e80d30752052a0c2c1850046001c5bd87f9247e2c320c2cce100a6007c1d084130472061467c822b145d061643384650046007c00381651e3a09d40c2923f2b0508ae6708053035e0e0c232801f257625648a9823b129a08e41d083db0826008c0528cf9181e28d411588cd22e908e66708053009e06bc1c1801f07420f6c20984652576008c05284bb119628bc51a8da1129a233411d844d05ee2b4c115c70d003e0e841d482790432389a052c01f074220944248847014906be232804f000e48fc54241858a3e152203acce128ba01d205bc1851bb1029601d80450a69028e42384191ee5021e05b82750c8e028c48180a508ca013c011801f0742059454280871e3d0296011962c813f02cca0a408d808a00ea044d4d3009f013c0444087816628b2027c087016e09d40118b79003e0e841cf83a5009e06ba044c0870e261862043cce1010e008c5bc80890252007c1d093dd28fa2564517808d0146211ca18408d811204a400f802316f251f44ab8087013e023413a409f803e0e8400380b319962c92046c01f0742011401d884900460224029838906224f745cd8b79112a01d47b68b990cd24d62043c0230b52008c5bc80890252007c1d080070146023413a81651dca28bc5168959016651f40438b24811b008c5bc80a3003e0e84423808902520234a808a2f12b2279ca3e408d816e008c5bc80a3003e0e8420c8701011204a4003867b110a0acca3e8959145e42646ec8ee500761dcc285860f0db61294125953d1ce2179a044c023000e48fc58540238a96027c0118089163e43542a5809f109a3374003864d1d361602044c54b013e008c52987cf0112251c58240898a96007c1d08cdd01461a344b7895707c210641c6844f0112279c1b44089871a3da4095882e8047001c8ea801f19ba001c044808d0046)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xd6466d401b800e001499581ab00d2028c00d86810e560a5c9c9803e8037001c00d8069000a00ec4208bcb03564cac19691910651006e0038005007621045e581ab0036028c05b86810182203c034932b018a1cb42998145289d02de39583450e5101a60038005007621040778baf0146006c5e58a7703564cac3ff87fd0ff64c3c5a480dd10122044340867b1126222c0558bb9082210d421b86e9002a144c1c58069297608fc1208a09141e281c50988ef182a23341b1816502d60efc1e580c10e5a132426c8071170a0a845478c3b016e044c10d88f3162e1acca1a85ed07da2cc20b2c007000a00ec420932b03564c3c5a480dd1012224c2088bcb07161ffc0778baf0cf62ee437494bb140e30541b181050d022044407801b27f605945c294d101d634420b2c007000a00ec42080dd10122f2c340880f003603a468b8b170b863c3206ec007000a00ec420932b01ba06ac5e582f5289d02de003803b10822f2c3748a7726561ffc1b083630482044c08880110b7243ec44f90530eee3ebc05b40dd800e028c39580050356006c3948345052e00ec420932b261e2d240778baf1796104421b83c7002a138c26c838b18620594405881d170a2ee437480dd030b257c50994ba81bb1ffc1b18c3b020a037458b4165800e0014051872903561cac14b932b086e005426c84e3186200ec420930f16922f2c1c585310a260f1c208801b068a13240778baf14ee1ffc3fe87fb11162e1409f8a09140e30541b08363187608ec0828113162e47940738bb927f621d4547823f043603fc479847d1e1904fe003803b10822f2c9958beb20a6227ca0140ef800e001401d8841179606ac05186750e56006c1488b850636344206ec0e727f5031614b832881470014995803b1082028c52687470356031440e86e501ba030c08c40c5800a00ec420932b0356028c3a38a4d103a031407786f501b903be003803b10822f2c5a4932b103a0464208806904764bf2062c3250866239c08c40a3800e006c002803b10822f2c0d5932b01464f04062881f0866046404882971b3243fc0bd82c702ca103a062c007027e061400a81a7000a00ec420873301462d245c280c5179650149e09053175e006c0d5932b0ffe1fec0f880d102320e2ca5d8bb904b62024405880d1afe28245078a07059e1da44e6894b13ea23bc60a82910d2e22fc038847909aa161405b84ef133624840778365035e4bac4728fad0b262dca0d7c2fb0f9a16e42a34185800e001401d88410e66028c5a480c517964f0400d81ab01220a5c6bb8c25058e103c3408165929e513a09fc005007621045c2873301462d24062808f000e0254002803b10822f2c0d5932b27260bd46884119800e223452a889281df001c10c8b85175e2f2c53b8113021a2c5c1ae8e4f04360874598804d074609da068c007239e29549d940c5800e001401d8841179650148298baf003606ac99587ff0ff6104421a8437002a144c1c594bb1afe01a45078a0703ea27d460a8eb306c62e1408989ed016f001c3ff8bcb071652ec5038c1506c604143fd8d7f142623348d28a0f13ea3acc50489cd0d2e01a453b8c3b151e044c58b845708fa11ec2c28b7311ca248407592eb09720fb485b40a5903e3712051c007000a00ec4208bcb03564cac051881f1952078a051c007000a00ec4208bcb03564cac0518a112805028e002803b10822ebc052800503564cac20880a2814b001c002803b10822f2c5dc86e91692395c0c0873314ee06ac99587ff0ff60e2ca5d80691412281c5098241047e273460a88cd0d321a5c1b191a5014a10d421b80150a262e1408981110189029600281ab2656028e0518007007d028e44f88a31859023e0038f5c80d31ffc1c58c188037001c002803b10822f2c0d5932b0ffe0a64341828718ca13e477f8b490a1210441c5801b2b8e0f646129227166201a45d793c106a62ee437494bb1836281c10c8c1513a21962034c005004206ac14c86832cfe3194995803b108213e429880688037001401d884103564cac77f8c6500420a64341967f0a62149427c801b00d3293440e93ae803714a4002932b035656846a293c10036001c002803f807621047ae401b913e1982002c04501a200140ba801b065a05dc14c8683007e1cc43b484f925821394af28444807f001402280d1003605dc196817502de00fc137922b0bc6028a01fc005008a03440ba878f003605dc196816f007e028c38c85e5270e40ac73f82c7011e01a2051c6832c963154038801518f63c1201fc045007e001c29a883f179500fe2b8803f107e513a01fc0452be5006e7078007008a006c29a85c901a2001405b80a3156a139c340816f04ca3d8c9f6829709521cc45dd8773014a20a4a5d803f2a7e2d2c1639694814b1ccc2bb84e70d021fec507816511de01c4361850f2081006e00385c9008a034400280b7014615dc2738681004205d40b787fb107e2f2c5f282650e66395c8299405014a282450789cd11de1a5c23c84771dea126400d89ff052e12a45dc40a5800e01140688005016e2f2c0b782651cae50140108be5014a139c3408175105200fc1c0806f0522593c29d8af300364a04b1584a906ea4b441c3949e81472ebc41f8aea80d3001c02294550232160441f80a2807f011406895db000e0114068800502de01c405b857709ce) (ReplayFast.packedGroup 6 0xde41cb8d3680d70c9421983d7033a207c0088379072e0e7420780d5009f001ca1d401188660c940228011081a0f3a008c007103e0c9402284330022006c17682e9009e49c49879369073a486c55680698b2a50ea027c011008a0c94219801b103e510200dca49053a01aca51401188660c94022800b05260042005d3cf001500460089393261e0c9402284330da249c400d811d027a11a400a401b903e0044616939300724c3c104801b2c26048200dc325008a10cc368935b054a1bdc13d84b314bd0046003826680170f3c05783d6800b001434280451c1100160038005007621045e5804f0356006c9959209086e00440058baf246a513a027c007000a00ec4208b8503564cac00d9209086e013ca0e8bcb0b7a2c5c365944e809f001c00281ab065a00ec420932b00361e6c90484370022002c5d78a4d179607240e28167037a05c4027922b0a0a01a443b8661280501a600380052656006c3d081ab007621043cd9209086e00440058baf149a48ac8f18e7f07b22ee45e5878b20a61bac3568219040e08bc1bf920a8023202440786830d0205c4168400b800e1a1c002803b10824cac00d879b17722f2c3c590530dd606ac9048437034e1dcc53b80110e661c6c9e08069079e4f3c1eb82c7039206f403880c50a1a2d240a280a3170a07c4060800b093a026409f866503c502663fd8a09141e27344778699013208640c340a3800a06ac995801b241210dc008871b00d20f3c3c5868727820b1c038871901ad01a6003801b0e321ccc051800500762104995879b17722f2c3c590530dd606ac3fd81790c7e282401fc47915d90046003800500762104995801b0f362ee45e5878b20a61bac0d59209086e069c3b98a770ffe1ff43fd80111cfe036401f8813063e0c940bc8b31299e2d245048a0f14264f1c64788ef047e090406e872507a6054c0e28167037a2e1410d8069234602f45b980d3097259f206ec007000a00ec42081ab002200fc995801b241210dc73f80d901462f2c31f8485289d00fe00281ab2656006c90484371cfe0364051803e81b30cb428e403f879e0a4439280ee8023028c01f82050022001c002803b10824cac00d879b17722f2c3c590530dd606bc0d59209086e06fc0e693cf0e4a07140b283d90ffe03649138b31243624ec06e919b000a4cac00d9209007621040f880db14be2dcc25a859a81bb006c002803b10824cac43b865f011d03660d880d781460372008c007035e0594002932b00361e2c3cd803b10822ee45e590530dd648240d3877314ee06ac3fd8b8517d64f1c6478a09141e090424e89f511de00442c280d71662489c27785b901b1035e0038921035e0014995801b0f16414c01d884117962fac50789f51412252c0b2879b17721dcc9e3824107b21bac90481a714ee06ac3ff92770a3624ec11580d7079903664e68241047e1ffc3fe87fb00d2086c24e849b09aa16144c0899b1242151c3e282ad00ca1aec0ac848101b202f2115c0d321d62c5c0f384b8840b06bc0b283d9000a4cac00d803b108206ac3d087ff10260c7c1e0817916621cbc5048a0f23c6252c477833d000a4cac00d878b20a600ec420879b177248240d38773000e034c5e586eb14ee2e1403480db0b2e2dca0b2c005007621040d58b49064a05920d7c005035600ec420814516920c940d740a3800e1a1c002803b10824cac00d879b17722f2c3c590530dd61dcc24c968b11de283c0bc81af000e001401d88412656006c3cd8bb917961e2c82986eb0d0e1dcc24c80a282f3001c002803b10824cac00d879b17722f2c3c590530dd606ac18f8178807f001c01f81b1000a06ac196803b10824cac00d879b1772482421b8bcb040a03141c58b48840b00fc00281ab065a4cac00d87a124120594102817102ce48ac61891e30a0a12f2102c00503564cac00d9209086e507405581f1800e001401d88412656006c3cd8bb917961e2c82986eb2412069c3b98a77170a4f1403441b1800e00140d5832d00762104995801b179648249e7829925aa01d2034cf47002100fe00281ab007e1cbca6b806901de059400380052656006c3cd878b035600fc3d1802106b2096c34391e101ba489c04b928e82cb001401d88412656006c3cd8bb90356482421b8b49018a001c002932b007621045a4801b1796059490441af800e001401d88412656006c5e581ab241210dc1c081451692207c1bc8165823a01d20a2c00707162f2a077c0052656006c0d59209086e0f440b3807101bb001c002803b10822f2c24184770ae6513a062c0070ee62f2c40f837906fe0e04b4440c1800e001401d8841170a1a1c995801b0f362ee45e5878b20a61bac3b9968b11de283c2dc813f0cbe43ea034c00503560c7c192806881474f14b454069800e1a1c002932b00361e6c3d1802104b6025c3c58039251d00fe0038687000a00ec420932b00361e6c5dc8bcb0f16414c37581ab241210dc0d387a10ee629dc3ff87fd0e4a478c23a803f079e0f4c87f914d101a0c7c0a98b49111e2cc45c28387027e4f1c5078a13047e0904477968b0022086c8d188e918822dca01fc00709ba006c0108687000a00ec420932b0f362ee45e5878b20a61bac90481a70f461dcc0d587fb07b2489c8f08b31268e0e3c9a493c71412283c509823b129623bc46691bb2d165d3c5c2849d251e)) (q (ReplayFast.packedGroup 6 0x2114228412382462b4223bd1f717f911b642095a888d3207c8874465908a1aa2179c2f31139118e0368556887f0e3ca0344358cea4832213c8a5183d105e9f8816486e332940e64045808a10fa1b7c36f06e1103e07884ea881b03c49764407908a46da1e9c3991a3d0cae4079320805b00b4577409b8732026a0fec32b03f9031e9b180c6879b1bec3b043cb8e0641121e4c3971fd10f1e1c1925a878b00ac61543c1864a559a1dfc0912a910ef63c994a8876f208496343ab8f264f621d4c70314750e961cb8dc68743141c236428b8e2a0a2a1cfc67b19450e2633d84a8870b049c06743738746169a1b4c81902790d76b53813e856354c40d841fb856207ea1adcab50a690d4e8fe81b0868b225c4f74031802200c2194d29702c90bd6339835a85e3547c0b142ebad3604fa174d405030d0b4669a81cc857f54fc29a42bd97ba0592156cbdf02c50a7645b923682fb0134076817c84e34f84150417d84a201340be4033809a1c0c019419b8bd200ea0bec5750e0646240199395292100ce12885752a760af40198d948297052c003839315fe2cac14e80052d360e04022881f007600449c9930f17be2cb49d490070a262c741388b2106b201342a6817d1442286c4e789a713b216d458f8de7164e5ba439a92a92c4e244423c8307097e126467a891d0476188c807837a82fb2c7492c96fd163e379c593414b800e0e4c57f83810296013415680ed2b8a401a0a5cb2b07262bfc0038381008a207c904843b023a079c1db8379064a03c40be819b02950ab638a870f25a10a9638a828b113e2142150c6fd04a2208497e8cf1102242ca14ecb31071e061a149c6eb0d890a26423886e800f001ca67404b800e012a071c00701c509d600388e084df001c5ff4269800e1922133c007251d00c6003803084cb001c8004263800e4a72130c0072dd5096e003963e84a7001cb394241800e286211fc0072a5d08e600393f4845f001ca37422b800e515210dc0072911085600394c0840f001c70d4205800e28fa0f8c007148107b60038d5683bf001c45441cf800e2e820e6c00714e506fe00388ae837b001c1d541b1800e2d1a0d7c007178906ae00388aa830f001c5e54179800e22c20b3c007170505960038b7082c7001c5974159800e2c520a2c007104504fe0038bb6827b001c5d64131800e2f52077c59308f24d3206ec2272a95033e0038bd0804b34e416f85848023001c05e8bd1000e02f452080070262011401d8025017a5b6400880ef000a1e2c3da80cf17422f2c5d68b832a5e2cbc78b86690ace215c5108a271222233418580dd0a860e7438a804d13324c3a098c0bd024f001c54c8a4081df001c0f18bb681bb001ca978857144225345978bb70cd229cc5a394cf061249dc488821d043e03bc47181dd12850046008878b181a19ec40e804527b233fc37d8ef923c64c4c2608263024d0356003804517962d7478b8069246232da008c0bd008a1d3406a8011103a03643ef86d721c23f446304011800e02f45208007008a00ec01280bd2db21ccc06a80dd03c6004206ec1e3000e00145e58bad176e3c5c5c188e10cd2159c95b401180222d7206bc68b2209035606780070e9a00945d6813101ba199c3348bb7000e011401d878b2db200145e580bd1e2e012c06a881d01ae0c7c31c8bd08263001c0228f6481df001c5a3856d0ade15844028a732a5e2cbca6792791566087410f81df11c6250a06ec0bd0f16037498780070036290206bc00701ae2f4206ec0072db22f2c39980bd000a011478b92b7060e1d2c5a38309165e489c0038b83174216ec58a8007080e2f4206cc81d1df9035e07f881d27b21bec77c8a612bd64d3c252889302e2073406c832d25324fea06acc65026213e2067c0bd03c50316022867b1c2e073c9c98ce305d64794254846f2cfd030638a87ee817b156444f865b11124e4a057c7152cf502660038a3d0c762d1a012c025113e1e2c3a38a74804b001c5208007004a2f42034c007008a00ec5c18567009600145e58f170ba900460038045007621241d6878b00222e8440f8b8300962f442b38025175a01a461a889311162f2c4e08f1707c232242a78a21143625a42ea84c90a7a129c5db866912220c2c54c8b2e80d3004400d40258e8e07b200dc39d0e2a01344cc4011913e2572005c01108660c9440f80450016024400d837f04a60ba412c83cf07ae033c0ce817a8037001c0058045012a10cc25b82ed261e0ba4938801b073231b4a1d401b800e002c00d881f008a025421984b705d249c41929441073a486c034401b808a025421984b705da4c3c1749271073a2ab2005c325008a10cc012801b103e002c10a80991029028e0f18052813310cc40f8ed3073a01142bd80531ea20a7a00dca490036058a012c01108660c9440f804506fe09441248a49004a46d406786e102f5009619284330022207c1bc839706fe09240518261247a30b401293a70f2e026431e40a3a1da3ae44634025903e30b4192843306f20e741cb837f04a20e04008804500760014987802500f2195c51088c900a620a4035c879152900965d780c51771004600883250866207c1bf806b1d2e43fc1748eb9004a0de491e839d0d5e124c02740998a5a1fca035c3250866207c008837f00d6083c17483c5149101ae1928433103e0f5c0ce806b0022) (ReplayFast.packedGroup 6 0x2ec45f58a09139a08344318733269a1a7c5dd821904961c0c10b871b0db508364a58535065e03fc25488131016157440783d90c26034c2cd848f25de2d8408f88491abe25dc10c86691776092c38182170dbe00e41064613865e14d449d8343023e0c2410c81fd1695082e1978bc3057e14d43a784930415141e2548611203600ec28385928c2312a42ca46058162039220dc41b0ca117d63b580710b2a068c43145ef890a29fa2f6c4bd09c901b60108f0118ca01b427442798e2a09e22f5c4b70e5d17a62fc927e8bcf05bc2f28f0102ed179625d86810e51178e33f8dec8bbb02cc96c45d791c642fc41e45cb8452092c32c45c9aaae48ac00a84b309ba13922e0c4bd2456155a108c77d042116a62448605138515c633d879d0ae116862d087288b4f1ca42b185a1896e01c22cec6970d3e19b415782028b2f00440294389802a1f8c1c4411382260444137457ba56e159c0b345798cd21dd47b3457789d2287a2b9c04d0e1e153478a865c8ae312f4394456f8e76097a2abc4b30a9712f42a4c4c109c9053e0a7946b0cbd14f60b7803a8a5f12a45ec439182ce0e44583452da64a05a2292c12112d50ede1db95b88a3f19e4ac5451d82ee138a060c55901811436208918e89b3588454b44ad898a14e46e1446f88de40ea246c60f09c511c61ed854288af12cc272443b904209443d743c38dee19cc3ca824f06021b743f984ad0d4d0ede1ec83db2586058a1bbc6791c890dae33b848d0d4d0d2e0bb93fa868f00741eb42a187fa32fc07e839706a10a5627294f7007509667d08e312b32138a11bc67f0cfa03aa0eec1630362001c92341d991c60a6a0e4c1dd03b2320a0cfc16307020a8411740a592ea2594814815b2b65028e44f889080e7067c03980a5103e27043d293970145067e0528073014622640cf40a580e6207c02f80a50392067c447888d292a51cc0f841c9a536207c4e0843b0f4a4dc41b540a580e602941b5843b10fe10e440f937081970c9c065837a814b01cc052867306d5029602f80730e66207c052825904ae0a543c8889303923e9c1b541c9863a1bec36c83c326ea00541bc81c903860d2c1a3881501fe02240d28079224208da1b5c07917810a560528259052a4e4c0bc4295814a095ca1e8d5301fe207c44987a5250251cc02740a5903e0c7405288152a06224c3c88aa92879029618e881f06ee0e6402740738e66207c02f831d0cf61e6c3958073076e10e480e829508e2436a039c7330f3619ec008836b00e6029421980b7197e05e2039c67b0f361cac6068011103e0c7404680d902f2205423a8457138235ac27480732a05115e60684d92c650dae399867b0f361cac6068011103e0c7406293a92726034400a930f0a62563498b916d0dc60ae41b5834e80bf052c7a1850b165a052c02f867d08ae147c592881d02c6291c046850d0dc61b646f093af047609443729393164e001c58d9161105214740028b311412281c6d78cab182a17f42ff885502320fc4208829b00060d82286c05f094a052a02fc05f0a190ea640e839f01a1067e40e899d111d017e02f852d164d03366f396ce80bf058c1d48beb141232ac28e85251636147434387b50a3e2c940a58163148e023459085670b6a2c7c02f8b3111320314091819f0199017e5f58a09195627343768841090621542fe85ff07e2017c1d78981124e399c1108a010cda25da292c14b103a058c07882510a4a0ddc1ce95588a4b147c592814b103a10cc4e08b1d0f4a14921d4c14b0702001c07883a91b2914969cb924b1661147628f8b2502962cac39a8b31018b1e6c40e8899272e03148e744818be214920a5c20516560044596852d164e058c2408beb1412052cb74808d021e14bc58e92bb22761474046452f82962264a5a448182962cac0b18007021e078a0a5c16316560044596852d2dd22c9c046800516621cd42408381000e078c297881f00ee052c4409039049a2c841bb8b1d0ace0c1c88e4481948e14b40b18b29164e1ba45958011165a001459887352dd235fc04684830bf217f42ff8beb141232ac4e6869710aa0fc414d897f09020034101407780ee4a549c9452f82c6001c712814a8a5b2c840b18de70b6a2c7a294c70f0d4d14962fa8a9e8a3f29b40b1451d8ace2c82286cb2d0a17004459540bf8ac244bc8d540518df60c74410837b06ee4d541b681cb017e00541a8842f140601443af8e9e8a13208433f825728c113ee3e384fb0f9501461cb941100a2280c99c80710ede10144ca4505808e129c02685592ade0c0c35182c5044a1fcc0758cd927c113fe82382fe884f12a421344f593fe366cb0144ed8952139225fc04d097e43a42a9854d2b024bbc1e0405780b2015a00cc8410031000618680008247048c53440b789f202da1b7c897119d0db61b6836e818f10cc06344eb8b92190200ec5c9003905fe2e4817e82f717240bd44e98b9213a2273c5c909d900ee2f5803a89cb179401d44e38bce00ea0bbc177007505b60b6803a89c3138401d416f82de00ea0bac1750075137e2ee803a89b7136c01d44dd8c6600ea260c62f007512f6272803a8977139c01d44b789be00ea259ce71007512a62b8803a891721340028c08891321340028eb6890721340028a0a88f721340028d5c80af015c57b41ff883e07fa000c00115e90e1e1c38a8288a3))) (q (q (ReplayFast.packedGroup 6 0xa3c6278aa5042d04ee2c984850b2a00f47cc8bd9010a0504069820f028603ac30a8549145e2324595813b02623e0a09dc821046e095c09d8bf72a6a0a366be84af13c9083e59982bf1762047c5b083ff1785050e2ca80d3010a00f40b4820f29de436c09882ed0c42050c6e4420f82d21654042901b01a600f410784e321b6183c0988dc905da050e51788c9210e16f41ae934915fd05062c98485091e16545ec8f9925de218c1c882f101ea03ac1bd85f5068e0a3416282c10a9a130432e8143028236ea1c8c593090a123c07d901b06f50d8e310884523b2402445a43058c422114a66830521310d6ea8e8dfa868f218c55c83c085df10645a742edacd62c841c8944b169d0b0e21881d083070a54091d099108a325c5be403d807a2b4453488990246422466a4123807a22645348e9915a2023418d88870246166c09b80211016124c24788d11baa01c43b584e90342197c31b92091c3d01564248026807b00f402a88a50ab219940f48cd510b901566f38183010a01540b181b10612059c29a8241039a00f409486430afa04f416184a901fe21143108aa103e645ac3358111116626b42e342c3810a058c29a803d0b2a164c17880d301ea12142a196c109ae03ac42383db05721a0c0ee933308e625220c1c05300ab00f4042800700aa2ccc5e48b4b0612379c5d88bc306b62fac5048183041b083410596c108f23d820c1cde705e20b0a02ac03d010a001c6f382ed03060bbc95d8fcb0586202c254829f213228bc4a68959119220a402a83530262477402682b3065704140f38148858702142ca8cd10b26034c07a8071090a5b0416180eb07b238f449d86e5074e04c2177c085000e455419682f1101e202c25480ff053e21143108299201228bc4a688c910521b941a9813105de0c2497780551c710bc66688bed2649060e01e8de705da04a404280070c862c9c59682f118be2c845f58a09140e284c4b28c93119a11c48b184a90b2a334406980f52d8230441ec92ef0a5a113c9d192bb27d6060c1da42ed807a02140038b2b05da4aec7e586150a9228bc4a68959119220a4372835306c20d8c026823b020a26bc02a8e390b2a04dc03888131a7e03fa02ac0d3207a0152176c085165600f40038495101e15744058813095203fc422832b145e28b44ac88c910521b941a981310612092c695804d0f5e107c048836310560414a9a82ed135e0d1a24ac085000e165466892ef00a911ce649931e88e3317c3f4403d807a10164528559220219940d090c6807b0214003803d0362090429a816702c60c240ac87ab12ae25644a58a2f2132014c254859501a603ec238833c87ff0d6ca25437ba5de0cb42fa912310c500f66f38405010a001c2018a07182a00f45998bb117920e241ad80fb0b2a03de2cd8479041500f60428403140e03dc50988cd182a324c504894b139a10140038643108a0ffc95d8fcb092a354489e92b306f642643768b2116722d3c21f847307b6358c01e43ff908a03ec2ca937301fe188480440fba036141c0d183ff01f60c6a283d6c12b8e1bfa07bcc151926101404284a90b261654242901b0076138c25e860f09ba005407b838902d2398207bc0f7065a4d5a202c085041e379c0f5c1eb080750dc1b486ed210d083e25485930b2a406c30e41eb940e324c1958bc2830b18742cc40f78a0e4bba042c0f70092217c07b8085030a07c2065c3cb026102160f88085063a03dc02484050806123c26b88d903d6213c2cd880f15625d643aa83490196095c1078aa48a672c1c58196a3163111765e4841916b50dee583909916310a565e49099170102160f8808501ee061602484051132440c534408583e214cc07b83fd1f9611742028403010a0decb0b829509ae0a7c3088bb116960e241ad81848c234264517836912b223245f5849487132c641c48b4a852b01241fe84a9096e0a5430845338a6607c230ac4a90c361652299c1eb01ed0e265b08d6d170d07ae02484050806123c26b8553109e12a4880802110b614442738533012607ac74140f781ee5b0407c861f0b2906962f084e9071207940d291cb038e25aa2f0d58d191903de2f080f70c2a078c04245e18bc218540f8461f81fe089c8e4461d80763e8427146158c3a25f42ca859b1b5a123cbac876b10c50a9e430861510c50a3614690d9054e007230ec7d917b1186e2548259852a09642c945e1810a0dec02a454996fe539484c44e189c21522195c32b16fd1256aee8b5a8657211450a408586f6021402984950092217c195810f03e10cae024920710be05640b3848f07fa150c42d840508060f6418e85350bc2073cb0b84d711b225f42cd880f06560d240658fd104ae2a922f0c419108e53ec673449580a60214b60897d01f232f222ec04907fa1f643b1849508ba24042cc4127909e01c2042ca9900a6481c0938899048214d40d8815912fa17841fe8403080a09d42a184d7010a12a46ce87aa8bc3008419196c101f2178230ccab11a2e0d5230accd5037d0db618e8d9523124b7c381836c888709f413b871500710c9e405832686f7184c18e83812e0e110c405837a88870e043099707063a0c9c1bdc37b01f2135a1bdc3510b32123c024432781fe28a4172c249064d072e1248ed306f609dc0e582e50885184e54c809884171ed407f88131016203c29a8bc30416) (ReplayFast.packedGroup 6 0x16d45a7928d108e45f2139cc110b41055e1ef8adf02ae0ed211ec8d7042108de11b84b709764bbc03881db02de571a11bcc6508ad089633a874f0b82218c2e484b725dd03f6b3b80fd2219076e259851c807b379c01e41cb86160f8c0ed415b8a624eba081cb4f16720f6c6af8413281a3c6a07ac2191fa50296186834c810b2eecade8d3c807b02940e58597039604f4081813f0cd20214052805f01ea150c1ed830b011a212401e81cf039a04c40d781670096159c4bb8913122223d44eb89f1123e259c62b902902d240340ad841505ba1de411e821b09363e94528415b8cd2159c4bb89d702b505a6424815d2ebd056e45e815b0e6e019412f85851802127467b415b8cd2244c48f897713e2275c84f88bf0f9a120454f84f10ba9040e04280a500be072c0818007071a05641b780328207029407a81cb027a0214081895712de056c33380530cda19ac0b4879b2a5105a62a1805f07b600440d781c30d6207340d88d731c9214ac088816682b702940e58597007a072c05280f5035e05a4029825102b5083e029879b041719eca9441c3882a42aa0b4c03d0396073c04280a500be03d42a1810312de255c1ed830b011a21240d884131ac23b8c226827303a6056417c805301b21e6c33d81691292258c10d83b302a60a0c39593ad266505a6358830b027a15f419e833b043a06c442481670ace3aa43028245125e23ea081c6b1014a072c07a803d0206081c029815b903a1e6c33d8bf523ca22840b44103810a029402f81cb027a03d42a1830b07b6252c19d821d043e25940468849007a073c0e681b10826086c1d98283038606bc081866700a619ac8f8868f0f36294439885f10a8a1324281410392ca0214052805f039603d42a183db011a212418581b10826086c4a5803d039e04f40e6857d12ee056c0af841307b615b42e985d114a2040c2a2903113923bc20e2c66b0a55070e40e8897196237fc6ea969081eb029401e936d0386202c40980ff0042082c14c820f038a07c402680f518225b04915968325de4a8416440f58802351407a88f9279612e2107c79b1dfe10dc15941c588660a1ca0e9209038a09241bf420d9e8e256c43a41c3807a072c0f882f100a506961f68064814b029401e8842814b0694042803d0afa070c40584a901fe416c42281e3039a058c09e8543039e014c0b38ee508320f6c18588f1145e28b45508159129a259405286690cd651fc09f815f0e06092c08190e1006606c20e1c0850396058c0d2854307b61064423830b007a073c09e81cd0afa012c0b38ee51ee628bc5168159129a259410d81530386014c55080a502be19a4335813f020606c40f6c57521b5070e04281630a860f6c30a803b09c6165425e863d1c22034c0e1875303b906fe25d85ee834b00f442181a5007a416c07f84a90aba203c042884503c6058c09e820b18a2402414c81bf145a1d240f6897524565a040d884c92bca176c0a9941c834b00f40d281f083db1d24602866703da561c27c831a8417014c0e5c03d03c50696668859525de03d41534169a05e3bec40a4141896e00ec09dc5e702ea1e3a08fc249073a3b4c4048216818f1bf412586dc818318742c94091a0362b64b2a403d810a00f4048834515a2031c74c8a69021e394c038876b0346310a048c091023e109c4528ae50ab219940f481e719aa13ac29d80c0823f101404840f787265a5a048cde7027603fc254855d007a02140488535035e058c0b3813d108a188407b811f0a860c2c0198579027d047e09e8085035e00f41b18a2f139e014c0198131027e13d4a968669093208ec32c839d097e03ee10c8e7a81ef02440b3813b095214d43108845027a02140b181af039a03fc0f98159071a03dc2a1830b07b610647728037154228bc5168a350cd625344b288cd107a0cec1d9844d12720be47f840f7812204f40b381af0a6a021409d80ff004212a401e8363145e273c02980fb0532166c23c848f25de218cb608733034a4aa409f4091810a04ec07f84a910161574407803d053e02440a080f716660afc5e48bb1023e2d845f586ed07b6212450489771296082c347910481ef3e640b4862101ee00cc0988dc9145e273c464882907020bac02681cb1da603b41c7821917ee0bcca898c23164d03de310816901ed0506048813b053e03fc254880b007a05040a18a07192616f4299409182760214048820f16660afc5e48bb117d61bb4504820d1785083e14f808501fe12a4405880f007a2114310820f20120a6451789cf119200cc098882903fa01341ce82eb043203b481c838f002a2c9c611968280670e74019420f8c42211407bc0f70262525c1ad40f79f3203dc51788c9041e20a41c08032841f1b941ce850881ef095c7cc830523b2166c3b9828c812304ec14f80ff0952202c01e8085028202445998bc917621bb45e180fb01ed024640581410286281c64988450c4240240484143a10e2fac1b440919016050404881312ad905061c082e48123203c381843b012210bc292413b807a3e640428bd90b2a164c24281410276150c29a816302ce0c2c42383db0832050c07a80eb009a0e7426b82492b020894aa288090395050e0b180d302b2406c1c6833d1292324c84c848d10dd04ee042803d0282164c242859501a62f647cc820f028603d407584d70276436cb608c110d06)) (q (ReplayFast.packedGroup 6 0x25643349643155e06c40d78cf3047633dc24c89cf201a253401e81650c8607143ff8fad068a0bdc027839d009a12fc07d8276838b07344ec8167027e19a4b21811528ea25645578cf30abe2614129830f05390426006816700ce02b403e8a2f129a058c01e81650abe04f41d683630c860bcc4228621045e013c084837b0066200c34581b1067e163405a410982ca059c2af8a2d108a2614117804f0c421ac4517895902120204019855f039a09040d88d6523da301408881c4845f0e34126822e821328bc4ac816702ca04248c5836e849b00cc0ac4109839a06bc51889f5146a233408a8167108a28bc4ac8a2d02ca157c084804e822b108417c818d0f8e1ce41a24109930a1ac40418931048a00cc6c481b080fb058c01e81650abe04f40d781cd06c647641798131027e19a408a8381071a08bc0ac804d01da01f428986292c86127412d801513ba09b448a900e80fb0d8c8ec8381045e0134076810907060bcc09890970c8600f403e89d719ee33cc24c823b19b612fc0f9840b0966115c01d853d098205dc6088681298d01f684b91d9139a252c03e87ff0499042616596dd002a183c2a684bd208e17b422b8c110211093680683830702020c2c283c11262265c02d83ed01c2151c1a08219043a07f412184b319e627644f987cb05ee112413b8873049a183c2f6801480fb4fac03e4115a3b20bcc09f8669212e157c0e68643109a0ed43ff834f0c52458cb21849d265a275c4ee89d9139a267c4a5891513e616dc80685b107be3eb412f860d11fa045499380db067a163c22386950f8d0d3e0e691d905e604fc1da87ff0c860d3c4ab896f13ae27c467b8cf328ea2abc0d883250722108417c91b9031a0fac1a243918ffe425c8ec85850b4621cc2088ebb07fa274c4a98fad00ca1f1c1c88cda87fb19a480683c1030230440388553096e144423c8cdb03ea1a6a1a7d097139a252c8068fad07820be4b6e834513e627641a743df88fe1cdc34b434589f60d121e0c6b30b0a097c032847f25510ed684b91d910d64fac220807d13ae0d3e2d18cf680fb1acc4bc85ad0cd2157c4e6898512ee13dc052847d09a623ca033c03d001a05940b3855f027a06bc0e683ad06c6190c3b987750efa04fc33d82f3108a18840338a2f129a02b40b18f9d054201f41bd9529100619ac34581b11b424c9c29542a1aa5208ba03ec167145e058c4ac81af0eea04fc3b9807d231654a40d8407d82c628c44fa8a2d12ea28bc4a689a102ce18840d78775027e05942af81cd00fa0fb4070804f00660772056c363001a059c01e8165063e0ff42db96b302b101f6422877d0ef608442c2890705da11fc2fb84f30c2e163a033c13f0cf64264a948240801b0f0485a80ad07820f7c1da83630c861bb42028a09141e281c50989cd129627d44778c93182a16d452b8b21071e0a843fd87ff108a3eb41798b7d0d864f1c0068081117e148c28b806500ce21cc3e58929088e595a006d3c711de1bb4361834f00fa108c43981b5036e5a7c8d18a7100ca24a44c18243001a127a1a7d3c7069e5b74167862d137601921a7c6ed034a23b403342a194ae1bb4435886d27d61624211841f05422df408093c72326336a150c9cd129610fc4cf86ed0d620bcc2b086250d6613542d6898909420a8440188d71f5a4c9c06d825f0d1e17dc2c742a18ac2267c4e68977014a11f4479869b0b9a58ea11bc4b70a2102b61e083df076a0d8c01e8237145e273c46490b50b860ff418f86ed0b6a2faca5d8381160e2ce41a7817d020202b211bc237108a21b4208841f054244221e0c3df076a0d8c321803d14a60ca45b48b6307822c7c1c78beb1412283c5038a13139a252c4fa88ef19263054466843f23b2425c179825516d64f1cb219475155e069421082f90f9613ec22f41a597d628244a589cd0b0a336c6c281a523750f0601e8b6316d20ca41ef83b506c60c7c1fe82370782476442286210cd228bc6fd89cf070202b41a743df876a0d8c3b9877507be0ffc85a8775080a281c6498401108a0bccad744058b6a4d745f544018eea56bc3be877b0eea1dcc33d82f30ac2101c04189310b6a2c841c78beb1412281c4c28c152a5209146c48b3887ff00f45b48b63163e2dac1c7867b05e62fac4228621140e324c69483e3aa522cda1efc3b50eea0f041b183fd063e16d42e196b3160d0f061b18237076a00f41948b6916c62dac1e08a2f11922fac2de94bb07022c140be8b368783188442290991a5210441508b36876b00f4846423787fa342411b96c10e3605bc3e9423787fa0c7c68496c10eae05bc11b93571d82130400a43a7862e0c6414e4391888e46ea1bfc033009d0dee2af891106120dbe0d880330b6e05621b1c05306b700f481f42ed932e0bb2182c66b0cda150c1788c93182a0bac9f585ad022624b442c92d685e719ec18282f309ba1304ac38273002a10040b7829726ae1cc425d832c868f0e2c72442a1864a0ff41508fcd2d810bce3cf879d068e0bca1a6cd9900290d1e26e8014804f37644368845044a009a0b6c6750e9e179413984b302da138a1a2c4590f950c1633d82f32b0e08da179c79f0f3a00540ba819b096e1c6499242f1908e009a164c64311da0b2460542ed80ca151c54f87cc85d718ac72d82c99dca009a146c2c907160a32164cb39166a0a9e4238e5a851b) (q (ReplayFast.packedGroup 6 0x5472024c027001200f404d8535035e05940b3855f0152150c20c8053013a04fc3ba8dd9145e28b451a894d119a012459e816307b60c2c71389bd1f36469c0af81b280931d3c2a18863012a0f6402480c902c502a6004808100a6026e01e809b2855027605a80a88137009c004803d06b6026c178809d211a02b405a95a5140e324c0918dc90c420bba05ac6750e9e1bd44108c531fa61244243971d250613a2056cb63169a106464b85bd16d600cc582409d81360bc4004835b0e9e009c01e8863012a0f64024908d013a02a4ad28a09140e252c4b28c931b9202b405a40c99c4e1c3c07a40b5aaea5692056c77510d23f744628b5681531d3c04a88630cea1bd46298fd32a1a121cb8e81a101e2436c25984df1c6a35ea04ec74f007a2d3420c870f06ee325c25981ed16d5026e004808106b5019e01e8b6c804f0024013800706e60262013c0090d0e00f4013853502ca059c12081b100ce150c13a82f100a6026c84c918d154228bc5168a350b6e25344ac8965119a05646b9811106e6058c1ed91a71c4e0ecc0d982a28137002433a874f0a6a0bc401e816510c60f6404a804902c6312c387837702b23f4ca8684b3009a313c0d0819d0292432427140958aa6124411b4067807a05942af81b1048214d40e68009075a014c3a782250136342442290990c4204fc0b18a2f146a45ac05a8c050ce219bc184894d119a04442fd85f7234e330a013c03d285602747e5835b001200f41788095004e02a464b8066812b0274178837d1f9600241ad86750e9e44f473087730c1e1ca439580ad03061bd47e98ec302e645b404a84e8815b19d43a7872b0e52218c25b84bd057201c40b6852903420674a89820909c607447e9880b019212d482340a9807a00241ad809d1f96422c013c2f116de2d3459b8c9706222dac37a87e11fa62c7c10c83db1abe306c78489490f7a324c013409d807a0274a1540818cea1d3c0408528813b0d6c0048225108a026c01e809d211616d459c8b7d083e325a04dc0090e9e026a04ec225108a1d3c5b78b37083e325c5b5809b98a60206248871080cf1a1c5178a2d129a25644b285b5009e4a340818373164101762a684c480af114c054844e801300f400482d680472084159400d85f246e41f6834480130d8c321803d001a0bc4004816502ce150c2af80231bb228bc02e838100ce0d640d78dd9146227d451789d9139e28b409e81cd00fa04c409f866919e651d402b964312ee26f418b83190d9a22dc4908997126208841218c7105f24ae203ec67b10421c0c128857528c1019e1c0813d007a09d400380991222019c02686670cd2304409f870300de1cac397840b09865a0404e406f807209fc14082311fa1017600481af001a150c0118dd9146a233451889f502ce00f40b2855f027a0734178864300ba01bc04081c3022a0f641ed86e5026226540b1406f86b206bc6ec8a2f13b228b40b381650abe04f40e6837f026204fc3348cf328ea0e9c4bb405d8a86376451a88cd145e256420c81cd04ea06c44fe891123ba1eac10086690cd6044446b89190a560be4a1c818d08c1008e0048167027a06bc00682f106c61dcc3ba877b0efa04fc33d8023145e0174a94867b0542058c1c08959007a05942af854305e209d40d8809900ce24440268703266619b43358039022609fc11d92d680bb19ec0b3803d02ca157c09e952912b209d40d8891123ba19b402e402386c606bc3ba813f0cf61dcc2a184192132008c150816300de54a4033d6bd0131008e0d7877d0ef60bac2c289170a8610643ba8773007a05942af813d05e2190c04d8067004625b43de8453031a01f204dc363041604fa011c1af0efa1dec17585850a860844772803d0046059203ec5b703c1019e0d882750a863054b13890f23ba01763358112804706c413a89171246150c20c855f039a0bc43218067139625b42db85a51ed2008c4ab866d11ae25940ab805d00b611fc39b81e10d3e35841104067836209d41788305121d00260068363001200f4ad682f1007a01f4098908d00ce2d3c5be84191bb2325c5178381071e0e4c1c589cf13b22c845838b3919ee33cc026809b093208ec2a9875504c211e420583a1189251dc22188f701d1019e178803d05a2019c5178a31139e276446489f517d616d41c78b4d04aa2dac20b804f163e0a4c36194750136015c24c85a30b3e154c2bc8261062e0c6423c86cd22861a6a03ec07d17022d8c5a786ed1bb228bc4648beb0b8652ec1c08b0702fa2ce203ec07d00cf16d4b054009807a56b40048d91007a16d47fd40098ee600341b1803d0cf6019c5c08b63015a2fac64a8008815b0e2c07d4009969e10643b982f117d628245038c15015a170c00480fbaa522ce2056d5290519019e01e806700fb28bc46480ad0b7a16d4a5d807c815b16d41944067807a0d8c84985b500cd01be608827300de58ca033c2eb04220bc401e8b4d00ce0e4c1c5807d960a00cc59b406785a219ec3b98beb1412281c1f18c15062216ac6b981ef12ed00361b1800d039a06bc09e816700ce02b40b1807d145e28b45188a35139e25644ec89f5119a0424098813f0cd233dc67994752c86126411d8aaf036203ec0b1813d007a0e041c68159009a12fcac0847908161a6c34b82190e66196439788090d02103a07dc1cd02ce276409f947502c6) (ReplayFast.packedGroup 6 0x8bc0b140d7801200140c6813d030e00040d7873502ca058c06b808d0bf2214c51089a1129a08341398159006606c40b392790d160dea106c009000a06340c3813d02c600040d7873502ca035c04685f910a628841128a1b12d2288c4fa8959129a26844e785610d6207347ce82371256014c33d879b047e54a40d881dd06123acc07080db0bd209144f1866b1c9247b4116883d0836242426540d780120014000818d035e08340b28163027a061c1388a21129a08fc0b380d706f509ce2fc856101be45dc349858e84e300242458186841b00240c68535027a061c00081af0e6a05940b181cd041a25bc4f88a2d047e122c7e38a21043a087c4e789a1046e09b600293eb049a086a11bc8db046e182407081ef0b1e0c3c23e88b2846f219411b424d800a3d5211bc25f08ee11fc06d858e844b0fd410f9106843700143598211137e42f2106c009031a04f40c38001035e058c655848a831b00240028001031a2c7c5b48b7327862dba0c6c18d216908263388242831b0004b668089000a4f0c8454157873612cc73f82990bc2579209dc0050f51005e004942c8003033c0048005002e001c000813d02ae04fc334816502c6061c0e68559031a08fc1c681590e2a0a94026804704a602bc29a89671442144c78a8531017e27548a88eed0336014c303873302a604ec543821a831b156400b8007000204f40ab813f0cd205940b1830b06660cc42a1838d02b21c540268047015e131c251853108f2125c2878209054a14d4106818c8413002400281871fde1a720c6c009027a04fc334818700a61a6c9158c570aae288c8d540178002165c0ab8001027a04fc3348165031a00240028163030e08fc00b833d0aca25242bf890e802f00142c68583002d063600480050002055c09e82090dca058c18481b10ab214d40c3820d009e01341ce80af095a3c54a58823f10aa369432e818d144d083600486e5061206c418585430ab205940c3873300a6013c0268047073a059c05784ad094614c427c87290236155c2868f58841315641068479009e1c54104420d8012058c29a813f0cd2061c1068bf90d2d0836004816302ca04fc334820d061206c40c387410e7e013c11f82251a5a1a6a112c0090ab214d409f8669030e073410c8715009a011c1ce827d015e126411d85130d922764545420d800a00240c3858d06720cdc90291868413504c05741ef800a0fdc30480e10ac905ce1fa821f1f8d019600287812cb500060b98b1f02ae09540f78b6916d600040328b748003002400286e916e6294c4148a091956252cb0d89d5041220140d0822d16c616f40008aba841300143748829140e324c50788ef232628244bb8309061e002400286e916e620a45048985141e23bc5038c9315e22d8c0028a531cb6234c48e41ef871e2c7a0d0c00507ee32bc0c9893a82e70024002815702e6023400893df03422ebc03c85e9038b002402f8f030616002c5aa41a182ae06840b981c5011a17e4002801100f2017c1c78dae83a300445d941c5801205cc0dfc011178106b60b78e570275068e2c1882e82e742d4b66838f02ae02240b981a18dd256ba0c6c1d3119a38aa0b9d33f000a20a45048a0f140e23244e68cab11de324c68c89d52b5e19a4b0d919315150226004808882af055c02786fb0ab205cc029415782ae060e44f85591586390a0abc157009e1bec2ac8b6d02e719ec3c4804d008e131c252840b1cde125a0b6cc1d166d055e00480050b6a5b341c7903f01122dec5c38a5728220ac4642830907de30742c685831a0224443458cae829b307459c4149873a05f2091c4e50976076a089c009178104460048005175e01e4603400580120012087c46f0a7901ee4238f8f15c23da4188842500f5039e2f684e302ea0052062c4a9037d0156406832d094a2fea01ec5611d7d002601e80cf00aa002444c8f6d06c5019e0b085da80cb00445b6405581ce00240338055021e014a02ac009011a00f403381650ac204f40e6811100be06c40038309024600440628113035e04c409f854300aa0834334890f1222104c1ed89cb1292259c19e8e2707663eb406d8ff114e224d4032412380ce014a080c21f07d649da033c0090222017c0468867007a019c1ad8011022601547e781230b6a2d3c5be810122ce2e02091c25516d62dbc8b38b4c8227226462840678012019c2da80c516fd019e00480c500cd0446004803d0222044a08ac81f0c6a4e4c4e093688227014c004803d06b604460678899240d042618e83970fcd00b623e802d0d9a0bec1ee81ad05d9041e1c595248207103431e40098012039e01e80ce80130024b0b80e700a503ee18583db218a357a07ac2d32cd9039e004961706b5032623e802d107a29442fd8c17219d02d62da8b7b0dd22df2056c38101ee462408e82708153324c60a840722b2296204ec3812446001a04ad60f09c50206436841f221101260ba84dd09c5009ea4b886d145e232441482bd0b86362c64b8b0e8013002401e802700920e0404080ad0e9e19d404e80a90a6a06bc0b28543027e0bc420c877510da28bc4a6809502c61c3c1db83771fa61a9c0ac8233090e01346e0811b01ce0532054c03d0012009c0548048815b014c01e80a9812a026e1c796ce812b1c3cb8482352586068c7628cb310b90206004808100a601240138009020e))))) (q (q (q (ReplayFast.packedGroup 6 0x24c0e084a51d0615da0a6c183004501d6002805f011a20a45048cab129602cc03a8bbd16b61e6c1f78c07170247c4399856723a225dc9c9830926fd01d60088a1116b100c60048023037e2f1a011c009000a01840188023179e4f0c5d8402383c6008c03a80310f6a0184000815502ae0534372809116aa02cc0c68a2d02d502460048001018a19ec254804901ea447c15993c111b230f42ca8a1f058e0a4416082c5012212f4351418d80621ed40a6815714c6008c03086b10166498c4b78369144200cc4a680ab06a505ae00284a90e661edc43680f529d50536002815702aa000403a8023095201844148a09195602cc0a64157800a008c01893c300c1055603080310046019c5d4414d96aa01240608733180d023e004808e804700245c280090046500207dc0091709008e0028009000201d40188baf17d6281c60a8c93141225944a589cd0f6a0ba425480610d622e14220811327d6396c0418931127a03ec024802301822d242ef8733032e362207dc009000a2d7ca7480fa8287001439d85fd1b5d01d6018806100ea019c002945114c600c43da80610d622dec310814d028600cc59f89f9183a107c51a894d119a21f20a6c0050c4228245038cab19261bcc83d8855088215bc2284075801200c45d78beb140e324c5e0867b170a00248ec90990ee654a42ef4067800a4f0a018c03100ea019c0f140f5809203062b8966480cf0024000806714de2f1c25480610d622e0406080f50092008c35e8b4481eb00240028bc716b6117405982cd1bb2331c4b78e5b01ea1c12060c009000a2e045e3806107de51645108a1b210e2564649803328f61694895407580ce01d406081e2822303143c4867b09520ef42d380b709f2138caeb8e1127f5030606081108267324c002841f1a5221b466381b70b4a22ea060c001095201249f086fd02ae156404a84c1002a093c1808dab018206f413f84b10b250446000957b0dfa055c2ac81111f96025430784dd098259d400a8733248a01e204ac4a9012a1972088c6fd0ab255bc254882104a25044078811127c2471c12c813682231374546865c80eb01d4004940280eb019c000800902ae01d2060d4110dfa1564ab784a900924f8441085e302ee0302055c41f10f9020625d873080cf01840338bb103c600245d7945117562dec2b38621010220a41b48009175e298c35886ef13c205244918b3f1e06107c551967503f62bea040c0051412281c6558c93022250444fc406780ce00c65e480311785019e0f18067105205540308081000a0fbc5c090870ace188401995bf168a59d43448c048103001403388290dca055403080010ab255bc0998c071436289c64988cd080e0534a0887890156395c04080050d6205ac86e82d314b105ae33d86b108223f2c21080551dfe05ac382876901fe575c9fd8513052e297c00a414d800a2dfc31085bd28f605245884133800a0554030806710521b941f780012ade15f439980790e821cfc34894110f1229ac17b80ab143625b44a486f308aa16bc19d834305360c3c0999036815700143588c93182a101c055909914b20e1c59c40ab801219ec35884111f96107c2108055016e442438283d10e52144c32584e880cf05540308a09140e232405980ab00ce078a055ca6f16b627dc20895bf1cca0e748434067816625d44a58cab0002001460380792822019c01483c71495019e00286fd13aa1bcc64985592ade301c35880790e7e50441d783b913d6242c03386210299019e002886b05be39849c6900900fe1e0c2b380ab0a42019a0aac00900c200045e3808f0012001437e8b850c4216f458b8149009a14145a4815522d6123c08289af00e105be10f91c3220a034c7af869c82ab1bec8a7406d832606541a14061801200140008b31148e2c9c5998155163601b439a8beb1412281c6558c9310aa0634254841f1a522cacabd886d0c1e19ec3b984e509c6039c25b84bb02de05dc05b806100e1063600284830e6a2fac5048cab10aa06545038c930856283c4fa86ed0c4a17f40c68005090617f45f58a07192610ac60a8a0f13ea28244ba87350dda0abc1558d7f0f8e2004401866b22fa086c2d6897911ae24b4268885906c20d944348f4a80db0004596806d040a2c84a9381578ab212a437e804d0a0a131c247955a80db0024596815516362ccc598800103aa083470c8b2502ae28bc51689a71956492c58e8b2b0dfa1564ab7832d0cf61e242b18b210ace18842de8aff009a011c1e684c7093201b424785b101fe03ac0388105033108360048b2702aa317c37e8b331662000439980790d121e245908aa10b7a4aec57f84f923a201341e68205002a1564ab78a0483ab2ccc4148a07192611c20cbc9330489055e2388b3282ab00240028b33164e2cc40aa873509062fac5048cab10aa0f640ca81972af6055c5954197801200145038c93141e27d45048cab0dda291c59885fd2c4a4fac0c6c40704be086a0aacb2d28222caa06bc1950d32587c15788c080030024000818d027a058c0d780d7045604c40aa8009000a061c0b2808d0bf204f409f86690e6a214c51089cf198a0ccc1294155835e0024002818702ca02342fc813f0cd21cd40b18df310a611f45108a23144e273c4ec89f5198a08744d8823f056e45fc18788bf14e209bc0ea8155032d035e06b818d0002) (ReplayFast.packedGroup 6 0x1465742df800a0b7a198c00924350cb6004922e860f00244864305800a44f217fc00522dd0bce002856485e3002432542ef800a446a176c00925a10bae0048fd685d300242c042e1800a402216ec0051cd10b6e0028bda84a7001412942cd800a5bda165c00513f10b1e0029260858b001436742c1800a51ea115c00904550ae60028dfa856b00147fa42af800a5162155c00929d10a86002915e853b001495b428d800a209a13fc0051be509f6002917e84e700148be4271800a41ea12cc00522d1090e0028f9c846f00144ea421b800a433a109c005180d08360028cc6840b001448841df800a243a0ecc00512ed07560028e1483a3001467341c5800a340a0dfc0051a5106f60028d2e8373001443541b7800a21b20d5c00903bd06a600285d4834b00144374199801206aa0cbc0091691061e004818682f300240bc419180122c5a0c6c00916e5060e0048bc6830300245dc416b80122f3a0a3c005076505060048408820b00243b740eb80121dc2050c009175d0216004876680eb00144294065800a2152011c00916bd00663a088fe801b00240028023001a298c5d78b27174e00645d5813117e628245078a131956252c47788cd20f6019404681430de60a6c12f9451180e1eec5bd856728ea02948b48067878a0cea032c009000a00345d78b2700462e9c00c8bab17e628240598b55195641ec5038c93129604c453180010afa2ec4ae4886b1752183c03280a127d63bb439d8031095213b446080e709c612ec036817704321a0c1df40658012001464b8baf17e6281c649886b03722824655907b141e23bc4fa8a6324ce16e4244814727320a6c16d8987035100660048005004600345938baf0032023400881c527be01e49708c0680af00245d78e93173100660068ba9000a00345bd81e31762008c0008019134a28b41b48559008e01340578499012614dc29884ed0c42159c4fc85b10f3204144d74019801200345bd81e30c862ebc5d887b500462e9c5938001195602cc7768b550e66006441486e506d21564023804d015e12b4251853109f21ca4075813680330014655847b1dda14045038a13192623348bc8e5b27ae1acc2c28993122e1d0c02c82e10b7a0782009c74b028100360f18005004600042be86430026023402f80570dd2019c4148a09139a32ac68c800d0de602144ea8019180e24c439f829b00ca2e02006c0230026017c02b8067000a00243748829141227344a58bc7087e346450988cd141e23bc4fa8669011a190c5c2856722ce25dc089898516be0c1c1848b49103e10cc03f939302323a1c90482932d16069c24e800d00e901fe219881f28824642033c0230026017c02b801100ce01e400886e900be023486580050cd21ba44e68cab18e233b4002833480cf00240df801280af00240028bb903a201fa009c0090c86008c000857d0026015c09892d1105228244e68d1900ce021401a8bc8810b00143348829141232ac4ea89cd0e6a120c8948cc510aa587c10e819503b21fb203fd3c31769015e00280130c86008c000857d00fe1ba4334882914122734655894b1a32055c02b8b3301662f0c603847b16c21cfc04284a9035a230402484e31d561e3c2608b4b010e0052042c0050dd220a45048cab180e1cfc33489cd02ae1bcc00c829b12622e1c032c0050dd220a450788ef141219a42b3898512ee0c24052849b1c9e0b7412140578f6a00d600286e91052281c6498a0f11de0194504961b0cd2273465581571426233404280350846498415a8056810b001437486692326019409d808307e62514b338cae80ff004c011800116522eec03f896f141220a437280850ab20d7405784c109fe1974ade81d3271d02160118013177601fc50488290dca28b4000855917762df41ae8621009a02bc04280e585fe3c54823407f800a008c5948a670c8600042be8cab01662754776915116ae2ecc399873f00fe12a44608049035a05040c081930f1e138c2d38071105e130440891192a0a2d0203fc0231652299c3da80010afa2df40028cab13aa3bb439f86f3077223ec485801913d60a6c12f894b07de47c405989750c42159c4bb830f014a01fc34883430b7a039203fc005105237ec503807f1926058422884cf0bb5055e002874110aa0abc34c4155800a1ba44148a071926283c4778a0902aa0fa4b494155800a32ac1f386e90cd2464cb0d8ba5118646fa009c009000a008c5dc86690dd22f3c5988a771052283c50388ef192601948c98013178e558464b8cf31bf606e420f81a48027002437488291412252c4e68b3114ee1ed40098b85000a19a43748829140e324c50788ef2326019472d80748027002433486e914ee0c3410e80130a360cec638869b0322084a03ac0050dd220a45038c15141e23bc504866909ee393c48e830915c625da033c067176900c60028829140e324c232822d07e65a4a011c1e30062008c40e800100ea19ec3cd815510521b941b485e30db20acc02684a5140905560048baf0022017c50480b3029a2d5203acba900630014011805f00624f0c03a414d8012207438182b3086e0ea203ac03117d628245038c150f6a008c02f8113001200143cd867b103a0234381952907522e145a484110ace0c24415403183c600240188023103a023403a86e5029a2ef433d879b073e0acc1d486d92726)) (q (ReplayFast.packedGroup 6 0x8fc02986750e8e059c31085671bce05942fc956921061dcc50d872912d213240d4419babbe06e20c5c10f022202c46f396cf1bce50ac6f380891bce56c46f3803d0316420c510804f0b6a25640b98a570b9e2ce20c5cde7007a294c0ff8b37009e05ce3838559015e011c026839d0a725754a58807103d215ca0b6ca5302d9043e08880b102e6062c0cd810e8317062c0b181110a8615640c380b3145a25bc29a84191dca4e3c307913e833705d426e86f10ce601240cd880b096611d489085cb1c6d043e3788673021e202c1d581d0821f4f840ee8015078636ac3a3875d0eb6043a0eed3550982138412581da83a3202c2ad84b2839315649f086f10ce633c4023804d094e131c00a824f07860c043528266831704440b980b1031602c40d1cde7009d062e2ac8de7207e1d1c2b883c3002a13749284173822202c40b881730316061c0e681630a6a04fc0b281670abe07fc0d880530cea1d1c0d685c122ae096c00a941d096601220c5c171031640fa0ccd41d0965062e08880b102e605c40c5418d9b32005426e81e7023a0b0a0c5c7470b82013c057c559015d05ce0b882d702e20444321817302c604fc0b2854302f3061c0598a2d12de0f9418581cd03de2a6c20c8dd9049a113c1068781055105ce0b88111016215643838173002f005c0c64173ad9e55ec058957f016625bc516804f08323b946ec844d0c1e1dcc17b9047270105c66f380b082df068c0ff412f831a02cc5a64111819e078c05880d9826a014a058c00d0b2e02c43da80910dca003429a8163027a061c0e68001047e03642a1811100a6208433d878921c2158c12b831a822314d40e881b08163003409f80910a6a058c09e8187039a02c40d8830904821b1c57d86b90d2206dc690821281630094000800d027a014c0c3823f02c614d40588543027e1ed40e6811102ce159c31080e502b205c410996751442286c51384210846273c4a689a70486324c466846502de4d1449f88d31bde04bc2d840b18f6a061c0e683e501b10246006853502c604f40c3823f02f206bc1158735091605cc5108a231436289c4e7894d12b227d464988cd04da02440d8824103ba02c49c7818b08ed02460068001004a061c0b181af027a1cd40b9823f1f8e08742458a1b1926289c4668a2313ea09b449b81990a86014c0b38325144225340e6803302b24d1446b81c90c421c0c04841998682106414290ae82f3003429a8163000205e40cc81b10dfa074602981cd030e20bc06986c7047631cc8704199801a0f740bcc00d0a6a058c09e8187039a04fc334816702f206c4120830903fe27dc2b4895913b2590c5674179801a14d40068167000200940e68187027a058c11f87b501b2150c0bc81110c420c9409f8669033205c40e4c2132cea288420889cf073e3d7c34b41718ab2044419287330392024c2188a5f073e166c242848f09d248ac07f817127f5072638a85590e661e3c27c87f306060c6a0ccc001004a03962ac8715009a03940574111895204420bcc00d00a5044602481ad0a960d3206cc30b016610644b78a2d051243740db8afb049a2fbc169821f1871021e313828880d317cc28c83af08d901560da81a8804b003409e802500aa00042be805302f206bc034813f029a0362034c1cf011a061c4a88a1b12d2288c4fa8a2113b2273c39a92a9117e01a4278845b12f643f202ac00d0b2e0096006813d004a08ac29a818702c606bc2458a1b1926012c0df81b903621dcc10588b4804b00940cc800d030e08fc29a81cf02c604f4000808700aa0004006813d0a6a06640128087009606fc1ee81b0810f1ed40c3823f039e058c0e6857d010e28bc5168a35129a32ac46682372cba122403283c107721a444a088fb06760d0c6f7830f20e1021e09f8669030e08fc0e78163039a0d941ad804b02ce06fc77281a505be06e41ed81b10a8610443b980530d6e084c77f80871442286c4d38969020617cc2b383b5040a16c405c85bb157d040e07f8325002606b4198911900e2039c01d84bb097a040a012c199001a061c11f8535039e058c09e81cd0002012c0b38025027e072402aca2d195602cc032847b0a86014c39985f30cf61e2402a8110839304fc0b3804b0a6a073c0e88ee5082209042a18e65073a07c2012c669004a28bc5168a3513b232ac46696430782182c35984210f0246e499740258cd21ed41b2835b037e0b7c1ed80250b5a084c7e3893f1442289c10f821d05fa2764466891d08aa126c46981c9014a15ac301829c87bb504402943db8e7e1d04399835b06ca5b740dc802503921acc3b9822d078216a4513853f119a47021e0c2372cba122412f40c98efa0844a2d842d06c1001600280c8815300140544027800a009a1dfc0050bd10ef600284d8876f00142eb43b5800a343a1d9c0050af50ea600286f2801300241d440bf800a02fa012c0050049035600480d480d30024034400b8012002a08cc0090231034600480d085ab001416a43af800a14521d3c0050c890e860028440873f0024a76439180124f02071c00501c50e1e002855087070024642437d800a36ba1bdc005192d0dde002915886df00148c94365800a499a1b1c00522510d6e0028d38869f00146804345800a396a1a0c00527d509ae004826a867f00242ef433980123a7219bc00510690cd600288308667) (ReplayFast.packedGroup 6 0xf1463b40a58cd25bf404dc1df143501a602d808d00ce059c2b3813f003606bc0c3823f0296073c01285f300da0854029854301aa28845118a1b144e19d41858cfb099227d44b18969119a124c102821902d20ed40e1898f0d5619bc338815f0e661b94034826e80cf026c044809b2b62006c02d808d029642344338fcf07de0e3c375934902860ccc5048a0f142617e42ff8cab129623bc4668b6314a609c4109829b031e51d4052806703b1026e02d8139029501b6192800b0866207c0468ab101b203fc1438e7f283a1e84178819d09d220b202dc01b00da061c0e68163047e06bc09f853504561dd402d80070362090418481ff105e1b1c2ee81b7159a2bec2c3823b00a6150c635821902ca056432c820080b701b429a801b035e04fc3ba822b02c6077402d8381071a056404d816701621b9402695d501da02ac50d8c931bb206dc2a18411064a0ce40a881e900e208cc14080392bc102ae0c38165047e55a400d81af02c6073403281710e66014c0558675145a02cc2a185c1031a367c05b40b180da059c04d816500b614d400d81af027e1dd40ee86430162288c50d89f519260d0484b81b7074211242c284fb21421f2a02dc06d0a6a006c0d7813f0eea061c2c5822b047e058c0e681dd0c86026c0b281790a860c940b3811f0dca04cc5108a231436289c4a689f5192623341a09097036e0e8405584110b0a0ce448b899701c213bc02d85b702b20784026839d08aa054417b81e926a60a02070c54701c21cf417d87c881c3248c12f8fad01c24ac2099c06d0a6a0774321813f02c605940bc8543003606bc3ba8187047e55a411581cd00ca09c417f81710e66014c3e187c10156170433a94c7146628d426488cd21ba2a1c24e86290a4d047e03681670a6a006c0d7813f0eea061c11f8163039a02c45108a1b129a276464994750682425c1d085ad014a094c19e867101b620f2058c06d030e04fc00d81af0a6a0b8c0b387750b1608fc0b181cd051a0bfc0b8829b015628bc4a689d928ea02941298671156d02ae1a0909707421aca04dc1f500db006c0368007001a1a1c04d816b16662eec5e48a7b16961bac9a483ef061228245078a130666306c0d08cab11de233413882130e76063c14d8e852329026e08f822900da001c058821f001a1a1c0ee86430136299c5b58b412b7a0c2460e882f0b8625344ac80db01563594099896c81370fbc00387750dd64d24171837b01360ae41998a09141e107c21086070c1232ac4a588ef14960a6c46e8213124a1b0c0fd9104823f08a403680070162087c00d8bb514de2dbc0b78b4481370fbc00386eb26920b8c1bd83331412283c5038a13083e32ac4778c93119a292c08f873b042501b604d8bbb28560afc00d8bc914f62ccc0b583ef0dd60ccc9a48a13119a2824655827104261cec0c78a07182a283c477894b170e08240d087f500da0c3c17c83b084132ccc00d8bc92692283c47786eb057e29ec0b583ef0666284c4668a09195609c4109873b031e51d4006829b014a53840698c42831f3fcc3dd818f04bd026e11480170452026c11483590036072410488292b4a0af2104c2090392077432195b1141232ac1388a13119a281c6498a0f11de252c46486eb07de11ec10985af0a02047c14682371515082600d8a47055a2ca45968b1f10520b8c1bd84211412283c5038cab11de324c17f828d150e0a6c1b78335125a082211bc36f078a4412114c01b0272379c176411f87de09341a087750dd6047a09cc38f1bce003208fc03111820684401830d05260dbc66d40f180360e7491a820101e20924114811f06ea3b4c01c880b027209da0eec01b1086078c11580cf027e006c0d78775039e061c11f804b03ba0b9a058c01b067e02c210fc01b1652317c1bd8b2c843b061c0b18543217233ea105c9350569080607f92ac83eb006c6f3822a83bb17cc29741d586160f9417940878852021a0e4c01b211907162de8b12835307d412241a584e2122415086b32d32097a0cfc6250286320a0c5c5bd01f500ae2da852f16d500a6014802b1a16292a0b9cb870a5e581a0b8c27105fe0b1412f41039bce5b5a073c0490a960052072cde71b15036640f8afd001502c60c0837b030502b65aa937916a5006e058801b01b202c4003801b0aea02b206cc19f013f1e24029401b8162006c008850b071e014a00dc0b1013e058c00d838d02b1027e00d809f2ab1006e00d80b1000e05cc058801b000e0394000409f871e02c200dc1f103c6006c06c80ce8037078c09f813d0002012c0b381cf0a6a058c0e681870162001c145801b013e150c0298103145a32ac23d85f30952039a081c6690162001c3da835b2dba06940e282e10d6616b4208844b02060f042f985671442286c512820512d2271405281a90ca6133416a4149995641fc8b2813a816305242cb80b0829305c408780b0822332ac8d5812e821f004481f40b182e20b5c0a48171021e02c40c3816302ca059c120918e816305240b8818b021e044400b804f0d6202c4343816d0bf20ac42da841f07062c840ea80d303920134195416d807a2c7c5b18a53166e05b418486210d8e2a8c20f894d037e08047b88fc083a319cc6788bf1073a3964732414982e2052402741b98556426407d4149822205240c5412f825e2c7a0c5c10f0162062c0c381630a6a))) (q (q (ReplayFast.packedGroup 6 0xe633486e9105228245078a071426273465588ef1926233468c815715e20dbc01c80412afd00e63748829140e324c3348a0f11de0dbc5788a09139a32ac0ab8d191426233401c804182aa052402082a70276016e20c82c680832de41f08419049a0b2201cc0010dd220a45038c930cd2283c4778af11412273465581571a32586c5a7803109522f9ca404025804a2ce201bc97d000100a654c835c804b10941888c93182a33e41bb820d04e623b200dc0010462089c093400d8e6a03ba003c32f0003006c01b800702c608bc00380010a6a006c0068029006d00360128687000e00340d88037000214d40468163030e1ac42a180b30826255c01c81650bf233ec77b82a323d900e66f38025800e00dc0008535003600942a18029829a014a012c007030e00340d88163003606bc09e848b1442253493c87350612000429a808d274a009434583b30ba20812012c007000214d40468187003606bc09e8735001a06c49d2815f02c6122c510894d144e23346b081cb047e070c50d896302d2104c0808959139e0c2413e80250c8600dc3588477123224ac0f0945b02560d7a006c007006e000410785348003000401480010d0e001c0b38867003606bc0b181cd030e00dc35881b1048220bc4fb894d12b221f48c5896f12da32ac649821308f609c41d08341001900a601b8673000e1bdc67887730052150c0e881a28053001c0b181870166380a000c00702ce219c00d81af02c607340c380370d62009409e809109161b945108a1b129a324c1a283a1068216b449680290a8600040d886c7035249e2000c007003606bc0b18187027a122c50d8c9302ce219c0d580370d62081c000841104b64264260854d0cb5000601b8575003600cc4108001073e31bc1eb8039012e04dc2cd94e704f500a6003801b035e058c0c3813d0916289c466873510ce024420c80692599003639d81931905001e01b801b001a001c01980f6801b003402f8037019a0182006c00d0272005a006c38f001a00dc00d813900520104372942b0186002481f4041803604e41f7838f001a00dc4148333141232ac109873300b6023440e85f902222db43cd8c0d23a2010202dc029027250aa014c13900ba0e3c0e4805b005225bc51682b1083e3bac034c7bd21b900a602d8139039201741c7800d0d0e00dc3588cab129611ec10982710e761edc01485f902d900a601483ef0562107c1e383a712e61634460405b8272072402d83ef071e20a41998a09140e284c2ff8cab1296324c46682710b5e0934033c341033d017609c803700360dfa02dc05b071e20a45048cab03920fbc1098733129616bc50988cd140e324c464800d006e27dc12683410822069402e85b503c62dfc07a85cb096501765b68b67018203d40ba819880b70e3c4148a09016655cc097404181a2056caf540378036016c046814b006e001c0338187039a08fc0d7813f03620c24020800102ca1a1c84185f9017e07bc5108a23144e0bbc1a7866f0ce225644fa88cd01b6037c1db86cd1166246c49088fd00ba1ad40d983611b96359c20e81170b66118202ec67104464ba492b877708350106033805b011a061c0a5801b006e06bc09f81b10612059c2b380690cd2026c245403780b6052c046801b00ce061c0d7813f02ce159c020803707020e340ac80ab0a860c2c052806d027a1b940268de72ea2033c03b80ed00ba18d432a8dc280bb482440f8e251126005421a805c80db016c0a58067008200dc1c0838d02b202ac2a1830b02ce04fc00d81af030e08fc046806d02ca02fc84185f90cde19c45108a1b144e25344b1896902d202c405b815f2346169410d40b7830e006c0d780b313e2495c338866f039a1b340d98fe3045a1cec15b82dd0a8209ba058c30b0ef21ddc0588fe504dd02ae40f801b08660c9403f837902320474904406d80ce016c0a5808d02ce159c09f801b035e061c2a1830b014a01a66f3813c806f016c020806702ce006c40f8037026201a400d80371bce04c201bc04100ce059c02d881f006e0004034c1650b6e0564034854308660c940369209023a0e741bc406d8036239c08c406980b6023403381870bf2059c0a5801b210628842db8a27119a286c4b189a70ace04fc0d7823f039a0d6418581d502d2070c05f80db0cde19c41db88d31166305c47e90268083019c029403780b6023403381670ace04fc00d81af030e08fc0e6881f029600dc219832500da04f4334873509160b6c1b18a2112ae275c03f8205220e089408c830f0ee60ec201bc05b011a019c0b38567027e006c0d78187047e07340a58543061602cc4b789a513ae070c0348159006e01040558a21129a081419e8671076e234c60b91d28157019c0b3813f003606bc0c3823f039a016c0a5808d04e2084c23d83a90e76063c12f822d28ea1acc366849d0ce21b0a034c067030e006c0d7813f00b602340b385670a86052c18580a5027a19d411f80b312de070c4f8814100d207340558a2114362534102896318ee19bc33881690162495c05b821d215207a447c820102fe071c07840b78bfa17fc1168a51041502c60c38777180209bc49b815f1fe25292055c067030e006c0d7813f00b602340b3856702960c2c052813d0166275c4b7823f039a09c4109847b07521cec0c7822d28ea080449a81f314a20ad44b3894d040a) (ReplayFast.packedGroup 6 0xe4c135403380ba003401980a681530e2c1a94033804a00cc000837301521efc00040a9804a028618385b505d1024600086fd2d7a024472b80a8804b003401280a1001a029e1c582b08143184c000408f870a0002012c025009e00041e981e2804b00341c0802380020c9c039897d09ae006c124830304f1005e2a7878d0fe5003600b8025001a044c0518088802f009400b8023004a023c0c180a117d6281c64981b902d5008e012808f030602845f58a07182a324c0b58023014e065c67c8f690b4a03ea053c025001a044c0448097895207b200bcde7002d023e0128017004a003404780770225025604a807480e75454000406985ea0002030ceb506f9016e00088211c0d0146b7e8b68807300041cb8327297d00c6648948e804b0004006802506e60992012c051004a02340348031065217e40378cad059900c60348039006201e4012808d00a2016c1be832d0bf2294c0304069800200e4018805100d100e600080510062009406580a6806300940468051006200e40378a0919560dc416685f91c7d01865a689db16dd00e601280a3001900c60038001001a0144012879b011a01cc0658829141232ac032803907b24ea40188001063a1e6c33d881d0c7232646be8121094e11a2012c051004a025c030806e812f000402880b1004a01a654c840300c328246558e4b055d0096028806900de28245038cab19260b34030806900a201bc012806900a202cc037c829211a0ca45f590b4804b014495a873300d202c40d5800d1412281c6558c1506e2078c321806f004a0e22037c0010e0619ec02683a300de053c39581e7223d01a60008069153202c47e580510806281c6498c150a660a541c485bd14ae025a034c001001a031405880511532100c5038c93182a0e2418287730e0601a2058c0b100a20dfc00640b3941232ac018407d80020e5c03e40b181560032056d0870e6a0da2055c001072e1c0c1b694770fca2652053ce4b00b5028e0008703103a19ec3cd8bfb0bc612944c54097936e520a012cc93004a0a9c0e283a10f7239da028c001001a078c2ac80510f22227c56183cb2726028c475843c80a301440f1800d0df6025c053804f015300042ac837307460134a8d84c70a1e0412053c001012e01440f18e572d7a013a04bc05103c60034048804e812b17e478c40918002156437d83a3009a011c96483cd094a02440748cd880a3000400681e30ab21becab783231bce01447f6807700f2025404b8773013700042ac86fb2ade0c8c01b867f0496031c2f1880b11b2164ca8c84b11a7d025e1828bc2812b28b4655924b290502469f086bf0029021e00085590df655bc1918fed095202542ca9515006e137496f801b09ae092c9f0821706060aec37c40778ab21becab7878900d300dc000867b0646092c2f182271016236410b828f2a3101862fc8b75169a5a8c5b14051804e0032015c5592362440433281e509d5009e0008251072e0142006c00d00be003402e8088801b0034027800106e600340158027011a04c44148a0919560b342fc8b4d16d25bf45b7400d9bce00ac0988829141232ac166803703e6009c04685ff0bfa273402e908700c201a400696fd174d00364148a09139a16f414f800d16f501a6b7e8b0c80c700041cb82e480c3001c0988b5716aa19a466281570405017654c800080b720a465682ae808332ec0004039859a02b42f98b9f2dfa2e62015c0270022044c01c800106e600aa01cc1a3005500c6925957e8057009c00880bd0002009c046802b17a61ba45cd85bf0b8a2dac54c8b0e805701e4414837d141217cc65580a716a5009e013805d0111009e0008039004e00ac0188bbb14f62d845e486eb13b637ac5a585f916ea018c3f54031800200e40188373020500c6000802b004e00e4343803108320dec53780611b7e0dcc6c54031949e2d6c375837b02860b8c21080308057000401c809b0f6a009c01c805b1f9600ac5ab8b4107c20c446f38b6b235602a450d402b80b6009c01c802b00d20f840368041105201dc50d94f280d3000401c8cd716b100ae000805b004e00e40158135008220a437280771436492c399836b0a3e253a015c02b16b1016e01c805b1bce56c202dc0270072024402d8069008220a43728001046a5c24079804e80d3000401c805b169a08d4b84870901e650ba02dc00113be00e2020c4191412281c509805b1956324c466924b196e438c04391971b2e14049da402b826a00e2013c03902e6000401c80270056379c3d396d68057000404b80271f9600e4343837b16b629bc0208dbf057a1e9cb4e40278072009c0158b7c804f000404b80390d0e01a4a72837b16b629bc0208dbf06e6009a034c09700721a1c33a8069016220a45038c9306e202ac03095728163000437283a481573fecb05409b99ae2f0a04bc069207e02460008cd7007101de6498c15060a1ae45ac8347168501b666b800080d314bc01c40618832010202fc18b032101766f3803980720604011816b01420aac374837b1052060c5038c931dca37640dc860f0ee6044c0448001095213b425d84b72a3216543a68d171f6a022a01cc039170e581c01c8001170e16f454c8b188073000401c8b7b0b6a0da411c8ad716d101061bd88291bd62824509805b195623349258d970a0230a201cc03900532df4b5280290001)) (q (ReplayFast.packedGroup 6 0x34433d800303c60124073911f024a0a5c06e808101160d2a01ac003006a013a01dc4a91042016c0a5814f0cfa05dc0c24035806a01e4009803b007e1bf4001800d01a2009c2ac94372ade2824655809b006e01943c980c1049619fc1ec802b8056139c06c94ab0fa203c426b80710b22144201fc03b006a01e40098003004e02641be85f3017500ee0098087006a004c0138bc30073000ca1b8a0719262d0c5ce81bd16fd00d6001804f002600a603b81e28047000c05640138026007e001804e8027004c04680230006003400f93df00160264a1b837d1412281c4e68cab175217fc2fe869902ae04bc0fc952b03bd007e009802300060034008801f06d2000c2018a09139a026465580290cd20d72014c08d06fa17fc2fe869902ae04bc0f980ff0075007e00880d1017e014401c8433103e01fc34083790232010c90440138046000c009801f007a00a200fd3df0afa000c04c943706fa282450389cd1956346403281951752587c0ab8699025e07cc0fc80ff03be007c321952b01ad007e001809927be00ec00f40138006004c014c26b0b7a0c1a009c02300061ed4009803d013250dc1be8a09140e17f42ff89cd1956324c0148d1900ca00d41f88bb1170e2d2c14d86690ace249450081d8807720a4504803f0b25008e00180230f6a02b2011c0790006008c00890868047000c843800300760e040118098807700ec00188291412281c4e68c931a3200a401e87eb006b00d4064403d817e008a01dc0790006004c5da8bab27a202c45378034802712a4006800301a200c408b8013035a03e403883d101e25cfa001c00301be0222001c00d01a2028401e86e50212029c0b780df007a000c01d8329015217e40378cad00e904263398126807b0034068816f014e037c08485b5166e52ec5048cab00ca0f6401e815b16d100f6001816f01be04242da80a7166e0e2c1be85ff05a2043c0a194bb141232ac03283f1053624b4492822d007a52ec5048cab00ca0fc45038c15141e27d44e6838b1402096475989e310b24252084c0a702de000c59c8b63071617e41be40df801a034409d40c996f6188416540bd903a034433d879b09f2058a001c0ab014200ec00680d1016e054405380030dca02a4026806f0206281c2598c93017a1bb45758ba90596001e30781228007029c050800d01a202dc0a8808d021202f406f933f0b6a02843588b7b14ae2ce41c5841f29760df41638a09140e232430389cd1956324c60a833700ca58940db892b000e0a6c00180c881bf02f408480a70142003406880b702a2078c055808d0c86294c5b18b6916ea2cdc2aa838b29760df45048a07139a32ac6498c1512660194b1281b7068a1fb410884fd1246037c34f400388fa000a084c0a1001a034405b8151015600ec6d1816d017b00ec055908c814f028405b817d03c5011606880bd001610cc40f837902564824143811902363664022819d02f502860b8816f001a034409d80b3014205cc08480a706f905ce0598172814300ec00680d10142002c219881f00fe04ac9048118814302cc0504173811a028600680d1027600ec0504171807602cc098416f816600ec00680d10276368c087816d8e6a42d2087c03b2119019e2038066821300ec09885f90bfa17fc5298b6f166e2da420b825516d60e2c5048a0f140e35fc4e68cab13ea23bc60a8157117e097c097841b126502d605b8150807700ec00681e3016a043a000c1090001001e003859c81fb03f400040cb819600020b5c619000105a6193800081bb037400041638c7200020add4f100010116022800082ab2f8400041518fce00020a7d2df0001052e190800082930d5c00041418792000209dcfed000104e63b28000826f5644000413587a60002045c08b000103a6074800082670c8c000412f800e080a095d4730001049ea4680008243098c000411f9c0a000208ed6bd0001045eb238000822b50d40004113a8ee0002088c9b30001041e8e48000820b4da40004103a5920002080d377000103ee9be800081f3489c00040f7957a000207acdb5000103ce6ed800081e303e400040ef863a0002070c3490001037e003822081b7001c1ca40d986aa000206ac3510001034618f8000819b0fe400040c787f60002061c235000103061138000817f0e5c00040bd8732000205bc3a3000102d60008d1b185902ce1b98000807700041b9803a815700042548be680770004006831f03c63fb4055942b00021c541d1804d2a365af40388559098e143c023846701220f4c006831f1fda029c77782b1095a20a432e841f0fe6284c0e982f71ef500c6000831f035a00c4259803b01ce12dc40b40ab80020244006831f1fda00ce05a8032806300040d6803080a3000411381fc80630a64ae38683244e1d2c2f54025806229ba006c051009e0004006805101320e04012881f05ca25f2028c00106e6003402880ab014e2b5c00040ab8002003454c810680a3000418e8fed0112000401281e3054a0f2c098831d1fda0234846957f00a228844e789d92b5a000418e8fed004a0f2cad882a5211a00341c087350cd23314954821908f240fc000804d01da045418e8fed103e389400a854d04c2126425186c90476103c221965e80a34964028403396d61ba45b440258066013c000800d006602647b5800d0066026401280ab0163) (q (ReplayFast.packedGroup 6 0x1eac0a381590506013405b811d0e620204612872b020612dc074814901d5003e00b800b000a000c399873500d204f2002c00300a6002c001800f0cea00540b280050362030c090870f008202cc1c081551d8e1ccc0ac8479090e006404693650bf201d451089a112b2163c069812d022235cc2a14019802e002c001800f0cea00540b28005027e14d412087752aa64b342fc8543006a0514adb40159bce003e009800d0006002c00b8005036204fc09e822b02621cd4334808d002a05942fc83bf04fe01d418a831308fa11fc5108a231436003c4ec89f5059e25a44c888bf04de134400585f90ac201542ec40158006014c00980030032007c09f813d0cd204c4115801b01fe030432c823b003a1dcc3d086c52bd6275c6558014803b004c07f880b101e023477f84f9086e0e4400e813680370174068807309ae006c14880cd02d653241ea83cf2726583caf5887b2121007e00980030016005c006822b011a04f439a8131000a06c409f854304ea5bf41f08413274a02945108a2314360b6c4e789d913ea258c63888bf028e07dc43840058006001401c8052802b000c00b800b027a1cd403283d91cfe00da002c005009e004c001822b103e00140318036800b004c0058003002e0034115808d011e059c2b380210c8602fc09f813d0cd21cd409880ef06b204a4022813b009a150c04a816501da0f8400f80a51446286c513801505b611f423f8319062e27d44b483bd119a144c002896100b2036c0164021903e10e408240178026000c0d740138026013c0108091002d008606780139bce000c2cb800300ba056400b8535002600840d880990482059c3108567021a44e45178959134e1bec1b385b10476126404f86dc8027000c00c8013004d008e0018241095214d401181770065008e00584a907b203e4b3a860f0046076a013c0030016003429a805d02b204f42be85430032190c1f08419004206c40b38d6d12ae25646558965145e492cb128cb71cc6426439f8189118100860138016803301740f840178006165c00b806d0021005e005800d000600a409e81670a6a008431081650bf20044067813f0ab200641d686690e2a005cab491d903360f641f883f3145e28b4399873f0772094c4ba92451216086c0a980b901ea05840d3804f026a111200bc0290ee6013c00181670a6a008431080290e2a0044067801901a202dc09a80af008e013408e81b10482024ca0984671cae3c040df9233002e03a451a81d305ee04544668c208053000c0108019027e014c001813d0006059c06885350276056401491d9145e256401b8051018219640d88099048208ec8d64029801600bcb1287730efe1e04015802900e900ae005800d0bfe17f4014825f005500be00181670c42286c64982e1006d00ae001800b02b2059c31086b308a2108c0eb810b146659d40dd83d902a6571c01b40298e6613e401b40218006006401080530062033a010c0030032004c0018167015605642dd81ce803f002cac7924a8033007c02780030016003400f8165011e14d42a1841907c204fc09e866902ce157c09a827501c609a41298a1b0c5618a44b38a2f24960a340a3830500320b64359401f800614d400f81670ace188401e8268803f0044254803701ee00f40a240138062014a008c00300a5003600181cc8017061c001c013003e000c00680d1005200ac00580c300d203cc6f391e90a1e11ac07c811100760bac07e400b8006013c014800b0056032c00f881d001a02343728003002201e40428403141232ac1578e9307b200fc01b80210cfe0304125814b1a5652ac08384e7005e01c201fc00b00ae1bb45cf402b8006068c015403b801a030c00f806901e6143c08880d102a2002c37285cb027100ae014800b2816000c027801f0052002c03e80030056100c5038c93210e1bb401d402b801a034400f802501fe01f400180c502ee022c9fd8ef3024500a6006801f005228440f140298006013c01f802903c6016c00586e5003e1564ab78003001a034401b809b0cfe030412587930055016e00f8003001a03e406680c7091e118c00d859b0636026c070824b0fba579a014c029003d00fe00f808703c500ce068935701ea3324271401f806600fc005801f000656c437580e4807f007c036941b003e01b45b680339bce007e00f80330015007e00581310dca007c6f4803e803f007c9db800a807f002c001806a803f002c098800d01a2007c0a28ab103c6156401b868305320374b0280f9018e3094247878d09561d6201dc0c91761007e005803d0261002e00f8de7001500e633a8140806b0344259811f0532091c01a80f92c0900d633a87510bd5008e26d84e48017002c009c00300bd002e001804f001a004c011800b0022000ca774011903a0234068867b017a1e6c0b183911dfe04dc21b801c8017008c0468013000600340088a1100f2002c04c80608047000c011804e804b19ec06880c10496598a011c025004600d4009800303d6000c00680d1017e208408080fb00c610c4982808b02260354063801a804b004c0118035001a00ec0d58bc30006100c5038c9309520b043078039225a138a011c03f001a004c01a80030046010c20180991412281c1be89cd1956324c2ff802500ca421c1f880670fd5010e05f81690735008e01a8022807f12a40098097001a) (ReplayFast.packedGroup 4 0x440028013000205340058003000202340078543000e05942fc8075144225640028013000600043cd867b2a5206c440e870305661b6c0b38093047600246b68e49038205641c08a38800f00140518001800a001c00080d1016a068a000c00b000600140038001048214d4007800d002a379c003400d800a000c0058017000e150c1f0800104ea09040d886f70a6a003c33d8065259a4e9495f8a2114361dcc3be877b036a256464989630776020c0a3890b12620a0c03d808102660272003c00b000614d4003800f0036059497f8a1b1926003400c81b12272059a00dc00d000a009401b4019800a002c001800f01f6010c208801582ca09740b3400d8006150c003813d0a6a003c00a81b104ea002c00b800d259a4e9495f815d02be08f41c3401580fa0012003c00b000a000c29a800f00fa059c1208015004a12cc00c81650036554c3008123039e13742db911f000e056200dc0050006003c03e85350482005401280190ee6013c003c0050006003c03e80250032059425981b10a6a006c50d8c93000e06fa00dc00b0006001405b804d004a12cc381800f1592073c02480e7056659341279288803300140628022802b005c0058003000a004c03e816703621c0c09e800f0cf6150c13a96fd07c24b3495f8a2114361dcc025895912c6))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H3 := by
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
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
  have Z531 := (m.upC 11 0 [10, 9, 43] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z540 := (m.upC 11 0 [9, 15, 43] (by decide))
  have Z543 := (m.upC 11 0 [9, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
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
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1394 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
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
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1844 := (m.upC 35 1 [39, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1854 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2171 := (m.upC 42 0 [43, 40, 46] (by decide))
  have Z2172 := (m.upC 42 0 [43, 40, 34] (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2175 := (m.upC 42 0 [43, 46, 34] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2230 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2242 := (m.upC 43 0 [47, 59, 11] (by decide))
  have Z2249 := (m.lowC 43 0 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2277 := (m.upC 44 0 [45, 46, 40] (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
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
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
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
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2670 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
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
  have Z2860 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2871 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2872 := (m.upC 55 0 [53, 51, 23] (by decide))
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
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3447 := (m.bitC 12 4 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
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
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3726 := (m.bitC 43 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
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
  have Z3872 := (m.bitC 60 5 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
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
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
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
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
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
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h53 h58 h59 h64 h84 h96 h100 h107 h110 h122 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u20 := (R u84 Z951 84)
  have u36 := (R u100 Z1799 100)
  have u108 := (R u44 Z2223 44)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2926 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u1 Z808 1),Z3840,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1517,Z2341⟩,⟨⟨(R u7 Z297 7),Z3247,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u84 Z1003 84),Z3940,(R u84 Z1003 84),(R u84 Z1003 84)⟩,(R Z1715 u36 36),(R u121 Z2531 121)⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨(R u84 Z1196 84),Z4017,(R u84 Z1196 84),(R u84 Z1196 84)⟩,(R u6 Z1925 6),(R u84 Z2682 84)⟩,⟨⟨Z633,Z3641,Z633,Z633⟩,⟨Z1375,(R Z4128 u107 107),Z1375,Z1375⟩,(R u44 Z2119 44),Z2824⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u121 Z3040 121),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z866 u20 20),Z3876,(R Z866 u20 20),(R Z866 u20 20)⟩,(R u32 Z1543 32),Z2394⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3301,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1057,Z3962,Z1057,Z1057⟩,(R Z1771 u36 36),Z2570⟩,⟨⟨(R Z522 u107 107),Z3488,(R Z522 u107 107),(R Z522 u107 107)⟩,⟨(R u121 Z1251 121),(R Z4053 u107 107),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u7 Z1974 7),Z2738⟩,⟨⟨(R u70 Z673 70),Z3710,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨Z1411,Z4144,Z1411,Z1411⟩,(R u44 Z2174 44),Z2846⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3111 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z916,Z3902,Z916,Z916⟩,(R Z1583 u96 96),(R Z2434 u107 107)⟩,⟨⟨(R u65 Z399 65),Z3325,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1099 70),Z3978,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u100 Z1848 100),Z2610⟩,⟨⟨Z564,Z3546,Z564,Z564⟩,⟨(R Z1294 u58 58),Z4071,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2014,Z2771⟩,⟨⟨(R u71 Z720 71),Z3758,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨Z1459,(R Z4160 u53 53),Z1459,Z1459⟩,(R u44 Z2236 44),Z2871⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3207 u110 110) u122 122) u125 125),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R u84 Z982 84),Z3924,(R u84 Z982 84),(R u84 Z982 84)⟩,(R u1 Z1655 1),(R Z2485 u110 110)⟩,⟨⟨Z440,Z3380,Z440,Z440⟩,⟨(R u71 Z1139 71),Z4000,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1889,Z2645⟩,⟨⟨(R Z601 u5 5),Z3581,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R Z1344 u59 59),Z4089,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u57 Z2070 57),Z2794⟩,⟨⟨Z761,Z3794,Z761,Z761⟩,(R u32 Z1485 32),Z2317,Z2897⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),(R u121 Z2936 121),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u65 Z824 65),Z3859,(R u65 Z824 65),(R u65 Z824 65)⟩,(R Z1529 u96 96),Z2348⟩,⟨⟨(R u71 Z303 71),Z3257,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1032,Z3944,Z1032,Z1032⟩,Z1724,Z2542⟩,⟨⟨Z480,Z3445,Z480,Z480⟩,⟨(R u57 Z1220 57),Z4023,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u70 Z1941 70),(R u84 Z2686 84)⟩,⟨⟨(R u6 Z642 6),Z3651,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨(R u32 Z1381 32),Z4132,(R u32 Z1381 32),(R u32 Z1381 32)⟩,Z2126,Z2833⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3074 u58 58) u59 59) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u84 Z875 84),Z3880,(R u84 Z875 84),(R u84 Z875 84)⟩,Z1550,Z2399⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3312 u96 96),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1069 6),Z3966,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1784,(R Z2589 u122 122)⟩,⟨⟨Z527,Z3498,Z527,Z527⟩,⟨(R u121 Z1258 121),Z4057,(R u121 Z1258 121),(R u121 Z1258 121)⟩,(R u71 Z1988 71),(R Z2747 u125 125)⟩,⟨⟨(R u7 Z688 7),Z3721,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R u84 Z1421 84),(R Z4148 u53 53),(R u84 Z1421 84),(R u84 Z1421 84)⟩,Z2181,Z2853⟩⟩,⟨⟨⟨Z141,(R u57 Z3124 57),Z141,Z141⟩,⟨(R u84 Z926 84),Z3908,(R u84 Z926 84),(R u84 Z926 84)⟩,(R u32 Z1592 32),(R u44 Z2440 44)⟩,⟨⟨(R u65 Z408 65),Z3333,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨Z1105,Z3984,Z1105,Z1105⟩,Z1852,(R Z2618 u59 59)⟩,⟨⟨(R Z575 u108 108),Z3563,(R Z575 u108 108),(R Z575 u108 108)⟩,⟨Z1307,Z4075,Z1307,Z1307⟩,(R Z2034 u36 36),Z2781⟩,⟨⟨(R u71 Z727 71),Z3764,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨Z1466,Z4164,Z1466,Z1466⟩,Z2276,(R Z2883 u64 64)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3231,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u84 Z986 84),Z3928,(R u84 Z986 84),(R u84 Z986 84)⟩,(R u65 Z1673 65),(R u57 Z2490 57)⟩,⟨⟨Z450,Z3386,Z450,Z450⟩,⟨(R u71 Z1148 71),Z4004,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1900 u69 69),Z2649⟩,⟨⟨Z610,Z3596,Z610,Z610⟩,⟨(R Z1348 u59 59),Z4116,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u57 Z2078 57),Z2801⟩,⟨⟨Z778,Z3823,Z778,Z778⟩,Z1491,(R (R Z2326 u110 110) u125 125),Z2902⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u121 Z2943 121),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨(R u65 Z832 65),Z3863,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1534,Z2383⟩,⟨⟨(R u71 Z311 71),(R Z3261 u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1039,Z3950,Z1039,Z1039⟩,(R u100 Z1731 100),Z2554⟩,⟨⟨Z490,Z3458,Z490,Z490⟩,⟨(R u57 Z1229 57),(R Z4027 u53 53),(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1952 u110 110),(R u100 Z2690 100)⟩,⟨⟨(R u6 Z650 6),Z3670,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1391,Z4136,Z1391,Z1391⟩,Z2152,Z2837⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3096,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R u84 Z882 84),Z3884,(R u84 Z882 84),(R u84 Z882 84)⟩,Z1572,Z2411⟩,⟨⟨(R u1 Z376 1),(R Z3316 u96 96),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u6 Z1076 6),(R Z3970 u53 53),(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u100 Z1829 100),Z2594⟩,⟨⟨(R u44 Z537 44),Z3505,(R u44 Z537 44),(R u44 Z537 44)⟩,⟨Z1270,Z4061,Z1270,Z1270⟩,(R u71 Z1997 71),(R Z2752 u125 125)⟩,⟨⟨(R u7 Z697 7),Z3735,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1449,Z4152,Z1449,Z1449⟩,(R Z2196 u59 59),Z2857⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3178,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u84 Z933 84),Z3912,(R u84 Z933 84),(R u84 Z933 84)⟩,(R (R u32 Z1611 32) u64 64),Z2450⟩,⟨⟨Z417,Z3351,Z417,Z417⟩,⟨(R u7 Z1118 7),Z3988,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R (R Z1875 u5 5) u53 53),Z2630⟩,⟨⟨(R Z579 u108 108),Z3569,(R Z579 u108 108),(R Z579 u108 108)⟩,⟨(R Z1318 u122 122),Z4081,(R Z1318 u122 122),(R Z1318 u122 122)⟩,Z2045,Z2785⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,(R Z1477 u125 125),Z2283,Z2887⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z3235 u64 64),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u84 Z992 84),Z3932,(R u84 Z992 84),(R u84 Z992 84)⟩,(R u65 Z1681 65),(R u57 Z2503 57)⟩,⟨⟨Z457,Z3403,Z457,Z457⟩,⟨(R u71 Z1155 71),Z4008,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u6 Z1912 6),Z2674⟩,⟨⟨Z618,Z3616,Z618,Z618⟩,⟨Z1365,Z4120,Z1365,Z1365⟩,(R u121 Z2096 121),Z2805⟩,⟨⟨(R Z791 u96 96),Z3827,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u32 Z1496 32),Z2331,Z2907⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z3027 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z845,Z3872,Z845,Z845⟩,(R u32 Z1538 32),Z2388⟩,⟨⟨Z315,Z3293,Z315,Z315⟩,⟨Z1048,Z3958,Z1048,Z1048⟩,Z1746,(R Z2563 u58 58)⟩,⟨⟨Z501,Z3470,Z501,Z501⟩,⟨(R u57 Z1235 57),Z4031,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u7 Z1967 7),Z2729⟩,⟨⟨(R u70 Z661 70),Z3690,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1404,Z4140,Z1404,Z1404⟩,(R (R Z2168 u110 110) u122 122),Z2841⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z3102 u108 108) u122 122),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z896,Z3896,Z896,Z896⟩,Z1578,Z2422⟩,⟨⟨(R u1 Z385 1),Z3320,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1091 70),Z3974,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u100 Z1841 100),Z2601⟩,⟨⟨Z555,Z3521,Z555,Z555⟩,⟨Z1277,(R Z4067 u107 107),Z1277,Z1277⟩,(R u71 Z2003 71),Z2766⟩,⟨⟨(R u7 Z706 7),Z3749,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨Z1453,Z4156,Z1453,Z1453⟩,(R u44 Z2229 44),Z2862⟩⟩,⟨⟨⟨(R u6 Z261 6),(R (R Z3184 u58 58) u64 64),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z942,(R Z3920 u107 107),Z942,Z942⟩,(R u1 Z1644 1),Z2481⟩,⟨⟨Z428,Z3373,Z428,Z428⟩,⟨(R u7 Z1126 7),(R Z3996 u107 107),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1881,Z2641⟩,⟨⟨Z587,Z3575,Z587,Z587⟩,⟨Z1322,(R Z4085 u53 53),Z1322,Z1322⟩,(R u100 Z2054 100),Z2790⟩,⟨⟨(R u32 Z749 32),Z3787,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1481,Z2301,Z2891⟩⟩,⟨⟨⟨(R u7 Z293 7),Z3243,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u84 Z999 84),Z3936,(R u84 Z999 84),(R u84 Z999 84)⟩,Z1693,(R u121 Z2523 121)⟩,⟨⟨Z466,Z3415,Z466,Z466⟩,⟨(R u32 Z1172 32),Z4012,(R u32 Z1172 32),(R u32 Z1172 32)⟩,(R u6 Z1920 6),Z2678⟩,⟨⟨(R Z627 u69 69),Z3627,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1371,(R Z4124 u107 107),Z1371,Z1371⟩,(R u121 Z2109 121),Z2813⟩,⟨⟨(R u1 Z800 1),Z3833,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1512,Z2335,Z2911⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u57 Z2927 57),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u1 Z811 1),Z3841,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1525,Z2343⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3254,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z1004,Z3941,Z1004,Z1004⟩,(R u100 Z1720 100),(R u121 Z2532 121)⟩,⟨⟨Z473,Z3437,Z473,Z473⟩,⟨(R u84 Z1202 84),Z4018,(R u84 Z1202 84),(R u84 Z1202 84)⟩,Z1926,(R u100 (R u84 Z2683 84) 100)⟩,⟨⟨(R u6 Z635 6),Z3642,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R u32 Z1376 32),(R Z4129 u107 107),(R u32 Z1376 32),(R u32 Z1376 32)⟩,(R u44 Z2121 44),(R Z2829 u53 53)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z3050 u107 107),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R Z868 u20 20),Z3877,(R Z868 u20 20),(R Z868 u20 20)⟩,(R u32 Z1544 32),Z2395⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3302,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1063 6),Z3963,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u100 Z1773 100),Z2583⟩,⟨⟨(R Z524 u107 107),Z3489,(R Z524 u107 107),(R Z524 u107 107)⟩,⟨(R u121 Z1252 121),Z4054,(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u7 Z1976 7),Z2739⟩,⟨⟨(R u70 Z676 70),Z3716,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u84 Z1415 84),Z4145,(R u84 Z1415 84),(R u84 Z1415 84)⟩,(R u44 Z2175 44),Z2847⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3112 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R Z919 u20 20),Z3903,(R Z919 u20 20),(R Z919 u20 20)⟩,(R Z1584 u96 96),Z2435⟩,⟨⟨(R u65 Z402 65),Z3327,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u70 Z1100 70),Z3979,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R (R u100 Z1849 100) u108 108),(R Z2615 u59 59)⟩,⟨⟨Z565,Z3547,Z565,Z565⟩,⟨(R Z1295 u58 58),(R Z4072 u53 53),(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z2019,(R Z2776 u53 53)⟩,⟨⟨(R u71 Z721 71),Z3759,(R u71 Z721 71),(R u71 Z721 71)⟩,⟨Z1460,(R Z4161 u53 53),Z1460,Z1460⟩,(R u44 Z2239 44),Z2872⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3209 u110 110) u122 122) u125 125),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R u84 Z983 84),Z3925,(R u84 Z983 84),(R u84 Z983 84)⟩,(R u1 Z1659 1),(R Z2486 u108 108)⟩,⟨⟨Z442,Z3382,Z442,Z442⟩,⟨(R u71 Z1142 71),Z4001,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1890,Z2646⟩,⟨⟨(R Z602 u5 5),Z3589,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1345 u59 59),(R Z4113 u107 107),(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u57 Z2072 57),Z2796⟩,⟨⟨Z766,Z3811,Z766,Z766⟩,Z1487,Z2320,Z2899⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u121 Z2937 121),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u65 Z826 65),Z3860,(R u65 Z826 65),(R u65 Z826 65)⟩,(R Z1530 u96 96),Z2351⟩,⟨⟨(R u71 Z308 71),(R Z3258 u125 125),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1034,Z3947,Z1034,Z1034⟩,Z1725,Z2545⟩,⟨⟨Z481,Z3446,Z481,Z481⟩,⟨(R u57 Z1223 57),Z4024,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u70 Z1944 70),(R u100 Z2687 100)⟩,⟨⟨(R u6 Z644 6),Z3661,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨(R u32 Z1382 32),Z4133,(R u32 Z1382 32),(R u32 Z1382 32)⟩,(R u44 Z2128 44),Z2834⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3083,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z876,Z3881,Z876,Z876⟩,Z1552,Z2401⟩,⟨⟨Z368,(R Z3313 u96 96),Z368,Z368⟩,⟨(R u6 Z1071 6),Z3967,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R Z1798 u107 107),(R Z2591 u122 122)⟩,⟨⟨Z528,Z3500,Z528,Z528⟩,⟨(R u121 Z1260 121),(R Z4058 u53 53),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u71 Z1991 71),(R Z2748 u125 125)⟩,⟨⟨(R u7 Z691 7),Z3722,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨(R Z1424 u96 96),Z4149,(R Z1424 u96 96),(R Z1424 u96 96)⟩,Z2183,Z2854⟩⟩,⟨⟨⟨(R (R Z164 u20 20) u36 36),(R Z3129 u53 53),(R (R Z164 u20 20) u36 36),(R (R Z164 u20 20) u36 36)⟩,⟨(R u84 Z928 84),Z3909,(R u84 Z928 84),(R u84 Z928 84)⟩,(R u32 Z1593 32),(R u44 Z2442 44)⟩,⟨⟨(R u65 Z409 65),Z3335,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨Z1110,Z3985,Z1110,Z1110⟩,Z1854,(R Z2619 u59 59)⟩,⟨⟨(R Z576 u108 108),Z3564,(R Z576 u108 108),(R Z576 u108 108)⟩,⟨Z1309,Z4076,Z1309,Z1309⟩,(R u100 Z2038 100),Z2782⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨Z1468,Z4165,Z1468,Z1468⟩,Z2277,(R Z2884 u64 64)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3232 u59 59) u64 64),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u84 Z988 84),(R Z3929 u53 53),(R u84 Z988 84),(R u84 Z988 84)⟩,(R u65 Z1675 65),(R u57 Z2496 57)⟩,⟨⟨Z451,Z3388,Z451,Z451⟩,⟨(R u71 Z1150 71),(R Z4005 u53 53),(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R Z1901 u69 69),Z2652⟩,⟨⟨Z612,Z3613,Z612,Z612⟩,⟨Z1353,Z4117,Z1353,Z1353⟩,(R u57 Z2080 57),Z2802⟩,⟨⟨(R Z786 u96 96),Z3824,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1492 32),(R (R Z2327 u110 110) u125 125),Z2903⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u121 Z2944 121),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u65 Z834 65),Z3864,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1535 32),Z2384⟩,⟨⟨(R u71 Z312 71),(R Z3263 u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1041,Z3951,Z1041,Z1041⟩,(R u100 Z1733 100),Z2557⟩,⟨⟨Z493,Z3462,Z493,Z493⟩,⟨(R u57 Z1231 57),Z4028,(R u57 Z1231 57),(R u57 Z1231 57)⟩,Z1958,(R u84 Z2691 84)⟩,⟨⟨(R u6 Z651 6),Z3672,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R u32 Z1394 32),Z4137,(R u32 Z1394 32),(R u32 Z1394 32)⟩,(R (R (R Z2164 u108 108) u110 110) u122 122),Z2838⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3099 u108 108) u122 122),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨(R u84 Z884 84),Z3885,(R u84 Z884 84),(R u84 Z884 84)⟩,Z1573,Z2412⟩,⟨⟨(R u1 Z377 1),Z3317,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u6 Z1077 6),Z3971,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u100 Z1832 100),Z2595⟩,⟨⟨(R u44 Z540 44),Z3506,(R u44 Z540 44),(R u44 Z540 44)⟩,⟨Z1271,Z4062,Z1271,Z1271⟩,(R u71 Z1999 71),Z2753⟩,⟨⟨(R u7 Z700 7),Z3739,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1450,(R Z4153 u53 53),Z1450,Z1450⟩,(R u44 Z2224 44),Z2858⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R Z3179 u58 58) u64 64),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z935,Z3917,Z935,Z935⟩,(R (R u32 Z1612 32) u64 64),(R Z2459 u64 64)⟩,⟨⟨Z421,Z3352,Z421,Z421⟩,⟨(R u7 Z1120 7),Z3993,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R (R Z1876 u5 5) u53 53),Z2632⟩,⟨⟨Z580,Z3570,Z580,Z580⟩,⟨(R Z1319 u122 122),Z4082,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u100 Z2048 100),Z2786⟩,⟨⟨Z739,Z3783,Z739,Z739⟩,(R Z1478 u125 125),Z2289,Z2888⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3236 u59 59) u64 64),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u84 Z994 84),Z3933,(R u84 Z994 84),(R u84 Z994 84)⟩,(R u65 Z1682 65),(R u121 Z2516 121)⟩,⟨⟨Z459,Z3408,Z459,Z459⟩,⟨(R u71 Z1156 71),Z4009,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u6 Z1914 6),Z2675⟩,⟨⟨Z619,Z3619,Z619,Z619⟩,⟨Z1366,Z4121,Z1366,Z1366⟩,(R u121 Z2098 121),Z2806⟩,⟨⟨Z792,Z3828,Z792,Z792⟩,(R u32 Z1497 32),Z2332,Z2908⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z3029 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z852,Z3873,Z852,Z852⟩,(R u32 Z1539 32),Z2390⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3295,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1051 u69 69),(R Z3959 u107 107),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1760,(R Z2565 u58 58)⟩,⟨⟨Z503,Z3471,Z503,Z503⟩,⟨Z1237,Z4048,Z1237,Z1237⟩,(R u7 Z1968 7),Z2730⟩,⟨⟨(R u70 Z664 70),Z3696,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1405,Z4141,Z1405,Z1405⟩,(R (R (R Z2169 u108 108) u110 110) u122 122),Z2843⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R Z3103 u108 108),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z898,Z3897,Z898,Z898⟩,Z1579,Z2424⟩,⟨⟨(R u1 Z386 1),Z3321,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1093 70),Z3975,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u100 Z1844 100),Z2604⟩,⟨⟨Z556,Z3522,Z556,Z556⟩,⟨(R Z1291 u58 58),Z4068,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u71 Z2004 71),Z2767⟩,⟨⟨Z709,Z3750,Z709,Z709⟩,⟨Z1454,Z4157,Z1454,Z1454⟩,(R u44 Z2230 44),Z2863⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3199,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z950,Z3921,Z950,Z950⟩,(R u1 Z1647 1),(R (R Z2482 u108 108) u110 110)⟩,⟨⟨Z431,Z3375,Z431,Z431⟩,⟨(R u7 Z1127 7),Z3997,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1883,Z2642⟩,⟨⟨Z590,Z3577,Z590,Z590⟩,⟨Z1328,Z4086,Z1328,Z1328⟩,Z2061,Z2791⟩,⟨⟨(R u32 Z751 32),Z3789,(R u32 Z751 32),(R u32 Z751 32)⟩,(R u32 Z1482 32),Z2302,Z2893⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3244,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u84 Z1000 84),Z3937,(R u84 Z1000 84),(R u84 Z1000 84)⟩,Z1699,(R u121 Z2525 121)⟩,⟨⟨Z468,Z3417,Z468,Z468⟩,⟨(R u32 Z1178 32),Z4013,(R u32 Z1178 32),(R u32 Z1178 32)⟩,(R u6 Z1921 6),(R u100 Z2679 100)⟩,⟨⟨(R Z628 u69 69),Z3632,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨Z1372,(R Z4125 u107 107),Z1372,Z1372⟩,(R Z2112 u107 107),Z2814⟩,⟨⟨(R u1 Z802 1),Z3835,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1513,Z2336,(R u57 Z2923 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R u57 Z2928 57),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z814,Z3854,Z814,Z814⟩,Z1526,Z2345⟩,⟨⟨(R u71 Z301 71),Z3255,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3942,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R u100 Z1721 100),Z2537⟩,⟨⟨Z474,Z3441,Z474,Z474⟩,⟨(R Z1213 u96 96),Z4021,(R Z1213 u96 96),(R Z1213 u96 96)⟩,(R u70 Z1935 70),Z2684⟩,⟨⟨(R u6 Z638 6),Z3644,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1378,(R Z4130 u107 107),Z1378,Z1378⟩,Z2122,(R Z2830 u53 53)⟩⟩,⟨⟨⟨Z35,Z3052,Z35,Z35⟩,⟨(R u84 Z872 84),Z3878,(R u84 Z872 84),(R u84 Z872 84)⟩,Z1547,Z2396⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3304,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1065 6),Z3964,(R u6 Z1065 6),(R u6 Z1065 6)⟩,(R u100 Z1775 100),Z2586⟩,⟨⟨(R Z525 u107 107),Z3491,(R Z525 u107 107),(R Z525 u107 107)⟩,⟨(R u121 Z1255 121),Z4055,(R u121 Z1255 121),(R u121 Z1255 121)⟩,(R u7 Z1978 7),Z2742⟩,⟨⟨(R Z682 u110 110),Z3718,(R Z682 u110 110),(R Z682 u110 110)⟩,⟨(R u84 Z1416 84),Z4146,(R u84 Z1416 84),(R u84 Z1416 84)⟩,(R u44 Z2177 44),Z2849⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3117 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R Z921 u20 20),Z3904,(R Z921 u20 20),(R Z921 u20 20)⟩,(R Z1585 u96 96),(R u44 Z2436 44)⟩,⟨⟨(R u65 Z403 65),Z3328,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u70 Z1102 70),Z3980,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R (R u100 Z1850 100) u108 108),(R Z2616 u59 59)⟩,⟨⟨Z567,Z3550,Z567,Z567⟩,⟨Z1301,Z4073,Z1301,Z1301⟩,Z2025,(R Z2777 u53 53)⟩,⟨⟨(R u71 Z723 71),Z3762,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨Z1462,Z4162,Z1462,Z1462⟩,(R u44 Z2242 44),(R Z2880 u64 64)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z3210 u110 110) u122 122),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R u84 Z984 84),Z3926,(R u84 Z984 84),(R u84 Z984 84)⟩,Z1661,(R (R Z2487 u108 108) u110 110)⟩,⟨⟨Z443,Z3384,Z443,Z443⟩,⟨(R u71 Z1144 71),Z4002,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1892,Z2647⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,⟨(R Z1346 u59 59),Z4114,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u57 Z2074 57),Z2797⟩,⟨⟨Z769,Z3816,Z769,Z769⟩,Z1488,(R (R Z2323 u110 110) u125 125),Z2900⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u121 Z2938 121),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u65 Z828 65),Z3861,(R u65 Z828 65),(R u65 Z828 65)⟩,(R Z1531 u96 96),Z2353⟩,⟨⟨(R u71 Z309 71),(R Z3259 u125 125),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1035,Z3948,Z1035,Z1035⟩,Z1727,Z2548⟩,⟨⟨Z484,Z3447,Z484,Z484⟩,⟨(R u57 Z1225 57),Z4025,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u70 Z1947 70),(R u84 Z2688 84)⟩,⟨⟨(R u6 Z647 6),Z3663,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨(R u32 Z1387 32),Z4134,(R u32 Z1387 32),(R u32 Z1387 32)⟩,(R u44 Z2130 44),Z2835⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3085,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z878,Z3882,Z878,Z878⟩,Z1553,Z2404⟩,⟨⟨(R u1 Z370 1),(R Z3314 u96 96),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u6 Z1073 6),Z3968,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u100 Z1826 100),(R Z2592 u122 122)⟩,⟨⟨(R u44 Z531 44),Z3501,(R u44 Z531 44),(R u44 Z531 44)⟩,⟨(R u121 Z1261 121),Z4059,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u71 Z1993 71),(R Z2750 u125 125)⟩,⟨⟨(R u7 Z694 7),Z3726,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1428,Z4150,Z1428,Z1428⟩,Z2185,Z2855⟩⟩,⟨⟨⟨(R u100 (R u84 Z187 84) 100),Z3158,(R u100 (R u84 Z187 84) 100),(R u100 (R u84 Z187 84) 100)⟩,⟨(R u84 Z929 84),Z3910,(R u84 Z929 84),(R u84 Z929 84)⟩,(R (R u32 Z1609 32) u64 64),Z2444⟩,⟨⟨(R u65 Z411 65),Z3339,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1113 7),Z3986,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1857,(R Z2620 u59 59)⟩,⟨⟨(R Z577 u108 108),Z3566,(R Z577 u108 108),(R Z577 u108 108)⟩,⟨Z1312,Z4079,Z1312,Z1312⟩,(R u100 Z2042 100),Z2783⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨Z1471,Z4166,Z1471,Z1471⟩,Z2278,(R Z2885 u64 64)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3233 u59 59) u64 64),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u84 Z990 84),(R Z3930 u53 53),(R u84 Z990 84),(R u84 Z990 84)⟩,(R u65 Z1676 65),(R u57 Z2497 57)⟩,⟨⟨Z453,Z3390,Z453,Z453⟩,⟨(R u71 Z1152 71),(R Z4006 u53 53),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R Z1904 u69 69),Z2658⟩,⟨⟨Z613,Z3614,Z613,Z613⟩,⟨Z1354,(R Z4118 u53 53),Z1354,Z1354⟩,(R u57 Z2081 57),Z2803⟩,⟨⟨(R Z789 u96 96),Z3825,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1493 32),(R Z2328 u125 125),Z2905⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u121 Z2945 121) u122 122) u125 125),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u65 Z837 65),Z3866,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u32 Z1536 32),Z2385⟩,⟨⟨(R u71 Z313 71),Z3291,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1043,Z3952,Z1043,Z1043⟩,Z1736,Z2560⟩,⟨⟨Z495,Z3465,Z495,Z495⟩,⟨(R u57 Z1232 57),Z4029,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u7 Z1962 7),(R u100 (R u84 Z2692 84) 100)⟩,⟨⟨(R u6 Z653 6),Z3686,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1399 u20 20),Z4138,(R Z1399 u20 20),(R Z1399 u20 20)⟩,(R (R (R Z2166 u108 108) u110 110) u122 122),Z2839⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z3100 u122 122),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R u84 Z886 84),Z3886,(R u84 Z886 84),(R u84 Z886 84)⟩,Z1575,Z2416⟩,⟨⟨(R u1 Z379 1),Z3318,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1086 70),Z3972,(R u70 Z1086 70),(R u70 Z1086 70)⟩,(R u100 Z1837 100),Z2598⟩,⟨⟨(R u44 Z543 44),Z3517,(R u44 Z543 44),(R u44 Z543 44)⟩,⟨Z1274,Z4063,Z1274,Z1274⟩,(R u71 Z2000 71),Z2764⟩,⟨⟨(R u7 Z701 7),Z3743,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1451,Z4154,Z1451,Z1451⟩,(R u44 Z2226 44),Z2859⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R Z3180 u58 58) u64 64),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z937,Z3918,Z937,Z937⟩,(R (R u32 Z1613 32) u64 64),Z2469⟩,⟨⟨Z424,Z3353,Z424,Z424⟩,⟨(R u7 Z1122 7),Z3994,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1879,Z2639⟩,⟨⟨Z584,Z3572,Z584,Z584⟩,⟨(R Z1320 u122 122),Z4083,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u100 Z2049 100),Z2787⟩,⟨⟨(R u32 Z742 32),Z3784,(R u32 Z742 32),(R u32 Z742 32)⟩,(R Z1479 u125 125),Z2297,Z2889⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z3237 u59 59),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u84 Z995 84),Z3934,(R u84 Z995 84),(R u84 Z995 84)⟩,(R u65 Z1684 65),(R u121 Z2519 121)⟩,⟨⟨Z460,Z3410,Z460,Z460⟩,⟨Z1158,Z4010,Z1158,Z1158⟩,(R u6 Z1915 6),(R u100 Z2676 100)⟩,⟨⟨Z622,Z3620,Z622,Z622⟩,⟨Z1369,Z4122,Z1369,Z1369⟩,(R u121 Z2100 121),Z2811⟩,⟨⟨(R u1 Z795 1),Z3829,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1499,Z2333,Z2909⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R u121 Z3036 121),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z854,Z3874,Z854,Z854⟩,(R u32 Z1540 32),Z2392⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3296,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R Z1053 u69 69),(R Z3960 u107 107),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1763,(R Z2566 u58 58)⟩,⟨⟨Z506,Z3472,Z506,Z506⟩,⟨(R u121 Z1246 121),Z4049,(R u121 Z1246 121),(R u121 Z1246 121)⟩,(R u7 Z1971 7),Z2733⟩,⟨⟨(R u70 Z667 70),Z3707,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u84 Z1409 84),(R Z4142 u53 53),(R u84 Z1409 84),(R u84 Z1409 84)⟩,(R u44 Z2171 44),Z2844⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R (R Z3104 u108 108) u122 122),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z911,Z3900,Z911,Z911⟩,(R Z1581 u96 96),(R Z2430 u107 107)⟩,⟨⟨Z391,Z3323,Z391,Z391⟩,⟨(R u70 Z1095 70),Z3976,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R (R u100 Z1846 100) u108 108),Z2606⟩,⟨⟨Z559,Z3524,Z559,Z559⟩,⟨(R Z1292 u58 58),Z4069,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z2005,Z2768⟩,⟨⟨(R u71 Z714 71),Z3756,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨Z1456,(R Z4158 u53 53),Z1456,Z1456⟩,(R u44 Z2233 44),Z2866⟩⟩,⟨⟨⟨(R u6 Z263 6),(R (R (R Z3205 u110 110) u122 122) u125 125),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R u84 Z979 84),Z3922,(R u84 Z979 84),(R u84 Z979 84)⟩,(R u1 Z1649 1),(R (R Z2483 u108 108) u110 110)⟩,⟨⟨Z433,Z3376,Z433,Z433⟩,⟨(R u7 Z1129 7),Z3998,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1884,Z2643⟩,⟨⟨Z596,Z3578,Z596,Z596⟩,⟨Z1339,Z4087,Z1339,Z1339⟩,Z2064,Z2792⟩,⟨⟨(R u32 Z755 32),Z3791,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1483 32),Z2313,Z2894⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3245,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u84 Z1001 84),Z3938,(R u84 Z1001 84),(R u84 Z1001 84)⟩,Z1701,(R u121 Z2528 121)⟩,⟨⟨Z469,Z3424,Z469,Z469⟩,⟨(R Z1186 u20 20),Z4014,(R Z1186 u20 20),(R Z1186 u20 20)⟩,(R u6 Z1923 6),(R u84 Z2680 84)⟩,⟨⟨(R Z631 u69 69),Z3633,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨Z1373,(R Z4126 u107 107),Z1373,Z1373⟩,Z2117,Z2815⟩,⟨⟨(R u1 Z804 1),Z3837,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1514,Z2337,(R u57 Z2924 57)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z821 65),Z3858,(R u65 Z821 65),(R u65 Z821 65)⟩,(R Z1528 u96 96),Z2346⟩,⟨⟨(R u71 Z302 71),Z3256,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R (R Z1028 u5 5) u53 53),Z3943,(R (R Z1028 u5 5) u53 53),(R (R Z1028 u5 5) u53 53)⟩,(R u100 Z1722 100),Z2541⟩,⟨⟨Z478,Z3443,Z478,Z478⟩,⟨Z1216,(R Z4022 u107 107),Z1216,Z1216⟩,(R u70 Z1938 70),(R u100 Z2685 100)⟩,⟨⟨(R u6 Z641 6),Z3645,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1379,(R Z4131 u107 107),Z1379,Z1379⟩,Z2124,(R Z2832 u53 53)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R u44 Z3072 44),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u84 Z873 84),Z3879,(R u84 Z873 84),(R u84 Z873 84)⟩,Z1549,Z2398⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3307,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1067 6),Z3965,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u100 Z1778 100),(R Z2588 u122 122)⟩,⟨⟨(R Z526 u107 107),Z3495,(R Z526 u107 107),(R Z526 u107 107)⟩,⟨(R u121 Z1257 121),Z4056,(R u121 Z1257 121),(R u121 Z1257 121)⟩,Z1979,Z2745⟩,⟨⟨Z686,Z3719,Z686,Z686⟩,⟨Z1417,Z4147,Z1417,Z1417⟩,(R u44 Z2179 44),Z2850⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u57 Z3118 57),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u84 Z925 84),Z3907,(R u84 Z925 84),(R u84 Z925 84)⟩,(R u32 Z1589 32),Z2437⟩,⟨⟨(R u65 Z405 65),Z3331,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u70 Z1103 70),Z3983,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R (R u100 Z1851 100) u108 108),Z2617⟩,⟨⟨Z574,Z3553,Z574,Z574⟩,⟨Z1306,Z4074,Z1306,Z1306⟩,(R Z2033 u36 36),Z2780⟩,⟨⟨(R u71 Z726 71),Z3763,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨Z1465,Z4163,Z1465,Z1465⟩,(R u44 (R Z2249 u36 36) 44),(R Z2881 u64 64)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3211,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u84 Z985 84),Z3927,(R u84 Z985 84),(R u84 Z985 84)⟩,(R u65 Z1670 65),Z2488⟩,⟨⟨Z448,Z3385,Z448,Z448⟩,⟨(R u71 Z1146 71),Z4003,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1895,Z2648⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨(R Z1347 u59 59),Z4115,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u57 Z2076 57),Z2800⟩,⟨⟨Z772,Z3817,Z772,Z772⟩,Z1490,(R (R Z2325 u110 110) u125 125),Z2901⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u121 Z2942 121),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u65 Z830 65),Z3862,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1533 u96 96),Z2382⟩,⟨⟨(R u71 Z310 71),(R Z3260 u125 125),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1037,Z3949,Z1037,Z1037⟩,(R u100 Z1730 100),Z2551⟩,⟨⟨Z486,Z3454,Z486,Z486⟩,⟨(R u57 Z1226 57),Z4026,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u70 Z1950 70),(R u100 (R u84 Z2689 84) 100)⟩,⟨⟨(R u6 Z648 6),Z3665,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨(R u32 Z1388 32),(R Z4135 u53 53),(R u32 Z1388 32),(R u32 Z1388 32)⟩,(R Z2142 u58 58),Z2836⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3087,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z880,Z3883,Z880,Z880⟩,Z1571,Z2410⟩,⟨⟨(R u1 Z373 1),(R Z3315 u96 96),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u6 Z1074 6),(R Z3969 u53 53),(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u100 Z1828 100),(R Z2593 u122 122)⟩,⟨⟨(R u44 Z534 44),Z3503,(R u44 Z534 44),(R u44 Z534 44)⟩,⟨Z1269,Z4060,Z1269,Z1269⟩,(R u71 Z1994 71),(R Z2751 u125 125)⟩,⟨⟨(R u7 Z695 7),Z3733,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1440,Z4151,Z1440,Z1440⟩,Z2188,Z2856⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3168,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u84 Z931 84),Z3911,(R u84 Z931 84),(R u84 Z931 84)⟩,(R (R u32 Z1610 32) u64 64),(R u44 Z2448 44)⟩,⟨⟨(R u65 Z412 65),Z3341,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1116 7),Z3987,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1863,Z2623⟩,⟨⟨(R Z578 u108 108),Z3568,(R Z578 u108 108),(R Z578 u108 108)⟩,⟨(R Z1317 u122 122),(R Z4080 u107 107),(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u100 Z2043 100),Z2784⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨(R Z1476 u125 125),Z4167,(R Z1476 u125 125),(R Z1476 u125 125)⟩,Z2280,Z2886⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z3234 u59 59) u64 64),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u84 Z991 84),Z3931,(R u84 Z991 84),(R u84 Z991 84)⟩,(R u65 Z1679 65),(R u57 Z2502 57)⟩,⟨⟨Z454,Z3401,Z454,Z454⟩,⟨(R u71 Z1153 71),Z4007,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1905,(R (R Z2670 u20 20) u36 36)⟩,⟨⟨Z616,Z3615,Z616,Z616⟩,⟨Z1360,Z4119,Z1360,Z1360⟩,(R u57 Z2083 57),Z2804⟩,⟨⟨(R Z790 u96 96),Z3826,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u32 Z1494 32),Z2330,Z2906⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z3026 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z840,Z3868,Z840,Z840⟩,(R u32 Z1537 32),Z2386⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3292,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1045,Z3957,Z1045,Z1045⟩,Z1744,(R Z2562 u58 58)⟩,⟨⟨Z496,Z3469,Z496,Z496⟩,⟨(R u57 Z1234 57),Z4030,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u7 Z1965 7),(R u100 (R u84 Z2693 84) 100)⟩,⟨⟨Z656,Z3689,Z656,Z656⟩,⟨(R u84 Z1403 84),Z4139,(R u84 Z1403 84),(R u84 Z1403 84)⟩,(R (R Z2167 u108 108) u122 122),Z2840⟩⟩,⟨⟨⟨Z88,(R (R Z3101 u108 108) u122 122),Z88,Z88⟩,⟨Z889,Z3895,Z889,Z889⟩,Z1576,Z2418⟩,⟨⟨(R u1 Z383 1),Z3319,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u70 Z1089 70),Z3973,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u100 Z1838 100),Z2600⟩,⟨⟨Z548,Z3519,Z548,Z548⟩,⟨Z1275,Z4066,Z1275,Z1275⟩,(R u71 Z2002 71),Z2765⟩,⟨⟨(R u7 Z704 7),Z3746,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1452,Z4155,Z1452,Z1452⟩,(R u44 Z2227 44),Z2860⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R Z3181 u58 58) u64 64),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z939,(R Z3919 u107 107),Z939,Z939⟩,Z1640,Z2471⟩,⟨⟨Z427,Z3372,Z427,Z427⟩,⟨(R u7 Z1124 7),(R Z3995 u107 107),(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1880,Z2640⟩,⟨⟨Z586,Z3574,Z586,Z586⟩,⟨(R Z1321 u122 122),Z4084,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z2051,Z2788⟩,⟨⟨(R u32 Z745 32),Z3786,(R u32 Z745 32),(R u32 Z745 32)⟩,(R Z1480 u125 125),Z2299,Z2890⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3242,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u84 Z998 84),Z3935,(R u84 Z998 84),(R u84 Z998 84)⟩,Z1687,(R u121 Z2522 121)⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨Z1163,Z4011,Z1163,Z1163⟩,(R u6 Z1918 6),(R u84 Z2677 84)⟩,⟨⟨Z625,Z3623,Z625,Z625⟩,⟨Z1370,(R Z4123 u107 107),Z1370,Z1370⟩,(R u121 Z2107 121),Z2812⟩,⟨⟨(R u1 Z798 1),Z3830,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1500,Z2334,Z2910⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u121 Z3038 121),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z863,Z3875,Z863,Z863⟩,(R u32 Z1541 32),Z2393⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3298,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R Z1054 u69 69),Z3961,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R Z1768 u36 36),(R Z2567 u58 58)⟩,⟨⟨Z512,Z3481,Z512,Z512⟩,⟨(R u121 Z1249 121),Z4052,(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u7 Z1973 7),Z2736⟩,⟨⟨(R u70 Z670 70),Z3708,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u84 Z1410 84),Z4143,(R u84 Z1410 84),(R u84 Z1410 84)⟩,(R u44 Z2172 44),Z2845⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3106 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z913,Z3901,Z913,Z913⟩,(R Z1582 u96 96),(R Z2433 u107 107)⟩,⟨⟨(R u65 Z396 65),Z3324,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1097 70),Z3977,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R (R u100 Z1847 100) u108 108),Z2607⟩,⟨⟨Z561,Z3545,Z561,Z561⟩,⟨(R Z1293 u58 58),Z4070,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z2011,Z2770⟩,⟨⟨(R u71 Z717 71),Z3757,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨Z1457,(R Z4159 u53 53),Z1457,Z1457⟩,(R u44 Z2235 44),Z2869⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z3206 u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R u84 Z981 84),Z3923,(R u84 Z981 84),(R u84 Z981 84)⟩,(R u1 Z1650 1),(R (R Z2484 u108 108) u110 110)⟩,⟨⟨Z437,Z3378,Z437,Z437⟩,⟨(R u7 Z1130 7),Z3999,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1886,Z2644⟩,⟨⟨Z599,Z3579,Z599,Z599⟩,⟨Z1343,Z4088,Z1343,Z1343⟩,(R u57 Z2067 57),Z2793⟩,⟨⟨(R u32 Z758 32),Z3792,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1484 32),Z2315,Z2896⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3246,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u84 Z1002 84),Z3939,(R u84 Z1002 84),(R u84 Z1002 84)⟩,Z1710,(R u121 Z2529 121)⟩,⟨⟨Z471,Z3425,Z471,Z471⟩,⟨(R u84 Z1190 84),Z4016,(R u84 Z1190 84),(R u84 Z1190 84)⟩,(R u6 Z1924 6),(R u100 Z2681 100)⟩,⟨⟨(R Z632 u69 69),Z3635,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨Z1374,(R (R Z4127 u53 53) u107 107),Z1374,Z1374⟩,(R u44 Z2118 44),Z2823⟩,⟨⟨(R u1 Z806 1),Z3839,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1516,Z2339,(R u57 Z2925 57)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
