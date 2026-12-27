import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1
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
private def s2463063 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 132506722107568) (lf 155653) (lf 155653)) (node (lf 6778298403) (lf 12080021509) (lf 6778298403) (lf 6778298403)) (lf 69823216672815) (lf 104576584816600607743361050)) (node (node (lf 1433735) (lf 1729451534465237056) (lf 1433735) (lf 1433735)) (node (lf 401453) (lf 12080021521) (lf 401453) (lf 401453)) (lf 6778691653) (lf 122610245099679)) (node (node (lf 47832447000599) (lf 3178801) (lf 47832447000599) (lf 47832447000599)) (node (lf 1482805) (lf 16643981366) (lf 1482805) (lf 1482805)) (lf 14027432139) (lf 13208337187768711561254)) (node (node (lf 6241361941) (lf 3342685) (lf 6241361941) (lf 6241361941)) (node (lf 94905178124557991190806554) (lf 138554572243056) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 12544200349672429731860) (lf 8389533797))) (node (node (node (lf 73733) (lf 136904835801273) (lf 73733) (lf 73733)) (node (lf 6912532515) (lf 15435874309) (lf 6912532515) (lf 6912532515)) (lf 35738356260913) (lf 1810525)) (node (node (lf 1543675923) (lf 3547567) (lf 1543675923) (lf 1543675923)) (node (lf 3154468903) (lf 15435874321) (lf 3154468903) (lf 3154468903)) (lf 6912925767) (lf 122060556402896)) (node (node (lf 13745439023113) (lf 3522871) (lf 13745439023113) (lf 13745439023113)) (node (lf 828761849185206420) (lf 119859653066816) (lf 828761849185206420) (lf 828761849185206420)) (lf 7449731143) (lf 7047274597)) (node (node (lf 2080595991) (lf 3506535) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 52232775720983) (lf 69826572574799))) (node (node (node (lf 1630343) (lf 2072701) (lf 1630343) (lf 1630343)) (node (lf 3825508361) (lf 10200743943) (lf 3825508361) (lf 3825508361)) (lf 106115288670369) (lf 139103053766861)) (node (node (lf 14161240211) (lf 3178773) (lf 14161240211) (lf 14161240211)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 12101532535098593296452) (lf 106993846205060452603936802)) (node (node (lf 7969714099905612644488) (lf 3490115) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 31339772813337) (lf 139652204838996) (lf 31339772813337) (lf 31339772813337)) (lf 7583965261) (lf 991337)) (node (node (lf 35736342749209) (lf 3473779) (lf 35736342749209) (lf 35736342749209)) (lf 106115557187757) (lf 999917878962176150) (lf 132507192058063))) (node (node (node (lf 1417373) (lf 140203773386943) (lf 1417373) (lf 1417373)) (node (lf 102815948431523) (lf 15301640199) (lf 102815948431523) (lf 102815948431523)) (lf 13624713411) (lf 69825364418639)) (node (node (lf 99516339626131) (lf 3211553) (lf 99516339626131) (lf 99516339626131)) (node (lf 1466419) (lf 125356405981236) (lf 1466419) (lf 1466419)) (lf 120410416439491) (lf 6778560549)) (node (node (lf 120407060603027) (lf 3375445) (lf 120407060603027) (lf 120407060603027)) (node (lf 66524816023577) (lf 126459138850916) (lf 66524816023577) (lf 66524816023577)) (lf 14430150867) (lf 109412288176132714901618730)) (node (node (lf 6644080675) (lf 3408255) (lf 6644080675) (lf 6644080675)) (lf 9298023808194401697964) (lf 136903762043093) (lf 9372022478413690945710)))) (node (node (node (node (lf 9518817198302440767492) (lf 811091) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 6778429477) (lf 12482723845) (lf 6778429477) (lf 6778429477)) (lf 106115691405471) (lf 121510733439179)) (node (node (lf 1695919) (lf 3219847) (lf 1695919) (lf 1695919)) (node (lf 11879686315) (lf 12482723857) (lf 11879686315) (lf 11879686315)) (lf 125908377182403) (lf 140202699579551)) (node (node (lf 84022336846697872777953286) (lf 3309873) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (node (lf 11363464596172608782372) (lf 116560715481146) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 14832771277) (lf 131407277777095)) (node (node (lf 14832345243) (lf 3514795) (lf 14832345243) (lf 14832345243)) (node (lf 103916399648939) (lf 139654889193596) (lf 103916399648939) (lf 103916399648939)) (lf 121510330785989) (lf 8389435469))) (node (node (node (lf 1122437) (lf 136904768684216) (lf 1122437) (lf 1122437)) (node (lf 56628540137507) (lf 16107044869) (lf 56628540137507) (lf 56628540137507)) (lf 4362592289) (lf 68725718605901)) (node (node (lf 1812127763) (lf 3244301) (lf 1812127763) (lf 1812127763)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 118211393151171) (lf 122060287901856)) (node (node (lf 84626873552489231146975240) (lf 3506491) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 31339772698647) (lf 131954281152576) (lf 31339772698647) (lf 31339772698647)) (lf 14027448519) (lf 7584161895)) (node (node (lf 10805829787) (lf 3244397) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 47834326425623) (lf 61030076833839))) (node (node (node (lf 368657) (lf 8389369917) (lf 368657) (lf 368657)) (node (lf 10920940896786848202760) (lf 442375) (lf 10920940896786848202760) (lf 10920940896786848202760)) (lf 869299194305052832) (lf 14832803997)) (node (node (lf 46730922074131) (lf 3211543) (lf 46730922074131) (lf 46730922074131)) (node (lf 4362477615) (lf 126454038577176) (lf 4362477615) (lf 4362477615)) (lf 12101532535098593280008) (lf 15369789603)) (node (node (lf 7969822190145161560200) (lf 3457353) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 66524816023607) (lf 128657222615126) (lf 66524816023607) (lf 66524816023607)) (lf 16174948557) (lf 136905372803301)) (node (node (lf 106113677910169) (lf 3375481) (lf 106113677910169) (lf 106113677910169)) (lf 103916399665309) (lf 1777753) (lf 140203773485287))) (node (node (node (lf 253969) (lf 140203706269886) (lf 253969) (lf 253969)) (node (lf 129204361715875) (lf 15704342535) (lf 129204361715875) (lf 129204361715875)) (lf 14161600707) (lf 12913288357382309134366)) (node (node (lf 117108525703317) (lf 3391779) (lf 117108525703317) (lf 117108525703317)) (node (lf 3557187603) (lf 136351522422836) (lf 3557187603) (lf 3557187603)) (lf 981897982156300482) (lf 125909316706469)) (node (node (lf 120409073901723) (lf 3490133) (lf 120409073901723) (lf 120409073901723)) (node (lf 136901614280857) (lf 138553766936676) (lf 136901614280857) (lf 136901614280857)) (lf 14698602707) (lf 130857656139978)) (node (node (lf 6644129827) (lf 3211649) (lf 6644129827) (lf 6644129827)) (lf 9298023808193998979228) (lf 136903762043033) (lf 7584210993)))) (node (node (node (node (lf 1204359) (lf 1859795) (lf 1204359) (lf 1204359)) (node (lf 125906229436579) (lf 14227767301) (lf 125906229436579) (lf 125906229436579)) (lf 140200551866543) (lf 122610245066907)) (node (node (lf 270353) (lf 3285391) (lf 270353) (lf 270353)) (node (lf 12685025453) (lf 14227767313) (lf 12685025453) (lf 12685025453)) (lf 1026937276495052932) (lf 14967087265)) (node (node (lf 118207768879251) (lf 3473717) (lf 118207768879251) (lf 118207768879251)) (node (lf 11363464596172608667668) (lf 126456320278586) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 5436465227) (lf 1071984270166999238)) (node (node (lf 12684861589) (lf 3424613) (lf 12684861589) (lf 12684861589)) (lf 105015911276699) (lf 121510330671253) (lf 1957999))) (node (node (node (lf 1105927) (lf 8389615707) (lf 1105927) (lf 1105927)) (node (lf 1035923583015338118) (lf 16912449541) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 106115691421881) (lf 12839492372788972978204)) (node (node (lf 82814444134824463330082835) (lf 3162383) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 11879702695) (lf 16912449553) (lf 11879702695) (lf 11879702695)) (lf 963883583311200390) (lf 7181475939)) (node (node (lf 84628054252200188107194376) (lf 3162431) (lf 84628054252200188107194376) (lf 84628054252200188107194376)) (node (lf 11437260579666835947558) (lf 117661971955796) (lf 11437260579666835947558) (lf 11437260579666835947558)) (lf 14966972619) (lf 66528037642341)) (node (node (lf 10671579287) (lf 3244399) (lf 10671579287) (lf 10671579287)) (lf 35738221977645) (lf 12617969311018801217558) (lf 69826438291503))) (node (node (node (lf 630813) (lf 16980345020) (lf 630813) (lf 630813)) (node (lf 58827831877675) (lf 12885426183) (lf 58827831877675) (lf 58827831877675)) (lf 4765294659) (lf 139103053717661)) (node (node (lf 46731190542357) (lf 3473689) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645491191824) (lf 138548666662936) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 58829979607107) (lf 15772442819)) (node (node (lf 50031738740763) (lf 3244363) (lf 50031738740763) (lf 50031738740763)) (node (lf 4362543157) (lf 139652339056726) (lf 4362543157) (lf 4362543157)) (lf 6107603027) (lf 136355549880548)) (node (node (lf 10805813401) (lf 3473785) (lf 10805813401) (lf 10805813401)) (lf 106115557138605) (lf 8120901719) (lf 140203773485231))) (node (node (node (lf 385031) (lf 8523849793) (lf 385031) (lf 385031)) (node (lf 1053937981860438178) (lf 16643981319) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 8338874188302428700867) (lf 14967070879)) (node (node (lf 7822122132367603810436) (lf 3506473) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 3959840803) (lf 12885426230) (lf 3959840803) (lf 3959840803)) (lf 5436448843) (lf 1044961022799544484)) (node (node (lf 981886983818403986) (lf 3424599) (lf 981886983818403986) (lf 981886983818403986)) (node (lf 136351858458776) (lf 136354877866086) (lf 136351858458776) (lf 136351858458776)) (lf 14698569875) (lf 1071985919098699946)) (node (node (lf 12013838499) (lf 1089543) (lf 12013838499) (lf 12013838499)) (lf 35738356211759) (lf 16711884953) (lf 132507192074417)))) (node (node (node (node (lf 1597587) (lf 2039929) (lf 1597587) (lf 1597587)) (node (lf 1026919682161262724) (lf 14630469637) (lf 1026919682161262724) (lf 1026919682161262724)) (lf 1144019871287689374) (lf 999920078253867162)) (node (node (lf 1319057) (lf 3416479) (lf 1319057) (lf 1319057)) (node (lf 3288719403) (lf 14630469649) (lf 3288719403) (lf 3288719403)) (lf 5839052867) (lf 14832836817)) (node (node (lf 963853893275631750) (lf 3408183) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 103916265447573) (lf 138550948364346) (lf 103916265447573) (lf 103916265447573)) (lf 5302214727) (lf 1071983720075411622)) (node (node (lf 1302559) (lf 3359079) (lf 1302559) (lf 1302559)) (lf 855787295844221082) (lf 990909030104334484) (lf 62129856929839))) (node (node (node (lf 581639) (lf 8523833403) (lf 581639) (lf 581639)) (node (lf 2617548809) (lf 139271) (lf 2617548809) (lf 2617548809)) (lf 106115691323553) (lf 14832853149)) (node (node (lf 14161191059) (lf 3293455) (lf 14161191059) (lf 14161191059)) (node (lf 12819226795) (lf 98966247473176) (lf 12819226795) (lf 12819226795)) (lf 5973270597) (lf 6913024067)) (node (node (lf 101715631349909) (lf 3408193) (lf 101715631349909) (lf 101715631349909)) (node (lf 11437260579116744491030) (lf 128657088397396) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 16040845519) (lf 860261)) (node (node (lf 14966579351) (lf 3482023) (lf 14966579351) (lf 14966579351)) (lf 68723570810925) (lf 119311441649815) (lf 140203907735787))) (node (node (node (lf 1679505) (lf 8523735135) (lf 1679505) (lf 1679505)) (node (lf 10994736874783114616866) (lf 14362001415) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 5570650179) (lf 69825364451415)) (node (node (lf 83418980732527781374738436) (lf 3195163) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 132504104607917) (lf 105565196386356) (lf 132504104607917) (lf 132504104607917)) (lf 129206509478091) (lf 6778806309)) (node (node (lf 87421711769747) (lf 3178833) (lf 87421711769747) (lf 87421711769747)) (node (lf 8120639541) (lf 131956025983066) (lf 8120639541) (lf 8120639541)) (lf 5839151171) (lf 7181459531)) (node (node (lf 1335331) (lf 3219847) (lf 1335331) (lf 1335331)) (lf 139101174472861) (lf 5973385241) (lf 9372026984762366017710))) (node (node (node (lf 1302673) (lf 8389599345) (lf 1302673) (lf 1302673)) (node (lf 3020251173) (lf 17046683655) (lf 3020251173) (lf 3020251173)) (lf 46734412128323) (lf 17114587343)) (node (node (lf 30238247673875) (lf 3244331) (lf 30238247673875) (lf 30238247673875)) (node (lf 12148170899) (lf 15301640246) (lf 12148170899) (lf 12148170899)) (lf 663629) (lf 61029808365607)) (node (node (lf 1946378261) (lf 3359067) (lf 1946378261) (lf 1946378261)) (node (lf 94902964506261946789871642) (lf 136355146301546) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (lf 48933972369429) (lf 7181475917)) (node (node (lf 12013887651) (lf 1089553) (lf 12013887651) (lf 12013887651)) (lf 34638576148511) (lf 52232909905947) (lf 132507124957360))))) (node (node (node (node (node (lf 286725) (lf 1007715) (lf 286725) (lf 286725)) (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (lf 69823216672799) (lf 122610379350227)) (node (node (lf 1695879) (lf 3162371) (lf 1695879) (lf 1695879)) (node (lf 4094009381) (lf 12080783412) (lf 4094009381) (lf 4094009381)) (lf 55531042086981) (lf 140202699612367)) (node (node (lf 30238650327059) (lf 3211569) (lf 30238650327059) (lf 30238650327059)) (node (lf 31339638579221) (lf 16912449590) (lf 31339638579221) (lf 31339638579221)) (lf 13758980293) (lf 13208364209916567142438)) (node (node (lf 10805813403) (lf 3277151) (lf 10805813403) (lf 10805813403)) (node (lf 105016045559987) (lf 139654083887216) (lf 105016045559987) (lf 105016045559987)) (lf 12544182333624451366932) (lf 7584129101))) (node (node (node (lf 172037) (lf 16712007896) (lf 172037) (lf 172037)) (node (lf 3691372583) (lf 15436128358) (lf 3691372583) (lf 3691372583)) (lf 35738356260897) (lf 51133398294605)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (node (lf 4228243499) (lf 15436226662) (lf 4228243499) (lf 4228243499)) (lf 56630687883331) (lf 999920078052524192)) (node (node (lf 31338296188951) (lf 3359035) (lf 31338296188951) (lf 31338296188951)) (node (lf 846776247694688404) (lf 125357211287616) (lf 846776247694688404) (lf 846776247694688404)) (lf 7449862223) (lf 7047274597)) (node (node (lf 6375596059) (lf 3539303) (lf 6375596059) (lf 6375596059)) (lf 35738222026805) (lf 48934106488855) (lf 69826572574767))) (node (node (node (lf 204809) (lf 1024123) (lf 204809) (lf 204809)) (node (lf 10920724719606016802824) (lf 10201653272) (lf 10920724719606016802824) (lf 10920724719606016802824)) (lf 7121298999747529801888) (lf 139103053766813)) (node (node (lf 7748434236364146507923) (lf 3227925) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 12101532530699875680264) (lf 15504023779)) (node (node (lf 7969822190145161576596) (lf 3227975) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 66524279136309) (lf 119861129461846) (lf 66524279136309) (lf 66524279136309)) (lf 12396716465226540220432) (lf 132506789404901)) (node (node (lf 35736342732825) (lf 3506547) (lf 35736342732825) (lf 35736342732825)) (lf 106115557187741) (lf 972895731106496662) (lf 132507192058031))) (node (node (node (lf 1679517) (lf 17114710238) (lf 1679517) (lf 1679517)) (node (lf 129204227498147) (lf 15301927012) (lf 129204227498147) (lf 129204227498147)) (lf 14161584323) (lf 69825364418591)) (node (node (lf 117108525670547) (lf 3244321) (lf 117108525670547) (lf 117108525670547)) (node (lf 3691421747) (lf 126455917625396) (lf 3691421747) (lf 3691421747)) (lf 129206509461699) (lf 13134550210374361710628)) (node (node (lf 120409073885339) (lf 3391829) (lf 120409073885339) (lf 120409073885339)) (node (lf 8120639513) (lf 128658162139236) (lf 8120639513) (lf 8120639513)) (lf 14698586323) (lf 131407411962027)) (node (node (lf 2886000675) (lf 3441023) (lf 2886000675) (lf 2886000675)) (lf 9298023808194401697948) (lf 119311441764505) (lf 1974385)))) (node (node (node (node (lf 1204357) (lf 811059) (lf 1204357) (lf 1204357)) (node (lf 55528894341157) (lf 12483338298) (lf 55528894341157) (lf 55528894341157)) (lf 140200686117051) (lf 121510733439131)) (node (node (lf 927837191354318982) (lf 3227907) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 11611234469) (lf 12483436602) (lf 11611234469) (lf 11611234469)) (lf 125908377247941) (lf 9371950412022486253726)) (node (node (lf 84023517438318590189256710) (lf 3375413) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 11363464596172608782356) (lf 117660227125306) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 14832738501) (lf 131407277777063)) (node (node (lf 10805813397) (lf 3342691) (lf 10805813397) (lf 10805813397)) (lf 103916399648923) (lf 121510599237829) (lf 8389435437))) (node (node (node (lf 1220741) (lf 136904768684216) (lf 1220741) (lf 1220741)) (node (lf 56628540203047) (lf 16107217008) (lf 56628540203047) (lf 56628540203047)) (lf 35738221944865) (lf 68725718605853)) (node (node (lf 3422740499) (lf 3260685) (lf 3422740499) (lf 3422740499)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 127007486173379) (lf 120960776274080)) (node (node (lf 84628054252200188107210772) (lf 3522875) (lf 84628054252200188107210772) (lf 84628054252200188107210772)) (node (lf 34638307680279) (lf 136352327729216) (lf 34638307680279) (lf 34638307680279)) (lf 14966989007) (lf 8121032807)) (node (node (lf 10805829783) (lf 3309933) (lf 10805829783) (lf 10805829783)) (lf 68723570860085) (lf 52232641372183) (lf 69826438324303))) (node (node (node (lf 630801) (lf 2072796) (lf 630801) (lf 630801)) (node (lf 10920940896786848186376) (lf 1105974) (lf 10920940896786848186376) (lf 10920940896786848186376)) (lf 869299194036617376) (lf 16980353229)) (node (node (lf 29139004465171) (lf 3277079) (lf 29139004465171) (lf 29139004465171)) (node (lf 7583703087) (lf 128653061865496) (lf 7583703087) (lf 7583703087)) (lf 1663051) (lf 15772475619)) (node (node (lf 1269787) (lf 3490121) (lf 1269787) (lf 1269787)) (node (lf 3825655833) (lf 131955757547606) (lf 3825655833) (lf 3825655833)) (lf 1080978823360118928) (lf 131957033582820)) (node (node (lf 10805829785) (lf 3408249) (lf 10805829785) (lf 10805829785)) (lf 139100906021045) (lf 5973401685) (lf 131407411994831))) (node (node (node (lf 385041) (lf 140203706269886) (lf 385041) (lf 385041)) (node (lf 129205167055019) (lf 15704580202) (lf 129205167055019) (lf 129205167055019)) (lf 15235342531) (lf 14967070935)) (node (node (lf 117110136316053) (lf 3375401) (lf 117110136316053) (lf 117110136316053)) (node (lf 3959873587) (lf 138550545711156) (lf 3959873587) (lf 3959873587)) (lf 1053955576194228418) (lf 128108474179749)) (node (node (lf 120409073868947) (lf 3539285) (lf 120409073868947) (lf 120409073868947)) (node (lf 136902151184537) (lf 139653278580836) (lf 136902151184537) (lf 136902151184537)) (lf 14430134467) (lf 130857656139946)) (node (node (lf 87650737709102135901454371) (lf 3244417) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1564735) (lf 16711885013) (lf 7584211025)))) (node (node (node (node (lf 1335431) (lf 1859763) (lf 1335431) (lf 1335431)) (node (lf 125906229502117) (lf 14228168788) (lf 125906229502117) (lf 125906229502117)) (lf 140200551866527) (lf 122610245001371)) (node (node (lf 401425) (lf 3293443) (lf 401425) (lf 401425)) (node (lf 12684992677) (lf 14228267092) (lf 12684992677) (lf 12684992677)) (lf 8412670172895966150788) (lf 14967054545)) (node (node (lf 118208171548823) (lf 3506485) (lf 118208171548823) (lf 118208171548823)) (node (lf 103916265447603) (lf 128655343566906) (lf 103916265447603) (lf 103916265447603)) (lf 5436465223) (lf 1071984270166999206)) (node (node (lf 14832345237) (lf 3457381) (lf 14832345237) (lf 14832345237)) (lf 105015911211163) (lf 990910679573217476) (lf 62129856929895))) (node (node (node (lf 73735) (lf 8389615675) (lf 73735) (lf 73735)) (node (lf 126455045701766) (lf 16912523388) (lf 126455045701766) (lf 126455045701766)) (lf 106115691421873) (lf 14832853205)) (node (node (lf 10134659219) (lf 3211535) (lf 10134659219) (lf 10134659219)) (node (lf 12819243183) (lf 16912621692) (lf 12819243183) (lf 12819243183)) (lf 1035941177349128326) (lf 6778806339)) (node (node (lf 101715094462613) (lf 3244351) (lf 101715094462613) (lf 101715094462613)) (node (lf 11437260579666835947542) (lf 119860995244116) (lf 11437260579666835947542) (lf 11437260579666835947542)) (lf 16040714443) (lf 7584161893)) (node (node (lf 12819095707) (lf 3285391) (lf 12819095707) (lf 12819095707)) (lf 35738221977629) (lf 12617996333166656798742) (lf 110620845065368920025317422))) (node (node (node (lf 9887797121271134814212) (lf 16980345020) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 58827831894059) (lf 12886007872) (lf 58827831894059) (lf 58827831894059)) (lf 5033730115) (lf 9298154428528259072156)) (node (node (lf 46732801155093) (lf 3490073) (lf 46732801155093) (lf 46732801155093)) (node (lf 106114751783085) (lf 139648178307096) (lf 106114751783085) (lf 106114751783085)) (lf 12175328513094859710530) (lf 15772442787)) (node (node (lf 50031738707987) (lf 3342667) (lf 50031738707987) (lf 50031738707987)) (node (lf 35737953542169) (lf 125358956118106) (lf 35737953542169) (lf 35737953542169)) (lf 5704933443) (lf 1925227)) (node (node (lf 12953329821) (lf 3506553) (lf 12953329821) (lf 12953329821)) (lf 106115557138589) (lf 5973401625) (lf 140203773452495))) (node (node (node (lf 385055) (lf 8523817073) (lf 385055) (lf 385055)) (node (lf 1053944579064422562) (lf 16644104312) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 1613893) (lf 14967038159)) (node (node (lf 7822230220957683957892) (lf 3522857) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 3959840787) (lf 14227767350) (lf 3959840787) (lf 3959840787)) (lf 630859) (lf 125909249589412)) (node (node (lf 981886983952621714) (lf 3473751) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 136352328261784) (lf 138553901154406) (lf 136352328261784) (lf 136352328261784)) (lf 8043744303020015894674) (lf 7584178277)) (node (node (lf 15235063971) (lf 1106053) (lf 15235063971) (lf 15235063971)) (lf 35738356211743) (lf 1117012018962530456) (lf 132507191877809)))) (node (node (node (node (lf 1597603) (lf 8121032761) (lf 1597603) (lf 1597603)) (node (lf 1026919682631049348) (lf 14630821978) (lf 1026919682631049348) (lf 1026919682631049348)) (lf 1144019871287591070) (lf 999920078253801626)) (node (node (lf 1450129) (lf 3449251) (lf 1450129) (lf 1450129)) (node (lf 3288719399) (lf 14630920282) (lf 3288719399) (lf 3288719399)) (lf 6912794691) (lf 14832836769)) (node (node (lf 963857191877664902) (lf 3424567) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 101716973625493) (lf 139650460008506) (lf 101716973625493) (lf 101716973625493)) (lf 6375989323) (lf 1908841)) (node (node (lf 2214846491) (lf 3408231) (lf 2214846491) (lf 2214846491)) (lf 855787295844155546) (lf 990910679573102740) (lf 69826572574823))) (node (node (node (lf 1122439) (lf 8255266907) (lf 1122439) (lf 1122439)) (node (lf 7046750245) (lf 1187847) (lf 7046750245) (lf 7046750245)) (lf 106115557171377) (lf 121510733455565)) (node (node (lf 10403111059) (lf 3326223) (lf 10403111059) (lf 10403111059)) (node (lf 16040452267) (lf 10200989720) (lf 16040452267) (lf 16040452267)) (lf 4765294601) (lf 6913024035)) (node (node (lf 119307817394325) (lf 3440961) (lf 119307817394325) (lf 119307817394325)) (node (lf 1515577) (lf 131955623329876) (lf 1515577) (lf 1515577)) (lf 8781650092566125297862) (lf 8121098345)) (node (node (lf 14966841503) (lf 3359091) (lf 14966841503) (lf 14966841503)) (lf 68723570810909) (lf 122609976631495) (lf 132507192090831))) (node (node (node (lf 1286277) (lf 8523735103) (lf 1286277) (lf 1286277)) (node (lf 96218878664867) (lf 14362402902) (lf 96218878664867) (lf 96218878664867)) (lf 6644392003) (lf 52232909938719)) (node (node (lf 83418980840616371454885892) (lf 3244315) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 864788446912544912) (lf 116560312827956) (lf 864788446912544912) (lf 864788446912544912)) (lf 120410282221763) (lf 55531981545509)) (node (node (lf 102815008792731) (lf 3211601) (lf 102815008792731) (lf 102815008792731)) (node (lf 66524279119897) (lf 136354072559706) (lf 66524279119897) (lf 66524279119897)) (lf 5839151123) (lf 7181459499)) (node (node (lf 2617548835) (lf 3416479) (lf 2617548835) (lf 2617548835)) (lf 139100905971885) (lf 66526426865689) (lf 8855513644349823500462))) (node (node (node (lf 1433745) (lf 8389599297) (lf 1433745) (lf 1433745)) (node (lf 368683) (lf 17046757502) (lf 368683) (lf 368683)) (lf 55531042021443) (lf 17114587295)) (node (node (lf 47830433718291) (lf 3309867) (lf 47830433718291) (lf 47830433718291)) (node (lf 12550824099) (lf 15435874358) (lf 12550824099) (lf 12550824099)) (lf 6241755205) (lf 56631493189671)) (node (node (lf 2214830101) (lf 3391835) (lf 2214830101) (lf 2214830101)) (node (lf 94905178124558541550665770) (lf 138554169589866) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 46734814781461) (lf 7181475885)) (node (node (lf 8338730055520019054755) (lf 1187973) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 69823216705591) (lf 104576584825608357357961290) (lf 1085498367650955440))))) (node (node (node (node (node (lf 548869) (lf 1007699) (lf 548869) (lf 548869)) (node (lf 3557138469) (lf 442373) (lf 3557138469) (lf 3557138469)) (lf 96114251527134608856825886) (lf 122610379350219)) (node (node (lf 1433759) (lf 3187075) (lf 1433759) (lf 1433759)) (node (lf 368677) (lf 442385) (lf 368677) (lf 368677)) (lf 117111747289283) (lf 140202699612319)) (node (node (lf 47832446984211) (lf 3244337) (lf 47832446984211) (lf 47832446984211)) (node (lf 29140480991253) (lf 17046683702) (lf 29140480991253) (lf 29140480991253)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 10537361557) (lf 3318163) (lf 10537361557) (lf 10537361557)) (node (lf 105016045559979) (lf 138555109113976) (lf 105016045559979) (lf 105016045559979)) (lf 12544200348022960848916) (lf 7584129069))) (node (node (node (lf 303109) (lf 16712007864) (lf 303109) (lf 303109)) (node (lf 6912598055) (lf 15704342533) (lf 6912598055) (lf 6912598055)) (lf 4362592317) (lf 68725718605909)) (node (node (lf 3422724115) (lf 3178765) (lf 3422724115) (lf 3422724115)) (node (lf 7449468971) (lf 15704342545) (lf 7449468971) (lf 7449468971)) (lf 56630687948871) (lf 122060556402848)) (node (node (lf 48930482233367) (lf 3391803) (lf 48930482233367) (lf 48930482233367)) (node (lf 846777897163456660) (lf 126456722931776) (lf 846777897163456660) (lf 846777897163456660)) (lf 100949364644900102929465414) (lf 66528037642343)) (node (node (lf 4228112407) (lf 3457387) (lf 4228112407) (lf 4228112407)) (lf 68723839311931) (lf 52232641470535) (lf 69826438324327))) (node (node (node (lf 79174032212100) (lf 1024093) (lf 79174032212100) (lf 79174032212100)) (node (lf 10920940896786848202788) (lf 12080021511) (lf 10920940896786848202788) (lf 10920940896786848202788)) (lf 869299194305118384) (lf 14832804045)) (node (node (lf 1220629) (lf 3277077) (lf 1220629) (lf 1220629)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 12101532535097922191368) (lf 15772459235)) (node (node (lf 7969822186296669536392) (lf 3375433) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 4362543159) (lf 125358687682646) (lf 4362543159) (lf 4362543159)) (lf 132505178595533) (lf 136904835916005)) (node (node (lf 10625473221738958618640) (lf 3539315) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 139101174472891) (lf 999917878962077846) (lf 140203907735759))) (node (node (node (lf 1679533) (lf 17114710206) (lf 1679533) (lf 1679533)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 15235326147) (lf 12913148743045081579550)) (node (node (lf 117110136283283) (lf 3277089) (lf 117110136283283) (lf 117110136283283)) (node (lf 3959857203) (lf 128654940913716) (lf 3959857203) (lf 3959857203)) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 102815008776339) (lf 3424597) (lf 102815008776339) (lf 102815008776339)) (node (lf 106115288703129) (lf 131956697071716) (lf 106115288703129) (lf 106115288703129)) (lf 14295916739) (lf 131407411765419)) (node (node (lf 3422871587) (lf 3473791) (lf 3422871587) (lf 3422871587)) (lf 9298023808194401632412) (lf 16711885015) (lf 925807)))) (node (node (node (node (lf 1335429) (lf 679987) (lf 1335429) (lf 1335429)) (node (lf 99517413499043) (lf 12885426181) (lf 99517413499043) (lf 99517413499043)) (lf 140200686117039) (lf 121510733373595)) (node (node (lf 1187857) (lf 3252619) (lf 1187857) (lf 1187857)) (node (lf 12684992683) (lf 12885426193) (lf 12684992683) (lf 12684992683)) (lf 954875284410613892) (lf 14967087321)) (node (node (lf 84023517546408279781031942) (lf 3391797) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (node (lf 11363446580124630417428) (lf 119859250413626) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 990906280989769924) (lf 128108608413863)) (node (node (lf 12684894365) (lf 3375461) (lf 12684894365) (lf 12684894365)) (lf 103916399583387) (lf 121510599237781) (lf 13429734147099646853164))) (node (node (node (lf 1351813) (lf 8523849851) (lf 1351813) (lf 1351813)) (node (lf 127005338427555) (lf 16643981317) (lf 127005338427555) (lf 127005338427555)) (lf 4362477601) (lf 68725718556749)) (node (node (lf 3422773267) (lf 3293453) (lf 3422773267) (lf 3422773267)) (node (lf 91277957943850287122169894) (lf 16643981329) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 127008023044291) (lf 1859683)) (node (node (lf 84628054252196339615170568) (lf 3178813) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 30239992635415) (lf 138551351017536) (lf 30239992635415) (lf 30239992635415)) (lf 16040730831) (lf 8121032807)) (node (node (lf 12819112095) (lf 3342701) (lf 12819112095) (lf 12819112095)) (lf 68723570860077) (lf 12617996333166656897094) (lf 69826438324271))) (node (node (node (lf 237573) (lf 2072764) (lf 237573) (lf 237573)) (node (lf 1400875) (lf 12482723847) (lf 1400875) (lf 1400875)) (lf 869298094524989600) (lf 16980353181)) (node (node (lf 46732801122323) (lf 3375385) (lf 46732801122323) (lf 46732801122323)) (node (lf 4362477613) (lf 131951596797976) (lf 4362477613) (lf 4362477613)) (lf 58829979623499) (lf 15504007363)) (node (node (lf 32437673631771) (lf 3539273) (lf 32437673631771) (lf 32437673631771)) (node (lf 8120639543) (lf 136353804124246) (lf 8120639543) (lf 8120639543)) (lf 1728595) (lf 136355080093924)) (node (node (lf 12953329823) (lf 3424633) (lf 12953329823) (lf 12953329823)) (lf 139100906021037) (lf 66526426882133) (lf 131407411994799))) (node (node (node (lf 647185) (lf 8523849849) (lf 647185) (lf 647185)) (node (lf 129205167022243) (lf 16107044871) (lf 129205167022243) (lf 129205167022243)) (lf 14161633475) (lf 14967070927)) (node (node (lf 117110136348821) (lf 3408169) (lf 117110136348821) (lf 117110136348821)) (node (lf 3691405347) (lf 139650057355316) (lf 3691405347) (lf 3691405347)) (lf 1053962173398212802) (lf 127558718603460)) (node (node (lf 837756402579759250) (lf 3359063) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 105565532881048) (lf 128658296356966) (lf 105565532881048) (lf 105565532881048)) (lf 14430134419) (lf 130857655943338)) (node (node (lf 11208532131) (lf 57349) (lf 11208532131) (lf 11208532131)) (lf 35738356244535) (lf 14564368537) (lf 925745)))) (node (node (node (node (lf 1597575) (lf 1728691) (lf 1597575) (lf 1597575)) (node (lf 810742502000967812) (lf 14362001413) (lf 810742502000967812) (lf 810742502000967812)) (lf 864796144299262110) (lf 120410684874907)) (node (node (lf 663569) (lf 3326211) (lf 663569) (lf 663569)) (node (lf 846773498580123812) (lf 14362001425) (lf 846773498580123812) (lf 846773498580123812)) (lf 1026937276964839556) (lf 14967054497)) (node (node (lf 118208171532435) (lf 3522869) (lf 118208171532435) (lf 118208171532435)) (node (lf 101716973740197) (lf 131953878499386) (lf 101716973740197) (lf 101716973740197)) (lf 6376005711) (lf 1044962122311188646)) (node (node (lf 14832607389) (lf 3506533) (lf 14832607389) (lf 14832607389)) (lf 102816351084699) (lf 990910679573217428) (lf 69826572574827))) (node (node (node (lf 188423) (lf 8523833451) (lf 188423) (lf 188423)) (node (lf 126455515504774) (lf 17046683653) (lf 126455515504774) (lf 126455515504774)) (lf 106115691389105) (lf 14832853197)) (node (node (lf 10403094675) (lf 3244303) (lf 10403094675) (lf 10403094675)) (node (lf 16040468655) (lf 17046683665) (lf 16040468655) (lf 16040468655)) (lf 1035945575395639430) (lf 6778806307)) (node (node (lf 101715631349911) (lf 3277119) (lf 101715631349911) (lf 101715631349911)) (node (lf 11437233557518980268054) (lf 125358553464916) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 14966972615) (lf 8121032805)) (node (node (lf 14966579355) (lf 3309935) (lf 14966579355) (lf 14966579355)) (lf 68723839311925) (lf 12617996332616565440534) (lf 110621361578709332567638062))) (node (node (node (lf 1286289) (lf 16980345020) (lf 1286289) (lf 1286289)) (node (lf 58827831861283) (lf 14227767303) (lf 58827831861283) (lf 58827831861283)) (lf 5570601027) (lf 1826911)) (node (node (lf 46732801187861) (lf 3522841) (lf 46732801187861) (lf 46732801187861)) (node (lf 132503030849709) (lf 12080037940) (lf 132503030849709) (lf 132503030849709)) (lf 113813212455107) (lf 1876069)) (node (node (lf 10404224882845128286226) (lf 3359055) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 66524816023605) (lf 126458467762266) (lf 66524816023605) (lf 66524816023605)) (lf 5704933395) (lf 7449960523)) (node (node (lf 12953329817) (lf 3539321) (lf 12953329817) (lf 12953329817)) (lf 139101174472885) (lf 66526426882073) (lf 140203773452463))) (node (node (node (lf 647199) (lf 8523817025) (lf 647199) (lf 647199)) (node (lf 1417261) (lf 16912449543) (lf 1417261) (lf 1417261)) (lf 5704818755) (lf 17114587351)) (node (node (lf 7822230220957885309060) (lf 3162411) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 12550840499) (lf 14362001462) (lf 12550840499) (lf 12550840499)) (lf 5436448837) (lf 127558718357668)) (node (node (lf 1286173) (lf 3490135) (lf 1286173) (lf 1286173)) (node (lf 1531963) (lf 139653412798566) (lf 1531963) (lf 1531963)) (lf 1744981) (lf 8389533803)) (node (node (lf 11476983971) (lf 139269) (lf 11476983971) (lf 11476983971)) (lf 69823350956087) (lf 1794139) (lf 132506789224625)))) (node (node (node (node (lf 873787397950718084) (lf 8120901689) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 1368103) (lf 15301640197) (lf 1368103) (lf 1368103)) (lf 1144019321196232862) (lf 990912328639266970)) (node (node (lf 1712273) (lf 3482023) (lf 1712273) (lf 1712273)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 5839118407) (lf 14832771233)) (node (node (lf 963857191810515078) (lf 3473719) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 846777897163571364) (lf 116561118134336) (lf 846777897163571364) (lf 846777897163571364)) (lf 7449731147) (lf 62129454243941)) (node (node (lf 2214846487) (lf 3424615) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 1761367) (lf 62129856897103))) (node (node (node (lf 1237127) (lf 8255266875) (lf 1237127) (lf 1237127)) (node (lf 7046832167) (lf 1105937) (lf 7046832167) (lf 7046832167)) (lf 106115557171361) (lf 139103053766869)) (node (node (lf 12013723795) (lf 3391763) (lf 12013723795) (lf 12013723795)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 5973270537) (lf 7181459523)) (node (node (lf 119309428007061) (lf 3522881) (lf 119309428007061) (lf 119309428007061)) (node (lf 35737953558581) (lf 136353669906516) (lf 35737953558581) (lf 35737953558581)) (lf 1712209) (lf 8121098345)) (node (node (lf 8191210140627843104918) (lf 3391859) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 95509714830349899919622172) (lf 122609976533143) (lf 132507192090799))) (node (node (node (lf 1417349) (lf 8523604031) (lf 1417349) (lf 1417349)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 97322144410151951708749891) (lf 69825364451407)) (node (node (lf 99516071190675) (lf 3277083) (lf 99516071190675) (lf 99516071190675)) (node (lf 1080961229026328720) (lf 117659824472116) (lf 1080961229026328720) (lf 1080961229026328720)) (lf 129206375243971) (lf 7047258149)) (node (node (lf 120407194837147) (lf 3244369) (lf 120407194837147) (lf 120407194837147)) (node (lf 4362543129) (lf 138553095848026) (lf 4362543129) (lf 4362543129)) (lf 6107586627) (lf 7181262891)) (node (node (lf 2885984291) (lf 3359103) (lf 2885984291) (lf 2885984291)) (lf 139100905971869) (lf 8120901657) (lf 9372026984762365821102))) (node (node (node (lf 1695889) (lf 8389533761) (lf 1695889) (lf 1695889)) (node (lf 3288703013) (lf 10200743953) (lf 3288703013) (lf 3288703013)) (lf 5704884293) (lf 122610245099727)) (node (node (lf 30238650343447) (lf 3359023) (lf 30238650343447) (lf 30238650343447)) (node (lf 12550824083) (lf 15704342582) (lf 12550824083) (lf 12550824083)) (lf 630853) (lf 13208364209916567371846)) (node (node (lf 6241394717) (lf 3440987) (lf 6241394717) (lf 6241394717)) (node (lf 94905178124558541550665754) (lf 139653681234026) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 51133264076821) (lf 8389484621)) (node (node (lf 1351717) (lf 10200743941) (lf 1351717) (lf 1351717)) (lf 69823216705583) (lf 104576584825608357357961242) (lf 132507124760752))))) (node (node (node (node (node (lf 286739) (lf 1007667) (lf 286739) (lf 286739)) (node (lf 6778363941) (lf 1089590) (lf 6778363941) (lf 6778363941)) (lf 106115691405487) (lf 122610379350171)) (node (node (lf 1695903) (lf 3195139) (lf 1695903) (lf 1695903)) (node (lf 499757) (lf 1187894) (lf 499757) (lf 499757)) (lf 125907840311491) (lf 140202699579599)) (node (node (lf 47832447049751) (lf 3260721) (lf 47832447049751) (lf 47832447049751)) (node (lf 93089501971846011145191444) (lf 105565599039546) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 14027432133) (lf 128108608643271)) (node (node (lf 12684861595) (lf 3342687) (lf 12684861595) (lf 12684861595)) (node (lf 105016045559963) (lf 139654620758136) (lf 105016045559963) (lf 105016045559963)) (lf 12544200349672429617172) (lf 8389533741))) (node (node (node (lf 565253) (lf 16711876792) (lf 565253) (lf 565253)) (node (lf 6912663591) (lf 15704563818) (lf 6912663591) (lf 6912663591)) (lf 35738356162593) (lf 51133398294557)) (node (node (lf 5570207763) (lf 3195149) (lf 5570207763) (lf 5570207763)) (node (lf 4228243495) (lf 15704662122) (lf 4228243495) (lf 4228243495)) (lf 98531217821735768159698950) (lf 122060556337312)) (node (node (lf 48932092846103) (lf 3440955) (lf 48932092846103) (lf 48932092846103)) (node (lf 34638441930775) (lf 128655746220096) (lf 34638441930775) (lf 34638441930775)) (lf 14027448523) (lf 7584161895)) (node (node (lf 6375596055) (lf 3178861) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 52232641470487) (lf 61030076833871))) (node (node (node (lf 237585) (lf 1024061) (lf 237585) (lf 237585)) (node (lf 10920940896786177097736) (lf 12080701492) (lf 10920940896786177097736) (lf 10920940896786177097736)) (lf 869299194305118368) (lf 16980353237)) (node (node (lf 29138736029715) (lf 3162391) (lf 29138736029715) (lf 29138736029715)) (node (lf 3288719405) (lf 125354526933016) (lf 3288719405) (lf 3288719405)) (lf 12101532535098593296392) (lf 15369789635)) (node (node (lf 7969822190145161576584) (lf 3408201) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 35737953558553) (lf 126458199326806) (lf 35737953558553) (lf 35737953558553)) (lf 16174948559) (lf 136905372803303)) (node (node (lf 10625612834976808796176) (lf 3252619) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 103916399665325) (lf 999917328870719638) (lf 140203907735727))) (node (node (node (lf 918828892453732484) (lf 17114579134) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 13624729795) (lf 12913288357382577569822)) (node (node (lf 99516339658901) (lf 3359011) (lf 99516339658901) (lf 99516339658901)) (node (lf 3557187619) (lf 131953475846196) (lf 3557187619) (lf 3557187619)) (lf 129207314768067) (lf 128108474425509)) (node (node (lf 120407194820755) (lf 3473749) (lf 120407194820755) (lf 120407194820755)) (node (lf 136902151184565) (lf 136354743648356) (lf 136902151184565) (lf 136902151184565)) (lf 14295916691) (lf 129207851638955)) (node (node (lf 6644097059) (lf 3178881) (lf 6644097059) (lf 6644097059)) (lf 9298010295745849426076) (lf 14564384921) (lf 7584211025)))) (node (node (node (node (lf 1597573) (lf 1666398938913718322) (lf 1597573) (lf 1597573)) (node (lf 125905692565667) (lf 12885991488) (lf 125905692565667) (lf 125905692565667)) (lf 140200686117023) (lf 122610245066955)) (node (node (lf 139273) (lf 3260675) (lf 139273) (lf 139273)) (node (lf 11879686309) (lf 12886089792) (lf 11879686309) (lf 11879686309)) (lf 1026932878448541828) (lf 14967087313)) (node (node (lf 87421443301523) (lf 3424565) (lf 87421443301523) (lf 87421443301523)) (node (lf 11363464594523139899412) (lf 125356808634426) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 1695823) (lf 131407143526599)) (node (node (lf 14832378013) (lf 3391845) (lf 14832378013) (lf 14832378013)) (lf 105015911276715) (lf 119311307415701) (lf 13429788193594112835628))) (node (node (node (lf 1613957) (lf 8389615723) (lf 1613957) (lf 1613957)) (node (lf 95668720124038) (lf 16644087928) (lf 95668720124038) (lf 95668720124038)) (lf 96716463925156082222497824) (lf 68725718556701)) (node (node (lf 5570256915) (lf 3326221) (lf 5570256915) (lf 5570256915)) (node (lf 11879702699) (lf 16644186232) (lf 11879702699) (lf 11879702699)) (lf 127008023109831) (lf 6913040483)) (node (node (lf 84628054252200188107210760) (lf 3277117) (lf 84628054252200188107210760) (lf 84628054252200188107210760)) (node (lf 34638307581975) (lf 139650862661696) (lf 34638307581975) (lf 34638307581975)) (lf 13893198023) (lf 860263)) (node (node (lf 14966595743) (lf 3211631) (lf 14966595743) (lf 14966595743)) (lf 68723570860061) (lf 12617996333166656897046) (lf 69826438291535))) (node (node (node (lf 368645) (lf 16980345020) (lf 368645) (lf 368645)) (node (lf 58827026571307) (lf 12483354682) (lf 58827026571307) (lf 58827026571307)) (lf 1597507) (lf 139103053717709)) (node (node (lf 29139004497941) (lf 3408153) (lf 29139004497941) (lf 29139004497941)) (node (lf 7583834161) (lf 136349643374616) (lf 7583834161) (lf 7583834161)) (lf 58829979639883) (lf 15504007331)) (node (node (lf 50031738724379) (lf 3162443) (lf 50031738724379) (lf 50031738724379)) (node (lf 66524279136281) (lf 138552827412566) (lf 66524279136281) (lf 66524279136281)) (lf 5839167571) (lf 136355549880550)) (node (node (lf 106113677893785) (lf 3449251) (lf 106113677893785) (lf 106113677893785)) (lf 139100906021021) (lf 48934106603545) (lf 140203773485263))) (node (node (node (lf 253959) (lf 8523849841) (lf 253959) (lf 253959)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 15235375299) (lf 17114587355)) (node (node (lf 6641530511650192507012) (lf 3457321) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 3691405331) (lf 12482723894) (lf 3691405331) (lf 3691405331)) (lf 1679437) (lf 127558718603428)) (node (node (lf 981871590655615122) (lf 3408215) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 136352328261812) (lf 131956831289446) (lf 136352328261812) (lf 136352328261812)) (lf 14698569923) (lf 129207784521898)) (node (node (lf 11476967587) (lf 1105925) (lf 11476967587) (lf 11476967587)) (lf 69823350956091) (lf 136903762026649) (lf 132507192074449)))) (node (node (node (node (lf 1335443) (lf 15168323762) (lf 1335443) (lf 1335443)) (node (lf 1026915284114751620) (lf 14362386518) (lf 1026915284114751620) (lf 1026915284114751620)) (lf 1144019871287689390) (lf 999920078253867210)) (node (node (lf 1187977) (lf 3350935) (lf 1187977) (lf 1187977)) (node (lf 1433647) (lf 14362484822) (lf 1433647) (lf 1433647)) (lf 1630279) (lf 14966988961)) (node (node (lf 711652314142883974) (lf 3359031) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 103916265447589) (lf 136351925076026) (lf 103916265447589) (lf 103916265447589)) (lf 7449747535) (lf 1071984270166769830)) (node (node (lf 8117414157133615939732) (lf 3539301) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 855787295844221098) (lf 972894631594852500) (lf 62129856929871))) (node (node (node (lf 319495) (lf 8523833435) (lf 319495) (lf 319495)) (node (lf 3825524773) (lf 17046741118) (lf 3825524773) (lf 3825524773)) (lf 106115691389089) (lf 16980353243)) (node (node (lf 12013707411) (lf 3260687) (lf 12013707411) (lf 12013707411)) (node (lf 11745452199) (lf 17046839422) (lf 11745452199) (lf 11745452199)) (lf 1035945575865442438) (lf 7181492323)) (node (node (lf 119309428007063) (lf 3350935) (lf 119309428007063) (lf 119309428007063)) (node (lf 11437260579666835849238) (lf 126458065109076) (lf 11437260579666835849238) (lf 11437260579666835849238)) (lf 16040714439) (lf 8121032805)) (node (node (lf 12819095703) (lf 3342703) (lf 12819095703) (lf 12819095703)) (lf 68723839311901) (lf 122610110881991) (lf 132507192090855))) (node (node (node (lf 1417361) (lf 2089087) (lf 1417361) (lf 1417361)) (node (lf 10994520702001000833058) (lf 14228185172) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 6644342851) (lf 52232909938767)) (node (node (lf 83417800140907063963435012) (lf 3162395) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 132504104607919) (lf 102266661453876) (lf 132504104607919) (lf 132504104607919)) (lf 120410416455883) (lf 6778806341)) (node (node (lf 10404368998033204142098) (lf 3539279) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 3825639449) (lf 128657491050586) (lf 3825639449) (lf 3825639449)) (lf 6107619411) (lf 7449960491)) (node (node (lf 7084274890716363292816) (lf 3187075) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 139101174472877) (lf 8120901717) (lf 9372026984762366017742))) (node (node (node (lf 9961593105864873607174) (lf 8523751489) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 3288703019) (lf 16912539772) (lf 3288703019) (lf 3288703019)) (lf 6778560579) (lf 14967038111)) (node (node (lf 1237015) (lf 3195179) (lf 1237015) (lf 1237015)) (node (lf 12148170915) (lf 14630469686) (lf 12148170915) (lf 12148170915)) (lf 6241787981) (lf 1892455)) (node (node (lf 2214830107) (lf 3539287) (lf 2214830107) (lf 2214830107)) (node (lf 67624193450011) (lf 131957099724906) (lf 67624193450011) (lf 67624193450011)) (lf 51133264076883) (lf 8389484645)) (node (node (lf 12013854883) (lf 1187845) (lf 12013854883) (lf 12013854883)) (lf 34638576148527) (lf 52233044189211) (lf 132507124957392)))) (node (node (node (node (lf 1089541) (lf 1693419987324829752) (lf 1089541) (lf 1089541)) (node (lf 3691307043) (lf 15301910628) (lf 3691307043) (lf 3691307043)) (lf 1581121) (lf 999919527894007962)) (node (node (lf 1204243) (lf 3514795) (lf 1204243) (lf 1204243)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 6912860231) (lf 14564335777)) (node (node (lf 1253401) (lf 3506487) (lf 1253401) (lf 1253401)) (node (lf 846777897163571348) (lf 117660629778496) (lf 846777897163571348) (lf 846777897163571348)) (lf 6375989319) (lf 66527500755045)) (node (node (lf 4228128799) (lf 3457383) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 48934106587159) (lf 62129856897071))) (node (node (node (lf 1368199) (lf 8255135803) (lf 1368199) (lf 1368199)) (node (lf 3825524745) (lf 1187975) (lf 3825524745) (lf 3825524745)) (lf 106115557105825) (lf 121510733455517)) (node (node (lf 12013756563) (lf 3490067) (lf 12013756563) (lf 12013756563)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 5973254153) (lf 7181459491)) (node (node (lf 6789122479188201341064) (lf 3547567) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 3825655861) (lf 138552693194836) (lf 3825655861) (lf 3825655861)) (lf 7583965263) (lf 925801)) (node (node (lf 1318945) (lf 3424627) (lf 1318945) (lf 1318945)) (lf 106115557187765) (lf 999917878962176198) (lf 140203907735783))) (node (node (node (lf 1679493) (lf 14093884496544365527102) (lf 1679493) (lf 1679493)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 13356277955) (lf 69825364451359)) (node (node (lf 117108257235091) (lf 3178785) (lf 117108257235091) (lf 117108257235091)) (node (lf 1080969475564880016) (lf 119858847760436) (lf 1080969475564880016) (lf 1080969475564880016)) (lf 129207314784459) (lf 57731139018789)) (node (node (lf 102814874558611) (lf 3342673) (lf 102814874558611) (lf 102814874558611)) (node (lf 8120705081) (lf 139652607492186) (lf 8120705081) (lf 8120705081)) (lf 6107586579) (lf 61030076801067)) (node (node (lf 3422855203) (lf 3383707) (lf 3422855203) (lf 3422855203)) (lf 7084401006900703232156) (lf 14564384981) (lf 9372026984762097385646))) (node (node (node (lf 1302663) (lf 8121098305) (lf 1302663) (lf 1302663)) (node (lf 4094042157) (lf 10201735192) (lf 4094042157) (lf 4094042157)) (lf 6778626117) (lf 140202699612375)) (node (node (lf 47830836387863) (lf 3457327) (lf 47830836387863) (lf 47830836387863)) (node (lf 837768498751226002) (lf 16107044918) (lf 837768498751226002) (lf 837768498751226002)) (lf 761933) (lf 13208364209916567371814)) (node (node (lf 4093878293) (lf 3490139) (lf 4093878293) (lf 4093878293)) (node (lf 94905178115550791936065562) (lf 136355548954736) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 12544200349672429731908) (lf 8389484589)) (node (node (lf 3557072931) (lf 10201636888) (lf 3557072931) (lf 3557072931)) (lf 69823216705567) (lf 104576584825608357357895706) (lf 1085498367650955440))))))
set_option maxRecDepth 524288 in
private def p2463063 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1bdc6554c25942a06fc07b89f713de32ec51a8c25195132ee0d0804d000227b41f783f502aa043446c89d9119132e611e8125024628b43a08c92996f325c5084cb58f7e2192659c64f10952f064fb89ef0ad219fc30c861f0b8e06f443584670a0a14bc5e084ea9963217c631890a98cb1f9c2644243942a3194516823d024a048c07b8243140932be2f08826995b2fec4ee4cab837e27bc654c5e50cea1aa42e085c50ad614a42594c3b804e008c61d4ca78bca209a651c71b142231262f08822984b179433a86a90b8a1a94294850910461d1c2a54243993a28046518a2118920cc4405880d048628341b38c250e362092612c027004a008c010824711da22644b1898f0b061b8c5088a1d0bc2252e3a288288487009c01280230042309412185e511da23c444c889f12c6252c2c18a110ac2170c24b88230e361312624c0250042245c45188eb1891329601280211893090c1238c250e363122651c72f004e00940118021048e23ac47688a31132245c4cc89630662202c40687010b06125c5088ca18bc2327e2b085c2993b009401182e3061a0cc464dcbaf121532662058ba8991f22644cd4c65942a08f40928123034200044f68c8f021a231c44288df192231945104c978ac2177c64ac6750b81319602689f518c932463968c92991f01344fa80011922228c48b833105d6055446b888511be324c3968c8e99270094010842b8856091a648c025004223ac3a08246991f2884632cc65038d32361e5884c98cb3194645c67510fe32145144c878ac6321a644c4e70c3d321e3198618922b228448a4c858f7e218a641c6890f8e022a640c3d700cd31fe4ed890d061931f62c18c7b913e25a263cc4970b8531de3718c758b0631ce4c989b912cd31c64b48c6f9312244a636c9db12c531ae5ed891098d322644b1858318cf28442b085df0b8219d43358a35106e2862632c8751469318e4ef89dc98c330444e44c5f8cfe171a620c49f0df930fe35786e2986b25244dc89d0847b250c11e4c2b909a28c260dc5eb104508f611e8c4d1429306662e8824847b08f44a1c1011409248e0aa883f02ad22ce4518922911b30ac46b423d847a2812253c02500460c32215cc3511dd0c1e2628c5711e108f650a823d024a048c0d089f5004e008400289ed065a0cbc11382231442310460d8a2d060e200c402842b1132251c61f442b804e0094011890d12c6263c18685830dc628045088a1d0bc21d14612882906ce2832183c2c5142a28840df804d13ea009c01280230042001400089ed060e01dc45988b51112223446c894302aa129c2628945128e228c44c8923121a10ac1bd4307858a06fc0128023183225144a388a31132248c4868c5f06f60c1c5048a01184a28341df83670899317e16281bf004a008c215c3a1085628342268c5d86ce0c345004c398e8a208a60dc1a1024604941118227188230e44fa89ed1835316e4e98c59898a315e44f894a847b08f41138a0498ab191c4254c53894a16b429186fc847b08f40d082a1189e2812628c971139e278a627c1250246040450a8c41189b1c6c3a08c451459312e03b88b1110a25642a14c49941a311e1b38824988b17944114c438cee1aa2620c9f5004e0094010800513da092c478889f129630fe60c84c500ee129c45a89c7128508f611e8a04987b1adc4074c278aae195c25285ac847b068415089f513da04041138c27145a08f460dc077183622c261dc5510b0508f611e8c39824a048c60c8c37929230d644e89d1103d30ce4518c319392207a617c7bf0ffd30b65f6890c984f28546138a209857221446f81c69833009c0108c18984f01344fa8c25184e241c44888e5038d30a61ea844c984f013c4fa87ed05a1306e4428c1a984b0b3c5148c238bca30863a38822983f28c460ec3d51099306e46f804d13ea10b40e34c19898a144c2644c1785ca0eac1844c1585c60cfc113830d0e02304e4858c1193be2662607c50b00cd303624086e2981717c44134c098916163c19183d307a2019a603c5610bc21702601c53718053016136877098070b040454c01843a07ea5ffc33d0e3a200c167822704121bfc1228bfd93322fee4ef88ea97f3186c1c3884e97ef104c208808a97eb0e444334bf38d92205a5f8c7c510c52fbe4c78bed93b6272a5f5c107020a2e925f4c3310dfe2f9e48e8be59372267a5f1c53310c52f86282884a97a322945e84bdf873206ec30c4bdd82d618625edc89d13252f66080833297af201424085cb0afd2f56113833097a716bc2c08bc9979225b25e8c78500a52f3e44c890d06152f363658816979722644b185809793228c4b04bc7842a1bca5e2c5c90e36208a5d9c00904162eca5e1c64100cd2f063e887cf01152efe45988a780a622244534bbd8f261bfa5ddc885019a220e441800897731b44273876e976f03545dac0091767014c44189d711492ec64eb8882975f277c48b494f929e275c4ac4bad879a214a5d5c4e50d06185a5d4c2f5077e0e625d3c4e108e12e96114822b174700245d0c077110e27644594b9f916601da5cec9bb13be27225cdc46508c21da25ccc56b0ada00725cbc1fd0de52e5624486f2972703ac2cb4b9186be2bc25c7c5d115e92e365c68af106aa2b525c6c34306922b625c5cb8b16ce2dc438e8b7e97172e2c5b0872516c92e2e38f873116dd) (ReplayFast.packedGroup 6 0x224636286ee809b0134502404f8a9a171a026c127000228b45008c8b141a013451a8c1f142a19d443c8a29190a319c510404d824e00045168a0101fa322c506834f009e01344fa8023004232ec0988873038e2394448890718ba1d04649822305a2313a65dc0270046233c44c896310da28c41ea8c911422161c64ec621109d324632388549917285443a8a3518ce322c5104c6985ea0efc18e4c67869e31761138c909177261c44bc077112e22ea000c943000130ee1d5837c97fb26644ef894491e7204c3b5400181ee285400085e517fa28d441b8a190fcb15a46704001942a23bc00043078676209a000ca150bca0002086c80d0b05000650a812701ee00940118001141a33545008a0505c623cc51a87e5065e0c1c508810d06190c1e0138025004215842e18823092e1c6c183824691e733545008a0505c6009c012802311e628441868913113e25a461d85831432153433f85c091e733545008a0505c6319c44e891118b91f9666a8a01140a0b8c66e87e518ba2844086c913113e25a4479400181ee0004093810d14292ff64fb89ef0cea1714411886710c6300c38481ad195104365fe8a1110461c6c4798027004600844b08963114622644bc88cf128e04c426284c9037e125c29e85c50b861aac32a866b0a9a18840864bfd8ac2301c2e18535192e2ff451a4c6790461c6c2b085c3092e009c010894909892ff641189ef19a127b622f84b2939b0b8c1864923892e171a479c0270046338a093c5d3024d23661e58852824f319c093488982d60e7a093c127199d0dde38d8800864f22844794127942a049c2e48327141a33545008a0505c60ddc1978ce911da22644868c5c86ef172407b812719aa28041718c9d19b90c9e50a80f7139a172407b8cd282472ff4380410d8bfa2862000c94303420c9c49188d911122324402812301ee009c0118021000227b450a810d19ee0ddc516834f026231a4467437799ee0684193892311b2222446489ed0002043450a88070246052c012802300420d2c0988cc7119e0fac1bb8899141224341868a011752283465d8ccc998f201c40280270046008409888cf113224344b18583142217846638c5d1419331e40388cd1146245c663833098cf03dc6334cf98b92208a67bc0f7064e319e50a85d918cd0c9e4a1832699eb019c24586f2987f009c0128c3e98b331644d04cf38d5e1bf2678c4a119df1abc3804ced99722842664c777143932fe4c788ec99071a1c63fc7d310c530664328c8310cd23be19d8ca691a70af404548d18cba1eac42f4327942a048c0a58023004228146648a0d11a60fac193832f0656234451685dd0262233c44c890d199a0fac1fd8a09004a008c1868ba91401234650680250046008463f8131119e234444c889d121a23bc65f8c1898ff283401280230b9233545008ce918fe23b2675c92d077933a60128021197e311266ac367104d30ae4ed890c91a7048c07b8023004230ac194832d193a04c446788d31132227c48689d319a9306601280231831335666a8ce51459339e395881e99cb1d0440f4ce38b0630ec2a68a1919c319ac2e04cd58bca3176012802318ba209a64ec9cd193a333e2ee8a2c993b172466a87e5804a008c6038655104e208c1b38ccf140228a4186890b114627743f2885e9857048c0a58c9d18560cec1a78ca71459332e4a3898f93b6263a615c0270046008409888cd119e228c44c891712c60cc440682e305d6160c5008a0914220efc6658a2d1856326451a4c2b90da30aa665c5e119b9327607b85c9024e337451685db142232746658a34993b172466e8a2d10da28c464e86471402337e1ea885499bb0094010882710460d9c38d8a0105c6091c1988cdb975e23aa66cc9d319af26244694cc9942a03dc6648a1519ae27364e68a3499af335c43a8a2c99af1724669ccd319ab17645084cd393de301c2b088230b8614d4668c87110ee28c451487470c8e12cc22f8592996f1e9438249cd8bb232da44dc89b1399235e4eb88d6999f1d1c1138a209997176c65b4cc9940a0d1c09180f70046008409888cd119e228c44c891712c6332c6648ccf146221ec5168cd307d60cc44fb89ef004e008c40682eb19a1333e1f5841f140a052c0138023199e28d443a8331145a0b8440682e305d6160c5008a0914220f2c1ce8c07057206ec20d4cd18b0628245088bf70d0e301a664c0f702963324467889912c6333e01380230cea325c5088c3b0b06161c50c854d0c421862665c8cd1146245c6658cd1199d334e4388a3499a3052c11e8a3507ea0cc417082e305d628046608a08999f28c44388ccd847a28d2665c23d199328d443a8a2d0bca331e468889d11de208c662c71b004a0084113824b14420b3c3a38a288247250c0914923809a00044914cc38a8e2002660c3cb073132fe38d8246997b2f943804cb9804e008c6124cab87422132652c7c50a8e1ff2651c48b00cd30962a7858297832444123888d913a23ba121c80f1216277c4dd423d8cea219a092c3c51099048e1218a15197230945028a0d07d608f409281230342052c07b804d13ea00041958cab144222340df8025004600845e08a19194a2804186890d1226226444f88ed12d2091c61d8ca2994b32941b3882711da178444c8a1112c630ea655c04d13ea0004655888d946a0fec44681549957)) (q (ReplayFast.packedGroup 6 0x2a0c02b8aaf0b9a16bc6d5896d018a034c4518a7f139236ba02bca930c4219546d68a8301ee2a5c2a7805714fe173c0698bd280af2a0c07b8a93152e153c04c809700f228fc543811d05c6005c05980bb017a052419d836b151e015c48f889f12ea172c2d7405780f6015c19a8333044e0fac1fa83ed15462adc5458865073e1f241384dad8132025c03c8a3f1b5a36cc557811b06d205226d9c0f7152e153c04c809700f228fc2e685af12da228c4e4811b1b5f36bc0a44db186c633926d7c33b19c936b603c8a3f016604726d5c54f17a536a666389c88e7b1cf45554da7820216ba6d2c2e3150d33864ba8ce1103d368e0698d81150e36864b08101114625b42d74d999b320c2a6cfc3cb08293656240857e9ab71884353444f954e113c6ad49938cde1a9a227c44f154e1ac44c98c0d1b29264e4c9889d12ce172442586210bd62a4c2408d9d8a9e15fa6cdc7910df93666663890a9b2f15c40b64d958bd62a4a6c9cd910b5d361e1d088529b03153c2c04d7d91ca2a8a6b7c71f173b203c5ce881e927b13ac30f48a1914224f26b1c7a50df9113e55381fd089e226446789191b0e2abc6be8d6304122a0c6b782f5063a0f2c6ad4d6f8d6208245418a8f0b922a2c6b780c50bca2a5c6c08a7f0bde2a4c2a784810b06258445189bb1ad22a1a6c0ca8f151635bc06285e5152e0d746c08d9182022a1a6b7c1fd0132025c19082e1150e0d141f6833301ee04fc53f8d6f0bca2a5a6b1cd871ac62aba6becd87155e35f41b38209150535f655382091506026c04c8d7d0899363e0808d8d85d60cca6c3c5c9089e22644e58d869b1712843804d898f4a1bfa6c3c737103e0d34543444f954e113c3bb8c551565361623b84990989360e2ac88829b0317246bfc043025935be1708a871ad704046b3c3ed0665163622588610ff9113e2278209150626f44b181fd154e1724549858d090235ba2c6caa703fa0824541858d089e1ac44de8a930a9e359c3bb8ab30b3a35ac2f94d778dc215fa6b5c13d064635ac543444f952e179c5538d5b0b1a08241038201152e113c6bf8a931506258c53f8aa70b9212046bb862110a60f541b94d7f8bbe2a5a6bec3d51ab535ee1138700889f113c2f38a7e9af3154c2aa8bb4889f258c55385df04122a0c100820703fa2a4c3bc8d79147e27ec0628d6d0642113c17b82f9003935e62e4809d013212042c385830c421544353866b153535de2c3857f0ef235da2c6c2091506080410389bd12c607f455385c90dc2358c2c68a970bd2178453f8a930eee1de4559884b0c42161c2bf8d778aa635b22c6c5c9154e35bc2c68a929aeb1d1c4124d73825e35c648b89df1199163655386b10eee2acc425863d0b1a2a6c19085571acd35be358854f1ace160c06283209ac72a9c4108d629adb28ec4fb808d019203445da4d6b87962a2c6b4c83d05d6203a6b3c2e105ea203c41e8a8a9acb18f44254d638ee6352c5554d618b6212ec096488793b2221a5dfcbbf00ed357e08083349abb0b8c1994d5b8eee2aca6acc343150d355e067830a984b034c6124d5590da2ada6a9ca3b13ee0234198833703be0bbc07e8ba29aa30d5417283a30611353e55187bf0ff9229645280529a9b19543534d4b813a026c4004d498caa217a6a3c773155530be04e809b185d22162a780d30b01220e44288829a8b12842d64d43903e35061a78a869a7f274c63d85809a7b20045554d3b81a60c2a69cc81708da34a4304884a84a3094412a85fd0bf6053c0a984d1099a2ed21f1c4610a06124a1f0c3e300c20f8269bc5630c3132ce4268cb307b134d62a48800990302f408b43d987b23202699c5690ac2194a698c7c3045a1c4a695cd2b1a5f192c4254d2d83a619343524d2b909621343268c809a532f842744d2790c6219c2078c0299f712bc67d4d258a161232691c01b095a1c4438a87c3045d34862f28b449a3f142c2494d138e7e344a68ec7c30ffd346e04c809d152e17943544d058e7e1cbc5378d0516dd346668c87c50f7e022c3978a669a331cfc3978aab1a2f1efc5514d158e722daa689c73916c9344638d802d005e1cbc39c8d0f9446287c686c6c30de1342e425884d07ae190a684c3571a0f010c0984bc3835606dc22446438c862f0a682c7d30115327e2f18c9e97db2fb440f4d038ce61a820a1c0eb0bda050a680c5cd197133fe15a87f699fb1b2437749499372252267dc7c10e2133de36186ec99db12243764ce984221bba664ccc91449338e63689ca99c3227c4e94cdd8526019a669c3691049322e5168cd31915316662c86fc99a700044fe85f1060d333e19d88249917322c5164cc5914626643804c8b800227f46628a01199e2854605802500460dac5028a0d05c60c3448689131132227c47689691916208c2e485ef19d933463dc8862999f00044fe85e9104e00044fe85e9198a2804012802306d6281450682e3061a243444c88ed1046322e01280210e36322a4b8c9cf12e133365e485ac998f277c4b64cc5800227f465dc3691815324e1b48826991733141234c67859e092a62ec369189f17a44134c4d9822263260fca21187e287249ac8b7136624d24a1c53d0d4d00064a18000920f0f6c42648e589421bf2093c6c5102d013631b8850800328540268a05000228b41ad8127004a008c171830d121a22644e58c4d103d) (ReplayFast.packedGroup 6 0x207c4e889c91372277c4cf89171b1e21a46bec7910f7e22746be4d8f87d6102c5438d8f151525b625085b086ef2a6c2ab8377156e375c439886d15562acc3238a930b9218846e289cb1392276c4ef896312da15fc2d684730902128454f8aa31bdb1b0c6eec7430dd9375e1bb8ab70136026419d8db910ea2a3c22683d506b22a0a1bbcdd70e820dda68bc7ff0e56345a6ebcd59150636ec6e0cdc1150d36ee02a80590ca617b46a08a7e86ef2a6c2ab85c900aa016440f89c913be25b41bb86530bda36ea1bbc5570b92207c4e489df12da16bc2d689171396276c4de897b12c6015c3108647152636042bf80c50142114407b88190aae16742e48a3b0132025c04689f7094212742f98aa3027e218c43383770f920fac5558aa710fe20ec54785fd06ca102c0d08a83150e2a2c1718db306622e8600482231741113e3a2844f153d0dde3c8809d01361efc44e8aa3094216b44b989b9133e0ddc37e4c339866245a617c71b0e561cec5518c2f1555228e00c816b1279227e27487688b1b204c3b4451d8aae369a0f3c74502471b0c37740579bba2acc6eb8123152e015c32a862103ce2abc43d8879151e2aac3198a9b0b1a37b44518a871062155c28e889e9bdb0cec04e809b1392200438d8deb8ba2207a44fc979137617f4407814b05c60bac5418c991515147628e889d8f7e1ee455186b7154d163604e809b013216320f3c05703ce22662f5882683cf377455980570bd6015c4118123152e1954310863315362a1c41885570e36079c547887d15561d1c3a48aa3153e089c25086af0e02266c4cf8899113a26f44b9880f0b6a0b8c0808a83192629fa0f3c8310676107c66a836b150629fc08082e30aae28ec4fb808d0ba6010c2d7896d12de25d44518899113e23344bd89bd123e04b409785fb101e0cd419980c7019e067c22d81e7038e2ec60048bb111bd2fee407824717f626ea6ebc12300ae01f403c86330d15048e02b85610cea2adc6ee8ab3150e21b44378871155e2aac54785eb10461d1c66a88270e361d245518a8306760dac54f82270d5e082453f8dd70086170c1238497024537a63c887fc9bcf1abc6bd4de5922a0c226f1c7df0ed1378617a83989bbf03ac0a44ddd8c8e015a6edc7931bb31adc37e4dd780f228fc02c89fb022e0064059848f0b2d31e607b8c789bab0b8c1844dd387d621926cdc4971b35371e0628dc69ba332ac1844dcf87d61e444324dcd81ca0c8a6e4c36f01d60dca6e3c4730b2d147604e809b0ff9015e02b86750a39370e3b1839e9b7b1d1c3ff4dad8e9220026d2c7450fbd354e2bf8d3d982225824ccc0d30619243611386fe8a3b2adc6de805715261954310868d0cd62a6c2a888371a7a2abc4138823121a2a8c28e8a8313322a8c54f86af0e360824606898d114626ec6d2880e9a730b8c647c227101e1bfc4eecc8f1379266638d874915562a1c3cd88370aa2089c43b8a8f06d629fc06985d90b0225844518979133227742fd86ff09963722656c9e31237273c48d451d867620dc6498cd5150e29fc54783f50a3a2a7c3a48aab00861e6c6d68cad10bd147611383f50e3620dc2a886af09021764021857f12c2258c4ef8899122e25e44cc88ed0bf61bfc38082470a3a1ec424d8d529733278c4cec9cf13392436411807d147e27ec3a3874515562a7c3b98aa70d96243417088171a722e643b7826d15160bac543490d904e208c38d874715561d1454f884d07420cec4868bc91b862a0a5e4c209061231ac606490d90461c6c413833b0db221341d08dc315060c24486889911da21dc3f6824b151e010c5e44dc399aa21dc5474d3d956e015c3358a9b106e2a4c2a88dbd0caa188404e809b1b862a0c43a8a8f150e0b8c6e389c9114625e44dd89dd0bf6203c26586ad1b922a8c6e78aa70d622a7c4398dcd1a79373e3b488730f6e2aaa6e6c7431b9721cc5554dc98d5a1adc553884d0ed20f143c88a8b07f6217a6e3ca93156e370c5418a870686175c6e2c09d0136207c38d88731a7934fe2ed80d31a7e207a6e1cdbd156e21d460e8a8e9b83026c04c833b069230a45474dbf90ea2a3a660ccc1151536f602b805900aa19ac3294db38d7e35a26d7c9751312247a6d5c96f13b626f25e4c36b14fd113e38d844e8e7b153c25084810b5a2f242bf405795262a5c2a786550c42026404b868d00ae36bc39e8aaf151e17346d98dab1392272c451889912da258c6c080c5028236ee6c98a7e9b6f1b0c40b4db38132025c19d8361028e29fa6d5c09d0136207c38d887f1a791cf65498a971b5e2abc2e680570caa188402c80551b6e29fc6d98dbb0cde3504329881f0e7a2a0c0698d911b551cf638d809d013602641ea844910c21ffc39e4dbb80fa01e455b868b0c6e36e26d9c5cd0a9e36cc4e44db990da2aca6dbc5cd0132025c0a38141067603146c08963113236d64e58ce49b5f209c02b8a97152619543108099012e0cec6d78a831b6a29fc0a080c5150e0b8c4118a93152e36dc54f8209061a244c44f89690b9636026dbc54f0e8a2a8c2e584a1199b33346c04db59b5e2a0c2a785cf1b4536ce451896d1b2536be19d854f06d20d9c5438a7f151e04042e785af12da228c47589611046010c6d68d95153d36b638d87450e922a8c555822717a70b3c124405781ee2a4c54b854f0caa188404c80971b5a))) (q (q (ReplayFast.packedGroup 6 0x399e33788669c6312847184dd989423762732c65510d10aae15582a90661398e06783bb0615398640683349cbf07bc1cb4e5d8a5e1da2456c053130a22b272dc6591cb3155c2d64e57902a0e6272ac69f1001394e171810106820cd46d785b2910f221c0044e5191e60e5a14ec29d05360cc2727c26b072d3936062830a9c9707dc0fa83969c93204c36286c904e20e5a723c1011581391614583969c871ddc59c4e4184521aec37f4e3f8fca17042b6816e926b1e743cf8077126a101271ec26d072d38ee33f886a9c7315a440b4e37839a05a40de4e319c621bf271ac775167138b659d8e2d167d38ce2ab8b329c6320242d84e2f856e1daa2d5c5ab066938b63c08b349c571e0459d4e2985d60fec1be4419836e06ec60344178832021420b4e278202174c2d84e25857609c2328c6510c9e019a702c64b0c9a019a637c06300ca0f7a60cc321063a06440784bf7805e1bc24cfcbf7183201fc0408a47133e31bc426499f9c0a30645338bf7148e292c113872f10ca1e443dc8a6b0d6e1bfc4cf89b9123a21341ea83cb14a6293c704c34519530bac1f68330983338747048c1919521f1c7084e23937a203a654ce091c3a3814654808a9c371adc5f44c5980863162665cccb0989328611389630df92fde7028d1919422fdc5318e078e9231125fbce1d1c12306470e8e0917ee386a702ce1d1c121efc6428c210e8e219434485b70e2e234e01f88d29a331ee47084ca19b563874704884d074234641e28e211c0e38146508a669c431f1c70fc41110c938763438bf09c3734644264e19805600bc2cb4d958aa2365268cc84b1c1238443e287c71c0e1ee43df83a11a32017414983d71c3200545338a6b0d6e328453187491c26208c2c58d2499431c8c6504e1981161a244338ca9835a06dc6544ca1807a01046508a529a33212c0ca8e1106020f7c33a8d189c2f082470ac48118e5384e3a486f49a3338243e287c71c0e1efc1d088670862103c4138825011634642f0874914ce292c52b8a630d5e0cfc5e44e0785ca0b8c7034e118cea218a707c2b30ff132861a88bc91942295a706c2e505c62bba705c5610bc21652704c59d00b2212a703caef149638160458bf70d12219a701ca73011538060db85c69bff006400d8db29bfb186430d846d09d536ae35786b116d935a66b48dab1b4d32fe65f824693bb1284390880f13ba1bf2458c9d7116137ee23084ea9bf3203c6d585ac9b2300ac0178598821301dc08488b71366232a6b6c2e5061131ce2bf8c730dc530be6dd85ac92c72f9c198444f80aa18dc02a8633156601642278aa300ae027404c86211526153c35485c90be229fc2508c2f15561c9c6fc8dfb0dfa1ae435d896313b625bc6c8496392c615fc2c0847d0f0e35b26fdc7910f36218c55b4df98a9e267c4dc89731b2336442d84c2f9546153c2508df9185e2a7a6fcc4810e4215fc4b189db128e2a9e02184c4947f09b43b7444f80b2015c22780551a8e2adc31b8ab3154e167451f807d1bf21edc4378aaa92cb273c4b24df98d961c442588df789ce1da26a3c7c910c52a9e3a28747153e2aac6eb87811565113e553844f0e8a1d1c6a38a9e889f208c02c844f1bae2a9c6a58aab0eea2aca4c8c9cf1321346e1b38a8e80b3016455780571a3536e63b3861e80b32a5c02c8ab71bae36e26f8c6b70f4a2432490c93f1241350e36286ec927b125c07b85c680b301546f88aab0ad2015c04e809900f228fc03e80590d52218c2e485e70f221efc44e87b914fe2a8c3958d4313a226e44cf86fd092e171c08b8019017624f26fac0bf02d937ce00c84ad022e171a6f8cdd710f22aca6f7c4810b0d375e31b80549b9716440a04dc584120c326e0c4a11b7f16b437e8dbb97ca25ca6d9c2ff102d015602a80571b5b027404c86a89b470bd40934d9f83e21bca6c7c4970b5935f6671857e9ab30be440b4cc189d21dba617c09d013636b21bbc5610b7d015654d805700f601e402a80590c420ddc54b8d1b0bbe179c5578a930ca629fc2a88d41198230bc433884d1a7e2a0c637c3d51b3d25a64b48c6f061533062a88ab71b96350404e809b1002213438d8d3f15060f546df4bed97da258a614c9cb103d2e863658768951712843918cf2922f36bc199437786ee2abc02c80550bd6194c2f88a7f15262a6c2ab85c900f601e43108917156e20dc32c8da315062a2c5478a87083604041a38da707ea25bc4ba89db131225ec48f85fd0666052c17082eb1981245e1bb8aaf0be229fc02c80550bd6194c54985c900ae188443383eb122e2a1c5458a8306822e82545c09b01320d9c614491780b201541bb8aaf0bd6194c02b886707d617c453f8a930b921884547891715162a1c1a38ba1191a2a0a5d0c10101a60b8c6c08333175e258248bc05710ce01ec03c837508290dde54d805700aa016431083770cb2195c32d8ab71b1e245c329432f865e1c0a48bc8631526155c2e489171ab237045414917985e206451d808d13ee207c4e589d11392276c4dc89df12c626f44cf89171b0215fc239847509022a7c6be8aab10fe2a3c6dd87c910ce2a9c1f5840b150e2a2c1758db306660cc40508ba0916b22d403b4dbb80f601f43ed86c50e9e1bb26c7ca9b06ee196455b85c900ae027404d85ed0c8e29fc5598dbb10f221ec5558a8f1b1e345e38d8d169b1f) (ReplayFast.packedGroup 6 0x3cbe0ff82051af1326e64d89f29e5b31ac1864f2b8aa615544414f298e723032793cb230e8a2c92792c0f7180d3c8e2af888a9e431b8c5cf84fd114d1e3e3c78053135907ae12a81ea9e3f2a845328bbe9e3b08246e3c98f18561b8c6e3830c9e3703142cb4f198d7a3c5e2ae89569e2b08941108ba29e2714f43fe4f118bc6164a787c4730dd93c361d38f0b840a0c22694cd291e1319444254f0795760dac5784d298d8a2134149828d0de61dac3b784890a6634a2128c92712fa09441bd4f0588e607f46864f03911e232a780c22f1dff07b43774efd83fa1bba77dc7490ddd3be61fd8bd49def0dac4154ef587f60cca779c53709613bc629e87910fed3bbe36187450e213bb62b2848908e13bae1ff83fd177d3ba635889569dcf222c47c82589dcb054c5da4ee38bde3b6a770c8c311512a6e54d80150022004c4bc4edf92420cc276ec2e512ad3b6e1b588269db31dcc5c04ed7907220fc5af4ed592ae2782769c62110953b46269888b12a13b3e35789569d9b0d341ac8ad493e70e8c4f94ecb907220dc5864ec985d60cc2763c25f0ed93b1622f85c29d873a9c23585c29d832c4c59383ed06f93afe4bf877713653af608085b29d770d341b18aba9d732bf43bb8af89d6f06d40b74eb586c6010c1254eb385760afc0fd4eb1845a1c62757cb670eee2de2756c26d0ed53aae29887689d5320cc4178b129d4f010401e85c29d4b06e408d4ea3906220bc5ab4d898d6e3622750c0870a6a045c2e14e9f87de0fec5784e9d836a05b274dcb7d0eee2daa691cd2316ee1ddc5b24bf7805a2fda6f3cb6b16ea379c5824e99805a00ac1904e978da63a5617b88169d2720cc4168b1a9d23159436888169d1f36bc19a4e2383720472022c097008937ce1ae83451575348e3ba878116c529ee005800d05fd29de57c8a4b15a929ce562810115ed29be2cb81930b2529ae17c8567102d299e41888331619298e16e8a5f85121daa521c01705f2290a52dc78115c1295e031816c94a700b40158324949f010401f87188b53255c38085a90669276e0f789da9497082460b4a478c0a1da2521c0e5147b0c8418f8293042d28ce2b184e709be1814247859293e70b941a889ef84120c224efc4e708e1276e145821493b32e6c362848b113d275e3668d22939f15ac6f9473d8b961cf200eca2b0039271e50b89c6938b284c4e249c3941e270a4e0ca07138126fe51989be937728bc4dd49b9946e26e24d9ca271365262e501898a931327fc4c44985944626124bfca1f12fd25ee505897a92f3286c4bc408b93f6022a4bac9f912e900ee014803a806327c40184937803e24da022c0290089022e4f9808a802b005404540138026022a008c01101150076537801c938f296c00e49c594ae00724e1ca5300392706525801c937f29dc00e49bb94e600724dcca7b003926ce535801c9317291c00e4989948600724c2ca67003925fe531801c92f7293c00e497994be00724baca3d00390206040801c80ff01fc00e40418082007201fc03f003900ee01d801c806300c400e493793de0072041c083003900f601e801c80a724dc0294009926e002203bc98500ed224e4c28892915726cc455489593662252447c9b3111d222e4e3888a9187271c46148f793b223da498c9d7126123d64eb88f4918f275c46348e9939e23a24abc9db1c4507ae4ed81ea8163276c058495593b625ea492c9db1249239e4ef88e6917b277c45e48b993be22e245bc9df116d24fe4ef8978925724fc49548d5927e235222ec98908b922be4c488ae928326244bf48ff931225d2156c9b90559203e4e2880e91fb270c40748e9937e203a473c9bb101d22fe4e0880e8d83262c360452592ae149245ec9550a4911764a0845c855b23fc15648b991fa0ab20f5c8e903d522de47381ea816322f405848af917e02c203bc8b900ed22ae45b807680a722bc02948a99152014a44ac8ab00a5002644a80089127224c004488f911e0022445c88b001130163698c0484a320f41284c09805e302249ac79b12692f2639c8bc89a4700546914beb806a2faa5d2c037174934fe1ad8d3e9be700546f948a38ae2228a693c0411a4d39ce3628e72996f1adc65b4d318d9e34c2085c03502150b4604982d0838f02440e341c58122071206cc02301b1036e01180da8a8702542a140d78046035a746c36718d127b602089ec9a4b00bc6924d1f805e347a640c03d190112c602084b0896b010425a44b7808212da259c041096512460178490808b00ec022454b813a152a077c02b01dd03c601580f081e700ac07942dd81360b7216dc09b05b50b7e04d82de83af02640eb4c038082300a08bc03d022d046e01e811a823300f408c4235807e08d2117c03f045d047601e811c891b00bc24640f5805603d210dc02d043508ce01f8232846300fc1184493805e124a247c02f091d12560178494842f00b410b4219805a086210ac02d042937ee2818dfa87c700bc1f14e8b8baa369a744c06507d13a1e27286169d0b12bc38c4e8383aa1aaa61ec6a70d4207542f949bd93b626f461e4e8189ca1da273fc4e50d961f2c3b44e7d86822f624d2c9b9134939ee71a8b3a9cf3087424b8714921f273c4874e778306111a73ac25d058539ce3b48e718a061bb2737c1b5073139b62ab8b309cd709941cb48b1916201da734c4d90ed1)) (q (ReplayFast.packedGroup 6 0x128439e86fd0cb21e444318a369dd3285c3238a130016003c006863712f21884409805f005a209c2f8868d131242ec41385c9217a196451b90b91dd142f62a784810afe258466390bca18b003c006800b0e8a1d1c861ca1f21831dcc00e5097a12e213285fc5c9217b003c006800b1b4e270285dcf79143d42e64338383109942de2508ca0a16b102c43350b38e0203fc78a50b194461d1c857c781003942b6638857ea157003c006800b0e8e3e444c250a980ba016c17a836907ca294a853c48308f62ed2852c813001e017c0168f78a1471e04850c6f3143d427e35b8dbea13b14c430e509b801e00340058a7b0626302c7748988a13306cc20a5097801a002c1ea83c505fd425640a85e11c313ba653d8a0b140e0b84007800d0016294c41383d50b92283c1f683471dd219548498675138d424e007800d00160404199891f11fe369c7a88557138a35944bc4ee9940e29ec52983d5141e0d1c50583ed104a209c17088630bca17ac50b8a130a9e04041998919123e23fc71384a114461d143e48a1f144e20f4774509183ae1a54847c1ad10cd40462ef9010a11b089c35c8335020a222a845c0eb063d42262d890879b761c025fec4a10e5e010c3808bfd098d109e113810109421cbc0218e2712e625dc44688d5124209240978427066d421625085d30086389c7ec84c6a107128c2528ba287bb0f6c1ee8066981f213442583db07ba303a66ec84d10961bbc0ca8cdc884725844b58baf11aa0ccc211812a9e130f3478450819242203a7fcc54f0b9e3fe283fc54f0b9e034c4b48582a0fb266c37f507b86662f3e5e78918a0f30e64146839e84af0a840f18256a0ef202c1844a338ac6409c3198fc10c3228cc30e5075835e075a5d9c20317653ce63658f38a0e71ad41738956a0e32ebc473833306621ae407c80fd174941be1d5862520db0c2c638858098d30d94634506b8362045a834c6cd0d9e26ca153c333054e0cd2833c559093216c2832c0c705d20c2a651c5950b2e06546514bbd8d6e2ef2831c6eb0a19418600980150079417e0ea8148a0bb1edc389505b805600bc2cd4d038a8e340a82cc5c320af14d44f650558bba174c5a65053861a31ac7d64ddd89163772828c095011e1322827c659168941362a486aaa0970b6422450498aa217f2823c0b301dd411616c87fc985b30b418550438b9a3d4213cc1dd04f20962820c0d30259322e1528b9e8043008c0108c8b094e3e7c4fe503f825e40f646a8976a077078c122503985220b7281bc77516f140d60a9814f01b140ce2c1903198f623f2817c1d50d4940b61a98d3aa057382c2cb86452053117c24750278ac618cc2ca50258ee62d2245dc8bb0cc9408e322848ea04331c42c14f579eae36b280fcbdb117d4076019803714c2406e104824680b3026404e80590d4d40667b882091539405e0ea85ed0c8e1a92806cdad16ae289c6854dad9a561b14806405780ae36b280ac02b005e284c323859a80af026404e80570d55404e32390118ac21652807c63710954036016802f0de534b62a882e5019a054c4574a1b9a5a002c50d86370ad2401c30c81cd02d9402e01c80350b614026125824705360b42803c6370cd61a92802c05312bd400e29e86aa9f2f0b941d48f96a00307342244fff9aca2d627fec6230afd3fee1ac835116553fe606985829fef1bf440485ac853f0a7c15482489feb0924123827d05a13fce1138ec89fe311847f7c503091d3fb63c08b6a9fd71af43c64fe98aa215fa7f3c4991fb93f96050810a9fc71b0c3a74fa383d23e8a7f0c5030c393f7e1ab8d3a9fbb15642d64fdb8f022b1a7ecccc712893f5e3c588a49fab17a44144fd38a9e16b27e8c52f09d53f0e7e186169f9f3d045b84fcd8de63f2e4ed876e9f932de43588b669f8f1b4c40b4fc5836a030a7e1c1b50c393f060c280b501dd3efe0c285989f7b2bdc77c8b549f77125c2634fb983fe0c326abc2e50752355a7dbcbe50e053ed61ff83fd173d3bd61758ef49f672a0c00880150026262a7d8c5610b2d254e269895300a628e40044faf808604ba0cfc1a5033e04ba7d6c6af0e461b8a7d5c01313753ea648c892506f93b8677080d89f4f02842ad85ae9f4b1e945b84fa38eb609627d0c023004200040964f9f9226335c0964f0d9ada3c347cec1ff17693e6e24485929f3330ac72685949f2f03541874f958aaa03342c04f9397ca22fa7c8c6af17913e3e29085ac9f1b1e2c3c48bb49f171ac45724f8995ca1e545734f8781a204c27c2c6211b0d3e0e3578c0c9f031ad435988869eff154c2aa88869efb11cc3784f7b83ea09ba7bcc48d0de53dde2a78b509eeb2cbc1f68b049ee725a46c04f71811e024c1254f6f89021ce42bf8f6d901230327b5c29f0552091222bc45712ad11e62a984790afd3da62bf86ad08e61bca7b3c54d11cd3d965b2879516c53d8e593879516513d863588b489ebf0dac55d4f5d8bd227fa7adca1713fe3d661b58c4e9eaf113c4254f558aa61af44744f538da6098c3b54f518a9e16ba7a7c2e507523d3606a830a9e9706bc2244f49802a004401f4f47808609227a2c6c50de53d0e02184c89e831b0c3a186ee9e43082435787b11e413cfe2988dfa9e7b1ae479dc6bb17453ce63db87109e6f1d143764f3588e62e5a799c3591e1b0b947864f31861a15ee404857b0dc5) (ReplayFast.packedGroup 6 0x43a686c90df801e003400588ef137621b484b89bea14308248504bf7801e003400588ef1376204c38d8bf70e6e287a86cc00f001a002c529898b141e43641d083b5109a26fa86cc00f001a002c47789bb14a6262c507835521b228dc75090df13fe438c87290e78116388453d50e58cf22fc2871c02b0052072c0db813ea1bf0034005800f13160b8486f886317e21f1c04590e1882629ea86fc00f001a002c32a8675142e36644e050dd801e003400588ef0bae26ea86cc00f001a002c4778ee990ea26ea529cee9146e43647748a37001e003400588ef1376294c1ea90db90da26fa86cc00f001a002c47789bb21af21d45074ee99dd219d4774800f102a219c43187bf0f8e1f1404581b721ab12cc2e34ee99dd2003c006800b11de26ec5038a5307420bd450582e1102a27e44f8802b0052007c02f8a1721aa219c43187bf0f8e1f143dc89850116289c2758199081e06b40db81b3107a187c507813f12f20d244c48557020217541998919123e249447f837b06fa16c412a825302a6420a86aca171dd2281c015802900161954711909b13fe051434a813ea1a71f1c3e2808aa137003c006800b11de26ec1708815005e00ac080834f0666247c47f8e8b2086155c4e28979212b18cc2cc4ee9940e0bd450583eb07f628dc750c86510ce1f1c3e28c798cf6022a477cee911de280c17a8a0b140e426c63c83eb07f628dc43288670f8e1f14344808a98f3426c63c88ef1406281c17a8a0b1dd24254509800f001a002c41288270e361d243a385c90bd2287c4c2898906963a8284dc8ef14063ba4007800d0016426c4e190d18bca335284dc8ef140631e452982f500b6017420f83e5213628dc007800d001642a643b801c98f33ba42f28c78a14b1c447c2c7150f8608ba750c043090237a635782271d922474446894917ca092426486ff058a14f46f44c7990461c6c4778a03140e0bd45058367141e0fb4007800d00160da44c4831306763ba484a8a1305c22054750801d1f0a288c61c8a1f0bb2010c240887d137e213c310863712f215442bf896112ce2ebc4a4833318f213127c2c8ef14060d9c507800f001a002c16788230e36281c17a8a0b07da0da44c4833b05c2089c198891d111a3d1a750cee9102a003c3a38ea09ebb1acc35a88829eb7082482948ef9dd231140078ee9212a204c02f802d21763ba44778ee9212a284c2ce8f5d1eb6176406984810e36002c006800f214a26fc1708f85041240862408c0d061a20248104f5d9dd24254509800b001a003c85289bf05c2283c7ae90a9145632ac8654f5d9dd20cec1a98f5d104d42ae4b485869f0b0b844ca899718f624541858f850b0d42a63f186d50016003400790a5137e1d2c180881300ba016c007800d00be002c3b989b3109621341ef83890ed61dbc3e5863709d1429677490951426429450f90d30b3a0b84007800d001642a41da89c31eb6034c2ec884921a142a677490951426429450f90d321520b84007800d001642ac85750a59dd242548524ea19d4217042df8c81010e12ca750c815001e002c7508677096632042e150d1890243442c350d3860e3ba4007800d001617a41ab8988a153333c854891117b6204c5fb8a1f1dd242545098481001e003400582091f5a1e043bb8a23145626cc867c7b70ed61c4c15b822ea19317a441150bd8d661ad45da50a990262fdc50f8ee9212a284c17090a901a627fc2f4882906d6283c1da89eea153204c5fb8a1f05c23712774c2e1001e00340058a17217a4324509854f2152262c77489890b9e034c8678a1f0902160c868c96b122a3712867c00d0016003c854898b2192284c774898901a6285c2e7854f217a204c017802d0de21d144c280430942281c0808e27207b40f409650cd8942010c38d80d30b9e153c488890b122625246638c7b19ae131c6a285811a1242c629e86550c4206fc3534f9f9f3e0c32774c00d0016003c854898b2192284c85e8ee9137e0b842f88c0b06d6283c1da8823219642c400e50cb8e9242ac50f50b198160034005800f1dd226fc1b5887d141d42a6774802b005242c44ff85f121520da482f50b1a19242c450950c9902a17ac70c50b185c2285c5038101217a0bd450590c906ce283c1f68333123e23fc490800f001a002c77489bf1066153c2e7880f0b62125c86588232162287c3a284271309432e007800d0016281c85e8a17102620845fb8a1f084e1ac451189b30e221c543e6822ea193002c006800f1dd226fc17a8a0b1066281c50b82e11026017c0168825104e17ac50990bb2163153c007800d001642c435784a1218f23f485fc8ff1c4d42f6005800d001e3ba402e805b067642f450182f514a6281c1f28cd50be20d2c4c450bd86760d5c60589fe9dd33ba442550b98942376a6ccc54f0b9e034c6cc8da69dd3191c5098a170016003c006863712f23ba48528a1f0676153c31082e10b9612042bf8961175e331c85c88230be21a344c490bf0cb228dc43383eb17b2281a85cca170c8e284c2e5800b1dd2429450f8621005600a441090b90caa1a4485e89ff1c46050285ccee910421c6c3108a170c8e284c2a785cb0016003c006863712f2429450f84812172288c610801d218e1ac44d98d47146e196485e89ff06d621dc50750c798e608244268313140542e62a785cb090215fc4b08c110d5e)))) (q (q (q (ReplayFast.packedGroup 6 0x44be0968d710669289e017800f001a002c0168d0d0dde31144c286ad0d8a285c513854f0f4a255c688907d844e41f2895c02f001e0034005802d225634346228985142e44b611384a11ca544ae007800d00161d2488351298a5e171a880d0f3225228ba7c6c00d0016003c0168a1b21e628bc746898b140e0b8c7c68997122a0cfc104830d01a644027c6c00d0016003c0168a1b21e628bc746898b1f1a281a894c5f120bd3e3617189f913e2007c19f82090e72303481086b50d6603540668f8ca043082439c9020a24f08bc38c5125840a229a891c7ab1161448636186f2a223028c0aa50f7880603f419950f3a222286c007800d00163d9e09289be8dbf23f4407895718f624544e58583061a1b7c40f4d918ac61662497c3bd112a24ba50dca071d42282c7b38a1b1b2227fc51b800f001a002c4dd89bf21ee262c1a19119224224844ea8d1121e6207a890c1d5001a002c00790f713160d0c41c83fb05d627e44f8802b0052007c199833101ee05042e485e7142e344410f82230a9e041c082881f1392318c663912110be16b4290849917454486007800d0016447632c911ba01e25e288cc00b001e00344e285ed20293646007800d001626ec4df8a3707f60bac1a79119138a405432385df1b22285c2a68563020225e41998659123e23fc7455119946e002c006800f137e26ec1a790f713160fec175802d0bb6034c88d8331223a446450f8f41223f089c4c2511d801e003400589bb146e21cc00e511b923231b4615830b0742437442a511984120c3461589cb222f1cdc40f4a1b801600340078f67137e3a8451b8a1b140d44562f091138ac238627abc6af1bf1286e006800b001e43dc4c58a0b10720fec175910321d2286c7ab85e50be2444c50b898912f20404069804d06660e845e74f57801a002c00790f7131643a4881905f1312034c7ab88fd11ce31ec485830b0742213c2ec90dc9eaf43a4006800b001e43dc4c5905f1312034c88a89b31eae287c3578a231842344c10485d9061a31ac81051158d621adc50f8c391445444e50583fb05d6003c006800b0b9217942f88a1713121964849505f86d6417a50dd0e9001e0034005854f0aa2271c4bc85e50cd6286a874c00f001a002c4e285eb20293d9e5058ea1140e3d9c501911121d228ba888cea110da28da7b3ca37001e00340058f67221f21b44dd4f67a2060eac51b83fb05d6003c006800b1ece17942f585f1142e284c4c4810101a641ea7b3ca371072003c006800b220e440c1758823075600bc015800f001a002c3a490cb0e8e287c4e289851496165c3578f671215441e437801ca0bf00ac014905ea20b17c482f4ea1a20a441c750510d864210c41914ea19d422192885c921066944260808917922e369a883c40d081e19e404551059d42218a881c343068228bc880d0fb13fd43fe3ba801ca0df154483750fd886e1a9287dc36b181543e637e87030d722faa750d0ef1d4143c62508e26a1df103c875c67b10cd41be069906ea1d30c4c015802d21d5430e20788669d43281c87487c7057610343e887d521863a842a6802f0056003c006800b10ce43644e28e190d1a1662750ca2721de3a84007800b001a261400e802f005a1bd438d90e0a18743a43e88a27001e002c00687c7218543be189800f001a002c417883d137e43e44bd50d9801e003400585510a9e4362874ca0701161f1429c87d30f9e43a4007800d001600744c28a270f2243ba5f4c22721e22fa287cc40b078a0e5a87bc313005600b487ac3d5064543ce2e485d7202943c6189833b067e3a6450150ef8d6e00bc007800d001600b437a871b0eea26fc42683c507aa219c505898b07d6089c19f86ff21db2f9c76450eb86ce0c82750c00f001a002c1758ea1081625ea874c08b0f9e289c007800d00161f148614ea18626003c006800b05d60b8c4bd8a0311df0efc1cb4313801e003400588ef13760c4c00e887f1d42270a873c773144d43863c986b7191d437e0ea813ea1bb003c006800b0c4218dc4bc85510b0136062e68d80a137205484d50db801e003400586b10d5e26cc3e48a22a12f154469f4ea1a12e3a8286cc9c70cfe25e2750c00f001a002c75050a38816399a750cea1137d426e2f385c09d43003c006800b06260074409802f005a428a6b7c20b07620c2253dc26b0ed5294e1fa8330862729ec507800f001a002c47789bb062621d451b431394f6283c529800f001a002c47789bb00ba016c43d89bf109a3a84189838307bd29ee529833b001e003400588ef13760b84409802f005a436486f8a3714f61efc3e387c50f7226140458a270d6e103c43386890d0a285c4bc855710761bcc6b78a1e94f7003c006800b10c6219432a81bb07d629ec2068a0706ca022c4c486872136285a86cc00f001a002c47789bb102a00bc01585c90b2e175c5094bf798da255c36b857e94a7003c006800b11de26ec5298a3721b60034007800b17ee2714017802b102a191c2cc4a5394a63a8487090e7005e00ac40a800b001e00345fb89c50b3238643e2868d10c529ee2058a7a97ef4364409802f005a1bcc50f90dd001a002c0078a53131623bc4dd835917ee003c006800b11de26ec170881f139630ac4f750d9a1d228dc86c800d0016003c529898b074221344df83ab12f6102c710886510ce111c3e281af0115) (ReplayFast.packedGroup 6 0x16fc24b8ea1130a3ba41898823102e1c6c3568d7a9d430c4c43a8a2f10461c1c40b4e23940e0b8c02f8a371436283c19e83f5144603dc1998919047627fc005800f001a245c4e385e70a9a15a44bc883712ae108e007800d001621d443b8a2f1456208c61087490845288e02f8a37047627fc88c800b001e003448b89c70bce281c1718a1b141e0cf4189805b005600a40a087e50b8a072c0b78a23083621d443b8a2f1456208c86583a107460e644bd4a2380be28dc005800f001a286c507823b13fe245c4e385e71dd2022451b800f001a002c51190a8993b09ac3b84a23984212ca4fdc2c10835017e11d89ff0016003c0068917138e179c0159013140e0b8c33a886310ce3684160805f1376288c4fd813502263a8435449fb8bce27ec0158029028217140e58c02944708ec4ff800b001e003450d8a0f21c6434c43f801c80bf003c02f802d1445245e11d89ff140e0b8c007805f005a245c64e8f4d146e368471188631447288c35690db2175388e11d89ff193a002c2ce85f120b600ac0148e2302821a444254da19436283c503831300b6003c006800b07d60fb4433886512f619e433d866f1b41022e189805b001e003400586790cf619bc75b808b12f220ec41f89b312f6435e1358411073d288e2f888230e36017c43188670f220b045f48a2318421f4c045854b218b072c354505b801e003400589bf1436283c1da8c9d047627fc2f889171426281c171833d10fa28ac7b3d0cb10453d36007800d0016286c5078f4d10e226fa7a6ca1b141e281c1fa800f001a002c11d89ff193a16742f889171426153c171833d00be00b480789790ae620dc7a68985044e0cc448c89570d5a1abc85d4f4d8626003c006800b104643145e689b2993b245c5098a0704760b8c50d8a0f067a003c006800b1376173486b8a371a1e207c4e589c913aa30ac5d788a107660fcc7a683f1053a3d9c0e28c9d11c13d9e007800d001610bc43f83a3145610944bd43f385c60cf41f9810706653d3650d8a0f140e0cf417189171426003c006800b1376173411d89ff20b6343c40f89cb18560ecc4e48cc713a225242a7830113f227c401580291e9a2e7c24e85ad0b62145407b8105098211f423a836f027e1a6c86e8f67061143764fc89f1003e3e761028f9c9e9b286c5078a07067a0b8c48b8a13001e003400589bb0b9a343c40f89cb185632741d9c3b31e9932762e6881f139631b44fc800f001a007c00590dd07420ed41d889bf193a229a687c02f005a1c6c39a872b1a1d43762e6881f13962744615894906160c2406689f1003e43740ff8886a1bb27e400f84750932367426084f72249435e007800d0016435a64ec47d193a3672850c661093a16b284ac1bf0281416e1808a1b047627fc2ce836f212938664e48cc713a225242508d450982195429e86a0922f08ec4ff800f001a002c2ba85ed223226fc82d863312f220c42ab8e191436283c1da8a0705c60cf4017802d102221ec517891721420c2284ac02b0052002c848c14502923e360d5811c922f00bc007800d001600b448588e710fa28ac3798c210847287c35789848477002c007800d1436108c4dd823b0c420c04507805d00b6003c006800b10fe21d443d8a2b146e26fc42883df084b4394710808b082643aa11dc00f001a002c21189bb140e286c1718a0f067a245c50980d30bb63e344bc85511a7e16044b0896b175e2454185830d084a08ec1984f8d801600340078a1b141e281c19e82e3084626ec48b8a1310f626fc180805d00b618dc43a8a370cde01341d083df12d2271c2b4823d070e186248bc00f001a002c017802b122e25e42b19094922f286c5078a07122e0fd451b800b001e00341f6897b07d6108c4dd811f06023e342fa800b0626016c33c867b1d6e022c1cf82bb10c9417e41d86b711f9245e503800f001a002c21189bb05c6286c507833d2122437451b905f0cea285c2ea81010aae245a86ec00f001a002c21190d79376286c86b5091801e0034005865520be28dc32c89c70bbe444a82fc00f001a002c21189bb023e0c0450d8a0f1f1b3e3443d89be9f1b15d402e805b0c8e4054427886307be424443386a70822104c750c52d0115368675b808b05760e7a211ca0705c6286c507833d1d42285c0808da121d235847508a171b4243a42e780d3140e04041718a1b141e0cf47c6842321b935862a785cf01a635826d0ca071d42285c08082e31436283c19e800f001a002c4df83b51b4217242f58a1301a6153c6b0d07f0616242c4898cc719ae35824b4c0d30b9e25a44424f8d801e00340058f6787420ed442889be9bdf17646f74ea18bca368608f8a1b0602289e1b688269437003c006800b1436289c7b34bb18aa2173c44286591b41289e006800b001e00b450d90f3145e3a344c58a071d4228dc51389c5105a0b8c20f89f1005e00ac007800d003e002c88185eb20be165c82d9027131215342b0862112f2285c32c81010ba6010c6d3896f12ee30ac4aa895711aa248473185fd0bf604b409790f7066a116c05181c7043e2ec2513d0f3145e289c2e485d920be27fa513c00d0016003c0168a1b21e628bc746898b1d4228dc4168841140e0b8c7c68a1f220226241a080d3225619545138745130a010c113912f01ee04044e385e500b6003c02f85c10b8a34cc25985290d41)) (q (ReplayFast.packedGroup 6 0x42ca7fbcc11198e3fda88dc5cf110944662e98dc0a227158488951158d921bca889c5e10b25440e2b8856f13813c8e2ae8f22a203060c0b750f390963814875c3cd109943a62a885d71739439e4c8890f21c741dc37150dd8bbe0dda86dcafd21b31dd457f50d38faa103443250cb950e004c0088015138142ee3199010a1634274596887517114276436887b165d42564fe8a7d1159424e21282ed111526b602989ad0f19418636c9076a0b70394076816ea043158c84e8d36a02b29fc0098015002226227abc2e31ead3f76171833d06613ec65738add0e4e12846df879315c93d9e7a683310666089c0808ac89e9b2d1c7f98b0a981f11447ee400b8016303a784c00b1e110f7600583dc9e93002c8304cdd80163372651c00b19453c2e0058f4899eb002c67a4d29801634a2040c00b010101fe005807e807b002c01e40838016020a01fc00b007d3a9e0058ea68083002c0204a4f8016293a761c00b1d85194600586509c0b002c7024c1980163062659c00b19650f6600583d89a17002c68546438016190a5e3c00b178d019e00580669327027404c89929dd306540c4839a9d6f002c40a8eb69dbf140c2744eb78bc23a9a750c18702d93a6624585989a570a2c1374d1183161122687c6cb0e31343610b832299c7002c6954bb3890611ec5d94c7983ae1a9a63ac5b10a3e16ba5dac2251ed61bfa095c5af18f204aa103c20704022ed25f4c2e3138128de10182e7061928be080812a9457338c2c14a2386ae287e0698a0a94371b2c3e68a7a942f1f244324a1392b6283e0218f4307961312505c739090231d44fc4a0781fe196c7a84a038e4612842408aa683b7010c0ed49ff8776033c18849438aae250a4fcc2092042202c60649f188ee1acc37149438cb216ba189c5470fed076e24d84c481171f3c431405f8a9e255a02dc54f0b6100be30b85390ed100b606985e2805704c426381bf128500a60ea8442803f1d5c1bd400f839a1a8a006c1e503b60c22005c02f1456016c503800f001a002c00f89bb00521724511805f1406286c507887b10ea26fc51b8a2f14160bac01589ff2232343c40f89cb1392022c5d78ff3130900ae00f8313005600b402f8a030642286c08f83728a2736bc2d8442585de15544ab43cb8a26150a0e0c475176900be007800d0016007c4dd8a1b10fe283a00fc05b001e003400580291426286c507800f001a002c02f8a03062600ac0168321005e0074167836913120c8c1d080290b92288c50389f913e2007c08083cb0666247448f891b111a335c47f893b085e070443e89bf21d2424c688854f0086419c7138249025a147c10f822301922e8a1e5ca1b141e003c006800b00be280c017801d140e0bac4bd8a2f10fa26fa017c00f0016003402f8a03062600ac016832106d2262401483230b92288c50d8a0f140e00bc51b83f5143e26fc1e58a0b05d6109450b911d2125287e50d8871141d00be007800b001a00a40178a138bca271a017c00f00160034017898500be280c189802b005a0c841b48989005217245118a1b141e281c2f58a130a9e109a017c00f0016003402f8a03062600ac016832106d2262401488210b92288c503802f1a1a1efc50f8425142e04045f485eb142634442408d4d066e087438b84b11b4319e44314d4d8086246448e891f18da252466b88ff1b3a3d0c09790b11ea131e60df8d4c97d30fac65a44258bca00a602f8a031436283c503800f001a002c01482eb12f628bc4df887d10e228ac2128a36945f0c4c015802d07960c8a014c05b0051017641789bc80b7281c50d8a0f07ea368451b402980be280c50d8a0f140e0c4c02e805b0056003c006800b005a0c8c0148a2f1d3226fc1f2887d10e228ac51b8c21122e34447108985143e1abc5f4879110c619e463c4e9980be280c189802b005a288c007800b001a0c840148a2f06d2262450d8a0f140e43a474c801d10ee28dc75088630caa19d450b85cf21253a865118029145e286c507800f001a002c00e8877146e208c38d805f14060c4c015802d06420b3c1b48989140e010c7508a1f18722614113833119b60922750c00f001a002c00e86d50e961f248734e99805228bc874805f14060c4c015802d14460c8c1e58a0b001e002c006832106d226245038c21122e34444c28a1f044e1abc1988be91232247c3c888ff1d3228dc41c89570aa2446a74cc99f10c6285c32a90d91c47173c6d340299446286c507800f001a002c43a887b10fe28dc4df8a2b202a00a47118d0f103d388e5118a1b141e002c006800f10f626fc80a887f145621d451b8a07139627245d78331223e022e2ba8313001e002c64286750cde4364045857312ae1ab440b4029801e003400585db0b9a27fc4e380290cea434c4314a2380be280c189833b1d31245e3a488228bc715443128580884703dc84a43b187623c2a11dc5e31f61017e11d89ff140e0b8c50d8a0f067a003c006800b122e271c2f3805f137e0ed443d887d145e28ac88a8f67142500a62f3802b0052072c089814080bf017c51b800b001e003448b89c7144619ac4bc8837047627fc88c85511436283c50383f50bce0b8c19e887510ee28bc5158c21084626144078d7b844e3b7a511ca1b141e281c02f8a3707ea08ec4ff800b001e003448b89c70bce0b8c19e8a2301ee0ccc48e8be51c46) (ReplayFast.packedGroup 6 0xc9c48a807d0e020cc419a8bb5048a0c241868521034a09fc210817f116233aa8fac2bf045d32562f28c94a3e70154322864900cd47c631d861ca3df47bc5c4883116bd47be416883716b947b65c0882d170547ae3b78769057609ba8f4c0550026004400a897aa3cf0154425884d07b638128f2c7690eda1b4c8f1c2b904dd478658a883f16b1477e593887516f147768588b84a3b72c1c43a8b16a3b301544368ce315d5342e02a8d0aa3af089c3978700a3ab12842e990b91b7616ca7e2c813102206e47e251d38a5e119c27451d18036138c13851cf80aa137c033863902ba18628e6c2fd05f6262a8e5c7d510d545f60d8917ca3931d0c38951c78bae1cd424084c0a38b058c1ce51c384ca1daa3fdc2b30ff5465e8cb8ae6a3831e945725197a32e2b828dfc77315c146f60ea86a8a37723d44525093a126255a888c6010bf6068c88851b98b9230a28dbc2d50ff946d63588b9ca367103c2068fb2a3630b6422651af8ce619dc7d951ad80aa411470251ab80aa1fe43fb82d90a9238141ec8854a35306dc06151a787f60bac19c410f821e01fa8d2c54b0d41468e0e686a4a3431fe48cfc28905b5467634b87fc815b02b40aa519b8bca16fa8ccc95713c2217a8cbc78115d5465624085cb0a9e35148c6896ea3272b9c8c8c86f15d9463e24085cb0a9e1abc2508721231a25bc4cd8d4510b21bf28c6cc6d108a15fa8c5c77715c9462656b82eb15a9461e28284ea9acf0cf46b3518584122c3a8c1c1b70829460630f8617031205b28bfcb150f022c3a8bec0bb02d9459e02a886722ce218a7a4c05500223d228bdc20918bd45e608985c0a2ef20ec8bacf931bb545ce0c883e8a2e30ae43b5516f8d0e022a8b6c7d110c945ae16087da82570b8c2a7810101a6173c1a08bd91232247c6368cd711fe1604310812a979f2f3c5ec516980aa004c00a8011137d459e0db8c02a2cb0afc6c95163968a45645a74d9380aa364a8acc7770f022d243dc8b4a9bab37545b450e18e524382213c5d3084d44c63689130a2ab15848ac5151868e45526ccc2e31b311f6602a818500cd1f5e3eb80890fb1424e405909293f31ce44fc4207804a081a5d9c0251765109e1a28426a10700e48414f2f804a3cba78ac0371e2945263959148a2971e4c8a8513189aa44c2501c5cf140541be172906e97fb174c5fe4d998682366278fca211e3d281e2e78a0687630d441d84f1990763c62755c5391d553ad63a08eb49ac71adc6b14ec390223b0a85cc72721713ac63678eb09c5320e47144a3f8da628fa687c7c91a1d404e2ef90129f4709ec7d14eed8d8e3bb27bdc2b71ef501ee297807a9a5707bc695506b817641aa834c6cb20d13c2e5b6877516dd3b663c08b6e9cfb01540098011002a261252dca5b15cd375e02a8013002200544e14dd59db22dea6dec055002200540098a4e91a701544694d9380263c2a6c6c8d512d521461e288509aab07f423986f49a9f272c6158d6c9a970bac19a4d4187f63b2268dc0170422306268bc3b518bf0cf46ea4bc185f6205a55bc0c706192ace0f68714955f005c0774aab80862f044cc4aa38e92311a54fc0d306820c2a54bc3f51fb92a4e0fb822e951f442c4d14a8783de085a541c0c5064929fe2b48c5e94770fb46c649f785c60cd24c9c33519b6091a04ec2e31cf9026e7718cd501dd026600c80ee811b3d6408b407d8d5e1bfa03dc467096501e61da82e3061501662ab86591a89015e3ef876a80ab015402c8a931bae2acc04e809900f601e403e80570b9217ac2f685df155e29fc54b886d10f22adc5558d41011a207c4e48cc713261a9c54d86550aae364a02ac059152618cc02a408d813a026c68b40599bae2acc0468059156e21b402b85f1155d2276316888588fa15fa227c349066d025e06280f7028101660468dd71566015c2f88aaf00b221e45554059813a026c6a7809d01361ff4046805700b212846a5871b0be22abc2a785c9013a026404b8791113a36fc37e8655133626845f286a718da23fc4e886210b62207c2c080f70676031409f408d811a35542ba80570b3a17ca046cd5514fe375c559809d0136026422786a70caa221455b886f1556023440048858caa153c2e7914b150e369c4b7897318da2f942bf888509022a0c54f8a3b154627dc3a28aab104a21f468d4a3b894228ec38d87491556089c84287eb0e0528ee412833b06ce109c54749f7813a026c3df8dbc930f1d14412408d8e36355453f85cf147602344fb87490e8e2a7c5518a03094242cc4a24667912e261c333516181fe198c2d74f8f8a463e3a5eec57117b9457e1088322a27f1cfc633c04306ba319a6aaca971aaa44fc557515d9e1e15fa6aacdd7156601646aa515b83fa091a8acc8150ada455e0788322a2ab0fd45ec515389ce185a8a8c7270d6e44626ebcdd710951f9e3f384c0a29f11ac259514d82d60e728a5c07b00f201f4312866f153545262e88dc0a28f153c6e0514588ca124a8a1c16b0c394506232848ea27f179402b4059952e19d402c513d92ae24645ec513b8ac6205a7dcc2e71f7144e60a481470166047289bc6c31e1d44d60758594a2671b8c405830ca263121c3b4853708e13fbe5cd8feea2572bbc58d8df11625449600c80f0a23f0bd418e911d878e0f2403350b39822331c7fb85ad0b661ebc40485590ab6))) (q (q (ReplayFast.packedGroup 6 0x2b9299ac82d106a2dea999c4350ff94cc61b2908aa65f2de45b3877717093e967d28b78a65b2d8c3d28b6097f319b45fc932b0036123428187430dd61b2417d80890c360e4c98a51dda13a4772995c01b09214ca674d8b88a64f19b430b532585b61ff2991cb6914ea2ac45b98b0315d609fe171827ea6431b3c40b531f8e0612845a4531d96962e0c5b78b772632427e3d2909ea2972e045a78b7b16e6452c568531989422dba98ac23503f536ae6d58b630d6e2d82987cb8310e22ca2810c82d105e2df25fcc2fb20421b2489d866d17f140de81b8b7e97f3408498786eb0d922fe417d801b091a4c542818a3f0c361f5c1c9870b03f54c3e36482fb1c71408698e9021070e4c3c2729318a61f4c74810838710a64c3a98ec3e3147e4c6e425930aa633214c9855311966a2ce43b98b3aa04b40945a5523395961dcc5634bf98d064c445fc84d724654c4698886eb0d921a0c17d808918fe08d40fd839317c6186a98bcb81165a21fc5c253158dd61b2417d801b091a140c283861b0a760e4c25a870d03f54c4698893138d06158c5f18616a6230f8c987ca3f26154c362b18490a617348c6ea51bf95ce46fc572530996ce2dfc3c08b84a60f141c24653058686432a981c08100fe020c4398faaa0e3058c0c8839c9e7b41c447384011e794c065d28330a5ff42bc4bf51c5a23a471297ec1b703620e7a97dc1b10176047297ccb730c4a2d5297bc4a10a9e130462b88fca5eb1df478652f384120d4412352f18676207c85885db06ca2b4a8a9c56f22a54bbe1fb83f9173d4bb61ad8ce6a5d7204436192e98b86170429a914ea5cf08943d486fea5c707542f3836525c6113416b82d925ca1a943548549008a019c0c98148a5cb19dc339928ea5c70d942f381d524b6152435486770ce64a3c16b844b25221ff2947c013251d4b86283850b0d5545d635b9174a5bf158c8108dfb0c394b763dd87bd1e91467e3fe82af233d427684e92db965621c45c352d99b3a15fc2a88b42a4bf019c92d925ea5af098c3b741718ad215b40c48d3302e2141451f52d58dfa4b4e630881ea5a30bcc47352cf8f9221aa966c81705ee0be402052cb8b7e170425781131e914b263b98afea58f3b941be52c581d608ea961caff0f022c0a772c14f1dc94b0615e822ea57f1ddc58152bd9d722c0a95dc675190949169228b48a5732c4c95bc77516294ad63e38864a567122436386eca5631dd45b952af8b2e29bc07752ad967e390e7218b34a5571dd45754f7d9efa160a917cb4b245e2d12954c4ad00814a9e4bf92a5a18226ca93ad275253e00f2948cf8725214a8e8b28714a5431e045c4529f895a1c6294ec54b0d553c4e78984c6a5370f6442a529990f22e0a94bc3d910994a369468b82a52b1a4c3fe52938d1a212a948c1bb0a720b04947c011002a26e27c3c53903760b0400941c383863e1a946cb7d0ee62daa945c7cd0f963d22944cb2f10fe2e0a943d0130c8e0c6442a52858eee2d82941c7bf10d14a0687f89b2a4ff12b42578011008149f600a80110026271a93dc87b16e50f2e26283cb099149e63c08b72a4ef019c2458592a4eb1b3c366803ca4e730640788061042d336666c812ca4e30a3c16e526f8a5212c2936c5ed23e61652935c211064149a69268b48a4cf084c37951cf8ce2473a932c2f905ee26e2931c71f0686207a930c54f1bf1448e3d69122a2931e9435b9148a4bf039c18f525d8c4a180292dc3d307a2019a92bd2570c3149662b18d3724af185c0b184df00cd49562b785711309494e2f08376a0eb1aac83a86a0a4a320f441d8b0ca49f2134425864f07b949363ba8b4aa4970d9c44c5249849a1daa923c9f30d5e090a779c7131de61c52920c2110de5488e2b0924124462d42922c777168949062b08c55169e159c2b289c7248221e45a59243a4761f1c3e290ef002549062b08c55247f2d3c91ec87b163d09a61348012a477218c43281bb0cf2103400952398faa219291bc775169148d61e183c100cd48ce4299231879e0f34033522f8f022d3a916c8110ed548ae425884d079a19426e4c31d1b920c8a914c7771691489e82d8322a44b20443e9886b0a6a1c62911c56110da21d45a78cb3163d48862508df8a43f0d14176821f14a5487619d83211d99486e3dd87bd0021486639b872d16c1447e39b8b6880ab015488f50f380aa43ca005c05500153c2602a8f0887bb01541ee500d80aa40326d6c0551b59337602a8cdc994701546514cf580aa33d2694c0551a51004e02a801280230154008401580aa0052328c0550ca1381602a8e049a0b01546824cb380aa32ca671c05519c5349e02a8d2687b301541ec464380aa190a604c0551811300e02a8c0280cf0154033521780aa364c00880150026010438b521580aa18fc31d8066a42703ac0c6818f211620542ca52118ba225b2907c18702dd483636386c91375482e02a83dd10993eae02a80151f55380e02a86830d0a380a752cb8307ea2ca22dec5bd1d4948266088baf23ae481e4058334a40b1a9435485090a95480e6ed8be70665480602a8675047a218c2098c0323ff16fc2e2856d022d447602a911ca3fb1dd45b651fb8a6647e62b4861f14fe185c8fbc18922f939be43c887b165133ae0598116997f06ec7374421997e3eb213fc33f044e1c8c35782090dc626344cb8c11175e) (ReplayFast.packedGroup 6 0x2c0c6f88b72a6db4f8420e938726d94e2ea00940f10de2c645bd8b03167e2d3c5b9938b15d5503e5bb8b1516962bfc5b78ae726320b9435b87a5281b0cfc650540196362df45a08b8315da2dd45a88b0527170b949c5532b95ba2b9c56b8ad515ca2b6c9c68ae2a5e34cfc9f0841d05660b0489d8bf308e65004978932b25314cce9ed8b88a65719549c7871b0e8619ac3fe853d2656452459e8b4d0b9650328a4c86d22922dea995d403281d4bc65f9913b267e5004a02874f0caa4cfc9f0841d011237ec5f9938705824f6489d86eb08e61c6c995941106ca4ccc29e86930cd62ff49788b7b1712452659f8b4f16e6153c8a44bfd96f22dc45808b4d159e1adc5fe52f190da2d045ba8b512806153c70c92f0a8230c945fc861ca8034f8420e93872801503659e8b1716f22dc45a6940d15d1503e58d8b7d16822bb45ba8b51281b0b9435b92f6a25744ac588540b8b8e16fca04c5e720d5501e3ee8dbca80b1d0c94c5403a7f22d027c4cf8915d94dee281846109194a6694c8b8926f62e12a00c6e526d94fc69e98616a67f44ec5f9933f0ac644ec3728bf327e14cfe9f086e5267e4fc27a6cf4d15e94ffe92d8322a67f15bc2b893d30cde4cfa9ecc84b27b14ff658b8ae905ca0df29fac29500cd4f669ec913b27ea4fee3a49383a7064c3e987935f10fa2cba9fcc5cb16a14fde5be8b8316a22dd4250854f0d6e1e4c6df53f5a7b247729f9c77516fd3e862508aa693fb3e844fe53f18cde4db29ecc66f27b14fbe9a08b0716162bbc9f6cb1127d7109c55e53e996722cc45798b3715824dfc59d53e78eea2ca29f2d281137d4f8e58f8b2521722ca29f0c0871bf64d629efc2e507460df29edcb7d0eea2e0a9eccbf327b215bc2b8938700fe10529ecc6190c2e06cc6fd93b98112105299fd33f0c354db640b86190c2e02fc9e9513b97e64db42b1937927724b7c0b5838710a64f4c30b913b080e4f6a89dd36d27722fcc96f816b27a60e1c429839126f24f6420d808108ca44ea5fec22717f94f763d2885ea7b310449d493d8a7b719b49ecc01527414f5e2f08ea6a7a737ec2308082a773212c9dc930aa7a34aa42e15185a30a2b5a9e3c56327a2186a8e0d1c115c54ee69b693792772107416093c705664a549e953cf90da2c645bd8b0315d62d3c5b982eb06861e942e884a1279e0c2a656cb7b16062bac5a78b7315a21e9404e8cad10bd4f56582834315d94f4e2b192df27a32fe42ca53cf9fee242a9e6cb23279721c45b553c9a50a2db29e3d36d278b158c04493c39bf6185a9e0c45f09613abe4368eaea77f2dec3d28b72a77319bc9dc53bd95f22d8c5b08b4526fe2b1a9ddcae710fa2b629dcd36d276f158c7f88616a76b086414a53b38a9e36fa9d8c01100394ebe2b893ada5fe26fa9b6d36d07c64d64248856f264e0052887c9bf221e26e2953c011254d2ef61138bbca7571dcc58a53a98d06185c9d3c56f0ae2020a9d2c015274700449d0cebf22d14e7e3bb897e94af00540088a5709254e762509260a73719b400a801127334a3c8879168a72f3a84429536d90964db29cad395107220d45895395963620f45be536da6da4c2a94cd299170e21bc5bf4bf9816a2fe29c9c92b101d4e4643e8b1ca71f3aa458c883d16f54e36175938b8a9e43829c4d03717094e1e2b7857101014e1641384370d554dc65b58b4116ea46545a8536d85820acc9ab87fca6cf175c59c535b8922125400c8a56a6af141c24a532b85660b0492d85070ff90f96031806507c92fce5f9932b26f2004c9ab936d26b64d9a9b6c6c90dd64db29b3d35717e64cac9bc801308224b7c1c38853080e0acc160801b26e24d9a9c1cb89170221dc596537d96460ed45705373841a0a529b8c7fd0a0e123a9abcbf326564de400982b90582158c9b886c90dd61dac9b98dfb25be185c9ab818710a617ac9be538196f62dcc5a78b8115a24dfc581512d96de2bfc566912d16954df600982b90d920b0400d85b71d6219543b582b30cde19ac2f686930ffa4e049be929990da4a629c0cb7f16e22de45808b4d159e4dfe08091d4a6fb2e249bdc873170116de2db84b0a6f306ec0d98d36a6e34d6c9b85377859e2c8a9bac1d300cd4dce2b180170b2a2fe496f5371810a4cac00d8017091e018c0b692dea6df0acc16087fca6b71b4c9b1532b97e6006c9ad932b0d921bac9b6801302d206ec30d8dfb09be12329b6c2fb057a4dae13381faa6d310442098012a6cf4ca46ea935f90de4c3a810d02126bd4d6e5f9935aa6cb3a4c41c8b18a6c70b048b8536197124d769ae8b6aa6bf4cd45c4535d8f022e0a9adc01b0922123436486eb00c6140c9abd35726b306ec0d9861aa6af005c00988d302da0ae430e881503f54d5658c9353961e1ddc5894bf9830a05b25f9cbf317f2021c044841ca6272d446c58b7497f34c4c5fc4c3b85ca30ea9a8cae315ba42e457241f78e3207dc40b4bf980362fe426b848ca69f1dd45c2534d828a051c0c580f2a6971adc37f53499676153c5a5534796721adc59b53458ad216fa9a1c7750a9e2d229a0cb0b0a9e2c225fcc08717e6006c00b848d00c605b45fc533f82da018c246533d8d06186a5fcc66d0c352fce17d8bf90ac62fcc5fc801b091e140c2b19326a67326444ce9339267736ac99b533996c62d145b084a11ac54cde37187770412)) (q (ReplayFast.packedGroup 6 0x3e340a2545796322e145818b4f15a20bac1fd8ebb18662f62a21cff1091e142c30b543196320fbc596541984122baa68fc63d1a3d4f5e3e3938b85ae1ff28f1c6830d0a478a5f9c01102d90f861e68cb50e990f3e1f68b22879b0f3c28583e1286250642b7846108ca4f5c6d28bf30dd61d24a21942d079a0054336938aa8ab2dbc5a58aff269242145665453a8a61e6c3ca8b6ca8a72dbc3d28b76879b101ca2583cd270551461b3831ea89f19b429d540d8a1618cc249438385c6503216fc41108160b7c1c18816a87f0bd4a1f544d8e92123aa18c3e1079e50cca0c83e10ade4f5c6d2846508c250c4a219298a8970ae41598294a88715bca23938aa8632fcc37583e1283215bc9eb8da508be11841e7850b0c72019ca18856f0c3e0e4c1c382950fea510aa24c63d26154f5e23284610ade1dbc9b18b9b0726187c0dd93d6a88f10443418014a88b09943b7538ba716187aa21c29526de1fc429d80149b4b06ec6d25441902e0bf417d8ea69ec33d845a2543f85f6086297fc8130da64bfa9a2c67f268a300c431543d969e2bac581809d15a14d1633f93449fc30bd47f0543ba6c609943b5876f09ca1f7aa1cc1b71e9150de1b8844c87070e3c1c18294a867190c755c3cd00990f861e78bf30dca0f849b1941910c23aac0dd8014a85718143b485390fbd509e3198d24a81f1b9473f8bcd0f924f04549871890c315bc4304cad902e3a5c17c807e90c30064273886087c32fcc37583cf0a160fac38d94270caa06eca0c848928564e54a1987490e8a0114335866d0c721a4431b868d002a019c15c82b3052a50dc1f084312802503c89c886f195950de92d8416a86b2bb47ef8ad2a86750aca0c9427079e18dc94c81bb286319b4347936f002950be43a8873165150b631c8066a85719bca135429967e153c5a75427879e506400c856f08c22182a12c5cb1b3930b64368b1b16ea2b4c5768b4101a60d6c61692eca847064c0ca8322a56f2c4c95b8b18a8330f3c3199418a8432c2c0808abca6a34d44573541f96f62d3c5b990b9170150760809202a8370b0443154199a4a0f3aa0bc4370d5150562ed85cd158550465f68d9c97c72f8c6fd5317a62e39be7378b7f10fa2caa9fac2eb21c14fc67378b2d10fe2e029f0c77513654f6659f83a516394f5e29c8014a76f45fc58c537980264a4299fc3ab074a2b6297fc0c300fd4a468b4801125fd2fce1e7863317e5478e8b48ebf802a004c0088ebe9d0f1ab438c8daa90c3218430f4da5810e06cc6fd861e97fb0f746d94bf3879e295e2858494933b06b43544861831206cc0b643cf97e62ff452b899d0dca4d8c1e78da50912158c9bc88611d0e4cfc041939b0e921d143ef91e30ed521862b18e8710c21dac1c788169d0f158c69b8391024d0f3e42983cd079e0e1403385030edd369674381bb14ae2ff44ce86e526c64a445f9937b27b214e46d2939aa52326743728a5717fa3a1c43093d90ed6183c8f1c38f024d3a1e52b8bfd26f63a1a7f0d11d0645267652b91e30ac6267442983cd079e0e1c7f08066933b4fc48f18a57276e4f845fe8bf30e364de499f86550ac60fac7f893d90c3a1e4429c9291072600548b4882d0ede4e6c35686cb1cfa217c4f1899d11ca4f5c93e53f18cde4eda9f0ca5717fa0b047f893d8a76f4edc8f1ca5717fa2fcc1f1935922863a1c8f193d90a72005424853d98ed21db440883930c39478e1608b9b01013a1e30b861b10220e4c3b74a5794ae4f649bc8bfd0dca4d8c20e93d926f22ff452b86e517e61224245866f0ac64d8c69b86171d0e05b42728061030e060c8f188530ed626fc9f089b910da26ec6d2c7491b494f8630b84e50f72152c35353d997fa295c372936317e64f640dd8eab002a3fba9eccbfd14ae1b945f991531fdd3a1e2b88e8700214f3e0d9807f0ae218628f2c9bf137644ee43c801c9fdf4dec89d848c94af3fbc5f98bfd14ae4de420e8bf317fa295c33793b69fdf2ff41608fef221d30b61728c2c94af0f8c9ac910f14ae4e9c30b8eab0a72451403291e494af0f8c52b80150c3a124c408913b80ca47aa887c2c11d8e47925fec84b22762ff4372910f0ac64b7c9c5c391102d443e5f9913b0dd62ff49c593e1221e1d249bd9143279e441c2b780150cda4f12883c9bf220e26e29e7d14327520054978d28122d1443e5f9913b0dd62ff49c593e125e24e6c5ee93c50ade443a9e2cbdd27e14bc620592f0a717022415c82b3270e37ec8a1861d01020e1c0b1848727e94cfe0088531228715c48a152f1a7c2104497886831c06375c43d9168a5e310449f08bdd27a64ea46eb916910f63eaa5fec84b27b24f8489d933f25e2122c5fe8749083a02242a585eb27092ff699f929922764bc4245856309124cfc9ec93e10dd62fcc239871b0e86107416082b301024e2c32a8dcd0cd64a543fe85950a7a1a5c06280df17fa0dc422683a1279e2d442e88c5a9b9b496c17c8dcca7174f849e2841ca6db41140334c5996f22dc45a68acf0d6e1e942508c5898b72e1c5768b7516a22b4c25092ed0086316a7d0cb6d16923e8456552f1a67e4f6489d86eb0dca2fcc38d92f10e921d149c783eb26da5044335938aa82319549f0841d011237ec9c383672822496c2438cd50102172417c910d01ba19ac9f4938127ee21bc9a4931ca6874d0c9a4541396f6) (ReplayFast.packedGroup 6 0x4f149e9c66f27353066692948b09221bac12f83cd27a6450c17a94cf104217c460c54cf879a097c9e991430922123403186eb22ae236473391dca99719b4a65548ba9161242a52c1690d0a5292a66c2f50d9e004c133839f0c22205aa65c01326d63acc15887fca99318441cf54c782d219c430d548b84be0f34375948b0e92532299ec38d04ce529499e94c6a9933a3446c8e6727054dae9b58012a98f1a14009548b84be0f349e988d90dd61234031948b2286455c8ee54ad8ba22d1a8abc2f5077e31a48ab5343947e020ca4e4e35a6924d0c71a549d8ed251fc3ef548b891a141ca3cc66f0d414f4e17a850307c6447437583971bc23f840b587d904ca09849e9540d949a2a245878b1104fe2bba12fc25f28f217ac813813b281a158ca3ecff128bd51e6248813b8276359409d93f79a4a212a90ed3f7168104ee09d863324394fee3cd8702a43b04ec245856304be1d143a486e5291648749fd94790bd651f42ca54798bd6158c8c4802f0a96165406294791a6e1954355866b03aa52b4896886f16e62d3c5758b03293a2b42896cb4b15ce2b342e9912ca95b52b45a854c5921a2b52a56cb7515da2c14569949d844e010c19f81010ba644baa3ec56328be4b7c6fd808717f1487609d848b04be1bac90e93fa9bc751fc0178de2a7f7097ca4593fa8277097c3a287490dd61b94a4583cd1ef23494a3e813aa8af43341d58fdea1bf153c934413b8a0e0194031937b1a4a1b9470493fb0276205c3a48745271e011438d854d0ad215c407994b502da047430d94010caa452c1b590dea297452c9f4886f1696172c98e413ba6f638243a486eb0dca0d9c190945f0ae203c4649813b08960b7415782b103f64e1a9e3c5f119a94cfe5b08b2513e62b8a90eccd506ce496c2c78324a26b2c941f68afa9fdf0c8c18e836901e1382640a861d1f8637d26e6cc6d1b39097ea13825e994337349ff82f71375316e1138e0898b34cfca4e8ad684bf212c12f43e18ad219ac30b425fa9160f84239871b04be3fbca568743243a158c9e3949518b62c5c5bc8b7116022d3425087a50d6e0fec17591dd1942316419f834b0b922ba489a8ace98b7525462d886d297a5184a2b54c182023bd2a4acb8716fa2dd45828b510d6e0d342e892d58942525290ec3e1295a1d0c7f7825f29161bac38d937b091a018c96a85690cd6186c5fc917d1bea1f942e385c90bce125ca60921d162e2de45b88b01159e1e9435b83fb05d60d2c650521da43a207c4e88be5298721b4a0954c1970e2df45ba8b05243a1adca4ad495103d4b5638d825f271e0f84a56874329163e6496a9313962e2de45b88b3d16022d341758df10d6e153c7c952d5891a141c8ee91492007195461e4f9996362df45ba8b0504de0bac11386b7262622fa62ccb7916e22d342508d631342315c62c84c10bda07548014c5b98b621b45b98b4f15d62dec3d286b70ba20d6425092d498b72c6c5c48b5115da0d642e883ab05ca207c62d89cb0bda3e62a5fc7f50895518682a9460a97b17b489a54bb8d6e52e62a794b78b964882a44c535096530d661a8f42a78f19ac2ef93c71bf614bc1bb5465864210ec1915399818a0c8a05dc0bb00793fbe12f80871bf64e647f74f759eea2c6a9ccc5631f854c4e5f293129fdf021c6fd848d0a0e52d27bbc3f5160d3d4e0d885c684df3ddc5a0425f87c21b947f7848b291652b437583cd1ea6158c01791dd24361daca34825f1a6e09bc822828d05b24a5634b844884df09bca3282d7252a165290dc7bd24364e6212fd48919ea097c5f94f5387c23fbc24594ad0ce234dc7a981a90fde1a9a7f7c3e1295a1b949bd848d1fde1da43b785070f7609a4a5ac6710c3606a435354b3830637d2017c4e5005d52c612f94af85a60a52a3cd47917f152b6a45929887cf0a441f3547da6f612347f787690ede51fc031801728fa021c3ef54aba4da0dca993c4e5264d52a65a38da71591529e5a48da71595529643594710c35528e5668aff2632389aa0ad415169a2cf42e78acea82b505459885d5158152861bf837d05460962a36c83328d9527e1e68866a8eb00440b0947500cd52761da8b06a9371ee4434549990fa0072a4bc4a714013fde7fb89c89cef061c73b549593a2524e5f291d686df0dbc09f54918942475aa47cb0b15ea2c7c1f68f4ca91b351457d548b879a399a688c1911a2152260308161010209baa43cb2907da2bfa9d5d3ab15e552161758b00a90736f47588a4ea90302cc01e53ab87da2c72964d3ab1625347e57c92c915f90f8668f930d07c151f60b682690a72186a1f0c3e128fa4a62961d2c315f151fe3b482bb0edd51f63379442a8f71f447634c25969e2cfc5758c2515a151e604287df1ea551de04287dea8eb1f44a39c25f0ed551c62998dfaa8df2c1c1fa8aeea8db0eac1bf539980264e62a35c5c301663a9aa34c6d328cf09a43b552d78da64b5a7a9c15d02ce3d4c033532580ca4c92a32c06704de038c040545f8c2e517c30e4ba19fe21d343db8ba09ea73d4c03f51899c1a46221f0d30d07c1518e1fd8af2a8bf06d45fc43e187c2347e68f884a87c30f84a21848f0a0e517a5cccb9910bd51862e88ac2a8bf19b4338874d23ba4e2ca2ec01327354e2e3e1938aa8b72d149148b4e9f1b3e34a2ccb1907f62c0a7c6ceb907f64d4a521c1491486))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45245bc8b71167a2d3435b94a58f4a4e6a750ceaf243a097c230856f00320f3430e8fc31d3a3a84337818327664772a4dc0c527fd50be59e854f1699503e1a68af29abf2bcc6af8ac0879f0f3c58753b38cda112416b8014a43b212c90e5289a5122e1c5bf887716554a26a179288a73712842e593b2a62b082456d521d84be11842b7861d02c63f0c00d83cd1d5e19bc8ee939b05ae462c9c585070d2e48d4224518b8e9a19bc00d86eb090e019c8ee939b246a270a8a5c3b517913c261c588169d0744741cb4b91a87e0e5a4e1c25d295d262e58083f516551c2e2a78d448c270d345c843e38ba22c7a1c6c777167d0e262b78fc3005e0dcea3f801484bf0f3412f870b071a212c1b98bdd0c2e452c4338389278a37ec7f882fb2642098404486eb26290e2612f82650a0651341e6938313160f0471e4373879a399c12f870b071a212c1c48f3f22860f8c17d837326624c2a1f4d40324390dce12f870b071a0dcc42583891e7e450c1f182fb0c3a058c7e183cd0e92513424880650c260e5c8c583e88c27099c336801287c726cc4df89b910de3c2400e4389879a399c1e6825f281e0e341b989c307124e0c30983e32286441a309c70b264e0e3412f83cd0dca1d14a4e937b0a06184c2f590270a960e6435582fd0316026a4e1c749289a3fc42488507228626fc4dc8871138617ac7418a32a62b1b9498a53d395fa2d246cc8acaa3173b8c07785eb0b293c263a4939e975b462c570498b8a065134272808113161dac37293ac87130f3412f940f071252d47f88389879a097ca07838d0e161b943a2802f0712049a4c5c7df0e8a3fc2429c3950edd0f8e30994a4871b1c2c12f83cd10a60e341f1898b24ae2eb41e093169d5f19bc94c43e390aa399c94c438d90a61c2c12f83cd27a60e3492b8bad0782526c8ee438d879a097c385885327a6503c75783e3228618747e18081071a1db442587b927350f8e28183e31e1248d433791dc9d5f0f3412f870b10a64f4c372884b0cde3abc8ee850324694f4e71e885527a62f744dd89bf10da526c4dc53d39c7a532c8a18fc301024f4aa65ce3d0c260e641cd82fd04d61d9403f8865273552d68a193aca94b0e6417e93aca81f28fc3098c189c7b0bec71e438985fa0e2402bc08100ad3abe30e838d0edd306617d8c1897433abc99448539742214c3a64ba18dca503c5d0544f8a5614e43fe540f84be1c2c5e0514b8c2e1864281816300cd38ee57e83f5164d2e86385825f278a3cfc8a18fc3010219bc425939a90a7097c1e688531cfe286c71d8ba122960bec1368013260705a41cf514b90a6452c365870b04be4cf49814bad8e16097c5d69256a67b0bf440b514b879a285a71dc84b0e16214c12f8a1b280a0f343e48e3b281d214e385825f079a214c8a584911fe2510c8a18fc3196a4c6c99e536b867e010c0808992a67b02049cd8f0910a94c6e3678bc0a2974c6c429c70b04be1b943a1914b10a64b7a986c26103f5214e0b5881707160bec42993e4a2971c2c3a1937b0c2e262e337884b25311c2e2b1870b09211d3e55a8a7916d62bb413f8b048e17158c385874f0ae2204412f83cd0e924dec4c58e672685262e425898aa1f32dd45a88b05165e109c569498b90221c2c2b186eb1ef2141c2b4874f096a4dec3a488150a9a097c1b983cd08e61c6c4c590f90fae4e0ca5a944f0026099c1cf86110d4e1a840ea85c91a7a452c5bb886f16f934f6a0f8d3d1849452e8c991e520424c14437914b16762d2c5668aff10ba04aa982cb83160a489617190e0a3cb2dbc4378b74a1f31d2437588151022219c43286831d661f6a4c5c5710ad215344c589bf24aa271c00e89b3094220bc88182e322e91d3e3a284908e174c342b8874f0e86212c8f2870b0e9d39167528afe8e9f097c2b18e4526f615a4a6385c90ae21534408837308e61c6c425874f1376262c040893712ea26fc0419255138e4c14250881f2206272c4e889c905c625245f28cc700ba13046a29211136614543b4879121f11d3e12f86eb0ac64c1c9bd85691096531c40a8811079a1d3c73394cb187a4772725cb2507ea2bea722c5711c8a1d0c42591e51c8a1c2e425856326f61d0c375825f079a28fc94c8815102252943858e4b244a4daa385c81510224cf41cf81fb0c221c2c4354e458dd615c42b485630a9a0dcc12f84730e364dec42594c71c8a26ec4e2898b0102020c92a89c70b964c1470cce19103d391612f856326f6531c246850700ca018c2b4881510220dcc1e6874f1c8a0fa4a658c3c9c8b20541cc86110d413066136839e86e7097c1e682f518320dcc2858591242a44747228fe0a99f0bd440b53bda77a2d921b9cc1906e617ac81380ed079a158ca5e825f29163fc424794431f860194283866d299e085c7469074a99f0bd40098267072e0efc83a548b85ea4cc6372881691b30bd41df933086e730642b1948b04be163ca679443091e141c0328ff11f86236417a94bd29a219bc94c94d7042e28f419183bf06e5535e337866d00264e2c8ee54d59646534e3bb8b26a9a3306412f948b0b1e1d34a67c6eb299b122c7f0548b9832158c2ca80e504be23641e6948b29a23fc4a218fc31cce533c33694cca607007498189b8a9a3158c2ca948b0e99533e040939aa91703b42b182f50916447403383971bc2099412e826102d2) (ReplayFast.packedGroup 6 0x3702625c66b00551f6683c921484bf22c448082d08057097c2b187e301361c6c3198c8717ba185c2c985990b9217b42ef80c51f821f640158ab514f22dd45be8b5115a61adc25083630086207c4e889d312922f9466b84c7098a1bf4973812d0a2e13d407f8c4a8057031438d886d16e62dec5a78ad10f4a12841b180431bb2268466b8c5700551f6690686f3042608443ec84db137552d63d28dbe916f07fc1738221116d13862708082a2af138400a43839bc20e7415c827084bf1c6c12f8bdd23ba52d461e85490a8e37f40b1806722ae0e0aa5ad1dd04be15a41f090b70c3201eca1bd06b0b8d33664368b3f16e62b441ac804325da034c66c51578426455aa02cb71167a2ba45808acf22530cfc1718227155542de2f3902e84bf026c38d86350c72019c8ee825f0706084c8ab912902d62ea21c1d1dd296a0faca4a914910b20e0c574886d15d50e0e1c1886d1d9a2dcc5bd8b03169e1adc17190b687072dc45bc8b4d16021adc2508382a253124c379839310221b1c30f84eb0a66151c822425f8c6a18e4033856904bd295e2a3941684bf097c17a821327fe455c0b588a3016644a430f425f8ad218d431c806714ae16fc3f2807b0c3e05ac12f8817072252d252bc6350c72019c16c92350d36179ca1b42618ad2187c0b5826104ba01042548e748c070a4c1cd425f8d8e1b2401e409b8276097c04d850b0c66180a1e6c7452615097e12f83cd10ce295a73ac56f002a05a430f4a57813618dc73a8a57280a04ee73a813b14af295c04d4eab8f8e21a269ecb2b076a2ba209dc09b0c6e0f34733809b0a16097c73a8d3d027615bc2308eab284e00641e6861f031205b4033808703524e0c9028821088e0a442254eab813618dc755549f9d3e3dd21b7c04506dd3aae12f949f1d5551565a38b4915ea462e113934a9d574a6469e813b08c215bc12f861f0032026c0c4816d0352142c033801b0dd61b941e68eab17362ee43f8828d08924772755c61f031205b4042850b00ce09cc8ee82d923160a5269ec25f079a219c69e460b902a182c83c4d3d9d561bac3728e7504be026c285847329b63de49bd80190ade117c30f818902d2019ca2294dd0c6e34f287cc26f21f134f60c4801901e61f5c022871b2042466c97d93831386005429d853d0d321a740a094551a7a21bc8f28b7d15da09bc98254dda23a0bd47f74d3d967e34f42e58b4ea9b7026c31b8eab2531522e34e84489d57097c1e6874910ce39d412f809b0a164dec246856f0c3e0624033948b1d5639d404d850b26f6097c246856f0c3e062403383cd296a4772a6cc22715e5535e5be94d190e22c9aa5ac2d9246a112422281d506e152962508702a91b09945dc4e839fc20bd41458e82a87f1abc47254318d6e1c028a2c041007a1712249c2d9246a0a5212fc09b0a16097c73a84930c071d1424a4493879a399c04d850b04be39d4a1383cd286245143018492a863097c04d850b1cea509c1e686e50dd63de4301c01b0c0a18dc31c866d0d224dc49c18067293a1f5c30154278e9212529f1c28d0edd4ece5ba8b7d165e2c1458d8bbd1d5f2f9c62d4ea1a46a0e6a301c2d3089208cc14682c284bf026c31b8eaf0cde026c285869104be19c4232801b0032180c1e68ea123ba4ecc8c5d25b1b653a8604d850b04be4dc4347863900ce0b543fe87c30ce2462a73ac6330135097ea13809b84be15bc230884b0136185a688c5eb0d49026e1e68e671cea026c12f846108ca0e2475083cd1a214e760788a3c9a234c2c9b8808908c215bc00c84870a964e0c688861c9d3b0d9c18e4d119d3a34440c188210d554dc6336867100293f0e9f18b269ceb097c230856f0c3a058c7e1809b08ca0e241e68e670cda39d400a535b96762d2c57f8d99159939d673a9382a6730bd41df8367266d39d673a930aa66f0e5c1578444a2332d245728b391596153c2e58a1e9ceb1bac24389c3a46a270c0334def85ae1122688ce771d390cae1c5943f0529026e425825f08c21194338866d002a51fc1e68ea10cd61d2432a856f0656026c9ad861c8137399c81087470e9215bc00c871b0bd6165404d86ab0fea3444994939716f62dcc5a794310f4a2e646ec409b8ade00642ca88270316026c09c81d69a23344404d432b84be118423286710cda0054a3f866b079a3a8473387470e9219542b7801b08e61c6c30e81631cea1a54a46849500ca085c19585778aee4dc45c445779b560e345bd8b3f16e652945a7438d90e22c8c58e8b1f232a2c92195c69706ea408432a82d703aa3a343fe8791265236ac991933913c6217c2bb880d1bde4cdc1c6898d132a30446638c5706563e862e585d915850cae7d094b5101a0caa6f7cb4516c2446456345779b564e74a659337131a26544738c7b071a153c2bb85791bde2b0a1c6c38d1671532e59a85d9158d4e766d5939d266e26344ca8c1111ce315c7d0838d0a9e52d65a38df115e94e7659a8b45273a2d82a46c375003211cc2ca809b03ae52f49919329272f21c4a6a4e7588c215bc30e816306ea19c433680150cd6399c3a3874908ca11cc73a881726520bd41c59323276648764388b23163a2c7c8c78b2486573d44195948c9ceb1d1c00d85eb090a1aac03382330fea1fbc73a4ea184be11842b7861704be11842b78019243a3a8430e8fc3272d52be3b98b28a293)) (q (ReplayFast.packedGroup 6 0x54ae0ce81c4a5bf3f0496f4c01849a3002a94c7731595549e4068998aa4b09948a65523856e07d4118552182d6020a76ec8391db9547e3b98b12aa3b19044254ee785423b9aa79c4e70101482e425864124152606a7993ac8c63014c4c08630aa370d0c6ae551984da07ea93ccb6f24f22d82053c0a701b14b4679592d111054c3617d930caa2f0bec1ce55158dc631ac62f4f4b83763d2aa89c2e3106a1abc104833f1be25446798899aaa1f0ae41cc550d85ca239a8cec2d70f7a46726cbc6171b2e186aa85c921066d542648c8330a05f17b4817550789ae1432a82c7bd1d8d540e91a8407089100ae015874c9e63263c6158f3112ad540600b80f0a9ff2c2c1728adca9cb02540478a950942131aa61d2352985471e2908517238d0c1618285829af31524a7245878b0e15fc06a8d78a9fb158c2c954fb810613aa541c1fd150553e62408b1ca9ef075422651a989be28fa1b7c2fd06de46a40084c4b8da2139c6258a7b1ce9471617a91c500cd18264088609288952562a49494a9eb1b4c75654f3947e38f426f9234a9e30bf41b744a58f5e129437e537384c64dcaa77c2f5223a530aa76c201049553ae91a94e984d63942a73c7bd05ae101c8ce8448a9870e641cb81632985539604d949493bf1b444ef54e3844a1ec403e54c384ca019aa4ac4df275318d42865313807200dc3804a8785162a1a97ac1a925c7060c0eb4f218f5e3c82932c90d15f147662eb85dd158142de2a480669c63175c5844b9396221e94589402ba01e00aa4dcc4df23d5261604386711bf9199635c86fc865f158c5c9402b80564a620a1c5d109420cbc718402b805604ec0a186c50cca26143798213042247ac2739265137215c440b498597122c6c362813b15da0b941d586f3170e2bb41ac8c4b0e3607f44ed83090ed630ac3f787bd13964a3c40f86710b9217748ee91bd15a519960a186c5005604ec33286f3042608448f584e7130a4b8c4dd4985827619940a186c50de6084c015821123d6139c8ec921b216e2612971c5711ab142de1fd871b069a089c76491dd10da24844ea90b7103d261692a8d591309486e8818d59138147664368b188ccb00ac0a186c50e36476433244f5912e257c27a4665962e2ba41728b8507562dc45388a2d26ca312c2fa8b01044e0fec19f8ec91232247448d8c2b124a2f944f18c1706164ff41bd81ff014609345dc876b0f22486c381885f0332128424f849b0cca223c4c151d980561c6c8ee91d910da2dcc58c82e506b242dc40f89c9175e4b8a28ac515098d4b8e581945917a942de2ee85d10bae2b445a78b3f0cd618cc85b508d87560b941bd4d7b8d7642321f0c11f0215050e015871b07c247740a18d7b163513d626284c709ea150a6bdcb7516fa1adc5c38a79156a107c3f19495160a4b8c1a6822715a61774021881f13a227244468be5175e091c12492e723ae4d2c764827d0a420fe412f41438e36050c5c28b1916e6530c581945913460d3411389211d91050e022871b10da050a616c66310bd050e58b8b7916e24e3c58082eb1be2089c1fd89a312420cc419c833b069603dc56781d50286051c2f3931292c70d3457743e18e3600ac4b18b8915da2c6c1d58b870e3647746bd94950ad219ac1f090b70c3201ec569906b0bba17142ef8c2c9af74e3c8c4863312c62ad451a8a7916ea2e1c58d8b8916fa2bb458293d516821adc1d585d719ca272c615805d084a3d3c2a992f492c746244b18ecd298621b44d18b73160651646bd4963a3122dc45bc8ae916022c5c19f8df1044e0fec4b1498b93162e1a270c4e127512fc63418bf0a9c3153c213545d89422d3aa19c6b723ad5016a19884a805743cc01552fd844e37c41718be714a5453617e914ca4bf15bc27384710ed214dca4e402b80564a62838c56f0c32185c0b184db00cd33665bd8ddb17010dbe0b58bdd20f24522015c09b00560dbc3628c4b14f64a3c83886c5189629ec947816919b230643014cd988124772301c6f313b6180c10a436f86de3364015525986ca497a66cc6c514f6312c338945c86df00ac3628a7b1896026c38d8cd91f560dbc838c2f50de60844a70436f8d8a312c53d8fab0de605a436281fd13b62ee43b794e309be085403394e505f63064838925925fa10240d6836f280953964ed94e3042a019c17d81950739538e149820f073a0bf44dd4fab80223eaa66cc02b0d8a026c66c86f304260844436914917ba454c4df54e1824e15bc2b8807e99b300ac3628a7b1896477443691d916e645a41ac81690812073464381bd167e03dc2eb8ce519b227240898cc7169e537e2a79210a9b7174493e542d902a0e7a53dc7bd14f5393e9b18e4ea29318d4a1650d58bce46f27fbc07b0b8d37be00a8f4921a9312e27287bb0ed100ae38d802b189619aca4a4c4b80561954810809b0e36312c7fb94db16e22de45a687a51bb22f944f2885f23ba45241f586330cda19c41df85631752164c0b586951bde3eaaa6dc65523ba452443686330cda19c41df85630b2645a434a920d880e37ba7fbcc4b0056195404d871b2292158c7fb8b71170a2de45748b4d0f4a1adc2508dd9133630ac31985930b3217242f680c51b7e2b3c4068357108e0c2a7fbc71b0caa452404d920d10da2dcc5bd8aeb169e1e941ac84a11fee207a906c5630b9218cc2c94dc18b96) (ReplayFast.packedGroup 6 0x128457c94bf07f6089ca858ac6aba709cc2d395d31616463c58455d18d5e5744aeec4a1231e572c5088a9114aa2b6c5608357149624444858be521662164a1f55d38e3652fc6afd5d30d5e12848c78af329b22b0417591d706962f9c6af50cda19a3f7aa85ce2702020d2ca858976abb72c7c56e835105ca2f22aecc8711639431e17590c6abaf23fc47e55d586ce496c54155d396622bd456184810bb237a29b5caf329b22b6c98a936b158152fe022836b03aa17c40a386a9227206dca5f55d196622b0c56e82e507560d5c5e455cf85ca0824ae6c8e7131a3032ae5c5cb0ba62b02ae4c4811bd1571e0ea85f1028e44e40db84469507120463b82e111ce26344b08c0d1506160a63bc481063e0c7406281fd18ed57165979577160937a602183fb069637a2ae1c5630c6617ac04d8592ab830e8c5e455b198da56c46ce55b790e22c8aa2dc48126753e3600c81169d7f3afc13987490e36169c5fc945b1f1a4a125fcc5630c66321c2f58d1117f216527c6d38f00be3e347cc5463a8c62c22ad8d5c10b05169e2f285690fca16fc03d91f680bf16746d5938f1f3256c447285a713362c6459f805f1605169e472899b13462f9449089e510be169c2a7918f12ae2be41758b0e8b4f2c2457994d905d60ce42d388beab63550c5c987a50a9e1284ad88afcab672d443d28b48ab1347045765571a65a2daaaa1cb390f4a2d029f5c08700c618d426b8d96a2c72c64596957916053afe04d957104e6218c3e38bf12a86219c3a48ebf0e921fbc3e387911b564e3c38d8415035a1aa42f89163250a5624406958f15de4fac583558f85d64af2942cb6d250a2dcaac4d38d0a9e4d9c9a0538d917e2f944725367963a55e45794ebf881e3afcabf4273a01e09ca96ac7cf2b5537ae1478293089109ce96a8deb262e00ac1398e671c6256aa139c27300561f3cac452d59bd64c2401582731bd6022c969d3171c62399a89dc5cd167538c6206840f2afe004c0088015227537ae1398cd100552fb62e68bed1b012e3e43d8b1c84e7403c139802b2b6e4e32139d5b30e3600ac9c6954304e64e3c58c8b4f16e62decaa88b030d6e0d342d4881e84e700acad9938d0e9a04ecaa1938f10f609cc5888b37168e2bec59294ad069a153c175957b10c633943f887ef0f8a272c61e8e7d12ae452420781cd0d5a112414986f284e756cc015938d2a861c6c1398b4926ce2bf41a6822710c6207c3c889d117ca5292139c02b2b664e34aa1871b0d6e09cc58589631c624b545774273ab6621ec015938d2a864e3c38d8273163e37ac5784273805656cc9c6874d0276550c3f1938f0e3655ecac788630f221fc43f78c3d229209cc7669189171e515459885d725a52e3e6f58b8f15e62a14524854f2b8509ce92d821304e5570e25086b7117e239c02e8df912922f944e4896f25ce1c0440f8c53242208fc0d384f49bd71adc1a685a91bd55636ac68868ab830604318558f8a9218d461e556f8a92496a9c6d5b3271e00ac38d958f2b2656e4ade95bf2ade21e45a78b3f271a2c0aab7cb4b15fe55bc59d85cd069a207aadfcb1510f22c62adecb7710f22deaaddc7db2a6156e65b7887916e50ca6194881eab674e3c5bc93892b6600acadbc13b2ae3218c3f79570ab6b0cfc57455b38056550c5a68b710d6e2cf42a7802b2a862d345b88b1709422c04ad8c2eb1f26475aac9d59310c5563e015813b2b1a563c3ed8868a3ef185c8fb861eab5f0bac54755ad82020d2c19a4bb381aa2eca83dc105019a41eaad5c40d081e3eaaad4c20f0de5569e29984eaab4b2dbcad1cb2918b62bfaad0cb6d164e316c57e559f96922f645654db380361b1c6d9559d968e1e4c5a553b9810e4ee2acdc6af1649566657086af15c5565e0838b9eab2b2ca41d18ae6ab2747ec8b5823cab2314dc299847101051f6e04380850fb5563e3199536ab1b18ccaaf558b91c207128e7d149239e185a8fdc53723f51b9e40986e70639556e362955aa8eb51a4a3a8080ab131b147405587842201faab7cb4b16ee55bc57f42739e8a1bcc1398294ab0b1f3c985558396ca21f4591405f85d6017aac0d3492aaa2bfaabfc40d081e45a2abecb19167e2d3c581854f05d6239aaacd55916e155ee3e3840d10d155e6250957798b62f9c8eb5575882653c403f55738c321a9c5f9c1a903062fcaab8c633190e36443538bf983522fe2ab7c6b70b5155b60d68414aad7141430f5569961253647648af2aacf3d34ab2c34d15e9558e59b94d91abd55867d983ab23d155763dc955ca11b20cc846555f9a6e36440d98bf8aa6f54dc69b42738d9209caaaec6c526c6556e3b58d2b0de50ca61948700aab3316c5805557907a5432aaac2eb12ad16a64e48baf13a22f944e5834d044e0bac2d4555386b2292aaa8cb3f0b9a2d3aaa7d4e515411f66009801512fd181e30387d8aa9b1c0419688e6aa972d8459a870b168955265888b0b26823512aa3cb37287e2cc2aa2c08701121f1420a8868aa8715a433f953317e2219c3e38ff71bdd5506175837c9fef19fc0db81b31fee187aa9fcb2318b62be2a9ec66f0c7254ee0e986a6aa7353d4040553797f236421c4c6d109ce0e226dcc81102d636e48a655358ed6204c1cf55338cfe218aa98c40f0d0a21a24efc56f13bd54be2099369002a00444e2552d822200f25d9c0cd1765))) (q (q (ReplayFast.packedGroup 6 0x3e4cac7c2eb160545d66af8b7316d22cfc5588a31163209cc2fa88630f22208c2e487212b622e04668938f2b1d43362b490af8bca3fb62e091672335357e2d38d5f219a42bc5b08b4509422d943938b350a9e2c3c4198af905d63fb48ba95cd16c542be6af90af1db1515e2f88ef6a7db0bac1d5834120fd42be35790cd1abe09cc9f6882b06d6577c7f68e6710c61034a0b852d215d4fb635785f12bc143366af95831abe3b646af82732baa17c441583690f0243326b5c2eb068e35aa6afc27328ae0cecb008d5f06ce0dac622918927da2c3c57c8b4515c22b1c08083ab1ac14fb68c4960527da50763579607283a2b72b03c8331f27172c7c94d5f84e631146af53ed96164d0456b93ed157958165a38ae31592573e2a793ed8b9e288a8a5c87115d9357ea2b96010676357c5888b0f26822c1c57786af27da0da456b918922954fb658393ed1615357e6af95cf16ea3344942560390e22dd26afcd5f16462be45a284a12aee21c46d58cd116d5357e6af915984e6208a6afc6af1066515cb0082730be2357c58f915910e2431a8acd15910c5357e2e488330be2357cac7ccd12b1e3e4e2a786af1f25580659b8b352c020d9c1b591890e464dac2d38b30ac032cd4aec8b410eee334459c55ff8202089c844543f87560b9441985c90e465774a1f95ff2ba357445a855ff8d5e153cafec8e712163f7aaeec723166257745a04d5fabfa20cc35787231abe431aafecb351a422be45638b6b0a9e0fec9d8c4a12761431e1378b5115a62c1425090c6a87f1abc561854f1f273e4ca1f55fb867a0d0455f55f985d6420462d55f79c86153c92255f38526019aa1fc6af09021c84a1f8ef125ed57c605a818501e1568e35784811bdd4d9e5848b3516621abc9b3545784e62092a0ec3ab179109ce8078272a7230b942a78969159620f49c6519192921322876cc1318bd433658a8b6f16ca2b9c5948c9b2b4540c600c85712b4e187a6f7d0310afd2fe6a8f8b0e84e709cc5b98bf916de37bc7338863058247f43e78e7d218621f45924def97f209cc373d1e516e509ce139813b1ab22fe48c88def0dce1c6c73383eb10c61e448668b19169e2bac58184a1067e089c8768702a19b2fe413991911bde1b9c8c48e6710c61e441f5871b219a4e3c9f5907d21f64cacafa941d27220eac6dd541da8aa2f9c7a65391abea1c6caf8925f95822bcc59c84a1283943361398def1cce218c160879102761c6c3e7925f096e277c86691e91b7606b42f89204a19b399c43187cf2be6462416083ab28ae10540d692050be24e441d5887d163e433455f55f5867e0d5c55d5457a18643ec93e80130022515c80a55f3a3664eeaaf8c71b0a9e433425091751595515e86689c4a32346442d38272a32309cc09d8d5904e601145fc9191167e2e245a784a10a9e4e0c58194592bde089ca858ad0a3231b9c139804517f24644af79382a323462438d9457232257c41d5886f16822d448668ad2abe32c6c3cd8dbaabdf17c40ea836b240a021c89c55ed8d6e4e32a2bcae7162a2d2c59d9457159914ee4378ae6896b12d429d4def8ad237baaf5c1011ac157a6008897e9fdb21bc7f655e794622ac45c08b69169e56c4af2cb810f362e22aeac6af2bc151de0439476ab270b4c161558796962cec4b48accaa7b04ec6ac4e958d923a529f5c86710c64ee48b5521ba8a61e4c5be46e784e6570c3734d598ac618cc2f58592995b084488a46e79ab209ccaea813b17f232b4733886322d614b49dc93eb2a7a0d9c92d80670dce499a656cd5904e6575409d86c50b4e399c43187d10f9e12dc4ef921b082a32b437985712b0d486e73383eb083e43ec861921b0026004493e9015138a556e250854f2763089ca85525f8e362c545a5931915fe497c11387031d5e2ca292fcd2710ce218c4ef840f081a1f3c7ccc013276135666ac827317f243449c14d599ab209cc5fc8f99167e2d3c5bd941f0a9e128435b89a111fe2c0c8b18e27278e2b427cccd59271e2fe438d8f9928a621bc83ecb1516ee1adc83e4d59abaa04ec5fc8d589b772c2c9a08aef157a12841138e271b761c0a90dcaf124363fde1b38d1b85ee346a6acc6c50de6497c109821123d613947fb93871ab202027fbc7df2ab537be433959310c63fdc8b782c11bdd578e8b385be851f0a3c1488322ab63153c24085cb287e266c3c287832b6157863c095df962a2d2c9a49319159a2bfc4198e272b0225ba857d0c3002a004c00890aea39f018c03284df0c6a473c6cb55d597f21d2aae9c86710c61f3cabf507d95fe560483e55cd90ce218c206840f0f9e1f6600887d89d7f1ddc5bb4bf984e62fe475f55c586ae41fa75fc2730e9257145b08b3709022dcc75f8cd116ea2c4438d85a715f60fecae694bf2b9f21c459255cd96220bac5a385cb15920d2c0808d4d1ecd57161398bf904e61d2475f8cd12b9a2dac3578b891d262c6c38d8b411af2169ca01826f2b8a573c57655c596a212841378b4116d61abcaea95c4ab9b09cc5fc82730e92574c5b486af16323afc66893650e362cfc6bc85a7169e153c2e595cd2baa458aae6caeb28320b94ae655d384e62fe4ae94a4381d60da42f78a429b8f371c4cd55d384e61d242d388712ba62c8c58e918f163d574e13985a70e92574c59a8b0f168a153caef545785ca515aaefc749168a) (ReplayFast.packedGroup 6 0x2d445618b451f962bd4ad983fb19622a7aa0ec2e5060250fc415833b2839356e5988b41167e21bc59d8d5b2c2e57726adcb350e923f2ca2b8d5aac2f07541b585f1008a44e2b06d60d2c2e586e5a89619963e21c45a756178a9e585c5c48edd12de1c2ab0bc54f05ca20cca5b5615965e40b45695613a51e58464388dd6ac1f2c8c8168ac6ac1b2c745a08871167d4f4e5bd83ab27a5582e5a4916d24f958266858b72a2db10348b6560795a6369c58255fd881a4ad2af5c011002a57aa3f4c2450fd201f2af5c0131389576e3629362ab630e8caed404d8e92013217fc01900360bfaad4c27309f62dc4ad895a8aba714b443155b18d5e1adc5bc8b6706023f2a5dbc621229216047ca8275176d56a680784fb170a13ec59e8b1705ca2d342a78833117e2f945b88b0129222d32ac3c8a5110603341a8830aaaff03542c04f218e463c820a1c72b02852f3e1718bce977b1ca45de52ff8da24bfa92ec55124b9486e3f1921a9a53359469454fd8f921b2c50b8c8310c61a24a7e55399c0a212aa8ec7c910c61b2c33c8865037653f69b18dbca6030ccc0838105260135362e78d4ca97f1cccad84251907609429b5c72126d54bde2e592f697fb48c45fe45a98e5a16a21b7c16b06dd45de35b9176a6771b5499d4aab86ae2aaa210c72308415046a5f945684bf024c12f52fd86a24bf299bc407266d0e0e17a8382a7e31734a085379802a4de20fbc6cf03ed4826113920883b71cbc0ed50858e5e4212718ce3127e14ce62039338a9c71c8ca71449380ca124a741c0651d054f3e0dd93cea5ff204497f4a238bb2288aa59c5d719c94b9e35b92e6a5db1774976525d906249728fcc67f23f1359e1718d668e17172c38554a98fa254e290dc6f7243522de35d88b6a8db0b94a36486190c2454a61dc8331875511e0dd9446a93f1c7c40f51f18ac647c27dcc3591f71524e1ba949ea19b19ac86654618d9256a2a00c63d29f94fb640c9460a6bf215c9af45b78a6a16da972c67525c949ae17b926aa3a302248e84ddd8d8637729b2c85726c94ece0d494b2a39b0bd48e651018352440276fc4611dbd4e463d4822b26954cae5ba872927654c1ea548afaa3272cc458e8ac11ad62bca27dd00f09f50136026919310961b1c32182930522384c9838800a3670c2caab890aa327547466e4e479c8e2cc227dc273188a13ea6ddcbe70e05360e62d8b029a0b2c2459b8b3116822b04579946329b2040425091a72a162474404949292db156c6c146f1842233f227dc2730de2311c27d45a78a161bb227dc6f10b4e09cc2fa918928ae25b458c8b7314622ac459f8b4f15d62c0c568854f0b9e0d040808d051712516477a8bcf12320e9c1d48c6d2236309427d86309a0b55fcae98b8092db09cca2b918912da34145988b0b16962bd456e8ac30756034c1a0830b12162ebc6dd886f16a136ee73383eb1e9934164b68d05236636ec58d8f0f90de2c526ddd19304e6515c95c9189075636ec36294571e1e4fb295ccb4124bf21bc59d51b392da4ae46828e9312da09cca2b8d5b280214ec139945723120eac6ddc86f15fe57f45664d5bac0e2d02682c96d04e6515c8c48e672186218c41283eb081a10dc19d8d051ab61f3c8d980130022558400a901521962f3c4e24d5b8f2236ec41983eb231245ac995852d1ab6497a6ddcdbb1621497e1d5958724be25a45648acb0d6e4e4292fd25f166d25b61399457231257ac7e5896d16622c2c57a8add16a22b0c1fd83ab01a60d04185890b175e3d324b6c27328ae46244b68b1126822b5c5778b13157a01741a081011232357e11389f692db09cca2b95eb1abe4624b03896d15c62bec56483ab2bfb0fec5e7496d84e6515caf58d5f2c0e153c74991892bfa2b545728ab900ba173c080896f12d957f62a7827328ae0eacb048abb15fa1adcafe56098756153c139945707f62f3c56586b700ba266ca484bcf81a60d045e756079d26462459b8a111522295456d8af328c62ce4aa18ac1075602741a08919123630ac492805d13c6419460b908d0ab2217c0ee82530cc2198c5d14d5f9d26357c58d55eba8ae462473390c32af620945f880130022558400a833b2366432c93e90152bd62712ae9d5d3271e58068708b7aaaff219c5f8957ea7db2d045768b0527da2b4aaefc9190139431e6fd86ec8de309cc3788b3f169e153c8638b2d169e2dcc66993ef9606109c56850c78de22d3c5b985a704e63f2c5bd86b722c51bc62d395df0de209cc66993ef1d3f43e474f90c72ab72c9458e8b1f15e2556c55f50c790e243e26afcb7516fa1adc86346f19cce218c1608d5f0de21052971c6a725c6186a6afc2731cce218c16093eb0d8a1bb4377937b1abd3f2e36286ed0dde4dec7e555e190e22c12aefc2732bab208c41295cd8be20db28bac6c50dda1bbc9bd8213042247aa7c9c6c51f2541fe787907ea0631b147874f938dde1bb46d9d37b1b4b51fc6afcd2b0edd33a69dc886a8de3219c139882510c61f1466886f1102215c42b78ce900fd1bc60d98da50c32187c28284eb0d8e205c18a86f093bb186430f850509d640c46d945a78b4e357c5b48b3f16e62c6413985f5169e153c8ba89dd17124d943908f932bcd27765b486af10c6574c6238791271e46244ee51759abe2cfc5a78b1904e645d45c4936527062d3c5b48b731f27)) (q (ReplayFast.packedGroup 6 0x39f49d89014a687454c5ee86c5268559666f186c522920994a1d94450c1a3a82b2bc21329b959568a49256aca751148a44495a75a1b4427391530c6a12543b489df2b2212dab28c4e526854c9e5a78b3f0a9e1c9c9c651158c360e7c9bd911480af454c5ee86c5264e18645e08127072a015aaf3cb7316d21c84af38b72ac9f50149c1511583de44529f7cb4f27de2dcab26d64b02d253c460c807eac970214043919cac9305a4a63861926f6204437656478822219ab22c2d70ff1590eaf591e921964a3c80a8e7d2b921f62aa1d543166d54465828b6b1bce0cfc10482e32a2159063bb963f944a29a45528bbeac7b28745308a9d177d58ee020803d0b8d58e61a08998ac6f12343764d839632360c596562f96e62da4357962e9b730bd47f781632a1d16f62b482f5102e3f1c020816b1b721a042de801101860c64a874bc18d922f02a87d50f073958d640087f7056a0b6ab19c80d144558c659f8b6909024c8ab17c72118193f1e17d8fc6989b2da45bd8721181a31346c4562d95961ddc563561d8ad216fc2e0807b2c395696ad28b149eef0ccc77a8f76ac571cbc39f8b6ea30f187c8c386189abb0cf46ae56298086034c8975627844e2aaab12d2fd16ed588e22f86ecac3b41ac30f561b8526086ab06c5690b7e01ec30b4e4f8526393ab01ca87072d31de357872118ed3a3ea548e8eabd313949d3861c9bc746a436284df1bc64e9ca4e557585de222aa97c2f50da609b453d876b0f76004c0b4839d235244726dcc16b102236e4a97861e999b153c666552f89be4472a8cc6c727c9534636282f504225462a15c2130ddd015617a911d00aa0c7c10995f1070544c61b494ba9bc71b1426f947f293a378ca1591310c3e05ac9a154bb85ea447402a831f0426039c03354b98de6026c3774665a0f209c2251c4a30cc952a61718b04a87f1d246a153cd8d0a4d962098866a6c30d4457994d905c6294a93cc039006a00dc8445195882649e286bd19505fa05ac86b527982d2306493c528588224da420980152bd149e60428685233a55d2930c4110826375a8cec4e71ce946563e8826b29521b442738770a2eb1044a974bb397660c2289cc4e704da01fa37cc4fb0cda0d9c3378749105645d434a86930df20b5c22582c10ffd1be63f0960c80bf13ec685866f0caa017c93c8d0b0df248bc96182eb1c5a5884a6894b88df3342c9b0405f9a1613ec338866d06ce017c73e89712509017e27d86710cda342c337805f09f619b468583670ce21be45a78b4524fa48a44b8c2d70f7a4674226925b1af21fe237cc4fb1a1619bcb1086550a9e44e438585cb12de25dc4b88c6d1242278c65c919505d60fec4ab885f0d5e1ae435d86f90f5e1ec454e8a61234e4886083810517454656581919515f144e65b59403160a1abc910405f86ce57ac59a872116822cc4a31805f1a0a01148ce91388a773a7c27d866f15da20e49b28d0b15d614ec56d8add15c613ec32a9261231252ec572536589f63a7c32a8ae115b62b745718d0b232a2baa74fce9f26ca2c1a9b3c34514a54d9627d866f201e50fc58d4e9f89f619bcb0e936724164d9427d866f279a1adc9c184fb0cde1d2466991751d3e2dea9e6c4fb0cde4e0c27d866f0e92334c74f8d5aa6cf58749b38b25279a482c5b953cd89f619bcb015367a01e13ec337961b09f619bcb1093670d5e4f329e5d3cb16d15886419883917114d9e9b384fb0cde19542a796212c462cb4afc8b02ac4721c48ca8b22ac432cbcafc8b04ac3f246462d561d89f619bc5769607201e2baab03c87115b14b5643392d510c5380eb038bf11c0656ac95a560790ce2fc4ad54e8f960a2b4cb03822706960404747560d8e921fdab04c99b23ad48861759220a79b4f345b455dd8f022c62ad4cac715f24f4e6d38daf1ad53c3e46080d69ab7458c5a74bb785ae1ef43fc404dab520c04337804d176e2c4458d86af0d6e2c3c589900f163249847874cb196322c6c4388b06976f19bc33686710caa32c46858bb716e60eac5a38b370caa585c5648d9915f52ede685880b10060c0435786b71ab62edc9e995dd169e5794385897113c6516442f55dd875621bca0e870b12de30ac0228fdf159a57460ea836b2271534635794d0a7a70c04b0b95d10e923f2c9e955d196d22d1456383ab0e1625bc6158fdea9a32da4a1ac86f16c92ede1808d0b1ab61aec35c86b70d5e20245a88a79146a2ad45c4928f16d62df41d594030e1625bc6368c2b113a2edc40586ad060251fc1c484df1ef207f483b8045286a0cec0ea91398be244e2658d00f0cde32c49b2cb75164a21c45b94cb18cde0c0435786b727064d9465887491f9653445bd536596d62df4930c7491f9532c6adb8b68809b56a4337867119622cdc5a38b1116ea153c172883911ce242c0269609166e2d1c2a78b1116ea20e417288e712160eacb0b8fdf159101361808b2510ee21c45b78b73009a4cfa658d5a90cde19546588b1b2ba2342c5848b0b06024d9425085cb23124982ae8cb1b201e52de583943f90e22c62658d00f05ca56a433786710caa0c04b068d5b19622d3c5c4854f107252da658c3010ce219bc32a960d1ab60b944198cb1297250765a8886f169532c641983012c1a356c172961719621c6c3a4941d29722d12a0ec301232a5742658c83307560b94180941d2972) (ReplayFast.packedGroup 6 0x83404484b700aa43cc29d837529e2271c9ab89852c623fdc67fd5d9189756dc4388b2515b22c9ca898af0938f02140c691b72291182610680551c1e18242a489c714c71a6441149c7938e058c03382d50ff12616a7a89df0101182604287ff05660b548a4818c89230ac43fc420d8a7601548798e130922182417a820d0fde261420d94f1031a18d431c911d2c0653724c2c09b0fde021c63c84b70fc206b4a978d7913be1a9c88e807f2a4a4522106c0550a7618248798e13092208342a4854714c6447417a8169130a0e7431c9149150e09944518fee841b0bd4625820d083633fa106c2f5010e378c0d686a70d5218d431c91490be2208445194dd041a4e726f1c2f519ff33fc3fe4c4baa5e35e488e94ef0ffa312c20d82db2a4a01fa304c05521e6384c2488e231bc61fbc20d8087035a1f8435386a92c9618e48a485f101ea18247e3836f00fd378e71183eb00aa43cc29d8e1306ea58c420d8ff702d206b474786a70d521ff48a485f105220a24aad839d1be6204c3b58de32b6d3a3e1ba853b00aa43cc70996311fee388c20d81ad036e05a404383eb008a15244c2863922921a6474788a301e60504438955a9d1f0dd4b1882650ed64bfc41380c506765764adb8871163e2b642a785cb141526160b48bdd298e261430c91392459388e02a90f30a76384c248871b06ea388c3c887ef18f2063431096311fee584c3dd95d92b6e1204a2d898d132a304463d942528a9388e02a90f30a76384c248871b06ea58c47fb8e231d1e0b6c14882891ca256dc3bb94d69fef2dd45a08b2f16d62c1457683b5068a0b8c7c84e8f86ea58c441687fd0a7a151c3ec927d2bd639f48658fb30d5e120472bc2e325ed06360c685f10d41388e1ba853b21e6384cb18964d1d3643cc1ba921d2c61384e336867114c5124629d80552baa384c20d808702d2388c3f0964b2a5e12449e7807f292a452488e95249c470bd43fb8549223a46841ce4e1380aa575466982f519fe1fe463c8cc31a09378e3bb91189b732d3c59f8b6915d6573c5684d1ba02a1f6493e95eb2b9e3eca67fc2db05120a441cb4c79810e59343f04a639bae45a4438928e94b7452483849c79b3250b430c49b98a921a644c246db960621c4578453b80aa1d2429d866d0ce226e46828a5b0db6271c0b195f11d06019c2a48cff1a69271e17a8de1073e44741578d34937326e402a46db93f6383a29dc0550e9214ec36d80890a8e106ca7889b9031a18d431c91492cae271a0c6c6a725ea075c30c818d1cad1b6e02a853b0db626e45318d0518f218d431c91491146595a63ccbdd18f236e410882131a3536665ee826704ba346e838808098f344741e4854918f134166eb927d2bd639f486594e12029298e4dc8a5b8e92271e1b6882493731d243efc5f110451b6ea1f937b1896349424685490d4217c4971453b8e92021c04288230a7659243f086990fed14eea1f964b2c9a4dec692935887d357ac1f4928e88cb384c377846509190fa600a8011002649f473e89b30a9e1284397909e80ab206402a804d1d3e12541f4805f1a164eda1f4c819009a3a7c24a836709f619c433686551a16585c68d962b1a0a14ec9c0926907d2153c2e5886f263914ee362853b0db64d8c3628445056a0abc3b546db883a1f7c53184448a771b1492d83d11371125629d8ad680ab015433686712c9e125434886350c6e18e48a482d326f200448b4927d2bd639f494790cb2cb2585cb2b882d0a9e271a169c2d32a05125602a866d0ce2593c25b86550bea214424a93791c5a4b0c20393392bce4d74416922f0a9e378c7ed8e2312de31b46158a5b1ff20b8c0698d99068211cc4ab830d07421b6c9de826b13be38f48a6897e9bc71d2ca2b4495ac9e214402a86710caa378cb0b8ff72672408474784949fef19c4336865526e20044009927d1cfa432c80a801d26fe26ca747c0452ba24fa486f90be9bc7593c6f192351d1e0bd474683672672084c938831f00ce062c2264e8fac9e378c91a80550caa3fdc0228b7516822d4413793f915da38d47474ff7ac9e21446f192350d8a015432a80451c6a44b47fb860f09ce205c5e082fd10de26fa7fbc6c50cda527271ac36b2b8d26263629444930317c43ebc74b10450fa65ba8b830e4e0fa202bc90b18bd0156a0280572616015cb279405008a1f5c31a95ef13020d9c68d80549303125471a91028faf593cb15804500ae50145ee87d70812101caf789810a9a26247fb910293032f745e0861722ae441a3ebcbdd2c9e015c3eb9405222a2f04a8c8980a22b2f7402295ef2c56153440a8989222a57c4881836724d5440e8108495217f42fc5ba90db96fa4c1457650bfa1b63c2c4e3d4532c56271c9a88ab915ba268425090be938f0b8c4378b4b2bda2dda24acb0315d60b8c24a49898ade153492a9103136627144e389890d6e12842e595fe93032f745e088170c32185c9e2823305ea05a40b183950c16019ca7d959322ad182e0328bc6892b40845b98b8917022dec9df86b7264d015eb27940500ae260431a9149246a5494305943b10221b4c24a460ba292549471e860b09292606a0280572c9e2f748a993ad0da6260420484072ca24de24c0cbdd22a6260254fc2e3153d3f6e7ed8acc80af593cb2c934309ca378c02295ef00ae153440a94c307d61024203927d2196)))) (q (q (q (ReplayFast.packedGroup 6 0x4ec02f836f14b6341409d4a5b8276017c04489b9845e13ea1b7c7cb1d01017e09d805f0e8e0dbc52d801b05f634c40098169230e15a441288230be226e4258871503ea0e741cf8431035a0db435386352239296e09d805f0e8e0dbc71188a3007e296c6f18e351cea119c6fb4e358e8e0b545318d1c9bef04ec02f87471c461c4438a87c31526205a1b7c7470f6e3ce48e1965514b615a4258405f82760dbc02f8d05a80a0f321b7cd05027615a41b7801b00be12c43ee4d059c6a0dbea02813b00be0f3402f813b1c461f74451804108be1bb437c42619eca2daa02fc13b00be005c00d931b0ad212c413080130f9a520a130c13b00be5014130840927050986b268c7880bf501409d8d050e8a017c2b793ae80bf04ec6828745280a09842a5805f06de286c008436f86de1f349bc436f9bee293a02fd65500c2533c042964b00be01fc1b781ad01ea17c43544d058276341409d8e232c964cf403f4d059c263412451c16b11462f7272ac0631d1138dea948acc9c6b0bec990813a914755ac4514e238ade15c401f4e139722234c60187129c1f41a49cf89be9bfb0b5c3e187f8807f00fc02087149bc7185c30c81691722119c0204ba789562e9a6dcc015002658ea6cccae105c62be26bccb4115da2b4c5118b6a9a0b53c4b268a1b002a004c0208c768fbb1c5438882bf0fb931e6a7a87cd002531de951948297271e5459c422d8e2608b40fa9303242d2e4638a91650e211826299852f0e2113ee38985370e29063630d8e711bf904ee026866f09f650147338413082204ec0c68bf119a24da49d2418d809a19bc27d94050276218c7339585082610449b48015252104ee026866f09f6501485a8e67219a063409d8bf10e921f7c304418d809a19bc27d8e670826104485a8863219a32ec68285330a5a4b8c0c686350c7245242b896568277013433784fb280a399c20990b510c6433409d85f10c1214cc29692e3229206342b793a71a4a51820c6c61f02d60e440c688168c13104c20883eb1f6645d493090cb22d249f43049014827719bca028e67082242d44318823027608d44e3852d0d4245245c88811274e083c9864b918a662f0430f816b031a56424e3c41308224da49308015002252648b449718a521aa2195c4a11ead0986032863524ad0136026866b0bca09847ac961c84c3013433584fb280a4e0c33585690bca17048cd8823104e583403d87492292187c130961d026a1aa42a387f5229e0cac40b4889a5ba1db2416d417104d1ffe7ed8ad08ff727ec3fd841a8df350149854609876a2f3a24ac011250111961718ed4841b2bc443b8afe831b1b1c364808280bf19c4b26405585fa2222026c81900aa063402684fb1d3e125432a866d0ce20d9c37c805f16162c445848b1b23d22c3c2e587210d5e25c45c99146831b01540c6820d05ea3a341df8367063e2a8c2328577abe214ee543839c88cb011471a420d831a01548798375041a0fac204840708ca0114b18853b1a360e3430485470ffe1eec2bb84928fff26146d590211722271cac48c7716922bf40958aca88cb1d24b0b882d08ca57aa249c5470cda1ffc16c843922921a9a232d01524fa39f47d990cb0202173c069834100860b8c113912e841b0154879818d041a0214b0b84651b72182424987910f7a40844e389858e7226124e3cdab138e5814a2d898d18222394a2a449380aa06341068465092531de99687a52c09271e5a2854f138d2e465ba8b5115da1284a8849c7968a2d845708c7715f1124e16b87fd0a9248d4a8181d30d2e1a740338d990925119616b87491a6a540c72a8822841b0154879818d06ea08343c889c7008a58c429d838d18f2346c2a385330f764084232871b0fe2026c9d49235088a0cec6258d790c132bcc56d82e30c11124e5c884929af336ac75c8777168a2d84570854f18ef0b8c9c6446580aa08340c689c7008a14ec1c68c791a36151c2324c4d968a2d84a488af8989744645b149c78e923f2c3f0882d8a8e19b4232ccc305b2452435384411049083602a818d041a0114232853b071a53c408c8e370aee346a304cb31166e4dac59a45778a8e411404d91490d4e074ca8380668a77504433895d088cb0834a2b838d29e2046471b83131a350e3633686711a3508363a487f70a9248d43fc820d05b2276c10a82fb072d08363a48464831b0154879853b041a021430482f5071a1ef415d82c1056a36ac1cb911d0a9218d40c6865510021c6c707438d80aa14ec30482f5041a43cc2bb82b305721fe438d882d1896152488e91c5289607f462689c71b5656dcaec8c0d131a30441c6887110b22c944728b1e989b36ac59f8b7317122c0c1138c4c98970154879820d0c1214ec9b78576938f2dd45a0826f27f22dac87c836918ed20b653d952f1af21b4488e914d010115de04484b7189644742a489c70caa378c38d882d0aed383e707838d1d35383e5a78b3f16e62e249df939a9bc7312c88e8cff8a921fda625c2f51bc20e5c0b1816b150e3fba4c2c72f16c11826106805521e614ec1ba86090f7a58c47fb95d918961ce4adb46098c121954879853b06ea58c41c68ff6905b09ac6bc94272a6a05ac4c24609841a0154879853b06ea182438d8de3057258c47fb936f0db633fc29e876b0d5a576441695b7090221c45928b1f1cae2b626f1c6090e36) (ReplayFast.packedGroup 6 0x170204dc0ef092a07dc3e987d5045a19fc05f92150d86158c04d870923f2183493389dc817f1b0c2b188170c2e1864a388d9f017e54dc9548f52845b1b0c2b188170cfe2f0417e86032c7507dea9980ef81de351c07787c90d961a0c11687c90d9607dc27384b11c5e343a0fbc6cb1bfa0ae450b40ef8c0a1b0c2b1881701de19bc0fb838d0c0e185c30f863f1bea1bb404393c115261c52303c6c30c12431a302c6050c7a387c33788628c0b19bc0fb85630c2e3fc46b2955f1c3e21aa270cb810e622da2077c633092a026c2b186c3102e19bc0fb86170c3202fca9b8d910b2605746cf807f09b6019c2f6926701dd12563378c85217d0e363ea886285ab0d3457c41f783ee1b2c3e490d7045a3a0496784131b7908b634186851b7907de11687bf10c607dc11687430ac61a0c3428611071a485431e860505aa4e8c208860701010b563df86cd288e44e412e82d50586026c3868470871b1a14341861103ee08b43a1884b071a38849d1438d845a511c65a422d8ac608b424a838d0d862f0440b82fd09c218f443187d327ca180e2b1881705ea2f042448015082605a430144e18ac6205c5fa8618871b07dc04d838d289208b424a85630c322f740b48c5510c61f4c30893a0871b08b424a85630d9a2e9c9e68014845b158c34186850c2208b4361881705fa14ec89c8c5525e108b634286830c2214ec89c92a683ef158c0fb84e1045a0e32270c6c309122f042708816871b1254a218ff1071a39d2116c1f70d061a1479f822d27822e4436686c3229a450c040884b23c507de337849503ee1efc4358413242e0e3490b85632636020c0b5861f0a5e16de1178716871b1b341c641f799ee07da270c2fd007d07de33784950ac64c2c31e86190c2e2f740b4915703ee182436784e083ef08b495287d8817b271c2b181f70cfe301c92984af095a16dc45187c9179a4b3c05e8eb7083251a2451d1f709d6461c031917c8b6f271c33f9253095a12bc2f085632636293c4518ea683ef271c83885630b6e1b2c3e48a4f03ee1a0c3428a471b7a4f04744876a83ef1f2436592cf19d221842588d0f03ee0af48934a478b6e293c4e38563179a1f2436586830d0a291c3088dbd0b32517c05b94f2949f271c2b18bcd0f921b2c7e390d705fa44545279139233916de4e390710ac616dc3618745102e4564376848922ea33a49e08eb10e2a021454951758d061a1475851598ac6271c676c6c3102e1d1498d82fd19d9453631d914101362e4270fc7bf261516de4e390711c3e42fc3a387bf1046427c43188650d0a105415e85b71c25387e4e390bf17e21d1c3df93cd1c3d181e17e86069c3f387c90b514785ea3f841e3828b073933a63e98ce89e6f1b0c79b45b78e2e1b342db4ced99da00fa89cc6830d0a0052211c0c5084544562b186830f9e1394740861f0da254826e3c6af05c6475c1048dc6a1bf037c2cb49c79cce437c89c9405222a41c48a388630f9e271a8a3c683138d44e62f5866f22b144667f8876ca22b437c883c66f19a1437e86f86830ac6218c29986330c2d440e7b2880d084d43f65928abf163e3d945784d5b9ab62dca87cd33f1621437e2b186331ab219bc9e150bf9aca4c2a84fc68318fd41c631985eb0cde399c87e8898a0d33d9425088091c4d3d9625082270696040454791d68ff71d1c3fd4f098d0a430a758c4b117213a3e37786ed042a01942464e579ad62b42707c73f162928f69398a3c9bfb1f343b8436f80aa4f3402a813b06de1d1c7108bf10ff71efc90b46118036004c25887d51d6108b636782fb00264da43ea822c8a77104491c44958822472a1c6c7d309561c421b7c055027654743378e6718fe5014208936922d2005424a40558276017c29d86cd0d9e1b2c02a81690376184202ac13b06de1d1c29d86c300be19ac41185f100aa311c6fe838c80ab04ec02f836f0e8e388c33687fb1c1e004402a82af1a39383e09d853b0d86501436786cd1c1d0dbe29d836f027534c620d86648a77017c338853a8c23021403f82fd0cc914ee09d805f0a761d1c3088f6498f334c400946119d7237f40098e568a77017c3388f6500be3c2483486110ad215c42b78815027619b463c8e8f0e8a4e1c01d95d11a363a341df853aa0d3017c7b28f090276533c335866d18f21d1450d80451ce3574468d4c798cda384c5c88c790cda39c472b4f099eca049409d83cd1e113fde1378d789e13017c09d8eb9280e384c37c8f09102a5322784c13b263604ec02f8eb91c26501c37c80551c6a2e447b2804108ce3c24224869510453c267b292350c6a3c2430e4f6580be04ecb2787471d723d94698867100253f6e59683f516053d9609d805f2c9e19c43a38eb91c263d9401f80110df201527b2c7471d7200547abc7c31dab38d43fc4eb98a6a14e43884e9f96964d242d64e8f8026099c1cf82c109623ac2744c2b705761c62332c665073d39c63e6826b0ee2015427380409caf19c49b88011007d38d615a82b10e25388e34988228df30adc15d871280bf04ec02f86f9280a1b2c36186cf0d9a204471188a31c1d1be609d805f06df1b2c36186f880bf04ec02f836f1c471d1c6fbc7c10625296e6fb8ae686df04ec02f940506de0f3452d813b00be0dbca0284fb03da1bbc9854df796764d246f1cb6514462b325c9cb9316753416257919a94b7)) (q (ReplayFast.packedGroup 6 0x2f7459e418d95e22afc1a5832882db2c6458a887d160d026e0c6822d0cde026c09d909f071a4334a8e836f1e12349c0b680110026293c40a90fb1a360d9c51e432995e22c8c55f82eb1b2106361168e670cde026c09d838d06de426484f951d201e32141e6930b0d86181c0c6861f0c6a15bcb1b422d865219bc11692d509450ca6116866f011619bc11683291036334433780bd21de0ad240dc22d0cde128e8078cd1262d124e52f87f8865319bc80787e31c62219a15ac0151f3109ce02e9508845b09cc15a8b7f17e208b215ac27306522de2116c273056a19bc7d58493045a08f2249c2730946124c7018b2a892709cc15a8fab279a2c5c58082eb201e026c59e8b4d0a9e2de42498b71170a0174b0f44a384e6403c9c4449384e6403c5c28b790cde218c3df93f284e719bc73a881b04e647ec43142739cea19bc40d909f04e6128c7378ea909263aae42095bc9d5339bc71784a29cdf39d4337881b213e09cc75484931cde49342514ea99cde48f42514e6f9cea19bc40d909f04e639bc75484938f8a124c4344ea99cea206c84f84a310824e3c04d88792b7256fc57f86b72b02272c1a6809b167617346734e6f903639bc251481b856a19bc40d8569047a08b467e481b89460ad440d89b321de38be43d8b269037026c15a8e2f1d52206c598927d168e2bd458f86b72a621e44ab2872d121a2f944e894b2903739d43378ea9056a38bc251809b10353a2655e8a9f15ad05b63378015002605b240dc841271e218c74487910a9e173440d90ef23d239f486582eb00ba272c1a68ce6903712545838af10d6e0bac4ab899b1396339c40d8dd89d5338bc15a866f0946218c3df93e721de0054008801321fd3a26af590ef163939d633790b5056a128c7178e751cdf2fc47374e75a79a428c6eb4e2f90f6128a6dcc77d0efe22a24d9c0150022004c4d94a7f8eb60dea251c2b50cde128c2b4823d10c608b467e8c030a664d1453f94090c3d128e8078b7b1b722dcc717938f09462fc458c809b167e2d3c2a78b8127ea2c0a251d00f1c5e2c649c782b5013636e45bd8b730d6e2cfc5a7854f2aa229d45188ab110ae45a40cc8b032afa0bac4e48957123225bc4cd8e750fc63a2459688812a62279c3c8872b09453a261a48ce69ceb56ec98b4e2fa01e0ad49e6916917e219bc85a93169b7319bc84f886310ce1efc71842b58cde0ad45bc83291b722dfa194d00f269d0ad6337838d1c3e026c71782b5108221e443d8e751d1255ec5938b0715e22c7458f86b705d617342a7805d12de266c4e5872b09420ca4a6f4e898cde0e3415a884110f239d47178ea90136387c0448e3110d21e44396907c9ceb2dbcabd8494856b19bc1c68e2f1c3e026c15a8e751d1255ec807938f160655445bd8b2d0d6e0d24395957d18613a268078b809ceb403c5b942b59c5e19bc1c68e1f0112026c3f1887f201e56f459695b91c624e3c58195510d6e1c94434957d056a272440f833b069e112c0ea8ad09c5f19bcb234e1fa83608f26fac6c3259936f63588b229b731f1c4314d9f88ce12c20b6c011230e4604008816d09d5364658f8b2717b21ac4840451396622c245798e470a26464a6b4c8ff0b61355636187430e210de617283a306f108b62b481b7036608b453f4cfd802236e25d9cc6d18562ecc2bf4c879aaa2662251c2eb1c82128c4b68c87110608ac1fb8105067133a63cf8ce883eb07d41174cf7844e0922523c015148d33c645488a51116321c08282a685170a2c1384ce9845601f202dc039006a016c52c4c879162220c0828c7497eb2c4c1f68afc97e70f3c57c4be3a4fa004400a801323d21f647d9854f10d626ca5eec48116cd2eae36191c8936b26d43da4ba797ce2ef2549ca4f0fb2364c68789b30ff64302527c7450d862e42523c01100264f8250bc035021126c644589b093bb2c1caab8ad8938f56c456e48a38d6235a2435c6b12aad1c361d08c5e8d0b4f043764683889204e4222422d845a187a33fd019150118f6a9f8b0e8c23234c81487188c0b3fec5c68ae8845b14bc233918682db018c26d807f02d9059e5c08ae707562c52077cb7b0d622da204dc0ef220e026a05ec40d0fa221a204dc633013619bc11682730c2203bc05e85630c0a059c31e460581de19bc2b1822d239e18cc5d580bd0c22321c8a98fab0fa2181431ec0bd0c2235949844167a2a6185c30c84df02ba059c03380bf137508b630880ef017a435c11691951f55184633780ef19a2359407780bd0ac618cc5d592d28c0b1b14a3a4603969e33c45b443e784263d12116c7cf09ca301488a413d92da255a077c66f013604f411685630c66185c643957b214609cc077422d8cde18cc09e85630c2e026cadd90a307cd04f62b1866f0c66185c6438d65017a4c5c09e822d0a92151c2758dfb2b1a1f1c8ab81b310cd125693d8b2481df12543e2947117e655cca9b85490fe60574207806708920f4407744958ac618cc30b958d10d2124c6fd43e797c654da116cc8702d2158c3198617027a15242a384eb22ae1044755413d990e18cca3c86a70bda4bd2077cd650ac6186443487c517e654dc6c8859302ba3f0409e80ee83ef2c9457193df162103be22383e7089502fe1078cfc813703bc04d867f1a8d026e24a86c301de19fc2b181f70fa61f5411680bf0136181c37691f70b16) (ReplayFast.packedGroup 6 0x38ee879897a9c67156435e8956913f2ea40b78063113d388e29a961c97d7165c2858e0a8f3f04145f587030e021e7c79d4dbd95d621e45734d91832a194a6a6c5070a161a9a698c5ed1f3500f6089811118f200f25c8ceb9172206e42e14d1d85ee320495490be98a31e045ae4ab38d863bbc332d1f50e2916de35086a9082f063c0eb43e5a4461652194c1950da20ca21eec1950da21bcc194c50b08c24f8c03343159532026c55a42b18bd6409a147c25306f509be366845f214903c63588b2680bf479c3a3805f00361b34867805f00361b34137803f01e24ca2137c7470f7e1c4c11782bd21be388c434418d84de026c2b940f1807e1d1c41185eb188a4af407895f7285103c63a388230bd6311c02f801b0d9a429424b82b106de334c2e48c450a2600fc18d88571eea105c99a83150956119c00c8119104a0cec19487c3051e00548ab814b02ba03c41d0818d1fde2c3c55e8b0b28422c1c170915109021ce46a642b1807e1d1c6698c45104617ac02f801b0d9a429424b8c47257a0ac43c883298e263b5411742b18b9215cc18d8857266a0ac41948d2116462d4c1ee83f518a10ca6194896f2c320f767138fd30cb22b12194c48118da4b64312914286372b445818b3f169e2da489380431c4e0c5e39c8fd909890c5602f874700361b348528469104a0c5440b42b1963a0fd472b428f81de0a3c57c86b115f90a3e40582b110e20a3a158ce3b07ea36f2147cabf1b222c8a0c6c3a50651017e3a38c4507ba017c0c686cf156506363a3803f188e311441183dd00be0f943df8791104a0c6c18a8317150e07f479c833b0bd617246698217214a019414786ad1022569c40091e71c461a6481086170ae616dc33282b11cae06345878b190e7212046398625161919961ce8397036627ea2dbc3eb072e3dd21f2c7110e2e1b3c2db43dd896249bc7c2405f8e8e208c2f585c9188a334c01f8c471e72017c85288111026479c1ee836f0ae60f948108d1d0f221f0c71986651a620fac0db807f0186031472b914322722584631914d2651395e5798b311682391c599894318a331448a64e33abe2445268ec7170b6f124411743e58e8e1efc71085b687bb1d1c8f38c4707ba1efc43188650e2e19ec15e841487bb1d1c02f90a50d5a3ce4412833b104617ac6228cd3007e311c158935527b206367ba939506520e945818b89169e153c0c64329963e153c19442b1807e1d1c79c9355007e1d1c62288230bd63ce462392bd2652334c412833b07ca052c85288110d5a06341ee8717045e02241588d1d1c46461c2b9ce331cea2cc21eec7c10f864ab42a78e7524fa19c48c3418d9eea4e540c682eb101e24841ee961887cb4af47ba9153043a1c54356932901e34e5407889192c3252dc8c98e2905d6153c9c943dd90e2395a078c9251c524d5202fc7471e72209419d88230bd63114669803f188e005c17b86cf02321c4438a87bf0f82459410e83dd0ae619c402f841701e20c8c1d083e509d6455c0a591591eeb3dd4a49946ea2a740848a98919124a55049aa5159a6524af48a98919124a38a4a5b51578ce2186c34d81bca2a73b24a10833681e357c4078818b037915ce3a388230bd6005c17b8c450ae64c828a6c85f0cb258628a1cb5316ba1ddc5ab4a7394e62d0a89cc5e30b06449e2408b68a22b0c8c7f083c7224d0f7688a832307b60f74893c5492c69445618c80f10326215201fc03f04223d027c2c7c10fed38ce73a8e32807f00fc36187472c463e12883cb2d0c4a2c7287fcabd16164d04a8549b9a9263b2201fc6c30e8e00fc7c2926f096226e486fce351a393e163618f851aa904566aa87c1149d00fe3a386c3007e33ec86f81150022459476a41158ada045286fc7470d8600fc2b687130e2a1f0c93f8115822a435e33b85e50b8143366c68130a18f41644f6808719d51e76113849f0f3a1c0a860d07922e60e6285fc1b90b7d42c684c8ceaa15f06e4675507d8bc202cc83e9058a14739145948ae71aba2bfa84fc835106e2d5a82cc5e10ac24164603507d8bc2158483e9099810e06e44f69252a0fb33ac08b85950032193c24740b38ac2165c95780b300323db660394890b85226e2f7856721bd04365b5830111362d040868b870e6a175c9ea881e97a31e0c5e84991867635d2086c10d16822dac1808991213e42645978b750e8e515c1048d151eda35e2086cb6b17064a845a08b6b215e128c487896519c62cbc83e810d21462d447698d9ca15f2d042ec8ad328062dac48790a31eb241f459750a39eb22c148bd8b2ea13f41f45a08b6b121e26441a882091a2a41dc606410d921e2594569961501a6176408650999682264435787210412303283ec3b507462e248798b1aa0e32c146af8b74a033126c24f8ba282430b8c4c68997175e0c9c48a89f7048e04841864ffb86860b8c7f5c73521d13e667ae8fea9ea71afc4ab4f3f9e4622d2275c60909d53c265a0826f0b053ac65a98ea98f022d62015c09b005539d62a8854f168539be00c811c956f0d6c1748ab69ccf14b429c86a89c63479c8584e0381da0da42f792130291349e2a88b5e9a37044493a4cfd8b82044c67e48f383f223ca5f8c8150cea42ba5eec353076a18944b44a5f8f9e1f24259481b8d8a1bcc109821123d619be28280668c0f2c7c2e68b1c89472d042408b6a845b))) (q (q (ReplayFast.packedGroup 6 0x28f480a85ef0022004c00a8ec324fa01043fd87d9022a39f42508749219601346eb81df251e0fd44dd822717c655dc8eb897b1342268c47f892100b23f744bc8fb3065e122c8984be3844e1cbc1a284a113760054009801112ea24dc01886ad1012202c35d86b914a6247448f888d17ca23fc37787030b6242840fe8f6b244128f60098015002201547618a3d24f9109e8818809084d1fee0088013002a0154761927d0ff6405451ec1df251e01540268dd7219626ec00a8013002228f44df8d651536155c32c93d31c7528f60ef928f009a58423fdc0550bde308473e86af0022004c00a80550bde3a9c93e8c211cfa1284865804d1bae077c94783f519263ecc11391d717ce3f720efc055009a375c8658015002600443fd8ec31cfa49f425081df137e213492783a11f660fa44bf86af23ae082487641df80aa077c3ec83e98e92306a0efc09b153620c43fd8e7d0daa1abc3fd8e7d0022004c00a80551d8649f4250809b1536155c0268dd7219600ec88191d7202a266c521895717d23eca02ad0cb137600540098011126e00c44e283e912fe120402a871b0e8e39f409d86af1536154451e8be310621894639857f2b461ddc3c481df12c20bbc4d98c11127e33448eb8655093e126c76885fa97c728f400a801300220fa44bf80550e8e39f435789c5090201346eb90cb12ea00c44df899f24fa1284abb897b04fe32347d94a3d8026005400889c500aa1d1c09d8a9b07d225fc73e90cb009a4a3cb0989bf1da620dc2a889bb002a004c00895a305d638ea02ac015002600441f4897f138a01346eb90cb00820d1451e8979013604ec02a805f214a25ec7d991890d5a570251ec013002a00444e28551147a26fc879897b17c6479c7d94be3a1960bac0268dd7068a0054009801107d225fc4e28a23074640547c885f1184239f251ec013002a00444e2855107d225fc39c804d1bae432c1a28481137618942bf896712d62f6c48a8a3d1f6608241da90e2947b259c4a4896118220054009801107d225fc39c89c50902432c4dd805f19a639f480a822700fa3bc47a143e980260054008804d1bae432c02081150e9239f41f48fb317c650fc4d986b719a640548818a3c9b9711d44458db897c7005402687490e1b123428380652c690fa600980150022010408a813b153627146e58013002a00444e28041022a04ec54d855121961d240268dd713760fa44df8be30e1a20ec42589b31a4a50fa386c2e3101e37bc48a84730dea07f4386884c97c7005435693f70dd90fa6009801500222714020811502762a6c2a890cb1cfa1d240268dd713760ed441883e90d5a1adc37789b303fa50fc62f847321590fa60268dd7076a432c171880f122a40b441185f1202901361f4804d147b311493e404d809a0fa46238fb321961fec73e90bf28ae40521f4c0150026004401d90cb009a1fec73e822701362a6c4dd871b0e9225fc35783e924fa12842ab90890202574480a43e9809a1fec73e8015002600443a4897f0d5e1c6c865809b153626ec4cf8ec322d2271441885510c4a12046f78c7317d20bac0fe8fb31d1a25ea026c0150026004486589bb07d23ecc1b38d7517c61c6c3a4897f009a49f462e8ec32c86473451e404d9cfa1abc38d8227251e26ec00a80130022128467789a111fe01644bc804d1dc640547b2880d1c4d2f8e1f48c471f650fa6180928f1376004c00a801100822f8c79c80551536445493e86591ce21f6408a874907d21b147474e7180260054008830100761b547385115802600540088f39138a2f8c02a8a9b0aa20c0401d8f491c0e25fc511901506d617a49a650bf844e0cfc171810120d236bc4fb4f39a1960b8c00a801300223b0c771927d202a17ac4118c210e9239f44bf8e578d5e3d925f1d0cb067e0b8c180928f1376004c00a801112f60fec5f18ec31dc649f480a809d0202246448f8c2b11fe250c4bc8d0b22d2558418580c505612f8e0098015002227144bd90cb067e0b8c1808041217e04543a38f3912fe2094104836b202a395c4cc8be3121542fe009801500222714865928f07f60cfc17183011cfa01341138a9b0662154448c8edd0d5a1abc3ec87491d1d3b0e2f08ea69caf004c00a801100823d246c987470bca3b0a6e5c6210c4a395a4ddd151202a445415a8011002600542e48dcb217e3a9c93e89bb2196454c6eb9145251e1fec4118c931cfa1d247d98227094225fc67782090d5e266c4d1898f064e1b8c25f92f2a2a7454480a8011002600542e48dcb217e3a9c01d95d0a28b375c85f8015002600444389144a2a3004400980150b9242fc75385d324f9445685f80150026004488a914598aa26fa88ad0bf1b96004400980150b923a9c93e85d3202a3b8c43e8dd6a1bf1dcc4d950bf8026004400a89c5217e172c93e50bf8022004c2e48015228a19d49728dcb104e208c85f85d9202a0dac1b48dd72c26432c7d98877137e0b8c15a90f318421d244bd8e7d12fe433e1d18f90a17f17241838dca9fdf03a40e881409fb3191c2ca4ea78ac23a9a7c2c7771365372e7d58013002a00440208f4929b6175c2ee89c5193e40525e2c6911b9526ee4dd8e7d178a1cb47d549bb8e361724009801500223e1441189ba9f0b00446c980131e92005402085c90e36536c761cec30e293cee1b3882a9ddf21ec72bc84b137d) (ReplayFast.packedGroup 6 0x2b8407a89c70fb3196439e40f58022338c8d786a903964bd40d580f525fe1f64660446d8c6e191c2a685730bca19dc86b89b103561aa201dd1e721e64624425864b0c6e21347028291051a11bc3dd833b13622004410803b0ede13a400c801b08da2ff201dc84b0c9618dc4268e0505220a3423787bb0f6e1ef44bf89b110021c6c00887910742191c31090f319c6204436986c50da2453c01d80c528d60c2c488890b12263dd45f28baf11ce31ec7a68c4d17ae551a01dc6d10da600ec6718fc50d52072c97a81ab25fd26c63f78a6288df1db43b587fd08de151c274497f90963814426828d0c6e1ee4872897a8c7b246c47486af0c7925ee425876b0eda192c36884e892f32d1459195a9161d24de9dc88650a72219a497c089083515de2bb831e8fb315ac2e0432f85ea05bca87841b1bc100ee041808100fe013200ac6751c3d00460088013002a01347d5803b003a0ad443f8dd6856b0cbc3ec8013002a004402089bf006239f43618c1d109621341ec83d70a162f1a020c0311cfa005415a928f0022004c020803b12f20072197c2b5251e004c0088015007600740208031065e39f201dc2b5251e026c54d8013002a004402080311cfa00ec0268fab13761efc6aa874112fe207c4e58c6d185624bc4df89d91f66212c92786211b2a2712497cd93056a4a3c0098015002201040188e7d0f7e35544bf8d0f1f090ad60268fab1376004c00a801110ae21b443a89bf1bae30747d98359056a26cc497897f0e6e0824358881f1396263c6068cb313890ad60268fab10e60ad40188e7d0026005400880410d961edca41492f806239f43618013002a00440208c770e86501a3f5c30d061205fc143892e83bf010c27a4031809a3eac08a8dd7006221d494741158026005400881150062077c9474451869a089c6a04031809a3eac39689bb1e920054009801101362a6c01d881f139600c42ab855124fa325c4e2403b809a3eac00a801300221faa018c04d1f56005400980110e5a26ec01889d10fd6207a018c015002600440268fab007625fc357809b153626f48b4883112ae263c42b8937006222345f2897b0eee3eb43c089c10d5e1cb41a68227121a0bbc1768bb519de148422889b10f6925ee00a8013002200ec4bf86af01362a6c4de91691062255c5f48fb318da26ec0fe8d77138a432c61780150022004c175897b17d23ecc170809b148e0efc9134d778c4a35da4decc2b002a004c008803b12fe01347d589bd1f660d644eccbe9041237424decc1d185d227e41d89bc82e71b147e6414393922ebc113834d13a22f9439686ff10160cc46638142807701347d5872d002a004c0088e711bae1fac01d8173196626fa0b9c04d1f561cb47388dd70022004c00a87eb219626ec40f89d117ca026c44f880b148e24340b9879112eb102c432489f92ea3ecc04d8a9b1e9200440098015009a3eac3968e711bae1fac01d8c9724fa155c43c82b51376207c4e5889f00ba26cc3dc89d892eb26ec04d8a9b009a3eac3968011002600547a487eb103e2724663803b192e49f461385571062432c1138baf13a22f944e58975126e00c45f489f70662255c0d28d7b116a0aac0a147eb869a270201dc04d1f56004c00a8011138a1fac8b48879056a026c54d8625106215443968e711bae26ec40f89cb13a231b44aa8be50afe11cc01d8fb32196227c4058a47121a052c0b987912092102c732489fa196089c0268fab0e5a26ec40f89c9175e272c04d8a9b10620054008805d12ae0cc44d986ad07d61ee4379876b113e34aa01dc013002a00444e2809b153626ec63685e3018a255431288310aa201347d5872d00763d245f48d3f00ba255c80a89b30d5a07543dc81410ed2179c26584e90a02141480185fa8fd701347d5872d0fd639c604d8a9b009a3eac4dd80150026004420f835f10f626fc77790f3185e18847028647109a25ec7d989c5052620fc5f4881f0aa2272c639cc6d1ed2255a617cdd7009a3eac00a8013002221ec6394a47802a004c0088be905d63ecc64c897a94574bb40698a2a947b309c39285571a8a1284908865b0f3d25e66c98d0f148d1fee6d4949e83bf01344368faa80ab359409d404d8026004400a804d003a01540ef928e8fd7338c6eb40558026004400a87eb1f6601544e047eb8ff639f40098011002a013400e8729185d01563f5805524fa1fec73e830110462094ae6836b12f11fa6476899b0fd11fae51e90cb0e361faa51ec013002a0044026801d1bae21f44df90f31bae432c009801500221fec02a927d01362a6c2ab8e7d137625ec20a88670caa316c48f8a3d1c7723fc2d74c2f8026004400a804d003a30bc6eb887d18e7479c4df4c2fa1961fae02a927d01362a6c2ab87fb1cfa004c0088015009a00744dd90fb202a040425085b1044e42144b987eb1f6d1fee61787fb251d30be00980150022013400e81df90ee077a457c2e50aae054c07d80c720ca22bc4894be385ca491a549cc2f0e0528f602a927d020e004c0088015009a0074394809b153626ec4ba89370062247448f8be511fe309c25091d70d721e7a4bcd0bf20291fee00a801300220104549432f9b26343c86f40558bca004c00a801100823d242e28675002a0044009804d003a4a3c02a81df9bae21bc08acce3137d015600a801100264a3c854804d80aa)) (q (ReplayFast.packedGroup 6 0x14248e0959900750cae2e58ecb065628845508a6516aa2c9487c81f70746242c0a8815306f62f246638f81054a42845cf523d95da2dac58d8b2f16ea3b5c5f15227961e2be4591954b16c236bc62d50cf968a2c2c56e8b1f17c62d1a6d3cb3516122cdc56d8be3163901568db874700a925e61b68827236e1d1c28485c90bd615cc8798979244246246e88da715722b0455e8abf159257ec8674da7a31225e46d3896f1856395c87c522195aa2bcc5118abaa42f485c57b48a38aae228a90ec98516be2d4c5628b0d16662bdcae48b54a42f2d4c56f8ac518d62cca909cadf0aa22b6a6e8cdd115b9287e56b8b09143e2c3a8fdcafd162645ec56551f9810e02143f040c3818601fa8fbd2b523eb438c4334e8995de3a245844f8b9f162b828f1c8650376218a8ecc40f089107e60c48ee9073207e413851cf96360b9457651cda4a22c4c41f8b569a4f349c5a051c987f64f728e2cb470cb22d52827d04f16a518f68c4890f0c7a43e24f7cad513de2be28dbc84b109a0654411864b00ce0a4434c88008a131d248db8825109621340ca82910876019c284963488db11b442551b78e92200441186991095124615f8490a34b19d443187090b89063e9028063031e46928d8c69727ad46be16b840d08954686206840f21ca00421ebce0507ae46c28cec1d506ca0f5422682d91c0a337a0f2c6bb12ae0794380519589022b02332c6650e21464e1c08d690c01461e08f81c4a303053c1be49bf8bca26fa8bdc1010696369c6d78ef482e705cc7bc4df5895a37d28bac3fb044e2f543978be7269545ce5f38bd490370bdc17c807e80173234425884d0016065440d40e181c201fa871c67921c53a3e11e85e50cea005486f8c83137912ae36186ed15663a3c25593c0a2d3087427d516586d217c44a54c03980617128accaf329b24d9a8abc6c51df5454e0c58447089a0acc16e4f798d8a2134425819500ce0a4c1ee8f7882e7212c5f0850b02e5438e33d80109ad3250449442fd85fa01fa38acd6911f913ee27d86850e2906be3f786ab035e1a827b4c7bb0f7a00426dbd1511b6d24be043892e9d8f0bd41ce4e8585d642047644e23902216f63b585330edd0cbe3e58e84830b388c17a818521c61b2c40b915104da3da20c2ce2305ea0224135950f072e0b04835818506460c7c9168fc7102e0cbc10b86d10bc20194763836f09d10cbe04482f51f8e205c2e182170da216f403284e91d8d061617a950f04d60e5c8358411010a02d40c295f1065e19ac60350e39c460bd47b48a8704da0c8c8a888170da201fc05a839921c600448a78080a1c7021c8b7841a9ed30e5c1ce90e3036645bc0084e2385ea3a341df8367150e0c7c1cb8f69073a101c00880b5030a57c4835816f0ac217842e18e7f1c4545462b6856b00fd451688e83190b2a142c2cb513181d206542ca51158bde0da407581449def17bc77b51038f022d4a628cc5116b143b66288b529e073c0c08550e3873a0e5c0d9841aa1bf320c85690cb8826104400850ad9906219c91c90a98d12004282fcac515762b2482f8acaa14b2d6457f8b6f16ee417e171905e81c7038c03f503d85c658e27a8c5cf207a3d42842cb75165e2c1462d8b1a838315442ec85e30afe227406880c9038132262b78c88a0bb09b4a8b4f178d723c5a08ac40f081a0452829d2db1709405656685d51695003e33b800ea0071b342568b91972216fa7ecd3ed169a174c5674d1d9f563f645678d1d0ac2415268ecfab1fb22b3c2e48d1d20a93f667d585c927da158468e4fd5a3e649da7e6c6ef0dda084c24580669f8b03b47d9c6490b2934763618db714d63472700cad30f2a2b2a68ecd1d1c013eae8ec8acf0bb22cf27c2d2a9095e00441df840902ca37827b4c409072d3ce620480109c03205417b93d08ae315c42b7807e810306ec700407f80fe0202041c8df038d0206041808100213c1e31292d89de31edc3fc4eefa46a10242244ee196822b4c5768d7906ae549a635c0d30bb2082419f82e3133231ac4fc4ed186d63f52761c5f118413a9e3e187c1002139f62f986a49cf319645ae4c2d9f6a30b45cf4e718bbe16fa732c6cb20b9116e41c883f16a2026c5a1427b9062249c4be837d06f617ec0f4845b09e609ec7724e1f8d621abc565951d1591375e5888b2515f635ac5644dd195862cc45118b4485130a2416e451d8baa14726e0c809007200d42da4d9596160bac57a4d93913e272a6bbc67510d103c60788b229aab31bc42a4d0f82022f646d78942882f105c3504cc183da08ba63bc0f7192d30be2f68fd897fb23fc4a14a379be22f9c22840078406001c51b830902fe3b825f4c839107e2cbc04d8b2080631a24343803097af00d401b89f7149123de47b88871537054ca504a63a1de45b4523c011011719e404549d98412191c7ec8593018a11cc82949c58aa219646e049c1841a2c124dfd0f3047a19d470f8ce3277226f6ab69204937715d409d8af721e62bbc41f8afb0aa2209c8f38ad514462f8c78349b38cb252d24d8c73f111a25245e98e790989193642586ed08db142c66e40f5a05a2a7c578403b9096192c7028637109a0a44146846f0f7a1eec008846d007626c48f3897f15da43cc56b8ce315b2212c31b8adf0c8e2b6c325864d109a3814148828d08de1edc57187bb0f7a188440088210e92) (ReplayFast.packedGroup 6 0x2d72653d15104d248b2601c7cf0fa200425fdc4af022e17124cfc99f13df0db465349c7958a2d545998adf22522bda4cfc56d22a243bc11e85e50cea48ec0468c0292f32cec59c8b3721c22bca284cd290017002c0b943e185f24aa433241f78caa33420f5c2e511f9015625090871a8900ee62a8ce3007607ac1f091b70e36142459a8af3163a1abc02a8b31133e31745a08adb13764d8202ac4a12aee43cc584403b83d60f848db8747166e3b8c1f091b70e8e2cdc915850903d6011402a8a43007625e45ba405583d615846d7403b87c246dc3a38b3703d6015402285091486471401d41eb87c246dc3a381f703d6493c59b41eb83ee493c0f5469b87f63a120f5c1f7191a0f840f580550a122cd45998af315822c24a6c86af069620fc1758f651d0a2cc44cf846e83ef0f840f58055236e1d1c38d85090d3607dc9158b33166e2bcc5608adb262a5364357835700860b8c123899311da391c6158957133e20dc77041f787c201548db87470a12271c59b907d03ee47145ba8cb312f1271e8c4869b07c207ac02a91b70e361abc4e38b3315822b6c584931529b20d5c021883f17f5271e34d86af231207ac02a91b70e8e142483e89c715ee2bbc4f78ad4938f46dc3a3850920fa1a6c3579189138e392e55c8f6515b9271e8db87470a1241f434d86af231207ac02a871b04120cfc4e38ac5157a27be41f8be3196643f24e3c22700863d941238b0b08b60c9c407469b87c246dc3a3850915c22d8459a8af9158e41f485f8b448b4b16945b043d78d360f5a1f0cce307c243cc8f38979933e07ac02a91b70e8e1c6c284803b231219544318cd10f2236ac8e688e7219e242c9c690f88e9f0fb474243e1a3ce0f8232fc91318f63b4c2c045a595c6288c56443e183d601548db87470e36142401d85a507c243cc91e8ecb0cb2433a1f0c509236e1c6c3a380550b4a00ec0f588410e9e28845718b6114ca2bec5928b751c960b8c24090f3041220dc32f940d0c7a43e41d18927121654541be8baf0d66054c1f0474fa36e1c6c28488410e9e2c8c5288a8d15e22b642408227067e25e44dc827e8e9f14248db871b0e8e01542d2803b0caa07ac3a78ae11b322be45b5833f044e43cc2f2883707ea4bf431e8b0f104e2d8c49383a31d0a0db41bd86ad049a1dac3f790c51ed11d3e8db874703d6142442084810e9e2b54582883721e62f8ca06474f8d5e07ac1a2874f15da20dc1fa82271d0a271a3a7d1b709021c6c284884105c60d1411389bb18b6294c3a745a596a62bdc5aa8b5f16422b7c1718227210907ae02a91b70e8e1c6c284880d0b4a15cc4cf8d271aba371c0f5855115ee089c4f78f5918ba2c849099085868a26ec52949ef83d615448db80550b4a15cc4cf87470a12485c4f78c8d0bb248720f5d1b70e8e01542d28dc70a1235742b9899f0e36421458e81eb183a4c52842caf31a4e20348ac89bb23ce484a0f5c5a5236e1d1c02a8dc729b22bcc50885730e363d644f7834b0086091c47681eb183a484a0f5c0550b4a2ccc52a8a91236e14246ae820906ae1d1c6e3880d10121c6c3f18841131e30ac3718309061a11fc14380cf024a2c2440688090f1e22a4791822103d5371e5aa8551166d35765a98551166927be560855115891696915854d00aa46dc02287470e3614246598d5d0bde36bc4f78a430aae00ec5a98adf15ee2d542d2833f1b8d36be2f7850918ba209c01d8655180e0ddc09985950b2e193c8144d5da36e1d1c284871b245632cc02a89d913de41f42f09287104d27be58f8b4515ea2d1c5858c5b1376493c56e49d9901a20242ab8ac515ee3d945aa48cb95ea155c57b446fa8c62d02195cf690ff90a466d591cd12ad07de671803b80aa46dc3a3871b0a120cac4cf803b15c22be45918b5316c22dac11392fd106e0fd47ee8b631236212c4f1884d10be1e44702864b051a0a44237403b8a1246dc38d87470656267c02a803b14422b8c5328b5515f62c945ba883704120fd48798b1121f224444858bdb116627c40fb815102a62ebc1f0c3f50b3a487c6ae85e5104e223c1b688cb07c100ee195899f108200ec4f789d914a22a345788227067e26e4583827f245653e24ecc32b133e00ec4f786af00aa0d446d78af7160a20dc879918915de0e8c5f185e5179215344ec8af29b5f46dc1a887470656267c28488411b5e421462d922b09461d3a6d7c2e307ea2f524f7cad515b2316c4e3d0f315ad00ee35791b70e8e0cac4cf871b123a2f944e38aed298a00ec8e049c79232263c35791b70e3625e44e389ef231208249158c0d15e525e648e8be5111a24644c786af15e2089c8eb8209067e25e412349ef923230ac2848351138e32ac4f749c7a36e1c6c4dd403b8bca00ec41349bb923a2f944468919131e1abc11391d704124bcc4bcc4bb1f590cae62a90f300aa15cc8db87470a120cac4bc89c716122c2c4dd8b10938f15cc4e38b33107e369a4e3c57312f236bc35789bb138e2c7a6d7d18915c62d5457d8b2521f244d441f83450746242c5e488b30d5a36ac1bd87b9249126ee769873c92f32cd45878b4516c2172ca9f8daf1a890cae02a8573236e1d1c284923d1d96369c86785cb244e14248db874700aa15cc91e8f751d9618f44f1885f124e433c6d3918912f2210424085f11376209c19d924706565032923d1b70e8e)))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2aa45c18aff16522b9c104887117022d2c4f9891112162f6c5d78cc713e2428c90f89b907e604144458223116a127433090a11d3e155c7ff4d1982222d2c1b58ee3130e2cec9a48b650b9617c466a8ae7008a0cfc88280c514151f9687d87e52a3a27023f2c1110fca2e0417f8b6516522d2c04d8b590aae21341d08aff2a3a2ddc358805719762b9a02bc2e30412239c02b47e58222210417f87e497f7211c83b47e5aa3a4c2a255c40b088d0bfe61c87450d8617bc66984ab1dfe13ea10dc5ef104d0446864874516ca17a410d81110e361f9404d8b5915fe2aa45368a2921be324ca7e8817215a2c548c491e1104e3d645738b7705fe0facaca833b1652082435889f32a2a2f24485847308fe11dc59d877b1166226c75b93df03b23b923f2c5e9192617a476d87e5189d04465fd87070222170a3f2c5e91872344c5c18b290bd221c45c0811f1a322d6480381350fc934665148a6d17062b9c57f82e316523a9461c8b65041221c45c0859d106e43cc58a959513e624444858bdb175e22cc4f8921f21460df40a881531e05086e62783690dee086a653c1bb1c25320e753871698ff2b641fa8aec9887356431992de87c30bdc1f04c01a4422be25fdc6cd0d9e01fa4e0c9c1013640849ca8d6506dd27064e089ee871b219c63f838d14bf104c00849ef9d4636bc5bd49c1a1e647324dfd09f16fa20ec5af47cd80762ca45738b5916ee0d14171889f044e4bf435b891913362e0c5ea8dcf0dfd15b609d87cd068a267c4df89c114d22d5c51282cf044e209c1b690f3023e15b45898bf5124e24ec1d193df085e3a140a9814f02a21aec35c88872b1527064cf90e0937f4384572499fa1e646223e6cad905c6267a2b6c91b11d21adcad08b128883075c7ac856d0882086c37b81d70bd215843e6803b15ce2ca4397884f02e658945c147cd843615b422081d70bd215ac2a689bf15ce2ca45c082e3067a21c41138b830cea302c11e886307d61f341398b76937f075c2f48c450e92209c2b486f7137e47bc2b0854d13822c7456c8b2305c61204357820911ce26347d649c18dee26fc4e0914b15d527062b486f7137e47bc19d85610a9a0b8c4f789c11ed21fbc0e58c42938315342b0833b0dee26fc2b491ef05c627bc2b589c10966329c08986770b89270633989c093df089c37b8dab12ae246462d8a531d3658c24e0c6f7137e15842b4856b138217142598529011214dc35486a103a24c9432949c1844e0cec38d80f713ee26ec9e549bf8ad6439433a80150966004408985c48adb11042b68af115fe2c0c622874910e22c1468c92bc8adb00ec57f44418fc615b4220884f138115b62b685610fc6086c37b81d70bd215a42a6884f02e643cc8e69189265621dc4cfd0e1164d05ce41181730e9515b610d87e30dee075c2f4856b104e105c33a886710c61f348b58e670a6e15b23e6c67522de297c902856d826a171220bc7e32705086e0eb85e90ac215a48a888151022086c20b803b188a1c6c413833b109e15b45c18e4516b22cec5b78aff106e1d145b285bb09021f348798b148f9b2b9c10482e3165256544f990e71216249c5d7837b18023f722b6c84f007627042b682e3109e075c2f488270676311438d915103b215842b487cd141a29445468b1d16422cbc7938481041243cc4268b070742439c5e487850f06249c3598ee51c51213e01d89be8f9b15b417181d70bd2209c19d8c4522a207642b0856910ee2dd45a08a3514f22ad43e68745021a2dac4938bc910061acc3c190f30f0a3dd458d93df1dca2d7a3e6c3a10746213c58d90eb1c0915b601d8ad915c63a3c43b8aec882f075c10d841715c62bac76193ba88832bc443e8b02882f075c2b684410f9a105c9c147cd964a21f45b9456d8ac23114761871b0e922cdc5928b7316c22bec1da8481041221c4a8a8b751a3236aa220cb2916de2e0420b88711705105e76185e9104619d460591a5190604d4902421b9eb2075e4cf85610ad215b42b59151102a15342f289ef188a1c6c413833b082e00ec3a3874923de35e40eb84410966023432a867700222fec8c487cd03fa086c03284e92a0a36ac148880f1232266c48a912b182e29dc77c8ae28f9b4624008856922a220542a688111d66329c1488dab13362784474880f2256249c48a8a7707f63a1442f821d2b1207ec126908c811b00ec62285e50ac215a42b685c5011a06ac35286a90a921fd46c88bc2888315b404386730a8e045c2e286a90a6e11043fe441793de338c20b45bbac36213220bc5e513de43144138c45133e15b42b58811210a1d1420b85bb0ce60044a4187cd2615105e2b681170b8a105c3848ca72615075e56881d7167d431604381cd0cee4812842c74b0ad20cec38d85610ada15ac40a8811022e43142e284b30a52505c35486a1087a44046928399210a1bca862c5690e3615842b69151102a1534408867300222fec8678ca71d6642160fe89c723121b9c86d92b9218a2b4c57690851635436e5688aeb167e589c58150cfa31247bc4bc86e721b643145c0960116054316437908796b22b345738b15210b17648374bfb84ce101c1cf920f072d105e0438bfa831f063c733852d082d41f60c78bcb835a48120e1c1c30c4e2f2c46741d795d6288c5b4418fa40a063c0eb4ee1909e4e0a2dbc4b30a52021c2db4daf9076) (ReplayFast.packedGroup 6 0x2c242b68abd2236258460890b916221b0c3a28cdc8adb00ec58a897b05fe17c4577856d1621437e01d92c892f72ffc4bd90dba1b647325ffcb190c9e026c533497b99c62c1c86f8b1b12fe479c58a8aef15ae212ca8e897b0c96191c58887911ef22ffc58750dfa01e3b2a4bdc09b14ce2c64426809b2a720a346d0897a8d131a1c34491e8a1b7026c9ca4ff989023fe2402c805101220347984bdd988a2c2c01d8b1901362c3441185eb0be22c2455e8bdd00be109c5884bdd95ae46245ee50cf883e52dc8ed8877219b00ec58a50c98e0e453a856d1f30b250a3e175888b110e22d4977828ea1471bc4332509f83724a2a848c5ed0b2a03cc06f508b8a9614a43398376a10b125c32a8376a0f719148f9869105a53e66072881680ab1abc02a4de9a19a16023cfc1070f3d28f62e88a3c8fd31c846f44173807605ca18dd4290635070e06881c2800b00147cc471d8e3a1fa2090c34b024135ee4058d7a98cf58ac6334d878b3a361a747c03b1d1d28ae2ed8a2a93671adc4d949bb8e7226ea80dc835239109be00d826ea0070b8c83d408d811a466a51bc72d146d3e6e8a8946a83f70bdc0fd4ce98ad6400a2b3c71d19d105c60b8915081e715947cd40e58aca03ca03fc0e500fd057e0af807e82b3056403f416582ca01fa06fc0df00fd037606e807e82d705ac03f40b7816e01fa060c0c100fd02e605c807e81e7159c03f40b5816a01fa04fc09f00fd006600c80f282df00640b741198032046200bc01702dd045e00b811698cf2b245b78c6716493ffe5c08c6716593fb68838b209fb72b9c7b9c87f15b13c0e43f8b249dff21fc58a4eb7913e2dda752c87f16753a8e59d887f16393a7e32d810720853a4e5ac8b5d10de2d7a722c2fb024d38ee00e8acc9c2715cc5ae8b03167e50f45688b4f123e04042e786591c75380e7ed8b8898ff31fc56a4df39642154458e4de584d60b0a018c03126ca01326e7d16d1b5e45bc344804c9b5f45b443188670f9e103c0264d91a7de2cb26c3cd45260d35e66f98abf06962bc2523c7d10826104452341fb842207ea3e8c86710ca1f448714c9f964a2c7c55f93b115e129ae5358e9100fd303e2e993d291374be459b47cd97122c645818b4f22f62b42088c44d0222111a0b0c16100fd038637880e1063d193eb108e931631004e00982691bf90bf660c8f8718090bee17d82fc8b131cdc8da432d861a160c6078f9c82230acc9384109869a27444e4814317ca2ebc663920923ae041c404880b1af63e3c15588b4803b17c4084801d1676044409d8b590aa22dbc411882719261c6c57f836b02e61f32084c8230b12324c57382e315fd02ae40585cb094215444b7899b0e16309c2d888e50e02196c055832d055204222c4c01d1676193c5a585cb02222dbc25085890e3604ec5ac8b810c4a0be45548a6d145232ec87d8c0b15ce2ca419d83b51ee6035444d891913362bfc5948b6f044e3f746e7870291370ed42e5855118da30ac4ab8f17113a0ec435d95868c9f162465d867508823fb22c4d38306d62e0c088801d02762d6459d8b810c4a2dbc7ac8b4b094219642e58ccd018a0fce0229104803b3b8c594801d16b2026c5c183f310e22e021f9c3f3003b00740e8c5ef1045022e07b89f6803b226c5c1864f02221d2c37586e50c9e122424585f51dc62bfc08e8ae705c617bc0888b6f003a16248f9808b16ee07444f682df1696290e33a85be85bf12842ab8b9683a319e449b82df10cd022e0458edf28f6438c00881cb240900762f788270bea193c57f811d15ce0b8c0888b6f148604d409c81d120b216540338b4b0a9a159c250801d172e2ddc1318e231dbe4b5a5cbc6b7113e5822521c6a50d5619e42a5489b9dc62ca408e8ae715fe044442b93830e362dbc3a592fd1a522dda327c5ef1db6290c5c0811111362464615864e913748acad2464f94862e0408e8ae715fe0cfc17185ef0c9e165c062830b2b2a48ac58a464f8bde290c5c09401023a2b9c57f833f02222dbc397889b05c615342b287cd003a193c2cd80c51b0e0c2a327c5650c9e194496b82631c4613a2521c04502222dbc397889b023a2b9c57f85ef10820be45218c9f018a08ec2cb8d79169620442a6856506d6128400e8b29076a36444858b9718bd364657f8b6f044e0b8c6088baf11ce1c0cad286b70f2253d45bb4c9f9486210417c811d15ce2bfc19f804511360b8c0888b6f0bde327c2cb859b1af215342b2836b003a2ca41da830b121647cc473820f0d6e3d145bb4c9f823a2b9c57f833f02222dbc113872f05c617bc6c88ee3104e2ca409983b5061624444858be5175e3f741f588650f221c0c24b9319193e2d2a6c8cb8310e23b8c5944d7984764242521c1110bde1f5a17ccb81106247b404d8b58823b03ac1b485ef008a380c6ef9115035635e462e811d14860be4245908b2be60c826bcd11506d217bc6ef81ab11364b1408e4d6585c61abc19f87231e393466113833f0e46406a5dfc80f108e37924dcc151177d167e07b894287e7403c5ac41118fca2e0c0888b4b155229b45148aff1a322ca475282ff16ca302c19d836915ce0b8c10488711702344c8798b15107256544f98d651222242c5ed8c63175e22cc4f890a3243e26e41f9837b020a16842cf888b0446093442f8057116a1e443d586ad0ed62dda6b2ca2914da)) (q (ReplayFast.packedGroup 6 0x5a707c0bb036205ba5fcc5df095e16fa5eec1cd23b12af68de93d721c515b6285848e8a831ebc62042399ed251a20b6c745188904a6577816d047204a46718b18825304a43a28a1f162a21bc58d951d17f108e60b68c471c1e2c243ef8abd188a2c2c2e794210a822b5c0698341223625844b58baf11aa24544fb812d047240f20b6ca1f02da2c1c2b690ea943f2f742f885e5161604a402f87471c1e287c5844e0f8252373c5878c55025257746948b149b9f1d1460d4d298bd630822b6c1292a3a15b2682ce9700fd337e2f58cd50ac2444c7e2907517ff141c84545418252150458485eb18722c3c6108b1517fe2c6ca8e951e97ff2ffc58c8ce321bd2ffe0948541161217ac61c8c2122fd2f7661081288a832f74310854117fe337c58c4bff8a8204a45ee8367130e017c8bf454182522f742a085e50c4231144258b190c4a2c342b4866b1a0a16fc25690c9103638e2504c81b102d150658585cb160e04a45ee805f162a383c2a087450d8645943788abd14122ffc77e913e97ff04a43a29165157a010c4788c57098a125c5594a0982521d1489b49b186ba010c361888d13623c1489f4541960e2c3c5ee8b0b19762af42a0810115dd15065ee8bff161615d49a085cb090204a465d8abd00860d74658805f162a28245448a4d18b206042a089731a5244fc476898f0f0a42f43714d2996162a245269067040d2ffe316862317fe2c622a0c043111a252489f8d851e8615041034cb181f6032462cc5831b1a04b25eec12917ba1d145878747162a18843c0884b16312f765ee8c4516152fc60e9917c97bb208c2f88a1f95ae2af406985cb0a9e16742ba8aef2312040456b83410252287c02186c322d244ba49acbd510162432394d2e7130104a662c8cbb17e22c2c5888aef126a31642f88b070e5204ec586812923120b7c5898d29162a00ec3a48bdd196134a649a87290fc605cc0b64bf195de24d45838c590be225ec3948b0902762c342a881291622245c58a8d290882462443b90e116362c4c5f881269a53317462ccb1115de24d45838129157a0d1c62c85e5122e2c543938043044e3a2262cc935160e2bbc55e8b11084e2c2a49ac729161204ec586855102522c4449a8b1500761d2458c8aef0c4a3114a2b8b0b2842172c25085b112de25cc6368be5284a11cca1f9433162524d687d8aef1622316420f8729161204ec5868551157a010c58584a11612172c3938a89149a089c1a594212412389c87f88cd12e6067c49a8fb698b32c443938729161204a486885e51eb22b5c2208abd06ae034c5779189008617641138aab225e07f407b92eb0b86170482b86f28e53316458a8dcf160e2bbc1a28d2916221ca41138129023a2af40218e8997a623ac6088bbd162614240b64dcfa49634a65888aef18b22c5456b8d29163621dc5838ee3157a17ac85f8b0b0166431482c8ceb202621bc58c4d2998b204a46e78ee31a52213c95b4d299a5205b26e7caef15ae0cfc62c8b151622089c55e90bf161617840598a2720b2373c07b8b13174e27da62ccaef02522c443a48823189231642f78b0b1d122b5a62cc1290e922c445778c491616047455e8427188e2c1a627c6c700fd1a2633a8c9722ce494a094c6890bd604a457749818ba612842ab894712de16c461380ff09e910b623980b28253208c3a589810d12209c19d8b0f162200ec58c81291dc604745838ad7231226ec5ea877707d61f44589412993021a245888227104e0cec5878723157a010c0948cd515ae46248c28f9118ee264a094c0431622089c58384271616158433a8c970b7e551407b849713da48242cb88eb119a0314124842d025126063448b1b130200ec6278b0b296e3b8c55e85d318b13e465858e89a17e2af262ccb11161e1a242f58aef189e2c2c58d86af0942475c4d088ff00b22c342b190271ab218cca3e4c4f8d121784587898100762c4458d86af15de52dc7ac8cd5130a02cc55e8ad7230a11cc11381210dc52ffe8078b0c930345fc58c8c550d132bbc4c0813b0d122c6c7658b11161a2af458d8b09219e2c1c2a88b0f0d5e2ffc56b918911ce242c8c2903c97ff43448668b0a930304ec3448b1b16122c4462790de8d1304ec5868b09161e1a245ff917f163226047698b09090215442bf896b109a24541d091e71d112606344898097ff172c585874b18891a265848b0f1622440434485c90bb22af401d8b19104e0cec1b48ad718b246247c8468982762c34584803b163218945ff84810aa215fc3bb89611626331c49f8cd10f72195443285fb2a92132c8878688a20304ec5868b0900762c643128b0f0902154487d8abd0bb215fc3bb89611626331c6d78dcf0caa5522627cb0d161e0dac58d90cd189e2c2a866c6590d5e1c8439e939b0c4a1e6c8668b18a1f33694a5c50eba19e2c6a86fd0cf160d1bee40586fb06693bfe101880520e5213e671856c8c9746f48ff456d8ada2c5c32591e7160e2c4c77f8b0715ae0d5400a823d0cea026c586897b190a46248c18b11192e1adc39590e91611192e62a856d162e479c58585d101362c342ab8b07162625ec56b83550c9624dc8c4887f162a47dc64287bf0cf6234c2c48bab161d192e584809b161a2c4c4bd8b110d6e1cac70690e88adb212c86f8b0f23ce2b5c04d8b0d109e2c2c2ab803b162a2c4c310864b0c8e) (ReplayFast.packedGroup 6 0x19ee03a877716da089c90c8841043636ac48c899b13960cd45ea890d19de207c1f587910b4635dc922460380ea2104046932f2432086c4369329108a0b841759353077e102c1cb823d150e49143018e4327322fb2301c841011a4cbc436932905d64d4c205823d248a0b841df8397150e326403a877716da086c04d88d9064658b482d85d5010a527c71c879102850236301867b011910b639182e304120c24488890b17ca2ebc486885b17a902362f58841257a01d4046877716da089c10d962d24962eb402190bf0412491421684208cf73b8c301c84500ea2104721813b2286180c5dd877716da1c84240836b0aa2011488280c50b0a259c5ed8cbb2675180e721884100ea04ec8a185512c5a17643018bad011a43443bb8481248a2db48c689471405180e03a808d1c86210409d91430aa2288a22cc2e304862a7a03acd2310824af403a932f0e8e11643df9329108a211c43894d51a52017ca2b8e43175a58b4171834112d2180a22cc84100ea4cbc33d81291a464af422c9329138234a402f8e4306de2eb48a182e30aa21d74b1685d90682034c2f1896112d6239c48a899910e21b6404694d48ebb210403a932f1d86348a33dcd23108201d499792bd08b24ca41fd867b1d8658b233dc84100ea4cbc691805f175a0eac6948e430e8e4af45e78603988a491222ccd23108201d499787470136450c694805f188a0ebc7218bad2312491450f862507563b0c6ba962d067625a21d7ce210703438c431407580ea42f211bc1cd0fe61524777407580ea21046918237020719ec7a940759a460c4c03a8d2310821f0c43693290f7e38e203acd231082180c1f5871b1082086c3e1810313922ebc4e58925257a436c9a982eb0eba01d47648223046e2d8c3c583eb2192210404d840f22860104287963f075e4602081c841296621b440f8e43265217242e885dd21c6488c92292cb2c5901d65b1878b144a4d4c86d83eb10824af48648d230332010420e809b22863f9c0a8807505d6272c4e4892512aa2ebc1be83811d920ccc42483af03c6040c0d385ff0bfa11644a9475d90824af49a982eb21b60fac864886d2652026c20791430082143c86689cb139237044928955175e0544199837d0702069c424875d0bfd43366918fe7903e17242ee90e30a8e46f4b164dc18eee2a7450e8a610efe0bac4e589c9124a3c645d78ec90446087c11f8ee5075e0df23e1c8410f86103411b47c3908208dc69182d70f86210410d871b257a026c941897527ae27bc8a186551aee1a5c2a49245089217442ab83a124b6207c5d69189139627444e48957185624944468cc71b82418483b81e1292e0c2c33f8fe70b5a16bc5b18b0f01421274083828ea1931e243be8b62a17b21eca6a508b90f64cba79dc7f919861f822dcc5ef18410236691808d0e8e16e2046cb63105e21046d58bbb2c5a0234721813b2286357479d8bad01a6366447389612996178a79dc08d0276357442091431c862eecb168b611b562d8c3bf882f153a287453090d1248a128495e85cf0c4a0404713871512de0bb463681c0811b2eecb168b611b5621042f592bd044e02348688f3b248a1c6c0808f650ba612844069088811b210404693291776086c95e962d16c22d8c5d68d99211642fc922508b844e17ac62480b30e3641646f880f7151d023669185eb10824af45dd962d16c2492c5d690bf168a19d404680b3218e40a482bc6451c1537a60218de89f6f259447482ed03812eee40c8bba981721c49944bbb90822d8495e822710824cbc2f88b6116c6302c6158bbb06760dac1b4937d175a366418595b700ba0314994854d0136450c6ae8557168a165c2ca850b205237de33a8376981721049978bbb133624645b08dab06d62be41b48b23130a49945d687912ae2374c7ee4bbb9082302c9974ba185b247ca4cacc2b105e0eac1728e3317760c2a189cea706262652301c975046d16e62dc9457183658b47218d2300be2eb492288410c06287c4ba836f2652450c3128bb12579180e420821b248a0eac172884512d116e669188411e0a180c2578995174237dc2dc8fb710464cba7dbcd230c0612bc4ca8f0510823d4c11b4df79082348c7a9932921ae37da7a9c40f25052e86691884122a2490c6228ba09bef21b499746039a463c14420808d265e37dc4208d231e0a023499786030b8d3c163398677132937de69188411e09180e6918df70c053c168a89243046d37de0dc86731329180e6918df71a46180c4cacea72c8a0102301cd23108206dc941823686070bb47a9403d895a12bc01e4241847e2d8c3c5963e847f1dfc3bb963c8437086c997834d257908de43693288437086c65d8f048437086c7828fb7175a0d6487d932e84373edc782833b01de2da411b8aeb28320d6499789c104361ce459f9127181a26545ed8c7b1eb22cfc5a794290b96160c18188be846f3c1419d930b257a0d34997811d1aea261459f8c5d169e172c5b98b4f09422da489382410c0608dc11f8ccb2c5d09064cd89a1131e315c7d6824109893ede7828fb7165a0d7c1a8932f19762baa7dbcf0520ae3edc59150579e0a1ddc5938fb786be0d449978f9199762eb2782d2bd1e0a0d2c5684f05869658b2744c2d900cd38e687188689c1f0bac1a6858892eb1efc4ba44918f7e1d0c7a08bab092233020d8ce0f0362))) (q (q (ReplayFast.packedGroup 6 0x17ac0c685f10b92026c6918c6d19922db45ab8b3915962bf43128e271b3a125c2408b630e8a1bc45594d238be232f44be802d0fa2348c5658ac910fa1ddc55f8ac706ce261a691c9190b9217ac2f888570bca06341208cbd005a1f8c09487d119922db457e94a71ad61954593886906ce1f543e982dd002133264be877500590b760e6844708960f4416e4cbd92fa00b412087d11382215c2f285eb031a17c404d878718cf1dd4605cacb21e22bf20e0c62503811e1e4b98be5217225cc5f2896f18da29a45528a2516ae2ce4565862509421c9c0f28787038125f601687e302521f4442b85e50bd6063404d8969181625f4a0f8b7b16ba266cac7889e989b2b9435b8fb0981725a44be8b7294bf22bc488847d111a3e746334a4f8d0a293a016c129005a297c4b48b6e94bf1f445bb86b704822aa45148a6d0be22b3404d8b590bd62cec42b85e5031a172452f889f08320b945c08bcfa3ce2b9a52fc6f712de266c6a2865510d21e44b1588e48833189420c402d825209043e885f10bd6172404d803b196a00b45bd8b6d16ae2ce456585e90e92209419d906f15ca2a8c5938603884e2bf2016ccb5025200b430182eb15f5180e65a85c90bca17ac2f882410252026c5aa8a5f15c600ec5b987d11382215c0c68603164a0e946eb91351232249453f89568c0700ec5b98aa30c05297e5648b3700762dcc501c35720dd00b612087d1138217942f585f1005916ae56280d316651066636889f05e21dfc0e0402d8b921adc37b803b0252215c0c6809b005a106411382eb11fa22fc47f8be51b0e19544348791104a1c6c9a5441980762c0c55d8a8514922bdc579872f0c4a106463692d9090220943a48af8805b1adc37b812910ae063404d833b14060d9c8c488e711fa22fc407896111fe2f944908d872ac6195443487910b562c0c56a8f5f005a2bda2d5c2270b561c12501c6b70dee36445018af105d643f2501c6b70e9e2aec5428a0514922bdc579872f0086106431281c318da227c96c82f305e2372a120c7d11382215c2f285eb031a17c42e4809b16862cc45618b4912d22d1c35b8a030482297c5a58749104a0cec5dd812920de2b745518b1f15ea1d3e113874e977738848fa4a5f8bca1f4491b8a038bca2d3c4bed29310cd25a691c91f48a77479c5a7438d871a14ec871494f929e150a394ca5f10cd10660218728835717ac4118d290062325c33a954524a612cc7c68419035635dc3f786a88e53266c39448438aae196c07f85ae8bd30234a6a88410482422a1dbc50b22810aa638082a90df9090650192450bca210495e808d29aa210c8a18a03248a27043018d23048220345dd83b712d24ca40188a1f18b60fb40a78fa88483280c92285e9048225f42b080750c42382c88990c720b242bc8cd4bbb848217a4b16804300ea261442092bd011a53541a388432286280c92286031b56348c406855d0abe2eec9948031143e55dc24b8df69777210495e8603044e0234a6a90c92b6e294c3bb891d14d22a944468bad840e091a4bec841257a180c113808d29aa17a4b1683471406491403a8dab1a4625f45d6803118152eb64e08a1f17ea3a124bec24100ea210495e88432286280c922808d29aa180c6d58cc91a461ddc5308a9d2b6e4ca40188a1f17e6316c1d282eb2aee246c84282508063388470e8030848317a4b16804310824af404694d5068e180c4219143138201d46d58cc92192390c2a886250bb2070c5d68b6314c22a743bf8db9114a1b8423a82412126266a120c8411086450c72186250c064af44e08cc90aa217a4b1690c900860234a6a83470bb2070c5d68a9d00ea36ac5308b630efe3edc4be898523ae2434973849f0eaa09042fd81a30c011b862ec86e11bdd2eb62ec87770f161204ad18a69154a2294370c57f05da0bbc4b388831292076a2f4ca03248a17a43708c9317591b86301807517761c8450192450bd2210495e808d29aa36ac5e7847309021b847218d170ac2165c48880c5111a305425d8d18979f0234a6a83b50c0601d45dd872110824af46d582092a29280e4208a032286210e04694d51082210a501c841257a180c25089c1011a535403a8dab0aae475c213899b2c5a255c1718f9092d302349cb48438136302a3e1c5e119a91a1e66a80b28cf71a1c854460380ea4f22046c0751b56348c4208843011a4cbc43693290136450c3018bad0436486433d82d905ae438c3e1962d12a6390c87482e32579254e8f9902e8f872104046932f0cf60b1403a92190436180c5d685dd0086207c4e8888d1d6a09241048b61044e4af233dc08d00ea348c33d874d100119ee420808d265e348c03a886d265219ec6528041081e38e490c821b0c062eb404d9143108636ac11b935305ca1d7411e92448ebb155c2e88b9c8cf71f1c3a687f88c07210495e8841011a4cbc03a9219043621b499488431b56180c33d82eb26a6102c11e9245189a2f944e8881f0b9a175472188d92c5919ee03a8b61044e2d8c90c88410436026c8a18dab0cf649142ab89571232266c4e583350e02168c40f467b844e19ec4ab827313360fac48687911aed19ee33a809b0a9a1d746ae46039082023499780752432086c43693290136450c4218dab0eee2db411386030cf6255c2a685510aae390c92286750ebb325c2ef80f70b7e0cd424b8cbd1239) (ReplayFast.packedGroup 6 0x2da40058cd5164600b443e8b64805b00b41f591e716d2002c413833b15f232ec5638cd51646026c6108b61044e109c5a28031035619d40948d5d19a20bac1398b62805b479c5b480218fa217a2005c02123ce00b4005951d0042017c985402d80160084060802d0bca261c3a286c306ce428c9dc868483d70d0489e402183d603048c4800b2a3a00b41f588570bca17ac0c685f10b92026c22d86ad083230048c489c1004204a220cc00b2a3a270442b85e50bd606342f885c901362b145608ac7232a10646f78acd0c4a00ec568445b83d6002ca8e89c1018204a401683eb10ae17942f5818d0be2116c3df87471aea1c4c19d821d0a262aec5638e1f1d09144e0f588570bca17ac0c6851315e62b545118af88a2700b400581eb01824624a8e89c102520fac42b85e50bd606342f885c90136008640c8021242d116e0f580c12312002ca8e89c1025200b41f588570bca17ac0c685f10b92026c40c8a5b242e10646008021869637440808c4b17b244f448c891f1f161ac435e8c6d1856008459a8a9d14c2446c6ab903d1a5a188c7ce4419801654742f8923283d7002c01685e50be2261c1b686c30e8a10344be400b818204a442b85e50bd606342f885c9013610645a18b3115862d1c22d8af50a262b741a0906f01a62d3c0f58d212526002a0f5c6af090231f40f545138bca106406085f1158617ac598809b168600b41f58857031a14ec57a812908b62d1c52c8a15152a010c397834b044e3d347428919123a1aec636888d0382091c13e82488833030401683eb10ae17942f5818d0be217243f384191232251c4b7899b1b0e1954005851302520bac42b818d01363d9c19d8d790696293c4128daf15462b245628e3b15a21c6c4e087868a27361c32a809b15e62bdc55d8a85140a2bec250865b0cae16c407d872f0086131423a8f15197a1c0a005c0c1005a17ac01d886319c624dc005916a88331f9c2f280c1025200b442b85eb031a17c42898af315762bec20c8afd0d8a298c9b18af121c6334457f887d00162c0a20cc09b15ee29245028a85113e10648c491e71605144e49285e5018204a401683eb10ae17ac0c685f10b92026c175851316aa2cdc564883f12ae1c9c5b68e330d7e040404d8b55107e2a845108a6505d6010c1a58bd9123e335c47f812f025a281c63a817b01a603241478ae3110e479c4708b73074a071a393c5eb0bca030409482eb10ae063404d851316aa20fc4ab86ad0fce00b42f88a6326c62c948718cd116de002c43e93ee8a270304094802d07d6215c2f285eb031a17c428982eb1382255c35b8c0b159625dc08089211565144e25080c102520bac63687e70bca00b442b85eb031a17c42e4809b0d8a298c9b1851321c632e4668889b0482402c2d88e270e4e29cc53e8abf107e3c5c6138eaf0f3d226e01685e50bd6215c0c680c10be2298c09483eb12ee248444d8c5b157d226e6b58c9e8fcf1794060812910ae17ac0c685f101361f9c5b08af9158e12841758e2712de25dc14889211ad6298c59147e78bca030409485eb0be2172404d87e70076226c5458c6d172e2bcc57b8b0309023c1a5cbc5c90bca17ac2f880c102521f9c44d8a8b0d5e215c0c6809b05d6313461f8290951700ec42b818d013625bc6c3865519a2302c25085b114e64afc25082eb172d226e01d812910ae063404d8b55166e2bec44d883f09020bac6f78a8b1b5625bc61fccd10caa361a3f3c5e5018204a401683eb0bd617c42e4809b0fce2cdc5648afb090204041758a8b12322ace1a5833295172cdc63692d90c42212c44d47e7813617942f885eb10ae063406081291566172439086af18ce361c32a87e705d62a2c4c78957187e299c41f886315322ccc3c894be95170304094809b0b9217942f585f110ae0634559872118ce361c32a899b151632f63c888628fcf2bcc24084a1197a251c4cd87e6997b1204636878125b23b4c5814c678d5e17ac2e4897312922f946268af3090212843f3c7e7151531364bb892112de030409488570bca17ac0c685f101360bac4ab8291107e298c5628d6b16412ace8f08b6f15fe090435782eb2bad1a360698ac881830304016840b071a215c2f285eb031a17c48798d90818300b420984110022438c43187c5148e0e3442b85e50bd606342f880c1134223fc12092370482319c8fe4241a9462d2a060c02d0826104400890e310c61f142058a47071a17c42f28fc301822d2c5b78acd084e2bfa060c5e5148e48dc1c685e5005a102c20984110022438c43187c5148e3f0c2f585f110ae06341f587910eea2db45658c0b15fa1c9c4bb834711ca2484405959e805b17942f585f10b92026c3e88241005a0e344328bbb10ce1e443ed865521c61a3415d93e91566323417a9381073e0e5c0c3816f002e030440b86ad2c564e6c7854ab390ae063443386551b0e25cc5f28ab31096507a559c857031a361c4b78c6d11fe4fa404d8f0b189a429482f911b0c4a29cc8ea8b568f0f1e1c60584a122ed293eafa8ab906962b52501c97d01120214527497d9e0213ea016cab312fa00b409487d10bd617c42e4809b0eea2d5c59c8acb14062b92559ccbd12fa00b412087d10bd617c42e4809b15661dd44b78c6d12e62db45ab8b39159618946ce848116c6261c3a2836713622c9a559ccbd12fa09043e888570bca)) (q (ReplayFast.packedGroup 6 0x2db45938ae5067a43cc1c0433d95fa089c17184a1164e28945528a69138204a45fa83a318b655dc48c891d0d721aec615892517ca0ec4760837b294a1e7447b815119150906148824116910a46010818f0016209c1b58917148e1f44362893726c60cf2120c021031e2bd40058c39168e209c1b58917003a0cec3ba8bbd169e268c8798921291d07de33a85bf12e248120c7c18f03ee298c0058021104e30e448b886310ce45ac21b8e6683ef002c010818f19aa298c6718c39122e195433a8679270244b487791fd0eea2b2cb058afd217e2b920c7c0210016245c0c78a470fa21b149dc936321c641f20c7c021001630e448b81f70cea090420c87db031d0906005920083ef002c0108c39122e026c0fb8b4716aa2db45b78557144e479c3ba8d9083ef00840058c39122e026c0fb8b21163e3f0c55f84a10aae268447f8e2715e107de010800b122e07dc5a48b4b0eea2b0c1488b4f21e6479c62a812929fe2b7459883a31fbe034c2ec865e83ef07dc28980210016208c38d8c39122e026c29d8129035643cc4ec87911b2223943ba89a111fe090229dc4a103ee144c010800b1872245cabb90d9052214ec8f38d908a77002c51345138c062b2a1c0c87d16f507de0fb8381101620240058021104e0cec61c891701362d1c5328a2115422d545b68b7315922c9402185d30d7a43cc8f38c5502522b8c59b83a31fbe57140e18a5e8703002c0108c39122e3c2c0fbc6b715fa2d24593842715950086010800b03ee1efc3ea87d312d20cf6871801104e7021c5e541f78042002c41181f710ce0b0413987c50fde2674008427380161f5a0fbc00b1046008487187c70e9501d61609438805b19d43e387c50fde004484786a88043384403a81f7160617a40168075001600840fb8b0301362bdc1398af519762aec2e980431196292450288230e3606ac094951d0e962bec43187e30d5e128432a8df90b5a36fc17982f112e625243c48d85098e221c28b895b0a8507de8f3802080eb008400588270676208c65d8cd5035604a4016809b067a07dca8e805f0832195403a8b21157e2c7c59385d3114501d601681ab0016008466a8cbb1046209c04d833b067a07dca8e805f204a008465d8075052206ac094800b19aa00b4411882701360cec19e81f700be106432a91e7181e2b42148c09b0ae631545a7855716b901d600581ab0042335465d802d1046209c04d833b067a01d40fbc12905d6026c3a58b55168e2c9456485571ad6174c48c93d303ee0a4219ec12905d61c6c37b86af0e9643f401d8d5b074a299c1f686af0dee0bac1138f670e9e246448e89d9124a22345a18a9514b22b0c3c4837d0aba157c021814f175903065908af1163e2c9c2ab93f48043030419e80211c222d1a010c09b01820cf45aa855715f606ac0948ae300422c941d19135005a09cc00588230e9618f401d8057124e2dcc3568dab038b4924846402181820cf400588230e9600ec0e2802116e50cf60058823067a0304016809b070243ec3a5803b038a1f446bb89c1257a144c0468b4e8a271abc4ec88bf17ca524222dce4b15a90e0601686af0016209c19d81ab0252026c1c08adf15aa2b6413995770e9e125c250854d14862b7220cc869277241f21c0c02d0016209c19d8823067a03040d5809b0e960db401d8419070219d46688291123217a46c14419813606ac094845b0016209c19d854d0aa2155c20c86751aee32542df954507d604cc4f685972ad22bcc4dd8b1c88b72bdc59089bb18b51066a478b1f13762bd21c0c6af0e9600ec6ad8a670252239c4858a4a867b46240d5c86510c6104487140c1805a0304a8e800b1842384481240c1aa3a002c0608c21237d03062ce838d02525474016800b0136030401d8863104e438c869836d10961f9431086470ee62ce459384810b9627cc63892d8818354740058c21261500b606088650f2203043e881ab005a002c411882721f61c6c19d8ac71b322be411e8969168a2d846d58101044e2a3c48641eb839a0042060c1ab01362d4c139802d15c2002c1f5840b081a103c8c490e315f200446d7833d1cce14dc3e9852d018207543258dab158e07ac5a2433d83560b262068380838b1034207801121c6002c2a3882c835706ac0e28bbb075e1f1494241c597e604a401681ab00762da49be8ae116462be419e8d9901362d4c1398a1d14c22a740058a271842047c5b0953f1232246c61589251e2e24ec68b83b1211a4f7c0ee8ee5029e05440a988871116238447c877d038a0964164842e835703045b2802d15f2366404d8b5304e606ac1c68a4716c243845b141ab81362d4c13981ab2b062da4060802d1b322c8c5708a1d14c22a74005812917e624dc1d1841916c6212c31082510caa219c43182c113791066094809b16a62c8c13981ab124e00b45708bf327be054c0a8814f074624ec005882716ca2be419e8a1d14c254745b084190d721aec44388e126ee0db48c3842e88332be45b08b23005a2b84060833d01362d4c3a78273938220fc523897a835703040168d9903560e345238dab11d106ae48d890f12ca560c5b480c1005a2b845918af9067a366450e8a61153a04a41d1830b061254fc5b0951d1d1e2d8c4258b450c42191c59a80cd01aa3d542e588851f3901d6a8e80748183026c5a98d5d0aae1a245a2402da3ce) (ReplayFast.packedGroup 6 0x237c47d83df2a5609d40bb825906f11d2e0e68eee8e4f191483a47078366005a31ec2f51d5a29aa305c76b0ede14cc274460385c6239a095c12b1682315499940ff81fe03ec5d1412b97064f6c3938b8919c604ac94690f30e8a4caa095c5751a4e4a3487981290aea338c622940316a22cbc5be89c1104a1f7c19d8ad30c062c147ba8d6b020244f448f86ad0d6e23fc5ba85b1092e1c443ee90a30a5a04ac576460382520bac58242618c16180c0058b7d0eea182c0058b8919c62c14005860b171218f413088230b921f7c569870716a2180c597874b191a04a49468d6b136224723a5c60b00162cbc3838b5104c22e243ef8ad30202209419d8c1b16823e241718d61074643cc09447278136403c5c446859fa637344b7465f96a256b458243b78ac2178470583b70b2d18f6301860b001618f2301c60b0c05007e492801e8c1709843058c1b1725182e342860b0e0e2d2c0b38b81201e197c32c88570aae38ec57f81010b5e25dc4908261104a0cec77a8043162a3d4464680d31f111c1e1308c448d0b098467c43cd82520e8c172907e82cf182c42b8261079a2e4c3428f8910b2215c420801d0e0e3a4c1b78167188a4d6a383caff10ae38ec3128bb1188a5072342c261188e4d7a325c6cd0d9e01fa305c7950c16192c5bd460b8d0a403c32f879510ae09844128c4710460dac7c485c91c020f345c9860b188a2d22305c55115fa19645d891fb0c4221421e6cc1b04c3182c1308c5507991a2681f89428c170f34807860b0cbe514c3a285510aae2e4c34480b716911a2630583cd201e197c2a88b930aae514c3a28795016e2d2a32fcb590f2a2d5a130c60b1726215c383865f1f121a24393826115951c9e3058707079a215c32f8f89191a04a4175879515fd0986305885728a61d1413083cd14463e24646812905d62bf2383c60b1726215ca29874504c20f3480789c10cbe3e24344870716ee29a45128aa516ae2b2c24085d90e4e31b44ab87850b061acc35a80c9111615fc068862311511c9e30594530d122b2c02185d910ae1d14130848116ee1c6c4a38c648e0f182c5c9885728a61d1413083cd201e1c6c4e087950d6228a45548e3b16b2255c2ec80430902251c3bd87791bde0f2c31390048d13182c00e93c70d09197e3058b9310ae514c3a282610cbe1e545118acb0c1621dc2f88edb1ec51a1643b8f628cbf00746f146518aae0d04171913c8c17002c5c18b7d0c7a1d143b98260879b0f34305464b90de002c5be463da4362dd2305c60b0ad647f4005921a8c17514c301c00b170516b637285968ad72dcc5c0879316f5152e2f595c3105114feaf28b728a7717942b5919b0b8619dc7c6452987562a7a292c5252a1e186430e8531002114960b48bde8a271cb444f8c28899f106498b44378bc21d14059442386c61774021842a867b0cf41098ca30b2e0c7c244881a867b0cf419044199082063a1edc6570cb622d21d8c6c717290a4632883db05210e063648c4e85231944109829106460cf64098b9510350a4632882130b221bcca308c4e848321ec575420da1c61ca205bc5610042179405b919b0b8619dc0868ceb20ad02de05b81398ac2179481540b7989204e42b08021041a117c81490c700c61c1c05b420d8bca312409c8561004202cc5378707095a02de55780b7102d04e62b080211892337c322874b021a1c1c2568a08821b15842f2919b0b8619dc6758f8d091e165a010c5e519263d6400e85e5003231141068827067604e408690f323120084094800b1eea1c6c43b8b23141a29445788b1d195612041048839179235b487387850ee61fb435a86b31222242c493888d175e0df41bd82451eee02a4773410d8bca209c19d8f5900162dac5768b41021a249c0058b0505c62ad451a8a79165e1e143c190f302523dd41d1884b179218dc40186b50d664b1c5af41398bca404c32381390d562ffc88940c18bca002c8f7866b018108367ac818f80164e0a0b9c877164500662f28019104504d60c8839a81835834319813a804321dc56c40198e8a1794022844100163d6401085c10b864bac33989ed0966006c06080190d221bcc5e382931dc1006600581410d56064c00c864727050306305854a804317944138441026a008432a92050d5214a48cd40218bca209c099813501ee3d643a2801d0016008487993828043002c2f28827067604a47ba9383200e404c76b81732656514c42f89e312363bd4106400b8016008448b8827031e32ec0608441192a04d40fb40c185222704010818f0016245c00e8cbb104e0dac4118045067630e404d8241067a0e04094918901820ec45328a2115422d5457d913515c6155c167877507462dcc62a89790b96400c20c8977101e1af435f8887084610dc32a90e30b5e0a5cacb44378016008461c8827031e0dac48b829107024faa211c53f0f2e127426786570a4910661d18915124222841858a3b084610ba1d8d1890e36215c3c986b7076231543ba9162876306349c640c1870204a414889c10042063c0058917003a209c1b588230daa026c0608f2687030084879833d0016245c0c7801d18724ac401090f3067a002c48b818f003a32ec955833d0016008448b90f30482063c00e809b0eea2c0c5ae82e305bd0cf61208021031e002c61c8291122e007465d882706d6208c38d809b16ae)))) (q (q (q (ReplayFast.packedGroup 6 0x21f62bd88a107560b944c3889b0f0235d459d887d145229b436c489b91362cd2450cc2b11420daca2b89870e8e3ac2450cb3307560b9445b457b90e230ac1d582e50af622845998b531642228c45bcfdf1589228ea2b874910de2d62450c57b10e230ac17288a1163a2cd459b925f0e922bcca2b8c45158215cc1a0889f182e2ce40fe9156914321c4615855110de3b7435688851c7614a457f48858756154431282e5110a2c8c44dcc2b15f22a7c563836b008a441419f8e4c910b0eac6158c6d0e921bb4377847303fa15fc6b685c9067620aa2bdc57b14422cdc5328b551b8e1b663bb87890f1607844928c2b10660eac1728edd20e61acc36c8ee529423e5c8dd457b90660eac17286af12ae21f45998c2b131e0824391857b061d21f661583ab0602154498a8d6d067e2bca22bcb3b205a38ea0f0c1e1155a115c416ca8d0fdb21c4401445788ae2a440f08aad011e024461582e5105a1fb460b8209153a1d246248ef7150a2a5453e887d020253042e98d7290fb07f4036806b00d2012c0238049062a082454e874922ae3d04624963f1e3e0b7c54a482d83c22ab4414caa9103b21bc401c00b15691fb6771835714f90786615804b008e01ac036804900d20784aa9963c8f1b1e0455441e18fda078443c8aa883c3078443d8a8c83c307842ab8a9508ae2a442ef854d18560eac172878d018a40442cb91f305b221b455a8c970cea3294abd83771e923d4c4f6478d86b20c2a0f0c83305ca255c36a8a3900da01ac034804b13ea011c024892518560eac43c8aa906b2305c0fe81e11e823c7c78b889f0f1a269c47a8a9b1105115e41983ab05ca200c4148aad10da21e418a855112ae207454e8457153a15444ab8aa9147201b40358069009627d4023804918da1d0c78f85d71e2e227c35d8f950f1a222c4d4481d98562fdc40e906088af20a4556883305ca200c43683150aa2255c35683ab18561bbc37681fd08e635b440e8456905320a454c8551100620cc036806b00d2012c023804905ca002c55a887110de2a34554882d1e3e227c4ab86af153a1e343a489ab188a515c542909517622a52416c00b156a21bc5548871151a30ac1d582e50e8e515c7ef8a7c905315d461585f502760c54438886f151a2aa4414874701a6515c53e48038aea30ac3128a9910062ab409d8829018a034c53e85f1105a30e454e482d9856292c4f9833b07e62a32414c575027601b403580690096011c02483ab05ca0c2c187833b06ae29f42f8894b041258f2401c6250fdb21b418a445798da15fc43685510629115622a84568fcf010c7a184f907951f9612a88b68fbf0b3c1ac8b868fbb0b3c5c347db869a2c123ebc74300551f5617888e688a7225445488dd1116114c88847d18c6605a43388d368f87037c2cb479f80361b4c305479d852606440334797a09e19646284795a3de0dbc327479397022bac5bd922516051e1e2b888168e4f038c2ca468785f6205a0c2c561228a06121dac29b0f121e2c45488ad12120b441da9065001a222a301c4891c89105e075833c86f304cc82c43198bc2308434342cf82562e0c01d8b89059e34a42f58b750e5e105c582811d15a60de43e18561122e209c5978fc516d61abc301810d092e04e4abb8319143e06142f446038a921c9a20bc12b17060b3c6948b750e5e00ec5c48aed18361d245b582090c062d442508b05082e379c597899b1856345a3c2c4a1122230ac5f282a913011e0e3978ccb1f59180e576812b17060b3c60d874916d608246948b750bd6209c19d860315a602cc02184730842089c5824603859e15840958b831a522dd460d874916d61abc104872f0bd600ec5c48ee3165e2c141da8d652a2a23b44cd8d190976379a167c12b17060b3c610878315da04ec693812b170600ec8f78b75059e245c5b584a304121abc7d6898d0c062c123c1cb4102562e0c01d8b8902762d7c3128d2723de2dd41678ab5146a29e4582878318ba434448b830715a62cbc5b584a30086176435781c30dc21e247eb478382562e0c5a0803b171204ec5af86251a4e2dd43978b5128060de42508ad319a61d242518d531bcd0b3e2f285f115a60b3c5ba83df8e5e0de2167c5f115a6010c2f2818d16a217245a0812b17061d1c02f8aed1fee034c1ab86c30dda11cc62c8101160905de06f8594825705dc5b582cf0bd630e45ba83df16a21f8c09585092706105e20b8b0486f32c145a885d306f22024217c80d1ec9105e2f58ee319aa2b4c85f8aec87bf05dc5b582cf0bd630e45ba87e30256142439f8021104e2b4c19d8043160a105c11390d115da02cc171905901ee0cd448e888d0fda0922167c17716d60f7c2f28c3902762d7c413833b0fc604ac5ba8b41059e2b4c2ec80430a122e24362873f160a089c20b90d115da110417180d320de2aac897812903fa03dc7228ec50de50f7e0c68b41059e2b4c2ec87e3025605dc5b586c50e7e0de45ba874509f625f437682b726f637f21bccb51160a040425082271c4e42244bb880b1242197a167c7e3025605dc5b585090be23b6c20b41778fc604ac3a9873f008a28d453c8781171243cc671884d23ce04a459783a115da0b3c104835113e624444858c2b17b622345d788b3127227c489f824515a617c40108b051eea2d446b3821f044610bc07b8105037e050444188930322) (ReplayFast.packedGroup 6 0x1bd4239829910bb07fc1028b7f14e20094636849f0b96161a3f3c139134e077443681d503c224946158c6d07560b945808e29067e0c2c06281790146267407b8ef5123e23fc4ce80f714e2009402281490b9217b42f38b3d169a153c833889d1f39077649d813910824a644d389790272078441983ab05ca07744368acf03fa08245b38c2b1fbe0d5c18580c520ca398c24f82998efa0a6224fcb3d04122d9c1028a71004a07f47ce83fd16b642ec5a68e3313590ff678b8fce853322445bc41dd90da077409c8acf0272269c1ff8b5b0e360784615883307560b94104835716ce398c832874307fa2dc427e804309f213cc14c849f0cba1ebc45e894509850a6609c89a707fe30ac17283ab04122d9c4198b5b03c20d5c731906507fa07f43be8b790d8a1bcc76f8205004a29c40ff874316e23c5c44588f9124a52840a8888312b2221c02184fd0e3625e47da8f151272423414b82990f62093400882490eda073447588f10fde318c62b885f0fce19542e486a887ff1f5c1048b6687fb29c401282091f3a2d9c3a18f1716e107762a389b910da04e45678a710e36143c04389a7004a0784615883307560b9442289bd16b607740a88153029e22843be878916f22d9c7b487430ffa41145b882c506ae3f7c0218f1706162cf478a80c523e6092480888eb169a3f64663805883bb269c01281e112aa249441983ab05ca0df4a36885d07fe0ff40ee8f3f0bf922864d38285027229c4012897903c23bac4508209135926f63eb802b1cfe17a24dcc86d027230ac1d582e5159e26e47ef8b3c937304e44d3854703fa08245b389b90a8e330c37a82d9091647cca9d8066937314e43fb49a98f6e1daa4d3c139075630ac6b68359067e2c024cec045027d26067b4876a92f324ec09c88410fc64a624a5c6c5297124ee09c8841038a24ec98b40bd8cea02f44bc493b8272071449d8b7f0eea252a3e4c7c90591252e09c893b16f201068b680409277252c49d8041859243bc3e7804092f345bc87780109277071449d8eaa9297071449d884122da56f249dc359038a0eac3ba8a2914da026c5ac8c2b182e0b9478c81e110661df42d689570a9a155c2af855116962cec2ef81f703aa2b346ab8f9c8b5b20cc35f877f0b5923964728a7090fb1abc5a244efa48603920e2c09b02720b940e284ef0f7e24ec5b8887d00ba026c5ad87c50aa22cf464b8075047924ee27787c50f8e00443df81c5013604e4172887b12f201d42078b251276017464b894a92f313bc4b8c7c723e9252e47b8557163d21f643e8b5a92772c946f9805c927329c45168ba291ef2d6c43d8b2091cb21ec52848df8fee1fe438987110a8e38d4258801b045d22fe09c8c2b16b6554c5a944ef838a04e441982e506ea384416484ee8bf321a408a8ca50a8e0b6421c91f30d4d13be04d85f910f62c8458f855700ba255c59286b1196a13bc59145f981362d6c5a6855700ba255c5b886b1196a2d9c277c863126e06ec4698baa838b026c09c83ab05ca13bc45b87b91c2217e45ad8b4d1656155c09c892510660b94580895707da1ab40e245f98f7238444198925013621ec5908b1f0aae255c35685f90ed522de7178b7889df13bc33c85e89147040c18946798f720b26164886489df04e461583ab060213bc0fe8d6d114619e236cc6c50f721daa33cc35916f113be8d088671e82215c615883307560b9433a867921c61f1c9eb82d70d1e1a4c34b844b0ff20cec38d830b018a1b64379859b0d5a13ba36cc09b0272249441983ab05ca11cc76f86d916f22d5c5a48b6d0aae174470c48a38d8a1ee44ed876a914304e45168a7103c224948468c3b04a6053c4dc487d969a2dc42ab805c8b5b249478c875b0b591b663b685f9849a374c1bd45ad9dca0dfa2bdceb9194d13be0c68956827304e4253c00b059d0c1e40885ac85432f541138dba827315ec2f58307187230ac1d582e505420c2c0629027182e129c09c885703c22494419884110461c6c4378e930dce08140ff8e3b14da2bfc78b90651c520fec11380431dca222c8468bd511f22474446877d04920a6413c4307854204e4615886f14962d92150c57b0bd60c1a09cc57b10e204e415083e916450a8643881391856292c19f8af0827315ec69485eb03c22494615883307560b941808ee32bea305c18581fd018a409c52583e916a60a845308a771c520fec09c908c85433c5c78c8b6122ae2db209ccc2b1dc657d418580a302f207fc06281fd094e3e7444584ef11f21df413c82a1054a0cc448d89e310be17e44ab86ad1df617ac8138ee3209e04e4086457b8af604ec43e86d9166a226e3a286c3188a280a36cc87d0db215ec09d8c2b0f022cec3a39457110b2b041ab8a4a90fb1b642bd813b110a1e04615887d05ca0eac41287471fbe38ea442c6d90af604ec615887d130e22143a39434910b261c1d582e528ae3f7c563487d87560b9419d836b182e0c2c52581fd01a6079c56346d98af604ec4388c2b18da2c7436c878116521d1c43e882b0676292a43ec5e50be22c7c7fc8abe8db32c7409d86f718560eac172837516463c9c36186d916521dd45938f371b661bba36ccd751d860cec69d8abe8af721c42bd887d1be62c8458e84190db222143618b228db321c45068a510db121f62bd8c2b07560b9443e833b182e07f452581e71135)) (q (ReplayFast.packedGroup 6 0xb6e323929a85231b0c419881e83cf2ab443c887f047e2ac2091c04900da012c035804700d20254b1f81e715621ddc54e804900da012c035804700d20254b1f81e702462ac20f3c1e7155a0a4454082db15520c561ac804900da012c035804700d202547a0963d04121cdc7b888ed11d622344e891170b9243cc024806d009601ac02380692c7e1ac44c786e308e630ac54490db05ca555c798830d0a9a3c6c54842db90fe08fe6718a8c83cf0124036804b00d6011c03480952c7e079c558803b05b5079e024806d009601ac0238069012a079cb1f41e1903a2aa44c8881d15521d1c047809128ae34a453e8a9101a6176409888cf18da07842f18a8906de2a620f3c06d00d601a4025804703ce08fa148c291155a017c554881d15620c54384432190ee200a18ac3d51d390b6e554877303ce2a72148c09505222ac42f4829115620124036804b00d6011c03480952c7e048e091874309910a4618a80c505b6023c048832106a22a341ea831d06ca29f409888cf19ae31b44e99117153a1b0c9058a9905222a4440f85510e363df2148c29110a90c8619d835f063a0f54546431586a22a3418a90f515610c561a88a8d064229f41b182db009201b4025806b008e01a404a963f105e21b443c8ab5062a2aa40818ea712ea2a2488694651aee1fe45428a950e860bac2ab85892c790c861908493951a0d4643d835086430d9419042db89260b6a264c77515510ff62eb85dd07f9124e2648a9523ce2ac44368879156a4aec55442db85b60d468f38ab085b7172440c887910f62aa4546832106464ffc1b283d1087a41348f98faa812b025416d849306a11e3623990508ea3040409744939562124c54684cf10f6017c5564493988e1d44556435185b62ac4036806b00d2012c023804909262aa41a887812c790d461a880950d961bba249c33d012a1b2c73286f903e90d464ed82db15620cf45548879103a2ab219ec6cb13510b6e16d8aa919c62a3443f887710062ab216dc0950d961edc3b587690ff21fdc24982af0a024a5c16d4095812a0cf467191e7151a0d44540433d9562025419e8aad06be2a343a8c7c910da2ad219ec049009601a4035806d008e0cf4b1e87470f19025604a8aad0e8e2aa4024804b00d201ac0368047067a58f43c08ab119c61c26546867f801621dc1674527851a381224fc5eb0b2d025624f89d1111a025224fc71b103e17442eb8a95152253f462a849e812b0cf440c871b0126023c33f8249043a149c40f89d112921d4438d86cb011e02543db8fbb0e31149e384852717991c262e4881510361c242e88a948e131b2c25687190b7e427c2e144c98baa17341feca9101d629f219ec3fd0e861d14556871b067a2a041ac84c915522ab42e485d10a4e2a542df867510e62ad219ec3fd0e8a2ab438d87090992172468e85d70ba2149c5488a9501d630bc2df833d156219d41b28ab510e22a32264caad0d96023c04a881f13a222344a48f711e6a1322384c7450b5a2ab21fec709092e01143a28aad0e361b2c3f38a810fae0ff424b808f012a206c2568a85152a0d342e887de8faf1f5c55647e7892e2ab436583590fce17242eb85dd0ba2149c5488a7d152a205c25688f301be54b43e18595178a426a419c527102d1f9e04780950fbf30dc26347d78e36023c04a8e950a4e131c4a489d1103e16b61a68a848a4f175c2e892231521127e55a83ff90da2ac21fec81722a211a472e84b08547073434e832a85330d94a7b413984ca0e72039c6d109ce594c1c4400590660eac1728c2b124a078409c893b12f2269c0fe802500e62e1c53c8b830fbe554c0ff830b16d6031414c80051aae3d3c0bc80cb15a62d041be946d0e8207542f682a3204e01147a08b5f02822dd407b8b051e2e41c411383f91116247480c88f917ca3e8c3804005853230ac1d582e5127601cc09c8b872aa62dac4d381ff1e6625e45c18a79004a07f40f08c6d106600141fe88a91e46255c2d689ac87fb17d43ef830b018a13f431484f90efa2df41fe8b411a4e175c2bf43fd8d8a1f7c3a080450de63d04244813d15a607542f6814101ee41c449089d5103e17445a892232a5a044c93682631ed20b6444487fd0a4e3b7a09ec5dd186a36c2002cc2b127601cc09c8b872aa62dac4d381fd16be00143be894b16f9001649d8073185604e45c3955316d625e45c18b5f0fae0eac17287df061603144d381ff1e6629e401281fd03c220cc45280051682409c2ef86ef16a21ab409e4005804a22b44d588a503fe3cac0668957000a3e7214cc13912764272102c4730b3501ce49d813900e642720eec5ed0bce50ba039c13912f221b453881dd134e00940f08925185631b441983ab05ca08140ff87e706760c2c58080c51c520fec0bc80a3211a0a642e485ed0bce2cf45a6854f113a225445688a51f3a237447d899508aa09e442e80730c4a055a14cc3ab03c204e44bc89a703fa00940ee886d0412081461582e50fce0cec18580c5124a2c04714817907f64234022824d01462dfc5b381ff03aa047c63688330282127c5bc86c507fa0a645ad889113590a661048b670d8a2dfc1ff876b05323da2448c551113a172c5a6811313010ff653880d9129623045ad83fd1105127e0628b7f14e21df43ad849f1e5e255a14cc045028208245b381fd022606e45a686a50c42) (ReplayFast.packedGroup 6 0x1ab452a92c50de629140fe8343048d0ebe5248321806e00d448e91a7149a21b48798a7482571cb401b80330072207c4e8888d12922f94124812b0e060b1453687911e2508fe4e889c917ca2ebc9039312825700dc01c872527f500ae095802b001629e2095ca710e5608fa015c23f00561cac538402b807200dc0958a5d0aae00d432c85b512e62f9401583210e0900ae01c8037025629742ab80350cb216d44b98be5196e29a411f802b0f221e6c53683af0e4629821d7c6c5287e1fdc2a38edf0ed10c8601c8037025629742ab80350cb216d44bb89210056202c5248ccf066908fe0958a5d0aae00ac01b8033006a00e41908a71047e16d44b9894917ca33bc380870314c21ab43c886ed08e6002c53c879b14da1fdc29e84c2864304ac52e8557005600cc01a80390ba2484493c89730d6e1abc4a48a6914c240c4262412b825629c404d8a79064229d443a8d0b14a10d464398a6c864304ac538809b062b21b453c412b80561bdc095429190ee2942095cc1b027500ae37b803700721c6c0158a710256298467789a111fe016c52a82912a7a2972148c02b14e200e401b871b0256298467789a111fe00d42ab85b5047f1964253412b805629c43a48a6d0e3600dc01a8039001604ac3cd8703134223fc02d8a552b8629742ab86590b69016e2ce85cb00b500ae2e8802a841b239453a402b8dee20640158a5d0aae1c6c1068219869a292210ac8110d921b1c3e1420d903e36a480541f185da55d20f3caf30b9a2bd20e2c97b14ce20fc5ae41238ba2175c598409584da09940b2815b09ba019a049cb5900762d6a048ce79169d023e33d92ca80db1914826406b875e38843e2820c80d30e042cc404b82be019a024c6251b39011e0238091155a0ffc0488aad008e21d411f404781222ab40918a8101262a340478ab100d201ac024806d008e012c04a8f1f0e5a43cc5428a89042a336c62d412381222ab424980938246023e034806b009201b4023804b012a3c7c0488aad0e5a023c5408359038a024c40f41c5811e2a040488aad00d201ac024806d008e012c04a8f1f0e5a2744446821881270244556808f15020d6443d8a8d03ce2aa455a806900d6012403680470096025478f872d147227d4542822705c6085447688eb038a30445d78a8913ee0cc42058405047a24cc54a8d7b0b461c02047c091155a21ec546806900d6012403680470096025478f872d0126023c542834d044e092444689d1103e0a4453e836503e10a462ee8aac83e30244556887b151a2a141a6806900d6012403680470096025478f872d0126089c0478249111a274440f85c903aa01141fe814883cf02440f3412399c62ac2048c0911562338c0488ab10076048a048c0911051078606985d91a1102463f68a8d00d201ac024806d008e012c04a8f1f0122078454081f10e5e0a44828954f08e63d6418c8a7d152204ec0698a991a1236342f1429180d201ac024806d008e012c04a8f1f03c22a04397894d064e0866542821580d201ac024806d008e012c04a8f1f0126023c19f8cf683e301a4035804900da011c02580951e3e1724542822715020b8c19f8093011e1cbc12488eb18222ebc19a80f703e22a547ac81d70b86208c24b874919de58f20f8ca8500d201ac024806d008e012c04a8f1f217e172c53e8ee3152107863f68a8d03c2172466a41e18fda2a34551806900d6012403680470096025478f963d0d5e1c8c54282270fda2a348688a9529ca12846628944812b0a445408095155a078404a8aad042a048e54683211551025610a8a8d012a21fc5544095842a2a3404a887b1561025609180950e86204c326409585222a04091804900da012c035804700d202540f8963e842b0a445408123009201b4025806b008e01a404a963f06a22ab41f08aa9042a07c6b1e877715620c540f88218842b0f84554874305220d44556812310263d040f8821500ca0f5466e8ab087c3079c1a8c12310260124036804b00d6011c03480952c7e0d441488a8103c300ec0f08ab08523048c409804900da012c035804700d20254b1f829107c22ab41b48d7506a30d4455443e189260f5460e8ab087ab21e443684c915510a461488aa907aa079a148c3d5155a1d0453e809502460bd486d829105c20124036804b00d6011c034963f0b5a2ac4927890710962a447d58643103e2a644e9855119ae16241f08743153916b6556887b10da2a34264cab50f7e0b221f0ca851026023c04883e1152a41543a843d587aa017c55443d58246204c024806d009601ac0238069012a58fc1a8c7730eea2a7455887450c990a462d68aad06760124036804b00d6011c03480952c7e261c6ba84c92c79048e024806d009601ac0238069012a58fc148963d09921e345588291024616ec3c68ab10092012c034806b00da011c148963d0e122ab439b812303fa0d4454683d50fae3dc444689d1222e21548ce86471f551f5e1a88a8d06c6467453e478d8092012c034806b00da011c148963d012a5902384c0950092012c034806b00da011c148963d009201b4025806b008e01a4b1f8777156200ec264c77315510a4609181fd05222ab42648aa90e7e1c247b8833b130d1c263a286c311e2315c61c86ed0b921e32264c291155a00ec01f8ab1150207860f0882c852316b43a0812303fa3dc444689d10521))) (q (q (ReplayFast.packedGroup 6 0x200e014804719e1199e01480470ccd1fb6023802917651f9e0238db88fbf011c98047d7808e285a3cdc02912d91e3e023878e8f1b00a49684631808e18c212fc02904bd1e160238029117513d6023802909e9161e02380290b0d1e0e023802925dd1d4601480471dc91cfe0148f5c8e6700a402391228e1300a40238f3c84ff011c014827e8c9b00a47914643808e00a485942078052011c103460b808e420a2ddc0291efd16d60148f2a8b6700a47c045ad808e00a4786454b808e00a4790453d8052011c7da44c9808e00a477544c58052224a004c0290011130e014888e895700a44434251808e00a412844938052222a227c029110510ae0148047173d1016014804711690ffe023802911610ff60148047112d0fd60148047115501de014804700ed0f8602388ac80a7011c02943d5808e22a21dac047114d0ebe02388a486bb011c78a4351808e2e921a7cf690ed105161b5814480ab011c014865909421abc1048a052bea2aec02185d30f0a1e0c02a90b313fe11dc47583b504950ce643782ce8643072c2f8814710561fbc0dc86a8862f1ddc5b48b3f01de449c3714315947e14143cf42ffa89e1a8211fc23f16e10abe8f99010852338ec5ac85d30513155c32c917a847f2c5c59595f916010866a428b16841b018c30541f3880e0e6a0d8ce1d007d03860d885c280e307cc06e86c7042d016e04d8365077e0bd464c840b00b639dc0e4816f002e037418f406f855e0a2202dc3bf095500de89d8b4a806b2d643128b3a8067006c8f54031967e21b45a0402b8ce619dc0084029806229c401a8a7510f229b401b8a61006229c401a8a75006629440158a6510da29e404d806b0f9200a452e8a67149a29a452c85570ba2383c5244029805215840198a5100562994081867517f200feabd80108073206c0704037805629943a1803514ea00cc528803114e20c4c0818314806b00cc5288cb3005100ce20f8029006231541064029805200c43a08a70805300c4538821914aa00c453894b3149200cc01b89d1111a091c12482c513a6335c4e48baf007229e40188035234e27dc19a8337149a291417083eb07ea29441df803f1f560d94014403f83fa293452883bf006600d41918c69018a04b4520403994aa00c4538802b14ca00dc019809b14ba154401c8a49069a52cc2eb8741139610ac63681fd0afe11cc240912114c100e604d8a5d0c4218944258a748063016c0058a790062296401c85d3007d00e602d800b14f200e401fca41007e3b8c1484039801629e401f803114b200cc01a803900de196452e8d59056211cc0628071098a253446a812d0676152a038c73f00b501be0188a59006a00e42d98973111a01c4522805b007e00dc019924b14a20d740374071807200c452c80371ca62922037c73f17a5016e01f802b14ca34a4536403f80622964019803914aa172c01f8a6109020c5c02d403f807e2904018802b05fe299201fc02b14ca00fc19d898714c22954240803f067600c452c85cb0a9e00ac5328033007201c201fc03114b229542e5854f005629940198035007200fc528806f14c2120462c80d3148a0d9c038cd7514da1ccc2628071128901be52a803114b200ac5328745047e311c522403f8062296452a85cb0a9e00ac532806f14c21d1411f8a45007e29b44d88973201508fe2a78033006a034c09688cd00e3331c805406f8062296452a85cb0a9e00cc01a848118b2034c5228a55090200c452c85cb0056299401b803300721ce4262894d064e2f4c02f8a6c806300ac5328037006600e40188a6100de29040388a510e720d7411f8a550bb21204262894d064e2f4c6118a6c847f00ac532803102db178461080b680e3179466a8a4500e22922095c5d901a627e2038c03114c21ce40378a4106ae40744758baf006e00d44fb406f8062298401b8033006a31745248a4505c60cfc39c8209132500c6015816d14c900ae397802b14b201bc01b803900e21ab435b86af14d2298401887030f220c8453c879b1c0e29b2038d3130063268c4908327005629640378037006600d40388a450256091c0fe8a49066a0cdc17581291d1a29445e983f514da00c453c412b805629640378c5d14820d748688a5080e3268c4908a49067e2f5a037ca71005629640958a79047e1f8c1a7841f067229a435b8219149201c401b803300de00d4396931313460c9c4908249048e09f4168890112620cdc19a82eb08090d3e5288a71047e00ac52c812b14f200dc01a80390cea01ac5248a4d07da113c472891d14ea2f94431897f0f2229a435b870486731ee41a8423f825629e40158a5914da08fc520887f14a208f4392802b14b200d401c83eb022a102c524916f149a0d3c53482eb24050c86431886526c619ea11fca6d0e4a04ac53c802b14b219d45248321047e207c43c887f0bae29d4528901714a908fe01b8035047d0c8619d8a6d0e4a00ac52c812b14f200dc01c8343069229145288321149a0bac19c8ddb0e0629a43c88351a2de04544324339825629e40158a59006e00d44d1892106720fac11e4321877e0bd485a93370cf504ae1a88a49064229041a785dd02550c8652483af0e560c8401b8033007222345f287030f221ff4162834d04910ebe0158a59149200dc01980390a7a1cac1d7888d12922f9426384c319de1c042eb847314c2) (ReplayFast.packedGroup 6 0x515c59f8aeb09f6293c56895cb05c610da3c9c793117f570c60d479383ae2d3c59f813b06de172c3a286c3188e515c4128aeb09f62b4419d8b03231210de10e81012c51075e70385e5187217940eb8cd5031d075e0108ad100862dcc21b8b3f0bb22bac1ab80d303ae03dc09688cd175e357c58141d7886e2cfc2f28021001604ec049855103ae2dcc3ca85c300f626a43c944378bc2063c8688c1b004210dc3a290c50dca416464081171f310ade5f288a083eb0adc0fa48a1892e33ca448d039088d0bde17b915e90c3206c4308c892766111a432c0cd01aa225a415c2c51499208616287f890334e4430547f19396272478b8baf0fbd10ee3968143103d0816062820487e71ee4432433590221652118c2312a461ef43b54321866a168c67741ab835647ba187c00b01272914167881907e6024c5ae8a1707e62d641878a430b562d4c21d8b3306422b7c8688cd506ce017c2b985c916aa1abc541432187e610ec5998b590b562d4c1908b550e8e291ca2b8911158a2f6c1ab812a86430c84094881907e6024c5ae83ab0b562d4c3f882ce887720640498b5d16b20c8409482cf0b562d4c694924b16aa2b7c57b83ab08590fce18785ab16a61e044268b5c861f16ac5a9882116ba3aa42d5843b061e492c66a85c919760c8402f921c861f20845ae843b064204a42d58b5315be082445f82e51232287c5ac830f12222f6c1f98ac506ae20ac0958b3290570c8409482cf1a523ef21f9ca450b562d4c771945716661d1c7c18b54861f20845ae832102520b942d58b53041210ec1d08c17061e0cec1ab80c507e62b12410cce308770b3c40c8b2111422872190d0f316ba0b3c50b85ab16a643cc5ae8ea911be48d41d0889115be292416785ab16a628e4410843b064233fc3a38b550fe32bdc216c6af067e10b2190c0450b562d4c7b487f10642306c4158ac51666179473a8a229043152452285ab16a62b7c10487fd149a20047b481cd08960dac410806d138d28e6204840708663da43a548df859e43cc5ae8891142e28e452485ab14a228f446f840729d128f616790f316ba285c51c8a491ed21edc20481cd16aa11241628a5491bf16ac524889114720b3c8798b5d142e29443a582c514aa2d543a386cb1a5228f446f4a5591222b7c57b833f05c629142d58b530412290c3578227048a23b44c78f3112ae3eb4599854d08e617ac856474b8ffa151c2a4874b0021294603282d904ca1e7c9da4a4d8e8e3bc251cd0f31471224616785ab0aee43cc448457785ea0d9c1df8e8d278e492c2bb4a49a1e616ac8a14a478b562d4c1048d290e8e2ccca2b8ac506ae58cc4cc4a458b561ce45a94a43859e47bc8798eca94830ffc42e4a3d8b561d1c76892169373444c4dc8e0a94732d642d590ec943f16ac8814a1d91220b3a253c871094d12a623384a88b57002c16785ab1642206450e88a116b9287600582cf0b56285e4388b2093ff0ffc47849f5889e23c22d5c00b13fe2d643a4882506d62b146238adf15ee16ac5aa881913ea42fc6248b4293ff20644fa924b15be20643f189f51dc616ac5aa82cf15ee0b8c19f8a1702520fec4ff4a1795be2b141ab85ab16aa2bdc113881913ea42fc2f58b430166075c82c848901ee39144fb8ba716ad27d65ad89f516aa16ae3a289871872311c19d836b0b9216aa4facb5b21f627d48688ac50ae62d0c4458af693eb2b7c56289f5168642fc57b49f595be2d6c562835713ea2b7c09482e5059e311457b874907f62d644ffc991201a3a4a4facb5b21e631143a48e92895312a4a4e45ab95be2bdc1718ac50e8a1b0c60d8c450b5629cc27d8043043a44ba477c2f511dd22ee40688071822331c45d41cba6964c7a087c1cb021e05024ecc34b17a905ee096812f07fe020e0bd8082937b12844d949b9a16241624d8cfff15a126b684c90589357142c814810c93531b143b48817293a51dc64085370b85269e17a826d1f3126562f7836901d526468b98bbc92f30bdc990441780fe1652075c0eb082e49ac072497784aa1d4228cc72f168d144628c8511098d25b646183d4929b1bcc7f186f4929703b41c0926700cd24ee408924101c924e60748196926b06e464049338bbe2d3a498cac90baa2d1a09bd11d2a1d04ce09b81330b2d241e2b8816b0c3923ce10c88e691e31dfc3be83ae91cb3b34ada8b0091bb084463448bd9392331c4e88be5117755342d8426384c6019a45ac493080922c66a28b54915b130c46e48ab95ba155c56f487d90fa2d1a454cadd11162ae2441c8892c56220a453cc11175e24d2452c247049209f412f48a190ee024a448c8911641225e22783ae912b1e241d7489395822cc4445c72f111522464388b5c911f0ffc1d7488b8942089c08085d30696389c84489771016442a444cb4f15a242fc5754887818e124a441ce930dce089c167941d10de19642ab8e3b2632174ca85885b15251e5e5cc807c83e31e5c9174029805207c2023c0471271114e014804708a50f6e014804707b503fe014804701fd1b8601486e0851f00a4023828e815700a402380aa821300a40238108865b00a4023832c90bb011c5e84007808e001a419c047005230b2417c04700523e72416c029008e406213dc029008e09ea0e0c029008e0702414c047005228f240ec029008e429a3f5c0470fd5077e014804703bd)) (q (ReplayFast.packedGroup 6 0x1e542d282bf14022b84acc8ab909021764021918d0f12251c91083cb0dc2256215fc00b059e210443782dd004215d409d830f0aa216943ca833929962b1c069804306ae44e4837896112d604a466388d500b204b46e88d2101ee110415f85c30b82435c03d86731ed2327400843398d5e15d409d830f0aa212041048fad131a239c171922085bb2b9c00e82dc804300846ba41118c12367a010c00b059e21bc010836b02222b9c16ecacd16ca31ac57f41118f6e1b2c3a38e6503ea1daa010c00b059e4d7c761836c802704ec1b78cd5278e0d9c00980210222074c34a886128a254043c3401387a2496c1e9914909be382440b80131b2e02149ac82dc80430c9418e80211035028605083328637176455f42bf90224ba2158c1930d550a9600885470ce6435213fcea71daa0042130c30d1216244c4738c7b0dae161211ac5e5122e002c3628687095214ea049c6c3012508ce1198235057e53d2121c00b0671035e0a780d703d3130c46241d79c42387433d872883a32104267418595ce0d5c843412b82761b0c0954173814605e40aa412b86de43e49bd8f368043449403091528013008433f8008802715c4365866d0ce2183c00940098012024401d8bce801305cc09480210122002c167803b02561b5480785ab0cfe315471d835314520e8c17283ef10722cec22b81850aa2034c2ec890b122641b463188b318f64f7c1bd858302a2054c2fb81e908ea217c2558009054a1d7c21587af0d8104ae010800b059e21dc010817302520e8c172809100762d9471d835318aa2cec22b891117b604aa0c2cb3b08ae15441214173a1e60242010c09121e60082067c3331ae204b2049c74514050086048802119c60242010d00f23ce002c04980210076033c1308b27109a008455f83a102e6061462a8b1c830b2c8c0948ad905ca283400582cf107215442ec8fdf1216318c66389dd0d6e1af435f8b251e4e261c622833b163e22bc32c90a1095614f442f4173807652ba067cad9157e21346378c551ef237cc58e8a231645008600582cf007617c465d8021003a209c19d836b019e05cc8078093148607445068af115b22c7c17182090aae196442690f3074204a47ba8d6d1216318c5d788e710be3ddc3d187a1020e04140c241d1807619fc00e40cf8be2209c1b5833b001600ec00e82cf21e630e428481291eea21dc06741738be2209c1b5800b007600740b982ce828b124c47c40cf964e2ca45788b2505d62642060c165073102de24186231b39024606085f103ae2da439c80c10b92002c5c48b03016e2cfc8938ad10696010c6358aeb0bca2d3ca14831b0202222c658849918b22dcc068805f019e024c04889430f9a25bc4b98c6d111a509431182070aee26c2067c0b7167e2b44581834b01821794a1485c903ae449c0218b4f02023164068800b1712222c5b98cb116d231ac575879514620dbc0e8812928b21f3420f82eb1dea44f4331891f0b66335c47081c7025d030606780c100162c0c0eb80b7167e449c3ca8b690e72011413f82e3041205141588b2d079a063c3a38e65043a0d1a1e6cb6916f603bc80f8316868f075c5b48209067e0b8c0058b89016e1e545298919123a255c44680ef10560912158cedb018105160eb8b6904120cfc171800b171202dc59f88090aa220143718b5d1232265c1b7891502520c344f98ef5018a2cb407b814484ff09fc06040cf81822c0c0eb80b7167e449c005879516d22e245b9813b01261544067827f99262baa067c2270d5e0cfc34d827e81832c0c0eb80b7167e449c5b4800b15a217640608b2d1c060d1c0678b7302761abc39080930aa20ac41778043044e10841e681c3040e188c2bf896709f246421e6c1db0936251460891d68563075c05b8b3f001604ec049855116d22dcc357879512ae24644ec40cf96062b4406080cf15d6074602f818e830b16cc21540cf96062b4405b8b3f03ae31ac5b440c183ae2da405b8b3f19aa31ac57540b7819e02dc06082b0816f075c15881d10bc2002c05b80cf13720c64322810d092e209c7018b7316d21c8458186af15a22e241a58227085e0f341758b19030a475c9df89a30f2e248432a8f25066d0c664d58318885f2c0c0678b73044e0744568834b056226e40eb8b690d5e002c5c48b2d14a6191448e810d17ca125c8eb42b19606075c5b480cf16e61abc0e88ad1169e10bc44540cf9a5202de0e88ad103ae2da40058b8914622e049c185eb2496209c5818aeb06760b8ca0c80b7169e040402185d31f3e031406380cf0562024c8f78557128625bc4ab873f10b902de0eb80b6885347cc2cd41d19dc6074408e83cd965a2c0c5b9822700162e240eb8b6915d626ec54b41d19dc607443a3818e83af10dc3c98437031e075c5a78b3f0b9614fc3618745086e2cb402f8ec315d62b441e686ed08e630944b588d5085207821e6c53f130e0cec7618ad100be2bac59f86c30e8a10dc59681d7169e22241b783cc911314fc761805f03ae002c7098b888a7f10dc59681d70a7e245c1f485f128524fba3c9c3e9031d14fe0c78437886e2dcc00581d70f2622243a4853f167e3b8c9258883160514fe21b800b11121d2429f8b730e5e075ca2e8793171202445a7870b12e62f9438182271605222621b8b7303ae311ca2b8889160510de0eb8b4f0e8a1b0c5818c1b188e) (ReplayFast.packedGroup 6 0x2c344368b5f10d238e422ad3d70d2e4832207c09516b2103c6718b5d061e2d6c3a1831323c6134a207cb5307ae02545ac8ce316ba0acc22b8adf081e272c0028777161a2d5c22a8b5f061e2d6c67184a688ab21a4a738e38881f0f5c6718b5d083202545ac82b3061e2d6c88b886d16be35dc71c8b4305ae1754207844887af338c5ae809516b20acc22b8adf07ae152491a8b0d000a272c217843388320c3c5ad881f10da17445af8d77168510be187874116b5103e0ea8ac487af02545ac8ce316ba0acc1878b5b0ffa0b5c71c84d2812b1154288404b84d6099404a801109b2474402542b3861e2d6c22b8adf06b20c3c5ad83d716be129c159840f09860f5c28c8b5e881f0f5c5af83eb061e2d6c57b840f07b21524217440f8a322d646488b3308ae2b7c171830f16b6175c8d588550e36188440f89cb1392263c6368baf081e2f545aa440f861e2d6c2eb874316a608247b7440d880e3ce21ebc2b3081e10340088ce316ba329428442b3861e2d6c159843307ae14fc20780110a8e2d64426887916b914fe5af83d7061e2d6c29f87f52356129a29fcb590a330c3c4398b5a87af0f5c288cce316b90f5e1eb850988aa2d621ebc3d70566438c5af8433061e2d6c4368b5d235a2152253c86d16b90f5e21c8435061e2d6c22b8adf0d521a9c2e483d716ba129c269c86d16bd129e1f5830f16b6102c57b8b0d1c1a001448c89cb09a62f5488b821d16aa2eac5a94457861e2d6c21b886d16be115c2208b5488af115c5ac830f16b610dc4368b5f15ee106425387910f8e1ee43e290e316ae004435b81cd0e5a24345f289d1103e172435485490fe6496c5ee44a788ae2d641878b5b086e21b45af8af70832129c207840d099e438c28484d31242275428884390d521cb42e4881e8a230c3c5ad843710da2d7c22b8b59081e133c3fe4509844e2bda278c8bd103d129e22b8b59061e2d6c21b886d16be2bdc20c88691c7235dc32a82d71686129c2848ac50baa207c4e48baf198e089c278450986ca07548d744f196862bdc1878b5b158a29cc7308e8a89a70fac2058ec91619133e2a385490022496cabd840d05ae4a52261c7fd16b112a63c483b4894f1c6c22b87f916b1115e21b8455861e21e45ad44418592434c87787d3002110de8f38b5c885f21cc5ac442183aa17b40228dde88330c3c5ad834d15ed105e310850c87e32b7c187835916b50fbe0eb8b5e879b23d442e436d9d4e2eaa1b5c0e5082d0d4e3958dd8868f3e3c3cc842a8633206c53540fb90f62bc202ac0fb00120d4c1e68afb06da210496183470bd617a457c87810e460dac9258ad514662bdc18c8af51196015218cc31913710db61f78b03068e0db41f48afe87df210400443cd8012004c5798d2915fe0db643780fb80162c12063c2e901f6031c7cf436b868e3b8c1a9caf10012002caf0434795e60ce60098008840b0814188431b907623a412842dd9936556215fcb3d0aa2227a11ac22b07e20cc20c2c3631e8d059e253800882570b64777408b899a188c2fd405f98da20249a3857f0b02115423e88650d7e1aec5b6403593461704490808a803b002c16784a7164a0074578841907d22c8c010c8470859007600582cf2bb2004e00985e90026002c167886f0aea00742f28917104e208c61c935f02ce2ddc8f283670e3604ec35b8aff15ce0c3c48682e30aa2227c4cd401d8026002c1678871108200749af8b272c32245c3a485f1104a008402f836c8043172c2a7857502762c94187872f13790076009800b059e21042ba8795113604ec1878e75003a245c55185c90be2008456e8b4716922bd4ad986b70a3234e2010ce750cb2361c4b7897318da2f942f1803500421a3457140218942008201acae501a62b2a010c72f1ac500762ba813b1cea002c167886f003a50747d0800b059e21bc0098b770aea04ec8f2962b263226cc187401380160b3c43788410aea1e543a9801302560c3c2a88625004200d465d81851f4208d45518acd14524794b15941d00864c6432c80590c863334342896f12e62514064847d08ea25545f285fb03ca1444269849312a108d601a8cbb030a3e84009800b059e21c4010857502560c3c312884126be5864592943f0cb212842398684830b00d4009800b059e1794868891726bd00d60108575002604ac187800b059e21bc01a874915ce007456691e501a617640c285e312c2331c02c941d088208d201ac0130aea3f2a010c89b00271d4c00582cf10de21042ba8795004232ec15f8cd521a2311c2e4871b05ba017c3658acd16ca004ca0e934909020c3c01a865925b21a144b089670932127449f89490bf63d0c278894f09a50b7615f90d119aa32ec2ba813b1cea0b745638b611a42222c57c42dd857e15d409d830f0c4a434473a8cd50b9232ec24092d912c2331c16e800b059e2d1c8e28d8685bb311c38d8cd50b9243441b388410aea002c3ca82cf231e1abcad18a83077e365215fccbb00160b3c438886f108215d43ca935f141a2c8c55f831b00be120439c804302762c946f98fed0d5e37bc8c68789128e0f2c0ed8af100522572010c00b059e21c443788410aea1e5416e8021027626141878551057e17c419c90fb16462c943578209181a263447382e30db50ce676d8ad8857f15d4420800b059e21bc16e802102760c3c3128551130a))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3862b085e114de0184031848908be0434074926c818715847e3809d009a030c03384b501c204cc106c2fb1b861a1a099c0c300ce12148f9911281c302d474886d109ba214a061c5611f8e1784026826501c2164c70580c3024f204c17d84612889038602685610bc20384093907910260beca22832908ce170c29d8133104d049e02685610bc203841e083c71f8e0e2c74881270235038613283970736204c17d94451772119c07041358ed22e6c26e8a6f00cd027604e813505f6204ca7a826501ca1da45cd84dd00ce05de2f58a6e826b0134a7a80e51d223e640938135073208342f5836b0b2645049158e5502ee4b82106c09d04ca47ca0f8c5572bae16ba0bbc43d104d04d604e826523e653d47cc8e91016a02ee2f58334813b0134a7a809d0176030e74880b5073d02ee05d809d009a53d4072881305ea0bec3b884610b2617bc04c8fc1026902ee04e804d018653d4728876b223a48c491a88130da202d4860409d81760274061c5050ed9027602680bb1dd2027491a8e50817753d407285990c06446204ed4f501ca02743438b9b093d027602680671d0653d436886c50235013604e804d001624ba026c09d009a0e4c1c88e91018603940b580b50366130c3b684e91dbe14142cc409d809a0e440618f990d5a3a440b5809501ca049c0af80bb016a0e4c1c383eb00aa32cc206840b28a247bc0bb83b7013a4464528876d0cde166204ec2cf0122465c91782e30aae203c4378921013a38ea0bbccb323de0b3c04a83eb0f220ad43dd8c0703e248bc8cb885f0aae1192061c04d07223a441c98fc70da6158c1068706809b0ae40268fc70da609b405c879f147e53d49b18e230a023e1c00881ad083502e61368314809b48ac0bb8e91071e1b443b7809102ee030c07280b908c2138c02682cf0bd629bc2cb809910e2063c2dc801d15b101362098411009905de06180e51c8a02e408dc0e50bd6289c0bb90230f85030e08d80c30862226208dc40d1d221b44271838f0edd030e02a840b057232cc204840d01ca02e417d8e450d0e0e7435686cb04ca1d9c3b1838501863b8c157811a896b17845f54385a3de02541f580e32902037c03383850a5647cc286858f27090e166038385232e1ffc328922e870b151425a40b985ea3a441c283bf28a2417405c8d04870b0ae41c2881101ca269c82e911d0c7a3e1c26181ad062a28fc280841b8bd61a8a1c2c2f51d223f1ca678da31a0a030c0db841b09861db413283851a19130e60189fa88371d9c763911d0a0a140c2cc42b98136158c3e88fc7099a106c26182b91d8e447426f91f0899b158c20695e909ca18ec90a861f246a099415a839d10263a02261c5631f8e18cc30e84e702ee17ac51344a78bd202420bbc0e50bde05da22bcd7524bd10fe7348066886f008c0128310886704a458b435589a2133444b40a586aa35ba050c0a5014110be1c086e92999106637d85b0881f0ba4249404f93922ebc4e582e32a36255c07b804e87eb0fd44c143f1877e0bd4686430f8da21da2025c04b0ed10af62558782836306c4afe867a8363430c0d841579c7a30640da8187002d02561878b5b012a2c8443f815715ed06866958f4082af055c56f809516420c3c5ad887b086d055e1878b5b012a2c841a48b5907e20af450c887b10ea2d745af8c8516aa43cc586897f16ae436c35b81570bae0c3c5ad809516420d24217881e82af0fb41d182e3139627246158925175e0ecc6b38ca9061600341be80cd0342055c4ab88db0aa6124a1f8c095061e106462a8b3287df177c7ea43d78bba341a1e2c31f05ee0394a5542bd812a2c841878b5b07de0fc45a1809516420c3c5ad8af706921744672830f012a27246638419061e2d6c1f88b430ba20f5c15e8655196a0f1445843f1812a2c841878b5b0cea0fba15ec09516420c3c5ad82bd10fe2d621e2cc550ae50af61878b5b078a0fc4207867516860af45a9841115ee025459083490e6a174440f809516420c3c58689cb185627cc56f91e7083323dc5ae42bd812a2c8457b8411161a0af45d595db16aa2d5c35b9578881f0254590830f07de2d6a1f8c09516420c3c5ad90e307df21d45af43c5878a2d7c87187c707af2d641878b5b012a21fc59043c5812a2c84187887516b50ad629c82c103760ad204ac095061e2d6c5ac88790a210ace0dd85390021025622b8adf061e2d6c1598b530e6a0f5c5ae809516aa1abc1f78209078a191c5998c0d17de52ca1e2c45715be0acc5a98209012a0c3c3a683d716ba0fbc5ad873510aa4a6c1d083c50a922c344008d6d087e30ac8dc904c87df115c1f8409588ae2b7c1878b5b06b202543db8b571d4e07343df89bf05660f5c5ae830f16b62d4c39a845715be0fbc42a929b07420f148268b0d0b92207c1048d4e87df0c3c5ad8735143218843238e05166609d42eb8481103e272c6368eff0ef2161a1ebc30f16b62d4c39a84d3012a1efc3dc8b5507ae2d5a159c30f16b61d0428882b316ae02541878b5b07ae2d543df84d287af106404a830f16b60f5c40f886d0ba22d7c5a186750f8a045443343d7812a1e441878b5b08ae2b7c4e589d1000a2f945868dd9168621b41f742b3812a0c3c5ad8dad0f72134c5ae40958566338c5ae830f16b6103c5aa872d08660acc04a8b5907ae338c5ae845715be0c3c5ad89cb000a) (ReplayFast.packedGroup 6 0x2da4061c6af0e9d030607d8b02817700144e540b98ba2128427840b38f723682048c7b905921b143dc87690db2026c8cf85471dbe0fccaed80110826557203ac49312090156004932e809b002481b401d803a27bc04d902080970bec060401d8012007404a883123de012c5c287b905f2300c43f90ef1659012e00e81ab038900ee025876a805f1ed41fe89b6803b026c327803b009a05ac13686d30ed600ec04d864f009a05ac17d816902c6007451f86150da646a401780670022393c759404d807600741c4403b8136193c01d948d007615bc27391490c3900ee04d864f05f600ec1ce905d04ca15c48a485248077002404d864f0076477491a84df180a18d4483403b8012026c32782fb007613943b2839f081a477201dc09b0c9e00ec30f8a3f0ae100ee04d864f05f600ec17e9149120d00ee132907905821dbc40882b30c3d007604d864f0c1a00ec0b586d10ed2026c327803b02d61b44306816906e6026c327803b02d61b4430681630a6e007201dc60d013628fc327401d93be142ca2280668033176c2bf858101a22072009c81100ea171c235870f0965002e17590811475002600e803b2496007401d8367003204a4005800921a24f1c167801316622b0402a846f05d6391c1a58333123e23fc8348457166d00ee00480b30026002c167925f009a226c059803b0122004c00e804d0e8e515c560804315b60d5c00c8129000a23b459a9315110a1ce41238911043a2f6c7328317167102ce45f80b31a520132059c0b3003204a40058009059e507402a886f052102d6448844a816701340b68dcf009b013445f813a809b02d419c80b3009a2cda059c5e5009a02cc121800881670ce400c812900122b6c1d5800b059e2cec48b8b35085a0152026c00900160b3c2f2801d003204a46578ee31892013419d80b300aa462432289ab091241641fd944d01ee0ccc4378919000a2b9a05ac095003a0064094800b059e02d456e88ab21f6196455c80550ba645ea05ac00b059e002419c8095003a0064094800512de02d42ab865901722cdc7718ac90ba6361a05cc09500160b3c19c80b5003204a4004800512de007402c80b921f6572a05cc00b059e00640948009000a25bc04a8339016a01642e4891905ca0074771882700aa0cec1fd8f66816b00640948009000a246400582cf003a2cc47718ac300aa0fec1a08f4c8127026c04a408d8b7e24d42e140798d8613ea00ec0190252002c00488410026059c0c78b1d1a520fa42f5801d164a2c8c4138ad90d5e0cec1b480551eea0bac5ea90fd123a26e45f2864523ae125c086404d8bc215842ca911306f226e200cc0b5011a0c0402680930bd6006462190268033002402685e9001601e400c80090126306c42087490dcd0066004804d0bd201e4004808d0126306c05a88410016015418080190e92220a049c0b50012004c03c80550032024a05ac08d0012004c03c801d001601541718019009a2704771945706de15cc9a39543166e1c6c647408d80f200640268055011a43ec05a8ae515c61adc22d880d115102d6004801300f2006402a924b01270dbc2b98893166d02360b380790032013402a8b1f164e2c9456c86b719762afc87e880d111501f60f7828a8033013400c807d011a002c9878008811b049400c804d261501f601d84a68033006402680090bca004c48b8e7a803301f43638489011a265400c86ec811b01f424486c70ac217845378597013203cc93391f280fb01e403e808d023a024c08b8087037212cc92940938bc215847b6408d80fa178403c808d016641644d68116811b01f4364808d041e1bbc00cc7490031023604685610bc23f52046c56100fa01e42f0806114de41644d6811701d20aba03ec56100fa52042f0859705f64cc4624407d8bc215847b6807980fa373c03c407d80fa024402685e880fb48ac03cc33900fa01e4046803b012201342f28c390bd102360268b39167604943ba809080f3013459c8093166a1dcc59d808d00760242026c0790d8a01343a28a1b188a25f203ec16716390136026800900262cdc03c800b059e0dbc02a925f0012004c48b8749188a17c42b9889280f30024009804d166a0dbc03e8b3700f238aa04ec40d200101e636587b70e8e33fc38880790e2501f60048013009a002c16795d90012004c00582cf009a2cd439194d9142201542bb8adb21f64c54171833f085a2b041dd83b90086048468c899311d603f4608854b00f901e60fa91d30ee101ce0fa92c107350136026807301ca30642b18e3d030e005c0d480b902ae3442039c09d009a3f1c03c807305f6391434380b50ec60e5c05d91f307823a0c08d40bb9f8e01cc03c80b501761a1a039c079009a3a4436883950ede11840398ee91f7d01ce03c8e91072a1b443b7846105ea17ac039859680f3013404e820d1d22038403c849f090a049c0334079809a027410680e11d220bd4039c0c501323a44061809d0f2201cc04a922b001647bc1678ee3001217bc17a80791216318c8a68c7f031e308400e407980aa04cc1a2813300160b3c771800905ea015403c960682673b8c00482f505c2015456c801d19da2c8c19f8dc481c3013404e806301c206440c9818b073609ac0bb858f0266004494e81af183504ce29c852d0d4503862f58fb28187027402685611f8e030c070815f0419)) (q (ReplayFast.packedGroup 6 0x864094813b06be1f742d281170a9619d416f81268a97122c16d81290b4a045c277925b023a48d4219800512de152c08d85870b7e049c2ab90f08b4b1d0c4514587822e27b43e285f88a972af42a3823f12e221a21afc48b05b604a492d811d246a10cc002891904320e8409d816d06be195432c81270ac2152c07b85c08a9704ec1908ef486bf0fec3be877f0a9621141af457798aa0152282c14f02a227fa231c4631bfd09be361874304de1bb2275c33909ce1414275439f85f6004463c86f9073d15ce6ee8743256648d47a085730812101c7538cc1190649bc3fb45738e864acc17d86c30dda3d042b993c11cbe1b0c332457381121f0466087128ae3089cad6456f8ac23c422b6c6210afd0e7e0b5839e8ad30b8c09d44dd8e361d0c26e456382de005c06e44dd9be2045a26bc4d708d600421ecc84d109613741ec435f906a1eac3ab835f1ad20dfc1bd814f0991152e41a885f233227842ae892506fa25dc1bd45458d9e510229fc64d07a90d7e41a87ab0f5a1d542ff8151029e223a194c16302661dcc088424184820d7c08e80930a8a2b9c04887bf00d6436c95d90e523ee478c56e832923120db47c587410eb90906571835f15b2047429f854b0ac609022b2c6b70f4e31022b1cad701222b9435b809310760d7c56c8ad518aa2b6c2a895f88a970d7c56c811d21e60902056c95510760c0c44f82ef06aa02b22a2c11d06be3dca29fc11d1fb60d7e08e83210e820d7a296c9c90d72331c608882886bf0d7c56a852d139627444e48be5175e14fc03591888a7f024c0488ae50a7e0fac2a28add0aae227c2208ae28a8b024457286751aee4a0c3c8918b15c514fe049809115ca20ec198833317aa087407b8ae307223e2c4ab85510aae2b6c64b8adc8a5b047440f811d0a5a2b9c0d885d115b914ee11395af286114b667187e307110d7e6718388868b0d7c1a2813a86db234c1b6452b85ca46ca292c0910bd114660498e308a23127c425450b97d25432196c54f06590436404810c84f7202c13d41358da204d2003c753000d000e1738002815b20340564509901622ea084c4a10211140e2a891388837173c20d41f980c207e201dd4f50075022e41d808a876f19cc1db45018bea1a2a27dc5f50ca5005e2fa801682df17d40b744e98bea13a2276c5f509d9025630e809489e3185c04a44e78c3202520b5c16b012905860b0809489cb18ec04a44e18c7e025226fc60d012905760ae809482d305a404a44db89b6025226ec6410129135e340809489a719c404a44cd8cda025225ac66b0129129e31c8094893f18dc04a44958c6a0252242c633012911be272809488d719f404a446589ae0252230c4e70129116e26f809488af15c404a44538ad2025221ec563012910de366801b095a1992086c80b0219008e0118452851f20f41474317886e16b209ac5650269001e36a83168007000c003443b8fda41b2056c807015910c61a6843a885b1ce470b41c38aa2070a084c5d10211108e2ab89bc884320f4707441b8aaa32c20fcc19503f1104e41c8832871f0e3c9834411aace049a1ebcd151bcd022e2a8808a830b1d040c2427386c60f5a09ec02310c903fe3a0813c8003000407f41bb837609ca1fec74108450096012882e804f009c40e43f380ca451a1f4c36508410f16366929e876f15845fc439d8bba36c2197c6cb065d0e6e2f68fee872b159469842d380ca0b4a1c9c6cb1bf90e463df8baa871f24c408b41e783ce04ea1c5c7370fb907ee36481fa871336f408e43878c0e059a1c2c4e102510de6aa8812886e756e408b4371ab7a058a1b7c96308650da6a56811686cf447c09443579a0205b219fc61b01290ce630f8094801300247d242dd80120b7219ac00907890afe00482be8653002430243218012239218ac00912990bf600488f28433002410c40478012011a0eec00903b90be600488b6859f002494442c980123f2215cc00920a50ad60048e7c856700247ec429180123eaa145c0091a3908b6004822c84870024aac423f801256aa107c009131508360048d3c83df002498b41c5801230f20dcc009194106be004929883570024984419380124ff20c8c0092829063e0048dc8831700248ee41778012477a0b6c0091459059e0048b2a82c700245bc415780120dc209dc009160104ce0048b7e825300245c2412780122d32092c0090be504860048b3c823b0024574411b80122b3a08bc00916e104460048b6681d300243a640c380122e2a056c5fb0c02068c05640b381ca01fc1b5856d0b2d026e08887108123002404887b901360254708867912fe0074059806b196a03040618b2b160e2c8c5788b1f05d61abc38f855712ae24644cd89cb0c26527c113832081871ee40488e110cf225fc059806b196a030400e809b012a03a408b8b19169e2c0c5b485570692030a08bc87b01d300243dc80911c2219e44bf80b300d632d4060801d013603a404a40c18012045a059c00901661ee433c80c1022f12545b8410d8d661ad440140c18d96351c8b890e28167002433c87b91c22024404d80950dee02cc865897f003a0304074cb4d16ce155c357823e818319e405990cb12fe030458c80e190f62c1a060c7b90cf225fc708923f012219e41f5897f013602542ab801d01820bac0708b230d5e255c48c861317a9038600e834910f6) (ReplayFast.packedGroup 6 0xe410c81870a9e049c25a854d042a0ce42738495094e019c11d82d90b8e16fc5e185e70d323e34ad39044842b153c09384b50a9a086409d821500c6074c25386a509e2179c11d9436842b10cc1fd8163042a45f408e85c70b8237d42f381170012046c1a59174830f04842a78127096a153421983fb0252436c1d082430296061c8be837d124e246c2e382150b8204742f38df50236276408b4243896a10cc1fd81290672139c24a925b0476047400289190b8e16fc2f380f702360d04199423b88ce3f4210ac433029645f461d85c1124e179c48785290235083e6718038817f02fc01c420d8d7e04f2067c5511eaa23a435f875b0eb21d448c94069924e278c0344039a1b6007c0b181670072033c194804d02520b3c219813b0242024c2a8810f031f036c08b410f909a54e414980650d860c54231848c819f00e408e843302ce033c02a81290316001448c813b07da3f7410e83910485033e288801f024215442198167007204741d1813b07da086486d8163019e036c08b8f4103fa317c48588b314fe555a06dc6b72bf1033e09085510866059c1d190db027604441648056807300e48f3805480d30df41bd8151029e1d5c12983af10be19741ff40398866436c00f812102c600e40678f4100d1033e02691e7025100e61098039009a54e409440398866436c00f812102c600e4034c13b02ce045c35b95f90aa2024c8f3818a8073007c1378ded0e861c3200fc13b02c605b42ba85770072059c0878c5502520834180801f0d8637743a18f4125663f34a158211068a206c03f817501ca027c157833524da1f9c09382b3223a046c46181010866086402180db07da033a00fc20d0072059c2bb813b022e007c170821900d2084c10891f301ca52f408d8427024e177c079836a80d3063c88e83c7079219142458cf5127601a200fc1630072043c62a8129003a059c1078433074a04ec1f68117068a090c39782271232007c70d420f822e059c09d83450e5e089c03581170276058c3ee820f0012386a106c163027615dc01c810f18aa04a400e8167023a083417188710fba024c035843307da001448c82151a2e07f47a08242842b10cc0b6890b11660df41bd814f0eb609543f3864d05f906e62398dec821f013462a8128807300e405fc04d19c604a201cc577007202fc087806300ca15243228fd50d421434079843d0a6213b2087c0bf02c615dc01c8ded022e1adc09d82db02521df40879235043206e41d886f30dea1b2410a83072902046c9758f65024d06e6149879d0851043e6f68163022e1adc09d810f023608541f486f30dda047419081fd0e360b8c0d9812709420b7c60a843d1e3506ce17181fd03aa15bc11d91f3018a37ac18683eb12162ebc5ea410f9bda045c0b1811f021e049c2b0859714de03144a59047023a325c97582e306821f7437986ed03fa1c6c1868c131be1043e6f685d3037206ca05fc577007237b409d81630b92177c2f68127023602fc64881290efa06cc08781b8847f1adc250871483733244094854d101a155c2ac855b090a166406281b9129604720dcc101068206e44898cd71afd06e67318025061902fe2f6811b0bbe049c05f855701260f643ee8129021e48d492d8433023a0fec00295de821f203440485ed0236177c0938ddd1eca045a05fc5ed0236177c09380bf1bba06ca05fc5ed0236177c09382db246a496c0948433023a00141a0891912de530471387dd0942169408b40398aee04ec0b1816d09160b6c094877f0efa02fc2e485df0bda049c08d810100720e8491a925b0866086408e8005068224644b794c117b2352c83387dd07f2024c2d28557115e045c63a8350807304ec2f6811b0bbe049c2c7848b091200e47a081b9022e42fc08e40398bda046c2ef81270b16163c2e4848b05b604a409d816d0dd6043c16c80670696010c0ba81d3032e0ed447080390fba024c2d285570367222c08b403982ea1bac09d810109160b6c094841f00720c4c0cc815d038e1a22087c1010b92330c3fc88011bf61a4c34f8449089a08fc20682c106761f742198011298206cc48f8bfd067d02fe2bb848b06be02fc3ee810f048b0b6416b91f300ce438c0e986a4821f32945ee823f002225c422491b110d102fe24582db025202fc08b801d091204ec0b18857001200e439782271be2268c5f2892113ca043c37282450b0e019c14a82ff0b2206e408e832105c62f542a5c3eb089211140ea815685ff152c0e681d502360d2c6a0843304ba1d2c00887ef05fd161e0e986490a97112435283eb1a91091616c87f523e633d40e986aa821f122c24486ef10221b2408782d923e61c9c033410f8ff23cec16082bb08920a549ba40398dd21bac0fe8857022e122c244813b02c61cbc1138df113460c9c01c87f91e760b04224844503a607547e6815680730b1416c824500ce0cec01c8320817f122436187431e820c4c0e6854b0c9247cc2c88fcd05b202fc022844d021e055a2a5c313039a021435286ab1e963c143f9926f19821c5a1afc1630aee122c16d81290efa1dfc00e813b02da0e8491a84330432152c1af88090d7a1afc3ad87590ea20dfc4948941108a18022a5c48b05b604a492d811d246a10cc00289e102c6024c21e84850fba16543ce8f41022e406c32a86a1205e151c7e08dfb067d0d7e24582db246a))) (q (q (ReplayFast.packedGroup 6 0xb6e206839883f701fc7e281fb04b63f52164c457102d0b06249895c857705ac27342b59096062a124c6590e1507763ea878c80c3019403084fa83471ce4553415d8b8a11a42594145896627b41d8859704260262098c6450c92191c6998e70819f12542538066815b06543a18f410b4e57ca031c5470a6654ec9b640398e860c4a00fc2d705761ff2006c13b003e00e405680930fba033c02a8ce3025201340ae800d077e018c0a282490261051624a84a71d120512098c11b00c6338c094809304860c4c08b822702c61cbc9a589a11346335c193820f058a34d40984063877e0bd404987dd02c61c6c3a184dd022e268c113832703ba068c03180650492046c021834b048e07f419195f12a020e0a124c3bf03aa0d9412b840d088d083e021834b0491068e3a181dd02c6024c3ee84dd1342335c17a813105b20b5c92c80670486074c12b801082630efc17a82990346046c14881bf03a6010c1a580670262084ca4d41dd877e0bd40498495094e019c16c821305324ffc4e195f1224a54043a595a708ae1f84a278338801b033c01c80ad00aa338c094804d01261f740ae813b02c604741718321001a1254253923500ce0b640a2871b0e86045c113854b1c3505166618801081a522a006c13b023a0b8c05680930fba033c01c805519c604a40ae81630efe013441a8375003e04840b6800d07d6083c0ee811b153e24445f289a50486137418981170d6e11642a6854f024e12d4273814520d6248c65b424382d2134c0e684e708a60ad20eec0930fba20d40ea825703ba004426982430d4e152491a41dd83aa0b5ca818549209a34d49c581dd0bce1c6c08b95ed024d095e2a384cd0d4d083e05680930fba04ec006840308020fac08e80cf0072338c094804d02c605b41d083bb11e20ffc287820f03aa4834008824382d2134c1cc881509cd083e0fc8011039a08360ab844683f30b5c0c3c1570889003601c80cf00aa02b46718129009a0c8409d811d01261f740ae8163003e048442382e319c604a43be877f01261f7441a816d030e2a7c185811b01aa075447888c7037200342a781dd024e078e25a86a4801b0b8c1858a9f11ce203c8cc89611242195419883330d4a00340d388450b9204f47f284751b3906e635e820c830f338c09480930fba20d41ba816d1222242c4d28c63175e217c19883330caa03dc0a288e70d6e045c3a1831302d2073420481bc828b153440485550aa613c4265876104ae078c0a24055819e02b401c8055093e2142067c0ad01261f7401c80cf02eb21c40b341558e86320a056c039015a033e8798128817f483400840ad803e04842a8803906ea04ec0b1816d0bd201343bf8625017e1f74067817511e2235c0c38155039a0c4c056415582c604ec00f803906ea04842a885e9009a1dfc31280bf0fba05d40b688f111ae061c067883b03720c4c0cc820f18da25541818243023607e409386590bfa17ec0aa8759084907e618988411e0a07e2121c12102da0702107c175019e107c0b1877d02da1dfc1da88e1009a04ec00f803906ea04842a885e90c4a02fc3ee88f111ae061c0ae81b9062606640e38409108220ec467896f13c2083c09384371e0a07e408d82910696010c0f0812f023a03dc3788165037907e6204808521aa179c2a486a503f213ea107c5510cb2172c42f90a108020ffa0dcc16302760dd42a886250fba05b4056c117044e02b44cd872f1b11061e0b6874309ba045c056899a82eb02fc3ee80cf02ba013400f81210c4a058c3bf85e91082154441d8039027605b40ba8187022e1adc10780670a9206e4121871b09ba323c4cd82e305da2714636811d024e07041df811b241a00ac86a42438a92058c08b86b70fba154441d816d10021fdc16b91f9002214e439789c5191e37c409382ed1336435463681c1023506e60dc8120841f05d4090855100ca0b6427d81a3037306fc0ea811b0696034408d8121052237a20d1d5031dde3cec3a580110fde513c353418782ea013406785e900721d0c18981cd030e04ac0334187819e01342f487430626073404286c31e8237b466084871a9a3c14779415d809a17a40b1816d0f2200243a183130ff21fdc0cc82d90a921ccc033817511e1033e05f8841031502fe026806b0073007c090813b02c605b486d8433043200e405f820f00aa04a406780930b4a154408b86b711fa25040ae8121012615443978c8e82bb1e9c3d487550a0a4972067c163041e04a43be877f043210cc86d801f024204ec0b687dd07f6057431280cf108e01a20aec7dd041e04a402a80bf0072086421990db003e04ec0b1818703461d0c18982430d7a1afc3ad86c30e860c4c26981cd0efa1dfc09082c1124e21144b281b9018a04f408e942b0dda353492d8067094e05740cb41b9824206e42c2424387f6203c49582c10eae090c8cc42c187f6211c1bd424391d2278c407892b11ce2584269877d0efe04840b6875704aa094c42388451c52090c22982c11bde160423a8179014627d2160c5c922f20a420d1c187086604ec3ee83fb02c6083c094877d0efe086486d801f022e002435b805d2332239c4078847108a266c4f08961125638a41bd81a304a6090c2ce87850a3e089c3824243824205b4093866108260ed40bc85cb0b0108560ae833e830f007c090813b0fba083c0948055017e) (ReplayFast.packedGroup 6 0x6344ab89191b4e1734a4740c3a1ca0292040c3871d46173443f8b4a809f015c8f380a5171a024c42b8c55009e0244061881f139627445f290f32312137c07a823d1c22130c3c880f112ae15342a88081166a228459b40f186ba1abc0788b6e81eb030c40f89cb131e307c4e48cc7175e063423389c9198e272c4ab887d01e22be45b083cf184e1fc2078c6af1e05013e02b91e7014a09045c6809318aa36ac07a8675047a38441f587910376462486d804f0aa203c2027cdab15e62cd459b871f24c6274415b804e8377029407a823d07d6384433a80571b56479c1208b8d012631540eb90cb0186143c29b881f139627444e4898f18da2f945d78c1f009e154406d849d12ae20ec5bb8afd16c62db41998567148203dc07e85c50bce2b2a027cb3915e620ec02740f580ae36ac8f380a5171a215c62a818d21e6462486d80f192ae272c90c881e80af02944b4838d01e2172402b8015257606ec20a405781e2479c052838d01ea173404985512a3a436c427824118aa0e1c0f38b451ec20e8c02b40f5814a315458e80f525763a9207acc55024503c6052951d071a436c42791e7231225a41208b8d01260df42a88357002a4aec20a8d130376207c2f389cb1856255c07883a301ea38dcb074357814a024c1be85512a3a0e3486d884f23ce46244b493b9171a0d5c3df8c8523c619544698741103e272c4e48957198e3d846c78e8686af024c2a88241171a0d5c5938b2316521ac4398850b18610d5e5c6835d0482024c2a8887f21b60d5c29c89cb1216207c36e8d5086fb0294a8e838d23ce462442b8c5506fa063495d931086fb315459a80a52a3a2ce41c690db23ce2e342c442cf8d6e0b3a1aecb2310fe2d921abcb7715fe1ac4aaa42dd8f6e2eaa017c523005d05ce2a88c6d02e50b3e4e5895713a22f944e48509084a0c0c40c417392aa16040b99048832b212c42681950d8a1dac3b4828d17c2019a15ac3571429070e2a8804303860b3c07f857f03b613dc15a42cf88fa11d415ac1dd075d04362b286b70aa212841be870b2862196c1ae40db8aa2189cabf40b7899a1f82052c2cf014a036c086884b016e127a086d1e7023a059c088810d21e60b74219417789a6260206dc00d014b315405291e702ee144405b82b5165e2d045ba8aed16d615448798b1b107e2f8a05bd1e721e61b14426884b01b631bc05b8e0486931dbc274829307b90ad60bb8511106e479c1908c5510ea2c745918af1164a2b642a886af05c6255c48c90f31eea2f520bbc2cf014a04363db86cb0ed6036e42585271099029662a90f321b60294288810d165e2d045828b7d16362dd42a880da821b043405290f310ea2c9c5838a371649043643a8af0814b43cc86d80a5059e31540868177165e2d045828b7d1636154415a846d16d50ad617583490d62255c4e5823b8bae445a0bbc46d021a436c62a91e7064246240bb8af915e62bf43588fea82ef436c0bb8875163a2c8c56c86b11ff504368f3849f08a612d424c84e71aaa08eca0540a5856a479c05290f30d8a21344258c6f1c0a127c14680b7852616f43b783dd09d1029616782b523ce0c843a987e318aa21048799189016e28d45978b4116d606345a88b1b15da0e8c1c585cd103e272c615843b0766029427f878e816f0ad48f390f323123dd41908c5510ea437c2a58a0d163a2c8c58f838715e22b6405b959b0b1502de16787b70d961dac1268511222e153c4e589c918da30ac4928957175e331c05b8f4f06f63a7c1d3810c856b315487990db08420ad4597818d160a2df458d80db16e90ad621090f321b63dd462a887502ee437c58e8b1f15e22c9435b82eb0a9e0ad43d291990cb2127a210c2cf084211b63a186c308da37b22c5cc5510ea437c58e8b23163e0e1c5788b2505d6153c8f3871f12ae0c84614442198aa43cc2c58b4116d606345a88b0516fa2c6c2e684208b17315443a838723ce0c8456c851110ea05dc41b8b1d16462bc42a882e30b11161e59c86b1166916160b484d309cd15de22984b50b7d0c164c78c6d12ae0c14606456f89a600422a5c83912f513462a884831ff9126625a849f08bb114c278437d88ea134424c845c8577115c15d4077880a01dc4da837c881f0b9c207454581220032233cb1516962dbc57f8467107e309c78b87de8a5f14bc2744539962a21ac5bb42358ace2f9c11a43f587ea19a2299c17f061114c62df85c1095a1514a96452988b602541d2c3a502d23da228fc5991fe20252282c5610bbe19d421444df907e25ea26ec105051d12761718d1e88d3127432b8e5888cf521c58a44638c9a101222cce911a0a0c8a214d5e30b81104e0ea85ed00d90ac60339259063e049415843ff892a033c92d82d9054611321ecc45b0edd0f2601d8ba8860f0efc1838a1b081a00440b48de0874b0c3ca7a816a861f118418743159cce1d2a0dac30708b647ac04a84f1036a0c521c9c265288a103426f8ea0870711bc206437d9c8208ac35c84928457390437f86fd045620b21afce41105a1c0a1a2c5e729ea286c8a883268683179c19342fd88de262451f82fc866b286c36594f50ed211bc230845b081a004491a804a860f1b2c3e5830686531da48e1845b00cd0c9e0158cfc862b00441348392860f11bc3b442ff8d8633ea17ec0cf08ae0b8623784cd09e10b7e1e083c31fa9)) (q (ReplayFast.packedGroup 6 0x9542f440318642014c1438111006208b40908117023a15a406a41a5872e3a846408e3e81ab007435782091f5a3d6c4c6857911cd014e14381110062048408e822d0ad21514190800b022e1c84357812902da1f8c3ee805301aa069410181e304160a8a0f1c3bb0c5e42aa0d2cf2d1819035600587e302da04a43ee80530a9e154c2aa87210276007406980d50f161e241da813d11923bfc114891913ee0cc40d2810a80a7007439086af03c6568c14788e7066a251c4cd862d131a1e2c0668541181a080c02942a38b6a2252147c3bb0c5e0354836405380a60ebc4af844f0a8611dc24d84c0850f002c1438b3f04c214945a0426180160a8a0f1c01d060900c601885450062048408e82b7051e0c8409d82e30686044409d82e3041209840f188090af23cb479441e383c60442130c00b0571078e00582e304120d542f3812903aa0984310862503c5098600586b30d6a04a4171878b041200743c4813d04c10d0e00585e7023a044409483430a9a20242a88bc9096a0eac298843286871e2c1048a0b06aa1ad4359834286ab007480f8f28851f00c414781210b96049a1a4c3ab14960fec487827a851f00c4093811d064204ec171800b0242153c088812914160a3c35a86b30f160d0e3c4813c851f002c08881210a9e04a42168849179100c600e803101260904048806b0f7e0d641438b350b0e2c2439a82e50eba38445984287806209041ac806b0122024c2a8852500162dec5b480ef1632555c4e4823a8063002c01885d704f20d643a0881f13960a1c147827906b21d0440f89cb050e30ac636898f041230347b7884920ed0a1e005801d185631b44c78b691dfe002ca0c89f9181a3dbc4f8907709fe0a1c09e431b896a114c2e042b7856e024400682b70522024418d809300d6024412085510bd2002c00e8b6901de2b4458c835b01a60b9436f42b7856e044408e8121023631ac09d4335803a40ca15bc00b056e00c218dc00b25590ade005829304f20adc18d886d15a50c6e4368c6b16090ade0058b0318d62b42151c86d167d0a4e5b4828f90da2daa13cc00b15d609be4368aec84ab1edc19a42438016062a11ac169048641e406741f180164ca200ec00b0039079e1378d251bd9028617289cb139230ac5d78d6d061a0ea405080d911821cfc76e41cf854611220ddc40d0022073422340a784121ac44c78c2b0ef61b8c6b6830d08fe0ea44b680a6812f255c473891912163bd404b830c835b0fe41fb878304be53b42554195a43236ac5ce404782a60544023418f906e19640f8417396925674a2a4167847a38441f587911c3505261b281cf01ce05220aec48902c1053e1ad904081871b141c9846f131102b62b0864b102d023640b84ad011902965a38557071d02062eb8b4080af0d0c32c83fb05c6272c4e48c6d124a25541818e3318c62ebc66380db0116217c74f801310061eac1d3828e809f2bfc5738b6f05c63b3a016c5511cd9004e08289428017338c62a80a50126013c0058091109a212c87984df109e3814009829302ce048409d81631e8215440c74013809e0294005884d109602b42e48c551c0a030c14981230cea08f47088013005a1bba005c04f23ce0294049884d21e631bc0ca80810276059c879843307da015c08b80a518aa04848f38321015a090404981630d6e053c0054081a1e6013c8f380a501262134637819521e6015c05280ad18aa02040a7c23d1c2224dc8b54057a3ce015c02740ff8aa231b42c0857f1f2a255441d80ff08f2008a07fc83b0aa231b44aa8f950b02124c1aa88db222103c663681731f2a22b2056c04f23ce029404990f3109a31bc0ca800d014a479c120809318aa2e3405680f1012203fc5788b1d164a2c9c171813281ff0294078809123ce2e3404980ff0aa2053c0ae81ad0a262bf20d6c0ff029e479c5c681ad1396339a0d6c15d01fe02940498551009e212c310884d0742479c1208c2b18be07f487984df18e505768f3899e829f02940498551009e03c4426884b0c42024405691e704822e3462a8b6d15f620ec1718e05052631cc4e5881f0e361bbc37a86c71a4903fe05280f1109a212c1d08091015a479c1208b8d18aa2cdc59c8af321e638144278275275603fc48c956881ff0b8c049883b142230ac4928f17113e0c2c1bd93df0abe09540a78751089e230427c84fd01fe029a087ceb716dd03c605691e7014a09045c6804f012631540788b1d164a2ca42a890f3109a1c9426f8b070742207c17289cb12ae227c6368c2b20ee2c9c0fe810e81e302b48f380a5171a013c04990f3109a462463780f110fe05745bb81958d8a065442595390f9e0a341a4415d96de04ce2a88512821f3d1442584730ad903c662a8ea2815b013c361884d01e202b442540f1809e43cc8f3805798aa043a027c0a50126315402781210aa204440b3816d23ce090409d832105c6015c3a980912a3a43cc09981170866137c11a86af11ce23a41f683a31216249c6b6837b07660f3413c4057809e0032005c3a3107604ec171855102da049c005852b0b4215f418d404f814a024c62a804f0b92015c04880810cea08f4708916f0852130c8a881ad1a5e006c35284e925ae381202bc04f0b92015c05290f301e219d411e8015126e03d6214918302b903c602b804f21e6436c8f391891b5602945c6885718aa) (ReplayFast.packedGroup 6 0x2c0008292812f000c1d292351d420e6413282fb00ce11842708094811f0e941cc950f081a135c03ac46f0671008e26b83388007139429440018016000c0f7808f0046000405e85e88003007404780030002008c12080750d5e024c43c8b4b0412155c57f82e3177d023e01180030062000403a800b0482080c5c086af0e3e024ca0c808f0a9a155c5a789330cea02f41bb84971e3a266c66c408f803a002c35789571606089c38e4003804602442f48003004600c4000807500160074596809116f628c4357871f0482024c047854d101a155c2ae8b4f126619d40eb83771632125c78e89f30746266c48587790ef633cc45987e50ea21d5c1bf408f80160074596824117c601ac58c4003804602442f4800b004602445bd80310002090403a871f2832000c4e5949f0b9217445a78675192e075c1bb80f71632125c29d8b028007002c0488b7b1462107c3f180750d5e1c7c04988570aea263c615877b0ef227c4047949f25da17444408003169e279c4f489eb192e075c22783b5081e193407b8b1902a6032c058408f80162dec518809313920a1c40683090fd60ea43f2853e80eb002c5b98ed9001614945b940698ffa1d2c2a494ea809f177c2bb40238002008c027886d16ea01a4476899b1396527c58283d7097a3462034c86d041230ac42394a90611014607480379ed21fdc3fc8547006d013e1378023801600045758b7328322e24357887510e6008c028804f1336272ca4f8b03264612e48eb404f80162dcc518898f18563eb427e804e80a3002c3a98051123211445814051801628c44c78c2b1f5a3ccc6b684fd07521e3a011c00b171221d4a0c800115d64864011899b2825008e005802316f628c46158779009f078c3f5403f93a20e72011c00b16f62e245b98a3716050006005803100022da4570886d10f621e45b58b2316ca25d42778741161e00144e5881f073a17242e88ac7168a023c33a957a8003002c01f951d035e1edc0c586cb00621d04000886d15da013c58d91c323e6008c5a89223076e01442ee807515a5014600585df041221b451a818b083e06bc3f19117139627444c78c2b111a27c402886b520ee0e841dc80d500d22b4a028d117139630ac4c782090dc6211c1024023aa3a08242e89117139630ac5fd800b003a174488b89cb12aa30ac4c7886d163608240d787b703161b2c3718789108a211c3c580530ed20c24188855709960b9c174860102f2008a027c00b2a3a21b451a818b083e06bc3f18753000a272c88b839d0ba22b4c5a89223076e2c141a08297009e202435a8051090a12d48174051aa3a0824525891117b627c4485893f116628d400e88450f161e243a88c3b0bfa18041fc851b07e9013e00e8209149624445ed89f1121622cc00288ed07560b9437188e70f1612fc1239009043e240447a844f015e5282000c00b007e54740188aeb2832002c1b381af03162e2402280010ac20edc0278b1904aa01441ce8ad100eb104c04b40519396263c61589550016107c518820300a21faa027c00b0bbe0edc2b087b70d960b9402785dd15a2075420983411606021416b8075123230ac6b6830d0742031422486110b2d01d61db8561068202142ef87b71a823bd410e80f7078a0c6c0a084e901be09a43b6404f80160dd420f87e3146215d488b89cb13a2263c615888d13e23ccc02788090d6a01a45819459014101a60218ab700ea4022000c00b083e1d4c2ba8b4f0ba2445c4e589d11392263c615888d198e27c40348b19014e202c83b830d04aa002c0bf85d11012428435a8a310cb2250c7d3873f118224b406c83bd1d6a0b1c00040a78ba2445c4e48cc713a222344e5898f0dc6013c1408255049612ec72d406980162d3c2e891171392331c4e8888d139630ac20f87e314621bdc1728f33061a03140348485009e20240538ad10bda0754209902f0b3605042698e6f091d029e2e890a107fa3ad48b0829b04bd013e88b89cb131e1b8c27e804e80d300742e891171392331c63189d1111a19642ab875d1f4e42842d9853d135e217c7b587b2807f029c43c887b00d209040188ebf29a607c44e581030e82207c2e892290cea0edc01f41f1800a1ddc15140a7801603bc034824106ce4c2c00e800b012601ac58c82e50eba4aec5a7406980d221b40f84097a46a0352034c00b01de2dec0058b8915d6062c0d7803128320d9c005801d146215d43bc877b008a013c40f839d0b9217445688b4f2446075420983b7064e2c0c16b950305c62c64a2c8097014e24646a08ef5043e03dc18d81410c9a03141ea830d0752243c034404f801628c420f87e3139627444e48c2b111a013c58182e30a662732143c01d00160a1a151c09100d62c4a143c9cb03c6255a105c6590a39080e00581e385c62c0a0d5c04b002103560ea920d0681028ea73802a80a3007402884fd09fe13cc371913310121ad435991110c02236c0518492809f0074615898f0aea1e3c1f083d50d62242480489f10086103c3f580a711cd00de16b80108063002c01881ab001600c4716800b006207bc018803716ca002c43c8b68806f0c84005801d0062078c06a80930aa20904105878116de013c4e5949f040600da105c01d0016024c2a88b730d5e2c0c17188e71392527c1bc8203817a4c2a0f1c00b006203543e4930a81ab002c01881ae80a7)))) (q (q (q (ReplayFast.packedGroup 6 0x3ccc35f90a1029a18c423e858303e2033477a8d410956041c111842a829b36046ce847d0371031e00080c302fe1d0c3618079043a3bf41fe40c3890a10f43a181d5205e0e54848825709a63d0425881ed190502662428743205e134c189403d90da025c186803c80eb272ca59403d800207c43a1807502f21b0c01e94b308a612d43f189d1139225246318baf1dea350407b821d0636171c5d585e7092e1e44753817f040a06643a080430446145427a403d88a617241488b91007a0c6a03ac4b5090a40bc2ef901119d20c6c352948103a62aba02ec743067a2edc0d040238486008c0a6800100ea0032011c14d013200040118aed04862d045ba807516fa1adc396805d16a206342e6881f13a227245f28cc725ce314c3858667034e484202ec72d00ea2df451a80d516821f8c0ca829115a6064c0698043139627444e98c2b12922f9466b8fb925ce15940f0812d033a13d42158405093616ec207805c804705dc121802310da0362011c001029a01d404c802304c221b40638c61032501d636283a505fa103403a8c191ed2115c2c284950186033a011c14d0132000425a845304c2008c0ca829110da091c0bf92ed00861cb44e889d317ca335c6b1893d029d065625a81d521aa179c35285490a8e033c91a840d2095008e3628022829b02640a68b7515da2c6c5a087dd01aa00144e581938e56175c40f414d829a04742198129000a24641728117031f3be409d417790da062a0a6c09910da03640bc809701bf1cac2eb818e8133026412140c781b2032c1988353048d02662428001087a026406f814d086604a408e87dd022e049c00284a1128e266c3978d6302c60b8406386c5090a10f408d82b3154e11cc2cc86f31f82276c0bb84e6829b000406f8099029a035406c80cb012e1cac2e8818f903e05464e48baf08a207c20a6c00101be02644368b7515da042e5a88b1b0e5617440028c2881bf121421e858500c6004416b840d178242440ab844b088a0b7c91a869f0d2a122c28684db0575018e242843d099a13c42328062818f17b481783950b2a134c11c80de81530034041c33d13b63d02011c453074a020c1e192350652116c3de80228107114c041807305ae135a041c453074a01cc82e846b09ae08c420687bd1bc901d61d28c190ed61da4194830f04d611bc1e181aa80e70e9419c846108de0bec16d402189c2139403340018002008404880548043008400087390221008601082428063470c21f402180021f7408e81110062107c0d78073004201d405484330276011404181d5082602c416c82d31dde3a9c3a5408384120b8c09385570cb205b408d82b30086040488480c7031e1a247cf84030e7e020a058d1f303aa104c91a806707364bec49c40a9800201d409385570cb20474088812902da00c400289190276530477a811b01ee0414209814d008a0d2439f839b0c5218ac0338275075d01d60008031015210cc00685df076e10343db834500ea286c015819281531674000811d022204a40b682e5000a0eac47689190412292c488890b17b622cc3bb89f102760fec77a8d411c5202c4054821f0446054425584c5119223ec0858259008609dc12541939a061a9435081d3039a1524008923500ce09740d240218002044408b87dd02520474010813a829b0b9452589150535029e04487bb0e9501ce000800d0062000408e8073014e10cc0a681170f6e1b2c08881290ed60934525890b116642341fd813a829b000408886af0252047421980051336049c25288ed05ca21bc20f816d0412292c5da890b11660a4c2ac855b032a053425582211b150536094811d08660eac29e842b029a064a0caca4b121622cc10487890f16001447680a109920ebc481908d0f360b4481d40a7890a029a03ad1f305b20f040e740738bbe158424284b500ea1a942738bf10b81012e36580730e320cbc1e2927f081a012a00ec01d03290e9e00e88d080af007402b40f1803a03c2167c01d18e508fe00e82ce838700740e141dd803a0772030c01d047d002e00580608747002c27d40b9803a02e202fc01d00bd0c0e00e83028733002c49940078016001a1cbc01d22790e4e00e95f88437002c10d438f803a1d721c6c00b0ad50e2e00e85888713007478b4387803a3a120f2c01d03c90e1600583888707002c883437f8016140a1bec01d2b450dee005912686f3002ca144373803a38ca1b8c00b19b103be00580ee8183002c06043678016356a1aec00b1b050d6e005838486af00746f7435580160de21a1c00b06e50d0600e85a8866b002c1b841ef801607ba198c00b277d06be00581ae832700740c943278016504a188c00b1ba90c360059458860b00743844171801605c2173c01d21d10b1e00e84248573007487042b7803a4122151c01d1ea90a6e00e880e852700744734281803a255a132c00b1461095600e85fa848f002c5bd4205803a217a0f8c00b160504a6005812883c7002c596418b80162baa0bfc00b15a105e60058b3e8207002c5c040d980162dca06ac00b1711032e0058b4e816300741bd40af80162da204bc00b163101d62b08097074a1034235807481431e2c2544001801600045b480a110f22d92050c00b00022da429280a0814f10f41d280970706025204cc4850bbe013c25a86a50d4240bc0e9854713da12cc04c859a8143) (ReplayFast.packedGroup 6 0x943a182ff00f6103404389d7010613b40ab81bb246a15246a6841710da05e40bf855101131d0469f407b800200cc3a1802510da05e42eb8551012e0b94034817f00ea034c6368c2b190e160a034c677039a179c0f386a480671d0c17f86c304fd00963a182ff0d8609fc2ef85610e861b0c0e686770d4a17048f986ef036e37aa005c243004a045c3ee811d02da04a401983750046000400581270cb2155c03481210c4a12842e5870b0d0a25bc4b9847512aa2f9412a84cb0e5e108c0f2816301e21b140cc834e80d3008c012800b0066045c09380370236018e2ab8059911604ea01bc089008a02c2005c025022e1f7408e81290066008c00087e3006e0484312805902360a4406985e312c2259c4b58c11127e22344a488d5001a1b1453d8063005606640e6840901be1a9c005872f008604b407b81bd0296056c0b882b724ba019c32e84cb1a9a00f451f849708e20592031c93f0aa205b409486c500d23da428794f50ed2132c27181e10276497404f819b05c60c1202cc1210aa215a402c82bf0502058c3568a7b054a10240434059933624642b4813b17aa1cbc6f883eb02c6021c3628a7b054900de0008033004a01b401b800c804b009412140378bbe15847b4803729ea0abc7ea813501c500de3628f692385009601b802516a228d45ba872b0ba2207c0848b04807b077c0218225053e1c0a012c03715da03545ba803300461cac012840900da021c5a08ad30c4a425a012c03716ea000401180330e562bb406a803d168218942a881930bae34fc4e58ad318da30ac0ea82a501b622747ca857f160a483423a82e307420094184403d96ea1cac57685610bbe00f416f91f3019a0b645be80590d6e2b4c03192ed0d221a744e8904517ca1e4403d86fc806f05dc0118037018d02c60e68413025602c2044c5ed03aa104c02292350162483416c8315002100de20f8033004600dc0cc840900da021c436817f04ca03640bc92ed0e5615444e98d3f1456335c31384750112078206fc409039a152491a820c810f19dc0e685e70226435435281bd0a9206241d1406d8cee07342ef806d0d4a2e847774037883e00cc011800110da099406c872b006e05e42a881930bae272c4e889d318da2f9466b80db010e05fc515847503c2010c0a7819d0113071c085840f11c5021e1528327011201a201bc0d90e561674911839905be00f401b91f3048e0b6402c817f00c64bb434889d117ca358c03dc497026101a67b48011081a0b5c034406382ae113202cc1d529ee483422480110056295a01ec59d2446177c16f8d0307ca004420682d70d06061a01bc5df0d8a028c01b80cd1ed229ec35087f50e9500ce06f824300c6021c000803316ea03545768b1b000a272c395819325da207c5a08ad30b9217445a886770226171458284b313da06cc1d8403382ee018c0e6841f0332021c0118001007a0b94079886d04ca03640bc85510e5601640c985d705ce032c4e586ad0d6e19dc636824701b6042c0bf85e702261a942e2800b00f600cc259410b8326274c66b89cb1856034c5158999061611f414183b511c2071c0f040f3839a021c2ba886d01b2016406583990cee1a940f891f305b203cc51b83a1048e2f0c36285c500f612cc6d283b081e703cc228817f12422754976406380c6037e219811d0252001448c82e5022e063c3ee40cda3e61b147b490450a8e51cc00840638046018c31080cd01aa062c06c809705ca1cac02c80cb01be05e42a881930bae0b9c4e586b90d7631b4615857f0b0211f4799813c81bf00040118063019a03540c5824323e60b6404b80d901be04641d0810b03aa11240f8841d28961bac0d941198aea025c06a80f3021705fc0a892ec81e70b94132811f03e2114448c8c2b124a0e246b6830b1c5207fc0a981e92069037e8f982d925662004661868f096604c2066c26f00c600044368b751636473c002872b1232272c43d881f25da064c59785c90ba22b4c5a081d516a247cc0229071160a03dc5ea92eb02820fac2c88deb0de5018e011806304f2031c5ba810b01a9031e436809981b2032c02cc72b0ba2338402c4063848609e4011800101322dd406a8a351636473c00283ab0e5624644cd89cb103e4bb40c985c915a62d040798d030826158480884b309d200445829091018a018c14b81d916fa2f5435b852b0aca0fe423140998046000443680d9012e026404dc0df02f102662b085df2022164c0798d0313da122c2748063048e036451b81f080c73da43b682691f3500f6436809680470004011803d02521f7404c806302e9026601e80010046090c02e800c807b0004011803d0486018e04c80630136030c0e684d3081205a411a81bd02320bea061c7431d4e030c0e980c6813702643a186c303aa030c04d84950256033a04dc16909a6071419f82370135030e3a18ea70186031e3fb87f90a923a22061c4a7078602fe12b80be80c702646ee843d090a030c03192350b0a10340fc801081331d0c36184b508a633ec21b809902d2161427584a70f6e0ca204cc7430d860db41cf403d848600f406a8aed163600144e580c7007a000401180d515da2c6c00289cb013252cc5a040c7873a2b4a01ec1770046090c4368001007a032c02e8097018e05e41aa837905ca091c13294b3139627246368c2b06e63b745d78cc71e9e)) (q (ReplayFast.packedGroup 6 0xa5412d80b70a8e004426991a2816f411405b86a0810f000421e848501a6033404385990702036a043c00109161224375808681b70004242843d0de616644a5807f0a92136c83140d38002121421e81d307a603b40cb859905ee0572066c0011f9a4acc40986c907020dac2cc86e9181101e60008485087a1b1474b82e1063212dc03c402b8002496c033821305b20f9ca58915526f6123422f802b224a4ffc2c685c717863da2063c4e708c2058205dc0010036084417b881b284657c427340b98002019422986c508b651fc8f584d7003632b469284f0816300042b085df1f8a3f5403283d104260b641d882951036548c9ff81fb129600ac2c88d0303d61a92043c81b00fe4ffa03bc243000201dc04380d9012e035405780cb0d5e1c7c0f880a902fe0fa41bc80748153175461994c0810f000403b886d10f22dd451a8b5116362dac357871f160a00bc56983e9031a01d2017c2eb0baa040440f89cb13a227241408be5175e331c2ad855917b2352c15383f904520d4430586fd1d7a1e9c0174077810e01dc06c809702f2064c0f880d901aa27245d7845080ef021c4368b751682064c4368b1b160a2dd404381af13922ebc7f989d117ca25245b58b750d5e2d044e582c70e3e28d43f183f907ee08ac3bb91c700ed027e10081db0582283a045c001096a07541b285e707fe1a92044c32b0bd1021e000808701b2025c06a80af03e21144490824313aa0fa4a4f85dd02fd021e0009219048621ec436887900f60fa458d8ad3073a2c141758b7516d61abc51a89cb13a227241c48281111a2f945d7878b0abe0f5c4868bd50a42010c0d6407b8ac2177c2428593035e340c4f6804e806b0c04000c001006a07ba020c3c11cd500d601a80010252013401a807b008204a2025c04b04d607ca01ac07b088200d203dc001035d00d6000807b04ca062c06c8103035e080c049803501960d640f880838e4a174401b852d103d00d600081af00f6062c101810301b21c9433a80bd066a1adc19081f10106207c2e482b9177a089c2a68034810719d4049818b000227441438be50aa20dc40bc849721b901ee0008879035e024c1a1838500f62d2c2ab835915fe0b8c04180858082043a041c22700020e143968879169606bc48c899b139627dc40f85a3286201045bb407b80020d0c43c81af017a017c1908aff23120cd4396822702cd01e62308eec80bf102c11e400b8b0a0b840084001864200042a2800a800b1d0c00a40018002001200ac7bf0029000600587bf00021b0c3a1801592d215ec4314005802a002c12080910126001406582470406017c06c40758e5602e2002c00b00d6005400580050122024c8c4887b01820be402f8b1e804721ec1f14015801619d4642800b0482005404882470126036435b802302f215441438192802b002c33a8c850016075c002824101260054011829110f62c74583906f157d008e282800a802b002c0eb80050cea179caa2823d002a03d2002c00b0a8a008c00582410002001406580750922036203ac09304060244123805f8d6e00de395838e800b002c00085a50046002c12080050126024401b8a2116da2d1c59b8afb0b9a189417194b30e82272c173877f00bd00de049802d006e048c396881f139627444e489d3113e2f9466382e905c6281457a8057821a2bca01bc09100650016011800b0482024404987e300660014159803714422d1c57d8ac905c604041ce874100860e3c4e489d30d7e1af45d78cc719ae0a9c052812d110e0f6a01bc2b30d6e1cb440f89cb13a22724446894917ca331c01b855718a6227c6c382e30cb62aec01ec4a1007900de159872d103e274c66b89fd13922ebc4e88be513962bd4561856505c64e44113851313b2010c78c83fd0abe067c0ff88b4800b0004011800b048200dc8c4805716220da40028db480af17b42778abd0826091465281d5006e024401980930d6e1cb408a8449074244c4033828d12e221a471c868f05861654848821d018a0764185891112162f945d782930e02072c2ab855f0aba148450a8af516160af4208403396da28945a48afd0e5e1744012c109103d008e0d8800b80ea03545768023004a00cc0168b0505c62d043ee8b510b9a0a3c3128a3500ae0dd4000800b01062df43a094b305ce272c35f877f01fd01d601180250066002c0008083001a00b443682650316032c1aa817903e2091c17186590e8252cc17389cb13a2272435e86bf18da30ac4aa8baf198e036c0458e9f0026428419681b9095610ac155822308020a7412782ac80af015c121406990da01a202bc0010016017401180250066015c06a87dd15da2d0458d800500e9015e8c4802d00ae04a40b6811d08660484093813b02c60eac1fd86250b9619641289003051e259448782a3113a0c5a02bc02d024621b4132818b012e032c0bc81f1048e015ca594033848600040058025006602143a18f41198201e2019c001001600942b98001001600940118033056601ec3ee811b0866049c144813a80f74624159806910da2bb45698b1b01760e72034c0d5061a21b4065817f1a1e07c2019cea70e861b0c38880330a6a1402019c5ed03aa46f44a98f410a8e0db46f540258486000400580a90002008c0058025006601a403d80d515da2d04312855101122b4a03dc177000200cc33b81cd010a) (ReplayFast.packedGroup 6 0x400d800f0e861b0c04d86f1014a21b45a094b30bae272c6368023017b154405e40238e861b0c376937b004502f6422915c814b1d0c36180a4807300043a186c322a237d433240238e861b0c37680330072134c0e680231a9a019a04dc0010036003c3a180330d863774022925b00ce03b417b8087103e21b44e48baf198e026c052c3911eae08ba04dc001010a377492d87430066019c07682f701ca2c6c58283e923e60abc0e982eb15a616645a881970cbe12242ab8e2702b2087424b8154810f00042e48149051502160008ddd24b61d0c019806701da0bdc04340838e8600cc19e8f7b05b9003e00785e880f300041b2829903aa0b5c16c8257088e00440db84d3027e071407390b6801f006c01e800f0122090a007c01b001e00f6a8e81ae801f003c048803d00f2048c3a0881f139631b4024c86d1682128c0248b5080f300040078091083e00f443683e916362d445828ad305660e742ab82eb0202010c4e489d3175e331c66b82a7108631d40bd400f801e024401e886d1682128c2a894b30c4a175c6be400f8036000400780790c8a496a03cc0010f6e177c00791f305b241149b9868f016612b41bb400f800215843db86cb0bbe0edc80885931fe21db40fa8719078a40a403f8507001e09a201ec03d00ef024c0d7403d80021464000803d003600dc0918741103e272c63687b701261b2c3b4876b061e116c543881b24b60c8c062886d09463c2201bc7b700021b2c01b876b061e2a1c40d93ff01da098c03f403d8002006c22987b70d960c3c5044037887a1b2c03284e5036900ce00086c32855008e06784d30429006e01b803d0066032c00d8023012e05fc2ea80930aae040c06c872503e204041758075903e272c4e48075050100ce01b803d02fe008c04b801b03de177408180d90e4a024c05e8247006602f433a85df192e15841bb80f703ee125c0df83711342335c7d740338066015e17581f0807b008c01b80d9012e006c0f7810304ca024c02b81f1007a032a01bc023006e074203acbaf198e106201bc879006d015e0ea86750bce4354ae99204806f006c011803701262dbc58a8b3b15fe15440c982eb010a272a01bc023006e074201ec2eb010500de011801b068621e4396802f159a177440f89c9175e00bc5b78b1515fe2b3417582270ae2352c63b8b4a805f0fa400040238036024c048802301b2025c12386b7005e078c396803702fe00f41ae8367123a2f9404d403d8086177439686b704ca05e41ce89cb13a22724636888d129201dc0e140378046036401781e30036024412386b7012e024c0f883930aa2155c0bc80e3019500ce0bc881f0aa2364a017c02301b2006c04b872d03e20bac019817f0122091c35b82650fc6215c01781b1019500ce0008091048e024c1f481b106aa04cc0bc4023807a008c39680c08047008c019801b012200f43f1809301820acc40f89c9198e27445f2894910f60acc5938b1f157e4b9c2508c271086077a019c001004600f4078801b0cea00cc2b085df06ee3f14aa281451fa900ce00d803d0046024404980e101820a4440f89d319ae27f44e58c6d13920be443d86b7163a0e0c55f85510b0201e42bf4023807a006c04880570066030408f801b01261adc06f8023103e27444e48be5175e331ca4785570942309c6a2803700ea4844154865b05e61f5a02bc03d0036024407180e10182006c04980a5103e27245d795a1171e1adc2a88057052502962eb8b8e80af0bac07d403d8e8203c420f801b0122024c01e8a2116222db402b8ac915f60bac2ee839d0086272c4e489d3175e331c66b80f3166e02c45a38f67014a040442183f70cae05ea079cc6d0aa20c0c3bf81c080af00041b281d5234246bc8fa403d883e006c04887e30126215c02b80f3056600cc40f86b713a227244e980df111a25245f28baf198e335c4fe856501ea00f4017939108220fe41138043114900f601e8af481eb2aec1a08ac281e706c400d407988ea03440ee88f080af000400d809107d206c40918033103e1adc4e589d11392274c6368be500f2015a078c525003500f6421803c81c700042f68675258a0ddcaa289ec81bf2bbc58580db8aae01d204dc5610cea177c64b8377013616dc0db8f8c81a73a7c11f4057998e006c0488093036200b401982931b2a034c17582f300ad034e03a8aee813719d42ef8d771b3616fa00dc01b048501de16682850495009600086c5061e1da440d881708ae4dec656401b835e006c06a809701b2026c000801b00ee009406c80b107d2032c0bf81f1016f155c4454025835e006c06a809701b201dc04d800101b2035421e81f1146e091c74b8086803706bc00d886d163628d45ba80770e5a02dc5a08625160a0094582822705d62d042a880450326175c4e589c918da0a045d7857f0d5a352c23986f301ee07f406683fd15a502de000886d00ee28d45ba8b0501622d441f48ad302120e7200dc1af10da2c6c51a8b7500ee1cb4582801b168202dc012cb510b9a009205bc22705d61cb43f18a35083e01140c985d713a22724446894917ca2ebc5ea8d4b07ee0fe407b80cd15a602dc1fe40cd800207541b285e7028d02de0c280f9008609f412f835f0a42145c263401b8162006a03cc2b51421006e000848500f2034c043801b195a0844364881b091633d4604925b05b2))) (q (q (ReplayFast.packedGroup 6 0xc01e807303e2020c06585d519c2082a01ec091048600c406c80030122035400280af003605fc04181f100a2032c07087fb041500c62f48031007a013a018c525006103062048234806321b474d8005048602240d7886d009e006c04a86cb0f6e470c009800b29ea085c01882911682207c4e58c6d0bc6031404b402180420012001c003000902b6002801b08a612d427389cf20d60aec2e384af081a0044133810480971b2c044803b29ea012a010c561012a019405681070d9a05ac01040a18d961edc018d1c3024653d4206810f013200c2039c6cb0ac2041c08c404f809e17a402dc8790036001404881d10686102c06b805f15fe38e480a8b4b0f2210c2027c5e9035e0304071804f10da006c0c88b4116d628d45ba8ad300262d4431293f117da445c357848308f6034406489d11392081c4468be5198e2ed45038c27014210aa027c243000a016c22b808901ae013c03940e38486030400d8005006a21b45a08b6b15a6004c2a885db103e272c240918c818304cc1214003812a10f400183a50182038c543812a8267001400d886d16ea2b4c02883de81c3006c159405180da014206bc40704d6041203cc4e509c2035c03c806680430384010843d0a3d019604a843d102d006e00d806503dd00060a48000815b02b4000413185620002096c3ff000104ae22c800082470f24000411f8a320002059c0b30001047618c8000823329ac0004115885e0002087c3f1000104366d180008217133c000410987ce0002083c97900010416477800081ff0bdc00040fb8532000207cc381000103d6a67800081e73264000407f80fe0002078c81b000103b67e2800081d73e1400040e79f9a0002071cec7000103861f9800081bf534400040dd9d06000206bcfe10001033e92d80008183447400040b58de20002055ce97000102660768000812f0c8c000409585ea0002047c3c7000102261df800080f3084c000407186ca0002032c00500d60192034c71f1031002e067800105ea0e9402d800a80cb006c121400b88ae0254005845b026d018625a845c80b700041d2826d20ba1b4c1ec911c80370004002805b035e000403280d5000a006c1b294bb05ea0efc18f88dd01ba121c6f6806103aa111c906807908120a9404c4065835e000400d8365000a52ec17a83bf063e237406e8487018a23643a081d50a92483422381bb08121354152850d10da18845a88b410fb62fb2030c001003600141df82f506ca52ec18f88dd00ca0c7403882c88037001400d81af00020d941df80931932102c4778a8700de0c9422180e70392158a024c3070001006e02480790002001402d801b0093000400288d906ca0efc02d804901aa02bc0bc804500c208ec0ea8299241a111c20482a50196022402b40498002001402d88d906ca0efc022874100c2207c4e58c6d03aa0a64906844708120a94024805680c3000400288d9077e048c0ea80cd241a044c15240358002114c1df82f5011d00160028613000a3aec0028079000a00d443c80b4806b075400280d7281e175c04b80930c4a15441b780c1023e0cec04881b109221d041a68a0515ea2bf457d86b7094201a42f1857f018a11d44ce80f700c2422417980ab05e2089424983db0069035e04d80c1800a01e400280c1016a1e0416a40c1812e0014048821a816b0d3457f40a98ac20fba04bc0050fb621b403c4089939627246368cc70b3e0302041c36302fd01e61a681f0806b00d463689550502360415b82f305e2035a034c96118da02ac149405780020fa416b82d9009e033c03c956f0389013e266856e807312542a481c509a6022200dc86d0fb5004e1b18ad2801f114c2ef8485009e340c4f68592800b006c00280970026024c01c80cb00d207bc20f85d103e20bac007817f00860e7408089c913a62ebc6638cd7054e11a4421817a801f00043e485d100ae07c417581030e76091c049855704ca0d940ea809b02f2207c1c789c90d7e1af45d78cc708d23a7c04181050956003a041c33320860fac32a91cb0169015e049855701de0d6c40f89cb00ae0a02034c013000a00e4065801b012e12440488093015e03bc39a8057071d00e600d8013007211040f7403980264aec00d40138002001404b8265003606bc12180d50072032c2e880df0106091c3a081f1061a0bac05480690cb20fa40bc881f071e272435f86bd18c62ebc66383a7040a004c74f82ab116902a61758741008a1d0c01980cb0ba2099404280cf06f2207c05489cb139205fc492837306062ebc66380791dea42841d0810709b9037e00080350196174413280af0e6a207c4e589c918da2ebc0f882eb01523bd40bf810507d205e41bc837b050236742c1873f03023c3a060c00107d207540bc813f018a0dfa01cc001000a035412181af012e006c0f8830d01821d0c37880388183008c17587e301aa09940578735103e272c4e889c918da25246318baf1a823bd407b80c1008a088c066817f21ee03e402180df02f20dec2a884d10502283c2d9895a81bf167491185df0b82170c32a8497040a131c28b84f4818302bc2ce84b508a60c6c2e383990bce125c0bc817f06f6068a011c0010bae17740bc83e902fd003e1a3842b0f060b2c11182531171001600d800f0d86008c121800503a1008e00d8023088206ba04dc00106ca17b407540238e82) (ReplayFast.packedGroup 6 0x4842a88625022e044439186af0fc604ec011811b0522006c70a8fe90f120bbc00f89668047022405180d700e243542a381ba8043000c08b8017003200bc08d802100c6049a010c00300a2003200cc003000e005c08b81110fba0064090862500421f6409340218006005c00c81210aa210cc08b81110d5e1f7409d821907f6089c140838712320d2c8d3811b01ee0114066401f9292027a00dc00302420a441be4019800600bc08d8433022e044435787dd027608641fd8723044e276448e888d17ca24343c880e91042083a00bc0030016000c00b8121022e044435787dd086604ec10c8723044e0064093854f0502266c6c540198006045c00680030222022c08d822d05221fa200bc003002e002e005800c802f000c00782190276049c017811b022e395c0884013800605b2003c12900071d04001400581320062001c021000611040034003803e07bc00b801f0206006c0bf801302f2176c06c8005000e000c04480f3004657c440f81f101fe27445f28bbd048e1b1401d80270f2210c4065401f802e001c0488029003e032a014c01b002e05fc00981790bb6001c041881f1392331c0f882470126154406c826501a5007e00281d7000d004e00f801303dd007e00b8005000e013c009801701b207c400d81e3084e05fa009c01701b2006c0bf8005000e000c2058013020a020c037801f048e0e3435b81f1121a2f944e8881f0baa14140654027a2a203d200bc017004307bc002806b000d005e00280070126000c00d808901e6102c0828013002e008caf880ff01ba0084712805f005a0644434881f0caa27444e48be5198e361c0b9402180b6001a00bc003000a001c2058105002601bc079808901262f742248183002e05bc072807f01ba47cc74c8066803f102c07980890d8a048c60181a923b1004e00280070816041407980890006006c04a8091002657c407f809701ba389403e845510d1004e0038091000a102c08280f30126000c00981830352005c0b7810b003e09c403f80dc8027022404a8449241a0b64724807d012e026467a4007835e006c009817f000e05e42ed8083103e272466380030042090c3a1801b03e205fc06a8005012a00c410580cb016a36da010c1af0486006c009817f000e05e42ed8083103e27445f2888d03e2036406a800501120c9c11380d7030a0b143a580a7013a3da2003c2430006001c01081ae800f090c00980d9003605fc0018005035e02c40f880cb016e001a009c003003621b412181af0026009c5a08081103e272c636802916ea1b0c3a180bd0063006c00280950182030a014c86d0036000c0028243002606bc0138081103e272c6368b4101122b4c04a80290bc603145828097044e07f41fe402990da006c00180050486004c0d780270102207c4e98cd713922ebc4e88be5111a2b4c51a887b10f2002c5be8b050d6e4b9c113890d28621e9c02183fd041e126c7fa827d120a097c014819f13b1009e00d8ad300422dd405883de8047006c75d4021800a15cc044874300663774033809901fe02546db401d8d860cf43a187b703ea350c02487690e2e39cc5cd852e803303e407340118ac2177c07680a8800f10f4032811501f201e42cc40038062000c0038011020607bc05787730036001407995f10816022404a82471c7a01040874011800a01ac003c0070485002e005808f0021001e0188021062200c40108247003a006c0bf800302f2176c05780070aa2020c88b838b1396274463689490ef21dec0f88031000605e42a887e3003605fc2ed80af04ca0bb417780190c4e009c1da8a12800f1f8c01880ef048e006c0bf800302f2176c0578265000a025406081f10106207c4e589d113a6263c63682c71292335c3bc877b004602b41bd80070c42010c1e582010afe16d44ac402398da006c0bf81790bb60994065837906060064318817d01a228ba010c1af003a1b2c00280d7011200c406a801b02fe000c0bc85db015e1edc00894f5010607c411791171392331c10580cb01d61c6200ec03101b206bc00e80d5000605e400d8083032627445f28326803b001401880af0d5e022406a800302f2006c0bf8265002215440f880830326272c4e889c905020b1c5f28baf05da538c113890d19de216c19b80fd1059004604a83a50272002a001c03100060044081887f03c500460088441003900460088005006202bc00d80d90d5e007402f81f10106036c065401d800606ba008c077000700140358243003a000c018801b02fe00144ba80d5010607c41ce80231392274c6638cd70022082c06540118086001404485610bbe01b41db8011241a06fc097827301ee03142e0907b2021007608f801b006205fc00180210196175421e8005015e022404181f1222e04044e98cd7090a1614021812f037e02fa001c0310006091c00d817f000a036401e801d03c60d8412181f1007e013e0eb80ca807f00c4057801b02fe09942ab85d50202527c03a89d113920bb428482ef17ca331c4218068803b00f401880d9000603bc12380af003605fc132803f036207c404180cb0aae17540808227003a10c488b908905da0bbc3d489c90c16331c421403f8062000c00d817f01aa0c9c5f2803e807b00c4001809301aa0cc406c80af003605fc03d80cb0baa020c88b814303e1000e00d803102fe001404a809101aa)) (q (ReplayFast.packedGroup 5 0x19647f4868512c2125c49f825509961db40fa87188003001c0018013108e001400480550f6e08b404887dd02221e243c5813b0242002c3128551009610cc10c800105223fa41ab89610d661ad445987511c510006001805500121edc02582190866011404887dd0d9604ec0058005019a0004089821d065e519c68d400b8126090c001800701261f7408880050012002c093800f02360a4411680530006004c0038005024204ec1a5804308361ce42a787e3086608641fd94c1072e247439f894912b21e24507400f800e002c002804500ae03ec01c80ce8017000c006800908a61b2c3db876908c203c440b40058012002c3618743002a090c0018009001637743a1803300ce001404280cf008a03fc04380e5014a04ec3ee809b002247cc0e9811b024e16640cb82890912057c219400b8006151412180070006002c08880090eee02840b1400b8486000c21987dd001e046c09d8017024e0acc144800a802f002400785610bbe041c05986cd0119003e0018545005e090a005c003001200dc02a4009800615141218003001a0024044800b012a005c06b800f00323da43dd81cd046e32fc0dd86a900e2049200cc0d70d8a022404a87692386048c3a5840d087210d42a384d90261003e00b80090466037c8a8810c8013090c00180090fba003c0938659001604842a88433022e00642e5872f09422a4c113813a8033001c00186590c4a15443d787b10b96092439784a112de25cc342895517ca11d415b81e5008d003e0038003002e002400581210c4a154421987dd022e006409d8219008a0fec113872f0002046c148804306962764453891911d6456c16740018006001c09086250aa207542f38001001e195435290d50a920e8a00cc0030026001c004800b024218942a884330fba045c09d8219008a0fec1138859001e046c1a589d9070e246448d86bb04f631b41d681c0801f001c00983fb00e2075406680f70226469c152891912360b5c140844d074209ea005c2430006005c00481170016049c2ab80030136016408d400b8162005a004c0030016090c001800d0006005c2198009024e1f7408b800f00321e447b484d31f2604ec10c872f09421fbc1fd82a1038a0cec0964019801e009400b400f802e1b1421e80ab023a1224230810923d5002612180030032000c08b80170fba1cbc022800f086604ec10c822707f6006c0b180091be2386c4d1834b1242046c8d380f70199006e25a8453011602e4067802b094e02ec0638060803300d400640178486000c3ee8117002e008400c8003000e049c32c81210c4a1cf408840198006005c0108019001a000c0038013045a) (q (ReplayFast.packedGroup 1 0x600480010922090c001800d0002002400e805c8003000c2a28243000e000c0028121001618942a8800900aa024436587b70fba08b400081270b96) (ReplayFast.packedGroup 0 0x40f78001000e000c0268a63035e))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2463063 : (runProg 6 (evenMask 217) (s2463063,get4 s2463063 0) p2463063).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H4_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1.H2 := by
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
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z534 := (m.upC 11 0 [10, 15, 43] (by decide))
  have Z537 := (m.upC 11 0 [10, 27, 43] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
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
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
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
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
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
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z959 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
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
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1164 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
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
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1444 := (m.upC 28 0 [30, 12, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1591 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1597 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1607 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1630 := (m.upC 31 1 [27, 23, 15] (by decide))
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
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1725 := (m.upC 33 1 [32, 37, 49] (by decide))
  have Z1727 := (m.upC 33 1 [32, 41, 49] (by decide))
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
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1808 := (m.upC 35 0 [34, 43, 3] (by decide))
  have Z1814 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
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
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2179 := (m.upC 42 0 [43, 34, 10] (by decide))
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
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2516 := (m.upC 48 1 [49, 50, 56] (by decide))
  have Z2519 := (m.upC 48 1 [49, 52, 56] (by decide))
  have Z2522 := (m.upC 48 1 [49, 56, 32] (by decide))
  have Z2523 := (m.upC 48 1 [49, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2570 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2571 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2577 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [50, 49, 55] (by decide))
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2684 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2861 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2867 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2874 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2895 := (m.upC 55 1 [54, 39, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3071 := (m.upC 59 0 [63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3160 := (m.upC 61 0 [60, 63, 53] (by decide))
  have Z3172 := (m.upC 61 0 [63, 53, 45] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3219 := (m.upC 62 0 [63, 54, 46] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3221 := (m.upC 62 0 [63, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3288 := (m.lowC 63 0 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3887 := (m.bitC 63 0 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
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
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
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
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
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
  intro h20 h36 h54 h58 h59 h64 h84 h91 h100 h112 h122 h123 h125
  have u20 := posOk (f:=f) (i:=20) ((cell (p:=z) (x:=19) (s:=0) (by decide) (by decide)).mpr h20)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u54 := posOk (f:=f) (i:=54) ((cell (p:=z) (x:=53) (s:=0) (by decide) (by decide)).mpr h54)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u48 := (R u112 Z2435 112)
  have u118 := (R u54 Z2753 54)
  have u57 := Z2912
  have u121 := Z2913
  have u128 := (R u64 Z3264 64)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2463063 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),(R (R Z2911 u118 118) u128 128),(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u20 Z849 20),Z3907,(R u20 Z849 20),(R u20 Z849 20)⟩,Z1552,Z2301⟩,⟨⟨(R u71 Z309 71),(R u64 (R Z3288 u48 48) 64),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u54 (R u6 Z1073 6) 54),Z3983,(R u54 (R u6 Z1073 6) 54),(R u54 (R u6 Z1073 6) 54)⟩,(R u36 Z1707 36),Z2421⟩,⟨⟨Z484,Z3545,Z484,Z484⟩,⟨Z1269,(R Z4074 u91 91),Z1269,Z1269⟩,(R u70 Z1935 70),(R Z2618 u59 59)⟩,⟨⟨(R u6 Z651 6),Z3749,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨Z1454,Z4163,Z1454,Z1454⟩,(R Z2140 u58 58),(R u54 Z2764 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3098,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u20 Z902 20),Z3927,(R u20 Z902 20),(R u20 Z902 20)⟩,Z1589,Z2329⟩,⟨⟨(R u1 Z370 1),Z3339,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u7 Z1122 7),Z4003,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u36 Z1754 36),(R (R u112 Z2482 112) u128 128)⟩,⟨⟨Z529,Z3579,Z529,Z529⟩,⟨(R Z1319 u122 122),Z4093,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u7 Z1977 7),(R u36 Z2650 36)⟩,⟨⟨(R u7 Z697 7),Z3791,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,Z2177,Z2814⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3158,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R u20 Z965 20),Z3943,(R u20 Z965 20),(R u20 Z965 20)⟩,Z1630,Z2363⟩,⟨⟨(R u65 Z412 65),Z3412,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u36 Z1820 36),Z2511⟩,⟨⟨Z575,Z3629,Z575,Z575⟩,⟨Z1378,Z4122,Z1378,Z1378⟩,(R u36 Z2023 36),(R u36 (R u20 Z2667 20) 36)⟩,⟨⟨Z745,Z3839,Z745,Z745⟩,Z1509,(R Z2219 u123 123),Z2838⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3257,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z1035,Z3965,Z1035,Z1035⟩,(R u65 Z1673 65),Z2399⟩,⟨⟨Z453,Z3470,Z453,Z453⟩,⟨Z1216,Z4056,Z1216,Z1216⟩,Z1889,(R u54 Z2560 54)⟩,⟨⟨Z613,Z3707,Z613,Z613⟩,⟨Z1394,Z4147,Z1394,Z1394⟩,(R u121 Z2093 121),Z2726⟩,⟨⟨(R u1 Z802 1),Z3882,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1529,Z2252,Z2858⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u57 Z2926 57),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨(R u20 Z860 20),Z3911,(R u20 Z860 20),(R u20 Z860 20)⟩,Z1563,Z2307⟩,⟨⟨(R u71 Z313 71),Z3320,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u70 Z1086 70),Z3987,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1727,Z2427⟩,⟨⟨Z495,Z3550,Z495,Z495⟩,⟨(R Z1291 u58 58),Z4079,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u70 Z1946 70),Z2626⟩,⟨⟨(R u70 Z668 70),Z3763,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨Z1459,Z4167,Z1459,Z1459⟩,Z2148,(R u54 Z2770 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z3102 u122 122) u123 123),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z913,Z3931,Z913,Z913⟩,(R u64 Z1597 64),Z2337⟩,⟨⟨(R u1 Z379 1),Z3375,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1783,(R (R u112 Z2486 112) u128 128)⟩,⟨⟨Z548,Z3595,Z548,Z548⟩,⟨Z1330,Z4098,Z1330,Z1330⟩,(R u71 Z1991 71),(R u20 Z2654 20)⟩,⟨⟨(R u71 Z714 71),Z3813,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2185,Z2819⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u54 Z3178 54),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u20 Z976 20),(R Z3949 u91 91),(R u20 Z976 20),(R u20 Z976 20)⟩,(R Z1637 u128 128),(R u112 Z2368 112)⟩,⟨⟨Z425,Z3424,Z425,Z425⟩,⟨(R u20 Z1168 20),Z4026,(R u20 Z1168 20),(R u20 Z1168 20)⟩,(R u36 Z1825 36),(R u121 Z2523 121)⟩,⟨⟨Z579,Z3656,Z579,Z579⟩,⟨Z1382,Z4127,Z1382,Z1382⟩,(R u112 Z2051 112),Z2684⟩,⟨⟨Z771,Z3858,Z771,Z771⟩,Z1513,Z2223,Z2843⟩⟩,⟨⟨⟨(R u7 Z285 7),(R (R Z3262 u123 123) u128 128),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z1043,Z3969,Z1043,Z1043⟩,(R u65 Z1681 65),(R Z2407 u48 48)⟩,⟨⟨Z460,Z3479,Z460,Z460⟩,⟨(R u57 Z1226 57),Z4060,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R Z1900 u69 69),Z2577⟩,⟨⟨Z622,Z3713,Z622,Z622⟩,⟨Z1417,Z4151,Z1417,Z1417⟩,(R u121 Z2102 121),(R (R Z2747 u118 118) u125 125)⟩,⟨⟨(R u1 Z811 1),Z3888,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1533,Z2259,(R u54 Z2863 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R u121 Z2942 121),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z880,Z3917,Z880,Z880⟩,Z1575,Z2315⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3324,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u70 Z1097 70),Z3993,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1743 u100 100),(R u112 Z2465 112)⟩,⟨⟨Z504,Z3568,Z504,Z504⟩,⟨(R Z1295 u58 58),Z4084,(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u7 Z1962 7),(R Z2641 u123 123)⟩,⟨⟨(R u70 Z676 70),Z3778,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1466,Z2161,Z2806⟩⟩,⟨⟨⟨Z88,(R u57 Z3111 57),Z88,Z88⟩,⟨(R Z947 u84 84),Z3935,(R Z947 u84 84),(R Z947 u84 84)⟩,Z1614,(R Z2353 u48 48)⟩,⟨⟨Z391,Z3382,Z391,Z391⟩,⟨(R u71 Z1142 71),Z4011,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1794 u100 100),(R u57 Z2493 57)⟩,⟨⟨Z553,Z3606,Z553,Z553⟩,⟨(R Z1344 u59 59),Z4113,(R Z1344 u59 59),(R Z1344 u59 59)⟩,(R u71 Z1999 71),Z2658⟩,⟨⟨(R u71 Z723 71),Z3821,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1492,(R Z2194 u59 59),Z2824⟩⟩,⟨⟨⟨(R u6 Z262 6),(R (R (R Z3208 u118 118) u125 125) u128 128),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z1013,Z3953,Z1013,Z1013⟩,(R u1 Z1644 1),Z2374⟩,⟨⟨Z434,Z3436,Z434,Z434⟩,⟨Z1187,Z4030,Z1187,Z1187⟩,Z1869,(R u121 Z2531 121)⟩,⟨⟨Z596,Z3665,Z596,Z596⟩,⟨(R u20 Z1386 20),Z4131,(R u20 Z1386 20),(R u20 Z1386 20)⟩,(R u57 Z2070 57),(R (R Z2699 u84 84) u100 100)⟩,⟨⟨(R u112 Z778 112),Z3862,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1518,(R u36 Z2231 36),Z2847⟩⟩,⟨⟨⟨(R u7 Z293 7),(R u64 Z3268 64),(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R Z1053 u69 69),Z3973,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1687,(R u112 Z2412 112)⟩,⟨⟨Z469,Z3514,Z469,Z469⟩,⟨(R u57 Z1234 57),(R Z4064 u91 91),(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u6 Z1909 6),(R Z2591 u122 122)⟩,⟨⟨(R Z631 u69 69),Z3719,(R Z631 u69 69),(R Z631 u69 69)⟩,⟨(R (R Z1425 u84 84) u91 91),Z4155,(R (R Z1425 u84 84) u91 91),(R (R Z1425 u84 84) u91 91)⟩,(R u121 Z2109 121),(R Z2752 u125 125)⟩,⟨⟨(R u65 Z826 65),Z3897,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1539,(R u112 Z2268 112),Z2892⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3052,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z895 u84 84),Z3921,(R Z895 u84 84),(R Z895 u84 84)⟩,(R Z1583 u91 91),(R Z2325 u125 125)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3331,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u7 Z1113 7),Z3997,(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u36 Z1748 36),(R u112 Z2472 112)⟩,⟨⟨(R Z524 u91 91),Z3574,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨Z1307,Z4088,Z1307,Z1307⟩,(R u7 Z1971 7),(R Z2646 u123 123)⟩,⟨⟨Z686,Z3784,Z686,Z686⟩,(R Z1477 u125 125),(R Z2168 u122 122),Z2810⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 Z3118 57),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R u20 Z954 20),Z3939,(R u20 Z954 20),(R u20 Z954 20)⟩,Z1621,(R u112 Z2359 112)⟩,⟨⟨(R u65 Z403 65),Z3388,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨(R u71 Z1150 71),Z4016,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u36 Z1801 36),(R u57 Z2502 57)⟩,⟨⟨Z565,Z3615,Z565,Z565⟩,⟨(R Z1348 u59 59),Z4118,(R Z1348 u59 59),(R Z1348 u59 59)⟩,(R u71 Z2004 71),(R u36 (R u20 Z2663 20) 36)⟩,⟨⟨(R u71 Z730 71),Z3830,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1499,Z2205,Z2834⟩⟩,⟨⟨⟨(R u70 Z273 70),(R u64 Z3219 64),(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z1027 u5 5),Z3959,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R u1 Z1658 1),Z2394⟩,⟨⟨Z443,Z3443,Z443,Z443⟩,⟨Z1204,Z4050,Z1204,Z1204⟩,Z1881,(R u54 Z2548 54)⟩,⟨⟨Z607,Z3689,Z607,Z607⟩,⟨(R u20 Z1390 20),Z4136,(R u20 Z1390 20),(R u20 Z1390 20)⟩,(R u57 Z2078 57),(R u54 Z2706 54)⟩,⟨⟨Z792,Z3868,Z792,Z792⟩,Z1523,(R u36 Z2238 36),Z2854⟩⟩,⟨⟨⟨(R u71 Z301 71),(R u64 Z3275 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨(R u6 Z1063 6),Z3977,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1698,(R u112 Z2416 112)⟩,⟨⟨Z477,Z3521,Z477,Z477⟩,⟨(R u121 Z1252 121),(R Z4070 u91 91),(R u121 Z1252 121),(R u121 Z1252 121)⟩,(R u54 (R u6 Z1921 6) 54),Z2607⟩,⟨⟨(R u6 Z638 6),Z3733,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨Z1449,Z4159,Z1449,Z1449⟩,Z2121,(R u54 Z2759 54)⟩,⟨⟨(R u65 Z835 65),Z3901,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1546,Z2289,(R (R Z2907 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),(R u57 Z2923 57),(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z854,Z3908,Z854,Z854⟩,Z1553,Z2303⟩,⟨⟨(R u71 Z310 71),Z3317,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u6 Z1074 6),Z3984,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1710,Z2422⟩,⟨⟨Z486,Z3546,Z486,Z486⟩,⟨Z1272,(R Z4075 u91 91),Z1272,Z1272⟩,(R u70 Z1938 70),(R Z2619 u59 59)⟩,⟨⟨(R u70 Z661 70),Z3754,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨Z1455,Z4164,Z1455,Z1455⟩,(R Z2141 u58 58),(R u54 Z2765 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u20 Z903 20),Z3928,(R u20 Z903 20),(R u20 Z903 20)⟩,Z1590,Z2334⟩,⟨⟨(R u1 Z373 1),Z3341,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u7 Z1124 7),Z4004,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1760,(R u112 Z2483 112)⟩,⟨⟨Z533,Z3589,Z533,Z533⟩,⟨(R Z1320 u122 122),Z4095,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u7 Z1978 7),(R u20 Z2651 20)⟩,⟨⟨(R u7 Z701 7),Z3792,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1482,Z2179,Z2815⟩⟩,⟨⟨⟨(R u36 (R u20 Z161 20) 36),(R u64 (R u54 Z3160 54) 64),(R u36 (R u20 Z161 20) 36),(R u36 (R u20 Z161 20) 36)⟩,⟨(R u20 Z972 20),Z3944,(R u20 Z972 20),(R u20 Z972 20)⟩,Z1634,Z2365⟩,⟨⟨Z417,Z3415,Z417,Z417⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,(R u36 Z1822 36),(R u121 Z2516 121)⟩,⟨⟨Z576,Z3645,Z576,Z576⟩,⟨Z1379,Z4123,Z1379,Z1379⟩,(R Z2035 u48 48),Z2674⟩,⟨⟨Z751,Z3840,Z751,Z751⟩,Z1510,(R Z2220 u123 123),Z2839⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z1037,Z3966,Z1037,Z1037⟩,(R u65 Z1675 65),Z2401⟩,⟨⟨Z454,Z3471,Z454,Z454⟩,⟨(R u57 Z1220 57),Z4057,(R u57 Z1220 57),(R u57 Z1220 57)⟩,Z1890,(R Z2565 u58 58)⟩,⟨⟨Z616,Z3708,Z616,Z616⟩,⟨(R u20 Z1395 20),Z4148,(R u20 Z1395 20),(R u20 Z1395 20)⟩,(R u121 Z2096 121),Z2739⟩,⟨⟨(R u1 Z804 1),Z3883,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1530,Z2253,Z2859⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u57 Z2927 57),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z863,Z3912,Z863,Z863⟩,Z1564,Z2309⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3321,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u70 Z1089 70),Z3988,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1736,Z2434⟩,⟨⟨Z496,Z3563,Z496,Z496⟩,⟨(R Z1292 u58 58),Z4080,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u70 Z1949 70),Z2627⟩,⟨⟨(R u70 Z670 70),Z3774,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1460,Z2154,(R u54 Z2771 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z3104 u122 122) u128 128),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z916,Z3932,Z916,Z916⟩,Z1601,Z2339⟩,⟨⟨(R u1 Z382 1),Z3376,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1784,(R (R u112 Z2487 112) u128 128)⟩,⟨⟨Z550,Z3596,Z550,Z550⟩,⟨Z1334,Z4099,Z1334,Z1334⟩,(R u71 Z1993 71),(R u36 Z2655 36)⟩,⟨⟨(R u71 Z717 71),Z3816,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1488,Z2188,Z2820⟩⟩,⟨⟨⟨(R u6 Z257 6),(R (R (R (R Z3205 u118 118) u122 122) u125 125) u128 128),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R u20 Z977 20),(R Z3950 u91 91),(R u20 Z977 20),(R u20 Z977 20)⟩,(R Z1638 u128 128),(R u112 Z2369 112)⟩,⟨⟨Z427,Z3427,Z427,Z427⟩,⟨(R u20 Z1170 20),Z4027,(R u20 Z1170 20),(R u20 Z1170 20)⟩,Z1852,(R u121 Z2525 121)⟩,⟨⟨Z580,Z3658,Z580,Z580⟩,⟨(R u20 Z1383 20),Z4128,(R u20 Z1383 20),(R u20 Z1383 20)⟩,(R Z2060 u100 100),(R (R Z2696 u84 84) u100 100)⟩,⟨⟨(R u112 Z772 112),Z3859,(R u112 Z772 112),(R u112 Z772 112)⟩,Z1514,(R u36 Z2225 36),Z2844⟩⟩,⟨⟨⟨(R u7 Z286 7),(R (R Z3263 u123 123) u125 125),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z1045,Z3970,Z1045,Z1045⟩,(R u65 Z1682 65),(R u112 Z2409 112)⟩,⟨⟨Z463,Z3508,Z463,Z463⟩,⟨(R u57 Z1229 57),Z4061,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R Z1901 u69 69),Z2583⟩,⟨⟨Z625,Z3715,Z625,Z625⟩,⟨Z1420,Z4152,Z1420,Z1420⟩,(R u121 Z2104 121),(R (R Z2748 u118 118) u125 125)⟩,⟨⟨Z814,Z3889,Z814,Z814⟩,Z1534,(R u112 Z2261 112),(R u64 Z2867 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R u121 Z2943 121),(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z889,Z3918,Z889,Z889⟩,Z1576,Z2317⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3325,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u70 Z1100 70),Z3994,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1744,(R u112 Z2466 112)⟩,⟨⟨Z507,Z3569,Z507,Z507⟩,⟨Z1296,Z4085,Z1296,Z1296⟩,(R u7 Z1965 7),(R Z2642 u123 123)⟩,⟨⟨(R u70 Z677 70),Z3780,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1468,(R Z2164 u122 122),Z2807⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u57 Z3112 57),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨(R (R Z948 u84 84) u91 91),Z3936,(R (R Z948 u84 84) u91 91),(R (R Z948 u84 84) u91 91)⟩,Z1615,(R u112 Z2356 112)⟩,⟨⟨(R u65 Z396 65),Z3384,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u71 Z1144 71),Z4012,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R Z1795 u100 100),(R u57 Z2496 57)⟩,⟨⟨Z556,Z3609,Z556,Z556⟩,⟨(R Z1345 u59 59),Z4114,(R Z1345 u59 59),(R Z1345 u59 59)⟩,(R u71 Z2000 71),(R u36 Z2659 36)⟩,⟨⟨(R u71 Z726 71),Z3823,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1493,(R Z2195 u59 59),Z2829⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R Z3209 u118 118) u122 122) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z1019,Z3954,Z1019,Z1019⟩,(R u1 Z1647 1),Z2380⟩,⟨⟨Z437,Z3437,Z437,Z437⟩,⟨Z1191,Z4031,Z1191,Z1191⟩,(R Z1875 u5 5),(R u121 Z2532 121)⟩,⟨⟨Z599,Z3670,Z599,Z599⟩,⟨Z1387,Z4133,Z1387,Z1387⟩,(R u57 Z2072 57),Z2700⟩,⟨⟨(R u112 Z781 112),Z3863,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1519,(R u36 Z2232 36),Z2849⟩⟩,⟨⟨⟨(R u7 Z295 7),(R u64 Z3269 64),(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R Z1056 u69 69),Z3974,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1693,(R u112 Z2413 112)⟩,⟨⟨Z472,Z3515,Z472,Z472⟩,⟨(R u57 Z1235 57),(R Z4066 u91 91),(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u54 (R u6 Z1915 6) 54),(R (R Z2592 u118 118) u122 122)⟩,⟨⟨(R Z632 u69 69),Z3721,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R (R Z1426 u84 84) u91 91),Z4156,(R (R Z1426 u84 84) u91 91),(R (R Z1426 u84 84) u91 91)⟩,Z2112,(R u54 Z2754 54)⟩,⟨⟨(R u65 Z828 65),Z3898,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1540,(R Z2273 u100 100),Z2895⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u64 Z3070 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R Z897 u84 84),Z3922,(R Z897 u84 84),(R Z897 u84 84)⟩,(R Z1585 u91 91),(R Z2326 u125 125)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3333,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u7 Z1116 7),Z3998,(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u36 Z1749 36),(R u112 Z2474 112)⟩,⟨⟨(R Z525 u91 91),Z3575,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨Z1309,Z4089,Z1309,Z1309⟩,(R u7 Z1973 7),Z2647⟩,⟨⟨(R u7 Z688 7),Z3786,(R u7 Z688 7),(R u7 Z688 7)⟩,(R Z1478 u125 125),(R Z2169 u122 122),Z2811⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z3122 57),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u20 Z955 20),Z3940,(R u20 Z955 20),(R u20 Z955 20)⟩,Z1624,Z2360⟩,⟨⟨(R u65 Z405 65),Z3390,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u71 Z1152 71),(R Z4017 u91 91),(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u36 Z1803 36),(R u57 Z2503 57)⟩,⟨⟨Z566,Z3616,Z566,Z566⟩,⟨Z1375,Z4119,Z1375,Z1375⟩,Z2005,(R u36 Z2664 36)⟩,⟨⟨(R u71 Z732 71),Z3833,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1500,Z2207,Z2835⟩⟩,⟨⟨⟨(R u70 Z274 70),(R u64 Z3220 64),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z1031,Z3960,Z1031,Z1031⟩,(R u1 Z1659 1),Z2395⟩,⟨⟨Z446,Z3445,Z446,Z446⟩,⟨(R Z1210 u84 84),Z4052,(R Z1210 u84 84),(R Z1210 u84 84)⟩,Z1883,Z2551⟩,⟨⟨Z609,Z3690,Z609,Z609⟩,⟨Z1391,Z4137,Z1391,Z1391⟩,(R u57 Z2080 57),(R u54 Z2707 54)⟩,⟨⟨(R u1 Z795 1),Z3875,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1525,Z2239,Z2855⟩⟩,⟨⟨⟨(R u71 Z302 71),(R u64 Z3277 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R u54 (R u6 Z1067 6) 54),Z3978,(R u54 (R u6 Z1067 6) 54),(R u54 (R u6 Z1067 6) 54)⟩,Z1701,(R u112 Z2418 112)⟩,⟨⟨Z478,Z3524,Z478,Z478⟩,⟨(R u121 Z1260 121),(R Z4071 u91 91),(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R u6 Z1923 6),Z2610⟩,⟨⟨(R u6 Z644 6),Z3735,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1450,Z4160,Z1450,Z1450⟩,Z2126,(R u54 Z2760 54)⟩,⟨⟨Z840,Z3902,Z840,Z840⟩,Z1547,Z2297,(R Z2908 u118 118)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u57 Z2924 57),(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u20 Z856 20),(R Z3909 u91 91),(R u20 Z856 20),(R u20 Z856 20)⟩,Z1558,Z2304⟩,⟨⟨(R u71 Z311 71),Z3318,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u54 (R u6 Z1076 6) 54),(R Z3985 u91 91),(R u54 (R u6 Z1076 6) 54),(R u54 (R u6 Z1076 6) 54)⟩,Z1724,Z2424⟩,⟨⟨Z490,Z3547,Z490,Z490⟩,⟨Z1277,(R Z4076 u91 91),Z1277,Z1277⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R u70 Z664 70),Z3756,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨Z1456,Z4165,Z1456,Z1456⟩,(R Z2142 u58 58),(R u54 Z2766 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u20 Z905 20),Z3929,(R u20 Z905 20),(R u20 Z905 20)⟩,(R u64 Z1591 64),Z2335⟩,⟨⟨(R u1 Z376 1),Z3372,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R u7 Z1126 7),Z4005,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1763,(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z534,Z3591,Z534,Z534⟩,⟨(R Z1321 u122 122),Z4096,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1979,Z2652⟩,⟨⟨(R u7 Z703 7),Z3806,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1485,Z2181,Z2817⟩⟩,⟨⟨⟨(R (R Z190 u84 84) u100 100),(R u64 (R u54 Z3172 54) 64),(R (R Z190 u84 84) u100 100),(R (R Z190 u84 84) u100 100)⟩,⟨(R u20 Z973 20),Z3947,(R u20 Z973 20),(R u20 Z973 20)⟩,(R Z1635 u128 128),(R u112 Z2366 112)⟩,⟨⟨Z421,Z3417,Z421,Z421⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,(R u36 Z1823 36),(R u121 Z2519 121)⟩,⟨⟨Z577,Z3652,Z577,Z577⟩,⟨(R u20 Z1380 20),Z4125,(R u20 Z1380 20),(R u20 Z1380 20)⟩,Z2040,Z2675⟩,⟨⟨(R Z761 u48 48),Z3841,(R Z761 u48 48),(R Z761 u48 48)⟩,Z1511,(R Z2221 u123 123),Z2840⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,(R u65 Z1676 65),(R Z2404 u48 48)⟩,⟨⟨Z457,Z3472,Z457,Z457⟩,⟨(R u57 Z1223 57),Z4058,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1892,Z2570⟩,⟨⟨Z618,Z3710,Z618,Z618⟩,⟨Z1413,Z4149,Z1413,Z1413⟩,(R u121 Z2098 121),Z2742⟩,⟨⟨(R u1 Z806 1),Z3884,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1531,(R u112 Z2255 112),(R u64 (R u54 Z2861 54) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u57 Z2928 57),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z876,Z3913,Z876,Z876⟩,Z1569,Z2311⟩,⟨⟨Z315,Z3322,Z315,Z315⟩,⟨(R u70 Z1091 70),Z3989,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1741 u100 100),(R u112 Z2462 112)⟩,⟨⟨Z500,Z3564,Z500,Z500⟩,⟨(R Z1293 u58 58),Z4081,(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R Z1952 u118 118),Z2630⟩,⟨⟨(R u70 Z673 70),Z3775,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1462,Z2156,(R u54 Z2776 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z3106 57),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z937,Z3933,Z937,Z937⟩,(R u64 Z1607 64),Z2346⟩,⟨⟨(R u1 Z385 1),Z3378,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1132,Z4009,Z1132,Z1132⟩,Z1786,Z2488⟩,⟨⟨Z551,Z3598,Z551,Z551⟩,⟨Z1336,Z4100,Z1336,Z1336⟩,(R u71 Z1994 71),(R u20 Z2656 20)⟩,⟨⟨(R u71 Z720 71),Z3817,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1490,(R Z2191 u59 59),Z2821⟩⟩,⟨⟨⟨(R u6 Z258 6),(R (R (R (R Z3206 u118 118) u122 122) u125 125) u128 128),(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z1004,Z3951,Z1004,Z1004⟩,(R Z1639 u128 128),(R u112 Z2371 112)⟩,⟨⟨Z431,Z3432,Z431,Z431⟩,⟨(R u20 Z1174 20),Z4028,(R u20 Z1174 20),(R u20 Z1174 20)⟩,Z1860,(R u121 Z2528 121)⟩,⟨⟨Z583,Z3660,Z583,Z583⟩,⟨(R u20 Z1384 20),Z4129,(R u20 Z1384 20),(R u20 Z1384 20)⟩,Z2064,(R (R Z2697 u84 84) u100 100)⟩,⟨⟨(R u112 Z775 112),Z3860,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1516,Z2226,Z2845⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u64 Z3265 64),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z1048,Z3971,Z1048,Z1048⟩,(R u65 Z1684 65),(R u112 Z2410 112)⟩,⟨⟨Z466,Z3509,Z466,Z466⟩,⟨(R u57 Z1231 57),Z4062,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R Z1904 u69 69),(R (R Z2588 u118 118) u122 122)⟩,⟨⟨(R Z627 u69 69),Z3716,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R (R Z1422 u84 84) u91 91),Z4153,(R (R Z1422 u84 84) u91 91),(R (R Z1422 u84 84) u91 91)⟩,(R u121 Z2106 121),(R (R Z2750 u118 118) u125 125)⟩,⟨⟨(R u65 Z821 65),Z3895,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1535,(R u112 Z2262 112),(R u64 (R u54 Z2874 54) 64)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R u121 Z2944 121),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R Z892 u84 84),Z3919,(R Z892 u84 84),(R Z892 u84 84)⟩,(R Z1581 u91 91),Z2320⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3327,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R Z1105 u118 118),Z3995,(R Z1105 u118 118),(R Z1105 u118 118)⟩,(R Z1745 u100 100),(R u112 Z2468 112)⟩,⟨⟨Z513,Z3570,Z513,Z513⟩,⟨Z1297,Z4086,Z1297,Z1297⟩,(R u7 Z1967 7),(R Z2644 u123 123)⟩,⟨⟨(R u70 Z679 70),Z3782,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1471,(R Z2166 u122 122),Z2808⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 Z3116 57),(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R (R Z949 u84 84) u91 91),Z3937,(R (R Z949 u84 84) u91 91),(R (R Z949 u84 84) u91 91)⟩,Z1618,(R u112 Z2357 112)⟩,⟨⟨(R u65 Z399 65),Z3385,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u71 Z1146 71),Z4013,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R Z1796 u100 100),(R u57 Z2497 57)⟩,⟨⟨Z559,Z3610,Z559,Z559⟩,⟨(R Z1346 u59 59),Z4116,(R Z1346 u59 59),(R Z1346 u59 59)⟩,(R u71 Z2002 71),(R u36 Z2661 36)⟩,⟨⟨(R u71 Z727 71),Z3824,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1494,(R Z2196 u59 59),Z2830⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R (R Z3210 u118 118) u122 122) u128 128),(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z1022,Z3957,Z1022,Z1022⟩,(R u1 Z1649 1),Z2382⟩,⟨⟨Z440,Z3439,Z440,Z440⟩,⟨Z1193,(R Z4048 u91 91),Z1193,Z1193⟩,Z1879,Z2541⟩,⟨⟨(R Z601 u5 5),Z3680,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1388,Z4134,Z1388,Z1388⟩,(R u57 Z2074 57),(R u54 Z2703 54)⟩,⟨⟨(R u112 Z784 112),Z3864,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1520,Z2233,Z2850⟩⟩,⟨⟨⟨(R u7 Z296 7),(R u64 Z3271 64),(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1057,Z3975,Z1057,Z1057⟩,(R u36 Z1695 36),(R u112 Z2414 112)⟩,⟨⟨Z473,Z3517,Z473,Z473⟩,⟨(R u121 Z1249 121),(R Z4067 u91 91),(R u121 Z1249 121),(R u121 Z1249 121)⟩,(R u6 Z1918 6),(R (R Z2593 u118 118) u122 122)⟩,⟨⟨Z633,Z3722,Z633,Z633⟩,⟨Z1428,Z4157,Z1428,Z1428⟩,Z2117,(R u54 Z2755 54)⟩,⟨⟨(R u65 Z830 65),Z3899,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1541,Z2276,Z2904⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R u64 Z3071 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z898,Z3925,Z898,Z898⟩,(R Z1586 u91 91),(R Z2327 u125 125)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3335,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u36 Z1751 36),(R u112 Z2476 112)⟩,⟨⟨(R Z526 u91 91),Z3577,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1317 u122 122),Z4091,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u7 Z1974 7),Z2648⟩,⟨⟨(R u7 Z691 7),Z3787,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2170,Z2812⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R u57 Z3123 57),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R u20 Z958 20),Z3941,(R u20 Z958 20),(R u20 Z958 20)⟩,Z1625,Z2361⟩,⟨⟨(R u65 Z408 65),Z3403,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u36 Z1808 36),(R u57 Z2505 57)⟩,⟨⟨Z569,Z3619,Z569,Z569⟩,⟨Z1376,Z4120,Z1376,Z1376⟩,Z2011,(R u20 Z2665 20)⟩,⟨⟨Z735,Z3835,Z735,Z735⟩,Z1505,Z2214,Z2836⟩⟩,⟨⟨⟨(R u70 Z275 70),(R u64 Z3221 64),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,Z1661,Z2396⟩,⟨⟨Z450,Z3446,Z450,Z450⟩,⟨(R Z1212 u84 84),Z4053,(R Z1212 u84 84),(R Z1212 u84 84)⟩,Z1884,(R u54 Z2554 54)⟩,⟨⟨Z610,Z3691,Z610,Z610⟩,⟨(R u20 Z1392 20),Z4138,(R u20 Z1392 20),(R u20 Z1392 20)⟩,(R u57 Z2081 57),(R u54 Z2710 54)⟩,⟨⟨(R u1 Z798 1),Z3880,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1526,(R u36 Z2243 36),Z2856⟩⟩,⟨⟨⟨(R u71 Z303 71),(R u64 Z3279 64),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u6 Z1069 6),Z3979,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u36 Z1704 36),Z2419⟩,⟨⟨Z480,Z3536,Z480,Z480⟩,⟨(R u121 Z1261 121),(R Z4072 u91 91),(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R u54 (R u6 Z1924 6) 54),(R Z2615 u59 59)⟩,⟨⟨(R u6 Z648 6),Z3737,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1451,Z4161,Z1451,Z1451⟩,Z2130,(R u54 Z2761 54)⟩,⟨⟨Z845,Z3903,Z845,Z845⟩,Z1549,Z2299,(R (R Z2909 u118 118) u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u57 Z2925 57),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u20 Z858 20),(R Z3910 u91 91),(R u20 Z858 20),(R u20 Z858 20)⟩,Z1562,Z2306⟩,⟨⟨(R u71 Z312 71),Z3319,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u54 (R u6 Z1077 6) 54),(R Z3986 u91 91),(R u54 (R u6 Z1077 6) 54),(R u54 (R u6 Z1077 6) 54)⟩,Z1725,Z2425⟩,⟨⟨Z493,Z3548,Z493,Z493⟩,⟨Z1290,Z4077,Z1290,Z1290⟩,(R u70 Z1944 70),Z2623⟩,⟨⟨(R u70 Z667 70),Z3757,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨Z1457,Z4166,Z1457,Z1457⟩,(R Z2143 u58 58),(R u54 Z2768 54)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u20 Z907 20),Z3930,(R u20 Z907 20),(R u20 Z907 20)⟩,Z1595,Z2336⟩,⟨⟨(R u1 Z377 1),Z3373,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u7 Z1127 7),Z4006,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1772,(R (R u112 Z2485 112) u128 128)⟩,⟨⟨Z537,Z3593,Z537,Z537⟩,⟨Z1328,Z4097,Z1328,Z1328⟩,(R u71 Z1988 71),(R u36 Z2653 36)⟩,⟨⟨(R u7 Z704 7),Z3810,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,Z2183,Z2818⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u64 (R u54 Z3173 54) 64),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u20 Z975 20),Z3948,(R u20 Z975 20),(R u20 Z975 20)⟩,(R Z1636 u128 128),(R u112 Z2367 112)⟩,⟨⟨Z424,Z3422,Z424,Z424⟩,⟨(R u20 Z1164 20),Z4025,(R u20 Z1164 20),(R u20 Z1164 20)⟩,(R u36 Z1824 36),(R u121 Z2522 121)⟩,⟨⟨Z578,Z3653,Z578,Z578⟩,⟨Z1381,Z4126,Z1381,Z1381⟩,(R u112 Z2045 112),Z2678⟩,⟨⟨(R Z763 u48 48),Z3854,(R Z763 u48 48),(R Z763 u48 48)⟩,Z1512,(R Z2222 u123 123),Z2841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,(R u65 Z1679 65),(R Z2406 u48 48)⟩,⟨⟨Z459,Z3477,Z459,Z459⟩,⟨(R u57 Z1225 57),Z4059,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1895,Z2571⟩,⟨⟨Z619,Z3712,Z619,Z619⟩,⟨Z1414,Z4150,Z1414,Z1414⟩,(R u121 Z2100 121),Z2745⟩,⟨⟨(R u1 Z808 1),Z3887,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1532,(R u112 Z2256 112),(R u54 Z2862 54)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z878,Z3914,Z878,Z878⟩,Z1570,Z2313⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3323,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u70 Z1095 70),Z3990,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1742 u100 100),(R u112 Z2463 112)⟩,⟨⟨Z501,Z3566,Z501,Z501⟩,⟨(R Z1294 u58 58),Z4083,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1958,Z2632⟩,⟨⟨(R u70 Z674 70),Z3776,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1465,Z2158,(R u54 Z2777 54)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z3110 57),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨(R (R Z945 u84 84) u91 91),Z3934,(R (R Z945 u84 84) u91 91),(R (R Z945 u84 84) u91 91)⟩,Z1608,Z2348⟩,⟨⟨(R u1 Z386 1),Z3380,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u71 Z1139 71),Z4010,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1789,(R u57 Z2490 57)⟩,⟨⟨Z552,Z3602,Z552,Z552⟩,⟨Z1339,Z4101,Z1339,Z1339⟩,(R u71 Z1997 71),(R u36 (R u20 Z2657 20) 36)⟩,⟨⟨(R u71 Z721 71),Z3820,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1491,(R Z2193 u59 59),Z2823⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z1008,Z3952,Z1008,Z1008⟩,Z1640,Z2372⟩,⟨⟨Z433,Z3433,Z433,Z433⟩,⟨(R u20 Z1181 20),Z4029,(R u20 Z1181 20),(R u20 Z1181 20)⟩,Z1866,(R u121 Z2529 121)⟩,⟨⟨Z590,Z3661,Z590,Z590⟩,⟨Z1385,Z4130,Z1385,Z1385⟩,(R u57 Z2067 57),(R (R Z2698 u84 84) u100 100)⟩,⟨⟨Z777,Z3861,Z777,Z777⟩,Z1517,Z2227,Z2846⟩⟩,⟨⟨⟨(R u7 Z292 7),(R u64 Z3266 64),(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u65 Z1685 65),(R u112 Z2411 112)⟩,⟨⟨Z468,Z3512,Z468,Z468⟩,⟨(R u57 Z1232 57),(R Z4063 u91 91),(R u57 Z1232 57),(R u57 Z1232 57)⟩,Z1905,(R (R Z2589 u118 118) u122 122)⟩,⟨⟨(R Z628 u69 69),Z3718,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R (R Z1423 u84 84) u91 91),Z4154,(R (R Z1423 u84 84) u91 91),(R (R Z1423 u84 84) u91 91)⟩,(R u121 Z2107 121),(R (R Z2751 u118 118) u125 125)⟩,⟨⟨(R u65 Z824 65),Z3896,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1538,Z2265,Z2891⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z894 u84 84),Z3920,(R Z894 u84 84),(R Z894 u84 84)⟩,(R Z1582 u91 91),(R Z2323 u125 125)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3328,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1110,Z3996,Z1110,Z1110⟩,Z1746,(R u112 Z2470 112)⟩,⟨⟨(R Z521 u91 91),Z3572,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨Z1306,Z4087,Z1306,Z1306⟩,(R u7 Z1968 7),(R Z2645 u123 123)⟩,⟨⟨Z682,Z3783,Z682,Z682⟩,(R Z1476 u125 125),(R Z2167 u122 122),Z2809⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 Z3117 57),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R u20 Z953 20),Z3938,(R u20 Z953 20),(R u20 Z953 20)⟩,Z1619,(R u112 Z2358 112)⟩,⟨⟨(R u65 Z402 65),Z3386,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨(R u71 Z1148 71),Z4014,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R Z1797 u100 100),(R u57 Z2499 57)⟩,⟨⟨Z563,Z3613,Z563,Z563⟩,⟨(R Z1347 u59 59),Z4117,(R Z1347 u59 59),(R Z1347 u59 59)⟩,(R u71 Z2003 71),(R u20 Z2662 20)⟩,⟨⟨(R u71 Z729 71),Z3825,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1497,Z2201,Z2833⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3211,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1025 u5 5),Z3958,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R u1 Z1650 1),Z2393⟩,⟨⟨Z442,Z3441,Z442,Z442⟩,⟨Z1198,Z4049,Z1198,Z1198⟩,Z1880,(R u54 Z2547 54)⟩,⟨⟨(R Z602 u5 5),Z3688,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u20 Z1389 20),Z4135,(R u20 Z1389 20),(R u20 Z1389 20)⟩,(R u57 Z2076 57),(R u54 Z2704 54)⟩,⟨⟨Z786,Z3866,Z786,Z786⟩,Z1522,(R u36 Z2237 36),Z2853⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R u64 Z3273 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u6 Z1060 6),Z3976,(R u6 Z1060 6),(R u6 Z1060 6)⟩,(R u36 Z1696 36),(R u112 Z2415 112)⟩,⟨⟨Z474,Z3519,Z474,Z474⟩,⟨(R u121 Z1251 121),(R Z4068 u91 91),(R u121 Z1251 121),(R u121 Z1251 121)⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u6 Z635 6),Z3724,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨Z1444,Z4158,Z1444,Z1444⟩,Z2118,(R u54 Z2758 54)⟩,⟨⟨(R u65 Z832 65),Z3900,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1545,Z2280,(R (R Z2906 u118 118) u128 128)⟩⟩⟩,⟨⟨⟨⟨Z35,(R (R Z3076 u58 58) u59 59),Z35,Z35⟩,⟨(R u20 Z900 20),Z3926,(R u20 Z900 20),(R u20 Z900 20)⟩,Z1587,(R Z2328 u125 125)⟩,⟨⟨Z368,Z3337,Z368,Z368⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u36 Z1752 36),(R u112 Z2479 112)⟩,⟨⟨Z527,Z3578,Z527,Z527⟩,⟨(R Z1318 u122 122),Z4092,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u7 Z1976 7),Z2649⟩,⟨⟨(R u7 Z694 7),Z3789,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),Z2174,Z2813⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R u57 Z3124 57),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u20 Z959 20),Z3942,(R u20 Z959 20),(R u20 Z959 20)⟩,Z1627,Z2362⟩,⟨⟨(R u65 Z411 65),Z3408,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u36 Z1814 36),(R u57 Z2506 57)⟩,⟨⟨Z574,Z3620,Z574,Z574⟩,⟨(R u20 Z1377 20),Z4121,(R u20 Z1377 20),(R u20 Z1377 20)⟩,(R u36 Z2017 36),(R u36 (R u20 Z2666 20) 36)⟩,⟨⟨Z739,Z3837,Z739,Z739⟩,Z1508,(R Z2217 u123 123),Z2837⟩⟩,⟨⟨⟨(R u70 Z276 70),(R Z3237 u59 59),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,(R u65 Z1670 65),Z2398⟩,⟨⟨Z451,Z3469,Z451,Z451⟩,⟨(R Z1214 u84 84),Z4054,(R Z1214 u84 84),(R Z1214 u84 84)⟩,Z1886,Z2557⟩,⟨⟨Z612,Z3696,Z612,Z612⟩,⟨(R u20 Z1393 20),Z4139,(R u20 Z1393 20),(R u20 Z1393 20)⟩,(R u57 Z2083 57),Z2713⟩,⟨⟨(R u1 Z800 1),Z3881,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1528,(R u112 Z2250 112),Z2857⟩⟩,⟨⟨⟨(R u71 Z308 71),(R u64 Z3282 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u6 Z1071 6),Z3980,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u36 Z1705 36),Z2420⟩,⟨⟨Z481,Z3540,Z481,Z481⟩,⟨(R Z1263 u91 91),(R Z4073 u91 91),(R Z1263 u91 91),(R Z1263 u91 91)⟩,(R u54 (R u6 Z1925 6) 54),(R Z2616 u59 59)⟩,⟨⟨(R u6 Z650 6),Z3739,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1453,Z4162,Z1453,Z1453⟩,(R Z2138 u58 58),(R u54 Z2762 54)⟩,⟨⟨(R u20 Z847 20),Z3904,(R u20 Z847 20),(R u20 Z847 20)⟩,Z1550,Z2300,(R Z2910 u128 128)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2463063 ok2463063)
