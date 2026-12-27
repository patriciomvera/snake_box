import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1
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
private def s2458782 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3080313) (lf 155655) (lf 155655)) (node (lf 11208532131) (lf 1187845) (lf 11208532131) (lf 11208532131)) (lf 139650796044462) (lf 120960977551514)) (node (node (lf 647185) (lf 3162383) (lf 647185) (lf 647185)) (node (lf 128104984289445) (lf 10201735192) (lf 128104984289445) (lf 128104984289445)) (lf 98531217785703672605851654) (lf 123710025113761)) (node (node (lf 1237015) (lf 3506487) (lf 1237015) (lf 1237015)) (node (lf 7449600047) (lf 116560715481146) (lf 7449600047) (lf 7449600047)) (lf 7315497035) (lf 57731273498697)) (node (node (lf 1946378261) (lf 3342687) (lf 1946378261) (lf 1946378261)) (lf 136351858458792) (lf 186922681647124) (lf 1067481769849749676))) (node (node (node (lf 873787397950718084) (lf 25502253116) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 99517145063587) (lf 14362386518) (lf 99517145063587) (lf 99517145063587)) (lf 5570601027) (lf 53332690034767)) (node (node (lf 1187857) (lf 3375385) (lf 1187857) (lf 1187857)) (node (lf 10994520702001000833058) (lf 15033573472) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 44535120453641) (lf 7181475939)) (node (node (lf 963857191810515078) (lf 3490115) (lf 963857191810515078) (lf 963857191810515078)) (node (lf 11215841098488869093392) (lf 136352864600136) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 5436465227) (lf 136904835915977)) (node (node (lf 8117414157133615939732) (lf 3506535) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 105015911211163) (lf 47834326425623) (lf 16040911055))) (node (node (node (lf 1237127) (lf 140203773386943) (lf 1237127) (lf 1237127)) (node (lf 56627600613411) (lf 1187847) (lf 56627600613411) (lf 56627600613411)) (lf 55530505183301) (lf 105785658228184424664121374)) (node (node (lf 5570224147) (lf 3178789) (lf 5570224147) (lf 5570224147)) (node (lf 3288703019) (lf 117657945423896) (lf 3288703019) (lf 3288703019)) (lf 128106595131529) (lf 13134568226422340206628)) (node (node (lf 101715094446217) (lf 3244363) (lf 101715094446217) (lf 101715094446217)) (node (lf 33538661834773) (lf 139652339056726) (lf 33538661834773) (lf 33538661834773)) (lf 16040714443) (lf 61030211084331)) (node (node (lf 14966595743) (lf 3424627) (lf 14966595743) (lf 14966595743)) (lf 4094074909) (lf 123709622509769) (lf 16040927409))) (node (node (node (lf 630789) (lf 3416479) (lf 630789) (lf 630789)) (node (lf 26940786663461) (lf 14362402902) (lf 26940786663461) (lf 26940786663461)) (lf 7822338331541218279556) (lf 8265145767599913156766)) (node (node (lf 83417800140907063963435012) (lf 3309867) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685025453) (lf 126455112319016) (lf 12685025453) (lf 12685025453)) (lf 12175328519692063703115) (lf 57731273252903)) (node (node (lf 10404368998033204142098) (lf 3539285) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 846777897163456660) (lf 128658296356966) (lf 846777897163456660) (lf 846777897163456660)) (lf 15101206733) (lf 130857655943338)) (node (node (lf 87046200935750735069642768) (lf 3416479) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 8523341883) (lf 9150593986187843240136) (lf 1153052362061512880)))) (node (node (node (node (lf 548883) (lf 17249018073) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 10201636888) (lf 1351717) (lf 1351717)) (lf 4228358193) (lf 123709890977949)) (node (node (lf 647199) (lf 3293455) (lf 647199) (lf 647199)) (node (lf 101716705222793) (lf 12080783412) (lf 101716705222793) (lf 101716705222793)) (lf 118211393167559) (lf 141302345474257)) (node (node (lf 47830836387863) (lf 3440955) (lf 47830836387863) (lf 47830836387863)) (node (lf 16040468655) (lf 125356808634426) (lf 16040468655) (lf 16040468655)) (lf 14027432139) (lf 57731273269289)) (node (node (lf 4093878293) (lf 3490145) (lf 4093878293) (lf 4093878293)) (lf 34638710399019) (lf 121510599237829) (lf 61030076833839))) (node (node (node (lf 303109) (lf 69826438225983) (lf 303109) (lf 303109)) (node (lf 125906229436579) (lf 15033475168) (lf 125906229436579) (lf 125906229436579)) (lf 97322144410151951708749891) (lf 69825498701911)) (node (node (lf 663569) (lf 3490073) (lf 663569) (lf 663569)) (node (lf 102815948431523) (lf 15436226662) (lf 102815948431523) (lf 102815948431523)) (lf 12101532530700077023240) (lf 6913024067)) (node (node (lf 18143619751945) (lf 3342661) (lf 18143619751945) (lf 18143619751945)) (node (lf 11879686313) (lf 123159530176596) (lf 11879686313) (lf 11879686313)) (lf 5302214727) (lf 15638241449)) (node (node (lf 4228128799) (lf 3457387) (lf 4228128799) (lf 4228128799)) (lf 103366643761306) (lf 1540278906820018198) (lf 140203773485287))) (node (node (node (lf 40134926082057) (lf 17249018081) (lf 40134926082057) (lf 40134926082057)) (node (lf 6912532515) (lf 10201653272) (lf 6912532515) (lf 6912532515)) (lf 97926681079912863791333380) (lf 140202833862875)) (node (node (lf 10403094675) (lf 3162407) (lf 10403094675) (lf 10403094675)) (node (lf 3288703013) (lf 126454038577176) (lf 3288703013) (lf 3288703013)) (lf 8560226109437932765320) (lf 130307766132933)) (node (node (lf 6789122479188201341064) (lf 3178833) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 1387141674136125460) (lf 128657491050586) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 8781650092566125297862) (lf 13355938164705535475786)) (node (node (lf 12819095703) (lf 3252619) (lf 12819095703) (lf 12819095703)) (lf 4094074925) (lf 119311441666201) (lf 15906709681))) (node (node (node (lf 1286289) (lf 3547567) (lf 1286289) (lf 1286289)) (node (lf 10920688686960707141640) (lf 15033491552) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 8412670172896167501956) (lf 1843297)) (node (node (lf 99516071190675) (lf 3244337) (lf 99516071190675) (lf 99516071190675)) (node (lf 15906349229) (lf 102266661453876) (lf 15906349229) (lf 15906349229)) (lf 129206375243971) (lf 61029808136231)) (node (node (lf 102815008792731) (lf 3473751) (lf 102815008792731) (lf 102815008792731)) (node (lf 4228177943) (lf 139653681234026) (lf 4228177943) (lf 4228177943)) (lf 6107603027) (lf 7315742797)) (node (node (lf 725166411895472272) (lf 3539325) (lf 725166411895472272) (lf 725166411895472272)) (lf 8523341871) (lf 1794139) (lf 679987)))) (node (node (node (node (lf 1335429) (lf 16711884985) (lf 1335429) (lf 1335429)) (node (lf 55528894275619) (lf 12080685108) (lf 55528894275619) (lf 55528894275619)) (lf 175926021685296) (lf 123709890928797)) (node (node (lf 1695889) (lf 3178773) (lf 1695889) (lf 1695889)) (node (lf 8560081976655523119240) (lf 13422960712) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 7896134315035445444742) (lf 141302345441441)) (node (node (lf 84023517438318590189256710) (lf 3408193) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (node (lf 12819226791) (lf 139650460008506) (lf 12819226791) (lf 12819226791)) (lf 14027432133) (lf 66527500509225)) (node (node (lf 12684861595) (lf 3424613) (lf 12684861595) (lf 12684861595)) (lf 11584834534455804051498) (lf 120960776315076) (lf 69826438291503))) (node (node (node (lf 1351813) (lf 1720444884026638398) (lf 1351813) (lf 1351813)) (node (lf 125906229502117) (lf 15436128358) (lf 125906229502117) (lf 125906229502117)) (lf 111063963566275) (lf 52232909938767)) (node (node (lf 1712273) (lf 3244315) (lf 1712273) (lf 1712273)) (node (lf 129204361715875) (lf 16644186232) (lf 129204361715875) (lf 129204361715875)) (lf 110514274869385) (lf 1876069)) (node (node (lf 1261021641035644936) (lf 3342663) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 3557187619) (lf 136353669906516) (lf 3557187619) (lf 3557187619)) (lf 7449731143) (lf 16712016073)) (node (node (lf 6375596059) (lf 3162479) (lf 6375596059) (lf 6375596059)) (lf 4094124077) (lf 14564384967) (lf 140203773485231))) (node (node (node (lf 110512261243017) (lf 3195139) (lf 110512261243017) (lf 110512261243017)) (node (lf 127004935774371) (lf 12080701492) (lf 127004935774371) (lf 127004935774371)) (lf 125907571876035) (lf 123710025162911)) (node (node (lf 29138736029715) (lf 3375401) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234853) (lf 98967321215016) (lf 7315234853) (lf 7315234853)) (lf 1663051) (lf 129757943210180)) (node (node (lf 7969822190145161576584) (lf 3342673) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 103916265447589) (lf 126458870415456) (lf 103916265447589) (lf 103916265447589)) (lf 12396576851988690042896) (lf 131407546245323)) (node (node (lf 1318945) (lf 3449251) (lf 1318945) (lf 1318945)) (lf 851282596235411612) (lf 123709622493337) (lf 17248886993))) (node (node (node (lf 1417349) (lf 3227913) (lf 1417349) (lf 1417349)) (node (lf 10920940892388331913224) (lf 15436144742) (lf 10920940892388331913224) (lf 10920940892388331913224)) (lf 47834058006599) (lf 1585320401457250336)) (node (node (lf 117110136283283) (lf 3424565) (lf 117110136283283) (lf 117110136283283)) (node (lf 3288719399) (lf 119858847760436) (lf 3288719399) (lf 3288719399)) (lf 129207314800843) (lf 13208364209916567142438)) (node (node (lf 120409073885339) (lf 3391835) (lf 120409073885339) (lf 120409073885339)) (lf 170427658059798) (lf 5839151171) (lf 13429720636300764741676)) (node (node (lf 1335331) (lf 3441023) (lf 1335331) (lf 1335331)) (lf 8523341883) (lf 1558295504352788506) (lf 2040023)))) (node (node (node (node (lf 1597575) (lf 1153058409375531192) (lf 1597575) (lf 1597575)) (node (lf 55528894341157) (lf 13422862408) (lf 55528894341157) (lf 55528894341157)) (lf 175925887369248) (lf 995415378645057692)) (node (node (lf 1433759) (lf 3162391) (lf 1433759) (lf 1433759)) (node (lf 1400875) (lf 14362484822) (lf 1400875) (lf 1400875)) (lf 8486466157489704943750) (lf 9445746397716005126304)) (node (node (lf 118208171532435) (lf 3547567) (lf 118208171532435) (lf 118208171532435)) (node (lf 1450033) (lf 123158724870216) (lf 1450033) (lf 1450033)) (lf 15906480325) (lf 128108608659625)) (node (node (lf 14832378013) (lf 3359079) (lf 14832378013) (lf 14832378013)) (lf 11584834533905444192282) (lf 120960574849172) (lf 17114718443))) (node (node (node (lf 188423) (lf 141304358756543) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 16644087928) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 46734412128323) (lf 69825364451359)) (node (node (lf 3422724115) (lf 3178785) (lf 3422724115) (lf 3422724115)) (node (lf 1053937981860438178) (lf 98966247473176) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 128107132035269) (lf 59930430971973)) (node (node (lf 101715094462613) (lf 3490121) (lf 101715094462613) (lf 101715094462613)) (node (lf 417811) (lf 125358687682646) (lf 417811) (lf 417811)) (lf 14966989007) (lf 9150634525732254580904)) (node (node (lf 86441664369572614550798358) (lf 3309935) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 4094124085) (lf 123709622509781) (lf 16040960209))) (node (node (node (lf 237585) (lf 3285391) (lf 237585) (lf 237585)) (node (lf 1035920284480454790) (lf 13422878792) (lf 1035920284480454790) (lf 1035920284480454790)) (lf 117111747322053) (lf 140202699612375)) (node (node (lf 29139004497941) (lf 3522857) (lf 29139004497941) (lf 29139004497941)) (node (lf 11611234469) (lf 117659019165736) (lf 11611234469) (lf 11611234469)) (lf 58829979639883) (lf 1062977070777794724)) (node (node (lf 50031738724379) (lf 3391829) (lf 50031738724379) (lf 50031738724379)) (node (lf 103366442524836) (lf 126459138850916) (lf 103366442524836) (lf 103366442524836)) (lf 14027448521) (lf 130857723322570)) (node (node (lf 2214830105) (lf 3187075) (lf 2214830105) (lf 2214830105)) (lf 103915929829532) (lf 136904298930377) (lf 1153052362330144976))) (node (node (node (lf 1679533) (lf 3244301) (lf 1679533) (lf 1679533)) (node (lf 97318121824393) (lf 16644104312) (lf 97318121824393) (lf 97318121824393)) (lf 56630151012419) (lf 141302345490653)) (node (node (lf 117110136348821) (lf 3359031) (lf 117110136348821) (lf 117110136348821)) (node (lf 4228243499) (lf 128654940913716) (lf 4228243499) (lf 4228243499)) (lf 1053962173398221003) (lf 16040911047)) (node (node (lf 120409073868947) (lf 3211615) (lf 120409073868947) (lf 120409073868947)) (lf 136901614280873) (lf 102157552558725185994768402) (lf 130307900350669)) (node (node (lf 2886000675) (lf 57349) (lf 2886000675) (lf 2886000675)) (lf 8523341855) (lf 122610245001371) (lf 139654621610198))))) (node (node (node (node (node (lf 286727) (lf 25233924200) (lf 286727) (lf 286727)) (node (lf 11476967587) (lf 1089553) (lf 11476967587) (lf 11476967587)) (lf 139650796044446) (lf 122060489179290)) (node (node (lf 385031) (lf 3211535) (lf 385031) (lf 385031)) (node (lf 101716168319113) (lf 11274616849) (lf 101716168319113) (lf 101716168319113)) (lf 113812943986883) (lf 123709890961617)) (node (node (lf 1677910035) (lf 3522871) (lf 1677910035) (lf 1677910035)) (node (lf 11879702699) (lf 117660227125306) (lf 11879702699) (lf 11879702699)) (lf 5436448837) (lf 57731273498665)) (node (node (lf 4093878299) (lf 3375457) (lf 4093878299) (lf 4093878299)) (lf 136351858458776) (lf 1531270608053633044) (lf 1957999))) (node (node (node (lf 1089541) (lf 25502253116) (lf 1089541) (lf 1089541)) (node (lf 125905424130211) (lf 14630469637) (lf 125905424130211) (lf 125905424130211)) (lf 6644342851) (lf 69825498701915)) (node (node (lf 139273) (lf 3408153) (lf 139273) (lf 139273)) (node (lf 10994736874783114616866) (lf 15301640209) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101532530700077023300) (lf 6778806339)) (node (node (lf 1253401) (lf 3178821) (lf 1253401) (lf 1253401)) (node (lf 97318524526761) (lf 139651399532616) (lf 97318524526761) (lf 97318524526761)) (lf 5436465223) (lf 128108608430249)) (node (node (lf 1302559) (lf 3539303) (lf 1302559) (lf 1302559)) (lf 104466222637226) (lf 52232641372183) (lf 16040911023))) (node (node (node (lf 1368199) (lf 1153061708313116862) (lf 1368199) (lf 1368199)) (node (lf 3154452519) (lf 1105937) (lf 3154452519) (lf 3154452519)) (lf 55531042054213) (lf 105785658223678075989245982)) (node (node (lf 3422773267) (lf 3195173) (lf 3422773267) (lf 3422773267)) (node (lf 3020251173) (lf 119856968712216) (lf 3020251173) (lf 3020251173)) (lf 128107668971721) (lf 13134550210374361710628)) (node (node (lf 119307280490633) (lf 3260747) (lf 119307280490633) (lf 119307280490633)) (node (lf 29140480991253) (lf 123159932829786) (lf 29140480991253) (lf 29140480991253)) (lf 14966972615) (lf 59930565173323)) (node (node (lf 10671579287) (lf 3473779) (lf 10671579287) (lf 10671579287)) (lf 499765) (lf 136904298930391) (lf 17248936145))) (node (node (node (lf 368669) (lf 3449251) (lf 368669) (lf 368669)) (node (lf 22542605918217) (lf 14630469639) (lf 22542605918217) (lf 22542605918217)) (lf 8412634141899923931268) (lf 9371954918371161129118)) (node (node (lf 83418980732527781374738436) (lf 3440941) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 15906250925) (lf 128654135607336) (lf 15906250925) (lf 15906250925)) (lf 120410416455883) (lf 61029808365639)) (node (node (lf 10404369013426501156891) (lf 3359063) (lf 10404369013426501156891) (lf 10404369013426501156891)) (node (lf 4228276263) (lf 136354877866086) (lf 4228276263) (lf 4228276263)) (lf 15101206729) (lf 1941613)) (node (node (lf 123705863954589) (lf 3441021) (lf 123705863954589) (lf 123705863954589)) (lf 516143) (lf 9150562459341049888920) (lf 1153051262549885104)))) (node (node (node (node (lf 548899) (lf 17249018041) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 11274616837) (lf 29139809902627) (lf 29139809902627)) (lf 4228358177) (lf 121510733455565)) (node (node (lf 9961593105864873607174) (lf 3326223) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 128105521225897) (lf 12482723857) (lf 128105521225897) (lf 128105521225897)) (lf 127007486189767) (lf 123709890896033)) (node (node (lf 5838675991) (lf 3522875) (lf 5838675991) (lf 5838675991)) (node (lf 11745452199) (lf 126456320278586) (lf 11745452199) (lf 11745452199)) (lf 13758980293) (lf 66527500738633)) (node (node (lf 10478020867438799962132) (lf 3514795) (lf 10478020867438799962132) (lf 10478020867438799962132)) (lf 33539064487963) (lf 121510599237781) (lf 69826438324303))) (node (node (node (lf 565253) (lf 210015244632158) (lf 565253) (lf 565253)) (node (lf 99517413531813) (lf 15301640197) (lf 99517413531813) (lf 99517413531813)) (lf 13356277955) (lf 53332690001951)) (node (node (lf 1187977) (lf 3522841) (lf 1187977) (lf 1187977)) (node (lf 129204227498147) (lf 15704342545) (lf 129204227498147) (lf 129204227498147)) (lf 12101532530700077006856) (lf 6913024035)) (node (node (lf 10330320810210796666888) (lf 3162439) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 797232803100295312) (lf 125358553464916) (lf 797232803100295312) (lf 797232803100295312)) (lf 6375989323) (lf 136904835899593)) (node (node (lf 6375612447) (lf 3178861) (lf 6375612447) (lf 6375612447)) (lf 104466155389082) (lf 1540282755446259734) (lf 131407411994831))) (node (node (node (lf 79790579942186610048679940) (lf 141304291852512) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 6912598055) (lf 11274616839) (lf 6912598055) (lf 6912598055)) (lf 97926681115943859833552900) (lf 123710025195679)) (node (node (lf 10403111059) (lf 3211559) (lf 10403111059) (lf 10403111059)) (node (lf 4094042157) (lf 128653061865496) (lf 4094042157) (lf 4094042157)) (lf 8560262138234951729288) (lf 130307766132901)) (node (node (lf 7969714099905612644488) (lf 3211601) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1387137825643986964) (lf 136354072559706) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 1712209) (lf 13355938164705535475754)) (node (node (lf 14966579351) (lf 3375481) (lf 14966579351) (lf 14966579351)) (lf 4094074909) (lf 136903762043033) (lf 17248919761))) (node (node (node (lf 1417361) (lf 3383707) (lf 1417361) (lf 1417361)) (node (lf 10920940892388331929636) (lf 15301640199) (lf 10920940892388331929636) (lf 10920940892388331929636)) (lf 1630279) (lf 193520556818512)) (node (node (lf 117108257235091) (lf 3309873) (lf 117108257235091) (lf 117108257235091)) (node (lf 8707709976289488486564) (lf 109963242962996) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 129207314784459) (lf 13208364209916567371846)) (node (node (lf 120407194837147) (lf 3490135) (lf 120407194837147) (lf 120407194837147)) (node (lf 1396149972701069334) (lf 139654620758136) (lf 1396149972701069334) (lf 1396149972701069334)) (lf 5704933443) (lf 7315742765)) (node (node (lf 1008894837821505680) (lf 3359103) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 8523341855) (lf 52232909905947) (lf 203416228479026)))) (node (node (node (node (lf 1597573) (lf 141303956185305) (lf 1597573) (lf 1597573)) (node (lf 29140078370853) (lf 12482723845) (lf 29140078370853) (lf 29140078370853)) (lf 175926021685280) (lf 1008927827197329612)) (node (node (lf 1302663) (lf 3195157) (lf 1302663) (lf 1302663)) (node (lf 8560118005452542083208) (lf 14227767313) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 8486430125394151096454) (lf 9445746397716005191888)) (node (node (lf 87421443301523) (lf 3440961) (lf 87421443301523) (lf 87421443301523)) (node (lf 16040452263) (lf 116561655005256) (lf 16040452263) (lf 16040452263)) (lf 14832771277) (lf 15638257893)) (node (node (lf 14832345243) (lf 3457381) (lf 14832345243) (lf 14832345243)) (lf 11584834534455804051482) (lf 990910679573102740) (lf 13503516619794991923246))) (node (node (node (lf 1613957) (lf 1720444884026638398) (lf 1613957) (lf 1613957)) (node (lf 6641602578041397330052) (lf 15704342533) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 1613893) (lf 69825364451415)) (node (node (lf 1204243) (lf 3277083) (lf 1204243) (lf 1204243)) (node (lf 129205167055019) (lf 17046683665) (lf 129205167055019) (lf 129205167055019)) (lf 114912455614601) (lf 57731139264549)) (node (node (lf 1261025489527685128) (lf 3375433) (lf 1261025489527685128) (lf 1261025489527685128)) (node (lf 3557187603) (lf 139652204838996) (lf 3557187603) (lf 3557187603)) (lf 7449862223) (lf 16712016041)) (node (node (lf 4228112407) (lf 3211631) (lf 4228112407) (lf 4228112407)) (lf 499771) (lf 14967038103) (lf 9372022478413690945710))) (node (node (node (lf 6198790635083801870468) (lf 3219847) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 12482723847) (lf 127005338443943) (lf 127005338443943)) (lf 117111747289283) (lf 140202833862863)) (node (node (lf 46730922074131) (lf 3408169) (lf 46730922074131) (lf 46730922074131)) (node (lf 7315365933) (lf 102265856147496) (lf 7315365933) (lf 7315365933)) (lf 50032947060803) (lf 129757943210148)) (node (node (lf 7969822190145161560200) (lf 3195219) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 103916265447573) (lf 128657893703776) (lf 103916265447573) (lf 103916265447573)) (lf 12396644407632502292496) (lf 131407546245291)) (node (node (lf 2214846489) (lf 3473785) (lf 2214846489) (lf 2214846489)) (lf 103916332548268) (lf 136903762026697) (lf 17248886961))) (node (node (node (lf 1679493) (lf 3260681) (lf 1679493) (lf 1679493)) (node (lf 97318121824421) (lf 15704342535) (lf 97318121824421) (lf 97318121824421)) (lf 56630151028807) (lf 193520556703776)) (node (node (lf 99516339658901) (lf 3473717) (lf 99516339658901) (lf 99516339658901)) (node (lf 4228259887) (lf 123157382692916) (lf 4228259887) (lf 4228259887)) (lf 129207314768067) (lf 13208364209366475784230)) (node (node (lf 102815008776339) (lf 3440987) (lf 102815008776339) (lf 102815008776339)) (lf 170428463366166) (lf 5839151123) (lf 15906726117)) (node (node (lf 2617548835) (lf 3473791) (lf 2617548835) (lf 2617548835)) (lf 69823216705583) (lf 122610379350219) (lf 2089191)))) (node (node (node (node (lf 1335443) (lf 3113068) (lf 1335443) (lf 1335443)) (node (lf 88253503491431971867082756) (lf 14227767301) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1597507) (lf 1008927826794610844)) (node (node (lf 1695903) (lf 3211543) (lf 1695903) (lf 1695903)) (node (lf 58827026571307) (lf 14630469649) (lf 58827026571307) (lf 58827026571307)) (lf 1646665) (lf 9445746397715736690848)) (node (node (lf 711652314142883974) (lf 3391811) (lf 711652314142883974) (lf 711652314142883974)) (node (lf 3288719405) (lf 125357748158536) (lf 3288719405) (lf 3288719405)) (lf 15906611405) (lf 16712016103)) (node (node (lf 12684861589) (lf 3408231) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 990910679573102740) (lf 16040943823))) (node (node (node (lf 319495) (lf 17114718431) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 17046683653) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 55530505150531) (lf 69825364418639)) (node (node (lf 5570207763) (lf 3211553) (lf 5570207763) (lf 5570207763)) (node (lf 1053944579064430763) (lf 102264782405656) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 114912455598217) (lf 59930430971941)) (node (node (lf 119307817394327) (lf 3539273) (lf 119307817394327) (lf 119307817394327)) (node (lf 3959840803) (lf 126458199326806) (lf 3959840803) (lf 3959840803)) (lf 16040730831) (lf 1925227)) (node (node (lf 10805829787) (lf 3482023) (lf 10805829787) (lf 10805829787)) (lf 4094124077) (lf 119311441764553) (lf 16040960177))) (node (node (node (lf 368657) (lf 3293443) (lf 368657) (lf 368657)) (node (lf 1035923583082487942) (lf 14227767303) (lf 1035923583082487942) (lf 1035923583082487942)) (lf 125907840344261) (lf 122610245099679)) (node (node (lf 46731190542357) (lf 3162411) (lf 46731190542357) (lf 46731190542357)) (node (lf 12684992683) (lf 119858042454056) (lf 12684992683) (lf 12684992683)) (lf 58829979607107) (lf 1892455)) (node (node (lf 50031738740763) (lf 3424597) (lf 50031738740763) (lf 50031738740763)) (node (lf 103366442524820) (lf 128658162139236) (lf 103366442524820) (lf 103366442524820)) (lf 15101206735) (lf 130857723322538)) (node (node (lf 53328528777241) (lf 3219847) (lf 53328528777241) (lf 53328528777241)) (lf 1564735) (lf 123709622395033) (lf 1153052362330144944))) (node (node (node (lf 918828892453732484) (lf 3260685) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 128105521160359) (lf 17046683655) (lf 128105521160359) (lf 128105521160359)) (lf 56630687883331) (lf 123710025179345)) (node (node (lf 6641530511650192507012) (lf 3408183) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 7449468971) (lf 136351522422836) (lf 7449468971) (lf 7449468971)) (lf 1679437) (lf 1071984270166769830)) (node (node (lf 837756402579759250) (lf 3244383) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614280857) (lf 1744981) (lf 130307900350637)) (node (node (lf 3422871587) (lf 1105925) (lf 3422871587) (lf 3422871587)) (lf 140200551866543) (lf 122060556427466) (lf 2039929))))) (node (node (node (node (node (lf 548871) (lf 25233924200) (lf 548871) (lf 548871)) (node (lf 11476983971) (lf 1187973) (lf 11476983971) (lf 11476983971)) (lf 1144019321196232862) (lf 123709890978005)) (node (node (lf 647175) (lf 3244303) (lf 647175) (lf 647175)) (node (lf 128105521160357) (lf 11275477032) (lf 128105521160357) (lf 128105521160357)) (lf 118210990497987) (lf 141302345474265)) (node (node (lf 47830433718291) (lf 3359035) (lf 47830433718291) (lf 47830433718291)) (node (lf 11879702695) (lf 119859250413626) (lf 11879702695) (lf 11879702695)) (lf 7315529805) (lf 66527500755017)) (node (node (lf 2214830101) (lf 3408225) (lf 2214830101) (lf 2214830101)) (lf 136351858360472) (lf 1531270608053633044) (lf 69826438324327))) (node (node (node (lf 73733) (lf 25502253116) (lf 73733) (lf 73733)) (node (lf 99517413499043) (lf 14630821978) (lf 99517413499043) (lf 99517413499043)) (lf 5033746499) (lf 53332690034719)) (node (node (lf 270353) (lf 3424537) (lf 270353) (lf 270353)) (node (lf 102816082665643) (lf 15302008932) (lf 102816082665643) (lf 102816082665643)) (lf 12101424440460528091144) (lf 6778806307)) (node (node (lf 18143619768341) (lf 3195205) (lf 18143619768341) (lf 18143619768341)) (node (lf 11879702701) (lf 117661971955796) (lf 11879702701) (lf 11879702701)) (lf 6376005711) (lf 16712016101)) (node (node (lf 2214846491) (lf 3359083) (lf 2214846491) (lf 2214846491)) (lf 104466222637210) (lf 1540282755446358086) (lf 17114718415))) (node (node (node (lf 1630343) (lf 17249067257) (lf 1630343) (lf 1630343)) (node (lf 56628003282983) (lf 1187975) (lf 56628003282983) (lf 56628003282983)) (lf 55531042086981) (lf 123710025195735)) (node (node (lf 82814444134824463330082835) (lf 3227941) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 4094009387) (lf 123155503644696) (lf 4094009387) (lf 4094009387)) (lf 8560262142083443769540) (lf 13134568224772871192612)) (node (node (lf 119309428007061) (lf 3293515) (lf 119309428007061) (lf 119309428007061)) (node (lf 33538661720085) (lf 125358956118106) (lf 33538661720085) (lf 33538661720085)) (lf 16040714439) (lf 61030076801099)) (node (node (lf 12819095707) (lf 3506547) (lf 12819095707) (lf 12819095707)) (lf 499757) (lf 123709622509721) (lf 17248919785))) (node (node (node (lf 630829) (lf 3482023) (lf 630829) (lf 630829)) (node (lf 26940786663433) (lf 14630838362) (lf 26940786663433) (lf 26940786663433)) (lf 8412670170696942895236) (lf 9371954918370892693662)) (node (node (lf 83418980840616371454885892) (lf 3178801) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 12684992677) (lf 136350717116456) (lf 12684992677) (lf 12684992677)) (lf 129206509478091) (lf 61029808365607)) (node (node (lf 10404369013426366930962) (lf 3408215) (lf 10404369013426366930962) (lf 10404369013426366930962)) (node (lf 4228276247) (lf 139653412798566) (lf 4228276247) (lf 4228276247)) (lf 8265082710607389065360) (lf 7315742821)) (node (node (lf 123705863954585) (lf 3473789) (lf 123705863954585) (lf 123705863954585)) (lf 516127) (lf 9150593986187843141784) (lf 811091)))) (node (node (node (node (lf 9518817198302440767492) (lf 16712016089) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 11275378728) (lf 55528088969251) (lf 55528088969251)) (lf 4228259873) (lf 121510733455517)) (node (node (lf 1302673) (lf 3391763) (lf 1302673) (lf 1302673)) (node (lf 6789194545579406164104) (lf 12483436602) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 127008023060679) (lf 141302345474209)) (node (node (lf 5838659603) (lf 3350935) (lf 5838659603) (lf 5838659603)) (node (lf 12819226795) (lf 128655343566906) (lf 12819226795) (lf 12819226795)) (lf 14832738507) (lf 66527500738601)) (node (node (lf 10805813403) (lf 3375461) (lf 10805813403) (lf 10805813403)) (lf 34638576115739) (lf 119311307415701) (lf 69826438324271))) (node (node (node (lf 1122437) (lf 210015244632126) (lf 1122437) (lf 1122437)) (node (lf 125905692598437) (lf 15301910628) (lf 125905692598437) (lf 125905692598437)) (lf 13624713411) (lf 69825498701903)) (node (node (lf 1319057) (lf 3162395) (lf 1319057) (lf 1319057)) (node (lf 129205167038635) (lf 15704662122) (lf 129205167038635) (lf 129205167038635)) (lf 114912455614661) (lf 7181459523)) (node (node (lf 10330320810210796666888) (lf 3211591) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 434227) (lf 126458065109076) (lf 434227) (lf 434227)) (lf 7449731147) (lf 136904835899561)) (node (node (lf 2080595991) (lf 3309933) (lf 2080595991) (lf 2080595991)) (lf 1548349) (lf 12617996332616565440534) (lf 131407411994799))) (node (node (node (lf 79791760533807327459983364) (lf 3162371) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 88859811084653856798556166) (lf 11275395112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342723) (lf 123710025162959)) (node (node (lf 84672462880915) (lf 3227943) (lf 84672462880915) (lf 84672462880915)) (node (lf 7315267629) (lf 136349643374616) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443769480) (lf 128108474179749)) (node (node (lf 7969822190145161576596) (lf 3244369) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 11363464594523139899412) (lf 139652607492186) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 53331750412361) (lf 13355929156955920744490)) (node (node (lf 14966841503) (lf 3408249) (lf 14966841503) (lf 14966841503)) (lf 103916399665325) (lf 123709622493385) (lf 17248919729))) (node (node (node (lf 1679505) (lf 3178761) (lf 1679505) (lf 1679505)) (node (lf 10920940888539839889416) (lf 15301927012) (lf 10920940888539839889416) (lf 10920940888539839889416)) (lf 47833655337027) (lf 193520556818464)) (node (node (lf 99516339626131) (lf 3375413) (lf 99516339626131) (lf 99516339626131)) (node (lf 1433647) (lf 116560312827956) (lf 1433647) (lf 1433647)) (lf 120410416439491) (lf 13208364209916567371814)) (node (node (lf 102814874558611) (lf 3539287) (lf 102814874558611) (lf 102814874558611)) (lf 170428463464486) (lf 5704933395) (lf 7315693645)) (node (node (lf 1008894837821472912) (lf 3383707) (lf 1008894837821472912) (lf 1008894837821472912)) (lf 4228341807) (lf 1558297154224275530) (lf 2089209)))) (node (node (node (node (lf 1204359) (lf 141303956054201) (lf 1204359) (lf 1204359)) (node (lf 55528357437477) (lf 12483338298) (lf 55528357437477) (lf 55528357437477)) (lf 1441185969645944864) (lf 1008927827197329564)) (node (node (lf 1433735) (lf 3227925) (lf 1433735) (lf 1433735)) (node (lf 8560118009301034123400) (lf 14228267092) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 8486466154191170060422) (lf 8302034753247350751392)) (node (node (lf 118207768879251) (lf 3506497) (lf 118207768879251) (lf 118207768879251)) (node (lf 16040583343) (lf 117661166649416) (lf 16040583343) (lf 16040583343)) (lf 15906513101) (lf 136904835916005)) (node (node (lf 10805813397) (lf 3506533) (lf 10805813397) (lf 10805813397)) (lf 11584834534455803985946) (lf 120960776315028) (lf 13503584176538449985582))) (node (node (node (lf 1105927) (lf 17249067231) (lf 1105927) (lf 1105927)) (node (lf 8412490009117514285188) (lf 15704563818) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 46734143692867) (lf 52232909938719)) (node (node (lf 1543675923) (lf 3391773) (lf 1543675923) (lf 1543675923)) (node (lf 129205167022243) (lf 17046839422) (lf 129205167022243) (lf 129205167022243)) (lf 119310502125705) (lf 59930162520133)) (node (node (lf 1261025489527668744) (lf 3408201) (lf 1261025489527668744) (lf 1261025489527668744)) (node (lf 483379) (lf 119861129461846) (lf 483379) (lf 483379)) (lf 14027448523) (lf 15638012073)) (node (node (lf 6375596055) (lf 3244399) (lf 6375596055) (lf 6375596055)) (lf 33539064504365) (lf 14430036119) (lf 16040960233))) (node (node (node (lf 7379382255801213173892) (lf 3227907) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 127005338427555) (lf 12483354682) (lf 127005338427555) (lf 127005338427555)) (lf 125907840311491) (lf 140202833862815)) (node (node (lf 46731190509587) (lf 3424553) (lf 46731190509587) (lf 46731190509587)) (node (lf 90673421238059478307651620) (lf 109962437656616) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 58829979623499) (lf 127558718357668)) (node (node (lf 1269787) (lf 3227987) (lf 1269787) (lf 1269787)) (node (lf 101716973625493) (lf 136354475212896) (lf 101716973625493) (lf 101716973625493)) (lf 14027448525) (lf 130307900137643)) (node (node (lf 53328528793625) (lf 3506553) (lf 53328528793625) (lf 53328528793625)) (lf 103916332548252) (lf 119311307448473) (lf 15638077617))) (node (node (node (lf 1417373) (lf 3178765) (lf 1417373) (lf 1417373)) (node (lf 128104447402149) (lf 15704580202) (lf 128104447402149) (lf 128104447402149)) (lf 56630687899719) (lf 123710025212121)) (node (node (lf 117108525703317) (lf 3506485) (lf 117108525703317) (lf 117108525703317)) (node (lf 7449485359) (lf 125356405981236) (lf 7449485359) (lf 7449485359)) (lf 981897982156300482) (lf 16040927463)) (node (node (lf 120407194820755) (lf 3490139) (lf 120407194820755) (lf 120407194820755)) (lf 1396149972701069334) (lf 6107586627) (lf 15906726093)) (node (node (lf 2885984291) (lf 3506559) (lf 2885984291) (lf 2885984291)) (lf 69823216705567) (lf 122610379350171) (lf 2089175)))) (node (node (node (node (lf 1597587) (lf 25502253116) (lf 1597587) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 14228168788) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 4765294659) (lf 1826911)) (node (node (lf 1695919) (lf 3227927) (lf 1695919) (lf 1695919)) (node (lf 58827831877675) (lf 14630920282) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453701) (lf 9445746396616225063072)) (node (node (lf 963853893275631750) (lf 3424579) (lf 963853893275631750) (lf 963853893275631750)) (node (lf 3288719401) (lf 126457259802696) (lf 3288719401) (lf 3288719401)) (lf 8707854109071898132676) (lf 15638257865)) (node (node (lf 14832345237) (lf 3424615) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 1761367) (lf 16040943791))) (node (node (node (lf 581639) (lf 17114718399) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 17046741118) (lf 1368103) (lf 1368103)) (lf 55531042021443) (lf 69825364418591)) (node (node (lf 1812127763) (lf 3244321) (lf 1812127763) (lf 1812127763)) (node (lf 1053944579064422562) (lf 109961363914776) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107668906181) (lf 59930162274341)) (node (node (lf 88520954912905) (lf 3162443) (lf 88520954912905) (lf 88520954912905)) (node (lf 3959840787) (lf 128657222615126) (lf 3959840787) (lf 3959840787)) (lf 13893198023) (lf 61030211084387)) (node (node (lf 10805829783) (lf 3359091) (lf 10805829783) (lf 10805829783)) (lf 4094124061) (lf 136903762043093) (lf 17248936169))) (node (node (node (lf 630801) (lf 3326211) (lf 630801) (lf 630801)) (node (lf 1035923583015338118) (lf 14228185172) (lf 1035923583015338118) (lf 1035923583015338118)) (lf 125908377215173) (lf 140202699612367)) (node (node (lf 46732801155093) (lf 3195179) (lf 46732801155093) (lf 46732801155093)) (node (lf 15906218155) (lf 123156577386536) (lf 15906218155) (lf 15906218155)) (lf 12175256455500821782594) (lf 61029942616135)) (node (node (lf 50031738707987) (lf 3473749) (lf 50031738707987) (lf 50031738707987)) (node (lf 101167217803412) (lf 136354743648356) (lf 101167217803412) (lf 101167217803412)) (lf 123709085556937) (lf 1071986469458493610)) (node (node (lf 6509830173) (lf 3375485) (lf 6509830173) (lf 6509830173)) (lf 516155) (lf 136904298930329) (lf 1071986469257216176))) (node (node (node (lf 253969) (lf 3293453) (lf 253969) (lf 253969)) (node (lf 101716705222821) (lf 17046757502) (lf 101716705222821) (lf 101716705222821)) (lf 56630687948871) (lf 141302345490649)) (node (node (lf 7822122132367603810436) (lf 3424567) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 4228243495) (lf 139650057355316) (lf 4228243495) (lf 4228243495)) (lf 5436448843) (lf 1908841)) (node (node (lf 981871590655615122) (lf 3277151) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614182553) (lf 46734814781461) (lf 15906676941)) (node (node (lf 6644097059) (lf 1089543) (lf 6644097059) (lf 6644097059)) (lf 140200551866527) (lf 122060556427418) (lf 25233924200))))) (node (node (node (node (node (lf 286739) (lf 17249018089) (lf 286739) (lf 286739)) (node (lf 93469629776035) (lf 10200743941) (lf 93469629776035) (lf 93469629776035)) (lf 139650795946142) (lf 123709890977997)) (node (node (lf 385055) (lf 3260687) (lf 385055) (lf 385055)) (node (lf 128104447385737) (lf 12080021521) (lf 128104447385737) (lf 128104447385737)) (lf 127007083520195) (lf 123709890961569)) (node (node (lf 2080579607) (lf 3391803) (lf 2080579607) (lf 2080579607)) (node (lf 12819243183) (lf 123157785346106) (lf 12819243183) (lf 12819243183)) (lf 7315497029) (lf 66527500754985)) (node (node (lf 4093911069) (lf 3440993) (lf 4093911069) (lf 4093911069)) (lf 1531963) (lf 186922681532436) (lf 61030076833871))) (node (node (node (lf 172037) (lf 2089087) (lf 172037) (lf 172037)) (node (lf 125905692565667) (lf 15033171973) (lf 125905692565667) (lf 125905692565667)) (lf 6644359235) (lf 53332690001999)) (node (node (lf 401425) (lf 3473689) (lf 401425) (lf 401425)) (node (lf 129204361732267) (lf 15435874321) (lf 129204361732267) (lf 129204361732267)) (lf 12101532526851584983048) (lf 7181492323)) (node (node (lf 18143619768329) (lf 3227973) (lf 18143619768329) (lf 18143619768329)) (node (lf 11879702697) (lf 119860995244116) (lf 11879702697) (lf 11879702697)) (lf 7449747535) (lf 15638241481)) (node (node (lf 2214846487) (lf 3391851) (lf 2214846487) (lf 2214846487)) (lf 855787295844155546) (lf 1540282755446358038) (lf 17114718383))) (node (node (node (lf 1122313) (lf 17249067233) (lf 1122313) (lf 1122313)) (node (lf 6912548903) (lf 10200743943) (lf 6912548903) (lf 6912548903)) (lf 97926090784102505085681668) (lf 123710025195727)) (node (node (lf 10134659219) (lf 3309861) (lf 10134659219) (lf 10134659219)) (node (lf 7315234859) (lf 125354526933016) (lf 7315234859) (lf 7315234859)) (lf 7969930299079227113608) (lf 13134568226422339960868)) (node (node (lf 101715631349897) (lf 3342667) (lf 101715631349897) (lf 101715631349897)) (node (lf 1387141674136125476) (lf 126458467762266) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 16040845519) (lf 61030076801067)) (node (node (lf 14966579355) (lf 3539315) (lf 14966579355) (lf 14966579355)) (lf 499741) (lf 136903762043081) (lf 15906709713))) (node (node (node (lf 9887797121271134814212) (lf 3514795) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 57727649128487) (lf 15033171975) (lf 57727649128487) (lf 57727649128487)) (lf 8412670172895966150788) (lf 9371950412022486253726)) (node (node (lf 86321931657363) (lf 3211569) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218149) (lf 139649252048936) (lf 15906218149) (lf 15906218149)) (lf 120410282221763) (lf 56631493189671)) (node (node (lf 10404369013426501148690) (lf 3424599) (lf 10404369013426501148690) (lf 10404369013426501148690)) (node (lf 3422871575) (lf 136355146301546) (lf 3422871575) (lf 3422871575)) (lf 5839167571) (lf 59930565189677)) (node (node (lf 123705863938201) (lf 3506557) (lf 123705863938201) (lf 123705863938201)) (lf 1040447) (lf 9150593986187708924056) (lf 811059)))) (node (node (node (node (lf 1204357) (lf 16712016057) (lf 1204357) (lf 1204357)) (node (lf 29140078338083) (lf 12080021509) (lf 29140078338083) (lf 29140078338083)) (lf 4094042145) (lf 123709890928845)) (node (node (lf 1433745) (lf 3522835) (lf 1433745) (lf 1433745)) (node (lf 8560118009301034123428) (lf 13422362641) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 118211393151171) (lf 141302345441489)) (node (node (lf 5838725143) (lf 3375425) (lf 5838725143) (lf 5838725143)) (node (lf 16040452267) (lf 136351925076026) (lf 16040452267) (lf 16040452267)) (lf 15906480331) (lf 57731139051561)) (node (node (lf 10537361557) (lf 3391845) (lf 10537361557) (lf 10537361557)) (lf 94902964506261946789871642) (lf 121510330671253) (lf 69826438291535))) (node (node (node (lf 1220741) (lf 210015244501054) (lf 1220741) (lf 1220741)) (node (lf 125906229469349) (lf 15435874309) (lf 125906229469349) (lf 125906229469349)) (lf 13624729795) (lf 69825498701855)) (node (node (lf 1450129) (lf 3195163) (lf 1450129) (lf 1450129)) (node (lf 102816082649251) (lf 16643981329) (lf 102816082649251) (lf 102816082649251)) (lf 128106595147973) (lf 7181459491)) (node (node (lf 1261025489527685140) (lf 3227975) (lf 1261025489527685140) (lf 1261025489527685140)) (node (lf 3959857203) (lf 128657088397396) (lf 3959857203) (lf 3959857203)) (lf 6375989319) (lf 128108474212521)) (node (node (lf 4228112411) (lf 3342701) (lf 4228112411) (lf 4228112411)) (lf 4094124085) (lf 14967054551) (lf 140203773485263))) (node (node (node (lf 79791760605864921497911300) (lf 3187075) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 96218610196643) (lf 12080021511) (lf 96218610196643) (lf 96218610196643)) (lf 117111478853827) (lf 140202833862871)) (node (node (lf 1220629) (lf 3309863) (lf 1220629) (lf 1220629)) (node (lf 4094009381) (lf 139648178307096) (lf 4094009381) (lf 4094009381)) (lf 8560262142083443753096) (lf 130307497435301)) (node (node (lf 7969822186296669536392) (lf 3260753) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1387141674136010772) (lf 125359358771296) (lf 1387141674136010772) (lf 1387141674136010772)) (lf 53331750395977) (lf 13355938164155175485482)) (node (node (lf 8191210140627843104918) (lf 3424633) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 103916399665309) (lf 136904298930389) (lf 15906513073))) (node (node (node (lf 1286277) (lf 3211529) (lf 1286277) (lf 1286277)) (node (lf 10920940892388331929608) (lf 15435874311) (lf 10920940892388331929608) (lf 10920940892388331929608)) (lf 56629748359235) (lf 1585320401457250336)) (node (node (lf 117108525670547) (lf 3391797) (lf 117108525670547) (lf 117108525670547)) (node (lf 3288719403) (lf 117659824472116) (lf 3288719403) (lf 3288719403)) (lf 129206509461699) (lf 13208337187768711561254)) (node (node (lf 120407060603027) (lf 3359067) (lf 120407060603027) (lf 120407060603027)) (lf 170428463464470) (lf 6107619411) (lf 7315693613)) (node (node (lf 1008894837687255184) (lf 3408255) (lf 1008894837687255184) (lf 1008894837687255184)) (lf 4228341791) (lf 1558297154224275482) (lf 2040039)))) (node (node (node (node (lf 1335431) (lf 136904835801273) (lf 1335431) (lf 1335431)) (node (lf 55528894308389) (lf 13422362629) (lf 55528894308389) (lf 55528894308389)) (lf 175926021586976) (lf 1008927827197264028)) (node (node (lf 1695879) (lf 3277077) (lf 1695879) (lf 1695879)) (node (lf 8560118009301034107016) (lf 14362001425) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 8486466157489772093574) (lf 9445746397716005191840)) (node (node (lf 118208171548823) (lf 3522881) (lf 118208171548823) (lf 118208171548823)) (node (lf 8781505959783715651750) (lf 119860189937736) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 14832738501) (lf 128108608659657)) (node (node (lf 12684894365) (lf 3539301) (lf 12684894365) (lf 12684894365)) (lf 11584825526706189451290) (lf 118761551593620) (lf 16040943847))) (node (node (node (lf 73735) (lf 17249067199) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 16643981317) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 55530236715075) (lf 69825364451407)) (node (node (lf 1812111379) (lf 3522847) (lf 1812111379) (lf 1812111379)) (node (lf 837765199746654370) (lf 92369177608216) (lf 837765199746654370) (lf 837765199746654370)) (lf 119311039013061) (lf 55531981545509)) (node (node (lf 88520954929301) (lf 3457353) (lf 88520954929301) (lf 88520954929301)) (node (lf 417827) (lf 123159664394326) (lf 417827) (lf 417827)) (lf 14027448519) (lf 136904835670185)) (node (node (lf 6375858207) (lf 3285391) (lf 6375858207) (lf 6375858207)) (lf 33539064504349) (lf 999917878962077846) (lf 17248936173))) (node (node (node (lf 7379454313395251101828) (lf 3260675) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 783718705347707014) (lf 13422362631) (lf 783718705347707014) (lf 783718705347707014)) (lf 125908377182403) (lf 122610245099727)) (node (node (lf 46732801122323) (lf 3457321) (lf 46732801122323) (lf 46732801122323)) (node (lf 11879686315) (lf 116559507521576) (lf 11879686315) (lf 11879686315)) (lf 58829174300739) (lf 129757741613220)) (node (node (lf 32437673631771) (lf 3375445) (lf 32437673631771) (lf 32437673631771)) (node (lf 103915996881045) (lf 139653010145376) (lf 103915996881045) (lf 103915996881045)) (lf 123709085573321) (lf 131407411765419)) (node (node (lf 6509830175) (lf 3539321) (lf 6509830175) (lf 6509830175)) (lf 103916332482716) (lf 136903762026649) (lf 17248690353))) (node (node (node (lf 1679517) (lf 3195149) (lf 1679517) (lf 1679517)) (node (lf 101716705222823) (lf 16643981319) (lf 101716705222823) (lf 101716705222823)) (lf 47834057990211) (lf 123710025212113)) (node (node (lf 117110136316053) (lf 3522869) (lf 117110136316053) (lf 117110136316053)) (node (lf 3154468903) (lf 126455917625396) (lf 3154468903) (lf 3154468903)) (lf 1053955576194228418) (lf 128108608413863)) (node (node (lf 120409073901723) (lf 3162463) (lf 120409073901723) (lf 120409073901723)) (lf 101716973658265) (lf 6107586579) (lf 15906726061)) (node (node (lf 3422855203) (lf 3539327) (lf 3422855203) (lf 3422855203)) (lf 8523341871) (lf 121510733373595) (lf 1892567)))) (node (node (node (node (lf 1597603) (lf 3113020) (lf 1597603) (lf 1597603)) (node (lf 95119098552483) (lf 14362001413) (lf 95119098552483) (lf 95119098552483)) (lf 5033730115) (lf 53332690034775)) (node (node (lf 927837191354318982) (lf 3277079) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 58827831861283) (lf 15033171985) (lf 58827831861283) (lf 58827831861283)) (lf 40136939708425) (lf 6913040483)) (node (node (lf 963857191877664902) (lf 3457347) (lf 963857191877664902) (lf 963857191877664902)) (node (lf 3288703017) (lf 128656283091016) (lf 3288703017) (lf 3288703017)) (lf 1695823) (lf 15638257833)) (node (node (lf 14832607389) (lf 3457383) (lf 14832607389) (lf 14832607389)) (lf 103916399583387) (lf 52232641470487) (lf 17114718439))) (node (node (node (lf 1122439) (lf 17114587327) (lf 1122439) (lf 1122439)) (node (lf 2751782947) (lf 139271) (lf 2751782947) (lf 2751782947)) (lf 46734412161093) (lf 105784551419033653416149022)) (node (node (lf 3422740499) (lf 3277089) (lf 3422740499) (lf 3422740499)) (node (lf 1417261) (lf 116558433779736) (lf 1417261) (lf 1417261)) (lf 119310502109321) (lf 13134568226422340206660)) (node (node (lf 119307817394325) (lf 3195211) (lf 119307817394325) (lf 119307817394325)) (node (lf 1482805) (lf 136353804124246) (lf 1482805) (lf 1482805)) (lf 14966972619) (lf 61030211084363)) (node (node (lf 12819112095) (lf 3391859) (lf 12819112095) (lf 12819112095)) (lf 4094074925) (lf 119311441764505) (lf 16040927441))) (node (node (node (lf 368645) (lf 3350935) (lf 368645) (lf 368645)) (node (lf 1384489) (lf 14362001415) (lf 1384489) (lf 1384489)) (lf 125908377247941) (lf 140202699612319)) (node (node (lf 46732801187861) (lf 3260715) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686309) (lf 125355600674856) (lf 11879686309) (lf 11879686309)) (lf 12175328513094859710530) (lf 61029942616103)) (node (node (lf 10404224882845128286226) (lf 3490133) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103366241058964) (lf 139653278580836) (lf 103366241058964) (lf 103366241058964)) (lf 14027432137) (lf 129758144315562)) (node (node (lf 6509830169) (lf 3391869) (lf 6509830169) (lf 6509830169)) (lf 4228341791) (lf 136903761928345) (lf 1153052362329948336))) (node (node (node (lf 385041) (lf 3326221) (lf 385041) (lf 385041)) (node (lf 97318121808009) (lf 10200743953) (lf 97318121808009) (lf 97318121808009)) (lf 98530627489893313900199942) (lf 141302345490641)) (node (node (lf 7822230220957683957892) (lf 3473719) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 7449468967) (lf 109963645616186) (lf 7449468967) (lf 7449468967)) (lf 5167996997) (lf 66527500755045)) (node (node (lf 1286173) (lf 3318163) (lf 1286173) (lf 1286173)) (lf 101716906541208) (lf 186922681647172) (lf 15906676909)) (node (node (lf 3422904355) (lf 139269) (lf 3422904355) (lf 3422904355)) (lf 105015844126878) (lf 999920078253801626) (lf 25233924200))))))
set_option maxRecDepth 524288 in
private def p2458782 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x1f8a695c6fd006200cc50c870f1a531b545164d27809204d2692cb410b7a2cca691cd21163a1c3c5704d218e021c0c56a4d1f8bb61a6a68ec5630d39346e11480209a33091c6264d178c3a338a68ac5630999344e3f18d1186121f62687c9cd0ff9343612782929a1727c4684cc890ff924de4dd89369a0f1d8c3684d058c3e19b2681c3f1196934065198765145533fe17a841699fb30ac4e64cfb92be33e63ff886713a933de1d6881e99eb0f9c4164cf398f2287a678c81b19df30844ee4ced8c52338a675ca0f0052009c196834b19d323c44318ce793c633961e1881e99c70f9c4174ce18c5232d466fcc010b4933764e8896699b72ea42d24cd993da258a658c2e506b9327e5f2898c98bf1bf438d8725188f28bc6098a2a987f08bc39486d280bf042c02f4c3588ea1baa02fc05f18be28dc0148027065a311a454c22f0e5221963b986d290b3149464f40618dae163c1af405f8202317c51b810700be287c3fb87f5145e28ec1f38a1f00c227fc0158027004a200461f89cb139a274c4ea8881110e21ac430886510ce213c42c89eb12b224dc454894912fa20b441781350f1e18740e881df0c7e289c2a98bf9143616e42db869b08d6158c658497793b225da02fc05f141d2dbe01580270b0d017e62f8107020228dc50f802b004e009440089cb139a2754435886110ce23e44f58959115204d40ef8a2700be16e450d858317f21fa45b7884714752dbe4ff89f907ce20b4417836d0a6618fc17f888b9302217e045885f1115017e0128027146e20044ea8867115204d40ef8a2713a6219449b89cd10c2277c4ac89cb10d627ac50f806100be27fc01587f514760f9c61a882f0c3a14cc3fb85b7145e11ac61f87851102221c4278859129226ac4be85530c7e12945fc8a1714362dbc60d87711035317e0858c5e99af0ee41c94cd58ade187c2f74cd382f2180a668c95913c22612667c42b092533363c7882a99971df403d48d990d22362664c7730fb923564e888d4998f30844c64cc5997a207a661cc3117c5304e01580291825330622e86d0997f1df43f14cbd96ee23c265dcb7712b532e634f86ea996f1a7c3774cb58c5220ba659cc9b11a532c62528a16995f22a44338cad93aa2002655cc21130532a6188809e994f256c3398ca590c6261a651c95f103e219c4f34ba1974227aa650c8ef1221327e293882a91df27844774c9d8e0a200a64dc9e1131d32665c488d0992f275464ac98b11512dbe37e86ff0e0e28ac5b78a0a9927117436a4c918f0a1bca647c60f191b11642c84c8b91f227b44874c8990c6273a456c9d91159321e1d68412990b07342034c83905e14cc4164c818116058444188af93b622ba63fc801184620ba63ec5a50a6220aa63dc86b13d620ba63cc02b004e31c263bc7a518eb156c3ef4c7388be01ea638c5670b0531be2c18a1a98db0ecc40f4c6b90ca235a634c7eb11da27b44de4c678cae3196278860298c7114c2c84c6190d2258262fc7f1143d317640f8c5b939a31664f089de98af21844ef881e98ab30844764bf98056009c5fc4c53971223b2628c8611335313e311882e989b2fdc1364c119822235a61fc9ff13f220044e5886b13d620bc4168533187d312e60588f8989327ac4164c47869630e661c88ee988b13cc3014c438c0a17f2620c883187f1e440454c3d869623de43488f69877256461cc861186f27344004c35908e20046128a3a9867219c4af4c318b06264e4c989bb12b930be4af8c2d931623d2615c9e112b130a65d988f2984f0ecc1c84c25905a308e4e58c2193da27aa60dc69f1835307e3758c1d97ca272a60dc02b005230663618c179796200a60ac4730dd5304e34f86c2982326ec4e94c0f905a30364f58c0b90d630264e58800919b2724466490590d62412603c029004e0d2a5fbcbf711ad301622e84ce9273219c49c4c0388fa169429986ea9803259c4e889f0925f27244974bff8d4e1faa5fec56f0c622fee23e85a497f315a42c14bf790ca274c4014bf590d6272c4014bf38f3e1f825f8c80317932f244774bef8ad2286a5f6c47d0d4e1e1c3754beb9166237e4db88de97d30cbc1dc834697cf0cb4123834b0dde23b45f2c9ed13312f8e22186c297c31a7c3604bdf865a27ac4f8886b10c623b448788fd0692104c092836e97bb24f44ec892297b71b5436985190efe01ea5ecc6d50da614642304bcf8a8a2f3a5ebc2b50ec12f5635087650e912f4e350876516fe1d245e8c9dd134b27b44d24bcf862a027a5e6c50f05ba01ea5e5c98f179327844e64bc7821e04345df4bc586da1bb45e1c8ff178326ec4cf4bbf8492092c5becb7d00192ef606785809777082436b4bb9819e0d2a5dbc3a5039a17f25dac1790bf92ece43289929763042c1b74baf888615fa5d6c24706d92eae2d3858117532e844b14ba790c223bc1a44ba590a200325d1c86112b216025d0c86b12ad2e3e0068219171d2e7e3ad876105d2143c03d4b9d8f321d6a5cdc8831733019c4298876972f21340064b9589e61d7a5c9c0df172300345c7c067109a276443a4b8d86da2e2e4e58b8993da23e25c3c88113b225225c2c4f1170719742fd4b8187e220b25bfc3c310392df6045885113b6220a5bdc88301152de640d8b7790c6278a5bac9bd13da272a5b9c42d0eb12dc607b859696df11745b6c22f0da9) (ReplayFast.packedGroup 6 0x1fcc1d183a515520ad42fb8179004209743ac88010ec61f143b989cb139a2a9443588610dfe1a7c4cc898f0d821afc1048433052210c4542846b1b3101861d18aad011e01ac15c82031002273443089df103633943b18765151201845524bd197a21d2a733c845075a357c5584e65815a02ac1bd85d71c75398e2b78dda9ca7077c6ed8e4b9ca619b233ac7630da5198e33a8663012202347258679107221143308ab10bea20044e688611c7b277c71e4e618202033272fc9cd1cbb21844ef8ce49c97198c54c8675016202bc3f68ab11c96396e3f087df1cb3393472bc76316f1392e3c1879f0f3239245548aad1cae1bf472689cb139a21ac430899913be1bac40d84751c95395e05880af0fc639563b18dce9ca733644c14e51933221ac4ee881a9c9f2ab43cc87de9c9b1bf44014e4b8eca2a443938aa49c931e7c3cc8aa90d4e2ab2712c71d0e4e2aa434f8aa48ceb198c33a8091011a199430286668cc7198c7128ab50c3a1fc455880b1015e38d437e87ff13962734435886113d6277c415881b0f061d8c3ef4e35816202bc71a4e478d3e3662722c3c31c71390e40f82171c8327a447b83468cc7389430e8091011a19e433185f51c7f2ad4047808d080e338c4f5886b13ba38f640f83ad0766386271dc0f702a538e6677881e9c6f20045584e358fc61f843b187831c67206c718ccef105538be336881f1c5b31644c24e2b8d4e1baa714c32d068d37962358de49c3f033c70f4e2781e20d7a712c06900da193c32c86169c47102c3364e21870203dc1c24e1f8866165a70ec21717c1386e606882a9c330e945464e178ec61afa70ac57f17ca255a390c0b10156123439085c70999384e0ef866c9c2303741a54e0f8d3e383612386ec9c1721ac4de832d0fd5314612387eb0dda31444df4e0993e223f64e888fc9c0f27c4702c9d11339380e10b834718522f8a700c9f51bff30cc2bf474592de26f44f585ed0fd620ac26887451bfb1e0c6e3c7591559219e30e8dc48ceb19d403680690c36191430c46758c3a02440468dfd156a199433a88671b8d37f603680690c36192430c4dfb92d6262c4804df992ca27844df4d838ace11d422185a5175215fa652cddb150131860ef88010cda2eae65289ce90cf2a540558bab015a219c0a88a811532159c30e8ddb12c621ac4ab89dd1bae33dc6f7486797562a6454a861d015a02ac4338a891b062a040a5837d019e2a1419687ef0fda2aa455a824707ce0db44818c611bad336e66d8dd69b07219c6f88a8890cf159c1bd837915022a1408585a712d6219c48087ef0fda2aa455a82471b0537c62b380dd1be137de2b38df69757040454a8a990ace18745d58ab11bef169c605cc0b12c52eae54a861d1bee2a240808a990ace37e454080dd175537e65448101152a2a642b380ad015602345228121065a031c0a9837d150a37e4480886712d6169a6fcc371048e1fbc5544df7815a02ac0468a451bee37e4558811f06f6054a6fcc1011532159c05880ad0156023452285a712c621ac4ab89cb0afe10cc08f815306ee200c54286fd0e22133c5484df782022a640678567175537d666c89ca9be71c444014df19bba375a6f7c0cf01ba0d6c5444ded8ace376a6f5c32d069133e667c896a9bbb37744ab4de39bc60d226a2c4431a8a2f8a6f4c7830fb9379e2b3857e9bcb1e0c3754de399b223b26f0c783105537764358ddc90c7259c4318ddf93e233b26eec9631bb7042c2d34dd98e16305c5f14dd78ace16026eac9eb10d6260c3364dd383aa19c26e8cc351551373e5bc88009b9b21846c64dcb8dfe2dd63f58b75100537263fe8ab09b8f2ac46e2c8011b87272c6e0c86b13d6338a6dfc4f70c0536f660b86c09b7727dc48bc41310d321a448b4db98f0a1baa6dbc629105536d62b385811b6732ec4114d8990d626f46c44d2783be349a6d8c33506dd2dde5bb89909b5f1bfc3fe4dad88ea1bba6d5c7850dd936a622086be9b4f10dc23684a69b4b15c44274da38c3a17ea6d0c10b1b3f0f741b74d9d886616626cdc7651039366612386ee9b2f15ac2b68b9098930f9c6244d95826623e647c89ed1141364e3508d918eca1afa6c7ca411402028406980db172136364ef881a9b170eb440e4d89866a1faa6c3c36d11fa361643189f11059360e1f383729b0316a424f8130974b076406c812e91970034465885193b62142429c853087a2e926bfc1dd17372e6c0454d7d88d616a26bdc10b0b5135e616782c9083135de08583709aeb0cb41b74d738eca2dfa6b8c78519e935be0eb83e5082d35b63b2881a9ad70de414b4d6997ea2662638c0dd18e1359e0ef86709acb0ebc2094d6390ea019a6b0c3c31abf354c40f4b7996f2273a6aec5671ab703742c04d598e16110c35f4bf3908e2ad25cbc70517e62aa2427c84f172d355e23a85a49aab35544ea4d2d815e34b26aacc330b01354e4f18d5190c6273c4004d4f81ba0d226a6c4431a971afc6a4cb791321351e22186bf1a8b264c2bf4d4381161e4c444897f1371350661486c0927b276449e43d5885a142c23343d387aa01d41e94d3f903e34f64ee886b13d62e0265fc561197d34ee28a85110da134e628b84609a6f2d3c2e18b389a6b34d458c85c3162934d62e385d9166d34ce38487030ac62c6a698c51708cd34be3cf8aa89a5b01ac03680b10f02)) (q (ReplayFast.packedGroup 6 0x2f163538bc49de7088c3694ca9808632a2778c3270f4e1f82777c02f0066165a776c569175d3bae10b8d449db316f42ca4e1d842e3b6470e4ee994f2027a772c7ed0fea2cfa771c69f0d422d82440c9d911013b6661483469da710b427b4e3f8dd6327c35f4df98fd637e42d24875955221d471ac7f3156921d6554895915622a946fe838d10ea2a843028a950ace38d437e8d1b1b9d38d63fe8e8b139a110c4f08a9113be206c38e8d1a90eb25645588aa51bfa028450086690c5238d43fe89cd139e27844e889df130e27c440f881b0cd619b46db8cb5030e0b4c3b2876d10b20c04033879310ea26c64ec89b09c6b209c37e884b1c6927ae197834692cf15fc4c986c292b30e344ac8605154237f44b385d715021fb47694999865a2ec24b3cee3071a37f43f789590c0a2a844cc8725155216747738a9108ea02c405780ad015618a476c87dd0f0636dc4f889eb0da227444f6858f12ce260c2d5866d0202077c71f4ed98ec61dcc556878519e236da4ccc59d154a2664554869f1dce2a4423a8ed91dca1baa773c7311d4d3b964ce89d113e236dc771c7ed15693b863b1881a93332aa437e870113313b663c187ed156a02c40578ed91dc21f7276cc7830fda2ad405880af1db23b863b18edf90363b764ee8edb93da27ac6764ed9900e1f7a76bc23d0ddd26667538a9090c302c4055846b08ea21824accdfd0fde198c05880ad00d201b454a861b10921a6c2ee85d915022a44554856708ea266455280b1015e1c943f187e10ec61dcc3c18aad0d4e25644f089651af525664ac89df134e26fc2bf858110461d2c3f5843f086a07fc1628d8e933302c4057869f08861c042bf895712b227b44f08999126a1bac253878300922a1439987e092c727b44b185a8999302c4057879719913a6e2e98e9a9dab32ec2bf495b93a2256a769cab5131318a40ef866d1312262c4fa8ce2932327444c84ed193ba31264f68c489d9f25ac4c589f510553b362bf87e906dd22964e888a49d673acc4f94dfd953237f43f88ab09d970f747634ec987ce3b1e1968e3d19c937f66fe8a989d8b1f7c761c78319e93b0605880af0ec61f7c3f187970e263b045564dfd8fee37f2760c76515493afe0c3866c9d7b1a9c3c28e0c9d7733245524eb986be2a226fecdfd155138f64f188fd06dd37f63fa8ab5071a023c0468407100227346fe89e10bee38f275bcc250ff9240e48c8902983f307c6d74eb587ce303a60fc69f183d3ace5e086ea9d6300740658dbe9d331bfc3828aa5152216ec74c4eaf83be19ca756c4751d5716943758ea9978225a2753c0b10156291404884cd099e113c24c4ea59a1620ba751cd0b1055396e4f88ce291af381c415438d8cc602c472d80ad00d201b430b869b10922ac41c686fd0cc602c472d80ad00d201b430b869b153a235c55280ab0e161bfc5488aa9099a211c235848d156a2a64319856f1a363a7e40d89e313a2259c2d24e3f82962a0268dc0b1015e1d8c3b287dd0f2e2ab21c6c6630162396c056806900da185c34d8a9d1a362a644248ab10ffe27344f0884713be2ad440d881f0ec60eb41c64d1b8cc602c472d80ad00d201b430b869b1c32198c72d806900da185c46b8aa5016202b434d8a9d1482028450087ff139a273c4f089d1108e277c4f88ab51036207c3b7876d078e019c43a89d907ce2204416882f0a6618e404587910fee2aa246bce5b00d201b430b86191c7e198c74f8ab10fee2aa474c88d71512301672f87fe91af2ac43fb8aa91d3202c40558a05148a1ffc4e689d313c226ec4ef88d71036207c3b183ad180a2a4422e84c70b2e1b5c24280f11a3530165548663180a3a8c2c780f70dae2a04104822f150a091c024826c9d47165c366835e980b2aa45028a45180a1b4436985b708ae08241178229150a0084123811504da01245404e998dfa1c1474c4dfd87ce27344e789e113a2277c4f8881b1ae220b43b18dfc9d430eb462e4e9f816202b4424869a999f1e0c4164c05948a02446028ccf0da13a76423869a9c7f198c0588e5b015a01a403686170d3638fc5f94e9b8e5630126c6c9e10ec6363274ccc05152138fe54c8a9d0c66209c2b78ce313de27844b885ef02aa38fa70cc84915611d166e18804871b18cc2b789cd139e272c4f089d113da25c44f887450bde20bc0aa83db071a3862602c0b10156301274bc46b0b493a563938cc09d271c943f14e6f93a626ec4cf8e0c9cb701a40368e6f1cb62a642dc8618985b08bc38c86d492bf257c61683489d2310cc2bf4e8f8e163a362218e8b99f615fa72dce6f00d201b472d8ab10b9e1862744c10b1bb60f9c743cdfb06dd396e034806d1cb61862742c6a10d813a0e1b486f09ce30dbc5e3836c910b22140454e5b953a39c43198ab51cde1a142e68e5a972f1bf45cb4e818f061e7c6e8ce491ba1396e54880b1015e39ec72d4e7f96f21ff273ec4750b5139ee3c1879f1c922aa43828e7988ea39de60f87fc9ceb316c3fe4e738e261b42738c801153a15bc4e589ed12c639bc034806d0c3217446524e6f80d201b430b4e6d8ade187c6ed4e6b8e522a12734c7830fbd399e0ef866d175620125fac9630e0a2fd26ccc673131f262c4c44061906e0182435c01d02f236fa430c4c7152101864228e67015e02ac0478a4500da01a45028ab1108e185c30d80610f32) (ReplayFast.packedGroup 6 0x118c2c84a45842e0d1a521c3dd082128d622b8a2589e610c250ac75905ba1d82502c2d9046527ee19a83dd048e0db4645841093db2dcc22f84f50eb1278610a8be093b70cb47c749d98e0638724e8c6ff183500865108020939328744e449c79452271a4e2ca391389270e51e89c2938328d44e049bd943226f24ddca11137526de50489b6931728c44c5497f945a25fa4baca0d12e925c650a897092df28944b7496b940a25aa4aaca0312a900fe016803e806b27f401a490d8046243204fc0311e7d015e016805680a700b40294055805a0152026c0a30099012e051804a809f028c027404d806e0132025c0370095013e01b804e8033006404f4017802e027a00ac015013d008653080209393297401049c794d200824e2ca790041270e53e8020938329d401049bd94b200824ddca51004126de5248020931729c4010497f94da00824baca4d004125c652a802092df2994010496b948a00824aaca430041025604a80208127024c0104045808a0082021c043004100fe01f8020806b00d4010490d93f6008204bc09700410106020802080cf2434033400d921a0032045c97f0115216e4bf885a928b25fc4a2487b936e21ea42ec9b710b9215e4db8856929f26dc4a74943936e250a439c9b710e5223e4e4888e90ab272442a48c59392231244ec9c9113922564e4889490e32724438457993b615e249fc9db127d23764ed88dc9187276c461489393b6224a46dc9d911b523264ec88c89133276444c48e393a2238a444c9d11111254e4f08ef8911b2784446418b93c2062a062c9e1018924864f08970920f278448348b793da22da48cc9ed12dd06e648c81b890ff246443f490b9232242a455c9191155221e4c58886923f262c4ba491d931625aa214c9bb08511fae4e387ea923727143f548e393821faa45bc9bd0fd522d64e187ea8af3254c2bc488f92aa15e2214c91f0851223648d8428911324742144887924210a216ac8e305a906e645b81b8831722d40c540c5911a031243fc88f0189022e444808a90f7221c045406790fe019a43cc87900cd217643d8066801b2174006485b90b6003242bc8570019215642a800c9c071c3c7014e3f8d3e38fa6a3c7011a8d2f1e01c8bc6977f00ec5df4f9390022d52426c02910993c1634f8f049dcf174c7734c918d4e32427a1c37d1e853cde1be8f36822300e40884321814e0c820f0c0a503c1038e01380e281cb009c072421b8052086a10ec0290439093601d824c88ff00f423f4481807a1202224c02b0891111e0158446809b0094026404b804a012a2a9c0a90aa515460548550809f009402740e1804e038279fc2d91e7d3bfe0588efe99931c4c6644d39806634e2698c0331a6112660228498892301142484495808a125224bc045092d124e022849288cb00cc2324057807e015a2b2c0b10ac903ee01780fa81fb00bc07e40ff805e03fa195c0af065507a605681e883db02b40f64053807e014a0f7c0ad03dd015601f8054979f01145e7411b8082046a08fc041023d0476020811c84b7010c12d42578086095a090c041024111860198460847700c411d41eb815a07aa12cc04304b10976021825c88cf00cc23344638066118a234c03308d108e60188238846b00c411a4237806208da119c03104653d060178f409da7142c76943d580660f527c8c22104560ae2426c69f0d521aac006821d109a27644604f8f8fce0cdc10d86c09f1b077c2094f8b833e186c7c4c07907b13e1e27885fa97ff13c43af49bf93c226fc5ff4f8589e21d627c1c5470a721f827c0c7db0a761f8a7bfcc0d19693df627887ab0eb1273e4e889cf1b5d3dee02884cc9ef313c42a449a9937626a27bbcf6510013dd66a98d9a9ee701440a94f7193ae20027b7cc0d1b6d3db63aa8600934f0d1c478c9d111e1220e4f089a690ef3d5c3c5808b1106276c43b881b0ed61da40334f6b854a0c5a7b4c45b0db13d9e3bc87590a161b427b2c9df13993d8e0e383a49ec315bc5924f5f8eea1ddc03d48819102022a7aec4e50eb13d6e16e82b89e4311d47904f598a2e1b5a715c4751c55112e25484ab083a112a7abc3cb103d3d5618082ff06d93d4e1fc8f518c5e20ba43ec06712fe21f27a7c6330ade169228ac7db0a2a1f827a6c81f18b225927a5c69f16552146428800c924f27244934f4985e60bc41b64f4785660e8a7a2c94b124b276c4924f438e6e177c40c4f418192063c07f4f3f840608e279ec05102913cee10283a29e730ae41d14f3780a2177c0a84f3582162afa799c051099d277e4f089df10393cc616c83a29e5f092435586ec9e5b1e144154f2b8aa22e1e5c3808a9e530ad41d14f2784120d1a790cf210dd53c962778430933f26ec3c1899f0de13c8e2b78b269e431f942d44f1f8ac61f8278ec9f110553c6e22d86d09e330eac1d18191173d332e3bf8cca9e2f022c44088e492572764495499d93a226743764f15866a0fc41c944039d0e35ea200c40301321002789c70508ea1ff46fa85aa9e23278c4c38ebf103d3c3e1fc863d105d3c363788d859b0a2672785c30f05713c263118c6085070a1414184ce9e0f189c33885230b493c1637f87ff183a1bba781c35d06b2066c07e4f0187662c325eccbd900661b5277fc5150ac9351e34f8d469dfb0cd477dc3dd06d93be64df87ea9def12743354ef5848e))) (q (q (ReplayFast.packedGroup 6 0x30844f583b506920e4c1c88cb5105a20bc10580b705f618bc0b088b11166225446f80e305461d1c471888f000a43043f88a96a18f241c1c95053865e0ee482950c58bd20cbc1dc8ce513c627744788c89120a30844f583b506920e4c1c88cb5105a20bc10580b705f618bc0b088b11166225446f80e305461d1c471888f000a43044008aaea187200453b50539eae278c4ee88f1120a414a860c62d0c5e0cbc1dc8ce513c62774478890518420d241c98391105a034482150bf9fe6038a85ecd61166142ee05a85730b4d42e600380e2a16f1e145b150b58a9a19c2859c5bd0bae2b0202fc027004a017c09850b189d61592857c45d0db142b647a8c95026142ae22e8590a153082c5c850a78ae602f42d350a588ae1642850c8b302c13e4e7c9908d15cd423e0d4866ca11b33944f18c8911e2256c5598a7b14760cbc1dc880113d60edc1da834914ba2dac104820b01ae2d7c3f88b410ace379c471843308461b54427872b1ac610fc5914f9387c242347c9908f2142428e722882ea14318f43f88b36a11f3e4c56e908f213a427e722882ca13b0cbc1dc879105f62d441c8871b1212242c47889e913d6297440e82090cea2d3a847ca9f14ce17a48478e45190542664568d62a11f0ee443d88b319ca0cbc4f189dd11e2241484c83929f270cbc1dc8f93139a272c62c8907184220741c8882d0ec61d0414c87830eb62d4a846c32f077233944ee890518420e44416882f05f6423c846509b8e8e0a8a847cce513ba3084417862d0c5e20b41dc832f120a0e4417d839313ce263c4f188f112b617a45b79097211e2a0c525887b16f622cc0b080df069a16040fa907ca11f256c84b882f0c5e20b417d8cb511e227ac1db83b504161fc4847508d8c5e33944f18c89211a20045725099865e0edc1a480d702c1425e2b680d70b01423667289e312b62dbc4f3898f13ba308464488f1065e0ee440089eb076e0ed41a48a77155e082c06b908ca12b2f0445a50938d3e380a63ec63b18f9424629885a499bf18ec66f8ccca11f297c54b908da0f241963169064a117036c09a508991022dec83e8d550afe111421e8d6301aa2142843c443210b41f474550838d4a1a8c42850818c52416a83fc78516a541f62b5856d10a141ee21986d4a0f3220444288550872358a83bc205056d41d61d7905ea0e7159c5a050718146029c138506f88861c3c836c57f0fca2f8a835c2f505fe09aa834c801139a30ac44088851ac610e442a90678ada035c6aa44398ad610e42bf4fdf86de3d547ef8110a0cb21643354beb82c22fac15150638886161a830c56b0d5a238a82fc0dd1f1a32866508348a0bb0aac3ad505b8ace169a82cc56711c50ede19783b720af037c1a45055803200540215053869206041c950518e9614043a7504f91ba2dea826c773208d412e3bd86d6a093012425550478e261b4a822c2170e1a2fc44f5504385f63202820c53f1da540fe4a485509aab3554400503d8f1a20b21dac32f076940ee1a5857d8fca15f4361503998520d2a81bc56b0ada213a81ac11106dd40ce2bb8854a0632a9c5378b9aa05f085c70f502d8e222c6a70fcc9b11de1b0c70f834aa0571e145c050298d5a409e2ba8952a04b09141208b7ca0470ebc1a450218a9619aa80fc1dd0cd9248e0ea8881124540763c28ea29f9f3f3c3ff501b8a9e19aa80cc6d50da20b9c11950179a76159280ac7ff16c50ed61da901384260d1a808c3e11f95403e43489f6a01b3e541f882471c123f2a805c2471f95402639286d2a00f2254458500587e20dba801c6a70f0a254c4f7882aa003115c2184fff87ea0fcc5cd4ffd987229727fdc0e310ae225a7fcc6fd0d813fde4f8833511c53fd607183489fe7225443c4ff193721e4a7f7c0a9014a19c24a7c8b3129e15427f6cb4f1672187c5a24a9d953a006400a801712dd3fae45b8c089fc311240068928884f109c29185810afe035c24e85031fc13fa64768a5c9fcf0cbc4a94fe590022d2a7f1c43d09013f8622489231256213c35584809fbf22744424fdd92a627ba498c6a50d461a7c01e857f1bae110c06b8481001a24c27edc4450afd3f663868d0e9faf187c5814fd595e2187c5774fd396522c9c30f8b249fa315bc2d34fcf939630847ca4fcd9f9a3f3c5a18633166d3f3e311862916693f365ab8b410c3e2d327e5c33506d93f26153875c9f8f14e42a184cc9f8b0f747e1c3b308213f0615a8f189f7f12dc25e87dc9f7b27144bf8f7513813eee08585aa9f732d7c3868ae69f6f332c03d845f0dad3ed61878313040d3ece15a8f5f0eb53ec67af87589f5f1c9c3684fad813a14fc3b08a15056d3eae3868e669f53150c29f84309f4f072c08f4fa58a8612626d5c6a71b553e7e7cf8fa396d21d945af4fa1838e05ea7cfcb691f2e2d7a7cec091011a19926c8cee31b213e6e1d98d9a9f3327044bf8f978d421afa7cac3f1105d391e5af8ae71c8e2d927c7c0990cc93cfe04b80930cc93be63de87c50eb1387622c84c69837113c2634a7d8396048202bc0ab00ad29e60858ac294eb165c0ce859094b3198c3058a5894e30b5c3ad4a6d81ee053252ac01b14a929a603b817a94cb254c37785a18b420dc2530c6d7140b080c5024a5d842e2fa252cc5f30c1a285403d4a5581e229461ae835b05ca08d2526c1a71101292627984eb0be6) (ReplayFast.packedGroup 6 0x2efc2b885a8a3d7247434f876d10f2358c42a857108f616b4443852b2392479e4a988fa82572d0408583c304be2d9434f8433065a2acc53d8a3b068e23cc47688f511de2ecc5c48cd9192a244436286c306e246ac1b7876f0eda1c04370824907ca475c027812b1732358c5bd813101a2213c2b884290a5616b2095c0d903b204aa8ebc3c310de21c45cc88e903b24586190841891b32d9434f86b1065a2acc53d8ae7048e085c3818c81131a265c5f28b8911b2391c376837104da11d423e8f55021e042c8b051d3865a0cfc3f78b65101e202c8e9837d15ce091c8eb83c3068e23cc4768c6b17822e241b683db07ba2c448f38b5f0d3e2764381876304d61bb418c91e98f061f6a8f3c6d52032089c50283a3075647960c883d8a3c7042c56751e183260ea28ebc209042e475a5d3cba711f5475e36a8b5ea3a7204456791d30fe22d04085832d067e1fbc5b2880f23b623b48eb8b8916660dbc2cb8a7507b643ac8ee91df87ba2c428eec3a507560b6c1ec51db865a47661e18348a3af159c47688f519b232542d4813108d611d402384cb164547561d282db0755474e06780dd0b2e2cca17bc2f703f20a828e8c3a507520c347ad51cf845e1b4a8e6c3c3042e471a71ec3e7065a38f45bf51cb878e076420c51c986de46ac1f28880a38f264447886c1238b1f9c1a34a49a2f6181487585fd149218028e1c1c103d1470627f8446a37f45b435f51bd9542005c00a89c6a3771a9419888e2971f08445c751b987921dbc40e51b78d4a0cc44a951b5807a2e648d751b3869230bc2c051b18386046a8d7c52f235b06dc5bd51ab86de0bf41b851a98ae211b42d451a781a20ccc1a44c738b2a165c0cf8c72a34b014426551a38d961b3428e51a18e1a1ffa8cfc4592249467600b80190081466e31b8ccca33315c442851978e4a1b428cac45f1ce5464e05480a309562a3a8c8c6371055463e2b485eea31b037461c4bc997920d228c5c1f505860a8a8c4ccdd0b5119d61048674a30f24244f883910e8220b28c2c9dd123217b28c1c90b13d14606619891aa2ff159c56b517d895e10ac2315179a2f22dea8bdc6050b29222e445863ea2f3420c45b5177885e14f424851759c0a33748ab5173985e160a8b8c475162545be0678582a2db2ecc45a516b842e09b28b4c0ad016237f434c5167a0e2085c5515165887e128a331d165015a02c4331869ca2cb02b4058869aa2c700f401c85a8a2c322048afc86d00994576033895092fb21ec5bd897d0c7e15a45cc915b887e15fa8acc5cd0c0a42aa86cc3e121b220ba8abc47522ab1bac3f285a4a2a70ef440f5151930e3c4480d8d62a29f10cc6f3514d85ea0bfc137514b85a220728a4c76b1039451e0ef8416a28b0cd41b78fdf0ada02d46aa51438d56090437650fba1f61d6a8a0c591227f10b489ec50b08c544ee8758598a2730f847c651379c5a19ba89acce914b944ce7168672a2632e640eb831d16f544be3958c92a25b21c443c512b83be038a886d10d09453d667ac86d70da61ef43938b7308c144a62b4857ea24f11b488851258b761642891c0b502212ee61048bb8a24316fc2ca511f85e609ba88ec3b9065e446e6748d4ea233316447d51178da61b5c3958460997b32f41a4511590d24352759c78f08e63acc666511388ba165a888c5710b49443e6728e2d0cd5443666c8932a217159c2d251099232260a883d0eb0bf9441629e84f6a1df43bc2fd51038ee61b42880c89501c543fe16d875aa1fb28143af50fb940a1b4a87ccb670d422d7287bc3e121eb0ebc7c650f385320e42878c049094d43be0e38600a1db13443ac50eb831e032407d50e9920e2442821c32f06920e4c1c880d70362410a83ac3e1065e41d2873c04b0951437e14c875a97572eac40043b5a1b20ed2163c3bb103a0b1c1c850cf8a9a11c425443b5876a2bf486790dea1cb31b44f4886921c1438e3b789e0a00b0cd480250e187c24352867d0cf1f29437e1da905315f5437639386d2a1b703bc0d050d989a627ba86bc5090ac943561d98f8ca1a710fc25550d19512005400c80171375433e5798629211b1fc457750539002237e4e684d398b231b21dac8df20a62b9c1dc8ce513ba241419783dd169a0e4c0ac815d211a279c4c7891913c632244788b5713d60ed41a4820b10022dac8698e13156629ec51d80e30fe2224444b8b41109e21742b784d30bd9414e46f90cf15ba2b6c1f09052a19f237c86783e121a233944ee8c21105e434e3f88fcca1a32d5467289e313ba322461087ff105e1c1c7e687f716a1433e46f83e120a6397c4008b4b20a633944ee8c21196a1fc459a50cd8332054a829c6232145003626f894700ce28fc0064f9389fa19aa46fcf9311be2d5c2f483dd19d2414a865c85d11660dbc862c1ad017a0582829d053065e0ee41a48ce513c627744f488fd120a21a41c98f8d016e038c44888ad06de06b40b0509d836e189c5bd4c818d3e1c0c36148df8bd2237c56e83e1153e299c19783b91ac22d5467289e313ba23c44828c2106920e4c416882f1906060405b909d0362320261ccc390691237e7c985e907c2237c86250c9802e25d2862d0a320a6292c541832f077218bc3168ce513c62774478890518420d241c98391105a02dc82150c1802e271246fc5e9065e0ee482990c519ca278c4ee88f1120a)) (q (ReplayFast.packedGroup 6 0x8c869886d10e2220423885a50b52149408684a3087e10d443c8851077e083c1a350578782415a869c803139a30ac1e190d29a53286401980310dfa1c2c69450d3900627344e988ef126e0d241a380d7140627f4011928f10a2082c107804b21a54a3e21a8de684cf0c6411e802d00621bf4133829114194a3631d84710b49434e5cc924721a54a2e0e8814aa5130f0c209484d867e10a4504859d24fa0e040098011001e271412f884c9acb0f746b2484da4fe287440089d710d2272c66c8b8913a62f044e688ef0ace10a4504832d067e280c4fe807100de00bc01680130022003c1ec83c306920d1c06b92830296074420984191af20f9c1f183e5147a1fcc926898b109a300c943c881250b239419052838b3a0cb40098011001e040409081c306de07241ee9281874a25c293fc42914121744777527d805e00b4007814f02a649ee0de8120a4f310f442a5277940627f492dc82f1906222a85ac5691aa9417e1e1918c8853003c0098011085248da6aec3d9074910a619680130022003c47a8429139123d61e1911a885323d41f283e3078610a45148eef24b6174c5108a191aba339a6c0c62721693576085832d140627f401188f111fa33748d3834706e246a40f98851213a2dec2388fba91eb003c0088013078610a451481df065a417c20989c91226496c47e8bb1144110a63f88a2102160cb41e18d5d0b9e176450e8a1901ba159c214834911da23d466c8c951b013576007801100260f0c3f88a21065a00cc017895f0b2e27224afc0dd12be357293ac3c3065a446a939cce9069137762b48d5d0c663772938c13111f20dc28b9c2170e1e45ca937ccbd103949b63c58880a4d70fe41b79269836a20ba933c76d1035499605b815ea4c70fe4083836ea4c320046facdf50b51497e1a2857ca4bb1ca436c52358c4620bc2f783db02aa0e92695c033005a1bf491a8d2aa28b0fc450189fd1002272c6108b89196a0fd44168c832289496e2de8eeea4b3107c26e525799ee0e9292ac90306e13a1e0858e871bb5486e90d8900a11f18ac8475253821e169a928cdf51bb549360098011001e1fcc926898aa49f197c2fd524d806600c437e86ff1a51492e67b835e9ea322dc4e543f587ea3d42924c417030e1042923c5031bcd49169218413030a375a921c1891bad49061fb8f55105948fe159875aa47b0f9c1b64c499892272a91dcc5910361ad661589530d6a15fa91cc801138948de6b089c497e32fc41a352358ac6133a919c70d042e36f2918c10103a20522917c1df245b104c915cd51122548a681b88c1043539a634f82471f9623ec47f8c9b18d624dc5e086bf04de12ac37687630632152c73452278d461a94427517388862f8c1a587e522e548964af8586a447091c13552218136124a90fc69910261a5290ec91b243724746bd4de38ace03746f18ddaa4330dec504521782a6053c0de81ea99a333443365215813a0ffa909c3011735484637781092049483e06f920d888a10f45c8520b99ca26ea904c8b713b9481e0e8866c9d571a9c75552058a7e1802901c1c103d548063b783c5104947fe2dc85949d0b086474251fd8ef61de403d51fb848e1aa41b8810d10a947e61bd91f781ee0d6a8fac07700ea1e028f9c3ad06bd47ae2d48ea99d521bba206c247021611d438480491af625a44b68c6b1156240c1378133081a0dca8f2c731099d474e23d847d16f9441e1ee91e706dd23662d4895312c904ae8e987ef16ca1fc45a0880f102204ac5af88d90ec61b4c8838acf041210cc196833f156a28f41bf83c3044608b42148347166623b422e845f08ae3364591807b138611d46bd80ef0ade16543068b4ca20f04ac5af880f11b21d8c3698209065a0cfc3f78b6506fa2b9c502824707860d1c4768b8906da0f6c1ee8b1107560e8c17291e4a1f705c430048d982562d7c8e98433067e1fbc5b287f11682203c40888d9164611d4883837d15ce091c38490fb215a266a8ebcde7166543ee37886ef0f061a9c5b4877321f5441e1e18475065a0cfc5598a7b14762b3c0858429166642b447d896506e246ac1b785a923523eec124856f0ae6214430e8b4d213a2d5c8bd8605220d42b61e189de91b31fc45a091d302562d7c22e8b330ace10cc19687ef16ca203c1e190ad041223641a350ad8da61dcc5b486a71bff238c5d2c9e3103923662b386e19bfe23d2214c56701ba257c2c1412ba3a610cc19687ef16ca1fc45a0880f10222acc53d869f11b20df456783c3021604ac214834911e623b45d98b8919b20dc45d286bf0e021b8459190ad23e6011c43691c90a3e47bc8f68d1516ad2e963f787f11682474c21988d906fa2b3c085832d078620445b2812b08520d244768b89235623bc48888f5192a336410c821104be2acc53d8a3b0eda475c8f98b2308ea35ec5d2857323d547ce3f787f11682474c21988d904be126c02790aca3db10ac24c50ad8fde1fc45a091d3086623641be8acf02160cb41e190ad069110a610c821102160f0c34f832d156629ec51d80cf01ba03640688b3323da279c48089a1104a46ac1b7876d0d760f9443c8b9910aa2dec2b8847b0dd614b4299842912d216b28f6c10b0d3e2acc53d8a3b123a47ac41289e3132223f435f837106de1b841f291ed23de2d5c8bd91f1969a15bc47151ef8c4e3eea8f6c91d0216) (q (ReplayFast.packedGroup 6 0x10a45048073093615941e88a0d06fa108e43985e087a30cfc12f8381102e1f820b1c7ed001e004c00883d112e2083c2148a09067e01c4037802f005a271440089cb13ae2e24434816308160f6c2118d5d0295108e0078013002227146438a211002272c5c4833f00e201bc1ec92828817083c2148a09065a01bc017802d06de0404867814a82c7321c510820f1452004c008800f138a20044ea898f139633645c4842914120cb419f840b143a058c12f838110fe108c1f1824306d9108e1968c871442083c5148801139a23bc1df905713962e2410989d5131e30ac50189fd00462dec8348b99000e08fc923836d06e2108c335487f8ace00bc01686271e0e48c482d43bf877e404a0b1c0130022003c4e2880113ae21a44e58b89065a058c1f18f491099058e506832d190e28841078a290026004400789c510022734477840b143a415c4e58b890426275c434816306de0db4086848110fe07cc854487f8ace20044e58cd9140627f401190690c4e16948e9847711960932240c3bf068e0da6164841082c7321c107840b0bc2126c1968a211452004c008800f138a20044e68a1d0ace272c5c4821313aa263c66c83d1140627f40118163021a0da421185a508d612044c591d30d56254a240ca29006600b439190210991108e40089d3178227346158a0313fa168c84e8de713d627f401184810d56108c4284481a49a1bba0b1c32d190e28841078a291002273447790570ace272c5c4821313ae33646158a0313fa008c1b8905b0b52187c84e8627115e22140b1892f10fe379c20e8bbf090121fe06b887e8817321c510820f1452004c008800f138a20044e58b89042633642148a09065a280c4fe85d5143221cc1f191450816001c2b9810d06e2169c2d4862708ea2334442440b9002275c43489d5131e27344778a0313fa102c84e8b7b0a9a19aa205c57b140627f4449840b1b023c5c8b0440b83ba102c7fa5161912615ec8b080e323b1458603183c122c1451619f825f0702003c009801107a225c443983db041e10a4504807100de00bc0169145020205246aec1eb037635728a2c00f002600444e2880113962e241968371048e27ae3f98a3090e7083c51480130022003c4e2880113ae21a44e58b8908522824196833f00de00bc016836f020227ac439825f07020524867c1d103d606fc0dd906693d70f040ee922c90e715ec1e18c8714420cb41078a291002272c5c4836f021a0db410989d710d2274c49b89cd11de10a450189fd069221cc20843d1990e28841078a29085228241968a0313fa004c008800f07ba0ebc1e889c9228a175c2ea89c51432200491689cd13a6272c4eb81dd03ae23bc49b8b8910d227ac1a48fcb06de104405a826110e7099c7a480e31122225c44088730096433a8a2c00f002600441e891179dde27221e8c3dd190e10a4504832d005e00b40098011001e15ec8a2927d07a228e41be89751d8e445c080928b1ac90f4619f807100de0e1c1e883af07ba321c5108429141200bc0168801245a272c0e88b892506052a8a2d291085228246438a211cbe200451c85df14320f741968fcb06de04342b383af140627f40118ce513c627744f4895b11e2238c4828869248a379c4f581fd072210fc21a82c31721321e2148a09002600440079237190d419e0098011001e104c6b283ad2501321e2148a0920ce045c107802d005e052c0dd81bf03a24a4c50e8a290026004400787f50fe228f44e283e7228a20044b889d7074a21a464352958b7e165a833c7f5147a0f9c107806f03d60f0c40f8ec713d221a483352938b7e3bba843c52f0dd5419e1078a290826075c208859d08522824196833f13fa00bc01680130022008c0078101029605242e585c90b7e0e044e28a19143a097c4009067139a272c08888ef1712226c1a3836d11860b240f98267210e087291bc5cb246d083e9498a3d001e004c008820f0fea0082949c00f0022004c1e184291412083c01085c5065a280c4fe802f005a0f9c948836f0202052c0e884131226243c4788c21069220b4641926b016a3f7a466c8cd04994a3e18a8406917b0acc1fd83aa841f083c45e927f8fda28f288bc3c3002601cc0188913122223c462c834716fe085c3b19117145922f645e84291412083c2ee927f143a0cb419f807100de0f9c1ec9291251e0db2948c3c318ae23ea947c0130022003c2148a090b3a49f41be8975048e08fc50189fd07ce434c6418f0f011626e45bd882d07860cb4017802d00460dbc941810d029621440e88413122641843c950d387860f9c19689f113ee428e47888fd10d20d1c1b68261109934a631990a2917b004c008800f08522824107859d0bba49f41be8975065a0f8c18e824306da23f4489884d87861042107d27f143a19a42148a09065a004c008800f138a21342ed8a191a52200c4e689cb13ae23bc5c4886920ae084c10783e31e92105c0f088bb117a21c48694213865a0f94087836e841f0cb493f8a1d0026004400789c50852282442685db1a52200c4e688ef20ae272c66c89d3126e28642b38a0313fa083c4378b7b08e216942d48525021a128c254843f086a012c10990a987860d1a109ca0313fa008c10990a8841f0cb493f8a1d0026004400789c50852282442685db1a52200c4e688ef20ae272c66c89d3126e28642b38a0313fa) (ReplayFast.packedGroup 6 0x4aa680d866b0cda15340c38b9aa54f18148ff52a5905a320c43f82f516f51b1e01580290d8d4a8e018833710a94a8603389af0ee14a7e07880f902f9481690285fc9287137c4a188b2a53b2a0400b8019002a26da94dc32d06d94a660cd80faa52f4a4c1b6836f048e042c56452939676402c581528b897a34e28cec4330b32077c40089d5192a033c7fa5111883a4442007c00f233947f600791fc98e7003c6395055801e41527dbc00f1f6d3ece0078fb29f83003c7e04095801e025279fc00f1e7d3ec60078fb094b3003c52c4093801e024a020c00f0081025e00780968087003c0214045801e0112665c00f19953c660078f189ebf003c7af4f03801e3c0a5e6c00f17992f6e0078bda80f7003c03d4b9f801e2e7a941c51908c54a06319882aa4ff175407d527d8baa052a93bc50b09e949360c8817aa4731a9c471523785b20ada918c19302f948661968bf0a35b14948d651d986b60d7c1bc82349d13159c74451738c5219aa5c7c445087a2e3a1b1c9cd13a6272c6158c591782308440d881f105a0624169857f0a0e21f44d6877124761f9c1b186eca28b003c02180450dfa1bfc8a2516183d21a628a2c98b222f1e5c37d50698d3e0854810906720d1433e2d4852f0b4d40865f089e1204141a68128b7b04d60b345cc5067848a41ac3765057835604ba10ac215204308345c8501384220cc41a54ff5821604ba67eccfd0b0528f62b380dd14793dc66748be89e931eb491f4f178092412401784a69e0f1ee434c4c3193c62dfa51ec70f088630c451e4eef88ea3b6e2b7861f0b4935760848d5c87bf056c1ef81b89abb18d482d4a0d80922832699c3af065e2762695c3c7103d321e31d8ccc943b15bc50e4a3d842e45cc3f38be294731e144164a318a9628b618c87dc945310dc35186c29443152c2644a1d8c66169a50cc8590aa528463c1875a941b11bc2534a0991ea1fa46ad4a0387d62e6a4fec633105d27ae2b7861f0b4d23362b385a8919717ec449c5470eb121fe0d481ab105d21ce6a98b7e902b2074178cc59122101be17e806e841f07ec0f9834680df0bc42084031867215b44a9402f8a46154a011c1df18c2004e33985250aa1003e0378a11005e00c48f9800e80231d8c7bb400f8026004400780231abe2712011c023005e00c40378a1110220d72039c1df00e301cc20940338ace1032016cc2b1bcd008e0378a11005e00c41078a3d07ce008c514835d06be0eb440f89e313d232244348801082628e40ef9218804701bc508802f00620d7c1d6835d041e28f41f3800f0022004c016833706721f9c50189fd0046207c4f189dd13d238146448c2110d22004641882d105e104c2088a3905ea18740d581d106f221243f7803300e22dec34d89751316214469985630dde11bc50c442982160dca107c20f00de284401780312495102e21e857e841f278c64488010fda28e2016c0130022003c016820f138a0f9c51e806f142200bc018924d06be0f461d6826798ba200a107c3e724fd00b60378a11005e004c008800f006200b447d88ff11fa240c64d8c2b1782244c4eb880114720d741af837906f60eb44ba89b70826104418e831f03a6077c0ec8a2900e234ac3f7898b006628b434f9117140627f401186ef0dda14c45bd8b99088a3204106907d0afd00ce01980310e4a1b52016c02d00de2844017803106be0eb4039cc57122100b61b6802d00e228e2016c36f06da01cc080806f142200bc01680130022003c018835f075a104c20881d1034e3d24133814b100a26dc4e6810b024a077c6158eef143a003c00980110042058c3fa92771479058e2b4858080e7004c008800f13e2322491c807180de284401780130022003c018835d06f225d412387ef146101be0b18a3d07ce01bc038887313ee21a42054071990e28841078a2902c601cc51e406f990e28841078a2902c628f431483e7085228241968a0313fa00bc0168023102a0f444008a390bae177c50e8a190ace01bc47d890111fa30ac477891d131e244c4f8924520b64a3480d8481106204040878b9902922dec0e88cfe80df0cb41078429141220540b18a3d00e20f9c037802f005a0dbc080814903a207ac0dd887313ee21a48334873841e321c5108163147a33b451443d182c628f41078a29190e0f445104815990e28841078a2902c628f40098011001e204440a407391fa377a038c163147a0f9c2148a09065a00bc01680130022003c4398099039206fc0a48071047a095c1b6837d12063dc44e2407190e606fc2148a09005a00bc0e481490132083c6438a2102c628f4514807100260044007807306560df440ac9c5084720041e8cedb139501ce43981bf08522824016802f0392052c0a481a30136083c6438a2102c628f41f38a290c520cb450189fd00260044011800f07a2286421185d706fa205450e897500e6159c3c1883113e227d447888fd19ba263c1df905706da4a3480d8243173521ce1078c8702c610a4504806f005e00b400781eb0242101c947814b02920274183831107a2108c40a807387a201cc50c44239432058c51e83e7190e083c21143d1990e28841078a2902c628f431483e708522824196833f005a004c008800f0062177c2ea89c50702287440082910ace272c3918c21171233644c5883106da1ba42d2407382c628f41f38c87041e))))) (q (q (q (ReplayFast.packedGroup 6 0x207c40d843308860eb43b18aa50da2205c6f74ca582ca02c40568ca50c3a1a644ac8165139a3164909856718562a042bf89cb19b2042c2d4841d0b02036c331859d0af6028450085e30936207c40d850705a6019c6c78929066e4cbe91d8448994b272c66c92130ace3292996c475242224ca5d3c0dd07860cb45d3931ea653217c4c08640a5cb042431e85a6a12314cc8484c7d99b2308463e4d1b948202841f483eb16f506e6114835e82cb4b949098567150216742bd80a1140221244238ab1156a0d8c40085e31aaa27344e589d701a6036c6158c59184215fc40f881b18da10cc28382d30ec621745cc88b302ca06e49948aa90e3a346c3688aa4a65329040508c8716f64c161f48791105906e6084863d10fe0fac0dc52e597e6484c319856725ca2a9470c8a410142280499452e5a42602b42f4838d01621674048808d104e199c34a86330ace15ec4248ab10bc6200439389cd260a30ac556857f0ee64b52909ca9924262ac442492e4a65727c44f7895b18b24be6683857ea4272a049098aa515322904050808f011a280404892f90c3a193c3228ab5153a15a4994c8011aaa27344e58c2b184215fc415843d25614be69958dfd153202c4056808f011a024434a85c115221c2c2218805139a274c4e58c2b18b224dc6108847156a206c3b6876f1ac24ca46ec92f922522a7297cca99015a37f405886950b822a442218c2b0eda1dbc3b28aad0bfa17ec279906318b219a40508a0101b6019c43e8951118e2864824821b03e225ac0bc92f8a6531f9435186a51b1e160a909ca811bfa2a6452080b1015a0284047808d1402024499485c10d2a18743278645156a2a742b488011aaa27344e580db185631644908c210afe207c40d918f0bda20ac41784ff24254ca69948a90a63313cc98c5329950215ec993808d011e024472a8a9926524cb454e87fb1bfa01a46b08a890bfa30fc1c2835b019203f2996c569100235544e689d3139603746158c5918d62a242bf881f103610cc21f843505a61b4436b8d8f0dfa08241178a85009209b40fe81fb116d4ca652080a1011e023450080910c3a193c322932915694cae6fe8a99148202c405680a1011e023450080910cc61a648b485c10c3a191455a8a9126532a742b488011aaa27344e580db185631644908c210afe207c40d918f0bda20ac417843f24270b4c0d7852d24254c9e1d68d5ea64b0eb4008532387662072990c3c508214c7e1f38bb0a63b13cc2fd531b816202b434a864506c62a6298cc1f112d54c5e19a8d9ea62b0b34208531391be1ff2988c17907514c3e3b286c0a61b110c548530b912a0382984c24110a94c1e62c8f56a60b15a44e689cb18b22484610881b260717b439f882aa6031bfc73f52ff8ec639fa97ec0eb0bc94bee3b28e7ea5f331b4546515da2ba154297bc94b0aa14bd670286eaa5e7159c75652f182f21802977c25d0521393e05880af0ec61d9472752ed8f322ab2975c8a5019e04d2974cc9b12c94b9e2c88a94a5cb170c33152e3866a42528b4ca990c9e45a296fc95311f62ec296dc56f1fba27f2753c363156a211c33148758ec621ca1b1c36315524b6c38992db0dfa0d8c43a8ea70e894b6e1b188011396308496d88751d4e338a96dc801139630844e68c5925b63a9c41587831dc24b7a970cb7b078a2e6296fc0b1015e1f7296dc801139630844e68c59016202bc40d876325b637a441552dda4862e6296dc801139a316440d8763071a18a45508605152a218496ac4330da1341e2198d0710353a9e05880ad0c3a18a434a8aa0818f05440a980c7024121862b38c3b0afd0d8e2ce80b101564b6c43092dd13a6272c5e08cd906c639ac5488ea7152a159c2d2846b0e4e1332735ccd91842290405880af0142280423a8d570b5645543f285730ae21e0c3c2878f105e1bbc55681b30ee6409473587dc86c72a941b192d515413a9e36d859d0e4e3a9a96ec59d25b61ff2430c59d25b61ff443089caa5b71b6c05880ab01221bf438292d3152121865f28c210c522a84046808f012218cc54e80ad0c3a02c434a8605152a159c31d863d1482028450087fd1d1627342198c2b18b221842c0881b103e062428382d317322dec3c886f125b30bf441652d7952a159c2d28e9110c14b563148a41014228046d789cd139627546448c591842263c788881b1b6e321c65a876f0eda1e448478b9aa5a303dc2ca43638dfe1ff405880ad139630841b18d170d290d8e4e68c5918561bfc36d859d016202ac0508a0101220e3440d86050ec61d9454a8aad0ace16042bf83630866110c3c18a9125a2131a969c4cd23da133a968c499085e1d626a0c70f042e350452e45a18fd2168289ecb7322794b3e5888ebd16194b360ce8d39003a03f2521c3dd066a290c8748390a5970ad43af52c386ba0d640cd92c2a5930d64963c3cd079e01ea962c35d06b21b4c36a819b0a324b0e174807aa5831bf443252bf85661ec43ad52bd874a0eac0cf82db00f548465f28cd922aa16942d5878f0fca15c42b99210a2ab2f9466c9154a5770de41bd8052a573247c4fa52b78cb605d42fe52b58a36067c03d50338aea40ca959c18d02f94ac649085ed231e20bc29681af016e0604180887b110a2dec45988552106057c19d8952a55f264447892ada38a1b0a955c5630b9a1a4a6d4c76d1b51) (ReplayFast.packedGroup 6 0x4c3435f4d2d80da2ad435880b1015e1f843cc8d2c80472a540568aa11c6a2aa40368ab5014228045588daf139a27546158c59131e3aec3b7876d1a562e644a580230886379c67f4ebb9c6a4c045544eb9865a0dc2034c0690bf938d60368e349d4f1a940f986c09d3f1e4474cc82d05fa2ee264cc371193209b273dce051dad392600e80fa9c8338e44164e258c52159c74f4e1ba3ca47b42664db5815a2a84047808d012218743118a9d1b6a17f2166c2cd05a6106270cc5050ce5371e16583209b6b13cc0344bb98d3e1bb24b5c6291d45198e3b286a11b361b041d6820906b10e361f3869f0e06091c6c286ec86c727c466e905a80db0d8c54283e7015a209c05880af00da198c3b2838d1559198e03683e7011e209c04684070cc62ab4350896b105a27bc62c8883103a1d2c1d683b305320e8c546496b904e02b405880af0f061e143ee87df15521c6c4254663815a0d8c542806d07ce209c05880af071b25ac3ee87df100e212a036c6b100d601b43b18781071a373c558438d86c62a143b18bb9151202b455083e712d60234047809118362a7441384070d6202c4057806d12b20e343f086fd0e361cc45548a910d3e353454a866308c630c640685909773085c196899d878639045bf438d811a023c04880ad15421d8c60d8a9d104e0e344ce881d13ba308467687f1153126761d683b31e522a324b5c7830f2e20b455489f10d3e1c0c123899c871b1d8c331880b0719198e4ac80ad09e617ec3f88f9c871b01ac11a896b14aa29441ac8a950fe2033c1d68db515310d8e05880af0156023c1b187830cc62ac439987dd0ec60e345448379052a2ee43f7825c983733c45cb438d87ce0e346184bb9815e02ac14b82010529198e0568aa11002272c6108ced015a2a841b187831002272c61089cd19361fec4138a410142280454c87f715521a7c37f878f0f22198c39a8a911b523d4c4408d5f078a0f1c6b14069811a01a45dc801b056a05ea5dcc08f00d625ac0bc82b6972f188c6714493885e124a331c0ad016202bc42587e086c70d8c75a8ab086c70f9c416836313e10e3647e88f112b202bc055832d25360e34331823d152a2a641488bb91db1198e05780ab065a4a6c5d8823d15020df414a438d91fa23c405780ab065a4a6c11e8291052a08241be8e1115010d8e66e895b0e6602b455087f10fde2a6455486290d3e0d8c3808a911dce2a542b38ddb25ae177c54043638fde2aa43f88a991c0a337405880af0156455c37586ed152211ac11e84cd10220a520b2c629176237ec7dd40ad8cc638640b28a9506c62a442e6838d015a02c434a8e1b0122023455a931b0cce18745cb848d15523a643a24b978cc6059454a8363152217341c680b11c36024455a931b21562a94055806d098e306c266843309ea1bf471287c50f7a1ffc4e68c9b0d7e1d946e34363972e2ac41b190531519386e423866297e748ac7e24b979092198a1b1c66317e6198c1b18e1893db187470d43639d6a198c70c838d016202b41b186950c3a3a9c7248dc515690d8e3318bf302ca2a542e88a810b722a6440089cb19b22e246108363155a1e343c58a4101420f9c7878b9716f50d8e3c1866310922ac473d8847156a059454a838d011e02343ff89cd18b227b43b18b7f103a2a241d68363153216e48ff840726364a7c1d249ed8f0627b40b28a9509361d6489e8eb90b720d8c54c4eb9871a059497349ed8cc621245588847156a059454a8783071a02443b98363153216e498d89ed0b2139ee05880af0dfa1c2c75d43638cc6211c55a88491562059454a8a4101420d8c2e88a811002272c6108b8919b20f9c787810b19062e5c1b982ff16f5346e2b786331aad33fe3fa8a98972f2904500810b23520dbc19b833910a1198e05880ad071a1a645cb8649156a059454a86630b9e219c5584b9782ca2a5433185b9153202340478091153a15bc05880ad071a1a6433385cf1562173454885d1150218745cb92510ff90e360b28a950c0a0e325cbc0b1015e2e5a664c82f0366169a652c5671d1505960b290e70b8a176c54c8a910ace3ae44e68c591a5630ac8ad8eb913ae21a40b290e70b8a2a642b38ca5156a272c63e8c211cf6048c3348a41014228049098cc910ba2e6444088bf1a36078467f882c9d733ae471b4cc9878a290405089cd139631646108c7d103a22043b7876b07d22a94556882d19921e44554521382ca3ae45588e7b024619a40508a011172358c8b4c1e1078a20047bb89d7059a21a420c50e7994a2ad475c8ab1016202b41b18dfd0d2a18746718eb9181a2ac273dcca5156a0fac75c8ab11cf631fa75cc1650bba21243314e7b994a2ad40b2808f011a024431e8639153237f454e85c5263532964238ca49c9302c40568a991bfa193c34a4def90da439a6c7c5ed103613443b18758994b45a40b286630bba2ac42ed8a910ace329437e8d8f15521c4c7468aa49b1f32940b286630bb62a442ee8ab122d2363c05780b10fbe1d8c37e85671a8e2a943b986cb155a343c6158c59137e160441180cf06820eb475c4d8f82ca198c2ed8a9122d211d465286fd0bba2ac43c18e491ced32968b481650cc6177455885db152202c40578e7b0fc105966528e3702ca198c9098567150202c405689590bb21a64548861d1b1e25946ed4d8f8ace30ac62c85810afe)) (q (ReplayFast.packedGroup 6 0x184e30980770c2937263f392a2842b00a410a4b8f80522e3a6dcc03d23a534be3b98f58995300ec8124ab58e0a3ab2558ca2f20612ab63be919493c31c0c4f04aa98a8e3eb2552c6a71b712a8638190e2953302a48d64a95807a46ba548c41f238104ae3f6812a951b0c2c83b44938a7a124a544c203246d2a1606591b09503008c00b80150032262a055c0eb019902360118ca880c3005c82a402380c22a440118aa50e4e0232048c01f0465023e4558960811b0244047808d015643440118aa526660f0c3b186d3041229066628e289403278c40f49598c4e1692390c3db105902c619a89be815728044f88c891c6e02c455480ab150a28044f88c89148223f44ad8023154a256454040b1940227c46448a4112b60184548872101622a62540c023154a01845488e9b152a091c99b8e93108a2ad42bf87e9247929060308a9100462a9437e872b1b9128065208a9926362ac40118aa500c22a4499988010ec627344e58c2b171228048e786d1150a10cc22e8a950afe1fd43fb87e9156a2aa4123923c94834c6c5588023154a01845488801139a30ac39380b1a6661d8c0308a9100462a9436880b108ba2a52500c023154a01843938a9092b310cc52040b180462a949998763015f4b546f34069803608a4781406180c22ac499b8023154a1c943698209011e02340488a8d13e223c403490d1015b0f0c7144069815a2a540308ab101562a1499b8a8d13e238144ad8a89015e02c40118aa50e4a1f743c18a01086615fc03487e51c1a2aa2056c061156202ac5428a8d13e222940568aa11cca2a040ef804912b12a265468a8913dd2a36030931b15612a260308ab118b2339454480ab150a1c240348aa892d7033c2c34069a426018699b80ad016202bc3fd80610dfa2a3442587e280c3018454c87f5015a1ff44e58c210ff64cdc05880af156a212c76240618ff602b45509337016202bc0308ab510961f7c3f187830dfa25aa030d33700462a9405880af151a1ff44e989cb1782336474087dd0e262aa423a8aad00c201a43774aad951a1ff44e98bc100462a94057933701623a043ee8729150a1c4c1238aa880d3008c55280af266e02c43ee8713155228040568aa1011e023404887e50d4e355c556861d0c3e2dcc3ad806915392a3699b80b1015e1bf43828d2f0fb901869999337016202bc3fe89cd13a631645e08c6d151a01843ef8ec10f0637426bfc1d71afd32ae65591729d27008c55280b1015e3a4a99fc81f0cda0b4c99ec87f25514cee311866a9cd71da45cd4db5940a0e8a500ca0100462a94520d3370da128060118aa514021c945584a0180462a943898db515322aa423a86fd00462a943949337150a39ac36b8209100a091c5208a0113a6272c6358bc11712336437786f10fca1f9c35386ab212241ac3ca91fb136939ae0568aa100462a94314880513a6272c5e08e6a9bfb16ac6008cb49b6b4cdc0118aa50e4a2ac43898aa90e522a142ce8dfd0dfa1b5c1048247189a1fd455a880513a6272c4ea8bc11712263c6da93398fce48f26dacdab155a02b455086ed0dde1e0c250875b0eb236d43354d198092346299bc76326654cd62e484cea667206c4f18c891c6e206c4ee8c21263702b455087ed0fe24c6a371c6e31b6d4cc61dc926ea6372ad46768a98a29f453c36a4d6b9cba2592055c023154a1cb405780ab1ad54c663168ccca61b03dc976c37706b937066e089dc9ad708bc6b5525587722072928c3b31eed484e3f78ab09c9f0f9c94d42cb859e0b2c1354d4d865a34b692a89a292b3256409a8133019e042c76c8a9880db1a7c6a6402380da2ad43f680228143080c11a402395624bb47278805139a4c34011406b8baa1652011cd2d24261dbc3b68765155a494477c8ab11c9e20144e6802318b21ef43e2875b0d6201ac40f8c6d075a2a3415a823506bd008e62c8c2b00462a0452080a1011e02345008091019e03dc0748a951a5616040b18d63206e4c6454e530d98b230ac64d802315024bb49288e4f0e3e1cd41bb8aa915221a7c40f83ad23ee2a545f184430412161c0678360a5db023c046809121a20f0c727826715614b9e5bf90d0a5af0ad43ad5251a42601b455a80b1015e1d8c3b292ed0fb9484e5588e7f1c9f2ac40368ab50dfe1fcc5544d2d9c9e1bf46964e4f956220147278b78a33b03dc1af4ff9a1a23d961e18f650ff93b5e1e191cd174938d61bb85d501ee3dca011ce351c9e35240114e4f80da393c55a4e3580462ecc4e98e35155201b455a8daf108a2ac2011ce3515521a7c0368ab5015a2a8476b8ff9108a2ac437f87fd13ae21a40118a8d19ff0f7486a4023804601b455a8ed71c6a2aa434f8ff9108a2ac437f80ad15423064030919d19fd3fe60368ab51c9e3fe46964ed7841238d4554812300da2ad40568aa1148202840ef87f50fda2a64558810b0dfe1ff44e589d513ae336464a8869025e35e40678ed715120d741af8385075a097c91684191dce0bcc1f288e51102439e23e91ee9daf01b455a87ed1c6a2aa455886ff0ffa273462c8b7f00da2ad47278845156202b455086bb0ffa275c43489cd18b21db43b781df0142280410b83c31eae3b5a7cec1df07863b9e209841905e60c8276bc41308322e6417988e706413aee62c8d6c80472a5471a8aa90d3e01b455a8023108a393c69686fd0e62) (ReplayFast.packedGroup 6 0x645c68bb1285d4d7e1ff8019002a067c40089cd18b230ac0c9807502fe01dc01a8955121a4af41d483db057250c49f887f5004250cc30689c91bce20044e68c2b1bae159c4e58cd91712316440f881b19ca0f1428388791ac622549af8009083a35ec070543389ea3b849c3543180ea067c0c983a9057201dc95e83db139630844e68c590032206c416882f0ec61e0c30e875909ea209c03b81710bfa101c95e542f93161fdc9f3542d977e0db2a15c1710fe217f432d85b30b5e0054860942b080e0e92a15c015007e0eb49638197033643442ca814b065a27248c6929ca8530ab4a13c0772845509628d8758a84701ec2758fb0a8431d6c3ba8f5f283f4b1c9b541c38392070c1d5541d8622101aa0dc1c301960482a0cc4750ace128c49c891a9ad31bfc6b48bb8a82f220c4cd41d583aa19b40da8132a82b09143c486eca7e3005c9f84ead97c6425c2c38ead0afd504e9028ed30c0130e62cc80cf187150463ef87d906060b5c394832aa81f3ec47af913ca81b379c2bf856916694d061109340a81705dc2fe4d1f8ac6347aa04c72927454ffe2e693fea80f0cf445b54058b7e4b42a01c86f0095500607b9294a7ff1c5c9bf53fd877249549fdd18307254fe6456815e81f7165c53a80faa7ef13cc3ac53f381ba49ba9f7d3ef27e54fd618387dea7e707342a3831527e3005400c89c2a7df151c0e68315002d422e0ec908aa7db1f843ec82e306554fae4628878a7d313cc9c553e78032005400b8020805f129c01784aaa7cb01ec22f8590992f01244028c97026131360248c4ca7c717449c98594a7c3015c0a781490d2217829bbc64b26ed4f7e3ce93dd864e1f729edc5671bf149b63c6926ca2cb491c8b24ab58f0a1a9c55a4df58ace37d43fe53d981e60d6a711ce2319694f5e3e987c505d523262fe85fb02e213ac03d4261878601bc20883470902098412688c90439427e1f386e5213d4f5647e88e30d5239c28e1c69d23861a4a9e9c2db05754f461cc839506760cf41de83bb17214f3e11186d4a79b1e1446b8daaa797437c1c84c6994ba1a7c63453c998da2c0a9e3d05316054f161588016a7871f4434b4c938e5e324a9e0cee10eb54efe1ac8e2106bd2f463508d9b0eca2f426a1c82d1906350a98ac2d326290da61678368a77b0cdc11f923ca7770aa41d153b98f361e7400a53b781d601aa95ad2b515be1c1c5ac52b58dfe1c34570402380464ad295dc02325754af601192bca587008c96152c980464b22962c023258947f601191fc98e7008c6394fb780463eda7d9c0231f653f060118fc09f63008c7d840178046005a00ac0230029006601180189997008c6654f1980463c627afc0231ebd2f360118bcc97b7008c5ed40538046014a02ac02300a92f3e0118bce80f7008c03d4b9f80462e7a918c1c524613fae2b38feaa76b15ac2b68bbe971b1c1c1238b8d0ffd4ece37f821917c20b4c1a353b18e3a1e8424586faa75f008c03080150032005c02286faa75b1a7c37f86bea757008c306860b00f54ea60cb91f682af21e40ab8884a61f1a8498753a785ce0d7a860c02300324302774c0230cba197c77453a58eca01b29d1c023045e473c36a851925854e865f28b8926fa1f9c1b8539f848e2d429cecc0d13f94b1e01192c6a7370b949ccc19f07ad432617893229e0f19ac80f915c8f6f1edc7834f6380460064864492383263b12338c1cd1ec5112e22589230ce14e5e239854d0951443688685a8a72b16542cc85cd08c54e4e011860f0c2201ea9c8cdc910f14e3e7038bb8a71b182c300538b8ebe1d6418782b6a713008c00b8015003225c29c3c83d0eb14e161ee8e70a7070c3415b5381833a0d6a9bfc02308ba42ac36886d514ea146c173807aa6fb091c38486eea6f714f421784f4a6f3007c27782b8a6ef008c275807b0c124dd60b585fc9d8b070c76253738d2e1f2c34a5371832a07a29b7c70b0886128a9b6c18917314dae0b883a8a6d30ab43ad53678dfe2bda9b2c73509994d8e3c28af89c6f1cd471b48c9919223029b0c2470492086a9afcdc906da0dbc4a980b503fa213a932c5f10bda06c4932535d8e6a1f8a9adc23d17714d662b383351ea1046608c8092a6af072406653558ec6152c3ec53538c52360c2b389f113de27d44ad8cdd18b2263c6f38dd70b4a206c40f9173088a062423e876f22b9386e70d935180460a24029534f8a6a435a9a6c11301254d2e6e0881aa6931f6c9a3c2d706554d16061815ea6872e046779322a68309441494e319c6235b299bc2e507454cce23a87851c7d4c6e9918cef1f294a8e3c2838ca46f308448c882f105617b4180852d1a85484e23a87651c7d474e22191c188ea1c0471f51b18ace351a8d7c7310bb213128d6c33515d1465628684f6a1c7187c33550778ace4156904881aa0632c2410b8ad2a04b07241ff4fad8c0617ec0c9817a9eb301d430d4ec5819605ea760cab919fe2ba2007c023002a003a259c4b109661472756c56b04222e4a6adc3d50c0617ec0c985170c3533460ef8cd11ab53a6e0cd83d89d27159c6fc87eb08fa11ec4818e709d0b132c266851108cd3a0618382949ccb10cc2654e3780a20a526f1c31300c123d647a8ac080c3008c03044278fca109a498c567126101b6380806c9ba30cb46f14d918e7636423b3c7671d091856011818f00f5))) (q (q (ReplayFast.packedGroup 6 0x17e02f8a06a9f7520c5818aff16162b4c2068aba9f333e6442094ad0cba1924a74883927ea0ffaa7cd4831606376c55d54ad81363b4ca4b5479a95a51e45988b0f16ce2cfc5b18afb065e159ca7bc6a71fba28e2a56cb3316222da45a08b6515fa2dac19786a71fd5315682f947916622c3c5b38acd16c62bec19783b9147231546a754798ffa272c6448c2128b320b46739362a0bf2ccc5888afd159e2dac197905e9f3317f42fd81c5242a3b4a76ccf991db21bdca09817929de17ec30e839d02e20e84a5e83db086653dc203928f013a0c1c04a844f08a601ec17594f928b21fbc10486fd0e6651e411b54598412187437e94590c3a1bf438f94aca8b35164a5054ad841252b2a7cc64529d21fc4a2954f7907e17eaa77ced3085a025a818d03115d14d8e9b18af6a6672d745b38b21167e2d8c3b29332a99f2d7c5a08b231f462d9423a8e3e9db33e64a5e94cf080a0c5418394ef013a3b64a7a941329a645eaa7ac67b0cfa1f7a76cd4e90cca1f7c4258ed929e7534ca0954f196122d7c5a78ac7297352e47ca54ef813a3b4c2fd54ed88561242a73d4e90fbe204c42554cf9f32504c0e294d329ce197442088390c9253a49fa8019002a05ec03b94cea9d70ddc1ad54e9897214442b254e79f32504c0e294d30bf6142c21694cfa91a118aa2bcb5f16d21a84a2b4f998dee533c7cc83d5292e52fc398873308ca11a400c80790bf6151c40394e586561f7a7cccf9907b610cc37e94d907aa17eaa71c7fd29bf2f2c6c84f9987aa525c21986fd1706006400a8465138225fc3b28f991766274c3fe87312181533ea6783d507b60c541fd830729be17eaa70c8fd1ae9537ea5f843329bb187437e87df100e535aa67d4cf07aa525c20283d5170629a63008019002a29a423354db88ea4f6aa6cc61d29af51a441789f113de322462c87fd16ba53566b68b66a99f0f54a6785faa9a70324a4854d18d7e46fc5d9947d2905533e1838315297e1f7c41c8400a99b2d7c5998b2316ca3e8c03654c588ca11a400e8a68a97f12e42888468a96b14443ef549580ee01e41eb46f78dee52f400b9495296a5294a5f54b58d9a52d2a5fc6f7297a005c1838315298a52faa65c3c315e953265af8afd15ce2d947d194c7865a0f0c4ec54c5803e201ca6054c3844a0baaa60c7310fbe144423154bfa92a1bdc76985fb0c3a52f400b83fb07b610cc37e94bf2942527e401949f139631ec7cf54bfa92a1bdca5e8017296a0fec76985fb0866082430e83db0dfa1c7ca56d4ad296f2d745b58b67105e331c98754958dee5254a5e8017061a0c54a5b845d08be1d6c76985fb002e10041838315107219242b287dea97b0734a5dc1c50bf952dea5294b6a973403c870547d93ca4c8aa2cd44528b220bca3e89f0a96f0264a4a801b296e12f42ca9491282552de04c801f0036118c03b817b282552be183831528a5525637b801f292a52bc36694b5002e05dc0e685ff1da613aca3f54b5862252ce1578206a9630fec1fe8016a95f525437b801f08660f5423285fb0e3a1cc40e6801707f61cd437e83db2596528430e94ad9d4a519e5af9467293152ae56f8b5916b628e47038ebca93346845735495a9321c9ca4a54a9900a2c3aa53cb8d156d529618a830d0eb5528e5738b65171a2daaa4ac01f08ce0f5403b9494a94351ac5b5549f931a2ecc61089d3105e52763ff8b6aa9370c1c18a88390fbd526600f846100ee142ca4ad495292f07340e285fea92b006c0bd8600a92702742025491831e05ea6d6cb4116ca36b459146f78dee523e04e809b07fd523625e8594a9170cbc66b4cfd99fa1ff2a44c6a70dd9521e5a88b0b15ee43d45645485965e1a9c596539fa73e2b72a41cb030ace2c02a40c7fd16cd51fe3938460a8bb19742ff46f7813a48141d086f70d9a1ca438994468def007c37b873108c6142ca2e5479a3f251eca3c944528fb264470286c328e551ee5918ae716d22d7c5a08b65159e11d46c8824702164e844c6547993e220baa3bc9911c0a51cca3ad4451c4151ce5ad8b3916b22c6ca38c475154938863618d9115f2085c57146f78dee3884a27546f905a51946c8946d99ce2be2a35cb6716ba2d8c51c8cc71b2151a65b587fd28cf2f2c7cf50b7a16e2d9aa32cb5b0f0a2d62710d20502e2026c00f865d1706138c29a8463097a130439a87f51c42518e42386929c4301ec0f585951c42031c87582252591518604e9454a8bf2dac7458b328def517c37b944ea8872dac57e83c324591bde393865d0f4a510c37b5457a8ae2bf2a2fc3d528bb2e0ca27545b8ffa2d72a2ccc1916bd515e5b58ae716be085c60c54558656514e42587dea8a32dac5738b5f1f4648cc57e544f813a026c203544d848e4f32a25c37906b150fea1f8b38a8932d443148b3a9d571e14755544784b6081aa22cee316b61a9c5ac51d7a3ae2d02a21c6cd013a007c2fd85fd0fee138c1d08461040e1cbc12d5441967e18a45aa543f8c522d3aa1ec35906be0ddc07e543b8d423062a1cc32d17191bde366801f08c2142c28885ff0a920e8424a86f7040d50de47d89cd0ffa2b344cc8b3ea86b1444230543382e2066c1d454318c0a17342b1917b26e21a52a14c827002a00643c1878513823c64a1482ad00f64eaca15535f80ee006400a81931002273462c935f18da4af44b8542f802a) (ReplayFast.packedGroup 6 0x2ffc39484050dee3b64aa783fd17fe117402b86050c1a07ac2c785170d9a3e1c1c081530fea4eac1ed86fd285e2bec72e9436a85f1bf4202880513962e241fd871304b61b3413383ad285e20fca7487d50a6a4a2c175542f87fa0fec1ed8837107a504410383a902f2025c4ba89bb065a50bc4db4bff8dee553c30284050c1a0ff40f583fb2756163c76c851707b610cc23184c10fea554417282d90e6a2ffc1ad83a9070a506c93e55518fea0ff41fd83db1f0e2ffa7bcc65d0f5e3de25ffc6fd0e3a1cd41c081532aa20ab45ff87990eba13c400a90d115023d8ca1c89c4aaa3554459f8afb159a042c76355518ffa273464d947516b22b7ca1c8af4aa9f1bdca9fd53d1a614a2e1d08602a04b07240074ed98b124a2a202c405080129a66db8b02880b101453486f7204a1c9476c54a78766529c67250258be621043ac4ed9880a29a437b8ed9204a1814a9e522f99ca2bea812c6f7080a3b643fa8a692a7e11742c785892a9e1ca420294a507b61bf402b922f070240940a7554f8dee101476c953f2756163c53484050d9a1e643ad954d85b60d7a76cc01d09e63b62aa5c3b5162110162028400aa8b191c33c867727ea006275bc60900f510162028eb7039a192441c865d003252bea7493f4880b29a439295450dee54fc3028eb7039a52bcaa286f72a7e181475b865729d2073420255458dee54fc3028eb70cba53a441c81cd27ea0ffaa8ac0952a29451e597954516653ade75b842d228e1bdaaa4cb31161e2d9c59f8b6315f6159c6f386a7065e4602aa3c9e313ba322461087fd105a2daaaa2ca391659550e0ce819f06bd524e04d94929d6f3adc2005541984637ca90acb0302162aea75bc6f72a7e549c3028eb7242a53a275bd5271d6e0ffaa9fca690dee54f63938d38aa772c04a418e8aaa73207c80589e2aa6f151c00c4a6994d210025ffc2ab17fe005aa53d183072148bea538b0715762c3c57483c3245d529e1d9881f04ce3164a1b8afa94d31bdc53485170f322dcc233858f27564174a5283ff204a07140668092a90f402c48989e3290e54d43ff94a713962e245d89292aa6b31b4587553198da2c22805c8fd19121ffc5878ae520162d8aa57d4930cc91016a578404a7eb0c549fa4a6994d21002a92c5b71d8a180a534c6f714d2181428b84330dfa54940e6883910821974a74953127ea0064a99c73108c554c632e8841107207349fa952f9dd254b600c8017002a27044bf8765182e3e5aa92c6f72a4a00742168ed8aa4b549c37b851708c654941ff552b84ce2d745878b672a531d94a3e8bb31b21549e04d81c51da6180aa92c4b91d6f0c5418388370fbd29a637b83d5297e34c400e8a690c063adc2005523965632945ae5521932a2ecc61989d32a3f1ff45988de7167d451e00e8ed994d2180a75bc1cd1072210432e93f5003129a60c981c502f51bde1ed86fd0dee3b645348eb70d9a52948a38457297a547ca919519012e5482a91c8c90bfa0ab41ce875b0f820baaa8fc83f11920ab441e875aa28f3adc3939147039a3b6475b94a52a3e1bdc1ed86fd2a0a1d642a380192a41547e41f9147a8fe3ada7c3d2c706bd3ade8a38f87297a29a475b95232a323b6437b83db0dfa547c22787312a35547e89f860107421d7a8a3cf87297a29a475b95232a323b6437b84331072210432e864916e61d64a74913f0fe612f4540897f0d3e547c4bf83db228d548ea528ed8a707434c6714eb7a97a29a476c86f7263a2ed446485fb055a44fc9c18eb70eb5545e4e988009d6f270c04a809707b61bf43c187311d6e43029c1ced914d2232489ec2ad17393e1e5348ed90dee0f6c1ea949725e217ec7c387591082151c00c861d0dfa119439895169f0f0c545b9809494d329a489e84570dee52f476c94a51f0e2aa41ed86fd2706548639294ad802a546a9c1d4bd1db2529437b8f87155220e442086490eb653a415b82d70fbd3e1ea5285fd1f0e05ec03a93830eb61e64202513d9db229a4a5286f7295a07345548019227952b676c8a690dee4c7489ec7271f313e1e7c380149f335414a56846094d33e64a5e84050dee3b6453494bd1f322e1400c801512fe1fcc540869f07b610cca4d884110721924a74913d097a451ca8fc7311389451e00c91bd002a1bf460c87fd13ae21a43ef8735063225d410b90d125a2451c4db513da27a1d62a4dc5fb0bfa44fca69948c9f331bdc76c8a69297a0c547cc913d097a12e42ca94d30bfa526c200551d96ba2bec3618c9b286d29a61ea94971f3229a455485fa94d30f5453454ad80f24e2a7ccc3150eb13b6637b8ed91f320f6c37e94ad08ae504ca888179107e1c94a8dc9c30c3a3a944e254ad9db21c94a5655019c0e28e2a56c6f71db21b347cc95012959545e4e28ea5138552b637e9517295a101aa80c09d061a0c1c76992f10c0202541ce817108aa5402a8cc0150a7e4bc2a8bd4ad08660feca88865d2a2b19647748019002a544e9f38ca5139154465da950fa9de17eaa86c20f04c143c658f8ae316c22cf48788acaaa1728e4585832f0772461c92a55098e820e42a83c32f27f92ad62b38ab4a59f2c2c9678ad2aa0b142c2168460a8ff17ec285842d28fd4a4e9498ad89f333e642005503961e2bec1978392aa030bac03d50f188ea43c2a7fcb6b16ce2c8459f8b6329fb28e423a8e071549)) (q (ReplayFast.packedGroup 6 0x2c3c5b38b2115ca2d8c59f83350d4e11d41ee937d0726242c4d155d188ea4df2ae0cb0307ba4a4aa3fd5c10c9251fc7bc55cfa182005c74589c8ab9b2cb45928d571625572ead6956cab9301d40b78095056d571e7f78a9eaa2b1974a8a55c59da6027403a816f0576081ca7755c39da6568c32e8842ab831fd47bc86cd0dfa1c9c38987292a0a11842f080570bf61804a5780770a22187432e81552ada3b143d388350fbe0c64a4a81eb06be052c66b8b0f15ca2d8c1d989fa99af46b43fe89cd1396275c4838cd910d253e420283dd19ad4fae9f5821aab7f04346dc4bc997921ffaadec38514a15666add84eb28b61d6c1539598ab771d64187875eab732e0458455b79f2a2c2aadac24f040d56ce1a48af4ab63087c10355af83d649f2ad6c7b1054e1d6aad5c1750125569e1158358ab0f0d6c142835eaacb5594a0995870b29568e2a08ed2ab370f8480589f0ab2b0ee41cb54e787e22e32a2dd3c50eb53de67bc945b08661bf4a7385171a62163c9d5956b08c6555c25c871d2b460264aca95a70bee1d5cacd95a9012603345288113070956a61129446ab4f569404981750c06072c06655a585561d7aacac84b2b29568e42595950f3a4ee43cd801712e2414c4e2559594e21f7aa73cf7928b65654aab873500ee01e428584652aea1804a5790ef1f42006c9dc875d056e165404e832729ea539aac9d0ef09d60264acf85fd0396192c066959328a9567e0b581752b2601eaacacf7928b6521c38e84af097a565487783d50b2a567cad0c65b0ff1567e2fe818f1d8a56762db87f8ab2b516ca43871d2b2a1e0c3ce93b90f36005c7b18a81218225fc1238d68ab2b516ca438f79097a1bf4ace84590b2a526ca57861d09e25652acec3d50eb1566e1da8b0f16122b4c8188b0b0ffe565e5e58c80ab2b1d6caca93c52b320a9cacb559980f60adc0778094ab2b03e4078807b20ba270c4b88fcf138952be2fd95870c01521e89f87390f2e1d627bcd45b295e1e646988a5928b6145c8be846309723de414387f30fea1e6469893ab20ba555cab5858f08661bf44218ef90eb617dc15382d905b60d7c8d695970126033408081132b2a521c1ee8b0eab2f00547b19389218243447fecffd12fd56568d68805139a272c64d8b891b3e2c24569903119022c2aa57d4af0e6a12e425e945b0f321d643ad84eb07aa1654aca88350fbe0c0c9a355958bfa526c30a80c92b274174049559183be0ecc1ee922cab1f534c1af558d87ba2e32ac5c84f22a146b619691acab132cf45a995711969561e0e394d2aad31684377545ba8b655a4ac2c61d08661bf4ac2871f2b05561630e86fd28ce331eac28b0f16ba2d9c3b28f95198e3e5aac2d4d70ffe273464d957aa8cf519c5b55583aafe51a2ac0c7fd19fa27342b38c9b1672364459e557fa9421ff44e689cb19363084417957b87e255ea93dc15314aa49ec0a7557d96be2da47cf8b771ad955ee5848d93161955e65848b0d20621a84361556387c22c22a18d2d10bf6558ca18557787c22c2aab4d45b2aea1c7439a84330dfa1bdc4f189dd132238146448c211f3e4b3cab49465170155d689f84630a2e17eaab9c80313a6272c5e08c2117124b3c67183e128924a4c65a8a3916a555c61f08b0ca9432c3c1f894a0aadf0e141ad545ba95e1cd4a2d552f8cba197ca97556d802a05eaab5c6051a61516e3f984330dfa1bdc4f189911912516cab4cd912acf2d9c8d08ae2aacb17eca4d956381363b4aa40c99119123644a40555d96ba2cac6528b38aa672d9ca93cf0104cd52a63b28d911766274ca3e94a8a95f1fcc89f846308ca1ce403b85110a2e4e345c1924f0bf605ec00a87a7064e50ee41a87de9d83085ca1d46f7aa62207c6b68f00880b3b045794287850e1c9420282872a661bdcaae8605285e549c3f68407100e52baaaec2870dee145caa2c73108d154de3238548aa670a1c37b85172a3b1c94a994bff861a0c1c1754287850e1b342028bff285e549c215842d0dee145ca8e860900f6551430183a1073a0bac3ea955caa3b0a1c37b8517080a2ffc216842b285e549c22b951d07f6556400c85390ab6180c0c9861aa85f10b43af94a516e60e8430181cd2a6d0a1e5ff842d080a1bdca1793ab29b21bdca178433080a2ffc216842b0c0a18342c785892756113ca9382872a3b212ca578406850f00741ed86fd07f61fd4aac801903d604843ea85390fe6180c39c944507420e741758209050e08ac0a5951d2ac3342460c89e32abf339457a54d9855a1d7aa17c6f70a2e11a438e840517fe10b421594bf2ab21cd425e84330dfa53646ad86030c120e8403d8b95285d55769eb82eb27ea1f04aadc549003150be1ce83a107b652843fc9467288a0f6ca1794ab060e0bac10486c31766274c4f291a11ada2b8aa6cc40517fe10b421594bf2ab210cc0e694d9294a2dcc3cd8018a9b30f6c37e94d8aab30fec1fe80190cba1e942a455578e521cd42315551967a18a45a95527839a549aaa7cb6128722b8aa51ca390ed248863c68ab09db32bf419694a297ff1bdcaa795510e2611743028bff1db2212ca5787f9285e488420354af813a52baaaac9cd193651d2aa9ca850b6d554637b851708c61c7425c917d17fe553c3028ed910964fd4a1787f8a86f1d7c3ad84f10f0620b49f8542f880e07240e685b697ff) (q (ReplayFast.packedGroup 6 0x3a2cb1d563f9d3e2e6ab1ecb3b15b24a8c59e563b965a2b5c9518b2ea8d70f9ca355581a88a28ac5518b5d16b22cac56f8b5f12fe2ce45ad958128ca07c43fe89d31d463fac5e0863d017250546dc8aa4ac6b4b2c4e289c9194a0082b19c1770c9617faac0cb5d2b022caa6d1c7250d9a411c6d154b3a966005a6d1c6cd05920a1cb1792f108661bf4393872908c201dc03c85112c6a58ec6d1963d0bf6195cb1987b31f6a0252b19c84b282251543ef9633012958f6afb960b2be651243fe89cd139630ac6108d712c0d368e978942325961e0c4e289c31b463a8ab1dc2c9050e58bcb1a96030ff158e61f394feac6f18747515635a49e1c9c23085110d9a0b2497884330dfa17ec41d865d106a54543ef9411002e58ce1828206a8c71924a3156318f32508ab17c50b07aa4b1c36683a3074a3e1c0bc8615055a0aa4a7755fdaac652aa164c2c92bfa57e4398951d227e145c4069628ac5b27c470292ce9f1f02747c75615ac2a29a4ac48ce30f0a5122b14d4af0b295896407962505ca0d6ab0ac9f113ee26447028869259e58546c89628ac5744fca57562987e252aab13c24707ce3c32b12c80f06b9588e7068ad0ac4352bca098ed30136534ab0fcb5915c2297457b561996ee1afa88cd11918d957f616495f90e621192afcc725059155ce1af835906f603f27bcd22115ad0b267bc8713059155066d58b66aa7b31b4a9cc9e32a1723f4910547f939a31647cc5479a11e4aa2953cd3d18d939e658c8b3716a239e45a942c99ef21bf41648b0f0e520ecc1ee9538a443091c77e42c985923de4a9e858f0d9a1bf43fe89cd18b233dc1af8f99903e0ecc6728ae899530ecc1e18ae88a9f32a437742c9a8fe3de421986fd1f3257e439387130e5251e4a8592a70592586c219950b254e0b24ab994052a822c2c5b08b1d15c22d4456487fd07e20cd44e689d313963164483893718422e248a982c720922e049358c830a9e4882ab9c3b52bf95506219950b254e0b24b0b87850ffa274c4e58bc118422e0496742c9956628ec53d8b1116d62d945738b2316ae0ed4a028247066a1ff45678b8d139a274c0248c4d07de0fb462c8c6b126e4e5c13784ab16f6454c164854f1731542eb09950b2ae65502a85d6132a82584cb0f960d100a27344e989cb191231645e08c21259e58645b08af707e2542ab0cd6192c2d587eb0987fd13a6272c49b8bc1171243c4967961916762b24b0ec10b200958663fe89cb184240aab09cb6b16d22d945738b2316821a9caedc4752bb551e67bc87290e261c9c7cc947f0d9a1bf4a3c96132c32586e5878b6715ca2d8c3c28ebd1c0e2e02b0cd6132a0a368cacdd6191616566cadb5619a03a585e58694e715c5584e21995052c062dacb09954aac0719142fd55dbabb6200aa3cc6fd1f323de4389872928fe1c9cafd96172c0657ecb0b880513a62f0496783e128f1585e5878b6715ca2d8c5988b3f066a3af435385672129580e37e947f1f323de439387130e5257ecafc84612a0a1b3437e94952c0557ee5888b6916ca2b9c8398335048e1a9cafd88b4ac2b2c345a990e11595584e59987fd139a30ac62c85872c02207ab08d54116d5583e9898b109cf31a9c73c4c1d8f0a307461a560d8ba24b42b05d609202a1ff45b38b2116622cfc979c7850d4e4bcab04c9cd139630ac610882b2c0e1e1459d8de71659581e59e8de7165d581641794f3aae21e14abb52a7a9e64a9ab01c7ff13963084671861d2b1e17fab00c3ad2bff033c1af55f99f3257e2afec7ff183a4b3aafdcbc11b5957e604d8ed321dd57de839945eabe751045b555e59b6e2c1aaa0cb0f07e253fa839d073166553d644788849f3355047bc8f99119651fc39487270d9a1bf4a7a55419ef23e64465845f28fe1b34af694e90e521c4c04c825b2bda43bc39386fd109657bc3c187572a8217f430e865b2bc955060ba8207012553d6a7a94e92a82566642595eea9eb232caa0875b28b653d4af985fd2bea1654acc938907c252b2afac67d0cf657baaf9d5c91f6e0a9cab654f59196516c3ad93f11386566418182a70b2a53d47db95f182de17f2aa0c7830f3a4ee400b938927e23d8c86089bd2a822e02af7d4110eb55796af28a6913e233747028c890ffa2c845b19157167d57965b587fd2bca272a534cb8114d22c1aaf6c64b0bfa567c0dd87bd0f7e1a627cccf790e4e54147cc87590ebe1e6c87793c4abd703d49f148cb89e2232aa73c33529cd224e2788892abd32c1c3148b02abcf4e247ca93f0abcb3a8c5b28b41164611d48aa55e3a7c60e12af0c4f10c8e17eaaefc5fd0c02197476941af872e0e440d78160abbb01541c1828cabaf2cec6ed8ac8a8ff493ca3f42f9872e0e4c17c82a2abab05ac03d55c395de379c576524f8cbe026c92785fd0a163b4c3cc959ea8ff0a1ca3f86492b8617eaae5c01502de5716ad6807aab87192442395c30f32210a603cc07141d51fea3f95c5170a53a47bc86cd0f321d6cae585fd106a5042ae5c7990eb6516cae495cb1f6d57167bc947f08ba1ca402b941329a6165436682872b8a196432e85e529d220d441d941b0fbe5754aeb55db93a657665e0937cabaf3edc192956cabab06440c6835f07020522ae2c45d0e521c4ca0981550d9a1bf42fd8ed32b861fd404e825b2b8a3edc0bd801b057a4f5c1d682672ba7) (ReplayFast.packedGroup 6 0xfe492782c926120c14a22828d050e10cc37e9575290e1cd415483a3075a5454a284e21900a273464d94451c425902b05d47516b154569c696472a7d400e2b39002a49f4c2418282c9050e577c0bb924f0e6a44fc5c180170f4e0abc1278327062d493e1649309060a0fe414682870dfa1ce425c924f2bbe05c4219952f0f4e0abc1d183d9266f0c94a1d524f85920a1ca4382a9266e493a9c1cb672c8e2d72984c3f905921bf4a88861d20824bc44e2898b13824e0c16483052a224104978809508661bf4a97518da31a2daa182c3f90d9a4c24394924f0592545482090ef0ff2580c32b94e910960c12ae7c61d0cae582cafb558182e20f628c6cafd16662b3c196918ca49f0b2492795150cba192441a9567a9d20c12a8ac5fb290e3b4c154809d288d521e2fd85fd0a1605c403d53098d9a0fe4164828d08661bf4a88861d20824bc430090ef138a26ec4c589c102e21ca43938975137a4c249c1d01d13854c264e286a712aa243401a861d0cb219241968021138e200423a951513a627546448df91f6e2f044c78f110ae615c415f86ef20364c2443c43f987f21c4c8ccc71d0e3e521a760c61d2a3243449f893831ec50fe638982c90e3a55d489f90ef0dfa0a3438f92f10fe63b0423180790476530432b851f03e2187427d843328d2535c8cc8af9155629cc519953f07f20fdc1e583c917354666ab38a3714ee2abc59f8afb16ba0cb41fc83f70eca1a848df8b7b0ae64662ab3c7fd139a274c7518c9b18b224dc8c98d9307f21e345158a6b10ee2bd2a9fcb6716b62be4571821724313b062198ec0a98352cc12a8016a96f0aa410354ab96ca2b9c5918b41081a2b3a760c9c5137625fc4ba8ec113813cc613a8316989331243fe4da39ae22c72526c1df159119f615a83aa851b0b241438da3051a145c2c793ab0b1b4b1c7988f86851b0a343f8828d0592368c2c6867d0e6255d489f87ed08c601e48778665013a151c526532dac7a591c878caab14e62c7c5b08a3315962b8c99690f0a71b0f9ca554a4d8e66201c19594c08cfb368c14685cf22f603e4b0682c90b1a1cc423185111092470a2c6c6cd08be203c964428d8592368c1438433051a12f42c68a4d227e118caba938d25e201e4288867d296e54fcab3809505720e8c1d68fbcaacf43bcae787f30bca1bd4332809d28aa0884976553fa1de3df43f995cf0cc952de30e86fd0e7252dca22953f041208844e28c1912fd54fe39c861d0dfa0d74976828b0bca1964a2994692a431e0c751946aa96f4b2c4e2897f13161a7c60c820906be4bb41cf85e50eba1fd4a4fc78328533a8c4e1467d9b460a3425e82c90b1a2934aba84630a2244fc87784330dfa5834a1486490e3e521ca3395bd0c92187433e820928c20f9ca5b546187ce527aa14cda305920a3425e858d149a16e489f95810ff1325e3c18ea2949b1b3422f8f86851b0b246d182870dfa165407c80f12a420a343898a4d227e118caba90ef00f2144438f87f30fee1bd4a308664949b10cc22c92c700f60e8c1d282a9055a0a940bb89c5012e54b2146d5211b46165407880f9019e4b44164828708661bf45268c970a16116487785fb0c3a0a344e2809512fe025c4db898b1b5e272c610953f1e7e4fc4a14882aaa7f262c04b8095137a1fd4b1793e6851b0b246d186fd08660a1c968859501f203c4a9080cf149a325c28585fb0c3a116402a873921de0a349658b830cae51a437e87452c71325e963807b07460aa415689c52c8625fa526c6fd0d9a117422f87291f6e4b1c15f83a305520ab44e289bd006a24344aa89c72a2226dc4c589751382187440286a70092325c4e989d5191224dc5e08c9522a24e5ca0a8a4d026954866d1859501e203e406792d105920a1c37e95212a7e1c7438f913f08c655d487796030a22559c4e289bd136e25d401096458216325aab3c6472ace1f4c8e1553f8b2a548407892d12a7e44fc39c80552aea43bcb01861d0c8e0a344e289bd136e262c010962f82163c4a146c221002e0abc127832707460d4c146553f8b2a03c407c86fd09721164a3192c700f60e8c15682a9138a2704a88898b1386187480e552181e203e437e845f258e01ec1d182ad055227144e095110c3a19244e18ea30f0a1c4c4c54da3aa7e548425e8da308c9573e2d785fa983b27144de898b004227044e187fd0d4e307233ec6470cfa0c12ac0c6490bf554866d184650e62368c232871d2a41559e00b8255055e1bd418b55219b46119c27d82c9297e1194143962f25e210cc37e95810e6a573c96595212ace17ec877861d0cae005c15783a3075a519cb2096452c8f36445bb8d9aac8b099c5b3564196ba5194751556788664bc423384fb2b9e4b2c03c9567259659044258305013a51542a38d5a860b005ca598fb5060a1f7ab20c09b013258d63d99454aa43368c14382c92c5e1bf421992f108ce13ec23287352b9e4b2ca2294bf1706493c3fa85fb2a420824b1a5521aaba54843615635802e1e9ca5983052875573e4e289c912ea262c04a897f006a255404b80930d3e1ff4ae789cd183215ac2b68c2b18b208542c38189103d56066d182c9297e1194143962f25e210cc37e96030e6a518cb1a958128ce5904b1d5567a88a4bc4104823504060e8c1d695810d862ecc4e989e51b36559ab21d4e313815906b1e856728d6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x8dc21683f9231a1bf499b871f28ce187466353378c3a10cc37e9582a4272c441d994d4a31b187437e87130e523ed67da8b1126262daa7dad59b1d8343645874be7ac0a20aa191cec1163d08de182842d0c0205c41fc82370cb21924877865d003253a43f98322956b0f0c70147d38ffa27344e58c9b1712364c59c8ac715ea042c75c4323956a187421986fd06461f4c226955d17ce2d9c5b18b21274a2cc25f3c7fd29be33e2191cab50f4e113c229873900f60c8ca1d4ab588aa1f4e03d85af8f4e4cda11bc305085a0fe48778601046e16bc38f87130fa61ef43e884330dfa519c1f394dc8b5f05c414385af073e2ad437e8433075a18745f34ab58fa61ef400f84330dfa114422b87292b9e006412c83168b5f0a1c21986fd0b5e51a41d182990b5e511421986fd156a2d9c5b18b5d1b221d943c2898d134a1d2a55ac3a30b5e187421986fd1f6a1134229884b0c8a33e4a718b5916362ce455a8b2a9f6b01ec15280190c8e212a798c3c326c533e658f8cf91d832cbc5b08b3d192f159c6ab4c3d854a3cc417545af88661bf4366845108ae1154ae7807b00320a949eb4237860a10b41fc860121de187421986fd0b5e08dc38f946707ce535a2d9c019065614e213ac3030b6508de182842d0c0243bc1fc85af02e20a1c11b8275089a01ec96383a3054a0b5c29c801884eb187414384330dfa1ce461e8019064e16cc1d183ad258e4e0ca6a8511192d08de182842d0c0243bc1fc85af08661bf411b873528ae1874710946a846f08dc182842d0c0243bc1fc85af02e2187421986fd0e7251a413a83ad270630f400c94e9064e325e64b87de987b10ccae7853908a60ca403d42758dfa10cc2d794690e7205c430e828704ea01ec28884532b9e006419395210fbd09d630e83290a720064152827505d514e629c85470fbd08de182842d0c0243bc1fc85af02e2187400f84330dfa191c00c8c3d089a1cd403d823728ae0a94192963905d530f6182842d07f218040b8828708661bf439c83270b660e8c1d68be7a9aa51849c145b3854a0c3ca5a807a84eb1bf413a9521062d16be0b8861d003a10cc37e86cd08a2115c389872908aa015c03d95cf00320a9419282eb075a4b1c07f8be729d2199490187df0b5e16cc0a58783231a3a8c4158afb21a62b925f3c6450ff1265e751882b16ce2c845b18b3f097327c43538e0518690fe687788cb2b760062182c30509720fe4164828d060a265c820860102e23e24a8e499787f20c14164828d050e265ca8893bb290d265e3f6904121de187421986fd0e4a1cc4399871b08ca3b041d182af002e195c4068595019e2f9c5708af716b2582c10b8997065a30f25f3cbe715ea2bf45758af915de4d8c9094be7aafa51dc5f389f11e5a2b8a79fc78917352f9ea22947713e220aca328785042e2c7c59e847517cd3b0638d873325e21bf44e089c3131651344ba43f9860a0fe425cc5fb0a1654721fcc2870592564c25c830505921c94398913f0c020e7c3ae879907f112e614382c91e520c143f683f9860a1c941648731227e4bc4399828d012e0254aba90ef1d810c1614382c9060a3ed4ac9861d0dfa527c1fc95570a164bc430089c5073e1d743c1879928510fe6a4f828705920c147da95931e7e0fe414686fd0e7212e4a3c5593a59617e433e54798866565c28594792b2e17e41d582ad05661d5c03d819b28a2564ca8c549f9e7e3ed430e830507f20b2414384330dfa3ca4a4f95570e6a142c97890ef138a24344aa8095131626f44bf80970ffe274c4e589371842336467189c30cb219249f389c708ea3c4c8938f05094615345e34de1ac62508c6f093f0a93f0fe479f8fb5060a0b2414682870dfa10cca4f9479a86e514279fc7290d9a3ed418283f905920a1c37e8f3f0e4e51e415a8f3b040d51e64659479293f1874a4f85f90749527e9788759293e2712a3cc61d0f32197c32c943728b600844e2898b12ea26f423a87fd13a6272c5e08cd926fa1f946ab4f3f9f6a0c1416482870e4e51e4acb850b0bf2541433e95970bf20eac79f82ad0396024c03d942b8336033279fd5970bf2232c1d582ad05661d5c03d95192856066c79f95f50b29565e300839f0ebd51e646587990c9253a441a95eea86f197c0bc88bd2a313ed62fd850b2aae50dc14683050592232415685fd02ee17ec27883f9050e10cc37e83a3176a0b94a288fc11f6a005aa28c9c5137625fc4c58975100a085cacb5437860a0b242fd84f10bfa05dc46482ad0eb6378c3668bb50dfa52dc4e288051396308404a875b0f32270c1f39436a613093c18b524f95c21e145714305859258bc82090ef0c3a0fe4927930903e20c1414384330dfa514439a964107460abc00b86570c8e51a4a6b93330ffa5824a2287fd139a274c4e589d5193624dc5e08c21131e464ca39882b0d7e30646c883010ede00a45398b3d163e51e45a95641a8a2555c03c828d059258bc82095810c0158264e689d31396322462c89371782336440e919328e61d943b78a7316c228cc59e8b1f16a63c4c8938d5722a2030442754d596be591c5b45451a49e0c1414682c92c5e4104300817121de18741fc9309288a0a1c21986fd0e725144b2083a31e76281415494b300f6195c22c955d2c1252043fe89e329a95906a2294510c3a10ccb1cc3ad2c823884b238b66ac5f) (ReplayFast.packedGroup 6 0xb2436693ab0b1e183428b86fd0e524af402b941b02f205dc0f5814b136e0aa410383a3047a0eb462e880516c62cfc5908ae5159a11d440f810b274227727dac6a70ddd26de4ba8021137a27144c589b7048e200423a810b2742272a710c2372756163c3068589060a145c21986fd1c423ed48be9457085a113ca9294d90e7251bc1158f86a8df55f4a3587fd139a272c6448c9b18420f9ca3754579c420c1411b85890a2e3ed49d5828708661bf4164828d2aae4af40bc85f726665364154957d07460eb4a8a4fb59c4208dc30293ab0b120c1428b82870d9a1ca422b82c91f6a180c0bc817726660aa4103825b10960274ab35333808a01042db4fb58bee4af2710c2371f6a18149d5858f0a2e10cc37e8e21089e515ca22957d26661ff44e689d3139631645e08c210dee206ca39876518322d4c59e82091b6e33947c39362a8af10b45b994d90f06536caf98803139a272c62c8c2114d2484e40f901d87662c42710c2371f6a18149d58517050e10cc37e82c9051a555c80e957d23aa05e4a2882a907460eb49c18e21100a5554a1f501da7560ab480e4fb5846e0a1c37e845d08ae0b247da901d07460eb440f89e31c0a32244028b6316d62cfc590947116cd40769d5875f0bee47527dac4570c0a4eac28b86fd05520ab495e8179138a262c01089c1138e270c314901c8bc31c94aa24305860a1fb43f88237060a1c9428b873108d218149d5858f0c1a1624a8e801d0e66015c38d85f5050e10cc37e85e123aa29f490188938296484a2f0c237060a1c9428b873108d218149d5858f0b121ccc02b951d0e3617cc30e84330dfa2dcc5ca88931df21e0c1568665039607040a585e116be2c8c5b28ae71622477c56780491cd1178653489f113ea23f466e8e05131e570452685e10b5d293657f8ad524422c722f0d157149a19b22d7d0d9160d14e64e58b8924410c1611b85170b5e14e430d819f29be17d430e828708661bf42f08659060a11a4abe871d074a55fa4cbcb6716c62d742d9c7851c610c1629c85e10cae53a4a6f8659060a16cc11b85170b5e186c0cf85f50c3a0a1c37e87290e263ed432c83a706060c3ca2945e1846e145c2d785390c36067c0cc819d29be0c142fa828708661bf42f084690e3a55741d294568bc3007421986fd0d9a114439487130bc2015c4cb94d706c229f4a8fc14b0709535eaa48df19cea3e624cbc0570bc218747c38a7d0702053c4cb8afb16622cfc6f88acc932f1ff44e68c2b18b23394ae14539846e145c304807b0cee19e4182853929be10cc37e83250fbe1e0c4cb94d70c921874abe882b266e27baa6bc2370a2e182403d85f5050e47524cbc2370a2e182403d83050a720c9433c86770fbe1ca422887a30f06537c32486450c3a1bf44cb96128b5f537c11b94d7060a115c30293ab08661bf4a8f865d2a5e53a42d7552195f62c3c1dc9382aa3f115cac254d7850e535c11b54e384ce4e0aa6fc305046e17cc21986fd16e6224cadd87830b660064a6f865f0c3a57dc41589f112b63224a8f54df860a08dc2f995bb1126006432f8b9527560ab42d9844f16e61e0c30e86fd0f2e536ea6d8b6b29bb414c58854db99c63a8c4f88b2116c645d459f54d78a2e53562fa92bca99f0aa41d554c9abb60082182c2370a2e0a1c2fa92bd059108de1828237085a17eaa62c5d725a152d62e793c29f4303f45284275a88a09d22d9c6570cb6006229cc6470c96006213ac9911c0a1afca394237860a10b41fc853904ea08dc39887330e361c9430e801f003a10cc37e85b308d201dc03c94951f4208d4aef94cd2ae62f9c1da89f1132255e22d9c237101a16ca909d615242516ce11b8305085a0fe429c87252ac914e611b87250e6214e42348079060a10b487787ed04ea1fc43998665013a201c2d94539860a08dc21690ef0fda18040b883f904ea1c6c39987310e4a0a1c21986fd08a601eca5a85d70b7a14e4a3d54b5860a10b4300817108a601ec11b90ef0fda0fe413a871b0e661cc4392828708661bf43f8853928f64b44a644539904e1c6c39987310e4a187437e8665293e4b1c40383a305ae14e2a4fd4771cb509d6182842d0c96191c00c95bb046e09d4216864b0e621c94a4f94c50c01527e39285cf2ac9510658d8b2b1672536c5ac49d9865a276213ac3050c96191c00c8237109210b4300817104ea0a1c3f695bb0e361c94a2286450e661cc430e801f08661bf4a208681293e11a403c81e929520dec1d18a51075a033ca6a938d2c7658f42b3858312ae308466c88b7105e0d9482d54a987b20e8aa4fc8490866114c03d83250fbe1e0c0f4960d299e51dc78e5441885a18040b8864b0c8e00644248725288252fc406869ca883212438d8733003e173c229869d00f609643ea87bf1ed508de182842d046e17eaa1dd43b161e2d9c5ae944128f31d9498d543b8ffa27344e58c9b18425624a1d94d71b2650faa30d24d2b1d50ee6c99562a7874f0c34a4cd785d64f5c3ea8698998f41cc6ab4237998e1924182842d21de19641fc8237003a18047d0818d249a52bc30e8cd72875515ea549532a87710cc37e9429161e2d9c5ae876528fa2ecc7cb54298dfa4eee3fe93a5939a4cde62c86f6a31b0f745844cd78dfa1b3422884570e261ca402b85e102aa0d7ca0d838102a2335c58795d307722bea663c433060a)) (q (ReplayFast.packedGroup 6 0x2ac41e293151eed0af615e8b1f167a2b8c23a8df3171a274c3f395d8a8871bf48b2c8051396308464483e728b130765da86d70bf617f40b89165046208a403d84e7183945961048a0522fa0e8c1ed94ff0ffe39d44e689d3139632246158c6b126e2f046108cd9228e51645598a3b14f62d945b48ae716462d0457e907328861a9c601930720ce355c5bf847522ca06ac3b58b9aa8cf364c5da87270e5208dc37e96030bfa05c40bb94670dae0824118822900f6138c2738095138a4ccc4c589bd12ea17141238c4d2539519e6c985fd02e21ca411b86fd28771b5c502917d07460f6c8ccced9233250ec3ff89cd1396275c62c8c2110d220b49b1931516fd466676c919928772d8c5728b6715f6434c51c51999db21ffc4e689cb13ae31646108869105a320c9b18d2b2512553c5bf887f294545f617283d89e6326ec4c589c5287225d274ec2310dad364e37e82370e52181c304830500f5178617283a6860b1b5c10482270462281417283a9074605e42fb81c5060913066728afc860b0f6c2038ed928e20254218846b060a4d8c2608f31243113065b18aa516cd0c16a388ed9105a51ec4f8945719122a9480a4237805e1c6c01787f3046d0a1e00c81770c0508de0178237060a0a1c8cc85170fee10cc37e84c10c0a50eca3442878bc200bc11b8517060a1fdc30282872756163c2c684330dfa466438f94691b262b945aa8b3f15f6434c6764d938ffa27344e58c9b18b2308474e8d9328ad3a76a1f8ce28bc30c1411b8517005e130638e8468860b1c4c01742c9abfa2d7a146cb2d194a2cea017c28d046e145c2f0828d005e08dc28b8467003a11a425e94bf07aa0c146ad86030c121304164817b03763a72164c287046e145c146802f08ce0c146ad917d09820f5430181770592211c00c8ef98f4e210a260c2370a2e0a340178467060a356c30483d50c06007423484bd297e45f421984c102f654940dd869b1df21bf4abe8c552941130614682370a2e00bc234873509820f541828d5b0c1201eca6c84330dfa519ca35938d2c763294b1e4a8587862bea260c2370a2e0a3401783d508ce0c146ad860900f6536423484bd22fa0a1c21985b70c062a1400f86fd0e6a519c12c946b271a13043de8d1f026e1634aaa88049a5f18a4592402f805e08dc28b828d0bc130961f091de8d0b2c345888d7116150af63fe8785184900be01795f9085a0c1434287f50c06007411b819302f6026414685170c3601ec0aa8451003e1b3414384330dfa1ca43e98847057a210c3e082eb075a34baa6bcad916762cf482fc247291134be62a95d28d0b00bcafc842d060a180c00e8237032605ec0dd828d0a2e186c03d845108561b3421986fd0d0a34bc5b98b950f061efc16d869b20be3154a4fcb6b254e2c3a82fc5170326186c2e292cd06be51ec7cc46858c06064c0bd8099013610cc3d986852c223156989953a8d0b145c0c9861b00f63b142db86850d0617143ef92cd05c20d7c7cc905f18aa53cca3d5451a8a22cf27b5d0732955317696395728273430400b9512805f0a3418282370a2e0a1c39287290e4e00bca828461003e10ac95e82c904b2064c0bb801900f61e9c1928f6a805f0a3418282370a2e1c9ca828461003a10ac3018193005e1b347c392c901fa051409c959c805f0a3411b85170e4e541418284610c06064c30d866900f653640bb842b003e1ca4366828708661bf42f48c5d0b3a096426087830f8251ec40f83ad05d600bc6728af6a8f7278c4ee8c89184233d4a4e402fa8e20afc20d8299054a00bc28f8018a8e3266c5e08c5913a62014917402f805e2dac5728ebd16cd00be40289cd13a630ac62c8883126e207ca2b86a729124144375874f09ba250449e892f28de11fc4a49193005e161c01281891ac551be1238ad6a8af339457c44c18c0605dc26088931ed6006262ec28d0e4e541411b8517060a1184301819300f6536436684330dfa31743c1946f28ae2d8c6528b2ca8af515c4cd8bc11856274c4028de7166151be59f8c0515dd515ea288e2b16423294589545196ce32945974e21a9121bc423a8b1e98bb0a3411b8517060a180c0c9861b00f605dc21582870dfa13044498019054a0c5c175823d075a207c4f18e05191220145b1954116d5224e2ad953689831f54192955a851b0a343f6828d060a08dc28b87250fe2547400e87310e66015c89f86052756163c3068589050e10cc37e860309823174762817b0376224a62ec05702ee506c0f5814b0b1a51ec9c6963d28ee527c4f186291ada2d4a260c28d0e4a1cc489f82370a2e1fc4399951d0c0a4eac2c78b73172a53643c182db05b20d7c2604c3d95c22d941f39296936f1a7c61a44c1aa963e646778a68851b388411b89b72756163c306830508661bf4146801d003e10b422786030e7213040bd80990fa60af461e822b06be0eb4a954c3da88a1ce419484330dfa0f4ca9082eb041255823e9c79916e5130614383051c4208dc28b89b722fa0a3421682c92756113c39c83290c0610cc37e94d902ee00643d38c3d075a538a164c7a510861f442a4428d9c420a1c11b85890a2e26dc3fa86052756163c30684330dfa0b2414684632aae4af426081790bee05dca0d94d903d6052ca2882a907460eb417293832a7e081c11e87d2936f08dc22b845d0c0a0a1c71085890fea) (ReplayFast.packedGroup 6 0x5dc2f0861d039a192c32d867d16821ff423a89cb19b245546ab878320e61d6c52c82ad0dae16c411945e18972235c9f881770bc21b5c11882290bfa180c27584f300f64af475b89c28bc312e446b93f102ee378433e85e09bc30f6c76c444b8236235c25c844b1bc256842f345e18dae28142f082329bc3112c08d8729046e1bf47a386d7046208a4ad0861d11ae12e400c80152a360f6c3fe89cb184237840b883cf07493d1e530875b0f0658da225c11b11ae12e439482370896179c0bb8f470dae08c411485fd0c064ddc9d584eb09e64af430d89c51d6f072475b4f478972235c2f386d702ee28143af8f4709d623245028f4700f63d660cf83a89e8f0b941d445e7802a4302225c11b0e4e08dc37e844b0dae08c411487fd139a272c4ea8c591842263c2f34eb7833a0332663c5671cf9112e225811a9357091c37848d78f3a48fa2f3c8c90a9e12e4358881b103e0b4c1d6888f0bce05dc30183a909d61d5c2b29598911f52947a345e78a9e4eac39d8019002a46f49af8955006a41947a9861b284613ec3c18771105a26ac1fb88808a9f181c75b444b8dfa1ca411b87fd1396308422544b989e21e6c3ac444b8dae2814761875a823712e43938b230e522da408d82370dfa153cb09857b16ca1a9c5738b6b14f628ec559861d0d6217a42ce86450cae196c5ab93f105da1ff44e689d313962754635893717822e244c7901b048e4df4a44853108de1e0c2f39401159e0124225826f0a960c64a29454f96d62d9430e86fd0ffa272c66c854f198e2d022a7cb650dfa2b9c3538b6b0ffa274c5e0941513aa263c4e68c5914f628ec559861d0c8a2d5c40f881b0cda1dac0eb92a88973046c30e87270e5208dc37e84b9111e235c30e90150a9e2a9c5378a2f15c22c7459d87fd139a272c4ea8c591842263c99e8b511eb216c299ec6052c1a4cf42cc5015867e18742a78aa714de2d845968b3b202a27344e58c2b18b2308466c882b105e416c0d9926d11224cfc0918dd7103e062405a80e0a67f2cec2b395d6911f12e408d861d0e4e1ca437e888f11af2d8c5908b67167e1e1446b8e2a911f1bf430e87fd0a9e27344e58aa714de28bc5b08af718b23084415888f105d4cf606796451591452630285908a9f1ff44e989cb1782308466c882b105e33343c28aab14662c7c59e8ae3224e11d4789854f1aad423e1e4914889731bf4394872702361874322908f0ffa27344e589d519123164610898f105620bc25c83010f161e1458e8b511e22206c80d866d0ed6075c558508f96c62b94a268b669eb320bc41583012756207c33682bf267912e6417882b0602571c5398a33163e2d4c99f881a82371c9c39482370dfa046c25c961316ca2b9c5b486a716d61ff44e98bc1282a272c5c489cd164615ec2f4859d048e4df4239846f0bce50049b58ace8bcf2d94573824714f62acc57e8ed9065a3ae44df81b3018253d225ccf5902361c9c39482370bce12e49e685b18b22166407b85e489731bf42d88b6316422d9c59f8b550f0a12e46db45b18dfa1ff44e689cb18b230842d88aa714de28bc5b08af7289231ec415888f8f1a0fac43b45b18ffa272c66c8c2113a62f042d885fb09a2223c5558a33163e2cf45718b53196a18a423a8c871e26355c893854f83661f942b9854e911f1ff44e688830d4e1e143a4876b111d16c63fe89d5131e272c61089cd18b232249d5881b057e223c5558a7314662c7c59e8b53196a18a42d8908f190e4544785c7911101223e3fe89cb1842274c5e089cd18b21e145528dab14721da42d8882b05fa2a5c50f8aef1eae46d22f3c11b046e223ca3493cd28b217f42fd85990bce3c2aa34c01b02f22ed4078943b0c16519e1188f86a8b34f342fe85fb0b321b5c11882290c2a139c4c553cd9d3a4eaa2f3c727023608dc44794010dfa1ca440285e7163e2b8c565824726d72eec62645e7939630844478a3907b6179c00d8179176a4754a1d45e7823608dc7ac87290dae08c49d585fd0bf605c42f3488f8e4e046c2ce8f590af61ca437e85e9288629dc5578b6315ca2c845b38afb16aa1a9c19682471d7a4f344cd89a1134618b431789531272240c75c836d01820fdc442889d111e04442108a0ca5e747549d5516585ca4eaa7acc11b046e18142c885b90ff13c2e36b82310452185427389c49cf313b404b4c1d89da006215ec0791eb1046e39387290dfa046cb098c1d02361c9c37e82bd16c62cc45908b67167e57cc9794d938c52271a15ec6fd0e521c9c08d82bc9a333c2ca0845b19b6e39e208dcc1d0e5208dc37e811b176a17ec2fe81710b621b5c2f3c231045201ec27184e70a120254b1a411b983a1c9c39482370dfa046a2d8c30516d6301457e4305a2ca2d8c5728b6728e23af208dc057060a1b5c1048d93045250ec0bc81770b62046c2f385b708d64dac5b28d1916d54dae9b58b6315ca2d9c3c29626a877180c28692c70b6b0e941d4830d057116c60bc81930bee05dc03d81eb0a2616d42d88431012a025cb1a45b5a66610c42da814b06aa05429b5c3851006273462c881f075a0d6c0ce807b01fa14346694d938dae3e2ca1d8a0526d534665738b231a322b3a60ecd930e4e1ca411b86fd28ce307215ec3e71cea0af458e8b61165a2cec80a85671a5627344e589d70e8a30ac6108c7d10d218f48ad882d0f1a))) (q (q (ReplayFast.packedGroup 6 0x274c5e08e9f13962e245508c2b146629cc555947b29e7320ca7954ff8016090423f86eea9eb11143b686bea9e7091c9de94e986e606d4844547b965e28cc5398aab105251eaa51c11b29462d6497dc6fd25f5539e2959258a9cb3aec4e654e39936316433154318b9a1814a188590a9bf0f0420954db837653260c681e8a9471bf440289cb184235c217bc2f70e9d528630292aaa8f71ffc4e58c2113a62f044e68c2b1d461bac8a1882d0a5e06dc8445471842e4c3aa35ce0d15bd04f662185630b9a181495593c30f8a06ec0c6823703d2131c09e85929ae72bdc6b98b58a8d316e42c8545d96161e14586545981e216626cfc3352916367c0d680bd177d50ee32585fca87326a44f9502b8c06064c8fe500b8baa2dc2790c0f306c13a0e35486ea9cc3064c3014c998ec628425f8c4751d063c825ddce79275644ea08dc11b20be1bf4394872720561dcc5dd8b1115ce2c8c5f886d7041208c4114938b09d613cc03d89c302de03b4066810116ca1fe419a8247022a32640248ace97e32dac3b9905f0dfa2bf458883b9065e1b5c1048bf0977740ac3b987270e52046c82f86fd17761b5c104823104524e2c27584f300f639845728b21161e27140b780ed019a04045b187f9066a091c08a8acd00923262730d05f177640ac3b986d70462046c11487270e521bf4104938b09e613ac03d900b1cc225d419a83f102de03b43fe80cd139604045c4836e9cc34e2c275807b09e6082480587ff13962e24a1c898b200a05bc0768e60a8734e2c275807b09e60824a73900a9db303e476c500b95fe2c2c569897102de03b412387ff019a274c3fc8c6b022a09b40248aba9777046c81587730e521bf45dd900a894f217c4a884a6a0172bec587832f07720f848058a11921227c41c8882d053228425ddc11b20561dcc394905f0dfa2eea8d1c1b523454f861dc832f07214b3e442911f8d5647ea603c245223d2eee40289cb1842301c5dd8b0a980f4b3c5c04bbba35a20144e688ef180e272c5c489d31782294c5458ad315d2091c5c6837107ee2eec967c78314c21d6a5ddcea30dda450c3788a950d52214405a8bbb0695468e0d58132894f129c25485030aa540ae08d872920562c445b28ae716d60cd4ac651998c0a5832815c11b0e521bf4815505187760ef41c490511ffd461e27d807aa057586c3fe89cd13a6272c6448c5917823084967902b23322d8419a83f10766461c40e51999d7a585a82fc6c9005d40ae570902b15c540060aa95029edb3db41d446cb8eaa0ea2182c2dd0745046e08d86cb0ee61ca43be8ccb0dfa0c148008f87259203cc1c250018c3a1d8c8cc8f310ffe1d144e690ad15f93cc61f38b6a860b05c418295430bf939e69d585fc860b1d8c37e830516d621cc57e47d588ea355c377856728dd14de29b8ce48fa3200c60289d315ee2b445778bc120022e322aac4f725e10d461a887270e52046c11b86fd0dae155411487d107f60ff43ea8d19aa322ed23eace211e611f4611b86d70aaa08a411883510e4e046c73c92c71a321f4428e87d5106a17f23ead2c709c608a40bc8177073e1f5268cc11b20be0eac68c85090c01417e0bc8177073e38843eac7270e521bf412c8f310f4e025418b84e70faa468a798c019150243047b189c1137a1a9c3fa94c89cf316d41d1817902e20ae4710807b012a139c21887f5092d155611b86d706a21ca408d8a051cf208cc2aa8f3122fa05c441b83aaa0030cb457595d115a13cc6119801b140a3cc41fd839d179e0caca2e87a50a6a1f7a798c3ab18ef05c48be455598ee155273cc729140a046c1728227262238841d18bcf87b60fec1fe8bce9c4339e45c14bcf95024304a1c8f628a6f091c4f188fd25350d463938729023608dc37e86d70a6e2f3c1188229275638841d6835706a23cc441b83ab0fea506c9f0826716c62b945908b311dca00cc5664f31873e20d4a1d4e218b6a05e42fb87f5106e0e8c15c809d012a125c2184bcf908e1ca45028bcf27563e2c63bc83707452f3e39482e5106e36d229bc2370dae1ca408d8bcf0a6e08c41149459075a4b1c2898d19103e278c7028c7707f60ff419585e70f4a1f7a63bce21023514de394811b140a14dc11993ab0a9e3cc229bc729140a046c16f82e50a6e31dc6da931107f60ff48604bcf846e1b5c394811b0dfa4004118822928b24b1c289850d1a321ff44e98bc11c420fec1fe832b0fbe1e0c5e787a52ab22a0400a89c120be25d2710c7270e521bf41d581790bea05dc42187f50f061e9c3d294d71ec62a041238e20a8b316d40b885f500f6144ca2c83fb107a5392a2cc3a310861e9c15c50018e52046c50294590a6e08cc9d58f319f1615561d483a302e20feca58807b06561e942aa87de8a6f1ca4502811b05be0b9411382bd262236d41ed83fb07fa3cc400c87a509da1f7c29b9000a8b31ca4502854f05be0b9498883a307b60fec1fe8c771ec62a04a1cd43921a14f3639487bd140a1d6a9b5c0e907094cfe1238ebd065a2f0c91e4c7b984231eca248a392aa14cf61d5831702ee005a91fd2c707494056a5281cd0bcd3d1e678882c9db34eac2cc4eb7890a10c26f0c5fd0bf605c4273807a8bc305e45da91d5074a180c9d5854f033e130e286861a88971a642618696823708dc37e87290e4e046c25c88d708964fc45b28b6b1646) (ReplayFast.packedGroup 6 0x1c8660b94310e4154f67b289f113de381462c94e92a3950c65578a77146e1e0c3c88b7b173205fc03d861b20ba2ed44e24d498eda3524a7a50c18c3a04f45054f6595422ddc9004a0baa7a2c3a09ed2c7027a2ed498e85fb138a13c415a88d7075205dc860413d8a9e0ab45ca9311075227142fb92ca80c7046c39c86fd2862018c09e8a0b0ec61ddc7af948d1eca2bd2a9dd3ab1191282e08d86fd027a282c6028af49d6f13cc75b4a0b8dfa046c09e943100c6282c11b873920161ff44eb8869139630846448ac7169e292c8708b09182e0f6ca9d882eaa832ba49198ad2a91b4eac76c80f9291904f609e8744aa573b6403d4c17a58e0bca505c2370236452439c413d82361ce4a1880631496187409e8a0b289216ec60b8777275639e430a8594982f046c39c943100c6292c5058c1728f7414c5854c1782361ce4a18806314961bf43fe89cb18425502525c77509d6157c22c860b0a39282ea1880630c3a1bf45058777275639e430a8c170d3e385c2cc4a0b82361ce4a1880630c3a04f437e947b15ba2a0c5258a0b2a5551ee37e8d0b0dfa1ff408d87392862018c30e813d0dfa55041f389d710d251ecaa29549814a029c20b54918bfa4c74a2c85992b3e5242aa2c9d3178253a434f9085139a326c6098c59264231b4a8e8b06aa8332241f3953b846e046c39c943100c6187409e882d0f06364ca7f931d176a232482e8ce7137553fe9b493aa9b271874963953b263a2ed4464912520ba364ca7f553ba7560ab4a2a875c827b17343028c4325564f0caf0931d0f8a1ef40c681bb046e04f40f4945b0b2603ac022406380c61d1637e8744aa6700547b154f38a461baaa2ac5f7075145a6275855f0a393f8e6668fff105d365e8a98ffe936703241af4979a8aa1f7c496c3030eb90bce1d283a302e25462146cc592642280a0c3c82d0f222dec4408b9911ca0c84924412993aa263c4e68c9b03be386433985032759018e031811b28621ce424d86fd22d22a9c5378a2f15c22cb43fe89cd13a6272c4ea8129185631646358c21131e2d4440d862d0c5e207c3b6876f030e0a34835882d05e60bf4135428d841a1af42c38e8b0312365a0c3ca6f154e22040c38ab084df1dd411b936c8253272c5c48c21139a316464d8669165a28bc5378aa70e76126c37e85e91a564804094859d07ce20b4641828d010e3d5431f87e704de25e2146c9cb171230844e68c9b11161e4c93589b30fce09bea7a8b988253273462c9201165a34ac4eb8869139630844e98c6b185628bc5378aa7167618ec31e8567051a2e64a8988bb125a0c741f48417105a078417f826f0252049c67e8fe31be90a365968445051945a603186fd22d2282c5258a8329e62b74a95c7fd2a4b27344e989cb18b24c845e08c2110363a7c3b7951ca9e72b5c3348a831496282c37e85e903571ffc4e58c2113a62f0474f89d710d227349908c591a5648044d5887d1732320c4758b7b064206ac20b51698dfa1ff48b494f300c5061e4a481872a47154433954f393aa263ca799521815202943398a9ea9e7273464d8aa126421bf44e98bc129d21a7c8428c1313962e246108c59185617a4a8e8b29135653caa8ec62d0c5e2dec6958b98a2d31bf43fe811b0e72018c4e98c6b2a3a45a2a74c2450f222ee2a3dc9d710d2273464d947aa2d31bf4a749168aa3b029c05186fd2a37091c13754e9939a272c61086fd13a62f0474f8c9b154219a42f489ab1906273464d8aa10dfa1a7c4e98bc1210a304c4e58b89185653a2a8cc2ad00f553fe156905d172a00829b6c77509d6181c28e5169939a4c844e58c2113a62f0474f8c9b1542304c34f9169139630846418a9313a62f04842936d164a18f45bd8b992947273462c8d2aa6db1874a8c51698d3e274c5e0882922d21baa990cc5924cd45a654989cd19362a846098c591a5646d2842c03d00761bba4d5c69f139a326ca7a89cb1842274c5e08e9f182631646158829036e2ee4375803b0a5e24bea89888a80c7046ca18873916b2018c56f4065a4422c22031c6fd0ffa272c6108b2b14d62a8c51586fd139a274c4e58c2b18b22f045c4892f0fca4c140318b4f0c5a18bc40d881f0afe16045bd82d30a0e4db2031d3050d561aa43f285e900ca26ac0314e6f87d220b24d5c533135501963f381b7036a20b4372837480c719a45958a6b154628ac24d888b110a21eca8d892710aa22fc0318065089233f40699168925f274c5e089cd18b22cac5358aa314561cec24d86fd26422d3c314862d0c5e206c40f82d31cde1e44045888516f626b4497877129fe141c84253218bd21bf45158aa314d62cac33494a3105a1e4464189d710d22734a8e951b063f0c7c990551d8c3a2ce4a8cc5c12a31546e62c8c2b165629ac5518a2b2a26548ca8ac5071035528e4e98bc1139a30ac41481b722861bb437582450a5e2a54445907d1b72254c05c8dd6935714bc4d554318dfa50c43a251498b9a452270bc6fd0866385c017544385b20282501cd2b140550c6a518b6102362d6ca21944528621ce2a3dd31513c150c637e87fd139a272c6108ae30dfa51ec30e943116a618a459e89d317822b8ca8a8ae30dfa16eca8cc9cb1712274c5e082470dde0dcc23581010b6d545637e88291c19544e31e8b7b24862e62a74cb8d048e0cdca745243a486207aa3dcc9b165e)) (q (ReplayFast.packedGroup 6 0x326c30e8aff1602284c5458b0b08861a7c9908c19275a0b4443e88c7043607c4af88970925f15f408d86fd125e4222abfc6fd21131ff44e68c592a61307e27984311bca3ec2497c11b0c3a15f449793b9057e018c37e8c1f0ffa27344e989cb18b22f0461083bd903e206c3b6955b0c5a18bc8448ce5077a2bdc5438a0f149e58fa844ca132111556e6728af2a1132ba45298a8b21122c2a60fc6fd04561ff44e68c5919ee389c1948075046e1bf4abf84f308623ec42358783183e555a9dcc0790c0a310c98e95ed29a64e52497c57d0c3a24bc37e87fd139a316415e931d00c60ca403c87352afe17f42fd817509e24ee4aad557f99ee4fdc73ac21f05560baa5c9cb93131524be2be86fd1be21bf473a892eaab313cc50a492f8bd21bf403187350afa0afc334822b065233dcaac82eb054e12e44978018aab308ac3348329057e18742f48cf705d60aac15393f71366180c2788015125f068caab892f0ff9555e6368b0a925f24bc4d5cc6d160124bea6389d317821a7c84289cb18423a7c4e68c9b182624dc615881b0eda110c8c9892f1356320aa63cc6d15fd4fde63689708afb1bf497f811b0afa018c37e87fd139a272c62c8c2127ee557aa0fc4eb25954fde30e9579027a282ca1f881f075a2324aac82b5056625fc0bc860318ce4d5c92fc4eb1eb3067403d457d8c3a018c39a86fd0afa3d64a9d813d24be301457b525f8c3a54ec15695570c3a54ec09e8329055a01e415f957924be05e42f093110c060b94278884b0aca4fd49ab80eb04ba577292fc9c7137600d448689550c5a18bc3fe89cd13a6272c62c932117823084844cf572c7d3d6630e95790dfa181462195e1176a23240bb813d2aaa30144dd457d80c61cd437e87fd139a326c6158c591eb22c745968443103e15fc2c383ad019e15f4104834506be2bda7acc6fd00c61cd430e93f70ffa273464d8c2b18b2274c5e0925f283e23243fe89d317821a7c84289cd1936304c4e58c2118b230ac30e95791eb20ad415994c70c3613ac3018179137627244e389bd12aa18b43178dd91d3e46e41089088a98f06740b8860309e2482c9abc5e126ae00527accf59298e186a7acc1711eb1507e37e80630e6a18749fb87fd139a326c6158c5913a62f0492f9579283e2322abcc4f30972235c143541f8dfa018c39a93f70ffa274c5e089cd193618746158c5924be507c3e082810516509cab3c07b258e06741b05561a70201eaaacd35b074613ac1ed8ccf0eb9507e37e80630e6a4fdc3fe89d31782273464d861d1856316492f955905660ad49fb884b0dfa018c39a87fd13a62f0434f9085139a326c609861d1856316492f956109d6144c30187df0f36507aab0c07b2ac255960b88602aac313c43ab955b8aca514aaacd35b298f13ac3af541f82f205dc8de89552a494d6ea0f807aa4bf0af409e931d176a4d6c58e8b2d15ee110c2bf881f24be161a9adc2ad24164174ad8878326b54fde30e80630e6a1bf4a639551165a2c742218329055a2e543fe89cd185615fc3f293f6a98f187403187350dfa282caa8869f0652531aaabc21f20ba081c3c1823d1ad1555646b8016a98f0ab45ca93f72977301457653f787a20bac9888209043e37644de4a0b846e282c9b6c56126d9282e505828105164b2209ec3cd065204f25c9c035121a25540d589c89417305c963813d00f6153c0b883a9061a52ec203413d855a08ac175406380c604f4337cb6314162b9209ec06327ee018c09e876315ca046c5ae8b630e721ddc7af87750cde5234a638afa8cdf046c39c8b6316ba2b94aaa817f0ec61a7c5578a77146e126c37e8b3117262d5440d8d491eca278c4ee89e717323814610898f129653a4666866e9727046c5b18b5d15ca05c437e854f2aa219147b68afb042e3d945428b929edb4b1c7b6555582e205fc3b1869f155e29dc51b86fd0c3a39e4598955116aa18b4317881b1a923d944f18b991c0a53a45bd55518a9e2322aa7c66b1732148c80ac94b202904f6031813d27ef2b945b1811b16ba4a8c5b350c19f824fdc4e2413d827a4302aa2c1790bc2319c1d5865b05660052337cb7b0aa221fc33750c18236018ca9e4b9396621a7c5578a77146e2cfc2b390c10d3e339c47892af2376238c1a7843d06662e4aa9ecae516ba2bec10b8a8514814306a7a8b77103d364e1f48a02827b018c08d823716ba2d8c5728739027a402c8a48acd16aa364c58790c12971374e0338b9912a2374a999c78f08fa1baa6e9cb7b0aa2374a860d1490c3a57cc2dd8eb7224a165c9d580f126660aac112905d040e1e7412d4d939496305c1ed8d93105e27d44c7914916aa402c806ce131599364e52591491b261e0c1c6413d80c6046c5ae8b63027a1ce24bcc5510cd504f65988ae5218204f48068b0e827b2b947b2869f09361bf409e8b551a9254f460b807909d6157c4bc87830f361e7441585e713de05dc62c925692f3212c4bc553d955e29dc51b83db105e27c44f789f51c0a31644c794e91a56019c5cc8951202a1e3c1c6501596f615440eb866e827b158c1378c17027a191c80a50c1846e187486084eb0abe09bcaf98eb70c060554a188b0f07c20ecc63692a713ba1e0c482875d05320e52a18d2cb02f22712860c61d1eca2cc411b869f155e29dc51b86fd21822d54af9862d0c5e3adc6a4953d1416) (q (ReplayFast.packedGroup 6 0x571c0d58b01125f39646cb41ab905e326c34f81ab1ab11d9e15881db030e018c39a86fd04de24bc03d817f1a161a7c759882b105e1e443b38f9516011d9e34f84431bb21ff401489cd13a6326c9908937178235648c990850ede3ffc3b3492f9a160afc34f8eb3105620bc3c88f950ecf284c5298a8b0ffa0a344e642b183b6061c03187350dfa3f3c57f426f8ac209ba0edc063027a061c37e87fd13963084415882f0f060f6ca138c1683571dbc14641878236061c5ae81ab03b62d9a151c76716ee46e20edcb630f0a3aec4f78f31105906ae0c3811b16ba2d8c34f861d00c606ac0ed8afb05462c3c197892f275639e498e85fb02aa13ac278807b02d605bc2f389c50f3a0c9c15893092a260f6c3b193fc925f2c3c57d811b16ba2d8c34f80630e6a2c8430e86fd0eee4ee491789e3132236a44ee890513c623c45aa862f0c5a0afc39d8b63155e29dc51b8b93065e0ee41f88d3f1e2a4f843c8818101160d34470918a85472bec30e87352a761ddc19482372af21c841d682e5065a3cc467394e111e223f4471859f06924a6c59f80cf047a4a54aee41db8356187403187350236076c9d5931d0bf655d4275952a83b7061c031861d03560a8c587811b16ba2d8c34f873516422abc53b8a370dfa0afc3bb8329277208dc5aa95f30c5a18bca008acd125e278c4f38991131e36a45c981db1a7a19cc3c1854b28a52e4e6b18fff11021e44aa3492fa4ce454c317862d155e29dc51b892f1ac627c44408e050f22092c5dc42a3827a54ea0d5c18702362d745b1869f00c61cd459086fd1662110c0d582a315f62e4c8dc876f2c312e4e51b8a77155e2c3c197869f1726278c4c8895b11c636a45f1856d0ad6084442a887901be418a5c9cb0f14170ee440f42a3830e06ac5878b3100c61cd4590811b16ba2d8c5578a77146e187412f86fd0bd20cfc5058b551d5a061c2f486fd00c6097c08d8a3714ee2abc5b18b5d0e6a2c8459881ab161e0cfc5058b550c3a2e4c9f482a29417110c34f8d4900da1dbc74c892f13c627744c8895b1c0a24145054e9988861a7c4f889ef1322256c702890714150a8e11b854f05452e4e0c381ab057e0cfc58780630e6a2c8408d8b5d1662110c5b1869f155e29dc51b825f0dfa17a4a9a89e313ba26444ad8e05120a36a4505cbe30afe48a42b581f303ea2ee4414853327a206c45c941ab830e2cc403187351642046c5ae8b63155e29dc51b861d0dfa06ac57d8e9914162d52756c7c50afb1f1c3bb857d1ebd282e50595509d33110c34f862d0c5e35240368e990ede278c4c8895b1d593a6634f91b91eae358c44087911e16266c4f78e989e17110c64d8c2b1d59282e57d80630e6a2c8408d8b5d08862d8c34f8aaf14ee28dc37e82bf19ca278c4c8895b1b523ab20d5c1871662018c39a8b2102362d745b181ab0ec601b20d5c0630e6a061c590811b16ba2cc42218b630d3e1bf46a4806d0ede06ac4f889ef1322256c62c8be30b0e207c1049600827b1ddc09e492f8c5a18bc8a98d971ac63c2c4164721855a4c4473a89c485474db403d90892be227120d5c61d2af2282c5aa862d0c5e1c8427594310c05061e08d80630e6a1bf42f482a3288a24bc0d582a30236018c37e81870ff91a161e695a6830f51144e68c9b1c2e41440c394e52141061e4e58c21139a316434289cd18b22c340c38e598ede0eec40e41878dfa061a342c76526461a120c3c9cb1842274c5e089cd18b22aac5398a3316c22c349908e9f030e3964316862f22a62e6a0c3c25f233218142cc80cf030d41464e68ebb20a24eac85089cd18b2097c2cc80cf01ee48040c35051939a3aec82890a1939a415e62c9456a0a301e415f89cd18b2097c1158f87019e03dc6b6818793ae21a44ea8c95139630844e68aab14e628cc5b083e715964c846418187036a415a0d5c2a30236511403187350dfa17a40d5892f94562a8c5358b5928ca2c6c5ad87fd139a274c4e58c5911062f046108dab154a28e417e852f08de2a5446e893f1036207c3b5876920a2137417b41ab8546018c12f86fd1c9a27344978c59185606ac72c8d6d16de2aac539952516c13966a728b52835719a44e685e9035524bea728b2e835731646b68aab14e628cc5b081ab165d0a8e72c82a28afb153c34c818d0bf90a8e151857d023655fa151c92f046e18741de82a297271fa42b6922903e607d45dc88290f220e641c8887b030642821ded3ab1cf217ec27586150b310a8e37e87fd0afa24bc031825f0dfa27344e989cb18b22f0461082a31726207c40d82d307792e4e9f482370c3a4db42a7807b2be218742f48b9321134dd4a894b938cd21bf45c942a3925e15f403182a30dfa237c84455138972560c00b4285833a550c142835aa7d3007c9f45089960e284c5298a8b2a4a2c2a151c33f046e187439a825f0dfa4db42a7807b263a4224af8861d0a9e4c7411b936d00f61cd437e82a32a2656143de87bf0d261a640f385e2ab0b12e4110873528b6078c9e185e301e64bb2a89c9cb1842274c5e089cd18b230ac64d89c9131600d44de8955121a0084221869f26423a7c31d8c19275a0b44a8942a382fe153c98e89cb184227344838c590e76580caf085fd26ee05541f09323076648045c0876d072a0e4c3c182fb03fe0a8ca2d88e112aa243443e55838f3a516a844c17f139a) (ReplayFast.packedGroup 6 0x2a8485c8b5721f63184567900b098143ee30e869f14762acc59994f5203e19ac5cc894b0aa2149ca7950b996d62d7ca4c89cb19b227348a486470c964fc43228b4115ce187437e8b3320e6416c2d2847b21f609bc8de92c7217146f672e8afca1f72d7c34f8c9b29ea29ec51d8ab31f4634ac4a980bf204142e613782b307524d6c2fc81711a794116323864b27e217cc304854f1a7a334a7cec5d525a11f066b18767a06e501c42745398eea507a261cd63173222044a581d72a450ef69108ae685f30ac44f18cf70562278c489890900c6046c5af8b650d3e2dac51d8ab30dfa130c87d8b1107664c8c6cd87631f461db43b785390af617f40aa83bd16ae454c6b188791732236c44a88e70ece2bf4822832f17923e7485c82f88ecf17ec27585fd263a08dca4887c10eae1664a2c86152986270a1dec23727720ef229cc11b00c62d7c15889e316224c8c3b7876d076624245b2869f16d629ec51d8ab30dfa17a45998d2b1ac621e445688c50a721ce4591825f088637643fe89cd139630ac8c987670435464e003833b03ea06ba29cc73515ce14e4a4c50fb8236018c5af8b650d3e0ac44f184c319a62ed498e89c3056a3ca41d481c502e242867af951289872d7c5b586fd19a631b42618b108563018c1588b6a99a72dac37e8fa31cfd130e26187631ebe06743fe89cd1cba36f457e820906bd130e85095790986544c87d89c309e2334a261c177098639e48abc2ad0751130e0bb83a50752072415a89c3019a180c0ce84c2a1f7544c9f889c305664c42850c6090a9e3d7c85082ad0f361e749f8817707514286156957920ba4c444e14c2986061f7a361c6c3185238a2844c30d0749414619788b69a172c843028b5d16c61a7c2fd8d0b09a22cfc3a494171c5540ee17392c29fff033c6eb4fe392060dca7e4c2a507453b0647d836c9d5b158c22586930376176c0f44d97803246f269ecf5f0f3a3f2260fcc9b11de40ec4a94997a5e227223a2c3211add1c86583832f15e516ce58a86291631061e05480a50ce5018e08d818700c61d144cb43618b662c7a0edc2cf103906ae23a93ab057e3e544f889ef13ea33747028c59131e455c2d5881f0cda1e440d392a880c71d1403181871d81018e3a28ead0dfa018c39a8b21030e2d8c08d8b5d0d3e3acc5578a77146e06ac1b089f113de264466e8e0518b2385c6d48c1f0e42076c59f85b122ae355c8938afb0f2215cc7ab91b910f2358c42a888103e2068c4e28d191f1e2ed20edc6fd03561d145b1811b16ba1a7c1b089f11c0a264470b8c1f03b655144e28d971ed9076e031811b03561d141b089ef18b21bf45b18b5d0d3e27c470289911c2e307c39081db0f361e742f381cd2815076e1ed8063023606ac3a2836113de316437e8b6316ba1a7c4f88e051322385c60f87211d5a1cd469e89c502f22ed495b92f118ce52b42758565064e076ca298afb1f9f1d8c5bf4721a756207c3bb8329075a1c821b0cead0e8a06ac0c380630e6a046c415882f0f060f6c7b681790bc255148ea8f8f275634641b081cb015617942c84f6d9f8243044e287771ebe13cc9d590fa9d5b018c39a874516422d8c08d81ab1a162cfc23a86fd030e2d7434f8eb3155e28dc75689f11e1733747028cb7224e2f1c2d54ead9e6220ba74ccbc70ddd342e3029603227e342a6cbc67d0f6a05dca894d3d856a2f5c7d9875b09e201d43b1953b17c2196c104808d2965307e2798c1f02e218343004745830e1d12685c60528d1342605480a3152e11d42544b9388ea3eea1b0c02f227e43ec7af41db827a076a158c6fd1a11076e9d58c1726b601ec1d08ed91eda00ba0d5c73b030e046c03187350dfa17a40d58a3714ee2abc5b18b5d16422cc434f8eb303b62bec158896513de20ac417878306c23e54587436187b62cc4590806d192e1d8c59f954521810ac6221869f193631645f194f523723d5c1088d6310f224f481b84e112a60ccc42a846f1119076e5988ec10e6a2c840ed896513de20ac417878307b6305c3ba90c1192e551459f41db827a1bf439a8b210d3e3acc2218c9b185631645f194f50d7e082416881db13e227d466e898f192e2cfc1588b55103e19b42c383ad019e0d840ef8a0386ee2b32158c6452aa1076e5578a77146e20ac4178791140506ae39d81870236018c39a86fd03562e4c0ed82b10e762e4c6858d3d2975356610882f89a7b1a7c75984431bb21ff401489cd13a6272c64d8c2b18b24c8449b8bc1184235648c99085105e1dbc3b38d9715d1342e50b8a57151e2bfc57587fd139a272c62c9321184239647ab8fe297272a9c5178b1d16b22cb457b87fd139a274c4e58c9b1856316449b8c2123723d5c415882f06020a346b189b10f2614c4293936e851b36a43f2915a83b71cd437e81db16362cac3fe89cd139631646108cd9105620bc3c183db1f82325c59c954512fe13cc770875883b71a7c39a86fd0ffa27344e989cb18b224dc5e08c211d3e333441781db210a0a346728aec851b326c609869f088637646ac919305a20a323b3cf570422358c81b88b70686160a0edcaeb151e295c50b8c5923720a320d5c1db030e046c37e876703561ff44e58c212b6d1d9e37e82b19f9e2c220d5c1db030e1bf434f82b11d661d9c3fe89cd13a6272c4ea8c9b18b24c845e08c21131e304c74f9085105e))))) (q (q (q (ReplayFast.packedGroup 6 0x50c63fa8062a8532d645958c971671509e5898b1515d6159c828541f96162c0c57f94831aad505e3c187a71502005c00a801927ce26f44db897e9d5b026c04e87a507fe210a6dfd56d003236fa225c649089617f40c68eaca8170cd41c9406580ca2b7aa03cb5318c22b2a6c4c5671b114dd69108adea6bf2d4c56592e783be3fd27fed1a300920c827fcc0a1285130e61d7832f187126ce00b935e8d9718347fe40a193661ddc031937501421924aa840a180c626cc9ba8f5f02e222f43bb876301421bf47fc87fd139a3164365865d0cbe4b9a365c8c90c063e2c3654ff993663d7c9ba817100c61e643bb876301421bf4306953b170a180432f943709e63fe41fd8fc101294ff69918b0916161a7caa053e1939a316499189cd18b22dfc5744ffd8bfa05aca4d8ea09ec700549c490d11ffa3d8a750d3fd0bf926ce75080a100c61e6437e93e10fea4dd44d98735280e0fe49c3861d0cbe1924a1b95130ffa26f44aa89bb138e262c01a897f121a00844e689cb13aa0f0c196869f193623bc66c898f068e2f249d98da9224e084480f90bb1721501e3cc86052756182c85883290fbd4ff6a698598a7c3028489e8063108e3a8405087990dfa26cc39a93e10c3a197c32c95130ffa27344e989cb13aa322462c88ef178233644c795c729fe50dc1fc89bd1376271c4c5803512fe243401084751aae0f0c19691b90d3e449c3778573068e07ccac553e18f324e1e9b4953a93673a8405080630dfa20144d989cd27562324477943707f2197ca8989bb12fe25d4522c3c3148942c6858865d0ac943fe03b90fea1631e644219387097242c2750cea126eb028489ec6fd1be10fe627983f89d43028403187990dfa4dd43fe89cd227a210c32e865f11ae3a8289ec3fb07fa544c89e883f097258c49af88c8a6eb1e6437e88470ffa273489e88371f824f843ad82b31192197432f943700324dd29f0c7991f823e2c1d182b327c2197432f8019002a4dd29f0c7991f8255e42f093759cba26ea750ce5d21a129161968a44984f006461349b3a27a018a050c063014226cc7af87770fea183407c9171291a165489f87390c0217ec0c88649050a17924d9c0a10dfa08dc4d987fd1d4245c603a8ed89d43018c75090ff80f258c2750c07b027a1e644e68c591d4208ac82e875906be13cc07893f69367028439c8a4b1366523403d49b380c602843cc90ff1365309e00a93f693671d6c16c93be856f272c5c483728273005400c8138850b03cca754139a7ce2a044e48c971379028637e92ff050a018c3cc86fd027226cc03b807527d21d6c05087350ffa27344e58c5919b24dd49fb80ed2b924fdc2fe80cd0c3a196408093c920b616ac8b88b2c8143018c3cc875b027226cc03a93e90dfa028415b87fd139a3164613801b070a3c0a613cc2727ed0ade4d9807500c61e643ad813927d201dc14286fd056e4dd6a89865f2b3e17f215bc0f300ea0adcae480950bfa187432c80cd02021ff44e689cb18b22e2466c93c920b62cb48b4cf791601309e07695bc936704e414280630dfa309c3fe89cd18b258c43cc905d045612e43ad87592b5a0b6c4d94c2780c61e6411b82850e7245a403d905d02721bf43fe89cd18b212e43ad87592b5a0b6c16c89b389e64fdc4d980150cbe17f209cc28500c61e6437e8c2700ee05fc03a8171182e4d6c45e83db07fa1d6415a8d1909e213cc4e4898b006a24344aa897f0ffa1a7c3fa89cd13a6272c010813918b22f045c48cd90ace111421e9201180621e46e48e70984f018cb18813d050a08dc39c916900f6018c3cc82ad284115f61fe94b1003200544e442858afa018c9ba8739184e067c14253d1822a01029bac7350afa4dd403153b998da2c1a9bac2bd0f32309c0ce819f0eb602841af536f846a550a613c2bd2c6127467f789d11542300c783457d80c61bf4324884704de15f442387990c921fd44219387294a1d6c279936f0bfa153c61382ad26262c029b7d59f07420ffa613c29907b6153c16d82ad05b20d7c06787fd139a355448387e9184e520a035c0f500d54ade0d381e0a52b52bc2cc4dbb9b7628e25c7c69f17c22e3c35f5229855a4c42909c30b040a09728a4c5d50b21435e2ed837701e6079c7b95045a4c211ec5df83709f9f2854a9d4cd3856a081a17ccc6d1575046ea1e943306bd018e03186fd16d61ff44e68c590236484a158c0bb01c5046e37e806302362d7c17c861d05621cd4591904516d62d5c3fe89cd16ca1a7c64d884b1c2e272c66c89d3178223bc62c8c8914f628ec5598cd315fa0f0c8dc8fcf168236b46ab9127041e15ccac54fcf8786366c5b486570cb64fc4193879d05663f3c3ef90d70eb9334e37e8b5f0c3a1cd45918b6b0ffa27344ea898f0d3e326c6d49149245216c49d5813d19a548a65af861d16462dac5ab87fd139a27544c7869f193636a48a4940118c22b3a8a4cc5918562dac5ab8a3b15662ccc80f84431cba399c900887928be161c44a90fb8ada038285cc787178d4116158806305f21cd45918b650c8a2d045b5861d02362d7c34f86fd208a3c4c3fe89cd1396326c66c8e171aae1fa483990b915fa0f0c61c50b9968258348f142b180c642e458882b114030ecc50050b982361ce424d806315ce0be430e8b5f16ca1a7c5b586fd056252644c389e3139a274c64d8bc11c2e) (ReplayFast.packedGroup 6 0x35b482a89e30ae223f473846cb8d3e1b2a4e8c5730c562efa3e0cf5f0971055e0508b0f16c62d7434f80630fea2cfc0ab8b310ace134a365c84319ae1e644cd8ebb16cd134e19a82c391c628020abc06302ae211c32480a116ba1bf43028c4329421b2c2fd8b67227e1d94685878310860714750415781422c3c1d98b6316ba1a7c03181571662207c4ee87f51b122cfa0fac69f103e278c4c894f513ba24144ad844317c601b42bf85870ede1fa42b58393072206040fa87c082af028458783b316c62d7434f80630dfa134cb238d9b13c6277447e8cdd1c0a241416187f5167e055c4e88cd78dfa210c3c18c350dda2c84123873515c9055e7028cdd11fa2c3c9108ae502ae187453241579c0a23f44c881568587134c37e80a116ba2c3c1d98d9b13c6264498789dd120a381466e88fd2c8e2d8c34f80630fea0b0c4e8c61d13a2299659f8aaf146e1bf439a8b2108ea38ac21b8cb7217216aa161c7f5167e082447e8b0f076629dc51b83dd066a48844718393072215c42b9815505320b0c14f885b1cf24f5c46383d3067e086a0abcb3f07b61bf49878433161e0ecc39a8b2108ea38ac2208437196e1e243c381570bfa16c4800415787b62c3c1d98aaf14ee28dc9d582bf066a367c1c99361118a055a269c0a116aa2c3c5ae8b63155e29dc51b80630dfa2d9c3cc84d30fea2cfc365861d07ba0cd452888fb126a25944cd922115ca1cd459084751aae449c65b85ab1f7615cc1248bc710a2500c9cb4a5187663164483932307221d8c86f46cb8f322c3c1d988430d960f6c7af875b05320cd41c8890b13d2207a269c06301422d745b384d3133623ec3e28b0f07662d8c34f8aaf14ee28dc37e9431167e2e7414c922107ba0cd457283910e6a24244858b211322238c4f484751b5215c42b9932322a632dc3b78d630492213a4e8d22115c9134e2698b0e8cc72cbc59e87fd26b22c322d0c33512a5112e4e58b8913a62f044e68247066a29921d0c33512a615c42b98bc7177e18ac78940a18142511403186fd14a21fd41d085a10cc627445158aa314d62d645958b390ffa3fac4e689d3139631645e08d2b29861cd42258adf0a9e091c40d82bf0dde1da423d939093a34bec3314745954e3424547466380c60e843fa80a1288a1bf45ad8b61155629cc5198b2f167a1ff44e68c9b18b253d43318b1f0e6a2b8c5509451087a34ac9c88fea8cc7159c74645a18cc6168439a849b0dfa1ff44ea898f13a62f044e68c590142511497d8a2b154629ac5ac8adf169e51aca0a8787103e206c69582d329e5198e2d0873509360e8437e80630ffa1fd405089d08b430e8437e80630ffa272c4e98bc10fea0284a2294c30dfa028403187f507421ff4a7294e0874351a45288ff900c61684324860518865284b0685fb02ee05c439c81e90d321f1c3df850910864b1c03d83a10456335a2d0c06328d21fd405094450dfa472c3a2861d1e7e1cd43fe89cd13a6272c4ea8bc1171233644c795c70cc628ac5ac8adf1672091ca0a86ef0b4226fc2d383370672385a79fc6fd0ffa27344e989cb13aa31645e08cd9131e35b4ae38a2b1e7e2d623a2d1cb00c62944a3487f50142511437e87450e6a1ff433189cd13a6272c5158aa316b22b7c59c8bc1171250541238e0d0dde1e0c2d08843137e0f6c19b833906e6385e0878db88cc71bf43fe89cd1936316470b900b070a198a3a2c6fd0e72097c3fe89cd13a6275c62c8bc110d235b45158aa314d62d6458d8b4f167238ac3c4878729461d129afd13f0bf51d1640f881b05a61da45cc88e70e8a2dea8e5c06328d21fd47fc80a1288a1bf45ad8b61155629cc5198b53167a1ff44e689d51936325470b935f09361cd48058ae3280e2b2c315862703be273464d8aa113ae21a44ea898f025219cc2a88949129622045cc831d23954d7e59e87390b624eac305822b0d0a3e1c1bb80cf26bd53fe00b801912fd53865ad8b2f163e110ca285429a8522c6a979c5f525e53cfe58d8b39186a11d48938f131d331e1c74c4e4d977e1bba528c063108e0284a2286fd1e7e126c39a94e114a239344e689d31396275462c8c6b178233644c787f513a253945158aa314d62d6456f8b2b169e2ce4a359415048e159c40f881b21220b2c69594f38ed2130a4e8c9d5131e272c66c8b8913a62f044e68c59193651145ad8b61155628cc5a98b2f15c62cf4a7a85671542091c4e886ef0b460dcc69583e32369294639a87c5046e211c37e8e4d201627344ea83851936316464a87f514a2033ca29866328bd29462cc8a5106ba08949d554e19e7e1cd405086fd295b52b440289cd18b23aecaaf54ad95f252361e1953e9e7f018c3e28237108e0284a2286fd1e7e51a4a568e4d139a274c4e58c2b18b22f043fa948d1ada530e66c8b5916362cac59c84750ace331ca5dc6ef06ce22daa56c0630fea16c2a34c0a10dfa50f43fe4f3f80c6211c05094450dfa51a472689cd13a6272c6158c5917823364a4687f51ada28ac5518a6b16b22c6c5958b4f2aba2ce4a14881f1a5610fc61a862b0c4e206c1698f3ea9371e24440549184920db2a46cb5b165e2c7c22187f52c0d51a639c8063108e3fe405093ab0c1650c472689cd13aa316464a943d04561a147c38377019e514c6b6945f969e2ce49738ac6a8a74d7c59e543d939a3164a2b94e52abd)) (q (ReplayFast.packedGroup 6 0x4df2491c5fb1246180a82bc33507664c8c1ee93faa057416459f50018a8213da7fccb6124422b8a7c2cb3d17622b2a79fcb0716064b9c55d4eb181360074276817b0c052fae172819100f50bbe8688be927110696208841305de06945f54e5195ea1a7c57b427b8c0a09ea6c6c7af1f092f3e2a793770bf5032e0658eb10c0614342fe4bc3a63a0af4279931d20564fa25cfd45b2b960252530c60d275647f482582d90eb51ef619a938487af2e7c16d83d686a306fc0e48150827313aca12402f80c600bc393813916c62c845e187bd0c3a19647748a61167e22f45988c9706a236344b247bd80c600bc5e181390e521ef47288bcf0f321dcc8004e51805e1c9c09c8b2116c6018c5e187f5167e11d43948ae51b122d9c1a886a70ec639449be47bd80c61f143de8ff91e7e400695f95790eb6179c15a8cd69ff31f1425c8f3e9d1b1a9c3314bc382722c3c017872915ca31b44f188fd0fab48845b1466388ea055e9108bc326f904e601787290e4e018c37e81570cc6187432e865f0cb229843fe89d313962f0466c813906460d4466581710faa0fec1e883a48fab005c00c93e7002a2a043ea89bc82731c9c3b988bd2aaa04e2530c0630c921964393872920be29841a8877f19964eac53a859901ea17925e7c3510efa332c3da886b02e2210c5e794b1258e4742331c6fd00c600bc394872702ae198c74692ff06a13cfe3e283509d1b1e643b992bf2af21d6c25c82b50fea335c9f3801515021ff44aa8035137a25d448689c908ea091c4e989cb0ace37d45e08b8919b2355c0da937d0de21f9c35591fb1eaa14cc4424cd787fa1784049466380c63154331835098ab1dfc66581711cf1198e3cc8773270d055e03181570c9200bc39386590c3a1ca482f86fd0cc6335c62a8cf98f321dcc87f90b12bdd335e32486591be245c43e88ccb0dad298632486590f321dcc3ad8a5914c131563fe8cf9139a274c4e58c5917823364a6393c92aae1f5635387d494c316c45304157805e1c9c394905f00c61bf40ab87f50cc6210c3da87bf19ae210c3d287990f4e1e0c3fa8c551f9e1ff44e689d313962f045c494d7149a3a3479f4fcf8bfa1a647ddc1bb031a55b279fcc5920ae38acaab4c558ffa274c5e094d7126e1d144e58cd91712273462c8c2b18aa293266bcf3f19ae1b5a79fc6051886166434c8ed98376534a66bc7fd139a31643e88f988cc7018c3fa802f0e4e1ca437e88470cc6335c3fe89cd13a6272c6158c59126e2f0466c94c727921d1462acf3f18aa4ee4aab881b103e00ac23a850705a63c043538e2b210a1bbc3ea878928de4b7484e4cd780c600bc82f87270fea211c3e286d7227a1f4611893ab0b61198e017905f00c61f1436b87bd0fea1c9c39486fd0eb61d649e68a8905b2080c2799631012a572476c80ed019a1ff408089cd139631645c48cd9298e4f24aab8cc722d1055e031802f02ae335c3e8866920be29943fa83db0e4e1ca441386fd0bd21ff44e689d31396241c49b8bc11712336452692930e8a3a342fe8155038a0ffc17686631b372c2c1d9940a8cc7198c3538d9b1c5642143ea8cc70f0e3db60da93289e7f1ff44e58b89252629344e98bc1139a316440f95571e021a9c23a93130dde091c5694e8d8a9e1dfc74e47d18e521bf482f87f50e4e1ff44e683db14ca3164aab87d10d4e415a66bc15700c6335c0174e6189c601ea6cfc50d0c05366e580946f1f95198e3318ae30fce2e3266bd05f14ca1bf43fa87270ffa274c49b8745139a316439494c727921ff44e58cd913a62f044e68c591036207c62a93b92aae0b4c780802b0a0e38ac35387890f0e42143ea94a30c562e6a532c7990ee602820abc02f20be09ec30693ab005e417c66586fd0ffa273462c815684f717f42cc81c529a5055e74e8f98814352943ad8a890dad00be050806302ae09ec77488bd16ce0fec1768659167e192430e8b6316ba299475d88a31b36335c01785190f024b1c7e44d9b930a25943b28b55167e1a7c5578a370dfa2cc42b38d6d1b06416c2d2866d20aa278c59080bf034e264439a8db9261e08345724a6596ba2d9c3b28b630dfa2bec5428b7f2706278c66e8e05239a299457248bd91ae3d7c0b888bc8d973ba43d383fb1eda4bcca1b427b8142018c0ab8b6316ba1a7c5578a77146e1bf413d87f51dca178436587c5108e1ef411b90c116ce1d9475d88a312ca266c66b8b310ace35b4601905513c60cdc19c94811cc210f41f183e516f9335e0508b6716aa055c5ae8cd7065a2bec6cd85b12016166456680cf25cd335e0508b6716ba2d8c34f86fd19ae35b423e878725ea278a66bc76516c61a7c5578a370dfa335c6b6905507ca278c2b88573177e23f4702956884f70284031815716c62d7434f83db07f60ff42f387a50fea2cfc13d8b310ace36245b38d9f067239863b28b630d3e2abc53b86fd1ada46c44f189e9164226444ad88690e6a53d49878d9115ca10f492282149b3f2d9c3b290549b1313c43e08e61170909ee59f806307f60ff42f38b5d1a162d9c6c4832d15f6366c5da85fd0bf638840b8839d09c601ec1128359277e09eca5b4d9b967e1bf430293ab1ada2d541e689e313222294987820906be033c07b92e7159936265b3806307f60ff42f3851f07b62d7466b8b629a1713c47e74cd78eca1a7c5578a77146e) (ReplayFast.packedGroup 6 0x29a456e9539277129a61da837b14d14ca60d58fe303ea177c88a47c590321fc40d587c51a424bee5098a8b16062c045888b0925ba2c1a690c1ab25f62d3c6908b28a5f706ac7f181f51e8644561f090d918da18a44f49115158107d664f81ab066a07d45af907316464bd634f844322fd07d60d58c9f066a0f8471f84410d3e110c380917f0766159c50f8a9714be07d264fcb3314222c923e2c1ab0f8a472c9518c9f257f284c54592f516054a8e5a78b5715ba4a8c5a94c9f8356511453485df193e53346918335257d1f163e28b4f16522c1c690cb3727721a7c2b38d208f8b1f142ef8a6914262a2c5818b0125eb2c44971cb0925bb4d4c6764a6994d23f8e5af907318da1a7c690c335241129a67f18a118c5243623e2c7c5162229a458447c58cc61f142208b5e8f8b34843e28a3b14f62acc8ef8b23076607d23e2cd21066a38fc1f0806d1a821d8c1d987c52a162842331cb0116562c9434f8662a43b146c90e52bfa87e510293dcf5f0c36487628987e2a39b1c2456f518195ee2bb457a8aef23622baa800c01d2002180a83acb0915ea2d7c5958b4f20ea2b1a8bfd1810afd3bae57e8b2315ce41cc775516f8b3e4f5289ac01512fd257e5998b4112be2b3a870d5b916bd416630290318b9e16427f4c44316453b6616f82e106bd33a627586070bf5280600a94fe82cb00bc39887250e66015c3f6816516162b845b28a011db21fc4a2483b51e1a56dc1f8833513e223f494b4cbb95ee2c2c674961e940300bc392816516b21cc458e8b2d08861fc459d88139bce32ecaab45b38fda06ae5b28b0b289243620b2c02f0fda059458887331402542c5734165805e1fb4398873300ae1c940d58ed90fe20594584943f076a3c34a7841658e661c94398869f02ca2c0c5698aff160e11d4314881319c5059602b83b51e1a3f8c0b28b190b6652e455e4fe3966e2b6456090e1191648820b2c3e108ea416455b8add066a0592786c0f706f6175c93d4e1f9c120dca1b0ce1f133506ae01781ab0fe21c941b08b090e4a2ce43988b1b08ea1ccc56f86fd07e20cd412392211e1a23ec3c18a509a8b3f8c4b64361805e1cc43f887250e661bf434f83611fd22c04a418aff206235127f4c69f0e661cc489a8ad5284e3fa457551358e66330c1d9869f1c06159c8d6905f91c6278c7cc4e0395b22bbc1978e0299872b5c89a8aec86c300bc1b0869f0e621fc439980570dfa330c5818ad31602520c57f8247081a11d422191eb0dde2aec080899b06f617740a78c2b22dd330e017873303560d8439887f10d3e1bf46618b13162a29342b385a111f5330e34f8cc315b22a5c52f8b2508860cd40ab922129a211bc47d876d193631640188be31a560852661c3e10d3e212423a905f257e1e0c6619059156e43c619a921ca0b311d434f815699870dec2ee8cc307ae18240f386969a4f110c7344cc38d3e11d466187c50ace4bd49be89a31782240c4f991cd1f29330e34f892f20b22b5a497c44306b60d64067820919851106a1f90d886c300bc3988361088229a434f87330dfa38fc1f0892f07663504693905f8ace198a71fc5b321b135061d983e119c2349e50f8a9714be07d45924ce188ea3382534cb0316022bfc9948b06925f2b7459b8b2908ea159c82c48139c0e4df23e2d17f15b111063f8802e86c300bc392873315be2c24a9c9530835700bc39987250e621bf4a22905f0356204c3e28849046e0d845858ae116b22d445b28b61163a1d941d98d412646591c57b89e9088621a459690e116e22b221b0c1ab0f8a08dc01788491026417c39287330e624b742cb80cf06c22b9c5918b1116be2da47d18b571ada34cc4f18afd114a2dc46938ace86c31fc437b89dd18420b26ac4878514d106ae82f802f0e4a4bec0d58b0b16b22d945b087f1289251e20d5d05f005e1c94a2287330e621bf416481ab16d23e8c3f88b4116222c8c23a8ab314f628ec5738e471c7e0cd44cd8bc1088210dc45a8c9b18b215cc8a9902083571bf401787310e4a1ccc82f92fb25c60b24a2287f106c24d645868a3314e62aac59e8b530c523acc0d583b5298a2cf4314847515c62aac5398a33159643c49088441131a2774550892f22a632d46b189f119ba38142d594e9021222029acc6fd005e1cc497d87250e66417c16494450fe20d843b2878526864d621b0c5b306c14d665818c35178227ccaf24e6980920fc473453298c52360a97dc02f25c618142e786930b221f1c11b52e3805e1c9439886fd25ba2c2c5ac8b61165a2c742219528a3972c045978b2b166642c48e552dd805e1c9482f87330e621bf43f88c9ea3971d949a14e3f8eca364471f898d0f0a2f947234c9fa396327a8fdc44328e9327e58a8b3d164a2ce489e844329ae327c6c84ed98c0a310c2e794b51db216528e5d44525c657ec8e592dd186a266c5e08c9b2af64bd42b3844323f622d297ac3f116014b8e2ce94452bf6472c95f92dd95aa2c7c5898aff0ace4b8c75e52bf9b0a30d28fdc33516114736580946f066a0dd42cf88b4a39742c4860945d0f0a159c23a905915c545a629e8922a27b2d043c28b3ca1ff511461a899b1782326c4f9882d228e110c7cf50dfa6c62bf2860cb1f0f0a2c8a85cd46516bd42c659787851665417e3f6802e8cc72c4c3318ad699f733ec6eb427b84f6210a82cc335212a))) (q (q (ReplayFast.packedGroup 6 0x3b8e55c8ee31595380e5768abf02163b2a508c8490bb2158c40c869b0d2634dc0f3854f11eb2f6c66582df0fc50b262d98e030fda28440d58165254e23d45838b03162218a41648c01283d23d60b281ab1c061fb447a4a6994d22ca247aced511e94a9e3b986d10da65414118822927153b569538c6d13c63b5447e87732442473c56c52a798da278c76a895b24731dcc0574e0394221fb40d581651c062c1c581948316222bfc90dc3e719c1380e1da8e0322df1dcc36886d32a0a08b4111938aa1ef54143684f79845e4bb2771cce50d4e4822763c22917b132eeadd8a890ebd2f0e1978f99221e3b1c4f1862722dd28460d5816509361fb45e18cbb14222c1c5888c99960618a4a418a8b1426338c4f889ef13ea256c66e8c59131e379c2d2881f22e6140c23e83c51e0d28460b281ab0fda2f0c508837b193205541d98c6d13c6277476a895b120a1dcc36884331e2a475a64cd2fb0bf928463f6816503562f0c65d8a111dba2cdc5ab856707660f8419a8a3d222a23ec47e86a718b232645a94edda65231b276ac335193d32ee5808b29164a2ccc1f08cb513e223f465d837b27463de265dccbb16012f0e3f68bc31cd32c1c5818b111c373b747cc4bc38fda06ac0b283b50e42177c1be80511e86380c3b98bc309721b4c24c822d099a1f0c3eb875b151a38da701d1ad1f32327e4f189dd18420b24839923916d123d664f8b288e43380c50888f50e4239a247ace1b11ea1dcc3f286d10866349a734c3b322362bca70dcf9911ea27743538c212b122da2508cac5158228445674e0396522c945998aed157e0f8487b900f19693686104907a9a4f3b547cc4cc3834206fc0f64cbb87ba2ca45928abf21aa31c66458a3c9027159c34f881297d721242ec88191c3634da55ac4432c8d28f619a8da08b5f11ac2a584c488072cec57b8ae1159228f458e41ab8fe206ac2018cc302ca16bc5858b0929061a7c5f585dd06f60df470d8ae9235a2b4c55a8afe97d72c0c5858165157631c457f85d917d531c62218475081a35ec569896506f230ac6388ae88b5f100c66185af16b22cec1ee83350ace349c5d88ac906f60df465d4d27876623ec47e8c5912a63b8c3f68b651933326440e45af8356100c66181650b5e0f7419a8d2706f60df457a8adf25224882693cb390ace349c563810b1762240448e85a90fda11d469b8b1a9a4f17642ee8b1b158e11d490d8bb08b5f06ac2018cc302ca1a7c69385af076639a41bd837d1c36380c58a4e69866a0ecc424816515822fac58a84430e021fb45a0911b1cd22bbc1bc8ad897d71fb469b45af8d3e330c42481650ace2fac1bd837d235a254c47d899b1c3616bc5264e1b9092158c68f8693028e4794266842b2ad52fae34f884902ca1fb469b92a717d534de42485630d361a4c0cc854f03d2026c04c8e1b1a6b1f8c3f087770f65349e34f81ab0806330c424866902ca17642ee8beb26aa34d41d98701066a1fb469b8d2722360de45775355909217642ee8beb0d3e1fb4953cd3707c20cd42b3869f25bd330e3f88b0126b22cac580837b06fa330a201c1ab1092059440c85c308062c2c5808b092906212440c85d915fe170c58185dd1576015438084750d3e042c6bd840d23d6259456990f1847a326c9aa82929a4f34d46938ad897d70cd45f550958d3e23ec47f88fd12a62f044f885710ae64ccc65b8f0f177d34de8398b2316822b3c23a90f097d71a7c55e8ac10ace204e84a85ae880706ac0b28849103217742e185d90cd24d644098b591a6e2b1c58d83dd0ace042c19a84750805204e0d58165109220642ec85c30bba4d645f58b3b163a110c4094beb909220642ee85c327021fb45f585fd0d063f8c63692a713d21e0c43487e106323f129c0c69f109220642ee85c30bb246b43f6938115fa2ae457793858ace44529c0c3b322362af45608ce71c0a16ba9accabf07ba2c9419a911917614d561048be2a65327a44348cfea5f7180c15e850d27324e0430d41ab8fda06aa971c33523ce488295fc8e319cd06ae3f881aaa3071c04b235115866a254c47d931e835706ac5138a67153e2d3c5948b0716a22d5c59b85670d3e31b495390d913c61e3c3c8863d12b6238c442857f06760cf493c4fe78ace3e547f389ee9fef339434f9208835706ac5b295772aae27746108cb51c7f1fc459d41ab8fe206aa5f5c1f506b60d74a4a8bea9ab70b9403d4d418ace22d67fb8f94835706ac45a494d929a154245aca690bfa055445a8d4114262a2c9718b029a830ecc63691831e2922d67f18b108b5f159c34f88b51766110c38089b728321afc3c1935483eb03240c780fc835717a40d581f514ce2a7c5a78b29160e2d5c2d793b90d3e0ecc1f092a70a66278c4ee8791120a0cd41c988e30362159c44541ab8fe206aa0fac7f103e92ef6381930e8f8b1fa45de835a83eb07d453492bf222a3f8a0facd4114d24afc0fa837b06fa0ed20fac7c5057a05946ad8e3f076a07d402891e5099615643eb8499052e007c11c4e3f857a4e640b2835b06b2067430d851b0a1a144c491860329a6026c04c81bb151205443af87b30fba09fc1954d4194d24ca495f48f591ea2b3c88e8afc91eb348419788f49a43284457744419c7e11043808d4094d3327c58048f59f32278c471856711e91f160b287c50fe206ac97d81ab1a42) (ReplayFast.packedGroup 6 0x13842d949318a463c1a270c93109c2109c5344d218d561aa434f87e50766207c4f189e712b633744c78de718f2375c64b916320b619ac05a92471fc129a60d5861d0fda3484534869f19321c9476a4c99a1b22d7a270c42709c22c2c59d8b2d16a206ac30e8e6889c31384498cb0316022c1ca4187ed16220f9c6708c9889c324c427047c5985631644a98cf70f8939a62b38c6d13c6279c4ad8cdd11c6263c63c8de71bae458c888833d0676407c336884f03be22440704e03a86e36e2498c1ab0fda18744988731184a380c19a94ff0ace238c45b89e313e2255c991882f23ae1d8c96a8b5e9c0753fc2b386b1116a3f8a498d4ff066a24c2690cafd1a422bca270c7ed14d1109e0e093d7084e1924587861d21b22daa213c1c116c6138434f8b31167e4f5c30e842716a913860e08b31167e2c3c9eb8b63065e29dc5578a370c3a0f7474941c1a7ae18740e0864b0c8e19242708e6916164e2434f86a716122c34580833f1a27344c7014e698c92187473490d916c939a630e864929e60cfc34f86a71cd2380e83a92fb0e4a380cab88b3d257e2c7a97dd56316722c6c95fc82f23d3300464b507596be2da43928e029cd31924323864b0d4e1a7c424873120ea39a284fc5d910921cc440c8563193e1f8c369801705be09f411950758fce47a447e8fe7a13e48f2734d3f116be2da4689c773193d13869eb81c10c9218742708b2d16762c2c7f38b64911b1ccc97d44e1a7ae070432486470c9618746898b0329064e245888b010bd20bb45458a1314a639a457f8475192e4f6c66f896519ba0cc41998c2b13e2456c4178f2d07d6217c5bd894710a2138421a888c9cd30cfc64f876327f62dfa1bfc37f103124c62b3891b12a624744f78c97126134762ec8d1c9a274f5c0e086490c8e192c30e94f31a2653fa693c12b1031344e2b3832f123622dc4a9891d13ba27bc64b93232bce1d8c4988c9f90921cc42b18d1292633e545914721864e53c20e0d3d7257e070459d8b2d0c3a2d4451787e519ca278c887842712b633742d28523126107063f6833f038239a2220ca890eb507063f6869f0fce1f9419f83b50e661c840e084411c06327a220cb5f08822d3a390c33f0e4241d2213c7e5067e3e64693910f13c600ac4ad8cdd084e169277fc7e11dfe1f6aa94c4752a49542e00a80192a1507062ef80510e6e3f1c33281cb03823cdaa92c0150032005c4de550b802e27227fdce29069208447fd52bfa57e4f5aa7dc77329494afe19f92bf0fda39a295fc61d0fda53ec95f94ffa1b22d02a7dc61d29e7436459954f18e661f6a64fcc9f067e3e62a74c57108f637e27bdc5db0ac63deaa73cd63109e035c1a440a18ee6211c3cc88430fb21d6405085632a09538645990c4a57f159c95f54cd93ba31b29ebc1ab16c653343538b67161e0cfc9eb54d181be1602a66c1ab167e2cc42b392bf161d4ac62b492b09e0f009c78350218e06408243bc78d10ed2fc63828bf0a9930144ad74c4d8e2231324dbc701136d530e2b485f0a85b0dbc087810d285941a63819068a563009c95850438a66410a6e9cfef1ba53c1e7f78f06a5533fbc95450218d8e4082225c70708954d5e0bc9356a9731c3476b52a5814e4a92213c03d084d52d603a9550a94f0cbca5354758d6251d2960c22f2581337e23e8cde93b71b1c4ed53a1848e4e82a40c6ff1d3d28363848a0ca8ff19746c454798e0653a22c6c0790b1951ae2c79620a82b1a9ca0a5331865e4cc2035c60d00d534f603a8d3ca8d305c4ae45451865e56528d7c563235d30961c38c24a7df13fca735379813a4de292cc4ff24b14b362c792cc908321049f752b383764aca93bc42d24ed008e1748022a57f0cbc95f5441814a029c20c54378c5650c60eb866ca84f247444385a50c4e1382418c3e90f2220c26e5c69f1b9550963c4824b2911507e3148f2ca80f0c8420a53d783564f5ca03540b8ee612e29ebd3d71ac20cbc0b28b63167e159c6728d2713c610cc815869f22062d72a03cb312807358457653fb93c646b447153e981ba35529ebcafb27ab51fc4004a2188d628829e6cb4116222b3c83991e7866a479c51e53998a7a13324afc95f15f94e5e3f18f810ac94e461a4905111d93cd679a8b2483571fc40d5538ba4422b72962cb0d16222c2c9c38ad307ce1c24b168a38a2df378c14a4da58ae63692746c22925890dd637383749c0745bc87e42c98bba4bea0d5c2c90356380c3f68165109228449539381270e53ec61ed3871ed647a447e95c11d1a0cd461e5387845e0de49624293852e0a4c193825c9d1b3a348f488fd147947a61f083b31226278c4f88411264620b418c876323d13a365658abd1d1a2ada9c0c5dd06f620629acc2091c514a4e67388fd11c6427c94d511b8d3253242ff4e038592380c0d550fd8ee61b44369950521f9380e0b287ed142221248d692931c062c2c5968af70766446c6738ecb159223c40808349019e4d649aa5293a35a2c945818aef07660f7488d8ce7158223f42ee929325f70df440c4e03a5f64d547a0941b1c064d6642485dd10320df402b814b03ce0794665817b0da20074a828d390bf54d562fe86030a9e5414994c77f0da14bee3b9916f19d21b443698461140a2e52701d1ad1c062c045888ae9174e2aea701c3b31c06159c7718a3d11f623bc4df8d4f15f1)) (q (ReplayFast.packedGroup 6 0x109caaa9547050e05e425c954101363504aa280ed1946202c1a9880f24520e94195927b2979328eaaa84b9013605e46a0954501da033c964835900f20eb4a11878319462cb45958b33071a2b5a66dc56719b5551e3fd84270b5e55541bc813d050e05e425c809b1a8254d4aa2944b019e0eb46518b29166638e46764ca39946375a25cc179080e005468c83a5004612e2a9ac17901363504aa28357262219c4a9a554582f203347d393569a8303a408980cc850f1fec21385af2aaa265c6a084f32a8a551c04d856720e60a1c594867119da55761d68e38aaab1e741599420aa8f13cc2d787fb084e551404d90ef050e187433883ad258e145c512846b1e9a1692aa2c019080e1f0403b8c169a83270c04a80970126350289ac8bd002e52c489a435382f24b1c1a984eb019a3e9c3015541a88608d41729310aa7304e403d553582f223242f08603073613acab049978fda265aa7fc65f19ad3c6e3be8f1a9b4308a466949978ff6109c2d78da10e4a265aa15c5671ca5265e9e68997003e08a45ed80772a860f3c0b8935b074a0abc203809b09ee525a4cbd3cd132e271a9e6c07504622f6a4e3d2c700f605c42da49978efa1b449e689970efa271a4cbc50b08aa145c4cb53cd8a16115428b92f113854d66676921b8f8a27ba4e3c5670da2142c22a851725e2271c9958cec9b431fec21385af0e4a502ca78877311ae1b4c11482311b42305c963807b285e101c338809301da4d5a6d0c45b09d6115428b92f11392271c4e189bd1316159c90d4c3d86f630f2689c72d270d30f696392c906b608c4079807a94131b5c11b86d28b5f1fb45048aef167616bc5a08ce50786278c4788c3d227a1c949ac4c3d9da23392504ca0915ee1fb45a88c3d16c928262d787fb084e28246d094ff0f061c943c28b530ee6502c36988d70eb21d6c6cb82d902ee341ca118d130ce2072ca154da18fda4f342d7953515fa0f0c3928ce513c6256c4788de71b4238a2a9ac5670c521c949fdd32b19c5282650489f127f633d4a7fc7ed16ad520e8ea82b8a7f71fb49fd8a0913e236dc57e4c2f87861b4c36884330412379c6178e28a7f728246734e8388f63a0a9edc98f22e528269e685670b5e282437e87ed27b62bcc9fd8afca7b71fb49e685af11fa159ca4183c312b6159c6f3843329e2207c4ee8c211b6e4f6c5b454f3963e1c245714a09a79a159c2d787ed14122bcc57e872527f74cac6db4a098fda23f49e6856729064f343f68a0912b631e484b93faa9e31c9488153fb8786207c4ee89e9184221a4a208db715ce38148a188fd048e084c378929b258b0f8c6dc4a0999ba256c9e685670b5e1fb45048af315fa18a46ab8de71b6e2bac21989f5258a263c7098ab894131fb42d788fd279a159c50493fb29072d5c7f3c32d1fce43fa9fdc72d1c0a256c6f38433258a440c67289dd184236dc5918e2b16d14b1639685df1e86014426787cb0da128269e687ed14122d5c5d38ac49413256c50492c5159d353e1968d4ea7b71a9c83a53cd8b5e4f3459653d7a8de393a899d13316fd4f365768b290fda2ccc6ef87ed07861c9447893cd21624d663b993590da54f3659487ed258a2cca97dd2e917c54b5619683e728594b166728cef1b6d4a9e1fe9134a223444489a88bd140144d60bb867d19a144461fd94b107fa006489a4cd18132197c66b8c9989e60a1a2bec3fb0af9214e4788ffa8b5f1fb42d78a87141e2bdc5778aed15e62bd496e8afc8b5f1fb48888c990b5e2a5c52f8b3b166e2ce4672869f13c627744ad88fd1842282419683e721fe3d4c1b7882d190603047ef45af99321fb4888856710a62d3ca1f8cd119ca2b1c4f189e712b633744c78de72852169433584330e62177c2d748538ace4a9c5a88ce513c627744ad91bb184231f46f39097196a110c1f48852a54f159c923c69f21fd472e417882b07b61e0c7e04c998fda3262888cb6516be1a7c83990ff99ca278c83ac32d11c53fbe27895650f813f8e02891e490a718a42b38ce513c6279c4ad8cdd131e3f6c6f38c7922c63fbc42990149f172c945968b2b21622c4c1f3870121fd350600a8a812a16006400b8d9727ce25fc486895525b9344e04c81770bfa180c2868f8b057a186c1d4819d26ae341c27b801f0571341e27982b5012532665928b29166630f67228cec96db1764395881894d3043cadf43bd821e04345be41ab877a2ba40d5864916da191c3928a6915fe4a9c9624b6d83562c04323861d16162c245818a691b062bfa534c7310cc50ef653483bd0356192432388490e4a4e0433192a71879198e42485d90ac6206495d92d2877b0ef40d5864916ca187486c43bd94d206ac32486470c9618741de8b4116724f9c98d8f950ec61d944f88849167a23f43ce872124422b621dec1ab0c9218741de869f19310ef633181ab0c9218742b38d4110924f3419a938112a61ccc47d83bc8cc706ac32586472a161924599861d23964c6c424879d0ec61c8464f866294d306ac32486470c96187457b8aed21a229a434f86a71ca2344c57c4a698356192457e8aef0c3a350457644e1985631646838de6884f13842138afb167e29a45b1869f16ba2d545878b311a4231b430e89e302ca256c47e8de70faa10cc5b68ae49dab077c51e88f91fe929a62708b31161e31b44f18335205516ce4cd937c89c3) (q (ReplayFast.packedGroup 6 0x156c9aa86090a9e0ca47c082dd22fb3b441d14db5850e026c6da87b302ee1ccc42495610c12153c19487db1d570b7476883a89b6b0a1c6da8777179d36d61438db507b605dc04d88490e660b2402a8bfb0bfa2f3c19482ad1a6a1f6c1d4854b0d061e0c1728819052208f4755812b82562bf2755ceab15da446e79a8ec89d5744342b38eab065a361a886caef24ea2b0287ec32d1d572ae45758af715ea042c23a84430e0244326dac17710921ccc16485e11a2304740e781e323b92fee14388490e4a446c323864b17f63aac0198db51a224a3c183830d197e1f6c3bf935a9a2343f40b881f51996163403d85611a2232fa87ec3a507564b1c1818cbe9b6b192c392884906fe19ec6da928f1dc70c1c3f04eab97f60a1c88d864b0c8e18743928849270243f47558db5251e0c1c3f08cbf0fb619dc66581710c02541427b801f203136d6771817117b645f46da4ee3a3ba0eac30482af0c02541480c4bfb850e446c32586470e4a212416480551a2655fc1938cbf2b0605c45fd83ad21112fee143911b0c96191c42487250592344cabf95450c3a3744771928f17f61c82771c28722361874424872505920154689864b0c8e55fcaa28dd1064e32fcac181712af62fee3b18ee30fce1fa45fd90ff15d92fee1968ab915ee2bbc5fd8af89ba32ccc5a08afd1ba22b3a771d3591dc62bbc9f98ac09dc7159c7448ee3159155ee4248721061e0eaaaa2c77311ad446e3928287109255ec88d809d0ab6101caa2958b26aa18242a78ccb1f02559616b82e1074555162ad872510920b249aa86090a9e332c1948f80a6ab1a64a6d85fca2370a1cabd911b2b0a562c9aa80332a8a181c304854f10d65592aa2c849176a4584aa2822904625632ac7cbb5055e0a94ac6cde10129458696383cf0ac24582019d3e72a4a542c540929d006654ca9aad58b0e4a2124abf837f26aa05c46658bdb0da245f45029505074617ec34193f4ab17015c39288490bba4e049aa817128363d046658bdb02961b448be8a052a0a0e8c2fd928f080e0c1c34587e0ab0b0a1c392884905920154689957f064e32fcac1860902e217f2ac1c3270e4a332c03d8721045a378c148557fa7ce542c9f8929d174e434288dc84929e21dcca8295791a7211842b086930bba446aabdc725050e05dc9aa4eabaa164fc400c8015002e4f9ca928a812a6627042b384750e123aaaab6ccdd2ad955c615691fd0ebd55b65978b61192e2c7aab5d3290da2143c03d556584623172ab1c87f082555860bb943aaabf0cb4939544d993205dc2f0867d0125326604c809b19310a1e3f88286a16342c459649c3938626f44ba89c113161c24a26555d946629cc5558b9aaa8f28ac5358aa317354e2e9c58b06aa8b55cc0b89089a1120ea2a9ac82f2aba4c42a80c7e30fb20c24195545796362c74860838d15a9512e4168e071b554d6667183e726b150be3b28af89b83370440f542b864e0a5211cc239052550864a88550a80f206c9dacce528ae1d9457a5359957e2bb41e18bdea5bb332c368527b9472515a93cc3e706dd44e689c8ab8a43735d457651958c0646542fe51d9aa022a92810c2e504753b4617483d89c4b510c1d14d418d3e3346380892e974318a44178ba11bad2fee085836386c63cb248bc60302e2186a143c7ed050d16be89a8cd127cd0a1e1438b3b1682245c59e913d0b5e2ce44cbced11ad916be1438b251682245c59e8b3b0d4e297c54b8a1f0b5e0f9c51c89f113de256c47e8e0518b200c440d881f1a561da43b583ad10f2358c4cb8ad9048e4ef46488855206e10742bf4997845e512a48bc28716822cdc59d8b2514be2a5c50f85af0ff6109c4cb8b390d3e12e45fd8ad90e063d941c682471a921e3c3c8891713e227bc47e8c59247a34ac3f48ca310f1245e1f38f5319c62deca8e8b9913d207741e3891697f70f9c59d8b390d3e2c9459b8a5f152e287c12f813d17f6206c9a589e313ba18bc31688fd184220b43c8888519461fa49da923c9947256c471857f06720cdc93c4bfb8d3e1db43b78bfb13e227bc4ad8c590062207c69583ad10f247640678ca30b0a238c21e8dc8994723f43f4856b10aa092491e4bfb87ce20b46418f5319c61e44a8e8b7b011627a45cc88eb10d207741e39406932f0a1c3fd84270b5e1c94a0594f10ee612e4aaa93cd0da64f9c0bb8997004254d46a083552a89265e22a942f182d0a1e4cb828719462fec59587ed2c762cca5fdc7ed1946265c2d782870bd238942b3944525462fec1bd921b24f641dc40d89e313ba26444ad8cdd1842379c7ed8dd722c610f405c8ced15662b9c56780db204149ee3b28fa314662aac96e521b96be50fca158ac69947265c14387ed19462cb45948b2b166642c459786291c61328e4cb8287194638965ac8b6516c251243b2934a994716bc1438379132e17a45fd8b4f16ae2d4c1f387850eca3d1a5fdc567288a328c90d90770f8a206c4b2898513de278c4f291631322256c4d48c791fb6379c6eb843d019e02e41ae82090d8238945598b69286e0cdc42a894117f62f543c3878911092fee26e93ef17f5486e2b3944526b23e8a712ce250dba36da651c567288a2d3c5af90b9243636da29cc33910a90a1e3fd84270b5e12e43f6828689730ad4aaa94210f36005c0bb83a90a724b1a1a9c10f20b50a1e2d789970ff6) (ReplayFast.packedGroup 6 0x338cb23956d13e103f61438305258e1584424938101f90c161d283a302e205e4a21957281fb3dac143884901fa1f843ec861d060611941d183ad0477515c7c5823b1a4609be8e68b5884774e34221932c81ff00cc0108bfb01fe1e0c3ce94451a22515c7c5823b1a46334211dc98b13e233d207fc03300420a1c5fd83050c3a15541ed830706220c3468880ff0dfa20bc4f889ef132223f462c823b04de11a44c5945688d3026404e945b172a54d404a426f965a4f5c576423b8dfa344404e84970ec620741d694cb262208eca2b91fb1f1508ee1378469047503fe143861d00ae21243f087db0d0219ec3b1837f01fe4c441d68817905e19de677881c8aab0c1430e80330042015c1438bfb1092205c34085610cee19ec62e809d06fe36d407f801d0aa903fe53e814b1e8203fc0cd90889b6b0acc78c4817860a18740198021050e2fec424881718bb1bf45e68d1128ae3e2c671898b13e12f3615984650eb5205e3f087d906061194341d1f522f911967af817107550c160198021050e2fec42486830dfa0c141ed830d1a2211943e3875b28ae3e2c9c6898b102e1d94a3647b5a5224f5a232cd1107b64fd43b1846528ae3e2c4c587b4860b1a0c37e8033013a125c010828717f6178420194bf060a3444a2b8f8b1316278ca03498b932238148fd947288072124390854f054a0c943ef83170046100a341c0330042015c1438bfb1092344434183db060e1f6c3b1846528ae3e2c40bd44519a2348c22194770f6b27c44f18b7f21be20b211dc099013a28943bb8095047652ca341c28701fa158404c88490bc204843da86090d161a0c07f814b06fd1ed6ac785fd02e201ec19287db062e3b44201cf3b04b10c167e08a25012903f642487e1064a153c390403380422fec143884901fa00cc18284030f7e1ed420385e10e42181c30492c71c4a31723dac7b5046e1efc04d898b092e1ecc0df84b904de289490f92c7012648a42a74403850e2fec010830501fa00cc37e84030ac2156c40b8407002a006400b93e72a4a2a049f88c1707ce53f44e04817a58e05dcab083a90c12153ca2182ad10d655ca201c8490806205c20385e11ba21c843ef86070c12153c449c2e718b9205e424809b112606fc90f869b0c0e18242a785dd102e21ac62e82251f41224e0bb8dd1074a47541d587df079e153c5e69632880712e41378465258e305c3ef9579080e0cac9148092860b0a1c5fd80fd0066212418284030f7e101c0df880d0d35100e182828717f6008407e8033080e05dc0df8403243e224c2a782e105ae0ea2201c02117f60a1c07e80331a220c1420381bf0392026c1ed86fd00ae15843e395610c12153c341936910d6515c7c5938d01fe110c0a594770806278c4f8927a99a32ce457a856721fd224e68886fd050e212434d87df0bba1d8c23294571f164e340368402860b0a1c5fd802101fa00cc37e83050f06262c6888cd10f36515c7c5938d088647ec4c6899517ca30cc6f394d6860b0a1c5fd802101fa00cc37e83051ba2224a688cb6516662c8c5af8afd15ce0f0c196909291270a1c449854b0ab628049f395252a162a04868869f08860cb4a0c4893850e03f442487df08ca47d4768849507451c869aa85dd0d2512567ad8bcd003e005c24a889288cb52d47af430597f60a1c07e85e1006605dc688828702ee17740f293c323aa153a07ec61d0c8e192c50093e72a4a542c6c18a80806700845fd828710920c140198407013605dc07e87b3193212e423294bd01264db42a792c7245103f69f68561258e0ea49a482dd1bc500ce1438849060a4e040108bfb0bc23744390898b0066156c7c0879b26aa47d42a780fd0b191c8628a87db258e305c3c091f505ce55ca182c02117f60a1c4248db506fe3dac1828407013605dc2fe86030a9e1a0c9f68d350f661d5c17083a8860b17846e887210f06262c668855b1f020c149aa4db58042015c1438bfb1092177440c8db507b6101c04d817703ca07242fe814b0c0e18242a780ff10d648a47af83ad05c21f6c3c18e41025536d66da8dd1aaca0caa6dac5e10e421e0c4c58db519a24fc26dac55b1f021a4c182c54f00460c12668d53314020e34540498b813651343d94721a7da14543ed855b18ee05dc0b895330032005c5008a8127e243447af8703267e2702010c28710921ccc164805500421874323864b1b6a0c9c390837910320a5433d83130fc11c8614388490e660b24010861d0c8e192c6da832700aa2fec4c583db251e507418687210fc2145414887630a960b9c03d817107520eb46e88cd115da3cd471e4cd1a21a159c87e85671d122b249498ab893172124193873313161c8428a8cd123ba0eac15991f49b6b4f9ca92950b15024fc41f392be80430a1c4248733059201540108099064e36d41bc8295052e5074127822b0bc202542a78de09b6b00841938099050e212439982c900aa2fec6da928f283a1c8428a829105ce378e2a788c90f0136d6010828710921ccc1648055064e1ccc4c587210a2a31dc668c17100f63b447e44c77a57a17f24c5c099013a0c3c6f183ab074631dc1484021850e212439982c917f636d41bc881926b2101c2f08f03045608842a78de112fe00844e489bd1316458434f856719a14d6604d81770bfa153c34183291a6936d614388490e660b246da84072afe))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0xfec1d342398472192432f865d0cb218743f987ed005e0e5c2f38b0f07660e848e0941308be05542b28cef0ec6415a1d0cb63167e2c845ae8e990e0216c42199382872f1fcc3f6802f047219643248397107651aca09845708be192432f865d0cb218749aa8a8127ce0054a9280172712365c23a8705138224344aa87fd0d4e27344e989cb17824554377878707414d56324865d0aca33bc3b18ccb0d9e4d240c8835ea6934f844004cef8f4e20d43ec483b8b321644a5785e501ea55aa1cbc2390fda1964324861d0fe620ec219941302aa33bc5ac8b3916362d6c58484750e0a0ecc3fe89cd139631644838cd922aa4c8c6ab87410fd20e5a677ccef16c228cc5398aab167a2c7c5868daf0dfe11d44e989cb126e2e2466c91550946449c29387bc99df1d9467792dd9b5e2f2e5e593ac99df2c7458583b30e16591a41dc5b127a908e632486590c3a1fcc3f6823919de1fb43f9802f107547062cc85910bca03d496e4cef96ce2cfc5908b5d221a3a645908b630e022cfc23a86a7155e28dc2d88ebb086625944cd91c1224e33ba74ccb6316ba1c04886847516ce1a9c5578a3715f62a145bf938313c6277421b8cdd1c0a4554677ce990b5508e63f987ed005e08e441dc83b106a192432e90170fb21df4665817122de33ba11cc65d0c921fcc3f6802f106a20ec77f86590cbe08e42199349064e2a04a9287052a5d45467898801021e272c644915522a21e1ca4d534981fe1ff44e98bc1139a51140198ebb267935ce6b98b60a5fb1e9ca0b8a010dfe2a028b7c65d02e2066c30090891f4213da11cc6490cb21fb42d887f3005e197c32e85990b22179407a8145028608e42b2807b25fa4ad4194916f267d4bf611c85651002274c5e089cd18b2505c97e933f86520a5c17387dc847320044e98bc1139a316403c8683265a08e407f92fca67b2d8459e8b1f2ba22b8a996c017055e52c41d152fda88a45f401952f386ee4e8a95fc3b915ed4a4e0ba9194a5134cdc61b46c98d9208da93dc5fb013a02647698ea0a4ab4c8c5848ad329722ba2914d4cb22fb45f46b68af8a43f0fec97951fb9b4a45427c4cf111f11473697e8590a2fb35b4a4651618aca1f72886cb670eca2d7287ed4cb2b654356385870d15a92f3657d8a8524dd0e9e9d5860b0bea0a941928565179a0e9a7ded0d107863ef2860c48709893b1649184f7232a01dc76250a984a61bea84fc1dd0825424e7c383cd05b20ea266bc01d02f2335c08f8bb50b16033208ec3fd02ee04727eecc65018d3e8632e865f00313e2e1e1955e997b0f0c5bf832d19793e266d28d629ed7042c8d4810b23de2efc75c4d0b8cba1ebc6854f3b802a006401f4c6583d606540cc859486c31a7c196937d042e0d824ddc8bd29fe26ec868817918c93c0e6b182111b493b8ea71899a9d631a7c69b4e8987ba4e22740d48f07fe02347404e5b81d6165a429c3b324aa49bc82b89e30302214a4efc3b313be23ea638cc7119fd10168d689e313d223c443490a9080938960ef810b1b3f0cb46cf4de3a27e1d826f0c3790d09367e1b78c8b251134de66887e9081934b65d88c8b21a9348e5a78ac716123b5459c4d11ac3e2c2a677d5df0b31319632e8c6499a311d4123810b1a5a4df262ec71b17d52ffe2798fac97f7180c2fd81931d612fae3cf93ae979b008c3ee4ab5a8721d3a508d4430751266671c882a932b520c1d5498b95ea224e59c8999158d21ae5a08afd13322b3a3e3c2ad0eee1d6a390c7ef038117fe0bc85ff17691a0e03b8f888bff367c43541ef8e9250e4416411d823a07bc0e74555865a2bd20e0c7ed038114568608b1c88d3212439982c888cb14f4262439d80f2181c46441c18fe200820d5d33d07460eac170958080430a1c3fd81ab050e00842ec88490e62158c40c839d0382198c9c086471a6d0e76232864b037e1a6a0e0c1c1050e00842ec8731109220642b1839d17d6191c32592d308d21cc47a182892afe1f843f1830f0d050e7639888491422191c325909f0efe332c2a781711a3a065c1d241c1850e008439888490ac607041ce8beb0c9611969478ee3080d0e763988a110c960e720e0c2870042176439888491032158c0e0839d17d6191c969846508d30dfc0a38d1d0c0e5352232c7311e860a24abf879d0fc10e76a058773213d0c16353874a84df0cb47ee423b8aae120c60e95368383192ca264021850e1fec01081ab838206aa07fcd2304de2c6a07ec299062d00ce59c8b1b16b2574456f4021850e21245fd8021006603fc07e879d061e0c541d183ad258e158430387210c3a08ec37e8464847721249c0823b1ed503f6143884917f6008407f803305da03f41ed8307061a0c1437e9555073a15843e392c726b60afc5ff82090a2a51149c694571f162f8c4c689951766308466c8c3312722794417963d1906159c31e8d2b22c631e43a2915b17350e76143803301fe2fec010884901fa0c3418383052aaa1bf49fa876323ea0e7430e846508d20eb428acb65166641cc5918b5f1ed60dec6a04469a71a515c7c58443080709d472d439d861a0e7498890892ae60b9c2a786930d321774a6d439da58e0e74011850f0bfd0c1628a87db258e4d6c9888075112503f61438305075a4b1c2b084030c3a03f437e8bcd08cb11945998b2316be2ad45b44465a71a515c7c584432c7a) (ReplayFast.packedGroup 6 0x4c8c3b19513012a02cc07885950bca0e9c5708b0b07660f7419a8fcb047e366c16381a5072128d63f981430fda1964324865d0f3200bc73d82ef0866346424b84f307f228d4300876302aa3be474c87fd139a326c9d69021a0ae2c2277cd0571615346632f865d0cb2187445e91351a323e84a928a8127ce2554553c90d0471138e0a1865d0c921e643f987ed005e39ec32c865f0c3a138c77c9021154d413e40089cd18b2309a810d0211002273462c94c6a0431c146f84be998b2556a553c5e9145e29bc5538b1d16762d4457b8b0b257e2a049a488010ec627344e589d519123c44a8988ef120e33644c7809517d2449c80d80b305a2358c4569193109d3be61fc87632691138e324865f0cba196430e88bd1f42138a177c1430cba19243cc87f30fda00bc73d8659092e197c30e8a250b62138c1774e7b8c1a4eac30585f31ebe159441dc75d05ae1f72177c497144a00bc41d88c31d321ff4177952527c21d8c710d5131c410bbe017883b11863a643fe89d3126e1d144ea898f139633644e688ef18b2125c51293e10ec6544c7108d97271200549f390d114020bbc8a9901b121a00d46ab91b91e05388671080949c9b0c0c3ee4e21a39a1662461caf718722c2a271c8bd226a365c00a952515024f9c868832d12aa243401a870508ea20041e189cd13a6272c64488ef178233641a38d570fca3ddc37782d103e647ea1d3c0f729d64bb4a4a822f08c508e638287fd139633644e98bc1126e11d478991271aae128c8aa80c1021e1f942938e4c82871fd411c81430c0a17ec62181550fda0e9c59f884709c6230c2ad8b0f1da60ecc19a83dd04f60e4c3d389091f7623f434b8a3d0ba22b321d3c239028618142fd84d10fe638840b28e7b108e138c2b0855b1da645c413d807b0f064f34a228801139a274c4418bc11df22f541d38b609df32d6458d8b390e0a30d273dce210472050c30285fb1886211c271855b1da609ec3d38fbb0d2e174489d4e218472230c0a14bc387ca2efa461cc4302ee18142fd884709c615842ad84f7183a15361fd8ef889c7211c621860528c61a642e894da82871fd40a143a184621dfc36c42bfaa0643a47c641438fe61fb40a1802f0742138c2a693ab057e4f344614a038faa28f45018ae491870cfc5908b63167e2d9c5aa8aaf14ee230c5ae454d84721fb42fd85fd0b6249eca35850b227e3b4cad18595013614d481085e489c71fb40a183a1161e1fcc59f8b6716c61a9c5908afb065e48bc82f89e30ae223f45878afb065e2d545578a77146e0f745e1854d28590e860a187ed0fe600bc59f8b6316aa2d9c5908aaf14ee0e8430693ab057e138c19f88c3279a2d72461c4750e0235b44f189e7132238144c7930f136e32dca1b87890f0e4d844618b7a89c72d9c3538aaf146e2bec5428ce5065a557c4f188e3017623c447e8e050ae238a4109820909c62f6c5ae44e388ea1c044db8cb70f0e2efa1d0c38702861fb43f9802f167e2d9c5b186a716422abc53b82390bf617f45da84d102e205dc27191c10b622d748868afb07421c045bf85e70546278c4f2851f1c4223f470289a903e230d43a687890542084c82741438fea050a3e8c4092445050e73d87f304721f440b281431aa640028a8c32904560a5a800d3ab279a1bda73dd3d50fa3050c30593ab0c1a1fb43e885890b1e39ec963858d21263e1c1ad83fd283608ac0f580572a3d39ee0a187d10fda182c9d582390fe600bc73d880118aa115c4e6814518b2482c7dec1790bfe400430185350fba0b5c17093108fa31fb40a1860b275608e43f9802f22a20fec1fe8fbd258e458462a87d10db1458640082bf139a274c4ea8c591782263c97e8e9926aa511459e8b1f16b611d499e91611e094d5640f8d6d10360f1c59c8b1b169e28043b494371c56147c3c49546a5fb2d846b68b58a2c308f419495a704560a441bb80549f7b1fcc3f6802f1f7945463f987ed005e3ef4963858d074603dc15282d905ae0aa402a92ef277d3ef69948e7ba87a20021d3cb3d163e26dc5ad41438fea050c3f987ed005e0e9c11c85fd0bf639eca35913f2b463b4c285809b0a6a16542f28fbd20434f34979807b065605bc3ee86cf28c13ef60a193d49cf71fb43f9802f028620ec94441438fe61fb401782390bfa17ec0b8814309c744fca8894871996051611386d2828708e42fd85fd02e21fcc3f6802f2ad61fb42d882390bf60e9c2fe8177183a05c45da87f3005e05140a18cef09c614d403d8e7b065220dc3f04e998dfe1c1458d4e7b81fe52b2677c0171f7905163d292fd002e2804677899a82871fb411c85fb0bfa05dc60e8171176a1fcc01788010b3216444e690eb028a050c73d84e30a6a388403d82a9267e0e8c81094469cf7005c5008cef9d7627021d3c7f50fe61fb401782390bf6027476980990bfa16c475083a18f4e02741fd81712b1e0e8c76883d90d060e5e19291608473192432e82390c1615949d5860d0fda1fcc32c865f005e0e842f38b21167e2d9c5b187a7064a0e5c23a86a71dfe1f7458783b310721d8c66582dd10422d7418b89e30e0239ea1d0c7f30fda00bc324865d0472182c2b293ab057e18341d087a7064a0e5c3ee8ccb25110e86324865f0cba196430e8fa115024f9c00a9525002e365c38284751382243401a895522a10e5e324865d0f4e)) (q (ReplayFast.packedGroup 6 0x50c22c844f012a2974a3587ed28263e74926946120960d6a1d0c1ab0cbe19740a187ed22e2348c7d08061002e011479d89c11f3600bc264855f00f60e848e051cd84621b628e0c65d0cbe2a043f68ee91402464ea728dae9f371e7c38e86fa9a4706ac8b881431a463cfe6658e949a4706ac0a1900b0cb21fb4691921f227538b62a593a510022d543358e2d0ded348e0d585990286402c32c87ed17992fae6918df9100227344ea8c59192a514c7cd8f3e979b033c11cc239055f2d9c5aa8b5d167e2b349738ebb114508e640089cd13aa3254a2f8ebb28a506ae32f865d02861fb411c843308ba06ac774952d14021bf437f8beb150106ae0a18239089e11743f68659012a06ac30693ab0bea163c5e69203055e44ee99b88fb139a2004587913b167d45be1928735049e087c1474bcd87f6533a0d5c239282605540a1844f012a11743f681ab179a417e9448b0f221a415a5e6d41321d61e9c0a1865f0cba4cb40b88ed107b20c94429cfbf0b2906ae11c94130286113c04a90410baa06acb1442af8baa29f40a6927d00a20e020d5c1430baa1e9c32f865d0cb21fb41fd932d02e20abc76883d9240606ac11b8325049e1f741c084bb018d08e632f865d0c3a050c3f682391dd23e846cb80171382011479d885314021c9c264854b100227544c7866a90a743443b288728473050c11c872726fe330478d93290baa1d8c66593ab0b32033c3f6865922de46b45e688011eee27541d98c951e7d08e63f994450fda19642bd8239251228dc53b8b6715f62c3c5ae8b3f221a35b4197905f0ae215cc4f188fd065e28f4429518da56a4eea8b3d4c90702053211cd21f047145867828f7516c144ee51e8acc813f0a3c04f8316a1fb4ad440289cd11de54fc75d90e98aaa43f261cca8722ce2a0a11cc65902861fb42c882390b3217540679299031e42243f988c315f62c3c88693309187230c61c86ff1a45412e1108384a0470ba41738e269f93575473c45938b262bd23d8c65f0cba005c3d88a5897972f2c3fe4f0380464e9a685cd0b254e005273dc5d51cb539361c1828e893312642624e218e5e4f3a68cd1ad1a32408c79f4c39987237e65aa8b0f167e3b545664c398ffa275464a8f3f187234665798ab925ce2bba67cc717265133a629e842f2329335e03b84e7012605ea621d14908c52fee1fd8fc897bb050c2dd85d50036335a5cfc3fd02ee4752548ca9117ba496252ed2c7265928d6281866a9127121c2184593a31a224a220cc5924a90e5e075827b8baa164a11cc59124fe16620a1c39702861e6451a844104721fb43028c4319d2211c5c2931d1be209ec2f395750ee62e7a1cbc1430f321fcc11c8a3502ca0e5c3b9940b202e1d6c4e7c6d30fba0c0c54443978fda11040a182390f3228d458787f302ca2d741cb809b1be22fec30693ab0c162bec9178f5f0aca278c3ee88f10652297457243978fda11040a182390f3228d43f98165139e18349d5860b1ebe51fc1cb85e6939f050c11c8a351a311f4e95385e6888308e40a187f30fda1f4c3028c43170a4c742fd84eb0f3200bc6f8892d1a321dcc5cf84408fa708e40a187f30fda1e640178a3519f22fec4e787732816440c9e68f670da61d6c3e98e79173e2a225fdc09b1be218349d5860b1ebe41742b287dd05ae0b8416f8b951c4e024a4e7ccf9146a050c3cc82391a3218349d58f5f139e417404e84f117f6025c3ae80f11b372a24aa649cf828608e451a8d190c1a3d7c9d587f31bf2366c4f18a01139e2a026f8d31d0bf617f4275816b1ebe567a67cc1430f321fcc3f6802f146a33e43b9940b202e1b4c3ad87dd15120c9c5024cf9946a33e474c8df09bf328d40a182390f32346430693ab1ebe41746138d9bab5a050a68cd31d2aea3a8267cc7f3163a2bdc5ac870b18092a9e3b9844188821b4a51ac143047226f63cc892d8f8e54ea271c2312095118e89d85fc85df1aa4a7442398fda050c32e86490f321fcc01782391dd22d8c4de86cb161e39ec32c865f0c3a0bbc2d8843309c60fe4231883519f1118e89f84630eba144472642ef805e2d8c4de8b21167e11d4587849715f624b417749bd96421c243808ae516ba0c9c3b990170fb924b62198b0f16c62c8401784e3125a2794917492d926e128c2a587dd0bcb0c0c3ad44e38ec61dcca3e8b5d17661a7c35f42ef865e2c8459f8475155e29dc51b8a2523822d7434f87011bf238843b182ef28fa2ecc6d442ef8ec63d7ca3e817f17661b0410c8f0284731fcc0a187ed0cb2197401782ef0866138c32f861d146a366c1d387fd13a608e449b80152a4a005c9f38745154d0e9e74c87050e0e1dcc8e78ad48473366c1d3870504710e9e4e58b89139a31640a186590cba197c3f687f30c920bbc21984e3146a1e640178e7b1a322bfc99187632a2626f407885950bca0e9c52642398c921fb432c861d13aa263cae389cb1712274c49b89cd18b2050c32e865f0fe60bbc21984e31b3628d43cc802f1cf6346411c87632a26025407885950bca0e9cae0861d08ea3c4c25181010a9603343ee85f9125908e69918a1304722c0a6cdc4e302861fcc58e8d9b0ffa1c443858ae125822d626cdc7f302861fb432c86490cba1e640178e7b05de10cc68c8b0b0cbe2a045a88a3509c6187439d85e9139a272c4eb8c8918b2241c5c488691e22) (ReplayFast.packedGroup 6 0x4eac30581430472113c2c780410fda11742c4868302ea1e7cad187a70f4a180c4918fbb14da38d43fa900113c623f464495c1037607ae95a87fe8377280c5874175819605ec9d581430472163c3f6868302ea15647818ed90fb905d60d580cb02f618349d5860b028608e4227858f00821fb4341919503d602643f981750376024c71a82252b524f4c1af41eb889e3b142c7860b275618340f58dbf24fa3c0c19284bb0fb901060a187ed258e3e1c8498b9f06b608ac112817903d60e1401f804124f908e60bd93ab0c1a032c3f681430d0608e466591cc84731fb411c81430196402c71642398286032c805817b0c164eac0d587ed0d064b1c5cf8bfb080a1fd415f82390f4a0aba15fcc5523990abe9638bfb047215641578f871e060b7c3ee42af819e162c267805306521f743b18b7910020aba11cca5d0032179c50089c129ca20020bdc0cb03561fb40a186830bf617f47ce8239057e51ac2ca84bf0fe651ac769809b0286116422e87ed02f60e141ad8a55249905ee769809d013605ec0b794ef044251820bdc07b02f608ac194801b25dd0afe3f680cb02863e740d582390fea117422c9511290e4b1c1128bcd06bd0aa63f68177253a179c6cb93e7195e4b9a11cc0cb028645c40d585fb0fda1a0cab580cb0b32033c0a191251f3a1fb411c40cb8552050c065845d096a0afc06585890c1a0aa4a358143089e11740d587ed0d061fcc1cb80510686026c2ac8e7b22d213321a1d1951d8a39ec0dd927c823b04745aa42bf8fda050c0d580cb0bfa0554154845d20bd0aa60a180cb089e11740d587ed0552568c3d387a50c0617fc0bb8cee8553050c065845908ba10cc3f681ab0d060aa430693ab0b1e34cc15f8e7b0fea0e841ed87f306850e863f683830286116469993ab089e117434185e123aa17dc3f983a117d615642a484b1267e27621d0c383012a45bc4ec42bf8fea506c0908eab1f790aa60d581430196117421987ed0d0617ec2fe8ed30a7a1fcc0bb81710ab21fd4a0d82bf21d60aa41ed834386862d5457d8b3f1c4a2b321a1d445100227344e589d5193631645c48c95131635cc37f8d9118322be4a2983431f090aa6a4395110552050c1d182e905c2214a15fc5d51cf613340678051197a4ad43ff89cd193623bca3a90e881971fb40a1868307424eac99482bf019612d2178cb5515f62c3c566922f05e243d225ac7ed1c590afe1d093ab0fda050c34193290286175415f446599d2180a15fc7ed0196165c06792891979047654282bf1599032e0d580cb0fda050c3418c551981032e06581ab0fda050c3418465074218343fa8405096a1e9408e8bea896b1fb40a1868303560e8420284650c16032c69984b4880b050c5ee8404896b0e0c9d5860d0d062fac2ac8c1d096a03ea60ec0530992122c4eccc1d15f62d748868a8516c627645724c1d9002273462c92b52452357a25ac55906524cfc3ee84b51da20b74a2a854888cb032c0d587ed02861a0c2ea84650c1610146998c1c880b17fc0bc84050c0530760d581430fda1a0c06585d508ca183460e4d3382ee0ff495e4c1d8baa07ac5f58559099e1314028848b183a1fd41c080cf0242053260eccbd1002273462c88ef21d24ad48be4beb803233ba232c5fb0bfa2ed40bb8c1d080a005c27b80451e76157c70e44058ab21192065c7ed0356050c341809d01320e843068beb1a660074065919502aa534c73d905f19961b6410484051f3139ee0f585d522cd34ce5f583a10c1a02640d587ed02861a0c7d6956b0fda050c34183a1013206ac5f58fad0c1a05ec67487f3072e34cc716c7f5227534ce2ea91a4872f46341cb4beb87424eac19287a70fda050c34187f307f60a9418b823d26522fec1d680230fba152c5f58d5f16aa2bec8868acd03be44ca5f5c5d50b2e033c5f58cbd95f6443465e4beb900243f44e6805111de132c874846b22c10e860d58c4302850e5e88685f483571fb40a181ab0cba197c00a83970f4e41041d08d33243e117432c8beb227534ce22c941325e258a40b7807b064a408c7df4beb83560e8407887ed02860e5c22e865d0cbe00543d3861d0d063e749d5921f064a3c0c71687dc87431fb40a181ab0cba197c00a83970742487c22e865917d644ea691c2dd0fb92fae1d0860d240606ac32e865f002a487c1cb858f0b12050c3f6916702024f5457d8ecb161d29f602882908d071c7401745f595f62c3c5ae8b631a662b921d0c65d0cbe06ac00a8143072e1164a09816f00f60c941d090410f4e58a425b84bd106a1f82220c801088227321cbc1ab02860e5c39385f528b203c49d58f03239917d63f6814303560e5c393865d0cbe00543d3861d0bea18349d5921f19960c943ee854b27aa1a0a2fac1430e4e1e9c00e801b0742166407794af199613dc36c80790abe4f741194397835619640a1839728b203c480585f51f4e0332341cb55221e2bea1cbc65d0cbe06ac00a8397243e19640a187ed1cf644ea1cbc65d0356197c00a83a10fda19640a181ab072e16640678bea874300740bc92f107f60e9434184f68357197c32e81430fda0e84219845d089e06ac7748061002e54b450080450dfe3e6c54041ab82860e8422c844f08ba06ac32f865d0cb21fb43d3809514ba51ac691860d27560c9478182370fba480c53e84bb24fa44ea691c65d0cbe))) (q (q (ReplayFast.packedGroup 6 0x263caab95c708fa30ac63c803d18b20bb49dc8de7103e28d480f943725c106be50d8a9314b62ca45979485165a2c0440083b3139a272c6448c59120e336478893230ed61da46b181af12a6169419e833b055106be45687e90ae6369414f81ae83db07b424d86590fe600bc02082ed0c3a082c53b8aaf16ce2d5459f8b6316621a9c2b382bf15f60abc5ae8d6d13c6279c4ad8cdd131e3f6c885866b286e11f479542bf96c62cfc5578a3719ca278c4f38cdd2056263c15f910a841707b43f9802f0cb2082c59d8b3d1ac22bbc15791931671082e02081ed09361fcc017861d04160abc40082f10ace511417689cd1396275464d8c2b18b233644c78c792216458cae392fd08fa0c8c5a98b5b203e1bfca7a92012a9d0c8e62c8c2b1d762d3c6958de7103e50dc51a83c52a8d0bc65978b2d23262caa157c65f0cba3c6c9e68a5d138d082e40080410c3a1fcc105856703da126c17689cd139627546158cd9131e31e4885905b22c6571c1578de70cd619b451a85230aa2069c5c342bf86660cc470142af98b2159c5a88b5315e611ec5bf89bf1eae1dac3b4833306622e42105ca1b1526296c5948b2f290a2cb457683c310023ddc4e689cb13ae32243b5876911de33644348f1110ba21f46b1889711d6082c45b85a506660cc4154c47b109d082e3f485731b4a0d1c1a4820b01c6077c77341ed8fe61964176861d03da0aa451b8a7716aa2cfc5b18b21192e259466e8c59130e207ca1b83c525510aa63f9865905da18741548b3b143e297c59b8b150e0a1ff44e689d518b2263c40f866d078a075c95442a983da010432c87f30c3a20044e689cb13aa30ac62c8cd9131e0c8c035910b1bce206c3358dd7146a3bdc3b58930849f3a6458e82398e162d620f6c0410cb21fcc30e8b3114362a4c5928b2f290a2cb4589870508ea20044e989cb17822e2466c91550dde355c893878701f905ee4e689cb18b2336488593c882eb302c885414396622cbc7ba8b2a8227358457a40fd8ae61fa45e1942c81970c6407e40ab8e4642a204fc46b0df501ae5a88b291632325c59b40418286010432488472941010602093ab01961e643068f5f20ba556404f806b02ea05ec04983d70eb62a24713406b80824eac06587990c1a3d7c82e955900d61fb40a18a4b137a05ec049959f27aa2c3c05583dd05e102ae08980aa82f7032c3f681430d0601ac04f8041137a1e649d5860d1ebe05ec82e81aba09e179a0bdc55909e220ea020c0cb00d61e646f8809f170a005c3f685e71002273462c8c27028605ec7ce80cb00d6027c5c2931d0fea17f4525953b02e20aa4067804082f7032c5c2809f00d61e646f890d10fda179c2fe815510022734483817527123a24a454175819601ac4de409f8286032c525809f0c1a08e208ecafb1ee22c3a04fc06b01961e6445e80990286292c3f6931d0bfa534c08e8f9d1d42165404f816f032202541ad904b06bd047606588bd013201ac2fe94d3028604740ba85bb0b29047603585fd02aa032c98e88bd0132050c3f68b0f07ba0abc08e4175828605d403585fd01964c743cc87f3117a1174219809929a6055452582af0b2a200404f89cd139605bc64d8b89012a164ca898763275a3be20bac0cb117a0264750806b8cbe197430e87ed028601ac0ba8ee9001e365c00b8f3b18c24a7407b85d518ca052a0bac0cb02ea032c45e806b0fda050c3418a4b0f323e7441a82bf01f245c42ca84b70fb21f84778876306320e143f9835b075a3ddc5878b6313f62b9204fcf5f00f60c947df406b8196027c0358175a75617cc69e409f828605d4227845d08661fb432f865d0cb2187434180cb0f323ba486893af002a365c00b93e7150228041969145121a00d44aa88010d3e2f2c60c89cd19121db43b782111f12254a035c1430fda1a0c0658a4b0f32027c15f806b01961e640a18a4b0fda1a0c04f82bf02f60f4c0ba844f08ba197c0f6838303561fcc04a95130ec60d0c7788327049e12ec14a4343888217d215fcf5f00f60c943ed41bb8f9a179204fc83902f60f4c0a18175089e117432f865d0cb2032c3cc87ed03760abc0f6809f16aa2c3c59f82bf035627143f99513278a4c243b185f4857f050c22782af0fda2b343cc8f5f1f7e16540678ed4813f197c0a180cb02ea113c15781ed02f60f4c0dd883908ba19643f686830f320afc3f9809e857f050c0658a4b04710abe9db806b214202520ddca4b0f9a0c94a89807b012a01ac0f681aa82f7050c0ba844f08ba10cc32f865d0cb218743f6868301961e6439d85e90d9622f489a8d0b222226ec9d78d9727ce2a04486803512aa36bc8a2869f065a0f0c4e589d517962f2490c8cd9131e1db43b7901f217608446b1893d109e369423d942682eb197c32e87ed02861a0c065879902ea05ec30693ab0f6229842f98f5f2ab234f43ae8ee900c23cec54482d705223d8a0bdc1750cb21fb40a18683019605ec3f99103037508e67af95c48377166406788c31bf1027e1c183d3100227344ea8c5911de325468c80cf034217e43b095bb06161d8c04f93fc835705bc86d417ba292050a0bac65f0cba18743f681430d06032c36588bd226a342c7d08d971e76011440084c9099627542a585d5131e359c94e40cb819605ec30693ab0c16050c11c844f0b1e01043f6845d1c5a06ac065817b0c1a) (ReplayFast.packedGroup 6 0xaa6a268f19055a23244d981390c350976100825c834b21e46b188550bca04348d540d580821fcc06a8b3116aa2cfc154896516c617845b386a7084e266c4c288fb155e29dc51b85e9080a2bec0d2859313c6256c6f38433005e4f3436886d50efa0c8a2c9c6a7103e206c6958675078a1da41f1824b0f122e64379894b08ea154433585a306e506965b386a70ace29dc51b8b5d034a35b43c489e313ca256c65189a91bce250492c8bd4880b3394196902b13c50aa60208b31185631646f3881b08661d8c88687f3005e1b4206ac0410bd21fcc01780d505510e868298b0c85534f1c16082a925110b0658083dd0b2503563f98041005e05ec41385e901aa287c54b8a5f164a2cdc59e8b3b10021a9c4e689cb13aa275c62c80311712263c434881f1a56206c1d683c50ec61da443c80671ac622744c082c127ce147c3d283a11102190c1f1824b18c204441b943a183ae35bc5188672858305dc1fe83a481ab1fcc01782c101aa0aa640084e11399035620294450bd220044e689d3139630ac62c8bc11712336463c85f501aa1c1437f8b5b169e2a8c40f82a91a56206c1e2865e81ab20044e68c2b18f2275c43489d5131e272c66c8b8913a62f0462c856718060e841a18de71aaa1b2c5558b5b1cba3f6c90084431e0e035415fd2450cb9035640089cd1856379c21e8c592402159c7ed8aab1aaa272c66c83431712274c5e089d507c64274aae8885127e035415f46cb98b230ac4df94251ada207c0188d2b066e2a8c1e2907887430e845a942f182e23982160c02f00822cb440089cd18b20bc4160870715ae01046b0881b15da1d8c8e742c180822cb4a4282c08ceb207c40d9437078a39aa160c041165e20044e98bc1284a0b0459442f180820bc232fc76910f2092c1f187890bfd197662c8c2b0ace3f6c900843d10ba21e444b8dc906de2ec408680e08cb31c4c270462b85b20ae2313c22f06ee0d622ffc6f306da11ec6e445e188fa17822fbc32d1fd517d601e8039119a297a2f2c881109e043486745e18c4e442a220cb2108862d720bdc7ed088205ec772459394362a4c5808b2f0766200419a89cd1396528c7bb890717121da43b590cb072511060bd84410fea4f1a25dc09917fe025225ac3dd160d11060bd8099013a06bc45e87f3005e1fd459e8801139a358462c8ebb15de207c40d8b39279a0eb43b186d108824cb428b89c682f70bb40d780410b3a1fcc0bd8b5516c6109c59888bd07f600bc0d284b50da6110461786d1057a2bec28b83238452271a0d2cb670d4e159c5578a77146e2d748868d6d20ee278c19c833719ba328c1a188851b7225620bdc7f3008206bc1918165034a0e5c3d3947b0976414ca3d859d05da284c5298a8b02f62004313862b139a22146158de70866164c8818b0c8b2720044e68c2b1bce159c35382a9137e10d46e444bb8ace2c1c19a880107ba27344df8a5116a50abe86282ae834b1fcc191859d00820bb42f484bb25121cec0d2947b097f12fc37f858ba0a62c2225fc5670ffa273462c84bf2a621ff44e68c2b1bce10f422284431bae159c4e58cd922c618ac3138c7913aa263c5c489d31782316463692011516130c42f888501aa251c15fcdc9057e411225fcb07169e1a7c2d044bb864601041cbd05316010c8e3f98041013a06bc45e83fb072e00bc1918441096a1b447698517122d12d6665877d02e231da220c09d0bfa17ec0b884399da655aa191c8bd05da511419184050e0a1bfc5518b4f145629ac154c80113aa263c4e68c5918560aa47f586270c560ce419b8b7b10a2207c6958439078a130a202cd5325f90c8e45e94450ace167417680410ffa27344e989cb13aa30ac62c8bc119b2263c97e908518060c8c5558b532c0e2d6c2218445286e480442f955d12a20774a9143238ace1ff44e58cd9117a51144e68c5925fa274c5e08c0313aa263c17683231a560e846b6862b103e206c1e287692a8d0e8675d8b4e872f06bc1fd88bd0fe601041768b29165a5214178802f05821c143838b1315ae3c6c63b8171058f2f6c116807a858320044e58cd91712274c5e089cd18b22a4c50d82c115da0b1c4a9833706720d0c6dc9261071f0d9c37743438c56494a163ca93143615c4ab4946f01fa4bcc23e91ef157d0b061e18b7f0cea486215fc62b0d3e159c2d1810d0dde2efc21e942683db159c3fe89cb19b2458c4e68c2b18f22e244e98bc116a22a7c5838b4f03da1a7c2d28df518063db2157c3b108220b041c741af8082197432f81af055e31740e042af8cbe19740d78fa11b2e19649f3861d1dd21fcc020950b1502005c00a8045007e20044e689cb13aa30ac66c898f1bce325c33584332a4a152c01784c88553159c6308d61100235544e689cb13aa32246158c5919b2263c7888de7103e42ec33580e10a060f147f9429f8ace27344e5895319b21aac8858a6920b506be02086590fe618740d788bd084e17a40d2420b90aa26d20d2c73b034a082c9e3417b960e294c5458b0b100227344ea817b1856263c23e84751bce50dc335885f146a50820d2cb2516020ecc1ee8801066a528c4e689cb13ae31644838b8919b221a4163839107263f2c0fc90a7034907b601e8b5108fa11ec3de41af8fda196402087f303da109c9e387f30cb201040f684270c3a17a40d7820b900227344ea817b18b2)) (q (ReplayFast.packedGroup 6 0x25922f2cb570bca2d02518cac5147a2c1a510c9c116ae2d045678d2d1621284618e84169407188c6ea8b9693f7064c50849d98c5232d4600910a938f41cc020898a938b0ea41d181c5251d262e4c5865f164927061f391de937b3f2c90a837293772d143b28b48936b29e459a49b38ac2540233bc67719c5262e32f8f2293032b047098b3692bf30947e54959813a0caa498c64f0d2520ee19683af1075248e8ea8e9b0749245e96384592801230e8ed8afc907732846b2434996be32241a4883b16d50d261968b5f0936381447888c30fde0f0c5b28349068e1a7c38080cf0412085c57387f10e662d046d691f1047a0a3c2ca8329275523362eb8e5a91872d7c478837d148a2b9a45ecb5f117a2dac644883a90a7214c59948bd92b62ccc24d80d50afe214e2b48721169920ee38587fe906b23c46a78b3288e711bc2398b7c9027489c35687708fa746dc19887710f7b1abc4a947b188d639923d4c1cb0cc11c8e243845109911b2e33a8b308ccb1a7c6de46618cc2010433246758b02197e2b485671669197600f82211d1a343400b812109123a122a3c61f0a8d192600e81208a8f27344e589d5185633644c78de71db619ac2198a208a7714ec2a3869a8c8702e40c48b908beb117453a45e587fe2b3a2d7c72b0ba64dfa1ffcb4d0ade0ffa0a9c0f906f6175c9d481528b272c8c5678ae70fde1fc45b294ab168215f63f28d36896f155c368809d061212dc3ec45578da23e043f184b7896e405a2a6c569169912ee1bc8afd065a0df41e187f112bd12561e1927288831fa419c83370b520d0c6dc440586b64b2407c82e700f50ffe334859d1f9a394a1d0c86b159e23f44898f8c86470f0c1f38ce519ce428c4f442c3a5224c7a157cb0f26622bea0d4c23d0df5059683983431681046e0d481a706dd03565998fe916bd02862208b3080831fb406a86490236362402082c31662046c06a8649055e1fcc5b187f5167e0c8c5878165066a1e6405082f110862d745e788130bce2c841838f1e86470b0c08d88bd0fa50b0e08d80d50c92362408d82af01aa19243f982c302ca01043cc884301420bc45e7854f2c6202341ff85fd061a0c1ca52815502de1f843b184bb0ac63be41038e990ffa08244e68c9b17c24082178c77714e21f6a161c0d50c921e643e39550858308c436942bf8aae3cca11dc719239d046e06a864905860abc3d28843291e0abc06a864905860b043d2884307b601045988ee50ace156c3f98b6301362d9c15f82f1080a046c12d8ae527da1ce4123823b06460cb457d83a1044a55044e243a180f252dc7c392c926d62712191c9bf1d81046e16082af05861e9406a855b05e210145ae910d00ea2d9c0208b311dca159c3fa87f316c61a9c04d82bf06521f843ef86fd0e6a125417382e90882046c8df832d15f5046e020931102350b0e3fa82c1057e179c1918b0f066a01045988b3f0ace2d9c3f98b630d4e0b0a160c54d01aa19241578ead0fea153416083a0884f08b45ed42c18a9a0abc15f87f3278e01042f482c10ace035432481651002273462c8ebb2aae109c4df881b0ac60cd43b18fcf0fc62c2450482df0a9d15363fa854d055e0afc19184bf0fe615f2178c0d50c920bc22a6c2bf055e1fcc191854d0afb0354324802f0ab61e943ec87e105c6153c34c85fb0bfa0634730454d80822a049f3950b0032005400b86a70ace2554486803510023fac4e6832d067230ac62c8d2b0a9a22546e4847b24c2042c0708dd68a9b34ac40d84d38ed21dac43c44bf8032005400b89c0896b078420b44058efe282416f87de85e3153c2fd82f10bf90c8e06a864907fa05dc63b86070bf90afe3f987f500820afc1918b3116ce2cfc5b18b0f0ace1a9c2694323857e035432482af0fe6059420287a710863c041838322880b17a402080d50c920abc15f87f302ca0b0420287a710860c1c3ed87e10ec6158c25a9251160512d640084278ace1a9c4e689d3139626fc5e08cd9066a2bfc3828475071e331a202cb0b0f4e210c183839787660c8e00887da857f0abc06a86490a990abe42380d484af1c9c2b240d58fda03520f6c015232a3eb400a8cd709ed06be80380e082f71dfc3ee4139a7162d4206ac7f5008204e406a87f3084d03560bd947f01a905ee06a81ed008204e40d793c7072e05ec0b28801139a30ac91c417b81aa04e40f6817b0f521c4c55341ed808204e406a873b02f6209c2f487f3278e51ec1cb81ed072e095c2b38801139a272c4eb8c2b120e2e2466c886918f217d42f08343066a0f7477d9549248a0dbc125824916f6043445782af20f107b65a786ff03d9095e5838a1314a62a2c9c48b091002068c37f89cd139627546528c5919b2263c22292010bc2397412b83e316f62e6425f901e84af159c5098a5315162c2440089cd1396275c6aa8c2b171221a415f8de6840b081412b41ed8ffa272c5c48b51160e12d40f6833504960db209cc0d502f606bc020813906461f4a09cc0d502f606bc02081390b5e0c8e3d784f11706180c15e81712a7104e606a81af027220f419184f125161d82191c13902f603543f983fd008215f440089cd1856379c21983db13ae21a492289cb1712159c6aa8015002e00644aa8035121a00bc72e865d2206444209cc0d506461ebc6c68b85004604e41794323835e0354020817b0f32) (q (ReplayFast.packedGroup 6 0x6400b801512aa243401a8801139a30ac62c892102c615fc6958c6d1036207c16985071ac621e4456893d24ca107c2958dc909be1d0c4a9497d92ea4fc44be8b718fea4f9a4bece8907b60f8c1f2897c94bb005c00a90d1132a05f403a83cf1e7125f614985e712ea4fc440089cb19b227344908c5900822a742b78017003200544aa890d006a1fcc5408bfd110225f41d683c5078e0e946b18155138717c4280881a92fb0a4c6af85e692eb0f9c4ba439d873a305a4bacb71139a316400c8017002a4fdc5b88c8919ce43445d98bb9097e04f45b882932946270c540879113963084417861d19062ee425f89cd18b230ac52e8d97104e005c00c8015008a25544868035001e1fe4aa8859d12ea16dc54e95250b7218e44e4881b103e0b4c4be4bb996e2272c61083e714722a045d9cb711396308400b8019002a0114030871f199e1bea5b8c2931002179a52ec2930bce20040318a5c85530b5c1484063939630843c186690526179c4138019002e00544258dc30c3a18a431193e712de1fdc0318407150235c46af84bf07660bc4154897094bb0f9c4e1c293181e179a4d1c6a71ea125d600b8019002a011401f85c112c3158c9b2471b97ea39f2370c71f222d14461978c68877b0dc41b98339066e4b12149c7f1002e006400a8045007e0a4ca928bdd1b2e1cc49f38661077a174c3f684cb27e2101c22c851112de319438d86e12a1d1c6e00c8017002a00fc007858f24fa262494e46e18bfa165406794d3182e2f82288c019002e00541de82932a4a1cc401f80450ba62f746cb87ed27e213342a58b9713ea263c99d43bda7ce005c00c8015008a00fc149952517ba365c4e485670dc2177c94e83bd27e201042888a9c8dc3005c00c8015008a00fc149952517ba365c39884cd0fde152c0e087ed153a4fc46558b96877b042c431908086c31cc43f7825c8527006400b8015007e0a4c3f886e1253a175c1b0897508d21c6a1b0c2930dc24a742eb8015002e00643f893e706c228043f78a8108ea1c943f693f107ce091c1de815726fa25c44d18903253643445b8845f18790ef6123870908ea006400b801512aa243401a87e50fce1aac35386a9247a12fc47f89010ee631ac5e0891d0da61bc42d4928d041241ac1de46e18fde2a043f893e70dc254cc47bcd370fca10321b0c7f127ce0d8494e86e12a663ac43f78a808dc31ccc3f693f1052626246cb88490b9e20641bc90d105870cb416143618d621fb49f882930032005c00a803f0bae1fc49f383611092365c67686e10e370df47ee46e1802a005c00c82930fe21fb49f8803f2a663c3486990d086c3005400b80190526175c3f893e70d6200fc3f78a810e0211d444695331e1a0d8486845118c3e394a149c7ed002e006400a89c905261c6c0e08a9d0a2225fc54087332a664fc42b4869f0886006400b801512aa243401a838d1a8e15fc97a878f0eda255c4ae895b067230845f28bb318d6278c671937d1a5618e423790688527005c00c8015139214444bf8443052621244228d9727e223dc2b48e01172d0a4e14987ed27e10a4e00c8017002a14444bf89c90dc21c8454e87ef15021a7c380803f12c243441bc87f105264f9c10492fb1a3525863908a9d0032005c00a851112fe272422187ef15021a7c2b4832d22fd1b8600c8017002a1b8447bc72112dd1b8600c8017002a14444bf95330e1e2724221849b0ad21b846cb8a5d0f0615fc4ab8c2117ca2e5c9f88c5d1c1e2a02370c017003200544e485690a2225fca99870f088615fc4ae8961176623dc37090d1042e0f0c95646e192ba24dc4ab8be50032005c00a851112fe54cc38789c908861fbc9c08a81253a091c5dc90490f06152c9f64511802e006400a89c909361fbc3928a8103822a742b486e121a24e1ca99851129e212fc35389c317d64e0494e8d370fe24f9a5f5c6a72a661c2424d8019002e00544aa890d006a29743c18e0d133630ac62c803112a615fc695881b066e10d442a84d29387006400b8015109221146cb93f10c46270a288c017003200544e487ef03822a7437090d10e4a4e1c2b4843308c2144428c857f00f2255ca808c21109221146cb8b9727e11b8600b8019002a27243f781c1153a15a45408725078643fc3538bd9097e0824a788e2908661b825eec5d917b92f867c590d097bb1cc468a4bcd8e2e1bea5e5c019002e00548a2477b8ef64da2154d53b055109762eb80511e860df47ee809b01324b4c3eb8e3704ba0a5a5e4c5c1091a16da32ec19f0c3104562e4805106ee045c08a865d0089297677f8a5d27d92e96958882a973f43247e24b8793e220ca5c2d2d301363f1c4d7c6930d3606640f446638fe21fbc2ec872b0ac621243318b6d013a4aec9f685450999204e06780f70b022cca3e9cd6323920f8c196833706e6090c9f544d989b21e1c3a4434195360104559400998b230ac2b4881f103615fc16981890a0e358c42e8067112e24a44d78b85001203841a087d31026254a004c00901724cba5c2cc2b0ad215fc2838921088610d43b887d301c202e405b89530e86530a3e9cc2b0afe141c84b87d3109d2e0e00480b72986463c553c52b09bd29c6364905894db145c30b4a69a38e2e92530c5cf22f528865888335144129762b28079065529567d180411375292e03a8616948b188c86c402d805a) (ReplayFast.packedGroup 6 0x15bc2c8800f10022ccc0f289cd1aaa2b3c6158c5924022fac06d80b9281a0cdc9064043864e0ca43cb895f00f6010c7ae800e80870ca43cb895f28462d3403d871f0136010c370846b0fee1d645a0850b09d215bc2488a9d24c201448f1404386521e5c4af9423169a01ec128827704e609e43ac84e90292010a54ec46b168212442b784cf0bb6478c9304149847a1fdc5a08801139a272c61588ef171205241ae80cf01e2058c599495f86521e5c03b8bbd12be1d645dc8a9d0dc1257e19483191622270419a83b31f8a257c488823d120e43cc5d94bbd86322ef45f98b10977b0c9c0078f7d00ee1e5c3ac937b0dc22ee613b827325922dc66b08afc91871c7c3cb8b6b16e20c9c461800f0ab639543ec48c396e20ca43cb871f17722dac46186e1153a39543ac4bb98eea15843ec48c396e20ca438f827704e62dac18c823d12be2c4440089cd18b22ee43b187751ebe1f3c4618b7f15f9230e0f183cf2ace19c434c414995fa230c75c80cf0202042c0a48ace977331643cb87590fb2142496484c092bf3f14645895e96e31c7c3cb8b7116d52ece3cb86e1153a1d825b8c7db0fc21d8c2b1877316be2c8c3858e7e953b4ddc9bd47a18f461e82540c6990d2e158c2f147a18f42003a53ecad1048e3c1252ecb7b26422e62500cb0b147a2b224e4ca7d1c9926b619a8b0292ff16442ca845912eb03e403d496f8b9a42aa4b0c9cb18422734490930292ab176c0288960921b15a482a474393fa300450e45e7a7563e7208ac485022912fe108800720260d1c0c490be873b24644ee43018e5e4bca0f6c7430bd906ae9d5929480cb00e401d8eb880c720ac180882e80c31cbc6604045a702583407b9625272500d647e88e30d3e019200ccacb1692005e2b78e52802b16442ca85190c29003e00a93f1001e1fcc5404015904e003c54082930bce005c00c80151002272c6448c2107ce33d4673882f03da018c868861d0fee365c9f3863312de00d425f8407073900d614985e71002272c610801500c2005c00c800f15020f9c4178cf50f061fdc9f3863d008a1bec37e81ab2a66528c4eb8869063e273464d8955121a00d49368d630e261c744bf95250d4236a24b8c70d28e11dc63b4881a83db006400a801712e20a4c2f3880113962e24610800f1502255401a882d105e18743fb93e70c6618f44b781ed0e760cd47aa8d428de328d42bf452f8092129a007c2930bce06aca998707007e4fc440289cb171230844e98bc1139a30ac00b8019002a01144aa890d006a003c12383e7277a0dcc91e87e70fd20ce467183ed105a1bbc30e85a3036a1e449f38b7b0b6e2144237841d2a4a16ec2bf89c88987091c80843ed999a1e3c29786f085971fa43f287071c1a20a45c6420b8b9a345201fc041153a0a4c2f381ab2a661c1c40189cd007e15bc5b8403f8526179ca8b8019002e005414985e7007e25fc34f89531936209c0d59533121a00d46358bc105962ef4640869f0e0e091c7068339066e419c65b8531083a082c3ca42cb8032005c00a82930bce00fc4bf869f00822a744a9832d21a2326c0d5953315423164615870712aa243401a8209041a0b2c4e48cf7277d0b2e0b194f50afe10f435e8643104500fe14985e7035654cc3838017003200543fe89cd18b24fdc00b8019002a00fc4e48041153a0a4c2f381ab2a661c1c3fe89cd18b2207c61581630312206c169890d12aa15a4745850710fa26b46b188ad10f224843588035070e499420f8dc9137e1dc201fc3ed007e06ac1498975075a0b2c1e18209277e4342165c3c7035654cc12382930bce20044e98c6b0e0e0b2c4ea898f1782273462c8019002e00544aa890d006a09ac136831d0812103c5c688470fce365c70686ef103619cc2988e190942130a4bac1ab2a660a4c2f383ef8e0e099a1f6c019002a005c4b882930bce20040208a9d035654cc4aa890d006a2dc44e58b89048e3f2c1f683ef066a33645fe92cf089500fe4ba803e92fb272c5c4824713a62f0438386ed0fce0dc41b681b30d521bc48a18cd918d62fc4085810d1b72213c8af8c0692eb010400c87730f321d6c3ac84f50a12504201fc1ab2a66091c14985e71002274c5e080410e0e12fc35386ef12ea0eb40d582930032005c00a803f001e0f0c8688a5d277e08c42da92b3253e48c41ad8385280a49f4a9493e692eb0a4c13385e683570a4c2f388011cbe005c00c8015035627244be8a0112ea4fc40208a9d0526179c868822f0fe61fd49868a8127ce4a742b7810b0e36324ca92497d8526179c40089cd18b2206c4be82930bce20044ba93f100822a74a518015002e00646b089d710d2272c5c489d31782273412f8955121a00d43b693150eca21e46b184bf0fe62f2c5408bb3066e52425d9c69f13622314490821b206630644a98339109e107420f86ef0dd617b412585330f2906ae00b8bb3052606aa5d9c2930bce2ecc4ba93f100822a742b4825f0032005c00a890d006a0e1c5dc832d06720cdc6aa8801019e27344ea8c2b18b2248464a857f17c217bc2f6897f0302107c2218dc910ae213c458889710da057c070804f03a606b40994bb980322ee414985e712ea4fc40208a9d0ad2005c00a8d551002033c4e68c5917c225fc5f5c56924752f86868822f24952ee61498d610bcd2ece4ba93f100822a742b482930bce))))) (q (q (q (ReplayFast.packedGroup 6 0x43c3f287e7223e42447aa8884871f1f9c23a856912ca266c1c785a897d718cc8f489fc919b11d42b786a7137e16ca0dec0f50c1a16520a9c0f706f6015c0a981bd0fe23c3422f91f71ab60d720decbeb06f6175c71d81bd119a50040904df9865a1a7c381902e9bab091c381916a9b9323a47734d978d3e091c40f89e313d2264470288691542383465b8413082214c40ee91309adf4a4494d4917922e47da662c69f13fa4b6c4f88337067223f470283731c2e32da60ed20f069d2e462f785ed0302107c5c844bf897e36925e1c3c3065a390a27ec95712b624644f185ed0bde207c27e815f078a42625d8ccc5068d269e67383c3134d26769d585910b2a504c22c86148ae701045b281c116461fc45a0857300ae164c0a985d7233225fe07b92168ae701045b48d131b1a2d7c5ab84410e023b8c4db44418db6010485c81c10ae616f42eb85d3227a14543808dd5159e25fc0208b690bd20d0436d90b9288a11040e0497f8db6070402085730ba616f489e90b90a2a1c046ea85d7159e28ec2f4834108ea437c6b783c313c6365c47888fd19ba0f948d38f6a8cef0f94943457380821b6c0e087f1227a19dc6df85730f0a37222b9c6db038236fc02090b90fe244f4a2285e906822da456784419ada042c5b487870f1228ec36d89e313d223f466e886912fe110428a88e317620dc48d48573178519de02087f1227a1b6c0e090b921be19dc1b085150e02375460e8d6e8cef01043f8913d0cee37245b446778db6010486f90b90fe2097c2f486770f121e1c3b2834114f6365c6b78acf07ca27a40ef832d0786022c434899d11d6106410c83209beb37c45a84d8d8e661c842e7884910321c841be83791b1937c683f8b568cef1ccc3f787210f0a19dc5a885cf14c22124067881906f23e2c9b146778fde1e1471f87ef0f0a010485c87210c521d9433b8af71b7e26245644677878619da6eac0410fde145431490b9288a1e143c78475155628cc6ea936307ce0cb4a749095285937563c287211b7e37264c48aca9b7f0de42eb80f725a253ac8b2835c9b7b1e8437d4db387ce2bf26cbcafd16ae0f0c1d04d6f95fa3e8c5bf40fb9ade180ca7780fa9b2315642664d8d94c241643028d89a1d6504a6b9d27515dd35be00e809b25250c46188825a9acf0cb41914ba3a1162e8c4514d6582d20eaa6a7c6231e59351e23a8ea91aad34ee56d863315cd33463f487e50ade2c5c56d8ac319a22d1a69bcb410ade2d32288cafd16be2c44573851116c934ce04d80990f6534b64fe8aee9a332b7465a8ad89a2b2bcc89c8ae8819b033404941a988d606a22a6c54d166534363f7832d15ed342e59d8633168d00d68d688f1006a344225bc557096e1b4a4a2c52b054223844a2808b0c724fba683c7271e3533fe571876515bd33be22b86d68d571aac4a981fb0ddd33a61bb8f2099af2bbc7ea862900822bf265ece071c1932ae07990cc9943007c7634c93a57217b2645c45500f531e60e68660896f12dc16f832a98d30cac3ee40ed81da024a632cd3b2a0131762569434984f194c6134c5586f64f62617c7732011309e32a800e984b173c4248d26980f1dcc36886d31976281493b85410eb525fe2e987f1168233fc7368b11169a37849d5897e8ea704cc09a80b501c91d463cd879d001d10ee5788afd15de18cc9a5427390a210ec5cc41c58ee61e743a987970f321e6c00781c51ebe1d441398c06983b278c1a4c3491179301e1d484008f6f42b44f74273837e07343c187630046525c3db83ad180e09cc1e78400980f0eb41ed881d13c627746448c21105a2d7c5b58b650dfe52725ffc32d121909ce1ed87f11f9a3904412827316be2bf45b289e30d3e0cb48f84bf38eb61d8428784f484df09bc6714bf181ea067c2ca4beb8bae0dec07b814e97c30ea41d181c5080d250ea1b866b02be14844a14bcb87fa0fec0074bbd8c4638ca5dcc60d03812ed62e7868f0b2a4294077c0ef01252ece1968e10953b4c745da809294a33d04491495f99ba256c4c586752b99230e15a83a88faf502c3b995450f8e1d643ad800f2846341c5da819d26ad0fce3c883f310591f368c2881a8d531aa481347cb88ba3882154c21f055256c23d6c4870d23113c2624317801e09549e287ad062d1a3e9c993e48a131b4c368823108be01ea13cc0f90c22165213bc2e7046909ce4cc8b4083c736cc0b1409584a2081a049c0930129025e66c8c2113fa29e42d44095812e0254007404380861d8c6e78b6a808709cc38f87970fb21f6c18c827703c6010a13bcb1113820cd47e28a511221010e3cb871f04e61f6c194807b16d60c9c18c87d900862d5c3ac8535269e003c0b48801139a275c4348277074a0f3c8de427787b607240df8411082e0f0c0ef8afd159e0ddc0798f3c84e7010c42541e38a121d62021c71f0f2e2dac461804303c61dd42b087dc83c72dac461871f0f2e1fdc0f186890cfe1a3c3e5855b0ac61d6c3ac8801139a30ac1398df1263a516c2fe9469001e0a9c03d4273a4ee440c2c88b3301aa50320f1c8c316d6010c3cb871f1caa1f720a4c32d07863c9a021c7d70f9a0ca419380430d1a1a440a4807b03c6079c0cb818d080e2b3c3fb8b41021620044e58b89262e0e945884149864e0ca438f8797156629ec51d807728462d343fb8f670eb22d045af850b09ca) (ReplayFast.packedGroup 6 0x1fdc7684efb8eda1da45ad4ea18a8614f42fd464d8c9a19440074df39d4237ca765c80118464a02760c7a1011a1bea6b5c56f1ad616925c8cd310d2508e674c82389707196c32b800e908b1f6c7c087b28de72d643b28b608bff1fc4768447d916e255c0b141fb8ff6048c5518a2b14d607ec2ff846906fa2234771847d108a3b1c0e08fa313762e0c5cb45ff99fe44345ac85ff048e0dec7588db70b970f9c6b741fb96b251145ad87690ed62a8c53585dd0b96175c2ef8ee31da23b1c0e08ec51df6159c23a89bb1d823b2c66d896512d202e461589211782379c2f68b910e7e07ec37945ffa21a17fc6dbc7ed1f4517fea328b5919fe091c886847d1d8e51145518a2b14d62d6c1f38a391c8227c44f783c70fe223f470284d30bfe3b4223ec5d70fde1fb47d1847d109211a440c86fd271911f63f88ed10fde1fb485c8fa316b22d6c3b58a2b14d63b8ca1f8db713e227d44fb88fd1c0a263c434847d06c20f9c762847509b23244087824b2552266223eced116b22a8c5158a6b16b633fc1238c9107ce11f423d923d277a0dcc19c8851021e21545bd84d3063a4922783c3b5129d3bee3148fed00823e8a3dec3370f793be63d087dc9dc73b8c5a74ef79dd22d6c3b7955c9dd31dac3b295469dc71d945a94ed58eca1dbc5558b9b16c1332631e8cc89da32cf43b28b389d97262c8bf891b088624747604ec7965e1d945954ec5963e1d9458d4ec19fda50a2758d42f15e93aae5658765158d3aa661388429d43308c6274e9b93c627746448c21100220bc5a5862316a93a5e194935c9d131dfc74a4d7f8cd619b42828d7e9d0b02ec8954ccd999a1e3c8434c5b8ffa316c7ab4e53865a49aa726c78f1829392e31c83eb105d390e3c892d91ad138d62358eda9c3708245d8494f8fde253a6efcbb1041244ba6eec6d30a1208c41148e16820b0eb420a408f820a034c2c1808f0261294e5d687e71c19253e6ef81c1160a2c045098a8b14a639344a781230fda2c446718b83983e27ba4a7cddf03822c145808e1b1c9a2aec4a78b83160d253e6ef81c1160a2c044a78e1b0e56176442487f10fda20645818b111bba2ba41bc86629c372bfc6ef81c1160a2c0458587f116061fb458889c117d5377e3f68e1b15d2253c5858ddf15a61fc42d78b0315fe054c47b8aba9c372c2c6ef8ad3048e27046b74ddf9c86377c1bc8ae906fa2aec1618e529bbf253c58585af15fe377c3f88b03108a212458889c1160e26246708abb0ade386c5824ddf929e1cb440c87f10fda173c2eb8b0316223a24583494f8fda253a620c61f1c963bba4a7c7f116062c444a78c41160e173c4248ddf0e6611a440c8abb06f20b0c5744ddf98822c1c424894f0b9e1fc45858b1115a6091c71a87311bbe20644e089f121a623f4574837b137938d65858b09129e173c3f88b0316221a7c57f847526fa268448e8d1b160a45ec82c86052c55377e6208b071092253c3f88b031622270467189fd1c6931063f88b091622253c7428aff1d2e2b4c6ef8b0b048e1c0c5818b110c52284c54588fd1c0a51e462093bd021e04346dc8cb69d2f1cc43348b0304ba3a264c48aba9d0b1fc45818b110c522c2c584869f14262a2c38084751d663c2c6efcb110fe2377c5814c419616091c58889c11c3e338a4a7cb0b03822c143f68b1116122c042b4869f14262a2c529894f103634ac900876d10f22e6465189f12336338c67a8639188139ee19692f49c37010473d846916222c1c3f88e1b160539ee6df81c08dcf1f9c3738370919f084446791b69cd7158c732c7351de1398629982f511012e0e2bd87ef03822e0c5824e538fda2c425c1c6690ad2126c5838a1315161fbc5858b8312ae30ac4ad8919130a278c78885ed0cd6207c40d85010a420b4c8ae4b838ad22c1c2bf873109362e0c72989dd13ce24644c785ed0cd628d420f85211cb711247a285509ca72c242b492f8970715a4583857f02c615ec24d8a1315163f6c21e894f1ada34ac9008d63115a24f40448921130a27bc78387ed23362c42044c5690bde17b45c1815f0112137a4a7cb010ad2278c4ee89e712b6337448c898f02c615fc2198443088a2bfc72685ef0bda02dc0c08e53160e50c4335815f0a42253a729c7f1235e3a5c5814e4d8fe22c0c3f686331621390e3f88b029c7f036c6aa4e3b9002273462c951510c138de69587711ac6364c936882c9c6b2c1430e94a097374c84a408b9a9c5b18bc43f866c983f30ac0048162919f1f943f48c1e849b233c1264273a1061b0435f821104e5389e8fe85089c3b16ec9bf4dfd8ba2165485280ea9a8f1a7c6a344fd815213f25c8c02717210ede1db904281fb15c407e4ba381b62e8a5e7c59d1c39190e013864289b318a46fe436188d20d821ffc6db23050c264c483fe83771a9c26c417d861206ea0bcc64b179d03c63cb8fb080430104010409381e2024a0b6c16d012505ce0b9809281cf039c04940eb81d6024a074c0e9012504860bc80928193032404940b38166024a00ec01d02f9006e00d81209c4b15a421f8e8a8b3703d4308845d0b350d4e31a8352832f065c0c688c29c43033c0b14e1dabae169c6ab810b1579385e3088bb49c23065c0ca835e9c1f08a4103416f82de024a701ce8d01da0d6a700c56718f9356e22890c092fb274c4e5897d17822e2466c93a126fa)) (q (ReplayFast.packedGroup 6 0x44343fd88491dc61fb47d189891da11fee041910d0bfe3b143f68fa3024628643b187f10a5a3b444c48ee28a5b1cc42b185d90fc62064244d35117090bde04187ed2219020e2ff86f3143251146808efb05ee3e8c02089bb1e22020c67f92b503d627344e98c59124231ac5e09085122e12247638569103e31b47458d5512a60b4c6b18067115a26c44949265083e190c22481f722861d94833852d0f29122624482f71f46286404181eb139633644e98bc118d6273462c92b519fe3c4402089bb0ff61bcca228efb04ce33941d68eb10fea3b445fe85a71dee419c10493be8b4f15bc31a81090b4d12267888917143251143798083256a07ac4e98bc1210a273417b8fa3008226ec6808eab183e122476349179df601f403f80811ded122650c808303d6273462c84892769151e2a38418891303dc17b8fa309123b8c42385ff1d8a158c50c808303d6274c5e08c6b256a33fc37994450ec6099c1d6835f04123834123878304d6151e18c87de8913286404181eb05ee3e8c02089bb288a340477d8a5481070bdc7d18041137625fc7718f110bfe3b146808efb1ac23ac45168eab06ee12245d7861f0c4a18844008ed11dee273403f808318b2307c37b89171d8d122617b8fa3008226ec4bf8ee31ac23ac45168eab06ee151c2ff8ec500a20d4439a8a19288a340477d8e8110020fec0d3800f1da2156424484cc975f0bdc7d18041137625fc7718d611d6228b475583770bfe3b1450c94451a023bec40089cd034e31644908ed1103e1bdc1d68917074a3b1c0aa918e8a8f25fc7718a2d0a8e3aaa516c2f71f4601044dd8c610c4a28b22a3c2f71f4601044dd897f1dc617fc762873500a217542e48ec71da2151c4004a2d85ee3e8c02089bb1e2217fc6808efb03be3184400862113aa275c77b898f10d201fc33982cd22b925fe2ff8ec50e6a0bdc7d1804113761d8c2b188471de23a5c3ec8c270f4a3c840078ec70ad2358475888011aaa27340678c59103e1bdc1d683fd07463e441af48db86ee25fa17bc7fb0bfe3b143798a19288a20044e689d3139631645e08c2105ee1bf40178735199a26ec67f8e4b1a563c8a17bc5ff1d8a236c77185631002275c43489cb1842274c5e089cd0de62864a22876305ee33fc95a8f11199a3c8c1f5887f105a105c3c18a2c91b71bcc40089cb18424c144e68c591df64c647a98f2685ef1bcc40089cb18424c144e98bc1139a220c50c94451a023bec5d786ff16b62a8ca32876b14723cb45c083eb1e22358c77b91b511b614ac17b8c90975f097c3798801139630844e98bc11432511466683e70de620044e58c21260a275c4348d011df65524a51931517323bdc473880590fe2f223e8c3c704cd1a4624286908bff3b547d187d1093628642ff910d04721ff44e689cb191230ac6108f2b07d620b4673882f21723ac431c862f13763b8c4028eab23322ebc76348059daa28647d189cb18423cac1f5882d21721dbc3798a3929462012795c6f30bfe443476a8fa313963084982849b143208e4a2289d3178239344e68c591df63c9e6958ef69dab1f4424d8a190bfe443411c86f3288a1fd47688e438ffa11d44e989cb17823364a5d8e7c94ab069c3fa8ed08fa31f4452a4db78dde0bfc3754d0987d6558a52ac49b143217fc88682390de651146808ed10ffa15bc4e689d3139626ec62c8937178230840208d09210a30d47d190b91c9a3c3c3b78d2b17352016379849b143217fc8868239288a20144e98bc11c9a42144eb886913aa32544e58c21139a340477d8aab16b62e645cd8e4311ce0fac0e9882f1ffa105a3e8c7e9093628642ff910d04721bcca228d01100627344e989cb04ce2f046108b89078e42143e889bb00823e8c6b88ccd24d63b545ad47d18bfe443424d8a190472099c40189cb171230844e98bc10fd21bcca228d010ad23b1c3e88eab14aa1fd47d147d187863ac41d685ff221a126c50c82391006274c63586f323ee03dc1bb835f19fe08243e88b8c94ab15dc2ba87e91ae248f4666926315562efa2ffca550bfd283610a826c92bb45fc2bf8337067225744278937141908de11b905894ab126c3798a19288a11d452a89bb00823e8c1f38db713e238149be8cff1b1a3b8c4c484411d5626dc0fd4db780823e8c50c81c119da20bc771861d20b218149af4a558de611d450c944514aa33fc9be8bc113e636da52aca551dc615bc379847508d23aac6bd8cdd13e236de6db8ebf87ce27f252ac6f308ea295476d8cdd13e2338c6db4a558c52187c52a41a78c3e27344e589d518b233644c7881f05a624842b785a71d7e19b40c389530bde069c05f8d6307164fe2552c76b1e5a28e48da8aa49e472864a2286f3210a340477d8ef71daa50545ad4f21a7264aaa78dc56326b91bce3798a1994321fbc8864a1994321fcc7d14a1994323c46a5188009e170f1c7204a19981a28625e4c321082d28661f38efb1906286403e807f1ded28661f388011432275c434931494333bec7888d011732252c50c88bb1ac625dc4568ce30c3a0f9c641882d1dc620044e689d31396275c4908937171221a47858087010649043c682ff05ea1fa419a8339066e2d6c1b98417109e057c08081e1024e042c768863f179217c4762841f0e1612aa785c3e719063bec77b8f0f1e153c4640089cb18421fcc7d18ced1e17) (ReplayFast.packedGroup 6 0x2b9c5b2815308ce0a941798d371f9a2d341bd85df16be1a7c5ab92e3129e0efc59987c502cb2ccc5a08a3b12ca26140b2905b21c6407c3368101021a13f40e8881302990efe07b91f70b2e116496342f386f607042f380f7196247da152cb4115ce2d94123815308ce2d5c0298acf03be042c2f281c10ba628841df854b0abe156496382a507b60dcc6cc8900854b0bcc1d183a5133a0a940bb800e877f1cc40e085d323ca4b4c2668459013a513c7508545258e37445f08d232755054e0a98592842711d43f78b6482a72b9c2be815315fa2f0c233857d02a62bf457387f1065a175c5918b5f0e4a0f0c32e8b690f660cb45ab8b41156628ec53d876319962dfc0bf81bd13c6279c7e68d3711e223f466e9075131e449c1df82130d5e406c0d247b39c361b4a361c22700f519762be8b5f02a62bf457387f116822c8c3f78773185e2d941048a050e12091c23a80ad0eb6267c479457d82461fc4591846716ae14463f78b3316822acc51d8a7b16ca07045a68eef183e259224fc9e3103e0eb4497446795ce00d459185110fde2d94384849f02a62b3c3f884668a83020c6e6449f95fa14443f78b65184a1c945af869f15ce085c01a8b230e12173c1e18df90d86234c4cd8dd5093e391a288c7ef0a22212401a8b650a822bf43f8857d16be1c94693457d96462b9c3848b330d3e3baa2a0c7f110922ccc0e0854d006a2c8c5738b650e122d042338475159e4e0439280d51c2a391a288c03516462b9c2e185dd159e1fbc5b2870908cf2d042be8b41021611d41238d7b23d625b43f389031a01051e9be87c5133505063ad875f0a8213d201ac7311092158c3dd803500f21464a8040358f7605045c285d90e62212440c8563006a3474349814703ca079c7e38bdd001e10ac64f8ccb08cd00d63dd81410bb21cc44248b852702158c3f687ef0fe2070432e861900ea079ca80869b006a1dcc69a93ed0a761eca01ac0752a02119c8fa8035003e2aa404e8f83289e374201ac61d1316199c04c867127da14443c180348a3701e428d95008f7746bc42485630bb21cc440c8b8523ca051c34d85430c3a1a740a093810fda1fbc3f881c11f4a04ac4c58667003e02640e681c720324fb43c187b3006a30f43ba92bc806b270401a8b8682832e142ec8731109220642b187bb0b2e05048f247bb90921cc43f887ef170a176440c85630fda113c22c8d2117ba05040a38a6127c61a6c3dd8d35813a026433347bba7da14ec27a8d350f661eec16b875e9a4347b404e854527d92e162b188490e62176402987ef0fe22e1261ec5631092327c6e887e296db209c57b8aef15e236cc56889fd1c122eb2331c7ed187a11a4424866302562db261ec7ed156628ec53d8b571d022bf43f787f116ca16bc5a08d071666070461e8fcd129e27046908e929d031fb41e18e811c3630ba740c3c30e562da46ef881f1762278c104895b11c61a9c36a8b651be710cc3fb91d69bbf0f0c6ef4d97813a53b26bbc9250891351604f85a8805b00b48854d019aee2d0200bc61f002d0f7e7878c0125c9042608483de99ff042c3a142878fde0a1a639c7970eb52ede07680cc8a7f2edc84485fd0c0214fc0074bb782ee2eda5e4c3c9229647125d7c707137e343a555ce4b110249b48c84a7386ba08c4639835a94ab18c431a8884945b305c25c84eb0eea182c30083f9024128466068b96877b2b4452a8afb14e62bdc383824715722a1c5078a4f100627344e989cb13ae2f046108b8910d2488457483bd15e2010457e8db3145a0fb4982936329460c7c1b9878319c6041c30e8a5d0fae2bd21dec9cb19b22e2457d8247150e283c5088aef021615bc93085a7077928464e58c2115f6284430e8bc919c62bf2508cafb13a62f044e58b89175e041c081810113ae21a44e68c2b0e0e091c5438a0f149e2aaca51836d0fce0cdc3778e0d08d614c42db8a1115da16e42dd8af315d61fd46f98afc94230c7c0b19079024a28425d7c24706e62aae3fa8db294e72ae452a8afb155620045d78a72979318743278c6115e52ebe4e58cd9021628743f98afc9557295457d8ad115e229cc6258ab902162bec0208afd145a1e0c6d98a87141e293c98f93bd06e61fa419c823d05fe20044e58c2119b231f478785a916f611ac42886fb23521a0c5754a738fee2bba52ac7ef15722b4457b8a55048e070457887f115de042c3f68afd1b66351450e4a5595a22bdc1238053157229cc57a870314aa1fb43f88afd1b662bbc085898906e62bcc47f8bc1196e11ac5ee4a5595a22bdc52a8ab894e72bdc55c85af14ab2bac47b908c945b209c506cdb3181d26ee381824728f233124bfc7a7184d24a618a9024922f0ecc1ee869f0db60cd4123929725c623ec47f8cd11936241c6358b35162a2a5c52f8ac11b520e4c2ba85770092056450646f3947a2b0a2ffc6a725c50bde42485cf1031020e04181fba21a24a450c89171d5607ec2ff8ec505ee3ac45e18cff0fe20d8217bc2f71f460f9c041910d12521bcc50c89171d5607ec3b28aab14e617fc76285df0e62340477d80f706f61fc440c836106b6212467f83ad1dc61c0c6cb492985ee3e8c3798a190106443448b8eab03f61d9455585ff1d8a177c39894451a023b1c0e089bb0ad20f9c87f8eb106f61fc440c8ed1109227f49a98ee2922f020c88687f10106))) (q (q (ReplayFast.packedGroup 6 0x20402e807f00b201f41be955d09562a1c2888aaf0afa15cc551457d842e1c344b88cb320e115ce2888aaf09562a1c43a90468a9b1c348388c6b13a64682288c37d09562a1c02d808100ba01fc02c807d2aba14441e1881528811446040807f00fa017402c87631dd21c5436944ab895612ee3f78aae8957016c02e807d00fe020402c85112a8e12ec8d089cd13aa275c6158c9510d2033c05180a5026a29fcaa480f71526058c25545118976033c05180a50e2620044ea8c9517b604d40798a7e897720044eb886923e65102255c3e706810ffe085813286fb0df43f78aaf07fe2a8c3b99103208e10cc104847f0e222a3c3fb8e95152e2184549447f88fe1ffa1ffc7ef155e1c341ff87f31565127e3b98c7288ff304483844198a1a1d7a1ffc0a7014a1ffc4eb886907ce105a1d0c75b0fb60bc4181832a86fb1c4c37e87ef0dea1fdc5578a9706fa1c74547437d80b6017403e807f01020164aa3825f014602a440189d313aa31ac49b8c95187241c425582090866110c549837d06be166401195430eb21d6c28682db00f50df605280cf01ee3fd453f42c9ab5650ea143d143048232dc298847e8027004c3364165903e206c1e3876d10f9054e2e68c8e825701ec9c98c8c805f04ac0b2802f0bb20a1a095c02f109204ac0b281530e5a214c5998b23005e0df416485c3159e2d043f78d1316ca070457e8475169a03746bd8ba902c50df64098152850f00bc0a98849106904ae0a9873316be1fbc5b281650fe2271c5a0812b166600bc0a984690d3e2c8c3808475159e01540858d7b23d643c44b242138da21b4c22f8223045a385c03d4165805e173c0a988490e6604ac40c4047844608b45da402f805e1c842be802f050e054c390854d169a12ec5998b57147629ec559812304262bf43f88fcd008e307c6368164842733943f8804793ce263c4f1895b02460a1c0a9802f0e422d345ab8b4123ae438c219854b1fc61444591402f82a60a1c399804716d2084c3f787f116ca2d0412e8b2308ea0d1457e83c3065a0df401785910b2a10cc06783ff24de2d7c3b187b286fb2d045a68fcd1ad50d161be80f723ee4b446df82938b2e2fc45364213808e054c1438b57159e084c3f783790fe215f45a0857318e226743428b1084270a1c023857d005e16446c48594808f011c2be804705262d340a982870e661fbc3f8837d16823f342ca859704ba145c591861704262fc46b5835b15f90a4e067857d01ee3e2c57e404782a60a1c5ab802f0b2a033c1498b112c5213ac2798345159e077c41d8afd01f201ec3f78379008e109a1a2cdbf037a03ac1e98f5f00f60ca473a4293850e00bc2ca8345159e06f47af83f91196235c0758293056a05dca5e83aa868b00bc1438595019e054c5ab87f116824b9c45188ef23b62bf407c8de1145a54ec4209422850f1fbc14385d707420d1457e43a182a61ccc14385d30bae01541bc915116ae15ec6928b23159e077c5b28c41169a00bc2de857318e22c444648a2d1f1e3212143c2870b8e177c3f781c10bc90a1e1438ce71646054c50588bc850f2c8c143815315fa0de45998b4d0a9a1ccc3f78b6527462d7c77687010d3e256c24f434596ca2b3c5ab8a3b156615ec2de85d31a4a2c8c4e88983121e23b445080ad159e2d5c19f815304be29ec55981df25ce35e46c08345074210641f1867693a311d40858b8919b23ae46bd91a91726439c4e84a0b8e5a2ccc19687f116820f0c67289e31762256c104914e933f332c3bf95ea92db1a7c59c496b94ee28dc5be492f88561522481c45d0b3120d63998813897620620a4c1490da51eee74886d088a33164505434980f201d430c4297a4ca161214ac4511f5d00be39087ef0c1a00bc02093ab0c0a04ac023421f889e39242cb40478082054c2e98b5706521ccc3f88b4104ba2b3c0858c7103be2c446f08afd1b3e0f6c8ee90eb0b2e113c090821f296e0a5c11e80471b2a3ae2017c041005e2d7c5b2869f02a64eac194873316461fc4380812b084e2bf414a85d70692278c260429596822b3c02a810b052a08f46a68dac884f1ccc6df805522a104ae0a98379025509ae09083a8805f204c1358041005e1eec0a94409886625aa135c04110262d942138b6b106a2bf49e693ab166620044e689d3185631646358ee1187e28243688ae7041210cc383824704d6099c2bf87e908122e32213c04102a6109c0e0483580820cfc40983c3106a07045b88b6a91e71c1c57348358082204c5b293ab0c1a3a242138bdb1646054c573820916d61c2490c481380821fbc5b58b7100822dac38993cd275620044e68c2b18b23b846f986d0884f4eac30684268f771cb401744c78b92131c267848d005d1cae493844889fb13f45044661a1de19842fd46638d4a0cec45b465d90ba21e44598855083e49922f3c01f0281164e3b48aa48abb0b940cd807a89fb088c116807b02de39e2270d4790f220fa46c244678aba116c26742a59512027493b415382a60a942d782a509fa2bf43f781c10a9a2d342338b3302a61cac5ab85930bbe0dec3f8866316823f3419a84e102c9164e23387ef038215f63f885e489fb0a940a983c309fa33944f18835159e0cb4429866289fb0cb46ef43bf842e0f0c6728ed71762278c3b78333066223c460e92ae854b0a9457e8b5f17862b9a152c7ef0fe2) (ReplayFast.packedGroup 6 0x14222b9c4690069155623a8cda8a771c2461a4419805e46b44e0894f08320184568441983962bdc8698b808397091c6c3409190921c941bf81510fe21fb40e5853b0cce02420e5c68b0332146c47a807a81232124392837f02a214ec34d800f0f720c3c36886d303960d240488d38839708243f6802f0fe24e4c17289c5038f46b44a78f7116d905462ee805710921fc43f68783013634cc0f2841902a2203c0e3869b0d2e1ee42a781cb185e1b4450292770ebd153e302802083971fb401783230fe214e425d8783039514e65778d6715b112ee5758d6715a90c8e57a855506462b7a0e5c1cb07332bdc5e18ae0839726dc5e089f319e9071e3fc85dd00ae0794017861d0c9607340e581c70296248c4e0894f106627c447888fd1c0a57045268c071a2226dc9ba415183ca21242ee81510732206220cc1e5109217741bd938102a20e663df81cb0d35080611082290402080c1cc8e7f0ec610621ccc01f256a0e6422444198832020a252c9911901122686a902d15bd10661018418889328646e744198832179a1ccd3b10f2e2fca1b2d2cb0a1a179a05ec0bd16c50b169c989752729060e02c800108ea25f4401414da72647fa05ecb0f25c62b92042c335161d0196adb8b64807b2dac5878b6316ba1a7c45a403b81d24f440a6403980b20004483833517023e541f89005248249ac2998fdf0116030405e88e112a63c541cc82c5213500de0e6866680071d8c268875c8003000c53b8c4b000229bc01d803906e60f9c3f98a7a801b1d8c6c5400380021fbc53740018002297c01d80390006272c5c4837307ce1fd453d40058b76444a001d0c300021fc452f4001800600043f68a7a800700dc531856f22c624744ea90c2800300f401d803714c615bc01c86330b5a25a45e08c9112ca248462c8085000a000c00089f90bda17bc032881b103e1dbc3b681830019019601b8a630ade00e401e86330b5a25a45e0803b192225944908c5913f201921a0c81909121f820e0c8490ee653c43ec855b24ee1d62032c0591036207c2f685ef05a614040c192a0806f00dc53b806514ce010453d803d007218a460585aa80cb00dc53b8039007a070452b806514b6159c93041c1807600e401e87050ffa274c4e58bc119b21bbc3f28e7c80cb00dc53b803b007a45647828a6a806f1b6c1a081c114c2033c30280372c1a293c0328c5323b500de0e08a61019e00ec01b8039007a291c93881310fd2258c4504345909207043028a610b9e158c68e819523850d060208a7b14ce218c0208a7b14ce18a401c803d0b5504b619b85388153107c492893f08921d9426f40a78b9a4e4c0a985950d3a01ec07a9370814b016466c905b021a3084700882f00c60d948bc40a382de0332040c2b5055a05cc0b484e900f501fe04c8be080fb253c030cb8108a227ba02ec94709bd016e085837106e61fa40db8dda804b0164012912d009d01660538a8300c22abc25d854f153607041a08059151e1cdc2b940598a9e2a6c0308aaf097607041a090590866298406783450afa2a5c03e807f00b6020402c805d1562028c05280a908ea129449d88ab021604b21a0c54f06820d142be8a9713122a7a2b9c061155e1fb455980a715060bdc1bc85728a9f0d142be8a9700c22abc3f68ab3091b042c1f38742868b018455780a7150629fc1a28469153d0d162be8a9700c22abc25d8a7f068a070454d854f156618cc549807d00fe016c040805900ba2ac40538a83014a02a48718c41130e2a3c4ad8cdd0e6e177c0288de70f62442a1a2c061155e12340308aaf0bae029c54185bd10920d142b9c573150d16f60308aaf0bae029c4468a828afb01843f88aae8977018425d4573814a0f9c1e180708a9f01843f68aae8a9b03e47c345118b7617d2255c451186d0186030922b2a910ffe397937e80c332bc0308cac830f05b403d4061810201fc03e805d00b2016c6198939123a0f9c55983410fea1fcc54b8ab107fe29fc2558061151e1c143a240618ade029c541808100fe01f402e805900b60184aa386ff0d3e061c5ba8a9f06ca1cd46be8f7a80c3029c54180610e5e1eec54944ab8ade029c5418a3f010201fc03e805d13fe016402d87630a221f9c196833706ca0ce454385a91cfa11ec547885b0602231c25595468a23372c551808100fe01f402e805900b61dccaae89a310010ffe05180a507fd12ae053805b1b5e1bfc4e68b751936276a23fc5d127c603d43474187830e1ff2134c0f7261a08ac9f140a780fa01fc02d808100b201741348ab108fe2abc3838bf700fa01fc02d808100b201741348ab1014e028c23f8aaf0e0e546a0c3c9d5131e061a23fc47f2a920f9c246c7ed156511fe03e807f00b6020402c805d04d22ac412f8913122a263c23f8709151e00d4a90447f91aa01f403f805b0102016402e82691562029c051951a86fb113c2c8426984d21fbc55784ab0412016c02e807d00fe020402c854d2a8d09a625d8269151e1c44255820908fd09a62558209014e028c1be8d070fde2abc3f987f715662a5c40089d3139631ac6108269047a2f343c187a1105620b45c092810c3a0f6c5458a9b02ee31da1bec48d152e121c245846b0e2e12ac1be8d0709ee1fbc3f986f9155e2acc288817515264ffc5d595c68a231874319862915362a7c2fd85630a9e0b7c0bd44ab80b6)) (q (ReplayFast.packedGroup 6 0x16442e41ab80b221f2033c05900cd05e602c887882a301645cc40fb80b2358a03ec059000221da039c059178d008602c8bbe802b1fc43f780210fda01cc2a78a6120b2173c03e941328d605dc07d8763002a0ba417382dd0746054485280c9283a081a0a8d059086600bc6c68311296e0484a88844f0c3a03fc20140fb8fe21fbc010807320b2153c03e94130866173c53087ed005e08dc07d8d8d006a44fc07f85fb0c3a338c4f8808304e903ee0c790a50d1e0514064407d80e61fc43f780210b9e41642a7807d0ee629c4852845f185e084c6ee8a0502f101f63f887ef0042173c03e84690e660bdc1a28379149101f63f887ef0042173c82c807d037a15cc0a8940e80fb1fc43f7802120b2153caf091ed0b9e014c5ee8a49227e09e487787511f6101ce3f787f100fa01cc3f6802f004216bc17980fb0356087c59b8b3b16722b0456c90e5044e0e3210fc7ef0fe201f403987ed005e00842d782f301f606ac10f8ac5158e2b2455b8629071a4364113c7830a7e253a10fc10b0fde1fc43f6802f004201f42d780fb03560f9c4c48b51169e2b749cf838d06e61e0c47d853f18b24ee20d5c7f10fde008403e85d301f601cc39b8379103206ac5dc93ab0f823d7c6f095a704560f5c16d835d0f862e542c7849883571fc43f7802100fa174c03987ed01f606ac01785910b2a113c07c809300f63d7c15584b920ba56c44a789c10f0608f419a8d8680e71fbc3f887ed004201f410f82270e6e09743f6802f0fe201cc59b82c3158901ce1e187ed005e0f9c2d7857b0fe21fbc1358073158109ae02c800107860f9c1968ced0c5226244f889ef102e281c5638ac911e223f462c876d0ede3f9c7ab84bf1ac5089e39b802f15de2bcc12e89891571087e3f887ef0042087c9d580fb0fda0ed44a782ad005e1f1c0e287830ea227142f983ad289a0f6c720421f8fe21fbc010807d0ba6165407d85af0fda0ed44a7853f0ea205dca5e89228357182c64640fb80fa1fbc07d87f1004216bc04185d3133a1fb4017821f06f2569c1d6882113ba30846718cf50356512210fc08319e2338ca24943f254633b4b1e40fb8fe21fbc010807d0b5e1cc43f6802f01f60974041881b0a7227746108ce3289218a495140fb8fe21fbc010807d0b5e020c39894450ba61fb4017881b13c627744c88c2119c61874a24943f01f6165c21986bf0e060f9c4168d19035711046f840fb933a01d410f90eb0bfa180c8ca84650b1e14d4262407d80fa0a3c3bf807d232e09ac147807d141208b402b822705be08c403c81ab0fe21fbc01086c908ae16242c782bb019a4e5c40582e51f4e03ec08f42e58fe24d347ee42bb8fe21fbc010807d08ae0a3c504822d044e08c43f681211e0d09ae147807d1412089c16f81ab0fe21fbc010826b0d92504c22b80c90b2a20242ab428f835601f43f887ef00424eac1478a0904d61b24a09845f08ae01ec30a816f0b2a088c40484b6851f01f40d5828f0fe21fbc01093ab0ec60b94a09845f08ae1b3c03d816f02e20aec769866085771fb4017894f07e246b40aa87ef013a0aec103823d2a0e437c6c342e58ec601f40d5828f0fe21fbc01093ab0fda00bc2cc8591019e175c23190eb0c3a3e3c3009205001e143c27b81cd003e26544a78be7195227dc99888691a290a3e3f887ef00424eac14782e50c02504c287952a85cb1fc43f780212756005440688111d1a0b948b885992ad603243308fa90bf50b9622f86cf25850a3e3f887ef00422824114826b0d92504c22b816f0a1109ae61886d0835701f43f887ef00421dcc50481ab27560fe4465866109d601ec13580f90452028c0b787a91cf109ae3f887ef004201f43b981ab2756232c33084eb07f2282427e807b0fda08cc783953b02e231e433e41ab80fa1dcc50487ed045a08c416c822705ca2e541358f0680fb1fc43f780210fda17940d5879b092e01f403c87770aca109c33094d90ebe56944a78cbb24260b6c16b828f00ae0ed4786835f259a2894049428f8e661f8c405828e884f17940d587510f061fb40178757084e05dc1d583a90b8f0f6c1d68e408b87381c4db44278bca06ac3ab913f09e61e6c03e80790aca1ddc3ce87830fe21fbc01087ed005e253c5c089ef18b2170c2cb8f990fe21fbc0108093044a081c12d8379084d170e3f68809101a20443f1832905be0b841ac83b480fb17940d587510f061fc43f780210fda00bc9d590ef09d644fc3ab85c700f63f248b880f5286618744a7807d1f2a2bbc5758af70bce27c20d5c5e50fe21fbc010853f0bf24eac33b86610bf61d640d585c3155119de2f285f928461fc43f7802127561fb4017853f129e0fc49a7913f0b8e29d48b880f5101220345dd87d90c3a1d8c1d988168bf31ddc50a875b269e0b5c3ef88070fb914fe3f887ef004224b43e38a59284605c4300853f0336171a2f2c7ef0fda00bc2fc85e516a22c645a78b5308ea1c041f391d88bf31fc43f787ed005e2cec59e8b39227a265a2fac9891579179e7028cdd172626dc56345e58fda020c76f802e838b1d7c3b08f5f038a35943a845c78b3216542e9913e8b87007c94144fd89fa08b411187a90bf201ec07780cc8a5b15cc29642c98fda0b944e241798fe21fbc0a0875b0a9e1d44164814502f105463f781510ea116f6a0787c7272640c22bec7251996) (q (ReplayFast.packedGroup 6 0x49458a8b17157a0f9c31984291bf62f3a022c7f1002a1fb401783e7008904963f88035002a262c00d8033024a1fb40178709028e287c56080491746059459c869f08863d943e18d4901f505963f880150fda00bc1f3803513161c94995882d0f06070489e4147881a2b0c1f38bea824b2b5c55f8b25081a2c4a019c01b0fe2005401a87ed005e00cc09283e7028e2c9c79a8742828f1fb401783e7002a051c5618beb1579051e3f6802f006a2e9c085825f0fe200544c587ed005e12345118b45162e2bc434f870108ea0de46a091151af647ac4a7896504924b1c64d8c2b18b213ec921844317c61afc168872c824b344c019801b006a00543f6802f07ce04940a38ab91a522b0a0a3c3e702162e9c3a18af0824b2afc1618aec8067097c00d87f1002a00d45928ac1162a00cc59c8d131ae500ce5928a1f1316110c34f870121fe01b42bf8d4925ea259c3b7895b066e278c695872c803711a42ee8123006a00543f6802f0fe21fbc00d837b109220640198a2f16762d1c596809187ce27f401bc7b313dd00ce3f6802f07ce1fc43f6802f002a011412387250dfa262c01b87910f1e00cc50f8b35164a2c5459c869f1eca35240488cb708de049472589f113de264462c803117c634ac10a412584ba09ac000815111c6278c695409193362f0462c89f31a56392c02340338fe21fb40178015008a1c944c587ef00662d1458b8b270d3e11d40a34047846e03ea019c72513fa27c44c888fd1c0a317c5d688070fce00ca01bc82d13e223f4702804714a600da023cad9071a2ce2022cad9006f2b6c56a8beb15ad006e3f88015006a262c3f6802f0fde006c01b83e706461a7c02290ff15d501160228aef15e22fac57640459316491a01bc39916b1006e02b8035002a1fb43f887ef0e4a006c5ec8bdb185e1b4c20d8763006e2704022403783ce177401a80150fda1fc4023814b033a29449b9944f006d011e00f87f10c9202647ad81c2808b10ec196802f129e32a422888fb13de320c93788172b82009c34b8d0a80371fb400a80350fe2281402287630efa006c2ae80cf1e820ea48d68ca924de10ea022c725109200d4368804505be54041198561003e118200dca050412177402b80150fda00bc3f887ef19961dfc0f382330296006c0e181c6808b21243928cbf140a00d43f687ef0da21f6c2308783003e08cc1648418806b00543f785cf109200d42d78725008a011c234899f08fe1b44369814508ae0b7c07587db01221652023c125008a00d439285af1092173c00a87ed005e1fc402a837f0426332c3088595008e066c0ca869d26e6156c3e78667052219c411e89c1137a23ec4808e5d123a2bbc5788d1b15d5049602280350d621fb400a802f0fe21fbc6858d0d15ee0f9c67189f113ee23c447e8869247a269c0f98260808b00d42e782790af900d642480150fda00bc3f887ef024a011401a80ff96762d1c2468ac8806b049401a873306f20bda01ac849024a011400a87ed005e1fc401a8ad915b6123455b4035806a212409280450fe203fc59c8ac711ee2c6a07fc2470fde00d407f8849024a01143f68015005e12ec1378b17142e059225dc7ef006a03fc4248125008a173c13c80150fda00bc3f8838d2c7a1e0c2de8917129d09be34f824719a211d49be899b1342326c48e8c131af62b0c0b2c3e709c21ec2092c7ed002a173c01787f10fde04942348573064614e407f84bb073205945788a0f1b662b4427082470f61059623a869f002a1fb4017816515b634ec2b7826e82cb1a7c6fc85b2824b1fb401787f10fde049459d8af705862b22092c1250fda00bc3f781650d3e39441618ac682cb1fb400a802f0fe20f9c0b28af119fe2ae20b2c3e7065a3b2496d89b4824b1fb401787f115de2b041f3812d1d920f0c0928070825b3e2c5774001800204b2052c0010149016602c8164902301644b5480f80b24a8232ec00100b21972406c00100b229522c9c0590b25202e000805924b5202600080591afd201e02c89ba8fa7000402c8aaa877f016400083be8f8700044ae427380b2000413947c180b2000473047bf80b200045cd47b9800201644be47b38002016460f47b180b233123d4c00100b238da3b3c00100b22512239c00100b211ca3b0c00100b22972321c00100b2190a004c059000200223aec00100b22e923a2c00100b21f4a39bc00100b24832297c00100b214ba14fc059053d1cb602c93ea81fb016407e41a5800201640d244d380b2134a390c0011b491c56000805929cd1bd60008ffa8d9300047f0469780b24b52345c00119451a1600087668cef01640008b8e8cc3000402c8e708bf3000402c90148be700046e945e780b2000444545e5800201646c9458f80b20004a8e44a780b20004253458980b200046a145578002489a2a7c00100b249b229fc05926a513f60008059246d13160009032897f01640009210896f000495242158002016410a449980b20004834449780022a62232c05900024722231c0591529110602c8db8884f01648da4403800241f21fcc001206d0ede02c8001076d0d16000805920f10bce00080591fbd0b96000885a85b7000442b42bb80022142147c00110a909d6000884e84d7000402c8b7a84bb000402c8884846f01640008880844f000402c885e843f000402c887a8117000402c808a837b) (ReplayFast.packedGroup 6 0x3ae07584b283ab07542f541ed939a248462c881b03da069a43ac76323fa218e7bb80f923e5217e3f287eb98b224846c740038fd6246c471890b123e278c1c885ed10460a64001485d86ee3dcc79e85c9020227ac59f485b9036207c695885985a6141c407485792e6278c4e1485597de1312429c24b07c60db208dc9d710d2272c5c483e50236104a25ac9d710d2272c61089cd18b2179407d8151105a1f0445d84b48b47272c61083e71906338c4e98bc10e0e4c1415b8b8d059609743f38339113a52ec2d18110856f1c1c12382b70ffd21465618b052c3a0fc419a92631015213e4778fd890931c9c22e85cd0ac62104267822d00a521062e69393215517ce40089cd13aa3ddc7b78c59260e263c1e4878d0f161dc42f9483b89722a7241ac4d50bd920ce4ea898f13963084716403993962e2461089cd202208fc01c48218dfe4c541b48664903316ec855481583ba38ba409c22d215d201e6008f4e8fe33e2c06785948fdf392c8cd82368fdb0a3c4a044bf8c661a7c5f28cd9123212fca3c933325ca17b423d837e8f9f02d41b747c380f226ca189c75b268e1f7a188c2171765096612c825b06220c4c7e047b18056009c2c2421384263bba3aec0b70302057a399cce30e6327c44f789f512b6263c5fc87258cda077c3d946e386de23e409846a9934a22dc3a4874b0676136c26a829d00651a5e4b28cdd185627c46f38581087a1d72338c4451bcd0c2e18581e088d32164234430b843e22fa102c30b040910b621686d08ccf035c06f803285831ddc16045eb846e0592172d32320ae278c2f588e2849b0b941264613a84a11022fac9cd13961aa45c486608bbf2dac5918b65159e2b9c1238c4c891f123c79245dd8e6a157c26745d980a20ddc65588da8baf06ac47545bd89163642132c5bd169a00245a5880113ae21a41f5831f1446273462c8d2b1912339c4e58c21105e06d443f85d7037a225c07d880113ae21a420b89d5192a272c5c493bd06e60dbc1fc82650672355409980e08baf00245a5880113962e244e68c591856206c2838ecc8b7b00245a588010cd22d344e58c21166a16f42f393050b9f1fdc5a345bd80122d2c4008dc316990b361e282cd1eed16ce6da8ea88b5f0f1c0a8457da71e20b229bc3e70a6d15cea0a85928acb077c7174539860e3bfa296c27502c912ee5728acd1dca103459040198fd22f9466c8018896707949a6814a891b24844b2437f86fe137a1bac24706e911a611b903e889b01e4525443b845e497220cc0930b290e669a680cc86ff24fc135437b81ee3de21bcd501272e25642b2430d88be0c321bacb971c1248f21b0c07502f60b7c5ed435181f23a7403d43418e4e42ba191cb4f1c262b1a186c77d0db10c2651d8a2f0f0a28ca17bd2c721110b666a9829285934ad473f42938106206a137c085116d08ce08c80cc82cb1dac3b480fa811b2d5459f95f30c3e01045a5406b801e02341868e0e8037272c66c89d317820066a5d85a8802b30fc1178ccb2a86384434c40098466006c00a87ed005e1fbc00c8b4316a215bc0048165006a2bca004c7ed0fe2005400d8fcd005e006467189ef124231644f88cdd11fa08cc5a1856f0fde2d44004861300d64d2c7f393b9103e17bc2f685df0ec62bcc1d6815509a20dec62a83a521120ea41ad8359080e0b6410180e906a201ec22684b30861006600482330fda00bc3f887ef07ce33b44f889ef19ba381462c801902ca09bc6728a0f15ee3bbc57585af06c22bd44038ad084df059400a8ce515e1059600485d70036005413740198fda00bc1198ced13de31644f8895b0012006c00a87f11f9a43649a5881f19ca0eb41e283c700322bc4593837b1ffe0d6a00cc01b0fda00544f78c59103e0eb44a787f1131624844f8895b0012048c7e685ef0bda055428083a52112101c0d1801902be22c44598895037a03840158c6e803300543f8898b13e233744f782330fda00bc3f78339021a254c840816516590026119801b0fda0054017801905262b0c55f8ac5140e0f9c6768ba1001227ba00cc2c900361fb43f88233002a3f3401787ef15862b245628a070ade0f9c6768ce113de17d462c89210b5e17bc2f68ac709a21a7c9008d6d18364b6c86c881f00321d8c3b68339078e1d6407d8751115a068c0af42c98466006c3f68015005e0a4e2468309168508ce00d87ed002a1fc47e6802f19c627d44c789810fe21fb400a801b1f9a00bc67189ef18b233945778123046642cc137d1f901ee0a4ca6242338fe21fb400a801b1f9a00bc67189ef18b23394577837b124227c44ad8b350fde262c5928c6d103e17bc4a783ad02aa0e9484483a906b60d6420380cf05b2080c0e481bf12be16142da8f37086653c4a2141658ade1fb43f8801500363f34017816512ca27bc37185ac82cb15bc3f680150fe2006c7e6802f18b2248440f85ef075a055491a83a513e20f6c47e8cdd02c9084e3d9896480bb019c02e41c7968e355c58b41c394622cda0e0ca01167505961ba85ac828f0f0484f41259e962cb207fc96d167501165f28b8914a500d667388fd1fcd006e3f6802f07ce006c2ec87ed0fe21fbc01a878310921cc42b18573068100d60178f470ec62124296403384ea03ea00dc7f1002a1fb401787ef003603fc00d87f1002a00d44c587ed005e1fbc0198045048e)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x210c07e83fd07f6147c01f4357a58e117c36b83570b3117ae23986ee8b4b01243a941bf80122d2c04b8b17164e21ec4e68c8918b2339c578881b0ec606fc38587050cfe2d148238b46837f2c9c04b8b170bd64e4c0df887b139a31641f394a31936274c4e58b891842288c6448ce715e220b43c185a510361d8c1e283ad19062f043a28b4503c21db407d81790f3e47fc1af8b3504123c3c514823700023d523cfd39301f201ec7d98561012613a45b9851c8e8b1d8c0048a230d621c8407c807b187e13ec5568adb1196203a390c35f06b608bcaf1467f80122d2c38588db168a08bc56d45eb80122d2c4138097162e2c9c0df85a5075a0f0c57885eb168a1c2c0f087c7055a27122f5c075199608c461f93be8b4b00246af8b4a837f00245a58097162e2c9c3348b05110a0ecc6368af104ce277438588db10a22d141bd8ada812f2c9c04b8b47037e2d341f3887b139a272c4eb8c8918b230844348ce71ae220b45788b490f0616949c98c6d0f8e2c122d2c0730ac61734131869503a2104c1d98b05032e3eca0dfc0730012158c2e68b4b108e4aac790869b037e1e9c3d28799007e07945618e890ff64c045a241bf80e6211c34d81d110860f6c0df8071135e0f0c57880f71db23c0c3ef437d86fa17aa293c615033603e4461888085c71cbc40941e180122d2c04fc7ff0a82273204bc71d013e2c9c039856303c2025c5a688470f3e1f6479082e30fc107860048b2707b62d2c08e8b4515b61fcc8d08b4d0802272c6108527105a1d8c041878310ee049e3e39392813f00245a58b27023a2d143fb8b350db619a4511809f15b6236c8d089cd13a6272c4eb856318b231ac6108b8910d21fcc5a683e71e1e20b490094a319061e0c29387630eda1d943ee81bd0b120c6445f906b229a105c0f081270e89149e0048b4b15b62de48d0409f8ac6025c5a688470f3e3bc475440978fee2cd41f3887b139632246108b8919ce20b4578878304d22b0c4da931f06e61fa411e809f012d0a7e0048b4b166a288c32f8d2b09f1098e1be841880e701cc5a6861d001237145a5407380122d2c039886a82af1c1c401407380122d2c613815711ea01cc053c397100101ce14f8b2700122d2c32a8c2704c62cd40ab88f50c3a288c58287f31b6a2d1c5a480a7162e1c147898c9d08ea1a9c4e989cb178233648938e2b0dde1e1c03940a7908e158c0a980a7258e2fea14fc0091696309c1768263166a1874511880102ea37dc08787f3168e0a7c19b8892872f275c43489cb1712273448383dd0195098e0048b4b0c9e219c5a641c78fb619fc3ee40cb866a0ecc77e8fc5072208f4065415791f20f6c0048b4b121620e41fd8b05066a055c58b85631cca1fcc56d8b8d168d055e0048b4b11ea23e448588390c9e2cd40ab8b4507f62c1419a830705da0f6c30e8a2309361c2c40189cd13a6272c64d893717822e2466c8efd147a4c5c893810f021a098c1cb8adb0e3e2d1c0e389b708ea198412487210a4e37ba1cbc00916962c144e58b89262e04340878a3d1dfa19a4511823f04ea22e41d994a303c248b2131d1270fb61f843b1854b111609d4147886d04ba11c42d284a90fca012c13186c082af00245a583fb160a0c1c3f994fb168e2d24353890f162e11d40ab8adb0e520e5a487c5630e4e1f82485c00916962d3430e83db18fd240e0048ea5169523e60e68c27080d23d647c88f4910322045784901878635bc196950c91f300245a5878313d90506a8c814091eb25fc5a641b7836e0bf42f341878ac61c9c3ec408185660ab4040800f09ca4de40c348db80122d2c38887070e1a2c5c5a3811d1689232e75e8b46917b1db40a84851960a2e246108851066a490245acc63083122c634f8ccd0f7d17662ea85d91f3922ae9e6950091270434220488d87ca09aa445cea7066e0db2442c387110321ec5828451139921f651182d101f600245a586bd1002273461583f90afd21ee0048fe48ba700245a58d5300122d2c4358009169620044e68c2b0fea2d342e9881b168a1d8c283857f187e1fa456d87f7168e0f9c5c645d38eda174a435cd6115e1160e0048b4b1002273462c926700122d2c40089cb17120f1c167857b144603ec2c187e913160fe40f9923d0be71fd45a6458380122d2c51182cf078e05e440089cb139a30ac1e183ad041217cc2c195ff15e117ce21e86b7000222da2e9c0091b9e2d2a2aec10f06de06dc6fb44f99002272c63e8e3b008d063e196880113962e246109241139a23bc62c895317923d5c1b793e9158238ec93084271bed047638b8cc10ee617cc22e8c2d0e2e4dfc2e986d5041233043b18ccb10f613e40c783a50239063e0c9818f120513e638b8cc10fe6332c55685f30f961174616937f0baa4ffc70e8cf90daa1d8c1ed886b120603bc24388930aba3b0427c81cd18851576a4993790ab921ae3068fcd1036278c4ee88fd184220bc435487b8336008c48145f38e2e4dfc2ea85d327fe387422e86d519821d8c24d8aad19961dcc43d822904061fcc2f9855d8aba166401191e08abb43ac2ae83a88be70ed4aa595e90be521ee38b8cc119964dfc2ea85d308ba406407c8599004655ba2f9cb0f16222ba45868b0315762c1c50985f2823b373c08e48798f2e1f7243bc5630e3a1e5c2e687ad0f8e1d6c15a85eb8b22165422c80ef00f5) (ReplayFast.packedGroup 6 0x206c1d683c50776033c1ad835f045e0e14091840f0afe141c07d8179112a038405c80b50fea11948678b34881f1fd44c543bb80122d2c40089cd18561fd433a436583062c5c1a4c5d5222509c66bb826a80b7016c5938009169600545a18271158620044eb886913aa263c4e68c591856326c0ef8a231a560b3440f881b0eda019c4a880130b06110c385906c853f1f9435b8cfc84e30a7c13880091eee2d2a14fc05b164e00245a5829f0dfe1ae45a387f710c22cd214fc76d00122d2c02d8b270ffa273414f87e50fce1ad214fc05b164e09c40048b4b0ffa273462c829f131634ac2b585670ada1fa44e58b890246288c08d876f02f22274147811106e209242e7429f80b600245a5801516862c9c3fe89d710d227544c789cd04e2288c4a98031066e0a7c1f1876f0506077480f8e8b0ce610f415d8496853f104c98a81dd05071cdc7454271807e016c01d42659856326c2bf85870fca15b40708897037a0b3c16986c48077048c0048b4b164e288c40083c5078e27346158c5910361db40bc8895007615fc87d858680772bc40918009169600545a18801139a316440d826515b60ddc1e28a23078e1db4033895102f2225407d89d5131e30ac2198443087a2c5c00980510e6a074413881f1000e038433a85c900761214265427198b2206c3b683f92476190c6aa4265878a288c1e3876d00ce25440bc887100122d2c00a8b43100227544c789d318d627346158c9b0e1a01cc106887c80e741bc009804d081e09c202dc00916961ac401f8af1002a016c1328adb2342273464d828301ee0a7c1d6807306be2d1c1048235190211346ce429f80122d2c1328adb0e1a099a141c0091696099456d870d1586099c0048b4b002a2d0c1328adb007e15ec51183c700e62d1c8d089d710d2077c16689d5131e32547d581290ce605e40338525112a25442d2855084cb15ec0048b4b007e2bc400a8b43144601cc5a386ff0d3e03f44e689d313aa31645e08c95131e35b440d881f24021db41d683c702f203ec0338895136225440f08ac303be399c3a98673002614942508db70f2a32e20f0c0f729d501ce3f98b4c80b72d340048b4b00e61bfc02d40738d6201cc0f042018fda13720dfc6e70b5105063b48e7e82671dac1dd8f7681fb00244018b4a812f033c07b92e7158501ce0048b4b1002273462c80fd012e04cc5a28073160a0ad4a5887af17ae1dec3ad850f00f61d8c293881d16fe0eb40dc8af080e7272c5c489cd00122d2c07e809707b601cc5a38451066a2bc45c6836f04522b6c3fa930d136904ce4e58b89139a00245a580fd012e0f6c0398b470d3e04cc582845115e21fd459a833508960dbc56d89b504424c32099c9cd18b203f404b82b529621ebc9e040fd812e0f6c0398b47002a2d0c0048b4b14462d3407e82b510f627344e989cb18b22f04610882d2396320c3c1862f1f661d6c0bf87630ee620745a286ff0f7e0b3c332412f802a2d0c0048b4b1efe2cd207ec401012f01cc5a38015168600245a58a23012e2d1437f87ff139a274c4e58c591782308407e8b4d263204bc5828e5907ea454c3df412f969a3b0c7e040fd81fa00245a587f5166a025c5a28073168e1bfc3ff89cb17121a7c582888508962bc456d8221261a1bca04bc073168e00245a58097160a2214578822910ea20044e58c3f1712488456d4097812e03f63cc8fc0812f007c04b8b05056a3ca433e819123fa05041b2807906ae0f6204bcb4d00122d2c61b8009169601cc5a3845115e2025c3ff89cb17121dcc61f84c315b5025e0398b4700122d2c37e88db0dfe0e9c56d87cb168901ce3f9801500122d2c5a6807307b620044e58c21105e1fdc7e64073969a00240398b05169620044e580151686308468180878fee2cd2039c7971f81013e92085888097074c083812e8037020c9914015807e2bc400a83e700122d2c00d880113962e2461089cd18b219a45118d2b105a338c641881f078a012c2ce8f0f1c760a7c25a82ff0851012e0048b4b003600fc5788801139a31644e58c2113ae21a400a83e71a56207c1e28c8319c6209c3348a23166a09942e980fb02a225dc473863f010e201200acb4d009e2c5c00a854b009617cc59a404b80122d2c00d88011446012c02dc7f3168d012e2b389cb19b2274c5e08937139a11d466387050f721aac6bd84a30952043421a804b057621ba00ac04f162e2d3442380091696006c40089d31782272c0398a230be61fcc59a865f168e1c6c23a87050f7252ec56d869f002a2d12027cb4d108e00245a5801b1002273462c8c2b0af601cc2b185f3166a197c3f98b47009e0d244308dd7103e206c21980cf075a1d8c1ad835f0402016c68f838504fa3c6a02dc5630d0e0664141807b1a0e08d2027c49b00122d2c00d880113aa32544e58cd9171201cc3348a230d261a642ed81d1158629e47fa8ded01a64984867813308f61b9c7f5833700020aec4bd886f0c82013c123805a807f00246b08b4a803700245a5886b00122d2c4008b27037e2d3400d8b45012e2c5c0048b4b1446237c58287f30be62d1c59a84750f722b6c394822f061a15345ed401b80122d2c04b8b170e161ffc4e68c59003631b4582401b80122d2c04b8b170e161ffc4e58b8913a62f040df8b4d108e01cc51187f30be62d1c59a869f136e11d43c18f050036)) (q (ReplayFast.packedGroup 6 0x155c4a9401180120104003809d0fea523c3f98b3b0ade2c2c19a8b6301022d6451783b30022003c0d188011eee27344e594a30ede1db45c48cd912a604fe35186a50349004604e87f316160ecc004809d16c60044a52409d80120f6c3cc87f50102010400386db013a2f2c0018563027e021459f8b0f16ba15bc34f8953017a23ec51e811f159904fe3cc8081108e0f6c04e8bcb0006158c09f86fd0dfe1f643f08b090ec60c645cf413f8f32020442383db013a2f2c00185630fea0104003931314262c0c584856f0d3e200ca5189cd13a6272c62c895317820cdc19c881b24021d8c3b680fb0fb209d439a847b15a652ec15b411f8e6a01442ed92d280071fd4020800700063a6408f8b030ade04fc09d4003801228dc0428b3f16422c3c5ae856f0e0211d41d9869f12a622dc4718003133626344ee89090c6218d46db8da910460e4c11b876f02b203ea09fce990db61f9c07f869f14561ff44e585f519b22ff209dc13b1c862bfc2d08d0e827726b45ba411f9d324c4a04ec0090f32211c3fa80810136194c2ad8ead013a1a4c34c811f027607a42f1937100ee16649ca913f125d04ee3cc88470ca63ab40f3813b027e3ecc7af8fb10a1e13bc066411f8136176c08f81e929b64dc40cb80cd09de120c2a4409d8f32211c3298ead0f8e156c28f809b0fea02040208007104e4e4c4e382b3033a06640c9819f0d36230c04e87590a921d8c2a88d1f09060f622a8c009033e06742f1855129d64dba2a8c2a51d321b6c8c08803139a326c62389cd0db60cb42fa80ff12a50276004855b0ca6211c75687990f8e4e4c1598193033e0ea4461819d104e1fd44e3809d01361b6c0408041000e13bc3aa80cd0fbe1f641898101023e1bf439a828125da048c2a88b2116622d7473d8afa8aa3200c4e689cb19362e2462387b324350ace3cc80410c3214347d842a580122cfc5908b3123622d72040c081108e1e643b987590aa20104a08855b24ee0a94a7d800f07fa2992152c0090102211c3cc87730aa250442ad87590082158427a87f5030e1fcc268882709fe210c754861d0d0219ec32a82a7054a101432486fd0e52271c02b82b3167e2c845b18b310aaa12ec067814a8567209c4e38041000e200c4e689210bd902062d9855105661e643b9875901020ff40078535106e5042040c5b30aa21e643b992d70eb202042c1932707490a963b982a48b671e643b987590aa201042d98727054b1b4c15291028b671e643b987590aa24d3c4e786fd0f321dcc3ac87f50b0613442d98041000e1ff44e68c59124217b42b793c88b67010400387fd139a31642d2d3b918da3f5a2c1c7f5001228dc3cc87730eb2134435880410e7615e42c18973123e3a544ad89e71662168e42d940c8b07002459084d10082001c59f808d0ade1fcc5b18d57091a15e60048041000e2cfc2b7808d0bd915463b98b9c8a9b00245b38b5d150a591a297d44503d62734441874b15c62d6c9198af88a4f020c7bb450f8eb602043ac40e781ce033227fc8470b651376aac9538839b07340e4860324be0332265cb831fdd130e2bf858101b61cda25ad4010a2e078498692c7273512a65748d610311125e400802e89030cd488344658012376c59f43958082001a0adc15b07291136101862a8897398c59b440f883e13fc4a144058eb22dcc2748a7500f50f6608f80cc8777067c1ec4365a58e10121a5c9370a5d0b3640389fc8313253c587402f805e2daa019c4db09aa00ca0a3c88f17c104be7e08f190ee60d5c3ac8081074903060a892f6810f4c2c0bc403f8f0600ee3b9875b1d2a00563ac934f2821001e01f803b15e221ec4e58b891c9e00fc43d89cb1842338c0048b4b010e2d1c09786ff002a2d0c01f803b15e221ec4e58c211ea64c1498c826b139a18a40608007001646dc4678578818300545a1803f0c5200245a58087168e04bc37f869f00762bc443d89cb18423d4c982931904d608dc4eb88691712274c5e089cd11de326c5118189059a051c41680fb0dd204a41968d752976030417942cd87ce00fa0c4c6ff0d3e4ecc4108219066620a460c82bb083a32e2097c03f10f6272c6108cf5002a2d0c01f812f0c5200ec578887b139630847a98087168e4c1498c825d113a08dc47288c113ae21a45c489cd11de20a41968e4f1aea2eb424082490642087420b834b03be448a097c87b13963084671803e810f00fc1f3803f10f6272c00a8b43184232d4043403b80122d2c01d8c0881fb0b3405ac0b50cd900ee01f8c2107ce00fc01d8ac3105e20b400a8b4303be00245a5803f144620046af8e9b13aa275c1e2898f10d2105c17a80b58b1e386440d405b80b6224404b80e10312427a04bc0b90f9d016e44c823722460bfc1b9403b80122d2c01f83e7067e00545a18a23025e016c59388011b9e3a6c2e988331396528c01d881f18420f14641809680b700245a58015168600fc1f3812f0246016c58294052802145c96381e115b6236c07e89030c5e168c2e740978f52203a01dc03b103d016e0049053169500fe05a803f15e22d3400a8b430fea2cd443d89d5192a025c01f8af100b62d1405a8b4d0fe62d1c43d89cd18b21fd459a8cf700122d2c511835b06be08bc56d838511b60d9205ac009169600fc578805b168a2d345118b27100227344e58c2b18b22e2466c8d2b103e) (ReplayFast.packedGroup 6 0x28d4335849d0a460302008c0030e6600ba001c0090e76209c02080070f320204001813b0fe61fd400889c7013a078451b8b5516ba2d8c59f808d166201746c183d9073a10cc05e8de683c3209c4e38041000e07840f4c02b145628bc50d8a1f0dfe32920f0c1e1165a3f4c5948b25024a0e5c59541e183c22d3c59b8b510dfe36bc34f8267194a2dd44e689d313960ecc1e383c5087a11144908bc119b203ec60188ad127a137c05341e183c23fb430f86211d1e2cec37f8daf04ce3a2c4e689d5078e0f1422287b3131e030475741e198c2065e3d98c3680bb002441389c70082001c51b8b5516ba2d8c59f808d16620e741ec8d8316421cd405e940d087a065c4c3898519ba31644908bfd240201742bc4197801228dc3358e130a962b343d9805112ca38d426440bd92ae30ac4ad8cd9130a278c5fe866b2402030204ec009104e271c02080070e76065c51b8b5516ba2d8c59f808d013a2cc4572839d0d3e0f646c18703077e3d9407d81791cd222b449e889503124b5c05981e112ae30ac5f28cd9130a300c05e41e180122cc40468b550d965034070843d1c26442404441978082001c41392b50ffa273464d8c4713aa263c62c8c2b0e7607840cb8b5116762cb430f872483c3168c5954197a56a099c1e283c70ffa273464d8c4718b231b440d8921138e1db434f80fb16ea22b487680a78bda17c40d8934480231fcc3fa813b000602043cc801108361d64268809d0082001c0f080a716a22cec30f819683c301040038fed1672065e2b7838b0bd9029e0208007104e1cec37f869f1b5e099c4e683c7078a326c62c8c47103601643b689b902f20004159409d8eb213bc268801f0af207a448f850f1796279c92b401180121fd43f9800301020274008953d0082001c95a8801139a326c62389cd18b2206c40f8ce529962bbc5798e51014d004604e8041000e020400187f30fea08e42bd813b0f32209c0cb81e11002273462c8ce5002107860048b55011a2a142b28acc832f002412f809d0082001c04080030fe607845aa819716b9078640089cb19b2027402080070102000c3f987f5047204ec3cc81e100a217543ac87350516142c2ee428b89ea14d49cc41e19ac22bbc5798eef15d5027602080070102000c3f987f5047204ec3cc809d0516103c2ec81e11d320f42207c041000e1e64001808102761fd43f98239013a0a2c19f857b104e00421cdc47b088203fe01083e306e5004639d80ff144e2d3c59b8ac50dfe1a7c6d7856f04ce27344e989cb262639fc1e383c512422f0466c8b070eda03ec60185a725ae22b449e89b10166057c00884df0be103fe1cd8a1f167203fc56086ff1b5e077c630826713a6275409486250c420f1c1e28bc1192a263c0bc80fb0ce6225411b80c10ea60fee2508db6873715bc30f8c61140e2b1c34f83979b5e0e744e681a71b990a2e0048b55167e0a2c00b8acc851700245aa85d903c22c841d68f4d1ddd02760048041000e08e42bd828b16aa2d7459f808d15ca00242b7869f146e0e6c059839725ae259404e8b0e873715bc1ce8f6507b203ec456839b08f63b6c4b28cdd18b224844c38c6d0bde50dc0af439b82f2249c381856f042a0a3c1208d47088e0e6c64092e917f90f661e38814873b1db46e687cd130a3e4a1cdc21502f20304493866b088e12944c343979fa215bc05f90a71236247c2f7401188f60044741428b80124ad4020800704ce0eb41cb828b25ae024cade428ba56a1ff44e68c59277216941454397a33a510c3ad423980122d445b18a2f16b22cec2b7861f1ac2318457b8ac904722b8495a91a11cfe099c4e689cb0ede1db41e3892119b203ec0d385ef214e155a11cc00916c617640f08b1d075a08e4133438b9aa225ca159c6ff0ffe272c5c489d31782254c42984c504923cbc78285310f29065e5428c5712220024542881f13c623c457d8b630d3e28dc1968e2911c6084410c8197098a07746e4428ba56a31849898aba8503002433741e980122c3c2bc839d18d904ee3f9813b0ec6020402080070fea373c0048b5d16c62cfc042869f033f15bc82a41598012403209dce55001202045ae819f02761a7c0ac419f8082001c2b78ee4832f00242ba85770ad21fa451b8a8515f62f0c05686f5042208640ef84c51b9104ee3fa800901021d8c001804120aa001c5aa881b13ba246404685ef018615e459f89e7131e278c66e899116ba0e1c7af817f0e7639b41968acd15f603cc09d81598fe62d8a09dc009167e2d547368acd011a355c590813b0e062b94903885c8277103c35f40bd818219aa053c76d034d027649085ef18b2217c40f838b12a500466db87948007029c00487990102211c3fa801109fe1fcc04e8ea90082001c59f8b0f16ba15bc1ee869f000639ac05e40a78f3202043fa801109fe1fcc04e873b108e3aa41768041000e209c05389cd13a60e5c64d8c591782284c5818b090ade1a7c37f813b0ac6399456982471c1a2a8478285310f2a01644dc40a783d6200c19386fd1e3e3a6204ec009108e3aa45b180a71615004604e87f300222de4004880116c500460048041000e02743cc88470fea00443f98b3b0ade1f1c5e5855b16c602045ac8a2f07f61d8c3b7876d25ae1d6c3ac87df06261f641cd84ef09ca0a2c14086fd016601ec1ac880302fe2bdc4e680fb065a))) (q (q (ReplayFast.packedGroup 6 0x32c1bd80f70ed61da474a813b066200bc0b0865328021072329c45f1f0e1b34313c23106f1107614482650232023467683d913e205e466e9127051d0cc609d828904ca0e543fa8119011a0f640bc8033051e10742bc418b865a091c0658167987e0a2a070c653005e03843f48647051208e4132876b0ed2195c1c3818b06620ccc67289e313ba279c4ad8c21131e53447a9816720ca0fa41a2418b805e020411c80cb0fee027400483850316390414583ad0c4d062e0178385066e091c0c58a388caf00bc20187f70011194e3fa80e0891b0cb40654477984231f402e40e1811a0464144823904ca1dac3b483d900ce06f40bc8951112e0cb41ec812304ca0ce400080e11bae336c615846d08ee26144bc441d891a449a1e0ccef0125062e3f489f113de256c7028c590b0215fc648881f083a190a0b3c33f04ca20b47a98c83105e178c32b878d0c92188c07d88af0ca6037c1e081670316244232bc82d0f1a195a226c3a92112113232bcf530cab320c1354653819609944168c830bc61e3432494df01f5178e7a9854f105916c62f185b1001d192e6f580ca8b8708e404e80090b86507a324c1dd03ae011a0adc74102b6153a323c6b103f500b623d843d005918663f986188c8b2004065461981962bdc30c8af50dfe18a63ff89cd18b2182230cc6190c51190638282668c7f1a9c3c38c148a0b18fc2828f3e8c7f2124420877f068118a69ea80ca8c332bdc0018af90d4e18643b187690ed618a431f8aec814f24843de89bf067200cc053463f80062be4353839501961fd45778e950ade2bac315c7051c8518a61c3839500062be42b480cb216a20044e68c2b18b2248401887bd0afe34ac2d346199b9e032a30bc3c502a1160e2b487ea8a931abc3568c2b1242375c6f38583231e02dc2a441ed8ade27340f687691b9918362b49209103d182e19793908c13000c149460783ce172434a413f8fca04fa143c633050d002e381800a814f1fa405340198fce0062302c4750f7104260e981088a1f4b5c287460380ea55c22f4c5e90c2d18062f48618803b17a400e44f58bd213d2003c601000d17ee2fd80068bfb17f400345f5ab56001a090c121000d05be0b7800689db13b400345f38c16001a2f8c60d000d05ae0b5800682e305c4003417782ee001a273c4e7000d178e32d80068bbf192c00345d38c8e001a2e7c645000d172630480068b7b181c00345b38c0a001a278c4f1000d16c632b800689e713cc00344eb89d6001a09fc7e7027d169e013865c850f15bc34b400b80160a1a2d2cbe5297509ce36382728b47043c44941098c6a0422047c56d011d166e53e80ca83d307a4132412b8b9a04aa163c729058d140e2818e5a8b0715a441a45658dfe199228dc0270ccd02a628380a88a27144c28d455580561cda014c0290e590afe2ed82be8aa301e4849454980561b2229fd499005d14d638e85bc8a6316ec34845058baa166a27fc7171ab513be38b8722874f1bf41d340438006010a272cfb9005d13762158c5c8997180c00344c988462bba263c1610fb1039e9e880e6897709241fc4009801242da25cc0090e41129600490bc811b0024046426f801209ba250c0092b79127600484ba890700242ef408580120212223c009102100f6004803c881f002487c44038012527a1dfc00915010ede00489c88087002402142af80120aba050c0090141050e0048142872f00243ea438b801240aa1c2c0091e610e0e0048a84870300242d842bd80124efa159c00907090a2e0048ae4851300245aa4265801228da11cc00916cd07860048382839b00241c041618012212a09dc009164104660048b3e81e300242f140ed80122cc2065c00915f502f60048acc814700243fc409d80122d8a040c00916b90106004873880470884ada4011801200445aa8003005e212c020861d0c46001c01187830ea2527ca26817707b6180c2fe8e4109d61d5c15e935b1509008e004800310962d545988011008200bc31180070c5e18b430e8a370102278c4ee89e912b623c447e890510d2008c587949f07c20ecc04e80bd02aa180c2fe80a309d60af40f8807b02fe032c13582fb010a0e42065c8af0806058405b8580817b002458780850725028e004802f161e0f846338603188a17f427582bd00f603b40518119001e1004065409d80122c3c1d98003005e0f845aa8623076e2bea011c0f100462a7405e809d057a0eec1d24023a5ae3ecc15a87c702e20ea401188c8813b2a7405e82bd07760272078c83b09720af405e860309d6305c963809c817b05c426e8120813b319c8448c45039a003a040c00916aa000c0178623000e18740088a3719ca31b440f8afb03120f1441d84b90fae0af45ae92670b1e0bb4265800f289a05dc64c81cc8083000c0178ce300122cc4001802f21b206241ec8a370e7627c44f789f50e6226444ad88d518b2263c0038ce51036207c709866d0cd62bec3b183c5159a07442a5850509720544407826510de252c35886bd08661ae405080730d063adc2e484c715ca1f8c07482891ee500460048b551662000c0178a370e762cfc046856707b243640c48011000e37041e2804100ee13ec27580fb01e22d8c66f805d13e227bc29f895b18b2216c6f3405d9ea6018c11b4041801228dc54283c5182e0f6c41789d913e227d44ad898f1bce) (ReplayFast.packedGroup 6 0x3b402382650ec6211c3fa87f30232027405687830f0e1e2439f8187027602bc1458c3f0292032a057c4750d4e15a412388cd0e120cdc19c91eb00320e3c087895712420d140b18181298502b602387f3013a211c3fa811901c2020c11c8763015a0cb40658c3f05160cb4065876303161a9c0578be5291214ec37e813b279a158ca8040af851603b42b482650ec6255c05786fd0e4e383409d899b11ee1eca057c7bb01d902b63f9809d0d4e1fd408c80ed0ad222dc4ab88ed015a032c61f828b18a21bf405740ad815a052410490dd027508fe05b8584842710bc88241a58c3a17f2066c0cd019606241ee80e101da08e40fd86b108a224444f78167072a15a422888fb0ed61ac41d783dd04ca4a6c3f9809d072e1a9c12490510c1623b406f82130159059e0178ce7147223c448040cd83f6062407080ed04721d8c0669047034a059a0f9c3b3005e002469f40cd845e0a2c0c480e101da08e406681a587ba02741cb86a725c623f42b489f1072a28e401740cd846206241ee80e101da011c334823904ca1dac3b483b3019a04ec3f98d07005e01ec0bf815111761fdc08c85670682042c95b8070819b08e407080ed031202141178231008e08fc1d987690ed61d8c7398713051608a4132849b03e6118407487c3108e00bc07283dd0ace0d04080810f019a055478a8909120e256c47e8cdd20c224449de9245034908fe3b18e7305160f74132841b08aa1fdc03d81190fe605fc2b3802f02ca0d04086810f04ea153c11f8d8686834c5c24088fd0e7a27c45c041f389361d8c7398433045e0a2c118818901c203b411c8265017a01240f9841b08aa1fdc03d811902fe159c085808f02ca1204357827483e702f4739818907ba0214230949505de033c371810b01cb1fdc08c40e1808e08e413287630af6038409d81fb03e60cfc1a08aad0e26411c11d834d0a124f34114828b012605fc059814d09724f8c2698119258e02f444a810b0312021402480e507ba1b8a1a0c1f303f6038409d80470ec602741a08085187e0a2c2df823104524e4cb0680bd11ee04642dc90a5083116fe61f82bd079a0f3c7db4341847207cc3b1804703f6038409d834103120ecc61f83dd013a0a2c1cb8709048e23ec5e289072a110d0604e813b187e0a2c384824706820e543fa81190ade1274b0680f708fe183ca334341813a08e4017838500122f120f9c2390ec607ec070813b01960e0c0f98149005d08762198e7282930e5419687f50fe6046404e856f119a1a9c45b828b11da1ca40a441f3865a1dac35882650ec60f9c2e58f8b134e339c10481f311fa411c04e8dbb175a0614109c21d118a134a0e5c6a708ea2362070c1fb0a0a011e11c81cb013a1a9c023802f072a0384323808105121d8c10985e3023202342b788b71236277448e891f18da207c77785ef03120eb409d8155089a0d02198d40108ae16fca0092d10a2e17a4aa181930452039a177c35b06be08bc15942138512011c017839501da15a411c81cb013a1a9c070864704ca1da42f18119011a45fc177833107b2084c39584d28bc7011c3fa802e8ae710cc8bf41cb808e1fcc01740478c8e038411c804701da072c04087630e261b4421986650fee04642b38de712ae308445b873d10550c3e38c87a304a60c9c37d87dd09ba1b420e5c8270c8e0204144823904ca1d8c00481cb0ae605843b587690e52178c17683270fc60c3c2a583ad1332207c31689e70c9236622f1c8270012020432e872902c2211419482b90c4e0eb42f1465d8102196e3948ef28c4f209c5f045e3870a3902187c729108a1f6c18a830f074505ee194817a8ae7002441384028397002404e80e10516209c1c281ca883b04640469002869b115c368422387d208da023c2390ed21dac32380810af603841328763008e02f42b980cb070633944f189dd11e230846b3828b0e52107404e8aad208e0b1c3688209044605fc22b834d016644040bc441d883a28e22b9ce950276209c0b0823906f6178c145809d00121c241c28ef4808f209c0b082390ed21dac32380810af6038414482650ec6077c023833f0bc6027431383c70cb615cc0b3465b9d2a04ea2b9c76b0ed205e444a80490e121d4c45388a1178230842b94627904e05842f1809d0512077c20e8dba8bc7047411d8626883b209c1c2404783be099406583831c5e01c4939862f0c5a0fa406c804681c308e407080bd083a00bc32d828b0cba12341f3833f0af60a240ef82650ed21dac03883c702f203ec03388950bc625444f889f5114a263c3a980490025189e8238aad0e26189a32ec0e1017a03b432e927501951976323808101c203b432d841d051202f40ef87e90ec61974118865f0e261b4421981612a0215fc2a58ca68ccb1fdc046465f81c202f432d828b083a00bc14481df0472099404e865f1b7628e416989ef13ea27dc62c898f10d2386420b831d0b1e384a32fc41d07091976323808101c202f432d828b083a00bc14481df0fd208e43b19047013a1974393813b00920e146dd8a39075a27c4975835e8cbb0274076802f04ca1d8c36c84330ed61da42bf89571856256c610898513c641942f28a388cb7191c0408763187e123220ec7f50839195e1ad835903ea113220ec0e1051202f408c8331802e0e52070c0e101da191c04082390ec6021419683370672)) (q (ReplayFast.packedGroup 6 0x32c07680bd005e2e9c08c412d8cd6195c335812d1456063c5af412d8cd60b640968acf00860c44573412d8cd633ac40089cd139631644778b8919b23d5c8dc813f01ba0cb45d9812d053e3faa09fcac11c761b2409f85f68cd70b6455c8aef0686042c930880108d6272c5c483bd1b661b8411e83728caf446c599418f958e2ce42b3810b031d18860bc8a29051d050e1e181428c2738043d446039622178e55d8b0302162872188c84f0621148e316878b1d45112e2e684ce887f10fc2c3421384260c521f1c5b106d10ec62258ac486d3178c2fe8177001d057666c8c211f2a53e2081c5fb0bfa124caa940c5866a15a40ae810301a603121a1caed0ace2bba18dc5691ec104360868b2e85b71c14589429f8d660a7a16ac6210c050a6e1598656821b20044eb886913aa263c4e58cd9139a24846448a1b138e2c943de861f06863b6c4f586af19aa19ac2f6810d0a46136c01982bb05b609ac1f1931506d20a6c459831b05aa0ec40af44fd8d4e184a1bfc6230ad227344e589d5106630ac4908c2109fa263c378857f0bda018c8cd841f06fd1bd644f81108c5f18b431786f4883b1fa4205800086c715a46158714860b2e5c594420195e6335c67141ff96a230346b840bf8512099408c808d083a0d8ca0f8cdf017e27c44f7895b19ba220c7ed910b060a1d2423d81ff0401002e2b6856b13a62f044e68c9b01f6085449583f917c6002a309c9cd12a6274c5e089cb003200c43de86128e2b24842c0875d231d1bd6045864911d6105a247c48f001d1bce1c2882c8dd31d1c1c846e598422e240278cf51906392c982927906da097412486e90dca1b7c42a85a4809f30845c48e4b009d168640089c1139a272c610914719ea15a42d0945c8ddb4d9c57a46e78e3e0c4a371c1770bbe17f2369c6370a5217b220bc4171b8e104a352c8fd010a238c93c86a50d4612ea368c5071bcd02962b380a48d9b177c00746cb82de17f2364c63d021e37da2aec55d1eaa1aaa363c00104b911b621a84db08da221a35bc8fb0f06241c9e546b59b6620b20eec211098a0b6c47488971dce0774742424d80de0932357c1dd1a091ab63fb8af68d57022c7f84699969e1c2c58c46979a2e17ea313c6270cce20a46e2469389d21d62348c4eb000e15f62be81770ea11a1e40086839396308431386671052338a33fc71f0cfd1a061f38c7a8cff094437d467d8b3244fc003467ba27e1d7a0fbc5cf228217ea0cdcdb31a5906460cd81910cbe1662014c1f7005119d656089fd159d19be5678b11147a2d02336cabb1cda2c0a333d2811056188c59b46658dfe2d7a32fc007208217f232ec4ed0cd5191e1fe801c89db187c3118b40875f13b41d74627989e27f459b427b81ee09ea312c8b500f509ee22c827a88e318ec23840e3812e038a305c8090c07189413543e387c622321ffc5bb07fd178e27885fa80ef007c7d98bd700ee13d22dfc4eb0ebd15f60b883f71f6604821fbc4f30eb1092e1fb8791049615f22d5d26716ee36a22b0cf2f0dda1bac125847289a3134487b85fa8a7756ec00785df0bf510b627886030859147689b8f5688ab1eac22a44d78eb21f1c275807a89a30d3477982d6833f067c08c447188e216aa25dc10f021a111a230c16b0bf9116e028872f266911562788758885f01ec0b885fc885b03341eec4f1075f174c2fd439f8d1e03d40a6434189d617ea18ac171000d0c1e2d9896e85af04842fe420f987e158c39388aa840704649408e070a7507ee1838315038d07c63198c96830b01e403a860082931a243ed40e18c662662066c5bd0b9201ea053d5052ad5011e02380a7072a08e401780e101da032c19682650ed61da41c18ce70b963e2c4789061041e037c38a4047814e0e541c28239005e033407080ed008e09943b181fb029216f42e492c700f608c4823835f013a00240678e41030a0f1c3f481650976361a0a4c763008e033405381fb072a0e1411c802f01c203b413281490ace04642e787f70bfa17ec04e8009147227c44f78e0518b234ac0b283f903e23cbc09086fd085905263b18047019a029c0fd82d70292033c1af81b90462080c22642d78ec6011c06680a703f60e541c2802f01c20eb496382d7068239cc0048e4086830e541c2802f0472116c2858455000e04841148e0f1942411c11e86fd013a0024a2542d7a58e15841ca802f05320e7c16b850b000d0b5e11c8e730a3a027400484d10d4e2ad451c41498ec6011c06680a703f60e540c28149074601fc1d4944f00d6080e0b8812100f6139c2b084550a3905260c28763019a029c0fd82990292411c7398203089a062e0b88187991604820a4c0a7072a0e1411c802f01c203b41328148830b1d8c06680a7072a07ec1c28239005e03840768265015e08c417590470532052604e80090d4e53dc51c8e41066e0ce44f889ef078e256c44181650b0a1d3c49e827509ae4962057c2d7064a2f82056c0df2365029e056802f01c203b411c80830ad203341c382650ec60e1405380090e7e39cc21980af02ca34ac1e389e300e2256c0c28584815f1e342a787d30c72324a053c385005e1dac2b482650ec6029c720882d013a0f1c4f889ef1ce605944ad88fd12421ef421988ad0b0a025c0199264814f00bc3b58265070a390441683c713de059445680a6815b08e43b5808301c2) (q (ReplayFast.packedGroup 6 0x18b4111408b8d3e032c1328189065e11441dc899b13de333474f83f504ba022c135889511c2034406c881d055e29a44f189dd2316238c482945103020ac206cc3b9065e1dbc1208f5713ba49cc5d8890503023562068c0cb03120ee413280d9048220741578a6913c6034410c899104e509063b788bc81b30ee419780d924e5044e2d985fa81bb044c1e480dd04820e266b08af68483090406e86ff0ffe273464d8c59188e130437f87ff139630844e98bc1139a316464d869f091a2bcc1228f530711123637f8c04859f1db473f429f8be61dd4348424184821864001829e8483090406e82cf0dfe1ffc4e68c9b18b2311c260825f08fb1bfc3ff89cb1842274c5e08e9f139a4c8434f8c9b18b209144eb8869089621fc1f594a30bae105a225c6ff07131f4445842cf986e037472e8af6848b1dbc40e82cf0d81090612080dd1cbe07aa120c24101ba4ad40128a0f15fa394457b8ad10ffe27344e989cb19364c845e08c21154252041228aef0b720e241e585b303ed0f2e3ff89cb18421fbc3e880fa87132bf43ff89d31782272c6108ccd29022b444e68c9b15422e2450783bd19c6528c33586390ec1091657e87ff13a62f044e58c21199a2b444e68c9b1542283c78794a30f7d090606e8241010651140f59233139a3aec57142418106037495a8afd15ee2be456893630ffe35a4751852f139a272c1228241193631644418c21275a278440e8bd5105a0e243b340dd81ba0f266a98608836706cc3ec436dabd2338a189c327038d00a62d9802885db0fa481e420187ce24020bec76301061e5c3ad875907421c749a78c29062504de09b93c281af1e5c3ad871d0ac6035c3ee817d268d03764008e5f01b906ce9a7875880c73364610856f0c664a0463e8cc900c61aaa088ce4b0a9e39bc3e940df8e3a158c22540dd81ba2bf457a81111b66037c3858aeb1b9e00943b180830fee06cc1008c230c8906ce3cb875909d6115438f85b30ac621e49ef8329001e01ec2ef846081bf2bd450787ff139a272ca518c5918424804671882d1906037a088cafd0fee30340cd40dd95ea2b448d089cb1842273462c870d15fa283c06e8db32402338c4168c832946037e30e8e7f0f0600945c48c210db61d8c04187650eda03ec4d8879305da49048d684d70be20da206ecaf515a246844e58c2115fa1fdc0cd40d78ac61c743ec40a5881e382a012c025014a032c0768011008e103c06b8bff0729035e0528025019633944ee8c21002200bc06b80090de5035e052802507061fdc056c02f011a3702052c0251002273462c8ce50c32283c5798af515fa373c40088330ede27344e989cb13aa31645e08c21131e207c83283c708461efc3568aee804b009404080a501da032c056813b01420cb404e87010d3e099497a80d701ba084406f82190945037e1e5922481bb40e45f140d784ca4bd42b3856b0ada1c0403680dd01be1dbc3b681510a36226c467824911f63ae41b681b3022102b60128081014a03b406583c900060cb402383950ad2158c04e869f015a11f406e80d7017a1bf438185db051601442b984ce88fb0cb41ca856908f9035e1ca8569013a1a7c06b916d0ced0f262468025014a020407683c9013a1a7c07680cb0aa615942b4859d005e19a467289e313ba0e1447e8c2124d6214c4054565819622dc4ee88ed0706207435d83468aa7027434f838b19cd1236012848c87930274040848d0791128e2b683f90aaa03ec2c3899329e90f2606583c90d3e3524065843704ca0e0c7fb856d0ad605e41478211176110de1e580df24e50f263b783c9043229a2056c3cb0159050e03380fb12a209d42a9843708de128a012c02516560294596812515da159459980030285159637f8a1b0ffa27344e989cb18b22f046108b892372333462d8e530f7d009609f802485a307a432b41db82e23d7c2be40398b9e17042b180298d2a536c2fe40259ac202943348a0f15ea2bf472886ed15ee076c2ce802515d6110c3fe856525ba27344e989cb0ec61db464d8c59178230845c4948105a2048c2e287b30b9e00e412f8db31a56202c014926a8073048c4e98bc10b3a2b442cd9623007211ac3c18ae90b6e4b5c1fb93d085a32bdc57586ed1ca21ff44e98bc11c9a272c5c48c21139a30ac57a844325ba37641688a0f15723a3c3f492630f7e036c831402595ea2bf405286ed15ee076c50787ff049627344e58c59264230845c480250aca19ac40f881b05a634ac3f780fa8cd717042b1859d15fa19a42e786071b663d7c416880b0f0649ac26b91ac804b02943768e510ffe274c5e08af71396308466689d5192a2bd44e6932118b2126c5078ab9077a097c67192011a5600948d187be8caf0c443fe402998324eb416880288acb1bb404f41db941e2bbc1a187fd19be27344e989cb185631645e08c2119b2490c66487bf0ede076c2b240a58fee029407681190ace032c040832d092a339c87f89a712b646ec35182191fb6146a052c13f28063584052412d9002272c66c8c21199213e2052caf505b204b440089cd13961fdc66c8b891842283c0918afd0f662bbc1a18cc9014a187432b8e8f15d5195e57e87970e761b6c2ed85630c0e36cc7af84d7105a16248d68f548bef200467583118f66273214fc08310e504b63f9812c831f1c2c589413f9ac21862096c7f7025a) (ReplayFast.packedGroup 6 0x8662e984f68237176c2b1871312aa014424584cf001e094c18783270d9e0eda07acaad0b6617444cf8595208e37f407a86c2814b029411980cb005e0274076811b0232159c01a411b84660e0c04e802f0196046c0308669004a16741118239008e00243538b7f1b9a279448889ef13523424416882b0e920fa410c423396e202946b08a0f15da2bdc1198aef068620044e689cb13ae30ac62c8c2119b221a49218cc9260a13e41e28f771b664c52119cd6102360184012822326c6283208fc563023d088e3b981db0b9e17f42e480cd09ae0ab43c181470b8e0eaa08dc11b005e2bf42558b108237029403086690236032c04e80ed042e062210cc52b0bcd085e22889ef12220ee41978437223a0f845c08d090826320c3c8830a8237046c0528ca9042e283c5768af715d22bbc1a183e11002528c7bb89cb13ae308443483f3262a04b210bc4ab0951046e6548d6115ee0184574859d0cd246b440083e11396046c61083f310150776585815715a5029603080a5004904de383870515a9029605185b30a0a16e48ff85cf020602942fd81dd073e124c0a281370b6d040e2d985b90b9e040a100c99f0cb637f20eecccb032a4dca052c5b30b72173c6fe810280c3029401780cb00c21b6c01286b119ca278c4f488f110d20802052c1dd014908463cb83a083bb2dc403087f71ac213220eac165103501f624f8a0520990186030807d036700bc00880dd808e00241c28f4680fb2dc403e80a59ac22bca03ec06100fa20044ea898f139630844e68c59185600943588dcf16de20cc40f906505a6397c57b8d2b260a1ea411b880f1122141c70c857f0b0e077c87d407d894a2bb2030c02500fa032c017809d00c214dc1454061851200bc03081890146058401783ff014a011c0048b7f13ba308437940a58e521dcc881834d08be0372030c45107c227bc65a806080fb029403e8b6515fa0774573407d814a0ed401281b300fa20044e689cb17d23084340816103a901f6052807d16a22bcc56e81dd9cbe055a03ec0a5076a06cc012880102c2272c61081d503ba272c61089cd18b232246718ceb28da368c108807d15ed08464e68c590ee2272c61089d317821a9c3c28a390e0a1bac6d994891eae423c17e842683bb1c9c70e41d580761e0c3ce882b105a187431183db06d20a7c0ed92bc836732a458583ef15a5038e2f8807a8177075440d407d9eae2d84847877100fa03ea052c02502c202946b08afd15e62bbc7b7878300764d8a052c161004a1ca405d8d6115d62bf45798af7193a27344e58c5918423e640528d7122062be2052c0bb08be115c06e80e30ec6332c60d80a481c702ec22f845701ba1ca49cb832900f6284405240dd8e521dcc0d982c71de61d440b680ef046502ee394845d0b7620642888ccb05c642bc03d85dd04fe4872052c1710be2197a02ec5f10be601ea012c0dd07060094001804701960e543fa81190ade02944ee8824804b02ec06e805d019600941c18081005e038c0c48385065a07746738047081e238c71e88170b3e039205dc0dd013a02ec01780cb01020cb41c285cb134e1b7c35d87b7105902ee06e8383005e0174065808104ca0094071818901761b6c1c28bc3065a172c7c58ce7134e264447e8211012e07740238239081e1afc75d90ff1222108412641dd9f16033c3cb87c70fee4f8c0c0c119058602f205dc0dd005e032c0408265013a1a7c05d8119070a0cb401a8ce70ae223f470293330cc102ee06e809d0102032c1c1805d004a00bc132838517860cb412585cb1f1600d44d38249017608640c08575098a09d44748321109a244462c881d1eae1db407d41818b7216cc3f840e3865e11441f0891113de20bc426882d134e34243e082f5042e0864942408b9a3604ea02ec0dd051201741ca80cb01020994012857b0006011c207832d052641544f485770aea21a41c1926f1762085c10c81dc80bb03740658e45004a0374040802f02c2017404587f70301022e1c18289019609942bd809d0e06038c4f889ef13ee23c462c88692372499c7ab881d011606f435d88e7112e0d1c1a78ee7066644aa071c0e30303023467140e385123d4c04e93190e061c0434f86fd0706032c2bd859d00c2038c5bf89e31322060411c80091a9e28e45e98bd107d22a4413586c511ba086410882a08303032c144859d00c206241458ce30c3a188c14f81db0bfa17c47af807b23aa0ca41ed8ccf0fb5038e35d8a4080bb0374065805d1c8a04640178289070a32d202ec0dd051205843fb805c81b31e5c7a4875903664d3c37340619ea60cbc2288b8107c23e5447d89110a6643d424a809705e5017606e8383005e032c04080250af60274030838700ba011c11c80090a9a2dfc53482a317a62f444f189dd042238146108e9f0ece3cb202ec383019609942bd805d13e227bc4fb88f111fa316443491b924ce3d5c0de8897070a192c7c680e280bb00bc98c8f5300ba3b5c5bf8a6913c627a410c8e0510d23a7c11b88e506420e14426405d805e09943b7876d00ba1874311829f03b617f42f88ce500f6278c4f491d51c0a21a41ed8e9f178618ba02ec76d0ede1d8c7a99319106220ac02e864904d61e0c07d808b0a3a27a42a588690a8d022e8dc92671eae0542030c0cb0312022c3c2806081a3153c737823680fb3d4c03e882b105a))))) (q (q (q (ReplayFast.packedGroup 6 0x5260a48b65162205d45af41498b1605245178b0b2aee0ecc400922d1eee272c4eb94a30482308443484b70821066e4008b8b2c39060601285cd04c505de4ee9556829305240bac6ff262505264e08b0b14261bfc0a487ff1eca0adc4e689d31396528c5e08c2124d222c2032cb0b07e20cd46108b8900ca4904641926b0bcd059e012822b04424e4c31241578cca2d920a5c5f3233d05265858a13162211f45844145867e009209fc5bd0ef213ac216853a821f173c0668341085d03be8ba8f1c81132a9c04440eb855a0332065c6e307ba003a030c5b312de040a012c0250fe601841c180250006011c11c8619065a0e5404e86a7019604642b78dfe81971fd401240bb8e4e16ec002845d10320674267855f0bd1029e353860d07de2b5a037cccb1ed201ea030c13f0049015e5b08a33167a2c7ca79818315c500d602480ba8067187c0f6402581de00d40378025019604641c28d28804b015c01a803300de00940308d611b664e72012c1230db6009435885f706362bb45928ce7065a18cc2e590ff07ce23c467181fd201e0982030c31b02322bbc56093e91649015e01a8025006601bc030810f039a015c1de80eb1ac200ba02bc11d00ae029a087c02500662ab401a806f00c20b1c308820101d603be5b8802e81d703ac0c080ca81d720044e58c891842339c0cd40a7814e2ab438987a10ba2031c0f38ccb17b601ec0a282df06c205246fe40afa5022e0458140a78ba204743898057133e11fc1a6814501d501f667f8118806b1fdc019c06f00c2009401980cb005e027403e80cb005e04642b7803480fb0274053807d01d9029e2dc85370fe20a2c3078611058d00ce0378033015e358405340af806601bc03080250d62126c282831b1ac22bf457b8aed15de18cc71d939d10c205d41f483eb015d00ce0378061004a00cc0778b6515fa0f0c05585630e4e1414599856904ce4fa43838acf03c22b9a077c06f029603bc6b08a0f15ee2bac57687051002389413389cb078a30840ab40ef8296059c03080250b72043c57b8aeb1b661c143ff89cb184228e44168af90f061dcc96b87c701dd043e03085b9004a339c1968f8b1912269c06787ff0412165437e810e82970e2403080250a0a1c9c2b1803302ce01bc0bb81e502960ef20f2caed0ad2283c35881e11572200471f89cd139630ac62c8c210afe207c40d8d7110b106161e2880e82ef018401285050066059c03783c303f6052c3da856904ce4fa40bb414b8b82141439385630ca2079408b86950b6e06141dd814b00fe12c450286d483f71414393856303c2301403e83c3157e172c1f386df17be20b20f0c5c10ca2079408b80510d2a06140a5c4671eb2052a019c03316e102ae3208b228067059c03780331ac2283c57b8aeb0e0a1ffc4e689cb18b2308498280ab15da207c71283c5079502ae3ff89cb1842018401280ab21be1ad2055c5b90ee61d4405592d701df0534347840501dd055e98283ca81571d443e3403382ce0e1c0378061004a14146b08a0f15ee2bb42b4803315a21c1c0ab82671cfe27344e583c5078e30ac4908c21260a466c72583cb04d6141c28088af052d00ce0378061004a14146b08aed0ad22bdc50780ab21be2be40198ab91c7e20044e689cb18b2308440d93050fde0592019c6a700de0184012850515da15a4507856312aa116c6d9846b086635c4a7b8e411e163d1c4f88339066e0f14269828f006622220bbc707156d02ae2e087270ac61dcc055875127be1d643ee800f0a7a09fc266416780de0184334802527aa032c017809d03120cbc22883b9122227bc1e9821707c22e0407689fd092a269c20880090232033c10483190ee605341758299294d043e3088bda81eb2c2c3828afe815f337c23d827081571c9c43240a795fa2bdc5758aef17ea346a052cb0328ba3b2a03ec569006901be0308025014a01f4065802f00de1fdc057818080df01f40658025014a062422889ef122223ec1dc802f0db61ac43fb811907e24014808810f19ea059c641806f0d5501f601280a50e2601849ea80af00fa177c0bb80ab0dc6132c2d980a6815705dc2ef809b004a158c37185bd0b92033466584cb0156014c06b84ef09ed02ae3898329045a21e476986d880fb02bc38987a1015601f42d985c9019a332c1248273001d01f605580550f421c4c07a800f049a078408d807d042607ec0b881912111084e2fe85fb02e210e208dc253285503d6389855b0ba6088c2fe8aad02e20d8403d40ab8f421c4c2b182330ac61e8438980ab00a613bc683807d06c201ec0b88315043217f2055c11d0f4203d4007830f01561dcc665877d042503d69d885d3075e094416b40af8e2603d408d85df02ee02bc37184cb014f172405340af83ca05dc2ef809b0e26158c2ed84ff0c0e1a5466585bd019a02bc43c84f70995046e07a87130f42046c124800f049a17240668ccb04e70c943ed86890fb909363d08713001e05ec3fb822303f605c418a91770df63b0410283aa83f71c4c66581c703f60c9418194a884931c4c2ad85d3044608ce1b080cc815f0b8405742238bfa17ec0b880a682f71e843fb871302f6003c129830f1b7a332c8bb85c9062905ee389855b0ba6088c0bd80cc84471c4c26885fd02e2332a08dc7a101ea1c4c2b185db09fe046c683836100fa033403d8607062a) (ReplayFast.packedGroup 6 0x2b4c584870d29c5006e00a87f3004a005438e89c1003602c440089cd1396275c6158c59184221a40ce881b018a1d8c053823b1ce64f3468380ab086601ec8eb960702fe320c1d981651a120342053c801139a316440d87631396308406289d710d227040b080150dee1e5c3ed83191f85006e00a811d016220044e689cb18b23084062801b004a02c440089cb184203144ea8c951712005408e89c101ea176402181c300be32d405340f59002272c61080c5139a31640b0801502fa4c8a062c36d162102c63fb801481571c743cb849f0ee6440c1028bcd095a131a053c80113962e2461089cd18b22d0459b8b39135a39641fa926722a60fc492081510ca9029640189cd1396254c5c48cd9037d019601280f7069101160128377108e158c39a85db12aa014473284cf085645446138f211721008619a8fcb06de041c0104015802a000c1ca8045014e019407a8139014a312c0e040a58e0a2af458f8b150d4e15bc8f34065802a0e5405380a50fea0194282831b09361ac400180ab145e2c2c5b08ac9165a2cec062880081570e5440089cd18b231b440089cd12423164615831b161a2c0c58086a70f7a34ac4308581103e00c440d85070331029602280a520a603d2052c0150006029c05880450dfa01941ca8e1d01560294a3d40b1802a0e5440089cd1396316466c8c6d029102ae70e8801139a30ac62c82f910361d8c05840a7808a019400a8003072a20044e68c592aae206c3b180a718da03d2053c02506023a54052c70715a62b8c1d98335014d011600a8003072a029409c80451006272c5c481c126262c3435380aa808b005400180a50272069c03283950a0a200c4e58b8903824c4c02241a7802a0e543ff89cd13aa316464a955700be4c4c3ff89cd18b22c345838b031036050435381a683330b4c2d340b1804a0e5421d8433016244a4ac88b28816344a458040a580ca005400180b1027206dc02b8199002a0e54353880313962e24ae080a5149906de012822f0e522f6c8e7932519d104e63fa80148207502401240b1804a019400a80030e4e0c040818505027202c40ccd313161502c600a83950636200c02289cd13962e240588ff88273176c2b18847072a193c4988d1f0a2606643004103804a0194180801500060e543ff89cd13a6272c62c892117822e2466c9557020604e4ae0881f103615bc30f89eb1e0226fc2f683670e7e5222081c025002a0e543ff89cd18b2048c1988c6d020503160858335139a272c3de8953018a40a45c48549051e46ac4064045939a30ac0ce831b008a2c0a0bbcacb00662b020a4c66d160d00d631f94150069040e50986571601019600a800300c902ae5818aff014b15bc31540658106027c03286ff24a22c2a032d251161101164e58cd9161a2c041a984fc802b009400a8149008a2d9458883b313820cd45c68ae711522da4353860d16660dec5678edd16ae14140554045a8f6270400a804500ca029446f87ff03ca5332052c3b30e760cd440f86e513b901960128149002a011403288a9161a1a9c2d04045a0a600540a4804528ba040c624872901ea38740524045804a284c4e0801502921dcc4548e9503ba2b4c09b8aff13962e3415b804518421f9c3f48337067216943c88e4b08e5040e00a8a13161a077456989d316f21c1c5e0876b0ed250541e54065802a284c58081dd15a615a44e689cb19121c1c1338e7f185630841e283c72336392c98283cb043e215c28388b3047e057a00ac0250292040c00a8b6514762c4459989c1066a2e3457388a916d220043538335076627344e594a318b2241c4df8b8926460e442b58fcb02ca07e43424015820606dc5858b2d02ee2d8400a8b3b1d6a200471d86c90f161e34a518133156100560db80150cd216740328c0882ef06dc585833502062cb44e080150cd21cec0bb8c211712019467a8c830ab906de05180150cd216740f081b7181207966108b8919ea1b7c77e945c83c300544e081490ee630342e7859d0cd233d46718c830f061e441fb875b0eb2179c27584f10346003c9e282a7019a1b2c03d41b78ffe274c4e58bc118422f9ca9386a71b5628e466681b6802b5374a3d80150e0e07848298ad283c305240cdc801139a316440d8763039900560a4816128f627043ff89cd13963164610881b19ea28e43b187830336099c78080150eb5073661f8024833705240b0947b0ffe272c6108cf50f06273462c881b0ec6270451c87270336099c1d08f0083370094a3d814911520c043ff89cd18b2206c4ea8c95139630844e98bc100be4c4c58693051a56164a081c0250292073418385b32c1a040c40089cb171219bc01281cd0b6658340a48307020620044e58b891842078445489c1038233d451c913d28ba066c56541e19002273462c81372aae20044e58c2113a624dc989866915a62aec57f8b031e1e4c140248475190e129a0e6c025029207345b28b1116ae270419a9591171a2b3c1bd8ae6839b0524a3d89c1039a1bf40f08e1d08ba440c40089cb184228e4ac441e1804a51ec38283a70a2a303a0e6c9c102c205243ff89cb184220b43c1803b262651720ceccf3143504de09b8b1d0e222b820bac1f50bf9052e012807b0c360b0427185fd095e12f4aa94005804a1174002814b25fe0d42089c0250b66044c27984eb058a4e543bb905d0125)) (q (ReplayFast.packedGroup 6 0xf620ebc025001a048c24d85d903ca28ec5af8b3316ae125c4e689cb13aa30ac62c8b89131e206c6959201103e0a4c3b6824102f20eb40ed889b129610741d2801324760f6c0eb85670ada40d20f2c73502c20b640d2c025001a076c0e1800d03b606941d49089074a321420384cb03921d5c0f0c4f30eaa056c26b41c7804a1764594818d0fee34bc6e241c3856a230c96387750b7d069e01285d904be286c5958b29100611f44e58b2d18421fdc6768b24834b009400683ad258e157c00681db0eea13ac3ec84cb0f0618744cc41a18886326c123869f19023c14018846f042906661e08024831b2cb437f8b2a82eb3a2c015865682df16e4347416b804a1c7c86b81a71ebe06fa0adcbb70049052630e86068267108c56e412d8eb21d6c1d084eb09e2095ca08411392ae30ac1c788b681eb174c36640879d4a0b443198b248053051464d8c4718b230ac5b28b5f01aa2ccc34f82450062161ca7a8086803f15643cd87dc8037052401440158ad2188c400896106fd003600a87f31002273462c881b002a007c006801b0ec6069200dcdcf004a007c00d800d002a1c4c04a81dd0ec608ec7399505015e033440089cd1396241c6108b8913821a5c51d8b1116d204cc1d98769066a36c41c980d118b2454a068c1bd29c102be0b08c6506f1029e0128719045e218c713400d9b9e009400a801f155a1c4c0ee807b01f205fc006801b0ec608ec3fb89c1100227344e589d5120e30845c48cd9192a03449f184b90cde029c02f8603075a02bc0ad8c5903a903460b08378801b009400a801f00361c4c0ee8095155a01ec07c85f10b32115c40089cd18b2070411481b9001a411a059c567025902c6589871115ad02ae57387111645025638981dd0f2e127c8269103151a2a243fb8d970df5007e94480b10006007c00d80ab0912583c001801b003e02c405584890ffe272c39d89c1012902ae001873b002a010c4e08c09012b005436d8c21171227f404a8b02814f33645c48c21002a1b6c04a85e2803f00941ca801b014e12243ff89cd01a2005462c80f5016202cc3b18f5f103a10041d685c913962e2400f866f056602ac1ad861d02e9007e0128f5f0b920f740f380f30342044c00f827706bd044e7af816b001e1e5c248816f04aa0c5c3e486fa8167009400a80a7003612243ff89cd18b203d43cb84550eb60fdca218113016617f4aa180cd07ae0aac1ac835f01d20aca059c395138200543cb83f708aa006c05384890ffe273461580d10162067462c80f513ae21a44e58c210c3a177c671945b16222d7c59989c70166528c99193150cc60a0a089c02507ee1d64275875b022601ec1eb82ab01920d7a089c3f702d6516c0b740f5872a03c60b0817d10350346012801b014e12243ff89cb1712308400a8797072a1fdc07a85b30226583430e8ce30cdd029e0128015072a006c38f804301a21fdc053880113963084671861d02ba1d8c7af8f770b920eb42fe8285031a03c49b9415d8f2e1c7c22a87590eb60fdc8bb867f0dc2094c546800f06520bc42fa88790d1217f2068c0250f2e03447af877701f217c42cc92831bc610ac54686e081a300943fb87970eb21d6c1fb91770cfe1b8404982531b362a32055c80302ba272a04ac33507e249049358588803700543f98e55002a066404a801b01ae070c1598801139a034405581a59ce610cc3fb81c6815731640419323015503460128015012a070c40089cb171230840cc82b300a6006c06b85630e3a1fdc068866f1a0e07742778e8d19c601ec066816f0349070e00a801b0332035c04a871d0fee070c06881dda79a00920e1c0250036176c00a87f70332035c04a856301a2341c739904709fe01ec21982290386071e18d8801139a30ac62c857f1355070e06681c182de197a068c0831eee3c04068901c833339540cc41bf804a158c2ed830106ee01448a884cf0a321e020ccc025002a08ec0cc9288834f00942b1871d0bb60ddc0288955268214d4243816701d212ca0ccc01b0ac6005438e86db0e761fdc0218879065220044e689cb18b23084671861d0332037e06680de8333018c9e440df90f20ca43cb84550eb2059c275846100f50256012801b002a047404a8199034e47d40df80530566037c22c903b0f0106fe01281bf05ce0ba48ce41bf804a4e4c13d807a834f005400d80950332047404185630e3a2704062805301be082c22c81a70df21f720d3c025034e00942b1871d0b9a1eb408e82c4818b158c38e811d036e1f743c180c4836f009407b8ed927c500a601285630e3a17342d98279030258342c8812b044a0acc0148459057a4b0c2ef82e11df1069e17082df0579066601285cd04f23d7c06b4095804a005400d85630e3a17343d6811d138209a43fb81390292303433a81990f06069c9c9822b06521f7416e8f03012a024a0d3c0250ac61c742e687ad023a0604128867f02a6164416284b10551066604189c119ea43845888b4116d20cd4350856f05ca3a1a0b3c7a127ba003a0a4c0250ac61c742e682690b6600a413c81810bbe059c09582510f42081c19482dd038d04e601285630e3a17343d681390302024c9c98ed91e0621e209cc025023a09441108153040e0aac16240d190022734615819d139631649918c2116022c0c5848f0f2402184a062ce7f1e8e1392055c025161a) (q (ReplayFast.packedGroup 6 0x1ac405b80c482d30094393830103ba13fc68392c700f603cc0dc816d02d21e5c2da4169804a341c963872703ba06dc2da40b7824606bc1f380b71001039e012872706020b0412c81b71a0e0a546d0875100f605a407341b7804a1dcc46b82c118d102de0a28569001a0e1c4e689cb191230ac62c892118421ec440d881f1a56392c16980b6835f2b5c3838b2c818b0354003806502461ffc4e689cb18563084062819d03431ecc0cbcebf16490316012800706021ffc4e58b891842035403286b1024616743fb819715ae03145964197828a1ffc4e58c21139a248462c8c2b1912048c00683870ad21ec440d881f05a6392c69583e7016f320c3d4880f10ae141c280858524ca02dc0d740d5802a003400380298e4e0774014804d819a01ca00ac007001a0194091804d002a28ec0cb8b32802b0034003804d00ca048c00a8801139a272c6158c21033a1ecc1824015804a0354003830100ca005456b87070fee2cb200ac0d5001a001c0268dcf004a0c0400a87f701d72b743838b5081ab001c032800d009a048c3ff89cb1842021e0ba8304809b00940b0830100521dcc0e181db052a04b407483990ea100a601287271a0e4f34963807b02e203cc0dc85b4800f00a4091800d000e013424487ff139a326c6158c59010e03ac51d8b5f15ce2c8c06a8b331f3e34ac32b828d00e606842e48b651ebe1e5c26b40eb810e00a402684890ffe272c61089d31782273462c80070246003407582671cfe0a4c1d6876305a606dc3cb850f074a0f6c4fe87f702ea2c920dbc123038e326c62381b6838f05d459541b7824605d40b9cb2d1c96084a075c4890ffe273462c80eb0019021e0128029009a12243ff89cd18b2001c00680f72c1a00949c98293079a3c0c156814680ff00942d9960c809b001c0148123038e01fc0268a3b09ca0802026c49b009a032c6e7404d82464ad40f58087139a274c4e582c90b3a326c6358bc118422e240418c470e76013456f8b59018b091c725930523360f9c91e8373043e0ce437a404d84ce0b4c0918e4b078e0904458886f07ce2b842c4804d229a20b203fc0250052071c00385db01ee01fc01280f70052001c2b185db001a1c740db87ad03d24e4c3078f031f0e035c3ee87e3044a020c3d0868d0cf203140b9934d07b6073a0f4d60d004901fe012800d03d6273462c8595272618443078293079a0ab41d18be100fe0ea4a278d3d003a13d2043d2b5024607a432b87fd04ce021c5958b2d139a274c4e583c507d60f1c5e08c211161071e0128007001a20044e6854103b601cc2de80cd024b4b1c8ab40eb84ce0a4c1d6804183b60104039c0730049032e3b180d7010501d656b870d165501ce0ed80ca808303ac1d440078052048c006816100ea122400380411cfe05d43b18083024a2cca020c02900ea12240b0800d0ffa273462c804110360a4c3b180d8808300940148075008205840068d5f075a4674a2183a317c22714a278538800f00a403a8489000e1ff44e689d313aa326c6158c5918d6263c03981a703da1122039c12316be01cc5734007804a00340148075091203dc3fe89cd1396326c62c8c21038e50141c08433227e17ec003861d03b6338c7cf41c7804a17c42f9829300f6076c2a840758052048c006849b038e28ec5af84e515ce14fc5ab89cd13a627541678c9b185631644908c6b131e01cc0488075168213b4900865d0ade1abc2f68521018101ce5ab82cf14762ccc40d920104ce34ac12080fb10de252c03986bd041a0fe474541c782c200a40e3820b042e1c746e787630422020a10bc123256a07ac4e689cb1936308462386570609084e1e388b08417082c3fb8686841700340f589cd13963164610862700eb009407b91212802116414992c70bd23e1c03a8193118608d20e3c1610052069c0be8dce834f4ad416c818f801a070c0f0413382662b62048c02501ee17547ce85970be217cc227807b1f0e08940908550805300940148123012209a40e3818f14762d7c5918b330e16195a0c7c02504d2048c0d3818f0ad220046aa89cd004e1eca0d3c02504d2048c3fe89cb1842069c0ba802504d2081e1f389fd03fb1fdc59241c7804a02441348029024607f40e38a3b0403195c59941fd804a1cd42b185db00a2133c219816b04d2063461d9128838f0094134816b034f048c3fe89cd13a6272c64d8c591782308462387b316562cb4725920108950246012802906ee048c04881a716be2c8c385826702ea0eb48fb8b32834f024401481a7038e1a640c780151b9d071e0488029034e0584091800d1cfe027c0ba8763024b036409241a7804a0ddc99391f68123009401481230bb2024451d8b330622125a048c123034e071c0fd81e50fee28445138091166d07ee5088b4e83cb1bfc5088b50834f048c0d381758ad205d2014c029001a075c16c418f831e2caa0ebc025027a076c06680cb800e032c27582f68053048c0eb81e503f203545af8b23092e1c2c4e6957d04ce010c1e3802883f30b640f6c161001a070c0f0824f1002395c06c41c3804a076c0e141e18ffa272c610800d03b60f441d49089074a0f6c6428407105a132c0e4878303c107960128377001a47dc1d692c7053e149a092c24f0ffa273464d8c47139630844e98bc118b22cac5898b29024a2cb490092671c9a3d4c74f87bf0b1e) (ReplayFast.packedGroup 6 0x105a041c3ad0401004e73f8083000604b4041873b04be001c3ff89cd1396326c6108b8919b2311c0098145029a2d045678e63021615bc3188635014a498419b83390735053623e805c828b2cec0318b6480271ffc4e68c9b188e272c6108083001a04f4096876300262d941f38b97105a2d443c185b927264b5c20282828027003404187ff13aa263c64a89d3178204f43b1857b04be001c0ce8b5f159e1dbc3b6869f029a099c1d683c7048205e444a801303062d5a009c94b03be399c0a280130ce60fec16a414d8eda001c5678763001a084c03d817f01f209040e781c704f205344a5827d02c22d5c9cb81df0936004a0cec9d710d2272c61080830e7611f41f38b9729464c545a7880f0b7209448c34183829a00340a382b50126114c27486931bca10c2096c083024b003400381d7027a0a7c0ed821300f60e9407c85f11985021e04382a8821b09fc9c9829680bb3afc59c40578be617c410d818700f500ce118805d0cf9005696580e8800f003400a80b7000e000c01988470fe603cc09b805681e7176c2b1820f1a0e332c10980f303ce06e434e819323a1015e0038827001a00cc3fa803f138e1fcc0018015016e0e5409187ff139a274c4e58c2b178233640ce87b315ae2c94a428b2f165a091ca0a8baf0f7a1bbc19c84410b4618d47e84033800e000c1ca8827024604b440089cd185600cc0ce87b3021a2ca2019c0070fe600540328007000602dc0968801072a015c0928b3b145e00cc5a84125802a019405b8137025a04945138add166e060c58c4125800e0e540068003025a005405b880100ca015c353813713aa263c4e98bc1139a248462c881b0282207c3b583ad054e11340aa8cd515b2287c2d78124804b0a6c012420f841e0092157c2ef00490aaea02802485530cc4012402380460092153d19d00490a8e25a8024825f04bc01242a19152009214bc35700490a3e45a8024850b0c04012426384c60092141c419004909fe25c802480d701ac012427b8942009213cd587004906e60dc802484ef176401242739c060092134c269004909c6160802484c30d74012425794e6009212ace270049024e049802481d303a4012425184f200920a2c1450ea50936284802484933284012423b84760092122d23f0049045608a8024847f0d9401242339e060092118c551004908be3e28024845b3684012422ba1ae0092114d4e3004904f609e8024844b16340124223aa860092110d4eb0049086e7c3802484330af40124217a8020092034c0690049084e9638024841b47dc012420ba592009207cc0f9004903de07b802481e703cc012420186b200920f6c1450435073e1af8024838f0d6c01241b5879a00920d0c3cf0049062e1aa8024830f08c40124175845200920b6c22f004905a61108024827f0ddc012412d8fea001a092d4151c1a1e1c30540c581060b2201fc025108e03dcb0693e31e06163476c8bcb107a31d200ac3c9000f003400380b70246005401f8a3b01562b9c59187ff018a049432b8b33010e2d04302816916c9049601280c5007e0054003800d00fe04945b2871303ba328406a4125818a003400380b7002a00fc05587ff13962e244e98bc116462b9c51d82470c0a2d042e285cf024a2da4a0a863f1f6a11ac23785b702020dcc1b883e50d8d0496012813f03b6049408740c5800e02dc00a803f01561ffc4e68c59018a1c4c081c1dd1dc202ba062c025002a00fc5918007016e02ac3ff89cd15ce28ec0918b650c0a2d0406287b306622cca062c03f14762d9400a8b23001a001c05b80ab0ffe2b9c3028b41048e2d5c4ea898f13962e244e98bc1139a31640628d2b1cfe099c1d682d300b62da40a094150c7e134c7da8151101209ac2378463036a00041b5405b82c2076c46b812d028e16c43ab84ca807f009400a800d000e02dc091803f0dfa04dc0ee805b02d232843fb8801139a272c6158c21033a068406ac0c5019a39cc039818b0cbd016e00380b7002a00fc37e81dd01a900fe00680070246016c01f81030ffe272c61081690fee05d40cb4169804a1c4c9e680f7155a4b1c25c4103804a001c01f8713279a005405b80d59caa02ba01fc05b002a003400380b7007e035404380a281ab1ffc4e58b891842274c5e080d514362b5c5898b2d07ce392c9828247277a2eb43f383390bd503560918174810f00942e280f728020e7c22f9466807f009402d800702c21ffc4e58c21010e0cc4340803f0ccd021e091808680b7009400a800d000e02dc02d8713279a03148238e73015e08a403f80cd2a0a01cc32f8315030d0316012877319960f3c0b880f30372474202dc0a3001a005400380b70b3a1ffc4e689cb13ae31646108b8910d2016c334807f07ce320c4168783018a42c492783090a2a34ac18f80d516c24ef43b887a902f203ec93583f9000210d474540d5905e20b464187910bce06d415b40c58f8e043a02dc145000e02dc3ff89d710d2272c5c48c21139a3164615859d002a1ac40918161018a0f9c641882d0f0603548588df5249e0c2428a8d2b1b9e3d4c18f87a9101e016c21f40d58ee604b2062c025001a02dc07b9401280a194c2f88cca816f00941bb8102802b00940038123001a0c0403280150bb6158c06a8169016e2b9c5998b650e0e05d205bc025001a001c00a85db0ac605a406a80650602)))) (q (q (ReplayFast.packedGroup 6 0x1c4c015866901e20bb407e8f0f021a34ac70080b4821b001c55f83e71e6a4c7c62483730fd21e0c11e8d4481fb001c560804b07ce202a078c00715962cf41f3810b009620b41b982ff0b1100ae00387ff13aa325402f89cb1842273462c802b05da03c459b8ce30c7a18ec69580b481e31ffc4e58c2105da001c4ea8c950016017c4e68c59001a3d4c291814104d603c41e8802481e31c4c0b6823b17b61d8c0bf8617103902ee003800d0e2601a4053caad03ba0acc109807b01f2071a052c0070ffe275464a800b0002017c4e58cd9139a316461586b10e761fdc0788b4101761f440528b33103e39fc1e286d1101d02963fb8b41000e2b3c006811d014e2c8c1598ae7009239b408580790262029406782af021a1de410940bb801602ec00040f18016000400680f1093e1c4c1508797040a440c0db84dd0df503c600587ff0002001c4e58c21001a029c1598079001a1c4c3b980f104aa03e408640bb81720032053c0a70ec608ea05cc71305421dcc02081610421027e40f881b10b244a202dc5f309ce17ea000c0a300021ffc4eb886913aa32544e98bc1139a220c62c800b000e016c04f8a3b16ca2b3c5b486a71a565094018804b016a1e1c73b8f2f0a5211e42968748816b08dc0b28e7e8097001c0e983e5009602ec209409f8b3a1ffc4eb886913aa263c64a89cb1842273462c800b000e027c05c805f01fa0bb41f3810f05da373c0ef876b016903f6003805f01722d841f3930501fa043e4058d09009602ee1d680cf055d02e60038ac91ae22b2a04fc7ff139630844e68c591856002c3588569103e206c3d882d31a5644a4283809f101d016e4e68c591856001c0068005006b207c1d68e21055d00163b988d70542076c020805b07c616c4265850d0425000605180010ffe27544c78c95139630844e98bc1139a31640058007001a0184034800500a60acc03c8101017602e402f8034820316e4128816e80f301e40c3820a8173003400580690171018659983e7228d00163ff89d5192a002c003800d00c2001403482b301722b3c5738b571646120c0ef8049041204d406782608173001c3ff89d5192a017c4eb8869131e272c61089cd18b2040405c8ac907ce2b845b081df063e0bb405a40b9800e1ffc4ea8c9500be275c434898f139630844e98bc1139a316407e80b8820307fc5a940fda60a077c07e40b995963af455b406982da1ca40e6830d199603e410d403596ca2b3c5738b6916ae2c8c3e880348003028c005877305421ffc4eb886913aa32544e58b891842274c5e08c89000e00341c3805f01722cb45998abf15ae4c14159946f07ce01a49de8ce3247a0fb441694a3063e0adc30e82cb0fce0ce43c18101020e1694287821f04ba09ac2358473116600040a885b71626057c20d84fb0b82215c0ad814a8173002c3b982a10ffe272c6108007001a3a541598259045a031407883d1017103162dc8251018a095a078c1611d8600ea062c199030e05ba02bc0570b3102e624182090332073a026c5691c7d010602681b50081002e314800a813f044407d404fa4b21d22005c00b013d00ae5a98ced1679002e00586db0e76013c3fe89cb017200ac599806303f902e605c800b0ffa273462c800d0f2e1f1c02680f08173002c02787fd1396308439d8043017200ac10340b98016063c021404f801a002c3cb87c7000e013c159814d000e0acc006875925ae09ec11a809309d2082a03bc7970f8e4e4c2e681810a6a01da02cc00d000e1c7410882b30299013e009800b0fee1cec36d800704be010c40189cd1396275464d8c591842325402e86830272018c02f8b1524020f9c02c94a3009e231c3f38337067236a40f6862080270034092812c8017002c00980030189002e005809e80e700e40fb400b8e76004c0038145001601cc18d80b90ffa00ac4e689cb14362afc5958b2d15ae2c9499084be8173001c0098b3315ce2d7c51d8b65159e2d046528cfb23421a7c222843d01b6034c4e689d31396085464d8c6b1782336436090671aba2ff4120826a80e700340ed80b900e6067406640b98026001c0f589cd1936311c4ea898f139633644e98bc118d6316461581450016060c5998ae716be2d945678b571682475c67d8d2b0d3e1784a1b81291fd610f405c84988017051439d801303d627344e989cb19362f046108c4700160b2413382d300562ccc0b98b2a801700340ed800b021e06760da91568017004c00381eb139a326c62389d5131e31642ce814503062ccc5738b5f16ca2b3c5ab8f650d3e3eac0ef81291a56002c3398e8f0a4a03020c1c013034d05363ba823e825b0a7c0ed8213025a0ea20a2c013001a0b241338763075a223c5f0812da8860862071c29f03b6084c84483a907c60ab407140a5800e0ec459b863316ad0226147826300f60ab433d401385b2000c009402b8ad200341c387fd04ce3a2c4e683c7078a00ac6158c591242058c40d850700ce06f44a388b324ca107c0444013813e1cec009825f014a200c4e68c9b18563164623812d0ad2207c40d82d30f66058c8948d2b01a6141c40784c3066e48ea096cb33165611f459640a5801a004c12f800703b6075c0e187fd139a272c4eb8c9b185631645c48869188e07845998b5f16ca2b3c5ab92010d3e53d4695826703be05e40d583ad083a23ac1d2885307b6) (ReplayFast.packedGroup 6 0xcdc0f68be2802b04fc13485c50ac61cd44aa80510456133c08a84851ebe0f5400a814e806f002c00080ed024600dc671404d800202740208239008e012e6788a38807b00040108081005e0a2401e8623001a004407b82ab042e008c28b82130bd227ec10d403d80020084040802f013a00f4145804d0022012a026c00105160274071804b80120e3201ec001005e0e1401180110073011c0048f46804f18cc86c402180020a040008189013a020434f802f004203b401e80bd004e4e1408c4027800200f40c48035013a020401080bd0096009c334802f07c20ecc2ce804d007204ec380824b080601c43c781d30bcd00e6000856300721cd406684030eee0ca46f4404b800203b4017818907661a7c3068569103e0cf419d840321b2278c3c787910c72256c2058446807b0004005802101da00bc0c483e107660274040869f009604642b3808504de00f41c589dd0c7a18ec48489f1264634ac1c88cf504820bec135404b8002008407680270cd206241d9809d01021a7c017859d0b8a021430685cf009604ec380824b009a100c636878f13ba179c48281b11e29013600090d90311012e2b1873512aa0144267842b07aa34c42fd4021800200bc0258021023215bc319803c80430004005804b031200d40138269017a00bc1f083b3013a020434f85b904a23d7c042804d02761c04125802105ca18e431b826b0482014e0ec807080430004005809d01021c04017818907c21a7c671803d1d6627c42bb857511fa0082026c0010ac61cd409583290fba1e0c201404b804e09a405180438b6616e403940278002062401a809d0022009c0008280806b00040f94027800200bc1448027000202f48728188804f00040058189005e0a2452283e10766020434f827702761c042d580230232023465a847519c24c6c1ec89ef09b21fa43b780d1218d008e15182aa802732f4415400d800200bc11c80091c61002e0008264800f1e0c0d4400180161fcc025804d000e004c40089cd1856316401a804b0002009c0558007009a002c0098053004619a440089d5192a017c4eb886913962e2461089cd18b2010c36d800d0fee00941d680f11a562074176876b016603f2029c027002620044e68c590096000437e8102809b010c01380b10001012e02580131a0e00341098043004e001c012404b8026009c04c40438026009c00580010dfa001c053800c80270f2416c80270002139400580070fee004c03a8023100204cc4ea870d131e50fc1914013804e0004244800b000e014c006801300ee058402c402783360f2416c804b0016009c02187f70e76002c36d80071002272c0318c21032e2b0478480230099012e02582d880af3c3c2a7404b8016000437e800d008601040fc81610349009e013804b05b2002c3fb80568097009c16c800b0fee012a02bc00b0db6000439d80431002272c610806300ba1c2c58a404d8d0e2d5a025c00b008604e4343402780260b6200ed089074a32142fe400b801a007400380270006002c993802480170004003800b0dfa00ac99382ae804f00741ca80270ad2002c0038078804f003400e8003001601a4003816d00021bf403780611002073c4e681f518b20e945e587a50ab2206c3b18ef30fba0ca42da401d803a002c358800100ae04dc0d7804b0ad2026402688011aaa357c4e689cb004e0f1c6158c591842027a026c04d0001026600086fd000e003413887731a0e0a54049c21300f60acc139404b8002015c00e81370016024c0068001035e04dc0058801139a30ac62c881f10360eb43b182950096000437e8007001a033c0fa8587089a41ea049c00d00021bf4138877303b6070c0208d07052a235c0b0824500f60cac1d0815b1f0224a203cc8011aaa27340678c5919ee0aba037c00105b62cb2030c0010dfa00340da81a100dd015e00e800b054205b400086fd100227344e58c2b18b23084030881f075a073c20486d4809b23cc5b2404b8372073c09081870b69007600e800b00021bf4003800d00d204dc70e845d0a0a03ac40089d5192a017c015805709da31840bb402b81f2332c126401d8016000437e8007001a09540d080f9055d002e1e480010016063440089cd18b200741498023800e20044ea8c9500be273462c8c2b0002003439d80410f6644a440f881b009a141c35c8184803b20044e68c5905260074000824f0dfa05840d281e503f500760ab800080170f2416c8001049e4ad4051800d027a002c15a8023038a2f8410984590a1a4492005c5bb00021bf4006837d0016084c03d819314ea42241d2844f080e07240ad400b8b7611642af85970a62024a000c0010fe6001c0068001005600741ca800b100627344e989d513ae30ac62c8bc1192a21a402f83d1055e033c0fa8163074a2cb455f8b2f179650943e8804b0a3e08dc0ea401d80560034005806907a200340058001000e0acc03c8395055e086407c8175003a113432380c8803b0e541d183a50572032404c801c8057000c000c0b50056029400387ff13aa3254005800100be272c61089cd18b230ac35887d1013e2ccc73f91290ec6087204fc0bb013e2cba05dc11103a900ae01587ff139a02d4599800100161fdc32c8b40816b002c05d80008057000400580a50176002c3fb80070ffe275464a805f0db6275c43489cb19b22e2461089cd18b2)) (q (ReplayFast.packedGroup 6 0x1a9c0048119011a15e40cf80171dde135426d8337067202f409d82bb04ee17e41458703282900263fa800580020274017800d000a005400980ed003e00b408c86330012000400586690ad20a84145803102761c240f8847517d6337c4b2896907d60fa41a587b28063002c150873b0c6615a435887270ac6341c13881b700f61e0c0bf80e1250238cc1e289ef101e248428085ec805b000401780dd0002002c00f8005002603b42b48015001a00bc04e87730542235c145825b070a08b4123802d02761c2401887590f061d446c3882d03461f9c19c89f11c0a1582018c001013a0a2c09d8709048e03b424995050dae082401880bd0566012413688d311a208bc5c49338806319342e285b7022e123c9e8402d801a00543b982a1003e1c9c2b18d07052a09c40738092803f000400981b28013011c0048e328027000400a8005001a00bc04e80690516004c11c804700121a9c5de82890a0a04ec1018001001a00bc0028013008e00245de8289002a01a408081b5030e0862009c001002a0034034828b000a00bc04e87731d2a04ec3848013023218cc23a801f005a1e0c077402d800204643e39393025e0f6c166401f800200bc31987731d2a04ec144801f1dde1e0c76740138002027400a800d00d20a2c3b98e9502761c24002802f010e0964159822d018a0a2400f862306ea1e0c3f380128043084c1d2817103ea089403d4005800a028a00fc16100750016000800d005e005400280dc802b00040c48035000200bc0c483e10766003404e877305420a2c0428397048e1adc6c3400d8002002c017809d01021a7c00a8119006215bc319803301da003439d801f05161c0c7b284e11a92016401089f113de337462c8921103634ac8c785ed0482019c1358947035a137c23d85ac8043000475f8118803f002c00080330102005408c802f006218cc076800d002202746c1813b0ac600841c3869f0e6a007c07092811c660eb41e283c713e227bc3b1876d037a0e2c49093df1166463c0aa80c3074a057c0d18406803f00040408015023200bc0188633006603b4006873b0ade00841c3809d0d3e1e0c3c78791003e02f41ef8287005a087c1138f4f1166251c36e83631a9227bc26f89fd0f9a1dbc01c401f8002005408c802f006218cc04e8081006603b46c1813b0e6a00340088021027e047c4aa80510456176c1c2809b057e10ac7af8fb319c6031c00f80e913ee074418c822110d20412019c001002a046401780310c66008404e8081001a00040178081006e0a2c1c68001010200dc0198119005e18cc2b78783009600f49c981b5055a0ea41d1815507b617bc95c89fc8097049c0f4403380020204017828b09c20464144863307b200ca01bc001023200bc09e803704d24e4c05e803d250227c447e8e05136e04ec0c0816919a60e1411e8428807b000402581190ade1e3c3c8881b103e0f1c01e404b8002046431989e313ba337461091cb0302022a01ec001001602f408c824107be09aa01bc00100160464319856f05120e7466f83d900660fa43c888311c8233844fa83c501824f6a019c56f19be18cc1ce80331b9a25944c289ef1dde50dc23491728067002c3b7880901f611dc4c140318002005408c8021013a020401780310066002401b828b09c2003431e863b009609aa01bc001013a00bc00a8031004200cc11c8047001204640768567006e02f41ef8cdf009600f4135404b800203b42b38cdf008e08e4040869f127e0a4c4f189e512b626a40278de6807b0fa402540378002027401080310066011c00a8119010203b4017800923a604ec39a8239006e158c09f811f12aa01442ed82bf037e0e14379809b0ba615142158d310fba27dc06382d7063221a40e881690106105201bc001023203b42b3869f017d00ce0008041002100c60008021005e0134000802f0042005408c8031017a262414440318002020403f80f701220a24019813b03b6170a00ac00100160274040869f005e005405e803d00620a2c3818f6509c200dc07685691a9201641f3824700a6054407d826b0fde041c70f4059a3361e3c4f889ef1c0a248436986ea8073002c1f585690bca09ac4f189dd0482256c48c80db0b0a17b483180a8806f0004040802f013a00c4145803700420e343c180090f8e0162018c001007a00dc00a8021013a00bc0188385007204f402c40318002002c05e80810d3e00bc0768569070a00c431c863700a601743c88f47105a1dbc3b689f10d1605e202ec00b00a615a412e826b0482018440d4053878e014a018c56919c64d2c4f889ef0ede256c4718c5900620cdc6958555225101662dc939304a216447af807b0a164b2c044403d8002016401bc001002a02f414481df005e280c0008021070a00dc0718010806f000401c802e802b0004010809d010200bc01e801505161c0c7b284e1006e03b402e838d0f0600243c7800b0ad21a7c6a4805f0c72097413581511a56018634589e280bf338c2c189ee80bb000401e8059804200bc026c385009900de000828b010200bc04e80f705564f8c30781b50466086c1c69443028e002200ac00b000200f40918021013a00bc12f826901da0e1402680370c7218dc02c80150f6608e44f78a3880b3000407680810d3e04ec05087010496097413588c51a96002c3b782411a560f1c4f1860d1322) (q (ReplayFast.packedGroup 6 0x278c4ee88e3120a1ba2004c0110006002400540118002002c001871303ba003c066800501da003408c85671a0e01ec00880bd0216004c0238007103a4c8c1d6818902e2008437185b5289e01aa009c00f0016000c3b982a101ad0046000800b00061c4c0ee8d0700f6003c2b1802f0bb600a414286070312187498d876301ae011a007c0030fe6000400180050022011c009881a8017000c3f980010016003c00280ed005e0e1400681191d7e1d0c4f7810b0f65003e0008081000a0e540178015002e02f40068119070a0064050801b000204ec08c8669072a00bc020801d001e0a2a00cc0010016003408c8017017a042c1ca8385005e001400180ed0ace0f7c00a80810e3a008c0138189008208e420792df06720cdc003801f0032153c13a89f103de10948c4400780020e1401789e313ba23f466e8c2106e616a400386f2804f277cb0e4023800200542b180030e3a1d8c02380cb08aa059c43c85df0652037a00fc00b240234ac3b880fa802f000400a8395005e020400280ed00061b6c00681190ace005c1c2801f0e761e5c020801d03120a2c01182990eb61d8c82b931b268606c431d82fb0d55008e0008189076602145218391063a242448386a513de320a00fc001070a00bc00dc047003500760008395023200bc00186db0e7601040c48085076600743b1905726464c6c9a181b113ba18ec355890505f60e4200ec04100061e5c38f815d062603d200bc001000a003408c8395002a00bc001816b01960e1400b801b8002002c207823901da159c04082931e8e4d2c4f1878d0f1618f4345825c8033000401780570de5005e000800302d6176c2b18395005e010406b81891ebe052498d40158002000c002839500220a4c009c9dd1842279c4c787f700020a240178119011a388c056400f8002002c00280ed0092023c3878567031202141f8961d25be23ec47f8557193630ac49b8949051a3c5a002c0030fe6000400280030e26077400981010232003c2b7802b005e18cc75f89f119ba11949f180bc801f0014001871303ba004c9c98aad00f600ac1ca800f032209fa009c0030fe60004144800500061c4c0ee811d005e004c5cb89ef1b9a1d8c11d80ae8027000c0028aad0e26077403d802b0be2166422b800f038206440dc400f8006001408e800981720252002c0050fe6000a002c001070a00240178005017a003403e40098002004c004802f000a02f404080030082010c11c83850232042c00d813b00aa003c14582b300921c3c11488a311f624d44b289ef02620dcc9de8da708e23c3c04b8243088d003e0008003003616cc37187a10082011c007801502d219fca6091770a8617ea00ac001070a00bc00a81210039003e001871f0b660ebc007832704a6046c1488dbd031610ac2cc4015875a084c40b861d00b60b5a009c001005e001405e80030512262407240098002001405e8189001a046488c8a3c800b000c3f98001005e001403f800d02323afc4f78c590526002400280030f2e012a006c7f700050026000800500fe00bc00181890fee009c08c400580020584002802f00061fdc0be808d269500161348001027e00bc001827702c200141068023070a0eb404688170ec603640234005800206241d98e39000200bc0c483e10512000c65a80e48007000404e8005072a000c11c8047001204642b780150026005c05e800d00320624012849d1a0e084a00cc00b000203b42b786a7076620740f189e313ca27744f480db01a6256c66e88e313521aa40848bfd06761e241a28447053a136c3a6400d8002005c0098015001200140068847013a000c11c86a7008e0e54394816d003e02140e681dd17b61df4111821b0c2a0654122883f077d005e000801301da00540028395001204642b7800d108e027400182390d4e011c00b828b0bfe0624079813b08ea1c249be88cd0032044c4d0833713ba058c8ad846d103a0f143214017816e0052009c001001a0054282813b000a0e5400481190ade027400182390d4e004c05e810b081a1204145806903110056000800b000a0e5400481190ade003404e800304721a9c0238081002a03b41528017008a02f4085801f0672206c4f1895b11fa3374345857f1bda35745fe880d087a03fa00fc001121a03b200bc00100160e54076856f013a08e4353804705161c0c123881b13c6264447e8e0511c63e5ca128bed0dde0ce419b843d097611041f28372802b00040058081000a0e5400481190ade0034334809d000608e43538047002602f408584810312005409d870108ea072c6bd833900320cdc4b2898d13ba24cc4418da9104606ec1e283c7028500560068005108e158c2e6801502a64e4c1098bfb184e26bc34d83fd29b6475200ac005001a211c2b185cd04a2470a009c001000a0e5400481190ade003404e800304721a9c023803f04de06244ee9322801b00040028003008e08e41ca809d051200343588009023202342b78dcd12ca2614777813b00260194076881b0f9a438c2f089e309b6256c2818de680270004046815905110036000800b000a0e54144809d000608e435380470102206c4f189e513ce256c4d4898f03760034076856900da002408c867121c61a2c4a6400d801600040028003008e0e5404e82390512206c4f289a90376279c4c789dd1232278c7028cdd0102) (ReplayFast.packedGroup 2 0x30fe6000400580030e260014076802f001a04642b380070c664fea003c001000a03b400681190ace003c00580030e260774066801104920024023801301aa1b8c05e817b021600940038d8a80270004004804704720e1400280ed001a04642b3802f031202141d993232686))))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458782 : (runProg 6 (evenMask 217) (s2458782,get4 s2458782 0) p2458782).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H3_R1_H1_R1_H2_R1_H2_R1.H2 := by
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
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z293 := (m.upC 6 0 [2, 22] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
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
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z605 := (m.lowC 12 0 [13, 8, 4, 28, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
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
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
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
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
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
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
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
  have Z1165 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1857 := (m.upC 36 0 [37, 32, 44] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2202 := (m.upC 42 1 [43, 46, 58] (by decide))
  have Z2204 := (m.upC 42 1 [43, 34, 58] (by decide))
  have Z2215 := (m.upC 42 1 [46, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2541 := (m.sepC 49 (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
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
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2604 := (m.upC 50 0 [51, 34, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2637 := (m.upC 50 1 [54, 58, 34] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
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
  have Z2675 := (m.upC 51 1 [50, 49, 59] (by decide))
  have Z2676 := (m.upC 51 1 [50, 49, 35] (by decide))
  have Z2677 := (m.upC 51 1 [50, 49, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2701 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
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
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3028 := (m.upC 58 1 [59, 56, 42] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3039 := (m.upC 58 1 [56, 50, 42] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3254 := (m.upC 62 1 [58, 54, 46] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3403 := (m.bitC 8 1 (by decide))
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
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3530 := (m.bitC 21 2 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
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
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3692 := (m.bitC 39 3 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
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
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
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
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h27 h28 h32 h44 h46 h58 h59 h61 h62 h64 h91 h120 h122 h123 h125
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u28 := negOk (f:=f) (i:=28) (fun eq => h28 ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mp eq))
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := negOk (f:=f) (i:=91) (fun eq => h91 ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u126 := (R u62 Z3158 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458782 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u65 Z821 65),Z3900,(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1582 u91 91) u96 96),(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u7 Z287 7),Z3382,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z990,Z3980,Z990,Z990⟩,Z1769,Z2470⟩,⟨⟨Z474,Z3578,Z474,Z474⟩,⟨(R u7 Z1130 7),Z4079,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1915 6),Z2650⟩,⟨⟨(R u6 Z638 6),Z3757,(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1423 u91 91) u96 96),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z2804 u126 126)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),(R (R u62 (R (R Z3182 u46 46) u61 61) 62) u64 64),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z873,Z3920,Z873,Z873⟩,(R u1 Z1649 1),Z2384⟩,⟨⟨Z315,Z3432,Z315,Z315⟩,⟨(R Z1025 u5 5),Z4000,(R Z1025 u5 5),(R Z1025 u5 5)⟩,Z1806,(R u57 Z2493 57)⟩,⟨⟨(R Z526 u91 91),Z3629,(R Z526 u91 91),(R Z526 u91 91)⟩,⟨(R Z1186 u56 56),Z4110,(R Z1186 u56 56),(R Z1186 u56 56)⟩,(R u7 Z1962 7),Z2681⟩,⟨⟨Z682,Z3791,Z682,Z682⟩,Z1468,Z2185,(R u120 Z2838 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3257,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z902,Z3940,Z902,Z902⟩,Z1705,Z2406⟩,⟨⟨(R u1 Z383 1),Z3488,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R u6 Z1060 6),Z4022,(R u6 Z1060 6),(R u6 Z1060 6)⟩,Z1841,(R Z2563 u58 58)⟩,⟨⟨Z567,Z3665,Z567,Z567⟩,⟨Z1275,Z4131,Z1275,Z1275⟩,(R u71 Z2000 71),Z2704⟩,⟨⟨(R u71 Z721 71),Z3837,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u32 Z1493 32),Z2254,(R u120 Z2892 120)⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3331,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z952,Z3960,Z952,Z952⟩,Z1741,Z2430⟩,⟨⟨Z442,Z3524,Z442,Z442⟩,⟨(R u70 Z1097 70),Z4042,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1876 u5 5),Z2604⟩,⟨⟨(R Z602 u5 5),Z3715,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R Z1321 u122 122),Z4153,(R Z1321 u122 122),(R Z1321 u122 122)⟩,(R u120 Z2051 120),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z761,Z3875,Z761,Z761⟩,(R u32 Z1538 32),Z2270,(R u120 Z2910 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u123 Z3084 123),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3904,Z845,Z845⟩,(R u32 Z1589 32),Z2359⟩,⟨⟨(R u7 Z296 7),Z3388,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z994,Z3984,Z994,Z994⟩,Z1777,Z2475⟩,⟨⟨Z481,Z3593,Z481,Z481⟩,⟨(R u71 Z1146 71),Z4083,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1935 70),Z2657⟩,⟨⟨(R u6 Z650 6),Z3762,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1430,Z2154,Z2819⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3231,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z880,Z3924,Z880,Z880⟩,Z1661,Z2388⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3437,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z1035,Z4004,Z1035,Z1035⟩,(R Z1824 u44 44),(R u57 Z2502 57)⟩,⟨⟨Z538,Z3641,Z538,Z538⟩,⟨(R u120 Z1202 120),Z4115,(R u120 Z1202 120),(R u120 Z1202 120)⟩,(R u7 Z1971 7),(R u120 Z2686 120)⟩,⟨⟨(R u7 Z694 7),Z3806,(R u7 Z694 7),(R u7 Z694 7)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2194 u44 44) u59 59),Z2843⟩⟩,⟨⟨⟨Z161,(R u120 Z3307 120),Z161,Z161⟩,⟨(R u27 Z913 27),Z3944,(R u27 Z913 27),(R u27 Z913 27)⟩,Z1716,Z2411⟩,⟨⟨(R u65 Z399 65),Z3498,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u6 Z1069 6),Z4026,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1848,Z2579⟩,⟨⟨Z574,Z3689,Z574,Z574⟩,⟨(R (R Z1292 u28 28) u58 58),Z4135,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2005,(R Z2721 u61 61)⟩,⟨⟨(R u71 Z729 71),Z3854,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u62 Z1499 62),Z2258,(R u120 Z2898 120)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3339,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z972 u28 28),Z3964,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1745,Z2435⟩,⟨⟨Z450,Z3547,Z450,Z450⟩,⟨(R u70 Z1103 70),Z4049,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1884,Z2613⟩,⟨⟨Z609,Z3721,Z609,Z609⟩,⟨(R u27 Z1339 27),Z4161,(R u27 Z1339 27),(R u27 Z1339 27)⟩,(R u57 Z2070 57),(R u62 Z2761 62)⟩,⟨⟨(R Z786 u96 96),Z3879,(R Z786 u96 96),(R Z786 u96 96)⟩,(R u32 Z1543 32),Z2276,(R u57 Z2928 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R u123 Z3088 123),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z854,Z3908,Z854,Z854⟩,(R (R u32 (R Z1609 u28 28) 32) u64 64),Z2368⟩,⟨⟨(R u71 Z303 71),Z3412,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1000,Z3992,Z1000,Z1000⟩,Z1794,Z2480⟩,⟨⟨Z496,Z3615,Z496,Z496⟩,⟨(R u71 Z1153 71),Z4089,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1944 70),Z2667⟩,⟨⟨(R u70 Z667 70),Z3778,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1450 u61 61),(R (R Z2164 u105 105) u122 122),Z2824⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z3236 u59 59) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z889,Z3928,Z889,Z889⟩,(R (R Z1687 u105 105) u113 113),Z2393⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3445,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1043,Z4010,Z1043,Z1043⟩,Z1829,Z2541⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3651,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,⟨(R u57 Z1225 57),Z4120,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u7 Z1977 7),(R u120 Z2690 120)⟩,⟨⟨(R u7 Z701 7),Z3818,(R u7 Z701 7),(R u7 Z701 7)⟩,(R u32 Z1483 32),(R u123 Z2204 123),Z2847⟩⟩,⟨⟨⟨Z187,Z3319,Z187,Z187⟩,⟨Z928,Z3948,Z928,Z928⟩,Z1722,Z2415⟩,⟨⟨Z424,Z3508,Z424,Z424⟩,⟨(R u6 Z1076 6),Z4032,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1852,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨Z578,Z3696,Z578,Z578⟩,⟨Z1306,Z4141,Z1306,Z1306⟩,(R Z2034 u56 56),Z2729⟩,⟨⟨Z739,Z3861,Z739,Z739⟩,(R Z1528 u96 96),Z2262,(R u120 Z2902 120)⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3353,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z977 u28 28),Z3968,(R Z977 u28 28),(R Z977 u28 28)⟩,Z1751,(R (R Z2460 u44 44) u64 64)⟩,⟨⟨Z457,Z3566,Z457,Z457⟩,⟨(R u7 Z1116 7),Z4054,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1892,(R Z2619 u59 59)⟩,⟨⟨Z616,Z3735,Z616,Z616⟩,(R (R (R u27 Z1346 27) u28 28) u59 59),(R u57 Z2078 57),(R Z2776 u56 56)⟩,⟨⟨Z792,Z3883,Z792,Z792⟩,(R u27 Z1547 27),(R (R Z2301 u46 46) u61 61),(R u123 (R u121 Z3028 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z3104 u122 122),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z863,Z3916,Z863,Z863⟩,(R (R u32 (R Z1613 u28 28) 32) u64 64),(R Z2380 u126 126)⟩,⟨⟨(R u71 Z311 71),Z3422,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1004,Z3996,Z1004,Z1004⟩,Z1798,Z2485⟩,⟨⟨Z513,Z3620,Z513,Z513⟩,⟨Z1163,Z4105,Z1163,Z1163⟩,(R u70 Z1950 70),Z2677⟩,⟨⟨(R u70 Z674 70),Z3784,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1454 u61 61),(R (R Z2168 u105 105) u122 122),(R u120 Z2834 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3247,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3934,Z896,Z896⟩,Z1698,Z2398⟩,⟨⟨(R u1 Z376 1),Z3469,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1053 u69 69),Z4016,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1837,Z2553⟩,⟨⟨Z556,Z3658,Z556,Z556⟩,⟨(R u57 (R u27 Z1232 27) 57),Z4125,(R u57 (R u27 Z1232 27) 57),(R u57 (R u27 Z1232 27) 57)⟩,(R u71 Z1993 71),Z2697⟩,⟨⟨Z709,Z3824,Z709,Z709⟩,(R u62 Z1488 62),Z2250,(R u120 Z2888 120)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3324,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z948 u91 91),Z3956,(R Z948 u91 91),(R Z948 u91 91)⟩,Z1730,Z2420⟩,⟨⟨Z433,Z3515,Z433,Z433⟩,⟨(R u70 Z1089 70),Z4038,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1866,(R Z2593 u122 122)⟩,⟨⟨Z590,Z3708,Z590,Z590⟩,⟨(R (R Z1317 u89 89) u122 122),Z4147,(R (R Z1317 u89 89) u122 122),(R (R Z1317 u89 89) u122 122)⟩,(R u120 Z2043 120),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u32 Z751 32),Z3866,(R u32 Z751 32),(R u32 Z751 32)⟩,(R (R Z1533 u96 96) u126 126),Z2266,(R u120 Z2906 120)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3375,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z983,Z3974,Z983,Z983⟩,Z1758,Z2464⟩,⟨⟨Z466,Z3572,Z466,Z466⟩,⟨(R u7 Z1124 7),Z4058,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R Z1902 u69 69),(R u123 Z2637 123)⟩,⟨⟨Z625,Z3752,Z625,Z625⟩,Z1416,Z2086,Z2785⟩,⟨⟨(R u1 Z804 1),Z3895,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u27 Z1553 27),Z2317,(R u123 (R Z3050 u91 91) 123)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),(R (R (R (R Z3076 u28 28) u44 44) u58 58) u59 59),(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z824 65),Z3901,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1583 u91 91) u96 96),(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u7 Z293 7),Z3384,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z991,Z3981,Z991,Z991⟩,Z1773,Z2472⟩,⟨⟨(R u27 Z477 27),Z3579,(R u27 Z477 27),(R u27 Z477 27)⟩,⟨(R u71 Z1139 71),Z4080,(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R u6 Z1918 6),Z2651⟩,⟨⟨(R u6 Z641 6),Z3758,(R u6 Z641 6),(R u6 Z641 6)⟩,(R (R Z1424 u91 91) u96 96),(R (R Z2141 u44 44) u58 58),Z2806⟩⟩,⟨⟨⟨Z35,(R u62 (R (R (R Z3183 u46 46) u58 58) u61 61) 62),Z35,Z35⟩,⟨Z875,Z3921,Z875,Z875⟩,(R u1 Z1650 1),Z2385⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3433,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1027 u5 5),Z4001,(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1820 u44 44),(R u57 Z2496 57)⟩,⟨⟨Z527,Z3632,Z527,Z527⟩,⟨Z1190,Z4112,Z1190,Z1190⟩,(R u7 Z1965 7),Z2683⟩,⟨⟨Z686,Z3792,Z686,Z686⟩,(R (R Z1476 u89 89) u125 125),Z2188,(R u120 Z2839 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),(R Z3261 u125 125),(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R u27 Z903 27),Z3941,(R u27 Z903 27),(R u27 Z903 27)⟩,Z1707,Z2408⟩,⟨⟨(R u1 Z385 1),Z3489,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u6 Z1063 6),Z4023,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1842,(R Z2565 u58 58)⟩,⟨⟨Z568,Z3666,Z568,Z568⟩,⟨Z1277,Z4132,Z1277,Z1277⟩,(R u71 Z2002 71),Z2706⟩,⟨⟨(R u71 Z723 71),Z3839,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u62 (R u32 Z1494 32) 62),Z2255,(R u120 Z2893 120)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3333,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z954,Z3961,Z954,Z954⟩,Z1742,Z2432⟩,⟨⟨Z443,Z3530,Z443,Z443⟩,⟨(R u70 Z1099 70),Z4043,(R u70 Z1099 70),(R u70 Z1099 70)⟩,Z1880,Z2606⟩,⟨⟨(R Z604 u5 5),Z3716,(R Z604 u5 5),(R Z604 u5 5)⟩,⟨(R u27 Z1333 27),Z4155,(R u27 Z1333 27),(R u27 Z1333 27)⟩,(R u120 Z2054 120),Z2753⟩,⟨⟨Z769,Z3876,Z769,Z769⟩,(R u32 (R u27 Z1539 27) 32),Z2273,(R u120 Z2911 120)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),(R u123 Z3085 123),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3905,Z847,Z847⟩,(R u32 Z1590 32),Z2360⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3390,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z995,Z3987,Z995,Z995⟩,Z1778,Z2476⟩,⟨⟨(R u27 Z484 27),Z3596,(R u27 Z484 27),(R u27 Z484 27)⟩,⟨(R u71 Z1148 71),Z4084,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1938 70),Z2661⟩,⟨⟨(R Z656 u46 46),Z3763,(R Z656 u46 46),(R Z656 u46 46)⟩,Z1434,Z2156,Z2820⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R (R (R Z3232 u59 59) u61 61) u64 64),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z882,Z3925,Z882,Z882⟩,(R u65 Z1670 65),Z2389⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3439,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z1037,Z4005,Z1037,Z1037⟩,(R Z1825 u44 44),(R u57 Z2503 57)⟩,⟨⟨(R Z548 u28 28),Z3642,(R Z548 u28 28),(R Z548 u28 28)⟩,⟨(R Z1210 u96 96),Z4116,(R Z1210 u96 96),(R Z1210 u96 96)⟩,(R u7 Z1973 7),Z2687⟩,⟨⟨(R u7 Z695 7),Z3810,(R u7 Z695 7),(R u7 Z695 7)⟩,(R (R Z1480 u89 89) u125 125),(R (R Z2195 u44 44) u59 59),Z2844⟩⟩,⟨⟨⟨Z162,(R (R Z3313 u96 96) u126 126),Z162,Z162⟩,⟨(R u27 Z916 27),Z3945,(R u27 Z916 27),(R u27 Z916 27)⟩,Z1718,Z2412⟩,⟨⟨(R u65 Z405 65),Z3500,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u6 Z1071 6),Z4027,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1849,Z2580⟩,⟨⟨Z575,Z3690,Z575,Z575⟩,⟨(R (R Z1293 u28 28) u58 58),Z4137,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2011,(R Z2722 u61 61)⟩,⟨⟨(R u71 Z730 71),Z3858,(R u71 Z730 71),(R u71 Z730 71)⟩,(R u62 Z1500 62),Z2259,(R u120 Z2899 120)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3341,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z973 u28 28),Z3965,(R Z973 u28 28),(R Z973 u28 28)⟩,Z1746,(R (R (R Z2456 u44 44) u46 46) u64 64)⟩,⟨⟨Z451,Z3550,Z451,Z451⟩,⟨Z1105,Z4051,Z1105,Z1105⟩,Z1886,(R Z2615 u59 59)⟩,⟨⟨Z610,Z3722,Z610,Z610⟩,⟨(R (R u27 Z1343 27) u28 28),Z4166,(R (R u27 Z1343 27) u28 28),(R (R u27 Z1343 27) u28 28)⟩,(R u57 Z2072 57),(R u62 Z2762 62)⟩,⟨⟨(R Z789 u96 96),Z3880,(R Z789 u96 96),(R Z789 u96 96)⟩,(R u32 Z1544 32),Z2289,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3095,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z856,Z3911,Z856,Z856⟩,(R (R u32 (R Z1610 u28 28) 32) u64 64),(R Z2376 u126 126)⟩,⟨⟨(R u71 Z308 71),Z3413,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1001,Z3993,Z1001,Z1001⟩,Z1795,Z2482⟩,⟨⟨Z501,Z3616,Z501,Z501⟩,⟨(R u71 Z1155 71),Z4102,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1946 70),(R u120 Z2674 120)⟩,⟨⟨(R u70 Z668 70),Z3780,(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1451 u61 61),(R Z2165 u105 105),(R Z2829 u56 56)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z3237 u59 59) u61 61),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z892,Z3929,Z892,Z892⟩,Z1693,Z2394⟩,⟨⟨Z368,Z3446,Z368,Z368⟩,⟨Z1045,Z4013,Z1045,Z1045⟩,Z1832,Z2545⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3652,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,⟨(R u57 Z1226 57),Z4122,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u7 Z1978 7),(R u120 Z2691 120)⟩,⟨⟨(R u7 Z703 7),Z3820,(R u7 Z703 7),(R u7 Z703 7)⟩,(R u62 (R u32 Z1485 32) 62),(R u123 Z2215 123),Z2858⟩⟩,⟨⟨⟨Z188,Z3320,Z188,Z188⟩,⟨Z931,Z3951,Z931,Z931⟩,Z1724,Z2416⟩,⟨⟨Z425,Z3509,Z425,Z425⟩,⟨(R u6 Z1077 6),Z4034,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1857,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨Z579,Z3699,Z579,Z579⟩,⟨Z1307,Z4142,Z1307,Z1307⟩,(R Z2035 u56 56),Z2730⟩,⟨⟨(R u32 Z745 32),Z3862,(R u32 Z745 32),(R u32 Z745 32)⟩,(R (R Z1529 u96 96) u126 126),Z2263,(R u120 Z2903 120)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3355,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z978,Z3969,Z978,Z978⟩,Z1752,(R (R (R Z2461 u44 44) u46 46) u64 64)⟩,⟨⟨Z459,Z3568,Z459,Z459⟩,⟨(R u7 Z1118 7),Z4055,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1895,(R Z2620 u59 59)⟩,⟨⟨Z618,Z3737,Z618,Z618⟩,(R (R (R u27 Z1347 27) u28 28) u59 59),(R u57 Z2080 57),(R u120 Z2780 120)⟩,⟨⟨(R u1 Z795 1),Z3884,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1549,Z2304,(R u123 (R u121 Z3036 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R u62 (R (R (R Z3179 u46 46) u58 58) u61 61) 62) u64 64),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z866,Z3917,Z866,Z866⟩,Z1640,(R Z2381 u126 126)⟩,⟨⟨(R u71 Z312 71),Z3424,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1008,Z3997,Z1008,Z1008⟩,Z1799,Z2486⟩,⟨⟨(R Z521 u91 91),Z3623,(R Z521 u91 91),(R Z521 u91 91)⟩,⟨(R u32 Z1165 32),Z4106,(R u32 Z1165 32),(R u32 Z1165 32)⟩,(R u70 Z1951 70),(R u120 Z2678 120)⟩,⟨⟨(R u70 Z676 70),Z3786,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2169 u122 122),(R u120 Z2835 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R u123 Z3254 123),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3937,Z897,Z897⟩,Z1699,Z2399⟩,⟨⟨(R u1 Z377 1),Z3470,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R Z1054 u69 69),Z4018,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1838,Z2554⟩,⟨⟨Z560,Z3660,Z560,Z560⟩,⟨(R u57 Z1234 57),Z4126,(R u57 Z1234 57),(R u57 Z1234 57)⟩,(R u71 Z1994 71),Z2700⟩,⟨⟨(R u71 Z714 71),Z3830,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u62 Z1490 62),Z2251,(R u120 Z2889 120)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3325,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z949 u91 91),Z3957,(R Z949 u91 91),(R Z949 u91 91)⟩,Z1731,Z2421⟩,⟨⟨Z434,Z3517,Z434,Z434⟩,⟨(R u70 Z1091 70),Z4039,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1869,Z2594⟩,⟨⟨Z596,Z3710,Z596,Z596⟩,⟨(R (R Z1318 u89 89) u122 122),Z4148,(R (R Z1318 u89 89) u122 122),(R (R Z1318 u89 89) u122 122)⟩,(R u120 Z2045 120),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z752,Z3868,Z752,Z752⟩,Z1534,Z2267,(R u120 Z2907 120)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3376,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z986,Z3977,Z986,Z986⟩,Z1760,Z2466⟩,⟨⟨Z468,Z3574,Z468,Z468⟩,⟨(R u7 Z1126 7),Z4060,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1905,(R Z2643 u113 113)⟩,⟨⟨(R Z627 u69 69),Z3753,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1417,Z2117,Z2786⟩,⟨⟨(R u1 Z806 1),Z3896,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1575,(R (R Z2323 u105 105) u125 125),Z3052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),(R (R (R (R Z3078 u28 28) u44 44) u58 58) u64 64),(R u1 Z11 1),(R u1 Z11 1)⟩,⟨(R u65 Z830 65),Z3902,(R u65 Z830 65),(R u65 Z830 65)⟩,(R Z1584 u96 96),Z2356⟩,⟨⟨(R u7 Z294 7),Z3385,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z992,Z3982,Z992,Z992⟩,Z1774,Z2473⟩,⟨⟨Z478,Z3589,Z478,Z478⟩,⟨(R u71 Z1142 71),Z4081,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u6 Z1921 6),Z2655⟩,⟨⟨(R u6 Z644 6),Z3759,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1426 u91 91) u96 96),(R (R Z2142 u46 46) u58 58),Z2817⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R (R u62 (R (R Z3184 u46 46) u58 58) 62) u64 64),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z876,Z3922,Z876,Z876⟩,(R u1 Z1653 1),Z2386⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3434,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1032,Z4002,Z1032,Z1032⟩,(R Z1821 u44 44),(R u57 Z2497 57)⟩,⟨⟨Z528,Z3633,Z528,Z528⟩,⟨(R u120 Z1193 120),Z4113,(R u120 Z1193 120),(R u120 Z1193 120)⟩,(R u7 Z1967 7),(R u120 Z2684 120)⟩,⟨⟨(R u7 Z688 7),Z3801,(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2191 u44 44) u59 59),(R u120 Z2840 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R u120 Z3295 120),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z905,Z3942,Z905,Z905⟩,Z1710,Z2409⟩,⟨⟨Z391,Z3491,Z391,Z391⟩,⟨(R u6 Z1065 6),Z4024,(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1846,(R Z2566 u58 58)⟩,⟨⟨Z569,Z3668,Z569,Z569⟩,⟨Z1286,Z4133,Z1286,Z1286⟩,(R u71 Z2003 71),Z2712⟩,⟨⟨(R u71 Z726 71),Z3840,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u62 (R u32 Z1496 32) 62),Z2256,(R u120 Z2896 120)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3335,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z957,Z3962,Z957,Z957⟩,Z1743,Z2433⟩,⟨⟨Z446,Z3545,Z446,Z446⟩,⟨(R u70 Z1100 70),Z4045,(R u70 Z1100 70),(R u70 Z1100 70)⟩,Z1881,Z2607⟩,⟨⟨(R Z605 u5 5),Z3718,(R Z605 u5 5),(R Z605 u5 5)⟩,⟨(R u27 Z1334 27),Z4157,(R u27 Z1334 27),(R u27 Z1334 27)⟩,Z2059,(R u62 Z2758 62)⟩,⟨⟨Z772,Z3877,Z772,Z772⟩,(R u32 (R u27 Z1540 27) 32),Z2274,(R u57 Z2926 57)⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R u123 Z3086 123),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3906,Z849,Z849⟩,(R u32 Z1595 32),Z2362⟩,⟨⟨(R u71 Z301 71),Z3403,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z998,Z3988,Z998,Z998⟩,Z1780,Z2477⟩,⟨⟨(R u27 Z490 27),Z3613,(R u27 Z490 27),(R u27 Z490 27)⟩,⟨(R u71 Z1150 71),Z4085,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1940 70),Z2662⟩,⟨⟨(R u70 Z661 70),Z3775,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1440,Z2158,Z2821⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R (R Z3233 u59 59) u61 61) u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z884,Z3926,Z884,Z884⟩,(R u65 Z1673 65),Z2390⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3441,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1039,Z4006,Z1039,Z1039⟩,Z1826,(R u57 Z2505 57)⟩,⟨⟨(R Z549 u44 44),Z3644,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 (R u27 Z1220 27) 57),Z4117,(R u57 (R u27 Z1220 27) 57),(R u57 (R u27 Z1220 27) 57)⟩,(R u7 Z1974 7),Z2688⟩,⟨⟨(R u7 Z697 7),Z3816,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1481,(R Z2196 u59 59),Z2845⟩⟩,⟨⟨⟨Z163,Z3317,Z163,Z163⟩,⟨Z921,Z3946,Z921,Z921⟩,Z1720,Z2413⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3501,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u6 Z1073 6),Z4029,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1850,Z2583⟩,⟨⟨Z576,Z3691,Z576,Z576⟩,⟨(R Z1294 u58 58),Z4139,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z2016,(R Z2725 u61 61)⟩,⟨⟨(R u71 Z732 71),Z3859,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1512,Z2260,(R u120 Z2900 120)⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3351,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z975 u28 28),Z3966,(R Z975 u28 28),(R Z975 u28 28)⟩,Z1748,(R (R (R Z2458 u44 44) u46 46) u64 64)⟩,⟨⟨Z453,Z3563,Z453,Z453⟩,⟨Z1110,Z4052,Z1110,Z1110⟩,Z1889,(R Z2616 u59 59)⟩,⟨⟨Z612,Z3724,Z612,Z612⟩,(R (R (R u27 Z1344 27) u28 28) u59 59),(R u57 Z2074 57),(R u62 Z2770 62)⟩,⟨⟨(R Z790 u96 96),Z3881,(R Z790 u96 96),(R Z790 u96 96)⟩,(R u27 Z1545 27),(R (R Z2297 u46 46) u61 61),(R u123 (R u121 Z3026 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3097,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z858,Z3912,Z858,Z858⟩,(R (R u32 Z1611 32) u64 64),(R Z2378 u126 126)⟩,⟨⟨(R u71 Z309 71),Z3415,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1002,Z3994,Z1002,Z1002⟩,Z1796,Z2483⟩,⟨⟨Z504,Z3618,Z504,Z504⟩,⟨(R u71 Z1156 71),Z4103,(R u71 Z1156 71),(R u71 Z1156 71)⟩,(R u70 Z1947 70),Z2675⟩,⟨⟨(R u70 Z670 70),Z3782,(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1452 u61 61),(R (R Z2166 u105 105) u122 122),(R Z2830 u56 56)⟩⟩,⟨⟨⟨Z88,(R u123 Z3243 123),Z88,Z88⟩,⟨Z894,Z3930,Z894,Z894⟩,Z1695,Z2395⟩,⟨⟨(R u1 Z370 1),Z3452,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1048,Z4014,Z1048,Z1048⟩,Z1834,Z2547⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3653,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,⟨(R u57 (R u27 Z1229 27) 57),Z4123,(R u57 (R u27 Z1229 27) 57),(R u57 (R u27 Z1229 27) 57)⟩,(R u71 Z1988 71),(R u120 Z2692 120)⟩,⟨⟨(R u7 Z704 7),Z3821,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1486,(R u123 Z2216 123),(R u120 Z2886 120)⟩⟩,⟨⟨⟨Z189,Z3321,Z189,Z189⟩,⟨Z937,Z3952,Z937,Z937⟩,Z1725,Z2418⟩,⟨⟨Z428,Z3510,Z428,Z428⟩,⟨Z1079,Z4036,Z1079,Z1079⟩,Z1860,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z580,Z3701,Z580,Z580⟩,⟨Z1309,Z4144,Z1309,Z1309⟩,(R u120 Z2040 120),Z2736⟩,⟨⟨Z746,Z3863,Z746,Z746⟩,(R (R Z1530 u96 96) u126 126),Z2264,(R u120 Z2904 120)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3372,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨Z981,Z3970,Z981,Z981⟩,Z1754,Z2462⟩,⟨⟨Z460,Z3569,Z460,Z460⟩,⟨(R u7 Z1120 7),Z4056,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R Z1900 u69 69),(R u123 Z2625 123)⟩,⟨⟨Z619,Z3739,Z619,Z619⟩,(R (R u27 Z1348 27) u59 59),(R u57 Z2081 57),(R u120 Z2782 120)⟩,⟨⟨(R u1 Z798 1),Z3885,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1550,Z2306,(R u123 (R u121 Z3037 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z868,Z3918,Z868,Z868⟩,(R u1 Z1644 1),Z2382⟩,⟨⟨(R u71 Z313 71),Z3425,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1013,Z3998,Z1013,Z1013⟩,Z1800,Z2487⟩,⟨⟨(R Z524 u91 91),Z3625,(R Z524 u91 91),(R Z524 u91 91)⟩,⟨(R u32 Z1168 32),Z4107,(R u32 Z1168 32),(R u32 Z1168 32)⟩,Z1952,(R u120 Z2679 120)⟩,⟨⟨(R u70 Z677 70),Z3787,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2170,(R u120 Z2836 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R u123 Z3255 123),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3938,Z898,Z898⟩,Z1701,Z2401⟩,⟨⟨(R u1 Z379 1),Z3471,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R Z1056 u69 69),Z4020,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1839,Z2560⟩,⟨⟨Z564,Z3661,Z564,Z564⟩,⟨(R u57 Z1235 57),Z4127,(R u57 Z1235 57),(R u57 Z1235 57)⟩,(R u71 Z1997 71),Z2701⟩,⟨⟨(R u71 Z717 71),Z3833,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u62 Z1491 62),Z2252,(R u120 Z2890 120)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3327,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨(R Z950 u91 91),Z3958,(R Z950 u91 91),(R Z950 u91 91)⟩,Z1733,Z2422⟩,⟨⟨Z437,Z3519,Z437,Z437⟩,⟨(R u70 Z1093 70),Z4040,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R Z1874 u5 5),Z2600⟩,⟨⟨Z599,Z3712,Z599,Z599⟩,⟨(R (R Z1319 u89 89) u122 122),Z4150,(R (R Z1319 u89 89) u122 122),(R (R Z1319 u89 89) u122 122)⟩,Z2048,(R Z2750 u125 125)⟩,⟨⟨(R u32 Z755 32),Z3873,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 (R u27 Z1535 27) 32),Z2268,(R u120 Z2908 120)⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3378,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z988,Z3978,Z988,Z988⟩,Z1763,Z2467⟩,⟨⟨Z469,Z3575,Z469,Z469⟩,⟨(R u7 Z1127 7),Z4062,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1909 6),Z2647⟩,⟨⟨(R Z628 u69 69),Z3754,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1421,Z2126,(R u120 Z2791 120)⟩,⟨⟨(R u1 Z808 1),Z3897,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1576,(R (R Z2325 u105 105) u125 125),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),(R u123 Z3083 123),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R (R Z840 u89 89) u113 113),Z3903,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R (R Z1585 u91 91) u96 96),Z2357⟩,⟨⟨(R u7 Z295 7),Z3386,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z993,Z3983,Z993,Z993⟩,Z1775,Z2474⟩,⟨⟨(R u27 Z480 27),Z3591,(R u27 Z480 27),(R u27 Z480 27)⟩,⟨(R u71 Z1144 71),Z4082,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u6 Z1924 6),Z2656⟩,⟨⟨(R u6 Z647 6),Z3760,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1428,(R (R (R Z2143 u44 44) u46 46) u58 58),Z2818⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3211,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z878,Z3923,Z878,Z878⟩,(R u1 Z1656 1),Z2387⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3436,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z1034,Z4003,Z1034,Z1034⟩,(R Z1823 u44 44),(R u57 Z2499 57)⟩,⟨⟨Z532,Z3635,Z532,Z532⟩,⟨(R u120 Z1196 120),Z4114,(R u120 Z1196 120),(R u120 Z1196 120)⟩,(R u7 Z1968 7),(R u120 Z2685 120)⟩,⟨⟨(R u7 Z691 7),Z3803,(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1478 u125 125),(R (R Z2193 u44 44) u59 59),(R u120 Z2841 120)⟩⟩,⟨⟨⟨Z141,(R u120 Z3298 120),Z141,Z141⟩,⟨(R u27 Z907 27),Z3943,(R u27 Z907 27),(R u27 Z907 27)⟩,Z1715,Z2410⟩,⟨⟨(R u65 Z396 65),Z3495,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u6 Z1067 6),Z4025,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1847,(R Z2567 u58 58)⟩,⟨⟨Z570,Z3670,Z570,Z570⟩,⟨(R (R Z1291 u28 28) u58 58),Z4134,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u71 Z2004 71),Z2713⟩,⟨⟨(R u71 Z727 71),Z3841,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u62 (R u32 Z1497 32) 62),Z2257,(R u120 Z2897 120)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3337,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z958,Z3963,Z958,Z958⟩,Z1744,Z2434⟩,⟨⟨Z448,Z3546,Z448,Z448⟩,⟨(R u70 Z1102 70),Z4047,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1883,Z2610⟩,⟨⟨(R Z606 u5 5),Z3719,(R Z606 u5 5),(R Z606 u5 5)⟩,⟨(R u27 Z1336 27),Z4159,(R u27 Z1336 27),(R u27 Z1336 27)⟩,(R u57 Z2067 57),Z2760⟩,⟨⟨Z778,Z3878,Z778,Z778⟩,(R u32 (R u27 Z1541 27) 32),Z2275,(R u57 Z2927 57)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u123 Z3087 123),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z850,Z3907,Z850,Z850⟩,(R u32 Z1601 32),Z2366⟩,⟨⟨(R u71 Z302 71),Z3410,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z999,Z3991,Z999,Z999⟩,Z1783,Z2478⟩,⟨⟨(R u27 Z493 27),Z3614,(R u27 Z493 27),(R u27 Z493 27)⟩,⟨(R u71 Z1152 71),Z4087,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1941 70),Z2663⟩,⟨⟨(R u70 Z664 70),Z3776,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1449,Z2161,Z2823⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z886,Z3927,Z886,Z886⟩,(R u65 Z1679 65),Z2392⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3443,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1041,Z4009,Z1041,Z1041⟩,Z1828,(R u57 Z2506 57)⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3645,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,⟨(R u57 Z1223 57),Z4118,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u7 Z1976 7),Z2689⟩,⟨⟨(R u7 Z700 7),Z3817,(R u7 Z700 7),(R u7 Z700 7)⟩,(R u32 Z1482 32),(R u123 Z2202 123),Z2846⟩⟩,⟨⟨⟨Z164,Z3318,Z164,Z164⟩,⟨Z925,Z3947,Z925,Z925⟩,Z1721,Z2414⟩,⟨⟨Z421,Z3505,Z421,Z421⟩,⟨(R u6 Z1074 6),Z4031,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1851,Z2586⟩,⟨⟨Z577,Z3692,Z577,Z577⟩,⟨(R (R Z1295 u28 28) u58 58),Z4140,(R (R Z1295 u28 28) u58 58),(R (R Z1295 u28 28) u58 58)⟩,Z2022,(R Z2726 u61 61)⟩,⟨⟨Z735,Z3860,Z735,Z735⟩,Z1513,Z2261,(R u120 Z2901 120)⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3352,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z976 u28 28),Z3967,(R Z976 u28 28),(R Z976 u28 28)⟩,Z1749,(R (R Z2459 u46 46) u64 64)⟩,⟨⟨Z454,Z3564,Z454,Z454⟩,⟨(R u7 Z1113 7),Z4053,(R u7 Z1113 7),(R u7 Z1113 7)⟩,Z1890,(R Z2618 u59 59)⟩,⟨⟨Z613,Z3733,Z613,Z613⟩,(R (R (R u27 Z1345 27) u28 28) u59 59),(R u57 Z2076 57),(R u62 Z2771 62)⟩,⟨⟨(R Z791 u96 96),Z3882,(R Z791 u96 96),(R Z791 u96 96)⟩,(R u27 Z1546 27),(R (R Z2299 u46 46) u61 61),(R u123 (R u121 Z3027 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3098,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z860,Z3915,Z860,Z860⟩,(R (R u32 (R Z1612 u28 28) 32) u64 64),(R Z2379 u126 126)⟩,⟨⟨(R u71 Z310 71),Z3417,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1003,Z3995,Z1003,Z1003⟩,Z1797,Z2484⟩,⟨⟨Z507,Z3619,Z507,Z507⟩,⟨Z1158,Z4104,Z1158,Z1158⟩,(R u70 Z1949 70),Z2676⟩,⟨⟨(R u70 Z673 70),Z3783,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1453 u61 61),(R (R Z2167 u105 105) u122 122),(R u120 Z2833 120)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R u123 Z3244 123),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3933,Z895,Z895⟩,Z1696,Z2396⟩,⟨⟨(R u1 Z373 1),Z3467,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R Z1051 u69 69),Z4015,(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1836,Z2551⟩,⟨⟨Z554,Z3656,Z554,Z554⟩,⟨(R u57 (R u27 Z1231 27) 57),Z4124,(R u57 (R u27 Z1231 27) 57),(R u57 (R u27 Z1231 27) 57)⟩,(R u71 Z1991 71),Z2693⟩,⟨⟨(R u7 Z706 7),Z3823,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1487,(R Z2218 u105 105),(R u120 Z2887 120)⟩⟩,⟨⟨⟨Z190,Z3323,Z190,Z190⟩,⟨(R Z945 u91 91),Z3955,(R Z945 u91 91),(R Z945 u91 91)⟩,Z1727,Z2419⟩,⟨⟨Z431,Z3512,Z431,Z431⟩,⟨(R u70 Z1086 70),Z4037,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1864,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨Z583,Z3707,Z583,Z583⟩,⟨Z1312,Z4146,Z1312,Z1312⟩,Z2042,Z2742⟩,⟨⟨(R u32 Z749 32),Z3864,(R u32 Z749 32),(R u32 Z749 32)⟩,(R (R Z1531 u96 96) u126 126),Z2265,(R u120 Z2905 120)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3373,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z982,Z3973,Z982,Z982⟩,Z1757,Z2463⟩,⟨⟨Z463,Z3570,Z463,Z463⟩,⟨(R u7 Z1122 7),Z4057,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R Z1901 u69 69),Z2630⟩,⟨⟨Z622,Z3750,Z622,Z622⟩,Z1415,(R u57 Z2083 57),(R u120 Z2783 120)⟩,⟨⟨(R u1 Z800 1),Z3886,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u27 Z1552 27),Z2311,(R u123 (R u121 Z3039 121) 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R u62 (R (R (R Z3181 u46 46) u58 58) u61 61) 62) u64 64),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z872,Z3919,Z872,Z872⟩,(R u1 Z1647 1),Z2383⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3427,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z1022,Z3999,Z1022,Z1022⟩,Z1803,(R u57 Z2490 57)⟩,⟨⟨(R Z525 u91 91),Z3627,(R Z525 u91 91),(R Z525 u91 91)⟩,⟨(R u32 Z1174 32),Z4108,(R u32 Z1174 32),(R u32 Z1174 32)⟩,Z1958,(R u120 Z2680 120)⟩,⟨⟨(R u70 Z679 70),Z3789,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1462,Z2183,(R u120 Z2837 120)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R u123 Z3256 123),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R u27 Z900 27),Z3939,(R u27 Z900 27),(R u27 Z900 27)⟩,Z1704,Z2404⟩,⟨⟨(R u1 Z382 1),Z3472,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1057,Z4021,Z1057,Z1057⟩,Z1840,(R Z2562 u58 58)⟩,⟨⟨Z566,Z3663,Z566,Z566⟩,⟨Z1269,Z4129,Z1269,Z1269⟩,(R u71 Z1999 71),Z2703⟩,⟨⟨(R u71 Z720 71),Z3835,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1492 32),Z2253,(R u120 Z2891 120)⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3328,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z951,Z3959,Z951,Z951⟩,Z1736,Z2424⟩,⟨⟨Z440,Z3522,Z440,Z440⟩,⟨(R u70 Z1095 70),Z4041,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R Z1875 u5 5),Z2601⟩,⟨⟨(R Z601 u5 5),Z3713,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R (R Z1320 u89 89) u122 122),Z4152,(R (R Z1320 u89 89) u122 122),(R (R Z1320 u89 89) u122 122)⟩,(R u120 Z2049 120),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u32 Z758 32),Z3874,(R u32 Z758 32),(R u32 Z758 32)⟩,(R u32 Z1537 32),Z2269,(R u120 Z2909 120)⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3380,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z989,Z3979,Z989,Z989⟩,Z1768,Z2469⟩,⟨⟨Z472,Z3577,Z472,Z472⟩,⟨(R u7 Z1129 7),Z4078,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1912 6),Z2649⟩,⟨⟨Z633,Z3756,Z633,Z633⟩,(R (R Z1422 u91 91) u96 96),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z2792 120)⟩,⟨⟨(R u1 Z809 1),Z3899,(R u1 Z809 1),(R u1 Z809 1)⟩,(R (R Z1581 u91 91) u96 96),(R Z2326 u125 125),(R (R (R (R Z3074 u28 28) u58 58) u59 59) u64 64)⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458782 ok2458782)
