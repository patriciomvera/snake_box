import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 286727) (lf 140203907735727) (lf 286727) (lf 286727)) (node (lf 15235113123) (lf 3391869) (lf 15235113123) (lf 15235113123)) (lf 139100906021045) (lf 1540282755446259734)) (node (node (lf 1695889) (lf 14020088513050138345532) (lf 1695889) (lf 1695889)) (node (lf 102815948431523) (lf 15301640199) (lf 102815948431523) (lf 102815948431523)) (lf 1597507) (lf 14832853205)) (node (node (lf 10268893331) (lf 3244315) (lf 10268893331) (lf 10268893331)) (node (lf 132503030849705) (lf 125355600674856) (lf 132503030849705) (lf 132503030849705)) (lf 15638077577) (lf 15504023779)) (node (node (lf 85837127663781805736280084) (lf 3195211) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 12953526453) (lf 126459138850916) (lf 12953526453) (lf 12953526453)) (lf 16040714443) (lf 16175145129))) (node (node (node (lf 73733) (lf 62129722499121) (lf 73733) (lf 73733)) (node (lf 125905692565667) (lf 1187845) (lf 125905692565667) (lf 125905692565667)) (lf 35738356244527) (lf 16711885015)) (node (node (lf 1204243) (lf 140203773386943) (lf 1204243) (lf 1204243)) (node (lf 7315365933) (lf 11274616849) (lf 7315365933) (lf 7315365933)) (lf 8338874188302428700867) (lf 9298154428528259072156)) (node (node (lf 10330428896601853558792) (lf 3408169) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 11289668610479358230546) (lf 16644472884) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 129206375243971) (lf 1603336999258325028)) (node (node (lf 2080595991) (lf 3473751) (lf 2080595991) (lf 2080595991)) (node (lf 106115288604825) (lf 138554572243056) (lf 106115288604825) (lf 106115288604825)) (lf 1728595) (lf 68727060930661))) (node (node (node (lf 1122313) (lf 1085498367650955440) (lf 1122313) (lf 1122313)) (node (lf 10847144907794593103878) (lf 14362386518) (lf 10847144907794593103878) (lf 10847144907794593103878)) (lf 140200686117023) (lf 52233044189211)) (node (node (lf 12013756563) (lf 3482023) (lf 12013756563) (lf 12013756563)) (node (lf 3154468903) (lf 15435874321) (lf 3154468903) (lf 3154468903)) (lf 15369674949) (lf 17114587351)) (node (node (lf 50029859676187) (lf 3473717) (lf 50029859676187) (lf 50029859676187)) (node (lf 31339638464533) (lf 119859653066816) (lf 31339638464533) (lf 31339638464533)) (lf 7315529805) (lf 61029808365639)) (node (node (lf 14966841503) (lf 3424613) (lf 14966841503) (lf 14966841503)) (lf 103916399583387) (lf 14430134419) (lf 139104127639757))) (node (node (node (lf 1417349) (lf 16711876792) (lf 1417349) (lf 1417349)) (node (lf 10920688686960707141640) (lf 10200743943) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 11806208975238511067168) (lf 120410684874907)) (node (node (lf 117108525670547) (lf 3260687) (lf 117108525670547) (lf 117108525670547)) (node (lf 16040583343) (lf 116558433779736) (lf 16040583343) (lf 16040583343)) (lf 127007486173379) (lf 14967054497)) (node (node (lf 120409073901723) (lf 3408193) (lf 120409073901723) (lf 120409073901723)) (node (lf 12819308711) (lf 139652204838996) (lf 12819308711) (lf 12819308711)) (lf 5436465227) (lf 15638257893)) (node (node (lf 2885984291) (lf 3408241) (lf 2885984291) (lf 2885984291)) (lf 68723570860077) (lf 121510330785941) (lf 69826572574823)))) (node (node (node (node (lf 9518817198302440767492) (lf 140203773485263) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 55528088969251) (lf 3506557) (lf 55528088969251) (lf 55528088969251)) (lf 106115557138589) (lf 122609976631447)) (node (node (lf 1433759) (lf 16980345020) (lf 1433759) (lf 1433759)) (node (lf 129204361715875) (lf 1916935) (lf 129204361715875) (lf 129204361715875)) (lf 5033746499) (lf 121510733455565)) (node (node (lf 10671546515) (lf 3522847) (lf 10671546515) (lf 10671546515)) (node (lf 132504104607917) (lf 16644374568) (lf 132504104607917) (lf 132504104607917)) (lf 1044953874094915720) (lf 15772475619)) (node (node (lf 14832345243) (lf 3178833) (lf 14832345243) (lf 14832345243)) (node (lf 12953526441) (lf 138553766936676) (lf 12953526441) (lf 12953526441)) (lf 8781650092566125297862) (lf 131407546245291))) (node (node (node (lf 1122437) (lf 13577312605488510795824) (lf 1122437) (lf 1122437)) (node (lf 125906229469349) (lf 10201636888) (lf 125906229469349) (lf 125906229469349)) (lf 69823350956063) (lf 136903762043033)) (node (node (lf 1812127763) (lf 140203706269886) (lf 1812127763) (lf 1812127763)) (node (lf 15906218155) (lf 12482723857) (lf 15906218155) (lf 15906218155)) (lf 55531042021443) (lf 52232909938719)) (node (node (lf 101715094462613) (lf 3162411) (lf 101715094462613) (lf 101715094462613)) (node (lf 12148170899) (lf 116560715481146) (lf 12148170899) (lf 12148170899)) (lf 129207314800843) (lf 128108474425541)) (node (node (lf 6375596055) (lf 3440987) (lf 6375596055) (lf 6375596055)) (node (lf 9150449853405299277976) (lf 139654889193596) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 5704933395) (lf 68727060930605))) (node (node (node (lf 6198790635083801870468) (lf 1007667) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127005338443943) (lf 15435874309) (lf 127005338443943) (lf 127005338443943)) (lf 140200551866543) (lf 104576584825608357357961242)) (node (node (lf 29138736029715) (lf 3178761) (lf 29138736029715) (lf 29138736029715)) (node (lf 7449468967) (lf 16107044881) (lf 7449468967) (lf 7449468967)) (lf 56630151012419) (lf 122610245099727)) (node (node (lf 50031738740763) (lf 3211577) (lf 50031738740763) (lf 50031738740763)) (node (lf 11363464594523139899412) (lf 131954281152576) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 14027432139) (lf 1612345298024710182)) (node (node (lf 35736342732825) (lf 3359079) (lf 35736342732825) (lf 35736342732825)) (lf 855787295844221098) (lf 1744981) (lf 132507057823917))) (node (node (node (lf 1679533) (lf 8523849851) (lf 1679533) (lf 1679533)) (node (lf 128105521160359) (lf 12080021511) (lf 128105521160359) (lf 128105521160359)) (lf 106115691421857) (lf 990912328639266970)) (node (node (lf 117110136316053) (lf 3178773) (lf 117110136316053) (lf 117110136316053)) (node (lf 62125695688745) (lf 126454038577176) (lf 62125695688745) (lf 62125695688745)) (lf 14027382981) (lf 999920078052524192)) (node (node (lf 981886983952629915) (lf 3547567) (lf 981886983952629915) (lf 981886983952629915)) (node (lf 104465954128038) (lf 15705227350) (lf 104465954128038) (lf 104465954128038)) (lf 5302214727) (lf 132506789404841)) (node (node (lf 3422871587) (lf 3539313) (lf 3422871587) (lf 3422871587)) (lf 68723839311925) (lf 990910679573217476) (lf 69826572574767)))) (node (node (node (node (lf 1204359) (lf 9372026984762366017742) (lf 1204359) (lf 1204359)) (node (lf 55528894308389) (lf 3408255) (lf 55528894308389) (lf 55528894308389)) (lf 139100905971869) (lf 972895731106496662)) (node (node (lf 139273) (lf 69827243532351) (lf 139273) (lf 139273)) (node (lf 1053937981860438178) (lf 2031623) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 97322144410151951708749891) (lf 139103053766813)) (node (node (lf 7895918115861830975622) (lf 3178789) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 8855301943827497320592) (lf 105565196386356) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 50032947060803) (lf 15772442787)) (node (node (lf 12684861589) (lf 3375445) (lf 12684861589) (lf 12684861589)) (node (lf 16711622825) (lf 16644882534) (lf 16711622825) (lf 16711622825)) (lf 132505178595533) (lf 131407411765419))) (node (node (node (lf 73735) (lf 132507192107217) (lf 73735) (lf 73735)) (node (lf 8412526037914533249156) (lf 12080685108) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 12953575611) (lf 16711885013)) (node (node (lf 82814444134824463330082835) (lf 3195139) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12684992677) (lf 14227767313) (lf 12684992677) (lf 12684992677)) (lf 13758931139) (lf 69825364418591)) (node (node (lf 101715631349909) (lf 3457327) (lf 101715631349909) (lf 101715631349909)) (node (lf 12550824099) (lf 126456320278586) (lf 12550824099) (lf 12550824099)) (lf 1053962173398221003) (lf 128108474179749)) (node (node (lf 10805829783) (lf 3211615) (lf 10805829783) (lf 10805829783)) (lf 94905178124558541550665770) (lf 6107586627) (lf 13429788191944442740780))) (node (node (node (lf 368645) (lf 1666398938913718322) (lf 368645) (lf 368645)) (node (lf 15503515811) (lf 16107044869) (lf 15503515811) (lf 15503515811)) (lf 9371810785588751483038) (lf 122610379350219)) (node (node (lf 46731190542357) (lf 3195149) (lf 46731190542357) (lf 46731190542357)) (node (lf 11879702695) (lf 16912449553) (lf 11879702695) (lf 11879702695)) (lf 12027736546106338197510) (lf 140202699612319)) (node (node (lf 87421711769747) (lf 3391803) (lf 87421711769747) (lf 87421711769747)) (node (lf 103916265447573) (lf 117661971955796) (lf 103916265447573) (lf 103916265447573)) (lf 14027432133) (lf 131407143297191)) (node (node (lf 10805829785) (lf 3506535) (lf 10805829785) (lf 10805829785)) (lf 855786745484361882) (lf 51132995510293) (lf 139104127590573))) (node (node (node (lf 647185) (lf 8523833403) (lf 647185) (lf 647185)) (node (lf 8560118009301034123428) (lf 12885426183) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 106115557105825) (lf 68725718605909)) (node (node (lf 7822230218758660702340) (lf 3211543) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 62126769446957) (lf 138548666662936) (lf 62126769446957) (lf 62126769446957)) (lf 14027382921) (lf 120960776274080)) (node (node (lf 4093878299) (lf 3490115) (lf 4093878299) (lf 4093878299)) (node (lf 104465551376534) (lf 139652339056726) (lf 104465551376534) (lf 104465551376534)) (lf 7449731143) (lf 136905372803301)) (node (node (lf 11208532131) (lf 3473779) (lf 11208532131) (lf 11208532131)) (lf 68723570810909) (lf 990910679573102740) (lf 132507192090855)))) (node (node (node (node (lf 1597587) (lf 9372026984762097385646) (lf 1597587) (lf 1597587)) (node (lf 95119098552483) (lf 3539327) (lf 95119098552483) (lf 95119098552483)) (lf 9298023808194401632412) (lf 14564384981)) (node (node (lf 1187977) (lf 1720444884831944766) (lf 1187977) (lf 1187977)) (node (lf 3288703013) (lf 17046683655) (lf 3288703013) (lf 3288703013)) (lf 15235326147) (lf 16980353229)) (node (node (lf 31337759301653) (lf 3162407) (lf 31337759301653) (lf 31337759301653)) (node (lf 3557187619) (lf 125356405981236) (lf 3557187619) (lf 3557187619)) (lf 113813212455107) (lf 55531981545509)) (node (node (lf 1302559) (lf 3490133) (lf 1302559) (lf 1302559)) (node (lf 136902151184565) (lf 2031850) (lf 136902151184565) (lf 136902151184565)) (lf 1712333) (lf 1071986469458493610))) (node (node (node (lf 1122439) (lf 1085498367919587536) (lf 1122439) (lf 1122439)) (node (lf 56627600613411) (lf 12885991488) (lf 56627600613411) (lf 56627600613411)) (lf 12953575599) (lf 1777817)) (node (node (lf 14161191059) (lf 3293443) (lf 14161191059) (lf 14161191059)) (node (lf 1433647) (lf 14630469649) (lf 1433647) (lf 1433647)) (lf 125907840311491) (lf 14967070927)) (node (node (lf 7969822186296669536392) (lf 3277107) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 31339638579237) (lf 138550948364346) (lf 31339638579237) (lf 31339638579237)) (lf 6241755211) (lf 1044961022799544484)) (node (node (lf 12819095707) (lf 3162467) (lf 12819095707) (lf 12819095707)) (lf 105016045559979) (lf 14295916739) (lf 132507057873069))) (node (node (node (lf 9887797121271134814212) (lf 15168323762) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 26940786663461) (lf 16912449541) (lf 26940786663461) (lf 26940786663461)) (lf 96716463925156082222497824) (lf 121510733373595)) (node (node (lf 86321931657363) (lf 3326221) (lf 86321931657363) (lf 86321931657363)) (node (lf 12819226795) (lf 92369177608216) (lf 12819226795) (lf 12819226795)) (lf 14430101703) (lf 14967087321)) (node (node (lf 120407060603027) (lf 3277117) (lf 120407060603027) (lf 120407060603027)) (node (lf 828761849185206420) (lf 15705210964) (lf 828761849185206420) (lf 828761849185206420)) (lf 15906480325) (lf 1071984270166769830)) (node (node (lf 12953329817) (lf 3342701) (lf 12953329817) (lf 12953329817)) (lf 68723839311931) (lf 12544200348022960848916) (lf 9298240007368015970476))) (node (node (node (lf 647215) (lf 1711436586065690716) (lf 647215) (lf 647215)) (node (lf 1400875) (lf 14362001415) (lf 1400875) (lf 1400875)) (lf 869299194305118368) (lf 68725718556749)) (node (node (lf 47830836387863) (lf 3424537) (lf 47830836387863) (lf 47830836387863)) (node (lf 91882494649641645491191824) (lf 105564391079976) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 15638077637) (lf 6778806307)) (node (node (lf 6241394717) (lf 3211591) (lf 6241394717) (lf 6241394717)) (node (lf 31339638497305) (lf 131956025983066) (lf 31339638497305) (lf 31339638497305)) (lf 14966989007) (lf 136904835899561)) (node (node (lf 11476983971) (lf 3449251) (lf 11476983971) (lf 11476983971)) (lf 106115557187741) (lf 1540282755446358086) (lf 140203907735783))))) (node (node (node (node (node (lf 286739) (lf 140203773485287) (lf 286739) (lf 286739)) (node (lf 8338730055520019054755) (lf 3416479) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 139100906021037) (lf 12617996332616565440534)) (node (node (lf 1302663) (lf 1711436585126035516) (lf 1302663) (lf 1302663)) (node (lf 129204227498147) (lf 15301927012) (lf 129204227498147) (lf 129204227498147)) (lf 4765294659) (lf 14832853197)) (node (node (lf 10671562903) (lf 3277083) (lf 10671562903) (lf 10671562903)) (node (lf 132504104607919) (lf 126455112319016) (lf 132504104607919) (lf 132504104607919)) (lf 1044953874766020804) (lf 15772459235)) (node (node (lf 10805813403) (lf 3244363) (lf 10805813403) (lf 10805813403)) (node (lf 12416622761) (lf 15705342052) (lf 12416622761) (lf 12416622761)) (lf 14966972615) (lf 16712016041))) (node (node (node (lf 172037) (lf 1657386792662171728) (lf 172037) (lf 172037)) (node (lf 125906229436579) (lf 1089553) (lf 125906229436579) (lf 125906229436579)) (lf 35738356244511) (lf 14564384921)) (node (node (lf 1543675923) (lf 17114710238) (lf 1543675923) (lf 1543675923)) (node (lf 11879686315) (lf 11275477032) (lf 11879686315) (lf 11879686315)) (lf 1613893) (lf 1826911)) (node (node (lf 10330428900450345598984) (lf 3424553) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 1482931) (lf 138550545711156) (lf 1482931) (lf 1482931)) (lf 129207314784459) (lf 13134568224772871192612)) (node (node (lf 4228112411) (lf 3490135) (lf 4228112411) (lf 4228112411)) (node (lf 136902151184553) (lf 139654083887216) (lf 136902151184553) (lf 136902151184553)) (lf 5839167571) (lf 62129722662989))) (node (node (node (lf 9739988966106397196292) (lf 1085497268139327664) (lf 9739988966106397196292) (lf 9739988966106397196292)) (node (lf 11342766243) (lf 14630821978) (lf 11342766243) (lf 11342766243)) (lf 12819325103) (lf 51133398278171)) (node (node (lf 14161240211) (lf 3514795) (lf 14161240211) (lf 14161240211)) (node (lf 4228243499) (lf 15436226662) (lf 4228243499) (lf 4228243499)) (lf 125908377247941) (lf 14967038111)) (node (node (lf 32437539397651) (lf 3506485) (lf 32437539397651) (lf 32437539397651)) (node (lf 11363464596172608782372) (lf 125357211287616) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 6241755205) (lf 61029808136231)) (node (node (lf 8191210140627843104918) (lf 3457381) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 105015911276699) (lf 14698569923) (lf 139104127639725))) (node (node (node (lf 1679493) (lf 136904768684216) (lf 1679493) (lf 1679493)) (node (lf 10920724715757726105608) (lf 10201653272) (lf 10920724715757726105608) (lf 10920724715757726105608)) (lf 11806208974138999439392) (lf 999920078253867210)) (node (node (lf 117110136283283) (lf 3293455) (lf 117110136283283) (lf 117110136283283)) (node (lf 8781505959783715651750) (lf 117657945423896) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 127008023044291) (lf 14966988961)) (node (node (lf 120409073868947) (lf 3440961) (lf 120409073868947) (lf 120409073868947)) (node (lf 12819308695) (lf 119861129461846) (lf 12819308695) (lf 12819308695)) (lf 5436465223) (lf 128108608659625)) (node (node (lf 3422855203) (lf 3441009) (lf 3422855203) (lf 3422855203)) (lf 68723570860061) (lf 121510599237781) (lf 62129856897103)))) (node (node (node (node (lf 1204357) (lf 140203773485231) (lf 1204357) (lf 1204357)) (node (lf 55528894275619) (lf 3539325) (lf 55528894275619) (lf 55528894275619)) (lf 139101174472877) (lf 122609976533143)) (node (node (lf 1695903) (lf 139104060407996) (lf 1695903) (lf 1695903)) (node (lf 129205167055019) (lf 1917063) (lf 129205167055019) (lf 129205167055019)) (lf 5570617411) (lf 139103053766869)) (node (node (lf 118208171532435) (lf 3178785) (lf 118208171532435) (lf 118208171532435)) (node (lf 132504104607913) (lf 138549740404776) (lf 132504104607913) (lf 132504104607913)) (lf 1044953874766020744) (lf 15504007363)) (node (node (lf 10805813397) (lf 3211601) (lf 10805813397) (lf 10805813397)) (node (lf 12953526425) (lf 139653278580836) (lf 12953526425) (lf 12953526425)) (lf 1712209) (lf 130307900137643))) (node (node (node (lf 1220741) (lf 1657386792661942320) (lf 1220741) (lf 1220741)) (node (lf 125906229502117) (lf 11274616837) (lf 125906229502117) (lf 125906229502117)) (lf 69823216705583) (lf 1777877)) (node (node (lf 3422740499) (lf 140203706269886) (lf 3422740499) (lf 3422740499)) (node (lf 11879686309) (lf 12483436602) (lf 11879686309) (lf 11879686309)) (lf 55531042086981) (lf 69825364451407)) (node (node (lf 101715631349911) (lf 3195179) (lf 101715631349911) (lf 101715631349911)) (node (lf 1532083) (lf 117660227125306) (lf 1532083) (lf 1532083)) (lf 129207314768067) (lf 128108474425509)) (node (node (lf 6375858207) (lf 3490139) (lf 6375858207) (lf 6375858207)) (lf 1531963) (lf 6107619411) (lf 68726792429645))) (node (node (node (lf 237585) (lf 811091) (lf 237585) (lf 237585)) (node (lf 15503532199) (lf 15436128358) (lf 15503532199) (lf 15503532199)) (lf 140200551866527) (lf 104576584816600607743361050)) (node (node (lf 46730922074131) (lf 3211529) (lf 46730922074131) (lf 46730922074131)) (node (lf 7449600047) (lf 16107315312) (lf 7449600047) (lf 7449600047)) (lf 56630687883331) (lf 140202699612375)) (node (node (lf 50031738707987) (lf 3227961) (lf 50031738707987) (lf 50031738707987)) (node (lf 11363464596172608667668) (lf 16644571200) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 13758980293) (lf 1612349146650951718)) (node (node (lf 10625473221738958618640) (lf 3408231) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 855787295844221082) (lf 51132995625029) (lf 139104396091597))) (node (node (node (lf 918828892453732484) (lf 8389615707) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 101716705222821) (lf 12080701492) (lf 101716705222821) (lf 101716705222821)) (lf 106115691389089) (lf 999919527894007962)) (node (node (lf 117110136348821) (lf 3195157) (lf 117110136348821) (lf 117110136348821)) (node (lf 62126769446959) (lf 15704719384) (lf 62126769446959) (lf 62126769446959)) (lf 14564253893) (lf 122060556402848)) (node (node (lf 1286173) (lf 3391811) (lf 1286173) (lf 1286173)) (node (lf 104465954128022) (lf 131955757547606) (lf 104465954128022) (lf 104465954128022)) (lf 6375989323) (lf 16712016103)) (node (node (lf 6644097059) (lf 3359091) (lf 6644097059) (lf 6644097059)) (lf 68723839311917) (lf 990910679573217428) (lf 69826438291535)))) (node (node (node (node (lf 1335431) (lf 9372026984762366017710) (lf 1335431) (lf 1335431)) (node (lf 55528894341157) (lf 3441023) (lf 55528894341157) (lf 55528894341157)) (lf 7084401006900703232156) (lf 999917878962077846)) (node (node (lf 270353) (lf 69826438225983) (lf 270353) (lf 270353)) (node (lf 1417261) (lf 2031751) (lf 1417261) (lf 1417261)) (lf 13356277955) (lf 14832804045)) (node (node (lf 1253401) (lf 3195173) (lf 1253401) (lf 1253401)) (node (lf 8855301943827363070096) (lf 116560312827956) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 50033081278531) (lf 8634112179769926238370)) (node (node (lf 14832345237) (lf 3391829) (lf 14832345237) (lf 14832345237)) (node (lf 16711622809) (lf 138553901154406) (lf 16711622809) (lf 16711622809)) (lf 1712335) (lf 129207851638955))) (node (node (node (lf 188423) (lf 132507192074449) (lf 188423) (lf 188423)) (node (lf 8412526040113556504708) (lf 12482723845) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 106115691405487) (lf 14564368537)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (node (lf 15906218149) (lf 14228267092) (lf 15906218149) (lf 15906218149)) (lf 14295802051) (lf 12913148743045081579550)) (node (node (lf 119309428007061) (lf 3178801) (lf 119309428007061) (lf 119309428007061)) (node (lf 12550824083) (lf 15704997946) (lf 12550824083) (lf 12550824083)) (lf 1679437) (lf 130307497435301)) (node (node (lf 12819112095) (lf 3318163) (lf 12819112095) (lf 12819112095)) (lf 94905178124558541550665754) (lf 6107586579) (lf 132507057873125))) (node (node (node (lf 368669) (lf 1859795) (lf 368669) (lf 368669)) (node (lf 15503581351) (lf 16107217008) (lf 15503581351) (lf 15503581351)) (lf 1581121) (lf 122610379350171)) (node (node (lf 46732801155093) (lf 3244301) (lf 46732801155093) (lf 46732801155093)) (node (lf 12819243183) (lf 16912621692) (lf 12819243183) (lf 12819243183)) (lf 13893165251) (lf 140202699579599)) (node (node (lf 102815008792731) (lf 3440955) (lf 102815008792731) (lf 102815008792731)) (node (lf 103915996881045) (lf 119860995244116) (lf 103915996881045) (lf 103915996881045)) (lf 14832771277) (lf 1071984270166999238)) (node (node (lf 12953329823) (lf 3539303) (lf 12953329823) (lf 12953329823)) (lf 1548349) (lf 1531274456545771588) (lf 9298240007368016167116))) (node (node (node (lf 647175) (lf 8255135803) (lf 647175) (lf 647175)) (node (lf 8560118005452542083208) (lf 12886007872) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 106115288670369) (lf 51133398294557)) (node (node (lf 7822230220957683957892) (lf 3277079) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 62126769446953) (lf 139648178307096) (lf 62126769446953) (lf 62126769446953)) (lf 15638143175) (lf 1859683)) (node (node (lf 6241361947) (lf 3195205) (lf 6241361947) (lf 6241361947)) (node (lf 1515577) (lf 125358956118106) (lf 1515577) (lf 1515577)) (lf 7449862223) (lf 16175145189)) (node (node (lf 11476967587) (lf 3506547) (lf 11476967587) (lf 11476967587)) (lf 95507501207548606221221916) (lf 1761367) (lf 140203907735787)))) (node (node (node (node (lf 1597603) (lf 9372022478413690945710) (lf 1597603) (lf 1597603)) (node (lf 99517145063587) (lf 1105925) (lf 99517145063587) (lf 99517145063587)) (lf 9298010295745849426076) (lf 136903762043093)) (node (node (lf 1319057) (lf 14093884496544365527102) (lf 1319057) (lf 1319057)) (node (lf 7315267629) (lf 17046757502) (lf 7315267629) (lf 7315267629)) (lf 13624729795) (lf 16980353181)) (node (node (lf 84626873552489231146975240) (lf 3211559) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (node (lf 3557187603) (lf 126455917625396) (lf 3557187603) (lf 3557187603)) (lf 120410416455883) (lf 59930162274341)) (node (node (lf 2214846491) (lf 3359063) (lf 2214846491) (lf 2214846491)) (node (lf 101716973658265) (lf 16913350780) (lf 101716973658265) (lf 101716973658265)) (lf 16174948557) (lf 1062978719843958954))) (node (node (node (lf 1237127) (lf 1085498367919587504) (lf 1237127) (lf 1237127)) (node (lf 56628003282983) (lf 14227767301) (lf 56628003282983) (lf 56628003282983)) (lf 12953575583) (lf 16711884953)) (node (node (lf 10403111059) (lf 3350935) (lf 10403111059) (lf 10403111059)) (node (lf 3288719399) (lf 14630920282) (lf 3288719399) (lf 3288719399)) (lf 125908377182403) (lf 17114587355)) (node (node (lf 7969822190145161576584) (lf 3375413) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 31339638579221) (lf 139650460008506) (lf 31339638579221) (lf 31339638579221)) (lf 7315497035) (lf 1062975421309026468)) (node (node (lf 14966579355) (lf 3195235) (lf 14966579355) (lf 14966579355)) (lf 105016045559963) (lf 14295916691) (lf 139104127639781))) (node (node (node (lf 1286289) (lf 136904835801273) (lf 1286289) (lf 1286289)) (node (lf 31339370061861) (lf 16912523388) (lf 31339370061861) (lf 31339370061861)) (lf 11806208975238779568176) (lf 122610245066955)) (node (node (lf 99516071190675) (lf 3162383) (lf 99516071190675) (lf 99516071190675)) (node (lf 16040452267) (lf 98966247473176) (lf 16040452267) (lf 16040452267)) (lf 15503843527) (lf 14967087313)) (node (node (lf 120409073885339) (lf 3277119) (lf 120409073885339) (lf 120409073885339)) (node (lf 846776247694688404) (lf 131955623329876) (lf 846776247694688404) (lf 846776247694688404)) (lf 15906611405) (lf 1071983720075411622)) (node (node (lf 7084274890716363292816) (lf 3285391) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 33539064504365) (lf 1531274456545656852) (lf 9298226494919463764140))) (node (node (node (lf 9961593105864873607174) (lf 1711436586065690684) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 1342097980676988962) (lf 14362402902) (lf 1342097980676988962) (lf 1342097980676988962)) (lf 869299194305052832) (lf 68725718556701)) (node (node (lf 47830836371475) (lf 3490073) (lf 47830836371475) (lf 47830836371475)) (node (lf 106114751783085) (lf 116559507521576) (lf 106114751783085) (lf 106114751783085)) (lf 15638143173) (lf 6913024067)) (node (node (lf 4093878293) (lf 3227975) (lf 4093878293) (lf 4093878293)) (node (lf 35737953443865) (lf 16644784218) (lf 35737953443865) (lf 35737953443865)) (lf 16040730831) (lf 15638241449)) (node (node (lf 12013854883) (lf 3187075) (lf 12013854883) (lf 12013854883)) (lf 139101174472891) (lf 12617996332616565440534) (lf 132507192058063))))) (node (node (node (node (node (lf 548883) (lf 131407411994831) (lf 548883) (lf 548883)) (node (lf 1351717) (lf 3441021) (lf 1351717) (lf 1351717)) (lf 139100906021021) (lf 119311441748167)) (node (node (lf 1433735) (lf 16980476124) (lf 1433735) (lf 1433735)) (node (lf 129205167038635) (lf 15435874311) (lf 129205167038635) (lf 129205167038635)) (lf 5033730115) (lf 16980353243)) (node (node (lf 118208171548823) (lf 3522845) (lf 118208171548823) (lf 118208171548823)) (node (lf 106114751766697) (lf 15704850472) (lf 106114751766697) (lf 106114751766697)) (lf 972891882010476680) (lf 15369789635)) (node (node (lf 10537361557) (lf 3342667) (lf 10537361557) (lf 10537361557)) (node (lf 12416622745) (lf 131956697071716) (lf 12416622745) (lf 12416622745)) (lf 16040714439) (lf 9150666052579048063144))) (node (node (node (lf 303109) (lf 1657386792662171696) (lf 303109) (lf 303109)) (node (lf 99517413531813) (lf 1187973) (lf 99517413531813) (lf 99517413531813)) (lf 69823350956091) (lf 16711885015)) (node (node (lf 1812111379) (lf 17114710206) (lf 1812111379) (lf 1812111379)) (node (lf 11611234469) (lf 12080021521) (lf 11611234469) (lf 11611234469)) (lf 46734412128323) (lf 52232909938767)) (node (node (lf 10330428900450345582600) (lf 3457321) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 12550840499) (lf 139650057355316) (lf 12550840499) (lf 12550840499)) (lf 120410416439491) (lf 1603340847750348836)) (node (node (lf 6375596059) (lf 3359067) (lf 6375596059) (lf 6375596059)) (node (lf 136902151184537) (lf 16913465468) (lf 136902151184537) (lf 136902151184537)) (lf 6107603027) (lf 62129722662957))) (node (node (node (lf 9740061023700435124228) (lf 1007715) (lf 9740061023700435124228) (lf 9740061023700435124228)) (node (lf 127004935774371) (lf 15301640197) (lf 127004935774371) (lf 127004935774371)) (lf 12819325087) (lf 52232909905947)) (node (node (lf 7748434236364146507923) (lf 3547567) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 7449468971) (lf 1916945) (lf 7449468971) (lf 7449468971)) (lf 8412670172895966150788) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3522869) (lf 50031738724379) (lf 50031738724379)) (node (lf 11363464596172608782356) (lf 126456722931776) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 7315497029) (lf 1612349146651181126)) (node (node (lf 1318945) (lf 3506533) (lf 1318945) (lf 1318945)) (lf 105015911211163) (lf 14698569875) (lf 139104396091621))) (node (node (node (lf 1417373) (lf 136904768684216) (lf 1417373) (lf 1417373)) (node (lf 10920724719606218145800) (lf 11274616839) (lf 10920724719606218145800) (lf 10920724719606218145800)) (lf 106115691421881) (lf 999920078253867162)) (node (node (lf 99516339658901) (lf 3326223) (lf 99516339658901) (lf 99516339658901)) (node (lf 1450033) (lf 119856968712216) (lf 1450033) (lf 1450033)) (lf 127008023109831) (lf 14832771233)) (node (node (lf 837756402579759250) (lf 3473729) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 12819259543) (lf 125358687682646) (lf 12819259543) (lf 12819259543)) (lf 6376005711) (lf 136905372803303)) (node (node (lf 6644080675) (lf 3457393) (lf 6644080675) (lf 6644080675)) (lf 35738221977645) (lf 119311307415701) (lf 62129856897071)))) (node (node (node (node (lf 1335429) (lf 140203773452495) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 3359103) (lf 29140078370853) (lf 29140078370853)) (lf 139101174472861) (lf 999917878962176198)) (node (node (lf 1695919) (lf 139104060407996) (lf 1695919) (lf 1695919)) (node (lf 129205167022243) (lf 16107044871) (lf 129205167022243) (lf 129205167022243)) (lf 6644359235) (lf 121510733455517)) (node (node (lf 14429642899) (lf 3211553) (lf 14429642899) (lf 14429642899)) (node (lf 7084346957107568115856) (lf 139649252048936) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 1044953874766004360) (lf 15504007331)) (node (node (lf 12684894365) (lf 3244369) (lf 12684894365) (lf 12684894365)) (node (lf 16711688377) (lf 15705358438) (lf 16711688377) (lf 16711688377)) (lf 1513254010252525584) (lf 131407411962059))) (node (node (node (lf 1351813) (lf 1657386792527724592) (lf 1351813) (lf 1351813)) (node (lf 6641602578041397330052) (lf 11275378728) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 69823216705567) (lf 16711885013)) (node (node (lf 3422773267) (lf 3162371) (lf 3422773267) (lf 3422773267)) (node (lf 12685025453) (lf 12885426193) (lf 12685025453) (lf 12685025453)) (lf 11953868503918561476612) (lf 69825364451359)) (node (node (lf 101715094462601) (lf 3244331) (lf 101715094462601) (lf 101715094462601)) (node (lf 1466531) (lf 119859250413626) (lf 1466531) (lf 1466531)) (lf 981897982156300482) (lf 130307766132933)) (node (node (lf 86441664369572614550798358) (lf 3277149) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 34638710399003) (lf 5839151171) (lf 68726792429613))) (node (node (node (lf 368657) (lf 811059) (lf 368657) (lf 368657)) (node (lf 11745419427) (lf 1916933) (lf 11745419427) (lf 11745419427)) (lf 17114325167) (lf 104576584825607806998102042)) (node (node (lf 46732801122323) (lf 3293449) (lf 46732801122323) (lf 46732801122323)) (node (lf 91277957943850287122169894) (lf 2031633) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 56630687948871) (lf 122610245099679)) (node (node (lf 10404224882845128286226) (lf 3277113) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 103916265447603) (lf 138551351017536) (lf 103916265447603) (lf 103916265447603)) (lf 14832738507) (lf 13208364209366475784230)) (node (node (lf 10625612834976808796176) (lf 3424615) (lf 10625612834976808796176) (lf 10625612834976808796176)) (lf 855787295844155546) (lf 51132995624981) (lf 139104396091565))) (node (node (node (lf 253969) (lf 8389615675) (lf 253969) (lf 253969)) (node (lf 128105521160357) (lf 12482723847) (lf 128105521160357) (lf 128105521160357)) (lf 106115557171377) (lf 1810525)) (node (node (lf 6641530511650192507012) (lf 3227925) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 35737416605737) (lf 131951596797976) (lf 35737416605737) (lf 35737416605737)) (lf 15637995717) (lf 122060556337312)) (node (node (lf 2214830107) (lf 3424579) (lf 2214830107) (lf 2214830107)) (node (lf 101167016493206) (lf 16644751446) (lf 101167016493206) (lf 101167016493206)) (lf 7449731147) (lf 136904835915945)) (node (node (lf 3422904355) (lf 3391859) (lf 3422904355) (lf 3422904355)) (lf 68723839311901) (lf 972894631594852500) (lf 69826438291503)))) (node (node (node (node (lf 1597575) (lf 8855513644349823500462) (lf 1597575) (lf 1597575)) (node (lf 88253503491431971867082756) (lf 3473791) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 9298023808194401697964) (lf 999917328870719638)) (node (node (lf 401425) (lf 1720444884832075870) (lf 401425) (lf 401425)) (node (lf 3020251173) (lf 16912449543) (lf 3020251173) (lf 3020251173)) (lf 13624713411) (lf 16980353237)) (node (node (lf 18143619768341) (lf 3227941) (lf 18143619768341) (lf 18143619768341)) (node (lf 1466419) (lf 117659824472116) (lf 1466419) (lf 1466419)) (lf 1486230763086635074) (lf 1876069)) (node (node (lf 14832607389) (lf 3424597) (lf 14832607389) (lf 14832607389)) (node (lf 106115288703145) (lf 139653412798566) (lf 106115288703145) (lf 106115288703145)) (lf 16174948559) (lf 1071986469458690250))) (node (node (node (lf 319495) (lf 132507192074417) (lf 319495) (lf 319495)) (node (lf 8412526040113757855876) (lf 12483338298) (lf 8412526040113757855876) (lf 8412526040113757855876)) (lf 106115691405471) (lf 136903762026649)) (node (node (lf 10403094675) (lf 3227907) (lf 10403094675) (lf 10403094675)) (node (lf 15906349229) (lf 14362001425) (lf 15906349229) (lf 15906349229)) (lf 15369543875) (lf 12913288357382577569822)) (node (node (lf 7969714099905612644488) (lf 3211569) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 1482805) (lf 131953878499386) (lf 1482805) (lf 1482805)) (lf 5436448843) (lf 1062977070778040516)) (node (node (lf 14966595743) (lf 3342687) (lf 14966595743) (lf 14966595743)) (lf 94905178124558541550600218) (lf 14430150867) (lf 139104396091627))) (node (node (node (lf 630813) (lf 1859763) (lf 630813) (lf 630813)) (node (lf 8486285992611741450374) (lf 2031621) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 35738356260913) (lf 121510733439179)) (node (node (lf 46732801187861) (lf 3260685) (lf 46732801187861) (lf 46732801187861)) (node (lf 16040468655) (lf 17046683665) (lf 16040468655) (lf 16040468655)) (lf 14430036163) (lf 140202699579551)) (node (node (lf 120407194837147) (lf 3506491) (lf 120407194837147) (lf 120407194837147)) (node (lf 846777897163571364) (lf 125358553464916) (lf 846777897163571364) (lf 846777897163571364)) (lf 15906513101) (lf 1071984270166999206)) (node (node (lf 10805813401) (lf 3195245) (lf 10805813401) (lf 10805813401)) (lf 35738222026805) (lf 1531274456545771540) (lf 9298240007368016167084))) (node (node (node (lf 385055) (lf 2072701) (lf 385055) (lf 385055)) (node (lf 8560118009301034123400) (lf 14227767303) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 7121298999747529801888) (lf 68725718605901)) (node (node (lf 1237015) (lf 3375385) (lf 1237015) (lf 1237015)) (node (lf 91880723694654925561987088) (lf 98967321215016) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 15637995657) (lf 6913040483)) (node (node (lf 2214830101) (lf 3227973) (lf 2214830101) (lf 2214830101)) (node (lf 35737953542185) (lf 126458467762266) (lf 35737953542185) (lf 35737953542185)) (lf 100949364644900102929465414) (lf 132506789388457)) (node (node (lf 12013838499) (lf 3539315) (lf 12013838499) (lf 12013838499)) (lf 106115557187765) (lf 52232641470535) (lf 132507192090831)))) (node (node (node (node (lf 873787397950718084) (lf 1974385) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 125905424130211) (lf 1089543) (lf 125905424130211) (lf 125905424130211)) (lf 9298023808193998979228) (lf 119311441764505)) (node (node (lf 1450129) (lf 1720444884026638398) (lf 1450129) (lf 1450129)) (node (lf 4094009381) (lf 10200743953) (lf 4094009381) (lf 4094009381)) (lf 14161600707) (lf 139103053717709)) (node (node (lf 10330320810210796666888) (lf 3227943) (lf 10330320810210796666888) (lf 10330320810210796666888)) (node (lf 3959840803) (lf 15704948788) (lf 3959840803) (lf 3959840803)) (lf 129206509478091) (lf 1603340847750594628)) (node (node (lf 4228128799) (lf 3408215) (lf 4228128799) (lf 4228128799)) (node (lf 136901614280873) (lf 17047568510) (lf 136901614280873) (lf 136901614280873)) (lf 16174948557) (lf 1071985919098699946))) (node (node (node (lf 1368199) (lf 8892402629997261095088) (lf 1368199) (lf 1368199)) (node (lf 56628003266595) (lf 14228168788) (lf 56628003266595) (lf 56628003266595)) (lf 17114341567) (lf 16711884953)) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 4228259887) (lf 15301640209) (lf 4228259887) (lf 4228259887)) (lf 14295867589) (lf 14967070879)) (node (node (lf 7969822190145161560200) (lf 3391797) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 33538661834789) (lf 116561118134336) (lf 33538661834789) (lf 33538661834789)) (lf 5436448837) (lf 1062977070777794724)) (node (node (lf 12819095703) (lf 3375461) (lf 12819095703) (lf 12819095703)) (lf 103916399648939) (lf 14698602707) (lf 130307900350669))) (node (node (node (lf 1417361) (lf 16712007896) (lf 1417361) (lf 1417361)) (node (lf 26940786647049) (lf 17046683653) (lf 26940786647049) (lf 26940786647049)) (lf 11806208975238779568160) (lf 122610245066907)) (node (node (lf 117108257235091) (lf 3211535) (lf 117108257235091) (lf 117108257235091)) (node (lf 12819226791) (lf 102264782405656) (lf 12819226791) (lf 12819226791)) (lf 15503909063) (lf 14967087265)) (node (node (lf 102815008776339) (lf 3350935) (lf 102815008776339) (lf 102815008776339)) (node (lf 846777897163456660) (lf 16644735060) (lf 846777897163456660) (lf 846777897163456660)) (lf 8707854109071898132676) (lf 132506789404901)) (node (node (lf 1335331) (lf 3342703) (lf 1335331) (lf 1335331)) (lf 33539064504349) (lf 119311307530389) (lf 9298240007367613317292))) (node (node (node (lf 1302673) (lf 1711436586065559612) (lf 1302673) (lf 1302673)) (node (lf 102816082665643) (lf 14630469639) (lf 102816082665643) (lf 102816082665643)) (lf 869299194036617376) (lf 12839352759550854397980)) (node (node (lf 10256524826167014998022) (lf 3162395) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 132503030849709) (lf 117659019165736) (lf 132503030849709) (lf 132503030849709)) (lf 15637979273) (lf 6913024035)) (node (node (lf 6241361941) (lf 3342663) (lf 6241361941) (lf 6241361941)) (node (lf 1405154423310975000) (lf 138553095848026) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 13893198023) (lf 16712081641)) (node (node (lf 15235080355) (lf 3219847) (lf 15235080355) (lf 15235080355)) (lf 103916399665325) (lf 1540282755446358038) (lf 132507192058031))))) (node (node (node (node (node (lf 548899) (lf 131407411994799) (lf 548899) (lf 548899)) (node (lf 29139809902627) (lf 3473789) (lf 29139809902627) (lf 29139809902627)) (lf 106115557138605) (lf 119311441748119)) (node (node (lf 1695879) (lf 16980476092) (lf 1695879) (lf 1695879)) (node (lf 102816082649251) (lf 15436144742) (lf 102816082649251) (lf 102816082649251)) (lf 6644342851) (lf 14832853149)) (node (node (lf 14429659287) (lf 3490079) (lf 14429659287) (lf 14429659287)) (node (lf 132503030833321) (lf 131952670539816) (lf 132503030833321) (lf 132503030833321)) (lf 1044949476048404616) (lf 15369789603)) (node (node (lf 12684861595) (lf 3457359) (lf 12684861595) (lf 12684861595)) (node (lf 16711622837) (lf 16644866148) (lf 16711622837) (lf 16711622837)) (lf 16040845519) (lf 131407546245323))) (node (node (node (lf 565253) (lf 13577312605488510795824) (lf 565253) (lf 565253)) (node (lf 125905692598437) (lf 10200743941) (lf 125905692598437) (lf 125905692598437)) (lf 69823350956079) (lf 14564384921)) (node (node (lf 5570207763) (lf 17114579134) (lf 5570207763) (lf 5570207763)) (node (lf 12684992683) (lf 12080783412) (lf 12684992683) (lf 12684992683)) (lf 55530505150531) (lf 69825364451415)) (node (node (lf 88520954929301) (lf 3522857) (lf 88520954929301) (lf 88520954929301)) (node (lf 12148170915) (lf 105565599039546) (lf 12148170915) (lf 12148170915)) (lf 129206509461699) (lf 130307766132963)) (node (node (lf 4228112407) (lf 3391835) (lf 4228112407) (lf 4228112407)) (node (lf 136901614182553) (lf 17047683198) (lf 136901614182553) (lf 136901614182553)) (lf 5704933443) (lf 68727060930637))) (node (node (node (lf 11342651529) (lf 1007699) (lf 11342651529) (lf 11342651529)) (node (lf 11745435815) (lf 15301910628) (lf 11745435815) (lf 11745435815)) (lf 17114325179) (lf 104576584825608357357961290)) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 4228243495) (lf 1917073) (lf 4228243495) (lf 4228243495)) (lf 1630279) (lf 17114587295)) (node (node (lf 50029859659795) (lf 3178809) (lf 50029859659795) (lf 50029859659795)) (node (lf 11363446580124630417428) (lf 15705047104) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 7315628109) (lf 1612349146651181094)) (node (node (lf 35736342749209) (lf 3539301) (lf 35736342749209) (lf 35736342749209)) (lf 102816351084699) (lf 8043744303020015894674) (lf 132507057823949))) (node (node (node (lf 1679517) (lf 136904768684216) (lf 1679517) (lf 1679517)) (node (lf 10920724719606218129416) (lf 11275395112) (lf 10920724719606218129416) (lf 10920724719606218129416)) (lf 106115691421873) (lf 999920078253801626)) (node (node (lf 117108525703317) (lf 3490067) (lf 117108525703317) (lf 117108525703317)) (node (lf 35737416622121) (lf 125354526933016) (lf 35737416622121) (lf 35737416622121)) (lf 8486466157489704943750) (lf 122060556402896)) (node (node (lf 981871590655615122) (lf 3522881) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 12819161239) (lf 126458199326806) (lf 12819161239) (lf 12819161239)) (lf 7449747535) (lf 16175145191)) (node (node (lf 2886000675) (lf 3482023) (lf 2886000675) (lf 2886000675)) (lf 35738221977629) (lf 121510330671253) (lf 69826572574799)))) (node (node (node (node (lf 1597573) (lf 140203773452463) (lf 1597573) (lf 1597573)) (node (lf 55528357437477) (lf 3383707) (lf 55528357437477) (lf 55528357437477)) (lf 139100905971885) (lf 999917878962176150)) (node (node (lf 927837191354318982) (lf 2089087) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 837765199746654370) (lf 16107233392) (lf 837765199746654370) (lf 837765199746654370)) (lf 6644392003) (lf 139103053766861)) (node (node (lf 14429708439) (lf 3277089) (lf 14429708439) (lf 14429708439)) (node (lf 8855234388183685070992) (lf 102266661453876) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 1663051) (lf 15772442819)) (node (node (lf 14832378013) (lf 3342673) (lf 14832378013) (lf 14832378013)) (node (lf 12416524441) (lf 131956831289446) (lf 12416524441) (lf 12416524441)) (lf 14027448525) (lf 131407411962027))) (node (node (node (lf 1613957) (lf 132507192107241) (lf 1613957) (lf 1613957)) (node (lf 8412490009117514285188) (lf 12080021509) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 11732417495893935505438) (lf 14564368537)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (node (lf 15906250925) (lf 12886089792) (lf 15906250925) (lf 15906250925)) (lf 11953940561512599404548) (lf 69825364418639)) (node (node (lf 88520954912905) (lf 3309867) (lf 88520954912905) (lf 88520954912905)) (node (lf 1466515) (lf 125356808634426) (lf 1466515) (lf 1466515)) (lf 1053955576194228418) (lf 130307766132901)) (node (node (lf 10805829787) (lf 3342685) (lf 10805829787) (lf 10805829787)) (lf 33539064487963) (lf 5839151123) (lf 13429734148748914294828))) (node (node (node (lf 630801) (lf 679987) (lf 630801) (lf 630801)) (node (lf 127005338427555) (lf 1917061) (lf 127005338427555) (lf 127005338427555)) (lf 17114325151) (lf 122610379350227)) (node (node (lf 29139004497941) (lf 3178765) (lf 29139004497941) (lf 29139004497941)) (node (lf 11879702699) (lf 2031761) (lf 11879702699) (lf 11879702699)) (lf 12027664488512300269574) (lf 140202699612367)) (node (node (lf 10404368998033204142098) (lf 3359035) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 103916265447589) (lf 139650862661696) (lf 103916265447589) (lf 103916265447589)) (lf 15906480331) (lf 128108608643239)) (node (node (lf 10805829789) (lf 3457383) (lf 10805829789) (lf 10805829789)) (lf 846779546229620890) (lf 46734814781461) (lf 139104127590605))) (node (node (node (lf 385041) (lf 8523833435) (lf 385041) (lf 385041)) (node (lf 6789194545579406164104) (lf 12483354682) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 106115557171361) (lf 51133398294605)) (node (node (lf 7822122132367603810436) (lf 3277077) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 62125695672361) (lf 16644243480) (lf 62125695672361) (lf 62125695672361)) (lf 15638077639) (lf 122060287901856)) (node (node (lf 1946378261) (lf 3457347) (lf 1946378261) (lf 1946378261)) (node (lf 104465954029718) (lf 138552827412566) (lf 104465954029718) (lf 104465954029718)) (lf 6375989319) (lf 15638257833)) (node (node (lf 6644129827) (lf 3424627) (lf 6644129827) (lf 6644129827)) (lf 68723570810925) (lf 990909030104334484) (lf 13503584176538181550126)))) (node (node (node (node (lf 1335443) (lf 9372026984762365821102) (lf 1335443) (lf 1335443)) (node (lf 88255274378863047984037892) (lf 3506559) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9298023808194401697948) (lf 14564384981)) (node (node (lf 663569) (lf 1720444884832075838) (lf 663569) (lf 663569)) (node (lf 7315234859) (lf 16912539772) (lf 7315234859) (lf 7315234859)) (lf 14161584323) (lf 14832803997)) (node (node (lf 13745439023113) (lf 3309861) (lf 13745439023113) (lf 13745439023113)) (node (lf 3959857203) (lf 119858847760436) (lf 3959857203) (lf 3959857203)) (lf 1486237360290627659) (lf 59930162520101)) (node (node (lf 8117414157133615939732) (lf 3473749) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 106115288703129) (lf 16108044400) (lf 106115288703129) (lf 106115288703129)) (lf 16174948559) (lf 1071986469458690218))) (node (node (node (lf 581639) (lf 132507057856689) (lf 581639) (lf 581639)) (node (lf 1368103) (lf 12885426181) (lf 1368103) (lf 1368103)) (lf 140200686117051) (lf 2040025)) (node (node (lf 12013707411) (lf 3260675) (lf 12013707411) (lf 12013707411)) (node (lf 8707709976289488486564) (lf 14362484822) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 117111747289283) (lf 14967070935)) (node (node (lf 7969822190145161576596) (lf 3227955) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 33538930286643) (lf 16644522042) (lf 33538930286643) (lf 33538930286643)) (lf 5167996997) (lf 1062977070778040484)) (node (node (lf 10671579287) (lf 3514795) (lf 10671579287) (lf 10671579287)) (lf 94905178115550791936065562) (lf 14698586323) (lf 132507057873101))) (node (node (node (lf 630829) (lf 1728691) (lf 630829) (lf 630829)) (node (lf 1384489) (lf 2031749) (lf 1384489) (lf 1384489)) (lf 35738356228145) (lf 121510733439131)) (node (node (lf 83418980732527781374738436) (lf 3293453) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 11745452199) (lf 17046839422) (lf 11745452199) (lf 11745452199)) (lf 15503777987) (lf 9371950412022486253726)) (node (node (lf 102814874558611) (lf 3522875) (lf 102814874558611) (lf 102814874558611)) (node (lf 846777897163571348) (lf 126458065109076) (lf 846777897163571348) (lf 846777897163571348)) (lf 14832738501) (lf 1044962122311188646)) (node (node (lf 12953329821) (lf 3309933) (lf 12953329821) (lf 12953329821)) (lf 35738222026797) (lf 1531270608053633044) (lf 8855504637150434525356))) (node (node (node (lf 647199) (lf 68726792364093) (lf 647199) (lf 647199)) (node (lf 8560118009301034107016) (lf 14228185172) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 869299194305118384) (lf 68725718605853)) (node (node (lf 47830433718291) (lf 3408153) (lf 47830433718291) (lf 47830433718291)) (node (lf 91882494582086001678942224) (lf 102265856147496) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 14564335813) (lf 6778806339)) (node (node (lf 4093911069) (lf 3162439) (lf 4093911069) (lf 4093911069)) (node (lf 35737953542169) (lf 15705260122) (lf 35737953542169) (lf 35737953542169)) (lf 14027448519) (lf 16712016101)) (node (node (lf 15235063971) (lf 3252619) (lf 15235063971) (lf 15235063971)) (lf 106115557187757) (lf 52232641470487) (lf 132507192090799)))) (node (node (node (node (lf 1089541) (lf 62129856946225) (lf 1089541) (lf 1089541)) (node (lf 99517413499043) (lf 1106053) (lf 99517413499043) (lf 99517413499043)) (lf 1564735) (lf 1777879)) (node (node (lf 1712273) (lf 14093884496544365527102) (lf 1712273) (lf 1712273)) (node (lf 7315234853) (lf 10201735192) (lf 7315234853) (lf 7315234853)) (lf 14161633475) (lf 139103053717661)) (node (node (lf 10330428900450345598996) (lf 3309863) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 3959840787) (lf 131953475846196) (lf 3959840787) (lf 3959840787)) (lf 120410282221763) (lf 1603340847750594596)) (node (node (lf 6375612447) (lf 3424599) (lf 6375612447) (lf 6375612447)) (node (lf 136901614280857) (lf 16644964464) (lf 136901614280857) (lf 136901614280857)) (lf 1974481) (lf 1941613))) (node (node (node (lf 1630343) (lf 1085498367919390896) (lf 1630343) (lf 1630343)) (node (lf 10846892702916925472774) (lf 14362001413) (lf 10846892702916925472774) (lf 10846892702916925472774)) (lf 140200686117039) (lf 1794139)) (node (node (lf 14161207443) (lf 3449251) (lf 14161207443) (lf 14161207443)) (node (lf 7449485359) (lf 15302008932) (lf 7449485359) (lf 7449485359)) (lf 15369609413) (lf 14967038159)) (node (node (lf 1269787) (lf 3424565) (lf 1269787) (lf 1269787)) (node (lf 29140480991253) (lf 117660629778496) (lf 29140480991253) (lf 29140480991253)) (lf 6241787981) (lf 1892455)) (node (node (lf 14966579351) (lf 3391845) (lf 14966579351) (lf 14966579351)) (lf 103916399648923) (lf 14430134467) (lf 130307900350637))) (node (node (node (lf 1286277) (lf 16712007864) (lf 1286277) (lf 1286277)) (node (lf 10920724719606218145828) (lf 17046741118) (lf 10920724719606218145828) (lf 10920724719606218145828)) (lf 11806208975238779502624) (lf 122610245001371)) (node (node (lf 99516339626131) (lf 3244303) (lf 99516339626131) (lf 99516339626131)) (node (lf 16040452263) (lf 105563317338136) (lf 16040452263) (lf 16040452263)) (lf 118211393151171) (lf 14967054545)) (node (node (lf 120407194820755) (lf 3375425) (lf 120407194820755) (lf 120407194820755)) (node (lf 12819308723) (lf 138552693194836) (lf 12819308723) (lf 12819308723)) (lf 1695823) (lf 136904835916005)) (node (node (lf 2617548835) (lf 3375473) (lf 2617548835) (lf 2617548835)) (lf 68723570860085) (lf 121510330785989) (lf 1957999))) (node (node (node (lf 1433745) (lf 14020088513050138345532) (lf 1433745) (lf 1433745)) (node (lf 129204361732267) (lf 14630838362) (lf 129204361732267) (lf 129204361732267)) (lf 869298094524989600) (lf 12839492372788972978204)) (node (node (lf 10256777031044682629126) (lf 3195163) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 106114751783081) (lf 119858042454056) (lf 106114751783081) (lf 106114751783081)) (lf 15638143185) (lf 13060754226330580041762)) (node (node (lf 6241624093) (lf 3162443) (lf 6241624093) (lf 6241624093)) (node (lf 1405158271937216536) (lf 139652607492186) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 14966972619) (lf 136905372803241)) (node (node (lf 12013887651) (lf 3375485) (lf 12013887651) (lf 12013887651)) (lf 103916399665309) (lf 1540278906820018198) (lf 140203907735759))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f4c03d4d4b819e0d12643c0d3190d233e4678058989f168c06985d4979f313c38e48af915e2f3a6a4ca0918aa17526a3c3e910f9351606983449a87109444d497f93f625fa20bc4950a96131220ac41700ca10526a0c5b70cc934fe37a8b910fe22e6269ec34706920dcc1e9847e99a716746694d3b849609d262cc40d18b134e62de85b50d4134de3fe824f0ea934d61c483689a6334c4699c6990f9e2212698cc7b1a5934be0eb869b0dd534b644288870d363162695cc010a5934162728d049a5316fc27187530c2a1ff43fd810f011d349e2ab84c49a4b1ff44204d219a3a1f3c3e88d209a471c0439c4d2197ba01ac68fc40d11113476442888708162f763488bdc9a3710f44534d198742076409d4d178c721bba68ac4db0ea531a630e8c689a271afc3734d118cda2222687c84305aa20e2686c24306d9342e42b836a9a130c8c1ac4d078d7e13643094d058ff61d4a681c79f0e6934061928be499ff09441b64cfd8d2a33ee26085f099f30e4c4304cf7873e218267ac7090ea533ce43c8cf1988627fa677c7e118b533b61c98c1299d71fcc4514ce9985a17e2673c9f9133d2fae5f585f8998f283c4cd4bdf97be225250dcc191379256e50d8a54885f01ec21788e113b6256a65fc58b0dd932ee11487750e6d32c62db8858993f1c0c42c4c0584521dd438187b30e6d28de2b28cb091cb26d445dc07b1176239250dc0f5198e286a510c3df0765286e07a8cbb197e288451b8a1b145e0e346498a33062e009401183471286230c4cc8c9e943732ec07a8cbf144228dc1c681131435288601280230c5a28ec6478a2f1922265c4cc88c11186270c4a1834b068e0f4c1f483d5062a213452c8a331442009c012801f180a221c44481890f3e156c03587230fa22912671c8550f2d32b62de8cac997728fc65d8ce299cb0dcc4304ce3947e188465f4ce1987228da66fc401111533763e3806a924f23144934cdb8fd62252491c9f912453366668887c99af009c0128c4099ab130439a4cd38f8e210a655c7cb195533465d9893e99932ecc4ca4cc79992331c51b4ccf8fc2333637a874499971bd43a44cc786e6044c50d8a2f06f2331a50dc323183e3214638843910be1e0c50d876b1491286e50d801f0e7e095400b81f106aa0d64204863101dd33261b9837b198f28ac662c78310bd330e37a87e10e8d324e2188c929983092c3aa4bef86562fba65fc027004a0084430885d07220e343be876b0eee28ac51b8a511492291417986f504ce1c844df8920901b20344514cbd89ba1d4a62bc24b18ad32ee1b98c6c99730b740474bdf97be283265bc62118e132d62638744996724f44b04cb18ace2252657c39910c124f6501893c995b1adc30749bf940626fa655c7cd00d523ee4db88fa99531df442e4ca789ba184a652c4bd0bd123f64fd88fc988f1e0c6234ca3913215cc44b4ca1864a0f2a47fc9fd11fd327e64888610c6228ea64ec7a11829326664c893a99371f9c44a4c99918e283444c4c97861611f264ac4010795324e195836a9923009c0118c86980b288400f8c04991f0e1c646c63710c1322e2cb883e9913130c0354c878b46175a642c323070e0daa641c3d910f9249646089249903214449d8a0f13d531fe36088a698fb12dc2f44c7b8fa201aa63cc3a310bd31de3fc88a498eb280c5004c738c362182638c38710c131be1c88c6d8c422182635c6a3113131a62da861098cf1f7c3aa4c5f8b6e317a632c52b0cd5318e26b8bbe98c31a6c0354c5f8d0219924a2c8c512893176310885c98b7231c506889698b3102c0354c5786460e0c1b64c5591862662629c8bd137e1c82628c721189f175c626c9c313ce265a625c999189326dc4a149939406264a623c39d10c531165f689409887283c5064c418dea1c82602c889079e221c34d855b180924764fb891c987f0e3442f4c3d8762253e463894e98770094011834698730e344304c378ee613042864c358ebe2172619c7bb110d30c6318885c985f13342fc85730e8930b64cf89f9142530ae1cc885e985313743ab4c2791be25ee4fb897a91bb01ec61188dc984b130439d4c23916624ac13d4c218cda191a60fc323070e0db260ec76510b9306e18b83df0685306650789c8982f155c0354c158dea1c7a609c63b10c130062a68c00982316d430d860e981f1ce439b85590f9201aa603c585180d30364078585011d302e146879c98131fc43ce4c0785c2023a602c2a900d5300e14383d09803153c4424bff90ae0efc3324bfd8e0e21625fdc7ff1145273e4f389ce97f3031c2ea4bf782a60f2a5fac2050e752fce2dd885897e3058c3324bef888e0f2a5f6c8c113852fae5ef899a97d3156c3ca4be786560f2a3c7c78f11492f96384885897c722c40044be1819a17525efc8c713212f1e0048213178d2f76347806a97b710143e04bd98f2e1e7415a854f00d52f5e22383c897ab0cac1e44bd391ba234602c88b311a12f4645780cd179f22b40044bcd8e1e14ac3cd4bcb81aa2f260048bc780b222b44fd88ce978b00244c489fb11592f0e4bf89fb13111f063e187c100d52f0629486cf0cc52efe42a8bac977b1e845ddc3e910f52ee626e860c976f002403d88b113fa23725dac8dd00f52ece45f8a049763126424a8794975f041c3084bad84961d5a5d5c02b016a06140b2807d00d5) (ReplayFast.packedGroup 6 0x396e034841c9cb3011c09d4e578a52198a72ac4e50eb5394e50688969ca314a43ca4e4f8b0e15e44204e4d907615ec4214e4b8a521c2440287949c93011c2854e478a521622722c0470279390e3c487369c830d0c49fc9f9127d38fe0c184789c7b1ecc5ac4e3b896a128271cc7bd0f2a152c39a4e3783760f2a71ac7b70f7201aa719c7c1110d38c614283c891b7236c03d4e2f85520a42716c3f110f9033e06783f1068938ae0be834491af01644d988d69c531a9c2d585f89c4f064c3744df19be2208a712c86910f522c6458800899c7338c1e4497593ee25d24b9c9fd12e5388e1fd8886933f27e44cf85fc9c431e0c31e88649c3f07cc1194e1d83f607e41e44e1b840a08dc1384a0187a6280c500887a9c330a941e44e17900622aa70ac7df1155384e16b83d09c230a341e44e0f864a0f22706c4a30e41382e25a87349c1313543064e078b7a2162702c4c70b161412701c77910bd380643487a110f536463d08df2939336444e44dff8f06218a6fec527094137ee2d58b529bf30c2c3c08df78b3e21026fac58b0a1537ce4128df190f637be63a89e09b1312fc39a4cdd87a20f240c38bd88fab1f2466e47d38fa601a43ea40c3818636224bbc9fb12ed37b638f87250dee12b26f5c24b06d137a612883709bcf019c03287d69bcb16dc34588891a82378e33182b5030e30040354de18e02377e26d87569bbb1ac444c4d598e1a35626edc2f3084a116a6b4c32b10b20f241e784451ad137662228c069baf1a7c34e806a98c31a646304dd580ce01a42094dd3838211426e8c35906aa06440774dcf8876040c1b549ed93da21426e6c21d0e6d32e601e8cb89b4f111c6d34dcb900211244524dc98efe371e1c8885e9b8b20046e1c44d11493706015802f0bd936fe3128ca89b7b1dc439e4dbb889e229a6dcc5b50c3617aa6d8c2111b6223026dbc1bd0c2936d63328667093e14ba6d9c6f51719236e4fd88da9b6331141a14daf892a14ba50dc74514361c726bdc8511af617e26d6c02b005e17ba6d5c3170685313662687209b5321a443c4a0985e620b2461c0d3118628226d3c32b06e126564fc8994878f0f1c42c49c193f2270247cc9f911f1365e43487a1199e365c43c40818c3202026d2c79307a101fe3dd807e9b470e2423f4da1865e05926cec32b10b1366e3ef87969b3308441a34d8b8bf21d144e789a09aeb09143aa4d6b8ebe1d52624c09f01361bba56bca1515a720ac4f2c9e713c92afe1928858956f1dcc66a4aab8b6a18324ccc99918920d124cdc4a30ba5237e2128896918f005c00d85c6917f1dcc42148bd91be01ea3c7c07b11c2276c47980fc81330c8c42c40818b6a2ee203fc8570a562f341e3866a80fb1e8438e405b80b62b3c04c805d8c5a31c202dcd990102362c03e805d00b62a9c20e88bd15562fbc19584470ca6059c6b5801700fe017442c83c90f1e0a4245ecd8b15a6366455783e9159e026455f8acb15ae2adc351866d15860c5c4ff8a01140a231c45e88bf1336258449f89c10c5a1a0442e886115760dcc1c983910b560d1454f8aa305e635d423181150bf536660408acf013a026c21e8c83871a11f2563c86d07be21f2561c86d19052afe6c58ad3010219b404f809d00ba016c6cc8aaf159e366c3b287710efe2b0c55f8aa30dea36846ce8a05117e270456387f3114a20fc223879f0832230438f8aa7040a35526d0c0991b162b4c1e983e9154e0e1c63883230bc60d5a6cdc09f013a366a6cfc4471149367604f809d1b3a220a6ccc43d1b3222926cec79f1b3220fa6cdc8411b331fcc563408195ae0264040807d0d021b5a6cbcc1913fd36564a283429b2722544118a0d941a364650789de95af2b5c5674d8f99e221f26c6ccf111292b5e04c861b10c2026430d86c115ae362c56988690b6a1a8c336838d070e0e445578aa715460fa443e89ff140a231c45f8a0d1382225444c87df084a2aac1958d8d1596027c04e885d0eca20fc3b88ac30f3e230455f4d8d8fc22b1c5f28ac29b171a5404c4c0b8e22302a6c4cd7d10b123061088c148133230436080989b0f18a467b4d8584b220926b7c79f0e39309e613807a97bf13743b586250a152ace3128862939b034c1a3409995ae230455986a30cda1b6435b8abb0b4a21bc567886110ba35fc5618c71154e2f7c04c877d159502665618abf0dea1f8404f809907262a7c0698895141a284c46388bf132227342ec8d6f0e892f7e43785a50ee22b2c3f08393153e034c5ef85d49b07284c6c0c9f9139935fe3b5885c9afb005c00c87129af7267450189ec91831b644604d79864635b6380885891832b3c460886097d70f4c43e48c1956e2acc351866d118235b2461c8c3133235724e1cbeb1ab923066388aa70b46034c6ae8991132e231c460899b13860e44551885d1aea17e26bbc211069535d66ba876b158535d6263809f01321ddc2828abf094635ce1088c409ae30bcc1324d6f8946131c2824d6d87262a7a6b5c07d00b635a606181669acf0bcc4124d658fbe20f26b1c5a30ba535862e281649abf0e7442f4d5d8b4617526adc2510eb53566128875692cf1a1444448c5918a259a6abccc911012ece5d989c09aab0e1c19183549aa70e0423f4d518b5a22ba6a7c5a70b522f226a6c1c9019e047a5f1c009123622c64fe88b0916722cc2548be297a7)) (q (ReplayFast.packedGroup 6 0xd1c2e7c84b0b9e1c8277bc5a70b5222ba755c6291d553bd65a1875f16893bce08381369de3034c56c4eef95b23bb63148cf88b6716cc45a4aaf94722abc5a3888711121a7c3e04eeb99f22b62774c61b10b93b9e5608a8517a53b962da861d1dc7041c3074ee18b6225c276fc23b04722eda76ec7390e6a0acc1164edb96123b0c5cf4ed985e6116a765cecb0bd53b5e083836a9dab0f6c769c20d06853b46133826503be0902695c7bb1a56375c4424ecf8b6616c40a48bb69d9b0bcc4154d2b8fa21c0c44382b1054e1cec3cb879b097616046954ecb8bd2031c396834507a62232764cc2d11293b1e4628a189d8b1dc439b4ec385e60dd422d4ec1874a219a75fc9711d7b284444a4ebb8e021d7c3a94eb9885a10ac5e94eaf94ae2b3c7578b989d6f1d9442f4eb590c20e341c98ade9d6718d467c4eb182962f22613c037085622542b88c2709a13abe752869f0d3a34b63e08d2c95772aec00a801100262572756c31712e13aae1d288609d2b3a540a64ea98726217a753c87110e62dfa752c885111210343e04ea388561e3a750c32d04a93a7e4b88a109d3b19b44424e9b8956174a4c1c515116a260a74cc6f512e13a5e2128c9913f93a5647f8bb49d27260428a49fd87aa27f2748c87110de2cb2747c27f0f313a362bc85830a153a2e1468cdc9d1303ac20483569d0f0b6c16f82029d0b093c3ad4e83851a38d43cb4e819c6a1e5273fc08d0afe1e744fa828e9cfb1d9c3a94e7b90da2cca73cc03f0076184273bc58309cd39d64358b769ce706ec0b24d299a522e5a738c02d00560d62737c711064e2162736c86d10d22cea735c5b91cd31c3c42c4e67837e0442732c4bd0a09398e25985049c3f0d5c1ae8327045d34a63d08b8297e7295c567806a975716dc38184bb0a5617bc3ca89f50cd21ef45d54a9b96122cdc5908a7b170d2a5e01784bb14ed2a4e2f681930bd12a3e1948bf2951704341b54a8790d621b45964a83861e0abc151879694ff1d54279875a94f70f7c43687a11486334443d4a77807600f41b74a7380ce0592537c03f007a1d6a535c79513ea1f72533c9d503f20da2531c73b13e707cc4f94a5b8e061e5c39b81ff13e5290e1088c1a944b0e4c5734a1f86b20d5c158822e941f18c4501c76b10c527f618b837504220d0a4fdc52b094127e631889f78eee218a4fac79505521e724f9c2a5045927c61078c1481871c2c061401d94a600724f6ca4113d927ae51e89ea93cf28e44f349db94b6276a4eaca5713a926ee52f89ba9373293c4dc49b7946226da4d9ca29136526ae52589aa934f291c4d349a5945a26924d1ca3513452576521895c811f28940474039805200e24f7c02d1c3d0276167809c809300a402440438122010a022c0910089010e0188042808b00c4022408f943e023a00ac015011d004e009808e80230044047401d951e00724f6ca7b003927ae53b801c93cf29cc00e49db952e00724eaca93003926ee54d801c93732a2c00e49b794d600724d9ca63003926ae543801c934f2a0c00e49a594ce00724d1ca6f0039257653f801c810b021400e40838106007201fc03f003900f601e801c807300e400e4087810e007201dc03b003901664ae805880f726cc03d400993660022466c9b3119923564ed88d49173276c45c48b793b622da470c9f711c122d64fb88b4929727dc4a5491593ee2452476c9f711d91bfe4fe86fe930f27f44ea498193fa2602495c9fd1255244e4fe891291d727f4475490793f6241a494c9fb125124664fd8918926f27e449b48e793f2239a4b8ca0313d92416501890492df280c4d3495194062542498ca0f126125a650789a4835b25a40d6418192d206024abc96912ad238e4db88e291b326dc46c40b1936e02c24b6c9b7135525ae4db89a28aeb279c2ba449193ce1242166c9e7059921464fa8850927327cc428493793de2142498c9eb10a124264f888508dff26ec37f490793721bfa2bac9870ae912464b78490920b25ac24848e792da1242471c97109210c8649c832091c324dc19042cd92620b320d6c9090359236648381ac830324140c040b191ce02c203dc8e300f52356470807a80b3236402c48d391a6016245cc8d500b1002645c8008916f22dc00448b5916a002250dc6f51435030e00a8d288183030406148ad804a22b271cc7031c7135361bb8d4c9a8721c46a14e21874e38826ecc03f1bb137863b08de098f31de463c4de9865a37a26e7c38b1b9d32561928c949a6f1c3469b4c0d807e303217cc09505f130263848c0885ef025417b41cd812607320e5c0930395035e01180d685eb025417a4215804a085210bc025042d03fe01980fe81fb00cc07e423f806a08fa120c0350481133e01b84ce89a300dc26844af804e12ba256c0270959163604b858c8087008402140458042011272fc86917752ace3bb8ab29c3f0a9470f409d813a397a693c02f1a4d139e01f84e681db00ac07640f1805603c2077c02b01dd03ce01580f2861f0274187430d813a0c32189c09d0625076e04d81da809300e40244c07807e301a088c03b02210c4604e8310846b00b411a4255807a0952262c02f098908ce0168232845f00b41174231805a08c2116c02d045936be2a58dae882f00bc20b4e618ef2218a456c6f50df61bf40048217115a27ec4884e5f85460c4272ec32b1bd5) (q (ReplayFast.packedGroup 6 0x8441a3894112762fb4492894f03d63d2c5b684dd0eb608dc12f881f1e0e1c7c25586f91e923ae413d814307ba0eda7a5ccc70b463c7407b8f4a9f571c047d5501fa03a2e7c5a5901b90e2109480b8ec71131403e807901b127a258476d501d86ea2d2a80dd00f10e2406c44b8a19118a3b6a80dcb9f0fbe1f845a58b99172227f48018b86a033258c4b0895f127e25446218ed51b563fae1d98feb0761405e1ea8ed8a02b2cf44fe8b54a0272d04808c9fd16e5403e2128b4a99fb18ac67e500d8c56402e34085b71ed92ee630f8bb89db72d2c1ea8edaa0131d1442585f895af1fa41748ad69f5f0cb47d743e187c2401e3d4887a9b0b330c3d08d8518292b5e56b8896a00b03f42fe420f8dfa08e43a341eb85de1e94107825f03d61c7a801c7090f761d847e187969bdb25cc468820f1bd93e5e3b08f96a00309ec1d84fff89823ff62da86190bd13fee37a8b949f6b3ed40e54ff9920624bc3818fe7040a0d2406685cd029e24dc03a8ff783de09ea7c3c3170cda19046dc83b3018e3e1a7fac93f06893f7e33c867b1fbe3ae27afc2111ebe3d227f9c31707be3f9433c867b1d720f6c0668ea31e393fc631e89f69ef3235c49783df062e3de27f7c3df10e224ec4a28c4314162254563887b0fce19e433d87a91d713fb6215842d10e23e3a54bc7030b6e17ac2f4885901ba0cb454b4feb9946225c10381a5058a23727f4c54b0cd13d8618b89ff129e0ec416283b3140a24fc7ee807b11aa2ed449789031ec216a47a2814f040e3d6a7f3c7770e6d33466688ac69fcb0de46a24fe399a20d127c7cf111f353de660d8f8f1ef13f8612d882a94c716dc5b48b650e062164197832d13da2a5c5318bcc9fbf0bbc3d488249fbb008c01283489fb702544154c2790e222642168c271d46180a7ecc8d704223f5e4eb87ae9fab1d7c4314fd381ea3c727e8c5a30bf1280e31e8a029f9f18945dc4d4b86f2352c76a88d09f9b1094761c3d51d853f2e21288989f9339cc3344f7198822e221edc31707b63dc27e3c57d0a5d3ede7db86629f8b1ecc39a4fc393e61cda7e0c0d51ab93efe2e28fbd865e21626ccc0c71b313eee2f48f6d094635cc5c34fb9865a048e388885881ff048c06480fe97fb0cb45fe45398c9214e43264fb7837619a27dac8d5121d3ece197832d0a56279a7d8c2530eb53ebe12683689f5b061405a80ec9c570c5c7154f799ef20eda7d5c7611979342e0838d0b1dc53ea63dd888a9c570f747154fa78a8e23427d2c7bb0e75352e18b83dd1a953e8e1db82790f2d3e865778f9f8b7a3b8a000c00104f53e761f0887b052e0ec27cdc42d08562ed24f8c7ad13e12a9e5538011002a004c4db4a5b94b621627ccc5110c8d3e5e3808cd49f2b25447c64f93834202a40a74f9183ea21627c7c1a31ec53e3605283b71f170b0c13d4f89862e0f7c563887b0a8e30f47c2817302fa0ecc7c3c345127e254a7c2c67d117226b27c1c013134931a600989d4987b0c5c61e429583c20a5413d461d8c3a31a27c0cbb310f5028e05185af0bf93dfe3b88c3e9efb0c244214f7b912a336c3ef8b910ece1c2441d87550f2e0b441848251051d3dc6106834898d3041c1b58c6906de0cb419785e9092600f25d5cb5d0b6e2b3c52b8b871ee21c0c5d580e701ba17a43cb89d509860a0c0354f79840e09ea7bbcb3d16aa2d441c68ab29eeb130439e4f739e222ed27b8cb5d0b6e17aa7b7c7090ea93db626085e89ed736ac76a8f69840e2f227b3c5af015217f27b2c4bb0bd107ae0f582409ec70c5c76a834511720294481814e9ec30c5c50289ff127e24dc4a783b3076207bc13d8053041a053c7afc0cd06913d6618b83df1eba328c5098a11127e31d44a88f191daa2b1c1d986791eb223f44674f5d862e0f7c46a88db12063d74563887b0cf219ec4678c3d9daa0a5c61e893a9ebb0c5c50289ff127e253c7ac83b29eb703541a44f59862e3c641a28f57819a053a7aac0d5069217541038f4497c316a45f048658efa2192674c6af19d2336a252c8db094a2ed27a9c7090eb53d462558bd29e9f2c7c3f08b1a9e9b222444387d117b9129646784a511613d2e7a489310e420c744594f498df21bdc4584f4786ea0f542128871062e24ec4a1893d129e310c62a896107660ec444b889908ba116c0d282c50ae605b417688db176a22ec48588cf11fe26d40e5814f0d66034c2d78d5d0a86175a7a2c5a70b5222c27a1c7030e6d3d060fc828e9d4710b47514f3f8b7a18a47714f3d8b462dc279dc9991ab93ce6196832f13753cde083862709ba184279acd1f1a3a1f045cc4f33812202541334f31857e0b2412f44a58b4e12942e94f2f97da1c7a796c7e116893cae3bb885c9e531cec793c703149d347e3488d1e9e4b034c5208eab14513c8e52387bb149d3c8631e8d7e9e3f1c4414187969e3b168c2fe4f1b8b4624da78cc31707ba3c5e06a83449e2b06d423d4f13802a004401e4f1191fe24ac13d83b7014a053a787c92b17693c2638087b31e113c3638187bf0e753c2e3808f098eba1cda783c2110e49378e44488851bc61992696cea50d1e1a446964f058afe36ba781cefd076537963458889110a0ad42db8dad1bca3c0c0c8806b180219a405a8e729e0716dc34586310bd53c063378e9a9dff1fc43a94efd92ae286277dc7bb17393b5618b8ed49df3) (ReplayFast.packedGroup 6 0x22543f3842b085a306c1038ed5062e0f7c1a28c3b1f362abc4ce8b5d1e323fcc7888eef958e3bae4ab8a0a955f0c5c1ef834518ea25445638e2b1e2125561ef8871062e0eac49d8945129e310c5058899112a2b1c43d83e10fbe1f9c5cc879f0f4e29545488acd15361c0c75c81731f4523ae1ef8871062e0eac61d8345018e239447588991426284463a8951158e21ec1d883b315222b3454d8b7b0cda38ac33a879f04f2052c32185eb0be22e647b5893710a616e426186fb0f361e5c5c888050a5923ae18b83df068a031c1d588eb142231d45638a9b0cda33ea475c42b1836081c76a831707be0d142e48a7b10e222543f087e7155e2dec2d588eb159a2a447cd48eb91d624ac13d8d2b076e254c4aa893712da1bfc247864c9a57052c0a280d6955f21c444a87e7085610b460d82071daa0c5c1ef83451876033c0648b7b0b562abc4ff896915222b3445e8eb9116a19d47cc4aaf862e033c3f387e107be3b5461d8a7b10e22b1c43d86750f3e2abc5408abd1d712abe76a842b085a0c5c61d8f971dcd19160ec82ed87163bca0a1c14305da2c2c5838aaf0c6e1912611c5d715a7315449c46458d4629945508871062e0eac3228af9204e10941ea8ce515fe1aac35686a715fa34ac57d85a515a624ec49e894f188624c44b083b11e6a07bc22d8bb505e2308a569cafd07aa0c5c56983449d2f0bac22d4aaf90e20c5c3228af9084a0f5444c8a13127e2abc31d862d15b22bec6a2c3771a892abe6728aae95a7034c7774aaf8c8a2be41ea842510e20c5c44c8a19118a284c49f834508ba031c0e28aa315f6034c7754aa38d2a17c437884f910b919165168aa308162c12176c14310e20c5c557902105da2a545688ba1169a10941ea8375201d0bb631b82ed0d4621c418b83ab204e191467c8ad3127624f44b08d9916822cfc7958b431a562cf42d289310dea3a5a695c6951506304469581270dd5366621290169a571a545418c110dd602cc0c580ec99f30dd462dc3791d692b4e32283171ee62b4c62d901519f20f544fe8fe516ca3bb45734cf9862e2d0c108834701a63ad262dc31718b60f544fe834516ca031c5414c5b967e2d0c6cc8a8295a71ab43558ed50d4621c418b8c3515a6316c67c842507aa405c6d5896112be081c4a88c4307623cd444b87e104f62a145608f0e99f33ad418b8d2a98b721c459e8b57084a405c3f08c5b12bd2b4e61a83170d2a1b9c2c58cf9167e2d9c21282f3202e1f84569896499f333e47744f7390e22d048098425202e30d44af8cef16e9191643883170d621abc3538b4114fa2ae421283d506ea405c4b1896112be24fc4a88c431b560d1476a83b31e6a081c0b78f7285db0c5c5468a5115922d241ea82ed0c7618b43108aed16b62dac7f286a71e8d0bb65a4837507aa10945648a8d0d4621c418b83ab204e2de435586ad0d4e2dac814893b127a253c621896107620ecc44b845b0c8a0b141768931176a07bc611502990ba0dd41ea831713fa2e1467c8b5b1fca3bb457650278d0a1bac4428889204b063480dc2b508252b5e27685ec959721c45da8f9b15ad23962db86810bd51ace47286b2955f050c8128aaf174234f45a64aaf8c6e2b2c69e8aaf1d693b2e34d8888955f2b2c69e8f2b16860844438831706f23b2c509893f1b560d1c1e980d3155e2cf2765c8950fc23a5e6bf8b449a7b0dd480d4d2b9fca0f4c6198b4699f31a542da8eca959721c418b83ab169210941ea83751d2e22645c28a13127e0d14565863b0c5a34f2565ca53159633e457680d316b637946958b96a04b40840a150238ebe30fa810c6371871406644a87e11719050e0a18b089d4b26242c6440b9d4a1a6c205500fa032405a7edc031006a2a0410882629e97025c7ed4f3590e210ac3f4889698f71f3c63d4eaf9e66084455e4d2183b20e2c23c41eb83d62ddc5278d209893062c37841eb83d6027e38187bb005a00bc39d405b80b6312204dc02b005e28f434a85f080b7026c04f805b0de134f657680d316b52a0e34a840d8b6a17aa0a1c143201e2e920a1c1430d46295c5678ba5081a2db430f8d2f08162e62206cacf14ae1a9c79a8b7a88173a94719840b18c10bbe34a888882872e7c5d28871062e050c52b8acf15de076431c840d1426284450a89c1124624fc69e89e516da3abc5ae8a8316f61694177893695071a1435b86ea881b2b3c52b8899112a107c3ef87e117320e2c23c8b910e1211f42068bd9059e2a0a69ec31710e23abc5ae85a315de18e45678a57137e24f44b88f4b1426285449189e505df0bbc0f58b9897a3163402c898e85df2bbc0ec8acd15222b3c52b8a5510e20c5c5c382110dee1bd437c8f5f17a20dcc7ad82ef11a2233c465891b131622bc02180cd1a7a0d2417283d304c211e4120841f200701e42c68ad685df0a4c17787a518c220b42c586f09eb70c5c1ee8f5a97a30c5c76a8f19068e2f444674f5f89561e8c7834f4b83b22b345488a5510e20c5c44c8895083e10b421587df0fc21f9c5cc838b176a2e4423c900307a63d7c5c341eb98661034698414390e20c5c1bc814303d622620a1c37910e20c5c0a1889503d7284c49f8eaf16ba034c7f2834707a608445c38c331731050e215842d159a2a4452a837910e20c5c3ef87e10fce3abc5cc8b911f3622f45ae8709200624ac48e80d3170e)))) (q (q (ReplayFast.packedGroup 6 0x2a4452a83df10e20c5c5638f890cf619e4288893b1fca23ac57786b10c462db246eca9b1756237254dc6a7091d23765668a9107be0c5c46e8a0513fe24fc4a78c1b068a3b54103862b16ba3f9478c8aef0c462db43578fec952f1abc5b648dd959a2a4452a82ed0dfe1abc247c61f16d90bb63158b5c84b72b3c351825b05da0dcc1bc901d15de123c3538b6d1a163b8c083843b087217042df861313aa1364009448f973e0de45778acd15221a8c1ef8871062e2dec7cf8b6d0d621abc24789ff129e310c1d98897027e3d8462f8b5c891f2dec80e837915de07645668a9114aa0f7c4388ac710f60f8433687a70f421ba45c3858b091e19ec4688aca85db096c5cf8acd152229541ef8871062e0bb435586ad135a28144ff893f129e310c60d8ed507623cd410388dc935b1ab435583df10e20c5c56383e10c8219d433b83b311a2255c5da8a191e690bb65cf8acd152229541ef831716f60bb450289ff127e14441a28b5d018e2392176cb9f159a2a4452a83df10e20c5c563887b1f121e9c33d851112be24ec76d83451fca031c57781d911d61ac41768b6c91d70f7c43883171eb23d8c7818f348a230f7c4388317129e310c1d98f35194606947ae425b973e1a8c20f825b06e60de45778511140a342c49f8b6d0d4e2e7c1bc8aef0a2227fc4a78a0713ca28142128b4b03b2224c5668a9114aa1a8c1ef8871062e2dec7cf8b6d0d5e26b447585a312622a5c41187a70f523ae47f08f5a952f168c5488acd1f362dec4ca842b085a2954438858b0dd21a1c3418bf305262a5c7cd83171eaa3ae254bc8ff062e015429e85d9019a3c440a781ef076d23ae5ae868111d526b65668a9114aa19b47ef88eb8dd2162c2478b870cfb1e844114511959a2a4452a83df10e22b1c43d83e10f4219f45c38acd15222954351848f152e1abc7cf8b6c84b72e7c5668a9114aa0f7c438831707562a6c12d893b128a253c5058ac710f60f843d385110cfb2dec3558aae8a2319b42158acd1522295c52a86a310e2123c33d8a97119e1abc4948b6d0b7a32b430686630cca043424d813f00760edc0ee827a891f402c5ae425b884a2d2c1ef831718360d1410380c704b627fc28886a716da19f45ae8fe5091d19f62da84c10bd914464a78317068a031c76a8425169610ac2168acd152221c45bd88e516ba3f9478c8aef03b20bb45b686af1f1d096e76a8acd1522295435183df10e20c5c563887b1c561e9c45c8eb9135a1aac357867d16f62db47f28fa081fb050c1ef8871062e407c12d8b9f14aa2a4456685111132284c508893f19ce31d44a88ac710f60f841d883b30f4e05cc46888cf11e223f4475837915de188c3178b6d16ba03f47c98f1c8a2314445d5c37912ab18e4577451192aa18ac1ef831716ba14447f28b6d0c462bba483c8d71fad123e3228aee84b7050c1ef8871062e2e7c12d848f1132284c508893f18ea2544563887b07c20ec41d9879f0f4e1e84475837916da2e1c5cc8aef0e06076408382ed195a031c5bd83490ce208146128b5c91d705cc18b83df1fba21c460d8207159a2344467898b1252400c13d448f883e123c1b9837914ae2db4577810706d60dbc42b832d065e184426a803c891f10ac1ef8871062e255461d83451daa031c2478a1118ea2544563887b159a2db43368e2b0f4e3de4338840d16b9123e43888950fc21f7c1d58a9b16da3eac5c843db923a00c4768425b82862e7c1ef8871062e23ac1bc8a5515222b3457781d904b622645098a1119ce31d44a88ac710f60f841d883b30f3e1e9c3d0827902e623444678b87173223c447e89290e0603f47c28f930f2e168c301879b0b0224dc24681ef120e09ec39f82b9103103f667385ab0292052c49b80fd03de180c24688ae84b723ac1bc8aef159a2a4452a83df10e20eac12d893b128a3fbc6218a0b112a2b1c43d83e10fbe1f9c5cc866d0f3e1e845578bab16f5096e215842d11d60de45668a9114aa0f7c4388317091e2d742d183db1426284450a8ce718ea25444f28ac707c21bfc33d86790fce22e446b890311e624bc613867104b60d22613c5a3019a401212dc317040e096c13d882b076e158c7c9860287b7168c4388317112a1f843f383db019a3a8c37f8a0519ce24dc301848d184d1bfe4388ac707c22a5a1edcf9b07be21c418b83db0692081c1088a97158e28144ca89370bb2121c37f4a978cf619e475c448f883e23ac1bc8aef159a2a4452a837307be21c418b85c9152e2dec2d5848f1426284449b8c7512a21bcc563887b07c219d433b879f0f42233c45c8b87125223bc7b9834901ae000c7c64f73840a3092247c5ab10e222543f087e7091e031c09b80f50bfa267463a8ac707c22aba247cf9b07be21c418b83db0692081c1088aaf158e28144ff893712d21bfc2478646955f19d433b8eb8952f0de4577837311ca1a04063834904222e1c54b8b9891d70f7c438831712aa30ec1a28ed511d6144444c8a131422339c63a8951158e0ecc5668b5d0cf619e42e68671119e17f447e8f928a232a4455785ab159a14445088c75158e3dae3388b5c8a2321c444a87e71836081c76a831707be0d1461d8f9b16ba3c6406686711d7222c456385111e1f27fc4b48646955f10ac76a8317187621c45578a1118ea25445638acd16ba19ec779c6791ef12abe5488acd10e2) (q (ReplayFast.packedGroup 6 0x237608b805b04ba044c0248b5d11ba23ac3368a05158d23ae1bc893f14862e1a46ec59f00b60f7c43886ff0dce1bc435181d703a623744a0893b128a2fb46218a0b112a21ec3ef879f107220fc3b38309172201ac7dd8e650b6a16e473b48dd8dfe0de41ef831714860d1406388e50bd6214c2da86d70b0e15fc7408b828aeb107c2ba881f9a422bba37fc02b005e17c22bac11700b6044c024825d0aea25145058ac70cda21c41ef887b0a231e7c28845f78b2e344a288c05b0b3e1dcc28586f1108620e4288858503a60c0c1848013045915d608b805b022601241bc825d183608142cf87730286142c71e85119e16210c41c873706061614381881a84bb045c246825c891f18b461c448d8c6e32a21edcfe512760f6c2d1848e87b724c437a8d3f17221d9c41c42e98f6a2e62162c6a716c909762128ba516962b3c52b840b1731096e0ec838b08fa0ab420d8195040f167c37841ef8b3a1bc20f2c5a50c910736184883e8287167c61b4117828600045838117039a18dc58441cd94ca28ac55083df10e20c5c0e68b0903ca226479a889719461f7c3f08b05160607bc50289ff127e253c1d883b3034a235403d8bb5120624bc14a8c1b06923d6c1b980cd029e169449b8f491faa2c020f7c70907be21c443d879f0f422c043cb875f1f8507965158aa107be0c5c5098a11127e31d44a88ac710f60f841d883b30ce219e433d879f0f4222e446b8b011ff22c120e6ca6514562a841ef8871062e2bec58481e5039a284479a889719461f7c3f08b05160607bc50289ff127e253c1d883b3034a01ec497829519ca306a0f7c70914ca28ac55083df10e221ec4d6879f0f422bfc58085b70ebe296a0f2cafb14ca28ac55083df10e20c5c44c8a13142224fc6738c7512a22b1c43d83e107620ecc33681730f4e1e847c288b911ae234c321814b11de245c49b81ef042e22d460d8349091a031c6958db90232180457e4117884a2be48108b0881ff0d247ab83b681fb079410b4001828603f408b825b01fe18dc67c8000839b0f7c438831718ea2544563887b07c226b41d987a700e705cc7c2400184ba073416283df10e20c5c0398207039a0b14000895f127636641744001958e19ec43883e10cf2235c49783df0ce20c5c4a78c430a220ec479a800085d307341ef83171fca3ad2039c87100ee01cc03c86ab1eb10736162825d03990b1618b8c3b127a33844b08d9884bb29ec4388abd04ba30d4560425d8fc2394c7a541cd87be21c418b81cd04ba081e50289ff141624fc4a78c43118a306c76a83b107663cd46cc8207034a09ec497881f00f509761ef8871158e3e2435389ad14ea3e1c53c41cd90e21aac6518cf11f1103fe31b811704b603fc0e68893084a10ac1ef8871062e29ec670881f07b609745028a0713fe24fc4f2894f18863c6460d83451daa081c06682c505d2208c3d38eb90d563de2174c995085610b44388a3709490b1649f8ed51e3219c4779425d884a0f6c40f8ce10d462b1c37f866d0ce21abc61c842516862d1c5a08b3f0e0616f442c8fb30cc503fe07f81cd884a316a07fc11711261094215842d04b60f7c438831714f6338440f83db0aea0b14502893f18360d1406388e505d21aac3538f9b11b6235448588f31d6a352c06787a7039a097447c80fe84bb09746f942e998722d02162c4250aea0f6c40f8ce108561a8c1ef8871062e2b1c43d83e10cda1e7c3d382c502d619dc715817d02f205cc49d8943129e23ec1db82e90d5e3e6c495827b03de24c42fb811f1d6915d661c8b3c85d3109420f82e91b7230440598ee501d90ba659f8b63071a298a162cf850d563ae212dc117151a294456482e904b618ec3168aed16b60de4162425b95922944546857504b60b161ef8871062e23741ef8871062e2b1c43d86790cf630f446b88d113ae1ebc521893b129e310c1d883b3112e328c0d282c5176915d65ad857506f23acc576457595922a341ef8871062e15d446eca0513fe24fc4a78c4318363b547f5457596b62b2452883df10e22b1c7c486a71f0e2daa174c63711b9045e31b83df10e20c5c4758d3d022e22645098a11142a31d44a889e5158e21ec1f083b107661e9c1ed8575127e0c5c1ef8c1b040e05cc7ee88d711a224bc4c5827b00f21fa417488218b1a20aa08bc8eb022e15d669e8c5a822f10ac2168d3d07be21c418b881f19c20f6c08b8a0513fe24fc4a789691886306c1a28ed5112a081c3f38bb5125609ec1db816f014a234478888b10cea3b3c7cc43db98722ab208bc87107be21ec3d38ac70cda0f8469e8a7b19c2207c215831707b63ae445c88d311ae1f9c477891d125e22545098a11142a248c49f8ce712a2306c1a28f79040e031c7ca8671116a035c2d88513126e123437d85750482208413281170bfe3ddc6dc8c39167d207e61c8a7087b710ac2168871062e38ac0b98941127624944a78c43076e22543f087e7103e2a6c13d892f125a0f6c03d4a9b840e079c12f48eb87be21c418b8a511592237444c8a13142231d44a88ac710f63e741d988eb04b70dd412d48eb82e6151c46b89d7127e290c3d748dd884a096e61c8b4881fb050c07e8b9f04b623745d588ea91bb23745668a9114aa0f7c18b86a7135a2db450286230c2e24fc5778fe516b923ae46e8acd1522295447589ff0a220bb2475c8dd159a) (ReplayFast.packedGroup 6 0x1db4431499981a626646274fdd801e003400583d307d222244ed4fb38efa3eca288c63b0a213f0e7f1887a9f770fbc8034fb3805e00a42cf861f0a193eae39e87d90e061ce27d1c5b70bdd3e864f58dc18c3616d46e04511874a144204dc00f001a002c4f5862d01353e7e33c88788a2300ac01485109f3318ec288446586b211941ad4a7b8516023a4acc5a514f50fce45c895907e529ee0698a7a9f2f0fd41e44f95887a22921a6c00f001a002c1a689d49f1f003c006800b0cda1a144ae85a50ba905de230817708b514fe29e853f1ac505d60bd845d02f205d46ae417b82fe05ec6ae4f8d877a0a3a7c4c6bb114d3e1e123843906dd38f6017802d1c793dee145879691bf21c446f4f798ba20d1a7bbc8691a8d3dce0ec847e9ec707040dd83cc9eaf1b145fd4f258f661cea779c8010ffe023a1a6c34d1de53b6e3108cae9b331bdc37c88ae98270184014802d04e609dc1688310869b3b6c62e800b001a003c60989db1db618943bb87830ed6218452389a5135608446cc89c711821e7c1a688869e070bcc12f4d9986e63b6c6cc8a3d062a2514781834698273b6c6cc8a3d0be60c54007800d00163d5c60987770f061dac3be8a47134a26ac00e82110f4230546d889c707d225144f38f25068d3d8661b89a49ebb0bcc7acc8690fc237ca781c0d31e053d5e62e8edb9eae291c76d848d14a53d5e42a802f005a1ddc39c4f55838a1bb276dcedb1dcb18dc42e4edb801600340078ee513b61e8419189b718260c547aa83df1db53d56007800d00161e0c3b589a51b6226aa791c62d1b81304e77983731e46304c5144f2380160034007837706f2279c5168f118f0630fa772cc8d1dca0d344444eff84220bcc5d5896308b50d361a6806100be0cac1c684129dcb2904007800d001619b434a8685147a25746468ee5148e18dc6bf89ab0dea003c006800b06560e4c51a89b310e63bfa781c39314513b9642a8ee49dff168c18a893918aa313c779c32314613b9601687151e463f9a76dc32b13453ad63a480f91dbd3a8e3d0801c9d0312ac729c4a9179138f63cf87a10e76291a717c93113fd37b62bf86689b33215c30d8dc091071eb41f58882881b185c2064d978f7e1ef40354d8581d20d5a6a5c77d0a1934fe24e857709cd34f626584cd176d34ae207841100d5305e4438885081e104460b4d219bca1a2c4448885080610142ac806a9a27168c06989990bad342e2cf850a99f3124c2734ce585520f3a670c3cb054e0f4266bc1af0dd1322665083cf05b238ba61ec2290e6d30de1f4837504222eaa054c7a105e6284450a8c7513ca02a44164c359ace30964df89e097e716346f6898a978f0fb40e4846281531e8443d83eb07da0f6443c8bc70a7e01dc2b085630ace15947c288cf1ace16ac47e89e313c2339c4b7864d029a02a43014bc790f621e41f683eb0a7e2f425d5c9c1127e1c7c565c84d06852abe6a18a0d1acd2a6e34a888511120ad454d806b0aaa1b9c378846f154706d40ed4a9b831a06445514a1b870e307c1b480b3088a044246ec6f9063224da256c20b178d0bd63848efe857b0fbc3d6887a853b1be418c8970835721a43d086f50fc20bd40d587451436365c4e58d81004e150c4df8c7513c6305443d8f4b104605fc14e8059146e263c2c641ab8fc221a417a8897057a107c44a86f50f4200dc2b781ab13c627844e08d8118ea305438e8cd7198621e443d8483046e150c0bf829d11ba12b44bc84cf0bea2a6a256c543046e077c20f8973116212b42d48a9b926e2b3418a833d154a27261c3836891bb00dc46e41ab90d21f8417a88950ade00dc44b82bd03561bd43d08f4b1046236c4c489c90e3a2fb450388790a7e16324e4c56f0a7a163217ac7e10dea21a43d08a13142228544e08d8118ea279460a871d19ae330c6c2887910f63d2c412829d03be150c15d817f11a2235c49a891705ea397c10a48dd91a2237215ec7e10f420b1c15e8cc31392209253dc3df0ce20d14531cc4b0ba9296e38589ad8e1a26e246ec56f0aeb06ac5da43db84960e4413942ed81920c6c1a2425d8bd617b40ca8c8884b71dec02385088287097408b814304b625545c383df10e20c5c1bc82ed07b6290a12dc25b12a9121e00980150075096e1ef8871062e121c1764143822e0eac12e88750aea105420f825b02860eac12e88750aea105408b8a5b11b9050e08b83ab04ba21d42ba8415083e050c12dc25b15dd14460ec813c82870eac12e88750aea105402d83df062e044c02481431fca251450585108287045c02d81130092050c5ae481f8d56336a288c3df022e21c4288457584ba0f7c08b8871062e15d44d6881f1fca298c5c383db928a282c2cf887b0f3e0f6a40fc425083e207a531c3df10e20c5c243c0d31fca24ec4a1894518aa282c563887b0cf21e7c6218acd15221c54438859f0c3e1dcc5b688390b461f7c2eb8931112a121c25786af12e63e6a4d6c57504ba109420f8117135a207c52dc3df084a21c418b83ab1fca29545488acd16962e1c49d89451886282c2cf8ac710f62e6433686790cf61e7c3d686e71d721a8c7bd49ad884a107c4d6881f903e2d2a4d6c57504ba0f7c212811710e20c5c0898fe5159e2d2c4a2804914161446563887b0cda14422bac2ed0ae923ce3f8875491d71ecc5cc4575884a2d2c20f8575103e))) (q (ReplayFast.packedGroup 6 0xac5238a23003e264c49e83470696213c1f385d7095640ba37fca2d0b8f003c006800b0b8e3232047cc8d001e0034005808f0b8f0e444ea409f87ca084c1a5408fa07e28e439f8c8d0056291c007800d001626940478743202a0e1c1c989b70b8e27ac2db895d0c5a026c37f89db0cda21ac6a38a05186e1e8404f8a1d8b3e294a2e3c00f0016323480a83930e86023c2e48a4f0b8d271607a83708e87003c006800b146225743a189eb1e4627523a1c08f148200ac523800f001a002c4d2903f147232341ed8a1d0e8627144e38c55128a295c1c38393136e26cc10880d3189e0d2c3368fdc943b40fc51c8c8d07b6003c006800b1242295c1c38393136e26cc0698a348e8700ac523800f001a002c4d28c8d0e8608447094743801e002c0068a3d136600ac523808f148216ac4d2903f14721bd439f8c8d07b6288c50e801f188212a452b83870c6e26dc04f80d30b16167c51a801d133a272c4f082f3185e385412f882b1dbe1d0c07b85fe9c2b03e470a41ad8292108c0d64e158d523c7251ec00f001a002c6e08c8c9463003c006800b191a28c451e8a4f1b830e4c4ea4a4f801e00340058c8d200a293a6d6c71d0a76145a527d03f191a0ea431b83db207e28e4007800d001626944db89b301a628d44f08c8d0752023c39f8a4f003a0bcc04f858b10561f7c3f08a5f19171aec451409f80be00bc014800f0a0a139c73b808b013d293e01780290b3e352a518c6811b59023e007800d001632341ed903f011e16f45188a5f0d6e293c802800f001600344d989a5147200ac52389b7075237043108a3d0c1a034c2638a351396333c7d98a52946b00ac5238211137e24f44608c4106960d1c15083e7208128c60478a31088e1b2c4534a31811e003c006800b134a32347098a350056291c81f8a3913fa295c6e08a3d0c4a32344a089cf0c7e288c50e801f14623d1c52f4a318b7a00ac52386f50d96183430784c706c638543a2408f801e003400589a512ba023c51a903f147200ac52386f51916410c5184c8b90e600ac523800f001a002c4fe8317127624c452b85a51f4131161ea83171b61023e005800f001a25740158a47134a40fc51c8c8d07b60184622841f088e023c2218a5f061a410c4db8211191630544e289c717da295c62a8945140e0e4c6e08e5f136628f44ed80d306963e3c7ee4c8b801a002c00789b710de269481f8a39191a0f6c3cf9015072637044d98a3d01a63a7450888970fbe1f846458a529d3b16940158a4704221bd4511801f137e264c49e8971188217541a58545095219cc1f28f24988b002c007800d0e7e323402f8f2702ce3a746228e13a00a28c2622c00f001a002c4d2802b148e384c62288c09d3b002c02f873f1e4e059c007800d12ba32343cf9043136e384c4a18c5514ae0e4c6e089b3147a034c2d2900b0baa3a744ed50438016003c0068c8d200b0e1c4ea4e13801e003400589a5191a0f6c0158a47069a0cd41088e13072637044d98a3d01a640141a550418056291c511801f0a8a40be2548f25a05e233a709d03f0e7e0d340068f251c26095281fcc8d001e0034005903d871a2752793c34d001a02240878f26a0771abc66d5039835600727f7cfef04a940de31b88649fdf0b7c7f74f618b563d82817ca1d003e0c6c18c88ae811f1114221808e9ec31a9c2fe4c8d801e00340058c8d13a900b60168f60a05318b44305015801e002c00689d4998b10a45e9451190de1a9c44c43db801a002c007837314ae0f6c4db8cc50a222692662ca5706e63312738c37310bd14461ba837913ce144451443db869a39c2016c029005a1db41ed4fab8b4617fa794c6631de7161c3ca4e3d90121b3c455419f833a067c44c431185a60c42609c38b020e324a527c1070c4632b204fc1db0ddd00ae04f802a80c70b7412a402b801a002c0078a57005626dc1a68061005e018c01689db1826297c80a8a4f003a3eac71e87790ebe26944d587e1000240d44d189e7071a10c41b4823704aa023416f82d714021cec3ec8c9f0f3a0f44330852c94031bcc3a383c91402272a609ca5700c200bc0168c1314a63dfc3b8885f1a460e44814844d089e0c340478ef31c9e228a609cf29083e304a794ca57103a00bc016902f1e5140d617983e91be500ae1a6802b005a0e1c1ac502f9f561d7c701834d00c2018c00587270fb22164817836906e20e4c45386091ccd40be007800d00c6095404682df05ae22ac817879c9f5701840178063005a3eaa701c3911c05304e005800d001e276c71e881d14ae0d34030805f005600b421e84471472106451a835b10da26dc5dd8a0b118a3b0c51683910ef2304a819c45b10f640c663a8960a05f196c296502d8716076423a502b90da21ea814c34d001a22944538ef3100206fc793c25506e13c961a6836906e2041c1d44a4f9e4e3c945275015801e003400588692029409e48d823ea02f0b1c80b501f83d2077c1a150178576116a80ac9db013f027c5274fa58e063e92792c02f005a3c9271ec00f001a002c71e50138952174a71ec7a11c7a26e43818a46a01f19c4435887ca017169433885d49da70f94769500787ca0d0c14c845aa00b0f4c1e5500385160f427fcc56f0e893fce4b08c751a8d3fbe16b87969fdb0a2c22483d09fd719b43754fe187d2116a7b4c20d1ed13c5e1f38f169fbf) (q (ReplayFast.packedGroup 6 0x3f2a622c37518893b4e1ba8ed287c321b41f0461d8b6a187273fc5871cfd3fde43690909c671ff4719456f812e15ba40fc86f103d3a163868e849e8f1c447a34f5390063d4a7c3c3891f0d2a0e30b8a8297af0cac5eb4f41852e3fda50ec2d71e8107fe0ff8a1c8b8f07cc2e34a5b8e12296a2bbc5090aee1432859c809171942c602d8013002200544d549e780b6004c008801513cd345668a8a6e805f02ec0174a6f80b6004400a801314dd32e602d8cb8981f004c60750af845a1cea7f8c3931fe10fee1fd8888a15b0814251873c938b27142ff50ab883e116a854c0170446293a853c33110b142964c98d62a14736bc33150a18656111c1b4509f8646041c1c2836c81db005c076509d8646293c82380171edd426e1028738a13321b41ef8fc2a12f090c137509581d20e6c1ac509387060d52848c3df10f5423e1d38862a11b0ccc42c508b8656327a633c23718cd42263b88862a10f07cc1174cb5996a1412842c6330bd5420e1468796a103090c1b4507f870e217a83ec7f3086e229283dc01703e2293a83cc01b0989277637c81df0e3d1fbe4ee87ee97c72f8c11f50779b06227283acd8f112d41ce1178354a0e31bd43a3506f86462722836c1f1045d41ae3d288ce97eb1e7c5fa506985922ed2833c17d1f09419640c8796a0c7005c0b250619132069c2fe505f87da417633d887c982f0bac60b505b8f520bc44124ea186d63a841b750598c8e21e4287879f0f29415e3af885ea0ab170c42c505381a60d2a828c0f90d6217f2827c3891bd52fc62e28bf09f67284c508899518ea3ecc2e94d038946340a826ccc92015412e43683d910f5412642b85c101de0d6a567c52b0cc5016e02d8ace975b1d8c5d6405b8c6e016a823c3590166293a822c29b08b509a61b8826906d5410e3da8884a083071c22e503f82c60f3a802c7a1200a1c7281ed03108b940be24c84c4a02b058c33450099b06225a802cbed140e21e274fc31706f236c245bc5ab1d3e1442190c8b706413f762dc8f649f67128c681887899f3142c67c850c9f431ef425c87950b0a12827c7c38106ad3e36185883a9c1f10047074f6f86da018c1b54f4d803203ba7a3c28d0f353ad61ac835503223ad2793c32506aa3c961fe83ff00d53c8e193870706b20d5439b87390322156475ac2b500d5277645d89dc87c721e443e87a707c6233a300cc19198e3c8c2fc86010fd6212c2d685af1d693c8e60c8cc720113c4e1ce839f00913b7e38b87ae9d3b25b450b4e8b8b6a3a2a74ac7070e753a2e30d85e89d07156c0ca806a8b6716c42d94e6792de21bc32381e5113215b40d180a502de0b2c46a88bd176a240c45a8f49029a0c744b84a4b9cce1a6c52f8a4b0806221a73cc64d0c8e068c0b98e949ccf22244428405149539763e0841111112b2e4e0893f15961c8271ac59f0c561b9a719c7691c2709243aa4ded8882229a6f1c80f087e22926ebc8971946067c15f8bb49ba3009c0128724944f289c54e88d69b8316dc6f68d40953f02fc73349b3953e004c00a80111365365e42b836906da06f40884d3f8a1a34fc2844d31817203c2696c19101d934ae1ac80b9149d305e1788bd28017002c60b4d218016348268ec00b1a55121e005848698f7002c63d4cdd8016365a668c00b1c650976005825c9537002c54d4cab8016378a646c00b1e991876005861c98c3002c6964c5980163472607c00b1e252f760058e8297b7002c745408580160212041c00b010500ee005803a94ef002c53b40878016021a01ec00b00792f660058e78807f002c01f4a6f801629ba53dc00b1bad1f5600587d494bf002c6304a5780163372529c00b1c69293e0058dd09497002c6554a47801634c2520c00b18b128f60058bdc9473002c607406b801601aa51ac00b17b11f0600587c09463002c5ed4a2d832a06241e64a2990de1a9c44a4a238a9614b250ec2a71f191d0e0c381648dff1f7c3ad45c7854a0a3a256c00b095915d60c481668adf15942ba44ad8fbe1f8453789aa88170d5c1ad839d045d0f6e005840a869b1ac4214889c84bf12ac25484ac813717fc2b785fc811f0e242188e5c80c30e241b7405f8c6e35fa015c10f06d500a63bf8866803f1dfc42e400f99a2306a006c709100e3dea005c00b001e0034646801f1b8228a200fcc8d001e00340058e130052002c007800d003e044c01589db0136295a017c1b7022100b641886ec8057114c19a808f14963234007800d001600bc0158a0500be26e2015cc8d011e292c19a8453005e003c006800b13aa00ac523800f001a002c016405f80c2017c19a845310ea10741a6800f001a002c5dd8e5f10d621b452f895d1346111c5f78bd71c7a058453d402f8056291c007800d00161e7c3d08a5313721fc4384802f0ed23302017c7090fe201841d487650eaa094c186859f107900a6005800f001a00a4646401f991a003c006800b003e00a681e89e6803f034c0158a47066a044c0478a4b191a0f6c0178029001e00340058453003e027c4a089e5124a171c4d283a90c6e1dac286858b0b3e097c00e401f8dfe114c64683350226095c1d4863701a600ac52383db0dfe08440478a4b08a6323419a811304ae0ea43b5801f13c2248401780290a1a162c50e825f8056291c108808f14960f6c007800d00160bcc415825f13721f7c11b8f6e803f) (ReplayFast.packedGroup 6 0x429a8facaeb16d2321c5ac51f38cce0eec44551f18e3a2e0a8f7c40500d526ae35e81b30dd112b625687e114b626aa8f6c08718d140e681c89a6a3d706f40db83d0a3d32e4c3388b749d97019c034841a959f170c5674a479d96291a8d6c0132359479e2a885570de1479617f91e3887211f23e6c40f0f9a221a8f0c5b71b8236bc33451df8fea1fdc86a518180d63e9c8c04d178b3e345a8eec31f1261476e42a8358a3b31c043b187549d63051475851d780b227643d851d5833a3ed28e9c44f0d8e22aa8e8c1030751473e1968082a39b200445251cb8c3244328e4c24706e1471e226844f00294716123836e98c71dbc63151c1871e47028e1c6c511454706227810306dd46fe271803ea37b00544dc51bb87d2117284dc4a321352eb63808baca373043c21d8370a36f138c3ad51b5871245fa8d9c431079546c685e904ea35f0b4c41f51ad802200544dd51ab8b0e07041708012a35310ec65c8323070210e486a836ca34f201c40290d4a34b1fec3fe90d4a347210441c82af0619468648a88d2a33f14ac896519d86460e0c6f5519b85e637ca8ccc4e309ca004401f5197831a076a4f6c0150022004c4f6519586460e0c868519380d6130c2f45191949e03bc032822ea31f1d541298d14a31b0aac187518b8c5e44cc2f5518984460d628c3c253089a0da288fc6bd223d4616168830ea3071e643ca8201051d46060728356a2ff092c1b6517d8c720c8c84f81071dae373c6838cb8a2f719c43254fa78812101c035429b853619926ebc5b71a820a6e331815b0a4601aa0bcc3e910d2258c5028a131fc2117472f8d470536375c0bc8fa69fd707147f5517990a61e744fa8a1ca2ef170c2e289aa99ef18f467b4cb388b632cc1a14e31880638c28bac7830c6245ce1c8886295471bc455186e6a2e3365c121803ca2df1a7468e516d83a2113c08181c2a2d7087439c51698d2e294a8b3c889110a1f2c68e516593fa1bd4640516384461cea8b0c0490a09457e2268012a2bb0a24009515b901e22928acc4430025455e1fc83f700d5177e429873b0986177c8aac88b22a71014201806aa2a3128c2f8504588620da2150c2a12089453e14083c8a10b1fd43fb80109d070374842405b80b63a0a789c05b1e253ad602d8eb49e4f016c7934a4b80b6292a791c05b1e450f6e02d83da8017016c0054d2180b6348268ec05b1a39121e02d848698f7016c63d41eb80b607aa66ec05b19b9334602d8cd084bb016c12e4a9b80b62a6a655c05b1955323602d8c8c9bcb016c6f24c5980b631625eec05b17b92f6e02d8bda8027016c009401180b6004200ac05b002929ee02d8a7a8fab016c3ea4dd980b6376252fc05b14bd295e02d8a5694a7016c52940c380b6030a523c05b148d290602d8a40947b016c51e4c0d80b6303251cc05b1471012602d8048980f016c603406b80b601aa51ac05b14691f0602d87c09463016c5184575879e0f240dc8574a29b1d9c3fd84db0eb1452e02d868d0d1201aa8a4c0e9031a063c6c288570bd5451e0c38166a28b0e3c76b514386ee0bb28a0c7050e0e275289fc05b1a3a221c159835a98d3016c00a8c68a27b22c446883191da544ee45290b706e130f602d8229187a1ce42ac8eb49e4b016c79251398562065420c5137856a0acc1ae513580b61f043cb4f8380b600547c150bd80b60db43ab90bd0ea937be6f788229c6f070471b513380b61a4c34b806aa2630cbc00b8c1f070e02cc50f512fa25e2ea44358b7ea25f21a44378b7ca25b1e6c3ca82db051d44ae02d8013002200544d151298f2a1e6438882d9051d449e02d868f0d2234746684e5d80b639744424c6180b63182892c05b09823db439a87391526156c159806a80530e8c01451238afa126c29651218036149c148511f80b6148c035868702aa1992614c76f185144760868370a237087474351198032044286cc1b721b1445e0c581daa217070488551158eba1d52889c6711b5144463b08754a21f0a143cb510d89b21832885c1b90cc944260ec86eea20f24a446751058f02210a085c10b0105440e0de80c491670c7c4595101874e391287fc1ab163d43f6151830ca1f7016c37181d714a620fa69ac2471a6943e6056814ca1ef237c678904aa1eb091413950f38c421832878c2530ea943be4b88a11113d43b60f6827a834f1ac444c81a70c0543ae287879ca1d3412c873ccf11f95439602d877d0b3e18dc43286e7074a0e8c0248d4b0a16124c69350e38a9a14ba870ce2f10f1437e597821115ed437633586630312059286dcb350f422cba86cc0bb02c9435e02d88a7217a228a86ac05b0022121a869c6f50e3943461238368a19f064420e50cd87220f440fc8254a197113486350c99012228a863c80b114943161708814a18732044fe50c180b6004c00a801113b542fe284850b0aa2131285ec1bd180d42ee5b28b3f16d62bf41f487a106ea36c285cc04704ed42de16f8c0ea16b043c3074c0f80b6303a848c03d00760dc20a1c3350285000612b8000822f223c08b4fa18e1e3e82824c5b520912a2e1978a8a9027016c0c2806a90232044046881297e7025c5f94c2781a6309a0a1c25702853bfe1ba8efe8003223c000425f804a097a69ec0371a79045e19a81169f3b21b47ce4fa18a323e824acc31712b1286e1958a1a9dcf29247734fcb90e2))))) (q (q (q (ReplayFast.packedGroup 6 0x2cbc5618b42a35f0b848d751eda1b219aa7f4c0150026492a72bc32d065e021a1e2d20b078926ae136868504da19b42518e7b17321df43b589aa9baf349c2e1841700320f0e1e1866a93572e6c9058db310f247c450243c598ea21e45cd43c3831206e40b243b99f52100c20283b900d6152c3cd426d87860f14394923304da26ac6eb81c124c21ddc25a89d49baf0f0c72b83c497633c941ad43c584da0f142db8bb11116100c20283bb1fd201aa5d8cbb1078a48ec1368dd7245e49844d584b3134e021c4dd89db23da1df43b5801d035642c2917c44304d9375e1e2923b04da0f0c4d58acf17e2375c6a08085134e021c14283bb111643045d889bb245e1e5c38490b1035600743be8c68a45f0214043924918d12ec6223826c878b09b41e189ab082e48bc80a921b17620f144508587002a021c4ea92498efa1dac40c43c58f2a1e6442983c50cd12ec61708bb10109486e331866710a60f143cd426d878609b439492331356486c73f87770382004400a89d4a4370f0c1368e578e5248cc4d58acf0eee3a0c4ea85c51cae0042741c1b9010617143324a7383061ba2136c26d13560f0c539923b0b6e486c0088e831b81486e13689ab078629cc91d921b08a212cc043848f18d1486e4d583c314e648ec35d92038b6e1994741d229244909b64d583c314e648ec2db82e105b20b4c9198e8f17622154291808509f613e474185eb2452038c0708d4100d61a8c226826d0f0608c415b9249154509b62db85eb0166038c06382dd04da222c90d83d306da0dcc59b8ba716962c847e583171fea284a894cb87174e2e949018b9084db02cc07182d305b20b7421c836d24a609b41d44a73882e48bc7478a7324a2198c73f8587205e01a48944a73882e29cc00a8669098a214c034912c9d1f0b847479128a4c72fc49268662a4c300442bf9014a4bf40544dc525d8656415280ac5c52029496e5c687e1172d49662e185c513a9495e59b8ba7022e2c827decfbd02c9495659b8b21062e0eca929c0e301c2105415b806a87870f0c3bb8b98a49f2ce45d48117164546f618b83d5076544c658e811716650f0e1e185b7226226ac8f08163249a198c91d84430d7246f2926cdaf092a021a86fd0df161d491e30b920ca48b0e0450f520d8c1e2aac86a810d09be00fa8f9c39110c145de05d81109dff0fa477f5131878647840dc92290b6e48921e1d131082e45dc1e189ab23e648bc35c924ca2ef0f0c89889ab248a48345cc832b22ee170c92351778ed61c4c6ce85c522ee276c81c89baa41b105c917925324990f0e8988417135648c433481630786491c0425131935644c420b922f249e11449068a7324a247e2906c4f9082e19a442b85c30b8a00ec01e84fb241a0db2927c41724a629cc92752538d9e198c928c5c30b8a021a927d20f249929ce00a801114e61312926c015249700444dc524988d21bc2898c417135648c4334913101122e643b580c10e86222a920c18721b148f65ce8871166544c64d59245087244c2914c0b5245144c620b92310cd2198c226808909fa13ec35182dd05c2107c25192490ed61e0c6d98b9d0d6e39ec44c8a1118ea2e6c902924107a60c8c1c38c1f22620d5c08881272479492673d84170cd213f427d86630d4613e4276841f09462e6c378818303b6059486c80b502720e3c1c287850eb61bcc92052478932216273dce7b173549163be8b98a47b02ec0889229027948c62e185c50109483623586f0a40b34a443d520383562e7a742c06700d210624d5d203135648ec0098e852462481490652318e0e1cc4918520d9d0a480c4d5923b002611248f083bb111616dc6d786630d46056c198843305a60b6420f84a3173247f491e8db31f9248343bf92411735490e4e0871ca48334a45ce8899142628444e08c750e3a21ec91fcb4307d22c6291ec4bd00d6087c15b4e85a40626ac91d8e85002548ee0e081b91a8148e61798b42a46f075c0354e859d0a481638892329d0b02244d585b7002e478491492249357480c4d58e850e0e1cc49029231002605840e086671b5e0a343cb87610ee62062918c33105ba48b61438202a40b112422580129d0b26ac901841709da4814742520b9a522e6a902c1c122b13a167a391f30cce058400982e108923a145cc877d173a2e0c5cd8b8d03562e5a7e4d205241526ae00d80171356214c39484c5082e019c7e486629357480c27c84fb24621cc49168daf246626ac00952359cda21c459c523385c20b643cb522da45a48cc0e0801319720b641968202a467199c0aa801319720b6410188570cc548c690184fb0036131420b922f00ce48b4034801305c21e545cc878318e208d2905d20b175148b6916922f838206e4333522d802e004c65c816505b219a442b8202a2bf113c8af522b865a4864075821f00d548a60c28164a44f160441f522589f617aa510c3171441488e7f38b98a4430d541ad8385222d487e5ad85a316d548762de860ca437290444552199f4e485e1c08354a42b2cac2d18b28a42713ec276860ca42305940c184fb09f21ba2907c6cf0ccd48365ce920b1132284c4e08b831b661c8458e82111609482e4348b9aa4130e5c6c25207873a0d526d9cdb3170547c64e091f0a40b21a45ce52038d72480627d91ff89f21b9a8fec70d10b147ee1218202a3f31ae433151f78e1a) (ReplayFast.packedGroup 6 0x4b4c13f84bd09f218b4472927d0b6e09b490091f91ff618b496789b71f5e215496accd71edd4b165868b25258a2d3a969c12704fe18b447280e30b6e4b4493e84bd257636bc90091f91cde02147fd427f824e13ec61c812725a213ec2628067082e13e4693826d259e09fc1b592a921b2199c33486b90b8a4a2a6d7c5b7250e47846d7808b24514b463bb8126a59f0e4c55152cd8f1a2162965cb8116062d144fe8b1aa5932ecc38e4d0986460e1c684885903ee287a963cafb167a2c4c962c7a118894afe1798d909b430d6c1aa839f01dd09fe42b86691f6e3682093c1270d0a09fc3b092bea587231476152bf84fe1dcc95f50e7a1ce2b0a960ce6d10f94afe95d81270aae19b413f8b91174e2e7c3f08ba5166e1cc43bd9257257a48645a552bd958633c446f5211a45e484458752bb84da3e2295cc10321a93b1e76388de824f221409352b790e23f2c796889482530da40948370a56b303c86a836ea56716f435b8662a563171494052af966a045c58f52ad817600ea093c12717314aae598842516894aa60df81b70ccd3cf679e8b60a54f1af4333412784fe1dcc09352a58d7a199c0d786ec9e5314a479452a1a2ba3a3a779c5291de53cb67968b48a127279c8958fcb23593ef61919092824f049c7de827f0e6213ec27c877b097e4a8490c9256a5431bc437386bd24ae48861919220a52f0ab420d52418d6e16f433292410c2526de4db8858a40347e435e92a10cc9049e7de812704fe1dec25f8fa724ad3ce635b921c936f3ce4196832f1346045c4db51f98a5247e2747c797216e3a3c40c412784fe1054398872904da13ec27c92010de21af435c818d08322a8c1538dd7070a1e5c09390b706dd4a261d881a3029d4a0642b8371181e4a0401e4fbd84da3ef436888a69f170edc7c583b2a46f21b491b5239a39e2162908c3e9164d29de1c48a76a27b44f45da4e3f830e38fa7dec27f0e621ca413686bb1f7a215c2e288ab247248443338581216e43541b84fbd8d7609fc394866509f613e437481831f794a0642b824d06e148e642b8e87246145de8d08214a07348e45804cd7816600ea13fc27f05fb4a04442427f973209fc42985b70b8a349c26284f9082e019c03484fb0f2a1e6c89682fd0d7a4a2217ec16522ba161c333427fa4fa09fc35e866509f613e466b427f85fa40e413f91288e9f1e5416d879a84ff2e6481c92a50d720bf493e826d22ee1dbc27d84bd04fe004486a8013225646b408b89b706461d3a13fc709100e4a443cb827f252e17aa952d27d0cc6480c20b5039a4fa1aec331866509f613e420b86e9035e480a7fdc011207101f65c58ffb00f940e686090b1002640e48d652a3a5220212950c08910323a8294fc08910314a760af8082a39f0cbc8e7529b8f423fda8bbc7091c96349c262841700d21e6c7db915d2259121e243824706d20dc41c79176a10b08941aa4e7383562d2217ecb9905fa4a0482142fd97320bf442985b71a4e131420b80690f2a1e6c89687f51ce6457217ed27d05fa421427d929983a6081a91bc3df076d42165cc92370fee42143fa928f8026275291bcb9909f213ec17e928f097a081c0e69236a5231c448ae8796a51f131420b80690f2a1e64388927f051d0bf693e82fca51b1c44141879a85fb1e0417e4f1f9f6e148c75086bd1a813a860aa815f252201aa17ec2fd1ce71af490047939b06237a17ecb9909f61d9c947826d1ce617ac9438529097a13e494d8f1f253210543888793251a08c403582b70de22a8c17e812702623a8294dc7f7210a31a294cc79722ba4a5c13f9292a52f01ac14780e101093c7e07580e300d63c7c4ea52958c222164086871100754a1e33192870cd139ce262841700ce01a43318669037639cc6d090d9210a1e6450e8370a527004463452919e3e020a947c32d065e2752946c067098a17ac07380eb01c20ea4945c36b06d200ec12690d4a513199c66b8164a50f06ec914474f90b21d3c1b852859b06227a243c011090e303c1b8528384222c8a940c68b1a4d49fe181883e878700440b2426d8786497413648a18d721622136c8a104da1ca43988fe684db09b493ec5570d02131293ac32524e949ee38e89bf13c220945cb5279850a1e6a450c3c31142497624c925c914309b434088a080fb2e2c5d1807d175149de3948858a4eb0cc411852738d9648725d8c3251761228613683c30aae349c39487610ee62284343806b24462e62938c2811371488e91982851caf1e5c3cd89ab8a522062450c447078726ac39487311fce0f0c91189ab0e5248cc1368557114219543ca879b0ec21dcc40c9251050649b2450c3c313561ca43bd87730132495a1e1d22313561ca4398826d11423f9c1e148a18ca222843ca43c3a44626ac394826d0aae0f0c343806b1cae171432a879b05062752937cb37158e2c8272bd2331cad0f0e2e183c29caf113c42c8e57065e31a21e1c0190a560f0a936c68700d549ae5af85a316dd49a6193832917b14996932926790fa2e92932c9ff1886225c5d35253832606541ad524b87063422922c2e11145488e4d587310e52488a235c46b0ddd486619192189d1f080c0424e7f96522d8408b8b129baf0e1468449ab935609b46eb86511d1e070434085571a4e40bc00d8e7f0029375e13686811bad48ee1919244a45f0f7c1ec8b10a3e3)) (q (ReplayFast.packedGroup 6 0x3c1a276c2850f210f163b0827d850e1a1413e43bd97222c245c38d73164109f61368f8904fa22841438557077a13142e1801909f613e420b83bf0cd61a1c832427d91420a1c2ab83bd1fce1df426285c309f240bc20b84ed077e19b413684a30cd61a1c0b0806b24f220442c4801504fa20449058fc91b662e741e2925b171a272c4f08747046e0b8c172927b104a2e127f3c2870aae22841de84c50b860efc34384170cd6006427d84f91fce41960b281af0ddd3f9e45082870aae0ef4783d02f082e1a1c7834f2996960fa459043bd877a12d49684729974a2e9c59b92bd16950ef61368f890779195e42b865719c10ef639887291fce0ef2516d25b17390ef61df82870aae09b41de806b02b6065451683cb10ae0cc4199866b249a14ac294828b010631a21dec26d050e1ca43b984b5077a2e62783c06b078f49e45cc43bda4f20a1432c8529078e33841de83cc9e0b00fc01d86129d1f19ac1e38ce10666493273dd157050a38441188e7a8f23452c3cd86590f2139ee1849157056d300e153879a97ff455c1e643bf84da3e24143868518062ffc1df82870ca21a8c336927d09322ec43a7876b173a3f2495483c51421300e3bb83be97ff1df41dfc3bf1731228634082868f230cac670464f986e28121dfc3bf09320a1c328874f17610efe143826d024e0efc2ab864f0f22131493b83331d1d1e46329914b078e338419989b8878f0cc414083d0877f0a1c13681270656194c32783d124ee0a148a58d26850f0a1c00c85c3092a12641df83c70cc50efe44586691f6e21641df8742878f09b47c483c68af3359c58543c7878e1e44143849509320c4c2bc84950b86128c5ff87830ed639ec3519287173a4aa468488a097ff12642e18779173a2ccc04c811716392ec635c86bd002922869058a1313822e0c58e8f07160920d6181847a8f231df42bcc287092a12641898b98890f2c4c1088afa878f497414343c18af2161c41f43138b863edc794874f00290a1e1898127050e09b41e083c7090e2fc4331926317fe228420b84fb0bd636749698d2c890f221409383c706260f047828669077e056c80a8487050e09b4916927710b207f43c884c500d213ec61c841c8f2313ec2f581291a590f1e1e08313024e09b41e3926324e20cc48a743c79e0a497c19883c9040236721e0c4870626049c13683c70f222fc43318665053647fc5ff816107820ac441a92cd115520d63be8529024e20d43888c03254120d63be8529010a49243cb872920c91e46442826d0f220f1c7c4826d024e3c7c18988351762405493990658e1231225d8c26d024e3c7c24383130afe36943b583bd10b120d613681271e3e121c18987290ebe3ca41de8c9e878f0c4c093826d11160f1c14d828517a90f1e13681271c220c4c5d88835007a00ec96c866925b60f1a5d8c79104da049c708848706262ec483290150cd2312438483c7878e1e6a832c65f07961dac1998c488f231df4243d06504da049c5cc84871e3e49d418987909e3f3d1c32f82fc8f231e4442a8da5202a42426d2c8550cbe36923c8d273082e49cc32f832b07a20a2c3c889d51e3e4982832cb99024e09b47089064a5b721541b84e1186623842832c487024e09b496f92da9c3349cc32f82fd1e520ef41e88285051601ac0c889d51c3249821dec333077a021483252e1a5764b7e32f83cb25bb0ccc4ea52dba02a275296cc65f17dd49d65cc83132116049a939c66907821e6a17ec33105f938660df80c4906b1b4419981631fda4982243cb991c320c4c093826d17e2198c332829b23fe14a414292d909da13ec41a8781090e0f24747c33113a9121e142816117e22ffc15884871d1e1c44624448782c249cc2434835a5b22e64093831305360a1433281610cc614a470c826d0f0a4b6c1e48ce324ea20d415b52db97e22ffc15889d50e222f6c7438012a5b3049c5cc831305360a141368bd51732049c1898bff193d4b4e0fe8128a553496c44a528386624b62938c6630cca152c0ad806aa45b3c1492f51ff8626049c14d8403111538661898e19024e47de3848d9c9ab71c346ad4e198626049c70c91e102c647dc4dc4e1997620c4c0938287098a105c034876f202a3edc331823513721ae41988c038e1a48b412780129763049c18988a18e52367232ed28316150c4e27d85c510ae09b48488857024e09b48ff86b90d7a1974601801285fb0a341e84287824e09b4192828705fa155c2f3914b1e4a38645d842fd89f609b409382870b6e17ac07180eb064a12f4792806b24e20f22143c12704da0a1c2ab8d271e4a32840b192a8850f049c13682fd25a6131427c84ed00d24b6c3be87830ed6405466f83251f124a9c6248f47102222847fd828707920fd4189824d05c54b6e093826d05fa40545cc8f4713a94a9e0b092a6a45b48b400952d980260a1c1268202a5af1aec37352d3824e09b417e901525514b3e7a3808725771e543a78818a5531cc419284bf1e4a2ec41e48ca1102649c6142927085fb0c942a584171e4a1cc41e48ca11762058c409828505024932093d2d105fa049a900d2a9022136be2db92870bd53126042808701063fea13fc1ab165d049e093876b04fd26de129836884ff049c3be812704fe123c09384f904fe18b447292d124fa3124968812704fe18b4472927d1b5e4aec96881270f06) (q (ReplayFast.packedGroup 6 0x2c245c3859f23be3c1c96f92db0fbe1fd43fb8cad25262cdc0e983df028613fc3369264995b32b473d4f0796ba2c845d288690dea2b345488a5516963ca480e8c6916da1abc35885a31e0e44f633c92c31766499a783d2f1042221a437a8e8f127e36045658937069608ec254831b01aa44f2747c869140a05e4662c4271989166e09384fb0b35239e3f584cd0e89166e0808b871722239c2cd4e47a0e208dc1b44cad886610d49494a978fea165426c8e4691cf167c47386bd0d724a4c3fb927e91cf167c8ef8fa725b64b7c18487f50fee4b8c949459b96ba2e9443486f516122b345488a550c7e2d2c978859b152e2cdc8748fcb21ce1eac5098a110cf6360402c88d3130a31a45b688e70a2e15a43f5874498d31adc65648e78dea168c4b8831f063a22d425484cb11cd2a5e2cf91df1e4a49d463486bd0d724a4c747828b0e221c3c78389d48b37166c5d28b5d0d464bc44348acd152229546348b37084a0f6490d867b0cf223449798a131422360411d92ef195a2a5a979c4250d4621a45668a911946225c3f68bb50d6232b45b652f193e22ecc78252ef937e25444f888d711a224bc5da81a5076a43b41d9521b966e0f6435188690dea2b345488a550c7e4b0495e8a0513fe15cc3f689c1258632b45b686b10b462ed44988981063e0c7428b88b11a7a12a44734c699e4a49d419292ef17e22b3c90d89d50a521c441468d73079e058463452ef935a0a145e68f07079e275432c8f46a0cb1c3c2959064a44b056c1fc91589b37452c2db8d9b01d64892975d15708624baa976c31f1a794bae195921ca5d3024c04a84608b37166c8ef4f8380223e0a973c5630e8947be90e8e3123dd4b9668e888aa5ab3e9c23c52759e4a0c9490ec3cb0792056c96c51df8f6e049c96a4f058f5a0fac7124cad8b3e187c656810f23be3c143dc9274a3530e0419184d909aa46a4545928a93f71c3c4fd4f058b7a487430784d909aa04349488f04a5c7074c6a9423b84761fb483852e18a8e1c7296fc59f25b61ee40e652db80d6075c7bd52d9850a01aa96ac7b70a461a0c2ae52d3806e00d43a4429b947a0a6a968c68520854176291855c9adf0fc482e44fb8b6e18ac27d427d894635bc13e5087854a421a662d05f19894b0e25587ab0e39345e0ec8d16a55306bc0c181daa4fb167c30f86e6a4f71a0471a52778b3e187c35b81cd24eb26b43735273821a135401f5271a3520daa92fcba1166a43dc5a4410182022e9a328d27124e50406080924924be19445cc87030f761cec5c88b9f0fc21dec58483db166e2e7c3dd8b4b207e237c212927114324b0c5905273845628f47d4527185621eec38182231a3a148c8964db581161af46da4651820219443dd8b98a4bf04043e28685110904060808ba691d719ec33c88ce82031dec080465f8cd6062466e410191d62cdc5d28773173e2c2408b8b2124be2864462810106e60e045a583d91bb5040692f8a19118a1dcc4758b37022e2c841918b0917321c0c5cf92490e5e197c930822b044644b44ea85230b8a01ac06f815906ae03141e9840902022d2c57782f3084a0dec22d525f97321c0c3b988eb166e045c590832317222e7c3f09235112e237c20f8b4b07021cbc92f526d81ee34f28cdc3d9233526ae4d58796a4c7040401d526186461cec1ac87050e0e4b5292fce5706d11cbe39787bd1d69497637d87449caf3fbc92e824d1cad424630a84f30c1d2fd649e8c751fee2fd460d4d9b8b6e03ac848495392a6284c1d8889704f2366a92ec1f91fdd49661ef8317076149360e48bd2a4931cb413e412186f204827aecb3307be2c72475c6510f3e23ac5cc87bd19ba1efc0ad832b23661dec4d6878b07a62e445cf8ba7174a2c247ae8b4a8f170f3c3c590150cd2215c2e183cf051a2752916c29b0cce215c3c583cea447496c44b51ff87ee0aa41e448eb91d619428d9d15722b30cac8d94d41a29635028a7c15b08392fee3678bfaa28311148ac503f8d0a222a171c33107a20b8c0b080129e0f0ccc81f4ef399be08ac51e4e1986560f3a328c1271e0e2e643818e190ca1197e2e1914e8ca3197c77986511d1f48cc0e092929c331c0c1988f47051a450429185290f2e0884035881902b648cc17e465fa4b2453c74789d48ca33bcc95d852b0cbe196c328852305fa38649704e8f8666058c7f38bf10cd6488c91985230a5201ac7478010a29f14ac25087950b0a4aea8a0cf47051a080c294879705be2062679ccf3112d42468a585eea0cb1354250502f8b861994331815b0a3e01aa7f3c16317e233844d64f7b935a13fe37684ff0dd50a1e4f9828704593c1e5cc87031ae620d43ba812725263dec192873b04463c1a747c1bd1d1d3dee38188351ae64a4c39d816113e62f347bd822d088a0bf27bdc2b104424b741e74f07993e170c2e280829d1f064c0624d738fee3dea4d6c68324d922863119108906b14a43fa87948f2310cc41a44fb8d0217a2276cce122950f1e65083cf05b20a421e2c1cd00d50efe8a088590e76170c11189d4850f0ac41e6412784fa1dac093426d8b8600540b0866a824f0efc143826d024e00642e184950cd606240b281af09f213ec377426d850e0efc13683c50b6e452c1e3865919c23a3c42a84ec878f0f142db827d077e0a1c8a5866b02c60f1c24c870913590f161e282870aae) (ReplayFast.packedGroup 6 0x43c8484a97a0ba32d4405880925262d2c5c88b870dea47743c28b37173e2e9443687a1209628142278a9716ba391c2de91711e360c5c5904e47996a202c4049293089e2e445c386f5138209f46c087df166e447c032878d20ca0e0c1918e46a0cb2d745d2886d17222e1c37a8b21062e216478d9065239d097e06a825ea0bb228c65a4a7394e641725f4c8530caa2fa4535505da3a641744554f1b9e362db2934c2eb0fca3642933c7d104421cea932cb3d1622273456f525998f6222c39d82b108254906114924aa4073ea433282b1030e01aa8b8c5bd0706480c8b851ed910a1f043c38667030e22223c6c8550f1a47b4134522d821e43522a1c54325c148a658c86f51635489604580891029471e66e87870d0e4892539c8090a52471c4d68a729ca32024728511f935a447c331522582aa199a32fc6fb095d0a962db865f0f7e3c341528bcc8cbf14ac567865f18d1483e1138f0ca38f14a44fa4ea398ea346c45382e1238e113c751503f914e0b8481f5203a56a040c1918268a3e306cc0de813a9d4744ac4f38ea32095436e8f8887910fa436c3d083d91691120e24187449d4700440098ea3134d2fa62918be8952f16dc34086630f0e2a5a8f2c30508e929ce2c9808b0b12483c6b084f314e520d63818834878706bc0c183c2a3bf21b492c51dd996a1aec675cceb17312fee227844d17f64a4a82ec44d2525194e0098015134d13b632984eca07f113c86046cb8d9606f4848502b83ae1bb2224c4490b3602127d1d22f205534be90185b70cca48a42f743138e1e14ac18949fb8b8627ea15dc9cf13ca1f9483882bb1049097e066825e996b04045d3429b8d1616dc4448885080234742ac854f250e3e8a080c29b02022e1a14dc29b17310ba637a82e889171f043488a3111110ba660a825f0e390a6e5c882e9173e1f848ef8b2109164774080878504ae40fc3cf87c10f860a6c697862b11ca13ec1ed8fad01c213f42598b4b18be275465a86a311be227459b841f05f934be5b687c102d61e7c5778acd1522295443a863f16ba34bc1ed8b4a9a5f034c37a85a3179e12ac3f08d2f133a272c4f090511986209415d82f1119e239c46d4d2f86ee034c4c9893d189e027c33f429b964216f435b861f053634bc59b8b4b07aa0b0281fd1dd0d0a2e441748b9f23be04043c28257024e417444583db07a6454c1608b4a9d7b3eb48f0468f8d1e454c4434be390e23ab475e448b82020ba43c291dd17c6122a756c8711d592f8e1d080470d0a076431c8d1909fe1ae435e91e521a9122e5cc91df23ba0404174878517222e7c5908b4b244a40fa160c7e10dea2c845488a55166e21c4212831711be284c5088d81126e25446618ccf091649541d880af03ce0b045f15225808e18e491692250f8148b634287e10dea049c82e84fb22a62d7459b8871062e237c5098d81126e333c2d184c724822db281fcb4b05d22e7c5c887e102021e1402391dd0d0a18e481f879f0f821f0c9168b3711be32d65098a15138236044f28cb4a45b07540ad922d032e1ae435e80d925260a2c1e78857066219a42958084a07f40fc8ee522583aa06441c7813c996b208c2c586f50fc209f465a521d8f82222a90dc871084a0f5418b8952a3f716f48b851dfa3ba449c5cc505d8b324172893d1271cb91e2e388828d0f1547761748101225126be19f87208cff01644d7867ea2e3170c2e29170a33f0a3410151618e22080a89ec18b031a0d5a704ce0924d1440e5ad81ab16bd43ee5b581ab16dd423605380d69def3bdc8ee88ae85d30ba45d3508186620f3a78ac1c11e293f9e16c83ca9ef70c0c3fb90fa9ac3198c6b086669e3f1b840ec91609e0f455c219847a9df326fc49e8ef912e13a7e6be908c94ef0e247298a8b14ed394e196908085d31e041744d4f961e3f2c58842c7a0e20b1c44b45db8bb6174c06a8d4e877b1ee41de4d9b8b6e17a26a9c3fd044a0c941aa4cad857a233a634c01b0e1e467a5edc3a11ee52f2e0c9806a906f0ccc7f39103002120be0c9835c8f170cc48fd43bd87fa0c1c1428225056d0ba61de82e917321e2c5d28101077a20bc41b879f170e2e443dc8a530f6e2f2c59b90e916962c245c889ad03ae081c31c8aef17b62c841ef8e9e97b710246a94bcb82d62c24351927b174a2d743518b37159a295496f8b4b25e2412c90d89ff0cf2310c46892f28f172e645d283bd0f3e2c240808b8717221ee452987b70f16366c590922511822f6c5a5478b82022e445c38b09195a056c4d68c690d6e1e2c9128b2104222e945a592f11e5240745e5478b864a3c943c54cad8d4631a60ad89ad1ef6063491643bd97324b441de8b9897b72ecc72f43bd877a2a5e09384fa8b371c441988bda877b166c0808b91195a31a45ae8b21174a21a45c386f516122a5c5b685a31ca6284c4e089f125860ef2729c8991e0e050c59b43bd96422e1c5c886f5159a2a4452a8a131422270446e893718ea0ef418d8d6f1ca53c1e2cf91df22ae225444c87df083e20fc96f8f1f243a0c0c5d892dc952f167c35b861f24ee2a5c37787f703a64a4a634c10116122e1c5908211174a2e445a58f29203a4bc46348bcb96ba2e9443486f5159a2a4452a8b6d0b4644f443486f51796284c66d8e8e979724fc56588dd126e0d2c254831b179539ee1998fe6995b1a8c5908ba510d2)))) (q (q (ReplayFast.packedGroup 6 0x297c8b34a47948e34cc5204a6f9006228c35d87090d8a22940e08cb90eb629bc16c879d2466153c8914e678046399a500c855140133164348cc497e737445f9495390e2254a1f1c86d07c520de0b18836878735e41e14f1f90da466a0a1c88f02852a6e3168a9a99d313346744c8d90e2323227fc32f09fd1b8e3718f1e878f0c941e3517d8b6a48328bdc5b5248d3fee00a8ffaa27f01a489f4c89864a3222000c335000108f637e823ca2e31af48e34e8383823a0a8b6c5c32561449e1c2917ca24321ac8bd5099862e4262704c8571c11112640584489bdb1b1c6f64a2d8e7e28b288fc317246d28864368a20a2371b1c8b651118b6a472a881c701222119163118644a2031c1c88d4bdd8e222f72861c70724cd366e3458d9aa1770c9c8c450b9811a448254fc88f246918263048a9e94471254511405b856a016a859c8d1119e2ed411e88ae99d721c46755069985e2b345488a55040a082c108821316122344467830b115e426c2658aef0e921d142ff80f920d133ae6758ba6a1370e8485c503f8126025423150258f763d0a11ec7e5047a1d1a7fac7e5202e1d1a77ec4270fda227241ac7b3106936f60528f8a991b109446f8efd23791f16312860f24e6183227bcc8d0f8a221451e82b1055a13dc6de4f5584523ef26a8c5af1aa13c8e1118f229187230c5634eff8c7a440227bc4f710853b060698995127e321c84d834a9a070c5c5b08d0315e53a8e31d908e9a3f109468f4d0381a60ddc6898d03213137be3a785c70f351e4e5a68ba91742435c3c98cce9b2f18ec7604d1f87b20c5c68f4d6181e63b9238dc71b069101ce7ce8073076534be8818b549a3f0ddc0698ff502f132ae2d18bf99f96293e7568a108cab0c8c2e285c31b2e195452740ef816a06140774be9862a213c5fc835695a70de457945538ab6154c42149fb95ea359c58844ff821a3dba0d7c9670d0a347c5208c010aaa4a946b040f393f603cc0d786850c6e259c27f8c39204a22123c6cad30ba51c9e18b8b1c89f71f3451e916687871de41c38727013106be0d783c31f12228c85988a305c2113c85843c3835e13ec58d81af172a06bc59883c301e61e0c08b44fb835e2e340798783035e2e4c1e18b8f01e637bc5c087a1172a2cc458184f50f1a2d1495583d921ee0bcc82587df140e282c5f489e5118a282422f858b1ea906be0798777035d13e623c847f08720c3a0d7ccab0d0213ec27c86ed18be06bc697427d84fa3c62655d11f01e627ec1e18d1b19563e2420f88a30f063a8c59c8b8916162c8c5a6903f188a20249054ea38fbe3bfc5c28b2f16022c645a1886d23363b0c694896121923a8a77fd12721861e8485d8af7164e3bfc58750bba176168c436922f0f421bd47d18df3140a27046c08937193a1d1c18b825915e9430e37a8b35243e2c1c58f8b4910da0c5c86150bb962a0c5c85d512796b64b1c594511f81e61e0c1e189fb223e4084079511fa24e493c459911f258a2e2a893d2af1745447e0d5910b822e2c6286bcba10fc22ea2854cb850fc22e2a848c08b253d1cae2ad87dc8e4f1cac3939260a0cb1f4c82ec1271e3316dc340862d0bd1394607a8f6e9c8f0c9c8544def8e061de492483870646026439785c50b861cec72b82230076307a655c5bd01e618948488bc5a1ae183254bccd7143d29ce15582ad06b5297603380690a461a0c88f8d6093f7323c07949c99bde21e2459c27f16751e3631b8cae80fb39b437a84f5195e214c2d085c50b8631240ee878d0f3e22cc0d58b0d14ba2a645b08b4f2336412c3f18a05140e270449b89e500fa4b0c18f8a0909522f142c648b39cda1bd45b58ba314a22a345648b5b1692497c874904b0fda1fac3588a05176a270449b88b30e391e361918e57183e27240de923308a1194e008865284ff09fc59a46cb92d624e2348cc71070e13d431d85c50b8642746cb865583e200f227ac3871cde0c8c68488591ede1c3c66b44f3940a38921e1c77d01e50ade15582b108f50a962db868b195503ce0798b9882bf089c15b40f381e6492465a870302be1eec728873b0ca20a944f98797077f202c6dd9292854b1c0c3dd873b241e087451e8c6913aa44b42e285232405057e07987032492477465a8ba502be215c2e185c513aa0a941e187df1012202c9498ded16122cdc4368b9f1696466c227879f0e760efc0f8836923a20dc2152c77b01e5057e0af8d1b1969057e0799249196a0f0c404880b25260a9456786650cc6057c0aa852313aa01ac1108f0c854b32d48ee80f324922e941e1880910164a4c1528b5d0fbe2cdc5a583d910da1c0c5cf8b91159a2a4452a866d10fa281450389ff127e36044f2905b09e62db42d1877b161202648cd820f16421e9c1ba83171e320d1449888d3019a1bec45a44f3996a1b2c45342a58e060a9491c43c381e61c0c5398cb481e72e64079905d196a20244058ded252504d618e92ec81e72e6482e8a9701e6170c2e289d523da28f432a87c3251903ce54b9127152e417465a880b10124a4c5c88b870dea47743c28e4716da03cc4058809026a4a4a079ca3d0f86049c0794269959e4a743324135959e199488581b7239e09a2079c68b16ba1a443368b211016202494987df089e1e3442c832f239e03cc29589fb0cd6131c27984f521b20f0c3a2813513962bbc4c98c4e9c8f) (q (ReplayFast.packedGroup 6 0x666342888511120ad41e98335082606340c8894112aa1e7c18b863712ae066479e85a3243e2cfc3f08d43022e284c77f893f1a8a2b8a4abc79f10e248f45a787bb171631148f98b0c833318dc4aa8317126226f449d829319da0c5c42e87770d6a23040cc8af892ab2cf45b08b5b10e210943f0889f143223147e6895385262bea4a0c68511120cd444282b508260634478c637040d07ae04d86bb0d721af4351902103d5219631b8866906b13dc3be86370b3e00a40248cf88e8731e473f41eb862e18fc03981eb156a2dc451f8a79167e2dbc43890e7084a0f5433c867b1f96284c508893f126e31d44a885a90b4e17347ce83b10692234c0f088b4894b2d3c6a28af283d7168c18b833503d60f7c436893112e227fc49d8a111f46424c3cf8741094a2e8c5a787a11a8a2e2c7f88af28e831df42cf8d0e8d6b2d0c6a28ae681ff0c0407f4073862e2cf45588a3b16c22d7c1ea887121ce10948748fcb0a8e284463a895100e515966308b8c887f10fc86340c18cd203043a144f7874a139e31e8864895f1df461f42c18022005416044a5949e4ada160c01313d50a4e3c18dc683d72d345b78cab175106661ea83171a8a27f456c411d8ee213dc42e40ff8efe20ea04dcd6101e62e4404d811d01fe2e7c59b863f0dea2e1c0f58ba507be2e6437e86fb108a114c18b8b6d16ba2a445668a55066a346c5d392570fc200040cc811305261e7c7fb8a0513fe24fc621903b1e6a225c2168f9b117a22c44a580cd06fe0d12149c3df05262b3c0ec83890c72011c3748e451a32164c0818cd721aa4a4419691008527168c3368687135a21f466e8227140a1cf44ca899a83330cd492b8389166e2db457791fb118629743368acf23f219940178f8710324a4c750815519b903fe37986f5170e2e644788ba70f662cdc31f81eb174a0f7c422831716ba2a445668a5516da0cd407f893b127e310c5028953207649bc6b7841f02863e6c33c8b0911a20e24185829308ee334c23e818d00d503fe37986f5170e2e644788ba70f662cdc31f81eb174a0f7c18b8b6d16ba03fc0cc8d1715dd03fe4c88995129e281407f411d8136358408e8b87148e358408e8b8701362cdc18b8b6d16ba168c5c88ba510da0f7c4988851126e27fc49d895717321c0c68d8ba710f61e7c07f41af860a089c84d419981a6321c856834881ff284c59b83df10da0c5c5488acd14aa0cd431f887b24de35bc81d89530cf23ae47cd842d053e0a5c47f80fe823b026c6b08b3701e604740d78c58823b1c5418b8b91174a21b41ef811d1a3644a208ecb5d16da168c4b8899d1212273c49888f51276264468b859f15de034c7f28c87189e0d141a48b09095619b433d8373040a41a418586ed01ee09dc0e280410239026e6b08b9101361a140cc86f50581066604d86851ac20664160cb87173209a63dd88848353284446f419981361a1443a8d61166e2d2c1ea831716da2d745c88acd14aa18fc0d48b9f17320b045d38c8b0fbe202c4049293033209a40ee84a515de034c6a283771282250c49e8f3b17da273c47d89610a8644843a28ff50cfe49b46a644a58c7207443754269959e27542e2826885832e7c59b83d5066a000416041a98d0a0f5418b85a319d624c449d859f1a8a2554373409b9ac212bc5d28b4b1ac22e445cc86fd0df61bd43798b3710da2db45ae85a315222b3452a863f094a2e7c04d80d50cf6352482f409b8dfa1bec37a886d0b46026c3d482f107c2281450389ff19ce27944a784e70bfe17e42b281a90fc243da2b2c5730aca20a20d4c1a90d6a26c44da88ff11763e4c21091bc89cf1d0482d409b90da0f5418b84e70cf2245404d893b084a33ba273c86d07aa0c5c2d18d47140a27fc4ca8ce7129e2f8445a8901125a3e2c7c9814f034a17f204dc86d07aa0c5c2d189151172233c49d893f120624a4457894f198e28147c58f931ece026c6bd44a59ac22e1c59b886d16da2d742d18b9115222b3452a80f30f6623c45d38ce92436265449f84e7094a035433d85d4894b0f5418b89150cf24af45f090e70fda1ac425244e78f66358459b80f311e22e9c90d893f16ba2b3452a8a911a3e2bbc41a831705263b4c6348b0909ce25d631c859f1c91245646788d3115e2454066834506920dd410b48f18f661fcc3a6c59f107112be6b08b4b1ac22d7459b8ba510da0c5c5b685a312e2267448489cf10a2255c49889ff126e0f545c88a91159a295431f887b1586417c3cf854717f62ef47dd8b99170e234445c88cf11a61c0c4788903125225d490d84af1af613342b9809b0e9a3e4c88f81e71f1535ee1ea886d10f62b0c2a3831723360694613c423237912be18b85a312e226744288957126226446bd8f1d09963e4c25791bd0bae108c6134bfb9ac22cdc1ea886d16ba2db42d18317126227fc43d8ac30a8e1e7c82f893714262e445cf8bfb170e46245d3842517321c0c4a95189973e0f5443685a3062e24c44ff8ac30cda24ec6a2918915dd466e35a89b1136a234445d84211f3946262cf863925ad2fee4368a91159a29543d68b9911a22fec5d388df1f961fb43588ce917692fee3f98bfb1151459e3f08be2a2431e941098c149ccf169473343e387c20f8a1dcc7bb077122de43788b68cab16f432a44ff802e13fa88ec5a5224128b640e8a2c9a670cbc88e47cd8f9a) (ReplayFast.packedGroup 6 0x2abe22184451ff52a7e158823494db0a3472b8f470f2e255429482e1103129761598234949f0ad420e4a47820e3432520c32b1e7e041c1c98ed70d9245047b7448b89161a3a51dccb906d928ce01d803d06d928be7f1887c944b056c66e4579969a15e45d049d986a60f3a4e1c5a3138503060608b5693ab1f1c6c447d980ce01943ec49b58e060c94111919e936301941158a38934f1c0c3dd8ef3133f1cec09387369337303c86a8da6852333841484957872239824aac32b06d1254e265925c928323244678043041a099a478c77104fd2116368844b114d20d661a88c08f5f35f47df469185d62092347c68f11091126224833302c63fb232ac783211d09b6295826c8893202c14584490e1e14ac3ce460186560dac86683708627226444a841f0fbe166a160c70f20a907ae1c984e6826b14ac146808281ff43ec5b240c19a5e2d8203ed02100fa2c3c0f58d610d761ae40608b31167222cc3be80fe80fb04d403e81eb870e028207fc6370b3e219c7898cf8814318dc4fb407d826a01f45a280a101822e4a050cb811ac21aec5ca86bd0d7242c435190e90f3e1e845c780a1171901f609a807d01831a144448d1d180239746b086bd070e33b432a80c080fb358435d86b90d7a1a8c03e8b71167e2dbc5b289ed21d243ec3cf8b6901431fdc07f407d9ac21aec13481eb0d721af4351807d0de6213437a86fb0dfa36cc5a18b8917162af45228a8107b2439c87484251f9619b433c867b0f3e28441898c7512a23e741d888d300b209e445a89d90f3602843d7865b134e207427a832704364a82134c86d10e22ea203ec1eb0b46358435d86b90d7a1a8c134807d256e284c50a893713ca0c7c18e82c114b22a545a68b891742435c3c98637099a132c62388b11616262c1798d670bf320ac3d1858c85834adc5088c751426339c16084fb9ce62d0a160c3871ff60f64902860105ba3f4c60f407d9ac21aec5d48b8b0c6e311c03e8b9c84d31df483f41eb9ac21aec3518b3d16c207ac27d8685110a2d6c3cf87e1155e254a0f5cd610d7a1ae416086bb16c22cf43518b5f16b234bc87487f70f3e03fe07f8690826b358435d86b90d7a1a8c5178aa516362c4c5888aa7164a0ae44388425026a213437e9229163a09a40f58b23163e3d3c1ec90e721d2350c3d486790cf6284446789511252400209acd610d762c9435e86b9154e0ae458a8b1b0d4617e458985a3154a28bc6a78a131fe204d456d45f99622358435d8b25084a21c435e86b9154e2c6c3518b19106a2c8c342888512ce1e7c6ea82b500d606342fc889f142a27944788b1f052627ea2fccb25163a410c7a7413590e2339c49b85f920a204d241acb1121d206ac3cf8741163d18068ca832306d63ebc54b92311cd109fe3818fc484d726542ea4101933a264c63a897117d62fa204dc09b0d4601cc5ae8b6d17222cdc2d186bd0d721aec9498ba7020221c4135827f0dea2e1c5cc8565173e1f8408b88951f0e284c07a899e8acb0c0c3d987f7107509fe35d8ba702022db45c886bb174e1af435c92930b461a8c13f9167173d09fe1818df70fee2e62135c07301361aec59b8b5d16da168c5c886a304d61bd437d86fd170e2e641348ba7169610941ea831715222b3452a8ba521d2439c7e585470cf6284c508893f18ea25447ce891484d72e9c5fc8b4a83330e3c8e2407381361a8c35e86b90d760664422884d00e62cc489586f50df61bf48108b2f166609a459c8b3b16522aa45198a6d164e07ac59a87e1112a284c508893f18ea09aa134c68504d109ae1f48e5f20be351c7dd8547122901ce35d86b900e609ac13f8b9484d709ac13fc637106a045c1d18dfe84d71bd45c5811d8c6e3caa039c84d0d761a8c19a80730d0a259c44283d3056a104c0c6811d04d62d5c5ca8b45256e045c509893f1a8a3884574426b909a1bd4135827e823b04748218db284d709ac31b88f11e5642a45a18d431426045c49f8e210d6909fe5ac87bb16a909ae77d8b8a80e7213442286bb0d721af4351863f00e609ac5248ac121622e545a28b9305724aac87390e9113219e433d8a1118ea25447ce91df11ae24bc7a0426b8dea18fc35186bb00e61bcc35c86bd04d609fc237c293022d09fe5b88b4f17522e2c1ea87771fe2340a135c6370dea1bcc19a877d10ce09fc237826b0f3e1ecc5cd90e9168d09ae31b877d10ce167c3a088430e6e004c155826b045911be37a8b8916862af45408a451a3e289213fd1ad17162e740f5c7b30e81066604d86bb0d721a8c0cc8b5716ce2cc45ca85a31d5a28440f5827f0aca2e4a13fcb5716ce168c41a8b3107be2e544388317126227fc7568a11158229245428b8f1fee2f8c9608d6f1f7622642a387e71d7107ae7e58b448333026c35d86b90d7a1a8c0cc8b2b242a44ac81082b916762ca419a8b2703d61a144428889056a104c0b5818d0f3e2cec5548a3314da18dc47886f1166a162c3f08d93247a1eec597882313c6277c4e08d8118861c7489088e7069a3d420f5cb2716720fa454f863703d62cd413f87e10eee22545098ea9166627dc56e870306e63b020f5c637164e2ce454f82b9155228cc53687410efa1e7c4338e5f140a27fc49b8c4306320c6c44c8393072210a456e8af71a7a18020ccc09b0d761a8c0f58685110a22240cc8a410aaa18dc378846f10c1))) (q (ReplayFast.packedGroup 6 0x4a1dfcb3721322c820b2c3bf0d7605940398d2f1d3e29bc36843bf8d762e6486486bb17320efc4514ef384561cda0cdc19b02da3ed2777c58b14113b0618b8d448da31b447f44ea38f4e3e7a750d24518fd3a7e40788a29b7748bc58746d18da236ea6d0d2531b4114260b085089d2b1f2441e48eb8e021d743a943e387c223ac1f14e7b829e0eda648cf4b19222094411853f182d371e1918dc6981b2eb41258e7323823032739c24b23b1371e0818dc69cd300dc0198fab14f1396e38091149cb34ba460b88d107ae116a4dcc011002626e23c7c0330f1d366e8258b289b2711dc23e91571f4e0ad40c6841a97872f0c2c645fb81ea17ea6bec76f1af92f064448d9b110905960b286bb24f51f76151879886bf090c1b842a5954a3abc55041658d76317c3158165016a23920b2cd930d76317c80682a50b6e1a045e08acf02ca0d7c94780830b6e3ee46c941658112202c0b280850e221f7272bc04719f111265c48ccd17250596044844902c91f76033806514d61f7429592a29c931dec8b5457d8b2615f4374812f0a091a3e3b087010d1d38f61d08e589c43088c74a4e1d8f0a384e02485069bff1dbc1384de784563c326a8cd5112e1371e1c2836a9b6b31ec035888b05621cda13bc30704ee0acc41e4da788f24a5c23e4d9b9bce406a093c72d024d364e5cc835f8c6235fc1af4d8f89ae140a6bec2490eb135ee19691fc99670c5c6594d61805e0dc26a6c37515b134b63819124908b1efc39b46cf8c62311a1afc6cf21960d7c42284471c7a266a1afc5b70d9e3e24865844f0d76228c079880910be00441af92cd21b91b3e69686cf114e111c6a64d4f873a354a6a6cd2d0d9e0a942db88a30b02198c335813f0cda229c20f80f320fe2ccc5cd8b1d1dde288269bd2cb166134b62db86811e321aec8514d219a42366a14dc5b70d160a6c4448d211a5a17ba697c6cf101934663bb8c309a1f201c7094d0d84960e4485e8dea9a07464450f4c01900e1e724dccc0f007e3d4c4dc4499873e280a096c70110a6137431284990c22218c0968048955f300480a4a6d8112020c199829094bb34dc0094a2d90d2363c44a4a258b06161c3a94a0190fa1e8491f429185220f4216ac2d505a21d5236fc6df10b91c8e16b82db0ea91b6636c885c867f2704391833f126d26ae14287b90f2d259e02f8072906f13a4374481780ce396a408c281079d128627084a08f5f2d3c76c8b0c8e27290441b465785c2205a01ec03d007e1d5a300c5810afa356a27fc7c31115122e3ab90b70ea510762c0857d0ea50b8e25f915280e701cc35d8d61088e3e2203ec77f1d4501ce0398621187201cc35b8d610c4236fc03e8c4709fd0806529879880fb01cc35b8d610aaa16f4310860f21e601f426c84d5083a204474f803f0662216410081fd23d64354221833105c60f241e882ad229d10762de8aae80fb16f435b8be90f8901ce039902100f90d8616783c8826b3124578407d8c6e32a4647807d083e18dc222844323e633b420e848b1ff61ae409a844508863fec195841f05822abc294860110a617149288361259e0a3452e8202891733b420e863723e6012403e8443088a107c3bb80a106c2122c7e48b9d0092488c5098995163a3fa42c9850d094647d2245c32b0e06327c1608fbf1a7e122c32b879f0f7e26b43d7871323591ebe35c852914491c4e4348aa70026279c7c1801d095a40d232bc7030e6e4b3c4f989aa89171c0c86089db0a520a3410187331e8d04d69058fc9026a2e545d18b4f17522c945868a2d206904d6905925b091604d2300caaf0a52214c9288c0b14da1f7c3cf813509162e545d18b4f17162c9441a8b0c891721a444b8a11142a31d44f28e25247e122c1f489fb163d122e7398b44826b2e4c5c48ba1169a2c8c41a8b0a80fb047403e808919da10742458fc9173a496c09a87af022104d6245920b0112023431b91f3065645b41b88d9d046e0b5c09a448b81120234195828b05820f440b189670246021220ec6370d0a222420291530b322a8a09acb9b14022d145c78b1b206a2c0a03ec63723e60cac676807d026a3fec35c85931cf60444300837102b64aa412a8e1d083a1ba40fe86571b3901f62aa848b0d721af45d8807d00261c4c6ce4cef8b261ba209ac6bd026933ae434889919e23892655c28b14ad322e01783d0990b21a483a4233856608ca03ec60922d901ce039807c85f70bec7834c698e060a1466e879a98c321a467940ff81fe2d9a624cae915da06ac5734a25959e2fc438192cf144a199a27dc4fb16892abe19582c1024631240b18e7b0cd614a4557496790ae4a2c9408393005d1ce60cf845c8d1f1ce4159873484db0224045826c826b0584044832b088a18041e88ce11cf60f2c08189ad205e4804041813503f236d483780670839155634289670d1e0fec20291530aaa300437686e7254e18ec0ed4437886e229a62cc447114d311658d8b25164643fc58c4c3581a60d225e9c06700ca1f72526ca4d15122b145e94bfb948a2a0455e8bd29477041c1c98a3b1dad2fe622892b497d70c04123827497d31c1c8534a419fce0f3a4ecc84310720b5418644ff8b7a0c9442c8a41070e13fc84e81f714661c14684908701de2762091c33102452cae60f8cb91909142633590e30cc912662848499217d2b8e195844321a1) (q (ReplayFast.packedGroup 6 0x1fdc01c4f5186ea084437a89bf127a2304390809f068e15142548849109e3d426b6d0ad1ad9433e0d981b106e13c3e7878878a19b1f8c97388229c03225c6428a110ce231d45bc8e0116e5432631290ad0c1d129e45884a711a1431e19283cea183214c85fc7970b021e6a72ac8051ca942c619290b10e1221642da90ad210203bc205454f90a616fc2de87970f3a153c29650b1864a0e1c1aa8357210e0f3c07785b509e942b62e085bf0105414e1f49052a14f0e2464950a590a63c941a885eb0aae17b2801c44320053fd6045808d08a12efe5df917e93071bd425484ab004e36042d2886f19861f84667893725a622540f48a1112de079432380ad0ad2260a19ec1e90dea19bc339829911a63a0448e872122ee0cf47fa4299a2421e9414c4ff583d245dc19c8ff5047d34be72e8d2f12b9428e3f08a28a1371534891509387223cfa36ac6d50071423e1e591ff031201aa7b2c62d20d217ac7b280e181c2020a5f8cacf17e2020a42dd04d22251cc619183871ede02240de825520dd0f0e314885b0c36391c3af8323213a3dbc3988607078531962e18c64a1030a348404ee18df63b82724c5bb0b72020c42984c11c9141d626b84b30a0541ae38584e30c1a1afc7f9c6111fe61832834d1332325415607586970bd534ae42b8d2a9f071c242a791231f05355e80586711aad404621a83c89f57201440380388eb710d401c4085a37e1d6c0428cb89f272e9c5b683fb16f536de2e285c3010502160e08db68107020c0424087872a3a247d38faa810b021c04280389f071e1c3a945498fe21c243db883d0a921e5276dc1550cd13b268ab843508f53aae0ec86391c793a86125876911e536865ae867116f534463fe87fb0071325e2cf86ec99131a9c5be4c8189b639f2479c70911e5303e5d28a2d174d300e151830e97b30e1476b4abb8c563db200ec639008e0072553cc030dcd28ce2d290e093db14446168f6093d725a44ff49e79ce600f41258bad180e06f41b684e3239d0b2e44a82cb1131276e1d08c9693671dec66a49a580721b1486449a39ece31ec34d84051111266e227803892bb222434d8cd0910f2d048088afe8ca7320493245758ab217a2256c89d095a22622aac7e107f512b643787e116f1102e1c38356874717a42f58559102507ce2008889074607cc1e3c68b12cd0e8e20088871112156c1d18325002e0f1c668806b191202d489f43c780ca064c20541f38802221c444855b07460c942ba82a914f601ac6d0819303e6102a1d1c3250802221c4448c3318f61f440c4925304460f1a01fc6c11d4100e60089292802b00547b3401d8b3e1e04285401594623e4a008d0d50ca600fc4f683a3235a40844f380130022005401c801d21aa303c4cd8f83146612b41c989b3134a237c4d1832b06e2107c2888897113a257443486a30aaa276a4d2c39306ea00741798a13143226544628fcd13460cac1b8841f1fc2116c4ed83d311122a6c3368c4f13d5266e1d19021072228ca1d1c6370745194e5958aa6874700540098011074647cc4d243a3807e27b40b28abb0b5640844f380130022005486a8c0f074642c44cd8c1f13462a9c439889b023a194a4dcc3170b56052c07b80c905da02c6058894291370c5c8b243fb9ec21a9c76443a3802a26e201fc62100260054008803f21aa184c36080150022004c5ec85bd157600fc86a86130d46168482a89eb007200748d684ad1136279c7558edb10c226cc55383a301a621bc08b88951346284c4ca900b0baa276c33683fa91370054008801317b216f455d91ad10de00e400e84ad007e435430986a310ae168482a89eb181e307c940836d14762a9c20f8373072226cc44d8f8301a6284c50c82f3132a231422d8fe10baa0f4c68889daa0ab186c82a505b8ee2317201cc013002a004401f80391a1718dc6854bf98d2a410a519c01500260044519832b17f141562da8bd89a171df4685502f85de1a5415a88849ccb1664732501b8d2a17aa80ac59f0a09400631586951ed93fee03282852269329e3df910e93df187c653409d93de02741374c3d864630f27f9c60b037e122a733c86f1cce22527f6c3d3201d34ce024850c807b2eb4271824b0ec61c046ef8e731a6600f41968de9220248b27f4c6e70dde300e0c781da892b016c0ca870f0e76155c24a8c0300d53f9e2dc84bb0bde016c39d4dfb9572059456a4127824e3c62279cbab09e5239631688e49a0742944ce40b3943e02cc6814b639bf62d8c5a84dfb96c637ea7f1cb4d0ce22cf27e9c76520fd0b5616a8d2490ff0f6443f4fc599c2433c1e54fb590de2dda408c33110213eae842806a9f3f1e8c8354f9391121f0c52f4f89845601aa614c24b1851277610887a117550a6660a882513ba0a6412c91769ecf221c442840314bd3d4649e8971053a0d2c18d88af07ce233a79fc76d10bd3436384876d1a193cf620e852e85cf116c22e82e724993cee3808cc1175a10ec6034f2b89ae12d42834f1d80d631ec6c44f1389a6141265ac16519692d8e2d285a316c50bfe046808905fe09d465c847496e303fc5b84f0d8436090c1394f078e021d8439a4eff8af6161c37749bb8b7216ec4dd413d81d60e7c31a914902793bee2d28b7e9a5f1a6468e46d187223f7c03946bb87d20bcc7f9845a83f707ec42b88551bbe1d5440387871f6e) (ReplayFast.packedGroup 6 0x26943f08ff1225e208c72f83e9206a28144ff8df31be22a845158a6515fe2b644ca8c430ce2034c2ec881f112e14f42148c16934b16842d28d9d1659208e7f880a1071a2b7c5a0881381a6216a3d7cff102121eec00985c5225e09a43de87b30f3e2d6c5ab8e7f15f61f8481a8b3d071a46cc6498ab3005d1d7e1c681d722ae13e2396cced15d90a2631d8c3882131eec00985c5225e09a466e816b0f661e7c5d48b2516fe042477d8b610ce20a2443c8a05132a402c069863b15e50a265bf8ba90ce22c948978ba910f2282c4628a0713ca2e8c5ca8b0d15aa2a6461c8b4f05120fa481a837505e61aec2b387e5237a47542314109964a1eec5d48b0d002644bc66e879f18621cb43168a93137630e47598b4f15b62eec1f487af0d2e281408485f1127e2b4a220cb410b4a2cf221fc43f1146229c404844100211c4e7f887770c6213040248d3f1a5917162e190cb089e2692101c2230405170e45388a5101637fa1f0ca8f1cd6020a144ca0913923cb45a7426986460e1c397907e83f711fc720847882b3343c75e41559516394c0414013a01a05640aa8b5d16da1e7c3d987bb19ba05ac0b2871302aa004c0ac8b9f196a1efc4d6824f0f7a168c5d28ba714aa2b3459b8b9101361f8459090f716963e9c0fd88951422285463a89e51d460f84468898b104633a42c641fb8d462b3c191838101bd05663df89ad19ba16f495986b703f6199429581590105037e79180df06ad093e1348e6d167107ee381832d1c0d004e009878703f60944881401383f61efc3898703049e004c3ce8a1d2205004e0fd880522e2004a127c289180107ee3d9816502aa1efc4d6871303f6020c2e18acf1762201c6bc8e7324ad07ee3818fbe82ab1efc4d68155002e17147b2896682ab1efc4d6870302aa020c2e18acf0a562ec47b280730ebe1c8c6004155849e1efc4d6871319ba1ef4381881302aa2394039875f03f621643308fa1100a45e46ef424f8f7e26b466e870317fa16dc039875f1f92199c29487871ad63aec127863703e2004c69181cf106d3f2635e86b90cb63e86008915d1801093e12791028e271c4c66e815b0f7e26b435e86b900723e84295833320053e867d092310cd13e8617e91ab181531961998c9e8e2733740ad871305fa42040ca86670a524502389ccdd02b6319419987bf17e23e84041805b032617143894fa197e24944294866b0312058c0358fa101050cce19883329b1f12d46c74fb583b218e43744ebd8072201468a4d078c3e341a74fc64d0a7214522e5c84b108e21e42e5871c831f156c23c8477031e0abc0354e7590aa0db40fe8f6e9c830b4c8c6469d8f9e130c34e855c827b04f40354e1f81d2375a67fc63510c533662d28b5a99a3428422388a7114a1b1c36290b697931924323816f090a2f22603c32b072618f40838bd91ede341c8a044ad883e310c2564a318d3e100c5188a7b11091a7e444869f19a1296e2088e1e8fa733641a1462982f20fa472040858726041c042885719fe42b2042c3930c523b8c5d784e50fa60704042885514751f4e54587d2810b18a45d784e51dc6070451d8c07065a0cbc04247d3a37e182c6f444758ed604b626e812d1ab242b423a43a78fa61dfc368862d10ce1b441d3839d14b51f4e368829b0fa641741c886d1197b18b44314bd79f021c92557c6311029296e4728f190d023af223ac47519791b4631b86d0902b0e447ef429b92ce0a6c6f2441383220ac41a98412901b037452d8d9c878f20340b28fc9247a0a6e1e389671a42222431a9153155e0a6a406cfcf1f6a2f5c40a880d1cea456c6ff4e759f9e111c7da480d914e203474f844b00712f5e73a8b9a902b3ed47e7848d01770cac2238c59114a161c912881522760b6c5eb83d1080a02ec0b34fb59f6a2e728a3c375177a0fa44ee8a04a09b351c069904c93d727ac3244aa787a2451c1e444fb89f62d322bdceff0af62a9a8e0c9611f9936ee58f8dbb15ea4afc58c4135826a2bca8dec0d31a92351a6a6c7a907d63d6256dd1ad15be353456d51ada35a0de41bb8af8a35b2c441bd8af48a9f42b48ae854ea34b20244058038a3371de462e4a9b8c5a2a6c43051938c0e21628c8c621187146265ba85a516ad45de5b985a516a945b657f85a515f545ae5928b8b16762d3c5868b951d4e226a8b3cb5516522bec5ab8b1311362cf2847c5ab16ed3d5e7ab908f1b8a266a8b2cb41084a2cb2062c0c50105423e8e68ff39bfe229a084cb3b062e2c9201dc10900753f3e599887316ed3bee77d8b6093ab2d9c3538b74858b0b145b944758c4a1dac26e8fcf0b0e3fca1b0c77313a90c3e2ad805b211d0a8e1958475061e0a8c1e4430f86560d84187513f8606478a6f6cd1b1bda44fa8a7c1d90c721bc25e8c56117a145263ef8a34a27f1b1401c44b9897201aa6afc7791abd4456186883c86530c9c1948082a21f03941c2835681bf037c04147d18fa23bca6ffc6c51bfd44060778356a1ff3e241aa50e3a15a2afa762c7030f663b1286ec01b093e44b26ffc6c700710cce19980828467092c3b48deb22fe06f485e91a50e1a092c3b48759229a00e41808beb1bfe13c4119883ca06340c42314ad3818e039c56983449a5b18c469650d5944616043cb47af969e0fa43cf87b319ba2e8c5dd8a0b118a1ebc20f90d19c22061c17e47f78fea)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xeac0428d29164102160428621164102165908a0b118a0eac58f888f188a2bd40428c3924222c4456d8dda9a532c643d08af723223e8a0cdd2af15ee223c927910b0f42066c8108fa283372bdc9578117162a2bd45528a6910e227fc5058c43129e231479a90211a5248446dd842505e633cc3f3845b08be236c5da91ad0336242c49583b3076a072c02990ec9a53045c5884ca98e120cac6ce800d01e23d1c1468601228200e48f58de8941b359c262ca0d1451093e385810c83d734a45cc824f03d62baa127c24f16b22e6469486311951093e5cc84c50b9201cc5bb8671078e093c5a3904d173234a43be907f163925d60238f0d0b3e18e44ba850d0926036c931813890371afc88847418d8642d239cc58510350b263a482c90e8913de214873888cb0e146c24437a07a21f2127cb99049e18b461c8b98849f2e641278399206e34a2127cb5910ea2e64262807316ee19c41e38d29163a1d045ce84f715d6034c21b824f1eba0c5c5178dc908c910de6e58dff086d1d064478b9909ee3c443a044f7973213dc694474197321314694879f00921df42cf87410c6e439441c8e8d1035397606e81388dab1b4c36a4e2d8616167c8824d4b8cee38b2693c1cd2265270e33889c29a171afc3618038898b2e6469484c509b6397468544c59cba34a426284d71732342e6858f21009113162628f211731131672e80491a521e7c2cf8d2717321d0431b8d0d0072352c0da91e70989349e6948e5d00922e642cf86371a1a352c69386e69cbb1e7c6948beb07222e625f5c24b229a0cbc3b38deb22fe06f401c8d1105a62fac6be84f11079390618491329c0f18e410345e58d624182232cced08c9178e21c843b00711646191927088cb2c14575837b168e2bac5828379163a2e641b9920b0f3e3adc2328e411c0d119621c843b00723adc61c83231c8239746aa84652432427423385910bc61794913855c9cbb0c8c117906d03ee307c8c981109c833f4c19180692432087c7b7848f0165381e247906f20da4272700cfa708f211dc0eb8df3861201aa454cdff115106de6f981b7002d37ce95681b702cd139630b84e50c1937c64678f9f04261c9266dccdb0fd63fe26f6d0bd06d137963b18cb49bbb188c5d74dc58d5a10a444c49db83b2276a6bdc3e9201d1c6638c8f789af31a8c377424f8c6e30741274d3f9c924492686c7651861326e89985f0966b0e1c191825116692cee1918d7b10b21c2c0414b3586d2307c599c1bd02212cc62da8be4965f39bc0414b2d83e208b2594c32f1a192c9e3b5907e961f075c86c4af780be093a56ec6af1935298e26e8f38849f047412748b38ee2217237fc7050105093e531824f091e2c9a127c8b3049e37146ff88a70dfe228a127ca6315ba2a6c3168b2f049e31c45874add9d66298a34fc69f22de3972459c48d166222cc59c8d3f14c7408467680731af22cc45968b290b4a123431b8b3b164e2b745978b3511661f8459c91f3191e2bdc56d90df16662c3c41a895d01a61e7c1e98885069619b45314d798b8a2cca6b5c7790e6d34fe6768a9a9a5b038c64f424f966a2ce4127914705262bda327c64f1775211e105884705392f660ec838b08f92a1e1278d2d17b23f3a127cb39049e05945434d2d8b8a2cec7488b371bca259a68dc573057e236a67dc22714bd33ce2148ddc98c71fa421388968dff113c3ff912a8c171a8c30586ff11292ff63b18f3b209d2f660b2923c90970c6c0668346908f211c425884f1df1129e7a4871f0e3a082c2534bc98e161c3466b4bb19fee3bac8ef4af38076054406246dd8c5e17ac7ee80dc85f71a4c89986dd05f52ba63118ee295a703c442c4acfa5a642ca553c02317910b9e1bd82e68533015c14c4a9790d2380205dc16501752a4e37a90cc951f038c94a46bb86ea1aea545c329152d29b61bb905290ff21b443f4a47865a291a193c15d14d901fe03f833284070c9c1014a678646443a4e4c5bf20d51f1685687c48b770cac80145b986462f62197cc6301c503c62dc832e81c70cb4078408381c6020a0abc157010505460a8808282bb0574041410d821a020a06cc0d90105037606e808281b7036c041416382c6020a05bc0b7010502f605e8082817302e4041432f8b76020a05ac0b5010503c61978082817f02fc0414019803203c20b3c01902cd005e00b81668223005c08849bb95c22b948078af08c132bfc3388afa8c0f3f8c5a045c189b2189c309411fa15a215c08f836b1a0e457a2bdc57b1145047e30390ad0b6a041c72389f70c12043c07a85bf0b82215c2d08aef16ba2c844dd8b37023e346c5a549bb82ca111c5338aa6823f0ddc06983d5062e0d144a18c5511f617547f5811e935b3fd422882e10a9d26960e286e89047164c26c85029027432c6f647af81ce1a5c67d475f9c060422389d19b021115e631689568213337408486971ffe1c4a134cb17022e2cb2084c1090f76004c2e2912f04d21efc66e87bd0f661e7c38187af17262df486b924f1b3a1d7c2bc89df188628a444b8b6f083e434485647af82121eec00985c5225e09a43de87b30f3e1ebc58f8b171e9e2bd45898671222633cc503841f13ca359c4128b1105ca0e346c947af8212171400987b30f3e3fc43d789a510462bb44098b78934b2dd44098ae89047004c66e816b0f761ecc3cf8703022e) (ReplayFast.packedGroup 6 0x32d21eec3dd1f15286e19192168f271be429ac31d1261112648b8216832b36dc0ca81911db614ac06241f7936e4ae41b5414181ba17b2080cb272042369408e843f00e613ec06081f7020214d444a8a13142228546c08c7512de27943c98a59152a2b445858b8916fa2e4c22482f31ace2a5c41587a30f4a158c2c689891316236c4688673028207923c9d05f1d46378c55e8b731702291481c91770ce235344158bd10c8d14d60608bf10fc246248f48b7514922b045428b810f42372c6f14101818210fc27d80731b4a33b45bc8ba10ce2439c57b83250a6a1f7c668810121620ffc1c3909d09ea421c4298a34820303040398b790b4a2e3c5c286f51742369421f8b71070e13d408088c71ca114d65d0843f21ce2bdc5c78b8519da22545168a1307a62e5c6c0840b216241c411b8a1a83ef0474060843f204213ec03986371b4a1a8c0fb8a8d14a22b245838b850e5a2de45d08b8f25e21bd41bd86a70d5a1aac33890fb1c1226b454b88db119e14d44498792952f08ec3f68427201126b63d58aeb258514d60e483ed086d07de351811d018210fc81084fb00e618dc6d282c51c1207dc4d691e916062dd45248ac1150a2e0435686ab0f42378c5028a0713fe26544f289691ace28243f488db176a26242c684ab0a6a44748c48db0935b0474060843f204201cc3f081ab16e619c43c9c4fb257a2bdc03983870f8a301c83d906f083e2a5c63083d32162482a0fbc6371c1204748108b93070e1f143c98af7180e012484e907b210e07dc83791411736164c26c8abf2162141486085591e491e4e1c38b8907561e4c5cd84c70c1a184c083810f20f626b483742c596e20b144ea86a703562df26f1c1ab0f4247a46d44ddb9b52372e78789ff12d219243d08da913fe310c5028995112a226416587e703462ed44c08db10a6e12a428a4db1a00a17640528f4899e333c48894cd98ce21a9c8734b9d8e062e72659c599097e14325cecb9d0e6d322e38190250f762e764f9873521aa1e6a58dc703204a1eec6f78735144612fc25a808d0b8e2c6a5cac25101e12d3e19988588e4f1c9c3cb425d81d20972329cd9d065639ac078828d163643043294b2583a63b2221fc637087e31c45924b0d8372005a21fc05f172a0474772877d204210fc5ce80150c6e348419a8ced1536372a21fcb0d169e0dd45d18b8b175210fc3d083e9109236c2280c3d307fe45246c842ad9b2e0e940ec847d08f23b2c156806b032a064437885011f312c6e3cb879b0b0214b2329c8171b7515ee2468ee50eee1dac57b803f1d4e194c1b98ced0c6e15ec58d465396f22e1458f8cd9191515ee32987e10af632ca329c4410ca532ce21288df022e286457a88c51db1194e5a18af916221bd410883170ca515ee1e9895d196611045a18af916220c5c2bd4dcb9df645aa6e1c6711b7b1a9c51644c5898a20aa690cd2100e536ee1e48daf888a110c01c4da592ce44ba6bfc39d1cc134ee07c80f7176d2cee6688b3a9a07340c7e841018ce204047b04c2d99e630b48284d09898e38a2668c05f24b532ce1ea8b1c835b03e40d64caf8c5a32ba59dc03f17392bae5d98da88d172cec68442c18b6e05947dc8cb306562d145f282c10d16452c344816317420a1497583cf15d60ff46224cb38d0232ca5a2c32b05822d12659c8e50c5a16dc7dc8165174636bc295808322ea4aba5f8d0d717252d162db8d9d1f722fc40b185bb0cd2370401c8e831b492c6e5a28b8f23e62c0c1798ced10ba323c3bb8b1b15b62e041088b8d12ba00541e98af7255632ca658c7f10f2d31fe254872098bb215c2f44bc18ede34ea5b4cde31fe52bae5a483e912ce2bac49f8b6922ea2c1a5b4c9670b6e1cb41bb833519da3c6434088e5018e3eb41a591e11b3a08443818b8495d7259c0b28ba316921cb41bb8335159229445468ced10ea05e420f832b15af239437fcfad1f89097637f822b04ba17b41ab84bb06511bfe1ac86ff06b9000e06b80031b791a9635286a9117920ce8518d83198520063b78cc08fff32c44b347278e4643f441e440b8646102a37fc8551fce0ca2363c7070dfd170e25d873a8aa301a43e790ae88d706ac8a38b02887f2ea45a78b8b1746451c58642db8b6a188456b403f823a00fa095c06b22661b9c2a885e8807f316421f8dff101600fc6478b1c807f0b6c0b2803f02562d8c19a82932042316421f8dff10160f1c40788010d8e2bdc2e18695178104ae62c843f1bfe202c01f8b6908d60cd431b886106e60a4c8108c59087e37fc405880f078e2004363816505b62bdc18b812b17821a54676857b84220cd46d9893122ce24ec4e68aea88d70a4c62c843f1bfe202c582443f98b218dc2bd843f10c212346bf88a708d6164c862457b98b2229c31b848d1afe171431b90c5244a33b42bd45c396d204ae3938cd0807f316431b86c110c200fc04585931a0e3bfc09591911fd100fe360803f2192457c453403f98ba1dac31b8c590ffe170c01f80388b8748940de85c28fff1b0440087ff106600e437781b318fd36163d0904a99a3482c6d98b1d211e322c5c68931137a27fc38f88c10cba2ef457c4c8b96922c1c44d8b8e98b3470c8e98dc300711b1e2e28b8285b7111c6688c59114a31fc1c986c705b51b163388ac285b737fc36282db0656322c89d4d2995ca034c5a94085963e)) (q (ReplayFast.packedGroup 6 0x2d741f1892911fa21b46b78ba70c120f7c43e8ff712a224f418b8001042e0d242e680cd014225c430e83b2842f009463a8ff70f4221b41ef887d0a8e3eec1d38951062e22e446b82ad1206245c4978971042e0b0c05781e12511028663a886d1ade0f7c43e8ff712a20c5c2e680cd12e2053c0d180a08c3b10ac2168f411cf502868ef8a2101423d02304cc7510da0f7c03e8f6b10f90e9663a886d07be21f433b8ff70a8e0e9c4a88317074a1ad22e7c29523bd0b0e43683df062e0ecc88f82c30529129631a85cf083e12922e7cc7510da0f7c2e7807d10fa3fdc0b28b9f1b421e845c38b990e0613045fa44a580fa18245a58c7510da0f7c2e7887d02ca2dec33b8ff70a8e0e9c52a8b9f1f76235c49788b911de403c6d0866d12a224f418b8373203a0ddc57780030c3a0d2425286b5855a25c231acc750b9e01f430481651fee2e7c3d08b8717321c0c5a5879f12a2477c5108279027e1e5c3cd88091016288c01c8bf506ee446c577460980fa204c5cc460790063e522e7c07d17321fcc62c44a582ca01f45bd85ab16d9121e23b8ecb1b2511265c88b9912e21ecc37a8b8688832a4452a8bb6874b190c2d981e1223d01f601f807c855b0a7c8d080fc851315fc3cc407d80fa00a45c58c7505124a6c5d142899b9210fa03ec28902ca00a403e893d07be0c5c316843f16c218ec63c84a4851301f40148c7507be00fc5bf900f0c5a2d8203ec02912ae00fc21f4029855a0a24014862d00fa31d45a48ff70f422d0c4ab8116851300a403e82ad074a0a245a143a5805201f4156862d127a372457c8c5b14850ab62478028851318b445940a180ea053a014c0a1005201cc156828920462d52144c2ad014200a4039893d18ea4a6c5ad87651b2e3c44570828906f22bea156c0a1005201cc63a82ad253624f41c6831707be217c3b2876d0e5a3f9458342ad814200a4039838d20ae0cd443287650eda442a050c02900e601f449e8c7507be0c5c59e80a125362d243b2863710ce0dcc1a280d319da2b7a050c0730e7e24f463a83df16863bd43808ff70f3e1cdc1028dab06e60282014c07d18ea21d40148607158d00a61c6802885130f7c18b834518360cd45218ef1090d00a663a802905120f7c82b83a525363adc63a886d07be2d6c1568a51151a19c42208880874b31d48078b54851324f463a8289074a365c82b876516e64a6c5bc428996a60f7c18b8ae51a523f941a28aff06e63cfa014c07d127a0f7c18b802908922d4c5b98b4105122b947f28e0315fd1126014807d066a0eac2248b3d16aa3dfc4478742889331d41ef900e805331d41ef802916ae403c5ba44418f561eb41d38951127a21b41ef83171d5a0a7437b87171d623e2c7ad9106805301f443683df062e06ac37a897116c611041568b5316f211248b686210051112649e89bf0422173c1a442ad98ea16945ad8ac70b4a2d8c4a8893d10da0f7c43a8317066a0eac3218621076600a420f84870c120ab46d5837915c101f64a88c7510da0c5c72f84251eee1e7c8ef8a2104f2112431a871503d601f432086b516ae01cc37a8bd116a51ad618b8c751eee397c3cf8951084a477c13c84490c6a1c540f5807d127a27f451081730a8e3e741d388870c7e1ad45158f84910f31d47bb8e5f0f3e254421291df04f2112431a871503d6190451084530d6a1c5449e886d062e0cd41d588871a6e190c74c46b588921dfc618407d88a624f463a83df062e17246a2900f00fa01cc320c709196101f649e8c7507be21d4443807d137518d6224881d18ea3ddc4a88425144205cc72f8547062e3e741d3893d0c6a30ec48346358892114c19a837306ea190435a8afb15b62c0431a90888d6b31d47bb8e5f08920ddc40e8951084a28840b98547062e3e7403e8a271fad1906229893d07be0c5c320807d1c061ad2320c37508a60cd456d8b010c7622ca224cc751eee25442128a2102e6397c2a391df062e3e741d3893d10da0f7c2248023014a235c46988cf122e24bc47688fd180e257c5de86411b560ddc06b86c50b9a053c03a8f4112e119060f08641042d257e5ad8d450e5919067bb8173084a0cd41d58257255e3b0c14a895f00ea1fa4621814f0c82350a603cc751cbe3ddc2a38951084a28840b983171f3a0e9c1ef886d127a477c224802311a623b446b8917119e0294063866d0b9236e406b837718360784000821701fa1e845468d5116d511261a2834906ea0ddc01281e10e5a235c5de8448874f24f463a886d07be0c5c0498095074e2ac45668c07155a32f472f84251eee31843cf845f0cda2b244af8bbd18862af45628cd10e06031c1a2834906ea08146b58aa0997b00fc56a4c61980e2ab41d38ab1159a0254049893d18ea0f7c18b84251eee117c336895f18863184550877f19a2031c1a28373197933466dc8ab50a22239455c4c6180e201bc036804f009601344fe8375157a306c1028ec51499301e56683a7091e2ac25e8c64312e12c9e3b48f8c874f31d4563893d0ce22ae456683a701a633b454e43a78b9201cc038806f00da013c025804d07be0c5c1a2834906e62c9c54e863b1faa2fec10883a715412c9e2e4807307be0c5c1bc8d4515422ab463c83a796520e9a07ec71701f92bae18181d91ee611f402d91ae958342b479b40638646427c0318ed6952b003401c4a458eba) (q (ReplayFast.packedGroup 6 0x23cc11b823112420e9c554832b0e1210c48ac8acd0ffe0e3464983a59c7e06da0ffc92512ca0dd481f41f583ea01f455282ed0e1201c4037806d009e012c0268f0917f60e9439181fe874b0a9c1e982ed012a024c4798237143a08c44928965074a2b5483e8aad06ea118a1d2c2ed00fe2b441e988f3046e08c44908c750e122b343ff8ab91c4a403c3cf8ca9156107d63f88aa500fe2b44176870900e201bc036804f009601342248bfb077207d422c83a5046111661e980950126248449283a712ca2aa452b8a35083e0fe4556837508b10ee6026804f00da01bc038804b05da11245fd807f15a20bd44798c09093608dc19982311552000c49041f5809a013c036806f00e2012c176844917f61fc4552807f15a21c240fa8237046224841d38aa9079e30243cb8a5302b63e0a118c211012a024413041f585da23ca03ecaa50e12095c038806f00da013c025804d13e60ee45fd8231046a2a7c0fa81f1056601f46588ac880fb01fc56882ed0e12025404b87a1159a1d546ef87df100e209c00889e313c230dc03e8aad20222aa2224c7b30c810ee608e8acc80ff112455e870905da1eec03f87d10772297c66f43b9a04a2c6c4d3865080ff095c1768449157a1c243dd8735204a2a9464589f30c7e392c3cb879b1bf61fc4403854b000200e455486850d7a01fc1dc91ee88930bb45668e711a5e11221dbc2ed0e120254048896312ca248c4f283b688930bb45668c3f155a0ecc56487150e12095c04a8097154a0a944908925124624f44b289e313fa40fc4168f4b15520f4c3cf87df1ff6222c3a98795147a426a1dbcf4b18ce09921d9c48d15990e9611b88f2872f0a9c52f42ed8ed62b32161c10f234d0ab625985ec852f2df47148b6e842f029c5d3420d8e063bca0f0c3231f1d068e1078239199615c4267414f83a61b943fb883e81fb0e5c7b940cf819e19dc33a88d6819f21f443c83ed0f56235a057c06b22663292053c293087d02864de89ff0e3e21ec10283d3240d026e30f8a62800701f42528003174d01d63158206800731d403e809b1fee21b41ef887d0a8e000c14f802501fa0e9c4a88317169610948ef8a2103c205cc46b89d7014225c4321807481430a7c76f409b81fa026c0018025074e254463a886d07be3fdc43e829f0a8e028405391df03c23f6463a8ff710da0f7c43e854700060a7c01283a711a601f45488317055a0e9403a8970814f000c0128c751fee21b41ef887d0a8e0a7c1d3809b014222e44a688ef00fa044c229893d062e050c156837f068a25c42e6908c8143254449e886d07be21d418b8335075605ac0b98e2b07660dcc0ec841f1b4d01d60018c751fee0a7c43683df10fa151c1d3802511ae24bc45c890312a20c5c7c580af029e01d40d185ce813703f403e8b9f000603f403e83a710da0f7c18b80a701362bbc63a820504222e1c49e8fe506f20bb406780a1041a220433a8b7b17321ecc30e420d8f3e085a050c211170e08345488025040a31d47b480a11f0a241c44040a19dc22e447848b98813701f404d8875066a0eac58483890141085e7a18b98814f01f405387811611029e03e800304221dcc5c3409b8b2e026c03e808b0006009407e83a718ea21b41ef8ff710fa1e7c2a3829f014e2dec33b8b99120e1fdc108883f06162c22053c79f148a32d472581ea8137165c001820500fa24f463a886d07be21d418b833507562bbc0538b5d01a63f941a28b0906e60c2c138884304961e7c243888106ce3684683809a814f01f4001886d062e165c10280a7161208445c382170d72161c35f8b7b10722db42d5897108921bcc51242178b2e085c726873d0612130c899902b00d5029e2cb830b014d085e3e487d5226640aa06bc639026d029e42087f51731028618585e3090e38b2016c5971c9a2104727805b0059000e49e831707be0d2401180fd074e31d44368ff710fa151c0be80030e2a241c49e831707be0d2463a886d10fa05f47fb8dab094a01f44a882971f3a0edc0d180a5014219c461a814f1202252c5d38425014d028603e80a116b9029e0a1837e8143085c63a8ff70f3e000c03e8b990e062ada001c93d062e0f7c1a48c7510da21f40be866d1fee151c10b80c7004636ac252807d074e25440f580030b9a029c05080d702320de45488ba7170e2d7458482bd1d422e4416183b31d721fac7c2863f081a3e4a161c6431f09028663a886d07be21f47fb8547094a0e9c4a8831711d223bc47e88b9057a0a5c7ce8b8b076e10b4321814e800724f418b83df069231d4436887d02fa3fdc2a3802300fa0e9c4b8800301922a445c38d991959000e18b893d07be0d2403e8b8718ea21b41ef887d02fa3fdc2a38023074e254418b82bd053a22e446b890311de24bc0018f8b0ce2028210bc0fd00fa2e7a07ec07d074e254449e8c7510da0f7c18b8ff710fa3eec3cf85470f42085c2e486090cee03f46d58349004622e446b88ef125e000c1bc8b99170e2c2438189b281fb18244a88c7507be01f4252881d10da3eec43e8ff70a8e0e9c33b802511ae24bc1618643122e0c5c19a83ab12e203f412b92568c3b1c0c4cf460987560cd463a807d094a20747fb879f0f4221b41ef887d042e17242a38fbb074e24f418b8a5516f62e645c392570e06379439b820520ce0d2210bcc75074e01f452a84a5103a) (ReplayFast.packedGroup 6 0x169443487a11bb509f6194885701d20ab2131c59f22122bac685424f83b2381a093cf150ddd037e19480de824313743b7838918522efc6ac824e806f0e244f340359a22463a018c031152100ce21e8b68806300c402f8a848063049c53c8a910e7e00d401b80330de61bd45448a810e2600c43a587df02422a643f0827c8243229445192330da900ce54892d313a6249c018803306b22a440938c6f14f100ce5488a69024e32dc53c403193a6249c0938a7915221cfc01a8031006629a46af8a650242098c1028d87070e31cc84e4121824e29e45488d5f06e6217c1e188608067274c4e888fb077229d4548812714f200c40198eed1c06298453280d302410ee64938a91024e29e401a80311dd231cc3b8877906e62a345328d71071a29c21dbc6bf15d10ece1c78a46874f08a47de877504523e9c3e384bf0e7909f682d8a8c801708a4005873c824f09f453e85ab024e1cfc01a8033006e2a441d386031342273c665874b15021f7c544875f007e2a643f0874d151909f654881270e7e09f21d1c0730c5a348213ecc3100e5049e39f8035006e2a440938a810dea332c4e589d1137e25ac1d18a75076609f453e43b3952200dc01a81271502332c4e8896b006616ac30183a78d4e00fc053412795221dc45468779006a00cc01b803f087e1f843a589d112d60e8c53a812714fa16ac3538602874717cc734435994ca3f6c1bc8ced14c1050642987070e0a050204bc4851d2502563b38d2505a631da049c323049646741c18c57217a2f241ab4091851a0a140ae81530a4201aa038c08b1b7501be5bc848d16f501b68918a6a809f32245b7404d940236a2025c6791d35004e026804b009e01b40378071159a0d64773809115a2004c55c8dfb00e640341d983a280272b3431b8acd007e2b5404a8acd00262a843bf8092812b2b3400991731541024e0498ac881230244566801322ea2a82049c3a7156a01b4037804d00e2012c0278359012a3b9a048c091155a2b340098f1115410246036806f009a01c4025804f012e2ac404880d301250246566848d15920244049ca9d19da2b32048cacd06b201cc55c83a7156a01b4037804d00e2012c0278ee70122024c1bb812511ea00fc62190a315a90e9e566801315420e446368acc87472fec0d58ac886b3004c550909315990bfe310881485db1a4c0f742a99c923db20abc15700d50a9e15483a2835f07641c486390ef63aac0238e45035e040c659806b0322064c17f80390b263a347da42a589b2411c306821b215907d60ff81f4851f1dd46694265865e2ff2118c77b187907fe84a821b01e107d60749095044a462a0f9c0e309663172009c0131599046e1959044802732f408d8ad1091a2b240fa8aad002601b4037804d00e2012c0278ee70fc207cc7a58abd13be310c46f89a3155107d6036806f009a01c4025804f023607d456841f380da01bc02680710096013c0098ee702362b442468ac90fc23d2c4ef8c4313c6360449189c104ae1c54661823703e62a94152811711820dd4554879f1c462ab20f9c1f320de2aa420f8871112d025e5528d2f149902563f08095012e13120fac3db1499046e036806f009a01c4025804f00263b9c12b887502362b240fa8aa5007e2b5408081ab1a322af20fac63702362b240fa8abd0eee07fc102823113d223144fb8373071a2ab41f4903e84632b2404a8097105a20ac3cf8f43167507fe08d8ac903ea2af43bb833500da01bc02680710096013c0098ee704ae025404b81ff1246278c416882b0f3e2cec3f08ad502ca2e720ffcf3306e6218a0fac06d00de0134038804b009e004c7738095012e08443d08c9d184a20b208dc11b095e2ab208dc11b06e60dec0ff411b83ea2a940098257023640fc97483d307b2107c55483251aaa41bc0f88255011a0b5c6dd411b83ea258c49188f9154a025404880931e660994102823706460e1c60f835901ea031c08d81ff89ce2a720fac257066a0dd41f4903f12c6248c1528ac507d20dd481f896312463b141028f32802701c4037806d009e012c0268013149901fe25985e880fb0adc116401385da004c03e8c2b159901f65668aad05da01f41b9837b10c618ec54e407d80263f4c5648aad05da01fc5688709076e40fc97483d307b2107c5548e1106460f842058ea901de3282009c07f15a20254038806f00da013c0258097009a07d4564801317f61e84416807f15a22a940fa8ac9009a013c036806f00e2012c0098bfb04221e841768709012a02444f189e1124630dc1d38eaf04c22ab45548373046e377c2f18954802701f403f8ad1154a0bb43848095012607fc1e98acd051e1cdc11882a70f3e004c66e8755143a2ae41fc886b155a21ec1ba903083ff07fc566828f83ea2b2403e807f15a20bb43848095012e0a3c39b87df10061e7c0098ad5157220a44f08c75222630c4558428f80fa0bb4384873700263e0c3ce41ff83ea2b24552807f15a20bb43848095012608c43aa81ff155a0fa41ba83b708c508c603e82ed0e12390a0ffc70905da1c8c03e81f903fe0a148ac8231100a1e2485b873d02ba054c25c42318e121d4c1188cdd02ae054c270803884631cf43ca84930a96058c89141ff83f2211414741f580fa07d47848abc83eb07d4552807f15a20bb4479823704620ee455683e903fd0ee603f8ad105da)))) (q (q (ReplayFast.packedGroup 6 0x4744aa88bb1d661a2c0cd49558c5a205445dc48f22ea2c2c01f811d17122ea45c988bb225e2d3454b806f0dea2fc47598af114b22594666820f12aa2dbc473895311620fea4b2cba9172644bc54b8ba105e62fc44e78d81142a278c40f8dc51ace20ac2e787a31d4925562da803f175204743188eb322ea2c2c5a68ba105e6012445d912f17e2131c55586a3112a28544f28d671056482c2c58e63151d252e0bb89278b1a01644c748bb973600fc8ba8f1909661a0447285b7165e2d1492747ff838232e20cdc11d007e2ea40cd8b9b065632a43848bd3149e2b4c3ff828d1ad1026e04d8072917349047b745bf83e209522cac4470b35163e38285bf157d15de1bd81ca88cf061c0db4415819a035445d44138b7600e2205c4df1bf90f1e1c4832f049646c20a0c4c102822ada1ccc8530bd50aae1c7926306d90a4e26d85950a1509d6023838f052601ac2bb84b304e6090c9318e5c84e709cc1558274852712f42c7850c84d31e044ba40958ece1fe404a91a2830b00fc037c955103a06142058caf00dd06160c280a7052609a2037ceb315ca01bc0c28af7078e029c1498aff023a2dcc5a0916506f62ddc4ae83988817061414980a7103a09a440e806f052622e4080439996fa0f644a6406f80de102c2098caf0731104e58b8955030a2bdc0538293103a045a205c92700df0f4c2058185014e45945a08af705262bfc08e8b7300de33b41798ae506f6116c4b1893f13fa2c5c6978b76881706141e98293023a1054191838708ce104c1588a1f20da31c4310840a88cf2d040538b7d030a45941e3829315fe04745b9846716f225341bd8cf715c9119e1c38fd300ba33dc84e418592962df42338b4105262bfc08e8b73078e061458b914712ab12345bc446792aa0f4c1498aff023a2dcc0c28b170422252c5be80a707ee119c5bc87a109e60dcc1bc8ae5023610c48c28bd888cf25548ab8b7708ce2594236903692cb1edc2ce883f0fee074c6414467a2ae1edc21a843308ce1fdc4afc83f0b2e1674592803892ab12340c28b1712962df41e3829315fe04745b98b79228e2d041d2c38d192610c41d29158830b0e1c0c2494d8f420bcc8194185a05204741498b77064a061450f8e6f18da231a0c2c11d05262ddc0c283ff06a633dc7a68d2b169e1c2484e4185864a0d5c1aa9087218e01c40778185002e059c06d494b802a2dda1e3c0a7078e44bc00a8e9092831f9c30e492787b62dda492ce4721c523e6383870111f1245e3808d9c82131c0c0848652922b02fc63242cd864a3e5a0f6c1e903da0b32483c609123a08fa21fc32d087d13f6071810d1edd0e7e843879c827b0e7c67f84bd09fa04f2480c7e1141923ee369911091f31c149318e7491eb0c8c23248ef888e35845f748ed810617aa474c70911d10976074825d217603c2345c68b166a03c2474c8050f3917b62f885ed14f6430c07841ff90ae07fa46dc0651d2a0aac51c48d79f12486246ac44d1335234e429916301e123462e78ea4919f341468890f1007114263b98f7489db18cc2f843bb96762e621a8c7050e0e036a148c32b052200e2136c1b9030e0eec831413386a204cc2db826d0a561c3c7db914b050a49e415a8f6286a304cc00d816101120cac148c44505210c9e0f58878826705840998d41066606562228ce0826704cc19985b7038206fc27681951f6d04ce2db8333011614240e084ed1f6e14bc033816107a20c9c0fc8e370b6e05848f085ef037e0704099835106dd04ce2db816123c217a42f781bf038203b4099836e832b05841e58ce10a460bf40ca806a897716dc25d8c6523c10b161b6836b046e0b12348c7e50d2122f61469160858b107c162439987323c4481b81009177189c25248b992ba2dda45ac5cf094922ce58181ab16010b169429070819f2dc435382c516f1004e00980ce8883004c22046a58026241a018c03100261a92458c031002634ea457c0131be1129e0098031094d22b600980311a3510be0188013085d22960188013154d18a600980310c510a660098298867b00c4009833c9147004c7cf48878062004c7a848818062004c73347ef802600c43f748678062004c74042e78062004c173485f80623962422c03119210f8e00983e28f1f004c3c748438062004c48a482780262b3a404c01323ad1fd600989408fe700c40098c168fa300c40098d1e8eff00c477b425f802600c412f467f802619fa174c01300620ba21f9c01307e51de601880131d1d1ace00980310d651dc601880131989176e00980310bb51db601880131d6105e6009803102f11d7e0188d988e9b00c40098e788b6700c42d9456f806215ba3a1c0131a7902a600980a88e2f00c47a2471380623d2235ac03100263e6a328c01300623ae2321c0131f09002601880088c8300c4458463b8062004c7674635806222d2313c031115d187601880131769182601880131179173e009803111b5161e0188013117515c6018801311a901ee018801300f5139e00988b880b3004c02c44b98026234a257c01311a1129600988ce890f00c445644858b0e1b5a190c0310641116631c8e12887f0db45998368887b44cc206440b983e41bc6768b3287871e0428141598ede1c240ac426383b2189c1318206877341e41174359836e1842167c2cf180509f6319827d24110ab600980310ce2) (q (ReplayFast.packedGroup 6 0x67622d819d08c5121630f8484804300840128266895b07641c283f5086211e2242c4dd0ece35644e490ad021a1842237c35123b502d605a801488d71dcc260862b0b3e0aa4286822700910b6e63d80e70bd90aa63b984c10c56167c89982a91a650a268a98fa919f640920edc3b3215904761c0859d0b2e178c700410986162f6a07fc33510ea00fc053846f0c5a02d424684fb12ae045c57b84bb02122d1a05ac11d016a2e04237862d007e029c43491f308d612345c740b5891a158c01f80a70af6045c57b811d08de0cd443a80b510a616dc0788653051a2f4c5278d68816b11bc2b1803f014e15ec08b8af710ea047416d80ff051200fc237862d023a029c2bd811715ee158c16d832b1cd6048c6ce81db014e21d407f8163019e02d20edc32b066a21d462f85bb019e12b42f580dd01c23f14222803903b633ba144cd9d02460cac735803f014e0fa4316833510ea1a8c05a85bb095a17ac2f48b4501c23f1425e841f088a01ac6758039090a0a143cf8288895b19b489986811eee338425689fe816b21a409f8163016a06141cc85ab0cda27ac7bb42db807e029c08b8af70c5a0cd42da881b02460cac3a087c51cd600e451d8a8f0b763eb420682db0db115ee8ba846e8ac711bc8ba8b8d007e029c08e81eb1cbe28144e08b8311822c1225dc62d0d023c642db84bb1fba2fa40b144d1891a2d6a24ccdc5103e173a237c03f009a21d42378715091a0302237c04d074b04745aa43a385e2353218ac6a7055904ee6788510810b1e5c87e883e80bf0744081813a809b0474246803f009a2bdc053846f0b92017c43a803f0c6e0e9402680a715ee1344042405f90ea172401f8637074a013457b8da5014e017c9088315188a2c6458f8b11162a1dac3d0842510c643a41b986a7129a06143688af4862b21d42e4803f0c6e0e94026805f24222bdc0378655007e029c18a881518910c5601f80a7058a00fc053887509310b1618b87d106ee009c6898a3e80bf21d42e4803f0c6e0e940268f1100be01be57b8117014d0136810804c80bf00fc02f8c44809b21d42e4803f0c6e0c5424683a512ce06143388da5014e0b141d1804d140a26542b1865500de06122b1c03f10ea134640a8c448933205427d406f807e21d4037881516e101be33888750b9200fc6d280a70d4e313c0378b2918910e8e01f80a716d62c7c6768aed1692313c6648f76858b00fc05388750b920c542468637074a259c0c286711b4a126462284fb058a33b41d14499807e21d42e48315091a18dc1d28967030a19c479083a3065612621d1cadb163e0e8c5a44499807e029c2e48967030a19c42d288751b4a01344ff8c4312d211d43538511145201bc3238649083e1f7c384850f027e1e541e58bd3149d11d658a8b6515fa451c59f43a5988e04021d1c03f014e3ddc1f48a05132a24fc1d18c4f14da2d941088afc87471cb456c89dd15cd0c566df863723e60c52193c38d08620e941b5836907f206dc17e85bb04a90c562e4847510ea172414b8967030a19c401f8da5014e31148c884fb1eee281449f82c519da2bb45c28b07042229b2162cf7713fe310c50389e511660bcc23586bb170242a421484271ace207c2e7882b0f4e3a9214bc637007e311c6df8100833703bc840416f9c220a3458683ce814b04fc8ac409b814a05bc0a6406f96763634193401599da013c31b885d0f060054582804f091a01bc00a8b9680df123400a8b3b0c6e30e4647885d0f061ddc02f803f014e2e345a38b83163a44c441a879f1ecd005631b8c39191e21743c1886100be0e8c01f80a7002a2a6c2bd404f891a013c31291f3009e066c23a819b007e0404591811d171219745d08b0b16be013c04d806f0b4a18946d28ba914b22e4c5f88117022a26fc14e8f7122423d7c2548415110e30e45a641158dea272c4f08a1119b608ec44a88970d5a10bc2e78d6705e626242fc404f8336259c027406d933a339c4c98a131ac617542548880809f408401f8ba9009e2dbc08a8b4d007e01bc5d4819b1b4a04747e58a2911322ce43ef8bf11676107c594832b06261dac3848101093243c426b806d1a2a205c0f6c15d079504565a68b6f174200fc5d48a13142a339c4f28297022a1f9c266856317262e6c5948ecd1615045608e8b8903362d7c5b7803f00de284c4ca81ed1b4a49ac5d4804f0232339c14b84c7142a27944e08b4d1742296408a84af0f4a0bc41628b930ed60c542688977131212642c6882889331f7c67a8b3a862b27040cd8b5f023a0c545c44115823a2e240cd8b5f16de00fc0378a13132a07b46d2926b1752013c08c8ce7052e28544f289c1174225e408a87a5058a134418ac4a90dee1c72162cba11752296486b8299106507b6255866f1ac50466508896f1426265433985d502de192208ac97916de00fc0378ba91426339c7b080f5052e28644628a15169a013c0cd926b174236945af811d1712296408a82c515e104562528995185a03dc3f9861d0ebe1fa4213893703da219c2eb8119022a1182162c9c1007e066c9358da516be04745c483930c7a0b145c984d1102a126425486f70cba1c82162cba90dea435c49b8315058922ee6e282cb0c391b7e12188bc8c3725540e5419b891a22ec0cd861b102a066c45d8eb3009202060408bdf0ed61b7a0cdc48f033525562b8890e8337) (ReplayFast.packedGroup 6 0x151c33681c700261d6c173892f03ba1fac13d8745076a13243b6416f87b2109443688b3129a0bcc5c0845b21523b1a099c38700df346400a803f014e004457b9211255e03fc507837300de21b457a8b11163210944a640ff802a21d401f80ff188904b614283c9079a21541999279179a126c1ac41238ab615d2059c5ab0d9617f2027c54b0bdd0046027801101661a045a240b380220a6c195804f01660e341c9838715ae02cc1c380110726013c09984430072048c7d688e482471a046e040b380220a6c02789f90c62218c3be9064802300fc00880148143020454f84ff04690206388833080bb16d41958e6b02460432008c0a7009e18b4247801100ba34340508081070e283a040cb85102a2d0c5c1822d009e0cac5f285b501010286196804e80bb017468c804e80bb013c24780ff0022017458c40118e2a013c43a80e1014e21bc0598011014204b40b78d0d19da2c1c3458b1f0c9e08b6027879f195207aa0b7c87501661c54027848f016a05bc2468c4482df0174027412d8e2a013c247862d102a007c05a8c451a9e2e5c899816e8143004405380b30e2a013c247862d10ea0384437832b103a06ac3d0812d102a02d44ea8c451a9e44cc0b78db32032310c050416f865639ac2f6821b0dbd04b63d080a70356207400880b30e2a013c247887501c221bc2e4812d16ce22cc05a89d51492283462283bb09ea03c40548312825b1e8438a804f091e18b4070886f0656020434584651c3e03a41e983fd040a2f5c89991508103207443a80e110de013c195847501020eec6548be517a603c4527816e810328a45088a1518ea279472f89fa802302cc38a8875091a013c31685b50e82123c6769175103601240088081088602d4622906f16560b5c23340b38e2a013c247862d10ea029c4308c7106e60e445888af901fe08446868b490f4213cc1e980b301e22d1c6548e1121022f4c58640b386562f945a3404f910e013c0268255045a02cc1938b12816708b41178967114e04b444482ff06560e1c3988835223224540594327809e114c07f422d910e013c12a845312ce229c0968889009a0bfc57d80e110d61c241938fd30fe226ac3b28b1321e21d4c116830d1d8a15245aa91230f2a1e7c3274327809e013457d886b16b60c9c1c38b13228e0e92193c76b10c908be1c98a03072600fc443804f04aa259c453812d111201345a882ff15f60384435832b1ede03d408192630e1e216424f8497064e1fdc4d588f10f2a2d54117879f0f6e193c75a8b12864f013c0268b57014e21ac2aa8b5a84ab259c4538887009e013417f832b167a0c9c443804f009a2cf41c68a03110e013c0268b3d071a324c08d843112ce229c096888905fe0cac01785bb07a209545f28eb7017e0b3c88c81b108f904b601f8887009e013409688b9167904b601f88a7110e013c02684530c4222f4096838719da1404060870312491406443804f08a6188445e832b009a229c0968ced16b60bfc57d838705e6259c070886b17ca1c243e28fd51a562d548438500825b114c589812d016922f60268c1d18e203fc58948b9871a013c026812d156636fc06048a7910e013c0268b589113231c7dc42ff85fe221e43a801485ff372417f4881903e22ea17fce03009e013401f9093018104b63b582ff0259217657b8b3680ff29ec03f45818f361e5c2c08dba906b0c8c1b6907b1edd20c638890828d771d0c18d86ba8da70e141918d1d14ce43fa1a8c7070e020d449318385117117062dc88d5020e1b4c2e041b7864a0e142238a6717de06dc1b545c38e0a170a3a5c31b0c690186384824b1caa178c827806101c6043c8d391b68e8f1d1c3a586fb099d20a61c0832306d1203e85687d9851a43023e2c3230e1234048568251051a39546dd4783850a297a0edc1db15d1171e2e38f0a84bb185c83441858c5e0e1412e40e1830a2dea03fc0f100fe038204ac59f01291dde06e808307511d6e078807f0bd91b6680f89068da30a2c3818a5688cf0cac6dd846707a11aee2d789708a3b0e2c19581f6851f0c2c14741578b3e1dcc41c409185160a1404880390a3a42e40ab446988661d6a176c7ab095d07be19180870d2604740f786e705da11a4729868f81e231f42f642ed8646021c185847706aa178c10d83c101e215d213ec1d90c5e0bb47d3827c87c73cd42e783e288df1dec114846f187919764d889d88caf1dec3818d3e8ca7190481340bb8b8a367c05d88a7101e37fa14fc82b104a0a7c2a084ae85ef24cc17b447388e211cc1ae46158dfa18d2198c331233d17768568614865b1c0419685dd065e2162196c7610e0213043298323065a3b72329c7010bba21622f0cd111cb517762ee862b09821a3c64d45dd9c92130434787611a46194c59691031bc2215c3808cd50bba19742f080e70252337446a86568bc3215c3b0870119aa3924260868f1a46194c59691030bba19742f089f301e203b47d68191079e22243ec880310ba495a32ec4c10faa20c40738d328cab0d9c85e4653898203c41118d228c7b08743b190f48c4b1fc441e40e181e217a42f584bd01c201aa2f6c0f111d90b2637a8ccb0592241a020c6f50fc2284c50a89c1124636044f2872104ce333c41584a3008238122bdc4ab095226fc44391210829158e1918be4828318cc0a041cd8faa073225dc679095d))) (q (ReplayFast.packedGroup 6 0x198c1e588570cc91c663198cde8e0f1e4401c47058b3e22fa36fc7750616074c6698ec88937126c7e346d78d46199236ac4bf1a391b3e1b089b123010f46199803914ba1c8c1e843018bfa1192124c7630e021ff412483010eb220f427487348d9b0f4c1ea8f5504691b2e3838dcc87a3058c1e845c38b86058a364c4011c1e3254077835706b60e0c84346bd85f60da2333c6670c4200e235cc767055114261bc822e82d306ec0b4444b846a0dcc17f844b05ad133e0a288b488d7132c2548d02855313746ac8ac0847b133c4bc897d0c8208f42c34141855213fc3ea8140855311ac15487c90a111ade33885a518ea25bc82c46a98e6a1cec3bd89f289bf1b54087810d0c1a137c01c45e18b4a38bc80743659972178201fc76706461a841b68369229a0d940de87010e162f2401c8a8b06ae110c5f5803f0f963a12350c70d04a237b2346c8250a8220aa01fc3831d4200fc5f5913700d61f6c2088092854b187c68582a500710b7684f82dd0b711a2e0ea86370dd1076e68581da8af7333c6c190a28a0b08743c5425b8c72011c282825b0b32164c04e91530a8d0406381810080db1a9c0364027804e15ea028c05300a105be427816e8d13213438c42a388620a8a24cc57f093106b60e381ac81e720c4079436586c60d92194c705065102ee22380ba89cb1afc272468780ca31a231fc63f0dad1a1631f86a0802f18fc00b41678c7e059a334c63f118d14c631f85308a5b18fc29641698c7e05a2070c66901c1199633280e08d074a74070416382c60382292c52501c11a0634480e08cd71a3407046598cb203820adc15b01c105860b080e08cc31984070465b8cb6038228fc51f01c1199e36680e08cc71af407046558d720382326c6b701c118de34380e08c671a1407046318d060382316c68101c114a629480e08c431b24070451b8a360382295c52b01c1148e29180e08bfb36dc07045bd8b7a03822dbc5b701c117b643a80b5177915f643a80b510f90a6643a80b51a8d01b62d5806c80a3014414c402180421fd20d1c007034505be424816e858b0f54162429f90de22ea012c025053d129e6e884a685470e2c151454590d63c3a24cc6390af9105643788808233169408c427590de12620f7c39503dd06de3198274835b1aa40d640af8c5602ba0b2c165036d0d961b286548047008c20a42ab81c60aaa281c0e315e5025e2a2809680c70e14031445988b2140a2c8c95b1161163e4378dc484d30e1413445798e123af22bac85321b90fee43783fa8ab7009c43345559a1645ea1a8c4391a690ca619483508a3b178c28e40bb949602ea205c70f08150a4e3b38292878f1dbc1e34549870608c22a3c32b1b7513962da84e48a030e042c8418f80b6063a27fc6330f5d13ee3b08d8e89eb187c41144d18ff6320224bc7611e55123e3158e64891b1c24687446f8e1230021cdc39b08dd02461468090841b1efc10642038e0e080a23ac4b504b5119e688844a84e7011c3b78272888345143ff844088cb198c07043b38cce0382188c66b01c10b86121836e84e7092c1978bc104e60c446f542d9820e0ecc8568ae91bba342c123819908820b64170885501c6126c3ce444b8ed2092c8ec8cc1046721541194441820e0e3c1b643cd8e0a1c1c08643bf90e222621dac2d306e1004600887768753004422043a580221ca21cec011181d0e4e00883be8723004470e438d80223c6a1c3c0111e510d660089128869f004492a4331802249ba193c01124ad0bfe008901c828700440a142fb80220ea216bc01116110b060088a54853700445a5429780222e7a141c01116d909560088b5c846b0044590422f80222bba116c011172107f60088b8683db00443c2416f8c8e192c0d290f882bb220c5d989f0827b1e0472b41358f02011c31c8cf882671c1424b873a816b004405a80e110d62e92080c32b0036112c2c780991b8e125c39d82291fde42841a788ee81ff0ccc0f640f38f2e02443ca40cf8da222a2060cdff1c2d02d60b280a710d2085a053c011174901ce437864c80df1fe462c404d80222e6201fc24b065e1c046f640298b6a36741958029018a057401c844306d60dc48e482d71b7600fc30c860e807f004401c8617081a0bec85283a880530cac0fe914106e100468108010803f0594070401580ca039452d401380de3f32008c015009a004c008802916260e7479f8637002a013443a803f003e35fc0604029802200540268013167a424c05a4011802a0134009801115ee2cf457d8073162600fc053802912c23f3426840738026005443a8297002a004c01f887500e63f4c0804073802600540268b3d19da0e1c5a8803f00222bdc053842500e620d407080f513d9004e24680130d9e004c0678aaf01fd033e2bc801280df1f8476340138c5a005443a803f014e004468c806f00260dcc50784fb019e22cc1bd81350646387c23280e922720ac409e85f0819f1cb41bd8b06802701bc68c862d00222bdc00a886d10ea00fc0538133141e218c27d84250026225c91188990fbe1a8c07980cf0b6a43cc6088e09242613545458e8b0e2244cc349821f05063ad43cb4013802a21d401f80a71a3204cc50784fb00222bdc0b78b07170a2e3c978886d152e1bd4528872d07b21094316806f1426284450c8d8118ea254446292052096436c22e82c101c2) (q (ReplayFast.packedGroup 6 0x9542d181fd052e0a6c2c78511053e01ec2e7841f123e232419584bd100208d416b82f304220dd434f89211da23c0c021823702261af234fc2c1137e24f414e884b0e2631fc1d4469d8a46157234ac2ef10de0c9444b841f1c62297c25e465390561a344a542ef880218cc38c82ef243a1e240ad90c685df100419286330e3248743e1815b05de290471b8655007117ae2de8bb88bbf0c7418f865284e70c94139445588aa407a1e7c989079d144e6a285128af70c942008cdf0f061602126c32b049909b631987c9054e4b94208840f0a4644b442c8663076643641368de88a8f0b5c289c2d9045d10fe856888b14be1a6c10f904888431c24319843f0842198c32a8ffb076200e4202815b051629043ce852b066513b62de82950a5634b2264c15b00d512f619584010d92299c90e4421900e201424c84208967228c42244998cc600e2249c8450fe61e94220c927105510fe319870908423fec1774421900e201401c81610766148c3c39154880721c454343cf91460f3a1eec5a51e010f3e2c687f310590ede3588cf31f962a1a1d8c7c110c10bbe31982ef0a4614ac8a9806b03f2056c84042ef98160c0216dc7030f76219c31982a70e9e148c8a942d38c9a18cc2de82950cca148c0ad915324390a9e319888a849b35b401e8251049a37a214ac64d0c6616f423242738b721b22126c369020e0bea10cd051045d07e62fe877c82630814812412986321d2a076c8730292309a073c4c90a26238a06ec4211d2d02ee18b85b30eda24b41ee84b8800b0014244874c814304fc5f3407f8a460384038c86d02c21fda009c4ed0d2a004c7ab82ef017640bc44285c51baa01ac3eb819119f9004e0098bf90099004e00980710d2a185c2da85e9175e124c0718741076e00e454180dd049a04a42218ee3088213b4193407180262a0c30b85b50e82445c276869f0d2a17a4063807100fe20dc306407f8d460a6c10b8235045e21744378377062e0f542128c99068901c62da807080271a54276862b03e6039c42980f100fe13042f890c3002613fc16d925900d6177c2cc81f10d3a04a424c9140802718ac34a807f098217c432b832d01ce03c40f984ed05f63eb4076843f032207e41e7829b042e0a5c11a822d05ae004c42e407f81ce03c42db85a109da085c14b8235050607f443786a700fe028442e8327062e04bc42b822c814307f427682970d2a151c50989c1009a04c4116857b10661bd42638237014202041c7825b039f0814706407f8506039c2db82170d4e21bc0fe84ed046a0a5c14d82c101e20774117837700fe217418b83d5084a3f2c4dc88b71426284450c86f7127e2544462863506860ec422d892d05d60a5203fc1fd0506085c27680e701e2006c2db86950c56151c50989c1009a01fc14685f1094612f48a9888b243a1e7c0e790d3045904c62768251014204be1c7827281cf1a5431581f309da406c2f484b300e22174193829b042e08d4141831710e20f54212812f01ce0374023838f015e0864169412f846a031c1178fad06ee0d1449d8c430a221b5c44c40718d2a18ac2f484b3097a406c80081f322a6222c4088a3101ce037440684030bd60a9c03882b3055e164c32a84650dd2126c098812f0a16425c0f648118bd212cc25e807f1f5a100a2a3c6a710de28a418983ba854f222c15385468ff316d430b86c11171100e8a983330bd63394445407f9f5a1fe40c8840301da01fa3fcd21d2102019403f469f8b6e1a54541864d1f5a1992300c52d0f39073e140852d10b2073c0cb802f037237a2140c60111d101c6140881100e2005a325c849109e192a292c5250ff113b634f804c82d303a42764029864618647358b2f151e043426c8029018a05a4307468f8d1e01aa45ccbc50c1d13b625e84ec83ff16d407881ff116b090c21f451f8a3e020a169c2431ca60db413781bd05a61142459c24f1c822f62458c251087d17ae3eb806b14f617ac0c8888a914f14a423248898e061c4483948878c621d647d383090f72053c23f42718f0209c2441c5230f3522063388a3290fb0fd43e4800d08d200e40b08ca090db056c4368bdd02c521b6295870f0f2921ae3d682130e3d1c363868d748caf195c0264659850a49e4234865917fd202e2948468860b0a2c4058796843b0874122808082bf0c141fb828502bd21a638181d910ce11a443483f723c921a60ec87590e9e148c8ab863d00d51d3e3a78f47007217f4331846490cf14a43438f470ff921968ab80fe90c71fa44a047c98e1220143e4486190c21e5223ac1d90c7211d2430c52300d5216601c915d08dd215e37a87e11d7d18f60ad9081032e17f406c852b01c111d60238e451c7a18f466b84d708e920d6023877b0b2618e47228e8d1c4d208e28d8464902b1c0468247ff80d6056c33247fd8eb217f43fdc5290ff3195423247f587ee0fe483447cb8a4611923e4c5290f291f160ad80e08f5f18b42db8aba8f0b132c313477f8c6a2632180c63306010f3630f83cc8bbb37a42ee46cd936e48b41b546118d9a3b021e6c77b0d9642b430883cd1c1604323bec1630cc9197665d859f0ee619723bbcae90e82465c37546058d86181437445358a6a1dfa3b5c06900ca1a123b2c7010eba233a3acc6310c6e01aa16fc30305be20fa398c6630e5b074c64b47298b2e1954376472382c2) (ReplayFast.packedGroup 6 0x36044f2804106e6002419382d705e60dec6b3882b0d1a08bc3cf8079045a1bd44a9820f11ce25c42c6831f0efd01e619187090ac609b43348a1f01b615d424f840f1bde0d52004c29711be28544f28a131b02270450881fd0582095c02a822d0dea330c4a9805111ce25c4756831d063e189c00489111312247c10a823f182a0bac2fc40558e121dbc125832f1bd9010614b829b0042217400a88df1432231450a89e50506004c12a85a303fa0b04201804d00aa010403c819880ab0a5c42e88df1432231450a89e5142225bc21281fd0582100c16b82f31ace20ac22d81770f3e1e941e98441054e222c35785611841010614b829b11be28644628a131b02284414182550b4607f41608257008208b437a8cc312a6177c4b8404184ae339c4ca89c1053610941418255052e0b04384876f049604bc3ab81df098e3f44357861d0b9e015200ac283052e0a6c010804d00261f7c3f087e70fd208b438480411426285450c89e5118a01ec1b9866f046a20042b182d706f608bc00a87c1226a1e541369087093e19a406d8dd680f7339c4ca8709053621742128283002609540fe82970582200419382d706460bcc22d817707a601ec0ef8385002a0d54843913480f7173c1e788a30a7e20b2020c04d052e1f8411687090fbe0a6c42e84250a2218cc03d866f046a0104208880114ce0b5c040c37b045d01ee14b87e90fce0a6c1db8609123a21747e586a3084a14443f087df0c6601341168709052e0a6c400832705ae158c191804105e617f420881dd1ab60944120875514fe13bc37481c5219e4884230820512c6248c78140559226168c0ba88a310be015c255871d0bae1c9437c8713019a0852020c7c1076201a49724021809a004c160829b052e09540fe82830b460084049823500aa284c5088a15143227046c089e5118a01ec11686f5199a330c4a988e7098e08dc0408199015621bc14e838d02320c6c31c8641123608fc17982110081020611a81fd0536004c1b9837705fe08bc16b804704b6027425184170e421c74102879f01021e6c38782aa81570b041418d81045a0a6c11a86f511ce0a5c6618237199a131c4e0912119ce24fc0098255033202ac4248f1705de110417282f305ae077c1c7804704b6073c13741df84aa0a0c2d1821881570b046c08283045a1bd4473819912a6330c4e091210b460a74055838d08520c6c320891b047e0bcc329407b850600840498055046a004c0fe804d08420a6c12a82830b462844437829d02c60464089873f1426248c14b807b00f204bc16b82f304223c0c13382410086233448f411985061a9c4378a1319ce24fc4ca8255045e3d8408c80d3190e03dc04f855a82c70a6c1bb82ff0a7208ba03dca19118a28544f28a1319ce0a0c12a829705360b0403d84291c2a08bc09782d705e628340bb816280f70b0414d829705061a9c437807b04a9066621382eb02ee20940b1c7a5088101ee50a89e5142626541ee81190925015611a801304aa168c0fe829705360b040268a29084208b437a81df06e60ddc17f822f05ae18e4023805f00aa157c35788e7099a36bc01c89d1033225ac2fd4055809a28a41b98639008e017c03d82ff084218cc1a6801300aa272c6668cc3098e08dc483825b03ba105c2fe830101c21f1432a81630f821c3c95d4055869a28a44df893d03d2212402a407b8c7218cc15c8efd00721a8c2c985290d16229c18087c10fb10156890837300f6173c177891f131201541f380d50b1a0d24102820b0f1608fc2fe8cc31b02278c41582e508ae09bc44e82470d46229c01c41e998c602aa0efca29084208b437a85a303be1abc2668d8a83bf0b045148421045a07a44248875097a25844e589e119860cac0ef842705d6405c0bb83e50881077e424834d1452173c259889d083e38c40ef89c7128a3c5c4518d67104a115448341df8b9e262437a863322420bbc02a816b0b1a1f04035882b0b32148c2ae82f30946241c0ef87208967173c42488910cfe0f3c2598057132e2fb4177467f9e2e312c0ba44bd8dea0d3451489bf132624f48908f1705de0bac22089e31b02254c25e84ab0f461c7225ec67f17c2209a220c68d08810bbe30e85cf095e228c25590d283d31bd41a68a290b46318c56e85cf0c1202ac4e589e112a604a4498899112763c5c25940ab8c3a260430486f50b4626fc14e89710d7604a42548dad1209024e010801304aa0a0c2d181fd052e0b041d5804d066a0bbc34a886f0d4e284c50a8ce71b022794049822d1986254c42b81e9064202ac7b0429f8e86187405689811d3d024e200829705361c242bd879f1ace0b5c3b780928043004c14181fd052e0eac02687df0fc21f9c3f4822d0e1210847fd8a5f053e12f411a80210cdf0bfc1bac80105ad008612a82830b46284c437823511ba28644628ce71246270414b87e1045a1fa43ef829b06ea10a470a880105ae0bcc1088f5f02ee3c0c010891904810dd650a89e5142225bc509899505061a9c437829704aa168c14d82c102320dd229cc12f05ad12f602682830fbe0a5c3f087e70fd208b421087091ff6297c14f8a1513ca28444b78a1319ce2654009825503fa0a6c200921d02d6100435385a305820eac1ba8e1514ce08ba1bac86f0fd21f9c43185cf11fe0f3c255866f0a72026c2ec429f8d4e21bc11687090026))))) (q (q (q (ReplayFast.packedGroup 6 0x16f457442158fe21c243b38e7d11e6135c12880e30bfa2f9204fc64d0b7a183a037c06f090a027a0fbc0b5184507ce0ee82d682eb19342f5415187f205d204fc00102a20b0414d80a703fa08d412a822f042e0a0c1f487d106ee034c42e809f0f3e013475087f123ee0b5c4188d770bfa250c62a900a813f02d4069837707d2397c7e18a0506320c6c4ca893f189e321c04f867b0ab507a60008b9a82a30004053823504aa08bc14180d3009a1c243f884d11cfa1d9c2cf85e3098e135c47990f1107209442bc8a53007605440e981c30d46270c33141dd86160e240bb8466839f05843988ce10eb102d605a800180020f6c026419b829e11ea0ccc38b04c502065088080816721bc35380b282ef074c21d847c82eb11a423d414b8e0619642948686828b126c3e2413985ba16fc84f41338bc607da098c7510bb904562de8667022904662958310822b229c3328161007102e61d08474813b175c45780cd0ebd020643784530d4e179428882cb083e10bc827811680f707cc1e391b517920e6203cc54b0a59000602b800080c73b8430a897080af17140264021a48208a409980b8802b12a42ad862705e20f5c0ce83ce801316944c980088027091c1b6400992de175404d81e48003004c000829b042e095402687b500421f340fe823500c608b437a800910ba100c18b83d5002a015c2d2889b10a20b5c4a2851280af187c03c40158f9a08d442e8317084a100c11686f50f6a0a0c1c685a31426226c16b8057002901e631985bd0c9a1ddc44640218f6a0082018c4a90ab618d43b6867300620792010c885004218ca02bc86f0d4e227c3ef859f0f0220e2010c7cd0f6a292c3818c33110a015c6ea802114bd018e3da87f10e121e5c02bd043072e2572010c2b1217e1e6c24a852c802b18cc821400b82c2198c332400994960006004800100ae01343dd8703001600540108326802b1eec381800b09da1dec04080148017002c02b8063013242b421f86d51c41015e30f87611392038c02b40638da6018c3e784bf1c41005681283cd002a37bc26a84d91baa14b2010c021212201e49198d9d101e206203cc08105b61eec30f80791f52384452f869b215a04b203cc70322a6101425f8551002e0bf202bc76109ba35646b64015911633ec39b40018012004c0008373002a01343dd870300ae0a6c10b829704aa21741168403084a1f8444b8a13142a286449f89e5118a01e419382350ef6184436590250e6a08bc11384b50c72011c78e926301b204e203cc7bb06e6002c16b837b05e608bc41586d30b16019c34c84bf243a3e94710855d07a60d4c290845f24c6071406b400b8ef649047aa819118f6002a000c00900260a6c10b829704aa0a0c2d1801510ba10940268057045a1f8446f8a131422285450c893f13ca231403c807b046a0f5418b80011b563ab464690070296121a03dc7e10e06217421282c10e2a21d42a482d705e624040bb868d0542202203cc7bb10ba18cc153805107a6347411a8079064d005600982550506168c14b821705360b04004871510ea01343dd870305b60054040857b0d4e08b416b823500421f8485182f31202284c50884c5127e36044b7854112a602742c6855f0ac22064039813f0b75015e03d8056813b262c4c6898702523b4c3d840818e061eec3bd8d89051101ee38187bb0ec23c1c81284bf096a37bc20e852c80f336ac3bd813080af18cc3dd8051054e1c0c3b08f07204a36d425a8def031a038c5f285fd0cb63564275883680a3166425f869c80431c0c3dd8ffb0f2e297c35482e31f51005600487030f7615ec3b08f07204a12fc25a915305120ccc4f985808013004c02680090be6187c160829b042e0a5c12a81fd002a010411687e10dea009c11a807b00ae21bc2d2885d11be284c50a89c11b0224dc4f28cc3046e014484f80810041009e14d837705fe151a00ac1fd0026095414b821705360b0402680090c3e17cc020822d0fc21bd400a840310ba237c5098a11142a27046c089e5199e330c263823700a2024c2d28ead126e08d484f802104ae0bcc0f680491bea20aa010c31f0b4a1f8446f8a131b02330c6678a19118a28544f28a1112de270419e809c802b07f4020822d0dea095414b82c107560b4c43785a500ae08d400a893710ae24c44f18a130d561ab44de893b18c63c5c010401590de1bd43f08319002a0454013821118a5005618d83190b4a21bc16082d705b208bc06980151986272c4e78d81137e264c50a89e30b1e207c6318021075219cc03c401586360c642d287e10232284c5088a15143227044ca8d8112de27944629121199e0cf405585d9002a241c3568982823321bc2c7881f18c6241a02bc32b0082187c200827300ae36bc6ec86bf1a0e18340838363215a066c1ab409d81560274356814903c902ae43786ab0ad2191a04ec31f063a241c11e82eb091211040a2864a812716f4326860c80f716f432682950c1e14ac7dc810c8083010403d88071a1501ee02082c313dd0106384804080af09cc02b84431a1501e625485d880af0cac1398445088600e4683859309b2041c1b18589054a105c1c8404189ba356c7d890ad1a162ee2004c009042d00862e782ef00ae0f3a00ac2eb202e0f9c2204009809a004c010840305820a6c14b825503fa0a0c42e85a3002a237c5098a11142a) (ReplayFast.packedGroup 6 0xc4a19dc0b524d10ce605a838c866f02d46b7431180020d62180c0b5069d0be605a8f8a85e3000474241a7816a069a176c0b521c10bae05a905e85d302d46c842e3816a401216dc0b51f650b6605a903485a702d47dd42c9816a40ea0f2c0b503c90b1e05a8bba815302d405442c3816a33a215ec0b519450ae60008a6a856b02d448442af816a24e2156c0b5126d0aae05a8850854f02d449842a1800234e214ec0b511290a5605a8896852702d43244289816a191a053c001014d0a06000841a84e7000420c426f80021f6a136c0b510f1099e05a887a80ff16d403f807108d21884133426b8f5a0bb2100ce2d22d20802070c5b700e201fc40580e080ff01fc038915717fe0f2c142833300d614ac33580e080ff1a043db807e84cf14a4188406f80de45a471642018c5637e494c87f680871fdc41c883b0b2e010a02ec0010c2e0cac3a0881b0fee00e42dd844305160f2402e8e6b102e061c04f852d0401098605a85ab0b5a16bc31686411c6a1ad4635414f80de44cc34987b9061209840a78ec90fed09862cf8d2700dd049e68b824f116644cc2f187b906120f0204ec62b0ece167c04e817f22660ad415788411a22074c093425f995603020acc0230c5a16dc0ac42418f922a520acc00b02b108fe30b876913921fc417a848d0e1a4664685810b0c1d08e63b4879f03d61fc47c6417f8ece02742cf8f7d226505f60be817f069508ce2cb815183ae05420fbc7f10e12167c3b38726813b1d9c315824f2532012468882931bee010e18180388047000402181fd00460d6414b8001016a029c12a801f0ce208b437a87a1046a401443c8a051382265464e825f0002029c00f900b04a9008e01181f7006602740fbc04302c608d204ec04303ee02741b9832702360cac0268be504a217f20fbc1fd04aa010c04e8001042e0dcc14b8235014e0b0416b8327055a0de464986a7045e041c1414023800202d405381fd046a010c14b8023009a181c38488030536451c1ba409d8712015402640238002085c0fe80a700860a5c3d08255046a0b040fb896113c22844011829b070e17b42798a050416084c4e08995013a089e05a8c6302f2012a04ec717013a19ec06a81250bb20c6c2548640813b12ec04e4179816a13da04ec4af094e12ac06685d8804707f412a8043052e008c10b404b816a18744318a370cf9008e00080a7046a1e8401182c1009628144ca893f02f221741c98c1b018e034c117809d04be19146b1828282f30004053808f02f20b5c1e989dc813b02d433d8679127e26544e087a11836426412f85cd013a0cfa025c001016a029c3d0929b10f621741e9817880471694338911310b628144e089950096174c254825f17561c7c1f786f9004507de00081fd014e010c14b8255046a0b0405a8c751d461e8443c8d6f137e172c49e8993044e1a2404e4179809a47dc2fe8e11051a0a048a0406d871208cc1e34027804e0132022c30b1bf20e240bb8271048e090c85b8d0b215a4432021cf5700da08b412a823503fa085c022837302f2010c2d085a30b4a0a0c30f864d0e82024c04f8ee309aa1364117810d00720ddc7d784390535010e00080b50dea08d40538931137a21ac00080b5014e095437a89311322012c49d89ff137a25c44e58921046a207402181f70baa19b411c83870e3621ea11cc3730dea093c117837905ae1e047168df906161e7c3ef871f1c3641c2021c0010dea029c16080d501a603341a084af0e42232c49a89490ba2156c0218f7706fe08ec11c82f904c105e60bc822c846f02d46ab4179800202d419b833b06720c6c18c884f0dea09540538c5102f2156c3d68f8105d1067e6fc87f7009905e600080b5109e0cec12080a6808b01b412a8217045a08d40fe823f046e000411a80a704ce000405a80a70dea066411a81250582011414d838702f216a42d384b90c6a211c10589cb14220d0c66d893f0ef1066633c89ac82f302d437a8971126224dc4e58a11137a27fc0bc8cdb25861dc2092c0b507e219ec06a8a2e808b000405a861f0be6167c37a80a7058206642d285a90b4e193493e8d170dde19b411781c5135a034c25784b9119625e431a884711ee272c09281a30089066600080b50dea029c1608971126223dc4e58a11137a24ec66d823d258612bc465861d033e066411780d3139a04941088044846f000410b823503fa029c11b82678f5a096e1f7821309e508de00080b503fa08b437a80a7046a213c1138a11042e272c66d831b063208fc16082370536096c25484ab0ab6008c3bc867b04d5096e00081fd046a08b437a823705360c6405382c104b626b47bb8cc90bb5096e3368671042908de00080b506360c6442780a7033208bc06982370ab609066b7867b1a9108de11b85d6847f000405a82830b46085c11686f5014e0b046748227133a272c50885e5047a173c11f838d126228144de82bd1ade4b0c252423f8b461bd4160831906361d0c1d485ff059212a43c78211189a321a11ec0b50fda0b1a11bcbcf132e1e7c5f68e2d0e42084416b4227816a26fc4c98c75108e25c415e8d6f0636156c4d785d683b7041c7c381da80e3056c5298070842b193493e406f8c3e167c93e86f11ef6342a036cf5700de1ae4000804d0506085c12a81fd014e0854113867100d9089e3f88709042a342473e42198c9a)) (q (ReplayFast.packedGroup 6 0x3d5c00240618c56023c1c48121078e0cbc03d885d1bd60a0c379862d062e107c45b405d84020132002c217000a0174188802303fa08d414d80a7070e0a5c3d084f3041617b44ff8c431416231450389e5044e18ac12d892b00ea0134384885d00c202ec141866d0c5a44cc6de86a70b56151414287df21d5018601180a7046a0a6c14b81fd0f42096c1c384f3041617b44ff8c431416231450389e5044e24ac03a885d009a0dfc16b80bb05060cac502893f058204bc11791430e260184353815880eb0e44212827b1761017602e80a703fa08d4002829b00ea0b5c1ba879f03ee013203ac40500b901861638ceb140a107c4e083db22a21c7202ec05d0506008c16080a703fa08d410b800505360e1c40e806110ba013403a85ab0d4e08b404e82d704220dd497887ab014a19b43158084814b15f41cb8a0513fe0c6418d893f159625a41c6834a810b07f40028235014e0a6c01182c1042e0e1c40e806110ba0174026809d05ae0dd43cf80a50b3e38d455186f1030606d40c585bb0fee0e6404240a5804601d42cf8e350de207443fb863f107e02342bf87dd061902761418075042e1a9c0538387014a18ac04e40a58cda44cc3498353060e1ee414287df107e1e643cb85970e1e14b204ec28300ea1a9c19580a7070e02442cf87811c6a2a8c3788183031a06d41e587f7083e20e43cf8cea8123167c00e8e350b0604f203ac5b70c5a01b600580710ff6104a02ec2c1014e07f411a8217000a0a6c1c3881d00c2217401185b500ba0132030c317000610944b08a11077e3f8414a862902f222b415f821104260bda002c0050099012e2188bd4800b01841418217046a008c036831100ea01fc05381fd052e1e8404782d7042213cc1e983ab0e120b04218832b22b20f2409f8285059e0244816822f000a14cc15c806b02a63eaa002c7a109e60fc42d5825b095e129425c800500961d7c07b80c901620d1a025cf2f056900162d586a70f422134094871f137a26fc6218cc712d227841ee85110596012c00281a680ff1c242db862d00161fec1a8803880eb085c030806d06220c9c38483c680db0a0c011807500da1a9c03f80a510ba02743f8830b0ed22c9c420823314a5029611a80a707be33ac0a181f280ff029c3cf823902fd01b611a81fd014e008c052885d07be01fc279821100d901fe3f8870903fa029c3cf82390f2e0b5c13c8a43028624ec4a791de80eb0a0c11a81fd014e008c11686f500ea01fc42e80a50d4e16ac0a7867504da151450285372485053e141802303fa08d4116807500fe217405285ab014e096c37a84530582053c16b8211118213cc4de83f11886306466382a709721444164823d025210bc26581a6829f0a0c01181fd046a08b403a807f10ba03861858e2d14a6075c1fc8da2814b18b4070407f814e1bd4160831700060f7c7fb89cb142213cc50288e704160984156407583fa08b437a8283046a029c011879f0f5a1eac03f86a70b56053c0b98e2d05ae084403a82af072e25b41e980a5052501d616b8211050616ac35380a705820c6418d8431033601d409484b907e20fbc50289ff127e2b2c4b4838d1aed066e899830907ee066a0b9c2830b56029c3d587ad0f3e08b437a82c10cda21dc33b84b91c5a0b5c1088075025236541554075890218ac71a859f00ea4a641278e7703ae1fdc024848f0789053e2d586a70dea08d405382c110ba0cc418b8be30cee22dc3f5865080ff029c0fe87ab0f5a1bd411a80230b9218b4070885d062e000c4e58a1111ce08f40a782d70422290c0a1800f12760efc03f82a70bea1d220a7c79f1c5901fe053823510ba0f7c18b82c10c8638ac0b9893b129e0a9c88f83010b5a16bc0f3842d075101860268023042e01fc1888061017716d48fb406180c20c9a03fc14f004608d403f81fd082e16d405382c107be02ec279822d042208fc16b40bb8dea0c5c00183df1fee272c50884f3140a27fc1e0823d0426082c4e082ad129e103c2a180ba829f008c30b85b5046a07f405382c10f3e1e8414b807f029e08fc38487f105ae104442e800d01e626ac685895f22b244cc23886ea88230844001800f028624845088677077e0a5415e826b0d5a3cc430e414f8046029c0fe87a1052e01fc3d587ad046a08b437a8411029e0cc611a80a7058221741988317001e28144ff820b055a253c05dc5b1017510460fe822d014e1e8414b87ab0f5a0b0433b826b0822105e0a7885c88231bd400189cb14220f0411e86510c3a1ab41df407f8c2e16d4316864d00fe1bac3328b0f0c1d103e18b82ed0b6618ec49682f8880b3a840264351851611bc2958b4e80db01b416b40b58656429c1a8922c80c702d40314009816a0022018c0b50061100e05a8880800b02d400240bb816a02ea200c0b50a690006000876a853f02d414f43ef816a352a1f4c0b50bc10f9e05a86b687cb000434243dd816a2b721edc0010dfd0f5e0008bd287ab02d44a643cf816a1e4a1e6c0b5086d0f0605a8cda876f02d42f243b1816a2a5a1d2c0b518590e760009138872f02d43e94393816a33ca1c8c0b518c50e3605a88a486ff02d48a34375816a193a1b6c0b50c150d6600083a486af02d4877435380020e72165c0b505950d3e0008fe2869300046c94343816a3a8a1a0c0b5145d0cfe000872a867b02d43c64313816a) (q (ReplayFast.packedGroup 6 0x49a096c7bf02bd049e00e831101620c9a090c217014e0d4c6d483d30f3e1aa4025410b862e0f7c1a041098c5e07641c582a302362e543fa410587160764649851d0546046c8ab82510c62498c2fe852482071d84154407d8c3e01f430640d98c3e01f404940d785a60d0c19b84ae8187002c3fd8038817b18bc0ec85b70fea0a8a05dc0650f7e04b2058c62b0cad02761d081d910d21efc66e875907f218f2047c6b1085a0efa037d08b0099010e2de87ca807b19c413689ff12d20a4a016c4c92365007601e801d005a007401e81dd05ae010c022c509046900b622587f10099007601e8373046a0074117837906ee0b5c14d830b008a0a3c3ba8e2d0faa0d240eb85e3005a11fa022c01d004608d401e822f06ee0a6c1bc805d05ad00760228235007a010c17f82d7003a011401e823500860bfc16b808f0045010e01e837300de027447c804d0ee618e4127814103b2010c05d8103000204dc1b08bca813b008c048c1270099023e31781350f0206dc34b809080df0c2c4ed810903b2178c01685970eea008c3178eff0de2016c41f4045807a08d40138235007a0dcc131822f06f20b5c02281210099011601e837304c608d4117837905ae008c30b859f00de38b403e804507861564159826e80fb135426c85e314ed01d626a8e3a807b3d5c058807d013a00f4047821700ea029c11a829b070e09541418d7b1b8628143ef8ce71a1223aa058c07500fa02c40b981d303ba01242cf849701c602f421d870106c23b248ab830917ee01aa05ec07500fa02c404e808f027a07a442e8235045e256412a40b183b20e2c89f80b1011610ec081817708f2035c18481910a3a0a02058c75d0e02344401c875511d6165c12884e11072498c3ea80d901ad027603a832d00f900f603a807d0eba027405e86c30d7202c401e80c305f60ccc064c445005500f6058807500fa02f4222803c816301d403e808f01621ae411a815910b902f63b2807481631d7438085b50c2e272405886c30c1e06c40858f910eba1c040a186ea81631d7440a8a5d1ada1d7440a8a5d1a22185c4e485b50e0202dc05e843d081a183c36d88da813b01d403e808f016203240828255045e029c11a895910ba1b7c04e41058eba20542f1810481931d7440a87010072122c52e82d51c6613a476e40b18eca185c2da875d0e02074c36186eb0c1e44cc0a181bd056d01f604780750296029c11a821700fa0a6c1c3804d0e061ecc05882830d4e16ac0a082550ce2370c6bd87df13fe1e544b4850f051102c638187b30ee609fc1b08d9d096a42b4407852d1e8d01f60a5808f00ea032405880a704aa19c410b82830d4e08d43b98145045e313c02689910f66010c4b48e2d03a6079409f807c828b345c0ec8153028a06ec026807d886a1dcc3d982fd00fa1cf425f84b510c905163b9814482ff33c414e40c98296023c0648074803b1dcc2cf8639026a0074023838f0b0a32cc13b806b03aa20d20a8c32b0e82043c222835f2159041636181d30c46041445086eb038616740c483e4819305843b980c902fe054402482630306455c236855282a3032430f81410ee6167c2858cb309b20f9401c830302a1060e68b81d90f22342a0bfc0c90c3e0504147830b1bf20f940eb8eff02a1052e03a8235042e08b442e814b01ee050412a414b8296023c0e9885d014e08d41ef831700ea05040b08255050619c44cc822f049e345c00081bf03820e2c06b847903260a020b0c1d30b3e1b0c30f86ee8297217403a814b0469056612a80a712b208ba0a5c22d042e1dcc0a0825501ee0516021804c82871a5c51c40c98c3e167c10386e703ae342c3ea83030e09023e03a80c902860564047808b02c20cac6d78ce10eb205120a1c075019208d40bf80a710ba000c4b083df062e085c3ae81750b3e0cb41418255029619b43ac8999045e050c14d8359084a3f843ef82e51d29052e196825502ea198c10b80a7029608bc162872d053505fe03a80c902e734443ae8701231d052e2cf80a7000628444b08217028618e414d84251f9646ec35189a4828b0584331875d0e02002c1d985fd093e0d8479e87b3043a07da047c14b1a221d74380859f028a05fc047414589a2060a047c59f1a221d7438081450092125c1b0808f11b601ac0ad87c502e619920a2cd11031600e41248d7d0f661f543e381448317453432a8525048a07e20a5c14b03a20584331859f0c7213ec3748333032a1d620c1ca5d0bf905fe46d87588297167c31c84fb029505ce32a852e82971c04268814a82b3056421a832b039d05663ae8d1102b2075c0b941598eba34440ac81738faa20e441d859d1be5056631b83f90e521c1a0a9c28f22ae04220a7c5b7122d052e3ae870106ca0f420a1c59f1a2e093c33186370eb234440e6413d8eba11243d985650b8d032603a80c9009a0cac38187b300e2219c6b98daf0072338417e87590bfa002a09ac59f026904be0a587588193085c0588235045a095442e80c901ed04863ba830b024103260648074824305dc02140f7814e000c508896107be0c5c160829b024a1f4421288df02f2117415e87ed0c35032602680bb8ee6167c38187b300861cdc0e9866308760adc3ac86ec8163050403a40a58e52178c23e40438f66010a04ec04d011f11244f98f08810b0cac2da8c9f009901ee2da908a80eb) (ReplayFast.packedGroup 6 0x17f40614037865a002a016c00b0e020a0c00e8297002e0a6c11a82c1014e1d8c66087df005a217402b82550b4600dc4ce8ce718ea284c06b804280af002c380876319821f7c016885d0656092c5d68dd906e203d414183fb029d00b600b829b046a029c00181a88047007414b80a7002e0a6c11a800500ae0b5c179806110ba008c4b08fe1083e00b2030c01d052e005c14d8235014e000c8e0405780161c046144045803a005c0538387201e27fc4b48a05127e19c42d28297053608d42b8861d1206243c02282931126072c0128a6c808b029c00b8387046a026c0a6831b068100b600b824d0015008e1958c75005a008a002c88f000900ce1958032806f0cac739824b175a376426389c48067111c0268803019d002e02b800a803319d433b84a50eda0062013c6f51b0a0a9c4ff400b804e0a0c01982550016085c00e8297045a1f8400b829b046a0b0405383a3008a281450389ff132a27946218391069a0a541ee84570b9e1a34252867b1f81009e11a8017004e002a019c235002e0a6c0058377045e0bfc16b8217003a0a5c11687e10622029c09a8283024e00cc5088c7505320134336850500fd002e10b801d045a0c4400b82350016095407b885d006e0a0c10b801d052e08b43f080a7002e0e1c14d82350582011450289ff127e3604621895307220d341ee860902520ce41a286fd019a18d2022c0a7002e0a6c116801d052e085c1d182830fc206ac1c3823505820bac1a180d70972010c509893f1b02254c09483390dfa210a021c391069a0f7430e4037865609540538017070e0a6c0118a0513fe282c4ca893f1b02310c4628179003a005c14b87e1053a0a6c1c885f3014e0e1c11a82c1074600dc33885a5103e18743048043095e3c5c06a884d0252120c2ec40438c1225ec3d382d90db21d1a01bc5f304321acc11783c1109a3512011c255014e005c14d8235053235ec026866d0c9a16f409080228017085c00e8297045a1f8418881350506049c019800b142100ce51487ae8017172400b829b046a029c63a893d058e0a643cf804d0cda1c0c01983ef02fa16dc43380c3040a002c94185c30b7500ce053801d052e005c14d823518ea0b1c3d38299127a0e8c3f083870582190c25c86a70b56428c5098ce71b02254c09483450146018a016c235014e000c042885c80471c0c3268043022a07e465382211d0d005e039803300e6005c011802d008a099416b402d804600b4141801d00e602e4193810901020412011c21700e6005c11a8023006e011403082d6806f008c00e801700e60dcc0ec8037064e0a8c28e811b1926455c1289263096e1464078870b094100de011821700e6018411a402d80e6005c03d8103006e00b203dc217002e01cc1b98235014e008c30b85b509ca1d042f186cd0072215419580e304a62174271836f00061834508836c80e701ec039822f046a005c02282d700fa04f412a8283045a007414b82170fc2023c38a80b510ba013405d809c816b08b414185a305861f8416080a7062e000c461899d142219e41db829507c61ad45028973132a0ce432f8c8680fb005c039804505ae08b400e8297042e1f840478017042e0dcc11a80a7016a02c406c885d04aa19c41ef8353190a1a8c20f807d1ca642b2039c1d9045a007414b82170fc2023c05381af064e304c151828300e60f4c8ab82551b86023c028804c811f0074188807b90260132016c04505ad005e0268813002d006649482f8802f005c0028019005a01ec141808f0103095410b801d014e0a5c02686a70b561c0411a832b028a1f7c3f383e7133a0202047c005065a005a03fc0f10db901ee0168019000a005c11a807f010a09540268217065610c403d81451f561a8c0878131237101fe10b801d002e001400c802d046a1f7c1dd807b814e01ec12a86710b4a1c04081822f01a6216c2ea879f132a03cc5028fed22b100660268005002e00b403f80b722ae0064433824108d204bc3914019816e455c3df8cdd0eb2075c0ad81970c7a0062016c005002e00741328326802f007410b8297046a08b43f080bd04aa005c141808f10ba00b405dc6a7028900b611a801d052e085c05e8255002e023c42e8311009a00b405bc6310e061ef429188670e9d00b68ab802d050a012a028c63100a1027604e812d0eb201448ab806b03ae056c0cb8019a10234c400c80b71482030a028c7bd00a1023e141822d0582029c18b800307be28440478f3507ba0f8c502893f06720d1437d86fd019a0ea200bc01d02860c4430f80bb009a0074188870308623674856859b1c220bf484883f9002d05160538671042e0a741a98a1107a625bc8ac813f03c902ee02680430176202c34340bb8b7a010c1fb80ba816b1dec05a843109ea12d453b40438b7a19343ac80430ffd050e05e8255042e007414b822d0fc208d4053832710ba000c508829d052a076c1c486a3083e08bc0aa8e5301a642b4085866d0ce20134090c52b08c902f610b801d062204d41418127027a01cc0268127045a00741888217052e1ebc85186a7142231d400e8311098218ac3818217052e08b43f08431024219b455d85f101e23eb417e4073803a0a5c1168283017a428c2d586a7142225bc026870309fe130466e86a90f3642fc39d850f08d201cc09f82fd050d04f600e80b1062104d600e8311010a)))) (q (q (ReplayFast.packedGroup 6 0x5960b28002832f11cc00141958736000a0c9c75b0005047608e8002832312b4001418d9bce000a0c5c8d7000506261668002830b1524001418383ea000a002c005064105f650d800282f3083400141738d8e000a0b6c8f5000505a628080028107020c00141639c3e000a06dc0db0005058682a800282bf490400141599b8e000a0abc231000505564da800282a700141f9414f877a000a0a5cd5300050516397800282874214001413da496000a09cd195000504d6723800282633c94001412f9d6a000a096cf27000504ae79180028253001447041279d12000a092ca1f0005048e1c0800281d703ac00140e581ca000a090c3230005046e002837c82330d6c001411786ba000a08ac325000504461fe8002821f0fd4001410d8456000a085c229000504261ca8002820f0e0c0014105870a000a064c0030f661c0c6b9820d2229022e0018385064a427c76b81070192022a081c0031c3e23d415883ff013d03d63cf81f703d501b607a85fd00d903f6134800281eb000c03880f481ef000c10d878a81eb0a3484087111e4a1edc44140f3800607fc19188fb11aa394c8ca84df06d502d631886550a360eca033c0b50a5203c41eb833f00ce1ff2078c8050a5227d2076c5b504b903a600180f106463a243158025015e1a4c203921909ae398c37281fa8113000c19180e911ea387c3178185143e0bc4158839d03e2462c03585b703aa167c1b486e90112374a071c003064604e416e85b9020e188c6eb83551a1611440d991f10c1e184c07282f109e20a8430240df800607fc315875b20aa090c10d80af060e09c2052c00303fe0c8c30b874120aa003c1aa8273060e09c412182470aa9021e3fb8a53107d013e0018323010e1a4c0f781ff002e0c2c0bb80a50dc2013c7c388230071013e088802f2232335c02783b281b3000c08e862b01b244cc34984071c0248640f085e3043e179c789808281b3000c71a8025003639dc2478fa72456078206bc00304fa00041918fa71c020f9444485e301ca42fc843835c81ab000c06a807d06460c0c18480d30eb201ac64b873108e200e428d910107650356001811d03b244fc06986ed0c621d647d3830901f9034e32a8498819b000c0308049002e187c0b091a9202a033400085571f4e0f941dc882e819b000c30f816123520184024901524fa17dc68585e31f5e380425884fc8147000c1528d068067028c136402d8e0200ca00cc6770cea12940168018817716dc05d40b580060e0419180b50f9204ca062c003003e1d843808803041a38e48818753143a136c26b8600817b000c3b08701017617f412882232206390c101405580060e0c02a40bb8ac6000a05cc0030bfa086c69540b580060e0419187c90bc6140441489b70d9a00bc128808d807217f401d81bf0231002e2db800a81130234044863e81470d3c3388d9a813f000c899816900d500d6001876711e60944384803505ea135c01d803f064617f4331868303ee1994062819314a500fe001824b070600fa04ec0030b3e1d9c315907506461c24479803504a2009407880830a0644cc5298a730c49026e001876706460e04350870905ea134401a84d70076140204cc003070622d2049c5c10005023e001870306461dcc2cf827f041a1cdc41e84b504460c34168810d0769022e6838cb8810b108c820408180061c0c3d9865c806f16f401b407f80060c8c1c08e8911ae000c26180690f7a234c05740678116195483183b280cb000c08e8381074e1dcc032804900fe019c20480df1c0212d42f184d30a0d01fe00183a700ca01243b9811d0faa235c0ab8705097e0c0c283827f0e7101f6001838100ce075c31b8e010e52178a03dc003023a0e0419185b71d1218b43ea88d7098638842ae851f0bdd01ce6e787f680cb000c1c0877306460ca4367406380061c0c85683810c3e15243a084fd235212d403a860d0816148437185e325a901868938002808b000c1c0832300ca102489e8f5509f100de38180338132000a016c31f0c4d0096001862b0eb5008e01182150c6e294a011c5bd0c3e1d04049809f0fee136426a9291021900762948588802f000c2da861720aa1d0400b85e308721afc2fb917d02561a4c10f9218802f000c08e83810b6a185c82a88291c0201a4091812b05be342a007c003044a086c899868e8017000c1918fb91cd6020c91d4005866a000e00e8017001608d40b18005042e008c00180330015000e0118005042e007c00e8297014e005c1c3829b046a0b04005885d062e000c4b089e101ba00b412a85a5201e19c40928a0513fe042c007893f129e034c076822f181a0b5c1798ed508c6072c485890d0b9e0094257856d0ae61e9c2a2402d806e008e00b829b003a0a5c11a80a703fa002c1bf82d7000a085c026870910062002002c005111e008c00e8017052e029c1c3829b046a0b04005802d05ae013419382f3006e09540228a11142a286463a89e5118a0b1c14c8d7b01ae0674231879f0cda218c0e282411056198c65f4045802e0a6c05383870046223c002802d009a0074193803704aa0a5c16b82f3046a045c14182c107260f741c885870c3a263c06b8a0713fe282c4f28969118a3f84231841f00c21a9c338804502da0792030c32b002e0a6c00e829705e6002c38080610fbe1a344104061994e1b442cd875900af) (q (ReplayFast.packedGroup 6 0x16c0038a131422339c63a896f22260bac0f2828904d6016430e8985034214542658602800f029c160867105061a9c2d5822d0726144420a86090ee2260450289ff067225a40f280070511002605382c100020a6c00281fd002e0a0c10b80130d4e0954338822d00160eac37a80091b8628a40bf83eb07da284c50887ab09ce339c19c896f12060794056814d01fa077a004c0a703fa000400b8283042e004c353800504aa19c42d5800b07560a6c11686f50fd61fb407e822f074a11ac2b885871206261400481991422145428885450f5a012a002c0170026002c000822d009a0b0414182170d4e16ac1d5829b03fa1bd402782d7076200a45148a131422285c6c082ad12de083c4a9874511ce001414f8103028e03ec214822f038e2362014c1fd0506085c35385ab05361f7c08180290cda44cc08887b9050a3864671813f083e0a4c74e8510809f053c89980f7004900a6053805d1e0a0a0c2d587eb0fda00a4136857d07da013a014c0a7058219dc33a84af0051017614186a713fe310c1898024805308bc14185ab0051013e05382c1045e0a0c1358029874a1872011c0a7058219e433d84ae802f002c1d58001053608b40fe82170be6005c117801300460b5c01482550582029c37a85a50ce2016c0cc837b07624bc402e804f095e129425c861d11fa25fc13a86ad14262844156896f03ca05bc003c0ad0252001c28a405d8582029c97886f508521dc430e8609140a282c257897b1b020ab41f681c901a2060405681a30251016e40f87eb142628446c0896f01561d12025c2c1014e10a433885a50ee2187450289ff04d626544b480d10bb2025c14440298026005c30b85b502c201342da80288047005c005804b009a053c011404f814e0fb402e404b8c3e0454083815115c601a2011c6170b6a44cc0b085e914a601ac2a58f470325005e045800a8027013c005c0a70582000414d822d03fa1bd410b885d084a004c16b92f10762005c117800b0506008c353851121d2439c5098a190f5619dc6c081ad095e239c30e40238016004c00b82d7000207f402582550b6e18b42cf862b02c22a8a005c0a70582005c11781fd042e08b4000829b00260b5c978885d084a0f6437a800b04aa06640118671201e0d648738a0b0fd61ab446282e68033029c964904a8017029c160829b045e0dec0fe82170762217421283d90dea185c2da800b00320d648738ac3079a1fac35186ad140a282c0e48aab0c3a27046c088c504d6131c22d871f04b21d2200cc2c1014e0dec1d892f1084a0f6437a866d0cee19d42f484a50972128c13a8a131422285c50c89c112a22314620808504120b9c2d980e70031005e053801305ae2174000829b03fa085c08280170506022412a8cd90097029c16082830b4608b437a821703320a6c1d8885d00960d648738ac30fd61ac45028a0713fe161c19c83cf130a0c7c3a183a90a2e12a4248404b814e0b0411686f5042e066414183b125e219ec25780730d621abc30e4017820a038a009c22d03fa000400b80fd0096095414d885d009a016c03986a30b3e1e04009866d0eb20d643dc83071ac9004e08380b902421fec23286650a5600bc03a8013007101d608381b905c21a0a039c0a705820a0c11686f5042e3f2c87490e714261eb43d5867b19ce0ce42528fd1063e0c743c2405b802e08b40fe80010096008e011804c8097029c12a8217053621741ec86f507d219c42d2900f063e0c741ac90e7140a1fac3f686ad132a404c1d44017814e000414d885d042e012c02d82830d4e439c336801680b7000402d405d83920f3202dc1070149012e3168017820e037a005c62d04290006000800b002e043c09184310322012c8ac847708f2421c07781968017038402640018016217400b805d05ae01d40268001014e085c14186a7045a07f412a85a50ce21bd4117846b00e6362c266807900b60ad405989cf041e164203cc42b20ee08ea039c0a7058208b414182170d4e07f4338846b0b4a1bd43f587ed00b60ce415380b3067a26a44de80f9095607944f884ce80b7029c3538671063e0c742c883a91ec205244ce896f03c900062cf914f1a2e000409080730246048403c8a53031e016c07285e3036a045c2bf839e80f3048c0ec913f01ae15348c1407580ba002c09180cc80bb04241858177033d005e00b805d0122012409180d88017002c037c04d00db048c08e807d03561cc406a8086809f01b4026400b809a048c048804f001501a605180388007007c037866900de111c3818115060a000c7f788a906e2469408080be802304540768111021a04640b985b50c2e1d0403c8069103614c49418075002100b601685fd04a205520acc131022a2f9c1e4815b25b103c63d9801a81db16d430b816101d901e6034810d0259006e38180371b3a42b4407801b036601e47a340c3839205ec23140718e12056408a8071035e030c187875901e211a2038c10f0bfa0a348408e110cc223a4234406d80e201b43ac8111050a3862014cfb900510596087804b210e05f20acc43305160622010c115020a0134223836b02b246942ca88a924c616ec0b2818702cd000e0108002836b222400141b39c42000a0d8c8d3000506be43e80028357221c00140298052000a0d4cf550005069e0ff8002833b0f8400141018202000a0cdcc050005) (ReplayFast.packedGroup 6 0x19c2f1813302d226dc458802f0119003e0ba80028017001c053800310ba085c0fe800b001e0a6c2128d8513fe310c28880410505003e0018001001204840208123024e003c4588049024a03a4041400f82c605b4158809e801702ec001400980aa000a002c73f0007029c00380050242002c14d8009003e003c12a8671000609b450389e50022217402684470e06061416b8d670fbe033a008c04d014e001c005829b07b2002400f800f04aa19c4001826d1416231450389e5140a26540028121045a327c381818505ae359c50486910fbe1f8c00882830cd2004c00a822f06f6021429f88d0802b001c05380050f7a003c004801f0242327c001800b04aa19c41368a0713ca0a6c381818505ae359c3ef80110cd228242c58105028a3dbc09792630e66127422c4013800e029c001800b0012007c00782550ce209b450389e505360014381818505ae359c3ef82f30242327c50588c50f2a3fbc24f80bf1ede0dc41b990aa8023474c0908c9f0d82047c2a788ab06c6341a001c00f001200143cf804d0022217400d80028023029c00382c100160a6c002804d0e06061416b82f3045a04840048c9f0f4e1ea43cf801f001e095433885a50d8a281450389ff141636044f28969118a004441580130506254c00a820f0ed900560538671223a07942b58bc30a29004e05382c1000e20ac14d83d9003e047c0498373045e2f1c06e845b095e11042b785610511004600380a7058219c42d287df0fc61f943ca850f223a0a240d284ce801f001409084c10c56013464f818d002606c2004c0a7000e0014005829b045a085c3f0800f04aa004487b885d002a0b5c1798d6713c2277c63a8c43014e0b04003800b045a1f841a19113000a0a6c1d18f5907da12bc0218009050500560538255020e042c0af81a902ae06543bd812b025a031c07783d30e062b8c14882370169004605382c1000e003c12a822d042e1f84002800b05361e7c02687a90e06061416b82f300220a0c2d18015002e19c43538a291b8613145088a1507da25bc4f282890ac2110200bc0b710ce36bc0ac4015814e0b04003829b05e6085c42e835907b2109446f867b0046285450c890d13ca2314220845b08be01dc2bb4011814e01343cf8037003619c41ac400f800e029c11682170fc20014005829b01621ebc26082d7001e24046b3828313c23ff40768c750cda063443f801110b9003e260862b0f3e01340d8818d02c202ba002c001014e0b040038311003e08b40fe86f50f42002c14d800505ae0bcc00782830b56005c117837b002a0954338826d02ba28145038a0b138226546738d81057623140618e15185e0bba00ac001000e029c00282d700160a6c00b822f06f6012417981ed045a07f437a87a106221724315801510ba01342238019140a281c50589c11b022794462871d152628245e3853d17e5006600380a703fa1e84133826d07a619b47088024802b029c00387a10536361400a8018802f0004053800705820c4400f800f050616ac00282d7045a07f437a87a100160a6c010885d1b0a0f6400c8027140a281c4ff833b063e0c744e089e512d230544f88a09040a14f40b1803104a9003e00080a7000e001416b81ed0622007c11681fd0dea1e84005829b0126187c024800f04aa19c413682e3002b281c25189e51dde1432007c0010ff20c42002c001014e001c188801f045a07f437a87a1000a0a0c2d58015045e003c12a8671080609b41718a05140e12a44e0899519ce360415d8c151aba385461781e301960ea2007c001014e001c1888005002a0264117801f050616ac083822d03fa1bd43d0812100160a6c31581a702c20094057800f0cda050c0a5813d04da0bb41e9885d010628145038a0b063e0c7419d81ad090236044f28a930751005600080a7000e0b04188801f000a0a0c2d58017020e095c11681fd0dea1e84090800b0536044c0108183008e18e442e803304aa017c1ec8019004e281c4ff8a0b00720cec25484ab063e0c744f28969080223142af8031128e014c08d8014800b005c083812101260014034844f0055005e226813880170134409800a8027337489980eb0be1002e0268001014e001c009822d042e1f8418884530e0601fc0c2825505ae19c400b82830d4e28a40bf8a2d142628443d487a71b0225bc107800a802f01fc0918061026a018a009c04d00020c440008051008a062a005c00705821f842d281e502e2054c1d6876d075e1bec1ab4009806e0132003c297000301340098081002e004c004800b014e0a0c000803f0ece001c12a867104da28144ca8ce71ac6128c2cf809508b2342410b4017814e004c000804d1d4203d2009c00101360132004c04d001200d4000400b890a0002004c06f000f000404e804c80033d5c0004005820e18640794001842e0004002800b000e095400480130506013405382c103361c0c353829b0ce2169438a881d0ee6167c1b08179019201ac3ef816b1b8628a40bf83eb14221a944b7853b0511004e026800b01e20002005c0a7000a000410b885d000e0954338800905360d6402690e70fbe1ecc0cd86a7011e0a0a004c06500010016000800501020132003c14100010016026806d00f6000605382c1042e08b40fe86f500020a6c00583ab002e0a0c00985ab0d4e001412a867100120b5c97883b10332))) (q (ReplayFast.packedGroup 4 0x3c1c2bc84bf096a111409880fe8013000c1968000800f000c002802d000100160018001018a21740538003042e00043848761065a02f402082550b4a19c414186a721ce0a6c091812b000a1f7c16d8a28800b000c3a9918f09b6135c01d81688003000400384470009001e0018001000a0454401870904bd001600180a7000e001442e8001111e07f43d0800905ae181c14d8d8507b23c7c5038a0b13ca2314504858b0ace002c117837b010a03743f7400b800e000c40191d30242002416b860705360bcc31c8105230e03046ff8039083e136c2c4852708be3d4c6ad81c506ce036c09b40018006010400382c1014e000412a800b042e004c0fe40018582001c05380030016000408a821703fa002416b87090b922cc414186a7002a0a6c054800e802b00040048164801f0c4c0ce400b8002002c14d800f0006110c6d780d309b620142c9801c801f000c00380a700120b5c17981fd02b218c400787df1f560ba41e98722801f000c0ac8631022a1c2452b859b0516015a005c00300e2000600382c1014e002c12a821703fa003c000801100270c5414140118082000a007c007014e217410b81fd0f42002416b829b084a36141ec82f3140e282c1ea89e5118a0dec504845f045e162c0e290e90c7235e2000c00f0002000c38481210246) (q (ReplayFast.packedGroup 1 0x4414180070b56085c35380050002002412a800b0f3e1ef409d803d0262107c050400b8006002400380050002245c00886690006001400680010ec2) (ReplayFast.packedGroup 0 0x1340018a6f014e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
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
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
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
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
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
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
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
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1270 := (m.upC 25 0 [24, 27, 29] (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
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
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2541 := (m.sepC 49 (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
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
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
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
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h100 h112 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u100 := posOk (f:=f) (i:=100) ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mpr h100)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u36 := (R u100 Z1799 100)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z10 1),Z2841,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u65 Z837 65),Z3874,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1514,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨(R u71 Z303 71),(R Z3183 u58 58),(R u71 Z303 71),(R u71 Z303 71)⟩,⟨Z1035,Z3965,Z1035,Z1035⟩,Z1640,(R u112 Z2356 112)⟩,⟨⟨(R u91 Z503 91),Z3445,(R u91 Z503 91),(R u91 Z503 91)⟩,⟨Z1196,Z4041,Z1196,Z1196⟩,(R u100 Z1844 100),(R u121 Z2516 121)⟩,⟨⟨Z656,Z3663,Z656,Z656⟩,⟨(R u91 Z1402 91),Z4147,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u71 Z2000 71),(R u100 Z2692 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z878,Z3900,Z878,Z878⟩,Z1536,(R u112 Z2255 112)⟩,⟨⟨Z368,Z3257,Z368,Z368⟩,⟨(R u6 Z1077 6),Z3981,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1687,Z2380⟩,⟨⟨(R Z551 u44 44),Z3509,(R Z551 u44 44),(R Z551 u44 44)⟩,⟨(R Z1237 u27 27),(R Z4060 u60 60),(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1884,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u7 Z697 7),Z3721,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1418,Z4163,Z1418,Z1418⟩,Z2064,Z2764⟩⟩,⟨⟨⟨Z141,(R Z2910 u128 128),Z141,Z141⟩,⟨(R Z924 u27 27),Z3920,(R Z924 u27 27),(R Z924 u27 27)⟩,Z1570,Z2280⟩,⟨⟨(R u65 Z411 65),Z3335,(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R u7 Z1122 7),Z4003,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u100 Z1733 100),(R u112 Z2414 112)⟩,⟨⟨Z584,Z3568,Z584,Z584⟩,⟨Z1283,Z4093,Z1283,Z1283⟩,(R u6 Z1921 6),Z2606⟩,⟨⟨(R u71 Z732 71),Z3778,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1462,(R u121 Z2106 121),Z2787⟩⟩,⟨⟨⟨(R u70 Z275 70),(R (R (R Z3101 u122 122) u123 123) u128 128),(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R Z974 u52 52),Z3943,(R Z974 u52 52),(R Z974 u52 52)⟩,(R Z1612 u64 64),Z2320⟩,⟨⟨Z454,Z3386,Z454,Z454⟩,⟨(R u71 Z1156 71),Z4021,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1784,(R u112 Z2468 112)⟩,⟨⟨Z622,Z3615,Z622,Z622⟩,⟨(R u91 Z1353 91),Z4122,(R u91 Z1353 91),(R u91 Z1353 91)⟩,(R u7 Z1962 7),(R u100 Z2676 100)⟩,⟨⟨(R u1 Z798 1),Z3827,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1490,Z2150,Z2811⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2846,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z849,Z3878,Z849,Z849⟩,Z1519,Z2209⟩,⟨⟨(R u71 Z311 71),(R (R (R Z3207 u122 122) u125 125) u128 128),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z1043,(R Z3969 u53 53),Z1043,Z1043⟩,(R u1 Z1653 1),Z2360⟩,⟨⟨(R u91 Z512 91),Z3467,(R u91 Z512 91),(R u91 Z512 91)⟩,⟨Z1204,(R Z4045 u60 60),Z1204,Z1204⟩,(R u100 Z1849 100),(R u121 Z2525 121)⟩,⟨⟨(R u70 Z668 70),Z3689,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1406 91),Z4151,(R u91 Z1406 91),(R u91 Z1406 91)⟩,Z2005,Z2730⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z2883 u64 64),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z886,Z3904,Z886,Z886⟩,Z1544,Z2259⟩,⟨⟨(R u1 Z379 1),(R (R Z3261 u125 125) u128 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R u70 Z1093 70),Z3987,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1701,Z2395⟩,⟨⟨Z556,Z3517,Z556,Z556⟩,⟨(R u121 Z1252 121),Z4079,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1892,Z2570⟩,⟨⟨(R u7 Z704 7),Z3737,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨Z1427,Z4167,Z1427,Z1427⟩,(R u57 Z2074 57),Z2768⟩⟩,⟨⟨⟨Z188,(R u57 Z2925 57),Z188,Z188⟩,⟨Z931,Z3927,Z931,Z931⟩,Z1575,Z2299⟩,⟨⟨Z424,Z3351,Z424,Z424⟩,⟨(R u7 Z1129 7),Z4007,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1758,Z2419⟩,⟨⟨Z596,Z3582,Z596,Z596⟩,⟨(R Z1294 u58 58),Z4098,(R Z1294 u58 58),(R Z1294 u58 58)⟩,(R u70 Z1935 70),(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z751,Z3784,Z751,Z751⟩,(R Z1476 u125 125),Z2117,Z2792⟩⟩,⟨⟨⟨(R u70 Z279 70),(R u57 Z3106 57),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨Z986,Z3947,Z986,Z986⟩,Z1616,(R Z2327 u125 125)⟩,⟨⟨Z463,Z3412,Z463,Z463⟩,⟨Z1170,Z4026,Z1170,Z1170⟩,(R u100 Z1826 100),(R u112 Z2483 112)⟩,⟨⟨(R Z630 u69 69),Z3620,(R Z630 u69 69),(R Z630 u69 69)⟩,⟨(R (R u91 Z1370 91) u123 123),(R Z4127 u53 53),(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,(R u7 Z1971 7),Z2680⟩,⟨⟨(R u1 Z806 1),Z3832,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1494,(R Z2164 u122 122),Z2815⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2853,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z860,Z3882,Z860,Z860⟩,Z1526,(R Z2220 u123 123)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3227,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R Z1053 u69 69),(R Z3973 u60 60),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1661,Z2365⟩,⟨⟨Z522,Z3488,Z522,Z522⟩,⟨Z1213,Z4050,Z1213,Z1213⟩,Z1857,(R u121 Z2532 121)⟩,⟨⟨(R u70 Z676 70),Z3707,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1410 91),(R Z4155 u60 60),(R u91 Z1410 91),(R u91 Z1410 91)⟩,Z2040,Z2742⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2888,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z895,Z3908,Z895,Z895⟩,(R u91 Z1561 91),(R u100 Z2263 100)⟩,⟨⟨Z391,Z3319,Z391,Z391⟩,⟨(R u70 Z1100 70),Z3993,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R u100 Z1720 100),Z2401⟩,⟨⟨Z565,Z3540,Z565,Z565⟩,⟨(R u121 Z1260 121),Z4084,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1902 u69 69),Z2583⟩,⟨⟨(R u71 Z717 71),Z3752,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1450,(R u57 Z2081 57),(R Z2778 u53 53)⟩⟩,⟨⟨⟨(R u6 Z259 6),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u6 Z259 6),(R u6 Z259 6)⟩,⟨(R u91 Z939 91),Z3931,(R u91 Z939 91),(R u91 Z939 91)⟩,Z1584,Z2304⟩,⟨⟨Z434,Z3373,Z434,Z434⟩,⟨(R u71 Z1142 71),Z4011,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R Z1769 u36 36),Z2424⟩,⟨⟨Z607,Z3591,Z607,Z607⟩,⟨Z1307,Z4113,Z1307,Z1307⟩,(R u70 Z1944 70),Z2639⟩,⟨⟨(R u112 Z772 112),Z3791,(R u112 Z772 112),(R u112 Z772 112)⟩,(R Z1480 u125 125),Z2135,Z2797⟩⟩,⟨⟨⟨(R u7 Z287 7),(R u57 Z3118 57),(R u7 Z287 7),(R u7 Z287 7)⟩,⟨Z999,Z3953,Z999,Z999⟩,Z1627,Z2335⟩,⟨⟨Z471,Z3424,Z471,Z471⟩,⟨Z1178,Z4030,Z1178,Z1178⟩,(R u100 Z1832 100),(R (R u112 Z2487 112) u128 128)⟩,⟨⟨(R u6 Z641 6),Z3629,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4131,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R u7 Z1977 7),Z2684⟩,⟨⟨(R u65 Z821 65),Z3839,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1500,(R Z2169 u122 122),Z2833⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2857,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z872,Z3886,Z872,Z872⟩,Z1531,(R u100 Z2251 100)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z3234 u59 59) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u6 Z1069 6),Z3977,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u65 Z1676 65),(R u112 Z2369 112)⟩,⟨⟨Z530,Z3498,Z530,Z530⟩,⟨(R u57 Z1225 57),Z4056,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1879,Z2551⟩,⟨⟨Z686,Z3713,Z686,Z686⟩,⟨Z1414,(R (R Z4159 u53 53) u60 60),Z1414,Z1414⟩,(R u112 (R u100 Z2048 100) 112),(R Z2750 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),(R Z2906 u128 128),(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z902,Z3914,Z902,Z902⟩,(R u91 Z1565 91),(R u112 (R u100 Z2267 100) 112)⟩,⟨⟨(R u65 Z403 65),Z3325,(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1110,Z3997,Z1110,Z1110⟩,Z1725,(R u112 Z2410 112)⟩,⟨⟨Z577,Z3559,Z577,Z577⟩,⟨Z1271,Z4088,Z1271,Z1271⟩,(R u6 Z1914 6),(R Z2591 u122 122)⟩,⟨⟨(R u71 Z726 71),Z3765,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1456,(R u121 Z2098 121),Z2783⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z952,Z3935,Z952,Z952⟩,Z1608,Z2311⟩,⟨⟨Z448,Z3380,Z448,Z448⟩,⟨(R u71 Z1150 71),Z4015,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u100 Z1777 100),(R u112 Z2462 112)⟩,⟨⟨Z613,Z3602,Z613,Z613⟩,⟨(R Z1319 u122 122),(R Z4118 u53 53),(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R u70 Z1950 70),(R Z2645 u123 123)⟩,⟨⟨(R u112 Z784 112),Z3817,(R u112 Z784 112),(R u112 Z784 112)⟩,Z1485,(R Z2142 u58 58),Z2803⟩⟩,⟨⟨⟨(R u7 Z297 7),(R (R Z3179 u58 58) u64 64),(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z1004,Z3959,Z1004,Z1004⟩,(R Z1636 u128 128),Z2346⟩,⟨⟨Z481,Z3434,Z481,Z481⟩,⟨Z1187,Z4035,Z1187,Z1187⟩,(R u100 Z1837 100),(R u57 Z2497 57)⟩,⟨⟨(R u6 Z648 6),Z3644,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1389,Z4136,Z1389,Z1389⟩,(R u71 Z1993 71),Z2688⟩,⟨⟨(R u65 Z830 65),Z3861,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1510,(R (R Z2191 u44 44) u59 59),Z2837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2843,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z840,Z3875,Z840,Z840⟩,Z1516,(R Z2196 u59 59)⟩,⟨⟨(R u71 Z308 71),(R (R Z3184 u58 58) u64 64),(R u71 Z308 71),(R u71 Z308 71)⟩,⟨Z1037,Z3966,Z1037,Z1037⟩,(R u1 Z1644 1),(R u112 Z2357 112)⟩,⟨⟨(R u91 Z506 91),Z3446,(R u91 Z506 91),(R u91 Z506 91)⟩,⟨Z1198,Z4042,Z1198,Z1198⟩,(R u100 Z1846 100),(R u121 Z2519 121)⟩,⟨⟨(R u70 Z661 70),Z3665,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R u91 Z1403 91),(R Z4148 u53 53),(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u71 Z2002 71),(R u100 Z2693 100)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R (R Z2880 u52 52) u64 64),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z880,Z3901,Z880,Z880⟩,Z1537,(R u112 Z2256 112)⟩,⟨⟨(R u1 Z370 1),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u70 Z1086 70),Z3982,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1693,Z2382⟩,⟨⟨(R Z552 u44 44),Z3510,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨(R u121 (R u91 Z1246 91) 121),Z4061,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1886,(R Z2566 u58 58)⟩,⟨⟨(R u7 Z700 7),Z3722,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1419,Z4164,Z1419,Z1419⟩,(R u57 Z2067 57),Z2765⟩⟩,⟨⟨⟨(R Z163 u36 36),(R Z2911 u128 128),(R Z163 u36 36),(R Z163 u36 36)⟩,⟨(R u91 Z926 91),Z3922,(R u91 Z926 91),(R u91 Z926 91)⟩,(R u91 Z1571 91),Z2283⟩,⟨⟨(R u65 Z412 65),Z3337,(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R u7 Z1124 7),Z4004,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1736,(R u112 Z2415 112)⟩,⟨⟨Z586,Z3569,Z586,Z586⟩,⟨(R Z1291 u58 58),Z4095,(R Z1291 u58 58),(R Z1291 u58 58)⟩,(R u6 Z1923 6),Z2613⟩,⟨⟨Z735,Z3780,Z735,Z735⟩,Z1466,(R u121 Z2107 121),Z2788⟩⟩,⟨⟨⟨(R u70 Z276 70),(R (R Z3102 u122 122) u123 123),(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R Z975 u52 52),Z3944,(R Z975 u52 52),(R Z975 u52 52)⟩,(R Z1613 u64 64),(R Z2323 u125 125)⟩,⟨⟨Z457,Z3388,Z457,Z457⟩,⟨Z1158,Z4022,Z1158,Z1158⟩,Z1786,(R u112 Z2470 112)⟩,⟨⟨Z625,Z3616,Z625,Z625⟩,⟨(R u91 Z1354 91),Z4123,(R u91 Z1354 91),(R u91 Z1354 91)⟩,(R u7 Z1965 7),Z2677⟩,⟨⟨(R u1 Z800 1),Z3828,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1491,Z2156,Z2812⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2847,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z854,Z3879,Z854,Z854⟩,Z1522,Z2214⟩,⟨⟨(R u71 Z312 71),(R (R Z3209 u122 122) u125 125),(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z1045,(R Z3970 u53 53),Z1045,Z1045⟩,(R u1 Z1655 1),Z2361⟩,⟨⟨Z513,Z3469,Z513,Z513⟩,⟨Z1207,Z4046,Z1207,Z1207⟩,(R u100 Z1850 100),(R u121 Z2528 121)⟩,⟨⟨(R u70 Z670 70),Z3690,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1407 91),Z4152,(R u91 Z1407 91),(R u91 Z1407 91)⟩,Z2011,Z2736⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2884 u52 52) u64 64),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z889,Z3905,Z889,Z889⟩,Z1549,(R u112 (R u100 Z2260 100) 112)⟩,⟨⟨(R u1 Z382 1),(R (R Z3263 u123 123) u125 125),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R u70 Z1095 70),Z3988,(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1710,Z2396⟩,⟨⟨Z559,Z3519,Z559,Z559⟩,⟨(R u121 (R u91 Z1255 91) 121),Z4080,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1895,Z2571⟩,⟨⟨(R u7 Z706 7),Z3739,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1428,(R u57 Z2076 57),Z2770⟩⟩,⟨⟨⟨(R u6 Z255 6),(R u57 Z2926 57),(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R u91 Z933 91),Z3928,(R u91 Z933 91),(R u91 Z933 91)⟩,Z1576,Z2301⟩,⟨⟨Z425,Z3352,Z425,Z425⟩,⟨(R u7 Z1130 7),Z4008,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1760,Z2420⟩,⟨⟨Z599,Z3583,Z599,Z599⟩,⟨(R Z1295 u58 58),(R Z4099 u60 60),(R Z1295 u58 58),(R Z1295 u58 58)⟩,(R u70 Z1938 70),(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R Z761 u48 48),Z3786,(R Z761 u48 48),(R Z761 u48 48)⟩,(R Z1477 u125 125),Z2122,Z2793⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R u57 Z3111 57),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨Z988,Z3948,Z988,Z988⟩,Z1619,(R Z2328 u125 125)⟩,⟨⟨Z466,Z3413,Z466,Z466⟩,⟨Z1172,(R Z4027 u53 53),Z1172,Z1172⟩,(R u100 Z1827 100),(R (R u112 Z2484 112) u128 128)⟩,⟨⟨Z633,Z3623,Z633,Z633⟩,⟨(R (R u91 Z1371 91) u123 123),Z4128,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,(R u7 Z1973 7),(R u100 Z2681 100)⟩,⟨⟨(R u1 Z808 1),Z3833,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1496,(R Z2166 u122 122),Z2823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2854,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z863,Z3883,Z863,Z863⟩,Z1528,(R Z2221 u123 123)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3231,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z1057,(R Z3974 u60 60),Z1057,Z1057⟩,(R u65 Z1670 65),(R u112 Z2366 112)⟩,⟨⟨Z527,Z3489,Z527,Z527⟩,⟨Z1215,Z4052,Z1215,Z1215⟩,Z1863,Z2537⟩,⟨⟨(R u70 Z677 70),Z3708,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R u91 Z1411 91),Z4156,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u112 (R u100 Z2042 100) 112),Z2745⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2891,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z896,Z3911,Z896,Z896⟩,Z1562,(R u100 Z2264 100)⟩,⟨⟨(R u65 Z396 65),Z3320,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨(R u70 Z1102 70),Z3994,(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R u100 Z1721 100),(R Z2404 u48 48)⟩,⟨⟨Z569,Z3545,Z569,Z569⟩,⟨(R u121 Z1261 121),(R Z4085 u53 53),(R u121 Z1261 121),(R u121 Z1261 121)⟩,Z1905,Z2586⟩,⟨⟨(R u71 Z720 71),Z3756,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1451,(R u57 Z2083 57),Z2780⟩⟩,⟨⟨⟨(R u6 Z261 6),(R u121 Z2942 121),(R u6 Z261 6),(R u6 Z261 6)⟩,⟨(R u91 Z942 91),Z3932,(R u91 Z942 91),(R u91 Z942 91)⟩,Z1587,Z2306⟩,⟨⟨Z437,Z3375,Z437,Z437⟩,⟨(R u71 Z1144 71),Z4012,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u100 Z1773 100),Z2425⟩,⟨⟨Z609,Z3593,Z609,Z609⟩,⟨Z1312,Z4114,Z1312,Z1312⟩,(R u70 Z1946 70),(R Z2641 u123 123)⟩,⟨⟨(R u112 Z775 112),Z3792,(R u112 Z775 112),(R u112 Z775 112)⟩,Z1481,(R (R Z2138 u44 44) u58 58),Z2800⟩⟩,⟨⟨⟨(R u7 Z294 7),(R u57 Z3124 57),(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z1001,Z3954,Z1001,Z1001⟩,Z1630,Z2336⟩,⟨⟨Z472,Z3427,Z472,Z472⟩,⟨Z1181,Z4031,Z1181,Z1181⟩,(R u100 Z1833 100),Z2488⟩,⟨⟨(R u6 Z642 6),Z3633,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1375,Z4133,Z1375,Z1375⟩,(R u7 Z1978 7),(R u100 Z2685 100)⟩,⟨⟨(R u65 Z824 65),Z3840,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1502,Z2170,Z2834⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2858,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z873,Z3896,Z873,Z873⟩,Z1532,Z2252⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z3235 u64 64),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u6 Z1073 6),Z3978,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u65 Z1679 65),(R u112 Z2371 112)⟩,⟨⟨Z548,Z3500,Z548,Z548⟩,⟨(R u57 Z1226 57),Z4057,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1880,Z2560⟩,⟨⟨(R u7 Z688 7),Z3716,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨Z1415,(R Z4160 u53 53),Z1415,Z1415⟩,(R u100 Z2049 100),(R Z2751 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),(R Z2907 u128 128),(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z905,Z3917,Z905,Z905⟩,(R u91 Z1566 91),(R u112 Z2268 112)⟩,⟨⟨(R u65 Z405 65),Z3328,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u7 Z1116 7),Z3998,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1727,(R u112 Z2411 112)⟩,⟨⟨Z578,Z3563,Z578,Z578⟩,⟨Z1272,Z4089,Z1272,Z1272⟩,(R u6 Z1915 6),(R Z2592 u122 122)⟩,⟨⟨(R u71 Z727 71),Z3767,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1457,(R u121 Z2100 121),Z2784⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3098,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z962,Z3936,Z962,Z962⟩,(R Z1609 u64 64),Z2313⟩,⟨⟨Z450,Z3382,Z450,Z450⟩,⟨(R u71 Z1152 71),Z4016,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u100 Z1778 100),(R u112 Z2463 112)⟩,⟨⟨Z616,Z3610,Z616,Z616⟩,⟨(R Z1320 u122 122),Z4119,(R Z1320 u122 122),(R Z1320 u122 122)⟩,(R u70 Z1951 70),(R Z2646 u123 123)⟩,⟨⟨Z786,Z3823,Z786,Z786⟩,Z1486,(R (R Z2143 u44 44) u58 58),Z2804⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z3180 u58 58) u64 64),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3960,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,(R Z1637 u128 128),Z2348⟩,⟨⟨Z487,Z3437,Z487,Z487⟩,⟨Z1191,Z4037,Z1191,Z1191⟩,(R u100 Z1839 100),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z650 6),Z3645,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1392,(R Z4137 u60 60),Z1392,Z1392⟩,(R u71 Z1994 71),(R u100 Z2689 100)⟩,⟨⟨(R u65 Z832 65),Z3866,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1511,(R Z2192 u44 44),Z2838⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z2844,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z845,Z3876,Z845,Z845⟩,Z1517,Z2198⟩,⟨⟨(R u71 Z309 71),(R (R (R Z3205 u122 122) u125 125) u128 128),(R u71 Z309 71),(R u71 Z309 71)⟩,⟨Z1039,Z3967,Z1039,Z1039⟩,(R u1 Z1647 1),(R u112 Z2358 112)⟩,⟨⟨Z507,Z3458,Z507,Z507⟩,⟨Z1200,(R Z4043 u53 53),Z1200,Z1200⟩,(R u100 Z1847 100),(R u121 Z2522 121)⟩,⟨⟨(R u70 Z664 70),Z3670,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R u91 Z1404 91),Z4149,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u71 Z2003 71),Z2695⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R (R Z2881 u52 52) u64 64),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z882,Z3902,Z882,Z882⟩,Z1538,(R u100 Z2257 100)⟩,⟨⟨(R u1 Z373 1),(R (R (R Z3259 u123 123) u125 125) u128 128),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨(R u70 Z1089 70),Z3983,(R u70 Z1089 70),(R u70 Z1089 70)⟩,Z1698,Z2393⟩,⟨⟨(R Z553 u44 44),Z3512,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨(R u121 Z1249 121),Z4062,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1889,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u7 Z701 7),Z3733,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨Z1420,(R Z4165 u60 60),Z1420,Z1420⟩,(R u57 Z2070 57),Z2766⟩⟩,⟨⟨⟨(R Z164 u36 36),(R u57 Z2923 57),(R Z164 u36 36),(R Z164 u36 36)⟩,⟨Z928,Z3925,Z928,Z928⟩,(R u91 Z1572 91),Z2289⟩,⟨⟨Z417,Z3339,Z417,Z417⟩,⟨(R u7 Z1126 7),(R Z4005 u53 53),(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1744,(R u112 Z2416 112)⟩,⟨⟨Z590,Z3570,Z590,Z590⟩,⟨(R Z1292 u58 58),Z4096,(R Z1292 u58 58),(R Z1292 u58 58)⟩,(R u6 Z1924 6),(R (R Z2615 u52 52) u59 59)⟩,⟨⟨Z739,Z3782,Z739,Z739⟩,Z1468,(R u121 Z2109 121),Z2790⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z3103 u123 123) u128 128),(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R Z976 u52 52),Z3945,(R Z976 u52 52),(R Z976 u52 52)⟩,Z1614,(R Z2325 u125 125)⟩,⟨⟨Z459,Z3390,Z459,Z459⟩,⟨Z1163,Z4023,Z1163,Z1163⟩,Z1789,(R u112 Z2476 112)⟩,⟨⟨(R Z627 u69 69),Z3617,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨(R u91 Z1360 91),Z4125,(R u91 Z1360 91),(R u91 Z1360 91)⟩,(R u7 Z1967 7),Z2678⟩,⟨⟨(R u1 Z802 1),Z3829,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1492,Z2158,Z2813⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2849,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z856,Z3880,Z856,Z856⟩,Z1523,(R Z2217 u123 123)⟩,⟨⟨(R u71 Z313 71),(R (R Z3210 u122 122) u128 128),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z1048,Z3971,Z1048,Z1048⟩,(R u1 Z1656 1),Z2362⟩,⟨⟨(R u91 Z516 91),Z3470,(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1210,Z4047,Z1210,Z1210⟩,(R u100 Z1851 100),(R u121 Z2529 121)⟩,⟨⟨(R u70 Z673 70),Z3691,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1408 91),(R Z4153 u53 53),(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R (R Z2033 u36 36) u48 48),Z2738⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z2885 u52 52) u64 64),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z892,Z3906,Z892,Z892⟩,Z1550,(R u112 Z2261 112)⟩,⟨⟨(R u1 Z385 1),Z3317,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R u70 Z1097 70),Z3989,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R Z1715 u36 36),Z2398⟩,⟨⟨Z561,Z3521,Z561,Z561⟩,⟨(R u121 (R u91 Z1257 91) 121),Z4081,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R Z1900 u69 69),Z2579⟩,⟨⟨Z709,Z3746,Z709,Z709⟩,Z1431,(R u57 Z2078 57),Z2771⟩⟩,⟨⟨⟨(R u6 Z256 6),(R u57 Z2927 57),(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R u91 Z935 91),(R Z3929 u53 53),(R u91 Z935 91),(R u91 Z935 91)⟩,(R u91 Z1578 91),Z2302⟩,⟨⟨Z431,Z3357,Z431,Z431⟩,⟨Z1132,(R Z4009 u60 60),Z1132,Z1132⟩,Z1763,Z2421⟩,⟨⟨(R Z601 u5 5),Z3585,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨Z1296,Z4100,Z1296,Z1296⟩,(R u70 Z1940 70),(R Z2620 u59 59)⟩,⟨⟨(R Z763 u48 48),Z3787,(R Z763 u48 48),(R Z763 u48 48)⟩,(R Z1478 u125 125),Z2124,Z2794⟩⟩,⟨⟨⟨(R u7 Z285 7),(R u57 Z3112 57),(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z992,Z3951,Z992,Z992⟩,Z1624,Z2329⟩,⟨⟨Z468,Z3415,Z468,Z468⟩,⟨Z1174,Z4028,Z1174,Z1174⟩,(R u100 Z1828 100),(R (R u112 Z2485 112) u128 128)⟩,⟨⟨(R u6 Z635 6),Z3625,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R (R u91 Z1372 91) u123 123),(R Z4129 u60 60),(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R u7 Z1974 7),Z2682⟩,⟨⟨(R u1 Z809 1),Z3835,(R u1 Z809 1),(R u1 Z809 1)⟩,Z1497,(R Z2167 u122 122),Z2824⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2855,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z866,Z3884,Z866,Z866⟩,Z1529,(R Z2222 u123 123)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R (R Z3232 u59 59) u64 64),(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u6 Z1063 6),Z3975,(R u6 Z1063 6),(R u6 Z1063 6)⟩,(R u65 Z1673 65),(R u112 Z2367 112)⟩,⟨⟨Z528,Z3491,Z528,Z528⟩,⟨Z1216,Z4053,Z1216,Z1216⟩,(R (R Z1875 u5 5) u53 53),Z2541⟩,⟨⟨(R u70 Z679 70),Z3710,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨Z1412,Z4157,Z1412,Z1412⟩,(R u100 Z2043 100),(R Z2747 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2892,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z897,Z3912,Z897,Z897⟩,Z1563,Z2265⟩,⟨⟨(R u65 Z399 65),Z3321,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R u70 Z1103 70),Z3995,(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R u100 Z1722 100),(R Z2406 u48 48)⟩,⟨⟨Z575,Z3546,Z575,Z575⟩,⟨Z1269,Z4086,Z1269,Z1269⟩,(R u6 Z1909 6),(R Z2588 u122 122)⟩,⟨⟨(R u71 Z721 71),Z3757,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1452,(R u121 Z2093 121),Z2781⟩⟩,⟨⟨⟨(R u6 Z262 6),(R u121 Z2943 121),(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z947,(R Z3933 u60 60),Z947,Z947⟩,Z1589,Z2307⟩,⟨⟨Z440,Z3376,Z440,Z440⟩,⟨(R u71 Z1146 71),Z4013,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u100 Z1774 100),Z2427⟩,⟨⟨Z610,Z3595,Z610,Z610⟩,⟨(R Z1317 u122 122),Z4116,(R Z1317 u122 122),(R Z1317 u122 122)⟩,(R u70 Z1947 70),(R Z2642 u123 123)⟩,⟨⟨(R u112 Z778 112),Z3811,(R u112 Z778 112),(R u112 Z778 112)⟩,Z1482,(R (R Z2140 u44 44) u58 58),Z2801⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3158,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z1002,Z3957,Z1002,Z1002⟩,Z1634,Z2337⟩,⟨⟨Z474,Z3432,Z474,Z474⟩,⟨Z1184,Z4032,Z1184,Z1184⟩,(R u100 Z1835 100),(R u57 Z2490 57)⟩,⟨⟨(R u6 Z644 6),Z3635,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1386,Z4134,Z1386,Z1386⟩,Z1979,Z2686⟩,⟨⟨(R u65 Z826 65),Z3841,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1508,Z2181,Z2835⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z875,Z3897,Z875,Z875⟩,Z1533,Z2253⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R Z3236 u59 59) u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u6 Z1074 6),Z3979,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u65 Z1681 65),Z2372⟩,⟨⟨(R Z549 u44 44),Z3501,(R Z549 u44 44),(R Z549 u44 44)⟩,⟨(R u57 Z1234 57),(R Z4058 u53 53),(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1881,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u7 Z694 7),Z3718,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1416,(R Z4161 u53 53),Z1416,Z1416⟩,(R u112 Z2051 112),(R Z2752 u125 125)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2908,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z911,Z3918,Z911,Z911⟩,(R u91 Z1567 91),(R u100 Z2269 100)⟩,⟨⟨(R u65 Z408 65),Z3331,(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R u7 Z1118 7),Z4001,(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u100 Z1730 100),(R u112 Z2412 112)⟩,⟨⟨Z579,Z3564,Z579,Z579⟩,⟨Z1274,Z4091,Z1274,Z1274⟩,(R u6 Z1918 6),(R Z2593 u122 122)⟩,⟨⟨(R u71 Z729 71),Z3775,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1459,(R u121 Z2102 121),Z2785⟩⟩,⟨⟨⟨(R u70 Z272 70),(R (R (R Z3099 u122 122) u123 123) u128 128),(R u70 Z272 70),(R u70 Z272 70)⟩,⟨Z963,Z3937,Z963,Z963⟩,(R Z1610 u64 64),Z2315⟩,⟨⟨Z451,Z3384,Z451,Z451⟩,⟨(R u71 Z1153 71),Z4018,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u100 Z1780 100),(R u112 Z2465 112)⟩,⟨⟨Z618,Z3613,Z618,Z618⟩,⟨(R Z1321 u122 122),(R Z4120 u60 60),(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1952,Z2674⟩,⟨⟨Z792,Z3825,Z792,Z792⟩,Z1487,Z2147,Z2805⟩⟩,⟨⟨⟨(R u71 Z301 71),(R (R Z3181 u58 58) u64 64),(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1032,Z3961,Z1032,Z1032⟩,(R Z1638 u128 128),(R Z2351 u48 48)⟩,⟨⟨(R Z495 u27 27),Z3441,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨Z1193,Z4038,Z1193,Z1193⟩,(R u100 Z1841 100),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z651 6),Z3651,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R (R Z1399 u27 27) u60 60),Z4138,(R (R Z1399 u27 27) u60 60),(R (R Z1399 u27 27) u60 60)⟩,(R u71 Z1997 71),(R u100 Z2690 100)⟩,⟨⟨(R u65 Z834 65),Z3868,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1512,(R (R Z2193 u44 44) u59 59),Z2839⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z2845,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z847,Z3877,Z847,Z847⟩,Z1518,Z2200⟩,⟨⟨(R u71 Z310 71),(R (R (R Z3206 u122 122) u125 125) u128 128),(R u71 Z310 71),(R u71 Z310 71)⟩,⟨Z1041,Z3968,Z1041,Z1041⟩,(R u1 Z1650 1),(R u112 Z2359 112)⟩,⟨⟨(R u91 Z510 91),Z3465,(R u91 Z510 91),(R u91 Z510 91)⟩,⟨Z1202,Z4044,Z1202,Z1202⟩,(R u100 Z1848 100),(R u121 Z2523 121)⟩,⟨⟨(R u70 Z667 70),Z3684,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1405 91),(R Z4150 u60 60),(R u91 Z1405 91),(R u91 Z1405 91)⟩,(R u71 Z2004 71),Z2729⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z2882 u52 52),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z884,Z3903,Z884,Z884⟩,Z1543,(R u100 Z2258 100)⟩,⟨⟨(R u1 Z377 1),(R (R (R Z3260 u123 123) u125 125) u128 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R u70 Z1091 70),Z3984,(R u70 Z1091 70),(R u70 Z1091 70)⟩,Z1699,Z2394⟩,⟨⟨Z554,Z3515,Z554,Z554⟩,⟨(R u121 Z1251 121),Z4077,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1890,Z2568⟩,⟨⟨(R u7 Z703 7),Z3735,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨Z1421,(R Z4166 u60 60),Z1421,Z1421⟩,(R u57 Z2072 57),Z2767⟩⟩,⟨⟨⟨(R u100 Z187 100),(R u57 Z2924 57),(R u100 Z187 100),(R u100 Z187 100)⟩,⟨(R u91 Z929 91),Z3926,(R u91 Z929 91),(R u91 Z929 91)⟩,(R u91 Z1573 91),Z2297⟩,⟨⟨Z421,Z3341,Z421,Z421⟩,⟨(R u7 Z1127 7),(R Z4006 u53 53),(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1746,(R u112 Z2418 112)⟩,⟨⟨Z593,Z3581,Z593,Z593⟩,⟨(R Z1293 u58 58),(R Z4097 u53 53),(R Z1293 u58 58),(R Z1293 u58 58)⟩,(R u6 Z1925 6),(R (R Z2616 u52 52) u59 59)⟩,⟨⟨Z745,Z3783,Z745,Z745⟩,Z1471,Z2112,Z2791⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z3104 u122 122) u128 128),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R Z977 u52 52),Z3946,(R Z977 u52 52),(R Z977 u52 52)⟩,Z1615,(R Z2326 u125 125)⟩,⟨⟨Z460,Z3408,Z460,Z460⟩,⟨Z1168,Z4025,Z1168,Z1168⟩,Z1798,(R (R u112 Z2482 112) u128 128)⟩,⟨⟨(R Z628 u69 69),Z3619,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R u91 Z1365 91),Z4126,(R u91 Z1365 91),(R u91 Z1365 91)⟩,(R u7 Z1968 7),(R u100 Z2679 100)⟩,⟨⟨(R u1 Z804 1),Z3830,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1493,Z2161,Z2814⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2850,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z858,Z3881,Z858,Z858⟩,Z1525,(R Z2219 u123 123)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3211,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R Z1051 u69 69),Z3972,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u1 Z1659 1),Z2363⟩,⟨⟨(R u91 Z519 91),Z3472,(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1212,Z4049,Z1212,Z1212⟩,Z1852,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z674 70),Z3696,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1409 91),Z4154,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u100 Z2038 100),Z2739⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z2886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z894,Z3907,Z894,Z894⟩,(R Z1555 u27 27),(R u112 Z2262 112)⟩,⟨⟨(R u1 Z386 1),Z3318,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨(R u70 Z1099 70),Z3990,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R Z1716 u36 36),Z2399⟩,⟨⟨Z564,Z3524,Z564,Z564⟩,⟨(R u121 (R u91 Z1258 91) 121),Z4083,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1901 u69 69),Z2580⟩,⟨⟨(R u71 Z714 71),Z3749,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1434,(R u57 Z2080 57),(R Z2776 u53 53)⟩⟩,⟨⟨⟨(R u6 Z257 6),(R u57 Z2928 57),(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z937,(R Z3930 u53 53),Z937,Z937⟩,(R u91 Z1579 91),Z2303⟩,⟨⟨Z433,Z3372,Z433,Z433⟩,⟨(R u71 Z1139 71),(R Z4010 u60 60),(R u71 Z1139 71),(R u71 Z1139 71)⟩,(R Z1768 u36 36),Z2422⟩,⟨⟨(R Z602 u5 5),Z3589,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨Z1306,Z4101,Z1306,Z1306⟩,(R u70 Z1941 70),Z2624⟩,⟨⟨(R u112 Z769 112),Z3789,(R u112 Z769 112),(R u112 Z769 112)⟩,(R Z1479 u125 125),Z2126,Z2796⟩⟩,⟨⟨⟨(R u7 Z286 7),(R u57 Z3117 57),(R u7 Z286 7),(R u7 Z286 7)⟩,⟨Z998,Z3952,Z998,Z998⟩,Z1625,Z2334⟩,⟨⟨Z469,Z3417,Z469,Z469⟩,⟨Z1176,(R Z4029 u60 60),Z1176,Z1176⟩,(R u100 Z1831 100),(R (R u112 Z2486 112) u128 128)⟩,⟨⟨(R u6 Z638 6),Z3627,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R (R u91 Z1373 91) u123 123),Z4130,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R u7 Z1976 7),(R u100 Z2683 100)⟩,⟨⟨(R u1 Z811 1),Z3837,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1499,(R Z2168 u122 122),(R Z2832 u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2856,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z868,Z3885,Z868,Z868⟩,Z1530,(R u112 Z2250 112)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z3233 u59 59) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u6 Z1067 6),Z3976,(R u6 Z1067 6),(R u6 Z1067 6)⟩,(R u65 Z1675 65),(R u112 Z2368 112)⟩,⟨⟨Z529,Z3495,Z529,Z529⟩,⟨(R u57 Z1223 57),Z4054,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R (R Z1876 u5 5) u53 53),Z2548⟩,⟨⟨Z682,Z3712,Z682,Z682⟩,⟨Z1413,(R Z4158 u53 53),Z1413,Z1413⟩,(R u112 Z2045 112),(R Z2748 u125 125)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2898,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z898,Z3913,Z898,Z898⟩,Z1564,(R u112 (R u100 Z2266 100) 112)⟩,⟨⟨(R u65 Z402 65),Z3323,(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1105,Z3996,Z1105,Z1105⟩,Z1724,(R u112 Z2409 112)⟩,⟨⟨Z576,Z3557,Z576,Z576⟩,⟨Z1270,(R Z4087 u60 60),Z1270,Z1270⟩,(R u6 Z1912 6),(R Z2589 u122 122)⟩,⟨⟨(R u71 Z723 71),Z3763,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1453,(R u121 Z2096 121),Z2782⟩⟩,⟨⟨⟨(R u6 Z263 6),(R u121 Z2944 121),(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z951,(R Z3934 u60 60),Z951,Z951⟩,Z1592,Z2309⟩,⟨⟨Z443,Z3378,Z443,Z443⟩,⟨(R u71 Z1148 71),Z4014,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u100 Z1775 100),Z2434⟩,⟨⟨Z612,Z3596,Z612,Z612⟩,⟨(R Z1318 u122 122),Z4117,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R u70 Z1949 70),(R Z2644 u123 123)⟩,⟨⟨(R u112 Z781 112),Z3816,(R u112 Z781 112),(R u112 Z781 112)⟩,Z1483,(R (R Z2141 u44 44) u58 58),Z2802⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3178,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z1003,Z3958,Z1003,Z1003⟩,(R Z1635 u128 128),Z2339⟩,⟨⟨Z478,Z3433,Z478,Z478⟩,⟨Z1186,Z4034,Z1186,Z1186⟩,(R u100 Z1836 100),(R u57 Z2496 57)⟩,⟨⟨(R u6 Z647 6),Z3642,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1387,(R Z4135 u53 53),Z1387,Z1387⟩,(R u71 Z1991 71),(R u100 Z2687 100)⟩,⟨⟨(R u65 Z828 65),Z3854,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1509,Z2183,Z2836⟩⟩⟩,⟨⟨⟨⟨Z35,Z2863,Z35,Z35⟩,⟨Z876,Z3898,Z876,Z876⟩,Z1534,(R u112 (R u100 Z2254 100) 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3237 u59 59),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u6 Z1076 6),Z3980,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u65 Z1684 65),Z2374⟩,⟨⟨(R Z550 u44 44),Z3505,(R Z550 u44 44),(R Z550 u44 44)⟩,⟨(R u57 Z1235 57),Z4059,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1883,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u7 Z695 7),Z3719,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1417,(R Z4162 u60 60),Z1417,Z1417⟩,(R u112 (R u100 Z2054 100) 112),Z2753⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z2909 u128 128),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨(R Z919 u27 27),Z3919,(R Z919 u27 27),(R Z919 u27 27)⟩,Z1569,Z2276⟩,⟨⟨(R u65 Z409 65),Z3333,(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R u7 Z1120 7),Z4002,(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u100 Z1731 100),(R u112 Z2413 112)⟩,⟨⟨Z580,Z3566,Z580,Z580⟩,⟨Z1277,Z4092,Z1277,Z1277⟩,(R u6 Z1920 6),Z2594⟩,⟨⟨(R u71 Z730 71),Z3776,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1460,(R u121 Z2104 121),Z2786⟩⟩,⟨⟨⟨(R u70 Z274 70),(R (R (R Z3100 u122 122) u123 123) u128 128),(R u70 Z274 70),(R u70 Z274 70)⟩,⟨(R Z973 u52 52),Z3938,(R Z973 u52 52),(R Z973 u52 52)⟩,(R Z1611 u64 64),Z2317⟩,⟨⟨Z453,Z3385,Z453,Z453⟩,⟨(R u71 Z1155 71),Z4019,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1783,(R u112 Z2466 112)⟩,⟨⟨Z619,Z3614,Z619,Z619⟩,⟨(R u91 Z1349 91),Z4121,(R u91 Z1349 91),(R u91 Z1349 91)⟩,Z1958,Z2675⟩,⟨⟨(R u1 Z795 1),Z3826,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1488,Z2148,Z2806⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z3182 u64 64),(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1034,Z3962,Z1034,Z1034⟩,(R Z1639 u128 128),(R Z2353 u48 48)⟩,⟨⟨(R Z500 u27 27),Z3443,(R Z500 u27 27),(R Z500 u27 27)⟩,⟨Z1194,Z4039,Z1194,Z1194⟩,(R u100 Z1842 100),(R Z2511 u53 53)⟩,⟨⟨(R u6 Z653 6),Z3661,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R (R Z1400 u27 27) u60 60),Z4139,(R (R Z1400 u27 27) u60 60),(R (R Z1400 u27 27) u60 60)⟩,(R u71 Z1999 71),Z2691⟩,⟨⟨(R u65 Z835 65),Z3873,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1513,(R (R Z2194 u44 44) u59 59),Z2840⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
