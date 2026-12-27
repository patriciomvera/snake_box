import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1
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
private def s2471401 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 136904835915945) (lf 155653) (lf 155653)) (node (lf 10805829789) (lf 3506485) (lf 10805829789) (lf 10805829789)) (node (lf 136901614182553) (lf 105564391079976) (lf 136901614182553) (lf 136901614182553)) (lf 5302214727)) (node (node (lf 385041) (lf 132507192090831) (lf 385041) (lf 385041)) (node (lf 15503515811) (lf 3408215) (lf 15503515811) (lf 15503515811)) (node (lf 9298023808194401697964) (lf 16644735060) (lf 9298023808194401697964) (lf 9298023808194401697964)) (lf 119311307530437)) (node (node (lf 117110136283283) (lf 16980484285) (lf 117110136283283) (lf 117110136283283)) (node (lf 15906218149) (lf 3473791) (lf 15906218149) (lf 15906218149)) (lf 1613893) (lf 121510733439131)) (node (node (lf 102815008792731) (lf 3260687) (lf 102815008792731) (lf 102815008792731)) (node (lf 1482805) (lf 14630838362) (lf 1482805) (lf 1482805)) (lf 1477224663142154248) (lf 9371950412022486253726))) (node (node (node (lf 873787397950718084) (lf 9150666052579047833768) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 6644129827) (lf 3277119) (lf 6644129827) (lf 6644129827)) (node (lf 103916399648939) (lf 117659824472116) (lf 103916399648939) (lf 103916399648939)) (lf 16040845519)) (node (node (lf 1695919) (lf 9372026984762097385646) (lf 1695919) (lf 1695919)) (node (lf 128105521160359) (lf 3162467) (lf 128105521160359) (lf 128105521160359)) (node (lf 12953575611) (lf 138553095848026) (lf 12953575611) (lf 12953575611)) (lf 1540282755446358086)) (node (node (lf 10256777031044682629126) (lf 17114833145) (lf 10256777031044682629126) (lf 10256777031044682629126)) (node (lf 12819243183) (lf 12080685108) (lf 12819243183) (lf 12819243183)) (lf 125907571876035) (lf 68725718605853)) (node (node (lf 6241361947) (lf 3424537) (lf 6241361947) (lf 6241361947)) (node (lf 103915996995749) (lf 10201735192) (lf 103915996995749) (lf 103915996995749)) (lf 8560262138234951729288) (lf 6778806307))) (node (node (node (lf 1237127) (lf 68727060930605) (lf 1237127) (lf 1237127)) (node (lf 88253503491431971867082756) (lf 3195205) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 68723839311931) (lf 15704997946) (lf 68723839311931) (lf 68723839311931)) (lf 16174948553)) (node (node (lf 1812127763) (lf 16175177961) (lf 1812127763) (lf 1812127763)) (node (lf 1342104577880973346) (lf 3309933) (lf 1342104577880973346) (lf 1342104577880973346)) (node (lf 35738356260897) (lf 17047568510) (lf 35738356260897) (lf 35738356260897)) (lf 999917328870719638)) (node (node (lf 31338296188951) (lf 2040001) (lf 31338296188951) (lf 31338296188951)) (node (lf 62126769446953) (lf 15436128358) (lf 62126769446953) (lf 62126769446953)) (lf 56629748359235) (lf 14832803997)) (node (node (lf 14832345237) (lf 3277089) (lf 14832345237) (lf 14832345237)) (node (lf 104465954128038) (lf 14630920282) (lf 104465954128038) (lf 104465954128038)) (lf 129207314800843) (lf 128108474179749))) (node (node (node (lf 630789) (lf 139104127590573) (lf 630789) (lf 630789)) (node (lf 8412526040113556504708) (lf 3293515) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 106115557187757) (lf 116561655005256) (lf 106115557187757) (lf 106115557187757)) (lf 14698602707)) (node (node (lf 29138736029715) (lf 16712016057) (lf 29138736029715) (lf 29138736029715)) (node (lf 7315234859) (lf 3539315) (lf 7315234859) (lf 7315234859)) (lf 1597507) (lf 136903762026649)) (node (node (lf 7969822190145161576596) (lf 3482023) (lf 7969822190145161576596) (lf 7969822190145161576596)) (node (lf 1466419) (lf 10201653272) (lf 1466419) (lf 1466419)) (lf 127007486173379) (lf 14967070935)) (node (node (lf 10805829783) (lf 3162411) (lf 10805829783) (lf 10805829783)) (node (lf 16711622837) (lf 98966247473176) (lf 16711622837) (lf 16711622837)) (lf 100344827939109294114947140) (lf 131407277777063)))) (node (node (node (node (lf 548883) (lf 132506789388457) (lf 548883) (lf 548883)) (node (lf 12953329821) (lf 3227961) (lf 12953329821) (lf 12953329821)) (node (lf 33539064487963) (lf 119858042454056) (lf 33539064487963) (lf 33539064487963)) (lf 7449731143)) (node (node (lf 385055) (lf 140203907735759) (lf 385055) (lf 385055)) (node (lf 26940786663461) (lf 3539287) (lf 26940786663461) (lf 26940786663461)) (node (lf 9298023808193998979228) (lf 125358687682646) (lf 9298023808193998979228) (lf 9298023808193998979228)) (lf 117112149942421)) (node (node (lf 117110136348821) (lf 69827243532351) (lf 117110136348821) (lf 117110136348821)) (node (lf 3288719399) (lf 1105925) (lf 3288719399) (lf 3288719399)) (lf 46734412128323) (lf 122610245001371)) (node (node (lf 120409073885339) (lf 3490067) (lf 120409073885339) (lf 120409073885339)) (node (lf 33538661834789) (lf 15436144742) (lf 33538661834789) (lf 33538661834789)) (lf 128106595147973) (lf 14967054497))) (node (node (node (lf 303109) (lf 130307900137643) (lf 303109) (lf 303109)) (node (lf 11476983971) (lf 3408193) (lf 11476983971) (lf 11476983971)) (node (lf 105015911276699) (lf 15704948788) (lf 105015911276699) (lf 105015911276699)) (lf 62127843434569)) (node (node (lf 270353) (lf 62129856716849) (lf 270353) (lf 270353)) (node (lf 128105521160357) (lf 3391845) (lf 128105521160357) (lf 128105521160357)) (node (lf 12953575583) (lf 131956697071716) (lf 12953575583) (lf 12953575583)) (lf 1540282755446259734)) (node (node (lf 118208171548823) (lf 17114800369) (lf 118208171548823) (lf 118208171548823)) (node (lf 16040452267) (lf 12885991488) (lf 16040452267) (lf 16040452267)) (lf 117111747322053) (lf 12839492372788972978204)) (node (node (lf 4093878293) (lf 3162395) (lf 4093878293) (lf 4093878293)) (node (lf 103915996881045) (lf 12080783412) (lf 103915996881045) (lf 103915996881045)) (lf 50032947060803) (lf 1876069))) (node (node (node (lf 40134926082057) (lf 13429788191944442740780) (lf 40134926082057) (lf 40134926082057)) (node (lf 99517145063587) (lf 3211591) (lf 99517145063587) (lf 99517145063587)) (node (lf 68723570860077) (lf 139650460008506) (lf 68723570860077) (lf 68723570860077)) (lf 6107603027)) (node (node (lf 82814444134824463330082835) (lf 16175145137) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 129204227498147) (lf 3342703) (lf 129204227498147) (lf 129204227498147)) (node (lf 96716463925156082222497824) (lf 16913465468) (lf 96716463925156082222497824) (lf 96716463925156082222497824)) (lf 119311441764505)) (node (node (lf 10330428900450345582600) (lf 3187075) (lf 10330428900450345582600) (lf 10330428900450345582600)) (node (lf 91882494649641645356941328) (lf 16107217008) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 56630151012419) (lf 139103053717661)) (node (node (lf 2214846491) (lf 3309861) (lf 2214846491) (lf 2214846491)) (node (lf 104465551376534) (lf 15436226662) (lf 104465551376534) (lf 104465551376534)) (lf 1053962173398221003) (lf 127558718357668))) (node (node (node (lf 9887797121271134814212) (lf 9298240007367613317292) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 56628003282983) (lf 3457359) (lf 56628003282983) (lf 56628003282983)) (node (lf 103916399665309) (lf 126457259802696) (lf 103916399665309) (lf 103916399665309)) (lf 14698569875)) (node (node (lf 46732801122323) (lf 8389615707) (lf 46732801122323) (lf 46732801122323)) (node (lf 4094009381) (lf 3219847) (lf 4094009381) (lf 4094009381)) (lf 5033746499) (lf 136903761928345)) (node (node (lf 1269787) (lf 3178761) (lf 1269787) (lf 1269787)) (node (lf 3959840803) (lf 12080701492) (lf 3959840803) (lf 3959840803)) (lf 8486430125394151096454) (lf 14967038159)) (node (node (lf 14966579355) (lf 3309867) (lf 14966579355) (lf 14966579355)) (node (lf 12416524441) (lf 116558433779736) (lf 12416524441) (lf 12416524441)) (lf 15906480331) (lf 130857454854310)))) (node (node (node (node (lf 1335429) (lf 136905372803273) (lf 1335429) (lf 1335429)) (node (lf 2617548835) (lf 3391803) (lf 2617548835) (lf 2617548835)) (node (lf 32439015923739) (lf 131952670539816) (lf 32439015923739) (lf 32439015923739)) (lf 14027448519)) (node (node (lf 1302673) (lf 140203773485263) (lf 1302673) (lf 1302673)) (node (lf 89462576903014139050622984) (lf 3178845) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 69823350956091) (lf 16644751446) (lf 69823350956091) (lf 69823350956091)) (lf 990910679573217428)) (node (node (lf 7822230220957683957892) (lf 1720444884831944766) (lf 7822230220957683957892) (lf 7822230220957683957892)) (node (lf 4228243499) (lf 1187845) (lf 4228243499) (lf 4228243499)) (lf 55530505183301) (lf 999920078253801626)) (node (node (lf 120409073868947) (lf 3227925) (lf 120409073868947) (lf 120409073868947)) (node (lf 31339638464533) (lf 16107233392) (lf 31339638464533) (lf 31339638464533)) (lf 128106595147913) (lf 1810649))) (node (node (node (lf 1351813) (lf 1071986469458493610) (lf 1351813) (lf 1351813)) (node (lf 1351717) (lf 3522881) (lf 1351717) (lf 1351717)) (node (lf 855787295844221082) (lf 139650057355316) (lf 855787295844221082) (lf 855787295844221082)) (lf 114912858317001)) (node (node (lf 1319057) (lf 13577312605488510795824) (lf 1319057) (lf 1319057)) (node (lf 8560081976655523119240) (lf 3539301) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 17114325179) (lf 15705358438) (lf 17114325179) (lf 17114325179)) (lf 122609976631495)) (node (node (lf 14429642899) (lf 2089153) (lf 14429642899) (lf 14429642899)) (node (lf 8781505959783715651750) (lf 14228168788) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 7822338331541218279556) (lf 14832853149)) (node (node (lf 10805813403) (lf 3490077) (lf 10805813403) (lf 10805813403)) (node (lf 846776247694688404) (lf 12886089792) (lf 846776247694688404) (lf 846776247694688404)) (lf 113813212455107) (lf 59930162274341))) (node (node (node (lf 6198790635083801870468) (lf 139104127639781) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 125906229436579) (lf 3408201) (lf 125906229436579) (lf 125906229436579)) (node (lf 68723839311925) (lf 119859653066816) (lf 68723839311925) (lf 68723839311925)) (lf 5839151171)) (node (node (lf 14161191059) (lf 1007667) (lf 14161191059) (lf 14161191059)) (node (lf 129205167055019) (lf 3457393) (lf 129205167055019) (lf 129205167055019)) (lf 11806208975238511067168) (lf 136903762043081)) (node (node (lf 119307280507029) (lf 3252619) (lf 119307280507029) (lf 119307280507029)) (node (lf 106114751766697) (lf 16912523388) (lf 106114751766697) (lf 106114751766697)) (lf 98531217785703672605851654) (lf 69825364451415)) (node (node (lf 2080595991) (lf 3260711) (lf 2080595991) (lf 2080595991)) (node (lf 31339638497305) (lf 16107315312) (lf 31339638497305) (lf 31339638497305)) (lf 6241755211) (lf 61029808365639))) (node (node (node (lf 1286277) (lf 62129856897071) (lf 1286277) (lf 1286277)) (node (lf 96218610196643) (lf 3342673) (lf 96218610196643) (lf 96218610196643)) (node (lf 106115557138605) (lf 138551887888456) (lf 106115557138605) (lf 106115557138605)) (lf 51132995624981)) (node (node (lf 46732801187861) (lf 8255135803) (lf 46732801187861) (lf 46732801187861)) (node (lf 11879686315) (lf 3441021) (lf 11879686315) (lf 11879686315)) (lf 97322144410151951708749891) (lf 51133398278171)) (node (node (lf 50029725442067) (lf 3195149) (lf 50029725442067) (lf 50029725442067)) (node (lf 12550840499) (lf 12886007872) (lf 12550840499) (lf 12550840499)) (lf 1646665) (lf 17114587295)) (node (node (lf 8191210140627843104918) (lf 3211569) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 106115288703129) (lf 126454038577176) (lf 106115288703129) (lf 106115288703129)) (lf 15906480325) (lf 132506789404901)))) (node (node (node (node (lf 1597575) (lf 9150666052579048063176) (lf 1597575) (lf 1597575)) (node (lf 2886000675) (lf 3178813) (lf 2886000675) (lf 2886000675)) (node (lf 94905178115550791936065562) (lf 102266661453876) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (lf 14966972619)) (node (node (lf 1433735) (lf 9372026984762366017742) (lf 1433735) (lf 1433735)) (node (lf 10920724719606218145800) (lf 3277151) (lf 10920724719606218145800) (lf 10920724719606218145800)) (node (lf 69823216705567) (lf 126458467762266) (lf 69823216705567) (lf 69823216705567)) (lf 1761367)) (node (node (lf 47830836387863) (lf 17114718399) (lf 47830836387863) (lf 47830836387863)) (node (lf 7449600047) (lf 10201636888) (lf 7449600047) (lf 7449600047)) (lf 97926681079912863791333380) (lf 51133398294605)) (node (node (lf 1286173) (lf 3227927) (lf 1286173) (lf 1286173)) (node (lf 11363446580124630417428) (lf 16912539772) (lf 11363446580124630417428) (lf 11363446580124630417428)) (lf 128106595131529) (lf 1777825))) (node (node (node (lf 188423) (lf 68727060930661) (lf 188423) (lf 188423)) (node (lf 29140078370853) (lf 3424579) (lf 29140078370853) (lf 29140078370853)) (node (lf 1548349) (lf 117660227125306) (lf 1548349) (lf 1548349)) (lf 16174948559)) (node (node (lf 1543675923) (lf 16175194349) (lf 1543675923) (lf 1543675923)) (node (lf 1400875) (lf 3457383) (lf 1400875) (lf 1400875)) (node (lf 17114325151) (lf 139653412798566) (lf 17114325151) (lf 17114325151)) (lf 999917878962176198)) (node (node (lf 18143619768341) (lf 2072817) (lf 18143619768341) (lf 18143619768341)) (node (lf 62126769446959) (lf 14630821978) (lf 62126769446959) (lf 62126769446959)) (lf 8412670172896167501956) (lf 139103053766861)) (node (node (lf 10805813397) (lf 3522847) (lf 10805813397) (lf 10805813397)) (node (lf 12819308711) (lf 14228267092) (lf 12819308711) (lf 12819308711)) (lf 129206375243971) (lf 13134568224772871192612))) (node (node (node (lf 368657) (lf 139104127639725) (lf 368657) (lf 368657)) (node (lf 125906229502117) (lf 3539273) (lf 125906229502117) (lf 125906229502117)) (node (lf 68723570810909) (lf 131954281152576) (lf 68723570810909) (lf 68723570810909)) (lf 14430150867)) (node (node (lf 12013756563) (lf 1666398938913718322) (lf 12013756563) (lf 12013756563)) (node (lf 1053944579064430763) (lf 3391859) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 12953575585) (lf 16711885013)) (node (node (lf 119307280490633) (lf 3326211) (lf 119307280490633) (lf 119307280490633)) (node (lf 8855234388183685070992) (lf 1187847) (lf 8855234388183685070992) (lf 8855234388183685070992)) (lf 118211393167559) (lf 69825364418639)) (node (node (lf 6375596055) (lf 3424553) (lf 6375596055) (lf 6375596055)) (node (lf 1405158271937216536) (lf 16912621692) (lf 1405158271937216536) (lf 1405158271937216536)) (lf 7315529805) (lf 1612345298024710182))) (node (node (node (lf 1679517) (lf 69826438291503) (lf 1679517) (lf 1679517)) (node (lf 127005338443943) (lf 3473749) (lf 127005338443943) (lf 127005338443943)) (node (lf 139101174472861) (lf 125358553464916) (lf 139101174472861) (lf 139101174472861)) (lf 1531274456545771540)) (node (node (lf 99516071190675) (lf 1711436586065690684) (lf 99516071190675) (lf 99516071190675)) (node (lf 11879686309) (lf 3359103) (lf 11879686309) (lf 11879686309)) (lf 13624729795) (lf 104576584816600607743361050)) (node (node (lf 50031738707987) (lf 3326221) (lf 50031738707987) (lf 50031738707987)) (node (lf 1466531) (lf 14228185172) (lf 1466531) (lf 1466531)) (lf 1477224663142154308) (lf 140202699612367)) (node (node (lf 35736342732825) (lf 3375413) (lf 35736342732825) (lf 35736342732825)) (node (lf 136901614280857) (lf 138548666662936) (lf 136901614280857) (lf 136901614280857)) (lf 5436465227) (lf 136905372803303))))) (node (node (node (node (node (lf 286725) (lf 128108608430249) (lf 286725) (lf 286725)) (node (lf 10805829785) (lf 3522869) (lf 10805829785) (lf 10805829785)) (node (lf 9150449853405299277976) (lf 109962437656616) (lf 9150449853405299277976) (lf 9150449853405299277976)) (lf 6375989323)) (node (node (lf 647185) (lf 132507192090799) (lf 647185) (lf 647185)) (node (lf 15503581351) (lf 3424599) (lf 15503581351) (lf 15503581351)) (node (lf 9298023808194401697948) (lf 138552693194836) (lf 9298023808194401697948) (lf 9298023808194401697948)) (lf 119311307530389)) (node (node (lf 99516339658901) (lf 16980353213) (lf 99516339658901) (lf 99516339658901)) (node (lf 15906349229) (lf 3506559) (lf 15906349229) (lf 15906349229)) (lf 42336097181763) (lf 121510733373595)) (node (node (lf 120407194837147) (lf 3293455) (lf 120407194837147) (lf 120407194837147)) (node (lf 33538930286643) (lf 15301640199) (lf 33538930286643) (lf 33538930286643)) (lf 1477224663142137864) (lf 14967087313))) (node (node (node (lf 1089541) (lf 9150666052578913616040) (lf 1089541) (lf 1089541)) (node (lf 11208532131) (lf 3309887) (lf 11208532131) (lf 11208532131)) (node (lf 103916399648923) (lf 119858847760436) (lf 103916399648923) (lf 103916399648923)) (lf 8781650092566125297862)) (node (node (lf 927837191354318982) (lf 1974385) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 128104447402121) (lf 3195235) (lf 128104447402121) (lf 128104447402121)) (node (lf 106115691405487) (lf 139652607492186) (lf 106115691405487) (lf 106115691405487)) (lf 12617996332616565440534)) (node (node (lf 10268893331) (lf 17114833137) (lf 10268893331) (lf 10268893331)) (node (lf 16040468655) (lf 12482723845) (lf 16040468655) (lf 16040468655)) (lf 117111747289283) (lf 68725718556749)) (node (node (lf 2214830101) (lf 3473689) (lf 2214830101) (lf 2214830101)) (node (lf 103916265447589) (lf 11274616849) (lf 103916265447589) (lf 103916265447589)) (lf 8560262142083443769480) (lf 6913024067))) (node (node (node (lf 1368199) (lf 68726792429645) (lf 1368199) (lf 1368199)) (node (lf 88255274378863047984037892) (lf 3227973) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 131953878499386) (lf 33539064504365) (lf 33539064504365)) (lf 8855378520966094717072)) (node (node (lf 3422740499) (lf 16175177937) (lf 3422740499) (lf 3422740499)) (node (lf 102816082665643) (lf 3342701) (lf 102816082665643) (lf 102816082665643)) (node (lf 35738356228145) (lf 16644964464) (lf 35738356228145) (lf 35738356228145)) (lf 14564384981)) (node (node (lf 10330428900450345598996) (lf 1974465) (lf 10330428900450345598996) (lf 10330428900450345598996)) (node (lf 91880723694654925561987088) (lf 1916933) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (lf 47834058006599) (lf 16980353229)) (node (node (lf 14832607389) (lf 3178789) (lf 14832607389) (lf 14832607389)) (node (lf 104465954128022) (lf 15301640209) (lf 104465954128022) (lf 104465954128022)) (lf 129207314768067) (lf 130307497435301))) (node (node (node (lf 368669) (lf 9298240007368016167116) (lf 368669) (lf 368669)) (node (lf 8412526040113757855876) (lf 3342667) (lf 8412526040113757855876) (lf 8412526040113757855876)) (node (lf 106115557187741) (lf 117661166649416) (lf 106115557187741) (lf 106115557187741)) (lf 14430134467)) (node (node (lf 46730922074131) (lf 16711884985) (lf 46730922074131) (lf 46730922074131)) (node (lf 3288703013) (lf 3252619) (lf 3288703013) (lf 3288703013)) (lf 4765294659) (lf 16711885001)) (node (node (lf 7969822186296669536392) (lf 3514795) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 3959857203) (lf 11274616839) (lf 3959857203) (lf 3959857203)) (lf 127008023044291) (lf 14967070927)) (node (node (lf 12819112095) (lf 3195179) (lf 12819112095) (lf 12819112095)) (node (lf 12953526441) (lf 102264782405656) (lf 12953526441) (lf 12953526441)) (lf 14027432139) (lf 128108608413863)))) (node (node (node (node (lf 548899) (lf 136904835899593) (lf 548899) (lf 548899)) (node (lf 12953329817) (lf 3277113) (lf 12953329817) (lf 12953329817)) (node (lf 33539064422427) (lf 125355600674856) (lf 33539064422427) (lf 33539064422427)) (lf 7449862223)) (node (node (lf 647199) (lf 140203773485287) (lf 647199) (lf 647199)) (node (lf 31338833174565) (lf 3359067) (lf 31338833174565) (lf 31338833174565)) (node (lf 1564735) (lf 126458199326806) (lf 1564735) (lf 1564735)) (lf 121510330671253)) (node (node (lf 6641530511650192507012) (lf 69826438225983) (lf 6641530511650192507012) (lf 6641530511650192507012)) (node (lf 4228259887) (lf 1089543) (lf 4228259887) (lf 4228259887)) (lf 55530505150531) (lf 120410684874907)) (node (node (lf 102815008776339) (lf 3522835) (lf 102815008776339) (lf 102815008776339)) (node (lf 33538661834773) (lf 1916935) (lf 33538661834773) (lf 33538661834773)) (lf 128107132035271) (lf 1827025))) (node (node (node (lf 565253) (lf 131407411765419) (lf 565253) (lf 565253)) (node (lf 12013854883) (lf 3440961) (lf 12013854883) (lf 12013854883)) (node (lf 105015911211163) (lf 131953475846196) (lf 105015911211163) (lf 105015911211163)) (lf 62127843418185)) (node (node (lf 401425) (lf 62129722499121) (lf 401425) (lf 401425)) (node (lf 128105521225897) (lf 3424613) (lf 128105521225897) (lf 128105521225897)) (node (lf 17114341567) (lf 16644866148) (lf 17114341567) (lf 17114341567)) (lf 12617996332616565440534)) (node (node (lf 14429659287) (lf 2089209) (lf 14429659287) (lf 14429659287)) (node (lf 12819226791) (lf 13422362629) (lf 12819226791) (lf 12819226791)) (lf 125907840344261) (lf 14832853205)) (node (node (lf 6241361941) (lf 3195163) (lf 6241361941) (lf 6241361941)) (node (lf 846777897163571364) (lf 12482723857) (lf 846777897163571364) (lf 846777897163571364)) (lf 50033081278531) (lf 59930162520133))) (node (node (node (lf 79790579942186610048679940) (lf 132507057873125) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 125905424130211) (lf 3227975) (lf 125905424130211) (lf 125905424130211)) (node (lf 68723570860061) (lf 109964048269376) (lf 68723570860061) (lf 68723570860061)) (lf 5704933443)) (node (node (lf 10134659219) (lf 8892402629997261095088) (lf 10134659219) (lf 10134659219)) (node (lf 129205167038635) (lf 3375473) (lf 129205167038635) (lf 129205167038635)) (node (lf 11806208975238779568176) (lf 17047683198) (lf 11806208975238779568176) (lf 11806208975238779568176)) (lf 14564384969)) (node (node (lf 88520954929301) (lf 3195139) (lf 88520954929301) (lf 88520954929301)) (node (lf 132503030849709) (lf 2031621) (lf 132503030849709) (lf 132503030849709)) (lf 56630687883331) (lf 9298154428528259072156)) (node (node (lf 2214846487) (lf 3162407) (lf 2214846487) (lf 2214846487)) (node (lf 1515577) (lf 1916945) (lf 1515577) (lf 1515577)) (lf 1679437) (lf 129757741613220))) (node (node (node (lf 1286289) (lf 1957999) (lf 1286289) (lf 1286289)) (node (lf 56628003266595) (lf 3178833) (lf 56628003266595) (lf 56628003266595)) (node (lf 139100906021045) (lf 15705112648) (lf 139100906021045) (lf 139100906021045)) (lf 8043744303020015894674)) (node (node (lf 29139004497941) (lf 8389615675) (lf 29139004497941) (lf 29139004497941)) (node (lf 7315234853) (lf 3375485) (lf 7315234853) (lf 7315234853)) (lf 5570617411) (lf 9150562459341049888920)) (node (node (lf 32437673631771) (lf 3211529) (lf 32437673631771) (lf 32437673631771)) (node (lf 3959840787) (lf 12482723847) (lf 3959840787) (lf 3959840787)) (lf 8486466154191170060422) (lf 17114587351)) (node (node (lf 12819095703) (lf 3522861) (lf 12819095703) (lf 12819095703)) (node (lf 16711622825) (lf 117657945423896) (lf 16711622825) (lf 16711622825)) (lf 14027432133) (lf 127558852591782)))) (node (node (node (node (lf 1597573) (lf 136905372803241) (lf 1597573) (lf 1597573)) (node (lf 2885984291) (lf 3440955) (lf 2885984291) (lf 2885984291)) (node (lf 94905178124558541550665770) (lf 16644374568) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (lf 14966989007)) (node (node (lf 1433745) (lf 140203773485231) (lf 1433745) (lf 1433745)) (node (lf 10920724719606218145828) (lf 3277149) (lf 10920724719606218145828) (lf 10920724719606218145828)) (node (lf 69823350956079) (lf 138552827412566) (lf 69823350956079) (lf 69823350956079)) (lf 972894631594852500)) (node (node (lf 7822230220957885309060) (lf 14093884496544365527102) (lf 7822230220957885309060) (lf 7822230220957885309060)) (node (lf 7449468971) (lf 1089553) (lf 7449468971) (lf 7449468971)) (lf 55531042054213) (lf 990912328639266970)) (node (node (lf 837756402579759250) (lf 3277077) (lf 837756402579759250) (lf 837756402579759250)) (node (lf 93089501971846011145191444) (lf 2031623) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (lf 128107132035269) (lf 1810641))) (node (node (node (lf 1613957) (lf 129758144315562) (lf 1613957) (lf 1613957)) (node (lf 29139809902627) (lf 3547567) (lf 29139809902627) (lf 29139809902627)) (node (lf 855787295844155546) (lf 105565599039546) (lf 855787295844155546) (lf 855787295844155546)) (lf 14027448525)) (node (node (lf 1450129) (lf 13577312605488510795824) (lf 1450129) (lf 1450129)) (node (lf 8560118005452542083208) (lf 3359079) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 140200551866543) (lf 131956831289446) (lf 140200551866543) (lf 140200551866543)) (lf 122609976631447)) (node (node (lf 14429708439) (lf 16980582641) (lf 14429708439) (lf 14429708439)) (node (lf 1450033) (lf 14362001413) (lf 1450033) (lf 1450033)) (lf 8412634141899923931268) (lf 121510733455565)) (node (node (lf 10537361557) (lf 3522845) (lf 10537361557) (lf 10537361557)) (node (lf 846777897163456660) (lf 13422362641) (lf 846777897163456660) (lf 846777897163456660)) (lf 120410416455883) (lf 1603340847750594628))) (node (node (node (lf 7379382255801213173892) (lf 130307900350669) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 99517413531813) (lf 3424585) (lf 99517413531813) (lf 99517413531813)) (node (lf 68723839311917) (lf 125357211287616) (lf 68723839311917) (lf 68723839311917)) (lf 5839151123)) (node (node (lf 10403111059) (lf 811091) (lf 10403111059) (lf 10403111059)) (node (lf 129205167022243) (lf 3482023) (lf 129205167022243) (lf 129205167022243)) (lf 11806208974138999439392) (lf 119311441666201)) (node (node (lf 88520954929289) (lf 3260675) (lf 88520954929289) (lf 88520954929289)) (node (lf 132503030833321) (lf 17046683653) (lf 132503030833321) (lf 132503030833321)) (lf 113812943986883) (lf 52232909938719)) (node (node (lf 4228112411) (lf 3309863) (lf 4228112411) (lf 4228112411)) (node (lf 35737953443865) (lf 2031633) (lf 35737953443865) (lf 35737953443865)) (lf 7315497035) (lf 61029808136231))) (node (node (node (lf 1417349) (lf 69826572574799) (lf 1417349) (lf 1417349)) (node (lf 11342766243) (lf 3375445) (lf 11342766243) (lf 11342766243)) (node (lf 106115557138589) (lf 139651399532616) (lf 106115557138589) (lf 106115557138589)) (lf 46734814781461)) (node (node (lf 83417800140907063963435012) (lf 2072701) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 11611234469) (lf 3473789) (lf 11611234469) (lf 11611234469)) (lf 13356277955) (lf 51133398212635)) (node (node (lf 50031738724379) (lf 3244301) (lf 50031738724379) (lf 50031738724379)) (node (lf 12148170915) (lf 13422362631) (lf 12148170915) (lf 12148170915)) (lf 44535120453701) (lf 122610245099727)) (node (node (lf 1318945) (lf 3309873) (lf 1318945) (lf 1318945)) (node (lf 136902151184565) (lf 15704719384) (lf 136902151184565) (lf 136902151184565)) (lf 15906611405) (lf 136904835916005)))) (node (node (node (node (lf 1335443) (lf 9150666052579048063144) (lf 1335443) (lf 1335443)) (node (lf 3422871587) (lf 3277117) (lf 3422871587) (lf 3422871587)) (node (lf 94905178124557991190806554) (lf 105565196386356) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 16040714443)) (node (node (lf 1695879) (lf 9372026984762366017710) (lf 1695879) (lf 1695879)) (node (lf 10920724719606218129416) (lf 3318163) (lf 10920724719606218129416) (lf 10920724719606218129416)) (node (lf 11732417495893935505438) (lf 15705260122) (lf 11732417495893935505438) (lf 11732417495893935505438)) (lf 52232641470535)) (node (node (lf 47830836371475) (lf 17114587327) (lf 47830836371475) (lf 47830836371475)) (node (lf 91277957943850287122169894) (lf 11274616837) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 97926681115943859833552900) (lf 68725718605909)) (node (node (lf 2214830107) (lf 3277079) (lf 2214830107) (lf 2214830107)) (node (lf 11363464594523139899412) (lf 17046683655) (lf 11363464594523139899412) (lf 11363464594523139899412)) (lf 8560262142083443769540) (lf 999920078052524192))) (node (node (node (lf 319495) (lf 62129722662989) (lf 319495) (lf 319495)) (node (lf 55528357437477) (lf 3457347) (lf 55528357437477) (lf 55528357437477)) (node (lf 35738222026805) (lf 119859250413626) (lf 35738222026805) (lf 35738222026805)) (lf 14027432137)) (node (node (lf 1812111379) (lf 132507192107217) (lf 1812111379) (lf 1812111379)) (node (lf 32438747488291) (lf 3506535) (lf 32438747488291) (lf 32438747488291)) (node (lf 9371810785588751483038) (lf 16108044400) (lf 9371810785588751483038) (lf 9371810785588751483038)) (lf 999917878962176150)) (node (node (lf 13745439023113) (lf 2072769) (lf 13745439023113) (lf 13745439023113)) (node (lf 35737416605737) (lf 15301640197) (lf 35737416605737) (lf 35737416605737)) (lf 1630279) (lf 139103053766813)) (node (node (lf 12684894365) (lf 3178785) (lf 12684894365) (lf 12684894365)) (node (lf 12819308695) (lf 14362001425) (lf 12819308695) (lf 12819308695)) (lf 129207314784459) (lf 1603340847750348836))) (node (node (node (lf 630801) (lf 132507057823949) (lf 630801) (lf 630801)) (node (lf 6641602578041397330052) (lf 3162443) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 95507501207548606221221916) (lf 16644571200) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (lf 14698586323)) (node (node (lf 14161240211) (lf 1728691) (lf 14161240211) (lf 14161240211)) (node (lf 1053944579064422562) (lf 3424627) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 12953559225) (lf 14564368537)) (node (node (lf 119309428007061) (lf 3350935) (lf 119309428007061) (lf 119309428007061)) (node (lf 8855301943827497320592) (lf 1105937) (lf 8855301943827497320592) (lf 8855301943827497320592)) (lf 127007486189767) (lf 69825364418591)) (node (node (lf 6375858207) (lf 3457321) (lf 6375858207) (lf 6375858207)) (node (lf 12953526453) (lf 17046683665) (lf 12953526453) (lf 12953526453)) (lf 6241755205) (lf 1612349146650951718))) (node (node (node (lf 1679533) (lf 13503521126143398363182) (lf 1679533) (lf 1679533)) (node (lf 15503532199) (lf 3490133) (lf 15503532199) (lf 15503532199)) (node (lf 139100905971885) (lf 126458065109076) (lf 139100905971885) (lf 139100905971885)) (lf 1531270608053633044)) (node (node (lf 117108257235091) (lf 1711436586065559612) (lf 117108257235091) (lf 117108257235091)) (node (lf 12685025453) (lf 3383707) (lf 12685025453) (lf 12685025453)) (lf 14161600707) (lf 104576584825607806998102042)) (node (node (lf 10404224882845128286226) (lf 3162383) (lf 10404224882845128286226) (lf 10404224882845128286226)) (node (lf 1466515) (lf 14362001415) (lf 1466515) (lf 1466515)) (lf 12101424440460528091144) (lf 140202699612319)) (node (node (lf 10625473221738958618640) (lf 3391797) (lf 10625473221738958618640) (lf 10625473221738958618640)) (node (lf 106115288604825) (lf 139648178307096) (lf 106115288604825) (lf 106115288604825)) (lf 5436465223) (lf 132506789404873))))) (node (node (node (node (node (lf 286727) (lf 136905372803301) (lf 286727) (lf 286727)) (node (lf 12953329823) (lf 3178809) (lf 12953329823) (lf 12953329823)) (node (lf 1531963) (lf 116559507521576) (lf 1531963) (lf 1531963)) (lf 7449731147)) (node (node (lf 385031) (lf 132507192058063) (lf 385031) (lf 385031)) (node (lf 8486285992611741450374) (lf 3473751) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 9298023808194401632412) (lf 139652204838996) (lf 9298023808194401632412) (lf 9298023808194401632412)) (lf 121510330785989)) (node (node (lf 117108525703317) (lf 139104060407996) (lf 117108525703317) (lf 117108525703317)) (node (lf 8707709976289488486564) (lf 3539327) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 46734143692867) (lf 122610245066955)) (node (node (lf 102814874558611) (lf 3326223) (lf 102814874558611) (lf 102814874558611)) (node (lf 31339638579237) (lf 15301927012) (lf 31339638579237) (lf 31339638579237)) (lf 114912455614661) (lf 1827037))) (node (node (node (lf 73733) (lf 131407546245323) (lf 73733) (lf 73733)) (node (lf 11476967587) (lf 3350935) (lf 11476967587) (lf 11476967587)) (node (lf 103916399583387) (lf 125356405981236) (lf 103916399583387) (lf 103916399583387)) (lf 1712209)) (node (node (lf 1187857) (lf 62129856946257) (lf 1187857) (lf 1187857)) (node (lf 128104984289445) (lf 3228003) (lf 128104984289445) (lf 128104984289445)) (node (lf 106115691405471) (lf 126459138850916) (lf 106115691405471) (lf 106115691405471)) (lf 1540282755446358038)) (node (node (lf 118207768879251) (lf 2089213) (lf 118207768879251) (lf 118207768879251)) (node (lf 11745452199) (lf 12483338298) (lf 11745452199) (lf 11745452199)) (lf 125907840311491) (lf 68725718556701)) (node (node (lf 4093911069) (lf 3490073) (lf 4093911069) (lf 4093911069)) (node (lf 103916265447573) (lf 11275477032) (lf 103916265447573) (lf 103916265447573)) (lf 8560262142083443753096) (lf 6913024035))) (node (node (node (lf 1630343) (lf 68726792429613) (lf 1630343) (lf 1630343)) (node (lf 88255274414894044026257412) (lf 3342661) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 33539064504349) (lf 16644522042) (lf 33539064504349) (lf 33539064504349)) (lf 1728595)) (node (node (lf 3422773267) (lf 16175177905) (lf 3422773267) (lf 3422773267)) (node (lf 129204361732267) (lf 3285391) (lf 129204361732267) (lf 129204361732267)) (node (lf 35738356162593) (lf 138554572243056) (lf 35738356162593) (lf 35738356162593)) (lf 119311441764553)) (node (node (lf 10330428896601853558792) (lf 1144052860462170304) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 91882494582086001678942224) (lf 1917061) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 56630151028807) (lf 16980353181)) (node (node (lf 8117414157133615939732) (lf 3195173) (lf 8117414157133615939732) (lf 8117414157133615939732)) (node (lf 101167016493206) (lf 15302008932) (lf 101167016493206) (lf 101167016493206)) (lf 981897982156300482) (lf 129757943210180))) (node (node (node (lf 630813) (lf 9298240007368016167084) (lf 630813) (lf 630813)) (node (lf 1368103) (lf 3490125) (lf 1368103) (lf 1368103)) (node (lf 139101174472891) (lf 119860189937736) (lf 139101174472891) (lf 139101174472891)) (lf 14430134419)) (node (node (lf 29139004465171) (lf 136904768684216) (lf 29139004465171) (lf 29139004465171)) (node (lf 4094042157) (lf 3449251) (lf 4094042157) (lf 4094042157)) (lf 5033730115) (lf 14564270233)) (node (node (lf 7969822190145161576584) (lf 3547567) (lf 7969822190145161576584) (lf 7969822190145161576584)) (node (lf 3557187619) (lf 11275395112) (lf 3557187619) (lf 3557187619)) (lf 127008023109831) (lf 17114587355)) (node (node (lf 10671579287) (lf 3244331) (lf 10671579287) (lf 10671579287)) (node (lf 12953526425) (lf 105563317338136) (lf 12953526425) (lf 12953526425)) (lf 13758980293) (lf 131407143297191)))) (node (node (node (node (lf 9518817198302440767492) (lf 136904835899561) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 7084274890716363292816) (lf 3309881) (lf 7084274890716363292816) (lf 7084274890716363292816)) (node (lf 67624059232283) (lf 126455112319016) (lf 67624059232283) (lf 67624059232283)) (lf 100949364644900102929465414)) (node (node (lf 647215) (lf 131407411994831) (lf 647215) (lf 647215)) (node (lf 31339370061861) (lf 3391835) (lf 31339370061861) (lf 31339370061861)) (node (lf 35738356244527) (lf 15705227350) (lf 35738356244527) (lf 35738356244527)) (lf 990910679573217476)) (node (node (lf 7822122132367603810436) (lf 1720444884832075870) (lf 7822122132367603810436) (lf 7822122132367603810436)) (node (lf 7449485359) (lf 1106053) (lf 7449485359) (lf 7449485359)) (lf 55531042021443) (lf 999920078253867210)) (node (node (lf 120407194820755) (lf 3178773) (lf 120407194820755) (lf 120407194820755)) (node (lf 29140480991253) (lf 1917063) (lf 29140480991253) (lf 29140480991253)) (lf 114912455614601) (lf 1826977))) (node (node (node (lf 1122437) (lf 130857723322570) (lf 1122437) (lf 1122437)) (node (lf 12013887651) (lf 3473729) (lf 12013887651) (lf 12013887651)) (node (lf 102816351084699) (lf 16644472884) (lf 102816351084699) (lf 102816351084699)) (lf 12396576851988690042896)) (node (node (lf 663569) (lf 1657386792662171728) (lf 663569) (lf 663569)) (node (lf 6789194545579406164104) (lf 3457381) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12819325103) (lf 138553766936676) (lf 12819325103) (lf 12819325103)) (lf 119311441748167)) (node (node (lf 10671546515) (lf 17114800321) (lf 10671546515) (lf 10671546515)) (node (lf 16040452263) (lf 13422862408) (lf 16040452263) (lf 16040452263)) (lf 125908377215173) (lf 14832853197)) (node (node (lf 6241624093) (lf 3244315) (lf 6241624093) (lf 6241624093)) (node (lf 846777897163571348) (lf 12483436602) (lf 846777897163571348) (lf 846777897163571348)) (lf 1486230763086635074) (lf 59930162520101))) (node (node (node (lf 79791760533807327459983364) (lf 132507057873101) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 99517413499043) (lf 3342663) (lf 99517413499043) (lf 99517413499043)) (node (lf 35738221977645) (lf 116561118134336) (lf 35738221977645) (lf 35738221977645)) (lf 5704933395)) (node (node (lf 10403094675) (lf 1007715) (lf 10403094675) (lf 10403094675)) (node (lf 102816082649251) (lf 3408241) (lf 102816082649251) (lf 102816082649251)) (node (lf 11806208975238779568160) (lf 139654889193596) (lf 11806208975238779568160) (lf 11806208975238779568160)) (lf 16711885015)) (node (node (lf 84122774184073) (lf 3219847) (lf 84122774184073) (lf 84122774184073)) (node (lf 106114751783081) (lf 2031749) (lf 106114751783081) (lf 106114751783081)) (lf 56630687948871) (lf 1826911)) (node (node (lf 4228128799) (lf 3211559) (lf 4228128799) (lf 4228128799)) (node (lf 35737953542185) (lf 1917073) (lf 35737953542185) (lf 35737953542185)) (lf 5436448843) (lf 1062977070777794724))) (node (node (node (lf 1417361) (lf 69826572574823) (lf 1417361) (lf 1417361)) (node (lf 10846892702916925472774) (lf 3211601) (lf 10846892702916925472774) (lf 10846892702916925472774)) (node (lf 139100906021037) (lf 131954818023496) (lf 139100906021037) (lf 139100906021037)) (lf 1744981)) (node (node (lf 46731190542357) (lf 8523833435) (lf 46731190542357) (lf 46731190542357)) (node (lf 7315365933) (lf 3391869) (lf 7315365933) (lf 7315365933)) (lf 6644359235) (lf 1794139)) (node (node (lf 50029859676187) (lf 3293449) (lf 50029859676187) (lf 50029859676187)) (node (lf 11289668610479358230546) (lf 12483354682) (lf 11289668610479358230546) (lf 11289668610479358230546)) (lf 8486466157489772093574) (lf 14967038111)) (node (node (lf 14966579351) (lf 3457327) (lf 14966579351) (lf 14966579351)) (node (lf 16711622809) (lf 119856968712216) (lf 16711622809) (lf 16711622809)) (lf 15906513101) (lf 1071984270166769830)))) (node (node (node (node (lf 1204359) (lf 132506789159081) (lf 1204359) (lf 1204359)) (node (lf 3422855203) (lf 3506491) (lf 3422855203) (lf 3422855203)) (node (lf 94905178124558541550665754) (lf 138549740404776) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (lf 16040730831)) (node (node (lf 1695889) (lf 140203773452495) (lf 1695889) (lf 1695889)) (node (lf 10920688686960707141640) (lf 3342685) (lf 10920688686960707141640) (lf 10920688686960707141640)) (node (lf 69823350956063) (lf 139652339056726) (lf 69823350956063) (lf 69823350956063)) (lf 990909030104334484)) (node (node (lf 1237015) (lf 1720444884026638398) (lf 1237015) (lf 1237015)) (node (lf 4228243495) (lf 1187973) (lf 4228243495) (lf 4228243495)) (lf 55531042086981) (lf 999919527894007962)) (node (node (lf 981871590655615122) (lf 3162391) (lf 981871590655615122) (lf 981871590655615122)) (node (lf 11363464596172608782372) (lf 2031751) (lf 11363464596172608782372) (lf 11363464596172608782372)) (lf 128107668906181) (lf 1810593))) (node (node (node (lf 1105927) (lf 130857655943338) (lf 1105927) (lf 1105927)) (node (lf 55528088969251) (lf 3359043) (lf 55528088969251) (lf 55528088969251)) (node (lf 846779546229620890) (lf 109963645616186) (lf 846779546229620890) (lf 846779546229620890)) (lf 14027448521)) (node (node (lf 1712273) (lf 1657386792661942320) (lf 1712273) (lf 1712273)) (node (lf 8560118009301034123400) (lf 3408231) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 140200551866527) (lf 16644882534) (lf 140200551866527) (lf 140200551866527)) (lf 118211661586583)) (node (node (lf 7895918115861830975622) (lf 2072825) (lf 7895918115861830975622) (lf 7895918115861830975622)) (node (lf 35737416622121) (lf 14362386518) (lf 35737416622121) (lf 35737416622121)) (lf 8412670170696942895236) (lf 139103053766869)) (node (node (lf 12684861595) (lf 3408159) (lf 12684861595) (lf 12684861595)) (node (lf 12416606375) (lf 13422960712) (lf 12416606375) (lf 12416606375)) (lf 129206509478091) (lf 1603340847750594596))) (node (node (node (lf 7379454313395251101828) (lf 130307900350637) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 125905692598437) (lf 3457353) (lf 125905692598437) (lf 125905692598437)) (node (lf 68723839311901) (lf 126456722931776) (lf 68723839311901) (lf 68723839311901)) (lf 6107586627)) (node (node (lf 12013723795) (lf 811059) (lf 12013723795) (lf 12013723795)) (node (lf 837765199746654370) (lf 3539313) (lf 837765199746654370) (lf 837765199746654370)) (lf 12953575613) (lf 136903762043033)) (node (node (lf 101715631349911) (lf 3285391) (lf 101715631349911) (lf 101715631349911)) (node (lf 132504104607913) (lf 17046741118) (lf 132504104607913) (lf 132504104607913)) (lf 118210990497987) (lf 69825364451407)) (node (node (lf 6375596059) (lf 3375401) (lf 6375596059) (lf 6375596059)) (node (lf 1405158271937314840) (lf 2031761) (lf 1405158271937314840) (lf 1405158271937314840)) (lf 5436448837) (lf 1612349146651181126))) (node (node (node (lf 1679493) (lf 69826572574767) (lf 1679493) (lf 1679493)) (node (lf 127004935774371) (lf 3391829) (lf 127004935774371) (lf 127004935774371)) (node (lf 139101174472885) (lf 117661971955796) (lf 139101174472885) (lf 139101174472885)) (lf 51132995510293)) (node (node (lf 83418980732527781374738436) (lf 68726792364093) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 12684992683) (lf 3506557) (lf 12684992683) (lf 12684992683)) (lf 13624713411) (lf 104576584825608357357961290)) (node (node (lf 50029859659795) (lf 3260685) (lf 50029859659795) (lf 50029859659795)) (node (lf 12148170899) (lf 13422878792) (lf 12148170899) (lf 12148170899)) (lf 44535120453641) (lf 140202699612375)) (node (node (lf 35736342749213) (lf 3227955) (lf 35736342749213) (lf 35736342749213)) (node (lf 101716973658265) (lf 131951596797976) (lf 101716973658265) (lf 101716973658265)) (lf 8707854109071898132676) (lf 128108608659657)))) (node (node (node (node (lf 1597587) (lf 8855486620552901755048) (lf 1597587) (lf 1597587)) (node (lf 6644097059) (lf 3162431) (lf 6644097059) (lf 6644097059)) (node (lf 105016045559979) (lf 109963242962996) (lf 105016045559979) (lf 105016045559979)) (lf 14966972615)) (node (node (lf 1433759) (lf 8855513644349823500462) (lf 1433759) (lf 1433759)) (node (lf 101716168335525) (lf 3342687) (lf 101716168335525) (lf 101716168335525)) (node (lf 11732696719620923834398) (lf 131956025983066) (lf 11732696719620923834398) (lf 11732696719620923834398)) (lf 52232641470487)) (node (node (lf 10256524826167014998022) (lf 140203773386943) (lf 10256524826167014998022) (lf 10256524826167014998022)) (node (lf 11879702699) (lf 11275378728) (lf 11879702699) (lf 11879702699)) (lf 112713432342723) (lf 51133398294557)) (node (node (lf 1946378261) (lf 3375385) (lf 1946378261) (lf 1946378261)) (node (lf 11363464596172608667668) (lf 17046757502) (lf 11363464596172608667668) (lf 11363464596172608667668)) (lf 7969930299079227113608) (lf 6913040483))) (node (node (node (lf 581639) (lf 62129722662957) (lf 581639) (lf 581639)) (node (lf 55528894308389) (lf 3490115) (lf 55528894308389) (lf 55528894308389)) (node (lf 35738222026797) (lf 125356808634426) (lf 35738222026797) (lf 35738222026797)) (lf 132505178579145)) (node (node (lf 3422724115) (lf 16175194345) (lf 3422724115) (lf 3422724115)) (node (lf 10994520702001000833058) (lf 3539303) (lf 10994520702001000833058) (lf 10994520702001000833058)) (node (lf 1581121) (lf 2031850) (lf 1581121) (lf 1581121)) (lf 972895731106496662)) (node (node (lf 31337759301653) (lf 2040049) (lf 31337759301653) (lf 31337759301653)) (node (lf 62125695672361) (lf 15301910628) (lf 62125695672361) (lf 62125695672361)) (lf 43435608825923) (lf 14832804045)) (node (node (lf 14832378013) (lf 3211553) (lf 14832378013) (lf 14832378013)) (node (lf 12416508055) (lf 14362484822) (lf 12416508055) (lf 12416508055)) (lf 120410416439491) (lf 130307766132933))) (node (node (node (lf 237573) (lf 132507057823917) (lf 237573) (lf 237573)) (node (lf 8412490009117514285188) (lf 3195211) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 95509714816837451367415836) (lf 138551351017536) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (lf 14295916739)) (node (node (lf 7748434236364146507923) (lf 1720498) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 1417261) (lf 3473779) (lf 1417261) (lf 1417261)) (lf 12953559201) (lf 136903762026697)) (node (node (lf 6789122479188201341064) (lf 3416479) (lf 6789122479188201341064) (lf 6789122479188201341064)) (node (lf 8855301943827497287824) (lf 1187975) (lf 8855301943827497287824) (lf 8855301943827497287824)) (lf 127008023060679) (lf 12913148743045081579550)) (node (node (lf 86441664369572614550798358) (lf 3506473) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (node (lf 12416622761) (lf 17046839422) (lf 12416622761) (lf 12416622761)) (lf 7315497029) (lf 13208364209366475784230))) (node (node (node (lf 918828892453732484) (lf 13503584176538181550126) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 11745419427) (lf 3539285) (lf 11745419427) (lf 11745419427)) (node (lf 139100905971869) (lf 15705210964) (lf 139100905971869) (lf 139100905971869)) (lf 12544200348022960848916)) (node (node (lf 99516339626131) (lf 14020088513050138345532) (lf 99516339626131) (lf 99516339626131)) (node (lf 15906250925) (lf 3408255) (lf 15906250925) (lf 15906250925)) (lf 14161633475) (lf 122610379350219)) (node (node (lf 10404368998033204142098) (lf 3211535) (lf 10404368998033204142098) (lf 10404368998033204142098)) (node (lf 12550824099) (lf 14362402902) (lf 12550824099) (lf 12550824099)) (lf 12101424440460528091144) (lf 140202699579599)) (node (node (lf 10625612834976808796176) (lf 3424565) (lf 10625612834976808796176) (lf 10625612834976808796176)) (node (lf 136902151184553) (lf 98967321215016) (lf 136902151184553) (lf 136902151184553)) (lf 6376005711) (lf 132506789404841))))) (node (node (node (node (node (lf 286739) (lf 132506789388489) (lf 286739) (lf 286739)) (node (lf 10805813401) (lf 3211577) (lf 10805813401) (lf 10805813401)) (node (lf 34638710399003) (lf 117659019165736) (lf 34638710399003) (lf 34638710399003)) (lf 6375989319)) (node (node (lf 647175) (lf 132507192058031) (lf 647175) (lf 647175)) (node (lf 1384489) (lf 3490135) (lf 1384489) (lf 1384489)) (node (lf 9298010295745849426076) (lf 119861129461846) (lf 9298010295745849426076) (lf 9298010295745849426076)) (lf 121510330785941)) (node (node (lf 117110136316053) (lf 2089087) (lf 117110136316053) (lf 117110136316053)) (node (lf 1433647) (lf 57349) (lf 1433647) (lf 1433647)) (lf 55530236715075) (lf 122610245066907)) (node (node (lf 120407060603027) (lf 3424531) (lf 120407060603027) (lf 120407060603027)) (node (lf 31339638579221) (lf 15435874311) (lf 31339638579221) (lf 31339638579221)) (lf 119310502125765) (lf 1827033))) (node (node (node (lf 172037) (lf 131407546245291) (lf 172037) (lf 172037)) (node (lf 12013838499) (lf 3375425) (lf 12013838499) (lf 12013838499)) (node (lf 105015911276715) (lf 126455917625396) (lf 105015911276715) (lf 105015911276715)) (lf 62127843434573)) (node (node (lf 139273) (lf 62129856946225) (lf 139273) (lf 139273)) (node (lf 101716168319113) (lf 3375461) (lf 101716168319113) (lf 101716168319113)) (node (lf 12953575599) (lf 15705342052) (lf 12953575599) (lf 12953575599)) (lf 1540278906820018198)) (node (node (lf 10671562903) (lf 17114833089) (lf 10671562903) (lf 10671562903)) (node (lf 12819226795) (lf 12885426181) (lf 12819226795) (lf 12819226795)) (lf 125908377182403) (lf 12839352759550854397980)) (node (node (lf 6241394717) (lf 3522841) (lf 6241394717) (lf 6241394717)) (node (lf 101716973625493) (lf 12080021521) (lf 101716973625493) (lf 101716973625493)) (lf 1663051) (lf 13060754226330580041762))) (node (node (node (lf 1122313) (lf 13429734148748914294828) (lf 1122313) (lf 1122313)) (node (lf 95119098552483) (lf 3162439) (lf 95119098552483) (lf 95119098552483)) (node (lf 68723570860085) (lf 138550948364346) (lf 68723570860085) (lf 68723570860085)) (lf 5839167571)) (node (node (lf 5570256915) (lf 16175145169) (lf 5570256915) (lf 5570256915)) (node (lf 102815948431523) (lf 3309935) (lf 102815948431523) (lf 102815948431523)) (node (lf 35738221944865) (lf 139654083887216) (lf 35738221944865) (lf 35738221944865)) (lf 136903762043093)) (node (node (lf 10330428900450345598984) (lf 3162371) (lf 10330428900450345598984) (lf 10330428900450345598984)) (node (lf 91882494649641645491191824) (lf 16107044869) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (lf 56630687899719) (lf 139103053717709)) (node (node (lf 1302559) (lf 3227941) (lf 1302559) (lf 1302559)) (node (lf 104465954029718) (lf 15435874321) (lf 104465954029718) (lf 104465954029718)) (lf 1053955576194228418) (lf 129757943210148))) (node (node (node (lf 630829) (lf 9298240007368015970476) (lf 630829) (lf 630829)) (node (lf 56627600613411) (lf 3440975) (lf 56627600613411) (lf 56627600613411)) (node (lf 103916399665325) (lf 125357748158536) (lf 103916399665325) (lf 103916399665325)) (lf 14698569923)) (node (node (lf 46731190509587) (lf 8523849851) (lf 46731190509587) (lf 46731190509587)) (node (lf 7315267629) (lf 3187075) (lf 7315267629) (lf 7315267629)) (lf 6644342851) (lf 16711884953)) (node (node (lf 7969822190145161560200) (lf 3383707) (lf 7969822190145161560200) (lf 7969822190145161560200)) (node (lf 3557187603) (lf 12080021511) (lf 3557187603) (lf 3557187603)) (lf 7896134315035445444742) (lf 14967070879)) (node (node (lf 12819095707) (lf 3260715) (lf 12819095707) (lf 12819095707)) (node (lf 16711688377) (lf 109961363914776) (lf 16711688377) (lf 16711688377)) (lf 14832738507) (lf 130857454854342)))) (node (node (node (node (lf 1204357) (lf 128108474212521) (lf 1204357) (lf 1204357)) (node (lf 1335331) (lf 3359035) (lf 1335331) (lf 1335331)) (node (lf 34638576115739) (lf 15704850472) (lf 34638576115739) (lf 34638576115739)) (lf 14027448523)) (node (node (lf 9961593105864873607174) (lf 131407411994799) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 26940786647049) (lf 3490139) (lf 26940786647049) (lf 26940786647049)) (node (lf 35738356244511) (lf 131955757547606) (lf 35738356244511) (lf 35738356244511)) (lf 8117540287063797563540)) (node (node (lf 7822230218758660702340) (lf 1720444884832075838) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 3154468903) (lf 139269) (lf 3154468903) (lf 3154468903)) (lf 46734412161093) (lf 999920078253867162)) (node (node (lf 120409073901723) (lf 3195157) (lf 120409073901723) (lf 120409073901723)) (node (lf 33538930286629) (lf 16107044871) (lf 33538930286629) (lf 33538930286629)) (lf 128107668906183) (lf 14832836817))) (node (node (node (lf 1220741) (lf 130857723322538) (lf 1220741) (lf 1220741)) (node (lf 801734203301724323) (lf 3506497) (lf 801734203301724323) (lf 801734203301724323)) (node (lf 855787295844221098) (lf 138550545711156) (lf 855787295844221098) (lf 855787295844221098)) (lf 12396716465226540220432)) (node (node (lf 1187977) (lf 1657386792662171696) (lf 1187977) (lf 1187977)) (node (lf 8560118009301034123428) (lf 3506533) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12819325087) (lf 139653278580836) (lf 12819325087) (lf 12819325087)) (lf 119311441748119)) (node (node (lf 118208171532435) (lf 2089201) (lf 118208171532435) (lf 118208171532435)) (node (lf 16040583343) (lf 14227767301) (lf 16040583343) (lf 16040583343)) (lf 125908377247941) (lf 16980353243)) (node (node (lf 85837127663781805736280084) (lf 3277083) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (node (lf 828761849185206420) (lf 12885426193) (lf 828761849185206420) (lf 828761849185206420)) (lf 1486237360290627659) (lf 55531981545509))) (node (node (node (lf 110512261243017) (lf 132507057873069) (lf 110512261243017) (lf 110512261243017)) (node (lf 125905692565667) (lf 3375433) (lf 125905692565667) (lf 125905692565667)) (node (lf 35738221977629) (lf 117660629778496) (lf 35738221977629) (lf 35738221977629)) (lf 6107619411)) (node (node (lf 12013707411) (lf 1007699) (lf 12013707411) (lf 12013707411)) (node (lf 129204361715875) (lf 3441009) (lf 129204361715875) (lf 129204361715875)) (lf 11806208975238779502624) (lf 14564384921)) (node (node (lf 101715094462613) (lf 3227907) (lf 101715094462613) (lf 101715094462613)) (node (lf 132503030849705) (lf 16912449541) (lf 132503030849705) (lf 132503030849705)) (lf 98530627489893313900199942) (lf 52232909938767)) (node (node (lf 6375612447) (lf 3227943) (lf 6375612447) (lf 6375612447)) (node (lf 35737953542169) (lf 16107044881) (lf 35737953542169) (lf 35737953542169)) (lf 5167996997) (lf 1892455))) (node (node (node (lf 1679505) (lf 62129856897103) (lf 1679505) (lf 1679505)) (node (lf 10847144907794593103878) (lf 3244369) (lf 10847144907794593103878) (lf 10847144907794593103878)) (node (lf 139100906021021) (lf 16644636744) (lf 139100906021021) (lf 139100906021021)) (lf 51132995625029)) (node (node (lf 46732801155093) (lf 8523833403) (lf 46732801155093) (lf 46732801155093)) (node (lf 90673421238059478307651620) (lf 3416479) (lf 90673421238059478307651620) (lf 90673421238059478307651620)) (lf 6644392003) (lf 52233044189211)) (node (node (lf 32437539397651) (lf 3178765) (lf 32437539397651) (lf 32437539397651)) (node (lf 1482931) (lf 12885426183) (lf 1482931) (lf 1482931)) (lf 8486466157489704943750) (lf 17114587343)) (node (node (lf 14966841503) (lf 3178801) (lf 14966841503) (lf 14966841503)) (node (lf 106115288703145) (lf 125354526933016) (lf 106115288703145) (lf 106115288703145)) (lf 14832738501) (lf 130857387475110)))) (node (node (node (node (lf 1335431) (lf 136904835670185) (lf 1335431) (lf 1335431)) (node (lf 6644080675) (lf 3522875) (lf 6644080675) (lf 6644080675)) (node (lf 94905178124558541550600218) (lf 139649252048936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (lf 13893198023)) (node (node (lf 1302663) (lf 140203773452463) (lf 1302663) (lf 1302663)) (node (lf 10920724715757726105608) (lf 3211615) (lf 10920724715757726105608) (lf 10920724715757726105608)) (node (lf 69823216705583) (lf 125358956118106) (lf 69823216705583) (lf 69823216705583)) (lf 990910679573102740)) (node (node (lf 47830433718291) (lf 14093884496544365527102) (lf 47830433718291) (lf 47830433718291)) (node (lf 7449468967) (lf 10200743941) (lf 7449468967) (lf 7449468967)) (lf 97926090784102505085681668) (lf 1810525)) (node (node (lf 981886983952621714) (lf 3211543) (lf 981886983952621714) (lf 981886983952621714)) (node (lf 11363464596172608782356) (lf 16912449543) (lf 11363464596172608782356) (lf 11363464596172608782356)) (lf 119310502109321) (lf 1777873))) (node (node (node (lf 73735) (lf 1941613) (lf 73735) (lf 73735)) (node (lf 55528894275619) (lf 3391811) (lf 55528894275619) (lf 55528894275619)) (node (lf 855786745484361882) (lf 116560715481146) (lf 855786745484361882) (lf 855786745484361882)) (lf 132505178595529)) (node (node (lf 1204243) (lf 1657386792527724592) (lf 1204243) (lf 1204243)) (node (lf 8560118009301034107016) (lf 3424615) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 17114325167) (lf 138553901154406) (lf 17114325167) (lf 17114325167)) (lf 122609976533143)) (node (node (lf 1253401) (lf 16980582593) (lf 1253401) (lf 1253401)) (node (lf 62125695688745) (lf 14630469637) (lf 62125695688745) (lf 62125695688745)) (lf 8412670172895966150788) (lf 121510733455517)) (node (node (lf 14832345243) (lf 3490079) (lf 14832345243) (lf 14832345243)) (node (lf 12416606359) (lf 14227767313) (lf 12416606359) (lf 12416606359)) (lf 120410282221763) (lf 1603336999258325028))) (node (node (node (lf 237585) (lf 139104127639757) (lf 237585) (lf 237585)) (node (lf 125906229469349) (lf 3490121) (lf 125906229469349) (lf 125906229469349)) (node (lf 68723570810925) (lf 15705047104) (lf 68723570810925) (lf 68723570810925)) (lf 6107586579)) (node (node (lf 14161207443) (lf 679987) (lf 14161207443) (lf 14161207443)) (node (lf 1053937981860438178) (lf 3359091) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 12953575609) (lf 14564368585)) (node (node (lf 88520954912905) (lf 3293443) (lf 88520954912905) (lf 88520954912905)) (node (lf 7084346957107568115856) (lf 139271) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 127007083520195) (lf 69825364451359)) (node (node (lf 4228112407) (lf 3408169) (lf 4228112407) (lf 4228112407)) (node (lf 1405154423310975000) (lf 16912449553) (lf 1405154423310975000) (lf 1405154423310975000)) (lf 6241787981) (lf 1612349146651181094))) (node (node (node (lf 1417373) (lf 69826438291535) (lf 1417373) (lf 1417373)) (node (lf 11745435815) (lf 3424597) (lf 11745435815) (lf 11745435815)) (node (lf 139101174472877) (lf 119860995244116) (lf 139101174472877) (lf 139101174472877)) (lf 1531274456545771588)) (node (node (lf 86321931657363) (lf 1711436586065690716) (lf 86321931657363) (lf 86321931657363)) (node (lf 15906218155) (lf 3539325) (lf 15906218155) (lf 15906218155)) (lf 14161584323) (lf 104576584825608357357961242)) (node (node (lf 50031738740763) (lf 3293453) (lf 50031738740763) (lf 50031738740763)) (node (lf 1532083) (lf 14227767303) (lf 1532083) (lf 1532083)) (lf 44535120437257) (lf 122610245099679)) (node (node (lf 35736342749209) (lf 3277107) (lf 35736342749209) (lf 35736342749209)) (node (lf 136901614280873) (lf 16644243480) (lf 136901614280873) (lf 136901614280873)) (lf 1695823) (lf 128108608659625)))) (node (node (node (node (lf 1597603) (lf 9150634525732254580904) (lf 1597603) (lf 1597603)) (node (lf 3422904355) (lf 3211583) (lf 3422904355) (lf 3422904355)) (node (lf 105016045559963) (lf 116560312827956) (lf 105016045559963) (lf 105016045559963)) (lf 16040714439)) (node (node (lf 1695903) (lf 9372026984762365821102) (lf 1695903) (lf 1695903)) (node (lf 128104447402149) (lf 3514795) (lf 128104447402149) (lf 128104447402149)) (node (lf 11732696719070832476190) (lf 16644784218) (lf 11732696719070832476190) (lf 11732696719070832476190)) (lf 52232641372183)) (node (node (lf 10256777027746147745798) (lf 140203706269886) (lf 10256777027746147745798) (lf 10256777027746147745798)) (node (lf 11879702695) (lf 12080021509) (lf 11879702695) (lf 11879702695)) (lf 117111478853827) (lf 68725718605901)) (node (node (lf 4093878299) (lf 3408153) (lf 4093878299) (lf 4093878299)) (node (lf 101716973740197) (lf 10200743953) (lf 101716973740197) (lf 101716973740197)) (lf 8560226109437932765320) (lf 6778806339))) (node (node (node (lf 1122439) (lf 68727060930637) (lf 1122439) (lf 1122439)) (node (lf 55528894341157) (lf 3178821) (lf 55528894341157) (lf 55528894341157)) (node (lf 35738222026781) (lf 126456320278586) (lf 35738222026781) (lf 35738222026781)) (lf 16174948557)) (node (node (lf 5570207763) (lf 16175194321) (lf 5570207763) (lf 5570207763)) (node (lf 1342097980676988962) (lf 3195245) (lf 1342097980676988962) (lf 1342097980676988962)) (node (lf 35738356260913) (lf 16913350780) (lf 35738356260913) (lf 35738356260913)) (lf 999917878962077846)) (node (node (lf 18143619768329) (lf 16712081601) (lf 18143619768329) (lf 18143619768329)) (node (lf 62126769446957) (lf 15435874309) (lf 62126769446957) (lf 62126769446957)) (lf 47833655337027) (lf 16980353237)) (node (node (lf 12684861589) (lf 3244321) (lf 12684861589) (lf 12684861589)) (node (lf 12819161239) (lf 14630469649) (lf 12819161239) (lf 12819161239)) (lf 129206509461699) (lf 130307766132901))) (node (node (node (lf 368645) (lf 139104127590605) (lf 368645) (lf 368645)) (node (lf 8412526037914533249156) (lf 3244363) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 106115557187765) (lf 139650862661696) (lf 106115557187765) (lf 106115557187765)) (lf 14295916691)) (node (node (lf 1220629) (lf 16712016089) (lf 1220629) (lf 1220629)) (node (lf 3020251173) (lf 3506547) (lf 3020251173) (lf 3020251173)) (lf 7121298999747529801888) (lf 119311307448473)) (node (node (lf 7969714099905612644488) (lf 3449251) (lf 7969714099905612644488) (lf 7969714099905612644488)) (node (lf 8855301943827363070096) (lf 10200743943) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 118211393151171) (lf 12913288357382577569822)) (node (node (lf 10805829787) (lf 3522857) (lf 10805829787) (lf 10805829787)) (node (lf 12416622745) (lf 92369177608216) (lf 12416622745) (lf 12416622745)) (lf 7315628109) (lf 131407277777095))) (node (node (node (lf 253969) (lf 132507192090855) (lf 253969) (lf 253969)) (node (lf 127005338427555) (lf 3359063) (lf 127005338427555) (lf 127005338427555)) (node (lf 7084401006900703232156) (lf 131955623329876) (lf 7084401006900703232156) (lf 7084401006900703232156)) (lf 1531274456545656852)) (node (node (lf 117108525670547) (lf 1711436585126035516) (lf 117108525670547) (lf 117108525670547)) (node (lf 12684992677) (lf 3441023) (lf 12684992677) (lf 12684992677)) (lf 945866985711370435) (lf 121510733439179)) (node (node (lf 87421711769747) (lf 3244303) (lf 87421711769747) (lf 87421711769747)) (node (lf 12550824083) (lf 14630469639) (lf 12550824083) (lf 12550824083)) (lf 1477220814650114056) (lf 140202699579551)) (node (node (lf 88521357631641) (lf 3473717) (lf 88521357631641) (lf 88521357631641)) (node (lf 136902151184537) (lf 102265856147496) (lf 136902151184537) (lf 136902151184537)) (lf 7449747535) (lf 136904835915977))))))
set_option maxRecDepth 524288 in
private def p2471401 : Prog := (q (q (q (q (q (q (ReplayFast.packedGroup 6 0x9c0128001160e2d2c6de8b2702420f9c6ba899707862c7c4a6836111b635c41cc89ab13f628040be895d12c6294453d8d55165e1b1c35e853b0aaa36a26decdbd1b7f24ac5a94dbd83a201740008b07092205ec09089ab15d2265a6ddc74d121936e62b186c09a032c4458486610eea1c3c38a86c103e2247c27c85e70c2e34042e34db795de2bb26b2cb3316960af40a081d1022a01740008b07024226544cb8949129a26ec4d58d6502f536d636388e49b5f0fac6da4d6580ba2c3c6b28b1b1b6e2cfc0fe8d51880a00a40138025097a24ac6d78b1f06c60e644fd895d13ae35441484daf8d9a2c24011836f1aa60f841e18283050236ba6dbcb1b12562d4c699c029004a36cc14b8d3315f135961f58d65167e36d613d8801078a35c42b18cd49acb01745878d6503f9355601580271aa935964958b53080a00a401384bd1b622c7c6b289f912ce2be46d9c93d121e21b45a34db18d9a0fac584802306de354c1e1827704e636be25d8dab99b21db435d4da78cb21af26bac36f07b60f0a6b5c6590d861dac35d49cf84ae0eaa15ec14103a2045415e89cf1ae9346632d8da6939f2c6c132816916222c24014802716960fac6a983c5078e2c7c1b088db06ee35c42458b231ad60e744fd895d14a236ac59f89cf11de23c45a98b43166e12dc68c8dad8b861c526d5cd71005600944008cd50a76155c6d4c57f165535ae223843b1ad5283e3a2807c939f01745878029004e000c0008b07073a27e44b38a0f14fe104c187826d139a273c4a68951135625fc0be8d5f011d369e395870e940725945014da592ce2be4487447788ee01f26bac2bd163609940a081d1022a0174587800300022c1c0908995132e266c4a4894d12aa26ec4d589d102f605f413688f1062a0c3c6d18b1f06c635d44fc8967141e104c21d81fc9b470dbc1ee83c49b4319ec6cfc96314f536764ae8aa90f6d366e3db8d998cf6365e5568ad314f1365653d8d93953e28026c8ca511b1f2bbc53a4d8d9b0e293a6c5c3f711c9362669289fe9b0f2bec57c4d858eea1b026c1c5450fa936063ce87b69aef24ac49a8b5311ce2d3a6b8cb09004635be1bd837900410e4e57189ce857b0af4132814103a2045402e8b0f0052009c0128001160e35dc5a58d53163e0e4c14d89d513ae259c4ae8af913f635bc591817b06ee35f44d583c90bee253424584b112fa2d4c0478317121e23441cc4d6f9aa635d458f4d6586c60e621c9c26500ba2c3c0018001160e0c241c98d7104de3594047897d129a26ac6b6c17b11e205f21c9c2651ade0c246a98b1f00ba2c3c0018001160e35c41378d65011e25f44a689ab02f60d8c6b683931aff104c6bdc967141d35966a98b1f0bee35ec59384c71afa2c8c1b18d6507262334467896714fe2acc6ad4d7d86ee35e41e44d658bee35ec59384c7098a354c58f836307262bec6b24d7180ba00044e689cf129a25444d5897f02f605f44788d709af72c4458483e7078e12a425380a29af32c4458484af095a028a6bbc2bd04ca05040e8811500ba00a40128001160e04844cb8999129a25444d5897f02f605f44788b4b1aa62c7c6ba89fb12ba275c6b8829a9aeb0d8c6b9c029004e0e626b8c2651aa62c7c1b18b0f160e0c240478d6d0726259c6b28d6f891613141e383e7164d35b626384471ad72c9c49b8b4e9acb283c57c8413098e35945934d698afe359e6ae89dc9acb24b449f8b53168e21cc4874d638afe35764b18a569ab71534350860b0fa9292e5418ae515fd279e2ae87ea882325fc205cae314950af60e8830f057a102c20882650282045402f805d161e000c0008b0713ce05f46ad8b331aba0e4c4b38a7f1abe35660478d5912f9358629687ca9abf193c3a7854d0d410e4e014802713f20e4c58f8d5316953576187805f00062c1c1378d591399356e187805f0006000458386990242265c6acc94d13c60afa6abc7170de93556324867a93cf0c3c02f8003135e25544f382be9aa70dbc1f083c49aa30d0449e8b46857b017c02e8003000205ec15e89af158a279a6a7c363088e0e526a6c9f91a972bec5594d498a261eda6a3c79d0f693516238807c9a87196436386ba9a831f243e385f110ba01f269fc7c90f8e17c42984d398c3e34e269ec8970c3e028a69dc2d3106934e619780a29a6f0b3421b4d35956634ce57d89d495732b4c55c4d3181be19e2697c2310f9534b625a877f123d34ae32f88dc9a5306443874d27896210c2692c9611559348e28986769a43344453f4d1f8be620b268ec4b1123d346e1bb8430884f109c46e4d198ef61de40514d179296003268ac95d14ea19e2689c0e90cf134464b38a729a1f1f2c3e2880d04b533ce006823f19e53436334866700411ce639c807c9a1711bc6764d0986fa0dfc0104d07905e20d418185e900f93416258842e9a070ddc2174d01912622440514cff92fa25c6034894d12e133f64a3800c99f7170c4194cf981d233de0788cf5801a33ce034894715ce25ba678c00d14d62b9c4a34cef94b62b9c5354ced90b2215c03e4ceb8b821de43864ce986e2117c2184ce79072339622888f899c7157435c4ce1801a023c4a58ae912f9337e4be808e99bb257c5784cdb89ea20b266cc6630cca008266bc12b0d79335613d87ea99a709241d74cd1820e1a4a667c02f019a06cc0c9809100f9) (ReplayFast.packedGroup 6 0x2c8c4eb837707860f241f582651ba927464958b53127a2d1c49a8b4f005600a40128dc31aa60f84472848b04ca372c58d82971a66275c59f895d0fe62aa470b4999926a2d3c4a08b27004e00940a4899f1342268c4ae895f12c229d451589db13a22c7c70a899893a311447024999805200946e18d5306de0f84245826511ca133421c829707560a7c58d40039aee000a4bec6611bed254659f8e231675000e599811500061b344a849558916370a4a8ce0716222c2401183cf07a62c7c58d8dc31aa609dc1398cd90d7a1aec30e81ef01451196279856880072ccc366800280c312446808b228007381c6df800303ae122c599811516122c3c0118001160e12442498b2302420ddc6e183c313320f2458f83eb12a2099458d897f08ca023c4b3897d15f236ac59f828119b22372001ce0716661b346df8b3300c204540018b2f126a24f45a78b4712aa29cc4b38af915162c240118dc71222243c220874d10d62c8c35d8b430c8a198466c8b371a761c6c2d386f893530f8447249558056009c6aa4003966604545888b09004e00940018001160e19646a186bd0e9a18747158dd10292072c3c2876d0d1a028c27983070ad21f3c0908daf1352266c58d8d7d12aa2c8c4e8826f1aa137466e8899c9c571d3432c802b0052157459f891115f2259c5538935127a1e145a78b470d1a14b459d879d10721ee2714c46b1209389642d807c93bf25944ef4dab90ee24324d4cb111612008c1418281135135b657289d89433361c55349a99b56028a4bec74d0eaa389435d44658052009c01289d513f20a4425f839c88bb10e435d83ab04463362206ce2111f50af657c8967154e1eda030c11503a201844be8b4b02d211945938d6d1352252450c840d079e2c7c15e8dc2881b05a42328b2711a2017c02e8029004e00940a4899f134225744af89fb14560e6458f8dc30916133421c840d1646117469388e716a5389e6cc8d489c4b198459b497d92fa2d2a711c02b0052360270dc52d0f8925f6030811512fa122c6e18b1f1c36381a710ccdd13f9386e2458169079e381421c84071a362c8a4bec97d1b7d358e70d85471ac62aea4d5ccdd14ed25f608a81d100c225f44d54e1f90da38763ce87d49c37099413d8817101a2cfc5958b3b0a8e38663ce87d892fb25f47034e17967620e43dd497d92fa0f3c1e98b1f1636354c13d8b3f1b662c7c57c896714e609946e58d8b1c2b1b64709cdc9165d38463ce886d0fad25f60138025029226744d0896712be2be4515897c9c1f12846804de784f61fa2693c3771a4d25f67038169099a13444be8b5312422d3c6f3844109622c8a4bec05d161e00045838911121e1d643a8830d12f938366fa89d69c1715743f34db184f6368a4d5c05d03a200045838121132e25344d5817b00c204545a58db10916101c6e18b1f1c0a38261e78e0792822c9a702c029004e00940a4839d1c0737e44cf4db1969601740e88001160e04844cb894d135605ec5998061022a36c2700c32b014536c67008941080a2c9c1e783d3163e2c6c6df89071b6134466888af89c03009c01281491342257c5158941164e133422084c09bff14ec3ea4dfd9bf228a26fdc5ff121937e657789fa9aab19ec6aa8645166e37de3b086ba9beb2bbc55449a5953e26926f9c86d121d37c62ae86be9bdf14a43464ded95ce26a26f5c8171b1537a6488860b121d379e21c845108822c7c5918de586e210c24bec08f02fa25f46eecae9135501860308dda88cb119425584a116a623bc591446588ca2d3c4758ddd164511962328b2311de249c5a94d6d80ba00046b64de3805209ec12b8b3f1676378641c8d469bbf37444fc4ddd86ee0f0c26d84309bb72c9c4a08b4a9bb31a84304890c9baf21cc4864dd192ce2be4488406180c235dc5a542bd926a0af2260c935169d0af65a788eb11ce2c8c2588b5282831d8c2e0871080c30af40a0811500c213142608dd09bab0a4458d4dd388d610c26e8c48b0052009c0128b4b1b862c7c1ce89fb12ba24ac4eb8b530522124458d8b2307d634061bb83c280c3018468082bd0282074408a8b4b126a2d3c49e892b168e2d4c6b28dd1163d3596014802708a20e744fc89fb1aca27f26e8c92b16a624f45a3816900ba2c3c0008b0706de354c1f08dcf087211042638b2302f635e421a89ab0bee0ae44a6897d011e21d4487831b16022b4c4f64dcf92562d4c49e8b47005200946e38dc9165e1b644728dcb16360a5c1a08dcd93b6132c4b08a2c9b9724ac5a9827b101a205c59f8b3b165636cc2a3879d16022ae43ec4dc98056009c6e24dc794e629d453b8d6592ce25744af8af914522bc448784cb114e23e2548c52f00f901866808115028235945a981d100c20174587802b0052009c5838b4b1b862c7c49a8b4f08a20e744fc89fb13fa28044b3895d12be258c57c8a2915e229ec4878911099623ec34e87590ea20c3433d808f0e4e25ec5738a909b8b191c33d4dc386de0f841e14dc1888223ea6dec96113b535964958b4a9a0335940f98d008ee71dcc2e0871488cb119468d4d01966607440b4811500ba00045838dbd16a6340409084b1132e2c8c4a688f1135605f26dec8e711da2d3c59b86610e5e1d843874d019a022cdc4748925169d36a6291868c9ae3218403e4d659aca122c599814103a2045402e802b0052)) (q (ReplayFast.packedGroup 6 0x21b45e487f30fd20ef44724ecb9d963b467568bdc9d972f04035806f1d8e1d2c38b8ed11d953b565728a830d413b4e75c8bc89da310e45de875117b223a4036806b11f62bac57d8af91222122c5ea8941090a12241bb8ea71b86396446e4ecb9d963b3e5d88ecd92822f52765cbbd17821d44035806f1d8e1d2c5ec88e90e2e3b2c57e8aef15da37045d683771c562ea45ea83e1075a1a1c46e4ecb97822f644748911091612445d683770862397446e4ec9960222d4568cad315a13b1e49a8bd49d8b0dd446e4ec3900e386a760c6590d71364e12b87f70f9129ee53d8d93072d3afe28086769d7b12444874ebb8a8e387275cc86d0a8e3ade50c890c8cd7006c00f866a9d6b1fdc3e2497f92fe023a759c7f10f893ac60478981158a266c08e4eaf8cb2338a756c92b17a93aae21b82d317993aa641c87b29d4f02c405783f90dc23a4a752c8370f8d3a8e475844711f53a8632e88dc9b8323ac6e04e9f9a962baa74ec8ad1d372be474ccafb15953a5e5e88095012620dc41c8bc5179a1fcc74ac8a110593a4e08381669d230f5447d4e8f87aa2432746c9df05353a2e05880af02563a261f681649d0f08f46a34e85851222ba741c7f311413a0641b87b2882310440474e7f816a02bc73ec55d0ffe1b442d14e7b8da2239273ccaff1cef2b9455b4e75847a0e546c48d489ce704ac1f281649ce320b45e64e6f95022bbc56c4e6d8c8e151c2898d218d42348433b4e6b86de2372734c43911f5258e4b18a7b1c8d399e4aa8e469ccb08f41ce4e6386820a62730c3ed1741397e4b18a870d493976048806b1cb7036c0ca4e5981222d7406b81349caf0d044574e55822a370a729c86b1195394632386769c9f02cc0578e4d87d611e2725c669032539261f583c49c8f191c33c4e4585021fba518c2810fd525964b28a3099bb33745554e4387c20dbc1d54e418a8e1f6271fc5110f652d6632889489623192c3268cf4814b2d6458880a501c603b467a4d17801a27344a5cae9129525364a6850d1a2d33fe67f808e9c7b03ac1cb4dc581de371271dc231106e351a71cc27b079125be4b780689c6f191c71ac0ef0cf138ce28987b29c63122c2174cfd9b321eca4a4c94919f938be2a386a09c5b2bd46cf86789c57114447d4e1781de0e5a70ac5130f66365c33b47738cc21dca563c08f10f6260c54d8ac6922712444894a5b95ce296a241c4f50bca14da240c48300ee1202709c65b0e1d11e613d82b488ef11e423b4e098cc219643a54e05910e09fc3f44dfb87c60f0253ac56514e937de2f785309bc7198c2b187e70d82221c44281330145375637186cd18c537462f785369b9f0f4402481489b97198438a870d0d82034c39d81928e731cec39c4dc787f6082c0b24dbf88ea0eb26d9c55b0fcd27ee6d989fa9b4f1b246d34daf8a421f226bbc48b0785359613983c49657236c1e14a5595a62952583c36f075d2aa63b485590d7d29d644287e6933320dc3e2499586e223724afc281078925763c68164898314b434b4001969635dc000445d90da34ca02ec2650789000602e8b4b0002117470383cd16362034400881316762cfc5a38e231556257c5788ce7098125461ea88f688bb0f2c0018daf162d0f566c38aea823f1b544724001963e01745a580011c0e0f2c6e388df00062c5c08a8b11161200a401280231aa6099449e8b47023e2c6c1a0829513ae257453a8aa912a201540b181071c25047e46f8998800301740018001160e117408f83d5132a2b9c50249d990da369222ecb33169601741e58b1f1b8e237c0018b17022a2c445848029004a008c0008b07023e370c6a9836f132a122c1328949140a0f5c143893d168e0d0414a89d713b225744af8aa91456254402a816503e6133c3c6845c92a3202c3ff895080c3131c4ea405d9696017458f81151656250449a893d12562c9c5a78b4716a6359424580609b672bbc4eb4b2b80060fb458b4a1994961a824b3cae51505255669086a0898f2bec53f405d9c0e36fc02e8dc7022a00a40128955127a28645a38b1b06820a6c4ea84c712ce2cac57c87ff1b662cfa6e3c003162e0fe46d7c6e711c935f61328d529ac700a40128b0e80bb381c02e8dbe961f0d0414d405d9666000c58b83f90daa239408a8001160e047c6e18d53132a122c1328949137601720e5cd4b154d0176001805d161e00a40128a1916360a5c4eb89d912ba257c5548a2b1ac62d1c1a084d1039607ea6b1c7f9100a25426aac1f302c92866406880116762cfc7118a191b65000e0018b4a9443023c24d8981158a28826a8c6330be934ce2a387d49a03196c46e4cd984ae202442587c694af17f46fd49d1869a137a4c2c37108be0eaa4adca9d098b023c4ad8984800735dc001811513a213124edc447082927464ed89d11b86354c703848b07a62c6c13d8b3f12561b645a98b2f1b6634446e449d193a2276e7048b1e93a30f2c4728d5313322c6c1e98e06933300ac0128deb10022cac6b18b3e92c32acc57d8a4e898b04542628002898f00ac01289d513ba259c4b18af914ae244434f857e898b00a40128941126a24f44958b27169e2d1c5a98999098a2c7c6e18d5306de0f844e8848b04ca1b645978dcf1b9210e42638a7514f20eac4ae896113ae2ab41488de3163513160148027004a11441ce8d6513f6122c24884c512ba) (ReplayFast.packedGroup 6 0x179477a44838066120a7d6c80d11c9251e3ce87a30f4a0034121894715ce270a7d5c2f106b53ea61bb8f229f4f01ec2444fa5809e05927d1c5c10e193e862e088329f3f15943f74f9d9d36243a7cdc5c110593e662b988ac9f2f1704446882c9f2b013c2d14f938b82188a7c8c4f30fd53e3e3a6879a9f1b013c0b34f8b84ca14ec3f54f89904e1f1a7c3c8290e253e161ca89fd95ca27f27c1c64f14313e063a88c769eff148427f4f7d8a561f327bdc853105a17943e24f7983d210c27bbc84d109e01f27bac2cb085d25ee4bd808e9ee716d44164f718a8e3cd27b7c5ef0f95146e2c0858309c6146a7b6c45911f53dae0758459072d3da60d5839692ef01a454d89769ecf1d4432786a09ecb07043cd4f639b6e2a02797cf2f11593d8647388f89297252c0064a4395c6290a520cae914812a0e5728a830d493d7e06681b302213d7611282609eb708ac114842e9eb33a6c4574aed95de2bb447c4f579116247a7aac86b123d3d4e19284369ea30b4c2174f4f86e210ba7a6c5010f6d3d2e29087c49e93155435c4f478eea247a7a2c66111b93d0e29d8f429e6b3cd43ea4f438c4a16727a0c94119013cfe473883911f13a6641c8f3095673a645594f3d902e39ea79dc81711c93ce62df84fe9e6f193c63b4f3591a61a9a799c6250b45273e1f1837708be273a798c8af1e5f23e4796cdb715993cae29587c49e5310dc21781b51a0d3896428882e90cb2174712486390c601ec4324f2781b62372523cae7148d3c963da87bb0f3e145a791c27b07813c8614083c89e3f156c3f54f1d83d607bc6a14f1b8eb6244278cc8d111aa3bbc4874f17868212442654e5b86ee23742178435095e396a78ac5670c22187c4654a0f895e34e23a4c7490e8e01f226dc743141d135626d84d507813c4e03c807b08fd3c460f784ba9e1f0ebc1d581bf02193c36254812707853c2e620844118ad34fe69f8f0980661f2270ac79d1c292b6656c88d89e0f092c3e34d919b2215fa700c0431c0129de2588a769e0b00bc01986929e0719246914f018cb21b1c3484ef9847a3be47434eff83d61b0277ec70f0e2213f42e34efb8f3a32c24bdcae712f53be66c483949deb13d42e34e978faa072c3d94e6f91b239bc3504e61805e00cc34a4d0d86c60e5257cc677156f365c3db439f8e961cbc1cf4aad91ce23da1cfc74b0e560e7a555c341116d0e9e1d387c8873f2f641cf8bb892c703bc4b18af494ff122c1e3439f9ade0e7c5e48699016a02bc5ae80950e2e1e444958941127a2f745d88bd111ce29fc5da8aad178a1e7441c8e9f11ee14ec578859d15ca140455587b2955b202c2d285a30a4215ba53fc39f17922f745e8886d11ce35bc323874b0e2e151c74f8bc514fe2bec5398aeb0cee23dc7158dc10a0220dc5d48bad0f8a3a5c1b886ff11b929fe53f8ab315f21a9c3ed890f022a09942458491175a29de1bb83c8873f2ab43a58d6f016a02bc58a806f0e2e1cbc3958bd91772191c4958bdd11ce29dc5da86e30b4616942ab85010a6e25045d888e51dea0e7a53bcd6f0f0a2f343a5892b17ba1cbc5ec88e70e562ee43238aad0d32024c0368b5d012a1c5c2b88ab710fe2f4477b8bc50f2225044728bb1073e2bc45728a771a1a39821cfcb1516ba23dc715883717520e7c3e34d0d962a2d7433c867701de14046868ba89def20e428988f71deb26ac33b4eed95ca29da55bc7e70ace007c33385c3106a1c5416a842d11b92ab63a58d6f0e2e1fcc3fc87ff178a2f445da8ab717b220e43958bb90c8e144c33b8a7714f22b945698af1155a1ecc46688f68d3f1a7c2c04dcb95ca2aaa686c7c9073f0e7c1288d0d11b935be3a58ef5177a198446e8b5d0f0a35bc0488b151b9535be3c2874b177a19846b788dc93432b944d04d6f9dda3bdc6b74eef9dde2c0277bc4f90e293bd65de8bd50e96198438b872b0d9a2ee4745892b12822e845ee8bb117b23bd47358ba89deb239c22880ef1de70f3c7158af115ca29dc4fe839711ae19e274fc8e71072387c74f88f69de32bc4529cae514a53abe3628eae9ddf2ae43ea4d6f962a2d746b74eed812201ac1bb8eeb86f6064a6e5cbcd0cc21b04098837706f2372c2e180209c671e7441c8e329dd321ac4174ee78a2619fa55bc72f0e9701ac0378ab71d8e1d2a55bc73f156d3b962a38ee38d421f5476bcab915093b2e70f8d099cf2243255bcecb178a1e445e087850e2e2f644748d0907963b845e8883911ee2bc45728ab717aa24ac4a08ed717ba2ec45de86590d72239429d8e1f179220045d283d3079a2e847538ba89dc324f45ea4ed59daa2bc2684cbc11d961c5c6848bbd17aa3b5e3278bd911d22f14036806f127a24ac5e8886917ba20e43a888f715d62bec5458af90dea24342d38e7190d639c2684c6590f0a1e440378bc117b223a47658bc5162a2d7438b8bd5127a24ac4a08d4317a22f745d886b9107214ec47b8af115d62bb45728afb15de2adc57c8a291c3e2f2473f85631a1214cc5d6869309221104065890f099600844358341174a200413a87e89a13196458a8b5d0ac6342446e4ecb9da21e44763806b00de1d2c5e08bd91d961e1438b8ed717a93b7e02482969daf196449e89411a863b5c5d84edd89160f0276bcbd111d23b5c5d68edb86ee237276cc7f30fd13b5e2488dc115d62bec57c890f10d6))) (q (q (ReplayFast.packedGroup 6 0x8c43e4501394962432808c9651609403e40287c6a01b0d041e684caa017299457e890ca013187c2b350078fe61f9a802c23912dd400e0828696a003126424b8cfe9fff05e467a4ffd9296265c08e4411807a125c4868609082215427fdc5f712f52f065e08019002a005c5454ff986c629927f5cfeb02f53fde47788f119453fd624b8eb09fe7099414c4ff186f20a127f7ca6515f93fb628a867694bf16b44a78a5e9fd31e7c7f44feb9bba337a7f4c7a119c13f9e52e85ac962b10ec58a4fe58efa1dfc00c4fe38c2618742d14fe185a63ca27efc10908e60eb27eec86500fa3f6e29787ca9fb30ca4196822e9faf09fc3f74fd585a63ddc4174fd38142186441a8ae905a93f463fd87e69f9f23ac6204fcd808a010435e4fcb8c3a15ba7e4c8e919353f1e0f481929f6b3ed465d4f0980623c227e2c031005e0eba7e1c8bd118220b27e0c8eb11ce31227dfc1ed02693ef628f859c9f770dcc46e4fb9875a0ecc1b9825c9f6f02bc02a4fb59072329a7d5cb4d17aa01f2667c65b0a4e170c34a882d15d21c4c4298cce9ebb304c6228c2d170a32aa695c0330a4e2e025cec69303821a325ccc3751a552e5609883c2972323a44758c3a971b23ac75188f7107230925c4c7e90fde163c4114b85888e23ac41c8b611c4223e25c0c04100860f1a5bec07903252de602280430fdd2dd64168ae910d12dc6569822907812db64178b698f962b9e1128ae696cb20bc3e3822d15cd2d8611e8d4e96bb0ebc1d682ff04b92d6e32d85c30b761bf4299868c96a31b7459cc7ff11c92c561b183cd161b08f41ca4b098b8613fa57dc6dd15df202c4724ae9905a0bdc41a4ae785e6096a572ccdb0a5e17144164ae38476351a010cb4900412b7659a8adc95b72cc456d4ad996522b6256bcb5115ad2b4e5a68ad2958b2d545624abf968a2afa552cb2d15492a8e5908aa295432c645504a9f96822a7a54dcb3d15352a3e58e8a8e951b2c945464a8b96722a2a051cb1501452a1e58a8a8694d32c4c534403f805a00fa01acb0b006928960118a2495c300c47ae4adf863a3eaa02ac02d00a90146016805080a700b4029404d814e0132025c0a70095013601b804c809700dc02540a3961a028a00cc0190145005e00b80a2802b005405140219722008256ecb7d00412b6e5bc802095b32dc40104ad797320082569cb9500412b165ce8020957f2e340104aa596ea0082551cb6900412a865b08020953f2e240104a9b970a0082547cb6500412a365b6802095172e040104a8796ba0082534cb5b0041026604c8020812f025c0104045808a0082021c043004100fe01f8020806b00d40104a259612008204dc09b00410106020802080d32894034400d944a0032047ca9b011d255e54d895694c32a6c530496d953625b24bacac512e92566562895892a72b144a949eb95c627aa4c5cae31315253e571894e94132b8c50449c795c6271a4c8cae313211e9e57487a694cf2ba455f4a5d95d229724f1cae913c5271657489c4931f2ba44c749ed95ce27b250ecae71439278657389e093972b9c4e54a3595ca28d24dacae51369032657280c894cb2bbc56c49b795de26da51ecaef151928465778a1093ef2bec4fb49b195f626c2519cafb15150bbe51982ee83bb28cc0ee41af946606ba4c0ca331301285e5198a16934f28cc4d345e1953e17824d9ca9f1365262654f898893072a7c4c14979953e25e251dca9f151d28e654f8a868c1b2b4c30644f195a613c218dcad30635236657088d8946f2b7c46c4a3595b623624fbcad711b127d656e88d88f4f2a8c3d349ed95421e9a4f5caa50f4d1836534860c9373299c30645e194ca1782278ca3b09e126de51b84f0936b28e427849b3947a13c24d8ca3509e10db64fb836c931727d41b6431b93da0c6a177c9eb05dd07764dc81dc931326dc0ee4987936a07720d7c9b3035d260e4d881ae8193261c0644981931603224bcc9890191023e4c1808e92eb2604047406992f201a24b9c97300d125664ba8068801b2564006495792ae00324a9c9530019253e4a7800c9d2f1e7474b4de38032378a78ac0451e293c9e06c8f26928f00a44a3491391de244a507c045141d3c7e3fa8f1e9e430de47904f0d87ca3c326e9c3711ba534f60228d3c868f02ac1a3434581560d121a4c0ab069107f605481fc83f702a40fd40f5804e03d21a1c0ab068509160148244848300a412042438052090a090c0390241047601c811c84db00ec136426f807609ba2a7c03d0a9d154601e85508a3300ac28c45178056145a316c0ad0c590136012804c80970094025462f815a18ba079c02701e53ece4738ce49f63239c4874e7b901639ea7aec2f31eb93ebe1f989849f5702cc7d54e8b8daa3a2a232c04508c937de0198df69c9f20047274dd1806637422b7c0450add159e02285668ad701142b5456d808a15b22b4c0450ad114d6019853480ab00fc02a4643816a190a085c02f0215043e017810e821b00bc0864111805e04421acc0b306b10d5e059835686bb02cc1ae435f81660d7a106c0b10419014601f805080a700fc0294d39808a34e209ac041026914c60198530822700bc089435b81660d6a131c03104c50a1602182848a6f00cc29b4533806614ca29cc0330a710986018826084bb00c412e425f8062097a12dc03104b53d7e0178f5e9deb) (ReplayFast.packedGroup 6 0x17942994f25948225c411d8f24a3171c3c87f8694a3131fd470d5187857e104a8c2c53f0d41460e2a385789edf3dbc8c15071846241c28c1c7cb0f8e22f44038cdb0a6146063248676a2ab14fc8aa517f8a5a45f632c86c50d1945ee3ce8cb8a2f3196c39a8690a217442c0fd5177935e27a467d88330b764584118839b01d219c40be8a35011245d611082bea1a70d8c38b86ef1e02105406f90d2a2e727f41cb517181e2143c800516f8e461c948a79000a2db08f48519088a2d70d8c223915d0e461c94800844301d23fd483051698dd22bba860c97713d2111c1b190c0a2cf111c47789f91406361c57b890d1d4623e443987230e4a21048005117892e126447790da9a57196c348868d11ba03ec1bc8d2a8a7b125c24c844706c60f448978f6b1a9e0e5c7f490d112e608cc0708629129e14f488b51659bd2243c11981d5062635628b1c5e50e2542961b18aeb1af6104c189841515e227f48a6808f12ea337c4f489af214a1934843817d0466427a8b0c7c70f96202c298515f9c423a8a8aec3d11c2d456e2738676a2b338841cb5157a2722dea86dd0571fd143066a790db21813bbe43b85451dde36aa8aac6510d41454e00380bb08860afa8a8c28d11692da632d8c8d191223741bd837915ba34ac5b48cfaa29f0cf442088aea29b009c014839aa29702ac45a514995a222ca8a3c9670d5510464778911093210447fa86aaa28b2b044235143898e293a8a0c06306c6068c0cd90c1073544fe3f988e4a27b0454830513b8c8e1a8289cc7ff1c152ce63748b389d1304ac36a8e88a26f1ba43ff913587da2392899c37b06f22b62898c6d119c5355608a8d54a25f0f4471e901f12e144b6248912b88764032894c4911221430e6c08cac88870d8c22190c2a24f185c2e3510da21a1c32892c84b0f89448e17a882ea2431f2c88fcae71065447657387c6a23719a488cc37b11b9445e4b8896f19be252443985ab0c1904860a380e1024144561bc88dc8ba31bdc2e886faa22716b437d5111823a1aaa887c0490afd44360f48712a21725d44e0510986f60de42e18ad8a20f0a0c3f75105822a0512881c5a71059440613e83c0a1ff06cc066810a9ed30d8c7b450fd97ca40bc62750c1a182106287dc7f51c152cae0958b2b205943e642889049ed311147b450f78bbe25c287ac8510f9538f61b184451c7943ce20c82b9105d43c65fb90ef8cc240b2002c005057d43b622488f905c2104a7f4c499092e337a571c84515c5103e5788aeb14661bdc37a8179081e18147f48a34a1d72ea400a8019002e2a8a5b2cb6511b943a62d486f4a1cf284486c50e58cb21a4a5abc3d5122100362d68a6300d22d5c00650e383a203040be50e1844e237286fc30b053143760eb81cd028d436e0e990a8a1b302ec20c90d786220afa86ac363088e3a8c47c85df1afe43440d081ab082a434e1cb89fd1425433e1b184471d4623e42ef90cf21a2069c0d58f6b1c060522868c72712b22a4a867c239203e0b9c4fd829aa19b005c54750cb802e2b4a6bfc3631afd432610982df057d369e3648da6a18f337447c50c58172194c35250bb92ea42ec4c9800701e9430e11c839a9b4f04ac1e18da7078e0de41bd868d09e6010a667cc810cb62f545a68cab2172333c08280fb0d1a20bc569852f059201f2860c233057d42fe6268c7918ea31841f38e7aa17b14b43e650bba0ae337a85ccc810cb61a4285bc583176542d650089a5028942ce296868ca163343480f90af846633d2856c65301821a92855c5270d1942a61b1901f072e256405d90a7935e05f2852c36315e22bac4fe8a351af610542098221057e018c11c817d214703a41cd509d86c6111c8508de915fe2bf44fe8db71422417480f8ea3082a1c8c84e8ded12dd42861b1844712ea25ec4d790a11d4623e4391872512de35fe80f82e11afe27e2850c36315e22bac4fe8d7b213a105284fc0f1073542761b1905d072e426e074817ca13303c484bc39b0cf208cc8434d138c9a344a84acab913e937663ac8dd8a1271d6450c8daa8a1325ec2848cdea12330ac4368c26a11f03b40a4508d8ff6382a845c79d1a9114264b78509129542263d0879f1295421e325864d1295421611482d49feb12647fa50838cc21b5481650818c8e325283fca7b1c8d41f61bc837b158941ee09586d30aba1af283cc2810aca416283bc0a701560a6a83ac6d3205941ce18683170525142632585090ced41c628087caa0df03a433d506da0c22ef2835cd250f6941a628987baa0cf21b462a506598a640d4402886d18b1418e164882ea0c3191c352505f8c8e28d282ec363088a416e0788396a0b3006400a8042a04f1f243e28223204d415e6ee89e3057e106405d817ca0ab212c827505390aa1f2a828c0490b05413e3f887c6a09b08f43dd504b8c323bd2824d0410829411e17f825aa08b1c647f6504390fe1f9a820ca17160940fe4288cc0a03f0d8c80f503d8732234c33987b6a07729544d14d899b120e6281cc7f30f9140de325864d129140d662987f318a940ce09581608caf195c4a75031978e2e1c67f502f8cb21b24816c12b0d7540ae134826719c140a63e487c5204f0c0412d50259826403466150238682132a810c12b0785407e221901d84720e5280dc29b0532084413750198cae19540bb8ce0a02f0d0445a50158a02)) (q (ReplayFast.packedGroup 6 0x21b44358363088e0e5c06f8d4f046635cc477840517263d746488cb51fd243ec7db8c6f1ce62fdc07780e1225e32044a5883f0c56140c32c91d911f21a4464f8af50e2e16a42f044ef872600dc80d4411a15e330c22388ef06c642c41e88b4b17262f4c5fb820b0822244457f8afd12ce36dc5088ea311f2466c2098415106e20fc41c82b9034225c44b78cbd132e37b44f0811d21a2438c41786470d5620cc30d8a3509da08844f682bf0f9e0c1c450411d92ce193c0bb8179146a047411086ab09da2522208d0b107a22fdc5e98b931696111c4778405082227e450191671b0e2bdc4868ea311f2466c4358873197a1c5c41b883923f2333c64f4411892e126485883d117ee2f4c5c98bd516960f2c22388ef06c613bc640864708222bfc57e8b0112ce36dc5088ad11d46466c27387250e4621cc4ac8977135e266c4f491950e3647d41cd51958c8e03a48ca51f586c608cc14682bf116a10642fd90e30d55104632388ef06c6243443688730886037c07481671fea01542b884e715e2259c51a86ab09da1042273c8ef1d46466c86c44439fd2111c477836308860e6c119823d21b23a8c5788eed146a19f427387a6a1b31c94391900089df122c85883d117ee2f4c5c98b4b0796111c47783630cda47d464f84ef15fa2c046db8a1115a23a8c47c919b0e3e1c8441b883923f225bc4ac8cab10e627844c991fb073603d400390d8a3f708c414687cb116a14b43148c6e89df193c477890d10da21cc27780df02c204543528a811b6e3a8c8cd91f889df3fa422388ef06c6110c1cd8233047a47e47518af115d628d451987a709de1bd28fcc71f0e4240028fac3d117ee0f2c8ec872b01be0e6c11e8d2b195542c622388ef06c643cc6b98397203e42c48b5891115fe2bf44b38db714223a8c20a8bd319021c9439186710e3625bc3528ded21c545ae5c9916b0c9e2f4c8fa8afd1b6e3a8c8fbc71b190147d6477890d10e6353c119901f06c6111c1cb8d731fd2320482e80e90e3640044a58ea30b5247ce5758a330de945ae24b901f06c635cc477916b15fa36dc5088ea317a6320439291eb8e4643028b5cb9317a623bc4868873092e12646a78233203e0d8c22383971ae63fa48f58a81190241748b590571d4647c650b8af6a3d70d8c22383971b6e28447518f6920ad43ce22388ef06c627e45018d7b1b0e2bdc488890d1d4623e48cd886b10e632f441b883f16962e4c5e99001034243ca858c44711de0d8c2028d73072e037c8ec91eb12222bfc57e8db714223a8c47c8413082a2e4c5e98f5d193e1c5c7b4871f106e0ae40bc86f10d221a5c65e90b1146a197429787a3106620bc65a888d0b8947ae1b18447072e037c6a78233203e35cc33688ef080a47ac57e8b011b6e3a8c5c98bd31eba327c38b8f690e3e1a5c4b789590a5a27844c98c6f21ce14f407a51eb892e353c119901f06c6111c1cb866d170a23bc486886d10e647ac64f864f23e22f4c5c98fe8a3e3263c4f182bf23de10645098a15146a28ec3d384ef0df547be0bc817301e947ae477890d10e6125c24c8d4f0466407c1b18447072e35cc34c8f6b01c2327c32791eb15d628cc5c98bd312fe40044a7871f21d147ae1b18f6b10e621b443584970932111c1cb80df203e35cc5c288ef1d4623e438b871f106e229c45286910d2e40c432f865d00662de48f58b83178640028f5c501203e125c24c83631ae640c409b848b231247ac8979001139a00f401b8b73203647b66b3857ca3d72f2c5728f21013e04d28d1c20b20670f9481950afa34642bc49a8c14a3d319ec8f3cd9f146d46be19c84ca9c2f0f3c70b50afa34623bc1b190af128224d45cb8bd7198a3174248843b079a46ba8f2c4912359478e6d28a26a3c316248efc4f30a6547764778cdf1fd23b228ecc65b0e561a4281dc0ef07a2417489781fd0c56143c6e7903b20a1256e4ad875ca15f468c8ec8935198a46d462e4e3d8092191c07783d106c63bb44d089fd146a19ec0a283991c7a407c28784e7022e42ba8edc4f90c2e159a8dac3cd2369468673b8967234147664a091a2a3af365433d51d5921a21b465851a3a346304a8e9ca6b0c5947463b6876920b146be8d791aca39f34944fa514b815a452a8e6c8ef092e472e43a890e9ae3217c6b851c9a0ee08f45e151c787a239cc5fb51c59aba28028e1c851006200cc3e551c1805e00cc598873f0d2d46fe39f91bd8cb21a42739c20b1ce546ee01e80390d4d46e6316909f80d229c2222c363088a427a8d5c515107641328d1c8ef06c6468c8d891ab236f46c46618c5b236b23bc24891ad20222442739c6cf1ce546ce36d865b0e561c343cd85c10b76190a34fce3d0092407c477875b0eb246cc487887512ea337c4e0912f03fa18ac34f8146a367242c800862b115a177482851b1879a316a8d5d1ab17262f4c62d9025087646be5158a29144e27f45088d87203e34348b2c41522ca104a8d6c43b204546ae2488c5aa35303bc33d51a78dae4696395865b2165338e3658ce2a04b316c21d9024a34724ec66451a18a8e467e3ea88d30d4146763fc88e49d9321d419b8ec8a2030de4880519b8892466642088f89d0b384441c8e851a8d465e4bd897f13de0e4c80d834705ce112447c487b959221ea764cec9121d465608e86a4a3271e9413387d6a3231a348c7c4f5231b) (ReplayFast.packedGroup 6 0x23bc1b18f69034227fc4fc8dbd1af6361c20c890d10da21cc4538e03057e27a44f284ef011d380e11982190525140e22388ef06c62d1c5e7841112222bfc57e8db714223a8c47c90ed082a140c08ec3cd0239140e0d085df12ee2b044fe8b61108d1046248811d9282316202ad0af088e23bc08e8cc316962e4c5e980550822380c28183d117ee1b9436786db18de3244640875b0eb227ae15d8aeb214a369215dc647088e23bc1b18ea311f2466c3928723107225644b98971135e337c8e68aff15fa259c51a8a110826105415d817d21c60024353854713d5380e2088bd317262d2c22383630ea23eac6488af10d9e1b0c4fe8bf722ba3202281c41117a62e4c5a5844711de0d8c7018af115d627f46bd8d870bc2353c1cb8415239a37a4640823303aa140c66f4e0388222f4c5c98b4b088e23bc1b18ea321aa1c9439185e113f245743938bf70eb61b3c648441197a62e4c5a5890b1c0610441e88bf70dca1b3c36d8c6f192232043ac84e715e22bcc7768ad1229e45bc72891711c8d388607890009c07124424b849917a62e4c5a587550ea23fa44bd8c9113761b2c36786c318de2fdc640903b1c42139a208cbd31726111c1b1841115e22bac4fe8d7b1a9e0e5c80f82331c0632048ae905d17ee1b3c6488759222d380e3618ef116571d646484411892212645e98b931696111c47783631d4623e48cd883f0822139c392875912b232444e086cb0d9e07f46378bf70b5303bc8ae8e031b9d10465e98b4b19021b5c36d8c6f17ee0124867405597aa1d342088ec907960f448d88bf70b521d4464891c7165640b409580550952129c33286630d7e2b4c2ac80168b53330c1e88bf717a62e4c3a6844711de0d8c64f90ef19221d6c3ac85a915d635ec6c38415121e05a48528d19190116a664f91b107a22fdc1058bd317262d2c22388ef1d4623e48cd8717107e20e43cd8cab197a18942d4872512e24772764c41119862f4c5c98b4b088e23bc1b18ec90eaa1d5c7d58af115d627f46bd8d871a9e407c20991cd046635627d5c7570eaa111c47783631d46466c377871f0e4210544b88a1719be2c148e64ec999862f4c5c98b4b088e0d8c64f8ec915e22bac4fe85e1072e320406f91d89d93330c5e98b931696111c47783631d4623e486a883f0e4a178451389f9204a0e5c8ae80df17ee082c393875b20663242393c44711de0d8c84e90a9209247322f0c44711de0d8c6bd8d87082a47346f481d521411046661874d091610441e583d117ee17845788b2b13fa32443a88cc307a22fdc2f08aeb1af62bcc5688af10922316c105890b17a62e4c5a5874d088e23bc1b18c9f21de32443ac8ec90e4e191c4fb8fab115a20fc42090b9a00245442224fab8c8e2e4c5e98fe9193e3bb424b8499169623bc312879b0e621cb47d582dd1eba42667f48363213240027aecddd06c601942ea867d01d2415c0be822108311c9e640872b0e4d3b262488c5b17a62e4c5a5871722de1c9e3cd86250e4e32ac549c83911591c9e2d48cbc8bc32f4c5c98b4b088e23bc75188f9233620e465e872719561c5c2488c5b17a62e4c5a5874d0b5243643ac90ef192110466618bd317262d2c22388ef06c610147ae841113f2280c6bd8af71d4623e48cd883f0bc21c9e64f875523f1178665e87170922316c24b8bd317262d345a5874d11de16a439290d912de1d644f08c910cc225f435c870d0e1e04c427c81690082106410782be8b53320485c8e13234a43fc10591b28823124462d890b17a62e4c3a6844706c6353c1cb823301be10445798aeb15a217843aa87511fd232443938c8122ba16a2393cbd3169640bc32c8bf70d2644bc296883f18de18ac45645e19af60d8c1cb80df203e124462d849709322f4c5c988ef193e4764640915d20ba2fdc105903319221d6486d4411a03e2f4c5c98b4b0e9a111c47783631d4623e47b4883f12b2400454987550eb21c9c64f8c9122ba43c208ed0af088e23bc1b191b70822330c5a58b9317a63b244888aff15fa35b44fe89671b6e284475188f92336104c20a883f034225c44b789971bda17841e88bf70d9e1b6c6488c81023a42c687190609d932f4c5c98b4b1d920f445fb86e50d9e1b6c6378c9119023fd6323844315fe2bf44b38db70d42150c2734443a2ce191c477890d10da21cc22184e701d22bc47fa8a829d93111c477836321e6353c1cb82331d921b5c36186db18de32445fb80491de221cc3148543121a36342c04ef1892e12645e98b9311de3fa4281c50312fd3b262238363190245ac8ae8c910d9e2fda281cbd317262d2c22386d70db631bc5fb80e1225e253c41f862b0a0623e477890509ac3177c667c977228916a68d18bf6882342bc22388ef06c6330c20885a912222bfc57e8d6d13fa36dc5088ea311f2466c2098415106e20fc41c85e107a22f546488cab17ee471c105812b00aa40cc4be80df193e0e6c38d82311ac232022f0c1a106c6111c8a688ef1a9e0e5c1198bd312e225bc4ac8a6d13c2264c15f8089011a0cdc764830f215218b414c871b009247ba2d4c48b0b520f2c1e88b4d17aa32445fb91c7025601541e183c711b60de41bd86bd0aaa010a2d4c497088e23bc1b190f31ae60e5c80f80df0b522bf46db8a111d4623e45e98c910e2e3da441f90c10e3646f464045a9a1e623bc4868bd310e6)))) (q (q (q (ReplayFast.packedGroup 6 0x103c85c44ef8922110e221894118a243bc627414389221834764890b0e9a1c5c38d814322dd0a361b1844713fa4534776890b11de22b452b8fe922de103c32484ef1e62453c146844512e113be2ea8676881f126424b84c5153a0d8c22389fd229a242c8b78fe91dda23bc3ae8647146a103c1b18447229a45bc8a79098881f019c7ae433d9216124424b844711de0d8c7038ec90c1a0a3c5788af315d627f45688d7b1b0e41746a78397203e08cc074833d081e22b441f90010eaa4302207ceed092e12644778a570a110cf64fe901f20ba1c6c8f5428f892218347648e070e9a3a8c27387170e36050e3ac89410922315c6288c4f0cc2048646e91090e190396248811d010a048430684911d92242c22388ef06c6050c11e883911f23cc45788af315d60cf46e589fd15a2361c3da904d229a0e6c4568a570baa3fa44b880e52111050e24883d107961d3422185a9081e1d44189872b128212442458d2b18a50486042890b0922125c24c811d0e9a111c4778363170a381c764860d0b52050c57889fd1a9e0e5c06f91d906261d543a88fe912f625d44dd899b081e44bc7b5883f03fa0a3c090440f928243f2090c9a102410a3e1478f30862725046284143892216a43068ec91c0e125c3a6844711de0d8c75188f923361c5c41b883f062606643908f690356069c0d089f9140235ec4d28419081e1d647f489e3057e083c11089f70c8a1a74348868d0286110c07d894118a6149c56c444392822f92207c4910916103c208cf011a86032c817810a881f313c64383e716d10c4e8688755200104760428411179e2d1c5c7840f023a111c47783630886111c47783631d4623e439187251afe25dc4b88ac1108e2d844fc8d7b1b0e104c20a890f1bd207541898cde881f04745e78b8f088e23bc1b1840f08872bc457589fd1af6361c6a7901f22c9103e63f8bcf168e111c4778ea321aa1d448698c8e810b111c4778363081e1b9c36c86cd0dc6140c28d844312222bfc57e89fd12ce36dc508914d1d4623e48cd8413082a20fc0d08959135e02141e88be917d61c6c858408586c6111c8a681a112ee27a44b98d4f072e08cc05d82bf01120214854894f0e361bc463a918518c1110e1b184470a36110c1e88b5f162e2fa45f58ff517cd110e1b184470a3646d400084ef15e22bac4fe8d870b5245745af844317d516a64a08c4c8a3702a45cf8bb70b522eca277c8ef088e23e441f919b1d462e1427788ab0a3500060138025000235cc85a8b1691573a8c38d844711de23e48cd84ef107e12648da89591c06270401c803716be2dec0fe9061028e15de4d38a888a3723bc5f48b77165e31844b990010092290c4398629121a363428d4503888e23bc1b18b8f168e2f3c5fa8c7f191e31b41e8915d0c8e38f402489ff13f227dc5788aff1b7a131c488890d0d42126424b84910fa218248cb440f888e23bc1b18503236a103c4888aff15fa2c0477689fd1cee36dc5088ad1229a3a8c47c919b0826105441f8839034218344ac897712e225bc2bb89af13d229b476488ab0e36356480c82bf206e022443a830f146a05f400480e913da1f6c8ee862d0ae619ea80cc9fd046608841cd867114693566045808d22a605f2455d1b51d920684306896f1cee23bc1b188ab21a221b48c990188aef27f41b18447072e353c11981a1229a35b44ac897712e2264c4f48a6d057e02240468875066e0c3c854871b23de22d414c80490c59103e28191b50c1a103a29ec839116d103e28191b51d92356420788ef15d6361c486887306c6111c57889fd229a372c24b849919be14f411e883922da1ed229ecd5911de2bac6c3890d10da14f48da88aa881f23bc5758d87121a21cc4368af315a214f41e88497093246d422388ab10723b2420780ad015622da207caf11b9608f43da879f11a641344fe8363073645345758a331af62bcc5688cdf0aee263c52e840f23de176c88945779b9608f43da879f0f4241344fe8363073645346b68cdf12fe2904844839301ca09bc85d8067067a145c45b85770529356629e8497236a111c47783631d4623e48cd883f10723b24703860d1ab21c848fc897712de21cc4f4890d11562bfc57e8e771422464c15f8419203305e437889491de31e8c51a4d59a36a23bc22388f9107218347038ec9107e466c751853d092e12646ac872521b2459c4ac8977135e27a44778873121a2c045688afd14222bfc73b91b506c622ac8c982bf083205f4074839b05160a343ed85fb116935668da860d1c0e3b24477836321a206ac0d088ab10da243457f8afd13fa39dc508839b232610647788d5891570f2c4554ef1851a0a2c1e591b511de21cc4868aff160239dc56888b50bf61f6c455c8e5128240d229ec497093246d422388ef06c63b24703860d0a7a2bc457589fd1af628cc6c38d4f072e407c486823310e6337c4f182bf0832067405d897120ae252c38f901921d118364a08bae8a7b23bc22388f9107e3a8c38b919b236a2e147038ec9092e0d8c277900112b225cc4bb887313260e4c4f4890d15fe2bf45808d6d13fa259c5088d4f072e430411980df21ce1c6c4a780f50caa16ac29e8a3509da1e8c306826f11560a6409d86a7217e3c044a08c4e9d9325045b74e03888e3a8c47788f9233613bc41f849721b2459c43990c120822432277c4970932) (ReplayFast.packedGroup 6 0x20e4172890d15fe2c046e58ad11f321eca172c54710da239c57a886d11ce20e428888af05ca388c5538d251b0e2bcc48788f9097e376a288c03d10da1e744738839159e2b345658dcb1b6e361c6a387b31c4623dc47c890f05d214440d68a99133725c44cd4af58f3a20e48a58bbb159e2b346e58db70f6638cc47b8501176e1c5c32c8ab38d861a32172c03d10da1e744738839115a22bc31585730f662a9c6928d8715e6243c47b88f91532266c0d682e512e12a664368839062a0c2c7088ab3115d2a46223871b13db0e5c6ca8678930b0fc44c249eb912a247a4cdc6071307076c66f48ab84f60fac15947a781c20d9c1cb40eb88a20f3c4fe8dcb073a0e5407580e111aa0d943da87b7108621142838cf48ebb1a4434981c315211c9e7ef8d448d3f203c02785a08d3b1efc3e085f48ce714a48be45e1802e0064020451b8416059a281c7551b5513be4a18c5a89db21fc3f444e7909632f2221c49118b6250c043440f805e00cc34b433d8d7a187423242bb8a5e3aca147c57f16e508ce05680a7216d085e3a88c888287192437b40e58196042a043c8ef06c642bc223800117462c6c5b18c11010e039410b8c1302861b9c36686e3122247346f48bdf180e300c3ad875101de023c15d89e915e22bac4fe8d7b073608868648412842f301436c8c1281cb2d8c58d8ba3088e23bc1b180e51826050c48891cd121e37a4435886d181e303410b8af115d627f46bd8413082a07544ba808f19be26bc4f490c91a9e0e6c22283cb01d205f43248a35211244fc6054217888e23bc47c88371072302c41787f32239050e3368b1b1746111c1b18aff15fa27f46db8a111d4623e48cd8413082a1c6c3918725106e20e415c8c0912b225dc6059177181d04763a88c0681cb2d8c58d8ba3088e23bc1b18c051826039419e8afd239a243c6f4886b10da303c606811d15e22bac4fe8d7b082610540ea8975011e264c4f490c91a9e0e6c05d819d01ea0f3c4a08c00823b2d8c58d8ba3088e23bc47c8fab106e20e46048c0b0cb61fcc5b240e5980a2d8c58d8ba3088e23bc1b1891115fe2bf44fe89671b6e284475188f92336104c20a8717034220fc41c90d112b225dc4b986f102f2264c4e48a350442090c4a78d4f073613b406f91ef1e0204f43548c06810f124460089411825021643985431d6d01561cd909b0831001610b8242800342bc1b18055010a047407280870dce1b6436686e3000a2c5c1e88000800b0d8c223851b11de00141e88b5f17d22fac5f3828f0eb61d444f5400586c6111c28d88ef02860a3c0028af115d627f46bd8d8722ba10544878b5f17d607543a890a4800b111c1b18ea3000a1c6c391872513f245745af8beb0eb61c9a0a1c363088e146c5bb8143067a103a043c087079a381c306808707960f34119844711de0d8c221823d107223e45788aeb1b9627f44b38d7b1b0e351c3dd87b5073610548e6890f1bd2144c33981d510d6139c01e8039170e2dcc353915689cf45b466f4443810e0f2c1e68233088e23bc1b18ec908862bc45758eed1af6361c2098415239a243c6f481d510da429466f86ef0c9228d4110915b0f4d110e04383cd1d920f2c1e882330e9a111c47783631d46466c7d587230e4a2564034897112de26bc53884430eb61d643238cdf10ea0cdc8e68aff15fa2c0473b8a3514222b44209841520320c3c0be800913da22d43ed85470c5908ce703860d1d92111c4778363067a2bf48e6890f1bd208cc11e883911f22bc45758dcb13fa35ec3da839b08261054110879f03aa02ec670433d888e23bc1b18db714223a8c47c919b1f56105441f828d83424342119c94120ca2392043c33d051a139c22388ef06c6021c119828d09ce001451389f923ca13ba002cea30e4a23bc8cd872312ee27a4223871b06c635ec6c385e10826473400244ef851a3a8c39288ef23362e14273872312b22a6422388f9106e1c6c04383631a9e0e5c118867109de42a4393875d082a00f401c8a1312ce1a9a277c8ef03aa105450b8b05121e250462990650f8d021e477808b010e02343aa909c851b139c19e828c89cf0d8c6b98df91c0e103e51491e4867b2e1422388ef17860cf45e387f312822ebc8f28a2b145227f46db8d4f11f208c4752433d90da3e748a5428d888e23bc1b1828d067a08ce5788aeb15ee27f46bd8d8712ca353c80f8413082a47348f2823303aa0afc4f48ec9011d0cf622388ef1d4643543a88fab16ee434c5bd428d91de1d546f483d521a9039608e8085088e0d8c48580e50dce1b6436686e30a360cf41e88be916be2c5c14784e71fd22bc45798aeb1dda27f45688d7b1b0e45bc8a7828d212e20fc710433d86c6111c28d84910002050c147833d1402280c4d28af709ce00e401b8b5f01de051219ec4970932111c1b1915d20ba353c1cb901f16be08cc07490d909ce26ac284428f8eb2181c2fe8dd517d601248ae91c50b01050e1b184470a3623bc5f48b7718ea31843a88049219e2bc45798aeb134227f45298ad11b0e1a7a072c085023a03941b18447051e2bc44fe914d15d6361c6bd8af315a22bd419e8491092e23bc764860d051a20fc4208143081e1d547f4900113c603c48a081731305103e19e828f15e22bcc5688aeb1af6361c2488ec90c1a0a34420883f06c6111c4fe914d07a2242c3a684ef0eb2)) (q (ReplayFast.packedGroup 6 0x9b2906c3152419483e10d82110729483618484caa4172b5c8e1d1c3168948262fd862ea40f141467a50bb806600c485d520588d60ec2901c50d0ced480638d88e911f547fe324871b0cf14076226901ca3fb11341ca91fb85c6132a8fcc0e9130147d621c8430a1cb1b2487251eb85a210da8f2c6070fa947765148db71c55475e192882ea39f0b44259843696af239c38d875116ae44ba8e3c4510995416e227905aa38b1d642a186a0a383200447251bd922237a44ad51b78e561a528d9c0130022003c2289112a30b20448c2451b8dce146a8d2d15911f14476409911ca333115c8cc51978c5633fa8c2c033005a190436585a4a2ef196c34a517195b63c1636386591e09146e1ff851aa2df004c008800f15b61b648e0516d8e4623da28dc02f005a146a8b5c30f12f5459e16880a2943719248b3445b92b2286c22d516781de2a428b2c45f085d2c360098011001e2c34569515b8c9219e28abc8730eb224520d2c4d1034a132a8a9c5d50bae39428a8c1ad099a069c0d18e46835b06b40d48e46810b1d64042514d84ee129c1e350a1806600c4850514585a220ba75ec8ef1d791eae6db87ab11ed450633a8398a11b21fc84647ab9b1e29943d58676a25f239c715511d805a00c41aa82b6a177212c3e54b0d961a42ea88bd03713860902517cd5d145d160e5298582961b004c008800f161a444e49a8ad6a2131e7c3d08948a1fb01cc016803121e70acc15b831f06b543c611e85131a920e6446991d694f729ec33f50ef86820a4a84cc92d15b12c365869099167a004c008800f128224ac49e8b2916aa008447382e5107233945a08af1100242de7108a8ea1332c3485b90990026004403a800f006245843f9880d100a20dc54f8a8f004225044958b2916aa114486ac341214b239c4368f30961b42dc58683cb21d12c3685b8033005a2c3436885a511ca42dc46d83b70f161aea586d0b7161a27fc5008d251b3e429486a8b1d07d643a636688e4a1ab3c2459e90b721322cc45968513047a1edc860c8d30cf542965968b0d13fa2bc44ff8d251e122cf485b90991662144c1b08b131616004c0088023001e03bc07480f116321b5447283ff08022ca45478451214a413473a8723108a42fe3cf87a119e92c367848b3d216e426459883610026004400790bf01de2c6436a88e507fe10045948a8f08a22c3285fc36100260044007839708a242fa85bd0b7167a4304867c93d169142de008800f00260dbc55190d51662433c5508b35126a2b5c1b0803300621f2440587f3101a2cb454f8a8f21ce42dc8ae45778aee0512873c547009203bc32389ff13f2280452a84c71b3e26942c08e2f0cf2373c312874d0e2e436e0f990d991be1e6a860c011001e004c1b78aa321aa2cc48678aa101de24d456b90c106c220e486c839713fa2bc449588f911ce2d5286cc00f0026004449a8ad706de2a8c85bc447216d433e1f686e70022003c009836f154624d456b892b11ca24f45aa802106ee2c948678086a1ab236c869c6d91e09430685d83cb001e0044009893515ae00bc01690c1163224ac373816716aa2394105893d165200841e68b1d219f20344008b3d05ca2a7a860c00f0022004c1e790bf92822b6285dc36f164142e63f487ef0ffe159a85bc377151942d63ec8119205542c641c8020a15f03c4854c5150a1a33d2852c0330026004400780311b822a341b88aa31c56114447388ff16aa20dc49487cb004220e459e50a1906e20e43e58b3ca13b27dc575509b8c321c4a84cc8db0d8e3c1284bc84508a623fa832c6c32379415e42a885300f941261fc903b820e0eb2819c6a71daf3b5c3ec50259022169280cc4fb0c2215ba7fac54b0a9a33827d5c47b08fa01f27cec437085e3a7e17f8e9e9f3306243894f6b8c8e03bc7aeca7b0cf53c96279856e9d6f193c51a4e9f836a1222742c43105ea10da71ec1df0f35388e12b87c69c4311441e6823d1ab135fe41c834115fa2c046db8ad11afe22da703ce571c0737d45664ddb8c5a3c945364d8d88aa07e42694d7f907223e42298455088223dc6b985d7011617e42fd85ff0bfa43444b78e570c9e37b45678acd12ce28f437d817b01821aaa6b9c8f911ee115422985d7237135666e589fd0f6a351646a839496b7196c8ec872b21fe1c3c5ad87129a570f846a983c1019612bc09a4cf38a2619245b4d1cf0f652d9612b885510a60eac1d781bf00f92bd63d0836514692a6611b8cf28d37384448782651db9176e22b884511f114463d0836514c90b9647388390f3a21b4288890f121a076c54c82e50faa3a5c74f8ab51cee00ac2ed8df51b6e2b3c6a388f9229622b445781ad05d225bc52b84bf12f63b245c942e590da239c288890f1532122c486879d107200f4172860715ea2b3c5668dcb1cee36dc6a387b31c46384447b88f909c609942ed81ad05d2266c5b48a490a9e1a6c5b24b698bb60994108848b1482252c28b864d16cb28d45e9836107122e9c5b0c3e10781266e01e899a95eb239c4368511121a181c172803d121e2a640ed879d1072452c456897b14d62bd43d98d2515e623dc2eb862c95eb181c2ea862c8a2321b43ce88e710722bfc57e8b011b9639dc6db8ad11a8e1ecc7118e111d0a23dc47c914b115e0ba410885db061206b44b8897713e227241a18fb304810b96436879d11ce) (ReplayFast.packedGroup 6 0xfb45695025802600440078d7723ea40928b8c7b30ba616ba812c013001e00445508b21166a2a3c9108b291aee00bc03a8b3d1546100c077921314a245c455286e3204945c62a38513221d409601792211652004c008800f151e2a8c55080ef24262b345288d7708062c8459a8075167a40940108341216e189445a88b710da20e45aa892115ad42de019802d11c21692812c033005a42dc8124e618e563982590c0130022003c6bb802f24422c84330917116aa1d8478491f50026003c0088aa1151e2ca403a8b3d1546100c78286cd16621aec35c80ef022a14ec909899f156a051470f804916924614552521380ea2cf411e8df51bf23a1c6c0839d07320bb42279234a2e3004c008800f12562b4a7a9cad11cad2c963c8870e9643004c008800f151e2a2c7a98b2524422ca403a8b3d0f3a45c491b8b20a2e323c403a8b3d002600440078b1506c627e44fb8b4d0c9245c28d9c1f901da06ba85dc43b06c63be27a9c00f002600445458075167a2a3c9108b291aee00bc7a9848b09622d5491b8aa3047a42ec6a38ab1169a280c1f68f0515422cc4867c0ef23660e7285dc011001e004c55188ed151e48845948d77005e05041f68f0515422cc407790bb15fa243c43690cea177192403a8b3d047a1e7458980231bea363c6fc8a651b0219e41ce85dd0a1a1c7422690baa22747d45904f53801e01c43e79213032a004c0088a8b1aee48dc5518f531402367c5a683ed1e0a2a8459880ef23fe444a91bc00f002600446bb91f587c22b4a7a9c0130022003c5478d77005e01d459e8b0d070208f47a983ed1e0a2a8459880ef23ea0e7291ac075167a2c4c01185dd21fb143485dd0fd12dd3d4e91087cf161a004485d8f53050948ce1f38ad2a4272c34008809d0266484a918c133079148be3ac8daaa45b0b94010522192822d328ebc285065a475a84cc64f2131460e11e90f111aa35226bbcb4d128235da88ec5070f3e1eda87ecb0b00460d9c1b2894880bb045402e50b780ea2cf43128641165a144c8c150998ea21a927e2ca570c5d35de0098011001e2b4c0098011001e444c008800f00263f145518b2912562d5449e802111ce01d459e80130022003c172883919ce2d04578869ba45a42da28dc1151aed0506009800f00222b4a051c49519fd00c64768751122100be0098011001e00c456d8ad30796004c008800f1f8a2a8c0178aa107a20f3c58e8ad9245a447454f802100ea2cf40098011001e24dc4968ad705ca2d52017c02f005a1b840b38795081d00c60518af112ce39dc5a6814100620f2c0098011001e42649198b55163a48d49168817153e43f459641418022003c00983cb01462bc45a68fc515462bac6c38e7700ea2cf45868aa107a20f3c58e8ad9245a44744968a9f00421a6c5aa40a3879601d459e8b0d002600440078b4d1f8a2a8c0518ab515fa05045aa851b15420f441e78b1d15b248b488e8a9f00421a6e708886d04ca1a6c1e088ef09422a3228dc14116aa028c55a8a81169a4264018c51b0022003c00983cb1f8a2a8c017802d16520f340188b1ca1330044007801307963f145518075167a2c341e183c1022a04ac1328b350a362ca41e68b1d245a2a7c91b8e1110262d220a0c011001e004c1e58b4d1f8a2a8c84c8b29079a0f3c58e8b19245a2a7c0a0923521fa205c5524141805e00b4018c14100e600b401882ad0566204c90550fd80ea2cf43ce8b0d07860f0408a812b04ca2cd43238547206542664968b4c814700440078013169a028c5aa90990022003c00983cb1f8a2a8c1e68b1d245e4882051c011001e004c1e58b4d1f8a2a8c017802d006243f40518b29079a0f3c58e8b19245e0acc0a0c3bf0dce058a051d0fd0022003c00983cb169a3f1455180710942129c2548b250326028c49b8ad71d461c5c38d8abf02822a2a87ec011001e004c1e58b4d1f8a2a8c87e9231151d43f65a683cb161a01d459e80130022003c791922f153e24f401090fd05ca24dc56b52378c8e00cc01680130022003c353853b0a8e2a9437185a0a46b0f2c910c929244148ce1e58011001e004c7e28aa324630f341e88ad90a362c627e2cb0d1f8948be03a8b3d0026003c008922d153e37d4409881700422cb47199112a45b00b401888ab900222aa915c6470d4d488e386921f8c4220b290cc8910ef2247a0e7c1cd039e2442905c32106b5470e45e891ea1430f940958e0e9e1304ac367897c80eb470c03a4b4586560a1203ac011001e004c5a6922315462c34039803300ea00c456b921916aa482c5a280211e12428440687f3151e2a7c4368001244e2a3456c83e709420f0414280a1065a0c943e5886711ba20d421b870b0b8948665a6921912522d2290cd2190916487a90ccb4d114600cc01892190f9548a61968284a44f0d042288f30a4472c34017803107c20eba90ccf090fe6488c586807300ea219c46e9219244b23841e052198026004403a828501420cb4192891f243220d2911c3eb101a488649690fca43f003c008801315ae42844518b4d161a01cc038802f006212ac2588b29090a2c941d888eb1546339457b896522562c741f5880d21f9487626588f9243736dc51452198e0a171290bc3e50416137a90ac8eb11f1484e14283c8a1772c341e083c90256100a5a2d0bb1689482e0098011001e239c9055211939a))) (q (q (ReplayFast.packedGroup 6 0x35da936c2e7099549ae1e482a1078549a60fb84cca4cf064421a52579072495c3d952658c8e3b92931d25f1791498690d84cca4bf24d44958bd905ca2f7292ec1910e25496e73c890ea4b3144c70a87b3119e495e692925595e623da7f7c64f1fde00c24a9c4c71b0e471443988cf12190db64a9836ca4a7197485552518ace1f9a927c501133223da7c7c0b501623e3a926c1070d21492e2d18f250b4949264298525105a187c27f5247894249140d98ce8a48b0f6c1d64f4f88d63d3a8c6ccdb2319490e4b284caa4830f145a283c2a47f0074086523d85a620ca91ac3af075606fc91a523b86e20eac91cc46708d201f291bc373075e0eac3e387c9037e17c491ac30300f92b262628ac8a46712cc910c893123d484e168842f065e20ba904c4350e1220ca8e5c30b2395467e4008d8aa16b23dc47d883f089625ba328cd4b098e467c35086a910ee234c32886532169467e6a584c7233d47461fb83f900a146163d68846a3071964363868c8caf17cc0e1807c8cab195432b516f836206528b3ca3d11da1bd40a189110c0a074c05d819d063225d44bf8cdf135e253c844817b06d229927f5c6fb0dea074c0d08feaa2bf372c4fe8d450f6d444e3fe82790fd143f64218e3e943b111c22b849b143a25ba878c90f1bd2073c1868cdea1a700ac01487baa19f1fa43f385570502011285bc1010212065284dc65b2136384a7dfc0d71f7d41e65d0801700320054550507391b60f041e281eb026940662d290190b414166068810ea0af16546fb502b8a2633f2812c3af01a235da393c33f19fd003e00787269f57003c7d54fe1801e47422f0c00f0bc135c60078d709fbb003c82b4b65801e2d923aec00f0eb9369e0078da69fab003c83c4fcd801e41627bbc00f1fb93ca60078fd49e2b003c7f04099801e026204bc00f012d010600780409703003c5c0409b801e026a021c00f00853c3e0078fcc808b003c0224b79801e2de23a4c00f0e912196007886489b7003c26d4f05801e3ca2730c00f1eed35de0078f0e88ef003c23b4739801e1ce26a0c00f1a81343e0078d0e80fb003c03e4d07801e341a676c00f19d9342e0078d0a96ab070c0db8432969b17c42994b4991da1d444864b418bca171259ec2fb06b52cd649a8ad2965306d40c94b1d90d61fba58cc2f305a92c360078b0c930717f44c14b1396162b4a586c86b10da2de454f4b0b801e010c0208d529533003c021804106de0f6c1e24a8b8eb6125448a48ff88a223fa3e9c5150a1a2a62303c6a70c0e1a9234dc26920e61f5a207c23b046a33d2075c3e309423ea203ac3e3078d00be0778b2c804704cc1e14013a2be353a008c88f2289003e0078013002235dc01191851631008e6bb80130022003c0119112805b29b40249051241215fa011c02d001e004c008802315b604dc0178ad722de2d32039c1e5026901c60f28194805f12f41c080eb168235dc0098011001e00bc0398af100e22afa039cd7701d62d041c084bd005e004c008800f15a601d459e80130022003c34d407180e601c41c084bd11e6122458680130022003c6728fb311d223ac5aa8a8b151a12c46938d052432063c8b3402f80ea2cf40098011001e20dc41c8b49157e21fc01780338ffa379a017c87f00e6004c2018f050ff2410c3f4828306ae232c3208f14805b003c0098011005a35da011cd77002600440078023005b48cc56c402381de01d459e8381026e03ac5a08d77005e00cc01680130022003c25e8023028227fc5688dbd081e2a3c2018b29165a2a9437187ff0b4a18943208e610041008e0778075167a00bc58980230fa608f458e8a7914fa34945018399073a23542278b0b00ea1edc59e4b1d805e03ac5a080ef0fa612f46bb8381026e0a1c2018b29163a19ea596c5131b32460a594c075167a08f40098011001e235c323839915ba27fc5948d2521e22cb258ec075167a1f4c25e8d77070204dc1438403002600440078513154a1b8c0778075167a00bc3e9823d01d62d0425e8d77070204dc14384030026003c0088513154a1ffc58e8acd13ae00cc01685a50c4a2cd4730c075167a08f40758b41005e0d0445a8293166321ac13287e896531ffc019802d0aba1b442d04b1d80ea2cf458980231b1e37e41cc839d11ae113c33d8b0b8a2a43f23e9cb1d081f004c008800f081e35da075cd770026004400780eb081f0fac5694141889a08fc1ce40eba4422ca46bb8075167a2c4c58580130022008c0078a8f0fa605041f083ed15462a8411e8b3115b6196c54586d922de103c56b871711d238ac57880eb1c422a9441c90b7166b19045a44b319aee05041f69024964304541e447d3802600440078b3115161f4c56d90d315a51f4e03a8b3d002600440078a8f24422ca46bb802f16421f4c5588a03169a0f841f68aa3154208f48674b21a4422ca46bb802f0026004400789d7169a0f841f68aa3154203bc90947d380ea2cf40098011001e2a3c6bb87d3047a444a3e9c013001e00447308aa100ea2cf45908b350c9e2a3c9108b290f3a35dc0178b131616008c6c08d490a1a2a945a683e10dc62a8c85b80ef0c4a1904909802115022ad456683411ab647d414988b520561f4c08b86a6a3eb04648fa41dd82ee123c0ee51f58ea64182730c0130022003c8c28d769663004c008800f1aee39845989025230b) (ReplayFast.packedGroup 6 0x24258cc225163116862d086110b494a860358017002a006454f529f80d6005c00a801915b136ce6d9929c80e7034c039529d80d6005400c801716f14a6e609827b196938060358e009f9b005c7e6529984b61f2a867c89f219d4a5e4d38a7ca52b0fb48b45293846214043e652918f4633d2947c3c10916243a590cb210d4d4a3624584caa4ff006c1288d76a4e30df446e52638d02237292fc65911b948266c78e50a33b3bd4386506d80920f4c14d503986ee12c41e04ff186de04ac1ef83c49f1f006c0854ee186de35dc937801b24813b4e33588dc9da323ac22391a49d9f041c763c3f5075d3ab61ee83aa9d57111c47c4ea78dc239fe20088e49cbb0dfc46e4e4f844a09726ffcdff0b39361606f83b29a2f0b4c4174bdd8cc236125ecc27307812f5600d811086171334269830b06892f4600d82231aed2b263d082110f6921f6564887c979b345c1364bc98cb639aa5e2c01d02152ee6748890e975b1b848ce4ba98f3a1f5a5d2c3ed02692e861b78b60950f088c12e40b586ee3d12059c83d12dd02c657f896720c1024627c856880df20dc697406b97aa01bc5d68ecf12562f7424880b1016602d40358bb90db21e6c3a6893d17a23b1c5ec844111d62444582896501222e941a0912b09962ea473f8ea71741024649e8bd100d62ee436c8e4f07d62f247d68bc480df3b6c0358bb901222f74543891900de2f32543c06b1772196c32f865d150e397446d8eaa812b1b6c7494091816202cc05a806b17722f5436c879b120e024404a8ead0f023b3632d8eda9d5b01ac5dc8e8b8cb23b6a5e2d25f1789396632787511c5d01be04a806f0cb6197c32e85c51a762a1a72ac1ab21a135be450882e977b006c0c9450f9222075c352406b80d63b3a1cfc455015f1c9447d406d8e46143c33b406b97aa3ab45ee806d0cda02d405880af012202541cf86e70f3601ac1fc816701f22ef42458491175a3a2c1b783c10f0223743838667086e08a45434bbd816201b437380af1d8e2f643368ead17ba0e7c05a879b0e9a01ac1fc8165022a239c4888aff12ce2ef4836406b87da02c4057806b02ce0594065811097831fcc89a4bbd9d1601b2393c3390e4d2ed6420833f115d2ec61e18ff1078d1eae37a88f70b4e20dc416474b8f561462059c39f17a902964b38e550d49024e33388dc80db2f5449e8bd112822ec44958bdd177a024404980951d8e2f643a5871b17821c5c0528647174239fc0598bc91c9e2e946b790eb01de021c5d683771cb23b1c5ec892b17ba24f404a8093012243ac0438bad12822ec4228806b00da12245e88ba5068202d4058883710722f143f98bb50f8e238c5e68ae724121e6a72cc4511f662bc477689fd1c4219ec1ce8bc50a0208c481c4d6f97aa24f45e88941176202cc5e48e4f174a0d047638bd9174224ac5ee8e7f177a024404980950e961c6c5e08717014a1a64336836f07c23b445da8bc5107223e457b8965099623742458e58976b3b1c5ec866d0fe623943718bb5009235bc79888f910d62bc43f48d6d1fe535be41b8d6f0f8e2bfc6a6c2311ada0a6a059cec717b22e845ea892b17ba25045d8893d17a239fc5de8091012602543a5871b1782029434c866d0f9e21b417288a1178a02cc5d283411a9a0f847668f311da310e493f4ecd86de01b40358837179a20bc93f88dd090a107472cce59078535365d28bd117ba024c048809521d6021c9138bad106e0ddc5e688dd105e19a43339270816702945d08ec717b202cc0578093012202541f5880d1f5a0adc15a86e30462095c1328bb521d6151c07784510fb635341ce4e7f816602bc1e583d3079e2e945d48e4f17920b945e28257101a0ada738c0ef0739376608c875b0d4936ee1f18f229a53131c6c38dd89a4319a46944bbd9d8e2ef45ec474b9d8e2f643a58bbd91ce3b423a5c74b1dc22f423a5ced10e962ed45de8bd510161ffc9318bc4977b029432380b5015e2f541cf86e31f1e16942d185010a7634823a5c091012602543a58bc1014a191c5d08ec717b219b42b88ef717aa2f141cf894117622ef49278d6f11ee2bc47768d6d0cee38dc2808ba90f92095c1188ba5161f01241e98b0e9adf01bc41b8bcd0f8a14c433385c30e1a39c46dd4bbd873e237c3f98f8f1da51d2e7688ecd01621bb43a580b5014a1a6404a8091120e1e043cd8ec717b223a43238bbd178a2f54371893d176a3bdc5e84bbd9d8e2f645d080a517624a345d480b10dda1d2c05a8699012a024448387810f361d444748bd5014a191c34c8ec717b2025437188df127a2ed45e88eb91792493c486886b06de401c46e84fb0acd02965d08ec717b202d40588093012202545de8d6f17aa1b343cd892b128224f43a6876117ba2ec45e88bc10e36192473f8bc50c921c6c473928d175226a440587f3101a2ed45e48ba510da243457f8b011dda39dc56891ff0cee464c8a7850f0a0a0292927caff15fa3bb46db924f0ced26662808998a51b1c6c077912f251726ac8ff4e7f9d8e2f644958bdd11ce24f45e8925f179239fc77b8bb4a5131c6c8c0528791d6110447c528591b61994941c10d07614a062fe860b115949fe035836f075a2374334810ca4fb170c386527b85aa20d293cc7f719a949de1a084d2a4eb0f447b542a18fde1f9c1508822a4e726ec0fd527185a62a1a937c3af0196)) (q (ReplayFast.packedGroup 6 0x4f0e2548e0106de0f6c25392bd07894f0600b93b4a77f223c44692bca77b271c4b94fe58efe04cc25c809d1e421f947f286c10cca025a9ddc5c32631490e9218af6a7730dbc1ee8f22a76f0d0479853b58ac6159400a8044a767006400a801715b94ec61418fd50d810d6e15a82b305f20d6a9d7c36f07ba4ada9d6d3ad03824c9c08653ada74e04349d5c07d0a5e1a329d3c07903724e9a9d4c48500f206ec0e193a78c861e6a9d2c07704b94e8e3f482831b654e8617c8358a73f1b6c9ced3270d214e6e12883aea7330a0c25b83c0a72f225444b92bc9fcb3f9433186c08f333edc0b1879902b94c363b3930ca72b0fec1058160a727191c737539182060eb29c7c27b07894e36372836f1fe204ac8108f0d155238029c5c71b0df111c6239847100f94e1e9c3870ea713196c70993878e1a062487bc5bb00f943c622888e714562bc457f91c7099a3ecc71582e721e2069c87b5385906a2ba484253838cce19a454f5381899637f41ca537f87da0fac028537d8d8e3b027bac46d1ee94dee40b86dd26f30fac472537787ba0dbc91a5375a0e609cc0215373840612e409381f0a6e3106c20b836906d6112c2248cf4a6df092c3e4536d90a61fcc80387e9262208a441a536b84920eaa804c7e920121faa9b4c2510f954d9e25b8016a6cb0b3c00b42d984520b640508fd926c71fbc3f487f50acd4d86140827310413f6e9b0847b08fa3f6a9b0c8db07624d743438d7112094d7e2568016a6bb236c08483b0a6b7118c230807ca6b31f2c297868526af24149aac46f08da01f27edc07d1ae23f6a9a9c43703ca0f229a8c5010d2d27ae3b789eaa69f12841e0526d8ea23b928fdc2ed24d90ba617491faa69b0b1c21746579102220c00a406b80d6195a8e8c06b23a148d60359234a47701ac91d523780d648da007c06b001d3eae0358faa9fc301ac7f045e180d617826b8c06b1ae13f760358fdc96cb01ac5b2475d80d61d727eac06b1fa93dde0358f769e5301ac7944f1580d63c5200bc06b002d00560358014803301ac00c4fe580d63f923a4c06b0e9121960358864941f01ac50744db80d6136a782c06b1e0939860358e609bc701ac6f1447780d611da39cc06b0e7134f60358d3c9a8301ac6a0405180d60142029c06b00a534e60358d3880fb01ac03e4d0780d6341a676c06b19d9342e0358d0aa6970bb422d53498ff622142ad87eca68f32840188ccc8e6701ac39b873300f906f608381bb037a40ec46d8690a6730f7c0839338a65719641bb8d6b0ed61b0c0988133123e1ae430f92bd26560ca421b9345836a06529a1c3e920414d061e787a6a67f0c041d850cb80d60064865533d929625c41b2901ca67701ac12b8e230f9217c491a523980d648e299cc06b20760ebc007933785fe4cd60e18484a6670c0c18083b2a66301ac676882ea19b01ac00c90cca55b01ac1e287eb255a1fa2796cf2d11594cbe330871517ba1c34996c1b725814cae259842f0652247a7bcc1ef1ef14ca634886950dae14ca993c06b0e7a1d0403e532586f6006c6a983e101962d72991c9151cf22ea2990c7330e254c7e98e86690cce2b5c4738ac4a63b4c7466688e919454c7647388ed19414c6e66288e7198d2c4e035801500322c4a98cc833105a0ca416a531780d6005c00a801915194c5619382d4a62701ac29690b30f8a1f245ce85f3060201f2988c61709f21712987c01f0b7e0b5a986c06b0b7601f439881830e1d260640087e882df25c44a580e702de26024f3c80313cd4c2e09883c8a613092c7ec5307813a02842b39305803a04d2981c897123d4b060f292c09187230c3cd530183720832979c1ef25e54bfe3f887e8a5fb1c6c55652fb81c6422297cc7f50fd14bde0c48434a5eb156435c52f383ce1c3a978c453067e132a977c9c7048904be0978096a5db2bc47768e50a5d707ac06e494d86d62532974c6471ded4b9e1728c2aa5cb0bc41ab4dfb84ee37ea971c0c502f536460248d90a5c33af41ea9286a5bf09d415952dd8d9a1ae296dc5131d2d4b6614187e8a5af299457e8916a5ab087c15f41d78eb624440eb86aaa5a74a1c968c3d522514b3e6db9286958f361c5198911121a1bd418c8605158d4b3628992cb8a8e3a5a964c5e70b8d4b1e84e88f6a58b30f411e8bfea587310c41c8c3ca583034c0c952bf9856307c6138e3318394af603580150bc14aee3ce87b2a573192c11b8cf6a56f09dc1e052b5837e1222959c3eb086e08a414251ad962a37f48d652b180d6005c00c801515ad4abe41b882d1f694ab60f58d38a557013c15b52a9865a3f32953c1330d753f360358fcca54b010c02083c8943b114450e44438702110a000c28700012a463248a90810f241c04352858cb24a125cac37b1729226e03581b300f9226644c80a11135376e0568dda943b116450e519581de4652221c287088549663ce92588003241c000440f8052103a3e9c0290fa53fd601e8ff495230d8c54840878702021a876c8eb21d93dbe4258f6ea49316c49244a1b86c6286a695c3771a5540c659f9030a25323bc89450bb879a42ea80ec3cd20390aee42d82baa33723ac8cd4da78cb2369a7e9c6211fa53aae4758eaaa227221c8894983815a260a281c8ed0a054a8e44587eea29b0f8c8a651bf8d8646fa682c3771a0945d61709174a10b0c9484240918c2e) (ReplayFast.packedGroup 6 0x10a621488dc89af222479384d696fb0dbc6df44d7890651d4a4e84bb09ae2df4a4f944089af120c38988db0cce19a4020804309ae0f12a4ec48329422df4a4e54a18ef21c34a4fc6670cd2026aa4ed43b29352df600c801516fa14daa4dc019264b005455f4f2789062224a4a8713264a02747938b29120952660da92c0a92f33044778c40a64b120c44494950e2652642539324a90f0334a38532589065254389870d096e0274a4685990b2a1d34195848b0a0225143ff88171df633043b08fcf12222bf46db8cbf2926521c21c836f07c2354c99283ad026a052ca4b4fcf9f9e32faa4cc09d291a204465e549781a604d4a388166a92b199c3348098a9273ed447c549199ba4a1aa47c2e51985523629a8539003a2df2a45c5930bd614e2a44c07900f61212a15c58909e614d2444c8892856196c93854879f6a33044888aff15fa372c6db87b311f252066298451184951ee126830491132224a159485002e0c9c70094810f8251eaa42c1ef03ce384aa41c34118a55206a3c809d2856196c00f801b283a064ca388079288751b4299542b9112007ca1594430f8251cca408017031e07bc3888ef50b760b4c298882f0fea201c450548186fa0caca3fc2cd045d51ce25984b5002d510ea158889003e120c29a858928e6510aa3bcfb5197d51ce0f7935ea88748f4a1c8711031e005c19784b31fae32f44088cc1194e32fc658943385ca32eaa18d443286550ae44494770b261654a1887c128e63bd4a3c942b002d51f67e088ef188d51e61978327105d51cea39947903de005c700832728f70de411754798e22060c00b8e01064e08bc46d870ca8632224a3b8589003e140429b848328ea01e4a3982310036005c0c9832f0e2220b43a693671fae32f449a94791df6122c660891128622bfaa3ccfc1286750cc6665477803e14d429887c100f21794a39d47328eb07bc0f38710a8e7006c00b8e0103260c9c38988db045d4d9e25c9366a8e306cc0c94889911251be32d91149c83325465c8e4118e551b62ca8690a8a30d8c4ed4889803e51443e088890b661704a35d1611979136626c879aa8d3303461f8c552256309aa33c3ab07620f7c980546582c605940dc8110a8c731fc3238c8ea8c3198435c54578c8e3232444c8890ec6515aa2fc47712095176238945b87b60eaaa2ccc390c8e30daa2bc09f003e006ca298710a8ab16542c486b8a8a7064c03c81b10a6216542c9879aa8a3222404f84830036007c29b807903261d8c388543b8ef21c42444c37d1a022222a18cdcb286150de57f8910a867239c65f54318f6e329a444d431003e222440888050a6922263b194312866222400f88070a62179491e87f10f820df4245943b016a1c44a1b842b10d608bc1328ccb197e514c57f8e7728a232d2444c8070ef2222405a9436a8671d8c00f9431090622f4a195453a886243aa26c3ab07620f7c086536b87ee4daaa24c3f7075550c61be8d01286251344058763289151463ed8c6b0a8e3232a27ccb30a8e31b2a26d4310962007c29b84830a6a17ac2c487ff0ec6512a77dcefb194d50d66e59434a887239c660543186fa510c3e09431213614b42159361045d50c63b19443096251242ca85890b261fd4a18944ba47a22643115449816a1f04258837d003e14c4a1b85e5247a1c4444c842b0fc208baa21c4b1003e510c84d94470b661c2430785330b2a50c63cd84d92861511e91e8cbca8871d8ca21544584e608baa21c4b1003e14d429b85950bd650ec3cd84d9128951063b1870ca87f0eac1d883f5021950f65f98c8d1b8a31f2a1dd4390b664d5aa1cc711083e2412a1bc7c106fa007c29885e50bd61c44311842b0ad61f8c11754358f66329aa19c70d0cb614dc29a85eb0b12188aa18c5b306fa007c46e942f8cb614dc4059357128950b6237807ca8571d9c0f1879aa85317ac29854278136432a916d22d15354bde91c92f6a84b07ac0f28436a84732dc38d8c98a843151c32385791aba28da243c07900f6121aa0fc1671f5a3eda93ec66724f94f2600b93c8a5733524689867f257219da902c3712409507632d909b1dea1c4aa0dc88111064af2a0cce510cee1924643539180fa11c49c8541784924b7aa0ac36b13ed504e3fb824b1a7d50461ba837327c5503e12983b2a81b1b24926449f9446127a872c10721c9502e3fb87e89fff05cc7ff54098efe1df47e6540780d22b0c424540586f62cd61bc8b34a8070734885540189721dc448f53ff8fea4c4a9fec12708054f7e3bf877d27fa0a0c9ef837927c61fba9efc28307924f7c35b8fd6a7fb0dec00a828326154fee2238eab23e210529fcc379012d4fde1f283c6a5eb1b1497a53f580a60ab2085c693173a042a9f9c277078d054634a81510d194fc63c393ee99ab200c2ab8cd4a7d70fa49f553ef8f0a1a329f6d3270d224e9c08553eb89724fa609383c6a7cf170c41653e581de30cc5488c5ca7c7158c022539782664e5a9f0c019157d4f7e91883c926164e5c9e88040a46312e491853dd88a213329edc3e91f6e057a9ecc565141e12b4257929ca7af4aa43f553d58fde22144438016a7a704cc25483c8a783159425484a727814f462b187eea79f128421853cda20a0f229e5d2ad1b754f2600a801915894f1e31081ef065e005a19dc2e906760a6a847c1f9211d4f1609886650d81))))) (q (q (q (q (ReplayFast.packedGroup 6 0x2474a1384d728f2003c2f794e70cb61bfc6fb882d10661fd440388a1293e0b24a6d54e7801e1cac007891d09ae37dc407880729cb39aca3454dfa96a325248ed42709ae51e43e0800f0bde1c5c48e842729be201440691610cb61cd446e848b097212ac7358cdb06f20dec8999317256252145518021151e44ac475921b11f5247637e891d1059537ea13800f0bde109c398807d29be19a437f883305922b4aa71cc451d4630b2a6fd47929bd53861d583b306ea0432213c667084d537e25c88dd19b60dec8654427803a170c21350579bee415c2c49460a84f003c3c29426a9bb305c618915d17f5536e398807ca9b3320c3238c92a8d70dcc1ba8f0ea84f003ca35801d0cce509a3c7c78f0c45535e47d8cc8a9ab07040e183b0a8d7003c395946aa99f0f74583546b89ae1f04a35800ea8bb0dbca2e54ad986e32140438c1ea8d717bca35488987be2c1a26bc4d7001e222437e94ad03de1cac6e8801f1fa60062444c00f0e5622227d0c2c91f42005aa65d115299307ac0f3809706f60372a42c4470882306aa3ac8eb0f3a495aa1acc3d1b82314a26bc00f0e56135a992c019002e4c92a13c4f5084d3a0e1828d530901336e1bc837b013510a6a3b842889af003c397800f0bde14e438b85011f9e32f440887ff09ad22266e8866709060074213c4270e29135e65f94771df623dca1a8af0885336dc47b8cbe884f06dc0f38192801f222426b800f19b651e474185270cb65214a138429298e026c7d888050fe6228421354278cb610a448e8427884e20ba214c65b0852384a8b1d0f908da11bc20e807d0bca20ca741c4d719b651e4007888922c607bca638e83101614845694e83a2c607bc26b8cdb28f251d444494bb105a188400c8e831f61458e26b8cdb28f21f04007888924fa348484d94c9013616ec8b090ca9f4748e41d84cdb801e336c32d8fa3120a11b4237841f22c601f27d1d47519b6521400794cb299e531c26b88891f46147c54d809b158a2b5ca1388110ffe008417292a09f47196c8c78fa30e25532e66d94850cb6003c26b888924fa34849c4870d0596463ca3a882f0132026ca6590caa8eb12c40074cdb801e135c444848328ea497484d8cdb105a247431080190a6a026c56994cb90221ffc4504cdb865e336c04c509b8e223e8e2158832801f426ca6585271112521426b94790f8214bc0078fd31f4612ec4a08fb1802a2b4a7d1d4cb290a135c84d88890f82149c2978765001f196ca3c848b1c261c347d18169032617045468077036a4c54482882f15ae21ac475891909762b1400790eb28a2284457e8fb09d07201474154d392f620fc4b754cb89ae426ca3c8889299607bc7e9801928da202c0f7801500322b4aa65c4d7213651e4444927d28da202ca648ad31f4719a47d18014a993079c04b86690e1d51b6a5d94c90a6146360d8879aa137533c44484d72996521432d94d129a6005484d8621290e51b48c654d3a99e222426b94cb290a534c25d865b29aa147c04d8941219553568c78713032601dc98c54d39112135ca6594850eca53428c6d18d1059534632d870d0e1e463ca43946ca99f51e426b54cd879631146658c5b185a44a41b1917315fd523e6558ccb1992523c65a54cb890651d4a5694cb293e3f4c38654cb8906006429b94c980f64c62a56c32f1059135e44494ad09ad531e00a861924b952b61bb94ad11b953161bb8092a4bb19a492e54c3996221b465d400f86de0f6c00783aaa947528c66044d789ae250465e54c1913e4a72a5fc667297b19a456954b7a96e311aa5dc5e509ea14c2a4dc6bb29365182a58cc3f10da310aa54d45d07b6179458394870e2151a66228ccb010e30b29f0c4710761446688c819289b3311461683630829135ea5484d909762224a4a84d727c2149c88c8098a7c34f843a694a909b212ec19584d7091632f440287f3101a202c3b094b128d152e66238ccd296f021c617546998fa525c6608911296a2bfc58286471976259c4b286a1185251a42a38087186952d661c8087184152c66a98115292e52c463e54b3991e513c35554b19982244457f896720c23232a57c36f24de0f129f0d4a909b212ec0508ef5111252543864a2f945e15fa26cc88927c2196c3b284d8a95b199ca55c669157d4f863b293e0a953027c77a9474a94f0d8c21d8414a94730a40438c40a7c3135c3e088890972136446d86670cd2010c01f804127060f143889487032601e40da81b10a6245841d88595101e057c20144d991ba1c3c38680d92705135e26b865b09b22224a0e819127061c34a4284ad0ec64f829c1cef509ea026a6dfc7870e19136626b88891b7e5214253938309b14b169628c1889b3196ca519485233a3bd430784d8a94b1b0ca4e519d8cb6467438854a38b2a463c386549d8d763b0495e949b8262157c022519da90e1a426dfc4d7290a36fc25d919d0f0e5074a4391d8a33b135c32d80a12339510e2798566a873034c09a4f2795e64a1c62d4dbf89ae2224a0e81e71b7e1de425b949a9b7f135ca0e81e7290e196c38685e509ea510a26bc4d7090636fc7938889287251d49c1c763293536fe79384d7111236fca4e8cbd06ee024c29a87ff1db619a49c18ad7245a2b126dfc4d7197a120c40885350cce36faa50c667157d527624194752942526a793c4d709062224a4a8dbf8e26) (ReplayFast.packedGroup 6 0x2272a8bc7671c2622f4a8a546d85f6470c403800f297651b44168833045222049b2822d2a2e555c1e453f5820a4e7a911c5c12445470e06c82fb0f82003caaa95592a9e470c32d852f10424a44a9b93f5299a0de49b09365045d5566aaa80d905f6003c3fb8f930cb639ac83e4f939f2e52eca368f9310660de479095172aaf07b4388521f8b82487a833d06718b13ab61b78eacaaab036417d87c1101e14ac4a2945d28d1519e1b79466aaa700ec3ed54998ec21b0ca4c554fa97614c4a36882d1066552c03c801b2a9e027c4505551836a3baaaa6c7612933198438794990d7d550e330809f2a861ddc387507da0fa23729fac3e3002a09dc8a6834d02464fd2a9bd2910ece550c38754418ec2518283ed07d06f20dec546808715454a462e09440a38703644a251198826074c0be42e791b60f247e694f50085036649280d885b322d417388ac81b30bec3e0800f0a02036404e877b22320b647ab91c30c8a236c32d8669123e025c435820f126254dc2ca8593101e14ac3cd835d105607cc10081e1040608bc03e826505ba0c141e18439079633245a58b9317a631146098cb51902330c62d8bf711d60d0479884d3107e28ac5148eed1cee36dc33d87d7073e038c94850d78832435c20a5539980e323c93b8c4e905720ac1648711030601f2a9bc00f29765544419552b91d654aa8e1c0d9113b4fe446e42d98ef6027404f87c11dea1c3446d865b0cc219a448f8097113a1fd43f08531045e01ec16c51198ef6003c8e140d9801e446432d87652a6e196c6758e1311ba247c06c8893219554de3b29536aa6b1144619550586f653361f18b80a8a74cf466f511985f61f0400787652232236c334891f299a514c388861b25524af41e451198eca1c3438794bb0b2a164c3cd81b1223153d646d827d0791533646d8fd92929520e03b818701320b527c9d4bb28da552c00b42fbaa9a53d417d865b0cd214dc29a948b090601e42ca950d1f254c869de8240a45b520c6054f93aa9a0bec32d848329ea19a429b807903261c44a15890511b63e4c007893b0ec63c4c916881b07ba543a916c6610cd238f495495109c7b4a747eb8b7885f75534a7a82fb221a463c2ca85930ece38f438742fbaa9a53d47c99505245a54d448294d1127610e43c3874d0ec6476406f951d037e16ec8c7807d1f56166417d82ff05ea4c8440d9331255253341565535aa0a5534a7a8f93001e14dc241953900f21c34389881b1dd61d8c3b085e0aa17032c0205505aa9a53d4a8287631dea1c4ca9a87872a1554d6a9a8536aa9b32f4aa6865b0cd2374429b85352916120c03c807b0b2a20b441993192a9e54363b3950caaa3545c388554f83264d943108710aa9b53bcaa6876729fa1c3c2ca85931c7955367c9922d2642523aa8fd54b0b76549441782c52a3d552e416832910654c8665e922d2a961d8c7c994ef2a724c8441185950a52553400a8017262e4f240438e6b154555364479525105e0b14a8f8690aa9753bc38694d1090548b6a77876529fa1c3438785950b26120c3cd81df29a145ee00a922c9d5332bc8bd8ea8a45b4ac49508017245a4f22aa4c271045d551ea928098aa8b091c1175543813a2284a8a5541813a2282a9fc893058a20baa9ec18d012d51d66228cab199232d4a3a8cc2a7f30dec9fc553b90723aaa990c8031f2e54e48c7853329fa20b49908079111e07a4a7955399f2e374429b848300f620cc8869365263117862f0943984ee0f041e483e9287154de48f952d0e1954d603c9118aa67094c1d555318ec23b02a97c2e518b153c6a78941d2a121a42a96c61b1de93e4e65e8f930cb6120c7e1552b888e1062a94c01715a5549e35e80cb1e1d54969b2882e9f2753bc7c94fc7859220ca7c9cfc71f2620542f2853529fa5474a90c7870d2154560c1818d2a2a01f2a8bc1e5031a0f2411480969f8f32f4a8d8595001e3f1c29486912a4222f4a8b55239cf23af2a8bc7672a2d548665e951b0b2a003c7e386912a3a170429495210caf220c32b90caaa4320bc9b2951f058a5462a8fc07d05aa03fc04c551d8e1a5424389551ba31e207c43f882c9f8f14dc241807900f61c3438981e91f8e3bac9608657106242141e45519802a432aa8bc70f29a2226c0669515a0c6025aa89d4870761544646d83c907820f7c7df550f87860f04020827d257954363888e3d0325542ea0e91792a1307a4a4355079cf2245a2f0c0150bc23f341e455058e1a53c424155038e221e6c0ef919caa031b0c4be54ff987a124462954fda31e14cc2f7870ca9f7311c2488c5ca9f331042488c56a9ef08f461754f58e6a3742a79c015032553c638694d1013e3bd226bc34f04ee0cc2007c4d7298a003a48ec7630c45003e00785ef123a135ca7887c11d9a458255fc017157d53c600794ef8bde1cac29b54ed8f6637d456688af197553ae1658832923b135ca62800f0e562472754ccaf198e3aa46664f939012205429947798ef222447c94fa386e23e8a48ec00f09ae17bc6e88df70fea201c48e873100fa539c65e54e9858e2afaa73d4790596532e4178833284f17044504fd388561c527d0c1eb2579247625884d7801e17bc26b87c1284e51e448e8fd329ce458434587330cb620344029479299639ac46e8fa120fa336c1bd8a8d010e43aa7e9c01f084e3f4c0f78018a9cf)) (q (ReplayFast.packedGroup 6 0x21c61454f18cce149c46f94f0aad71d8c3b38018aad351dc57f8dcb194e30a48268c0eaabb0beca9694c109ea199c3b38811100a5574a46d48d0e25557636c9496aa9f27f48ae55139652544a463c8c70f3554de6408647192154b617d84f5288e32f2a8dcc1f047a3012a7bc6471c5d5306a6282faa88f199c88692232a9600627a8c37d1ea1109621287091ba2488ca55843705960b4403e81bf15a6511ca6354ab86fe10846b7c0991add51fea5187090862512e1bf8ad2884b1c4c21288329ba30df46e8544783da0372a17c271066150ae13983c1055208ba9a6d4c312194a0e1be9282a54b1fec3fe951aa4ef187431087ee957f0df455f827f002d37de163822e85f7036417d8eda8b2b0df44c242fb8b2a24d495286691bee196c2ca8d370a6a204485d853700f60bec40b826300f250ac241948b01b2003c32b927712821222952c92b0b2937de32d85950cd2236c06c800f101652ec6fb923d254937de2ca865b0f8245842f586611a6e202c2b594bb100a0364a55892b113237da93bc8db08623d6c383944b157d37de46d8657123a4a0a69bc7f30ffe14d24f5d4f7182916562ca80d90cb6120c33489ea930b026404d80972981165633488db001e4a944c285951a6d261633488db001e26149528d378cb652eca2380d8930b19a446d800f254a201c29588db01b2003c6fb89850ec61d9c3838d37002d26162c988db01b2003c3cd942f09ba08244c24df78eca247c6fb94469f4732ec62b9277181d37de46d952d0e1637461698436930b4d3403e42fb85f6196c4ca80d885f7036400782fb0bde37446fb92391bca06447d142fb81b2003c17d89850a6e14d4a45942b00f651fc40888170ffe497471483711256195c85d923d113224748bd82cd085e117c1af827d066153be11487eea8ff036400782fb24ba27ae65e923d15a5195e0c78656930b036400782fb0f82261440287f3101645842f5925d125653a476d951f0ad624ac44c891d24ba0dc44f587672ad550fea4a82d693d724aca8f856b1132247492e83710e22063c470950e930b1f0406c800f05f64974714943f0fea14c403c898513d61f048278944957f51fc00b49eba4ba1d944f587111eae4c0c0c78abea87f036400782fb287e3f0c65e5283802e0b3413e822e930b0dc422f8985250550fe06c8e29001e0bec92e8fa31042273ca1f8944a9d348f404d94a2a95332f4a51c82d2a962282a1fc0d9001e0bec92e8fa30a6201e400782fb24ba20843e08371287e1d943888425106632f27d1c7c106e214ac91c8fa3085e379444d82cb29d10bee1b885e5090648e43e0842f1bca3e8c0c8889b05960b1c9c140d981b224d417d4fb19f6204d2a4bc65b233b547434850bb8132026c04b917a87e70b9461e42fb81b20bec32d80b129de1b648ec83f30ffe2cd283ec28307810fce06c82fb0db2476405894ef0cb60fcc4088b3487e7036417d86d923b202c4a77865b07e62cd68c7951c87e7557406c881707e60bec32d907c926f305c61890bb18bd0fce06c82fb0db24764080865b016253bc294955d07e654dc9488fbb013245ea17dc0d9016214dc03c84831ba2003c47082fb07863ec496087110e261d8c334950e8163036405889370cb61cd446e88df0d22033c59a49378162036440587f3100a1f04aae800f0a0245846fb94bb00f201ec49b954f120a0bec470847f11ba0ebc32280df292e370c96087110e9a3304a618c7d121a2bfc786ceed0cf50fce32d951d283a3bd404f948681630364aae8805101a02c432d83f320f9184e321809f0c26467274ad54b24463a521f9cbc90163036440587f3100a1f04aae800f22c237dcaa78079101652ec6fb880d100a1f04ab494a3101652ec17d87f3100a1f041f983af2a3a1984334810d1f9e370c786811529521d346608cbb18fa323405891d4aad301e44068805291255a4a51556baa1e0b9c1f68fbeaad30bec77583b10cd25472ab3ccdd0f65557649580d8a17720e485d505786823a62775c3b107560fe408642fb91b61c4c8868eea81b3036439780d905f6415c3fa955caacb2594895505781b20bec82b88072ab94b469688dc0aac73f0447d5057a0ae03642f7871705f6557465a8ccb198621b46648c450f82203ca34955f28ba316aaafcdc107aa3af2aaec72b1bed54d64368ebca9333f0447d9485189230648978c32a5db5214a9a8c18a0af0364280872b0eca415c498872b190232446648c450e2e316c7c9d2ed1b8111de09392bc858b404475e40d9997a11dc17d80d9058a2414aae800f1f26196ca02d40511b911de17d80d9058a2414aae84392abe0a1c404954f0cb614bc9118fab08ee15a4a4c8b93188a31bc65a8ccb198630b462d8c9111de21b41b184910a8e3af457f8afd13fa259c73b8a111a66136420988d302d21c3c3a687870d5645e406080df07360b7c4a3556191de44a4833890caabf2414aae893910415576407852b100e3eaca34555b810e3af460d414f8782053c1e455598db64932aabcfcd257a0f1aaaac61d0ad1547e33087610e19520e33482e6a8db310c0438c2aa387034c02042c5858a32f2840cc3f092231527d8c1ed03ca1c427bbd0811909195e3b38710858b0beca3691c30f82555432d92230cae20bca9282c51c261e1c348951f1f610b16a418f77058a53caaaad46d0cb6) (ReplayFast.packedGroup 6 0x243c75e848b18b60f6ca969570a76f11049db5579988a33246618bd3169632f461694e323363aaca2894f10bbe20dc0d082b9105e20cc4bb85c113d2228418382beaaeb1b7c6684b6584ae2d943e55427a84e20baab9c123008155c6a6583c0aa5b1efc4299234aa0b1e8c3ea4cd18cb63342a65d1d72a5a09f4a6554758d82163c35d51b786f25414899406f9bf236dc755806f1a9d457641b95688517332c65e884b09ce465c14587cb04b2094498c85c315a619a47354f098cc239aa6b0c65b021251d2697c1870e1d0a2e273947d197a212c40388091146465c664828b18dd2db62628a7129d90a2e6168c4506c6111c6098cb50f52110cab489fd1cee3c2464885471a5e2db46168c4506c6111c5e98b4b121e1f6c57e828b1b6e28441cd94e321da3d840d58d609a5f27f46978d4e9e1319847848bf707a245741cb8c8101be46daab4ca1315fe104c48782b91dd154b611491d6a9e3111c1b18412a1bf09a486f4b6d90d62db2a76c57f0b02175431749178eb6245aa6ac1f919fd465e3de80b0a1ab31042238c2889cf109441b87bf09ce32f44298fdd10aa06241bb94bf232e203c9198829087232d46618ccb1992304c86a8c5aa32f0624a5f80b529aa066441b8b4b17262f4c65a8cc3199633246378c2d1922316c16d886d11ce3ecc8528af315d60cfc19c8ad11b0e22b4545922f232d53560c4837124725354414c4351052497438988db0cce10d41698ad2a9cb4e1c38888db105210d2a6dccc1298f530c48742f788c20bdc21744e789ce1092a5fd35b279f0ddc9e7548b8e66384aa3fd4c71a414d7e638854719254cbe257935ea4cf1cbc482521f86fe499a384c37708691096007932f197a1c2421246fd8cce52a2212c6fd243e1094952d47903de5462384c37d247a0b4ca4585bb0b8220bc127807d11420624a3c8dd08dfb52fca5492a515a5109690f94a30b861c2438286fd0b763744212947ea54b0dfc0c893911a421c54a7394790b76170403e92a5002953169199386a953170c27f882d0c3e528aa45d23d05a608bc2e0882f065a22824a8c951121d51d63998694a897155427f53f78cce1c3c38681890b6e01f29c8c1911a423a1491940d995ce036412d43f187e24e42997ccbd228a3a0c404800f2a324fdc1b887cb04a24cba952c1eb25494fde74191452a321f2c0c78ae719f64fdc12d84af1ba14fde17f824f289610d2997c8dd0cce19a404b52a5838203728a2c883228948ce39694da9f8702443604e838b8222044164b5589424fda2cac72b0d1916262de80188a6f379421a832705ad10a646e87cb0cce0944569435d85fe122217dc19119d1036617f8432801f02c400782fb0bde1cacab9400f801e02c4ab480d91eae32f2161c6670032063c38a40d985f61cbc058956905f617bc00782c306ba036433384f50e2a06dc9608cbd254a1cac29c880328d235d44a2435d85f655a4007835d0cb61ccc29b835d05f655e4399435d85860bec2f7835c858755a417d800f0586196c399852701b210a429bc7032aea0b2ca78442985f60b0c058852701b2196c39987f12ad21c54a7581910b2a2372161c0b10fe21fdc3fa82fb0bde14c433394c529c902c617d872f0b1224ac161952d05f617bc05885390b12205c29b8667003e00742419569001e1c5439892c10326027414288e1078d0b0ea9682fb0bde02c42c495710a6e199ca45848323c255a438b800f0a021c54398818f00fa53ac44c862300320b0c44c947728623bec6608429298632c455a8acd0fae0994198833329da22bc654458981620bec38b850116aa1624497947496ab0bec2f7952d016214dc33395690e62120c38a801d0b12064c04f8cbd1f86528a2c4d52d05f617bc058835d89061cc4abd42db98b6114461640b185f61cbc5aa892b05f617bcab4952d0f821624058866709ea2d54ab8880d003e007438a81b72582064c03e809f013a528c14282db12820d747414b5585f61cbc2c480b109e613d4a96956905f61c5c5aa932f126214046648f6f9902311462d8f9319212d562c480b109ea199cab48715003a0bec0db8193013e52a417d952d0f823dbc65e4b299992332c622955f18b516265aa892b0b111de646d87011d0916265aa956905f617bc007957d0b12164c2908cbd0ef248cc398807d29d61c0c5948e8506fe55faabed52d2af92d563e0952d05f617bc5aa94c522c152aea618cc0a70748e41b88eea96ab55a417d85ef001e52ac03e818903862d5421888db06fa0dfc38a93830b861704168957f812e432aa55c00f05f655fcac18521295632f2ac1d52d297655e2abfc8052afd56066608c29225e315aabfd52d100e55f6a5d82fb0bde55a429886670e2a06dcabdc07d2af353ac65e54aba9d60b2c38185c116523a14a558432aaef011402086beaaeb1c545948e8506fe4e0aa78c73310661c0ca7855738fe61ffc29c5571900a204429c556f85ea20caab6d35b086555a63c282faaabb0ca419287eea89b0dbca26552d8e560beaa78c3771d0952367108af096530df4163843685f70bec00e866709ea2ca4a46870c96532414389910d11ba108c594548daa5a24aca4654c19cae3052a46d4c12aba0bec27a94472a5a53c4ab584f50cce1404ab6948d102e1ffc7e7874d19824d347359568a91b0274a46556d8cce20346608c411cd6))) (q (q (ReplayFast.packedGroup 6 0x1e745e98b9316960b741a994d708c2316cac88e2b15e2372c77690fd25712c4633f867701e22c42ac8d3e70e2e348456988bd20c50a9646082a50c7920a64278828a9af0b2c90f94d715a534be155807d2b2234bc56949b18a261e74057823712de40dc52d89f706ce25242a089b10c0616baad0c7171b8213baacfc65b0d195676233825306e20eaa224c84508923d82acdd28718ad56661298eacab23205412483732b2608040c188c70e1e1984ac850a791ae193488b821104262ea448588790836104c4ba819f214d565e399948b0e1a16ec44d9176ab2b176c4b755939d06550eaa180169b0b08c46c253bb803e4eea697c6691a5d564637581031d8d550e4419524aa2f196c03d872b1a3249f4a8b94872651535e12382c90609514e12986690e1e0334a6753918b862ba2152c74d05494bae1bf939125d600529f3c5c31d06451416152f786e24bdc03e4da386fa511231fc6ff29d50a9600782a5055718fcaa142a59b460a94155923a9053119c1a988289b470dc491c882900fa48cc0c4927d1a4210d416980410086368a414c2cb04a60c1231ec8c10c79207e1b89239105118f649c8cbd0516207c78a863c9fa70ddc32d8fd32b1a4a9444088832a32063c742948aa54b33dc9f38ad29fa712bc25695190b8222047e988309e2b003c2ca477383220dfc9c88773086e1ddc168801499ef0df478a463d8c7a0a2c40f8cb528a6250c1458c13195630b411e8cc9196a207c62d82db2362563c9528c811992239c3ce8bd317262d2c648864729ae239c3ce8cf715fe36acabf4cf793fa457c57a8a35073a14341b38cf6ab1b0dfc9c85453982632ac4a18c81185a3324473879d17a62e4c5a58c5b05b646c49528c910eb21d6c323945329af1c8c79a8cdd29ad514eac7823d11ce1e74abf89fd1cee457c51a839d2af614341b380f128a555fe4738af121e2506e24980a28c7b0a2c007881f0b2a18f2865c8770a9a1f5231ec28b195632d440f89430c792cae5d48265078118f66408cc911ce1e746098bd317262d2c3768c5b2b1e18f45958c4525a644a4968884315fe2bf43928e7700d225cc53192a51922432c2d7860110ee1f52952c7612835432e3ce864714ca0dac1b4894f0a1a152c4da509b895e12b4a8c4b2b8c8255fcac2909b0ec64a9231ec63d199232043a6958f11ce2f4c5c98b4b21363114248844121961c9439189712b222bfc57e8e772af65634a0d8b2aab2312443a688e717a62e4c6f4890f10f2337c3ad941b1921563e5718cdd2aed56366fa8a1115c625dc4b889e919be075420b92d50829432e62284410e9a239c3ce8bd317262d2c37695632abe2bc4575860b10f2372c79a941b19221d6c3238cdf13ee29741b583690b5e252c7fa850d1369426e91c958506e25634690927d21362b4c2e082d3228a10d40c790caab1b48cc1658cfb243e10d4569870324794e263999388a8f70b24a3d544b8b86512aac5cd6100f956261b58ff4a8e302a405584d0884b384c93e842522ee5454a38463d8c7a55fa866c0152199560e2fd87d4a85b560c7ba942cab0f3eac4825585a4720dc4ac1c431085e0624abc557f909a003caa15577908a114c7b0541b8d9625f4099941b118255daabec3db06de15642aa93c3172a543aabbc66128c21aec2ac855502625494abb557b84d221e45d45579859601f2aa1c84d0b7652a639685f4a8bf00f401d87d8a4471ce49c351b78b7617d2057c459015d165632d86d70b293a062808e810161393e1798e4e81470e7c05150f78e4a06b447d4f358a2a210c3d94efd83be06c41064147822a051a74ac1310aaa01125c0d3c30785139e6628c4325c23162145c28b19951096080917685170a2c8cb84e7084a32f442886fd0f9632d46618c4510da2e04407824b04aa31bc56993190e7219a42dd90f928be01f462d81bf036a3af48bb870f15fe32043a6876112ce53dc6484b81982624ec6228cc310a2316c9338ebd09222e04582956518592e0617f885104a23eac2dd93189417027c3b38efc884b0a2c21288511979139e49c828b8516332a239c7250e4625ba145d197197a11cc145836f07ba2d92145c473101e31bc65a828b198621b42738c45199251f48cb8c2d1d2a2e04648854714162bfc57e89671cee36dc5088d330fb61e94132957909160f1c08a8f70941711cc4078c6f196a465c1458cc909ce3114661886d197a30b474a8b811922151c1438bd317262d2ca3e890f1d7a473491784991fd225d40478a0b13e643dc223836310da3d848528af1068627f44b38e7705c6353c1cd8f35027a0f6287bc837108220fc3e58971049609540cc90f726313a561e583e318b63af40378afc970319846168cbd09ce3114664828b232e46dc57e8db71d56538c41b87170dfa3a5491185bb2a865464a3c9101172a2e028dbc66108e632f465a828b198621b42738c4528fa465c4878ebd121a122c62d874d172a52a48db8b7128565332a54c5c3295249f4ab8c715036e3f72239c4e7188a33241458cc31826021c6169571160a259423983cb07b6316c2208f1688e755c458289650516139c6228087185a0dbc6098cbd1986465ca9686fd0f960964128931915a616ec334807d01fa061c1d680dd087211cc0918c5b17ee0d0424883d3099555c665e828b09ce31140438c2d06de32d4661886d28fa) (ReplayFast.packedGroup 6 0x2a0455a8acd1bb238444578309067e25bc865897aa22f0f3c0778d8f1bf238dc0a0872889d730b43308761244624ec6228c5b087613aa7ccc9f30e5e32d409d8cc308ea0a2c40d82871032003c7cc8905127610e49aa84eb18b5429e87f941ca1370b2c90f506f822a059281ec19101353e1e4f9893b1f0d2d561328b549ff323bc7fc4f87997a11d44f9828b0276206c40c8cb5198630b462d8f87207913ae436879d185a2e4c5a58c4511de12441b18ebd15fe2bf473b8a351422384470f84eb09b2104c0638219061e2f327c3c04f0dca41bc7c38ceca0df1cbc436879d001e3e642ca93551902311447783631d7a2bfc73b8a351c3e191c29d954d192140f662d813b198632d4436828b1032206c02789f30e5e1b9481e883719da21648378c451d7a2df657f8b011b9639dc5688b7ca0df081c0c494e5038a1d8c3b380f72a320b4421a88db06fa1c4c2e18098a07b499c4f94f87840e06fc1f481669bff04148ec4b7d915a18943ce886d1d0237fa589cced12092a66477849108760d8cab4447593e60a2c09d881b207a2c4c84d8cbd07de11d485383ef04922df4333866915312df67c38b7c9fa719847254b13997a316c65a813b198621b43ce89f30516206440d872f1fa601e45899587188a20dc75e8aff1b961ed4118906ea07b0a2c09d8819103627cc65e903d1fa5429e1d588db08ea0eac1d983731f0f11d4482885719da21647c380fd2a3a170c54c4f8783123e1c97b509b87de11d439a87390e76094ca70506f88fa3ab2589c72f00f2561c23e807706e20624a1692f729ca0c9c16987630ece2c4a7e9c72f19da003c7e98904a07b1b941fa8103040e3e327e9c72f1f5624047ccc63b236d3da657493889b470b4c6d14f49a6661cca4f9c13b0516523a058c65b13e6041caba80b10e652a561c687b68e5301a454a87289c97199c33493749bef0b4c1174d61998a3174a9a8c4697b33d24a354ab398fe0b946414a7f991e0b9464949f38dbe4932058d3330161276e81b9415129104ee09d8cca8ee70df46fb463d86fa10d2277c327086110963868e4b0e210c2e6fa8df9207a299217dc01b02190af65db851304650aae92e8ada827724e409d42a587c604fc5ca94cc827704ec65e413f86f22f6209dc63d102a31bc1528cc911ce32d41458cab0f3a2f4c5a582bd0cda1bb41558ab31922151c09d8c4509de2bfc57e8dcb13fa259c73b8db714223a0487e8e191a6609944358449084a38bc3548c2d29c6235c08a90d11ed206841e58a7f13b504ee31e881518de32d414582bd156632442a3872b0cb64a4415582a519561dcc17d813b15fe259c354811506ee426c935413b985a151c3958cc911ce1e747778bd317260a1c451890d122221e4acf86db12862fdc62d82db079e1254262808f14e227cc6b08a2914a22a04a768e2f0d5204fc09d88d7061621148d24d61999236dc7d988370f0e3f4a697cc192252306a212c72b0cb61a348bb81091cc21e1c2124ab38e56547c8c7872b0cb62aca40fc0ad014e2eec2a385808ee702c48c78f991cc10bee41487332b0a4bdc03e842b1ac2207c05842bd854a0a2c31e88150dda2d2c5c98bd3196a32ac6378cc919021e744738eef057a30b417d8a8115fa2434488886b0ee613bc62247738916320463794f719221dcc46092a485f7144c3ce8df51b6e352479a85db015e08dc4b7897314b640dc2d78a6506ce253c2a089b6857b332464082fb188a0af457e84ee857b32043ce8c45102a31bc2898df51b6e1ecc41b84ef15fe259ca7b8c910ec20af469744efa25213ba17dccc911ce205463782fb15022bf4486891110d6122cac2884d254a53dc3b98c9085f720a440a8c6f11ce1e7477785131bea36dc6a48f350f660bac41b82fb15fe259ca7b8c910ec24f9a17dc8e717a62e4c5a5890d122221ac43c848b01464a9417d8c5aa0c743f4469806c93630e3433d42ab909a003c15542a5997a3324473874d0c7a0a9432d89b1185a41bc622836320c61ccca45927d0e1a05a42dd85c100fa060c0c3951915a6220c1a782cf285e564c245883727f5418e145874d20c541be3a69389109e3f4a4d8c2a50cb61d3431e8815051626c4399927d0e1a53f42dd958a936318f43a682a513620a2c831c84f2a2d26c64149388854b3324473828b195632d43ce863d102a31bc6408513054a418c61689b10bb62114ab349b196962e4c5e98c4506c6239c3ce89b115e2372c7768a3521fa3524326864b046e253c4b9872501e23b9a4d8cc4506c6111c289879d2ac61c8c4d887b7154e2ac44fb8a030ce20e6a4d8cbd3015e2d2c4b789e11bda0d8c22385130f3a2e4c37689b1046e29cc81b8a351426435c0ea906f02f9418e460863d054a1d348318d2fa776003c9198d2ea0c70a9466482dd0702311431e881518de0a2c6558c810a26239c65a879d17a62e4c5a5874d050e1bb415e8af115d6372c7768e771af643f46a490630cee28d439283692641418e47391170c9608441098ba91216182c9b881d5214d0af616e8381188a20546378c810a26239c5e98b4b050e568493e894318b6514c943839f15a6210c4bb820f20c627244358241057a3af2152cc8119921d3415288c125724f9aa6bcba9062a243a9f3d3e72466348456982d3117a20ba95cd3e7185a18f440a8c6f051632ac28988e7196a)) (q (ReplayFast.packedGroup 6 0x3aa641b8b6089cf10a449584291d52205c7e18cf125e6139c719c83905ca32146398e3318bd139e7e192f319e23f042148ea907ee205c3ce8c8f198e31fca318c6d18b2513c28992810882124499686e722ba0da478c886b09ce20dca44882f286a0bd49d4532d86de0fdc72588dca5e72504214442580f201ec2dd872d29da1092754c42912563aa2796cf2d11ed3aa62148fc3103a15c44a68cf187e631224a6cfc10f3a39ac4a086450cd2199c85d820f16c220dc27382e5182e2d4c5cd8c8518be4edc943886f15e22bcc6e58a3515a23aa479a836b15561434678862c89cf3f043ce8c8f198e2d1c5c78bcf18fe316427392d3250e21e443b875b15e2337c6e58a35129a1eca5b0c36f2996354c5b081eb28f212ea6bec1151af9487e00a921e9c67524471952a58462037c58343f387e6310a8aec8ef16d228d48ae52818a26389c1b089f7154e29cc6a48d850cf5389e28983ad0756037c1188e26a31b088c0214fc3927a10a27b7d0831dc120ae6c7882b1ca13c565788f60905720ac33d4b2b8d9a19844be86b901221ce244ec09f00f21cb42d98424905706ac3944429885232f239dd51f29e21ce6386932d0e29163e12a8304885313ac492858f232e4a942758cc90e72236c333866915a61cec415886b1122224ca8c8931182631144758cc318b64edc25c88370f9610a411183c127fa0f22415cb2b0e77163c8cb87390cce19a4569824b0f963f740cc8837101e31bc3308c910cb632043228c45196a4a9427589070dda24c42a38cc919862f4c5c98b4b18b63c9c9438ad115e23bb44b3806d1c5e1a9c0ec92810ebe2a5c54e8971098a21c45da47398e72163c8cb84eb0e7622444499519105649f4387870d031a060c2dd8ad300fa093c829482b89d64a942c7919719921cec44888932a322274640886b188a316c22088eb198632d45e98b9316961c5c47d8af115e62bac4fe8e7715a22ed478a8c910c8e20ac6098e6b276e464c616883f079a0d8c82e839713ee25cc07487a3129d3c563c8813312f92276a45889c8e7713acacf858f232e2caca438cc9196a1cec4154b2ba54a13ac8c688209057320464886470e2e311462d844111d623ec57889671dda2e4c5a5880f18de3dbc2a385050d4e1a8472381d9105639ac616482b8172191c22088eb11f62bc47768aeb06c638dc4fb87a51ff91cee2758fc324662154a23953f2a31163e2c78739926213aa2f0c3692b11163e65e95a1254a206c2758891112620ac2c788db0cce19843348ad30e7250ac2f047398e721bfc42c8fc68b1f20acad084eb11262244a8c92a510363c5441595a109d6224c4489519196a32ac3ce92a5103620645958c910b1e224c448873b2a31163e39c8859001e163a78acfbb29e649f4a9e870e8e7749f438792f303ca4fe4935458f8e6a320439d8717185a224c448951910d623741bd93f90222170c58487150a76163c2c892c126721f540af8ab517ee363c71b4b2ba54a206409994749057568427588931122546462d8cb519561e749528819103631146618cc911d620e49438af109723c546408b2b0cc220ac82f836318592cae27588931122546425c8cb519561e746e58e811cee21ac622944b07ba0dbc595544b990233244758cb519561e74616836311ba417ca2593f8ab43568465e49f381e227caad0d2a5103213ac8c6d18d24cd347e37f8d1f16e9567e6759267a802499c48f505fa0be3242accc33910e23a62430c861049e1f2aacbc2590f95564e6218bff1cae30caac8c61b0b8d562e6b889050f960bfc23f558584ae533aabac647191155c625b891e9f873f0c7a3554d813e00742de81930e2954d687c870f285f0bfc0da807ca8572464415c66107ba50bc72545e1912220ac67688250e22060c48c85e09057224c448890512323c4c93592bd008220aca15551782664af2a79c73912065662a72cfdd104a1cc4a72518d91221704a239233231953c63c8897c9f3722447cd54eda4664c3438654e583061c42a70c2070f3553463d18518a917196ca45885520a653361798cfaa917170c93e95712775521e32d959704aa414aa35c3ef16c9514e1288096a88f170457454358b822dd2a17d557024e0dbc935542d9a0e0bd4242541d83c607ac0b25415a86a4fee47b88fb258620e42208c58a163005400b90b11535347e2dd8d1e9e2b196c395870d104a3c529f3c35109bd463631a809f0c4650ec212858f23191a3ea43868ea71301e42f98424a6e312d4ac68096a673077c0d894f2a66723aca78517786de4ce2709ce1322ee079ca4352f7a8f24ae64178b190f953da62e08f68a54b24bc2755267896e5462911cbc7103e2eca90fc01700322a6a7e1c77503d6079c38a94751f8548562598cf7013146dea429214a22f53447ccc65b0e1e521c34a4f878b86511a584c667161133f6092804086132ae4568887117520c244574b7d8596426c67d8ac493e703a43e944eb8276332a145d51d22ed04ee09d828b195504ee09d8cbc88eb1e746a387d30f6504ee65a813b198621b423a8c2d1f0e27cc145881b050e20647cc883719da21642758cfd0dae47642ca893b21fe03fc2cc851f18b634645698b7d0e9a3af448a8c450916374267ecc9119da066441b8bf717a62e4c5a588f30dda320467e893b18b533f6077879d0c8e33f428a886d222e) (ReplayFast.packedGroup 6 0x2be449e816f125624dc6f988e50dce3f0a57cd2bf0dc62be295fd1e7257e2cfc5c38bc718aa2fc44958cb92102445c61383e11f85445e2208363222d4afe3719281927a05bc495893711c9479e49e8c7b18f22acc4958c84a2e7191c017c3d1005d1ec63d8839a851b43b41468414970b31e460f8c7f170a301249bc3e107d624da8b5cab318f1445e1e780ef21cf45cc87850db8c8e42fe894909f9ff22bf27e7c10d075a0ebca44942e9f8739ac6bbc36f0cd2199c839918d1aed043606681b3021934c636a8e7e9a3f0d8446b8d3107592be60b791348c270f445fd456d8f3a144c2b6459397fa395c60d456da3ce19da214c51315f105be2148935085205bc2b6919709cd15b67e1816f08521cac36c84e70b26463c00785f10c26540a0b7d28102de31ec2b68c271f8605bc65c8c3f0852347c6528d55901a021a68fc16f196e30fc4758fc319662f1c5c38b3f085220e47558af11b963bb4043881718d22cac289906919161ecc11f864725d201b433d872501d242fa2b6c16f19620e047e1816f196e32e463d8c3f11d632cc5e38b87167e10a49968ca510723c2464586470ada0a1c40b894118d23154840851325d24b8496992870e4a1c8c04288750eb62bc457b903112fe337c6e58eed12ca4bc450487b30cf64bec1eb456d82de32dc7e18cb308524cb46528839197230fc6068e6b12823154840844125c20d04943886b15e62bdc68f8ad112ca2aac267862521b505be214892b02de10a42b6880b165505be214856d232e139c214856d101a05bc7e194b91f8605bc214856d232e4bcc405880d1f8252b47e794df0c8e439c88b8d5516462eac6248b6b17fe30d4619886d010a0f342289095244e20dc420883f0f9655fc11889fd1a893556323880d10163edc2238087213e31cc60b8c5f0dce0fb42a383cd068201bc5148a8109a6355435351178c8e3f0446a836316462eac6248b6b17fe30d4619886d010a0f349138d33108220fc73b957ea1cf191c7e08c19186242445fe8c1b183a2c7c5b38ba7290a4ff424892e12abe151c57f8afd1e32210441f872512ce39dc51a8a1112e61a9c8c987a3082a03044a7509f888e021ca6e8c73182e439c5fd5095a12a34ca2b6c4290ada427c2c9c72b0b2a164c86c8d1903be445a84fc56d0852196c39584e7222e463c886456da50210a4a43881702de3f0c376856d1df651dc84f866125ba14ec4a0916b195a320c638945725b545ae67891b715e2372c6538e330f6631fc2898c6ca13f45ac9d6456da90e3f0c84f856d257e48ca8b5d4771982530c6538a7f05ca2acc636944f25b515b62149487102e427c21285390ad9427e93e8429102e05bc7e186ed27523d144a093ad1be73f046788df31c6631e46338caf1912191c2a38fc59d7202143ad916a9be733c47e08c8f198e2d1c5e78c7f28c632a46368c5918561e74289849106c63fe45b48df328422bf442285d90e4a427c7e253c58d824f1402054879f8605bc97989379f9e52e46789487126e32ba9fec86d2ab53f3ea368cc68adb15b438b8fc328ee3bec7e7816f08521bb4a4588171656250463e882b19e230a41b193fc90572d3c5eb8cc5195a31c4649945710554ff667892c727fa55d2a45ccc128da52dc678948785ca51d60438c24a8af33144368ccca89732a44368caea7fb1e747199463258d2c2604f95408adb10a458488171f8648cc5958731257e15b49d488dca75b2d3c5eb8cc5195a320c6388ccd192621b44154df39f8233c4a4c8af115d6372c6c3927f06c628d4a318df31eed4ea61bc837b21754afe46d86690cce42ec13982c92a8949fe95f8c24976317cc4344b09885223847e1816f085248cc3968941176219a433386ff161242ec1808fc6976323741bc837b2176109c2e1873916ea0f1c1968bb096131c5c46d86690cce347c85d886b059208bc13294b919e252645788aeb1cee361c5d4955b195d15b6584954d0ad905be5e4816e9edf003c273c65b0e561b64346416fa50210a40b784e7101a202c7e183e106de420c7b7927f04b24904098908306de0f8433089410d9a526c9d493ad075905be9fe8cbf27fa10a4273880d1016465c7e1816ea867183c2f1864282df05bc660542b822a49020b7cc6b1f9e32eca6183e102de31049708a899282315a0b7d4c306de20dc420883f0f9631045a18b8b1796303c63e8c8d04a2515c2a38085248204543538a851512259c55c8aff232634cc48788d50f4605bc7f453fd8852139c7e1932ca6730dcc93f52b987f21b9c0818207283d1bf63e586fd04b2094498c85c1257252547628098a573228495c532d901a465c1f0836f1cd654b433486670f96532c12880411aa53dbe1f08f6ea2bb542c5ae4ea98a2631ca273cf090852139c6418c93125632b47e18cc517ae2d3c21486ed199a21b44158c71102e3aa465f482b8c8e144c75d92cb156a20f441d882a9d533f0c6628ccd10da10a460a894118ba35845808ad11d52395a273c4e7250245746535281925610a28aec4e71f8650cc66044e78852139c63c892b1912191c61e88eb1f8632a42148caf22ba205c63385471d7202143ad894122d721b461e88eb17862e0c59d8c5329fe11049708ebd2abe3c64420883f15fe2bf43928e77142225bc3ed916b082545767e18ca9195e21b461e88eb0852302c4a08c53276e)))) (q (q (q (ReplayFast.packedGroup 6 0x51a4a9a824b2979181e10c80a318b631146488c810c8e32d449c8cc3124a332c7fc886d0adf2bf475e421981460864664856f18b517f693388932a3115be0518cb5197a1e943d1879d188a23ac6488c810c8e2e4c5e98b4b0dda15bc66181d901e21c94716839e83b31e943d1879d11d6191c3038841067e466c5788af315d6259c5688d7b0fa21a9c35085fd03b221b497045fd8c1617f445941d983b21d7c54b8a9d1bba1314871848d294d1f463e88bb48c0f23ac21d8363138e1c8c28c860713f212444ec49c791d610ec1b186471c562bc45758eed12ce35ec689894f135a279486b90e302fa0754352460791d610ec1b186470a3225644b789f913fa26bc4f089491af6131c57890d721c642b4303949a8adf028c6558c4511d632446408647196a2e4c5e98b4b109624bc665909315323bb44fe856f138e03c43928678938f10ec1b185190e46557c68992d110f21d6c284456f9096028c622816f125e332c54c89fd19022f4c5a58b9321062fdc741836307020b7480e93bb182615bc16f87dd8dca19047ca451992de25cc4a489c701d20e5c1cd83cd048508660518c5b014632046228cc911d60d8c648864714ca2a044fa8ab911b2285c4fb8aeb146a10ec65a8b9317a62d2c37688f91b820e7c41b85df293a339c8cc8cbd12e225644b78973132e26bc4f08a4315321464a4d854d0c16181c3ee90e327fa086486b451986c6191c5328a811c5e1462a4dc43b11d623e46e085df06c6526c0ea9195891e529a28cc3630c8e299454088d9142e27dc5398e6f20c2152c8718519294e19ec2479194a93b028c622843b11d63204648864706c627dc57588f9106e28d4a4e8ccb0922521c65e549d925e330aa4dc75f152e2a744b884c5091a43b2a48c83d047e351aa45ccc91ffa32aa8b3c64922cd42d68cd90b4a2c721448b14fef91da3fba6bbc6611aed4f7e25b93dea71719249c551f986ce47e2a10c8a328414c2e1bd930aa48f11a492349b591ce26d28b3c02722cd2b1e4768ac6a837239ca0d4ddba1a6376aa43c8ef2ad135ce0568d72a16b23ac85a52eb83224baaa41c6572a194ede47593b692a71d644a94443920e110a849c54d21253f0e4778fc28a6f0dc429b5439813a50e2a3ec6592939507e32c94a4a2f700648bd53df912e4f7a9d3c1c1274d45a68b4941e80030e04000426b8f4a09aa858c019216151463b394e4a85f199ca415413803e504a9c6c3df27194f6e9ed8160a71723a49c5532b89624caa768c3631da147e632691f897b3236c5ec4dff8db637fa90ac893242950863e794aaa7fb0d8ca9553ad8d8654c2213c42724f94ea64759450a6d70dcc9b553738ee24dca97ac65925e9468e36791a2a48f0dbc9234fd585063f529cdc37327354c3e050930e8847108caa8516f920e51f27dfc1df22dd1ace3598fbe968313d45a0406b860601aa97dc97112de337c1358948a5570fec95552f3815202ac26952bf90a21f1a135c87104d61f5a91bc871241a1f5a88fc86f19bd445e249887912293a0e4258e82a08302ec86b4ffd90a21f14595cb2b0f8d028e49a80a29f87124475e9041294d3df63338d3e9d2b24047be8faa9c971b4435d8e950d71028e051816f0d9a239433086bb076f0edc46e4b5984ae3ab2592c65316b1258e128923681472504051412192c63a8a051c16f0242028c65b8c5d1906311c0b78c2f06c610ec49e913517f2385c4fc8d871256358466642df9ffa445a051c16f014604861f0836f226a35dc4728fcf1649028e16f816f127a24ac7e09135223e04845f18b23175630fc61b8b6b1866312460c8c43079e11445518af115fe43c48979199245e124c39180a2954703bc77689fd1b8a40541ce49b588a20e5c8d289f913fa20fc4208d292afd0486495816f226a24f44da8c1b18be021c1f58e4b11ca1e440908c56936b5214495816f05be44d488f893d257e446c7e18c271856307c58f8b67174e30c45f0886d0c8e3af4970955f15fe20dc41f88410e2e1c9477687c50f8e25bc93e8501154619ec107822501c62524419854b0f46169c4da4fc3a23644d41b192db010e0fac72588e511ba1e441bc927d15b63f0c55052db86c632147e18bfaa26b1b9c89a52bfa90a31f461483631982021ca6183eb1d7a239457f86e713fa385c5f952818dce39fa88fcc7518722ccc5dd8b7b189e308464a908317d5445e42587c50f8e52ec88f50838922445a7fec84b0f8a1f1ca5d825504964c627e2c5470c8e27f44b38a35073653dc35387a30f4a03a40ec8ffc9f8703bc1e78f6b13323b426f9c2511a7d2caea5d8937aa962c6441942df85be24dc4a0892b0cc24b7429d8cad196e311c49e8af998ba333466294572a46387a49bc94105be320c6498647196e32b43ce8c4702de1bb44958ccd127a358457e882b1ff21b8c4d48c2e85bf250449e893705be2cac16f86610d9a1aec96e855515f231ec62a892b19724204841813117e22a7c5e38b87167e445c7dd8c2695f30b7c366928085bf250449e91e705be32946548c3d191223ac3238af90dc6319c2a3892b1f8a32ba57cd28119490b7e49e82df126f30fc4958cf085bf479c49e88eb15f224dc6598c55191631a441c84410c8e144c97492870e4a1c8c5788aeb1b96361c6bd90690f6623544958cb9010a42048e692d308261d6c16f9030926f) (ReplayFast.packedGroup 6 0x32e465b92d125a61c5c41b893d19623e1ca5185bb22c2095c5b0445d81461d943b1874d129a3afc22e893d2ac22bfc57e89671b6e0f8471986fd1f2a53dc7348c8c8dfb0f8471988d318ea31fc75c8c6088bb3afc05187650ec61d3449e956115fe2bf44b38e771b6e0f84719845d1f2a53dc6278c93250e20dc37e8c8c9f2b31c46259287106e31ac37ec6fd2976528a22ecc7518fe11746304f25901a388a75fc0a30eca24f41f08cc11cd34cb473591351aed38ce3718aee8a33146462a8e33126a32da719cca501461d9465c874d25a620e45c6c93d196514662f0893501461d9428c8c95191224f453f494d91d623bc6664519971a028c3b287630ece1d3449e8519129934be45a883b0c591466ab08aff12ce146268fd52f18a514661f0917b0a320cac89e8d52929b028c3b28ccd195e331c71985710dc637ac4a68cc0971b24d40518765190a24f48b545e181461d943b187670e9a2c7c5d38c27183e306c8758c31060e23bc24885e111aa1e9449a893d185e30ac848844125a24b4c48988410e461c9457e896f142227848c345e181461d9461887670ec643ac1838c21184e1d345c68c1f0c8e2e9c58f8d2f15fe259ca7b8c1d252a17845f04b8d81461d946188c27184a2e3449a8c2e8bc323bc4b38a350d4237642f04b8d85ca24f46154607a032237228cc36f2202525446e44259dda19e216fca811b1e36dc5328e691a3d04ee1328ba080ab01543a6803f1902324465a8c450c8e1d9c3b187652a32332c477813b1286330c4368087121a453457f8115150504ee01f80550eca332c09d8c4506c632046488647196a1d3462d843b05be1e743d187a5195632f421288f30e5e24e4428948b1f0e3f2c3c3878b010e2a642d18eed13fa013c3038bf6884b332c62d849108760d8c5c98bd31696332496992d12252177c3928aff15fa27f46db8a1121da146216fcccb217e316a146c3e927e500fe02a874d0eca109446688d5007e30fc3ce87a30f4a250449a8c47189230dc5d58b2316d630cc49e8c4310da243457f8afd13fa36dc2288fb3073e38ac8cc85df0a3100fe4a08935007d076681f8cae807f235446687650ec61d9c3a686ed051a00fc59f8bc7254232e462a8cb7060e420496892d312221c8c3928afd1b6e2844876933312ee27a48ba403f8dda1d343b2828d11a623343b183810f3a00fc16f81d92ac2021c7928aff101a259c5c68c9329ee31c25c6d56115fa36dc1c091b7106e1f14a5d94a31976323475c8c6a83b30a344668c951736331c5a98bdb18be333463994f703b22a046db839e85bf2e34792880505be53e46468ebf18d53c96a7f8c8918ce3afe4888e83949653da5c6ccaf1982201416f403f8f3a1bb43a68765051a0e0424088d50ec61b8c49e8e832ac2021c57f8afd102e27f46db8a110f1a1e143c58b8d007e317421d8e17252a2fe201fc381088e46dc41b87c50f8e14ac79285210462095412585a3073601f401f80df030e07125c6c7a50f461e7446a88cd070232b4a7f8c5317862e0c59d8ca9171a111c05790ed0e461462741cc9518be3334657843b10164a5496d442580aa1d943a6842518f6322c61f8cb90c8e3fe457e894122523152212c0550eca1d8c3b3874d084a30e4a2c93171282312461b86ed126a30cc1838bab16462dac623916f1d0630d42a394f72726424c540896706ca0d9c6c78aff00da244424a84c519be298c4a585af0a0a26da741cc33188e11448b786e3127a310c1f9886d1016243457f913515de2f8c1e58aa2884b24d42124dc7a9ee31aa212c0550eca1d344a083630dda0a342128bbb192a2ccc5bd8c4f192623bc968849108761c8c392912915fe2bf44fe8a351b6e2844326864b0ce243b4209839b12e6084c4a74a9d98be385c5fd44258c8e0d8c1c08425088e23ac51b89f714ca28e457589f915fa53dc8db8a9d127a271c6638c5f1072385c657929517f52a76625912918e52a5e6298e1717dd0a361b18c4d176e2cbc6428c83087623bc968849125a644a42ef8afd1b6e28441464a4395fa44a250bc9ab11ed276671b8bfa8fa3005400c87d0938f427cab048d9802a006400b8aa48fa3005c56d442598ba324c86d8ccc843310ec1b18e17162a2f7a02ac0a302de32d410c80551286330c622879d195624ec6648447197a1e943d188cd097a0d8c6488c8117262f4c5a583811262332ca34886d0002109409b87d1106e3aac5788aeb13fa361c91791cd121e12647f4897f1296282407483d9072d1f4622387d1026e191c5e98b4b07c621b41b18b9311b231bc04289c715e2521c47c80af233220fc80049c78a8e294c73b8fc50fb608c413287cd05661404023857e91b349f410583e30dca013c3cd8f8d1b8e18d4093950b257a54941bc93088fa3191c38b8731246623ec7ee825515e21f347768ebe884b0e04a3483e3188a32445fb8fd30242109438b927d25221c3c039914d11425464a8a81831fb9015610c893b014608646228363192232043238cb5199223ac22389f711b228d457589f9142e32f44988ccb11f220dc02a475f86a20954955460781de3714949839a80ab2bfc622844711d60d8c5c98bd316960e0437688f929c602bc91794870e4640047f4849905d60b846ee80548433028c65a816f0702086439786070f3a32ac65e8939257e43e493e89251e26)) (q (ReplayFast.packedGroup 6 0x41e691c841f00d617a4388507386e2379421781890322393c7754f7d8872371e473891107aa3d825dcc2d11e09236603984368fa341e4866921f276623643e8917321d511764738bb8856302740508329255210dc21782b103120d720aac01f205100d601a803f807e117201ac941006a1e140aa42ab85963f744194035855605543a68035198224d4a188ad9269a2bfc4b38dc68a2f0ddc1f585171c020f0a01ac9350069371e63e8dc719610aae7be82ab07c24ce491742ab82aa1e1c49a803528621d3485d8cc1269a2bfc65f8c5715fa36dc7768f7d0ece1d8c6148bf31f6620dc83988e11db6199c35987c5285e14c4997807b04b61f3428094bb055649746e28adca0e70ddc47291971db6199c33490730f96088ca4350bb87d61e1c7d64f7d82aa1b9c7348fb70dce1d9c3b183ed0f1a059495e8edb095a4404a4a403582aa1d9c3b183771db6446c0498707006905564a081549af34fdc3e285e900f935be1ff820b0dce058250ed0df14392d86473895095b32d846454aa197e22fd41728bee905749f469094e927e61c422b5c83924b10556376893502aa17844159535154250c444c94771982530c76d86670cd242ec2b5848b15b2243c1f08afd1aee36dc89a8f7d292515ae3348ba50e161c042b54ba586ee10dc16682291f8a2e9486d456b8cce15ac33494c306ee1c440c48a9f123a1894319807d058e10bc21c949315e62b444568cba95430ddc376893502aa17844158093085a19a485d82d31542122ca6085c129d220d441b886b1af2239c4878d6f15fa0f846db8d771ec244d47bec43926d620726bcccb9192a31cc9668cae9adf239c4878aff15fa372c6db927f19ca347e68f8c54954319a485d8dd11ea2062438594e929362e841f082731aee14de40e9134885b0ddc049927121760644ac687150b8253020aac42d02aa48cc39683770a6e199c334870129420b1c127843500d6458229bcaa1091605543968717126a10b4a1892710a6e536c57e8db718ae32fc7158c288a6f0f8490a85369543055491987798ef23b6a0aac42d1db6055449a8d2109165284333856b11b62264a18932f15420624385841f123a18cc03e824f289a458441b8cc115b3530c4878afd1b6e315c65f8fb318512a8669089350e2252ec30785b3154201dc163824f086a45849c1949a954301f443387c50f96436411281bb0869055676d842d113254d4333856b11b634840aa81890e1618fc54f891d0c6601f429882c7049e10bc18187ca953f236ca8782e707da01ca31fc667293e35ba0aac8db1a421c447428437287e0b341128229002e3f147be90db0c1e04d40aa90d8885b10b439892331fba18fca7582cb29ce49c42e085c3105e563404c88a0885b348493e842d153e06243858fdd29d12a7e216927d1a4254d449a87110b8200d20e7c1cf099900d646d953f09164cbc2568d7916162a94010803515b62a7c56e8ad715b229a45629487161a43ac2a383cb07d60fb422890f11e324334aa78aa0aa7f37446b7c04105cd10b693e8d2125221c3c9c3927111ba10b442a8d6eaa6b24d450553f78f920c043e2482b905632da7d8c2c3031e56346e880968587027404f82c29cd310047d64a0b831e02741bb84af1f8a10dc742958d0862049c91993f71f62025c734822914162e8403c8488a5cf309c6188c2f25ce3092a98c0ef073554ae03c807710d1548e1968834aa2b2d0c5c58bcb19fd543659d8b83178633faa82c04500821b02a81c12b07da522c81054ff8976555aa79c34f04ee0ad2845ccb7211632b2698c8131a6113be2778434a9e303bc0a4411f87f2047aa76cd531c02370aa72cfcd06b53cee1f58f3aa5931c54964870e828f051c36054dd9cee537295bc377095a4adaa6ece1d1961530625684af22f552f617f8262a96f0b4ca65923d105e436c2e0832f114152ae1808262a94b198435c80910e19527619182b4a9370c0c2444d658256359229cc5f10a71522e70083c4a90f010402183c4a2b3456447d4e278f3a389a9f9c1891fb94e4e12b9448a6e33174a608cc4a65b530c48a4e678c8e399a2f0c5e118f52c2e88d809316154c5e42d8f2aa56701e495952db8f8e1f242f89383256701dc43352ab86e209446fb52a180ee09646a0453786e248e491d83ad04b2043429b42ab8bca14942f782aaa5274974562522f87c20dc48c38edb223649043338040a42b0fe48b75187901a0fdc99d516f86e248e491d83ad04b2040c03e516b8f96003c3e34a779f9a4af453b513d9d0a0b5a871c3eb1f59436e1bb83c0a17f152ca8250ad92d225bc02682390535427e4029124947f062421b469b92ca134228bc3771c91138e4368e07107a20ec1a083cd0f3a372c6b68e770f6e1a6c70f90cb2326138c28b8a3f148a25ec4a48069092a0d9c22793809c0f381c743503f867222ba3bdc4b50ef53f2e7e5837f0322473a3bdc18f1ba202743bd82c326e13f4e3748e7f902e39fa161c5c305853f2e44982d1242a170c41a4fc586ee0f0c95983c89f2b2444486848b1d7f21ac67b4e698b860b4c04b4b6194fe32222f0d16b190911764a080a30eca1d3422e8c39187e306461b8c490bc224d48b7893d188621b44868aff12ce53dc61a86fd87c238ca2f0c0a30eca146649a8c3f188e24f4678445d81461d943b1874d0bc2146449a845d18aa) (ReplayFast.packedGroup 6 0x1f7c04e81ef086e3744114889f21711f7e00b82cd086e436419787ff0ace3f5a3e8cedb11b60ac4051803f292a487c40087f316161d9cab58015253e43ac94e93c925624334010886b11ce42c4913470191f620e4a4045b3a27a10da215c323063e1fa2163c32506521fa2158c0a3007e49dc76d8281293d028e49e894113b21f441be801f007e028c158893514161fcc69b8863058e10ac2d9923920e60f8438883ab075a093444d45b38b663542215c03f01461f444ec82c714161ffc3f9837d056224d414090730e221c04215822f046232fc61494772862315c3ef8ce48e030a0447090da858f0df49198701058e10d417f8f5a94171f4401f8d770145276693887d0930b32a45fa8c11005e31b23e8c0a3293e3b6a3dcccc71cae305a2a9cdcb0f720e3451a435d990a276464a42b1a4ba17044469447293e48cc38640a3927a028a153c2cb109e20ba051c941130a19843e8837d003e028c01f82a70ffe159c1ae82b1157e02740c7889f29de10d2158c37d0446089415887ee86bb261433087d1003e00fc15387ff0ace028c1ae8abf013a227c722435d887200fc15387ff126a028c3f99477286208c465f87df11f10a9e3e8837d014600fc153835d157e02740c7889f086a08a43f4435d86fa088c11287e9056341e421742a7930a00fc33087d1003e028c54f85670dc6239400d893506ba0a9c91c846907464744396863b157e520c77a85a4854f007c54f856700360a9ca5e8abf013a433a153c37d04ea260444f83231fb241e415382b086bb1b8c00f801b126a00fc2a991730f8e1f14127835d0b0a48cc0dd879a930b49c43e847df95e2372c63e8e07194d1f46051803f130a3b6a161d2e918d5028e01f80a3265e0b0a31fc5850f350b0e7d88a3e814724d4202803f141620043f987ff0146199c3348661263e2de40108ad7144a29a45628adb15362b745478aa510d620e428992e90e4a1c8c161848b121e2bfc57e8b011b9636dc568904d1ec2395c8a7845a8587199c33480970c7d028e01f8a0b0ffe1fcc4008935014653144ca80770586426c0888e5d24fe223c3ef93bf25ba35bc3e8509b9a42426c00a806b002149fe72e886b111e43ac9e492b1253e006486688e72162489c0104e5d96f2170c5ba4a0b926a00fc90f80a3298a397486c958d1416010c42a85c30032223c5ba4e5d807e487c161c2c31cba025a7d3c0791f4d49762e0888d1a7549662b084fea45f317c8118c16930b199c3348984a43f199c3348042a1b31de47008d390fd142ee27792eaa0f30cbc44f4043808601143f550738c36185c7224fc58032005ca824f5b85021dca703d06918d535de1408516974b32146398c31182e2fec0178cae941756347d880110032005c0228a0a953f1fac3f3832d113d28fe67b888f002d282e9eb8e3c923b2164482482b87d63ea23bcc7eb25521f9a2a9c7f325b609444c2451d8c36185c3f345178fd2187c3f544898a564d5201fc92b007d10b605a92bd0a2d054e2c49480816b0fac95b40a380f61cb49c3403f806a1d8405a80a2806b00fc4a0803482970c74217409395422fe201ac93d243e054c01a86e3126a0f845058aef085a122c25694c10ec618d4049889928ee50c42448cbf19820f841b894c715fa36dca498aad08721c5c1d583ad28fe1e6c8c68d2b0296354a049c76307c20dc473580930b8219a46bb949f29d20b4c83c83ab086a0eb411187011aa6052c3cd442d806a1b8c1f088e515de24d41b883c1078641cc91c84670e5a18ec543926f075e048c0a590d90ec645eca8787790a3a16dc43194a882a7054c24580350dc612bc2568f3b126a20ac8bd87630aa612bc256917b06ee122c049842d0b8228fc334949f077253a416994ab045d20ae01a891d126a1b8c79d805102a612b4257848b101638cc1dc882b2862330402894c715fe3bb461493250c6a1694280943c90570ddc46e80932236406454f8ba5106e2154919882b1c0e4f22415c7630b8220aa703c8e721d6005c94f90cd00422c349134ba58f8e53a45739426953f4ac456b85c105a608bc3e1923c923b00d43718f3b02a612b4257848b252a0fb449a917b0ec628fc2a9d4772862154c65c8cc718be33346188c172842489a2a9d477298624742a94a3f885a1704a4f8d3b296e21ac41b8553123a32e46638c5f195e30c47038c16923b239c4878afd160236dc5688f6129021624228859318551626a978c548aa732dc6568cc518ba30bc7038c14891318d42a985891239054e51f803502a602742448a9f223604d254fc09d014250bc76d4779813a02841bb82d1012610dc0c88a9f24e20262244c3ed2202525476d41538dc63cec1bb8153126a282c8bd87630c6a563409a8fc50792062477e82851eb612243bc879a82a71b8c79d8377226a0fb449a83c10786282c1428fcd1eb6048c5d287630c6a10e476d81890e02526c3cd94cb001e054ca3b8ca7286233042ce94c30a7632fc47c94dd15e128fe01a86e3101624d485d921f00a248bc050924b0f261e2c6908a3ea45f42ec01a8935141648bcac68763002948be49a8a0b0dc63b6c09a8fc5285e3bf438087070c6a1e6a505c7671415487e01a91978dc63cea8b9d2b3293542ee94a8034947f42ec1be82cd085e10dc51f818929361f1a85dd0290a42026251fcae7147e0d7201ac93d0069))) (q (q (ReplayFast.packedGroup 6 0x372c5ed8b9b16a6331c49a8ccd20c620e43d987bb11a61e843cf823f19f219ea9f9c12b28c94fae347807ca7af096403e49e784f6279a9d9c52d0dba1a5c06f87c904620e729d6c23d107235629c8c9fd1dda0f3c6428e1701de235c1b1839d189208c40518ca3232e305c11e8caf101624d4666871b0cfa14043e44ac98a82151467042e39a8e22bc56482e305124c829c4c8db0cc646341d545918b223eda9c3cdf914ca14441ce83671292113c4b75383a212211a873c45121cd4dbe4008a68a67f4a9433d53258a3a171a98fc4cb099a0cd4a6a5303a10a548a975cde724f212a469c459f8aae14842cf52db80fa35c479544eb808a13aa93fc6490c8e321a1a6c0a1013a0d3415a8e0109bd499e56c8c94a433092413982b2a3bb25046728c5ea27b1fd43e2510b86de1b6485850cf8cba197c56250b182120f844d48b07075a1f040e18696837b04241fc86e1037a059a81ed1d717413f163248ca29e4f10048e04ea987d6470401f4e238fe6145c9b146c98d92335a66dc8db21552f76228834123ba132a115c22b11b6145c3f4888f104a443400b4a9b988a3b44616489d9fba1f2c12c82512632179c03e477ba99a4eea3b2cc851d5232ba39dcfa5190101164958044884f4edc60740458eca011465e877b112217047e28925113a24bc39d8a9b02de0154616842728692a6e65e877b1f8a3114448892519921d94050893118b6336c57b8965123e24bc661848b1536426ca238c13246644ac93f8c2c8ef724943bd8c4519920114498892f190232f43b292671c463da45ee886b02de546402a81c7185a3c9ca2890ce9e4f324465a8c5b088223ac6618bd3169632ac3ce88392b323c9c47c8d2515722bc46f087d520be0854ac44fcb837e50b23bdccbd1f961dea7cdc2590f8d1cee3b286610e75336e94388371f35109e7e28765112248642138cdb0b82027c7358f9b288e42c433487c3246644f27e2c5c111221d9469d949f298a1c549c8903c97bb1d947b48e230cc22f740998fc4a19f39ac333866928a61f1a711cf57096e433a5eec76512fa2f74365879124fa15a20e4c7f71c45066e0e4819b22154b263128aaaa53b0d8c70b527f813e39ac1b7911b293e0944839913ca2db20fc8b64d739ae62aaa93bc25122d54976118906c9f2f521460c4b85970a30da54dcf57219e12e42e08f9727122a6a915c4f90acd481651c86a6a35b03bc8ac518b9422529a8b9c85d119542d63f887e69f8b00547e24473a33611cc85a513daa2650ea867cf57111612e494e50b982fa1062858ce6b0f920944a4f4dc9a296372445788ad22a61c9a3bac36f0ee934f693c827b21364fac69e509b84f6502a3bac1270ee93f6601e803924562dea7ebc0df240926e62a189b89f4b31bc2898caa9f33350412a807c9d6351c43938971087a132a72ec0391d6134669438c3699df33bc31646a3822a1a8a675c8031cb901164978044918b231418e882e8b2b09cc1e44193896e09f41bc83c882af2e9c8e48ba2819b0f3c76840458eca011468c86d702ae03348ec415782ae1d9468c8045234e249432d872b19d649f40c9892b2a5251bc04b4193813a224c2ca81929ed3224cab84ef5809e492a709c06b267d2b4e6568e1d196d064e04e8fcb0325165603c807716ea21a42e19546841b203c9b74157808a196c39587650dae34648d389250e1a218c2ca8ef5001e027c31a86170f36168c49881b1041a055c8ec45958b2a011253bc6350c2e1e6c0ab859c8e731fd49fb45fd87f63e920efc81b031b01442cf4045925e1cac02287650e7205bc7ad892b0cb617f40c681de8bfb3d6c3b2865b0e5633ac49585fc831b49f4386870f0b76060c0c6807d1fba1a3c569477b8ef6546239cc7651eb61cac32d8ceb1a323f2c39c41df8cb63d6c395876524fa346453b818d012e3eec3b2865b1eb61cac675870d0b76190c68c8a7703be1e6c36d927d29fa384a53bc7650cb61cac53b8f691eb529de7ad872b0cb633ac53b4f69a4fa53f47cc4f4784b2414a709c65b23152c965928a6494ef3f2c53b4d2da336486c978477587be0f0a2bac1bf0965051e29d8575028d1ce60c78a768d1f093c3e344b39ae201f448282ff0f8d034e1a982b70602232a022cfd7008a034c3ba84b30e563d5c32d8ceb0e1e384c0f38fb121b112ce0228fd70eea3d5c06984270cb653f439595011a321b0c0f5868e81a7222c3ba84b31ed234b494e40459fae1dd432d95011a324eb406981e50aca158c69e80450e7251cc7a34fd78cb63d6c39587651a3233ac93e8f5703ce159c70092a29f631ef40074f5b925632f27aac52724e223741bf80429e934d6c2174e918aae166a39cc7390b8e4b2403c92c09cbb09e43f64e0789f21f9a702c27b06b535de62e8c15195a311c8d68c2e9adf01cc1e44d51879a2f7a69bc48b1ea9334642a87c696f35394954949c961703ec3494add8dc2196c926810707f23d2437083f919a2003c4724adb8dba37aa56bd18f10692afe1fb959c954b149c8144a9b911a50d2547cd3f2052096c03d853094d309ec1f592ad1e450b0e1618c8c947f147427c8778944b223c41a4a0b87f22ce2259c4b32605276691684ca8fbf24ac05147d19c0a005a383c8e71d222432051c941127a028a158c61d0c421f9a051c9350562028c01f8edb11b6199c33087070fa2) (ReplayFast.packedGroup 6 0x2aaa808ca2b15e24bc41cf90109e7f243c22e8afd0e3636dc64e8f3f192d142e4a5850b12e156261b8843499f333e46395575905e186c4194f9f911a3e7a2f4c6630cc220bc41a85e90b8955c61b883e107560eb47278435021a55be32c8e6aaad3199433180969ce3114473853eb87c6383a8f5c4ad23d542ae37083f9020e058a1ffcc850dc20ffc4724ac58d1a42ac2978fdd27d62b12aadc09f014212ea838c341155620dc8384a5f8f3a143428a802b1cee19244768e1110da387c51a945f121a086c57e8a3d02861bd4062860114bd555e10d879d0e321c74171897321520e4c3db93210712555a171d491107a0b8aaabc21b26420e1491b826caaab31b46388c6705ca31a2aa8c86d1691553e3bf8b0c85ef10c417b81b700f9553636c93ab0d2242ac07fc0ff012d348693e8d21012d521e172944f1c31054e22881529f7f00fc65c8c5f19462fec6578cc70f3a114438d920124ae2bc49c8876480e301e47d3807108612a0e49e8a831dd750c49a64a83a26a1b9c49e8377290e00fc98e8911121a3e54245886b07820f0c810811502463cdc04b88dd1e0a13f4192882d050a20dc7d682a3053e2b645ba80791f7e3bac21c943b1ec22a0c578543ba87632da7dfcf5f02ce3e9c7df8430a90f0ddc750954d263a24447ca848b290e048c1e1554d9d4244d437384e71f62196c8ec800f0be214cc88a950b1cfe49027afcf5f2569551e1b78889075a2d741268484aa8b0f844b182572a7e0dbc92089a9026a1abc7355541a5164bf2a9fc36f07c2490404e81eb050a2e82a9ac7c90f8e17c491a52078c9247fc33b806d01da038c9034dad8cce36b231ec2d30c792de61ad809d16f1083632f865d012e14b4106552f8ac654a635c876922731af489c86b8a7574c9c9d5552383c21e6aa8dc7c70f8a0964297807caa3304243a08690aa0b0ac43bc502591b6409293dc0a1111a49eaa6dc5e92622536aa80cb9111f153fe4d5867c894b129421754fd911a53be4478b0ca9d31c6c64354e7894a2c32a72d41d1c013bfe9f187ef1dfe3802a13cccb1922404c64f53c38cd2199c04b4eff83de3bfa50cc64f14314dd61b7809b0be217cca1383ef2786007c1248ecf11ba19649ba54278202197c34a53c386de026c2f885e9012e197427f856101334f0c9dc4097812e026204dc3ef1fbe11c4a1340998136026458654dda68e324aa6dc8250fcd53567b98b0ca99b1c5c919931d11ed532e10586e50bf91ff613d87fd09d9531638d8ca2a983320438d8c9ea96f221c4428b0ca9533f8436054a18ea2328248bcfe9122e337aa4ec55b1fa1175e2eb8aaaa91733243838ccaa9070bc41ac548187be40829fcc6d721650066372804f003144ce36d930a9f0719249634dbf8062292c84c4a198ea228640184a1fa136010c13d92791a7207ac1e2856327f11cce871880d24f2426c534853b10d6236c1bd837922664f8c27984f9189e4fdc3998c5116921d447c14733a46636fa145c73305150c6648683191221127650f8cdf093a21bc72b547f901e386a936c64924d93e2e6de8a551cc63e2c2bf43a790162bec29691d10b4a1e4c1d38696a7930fac607533b914e134a54bc4b9161908661c0843b072a2a5c10c951a952f2a5c63c518b922a462c48852bd86820f4c14952b190da404a94fc6630d75462e476886d193944861f083aca1d7470489f8e4ea19b402427d87eaa0e341b48389050a02345b44b84fcd822e252a5b6c04916d92c3600a9518951b214489040198c8220542d14015a57a43ac8c5892b279224d49588941253e005c00a8019127a008495e8fcd219a021c1a083cd151a239c1bb83c9161a122c4879011238d462e495894107d64cea875d4ed21d5261e478817703ee123c3a981192316261aa39c3630c9e05e408b80e10f4e25e64bc8a00a02742643a89012a707193c47687511d714cee00c8017002a521c1bb94fea6171cfc348530980ee0b2c99852938bde3c026f8c6cb1be12b8636d90aa95bf2b8456f82aca2cf0dbc99d4125825204943e88040a2731adc0f687789e1f23b48b3890c958710e49004a9f8aba39f489c8615153d291602885a4808749e42b1827b0fee145c84d930b00860de479093092a2d1d2e06f81070cf2321227ac06b038617bc27a956f00f90bb632e85270d2a01ac3e541a99f0e4a4a079cbbf008a2f6a05ecdb71b1e23a4324920111ee19dc17681a90bba25bc4ac8069132629145618f0f017a03cc1c5938314c902f600480bd0e953c3e6c786490cee1774423c513108d227632c8b991f7623744ca8f0f0a4e227466d4fb19f62139a78acd591e2951be36c91d8a41348245405465a6924af2928ce070a3a494290fc667243e0a0480454538cce19a4021827520113dde7bb80451e6d49fe38d8c9aa287450c2bf4f379e6e49fc63a544da3fe19eca23cc710a2632b279bd27f1e6d50fe62e871b189923f622088fca87b1db436686ba83ff049c0ff810302b93c764098d8a8d930fb48178da702561b241bc861d1e3a522aa1dd31d199a515c48652b59d0a4ad4218534b8dee1bd44738aad11f6174c0cf934aa85f23b464d5427aa6601f2085c6c70cb20cf46a140cb8cb21a4c08580cb003a350caaa86bc96171b8432f8b0a9d6f328c98e8eb699f333e466540b3907602ca67cc93d0ae21d946428caf1dda)) (q (ReplayFast.packedGroup 6 0x3544245835f29724c7410c8ba5170a27ec2288f3e943b28a489649fb98563e5c5fe90571849086624594b9041e34fcad38231049e20dc42995bb0e2e53345788af71dda27f44b2947104322d9c58f8c2b1846307c60e92f1240d08667388013186d054e46d936e80e31b3449580530cb21984ab488db0c8a24f449a807107d609cc8718adf045e17849738231012603bc0a98c71288e36648454153a5ce178404980ef263a3efc68f955502a60f3c1ce8a011b3e19ec8ff8513192d024e0498bfa80e31984495931d0cb21914198821917ca2fd45f08bf117f62fe45ef845110da0d04798883700e22fca10cc6450cc2196449583311aa228746628c5d185e320c6388c1501de08642268239161e27ec1ce42198cc224ac6a886450cb20cc450e8ca1190631c461780ef18ba30540248d15200a19e438c802f196e3334662886d17ae2d3c98e896f12ee2b0410c890f160221247a94219925633345eb8b9718ba122c24984951ff60862802ccc5068232dc666886d17ae2e5c6508b4f263a29cc53c8d8715a236f4a1d890f0a0622d45878757092625ec31590049a2b423c38e8d15133d086649586590cc21994331956911b619142b486bf02660864a8740718cc21994331956911b601c250ec661263a55a410786590cca198c46d95b7143a31fc6268c8518f630144369227106e01c463e4a1d8cc21964ab4820f263a56dc32280ef2bb22c9c5d78c591896314462a8c5f1802419ca1f80490cf229cc53c8a7d1dda361c6de89a715e2243c8b6920121ba2872aecc6610cb255a4107931d2b6e199433188db0c8a573438d9423193a328c604886d244e20dc64d807185a648f4417957501221714450832f00e21afaae6c0ef1c5a38aaadbcba716ce2c7c6138c1b1856308c60f8c1d18622ff4848871b06824f949038a731dda361c5788503121e45b4a0d53e59082114c85243319aa252e4a56835f06624f94a4c8af115d63bb46c38e35186230648488ebc9aa33e745f28d5117c13e767ce83d1079e30027cecc1b07a62ff210ccb0d04fa0f2c47083bb04324a0c1668f9c87e73a7c21b421984320cc65f08bfb044b021c5f14219a95a52e41af93e529322bc457589fd1b0e086469f8231044a39c41988c312b6e306210ccba525ce573410c83f2abaf30bc60a802f19594f9638d8b3716fe2efc6118ca3210630ea1afcc4d17ca306c9f28c5086630cc411782f906bd17a6ab493650bd1575644888931619574e9b385651c89574658786791b3e2772ae7c327220e48ac5124a3786c628da76bc5471dae38baae6cca518d2309c606802f17e108661b183cf0431572e64c864918f5572664b864918f1571e64a864f194557166018c071c5e303298bcc51092230ea06ec0dd012d04b662483631861010609680409f8b3f14642513987ee0eb2898cc8b0ea2326210bc217192d17ce36887ff0aba44c4310913886b3201c98b42f791d236dc51e88fb0dee10e40b4843285e317cc03582f682970ddc26f814b05e210ba0a5c37702960d62ae1c9f7154e29cc6a495c1872219eaadfc7a514ca086c3ec55bd998e310c64e8c8f0ea244a2addcf1109761e6c04f8642aa2339ac7b495692a2146e62fc91b8ab7321ac68355b790d63af2ad8c53b2b6143ce029894105fb0fdc12b81c9056e0bf487955b58daa0fe440687f306de04ac7f894812a5a4904114941d2aea3802879c25721e537ce00f8df2ab67149403e55b190d6401aad7c66b1f7556b6ab48edaab570d5c465542986e60dd404b539d82064e729f4c0f9273b0f7c1d6477181fa025a2c2c58528511dbe3b78770a6db19ac938521b87f21b9c89f52058dc624ac3668c61190a4e0c63a51dda7ae0eaa6e6c3d3068211042488dcd161d45e6ab48994a01f212c8074ff7803e13f498c47718ee22c321bfc37f012d2b1630e81ed1619184e9028a368aeb0fa49f4449d803e40221ffd21b09a5076624e8c4906c61ea48718c1707fe20dc0ec8fdd10aa33342238eab15e227f49ce80df020a184c1cb43ffa1c60e043e2852f07fe3334ad3873522f215d487c43ff8f8e08c48718c17093a31243368ff717f60ffc62f83cd00261c5c348810501f62b127fbcc49088e1f1c11890e3182e12743408c7306c60f441ca89ff1b7a389649e8941198e2c3c62f46818dba4c4a24ed0cf093a092c3e4868121c51276624865b1fee0d8c1c08c171c4a333422395a7106e12743e4823123ba2bc44fe839507960f4447286e117f5477647c8ccc893b3f740cc884b198e20dc2238c170cb63fdc867836317b62e6c5a9852d0d0231cc47283cb1282477462f8af115e62bdc1a0922713fa2b444b288b710d64074269922f0c564db40e6848d12e2127465c55a78f8a1f1c49b8ae71682186c4174e2590a24afc3e2893715ce2d0430d8e249eab0e0465783eb1eaa196c86795a72b52076466655a987023d5432d90cf2b4e328c1e588e907ce5692ad3c2d30f8a55d45a0923cab4b317c228883710963f746638ce515ee2594917848b2b473d440da8dd09eab49c446e902906fe149c04b48839eaa40a20aac5170fd64024a218154910322044418b0cab434c348865387879a08f43ce8df51bf23a1c3db81410732177428688d111ae4e1aacfd56911b956360f181e1079147ce8f988f6ab0721bcac188ac8f73228c3dc8c170bfe) (q (ReplayFast.packedGroup 6 0x2222091c0a30dc20fb4472805d0f7a20341bb8123153232ea02ec935125602c405186e107da239440e8941138e31646638cc5231e32a45e08c8f1db601725e0c12b0215017602e874d0ea22f0202ecc6d1966151c621849125a2017438b919d19390176327879d00623fbc57f836112ce39dc355805d290d271e6638cc5014632cc654879d0162191446d86590cbe196c32e8689191e3274299802119a61d4403c8fa704e630ac72489c7024e33c465d81950c7933d605880a3226a20741f6892b198e33143708c6d1966139c5858c9d1566323c2a387510c9e33d446d865d004204fc139848b1c9200c408a8ebfa28e2bfa67ac68d0e2e4b4476d8cf0956719649f8902c8b231b8447240b192821ba479d859118224f0405183ed252a0ddc09180b1185644d44958ca9047a31641e680a319ea32744748ca9047a31641e68451014632cc4798bcf171e2d1c663958f1e2a20dc7da8a9915661924900871b15e210344fe8af522be0d9c71dd0af07392a661bb83ed01463a8454c4cf598b21144022803f09ce331c00788371e29053637b86f5033a139467a40b181464f0447985911e4e323c1f686e9135202c464e864f1da6049c08a929519520ddc091892b198e1d445418aff12ce1aac65d853b1cd638ec5ae80210206053427b81950b3a47ac31a917a9c7732ec57f8e77196638ec13283bf1d7e2ea271dc01f06ee32cc57f8dcb19760b4c54c8e3b045d3b4e1bb83ed078a49041118889020e00fc7694f2786ee0fb4374812b29024904554932e8b2316444958cc68b23310c0438c2b07f21ba405189a90b223274058c0b1007d16469e088f3252a1ba46218087185626a42c88c8f07f231643a892d10e2e1c6c63f81072a8e1a5c2cc81bc8b23310c0438c2b07f2241c37480a3023e04ac1b78ff107862aa4920827d1e2253b435f859128392f060b78c9c8247006c09192409533025c1699575105e2284997910081473c9c7768a731b0e24ac66386b7191e1f3c09b8bcf171e2504373893518b2331498d8bc118fe518c6948a992436467c60893e3014632743a8871b0062125456353e39dda2bc462c8ca92aee0e7c53e896514e6361c5e78b8f168e310c9fd8491088244a4391875b12de25c44bd89bd066a07ec2674a9998fe3164578892b198e30ac6728451106e480464e80a3285e310c54c8fb4978324d466286e71282514c61593e3178232a2a29ce0b1e4e29cc263892b198e1adc6478a0b07f22b740838fb7193a50ec0b14f279256331c35b8c8f1e4e30ac50583f90dce24d490d91c1198a4c6c6548fb728a62b7408390ab1d2632741b78889022a1e54824823120261a5c21c886b0a02463c9578fbea8a73c9c6158a0b07f21b9c8e08fb7243632a449a8cc5128231b449586b7191e31fca3185131ca219ec38d80df193a059c05182072a8d50ee08a90989f7311f47dc4f2792823c9c65494318fe644d2a17c92b198e028ca3693f388021b9c7d64bc18dc22f02793cf2718fe4f049f1cc591c1630441e6823d1256331c1c0946d08a21ea41f683771e2a20dc7da8ea11db6197c04b828105a60f04aba932e9e4f3c9c289913718d93c9e35b8c8f0c8e19dc79393c1926a3312793c66d070224ac663871b193a1b9c0518f2728d94d1630c8d3a9f0b1e54749440d881a0e5277fd0f108a23e1235bc3ed02561adc46d895f2ad11ade1f686d5205a335c77f8b950d6d3bfe36a8cd70aca40b40f795031a720de41bd8efea1b3436428b82b126894ec69e084a90fd654149a2c3bf27611ade9f186b71e4148960f790d8a1bb1ffc802c55d146255a42db48ab846222aa7fdc93d06eb0dd449a88631ede0fac1ba8fcf8db223927e4c6d91c0d3efe86387ba893b382c70386dd00a61b1c400849c913f20041f5889e9c171b8479345f3880217ca1bac375080200fc2f9c6e7238116de2f98e0a86eb00fc1ba85b70cc220041f58f3d222a014c44fc8ab113e11e22dbc375007e20042db8053093b0fac13d88ab08f2127444fc2f904c116de3718ea886eb0dd41fb803f233e200449e87870dc61e44366805328a6505c04b870d008a16dc44f437587ee00fc8cf8045014624d433483750f0e1e444a08fcf0e1d3e5e37180529c0f0fac8e04cd387ee334a44fc89f1c0e4c9251fc5630fcd227e30d889f2b22027451f4e3d837e0bfc1d4847e9243248402289352861248671e89211ea73f2465f4e3da85e33026bbc0712ad2236c1f68d771aca3eda6bbc6d50cb219941f693f28d670f346738451275a2bc2038c94100e10b9e5fc8c832bae31c2138c437268a10ba038c0710ed21db458686b32ad2236c17382711c910b9e49e80710ed21db46bb893505cd35de03887690eda1acc35886650cc655a471e93c71e410b9e49586b30cb2198433286632ad21914198932f05cd2e1668f8c5c843335dc66240719256196433095690c8a01c43e7828102a608643fc87f31ea62e1499785651f3e39144358935263a51dc6078c29197e3e5c6268be5189600bc81a4f9788a2524c9138af11c4232a27a9d5690502236c9124b85aad20a0446d955b11c20f1435a81331c8a0cbc586421980e2054c6a8956905021b3449586590cc2198c322893d126a28c428b87e9263a1ad44358f21091643649ec832f20f2078c1af94b904322fd45f48bed17c22f7c38d8bdc8433) (ReplayFast.packedGroup 6 0x2534428805512564c7407e8fdd106e3b4c50b871b25fa2bc45798aeb12ce39dc5688d87066e021c24d886d03b62d245ff8c0712a335dc76d449b80422fd20edc86d03b50cde5f883ed0dce081c74481652876322a0edd227229622bc19b81db128231520edc503010e254448681db0936288c047803d2aa53b4e41b884b10a20154495894d263a03bcaa08a17993a302464c886d244e0c4a4a6c85100aa24ac07e8fdd0332212c41b8a171f8a32146518ccd0e3630c498e8ccd11ee2bdc4b28af315a2331c65c8c1717b62e6c4a08c5f129a114491383cd06822f742ff88712b9a500c2694a17942e1ef47ee883710a201546668c310db22e748678c17263a25043a08c5f0d2e11441e680df234a56940964a179f9e30c44288ccd2b521b646d641d980aa328c4288ccd263a20dc4058a1715f61b74ad481d8942f4a545fd8ccd190a1c6c50b8c5f11ee1144762d39115e1285e94a83e71cf6285c1ae4e91951e13dc8144e2395ee037c4b2916903e6134a6ffc0df022a058a5cccc231da230ea340d29510161b74296805120321a0207ec36f01f92e563a0954c96f30944117411d97323a8404b40fd81fa23748c3885510a60f84a96923512c654fc92080d72a8a025c90a84fd023a12dc9819510823b0b5400a8891106903f67ee8853023a0dc491c921507c2390ca9680fc92a7238c3cd494d95563cb48338c5e823b04748858fdc823b0dbc428805510aa3f74429884b106e0f84a969235023a11c41f880fd875a03f4aa2411d87c243a4719811d113733146668c93196e32849c18c70823b461c1f08e3311ca1b9c8748f370462258caa2924101fa04541d684392a022bc46b689670f1a226cae2811d182d226e44d8bfb1c4a31ca44dd0991916226c64749179c4a2fea44dd0a521320d04627478d993a30246518bed187631446e68c6485170a2c334d11b222a025a13fcc49190a2fec60b8c3107a203bc768421d8a2e2de2035cb95027e025a02ac851008a01ac11688551fba212c41b92330306005c13f80550cb6469c6ff9291198619a43c68b0d060e30b46648b9319962d2c5e98c45196a32446378bf71d5621b42a38af115d6259c73b8d8712a642fc3ed8d331ee2245c10e8fcc8f1b48ccad0466990aa01ac02a828b0cb62e647dd80968ccf473419b8f5880ab09fc0c18c81192220dc42588511fba0664022806b0306005c13f8cc309d62154919822d10a6191c6648ccb16962f4c6228cb500aa21b461692e118b611c4333890d15fe2bf458089671b6e2b44a7b916d233625c453688ad212618b2333c74d24fa0dbc1ed866684ff21549198fdd0cc2547c3b0827f0e1e170c0c3c187012d199e4b18771075908b64a68fc1188d08ae1259548802f08ac11685c1104a199c00b827f8cc24452112c22517c1005e00b827f0f19199e11688250b8208ac00f8855261a19841409362845b08ac00d884b008a060c42a923300d6547c3338669106a2c64842822d0f1a027c3b187112a26502ca34478d803e4d8a334c22b111a514400b4667859e2892145c65b0b86149c145422b909601140c18855246601ac88d80970cce49f4ab5888f1cd6426ca34418390aa48cc0358fdd10a2060c33481870e1e3b1446e80cf12821e3424081c4830721549198183012e199c93e85c32ad6553401f87f3058e28920c1ce2310aa48cc0358fdd10a6226c0c1946f007e1fcc11588dd0e163a4444693850a2d388e42a92331fba445432d8661007e1fcc76987110b8220949288ed9200e388c3718223002e1f24100863e9da71d9c3b187051d230054724d3651449388e00f827f1c4536b60ec8c3080d701ac7ee818910aa48cc3b38763161a36b42e1837f23d536b669094950e2534866e893c71a7533d62458f7c83870dfc46e41b78c324cba035cfdd031201ac6e8863d03861c442e0932e80d73f740c48dad06fe215469081b7012e01ac0e08669217506de690949f0b821c540db819100fa492404b437f86fa0dfa669c5211d212c2e10586e50f352aa6586888d1b652a0e3658aa88cdf1bec2e885ac8247234c46788f70cde1eca058c85f0a5e1d1c2fa40218dce24d44958941014632cc0588c6d004231fc01f8c9d198e2a0c54c8c8f024630ac62c8cc502563fc4585874d205a4a7c35f9569012215a430f8229106a32ea585c36f014632cc0588c6d004231fc01f8c9d198e2a6464794811fe20fe438d918b25a22bf46218db7095e4804a8184390ed24fa49c4902c95331d4474180309507048c61583f918b2331c0108c7f014600fc64e8649016231b4659848b0922370c62181150256323c2a387510d56292c541412398b2331c0518021007e327463f8cc50e361924058912f15e2259c1f681230916124462183770786408408a8c8f0ea252ca091ccc518b2331c0108c7f014600fc64e871b225e2bac6c38381024602c45ab8911191e1d346bb902c82473314474931b008a327202ec1bd00f9008637080b101460fb4472805d1616048c615810706de271c349865d00420944669881c8247017437081231566323a091c9411256331c34c838100ba2c2c37083ed11ca316449a84e7198a32743a8812315fa36dc7d98cbb106e33d454c880d28d9048e49a8c59198e0fb40518a832b79017649586e107da239402e87c1138e30ac4068cc7010e048c62149c7820e))))))) (q (q (q (q (q (ReplayFast.packedGroup 6 0x2f8c5ff8cf184622c3a5e0d2bd127a310c4a08c33113a30dc01f8c3b0c9230fc60c8935188e4bb47158af115d62bdc7768d8712ca38d45f18cf117fe3edc4958341079a3124269955103e63a2461c489d928214646208615113a2ace4058e1a913b146449e8c43186630fc4958c4924c62ffc6208615186a2acc61c8547113a2f048b5938318752f0628082310f8244d45f180491ad22c3a44ecab3187230d49318bff1866227460c83cd126a311c97685191882185461f893d188624ac624886d09ce1f2c61d82312aa22bfc4fe8e771a8a34ca559c6d921622f0455950b1913a146436c80cb0cb2149c85d489d8a3231044958c490db224f46218c3f06de0e9c4d490b1186a3ec461d9383113a30e29b3c1310215498e28c880d21c6498c08085270f8a0d7462052638a32310430a92630f894d8e4a08c32a68b1404065532b8cb64764273872b166914664958518a63f24dc8b5531b901a1f1a678cc3f125633c4986c935188d33c649e86e721c633c2981c053113d4beea468ce4861708dc1858510a57b4af45c8cc47045a01145c852bd926a311294fc60b061a25ea945c83d047641a27f0d5691fe245fc13b8fe0a467095426d4fdb9fb609440874cffa43e33fc78dc4951e35487e43a8493121d48567e092c311ed47c63fb92eb1b7502f66c780bd23fd47ae1b380e907310c2e46788d311ae0c2a285d0890f6a1ecc11b850aa33b3f74a8d518da3e24cca8c5c1ed277d05fe020817f01b9461e36d869124a603ea308c6430c221da4760517f8d9e40b28bdc28122bb043c46e5147a8be4bea0a6c0270299446e1e9931e85c7019c1714f3f91ce3cfa68ac0ed1a293a460878e90a19f1e74ac14eeb920e3baa0d4c04503512df60228b7ca177040446e50afaad252a27e7c10f2a992f761e68bdc9f9b50a48ae4b95821e2e52738c3cf1ce123f647588fc9efb198490f48c5864623126b2c3791ac93d66ab4952696f30dcc5bc4f5586de4e72797c6632a5d00d602280349c9755a47254ed3808a4caa6b0c37723d533561b794808cbf222c416437b99aa0402087c65d06f504061bc810e812f040404b4185830a025a0bfc17f012d062e0c58096826304c404b40f781ee025a07dc0fb012d03e607c80968323064404b40cf819e025a06dc0db012d035606a809681a3034404b437b8cbe025a087c37b012d035e06b8096816f02dc04b401d803a043a088c01d0221065600e81948037006c0ca41978036065a09ac01b026931a66068bf118d232cc5878c54918333144608c1496e34af46014927832639aa491ccc5182a3174460cb0f18e11abe5f48bed24022fe2332cc090e363012255d43f18a109c694592008327236c32c86652ad2198c13883c50786064c8c684ab09624d9ca0486af204a4e244b186d3125623049b0892329111b4e2ac86d30d7d1abeab488db04e20f141e193670d5e1994331918d2ad219644978926918334fc298936111821f2a493ca8326c234fa357ce7b1aed09c635795690cb204ac99c8d610266198c33288db17ee32046168271188a03bc0228c9f1da6316c49384ab199204fc54883d1182509c602284b116e209c2769c3cf008a327c50d8925199135865778d769a43556c25d832f0bd11dfe35f86bd0efe1df42f44b1b83e61e6a4a9c6350ab2166a260c1050e8213021aec05510a2212c41b80fd036218544a9892b06ba32dc6508c8319263334a2b875116922bfc4b394f7142e31c21aec80d226a0d7450bc6e321c50d7698e880d21c625041ae8c7f18f6481463b435d942e0d7424d8bfb17ce2fc49c18bec86bb285c79b8d210e362c6c47b8c3115e23bb41ae4d21984631442288ce5079e2a8c5784b1b8e361d44aa0924f01de42444864a179842321c64a8a1717d5288e6c3955092a706c4340c6cd21c518560d8860f8db2438a19bcf551b5906c67ee81db0e8206c48bf868083632504425885110a63f7449581db129a015441b81b1066e32dca2b8d611d364dc219bc84b10a63f7402a892b03b606c44a08851129a4c7407e8855106e183c32c8b950c2a0cda307d4df0c1e1d44364cc23010e30ea19bc01b0db21d0432c9065066e1b249be93ed037218444a946159096214c7ee80551256076c0d8894110a2253498e80fd106e1d34307d2ed036e2bf46db9500836f2434ab094b083631b643a083771db63a8432c865f012e06c40db879b0c86183c30a8d3a836f0b4c1bb81b7036a06042178781278e4d120dbcdd1036e34820d8c1bb036218f219bc6590d8e2e743de88e483b72534428805512564c7407e8fdd109620dc0ed8cb71942515ca5c8edb12824dc45658d871692243c649848b2b4655a20edc94d00aa03f4425883703b630ac611909117fa307c97e8af315a2395c4a08c1a83b725344958055109620dc0ed9295066e2c6c5118bf5142e327258dcc99142e2fc2511c0551fba0664428884b106e021c769886d252a4c745118fb308a2489c5788aeb1e623cbc5d18b1b16c630245ef8eed1b0e1c6c077867d0a06243c2ea84950e4d3b4e32286491db630ea511d2951c660f9c5f28c51142f03bcaa0433783b64a544a6885100aa24ac98e80fd10a6212c41b8c7f18f652b4602886d244e31341f394bf1c1e39ec03941db929a214402a892b263a212c41b81db18fe31ec602886d244e16a20edc84b1f6e) (ReplayFast.packedGroup 6 0x311c60c92ed235924ce466893d188614643d4889f17fe24cc3ff86e3126a26a46238c190d664d8a499c9070d0e30dc61a85130f52234c49e88470cee3bb457892152619227e4008a691bae44d41bc836f26051a1e49e8519113e1fcc5d68be30d0e30644a08c33079e211c49589351892311c89792ed15e227f4499852d27661ce4993493392662ffc4a08c331886146444f87f3126a2eb45f186871832311c423892b189244bc9c48af29337083498949339f92146244fc933175a4dec02989330a321a1c0a9c89f02a64452499c687258a2eb45ff8c19187a2f8c4a08c33079e4f1c132893313be43bc85849338d0e2ffc61e894115ee4f04499899aa783250461986871832211c62393c1225e310c4948c48a78f1a1c60c89411866146449a93c118861fe42768c40975b1a1c28c8e0b0dc20fb45d6913f1282266e60c8c3d1886266c5ff53c1988e2e4435953bba64e1a5a99ac7c72a3609641288b9496c30d045b089d713aa36f46db8d87145a2ab490f8de923f63634a694b6180921fcc5878e63046209943e38ed9106e21ac5b046878d0e4cd43448e6aa66b146426e86870db24a4e1f08b0706de0eb417f8b51233e44fc12e801f27264a4c29944dd87c22d441b78e0b0dc2271c8248fb705fe06f4749807d09ba24d4a44468787c2146499a86e1020e1a5c3438692a66b1b6499a539387c20dbc14093baa66b14641f08e0d0d0e39aa94bc3d31cc51a1e1b7810f0d0e45ec1d68b0709aa240c12693349c1b0f841b791830d1a4f0408748478a321c5c4238c370db24a5c1b783e1272638343468697021e041c9e0d17b27770f046a9939d83d604d2706d39d0a32211c61b86d9127a310c94b8935188e26a43f98c3d10721ffc61a836f1c0e2ffc4a08c330a0214cca448e43209208c45f18b0f1c1a1eea9cec847186e4a5c1b78ea0a727211c61b956f252f14644238c370db2381c5ff8941186624f462192bd0e2e306449a8c47252e1acc61c8c3d0cb2494c85d5297908e30dc4a08c4725da146436c893d183230cc62192bd0e2e2c8c5d58b6b0d6630f4929892b18924a5c90f8f1b272630ec32d8668a7271c5c390871f169221ac4398ed919be0a044b882dd1f9d4a5e28c87f3108e30dc4a08c33252e2f8c1e7893d18861c5c57f8b0113fa4ecc9c4ce5f18694a5e4238c37128230cc28c893d18864af47059135126a2ffc3f98c470d6630f293ecfbb012d498e111825a9d1b3a345584f918ffe19842db4dd786f64dba423c519108e375c7a2c7ff0dc626a26ebc9410a32211c6eb86cd126a311c38d8c3b0cc21d8435c856328523d126ebc519108e24f438b8dd7233e0fdc40086e70f0e24d402990f3188e505c38d8c3b06ea4f0c93e8f8ba85223726ebcc35187219b4a2c8c330a32211c49e8c4317fe0d046eb87f324362f8c02483d31cbe29e47c5867b01be498c58782990462099469f8f910f91498e28c893d18862ffc3f9921b17c6397c5798a2d07a601241a08b2317562dac4ee8d6d1aba2b3c828857f0c5218ac29d900710d60f841b783ad126a24ac21c8e57188e312426591579082506a7c5c519108e24f46218c3317fe1fcc90d8be31cbe2c044d183d300924af45918bab16d6140433a87c90f8a05141188837022a04645878d6d1b862b3c49a892b0916564c6238c4922ae21d48088cde9cbf0f4c0248dbd1f1640545874dd797fe30e43369459186624f462192bd16462eac5b58c3d0a2624d44958c4718921c9439192c3010a33fc6928ad125161eccac9897112de21d466f91090eb63c6c08d8e5f1605351614c857f04ca14ec3f74cff95e62c04abb8cfe9a23045c0718c3f8cf64a5c0a248478a32211c3f98c3d0ff2310c400894117fe30644cdd2bd18661acc98648478a32211c61c86cd126a3cbc623871b187625f428c813102660a043f493bf1881211e9b18d110dce30fc95e930d17c630641e78053186a191c28c8b2317562dac38d87250e4630ec0228c491efa266c57890f11f663514a0d89771a5202145608a73108e37126a2c04518923ecc41b82dd18824eec334499b983214644fe899b115639c2688cc3f186a24d4623871b0e4630ec0228c49128244d449a8c33188e191c60c92bd16462eac5b58be3079e23941f5893d1336310c57890f1010a4664a0d4c3fa6c614643718935188e1c6c61d80451892227461c872318324af45918bab16d644d45f183cf1e7624f4621899b15e22bfc878919928362f063ac8dd69337306477689fd1b8a39c428082310f924b1244ec55d2881146644e8c37007e30ec6a285191782202c37189a9128230cc28c8bc11256312461f90b110da4af49318be3113a00fc61d8c3716462eac60c80ef079e344461c8e7b126a311c1f592ed1c562ffc383845d22b22bc457b8341244e124c46a8e7712ca36349f2883f13361f52688ce371a225542931cbc1252a1462858c93d18852f0644e803f187630dc5e08d458e364c325e0c89d007e30ec61b8bc11a8a42c421c9201261942c65e0836f07c224f46218941186630d444e8c37007e30ec3248519187e390c1d693930462094406f8bff248257445f1892b025631249c18c389a8b35146b4c92b189135165758d8715e235b41b783e1257a24f46218941186630d444e803f1876146461f886d2aa2243c61c848b0d9a370c66a90e324de)) (q (ReplayFast.packedGroup 6 0x1aec5e285270f0a1a4406788dc978b196436393ef0d752e7632c90410d262e745e2950aa083149c098475d85da09643ae8693075a149ca1442ed875e0bb41d94ff381ea001c8204f5b8e9e1d4c4bf4f53aaa239e47084e899006379a6fecd010fbd34e616392e5119525f61b79120915321ac4548ff30fdd0bb6176942892bb50a4216c5270f950ede03d885f2531086638d8ef68217228c22884bd070223cc7a98c7d1936303c5e58b8b24fe48041e68bdd06822bcc5758af715a2361c4b28cbd1f4607347ad94211982395c45a921f0e0e1d4428194f9107e32344bd837714d618b42b88d7711b9033632c811f0d9a55bc06687850e7a1d046a1937d01ca477c34940cdaade047c366918320ca0334279853300f23e3ca85810b1c0e460c06684f320ca047cab7853300f23e3ca85810b0cb250f49da893512561b344be931d019e2d348c78941043209861518c30843324d410c8c2f1e2e08740088c28843325046a88659287a419406f8941126a3f541e4848b095a34e41938219043a20c461c8ed0819b047cab790652306463c49a89410cb21b3449592dd0d7a10b43b4876d00f201dc0df8b0d10d214cc00f8261019a0edc472466585ca1acc60642a3999a317c6578cc70d66305a066c0df00a623841518801256e09dc15692e70126087456f8333064620c4a3b8665199a033462f466586c62e1421d8491079e0e5c6fe84ca854743fc06f8d51103a441caae888f20f210cc65f947705460872216cbc51f1e3d62151ced11e2e30c208fc6cd05460fe408f842d0cb2493487281070f2a1e1439e916923c24df2216c2a30d9a24d44a0892b085a39a490d92b91f6e257433283f90256370c7f8955b29c9199690d803f0d9a39a408f893507f2008449583710256370c2578ff11d1256d4920848b003608a40f99589087232fc66094c3298e11745828665095625941a084ce99f34c746668caf19721d94651879d0e36495a216c2a3023e0fe435b881d1aca3f82151c9351aee4e2421682a292bb1b344959363263910b6366914122fe1da421642a3a69624ac89a8941271220046bb821d054632b465b8af90a762daa151c21d269624ac89a89412712200497384010d9a35dc8a0812b16d645fc4ae80910e9a1da41518465161a0f1c9f8848b1a720c9c9578835236e4b145788afd265a33e29c4d13526961adc40e534ba69644d29b1c761294a1cac01f534b8d9a39a47db8d7711c204ac4aec95d0d75447e438911e9f430cbc7d0530d90724a1a981c8dd16ba409406893a5247d3686a2187c8946f1e742898da1146d4b561e99022a58b36dcacd52c38e363702903c71b240d4a9e5f680ef18ed3c5e61584051e2e4a9c6164f17985a2bdc4b284051856241c9738bfd0d6e25049768c1b1aa23c5a953cc2510724a9c10e49fba8da087448394b928ea20e44fd92a7928246da7cecdcb1dda1ecc33d80e3221127ee10e946d010e30845fe8ba716ce23bc5758af71b0e35ec4b291cd1282485497689fb09220d0478d88730996133c4bd8cdf1f3a066c4dd89e3082a105c0fd806325a949864008de6a42b021c60d518da31a3a8a8f2c3771db60044087923d05a641cc9978b0d284a3c828e1ce571d373a6c5a446a58c9e1d4c08c86a4817b1c6c05e47dd809e486432086e50fba169427980f92ae6058a8d6c0d701a2058a8abc76925e945063b692a6862f1f6418b87d4839f12540e7503b87be40ea80ad26111f53ed636383ed07c2032a7b6c0fb02c536ae3be954e9ad31c847b64c43877e1fba620c7690eda2c3261ed201193530ee7228a3f02621fb414190ae98733ed449e8cbc824b158c2b28124986f158c080450f8eb6143a61ac4a709522c325c0c36f170130ce61981e5003530ce8e181e50329306663e92fd19352ffe36185650d712f8e4b780b3047e1eea2f7c5ef0a652eb66d5887723c92e4695683c089d71fdc2754b6b8d9e335a5b0c8771b052c8e3ab849512211ebe3ce8df51b6e29946f0838911f11a1e22892008a331ebc8a0421d8d0e24d4623884717222c8c49e92c311ee2bc44fe8519043a44dc5f187ff186e1b8c4a08f3b135230cc60c92c51ce12c8e49a8d69120e2e44623821d252a2f8c28c87ff0d0e30dc42386e31c6626a44a083cb18324bb4a4c8c3301de2bc48ac8eed13fa235c33e8933a02a39c210ec93d1886211c28c8c351256087435b8be30d9a381c5ff89330fe6250449a89a91866311c72f8af3293124ce61a893d188630f43438c370a264af4499884724ae4c3210ed2bd0d0e30dc61a9459127a310c4238519128224d46198c471dee30f43f9913517c6014c59183eb04f608746f34b239256312461c868728b230dc61a88470a3224f46218ef7187a1fcc9278f1b010a2c8c5d58b6b17fe397c1e98a7915e62d84036915711ed24ce6b488d5119a1a1c4238519126630f43f98bad226a46b461d8c41187224d436689411e5e311c70389a91aa24bb469f8c19046210328d6cbad126630f428c87f32359310628c8933187a1fcc5d68c350d0e30dc89a8be311a6233449e8c43108e2c8c5d5875118823ff4623924f121a21ac8038de70a762ffc3508e6715022a140778db7147a397c9a551ad9efa3104858c0550cd21dec3e34bad926630f494a8be30a321fcc46a88cd0d0e30dc42386e31c6624d44d489410796) (ReplayFast.packedGroup 6 0x20e40ec88f30f5221ac29c8cb91142188430f87b909ce4df4ae38c951d762ad473b8df50f5e2b3c6f08c310d362e723dccc850fbe33e229cc16b114631cc41c81d91982223410c8c950a72181e64287df298a4ba229cc86b114633040b58c171072076429c8c3106e2250408e8c5f05a60d0474c84391de514e647987a912820a8a10cc7a9114631cc0668c850fbe3f1410c8ca28a6b228c660816b18e620e40ec88f30f52463c3038c850fbe3f1467c85390a6a328caa5882d09ee1c6c446899525d22c345d28c95025250f2303c7b90c0d09864a082608f7333041698657821e3b6a303c16b19821ea48c78833169a197476d43af8a021ea463982d115ae21ac44792cb1971076647987a9198231cc4668fc1263a1f7c32d872b2522139c0668501231e32543d98657154e2c346a582d115ae21ac4478ebb197105ae0ec8cb9156624d44a0893d1d8a30c40b5931d03eb2f2401f416b927a331c5598caf126a333441c894118be305c2b88b5302d634946fa8af3159a1ee46b9416b83b232e4559893d126a25047628c3117362d4c5ed8c170ae232bc6668c5f198e05ac1b888390f3a1b8c6f08ae30f6608c428081f511f210e41d588e107f24744ab8860683eb0dc460b8cc718be0d046668839198232e45ed8b5317362bcc57b8ad112ca2e7445b87b910d621c42ea862d14d629b44bd8971038e06640fa845509a6133c1e583d309160ebc5fd8ba119ee041c07c8285007e06546b0416b868220e43ce821d045a110494393b72b322bc45798aeb10de372c5688d7b1bc22b8c3d988b7046a17543168a6b14da27844bd8971057e123c0b58416a3db0dc408e8cf71df243560f3801a9df30dc408e82d31a0e18f2762cc1718be0f346638caf199a0a8c41c845111a23be2559c1d90dc624d44a08ccd18be33044a68ab3007e321498e8ca30e36202c4d4929518622fec2288ec51c5507660ec893d126a333486a894105463f04890931ca1ab1b8c3ff8f90a14f10e423495b91d31076637187ff03b23e464d48c3083b3250462f8cc10ffe24d46668451252a07645fd913d15661f1c9c88501190a08c45788e71240228046518d9f1f22371464a5061905e20cc30d85c4a09324ac811c935263940467d38ef29f5f124475e8087160a2ff44b290229edf1c6c3a887069d373a6c45a4ef3885e359e25784ad161931ae2778b0c97971f7c98e4b9d998e395c62f4a8987ee3eb2525c119022e3382490c5010a760bba3d3c17127110b7e16f92f885df482489d42df8dba4ffc296810f04461f22161cd671cc50a7638d82df213105c665d829d02e244d214ec935197e530c0b88921053a31f417787a7181e467c37186cd21e6329c1ba927f05851e9e0b894c305de250462b829d18fa2fcc49a8cbf17962d0c5c5887310ea1f3c490834107a626a437186cd18d632340248647114a023c3d389d30916242c80d8dc313aa04542639060914b3c6c5258dd88f4f0d040478cdf13a640446b6901a85df0a7463e8bf3126a32fc439887518520bbc38d8c9b0fbe087486a8a8906c603bc1e78e171da237e451488a485df30a414e8c7d17e624d465f8a8901de24842288ef2853b05c436c88e5279221cc43a8b8b179624d465f890717e605c4a61894118ae1b6447283cb05de30a414e958115ee25947ce8975135e114457889fd0f4e2bac519886b12420d043598bdd225a363465394f9121605ec76c83771bfa0a0464d8b9d0dee193c64642ef82e20b0636c89a8853b05c436c88e507c21c5c0b886d911ca0f2c4a08c5717e624d465f8bcb16862e2c43988751852114414e8af115ee27f44b287a7114a3dbc64d871f1f3a1c84a8a8727011e337c97889e909224f2499e823900160b041774f9d892a07dc9ee4f6f89ce429ca3748a5914e20fc420933b1b1a07dca8a429d926a32fc22894c302e221ac4908fb3292620dc452900723124b9429d8ed90f8e31ac280829d0462303c587804923d93c2e1f68590983314ec7b348479bea363c99f87b682e324d40b841dd8232077234dc2311f5d05c69d287f302e20114653947710c64ed44008921197632fc6358c0f198221d44398f6f18fa1f7c289821d0d362fcc08f8c8d05861c8c392894118ae3c2c9698fbf0eb608eca8a469b8fbe08746358513008a33046078bcb16862e2c49080490d363234330876125ba14ec2bf8a5112824b1234dc51325d2191c39187250d362bc46e58f9d251625ba34dc64708e6466c4bd8f9d20021d6ca1b417192824e943f98801276a24ac6539477124232ec65f8c0f1936315c66086b3068221cc43a8c2902e22ab49868f612aee3064390871f108e10e4066951506e2323424a90491e362fcc58283d303ee1a6a0b8ccbb124224ac6608c6b15e22bcc5758dcb12ce2b446c38a33155618ac9e087b30f7608ec0b88721164654520b8c79f11a62f2c5a18b8b164654542628cdf14c642242d681710df14f064958cc118d6144c2b98c7d1ece03346464bc5978a0f8461553b58ffe4e96a619389925633029b1ccdd15594d2e766872b09ce51bc36c865b222a011466394970b86463c04b937b28d94cb6a2b8cb6a5cb1fcc3e252b981be4abe21c897ca53321fc41751e18a1a1eda8efc8db0d1911e64018478a2433b343ef5041a1fe4ad25e2c92b043a331c1f58086973b1b1c5ce86c70cb2))) (q (q (ReplayFast.packedGroup 6 0x3cdc357890d06321d2a3b2cc8318ea3b5447c474b8e9623e457889670eba2e7c5f58bf50d5621cc72e475d9dda03bc55194e90cf91d2e6498bf912aa3712357caff15fa36dc47c86af19062a8c649469b90162a7a344c05524ee0cda303c63b0a5616922dbcf8118e914e690a94851f5d142640581b1007e0dce3e387c515ce14ac2909060866f4f0c46e4331847a0f342288e2b25f61034578884506ce0d944fe8e3b22bd0bce140810e85471ffc32c85b6852731cc64a8cb90a8e352c2638e411afa1a9a130cd39105d08e6127807c83b32f2c7e0416b820e1d72088d4eb1a1d018690092b923fd005e00b893d198d005e0b58c73182e07646578935199a250462f80170d9a1b6437388e30f0e1e4446f8f77190a2fec0308e5f14f2044413093390f8a1404a5d86770e36328c9e1870c8223325461881551b8a140481340179282317c66081d9195e24d4666816b182e044400f829318620a8c11c8837129a214c00b87f30a624c74813922710d63b6211cc2a30526044400f8941114633040ec8caf126a05ac11c87df06fa0b4c91e882f20c252ec30d8fa725ca484c4504239854633040ec8caf02d608e43f98b2b25c908e6149812d114624d4116821d05463214666894118be30c42288c17079a0444107816b17b62d4c5cd8cb9007e328c7e2871b24020cc45ee915900262bc408f848d091e03a407882391dda259c64a8d5f0a110a8e4518cc103b232bc49a8ccd1282317c1498c3108a2305c1e6811106820b044a682a304622b9c111822705e604b46d6938111c23b72179c227247a20bc30d88a1065e484c74f8dd0858330c465787f3066e44fa151c111003e33040ec8caf22d61f2c29782a305a64182151c1d9195e33043e5852f0f8e23848b58111003e25041bc9061059e08a41e083c503d612ea149c1111282317c66081d9195e24d40b58c73182e098412883730f8e1f2c470939b0756037c21c81bf05261a2408393ab17f60b2402483d316f2099473189dd1b7a2694516922f091644146e142938f96007c8b094bb247a5222088ccc103b232bc088826105460a4c3ef916b27861dec7c542a3821e442c99a93ab11c209643ae87cb0a4e025a149cca303b232bc49a931d0222305c4a08c5f068233340b58c73190a3f1438d89a90fe623841498bfb00920f4c0309569132a08749618ee11a9a2bc2030c06118bd0a4e65c88a3126a33340b58c73023e32541b78547248204543538a811b1e36dc3a592af11f509864a08c5f198207646578935199a05ac6398c17106e25347ee80170fe6486c885931d19462fec642871b1cbe4952088cc171282317c1a08cc103b232bc49a8ccd02d630c42288111106e25347ee8855002e1fcc5ca931d151e40a479884f302cf21ac3f341119282317c60b8c31079a0d0466081d9195e24d4666826102220a4c0b382a319461f7c160946e82cf33040ec8caf126a305c4a08c5f068230c41e6826102220a4c0b58ccd08a23edc0b380df05824c745ee915909160d8410c8f5e85831f7c3958f8701f5059e0b3931d23b21f7a0b3c451079a0d047158af712ca134c0f983ed02cd0a4e666894118be30c4228822d025a0a4c3e3916b11c2328c1518e2b1c464562151c7170e363214087852701f61a42149c7c1226904460b581d9195e09846608935199a250462f8c3108a2305c1e683411f6e40a468787cb11c201dc17f82f304620a8c10e812d00de004c9c089d714521c5c245829309a609940f983c102ce040466d8110854701dc5be8e5a84c307646578935199a250462f8c3108a2305c1e6834102d631cc5fd82611a1e1f2c17f82f3046238944eb8dbd1bf201bc5168395043a132c1b08e3084c32fec49a8ccd1282317c618845104c2195c13fcc850fbe03bc1388ca284c3140449a8ccd1282317c6188451182e0f340b5821d045a04b41308c85297603bc7b58a9122b2325465187172a3d09862808c1702d631cc0248cc103b232bc2938dad0fe63ec44708cb902024d9c9208c952b8e04542a391430d4d086676d83771d42043c16990612aea4042030cbfb182e3ddc64a8c73190a333465c803f0a8e4c74651871b2b9a30c41f0836f26723b849208231022a2c3c03086a683b3076449a8ccc83b305ac4518c73107207643d4821904c232141608c9525d21c6c651803f054609fc29ac3e106de4e4c98142a391461ea4479816b182e20e40ec821904c233043b2821d1282317c1518441276e30c47df886b0462390c7e588888583228c0b5811f0d9a05ac3b2821d114631cc60b8bfb04fe01244a08c5f06824a1c9db83d313522bc4435881d1ada294c6a24261843208740b588a3182e20e40ec88f30f52330436c82610a02463c4a08c5f054611049db8c3113520f841b78fbf10d6207411884dd25260eac0849489090a0bd491a883084c3139c36c8219043a05ac4518c73182e20e40ec88f30f5233044a08c5f05464a1c9db8c3113520f841b78af115e621ac40e8d6d15a2137448b8aab17f6383411883d300924c9c39e83ab246a22a498882f5106108660b588a318e620e40ec87a9198214d41608219192a181c130888f0a71098666088f30f52139c130837123da0474750807900ee0b4c434906084c323cc3d48260858323cc0b588a3197220743dc82c11862250476245398a6a05ac4518c73182e) (ReplayFast.packedGroup 6 0x1be6db88eb088e24bc548893111f63aac2ef8b4b008a327c39087ad198646644b88c5b1676123c5c9848d19be17dca608839195632f44bb89e9106e28446fc83631a9e0e5c03790c901be14b45a08ae508322c94637865f10d61bcc3778c910c5232d48d089b895f32a444988c5b1b6e23ac223892f11f6011464f87211d56177c3d68b4b198646644bb89e912b2264c90094c10e2e28446fc8363079646c41e78bf71fe6369c1cd8af9153e299259dcdb7125e2a4449880451d56330c41c8cab197a316c41b8a1126664ea415c8169105e20cc448889316822c3403783cf26e62fda592c71720ca530257cc0451522327c3278c90956731e438d8c9695472e4c5a58ce086ab20241aa83e3056d2a464958a90953f0bac9de8004953b2a7429c8db7088e24ac651920119092a760228a9194fe14e46578db7127a54ec6634a7f9522011429c8a7f1bf2111c1b186d9190a1b9c4a08a9c85630ac49124a9194fe14e46db84471256328c90086d9190929fe29c90e31256005a489c2b904523b742094539928224f448986d90a7236dc62c8eab1072314c8718086929b02240be49139282244c29c8db7129a54ec49e8c58929b00fc3e78df91b6e111c2028c53206a3aac41b8c5725ca1f1c11889371a1a52ec1e58e32922714e418985390b5236dc22392008a7324f46db912f142212449d481a11f66177c999836321da1eb46fc88eb088e14e401380bb12ee25cc4b789c913d226446f6894d14fe339c4898d0d079e03d4961867102fa02248ba8a649227084c489824294ff31fc70b849a922744bc0d0849107021014143946d22564324513808910ea361c0be86ef122525366db8fb3225e177c5088491275206841b190ed0f5a111c4758df9266614e40138973132225dc4e4896f0176037c38b866d1e0203d41e78d4f04260004121800510722e3c5928c8e8a730e5c1cd83cd079e00a4109849b12ee339c29c47ad9bf236dc475844706c602a405587ad176e2f4c4998baf134a3ecc248912f12aa20dc2678717179e289c6738d871786253406f839707360f34118931b174526964958bda92ab24f45e9494d9e022eec018946f177d24ce4a08bd28f5b36dc751866d1bf21c6c5df80f317a600fc3d680ef173e1b9c4998bc3127a39a404349339b6e0e0449e8941014620e48db47ad8cda00fc041808100fe016c02b8059088e0d8c1cb839b07961eb45cf86e7227e543411e889f17451eb622383631c2e1832002c7ad0009245eab4907a91bf0dbc7f88b452041233675080969153004458647b986de516a3bdc5c32a391d763e293f710cd1abe02a916a8b9f1e842e6c36913ed14e64e48242853b04ac1e48f2105060a745864477a0fa11dc1e1429d8d9e55a48a0416d9e8a2504284824f0ae2005c01f8b850bc214e414e85cd121a2bfc57e8b011cee36dc51e8ad10b9e2d3c5cb8bd7182a32b46508cb715a60d0472b8765116a20ec41e85fb0c5a29ac536897b12e21c740b681428b9f0e7c8b686af1786325c6528b3b245a572438d93e5116a46e437a45cd8bc24cb443695cb2846326459f8bc7170e329441c85cf0d5d0a762f08017170a00fc2848021193a331438d92d1043a0dc42e6886b02e20a74ab8846907c23b847278d06853b178401f8c9d0c9232cc654879d198a142400b926707c239ac14e866b28551736662801725a208746598ca9004224343838aff087239dc4be9571175209946954539849e178400b8941170a00fc37185090e9a14e45c78b47179e3044654849b193a3314659958f0f3a0f4c3a887570eaa1c6c53f8bd90dfe1d944bd896f0b9a242c3ae4765aaf621e4249925a8dff210c9b18f348b9b07e422a90148a731d3412785e1002e25045c2803f0dc614242b8821717b21bfc3b29423181a326459f8bc7170e32943ab875510721abc5788af315d63bb45688a331cae2aac43a897b19be29ac31685150b9a4e2cae585388ecb093c2f08017128200fc43682e5192e1c6c3aecb852abe087401f83e11c963c9c5e88ba109163cfc21c95708dff1b8c5ec824f128232dc1f08e4b0dfe087479380511dc22f447278ba1265e32fc31a85592ae21674aba85f124711bfe1f08cad080a2be465f853b0d721afc095813317a234845d04217a4ce085c89887510dfb0b9465046af85ca20e4a118aac8d372ab42e7d1f315d628cc37b8839155a2bac6c38af11dda2434488831910e6074c66f8a5d0a72173c28685ac8a73495c33e80bb2111142698e87df0459093e4a0810b90161bf4127810b200a1422085c935049e1bf494a80510d3600fc6148cbf1976315c0858cb0849f4a5437e8d51126a202c00b824f02e214e43ef8cbf0d5e30a21eac3d525f91abe3578c5718fa114437f8af115d6361c5518b4917d91bfe2288c3c8d5f3cdc63a8c4f190e2fac228920115e227f4499875c8a73005c0b8821d297214e4a36424f8dfa4a5449a880b0d5e00fc3ef8055216212048b5913d20b24f0c573824f126e14ac417807d0e161bfc44781c504022aa2357c6fd126a005c357821d29724854a5694b5010e308c3a5c71b0ea24b42357c935263a4a5437e880b002e3b6c1bb866b06e640a441b835d1fba14042908185016e035c6b08aa9038e12bc21b8431104e10e40dd900703e214ec3a68f371aa21d943578c2f1842308c38d82ee8d5f)) (q (ReplayFast.packedGroup 6 0x2d0220cc08717550d0e0ab80ab014e28ac5168d6d15a2452c598829882af055c15ec93517a5055e5eb8bd300b2016c03f80810106015c1a1950d02ae02ac05687f90ffe2f3c41c88b7159e2b345298db7057a10644a08ba7079a2eba15ecbb30db20af220cc92b002e239c47c8439079625045d783d3250e2e7c1b78bab1c863d546fe90eb1cb5055e5e987f9179e016402d807f0102020c02b83432a1a0a1c20c81571ada2b3c26a84c9926a2f5a20ccbd30ff22f3c02c805b00fe020404180570686543405580a7015a106413282991ada2b3c49a853d17ad10665e987ff17661fe45e780a7015a13244ee8d6d1aba2b3c2c0853b083113265e987ff176641dc11884c889ab02ac056853c899302ac05380a9015a0dbc7218ba107c2354c21c848b03d60d5429d858114b2259426484d5175d125e09993be8887158c3f786b923161af220ccb1d22950ebe16a85b510610d563f793bf07890d0e3f98bd286232374ab484fb0ace185c574927a85c32dfc5a48b7a8527472c1a1428b99423d9c649427f802e332a109c36f2489060e8c982671c3218242a7417d82fa1c8438f897682fb23ec47b8455108625da096c07d264e37ba00bc12d0dc6060c00b894118be24d4666817d08a232147548ca324022bc49c88e7f17f5060e00b937b025905f600b812d102e1b8c7c8412d802e060c406893d198204b46188f2501fa486c879412d8306005c406812d226a2fea096c94118be060c49a8ccd08a20e040be8017101a0fac8748c95190a03bc1e7827f189204b450d8ed11ed6328c41b850125ca00fa0c1c017113e24f4663817d007e321449a8cf882fb005c36c93791282317c49a8ccd02fa24f48248cc718e6005c4068801195e033465c8839192a571c0c18c31042624f46638839002e23e4986843918924dac1b88ea1012e44e2109c93d002e20340668c9518e605f46638935199a32bc41c90492b8e200465c818318621e741498aea83532a9c57587b511f208c421c944883071e742a38017050e2d4c5cd89351282333462f87af19ca114455a8af12b3238646e58eb715ea1ecc1b38507179905f60be8caf0352060c66041a9802e1cac8b5824b04aa3f3a0bec4e70cb61cac36c80170f523fec8c79291292e4434a8f8015192a0ebc41b923d035102fe0298e0481131b2c44e406f90ca21749fa4005952201bc6658db715220a2c75588eb088e23ec2ef80bf05d600a400287ad14220d8c62d849126664ea410981a112ee2b040be8a650de202220bec2eb2309031e36d86cf2a6d022605f8db71d560bac475844711f6177c3d6802912ee27a44ac89af14220d8c86b80c702fa02240e986ee851700145488943198505760ae81610dca3eda05fcdf906c6111c1cd8027000a1eb46db88eb1d5623ec2ef81ab017e1ea46678df906c6111c1cd8db711d623ec0d58eab1a1a01bc5488a1105c243b420c81d301760a2c38d953102fa26b45048ccb09220c42145cdf906c6111c1cd88eb142236dc75582e1083202ec87688fb035634340378a9119963204248828b01ea263c503831188860f62145c4eb1b6e3aac41b80bf152232f47618363142243b40378ccb0922316c24b8df9088e0e6c47582e1083202ec0b481d30516037c68683cb0f5a04dc1e8805318260d5440487fd0622092c3e294f3196a149c53287a50f46040455180dd0bee0104586428b817e37e41b18447073636dc47588fb1d56001454887ad14221014322867112260b7417084190de232f4640828b193d244e3d481ab0bbe009c66746f38262037205fcdf906c6111c1cd8db711d623ec0d587171d56177c27580df004e34340378a910f5a284461c86f30ce202fc48980f5027a0f445c98ccb1956320460985db0ffa32d44a68415200221dc86886ed20ca509a4c9c881105d253637890d0922736dc475844711f63aac2ef806f0f5a28441b1898d132637b44ac85db05c243b4657841909321bc40be46f39bf20d8c223839b1b6e23ac47d81ab1d56177c0138a910f5a299437980e1172632ac88495948de70d8c6fc844707362a446558db711d6111c47d81ab1d56177c01387ad14220d8c2ed851112b225dc4d7899313d23fcc86b871b129913ae0028a9119850c4646d810f0496244ca22400580de2a443d68a111bf236dc475844706c63aac47d9199106e177c41c86f30cda13ac3768721000a34341cd802701be25c44ac8977132627a47f9813d07a22e4c6658cab182651fc5928c6f1922193c0428fe91b7d00162758a111b6e111c548806f114623ac8cc88fb1d56177c3d68721005225dc4f483110de227241b18381080a2994002828728d113ae20283811b6e2a4403788a31d5620dc41c88eb088e23ec379866d0bbe46643d68df906c62d2c64f8cab28d213ac3e382311caa0e6a379cdb70f5a2a445a5806f1146320423989e11bda23ac0578ccb0de6111c47d8eab142237e41b1800115ca0e6c33880e9129a29944dc841495cb00a46db8eab107223ac22388fb0bbe46643d68a1106c625644bb8a9f135e27244f48a6504860c440638213223125366db88eb015e111c47d8eab14220d8c33880e914ca05f40e9894c9373125c24c91752171253699993a9129a45d2379cdb711d6111c54891f711f51bbe8649332862323ac2238363082a4ff418890c880df2cec037848b15f1) (ReplayFast.packedGroup 6 0xa3c275c935172d0a3e14784e592562e6a147c4a516c60a3c5bd803b006e00f4473893d12822e3c5b7886d0fb62af455c89df1602398c48783d3091633545af44a5851e1a045bd428f851e2dfc327803b007200f45c984a50d562a1455c87db12562e6c43684c9927a2e3a255cebf2aa10a3e5c9804517361f3c01d8037007a00fc32d86d909ce1cac280893d171e21b43ed8abb1aba24d45cb82e5170642cc14744a58ea21066495801687ff1a647ec43f386de08ca191c4e51fcd0af6aad84bb065e573a0a4c36f04f64ee41ee92ac81e70b4c165818b030216e403e40ad813e3bca054d31116e9029ea508c9281071f9ca1a922b16e9020603f84ab19ce2aca03fc7011559016e3e484f31a7d01663918fec80af005c9738adb2aa9005602c805700b601fc040808317a60c8c81882bd17ae0ffc5df80f3007e00545d991a712aa106200ac3ff177e2f4c191803f09ce1404a3780df0db20fcc2528bbb00fe020402c808300ae016c81880151746029c05480ad0a8e15ec5288a591bea269c0a483cb21c62394a86879d1d010ffe03f808100b2020c02b805b064640c42528bbb17a624ac5ed83ff0dc62ecc9c1893d179d0ffe5e9892b17b60af45eb807f01020164041805700b60c8c81880151746438ca86893d07fd0fce15e8bd700fe020402c808300ae016c191903117a600545d18b9f08020fcc5ed86e7127a2f3c1728fad178512965e9801517460fac5e9807f01020164041805700b60c8c8188015174624ac49a893d0d9a2f6c5eb8bcf1f5a0b94a864419aa1a0ffe1728bce864700545d18bd310020fac703827b0dce2504371893d00a639341ad832324c10fce4958bd2874f08348594373901e095c1d58daf28510d360c2807c8687082c1f186e5101e532c0278f8d0ebe049c303807d037e07041a68b0d0c6a3f8c58543018ab249bc35c82492ad108ce12f823285330dec8f84291901e459a12fcecf0492043a119c1071d9e094c9cf413b8202147c8ef4015802a2f4a055c377269d0056264807f01020164041805700b60054818828711e624f45e78233174e02ac49586e317b605b417283a7178502ae09d8bbb127a2f3c00a8bb300fe020402c808300ae016c81885470156029c056892b17b621b48a58e9b159e2efc529803f09ce14042be413b84662e9c49e8bcf00fe020402c808300ae016c00a90310156029c12f8d6d052224ac4a08bdb175e239c43682e522962f0c5658e7b1b0e047c4878b9f09160f4c09d8298852308cc1f08ba684bf24f45e7807f01020164041805700b6005481880ab015a097a119c93d179e01fc04080590106015c02d8015206202ac056823304bf2b3c45a886d134908ce03f808100b2020c02b805b002a40c412f8a531766207c49e823304be047a119c01504be0a4452989a117660e040548b9f06022edc119934524450c060778dce8523294c4d08015014e02a491186d50d8e2e7c5db83d129e1097e371893d179e097c5e1880b052208c41808ad512ca2bbc1e583e7175e11449794301979e02ac0568ea5116d0a4649e8bcf04be2f0c405838100fe020402c808300ae016c00a9031050e02ac05682911ada2b3c45b88b5106e1e9c4368bdb008a0dca148d0770796239212fc07f01020164041805700b6005481880ab015a08f441c8de11c0622da00ac083010201fc02d805700b20054a8a41578a3e1a3208ec7f505be22e48c4401592662f4c5d78157002a0f2c1e988e50dce2e7a00ac015127a2f3c5d78157057a2f5c1a192f328e210e4220848b17563d441b7811d12fa44d40868de4802b0af45eb80ab0106020403f805b00ae02b402c825f179e0054a868839116e0af45eb8ba704be2f3c02c805b00fe02040418057002a543411e883902ae02ac0538acf159a35b471087ad23920a545d78bab0796099428b8c3521b5005600a82bd17ae2e9c0ab80ab01520a4421c8bd307e61f1c18082f5106e01547ee87e9210a2efc23188e9175e23e41e683fe85230a445e983f384be2f3c00a82bd17ae2e9c0ab80ab015a0fcc3e3886b111620dc02a931d11662b346db8ce50c190fce00a81570f8e0154a6d88348523097c5e78ba7057a2f5c0ab80ab01520c043f48291175e11441e6834309a50c0600a81571f110a460ab82c7002a08a414882cb279e0c04446882725521f340c581812b650c063f383011fba06140c0856116190c063e6882d09e617940c89310852308a466882d484bf005412f90551785097e5d382bd17ae055c276826504be0c045d7845105210c0649f8bd2852336f451683cd25e5097e11e80ab014e0a5200acba7050e020c040807f00b6015c02c8ae70522543412f8263297a089c1118301002a4a645e74015857a2f5c0ab80ab015a20e45e987e90a2e21ac44788b1002a2b3c5668e2115222ebc2528baa85230a1c5738231057a2f5c5d381570156029c0548419175e11441e684d317a628ac5148d6d13fa2a441488395175609941b087e90a2e1fac7798a0f07e51356425929888330a1c5738ba702ae106426a9125179d13565d3828715ce106415e8bd702ae02ac0568bd320524b948138227106e1fa428b886b1116223c00b801511662b346db8a911ec22eac21c84a488331f0c94c8bd3050e1354022827f19f620cc20c865b049e52ea20cc1c3083113564178833111a)))) (q (q (q (ReplayFast.packedGroup 6 0x470a5dfc77d25e92eee3b7891e976f015498f4bb38492533a5d7c36f20750fd61fa940e975712c46b78d26974f025c348416b820e05ac9cd810e974b39ac9c9810e9747223441a4b9f88260ae44194b9d972e50125cdc6970d261d24430810e84bf236c12f4b97821e19645cac28121990ef6435909a81cb1aec9d380e485bf04041de80dc858301dc8b982f91a810a8e9ff865b19420b7c43588db0546324c70d8cc5185e1ea47ee888b058206fc0d98b49128210d45828c5d29f655946234b93a7ae517254bc4b7152d25866388c9326be34cc4b0910e971f0424acb807c97174da40874b878dde474a5c1ce3d0f952dfe53a94b716fb4b645864b7b900e42f25bbc10503892dce36f869696df17c43e1945c96db1e9c65e49d181420f8c61a89d0883f079c0da841f177916ce04e8377095e16ca5b3cc3911ed2d8e2578e8496bf196c29381c295df0f141e1826515dd2d4e438903e968b33f435d4b419842193c6114aef89162bba59dd2e919492cc63af8608964b144c6a487b305d6269258ed31d15a63ae2588c6ef0c1115de2bb90989617301c6048c0d18224e0c6014af9981a0b946054aefaa0e2ea2569d2670ea2085c64e417da63a32dc053932d26be34245694015802a05f2551c01515452a7e00a8a9e95cb00546674037806e00547ad40bd806e005405e4a4b806e00545254ad5802a2f8a564c037002a46f2198c015006e0cc2563c037002a447a560c037002a33fa285c015006e142a55ec015006e4a7a510c037002a28820a6c037002a0532559c015006e3bfa171c01505c5296601b80152aad02ce00a80b2943f00dc00a9386941300dc00a8ac893e700dc00a920693bf00dc00a8f0e90fb005401b887c93b700dc00a90a8937300dc00a90e6936b00dc00a911a935b00dc00a8b6c833700dc00a819a934b005499049a1806e3ac24cec0371b9111ce00a8472931f005472e4983802a451a4bfc015280d25ee00a90ac92ef00dc00a89b489c7005401b84e28e4f00dc00a872692eb00dc00a908292e700dc4ed4971802a00dc4f94729802a1ca223ac015006e11d222dc01508b525be01b80152afd256e00a803712b5256601b80152835255e00a80371621255601b80151ffd253e00a803721e1253601b9108929700dc00a8ac6929300dc00a8fea8cab00dc32a4651802a00dc328440f806e005420747d3806e00543e94947806e260a499c0151fe9244e00a8d7e91c700dc84348b1806e40da44ec0372111218e01b80151fd1207e00a90d0902f00dc4ab47cd806e252a3d6c037129d1d7e01b89488e0300dc00a8cde8de300dc00a897e8ddf005401b897a898b00dc00a84c48dab00dc00a8974811f00dc00a808e8d5300544ac469b802a25da034c01500d11a0600a89728c1b00544b84609802a25ba2c0c037128d15fe2a38e668afb2ff46008a910add00d6395803486db00dc1b6418d8dca0632264c3c5273a0f021ffd32720c90dce7cf94ee863b0fbc1b942e198661af2161c31d29050a3e64e871b18fd00f600a80370e36192447388390d3500ee1f18a1e807352dc9d1403797260a3c5c3803716e61ffc49586e3126a2e6c5cb88e7127a25045c78b6f00722e0c306858116c500e61478b87006e2dcc01d892b173600e46c387ff0586469c16f886b05c100ee1618039098e3f645bb40399d922bac1478b87006e2dcc3ff803912561b8c49a8b9b1352381c5cb8b67127a093c7d98b8f10722e0a01cc28f170e00dc5b987ff26f61b744d48b67006e2dcc1478b8716a20f2c5b189f915d61ffc495893d126a2e6c5c78b9711ce1acc228912f17061c5c9d94037851e2e1c01b8b5f286224ac5cd8935172e239c264803716be0ffc1478b8712822dbc7058b6311460b0c5bd8039170600ec3598b6715ba2dfc26e901323ca1e9a01dcb830ae20ffc1478b871c163edc5b1892b173613244518b9710c6239c3598b6715ba06f485584dd024e30cc9df8ef8806f24ac5cd83ff05862dec01b803d026e15f43a6875116fe139c395865b28de14042bf8a5913be00ec87f870e8afb0b0c5bd8039007a1aa45428dbd0afa2d9c01dc4c907fe0a3c5c3803b006e250436c8b6f233e4a5c5b1457d807a0b0c5bd80390d522a146de84c907fe0a3c5c3803b006e250436c8b6f1c0e0f3c7318b6287ff0b0c5bd8037007a2ddc2be83ff170515f61478b870afa50c45af457d8ae20a3c5c3813700a618242be87f3127a25045b783d3079e2d8c17e8b668afb15f45c146099d9215c409b805305862dec5bb8647051e2e1c25e857d17061fcc3048b67127a0bf45c78b631cbe2a148dd46098c8e00dc01c80ef028a267426391ba8afb0b0c5bd8b77006e00f41ffc5130afe293c26383fe858715f45c1828f170e00ec01b803d125624f449a89410d9a2e6c5c78b9716de239c3068b630d6618245b387ff2ade047c5b98b7716be144c1e982c30afd18361478e07170d1826473857d1706160635989a916cd15f61478b870fe615f480283e11aee238c8a08f2f2a5243647ea81010fd20f249df8b8a8afb0a3c5c386cd227d14f63b4917e89d70fa46b2428f851e2e4a272c52702010a3e1478b8312562e6c49e8b8f05ca13aa252cd0705a650b2147c4e5051e12944a08b6716c62dbc1e684c9007600dc01e886d0a7915ee69a87da8a7b1f6c69a8e62851f) (ReplayFast.packedGroup 6 0x2e8417f8a868ad702b4aad8c51087208740ec80c9090252241b783e10626393c71e82ff16ba2a1c00f8d530b8a3e8449e80c9192e32840ec8c09193a21a441c88310f4e4eda189c3e118a2005c65080ad262e408c0ec8c090192325c58380df127a327420083d317da041c1fe40ad927a02b461189351942408c0ec8c090192325c64e86b3062502b61f080ac880320e41a0921c815b03240ec8c9b128231441b88c97126a32848118c09080224f464e88390682166420c83ad2b1202b485b4419887211a4adc8f30880303240ec8c9b128231441b889351942408c6048c97060610e4234840116ba0b4c683886b127a415c64e4401819207641818469087224d406f83a907fa48fc81281c287fb31dc0648c971942408c0ec893d193a05b408f883918ca3cdc47c85131e1a2bc2181c371075a0eac7279589015a04340d9801b032a03e215bc8730e01076649a89411942032464b893d193a20e41fe82b71256100464c81d9002e31dc3928723166e314420c8c230606467c36686e3190e3cdc6328053010a2b0469288ab20d11066628840119322004940893d193a032464b8ca107fa0adc49581d919ce2bdc4b28aeb1b0e2bc44fe8eed08a20e0441c84011932005c63b872517da4a9c1e793411ce23e745cc87d31056371490f848b1591100649580171942032464b82e503350ff60648c9712561b6400b893d126a327465082e51c0e326215bc93d07ee0adc63b83fd1f9232621fecc9d0192325c1728418856f24d415b8bed127a327449580170dce10040648c9719420b948e08c98860724f464e892b002e1b9c0648c97233e24d437e8c98856f0fdc15b8c23060631943718dea8607066c18188f30192325c49586cd263a4ba46434303856e308c0648c971e3a467c64e856b19310ade07780c9192e0c0c6328ee7056e0fda181c30307ef24d4650430381de0adc71b8679190e233c46b8f3d07960ff48ac845118a10ade7768af1056e24fc628912f1252005a15bc0c9192e327441c8aad11fe005c4968c5084d313e46184159a67245e2064c3130192106207ec80d07ee095c54482b700a6056490d8ec7076650a479287c90606149407e8866836333dc08740c98192066e49e8c9c81931e344bb8c09126a3284483931d166e228c1a0819b18be326406483cb079a38cc6118c65023e16446438c771e6e4f9464d80851d7206c43ad82691d7a243c10e848b21b656bc8eb42698a8e2bfc57e8eed1cee36dc03690f70fb6182413486ee83371e3443689dc819312f4451878d11c239dc62f8c99252a0fb4632811f190e151c3ed82650192122c86d9316819324d4650897718120d0448388a318be32644708e770f1a4c7494a8c65023e321c69993e50a8e1f6c134826511aa234c85f9193026e2cdc4878b01160a2b444b288b51cae471c26584d1034a17643148c230872066c3048d5312fa1d7c08a80df0191317ea18878c91c324d44bb8c0906821e346508acf15e22bfc45a8e57229e176464d88e113bb50c464c48e18f1a25dc49a8ca1120e4c7425e8b370f9e3af44878a57043a256463b8591142d1e364bb8c09126a3284483931d166e2fb41e9893d193a0d043c68c9910da277490f890f121a23846de8d6d145a2b3c6c68e57116a453c41f860d128d23865f68977181212f448380510f1a2cf46328049127a327464c886d126a4c744ee890f09163af410e83d319422c3c731823104ca2e8486d8c2311c23a949134b3d927a042c40586dd0a5a2f3c2d287932305277625e8907126a25dc6048bed07a624f464e878d193221b41a08ca1166e2bfc5808b051ada39dc56889652326395c45a914f1b1a20dc41f8c9b0c121a6c4e489dd07023e748e386c909260864377824f0c5231924eec93d193a1ea4611824507c22c3c7198c648f1b241c49a931d127a32743c68c7719421fcc4bb8c0917da093c6328e5f15e645b402483d31346423c5808a85166e277441b8fb31ec2308c22989a90c121b346438f371e36471490f86ee93bb241c49a931d127a32743c68c7719421fcc4bb8c0917da093c6328e5f15e645b45808b3725ca1f1c2808231161e27746b68d5d159e443c828853b0c52401c435890f229e25623c6c7f3127a25dc49a8ca1120e12f459e87c723124cd4118878d0432326a59ec8370db244fc3f98977181224f464e8bed07a6014449a8ca107c2308c2288fb315e22bdc4fe8965225a087476d8b970a5a4ecc3c985a4942f06c410c4977897a285c4bb8c2304ae31cc0298c5f056f095c40683f705660adc18f8b3d1c8531ce4bb8c230dce2a2262fd00f193525de9f9860f18ee285c632880d126a328425e8b3717da014c95383cf127a0fac64e90e9190e3cdc4bb897506c2235410e80b51c0a0d6c64c826510da151c819851b1e31312676d821c987b035c0e14c318abe528a18dc37122c9087e10d821f0635305e378839304d92feea35852f01352f8e84288310fc248a25edcf8524992f5e60d8dcd1839248e4918bf897970f8412c9239075523367dd88cc89930de426448d991b2370a065c10f0d8e2f2c8718bd30a4e39ac0654bd3820204c49204bcf8a5a4064989459986e20b4c8ae45918dc20fe40b5405d87f21644294859900b92f3658484ba97972f2c2938fb4979719647da911526cd2f260a78696978f043c34a4bc390da)) (q (ReplayFast.packedGroup 6 0x1e7442389d71dc208c44a0893d1245138e2638d9f213237fc33d41bd997e032c656892b006a0dd460a81bd13d61f7c10e8c2f06c600fc64194470a1233344a08c5d29f60f3421d8b1522be27fc5098a2b1a4a104c896904d0572331441b929886eb227c01f41bd806a00fc065889f1e1200d401f836f037a4e4c19b41bd92563edc1f0836f006a00fc3ef86e7128232fc19b82810782507415e417d82fa07ea08ec92b006a142464180cb195a32dc01f879d015a19248f44035927a003e007811d0d8e381c08e800f006a01440de822d9d5e1e2c73e41bd8196033208ec941023905f636a89c0823b05f40078035174a04720bec6d91c0e003e4a0800f019624ac0de857102f906f60de8c151256032c6568ccd196e003c98e8c5d0eca02b43ce932d006a2fe45a783751c3a464c1168c93219642fc525901286eb333465b931d0eca33141a0932d157239dc5808acf0a062c8c72b88b50dde20ec8e9422d8cb224ac66680cb2aaa1b7401a81bd182a3174662834100a2003c98e932d0a763b043a6890d16022b4445a86251f7a42ea0fac1a503b718b40348a70837b4dec00780cb125605f6066889a801f24ac66680cb001e55549bd84e70a3e51bc32d927d1d9a52e2007c0cb195a32dc3ce892b265a00d45fc8571019a139c9af850112c2305474b84e70db220dca3b800f1b162d6a01ac1bd1c1624ac7538813265a331465b8fd30dc2032c6568ccd03b6236c1bb8101045a07d40be8375006a1deca3741f5a05a335c3a6853b1d95076e49581bd1c163a9c4098fd30196333408f8d0102f906f60ed81f506ee3b340de41f5925624f4a5c41bd819632b40ed89eb185e06f44a08c5d07da3c2c370866d03ea19648168cd70256408430e83c5076b07bc70041f5925602b465b8c150196324c0fa893d103907d60658cad125633345a7857110223314aa884e315fd076e0de8cb712560fb437080cb199a2b741b78107138e02b45ae824d04463fc46a98ba11926029c08a848b0c9e4d1c57f89670d564d7c02e93ba837b25041f68f0b0dc2032c3ff87f90d6e3edc08e8add06de137408389c7215606f47498bdb16ba393c61987950cba10dc34b932f169a55d465f411d819624ac66689fb197e0ddc8f2952b293645746fe82d31cb5032e0fa81db0db244fc3f980cb023a20ac5cb89a902aa0ed446e482b83ea076c36c83eb227d076e0fa87f3023a20ac3ef8f7d03b520ae08e8c710196324c641892b199a029c4a0893d10564d1c57f8967227614ec5808cc503ea1fcc62e913524f22fe472f8c149057250449e8cc5023a31c40658c93190607d43f98c5d1256333424594fb1056448489a8c15015a029c5fc8e5f150a2c04151913a83eb0474065892b1156230449e86d921c652e40fa889a918324ac6668941115653ec08e80cb196e324c6388c83007e2a6405648ab86ee237449580cb023a22ac01f893d113522ae065811d125624f432d889a8af7401c539833d90d6361c5a442a3ab622d22065c93d0195076e8588cbe8197032c662811d18e2047c3668bf903b61fcc4a08c5d21c6305472f89a313522fe408e8c710d9a1fcc7978d3f21c63054024913f0796320c6178071151e03bc8a08227044643649e641db8d9a438c0658c83125600fc0568649023a31c465b932d023e2fe428487a9199a305402481db0702250462e83d31a2a0cf448782a307c2122c29d8ee1174208c4132857b11810cf660a8cc518ba0d045a78aff160235b473b8ad11246464c9b888b505d61764977868085471b34495932d0196047408f8509199a24341f0874d267255a435c41db8196320c08e811f17f230bc0778c1507a231c402482a3022a05144d186cd125600fc056864900e20cf40ed42a3823a032c64186cd023e2fe4638892b007e02b43248c15009201c461783d101de0cf49968509199a1aec3a682a303b7047408f80cb1b7a32fc0ed87cb128208c449148839b2219ea19ec501187e045419e86ba85472c0448640cb85461fcc08e811f0196196488a42a38cb2445436382a30f0a3c049298869819e4572151cdb51a860fac1f08aa502610226044803e823b21a44058e3307d64dfc1f08c1511061b7408e852d0e721f24303932715ce1d741518696910738cc1f5892b10d2220c49e810a91070f9c49f829916a2093a434c941125638cc1f58867a6fe2cf23eec22305091f4e2588cf68f1b198c4ca46fda4e21fcc44146c98a263664834466787a607ea2cbc1b518650bf612b88011b160bf43e4859701f918de07480f1166118c66b08b0c8b4716ec9c245a184ca045481943fd8abe3ce21fcc3e306f609ec9e543f781be4d4217cc55b0c6e168a15ac04f07d20fdc03e85a10a3e0acc13995731ed90ace15982f905690fde29486310b490c4e40a87dc83b32e9440e419b925602b60cd81d90626250405641d98192325c41c83f6815b0fe45f680ad043a408c00b81d9181203243338c9687f3228c056801703b2032464b893519420b9436484dd19310c4e4518313015a0874811801703b2032464b8c770d921e3463285130dfa2fb41fc8941126a314465084411f7e36141fe478d9146076449a816c8dfb02b40ec8017043a408c60480c9192e2504333cc51262e24d41e98ca108821002189c941062515ae43a8666862710e405681d9019224d4240856b0626) (ReplayFast.packedGroup 6 0x4b4c1e587510802066c1ba8bfc8ff323cc336892b0dc61dec03f894125da087436e8e7f1256005c3fc8e0715411fe649580170dc224ac00b88f310211b861b18975079e00ac7b58b328dbb0874043801680ff2504479866d12561b8c370893d0ef61f7c0cd871b0a12005c36e86e900fe2bc4776882b1cfe1fe40cd482b925623cc409ce0725cd20467038b848ff324ac47987f91c0e499a3fcc71b1256005c71b889f15411ba64958017191e30ac0108bf518b238dc4d5912e8dbb24ac00b88f30cda1b8449e86e30ef61f7c0cd871b0ae214243fc92e7170a1b7401086e88ff324ac479866d0dc224f4371877b0fbe066c38d91370dd2059e1bb81668dd3354461586e918b1059e49580170cda1f7c0cd871b0c9223cc284807f15d6361c51987950ea200c45a481670dea1bdc245886b0b4e05a441684312a56526a3cacc211912301c3598c4e8ef737ac0b646e99256005c897845115e23bb44fe86e91c6e39c4644823d180d1ba624d8bdf275a2fba370c93d0dc63cec86e88f30cda1b443ef819b0e3615c44958509002e4b9c4a08b85225e2bc44fe86dd00422fd46548c11047a39c236ed12f15d6361c5798ad115f20d043328bdd194a512c24a84931cae140c37788b5107e474a368c6e3125637ac49e816c8d8f00ac013867c8c3b043431e45fb9ea20b4c2a8d0d5086914de519814285fb24f417e4389950244ea173d3df1b550a2e173828b123d0b9e44a8897272e2a5c5868f211fca55a49188c370d810a2e54b95d30aca55a462186c083a7361c5198911121a0c6437a86f703a61814510428381222f8a10fcc1d01de2f9a02ac055007d067605d819d02f5059e3d38e8f16cd032e192828480ab1f7c02a8bb729764b92060ca09135902b657f8b011dda39dc5689193229e27ca053c935006902266aa8016806b24f406080a70da23cec05380c121ba00d4060892b02da30bc0658cad13d6331460a8c83014e022405686490ae214246668b4f196e4cb4043811d1bea144486194912356143431b8a1f1282317208ec79d156a2b3457e8bad2af62434487875714421bbc72b834114d634ba053c035014e24ac66680c101961f7c1ba816d13f502a654089671b1e2bfc72886790a1a277a053c941125633340538c93023a317449580ad199a030401a8509019644a45a48911188e21ac99687a70916375c1bb8f950ffe05b40b392d90aae02a46d98fa7037b062c218411d98ba324c662892b199a2bfc580896715a20a2c08e88730a9a17ec65b81bd202e30520decdd7018104760658cad006a320c649892b015a2bfc77681bd0a12536466680a7027a259c145853b16022b446e58c5d198a03042b88b4f023a183441e833f043e32dc3ff82830aa2291c53581670c5a22ca141cdcb006a320c0658283195904760658cad006a320c649892b015a2bfc77681bd0a12536466680a7027a259c1458b0115a2372c66280c10ae2292408e883d043e1544141c50d0f3e1eca10fccc5199a2d3ca2b82e31ea506f628a87191ca104f657e8a3d15fe3bb438e8679033a1bda08eca49192624ac0568ccd15fe259c84c811505162c144b28b0118ba029c01a94d9198a142464180cb195a2d3c09e811d17f104f63048eed114a045c3938701129a21d42498a35043e276c33d813d0272134208ecdcb125600d4a6c80c10ae2142464180cb195a0fb4374811d196e15447038a0b0a1a1e7c4f587b6823b33343ce9457146a0d8457740c1925600d42848c83019632b46668b4f18e2511c0de80ad0c92047409b83ed05ce0dbc1418c151f6e24f466286e71282047c62e8c93014e02141c4928b01821c6438e860d0c12138c57f8afd1dda259c423867b218a2532271cb2306321c02060c6491ca229cc6c384c714662c8c18c90990dee03044c742e7927a31c401a8c8309c6324c173892b037a02b432480cb199a331444f8b1d196d138e173811d1a62047a173cc2f019632b44f5893d019632b46388c151f6e04741f68035190624ac0de80ad0c92511c6668b4f198a1b9c17386b719260e248d587b7223a4a2c3d08637165a19ec1e68a7318ba131c105906f21310e263248aa709c62aba173c11d019614da141c11d125606f40568c71006a320c0658cad199a4dbc65b879d127a4cb4936811f1925047601a8c83125606f405686490196511c6388509195a33345fc8053050630bc17380ef0cf629cc53c8a7d1a9634944b28153196e04748458a3706c208c41c48385188e18741328e11127a331230ec3eb07820ab4055848b0666132c62e429f84e637da141cc71006a320c5fc892b037a02b432480cb288e32b45a7836f07c20a7c49e936f198a305402482830462250462e892307a634544eb8df51b1e211c834911d0cf61e8405980e30ebd0a0e1b7829f26de3054065892b006a31c40de80ad07c2320c5fc8649288e390c58394af24de037c0df82fb0506370c33d8883091629cc29d8d87215e537214fc3e106de31c401a8c83125606f405686490196511c6568ccd196e1e74713884715022ad472c8c930c3a0a7ca6794af24de06fc17d826504ee386429d90ae853f187449581bd015a33346388035190632dc0658cad07c2511c324879d108e2a0472c8c9315fa0dbc28486cd13523c7414f932d251d187649581bd015a00d46418cb7019632b41f094470c92))) (q (q (ReplayFast.packedGroup 6 0x372c7769069254a19f2030c0ad127a01fc479866d1256142400b864700c200846548bf518da316445285130182066c14794190ea229cc736894a818302b4040807f0cda00fc3ef8375043a055461c80c080c302041f0836f015a01fc33681d309160f0c08a8061033600fc3ef8375043e055462b40619256005c84c80611501074e056892b002e074c629821f033600c40308afc843f02b449e808100fe24ac00b866d007e1f7c1ba821d02aa30e40b8842683a724ac00b80ad0cda20e40b3819b0fbe0dd4056807f0cda00fc040821d02aa03020b3c3d5006105567db83e11256054c29a86e70111030649e892b0182005a0a9c36f057a0cdc1408ba0828b1d6c11d8b10818305c49708c56810720044c085a3010502b603f88f3010219b449e80fd1256142400b80ad2436008408f803f03361c6c40880c10ea24b4410e806115fa00c49a68f9509160d7481e40c180fe0204056921b127a008408f866d007e066c47980fd00c224ac00b807f0cda00fc0cd88110e36322c436955f043a301c04088f30a122b3457e8e57121e20dc646848b1db62e8433591d6815b02041f0836f11e601fc336893d01fa02b43f9913f2a6a43a4118814503363cdc03089d70182323c6278dd517d62c3c603414587c24ce41b78336818302041f087f306de23cc336892b0a12005c38d80610ea2493c54089110a364262056c08107c219b499c836f11e601fc49e80fd1256142400b803f1dc249040cd8231022a02b46088bf518da31645a38cb307a60124030899f13ae294457e814520da0a5c2818b2301c60cd413380c0815b19b401f819b01020f84479807f127a03f47708259267224ac284801702a630045f28c4b18aa2c9c83388110d9a2394ab480ad0f7e243c486848b0e9a315c5d086b91db60a0a0a9c66d007e066c03080810cda0f84479807f127a03f4770823126720dbc4958509002e275c57e8c6910da243c75e848b043a2e841328285065a0c940a98f0517e5054e040866d07c23b84118807f16e219b404083e1267256b40a940618102363c6db806082a7020433683e11dc208c401f819b06de4904a9f893d00fe24ac00b8b0b260a2c3ca8589d712fa36dc56140898406049c0b24081927a022403f892b002e19b4479815302ce02043ef89fb0d9a35dc3b094610ac619a2040c08900fe0554495801703360204636821f18ce20e4aa0408183361c6c324815302aa022403f88f30cda24ac284801703a6250404041d38e3619246128ef71855020633688f3130a020477b8af117de3bb471a416782aa022403f892b002e19b4479803f02cd054e03f815500a6022449580170cda23cc1ba815302cf066c55092e70c921c6c077944d1dda2bc4897894117090556044807f11e619b44958509002e1b9c49e8021023e05541ba8e070336555456c871b27062cea0aac07f127a047c0108941011224ac00b88f302ce27ea044c155033601fc49580170af61fcc402835f011230746108c2b2706309a044c92b0af61fcc1af880d100a05540cd871b00fe23cc3368509002e022410e81d309361ba437383ed12822044228868715e22bac57b8eed1b0e259459186490cf2344c06f80f122d215f40f98c07079a54e2374cbeb17ce4e0c5f841d383361c6c324807f1256005c09b80ef16160f440e983e71c1e045433c8a7314fa131c4d39099028a0124631435f8af620344028155033601fc33688f31aee250408f8d510dd21ccc76d835e8e67201438d86490d0e2bc477687331c6a2fd2399c68715ee25945788eed101a3b6c38d86491256005c10e8e35225a2f7a374c07f0af6201408f89411aee20343f98155033624ac00b8b1f183a2ff460d8be11856309c84880ad1d7a31222bdc15503361c6c03f892b002e25042bd86cd1aee24f487490e307961ba45fe8c1b18560d0476d821d29324bb424892428dd324f449586cd21c6005c2bfc087189115ee4a0913502aa066c38d807f11e619b44958509002e15ec49e86e90afe1fe439988119896313c9c18c548aff1c6c49e86e900fe24ac00b8c1d183630849c18751184e4b445348377043915ee0aa819b0e36192403f88f30cda24ac28480171aa2074c60e8bfd183630845f080490ea2229468a92d10af6038c2be8a7315d639444cc8aac8afb1d446c38a331a52138c37b8ddd02f515ee3a886490afe399c33c8c270a7615ea0e9c19b0e36192403f88f30cda24ac28480170afa1fe45f28c4f0ea238dc0e98a728ff31c6c324868715e22bac77689671b0e2c8c71a871b0c922fac5f38b57238a42646898493131d15f60cd892b002e19b44798405290a2a741af8afd09221b840188bea82ab01fc336892b002e00fc3ef80550fe608743fc894125da44d440881550502409c547850109e6401c435857d18522a741b18afd1d7a2f9493a8c4e902319b401f87f3226a01fc4a087f90fbe087402a892b002e1b343b09461127a016ca3687a7010e08941188bd70af91fe649e866d0fbe250410e807f00aa00fc49580170f4e1fe457e8ebd0e651fe63368a9d185101fe336892b0dc601fc3bdc93d1e76093a03fc93d125601fc10e80170ef6465c043477b8cda1fe4479892b0dc61dec03f8017043a204c78b47f991e619b449586e30ef601fc10e8509002e250497687f925ce30946158c1b18421ffc41c849111ca) (ReplayFast.packedGroup 6 0x194e262887a8c43194c53245e387ca0ddc23b434d80f601e436d93270f36178c9d5923d021d07be19781ef0c422c32079c2d1059603cc58685b5261e0d32341c4a329cd19a6421860c8ccb391462190ae8baf35d49238c3319d1168e0878da909cd16867db8e7288e747343778472871f1ed41c788f88b2f203c4cd457fa17e16043eb8211065b1f34908432986ee0ca41968d61085e165c1e442eb916a22bc17585d90c190d164f7834486fb0df46fb457daad21b02007c57d001e0dec46e457d8fea14b42be836f06f240a22bec00f11b90b5ea5b92fe841b0b1c16b400f801e1b5c29687392775003e106852d0e721fd43e4857d24c64be478f88db1c361a0c2d0800f020a053c7ee8a9720f1003e46d87f51c36083429687390f9215f493192f90d0616842bf80df15ce196432d810f00a23e3c87f85a5037e10d4312800f126a24ec201400f879621ac41b92b3111651a44a08017001e066c10e8bc51da2144c6108c1b16920d048a48b008b4314b443288bb020a29122bfc7f5172214b439c87f50f9209ec1409263021e39aa2bec52d021e09443e4457b906620bc584861b2551146e12587f725bd144e0438bfc8a1307b4a914505821e1a34348852901fe01f2273c10f174d127e047849e884f1e7470c8317182d104672f8a2c808f1e744368aff1602372c6b68e7715a21edc14d8e1f116a14040238f42874f14542868df5143e524431b43758e4618321afc8a7158e073626581cd09a50a5e365829686bb135443f8d38866f20fc2eb4025804a00a414d433583f6134a192c7210e3e55444368aff15fa2c0473b8db7142228f456890bf2326466c304895513c2296c3af86fb06d6435c2d688f50bf222b214bc55d0ff628c4797956902621af20b8c171014d0a3e4498daa850b201c29686d70c82093c2d2825500a10a0e6b881051735093e403852d0dae190499383a7148908669aa90f924664afa088c4eb2ad102b61c088f31256005c05686d902e224f45c290e3010e08740888a1718ad06de36c90e31256219c57d4171819206dc65280ad0db224ac00b88e702e23cec10c4171836e03244958017015a074c0cd8171043a42045488afd0062322c49e80cc842f27f44a74171815a03240b881d3033606dc59f8ca508a224ac00b88e711e610141bb8ea1049e24f41f58cb3019a20e4673821715b22bc45758dc70c9e259c57a8d871466122c2498f95121a0f0c05b8873022a252427186ab09d21f32127c0c9036e3294495801711ce08663328b8c836f24f40b8892b002e06dc043821d019202b41c088f3049e196c087821905a654aca4d8e5a849f24ac00b857f036f02b436c8f3b015a1b6449e892b002e03244799555019a2b642a383eb11ca074c0cd8ad30c9e06dc1bb824f006255442458ca924d60f043ce85a0849f066c10fcaff12ce39620dbc8e7043a06dc5488afc83a71cac273946f0cb63b3459a4171819224ac00b80ad11e630e47d98aeb1b0e074c49e8ffb1256005c775817115a5074e658892b002e032461c8fb315e2372c6538e87181d05c69bd80cc819302b436c90e3015a24f4228892b002e239c1c088f303a6021c10e81110192285c0b8821f049e2d0c60783cd06820204852883f05062bf45808b051b6e28f456889652b0222d47d191c70e42125424986a90d0254544d789c10eaa17e40fd8aff13fa39dc8c986550df64d040bd42839646140c5a4921f121a5454646874d03321042127c0ad1256005c49e8087043a23cc1c08111142e32ea10fc92b002e24f40b88087043a0444064845111ce1c5c993912f08ba1c1c16e8af115e62bac57b84930e9a1d446b68ad11b0e25940608cbb181e11441e68d630682395c2698c8d107e40bc30481f917e5074e056893d1256005c1c088f3196630340aa821d0222285c658415594fe2872088cb5f09cd02b6030803f18f602b40aa8061189a074c602892b002e31dc4738381049e2014405828f295a3edc4369227043e0ddc63e88370dce047c1f688dd26da46b427b84fd0221093e0308c77226a087c11dc93d18fd087e030892b002e0e04451824f295a31841bb938311ba01c463a41d380c231dc49e828f240a438a0aac06111e6479a060cb230a061bba056c92b00c2313447980ad0f5224f42f040ad9256018463c80ad18c21b8c3bd40ad80c224ac00b912f15d6361c63d803f18ee0e042b8893d18fe21b4aa8955f18ea254410e4081867e4f92030c94100c101fe3a8803c80c30204030807f1e12066a03fc08100fe24f4030811f0d9a02b4479866d1256142400b86490e3603045788af315d62bdc7768d6d15a2361c4b2815518ce314c6548bef0cee5134036850501c603b40e9919f194a512c2818b23243e2ed4a8641d39952314c633871b0c921b1c605922d07a601245878e63042227cc3e693e5176a273443a901a82ab1c6c324893d00fe23cc336892b0a1205546258ef718b1055603f893d010224ac00b86490e3605548cf86c703a62f9c6368c0310720d041e98e571556363443a8873251214543168a6b14da1bbc306849525e1074e38d8f0282ab23cc691955481831c6c040807f127a018408f80ad11e619b449585092402505421c89952ae24dacab44061815a24f4040807f1256005c33683e100c2323c6278c8918c6087c41c851303363cdc97e871b15e2)) (q (ReplayFast.packedGroup 6 0x4b746a18bd928aa15547e69183264e1cf412682c9246a20ba00ac0a711e624ac00b80a502162d445c28035043a05646088ca91966563c47587650f3a2d1c24d844109221b6407e8aff15fa2c1473b8db714222594a499287282a13349a5819b0bbe1c5c0fb80150d8e26d44f4820f10ee0afc3ea84170a9225520acc441092223ac57c840106823294265944b0589042e1f080fd814a029c4958017006a0874976946d016a2d441e586dd11d62ff460d8c250922100205ac0a711e624ac05692e6814b003c0db40a3927a033408f956f006a08744958017014e021c9768bfd183a306c1128c2b00920d0424884cb1456289c6b68d871cc63af4132886b1db2424202bc2cb085e10cc1bf94eb19f613e41704035806a3b344958057014d01c61be94bd123a098a02bc8f3002e066c01a83770db2250403880571c0e24f40518c53045a302c65480a507c22d440668c89238621ac5b691e50b324574a958d070aa102966548e0718a608b401a837711ba196405a40a3806a1b643f989a91c0e003c5cb86fc80af00d44a086d911e602b402b90e30146285c61440a3806a1b64871893d128206dc0cd801706ee0f8405187a701fa4c9c7e7825124760eac297877b230620dc0528b0b1976470c62b40fd86ee01ec5e540a5806a55bc64640a3806a0ddc30a859922ba15ec5bc4057806a2504056807111e6005c0cd8c2518a6329449e8ca900ae302c0518bc32ade499a051c035106e30e4735810f0b32345caba83291141015e49e8ca9194a005c9bd8057019a4e0c56c40718f5200d4479819b002e23b403880a501fa042c0ac893d014630445d28c2b25f608b601a883723ca30e20acc8f300e21ea44a0817102b224f497341a994aa26b20acc0a511e603f400b87a9127a00846598ad319760f843d48017006a0ddc735810f0b32132446c82650af6088c24593232a5656e41d5410b8f5200d44a086d91c0e24f40b892e7157e32ec993810a81fb029400b80710f5200d44a086d911e6066c476837711460b9441c80fd1c0e05c489892e7157e4c9c0858efb23aa361c0d4410b86ee3a842738249053d03f641c801705ca228c05280710f5200d44a086d911e6066c476866d01fa322c57c817122622cfc8e192e716da26a4735881d021e15c44898f9481fb20e43d4803512821b640cd88ed06ee02d45d2903b138e041c21c846704623efc9939350816b228c479819b11da00d41bb8795016a2db48f288dd2a56043ca4d85fa816b2d2457e8b011b6e2b447d98592814b3a2c01a40718f5200d44a086d9002e066c49e8c590b12381c03880cd0d6e01441164071806a1b6470388391282005c1bb8c4f0ea23b6c087828100e2306c5d28ba119ea40ea038c2810f5200d41c08c5723ca52ac1be403581fa00d40308159021601c41518c1e80e3042c05287df00e2203405a83e12a7e227c9828c3c854700d425e80ac82170294495801701fa00d40ac87df00e2203403085b71e6e02d40cd837711ba24f425e803500c230144748c7f05460f8460f85a90d66042c63c42a3806a23a40308c7f06062fa400b8c75180a23943718c610b5214d472f8a8516020a8c35043038ffe1fcc29a85a8814b24ac00b80fd006a05643ef88ab00e220340308c750b6e3cdc05a8c05033623a41bb83ed07ce237459c893d18fe0d042d491350fe631e418188390872106447c841d014a2bc22d4c061180a307c3598c790fe63a421f3c3ed125603f401a81590fbe22ac038880d00c231d405a8c05033623a41bb9241022a049cab988dd09fa13dc1f38881054e427c4168c7904ba20dc42692fb246a307a1f3c03500c231ec00b88e9256231fa0acc0fd006a01842d44071925603f401a80610fbe056462684a121420f9c2eb80711db5056649580fd006a01841bb893d115a0f84368811f116605642f048b381fa00d4366893d06ee018445588ad0da2047c63f80b5180a0f841a087df033623a446e880b227e409463c8e4f214d22b625e8c1f02e21adc86e807111b90f9e1f3803500c2437473d893f0bc122ae07e803500c231f2194c4ad0651203633591148fc713ec3f180d707910fae7b9807c816b02d407ec8f3014d03268b187c4816b24f405a40bf8a06138a05ac0bf006a01847a080b507d624ac2f08e071002381489a8f96817f00d40308f41016a438c01a8061189a1b8c49e80bf01fa307a05fc80d21c60fac89a86e3127a02fc06445518aa210ba453c21d18891d263a481568c3720cc417861b1de5227e1b783c517a24902310ccf706e23c14425877b105a03cc6f242df92660d9c310415b8256056cab48f2127b239120adc12b06ee40b4360856327b240841e48f2102b60b7c0c58fd491370f7c1b78fab1eaa477244bc28116ba55a46dc80f88efb49bc93546d399aa2a5c095877d0da522561b883df09623d546938c330785220e1b387ac90f709ec7cf8c351b7601d40808133277e4f42433c4a106ee3d44acf484787b60dbc1e0482baad2204e1699574902333b4480935c90170dbc4ca956905020b4c7cf8ef2900b18a443788ac8be3095c6c981c90be24dda3fcd4110d710446088917e8ef748e429787cb04a20ea45e347398d864eaa399cedb0fee2e5a282c7db0f4a305a0b5c6db07be05aa0cdc19b193d055e08781570a091ba607d809708051b1e087815709cd) (q (ReplayFast.packedGroup 6 0xdec23c82b324163c8a193c12b09d655a48bf8b6b188209dc1468513064e0cbc08084f91069144e09583e90789139e477891089bb0c841e44015802a1ba226cc0151545031e00a80c689af005459444b5802a522a24ec0151535126e00a873a886700547d241df802a077a20ec01520bd0b6e00a82da88330054a474411802a1362201c01529c50fb600a946887cf00549b043e1802a4a6a150c01505410e8e00a91b0866f00545c44329802a100a192c01518250c0e00a8b4a85fb005462d42e7802a330a170c01518dd0b1600a8c90857f005437542a3802a320214fc01518590a2e00a8bf6848b0054410423b802a32d2116c0151031089e00a8caa844b0054411421d802a206a0ecc13312bd074e37a86f903aa4b8a0ded09719ba2b8a0dbc10f012e139c2f7869282e31e7c4aa416f902a3bd20b6c815009e1b94925415989ee1f2a05ac015016a066c4748cc882ab0ddc00f84b50f1a39ac3ba84f70f96095c8eb903907462eaa0a9c37f0379047e41780f31059042e5dc8bba81fb1dbc7ab40cd84ca0df205ac045015a239c13f40ad802a3322053c2d1095a135a052c8ed0df5028e00a8cbc81271b7c5e74083928a00564a0801480c321b48d0405d85ce0a2a02ac005148500fe022819a806b01dc0818fb8802f02948964015814e0184479892b002e00d410e8015189a1244220805500ba307c01f893d05fa467c63f8c790d9a1b8c41c92e11b8e21ac5b680830b6d00fe05380611256005c01f8c7b0336024c36686e318ea00846304093814e0184479892b127a2a242f0405d80aa029c0308015189a05c402e85f317d101760538035043a24ac00b8539145220042208491026e0f3c26583331c0e3e5c7264055814e018400a8035043a31346028055183e24ac00b8539145244b411d4055802a029c0308c05006a087462684411256005c2488b2f11d623cc1c0805d0da231840498be907a6012449e8c7f08020d046968dcd18f2132c5158a29145a35b46db8ad11cc6370419b821118fa091402a89c903361c8434d4093927a047a02ec015014e01846028b2f189a00d410e88eb11e624ac00b8c7500ba0f2c1e98be90dce24f463f816d1f6e31f40448093007e31ec0cd85b71e6e02b2049c0a700c2005449e8c7f125600d410e8c4d0882005c248921b02a631e42db88391b8d01760538061002a301401a821d189a11044958017092223ac479805d17d2024c49e8c7f02da10041a08c6118f2132c3f98410812700540538061189a301402e83e118ea24ac01a821d002e124401f889f033604546df405d86de029c0308c75125600d410e8441002e1244475893d18fe10041a08c79099631f490d8689144e31ec511819a802b24f400a40218a8e286200ac6d9002a438c00a802100ba1b6405388f31256467c56d8a89019a499a010c0150db200d40108adb15124cac01a821d014e23cc49580170db200540108a89233e2e1456d819b092200c457e8db715fe259c479955514323964a27930d1949008600a802100bb127405a40218c1e005636c892b002e00d410e802100ba024c043801528da144c61480a30cb6476439586af24a6237411380ce81470d0458f892b002e1a6401a821d014e110424888eb03362d043a88031160a259426583cb227e42440518c26802b024c01a821d1256005c02e84910042005436c810b01fa26a43f98fb1289e28640cd410b8d321b644d4892b002e1fcc7d88b0a81fb16444958017006a0874053844109221b64475834113521fcc7d8819b0ea2193c0188b0512ca132c1e98b1717e202b643680a3864a557a049c0ad00ba008401a892b002e51b405186d9180e2ff432c809302e1028e01a821d014e01744958017004200540aa8c21023e354405140ad806a0874053805d088224ac00b849100421b642c8956f1352301c6478beb0fe60d041e98c8b0996029643682c480bb3164052805d0335029601086d91256005c01a821d0cb63ec40438c1b2a32467462b405d802a312c01086d91256005c02e8c4f0cb21b64053956f183602b4049c7f31e5e42ea02ec7a9006a087490a9383206a26a2010c0151256005c0538035043a03340498021014a313c5938c4b1802314c68f8839242a15ac26e8be5009201741f080fd06de4e4c2458b5d1b86037c08a857681fb00d410e80a711d624ac00b864f010a1d4450c8dbf0a7e045c08c8a4b0e0203f444e836925ad02960108093002a033401a821d014e23ac495801709221104052819b0216301c2008c8882171104248875100624b4c582883912ca2762052c035002a1b649954021802a033436c892b002e00d4010946d03b226a2049c09302163162049c0150db20f2c472881d019a00d410e892b002e024c052921481fb029c01a821d11d624ac00b887303a6066c6df864f0062292c57f83690f4228d2049c0150db20f2c472881d019a24ac00b8035043a024c28980a589ba2e92049c035043a029c220892b002e124436c83cb11ca207406688f307a627ec26e8bef17d620e46e3875100bb074c0cd40158db2029c479892b002e00d405280fd002a0f2c5a88b8502162be41e9809306de271c81d8107266e0bfc02e86968217126c1e98c10802b03f405286d9006a087405388eb11e624ac00b810b16a223945c28491002a243ca63891110d61d340b78ad30cb2) (ReplayFast.packedGroup 6 0x17942a8497d8a7a359c14e47158e2a196c58990f9036625ee8c7869492ef17042a84973855a0abc40a805292c316ec419495d84ae25745fd495f8e363e0a4a9c45f11b200443418b0d031e37924a8c18912963ca40c8494b8b8620b24a2c845047e1ed2381c2cb29d61a0c381956c92831704341489385a2224c417493f8caa3bc43d648e1849609d41be458f8d9e3104ab488e116890d461a884610596163a49ec20b125a1a0c49e846127cd24f6105880d126a16ec9ad85fd00f924d6aa5923d161a1b7c3868550925b1704155923d11d50ade43a82b691b3223446c4929925220b2289c20b0dca144a495c82d054e24a62dd807c92473924586491d9bea363c48bd5c120d118a631488731d3a2f0247fc79d10da402a1c7cdf51b6e0e3a2fec1890c7a071436f80f70a37170c0cd4513809e3e342fe851b2a16155c28946438dbe1c3a2f6c5ed0c8523ee027880f0c6a1b947c68fe31ec912ae3a8864f0a8e12aa47ac07d03121c3a475c80d0dbe23a62e088e78dfa1542472c46108c64eaa470c6cf1e5d237e2dd855091b3170441648cf8312066a460c6e10cb64fe2049c80f001e013c04948bba80a39ac88a9047085922ce2a5875e915b49e43fb94430f89108e373834f03362374482870d084522ae3d68a6e8a6f1c740b985370ced0d3e373834e8d7b1b2c35e489f87a624ec17e457d9e4215f244bc71722b61b9a44ad07d2a2e0f0a3d5c7ab25391af64078f072ad21af47a581308ad345fc12786c320ca450492986b9260215a431c879a88cb1da412786c320ca1a349298465222a3d62443cd3305c1087e17082c5059a087c5a442cd83221c3a115c8db2ad20b34a7a827d220204ac115485d8eda1ab43cd4823961a52dc88341ab83561ca2410c75129ed20761ef916e8b9b17344b9481b8d7e13ec2b4422b96f208ac19448198fe22dfa406c6e30dd201f2400c27b00e91ffea5d8d788fe7063c386843111b61c3a3f6c5250be91f8e3738e2889f313e489347df8e9a1c3a2f3c52b1f5510de29a870f0bce4c92163c37f161a1f4416384368e23378c3888b7e869f1b7c2a842798fee221c13c834f0fda232c2bb87c48f5710e421d8b59053d1e9e29387c48f2b10e4228890501591e3638b8676886f064421b45378a6e29ca086c46b1e9e374c08683ad07620f74727478186520f023bdc36f07be33541958ff102563c4444b47778ff6153a3b3c3d105151d8e2a89509033500ce14f83a300660c923b0c17316211d1e1e584ca85df152c28682ee8e77445430a46178992035c1e242cf814620dc14f836f111620bc30b92d9096e441c16787e311b9185e41b888b105e197c1b794010ede03f45868d1d0c2e41cc98a8b190fde0bd41dc83aa8a9f15745188916850b1bbc059426b8a9e292452687cd04d61312127c24f09822194761424f850a093c42e8b7a8e6f1c6c3248db7147a1eaa39ac7c50f96203c57347319b5604cc09886b90abe2c32397c649213a480216bce0105ad1c4e3fd836f17211a7e1408b908bf722bc2ec88b486031b2c620830116190cae7f8832b19a90c5e10386e90f35001e3ec8317182e001c4c74111988204421d3ce1f1cf255421a4c6e5009e167434f863b0c6a2b7c9aa85fa81531d44054402b80560e9a149c2930691017e031805e83a7235c0e9435d8fe20d72134c56304d1146646a8518829712840a546b78c321ada0eec1f703b9047e68b811e83ff0f7c0ff45f38ed217ca155c07705551bb6376878080371bb400d41978dda065a0cac6ed032919ae376866a8b931bb42e445c58dda17120cdc71303351c3e387819a8e5b54f40cd41918322066a0c3c187033516f62de819a8e571cdc0cd47038e06066a0c4c1890335063e0c7819a8e171c2c0cd47058e0a066a38ac73503351c463bb819a8e1b1d9c0cd46fd8ec6066a375c76103351ba6398819a8dcf1cbc0cd46e38e5a066a370c72b033517062e0819a8b87170c0cd45bb8b76066a36fd3c303351986330819a8cb7196c0cd46dd91e602d467346d991e602d447d42e391e602d471540a98c9e02a202fc05f05c50096012897a8307002c0c141d391a2074a1aec84b06b9138e21d86e085d723b4271402980520baa368c6491a29142e869850a82970f940a546cd91d247ca35bc6e514ed02fe47680be827b192409e40c191da030215ac6df05691abe1bb8baa83bb1d4c0ee46a1879e3e72331c64d1a2104b636b812c8c6f20247cc4045808a22522eec32f1799009e013863682ff04040bf43238bba0c8a2cdc3df11bd110e3318442831b06342cd40038006292a34dc8ed16450c4e1ef83128d1323b480946738056276a32ec02913491856620941e86f3129c6fd41d986f207622f1cc350bc50be63fd82f887f3200c1fc429187ba0a42307c029153d17ee1bb8ef28be719645ff45ef87b62e022f0c3dd2431175e2758fe089831b7c26045b78fea334a2d4c6cb12a5167e442949c8b331fd42cf45938cba2b822c8c7f725d507be1f481ee81e70b4c07945898e8e19ca2c2c8551f3515de27985848a27148434f43c7809e1b94044827b009e0f1a0f7c12b09d655a40f742b3809e200c15943b5a6860ed428945518e1a066a29cc71103350f1e1bd8803271e0acca79946483df09ec9c783c70202158c9e881ef0d8114d638a819a88f309cc1e342b384f6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xf7c44d847707861d0c42f86332ae616c43f643b5ab3e010c14083b51e4114f637586e7099319842a8448d906e08c4834443599aa04321dac3c102560ca21d3cdd905150c8626d889704b23f5a166c6df05990ace445882f0cbe276c8ed87f725462b9c216810122f50abe1bb9352855308c495f428382d21f7a13ec365110509764788177232908a62a485ab136506fe24691ae829f0a7c1e583cd07c240e209dc83b1c7d002600484e9129103260b48d1a816316e4416407192a2063c440406187d204fa00bc9251272005c030873f0d8619643468cd709e604048a0853d161a46fc07d827d029e12b481683b504ba0fb2030c017237e1b0c32c9141260209744ee873f0d1a037c745807100c218fc35c407184ba005c8df86c30cb245049808e8b13ba1cfc34680df0af61e6c030c74d05fa09fc14f828b114e23b41e78363087612446ef8396802f1cfc12e80610dae04ec064810f00e214b434b8861002e1304141958b00fa4d6431d82230162053c35b932e802f018436b873f00e214b434b8597001e0324087813b04ba0ca487f8f8f099206fc114843505fa09fc173829f04760c9400b88a680e30324087865b0c8a018412e827f05ce0a7c162822711da1d441598071114e0fb41b1824711fe08ea038c22704ba0b9c39f82a915fe372c05182af04760e9c7a9879d0a760994038837d07d20d2417ac2311e990ace16280c90cb609fc3a888ed044e097414f82e705fa0c0c087820f05160f3c15988a706c610ec248912928e63fbc57f8afd160a1e7c4fe8a1112ca1eb41ca84130996279419c90c88567089c162827f04ba0324087801f0cb61cfc03086d705522bfc6e580a30e920b4c34b85010a524d544828b13106e204495d823a855f09741408071048f0fa415940c98e7e018436b813b04ba4c2c346851f1db6229c1f682fd04fe0a7c162836311de10ec24880c9020a03ec02783e9025a091c19040c9853e037c14590ff079e0e5c4fc8d8700621f7c488406184ba19b418182fd04fe0b9c14f82c500c2236c32d810f11da1d4406488a706c610ec2489129236a2bfc57e832513fa28441398411082605e415c822f0462092c1138fef1a1a0e6c4a683cf131a47ba064c10f0cb6236c162825d053e0b9c17082fd0e7e0aa457f8b051cee25940cd82f50db60abc19283a3068217ac11d824510da151c2558bc30fb60454051883704ca03241e445eb821e236c5cb82810ee61e549ac84cb0f82122c5e442f5858a0b8412e87330e2a08ea0cdc65b058a0b9c170822703360bd411d8547074d0bd632d810f05522bfc4b3875111b619145cb8281044a0fa47d4938f095e0454355853b06aa028a154c75111da2d247ca8b6c8337043c00f82c50cb6236c17382e1270608ec5cb8281044a185c1548da30145018612e827f05fa1cfc76d82f5114e1244162829f05ce0b840308751270628648da823b0a7649e41924061914e124414f843b11de0b1417382e10bd62bfc57e8b0514222594208912d02d20c940cd870f23b61d3493c8061047517ae24888ef05ce3af44888b6d10da1d3442890f9047625dc45688ba85eb0bf4453849104ba0a7c21d88ef06c60b1439f82f50db644cc3468105231e1d8c0188afd014628446768b9e85eb089c12e82fd114e124414f843b11de0d8c16282e705c20a2c1e782f50c9e28640188fef130e51cc042853f160a1e8426c8965235d0bd612e82f512f617aa38ad3830e291dce3de8282855f043c46d83e904e6092c1e093590ee6482c14187bd055d1c5639f898121f224144f581891ae111fe09382bc85eb1cfc12e871513de11fc67682f513fe1a549f889a893df06fc0da8695231e066a38ac73f1416463c38a89ee94171d8ca90855092f71cfc12e878712f627aa4ffd18f106527ee375865b232215423a4d0ff13f606fc2368f8f0e9127ee589863d00ee1d222f5c73f0cb61a3498590ff0bd527ceaba85c492f7154487f897a93df4fc438749eb8cb61c3c2f593f093031cfc4c0935493bb196c39f91bf0dd626a687f870e934b0f744d24985899613340fb898491cf171441a48118c2217144918201038a01cc0f38f208c2341cc5d145eb8336412c387458991a2235c37c457b8bd618421d2c5bd11cd097617e80a304ba11ac48189eb102224947d58903119a1624294846b120211f423d836f12721b5c09686c70d2e3fdc1d28617210a0a042bd48cd820e26a2408c925114e09fc248893910220b1417382e11cd6196c6df9383022a08ec6d889dc90230dbc32c88cd237d097605182fd04ba1cfc49c89250dae241458990f905ce09fc3639519106e215c084801f1766196c32c8811064a393c16291c3178621ac11d883520e6171212ecbaf0516028c1b782fd05c224e4173873f124a241458990f904fe216442b8109237e0ec41d682c504620f74192822504ba2c3c00f89d526522e746c3865b2aa208ea4f5cfab08d63f6c42f852f17061a524efc5a300f927761128b9693b7197c445925093b33a8493e83b093931964a0649c186de092419049ad892236fa4d4c52916e526961b788dd13471964087825f133f09cc264432184e604fc1e282ad03d60c8425d499b8f3a21bc6c149999dd2405a399c733021e0ca44cac281099126160fc87269303196c4c090ff03361c3c2f293f09303196c34886950f0e) (ReplayFast.packedGroup 6 0x561c23e847b0b764c64491870d0a724b0420f8f20816321442f5803114322bfc5808b050a763bb4568896506420a7c0588e510e2e1e5493c900d064902c642885010ae643d475a8ae713320c92025c01705460b9c13f82e105fa0c0c0518433044e012c089848b092a124424988a706ee3dd426d87ed021a23b414f80b1047621b409d886d0c9223b40c288ff0ada1d5438e8284830b1e741b283671412387455a8df51b1e06aa09dc79d1d2e33cc2a2854106ca0d9c26c41138096089c00b82a308660b9c13f82e105fa0c0c0518113047621b409d829f05421b9c33086eb0e1e05a47e188a7030a0642150c79d10da23b4324890f15fe2c045828dcb1dda39dc51a8ad112ca35245d48367071a08f452c867c83231b9c330853d0fda1bac38789770b8611b4165818f161a06441bf842f065e549209dc227022608ec3ce82e704fe21b40258017054610cc17082fd0606028c150873f114e243c57f8b051b9639dc4b292bb1a9204ec5d48e1f133620dc41e8231042209942a088250c9228d41b58ff1295e1eb414583cb0d0210fc4c242a186e211ac0c282019c52136c165861a830b21b441b885925761fb455388ed1b49044e0258227002e0a8c219827f05fa028c089873f114e061414f836308760a8410083ec854310ec1b186e70cc21bac3878169294e284c4fe8b151c2e0a76192824d864e0a2a100c29f0c920c9c14580ef079e3d720adc15b120a136c3a1878504022374ab4801f1f8e0b244f9420191b61fe20c2c04b002e0a8c21982e705c20bf40c28e6b2ad20a047f8828b037210e423e82fb176608941928a310682227c024853b145e132a0dcd569120a136c3a2824d25090616051804b10b233b442b84db08fa39ac1b79569030a0a041128f9f0fd61fa42f686b10d5a0dcc100879a830b2374ab4827504923e7c11783b1246a17b4413936503722174150415b8dce198429e86eb104a3eec38785c3030e33b2089c0a30096202c058c01706ee02e40c2829d0022345c08f8c412ad210c40ad935508de044c05886f2817312b46b3888d0aca19947cf404b844e005c151843305ce09fc17082fd0606028c16286470096122c24a84910926229c1bb8f7509b6043414f80b9047621b43ce8ebb24ca2ad448482219bea363c53281ab9362352205cc6470e9223b43a880850dde06140d58b4910d620b48ed80b924a106ae57f813d1b963bb43998ad4830b0ddc6768d0b1ea210c42178181030a209c1688b0d0ac21f9c05cc2a11f520892025c01705460b841628647044e10cc173827f060623cc025823b10da2a6475d92cd156a20f441d8d8f1ca206ac33d404b802e0a8c17082c50c8e089c21982e704fe0bf418180a3091a1cfc453804b006226b43a88a1915fe14dc29f8dcb1dda19ec39980b904420a7c57a87628443229c16282a3135a191c0188aff1dda19ec05c80df1ca21c5c1138733160a25946e58a190a7e04541108905087239ac6d8836f0cd60c945ae83410e8d08861c0883712021ecc83487a10462103c32e83b307960ba2025c01701460b8413f82e7054610cc11382c5091a229c441829f07da00040258221084611fa110c04b002e0b8413f82a3058a1234110842391b6040488a85c30845012e025801705c209fc15182c5091a0a7c3738ced036a146c23f82208a37236c28d81008097005c170827f05460b1424682fd009615ea23fc2fd07960f3c9c78f2308fe0a2a110c8a705fa0a7c21d8363058a3dac145827b07d24e3c23f83c08097229c14f83630dce1cfc323830311e620dc6768b690f421e7c02590690d922a9c0748d870f9a243c35b82b68097191c39f88a7053e0d8c5b4879f0f4210ec11f804b123a0e4457e867b121e1adc90f8a73056e35ec4f1822080970664453829f06c6191c1818f6b0516081c45d862b1eba037c07481c50f9a05a44b584110096160c50948bb804e1ca483f48838dce005c17082e7054610cc11382c5091a229c39f82fd110610e44808fab08fa11ec46c85bb12c218ccaa582b910d62c3475e870d15fa14e45088169082d220e44182251cd6225e5ca86de91073ab473582490dbd12363238303091a0a7c3a488ed00621d4450c8aff027a14fc6e58eed12ce2bd433d8733218a1d8e3af8ad48e931b9c3b187490e1a1bf49848633161a11bc0c482d109de20d42e1837e891b191c1b8846b110600c457f8dcb1dda394433d871701be241424683b0910711ac1b886e70ec62c4c38686fd031231aa430c6cf29761494416954b294648f467e8c410c3e1afa412c6e70a7a16ecac3480b88d6202a3bec36f07ba095c3be48118cc214f42e190ba86430c8471447ed89b61bac330853d0e1e16ec3efc18900f90a76447888d112a2c3414e8329026638e2086c37708d604347aa8b128e93223c44687730e911ef6059899c8ee71c3458643a1ab3e3ad41d0825a8e4f2674393883d03b7076c45a47638dce1d2498486168e93223c4468b0d031e14e42dd882526ad1cfe47792bc8e2b02cc38a47338c92411238ac62d0e4e22da35bc75b1e3644a495e463fa77236c40f582bc8c6733b449446178dce185c2dd85c326aa01f416681890c7908ae41595690456228468b46179a760d3a2f5c851125a1b9c2bd89350b764d522d5c6eb0dce198429e870f0b7606249aa8b128af71b9c482454986de)) (q (ReplayFast.packedGroup 6 0x432c10890bf1c22372ca4886470a22052420e849506ce1f344e6826d068207d209cc2c5004a030c032829f002e089c051804b0e920bf415182c50c8e2bf44768511040204f409b87cf15fe35b41738571027202341238325068208f4877829b04de01344b689d2827b0b143a888ed15fe259c4fe8eed05460a2c84c813d01de371408b81410ce5080617e83cf07460bec1454139960a25945808ad115fe259c16282a305ce0bf41818571027212548fa828b048e0c941a091c3034a080209cc57106060bf417382c50ea223b409c82a28423124c19c81a5115e080641e81da82732c045688aff1dda1ccc09e872680cb0a7c00b82a30c8e089c17382fd0606028c0258b490e9208ec3ce813907960f3c1d1828b064a1b94027808900ca17dc3ac90cb0a9a359c5868abb051a28e435140658096028c5a483cb0dca013c044821107461d243738a8b0ae2005c0328ab51c3a384429d8265182e0d2410784830dbe0d3c46786fd19da528a032ca8b169237d46fc820111a20192108c6e5060e445c586874d0c6a170418b834f19da204a032d4910796023c377821b13a629ac032844f01e218b41cd8231046e368c13686df1c2239dc56788b50666130c156891504ee1d344bb8b0c8403487c0a4413996921d2411d879d0c8e04e43ac854d1dc504e61818b490e9208ec10088d10ae223cc1158a29156a2b3470883770272124c19c920d034a11340ed413991a22a2c5a485710dde0b7c48a848b1eea08445588a0320b602cc72b88af0272305a108c6ef14d61e7437385712922086c03281990c5a33b403e88b50c7616ec2fa83410a02305c10887b685bf1bbc468890905be02c43de806714f2349410d42dfa0b636548a8422b8f3a2a2c5a48df51b1e37e4a48905b04360ce40ed8acf1cee42fc115851510761eca115c7291a26260a0edc5fb03b5086e38086ef0c1a02cc28a92ba84031e745458b490c8e487c5e086ef0de2052455a8acd217e09f44fb8a7313f2416c3de41498e022974378879d0c8e37d42888a6505be09f42869171136d030e012801705460b14323822705ce0c0c20280a30702080411588ed0ea22bfc58089671cee2b440a4823b1c2242fc47f821b06da030c84c42a192661c040628a5d0cdd052617382fd009604ec41b8e57064a04364018148804b005c162822705ce1014051804b10d621b4439887504761d2498484db021a0a8414f8025050b0e8c7448324804b0a8c162864715fe23b414f8af5160a25944b38d6d1b960b9c436823b10ea21ac17e8571050a12548fa8e89064a0d0411e91ab034a43bc01289cb04dd0a165808ad115fa28f457f8eed058a1d4447682e70546191c17e83030ae204f414242fb848e0c92150c04b01460b1443582e710da21cc43a823b0e924c2426d810d16022b4457e8a3d15fe259c77680170546089c17e857108d62c4c0cc846b0ea2191c1818405050a47d47aa828a850b23b443a8873056e1bbc6ee80b10a2a1c642e8819d0cf904363a888ed0476005c1518647044e0b9c17e85710d3600c4175808f0dde122c4e9896906ee0434744829f064a0d0411e83cd050a275c80d90ef009a099409b8780850b0c0c6fa8df90a2247ac44e91e109b109362dd85f4845708044768371121e122c7ba84db021907d645a85fb03e9080623586e70fc60804589882703125622100c46b06e21b9c3f18b1310b2062430b84ef1ef21bf458641ab8cc2338a0c8c36906d60cb20c2c365182d056e1b88434827312fc90740b194d61c52025c01701460bf413f82e70546012c058823b10da04e4162815b1ffa229c1228ebd15fe27f40c2829f06c610ec70b824c830b02c4173827f047621b417e815b114e3af457f8eed0096005c0518ffd048a04e416288510546209412b864921ea1404a5d882d0bba06143c690f8830b214423d931909d61df20adc01701460bf413f804b016204e416282e7047621b442885eb11da04ec14f818502b62bfc487848b04563b6a0c2c85109b6240c3c8878505960aac30d809111b61ae20adceed054617ac324885121f24d540ad850110c246a4145415b90a243d43e28245049656b209dc37108d6080209cc2e7047621b417088510546191c9c185470bd615ec39f8ffd114e10e40428eb9048a124475e875b050e3c6457f8afd1cee2844adf87db08260c3c60b40b18146012c00b82e704fe0bf405881391ffa1fdc192834107da1cfc428813b2976061487c879102b50616aa5882d111a2c3443588a7092210e423d931903b20f2c8f184ca8277214487a93691e8e0e8426d90f88273005c405813b297604e42458377076904ee4288833055648f426d959f084243e209cc5eb10a243d43e28eb5151a2b9caba882f0fc204e43a187910886171209cc85121ea3ad45739575053e0bf419283cd068208c487c879508da4e041d08361265e0ed2058c0a30096214413f82fd002e02c42458491114e17ac76d83770cd63dd426d90f91c524d5409c94bb0a4a20b406b888d079222b43f09263257d04e675a83b681630a8c17082c50c8e2144173827f01623ff43fb83ed064a0d040898031143236fc57f8b01160a04547768d6d14a62b444b2813b1ca219ec38b80df21f210e426784cb02720f2c3cc828a82770c941a088510a0215cc9b488b520e221ac14592f70a91044e37388d90af6) (ReplayFast.packedGroup 6 0x28c428806705fa09fc17382a3114e08ec39f849110da243c57f8b01160a27f4568896501660fb414f880f0f563c1c95f87c50516095429086e5009e4b6cab980f702c502ce42883cb011a0c941e98341051622d444d862500f21d0c2958b1321ea4da42fa8439075216e4267957303e60572046c80f04ae3a545ac4001804a012c00b82fd04fe0b9c15182c50c8e00ac45384910146019c11d886d1d7a2bfc57e8b01160a27f45688965011a02cc14f843b06c600046868ff91f8647f40bc8580816721b4453849106061ea44798291064a0d045e181a50bf647ec4bf408d90a2229c373857b00be10e47d5829f011a0fb2015c01705460b1432382e704fe0bf418180250f52012c2b888f3014621442f5802b023a04ec3a8823b064a0a7c01a886d2aa20d045e18aff15fa3a6c4fe8e77147a176485f81390c5a17dc2fc88a1014a05a46b040678166019a09cca6d14de299c13e901d10910476428880f1e560862059c8510fea44f495f852b0a4224dc28e85c4811b343440782a880cf1b9c428805f0af61fd489e92bf0966148449b81bb0202237436f87051462161c2bb879a80bf18ec295824c806b2144984882f09b61cd424490f880570094428813b00961fd489e92bf0a5614849aa821906fe2b9c30d4025809615c400b80a3004a1a64365830305fa09fc17382a3044e00ac032823b10da1e74023829f0166019c4768649114e3af457f8b011b9639dc51a8ad11c22099402f8ff1027200d2023c2fd079e0e8c14e402b844e005c15182e704fe0bf4181804b0146009436586990ae2019411d886d0f3a00ac39f88a71d7a2bfc57e8b011b9639dc5688e1f1c2214ec132805f022619247fc8a35053e3fc401a8287068208740288f33116900d61b5864910da3af457f8e771c22387c582896516022b4457e8a3d1b96296409e402b844e019411d879d05460b9c1818571080a16ac476864900ce0a7c0158a3511fe27dc5678aff0eaa1d5c55389f9243e416c023402b91da1e744368365006a0474015823d1b3900d61b383650c9223b41818325064e0a2c07780351c222ad455c8e771bea363c5808acf0d36140c90f804709b21c74046403586ce0d94324886d02b62bfc57e8b01160a372c7768e77147a2b444b294911c3e29640a4867d006a305c3ab8a5e82b723b434d8503243e305a033c37700ca1b2c235815b00ce359c507876915061ae409583bb2ad218741d6413d829204f43ab81770285052647687550c021bd209ec36b06d2305c135833909d2076c0b985888227198437586b881671984375853d0d76170c88a813080cb0194059888f1881030e2ae87ee8167019424b8df080cf056c03384ad18810236286867c80cf0ddc0ad84af095a2c3454186350ab204ac1dd86230602120c0ef40658aba391488395691882338a012c02504fd011e377821b00ce02c201ac339241a113c0ed40258146012c2b88017004a1cfc18182fd05ce0a8c11382c5114e191c01a8ebd15fe2bf45808e7715a2011c1e5806507da0c941a083d31cae22d42fd828b106e023411d879d217e464c8658a650c5a0dac455408d86de39ac089866b16ba03e47fb84fd08f624dc1d5406585ce3af45808ad115fe39dc6e58afd044e0c0c2b8828700ca08ec3ce8e11217e017c8658a651ff20da41b5875f102e270c53589d3048209b46a383391a5d0196401827b06f62e42023c2e705fa009445380351d7a2c144b28b0115a20b1400b82a30c8e089c181873f009615c40328047011a0842032c2e7114e3af4582896516022b4457e8a3d0922089c181873f064a0d0472b88b50996069441b883d0872076c2bd89050eb217e46ab404785ce0bf475e8b0512ca2bfc73b8afd058a0a8c323822706060a1c023823b0f3a384485f819114c9011e14389671dda372c17e8491058a0a8c1738303100609ec12387eb03ea14ec89d87590e021bbc0324035858a0b9c17e80250146012c00b886b10da21cc43a823b008e2bfc5808b0515a2259405983cb050a0a7c7448e6b064a0f4c145803519da4cc441681131c9e13f433580f9111102ce4b38eed05fa229c24882c5002e0a8c11382e7060615c474483ed064a0dbc1a084cb034a10e405981f507be00d41d58e4f266102ce37780b10166454c45b404781460b9c436823b10d60bf44538491009600c437380c3050a0a7c023847d1d123d54192813987a60a2a061c2e710ea21cc17e86b70de20e4c45391290e9a1244018886d10d61b9c051823b05ce0bf40258e8907da0c94735836f008e0d0436f847d041e3914140826f0fd20cdc2c5879b03e65634a3384d1046228ac6b690ee80cb271432391510166268403385150f6619ec3dd87a1113a03a4120404799da18cc03d9586804b028c0258571002e0c0c17e82e70546089c1628647004a030c14f806515fe2bf45808b051b9639dc5688965027208ec3ce8e1d1c2242fc865853b04ca08ac108814911da144420e813d06ce1b943e689cd04da0d0411e804684570a7c11382fd002e0f2c1e783a305160c94027834915be140424187b3106e20ca0a4c303058a39dc11d82fd053e1e7486582e71c22099470e853b1b9652444b389fd002e0a8c2b882110292234482d821b03b60ccc1a0832503ea0fa4027834905ea0ab20fac2a3058a191c1d34149860639dc162823b0f3a))) (q (q (ReplayFast.packedGroup 6 0x115c11f8d5880b302d438082b714ae2a4a026c001015a0a7c41c80590606031c5788eed13fa0134453849d1a9e037c077828b024625c48d18e510589013600080ad01d6013419284392759048e05a87250e4627f47768dcb1072353c76889710ce2058c2a940c7800202d405688392a7623e4453843900990166324871b25fa55045788dcb1dda016433b850d12e235643da84570f42009a054c001044e02b401782e705460a7c18180b51b6e45b441c88f7015e37d40918df91b1e0a1428c8162809b028c76d86df1ea20b4c308932e808f011c051402f844e00bc11d879d05460a7c02682e10936090449780a9018e19143238649058a1bac8bf826985160f3c13340c7816a570a054c00104761e740568303114609fc054864d0c96031c13482370f5a09b411f82df0e461a02136c4590e4a29ea134cd891a91031e00088a3060602b413f80a90c92191c16286eb0c8a03bc14580c7205902a605a879d015215b414789f716d209a45288ab50e462a9c42280e916c2352411b826c84831e741518295048224bc13f429591ae0e141c38d9a848300043ce82a311ae02a455a8b6114a202b418188a3048240ac33d884510863bb44b7826792860bf2120c001016a0d9c1b288d70f3a0a8c056830301e20e341c5842922be1c8c57885db04d90136497802f04760a8c14f822704fe09041e5829b009a19143238649058a1b2c37591410226093481685550ab20a2c0988b0d079e440425382fc809b000405a879d053e02b44fb8aa7128a000405a80ad05461e744fb8a7300b227e45758aa714ca2ad44eb8571053e228c026826912860b6c3d888f8809b00043ce80ad060603c407780e9072218343db896b13e2281c33a8673009a44bc1ec957b04ce0d1c14a429b8476000405a8383070e0e141b3836511ae1e7415180ad1b360a6c3398845218e11d214dc001016a235c1c3829b0159090601782a304fe08ec113824105390b7e32688b10ce6182433f8d971e690a76000829f015a0a7400080b5015a1e7417a829f05520c0c4a182fd05b60b7c326864b0d021eb41858237156a2bf41ca8bad13fa25ba17ac7230dfd0b7e05a879d14ca27dc51a8ab515fa2a9c575894f175a3cd44ac42a9816a116439280f122b10906000827f053e089c0568241053b2114146c457047e3c52120c001016a089c11d879d015a0a7c46b828515fa09fc55a8bad06ce0d94146830312860bf4120850d0a2a19cc013896f0e4a1092120c001044e0a7c11d879d12860bf41b280ad0606090437f912f1356255a120c7170e361bac1208220853702bc3928e2c851f116439280f113d90a3600080b5058a191c13f823b0f3a02b41819093050a2a0455a8afd0a1e0a34377828f083a27dc5788aa70bb602bc79a8608851f191c3ce830306ca0d9c49984d90d4e109c286898f047a2adc6e2428d816a21e4a6b4285816a37d46c78db7061629942ed80af06ce19cc54a867a822304ac8a6811084db01a43048a710ebe18bc28385410af101c60c48e6100e1088633086eb0d9619043cd870f12863bf2054c0b5044100be49782a3053e089c01780a90eee000405a86cf015a0c0c0f7812b064a3edc1268e730e360cc417e40a985460a7c11380a3015221fc3fe83251286000405a80ad06060bf497d8331106e1c6c13540a98002028c162827f0546089c056826d050a1c6c054428590fe09b460c8fd084df1bac330917e84d723644a5856702023914135426d90fe1fec7e884ed0aae0a04080826b8dbe2372126c6eb0cc21aea0a0c3e912860f1a017c92f02820a8c14580a300024234170829f044e02b43fe824d064a229c1e8802f06c6111c4698e7484d302d48f442638aa2170c16641ab8dd606aa126c87f0ffa3b6c153956904c60a041be41418002250c18182fd015a089c14f82a3051609fc162845112ea0f3c07788a7028220dc05187fd10fe3b6c1928d171cca1b7c5008d9f23fd050605a80ef079e11447d991a515e20d941b38eed13fa38dc6e281410e4a19ca05ac0b5000324ec000408795fa021a123c6d70b4909063309074845730d444a42198e061704155421189f2233a0efc32b0fba3fc20eccc3508ed0236ab4808d03b253f20ddc11516a906e63f2857c834b170c29a419d92ee1c3c0c78b0c832319842e1826909fd05de1fd851282c719ec56a80e91299021e47684bd0ea2143c0188319091628846dd808682b717942e24001924a00020acc77f051e1afa09ec6cf051504ee74687b481a3561412b815901a104e61ee892681631434339875f067e10f40e680b0823b21fc97f40c38c92363c06140f784ee0f12061ca3d0cf206740a140b38d3e1b7a046d5690502391406187e90d6a36c4112400192720002033c37712f9012e28686730f5a255438e8037028500d619d860c8057045434440258e1a264a00bc18f0e1a1c3a000c04b004a000401580a310a2019c00b803507d9005e42880671022203c08e801680cf023401580671cd655a40dc85e726d100ae36587f51e5e040401540679136166c42f852b26d1005e95f86bd002e24dc2aa85591e26171201ac0351612019ca3c8edb10562282033c11d0bd62144365806721f23d4426d87452ad2015a033d35508de14ac1db801b1ba100ae3fa855d1462567a00bc90524661f1a000c0250096005c00083cb0056) (ReplayFast.packedGroup 6 0x8dc00040c3914e09fc0568717264e1b6422b884f05962bc4575886b10ee21e441883851b0e28cc2d38367079a0cba000c287058a00bc18180ad044e0a7c17e82db114603cc45380a303ae193c3a8837704761e74061828b0002055c170854707223b941b98ed7090a0612000c3a11b8e2bc42458dcb00024d443d941578c82075c1bb883702ae027c257850900021a5c28f85290b8a48f4087818b01b9055e40a8641106e220468b88cb06a6055a061c02f060602b4113829f05fa0b6c45180f3114e028c0eb823b0f3a05bc17080a7106e39841d0828d0332030c57840a786ee00bc05384af024e080c9ed844f03d2047c136c8bf0f35029e44080a7161a20b4136918f200509b615383ea82df190440a804f02de0ad47f194e0829b1b642068af115d60d941b389fd22be28cc0a6839c846f1b6c36b839305160b8424285471dca3b5c1b9818590f206120ebc65b0dc2060600b807111d218c208bc303015a089c14f827f00120bf416d88a301e6229c745802e81e70d8c002849114522bf427391c7068e2acc0e78abd061a08f411f834481c309b425084ff0abe0a92004c009014501662508d0280131444162827f053e00bc4a18419046e070c056822705ce20e40758325047a3c5421c8405060612841bb93cf085e05a416582c301e6485c14580090b960e2c03e818129f9002641c8f1508b2193c146860d0c121a040048059129a045c07089790731016683583868013193c3a8883911aa09f43da8aa71bea361c2638a33159a12fc018831900b200240eb41c38cb61b8400b88e903862c3211bc0ad044e0a7c13f851112860b9c41c828d08320b14181802f114e0fb41b1953b000a111c5788aeb15fa3c546bd84bf046e07943278031070a218c44e89e302f2106a0f2c65b0dc223a41fc8c3503ca12d46dd88012582146a288c0a3005e250c20c8e8b10f60fb2287c75709cd142e3fe80a283870b4451285c3038513fe1bb93eb06f2545a061cdcb21fa1ed43d98681046e141c32a827d070902d605a80c2809702d402544f9816a257a004c0b5001113ae05a85cc89d302d449f438f816a0e3a150c0b50541136e05a862889af02d46b444d1816a1cba261c0b50e6d12fe05a8bc08003000482044b5800254aa252c0010949100605a8400896702d42e74293816a0a4a253c0010eb9127605a9014892f02d4564448d816a143a244c0b50f5d121e05a8764890b02d4452448380024cda240c0b51f7d103605a840c88ff02d478d447d816a487a0a6c0b5029911ee05a86b288eb02d497d446f8002135a236c0b525ad11ae05a861288af000425a4319816a0c62228c001287d113e00092b4889b02d42b64443816a45b221ec0b522b110ee0008fa6886b00045d84433816a4252218c0b51f29109605a8f2c884702d4acc441d816a1072210c00122ed107e000942c815f02d4057441980021062208c0b50821106e05a90d6882f0004a4444158002121a0ebc0b503ad104e05a92e887a302d496343cd816a25221cfc0b5073d0f1e05a8e98876f02d492b43b5816a3ae21d9c0b5249d0eb605a9226875302d48cc43a7816a2bd2042c0b50109050e05a8142874302d46724395816a244a1c9c0b521250e4605a8eee871b02d46f4438b80022dd21c3c0b513e90e1605a8a34870702d44fb437b816a3cc21bac0b51ded0dce05a8e6e86c30004704434f816a295a1a4c0b512190d1e05a890e81070004041433f816a1bda19dc0b50de90ce605a86f8866f02d437d4331816a1052197c0b5122102b600080ac865b02d420d4321816a105a187c00109010c2e0008484860f02d447b42fb816a23e214dc8450cd1067637082df033a170c2dd82d105350b7e32d86e10aa10ade2589439239d0a7605a8aec85370dfc7a440a79102029a136c6c306ee0de4136429584f640e41f486ae850b2ee407e426ba3b61fba0f2c8d9186a36ec400851b04d60794a7e426d98823b02130c8d91151091e0e287890e1d090643f826a83e302d42638d870c9e1d445a48d290a1e0c6432941638ff6190412340f181f61a5a063c87f0c821fec130404d8e5a07c2017c001005e089c026841905ce000405a80ad054600fc38d823b0f3a20e414f925711ee2bc46e58eed1bc225c400080ad007e47fc151404d809a03c449880c701e3000405a8227015a00bc173883905460a7c17e82db04021b7424d8af11f7e372c776839121821eca063c00104fe089c056802f05ce20e4151829f018e2bc46e58eed01e2090413688d30c8e1ecc0b182c484db0a8c11383f905c2126c48b424187960fb4055837711ba0a0436f40f18002089c14f82a3005e0b9c13f80c715e23bb46e580ad1072192438d80f107f20b8424d9069072219f2078c00104fe0f2c173829f015a0c0c19283ed007a0f447078751051604ac16240c7800202b441c92fd018d013600080b5015a089c14f802f05ce0a8c02680a31262222c17e86b3064a02a600080b5015a00fc38d8e8900ba0b8497482c4809b000413f8227015a00bc173883905460a7c18180a914522b3457e804d05fa0b6c36e8f1515e208dc11f8dcb1dda03c405a921f039e0162078c8e304821c9407882a90cfa0d9c28687cc84830dd412041cf816a073a120c60d0a161454074867c809b089c151802f009a0b9a0b1c9e709350136026827e8247)) (q (ReplayFast.packedGroup 6 0x12bc011404381aa0024048806f016e12bc02140d580120244012806f016e016c14f8117114d016e3b6809d0fe21ddc36782030252163c35f941300b63edc111815f25fe2f540e0826c816f00243f88a75296e2c343bc87d121f628fc889842b00121fc405b885b0a6240a205bc0090fe2232c2bb8eb280df1fc432c86c31e5e02dc3b686bb03c204bc87087f1209e01bc46140b78fe229d43e8959f0fe229d43e894b70d863cbc32c80cf01aa0ffc83286bb0f060b02048c02500120494056829f04fe08ec4a182fd05b6028c4258091058a1d4432780b705461c6c7b78687020b21ac575882d1466169c19d40b785fa02b414f827f058a193c3a8884b05b6101412782e10a8e02dc082828b1cb20e4c50c8a8112ce124c6fc8a3d15fe4d045a483cd10d6440a082c4af013e0ddc05682db0db6080c09393db020a113c0f4811f069a21ac03e845705561c5c2c985c4816f0b1412782e10a8e193c3a8884b228a10140be8881161a4c9c68b882d0bee043c2d385bf0c3202dc10f8e59143221e45408a3d079902464259145015a310474582a30d0e2bc477681a30122053436791ff01de0a2a048d14511022c3468b882d105602442df93c48347212c403912506b23b6c29095691056171491e40d387aa0d2200cc8070c821b940b68019009e0fa430f860701a601f410388fa831f0ddc8a08133095e1654ab4417d91020a9a0a6c09f0eda4504099881a824b009400480ad06060a7c13f823b114e0d8c002844714522bf44a1830f05fa05f424891290d363af4151803113722acc9ee84cb05d2028c16280df0462068c1998abd0c12212c1ff83050e3e0ae48c64117854602b450d828a80df1d046a0404d8cb211942b44025801200943f8804d0472250c08b809f0e1a063c1bb82191ace05347428247101a0842026c025015a0a7c453800504fe01bc14581cf009a002411b809f15fa0d8c18187f112860bf42488ebd156621ac1188da10fcd0136056829f114e0c0c00481250d860a8c4ba804d05f90496330914080df0024012829f039e071c05688a7000a2bf4514836304fe1fc409b812500de0b141518647051e250c17e8491238e44a413e8ebc846f02b44538005145209fc3f88641046e1c5c406894305fa11bc24891c710d60ccc8b94237801e0a8c0d5827f015a08dc14584e304cd073e056829f114e001457e8a29088e0d8c13f83030012009413c825b0e2e1b84151894305fa11bc1548491039e471c894897504fb4f7455e927284b70094a5b80090fe24b6458680090fe218e453a86fd0fd2426c92887e7050214e42b081870582096c6a04279a96e1fc49d142378c8202b40028afd145209fc4a186e505fa124489493dd0e9a2c6a108c18f0e1a1fc400b85390dbe13f41ac9325109623840634117846e08e43f894b7022e091c10886e10dd2203443282c3061a2c32123c7f1112d084608b94b7058e1fc431c86fd04fa1c3c15d8189058201f208bd4b70fe21904108828d022d08462cf82d6822f1904a5b87f1042201442cc8359022e0b0403e8189119e091c3874211801e52dc18c8b0d04f233ac425886510b6084218cd3490dfa0e9413a82cc846f08e43f8806f046e1c340c78319112e005c29a86e90ffd0c66101818f0e1a190437285b70f360dfc5b1880c846f01bca5b823705860b1a186c34b0f26232a16bc7d10dbd0b1ea5b87f116f90b0e11c87f10c721bf444b827d051b0b04406427d8e1e15440c487fe846f190437285b7046d091e37e85c6846f167c11b423d8cb63b6a11cc7f10dd6198453a8711046e063c00b84370dd221fc425892a846f1fc416b82c680df0aec32d86e10db601bc348904f230e041411c41258cc21b3c092404d8fe229d43758819186a1c4410281331e420132092d529024a0932012c009004a028c10cc377109601c449691451ace2c347428dd1101a1b7c00b416d8c8205b210bc2191019009613f8025053e08ec15188a7128605f6056800515fa28a4223836306060bf4154897509223af40e784cd071a21e40be418b8e2e061633086eb11d2154404885c30d8204ccaa1813081ff212c5959124804b250c13f802503ae028a012c0ad05b60bf4004824f05c208ec14f83030dc2196c453830f06c6124400289b91452294457e80df238e073c75e8691061a125c05186db0a8e009440486e10cb6212c89281570f4e14bc31b80ff030e091c348415790123c1a012c84b064a093c17086e10cb60a2c88785010d2a1f2c87f8ae7004a1c3a0a6c18f0b66007c21b411789aa2b9c82a40f59b1e1c6c71b80bc81e70f8c25084ff297e492403540678e5601f2004c92f0003002404180010f9e0c0c0568227053e09fc00482fd05b6228c07988a7005e0ddc03382c501ea0c9411e8475106e028c43f81d7105a0a9c08f80c723b6463c99382e10fde099408b86970db607c414589d51dbd045e06f844f1cca122c10b40f58a160002033c3770cb21b0c2f980672282359c44a8b0d22260ca2000c27f00120c0c0568227053e0bf416d88a301e6028c08b82c504761e74453802f0cda075c3a8864f01860004192823d08ea121cac78843029a1c8414d8681017e264457f8b0513fa39dc1c289651cca432c1b380f50d421c02000c2c5005e0c0c0568227053e0bf416d88a301e6229c05181d70c9e1d4411d879d050e) (ReplayFast.packedGroup 6 0x2bc45758231070a35ec3e387cb0f4a14b412282870b02090c0bc89c30037278420d400180360074057811f058a000402dc2a304fe002405682e701461d44327829f06ee051c435887309862a04043400181fe02bc000801b00b6028a0d8c2c50d4a0a2a02dc4a10362016c76d94fd0fc2043c16982ae8253043c8c3411f815e0074000801b053e04a474582a3023e028a0cec83f0c56109208fc27f06ee128408f814729fa1d3409981b927a504a613f80090036000400e80af053e21ac5b6811f815a3a2c151871b0c9205b414580ef2a8219e441b8eed023e2bc456193ce81ff02bc075801a815f0074000801b001209fc14f80ad07da229c0028afd00760b141de8b48803b028c000801b015e070c078935b003a24b41308683042e1fca00ec0f126b621547ee880d041206240e285fd003902be0578001003600241f6909b0b2209ec03a857529f902be000801b0012015c01d83ec8037002413f82e7053e08ec43680ff0546006c16280af114e04a40abc751028d04a614f800905ce09fc07f82a3003602bc45384190146033c078c6e301e10066108880d003203c642985bb125a24d2067d35b00320b2c02c405f8dc6017a061c0f10422203402f935b00fa08240c481c5003b18f482c801d019e13bc00b405f90a6017a057c2c504760c0c0568363000a111c57e80d5239a12fc2398af113fa10741cb87a30f4a03a426c401b81fe09fc00482e7047621b420c829f033a02bc192801b01860b8420282a304fe02b425e90a1028e0a2c3aa875701de01248ff8a7314f2361c6de834721be2882061c0a300af1bac061807b055621542e185c10d0604a200dc009033a10643658057014600242508edb2ad233dc7a88dd11612118c00d4147815a1c6c13f834908ae2bf421c8a3d279e05a40a140578146030c02b89410555015e33080c308c2015a057c19d01fe0024173823b08320a7c08880a305460a2c077828704fe21b418180ad097a084406186490e3606ec170867914e629e453e8eed1b0e352c56889a715e20d241a38503015e0494900874d0eae122c4de89f10e0210e47a881fd02ae0c54ab481470fb506ee40784ff094216a429082a481871984375880d018623d20cec0ff054609fc00482e7047621b414f80ad07da229c0028afd06920d1c08883e30e9a122c145806b027e03bcab481d70e2e1c6c05185c30aa103fe13f80090832087c1628237019a0294051823704fe0024173823b10da03fc170938301f6196c3a684a1033903fe11b823b0012106413f82e7118255443a88afd1b6e002420c852d0dae09fc173823b10da12840f4871727f21a5c08790ff1ba1029600482e704760b1407f95510c9e1d4457e8a3d01b20b8405280a281b3554457f8e7710da151c25581bb0fb50296260852d1fba1cd441995750f96169c34180a502d2374406c40cd858a08dc004841904fe0b9c11d886d01ea0b8406693830cb61b8407d874d0e1e062487f8695014614bc108807c81f7468457f8348819b08ec162827f01461b6c2a3886d01e20844aa884ab264e2bfc08a85931cee4e5407d87db0496033211bc27f00120b9c11d886d08320a7c05683ed114e0a1c07a800505c22ad457e85471a6603548e684bf0a09087e74580e4842321541a840e58cb21b0c004841904fe0b9c11d886d053e02b41f688a701ea001457e8349068e04441f1874d09163b04035855f0a4e039434941b1894206c476d41e984fe02b422b8aad087220dc39a805883c342841f641d786c6111c21e41cf85ba08fc993839b07ee1eea0d1c4990a1d05f636d820b07ca052c05582f311c905de1f2820b1c1e178c0a580ab26b60a0437195730dbe0e9203ac7f704f60a642c89279201201d486691db00e64c14386853482df05dc3fb800901d609ec84d859124f215d4804851709e653f458684a7082a27420b6c03b0b421fd42a740438d96010c35c415f8d96010c089415785b20a4c45a412f8c9e022c3a981750b5a0cda094c4610e063d4416641258752110c057860c802f005c4748b0c81ff1b6c105865b11ca052a02bc07710aa015a07ac6d70b2d03c61fd820b127a21547ee880d08c617f206ac75b0932139a061c66111bd029e155807c80671c6c1838aeb14660cfa00cc7df297d00260048019128600ca023c767053d00ce019887f014500664978009053e09a402382c5047609fc14f800912860e8c19280a70032030c05182a305c2202406a8a811042086407f40d5860602b4451800501ea086445340c38146202442587a702ae1f1c08780fb04aa4e7a053c0a30476011c1628009053e250c1d18325005e03541708547044e1e7436d80ad05b60bf413f80f1114e075c327875101860e4405388371f660e3c6e38af1156a124c24a83a7182e3862078c79d0db612441b1800500aa3fbc55a874d0eb61d6437082df084e463c2e1820f01e1035636d816d102a0ad43a0816e808f002414f8943008d024622587212ac501be42588811195010e2aa8559186a0a92012c5551efd00264978943012201bc021802504fe0024056829f05fa0b6c15182c50d0e3dbc578886b12ce306485a40b79ec64262037c0090122003c02187f100de379c44288b9115901be3f8805b801e2e5c88a88dd09ca40a2021c00901221fc44a1806f016e1db402d80d50086378c194837f022f)))) (q (q (q (ReplayFast.packedGroup 6 0x1d7c2c084450c1220fc5a984250c4e1362013c36310e221bc02d90a309b100762588377056e0f0c5dd81272ba9000e00c829f00020bf400683cf05160e8c192803f00860b14327823b00120b9c05682db0606229c1b1800500ae2b34113809305c200745788aeb070a35ec51987a30f4a09740018bb5003606744aa841b067e0ce44f4874f14c216b2001c8a700120b9c056800105b621c44378ac709b2278c0bc841b08220b7424593270005007600c829f00020bf400683cf0516010c16280ad114e08ec01f83a3064a0024173864f06c6015c11380930db6028c1d082e3106e1c5c2c9812900060404139824b1236246497b822f105a14bc164943329c201f2006c0a300860b1411d800905ce02b400082db05fa006414f803f001a0a8c343871b15e22bcc57b8eed1cee2b444b28e370516007445384b106ee042c43595d5217e2ed40e38127006e0f0c268843d07d21e940138325068217ea01bd0bf11aa0d941b392370faa153426c401d803200fc056871b00860b1414f800900020bf43438af11dda38dc57b896515d635ec4b3864f04760b9c16d830306c6075c12e81bf09a203a43d187a509d224cc3e68037132e4442006c019007e010c162864f0476002417380ad00020b6c17e8303053e003425883770076089c3ce883908f61b742118489064a2bc455a82b7070a35640918bbb06ce21ac2bf400d803200fc02182c50c9e08ec00482e7015a000416d82fd053e229c1b1800514522a0455a81bf003a0a2ca398987001a2bc41c287a30f4a357c26c400d80860b1411d800905ce02b400082db05fa0c0c00c829f007e0ea41d082e309ae20fc006860d0c1242fc380875f0a9a1e943ea401d815a000417e800905ce08ec0218019007e0b1432788a7053e0d8c02b822705b6001451481bf159a0c3c181804715e22bac4fe83851af6353c3d187a504ba016c5da801b003a20dc42a8fdd1cae4c9c1038b77064a04a40cb81e70005006e38f87210c12255400d405b815a21bc56384d913c605e486493fc808f04dc056800105fa0024173823b0086006401f82c50c9e0a7c1b18057044e001455a8a2905b60c0c1d483a105c6135c41f800d0e2e183430490bf025226f44f08a5b041e25543af841b142628544fe83851476353c023860e80af1e74986838315d5010e00082fd00320a7c02b802f0ed6010c1e583cf032645fc1454043814600643b58001015a0a7c17e803f00ae0a8c3438af11cee27f411d82db0086229c1bb8d1d10d65754918813304ca1f5c3ed88d50a76385c09e81588087002400080ad00320a7c17e803f00ae0a8c3438af712ca2bac6bd8af113fa1c6c11d82e705b60c0c1b1905d03ae09742688e1701d21e9414584e9064e26fc021832480af0064051876b1ad604cc32c8f690e75011e097804386820cd201dc3770002028c258803f1d423b6c08787d31ea23744448843b036a1714053402b88fa2a2c25f8700803300240008082801b4cec1af81a70c19000e0308128800324c4006800104fe006416280030076011c192909b0b2201d4435802b100100ee0018019058a0024006820b02de0fb40be805b02ed000e00c82c5001209fc006800105ce0a7c056802f044e20e401d828b008e0c9407583f9114e0b84002953b09b62a0457e8af1239a028c0f287510c9e42648aa83a7000500ee0178009000200341e58137041600ec1f6814b0bc602ac707935b050255cc29185b1021e496201dc0ad00120b9c113883900320b1413f800d00020a7c25e828701d60fe41ec88a705c2281400284db15fa473406a86ee80330034000851102da00ec043400d926203fc11d800100120b9c14f80ad04fe02941458047064a003416280cd0546191c02182e12706015c45380190145015e1c9886d06c600142198a81156a2bf43d187a51ee247340014043814a0a2c14f8001008e0c9400680cd05460b1411d800905ce09fc43680ff0f5215c402188a70146055c061404384760b14323839310da0c0c0568363000a04845408afd0e4612341a3847310c62bc45208eed083a53446e2400d800202940238325051608ec00482e704fe21b407f83cb053e0c0c056804305c203642508377022e13fc9f580e1015604fc03585f70ed2157c08a82a304ca55a427086b901de015c38d80a323fe55040ce80f314e629f44208169032a352c519938b23f206643eb87a50019015e2af876900ae0e942de88990f1d036607f823b00120b9c13f886d00020294023832500860b8414583cb053e02b445380e5000a111c1518a51159a2bf40778347239a122c24c806b04e20b9c13f886d06921a644ad834f0a8a20142bc8837014614040c84043800209fc1e5829f015a06ec07a815f114e0a8c38d844708ae11743a6848b008604fcab440a5801209fc07f823b05ce082c05282e1023e0b140a383ed01b2052c9ad80f10145051e11d80a505c2047c162854700120b9c09b827f10da000414f8303015a12f414380cd07b20a8c5038a0d0c8e04941c983b515e22bac3ad8e771b0e023c3ed8315068d047e004811103c10296105823b00120b9c13f886d01fe02b41a183ed2142052c16280a508724d6c1518f6f01fe017c05140ff801224c420c40af8ed61b0c8a0947c810f011c19240019262000200ec0ad053e229c22383630f5208ec00484030026) (ReplayFast.packedGroup 6 0x41c5d789c70db605ac5ae841705fe120c111939f00fa03ac32d82070c820f043cd809d1e21040e000836f03be0cac66a812b0d9e22241d58c410976078ca0e86bb0d7e040c20b814d0b1a0d8442e40079572001a0bec00113460dbc11986d70d8e54641398249025a0d4c4b941798002268c1b782330d864504a8c800507560c2c1a9897304e609dc30a41778dfa1dca0b9c00106022a0a0b8c0012a2e17ba046c00106de023443d822482df00041ee827b1b6207bc9e88053138204c20b6c88d0b822ba4475412182420c1a009cdb7002505a62f8800082c7000c167409780024da43e287cb17163d1c99386950d1a025c5c785b90f2e1a72033c0010cb63d1c5c780670d2904763f8812309aa421408e411380020f6c1b7869f0dbe35d483e80730e1e1c34089415f80020f6c1b783c51aea1b042548fd4805f2694000401b8e421c7c304802f00350566000865910fe1b0c2f995192282398441185632a4a06da04dc00126ea0dbc04c83790136223403d85b510622c6416a89c701d1023600083db0d3e02349d88d75112a04c44468a3e82af55bc000414f8c7e00020a5c00119aa3fc41408e0101f253220a3c65b008504a600083db06de04a446c81d8827b000401f87f5111616147bd92f90fce42142ad855711cd04ce00087f500861b7c140825125f23e245bc410d821a0002059c00107b602cc735412f80021b7c1249024825300041ed836f11b230d42f7884720fa22540398281024b2c3436f804103da0692091d2a100010276050809d0dd90486228871b1a3103760009327119a01f201cc0010ff613b414080392086155c020811f06de1b7c386872d018e1c3c06e81c11cc10446000811f06de1b5c088805102c60be4090868511b9048600086d706de19043fd801905021f44ac685090f360ac4790411f800209ec1ee871282230004007836f0ff605040884113958a5412088c10707be1a7c5ae40ff82e61c7421f91b281e705ac00040ef80021b3c3b581071ad643944e48ec107fe13cc39e942919fa14cc1198e13048a1a3a075c0010db6041c5d795590d2e105c27b853281d300041ee899e81cb1b4c00040e180020f7c1b789c7175e041c12884832482043c34a85272ae50366000836f100e190489285850f8e232c290825106ae0c7c09884dc81ab2a0c70040cd891e49a2061c0011096252c416942911ba1b7c12893690f8e201ca5d406f80021904403884b00be44942c287c70a4201f412887710dbe23ac0bf8b0d118a01ba055c00100be11c45c9945d04261ba40d982510c85029e3308042812700041b783db1fbe2e4c03cc0010a5e01ec4298093171604b202ac6e300f201542dd80a51fba528a052c09f0dfa2ef429c40938002546c3e58257048900ee000852f0a4e1f0401d4087800201545c94075800255a403083db0d960a448a0805117a655f429086b90f161672030c001271a04442d0405b8b86061a02ac07b1fba16ec98c404780020fbc12b82ed02123f744ae40439cd6000201dd429012e4f8201bc0010cb61b8416f85c30b7649f4994402f86d61d7a014c0010032190436b812d28f6492c45e841e803b177c572401980021b5c36340138e4a112c36c400d84de003411086e91cc1003633086cb2282044c12688810ab21554a9281308013170431140058002094c124932713bd000e1c080018012000400187cf015a0a7c17e82db05ce00341e5820107460f3c192828b03de0b14002814f1f5209fc2458d67003200bc113819b10721b746e38aeb0ea2361c370834711d22db2002c8a700020024001829f001a0804002803f07460c9417e83cf051607bc05682e71a7a089c41c802f06c61b7457889fd1b960b6c36d81cf15d635ec162864f0f9e0f841818385074e028c3cf888b2546476c1c588350b960ae44aa93fc800b0a7c056800515fa000400683a3064a000c17e83cf051607bc16287cf07c20024100827f0032124402a8ebd005e00c43a6886b04d60b7a006c01d04fe004c0068002802700ec00e827f007e002417380ad00020b6c17e829f0606000c4538363000a28a456681bf006e0a8c32492010e360aa45788aeb03ae004c4fe8d7b01de09741458d3d064a0d0480f84d303f626ec4de86ef00521834302860b107e1b3201bc8a7003a09fc01b80a30076000c00780ad00020b6c17e800905ce0a7c0028a29037e2b3400e827f0f9e222c159909b106e0c941a083ad155607342ff887c8077000417e800905ce0a7c05682270dba2bac6bd8af100061f3c23d83e1064a20e400e827f007e0c0c01d82c50c9e028c1d3888b25463a248ed8123071620d42e5843b05720a54453836327fa05c41c2403b803a09fc01bc05d0005009e36f80168033000c162800905ce000417e829f060602b43fb8de710d6009c45380370546191c00c8a8112ce36dc57f8125005500de00187f71bce21ac01388a706ee09ec93c8a0f0792045416286890479009e00082fd053e02b4002856e803b00240008907010500361bb800c80330ddc84d827b24f2283c29d8b20801b12c4051888b0215000e00c829f0086028c00683cb00020e8c19282fd079e0a2c00e88a706c608ec00482e7015a0b6c01f800305461344343871b0f461e945788aeb1dda27f46bd825d004e344c056800105fa00241738005159a2ed43d287a30606)) (q (ReplayFast.packedGroup 6 0x6a07bc0ad00060c94453894305fa089c13f81cf00260b1404e82a30e9601ae0568303058a191c11d879d04fe0bd417e8487114e01ac23792d11b8221dc3ad8af115e62bac262841d0966298c1b5893309b216bc28684f080d702b4181823b0f3a09fc17a82c5090e563c392860d00d61d6c3ac87008027073c0814007893a21dc0fb895a800702b411d8227128605e4001800705460bf445380a303ae04bc00982c500d61d3407b849b00a60afc0be87171f2505f60eb88e90aa21c3c2e18efd00e6231c0be94f3161903de320881501ee1c5c406846f109e0d4c72940f783ae04bc10888e90aa21c3c2e1807302fa03dc586417d83ae079c23c872c80d702b418182c504761e7413f912925a64b4457f884510861c944b3841d0c1244ec1b583691165004e0eb800302f208ec1138943000e04bc051827f0d32003402982ed002605f438b880d08de213c0f2835310d621dc43c82ad1296256c13b806b038e12ea0bec00d0dd607040c2870f0b86061c7304013815a08ec113894302f2001c17e88a70146003413f92d325a220dc0c54007815a0a8c13f82fd114e11043ce84d10e361924900836b06d211bc9688af110ee21e43ab8eed24061362001c179054609fc4a182fd114e08ec15282c5015a191c09b8287044e1e740e182e10a8e0bd41c9817d0eb6001c1b484270006004c55a4007844e1e741c3800708d5000e18182270f3a000c0e5842682fb3a0c8944179860602b44a182fd114e09fc24884410476089c3ce825f02f20b143a88fef00624b4c968836915fe2bf4422871703ae259c508817d003645541704179928605e2142c1f9093905e60eb817884bf250c17e88a70146097c13f823b0dc200dc0eb817c806f0604162866d044e0b84142874d006d0a1605683030922110489492d325a22bfc57e85df108a207c4b38a11034238bc46b833083031b84361818084bf041c12f82330db6095c9cf81010d2613d416141fb83f60a8a0fec2a3089a0b820fdce1505c106ce03880a282e705cc5864155896203464458201050901e601f8edb0cd601e2065c07910a6092417986af0196341203ccedb0962080444980d123ae2eec1e495d502aa035a012c079040212c40124079849207ec03c40259ea2457200ac201034e07f40f682090cb21b0c8a081b300f6455c2e49283004a005216ac28d2b3d0b2e0b487f110fe0d7489285770fcd09d602186df04e70a0413841898492080468d842f031255e211ec84b02b5069e32c86c3051e069a0d9c07b03da08f20adc0a71db655a4415801f0616056c91e41ad83f206b4269401784e6080413a8301002e0bc440681b30d0509d60f786df05a618f47a8870b17461a0a0f0c20103c209d46fb42b383ae0ba476d4221840212c47a8810f05f1060611089fa80e301c40c0880d03fa0b2c384405983de016472782b285830b5c16a807d059627fa139c4a305a20b020dac01129fa5352022c201039e028c25883c304e657543e98bbb2ae6358402281b50329077e0fe82ae8003077c00040d181a2000209cc13900010c2e9b48000860b2e2c000430192a6000217cc9d900010bce5ac800085db270400042e993460002171c77b00010b7e40e800085bb0cac000415582aa000216dc62100010b6666c8000808b011400042d78b46000216ac6c700010b3e4238000859b3d1c00042c996de0002163cb9300010b0e1fa800085830c6c000421384260002001c00316490aee18e800085230a4400042338466000215bc00306d90ad62cd800085671ee400042b18b0a000212fc25f00010abe5d78000855717bc00042a98bc20002152c5d700010a7e8ce800085331dc40004295938e000207cc0f900010a4e66a8000851f5464000428d9be600020e4c1c90001026604c800083ff07fc000427d8006197213cd585000109ce3ba800084e34aac000426d8006116a135c421000109a6414800084cf56740004261aa5a000212ecb650001096ea99800084b3533c0004257aab2000212ad3af0001094ea2e800084a336c4000424f88e20002126d3b90001092e99c8000849348e40004247a4de0002121d247000108fe91a8000847b48ec000423992c6000211bc003131508be7ef800084572d740004223939e000210fcd750001085e1ed8000821304240004107820e0002108c36f0001083e1d580008417000c1eb420987620002100c371000107f6233800083f711a400041ef88be00020f6c259000107a6128800083cb094c00041e384ae00020f0c2490001075e1ee8000839f0f7c00041cd8002212c8a285852b55045e00086e10cb6556206ac00107be0dc47f890210256045c06a41c58002271c5d782ff08d203720dcc837018e30e20c0c1b90dbe06020e1c3130001070637584c88373000403881b8837700041248da283730b4c31e9239109a258209fc00113460dbc5df8a97027e4ebc39883c2829700041b7814a82a300044e38baf090605420dbc3f3000101de000836f172601dc1f840a5825217040d984b5086a029447541b3911a170457441a78cb21ce20d2c6d70032155c3c98fbc833717cc0bf4197814222341d740958002082c04a409188922ab4048871f0c190646000836f2ab617049c283c0829740841958ff12ab63c441409569025636e40a5417f80020dbc115416b8e9a0c5a04ec00106de) (ReplayFast.packedGroup 6 0x4c17e84910882002c19280070516089c00087cf11460444170801b058a051c0f889ad0ea228645758a2702324b442a195770e3e26d200dc001022205640514013800e000410b8157132a043c021400b8a160002003c92f0146001c000887f0181001e0db89430002073c171809c800324bc000400383ae1b1409f4001847609fc0008003000e002c151894300260b1405180ad06060bf432488a305b20c9400d82e11042151c54c839315022a1424a8493035202f200dc0ad06060b643a882fd0e3619243d488a3100e19041ac82b1039a01f443581991ede2d24069845315fa2b9451e85d30675004e0518007047a0002005c0a3000e0004001827f0476212c76182e100160b143a88547002621ac07d4013858a0a9c99382db09162862005ce8b000f02b41818003000209fc11d88a7000e0a8c324871b12860bf4237849101463704968886b10ee21e442582d915e22bdc3ab87510e020c947768d6d12ca0b1400980d905160b841e9804901fe01b401a4007914e000413f823b0036250c17e84911d7a2bfc57e8e771b6e28440518007058a00044258ec30d86002c0a688808037229c001800104fe08ec051884b1d860b844a182fd0922006c01082c48037028c4a1886b0017000442581a703da10b40809053009a1a2c89182088007028c0008219060602b405382c500021ea413f823b1146229c4a182fd0882124400182a30146002c4358ebd08ba4b8457f8afd0e461c9473b8db714222b94876806f11aa221a005c0030146030c000400384fe229c4a182fd0922029c16280010476000c75e8aff15fa39dc6db8a110146001e056830308821ea4451884b1d860b8469988d51b824a1c876833103420072001c0ad0606196c13f88a712860bf42488441014e0b14000823b10d6028c42582d9105e20b47618325057216ec17080670a8e140408b86e10516443c5288a4f142219441418320800302b4181827f0476089c3ce894305fa000c2028001058a001c3278751006e0a8c38d801b064a563c24382f50052002c57f8afd12ce36dc51e92fd073e050c19d829b00d21c0453181d10b5a152c355400b815a0c0c38d82c50ea2193c11d847f006202fc378895914ba2bc4575841d1466050c005833a803702b4181894305fa00dc1138001058a09fc003875105461c6c11d8e6d05c2000c202879d00363dbc5a480d308a6115457f8afd10861aa44b3841d147a26bc0a180c502f6070c0fa401b815a089c4a18001058a09fc0038751006e0a8c38d864f0006101417e823b0f3a21dc43c806b0516121417786d5098a26bc53180b505ea2bf42d680310d9a211400d406b815a0004162827f000e1d4411d8227006e0a8c38d8e6d03860b8201bc001000e000c4a1823b01460c0c162827f0ea2193c20282fd044e1e740358325090e00dc5a48aff15fa2c0c73b8385147a34cc8c990bf0faa432c17082b7054207140ba811b092a0a2c0fb8988806f089c13f82fd10d6030401b82a7264d030606081df264d030636d810704ae1a5c08782d3038a2b5a035c2c504020bf413f826904664c9c01b8b4915fe39dc75d82e10376006201bc0ad018255dc162864f10ee21e401b83070db211540354037815a0c0c390871f0c1a00da060c2c50ea22bc457589671b0e10c400c8e5905c100de14582c50c9e00da035c0ad06060a2c162829b006f1214380400d815a0c0c39187250c190006001840512860bf411d822704fe1a64000828b000e0034192815705460c0c056879d0c921c6c01482f507a6121cac7806b006e183430486810e0237b452d80c10eae2bfc57e8385147a050c0e9800b818a08dc00585ac80d70c0c056958f0f3a12544ac87010de22bc457b860d08163bb473b838508aa07e407681af1dce03140c182368053140c43b8aff15fa39dc51e81490fa9006e18180ad092a1c6c32489590e022bc4575829b1dda28cc076867d06460cea006c0070002000c4a1823b0036028c134800c80370a1c17e8029003500de0568455050900a6365820103ae063c95b8172803702b4151871b0c92089c3ce82e1093607ec0fe9181085221144218eed042a2bc41cf827c801b1b0c32c9327051e1a34730807d0bca48f416040018006250c15286cf040203540e782dd02560a4c15a80011f6e31040b286bf141e083c10384a50145001e0d98003815a0c0c4a182fd0476089c3ce827f114e124400183252b1e121c07b828b000e0b14006875100624b4c9688aff160a210c3908e7703ba18348658700801b001c00180f700a20c944a182fd114e028c113827f047601ac151865b0dc200dc47486410dae492c1478e61119200a2003c0ad060603dc145822704fe08ec4a182fd00060c94ac788a7092211043ce801b05460bd4003871b240211bc9688af710ee1d5c4b289b4800f02b411d894305fa229c0518003064a03dc00d869905160f4c113827f090e1244220879d001a126c0818837030a1c5c237800725a1040e0569567250d006e056830305fa0a2c1e9822704fe121c453849108821e7436186590302006c23792d11b82127443b874d0eae2bc457b81f91d821c046e58e7712ca0a6c29d84cb0f6a0a243ec401b860602b41e984872b1e1244220879d0e2e1c8438f868d0c121a0428080c115fe2bf45818b051b9628444b28d81019a08d44da86550452))) (q (q (ReplayFast.packedGroup 6 0x9fc453846f0882124475e8725001a2c0458289bd15a225940ed84cb099e022c3334015815a028c41b80a702b61c6c2374005800e02b411d827f10da000c00582fd01ea23042968325000a2f0c72b82c5159a45f40d38db70e2e0b3447e8015114d001629686d7106e028c18282cd051e04b2001c001015a001c00582fd0476089c20c88390f3a0b9401f800305c2006400283250682007416280a300460a2c1e98049027608c401488a7044210e421182fb06f61004578886f093e259c0d84029815a001c11d879d00160bf41e983411072012409d82350c9e4c342208103276e015c57b84230a0e21bc1b581dd09b1008e01f804501d61cf4135401d800202b4003800b0476089c3ce8419007e000c00c8005064a20e417e876b1da603bc453828b08824edc1e98d37080100660568007044e0a8c24d871b076d001600080ad000e106400e81d7000608b4170803f0476089c3ce88390422002c17e823305d2014c154835b04ca02bc162864f0a8e40cc70c8115156a0f0c6db84b1250e229a001c001015a0c0c0038419007e08ec113879d1072002c17e8003064a0d0400282c50c9e00a414583d300320a8c38d8307037a2bc45798af71b963bb44b38e77061225940d691f51ab6086a00cc001000e02b4001832500160bf4014828b07a601441a0821d0ae208ec113879d1072106433686d70046229c05184b100322bc45798af71b9639dc56889650f66433c5558d8d0baa376a00cc007015a089c41c82fb060e10e438b8f510031008e056800710720bf49868023020500a600080ad000e0c0c20c803f000a0b143278003064a08ec113879d1072002c17e8045114e4c34220810300ae2bc45798aeb08460dac1b48dcb15a228cc6a38ae3155608c42ea829500960a8a002c001015a001c0018325043a106401f823b044e1e7441c800b05fa03943658051000a0a8c38d8307076e008e579850115a24b242d24005800210643b586cb0cb2455c8a08a97161a48840514003800202b40038419007e08ec113879d1072000c162864f00460a2c00282a30e3613e418383b715e22bcc2868dcb1dda259c73b83091a8e391c8fa8d5b042a038c26c4005800202b400384190006008c074828b007e0b1432781d70476089c3ce88390422002c17e86d705d20a3c00c812d000a1c5c12d826704b20c1c1e88439114e21a45788af315ee0dac1b4842303ba138473b8ad1219e1362011c001015a001c1818419007e000c162864f003a075c14385710476089c3ce88390422002c17e8137008a08cc02786e5114e048415180890882040c02b8af315d62bdc58684230a1a14541b5836915a228cc27589650bee012c5028063041602c2001c01d03ae0844072800302e612e4011401d896e0952005c9310015006e09881712ad20ff2005c0a30002001c10b801b00160b8420c827f04760074122802100524e0c16240298002001c0568303047621b417082a30e360674324824504720c945e995691db6138445383b30a060d1c0d1886308e629745788af315d616b473b8ad114664e2c8c9914f12a9008610b8211045e0a7a00ec0ad042e0844023827905e6097415180df08721404324871b29fe480200dc0a30002001c20c800b0036091415882e104fe08ec10b80a704720b1436f880d01260a8c32383b50e9a098c387855100b6021a00dc0010832078c111805504a5004e7ee932702121a5a005c0a3000202b40038013047609fc4368419097a024c14882a3064a1c6c00d82c50ea22d24069870715fe2bf4420883f1cee28f48c9800a80370004049821700c2092c03a40138146000420c805f049e0aec46080ab00ee094c00980510f7e0b243c3878b0b49004e127821704260b1c03b8253019e092c49b85c30531002e003830310da19240a1819f04da101c4aa84090f4611b2003c2e7000324bc056894305fa002c00087f10246001c151827f00360b1432380130e361d4496888a7003a0a341d9832f1692122c43582cb041a42d417b853b0711004e05180010026002a00ec0a31286002c000884b05b2031a00dc0070002002c3f8801b04220b52005c0ad000e0a8c005871b003a008424d91811dda2bc41834021803a002c00d80ad058a000408f87fb000e0a8c38d830715e23bb44b38e510a021904497818d183209fa00ec0ad12860bf400382a300161c6c00087cf1146028c0b187fd04fe0c940dc82e10936008400f801c804302b41818227000e210c151800b0e36228c14583d3009246043688a7905362954016401f839e0a4c05c814a803b0b1472881f114e5002e05180ad003a0a2c4a182fd014e002c19283d3058a001c0008227054601c401c88a705c2126c22080490cc6007c41b8e61250e040c240819915e21e7c6e58eed20c6103a00fc24100010076137801d1286028c00081cf042200fc43f87fd00e206447db8477057a049c10181ff02ba0f147308281129603e200ec0ad128600040a081b9014602b400081410dca190417e803f04fe01c406388a71cc205ac969401b852e0002009c0710239001e00080070fe2003c5cb8042800f24bc00d801304fe001c000801d00420b14014801f006a3c8408a81350d12027c43585671c8900d60008281091612bc50c853b27a900a632b801280433a2c009401d8222000200dc1b3002702b4181827f114e) (ReplayFast.packedGroup 6 0x6c3e08246802b000c10b8211000a0254010819b132a098401d8096801b02b4001827f000a1fd4007813300ca0a8c324871b058a1d4496882fd042e08e4006886b07662d22006c0030fce4e8c2ad855700820aaa004c00300f6065a002c009001a12c4002400d8006002406880058002000c004888b0016001411287e900ba49449c24005815a001c00288a70012241c113883900160c9449882fd261a11049db8af315ee2b444b28aab0c4a17fc006828b07a603340df887c801b001c001888b28020844005832512620bf41a086e5039e4e6407e876f161a122c2ad86230b7e133c9518e4503e60efc07c81608013001c0568001002a002c004822505c2003411380170546192438d8374802f000c5cb8eda802b000c006801705fa00646b38003111a170469d801c8013000c0328007060602b400a82a3001209fc0128226802b0c0c00380ad001215c4006820104fe089c00583250cda497c1628751003e0bf41ca8014803f00340058058802b10c48ae4009801a005417e8019000612b46b381770ab6223431a80088033000c00380ad00160c941a0822703121b8c00c886b29fa0f1c21c87f28033062437182011e0a33dc1688026802b000c00b800d860602b4003827f044e20e40058325114e0054151800d05c2126c00f86490e364bf400c8af115d623543cf87a1007a15ac6e58eed1af61d543ab928b20d219f4377808f09b202ec073860913d20674864890b0659007e0008007015a0c0c00a82a3044e0034170800b044a126c453827f10720c9405382c50826136c2b587170e461c9400f82fd08824b4c0a28480803f00040018211042e029461a81d9022500360038303015a0054151827f044e003400f8023004b01fc162402380ca000a00fc01f0002000c1088217014a30d40ec82ab20fa26540398124803f06ac0014015815a001c00188a704fe089c0058325028e005417e8491261a110457584011b0e0f4c018828b003e0b1200ac007015a051c00580151f6e0b84453827f044e20e41928157058a136c2b58007015a0c0c1138839058a229c13f8217012a0a2c01180311b7e2bf408c8db701221c02011c007015a0c0c453827f044e20e42458863043e024408a80b6802b001c0568003114e09fc1138147002a0bf4248930d15d6361c018806505890056001800b0422019410b822f002a2654028822b034a21a200ac295055e0bfc06e400b8006002c445909b044e00bc15180070006002c44580a88017000c0b4827f002a009400180ad0016093413d82b30046122c1518f9f02ce0b12012c0ad002a089c01282a30c921c6c00380ad00060a8c086837505c100960018211021a0944126827b03ae07ac1aa82e929fa0094aad84bb02de510c0a89306804b000c000810d011a026a00ac003002a078400e80238006359c126401d82da000a00ac003002a094412681eb29fa00740b7814e803b000400180a50131005608680028017001c0568003106e20e40e48226800b1f3c001c003000a005401f800b01463b6c0228023003a00a406540238002000c00a800b004a028a005c0ad0002001c4538015007e002c17e802305464b0c57889671ada3bb438d86490476001417080030422237401482c50cd6151c72391810d4e037c280811504f249041928245039e0d043e4925d051500a60008015000a000c09c9569048a0a32011c001015a002c17e88a70476001417080030422457492f802f03d20b1419280e1048a151c14587c70f9220dc280910f259e294200ec00103d20a341f3837c802b002c0064013800e4b5417e400d8002020a002c0ad000e000c108800b05fa001401f800d05461c6c009830715e62b4400a88a7014612c414883251cae21ac0854015814602b4003800b05fa1104002803f001a0a8c38d8013060e2bdc4b28af315a22bc477685710006084411d88dd05220c9472b8aab16a621ac4378015058a19ac00e802305160f4c0669153170d008e00380ad0006214c0068005007e084446e801300160a8c38d830715e62b4417e8291064a395c43580150cd62aac31281cf04c2490411f95730f8613ec0c6401d800e02b4009800b000a00fc00682a30e360c1c5798ad105fa000c14883251cae21ac1a0821111ba2bdc4b2882d23ae13f406b924107920f2c9464015a802084446e876b032617a448f83bb1505004e0068005000620dc0518013114e056c03c4013815a001c181800b05fa000c0518291064a0d0411d8211000a237441f8841106e00fc00682a30e3619242b892c315e22bcc5758af71cee2b445198965002622d400a82c5217e00748c98954803b02b438d938b0286180c67785ac802b02b41818007116a0bf4220803f0ae2064c07283cb051636340df84cb0c1a076c4a385f90675004e00380ad06061c6c324886b10de21c441685a727160cec0ea8760801b000c108852d0dae028c46e82cd00260c12002c0070006002c17e823b04fe21b400282a3001a0a4419283411cae2b345658db71b0e02b41818007001608ec436844325fa0bf404090a508aa183401580a7058900360568303000e0014151823b04fe21b42b8800300160bf441b80a310820a441928341002a0b14323800d003a1c6c3a88b491ede3a6c57e8b0108aa28f4568833b0bf2076a00ec0f1125a359c0c4400d815a0c0c00382fd0682)) (q (ReplayFast.packedGroup 4 0xa8c38d8013058a193c13f8751240204147b7400f8006002400880050fea44f4554852b0a4212bc12481528003000c000800904020014007801722ba0f9c13840158006002413a80048027000c0048201000a09ccacf400d8006003400481ef000a09d476d8217048612849e78e0f1ea2036c0ca812700e5003600481ef10cd0026001801b001a0014004813d111600fc1088043002619ac18892a3220e1f9c07e83b904c1004e00180ad00120054002800d1116500410888a700320bf4220800b064a03cc8ae828b026a3c842458013053a28a200dc003001a0014004813d1116197c41791db04221fbc8bd908529760b3200cc93100110056001816300110036001805d0013000404180070006002c453800d1f6e0b8413f8015054600641628647010a006c004886b111a1a2408a82aa801302b40018019058a006c3a882a30e36085c10888a7000a007413080090616248472240098006000410b8005042209840058009186a076415582cf20fa091c58681ed274208140208be309be16e41274009800a028400482c704a6093c58c8213106216fc14c401d8006001c05683030e36191c00283b30fce068c29d84731ec63d9a00dc003042e0844002812904c202ca00cc003042e0844002806102fe092c050888d0ed21594ab4815f1876) (q (ReplayFast.packedGroup 2 0x400c801505461c6c0048edb002619ac162864f04fe1d4400682fd080a003c17080850022114c22a800b0b9606d430686a9038e0bac4d780b515f9002e00382e1000200240028edb00160c9416f8017051633c43e54019815a0a8c13f8013058a00543a889d713aa0cf4261401789ee14c2008c0ad002a) (ReplayFast.packedGroup 1 0xa3000600040aa8008800302b400982c5002a193c13f87510012001400082a3000e20dc42981670066092424580c8800f001c05680030606))))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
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
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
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
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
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
  have Z962 := (m.upC 19 0 [17, 23, 27] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1015 := (m.upC 20 0 [22, 16, 28] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1030 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1290 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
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
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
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
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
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
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1438 := (m.upC 28 0 [29, 12, 60] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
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
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1592 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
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
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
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
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z2014 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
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
  have Z2148 := (m.upC 41 1 [40, 45, 33] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2152 := (m.upC 41 1 [40, 33, 9] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2200 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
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
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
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
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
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
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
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
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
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
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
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
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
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
  have Z3621 := (m.bitC 32 0 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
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
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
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
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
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
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h44 h52 h53 h58 h59 h64 h91 h112 h113 h122 h123 h125 h128 h188
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u53 := negOk (f:=f) (i:=53) (fun eq => h53 ((cell (p:=z) (x:=52) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u113 := negOk (f:=f) (i:=113) (fun eq => h113 ((cell (p:=z) (x:=48) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u27 := (R u91 Z1322 91)
  have u48 := (R u112 Z2435 112)
  have u57 := Z2912
  have u121 := Z2913
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2471401 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z2682,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u112 Z769 112),Z3569,(R u112 Z769 112),(R u112 Z769 112)⟩,⟨Z1421,Z4035,Z1421,Z1421⟩,(R u7 Z1971 7)⟩,⟨⟨(R u7 Z286 7),Z2835,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u91 Z939 91),Z3718,(R u91 Z939 91),(R u91 Z939 91)⟩,⟨Z1529,(R Z4120 u60 60),Z1529,Z1529⟩,Z2145⟩,⟨⟨Z457,(R u128 Z3199 128),Z457,Z457⟩,⟨(R u70 Z1102 70),Z3884,(R u70 Z1102 70),(R u70 Z1102 70)⟩,Z1693,Z2309⟩,⟨⟨Z609,Z3386,Z609,Z609⟩,⟨Z1269,Z3962,Z1269,Z1269⟩,(R (R Z1824 u44 44) u52 52),Z2434⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z2698,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨(R u1 Z811 1),Z3610,(R u1 Z811 1),(R u1 Z811 1)⟩,⟨Z1459,Z4053,Z1459,Z1459⟩,(R u71 Z2004 71)⟩,⟨⟨(R u71 Z313 71),Z2857,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z986,Z3765,Z986,Z986⟩,⟨(R u91 Z1561 91),Z4138,(R u91 Z1561 91),(R u91 Z1561 91)⟩,(R (R Z2191 u44 44) u59 59)⟩,⟨⟨(R Z500 u27 27),(R u128 Z3291 128),(R Z500 u27 27),(R Z500 u27 27)⟩,⟨(R u71 Z1144 71),Z3908,(R u71 Z1144 71),(R u71 Z1144 71)⟩,Z1722,Z2339⟩,⟨⟨(R u6 Z642 6),Z3434,(R u6 Z642 6),(R u6 Z642 6)⟩,⟨Z1300,Z3980,Z1300,Z1300⟩,Z1849,(R u57 Z2497 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z2768,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨Z866,Z3633,Z866,Z866⟩,⟨Z1485,(R Z4085 u53 53),Z1485,Z1485⟩,(R u112 Z2054 112)⟩,⟨⟨(R u1 Z379 1),(R u128 Z2896 128),(R u1 Z379 1),(R u1 Z379 1)⟩,⟨(R (R Z1030 u5 5) u53 53),Z3816,(R (R Z1030 u5 5) u53 53),(R (R Z1030 u5 5) u53 53)⟩,⟨Z1590,(R Z4161 u53 53),Z1590,Z1590⟩,(R Z2222 u123 123)⟩,⟨⟨Z533,(R u128 (R u112 Z3309 112) 128),Z533,Z533⟩,⟨Z1181,Z3928,Z1181,Z1181⟩,Z1749,(R u112 Z2368 112)⟩,⟨⟨(R u70 Z677 70),Z3472,(R u70 Z677 70),(R u70 Z677 70)⟩,⟨(R (R u91 Z1370 91) u123 123),Z3998,(R (R u91 Z1370 91) u123 123),(R (R u91 Z1370 91) u123 123)⟩,Z1892,Z2583⟩⟩,⟨⟨⟨(R u6 Z260 6),Z2797,(R u6 Z260 6),(R u6 Z260 6)⟩,⟨Z896,Z3668,Z896,Z896⟩,⟨Z1509,Z4102,Z1509,Z1509⟩,(R u121 Z2102 121)⟩,⟨⟨Z424,(R u128 Z3096 128),Z424,Z424⟩,⟨(R u6 Z1067 6),Z3841,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1640,Z2265⟩,⟨⟨Z576,Z3335,Z576,Z576⟩,⟨Z1216,Z3944,Z1216,Z1216⟩,Z1784,(R u112 Z2409 112)⟩,⟨⟨(R u71 Z717 71),Z3517,(R u71 Z717 71),(R u71 Z717 71)⟩,⟨(R u91 Z1405 91),Z4016,(R u91 Z1405 91),(R u91 Z1405 91)⟩,Z1926,Z2627⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z2686,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R u112 Z781 112),Z3583,(R u112 Z781 112),(R u112 Z781 112)⟩,⟨Z1434,Z4039,Z1434,Z1434⟩,(R u7 Z1977 7)⟩,⟨⟨(R u7 Z295 7),Z2840,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨Z952,Z3724,Z952,Z952⟩,⟨Z1533,Z4125,Z1533,Z1533⟩,Z2152⟩,⟨⟨Z466,Z3227,Z466,Z466⟩,⟨(R u7 Z1116 7),Z3896,(R u7 Z1116 7),(R u7 Z1116 7)⟩,Z1698,Z2317⟩,⟨⟨Z616,Z3408,Z616,Z616⟩,⟨Z1274,Z3968,Z1274,Z1274⟩,Z1828,(R u112 Z2468 112)⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z2736,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨(R u65 Z830 65),Z3615,(R u65 Z830 65),(R u65 Z830 65)⟩,⟨Z1466,(R Z4058 u53 53),Z1466,Z1466⟩,Z2017⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z2869,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨Z992,Z3776,Z992,Z992⟩,⟨(R u91 Z1566 91),Z4149,(R u91 Z1566 91),(R u91 Z1566 91)⟩,(R (R Z2195 u44 44) u59 59)⟩,⟨⟨Z507,(R u128 Z3295 128),Z507,Z507⟩,⟨(R u71 Z1152 71),Z3914,(R u71 Z1152 71),(R u71 Z1152 71)⟩,Z1730,(R Z2353 u48 48)⟩,⟨⟨(R u6 Z650 6),Z3441,(R u6 Z650 6),(R u6 Z650 6)⟩,⟨Z1312,Z3984,Z1312,Z1312⟩,Z1857,Z2541⟩⟩,⟨⟨⟨Z161,(R Z2778 u53 53),Z161,Z161⟩,⟨Z873,Z3644,Z873,Z873⟩,⟨Z1490,Z4089,Z1490,Z1490⟩,(R u57 Z2070 57)⟩,⟨⟨Z391,(R u128 Z2903 128),Z391,Z391⟩,⟨Z1037,Z3825,Z1037,Z1037⟩,⟨Z1608,(R Z4165 u60 60),Z1608,Z1608⟩,Z2253⟩,⟨⟨(R Z553 u44 44),Z3318,(R Z553 u44 44),(R Z553 u44 44)⟩,⟨Z1189,Z3932,Z1189,Z1189⟩,Z1758,Z2374⟩,⟨⟨(R u7 Z688 7),Z3495,(R u7 Z688 7),(R u7 Z688 7)⟩,⟨(R (R u91 Z1374 91) u123 123),Z4004,(R (R u91 Z1374 91) u123 123),(R (R u91 Z1374 91) u123 123)⟩,(R Z1902 u69 69),(R (R Z2591 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z2805,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨Z905,Z3684,Z905,Z905⟩,⟨Z1513,Z4107,Z1513,Z1513⟩,(R u121 Z2109 121)⟩,⟨⟨Z431,(R u57 Z3111 57),Z431,Z431⟩,⟨(R u6 Z1074 6),Z3868,(R u6 Z1074 6),(R u6 Z1074 6)⟩,(R u1 Z1653 1),Z2269⟩,⟨⟨Z580,Z3351,Z580,Z580⟩,⟨(R u57 Z1234 57),Z3948,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z1795,(R u112 Z2413 112)⟩,⟨⟨(R u71 Z727 71),Z3524,(R u71 Z727 71),(R u71 Z727 71)⟩,⟨(R u91 Z1409 91),Z4021,(R u91 Z1409 91),(R u91 Z1409 91)⟩,(R u70 Z1941 70),(R (R Z2642 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z2690,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u1 Z795 1),Z3591,(R u1 Z795 1),(R u1 Z795 1)⟩,⟨Z1445,Z4044,Z1445,Z1445⟩,(R u71 Z1991 71)⟩,⟨⟨(R u71 Z301 71),Z2846,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z972,Z3742,Z972,Z972⟩,⟨Z1538,(R Z4129 u60 60),Z1538,Z1538⟩,(R Z2166 u122 122)⟩,⟨⟨Z472,(R (R Z3234 u59 59) u64 64),Z472,Z472⟩,⟨(R u7 Z1124 7),Z3900,(R u7 Z1124 7),(R u7 Z1124 7)⟩,Z1705,(R Z2326 u125 125)⟩,⟨⟨Z625,Z3415,Z625,Z625⟩,⟨Z1283,Z3972,Z1283,Z1283⟩,Z1835,(R u128 (R u112 Z2473 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R Z2750 u125 125),(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z845,Z3619,Z845,Z845⟩,⟨(R Z1477 u125 125),Z4062,(R Z1477 u125 125),(R Z1477 u125 125)⟩,Z2038⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R Z2882 u52 52),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨Z1000,Z3783,Z1000,Z1000⟩,⟨(R u91 Z1573 91),(R Z4153 u53 53),(R u91 Z1573 91),(R u91 Z1573 91)⟩,Z2207⟩,⟨⟨(R u91 Z516 91),(R u128 (R u112 Z3300 112) 128),(R u91 Z516 91),(R u91 Z516 91)⟩,⟨Z1158,Z3918,Z1158,Z1158⟩,Z1741,(R u112 Z2359 112)⟩,⟨⟨(R u70 Z661 70),Z3456,(R u70 Z661 70),(R u70 Z661 70)⟩,⟨(R Z1320 u122 122),Z3990,(R Z1320 u122 122),(R Z1320 u122 122)⟩,Z1879,Z2560⟩⟩,⟨⟨⟨Z188,Z2784,Z188,Z188⟩,⟨Z880,Z3653,Z880,Z880⟩,⟨Z1494,Z4093,Z1494,Z1494⟩,(R u57 Z2078 57)⟩,⟨⟨(R u65 Z403 65),(R u57 Z2925 57),(R u65 Z403 65),(R u65 Z403 65)⟩,⟨Z1045,Z3829,Z1045,Z1045⟩,(R Z1612 u64 64),Z2257⟩,⟨⟨Z557,Z3322,Z557,Z557⟩,⟨Z1200,Z3936,Z1200,Z1200⟩,Z1769,Z2394⟩,⟨⟨(R u7 Z697 7),Z3503,(R u7 Z697 7),(R u7 Z697 7)⟩,⟨Z1389,Z4008,Z1389,Z1389⟩,(R u6 Z1914 6),Z2606⟩⟩,⟨⟨⟨(R u70 Z274 70),Z2813,(R u70 Z274 70),(R u70 Z274 70)⟩,⟨Z925,Z3696,Z925,Z925⟩,⟨Z1518,Z4111,Z1518,Z1518⟩,Z2124⟩,⟨⟨Z440,(R u57 Z3124 57),Z440,Z440⟩,⟨(R u70 Z1086 70),Z3876,(R u70 Z1086 70),(R u70 Z1086 70)⟩,Z1661,Z2283⟩,⟨⟨Z587,Z3373,Z587,Z587⟩,⟨(R u121 Z1249 121),Z3954,(R u121 Z1249 121),(R u121 Z1249 121)⟩,Z1799,(R u112 Z2418 112)⟩,⟨⟨Z735,Z3546,Z735,Z735⟩,⟨Z1413,Z4026,Z1413,Z1413⟩,(R u70 Z1950 70),Z2674⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z2694,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u1 Z804 1),Z3598,(R u1 Z804 1),(R u1 Z804 1)⟩,⟨Z1453,Z4049,Z1453,Z1453⟩,(R u71 Z1999 71)⟩,⟨⟨(R u71 Z309 71),Z2853,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R Z976 u52 52),Z3754,(R Z976 u52 52),(R Z976 u52 52)⟩,⟨Z1550,Z4134,Z1550,Z1550⟩,Z2170⟩,⟨⟨Z481,(R u128 Z3246 128),Z481,Z481⟩,⟨(R u7 Z1130 7),Z3904,(R u7 Z1130 7),(R u7 Z1130 7)⟩,Z1716,Z2334⟩,⟨⟨Z633,Z3425,Z633,Z633⟩,⟨(R Z1293 u58 58),Z3976,(R Z1293 u58 58),(R Z1293 u58 58)⟩,Z1841,(R u128 (R u112 Z2480 112) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z2764,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨Z856,Z3625,Z856,Z856⟩,⟨Z1481,Z4080,Z1481,Z1481⟩,(R u112 Z2045 112)⟩,⟨⟨(R u1 Z370 1),(R u128 Z2887 128),(R u1 Z370 1),(R u1 Z370 1)⟩,⟨Z1004,Z3789,Z1004,Z1004⟩,⟨(R u91 Z1579 91),Z4157,(R u91 Z1579 91),(R u91 Z1579 91)⟩,(R Z2217 u123 123)⟩,⟨⟨Z528,(R u128 (R u112 Z3304 112) 128),Z528,Z528⟩,⟨Z1172,Z3922,Z1172,Z1172⟩,Z1745,Z2363⟩,⟨⟨(R u70 Z670 70),Z3467,(R u70 Z670 70),(R u70 Z670 70)⟩,⟨(R u91 Z1353 91),Z3994,(R u91 Z1353 91),(R u91 Z1353 91)⟩,Z1884,(R Z2566 u58 58)⟩⟩,⟨⟨⟨(R u6 Z256 6),Z2788,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨Z889,Z3660,Z889,Z889⟩,⟨Z1500,Z4098,Z1500,Z1500⟩,(R u121 Z2093 121)⟩,⟨⟨(R u65 Z411 65),(R (R (R u57 Z2929 57) u58 58) u59 59),(R u65 Z411 65),(R u65 Z411 65)⟩,⟨(R Z1054 u69 69),Z3835,(R Z1054 u69 69),(R Z1054 u69 69)⟩,(R u128 Z1623 128),(R u112 Z2261 112)⟩,⟨⟨Z568,Z3327,Z568,Z568⟩,⟨Z1212,Z3940,Z1212,Z1212⟩,Z1777,Z2399⟩,⟨⟨(R u7 Z704 7),Z3510,(R u7 Z704 7),(R u7 Z704 7)⟩,⟨(R (R Z1400 u27 27) u60 60),Z4012,(R (R Z1400 u27 27) u60 60),(R (R Z1400 u27 27) u60 60)⟩,(R u6 Z1921 6),(R (R Z2618 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z278 70),Z2824,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨Z931,Z3712,Z931,Z931⟩,⟨Z1523,Z4116,Z1523,Z1523⟩,(R (R Z2140 u44 44) u58 58)⟩,⟨⟨Z450,(R (R Z3180 u58 58) u64 64),Z450,Z450⟩,⟨(R u70 Z1095 70),Z3880,(R u70 Z1095 70),(R u70 Z1095 70)⟩,(R u65 Z1679 65),Z2301⟩,⟨⟨Z599,Z3380,Z599,Z599⟩,⟨(R u121 (R u91 Z1257 91) 121),Z3958,(R u121 (R u91 Z1257 91) 121),(R u121 (R u91 Z1257 91) 121)⟩,(R (R Z1820 u44 44) u52 52),Z2422⟩,⟨⟨Z751,Z3563,Z751,Z751⟩,⟨Z1417,Z4030,Z1417,Z1417⟩,(R u7 Z1962 7),Z2678⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2683,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨(R u112 Z772 112),Z3570,(R u112 Z772 112),(R u112 Z772 112)⟩,⟨Z1427,Z4036,Z1427,Z1427⟩,(R u7 Z1973 7)⟩,⟨⟨(R u7 Z287 7),Z2836,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u91 Z942 91),Z3719,(R u91 Z942 91),(R u91 Z942 91)⟩,⟨Z1530,Z4121,Z1530,Z1530⟩,Z2147⟩,⟨⟨Z459,(R u128 Z3200 128),Z459,Z459⟩,⟨(R u70 Z1103 70),Z3885,(R u70 Z1103 70),(R u70 Z1103 70)⟩,Z1694,Z2311⟩,⟨⟨Z610,Z3388,Z610,Z610⟩,⟨Z1270,Z3965,Z1270,Z1270⟩,(R (R Z1825 u44 44) u52 52),(R u112 Z2463 112)⟩⟩,⟨⟨⟨Z35,Z2699,Z35,Z35⟩,⟨(R u65 Z821 65),Z3611,(R u65 Z821 65),(R u65 Z821 65)⟩,⟨Z1460,Z4054,Z1460,Z1460⟩,Z2005⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z2859,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨Z987,Z3767,Z987,Z987⟩,⟨Z1562,Z4139,Z1562,Z1562⟩,(R Z2192 u44 44)⟩,⟨⟨(R u91 Z503 91),(R u128 Z3292 128),(R u91 Z503 91),(R u91 Z503 91)⟩,⟨(R u71 Z1146 71),Z3911,(R u71 Z1146 71),(R u71 Z1146 71)⟩,Z1724,Z2346⟩,⟨⟨(R u6 Z644 6),Z3436,(R u6 Z644 6),(R u6 Z644 6)⟩,⟨Z1306,Z3981,Z1306,Z1306⟩,Z1850,(R u57 Z2502 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z2770,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨Z868,Z3635,Z868,Z868⟩,⟨Z1486,Z4086,Z1486,Z1486⟩,Z2060⟩,⟨⟨(R u1 Z382 1),(R u128 Z2899 128),(R u1 Z382 1),(R u1 Z382 1)⟩,⟨Z1032,Z3817,Z1032,Z1032⟩,⟨Z1592,(R Z4162 u60 60),Z1592,Z1592⟩,(R u112 Z2250 112)⟩,⟨⟨(R Z550 u44 44),(R u128 (R u112 Z3310 112) 128),(R Z550 u44 44),(R Z550 u44 44)⟩,⟨Z1184,(R Z3929 u53 53),Z1184,Z1184⟩,Z1751,(R u112 Z2369 112)⟩,⟨⟨(R u70 Z679 70),Z3488,(R u70 Z679 70),(R u70 Z679 70)⟩,⟨(R (R u91 Z1371 91) u123 123),Z4001,(R (R u91 Z1371 91) u123 123),(R (R u91 Z1371 91) u123 123)⟩,Z1895,Z2586⟩⟩,⟨⟨⟨(R u6 Z261 6),Z2800,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z897,Z3670,Z897,Z897⟩,⟨Z1510,Z4103,Z1510,Z1510⟩,(R u121 Z2104 121)⟩,⟨⟨Z425,(R u128 Z3097 128),Z425,Z425⟩,⟨(R u6 Z1069 6),Z3854,(R u6 Z1069 6),(R u6 Z1069 6)⟩,(R u1 Z1644 1),(R u112 Z2266 112)⟩,⟨⟨Z577,Z3337,Z577,Z577⟩,⟨(R u57 Z1223 57),Z3945,(R u57 Z1223 57),(R u57 Z1223 57)⟩,Z1786,(R u112 Z2410 112)⟩,⟨⟨(R u71 Z720 71),Z3519,(R u71 Z720 71),(R u71 Z720 71)⟩,⟨(R u91 Z1406 91),Z4018,(R u91 Z1406 91),(R u91 Z1406 91)⟩,(R u70 Z1935 70),Z2630⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z2687,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨(R u112 Z784 112),Z3585,(R u112 Z784 112),(R u112 Z784 112)⟩,⟨Z1436,Z4041,Z1436,Z1436⟩,(R u7 Z1978 7)⟩,⟨⟨(R u7 Z296 7),Z2843,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨Z953,Z3733,Z953,Z953⟩,⟨Z1534,Z4126,Z1534,Z1534⟩,Z2161⟩,⟨⟨Z468,Z3231,Z468,Z468⟩,⟨(R u7 Z1118 7),Z3897,(R u7 Z1118 7),(R u7 Z1118 7)⟩,Z1699,Z2320⟩,⟨⟨Z618,Z3410,Z618,Z618⟩,⟨Z1275,(R Z3969 u53 53),Z1275,Z1275⟩,Z1831,(R u128 (R u112 Z2469 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z2742,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨(R u65 Z832 65),Z3616,(R u65 Z832 65),(R u65 Z832 65)⟩,⟨Z1468,Z4059,Z1468,Z1468⟩,Z2023⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z2875,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨Z995,Z3778,Z995,Z995⟩,⟨(R u91 Z1567 91),(R Z4150 u60 60),(R u91 Z1567 91),(R u91 Z1567 91)⟩,(R Z2196 u59 59)⟩,⟨⟨(R u91 Z510 91),(R u128 (R u112 Z3296 112) 128),(R u91 Z510 91),(R u91 Z510 91)⟩,⟨(R u71 Z1153 71),Z3915,(R u71 Z1153 71),(R u71 Z1153 71)⟩,Z1731,(R u112 Z2356 112)⟩,⟨⟨(R u6 Z651 6),Z3443,(R u6 Z651 6),(R u6 Z651 6)⟩,⟨(R Z1317 u122 122),Z3987,(R Z1317 u122 122),(R Z1317 u122 122)⟩,Z1863,Z2547⟩⟩,⟨⟨⟨Z162,Z2780,Z162,Z162⟩,⟨Z875,Z3645,Z875,Z875⟩,⟨Z1491,Z4090,Z1491,Z1491⟩,(R u57 Z2072 57)⟩,⟨⟨(R u65 Z396 65),Z2908,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1039,Z3826,Z1039,Z1039⟩,⟨(R Z1609 u64 64),(R Z4166 u60 60),(R Z1609 u64 64),(R Z1609 u64 64)⟩,(R u112 Z2254 112)⟩,⟨⟨Z554,Z3319,Z554,Z554⟩,⟨Z1193,(R Z3933 u60 60),Z1193,Z1193⟩,Z1760,Z2380⟩,⟨⟨(R u7 Z691 7),Z3498,(R u7 Z691 7),(R u7 Z691 7)⟩,⟨Z1375,(R Z4005 u53 53),Z1375,Z1375⟩,Z1905,(R (R Z2592 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u70 Z271 70),Z2806,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨Z911,Z3689,Z911,Z911⟩,⟨Z1514,(R Z4108 u53 53),Z1514,Z1514⟩,Z2112⟩,⟨⟨Z433,(R u57 Z3112 57),Z433,Z433⟩,⟨(R u6 Z1076 6),Z3873,(R u6 Z1076 6),(R u6 Z1076 6)⟩,(R u1 Z1655 1),Z2273⟩,⟨⟨Z583,Z3352,Z583,Z583⟩,⟨(R u57 Z1235 57),Z3951,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z1796,(R u112 Z2414 112)⟩,⟨⟨(R u71 Z729 71),Z3534,(R u71 Z729 71),(R u71 Z729 71)⟩,⟨(R u91 Z1410 91),Z4022,(R u91 Z1410 91),(R u91 Z1410 91)⟩,(R u70 Z1944 70),(R (R Z2644 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z2691,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u1 Z798 1),Z3593,(R u1 Z798 1),(R u1 Z798 1)⟩,⟨Z1450,(R Z4045 u60 60),Z1450,Z1450⟩,(R u71 Z1993 71)⟩,⟨⟨(R u71 Z302 71),Z2847,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨(R Z973 u52 52),Z3746,(R Z973 u52 52),(R Z973 u52 52)⟩,⟨Z1543,Z4130,Z1543,Z1543⟩,(R Z2167 u122 122)⟩,⟨⟨Z473,(R Z3235 u64 64),Z473,Z473⟩,⟨(R u7 Z1126 7),Z3901,(R u7 Z1126 7),(R u7 Z1126 7)⟩,Z1707,(R Z2327 u125 125)⟩,⟨⟨(R Z627 u69 69),Z3417,(R Z627 u69 69),(R Z627 u69 69)⟩,⟨Z1290,(R Z3973 u60 60),Z1290,Z1290⟩,Z1837,(R u128 (R u112 Z2475 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z2751 u113 113) u125 125),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z847,Z3620,Z847,Z847⟩,⟨(R Z1478 u125 125),Z4077,(R Z1478 u125 125),(R Z1478 u125 125)⟩,(R u112 Z2039 112)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R Z2883 u64 64),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨Z1001,Z3784,Z1001,Z1001⟩,⟨Z1575,Z4154,Z1575,Z1575⟩,Z2209⟩,⟨⟨(R u91 Z519 91),(R u128 Z3301 128),(R u91 Z519 91),(R u91 Z519 91)⟩,⟨Z1163,Z3919,Z1163,Z1163⟩,Z1742,Z2360⟩,⟨⟨(R u70 Z664 70),Z3458,(R u70 Z664 70),(R u70 Z664 70)⟩,⟨(R Z1321 u122 122),Z3991,(R Z1321 u122 122),(R Z1321 u122 122)⟩,Z1880,(R (R Z2562 u52 52) u58 58)⟩⟩,⟨⟨⟨Z189,Z2785,Z189,Z189⟩,⟨Z882,Z3654,Z882,Z882⟩,⟨Z1496,Z4095,Z1496,Z1496⟩,(R u57 Z2080 57)⟩,⟨⟨(R u65 Z405 65),(R u57 Z2926 57),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z1048,Z3830,Z1048,Z1048⟩,(R Z1613 u64 64),Z2258⟩,⟨⟨Z558,Z3323,Z558,Z558⟩,⟨Z1202,Z3937,Z1202,Z1202⟩,Z1773,Z2395⟩,⟨⟨(R u7 Z700 7),Z3505,(R u7 Z700 7),(R u7 Z700 7)⟩,⟨Z1392,(R Z4009 u60 60),Z1392,Z1392⟩,(R u6 Z1915 6),Z2613⟩⟩,⟨⟨⟨(R u70 Z275 70),Z2814,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u91 Z926 91),Z3707,(R u91 Z926 91),(R u91 Z926 91)⟩,⟨Z1519,Z4112,Z1519,Z1519⟩,Z2126⟩,⟨⟨Z442,Z3158,Z442,Z442⟩,⟨(R u70 Z1089 70),Z3877,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R u65 Z1670 65),Z2285⟩,⟨⟨Z590,Z3375,Z590,Z590⟩,⟨(R u121 Z1251 121),Z3955,(R u121 Z1251 121),(R u121 Z1251 121)⟩,Z1800,Z2419⟩,⟨⟨Z739,Z3550,Z739,Z739⟩,⟨Z1414,(R Z4027 u53 53),Z1414,Z1414⟩,(R u70 Z1951 70),Z2675⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z2695,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u1 Z806 1),Z3602,(R u1 Z806 1),(R u1 Z806 1)⟩,⟨Z1454,Z4050,Z1454,Z1454⟩,(R u71 Z2000 71)⟩,⟨⟨(R u71 Z310 71),Z2854,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R Z977 u52 52),Z3756,(R Z977 u52 52),(R Z977 u52 52)⟩,⟨(R Z1555 u27 27),(R Z4135 u53 53),(R Z1555 u27 27),(R Z1555 u27 27)⟩,Z2181⟩,⟨⟨Z487,(R u128 Z3247 128),Z487,Z487⟩,⟨Z1132,Z3905,Z1132,Z1132⟩,Z1718,Z2335⟩,⟨⟨(R u6 Z635 6),Z3427,(R u6 Z635 6),(R u6 Z635 6)⟩,⟨(R Z1294 u58 58),Z3977,(R Z1294 u58 58),(R Z1294 u58 58)⟩,Z1846,(R u112 Z2483 112)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z2765,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨Z858,Z3627,Z858,Z858⟩,⟨Z1482,Z4081,Z1482,Z1482⟩,(R u112 Z2048 112)⟩,⟨⟨(R u1 Z373 1),Z2888,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1015,Z3791,Z1015,Z1015⟩,⟨Z1584,(R Z4158 u53 53),Z1584,Z1584⟩,(R Z2219 u123 123)⟩,⟨⟨Z529,(R u128 (R u112 Z3306 112) 128),Z529,Z529⟩,⟨Z1174,Z3925,Z1174,Z1174⟩,Z1746,Z2365⟩,⟨⟨(R u70 Z673 70),Z3469,(R u70 Z673 70),(R u70 Z673 70)⟩,⟨(R u91 Z1354 91),Z3995,(R u91 Z1354 91),(R u91 Z1354 91)⟩,Z1886,(R (R Z2567 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 Z257 6),Z2791,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z892,Z3661,Z892,Z892⟩,⟨Z1502,(R Z4099 u60 60),Z1502,Z1502⟩,(R u121 Z2096 121)⟩,⟨⟨(R u65 Z412 65),(R u121 Z2944 121),(R u65 Z412 65),(R u65 Z412 65)⟩,⟨(R Z1056 u69 69),Z3837,(R Z1056 u69 69),(R Z1056 u69 69)⟩,(R u128 Z1626 128),(R u112 Z2262 112)⟩,⟨⟨Z569,Z3328,Z569,Z569⟩,⟨Z1213,Z3941,Z1213,Z1213⟩,Z1778,Z2401⟩,⟨⟨(R u7 Z706 7),Z3512,(R u7 Z706 7),(R u7 Z706 7)⟩,⟨(R u91 Z1402 91),Z4013,(R u91 Z1402 91),(R u91 Z1402 91)⟩,(R u6 Z1923 6),(R (R Z2619 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z2829 u53 53),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u91 Z933 91),Z3713,(R u91 Z933 91),(R u91 Z933 91)⟩,⟨Z1525,Z4117,Z1525,Z1525⟩,(R (R Z2141 u44 44) u58 58)⟩,⟨⟨Z451,(R (R Z3181 u58 58) u64 64),Z451,Z451⟩,⟨(R u70 Z1097 70),Z3881,(R u70 Z1097 70),(R u70 Z1097 70)⟩,(R u65 Z1681 65),Z2302⟩,⟨⟨(R Z601 u5 5),Z3382,(R Z601 u5 5),(R Z601 u5 5)⟩,⟨(R u121 (R u91 Z1258 91) 121),Z3959,(R u121 (R u91 Z1258 91) 121),(R u121 (R u91 Z1258 91) 121)⟩,(R Z1821 u44 44),Z2424⟩,⟨⟨(R Z761 u48 48),Z3564,(R Z761 u48 48),(R Z761 u48 48)⟩,⟨Z1418,Z4031,Z1418,Z1418⟩,(R u7 Z1965 7),Z2679⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z2684,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u112 Z775 112),Z3581,(R u112 Z775 112),(R u112 Z775 112)⟩,⟨Z1428,Z4037,Z1428,Z1428⟩,(R u7 Z1974 7)⟩,⟨⟨(R u7 Z293 7),Z2838,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨Z947,Z3721,Z947,Z947⟩,⟨Z1531,Z4122,Z1531,Z1531⟩,Z2148⟩,⟨⟨Z460,(R (R Z3209 u122 122) u125 125),Z460,Z460⟩,⟨Z1105,Z3886,Z1105,Z1105⟩,Z1695,Z2313⟩,⟨⟨Z612,Z3390,Z612,Z612⟩,⟨Z1271,Z3966,Z1271,Z1271⟩,Z1826,(R u128 (R u112 Z2464 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z2729,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨(R u65 Z824 65),Z3613,(R u65 Z824 65),(R u65 Z824 65)⟩,⟨Z1462,Z4056,Z1462,Z1462⟩,Z2011⟩,⟨⟨Z315,Z2862,Z315,Z315⟩,⟨Z990,Z3769,Z990,Z990⟩,⟨Z1563,Z4147,Z1563,Z1563⟩,(R (R Z2193 u44 44) u59 59)⟩,⟨⟨Z504,(R u128 (R u112 Z3293 112) 128),Z504,Z504⟩,⟨(R u71 Z1148 71),Z3912,(R u71 Z1148 71),(R u71 Z1148 71)⟩,Z1725,Z2348⟩,⟨⟨(R u6 Z647 6),Z3437,(R u6 Z647 6),(R u6 Z647 6)⟩,⟨Z1307,Z3982,Z1307,Z1307⟩,Z1851,(R u57 Z2503 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z2771,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z870,Z3641,Z870,Z870⟩,⟨Z1487,(R Z4087 u60 60),Z1487,Z1487⟩,Z2064⟩,⟨⟨(R u1 Z385 1),(R u128 Z2900 128),(R u1 Z385 1),(R u1 Z385 1)⟩,⟨Z1034,Z3823,Z1034,Z1034⟩,⟨Z1595,Z4163,Z1595,Z1595⟩,Z2251⟩,⟨⟨(R Z551 u44 44),(R u128 Z3312 128),(R Z551 u44 44),(R Z551 u44 44)⟩,⟨Z1186,(R Z3930 u53 53),Z1186,Z1186⟩,Z1752,(R u112 Z2371 112)⟩,⟨⟨Z682,Z3489,Z682,Z682⟩,⟨(R (R u91 Z1372 91) u123 123),Z4002,(R (R u91 Z1372 91) u123 123),(R (R u91 Z1372 91) u123 123)⟩,(R Z1900 u69 69),(R (R Z2588 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z262 6),Z2801,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨Z898,Z3677,Z898,Z898⟩,⟨Z1511,Z4104,Z1511,Z1511⟩,(R u121 Z2106 121)⟩,⟨⟨Z427,(R (R Z3102 u122 122) u123 123),Z427,Z427⟩,⟨(R u6 Z1071 6),Z3861,(R u6 Z1071 6),(R u6 Z1071 6)⟩,(R u1 Z1647 1),(R u112 Z2267 112)⟩,⟨⟨Z578,Z3339,Z578,Z578⟩,⟨(R u57 Z1225 57),Z3946,(R u57 Z1225 57),(R u57 Z1225 57)⟩,Z1789,(R u112 Z2411 112)⟩,⟨⟨(R u71 Z723 71),Z3521,(R u71 Z723 71),(R u71 Z723 71)⟩,⟨(R u91 Z1407 91),Z4019,(R u91 Z1407 91),(R u91 Z1407 91)⟩,(R u70 Z1938 70),Z2639⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z2688,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z786,Z3586,Z786,Z786⟩,⟨Z1438,Z4042,Z1438,Z1438⟩,Z1979⟩,⟨⟨(R u7 Z297 7),Z2844,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨Z962,Z3735,Z962,Z962⟩,⟨Z1536,(R Z4127 u53 53),Z1536,Z1536⟩,(R Z2164 u122 122)⟩,⟨⟨Z469,(R (R Z3232 u59 59) u64 64),Z469,Z469⟩,⟨(R u7 Z1120 7),Z3898,(R u7 Z1120 7),(R u7 Z1120 7)⟩,Z1701,(R Z2323 u125 125)⟩,⟨⟨Z619,Z3412,Z619,Z619⟩,⟨Z1277,(R Z3970 u53 53),Z1277,Z1277⟩,Z1832,(R u128 (R u112 Z2471 112) 128)⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R (R Z2747 u113 113) u125 125),(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨(R u65 Z835 65),Z3617,(R u65 Z835 65),(R u65 Z835 65)⟩,⟨Z1471,(R Z4060 u60 60),Z1471,Z1471⟩,(R Z2033 u48 48)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R (R Z2880 u52 52) u64 64),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨Z998,Z3780,Z998,Z998⟩,⟨(R u91 Z1571 91),Z4151,(R u91 Z1571 91),(R u91 Z1571 91)⟩,Z2198⟩,⟨⟨(R u91 Z512 91),(R u128 Z3297 128),(R u91 Z512 91),(R u91 Z512 91)⟩,⟨(R u71 Z1155 71),Z3916,(R u71 Z1155 71),(R u71 Z1155 71)⟩,Z1733,(R u112 Z2357 112)⟩,⟨⟨(R u6 Z653 6),Z3445,(R u6 Z653 6),(R u6 Z653 6)⟩,⟨(R Z1318 u122 122),Z3988,(R Z1318 u122 122),(R Z1318 u122 122)⟩,(R (R Z1875 u5 5) u53 53),Z2548⟩⟩,⟨⟨⟨Z163,Z2782,Z163,Z163⟩,⟨Z876,Z3651,Z876,Z876⟩,⟨Z1492,Z4091,Z1492,Z1492⟩,(R u57 Z2074 57)⟩,⟨⟨(R u65 Z399 65),(R u57 Z2923 57),(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1041,Z3827,Z1041,Z1041⟩,⟨(R Z1610 u64 64),Z4167,(R Z1610 u64 64),(R Z1610 u64 64)⟩,(R u112 Z2255 112)⟩,⟨⟨Z555,Z3320,Z555,Z555⟩,⟨Z1194,(R Z3934 u60 60),Z1194,Z1194⟩,Z1763,Z2382⟩,⟨⟨(R u7 Z694 7),Z3500,(R u7 Z694 7),(R u7 Z694 7)⟩,⟨Z1386,(R Z4006 u53 53),Z1386,Z1386⟩,(R u6 Z1909 6),(R Z2593 u122 122)⟩⟩,⟨⟨⟨(R u70 Z272 70),Z2811,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z919 u27 27),Z3690,(R Z919 u27 27),(R Z919 u27 27)⟩,⟨Z1516,Z4109,Z1516,Z1516⟩,Z2117⟩,⟨⟨Z434,(R u57 Z3117 57),Z434,Z434⟩,⟨(R u6 Z1077 6),Z3874,(R u6 Z1077 6),(R u6 Z1077 6)⟩,(R u1 Z1656 1),Z2276⟩,⟨⟨Z584,Z3357,Z584,Z584⟩,⟨(R Z1237 u27 27),Z3952,(R Z1237 u27 27),(R Z1237 u27 27)⟩,Z1797,(R u112 Z2415 112)⟩,⟨⟨(R u71 Z730 71),Z3540,(R u71 Z730 71),(R u71 Z730 71)⟩,⟨(R u91 Z1411 91),Z4023,(R u91 Z1411 91),(R u91 Z1411 91)⟩,(R u70 Z1947 70),(R Z2645 u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z2692,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R u1 Z800 1),Z3595,(R u1 Z800 1),(R u1 Z800 1)⟩,⟨Z1451,Z4046,Z1451,Z1451⟩,(R u71 Z1994 71)⟩,⟨⟨(R u71 Z303 71),Z2849,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R Z974 u52 52),Z3749,(R Z974 u52 52),(R Z974 u52 52)⟩,⟨Z1544,Z4131,Z1544,Z1544⟩,(R Z2168 u122 122)⟩,⟨⟨Z474,(R (R Z3236 u59 59) u64 64),Z474,Z474⟩,⟨(R u7 Z1127 7),Z3902,(R u7 Z1127 7),(R u7 Z1127 7)⟩,Z1710,(R Z2328 u125 125)⟩,⟨⟨(R Z628 u69 69),Z3422,(R Z628 u69 69),(R Z628 u69 69)⟩,⟨(R Z1291 u58 58),(R Z3974 u60 60),(R Z1291 u58 58),(R Z1291 u58 58)⟩,Z1839,(R u128 (R u112 Z2477 112) 128)⟩⟩,⟨⟨⟨Z88,(R (R Z2752 u113 113) u125 125),Z88,Z88⟩,⟨Z849,Z3621,Z849,Z849⟩,⟨(R Z1479 u125 125),Z4078,(R Z1479 u125 125),(R Z1479 u125 125)⟩,(R u112 Z2042 112)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),(R (R Z2884 u52 52) u64 64),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨Z1002,Z3786,Z1002,Z1002⟩,⟨Z1576,(R Z4155 u60 60),Z1576,Z1576⟩,Z2211⟩,⟨⟨Z522,(R u128 (R u112 Z3302 112) 128),Z522,Z522⟩,⟨Z1168,Z3920,Z1168,Z1168⟩,Z1743,Z2361⟩,⟨⟨(R u70 Z667 70),Z3462,(R u70 Z667 70),(R u70 Z667 70)⟩,⟨(R u91 Z1350 91),Z3992,(R u91 Z1350 91),(R u91 Z1350 91)⟩,Z1881,(R (R Z2563 u52 52) u58 58)⟩⟩,⟨⟨⟨Z190,Z2786,Z190,Z190⟩,⟨Z884,Z3656,Z884,Z884⟩,⟨Z1497,Z4096,Z1497,Z1497⟩,(R u57 Z2081 57)⟩,⟨⟨(R u65 Z408 65),(R u57 Z2927 57),(R u65 Z408 65),(R u65 Z408 65)⟩,⟨(R Z1051 u69 69),Z3832,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R u128 Z1617 128),Z2259⟩,⟨⟨Z559,Z3324,Z559,Z559⟩,⟨Z1207,Z3938,Z1207,Z1207⟩,Z1774,Z2396⟩,⟨⟨(R u7 Z701 7),Z3508,(R u7 Z701 7),(R u7 Z701 7)⟩,⟨(R (R Z1398 u27 27) u60 60),(R Z4010 u60 60),(R (R Z1398 u27 27) u60 60),(R (R Z1398 u27 27) u60 60)⟩,(R u6 Z1918 6),(R (R Z2615 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z2815,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨Z928,Z3708,Z928,Z928⟩,⟨Z1520,Z4113,Z1520,Z1520⟩,Z2135⟩,⟨⟨Z443,Z3178,Z443,Z443⟩,⟨(R u70 Z1091 70),Z3878,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R u65 Z1673 65),Z2297⟩,⟨⟨Z593,Z3376,Z593,Z593⟩,⟨(R u121 Z1252 121),Z3956,(R u121 Z1252 121),(R u121 Z1252 121)⟩,Z1806,Z2420⟩,⟨⟨Z742,Z3557,Z742,Z742⟩,⟨Z1415,Z4028,Z1415,Z1415⟩,Z1952,Z2676⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z2696,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R u1 Z808 1),Z3606,(R u1 Z808 1),(R u1 Z808 1)⟩,⟨Z1456,Z4051,Z1456,Z1456⟩,(R u71 Z2002 71)⟩,⟨⟨(R u71 Z311 71),Z2855,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z979,Z3757,Z979,Z979⟩,⟨(R Z1559 u27 27),Z4136,(R Z1559 u27 27),(R Z1559 u27 27)⟩,Z2183⟩,⟨⟨(R Z495 u27 27),Z3257,(R Z495 u27 27),(R Z495 u27 27)⟩,⟨(R u71 Z1139 71),Z3906,(R u71 Z1139 71),(R u71 Z1139 71)⟩,Z1720,Z2336⟩,⟨⟨(R u6 Z638 6),Z3432,(R u6 Z638 6),(R u6 Z638 6)⟩,⟨(R Z1295 u58 58),Z3978,(R Z1295 u58 58),(R Z1295 u58 58)⟩,Z1847,(R u57 Z2490 57)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z2766,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨Z860,Z3629,Z860,Z860⟩,⟨Z1483,Z4083,Z1483,Z1483⟩,Z2049⟩,⟨⟨(R u1 Z376 1),(R u128 Z2890 128),(R u1 Z376 1),(R u1 Z376 1)⟩,⟨(R Z1025 u5 5),Z3792,(R Z1025 u5 5),(R Z1025 u5 5)⟩,⟨Z1587,(R (R Z4159 u53 53) u60 60),Z1587,Z1587⟩,(R Z2220 u123 123)⟩,⟨⟨Z530,(R u128 (R u112 Z3307 112) 128),Z530,Z530⟩,⟨Z1176,Z3926,Z1176,Z1176⟩,Z1747,(R u112 Z2366 112)⟩,⟨⟨(R u70 Z674 70),Z3470,(R u70 Z674 70),(R u70 Z674 70)⟩,⟨(R u91 Z1356 91),Z3996,(R u91 Z1356 91),(R u91 Z1356 91)⟩,Z1889,Z2579⟩⟩,⟨⟨⟨(R u6 Z258 6),Z2792,(R u6 Z258 6),(R u6 Z258 6)⟩,⟨Z894,Z3663,Z894,Z894⟩,⟨Z1506,Z4100,Z1506,Z1506⟩,(R u121 Z2098 121)⟩,⟨⟨Z417,(R (R (R (R u121 (R Z2945 u113 113) 121) u122 122) u123 123) u125 125),Z417,Z417⟩,⟨Z1057,Z3839,Z1057,Z1057⟩,(R u128 Z1629 128),Z2263⟩,⟨⟨Z574,Z3331,Z574,Z574⟩,⟨Z1214,Z3942,Z1214,Z1214⟩,Z1780,(R Z2404 u48 48)⟩,⟨⟨Z709,Z3514,Z709,Z709⟩,⟨(R u91 Z1403 91),Z4014,(R u91 Z1403 91),(R u91 Z1403 91)⟩,(R u6 Z1924 6),(R Z2620 u59 59)⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),(R Z2832 u53 53),(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u91 Z935 91),Z3715,(R u91 Z935 91),(R u91 Z935 91)⟩,⟨Z1526,(R Z4118 u53 53),Z1526,Z1526⟩,(R Z2142 u58 58)⟩,⟨⟨Z453,(R Z3182 u64 64),Z453,Z453⟩,⟨(R u70 Z1099 70),Z3882,(R u70 Z1099 70),(R u70 Z1099 70)⟩,(R u65 Z1684 65),Z2304⟩,⟨⟨(R Z602 u5 5),Z3384,(R Z602 u5 5),(R Z602 u5 5)⟩,⟨(R u121 Z1260 121),Z3960,(R u121 Z1260 121),(R u121 Z1260 121)⟩,(R Z1822 u52 52),Z2425⟩,⟨⟨(R Z763 u48 48),Z3566,(R Z763 u48 48),(R Z763 u48 48)⟩,⟨Z1419,Z4032,Z1419,Z1419⟩,(R u7 Z1967 7),Z2680⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z2685,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨(R u112 Z778 112),Z3582,(R u112 Z778 112),(R u112 Z778 112)⟩,⟨Z1431,Z4038,Z1431,Z1431⟩,(R u7 Z1976 7)⟩,⟨⟨(R u7 Z294 7),Z2839,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨Z951,Z3722,Z951,Z951⟩,⟨Z1532,Z4123,Z1532,Z1532⟩,Z2150⟩,⟨⟨Z463,Z3211,Z463,Z463⟩,⟨Z1110,Z3895,Z1110,Z1110⟩,Z1696,Z2315⟩,⟨⟨Z613,Z3405,Z613,Z613⟩,⟨Z1272,Z3967,Z1272,Z1272⟩,Z1827,(R u128 (R u112 Z2467 112) 128)⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z2730,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨(R u65 Z826 65),Z3614,(R u65 Z826 65),(R u65 Z826 65)⟩,⟨Z1465,Z4057,Z1465,Z1465⟩,Z2014⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z2863,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨Z991,Z3775,Z991,Z991⟩,⟨(R u91 Z1565 91),(R Z4148 u53 53),(R u91 Z1565 91),(R u91 Z1565 91)⟩,(R (R Z2194 u44 44) u59 59)⟩,⟨⟨(R u91 Z506 91),(R u128 Z3294 128),(R u91 Z506 91),(R u91 Z506 91)⟩,⟨(R u71 Z1150 71),Z3913,(R u71 Z1150 71),(R u71 Z1150 71)⟩,Z1727,(R Z2351 u48 48)⟩,⟨⟨(R u6 Z648 6),Z3439,(R u6 Z648 6),(R u6 Z648 6)⟩,⟨Z1309,Z3983,Z1309,Z1309⟩,Z1852,(R Z2511 u53 53)⟩⟩,⟨⟨⟨Z141,(R Z2776 u53 53),Z141,Z141⟩,⟨Z872,Z3642,Z872,Z872⟩,⟨Z1488,Z4088,Z1488,Z1488⟩,(R u57 Z2067 57)⟩,⟨⟨(R u1 Z386 1),(R u128 Z2902 128),(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1035,Z3824,Z1035,Z1035⟩,⟨Z1601,Z4164,Z1601,Z1601⟩,Z2252⟩,⟨⟨(R Z552 u44 44),Z3317,(R Z552 u44 44),(R Z552 u44 44)⟩,⟨Z1187,Z3931,Z1187,Z1187⟩,Z1754,Z2372⟩,⟨⟨Z686,Z3491,Z686,Z686⟩,⟨(R (R u91 Z1373 91) u123 123),Z4003,(R (R u91 Z1373 91) u123 123),(R (R u91 Z1373 91) u123 123)⟩,(R Z1901 u69 69),(R (R Z2589 u113 113) u122 122)⟩⟩,⟨⟨⟨(R u6 Z263 6),Z2803,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨Z902,Z3683,Z902,Z902⟩,⟨Z1512,Z4106,Z1512,Z1512⟩,(R u121 Z2107 121)⟩,⟨⟨Z428,(R u57 Z3106 57),Z428,Z428⟩,⟨(R u6 Z1073 6),Z3866,(R u6 Z1073 6),(R u6 Z1073 6)⟩,(R u1 Z1650 1),(R u112 Z2268 112)⟩,⟨⟨Z579,Z3341,Z579,Z579⟩,⟨(R u57 Z1226 57),Z3947,(R u57 Z1226 57),(R u57 Z1226 57)⟩,Z1794,(R u112 Z2412 112)⟩,⟨⟨(R u71 Z726 71),Z3522,(R u71 Z726 71),(R u71 Z726 71)⟩,⟨(R u91 Z1408 91),Z4020,(R u91 Z1408 91),(R u91 Z1408 91)⟩,(R u70 Z1940 70),(R (R Z2641 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z2689,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z792,Z3589,Z792,Z792⟩,⟨Z1440,(R Z4043 u53 53),Z1440,Z1440⟩,(R u71 Z1988 71)⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z2845,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨Z963,Z3739,Z963,Z963⟩,⟨Z1537,Z4128,Z1537,Z1537⟩,Z2165⟩,⟨⟨Z471,(R (R Z3233 u59 59) u64 64),Z471,Z471⟩,⟨(R u7 Z1122 7),Z3899,(R u7 Z1122 7),(R u7 Z1122 7)⟩,Z1704,(R Z2325 u125 125)⟩,⟨⟨Z622,Z3413,Z622,Z622⟩,⟨Z1280,Z3971,Z1280,Z1280⟩,Z1833,(R u112 Z2472 112)⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z2748 u113 113) u125 125),(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨(R Z840 u113 113),Z3618,(R Z840 u113 113),(R Z840 u113 113)⟩,⟨(R Z1476 u125 125),Z4061,(R Z1476 u125 125),(R Z1476 u125 125)⟩,(R Z2035 u48 48)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R (R Z2881 u52 52) u64 64),(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨Z999,Z3782,Z999,Z999⟩,⟨(R u91 Z1572 91),Z4152,(R u91 Z1572 91),(R u91 Z1572 91)⟩,Z2200⟩,⟨⟨Z513,(R u128 (R u112 Z3298 112) 128),Z513,Z513⟩,⟨(R u71 Z1156 71),Z3917,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1736,(R u112 Z2358 112)⟩,⟨⟨Z656,Z3446,Z656,Z656⟩,⟨(R Z1319 u122 122),Z3989,(R Z1319 u122 122),(R Z1319 u122 122)⟩,(R (R Z1876 u5 5) u53 53),Z2551⟩⟩,⟨⟨⟨Z187,Z2783,Z187,Z187⟩,⟨Z878,Z3652,Z878,Z878⟩,⟨Z1493,Z4092,Z1493,Z1493⟩,(R u57 Z2076 57)⟩,⟨⟨(R u65 Z402 65),(R u57 Z2924 57),(R u65 Z402 65),(R u65 Z402 65)⟩,⟨Z1043,Z3828,Z1043,Z1043⟩,(R Z1611 u64 64),(R u112 Z2256 112)⟩,⟨⟨Z556,Z3321,Z556,Z556⟩,⟨Z1196,Z3935,Z1196,Z1196⟩,Z1768,Z2393⟩,⟨⟨(R u7 Z695 7),Z3501,(R u7 Z695 7),(R u7 Z695 7)⟩,⟨Z1387,Z4007,Z1387,Z1387⟩,(R u6 Z1912 6),Z2594⟩⟩,⟨⟨⟨(R u70 Z273 70),Z2812,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨(R Z924 u27 27),Z3691,(R Z924 u27 27),(R Z924 u27 27)⟩,⟨Z1517,(R Z4110 u60 60),Z1517,Z1517⟩,Z2122⟩,⟨⟨Z437,(R u57 Z3118 57),Z437,Z437⟩,⟨Z1079,Z3875,Z1079,Z1079⟩,(R u1 Z1659 1),Z2280⟩,⟨⟨Z586,Z3372,Z586,Z586⟩,⟨(R u121 (R u91 Z1246 91) 121),Z3953,(R u121 (R u91 Z1246 91) 121),(R u121 (R u91 Z1246 91) 121)⟩,Z1798,(R u112 Z2416 112)⟩,⟨⟨(R u71 Z732 71),Z3545,(R u71 Z732 71),(R u71 Z732 71)⟩,⟨Z1412,Z4025,Z1412,Z1412⟩,(R u70 Z1949 70),(R (R Z2646 u113 113) u123 123)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z2693,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨(R u1 Z802 1),Z3596,(R u1 Z802 1),(R u1 Z802 1)⟩,⟨Z1452,Z4047,Z1452,Z1452⟩,(R u71 Z1997 71)⟩,⟨⟨(R u71 Z308 71),Z2850,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R Z975 u52 52),Z3752,(R Z975 u52 52),(R Z975 u52 52)⟩,⟨Z1549,Z4133,Z1549,Z1549⟩,(R Z2169 u122 122)⟩,⟨⟨Z478,(R Z3237 u59 59),Z478,Z478⟩,⟨(R u7 Z1129 7),Z3903,(R u7 Z1129 7),(R u7 Z1129 7)⟩,Z1715,Z2329⟩,⟨⟨(R Z632 u69 69),Z3424,(R Z632 u69 69),(R Z632 u69 69)⟩,⟨(R Z1292 u58 58),Z3975,(R Z1292 u58 58),(R Z1292 u58 58)⟩,Z1840,(R u128 (R u112 Z2478 112) 128)⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z2753,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z854,Z3623,Z854,Z854⟩,⟨(R Z1480 u125 125),Z4079,(R Z1480 u125 125),(R Z1480 u125 125)⟩,Z2043⟩,⟨⟨Z368,(R (R Z2885 u52 52) u64 64),Z368,Z368⟩,⟨Z1003,Z3787,Z1003,Z1003⟩,⟨(R u91 Z1578 91),Z4156,(R u91 Z1578 91),(R u91 Z1578 91)⟩,Z2214⟩,⟨⟨Z527,(R u128 Z3303 128),Z527,Z527⟩,⟨Z1170,Z3921,Z1170,Z1170⟩,Z1744,Z2362⟩,⟨⟨(R u70 Z668 70),Z3465,(R u70 Z668 70),(R u70 Z668 70)⟩,⟨(R u91 Z1351 91),Z3993,(R u91 Z1351 91),(R u91 Z1351 91)⟩,Z1883,(R (R Z2565 u52 52) u58 58)⟩⟩,⟨⟨⟨(R u6 Z255 6),Z2787,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨Z886,Z3658,Z886,Z886⟩,⟨Z1499,(R Z4097 u53 53),Z1499,Z1499⟩,(R u57 Z2083 57)⟩,⟨⟨(R u65 Z409 65),(R u57 Z2928 57),(R u65 Z409 65),(R u65 Z409 65)⟩,⟨(R Z1053 u69 69),Z3833,(R Z1053 u69 69),(R Z1053 u69 69)⟩,(R u128 Z1620 128),(R u112 Z2260 112)⟩,⟨⟨Z564,Z3325,Z564,Z564⟩,⟨Z1210,Z3939,Z1210,Z1210⟩,Z1775,Z2398⟩,⟨⟨(R u7 Z703 7),Z3509,(R u7 Z703 7),(R u7 Z703 7)⟩,⟨(R (R Z1399 u27 27) u60 60),Z4011,(R (R Z1399 u27 27) u60 60),(R (R Z1399 u27 27) u60 60)⟩,(R u6 Z1920 6),(R (R Z2616 u52 52) u59 59)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2823,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u91 Z929 91),Z3710,(R u91 Z929 91),(R u91 Z929 91)⟩,⟨Z1522,Z4114,Z1522,Z1522⟩,(R (R Z2138 u44 44) u58 58)⟩,⟨⟨Z448,(R (R Z3179 u58 58) u64 64),Z448,Z448⟩,⟨(R u70 Z1093 70),Z3879,(R u70 Z1093 70),(R u70 Z1093 70)⟩,(R u65 Z1675 65),Z2299⟩,⟨⟨Z596,Z3378,Z596,Z596⟩,⟨(R u121 (R u91 Z1255 91) 121),Z3957,(R u121 (R u91 Z1255 91) 121),(R u121 (R u91 Z1255 91) 121)⟩,Z1812,Z2421⟩,⟨⟨Z745,Z3559,Z745,Z745⟩,⟨Z1416,(R Z4029 u60 60),Z1416,Z1416⟩,Z1958,Z2677⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z2697,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u1 Z809 1),Z3608,(R u1 Z809 1),(R u1 Z809 1)⟩,⟨Z1457,Z4052,Z1457,Z1457⟩,(R u71 Z2003 71)⟩,⟨⟨(R u71 Z312 71),Z2856,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z981,Z3763,Z981,Z981⟩,⟨(R Z1560 u27 27),(R Z4137 u60 60),(R Z1560 u27 27),(R Z1560 u27 27)⟩,Z2188⟩,⟨⟨(R Z498 u27 27),(R (R Z3263 u123 123) u125 125),(R Z498 u27 27),(R Z498 u27 27)⟩,⟨(R u71 Z1142 71),Z3907,(R u71 Z1142 71),(R u71 Z1142 71)⟩,Z1721,Z2337⟩,⟨⟨(R u6 Z641 6),Z3433,(R u6 Z641 6),(R u6 Z641 6)⟩,⟨Z1297,Z3979,Z1297,Z1297⟩,Z1848,(R u57 Z2496 57)⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z2767,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨Z863,Z3632,Z863,Z863⟩,⟨Z1484,Z4084,Z1484,Z1484⟩,(R u112 Z2051 112)⟩,⟨⟨(R u1 Z377 1),(R u128 Z2893 128),(R u1 Z377 1),(R u1 Z377 1)⟩,⟨(R (R Z1027 u5 5) u53 53),Z3811,(R (R Z1027 u5 5) u53 53),(R (R Z1027 u5 5) u53 53)⟩,⟨Z1589,(R Z4160 u53 53),Z1589,Z1589⟩,(R Z2221 u123 123)⟩,⟨⟨Z532,(R u128 Z3308 128),Z532,Z532⟩,⟨Z1178,Z3927,Z1178,Z1178⟩,Z1748,(R u112 Z2367 112)⟩,⟨⟨(R u70 Z676 70),Z3471,(R u70 Z676 70),(R u70 Z676 70)⟩,⟨(R u91 Z1365 91),Z3997,(R u91 Z1365 91),(R u91 Z1365 91)⟩,Z1890,Z2580⟩⟩,⟨⟨⟨(R u6 Z259 6),Z2796,(R u6 Z259 6),(R u6 Z259 6)⟩,⟨Z895,Z3665,Z895,Z895⟩,⟨Z1508,Z4101,Z1508,Z1508⟩,(R u121 Z2100 121)⟩,⟨⟨Z421,(R u128 Z3095 128),Z421,Z421⟩,⟨(R u6 Z1063 6),Z3840,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1634,Z2264⟩,⟨⟨Z575,Z3333,Z575,Z575⟩,⟨Z1215,Z3943,Z1215,Z1215⟩,Z1783,(R Z2406 u48 48)⟩,⟨⟨(R u71 Z714 71),Z3515,(R u71 Z714 71),(R u71 Z714 71)⟩,⟨(R u91 Z1404 91),Z4015,(R u91 Z1404 91),(R u91 Z1404 91)⟩,(R u6 Z1925 6),Z2626⟩⟩,⟨⟨⟨(R u7 Z285 7),Z2833,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨Z937,Z3716,Z937,Z937⟩,⟨Z1528,Z4119,Z1528,Z1528⟩,(R (R Z2143 u44 44) u58 58)⟩,⟨⟨Z454,(R (R Z3184 u58 58) u64 64),Z454,Z454⟩,⟨(R u70 Z1100 70),Z3883,(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1687 u113 113),Z2307⟩,⟨⟨Z607,Z3385,Z607,Z607⟩,⟨(R u121 Z1261 121),Z3961,(R u121 Z1261 121),(R u121 Z1261 121)⟩,(R (R Z1823 u44 44) u52 52),Z2427⟩,⟨⟨Z766,Z3568,Z766,Z766⟩,⟨Z1420,Z4034,Z1420,Z1420⟩,(R u7 Z1968 7),Z2681⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2471401 ok2471401)
