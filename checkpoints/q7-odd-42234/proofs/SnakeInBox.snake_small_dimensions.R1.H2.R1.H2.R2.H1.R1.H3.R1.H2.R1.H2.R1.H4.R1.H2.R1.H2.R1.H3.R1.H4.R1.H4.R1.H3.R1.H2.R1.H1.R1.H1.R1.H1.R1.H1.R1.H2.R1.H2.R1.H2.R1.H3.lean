import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2458864 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3309861) (lf 286725) (lf 286725)) (node (lf 6641602578041397330052) (lf 16912449553) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 97926681079912863791333380) (lf 7181459491)) (node (node (lf 253959) (lf 3211601) (lf 253959) (lf 253959)) (node (lf 11611234469) (lf 131953878499386) (lf 11611234469) (lf 11611234469)) (lf 12175256455500821782594) (lf 61030211084387)) (node (node (lf 47830433718291) (lf 3506545) (lf 47830433718291) (lf 47830433718291)) (lf 1499191) (lf 5839151171) (lf 132507192058031)) (node (node (lf 14832345243) (lf 1187847) (lf 14832345243) (lf 14832345243)) (lf 106115557187757) (lf 999920078253801626) (lf 16913465536))) (node (node (node (lf 1597587) (lf 3244337) (lf 1597587) (lf 1597587)) (node (lf 127004935774371) (lf 138548666662936) (lf 127004935774371) (lf 127004935774371)) (lf 1630279) (lf 129757943210148)) (node (node (lf 927837191354318982) (lf 3424599) (lf 927837191354318982) (lf 927837191354318982)) (node (lf 4228243495) (lf 126457259802696) (lf 4228243495) (lf 4228243495)) (lf 6241755205) (lf 62129722712141)) (node (node (lf 6715326495144419672198) (lf 3187075) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12282405017) (lf 119311307415701) (lf 16175194321)) (node (node (lf 6375858207) (lf 13422878792) (lf 6375858207) (lf 6375858207)) (lf 34638576148511) (lf 68725718556701) (lf 3482023))) (node (node (node (lf 581639) (lf 3391803) (lf 581639) (lf 581639)) (node (lf 10920688686960707141640) (lf 102266661453876) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 127008023060679) (lf 131407143297191)) (node (node (lf 3422740499) (lf 3195235) (lf 3422740499) (lf 3422740499)) (node (lf 11215841098488869093392) (lf 128657222615126) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 6375989323) (lf 132507057873101)) (node (node (lf 7969714099905612644488) (lf 10200743941) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 16711688345) (lf 122610110881943) (lf 2040025)) (node (node (lf 1335331) (lf 16912449543) (lf 1335331) (lf 1335331)) (lf 864796144299262110) (lf 778327) (lf 3260687))) (node (node (node (lf 368669) (lf 3227973) (lf 368669) (lf 368669)) (node (lf 129204361715875) (lf 117659958689846) (lf 129204361715875) (lf 129204361715875)) (lf 1477224663142154248) (lf 128108608430249)) (node (node (lf 46732801155093) (lf 3457387) (lf 46732801155093) (lf 46732801155093)) (node (lf 92484965266054652776169490) (lf 131956831289446) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (lf 5436465225) (lf 62129856929871)) (node (node (lf 981886983952629915) (lf 14362001413) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834533905444192282) (lf 136903762026649) (lf 2072813)) (node (node (lf 55528894275619) (lf 14227767313) (lf 55528894275619) (lf 55528894275619)) (lf 6644392003) (lf 6376103969) (lf 3490073)))) (node (node (node (node (lf 548871) (lf 3309863) (lf 548871) (lf 548871)) (node (lf 25841275035683) (lf 100065759117336) (lf 25841275035683) (lf 25841275035683)) (lf 125907571876035) (lf 59930162520101)) (node (node (lf 647199) (lf 3195219) (lf 647199) (lf 647199)) (node (lf 12684992677) (lf 14228652116) (lf 12684992677) (lf 12684992677)) (lf 981897982156300482) (lf 61030076801099)) (node (node (lf 47832446984211) (lf 3424627) (lf 47832446984211) (lf 47832446984211)) (lf 1396149973036711974) (lf 102157552558725185994768402) (lf 1974385)) (node (node (lf 14832607389) (lf 10201653272) (lf 14832607389) (lf 14832607389)) (lf 139100906021045) (lf 8389369947) (lf 3187075))) (node (node (node (lf 73733) (lf 3391797) (lf 73733) (lf 73733)) (node (lf 127005338427555) (lf 12886278184) (lf 127005338427555) (lf 127005338427555)) (lf 47834058006599) (lf 1892455)) (node (node (lf 401425) (lf 3391835) (lf 401425) (lf 401425)) (node (lf 12819243183) (lf 138551887888456) (lf 12819243183) (lf 12819243183)) (lf 13758980293) (lf 68726792478797)) (node (node (lf 7896026205551422750854) (lf 3416479) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 16711688375) (lf 120960776315028) (lf 811091)) (node (node (lf 14966579355) (lf 14362402902) (lf 14966579355) (lf 14966579355)) (lf 4228309039) (lf 121510733455517) (lf 3178761))) (node (node (node (lf 1630343) (lf 3178813) (lf 1630343) (lf 1630343)) (node (lf 92919941079177) (lf 117659824472116) (lf 92919941079177) (lf 92919941079177)) (lf 7896134315035445444742) (lf 127558852591782)) (node (node (lf 82814444134824463330082835) (lf 3391845) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 132504104607913) (lf 125358956118106) (lf 132504104607913) (lf 132504104607913)) (lf 7449862223) (lf 139104396091621)) (node (node (lf 50031738707987) (lf 12080021509) (lf 50031738707987) (lf 50031738707987)) (lf 1116998272919339160) (lf 122060287959190) (lf 2072763)) (node (node (lf 6644080675) (lf 11274616849) (lf 6644080675) (lf 6644080675)) (lf 12953575613) (lf 6376087639) (lf 3522835))) (node (node (node (lf 1286289) (lf 3227975) (lf 1286289) (lf 1286289)) (node (lf 1053944578930204834) (lf 128655075131446) (lf 1053944578930204834) (lf 1053944578930204834)) (lf 128106595147973) (lf 136904835899593)) (node (node (lf 99516339626131) (lf 3309933) (lf 99516339626131) (lf 99516339626131)) (node (lf 29140480991253) (lf 136355146301546) (lf 29140480991253) (lf 29140480991253)) (lf 62127843418185) (lf 62129856897071)) (node (node (lf 1946378261) (lf 15301640197) (lf 1946378261) (lf 1946378261)) (lf 855787295844155546) (lf 1117012018962432152) (lf 16980484317)) (node (node (lf 55528894341157) (lf 14630469649) (lf 55528894341157) (lf 55528894341157)) (lf 111063963566275) (lf 193520355475488) (lf 3244315)))) (node (node (node (node (lf 9518817198302440767492) (lf 3506473) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 56628003282983) (lf 116558433779736) (lf 56628003282983) (lf 56628003282983)) (lf 125907840344261) (lf 1603340847750594596)) (node (node (lf 1433745) (lf 3375445) (lf 1433745) (lf 1433745)) (node (lf 1433647) (lf 15436611686) (lf 1433647) (lf 1433647)) (lf 1679437) (lf 13355929156955920744490)) (node (node (lf 84023517546408279781031942) (lf 3252619) (lf 84023517546408279781031942) (lf 84023517546408279781031942)) (lf 11437260579116744491030) (lf 46734814781461) (lf 1657386792662171728)) (node (node (lf 2214846487) (lf 12080701492) (lf 2214846487) (lf 2214846487)) (lf 106115557138589) (lf 68725718605901) (lf 3252619))) (node (node (node (lf 1122437) (lf 3522869) (lf 1122437) (lf 1122437)) (node (lf 8486285992611741450374) (lf 119858042454056) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 56630687948871) (lf 1612349146651181126)) (node (node (lf 1450129) (lf 3342685) (lf 1450129) (lf 1450129)) (node (lf 16040452267) (lf 126458065109076) (lf 16040452267) (lf 16040452267)) (lf 14832738501) (lf 62129722662957)) (node (node (lf 18143619768329) (lf 3539325) (lf 18143619768329) (lf 18143619768329)) (lf 12953493673) (lf 1761367) (lf 2039929)) (node (node (lf 8191210140627843104918) (lf 15435874311) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115691405487) (lf 995415378645057692) (lf 3195149))) (node (node (node (lf 79791760605864921497911300) (lf 3211583) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8560081976655523119240) (lf 128654940913716) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 44535120453701) (lf 136904835916005)) (node (node (lf 84672462880915) (lf 3539301) (lf 84672462880915) (lf 84672462880915)) (node (lf 3959857203) (lf 136354072559706) (lf 3959857203) (lf 3959857203)) (lf 13893198023) (lf 139104127590573)) (node (node (lf 102815008792731) (lf 12482723845) (lf 102815008792731) (lf 102815008792731)) (lf 34638710399019) (lf 119311441764553) (lf 138554170359994)) (node (node (lf 87650737709102135901454371) (lf 12214255633) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 1581233) (lf 6376054815) (lf 3277077))) (node (node (node (lf 1679493) (lf 3424585) (lf 1679493) (lf 1679493)) (node (lf 4094009387) (lf 12886425658) (lf 4094009387) (lf 4094009387)) (lf 7969930299079227113608) (lf 136905372803241)) (node (node (lf 117108525703317) (lf 3285391) (lf 117108525703317) (lf 117108525703317)) (node (lf 1387137825643986964) (lf 138555109113976) (lf 1387137825643986964) (lf 1387137825643986964)) (lf 132505178595529) (lf 61030076833839)) (node (node (lf 4093911069) (lf 15704342533) (lf 4093911069) (lf 4093911069)) (lf 68723570860085) (lf 52233044189211) (lf 770110)) (node (node (lf 125905424130211) (lf 15435874321) (lf 125905424130211) (lf 125905424130211)) (lf 46734412128323) (lf 6913040483) (lf 3244321)))) (node (node (node (node (lf 1204359) (lf 3260715) (lf 1204359) (lf 1204359)) (node (lf 88858040197222780681601030) (lf 126454038577176) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 8412634141899923931268) (lf 130307766132933)) (node (node (lf 1695879) (lf 3490133) (lf 1695879) (lf 1695879)) (node (lf 7449485359) (lf 16913006716) (lf 7449485359) (lf 7449485359)) (lf 7315497035) (lf 1071986469458493610)) (node (node (lf 100615985488019) (lf 3449251) (lf 100615985488019) (lf 100615985488019)) (lf 105015642742935) (lf 12544200348022960848916) (lf 1657386792661942320)) (node (node (lf 4228112411) (lf 12483354682) (lf 4228112411) (lf 4228112411)) (lf 139100905971869) (lf 6241820701) (lf 3326211))) (node (node (node (lf 1105927) (lf 3473719) (lf 1105927) (lf 1105927)) (node (lf 1384489) (lf 131952670539816) (lf 1384489) (lf 1384489)) (lf 118210990497987) (lf 13208364209366475784230)) (node (node (lf 1812111379) (lf 3440993) (lf 1812111379) (lf 1812111379)) (node (lf 8781505959783715651750) (lf 138552693194836) (lf 8781505959783715651750) (lf 8781505959783715651750)) (lf 5436465223) (lf 68726792429613)) (node (node (lf 1261025489527685128) (lf 1089543) (lf 1261025489527685128) (lf 1261025489527685128)) (lf 16711590057) (lf 1540282755446358086) (lf 3080313)) (node (node (lf 10625473221738958618640) (lf 16107044871) (lf 10625473221738958618640) (lf 10625473221738958618640)) (lf 105015911309487) (lf 1826911) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3350935) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 10994520702001000833058) (lf 102266795671606) (lf 10994520702001000833058) (lf 10994520702001000833058)) (lf 1477224663142154308) (lf 132506789404873)) (node (node (lf 46731190509587) (lf 3457383) (lf 46731190509587) (lf 46731190509587)) (node (lf 3691405347) (lf 131956697071716) (lf 3691405347) (lf 3691405347)) (lf 16040714439) (lf 9298226494919463764140)) (node (node (lf 102815008776339) (lf 13422362629) (lf 102815008776339) (lf 102815008776339)) (lf 34638576115739) (lf 119311441666201) (lf 208915598770236)) (node (node (lf 93469629776035) (lf 1572881) (lf 93469629776035) (lf 93469629776035)) (lf 6644342851) (lf 122610177982622) (lf 3277079))) (node (node (node (lf 918828892453732484) (lf 3162443) (lf 918828892453732484) (lf 918828892453732484)) (node (lf 7315267629) (lf 119859250413626) (lf 7315267629) (lf 7315267629)) (lf 8560262142083443753096) (lf 8855486620552901755048)) (node (node (lf 7822122132367603810436) (lf 3408241) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 12685058197) (lf 6107603027) (lf 7449927727)) (node (node (lf 6241624093) (lf 16643981317) (lf 6241624093) (lf 6241624093)) (lf 68723570810909) (lf 12765570287955624935450) (lf 16980517057)) (node (node (lf 99517413531813) (lf 16107044881) (lf 99517413531813) (lf 99517413531813)) (lf 55530505183301) (lf 7181492323) (lf 3522851))))) (node (node (node (node (node (lf 548869) (lf 3162407) (lf 548869) (lf 548869)) (node (lf 8412490009117514285188) (lf 16912621692) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 97926681115943859833552900) (lf 106993846205060452603936802)) (node (node (lf 385031) (lf 3244369) (lf 385031) (lf 385031)) (node (lf 12684992683) (lf 136351925076026) (lf 12684992683) (lf 12684992683)) (lf 12175328513094859710530) (lf 61030211084363)) (node (node (lf 30238650343447) (lf 3539313) (lf 30238650343447) (lf 30238650343447)) (lf 34638307680295) (lf 5839151123) (lf 1080995317913796814)) (node (node (lf 12684894365) (lf 1105937) (lf 12684894365) (lf 12684894365)) (lf 106115557187741) (lf 1810525) (lf 16913400000))) (node (node (node (lf 1597603) (lf 3309873) (lf 1597603) (lf 1597603)) (node (lf 127005338443943) (lf 98967321215016) (lf 127005338443943) (lf 127005338443943)) (lf 43435608825923) (lf 127558718357668)) (node (node (lf 1187857) (lf 3473751) (lf 1187857) (lf 1187857)) (node (lf 7449468967) (lf 128656283091016) (lf 7449468967) (lf 7449468967)) (lf 7315497029) (lf 68726792478821)) (node (node (lf 7895918115861830975622) (lf 3219847) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711606453) (lf 121510330671253) (lf 16175177961)) (node (node (lf 14966595743) (lf 14227767303) (lf 14966595743) (lf 14966595743)) (lf 4228341815) (lf 105181121517887267174711324) (lf 3514795))) (node (node (node (lf 1122439) (lf 3440955) (lf 1122439) (lf 1122439)) (node (lf 1333088032240467976) (lf 12886376500) (lf 1333088032240467976) (lf 1333088032240467976)) (lf 118211393151171) (lf 130857454854342)) (node (node (lf 5570224147) (lf 3228003) (lf 5570224147) (lf 5570224147)) (node (lf 11216124826914795126800) (lf 131955757547606) (lf 11216124826914795126800) (lf 11216124826914795126800)) (lf 7449731147) (lf 139104127639781)) (node (node (lf 1269787) (lf 10201636888) (lf 1269787) (lf 1269787)) (lf 16711491737) (lf 119311441649815) (lf 16712016089)) (node (node (lf 2617548835) (lf 16912539772) (lf 2617548835) (lf 2617548835)) (lf 864796144030826654) (lf 6376054815) (lf 3293455))) (node (node (node (lf 630813) (lf 3293509) (lf 630813) (lf 630813)) (node (lf 837765199746654370) (lf 119858981978166) (lf 837765199746654370) (lf 837765199746654370)) (lf 1477224663142137864) (lf 136905372803301)) (node (node (lf 46732801187861) (lf 3178861) (lf 46732801187861) (lf 46732801187861)) (node (lf 1482805) (lf 136354877866086) (lf 1482805) (lf 1482805)) (lf 62127843434569) (lf 62129856929839)) (node (node (lf 981886983818403986) (lf 14362386518) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819341499) (lf 136903761928345) (lf 2072797)) (node (node (lf 29140078370853) (lf 14228267092) (lf 29140078370853) (lf 29140078370853)) (lf 13356277955) (lf 6376005665) (lf 3522841)))) (node (node (node (node (lf 286739) (lf 3408169) (lf 286739) (lf 286739)) (node (lf 30239321546787) (lf 102264782405656) (lf 30239321546787) (lf 30239321546787)) (lf 125907840311491) (lf 55531981545509)) (node (node (lf 647215) (lf 3227987) (lf 647215) (lf 647215)) (node (lf 15906218149) (lf 14362869846) (lf 15906218149) (lf 15906218149)) (lf 1053955576194228418) (lf 61030076801067)) (node (node (lf 47832447049751) (lf 3473779) (lf 47832447049751) (lf 47832447049751)) (lf 1396149973036711958) (lf 1744981) (lf 62129856946257)) (node (node (lf 8117414157133615939732) (lf 11274616839) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139100906021037) (lf 6241869853) (lf 3195139))) (node (node (node (lf 172037) (lf 3424565) (lf 172037) (lf 172037)) (node (lf 127005875298467) (lf 109962437656616) (lf 127005875298467) (lf 127005875298467)) (lf 56630151028807) (lf 61029808365639)) (node (node (lf 663569) (lf 3440987) (lf 663569) (lf 663569)) (node (lf 16040468655) (lf 117661971955796) (lf 16040468655) (lf 16040468655)) (lf 15906480331) (lf 68726792478765)) (node (node (lf 1253401) (lf 3441021) (lf 1253401) (lf 1253401)) (lf 12282306713) (lf 118761551593620) (lf 811059)) (node (node (lf 12819095703) (lf 14630469639) (lf 12819095703) (lf 12819095703)) (lf 4228309023) (lf 139103053717709) (lf 3211529))) (node (node (node (lf 40134926082057) (lf 3277117) (lf 40134926082057) (lf 40134926082057)) (node (lf 11342766217) (lf 119858847760436) (lf 11342766217) (lf 11342766217)) (lf 8486430125394151096454) (lf 1071984270166769830)) (node (node (lf 10134659219) (lf 3424613) (lf 10134659219) (lf 10134659219)) (node (lf 7084346957107568115856) (lf 126458467762266) (lf 7084346957107568115856) (lf 7084346957107568115856)) (lf 14027448519) (lf 132507057823949)) (node (node (lf 10404224882845128286226) (lf 12080685108) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116998272785121432) (lf 118761685827734) (lf 1925339)) (node (node (lf 2886000675) (lf 11275477032) (lf 2886000675) (lf 2886000675)) (lf 1581247) (lf 6376087631) (lf 3178773))) (node (node (node (lf 1417361) (lf 3342663) (lf 1417361) (lf 1417361)) (node (lf 1053944579064422562) (lf 131953610063926) (lf 1053944579064422562) (lf 1053944579064422562)) (lf 128107132035269) (lf 136904835899561)) (node (node (lf 117108525670547) (lf 3342701) (lf 117108525670547) (lf 117108525670547)) (node (lf 33538661720085) (lf 138554169589866) (lf 33538661720085) (lf 33538661720085)) (lf 7583965261) (lf 7584211023)) (node (node (lf 4093878299) (lf 15301910628) (lf 4093878299) (lf 4093878299)) (lf 1548349) (lf 1117012018828214424) (lf 7449862207)) (node (node (lf 88253503491431971867082756) (lf 14630920282) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 1613893) (lf 1585318752055590944) (lf 3277083)))) (node (node (node (node (lf 1204357) (lf 3522857) (lf 1204357) (lf 1204357)) (node (lf 56628540153895) (lf 117657945423896) (lf 56628540153895) (lf 56628540153895)) (lf 125908377215173) (lf 1603336999258325028)) (node (node (lf 1695889) (lf 3391829) (lf 1695889) (lf 1695889)) (node (lf 3288719403) (lf 15705047146) (lf 3288719403) (lf 3288719403)) (lf 5436448843) (lf 13355938164155175485482)) (node (node (lf 118207768879251) (lf 3375481) (lf 118207768879251) (lf 118207768879251)) (lf 12819292327) (lf 1531274456545771588) (lf 1657386792662171696)) (node (node (lf 4228128799) (lf 12214255623) (lf 4228128799) (lf 4228128799)) (lf 139101174472885) (lf 68725718605853) (lf 3260675))) (node (node (node (lf 1220741) (lf 3359031) (lf 1220741) (lf 1220741)) (node (lf 8486322021408760414342) (lf 125355600674856) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 98530627489893313900199942) (lf 1612349146651181094)) (node (node (lf 1712273) (lf 3318163) (lf 1712273) (lf 1712273)) (node (lf 12819226791) (lf 128657088397396) (lf 12819226791) (lf 12819226791)) (lf 15906480325) (lf 68727060930637)) (node (node (lf 18143619751945) (lf 3383707) (lf 18143619751945) (lf 18143619751945)) (lf 12953493657) (lf 52232641470535) (lf 3080313)) (node (node (lf 1318945) (lf 15436144742) (lf 1318945) (lf 1318945)) (lf 106115691405471) (lf 1135028616763703452) (lf 3244301))) (node (node (node (lf 110512261243017) (lf 3244351) (lf 110512261243017) (lf 110512261243017)) (node (lf 32438613270563) (lf 131953475846196) (lf 32438613270563) (lf 32438613270563)) (lf 40136939708425) (lf 128108608659657)) (node (node (lf 1220629) (lf 3359079) (lf 1220629) (lf 1220629)) (node (lf 3557187619) (lf 138553095848026) (lf 3557187619) (lf 3557187619)) (lf 14966972619) (lf 9298240007368016167116)) (node (node (lf 120407194837147) (lf 12483338298) (lf 120407194837147) (lf 120407194837147)) (lf 34638710399003) (lf 136903762043093) (lf 2072701)) (node (node (lf 11208532131) (lf 12215001142) (lf 11208532131) (lf 11208532131)) (lf 4765294659) (lf 122610245099727) (lf 3162391))) (node (node (node (lf 1417373) (lf 3457353) (lf 1417373) (lf 1417373)) (node (lf 7315234859) (lf 109963645616186) (lf 7315234859) (lf 7315234859)) (lf 8560226109437932765320) (lf 132506789159081)) (node (node (lf 117110136316053) (lf 3309935) (lf 117110136316053) (lf 117110136316053)) (lf 11363464594523139899412) (lf 941365585509941392) (lf 7449960527)) (node (node (lf 6241394717) (lf 15704563818) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 51133398278171) (lf 7382745150)) (node (node (lf 99517413499043) (lf 15436226662) (lf 99517413499043) (lf 99517413499043)) (lf 55530505150531) (lf 7181475939) (lf 3277089)))) (node (node (node (node (lf 1335431) (lf 3309867) (lf 1335431) (lf 1335431)) (node (lf 88859811084653856798556166) (lf 128653061865496) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 8412670170696942895236) (lf 128108474179749)) (node (node (lf 1433759) (lf 3539285) (lf 1433759) (lf 1433759)) (node (lf 3154468903) (lf 116561655005256) (lf 3154468903) (lf 3154468903)) (lf 5436448837) (lf 1941613)) (node (node (lf 118208171532435) (lf 3473785) (lf 118208171532435) (lf 118208171532435)) (lf 104465886920854) (lf 1531274456545656852) (lf 1657386792527724592)) (node (node (lf 6375596059) (lf 1572871) (lf 6375596059) (lf 6375596059)) (lf 9298023808194401632412) (lf 8389369933) (lf 3350935))) (node (node (node (lf 73735) (lf 3506487) (lf 73735) (lf 73735)) (node (lf 22542605918217) (lf 136350717116456) (lf 22542605918217) (lf 22542605918217)) (lf 127007083520195) (lf 131407277777095)) (node (node (lf 3422724115) (lf 3473761) (lf 3422724115) (lf 3422724115)) (node (lf 1450033) (lf 119861129461846) (lf 1450033) (lf 1450033)) (lf 6376005711) (lf 110016382146554406048989228)) (node (node (lf 1261025489527668744) (lf 1187845) (lf 1261025489527668744) (lf 1261025489527668744)) (lf 16711590041) (lf 1540282755446358038) (lf 3080313)) (node (node (lf 106113677910173) (lf 16107233392) (lf 106113677910173) (lf 106113677910173)) (lf 105015911309471) (lf 6376087639) (lf 3162383))) (node (node (node (lf 237585) (lf 3547567) (lf 237585) (lf 237585)) (node (lf 10994736874783114616866) (lf 12886392886) (lf 10994736874783114616866) (lf 10994736874783114616866)) (lf 12101424440460528091144) (lf 132506789404841)) (node (node (lf 46732801122323) (lf 3539303) (lf 46732801122323) (lf 46732801122323)) (node (lf 3691405331) (lf 136354743648356) (lf 3691405331) (lf 3691405331)) (lf 16040845519) (lf 1957999)) (node (node (lf 120407194820755) (lf 13422862408) (lf 120407194820755) (lf 120407194820755)) (lf 11584834534455804051498) (lf 136903762043033) (lf 208915598639164)) (node (node (lf 1351717) (lf 1573009) (lf 1351717) (lf 1351717)) (lf 5033746499) (lf 122610177917086) (lf 3375385))) (node (node (node (lf 253969) (lf 3195211) (lf 253969) (lf 253969)) (node (lf 4094009381) (lf 125356808634426) (lf 4094009381) (lf 4094009381)) (lf 58829040083011) (lf 9150634525732254580904)) (node (node (lf 7822230220957683957892) (lf 3441009) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 12148056213) (lf 5704933443) (lf 110620845065368920025317422)) (node (node (lf 10805813403) (lf 16644087928) (lf 10805813403) (lf 10805813403)) (lf 11658617006051033448476) (lf 12765570287405265141786) (lf 16712081601)) (node (node (lf 125905692598437) (lf 16107315312) (lf 125905692598437) (lf 125905692598437)) (lf 55531042054213) (lf 6913024067) (lf 3178789))))) (node (node (node (node (node (lf 155655) (lf 3211559) (lf 155655) (lf 155655)) (node (lf 8412526037914533249156) (lf 92369177608216) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 112713432342723) (lf 1876069)) (node (node (lf 647175) (lf 3342673) (lf 647175) (lf 647175)) (node (lf 15906218155) (lf 138550948364346) (lf 15906218155) (lf 15906218155)) (lf 120410416455883) (lf 61030211084331)) (node (node (lf 47830836387863) (lf 3359091) (lf 47830836387863) (lf 47830836387863)) (lf 34638307680279) (lf 6107586627) (lf 1080995317913796782)) (node (node (lf 12684861589) (lf 1187975) (lf 12684861589) (lf 12684861589)) (lf 103916399665325) (lf 6241869909) (lf 16644964544))) (node (node (node (lf 873787397950718084) (lf 3195187) (lf 873787397950718084) (lf 873787397950718084)) (node (lf 127005875314855) (lf 100066832859176) (lf 127005875314855) (lf 127005875314855)) (lf 47833655337027) (lf 129757741613220)) (node (node (lf 139273) (lf 3490135) (lf 139273) (lf 139273)) (node (lf 7449600047) (lf 131954818023496) (lf 7449600047) (lf 7449600047)) (lf 7315628109) (lf 59930565189709)) (node (node (lf 7896026202252887867526) (lf 3375485) (lf 7896026202252887867526) (lf 7896026202252887867526)) (lf 12953510057) (lf 120960776315076) (lf 16175177937)) (node (node (lf 10671579287) (lf 14228185172) (lf 10671579287) (lf 10671579287)) (lf 4228341807) (lf 121510733455565) (lf 3547567))) (node (node (node (lf 1237127) (lf 3506491) (lf 1237127) (lf 1237127)) (node (lf 1333091880732508168) (lf 109963242962996) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 127008023044291) (lf 130857454854310)) (node (node (lf 3422773267) (lf 3309923) (lf 3422773267) (lf 3422773267)) (node (lf 11216124826914660876304) (lf 136353804124246) (lf 11216124826914660876304) (lf 11216124826914660876304)) (lf 6375989319) (lf 130307900350669)) (node (node (lf 50031738724379) (lf 11274616837) (lf 50031738724379) (lf 50031738724379)) (lf 864791196094234776) (lf 122609976533143) (lf 2072811)) (node (node (lf 2885984291) (lf 10200743953) (lf 2885984291) (lf 2885984291)) (lf 860289795624386718) (lf 778319) (lf 3326223))) (node (node (node (lf 630829) (lf 3342661) (lf 630829) (lf 630829)) (node (lf 1053937981860438178) (lf 125356540198966) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 114912455614661) (lf 132506789388489)) (node (node (lf 83418980732527781374738436) (lf 3195245) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33538661834789) (lf 138553901154406) (lf 33538661834789) (lf 33538661834789)) (lf 7583965263) (lf 7584211047)) (node (node (lf 1286173) (lf 14630469637) (lf 1286173) (lf 1286173)) (lf 12819325099) (lf 1117012018962530504) (lf 2072765)) (node (node (lf 55528357437477) (lf 14362001425) (lf 55528357437477) (lf 55528357437477)) (lf 13624713411) (lf 6241787937) (lf 3162395)))) (node (node (node (node (lf 548883) (lf 3424553) (lf 548883) (lf 548883)) (node (lf 56627600613411) (lf 12886147096) (lf 56627600613411) (lf 56627600613411)) (lf 125908377182403) (lf 59930162274341)) (node (node (lf 9961593105864873607174) (lf 3277139) (lf 9961593105864873607174) (lf 9961593105864873607174)) (node (lf 15906349229) (lf 14631305306) (lf 15906349229) (lf 15906349229)) (lf 1053962173398221003) (lf 13355938164705535475786)) (node (node (lf 84022336846697872777953286) (lf 3506547) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 1396146124410372118) (lf 51132995625029) (lf 62129856946225)) (node (node (lf 1302559) (lf 11275395112) (lf 1302559) (lf 1302559)) (lf 139100906021021) (lf 51133398294605) (lf 3219847))) (node (node (node (lf 303109) (lf 3473717) (lf 303109) (lf 303109)) (node (lf 127005875364007) (lf 116559507521576) (lf 127005875364007) (lf 127005875364007)) (lf 56630687899719) (lf 61029808365607)) (node (node (lf 1187977) (lf 3490139) (lf 1187977) (lf 1187977)) (node (lf 11745452199) (lf 119860995244116) (lf 11745452199) (lf 11745452199)) (lf 14027432133) (lf 68727060930661)) (node (node (lf 18143619768341) (lf 3473789) (lf 18143619768341) (lf 18143619768341)) (lf 16711606441) (lf 120960574849172) (lf 679987)) (node (node (lf 14966579351) (lf 14630838362) (lf 14966579351) (lf 14966579351)) (lf 11732412989545260630046) (lf 139103053717661) (lf 3227913))) (node (node (node (lf 79790579942186610048679940) (lf 3309885) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 15637749927) (lf 125356405981236) (lf 15637749927) (lf 15637749927)) (lf 8486466157489704943750) (lf 130857387475110)) (node (node (lf 10403094675) (lf 3457381) (lf 10403094675) (lf 10403094675)) (node (lf 8855301943827363070096) (lf 128657491050586) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 14966989007) (lf 132507057823917)) (node (node (lf 10404368998033204142098) (lf 12214255621) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1531963) (lf 999917878962077846) (lf 1925307)) (node (node (lf 3422871587) (lf 12080021521) (lf 3422871587) (lf 3422871587)) (lf 12953575601) (lf 6376087583) (lf 3195157))) (node (node (node (lf 1679505) (lf 3375433) (lf 1679505) (lf 1679505)) (node (lf 1417261) (lf 136351656640566) (lf 1417261) (lf 1417261)) (lf 128107668906181) (lf 128108474212521)) (node (node (lf 117110136283283) (lf 3162479) (lf 117110136283283) (lf 117110136283283)) (node (lf 1387141674136125476) (lf 136355548954736) (lf 1387141674136125476) (lf 1387141674136125476)) (lf 7583965257) (lf 7584210991)) (node (node (lf 6241361947) (lf 15435874309) (lf 6241361947) (lf 6241361947)) (lf 33539064504365) (lf 1794139) (lf 901214)) (node (node (lf 88255274378863047984037892) (lf 15301640209) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 46734143692867) (lf 193520355377184) (lf 3178785)))) (node (node (node (node (lf 1335429) (lf 3162411) (lf 1335429) (lf 1335429)) (node (lf 56628540137507) (lf 119856968712216) (lf 56628540137507) (lf 56628540137507)) (lf 125908377247941) (lf 13134568224772871192612)) (node (node (lf 1302663) (lf 3424597) (lf 1302663) (lf 1302663)) (node (lf 3288719399) (lf 16107700336) (lf 3288719399) (lf 3288719399)) (lf 5167996997) (lf 16040960235)) (node (node (lf 118208171548823) (lf 3408249) (lf 118208171548823) (lf 118208171548823)) (lf 12819292311) (lf 1531274456545771540) (lf 13577312605488510795824)) (node (node (lf 6375612447) (lf 12214919222) (lf 6375612447) (lf 6375612447)) (lf 139101174472861) (lf 6241820749) (lf 3293443))) (node (node (node (lf 1351813) (lf 3408183) (lf 1351813) (lf 1351813)) (node (lf 8486322024707362447494) (lf 126455112319016) (lf 8486322024707362447494) (lf 8486322024707362447494)) (lf 98531217785703672605851654) (lf 1612345298024710182)) (node (node (lf 1204243) (lf 3375457) (lf 1204243) (lf 1204243)) (node (lf 16040452263) (lf 131955623329876) (lf 16040452263) (lf 16040452263)) (lf 15906611405) (lf 68727060930605)) (node (node (lf 1261025489527685140) (lf 57349) (lf 1261025489527685140) (lf 1261025489527685140)) (lf 16711688373) (lf 52232641470487) (lf 3080313)) (node (node (lf 2214846489) (lf 15704342535) (lf 2214846489) (lf 2214846489)) (lf 106115691372719) (lf 1135028616763637916) (lf 3260685))) (node (node (node (lf 6198790635083801870468) (lf 3277119) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 58827831877675) (lf 136351522422836) (lf 58827831877675) (lf 58827831877675)) (lf 44535120453641) (lf 128108608659625)) (node (node (lf 29138736029715) (lf 3408231) (lf 29138736029715) (lf 29138736029715)) (node (lf 3557187603) (lf 126459138850916) (lf 3557187603) (lf 3557187603)) (lf 16040714443) (lf 9298240007368016167084)) (node (node (lf 102814874558611) (lf 1572869) (lf 102814874558611) (lf 102814874558611)) (lf 33539064487979) (lf 119311441764505) (lf 68726792364093)) (node (node (lf 11476967587) (lf 12482723857) (lf 11476967587) (lf 11476967587)) (lf 5033730115) (lf 122610245099679) (lf 3211543))) (node (node (node (lf 1679517) (lf 3490121) (lf 1679517) (lf 1679517)) (node (lf 3288703013) (lf 116560715481146) (lf 3288703013) (lf 3288703013)) (lf 8560262138234951729288) (lf 136904835670185)) (node (node (lf 117110136348821) (lf 3342703) (lf 117110136348821) (lf 117110136348821)) (lf 1387141674136010772) (lf 1080978823360118928) (lf 7449960495)) (node (node (lf 4093878293) (lf 16107044869) (lf 4093878293) (lf 4093878293)) (lf 68723570860061) (lf 12765570287955625001034) (lf 16980582641)) (node (node (lf 125905692565667) (lf 15704342545) (lf 125905692565667) (lf 125905692565667)) (lf 55531042021443) (lf 6778806339) (lf 3359011)))) (node (node (node (node (lf 1597575) (lf 3178801) (lf 1597575) (lf 1597575)) (node (lf 88859811120685952352403462) (lf 131951596797976) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 8412670172895966150788) (lf 130307497435301)) (node (node (lf 1695903) (lf 3359063) (lf 1695903) (lf 1695903)) (node (lf 4228243499) (lf 119860189937736) (lf 4228243499) (lf 4228243499)) (lf 6241787981) (lf 62129722712165)) (node (node (lf 118209782145171) (lf 3506553) (lf 118209782145171) (lf 118209782145171)) (lf 12953510069) (lf 121510599237829) (lf 16175194349)) (node (node (lf 4228112407) (lf 1572999) (lf 4228112407) (lf 4228112407)) (lf 9298023808193998979228) (lf 8389369885) (lf 3416479))) (node (node (node (lf 188423) (lf 3522871) (lf 188423) (lf 188423)) (node (lf 10920688686960707141640) (lf 138549740404776) (lf 10920688686960707141640) (lf 10920688686960707141640)) (lf 118211393167559) (lf 131407277777063)) (node (node (lf 5570207763) (lf 3490145) (lf 5570207763) (lf 5570207763)) (node (lf 62125695688745) (lf 125358687682646) (lf 62125695688745) (lf 62125695688745)) (lf 7449747535) (lf 110016824881924623630434348)) (node (node (lf 14563877015) (lf 1089553) (lf 14563877015) (lf 14563877015)) (lf 12953395353) (lf 1540278906820018198) (lf 16712016089)) (node (node (lf 106113677893785) (lf 16643981319) (lf 106113677893785) (lf 106113677893785)) (lf 864796144299327662) (lf 778331) (lf 3211535))) (node (node (node (lf 368657) (lf 3178821) (lf 368657) (lf 368657)) (node (lf 10994736881380318609451) (lf 109963377180726) (lf 10994736881380318609451) (lf 10994736881380318609451)) (lf 12101424440460528091144) (lf 136904835915977)) (node (node (lf 29139004497941) (lf 3391851) (lf 29139004497941) (lf 29139004497941)) (node (lf 3959840803) (lf 138553766936676) (lf 3959840803) (lf 3959840803)) (lf 8781650092566125297862) (lf 62129856929895)) (node (node (lf 837756402579759250) (lf 14227767301) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455804051482) (lf 136903762026697) (lf 1711436585126035516)) (node (node (lf 29139809902627) (lf 13422362641) (lf 29139809902627) (lf 29139809902627)) (lf 5570617411) (lf 122609909481630) (lf 3408153))) (node (node (node (lf 385041) (lf 3342667) (lf 385041) (lf 385041)) (node (lf 7315234853) (lf 126456320278586) (lf 7315234853) (lf 7315234853)) (lf 58829979623499) (lf 9150666052579047833768)) (node (node (lf 1237015) (lf 3457393) (lf 1237015) (lf 1237015)) (lf 103915996881045) (lf 5704933395) (lf 132507192090855)) (node (node (lf 10537361557) (lf 16912449541) (lf 10537361557) (lf 10537361557)) (lf 11658900734477227884572) (lf 14967087323) (lf 16913465584)) (node (node (lf 125906229469349) (lf 16643981329) (lf 125906229469349) (lf 125906229469349)) (lf 55531042086981) (lf 6913024035) (lf 3195173))))) (node (node (node (node (node (lf 286727) (lf 3227943) (lf 286727) (lf 286727)) (node (lf 1368103) (lf 98966247473176) (lf 1368103) (lf 1368103)) (lf 117111478853827) (lf 59930162520133)) (node (node (lf 385055) (lf 3162451) (lf 385055) (lf 385055)) (node (lf 11879686309) (lf 13423345736) (lf 11879686309) (lf 11879686309)) (lf 129207314800843) (lf 59930565173323)) (node (node (lf 47832447000599) (lf 3391859) (lf 47832447000599) (lf 47832447000599)) (lf 34638307581975) (lf 6107586579) (lf 1080995317913600174)) (node (node (lf 14832345237) (lf 10200743943) (lf 14832345237) (lf 14832345237)) (lf 103916399665309) (lf 6241869901) (lf 3162371))) (node (node (node (lf 1089541) (lf 3375413) (lf 1089541) (lf 1089541)) (node (lf 100617059360931) (lf 102265856147496) (lf 100617059360931) (lf 100617059360931)) (lf 56629748359235) (lf 1062977070777794724)) (node (node (lf 270353) (lf 3359067) (lf 270353) (lf 270353)) (node (lf 11879702695) (lf 136352864600136) (lf 11879702695) (lf 11879702695)) (lf 14027432139) (lf 59930565189677)) (node (node (lf 7896026205551489900678) (lf 3391869) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 12953510041) (lf 990910679573102740) (lf 8892402629997261095088)) (node (node (lf 12819095707) (lf 14362001415) (lf 12819095707) (lf 12819095707)) (lf 4228341791) (lf 139103053766869) (lf 3383707))) (node (node (node (lf 1368199) (lf 3522875) (lf 1368199) (lf 1368199)) (node (lf 1333091880732491784) (lf 116560312827956) (lf 1333091880732491784) (lf 1333091880732491784)) (lf 127008023109831) (lf 1071984270166769830)) (node (node (lf 5570256915) (lf 3375461) (lf 5570256915) (lf 5570256915)) (node (lf 132504104607919) (lf 138552827412566) (lf 132504104607919) (lf 132504104607919)) (lf 7449731143) (lf 130307900350637)) (node (node (lf 50031738740763) (lf 11275378728) (lf 50031738740763) (lf 50031738740763)) (lf 1116992775226982552) (lf 122060287959238) (lf 2072795)) (node (node (lf 3422855203) (lf 10201735192) (lf 3422855203) (lf 3422855203)) (lf 12953575613) (lf 778271) (lf 3391763))) (node (node (node (lf 9887797121271134814212) (lf 3211591) (lf 9887797121271134814212) (lf 9887797121271134814212)) (node (lf 1053944579064430763) (lf 126456051843126) (lf 1053944579064430763) (lf 1053944579064430763)) (lf 119310502125765) (lf 132506789388457)) (node (node (lf 83418980840616371454885892) (lf 3244397) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33538661834773) (lf 131957099724906) (lf 33538661834773) (lf 33538661834773)) (lf 5436448841) (lf 62129856897103)) (node (node (lf 2214830107) (lf 14630821978) (lf 2214830107) (lf 2214830107)) (lf 12819325083) (lf 1117012018962530456) (lf 16980484285)) (node (node (lf 55528894308389) (lf 14362484822) (lf 55528894308389) (lf 55528894308389)) (lf 13624729795) (lf 193520355475536) (lf 3195163)))) (node (node (node (node (lf 548899) (lf 3457321) (lf 548899) (lf 548899)) (node (lf 30239724216359) (lf 109961363914776) (lf 30239724216359) (lf 30239724216359)) (lf 117111747322053) (lf 1603340847750594628)) (node (node (lf 1302673) (lf 3342675) (lf 1302673) (lf 1302673)) (node (lf 8707709976289488486564) (lf 15302393956) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1053962173398212802) (lf 13355938164705535475754)) (node (node (lf 84023517438318590189256710) (lf 3539315) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 1396149973036613654) (lf 51132995624981) (lf 62129856716849)) (node (node (lf 2214846491) (lf 12080021511) (lf 2214846491) (lf 2214846491)) (lf 106115557138605) (lf 68725718605909) (lf 3227907))) (node (node (node (lf 565253) (lf 3506485) (lf 565253) (lf 565253)) (node (lf 6715398561535624495238) (lf 117659019165736) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 56630687883331) (lf 61029808136231)) (node (node (lf 1319057) (lf 3178845) (lf 1319057) (lf 1319057)) (node (lf 12819226795) (lf 125358553464916) (lf 12819226795) (lf 12819226795)) (lf 15906513101) (lf 62129722662989)) (node (node (lf 13745439023113) (lf 3506557) (lf 13745439023113) (lf 13745439023113)) (lf 16711606425) (lf 990910679573102740) (lf 203416228479026)) (node (node (lf 14966841503) (lf 15301640199) (lf 14966841503) (lf 14966841503)) (lf 106115691405495) (lf 1135028616763703500) (lf 3178765))) (node (node (node (lf 79791760533807327459983364) (lf 3162431) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 15637749925) (lf 126455917625396) (lf 15637749925) (lf 15637749925)) (lf 1646665) (lf 132506789404901)) (node (node (lf 10403111059) (lf 3506533) (lf 10403111059) (lf 10403111059)) (node (lf 3691421747) (lf 131956025983066) (lf 3691421747) (lf 3691421747)) (lf 16040730831) (lf 139104127590605)) (node (node (lf 87421711769747) (lf 12214902838) (lf 87421711769747) (lf 87421711769747)) (lf 34638710399027) (lf 122060220711062) (lf 1794235)) (node (node (lf 6644129827) (lf 12080783412) (lf 6644129827) (lf 6644129827)) (lf 1581245) (lf 6376054863) (lf 3227925))) (node (node (node (lf 1417349) (lf 3408201) (lf 1417349) (lf 1417349)) (node (lf 3020251173) (lf 138550679928886) (lf 3020251173) (lf 3020251173)) (lf 8560262142083443769540) (lf 136905372803273)) (node (node (lf 99516339658901) (lf 3211631) (lf 99516339658901) (lf 99516339658901)) (node (lf 1387141674136125460) (lf 138554572243056) (lf 1387141674136125460) (lf 1387141674136125460)) (lf 101553901283135817486237712) (lf 7449960551)) (node (node (lf 2214830101) (lf 15436128358) (lf 2214830101) (lf 2214830101)) (lf 33539064504349) (lf 52233044189259) (lf 901182)) (node (node (lf 88255274414894044026257412) (lf 15302008932) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 55530236715075) (lf 193520221159456) (lf 3211553)))) (node (node (node (node (lf 1597573) (lf 3195179) (lf 1597573) (lf 1597573)) (node (lf 56628540203047) (lf 125354526933016) (lf 56628540203047) (lf 56628540203047)) (lf 7822338331541218279556) (lf 1603340847750348836)) (node (node (lf 1433735) (lf 3473749) (lf 1433735) (lf 1433735)) (node (lf 4228259887) (lf 16644571256) (lf 4228259887) (lf 4228259887)) (lf 6241755211) (lf 15906726059)) (node (node (lf 118209782161559) (lf 3424633) (lf 118209782161559) (lf 118209782161559)) (lf 12282290327) (lf 1531270608053633044) (lf 13577312605488510795824)) (node (node (lf 2080595991) (lf 12482723847) (lf 2080595991) (lf 2080595991)) (lf 139100905971885) (lf 8389369941) (lf 3318163))) (node (node (node (lf 1613957) (lf 3424567) (lf 1613957) (lf 1613957)) (node (lf 8486322024707295297670) (lf 128654135607336) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 98531217821735768159698950) (lf 1612349146650951718)) (node (node (lf 1543675923) (lf 3408225) (lf 1543675923) (lf 1543675923)) (node (lf 16040583343) (lf 136353669906516) (lf 16040583343) (lf 16040583343)) (lf 1695823) (lf 68726792429645)) (node (node (lf 1261021641035644936) (lf 1105925) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 12148088985) (lf 47834326425623) (lf 3080313)) (node (node (lf 2214830105) (lf 15704580202) (lf 2214830105) (lf 2214830105)) (lf 106115691372703) (lf 1135028616360984732) (lf 3293453))) (node (node (node (lf 7379382255801213173892) (lf 3309887) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 58827831861283) (lf 138550545711156) (lf 58827831861283) (lf 58827831861283)) (lf 44535120437257) (lf 136905372803303)) (node (node (lf 46730922074131) (lf 3424615) (lf 46730922074131) (lf 46730922074131)) (node (lf 3959873587) (lf 128658162139236) (lf 3959873587) (lf 3959873587)) (lf 14966972615) (lf 9298240007368015970476)) (node (node (lf 120407060603027) (lf 1572997) (lf 120407060603027) (lf 120407060603027)) (lf 34638576115755) (lf 136903762043081) (lf 208915598770268)) (node (node (lf 11476983971) (lf 12483436602) (lf 11476983971) (lf 11476983971)) (lf 5570601027) (lf 122610177982670) (lf 3227927))) (node (node (node (lf 1679533) (lf 3539273) (lf 1679533) (lf 1679533)) (node (lf 4094042157) (lf 117660227125306) (lf 4094042157) (lf 4094042157)) (lf 8560262142083443769480) (lf 9150666052579048063144)) (node (node (lf 6641530511650192507012) (lf 3375473) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 12685058213) (lf 5839167571) (lf 7449927759)) (node (node (lf 6241361941) (lf 16107217008) (lf 6241361941) (lf 6241361941)) (lf 68723570810925) (lf 12765570287955625000986) (lf 16980582593)) (node (node (lf 125906229436579) (lf 15704662122) (lf 125906229436579) (lf 125906229436579)) (lf 46734412161093) (lf 6778806307) (lf 3457315)))) (node (node (node (node (lf 1335443) (lf 3211569) (lf 1335443) (lf 1335443)) (node (lf 100616656707747) (lf 136349643374616) (lf 100616656707747) (lf 100616656707747)) (lf 8412670172896167501956) (lf 129757943210180)) (node (node (lf 1695919) (lf 3408215) (lf 1695919) (lf 1695919)) (node (lf 7449468971) (lf 125357748158536) (lf 7449468971) (lf 7449468971)) (lf 7315529805) (lf 68727060930667)) (node (node (lf 118209782210711) (lf 3539321) (lf 118209782210711) (lf 118209782210711)) (lf 12282405033) (lf 121510599237781) (lf 132507192107217)) (node (node (lf 6375596055) (lf 13422362631) (lf 6375596055) (lf 6375596055)) (lf 1564735) (lf 68725718556749) (lf 3449251))) (node (node (node (lf 319495) (lf 3359035) (lf 319495) (lf 319495)) (node (lf 1333091880732508196) (lf 100067638165556) (lf 1333091880732508196) (lf 1333091880732508196)) (lf 127007486189767) (lf 128108608413863)) (node (node (lf 1812127763) (lf 3514795) (lf 1812127763) (lf 1812127763)) (node (lf 62125695672361) (lf 126458199326806) (lf 62125695672361) (lf 62125695672361)) (lf 5302214727) (lf 132507057873125)) (node (node (lf 14563877013) (lf 1187973) (lf 14563877013) (lf 14563877013)) (lf 16711688361) (lf 1540282755446259734) (lf 2040041)) (node (node (lf 864779649745617040) (lf 16644104312) (lf 864779649745617040) (lf 864779649745617040)) (lf 864796144299327646) (lf 6376054863) (lf 3244303))) (node (node (node (lf 630801) (lf 3195205) (lf 630801) (lf 630801)) (node (lf 102815948431523) (lf 116560447045686) (lf 102815948431523) (lf 102815948431523)) (lf 1477220814650114056) (lf 136904835915945)) (node (node (lf 46731190542357) (lf 3441003) (lf 46731190542357) (lf 46731190542357)) (node (lf 3959840787) (lf 128658296356966) (lf 3959840787) (lf 3959840787)) (lf 1712209) (lf 7584211051)) (node (node (lf 981871590655615122) (lf 14228168788) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 119311307448473) (lf 1711436585126035516)) (node (node (lf 55528088969251) (lf 13422960712) (lf 55528088969251) (lf 55528088969251)) (lf 6644359235) (lf 6376104017) (lf 3424537))) (node (node (node (lf 647185) (lf 3178833) (lf 647185) (lf 647185)) (node (lf 7315365933) (lf 128655343566906) (lf 7315365933) (lf 7315365933)) (lf 58829979607107) (lf 1925227)) (node (node (lf 30238247673875) (lf 3482023) (lf 30238247673875) (lf 30238247673875)) (lf 103366241058964) (lf 6107619411) (lf 132507192058063)) (node (node (lf 12684861595) (lf 16912523388) (lf 12684861595) (lf 12684861595)) (lf 106115557187765) (lf 14832853147) (lf 138555110064320)) (node (node (lf 125906229502117) (lf 16644186232) (lf 125906229502117) (lf 125906229502117)) (lf 97926090784102505085681668) (lf 7181459523) (lf 3227941))))))
set_option maxRecDepth 524288 in
private def p2458864 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1e9c4698c6d139e07840f486ef0472241c46e8981127602c405680a30c6618c410382510ce6277c213842b0eda1dbc15081a1011a1ef43df878d0f221e2c40b887b100e004410c82d507461cbc12c850718eb1a4c3478499090131ce377863298e303741774bbd81c22ef2637c9cf18db0cc44ed4c6b930224ec05180ff02062bf211bc23700461132634c7af00cd319e3ad8c65975e1cda631caf7122d3186070851498bf0fec3074b158f122c5262ec42d0a71316e48e8b910a29316607082ee98af1dbc3b884c90b8e315604686fb0f8622cc4794879924221e2629c3e509521072628c4af095a187a627c70104521912619c4471865313625884169897111462486430a9e1c0437f811f0141312601184450c861924380822e988f12c420e4c45809604ea621c747188316f45684c3f887e190a61ec5550a9530ee28b8b99112530e647f8872986f193461ac6db0edd30ce37f8642984f30846138949178625343d08941064e2552618c69b0c3d30be103864c985b0e8c5e54c2b92e21a8c4b44c2997122452613c7a112820ccc4aa4c25840e1912611c7a7113a14e2610c9790f4225041a0895497ff24644504bfd926622725fdcb49118d2e864b68c1312d1215604683ad0f8223c442a489983fa199c31047a18f42041c4a6889912f203f44aa8737122a1e744148bfb174225225f4c5f9085a18c23d0c0fd113225e43d08be9129a25545cc882917432d9c4a883af064a0c6c4a2820717412fa644c8979178700b401582cf17251e863d08bfd12992ed635f8620901f12ec5f447a18f4225823e2c02f00562ed23d0c94912aa00a4015889912f21cdc48e87a30fc204ec48d87a110e6203c48a879d112603f401687c50ee20c1c1988bc28f8b00bc01580290b72178c2f0851b12ba15242a7855108422ffa3cdc08d0f361f1260fc37106b9307627685ec96c717045f9489996c6226260cc39f0ee12f664498929116d2ede1f1844a9133258407e802f005600a444c85530aae25744ac89550eee1dec4be8c1912e922665ec896101fa00bc01589550eee25f45db895d0b2e146c44c87a3105e00b40158329066a25344a4830505e12ede3bd89750eee25f401780291682152c2dc8421183a2564276845b10e21e7c45c85e70b1225945db83a30e9e254260ecb410a9616e42208bf312d9306e37b876c97b3258407e89550eee2f644be4c198b2e13b428d88930f3a21bc45b845b0bce10842dc854e97b300bc016802b17b225742cb851b11321e8c4178329066a25344a482cf05e1204e36580788f4b1e944094c178d7e1c9a406c91910193056607875a982700bc0168b729823104c30f4b63820e2d8a607caf51055303657a889498171b94604c5f10c61301e2f88634980b17c43728632980708943224c0197c2202a5ffc45b12b12ff64a48bfb863a25525fcc4410c852fde37c876e97eb16f45f9c6e50ed92fc6016802b005204ec17a87dd97ca1f725f7c2b301412fb63cf88b897d717142f68be9897a1db25f3c84906f92f96494882897c721bc5f0c92911912f7e39b813b17bb24745edc8bf0fc12f665a08bd78b721dc231cc6ef0c712f5639a8bd38f3e245a3f2c9210fc92f463b884c90edd2f3e046814d0f7a1f9e49187e6979b1ab45a24bcb8b821dc25e4c76d054a0eb25e3c6eb0ed92f162e487709787090c4a24bc1805e00ac5de4bbf923623643194bbd89ee145a5ddc7a1101d2ee63688078976f0ca44a64bb58b2e146a5d9c7e712461f525d8c5b90ed92ebe48a8bad9252249a5d5c8290f3a202c1214ba99616209a5d3c79d11a92e962de8770974716e42a44ba1805a00a45adcb5b04852dbe5b7880e973f17542a74b07960e20ca5cec6db0c892e6e5a782ec90631e944184b998f3a2e5e48a8736972b00b40158b938e722454494882905e12e463d18898919b145c44bc8cd11fe225a5c7c2f1171b226445f882e971721bc5c4c92911252e1e594882c970b1b943b74b7f8be22dfa5c1c63117032d244894b7f805e00b45bec61316f72cc439c4b79922e246447d4b778b121d6a5bac42b0c612dce2f8861296e321cc5b7c8ff12352db6488880696c72d8c4a64b6b86b620fe3d3883e96d314e4263876c96cf0b445b2c02d00560bc25b1c32912a92d862208b5096b72d6c4074b5f882611e25aec6eb0edd21d63d1887496b71e845acc91b0e752d5e220864896ab1efc5a9c91110d12d462a8854a969f1ce4597cb2f10512d36220865d0c912066478881896970b441b882ec969324cc4694b4787f6184a5a2c5f10c212d0e20a852105fe0e441c780789683154c2a44b3f90f2248442e4b3d8c46188425986cd00f12cee31186210966105a59ac4d916692ce62f9869d0d1d2cde2f986a30d192cd615b80a0966717cc3494b3191922cbe4948914965b0c2431988399072236647f88d89657034c1784b298f422332593c10706152c961fd85129647084c1844b1f963e2272590c79d10520bba58fc7a711212c4600881e916212c763de8b1b80ce2c663c687b0962f1b743194b158f0e0042589c0111623019c3c389210f5d2c3e39c8309161b244c585c93310652c2644e8b078f4e2c1648987329607234c3184b0187461dba57fc4410a8d2bf610a821715f70044046878b12461ef257cc7bd01192bde3ab8af58f3e24aa579c2250c91) (ReplayFast.packedGroup 6 0x33be2c18cef0aa2277c2de8cf397aa33ca67ac667139533ce2c188b9196231f2677c731138e279c2b4844f19de246445c8bcb0b7a1db415284ff1302028c2f485e7036a203c04687bd0f76248c490887b10fe1cec48a8913125224cc454889d0aea14e424983db09de32242414cf1811a1f0447887f3037133be48b873a99db22e42f748bd917e22f2675c69f0ead339e23889de8f3b1e746734ce981fa0c2a673c9270ead3396206861f0c760fa2671c1e71395305660a82ec99b7336c2f44ce18d36188266fc3710eb533761b5875a99b72ff445a4cd98e6a1ab46314cd79692249266ac93311ed334e631873499a32fcc4f94ccf8126023c666c57d0bb5332e5d688b699930ca43c14cc381a6330a663c13701fa152a662c0ed05fd30f608b8c3c99870fac2954cc183ce2d1265fc6db0ed92d565aa808c997b32c465dcbed0e6532e605980ad196f110432e855708ed32d607082f09967084c3194cb189da179a5d3c2130e5e18cc5d38906906f246441b48d79232235a657c0e118b7316c39c4cad914a22fc41d4bed97da245a655c1e705e932a65fe8912994f041c29d46d993ee1cf430285c1191227ec05980b100da01ac36c4ca58db61c9a651c4f70a2532865d4830a8db31db436d86d90e4d327e19f89da993b2dec5a34c9b8ef6276a64cc4f70a29325e27686df0e2132560da85ec992717cc648c73b16621842647c22b0c993236115864899131b7c3b64c87918e1842641c5f30c2131f63c889fa98ef1ddc4ed4b998dde18c257ac6df046d1f8636d82378b821db209fc9db13ee04fc3ce823713fe23e43f088c98ef627ea3f0c69d0dbe1c443b684ed0b82277c2ab89e68f4f0b5c18547a395ea232a3c3c4ed0e210e26276871a846f2e6409fc9f70be6232449382371396079c4e7813f07120dac17c89db0726280c351860f19121d7a1c4c2371396079c4e7838918d6271a1c4c2371396079c4e781db05fe1d044ff8787046e272c39c891d0f461f8448987a7113a20cc0f389cf01a60e24449c10718f51eae1fc860e8ebb140458a4389826e08ec4ed831d0f56274a09fc9f71126249c11b89cb03ce273c3a08787120e17cc4f184f70a62076c2b383890a26145430680d305fe04fc1b5875d14050e262f984f70b2e280c09fc13f06420bfc1c489d28f0f08dc4e581e7139e1e1c635c33313b51e1e3a082371396077c0f281e7124e23240ed89f718ee278c3c38a0316071a8c3c4c5970ead1e1e0ed88c9124e08dc4e581e703ca077c3a08c7713c6271c44989f700d224fc63580d301f202d458e89811276028c58183f500221e1c3c487af00ce166428a84f918f92c0e581858518fb1d1c4f54c6b846e272c0ed81e7139e31ac17f4c77938e279c4e589ff139e320c1a4855113be012c4fb8c8705fe148428f8c77140631f43cf8c8b8ef227ea63ec3f907de31f263bc5f30d461d5c30784a107de31da644c58307d614b2643c36b0726280c642c6a30eb1320e4e78c81863a276a63fc2130c6931f64c0893b014614b4069873b123a1e8c3f0813b18fa06dc5894c7d826e03fc63dc9db18f30c744e94c77930224ec051873b0eae24742c1859d0f4614b403387e101a61ebc09b87890f0e276c008831d01fe274a637c4fb09fa2c4a635c39313b52c762f986a507fa183a581c5f30c1e146c28986a509f6260449d80a301ae037c58946d98eea1b621c4c38913ae0b5c3974801866a276a11bc2370e8227fa11bc23713ee276c464879f13f617cc400860e90071b6c32148018d461de4501479f8be61e3634e860e8dc31a744fd4237846e27dc3c689fb0dc2274c371c32513b51b8630683eb13e608e44648733122e1e7c47d880110061b8c4ef84ed0dc21c6a3c5c9230f151b8e05980ad0cc2110423946e184ea1ccc48b879f11f618342f989810146317c27689e30e22155437086e3138e040c04687bb0f12207416048038e6624743d187e1122e1e7c47d89130f4e20cc46485f3066e18344f9823903b6260449d80b1015a028c10381c304a219844ef8c5f07f213b44f1871b0e22155413a8299138e086c40187890f5e1fec03381eb01ba06dc09a48018e6227cc0ed80b1015a200410382510cc2218c2b4480193ce1ccc48987a7106622744008107138e218e19e89da900f2c74046480193ce1eae3d585c10a751eae396830c8f1b076c11b89f3016202b432d8251044a1e344e94797820e14f23c6c78d0f231de44ed478d93ee183449388dd0be6181449d80b30162028c036806b14061b643ab87590b3a1c9c250827b0db6019c347876f16021edc0e2829d04b21e5c40d4337861a0b3c637423793ee17cc3c889fb0d3a1b7411c88c903b6260449d80a30c1e08dc4ff87331226245c48e87a70f3e1e8c46988fb0fc218cc31887110e26070c1e9849b08a212e413a8807139e07ac19b831f0ff61ff440089c713a61e243c6879718d61e1c3d58863002201441ff80d7026d08de1f58629046e277c1fd89e30aa6279c21684ed0e2223dc4998b02846f02cc05880ad012602444c285570cea0944239832d046d201e11c88931052260449d80a30e66244c48b87a70f3e234c47d86330c621c4438983d309361144403878d0f161ec442f801100ce0ffc16a80d909fa0bbc0bc8514900f0a54051881f05811e460ed89f70be61d044ff87331226)) (q (ReplayFast.packedGroup 6 0x2343de89230f6236cc35586a900cd20ce39b8d87122904d606a8134905305dc3ad47bb9a8602323d7c4550a7d192e1928a5f1af62adc3258a9b1aee2ad4164877915720cf41988a11148e1ebc39989151252249c6db82cf122e24646d78913126620cc45c891b11fe21cc414823913c225744d187bb0ede1db41d485c5011a1ef449187b10ffa36e46dd875b06ee019c24f84a30bde118c0988133061a0bc40e181ec8f770b3c3998917123236bc4898933106622e448d88ff10e624544948829124e2ad442f87bb0b8a12f426385e708c21d5409982ee8f770b3c6d886db0d3636dc55a89e112ba268c04687bd0f86248c45987b111e636e46dd8aaf0eb6199c1bb872700ce137c25186a90bce116437d876b0c5e0c223d7c7331b5e2454494892713c225744d18db30f5e24843dd8d850ede1db41d485c5011936164ae89e10e66245449489271b661ebc49087bb0eae0b3c6d78913126620cc48d88ff10e6268c36d885f1b62179404686f7098e2ac4230865b026236143224dbb8b361d54033827d05d9217e39989151252249c6db8913126620cc1678db10db6245c48c8daf1172246c47f8873105208e44f0895d13462fac04687bd0f76248c49087b110be1ea46d9869b1b722abc333872709be17b42f7876b0b361d54201830b05de04bc026440388c2118c1e984029b731adc35c80669b6f16746dac3790eb536ce3ac875706f20ddc2cd80669b630a9415183089b5f0eac6d6c5c70ee136ae06e837905dd35e60bb82ee9aef35e46bb47b780ce22cc3db4d798e1235ec6bc4da98b9213fc29c4da78e52183a6d2cbd511f5368e34d86249b431a7c3ac4d9f8b122ab26cec2cf020e0c34656853e9b3310842a34d7b8ef62ad43a7874d155a2acc6b7c5bd19111e2e3c58010913b1624675464b867e2adc1928a5f0662291c39a89131266227441982cf067a28446bd8d6f020e0c34185864b046d36061608b1980ce2c6440f464b840e041c36d876b0a7e1084317864a9adf35ec5558d811a0635ba6c0c6db1b0236626cdc06707fe1ecc430c91110c136665fc8ab09b2f0a5c14a83089af719cc19f8d7a9b2b034c1774d939246217a6c8c6db0ed614fc21086469b1f137c21084769b1b1b6c6c5c4210c8536262c487568c97192c5584d879252249c3ac4d85840e0c326c1c2150bfa18ca6c0c74f0e9a2ab45598d7f8b7a35f6377876c9af71d243be4d798ea61df26bbc749157135ce5c0873299ab35cc31848d399aa234a6bac4ff155935ce394853c9ae31d345594d6f8e9e2ab26b6cbad11f135ae208861e90271a6c38d46d58d9a204a369c6d300ee1b526b4c6110c2e17d41ff4d6785ae0e8c1ae4d659602296a6b1c22b0635358621f8648877f06ac0d78b40877b0efc04d83bc9abf10b46aec737195214fa68dc92b1172167468d875a9ab70eac2e887709ab3112426584d90e4d355e2d685ab00f1355627686dd0d3e1c426a9c735170218d259dcb3b006e188a483c9070e5d2cb610985f9165935460f886209717144c5c5845e97c72f8c22f4bef808e2fba6a7c033006e14aa592c4f91649353633186268fbb1f741774d4b85a20b3c52c4d498aa614a26a3c1e71a8233026a2c5f10be62b7a6a1c9210f7535065c382ec9a7f0f942454bfb8c622fec3074d3d806600dc2964d3b8cb23432476c92111d934e6046810d0f8223c43ec4d3785a20bb269ac5131a67225c3094d3190720c22697c6a30ead34b634d875695ef183c465caf71195339e05980ad084210b46734c17816602c437e8c169a0b15746824d2b8d5a34aa44ac919112934ae1fd8d298a26349e57b88948f3b1c443ce88f89a4324644654d1f93ee2bd44fd47df92321f7a62bc5b118ae27fc69089d31a3e326c3b78d2593f61b7c4344d238e5a1452690cc5713fe345e19489da98171ab46058cd70ead31f62fc886890e324644384c5798fa315a667c55115fd315e39b8a030b062454494892718ae1cc42d88781063a273c66f8d1c98af274c5018d17199e1cdc2d88583122a244c4948933124e20cc3ab8d1d0d3618a44fd8981016602c405183a305ae2c0418486db05461c9c62b864f0d4627ba68bc9d30b62345c68fc3a31a3b1d3c4eb4d1b82e217a268cc5f90dde32ca68bc9f30b621dbc3778868907b216c41e4c7d999e31f268ac0e10a35344e19389da99c717c43568c5e99a30fec28d4ccf8f7e280c2d885830e662454494892719d621a63a589f68f7f1d1c2d8479199c60bc22d8cccf0b62160c4f58d1313fe1e444fd85bd19a216f465e89df0c522bfc4f384ff0b7a32f44c080a30eda1ccc37686eb122a245c4898929123224cc45488b9113a17a43b88193011a1efc48888690a7215d41ed84349a23079c178444d816602b44c2809308ee11e4203844c8f231e446884ce999d21522689cc771a2301a403685b491431d5c450892a9a1f05044e34d0d816602c434d86a30e4e1bf44fb4d0b84421912684c74d13ed341e32886449143246445085389a0b19a45afc0b3015a2d7a681c5bd0ed923f647f88fc98531ccc61485129a03194c6084cff83fa33f632a862299f71a746414cf9860e18da67bc7bf011933ce6328cea99df193c30f45b193d601a403685b10b6a33bc2b089ff0aaa279c2dd855f19e6277a677ccef13fe154c4f387750b7627ec644874513ed) (q (ReplayFast.packedGroup 6 0x2fe426d81ad0bb53826311861f05160802628cc5109e5381e1b68e0583c60bb2701c247048a070c10e41478a0e14140a38afa9c032b9c2768aa29bff2f642894c239846244a6fec8bd0bcd37ee5598c89156937e6117802303a62cea6fbc14d01ca1f3c3f44df587460c2a6f9c4d9089137c632886429bdf10341f44ddd96ce1dc41d283a70eda1ca439b8913123a2ff445e85390a76376c02083df0c56131c6ef8cf703ba37744124ded899613ca6f5c2bd0e3137763c786891bb937a63088af90d4a2c6a6f3c3a7074a201a58ccb19058537963e787b29bbf06746ed8041074a1db426387bb1bca377c2bb4de58b16161c634836d1a6d378e2528c689bc313b42304ddf86a634da6eec0bf0af52d5602083a50eda131c5aa84349bb702ac05385ec93d727ac00e8019003622fa6e5cdcb029537663eb8cf69baf17dc2fa85f10082144c64c83fb01b6374a6eac1b90f321fca25fc041097e374e21a801110d537462ca8dcf87fa144a6e6c7ed0371059e27c85850bce17a440787b50fe606e40b3816f0aee145444a88aa9b971f9c57c4dc98bd22fac2ca88069b8f16f42e08aba9b8b0b5c1844dc38a560f8c2a54dc18b122b42266c4cd09ae11da6dfc979137a27f45768a1f0bd2179c0db81b509cb13ac27288069b7b2ebc6424dbb820e14fa6dcca690d4629926d9c1a902bd361e02582469b0b0ac415a81d89af708a43264d7794da26645414d618cca187a6acc6590c8531ce02480450a95270e2fc8c72937f162456649b7936e29c24ddc3a314b526de4cc8a5a936726644d6ca6b191229a24d4c6dd0d1926966a289a18d46183a4cec5f30c1d26464c88ae70d462b624ccc3a30ee11766276804b08c1175e2ec809d0bad265604c80950bb9048e0d68122808702b402149918d3e1ab456b4985942a041c5314921924226143ab498d931216d429249898a56061c29249858eb20dc42c48a4a93070dc4356893312e7303c3ac496780ea057249fc049008e193249bc5370619248e0ea89229267079c5a5492988321492490c9210ead248e14082009243162453c491983ca2d12012c977004924464b18918921f257c488490d92ae243a485c94f121924264bf890a920f25ec484490592e6241a47fc95b120923c64a588fe91cb250c47848c592de2392461c947118923064a988c2917f259c46048b3927e22fa42cc93d116500e649c80388143009c42c40438062010a02ac03100a9015e0188056809f0294027404d814a0132028c0a500a1013e01d804e809b00ec02640518076014200ec01d0141006e00d80a08033006405040259376009248cc9a9004924464d28024921f2674012490d932a0092485c9c3004924264df8024920f26dc01249059342009247fc991004923c64c4802491cb26cc01248c5931a0092461c999004923064d68024917f261401248b39306009204bc0970049025604a8024809301240124047808e009201cc0390049216649b8024813302640124045808a0092033c85900cd004642c8010811b22cc046479591661e523dac8f10f691e6647887988f2723c43c94825922220923e3c9110f8d1e3e488878e8fff24443ff47d792221f5a3e7c9110f9d1eb648887ac8c07248c30147f792461fda170c92305c122b649188e490f7248c43d48179246205a3fec9230ff91f3649187cc8feb24843fa484f9242213a40ac92110291f4e49087d29117246444548a99252241a064c9290191229e49488a8908324a44204889926622223e0c9330f81216e49988a68f87216c3e147b990b61ee2423c85b108d1f8e42d87e2914b22fc456488f917e22920e8c8ff03a11cbe487872e911b2434397488b92121cba444c9050e5d221e485872e8c07230430148259186180a3fcc8c50c05142644685088fef222428447f5910e14223e4c88f0a111f1e445850885c3209417041d18fee07423e1c7f903a11f063fa81d081931f1c06447b98f920322046c7c301191ed63e0808c80cf1ee403347b38f66019a3ccc7b500cd00463cc80108f2b1e5400847938f2600423c7c78f00212d0e01b8b4297f717c45fd4c4b803a312a624c01d18912bf601f8afc9aa701246ac4d438be2354a69fc6dd17d118e62fc8638989b194c6b0410f807a043a161c0a905850b1605482c48373029c0dc40e580560392073c02b01cd0b0605482c083df00b40f741eb805a07aa0f6c02d03d9044601e8110821b00f4086421b807e086a10cc03f0431087601f821c886701042194437808210da21ac04108691006017840087ff00bc1ff404f8052013a026c029009913be05584ee80a300a40284c178c9e305a5dbc049176d311e01b8c4c889700dc62344498092112220dc0490895016601b841a8087010c02c44f3816613ca27ac0b309e903de01980f681f300cc07c40fb806603ea165c0b105950b3605882cc837f02bc0df40558086015202bc04300ad2cd60248b34824301140904123808a048a093c045024d04960228124846b011c11a422f808e08ba094c0450251105e01b84168467011c1194231808e08c220ec0370839106601b8418883f00dc20f4203806a080a102c0350409080601a820098a712a469f4927806e314a48bc0770739238647f88e08493092423948dd87521dba415c919105521ce0fd862090bf24a446e47bd8b8236723d8cdb70de6) (ReplayFast.packedGroup 6 0x14521f8c59719be24ac44a87c5125e22f45e9882b05a20dc439b8d371cb6381c17789bd13fa077406d83f09d6323644434b698b9e2da2757c4c70a713ab62e78c1a9d57165c66f892f117a24ac5e9882b112a0e941d382d106e234dc72d8e0716ca0bbc0ee80db0e6e26f44fe83f187e239b62e28e6c87e31eec1f88af89d5313942f34ea794a21b7c5294ea58842116206cc7bb15f238fc74b8c5b0a260ff41fa8c6901b21e2a751c65917f13a862ac854901fa045c3d38a3e9d3f1eec57c8e3f1d3e3a5c62d4e9f81be035c1f8cc6907e21e2a74ec5f70bea1e2a74dc5c11cbd3a6671f8c611d2f13ec27e878a9d2b02fc0884e93905e2f6c5c8882d18722ca4070804b07f63a1462285e508c53a466f8844516753a3e0eb82629d1b2f945e58771158e16e42ad85491746045c5374ba3906a0c2c3b880fd174539ee39b891517ca381c72d891d117a077473e8e7b074e0e943b58dc8990f22246434e8b822e3a262ac84410a9539e61158447047539be3cd8cf710d61f5c08680db086a0fec28b4dc99cde06e46e4423d85a21cdc48a8be505e2038406d8e071cb62d9448e88bd12362eec420876f0ee2171c2e28e831cf21eec57c87a90fda207463487e71c7e06e40a685ef06c2139c27581cb009e0b0c11e4e87814a02a41234e8587f6144c3948b469d070a64151823e9d030a7c40347f99152145c1ec87f89cf31cdc48a8b891cf139f639b87710b8a171c3b7891517ca396c4208b8903ba00b41688e7d10822e240f181dd03ce00b416885951c7e38d43db8af911521bd437c829f0ff20f641ad82eb0a2d39f673a8e7d09f6144c73fc3d9115139f63c9878f0fd633dc0a6829f06c139c60f08737122a2f9472d884105a239d473e82eb1ce139f639b89151712316c28d8e2f07fa31a273dc737122a2f9472d8b890eda1dbc2e385c5074a39e63dd8cf715f231a471f83f11cea1e3a73bc737122a2f947038e5b123a22f45c4895513362764168876f1aca0e943dd8cf715f21fb46348e3f07e239d43c781dd05e2038450681b9022e17bc2a484e70ab22a1a73ac4fd01b6316a1f8c4fb07e2144a739c2d1137a27f47398827161620fc1858dd9017e0d72739c2d11cb60bbc06d89bd13fa376473988349bb30c2c6d88dd9021d39ce4208e7186ba2f3c1ad4e6f8fda1fbc3dd8e3f1cdb203c2f3445188a217b2735c6e5152139a656c86df15ad399e54986df152939961a083291411398e3898711057a1392730c4fb0bfe222a72fc4f70a75397627b888a9cb70b441b780e305dd117636d8d8700960a641218af9040e2c6c32683f909ce108422e423b803a006402340c9947a2bc42e085c50b8e16e439b891517ca381c4898b0b123630e45dd884105a203243b5823b06de1fde177816906b908ee36d8ac717ca28f44be8a0113822ae411d82f10fee29bc18583091b6202dc103821315f22b943e68b1b199e19340728aa9084204bc72f47f797ca0bc45638ab90ada387451080d51cb22b1c50089c115721bd472d8af9001e18043fb88a884771b6c51e897d140227040ee8e5d14de0c246d88207042608ec57c8ae51636333c3268aa90842397e27384609cbb28f472c8e5b9c3a28841808a0113821bbc36f86f515ca1eec0468ccf103a202455482c3043a3916025824481932b1c51e8af115721cdc48a8be51c0e247445e891b11b22eec42f88410ada25f450089c105a21dbc58083a514de2be43dd808d1c3a20744048a2101920bb417781dd01aa0374727878b163611ec2ff88a90d1a0f7425286a1093e18c416185ef043a25fe099824481932b1c5808a6f157238745108a0113821dbc1d28af9073e28f45f28e0710be25f4168836f06a60d4458d80c905e2035472c8e5b0bfe3912064c2d105d639645808a6f10be25f44bf8a011382396c39485ff0bf2391457280b5019203f42a78d63088a012272dc68f09321a4a727c7e7102e096c1af80b9029922c655c897d140227042b686f31c9e2be43dd85a916361fb4458852c9caf28f40ed8e571cb31d2c5754e578db628044e08c890dde1bcc5778ae50f76193c40e86450586081c11f4e558d7e3932458cab907d6104c55484e71162118c02581b89ca71b6c4bf8c890dde393c5778ae501d6193c3228623045610340234e518096118a727ca0312fe32243778aef15ca1b54726c64f0c41392e2f986a50d1d389e0f385f119821be47134de98be61bd46f44e4983ce2d3c69b4e4783ce185a458c97d140217a42f6849d00ce22c42d14bcf853e2f3a6fbc0b91bed3916300878b15f20e9437a876e9c871bf43214e418dbe2c0271fc5990b2a2c6a703c2d11c0d38f61788e3b8e5214443094e398b0e2c6a71bc6e5160138d60ee81e318dd38ce5c382f09c63161427c82d101c23184448889b10b620c42bb835305dd2e3e0708b8f18c138be27d84fd162938b62dc80fd168138ae283878e9c53079c2f88cc11836389e3098af909462c6a661cbe505e2034c45385291986160c39485769c4b1af403388ea9c47012c67b846108c62d4c710c3d3086d387e4f889b1100d330e5f08be50c26330c1784e1d8aaa386e08b85489c3317fc28288a89c2f06e42f74e1591b20b442fc88a90a0e141470986330de233dc3c7825703ba0742709c211041a2bea708c5871c1f139c2f34e0d83b61882705cccf16c2)))) (q (q (ReplayFast.packedGroup 6 0x354763c5bd1cda179c57c8b1b0f16124c2828574969f2b4463289e9135625945a78bd51d8d31064958bd30e6e31043b84ef79d562ab455b8ef58b123b6a0cbc197017e053276dcc6519bd3a06270842908c132860ce819302712e560bb8b6b969e0bba590c01b118523a6168891517ca210469b835b0ede09f474047f78036241a3f4c7710fbb337c2c1873105a20dc42e087dd0fee1fa44e889e50aa635245d180d316411fde6108b65194225323f4c5c706e21d645b58cdf0b361f1c16888e90f32001401e89930fd60c2c0a6883510820d723eeccdf0bc217042dc858305a20dc477b87e9014a279470e8d491682271406980fd0fba04e23f4ccdf0bc217042e385b906e21d645b5859b0f8e0b444748799000a00f401d89a70fd638740a6898706ba04e43ef88428f8f0b441b887f6801315b416883711df23b6c495892510562f4c41f8b651a6e381c177835d06b62f2c3b7877103ba02e414f85c7029a1fa43f587cf1032039412d868b11161f1c0048b951dd53b6e2b68cdf0b063b6c3b88ef512f23bee5e1894c9df315b4168837106023be449589250fbe20ac41f8b651a6e381c177835d06b62f2c3b7877103ba02e414f85c7029a1fa43f587cf0fae2064072811104b61a2c44587c700123bac05380a502713be62b68cdf0b063b6c3b88cdf06e216e42e085e11dea3bde5f889611c3a250277acecb11d23bce39b89bc8fef36dc4958925105620fc3fb4ef18ee2268c4f0895d0ada0b442e088e91dd62aac5d68a111ddf156c5d14eed9b6e303c6d54eeb8b8a171c168837111d224ac492882b107e0bbc1ae835b0ede03545e748e98b8a171c1b88cdf0eb2166c5b58b1b0f6e2be4474876f05a20dc437a829f0dda0d6c35d8843105624ca5b5c2d116d537966f280e49dd327844ae856d156e1cdc765c2d106e224545d68be51082337c6db835d0ee2166c2e38eca9c1f166c7074ee78e9628da772c53f0a72030c0864135931625144e483a5074e0b441b88ee50e6e245448e8bad17ca21045ed8cdf1b6e1d6469b82ef0b3609f406a813516361e6463487b70eda2be43f5881511d21ec4375814d0d760d7c0f0825a9dcb262c4a289c906e21cdc48a891d175a2f9445e8cdf1b6e1d6469b859b04fa3752771c0b70a0614ea6eacb1b1baa2be2770c6ef15c53b7e06985289dbb1fbc57c81b909c217b274ac99b0652264a23dc3a5074e0b441b885c50ed633dc57c878f1636393c23d86a90bfe1a326eac5c51cda203c2cd8dd50bd91f6601580290f4204da09ac3a507460e9c16885c50b8217843da8af917e21fac3ec8b1b04e60d7c0a68e9502693b5652f8a111c362aaa3e8c92b19be166c2c183710eb236dc42183a5074e0b445b28d371c0e0bbc7638ecb03ba31a406989a306be20546a4825b134e1a1411b41338fa224ac5e98133172b1cdc4fe41338fa224ac415892f117a249441f892d11c22f4c5ff8871101a0b441d1873714da2a5c0998dab08470c9c50f41338e6e2adc1b88d3703ba0b441778e0716ca15b409985830b36108a099c3a314da26f41d283a705a20dc473687b5011a33dc57c87f31012208c58d8e4f0d522e542f4876d191206e409986ef058608741224b95937a16e42e0876b158a387450f80d50f1e17fc23d868c8fa3337c6db85830b363b6c5ca882b10e22ffc5e984239db60b445b28e070f321f441b882ef01a62c6c49983a5074e1cdc55b89bd15b62be42e285290a5a0fac2098aa709c23b7406a804b1daa108c22d4edd956e039450f80bd016e155429d8ac49db70b441b889fd13c239244f680a501561cdc48a891b17ca30e417780d30a5a0fac2098ed188c627725cac2d1172a3b4401580290f422d9476cc82f17b604da768cb951086337c2cd83710eb236dc1d283a70ada0b44768803d000e00ec4de8737122a24745f28bdb1c0e3b2c09c87b706be178440d876d0d0a096a768c56d1d8e20c448f83710eb2337c2cd8db7074a0e9c39b8ed10eda1ec47664ed1874a0e9c2e28af916361aac7664ec79086337c2cd8db7074a0e9c16883711a6e381c76581dd16361edc1af8af91036171412d87b10ed92e5666f859b1b6e2e547638a1f130e2504760c3a5074e3b425cac2d10b8235747608b9512f13576020803d1aba26f2760ccdf0b360dc43ac8db70ada3b0276bc4130a493b5669b8e071d8707745894ec18b82210c1d283a705a23b0c7608b1b1c0e09cc413835f17fa053428180bf0a753b1e66f859b1b6e0e941d38ec7158a25844d38ed18e6e24545f28e0716362be42e28ec09d8f0e8c7688ec713363b4e19389929da32554193894c9d9f10342924ecb85a2381c177879901721fac0a64ec799be160c1d182d106e23b2c1d383a51b6e337c2cd8ec70eda3b043d88b1b1c0e20c448f87371d9b1d2c5744ecb94da297c39b8555122a2f946cacd950a513b26005800f0a113b0645c87ef1d822be2763c3a5074e16e42e28e1d15f22adc58d8ec5969e381a761c8b90fd61f943da87ed0b8a3b0640781b90bd93afe0c985e8839f0b4449589251056222c41f835d06b6073c345825b00c2078c0a680db05e52dae703827316d6209a75ece1b15153aee345825a9d73038c1794e1b8ab6386a1f8c5c70b2e337c4958bd307e21cdc51d4eb785a2396c17780db02993ad6179851503ba3a5a759c4fd01b6) (q (ReplayFast.packedGroup 6 0x3cb43db808518361bcc71a87f89b931dc41d283a70eda0b446e48ab912ba27844d18ab715121de455a86eb0e6a1ed448a891d0fe62f9445e8e071c2e35e61b78d789c2f06e427285ec9b9316647958771074a0e9c4cc8ec50e6e245448e8be5117a2d9c6ed8dc9132636fe4c38327133513ae275874714792f7e1b0835d04e20a7c71f8af889d713ac78e85e101c236fc0528bdf13f936fe2b68e7d1e5113ae78e85df0b8216e42b682d109d6385c05289fd13a227144f287370746246c4898c3916160c2c6e280fd042627c47448dbf0a9d39ce21084609c2f17042e285c71c2e2bc44bc89bd14da0e8c5808e7306da2a5c71f877915f21bb45764e178b8a0b447628737122a244c5f28b0b16ce38fc70b83a313263c52275c5df0b8216e4794873709d6246c05289c513ca30e408b85490a9e15646dfc42108c22772275c5c10b8a16e42b68ec50e6e24545f28b671c7e13ac11e8041130e269c08b85490ab239ea275cf150e8e2702211c56d069a108c27589991aee289452f89d11b7e3c7a275c2d10b8e17142e084eb139225144c58a3b145a289439b83a3160239d448a891317122f945858dd91b8a36c40708c6115f20bc40e18e9689d717142e3856d05a213ac74c8ab913c2268c55b8a5f0e6e3b141d18b01122a244c5f2884116162a24638830b1b8a36c43bc80ff04162be455a87e7102e1b7c0a6825b06c13a662b680e11e6639f45788a6d07463b345804e7d8b8a171c79683a51cf913ae2e085c50b8e0b442758ab913c2268c55b8a5f07462c0439b891512262f945858a891bb20c2c6e28db10ef2002c00680b70186084c57c8ab51cef0bc445486df03ce180a275ce770b8217142e3856d05a213ac5788979137a29b41d18b011ce60dbc1b68a970ef22bb437687bb09ca1fb40dc8e718bde22e444a88371d663762275c2d11e4e1cdc4898b0b09d6385e11e803d007e0c444c9423d8e6e24545f28b67047913ae39b891517ca2d9c48e88bd17a617142e383a3074a26ec53789930ef21eec7608a6b0fda13ac70b44238ada0b442118e710ee20e9c1d28dbf147a27244a2898b147628b4514873701c21de448a891d14722f9445e8e5b05de179c1b684e49b7f1dc41d283a700c22ae44ae89e113462adc54487371d8a1de448a891d156a2f9445e8c711d5101863b883a5074e1db416880e11e663cc45788979137a2a5c3bc8aed0dd63c543f38dbf06da078c7038b8f104e13f474b883f04a60d7c030814c9b7f26f44bc80e11e6604ac6df88b9112a20ac74c8f3783ba0bc2798c0e11e661cdc796891d117a39b2738c56d05a2171c2e28f31147a27244a2898b147628b439b80e1122a246c5c48be511fa146c72d82ef05e20fac1b681db14521de451c8f370ede1b7c7388a3714661b0c3124f378b8a171c1d2876b1e2a1eec2728b1b103a128c16087169e633cc478e4c7185a20dbc6384f318ada03847998f310ede39f45788ecd952e1de4576856d01c23ccc73e86df1d993cd640b87e705a2079c0ee825b1d2e3a641b08891029a222400686029cfb03842e285c705a21cdc796891501062f9473e82f09e6702ac05380a50bde04ec3ef88b89e630e942e285c71e523cb607082d10e6e3b1448a891d17122f945ed8b6705e2077474f803d007604da211c4231e5a2812797c77914513cb61938a289bf7246c46c86368847108c7968ab915121de43a58dfa9e5b3cb44fe8cbb9976376a796cf1f1e572bc454b877915da32247664f1f8ee20e941d38ec51e4e1cdc48a891d17ca22f45b38dc90bd2179c4e0899b03721de43f789b909d62c6a211c4231e3b1d1c55c442388461dbc78e8e778156029c4fe8ced997617ba211ce77084602ac0538cec9e3b3c7c4158e5b1e3e2f4c39b85c1158a287c2dc81170a921564553854f084226f44bc8af1112a3acc43885c50b8e15b41688f1d152e22dc3bc884115da1bb42768af908b21f9c1fb814d16360db41ae4f1f9e3e3c9c794c74715e13c7e2b68f1f143e25044c3823c9e3f22e478ec5c10ada3c745628961134e08f278ec5c50b8e16e42b681170a92153c2ac84211cf62bc44de8a97154e1de457686ed09da1eec78e4e7b8e6e245448d8be518722d9c11e803b1382266c4cf87791bc226e211ece7b047939de2118e771e3d108e5e98737084539de2e08f27143e39dc5624f278e6e2cbc72d4e77864e39da792c77912ed3c7e45c8f1f1d8a108e2118a969e431de454b4f1f874a17042e285c71e422b1c4b089a715161de43dd8f1f15853c8e2728e169e433c84017802b0a362e345b34f21874a17142e38e77064e261c78d87bb1e3f139478ec7ed1c2d39de3b585c50b8e16e473b8a969e372884506877914393c665438779154909ce1b9875904e60d6a78bc6ed1bd53c561d383a515f13c4e40784c708c13c4635c89189beb0b5c6fa4f0f8ee20e941d3875b0eae179c7368373093e201a786c9cd131e25241d28af916363c2e1b987590d563c263a58a509e0f32ec7804f0586e61d6a781c9cf0032007400d88f092ff1cdc48e88bd12362eec48a8b890b2e2be43dd808d1d3e2c6c40e88f30016003c35986a9093e128c16186fb0bde146c709897e9e0339b43dd8dd50fda127c70b4eff975a337a6cfc5971b3d15c648a884106ba15c43b84efd9bb639b42f48dcd8f7605bc6e64ef99dda) (ReplayFast.packedGroup 6 0x3b1448a891b123a2f9461c88bd18e2066c569836f0c561174563436f8eda1dc40258e1119d1066e51e8737122a2f94638891d117a246c61c8bbb1d8a26645378771074a0e9c1688be517c21db451e897d14022704285874b15d6066c1b78add1cae22c222ecad30e6e24545f28c71123a22f45f08ec512fa28044e08771074a0e9c22e8ae5183638a478a8add163612447088aa90aa2104c4c6445d8e6e24545f28c71123a22f45f08ec512fa28044e0876d0db61dc41d3845d15d61bcc1b78f1515ba2c6c0b38e111551117639b891517ca31c448d8c3917763b144be8a0113821db436d8771074e0b443018add03ce39241a98cc30aa22aa40258f1308b9180e35f864f02ce187c3218aa907d61084249c04b08bd108e0d480d086df1bcc211419b81a60bc40ed81e71ca62b720a3c0c9028e28a43bc8a3919121d1451b414780c203240cd814706de1c243c28735122a2f947038b67123a22f44cc86031da6261a1b7c0610192066c0a389991e362f3c3e987471c420c9c4ec89550ee20e941d38737122a24745e98be5117a0dbc76085870bd239b4678434b8bda12742f441478ee20e9439b8ec5122a246c48e8be5114e30e445e8b6718e2376c1a587d30e8e38846ef8f151636161c2f384930aea15e41a9814703ba34da6efc5d70eda12dc60d85db035a357478c8b6115c237763bc8a909abb012c7894ced845a1932597c3eb1ca10d2e39b891517ca31c45b3891d117a246c61c8bbb1d8a1db436d877119121bac37287470bae378401d803f1af226c412181e702ce26ba0cdc0c90ee20184168874706962cbc0cd8e210e6e13fc48a8913123a22a45f288a717fa22f46ee8b670a7214ec0f38dde965f26645978735122a24745f288bd16ce381c301cddb0c052cbe4c389931c3a2cba1a5c771074a1db439b8ec5122a246c48e8be5177630e445e8b6718e2376c70b8e2106963c640258f131c2233b21a5c737123a22f46ed8915123604ac227862b1aba333c70a8779069538565f28b670ee20e9c4dc8ae1183638543a28ae69c432a345aac779159d18ae39b891d117a376c4898bfd122a229c5f28771074e1db416884ff115214e46ee85f50c562d5270bc737122a2f946388b67123a22f448d8c391d8a1db43b88c890dd61b946f08d79165e333c4d84de19bb60e941d384e51e2a179c58d858709d537260be80cd01ed35765458779158533a67898de6965f35744d346038eda1bac3b883a5074e180a1b7c771074a0e9c168836f19d23bf41774603965e1ed467487f31c2d03260648c4315e104462a88548819316f4030850b0222032456941118b7a04443a38a308223180c39b891517ca31c45b3891b187217042e285c70b7a16e40308ec502221dbc3a38dc7135627a45468779159e1b9437684e5159633dc6678b53153a012c2308e2108c51f4e4dc8779133504467628737122a2f946388b67123623f42e085c50b8e16f428583a30ed604443a389ab151a3c543bc8b1b159e398c35084eb8e8a2b32088c737123a2f6c053805f014a13ac09d81390b46035445787d3022135e6020803b1bc2267a676cb1b103e3c54161803f04892f3e52d877914d5180e2e085c50b8e16e403082d10c0627045008a3d0efa288456387370e12387448a891314de210458583a3160236c46ec830b0612023406180bf042623cc45483610d161bea301cbcf0b0617042e285c70b7a16e416887471b8e26ac4f48a31142a38742aa873714c614a448a891307462c040698be516162a346ec830b06120bc46d8877900160034061821303ce2be456788a90dbe180a0cdc3a31e36066c3bc8a8b1c3a26ea674c2d11af12f3e2e085c50b8e16f42dc82d109d62f3c6e389ab14622b4c50a8e1d0e6e298c48a891307462c045f28b0b151a37641858dc51b621de4005800d016e030c1098af91cee2b3a5e7c5c10b720b443a38a21158e1cdc70e8555122629bc58583a319d113ae05580a719d9108e0f38de8847b3874545419b9e3629ac70e8ac282cf194c5fc408585a20bbc1ae835b01b6066c5e7406185a2108c11e87710eda0e9c1d28061147a27244c58a31147628b451484f90b0a1de451c8c890dd63c5443d8caf02cd01863b883a5074e1db42758061157225744f089a3156e2ab454487370ef23b1448a891d156a2f9445e86eb18e23c5458d84e50b0e179a030c7711c62018456885990b2a0212275c7710eda13ac55c895d13c2268c55b8aad15121de455a86eb0e6a3c5448a891d17ca22f47038dc90b1638e26e4c9a313c22574597c771074a0e9c3b686eb0f6a1fcc1688e171dfa0dbc17744eb8ee213ac2c285990b2a25944d589e915a21cdc5e98ec089d71dc41d283a70eda0b442758af115a226f44fe8a970ef22bb464486eb1e2a1fe643d816789f2059c45c88b7112a222c45385130aea0f6424a848289d71cdc78f891d117a376a11ec5bd0b8e17144b289ab13d228c45698aad15a239f476287371e4e08f448e83a51e2a22f43da8a8d1c7e1fcc3bc81b9159e13942f744238ada108c27587710eda0e9c1d287f9147a27244a2898b147628b4514877914721bac57c87e71c7e1cdc597836d05a21cdc69b8eb7122a09bc420835e8ff3372478e85990b2a3cac042c0e10ee20e941d3876d05a21cdc7628915123a2e245f288bd16ce0bc46ed81e703ba))) (q (ReplayFast.packedGroup 6 0xf664e289d11c362792129c3a30b7216f42e08dfd05a20dc466f892b10561a84492883f112a17141d283a71e2a33dc3f38df701b6038c0a6835f1c42094c74b878f11160f642894e2185a2337c1b883a701c617141d287b50fe624ac41586a1125e22f47914dfd94d6287470d8ac29bef1a8475a4ddf8b2e3b523f4c37105a221143f489a31767165c0708cdf1243303c177484593c2165c0708f328fd30b4477685bd06e21fa466f892b125a249441588e1107e1a845a582ef1c0e21123f4c2d11dda1dac2e2859b0b2e177c4ae8e31156911ee1d18e65074a0e9c1b882d11dda11ec4958925125e20ac41f885b117a1a845a582ef1c0e1db40ee80e101aa27844d18ab519121bac78a8de71c9e1644763447b85a23bb41b88cdf0eb2166c2cb895d13c2268c55a86b5178e379a09ac06106e21d4c00482d10a1604d43c1847b0b7216f42e385c112422ecc3e387e912562494415883f05de37dc1ae4bb38b7a1fa41688eed0b7a0dc4495882b0d4227644cd8eea924326ec4ab89db151a2a2c2a98e1d0a8e0fc42c185a919be24ac415893316962a3c0ed8663167911ee23d877113760cbc506447b8ee20b447768371074e0e944aa89d9133611ec54685891bfa337a40cc4130a551f76280853888f7276c4ab837105a21d0439f847b05de2d2c49980d303b62a3c29485a916791f465488d7d152511ee3b6899b13b225541d283a7106224c43d8874b152504d600480610ef604d42de847b159e1f442de89e9135625942e285c705a23bb4775876b12423c54495892d105623f46ef8e070d66398a23dc5c10b8e16f41b882d108f6206473287dd0f8e24ac492882b106e20fc177830b06ba02e40878bb3032d20661d18e648ff31d2c56046a1805600b4179447b8b8e16f43bd837105a23bb43fc847b0fba24ac492882b107e0bbc5a58e0706ba0d6c06a81dd029a1fac40c876f0dda1b7c12d447b85a23bb41b883a30d42337c495892d124a20ac47e88e1107e2d941778b4b1c0e03540ee8e950ed60e942e385bd09ca11ec5f8c0a90e311a863b583a305a23bb409585c10b8a16e41b885830b3617842ef8bf11c4238c44c986a1134d38c678a8de71bbe0afc35a882d11fa1c5a710c9d10d422792422c0d503ba11ea1f8cb411a92032c1f847f985a23bb42de89b912ea27e477583a30ff104d60048061108a04d43e84921869a337c6db89210b36162435a896513d2379a3e8ce6506820e8c5d28a14826b1dec710850b0ee226643b68c890dd63a541d283a705a23bb409a87df10561f6470384e50fa2162466f8ccb0bcd1f464f487d0826b24ac09a858919bd38861688eed06e226e44ba89f9159e16245d28cdf074e0e946fec92b124a24bc415885b117a0bbc5a58e0701aa07747634de18e9627d2272c0ab09c92d3e394861293670dc466f8db70eb2166c35c8c68908b00243bd83290e9626ca3fcc32914d51f465a581dd1c0e0dc416882ef074a0e9c7768f1509ca377c727859b1bfa211209ac3a5074e0b447768371117224ac6ed8cdf0eb21eec3e8859b0d6a20bc6348bdb0fb101860048061147a1ddc5144061801204d47108ab91532018456985850b7a1dec5778a0113821fe257fc421086f13dc29c40618ada1dec577897d140227041688de10b8e17142e0806114422d3c53783a316023a343768e071cb62be42728e3f19e239c2030c5c1158e17142e3877b15de25f450089c100c21dbc36d86ed0dbe1b9457c879b15ca21ac7148aa909da10dc4378be510822bfa21bc04b086d38a632e8bf880c30e8c0304e218eee1dd43a38a9515122a342c285bd133627643fcc2d10ee21db464483a7074a38c437587f915f1385e6e28a5a9c2b3a5c45444379ca211841f6843695ff03841688e5b1c0e3cd417848b18aae2bfa09ac13511622a64004813511622b4c2de8de1933201826efcc711c0e2c6a458c8b1001137260da88069b83132c27a4ce98b7a2a32458c7750eee2a3454a85bd116104d600481350e8e1dbc5e78aef19871dec54c4bcf8dbe396209ac13500112d3e2dc85c1169d1f4e5b98adc847b157476b413587461f4c09a85b90b821dac11e877714de28845a7ce1b158d08f6506823d1ac923a654a88b199121d1454947d3874604ac09a85b90b821dac0308a991aca2a2c2d386a18aa62d042a3811d07e3154c6a485251b9203dc1f1858100ea1d2c268848a826b04d43a38a98826b1dec3bb8aef19123962030c3290eee29ba004c061026a0022099c6bf0c3d002651d837105a200240998ab70b2e337c492883f06b61dbc1f88770801327f44de897914760dc4168800915a237042de8ba519be0e9c1d2892b124a24bc415885b117a2d2c1778e0703ba3be477e46038f163c521f8c29f07e104d60308603026a3bd45184135931625144e4856d026a1dc45e885c70e6e1f1c1b88915175a337c3ac859b11d1180e030862b0c0604cc5d28ee9155918ae2cb8eda82673bdc75581328c07018430185bd00122d3c39b896513d23b2a004c50b02661f1c28581330011180e285877102663bd45a7445d8c9e1b24310436f95d217cc56d419b89da32c40b985ec828f13a43508710819315dc24b857a80c303240308af1152e1de45768c890e8a2ba2030c0c91332051c3c08a6f00c20c9c5104061828e28f43be897d1402270406480610e6e) (q (ReplayFast.packedGroup 6 0x1b942f886ad11f623e46908bad168a183c60987570eb21dbc13d83f902f2234c785cb1b1e09234e37286ad05420a5c60288d30e253c260d281209e0b131477ec1a115f13be618582a106193bde28084250a792c5e2fc8b16881f103c1ec4ef5803600740224ef1884a10a43014eef8b96306a776c6fd0c893bae2a584d7176d3ba61f585249dcf10546774ed1815602947684edb8b961db276ac2c31c053b4e27c85769d9b0b0c11f4ecb81c22daa763c1c504de096a0e4c1c903d93af607081368ff31fe455d484390863af2762c02b005230845b28ed912813b0635687109d7b0d6c342876e9d7316442c98de69847249442d857492631cd427b8c22908f211c4984eb78e6a2dbc1224eb597222232755c4f714593aa623483e308313a8657c8e9f9d3a222267dc1e719f52e365c685169d331db464486e515bd221e59488869d2b00ec01f89af03ce090a5f8c0ab17e12ee61d28e588d9f1b3c5dc4e8d9d0e079c4f64e898d8600d401b86249cfb010401e853c9cf71ea40274e77848e39c61218295058539962fc88a89cc7019c4424bcf979e1dba5d9c80f098a118258cca91199e2a2a456c009044e22b43bd8a42940f18c43948538915b089c5d987530012288c3c18a53163216e42de85c1149629244568a45140e1dbc36f8f089cb31bb43b74a0789da170452485c50b8e16e44e6898f12920e8c1d2876b147e1eec70d8a070096395c495892d10e223f472884610e220fac210869b0d5a151c526873d0c3d395e7108e4f18d2394e2cd86b30ead393e2ce83750eb522b62ab85470882293c37288ad0edd37262768cb11c1e17b42ce8dc8963300245d982270ea62c643c14e319172346c7078c689c430dcc5efc6b50eb12c66456877092ff2ffc44a8e5f025a3262456c3a3065228fa130cccb0ead089e5d98753001227344c78949144629543c0877d0e122c6471885b90b8e17142e08a49044e291439989151236244c5d68841177630e4585876f04c228fc16b830b1b8a36c413980fd04162be43dd881d1cc615242a78421115a281c5ef8555148d22b63fe804b1b0e03fc22f81ef07de1e2a130c733123630e45dd8915175a170452485c50b8e16e44e6898f1292098437786f915f21eec456881d1cc625fc5038e1d148e165c3ad875706e60dd4783497f8096361c122862f08be118424d85df0eb61d5c1b9860d0d75098618089cd131e393c025826105320a8c12242618f7633dc40e8b6d1cc6380a113ca55139a263c4a48a231ca624544898b89175a2104585876f044e28fc16b8dc51b62388413982130416281c5278e9f199e291a113c6db139a263c4a48a231cae293c37786f914a2089c52385970eb61d5c1b9837512fe3c1a113c5510a8e152421c843d023a047c4788f03044e0b1c1da8261057138c63b88b198e1229544e6898f1292288c1d383a3074a28fc58c85b90b8a17043b58f150f7633dc52487fd103a2db472989151236244c48e8b89175a2eec46c8bdb1c62281c72c8a450096398c6c38e03048a37dc73285f103de0dcc13e87589ccb012c3188421084e153c70980fd05be04dc05e88889cc70b0c13c83730eb1396651189cd131e252472b8a4f1bee396452385971e0a3a7a72cc5510a8e108431885f10bf2293452886650d7e304272bc9cf0cb211046258c8d0a9e04744784b19874a0e9c52a89cd131e25245118b190e66245448e8bd3175a22f468d8f0f1c1e16245258e571e16375272bc949139a1ccc48e88bd131e2f4c68d8915175a3c3c2c48a4b1c1e1db448d8c39074e35747864b1994462c643b64e538e66295258cca45074628fc52a8b191c9f0c9c5034e49848a090c13a82c296331cd448e88bd122a2eb45e989cd131e252468d8f0f0b36165c5238b190dee379c1b987590d361ae45268e398cca304258cc949139a1cd448e88bd131e2f4c68d8915175a3c3c2cd891317fa246c5dd86db074a1c2452786591c922fac2638e3917f2191452482070a7e04c41218275163139261d283a70f36379c47a83730df638fe35587589c731b6c5f584c717f2191452482070a7e04c41224bdf85ae0c2c6ec84fd016e02fc5ef8c5a9c630e8c1938a3e976700245d98a569c431dc45e585b91d4229226fec2131b8937de2fe820d0c65377e1f284a908312ece0048c0f0ef2294c5d98c890e8a2942607c00914852ece2de874714952cae3d687b295ff13e428947c7884a1f72350c41307b111ee069852c87b31544292429f83b62caa129c297048904d62d3852880c32bfc321400980c2002409a825314721dec5144253974a28c43b786df1dcd073e5d68834826b002403083a3144a0ca4514406180c2002409a8253174a0dc4168847b0ee216e42e385c50b821f1c2cb8cdf12562eb441b876f053e073c4e289e51dde0f6214fc03d007e261c4d383111c36264a0e7c2d1124a20fc1ad829f06ba24ac41586a1011a1ed457c881b0fd6073c27e8e97029a077475c47c788f61dc42e085b9174a2ab476a87c71de1211631086250cd2105a23dc37105a21dc45d9847a8fd3303c66f447b908a0b447768ba512ba268c775425386e20b441d383a504a62a244dd895513b2266c2cb8cdf125624bc44a882b117a31645068e6d1e2a3ad477e85b90b823af2129c3a30ef611ec2dc85c10fd2377c76a83d904a6261c4c98e1b134d) (ReplayFast.packedGroup 6 0x25ea3f6c45712f61fb41a089428fdb253c00a8013002e0a6c22b897b066a23c419f88c30fda1a8c7ac48af83ce2e323f6c2cf01c2079c178882b0f7324ac3c44457853600cc01a845712960dfc17f46078dbe2ce2271c22f0c99115e14d894f002e0054009895f1186115c4b5874909c624222d1c6f30f75138e167893d127200dc00b8015004e004c01a8735122a246c4898bad11fa2c2c7c085a312de188c329864f0c4a256c012869b17be1d5c3ac858306f2138c3758db115f22c6c2cf8f5a8b471cd44898b0b1236236448a8bad059e24f401b8017002a009c009803504260c244e183a9120a189434d86bf0eae1d64012837906ee1b9479a876d0c6e12747854457869a181c3dc88af10921fb40f382cf0e6a245448d8913123a2f845f28bbb161622f417882ed02ea0df4032827704fe091c7a88e470bea3e046f18d8707f6115c0dc85ef0bda16f42d14de390ba1ea402780e107fd1ee60098015002e24240f382cf127a24e40138735122a244c5f288a716160bc41768f810f723d4439485f70bea2c5405c80db016e243c77c8de30f7622fc2de876d098615ea3dcc1750026005400b8909127a009c13f837d109a1edc3578f248c0f079c167834d127a009c39a89151236244c48f8be1175a2f945dd8b0b19c60bc417683791ec22c6c63487b3103e1f944308f810c0e038406a814b0f721ca47a886130d5a0f5c1ff8d871b2e0b0a7c0c3ab0616067c3b84f618d6e391c780c4a10ead181e0f38f610e6a24545d68ce3004e0b3c5f282ed06f224f43ab86b70f661f3c48982f1123a22f458589390c0e039405b8ef91e01181e5f08e3b0c0d3d860f382cf0e6a24545f282ed002e005400987551ea217cc7acc74d12091ee61678939004e22a460285f5162a03fc06a87b892bf3d842c18d3d1eb23d8414d8017002a004c4af858f1eff1d3c45f4bdf86ee2f7a7bec3ab02060c2a271c93d1272009c3b6876f0e2206841d484e309d2201a7b5c737195214f27b0cf59129e3df4167893d1272009c39b8915122624745d68b0b117a1d6c3ab8db71b5e39b41bb869b1ed625ac35b8f609efb00dc00b8015002600d40128cd912d61cd448a8bad1b461d5a7bac69b19a53dae01b80350cce189a7acc29b1e8b004c00a80171c2b1d244844de3806e00cc7ac4cfd81c224f40138caf0a2e05e4250894786fa1e64425429b929e254c14d8f7d128e250c00b80150026242400a8013002e3dac478833d0011251e00b8015002624244a38f75121d251e0098015002e24244838f6b11e20e8c16b8037006a0384583830919fa251c4b586c91c9a189c46286671e8933f600b80150026241c47883a3006e00d40128b851c2a22b44b78cfd12d5251e5c98207127a24e40188017002a009c0098035038607a40f3894705920944339865b0e72256c462891507f617c45f08b8917ca145c28d860f1cb638bc6f14e1581c20e8c16b893d1272009c39b891512262f9458582f113321dbc5e8830b0612070c0cf8db101fe2be474e8e149eeb00dc0198017002a004c4cc85bd1ee93df60098015002e0a6c7bdc77712113dc62cf87568537254c00b801500260a6c47880091ee20cfc4bd429b92a6253c1d182d7127a24e40198017002a009c0098035066a0bfc483836b0e6e24544898bad10822c2c3ad8e4f04e60d6c6d78bd10612166c634829b0f750f1e1e382fe9ef30f542404f77907a0c327bacf59117d3dc66328f709d7f170c75f4f73821614ea7b8c017002a004c3158cdf121e160c69e4f6f8f32212c1bd43cf806600d41e782fe9edb1cd44448912977f084c5df87349ed700cc01a839387260bfa7b4c6dd0bf22e9a6d6c3a71b593d9e24d849d19453d9637585c50ed93d8e1b888329ec32c6c7afcaf91ebb0ea46d8876e9ea724f449c80270ed60a9468d8f530bd13d6e69e890e9eb3169c2964f578dfa3a8a303cb891152181c2894f558e6e241a7a9c193100d3d460f38c909e9f190c7a6c6490e0208ba7a5c87108c53d262fa85f716293a4e0f38e9305e12e361fd8b4705e21ca45c64d419a82391a4b9c97305dd3d1e49587589db33b641784dc1806e00c403884751b8211e27a2c213118509861308cb09e8718d40828e129e830ff41fa8b129ba722244924b1f89ee329c58f8c60990707a464146c797fa222429e853b05aa0b4c1e984c51ba51b1636386c500f13cfe10985fb061a04243c74f3d885e10c457d4f3b872e0e6403c4f39907a1cba2dfc5bf1b753cd66d287109e670a6c0e582589e6307f43104f2d97c223e2795c5f3110e33ea794cd2110563c9e3088f238e560bb278fc49507fd3c76443860e9e3717dc786c2d311152c460f08b1099c70ddc605c6b90eb130162fb82d31151234e35685f10dca1db446986311816235c47d85df0e21234e372876f11a61db42f886ad0082338c2628f0d11f623e469088d717a62eb45a2860f182630143ab875907a612840bc827b1e163c7443384330a663c6a78ec4a103862f4c6c9878b07fe13f478dc733111627f418182e513a20c8c4e64f0b80823c2a786c6e50eda131467180410ede234c0d085f10d5a2fc4388879b10d63c343078b29125a177c3ab4f0d898a0f4c2e0843299c71b943b6842d08421b942dc8f0d17e2279447d8d2117a6338c4f0873313fa3c662a985469e1b1b9435687870082))))) (q (q (q (ReplayFast.packedGroup 6 0x273c7cac0f30a513e4e309872b05e13e4634e868c926f1cb449b4f8f94b2346453f4385870a0e1c03c4f8d854a170474d84f7033a14e42638c549ef717043b68539098e10d272cc2971cb13d663ab875b0d660dd46344f4396922ff450385390a7e1bdc39485010a063d0a503cb4917fa281a7aac339067601527a2c2b7078a02743834f3b8aa6149277ec4b5031201e2715c5051c55372e45385751da61dc42618199017205a415287b519ee2be43f5878f1d3a052c16e88a882db15ec2ba819902da372a77ac65b044619123d5c6b70f55213e1b88377075a213c6344e899c1e179c2f484e102e2201a73cc9d30036006400e890a9c0f333c5b081ad024137f6017802d0c2d368e03388eb0d75366e39a8b310f3d30be1d18b0106121b6c6174d5781da03d40af48e5938e006c00e801911c91b7636e8a5099fb2afc6fe8a7698e711b462347dd87a61f725cdc3eb0a5a034c09d83d908a6277a009c0131e752d2e0098ef48d9f004c36746c580261b1259ec0131cf108ee009823a812f004c04b49958026265204ac0130129011600980448133004c04c40478026011a589c01318e501260098048927f004c49f4b118026355a36ac0130da925de0098b3c80f3004c03c496f975a22a43ab8db707ae166c2cb8d9a92d717243b6496382fe05724adc6db0c99255e1408262927b004c49e494b859e2e6a4a1c4bb1df924f636d86e5127e231249cc2ff0672080a48cc3610396086a478c5c10bcd230e1fe83f516211fa629e84c50a7500c65a28919006100d61088e830c6500ce0f2803183be2c4a013c1e105a60bc200bc0e1119900563f48b4a802700c400980351285004e018801312b6252a009c02711e224ac4ab803312d600c400b801500260ca4192890711861cec48a8be51c0e23043a48ce3121123c60188017002a004c5e9890d06523d523cac5c919111b1e32d8c02804f004c00b8015006625ac01888f112de24f449c8027121a0ca419289071186079c39d89151236244c5f08bad17ca2eec3ca82f505da34dc06e872b0e5a23043088613094631a47bd8f7f11fe3d1464286ad120a25dc37e86591d4619144b182070d8e04bc1214795802e00540098031121a0ca4483803312d60c94461873b12362eec48a8be517c2079c67e893d004e3e3417880dd01aa1e5439486110c26128c1eb8b1b0f66207c43083ff0096361c1218295058633ec3568da312091e5600b8015002600c44868329120e0c9439d891505c63d64454803312d624e401385f70bea1e544268e889eb3005c00a801300620ca4483803312d60c94461873b122a2f945d68be103ce24f449c80271eb218442fb85f51ec22c4a7c6c017002a004c018890d0652241c019896b064a230c39d891517ca2f840f3872b05a218444608f591e8933f6019896b0062005c00a801301c224341948325120e230c0f3873b122a2f845c48be505e20bd4395872d05a2184428a827f0eaa33f2466c3fb119a22ba478c8f112ad254e2168da88ecf012c3b348f18062005c00a801306520c7419289070e6624545f2803312d6005c00a8013120e17c447888c31ea23d644848749115a254a7acc03312d6005c00a801312661a8c7ac88c09f17047c18d48af83ce22bc3958b469f131bbc3b74f8589be0aec3934f7f87de17d43094f7b9272009c16a82d316293a26456837c9b471d14484497b89be11ca3b3c42708bd0f3e3968c6080e313fc2dd853a80df165c6514037832606543b84035864e255a019c0150026005c019897b00e200dc01a8da31ef619ac45688c100de1892038c323006100ce01b8035079e25bc31286230c9e3dfc019806f12a601c43b382ff115901c600b8015002601c24adc31d12ad01c6484895b006e00d4312869b106501be03780710e9a1d2436b495b879e25bc01a80370c46194c4ad8017002a004c327862500660dac17f88f11f0a2414744890906e23e1e3a688c09f0b005400980170d3600947c1c73b123623f464b43cf92ae0f3c4bb8da3806e00d431287230c450f3e7bf83cf0e6a246c47e8037006a1b944568f851f06368c79a4f85802e00540098f7f118600dc01a82bd1b461c4a7c1c031060224f449c876f101e1db40d088549eff00c400a801700260c944864f7b806e00d43114f5b8c9e188a7a9c2db09fa22a2792c5ef097613ba761c3ed16253a4e0838e5e9bc7163c3ad4dc189f2163c28a40318062255a6a7c59719bd353626286309a7b2db410d4b8d83c63b0a4afc5cf085214e24a7c6df0edd1fb62fa878e8e4b0fd43c744578b76329a018c017002a004c22b897b00623dea14dc0e11d2500c600a8013002e115c4bd894f0062243c69e80150026005c19a88f11a9e1584472855312c617042ae895b059e160c19f88c3053622e44958e0f1cda1d6c5e5823706ee3d4a14dc04b0b82041c49e8939004e1f7c41b887117fe04dc7be830d1df23a0429d8ef7017a082c57d4031802a004c00b80350536115c4bd833511e2257c472894f0fda25ac01b80310b2e2e344888de31a9a23fc33485570c4e11e43928dc09bc70a6c00b8015002616f47bf4d4d8b2e00540098017066a23c4167893d1272009c6a68b0b1b5e1db46d88de3116e2eb43d88f589bc732c43bd89769a9b165c01b8035124a22d43ab8cb10d3635344bb4b8d8b822c7a4afc4570682) (q (ReplayFast.packedGroup 6 0x2bc05680a30122023c49d80930182034c05b8141138e041402585c1178e14dc5b68c7b0f1e3c0c10480dd01c21eec70189e3057e218c2978c6907d613a472845378b8214da060c73b122617040308471038e27cc0bb865513961cec48a8be5097a193c4fd860513020244047893b0126322429b8c7b1e061e443c788250a0603044444209857a0824122479185a63cda29bc44d13be071c4f9806102ee193c4fd8bc7097a19544e584711302028c39d891b177614dc082804b19ee1bb415e87730542091229bc9d31a26271a25ec1c713e601840bb864f13f619544e5847101fa11344ef8981015e02b4051893b020e042c08489c70e76050448a891301a62f945fe84bd0b821f1c5e38afb0a4f0ea43768772897b0244047809305b2276c1998f371e0505de23880fd015e02b4048808f012627bc399891517ca224c3968177020e271c4ed814106660cf406987911e0505de23888930a6e1404281872d0e52071c4f9806113de1ccc62b85c1089a24545f089df1712246c61c817713c61dc43b682a5033a2f94048808f0126274c6408f03186212f4375845913f60fac32d85271396034c6884c319302028c49d8af90f16078430983eb004e034c2934893838e27cc4f7873312261704226891513be11c45fe87710eda0a9436d819d17ca26040518091011e24ec049895f0a722be467b8421084a16c44e98c810c9a3c0c1128c0513961e3c0f380b705aa0bc22d8c981127604241828e9e82ef03f405780ad09ee0fec28b8c5d01a6273c0a08893138d018622689df038e27cc238873712262ff448d8c39177624545c48531012601844f78c570b8205dc4f1876d0db6190c22483e30a4905de07e8981015e02b4051893b09ee0fec29c85130a2e108421280d302ee3b8c0a089c7020e04bc4e98463093a19241038225139600cc1214061889a071c4f9873712262ff42d885c10eda1b6c0308ecf0a62024c224864280c301844f145b18b62280c22689df0e6e24545d680b30162160c3ab869b0b821db436d872710c627ea2d8c5b10d861b2468f45b1889a071c4f9847101fa1cdc48d8bbb122a2f945c48091011e024c30f862107d6076c6188f0318ba278c2d880d305e20b44673c74913ad317605780ad09ee145c06980e11a1d30c631081db0c3e0fac07e89df015e02b40368f3103ee272c61889e3082e13dc28b83e301a605044e3804b0486081c3244c31881a22cc07685b18a5204d42d84b5f87d630c43ab4b098d361c9a238c471038e27cc2e08b090a7e21a621088030ed911c623885c1161214ea431c5830b8232f2238c5c1038e27cc238808f0122024c27f89eb0c9e27ec644886888e311340e389f30122023c04985c10e661db44898bfd0a7e14ec0388e5f0e52140c4f589e308e2272c32d8d2488e31ccc62b85c10ee224545f0852513be27bc4c080a312760fac30981df1de23472226c1c713e6260405980ad1276113c22689ef0b82218c33086590e66272c4fd891512262f845fe8b5f0a7e14ec3b684210e52140c28086eb08e210d41f588670c26077c3c54b5f838e1134431873312262ff448a8be517122f8407e89f30cb227ec33089cb0b8227bc4c080b3015e02b40518091011e24ec0498c5d138e05040698ce713a6042c0848b5f07d61f7423884210a7213dc3b689e30dda1bac0798af91e06009c3c54b5f81a60244047809316be145c4f180f319ea3c0a673c0ad015e05040698661139602cc048808f0126339c19084711e060fac67ac1e71f25317607e89f30b8227bc05980ad020e041408089d319ce31742384ce78c7e306418d4c5d8cb227ec64489f707d61db44c080a312761bb43758af91d3a183c356874514052d7e4c080a312761ca4280876d0c261bb437581df15f5218e0e3844d0b8227bc4f98981016602c405680a3127601b423b847908420f8c1f5841d0e6e24544898be117ca2ff429c853f0e521cb4281850101fa1db43b886db073e0a940ce8863138e36ec4e9831b044a272c30786130d36077c393878b13f61bac57c4863815e02b4048808f0126050406980f31e060bc40f38863139511360e389f3016602b43298b5f08ee278c2108b0909ee170429c41c7816602b42e087331236244c46c8bfd038e1efc4ef844d13c613dc29c842108ee19945f989fa8f7f2ff44c080b30162028c49d842d18ba14fc50387290a06140436d86e50dde1bdc3b8863513f627dc0ce86bf1c2633d439341c793de071c2c187bf1f32280a226c6290a621134332841313f6339c3728a06838f17044f7873312262ff448d88d9122a2e245f08731038e271c7ce85f11dd2184c7cb85f10c5214c40f081e713963e8421689df089a19cc19e87849f432ff44c080a3127614e429f8635140e140c28082a30dee2f2c3c7819d19ed071e4f7873312262ff448a8b891f3a3ba4399891d117a24545f08bd30be226040518091011e24ec049860f0c2609f40e389eb0e8e280c11b88d31a361adc7568bcb0df2019c58d888515f2067401b8d5f1f3f13bc2f641c78e66244c5fe89150be22604051893b09fe2f140388d03115214e415281050202071c79e4f9d8122023c04989e309ee14e467383eb0a26165c2c28a031f371d1c4f54f998b822604051893b0e66245448e8bd3175a22f468d8757046e3ab45e586b90d6e1be475f88069f2f) (ReplayFast.packedGroup 6 0x3c0c04589cb03ce02cc4ff8801122a2eb45f08981014624ec3e18a031b6e338c7b08c050f661fb439582d51ea21e3c3568f7f13f634ec4ef47ed9276028c0498091011e04fc78185b1138e200448a8bad0f86280c6718db717c2022c4e58f610f6630140f38be513020bc445480d50fd91f0e0498091011e04fc781808b0012339a19bc0930122023c09f8f03011600244eb83370dc71d245014337866e200448a8be101260244047813f1e06022c4e58cc103ce2dcc25185f10b62271c48e88bd123623645d68981014624ec6db8ce311a630144548c6900ce0b5458a888507a63dfc31886f71c4e13bc0da85c70bd90cde400891517c2024c048808f027e3c0c04589cb1982079c5b984a312362eec46c85b1138e17c401a800917ca247c4ed872d07ae0bb4178827f01ba03543e182610d46280a045c8011236236448a8bad01260244047813f1e06276c4c080a31276022c6d683370dc6246450189b318161eea48cc9190eda1b9464549198122023c04987ef8b7a3e6a371c9db1002244c04583370b62271c48a8be501260244047813f1e0631c46d682d104722c2c420898101461b8c4e983a313322c041858dc50b7a36c457c8cf70fce2db40cb8918866f17144cc8d128117024c048808f027e3c0c2d889c71002247445e891317fa2c2c48d8c39122a2eb4051893b13ae1d245018db719c61fbc044808b0b8a2f445f58e6d18361db42cd89f30db6131c37587b713f6215c32d83ad1b76279c5fc864513be081c7898131066d1fbe0498091011e04fc78185b1138e200448a8bad0e92280c6718db712262c2c4ed80a312762bdc35b8b1b0fde344e19289d298171be43b782a11f5d1fbe4c080a30fdd2bde6db8981014624ec3ab859b064a2c6c4e987ef859e3df47af47cb83d209dc17645b193b6024c048808f027e3c0c3e585b115ee278c0958801123a22f44898b0b122a2f945f08981014624ec68989d31b5e0cf44e581e705e2038c06d8e3b11523a743ea87ef021e06e477c8beb15f12bde167832713a516c64f1880112262ff40498091011e04fc78185c109ee397c5e5876d16d216c4182819d054a0b447d145b189ee1704400891317fa24545c480930122023c09f8f031302028c5e5876d115217c42f985b11f191f2e57b855513ce170405989ff1002244c5fe855f13be1f1c285812b123a22f4585891517ca024c048808f027e3c0c4ed8981014624ec19e83271396274c0f382cf12960bc40ba8ee301ca1f2c3e68b1504160c241d483ab1db92bde400891517ca024c048808f027e3c0c4ed8c57064e274c167833d1396079c76f82f0827f02cc4ff813f172d1b861b98c0a827f023c04880930dc2280c694858913d61d2c3708a0313ee1a8c2f98af713c634a42c18be1016627fc648860f027e3ba26d3c3eb0c1d34a65d689db0dc2280c3ab86b70d722004489891d161622f4736831d13a634a47d689d69a5336bc4c080a31276393c58082d718d236c43dd4af7816627fc3708a0315ee1cdc48a8bad1f5934363a789ea95ef1b84501859713ae26040518091011e24ec0498801122a24745d688bd1a5e393c4fb8f0f119316f4694480181662bda370c9db0ef20c744fd89d30e921d144eb8e4113ed09863a287790dc227da059c0b31b4e278c62b89db0c0a01a40368261119214a44008cb9868203da494c0091cc51b667198e4684c3369c4f1855313ce170449480b313be276c048808f01261ddc3bd8a0313f6343413085891a521b62494cfb713e5232601089288183008407b40b393b602cc46489f28167369c4f1855d13b602cc0568091011e024c65c865d13ce0cd4194833f068211e423b87770b823c0c4e989cb138e0fac2108a031a1a36ec0608e469b4f26040518fb713e631dc5018d0d0b2e1d5c495892f1a42225445e8da713be32e44f385c1179608dc64c85e91cda3afc152897f1b99369e1fd8da70a253ede4ed88c991923ed63bb8a029193276c46988c89143170427b859711413ece1fe8c289f63129424f85ee9f5f17c43194d0d8d5a27ec32b8d0c9f5b024404780930e9a1d3c4fb89eb1f57162469746b18d6231a27d4c5c1164e32b46dd40b1816602c434d86a30e4e193c4f74fa78b26164458d4fa58096328266ac42d19a93e8e4c080a310a93e863b88f9d833a14ea7ccc4f718513e5e2d0875a9e6f167c1fb8512849f187c312824f0cf93cb637688dc9de31ad43ac82770e253abe2648eae96d32ff45b44e9f83ee0bfa737cc0d1b81398e3a689d69a531d2c4f544bb897613243884d258dda2be22d8c4f717fa14e429d8981014624ec2f883df0eda1dc437686eb033a2be474e85b1020239ba579c65515e5344634e8c909a1f06d42f44cf585be22a2631c24d063531766b98d3e98631a8c3084bc78d6e1d5a3e1c93b01461ecc4c087c3041a1e3a414cbe5175a0de441482f48f872604051893b0f6631a43c7881505a609743e14af78e6627fa449c7330b2e318a447c5750d061db2412ce6309dd14de44084ee8a5f1ab457b44e98b2e1a7c69444bd8b1e1d5a238cd550b2e23e45d68cea889b13b41fd87111e5a183a104c597038f0fec57b417781a604ea060cbe1113d018622689df0e76247444780610b821f1a030c06108e203f40e389f302ee19544e5873b123630e45dd84bd0c9e27ec22689df1302))) (q (ReplayFast.packedGroup 6 0x22034c093012201a44f989fb0dca023c3a58d0313d502b645e856480d302b4036844f0162105c04589ef0146024403580930ca21884034801f0e9a02cc131874b0db6122434c4069811627bc3288c5700d222cc0fb819b19723522059c0ad00da113c05884170146315c04780930e96176c64d823713cd02c604589ef015a10344f180a307d6024404780930ef61ddc4fd8a0309da00242cb869f13ee1d2c4f584f91bfe1592051c0b313f61de405989fb13fe26040518091011e24ec0498a0300121ccc48a8bad0f7e27dc35486ab01621dbc3b685c50b7a27ac3a789d70fdf393c6f340b180121b6c37780b113e51efe4ff808b13de02cc4fd8c1713e61ccc48e88bd122a2eb4004898101460244047893b01261efc3b686f90e9627ac2c4875b0bd209fc01b8e888f7f02440478093119115962de85890bcd02ce05989fe853f035417840ad815a022c4f7861f0d3602bc1a389fb13ee0a7c7c189fe853f01ac036808b13de02b430f80af0ac9066e049802303a6112432440ad811627bc05689e7053e27fc331866b0ca227ec4e5819b13e515961a38c770dad066e21684ed1302028c49d85c10dca281c45a88f710da066c2f687190e22118422c82bd057e128c0258b1b1dba064c3b9429f815a279c227808b13de024404780930e620a7c32a864f13f61efc4fb80610aca15a4431891912523c0a3dfcaf513cd0d1e04589ef0d361b0c3f7429f93e602b44f3808b13de1ccc48d891311b217043df40ad815a27ec04589ef0cc6193c4f9866713960a7c4e78c6b011627bc057862503b627fc4e3804b16b6084c63d429f815a27ec057808b13de198c3278667053e274c171834713fe1ce448e8bdb1396113c04589ef00d6024c31282010046074c20d8811022e0c6c2a7891f873e2f5a408c9e3089e271c2b580e10096331a1a3cc57011627bc03580690c4a149429682010aaa0cde00f80f6853f022c4f789fb0cc627fc39c891517ca02bc62b82cf066e278c312829f0a590cde04589ef13f6198c4ff864f13e61ce44898b0b0cce272c10982cf061a0c240ce8915175a276c3bc8a030b2e27fc501800906020b8c4c080a312760ea46db875b04fe3c1c0958346815f022c4f7869b0d921fba056cc57011627bc05989ff0cd6194479d89cb015a22e447d80af123e276c4f98213012602440478f03059e0cdc34d80091f690cde0498091011e3c0c4f1808b13de18940ed80fb0682271a07dc04b175632d2057c9f3139603ec62b8f3b13c6022c4f784ed1302028c49d82130676271c02589db0eee280c00486b30d6a165c34d8cb10bde18940ca81b703b62c6c121881110ea11842158af90dd237aa056c0b313fe022c4f7866b0ca2315c79d80ad101a02bc07dc32313a502be04589ef0ca227cc33589cb04260cec4e3804b0486276c0ed87770c4a280c34d8008815b20dc4f989cb089e02bc0568091011e01a40498f03123e0b3c1098337061a271c07e855b028203ec2a580210835247e68b89d281672f5405947ef8012280a059c0b309da024404780930fde280c34f86b30d6a27dc3a589eb0b7a3d9445c8981014624ec68d85ed0eda2c6c01b8d248fdf1d14048808f012627dc3f78c88816723ec27680090e22280c3a286df13ed00264ed800918da0cd44ff4009801202cc4f185971a4d002600489d7012602440478f030166278c48f80e11b82343248fcc6d13fe247c4e3400998da27fc0498091011e3c0c05989e30b2e0dc4168875f125620ac17780e1138e0d0c0044c6d8166224c4f1497386e225ca059c0b318da327e64f89fe98db0244047809318da3c0c39b8915175a36244f58ce71a3934162e28c1a98db31b40594ce786e21d6264dcd4901962d0257bc27b04ee08fa059caf713fe02cc4f989cb0e66028c048808f1276024c48a891b175a23643ac87570b3616742c489eb0e9e1d2c4eb89f713860dcc2fc86ef042218c43b68f0b0edd02ce57b80b313fe326c4eb8c81044d326e048808f01261d3c4f58b9b8b12334a059caf713fe1cd448a8bad0ea61d5c3ac877d011e0244049858913d616742cd89ff1396274c39a89131b5e2ff448d8bbb122a2eb404589ef1302028c49d864f182e27dc67386db0dea1bcc64d8af9138e2c6c5cd827b04ee277c11f8ea30166081c4f38d911795339e4e98b011a39326e3a98981014624ec37a87b1139e0ccc3c04b9b8b3a166c39a8daf123a2f6c48d8c3917762604051893b00962e6c37a86f315f22c6c13d82771b0d2e6e2c182370eda279c2ef85e108c22e6c2314c8b840e2e72597c637059e3ddc46d433784260b3c276804b101a20dc438824504860c347288461057a07741e9842b066d2bde4ed83351396326c4fd88ad13ae2bdc36f8d0895ef022c4f78d0513be13b448f89c718ae1c4411b88fb13ce26ce4388b2f1e75247e1a089da841317c4104491981e614b2400cbe117ca3c9a218c4310b7d1fb6167830c8f870fec2cb852e8b63040c09c43379302028c49d810301fe2bea130c5f70386184209fc5f31a2102ce07e810716c2279a045c80112362eec48a8be501260244047813f1e0602cc4ff89db014624ec2d889c70116272c0f383370e521cb47a88b7d05da0bc465a827f09460f5c06e80670f6e0984432882314060ffc356804b1ce2361a19bc33713e6024c048808f027e) (q (ReplayFast.packedGroup 6 0xb3c468477395c22b9c37787729f0717045634f779ece234c7b4c5c115793d9e2e08abe9ebf17045614f59958e2d8c5724f5595c235f45734f3d95c210b45524d459a8a2b5c2fc8ad49e4f2bac6be8ae489d313a478fcaef158e3c7657a8aea89d32f2c2744f138b822b12784c5f31ea13c1e2f98b7c9e0b2bbc6448aea9dfb2af4561879f158113a65558ac309d22b0277aca5d14d629a46aa8a669dd30b3c7b44ee7895a105a76fc5a91a913b7634e85f31e393b6e6b98fae9daf06d42f4819f02711bc610886f10c653ae63568c90880b101423984a707d13a460708a3e9d1f15547ca4c8181e63202738c6550c89168e22085a29cc7194c61f45d9944217645774e3b88be012c5104e35803208b460b484786e2339c423835c9c671c743104e1f8b0a3182709c3711b4137fe295898901ed37ce1128b569bd711140244dd78caa19226e6c64d0dfe1c0400d4d91823e0edc18d4d85888e0edc1da801b1a5534ee3ff87b29a57111422380190091244600e801900362442694c22d167a153a693cbad1b112f76025873b17ba04da692c04b16b5168e330864687231bd42d1438f87220e3c03c4d1f89f2161462d4d1d9a923cec0c284b300f12e1e5c389329a2f07c43114d158c8a37cc3244d138d361e1a2b8c915175a0dc4168857119bd34365808a61064a0c74517891914910e3648a8bad17720e346868d118dd63b6a686c3a71c423ae43dd8f58871b2ee448a8bad1c421dc45e885cd0f762be47d38f58843f08ac10f867c87030e0c1c08078811f194c047438b871a0e2c03c4c558ede2f4462a400980123bf2684c0091ea9004e00480128d9f002436746c580121b1259ec0091679006e004801a8033002400c401d80120072588c00916211b5600486d4989700246254b4380122d0a4bbc00912ed0156004805480af002402b4b3580122cd203cc00900f133c613f8f6e998f13dc7b64b0f84262c3a65cc1e9168a09fc1764c9f8cb21bfc21f8646990700242d485a500f132062aa852a986317cc61847f7801200743fb4c7d89ae136c6474c7b80122c4436b4b4996922c2c63f8c798e560c321c2c00907092c86004801d164131de34f8ceb1ada1c42636c54917cf032c09048d1842617c40f38613118e23445a48b0b0f4a20c47d7863506120c3401a823f05da0bc4263819d04ee05d43dd8be698d70ad41174c579172170411b85971b5e3ab437c85e71a361d6c3ab8af91ece09fc58d4c3f8012104c76b861f0c46262425a828b00f130be26883e709112d5e3308b56982f047418d4bfb83e236124e7c1a5139d2fbe3278644977f194c3224bab8dde29425ccc11b01292d2e1d182d70621280e29789ff8e5234aa4fdc8ad148127de4698a5293e708b432249ef885a279e3778bfa93c7216c3b8876d0aea0a942618c54934317cc4d049df94820b5c51f49db9ba61d5a4ebca7b03ce289a4e9ca810d5a29ea4e7c0cf02b9272e3ab8a950d5a2a3a4e3c00900322d2a4d2c5f10c1d1b7652986dd149d2606004801b003a00644844957856a01ae004806a92870b5c617493b89ee375a48cc2e3123120463288810925319fc4d247058d4e320a381c00902fa01e22d9c703013e1c122d7c5af00ea16ca427c379109d246611c88ac838f17c40e34033805a00ca461c02d118523de0208f3c91930b8c45648c5805a38d2459c03f1c25218e0538cf09023059c74847bf92da387a371c5f31f21159e3658ee6897f0f6c25f43cf8bf22e621a3c7011de9098e055894284770104782422787aa3c7a0cdc2ad1d1d02ce0ea89568163033c78440938012006c00c801d11890246004801b00320074486408f987e022e0048019003a006c49f406d80122fba035c01b047501a62cb8c6680c32ae474d8ac6801301a44ed800913fe01843bd89fb0eee22b450180b113ad01a664f800980d2277c04589ef0166272c336800913c601b403582268013276c05989cb0012280c0498091011e066c2c28f9a8337022c4f7806913be19b40498091011e01847818737122a2e240cd81db0c460cf41f58d15138d066e1a382628013022c4f7806913be19b40498091011e018478180090b2e1a6c399891517122f9419289d3059e066c131c33d138d066e0498091011e0184781808b13de038465a851b03b60fac31340b38166066c1318a02868f2f945c480930122023c0308f03079e32d2131c0090d36089c4f185970126024404780611e06022c4f786210c3e076c1f5801513ae1cdc48a8b890a2613e4686422780d2277c0458c1113dd066e11c874913ae018439882268167018411c873100d2277c04589ef0cca27ec11389d70dc602c60588d08815f104c296406b93ce02bc1a38d1e80c3276c19a89db00c2022c4f7806913be194c332866d139627fc0478091012627cc4fd86e51a0627ac0358bbf18f101ae63e89f280c327fc4ed806913be022c4f7806b13ce01840cd84130165066e03589e70b82022c4f7861f015e0d1c4fd8c8913ed02ce199856680db315c03489df01161a844f7406b811627bc035862103ee3cc44e580911902274c11787391236244c46c8b0b00da27cc10989c313ee1d344eb80a387463712036c06916ae277a035c06b00da02bc1a387610dad01a64ed806b00da028c03480af068e1ddc36b406981461dec05189fb00d227dc7da80b18d3e) (ReplayFast.packedGroup 6 0x1e27e3c31d073e3f1c7d3900d0e6624545e9876f175a1b747de8adf0dca2b9a7e3c31d073e19547e1c8ad14fe253c5404fad98fa04f41e0861b073e199c3278fc317ae3eb2662c38f19893eb633b83c5013e314c1cf8fef0b0214840a183c71f590a3e1e4828e9f8731f43278fc688d32a8c51b8adf158211a450d4fbd9f1229f416883711086339a48fc68506b504f61e08c7d027a198c328866b0cd20cd47fb484795d629bc5728d19147913a63ad85971566368455a413d908e0f0463e839f17ae04f2243cab715d2247c578413d8cee0f1404f8c530c360e7c2c0814309a60f1c2438fc309d23efc3368bb70a9e151c09e80b09f5b3e9c39a89151236210446c876f1756352c7c78c1f1f593e3e53e8f8f144d211e1e08329073e2f5c1e08c7d073e0c748018487108e403c2c0814309d313a43368fa720163ef2274c39f07d613a2807c39f07d6404433684e8908f3f0c243c64f0ca61954808858102863f2c423876f0e6624544208ea7090e29fc36f8a80a0070f0410f831d076a0e7c8018fc71f92403c0a18581202312a41f28416a01f402c806cae5170a2bba805d00b0e66211e5418ae915da2954168869f108d402e48a876f10821b74243900994fa1b945405007822e0474022856b07c6151a7e3cc7d07820c747e35005939e1602801c677073e34ac61bc54f063230da800ca831fff232452a4cfd94c233f45174ffd871e0bfa7fdcaef17e62b9248fcaa715c611c457643c1923e0f027f1c0e901a111a62168492878319dc1e0809f18a616043a384d31fc611a24a0c7d912813fe653f869f150119de04e8c530ced11a663e821f073e0f0404f82b70566314c2c084d31ff2008406784691fd619347fa44698c36153c234841708360e6c32a82ff1fb53fe61e082b3056e025c1f1864d073e3fd27fbcfcb1fee232453a8a7f14e629f42388a809fef294c5278a4514a211c45234b6796ce25427faca931f122a4263ec74f0e8e31f27f9c9d714811d0e3a18fee9fe329fc53b8af515013fbe7f7858097572eac52749ef95b62ba45788aa7158a2b8c35189ee9fdf134c2944c7d879631f27f6c5d3003a006458944438a92151c4e3811d088601227f5c4691fc93fa6540897314a53f9e5498fbb8dde2a4263ecc7d0782247c7dd4c7d813a31f27ddc09f18a63eec2c04fe587c6112220ec91b08393eee1e58fba9e1322b453f8a7b150a2a0c5138a410d463c227ddcfbb0136134c7f1cfdf0a513f8657586ef15c93f7e39e87809f771d3c7dd4205840a0a3a271c65f09c53f3600c8024962f084c58b4fbb9f9a3eec0d383cb07813eee4938fba89a703342694fdd9e3e3d7c4698f668f1b2b74575878d15dd3f3639f8fcc9fb722b4538496780b2107c010896688d711ac256841e9f9b3f341e583bc9f9b0ed43a38780873701d403b839a87e311a41f18058843f1d3c10f8c7d00360abc03683f10c3607627decaa915d62b945638c5d15dd31f60d781a71f9a16021f8c74b01360fc410f801f18a63ef4236891f18fa16027dec21f18a6026c011801f1f7a10627ebc9911fae2b727ecca7b15b229947208ad687e31d3c1f84fd795d61a745774fd597a610763998a9687e3087c20e861b07e23f363a58c528ee71dc43b78f5f0dca3d9a20ec21f1f9a11a401183eb083a249c33b807507e2007c0ae85810e9616e400d82b7073e35ec7ea866f1d321dca7eac01b1af6076c7cd4fd395ae35f456a4fcd8046016420b861b09520fc61f88677835e069c2c043f1803601b415781d8843f1d3c10f83f108da11a4209874b013a027c1e283c1073e19da63ec4d30a5119de04e801f0a52134c63e831d0e8e0c9433b866f1f733f2c647c8ad14f629f44698a808cef19dc3398fbe98fb323c63e84d50b01134e0be815c87e302743a7809f078a0f0410f839f09a6186c18e8fb907e2174c3a58fcd1fa3198c7e84fcd9f863f321f8c74b013a027c1e28fb907820fc47e38fcd1fa319ac4568a7714fa2d8c5404fcf949e29245b18a529f9722b454243f1813a027c1e28fb9078238747e58fcd07e23c627e6c3250cf93f2e04e809f078a3ee47e3c39f1f87199c7dfc8ad14fa3e2453f4fb9813e027400f874b0456076463e826700e605742c084d109aa323a269c09d0e9e008c00f839f083201d4254815d1f71121656e848515dd121e1688c1e890b1e7c575421f8e9e027c04e8023073e0fac7df821f090a134424384d3082e11b43368665078a0f0418e85471f9d087e7df874f013e02741e28fc7043e198c48f8fca843f1d3c7df809d013e0f141e0861b073e0fac7e18fcd0ba61d2c10f866d063a3f3e3a384e989d222b47e2ca7709ee29d210fc023082e087c7e24fcd9f8e3f2e04e8023003e1d2c2c085b302ba01d420b846908d613727e4c46d08d2151a7e3c61b013e008c3a586530456105c7e2c1d900ee099a7e1c74f1f7e008c3328417013a007c7de4fc18b2e2aba7dfc74f013a249c00f8023083a3ef603a815d1f770e7c7dccbd70b013ede56b8abd15aa2a7c21683ce9f6b184c4948a5103ce28da7d7c6a31ea13eb65758f8915c93e9e5748f8915c53e8e7c8876e9f3735143b78f9116fa3b867708ae89f232b5c3778ad49f1b2ba46be8ae29eb33d645774f3d9d32279e4c88ae115ce2b645618f3d13cd234656e89c114022b9451e8a6f14ae)))) (q (q (ReplayFast.packedGroup 6 0x24543b88be1049a112e54283a314dd093680583a31341048e02c8123049a15a41908f08849b174c2ea85411c6a0c6c6b18046824715f4294824d1e123e5407681231ac62652126c5d30baa38d4589822b1ac615146e6421f8f020fac12684b10bba112c2918ea908323e8c2a386591a8a3c247fe81db063a3e9c5be8f69043d09363c0813d07d6137412686590ce63f246a28fa70e66245448d891317c223645858f8f108e402c16b83a3133237d4454853519f9093626e8c5707d6377c20c858100ea12444e78be30cb63e9c1268733122a246c489891d17c22eb44208c3911b22c2c5ed8ed11fde402c71d85551f6e24a453f8c2d158138ee0a18e3a9fdf2a145728aeb14de3fae3778b009c7712444a0900e849b3e9c6a2858100ea273c03b85291fde1524066809b012a1ccc133891b11b23edc5be81db049a07625f1cddf0b02050c1f58feb1e120ccc2b4854f084238ec56d8ae9154e28ec5788a1f0d46012c5f1899c9c771ccc48a891b122624745f08bad108230e45858bdb1da2153c2aa84211282403c5548e3b1479403e805900f1343268453d500ba0162992807c2d70746359c5808df51f0209cc5e883751b6200f44034feb8cf6377c1f58fef0a9202747f5900da01a2a0c5628c2d14d94036399891512262f84585900f201a2a144a18a6ea01f29ec4a18a64a01b402c4a189a1934229fa805ca691b72267226ec4dd0ce62f5a62bc3eb00b219643398fc91e120c747d38733122a246c5e98be117122eb446c884718ae00b44b48f0712e1315e805892913da26bc5328ad5155e315c55e500b93ea26d45348ac11566315c56f50098dde3592801c929153113766ef84190b0201d425689cf0636093433d8d630c7e18f4116804709ba056c00c4ff99a8a183c6dc8fc312521d546b38a7e9f4f2a0c53683a31f4d3f1e0f38a569f332b6c5578abd1f823e627e1ca8f1a5e2a4a09ec74f02793eb67d686e50dbe2b7a7d6cae10dde2b9a7a2cf191e8a152a77eca930d3e2a523c6cadb15d217cc3c6477f9fae11ac77e860f0efd3e8e333867308313e6e2e08ac09e8b174c4e34d3f8dea1efa639cae9154e2b8c5768ac515e233ac66b8d3e986f3e64545490794d21a7c535413d8e9604f22eec51d18e50f3611b8a76840b2a0c66f8a54827b04f42be8204878b11b47fc8756862b2ae427b8ac6840b081430d813d062a008401183e3081210343a383cd078a19443358ff7030e241c19183bc878b1d1c30d84b10b060e7c1f58d6d078a19f42ee854f1c2606ac1de833d024117767d38c6507e21774236ccdf14a633ac52843c58b060fac32a846d0a9e06ac61b8f45078a01b43264c3787d6160c236839f186d384e803854e9adb061c2db4cc585fe0c8407c43cd862a04f43a38205081a186c258839f0cce193c1e64c93947e2eac5804907878e211619980f88bbb2ae47cc8ac6879b16dc7df8187830e062417f4315840a186c09e85830bba104c291851d0b4e331418a8651079a0ef41e283c70836151c7e843cd88260f343358651115a29fc5428a7d150229cc4228cea879b0c743c143158b4e14742098583073e0c5433e83cd078a106c2a38772878b02741e243cd863e0f3463e43158a46186c1cf8655062a0ef41e38fc2862b1954291861b073e3f0c18e8c830afe0bfc189831501a20a0c0ec8c93120d331609e85dd0a46081430d839f0cce193c3318fbf198a0f1c1de4cc5873e3efc18e85a70f01324e2d388cf8b060bfc1b588ce98fb2ba45788aa715c62bb470988459ada355236eca77020e282a2eec2050c3604f42588c47108a19941e5878488db4004221c8ad07e329d47e28c28879b403439989150ede2eb436e8cdf201108163a58204834f069c068809487930dc4521428f8a8e11b4258841f0a3a151a102c13d0afa04f41f885a70b060e7c1f58c7d040a19bc33a865d0bba09ae19a8782840b31f4147813d09623aa41f8851d0a8e169c6418583073e0fac20c802319261e0c221826b0cbe08147a284e2840b0c741e683c90409324e33886570ef60e7c1de83230bbb22b453f8a7b150a1a8c2ee4c7d87e204f42d383cb0f012f5e18e8f0885531a8c649428f827a12c475483f10b4e320c1f582b705660abc154864d0e7e0e7c3c08f9b03b60a3a1e2c09f0789249e5bd899c87831e345cb8fd70781233e3998915175a1d6c54c478d95b62bc42978aec87e31d1c1f8477f955e3e6456d446b919e2ca45c8891b0e662adc6518ac487e30e7c5eb83f088873c7c7eb85dc87e30fac09e84b1124e0fc4235844b083e11b42c1854708861dfc337865d0f1a3c7a3bfc5470b0619dc011839f18fa3f5c2ee86610ede1b6c26e864d003a08bc1db877e98fb19641cf85dd07960e7c3b78a930d463e423c6cfd7073e17766a285dc8cef2ae45638f9915e117763ab892b1a42183c7d14443856e0fc4159864d073e0f2c7fa43c197c22eb43ab878c827b1d2c09e4385870a0bfa10fcb7d14f62664532413d8e9e1d1c1e0867718fa186c10f813d081a104c20a8fad0ca2110c1e2809f012e106c6628fc70bba3fb66a485530196152a7e3c6511e323f42221c651076a0c747e885531fda110a7d6c39f17ae3eb2709ca8315d22bc45768e1314a93eb663e861b078204f420a821f081a19dc7d68fc7078a025c04f8c5305520abc2c08157051e) (q (ReplayFast.packedGroup 6 0x384c22144dd8cf62a5c8108c630e66245448d8be1175a210446c8ff91f6d048e3a3877d0e961d3c2dc83eb1652137432c812307d61d2c59486590ce62cc418e85b918ad13763a7874b165213743c0441d951e2a6420e8a9289bb1d2c1f589950cb616e426e499587d61d2c2dc8994965316e432786670fa23e34815831d20851076351841d165226725c3c31d18ad137626e8a8315e22ba456d8a3b1aee1a8c18e899d170e295226ecbd709b9265633d8325132911362f986df089941ae52381e7145941a63bc8a92a0cf041c3f6506595d2322457650639526322454a50619d26283282fc6fb11da38c282ecabd16c62b62829cadf20a62b0282dc77b0121416651a86ef146d415e58587ec9f332ba45788f9915b5415626b84db0c99097e12f81d8a0a72d8c5734fc79f8e28f2828c6df15dd09b61368ab4a09f217c347504d8e9e34fa825ca8f0d462a4a810caf115ca2b1c5759021155141262cb8ab29f3324a43d18c8488d73e643098b7d08d62adc2cb8af09f333e6456e50479816201a2a0cadb0a822aba822cc9715ad40be2e08a8a9eef1d2c8174f3d99fa2a4c4db86ef1ecd279e7ac89e71eee3cf2802c8d314f53efe4648a4c9dfb16e43a58e989c6f23245298a4f1c6e28fa747cfad1ac936665118cb3147d34fe39f8058919f40142a445dd8b2e2a62234d01b158d09b62cb8aee81f30bfc19d80f880b31d1c23484b100b2186c13686530caa311c29188cf00b209b432784690ca6311c29186550bba12c42c1861b07d634fc7fe88ad14e62a0439b84ed197a246c2dc85c1187229dc6cc84589a7f193c2c18a990e6624545d6874b1a7d09b623485dd0962016430d83eb0efa19943338c470a4609b4467ca83115a3ff454b426d8b06320c13688cf1ffa22b453e8737123623643a5857d14fe33762a38421079d233e2c188cf115a1ccc5428915175a39aa136c26d0e66245448d891d175a30e445e8ed119ba3ff44568951132e29cc5428a7d14ee1d6c11b8bcb0b821be475f8e8899bb1ccc48a8bad153239ac66e82fe9cd70f243ad4d3f9dfa1d5a61bcc37151111a63a384689687359453849cf9cd61db2234c0590c361d2c234877d0cca193c3338fbf139e3e9c1f5904520663a3c5a18a7d15ca2b7c5338aa1146a286439983a305ae245448d8913175a210461c8b0b1c9e09cc7288b011f022f442738d3ea06722b48198734968741146e686ef082a3a3c399876d123616e446c8f8f079e35945a18ffd08422f9c2a650459f4e4106399891b11b23e3c81a8dcd0dde3f7e58087730ed934360838df4939f3efc02c877d0cce193c332874b1a1a3e9c20b8075205616e439c891b11b21e047c789cf1159373653f8a371b9a29a2686c0590efa3efc32786670e960fac7588fbb0e66245448d8b8911b240fc6868f8e9d632a0c5748a3b15c62adc5368ac505ae34642fc84f71d613efe02c877d0c9e199c3a583011fbe22b47df899713aa2a0c53f8a2714fa1bbc2fc87370eda246c0d085c511b21bc442a4fdf863a2a5c3a580590efa4104399831d0c9e246c46c8a9315220c7437783cf0eda10842dc8fdf0a8d410e4568a7f1afa29f2820c0590efa193c33386650e963eec18e88ad150629fc5398a7d14ee4086399842d0b821bbc8104fbb95263eec67e503f95d62b040378ab2a07b16e43e8501f89ae106a77acfad123623f47f7876f1dea0e8c53f901f14e540ee53e8ce7149d273e8088581139e1524199856aa0731a7c389503794fe270c53e503195022324529490194fe232452840cf819e011243ac87512013fc61168ff088d31d2c02c83eb013a314c62e877d0cca193c333841b173e40c43c08fa70e66246c61c88d91f1e22b419984691a1b343481acf67201d3436377876d0b823432819cb811f1d40c632786670f020c74817c8ad205b29fc53e821f14ed40ae399891b11b23e3c4cc876d201e1bbc5345029950a165c53a43cd9f5a0f3262ec1ad20511dce2e08a60879b1dcc62e83a3079940a60d28580a027404c3b6502791922c0451f4dcd85ae3732812c5c114ed39ae7358a94a0471c6413c871086bb0d7c1ae829d04b50f261e48a7098bb29745358a6714d231745304b6596ca2522810ca071225407e53e8d55150140762168c7ea037165c55540598e8e01626bdc2d714d924fe0458d7b127d40660658044a02f0b5c52d49ad8ee226b41d18a7f19122a0280aca7b16022992809d00f0dca29ac4cc8a80a01f29f44cc8a6682b7056c04a500b8f46339a02cc0590ef93fc665f864c9eab29944698a6a9d333a647aa4fa3915a3fc202cc74b00b12cc64568a8314f63fcc5988a7c9c770dc41af4e358a96032c5894dcd87462c3a67ec23715152cc639a8b3116e5277e26982fe8923352c4ef421f8b8235f202cc747043e16e409e83eb00b21964339849118ad15063998c3b122a13dc5f08abd158e24a456044918b720fac784831d02472a5c399891517c21db45498a8f0dde24a457240598b720fac20c805900ea1244091865b0a82315e7d38733134324545f08fef049a1dc22a0cc63065616e45f185410afa26842944be393de3514399891512362f4c5f08c391da21dc43b68f9116fa183c016827d1fc224a44da8a7f15822b7c7568d1b1bcd26862e9841b0a96047418f80f682470fac2dc867b024626566bb84dd8e66) (ReplayFast.packedGroup 6 0x1dbc3e8842704763a5c67a878a89c71d3c53844d389a63fba127c7470e9e1d2c42386670cda24e4127869b09c6290c6738a98849f19b43338059049d211e3a3874f0e96211c332878d153126865408b0114d526564dd8a7091bf2f5446f49678976131447d88d7079d258e2168cf919a924e67d68a8514e62a0453f869f121b13b479a48479f9640cc18088ad120240c434f8fad12a2275453e8a27148217e439a8f350eda245448d876f175a23640d08da119d61bc424e884e88d70c74486419f81ea11aa0cac19f03292116537844b16451fde1b882d106b51f062fe8f3e84a708441294195832a04e230cc87b1e2916de7d384d38e66245448d8bd3175a23647c787f709a62b7c53382d7074616dc42187588b6f2b7c4898a67160226c44f882d716163e041c8891510822eb41d1827312da0dd43e08c690b3616da269cdcd1a321bbc1e789c31f1225344e88a5d17d210ac21383a714c222cc16f8e6509fa02f406184d317ba320450440598c3201623fbca35146e3fac51247c193e226c44b68adf14ce1aa416b8f8116020e44634478d93f61ccc81988ad1236236448a8bad17a625444ea8a7314fa289c53f90370dde3ef41e7876d17d2108426284270b72068453b88b305aa153c73280fd022e02f45ee8a0a8eff12445718ae9147629b45418d1904260e8c6984743922a2eb43ac8a988cef3eb43b7467191fa35522dbc91512362eb446c8757108d15f6554842d158d14761dd83b90035121e3b88f671f123e6a238c3cf152511ae641852c888710ac57e441f80321fda20ec3771c7d102e1bb875a87e31eec40e82c287cb07741e6c2d3041a1f021e0cb690f7d04f6144839c82472b8c1e78ae881f303e4258812300b204f432886570cbe102c75485a71e321d2c3a78783066a3e8a147ca930be62a3a09ec74700b2048c07c858307d61d2c3a78d3f07c60f04147813d0cb626821e0c64f081a195430d84b10b0635b48008fcb206233cc480413d87821cac394878d027a3d7c7b48edd19b22baa02cc7470246016407c84b1079a107c1f88fc907ca1d2c23843f180b20f3407c84b1083e048c2c183eb0e963f246a2877f00b203e425883cd083e19cc3a58d4502463f243a783eb0b6e3c2423581db030d0f363a383cd01f212c402c83e50e9e34fc204861b0e9616dc0c38b86879b1d1c3a78d3f08120f8c0118059024603e42c183eb0e96110c20e8c730cee0fc461b83cd0e660c7448a8bad08d910762a78487200e1072221c74b00b21d3c69f84090c36048c07c8667096235b422144e39faa24aa269ca2d0426297a02cc05901f2169c09184b107d6138c2698ea91e321d2c3a78d3f080e279a271c05901f2048c25886631d523c6426ec74b0ef63eea02cc0f90a3a048c258805909a63aa42a3405981f2169c2c183eb09a61d2c3a78059080e27bc8108733122a246c5d688d90eae3edc35b86a31f362f8a269c40d2099102e328865d083d0f96331866f083d09368228a9e84631e8c61842039f862a620aeca5515e22a0c1b88f98827b3f5c7828cd320c9048e2be80f9827a4134010802307ca0f8c091874b0e8e13742c0874f01f2080c118824d0cea19747e485b31f72102c0ae809b108909364b3809d013631743838b9f049a197c238ce9908173f747b4424d8cf23e8c19184e284630f8c1f280210c361024328866b08162e1c2d98995049a026c62e8b9f06463d644228e8f1ebe3d9c53f8a7308e229d2101c0f907ca008c3a783e307d610342038f1913be080a0aec15d09a6258c0398938840719e43a1809d01361c1c66484e281f30f94011874f0b020084331866f0ce208c44b3841f02a601dc101877b01f108c632b867107ca008c3a7802107c63c643bd8b3101363174118831b1e792cc632b86710cc616040ae84d312c601cc49c8f7689bb1d3c26e85b9209a1d2c091802300422cc460f8bd70cba3a625ebc41f17ae01dc03a820318ae03e61cd80f91fb5315e19489ac889b3f5c2268aee983f10245c3832313592e1e328866b1fed2cc659885b907c610342038bd70cf23fc44d64b318b722cc45c38c1f108a2f5e32f8e98908b2f5c78f80230042211462b865d0646323a62bc3eb1e3e3f5c20f8fa300ea01dc1018cc506d61d644958d21112a40fc644899d15b1307e2e985d500392f5e328884506463f425c3c3e300460fac20684070f062e1c4ef8b310cf20ca42714b878baa154c7a24b3189b61c1a594c59714bd11365758aa91572113456e49df8cbe279a422c3e30046138c74c44dd82461d2c3bd86572079048e09187470ef9107677a8732849b0e3c4ca82ff02a62112091d04d02461d1c3a5874f027a0fac12686651f9219643398b31083a2e1c789831d208109361f2874700461d2c3a7858100420f8c1f589df049a196c26e8c5d173e2686784841d063a403226ec15d00e6080c4ca8f08849b0fac3a38581028619ec5948c5d173e318c4f790210e66268426e89151ece2f84420824d06623e242488a7f183e2942594c3eb09a6259c2948b290a9e15540908325152e1ccc48a8be1151e400c5494b2993de15a48108733122a246c5f088d91f6e24a419e8a9293bf0f943a380230e961d3c2c083e30042186c206864f0cce110c4ca809b18ba08c45cf831b20823ac24cac96313bd110e1f1802307d622b454190292066))) (q (ReplayFast.packedGroup 6 0x35140188673047215b403489c114022b945758aa91fc21ccc48a891b17c2217c46c89c3079e3e2415084c50476109c0d08cf7102e21ec5b68c75039608641d18f330d4e09bc30840698e96093c01887331a8a24545d6874f128a01a4351903b122a2f843518dfd175a321442f86ef069e3e24347835113a901a648a8bad14fe1b840344945863e0cc433dc9951fe901a648d88d9122a2eb44fa89b512e22b7c52885b7181617142e3894480631c8c0188779166100c607c8069049e2b6c571867b15e21d2c7c6803115d23c4c1ec85831a5e2eb44ef4031956e093c56d8af115d21a8c51d8ae3152e1d3c541803114aa402c660403192f226f44fe8ae315d200c418e8a6c80631a8c2f88d1911aa2f845d68f5312520f3469783f50b4200c2599c0370bd52cc60348a969647019c58d888515f213bc64a4b219e221ae44f349ef8d6e0f344f3c7a30f1125166db880692730064590493390fe13ba459c77913b11d0e741876f052e0a8411f469389de17ba33bc4a50c1d16de5d68be10d6e3c044d24357808200fc31a40698e9601a206cc3791f2d01a6127867b0e1201a456b8a3701b21cd48348aeb15be1db437c8c1b12e226d44fa844f122a24745e98be1175a22f47888d1b06ae15062cd8bc686af019c58d888515f213bc1aac0370bd903660348adf049e2b5c1aa8d450cf641a4399891515d628dc06c85b90b822b0448d88d906ae28dc2a8854114d20c74549454192262c2c48d88d9042618d4187842101fa15321abc76b0b6e3e6a06ccbe11566246c46c8c0b17763c445c48971136a27d4384835717a2171c06c808d03be08344118ecc81b3171c06c435797c23c441ab43cd87fa1adc3074357956625c44da89f50ed624e2034c355049e01a451a8ad506ae2e5c1e6896d136227c41718be1175a30c44948d2f190a079425081790a671e64425876d0ee21bcc6f3837a86af2b542b68733122a0d5c1e6cddd15c90d5e4b689b113e22f845d6885f186224a46978c8504f612840bc806718d221f41708b370b8e0e42170c4c11ef101a61aa824f0cf61bbc03482e10eda3cbc4e48945147a1ccc1a7c91512362f845d688d9186224a46978c85079e302c7c4827b094205e478542e19a8a113c37787351db61db448a891b17c2236460983cf05c21de44ec8f890dde0d3a170c7351f12246c46c83cf122a2f8460986ef1db6083410982110eda0b8c17083cd069f0684262885f0426084401f808d19ee215c5a983ad09c60d5c45442e18ada27640d084c510be2eb401f823b19ee205c5a984e311520d3c170806504b2392a271c4c50a660f7421943cd863a27421abc2df06ae22cc1ed8b32869f0d3c6428a9885c321ec40b84e280d3093c0348779151d01a61278a330dde0d546a2867b00d21cd43b6891b11b216dc7b4406985c6113c03440bb9ed21db2034caaf15ba26bc4f689690dde351439a876d122a246c5c488d9079e1bc468c8df71f12131411d81a11b263a5c67b88a916a602ec170834f00d102ee5578add001a02ec2198531193215042cf840086ab0d5483483551bba0d543bc824f0e6a246c46c89c31f121bbc3b683cf1776245442f8be11a8a15b454783cd1485138e170800d09021a3434986a71e650f3651487050542131474689191ea2079c33b4355849e0d544e08a0115ca2b745758a3d1fc2295c39a876d1db6246c108821311b20f341e74355849e351433d844f06aa142c27189f512e22b5c56f8a51146e3d4435c86b70e6a24544898be1175a2ff47da8743158217046db80670fba1e3643283fe8e871cd448d88d9123a22f448a8bad17c23d4435b86b912e226d44fa844f0e1216dc37b8db70f1a019c01b85c7110a3e7a2dbc76d0b6e18c2271cd4509c61d0c180850b1a8a113c2b686ef12662e5c5f08bad10be3ed46188c131a5e321459b84a104f605e4113885d10ca21e4033807f1ef1277e37788d5079e1db42dbc4210b7216da499c6ef13da26bc5198a4d0e6a1db448d88d9079e1bc41e6cf89098a068448c885486ab35141aa89f5136a25c456b8adf14a228dc5598f5103ce1cd435c86b7122a246c4898be1175a2f945dd88d91f6a24cc01a83f50b2e36dc73a87b70f66206c3c7825d079924e639a891b11b224545c4876d0c6237dc3b784c5034203623c6c6f71c4d0d566a2835509c728d45278faf15a90d563a183010e9e2e5c3778d4517c22eb442f84e30d463ed46188d2f190a1a3c8358ff306aa143473244e38dde25a45198fc10e66246c3b688d90b8e1bc42718f888eff35cc1e747438e9e40ca33ec1e7186119de11d86130d4a205c43d83d31e66120459945b78aa2151a271c7570eb634bc35489ed109e2932269c0fd0271093e3a7874b049e2a0c269866d09c63e9a269c747049e1d2c269874f0cfa31f418f8fa689a71d3c1278a830e8e1d2c02c86670cca134c271cfff063a2a5a269caf10b6e1dfa127c7470efa1994333824f0e8e1d3c3a5805909c60c7426944e38e8e1d3c3a5878d1f95093e127874f0e8e1d2c54a8a7115322a44549869f0bf21ccc7d689150e86217c34783510ced093e12780590cce199449c86250d9a1b540cf84e2927307fc2718c8305f614b2271c74b1fce138a423ca7d0dde29fa271c74b09c628a4548899b13b225545498a89150e17e43998915123623643788df7079e) (q (ReplayFast.packedGroup 6 0x11e02380490c913b3600e801b1d990ad63248643056a1c1a78fc6df1565135632489570c85134626a84d10c85136632284d90c913bd677a8a209e1f17e43474f0995122a2c8308a5a9e0b041c5064f018046382277eca7b14fa2a044698a8489570a2c30f84ab00f12e1e5c38a6098b30b3c62c4ef5943228744698a168517188c145861e9c27384c5334de981f61dec3a78de893ef293c52b89f71499335666a8ab09dbb25c44da89f5100d3b6e4b489af13da201a766c049008a153a758ca5714de0b3c52b8cb5144134fe69f8a7081f71d3c07d85b90e961f4200bc72d002d3aae3518a509d1f047c4e34e8995262c0c54745dd81c204ea27ac5dd151112b623b8475095a13d2741ca5b1bea29c273ac1fb0c4d39761678a429c971d4c3c1492192421d6a71fceb518c11c9644a888b0a260b6c16c87248d971b2c6b546d780ea01cc36b4e3d80e607fc4bb4e3b8c4a03e43104e278f5231a402781e3048d387e33181329c3706dc2f44e139eaa29ba5afc59717122eb45af806e9bd33bf407d4ccb999632c26eec77b150123fe00c801d003623fa257c4af09e9374e07185990a2935a627c8d6892df00b44b747b18dea1ec259ec0091679372e6ed8f0e9ad300ac6e54b239bb62c8a68ecddb1d11337e3798de898f737f46b443f181520fc25a4c21316911bc62fc86f092e70b444b943e58bfa0f925e3c2d11c752cf61468d1c965f13e470f497b896a31ea116c22d16790b8624a82e0918b12547bc4009851a0022422c2d10b2e374c66f46e78dce2be241cc42112f513760ff862081f71d1c26e8bc706520cd419f867901f615242a3877b01fa10844fd9031115a1b9452c8a2704262cba07dcbc7065213741a0833f066a155c33c84910e9603ec5378a3d15d6211441c8d1881f719e424889fb115a275453a89972052282c53f8a73108e296451380e10bf2084c07d8cb311aa2e245d68e650a3636dc1fb88c4978f1d2c5e383230cf534fe8048a92978f15b4544874b15322a442cb8e6b125624b4492892f112a238445e87c51cda1f4454985c70bf21bbc5218a710ede2f1c1d289d9133613ec57c887b1d2e33d612b8c748ebb140c3ae44dd99ea0ca426e44e98e9613a226ec4dd0e9640b46ee8d3f157d37767d682369a7f29846798b0099eb33d454849038f4a240a698c1f7167527fe2cb8e6a88df108426f846e8f8727fc3e14cf58e9633d266bcdf51449304e3a58a7e97d32a1c50680e119a12f8e2f883fb04d901663a380588cf322b453e44718eee3f6a136ceb50a250166018805914fa09b43358d3f1192293a136c47100b22b945708a7d00622b543568d3f149e23246738675125a2a8447e84ed18261c4202cc03104da19ac02c8d3f08e219e45f1855316823cec29585830e96032c6ff8e1b1fde3eb45f488c9078a335c7c74be9a04e29025f1cd3f006209b4335866908e21d2c7fb4679806209b469f8fd08ce321d4230426d806234fc2388be3006209b43388b410aa634fc23886790e961b4c07c852b01960d0c6ff4671806234fc238867117c719d47dc467188e234c469f847119f21d2c7eb905d20a63f3c673892b11ae234c5618aa51f5a2fa2136c47100622f8c33a874b0ce209b422688d31f812f8e69f847120623f2c67c88d31f7d19c67eb844d0eae2f8c4968ad9153e19c456b4d3f9a7e00c4238874b066a37367478a709ae71cf42924d6d80363f326aac74b08992f8e4698be304122a9269fc323006134c65778f8317e533e68028a8088e31d2c238472383a6011a337ceab145d11c6018877b152200c43bd8a990e4603e4018877b0e7a198c33785250b0611c467aca930dde33f2238cf1908423f0c49588d708e1279e58187a3133919be01886630cde2a245478a8715260fec35189e7125133ce3778ac099ab1bbc5594cc5820e0c3264ace5d1589323e0ff862498fb17c45484c7394be28fc6308a088cef128433b4285850a099a4d4c5f9135131be4e9875698c7140c2e18afc966327c459889dc98bb4124575419f80e6067a62bc113008900c63a3803084c71e2c1314c378d3a2a4a042cbd1010925be5d6875905ca25ba018c0310ef9307e174861298271d2c7d64be3956a234c55c4bd7817a03925eac55f1f292f1e1688888970f13dc52f4b3797c22f9471e88a88ce7205c43d8f3318e914ce1748c3a80631d1c018424f8156029c2f740698c26128c35e403180d21d2c7c6874b00d2093c7e980690e963c9c12780310ce601a43a5874f1a8a2e1c4f889b112da2a8456f8a7d0d461ccc48a8be1175a1eac59b8c8519ce0dd42994b87849e01a43a5874f1a8a306c399891512362f845d685b711b2304c1ab876d0ee21bbc42389f502b92cde35c8c9104f61d62598c0ab014a2794216846093bf10b46dd494583c20d723f7c7ab0e523cda30cc2e90a2d057637087ee8247192c5444069849e00c4339856d00d226f44fe8ae315b62a9c57885f10e962ba435186ef128a29543a78a8302ba339c1fc83ef125624b446b88e102461a343b784c50c3212024a2c331152d0d4628d851301c631ba1a7c2cf174501a612780310ce608e42b6874b1a8a01a44f689af15aa3e4454f8ad715ba1ccc48a891b10be23644e183cf1f120a84262823b084e068467b881710f62db463a81cb04320e8c79986ab04e220ca034c74b049e) (ReplayFast.packedGroup 6 0x2a1c1fd8cd11d0a1fbc28980df09f600ca27ac77b09e920be417877b06762832417c82f0e9e1dd43bd8dc705c604ac54c8a5b15162a3478485ab97fe16aa417c77b09132a2c4ca8bca8847172421b42f79752401c55542cb9b7229ba0e7cac915a61a8c56641bf930a2aea0c3caa907f62b7208dc11b03ee39340c3871d1fa9061e210811b03ee3934364869b0cae0c8c4bb8187189e008c3bd87410e3a2fbc10381d7037e204407a8d48837f061c0df80f50a5106fe59d808f037e1d3c0a88dc718320e1a0dfca89039e26ec70b8835175a1e247c189b682370c8c08d82cb088a046c16583e319fe195c30f871d17de08bc04d82070daa1a6c3118775084223a43bd833b05ee0bec0df84890e9e2a64544878914b6108c49544898b5e062c0a1848915150b2e32b8fd5105e0b2a5d4d0071ae9255e204843b19fe0b2a474c11b0cae38f42b3840d00f21d044c44489951a172427f8539113e229c2bb8a990b1e2a22211c83717fe10445058a771f8a1e5a208c9bb1b890b2e7a68fd4839f29dc53a88a11509046e08d8657008e0ce43bd81cf01360b2c5d48119045e191436d8cfc8597073c04d809d0236195c19c8e3d0daa01e430f8411089223a432441cf8236195c02383391c7a1dec1538423039e1b5403c861f08223f946a9809f0595108e32284d90e020062153cfd50dfe3eda0e7c657008e03a403a877502360ce43208323067608bc093809f056203440aa815709121d4435f86988237195c0238c330236108c26a8019166a255c22082a705623e5c34d86c90daa1afc3a080e9045a0cec3bd8c3701fa02c41c387511dbe296c54c8a71151237d40e78788870f0e1c1b44c3781a215240ab85da88470ce404d88e88237195c02386450c921c04695811b17521b542114ba9829e3f8a211c6570e82108a474c323045d20be38e8f308847393461981f705f6011c21184d50032110438082a71f2d108e08d84230a9116ae49588ab133225544ec858909fe15dc2ba834f8eae1d6c24c816b19e103de4db85b9168203f407b8e6b0b063524069834e896316f4531434f9d062ea42d540f79d4a24aa065c553019614a429584b1083200841f18dc3024206b42a340cb8aa60d3c2dc8f191682032c6ff80f707c601d420c434f867e04d454c88e9105624ac41788bd104e2c2c5f2833f136e154c19f8a4314b60d3c52d83a9151e338c4cd895514b62a1c1678f810ed234743ad48e9826a0cfc06989b7148627644cd89551532283452d8a8f059e009c17882ef1b5609ec3b488e9117222dc5d687570d6e18243d9888b0e9e38ac54648e9867e2a1c09a8a9912aa266c2f481b50ee20ea468e47698b121d8e3a78a8c8b57124452182ef06e229c209ac7630ed230dc1a18553065a373409a83390eee1dd479d8d490b560f8c20c807501ee326c2dc88e88b57152c2a381ad0b551da661b85531cea105420687691a923aa40fd81f100f203ac5894ea98ec218823b4cb110ed221ca5f3cbb717cd39d661b8f3b16221da473a4dcd865a1ddc3ba87450e923732752c8371d0530de3ba866b0cea197c3bb8ea916223cec1f58745152a3eb45438c3709da23ec43887d10b723a9478c4ea98eee154c75485470b721d143e84c37951e30dc3c350218b063cea754c0771d521d8c79d4eeb8aa63bac5a04bb7813a06b4358cbb71e3116ae5f381210a5200842d584188b4714ac6ff80cb0042092e5a0901f0a9504d67038b61199e032c08d81350bb6133426d824b0b451abe35786b0a03b008c806c1d31a29402e2108df0a013109c2158afa9c37162c70d4d9f87a610ca69ccd9f15a6161455c47bd8c0222a2245ca7714b229043de8a0a87cf0f9c268848a886b1e6c43584f71cbe14e469c800d086935ae03c86cf1ad5401e27c84f7157540163998af0907316142dd8838a007367c3ad44058876101214fc2d5053d20e648a8913123a2e245fe88bd194636a42f383eb10713ffe52c8ce7147d115e27f84569ff32a0c4b98a549fef081c32345ff8bfe22a27dccfb9156d35b600e8d6c9fe305341ae4feb91f21c6a7eec6a90d561eca482c01d0032006c4824f718d663dc2612cc2506110c4610383109fb71b343934fd58c9e190a7e9c87b18e93f461f5851a97072e0c3994ecd80323b321afc14d038a0d7a7e7c1d7045d3f3610982448fd31ecc634878f0fd2042477c4281850209927e4c1db1c753efe1128e708fd31eec58a81090fd13ef61fd8c3a9f732a9c1fd8ada9ee725dc0fd80788b87170c7b94fb78ca2135264cc03d1a7112e62cb84f7122a244c48e8bd317122ff445e8d1b193210dc72f8e7d0bce17a425c8191025a218a7bbc6611eed3ed6143872698132b746048ae49f5f2b1c5108a5720ce29ba68bc66d1a2d0a2e329828a9f4f2bbc529837115013e8e0da84e4967f089c59f88c49f3f128424d85e69f372bac2f98adc87d310ec1f44f998f76395a7cbcc510e4d329626f8ca49f2b07d43104f8f95be2b04551901d146d3e3656e8a571ea228f2255c4d118a6187c36b84aa9ef32ba456d86a315e13dde11186469b4f369c2954f558892135220bcb3b1c12080403b84169e8b1a6c30f8fd69e7f313c00d42ab89ae136c32142a785560a9c32242b1855a0ac43224f1f9e3e2ad279ec1e714553cbe55286df1545245e03a8916966b13540368b350c89)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x24922fdc5890e522eb445387570d0e15d2266c03d007e1fb44c944c58eda0a943b8446b89da16243ce441f89661492187c09f07850a5e2a984410cba333c108c4cd0959024e658808b97b22c92024c6ad1b1100e62cf801d8d521d5a00dc2f105da05d413f89468033022c36d8019003a006c01c8093009224fa048cf9f0a2500e604880390117022c3b640398036007400c803912121b94666408b8b72170476689108073022c49c8025083e007400d80190e66244c5858039118224140508cdd1215028610980a2807323fc01c8d7d0c6d00e6108801b003a0064187890f004a107c04589390e66244c585891b11b2028401c876b1bee0a5c109862d19661cac2fd830d0f1e02dc2cb8c5a852f007400d8019138e01ac45f42118036007400c830f121e009420f808b12721ccc48d88d9177624545d68859014200e42358f0301b224141a688ff12c61db40d084c504220ea414b8633121608fc394832703c623943d9859f195d13164298cf7075a084c26249638036007400c846b120a23fc42c8039138e01ac37b86f919ee0eac45fc8bf12152416781808b1272007400d801912c511ae012841f0e66246c46c801b003a006442c803908d61dbc5e888ff0df223046d68cf688d7022c49c801d0036006442c803908d639e410983a90756131467b48ff9f1218de3a68904861f009420f808b12721ccc4898b0b1236236400e801b0032216405080391302084c26286370e560b3c16d82d919663c0c37c833311ca23fc3c78cf70756040c18748ff803a006400d89810c6e009420f808b1272084c399891b11b21cac31a8049138e109c21788ff16a2244231bcb131301131660d86f7098a18da589c08b1272009420f87331236236468c8905003a006400d8b0f07463e1a4c0c01d0032006c485808b1272271c035831d1e0622fc4b1c919118122fe1d7831a8c5b1cb43948cb30ed62c3a2a6c31d11590c2e4898b0b0426246c46c86330e560c34184819d0bf618dc6fb8bfd1776258c083810911ee2c5473d8252811702441988f03004a107c00e801b00321cdc48a8913175a2c2c2a688bf064a39e4167808b1efa007400d801910b2028401c87470e9e1d2c4c088c1120a1ec4580408b9e06009420f873712260c9473c82cf0032006c00e854d117e2c2c3a78f8101160e8c460408b804a107c39b891316160c241858915003a006c00c885900721dbc5e58bd10db6376404580c3012618b4454454d804a107c39b89131616007400d8019007215b42de8ba50bb61db415283251cf20b3c7c089991182153470a85bd123a22f448a8bad0b1236dc49ece6d0e7b218c2f4454d859e009420f873712262c2c7c08ba50b7a1db415286db123a22f45fe89151712006c00e8019009221640508039138e2cbc22b8e1b121e24442a6808b0aa2024c47f8eef17e638443dd8d6d18d21de44c0858906ee319a023c58509f22e3a012c01b0032007482d8025008e24442e0893d0ed9011e589873d0036007400c8cfd20b600940238de913d624f468140478032006c00e80469627007400c801b162533f62a98b1299d3194c32345ff8a0217fa66ec31d012133363bc8d6c99371dec1a24c6b888a1524089c11502263cfc02245458a8a06b426a4c4f9ad21db227ac32309e931263bb8a8c986f305c5674c19888232dc71484cf0569305e3bd8a8c97f737c45c5cc6b0c9116ae39a876d123616e446c8cdc89e31cb4177448995e61114112865509b23efc60b80471ac62fec74742f99a9214ac20a85b484073ca47a341d78ea60ce4191811b0ef6080c0eb848905f22a3a244c6290b72170458c42f986461dec52d832305f20ce43a9820303ae1574684833b0912195c3bd84f11a5e16aa474c0730b6916ae4c289b689e324ac4978bff117a283454588f11b1e36ea17cc33906461d4c10181d71a120cec65b8ccf08822d8470384f1035a33347f641d78cae1dec08d848906460ce43a9820317161d3c19d82e3183223a4627874d0b5603d417c8c370aa630cc79f83bf18920da40eb86450db633a43b64c49816236cc2a44c378046371c68a81d70eda1b6c3218449013a0f0c6ab836898330b8c076874d0b572a3c54687530b7a2a4c825828f1a5e24ac2d58a8b1a42154c6d348e98cae0b8c3bd833906461d4c19d8b8b0e9e3d3c6f588e89753115c50b4b8b86720c8c3a982030ef62e2c60c8ba914e13066244811b0ef61d2c7e14ba9932a2eb45e59017132a2a2c52d855317452e2e191877b169b33a44db4b038b7a2b4a4c2c74d152523a65468a8b1b8e16ae27f8a99141a296c2d58ca689130c8c24448cf951a162454c448986721222417c77519851fbe5948a6e8ed31da454c44898eea1dec54c877b0b122a343f7877b0e9e12223f7c58309ea1fbc2c4833b0cae1dec08d8c491a923cec07680f51626381c6ef8c331e7e2a343a785d5119d1fbe3bd84f50eea2a642c4855315162a342e0874f136d1c961f18f4e89eb1dd4101c82f0ef6080c54c8d390236195c19d877b13b2266c4aa8a0d151e296c5148a89151a16f427c84f51c862a4c2f98b030eda1bd449586f30e4a36bc67b44f588421104543804b07f62e2a101c77b023620bc19d874f09ea1d2c3f7892b04051fbe54c8a71151220dc44a8d21132a27644cd8a0d151e296c51482d708220c2c10380ff169a) (q (ReplayFast.packedGroup 6 0x3c060f08e8f18093b9e33b8fb29dbf16dc8234ecd8ef629c20dcc03703713b0e2e380370bd1343e2e38d0e9d4b0b5406d82f09d1f1ca43968b3687e73a74308860f03c20fca360c1f10d813a0e2a88c3e808b011473dc14f01a111ae34f86df08d5255e2768aee810b396c042493b86022d0a3e0c72b0f811c965e0893a89eb008c4ab4411860210420b1c0230e49057e3ba8f2081db0ce427a409581da02520aac1550129053e0a7809482b3056404a411d823a0252066c0cd012902d605a8094804300840af401f803e058a73cc01f02bd048600f8120824b007c0924129803e04a273aca8d12d62a2a737cb031ff530963a690128cd719ac6124e299496232453c4e238e9a3f2a70bc74d14f138566948a1c9c0f303458c4dff8cd230926f5c0f10ac205020ecc1f703b137962de8a14825f20dc4068243025e0c326efca8514de2b1c6568a209847308c5674dcd8b2e318263fc73317e624542e28bad177212f25b1cb6314ed055e0ab8094969313dc5b440c98af6032424144b9898a12e2085c91b12260c2c46c8b0b17fa2d2463f810b0e521cac3e08eaf1b6233da6e1c0fd0fd908ce0e982329b730d043c14db3810e022437d473d8b8222445c4889516d222dc68d8d5b098a1cf26d3c8971c8d321e16781e7190d363e32e88b09aeb1d3c5404d6d804611145fd4d2986822a5261ac65d186a2fe218ccd85076e192426a83191a5135a60d78b349aaf04d469840598e9e016268bcd7d1a2e0f3a698c33f0f05345e2dc84211e313426300864681970ce41a180ca916322c45fc4cff929e2a4a67ec4450c853376316857696332c645444b1399ba2aca3b1c1350eee2a241a181350eee1d8c6f48339162633f45214b13826a1ddc3b18b1299fb2a345978a0c962737a454687750b0a16f45898a9499bb286c5668b2f14a11d8e3bb8cdd1a0e0cb43a2876299bb08943bb87450e921dd452d8cdd14e11d8e36d8a930eea2a546448b430b7a1d8a66ece6716012d7643784ed16ba388a4ffca9913fe2a225ecc3a317b103460688094823310847fb404582320112458c5570cba110445884db12151b2e33286ca999b28dc3518a32996f10343124bed8e662fb460e4b8b9716190a659c5e91f46179a239cfd108e532b60838ca7195a37d2267cb0317e508461088546895b155c3348cb70882059c26784ac8da3008c69840e981d2025226ec6d109b932be2328ee698d719a46b54c258aba30fa073c139027602dc073472389b2192468a8fe51e0118f6011801f0e4618f43104c23978a2b0a187c09d061d0fce3c583f316352f6616b8f391b892e3e22382ab1e312c666308a0c96272e2445b8cb1150e1db44e786db1c51024e5708aa101262b52587caa5164a2b62582ca8b1486296c58f8a0c938f0b3c71f4981830201e2075c0eb0129258e1678cb4897b171c7cc40df9cde12f206bc4f91b82144c79b80df01ae3b0a4a3c6f9074a1dba49fc5891273308c6c449118e9630bc34c490f8826345a485c54b0a8a151a484c6210c3e07fc20a8078920b1b7c50d44d585561352472cdc70ed9223e6fe89688d8308840ec456b8766006204cc54f0a9211042b540978dbe2bb204ac0950132025c00c44a78dfa01dc3608727094e1d3434c819b1dd918de112865b1dd9180638086ff00310e3621f8d58841f29dc16b8a60828b051454a820f14e21d343a4874f15262a64546869f1735083e39b89bb028a2a544ec899b12aa253c54987450e962a641c68a8c828b296c0a28601041e2a6429ac7491131083e3848a5b13b2266c29a8a930e9a29c44ca82d70b9a2c1c31486fd0822081c322865b1452083c7c08c548a6b16246328757028a1cdc2de85348b5730cc63585468a6b2454453888e851f131468e4145851e296c4cd8955028a29c43a687490e9e2a4c54c8a8d0a6a2a1c39b8915123a16f42c48bad117a36243ad84c51b5e1aac68e453589f22a2454586370a6a2a4458c8b610cb20aac2a245358dde16aa0a2c72d051e2a2c52d89d9133625544dd87371236244c61c8b0b1aca26645e884111bea3e0436d8db10b72081c07e80c31bb233dc2a785490256108429a8a87028a191432d8a290416012c3c783d708bd05160a287451fe914d631b8ea3151a1d2c7fa428f94b60a3c546874f14e223945828b0b133214d46fa48e594b60a3c300ca8d0e9e29c416b89950e962a4c5cb8f8911522a442f98a8f0c9e1cdc4898b0b1aca1b6c612428f89fe2e5c4538a5b13b2266c4aa85c911ca0d343a68a93178a356c4b587d1098a1b6c3798cf711fe22a470c828f0c023f543c7842102123daa47fc2d905b61e3c23f816c91cb17244db48c183a608ba45fc5bd133122664ca8ba48cf713e44ed45cd974a26542b8c74d088716f43e8414595322a4452d89d912aa283439a867b122a246c4898a8d175a210446c8b0b0ae22a3c2db8c0b028a26543a68a9308860c0c4e1414595223bbc52d89d9133625547fa8f890ee21d342e68a710f762be416b84110dc231a440b821506ea05141ae467b8e961d3c33d457194b635fc549874d0e8a29c44ca8a9905ae2e1439a8a95161e15c435f8a291132290a221c5f90e72245448d89131152386446c8b0b0a0e270c1e78f7d088521660f0800b004e0bb40ba8de490a71e2c74b83d30a2d18de27f84f915161544544462d90b6) (ReplayFast.packedGroup 6 0x19341da8447084203944c8875316ea08b400c831b052203f43f981170cae196c4e98f79199a012c39c8bdd1236247461c8bdb08c22f443b88139093e06545cfc16f18dd2dd629c87530ee22dd43a785bd039d2dd63a98f790c9a047c18d8225199a0394103904b064e0c744e98b631a4a22b44eb464d876a361482543b5a09602ec1da83170c99173e2628c6e876b1d4c2a785cf073e0ed42e98ba5039d173e05d854f0b721d4c6768f47039e2dd400c818d063a2d8c0728753064a0c9c6c88ccd13a6081c1948f790e72349448d891d17a61db40f38c39117a346c6ae8ad7098a173a5bac0bb0a9e1d4c6768f47039e162418e8b630b72039425b8325063633341948327040e3de44e987390096349448e8bd303ce2f6c45e8d1b15ae131476b85cf9c22317a05dd04b0ea6264430080bb175e047c36d8d910c822e7c68181ce81773cdc3a989910a6218040c686db01ca18a405d86a30d7226d44fa876f12d61db40e785cf0e9e29fc1d28cf716da2dd41928a9296eb0e943a98f790e66246c5dd818d060226443848ccd12322d8c1f8832113a6012c701438d8dfe0e32072c3b701ca2dd229cc329209503961db80e5191911ce193904a821b05641b440e5884211cc5d78f4d199a3cdc09583010ea63de439b891512262f4c5f28bfd0b822f2c4988d1b0a7e14e401e80c3184e067408685010faa0c843e6878b16c603943c84c8d88420edc2398baf0ea63d3466689d31e6e3de439b8913123a2f4c5fe8bdb117a25042e089311a3614fc29c8ecd1bb600f406187290a021ae435b803300ce1e345be4b7588e6264432c86430db608dc5d74473932219642208c8d08e6047c6a644738ea626447a6865908823a2c02a89d316c2153c2a58b750b72155c7bc85970e6e245448e904b171222f418e85e716c6137c07084729e9b0c94825415d8d461adc4da89f512e2057453f4f478baa174c00c4f3995aa1a8c56f4f3793223c263bd904a9e071a0c2ba4ed5915a04ba766cad70d521aac4f6896913221c2468d806718d22214766880f09dd3b364f689af15ae17b40da8391046d3aae0ac8ddd82b61d426a6c60119fa04723f9c445088e047c79f811c8f7b0b643de41158a96151c08a84d48227111422381128853170439b891d17a622f46ed8d1b1c1e10a47368d4c8853170439b84a5123a22f46ed89130eda2ff448d8c390b3a35343798beb085225c456b853f0d721e6474087f3026206e26a6c73712261db42628771123a22f45fe891b17762f4c4c887090ea631bc01b83ab033a17b4165853f1abe11546a68ad712d22a3c3558fdd16360c945b6881f1daa33326a6c6a30d7225c482f4c6f98be2b5c35c8edc98bf1aac3518eda98271a8c35c89f51dbe2b7a5fac5d11f412ebe56086a315792dd655986a3155d0ede55186a3153d0ed61da83b700312d8e7558a4c94071dec7bc49d394361a8c50b41a58746264a010c021034a39e2010c0cf034a00823d4cc1b0dee3532026c3fb0e522df462f81e703d2078471787a918d2129424f851b08c6038402647e3975a036236ec733175e036236cc2cf1f01178637b8b7483a309740e84527833a1dc2097cf09025e29647668cc8847b178453f412f94e2149c0978a7516c61974539865114f60fec7668a81047a1ddc5018a848a4f149c36c86dd14ee29c4766812f14ea08f43bb8a851d36227c5d68b5f18dd1b6653885271d9a2d8c36c83078aae110418382108db31b6453d8a7114e63b34540812f14ea08f43bb87c315091b665388f0314e20cfc5388ecd15022d8c293848b14e613b40978a7514160c0411e895113aa289c6b6804b0db20b8c3688bfb084211844378c39175a22ec7b8875b0eae17bc0db8cf08db32d8c0978b3b03b6149c5058a73144e012c53a8a41082e258c0e9882d0c9230e4739448b895a0c1e19f8054825f29c43bb833f0ef62d8c097852700aa10fc1948306887f19442ae841308ea11e421f84ae860f1dec0978a8514e62a0427685271416289c0258b630ca20c1c11e848b0aa62e3c485842108c221bc61c8bad11760f142b285e18e9629e2097cddd067e29ec1838a271fe60ca452c84910a4e282c1838a41150a1ab411e8b6312a227544cb8757182a24ac1bb83791a4220ac30b861105e203540978f49040e31a424d83f90f3a29cc36d865d0c89149e1a08a70860f0cd453842bf91e21dac5ae423d9e6e29c47818f3914e208f41a082be847b289c3848bf514ea160c2ae823d0a521494194833514f6274c06983eb148212447f986d8857f282c5fa8a750b1229e479c8a2714e225444ea899714e60ca452c8c13009613b42c18d491e76034c1f58e5110ee30e43f187a5117604ec09b85e10a4e1db43b886eb060e372415f82449e7329c45fa8a750eee2a142c48a790e12355c609ca77046e1b7c609448b94ee08dc5b186db0c8619142108207091533e60e9820097eb142c784902896c729c46ee8a7d17ea2d8c1948a70895f12bc6084b6394e20cd467c8dff14fa3ce45138a591d9a2a045208a710682282c1098a7316c613b42a985a307d63bac72880fd20ae21b279cc33f14e13cde7668a808b7716242dd4cdb9dd614aa2ddc5bb19b6254a794c3eb0b453c863bd89b681ef0ce43bd80f69e131ddc5384cf994fa29c43bd8cf897eb37a45fa8a7899f333e4781c7771509))) (q (ReplayFast.packedGroup 6 0xca453583b7020e20dc5ff87ed023214fa0dbc0ad1f5a399c3a980bb15ce1bcc37a8e151a5227e44ba89b90aa634c41948335147229ac1838ea7076e0b3c797882b106e36ac7be87b10f7624bc5d688bd17461dac7078c6906ee381205dc0bb0682399a05dc6df0d262bac3698ea7036e22e445b889510e22eb41e280bb0eae339c32689be81771b7c3498aeb1f5a1b6c34d80bb0e1611e46f88d0107d6108422c8f2e878b2bac62e8b130e9e0f120dbc6df0d262bac3698ea7120a1bac37681b71e3e31740708d0f082e0cb453482cf124210fc1bc83770d663b7220bcfad015a1b6c36f869315d624140db8f1f0da63a9c62e86e3158233f40708e67087e02ec24588111a0e074c20b443f81be25cc3268acc836f1b4c75389050dbe1a4c5758971136a1bb47d686290dce28dc02a843f1fae39a40f38983040604bc1bc83770dd22a8c14b8ac10b8206dc65946e98dbe27d44b889b50dd61bb46e485c70ed617045ae8edd17c22eb47b0443f9d4e1b7c51b869315d627d44b889b50dd61bb47d686db1be210fc2108d071e5e3804103804b08c221bc43b8bad0f4a36dc5ef82451b921c342e387570b363b72373c33f1ccd1b8e2e088f10bd21c2c4bf87b88da70cd473346cf884236a2056c0ad0d271ddc73342bf959e1b7c566428f8b0a2c3a07cc583136502b607c86df015a35d407c86df1f5a197c1a69031066a2a5207cc0ad1f5a1944575865f0d262a8c36980f91fae18a4700828f0b0635cc824428f95ce1bb451b89f5136a1d5c4978bad117a0a3c4828cb11a1e0afa147c33b0e9e2402056cfad0ca23f5c349828f15d62b344df8e010eae02b449746478b121d5c2de8cca851f41447d686510cbe1a4c73485f30dbe1bd43798e15154a28e456789f912ea26e47348fd70b1236242de828f0c8e24bc69081e5117a1eac6878e1b100d1a4e32e8fac8c8f3f5c5738aef119630c2301c6511ad916b61b88c58895f1d4c66444798ca2187a147c8b912560a3a23bcf4b11710a3e3ad875704fe343c2de8cb1137225d4147442589da15921ccc6df0dc50e5e20986690aba11e423a84cb095d0bee5b0844108ee0c5c3908646852b198460142639c12188c30f81d30e3a341a079c0f303fb2c441cb85ac81e703cc36780f5073214b430e82fe81e707f407982fb0c4903ce0fe80f3141a03d4069874914e2266c4aa89d907d61054209840d0a4201e454380950e8e13740e08a8d0e7e2a5c0a2873b063e246c5148c39009639445ee845f101e03f4210854b151610945e281010c0507f64cd89550a5214b41f58415082610340098a870e8a0bfc3a081db03fa07dc30d8a97145202d40a287390642246c5068bbb1872012c7288d251b0e117c10382950842192454887d11fea1d9c10682628b5b2c440ff82ff162207fc2d686cf0a461892205c589081519ce456864d8e9e04ba19bc0c1066e38d2303caef0c0e2baa2e7cc0f025d14e62c987b288e71ba4373442b8e4610ac04f809b04523d547db83e31c1110ae6fc872281af163c06b4429942a038455643b7925636bc3d843b58b1213fc49f868913b50c0e5f08bad0c1e1d5c1f5902085970d0452d42a38ef6296a11dc59d18cd065631a82a30c610576825811793221d4c501803182ba08ec264803113a60654399891b11b224545d680bb022e0b2c7c8423b82ba00c44e980bb1a8a065418183b70e66246c46c8915175a045c318842b04760b2e60585c718de36dc1998b6282bb065418183b70e66246c46c80bb1a8a17840ca8303076e1ccc5e98d1b047602ec6a2891b11b20d5c48a8c2b182600c44e987531b5e0c9c1654031817635140ca8303076e1ccc48d88d906ae247445e8915175a2f4c61583b50d4610a40188d1b0ee2304c0ae8d0f036f1d3c4df4031832a0c0c3a983b70e66246c46c83b5123a22f421480bb1a8a0d5c5ed8915175a1cc461589910d3616f42e381cf182600c42ce81b70eb617bc0ba84df08e61b6c39382c9188a3332239c63108aa04ea214c195017635142f043b586060edc11dcad70d5627b4399891b11b2245442f8bad032a02ec6a28c2b022e17847c889c3079e35f47c48d030542109c785823b1c9e19ca181c733089e065405d8d451856045c48a891b123a2f4c5d688d9117a0d5c68283b515ae27b43558d7d13863e241e785c705423c2c3cd8e4f10d62154271830311510ed60ca8d05175a113c615811713221c2435186b913ea0ed401b8edf0b3a05c43ad43b5981634141da85c71dbe1eec2ce887f0d250ed668d88250bd908b62c98db4832b02ec79c40e589fe3db205dc753132202ec7848f7881771d4c05d80e5039d02ee3a980bb05961ccc2de8589123a2f4c45e8d1b1cda0652072c74f0ea602ec165822d05ae0e8c3148739122a244c5d68b0b1eba03920cac1171b5e173a072cbd10ee2045c4c887090b8e31bc02d8e4f032a0392116ca7f032b1a8c53d40e5936a315205dc75301ca02ec79b8f7908522eba08bc6b70d522b5a05dc3b50c9a045c08f831b044a333431f84210176039429c811f0636081c4c8869b0ea63de439c891b177630e40ca847313a5065602582451f0a118208bc1950c9a0ed4223842101ca26443a9822d00320c6c14880fd0fe6045c32b865b13a63de4666804b0e722f7448d891d18722f6c23081391942127c4078b9e832b) (q (ReplayFast.packedGroup 6 0x4ec0ed824e85e70bcc11c813b0726117432986491ab21b6c3008701118212a411b89e48953047c7458b511762026222ec6531be21f8445889e48727076c4fc8653015202943248643040e1b6c120835d92062fc2179c13b03b608e41ae82f301d2093c4fe42f385e610fc4fe435d8882279421d8653027608e417989fd023610fc3f08645082e074c30e8caf1f6a0802179c44113ca0b062e08cba8277017403f805f00fa016c03d81ed1dba04ec4e6839314020bcc16089ec85e7079c33e8c011d0d0b0602e807f00be01f402d807b03da3b741ae89fd0726280416089f90c9e3934311835d13fa2d641f5869b06ba27f409d89cd0726280461c845d13ba104c4f08735122a0bcc4ea8cd30b1e12a222ec0a50156118a160c0a901560b021c9c13b139a0d744fe805d00fe017c03e805b00f607b476e80a9014a02ac2c9845d13f20e4c32989dd0e6a246c47e8bbb1872091410384611da210841f586250d36256c38a45938b2627e422ec05d00fe017c03e805b00f6117476d81e7049d0e4e03f807d00f6017c02d805d1db63a346008cfa86bb0e4c500877513f207b409d89cd00ba01fc02f807d00b601ec76e835d11f6348467d89ed0ca23aa21c9c1ed0276273402e807f00be01f402d807b1dba0e4c4ec877b03da017403f805f00fa016c03d8edd015202ac4fc80ad0e2e23e45d682f3113a2754254c74f13d10e4e03f807d00f6017c02d869b18be1944310413b827627f419a89d886bb1c240568bf085831a7c237413b86ba034c05280a70e6624745ed813b058227121aec35d14020e4c4ec435d83da1cdc48a8bad00ba01fc02f807d00b601ec76e82ff06d620cc6d0869b06ba05721afcdbd0e650d7672689f883db07b425489d9066a27f405280ab0e66246c48988fd18722ff41af842108c2277422089e51b520d721afce430c860d7c4fc45b3820e04e22c9c7350b26246c10388fd06be19122c9c0a9014a3ada2b1c9d90ef627f229cc74d13a90e2635f8389026512a64e682390e9a23244ea43898dfa1d2c34c84a9185e390a127c73516de3a1a0f6c74500ba017c03d807d00fe016c0f68edb0152280412789fd0cae19744fc89dd0d5a0e2447c8bad00920d72127ca010e66247445e824f0b120d72218ca010eee27621afc6db17e10d763a589e885830ccc4ec41ed8ca2194c4ee864f13f227f405480a501561ce448d88fd177630e4743846303b60fac40986248393396416041919fc230220a6c005172d031e79285e8810f04dc0c8813a810310b40838b0b17fa1fb43cb8ef713be10c46314005975a0dc43ad859d175a339c1b8875b094a14bc13e802d05e6210416887990f661edc3f587ff1036232411c81c91152001429c808100160d7a040c52f175a339c13e83710eb61294179802d0f6e206c3d987ff0f321fac42082d103da32141ae80c7029a021c0cc85ce800b0014040800703da2ddc6428ff086bf36b41af45398a5e2eb4673827d06e21d6c252802d05e614e45d683710eb6164c67384a505e6210416885630b65173e76387f68b6707244544573937a25e457d45638ae638ac0e28bc68aaf13b420141c984fa34ec0e44519855635a226ec519175a339c34d84dd0cc63834297c37117ca34da26ecbad06e22ddc28c84dd182d14663a98d31119113a62978519175a0dc43bd84e88a5f2eb43a982e3069a27fa28ccbad06e2400a179c9d905e627f45d6877b13f20dc45bb8da11bc227a2179cbad06e20bcc5bb89e885e70bcc26ecbad19ce1d2c0ae42f389ba27845f28bad06e20b4429789e919ce1d6c34d858305e614b41f5851885e7034c7e482f28a5f162477f451988261cd448d8c391da113765d68d4e839318240e444ad87ae39fa23ac5831ee90b9e1738d2288e3333c5b081ad024111be3998b790e3510e62fb82dd11110ef60b8817502750b36144818500f108462b1821084d315dc3568757125622543b68771098a1bac0cc8af910f609a424a83f5090509a6297851901723a72119c0ad0ed903a611983350ce60b342e7805501d209a405688e481d303a4166823308722ae45698ae509f20ca41de443981d208cc69c82cd0b9e02b419486d30872340c5254439815a1cc43b6876f1bca12c40d083a9059e10e4070892106f20ddc2de8ec513562b342728c76887316f456743bd947a2bbc52b8aeb1dd229ba166c233066a0ae63a68ed484d319a460c42338f0603a63a480e88423328c1f585e708de10da074c4710e8e19a475480e90eee0c8c33487490e8a0cec02a86e70aae10e410840e98e9219a426e874503ee09a4635833b01d20cd419182cd077a265423a80550cd2155c10884ad087a08cc2d982b900321ba65cc8e7a8dcf265423accff18450a6e2108474802f005c14d46e38236326a2e7c341072e0d0c19d8a8d0e9e173a369cd0315590e5e0568d02820b36e43c1833f00aa0e5a080c10502022bea349c51307d611e221fc55d1cc5105e31181d31c1102ee27c8e64815b02ec056869315dd02b60568f1f017638543698ea701c22b9c20b8a6b059e10fc3a782bf09f2037c6e086811d6910fe70a82cf01c21d4c0978fa71fd216b41d1882b1085105e1948e66878b24ac16b83a3106e0c22056ce67066a02b20dbca810e9e2b3a056c0bb015a3eb45738e67036e2b0c7af8ea71c2a27e44ba89b90db6) (ReplayFast.packedGroup 6 0xc6c05440ab92262c2c19284cc815326e4054899f135e04244de811113821ccc4898bfd0156269c01d8041123630e423084df08be0fac5dd8915175a07ec09d82c113160f442c187570c1a0d5a1e8c305021226f401e85250a5a15540698bdd130d07ee08889c102ee26c436d86fd0eda26d42ef8d2e8277266c01f803b0e4e0aec1648245131502a64cf8177136200ec020864f0c3e0fac05486010276137c628845b186621b44d381bb97fa02aa09dc1771362193c4cd83d10e4d02a6054830502ee26c4327861f081a39342b3845d03b6266c182842506ae262c0fd8079037604ea22ec17713620c1472681db0ace04444e0899b021226f41c78381131e265c2978b96884b076c0f88424827703ac0a7818a81530c140bb89b10c9e39340ed845d190626ac2de8109137a05dc4d8873706ae1dc4054891313160e7c4d38b0b1e62122409d445d83b607ec212c357131504464cd81110ef226e2088c1771362044418284251a0210c618d899e884b044434d86c90d8626e44da86df084a2bd41c94425933e1e1c43a8d7887270c144d381771362194c7414111935e10944c7811107261332088c109137a00fc01d81111316079c5ad4111821226f44cd817713621de44dc87350636244c4cf8bfd1be60442212c393133600fc01e831d13260c3416b8749132d0e4e0848b07137902a627f8109015226f21aec3eb1eb50d5e08489bd007e00ec5ad430593360c144c5824112262c2c192830513160cc409d4305821226f439a89a3123a2f6c182899306ae263c6df803b007a3af21abc30513260d4e18e899a860b00ec01f891b1776090c48e8bdb12262c2c01e8b4b0fda263c0ed899713360dfc01d803d05fe0ccc182431b82120c6c4de42c1821226f40bb89b10cb6198416089b8822b19842208559022909060848ef2822302ac4d341099336042419a898e8213266c08489a70b8200fc020877b06821ddc66489871b3a264a084c24102221c240bb89b11336093c4cf89c1021226bc35687090c8e26ac6bc887111f60d4c3c3424f8cba07f61a0830682130424194899a8213093c1ab89ab02ee26c40fe898f099a20ec45e81091372266c1a0848b084a267a1abc99302ee26c41ae833506ae1d3c49d435d8e8e27044c784cd106a1374326435782360d4e3a580ac8637113c160c73316e235e20bbc2c1131e266c18e899302ee26f401f803d0e6a246c48988d9161631e41ab430581a604dc4c342c1933600fc020830513721de44e082c1122a246c00288d9132e18e43a689b4860b05dc4de803f00821b946fd873485833bcc0bbc1fd02ee266c3bd88ad137204bc372876d0b7a1d3c4d5424f938209063bb899a83fb0cd44cd4177867e266a09dc4cd131d04e602d85891b121d6c2ba857704fe12640b58da2822326e4084c77b133502ae2e0803d008214fa054c739195239f2053c57706a61dc2052c05b17fa397c0848b490ee213141828ea080ff1f0c52e407d8c460f8c59d407b8b3e373a028c05b00522cac028405f80b600a401d880680bb362c6d4405b80b6272402e89fd067e276202ec05d040e017c4e887371976244c2de8b0b13d2028c3a789d480bb0b0402e401383fa14b420a801305fd017602e89dd014a02ac39b891b187239cc02e8cbb0b721cdc48d8c39123a2f6c05580a7117a17bc2c18ed107d601ec4f085850b2e27a43a38a0080f7279405280a70a8e155429681771389017602d89c900ba27c41608b5713c901764ec80a9015601744fc8735123623f4127405d80ba1cdc02d89c9067a271405280a7123a2f6c45e84d300b6272419e89c5014e02ac2f685ef00f616e42cb89e50222278203dc05f13a2029405385b280bf276402d8325139101763bc8a0080b7276403d807d00ba01fc02d805f02761efc09c86ef13ea02a4052824113fa0d744598a010e6a246c5dd82450426274418e89cd029a14e209cc07b00fa017403f805b00be04ec3df824113fa1cd43b7839f0152029448d8bbb048a084c4e8831b0272271218dc32713b104e603d807d00ba01fc02d805f02761efc05480a5048227f439a891b1776091410989d1040e24745ed80a7027203f418d435d80f601f402e807f00b6017c09d87bf048227f44fc86e51b4a2fc2179c5bd1d31090621882f3101a09044e6807b00fa017403f805b00be04ec3df80a9014a0c8c122821313a10bce1c989f900f601f402e807f00b6017c09d87bf015202ac1794241872627e403d807d00ba01fc02d805f02761efc05480ab04820bce47d824f8dca1c62120c80d04822744197813b049e0bcc43887df13ba0b8c05389c506ba27847688f2916610d760708c4485e721c43ef813b014a029c598855b0aa627142ee89e0849f0e4c4fc824f13da19a417981db06ba23ec406824113a20ca44ec435d93f202a40558ce10e350bce1c989f9015202ac743880b101a14bc47d89d50e321d34056424f80f601f402e807f00b6017c09d87bf015202ac0f386ad049e2f32120c07b00fa017403f805b00be04ec3df80a9014a3f320f6c4070a4904ee02e807f00be01f402d807b03da3b7405480ab0276076c1208edb0be611744fc869d0c22093e5f08fea848304ec0ed81ed0152029405582f313ba093c4fe865108ba27e4056835d0482081c32484210ce22fc222ec24f0ac50e4e3bd89d8849f)))) (q (q (ReplayFast.packedGroup 6 0x2b3c13586ad14962284643876d163e131c39e87248f3b2a34569850b1a7203e4564877b159e234c3e18a9d049e2b2a362c3291519147679d86c51a9110fe616812e854f154c79d89890b690a1e19f8a8c81f32a3419f8287151a1ddc07c8d390ef62b3c56980e9153a13b43a68acd015a31da143ca8d066a2a3419f8e2882372bd4082c74d159903e654687770ef6041454e8341142a2b3c2768ad3067e28c419a8e290e9a2b34056878715ea1a7c47d8abb01f21e72086c663087e046c726892307121d4408687e104562e3c141851d1f15043608d8e4d124608041448287054e0eec08642a78cc60a9c1418d528f0f2b3456780ad0d3e1e1a3f4c35316da08623f0d00d0c410e2632783888a8b3a8c6678b610cb21bfc2a247df9b260d5a388c5b90b02371a362cbe71dd51b065a983528d63012c230886d10e22c2c47d8697025e1d347eb80ad0e211a5e4cc8e2d1be918ee03388648c372edc775457f86ca120a2bdc5db0d6115be0cc8576892f01dc47443c7812a14a21cdcd150e3a33921c2c09f01363d521b3cac9175229921b2c87b06ad0d8e2228dee862f1c7431e42af862e0342146c0731fb60a1c4bb428581ea323c03c4283986618044f98018829f1d2453c400380061b944b3876c8007322446f814f170a0684182887d06ae1b944d48f0f18ca1d643ab817904e2125c2b781fb000612020a7c5f90dca253c72c829d029e40e2133c74b012f02b404b41ff8db63efc7d641e383c60ddc4a541d982ba1d5a04bc09715d1069e3ab8e4f02ff1aac35481ba82c3310c644414fa09e23e2036c57b0af2167c2c582408027111c2228013012a03d40ff81f700da188c312809b0c7e1b140ec83650509004e22384450026069c59a86510caa053c08e8c570a8614ac1a484150c363ff20a7c4450026069c0688367029e14b40c0857f02c1053e0098447088a10540a7817e834f2e640d34013888e07dc03682ff00260f1c04d81ab035e0efc1b1839b0a9205fc2aa82670d820764115834884cf01cc13386971c9a1e120ffc0950a4201b40d581af0a9101b600c806d055e07620bfc07903fe0bfc1c2801305060a344848e3b0c7624443a8414f81a205fc0a782ff0c362cd229cc72b12262c2c18585391b620d4a3e0c5891522290c16784ff1afa04ac22b87bb1d8a25ac44f85f10dca2eb44538138807f22e401f47bb89fe2f14454888b0756227c45b8457007d1ee608280e88f6f0d741a9439387261faa3dace37025d09160188ad48487090c122827507e10d3e455892b0aee15d44cc834e814b0d6c0dd4081863606ea003c0070149016e02d80808ae7016c2b947b380b6368a026c00700b60132080c00700b60402239c00700b611ca1dbc00700b60eda3d8c00700b631fa1f9c05b000e0fca3d2c00700b621523cdc05b000e3b7a39ec0070e79042e003805b02151e6600388528f2f016c00388fe8d5f016c357479380b621623c7c007196512f6003805b09791e2e02d800717191d9e003805b2011035e003805b01ad0c2e003805b06151d76003805b189d10d6003805b08691d06003805b1e810d3e02d834e8037016c00d473f800e016c3f4472180b6326238bc0070eb91c5602d8d808e1b016c71246e780b6389a34cc05b1edd19c602d896e87e3001c1f8464d800e2c8a1a8c05b000e0d42323c05b000e31522eec0071e910e46003805b0721173e02d8cf08b67001c02d89e282db001c02d816c8b3f001c715459380b6213a2b1c05b000e3d0a2adc0071a3900ce003805b00651566003805b118514e600387c08a5f016c718452580b6395a272c05b11ed134e003805b1b9113360038e968993001c71744a980b6001c66f408580b6001c042448b800e016c78a445f80b6001c6f3445d800e016c6ea445b800e218a218c00709c910960038dca87a3001c02d8dd88023001c0084393800e1e4a1b5c0070f150d76003878e86b7001c58a4357800e016c57c4353800e016c67b431b80b6001c3dd4305800e016c3cd42c1800e016c3da408d800e016c04642a380b61e62134c05b0f6d019e02d80668483016c3d941fb80b62c6a0ddc05b18d1069602d80070f6105de02d8afc82770a8c53541118cc6042636a8908817f13fc2e48cac815735ec54140a98eda340c2588b0114f1020e02d800710820b5c5808999074637d47ae8f810992376404680c3017e206c4548d6706c209c475d404186d60dfc3ad8a84807f001c2628d1b127900f60ae883280770d6c1b0816b032d00c602d80070b1e13e435689390eae249442d8c8904d1001e01d803d000e0e4c4d789a7022227044cd8109137a05dc4d880310d5a3d5c4dc403d80b60c140bb89b1000e00ec4d38ccf0b720e4c22081111382090448d8bbb122a2eb45e9899b007e24d46c489ab1e8e1d5c3ac876d0ee2346c2cd86db1eee262c74a8af7131e3dbc18e81a4807709040dd8912800f090402d89131616246c5dd8915175a2f844cf80a9133601044c78331131610c434d81111382020c01f803b000e00f449a8243048a09d4161881f0ffa07bc0558993061a1cac3d58b1b0eae05e43ac40ab80820d4c4c74041933601044c580ab0481010608489bd0e7201044c3899b12262c2c19384cc808304244de899f086226e40bb89b1007e010439c8d251236076c0f38c39135e0d7424940a9933e) (q (ReplayFast.packedGroup 6 0x130c097874d1db900c6023859701f601fc07c84f90b7a00c4049894d14ba2994533818f038e224444a8d1b18361adc35c885b03f61dc4262857703320d5a049c5bd0b2e26640978093112a24ac03840938b7a1db42cb877b0b7a024c372828e806301fc07c80fb008e1dec018418f94ba2c945324031866a18a42de84f90b2e08cc3b684c50cfe00c40c7828f14d622446d785b2831f165c3ad875704fe1bac0248f7114ca29346d78db71db500c62de8597125624bc44a88bd051e32c44ac8031153d01fe023850b0b2e37a43a7812f031e0844076874b015a2684580807e842303ec3a7812f031e084402385970ef6091452e87c314d509166a7892b1056165c2d68e1506821f0c5074211808e165c52287c30ef6294a0c7ca650a161d3c097818f149a22b46a7892b10560d0c2d68a16831f1d3c6f480ed0e963f6207dc047150e2a3c2cb87c301f504e63f3835681f7142c02381390d8a1d3c4ca87711686165c07d8925107e24ac415812f1bd22a5407683c9010b021452141398b2e13e42de8a8f150e2c944488b89112a216c45b892b0aee17a43ab875b031e09fc26289550ab503ee285875b1bd21d3c1e480ed139501c63a681d8808f03ec03880470ef601c42858de90b9a03e2023c50b1bd203e42de87530e6203a413589f7008e34a45f9896d0489011e3a98e13059e16f427c85971dea03846308e3f1d8a011c06f89211712182413e8379116e099c56c40718ea601c409c877b049d04e607d87530ce604e4119826b057104e63bd80718cba03ec285807101d204e43398a8b136e2d7c3a7889f01f21db46c6842282731974220816717f60c5c32440719b1e1974314844f0ea6142c3398071136e09ac3a78a8b151e2a5407c82f700921ab4495893f1486228406f8f1b0056036c25f40718c52142c2cb873101da2a2c54789b709ee1d3c07c84cf084601c42108c211c8605740ec893f1486037c49580db1e3612fa07dc13901f613a410886978e9e03e433ac5bd0ef61d3411944e986861a5a07dc4e904221d3c07c85bd027203ec33a833f139d19d63bd8a8f152217c41a184f90b2e28344e38a5a8cd31dec3e844e98a1608443a780f909f204e407d85970ea604541278f570ef6381c74442118ea6142c097821109d216f43628d8f1bd113a6790824f2025084609c8d4f1256225428584e9116e227c17186750b2e19cc4cc8b8718e608445304139867e04e207dc3430cd21c243bd80fb0ef604e619c8a4281f7181428585970d2e03ec07c84f90b7a283458c895514b603844488895059e037c42d892b1c7e1db434081388d2f0b8c2cb8673160919a63a987830ea61ee2133c4c50f1d025e1ba845e80b32a643bd805904ce025c1278de91cdd093e1278782899f227c5c48ca30a2a0fd43ae444d9dc61772045c4c506ad016602c832f089901662268059068628f202cca990ef6133c3a78aef01f22aa4133805915ba022c55c44cf899e08e43fb44cf899e099c02c8a5701da19a46aa8ad28cd3295c267826701da2bbc5548ab900b22b742b6808b9a72022c34b44cf899e28f419f8a98899f099c55c8de901f213e402c8add15ca17c42268a6f030e08e4109833b17b22342226ca2115320cfc55480590ef62bbc1338ab9030e28f4025844d12ae118c61c88bb0e961a5a23bc39103750a5e407831b1265099e54c877b1a621e0c1948097099e099c02a8297066a29bc7e5874f14ae0b3c02c8add1f8e28f41338a211552025c4ab8aef0aa611dc07e854b08421ac223bcaef147a025c2a9826714422aa402589571db22c0c0698d490a56160c1f584771961025e3c18f830e621db404b874b0e623e0c3b680970cd20ca45374669958e03e427f82671f060c043a68dde8bb30ffc30944cf9cde34c4267874b06461ed47f7426786822a6202cca9900b220443bd8059158e2034554833f147a0ca4537826701f20d045108457114625ac61c86db20161762267c74f1f95099e02c877b15de2b1c3a58f1c80b3330c5778059099e19a419688130e9e112c39882670edd204e4068aa915de016426786690686288455c86c50d2e2a6445c8335112a2cbc52b44cf95ca37a426746699b722bbc4068aa9147a255c510804b0cd223f461c85d908c610841f58df108f21b6c6894669917620345548aef00b21a5c3348bce8d2f34e45818cb08cd32a643a7832908950166577869715ca19a45f98b030b720162334c697101a2aa454c833f06820ca419a86690f6b1d343a78b031e4d1a5e4068aa915320cfc328826b06820ca4334874d0e9e02b4581876c8cd329bc51e8553025e1ed45c7890b084217644368b0b0d2d03ee33488b101f520463bd8f58901b2a643dcc77b067e1ee2403c2ad1f9d1ffe3a787f7919204ba3f9ce5b037519ce3398335205d016632880588ce7371c817833f0ce51f5e40b83568f3b036c07180a486170c2c39c44d5999e11042ea84d48f1b1cac16982d50c2600443c647258fae0d4a143c1e71725046e07c873315a103e661b870918921e0c14383351c5203e45648c4915a6234c56587090e4a093c08d8aba8e4b312456986c5155a2a743a687248a4b23e45d685251b5a0c6a3c3c6eb06ad1c9607c8ac90d5a1c24566878715ea17cc47c830315751b1662486c514c603e4564850b050e28c45698d390f3a2aec17b8dc7182e) (ReplayFast.packedGroup 6 0x194c61f8413051600242ae8d6b0ef900263298c11024a1b5400484130d92159c487828b05620d1c0c2819f035610ec07580af0b521d420d5c1250ca6104c3118c111faa375c38f8248833f1d3c09383e901d6055406881ab06d10616300808e824f13442464009830a002405741258ca630fc2af855d1d06104c31181db18221a6c22783070d921b5435f8337024e07dc0ea81d3024a327c0cf874f056e3cfc2eb815106d2060c0d8419f915a40941084127866e0c1c3298e83187e15742af84131c12304436a80f50a5a0d240c0819f0d7e1b2414582b109ea03443a8812707660e1a19bc65318220c1c35f86d50d92104c14583371c1203d40cf852d0ea20604158838706260eec3008bee85630ac413243378ca63044183822b0e3a2fba183c65318221d8432982cb987e15743be4211950629045428a7f14ee282c4a88210856f31343298bbf056e304434a871d0e0d0ae65c586430c9207dc31e8ffd0966188a13ec6fd0e4d091e48e88bd020e39b43d2403f97a6041c01f40e58be60392119c5f1180e06543f4413b82760b2c13e8a6706b20d14456877b025e29ac3a782468277296c09d82cb046619743bd8306846704ec13e8a250596282452e804b0eee1dec5378a6b006213b452f8553066a28fc119846308c20fac210852b13120cda09dca5b066a09f4530813b1daa1d3415c423390de30e400288bb025e15941194359866a296a15ccaf514d10a3e1f7860e84fb0cfc52d424789622fca0e2c8b91256346c2f387570eb6109424f85ce810f217c5f28965155a03e456880e1048e2b24394872d09f613f42788dab05e20ddc0438acf04fa0fdc0e2878b0cce28c213ecb8904f907160ed896507d60fdc313824100ce1a6c35f835d10fa2b340e2868f0d22130c462408797ca2ab407080f915a21cb417881db09e20ddc6d584fd09f61ca45d68b8912ca091c56487331ee2246c48e827d0f1607ec12088d917b60fac2868a3106ba1d5c0e1869b0c4e195456586350c66114c043847284fb2ab407087531a72146a123c3fb0e7224545c4851719a2168439c891512362f8461c804c805300a4016824684cf1ad457b8758849f0b3c77c4245811a208a108c737122a24744198237175a20a445e83770dea1bcc36f801d0c9903be0778976831f11f42c68574820f247445e8ec280b72a44725805b020e2a2c0c783430489063e0188a8900b615740838a8b152208440c78a5a848b0b8c0188a8904220d1407b874d152635fc119421180622a243a982e3065a22b4097874d15261da41088bad038d08466ff81d8803b166c00e41078ea617041088107065e2834180812f0b822a4460d84c50ee21e943a780f9119e13fc687807f1169041e0188a8900b615745488a5b031e00c45448343141a296c2e08955183613143b68daf063619ac5478107175a36dc2a08ce30375041e0838835113e1fb43178dba84230b8c1a6824480b700c454482e300b6154c3398211025e0916456832d136d084610882338e9e03e2108c0311512016c2a98a8b0ce615845068a8715220b8c39889530b761f045e58ead113e06d426e84c50f49016e02d88c9025e08442b880f88423016c3ff41c791aa345a0c7c8c9025e1d345148a9104262a4c3e88d190b7219cc46d8549107a370a02dca8700622a24548895506860cb45068a5b059e063c2c1859b0b3a147429486731516034c216805b020e36747d488270fb6085c1d58d95026e0ddc60d805e831f063c07c832d00622a2452d82cf150e392c1a18a0d152225540e38673151626dc216805b1b3a1d347d48925116a085c54983ab0eb610742ad41c78e9e03da0c7c32d0b9905ae0188a88829329440708a1a81f7194421540938c761002023c367157900c6023877b006102163a68baa8063011c018850b010a1b146f4874f01da04bc19688ac810b255402387090b2e13e42de8085069a024c42d87710eda13146d685750aee130c0a4835906ae222434483e10b6617f41b540938062165c49283231cd502162de84f900620c042cb807d010a0c8c52140858b2e142c44884f900620cbc58c407d90b61dc403e876c80ff16f442d8771098a34142bb81990f4901f626285750aee066426187a4808f12bc018c50b00fa1b143a7812f1bd2165c01880ed0ef626dc73583c9137624ac492876f105620fc04240318a16011c018807d0d8a1d2c3a7812f1bd219442cb8753015a01fc23c8f451a5a1dbc49683a311fa29745358c9714d101fe03e86c50e9602b43a7812f0b2e0fac03f88ad08da0d0c49588950a362c047488a0880ff01fc2e286730b72142c023803100fa1b143a580ad1bd219443a984ab0e9e04bc19c86d10c062fec62384470b02056c00c829113422c044a68a5d14d2241c2928c9680ff01f4362874b0e9e26b203ec5bd09f200c42cb807f00fa144c1f580931c3e19a2049cc251d3101f6023803100fe16f427c850b0b2e19443b686db1be21914210807d03a6024c34d8692812716f4262876d0ee213e42cb8d89127e22844958925125e130c42d88bd0aee06641ab87e70126266428a80a7817205a40a540938db618a42de84f90a16253452e8a61196233f42898a6b0b6602d41f680ed0d120dac7868a3e80ff16f427c85971122225442d892b0eae1d6c13f857702d615d424c87710eda131405381990d06))) (q (ReplayFast.packedGroup 6 0x292c2eb811b14f22324244899914c5046e054808f031a16e45698041149625943a68acd0236084648a8bad034a1db20d5c041149602a4569811b122a001453c8bad1592023c0c685b912ca15046718db703761d341b3408f8b72176c25b808f1592041407c80a915a62b440208a4b12ca046c3b8876d122a0a945f08bad19c615046db826903f623cc1ab8daf14c60c941938a31142a19f40f686fa811f176c26d85d7020a2b2c22384b7013e02a42dc80f915a62b444b2808f1faa41541558a9d159e046c103865517da32f448a891b0ee21db451881730326166c5d68bbb054a099c04040a983561d243bc80a90e8a0afa0d5c0410e920c947144105820a2b4c3a4810515a601045258a7905a203e456881ab0e8a2b3437785f91eda2e0c6be89471b5a341436084e28357010453c810515a61d1456680f915a21ccc48d88d9122a217c2fc88ad0bc21bbc4e183cf1f12251c6d6823909162c043f481cb084e3f4a082c041149606ac08d8d05123623641a681050b8e08443a68acd1f12270c111c2a10f49084608285c7023634140208a4b122a2eb46db896503820d5c3a68acd003a10740fd41cf88b617ba082cd7d0209070e262824683830ea45fb41bf84fe212443f88e306f6018c0ba817103821aea020c041159a1d3453c81bf159603e4568831d0e6e244c5858a63014208420e0c51b07f6031a0dfc041159a18a40df8ad3063a0d6453141bf808213aa05bc0b706d5010607c8ad100822aec33f82e312ca073c5648733122a244c5f08bad16162ff41118ad303b2321461881c101de16741998699063a06fc53182d70bfe0c340e18228839f0ef419881ce8453393c03581bb05ae1c5c11d41cf8236244c5858301008228c40e78a9d066606fc13a872d05ee0c3400482131595073e518811b1226073c11482758236244c5fe804115760ccc50a8dc7194d08ee2e18e4f00d61cfa114c0411576259439685010a060dac199811b123a2f6c4898b0b123630e41808abb142a06fc593804b1df23a046508356839f2c2c180804105b2082c1868333037d0706355827b1065053e2e18cd31066167413d873e81df166c3548cd280d71aac1b988328083088c569867f00822a741de8301029e01ac1718daf039e08a43a881c11faa193c619837f05160cc42dc87010c920ae440388c10a9e03bc058836884530ef408d891b11b22b2c1988d191461073e08d8daf122a2eb400e8be10cfe259456481d9190a30c42ce827b03761a641c88b00838303e408d891517c22f4c568867f12ca35f468d83670eda2b2c0bf852f0db620cc13d8fd518622b22020c33101f22b4433f80410e6a24545f08bad04462b4c19b81d907d6160c1ec8d388083053c11480f915a20ef439d891b11b2053c518806b0ea6010468c8aca808303e456883010e76244c5858915175a19947ea800905721b6c37f8649128638f43658d390e0602a4403804105160da20a7c1c1159e0ef4720814e83832b3c1de82e315a619fc0e0406b877a19fc171822315a601ac56781c19c8208ea035c22315a603e456881c1023624545d6801d123623645f0867f00d610841de8965079e2b2c220870117de2a7456481cf03b20d7c6188d390b3a0cc413d8a310376077c1d842238cfe0ef43bc82bf1602053a0e0c42101f22b440e084410efe2b2a0e0c1c11596108407c877f15a1070654e844713d6088c10881c101f22b4421083bd0cfe259439d891512362eb461c8333142a012c249846107d613b424d8acf0ef22b4c0e982751592073c0ec82a91a7207941d881ba84eb07dc7ad4223953a19fc1988a31066603e45688421088a1cec48d8c3904462e6450a804b08c209d406881590ea109d650a80f915a22b4c39d891d17b62f4c171896501a602546228d390bc60712111c333142a012c23084ed16a901ae21083bd07c2111c2228641088218fc111806b04222a7410380f915a20ef40c6873b122a246c489885f177630e45858333142a391402582750576118414c82bd1b2e0a4c26f8acf0e562c2434742298ef22b4a111c0f915a22a74103829104460ab411482b314621cec48d8913177630e458583ed14f237141d082750666285213acd251c8a012c13a846109c213b41f843ed81f22b441bf8369019a0bfc19981db1a4a28521f0cacb040e108431c88d91236046a1e3c4471a110ef618e8a6287632f8407c8ad112ca17cc4ce8f5107d60fbc525835b19020b6c50a88a901fe02f45ee4367959a0e443b643599c2e0b5c1d180f915a225944cc8c410e6e171c2e2891316163d7425e8646866f2b24566815d133907b639b891517ca2eb467181e703760a7c2ee8eb8812707b41e34087942a03e45688965155a10a439b8c5b122a13ec0438b89175a146c06c809282ef37d47be80ff02ed0c1e1678f5c85971bc42fc87a91a323e246be81a10f490ade3c884c885170ec42b5426182aa01d2124c6b703f508ee07c8ad10e6a246c47e8915175a1c244b28acd057e1a7c6d08ceb20723cd40bc8277093a1a62108c3311461074e39b891d17b60ef411d41b18be21ea43cd41ab94f2001448a811a833f34f41a9418584c20b64184412582ea1a62057c03100b100263298c1100121afc36182ca80eb0ac41b44009824a194c6088413051600244bd80af121e061403a86d701d61d1c09383e8830b) (q (ReplayFast.packedGroup 6 0x10342a989890a5603043a787491d9e008c3a6809b077e02745a081a900b5027604d874f13121d24295874d00ee02c402dc5b5092e0a9c132862505fa0da2010c02500ee00846ff805b06760334090809d035a106c78c40cd8aa6092a02dc0211bfe154c012807700b6168c775861b0241016e010805b03ea097c3a78dff0aa6009403b8343046a027c04d841b0bb6151a02dc05b0e9e01042a9874d00f21054153861f0cc60e5a065c0250541016e010874f00821d2402c802500ee37fc2a989891dd6186c0908341004a1d3402d8bab1a0500860108553004a1d3403b80cb20322e64082852b0a52033403985a9031215ec04f826506d20f2c1e140cd819640643a785530e920be2065c553004a2d042a584d71bfe106a010c553004a008406680cf020a336a010c10d0e9e008473c81a91681009603b80e9004a032c093869b025204d4004865108f2188420a840d124604f42a9817d06d205ec7ca8703130214a20bdc129004a032c093869b026a03a43288621124601dc0048479081a04f40be83690e921d3c0aa817a82fb2e3c1df8b3482f7154c06682f8827b1f843918385045d04d63a68135024d04a6093874d025204d60ae82908253049c34d80cb004a03a4004865108f2188420a840d059a0a24100838107161f840be8d48824f1d343a78041072e1dd401280e9026a00240218651019601dc3bd81270aa62e3c371890b022616ac28c85db034606a46f5813d12ed049e07481350ca2009406580770ef6098c20680410eea016400480430e460e141038807045e23043f089770e3a37c4224809d061e04a40938deb02f6060c1b44127824e362209ac0ed00fa1dec03b80cb026a00941a241358e9a032c03e877500b204d43ab892b1a4200941a08a93151e28a433e8a42826b01f43ba858900b101f603e80ed8e9e0102065c3350e92011e02c81d70f05009619c833f01da011c6c780e90cbe154c03b87830196159c619874f068e2634012840d1ee6045c11081f11c6639c208bc0eb0dd1011e3a78117068603b43a6807702760164020815d1b1224ac0238a42824f24ac41b8077027639741574117808203a41a18077027603b402c902f0cbe1d3408b8567024e04d41038a43059e2a4c5458589055e20d42fd87ba826b00241cd8bee822f1e0c076c0e90e9a1dd43a38135015a39d2023c2cf17fe01040238a8b09fe115c44585f3143503a61498a890ef603a40768a9b156a1d34559874f008211ac07dc77700b103b632e877b03f903a63bd80770276192c07d80ed148e0b3c3a782f7145a1d345598ab51e5603a455740ed8e9203b413540fb95561d3455980fb01da2bd455a40fb80ee04ec3a782f70c9628b43a68ab3148e0b3c07d8aaf0be63cac6438ab5022e20ba159c58515110abe1868f0515150a9e25a841e8543016c52140778e9e01da0bec189073901de148832900ed04360be81811a9101de03b8571008101de3a982a100ee0024328832d0652392c19182a70e4608ac20b840d021a1b540758155055d0a9e15086510e9a159c093832d054e0a0c1b18f8b021a08ac3668b3d02b201d203bc0410cea01da03ec74d072d01de3a6804105520c8c3a98d89124a392c180834d00ee40bc2c48a8b09fe01f203bc2a10cae154c15380770c021bfc7c5864112150a9e32b83bb07720c4c1e3802480ef195c67e82a1065e0cb402a855305f60a0c322822b02b20a9c20c807705650a9e1508f3b054e125c159c91700e90ab61568a94827b248c09e8368855b2a4c3ca8a8a855717243e841c78606071a154c74d02b90a86150805900620ca454442a18eee0a66544829380620a463a4805884eb04bc541426788fe11f4052423b8e6e00b40f081e71452099c11d889884cf244c1338c7d1111099e282850706d616f45d2876d15221bdc2458a708477089432d85bd04532e743b641cb83f614da0d5c2190396003c63a400b97a20b5c041800b07a101060208a8c820b154440c40f98e52182c61d40a984b600ea047c0110f9102267cf83fe810f0b541ae404181522b4c0d58acd0082292c07c8ad1020a2b2c0478737122a001453c891316162f840438acf01121bd426283070ede371c531839f064e0c94518867d1592193c1418c4b023e358c0ac80d10a9202642908e08811303e40548ad315a204145658737122a2eb40208a4b035636dc4b28acd003a1074033888504d2208c1208b6d010e2b3c0fd891d117a244c5fe891b17762f8416181af031a02242e38daf006e1dc453185ed033a0c942778a310cfa380c56484550c9e14fc1418aba835f08442e283568357010452580a915a603e45688737122a001470b411b8b8e36cc3b6408b83ce1d0a043c0a915a603e45688737122a2eb472981051596022c2e380a915a6010452580f915a21cdc48a8bad17be3d946db891b177623f44b281fb06ae1bb47968e590ede298c1508325064e28c450a8f1703da39142ef8ac9153a0024043408b81522b4c0208a4b01f22b440828acb0e6e24545d68bdf1b6e247445e891b177625943b684c5011636bc01b810714c60d2c2f68c1d1a720c94120870f153a28c43d68b6d0012380c56481ed009d022e07c80a915a62b4439b84c50082292c48a8bad17be36dc48e88bd12ca022c21881fb0b36179a045cf650115023e0d5808f035e16e40828acb0082) (ReplayFast.packedGroup 6 0x171c2e288d51f121bc43d24165813609d40c4817b01ee17e401080450222032c0b58ba702b313e4076409b8042026c15e40eb81ee068c6be409b915a0c74018404581960cdc074817b0d3600c4133812f066a1aac354815904ea0114010809b0cce22b45808164813703dc30f84150136062445680eb02cb0c740b540eb87462cb204dc0f703060a9c0b281fb1f123414245404584ea00242b3864f0682026c16482a71aa203ac02281211aa630b4579816a808b193c6a88c33068e314400c8727008a1b6c15ecb0102d5026e7268275013607dc456409b84ea026c09088ad063a30b40b5409b8c9e0d0430f82bd0506377404d42bd8012193c6198c5106822e2c456835d022e242204dc64f0506047404d80d10a420c8c166854882b3099c097833500620cdc07480cb0d360d1400485670c9e39341c08341057a30cc1458c510622075403bc15900ee0a0a0eace4d0c9e3e540ea8f3f00f205441b4415997160d7403bc09b02b201dc1b4435d8c02092c69543118c9e035c1538d5104c10af632783410ace0e04004817b0306048415e816b013e0cc406b82c9054e35440868d5302aa03ac012807501a220dc1cf83b301fa0c44684409f8012159c3278341057a193c30f8e4d0012027c7f2901d1715027e04f86ff1182191215ec3811c9a193c1d78385057a01dc1b4815902aa18047aa80791faa132c146434582f60d2407643438426331202dc29d00b50d06206861e84cf05ec1a1803081af195443940cb8062032c199810d059e0c9c0b540cb868a02ac076817b066e03a41a2816b01560b3c08683310312035c3a4812f066a04bc2c486a90d560b3c08682db05b20b5c39681830d3616f40e288d7068224240b282670b9e032c2ba43418c9e0d0206bc337068a05ac16782d9015603ec39680e902f6060c34d81110e9204bc19a86ab0b2e03b42de81c5112a035c289812907d635821acc5bd03890d266bf80f6868b0d141a4831d02190d260bd812f0d5603ec396818305a20b4c16a827501da16242de834904ce15d445388a5116e24bc3b68d0f03490d26097872d045a24943b6885b1e050d160bd834383461de4644813c8683346407b433f97a20d5a19dc3910edd0ce6166870113e50b3617b82cd00310cde30281f1866e057c0f8433782f604f434e80e8866b05ec34f813c865f2b1c097893115710cb636d8166858f17442938d5e858b0b5c16342bf8b920afa0e4c1c90589000616980008653170425c410b885a042a001c69f00050c8e2b68750862715b42ed401f8ada007a187c56d0b5d0c0e2b6848c82b715b4247404182b601020abc15700810bf62d2804085f716a4020415382a6010217cc5a700810bde2ea8040859b174c0204023804611145c542c78e5a1e5a15fc4ff099d00a601486e6800300043c942bd80461f8215dcdfd07e5025e1b980968573135470542af8d46279a155cf8d025d0a9e3338f72831f13e40c742a180561e72080c7a102010a6601787408527161459242919df6060a144cbc303050a065bf818284d70f8c6574145828a00c2132c733197a2fb448a891d0b3a166c5d688bd17be131401b845c84c71604020425f8e6610b44898bfd140e3b9437b86f90e49094607b8d7d02f5092e39382c7026900860108ee0846b0084789416180420582117c021069102ae01080aa8133008404c4221804215ca102c0211aed0806010836e83fb00847fc41f580423ee20f8c0211ef1075e0108c94838f008410241ad804240020d1c021188506260108a3a830700844bc417d80421e120bdc02115d105ae0108a6c827b0084576413b80421df209ac0210f0104be0108af0825300845534127804215a2090c021158904460108ab6821b008452a40fb8042287a07bc02115c503a60108ada80af094419e8056819f0c942a640cd8b12295a065c62d0eb503060a58578815f0fec61440ad975a076204ec0212009011e18288f480632a5c010c0310042011a02cc5c50979011e19f83351da900c60188a8b01820272018c031008e18a40564047952202bc01880cb008e0084060813b025e197c06680590ec60d0c5478a8912aa290c5438a0d07f603840678891104e2fa428b8c59004e1654264836d0fe5033e060813b004204bc5858d6519161042066c16b006300c46ab80ae8197011c010812f115a032c0188d56819702b40608021132a30d2056cde9015a0102060c32d015d02c63a38040815b00c405640af804204bc02388ac806300840978047115a1dd402c803115120cb4010877500b203dc0574047808e2a440588021064634fa057c673015d02c6191874b00422d32057c021136d02b62de89ce80db01b42c38578808f011c3a280470eea1d1c02085bd20c5027609d8021087d01f63a5804080431a5c0104025876e08da010c02500422a2c3a6874f0556010203bc1d50501016e3eb82588043008434b8a8f0d2e016c3a6802100fa1dd402c815d004a351403b81c7152501de34b80251521016e3a6807d0eea016401880250e9e335436940218042016c03b864b0ec602ba03bc05b0ef6016c03b803101f501de02d80210e9e0104012874d00ee04ec5598ab1145a2ad458b88d5175a03ec44e8ab480b70a64010c0210e920cec02c8341019500862a98021081a14ac4c4874d00ee030408880ad00b62ec4636405b8042))))) (q (q (q (ReplayFast.packedGroup 6 0x266216fc00b1601068e27681a285bb1cd448a885f146e322436f83991b361a747b285bd121a2cfa003c4f71b5e001a15cc66117f100b6298899916020e8c2dc802c8567198415c42ad8a060daa14dc7450e920e944d6424f9bea03fc04140a79712029c759839284470dac3ea8357021e093a07cc2a101f20bc20f2c5850121063e39980918b7a13e448a8913123a041c5c488a70b6622f404885130aea131477783d50afd05f637e8bee81af17c439b89151a0a3c047b684cd06ad007e3a2801f006102462ca8090803f02c40be818f0d92007c54485850e6613e448a8b890a26035c22140a789f22e24053402f97c200bc3828b890be63c0426488a905aa0a6428b82e91e0d03f62f986a701f9063e0c783b2814f229c28a80a71da5063e05883a502fa1c2400f8915123a2e2445388bd098a2a245498a8f0566063c14985e7020e0a5a05bc4c517fa2e2427b8bf51d3610dc4548dd106ae1e9416f82dd016e1c843cc8297025a17b207ec1e50c2100be58e8222805b24544898b0b1bea002c07e812b013100ae017802b005a3e4c4a4423b85222522117cbc112c108ae42f8be10f3e23141cc42299ade2942111c705037507e67ae864683e72acc2f98aae8193068411140c589ca0d5c062887b019107360e6821883532f845c488a90c322d1a05bcbfd09ee1f1c72f8fbd087202da0adc4f7000d011e02386fa812b2acc55a87951555007e00f8a430e9229c44648095016216f44db876d0db63efc3a28442810f0b4c043414583c22df208ec1cb0bd903ce00683db02d9025601880b10e92007c2de889912aa290c5478a7107661dc43a283a7122a2f945f08d0311920b448318a9304760cac3828d37045e05e4254401f8eca1d1400f405596f6185a00fc01f0642015429a82f880ab007c5ea80f2803f03cc00f805505f22c4404a85510a56101c17f81f903e604745a8854901a210f40d48312812b015417c80f300621cdc4898bfd1a062a2c36d8da9088610846ac82ac80ab03cc00f817d016214a429684670886356436d8d02803f03cc00f80b102fa1514221401f81e600c40a2801f05f2148c28f831f00aa05f439b891317fa3eec5458659053636a200fc749028a03cc0be80b11f7603d432c838d063e01540ad839d012a007c11587110451056e0ad8405060508be48e88bd122a2f842de8107151e2a4c3b684a91c3628320fcc2ff03f208ba079c745016200c40a2874902fa03cc39d8321123a2f6c45e8941151e2a1c5498a0d14e2340c2f985bd174a1b6c3798fe71c22386c22f86c70d4e28a40f28c9087671ccc01843b183423e721d7cdf704410e962de80b087432e94058439d880e0fa2118c15d01d205ec118878887371a4434786f309010e5e2c7867a872b01f40bd406f8e7a01ba1c5c5410f461eaa1c2c2c90cb60dee72184a71bda09f21b7c5990b2a0df4151884a842f360c3198631042e1d9a1b3c0ed04e90d7e3a6804486731bb43c343379e5a36bc3c3876c866b1db465285e6850716f403e426b87520eac22e424589f201f2113c4ed121a1ccc23786ed19b224542ce859b175a1c5413b875883ef1d3413a41a38b8e17143b587192046396412281c8807f16f42c4803e82cb13fc4b584c517ea3dec75786c082c7246c47e891510be2f84285844f0dbe1dbc64485b90342333c7b485f30d3a183c1cc8b390976089c14e87de82c3293c528821f1491057e327828281d70ea418d40d787d633ba04dcc3d203e3872022c33701d205ec34d809b01d604340af8275008a07dc726813d01ae0c740be40d79c8205aa065c64f02c6187a022c17b008a0cd409e8161025d011619b80cb02f60114088809b01d604340af83390d3603a406b864f0c3e0fac0d1826b046a0592135c64f0c3e30cc6298323056a04d41a4844104d6311c1ae82f70082098a1a4c31d1715068e074869b0c9e187c1f58339034602c427c85131122216c2ba868704d9059609084f71946059444843398b2e1614058812e82bf0114088815902be165c19c415f866e03a404d869b0692193c30f83eb008a04442898891008a044406580ed0b7a13e40b2817a81d703ac13a815f06930cd419cc749025d057e0bd80cb008a03ac13a811102b2057a15ec5b905ee0b342f3860109be092a15ac0230672312a0afc15f044b16f4076415f82ca22d444881110eda1dc426286f31ba6057c63085e90326116a0afc59702be04ba0b2c8890d021db2075c8c901af03ac0be817b01d604f434d833701360cd4097894f01d2035c32a861f1aa2059415a874904ea0e8c0b5822509b10ad61cf80e90caa187c15a8fe509121d240b583a304e90ad60748655056905961cf8655064a10246b5816b072a0e8c130827481d70cdc074809b00621a6c0228111019605ec0758165024213dc074869b0caa187c1f58779025e165c1368681046d05961cf8655091205ac1d182750c3e0594365840907020c420b2c65518660b240768c510b7a32fc39340578592015a075c0eb046a1dc2075c2c901d21a6c32a8c330ede1b6c393816718a1026e0b280ed006209d4022809b02ca05ec07b85f900420444075812f0b2e0cc408681c7108a24b427e84fb0eda1dbc47085c70b8a099e1d28305044221f467a4165869205ea04dc09b04ea06240bd80f7008a04440658165060205642fc8d7d1152) (q (ReplayFast.packedGroup 6 0x22f448d8bbb17ca2f843258a2d20d639dc3a18f7f00961174043811b020e0bb43aa8cc08053007c0148add1f8200bc5264029803e001c0198737122a246c5f08b8917ca30e446c80b700f600a41fd802b00c22b942f88c0b03521cb402680d70b32041a05bc061031d01ee0038033016e018639b891517122f945d68ce300f62f84015806080f71cac03d40b7803e001c39b8913122a2e240198aa90526061c1928a6f1b5e02bc01681f2815f007c6d7897d1f06056c5634033803e295c4a48a450b2e1cdc44983fb015e245448d8913123a041c0ae86b90d6e319c394872d09fa13ec5c488d9161622f464e851b1cda05d43cd81fb0066293c1ab8a231eba18dc51f40a597ea1e92003c007155e113c3848a89003e2ae45238737122a2eb46db854112ba338c0fd881f04822db43d681bb000a29d448e88bd123623645dd8be517c2192c516906b0e8639dc161804f047e0a7c2ee8613028a003c25682cf043a34143cd85c70c99001e00f81bf000e2b747e0802f8c561cdc53d8915175a01c2003c0070e6e24545f28bad171206fc017818e800f06fc227800700531c2439b891517122eb45f28029005f338c0178b6500f601861748736805f1cdc48a872b0e5a0c4a014c01f0e6e247445e891b11b224545f28be112fa2b942f88f01181600a406b88a91972171c01b810709920d2c2cc81ba8053007c682872d059e00bc05b8a6f0cfe14c419381951441001e00f81bf0e6e24545c48bad17ca08cc5b28029000e0c7c671807b115201847ab8df303b22ca462e850f014901ee39485f700f5018600f8bad198e22a423484f900fa0762003c01f046600a439b891517ca2d9448e88bd12262c2c31481bf089e001c7ab81151be63e6c5108a6f1d6222a476583071efa07840f484cd005a0d5c1b78e6c800f007c39b891317fa24547c18315158e018419784c5180a22a40038b4917ea0f7c080843480531cdc48a8be516ca06fc227802901c63d5c0ae889281c71cdc48a8bad19c62f945c48f01053605cc03dc5f500f603e2014c01f0e6e24545f28b6512362eec5c48a3d1f8e3c0414382ed166e32d47478ea501c617d46e885dd005209dc1504233837e1c2405b8f57005f007c396872b0e6e24545f28b8917c200ac189802f15d502de00f8737122a2e2411782cf0e5a1cac48e88bd12260c4c7c18ac70ee22d2405b41bf803e295c4498737003e295c2cb891d117a39b448a8bad0eb6246c46c8b89149a1ae4351815d020e2524384832914923d5c5278c0b0f360c6c72781be81b3038407186b90d6e07ec15087d51e02085441a87ed06120674087406385a61cb403180d90b42038c11982f4864313f426482990376146c44b83cc863f0de42d080e3124108ce1bc85a10466145217acc0d06a108ce44d8895106224ac17a860d0ebd075e00f812109ee03dc2f8812f03063ab4189889f11aa2fd4605831b0466075c444892b118e338c06c83cd037508ce27b85f103060b3c16982d509ca088429e823307ea1c840f38d3317790c4e5f08b89175a3c044548ce301b20b5414c8c1f0a2d0be6280850302890bce1bc8b9518cd051603381bb10ca0d6c1ff814485d32454780829a832b007c39c891b11b224547808be517122f842f880e112fa3db4773851705aa0fd4043836b11ce20144338d9f180e06540e68f51195609fc35e429b8e6624545d68ce317c21b741e681bb09923db416a82990a662df214bc29703ce233417485f70bea0a6a174c887168d0a6e15086b71b4e01ea14bc1e70d720ddc6a04187803e2f945c48be115ba2aa40c38f01003e28f47e388af1c8e2d1c7428f7f1e46129413f82a081170c1c0458a2484531bf403e86cf1ab107ce0768a84814b0b3c5d68be51ea622a401c802709f60292091c01f1572057455781f31ea228b47b1812314e907fe3a68a7a832703b453d418f803e2a62065c0cb188e33ba017cdd3005d05ce33781e71d1d04fe2e286f30ed902e62de87370eda1bcc2628ba5122a229c2c284f91a3e091c7698575020e1ef405c847f0f6d04f62e088691261014e1748a64803f007c3bc8052826f0384167888d0e5e38fc5c88bdb106216542cc851712c607a42ac805101fe04da058c65b1122226c58588310146258c10381db00ad014e029874502f602c40298d6f0279029e27682cf121a11bc6d887cb0e29014e00f8053063a0a6a04ace6d0bce17a414b806308b5014e058813f0326014c55a85bd012a2b9c053831f0625029e2c284f90b7a294c4ba8a6b0e6e26641678915020e1ef470c80a6812b014c0c98ab50b0a19fc0c74053871a1d140c981ff027e0bcc09585bd02e6014c33681150e6e025441c8c891581064e1148321062505ce3b686ed0dd63cbc5f68cbd0ee2064c0b9845a83ff007c14d831d01620be450e8a530e6e24745ed891517120a6c180813f0b7a2cbc5d2876d098a2ad43a28ae705e607fc3798009147222b45528fa50f490be614d801f063a02c417c838d8e8a1d246b7890084531d1409f822900120bca114c3210b7a1d1414d8301074232247b28229098a2a8c46487a5006e2fb2190c5bd0e8a0a6c09f831f83fe1db209fc29b003e0c7409f82f906271d24818413f8536007c18e813f0e8a2b5c1d28c88827f1d243a282f9120222b47f9813e85f30a6c192801e831b06343d242e99ed2) (ReplayFast.packedGroup 6 0x46c025845c81131cdc48a8bad0eb21d5c0bc8ce312262ff45858be517c206ec12085c10f8e021c0448611089a0bc2044c23717960a940f08717029e2fd42c940618e6e24545d687590eae05e46718be517c200ac0308a2f03ce3d8431d8c7a80c31cdc48a8bad0eb21d5c0bc8ce3123a22f44898bfd16162f8403080550c1e078417287290bea15045e5823717ea1cfc152859280c305e425082410b8221843ee80888067007c39b891317fa24545f288ad001e00a43148fc7158e3e0c3b684c50ee200cc15587290be62fd45b480468067007c4be807d15d61a94379801b0e5a0b3c052400f80662a3c00f800f00662b6432d8add059216f4030873680671cdc00f8135006600a448a8bad19c608b448e88bd12262c2c00780cd12ea0c942c485bd0a8229ac26281fb0db239b41ab40cd8592196c036408b8d360dec0ae406d9a062e943b58061923a22f448a8bad1b12162434d8334809b2ff427f85c912d62da45fa84c5008d00ce0c78737003e244c5858aef001e0c945378029060e1b6448e88bd17fa24544538be1059e022c32d897d0c5216f45d28d031332112c36d8033158e33f468580b5009a2aa4708806100da162c2f4817102de2daa030c01f17c21c14030406d85760a8c0dd83570fd61774261814b0c220784036404d803e01345774033974a16f45fe84ff1b5200cc5b480b781e60592019c0e50065022e0078029031e007c577869b064a29bc2de82cf0592196c4be87351a062454489891d0db62f945858bfd117a1c9c36c899909be01345548e110bce006c2c581e908ee1c32026c01f064a29bc003833d1442115c2a28ac6801f00a4007804d003e2e6c56e404d803e2b740ae814d03fd003e0078b9b003e003c0148aef147a3f1c155873500aa1ca43958f9b122a0a1c4538801016e007c51e808b009902de00f84a1092a0fe42ba8aa90b923d5c563408b803e0db43a68a84809b007c0ba897d04d2213448c837c801f00a431480070a161cd400789151236244c48e8be1175a2f945dd8b0b117a00ac02686b90d6e08b404581fb016e289436c83570b1239b205bc6b90e6a24545d6822d0d6e09a441182c30482218440481fb0d46244c585891b17762f945f081e7000208fc4a586d904161d541ab859f0b9616ca026c01f0e6a24545f08be50056244c58586291f8e29bc16786d9115a006c2de86a5094612945a785b2801f0c0401486290e6a24545f08bad17ca00ac026822d0d461ae435b800504d2215c47985bd174a046c5e4400183ce1d0c161823f043a003c00085f71b0e1762026c7350602013445685bd0163070c5d2404d803e3f1c39a891517c22f9401588a7094a22b4542801b0b7a340c5d2872d05aa131402680618e9a2baa026c5bd027e1a0c0b64029803e18a4003850b14ae25245268061147e013411c80b119b21ab439a8915175a1d640bc8f2d123623f45f082270b3636bc06c802904f6364c63d40b1809a01840668239003e28fc526894914ae18a439a8915175a02c43ab875902f2166c06c86e1016d03365298a43003e295c06b8cd3003e033206cc73512262c2c48a8be103f61a6440282d70746028c7ae81850435035e00f804d0592196c0308a3f149a252452b869b02ba1adc13e84df019a16f439a8c67123a22f44cc85eb02e2173a05bc0ed148102c600f801714ad01ee1d18f8103f101be2de8d1a80c3290c192804d803e1cd448a8bad14ae27ec026804f9b1203b2026c01f0552295a019cbfd09fe2f144b58bf512be0a94023402f81da06b2014c3570672203c7604007803e001c09d4027803e04ea00bc07d02b9001e0038031003e001c0888029025204bc2cb810d01d2060c01780f70412075c298801702d60b3c5f184fd09f60364013402f803e001c088802903ea04bc2cb810d01d201340b582cf005e196c0198531009e1ca427e84fb00c204ac0378eed070a081c34d874d0eae0f1413a406f803e03a40978183008a0764495892f1a4220dc45e86151b5e39b40f0822280c3007c094812f0222165c07480fb01c2334444a80b1125601c413a404f803e04bc289826d112a0804495874d038d00ce00f812f0b2e048401984f700dd00be00f8111025e0b3c18f812903ea03a40c48297048a00ba026c129021a005e1928189002e0c9c07d4029800e044400f802901ee113c097810d01d2060c384804d0312013c0b5806100c70cf407d406181d217c40708137004f007c0978597059e24841bb8371063e03a42f8818313de07040178321037619fc0f08027042a20540e8882c809f0434014801f0e12060c09780e9089e03dc0268325031101362f885971642079c4f7804d063e2cdc12081fb101622dc46a87ad103e220401a8e6d1cee031c1ab81b5009d013639682d305aa018c14c8d348053007c097810d00520624192816b059e0c7c19e80fb00663d5c0174033803e04bc2cb8235163e0482017c01f025e165c074804502f6080411882af13b613f42ac402981d2079c00f844f025e165c07481830e1200a4022820103b224ac4978d21112a20ac45e861507ea0ff42cb802f05e214444ed402f8e5a021c6308dd30fe2220c0dc80c680533d5c03e8121057e08a2003c029148e2abc0038a9b0e12048c33f8a89003e2ae45238733122a2eb46718db712ba15040fd88ef103e09040028a75123a))) (q (ReplayFast.packedGroup 6 0x6c42e38dad0eda0214520400180362e5c003850b001e1c245278029007a25b45d6854119c636dc120886103f623bc40f880517ca2f8429887090e6a244c5858001146a017c183832514cd017e5d68ce312da15046db82a3114e00140fd88ef03761f9402f8ec910f2205442f8be10e520964034811b0d4624a4618839b051e19c2034cbad19c625b42a08db70546229c00281fb11de06ec3f2805f1d922f845f28805103e0904430800104361cd448e88bd12262c2c42887d50e5a1ca40d786470f7e0eb418680c3021e14242568e6d17d6183c096875516d5017e2de8d031f56141c2c484c50df6130c6d980c080031cd448e88bd12362eec39481e70cfa000473b8f5112961d0c08d805f0eaa39b201ec00f149e25b43848735122a244c5d680050a8236dc6718a7d03f623bc07685bd1f56162408d85b2805325b47b38abf0e6e24544898bd3175a346c2a08ce3098a00943968737122a2f945e98d1b175a338c2a081bb0e2e0784176872904d223cc262891d117a2f8417c80891862046c3aa855a804b2ff45fa83c08037007c384800f14ae2b9400d803d00d203b400f8735122a246c46c8c0b0be21ea46bf80291b5e0092034c01f15ca1cd448a8be117ca00f43968cb9123623644898c0b0be21ea45858841150a36b4160808d0fd6206c1928a6f0896028c6fa8f89174a015610a80a8805314140144049803e2b943d4835316da0c1443e8aeb1fc235fc0d589c2807b007c5728735122a17c445482cf004b0c94537401b803e003c5728735123617c448a8be517c2295c4be8709000e142c51e8fc7055622b47e587d30946006c3a6802480671ae43ac827b0c2100a600f8be517c217c44be830506a623ac04388a91972167c0f080691689009600f8aeb15ca33043528b7312fa2eec46c819107a600cc3c6400f8052009401e8055000e00a4007803d009208e43568cd90e6a245448d891317c22eb447e8bfd111e2f7c3ac837901161504113826903f62a1c41183250392297438d85df066d022e356875906f22f7c11c850b089e1984159854104d209040fd81bb104621840e48c7b0e361c4c0f085df0db60ce43b883371806067453087170a75015639a8051922a00140c94049804a00a44648193009200a4007803d0e6a24545d68bdf17c22324003850b0d5a15046fe875906f209040fd886100a20294113890d03da0ce42e3826480a31cd448a8be1175a1504003850b089e31ec3a689d68093007c014800f007a1cd448a8bad17be246c47e8be1004a1c24003850b1fae07644478db70b360904033886110fa012456b81630499012639a8f65122a2eb46db8bdf123a22f448d8bbb17c20b7411581e70e8631ec76e84ed0b8e0d5201ec00f004a1cd448a8be110be01f400f8add0e122bac2428607073232244a7829d09820b840d08364804b003c014803d0e6a24545d6822d17be012439a891d117a2454012896903f616242de8d031a4e0ce43858b32807b007c0078709005225f456e87351a0634442de891512261b6c82886ed17ca229c5858bfd15d6014411c803d155232f45f6858b0b0e00dc54c831b0d5e0c940538a6e807b007c314844f052a0ae45378ac7185a00f2028c01f1c4500f65d285bd09fe02dc6d4402b930a29c2012c6b30b22334a00bc20701861fb2007c017001e009407683c900fa00f2012c18f002f007c0078029000e00ac0288add15b2196c16480170a8a022c7b18192802f007c1928a6515ba25a43148abd1ed208dc39b8017122a244c48e8bd310662eb45858bfd1ab622f40128d1b06ee1d5c5e58307008e166c13584c70b7d0146015800f0052033402a80070cb60b24028854501161cdc0038531064a196c285891512262f845d68be51616338c2a08db701ae0b3c6d7830716ca06ec18d85c50eda1b6c67e8d0b016a177445487f507ae183a06bcbad01da3ffa028c3250e6e08ec48a8913123a2eb40028b0b17fa22f467180170eb20de42a081bb00a20364530808914b9014639b8915175a001400b875906f20c9411d81bb123a22f45ed891317fa2c2c11c844f067a014406b80d99b5e0c1c22e831b0b8a1db426385bf01da29da06bc77314121dc42628ca10b25033600f8029001e00ac11c800715de0c9453780cd0e6e245448980d717c2217c585854515520c1c6d7862901b201f400f8f9b15d618443078705027e07841f783f906ae205c43d8259073503661d180a317a206140cf40d7803e003c0158029019a0c94537891512262c2c00f8daf0a6225f431481f3060e2f945f08b0107462f44323800b06361c143528c710375033600f832514de3e0c4cc81f280c3007c5638a6f14423ebc08c8dba80ab1cdc48a8005036d00ae007802b115a064a015c01f001e00a40158aef14721cd448a8be10cfa01f4573402b915a003c014802b00c2001c39b8915175a005c3ab858317ca033402a8c9107d61cac23d82f0819b03b44eb40a59e7a31ea030c01f115a001c0078029147a3f1c03082ab00fa3e6a030c01f0e6a246c5dd891517ca2f844be807d15d61a9400d854515523dfc019c01f12fa0b3c0438a6f10420c9c510804b1b0e09e473b402b801e00a431480070a161cdc48a891b123a2f845d68be5177622f40198ce3002e1d5c3ac817900c200ac2a081bb04d202244768823145e079c33e8e770e86) (q (ReplayFast.packedGroup 6 0x4164096812f059e0d0c679411b8602046a085d02512a229f453b8a270eda1dc42628c1b108e1afc71c8a73058e042c3d240c9801a22b4064807f149e29043a68a5117561cd408e85f917023662064c00d115a0324053805100361cdc48d88d9026b34143a6808b1a32000a064c7370002032408e874d0c0a1c2448a891b123a2eb446c88bd052204b4682812f1b5e070418d88e301da362420585651afe127c35d412f94d20b2c512412d9b6e2b7c5338017883a007400b81ba823b0c0439b811b81da02c62de858901610326384895114fa289c39a8915123624745d68bbb11b222f46db82cb1a0a29fc35f8e3914e6026c52c82131b5e07040f1835703f60fc4273859b1c8a073a04dca7d0e6a246c46c82cb14fe1afc71c8a7317760c0408d8cb70136282c03e804b174a094c064411b86021cd448d8bbb03b61d0c03e80c98b12091c5d2400d801a022202ac051018635f4045400d8002199c164800d00fe015452482370e6e01b403e8baa80ab0034527807f059200043338325147e0324522873300da245448d8913175a210442f88d9161634140e08daf011a0c14160881b10fa1fac02a834d00fa29445d585f913860f3c0778427090231d434686ab1e65015651f8a4f00fe29042488c930746028c6fa867f04e6015206cc21504b503260968000817b01ac07781fa801b0b2400086670192014400680c30e6e246c61c8d7d0eda022c36d86bf02661c9c71c83eb09be00f406c8458801b032402880a500020c9404382cf02360e8c05a83ab075204b401e874d0e66022c0608915123617e409f8d0317ca217c46c86331eda085c0468305001a02f440d887d18ea0bbc1388f3282372e947c4807d0115032600080c9023a199c164811a825b199c741411d829a04746a5895114fa296453f88470e661db468282f301de24542e38bad00ae048e20e81ba823b199c164804f809e1cca064c2c90002199c064811b8e6e045603680ec81930c0416486670e6a245448d800511b229f4682800314fe013e036807c80073e246be80c91385000604480010006048411a810d01d202140c1811504ea1d340bd8201009e24ac4928d21186219f4262876d03c20624379832502d60b3c6ad888906ae1404156404f810a0d7c02741159332001c45640eb8e9a0d12001c003004d015e1c888dd0635005e6d781a50eda1dbc2e280ea80232664003c32502d5000e298800101d2001c00180f7022a01140bd82010022000408680e9010a060c003811b1256249469088370cfa30c44ce818903b60784192816b059e3e0444483d7002e16f46818507098a1bcc11040178cb614c42858545011e005c02b411b8002013c04240118002043407480850306001c285827503fa0b441b88ce7040624ac0f08d21111622b44ce80bd07ae0c9400887c9117e05aa08ac74d0229046642d856f0b650456000800701d2000c07b810d010a09d40028835115a196c1928eed02d6043e10380a2803f007c1ae4101803e3aaa03bc01f00ed03e600f82bc81e7007c19140e5803e0c3a071c01f0495037600f8efc81b3007c2be40d7803e414206ac01f0fdd033600f8f9a8187007c7c140c1803e3f8204ec01f013902de00f9028816b007c22540a9803e40fa053c01f1f95029600f897c8117007c5754089803e04d2043c01f14dd021600f812e80ff007c52b4071803e2882034c01f1571019e00f8aee80a3007c572403d803e2aa2015c01f158d00a600f8adc8037007c51e400f803e2a12001c01f021a04bc3148003008a05ec0108d0306ce17c4168800506e22c046a388d504061ea44e18c0b1b5a07843f440038a1619fc3a6801f0be20434097818304ea0b44002837111aa1ea46058dad06a602341ab87cf1036000c007875903fa080c49589251d8e222c41f8bc702d22f5a007c37105a21ae40078db70b3a24944908c15107e05a44a24003803e04bc086827506e2060c001800f0eb207f4101892b01aa07a469082ba801f1ae4124400386e20b442ce80dd124100060008a4d001e006c00f8ad515b22b7439a800315ae245400281fe8037007c0008add0e12003c56a8a4d12d21cd448a891d175a22f46db801b1b12102c6bf87b3093e159200dc01f00022b7439a80511499000600f813b001e00045488001001e1cd448a8be11742290c00f8a9900361cd448a8bad1b6d006e39a8915175a17c45f08033123623640d880050b8e35f401540018036000401e802880bf1adc2cd8cd2807b1cd448a80050be22f845d68033001e2e8448e88bd1226246c46c88a717ca001c28585b70f52302c6db81b1048209a403382a30376171c01b8daf0f9e2db45a9881b10fa1dc46be825d033a066402f853100d200f4038807f1d921d3410c815d1a8626941ee8451086501fe2828589090615e2038ca59064a289a01ec72d050e00f45eb40698e6a003c48a8be1174217c45d68033000a16dc489891b11b21ea46058db70362171c01b8daf04822db448e88bd0e1222a4043807100d208e40e68d43084e0472034cba10e1203b403440718b1201fa034c241010e12444eb83271efe1934505405f9afa1dc448e88bd0e12091c2f685890396357c3fc403d83ce0f945b9829f07ae0d6a014c001001e1cd448a8be117422eb400d80291c9e16740388a40805317c439a891517c22eb4019891b11b2) (ReplayFast.packedGroup 6 0x2242b385bd010a16240868011115a003413a817b008a0e046818d270db61bcc37a88b70ee2007409083b51d7e0b3c3d2401d873e00242b3864f186633f45f784f3051a01e400e880706d205540a88f3e803b0c040c6815e802316f40868085064a05ac45f82cf04ea0044090874d02f601141da8d02802f00140188005002e00bc088807d008a03b400cc10d010a07f40708062802f00140188005000600bc192807d02d6011400b823513320d9a00bc0010ace0a9c17d80850c9e30cc1a382cd0032054c1318c5301da14b406981fc800b001404440118ace0e043278c330e9a0c0c1458363002e1c7418840058e120014052807f002216f400e80691a3e161439b80e1012201c405c834d11921dc419580b4803b001400885bd0002000c32787371236244c61c8b0b17fa2e943b686db003a008402e802a80430024021801b007a159c3278c3317de3f546288421051a01e467c862307d6124c0388555037a03c40898140803b0e7c2b3864f064a02d41c08017067a018200bc567054e01cc3278cfd0e9a342c1304011800a00040018011003a1cdc327801700d236b4010813d005500860168325010d004600280030e6e244c5858011003b22b400b40118002159c32782a7064a01f417d8087002200ac616801781da003a008cc33068e0b3400c815304c603b41f38943001d001600186290e120014003c0150e6d00160768011000e22b400080030c9e18a438489fb14ea02dc4a887371126003448e8025002a1a6c00288bd01f2057c08f83270131004600380010006193c2b380090e6e24545d6800d00220e040768d890d36027c1a08e4d18660a2c62881d500ed00562c4891d117a2f6c5e985bd007e1db426281071cda1f640238211038900460008003000e00344568737123a22f44898bfd12362eec48a8bad0012193c3848a2713f625445398db7000a29fc180801d083a02c40fd881f0022409453b872304221dc42628207006e067472487af0bd90046327815f06320ad408f82f71ac6152470480410a420342006c38912463952003c00300021cdc164864f00da01f40768737122a2eb40068a411c9e0c94003400d922a2f945b383250009001e39b8915175a08ec0028a41147e29446d68b0100d6007423b4005922a001452c801114fd000e003800d115a000c0868111010a165c0c480f703ee05ec02280210f121dbc495892d112a235c4708eb31e1e34146be829d0b8e1e941d782cf1cc1000e003800d00062a24456818f002e29c2001c00d115a1cdc48d88d90006029c02881350035000e003800d115a005439b891517122f4c00086050e12165c44987c5006a000c11281c4800724545d685970eb609fc5c487c517ca18143848db700ae000c56f8a35025a0c9c0bf8a1901c20adc6e64003922a2e245d685970eb60b9c6db827f123a22f473681070c0a000c02780bb0091000e48a8bad1b6e165c3ad827f123a22f47368b890f8a0c04001851b064e016a001c91b11b2181425180030f65016e48d88d901c205241658a04806b1cdc48a8bad0b2e1d6c449827f123a22f4736810717121f1448d88d9177622b4513867914820b2c6db87b309463ec4289851b0e520384175803508b500565588a75145a1cd448d88d9059635c2006c007001a044407580850b2e03dc08680010cce09d40e382d106e20054495892d1242076c47080db1b5a34145da817b004217e46bf8f891cc2099a02bc7090cfe1ecc25181590a2500360068088802f1cdc5218915175a165c3ad891d117a39b40838b890f8a217c1a682e715221d345498ff50bf21bbc6bf8016801b003400086670e6e015c028874d011635fc076405785920452027c915175a1e242cb875b04fe247445e8e6d020e2e243e2885f0fc60b9c09680490bf21bbc7c480179cca004400b87a509f621e414e8c7480931f142cb87b314d2128c7d881c10a36038422d402594ea003c1948a76801b001c00680251292291c03f8a4f1482294439b8597112624545e981c500d61aa45d685c51c9e117c7c44025847200940a68051011603042fc8737122a246c42f88d91b5a251c5808048804b02dc007895114fa29fc39b81071236004410888d90b8a000a006c2c90002199c003800d009e01fa006c67f0e1200940a6800d00d1009633f870914ea003639b81e500f9001e006810d000e22b40758274800f022407b8007004a04843a6821f02f50096003834d01ee060c042850b0a620c940b5874d02f601140108d030bf20b3c6828daf1f12015c1d482c1002e24ac496882b11162384764868f00b609bc1bb82ec802f36dc00e8122802324545d68db7002d001e13a801100422c04003401185060042006c0c90e6e00344568001021600943a68054804b003445680c90236000439b810b0e121d3424381610e6e244c48d88d9004a341408e812f05960a246d78f8f0a722b02012c915175a36dc48e88bd12262ff448d8bbb12da3d9c5508abf15be28d42628e0f083a08440dd81fb004a00dc0ce8717103e17b429f81dd08aa39da097c11d059625c45518ac1085a0b1c2e0856304bd047651b821f145d046e000800d115a032439b810b08261994099811b023a28fc11d8a4f1492288c5d5830a823b000420986650266003445680c90e6e042c4898b0b1236236448a8bad02360a440768d03007e)))) (q (q (ReplayFast.packedGroup 6 0x1e407a8e9f06620bec2968529081a0ccc0ab812701a2150c1a440118c9e00dc1c4819b02f9002e013800b002a05746698735122a2eb43ac817915262f844478a7106e62a3c2a0813f1b5a00940dd400b8e1200540ae8739122a2f845d688330022010400a815d19a60dcc00a815d0e6a24545f0888f12262c2c0bc80030c52011c0058a65202a36bc37986f50b363b6a005c3730e6a24545f081790be619dc6d6813f03760e440054047808629a2008c15d111e07643ac817914fe29ec2f986770021005600a8026800f18a4003401580fa1c2439a80030c520052021c2d700f500ce0198026806f38f40004033811200040018659008e01041998737122a244c48e8bad16162ff45ed894100a200cc01b80430662016400c805505ae406c5608fdf1efa0e440d340598cb21bf41c48e550d7e04cc40380b319d2119407140438e6e010c02ac05b00310146000804700060104199865908823d5c02881670662192418b8b8a80a31cdc4898b0b122a2eb400181d902ba02dc5948df500a2040c01640518f122842027c3490001011e00080030cb2002402083330a8a1cdc489891d16162ff45ed8941006600dc021805b0002000c00480410a8a0ccc39b891d17b6250432c891316162ff40198043006e22f448d8bbb122a2eb4384844f0c5229943b986e11fbe150472784c50c9a07ec5f584c7100a207c29f82c3066204c47018a2480871cdc4898b0b122a2eb455e8a61041e1b846d685411c9e0e8c7ae81fb067d00de5048c2d142500ce505902514b229dc3b68ca71b761b6c2108ff7126d00460108a7b00661a62001c0890006003c00080510662006c04e89131616028406780868007004401b8002807f08bc4ae40378e6e2f4c5d283a300822534024403582120002005c76f1602117c0358a68800700040018735008240d448e8bdb06620044199800a804b025c19d40038006005e39a891d17b62f4c01f87d90091000e01380030e6a244c5858915175a00443848041002e25b4558900f14ce393c6d688930b8a0b5c5808f5d063605fc02340178002004402083310e6a24745ed80170017250403e87351226251c5858915175a393c005401780220104298812b00fa1cd44a38915175a393c6d68d0506ae005c4a680bd14d1005e4898b0b122a0e8c16f400b9b5a34141ab87e7102e02f401280a114d1000e39a800300a624745ed8bd312820122001c00300a61cd448e88bd17b624545d680110016005c4a08a19154200d45708e2117723d9402c84d2806b1cd44898011002e36b448a8bad1c9e2c2c42087090082403c53385c505ae0e8c5808f5d04e6011c07787be802f000c00580530a161cd448e8bdb12262c2c48a8531002218144a080570082013c00b87b100421cd44a3891d17b6246c61c8bbb122a2eb47278dad1a0a0d5c18d87e70f9a1ff440b8d93017a2074012804b1c92039c106803500ca0dcc20185e518cd00d601081ef1ced00964898b0b122a21045d68cd7144a065c16b83a301460d8413980d8802f28ac0508a5c8023000c0088735004a000453e902517e62a04198810a8023004439a8021123623645e98951016e07142de800114fa0cc401b40118006008439a8bd312a2010c53e800b14e600447c4823c8023014c5058735123623f448a8bad12a229f40088a8109da2fcc0d180351e2e171c02581d3002d014e1998000806b1b947784011800229f439a8d05123a2f6c48d8bbb0e120cc4513809b0096296400e82530426090a005c00108261a84082805d08ea0a12001c003031e00d4001c00b000600a402887351226245445385f1123623643d4802b001e0044028894717fa00a42f880a50186015410f807d09fe36a47b68439085e0312001c00b0082000c0298a7a80b71cdc5868d0c80070104005805b206a1cdc48a8bad0dc2246c46c82810005013e5048083042a028a017c0211bc604946e0400b8a62013c005806100c61cd448a8be11742244c585891b11b200bc56a8a3301422992017cbad0dc200bc533900f00be393c6d682d71eba1714040402f975a00ba031c0010e6a24545f08ba1123a22f45ed891b11b2037453e8a59144e29ec38481c11e22017c6d78d050f360c6c2ce887f18ce05c40ba8a710666282c62280c680170294028800f0052021c05a85f105ae070439a8915122621045858ba50ede2f447c48dad014637d404682c1001605dc40d87eb095a00ec7638b7c80c3015c01a405d85fa103a02dca7d12a2296453d85f10e6a245448d8bd317c22eb446c80330f5236bc3cd859d03b201bc03e404f809e003c067818e80af0cc4000404f808200d2024c021008716241ac4041863a000201bca27059608f201aca9112aa2a3c5388733122a246c5d688d9005f1b84001402185c6000200ec0370b610066530832914bd005e7b283571ca607ea008c5d1074e1dc2006c58f19ba1d5a000c001004d001669380ec80072eb47278dad036100060448017000a004408884f90b7a02142c4810d0006000400c800d02f6011400e87891a0624fc16982d5124a1bcc37a847f0442216c3b881991da5006600280110222005c086800300320c940b582cf0e9a007627c85bd010a05ec0228d03072e1a2449f401989f216f40428589021a18a43848275038e2e9442289250eda046434080188023001400b80010006) (q (ReplayFast.packedGroup 5 0x1d3400180170b7a0104102401d8006001c00580e905262254024401b8006094200bc0ed0082005a00ccc2d0241005e001827502d60e8c07b807d1f1205ea008c07d03e1002e0018182800f000c0424005805a00d2001c017000a01a40528003069a1d34014808a800b005c0c78017001e00ac0438005000e002401e850b00e2029430280570036012c00880670e76246c48e88fd18722f6c796801d0016022c06b8c89028e2ecc18d885d0aad0046001805700220024007864f0ace1d3401b8079002600b404f80190c3a049c295402b802e00aa003c007002e010a009c0110c9e00dc2b38079005a00ec0208057009e008c158801302aa00e200bc017000d00a605c8006800b00140c78007000a002c066808b00ae006c0208087000a00a40078071014a340c39a85bd174a04fc48a8913123a2f8445388bd1c3603f437a83ab06a612a416281df0b3e2222021c00b0182340a002c00b02ba000c3998005122900060498000804300840e2403f80420d3a009c013000100ee74f800080730e1c0004033871e0002016c0f50001006617f800080230dfc000400f80a60222005c74d0005001e0768003804e000c005801101e6001c001800b00320044045800f005a021c05a818f05ae029402b8015003601a439a8915122621045858bd116023d747c080a31bea0b041ab820b0fd6133401d868b111100b6003802b8082063a00cc007031e001c0058003001e01040438c2d16020cb4015400b800e063c003800b001e000c03480290e6e244c6d68041010e00b4057400b800e003c001800b007a00645d2803300020084014873512262f443b787711616246c5dd891510be2f8438480a50c52030c6d68bcb00fa022c066892707221bd430883eb07f20fbc3fd808d060a0d5c640880910fa01c41cd825504ae0fc40f5836b1c8a093c10e4033800e1cd44898b0b122a2104384800f000618a46d68041010e02d416b8b01008637d45e88f5d0d0a04e401d40258376117c19d4019808202d2005c007001e000c0208087133216e466780c2800f0224013800300161c24003400b8e6a009400c8cd30016000c4898b0b016e010406a80a31602081c36d8bee80331cd44898b0b122a21045c48025000600cc00580110c9e1a6c30f83eb0072011c63383750082014401f80a900323f7c0bf83a31bea0b5c34287e50075014600080410c9e187c80886d100ae30cc1a480230196314400f810105ee098a023d0490eaa010406a83a316020b5c48f40398e6a24545d6895114ea29fc05b80390d56008439a89151712319c092851a804b000c019800b002a004407940158002159c1c7864f006e) (ReplayFast.packedGroup 4 0x408880050b1e13e400b8f5702f608041cb85bd1a060b6c16c89390dea1bcc23f8daf0441002600180070016003c0f880e90d6e1ae4351816b00020444002858f09f2005c31487090b7a007401f8129112a3d5c0908009009a0d34492802e802336246068292800b000c0188007000600040028003000e002c00081110b2e01040b5805301f6004409082351d262ffc01040118006010400b816b08821964076827510062c02004c00302d630b413a400583ea03a408882af0729000600180310006005c00080090c9e00142b38033007601040b5803700f2005402980fb0022048409380bf0a522f1413a8181073e1d3403a4011802e0004004864f000a159c019803b0082005402b803700f230cc011804f18a2045c00f86bf002603ca000c0890016001c0018001001e05ac074874d02f6011410080ed0b7a3624681892b124a1bcc37a8d2110b636bc3b88353058a222c2cf80570312077c618400f80820222000c089000609d4020816b117e00640018007001614c400780fb02d609d41d180ab01d2142c00b801100fa05ec100800102520e2c00d892b1a4220dc445899d0f4e06141eb80ff011d006e00386e11c9e002c1d18bd11b5e0092000c003000e05ac2a8847100022e8c2c180ac8023000c0084017800600c400b85bd0036))) (q (ReplayFast.packedGroup 2 0x66a004c003000e005c0028001022203b403e804104ea01140b583a30f121dbc49586db106e043c5f740058006001c0058001046a003c090800902d60444002858f09f203a43848bc5003a0afc69383b107523a4c45b80948017001c0018009000a03a4000811100160044094400b800e000c004800f02d6) (q (ReplayFast.packedGroup 1 0x3942de800b01be1e240068d2701a624ac0a188b7112a17a457f81b307d633bc09986d501e60e0c0c5400b8006005c002864f006e01141c4817d0e9a) (ReplayFast.packedGroup 0 0x4e000c0188003000e00040888597002e0014327800909f2)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok2458864 : (runProg 6 (evenMask 217) (s2458864,get4 s2458864 0) p2458864).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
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
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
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
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z899 := (m.upC 18 0 [19, 16, 22] (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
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
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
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
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1458 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1469 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1470 := (m.upC 28 1 [30, 12, 60] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1631 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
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
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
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
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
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
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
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
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2305 := (m.upC 44 1 [45, 46, 60] (by decide))
  have Z2312 := (m.upC 44 1 [45, 60, 12] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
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
  have Z2583 := (m.upC 49 1 [51, 33, 17] (by decide))
  have Z2586 := (m.upC 49 1 [53, 33, 17] (by decide))
  have Z2588 := (m.lowC 49 1 [48, 51, 53, 57, 33] (by decide))
  have Z2589 := (m.lowC 49 1 [48, 51, 53, 57, 17] (by decide))
  have Z2591 := (m.lowC 49 1 [48, 51, 57, 33, 17] (by decide))
  have Z2592 := (m.lowC 49 1 [48, 53, 57, 33, 17] (by decide))
  have Z2593 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2698 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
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
  have Z2728 := (m.upC 52 1 [53, 54, 60] (by decide))
  have Z2735 := (m.upC 52 1 [53, 60, 20] (by decide))
  have Z2749 := (m.lowC 52 1 [53, 54, 48, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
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
  have Z2780 := (m.upC 53 1 [52, 55, 49] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2784 := (m.upC 53 1 [52, 49, 61] (by decide))
  have Z2785 := (m.upC 53 1 [52, 49, 37] (by decide))
  have Z2786 := (m.upC 53 1 [52, 49, 21] (by decide))
  have Z2790 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2791 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2792 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2796 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2797 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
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
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3148 := (m.upC 60 1 [56, 52, 44] (by decide))
  have Z3149 := (m.upC 60 1 [56, 52, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3155 := (m.lowC 60 1 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3187 := (m.upC 61 1 [60, 63, 45] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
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
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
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
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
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
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3697 := (m.bitC 40 0 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3881 := (m.conC 6 (by decide))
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
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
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
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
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
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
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
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4125 := (m.pairC 42 0 49 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h32 h44 h48 h52 h58 h59 h61 h63 h92 h112 h122 h125 h128 h191
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u128 := posOk (f:=f) (i:=128) ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mpr h128)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u28 := (R u92 Z1375 92)
  have u57 := Z2912
  have u121 := Z2913
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u63 Z3211 63)
  have u64 := (R u128 Z3264 128)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2458864 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3495,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z892,Z4011,Z892,Z892⟩,Z1716,(R u57 Z2506 57)⟩,⟨⟨(R u7 Z292 7),Z3690,(R u7 Z292 7),(R u7 Z292 7)⟩,⟨(R u70 Z1089 70),Z4086,(R u70 Z1089 70),(R u70 Z1089 70)⟩,(R Z1874 u5 5),Z2701⟩,⟨⟨Z478,Z3831,Z478,Z478⟩,Z1322,(R u57 Z2078 57),Z2839⟩,⟨⟨(R u70 Z668 70),Z3940,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1509,(R Z2324 u105 105),(R u128 (R (R Z3313 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3547,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z928,Z4030,Z928,Z928⟩,Z1746,(R (R Z2589 u113 113) u122 122)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3719,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,⟨(R u7 Z1127 7),Z4107,(R u7 Z1127 7),(R u7 Z1127 7)⟩,(R u6 Z1923 6),Z2756⟩,⟨⟨Z521,Z3866,Z521,Z521⟩,(R u92 Z1404 92),Z2158,(R u128 Z2893 128)⟩,⟨⟨(R u7 Z706 7),Z3956,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1546,Z2348,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3591,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,⟨(R Z974 u52 52),Z4049,(R Z974 u52 52),(R Z974 u52 52)⟩,Z1780,Z2639⟩,⟨⟨(R u1 Z382 1),Z3767,(R u1 Z382 1),(R u1 Z382 1)⟩,⟨(R Z1184 u32 32),Z4127,(R Z1184 u32 32),(R Z1184 u32 32)⟩,(R u7 Z1973 7),Z2782⟩,⟨⟨Z575,Z3903,Z575,Z575⟩,(R u92 Z1420 92),Z2203,(R u128 (R u92 Z3097 92) 128)⟩,⟨⟨Z792,Z3975,Z792,Z792⟩,(R Z1584 u127 127),(R u63 (R u48 Z2388 48) 63),Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3635,(R u6 Z261 6),(R u6 Z261 6)⟩,⟨Z1043,Z4067,Z1043,Z1043⟩,(R (R Z1824 u44 44) u52 52),Z2683⟩,⟨⟨Z437,Z3806,Z437,Z437⟩,⟨Z1237,Z4154,Z1237,Z1237⟩,(R u48 Z2016 48),Z2809⟩,⟨⟨(R Z630 u69 69),Z3919,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1454 u61 61),Z2265,(R u128 (R u125 Z3186 125) 128)⟩,⟨⟨Z854,Z3993,Z854,Z854⟩,(R u1 Z1659 1),(R u48 Z2439 48),Z3437⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3505,(R u1 Z11 1),(R u1 Z11 1)⟩,⟨Z899,Z4017,Z899,Z899⟩,Z1722,Z2548⟩,⟨⟨(R u7 Z296 7),Z3699,(R u7 Z296 7),(R u7 Z296 7)⟩,⟨(R u70 Z1100 70),(R Z4091 u32 32),(R u70 Z1100 70),(R u70 Z1100 70)⟩,(R Z1900 u69 69),Z2712⟩,⟨⟨Z490,Z3837,Z490,Z490⟩,(R (R Z1344 u28 28) u59 59),Z2086,Z2859⟩,⟨⟨(R u70 Z679 70),Z3944,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1514,(R u48 Z2332 48),Z3318⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3564,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,⟨Z937,(R Z4035 u32 32),Z937,Z937⟩,Z1751,Z2594⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3735,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,⟨(R u71 Z1144 71),Z4111,(R u71 Z1144 71),(R u71 Z1144 71)⟩,(R u70 Z1938 70),Z2761⟩,⟨⟨Z526,Z3875,Z526,Z526⟩,(R u92 Z1408 92),(R (R Z2166 u105 105) u122 122),(R u57 Z2926 57)⟩,⟨⟨(R u71 Z727 71),Z3960,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u63 Z1552 63),Z2362,Z3351⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3598,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,⟨Z980,Z4053,Z980,Z980⟩,Z1794,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z391,Z3776,Z391,Z391⟩,⟨Z1207,Z4133,Z1207,Z1207⟩,(R u7 Z1978 7),Z2790⟩,⟨⟨Z599,Z3907,Z599,Z599⟩,(R u92 Z1426 92),(R (R Z2219 u105 105) u123 123),(R u125 (R u121 Z3138 121) 125)⟩,⟨⟨(R u1 Z802 1),Z3981,(R u1 Z802 1),(R u1 Z802 1)⟩,(R u128 Z1617 128),(R u63 Z2394 63),Z3410⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3645,(R u70 Z271 70),(R u70 Z271 70)⟩,⟨(R Z1055 u69 69),Z4072,(R Z1055 u69 69),(R Z1055 u69 69)⟩,Z1828,Z2687⟩,⟨⟨Z453,Z3816,Z453,Z453⟩,⟨Z1277,Z4159,Z1277,Z1277⟩,Z2023,Z2813⟩,⟨⟨(R u6 Z638 6),Z3925,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1475 u89 89),(R Z2274 u112 112),(R u128 Z3198 128)⟩,⟨⟨Z863,Z3997,Z863,Z863⟩,(R (R Z1687 u105 105) u113 113),(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3445⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3514,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z905,Z4021,Z905,Z905⟩,Z1731,(R (R Z2563 u52 52) u58 58)⟩,⟨⟨(R u71 Z302 71),Z3707,(R u71 Z302 71),(R u71 Z302 71)⟩,⟨Z1110,(R Z4096 u32 32),Z1110,Z1110⟩,Z1905,(R Z2725 u61 61)⟩,⟨⟨Z500,Z3854,Z500,Z500⟩,(R Z1348 u59 59),Z2126,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u7 Z691 7),Z3948,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1519,Z2337,Z3322⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3570,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,⟨Z947,Z4039,Z947,Z947⟩,Z1763,(R (R Z2615 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3749,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,⟨(R u71 Z1152 71),Z4117,(R u71 Z1152 71),(R u71 Z1152 71)⟩,(R u70 Z1949 70),Z2766⟩,⟨⟨Z532,Z3879,Z532,Z532⟩,(R u92 Z1412 92),Z2170,Z3052⟩,⟨⟨Z735,Z3967,Z735,Z735⟩,Z1562,(R Z2377 u112 112),Z3373⟩⟩,⟨⟨⟨Z164,Z3608,Z164,Z164⟩,⟨Z1000,Z4058,Z1000,Z1000⟩,Z1800,Z2675⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3783,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,⟨(R u57 Z1223 57),Z4137,(R u57 Z1223 57),(R u57 Z1223 57)⟩,(R u71 Z1997 71),Z2797⟩,⟨⟨Z609,Z3911,Z609,Z609⟩,Z1430,Z2251,(R (R u125 Z3155 125) u127 127)⟩,⟨⟨Z814,Z3985,Z814,Z814⟩,(R u128 (R u92 Z1631 92) 128),(R u63 Z2401 63),Z3417⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3654,(R u70 Z276 70),(R u70 Z276 70)⟩,⟨(R u6 Z1065 6),(R Z4077 u32 32),(R u6 Z1065 6),(R u6 Z1065 6)⟩,Z1847,Z2691⟩,⟨⟨Z460,Z3823,Z460,Z460⟩,⟨(R (R Z1293 u28 28) u58 58),Z4165,(R (R Z1293 u28 28) u58 58),(R (R Z1293 u28 28) u58 58)⟩,Z2043,Z2819⟩,⟨⟨(R u6 Z647 6),Z3929,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1488,Z2280,(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z875,Z4003,Z875,Z875⟩,Z1698,(R u57 Z2490 57),Z3471⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3522,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z919,Z4026,Z919,Z919⟩,Z1742,Z2579⟩,⟨⟨(R u71 Z310 71),Z3713,(R u71 Z310 71),(R u71 Z310 71)⟩,⟨(R u7 Z1120 7),(R Z4100 u32 32),(R u7 Z1120 7),(R u7 Z1120 7)⟩,(R u6 Z1915 6),(R Z2749 u113 113)⟩,⟨⟨Z512,Z3861,Z512,Z512⟩,Z1365,(R Z2142 u58 58),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u7 Z700 7),Z3952,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1526,(R u48 Z2342 48),Z3327⟩⟩,⟨⟨⟨Z88,Z3577,Z88,Z88⟩,⟨Z951,Z4044,Z951,Z951⟩,Z1774,(R Z2620 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3760,(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z1158,Z4121,Z1158,Z1158⟩,(R u7 Z1965 7),Z2771⟩,⟨⟨(R (R Z552 u28 28) u44 44),Z3897,(R (R Z552 u28 28) u44 44),(R (R Z552 u28 28) u44 44)⟩,(R u92 Z1416 92),(R (R Z2191 u44 44) u59 59),(R (R (R (R (R Z3076 u28 28) u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R Z760 u32 32),Z3971,(R Z760 u32 32),(R Z760 u32 32)⟩,Z1571,Z2382,Z3380⟩⟩,⟨⟨⟨Z190,Z3613,Z190,Z190⟩,⟨(R Z1025 u5 5),Z4063,(R Z1025 u5 5),(R Z1025 u5 5)⟩,(R (R Z1820 u44 44) u52 52),Z2679⟩,⟨⟨Z428,Z3789,Z428,Z428⟩,⟨(R u57 Z1231 57),Z4149,(R u57 Z1231 57),(R u57 Z1231 57)⟩,(R u71 Z2003 71),Z2804⟩,⟨⟨Z618,Z3915,Z618,Z618⟩,Z1440,Z2258,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R (R Z840 u89 89) u113 113),(R Z3989 u32 32),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u1 Z1650 1),(R (R Z2431 u112 112) u127 127),Z3427⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3661,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,⟨(R u6 Z1073 6),Z4081,(R u6 Z1073 6),(R u6 Z1073 6)⟩,Z1851,Z2696⟩,⟨⟨Z469,Z3827,Z469,Z469⟩,(R u92 Z1307 92),(R u57 Z2070 57),(R u63 Z2824 63)⟩,⟨⟨(R u6 Z653 6),Z3933,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1500,(R Z2300 u61 61),(R u128 Z3305 128)⟩,⟨⟨Z882,Z4007,Z882,Z882⟩,Z1705,(R u57 Z2499 57),Z3486⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3498,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨Z894,Z4012,Z894,Z894⟩,Z1718,Z2511⟩,⟨⟨(R u7 Z293 7),Z3691,(R u7 Z293 7),(R u7 Z293 7)⟩,⟨(R u70 Z1091 70),Z4087,(R u70 Z1091 70),(R u70 Z1091 70)⟩,(R Z1875 u5 5),Z2703⟩,⟨⟨Z480,Z3832,Z480,Z480⟩,Z1333,(R u57 Z2080 57),(R Z2853 u127 127)⟩,⟨⟨(R u70 Z673 70),Z3941,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1510,Z2329,(R u128 (R (R Z3314 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R u65 Z33 65),Z3550,(R u65 Z33 65),(R u65 Z33 65)⟩,⟨Z931,Z4032,Z931,Z931⟩,Z1747,(R (R Z2591 u113 113) u122 122)⟩,⟨⟨Z315,Z3721,Z315,Z315⟩,⟨(R u7 Z1129 7),Z4108,(R u7 Z1129 7),(R u7 Z1129 7)⟩,(R u6 Z1924 6),Z2758⟩,⟨⟨Z522,Z3868,Z522,Z522⟩,(R u92 Z1405 92),Z2161,(R u128 Z2896 128)⟩,⟨⟨(R u71 Z721 71),Z3957,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u63 Z1547 63),Z2354,Z3337⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3593,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,⟨(R (R Z975 u28 28) u52 52),(R Z4050 u32 32),(R (R Z975 u28 28) u52 52),(R (R Z975 u28 28) u52 52)⟩,Z1783,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨(R u1 Z383 1),Z3769,(R u1 Z383 1),(R u1 Z383 1)⟩,⟨(R Z1187 u32 32),Z4128,(R Z1187 u32 32),(R Z1187 u32 32)⟩,(R u7 Z1974 7),Z2784⟩,⟨⟨Z580,Z3904,Z580,Z580⟩,(R u92 Z1421 92),Z2205,(R u92 Z3098 92)⟩,⟨⟨(R u1 Z795 1),Z3976,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1585 u127 127),(R u48 Z2389 48),Z3388⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3639,(R u6 Z262 6),(R u6 Z262 6)⟩,⟨(R Z1051 u69 69),Z4068,(R Z1051 u69 69),(R Z1051 u69 69)⟩,(R (R Z1825 u44 44) u52 52),Z2684⟩,⟨⟨Z440,Z3810,Z440,Z440⟩,⟨Z1269,Z4155,Z1269,Z1269⟩,Z2017,Z2810⟩,⟨⟨(R Z631 u69 69),Z3920,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u125 Z1458 125),Z2269,(R u128 (R u125 Z3187 125) 128)⟩,⟨⟨Z856,Z3994,Z856,Z856⟩,(R u65 Z1670 65),(R u48 Z2444 48),Z3439⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3509,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z900,Z4018,Z900,Z900⟩,Z1725,Z2551⟩,⟨⟨(R u7 Z297 7),Z3701,(R u7 Z297 7),(R u7 Z297 7)⟩,⟨(R u70 Z1102 70),(R Z4092 u32 32),(R u70 Z1102 70),(R u70 Z1102 70)⟩,(R Z1901 u69 69),Z2713⟩,⟨⟨Z493,Z3839,Z493,Z493⟩,(R (R Z1345 u28 28) u59 59),Z2117,Z2862⟩,⟨⟨Z682,Z3945,Z682,Z682⟩,Z1516,(R u48 Z2333 48),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3566,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,⟨Z939,Z4036,Z939,Z939⟩,Z1752,Z2606⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3737,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,⟨(R u71 Z1146 71),Z4113,(R u71 Z1146 71),(R u71 Z1146 71)⟩,(R u70 Z1941 70),Z2762⟩,⟨⟨Z527,Z3876,Z527,Z527⟩,(R u92 Z1409 92),(R (R Z2167 u105 105) u122 122),(R u57 Z2927 57)⟩,⟨⟨(R u71 Z729 71),Z3961,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u63 Z1553 63),Z2372,Z3352⟩⟩,⟨⟨⟨Z161,Z3602,Z161,Z161⟩,⟨(R u92 Z985 92),Z4054,(R u92 Z985 92),(R u92 Z985 92)⟩,Z1795,(R Z2645 u123 123)⟩,⟨⟨(R u65 Z396 65),Z3778,(R u65 Z396 65),(R u65 Z396 65)⟩,⟨Z1210,Z4134,Z1210,Z1210⟩,(R u71 Z1991 71),Z2791⟩,⟨⟨(R Z601 u5 5),Z3908,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u92 Z1427 92),(R (R Z2220 u105 105) u123 123),(R u125 (R u121 Z3148 121) 125)⟩,⟨⟨(R u1 Z804 1),Z3982,(R u1 Z804 1),(R u1 Z804 1)⟩,(R u128 (R u92 Z1620 92) 128),(R u63 Z2396 63),Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3651,(R u70 Z272 70),(R u70 Z272 70)⟩,⟨(R Z1056 u69 69),Z4073,(R Z1056 u69 69),(R Z1056 u69 69)⟩,Z1837,Z2688⟩,⟨⟨Z454,Z3817,Z454,Z454⟩,⟨Z1286,Z4160,Z1286,Z1286⟩,(R u48 Z2025 48),(R u63 Z2814 63)⟩,⟨⟨(R u6 Z641 6),Z3926,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1481,(R Z2275 u112 112),(R u63 Z3231 63)⟩,⟨⟨Z866,Z3998,Z866,Z866⟩,Z1693,(R (R u48 Z2459 48) u64 64),Z3446⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3515,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z907,Z4022,Z907,Z907⟩,Z1733,(R (R Z2565 u52 52) u58 58)⟩,⟨⟨(R u71 Z303 71),Z3708,(R u71 Z303 71),(R u71 Z303 71)⟩,⟨(R u7 Z1113 7),(R Z4097 u32 32),(R u7 Z1113 7),(R u7 Z1113 7)⟩,(R u6 Z1909 6),(R Z2726 u61 61)⟩,⟨⟨Z504,Z3858,Z504,Z504⟩,(R u92 Z1353 92),(R (R Z2138 u44 44) u58 58),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u7 Z694 7),Z3949,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1520,Z2339,Z3323⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3572,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,⟨Z948,Z4041,Z948,Z948⟩,Z1768,(R (R Z2616 u52 52) u59 59)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3756,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,⟨(R u71 Z1153 71),Z4118,(R u71 Z1153 71),(R u71 Z1153 71)⟩,(R u70 Z1950 70),Z2767⟩,⟨⟨Z538,Z3881,Z538,Z538⟩,(R u92 Z1413 92),Z2181,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z739,Z3968,Z739,Z739⟩,Z1563,(R Z2378 u112 112),Z3375⟩⟩,⟨⟨⟨Z187,Z3609,Z187,Z187⟩,⟨Z1009,Z4059,Z1009,Z1009⟩,Z1803,Z2676⟩,⟨⟨Z421,Z3784,Z421,Z421⟩,⟨(R u57 Z1225 57),Z4138,(R u57 Z1225 57),(R u57 Z1225 57)⟩,(R u71 Z1999 71),Z2800⟩,⟨⟨Z610,Z3912,Z610,Z610⟩,Z1431,Z2252,Z3158⟩,⟨⟨(R u65 Z821 65),Z3986,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1644 1),Z2419,Z3422⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3656,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R u6 Z1067 6),Z4078,(R u6 Z1067 6),(R u6 Z1067 6)⟩,Z1848,Z2692⟩,⟨⟨Z463,Z3824,Z463,Z463⟩,(R Z1294 u58 58),(R Z2059 u112 112),(R u63 Z2820 63)⟩,⟨⟨(R u6 Z648 6),Z3930,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,Z2283,(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191)⟩,⟨⟨Z876,Z4004,Z876,Z876⟩,Z1699,(R u57 Z2493 57),Z3472⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3524,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z921,Z4027,Z921,Z921⟩,Z1743,Z2583⟩,⟨⟨(R u71 Z311 71),Z3715,(R u71 Z311 71),(R u71 Z311 71)⟩,⟨(R u7 Z1122 7),Z4102,(R u7 Z1122 7),(R u7 Z1122 7)⟩,(R u6 Z1918 6),Z2753⟩,⟨⟨Z513,Z3862,Z513,Z513⟩,(R (R Z1374 u89 89) u123 123),(R (R Z2143 u44 44) u58 58),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u7 Z701 7),(R Z3953 u32 32),(R u7 Z701 7),(R u7 Z701 7)⟩,Z1531,(R u48 Z2343 48),Z3328⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3578,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,⟨Z954,Z4045,Z954,Z954⟩,Z1775,Z2626⟩,⟨⟨(R u1 Z376 1),Z3761,(R u1 Z376 1),(R u1 Z376 1)⟩,⟨Z1163,Z4123,Z1163,Z1163⟩,(R u7 Z1967 7),Z2776⟩,⟨⟨(R (R Z553 u28 28) u44 44),Z3900,(R (R Z553 u28 28) u44 44),(R (R Z553 u28 28) u44 44)⟩,(R u92 Z1417 92),(R (R Z2193 u44 44) u59 59),(R (R (R (R (R Z3078 u28 28) u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z768,Z3972,Z768,Z768⟩,Z1572,(R u48 Z2383 48),Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3620,(R u6 Z255 6),(R u6 Z255 6)⟩,⟨(R Z1027 u5 5),(R Z4064 u32 32),(R Z1027 u5 5),(R Z1027 u5 5)⟩,(R Z1821 u44 44),Z2680⟩,⟨⟨Z431,Z3792,Z431,Z431⟩,⟨(R u57 Z1232 57),Z4150,(R u57 Z1232 57),(R u57 Z1232 57)⟩,(R u71 Z2004 71),Z2806⟩,⟨⟨Z619,Z3916,Z619,Z619⟩,(R Z1450 u61 61),Z2259,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z845,(R Z3990 u32 32),Z845,Z845⟩,(R u1 Z1653 1),(R (R Z2432 u112 112) u127 127),Z3432⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3663,(R u7 Z285 7),(R u7 Z285 7)⟩,⟨(R u6 Z1074 6),Z4083,(R u6 Z1074 6),(R u6 Z1074 6)⟩,Z1858,Z2697⟩,⟨⟨Z472,Z3828,Z472,Z472⟩,(R u92 Z1309 92),(R u57 Z2072 57),Z2829⟩,⟨⟨(R u70 Z661 70),Z3934,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1502 u32 32),(R Z2302 u61 61),(R u128 Z3308 128)⟩,⟨⟨Z884,Z4008,Z884,Z884⟩,Z1707,(R u57 Z2502 57),Z3488⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3500,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z895,Z4015,Z895,Z895⟩,Z1720,Z2541⟩,⟨⟨(R u7 Z294 7),Z3696,(R u7 Z294 7),(R u7 Z294 7)⟩,⟨(R u70 Z1093 70),Z4088,(R u70 Z1093 70),(R u70 Z1093 70)⟩,Z1880,Z2704⟩,⟨⟨Z481,Z3833,Z481,Z481⟩,Z1334,(R u57 Z2081 57),(R Z2854 u127 127)⟩,⟨⟨(R u70 Z676 70),Z3942,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1512,(R u48 Z2330 48),(R u128 (R (R Z3315 u112 112) u127 127) 128)⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3555,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,⟨Z933,Z4033,Z933,Z933⟩,Z1748,(R (R Z2592 u113 113) u122 122)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3722,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,⟨(R u7 Z1130 7),Z4109,(R u7 Z1130 7),(R u7 Z1130 7)⟩,(R u6 Z1925 6),Z2759⟩,⟨⟨Z524,Z3873,Z524,Z524⟩,(R u92 Z1406 92),(R (R Z2164 u105 105) u122 122),(R u128 Z2899 128)⟩,⟨⟨(R u71 Z723 71),Z3958,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u63 Z1549 63),Z2360,Z3339⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3595,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,⟨(R (R Z976 u28 28) u52 52),Z4051,(R (R Z976 u28 28) u52 52),(R (R Z976 u28 28) u52 52)⟩,Z1786,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨(R u1 Z385 1),Z3773,(R u1 Z385 1),(R u1 Z385 1)⟩,⟨(R Z1189 u32 32),Z4129,(R Z1189 u32 32),(R Z1189 u32 32)⟩,(R u7 Z1976 7),Z2785⟩,⟨⟨Z590,Z3905,Z590,Z590⟩,(R u92 Z1422 92),Z2214,(R u125 (R u121 Z3136 121) 125)⟩,⟨⟨(R u1 Z798 1),Z3979,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1586 u127 127),(R u63 (R u48 Z2390 48) 63),Z3390⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3641,(R u6 Z263 6),(R u6 Z263 6)⟩,⟨(R Z1053 u69 69),Z4070,(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1826,Z2685⟩,⟨⟨Z443,Z3811,Z443,Z443⟩,⟨Z1274,Z4156,Z1274,Z1274⟩,(R u48 Z2019 48),(R u63 Z2811 63)⟩,⟨⟨Z633,Z3921,Z633,Z633⟩,(R u125 Z1469 125),(R Z2270 u112 112),(R u128 (R u125 Z3188 125) 128)⟩,⟨⟨Z858,Z3995,Z858,Z858⟩,(R u65 Z1673 65),(R u48 Z2450 48),Z3441⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3510,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z902,(R Z4019 u32 32),Z902,Z902⟩,Z1727,Z2560⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z3703,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,⟨(R u70 Z1103 70),(R Z4093 u32 32),(R u70 Z1103 70),(R u70 Z1103 70)⟩,(R Z1902 u69 69),(R Z2721 u61 61)⟩,⟨⟨Z495,Z3840,Z495,Z495⟩,(R (R Z1346 u28 28) u59 59),Z2122,Z2863⟩,⟨⟨Z686,Z3946,Z686,Z686⟩,Z1517,Z2334,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3568,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,⟨Z942,Z4037,Z942,Z942⟩,Z1754,Z2607⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3739,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,⟨(R u71 Z1148 71),Z4114,(R u71 Z1148 71),(R u71 Z1148 71)⟩,(R u70 Z1944 70),Z2764⟩,⟨⟨Z528,Z3877,Z528,Z528⟩,(R u92 Z1410 92),(R (R Z2168 u105 105) u122 122),(R u57 Z2928 57)⟩,⟨⟨(R u71 Z730 71),Z3962,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1555 u32 32),Z2374,Z3353⟩⟩,⟨⟨⟨Z162,Z3603,Z162,Z162⟩,⟨(R u92 Z986 92),Z4056,(R u92 Z986 92),(R u92 Z986 92)⟩,Z1798,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨(R u65 Z399 65),Z3780,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨Z1215,Z4135,Z1215,Z1215⟩,(R u71 Z1993 71),Z2792⟩,⟨⟨(R Z602 u5 5),Z3909,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1428,(R Z2221 u123 123),(R u125 (R u121 Z3149 121) 125)⟩,⟨⟨(R u1 Z806 1),Z3983,(R u1 Z806 1),(R u1 Z806 1)⟩,(R u128 Z1622 128),(R u63 Z2398 63),Z3413⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3652,(R u70 Z273 70),(R u70 Z273 70)⟩,⟨Z1057,Z4074,Z1057,Z1057⟩,Z1839,Z2689⟩,⟨⟨Z457,Z3818,Z457,Z457⟩,⟨(R (R Z1291 u28 28) u58 58),Z4162,(R (R Z1291 u28 28) u58 58),(R (R Z1291 u28 28) u58 58)⟩,(R u48 Z2028 48),(R u63 Z2815 63)⟩,⟨⟨(R u6 Z642 6),Z3927,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1486,Z2276,(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z868,Z4001,Z868,Z868⟩,Z1695,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3469⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3517,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z913,Z4023,Z913,Z913⟩,Z1736,(R Z2566 u58 58)⟩,⟨⟨(R u71 Z308 71),Z3710,(R u71 Z308 71),(R u71 Z308 71)⟩,⟨(R u7 Z1116 7),(R Z4098 u32 32),(R u7 Z1116 7),(R u7 Z1116 7)⟩,(R u6 Z1912 6),(R u125 Z2728 125)⟩,⟨⟨Z507,Z3859,Z507,Z507⟩,(R u92 Z1354 92),(R (R Z2140 u44 44) u58 58),(R Z2882 u52 52)⟩,⟨⟨(R u7 Z695 7),Z3950,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1523,(R u48 Z2340 48),Z3325⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3574,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,⟨Z949,Z4042,Z949,Z949⟩,Z1769,(R (R Z2618 u52 52) u59 59)⟩,⟨⟨Z368,Z3758,Z368,Z368⟩,⟨(R u71 Z1155 71),Z4119,(R u71 Z1155 71),(R u71 Z1155 71)⟩,(R u70 Z1951 70),Z2768⟩,⟨⟨(R (R Z550 u28 28) u44 44),Z3895,(R (R Z550 u28 28) u44 44),(R (R Z550 u28 28) u44 44)⟩,(R u92 Z1414 92),Z2183,(R (R (R (R (R Z3074 u28 28) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z746 48),Z3969,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1565,(R Z2379 u112 112),Z3376⟩⟩,⟨⟨⟨Z188,Z3610,Z188,Z188⟩,⟨Z1013,Z4060,Z1013,Z1013⟩,Z1806,Z2677⟩,⟨⟨Z424,Z3786,Z424,Z424⟩,⟨(R u57 Z1226 57),Z4147,(R u57 Z1226 57),(R u57 Z1226 57)⟩,(R u71 Z2000 71),Z2801⟩,⟨⟨Z612,(R Z3913 u32 32),Z612,Z612⟩,Z1433,Z2253,Z3178⟩,⟨⟨(R u65 Z824 65),Z3987,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1647 1),Z2421,Z3424⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3658,(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R u6 Z1069 6),Z4079,(R u6 Z1069 6),(R u6 Z1069 6)⟩,Z1849,Z2693⟩,⟨⟨Z466,Z3825,Z466,Z466⟩,(R (R Z1295 u28 28) u58 58),(R Z2061 u112 112),(R u63 Z2821 63)⟩,⟨⟨(R u6 Z650 6),Z3931,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1491,(R Z2297 u61 61),(R u128 Z3301 128)⟩,⟨⟨Z878,Z4005,Z878,Z878⟩,Z1701,(R u57 Z2496 57),Z3477⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3545,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z924,Z4028,Z924,Z924⟩,Z1744,Z2586⟩,⟨⟨(R u71 Z312 71),Z3716,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨(R u7 Z1124 7),Z4104,(R u7 Z1124 7),(R u7 Z1124 7)⟩,(R u6 Z1920 6),Z2754⟩,⟨⟨Z516,Z3863,Z516,Z516⟩,(R u92 Z1402 92),Z2154,(R u128 Z2887 128)⟩,⟨⟨(R u7 Z703 7),(R Z3954 u32 32),(R u7 Z703 7),(R u7 Z703 7)⟩,Z1533,(R u48 Z2345 48),Z3331⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3579,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,⟨(R Z972 u28 28),Z4046,(R Z972 u28 28),(R Z972 u28 28)⟩,Z1777,Z2627⟩,⟨⟨(R u1 Z377 1),Z3762,(R u1 Z377 1),(R u1 Z377 1)⟩,⟨Z1170,Z4125,Z1170,Z1170⟩,(R u7 Z1968 7),Z2777⟩,⟨⟨(R u92 Z563 92),Z3901,(R u92 Z563 92),(R u92 Z563 92)⟩,(R u92 Z1418 92),(R (R Z2194 u44 44) u59 59),(R u128 Z3095 128)⟩,⟨⟨Z777,Z3973,Z777,Z777⟩,(R Z1582 u127 127),(R u63 (R u48 Z2385 48) 63),Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3632,(R u6 Z256 6),(R u6 Z256 6)⟩,⟨(R Z1028 u5 5),Z4065,(R Z1028 u5 5),(R Z1028 u5 5)⟩,(R Z1822 u52 52),Z2681⟩,⟨⟨Z433,Z3803,Z433,Z433⟩,⟨(R u57 Z1234 57),Z4151,(R u57 Z1234 57),(R u57 Z1234 57)⟩,Z2005,Z2807⟩,⟨⟨(R Z627 u69 69),Z3917,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1451 u61 61),Z2263,(R (R Z3182 u61 61) u64 64)⟩,⟨⟨Z847,Z3991,Z847,Z847⟩,(R u1 Z1655 1),(R (R Z2433 u112 112) u127 127),Z3433⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3670,(R u7 Z286 7),(R u7 Z286 7)⟩,⟨(R u6 Z1076 6),Z4084,(R u6 Z1076 6),(R u6 Z1076 6)⟩,Z1860,Z2698⟩,⟨⟨Z474,Z3829,Z474,Z474⟩,Z1312,(R u57 Z2074 57),Z2833⟩,⟨⟨(R u70 Z664 70),Z3935,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1505 u32 32),(R u125 Z2305 125),(R u128 (R (R Z3311 u112 112) u127 127) 128)⟩,⟨⟨Z886,Z4009,Z886,Z886⟩,Z1710,(R u57 Z2503 57),Z3489⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3501,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨Z898,Z4016,Z898,Z898⟩,Z1721,Z2547⟩,⟨⟨(R u7 Z295 7),Z3697,(R u7 Z295 7),(R u7 Z295 7)⟩,⟨(R u70 Z1095 70),(R Z4090 u32 32),(R u70 Z1095 70),(R u70 Z1095 70)⟩,Z1892,Z2706⟩,⟨⟨Z484,Z3835,Z484,Z484⟩,Z1339,(R u57 Z2083 57),(R Z2856 u127 127)⟩,⟨⟨(R u70 Z677 70),Z3943,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1513,(R u48 Z2331 48),Z3317⟩⟩,⟨⟨⟨Z35,Z3563,Z35,Z35⟩,⟨Z935,Z4034,Z935,Z935⟩,Z1749,(R Z2593 u122 122)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3733,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,⟨(R u71 Z1142 71),Z4110,(R u71 Z1142 71),(R u71 Z1142 71)⟩,(R u70 Z1935 70),Z2760⟩,⟨⟨Z525,Z3874,Z525,Z525⟩,(R u92 Z1407 92),(R Z2165 u105 105),Z2908⟩,⟨⟨(R u71 Z726 71),Z3959,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u63 Z1550 63),Z2361,Z3341⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3596,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,⟨(R (R Z977 u28 28) u52 52),Z4052,(R (R Z977 u28 28) u52 52),(R (R Z977 u28 28) u52 52)⟩,Z1789,(R Z2643 u113 113)⟩,⟨⟨(R u1 Z386 1),Z3775,(R u1 Z386 1),(R u1 Z386 1)⟩,⟨Z1198,Z4130,Z1198,Z1198⟩,(R u7 Z1977 7),Z2786⟩,⟨⟨Z596,Z3906,Z596,Z596⟩,(R u92 Z1425 92),(R (R Z2217 u105 105) u123 123),(R u125 (R u121 Z3137 121) 125)⟩,⟨⟨(R u1 Z800 1),Z3980,(R u1 Z800 1),(R u1 Z800 1)⟩,(R u92 Z1614 92),(R u63 (R u48 Z2392 48) 63),Z3403⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3644,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,⟨(R Z1054 u69 69),Z4071,(R Z1054 u69 69),(R Z1054 u69 69)⟩,Z1827,Z2686⟩,⟨⟨Z446,Z3813,Z446,Z446⟩,⟨Z1275,Z4158,Z1275,Z1275⟩,(R u48 Z2022 48),Z2812⟩,⟨⟨(R u6 Z635 6),Z3922,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u125 Z1470 125),(R Z2272 u112 112),(R u125 Z3193 125)⟩,⟨⟨Z860,Z3996,Z860,Z860⟩,(R u65 Z1679 65),(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3443⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3512,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z903,Z4020,Z903,Z903⟩,Z1730,(R (R Z2562 u52 52) u58 58)⟩,⟨⟨(R u71 Z301 71),Z3706,(R u71 Z301 71),(R u71 Z301 71)⟩,⟨Z1105,(R Z4095 u32 32),Z1105,Z1105⟩,(R Z1904 u69 69),(R Z2722 u61 61)⟩,⟨⟨Z496,Z3841,Z496,Z496⟩,(R (R Z1347 u28 28) u59 59),Z2124,Z2869⟩,⟨⟨(R u7 Z688 7),Z3947,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1518,Z2335,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3569,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,⟨Z945,Z4038,Z945,Z945⟩,Z1760,Z2613⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3742,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,⟨(R u71 Z1150 71),Z4116,(R u71 Z1150 71),(R u71 Z1150 71)⟩,(R u70 Z1947 70),Z2765⟩,⟨⟨Z529,Z3878,Z529,Z529⟩,(R u92 Z1411 92),(R Z2169 u122 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u71 Z732 71),Z3965,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1561,(R Z2376 u112 112),Z3372⟩⟩,⟨⟨⟨Z163,Z3606,Z163,Z163⟩,⟨(R u92 Z992 92),Z4057,(R u92 Z992 92),(R u92 Z992 92)⟩,Z1799,Z2674⟩,⟨⟨(R u65 Z405 65),Z3782,(R u65 Z405 65),(R u65 Z405 65)⟩,⟨(R u57 Z1220 57),Z4136,(R u57 Z1220 57),(R u57 Z1220 57)⟩,(R u71 Z1994 71),Z2796⟩,⟨⟨Z607,Z3910,Z607,Z607⟩,Z1429,(R (R Z2222 u105 105) u123 123),(R u125 (R u121 Z3150 121) 125)⟩,⟨⟨(R u1 Z811 1),Z3984,(R u1 Z811 1),(R u1 Z811 1)⟩,(R u128 (R u92 Z1626 92) 128),(R u63 Z2399 63),Z3415⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3653,(R u70 Z275 70),(R u70 Z275 70)⟩,⟨(R u6 Z1063 6),Z4075,(R u6 Z1063 6),(R u6 Z1063 6)⟩,Z1846,Z2690⟩,⟨⟨Z459,Z3820,Z459,Z459⟩,⟨(R (R Z1292 u28 28) u58 58),Z4163,(R (R Z1292 u28 28) u58 58),(R (R Z1292 u28 28) u58 58)⟩,Z2034,(R u63 Z2817 63)⟩,⟨⟨(R u6 Z644 6),Z3928,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1487,Z2278,(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191)⟩,⟨⟨Z870,Z4002,Z870,Z870⟩,Z1696,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3470⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3519,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z916,Z4025,Z916,Z916⟩,Z1741,(R (R Z2567 u52 52) u58 58)⟩,⟨⟨(R u71 Z309 71),Z3712,(R u71 Z309 71),(R u71 Z309 71)⟩,⟨(R u7 Z1118 7),(R Z4099 u32 32),(R u7 Z1118 7),(R u7 Z1118 7)⟩,(R u6 Z1914 6),(R u125 Z2735 125)⟩,⟨⟨Z510,Z3860,Z510,Z510⟩,(R u92 Z1356 92),(R (R Z2141 u44 44) u58 58),(R Z2883 u64 64)⟩,⟨⟨(R u7 Z697 7),Z3951,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1525,(R u48 Z2341 48),Z3326⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3575,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,⟨Z950,Z4043,Z950,Z950⟩,Z1772,(R (R Z2619 u52 52) u59 59)⟩,⟨⟨(R u1 Z370 1),Z3759,(R u1 Z370 1),(R u1 Z370 1)⟩,⟨(R u71 Z1156 71),Z4120,(R u71 Z1156 71),(R u71 Z1156 71)⟩,Z1958,Z2770⟩,⟨⟨(R (R Z551 u28 28) u44 44),Z3896,(R (R Z551 u28 28) u44 44),(R (R Z551 u28 28) u44 44)⟩,(R u92 Z1415 92),Z2185,(R (R (R (R (R Z3075 u28 28) u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u48 Z752 48),Z3970,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1566,(R Z2381 u112 112),Z3378⟩⟩,⟨⟨⟨Z189,Z3611,Z189,Z189⟩,⟨Z1022,Z4061,Z1022,Z1022⟩,Z1812,Z2678⟩,⟨⟨Z425,Z3787,Z425,Z425⟩,⟨(R u57 Z1229 57),Z4148,(R u57 Z1229 57),(R u57 Z1229 57)⟩,(R u71 Z2002 71),Z2803⟩,⟨⟨Z613,(R Z3914 u32 32),Z613,Z613⟩,Z1439,Z2257,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),Z3988,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1649 1),(R (R Z2429 u112 112) u127 127),Z3425⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3660,(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R u6 Z1071 6),Z4080,(R u6 Z1071 6),(R u6 Z1071 6)⟩,Z1850,Z2695⟩,⟨⟨Z468,Z3826,Z468,Z468⟩,(R u92 Z1306 92),(R u57 Z2067 57),(R u63 Z2823 63)⟩,⟨⟨(R u6 Z651 6),Z3932,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1499,(R Z2299 u61 61),(R u128 Z3303 128)⟩,⟨⟨Z880,Z4006,Z880,Z880⟩,Z1704,(R u57 Z2497 57),Z3483⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3546,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z926,Z4029,Z926,Z926⟩,Z1745,(R (R Z2588 u113 113) u122 122)⟩,⟨⟨(R u71 Z313 71),Z3718,(R u71 Z313 71),(R u71 Z313 71)⟩,⟨(R u7 Z1126 7),Z4106,(R u7 Z1126 7),(R u7 Z1126 7)⟩,(R u6 Z1921 6),Z2755⟩,⟨⟨Z519,Z3864,Z519,Z519⟩,(R u92 Z1403 92),Z2156,Z2888⟩,⟨⟨(R u7 Z704 7),Z3955,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1534,Z2346,Z3333⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3589,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,⟨(R (R Z973 u28 28) u52 52),Z4048,(R (R Z973 u28 28) u52 52),(R (R Z973 u28 28) u52 52)⟩,Z1778,Z2630⟩,⟨⟨(R u1 Z379 1),Z3763,(R u1 Z379 1),(R u1 Z379 1)⟩,⟨Z1176,Z4126,Z1176,Z1176⟩,(R u7 Z1971 7),Z2780⟩,⟨⟨(R u92 Z569 92),Z3902,(R u92 Z569 92),(R u92 Z569 92)⟩,(R u92 Z1419 92),(R (R Z2195 u44 44) u59 59),(R u128 (R u92 Z3096 92) 128)⟩,⟨⟨(R Z790 u112 112),Z3974,(R Z790 u112 112),(R Z790 u112 112)⟩,(R Z1583 u127 127),(R u48 Z2387 48),Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3633,(R u6 Z257 6),(R u6 Z257 6)⟩,⟨Z1035,Z4066,Z1035,Z1035⟩,(R (R Z1823 u44 44) u52 52),Z2682⟩,⟨⟨Z434,Z3805,Z434,Z434⟩,⟨(R u57 Z1235 57),Z4153,(R u57 Z1235 57),(R u57 Z1235 57)⟩,Z2011,(R u63 Z2808 63)⟩,⟨⟨(R Z628 u69 69),Z3918,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),Z2264,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z849,Z3992,Z849,Z849⟩,(R u1 Z1656 1),(R u48 Z2437 48),Z3434⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3689,(R u7 Z287 7),(R u7 Z287 7)⟩,⟨(R u6 Z1077 6),Z4085,(R u6 Z1077 6),(R u6 Z1077 6)⟩,Z1869,Z2700⟩,⟨⟨Z477,Z3830,Z477,Z477⟩,(R (R Z1320 u89 89) u122 122),(R u57 Z2076 57),Z2838⟩,⟨⟨(R u70 Z667 70),Z3936,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1508,(R u125 Z2312 125),(R u128 (R Z3312 u127 127) 128)⟩,⟨⟨Z889,Z4010,Z889,Z889⟩,Z1715,(R u57 Z2505 57),Z3491⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p2458864 ok2458864)
